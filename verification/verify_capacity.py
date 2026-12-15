"""图容量判据的有限算术复核。运行 python3 -B 图容量判据复核.py。

只使用标准库，不读写其他文件。以下系数全为有理数。由于操作的 Schur
乘子与终端效应均为实矩阵，只需输入密度矩阵的实部。枚举子集之外，
另用增广路直接分配边需求，不以子集不等式预判网络流是否成功。
"""
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product

ONE, ZERO = Q(1), Q(0)


def mat(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def had(a, b):
    """对角符号门、分块投影及它们的组合均按逐元乘法复合。"""
    return mat(len(a), lambda i, j: a[i][j] * b[i][j])


def mix(a, b, p):
    return mat(len(a), lambda i, j: p*a[i][j] + (1-p)*b[i][j])


def parts(seq):
    """从左到右新建分块或加入已有块，不重计块的排列。"""
    if not seq:
        yield ()
        return
    x = seq[-1]
    for prev in parts(seq[:-1]):
        yield prev + ((x,),)
        for i, block in enumerate(prev):
            yield prev[:i] + (block+(x,),) + prev[i+1:]


def deficits(rho):
    """正数表示该子集缺少的容量，零为饱和，负数表示有余量。"""
    indices = range(len(rho))
    for k in range(1, len(rho)+1):
        for s in combinations(indices, k):
            cost = 2*sum(abs(rho[i][j]) for i, j in combinations(s, 2))
            yield s, cost - sum(rho[i][i] for i in s)


def allocate(rho):
    """网络结点为源、无向边、顶点、汇。使用分数残量网络与最短增广路。"""
    n = len(rho)
    source, sink = 's', 't'
    cap = defaultdict(dict)

    def link(x, y, amount):
        cap[x][y], cap[y][x] = amount, ZERO

    edges = [e for e in combinations(range(n), 2) if rho[e[0]][e[1]]]
    for i in range(n):
        link(i, sink, rho[i][i])
    for e in edges:
        i, j = e
        amount = 2*abs(rho[i][j])
        link(source, e, amount)
        link(e, i, amount)
        link(e, j, amount)

    while True:
        todo, parent = deque([source]), {source: None}
        while todo and sink not in parent:
            u = todo.popleft()
            for v, r in cap[u].items():
                if r > 0 and v not in parent:
                    parent[v] = u
                    todo.append(v)
        if sink not in parent:
            break
        v, path = sink, []
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        amount = min(cap[u][v] for u, v in path)
        for u, v in path:
            cap[u][v] -= amount
            cap[v][u] += amount

    if any(cap[source].values()):
        return None
    d = {}
    for i, j in edges:
        sign = 1 if rho[i][j] > 0 else -1
        d[i, j] = sign * cap[i][(i, j)]
        d[j, i] = sign * cap[j][(i, j)]
        assert d[i, j]+d[j, i] == 2*rho[i][j]
    return d


def initial(rho, d):
    """隐态 (i,j,y)。孤立行直接使用 (i,None,0)，无不可见的翻转自由度。"""
    mu = {}
    for i in range(len(rho)):
        adj = [j for j in range(len(rho)) if (i, j) in d]
        if not adj:
            if rho[i][i]:
                mu[i, None, 0] = rho[i][i]
            continue
        rem = rho[i][i] - sum(abs(d[i, j]) for j in adj)
        assert rem >= 0
        for j in adj:
            b = abs(d[i, j]) + rem/len(adj)
            for y in (1, -1):
                mu[i, j, y] = (b + y*d[i, j])/2
    assert sum(mu.values()) == ONE and min(mu.values()) >= ZERO
    return mu


def act(mu, M):
    """核的实际作用。保留零质量状态，使结果可按字典精确比较。"""
    out = defaultdict(Q)
    for (i, j, y), p in mu.items():
        if j is None:
            out[i, None, 0] += p*M[i][i]
        else:
            for z in (1, -1):
                value = (M[i][i] + y*z*M[i][j])/2
                assert ZERO <= value <= ONE
                out[i, j, z] += p*value
    return dict(out)


def read(mu, E):
    def prob(i, j, y):
        a = E[i][i] if j is None else E[i][i] + y*E[i][j]
        assert ZERO <= a <= ONE
        return a
    return sum(p*prob(*x) for x, p in mu.items())


def check_effects(rho, mu, M):
    """直接从变换后的量子矩阵求迹，核对末端成功、失败以及所有路径概率。"""
    n = len(rho)
    state = had(rho, M)
    classical = act(mu, M)
    identity = mat(n, lambda i, j: Q(i == j))
    f = mat(n, lambda i, j: Q(1, n))
    failure = mat(n, lambda i, j: identity[i][j]-f[i][j])
    for E in (f, failure):
        direct = sum(state[i][j]*E[j][i] for i in range(n) for j in range(n))
        assert read(classical, E) == direct == read(mu, had(M, E))
    for i in range(n):
        assert sum(p for x, p in classical.items() if x[0] == i) == state[i][i]


def check_model(rho, d, partitions):
    n = len(rho)
    mu = initial(rho, d)
    I = mat(n, lambda i, j: ONE)
    gates = [mat(n, lambda i, j: Q(v[i]*v[j]))
             for tail in product((1, -1), repeat=n-1) for v in [(1,)+tail]]
    for g in gates:
        assert act(act(mu, g), g) == mu
        check_effects(rho, mu, g)

    # 每个非空块都作为选择性事件。另测每个符号门先作用再投影；
    # 用非等权混合直接核验凸性，避免只验证恒等分支的特殊值。
    masks = {}
    for size in range(1, n+1):
        for B in combinations(range(n), size):
            K = mat(n, lambda i, j: Q(i in B and j in B))
            masks[B] = K
            check_effects(rho, mu, K)
            for g in gates:
                composite = had(K, g)
                a = act(act(mu, g), K)
                assert a == act(mu, composite)
                check_effects(rho, mu, composite)
                mixture = mix(I, composite, Q(1, 3))
                assert act(mu, mixture) == {x: (mu[x]+2*a[x])/3 for x in mu}
                check_effects(rho, mu, mixture)
    for pi in partitions:
        D = mat(n, lambda i, j: sum(masks[B][i][j] for B in pi))
        after = [act(mu, masks[B]) for B in pi]
        assert act(mu, D) == {x: sum(a[x] for a in after) for x in mu}
        check_effects(rho, mu, D)
        if len(pi) == 2:
            A = pi[0]
            U = mat(n, lambda i, j: Q(1 if (i in A) == (j in A) else -1))
            assert D == mix(I, U, Q(1, 2))
        if len(pi) == 3:
            binary = [mat(n, lambda i, j: Q((i in A) == (j in A))) for A in pi]
            assert mix(I, D, Q(1, 3)) == mat(n, lambda i, j:
                                           sum(M[i][j] for M in binary)/3)
    return len(masks)*len(gates)


def main():
    all_pi = tuple(parts(tuple(range(4))))
    assert len(all_pi) == 15
    # 前三点为均匀纯态的一半，第四点为独立的一半。
    clash = mat(4, lambda i, j: Q(1, 6) if max(i, j) < 3 else
                Q(1, 2) if i == j == 3 else ZERO)
    gaps = dict(deficits(clash))
    assert gaps[(0, 1, 2, 3)] == 0 and gaps[(0, 1, 2)] == Q(1, 2)
    assert allocate(clash) is None
    print("全图容量恰好饱和，子集 {1,2,3} 缺口 1/2，增广路判不可行。")

    # 半权重纯态 (1,2)/√5，加两条各占 1/4 的孤立路径。
    asym = mat(4, lambda i, j: Q((i+1)*(j+1), 10) if max(i, j) < 2
               else Q(1, 4) if i == j else ZERO)
    d = allocate(asym)
    assert d is not None and d[0, 1] != d[1, 0]
    assert max(dict(deficits(asym)).values()) <= 0
    assert sum(x[1] is None for x in initial(asym, d)) == 2
    check_model(asym, d, all_pi)
    print("非对称有向分配", d[0, 1], "与", d[1, 0], "及两条孤立路径通过。")

    valid, pairs, subsets = 0, 0, 0
    for k in range(101):
        t = Q(k, 100)
        # 实部来自 (1,1,ω,ω)/2，Re ω=−1/2，与白噪声相混。
        rho = mat(4, lambda i, j: Q(1, 4) if i == j else
                  t/4 if i//2 == j//2 else -t/8)
        gaps = dict(deficits(rho))
        subsets += len(gaps)
        d = allocate(rho)
        assert gaps[tuple(range(4))] == 2*t-1
        assert (d is not None) == (max(gaps.values()) <= 0) == (t <= Q(1, 2))

        # 不用流结果计算各分划的联合概率，直接投影后与均匀末态取迹。
        for pi in all_pi:
            w = [sum(rho[i][j] for i in B for j in B)/4 for B in pi]
            Z = sum(w)
            tv = sum(abs(a/Z-Q(len(B), 4)) for B, a in zip(pi, w))/2
            if len(pi) != 3:
                assert tv == 0
            else:
                B = next(B for B in pi if len(B) == 2)
                aligned = B[0]//2 == B[1]//2
                assert tv == (t/(4+2*t) if aligned else t/(8-2*t))
                assert tv <= Q(1, 6)
                if t == 1:
                    assert tv == Q(1, 6)
            if pi == ((0, 1), (2, 3)):
                assert Z-Q(1, 4) == t/4
                assert (Z-Q(1, 4) <= Q(1, 8)) == (d is not None)
        if d is not None:
            valid += 1
            pairs += check_model(rho, d, all_pi)
    assert valid == 51 and pairs == 6120
    print("四路径 101 个参数点 × 15 种分划；", subsets, "个非空子集检验。")
    print("容量可行 51 点，不可行 50 点；可行边界 t=1/2。")
    print("可行区", pairs, "组选择性投影与符号门组合及凸混合，所有等式精确成立。")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("不能关闭断言，请使用 python3 -B 运行。")
    main()
