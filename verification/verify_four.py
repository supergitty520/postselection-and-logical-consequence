"""四路径判据的精确算术检查。Python 3 标准库，无文件或网络读写。
取 rho = A / 200，p_i = A_ii / 200，c_ij = 2 A_ij / 200。
全部检验以整数交叉相乘或有理数运算完成。运行 python3 -B verify_four.py
"""
from fractions import Fraction as Q
from itertools import combinations, product

V = (0, 1, 2, 3)
SUB = [s for k in range(1, 5) for s in combinations(V, k)]
PAIRS = list(combinations(V, 2))
D = 200


def determinant(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1)**j * a * determinant([r[:j]+r[j+1:] for r in A[1:]])
               for j, a in enumerate(A[0]) if a)


def matrix(p, abc):
    # abc = (100 u, 100 v, 100 w)
    return [[p[i] if i == j else abc[(i ^ j) - 1] for j in V] for i in V]


def minors(A):
    for s in SUB:
        if len(s) >= 2:
            yield determinant([[A[i][j] for j in s] for i in s])


def partitions(items):
    if not items:
        yield ()
        return
    for p in partitions(items[1:]):
        yield ((items[0],),) + p
        for k in range(len(p)):
            yield p[:k] + ((items[0],) + p[k],) + p[k+1:]


PARTS = list(partitions(V))
assert len(PARTS) == 15


def flow_ok(A):
    # 用增广路独立求解边需求分配，各容量均乘以 200。
    N = 12
    cap = [[0]*N for _ in range(N)]
    src, dst = 10, 11
    for k, (i, j) in enumerate(PAIRS, 4):
        d = 2*abs(A[i][j])
        cap[src][k] = cap[k][i] = cap[k][j] = d
    for i in V:
        cap[i][dst] = A[i][i]
    while sum(cap[src]):
        pred, queue = {src: None}, [src]
        for x in queue:
            for y, v in enumerate(cap[x]):
                if v and y not in pred:
                    pred[y] = x
                    queue.append(y)
        if dst not in pred:
            return False
        path = []
        y = dst
        while y != src:
            path.append((pred[y], y))
            y = pred[y]
        amount = min(cap[i][j] for i,j in path)
        for i,j in path:
            cap[i][j] -= amount
            cap[j][i] += amount
    return True


def check(p, abc):
    assert min(p) > 0 and sum(p) == D and sum(abc) == 0
    A = matrix(p, abc)
    if any(v < 0 for v in minors(A)):
        return None
    # W[B] 是 800 倍的未归一化联合成功率。
    W = {s: sum(A[i][j] for i in s for j in s) for s in SUB}
    mass = {s: sum(p[i] for i in s) for s in SUB}
    assert W[V] == D and all(v >= 0 for v in W.values())
    z = {pi: sum(W[s] for s in pi) for pi in PARTS}
    assert min(z.values()) > 0
    def agree(pi):
        return all(W[s]*D == z[pi]*mass[s] for s in pi)
    singles = [pi for pi in PARTS if len(pi) == 2 and min(map(len,pi)) == 1]
    assert len(singles) == 4 and all(map(agree, singles))
    all_pass = all(agree(pi) for pi in PARTS if len(pi) == 2)
    rates = [W[0,j]+W[tuple(i for i in V if i not in (0,j))] for j in V[1:]]
    m = max(map(abs, abc))
    assert rates == [D+4*a for a in abc]
    tri = 2*max(rates) <= sum(rates)
    assert tri == (m <= 25)
    # D* 的下界与候选 s_i=p_i/4 的上界分别穷举。
    lower = max(abs(v-W[V]) for v in z.values())
    upper = max(sum(abs(W[s]-mass[s]) for s in pi) for pi in PARTS)
    assert lower == upper == 4*m
    deficit = {s: sum(2*abs(A[i][j]) for i,j in combinations(s,2))-mass[s]
               for s in SUB}
    fits = max(deficit.values()) <= 0
    assert fits == flow_ok(A)
    assert fits == (tri and 4*m <= D-max(p))
    if all_pass:
        assert fits == tri
        if len(set(p)) > 1:
            assert fits
    return all_pass, fits, tuple(Q(z,4*D) for z in rates), Q(lower,4*D), deficit


def main():
    for p in [(50,50,50,50), (140,20,20,20)]:
        abc = (18,-9,-9)
        result = check(p, abc)
        assert result is not None
        full, fits, rates, cost, deficit = result
        assert full == fits == (p[0] == 50)
        assert rates == (Q(17,50),Q(41,200),Q(41,200)) and cost == Q(9,100)
        assert min(minors(matrix(p, abc))) > 0
        print("p =", tuple(str(Q(i,D)) for i in p), "Z =", tuple(map(str,rates)),
              "D* =", cost, "all_binary =", full, "fits =", fits,
              "deficit_234 =", Q(deficit[1,2,3],D))
    # 均匀分布另加所有按 1/10 刻度的正先验。干涉按 1/20 刻度。
    cases = [(50,50,50,50)]
    for i,j,k in combinations(range(1,10),3):
        cases.append(tuple(20*x for x in (i,j-i,k-j,10-k)))
    count = full = reject = missed = 0
    for u,v in product(range(-25,51,5), repeat=2):
        w = -u-v
        if not -25 <= w <= 50:
            continue
        for p in cases:
            res = check(p,(u,v,w))
            if res is None:
                continue
            ok, fits, rates, _, _ = res
            count += 1
            full += ok
            reject += not fits
            missed += not fits and 2*max(rates) <= sum(rates)
    print("PSD =", count, "all_binary =", full, "infeasible =", reject,
          "not_detected_by_triangle_alone =", missed)
    print("PASS")


if __name__ == "__main__":
    main()
