"""四路径例外与三盒例的算术复核。Python 3.9+，只使用标准库。

运行 python3 -B 本文件.py。不读取外部数据，不联网，不生成文件。
穷举的是集合分划与有限有理网格，不替代文中对连续参数及任意 n 的证明。
"""
from fractions import Fraction as Q
from itertools import combinations
from math import exp


def partitions(elements):
    """按最小元素首次出现的次序列出所有无标号集合分划。"""
    if not elements:
        yield ()
        return
    first = (elements[0],)
    for pi in partitions(elements[1:]):
        yield (first,) + pi
        for j, block in enumerate(pi):
            yield (first + block,) + pi[:j] + pi[j + 1:]


def distribution(pi, weight):
    joint = tuple(weight(block) for block in pi)
    z = sum(joint)
    assert min(joint) >= 0 and z > 0
    return z, tuple(x / z for x in joint)


def four_path():
    # 两组相位分别是 1 和 exp(2 pi i/3)。|a+b omega|^2=a^2+b^2-ab。
    omega = tuple(range(1, 5))
    all_pi = list(partitions(omega))
    assert len(all_pi) == len(set(all_pi)) == 15
    assert sum(len(p) == 2 for p in all_pi) == 7
    worst = Q(0)
    for k in range(101):
        t = Q(k, 100)

        def weight(B):
            a = sum(i <= 2 for i in B)
            b = len(B) - a
            return ((1-t)*len(B) + t*(a*a + b*b - a*b))/16

        for pi in all_pi:
            z, result = distribution(pi, weight)
            ref = tuple(Q(len(B), 4) for B in pi)
            tv = sum(abs(x-y) for x, y in zip(result, ref))/2
            if len(pi) != 3:
                assert tv == 0
            else:
                pair = next(b for b in pi if len(b) == 2)
                c = t/2 if pair in ((1, 2), (3, 4)) else -t/4
                assert tv == abs(c)/(2*(1+c))
            assert tv <= Q(1, 6)
            worst = max(worst, tv)
            if pi == ((1, 2), (3, 4)):
                assert result[0] == Q(1, 2) and z == (1+t)/4
                assert 4*z-1 == t
            if pi == ((1, 2), (3,), (4,)):
                q = result[0]
                assert q == (1+t)/(2+t) and z == (2+t)/8
                assert (2*q-1)/(1-q) == t
        if k == 100:
            print("t=1，六个三结果方案及总变差距离")
            for pi in all_pi:
                if len(pi) == 3:
                    _, result = distribution(pi, weight)
                    tv = sum(abs(x-Q(len(B), 4)) for x, B in zip(result, pi))/2
                    print(pi, ' '.join(map(str, result)), tv)
    assert worst == Q(1, 6)
    print("四路径 · 15 种分划 × 101 个参数取值，最大偏差", worst)


def three_box():
    for k in range(101):
        r = Q(k, 100)

        def weight(B):
            amplitude = sum(1 if x != 3 else -1 for x in B)
            return ((1-r)*len(B) + r*amplitude**2)/9

        for pi in partitions((1, 2, 3)):
            _, result = distribution(pi, weight)
            for B, p in zip(pi, result):
                if len(pi) == 3:
                    assert p == Q(1, 3)
                if len(pi) == 2 and B in ((1,), (2,)):
                    assert p == 1/(3-2*r)
                if r < 1:
                    assert p > 0
                else:
                    assert (p == 0) == (B in ((1, 3), (2, 3)))
    print("三盒 · 5 种分划 × 101 个参数取值，零概率事件核对通过")


def parts(total, length, least=1):
    if length == 1:
        if total >= least:
            yield (total,)
        return
    for x in range(least, total//length + 1):
        for rest in parts(total-x, length-1, x):
            yield (x,) + rest


def rank(rows):
    """有理数域上的增量消元。"""
    pivots = {}
    for raw in rows:
        row = list(map(Q, raw))
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = [x / row[j] for x in row]
                break
            scale = row[j]
            row = [a-scale*b for a, b in zip(row, pivots[j])]
    return len(pivots)


def binary_nullity(p):
    """直接从式（7）的所有二分划建矩阵，不使用分类结论或式（6）。"""
    n = len(p)
    pairs = list(combinations(range(n), 2))

    def equations():
        # 每个二分只保留含首元素的那一侧。
        for mask in range(1, 2**n-1, 2):
            inside = [bool(mask & (1 << i)) for i in range(n)]
            prob = sum(x for x, b in zip(p, inside) if b)
            yield [(1-prob) if inside[i] and inside[j] else
                   -prob if not inside[i] and not inside[j] else 0
                   for i, j in pairs]
    return len(pairs)-rank(equations())


def dimensions():
    observed = {0: 0, 1: 0, 2: 0}
    for n in range(3, 8):
        grid = {tuple(Q(k, total) for k in weights)
                for total in range(n, 17) for weights in parts(total, n)}
        for p in sorted(grid):
            found = binary_nullity(p)
            predicted = 0
            if n == 4 and p[0] == p[1] and p[2] == p[3]:
                predicted = 2 if p[0] == p[2] else 1
            assert found == predicted, (p, found, predicted)
            observed[found] += 1
    print("二分方程 · 3 至 7 路，共同分母不超过 16 的非降正概率向量")
    print("检验向量数", sum(observed.values()), "按零空间维数统计", observed)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请勿使用 -O，复核需要启用断言。")
    four_path()
    three_box()
    dimensions()
    assert Q(2, 3)/(Q(2, 3)+Q(1, 2)) == Q(4, 7)
    assert 2*exp(-532/144) < 0.05
    print("算术检查全部通过。")
