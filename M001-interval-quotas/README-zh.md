# 圆弧配额与超对数凹性

[English](README.md)

在圆周上放置 $n$ 个点，给定有限条可重叠的弧，每条弧规定选中点数的上下界。令 $p_k$ 为所有 $k$ 元子集中满足全部配额的比例。它会低于相邻两项的几何平均数吗？

不会。对 $1 \le k < n$，恒有 $p_k^2 \ge p_{k-1}p_{k+1}$，且正项之间没有空缺。直线上的区间是其特例。更一般地，把每条弧的配额指示函数换成关于弧内选中点数的非负、无内部零的对数凹函数，以这些函数的乘积为权重，各层平均权重也满足上述结论。当 $p_k>0$ 时，等号成立当且仅当这三层各自权重恒定，且三个常数为正并成等比。

## 证明思路

两个集合的公共点保留在两边，其余点沿圆周交替分配。若输入大小为 $k-1$ 和 $k+1$，则每条弧内的点数都得到均衡，权重乘积不会减小。求和引理处理不同输入得到同一输出的情形。再标记一点做归纳，得到二项式归一化后的不等式和等号条件。对前缀计数插值取整可证明正项之间没有空缺。

## Lean 4 核验

主要声明位于命名空间 `InterestingMath.M001`，见 [quota_ulc 和 arc_ulc](InterestingMath/M001/Arcs.lean)、[quota_support 和 arc_support](InterestingMath/M001/Support.lean) 及 [arc_equality_iff](InterestingMath/M001/Equality.lean)。安装 Elan 后，在本目录运行以下命令。

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

## 参考文献

以下文献提供相关问题与结果。一般命题的文献优先权尚未核实。

- [Galvin 与 Zhang，猜想 1.8](https://arxiv.org/pdf/2408.12731#page=4)，讨论路径幂和圈幂的支配集。
- [Halikias、Klartag 与 Slomka，定理 1.2](https://arxiv.org/pdf/1911.04392#page=1)，讨论离散中点不等式。
