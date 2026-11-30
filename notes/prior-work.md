# 相关工作与检索范围

在单位圆上放置 $`n`$ 条带标签的等长弧，允许起点重合。删去任意一条后，量出仍被至少两条弧覆盖的总长度。本文选择各弧的起点，使所有删除结果中最小的那个长度尽可能大。[主要结论](../README.zh-CN.md#全部窗宽的最优值) · [完整证明的 LaTeX 源码](../paper/double-coverage.tex)

## 与已有结果的关系

| 已有工作 | 与本文的交点 |
| --- | --- |
| Holst（1980） | 同样量度单位圆上至少被 $`m`$ 条等长弧覆盖的长度。Holst 随机放弧，求达到指定覆盖比例所需弧数的极限分布。本文固定弧数，优化起点并考虑一次最坏失效。[期刊摘要](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/on-multiple-covering-of-a-circle-with-random-arcs/2FCE4FB94FD8E24B25F69C7A551606B2) |
| Bogunovic、Zhao 与 Cevher（2018） | 其式（2）直接包含本文的有限网格模型。在每个候选起点放置 $`n`$ 个可选标签，令选取预算为 $`n`$、集合收益为双盖长度、删除预算为一，即得同一优化目标。原文对一类单调集合函数给出依赖结构参数的近似保证，其中包括某些非次模函数。[论文第 890 页](https://proceedings.mlr.press/v84/bogunovic18a/bogunovic18a.pdf#page=1) |
| Morales-Ponce（2019 年预印本，2022 年期刊版） | 第 5 节引理 8 的证明已将有序等长区间按奇偶编号分开，两组都覆盖高优先级点。本文的奇数短窗证明在空隙处剪开圆周，按起点排序并从 1 开始编号。每个恰二盖点只属于一条偶序弧，这让我们能逐条计算删除损失。[引理 8 原文](https://arxiv.org/pdf/1910.01250#page=8) |
| Czyzowicz 等（2017） | 推论 1 给出欧拉图上的容错巡逻间隔。在周长为一的圆上，取 $`n\ge3`$ 个机器人、容许至多两个失效，即得满分阈值 $`3/n`$。任删两条仍处处一盖与任删一条仍处处双盖，都等价于原布局处处至少三盖，端点不影响长度。本文进一步求阈值以下的最优双盖长度。[推论 1 原文](https://people.scs.carleton.ca/~kranakis/Papers/fp-appendix.pdf#page=8) |
| Frasca 等（2015） | 第 4.2 节命题 5 证明了失效传感器在圆周上的等距最优性。他们对随机失效集合取期望，衡量最远地点到最近存活传感器的距离。本文对删除标签取最坏值，衡量给定半径内仍有第二个存活传感器的地点总长。[命题 5 原文](https://ris.utwente.nl/ws/portalfiles/portal/6864209/Siam-Paolo.pdf#page=7) |

在上述文献及所核对的相关工作中，尚未定位到本文全窗宽分段公式与奇偶最优布局分类的直接先例，也未查到九弧在弧长 $`3/10`$ 时正空隙子类的上确界 $`37/40`$。这里的判断限于已核对的来源。

## 两条可复查的 GitHub 代码查询

以下数字记录于 2026 年 11 月 30 日。GitHub 的代码索引会更新。

- [九弧数值、双覆盖与圆周的组合查询](https://github.com/search?type=code&q=%28%2237%2F40%22+OR+%22%7B37%7D%7B40%7D%22%29+%28%22double+coverage%22+OR+%22covered+twice%22+OR+%22twofold+coverage%22%29+%28%22circle%22+OR+%22circular+arcs%22%29) 当时返回两个文件。一处用 “covered twice” 描述每个测试类别各测两次；另一处的 “37/40” 是编程题的成绩，同文件的 “Double coverage” 检查两块砖是否重叠。[测试计数](https://github.com/1unarzDev/modular_robot_morphology_aware_navigation/blob/d0f63f123b2aba0b5c60c6c97ca169ef1c60a858/docs/current_status.md?plain=1#L1995) · [题目成绩](https://github.com/standardgalactic/PythonProgrammingPuzzles/blob/e4a6504bf783ad1ab93686cedd5d1818af92a5e4/problems/README.md?plain=1#L2981) · [铺砖断言](https://github.com/standardgalactic/PythonProgrammingPuzzles/blob/e4a6504bf783ad1ab93686cedd5d1818af92a5e4/problems/README.md?plain=1#L3210)
- [六弧或偶数条弧、双覆盖与单次删除的组合查询](https://github.com/search?type=code&q=%28%22six+arcs%22+OR+%22even+number+of+arcs%22+OR+%22six+intervals%22%29+%28%22double+coverage%22+OR+%22covered+twice%22%29+%28%22one+deletion%22+OR+%22one+failure%22+OR+%22remove+any+one%22%29) 当时返回零个文件。这个结果只覆盖使用该组英文表述且进入索引的文件。
