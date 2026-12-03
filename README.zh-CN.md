# 等长圆弧在最坏单次删除下的最优双重覆盖

[English README](README.md)

**AI 参与说明。** 证明推导、Lean 形式化、核验脚本和中英文稿件主要由 OpenAI 的 Codex 完成。项目发起人确定研究方向并提出后续研究要求。

在周长为 1 的圆上放置 $`n`$ 条长度都为 $`w`$ 的弧，起点可以取任意实数，也可以重合。布局排好后，删去其中一条，量出圆上仍被至少两条弧覆盖的总长度。对手可以挑选损失最大的一条。怎样放置这 $`n`$ 条弧，能让剩下的双重覆盖尽可能长？

本文给出每个 $`n\ge 1`$、每个 $`0\le w\le 1`$ 的精确最优值，并刻画所有正偶数 $`n`$ 和奇数 $`n\ge5`$ 在各个窗宽及临界点的全部最优布局。

[阅读完整证明](paper/proof.zh-CN.md) · [Lean 主定理](lean/AllWindows.lean#L90) · [核验日志](verification/lean-replay.txt)

## 七条弧为什么要错开放

取 $`n=7`$、$`w=1/10`$。以 $`1/30`$ 为一格，七条弧分别从 $`0,0,2,3,4,6,6`$ 起步，每条长三格。图中 A 列首尾相接，B 列从四处起步；底行 T 标出恰好三条弧重叠的格子。

![七弧错位布局，两列共同覆盖前九格，三重覆盖出现在第 3、5、7 格](paper/figures/staggered-rows.png)

前九格都有双重覆盖。每条弧至少含一格三重覆盖，所以删一条最多损失两格；删去 A 列任意一条恰好损失两格。这个布局保证 **$`7/30`$**，也是所有布局能保证的最大值。同样七条弧若等距放置，因为弧长小于相邻起点间距，双重覆盖长度为零。

**为什么上界也是 $`7/30`$？** 对任意布局，记 $`D`$、$`T`$ 分别为至少被覆盖两次、三次的总长度。删去第 $`i`$ 条弧时，损失恰好是该弧上原本只被覆盖两次的那部分长度，记为 $`L_i`$。因此最坏删除后仍有 $`R=D-\max_i L_i`$ 的双重覆盖。每个恰被覆盖两次的点计入两条弧的删除损失，故 $`\sum_i L_i=2(D-T)`$。

七条弧的总长度为 $`7w=7/10<1`$，怎样摆放都留有空隙。在空隙处剪开圆，按起点顺序给各弧编号 1 至 7。由于弧长相等，恰被覆盖两次的点所在的两条弧编号连续，其中恰有一个偶数。因此第 2、4、6 条弧的删除损失之和为 $`D-T`$，其中至少有一条，删去时损失不小于 $`(D-T)/3`$。于是 $`3R\le 2D+T\le 7w`$，其中后一不等式把双盖区计两层、有第三层之处再计一层，总量至多是七条弧的总长。除以三便得到 $`R\le 7/30`$。[奇数条弧的一般证明](paper/proof.zh-CN.md#sec-4) · [删除损失恒等式的 Lean 证明](lean/RealLoss.lean#L56)

## 全部窗宽的最优值

记 $`V_n(w)`$ 为各布局在最坏一次删除后能保证的最大双盖长度。对奇数 $`n=2m+1\ge5`$，令

$$
a=m-1+\frac{1}{m},\qquad u=\frac{m(2m-1)}{(2m+1)(m^2-1)}.
$$

| 窗宽 | $`V_n(w)`$ | 一个达到该值的布局 |
| --- | --- | --- |
| $`0\le w\le u`$ | $`aw`$ | 两列分别从 $`iw`$（$`0\le i\lt m`$）和 $`j(1-1/m)w`$（$`0\le j\le m`$）起步 |
| $`u\le w\le 2/n`$ | $`(n-2)(w-1/n)`$ | 等距 |
| $`2/n\le w\le 3/n`$ | $`1-6/n+2w`$ | 等距 |
| $`3/n\le w\le 1`$ | $`1`$ | 等距 |

在 $`0\lt w\lt u`$，除整体旋转和标签置换外，错位双列是唯一最优布局。在 $`w=u`$，错位双列与等距布局恰好构成全部两类。五弧的 $`u=2/5`$，表中第二段收缩为一个点。[奇数布局分类](lean/AllOptimalLayouts.lean#L181)

对**偶数 $`n\ge6`$**，$`0\le w\le2/n`$ 时最优值为 $`(n/2-1)w`$，把弧两两叠放在 $`n/2`$ 个等距起点即可达到。其余窗宽沿用表中最后两行。若 $`n\ge8`$ 且 $`0\lt w\lt 2/n`$，全部最优布局都由同址弧对组成，相邻两对的起点至少相距 $`w`$。六弧的等号情形更丰富，论文第 9 节列出了三族有空隙的最优布局。[偶数布局分类](lean/EvenOptimalLayouts.lean#L65)

小规模中，$`V_1=V_2=0`$，$`V_3(w)=w`$。四弧在 $`[0,1/2]`$、$`[1/2,3/4]`$、$`[3/4,1]`$ 上的最优值依次为 $`w`$、$`2w-1/2`$、$`1`$。

**要求布局留出空隙时，答案会改变。** 例如 $`n=9`$、$`w=3/10`$，自由圆上的最大值为 $`14/15`$。若要求留出一段正长度的未覆盖圆弧，得分可以任意接近 $`37/40`$，但每个可行布局的得分都严格小于它。若指定空隙至少长 $`\delta`$，其中 $`0\lt \delta\le7/10`$，最大值为 $`\min\{1-\delta,\,37/40-\delta/4\}`$，且可以达到。[上确界](lean/NineGapValue.lean#L101) · [指定空隙的最大值](lean/NineGapValue.lean#L109)

## 任删两条后的覆盖

任删两条弧后，圆周上还有多长能保持至少双重覆盖？附篇给出了任意弧数的短窗最优值，以及六张全宽相图。五至九弧各有一张删二双覆盖相图，六弧另有一张删二三重覆盖相图。令 $`t=nw`$，对每个固定的 $`13/5<t<4`$，当弧数充分大时等距布局严格次优。一般弧数在中等宽度的精确最优值仍待确定。[短宽证明](multiple-deletions/短窗结构/任意条数.md) · [六张全宽相图与证书](multiple-deletions/全宽相图/证明.md) · [等距次优的证明](multiple-deletions/短窗结构/首次转变.md)

在仓库根目录运行 `bash multiple-deletions/verify.sh`，可用 Python 标准库复验全部六张相图、显式布局及周期构造。Lean 另行核验用于多删除证明的八条代数引理。[多删与高重覆盖证明](multiple-deletions/证明.md) · [非互素成簇](multiple-deletions/高重非互素/证明.md) · [复验脚本](multiple-deletions/verify.sh)

## 和已有工作的区别

- **覆盖量已有先例。** Holst 研究随机等长弧覆盖圆周，衡量被给定数目以上圆弧覆盖的长度。这里固定弧数，自由选择起点，并对单条失效取最坏值。[Holst（1980）](https://doi.org/10.2307/3212948)
- **删去一个元素的优化框架已有先例。** 把起点限制在有限网格后，本问题是 Bogunovic、Zhao 与 Cevher 的鲁棒集合优化模型的特例。该文对一类单调集合函数给出依赖结构参数的近似保证，其中包括某些非次模函数。本文在连续圆周上求出可取到的精确值及取等条件。[Bogunovic 等（2018），式（2）](https://proceedings.mlr.press/v84/bogunovic18a/bogunovic18a.pdf#page=1)
- **奇偶分组也有直接先例。** Morales-Ponce 已将排序后的等长区间按奇偶编号分组。这里在空隙处剪开圆周，按起点从小到大编号。每个恰被两条弧覆盖的点只落在一条偶序弧中，据此可以算出各条弧被删时的损失，从而得到奇数短窗的锐界及唯一性。[Morales-Ponce，引理 8 的证明](https://arxiv.org/pdf/1910.01250#page=8)
- **满分阈值有等价结果。** 在圆周上，原布局处处达到三重覆盖，便能承受一次删除并保持双重覆盖。Czyzowicz 等的容错巡逻结果给出 $`n\ge3`$ 时的满分阈值 $`3/n`$。本文还求出低于阈值时能保住多少长度，以及哪些布局能达到它。[Czyzowicz 等（2017），推论 1](https://people.scs.carleton.ca/~kranakis/Papers/fp-appendix.pdf#page=8)

截至 2026 年 11 月 30 日，在已核对的论文和公开代码中，尚未找到上述部分覆盖分段公式与完整等号分类的直接先例。检索范围、相近模型及可复查的代码查询附在[相关工作笔记](notes/prior-work.md)。

## 运行 Lean

需要 Python 3.10 或更高版本，以及可从命令行运行的 Elan 和 Lake。项目固定 Lean 4.36.0 与 mathlib v4.36.0。从仓库根目录运行以下命令，首次运行需要联网获取依赖和 mathlib 官方缓存。[Elan 安装说明](https://github.com/leanprover/elan#installation) · [项目依赖锁文件](lean/lake-manifest.json)

```sh
cd lean
python3 -B replay_real.py --fetch
```

脚本在临时空目录中重新编译 48 个证明模块，用 `leanchecker` 逐个重放，再检查 65 项主要声明的公理依赖。成功时最后一行为

```text
PASS: 48 modules freshly compiled and kernel-replayed; all 65 main declarations audited.
```

依赖就绪后，在同一目录运行 `python3 -B replay_real.py` 即可再次重放。常规命令 `lake build` 编译全部 50 个项目模块，其中两份独立证明都只导入 `Std`。一份从有限个小段的有理长度及覆盖标签，推出覆盖量与删除损失的不等式。另一份在整数网格上逐格判定，错位双列删去任一条弧后，哪些小格仍被覆盖至少两次。独立重放的 48 个模块中，45 个证明单删结果，3 个证明多删除论证所用的代数引理。这 48 个模块都独立于上述两份文件。[有理分段的界](lean/DoubleHits.lean) · [双列的网格证明](lean/TwoRows.lean)

每次推送或提交拉取请求时，GitHub Actions 都会单独检查这两份证明，再重放上述 48 个模块并核查 65 项声明。另一个任务会从头复核多删证书。[查看 CI 运行记录](https://github.com/Aoireumhal/equal-arc-double-coverage/actions/workflows/lean-replay.yml)

| 要检查的内容 | 入口 |
| --- | --- |
| 任意实数起点的最优值、上界与取等构造 | [第 2–5 节](paper/proof.zh-CN.md#sec-2) · [全窗宽定理](lean/AllWindows.lean#L90) |
| 奇偶布局的全部取等条件 | [奇数](lean/AllOptimalLayouts.lean#L181) · [偶数](lean/EvenOptimalLayouts.lean#L65) |
| 当 $`n=9,15,21,\ldots`$ 时，在给定长度的线段中能达到的最大值 | [第 13 节](paper/proof.zh-CN.md#sec-13) · [容量定理](lean/TripleRowsInterpolation.lean#L194) |
| 网格穷举与连续反例搜索 | [Python 与 Z3 运行说明](code/README.md#中文) · [偶数网格](verification/even-grid.txt) · [九弧空隙](verification/nine-gap.txt) · [奇数等号](verification/odd-equality.txt) |

对九条弧，若允许使用的线段长度 $`L`$ 满足 $`3w\le L\le4w`$ 且 $`w\gt 0`$，Lean 证明了最大值为 $`(L+9w)/4`$。把起点排序并将第一个平移到零后，最优坐标的唯一性由 Z3 单独核验，坐标见论文式（5）。[线段上的最大值](lean/TripleRowsInterpolation.lean#L194) · [九弧计算脚本](code/check_nine_gap.py)

在 `paper/` 目录中运行 `tectonic double-coverage.tex` 可重新编译中文论文，运行 `tectonic double-coverage-en.tex` 可重新编译英文论文。中文排版需安装宋体和黑体，或 Noto Serif CJK SC 与 Noto Sans CJK SC。[中文 LaTeX 源码](paper/double-coverage.tex) · [English LaTeX source](paper/double-coverage-en.tex)

## 许可证

Lean 证明、脚本和构建配置采用 [Apache 2.0](LICENSES/Apache-2.0.txt)。中英文论文、多删附篇、原创插图和说明文字采用 [CC BY 4.0](LICENSES/CC-BY-4.0.txt)。[署名方式和适用范围](LICENSE)

## 发布与验证记录

本项目以 GitHub 研究稿发布。仓库未列出本稿的 arXiv 编号或独立同行评审报告。以下提交可用于追溯公开版本。首次公开前的逐步推导仅在有同期记录时才能还原。

- [独立的覆盖与取等核验](https://github.com/Aoireumhal/equal-arc-double-coverage/commit/6d71d5079009fd05d649fe4e2eafd713dd79bfb4)
- [修正复验在临时目录中找到错误 Lean 程序的问题](https://github.com/Aoireumhal/equal-arc-double-coverage/commit/c9a15b19ba3b43932b8f64bffe921354735d00c5)
- [澄清两行公式并修正手机端分类表的显示](https://github.com/Aoireumhal/equal-arc-double-coverage/commit/4a19be8dbe53280645cf075cc9fa528fab521c0d)

[完整提交历史](https://github.com/Aoireumhal/equal-arc-double-coverage/commits/main/)
