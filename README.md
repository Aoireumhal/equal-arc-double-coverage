# 单次失效下等长圆弧的最优双重覆盖

*Optimal double coverage of a circle after one arc fails*

[中文说明](#中文) · [English README](#english)

**AI 参与说明。** 本仓库的大部分工作由 OpenAI 的 AI 工具 Codex 完成，包括证明推导、Lean 形式化、核验脚本和中英文论文的撰写。项目发起人选定研究方向，并提出进一步要研究的情形。

**AI contribution.** OpenAI’s Codex carried out most of the work on this repository, including developing the proofs, formalizing them in Lean, writing the verification scripts, and drafting both language editions. The project initiator chose the research direction and proposed further cases to investigate.

| 论文 / Manuscript | PDF | LaTeX |
| --- | --- | --- |
| 中文 | [阅读中文论文](paper/double-coverage.pdf) | [中文源码](paper/double-coverage.tex) |
| English | [Read the paper in English](paper/double-coverage-en.pdf) | [English source](paper/double-coverage-en.tex) |

## 中文

在周长为 1 的圆上放置 $`n`$ 条长度都为 $`w`$ 的弧，起点可以取任意实数，也可以重合。布局排好后，删去其中一条，量出圆上仍被至少两条弧覆盖的总长度。对手可以挑选损失最大的一条。怎样放置这 $`n`$ 条弧，能让剩下的双重覆盖尽可能长？

本文给出每个 $`n\ge 1`$、每个 $`0\le w\le 1`$ 的精确最优值，并刻画所有正偶数 $`n`$ 和奇数 $`n\ge5`$ 在各个窗宽及临界点的全部最优布局。

[Lean 主定理](lean/AllWindows.lean#L90) · [核验日志](verification/lean-replay.txt)

### 七条弧为什么要错开放

取 $`n=7`$、$`w=1/10`$。以 $`1/30`$ 为一格，七条弧分别从 $`0,0,2,3,4,6,6`$ 起步，每条长三格。图中 A 列首尾相接，B 列从四处起步；底行 T 标出恰好三条弧重叠的格子。

![七弧错位布局，两列共同覆盖前九格，三重覆盖出现在第 3、5、7 格](paper/figures/staggered-rows.png)

前九格都有双重覆盖。每条弧至少含一格三重覆盖，所以删一条最多损失两格；删去 A 列任意一条恰好损失两格。这个布局保证 **$`7/30`$**，也是所有布局能保证的最大值。同样七条弧若等距放置，因为弧长小于相邻起点间距，双重覆盖长度为零。

### 全部窗宽的最优值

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

### 和已有工作的区别

- **覆盖量已有先例。** Holst 研究随机等长弧覆盖圆周，衡量被给定数目以上圆弧覆盖的长度。这里固定弧数，自由选择起点，并对单条失效取最坏值。[Holst（1980）](https://doi.org/10.2307/3212948)
- **删去一个元素的优化框架已有先例。** 把起点限制在有限网格后，本问题是 Bogunovic、Zhao 与 Cevher 的鲁棒集合优化模型的特例。该文对一类单调集合函数给出依赖结构参数的近似保证，其中包括某些非次模函数。本文在连续圆周上求出可取到的精确值及取等条件。[Bogunovic 等（2018），式（2）](https://proceedings.mlr.press/v84/bogunovic18a/bogunovic18a.pdf#page=1)
- **奇偶分组也有直接先例。** Morales-Ponce 已将排序后的等长区间按奇偶编号分组。这里在空隙处剪开圆周，按起点从小到大编号。每个恰被两条弧覆盖的点只落在一条偶序弧中，据此可以算出各条弧被删时的损失，从而得到奇数短窗的锐界及唯一性。[Morales-Ponce，引理 8 的证明](https://arxiv.org/pdf/1910.01250#page=8)
- **满分阈值有等价结果。** 在圆周上，原布局处处达到三重覆盖，便能承受一次删除并保持双重覆盖。Czyzowicz 等的容错巡逻结果给出 $`n\ge3`$ 时的满分阈值 $`3/n`$。本文还求出低于阈值时能保住多少长度，以及哪些布局能达到它。[Czyzowicz 等（2017），推论 1](https://people.scs.carleton.ca/~kranakis/Papers/fp-appendix.pdf#page=8)

截至 2026 年 11 月 30 日，在已核对的论文和公开代码中，尚未找到上述部分覆盖分段公式与完整等号分类的直接先例。检索范围、相近模型及可复查的代码查询附在[相关工作笔记](notes/prior-work.md)。

### 运行 Lean

需要 Python 3.10 或更高版本，以及可从命令行运行的 Elan 和 Lake。项目固定 Lean 4.36.0 与 mathlib v4.36.0。从仓库根目录运行以下命令，首次运行需要联网获取依赖和 mathlib 官方缓存。[Elan 安装说明](https://github.com/leanprover/elan#installation) · [项目依赖锁文件](lean/lake-manifest.json)

```sh
cd lean
python3 -B replay_real.py --fetch
```

脚本在临时空目录中重新编译 45 个连续几何证明模块，用 `leanchecker` 逐个重放，再检查 57 项主要声明的公理依赖。成功时最后一行为

```text
PASS: 45 modules freshly compiled and kernel-replayed; all 57 main declarations audited.
```

依赖就绪后，在同一目录运行 `python3 -B replay_real.py` 即可再次重放。若要常规构建全部 47 个 Lean 模块，运行 `lake build`。纸笔证明、形式化与计算核对可分别从以下位置进入。

| 要检查的内容 | 入口 |
| --- | --- |
| 任意实数起点的最优值、上界与取等构造 | [论文源码，第 2–5 节](paper/double-coverage.tex#L53) · [全窗宽定理](lean/AllWindows.lean#L90) |
| 奇偶布局的全部取等条件 | [奇数](lean/AllOptimalLayouts.lean#L181) · [偶数](lean/EvenOptimalLayouts.lean#L65) |
| 当 $`n=9,15,21,\ldots`$ 时，在给定长度的线段中能达到的最大值 | [论文源码，第 13 节](paper/double-coverage.tex#L358) · [容量定理](lean/TripleRowsInterpolation.lean#L194) |
| 网格穷举与连续反例搜索 | [Python 与 Z3 运行说明](code/README.md) · [偶数网格](verification/even-grid.txt) · [九弧空隙](verification/nine-gap.txt) · [奇数等号](verification/odd-equality.txt) |

对九条弧，若允许使用的线段长度 $`L`$ 满足 $`3w\le L\le4w`$ 且 $`w\gt 0`$，Lean 证明了最大值为 $`(L+9w)/4`$。把起点排序并将第一个平移到零后，最优坐标的唯一性由 Z3 单独核验，坐标见论文式（5）。[线段上的最大值](lean/TripleRowsInterpolation.lean#L194) · [九弧计算脚本](code/check_nine_gap.py)

在 `paper/` 目录中运行 `tectonic double-coverage.tex` 可重新编译中文论文，运行 `tectonic double-coverage-en.tex` 可重新编译英文论文。中文排版需安装宋体和黑体，或 Noto Serif CJK SC 与 Noto Sans CJK SC。

## English

Place $`n`$ arcs, each of length $`w`$, on a circle of circumference one. Their starts can be arbitrary real numbers and may coincide. Once the arcs are in place, an adversary removes one whole arc. The score is the length still covered by at least two surviving arcs. Which placement gives the largest score under the worst possible deletion?

The paper gives the exact optimum for every $`n\ge1`$ and $`0\le w\le1`$. It also classifies all optimal layouts at every width, including the transition points, for every positive even $`n`$ and every odd $`n\ge5`$. [Main Lean theorem](lean/AllWindows.lean#L90) · [Kernel replay log](verification/lean-replay.txt)

### Why stagger seven arcs?

Take $`n=7`$ and $`w=1/10`$. In units of $`1/30`$, place the starts at $`0,0,2,3,4,6,6`$. Each arc spans three cells. The three arcs in row A meet end to end. Row B has four starts, and the bottom row T marks the cells with triple coverage.

![Seven arcs cover the first nine cells at least twice. The third, fifth and seventh cells are covered three times.](paper/figures/staggered-rows.png)

All nine cells are covered at least twice. Every arc contains at least one triply covered cell, so deleting it loses at most two cells of double coverage. Deleting any arc in row A loses exactly two. The guarantee is **$`7/30`$**, and no placement can improve it. With equally spaced starts, the distance between neighbors exceeds the arc length, so even the initial double coverage is zero.

### The optimum at every width

Let $`V_n(w)`$ be the greatest length a layout can guarantee after its worst deletion. For odd $`n=2m+1\ge5`$, set

$$
a=m-1+\frac{1}{m},\qquad u=\frac{m(2m-1)}{(2m+1)(m^2-1)}.
$$

| Arc width | $`V_n(w)`$ | A layout attaining it |
| --- | --- | --- |
| $`0\le w\le u`$ | $`aw`$ | Two rows starting at $`iw`$ for $`0\le i\lt m`$ and $`j(1-1/m)w`$ for $`0\le j\le m`$ |
| $`u\le w\le 2/n`$ | $`(n-2)(w-1/n)`$ | Equally spaced starts |
| $`2/n\le w\le 3/n`$ | $`1-6/n+2w`$ | Equally spaced starts |
| $`3/n\le w\le 1`$ | $`1`$ | Equally spaced starts |

For $`0\lt w\lt u`$, the staggered rows are unique up to rotation and relabeling. At $`w=u`$ there are exactly two optimal layouts up to these symmetries, the staggered rows and the equally spaced starts. For five arcs, $`u=2/5`$ and the second interval reduces to a point. [Classification for odd numbers of arcs](lean/AllOptimalLayouts.lean#L181)

For **even $`n\ge6`$** and $`0\le w\le2/n`$, the optimum is $`(n/2-1)w`$. Place two arcs at each of $`n/2`$ equally spaced starts to attain it. The last two rows of the table apply at larger widths. If $`n\ge8`$ and $`0\lt w\lt 2/n`$, every optimal layout consists of coincident pairs, with consecutive pairs starting at least $`w`$ apart around the circle. Six arcs admit three families of optimal layouts with gaps, described in Section 9. [Classification for even numbers of arcs](lean/EvenOptimalLayouts.lean#L65)

For the smallest sizes, $`V_1=V_2=0`$ and $`V_3(w)=w`$. For four arcs the values on $`[0,1/2]`$, $`[1/2,3/4]`$, and $`[3/4,1]`$ are $`w`$, $`2w-1/2`$, and $`1`$, respectively.

**Requiring a gap changes the answer.** For nine arcs of width $`3/10`$, the unrestricted maximum is $`14/15`$. If a positive-length arc of the circle must stay uncovered, scores approach $`37/40`$ arbitrarily closely, but no such layout attains it. Requiring a gap of length at least $`\delta`$, with $`0\lt \delta\le7/10`$, gives an attained maximum of $`\min\{1-\delta,\,37/40-\delta/4\}`$. [Supremum](lean/NineGapValue.lean#L101) · [Prescribed gap](lean/NineGapValue.lean#L109)

### Relation to earlier work

- Holst studied how much of a circle is covered by at least a prescribed number of random equal arcs. Here the number of arcs is fixed, their starts are chosen, and the objective takes the worst single deletion. [Holst (1980)](https://doi.org/10.2307/3212948)
- Restricting starts to a finite grid gives a special case of the robust set optimization framework of Bogunovic, Zhao and Cevher. Their approximation guarantees depend on structural parameters of the monotone objective and cover a class of non-submodular functions. We obtain exact values and equality conditions on the continuous circle. [Bogunovic et al. (2018), Eq. (2)](https://proceedings.mlr.press/v84/bogunovic18a/bogunovic18a.pdf#page=1)
- Morales-Ponce already split sorted equal intervals into odd and even groups. After cutting the circle at a gap and numbering the intervals in order of their starts, each point covered exactly twice belongs to just one even-indexed interval. Counting deletion losses gives the sharp bound and uniqueness for odd $`n`$ at short widths. [Morales-Ponce, proof of Lemma 8](https://arxiv.org/pdf/1910.01250#page=8)
- The fault-tolerant patrolling result of Czyzowicz et al. yields the full-coverage threshold $`3/n`$ for $`n\ge3`$. Triple coverage everywhere before a deletion guarantees double coverage afterwards. The present paper also determines the length that survives below that threshold and classifies the layouts that attain it. [Czyzowicz et al. (2017), Corollary 1](https://people.scs.carleton.ca/~kranakis/Papers/fp-appendix.pdf#page=8)

As of 30 November 2026, the papers and public code examined had yielded no direct precedent for the piecewise partial-coverage formula together with its full equality classification. The search notes list the related models, sources and reproducible GitHub queries. [Prior-work notes (Chinese)](notes/prior-work.md) · [Paper source, Section 3](paper/double-coverage-en.tex#L89)

### Running Lean

Install Python 3.10 or later and make Elan and Lake available on your command line. The project pins Lean 4.36.0 and mathlib v4.36.0. From the repository root, run the following commands. The first run needs internet access for the pinned dependencies and the official mathlib cache. [Elan installation](https://github.com/leanprover/elan#installation) · [Dependency lockfile](lean/lake-manifest.json)

```sh
cd lean
python3 -B replay_real.py --fetch
```

The script compiles 45 continuous-geometry proof modules in an empty temporary directory, replays each with `leanchecker`, and audits the axiom dependencies of 57 main declarations. A successful run ends with

```text
PASS: 45 modules freshly compiled and kernel-replayed; all 57 main declarations audited.
```

Once the dependencies are available, rerun `python3 -B replay_real.py` from the same directory. For an ordinary build of all 47 Lean modules, run `lake build`.

| What to check | Where to look |
| --- | --- |
| Arbitrary real starts, sharp upper bounds and attaining layouts | [Paper source, Sections 2–5](paper/double-coverage-en.tex#L51) · [All-width theorem](lean/AllWindows.lean#L90) |
| All equality cases | [Odd](lean/AllOptimalLayouts.lean#L181) · [Even](lean/EvenOptimalLayouts.lean#L65) |
| Maximum on a line segment of given length for $`n=9,15,21,\ldots`$ | [Paper source, Section 13](paper/double-coverage-en.tex#L357) · [Capacity theorem](lean/TripleRowsInterpolation.lean#L194) |
| Independent grid checks and counterexample searches over real inputs | [Running Python and Z3](code/README.md) · [Even grids](verification/even-grid.txt) · [Nine-arc gaps](verification/nine-gap.txt) · [Odd equality cases](verification/odd-equality.txt) |

For nine arcs on a segment of length $`L`$, with $`w\gt 0`$ and $`3w\le L\le4w`$, Lean proves the optimum $`(L+9w)/4`$. A separate Z3 check verifies that the maximizing coordinates in Eq. (5) are unique once the starts are sorted and the first is translated to zero. [Segment maximum](lean/TripleRowsInterpolation.lean#L194) · [Nine-arc computation](code/check_nine_gap.py)

From `paper/`, run `tectonic double-coverage-en.tex` to compile the English paper or `tectonic double-coverage.tex` for the Chinese edition. The Chinese edition uses Songti SC and Hiragino Sans GB, with Noto Serif CJK SC and Noto Sans CJK SC as alternatives.
