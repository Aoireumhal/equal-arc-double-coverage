# Optimal Double Coverage of a Circle by Equal-Length Arcs Under One Adversarial Deletion

<a name="english"></a><a name="中文"></a>

<sub>等长圆弧在最坏单次删除下的最优双重覆盖 · [阅读完整中文版](README.zh-CN.md)</sub>

Place $`n`$ arcs, each of length $`w`$, on a circle of circumference one. Their starts can be arbitrary real numbers and may coincide. Once the arcs are in place, an adversary removes one whole arc. The score is the length still covered by at least two surviving arcs. Which placement gives the largest score under the worst possible deletion?

The paper gives the exact optimum for every $`n\ge1`$ and $`0\le w\le1`$. It also classifies all optimal layouts at every width, including the transition points, for every positive even $`n`$ and every odd $`n\ge5`$.

[Read the full proof](paper/proof.en.md) · <sub>[中文完整证明](paper/proof.zh-CN.md)</sub> · [Main Lean theorem](lean/AllWindows.lean#L90) · [Kernel replay log](verification/lean-replay.txt)

**AI contribution.** OpenAI’s Codex did most of the proof development, Lean formalization, verification scripting, and drafting in English and Chinese. The project initiator directed the research and requested follow-up investigations.

<sub>证明推导、Lean 形式化、核验脚本与中英文稿件主要由 Codex 完成。项目发起人选题并提出后续问题。</sub>

<a name="七条弧为什么要错开放"></a>

## Why stagger seven arcs?

<sub>七条弧各长 1/10，错位摆放后任删一条仍能保住圆周的 7/30。 [中文详解](README.zh-CN.md#七条弧为什么要错开放)</sub>

Take $`n=7`$ and $`w=1/10`$. In units of $`1/30`$, place the starts at $`0,0,2,3,4,6,6`$. Each arc spans three cells. The three arcs in row A meet end to end. Row B has four starts, and the bottom row T marks the cells with triple coverage.

![Seven arcs cover the first nine cells at least twice. The third, fifth and seventh cells are covered three times.](paper/figures/staggered-rows.png)

All nine cells are covered at least twice. Every arc contains at least one triply covered cell, so deleting it loses at most two cells of double coverage. Deleting any arc in row A loses exactly two. The guarantee is **$`7/30`$**, and no placement can improve it. With equally spaced starts, the distance between neighbors exceeds the arc length, so even the initial double coverage is zero.

**Why is $`7/30`$ the upper bound?** For any layout, let $`D`$ and $`T`$ be the lengths covered at least twice and at least three times, respectively. Deleting arc $`i`$ loses exactly the length $`L_i`$ of its portion covered exactly twice. The worst deletion therefore leaves $`R=D-\max_i L_i`$. Every point covered exactly twice contributes to two deletion losses, so $`\sum_i L_i=2(D-T)`$.

Here the seven arcs have total length $`7w=7/10<1`$, so every layout leaves a gap. Cut there and number the arcs 1 through 7 in order of their starts. Since their lengths are equal, the two arcs covering any point of depth two have consecutive labels. Exactly one label is even, so the losses for arcs 2, 4 and 6 sum to $`D-T`$. One of them loses at least $`(D-T)/3`$, giving $`3R\le 2D+T\le 7w`$. The last inequality counts two layers on the doubly covered region and a third wherever present. Dividing by three gives $`R\le 7/30`$. [Proof for odd numbers of arcs](paper/proof.en.md#sec-4) · [Loss identities in Lean](lean/RealLoss.lean#L56)

<a name="全部窗宽的最优值"></a>

## The optimum at every width

<sub>对五条及以上的奇数条弧，正窗宽低于切换点时错位双列唯一，切换点处恰有两类最优布局。 [中文详解](README.zh-CN.md#全部窗宽的最优值)</sub>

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

## Two deletions and higher coverage depths

After two arbitrary arc deletions, how much of the circle remains covered at least twice? The supplement gives the exact short-width optimum for every number of arcs and six complete diagrams across all widths. Five diagrams treat double coverage with five through nine arcs. The sixth treats triple coverage with six arcs. Fix $`13/5<t<4`$ and take width $`w=t/n`$. For all sufficiently large $`n`$, another placement beats equally spaced starts. The exact optimum at intermediate widths for arbitrary $`n`$ remains open. [Results, proofs and replay instructions](multiple-deletions/README.md) · [English paper](multiple-deletions/短窗结构/circular-arc-deletions.pdf)

<a name="和已有工作的区别"></a>

## Relation to earlier work

<sub>已有文献给出了满覆盖阈值。这里进一步求出阈值以下的精确值，并刻画取等布局。 [中文详解](README.zh-CN.md#和已有工作的区别)</sub>

- Holst studied how much of a circle is covered by at least a prescribed number of random equal arcs. Here the number of arcs is fixed, their starts are chosen, and the objective takes the worst single deletion. [Holst (1980)](https://doi.org/10.2307/3212948)
- Restricting starts to a finite grid gives a special case of the robust set optimization framework of Bogunovic, Zhao and Cevher. Their approximation guarantees depend on structural parameters of the monotone objective and cover a class of non-submodular functions. We obtain exact values and equality conditions on the continuous circle. [Bogunovic et al. (2018), Eq. (2)](https://proceedings.mlr.press/v84/bogunovic18a/bogunovic18a.pdf#page=1)
- Morales-Ponce already split sorted equal intervals into odd and even groups. After cutting the circle at a gap and numbering the intervals in order of their starts, each point covered exactly twice belongs to just one even-indexed interval. Counting deletion losses gives the sharp bound and uniqueness for odd $`n`$ at short widths. [Morales-Ponce, proof of Lemma 8](https://arxiv.org/pdf/1910.01250#page=8)
- The fault-tolerant patrolling result of Czyzowicz et al. yields the full-coverage threshold $`3/n`$ for $`n\ge3`$. Triple coverage everywhere before a deletion guarantees double coverage afterwards. The present paper also determines the length that survives below that threshold and classifies the layouts that attain it. [Czyzowicz et al. (2017), Corollary 1](https://people.scs.carleton.ca/~kranakis/Papers/fp-appendix.pdf#page=8)

As of 30 November 2026, the papers and public code examined had yielded no direct precedent for the piecewise partial-coverage formula together with its full equality classification. The search notes list the related models, sources and reproducible GitHub queries. [Prior-work notes (Chinese)](notes/prior-work.md) · [Section 3](paper/proof.en.md#sec-3)

<a name="运行-lean"></a>

## Running Lean

<sub>可从源码重放 48 个证明模块，并核对 65 项主要声明的公理依赖。 [中文详解](README.zh-CN.md#运行-lean)</sub>

Install Python 3.10 or later and make Elan and Lake available on your command line. The project pins Lean 4.36.0 and mathlib v4.36.0. From the repository root, run the following commands. The first run needs internet access for the pinned dependencies and the official mathlib cache. [Elan installation](https://github.com/leanprover/elan#installation) · [Dependency lockfile](lean/lake-manifest.json)

```sh
cd lean
python3 -B replay_real.py --fetch
```

The script compiles 48 proof modules in an empty temporary directory, replays each with `leanchecker`, and audits the axiom dependencies of 65 main declarations. A successful run ends with

```text
PASS: 48 modules freshly compiled and kernel-replayed; all 65 main declarations audited.
```

Once the dependencies are available, rerun `python3 -B replay_real.py` from the same directory. An ordinary `lake build` compiles all 50 project modules, including two standalone proofs that import only `Std`. One derives coverage and deletion-loss bounds from finitely many cells of rational length. The other identifies exactly which cells of the staggered two-row construction retain double coverage after each deletion on an integer grid. Of the 48 modules in the independent replay, 45 prove the results for one deletion and three prove algebraic lemmas for multiple deletions. They are independent of the two standalone files. [Rational cell bounds](lean/DoubleHits.lean) · [Two-row grid proof](lean/TwoRows.lean)

On every push and pull request, GitHub Actions type-checks both standalone proofs and runs the 48-module replay and 65-declaration audit. A separate job replays the multiple-deletion certificates. [View CI runs](https://github.com/Aoireumhal/equal-arc-double-coverage/actions/workflows/lean-replay.yml)

| What to check | Where to look |
| --- | --- |
| Arbitrary real starts, sharp upper bounds and attaining layouts | [Sections 2–5](paper/proof.en.md#sec-2) · [All-width theorem](lean/AllWindows.lean#L90) |
| All equality cases | [Odd](lean/AllOptimalLayouts.lean#L181) · [Even](lean/EvenOptimalLayouts.lean#L65) |
| Maximum on a line segment of given length for $`n=9,15,21,\ldots`$ | [Section 13](paper/proof.en.md#sec-13) · [Capacity theorem](lean/TripleRowsInterpolation.lean#L194) |
| Independent grid checks and counterexample searches over real inputs | [Running Python and Z3](code/README.md#english) · [Even grids](verification/even-grid.txt) · [Nine-arc gaps](verification/nine-gap.txt) · [Odd equality cases](verification/odd-equality.txt) |

For nine arcs on a segment of length $`L`$, with $`w\gt 0`$ and $`3w\le L\le4w`$, Lean proves the optimum $`(L+9w)/4`$. A separate Z3 check verifies that the maximizing coordinates in Eq. (5) are unique once the starts are sorted and the first is translated to zero. [Segment maximum](lean/TripleRowsInterpolation.lean#L194) · [Nine-arc computation](code/check_nine_gap.py)

From `paper/`, run `tectonic double-coverage-en.tex` to compile the English paper or `tectonic double-coverage.tex` for the Chinese edition. The Chinese edition uses Songti SC and Hiragino Sans GB, with Noto Serif CJK SC and Noto Sans CJK SC as alternatives. [English LaTeX source](paper/double-coverage-en.tex) · <sub>[中文 LaTeX 源码](paper/double-coverage.tex)</sub>

## License

The Lean proofs, scripts and build configuration use [Apache 2.0](LICENSES/Apache-2.0.txt). The papers, including the multiple-deletion supplement, their original figures and the documentation use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). [Attribution and scope](LICENSE)

<sub>Lean 证明及脚本采用 Apache 2.0，论文、原创插图和说明文字采用 CC BY 4.0。</sub>

## Publication and verification history

The manuscript is public on GitHub. This repository lists no arXiv identifier or independent peer-review report for this manuscript. The commits below document public revisions. The first public snapshot sets the limit of what Git history can establish about earlier work.

- [Independent coverage and equality checks](https://github.com/Aoireumhal/equal-arc-double-coverage/commit/6d71d5079009fd05d649fe4e2eafd713dd79bfb4)
- [Fix the replay finding the wrong Lean binary in temporary directories](https://github.com/Aoireumhal/equal-arc-double-coverage/commit/c9a15b19ba3b43932b8f64bffe921354735d00c5)
- [Clarify the two-row formula and fit classification tables to mobile screens](https://github.com/Aoireumhal/equal-arc-double-coverage/commit/4a19be8dbe53280645cf075cc9fa528fab521c0d)

[Full commit history](https://github.com/Aoireumhal/equal-arc-double-coverage/commits/main/)
