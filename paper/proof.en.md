# Optimal Double Coverage of a Circle by Equal-Length Arcs Under One Adversarial Deletion

[中文版](proof.zh-CN.md) · [LaTeX source](double-coverage-en.tex) · [Project README](../README.md)

Extremal combinatorial geometry · Research draft · 30 November 2026

Credit the [project and its contributors](https://github.com/Aoireumhal/equal-arc-double-coverage). The manuscript and original figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Attribution and scope](../LICENSE)

**AI contribution.** OpenAI's Codex carried out most of the work on this project, including developing the proofs, formalizing them in Lean, writing the verification scripts, and drafting both editions of the paper. The project initiator chose the research direction and proposed further cases to investigate.

**Abstract.** Place $`n`$ arcs of length $`w`$ on a circle of circumference one, allowing their starting points to coincide. After the worst single deletion, how much of the circle can be guaranteed to retain at least two layers of coverage? We give the exact answer for every $`n\ge1`$ and $`0\le w\le1`$. For odd $`n=2m+1\ge5`$ and sufficiently small positive $`w`$, the optimum is $`(m-1+1/m)w`$. Two staggered rows of intervals give the unique optimal layout up to rotation and relabeling. Equally spaced starts attain the optimum from an explicit threshold onward. We classify all optimal layouts for odd $`n\ge5`$ and every positive even $`n`$. Coincident pairs occur at short widths for even $`n`$. Six arcs also admit three families of optimal layouts with gaps. At intermediate widths an optimal spacing sequence can have least period six. For nine arcs of width $`3/10`$, layouts with a positive gap have supremum $`37/40`$, and each such layout scores strictly below it.

**Keywords.** circular arcs, worst-case deletion, multiple coverage, higher-order circular spacings

**Contents**

- [1. Problem and example](#sec-1) · [2. Exact optimum](#sec-2) · [3. Previous work](#sec-3)
- [4. Upper bounds](#sec-4) · [5. Sharp constructions](#sec-5)
- [6. Odd equality cases](#sec-6) · [7. Period-three gaps](#sec-7) · [8. Even classification](#sec-8)
- [9. Six arcs](#sec-9) · [10. Four arcs and periodic gaps](#sec-10)
- [11. Gapped nine-arc layouts](#sec-11) · [12. Containing length and exact span](#sec-12) · [13. Interpolation](#sec-13)
- [Appendix A. Verification and code](#sec-a) · [References](#references)

<a name="sec-1"></a>

## 1. The problem and a seven-arc example

Let $`\mathbb{T}=\mathbb{R}/\mathbb{Z}`$, and let $`\mu`$ denote normalized arc length. A layout $`P=(x_1,\ldots,x_n)`$ determines the labelled arcs $`I_i=[x_i,x_i+w)`$ modulo 1. Define

<a name="eq-1"></a>

**(1)**

```math
\begin{aligned}
R(P,w)&=\min_{1\le j\le n}\mu\biggl\{y\in\mathbb{T}: \\
&\qquad\sum_{i\ne j}\mathbf{1}_{I_i}(y)\ge2\biggr\}, \\
V_n(w)&=\max_{P\in\mathbb{T}^n} R(P,w).
\end{aligned}
```

The same label is deleted over the entire circle. If an event occurs at a uniformly distributed phase, [(1)](#eq-1) gives the guaranteed probability of observing it at least twice after any one failure specified in advance. Translating an arc by $`\delta`$ changes it by a symmetric difference of length at most $`2|\delta|`$. Thus, for fixed $`w`$, the objective is continuous in the layout and attains its maximum by compactness.

### Example 1

Take $`n=7,\ w=1/10`$. In units of $`1/30`$, place the starts at $`0,0,2,3,4,6,6`$. Each of the first nine cells has at least two coverings, and each arc contains at least one cell with a third covering. A deletion costs at most two cells, and some deletions cost exactly two. Hence $`R=7/30`$, whereas the equally spaced layout scores zero. Theorem 1 shows that $`7/30`$ is optimal.

<a name="fig-1"></a>

![Seven labelled arcs in two staggered rows, with three triply covered cells.](figures/staggered-rows.png)

**Figure 1.** The seven arcs form two rows $`A,B`$, and each arc is three cells long. The four arcs in $`B`$ are drawn alternately on two lines to show their overlaps. The bottom row $`T`$ marks the three cells covered three times. Only the covered part of the circle is shown.

<a name="sec-2"></a>

## 2. The exact optimum

### Theorem 1

For every positive integer $`n`$ and every $`0\le w\le1`$, the following values and layouts solve [(1)](#eq-1). For $`n=2m+1\ge5`$, write

```math
\begin{aligned}
a&=m-1+\frac1m, \\
u&=\frac{m(2m-1)}{(2m+1)(m^2-1)}, \\
B(w)&=(n-2)(w-1/n), \\
C(w)&=1-6/n+2w.
\end{aligned}
```

Let $`U`$ denote the layout with $`n`$ equally spaced starts. The two indexed lists below give the starts of $`A_w`$. Their multiset union counts each entry, including repeated starts.

<a name="eq-2"></a>

**(2)**

```math
A_w=E_w\uplus O_w,
```

```math
E_w=\{jw\}_{j=0}^{m-1},
```

```math
O_w=\{j(1-1/m)w\}_{j=0}^{m}.
```

| Odd numbers of arcs: optimum and an attaining layout |
| --- |
| $`0\le w\le u`$<br>$`V_n(w)=aw`$ · Staggered rows $`A_w`$ |
| $`u\le w\le2/n`$<br>$`V_n(w)=B(w)`$ · Equally spaced $`U`$ |
| $`2/n\le w\le3/n`$<br>$`V_n(w)=C(w)`$ · Equally spaced $`U`$ |
| $`3/n\le w\le1`$<br>$`V_n(w)=1`$ · Equally spaced $`U`$ |

Adjacent formulas agree at their common endpoint. For $`n=5`$, $`u=2/5`$ and the second interval reduces to a point.

### Even and small cases

For even $`n\ge6`$ and $`0\le w\le 2/n`$, the optimum is $`V_n(w)=(n/2-1)w`$. Place two arcs at each of $`n/2`$ equally spaced starts. On the next two intervals the values are again $`C(w)`$ and $`1`$, both attained by $`U`$. For $`n=4`$,

```math
V_4(w)=
 \begin{cases}
 w,&0\le w\le1/2,\\
 2w-1/2,&1/2\le w\le3/4,\\
 1,&3/4\le w\le1.
 \end{cases}
```

Four coincident arcs attain the first branch, and equally spaced starts attain the other two. For $`n=3`$, three coincident arcs give $`V_3(w)=w`$. Finally, $`V_1(w)=V_2(w)=0`$.

### The transition for seven arcs

For $`n=7`$, the first two lines $`7w/3`$ and $`5(w-1/7)`$ meet at $`w=15/56`$ with common value $`5/8`$. From that width onward, the equally spaced layout is optimal. At $`w=3/7`$ it covers the whole circle at least twice after any one failure.

<a name="fig-2"></a>

![Piecewise linear optimum for seven arcs, with breakpoints at 15/56, 2/7 and 3/7.](figures/seven-value.png)

**Figure 2.** The three breakpoints of $`V_7(w)`$. The vertical axis gives the fraction of the circle still covered at least twice after the worst deletion. The rightmost horizontal segment extends to $`w=1`$.

<a name="sec-3"></a>

## 3. Relation to previous work

### Random arcs and backup coverage

Holst [\[1\]](#ref-1) placed equal arcs at random on the unit circle, studied the length covered by at least $`m`$ arcs, and obtained the limiting distribution of the number of arcs needed to cover a prescribed fraction. We use the same length statistic, choose the arc positions deterministically, and minimize the payoff over single deletions. Hogan and ReVelle [\[2\]](#ref-2) and Fadda et al. [\[3\]](#ref-3) used second or higher levels of service coverage to measure redundancy in facility location models. Their measures count coverage for a given set of facilities. We evaluate double coverage separately for each choice of a single failed arc across the whole circle.

### Adversarial failures and set optimization

O'Hanley and Church [\[4\]](#ref-4) studied the placement of facilities followed by the loss of the most critical subset. Their coverage payoff requires at least one surviving facility. Bogunovic, Zhao, and Cevher [\[5\]](#ref-5) (Eq. (2)) considered the finite-ground-set objective

```math
\max_{|S|\le n}\ \min_{\substack{E\subseteq S\\|E|\le\tau}}f(S\setminus E).
```

Setting $`\tau=1`$, taking $`f`$ to be the arc length covered at least twice, and providing $`n`$ labelled copies of each candidate location gives the finite-candidate version of our problem. Monotonicity allows the designer to use the full budget and the adversary to delete exactly one arc. For a uniform grid of $`M`$ candidate locations, let $`V_{n,M}`$ denote the optimum. Then

```math
0\le V_n(w)-V_{n,M}(w)\le (n-1)/M .
```

Indeed, rounding each start to the nearest grid point changes its arc by a symmetric difference of length at most $`1/M`$. For any fixed deletion, the success region changes only within the union of the $`n-1`$ remaining symmetric differences. The estimate holds for every deletion, hence also for their minimum. The general model gives the objective, and Theorem 1 determines its continuous limit and layouts that attain it.

### Equally spaced layouts and the parity argument

Frasca et al. [\[6\]](#ref-6) (§4.2) proved an optimality result for equally spaced sensors on a circle. They average over failure sets, with cost given by the maximum distance from a point to its nearest surviving sensor. We fix the service radius, measure the arc length on which the second-nearest surviving facility is within that radius, and take the worst choice of failed label.

Morales-Ponce [\[7\]](#ref-7) (§5, proof of Lemma 8) explicitly grouped ordered equal intervals by parity. In his double cover, both the odd and the even groups cover the prescribed high-priority points. His objective concerns patrol idle time on the unit interval. Section 4 uses the same geometric fact together with the observation that **a point covered exactly twice contributes to the deletion loss of exactly one even-indexed arc**. Integrating the coverage depth then gives the sharp short-arc bound for odd $`n`$. Section 6 recovers the entire configuration from the equality conditions.

### Double tilings and partial multicoverage

When $`nw=2`$ and the depth is constantly two, the periodically extended interval indicators give a twofold translational tiling of the line, as in the general framework of [Kolountzakis and Lev](https://arxiv.org/abs/2009.09410). In the [partial interval multicover](https://ira.lib.polyu.edu.hk/bitstream/10397/118385/1/1-s2.0-S0304397526002173-main.pdf) of Li et al., one selects as few of the given intervals as possible to meet the demands of a prescribed number of discrete points. Our requirement of a guaranteed total arc length of double coverage after every single deletion admits families of optimal six-arc layouts with gaps.

### Common surviving region and guaranteed length

A [public manuscript on sensor coverage certificates](https://github.com/anaxia-research/sensor-resilience-certificates/blob/a3c0ed20133431a30fed5c1d76c95c0dd147372a/paper/failures.tex#L11-L31) studies which points retain coverage under every admissible failure. Let $`S_j`$ be the region still covered twice after deleting arc $`j`$. In our model the common surviving length is $`\mu(\bigcap_j S_j)`$, and the guaranteed length is $`\min_j\mu(S_j)`$. For example, place a pair of coincident arcs on each of two segments with disjoint interiors, each of length $`0<w\le1/2`$. After any deletion the other pair still covers length $`w`$ twice, yet the intersection of the doubly covered regions over all deletions has measure zero.

<a name="sec-4"></a>

## 4. Upper bounds

Write $`H(y)=\sum_i\mathbf{1}_{I_i}(y)`$ for the coverage depth, and let $`D=\mu\{H\ge2\}`$, $`T=\mu\{H\ge3\}`$, and $`L_i=\mu(I_i\cap\{H=2\})`$. The depth is constant between consecutive endpoints. Deleting arc $`i`$ removes exactly $`L_i`$ from the doubly covered length. Hence

<a name="eq-3"></a>

**(3)**

```math
\begin{gathered}
R=D-\max_i L_i, \\
\sum_{i=1}^n L_i=2(D-T), \\
\int_{\mathbb{T}} H\,d\mu=nw .
\end{gathered}
```

A discrete algorithm also records points of depth two by interval label. An [implementation of CF1132C](https://github.com/EndlessCheng/codeforces-go/blob/999db232c9e0b59796f41f8cfdba87c7421fed49/main/1100-1199/1132C.go#L25-L46) counts, for each pair of labels, the grid points covered by those two intervals alone. It then deletes two of the given intervals to maximize the number of points still covered at least once. Equation [(3)](#eq-3) sums the loss of doubly covered length for each single deletion.

### Lemma 1 (odd layouts with a gap)

Let $`n=2m+1\ge5`$. If the original layout leaves a nonempty open arc uncovered, then $`R\le aw`$. For $`m\ge3`$ the sharper bound is $`mR\le(m-3)\min(mw,1)+nw`$. For five arcs, $`2R\le\min(2w,1)+w`$.

Cut the circle inside the gap and number the intervals from left to right by their starts, breaking ties arbitrarily. Since their lengths are equal, the labels covering any point other than an endpoint are consecutive. By the parity argument (see [\[7\]](#ref-7), proof of Lemma 8), every point covered at least twice lies in an even-indexed interval, and each point covered exactly twice lies in exactly one such interval. Consequently,

<a name="eq-4"></a>

**(4)**

```math
\begin{gathered}
D\le mw, \\
\sum_{i\ \mathrm{even}}L_i=D-T, \\
mR\le(m-1)D+T .
\end{gathered}
```

We also have $`D\le1`$ and $`2D+T\le nw`$. For $`m\ge3`$,

```math
\begin{aligned}
mR&\le (m-3)D+(2D+T) \\
&\le (m-3)\min(mw,1)+nw \\
&\le maw.
\end{aligned}
```

For $`m=2`$, every three consecutive labels among the five include label $`3`$, so $`T\le w`$ and $`2R\le\min(2w,1)+w`$. For $`m>3`$ and $`w>1/m`$, the sharper bound is strictly below $`aw`$. For example, with $`n=9,\ w=3/10`$, it lowers the bound for layouts with a gap from $`39/40`$ to $`37/40`$. The equally spaced layout has no gap and attains $`14/15`$. $`\square`$

### Lemma 2 (layouts without a gap)

Let $`n\ge4`$. If almost every point is covered at least once, then $`R\le B(w)`$ and $`R\le C(w)`$. For $`n\ge5`$, equality in the first bound requires depth $`1`$ or $`2`$ almost everywhere, and equality in the second requires depth $`2`$ or $`3`$ almost everywhere. Both require all $`L_i`$ to be equal.

Delete an arc uniformly at random. Given initial depth $`j`$, the probability $`h(j)`$ that a point remains doubly covered is $`0`$, $`1-2/n`$, or $`1`$ according as $`j<2`$, $`j=2`$, or $`j\ge3`$. The worst deletion gives at most the average. For every integer $`j\ge1`$,

```math
\begin{gathered}
h(j)\le(1-2/n)(j-1), \\
h(j)\le 1-6/n+2j/n .
\end{gathered}
```

Integration gives both bounds. For $`n\ge5`$, checking the integer depths at which each affine function equals $`h`$ gives the stated depth conditions. Equation [(3)](#eq-3) shows when the worst deletion equals the average. $`\square`$

### A bound for every layout

For $`n\ge6`$, join $`(0,0),(2,1-2/n),(3,1)`$ by line segments and extend the graph horizontally to the right. The resulting function $`F`$ is a concave majorant of $`h`$, with successive slopes $`1/2-1/n`$ and $`2/n`$ before the horizontal segment. Jensen's inequality gives

```math
R\le \int h(H)\,d\mu\le F(nw).
```

The right-hand side is $`(n/2-1)w`$ for $`nw\le2`$, $`C(w)`$ for $`2\le nw\le3`$, and $`1`$ for $`nw\ge3`$. When $`n=6`$ the first two slopes coincide.

<a name="sec-5"></a>

## 5. Sharp constructions and proof of Theorem 1

### Staggered rows

Let $`n=2m+1`$ and $`0<w\le u`$, and measure lengths in units of $`w`$. The first row in [(2)](#eq-2) has starts $`0,1,\ldots,m-1`$, and the second has starts $`j(1-1/m)`$. Each row covers $`[0,m]`$ up to endpoints. In the second row, the intervals with indices $`i-1`$ and $`i`$ overlap on

```math
\begin{aligned}
J_i&=[i-i/m,\ i-(i-1)/m] \\
&\subseteq [i-1,i],\quad 1\le i\le m.
\end{aligned}
```

Each $`J_i`$ has length $`1/m`$. Every arc in the first row contains one $`J_i`$. In the second row each end arc contains one, and each interior arc contains two. Up to endpoints these intervals form the entire triply covered set. Thus a deletion costs at most $`1-1/m`$, and deleting any first-row arc incurs exactly this loss. Restoring the original scale gives

```math
R(A_w,w)=mw-(1-1/m)w=aw .
```

Since $`u\le2/n<1/m`$, the support has length $`mw<1`$ and the construction fits on the circle.

### Equally spaced starts and paired arcs

The depth of the equally spaced layout $`U`$ is $`\lfloor nw\rfloor`$ or $`\lceil nw\rceil`$ almost everywhere. By rotational symmetry all $`L_i`$ are equal. For $`1\le nw\le2`$, we have $`D=nw-1,T=0`$, so [(3)](#eq-3) gives $`R=B(w)`$. For $`2\le nw\le3`$ the set of depth exactly two has length $`3-nw`$, giving $`R=1-2(3-nw)/n=C(w)`$. For $`nw\ge3`$ the score is one.

For even $`n\ge6`$ with $`nw\le2`$, place two arcs at each of $`n/2`$ equally spaced points. The arcs at distinct starts have disjoint interiors. Initially $`(n/2)w`$ is covered twice, and every deletion costs exactly $`w`$. This layout attains the concave upper bound of Section 4.

### Comparing the branches

For odd $`n\ge5`$ and $`w\le 2/n`$, Lemmas 1 and 2 apply according as the layout has a gap or covers the circle. They give $`R\le\max\{aw,B(w)\}`$. The two lines meet at $`u`$. At $`w=1/n`$ we have $`aw>B(w)`$, and at $`w=2/n`$ we have $`B(w)-aw=(1-2/m)/n\ge0`$. The slope of $`B`$ is strictly larger than $`a`$. Thus $`1/n<u\le2/n`$, and the two constructions attain the upper bound on their respective intervals. At $`w=0`$ we have $`R=0`$ directly. For $`n\ge6`$ and $`nw\ge2`$ the equally spaced layout already attains the concave bound.

### The remaining small cases

For $`n=5,w\ge2/5`$, a layout with a gap satisfies $`R\le3w/2\le2w-1/5=C(w)`$, and Lemma 2 gives the same upper bound when there is no gap. Together with $`R\le1`$ this proves the formula. For $`n=4`$, cut at a gap and delete the rightmost interval. Any point covered twice by the three remaining ordered intervals lies in the middle one, so $`R\le w`$. Without a gap, $`R\le2w-1/2`$. Taking the larger of these bounds and capping it at $`1`$ gives the values attained by four coincident arcs or by equally spaced starts on the corresponding intervals. With $`n=3`$, each deletion leaves two arcs of intersection length at most $`w`$, attained when all three coincide. For $`n\le2`$, at most one arc survives. This proves Theorem 1. $`\square`$

<a name="sec-6"></a>

## 6. All equality cases for odd numbers of arcs

### Theorem 2

Let $`n=2m+1\ge5`$. Order the starts cyclically and extend them by $`x_{i+n}=x_i+1`$. Write $`g_i=x_{i+1}-x_i`$ for the forward gaps, allowing $`g_i=0`$. The table lists all optimal layouts up to rotation and relabeling.

| Odd numbers of arcs: necessary and sufficient conditions |
| --- |
| $`w=0`$<br>Any layout |
| $`0<w<u`$<br>$`A_w`$ only |
| $`w=u`$<br>Exactly the two classes $`A_w`$ and $`U`$ |
| $`u<w\le2/n`$<br>$`U`$ only (this range is empty for $`n=5`$) |
| $`2/n<w<3/n`$<br>$`g_{i+3}=g_i`$ and $`g_i+g_{i+1}\le w`$ for every $`i`$ |
| $`w=3/n`$<br>$`g_i+g_{i+1}+g_{i+2}=3/n`$ for every $`i`$ |
| $`3/n<w\le1`$<br>$`g_i+g_{i+1}+g_{i+2}\le w`$ for every $`i`$ |

### Rigidity in the presence of a gap

Suppose $`w>0`$ and a gapped layout attains $`aw`$. For $`m\ge4`$, the coefficient $`m-3`$ in Lemma 1 is positive. Equality forces $`D=mw`$ and $`2D+T=nw`$; the even-indexed arcs have disjoint interiors. For $`m=2`$, equality requires $`D=2w`$ and $`T=w`$, with the same conclusion. For $`m=3`$, we initially get only $`2D+T=7w`$, ruling out depth one and depth at least four on sets of positive length. After cutting at the gap, the first and last starts must each be doubled: $`x_1=x_2`$ and $`x_6=x_7`$. If $`x_4<x_2+w`$, arcs $`1,2,3,4`$ would overlap just to the right of $`x_4`$; if $`x_6<x_4+w`$, arcs $`4,5,6,7`$ would likewise overlap. The three even-indexed arcs thus have disjoint interiors and their union is the doubly covered set up to endpoints. Hence $`D=3w`$.

In all three cases $`D=mw`$, $`T=w`$, and the depth is $`0`$, $`2`$, or $`3`$ almost everywhere. The mean loss $`(D-T)/m`$ over the even-indexed arcs equals the maximum loss $`D-aw`$, so each of them contains length $`w/m`$ of triple coverage.

Write $`p_0,\ldots,p_{m-1}`$ for the even-indexed starts and $`q_0,\ldots,q_m`$ for the interleaved odd-indexed starts, so $`q_j\le p_j\le q_{j+1}`$. Only the odd arcs starting at $`q_j,q_{j+1}`$ can meet $`[p_j,p_j+w)`$: since the even arcs have disjoint interiors, earlier odd arcs end by $`p_j`$ and later ones start at or after $`p_j+w`$. The overlap $`[q_{j+1},q_j+w)`$ lies entirely in the even arc, where it accounts for all triple coverage. Its length $`w/m>0`$ gives

```math
q_{j+1}-q_j=w-w/m,\qquad 0\le j<m.
```

A single outermost start at either end would leave positive length at depth one. Thus $`p_0=q_0`$, $`p_{m-1}=q_m`$. The $`m-1`$ spacings $`p_{j+1}-p_j`$ are each at least $`w`$ and sum to $`q_m-q_0=(m-1)w`$, so each equals $`w`$. Up to translation these are the two rows in [(2)](#eq-2), which attain equality by Section 5.

### A nonuniform optimum

For $`n=9`$, $`w=1/4`$, take the starts

```math
(0,3,7,12,15,19,24,27,31)/36 .
```

The gaps repeat $`(3,4,5)/36`$ three times. The largest two-step span is $`(4+5)/36=w`$. This layout satisfies the row for $`2/n<w<3/n`$, and each deletion leaves double coverage of length $`5/6=C(1/4)`$. Thus the two-step bound must allow equality.

<a name="sec-7"></a>

## 7. From equal spacing to gaps of period three

### Shorter arcs and the crossover

For $`0<w<u`$, the inequality $`B(w)<aw`$ excludes gapless layouts, leaving $`A_w`$ alone by Section 6. If $`u\le w\le2/n`$ and a gapless layout attains $`B(w)`$, Lemma 2 forces $`H\in\{1,2\}`$ almost everywhere and all $`L_i`$ equal. Since $`g_i\le w`$, the forward overlap of arcs $`i,i+1`$ has length $`e_i=w-g_i`$ and depth exactly two almost everywhere. Each point of depth two belongs to a unique consecutive pair in the periodic ordering. Hence

```math
\begin{gathered}
L_i=e_{i-1}+e_i, \\
L_i=L_{i+1}\ \Longrightarrow\ e_{i-1}=e_{i+1}.
\end{gathered}
```

Since $`n`$ is odd, steps of two visit every index. All $`e_i`$ are equal, so $`g_i=1/n`$. For $`u<w\le2/n`$ the gapped bound is strictly smaller. At $`w=u`$ exactly two classes attain the optimum: $`A_w`$, with a gap, and $`U`$, without one.

### Depths two and three

Suppose $`2/n<w<3/n`$. For $`n\ge7`$ the second affine majorant in Lemma 2 exceeds $`h(0)`$ strictly at $`j=0`$, so no gapped layout attains $`C(w)`$. For $`n=5`$ the same follows from $`3w/2<2w-1/5`$. Equality requires $`H\in\{2,3\}`$ almost everywhere and all $`L_i`$ equal.

Depth at least $`k`$ almost everywhere is equivalent to $`x_{i+k}-x_i\le w`$ for every $`i`$ (here $`k=2,3`$). If a span exceeds $`w`$, only the $`k-1`$ intervening arcs can cover $`(x_i+w,x_{i+k})`$. Conversely, on each nonempty $`[x_j,x_{j+1})`$, the inequality $`x_{j+1}-x_{j-k+1}\le w`$ keeps the last $`k`$ starts active. Zero gaps cause no difficulty.

In particular $`g_i+g_{i+1}\le w`$. Subtract both triple overlaps from the forward overlap of arcs $`i,i+1`$. Since no quadruple overlap has positive length, the length covered by this pair alone is

```math
\begin{aligned}
e_i&=(w-g_i)-(w-g_{i-1}-g_i) \\
&\quad -(w-g_i-g_{i+1}) \\
&=g_{i-1}+g_i+g_{i+1}-w.
\end{aligned}
```

Again $`L_i=e_{i-1}+e_i`$, so oddness forces all $`e_i`$ equal. The sum of every three consecutive gaps is constant, hence $`g_{i+3}=g_i`$. Conversely, period three makes every three-gap sum equal to $`3/n>w`$, excluding depth four; the bound on two-gap sums guarantees depth at least two. All $`e_i`$ are equal, so the mean and worst deletion scores agree. This proves sufficiency. All gaps are equal if $`3\nmid n`$, whereas three different gap values are possible if $`3\mid n`$.

### Full coverage

The threshold $`3/n`$ also arises in patrolling. Czyzowicz et al. [\[8\]](#ref-8) (Corollary 1) determine the optimal idle time on Eulerian graphs. On a circle of circumference one, $`n\ge3`$ equally spaced robots moving in the same direction at unit speed achieve worst idle time $`3/n`$ under up to two failures. Coverage after any two deletions and double coverage after any one deletion are each equivalent to original triple coverage everywhere up to endpoints. Their corollary thus gives our full-coverage threshold. Theorem 1 gives the optimal partial coverage below it.

Indeed, the set of points of depth at most two lies in the union of the failure sets for the finitely many deletions. If it has positive length, some fixed deletion fails on positive length. Conversely, a triply covered point remains doubly covered after every deletion. Thus the spacing criterion gives full coverage exactly when every three-gap sum is at most $`w`$. At $`w=3/n`$ these sums average $`3/n`$, so each equals $`3/n`$. At $`w=0`$ every layout scores zero. This proves Theorem 2. $`\square`$

<a name="sec-8"></a>

## 8. Classification for even numbers of arcs

Reduce the starts modulo one, sort them as $`x_i`$, and extend by $`x_{i+n}=x_i+1`$. Write

```math
\begin{gathered}
g_i=x_{i+1}-x_i, \\
s_i=x_{i+2}-x_i, \\
t_i=x_{i+3}-x_i.
\end{gathered}
```

Indices are cyclic and zero gaps are allowed. Each row gives a necessary and sufficient condition on the starts. All tables identify layouts up to rotation and relabeling; the gap sequence retains multiplicities.

### Theorem 3 (even $`n\ge8`$)

The optimal layouts at each width are as follows.

| Width | All optimal layouts |
| --- | --- |
| $`w=0`$ | Any layout. |
| $`0<w<2/n`$ | $`n/2`$ pairs of coincident arcs, with successive pair starts at least $`w`$ apart. |
| $`w=2/n`$ | $`s_i=w`$ for every $`i`$. |
| $`2/n<w<3/n`$ | $`s_i\le w\le t_i`$ and $`t_{i+2}=t_i`$ for every $`i`$. |
| $`w=3/n`$ | $`t_i=3/n`$ for every $`i`$. |
| $`3/n<w<1`$ | $`t_i\le w`$ for every $`i`$. |
| $`w=1`$ | Any layout. |

### Short arcs and twofold tilings

For $`n>6`$ the first line of the concave majorant in Section 4 touches the mean deletion payoff only at depths $`0`$ and $`2`$. Equality thus holds exactly when $`H\in\{0,2\}`$ almost everywhere: every arc then has depth two almost everywhere along it, and each deletion loses $`w`$. Absence of triple coverage is equivalent to $`s_i\ge w`$. Absence of single coverage means that any adjacent positive gaps $`a,b`$ satisfy $`a+b\le w`$. Indeed, the part covered only by arc $`i`$ runs from $`\max(x_i,x_{i-1}+w)`$ to $`\min(x_i+w,x_{i+1})`$ if the latter exceeds the former.

If all $`g_i>0`$, then all $`s_i=w`$, whence $`nw=2`$ by summation. Strictly below this threshold there must be a zero gap. The next gap must be at least $`w`$, and the one after that must be zero. Iterating gives the paired layout. At $`nw=2`$, the inequalities $`s_i\ge w`$ and $`\sum_i s_i=2`$ force $`s_i=w`$ for every $`i`$. Conversely, this gives constant double coverage. The gaps alternate between $`a,b\ge0`$ with $`a+b=w`$, including the limiting case of coincident rows.

### Intermediate widths and full coverage

At intermediate widths, equality requires depths in $`\{2,3\}`$ almost everywhere and equal deletion losses. The depth condition is equivalent to $`s_i\le w\le t_i`$. If $`e_i`$ is the length covered by arcs $`i,i+1`$ alone, then $`e_i=t_{i-1}-w`$, and deleting $`i`$ loses $`e_{i-1}+e_i`$. These sums are constant exactly when $`e_{i+2}=e_i`$. Full coverage after every deletion requires original depth at least three almost everywhere, equivalently $`t_i\le w`$. At the threshold, $`\sum_i t_i=3`$ forces equality term by term. $`\square`$

<a name="sec-9"></a>

## 9. Six arcs: optimal layouts with a gap

### Theorem 4

For six arcs the optimum is $`2w`$ throughout $`0<w<1/2`$. The table classifies all equality cases by the presence or absence of an uncovered gap of positive length. At $`w=0`$ every layout is optimal.

| Six arcs: all optimal layouts by width |
| --- |
| $`0<w<1/3`$<br>**With a gap** · Families below<br>**Without a gap** · No optimum |
| $`w=1/3`$<br>**With a gap** · Families below<br>**Without a gap** · $`s_i=1/3`$ |
| $`1/3<w<1/2`$<br>**With a gap** · Families below<br>**Without a gap** · $`s_i\le w\le t_i`$ and $`t_{i+2}=t_i`$ |
| $`w=1/2`$<br>**With a gap** · None<br>**Without a gap** · $`t_i=1/2`$ |
| $`1/2<w\le1`$<br>**With a gap** · None<br>**Without a gap** · $`t_i\le w`$ (automatic at $`w=1`$) |

Cut at a gap and translate the first start to $`0`$. In each family the last start plus $`w`$ must be strictly less than $`1`$, precisely the condition that this cut leaves a gap of positive length.

1. Three separated pairs: $`(0,0,a,a,b,b)`$ with $`a\ge w,\ b-a\ge w`$.
2. Two triple starts: $`(0,0,0,b,b,b)`$ with $`b\ge w`$.
3. Four distinct starts: $`(0,0,a,w,a+w,a+w)`$ with $`0<a<w`$.

### Proof

For six arcs the two lines of the concave majorant coincide. Equality is equivalent to depths in $`\{0,2,3\}`$ almost everywhere and equal deletion losses. Without a gap we recover the two span inequalities and the loss condition from Section 8. Since $`\sum_i s_i=2`$, this requires $`w\ge1/3`$; at $`w=1/3`$ all $`s_i=w`$, and the converse holds.

With a gap, single coverage is forbidden at either end, so the starts have the form $`(0,0,a,c,b,b)`$. Excluding depth four gives $`c\ge w`$ and $`b\ge a+w`$. If $`a=c`$ we get the first family. If $`a<c`$, excluding single coverage near the two middle starts gives $`a=0`$ or $`c=w`$, and $`c=b`$ or $`b=a+w`$. These alternatives leave precisely the three families listed, with coincident endpoints included in the first two. In the first family any deletion preserves two pairs; in the second it preserves double coverage on the arcs from both triple starts. In the third, the triply covered intervals are $`[a,w)`$ and $`[a+w,2w)`$. Each label meets the triply covered set in length $`w-a`$. Double coverage originally has length $`2w+a`$, so each deletion loses $`a`$ and leaves $`2w`$. At and above $`1/2`$ the triple-coverage criterion applies. $`\square`$

For example, at $`w=1/3`$ put three arcs at each of $`0,1/2`$. Every deletion leaves double coverage of length $`2/3`$; the remaining $`1/3`$ is always uncovered. This explains the six-arc exception to the twofold tiling at $`nw=2`$ for even $`n\ge8`$.

<a name="fig-3"></a>

![Six arcs with starts 0, 0, 1/6, 1/3, 1/2 and 1/2. The depth in successive sixths is 2, 3, 2, 3, 2, 0.](figures/six-arc-family.png)

**Figure 3.** The six labels in the third family at $`w=1/3,\ a=1/6`$. The first and last rows each contain two coincident arcs.

<a name="sec-10"></a>

## 10. Four arcs, semicircles and periodic gaps

### Theorem 5

With two arcs every layout is optimal and scores zero. For four arcs the classification is as follows.

| Four arcs: all optimal layouts by width |
| --- |
| $`w=0`$ or $`w=1/2`$<br>Any layout. |
| $`0<w<1/2`$<br>At most two distinct starts, or all starts in a closed arc of length $`w`$. |
| $`1/2<w<3/4`$<br>Gaps $`a,b,a,b`$, with $`a+b=1/2`$ and $`\max(a,b)\le1-w`$. |
| $`w=3/4`$<br>Four equally spaced starts only. |
| $`3/4<w\le1`$<br>Every $`g_i\ge1-w`$ (automatic at $`w=1`$). |

### Proof

After deletion three arcs remain. Let $`h_1,h_2,h_3`$ be their cyclic gaps and write $`[v]_+=\max(v,0)`$. Splitting the integral at the three starts gives the surviving double-coverage length

```math
\sum_{j=1}^3\big([w-h_j]_+-[h_j-(1-w)]_+\big).
```

Deleting a start merges its two adjacent gaps. For $`0<w<1/2`$ the sum is at most $`w`$, with equality precisely if some $`h_j=0`$ or some $`h_j\ge1-w`$. Suppose all four original gaps are below $`1-w`$. If just one gap is zero, deleting either coincident arc leaves three positive gaps all below $`1-w`$. If all four are positive, every deletion would have to merge gaps to a length at least $`1-w`$; the merged gaps for opposite deletions sum to $`1<2(1-w)`$. Conversely, two zero gaps or a gap of at least $`1-w`$ ensure equality for every deletion. At $`w=1/2`$ each summand is $`1/2-h_j`$, giving $`1/2`$ for every layout.

For $`1/2<w<3/4`$, set $`q(h)=[h-(1-w)]_+-[h-w]_+`$. The three-arc formula becomes $`3w-1-\sum q(h_j)`$. Use $`q(h)+q(1-h)=2w-1`$ to add the scores for deletions two indices apart. With $`V=2w-1/2`$ and $`R_i`$ the score after deleting $`i`$, optimality gives $`2V\le R_i+R_{i+2}`$, while $`R_i+R_{i+2}=2V-\sum_jq(g_j)\le2V`$. Hence $`\sum_i q(g_i)=0`$, or $`g_i\le1-w`$ for all $`i`$. Each merged gap $`h`$ must now satisfy $`q(h)\le w-1/2`$, equivalently $`h\le1/2`$. The opposite merged gap is its complement, so both equal $`1/2`$. Substitution proves sufficiency. Full coverage requires $`t_i\le w`$, equivalently $`g_{i+3}\ge1-w`$. $`\square`$

### Eight and twelve arcs

For even numbers of arcs in the intermediate-width case of Section 8, the three-step spans have period two. Taking successive differences gives $`g_{i+6}=g_i`$. If $`\gcd(n,6)=2`$, the gaps alternate between $`a,b`$ with $`a+b=2/n`$, and $`\min(a,b)\ge w-2/n`$ is necessary and sufficient. For $`n=8`$, $`w=5/16`$, alternating $`1/16,3/16`$ gives $`7/8`$ after each deletion. Period six can be necessary: for $`n=12`$, $`w=1/5`$, repeat $`(9,10,10,11,8,12)/120`$ twice. The three-step spans alternate between $`29/120`$ and $`31/120`$. All twelve deletions score $`9/10`$, and the gap sequence has least positive period six.

<a name="sec-11"></a>

## 11. The supremum for nine arcs with a gap

### Theorem 6

Let $`n=9`$ and $`w=3/10`$. Among layouts that leave a gap of positive length before any deletion,

```math
\sup R=\frac{37}{40},\qquad R<\frac{37}{40}.
```

If the original layout must leave a contiguous uncovered arc of length at least $`\delta`$, the maximum is attained for every $`0<\delta\le7/10`$ and equals

```math
\begin{gathered}
\max R= \\
\begin{cases}\tfrac{37}{40}-\tfrac{\delta}{4},&0<\delta\le\tfrac{1}{10},\\ 1-\delta,&\tfrac{1}{10}\le\delta\le\tfrac{7}{10}.\end{cases}
\end{gathered}
```

A single arc of width $`3/10`$ precludes a longer gap. Without a gap requirement, Theorem 1 gives the maximum $`14/15`$, which exceeds $`37/40`$ by $`1/120`$.

### Upper bound

Cutting at the gap and translating places all nine intervals in a segment of length $`L=1-\delta`$, so $`D\le L`$. By [(4)](#eq-4) in Section 4, $`4R\le3D+T`$. Together with $`2D+T\le9w`$ and $`R\le D`$, this gives

```math
R\le\min\bigl\{L,(L+9w)/4\bigr\}.
```

For $`w\le L\le9/10`$ the minimum is $`L`$. Place three arcs at each of $`0,(L-w)/2,L-w`$. Their union is $`[0,L)`$, and at least two arcs remain at each start after any one deletion, so the score is $`L`$.

### A family approaching the supremum

For $`9/10\le L\le1`$, set $`t=L-3w`$ and take the nine starts

<a name="eq-5"></a>

**(5)**

```math
\begin{gathered}
0,\ 0,\ \tfrac34t,\ w,\ w+\tfrac12t, \\
w+t,\ 2w+\tfrac14t,\ 2w+t,\ 2w+t.
\end{gathered}
```

For every $`0\le t\le w`$, these intervals cover every point of $`[0,3w+t)`$ at least twice on the line. When $`3w+t\le1`$, they also fit on the unit circle. Number the arcs from $`0`$ to $`8`$. Reading the cells between consecutive endpoints from left to right gives the label sets below. If two endpoints coincide, the intervening cell has length zero.

```math
\begin{gathered}
01,\ 012,\ 23,\ 234,\ 34,\ 345, \\
45,\ 456,\ 56,\ 678,\ 78.
\end{gathered}
```

For example, $`012`$ denotes arcs $`0,1,2`$. Deleting label $`i`$ loses precisely the cells of depth two containing $`i`$. Subtracting their lengths gives

```math
\begin{gathered}
(R_0,\ldots,R_8) \\
{}=3w\mathbf{1}+\tfrac14t(1,1,2,1,2,1,2,1,1).
\end{gathered}
```

Thus $`R=3w+t/4`$. Taking $`t=1/10-\delta`$ attains the bound for $`0<\delta\le1/10`$. For $`\delta=1/1000`$ the guaranteed length is $`3699/4000`$. As $`\delta\downarrow0`$, it approaches $`37/40`$. In the limit the starts are $`(0,0,3,12,14,16,25,28,28)/40`$. These arcs still admit a common cut and cover the whole circle at least twice. With arbitrary circular layouts the maximum is $`14/15`$. $`\square`$

<a name="sec-12"></a>

## 12. Containing length and exact span

For nine width-$`w`$ intervals on the line, with starts in increasing order (ties allowed), let $`L`$ be the length of the available segment. The actual span from the first start to the last end is $`S=x_8-x_0+w`$. A circle cut at a gap of length at least $`\delta`$ gives $`S\le L=1-\delta`$. Even at $`L=1`$, there must be a single rotation after which each arc has a representative $`[a_i,a_i+w)`$ with $`0\le a_i`$ and $`a_i+w\le1`$.

### Theorem 7

For $`0\le w\le L`$, the maximum guaranteed length subject to $`S\le L`$ is

```math
F_9(w,L)=\min\left\{L,\ \frac{L+9w}{4},\ \frac{13w}{4}\right\}.
```

For $`L\le3w`$, three triples of coincident starts attain the first term. For $`3w\le L\le4w`$, [(5)](#eq-5) with $`t=L-3w`$ attains the second. For $`L\ge4w`$, setting $`t=w`$ attains the third, the bound $`aw`$ of Lemma 1. On the unit circle, for $`0\le w<1`$, the supremum over layouts with a positive gap is $`F_9(w,1)`$, by letting $`L`$ approach $`1`$ from below. It is attained exactly when $`4w<1`$. If $`4w\ge1`$, every feasible $`L<1`$ has $`F_9(w,L)<F_9(w,1)`$. At $`w=1`$ there are no layouts with a gap.

If the span is prescribed exactly, the preceding constructions use the full span $`S`$ for $`w\le S\le4w`$. The maximum is $`(17w-S)/4`$ for $`4w\le S\le5w`$, and $`3w`$ for $`S\ge5w`$.

<a name="fig-4"></a>

![The segment-budget optimum plateaus at 13/4 in width units; the exact-span optimum falls to 3 before its plateau.](figures/nine-span.png)

**Figure 4.** The horizontal coordinate is $`u=L/w`$ for the solid curve and $`u=S/w`$ for the dashed curve. They coincide for $`1\le u\le4`$.

### Proof for the decreasing branch

Write $`B_j=I_{2j}`$ and $`A_j=I_{2j+1}`$. After deleting $`A_j`$, any twice-covered point outside the other three $`A`$ intervals must lie in $`B_j\cap B_{j+1}`$, since the original labels covering a point are consecutive. Set $`b_j=x_{2j+2}-x_{2j}`$. Then $`R\le3w+[w-b_j]_+`$ for each $`j`$. The four $`b_j`$ sum to $`S-w`$, so one is at least $`(S-w)/4`$. This gives $`R\le(17w-S)/4`$ for $`4w\le S\le5w`$ and $`R\le3w`$ for $`S\ge5w`$.

For $`4w\le S\le5w`$, put $`b=(S-w)/4`$, $`x_{2j}=jb`$ and $`x_{2j+1}=jw`$. The four $`A`$ intervals tile $`[0,4w)`$. Since $`b\le w`$, the five $`B`$ intervals cover $`[0,S)`$, giving $`D\ge4w`$. For $`0\le j<4`$, the overlap $`B_j\cap B_{j+1}`$ lies in $`A_j`$ and has length $`w-b`$. Each label therefore covers a triply covered subset of length at least $`w-b`$, a zero lower bound when $`b=w`$. Each deletion costs at most $`b`$, giving $`R\ge4w-b`$. For $`S\ge5w`$, three arcs at each of $`0,w,S-w`$ attain $`3w`$. $`\square`$

<a name="sec-13"></a>

## 13. Interpolation with a common endpoint order

### Theorem 8

Suppose $`n=2m+1=3k\ge9`$, so $`n=9,15,21,\ldots`$. Place $`n`$ intervals of length $`w`$ in a segment of length $`L\ge w\ge0`$, allowing translation of the whole layout. The maximum guaranteed length after one deletion is

```math
F_n(w,L)=\min\left\{
\begin{aligned}
&L,\\
&\frac{(m-3)L+nw}{m},\\
&\left(m-1+\frac1m\right)w
\end{aligned}
\right\}.
```

The three terms apply on $`L\le kw`$, $`kw\le L\le mw`$, and $`L\ge mw`$, respectively. Equation [(4)](#eq-4) gives the upper bound for every odd $`n=2m+1`$ with $`m\ge3`$. The constructions below use $`3\mid n`$. For example, with fifteen arcs of width $`1/6`$ on the unit circle, the supremum with a positive gap is $`13/14`$.

### Interpolation lemma

Klee [\[9\]](#ref-9) considers the length of a union of given intervals. Sorting their endpoints expresses that length as a sum of covered cell lengths. After deleting label $`j`$, we count the cells with at least two surviving labels. Consider two labelled layouts of equal-length intervals whose starts and ends admit a common weak order. The interpolated starts $`x_i(z)=(1-z)a_i+zb_i`$, $`0\le z\le1`$, give the same interpolation of the ends and preserve this order. After a fixed deletion, the active labels on each positive-length cell between consecutive endpoints are determined by the order of the start and end events. Resolve ties using the common order. Any resulting cell of zero length contributes zero. The double-coverage length for each deletion is therefore the same weighted average of its lengths in the two layouts. Taking the minimum over labels gives at least the weighted average of the two guarantees.

### Constructions

For $`L\le kw`$, space $`k`$ triples of coincident starts evenly across $`[0,L-w]`$, including both endpoints. Successive triples are at distance at most $`w`$, so the whole segment remains twice covered after one deletion. For $`L\ge mw`$, the staggered rows of Section 5 span $`mw`$ and attain the third term. At the endpoints of the middle range use

```math
\begin{gathered}
a_i=\lfloor i/3\rfloor w, \\
b_{2j}=j(w-w/m), \\
b_{2j+1}=jw .
\end{gathered}
```

Both layouts satisfy $`x_{i+2}\le x_i+w`$ and $`x_i+w\le x_{i+3}`$ whenever the respective indices exist. For $`a_i`$ this follows from integer division by three. For $`b_i`$, substitute the two parities of $`i`$. Starts and ends are separately ordered, so these inequalities supply a common weak order of all endpoints. For $`kw\le L\le mw`$ and $`w>0`$, take $`z=(L-kw)/(mw-kw)`$. The interpolated span is $`L`$. Interpolating the guarantees $`kw`$ and $`(m-1+1/m)w`$ gives $`((m-3)L+nw)/m`$, attaining the upper bound. For $`w=0`$, $`R=0`$. $`\square`$

### Scoring by coverage depth

Cohen et al. [\[10\]](#ref-10) (§1) assign integer demands and rewards to given points and study both exact-demand and threshold rewards for a choice of candidate intervals. For a fixed layout and deletion here, take one point in each positive-length endpoint cell, assign it the cell length as weight and set its demand to two. The weight reaching the threshold is exactly the surviving double-coverage length. Rational weights can be scaled to integers. In the interpolation lemma, the endpoint order fixes the surviving labels on each cell while its weight varies with the starts. We found neither the nine-arc value nor these three-branch formulas in the sources examined.

<a name="sec-a"></a>

## Appendix A. Formal verification and related code

### Lean proofs

We use Lean 4.36.0 and mathlib v4.36.0. Theorem 1 is formalized for all parameters in `exact_value_all_windows`. For odd $`n`$, `odd_all_optimal_layouts` proves both directions in all seven cases of Theorem 2. For even $`n`$, `even_all_optimal_layouts` proves the classifications of Theorems 3–5 at every width. Starts may be arbitrary real numbers, and distinct labels may coincide. Every deletion score is the Lebesgue measure of the actual double-coverage set. The declaration `gap_cap_real` and its five-arc counterpart prove the strengthened bound in Lemma 1. The formal proofs also cover the nine-arc supremum with a gap, the maximum for a prescribed gap, the two additional branches for an exact span, and the line-segment maximum in Theorem 8.

### Independent calculations

We recomputed each deletion length from the spacings of the surviving starts. For $`n=5,7,9,11,13,15`$, Z3 searched for counterexamples over real phases and widths. All 41 nonempty regimes and boundary cases returned `unsat`. For even $`n`$, an endpoint sweep tested 373,198 grid layout–width pairs and 6,951 further candidates and perturbations in the middle regime, comparing the deletion scores with the classification in each case. For $`w>0`$ and $`0\le t\le w`$, a separate real linear arithmetic query verified that [(5)](#eq-5) is the unique sorted layout with first start zero that attains the bound for an available segment of length $`3w+t`$. The accompanying code replays this uniqueness check.

### GitHub search

As of 30 November 2026, we had completed 21 signed-in, site-wide GitHub code searches, including a positive control on a known file. Ishat-E-Rabban and Tokekar [\[11\]](#ref-11) (Eq. (1)) choose one trajectory per robot. An adversary then removes at most $`\alpha`$ trajectories to minimize the weight of the targets in the surviving union. Setting $`\alpha=1`$ gives the failure order in [(1)](#eq-1). For a fixed set $`S`$ of surviving arcs after deletion, write $`f(S)`$ for its double-coverage length. For two coincident arcs $`a,b`$ of width $`w>0`$, we have $`f(\{a\})=f(\{b\})=0`$ and $`f(\{a,b\})=w`$. Thus $`f`$ need not be submodular. In addition to the work in Sections 3 and 4, we examined their code for [adversarial single coverage](https://github.com/ierabban/rcm/blob/9a0b70104cd87bb91ad458b60e54b5f62663d149/rcm.cpp#L303-L340) and a separate implementation of [backup facility coverage](https://github.com/apulverizer/pyspatialopt/blob/80281b2f8cc980886e53c667230dd086c5e6fd46/pyspatialopt/models/covering.py#L380-L440) on discrete targets. We also searched 2,207 Lean files in a pinned revision of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/d0fda0934a9d758a213534fe0c14936c4386f777). We found neither the partial-coverage formulas nor the full odd equality classification in the material examined. Searches on multiple tilings, partial interval multicover and tolerance of point deletion did not locate the complete even classification of Theorems 3–5. Of the two additional code queries, one combined the nine-arc fraction with double coverage and the circle, returning two unrelated files. The other combined six or even numbers of arcs with double coverage and one deletion, returning no files.

### Replay

The declarations below are in `lean/`. The replay script compiles the project sources in an empty directory and checks each compiled module with `leanchecker`.

| Result and Lean declaration |
| --- |
| **Even classifications (Thms. 3–5)**<br>`even_all_optimal_layouts` |
| **Odd gap bound (Lemma 1)**<br>`gap_cap_real`,<br>`five_gap_cap_real` |
| **Nine-arc supremum, unattained (Thm. 6)**<br>`nine_three_tenths_supremum` |
| **Prescribed uncovered arc (Thm. 6)**<br>`nine_three_tenths_gap_tradeoff` |
| **Nine-arc supremum and attainment for all widths (Thm. 7)**<br>`nine_gapped_isLUB`,<br>`nine_gapped_attained_iff` |
| **Last two exact-span branches (Thm. 7)**<br>`descending_max`,<br>`plateau_max` |
| **Odd multiples of three (Thm. 8)**<br>`tripleRows_capacity_max` |

<a name="references"></a>

## References

<a name="ref-1"></a>

**[1]** L. Holst. On multiple covering of a circle with random arcs. *Journal of Applied Probability*, 17 (1980), 284–290. [doi:10.2307/3212948](https://doi.org/10.2307/3212948).

<a name="ref-2"></a>

**[2]** K. Hogan and C. ReVelle. Concepts and applications of backup coverage. *Management Science*, 32 (1986), 1434–1444. [doi:10.1287/mnsc.32.11.1434](https://doi.org/10.1287/mnsc.32.11.1434).

<a name="ref-3"></a>

**[3]** E. Fadda, D. Manerba and R. Tadei. How to locate services optimizing redundancy: A comparative analysis of $`K`$-Covering Facility Location models. *Socio-Economic Planning Sciences*, 94 (2024), 101938. [doi:10.1016/j.seps.2024.101938](https://doi.org/10.1016/j.seps.2024.101938).

<a name="ref-4"></a>

**[4]** J. R. O'Hanley and R. L. Church. Designing robust coverage networks to hedge against worst-case facility losses. *European Journal of Operational Research*, 209 (2011), 23–36. [doi:10.1016/j.ejor.2010.08.030](https://doi.org/10.1016/j.ejor.2010.08.030).

<a name="ref-5"></a>

**[5]** I. Bogunovic, J. Zhao and V. Cevher. Robust maximization of non-submodular objectives. *Proceedings of AISTATS*, PMLR 84 (2018), 890–899. [PMLR](https://proceedings.mlr.press/v84/bogunovic18a.html).

<a name="ref-6"></a>

**[6]** P. Frasca, F. Garin, B. Gerencsér and J. M. Hendrickx. Optimal one-dimensional coverage by unreliable sensors. *SIAM Journal on Control and Optimization*, 53 (2015), 3120–3140. [doi:10.1137/140968094](https://doi.org/10.1137/140968094).

<a name="ref-7"></a>

**[7]** O. Morales-Ponce. Optimal patrolling of high priority segments while visiting the unit interval with a set of mobile robots. *Theoretical Computer Science*, 911 (2022), 1–18. The 2019 preprint gives the [proof of Lemma 8 in §5](https://arxiv.org/pdf/1910.01250#page=8). [doi:10.1016/j.tcs.2022.01.046](https://doi.org/10.1016/j.tcs.2022.01.046).

<a name="ref-8"></a>

**[8]** J. Czyzowicz, L. Gasieniec, A. Kosowski, E. Kranakis, D. Krizanc and N. Taleb. When patrolmen become corrupted: Monitoring a graph using faulty mobile robots. *Algorithmica*, 79 (2017), 925–940. [authors' version, Corollary 1](https://people.scs.carleton.ca/~kranakis/Papers/fp-appendix.pdf#page=8). [doi:10.1007/s00453-016-0233-9](https://doi.org/10.1007/s00453-016-0233-9).

<a name="ref-9"></a>

**[9]** V. Klee. Can the measure of $`\bigcup_{i=1}^{n}[a_i,b_i]`$ be computed in less than $`O(n\log n)`$ steps? *The American Mathematical Monthly*, 84(4) (1977), 284–285. [doi:10.1080/00029890.1977.11994336](https://doi.org/10.1080/00029890.1977.11994336).

<a name="ref-10"></a>

**[10]** R. Cohen, M. Gonen, A. Levin and S. Onn. On nonlinear multi-covering problems. *Journal of Combinatorial Optimization*, 33(2) (2017), 645–659. [authors' version](https://u.cs.biu.ac.il/~cohenr5/publications/nlc-joco.pdf). [doi:10.1007/s10878-015-9985-4](https://doi.org/10.1007/s10878-015-9985-4).

<a name="ref-11"></a>

**[11]** Md. Ishat-E-Rabban and P. Tokekar. Failure-resilient coverage maximization with multiple robots. *IEEE Robotics and Automation Letters*, 6(2) (2021), 3894–3901. [doi:10.1109/LRA.2021.3067275](https://doi.org/10.1109/LRA.2021.3067275). [arXiv:2007.02204](https://arxiv.org/abs/2007.02204).
