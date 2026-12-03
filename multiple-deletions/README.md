# Coverage after several arc deletions

Take a circle of circumference one. Place $n$ labeled arcs of common width $w$. After an adversary removes $k$ labels, score the length still covered by at least $s$ arcs. Write $V_{n,k,s}(w)$ for the largest score guaranteed over all placements. The main examples here have $k=s=2$. [English paper](短窗结构/circular-arc-deletions.pdf) · [中文全宽相图与证明](全宽相图/证明.md)

## When are equally spaced starts optimal?

Write $t=nw$ and $m=\lfloor n/2\rfloor$. For $0\le t\le2$ and $n\ge7$, two deletions give the following exact double-coverage guarantee.

$$
V_{n,2,2}(w)=
\begin{cases}
(m-2)w & n\text{ even},\\
\max\{(m-2+2/m)w,\ (n-4)(w-1/n)\} & n\text{ odd}.
\end{cases}
$$

For even $n$, coincident pairs with disjoint supports attain the bound. For odd $n$, two interlaced rows and the equally spaced layout give the two terms. For $n=4,5,6$ the short-width coefficients of $w$ are $1,1,4/3$. [Short-width proof and finite cases](短窗结构/任意条数.md) · [Six-arc geometric proof](短窗结构/证明.md)

For $n\ge10$ and $2\le t\le5/2$, equally spaced starts give the optimum $1-(10-3t)/n$. For every fixed $13/5<t<4$, a competing placement beats equally spaced starts for all sufficiently large $n$. At $t\ge4$, equispacing ensures double coverage everywhere after any two deletions. The transition for general large $n$ in $5/2<t\le13/5$ remains open, as does the exact optimum across the intermediate range for arbitrary $n$. [Intermediate-width bounds](短窗结构/中高宽度.md) · [Periodic construction](短窗结构/周期极限.md) · [Extension to 13/5](短窗结构/首次转变.md) · [Explicit bounds on the number of arcs](短窗结构/足量条数.md)

## Six exact diagrams for all widths

For double coverage, the certificates cover $n=5,6,7,8,9$. They also cover triple coverage at $n=6$. All six allow arbitrary real starting positions, coincident endpoints, and every $0\le w\le1$. With five arcs and two deletions the optimum is $w$ through width $3/5$, then $2w-3/5$ through $4/5$, then one. With nine arcs there are nine affine pieces. [All six tables](全宽相图/证明.md) · [Explicit optimal layouts for two nine-arc pieces](全宽相图/九弧显式布局.md)

Fix the cyclic order of starts and ends. The lengths surviving each deletion become affine functions of the starts and width. Each order gives a rational polytope. Its projection onto width and guaranteed score gives the local value. For any fixed $(n,k,s)$, the upper envelope is piecewise affine in $w$ with rational slopes and breakpoints. Continuity follows by changing the width by $h$. This alters each surviving arc on a set of length $|h|$, so any deletion score changes by at most $(n-k)|h|$. The same bound holds after taking the minimum over deletions and the maximum over layouts. At each rational width some optimal layout has rational starting positions. Ties come from the closed faces, where the intervening arc pieces have zero length. A rational feasible layout gives each endpoint of a local optimum, and a nonnegative rational combination of the original inequalities certifies the matching upper bound. The checker enumerates every cyclic order and computes the upper envelope. For nine arcs it checks 15,172 order classes. [Order model](全宽相图/order_model.py) · [Rational verifier](全宽相图/verify.py)

## Other deletion budgets and coverage depths

Near the full-coverage threshold $(k+s)/n$, modular spacing constraints identify exact values and equality cases in several parameter families. When the relevant step and the number of starts share a divisor, optimal layouts can split into clusters. The written proofs give the geometric reduction. Three Lean modules prove the finite-sum, orbit and slope inequalities used in that reduction. [Near-threshold geometry](证明.md) · [Noncoprime spacing](非互素与阈值斜率.md) · [Higher coverage depths](高重非互素/证明.md)

## Reproduce the results

From the repository root, run the following command with Python 3 and Bash.

```sh
bash multiple-deletions/verify.sh
```

The verifier uses the Python standard library. It checks all six rational certificates, the eight-arc intermediate proof, the short-line certificates, explicit layouts, periodic constructions and finite-grid examples. The grids illustrate the analytic theorems. The continuous full-width bounds come from the order-cell certificates. The optional certificate generators use NumPy and SciPy. [Recorded certificate replay](../verification/multiple-deletions.txt)

The regular Lean replay also compiles and independently replays the three new modules. The full-width diagrams are verified by the Python checker. [Lean replay](../lean/replay_real.py) · [Dense spacing](../lean/DenseDeletionCore.lean) · [Orbit bounds](../lean/NoncoprimeOrbitCore.lean) · [Cluster slopes](../lean/ClusterSlopeCore.lean)
