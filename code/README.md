# 计算核验 / Numerical checks

[中文](#中文) · [English](#english)

## 中文

需要 Python 3.10 或更高版本。偶数网格脚本使用标准库。九弧和奇数等号脚本还需在命令行中能够运行 `z3`。随附日志使用 Python 3.14.2 和 Z3 5.3.3 生成。

在仓库根目录运行

```sh
python3 -B code/check_even_layouts.py
python3 -B code/check_nine_gap.py
python3 -B code/check_odd_equality.py
```

| 核验 | 方法与范围 | 实际输出 |
| --- | --- | --- |
| 偶数布局 | 对每种删除逐段扫描幸存的半开弧，比较实测得分、理论值与间距条件。共核验 373,198 个网格布局与窗宽的组合，并在八弧和十二弧的中窗区间另查 6,951 个细网格案例。 | [偶数网格日志](../verification/even-grid.txt) |
| 九弧有空隙 | 窗宽 $`w=3/10`$。对能从同一剪口摊入单位线段的布局，将首个起点移到零，要求最后一条弧的终点 $`x_8+w\le1`$。脚本检验该闭域的最大值 $`37/40`$，并验证留有正长度空隙时不能取等。对给出构造的十一个小区间做全参数精确有理运算，并输出四种空隙长度下逐条删除的得分。 | [九弧得分与求解器日志](../verification/nine-gap.txt) |
| 奇数等号条件 | 对五、七、九、十一、十三、十五条弧，在实数窗宽与间距上共做 41 次反例查询。每次也检查能否超过理论最优值。`unsat` 表示 Z3 排除了该查询所描述的反例。 | [奇数等号日志](../verification/odd-equality.txt) |

例如，单独查九弧的奇数分类可运行 `python3 -B code/check_odd_equality.py 9`。`--timeout` 以秒为单位，分别作用于每次查询。九弧有隙脚本用 Python 断言检查算术，请使用默认模式运行，以保留断言。

## English

Use Python 3.10 or later. The even-grid check uses the standard library. The nine-arc and odd-equality checks also require the Z3 command-line executable (`z3` on PATH). The recorded runs used Python 3.14.2 and Z3 5.3.3.

From the repository root, run

```sh
python3 -B code/check_even_layouts.py
python3 -B code/check_nine_gap.py
python3 -B code/check_odd_equality.py
```

| Check | What it tests | Recorded output |
| --- | --- | --- |
| Even layouts | Sweeps all surviving half-open arcs after each deletion. Compares the measured scores with the value and spacing criteria for 373,198 grid layout–width pairs. Also tests 6,951 fine-grid cases in the eight- and twelve-arc middle regimes. | [Even grids](../verification/even-grid.txt) |
| Nine arcs with a gap | At width $`w=3/10`$, optimize over layouts that can be cut open into a unit segment. After translating the first start to zero, require $`x_8+w\le1`$. The script checks that this closed domain has maximum $`37/40`$ and that a positive gap precludes equality. Checks the eleven-cell witness with exact rational arithmetic for the full parameter range and reports individual scores for four gap lengths. | [Nine-arc scores and solver results](../verification/nine-gap.txt) |
| Odd equality cases | Makes 41 counterexample queries over real widths and spacings for five, seven, nine, eleven, thirteen and fifteen arcs. Each query also tests whether a layout can exceed the stated optimum. `unsat` means Z3 ruled out the proposed counterexample. | [Odd equality queries](../verification/odd-equality.txt) |

To check a single odd size, run `python3 -B code/check_odd_equality.py 9`. Its `--timeout` option is measured in seconds per query. The nine-arc script uses Python assertions for its arithmetic checks and should be run without `-O`.
