# Reed's colouring conjecture up to a sublinear error

**Peiwei Wu and Qian Peng**  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au) · December 12, 2026

[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Exact finite checks](verify_asymptotic_reed_half.py)

For a nonempty finite simple graph $G$, write $D=\Delta(G)+1$, $W=\omega(G)$ and $g=D-W$. Reed's conjecture asks whether one can always save $\lfloor g/2\rfloor$ colours from the greedy bound $D$. We prove a saving of at least $g/2-o(g)$ as the gap grows, uniformly in graph order and maximum degree.

## Results

**Theorem 1.** Put $K_0=\lceil(D+W)/2\rceil$ and $B(x)=128\lceil\log_2 x\rceil\lceil x^{3/4}\rceil$ for positive integers $x$. Then

$$
\chi(G)\le \min\{D,\ K_0+2B(D)\}.
$$

In particular, if $\omega=o(\Delta)$ then $\chi\le(1/2+o(1))\Delta$.

**Theorem 2.** For $g\ge1$ the error term improves to $2B(\min\{D,100g\})$. For each fixed $g$, the exact bound $\chi(G)\le K_0$ holds for sufficiently large $D$ depending on $g$. Consequently, for every fixed $0\le c<1/2$ there is a threshold $D_c$ such that for all $D\ge D_c$ and every $W$,

$$
\chi(G)\le D-\lfloor c(D-W)\rfloor=\lceil(1-c)D+cW\rceil.
$$

Both theorems allow integer upper bounds $D\ge\Delta(G)+1$ and $W\ge\omega(G)$ with $1\le W\le D$. The exact rounded midpoint for arbitrary growing gaps remains open.

## Proof guide

- **Sections 2–3.** A hole is an uncoloured vertex of a maximum partial colouring. The hole can take the colour of a unique neighbour and move to that neighbour. For paths with a common endpoint and a fixed suffix of colours, representatives of distinct preceding colours form a clique. Figure 1 shows the simultaneous shifts behind this backward count.
- **Sections 4–5.** A count of forests bounds the number of conflicting paths. The local lemma gives simultaneous progress in every crowded neighbourhood. The first $B(D)$ extra colours provide more forward choices than backward choices. The second $B(D)$ colour the remaining holes.
- **Sections 6–7.** Removing independent sets that meet all largest cliques reduces the error to a function of the gap. A separate argument for fixed gaps completes near-maximum cliques even when no colour can be omitted.

## Build and verify

From the repository root, use Tectonic and Python 3.8 or later. The verifier uses only the Python standard library.

~~~sh
tectonic main.tex
python3 -W error -I -B verify_asymptotic_reed_half.py
python3 -O -W error -I -B verify_asymptotic_reed_half.py
~~~

Both Python commands should give identical output ending in `PASS`. The verifier uses integer and rational arithmetic. It audits the source for assertions, forbidden dynamic operations, inexact numeric literals and true divisions. It requires all 16 negative controls to fail for their intended reasons.

| Finite check | Coverage |
| --- | --- |
| Labelled graphs of orders 1–5 | 1,099 graphs, 5,829 maximum partial states with holes up to palette relabelling |
| Paths and simultaneous shifts | 10,036 extensions and 26,596 proposal patterns in the graph sweep |
| Constructed examples | 560 pairs of branches, 33,663 fixed-branching extensions in cliques and 2,328 extensions in a layered graph |
| Conflict moments | 33,866 pairs of a fixed conflict graph and a distinguished set at activation probability $1/2048$ |
| Parameter inequalities | 5,422 pairs $(D,W)$, including 2,459 with $K_0+B(D)<D$ |
| Core arithmetic | 863,863 tuples, including 560 with no spare colours, plus checks on sample scarcity and omissions |
| Completion | Hall tests on three-by-three boards and 12,386 swaps on boards of order at most four |

The graph sweep uses all available extensions to depth three with the continuation test. The fixed-branching and layered examples exercise separate features of the path laws. The general probability estimates, existence arguments and asymptotic statements are proved in the paper.

## Files

| File | Contents |
| --- | --- |
| [main.tex](main.tex) | Complete manuscript, TikZ figure and bibliography |
| [main.pdf](main.pdf) | Compiled preprint |
| [verify_asymptotic_reed_half.py](verify_asymptotic_reed_half.py) | Standalone verifier |
| [CITATION.cff](CITATION.cff) | Citation metadata |
| [.zenodo.json](.zenodo.json) | Preprint metadata |
| [LICENSE](LICENSE) | MIT License |
