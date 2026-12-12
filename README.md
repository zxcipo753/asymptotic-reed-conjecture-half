# Reed's colouring conjecture up to a square-root error: local and list bounds

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au) · Version 2.0.0 · 2026-12-12

[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Exact finite checks](verify_asymptotic_reed_half.py) · [Citation](CITATION.cff)

How much of the gap between the greedy bound and the clique number can one always save? We prove a saving of half the gap up to a logarithmic factor times its square root, uniformly in graph order. We also obtain a bound in which the degree and clique number are evaluated at the same vertex.

## Ordinary colouring

Let $G$ be a finite simple graph. Take integer upper bounds $D\ge\Delta(G)+1$ and $W\ge\omega(G)$ with $1\le W\le D$. Write

$$
g=D-W,\qquad K_0=\left\lceil\frac{D+W}{2}\right\rceil=D-\left\lfloor\frac{g}{2}\right\rfloor,\qquad
b(x)=2^{16}\lceil\log_2 x\rceil\lceil\sqrt{x}\rceil.
$$

**Theorem 1.** With $b=b(D)$,

$$
\chi(G)\le\min\{D,K_0+2b(D)\}.
$$

For $g\ge1$ we can replace $b(D)$ by $b(\min\{D,100g\})$. The two errors are $O(\sqrt D\log(2D))$ and $O(\sqrt g\log(2g))$, respectively.

**Theorem 2.** For $D\ge2$ let $\omega_v$ be the largest order of a clique containing $v$, and put

$$
\ell=\lceil\log_2 D\rceil,\qquad
k_v=\left\lceil\frac{d(v)+1+\omega_v}{2}\right\rceil,\qquad
B=2^{18}\left\lceil\sqrt{D\ell^3}\right\rceil.
$$

Lists of size at least $\min\{d(v)+1,k_v+B\}$ at each vertex admit a maximum partial colouring with fewer than $B$ uncoloured vertices in every open neighbourhood. For nonempty graphs this gives

$$
\chi(G)\le\min\{D,\max_v k_v+2B\}.
$$

**Theorem 3.** For every fixed gap $g$, the exact inequality $\chi(G)\le K_0$ holds for sufficiently large $D$ depending on $g$. Consequently, for every fixed $0\le c<1/2$, a single threshold $D_c$ suffices for all $D\ge D_c$ and all $W$ in

$$
\chi(G)\le D-\lfloor c(D-W)\rfloor=\lceil(1-c)D+cW\rceil.
$$

The exact rounded midpoint for arbitrary growing gaps remains open.

## List colouring

A hole is an uncoloured vertex. A maximum partial colouring colours as many vertices as possible from the given lists. The occurrence graph of a colour is the graph induced by the vertices whose lists contain it. The following bounds assume $D\ge2$.

**Theorem 4.** Lists of size at least $K_0+b$ admit a maximum partial colouring with fewer than $b$ holes in every open neighbourhood. Lists of size at least $K_0+9b$ admit a distribution of partial colourings in which each vertex is a hole with probability at most $2e^{-b/2}$.

**Theorem 5.** Each of the following conditions gives a full list colouring.

- Each list contains disjoint main and reserve sets of sizes $K_0+b$ and $b$. Each reserve avoids every neighbouring main set.
- Lists have size at least $K_0+9b$ and every component of each occurrence graph has order at most $2^{b/4}$.
- Lists have size at least $K_0+2b+a+t$. At each $v$, at most $a$ neighbours $u$ have $|L(u)\setminus L(v)|>t$, where $a,t$ are nonnegative integers.

Varying the component size threshold gives

$$
\operatorname{ch}(G)\le K_0+O\bigl(\sqrt D\log(2D)+\log(2+|V(G)|)\bigr).
$$

This gives a sublinear error when $|V(G)|=2^{o(D)}$.

**Theorem 6.** Suppose sets of at most $2^{b/4}$ vertices cover all edges, with both ends of each edge together in some set and at most $r\ge1$ sets through each vertex. Then

$$
\operatorname{ch}(G)\le\min\left\{D,K_0+b+\left\lceil 2rD(8b/D)^{1/r}\right\rceil\right\}.
$$

For a given list assignment the covers can instead be supplied separately for each occurrence graph. The error is sublinear for fixed $r$ without an order restriction. Full list colouring with an order-independent sublinear error for arbitrary assignments remains open.

## Proof guide

- **Sections 2–3.** Moving a hole along a path preserves maximum cardinality. Reading paths of different lengths backwards from a fixed endpoint puts preceding colours and possible starts in one clique. Each colour contributes a single branch, even when it has several owners. Figure 1 shows the two shifts that prove the clique assertion.
- **Sections 4–5.** Sampling finite menus of paths bounds the number of choices influencing each neighbourhood. A forest count controls global conflicts. For unequal local branching numbers, a random bipartition bounds the number of discarded paths.
- **Sections 6–7.** Deleting stable sets that meet all maximum cliques reduces the ordinary error to a function of the gap. Marking colours on their occurrence components or covering sets supplies separated reserves for lists.
- **Section 8.** A 17-vertex DP-colouring example has clique number three and four starts for one two-step suffix, obstructing the backward clique argument. For $K_0+b<D$, put $T=\lceil(W+b)\ell/b\rceil$. Perfect matchings whose composite is the identity on every cycle of length at most $4T+1$ give the partial bound of Theorem 4(1) after restriction to lists of size at least $K_0+b$.
- **Section 9.** Pairing vertices near large cliques, controlling scarce colours and switching two bijections complete the fixed-gap proof.

## Build and finite checks

The manuscript is self-contained. To build the PDF and run the standalone verifier, use Tectonic and Python 3.8 or later.

~~~sh
tectonic main.tex
OMP_NUM_THREADS=1 python3 -W error -I -B verify_asymptotic_reed_half.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_asymptotic_reed_half.py
~~~

The two verifier runs should produce identical output ending in `PASS`. The script uses the standard library, exact integer and rational arithmetic, an AST audit and 29 negative controls with specified rejection reasons.

| Finite check | Coverage |
| --- | --- |
| Lists on labelled graphs | 1,099 graphs of orders 1–5. All nonempty subsets of three names through order 4, all two-element subsets at order 5. Sorting lists gives 35,679 tests representing 405,345 labelled inputs. |
| Partial colourings | 75,475 maximum states with holes, 124,452 extensions and 209,947 proposal outcomes. The sweep uses variable branching, two one-step witnesses for opening, 5,115 stationary stops and 108 third-step arrivals. |
| Backward words and paths | All $3^8$ assignments in the repeated-owner example. Also 2,880 paired shifts, 4,998 mixed-length weighted trees and 108 additional trees with unequal local clique numbers. |
| Sampling | 9,096 accepted and 27,128 rejected draws at small scales. The layered example checks arrows directly without assuming maximum cardinality. |
| Reserves | 403,916 component splits, 308,996 greedy finishes, 4,680 cover mark configurations and 16,129 ordered list pairs. |
| Correspondence | Optimum 13 on 17 vertices by optimizing the private pairs for 816 legal base assignments. Local transport on 17,472 two-entry matching assignments on cycles of lengths 6, 10 and 14. |
| Probability and parameters | 33,866 fixed conflict graph and subset pairs at $p=1/2048$, 66,066 directed loss tests and finite grids of global, local and cover inequalities. |
| Fixed gaps | 863,863 core tuples, 560 with no spare colours. Sample, scarcity and omission tests. Hall tests on boards of order three, 12,386 single swaps through order four and 110,592 paired swaps on boards of order three. |

The general probability estimates, simultaneous existence arguments and asymptotic bounds are proved in the manuscript.
