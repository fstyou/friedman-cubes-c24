# Equal numbers of cubes of sides 2, 3 and 4 in a rectangular box

In [Friedman’s May 2005 problem on balanced consecutive tilings](https://erich-friedman.github.io/mathmagic/0505.html), $c(2,4)$ is the least positive $k$ for which $k$ cubes of each side length $2,3,4$ tile a rectangular box. The [cube table](https://github.com/erich-friedman/erich-friedman.github.io/blob/ce609f6370310282e5367b6fe992d0fe146acd39/mathmagic/0505.html) gives $2\le c(2,4)\le16$.

**Theorem.** $c(2,4)=16$. At the minimum the box has dimensions $11\times12\times12$ up to permutation. For every feasible $k$, each box dimension is at least $11$. If one equals $11$, the other two are multiples of $3$.

The box has arbitrary positive real side lengths. Each closed cube is placed by its own [Euclidean isometry](C24/Euclidean.lean). The images have pairwise disjoint interiors and union equal to the box.

## Proof

**[Alignment](C24/Alignment.lean).** Fix a tile face normal $u$. Among all tile faces perpendicular to $u$, take one maximizing $u\cdot x$. Choose $p$ in its relative interior, avoiding the finitely many lines cut out by transverse tile and box face planes.

If $u$ is parallel to no box axis, $p$ is interior to the box. By finiteness and closedness, some other tile contains $p$ and points $p+\varepsilon u$ for arbitrarily small $\varepsilon>0$. Disjoint interiors force $p$ onto its boundary. Its face through $p$ is coplanar with the chosen face, so its opposite face has greater height, a contradiction. Thus every tile is axis-aligned.

**[Integrality](C24/Integral.lean).** Take a box vertex as origin and its incident edges as axes. At any lower tile face of coordinate $t>0$, approach its center from below along the normal. Some tile contains the center and points immediately below it. Its upper coordinate must equal $t$, since the transverse interiors overlap. Subtracting the preceding tile’s integer side length from a least nonintegral lower coordinate would give a smaller one. Thus all tile vertices have integer coordinates. A tile containing the opposite box vertex gives integrality of the box dimensions.

**[Column counts](C24/Columns.lean).** Write the dimensions in any order as $D,B,C$ and put $A=BC$. On each line parallel to the $D$-axis through a unit cell center of the base, let $x,y,z$ count segments of lengths $2,3,4$ respectively. Each cube of side $r$ meets $r^2$ such lines. Hence

$$
2x+3y+4z=D,\qquad
\sum x=4k,\quad \sum y=9k,\quad \sum z=16k,\qquad
DA=99k.
$$

**[Side bound](C24/Bounds.lean).** For odd $D$, every column has $y\ge1$, so $A\le9k$ and $D\ge11$. At $D=11$, equality forces $y=1$ in every column. In each row of the base, every contributing cube of side $3$ accounts for three columns. Counting rows in both directions gives $3\mid B$ and $3\mid C$.

For even $D\le10$, write $y=2m$ with $m\in\{0,1\}$. Then $x+m\equiv D/2\pmod 2$.

* If $4\mid D$, then $x\ge m$, so summing $2x\ge y$ gives $8k\ge9k$.
* If $D\equiv2\pmod4$, then $2x+y\ge2$, so $2A\le17k$, contradicting $99k=DA\le10A$.

**[Optimal dimensions](C24/Rigidity.lean).** Suppose $k\le16$. Since $11\mid DBC$, choose $D$ divisible by $11$. Then $D\ge22$ would give $BC\le72<11^2$. Thus $D=11$, and divisibility by $3$ forces $B,C\ge12$. It follows that

$$
99\cdot16\ge99k=11BC\ge11\cdot12^2=99\cdot16,
$$

forcing $k=16$ and $B=C=12$.

**[Construction](C24/Witness.lean).** Tile a $3\times12\times12$ layer with sixteen cubes of side $3$ and the remaining $8\times12\times12$ with eighteen cubes of side $4$. Subdividing two of the latter into eight cubes of side $2$ each leaves sixteen of each size.

## Related work

The [Bower–Michael two-brick theorem](https://arxiv.org/abs/math/0409381) allows unrestricted multiplicities. Here equal multiplicities fix the ratios of the aggregate column counts. Related formalizations include [Seven Slabs](https://github.com/Cameron-Lyons/formal-math-lab/tree/1651633ef313674018085b99981d1bd808da56c7/combinatorics/seven-slabs) on alignment and discretization, and [Surlykke’s formalization of Littlewood’s argument](https://isa-afp.org/entries/Cube_Dissection.html) for cubes of distinct sizes.

## Lean verification

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Comparator](comparator.json) · [Palomar preflight](.github/workflows/palomar-preflight.yml)

`C24.friedman_c24` gives the minimum and classifies the optimal dimensions. `C24.side_constraints` gives the side bound and its equality condition.

```sh
lake exe cache get
lake build
lake comparator
```

[Lean 4.35.0](lean-toolchain) with [pinned dependencies](lake-manifest.json). Sandboxed Comparator requires Linux with `bubblewrap` and user namespaces. Locally, Comparator passed on macOS without its Linux sandbox. NanoDa and `con-ron --verified` accepted the same solution export.

## Authorship and citation

I commissioned and maintain this project. OpenAI Codex agents developed the proof and formalization. Separate agents reviewed both. See the [contribution record](formalization.yaml).

Fengshi Zhan. *Equal numbers of cubes of sides 2, 3 and 4 in a rectangular box*. Lean formalization, 2026. Cite the verified commit. [Apache-2.0](LICENSE).
