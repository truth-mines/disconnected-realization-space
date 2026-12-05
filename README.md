# A 12-element rank-3 oriented matroid with a disconnected realization space (Lean 4)

Machine-checked Lean 4.35.0 formalization proving that there exists a realizable simple rank-3 oriented matroid on 12 elements with a disconnected realization space. This result lowers Tsukamoto's (2013) 13-element upper bound on Ringel's (1956) isotopy problem to 12 elements.

## Main result

Let $X \in \mathbb{R}^{3 \times n}$ be a real matrix with columns $x_1, \dots, x_n$. Its rank-3 chirotope is the map $\chi_X : \{1, \dots, n\}^3 \to \{-1, 0, 1\}$ defined by $\chi_X(i, j, k) = \operatorname{sgn} \det(x_i, x_j, x_k)$. Following Definition 1.2 of Tsukamoto (2013), the realization space of a rank-3 chirotope $\chi$ is the quotient space

$$R(\chi) = \{X \in \mathbb{R}^{3 \times n} : \chi_X = \pm \chi\} / \mathrm{GL}(3, \mathbb{R})$$

with the quotient topology induced from $\mathbb{R}^{3 \times n}$. We also consider the positive quotient $R^+(\chi) = \{X \in \mathbb{R}^{3 \times n} : \chi_X = \chi\} / \mathrm{GL}^+(3, \mathbb{R})$ and the relabeling quotient $R(\chi) / \mathrm{Aut}^\pm(\chi)$ by signed automorphisms $(\pi, \varepsilon)$ satisfying $\chi(\pi(i), \pi(j), \pi(k)) = \varepsilon \chi(i, j, k)$ with $\varepsilon \in \{-1, 1\}$.

### Compared headline theorem

[`Challenge.lean`](Challenge.lean) declares the minimal Mathlib definitions (`Chirotope`, `bracket`, `realSign`, `matrixChirotope`, `RealizationSet`, `PosRealizationSet`, `glRel`, `RealizationSpace`, `glPosRel`, `PosRealizationSpace`, `IsSignedAutomorphism`, `relabelRel`, `RelabelingQuotient`) and the single Palomar Comparator-checked headline theorem `DisconnectedRealizationSpace.exists_twelve_point_disconnected_realization_space` (proved in [`DisconnectedRealizationSpace/Main.lean`](DisconnectedRealizationSpace/Main.lean)):

```lean
theorem exists_twelve_point_disconnected_realization_space :
    ∃ χ : Chirotope 12,
      (∀ i : Fin 12, ∃ j k : Fin 12, χ i j k ≠ 0) ∧
      (∀ i j : Fin 12, i ≠ j → ∃ k : Fin 12, χ i j k ≠ 0) ∧
      Nonempty (RealizationSpace χ) ∧
      Nonempty (PosRealizationSpace χ) ∧
      Nonempty (RelabelingQuotient χ) ∧
      ¬ IsPreconnected (Set.univ : Set (RealizationSpace χ)) ∧
      ¬ IsPreconnected (Set.univ : Set (PosRealizationSpace χ)) ∧
      ¬ IsPreconnected (Set.univ : Set (RelabelingQuotient χ)) ∧
      (∀ (π : Equiv.Perm (Fin 12)) (ε : ℤ), IsSignedAutomorphism χ π ε → π = 1 ∧ ε = 1)
```

In this statement, `Nonempty (PosRealizationSpace χ)` witnesses realizability by a real $3 \times 12$ matrix, `∀ i, ∃ j k, χ i j k ≠ 0` certifies rank 3 and no loops, and `∀ i j, i ≠ j → ∃ k, χ i j k ≠ 0` certifies simplicity (no parallel or antiparallel elements). The solution modules also prove `glRel_equivalence`, `glPosRel_equivalence`, and `relabelRel_equivalence`, confirming that each `Quot` takes the exact group-orbit equivalence classes, together with the explicit constructive bundle `twelve_point_disconnected_realization_space`.

## Explicit 12-element construction and proof overview

Fix the projective frame $P_1 = (1, 0, 0)$, $P_2 = (0, 1, 0)$, $P_3 = (0, 0, 1)$, $P_4 = (1, 1, 1)$ and two free points $P_5 = (1, s, 0)$, $P_6 = (1, t, 0)$ on the line through $P_1$ and $P_2$. Define points 7 through 12 by iterated line intersections using the standard cross product in $\mathbb{R}^3$.

| Point | Intersection of lines | Parametric vector $P_k(s, t)$ |
| :--- | :--- | :--- |
| 7 | $(1, 3) \cap (2, 4)$ | $(1, 0, 1)$ |
| 8 | $(1, 4) \cap (3, 5)$ | $(-1, -s, -s)$ |
| 9 | $(2, 3) \cap (7, 8)$ | $(0, s, s - 1)$ |
| 10 | $(3, 4) \cap (5, 9)$ | $(s, s, -(s - 1)^2)$ |
| 11 | $(4, 5) \cap (6, 9)$ | $(s^2 - s + 1, s^2 t + s^2 - 2 s t + t, (s - 1)(s - t))$ |
| 12 | $(4, 9) \cap (6, 10)$ | $(-s(s - 1)(s - t), -s(s^2 t - 2 s t + 2 t - 1), -(s - 1)^2(s t - t + 1))$ |

Evaluating at $(s, t) = (-1, 3/2)$ and $(s, t) = (-1, 5/2)$ and clearing denominators by positive column scalars yields two integer matrices $X_1$ and $X_2$.

| Point | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| $X_1$ | $(1, 0, 0)$ | $(0, 1, 0)$ | $(0, 0, 1)$ | $(1, 1, 1)$ | $(1, -1, 0)$ | $(2, 3, 0)$ | $(1, 0, 1)$ | $(-1, 1, 1)$ | $(0, -1, -2)$ | $(-1, -1, -4)$ | $(3, 7, 5)$ | $(10, 13, 16)$ |
| $X_2$ | $(1, 0, 0)$ | $(0, 1, 0)$ | $(0, 0, 1)$ | $(1, 1, 1)$ | $(1, -1, 0)$ | $(2, 5, 0)$ | $(1, 0, 1)$ | $(-1, 1, 1)$ | $(0, -1, -2)$ | $(-1, -1, -4)$ | $(3, 11, 7)$ | $(14, 23, 32)$ |

The Lean proof proceeds in five stages.

1. **Chirotope verification (`ChirotopeData.lean`).** Pure kernel `decide` verifies that $X_1$ and $X_2$ induce the same chirotope `chi12` on all 220 unordered triples, that `chi12` has no loops and no parallel or antiparallel elements, and that its zero brackets on distinct triples are exactly the 16 triples contained in the 13 lines of size at least 3.
2. **Bracket factorization (`ChirotopeData.lean`).** Polynomial identity checking establishes $\det(P_2, P_{11}, P_{12}) = (s - 1)^2 (s^2 - t + 1) (s t - s + 1)$.
3. **Frame normalization and cross-product induction (`Normalization.lean`).** For every $X \in \mathrm{RealizationSet}(\chi_{12})$, an explicit continuous $\mathrm{GL}(3, \mathbb{R})$-equivariant matrix $N_X$ sends $X$ to a positive realization $N_X X$ with the first four columns aligned to the standard frame. Coordinate ratios from columns 5 and 6 descend to a continuous map $\sigma : R(\chi_{12}) \to \mathbb{R}^2$. Induction along the six line intersections proves that every column $k$ of $N_X X$ is a nonzero scalar multiple of $P_k(\sigma([X]))$. Because $\chi_{12}(2, 11, 12) \neq 0$, the factor $g(s, t) = s t - s + 1$ never vanishes on $R(\chi_{12})$.
4. **Topological separation (`Disconnected.lean`).** Since $g(\sigma([X_1])) = 1/2 > 0$ and $g(\sigma([X_2])) = -1/2 < 0$, the open sets $\{g \circ \sigma > 0\}$ and $\{g \circ \sigma < 0\}$ separate $R(\chi_{12})$. The normalization map gives a homeomorphism `RealizationSpace chi12 ≃ₜ PosRealizationSpace chi12`, and the same separating function shows disconnectedness, distinct connected components, and non-existence of continuous paths in $R(\chi_{12})$, $R^+(\chi_{12})$, `RealizationSet chi12`, and `PosRealizationSet chi12`.
5. **Trivial signed automorphisms (`Automorphisms.lean`).** The collinearity-degree invariant and unique-collinear propagation prove in the kernel that even the unoriented matroid of `chi12` has trivial automorphism group. Thus `IsSignedAutomorphism chi12 π ε` implies `π = 1 ∧ ε = 1`, giving `RelabelingQuotient chi12 ≃ₜ RealizationSpace chi12` and disconnectedness of the relabeling quotient.

## Background and scope

- **Ringel (1956)** ([doi:10.1007/bf01166556](https://doi.org/10.1007/bf01166556)) asked whether the realization space of every rank-3 oriented matroid is connected.
- **Björner, Las Vergnas, Sturmfels, White, and Ziegler (1999)** ([doi:10.1017/CBO9780511586507](https://doi.org/10.1017/CBO9780511586507), Section 8.1) treat oriented matroid realization spaces and Mnëv's universality theorem.
- **Tsukamoto (2013)** ([doi:10.1007/s00454-012-9456-y](https://doi.org/10.1007/s00454-012-9456-y), [arXiv:1201.2560](https://arxiv.org/abs/1201.2560), Definition 1.2) constructed rank-3 oriented matroids on 13 elements with disconnected realization spaces, lowering earlier 14-element examples, and recorded the known contractibility lower bound for fewer than 9 elements.
- **Ziegler, Anderson, and Knauer (2024)** ([*Electron. J. Combin.* DS4](https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS4), Version 4, Section 3.1) and **Anderson (2025)** ([doi:10.1017/9781009494076](https://doi.org/10.1017/9781009494076), Section 7.3) record Tsukamoto's 13-element examples as the smallest known.

This repository formalizes only the rank-3 oriented matroid construction on 12 elements and its realization spaces. It does not formalize the literature lower bound for fewer than 9 elements, the connectedness question for 9, 10, or 11 elements, or acyclic reorientations to affine point configurations. Informally, reorienting elements preserves realization spaces up to homeomorphism, and choosing an acyclic reorientation of `chi12` yields a 12-point affine plane configuration with a disconnected realization space.

## Repository layout

- `Challenge.lean` contains the core definitions and the compared theorem `DisconnectedRealizationSpace.exists_twelve_point_disconnected_realization_space`.
- `Solution.lean` exports `DisconnectedRealizationSpace`.
- `DisconnectedRealizationSpace.lean` imports `DisconnectedRealizationSpace.Main`.
- `DisconnectedRealizationSpace/ChallengeDefs.lean` duplicates the imports and core definitions of `Challenge.lean` byte-for-byte.
- `DisconnectedRealizationSpace/Defs.lean` provides 3D vector helpers, determinant and sign lemmas, and equivalence proofs for `glRel`, `glPosRel`, and `relabelRel`.
- `DisconnectedRealizationSpace/ChirotopeData.lean` defines `matX1`, `matX2`, `chi12`, `thirteenLines`, `paramVec`, and `sepPoly`, and proves chirotope agreement, simplicity, line incidence, and the bracket factorization.
- `DisconnectedRealizationSpace/Normalization.lean` constructs `normMatrix`, `paramMap`, the cross-product induction, and non-vanishing of `sepPoly`.
- `DisconnectedRealizationSpace/Disconnected.lean` proves disconnectedness, distinct connected components, path separation, and `RealizationSpace chi12 ≃ₜ PosRealizationSpace chi12`.
- `DisconnectedRealizationSpace/Automorphisms.lean` proves triviality of unoriented and signed automorphisms and disconnectedness of `RelabelingQuotient chi12`.
- `DisconnectedRealizationSpace/Main.lean` proves `twelve_point_disconnected_realization_space` and `exists_twelve_point_disconnected_realization_space`.
- `comparator.json`, `formalization.yaml`, `.zenodo.json`, and `.github/workflows/palomar-preflight.yml` hold Palomar Comparator and archive metadata.

## Verification

With Lean `v4.35.0` managed by `elan`, run the following commands from the repository root.

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

All proofs compile with zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero warnings in solution modules, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## License

MIT License. See [`LICENSE`](LICENSE).
