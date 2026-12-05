module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Matrix

/-!
# A 12-Element Rank-3 Oriented Matroid with a Disconnected Realization Space

Standalone Lean 4.35.0 challenge for Palomar Comparator verification. Establishes a realizable
simple rank-3 oriented matroid on 12 elements whose Tsukamoto realization space, positive
quotient realization space, and signed-automorphism relabeling quotient are nonempty and
disconnected, with trivial signed automorphism group, lowering Tsukamoto's (2013) 13-element
upper bound on Ringel's (1956) isotopy problem to 12.
-/

set_option autoImplicit false

@[expose] public section

namespace DisconnectedRealizationSpace

open scoped Matrix

/-- Rank-3 chirotope on `Fin n` valued in `ℤ` (taking values in `{-1, 0, 1}` when realized). -/
abbrev Chirotope (n : ℕ) : Type := Fin n → Fin n → Fin n → ℤ

/-- Bracket `[i, j, k]_X = det(x_i, x_j, x_k)` defined via Mathlib's `Matrix.det`. -/
def bracket {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) (i j k : Fin n) : ℝ :=
  (X.submatrix id ![i, j, k]).det

/-- Sign of a real number valued in `{-1, 0, 1} ⊆ ℤ`. -/
noncomputable def realSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Chirotope of a real `3 × n` configuration matrix `X` (Tsukamoto 2013, Section 1). -/
noncomputable def matrixChirotope {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) : Chirotope n :=
  fun i j k ↦ realSign (bracket X i j k)

/-- Unquotiented realization set `{X ∈ ℝ^{3 × n} : χ_X = ±χ}` (Tsukamoto 2013, Def. 1.1). -/
def RealizationSet {n : ℕ} (χ : Chirotope n) : Set (Matrix (Fin 3) (Fin n) ℝ) :=
  {X | matrixChirotope X = χ ∨ matrixChirotope X = -χ}

/-- Unquotiented positive realization set `{X ∈ ℝ^{3 × n} : χ_X = χ}`. -/
def PosRealizationSet {n : ℕ} (χ : Chirotope n) : Set (Matrix (Fin 3) (Fin n) ℝ) :=
  {X | matrixChirotope X = χ}

/-- Linear equivalence relation (`GL(3, ℝ)`-orbits) on `RealizationSet χ`. -/
def glRel {n : ℕ} (χ : Chirotope n) (X Y : RealizationSet χ) : Prop :=
  ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧ A * X.1 = Y.1

/-- Tsukamoto's realization space `R(χ) = {X : χ_X = ±χ} / GL(3, ℝ)` (Tsukamoto 2013, Def. 1.2). -/
abbrev RealizationSpace {n : ℕ} (χ : Chirotope n) : Type :=
  Quot (glRel χ)

/-- Positive linear equivalence relation (`GL⁺(3, ℝ)`-orbits) on `PosRealizationSet χ`. -/
def glPosRel {n : ℕ} (χ : Chirotope n) (X Y : PosRealizationSet χ) : Prop :=
  ∃ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det ∧ A * X.1 = Y.1

/-- Positive quotient realization space `R⁺(χ) = {X : χ_X = χ} / GL⁺(3, ℝ)`. -/
abbrev PosRealizationSpace {n : ℕ} (χ : Chirotope n) : Type :=
  Quot (glPosRel χ)

/-- A signed automorphism `(π, ε)` of `χ` is a permutation `π` of `Fin n` and `ε ∈ {1, -1}`
satisfying `χ (π i) (π j) (π k) = ε * χ i j k` for all `i, j, k`. -/
def IsSignedAutomorphism {n : ℕ} (χ : Chirotope n) (π : Equiv.Perm (Fin n)) (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ ∀ i j k : Fin n, χ (π i) (π j) (π k) = ε * χ i j k

/-- Combined `GL(3, ℝ)` and signed-automorphism relabeling relation on `RealizationSet χ`. -/
def relabelRel {n : ℕ} (χ : Chirotope n) (X Y : RealizationSet χ) : Prop :=
  ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (π : Equiv.Perm (Fin n)) (ε : ℤ),
    A.det ≠ 0 ∧ IsSignedAutomorphism χ π ε ∧ A * X.1.submatrix id π = Y.1

/-- Quotient of `RealizationSpace χ` by the signed automorphism group of `χ`. -/
abbrev RelabelingQuotient {n : ℕ} (χ : Chirotope n) : Type :=
  Quot (relabelRel χ)

/-- There exists a realizable simple rank-3 chirotope `χ` on 12 elements (every element and
every pair of distinct elements lies in a basis, so `χ` has rank 3, no loops, and no parallel or
antiparallel elements) whose Tsukamoto realization space `R(χ)`, positive quotient `R⁺(χ)`, and
relabeling quotient `R(χ) / Aut±(χ)` are nonempty and disconnected, with trivial signed
automorphism group. -/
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
      (∀ (π : Equiv.Perm (Fin 12)) (ε : ℤ), IsSignedAutomorphism χ π ε → π = 1 ∧ ε = 1) := by
  sorry

end DisconnectedRealizationSpace
