module

public import DisconnectedRealizationSpace.ChallengeDefs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Auxiliary Definitions and Algebraic Identities for Rank-3 Realization Spaces

Builds on `ChallengeDefs` with explicit `3 × 3` vector helpers (`col`, `det3`, `dot3`, `cross3`,
`intSign`), determinant and cross-product identities, sign lemmas, and proofs that `glRel`,
`glPosRel`, and `relabelRel` are equivalence relations.
-/

set_option autoImplicit false

@[expose] public section

open scoped Matrix

namespace DisconnectedRealizationSpace

/-- The `j`-th column of a `3 × n` matrix. -/
def col {n : ℕ} {R : Type*} (X : Matrix (Fin 3) (Fin n) R) (j : Fin n) : Fin 3 → R :=
  fun r ↦ X r j

/-- Explicit `3 × 3` determinant of three vectors in `R^3`. -/
def det3 {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Standard dot product on `R^3`. -/
def dot3 {R : Type*} [CommRing R] (u v : Fin 3 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product on `R^3`. -/
def cross3 {R : Type*} [CommRing R] (u v : Fin 3 → R) : Fin 3 → R
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

/-- Computable sign of an integer valued in `{-1, 0, 1} ⊆ ℤ`. -/
def intSign (z : ℤ) : ℤ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

/-! ### Determinant and cross-product identities -/

lemma bracket_eq_det3 {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) (i j k : Fin n) :
    bracket X i j k = det3 (col X i) (col X j) (col X k) := by
  unfold bracket det3 col
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma submatrix_mul_cols {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin n) ℝ)
    (idx : Fin 3 → Fin n) :
    (A * X).submatrix id idx = A * X.submatrix id idx := by
  ext r c
  simp [Matrix.submatrix_apply, Matrix.mul_apply]

lemma bracket_mul_left {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin n) ℝ)
    (i j k : Fin n) :
    bracket (A * X) i j k = A.det * bracket X i j k := by
  unfold bracket
  rw [submatrix_mul_cols, Matrix.det_mul]

lemma bracket_submatrix_perm {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) (π : Equiv.Perm (Fin n))
    (i j k : Fin n) :
    bracket (X.submatrix id π) i j k = bracket X (π i) (π j) (π k) := by
  unfold bracket
  congr 1
  ext r c
  fin_cases c <;> rfl

lemma continuous_bracket {n : ℕ} (i j k : Fin n) :
    Continuous (fun X : Matrix (Fin 3) (Fin n) ℝ ↦ bracket X i j k) := by
  have heq : (fun X : Matrix (Fin 3) (Fin n) ℝ ↦ bracket X i j k) =
      fun X ↦ X 0 i * (X 1 j * X 2 k - X 2 j * X 1 k) -
              X 1 i * (X 0 j * X 2 k - X 2 j * X 0 k) +
              X 2 i * (X 0 j * X 1 k - X 1 j * X 0 k) := by
    funext X
    exact bracket_eq_det3 X i j k
  rw [heq]
  have hcoord : ∀ (r : Fin 3) (c : Fin n),
      Continuous (fun X : Matrix (Fin 3) (Fin n) ℝ ↦ X r c) := fun r c ↦
    (continuous_apply c).comp (continuous_apply r)
  fun_prop

lemma det3_alternating_swap12 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 v u w = -det3 u v w := by
  unfold det3; ring

lemma det3_alternating_swap23 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 u w v = -det3 u v w := by
  unfold det3; ring

lemma det3_alternating_swap13 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 w v u = -det3 u v w := by
  unfold det3; ring

lemma det3_self_left {R : Type*} [CommRing R] (u w : Fin 3 → R) :
    det3 u u w = 0 := by
  unfold det3; ring

lemma det3_self_right {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    det3 u v v = 0 := by
  unfold det3; ring

lemma det3_self_outer {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    det3 u v u = 0 := by
  unfold det3; ring

lemma det3_smul_left {R : Type*} [CommRing R] (a : R) (u v w : Fin 3 → R) :
    det3 (a • u) v w = a * det3 u v w := by
  unfold det3; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma det3_smul_mid {R : Type*} [CommRing R] (a : R) (u v w : Fin 3 → R) :
    det3 u (a • v) w = a * det3 u v w := by
  unfold det3; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma det3_smul_right {R : Type*} [CommRing R] (a : R) (u v w : Fin 3 → R) :
    det3 u v (a • w) = a * det3 u v w := by
  unfold det3; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma det3_zero_right {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    det3 u v 0 = 0 := by
  unfold det3; simp

lemma det3_eq_dot3_cross3 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 u v w = dot3 (cross3 u v) w := by
  unfold det3 dot3 cross3
  ring

lemma cross3_smul_left {R : Type*} [CommRing R] (a : R) (u v : Fin 3 → R) :
    cross3 (a • u) v = a • cross3 u v := by
  ext r
  fin_cases r <;> simp only [cross3, Pi.smul_apply, smul_eq_mul] <;> ring

lemma cross3_smul_right {R : Type*} [CommRing R] (a : R) (u v : Fin 3 → R) :
    cross3 u (a • v) = a • cross3 u v := by
  ext r
  fin_cases r <;> simp only [cross3, Pi.smul_apply, smul_eq_mul] <;> ring

lemma dot3_cross3_double_cross_left {R : Type*} [CommRing R]
    (ua ub uc ud ue : Fin 3 → R) :
    dot3 (cross3 (cross3 (cross3 ua ub) (cross3 uc ud)) uc) ue =
      det3 ua ub uc * det3 uc ud ue := by
  unfold dot3 cross3 det3
  ring

lemma dot3_cross3_double_cross_right {R : Type*} [CommRing R]
    (ua ub uc ud ue : Fin 3 → R) :
    dot3 (cross3 (cross3 (cross3 ua ub) (cross3 uc ud)) ud) ue =
      det3 ua ub ud * det3 uc ud ue := by
  unfold dot3 cross3 det3
  ring

lemma cross3_double_cross_eq_zero_of_ortho {v1 v2 y : Fin 3 → ℝ}
    (h1 : dot3 v1 y = 0) (h2 : dot3 v2 y = 0) :
    cross3 y (cross3 v1 v2) = 0 := by
  have hid : ∀ r : Fin 3,
      cross3 y (cross3 v1 v2) r = dot3 v2 y * v1 r - dot3 v1 y * v2 r := by
    intro r
    fin_cases r
    · change cross3 y (cross3 v1 v2) 0 = dot3 v2 y * v1 0 - dot3 v1 y * v2 0
      unfold cross3 dot3; ring
    · change cross3 y (cross3 v1 v2) 1 = dot3 v2 y * v1 1 - dot3 v1 y * v2 1
      unfold cross3 dot3; ring
    · change cross3 y (cross3 v1 v2) 2 = dot3 v2 y * v1 2 - dot3 v1 y * v2 2
      unfold cross3 dot3; ring
  ext r
  rw [hid r, h1, h2]
  simp

lemma eq_smul_of_cross3_eq_zero {y w : Fin 3 → ℝ} (hw : w ≠ 0) (hc : cross3 y w = 0) :
    ∃ l : ℝ, y = l • w := by
  have hc0 : y 1 * w 2 - y 2 * w 1 = 0 := by
    have := congrFun hc 0; simpa [cross3] using this
  have hc1 : y 2 * w 0 - y 0 * w 2 = 0 := by
    have := congrFun hc 1; simpa [cross3] using this
  have hc2 : y 0 * w 1 - y 1 * w 0 = 0 := by
    have := congrFun hc 2; simpa [cross3] using this
  have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw
    ext r
    fin_cases r
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  rcases hne with hr | hr | hr
  · refine ⟨y 0 / w 0, ?_⟩
    ext i
    fin_cases i
    · change y 0 = (y 0 / w 0) * w 0; field_simp [hr]
    · change y 1 = (y 0 / w 0) * w 1; field_simp [hr]; linarith
    · change y 2 = (y 0 / w 0) * w 2; field_simp [hr]; linarith
  · refine ⟨y 1 / w 1, ?_⟩
    ext i
    fin_cases i
    · change y 0 = (y 1 / w 1) * w 0; field_simp [hr]; linarith
    · change y 1 = (y 1 / w 1) * w 1; field_simp [hr]
    · change y 2 = (y 1 / w 1) * w 2; field_simp [hr]; linarith
  · refine ⟨y 2 / w 2, ?_⟩
    ext i
    fin_cases i
    · change y 0 = (y 2 / w 2) * w 0; field_simp [hr]; linarith
    · change y 1 = (y 2 / w 2) * w 1; field_simp [hr]; linarith
    · change y 2 = (y 2 / w 2) * w 2; field_simp [hr]

/-! ### Sign lemmas -/

lemma realSign_intCast (z : ℤ) : realSign (z : ℝ) = intSign z := by
  unfold realSign intSign
  by_cases hpos : 0 < z
  · have hposR : (0 : ℝ) < (z : ℝ) := Int.cast_pos.mpr hpos
    simp only [hpos, hposR, ↓reduceIte]
  · have hposR : ¬ (0 : ℝ) < (z : ℝ) := fun h ↦ hpos (Int.cast_pos.mp h)
    simp only [hpos, hposR, ↓reduceIte]
    by_cases hneg : z < 0
    · have hnegR : (z : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
      simp only [hneg, hnegR, ↓reduceIte]
    · have hnegR : ¬ (z : ℝ) < 0 := fun h ↦ hneg (Int.cast_lt_zero.mp h)
      simp only [hneg, hnegR, ↓reduceIte]

lemma intSign_neg (z : ℤ) : intSign (-z) = -intSign z := by
  unfold intSign
  omega

lemma realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  unfold realSign
  split_ifs <;> linarith

lemma realSign_mul_pos {c x : ℝ} (hc : 0 < c) : realSign (c * x) = realSign x := by
  unfold realSign
  by_cases hx : 0 < x
  · have hcx : 0 < c * x := mul_pos hc hx
    simp only [hx, hcx, ↓reduceIte]
  · have hcx : ¬ 0 < c * x := fun h ↦ hx (pos_of_mul_pos_right h hc.le)
    simp only [hx, hcx, ↓reduceIte]
    by_cases hxn : x < 0
    · have hcxn : c * x < 0 := mul_neg_of_pos_of_neg hc hxn
      simp only [hxn, hcxn, ↓reduceIte]
    · have hx0 : x = 0 := by linarith
      subst hx0
      simp

lemma realSign_mul_neg {c x : ℝ} (hc : c < 0) : realSign (c * x) = -realSign x := by
  have h1 : c * x = (-c) * (-x) := by ring
  rw [h1, realSign_mul_pos (by linarith : 0 < -c), realSign_neg]

lemma realSign_eq_zero_iff {x : ℝ} : realSign x = 0 ↔ x = 0 := by
  unfold realSign
  split_ifs with h1 h2
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ rfl⟩

lemma realSign_eq_one_iff {x : ℝ} : realSign x = 1 ↔ 0 < x := by
  unfold realSign
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩

lemma realSign_eq_neg_one_iff {x : ℝ} : realSign x = -1 ↔ x < 0 := by
  unfold realSign
  split_ifs with h1 h2
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩

lemma matrixChirotope_mul_left_pos {n : ℕ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : 0 < A.det) (X : Matrix (Fin 3) (Fin n) ℝ) :
    matrixChirotope (A * X) = matrixChirotope X := by
  funext i j k
  unfold matrixChirotope
  rw [bracket_mul_left, realSign_mul_pos hA]

lemma matrixChirotope_mul_left_neg {n : ℕ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.det < 0) (X : Matrix (Fin 3) (Fin n) ℝ) :
    matrixChirotope (A * X) = -matrixChirotope X := by
  funext i j k
  unfold matrixChirotope
  rw [bracket_mul_left, realSign_mul_neg hA]
  rfl

lemma matrixChirotope_relabel {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) (π : Equiv.Perm (Fin n))
    (i j k : Fin n) :
    matrixChirotope (X.submatrix id π) i j k = matrixChirotope X (π i) (π j) (π k) := by
  unfold matrixChirotope
  rw [bracket_submatrix_perm]

/-! ### Equivalence properties of `glRel`, `glPosRel`, and `relabelRel` -/

lemma isSignedAutomorphism_one {n : ℕ} (χ : Chirotope n) :
    IsSignedAutomorphism χ (1 : Equiv.Perm (Fin n)) 1 :=
  ⟨Or.inl rfl, fun i j k ↦ by simp only [Equiv.Perm.coe_one, id_eq, one_mul]⟩

lemma isSignedAutomorphism_inv {n : ℕ} {χ : Chirotope n} {π : Equiv.Perm (Fin n)} {ε : ℤ}
    (haut : IsSignedAutomorphism χ π ε) :
    IsSignedAutomorphism χ π⁻¹ ε := by
  rcases haut with ⟨hε, hpres⟩
  refine ⟨hε, fun i j k ↦ ?_⟩
  have h := hpres (π⁻¹ i) (π⁻¹ j) (π⁻¹ k)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h ⊢
  rcases hε with rfl | rfl <;> linarith

lemma isSignedAutomorphism_mul {n : ℕ} {χ : Chirotope n}
    {π₁ π₂ : Equiv.Perm (Fin n)} {ε₁ ε₂ : ℤ}
    (h₁ : IsSignedAutomorphism χ π₁ ε₁) (h₂ : IsSignedAutomorphism χ π₂ ε₂) :
    IsSignedAutomorphism χ (π₁ * π₂) (ε₁ * ε₂) := by
  rcases h₁ with ⟨hε₁, hp₁⟩
  rcases h₂ with ⟨hε₂, hp₂⟩
  refine ⟨?_, fun i j k ↦ ?_⟩
  · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
  · change χ (π₁ (π₂ i)) (π₁ (π₂ j)) (π₁ (π₂ k)) = (ε₁ * ε₂) * χ i j k
    rw [hp₁, hp₂, mul_assoc]

/-- `glRel χ` is already an equivalence relation, so `Quot (glRel χ)` has the exact `GL(3, ℝ)`
orbits as its equivalence classes. -/
lemma glRel_equivalence {n : ℕ} (χ : Chirotope n) : Equivalence (glRel χ) where
  refl X := ⟨1, by simp, Matrix.one_mul _⟩
  symm := by
    rintro X Y ⟨A, hA, hAX⟩
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
    have hinv_det : A⁻¹.det ≠ 0 := by
      intro h0
      have h1 : (A * A⁻¹).det = 1 := by rw [Matrix.mul_nonsing_inv A hu, Matrix.det_one]
      rw [Matrix.det_mul, h0, mul_zero] at h1
      exact zero_ne_one h1
    refine ⟨A⁻¹, hinv_det, ?_⟩
    rw [← hAX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.one_mul]
  trans := by
    rintro X Y Z ⟨A, hA, hAX⟩ ⟨B, hB, hBY⟩
    refine ⟨B * A, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact mul_ne_zero hB hA
    · rw [Matrix.mul_assoc, hAX, hBY]

/-- `glPosRel χ` is already an equivalence relation, so `Quot (glPosRel χ)` has the exact
`GL⁺(3, ℝ)` orbits as its equivalence classes. -/
lemma glPosRel_equivalence {n : ℕ} (χ : Chirotope n) : Equivalence (glPosRel χ) where
  refl X := ⟨1, by simp, Matrix.one_mul _⟩
  symm := by
    rintro X Y ⟨A, hA, hAX⟩
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.ne'
    have hinv_det : 0 < A⁻¹.det := by
      have h1 : A.det * A⁻¹.det = 1 := by
        rw [← Matrix.det_mul, Matrix.mul_nonsing_inv A hu, Matrix.det_one]
      nlinarith
    refine ⟨A⁻¹, hinv_det, ?_⟩
    rw [← hAX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.one_mul]
  trans := by
    rintro X Y Z ⟨A, hA, hAX⟩ ⟨B, hB, hBY⟩
    refine ⟨B * A, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact mul_pos hB hA
    · rw [Matrix.mul_assoc, hAX, hBY]

/-- `relabelRel χ` is already an equivalence relation, so `Quot (relabelRel χ)` has the exact
`GL(3, ℝ) × Aut±(χ)` orbits as its equivalence classes. -/
lemma relabelRel_equivalence {n : ℕ} (χ : Chirotope n) : Equivalence (relabelRel χ) where
  refl X := ⟨1, 1, 1, by simp, isSignedAutomorphism_one χ, by
    rw [Matrix.one_mul]; ext r c; simp [Matrix.submatrix_apply]⟩
  symm := by
    rintro X Y ⟨A, π, ε, hA, haut, hAX⟩
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
    have hinv_det : A⁻¹.det ≠ 0 := by
      intro h0
      have h1 : (A * A⁻¹).det = 1 := by rw [Matrix.mul_nonsing_inv A hu, Matrix.det_one]
      rw [Matrix.det_mul, h0, mul_zero] at h1
      exact zero_ne_one h1
    refine ⟨A⁻¹, π⁻¹, ε, hinv_det, isSignedAutomorphism_inv haut, ?_⟩
    have hstep : A⁻¹ * Y.1 = X.1.submatrix id π := by
      rw [← hAX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.one_mul]
    ext r c
    have hmul : (A⁻¹ * Y.1.submatrix id (⇑(π⁻¹))) r c =
        ((A⁻¹ * Y.1).submatrix id (⇑(π⁻¹))) r c := by
      simp [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [hmul, hstep]
    simp [Matrix.submatrix_apply]
  trans := by
    rintro X Y Z ⟨A, π₁, ε₁, hA, h₁, hAX⟩ ⟨B, π₂, ε₂, hB, h₂, hBY⟩
    refine ⟨B * A, π₁ * π₂, ε₁ * ε₂, ?_, isSignedAutomorphism_mul h₁ h₂, ?_⟩
    · rw [Matrix.det_mul]; exact mul_ne_zero hB hA
    · rw [← hBY, ← hAX]
      ext r c
      simp [Matrix.submatrix_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]

end DisconnectedRealizationSpace
