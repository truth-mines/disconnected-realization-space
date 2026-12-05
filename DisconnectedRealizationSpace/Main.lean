module

public import DisconnectedRealizationSpace.Automorphisms

/-!
# Headline Theorems for the 12-Element Disconnected Realization Space

Assembles all results into:
* `twelve_point_disconnected_realization_space`: explicit constructive record for `chi12`,
  `matX1`, `matX2`, the 13 lines (16 vanishing brackets), the bracket factorization, the
  continuous separating invariant `g ∘ σ`, homeomorphisms among `R(chi12)`, `R⁺(chi12)`, and
  `RelabelingQuotient chi12`, triviality of signed automorphisms, and disconnectedness /
  non-existence of paths in all five realization spaces and sets.
* `exists_twelve_point_disconnected_realization_space`: pure existential Palomar Comparator
  headline theorem matching `Challenge.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace DisconnectedRealizationSpace

/-- Complete constructive statement of the 12-point disconnected realization space theorem. -/
def TwelvePointDisconnectedRealizationSpaceStatement : Prop :=
  (matrixChirotope matX1 = chi12 ∧
   matrixChirotope matX2 = chi12 ∧
   (∀ i : Fin 12, ∃ j k : Fin 12, chi12 i j k ≠ 0) ∧
   (∀ i j : Fin 12, i ≠ j → ∃ k : Fin 12, chi12 i j k ≠ 0) ∧
   thirteenLines.card = 13 ∧
   lineTriples.card = 16 ∧
   ∀ i j k : Fin 12, i ≠ j → i ≠ k → j ≠ k →
     (chi12 i j k = 0 ↔ ({i, j, k} : Finset (Fin 12)) ∈ lineTriples)) ∧
  ((∀ s t : ℝ, det3 (paramVec 1 s t) (paramVec 10 s t) (paramVec 11 s t) =
      (s - 1) ^ 2 * (s ^ 2 - t + 1) * (s * t - s + 1)) ∧
   Continuous sepOnSpace ∧
   (∀ x : RealizationSpace chi12, sepOnSpace x ≠ 0) ∧
   sepOnSpace classX1 = 1 / 2 ∧
   sepOnSpace classX2 = -1 / 2) ∧
  ((¬ IsPreconnected (Set.univ : Set (RealizationSpace chi12)) ∧
    ¬ IsConnected (Set.univ : Set (RealizationSpace chi12)) ∧
    ¬ ConnectedSpace (RealizationSpace chi12) ∧
    connectedComponent classX1 ≠ connectedComponent classX2 ∧
    ¬ Joined classX1 classX2 ∧
    IsEmpty (Path classX1 classX2)) ∧
   Nonempty (RealizationSpace chi12 ≃ₜ PosRealizationSpace chi12) ∧
   (¬ IsPreconnected (Set.univ : Set (PosRealizationSpace chi12)) ∧
    ¬ IsConnected (Set.univ : Set (PosRealizationSpace chi12)) ∧
    ¬ ConnectedSpace (PosRealizationSpace chi12) ∧
    connectedComponent posClassX1 ≠ connectedComponent posClassX2 ∧
    ¬ Joined posClassX1 posClassX2 ∧
    IsEmpty (Path posClassX1 posClassX2)) ∧
   (¬ IsPreconnected (RealizationSet chi12) ∧
    ¬ IsConnected (RealizationSet chi12) ∧
    ¬ ConnectedSpace (RealizationSet chi12) ∧
    connectedComponent (⟨matX1, matX1_mem_realizationSet⟩ : RealizationSet chi12) ≠
      connectedComponent (⟨matX2, matX2_mem_realizationSet⟩ : RealizationSet chi12) ∧
    ¬ Joined (⟨matX1, matX1_mem_realizationSet⟩ : RealizationSet chi12)
             (⟨matX2, matX2_mem_realizationSet⟩ : RealizationSet chi12) ∧
    IsEmpty (Path (⟨matX1, matX1_mem_realizationSet⟩ : RealizationSet chi12)
                  (⟨matX2, matX2_mem_realizationSet⟩ : RealizationSet chi12))) ∧
   (¬ IsPreconnected (PosRealizationSet chi12) ∧
    ¬ IsConnected (PosRealizationSet chi12) ∧
    ¬ ConnectedSpace (PosRealizationSet chi12) ∧
    connectedComponent (⟨matX1, matX1_mem_posRealizationSet⟩ : PosRealizationSet chi12) ≠
      connectedComponent (⟨matX2, matX2_mem_posRealizationSet⟩ : PosRealizationSet chi12) ∧
    ¬ Joined (⟨matX1, matX1_mem_posRealizationSet⟩ : PosRealizationSet chi12)
             (⟨matX2, matX2_mem_posRealizationSet⟩ : PosRealizationSet chi12) ∧
    IsEmpty (Path (⟨matX1, matX1_mem_posRealizationSet⟩ : PosRealizationSet chi12)
                  (⟨matX2, matX2_mem_posRealizationSet⟩ : PosRealizationSet chi12)))) ∧
  ((∀ (π : Equiv.Perm (Fin 12)) (ε : ℤ), IsSignedAutomorphism chi12 π ε → π = 1 ∧ ε = 1) ∧
   Nonempty (RelabelingQuotient chi12 ≃ₜ RealizationSpace chi12) ∧
   (¬ IsPreconnected (Set.univ : Set (RelabelingQuotient chi12)) ∧
    ¬ IsConnected (Set.univ : Set (RelabelingQuotient chi12)) ∧
    ¬ ConnectedSpace (RelabelingQuotient chi12) ∧
    connectedComponent relabelClassX1 ≠ connectedComponent relabelClassX2 ∧
    ¬ Joined relabelClassX1 relabelClassX2 ∧
    IsEmpty (Path relabelClassX1 relabelClassX2)))

/-- Bundled proof of `TwelvePointDisconnectedRealizationSpaceStatement`. -/
theorem twelve_point_disconnected_realization_space :
    TwelvePointDisconnectedRealizationSpaceStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨matrixChirotope_matX1, matrixChirotope_matX2, chi12_no_loops, chi12_simple,
      thirteenLines_card, lineTriples_card,
      fun i j k hij hik hjk ↦ chi12_eq_zero_iff_lineTriple hij hik hjk⟩
  · exact ⟨det3_paramVec_1_10_11, continuous_sepOnSpace, sepOnSpace_ne_zero,
      sepOnSpace_classX1, sepOnSpace_classX2⟩
  · exact ⟨realizationSpace_disconnected,
      ⟨realizationSpaceHomeomorphPos⟩,
      posRealizationSpace_disconnected,
      realizationSet_disconnected,
      posRealizationSet_disconnected⟩
  · exact ⟨signed_automorphism_trivial,
      ⟨relabelingQuotientHomeomorph⟩,
      relabelingQuotient_disconnected⟩

/-- **12-Element Rank-3 Oriented Matroid with a Disconnected Realization Space**:
there exists a realizable simple rank-3 chirotope `χ` on 12 elements (every element lies in a
basis, so `χ` has rank 3 and no loops, and no two distinct elements are parallel or antiparallel)
whose Tsukamoto realization space `R(χ)`, positive quotient realization space `R⁺(χ)`, and
relabeling quotient `R(χ) / Aut±(χ)` are all nonempty and disconnected (`¬ IsPreconnected univ`),
with trivial signed automorphism group (`π = 1 ∧ ε = 1`). -/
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
      (∀ (π : Equiv.Perm (Fin 12)) (ε : ℤ), IsSignedAutomorphism χ π ε → π = 1 ∧ ε = 1) :=
  ⟨chi12,
   chi12_no_loops,
   chi12_simple,
   ⟨classX1⟩,
   ⟨posClassX1⟩,
   ⟨relabelClassX1⟩,
   realizationSpace_disconnected.1,
   posRealizationSpace_disconnected.1,
   relabelingQuotient_disconnected.1,
   signed_automorphism_trivial⟩

end DisconnectedRealizationSpace
