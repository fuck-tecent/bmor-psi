import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Primitive
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Poles
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.IC.Curve
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/IC/Theorem.lean
-/

open Polynomial

namespace RationalFibre

open IC

variable {k : Type*} [Field k]

 
def NonPlane (V : ValuationSubring (FunField k)) : Prop :=
  ¬ ∀ P : Poly2 k, algebraMap (Poly2 k) (FunField k) P ∈ V

 
def InputIC (F G : Poly2 k) : Prop :=
  ∀ V : ValuationSubring (FunField k),
    (∀ z ∈ baseField F, z ∈ V) → algebraMap (Poly2 k) (FunField k) G ∈ V → NonPlane V →
    ∃ p : k[X][X], p.Monic ∧
      V.valuation (bev (algebraMap k (FunField k)) (algebraMap (Poly2 k) (FunField k) F)
        (algebraMap (Poly2 k) (FunField k) G) p) < 1

namespace IC


 
theorem exists_relation {F G : Poly2 k} (hind : AlgebraicIndependent k ![F, G]) (i : Fin 2) :
    ∃ A : (k[X][X])[X], A ≠ 0 ∧ 1 ≤ A.natDegree ∧
      (A.map (bev MvPolynomial.C F G)).eval (MvPolynomial.X i) = 0 := by
  have hb : IsTranscendenceBasis k ![F, G] := by
    apply hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  haveI := hb.isAlgebraic
  set S := Algebra.adjoin k (Set.range ![F, G])
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := S) (MvPolynomial.X i : Poly2 k)
  
  have hsurj : ∀ y ∈ S, ∃ b : k[X][X], bev MvPolynomial.C F G b = y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      fin_cases j
      · exact ⟨C X, by simp [bev_apply]⟩
      · exact ⟨X, by simp [bev_apply]⟩
    | algebraMap r => exact ⟨C (C r), by rw [bev_C_C]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, map_mul _ _ _⟩
  set q : (Poly2 k)[X] := p.map (algebraMap S (Poly2 k))
  have hqlift : q ∈ Polynomial.lifts (bev MvPolynomial.C F G) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨b, hb⟩ := hsurj _ (p.coeff n).2
    exact ⟨b, by rw [hb, coeff_map]; rfl⟩
  obtain ⟨A, hA, hAdeg⟩ := exists_natDegree_eq_of_mem_lifts hqlift
  have hinj : Function.Injective (algebraMap S (Poly2 k)) := Subtype.val_injective
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp0
  have hqe : q.eval (MvPolynomial.X i) = 0 := by rw [eval_map, ← aeval_def]; exact hp
  have hqdeg : 1 ≤ q.natDegree := by
    by_contra h
    have h0 : q.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h0, eval_C] at hqe
    apply hq0
    rw [eq_C_of_natDegree_eq_zero h0, hqe, C_0]
  refine ⟨A, ?_, by rw [hAdeg]; exact hqdeg, by rw [hA]; exact hqe⟩
  rintro rfl
  rw [Polynomial.map_zero] at hA
  exact hq0 hA.symm

end IC

 
lemma algebraMap_C_eq (c : k) :
    algebraMap (Poly2 k) (FunField k) (MvPolynomial.C c) = algebraMap k (FunField k) c := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

 
theorem inputIC_of_algebraicIndependent [IsAlgClosed k] {F G : Poly2 k}
    (hind : AlgebraicIndependent k ![F, G]) : InputIC F G := by
  classical
  intro V hKV hGV hNP
  set L := FunField k
  set Ω := AlgebraicClosure L
  set f : L →+* Ω := algebraMap L Ω
  set ι : Poly2 k →+* Ω := f.comp (algebraMap (Poly2 k) L)
  have hι : Function.Injective ι :=
    f.injective.comp (IsFractionRing.injective (Poly2 k) L)
  obtain ⟨𝒱, h𝒱⟩ := exists_comap_eq f V
  have hFL : algebraMap (Poly2 k) L F ∈ baseField F :=
    IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  have hkL : ∀ c : k, algebraMap k L c ∈ baseField F := fun c => (baseField F).algebraMap_mem c
  have hk : ∀ c : k, ι (MvPolynomial.C c) ∈ 𝒱 := by
    intro c
    change f (algebraMap (Poly2 k) L (MvPolynomial.C c)) ∈ 𝒱
    rw [h𝒱, algebraMap_C_eq]; exact hKV _ (hkL c)
  have hF𝒱 : ι F ∈ 𝒱 := (h𝒱 _).2 (hKV _ hFL)
  have hG𝒱 : ι G ∈ 𝒱 := (h𝒱 _).2 hGV
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  have hFc : ∀ c, F ≠ MvPolynomial.C c := by
    intro c hc
    apply hFtr
    rw [hc, ← MvPolynomial.algebraMap_eq]
    exact isAlgebraic_algebraMap c
  
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, algebraMap (Poly2 k) L (MvPolynomial.X i) ∉ V := by
    by_contra h
    push Not at h
    apply hNP
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [algebraMap_C_eq]; exact hKV _ (hkL c)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul]; exact mul_mem hp (h j)
  have hx : ι (MvPolynomial.X i) ∉ 𝒱 := fun h => hi ((h𝒱 _).1 h)
  obtain ⟨A, hA0, hAdeg, hA⟩ := exists_relation hind i
  obtain ⟨l₁, l₂, hnc, hl₁, hl₂, hQ⟩ := lemmaJ ι hι 𝒱 hk hF𝒱 hG𝒱 hFc i hx A hAdeg hA
  set res := IsLocalRing.residue 𝒱
  set ρ := kToV ι 𝒱 hk
  letI : Algebra k (IsLocalRing.ResidueField 𝒱) := (res.comp ρ).toAlgebra
  have halg : algebraMap k (IsLocalRing.ResidueField 𝒱) = res.comp ρ := rfl
  have hcomp : (algebraMap 𝒱 Ω).comp ρ = f.comp (algebraMap k L) := by
    refine RingHom.ext fun c => ?_
    change f (algebraMap (Poly2 k) L (MvPolynomial.C c)) = f (algebraMap k L c)
    rw [algebraMap_C_eq]
  
  have hmax : ∀ (y : 𝒱) (z : L), (y : Ω) = f z → res y = 0 → V.valuation z < 1 := by
    intro y z hyz hy
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at hy
    rw [← lt_one_comap_iff f h𝒱, ← hyz]; exact hy
  have hmemK : ∀ q : k[X], Polynomial.aeval (algebraMap (Poly2 k) L F) q ∈ baseField F := fun q =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (Polynomial.aeval_mem_adjoin_singleton k _)
  
  have htr : Transcendental k (l₁.eval 0) := by
    rw [hl₁]
    rintro ⟨q, hq0, hq⟩
    rw [aeval_def, halg, ← hom_eval₂] at hq
    set z : L := Polynomial.aeval (algebraMap (Poly2 k) L F) q
    have hz := hmax _ z (by
      change algebraMap 𝒱 Ω _ = _
      rw [hom_eval₂, hcomp]
      simp only [z, aeval_def]
      rw [hom_eval₂]
      rfl) hq
    rcases (valuation_lt_one_iff' V z).1 hz with h0 | h0
    · apply hFtr
      refine ⟨q, hq0, ?_⟩
      apply IsFractionRing.injective (Poly2 k) L
      rw [map_zero, ← h0]
      simp only [z]
      rw [Polynomial.aeval_algebraMap_apply]
    · exact h0 (hKV _ (inv_mem (hmemK q)))
  have hQ' : bev ((C : _ →+* (IsLocalRing.ResidueField 𝒱)[X]).comp
      (algebraMap k (IsLocalRing.ResidueField 𝒱))) l₁ l₂ A.leadingCoeff = 0 := hQ
  obtain ⟨p, hpm, hp⟩ := lemmaP (leadingCoeff_ne_zero.mpr hA0) hnc hQ' htr
  refine ⟨p, hpm, ?_⟩
  rw [hl₁, hl₂, halg, ← bev_map] at hp
  refine hmax _ _ ?_ hp
  change algebraMap 𝒱 Ω _ = _
  rw [bev_map, bev_map, hcomp]
  rfl

 
theorem inputIC_of_isKeller [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G) :
    InputIC F G :=
  inputIC_of_algebraicIndependent (algebraicIndependent_of_isKeller hK)

end RationalFibre
