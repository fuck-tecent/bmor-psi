import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Finsupp
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T07

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
section
section
open scoped WithZero
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
noncomputable def riemannRochSpace (D : Divisor k F) : Submodule k F :=
  { carrier := {f : F | ∀ P : Place k F, P.valuation f ≤ WithZero.exp (D.coeff P)}, add_mem' {a b} ha hb P := (P.valuation.map_add a b).trans (max_le (ha P) (hb P))
    zero_mem' P := by simp
    smul_mem' c f hf P := by
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [Algebra.smul_def, map_mul, P.isTrivialOn.eq_one c hc, one_mul]
        exact hf P
  }
noncomputable def Divisor.dim (D : Divisor k F) : ℕ :=
  Module.finrank k (riemannRochSpace D)
theorem Divisor.dim_def (D : Divisor k F) :
    Divisor.dim D = Module.finrank k (riemannRochSpace D) := (rfl)
@[simp]
theorem mem_riemannRochSpace_iff {D : Divisor k F} {f : F} :
    f ∈ riemannRochSpace D ↔ ∀ P : Place k F, P.valuation f ≤ WithZero.exp (D.coeff P) :=
  (Iff.rfl)
theorem mem_riemannRochSpace_iff_neg_le_ord {D : Divisor k F} {f : F} (hf : f ≠ 0) :
    f ∈ riemannRochSpace D ↔ ∀ P : Place k F, -D.coeff P ≤ P.ord f := by
  rw [mem_riemannRochSpace_iff]
  refine forall_congr' fun P ↦ ?_
  rw [P.valuation_eq_exp_neg_ord hf, WithZero.exp_le_exp]
  omega
theorem mem_riemannRochSpace_of_pow_mem {n : ℕ} (hn : 0 < n) {D E : Divisor k F}
    (hDE : ∀ P : Place k F, D.coeff P < n * (E.coeff P + 1)) {f : F}
    (hf : f ^ n ∈ riemannRochSpace D) : f ∈ riemannRochSpace E := by
  rcases eq_or_ne f 0 with rfl | h0
  · exact zero_mem _
  rw [mem_riemannRochSpace_iff_neg_le_ord h0]
  intro P
  have hord := (mem_riemannRochSpace_iff_neg_le_ord (pow_ne_zero n h0)).mp hf P
  rw [P.ord_pow] at hord
  have := hDE P
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  nlinarith
theorem mem_riemannRochSpace_zsmul_ofPoint_iff {P : Place k F} {n : ℤ} {f : F} (hf : f ≠ 0) :
    f ∈ riemannRochSpace (n • WeilDivisor.ofPoint P) ↔
      -n ≤ P.ord f ∧ ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord f := by
  rw [mem_riemannRochSpace_iff_neg_le_ord hf]
  constructor
  · refine fun h ↦ ⟨by simpa using h P, fun Q hQ ↦ ?_⟩
    simpa [WeilDivisor.coeff_ofPoint_of_ne hQ] using h Q
  · rintro ⟨hP, hQ⟩ Q
    rcases eq_or_ne Q P with rfl | hQP
    · simpa using hP
    · simpa [WeilDivisor.coeff_ofPoint_of_ne hQP] using hQ Q hQP
theorem riemannRochSpace_mono {D E : Divisor k F} (h : D ≤ E) :
    riemannRochSpace D ≤ riemannRochSpace E := by
  intro f hf
  rw [mem_riemannRochSpace_iff] at hf ⊢
  exact fun P ↦ (hf P).trans (WithZero.exp_le_exp.mpr (WeilDivisor.coeff_le_coeff h P))
theorem riemannRochSpace_monotone :
    Monotone (riemannRochSpace : Divisor k F → Submodule k F) :=
  fun _ _ ↦ riemannRochSpace_mono
@[simp]
theorem riemannRochSpace_inf (D E : Divisor k F) :
    riemannRochSpace (D ⊓ E) = riemannRochSpace D ⊓ riemannRochSpace E := by
  ext f
  by_cases hf : f = 0
  · simp [hf]
  rw [Submodule.mem_inf, mem_riemannRochSpace_iff_neg_le_ord hf,
    mem_riemannRochSpace_iff_neg_le_ord hf, mem_riemannRochSpace_iff_neg_le_ord hf]
  simp only [WeilDivisor.coeff_inf, ← forall_and]
  exact forall_congr' fun P ↦ by omega
theorem riemannRochSpace_sub_ofFinset_eq {D : Divisor k F} {T : Finset (Place k F)}
    (hT : ∀ P ∈ T, riemannRochSpace (D - WeilDivisor.ofPoint P) = riemannRochSpace D) :
    riemannRochSpace (D - WeilDivisor.ofFinset T) = riemannRochSpace D := by
  classical
  refine le_antisymm (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.isEffective_iff_zero_le.mp
    (WeilDivisor.isEffective_ofFinset T)))) fun f hf ↦ ?_
  refine mem_riemannRochSpace_iff.mpr fun Q ↦ ?_
  by_cases hQ : Q ∈ T
  · rw [← hT Q hQ, mem_riemannRochSpace_iff] at hf
    simpa [hQ] using hf Q
  · simpa [hQ] using mem_riemannRochSpace_iff.mp hf Q
theorem one_mem_riemannRochSpace_iff {D : Divisor k F} :
    (1 : F) ∈ riemannRochSpace D ↔ 0 ≤ D := by
  rw [mem_riemannRochSpace_iff, WeilDivisor.le_iff]
  simp only [map_one, WeilDivisor.coeff_zero, WithZero.one_le_exp_iff]
theorem mul_mem_riemannRochSpace_add {A B : Divisor k F} {f g : F}
    (hf : f ∈ riemannRochSpace A) (hg : g ∈ riemannRochSpace B) :
    f * g ∈ riemannRochSpace (A + B) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hf0 hg0)]
  intro P
  rw [P.ord_mul hf0 hg0, WeilDivisor.coeff_add]
  have hfP := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
  have hgP := (mem_riemannRochSpace_iff_neg_le_ord hg0).mp hg P
  omega
theorem pow_mem_riemannRochSpace_zsmul {A : Divisor k F} {f : F} (hf : f ∈ riemannRochSpace A)
    (n : ℕ) : f ^ n ∈ riemannRochSpace ((n : ℤ) • A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact mul_mem_riemannRochSpace_add ih hf
theorem riemannRochSpace_mul_le_riemannRochSpace_add (A B : Divisor k F) :
    riemannRochSpace A * riemannRochSpace B ≤ riemannRochSpace (A + B) :=
  Submodule.mul_le.mpr fun _ hf _ hg ↦ mul_mem_riemannRochSpace_add hf hg
theorem riemannRochSpace_pow_le_riemannRochSpace_nsmul (A : Divisor k F) (n : ℕ) :
    riemannRochSpace A ^ n ≤ riemannRochSpace (n • A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact (mul_le_mul_left ih _).trans (riemannRochSpace_mul_le_riemannRochSpace_add _ _)
namespace Divisor
theorem ord_eq_neg_coeff_of_not_mem_sub_ofPoint {D : Divisor k F}
    {P : Place k F} {z : F} (hz : z ∈ riemannRochSpace D)
    (hzsub : z ∉ riemannRochSpace (D - WeilDivisor.ofPoint P)) :
    P.ord z = -D.coeff P := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hzsub (Submodule.zero_mem _)
  have hlower := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz P
  have hnot : ¬-(D - WeilDivisor.ofPoint P).coeff P ≤ P.ord z := by
    intro hP
    apply hzsub
    rw [mem_riemannRochSpace_iff_neg_le_ord hz0]
    intro Q
    rcases eq_or_ne Q P with rfl | hQP
    · exact hP
    · simpa [hQP] using (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz Q
  simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hnot
  omega
end Divisor
theorem mem_riemannRochSpace_zero_iff (hF : IsFunctionField k F) {f : F} :
    f ∈ riemannRochSpace (0 : Divisor k F) ↔ f ∈ algebraicClosure k F := by
  rw [mem_riemannRochSpace_iff, Place.mem_algebraicClosure_iff_forall_mem_integers hF]
  simp [Place.mem_integers_iff]
theorem riemannRochSpace_zero (hF : IsFunctionField k F) :
    riemannRochSpace (0 : Divisor k F) =
      Subalgebra.toSubmodule (algebraicClosure k F).toSubalgebra := by
  ext f
  rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra]
  exact mem_riemannRochSpace_zero_iff hF
theorem riemannRochSpace_zero_of_isIntegrallyClosedIn (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    riemannRochSpace (0 : Divisor k F) = LinearMap.range (Algebra.linearMap k F) := by
  rw [riemannRochSpace_zero hF, algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hex]
  ext f
  simp [Algebra.mem_bot, eq_comm]
theorem riemannRochSpace_eq_bot_of_lt_zero (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : D < 0) : riemannRochSpace D = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  by_contra hf0
  have hmem : f ∈ algebraicClosure k F :=
    (mem_riemannRochSpace_zero_iff hF).mp (riemannRochSpace_mono hD.le hf)
  have hzero : ∀ P : Place k F, P.ord f = 0 := fun P ↦
    P.ord_eq_zero_of_isAlgebraic (mem_algebraicClosure_iff.mp hmem)
  refine hD.ne (le_antisymm hD.le (WeilDivisor.le_iff.mpr fun P ↦ ?_))
  have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
  rw [hzero P] at h1
  exact neg_nonpos.mp h1
section OnePlace
variable {D : Divisor k F} {P : Place k F} {t : F}
private lemma riemannRochSpace_le_filtration (D : Divisor k F) (P : Place k F) :
    riemannRochSpace D ≤ P.filtration (-D.coeff P) := fun f hf ↦ by
  rw [Place.mem_filtration_iff, neg_neg]
  exact mem_riemannRochSpace_iff.mp hf P
private lemma riemannRochSpace_add_ofPoint_le_filtration (D : Divisor k F) (P : Place k F) :
    riemannRochSpace (D + WeilDivisor.ofPoint P) ≤ P.filtration (-(D.coeff P + 1)) := by
  have h := riemannRochSpace_le_filtration (D + WeilDivisor.ofPoint P) P
  rwa [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self] at h
private lemma mem_riemannRochSpace_iff_mem_filtration {x : F}
    (hx : x ∈ riemannRochSpace (D + WeilDivisor.ofPoint P)) :
    x ∈ riemannRochSpace D ↔ x ∈ P.filtration (-D.coeff P) := by
  refine ⟨fun h ↦ riemannRochSpace_le_filtration D P h, fun h ↦ ?_⟩
  rw [Place.mem_filtration_iff, neg_neg] at h
  rw [mem_riemannRochSpace_iff]
  intro Q
  rcases eq_or_ne Q P with rfl | hQ
  · exact h
  · have hQ' := mem_riemannRochSpace_iff.mp hx Q
    rwa [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_of_ne hQ, add_zero] at hQ'
private noncomputable def residueEval (D : Divisor k F) (P : Place k F) {t : F}
    (ht : P.ord t = D.coeff P + 1) :
    riemannRochSpace (D + WeilDivisor.ofPoint P) →ₗ[k] P.ResidueField :=
  (Place.filtrationResidue (a := -(D.coeff P + 1)) (by rw [neg_neg]; exact ht)).comp
    (Submodule.inclusion (riemannRochSpace_add_ofPoint_le_filtration D P))
private lemma ker_residueEval (ht : P.ord t = D.coeff P + 1) (ht0 : t ≠ 0) :
    LinearMap.ker (residueEval D P ht) =
      Submodule.comap (riemannRochSpace (D + WeilDivisor.ofPoint P)).subtype
        (riemannRochSpace D) := by
  have hidx : -(D.coeff P + 1) + 1 = -D.coeff P := by ring
  ext x
  rw [LinearMap.mem_ker, residueEval, LinearMap.comp_apply,
    Place.filtrationResidue_eq_zero_iff _ ht0, Submodule.coe_inclusion, hidx,
    Submodule.mem_comap, Submodule.subtype_apply, mem_riemannRochSpace_iff_mem_filtration x.2]
private lemma finiteDimensional_and_finrank_add_ofPoint_le (hF : IsFunctionField k F)
    (D : Divisor k F) (P : Place k F) (h : FiniteDimensional k (riemannRochSpace D)) :
    FiniteDimensional k (riemannRochSpace (D + WeilDivisor.ofPoint P)) ∧
      Module.finrank k (riemannRochSpace (D + WeilDivisor.ofPoint P)) ≤
        Module.finrank k (riemannRochSpace D) + P.degree := by
  have : FiniteDimensional k P.ResidueField := Place.finiteDimensional_residueField P hF
  obtain ⟨t, ht0, ht⟩ := P.exists_ne_zero_ord_eq (D.coeff P + 1)
  have hle : riemannRochSpace D ≤ riemannRochSpace (D + WeilDivisor.ofPoint P) :=
    riemannRochSpace_mono (WeilDivisor.le_add_ofPoint D P)
  have hkerfin : FiniteDimensional k (LinearMap.ker (residueEval D P ht)) := by
    rw [ker_residueEval ht ht0]
    exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle).symm
  have hkerrank : Module.finrank k (LinearMap.ker (residueEval D P ht)) =
      Module.finrank k (riemannRochSpace D) := by
    rw [ker_residueEval ht ht0]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hquotfin : FiniteDimensional k
      (riemannRochSpace (D + WeilDivisor.ofPoint P) ⧸ LinearMap.ker (residueEval D P ht)) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange (residueEval D P ht)).symm
  have hfin : FiniteDimensional k (riemannRochSpace (D + WeilDivisor.ofPoint P)) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker (residueEval D P ht))
  refine ⟨hfin, ?_⟩
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.ker (residueEval D P ht))
  have hrange : Module.finrank k
      (riemannRochSpace (D + WeilDivisor.ofPoint P) ⧸ LinearMap.ker (residueEval D P ht)) ≤
        P.degree := by
    rw [(LinearMap.quotKerEquivRange (residueEval D P ht)).finrank_eq, Place.degree_eq_finrank]
    exact Submodule.finrank_le _
  omega
theorem finiteDimensional_riemannRochSpace_add_ofPoint (hF : IsFunctionField k F)
    (D : Divisor k F) (P : Place k F) (h : FiniteDimensional k (riemannRochSpace D)) :
    FiniteDimensional k (riemannRochSpace (D + WeilDivisor.ofPoint P)) :=
  (finiteDimensional_and_finrank_add_ofPoint_le hF D P h).1
theorem finrank_riemannRochSpace_add_ofPoint_le (hF : IsFunctionField k F) (D : Divisor k F)
    (P : Place k F) (h : FiniteDimensional k (riemannRochSpace D)) :
    Module.finrank k (riemannRochSpace (D + WeilDivisor.ofPoint P)) ≤
      Module.finrank k (riemannRochSpace D) + P.degree :=
  (finiteDimensional_and_finrank_add_ofPoint_le hF D P h).2
end OnePlace
theorem Divisor.dim_zero (hF : IsFunctionField k F) :
    Divisor.dim (0 : Divisor k F) = Module.finrank k (algebraicClosure k F) := by
  rw [Divisor.dim_def, riemannRochSpace_zero hF, Subalgebra.finrank_toSubmodule]
  rfl
theorem Divisor.dim_zero_eq_finrank_of_isIntegrallyClosedIn {k' : Type*} [Field k']
    [Algebra k k'] [Algebra k' F] [IsScalarTower k k' F]
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F)
    (hex : IsIntegrallyClosedIn k' F) :
    Divisor.dim (0 : Divisor k F) = Module.finrank k k' := by
  rw [Divisor.dim_zero hF, hF.algebraicClosure_eq_restrictScalars_bot hF' hex]
  calc
    Module.finrank k ((⊥ : IntermediateField k' F).restrictScalars k) =
        Module.finrank k (⊥ : IntermediateField k' F) := by rfl
    _ = Module.finrank k k' :=
      ((IntermediateField.botEquiv k' F).toLinearEquiv.restrictScalars k).finrank_eq
theorem finiteDimensional_riemannRochSpace_zero (hF : IsFunctionField k F) :
    FiniteDimensional k (riemannRochSpace (0 : Divisor k F)) := by
  have := hF.finiteDimensional_algebraicClosure
  rw [riemannRochSpace_zero hF]
  exact inferInstanceAs (FiniteDimensional k (algebraicClosure k F))
private lemma finiteDimensional_and_finrank_le_of_le (hF : IsFunctionField k F) :
    ∀ (m : ℕ) (D E : Divisor k F), D ≤ E → (Divisor.degree E - Divisor.degree D).toNat ≤ m →
      FiniteDimensional k (riemannRochSpace D) →
        FiniteDimensional k (riemannRochSpace E) ∧
          (Module.finrank k (riemannRochSpace E) : ℤ) ≤
            Module.finrank k (riemannRochSpace D) +
              (Divisor.degree E - Divisor.degree D) := by
  intro m
  induction m with
  | zero =>
    intro D E hDE hm hfin
    have hd : Divisor.degree D ≤ Divisor.degree E := Divisor.degree_le_of_le hDE
    have hDE' : D = E := Divisor.eq_of_le_of_degree_eq hF hDE (by omega)
    subst hDE'
    exact ⟨hfin, by omega⟩
  | succ m ih =>
    intro D E hDE hm hfin
    have hd : Divisor.degree D ≤ Divisor.degree E := Divisor.degree_le_of_le hDE
    rcases eq_or_ne D E with rfl | hne
    · exact ⟨hfin, by omega⟩
    obtain ⟨P, hP⟩ : ∃ P : Place k F, D.coeff P < E.coeff P := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      exact hne (WeilDivisor.ext fun P ↦ le_antisymm (WeilDivisor.coeff_le_coeff hDE P) (hcon P))
    have hPdeg : 1 ≤ (P.degree : ℤ) := by
      exact_mod_cast P.one_le_degree_of_isFunctionField hF
    have hstep : D + WeilDivisor.ofPoint P ≤ E := WeilDivisor.le_iff.mpr fun Q ↦ by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self]
        omega
      · rw [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_of_ne hQ, add_zero]
        exact WeilDivisor.coeff_le_coeff hDE Q
    have hdeg : Divisor.degree (D + WeilDivisor.ofPoint P) =
        Divisor.degree D + (P.degree : ℤ) := by
      rw [Divisor.degree_add, Divisor.degree_ofPoint]
    have hfin' := finiteDimensional_riemannRochSpace_add_ofPoint hF D P hfin
    have hrank := finrank_riemannRochSpace_add_ofPoint_le hF D P hfin
    obtain ⟨hfinE, hleE⟩ := ih (D + WeilDivisor.ofPoint P) E hstep (by omega) hfin'
    exact ⟨hfinE, by omega⟩
theorem finiteDimensional_riemannRochSpace (hF : IsFunctionField k F) (D : Divisor k F) :
    FiniteDimensional k (riemannRochSpace D) := by
  have := (finiteDimensional_and_finrank_le_of_le hF
    (Divisor.degree D⁺ - Divisor.degree (0 : Divisor k F)).toNat 0 D⁺
    (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_posPart D)) le_rfl
    (finiteDimensional_riemannRochSpace_zero hF)).1
  exact Submodule.finiteDimensional_of_le (riemannRochSpace_mono (le_posPart D))
theorem Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot (hF : IsFunctionField k F)
    (D : Divisor k F) : Divisor.dim D = 0 ↔ riemannRochSpace D = ⊥ := by
  let _ := finiteDimensional_riemannRochSpace hF D
  rw [Divisor.dim_def, Submodule.finrank_eq_zero]
theorem Divisor.one_le_dim_iff_riemannRochSpace_ne_bot (hF : IsFunctionField k F)
    (D : Divisor k F) : 1 ≤ Divisor.dim D ↔ riemannRochSpace D ≠ ⊥ := by
  let _ := finiteDimensional_riemannRochSpace hF D
  rw [Divisor.dim_def, Submodule.one_le_finrank_iff]
theorem Divisor.dim_mono (hF : IsFunctionField k F) {D E : Divisor k F} (h : D ≤ E) :
    Divisor.dim D ≤ Divisor.dim E := by
  have := finiteDimensional_riemannRochSpace hF E
  exact Submodule.finrank_mono (riemannRochSpace_mono h)
theorem Divisor.dim_le_dim_add_degree_sub (hF : IsFunctionField k F) {D E : Divisor k F}
    (h : D ≤ E) :
    (Divisor.dim E : ℤ) ≤ Divisor.dim D + (Divisor.degree E - Divisor.degree D) :=
  (finiteDimensional_and_finrank_le_of_le hF (Divisor.degree E - Divisor.degree D).toNat D E h
    le_rfl (finiteDimensional_riemannRochSpace hF D)).2
theorem finrank_quotient_riemannRochSpace_le_degree_sub (hF : IsFunctionField k F)
    {D E : Divisor k F} (h : D ≤ E) :
    (Module.finrank k (riemannRochSpace E ⧸
        (riemannRochSpace D).submoduleOf (riemannRochSpace E)) : ℤ) ≤
      Divisor.degree E - Divisor.degree D := by
  have := finiteDimensional_riemannRochSpace hF E
  have hsub : Module.finrank k
      ((riemannRochSpace D).submoduleOf (riemannRochSpace E)) = Divisor.dim D :=
    (Submodule.submoduleOfEquivOfLe (riemannRochSpace_mono h)).finrank_eq.trans
      (Divisor.dim_def D).symm
  have hquot := Submodule.finrank_quotient_add_finrank
    ((riemannRochSpace D).submoduleOf (riemannRochSpace E))
  have hE : Module.finrank k (riemannRochSpace E) = Divisor.dim E := (Divisor.dim_def E).symm
  have hle := Divisor.dim_le_dim_add_degree_sub hF h
  omega
theorem rank_quotient_riemannRochSpace_add_dim (hF : IsFunctionField k F) {D E : Divisor k F}
    (h : D ≤ E) :
    Module.rank k (riemannRochSpace E ⧸ (riemannRochSpace D).submoduleOf (riemannRochSpace E)) +
        (Divisor.dim D : Cardinal) = (Divisor.dim E : Cardinal) := by
  have hfinE := finiteDimensional_riemannRochSpace hF E
  have hfinD := finiteDimensional_riemannRochSpace hF D
  have hsub : Module.rank k ((riemannRochSpace D).submoduleOf (riemannRochSpace E)) =
      (Divisor.dim D : Cardinal) := by
    rw [(Submodule.submoduleOfEquivOfLe (riemannRochSpace_mono h)).rank_eq, Divisor.dim_def,
      Module.finrank_eq_rank]
  have hdimE : (Divisor.dim E : Cardinal) = Module.rank k (riemannRochSpace E) := by
    rw [Divisor.dim_def, Module.finrank_eq_rank]
  have hquot := Submodule.rank_quotient_add_rank
    ((riemannRochSpace D).submoduleOf (riemannRochSpace E))
  rw [hsub] at hquot
  rw [hdimE]
  exact hquot
theorem Divisor.dim_le_degree_posPart_add_finrank (hF : IsFunctionField k F) (D : Divisor k F) :
    (Divisor.dim D : ℤ) ≤
      Divisor.degree D⁺ + Module.finrank k (algebraicClosure k F) := by
  have hmono : Divisor.dim D ≤ Divisor.dim D⁺ := Divisor.dim_mono hF (le_posPart D)
  have h := Divisor.dim_le_dim_add_degree_sub hF
    (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_posPart D))
  rw [Divisor.dim_zero hF, Divisor.degree_zero] at h
  omega
theorem Divisor.dim_le_degree_posPart_add_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    (Divisor.dim D : ℤ) ≤ Divisor.degree D⁺ + 1 := by
  have h := Divisor.dim_le_degree_posPart_add_finrank hF D
  rwa [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex] at h
theorem Divisor.dim_zero_of_isIntegrallyClosedIn (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) : Divisor.dim (0 : Divisor k F) = 1 := by
  rw [Divisor.dim_zero hF]
  exact isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex
theorem Divisor.exists_mem_riemannRochSpace_transcendental (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (hD : 2 ≤ Divisor.dim D) :
    ∃ x ∈ riemannRochSpace D, Transcendental k x := by
  by_contra! h
  have hle : riemannRochSpace D ≤ riemannRochSpace 0 := fun x hx ↦
    (mem_riemannRochSpace_zero_iff hF).mpr (mem_algebraicClosure_iff.mpr (not_not.mp (h x hx)))
  have := finiteDimensional_riemannRochSpace hF (0 : Divisor k F)
  have := Submodule.finrank_mono hle
  rw [← Divisor.dim_def, ← Divisor.dim_def,
    Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] at this
  omega
theorem Divisor.dim_eq_zero_of_lt_zero (hF : IsFunctionField k F) {D : Divisor k F} (hD : D < 0) :
    Divisor.dim D = 0 := by
  exact (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF D).mpr
    (riemannRochSpace_eq_bot_of_lt_zero hF hD)
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
section
section
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
theorem mem_riemannRochSpace_units_iff (hF : IsFunctionField k F) {D : Divisor k F} {z : Fˣ} :
    (z : F) ∈ riemannRochSpace D ↔ 0 ≤ Divisor.principal hF z + D := by
  rw [mem_riemannRochSpace_iff_neg_le_ord (Units.ne_zero z), WeilDivisor.le_iff]
  refine forall_congr' fun P => ?_
  rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, Divisor.coeff_principal]
  omega
theorem mul_mem_riemannRochSpace_sub_principal (hF : IsFunctionField k F) (z : Fˣ)
    {A : Divisor k F} {f : F} (hf : f ∈ riemannRochSpace A) :
    (z : F) * f ∈ riemannRochSpace (A - Divisor.principal hF z) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨u, rfl⟩ : ∃ u : Fˣ, (u : F) = f := ⟨Units.mk0 f hf0, rfl⟩
  rw [← Units.val_mul, mem_riemannRochSpace_units_iff hF, Divisor.principal_mul]
  have hcancel : Divisor.principal hF z + Divisor.principal hF u +
      (A - Divisor.principal hF z) = Divisor.principal hF u + A := by abel
  rw [hcancel]
  exact (mem_riemannRochSpace_units_iff hF).mp hf
noncomputable def riemannRochSpaceEquivSubPrincipal (hF : IsFunctionField k F) (z : Fˣ)
    (A : Divisor k F) :
    riemannRochSpace A ≃ₗ[k] riemannRochSpace (A - Divisor.principal hF z) := by
  have hback : ∀ f ∈ riemannRochSpace (A - Divisor.principal hF z),
      ((z⁻¹ : Fˣ) : F) * f ∈ riemannRochSpace A := by
    intro f hf
    have h := mul_mem_riemannRochSpace_sub_principal hF z⁻¹ hf
    rwa [Divisor.principal_inv, sub_neg_eq_add, sub_add_cancel] at h
  refine (z.mulLeftLinearEquiv k F).ofSubmodules _ _ (le_antisymm ?_ ?_)
  · rintro f ⟨g, hg, rfl⟩
    exact mul_mem_riemannRochSpace_sub_principal hF z hg
  · intro f hf
    refine ⟨(z.mulLeftLinearEquiv k F).symm f, ?_, ?_⟩
    · exact hback f hf
    · exact (z.mulLeftLinearEquiv k F).apply_symm_apply f
@[simp]
theorem riemannRochSpaceEquivSubPrincipal_apply (hF : IsFunctionField k F) (z : Fˣ)
    (A : Divisor k F) (f : riemannRochSpace A) :
    (riemannRochSpaceEquivSubPrincipal hF z A f : F) = (z : F) * (f : F) := by
  rw [riemannRochSpaceEquivSubPrincipal, LinearEquiv.ofSubmodules_apply,
    Units.mulLeftLinearEquiv_apply]
@[simp]
theorem riemannRochSpaceEquivSubPrincipal_symm_apply (hF : IsFunctionField k F) (z : Fˣ)
    (A : Divisor k F) (f : riemannRochSpace (A - Divisor.principal hF z)) :
    ((riemannRochSpaceEquivSubPrincipal hF z A).symm f : F) = (z⁻¹ : Fˣ) * (f : F) := by
  rw [riemannRochSpaceEquivSubPrincipal, LinearEquiv.ofSubmodules_symm_apply,
    Units.symm_mulLeftLinearEquiv_apply]
theorem Divisor.dim_sub_principal (hF : IsFunctionField k F) (z : Fˣ) (A : Divisor k F) :
    Divisor.dim (A - Divisor.principal hF z) = Divisor.dim A := by
  rw [Divisor.dim_def, Divisor.dim_def]
  exact ((riemannRochSpaceEquivSubPrincipal hF z A).finrank_eq).symm
theorem Divisor.dim_eq_of_linearlyEquivalent (hF : IsFunctionField k F) {A B : Divisor k F}
    (h : (Place.orderSystem hF).LinearlyEquivalent A B) :
    Divisor.dim A = Divisor.dim B := by
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp h
  have hB : B = A - Divisor.principal hF z := by rw [hz]; abel
  rw [hB, Divisor.dim_sub_principal]
@[simp]
theorem Divisor.dim_principal (hF : IsFunctionField k F) (z : Fˣ) :
    Divisor.dim (Divisor.principal hF z) = Module.finrank k (algebraicClosure k F) := by
  have hlin : (Place.orderSystem hF).LinearlyEquivalent (Divisor.principal hF z)
      (0 : Divisor k F) :=
    (Divisor.linearlyEquivalent_iff hF).mpr ⟨z, by simp⟩
  rw [Divisor.dim_eq_of_linearlyEquivalent hF hlin, Divisor.dim_zero hF]
theorem Divisor.dim_principal_of_isIntegrallyClosedIn (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (z : Fˣ) :
    Divisor.dim (Divisor.principal hF z) = 1 := by
  rw [Divisor.dim_principal hF, isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex]
theorem Divisor.eq_of_linearlyEquivalent_of_dim_eq_dim_zero (hF : IsFunctionField k F)
    {D E : Divisor k F} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hdim : Divisor.dim D = Divisor.dim (0 : Divisor k F))
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) : D = E := by
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp h
  have hmem : (z : F) ∈ riemannRochSpace E := by
    rw [mem_riemannRochSpace_units_iff hF, hz]
    simpa using hD
  have hdimE : Divisor.dim E = Divisor.dim (0 : Divisor k F) := by
    rw [← Divisor.dim_eq_of_linearlyEquivalent hF h]
    exact hdim
  have : FiniteDimensional k (riemannRochSpace E) := finiteDimensional_riemannRochSpace hF E
  have heq : riemannRochSpace (0 : Divisor k F) = riemannRochSpace E := by
    refine Submodule.eq_of_le_of_finrank_eq (riemannRochSpace_mono hE) ?_
    rw [← Divisor.dim_def, ← Divisor.dim_def, hdimE]
  have hz0 : Divisor.principal hF z = 0 :=
    (Divisor.principal_eq_zero_iff_mem_algebraicClosure hF z).mpr
      ((mem_riemannRochSpace_zero_iff hF).mp (heq.ge hmem))
  rw [hz0] at hz
  exact sub_eq_zero.mp hz.symm
theorem Divisor.eq_of_linearlyEquivalent_of_dim_eq_one (hF : IsFunctionField k F)
    {D E : Divisor k F} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hdim : Divisor.dim D = 1)
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) : D = E := by
  apply Divisor.eq_of_linearlyEquivalent_of_dim_eq_dim_zero hF hD hE ?_ h
  have hpos : 0 < Divisor.dim (0 : Divisor k F) := by
    rw [Divisor.dim_zero hF]
    let _ := hF.finiteDimensional_algebraicClosure
    exact Module.finrank_pos
  have hle := Divisor.dim_mono hF hD
  omega
theorem riemannRochSpace_ne_bot_iff (hF : IsFunctionField k F) {D : Divisor k F} :
    riemannRochSpace D ≠ ⊥ ↔
      ∃ D' : Divisor k F, 0 ≤ D' ∧ (Place.orderSystem hF).LinearlyEquivalent D D' := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨f, hf, hf0⟩
    refine ⟨Divisor.principal hF (Units.mk0 f hf0) + D, ?_, ?_⟩
    · exact (mem_riemannRochSpace_units_iff hF (z := Units.mk0 f hf0)).mp hf
    · refine (Divisor.linearlyEquivalent_iff hF).mpr ⟨(Units.mk0 f hf0)⁻¹, ?_⟩
      rw [Divisor.principal_inv]
      abel
  · rintro ⟨D', hD', hequiv⟩
    obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hequiv
    refine ⟨((z⁻¹ : Fˣ) : F), ?_, Units.ne_zero _⟩
    refine (mem_riemannRochSpace_units_iff hF).mpr ?_
    rw [Divisor.principal_inv, hz]
    have hcancel : -(D - D') + D = D' := by abel
    rw [hcancel]
    exact hD'
theorem mem_riemannRochSpace_poles (hF : IsFunctionField k F) (z : Fˣ) :
    (z : F) ∈ riemannRochSpace (Divisor.poles hF z) := by
  rw [mem_riemannRochSpace_units_iff hF, ← Divisor.zeros_sub_poles, sub_add_cancel]
  exact (Divisor.isEffective_zeros hF z).zero_le
theorem poles_le_iff_mem_riemannRochSpace (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : WeilDivisor.IsEffective D) (z : Fˣ) :
    Divisor.poles hF z ≤ D ↔ (z : F) ∈ riemannRochSpace D := by
  refine ⟨fun h ↦ riemannRochSpace_mono h (mem_riemannRochSpace_poles hF z), fun h ↦ ?_⟩
  rw [mem_riemannRochSpace_units_iff hF, WeilDivisor.le_iff] at h
  refine WeilDivisor.le_iff.mpr fun P ↦ ?_
  have hP := h P
  rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, Divisor.coeff_principal] at hP
  rw [Divisor.coeff_poles]
  have := (WeilDivisor.isEffective_iff D).mp hD P
  omega
theorem poles_eq_sup_poles_of_mem_riemannRochSpace (hF : IsFunctionField k F) {x y u : Fˣ}
    {c : k} (hu : (u : F) = x - c • (y : F))
    (hy : (y : F) ∈ riemannRochSpace (Divisor.poles hF u)) :
    Divisor.poles hF u = Divisor.poles hF x ⊔ Divisor.poles hF y := by
  have hux : (x : F) = u + c • (y : F) := by
    rw [hu, sub_add_cancel]
  have hsup : WeilDivisor.IsEffective (Divisor.poles hF x ⊔ Divisor.poles hF y) :=
    (Divisor.isEffective_poles hF x).sup
  refine le_antisymm ((poles_le_iff_mem_riemannRochSpace hF hsup u).mpr ?_) (sup_le ?_ ?_)
  · rw [hu]
    exact sub_mem (riemannRochSpace_mono le_sup_left (mem_riemannRochSpace_poles hF x))
      (Submodule.smul_mem _ c
        (riemannRochSpace_mono le_sup_right (mem_riemannRochSpace_poles hF y)))
  · rw [poles_le_iff_mem_riemannRochSpace hF (Divisor.isEffective_poles hF u), hux]
    exact add_mem (mem_riemannRochSpace_poles hF u) (Submodule.smul_mem _ c hy)
  · exact (poles_le_iff_mem_riemannRochSpace hF (Divisor.isEffective_poles hF u) y).mpr hy
theorem pow_mem_riemannRochSpace_zsmul_poles (hF : IsFunctionField k F) (z : Fˣ) (n : ℕ) :
    (z : F) ^ n ∈ riemannRochSpace ((n : ℤ) • Divisor.poles hF z) :=
  pow_mem_riemannRochSpace_zsmul (mem_riemannRochSpace_poles hF z) n
theorem pow_mem_riemannRochSpace_zsmul_poles_of_le (hF : IsFunctionField k F) (z : Fˣ) {i : ℕ}
    {m : ℤ} (h : (i : ℤ) ≤ m) : (z : F) ^ i ∈ riemannRochSpace (m • Divisor.poles hF z) :=
  riemannRochSpace_mono ((Divisor.isEffective_poles hF z).zsmul_le_zsmul h)
    (pow_mem_riemannRochSpace_zsmul_poles hF z i)
theorem span_range_pow_le_riemannRochSpace_zsmul_poles (hF : IsFunctionField k F) (z : Fˣ)
    {n : ℕ} {m : ℤ} (h : (n : ℤ) ≤ m + 1) :
    Submodule.span k (Set.range fun i : Fin n ↦ (z : F) ^ (i : ℕ)) ≤
      riemannRochSpace (m • Divisor.poles hF z) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  have := i.isLt
  exact pow_mem_riemannRochSpace_zsmul_poles_of_le hF z (by omega)
theorem le_dim_zsmul_poles (hF : IsFunctionField k F) (z : Fˣ)
    (hz : Transcendental k (z : F)) {n : ℕ} {m : ℤ} (h : (n : ℤ) ≤ m + 1) :
    n ≤ Divisor.dim (m • Divisor.poles hF z) := by
  have := finiteDimensional_riemannRochSpace hF (m • Divisor.poles hF z)
  rw [Divisor.dim_def, ← hz.finrank_span_range_pow n]
  exact Submodule.finrank_mono (span_range_pow_le_riemannRochSpace_zsmul_poles hF z h)
theorem span_pow_mul_pow_le_riemannRochSpace_zsmul_sup_poles (hF : IsFunctionField k F)
    (x y : Fˣ) (n : ℤ) :
    Submodule.span k
        ((fun p : ℕ × ℕ ↦ (x : F) ^ p.1 * (y : F) ^ p.2) '' {p | ((p.1 + p.2 : ℕ) : ℤ) ≤ n}) ≤
      riemannRochSpace (n • (Divisor.poles hF x ⊔ Divisor.poles hF y)) := by
  rw [Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩
  have hH := (Divisor.isEffective_poles hF x).sup (E := Divisor.poles hF y)
  have hmem := mul_mem_riemannRochSpace_add
    (pow_mem_riemannRochSpace_zsmul (riemannRochSpace_mono (le_sup_left (b := Divisor.poles hF y))
      (mem_riemannRochSpace_poles hF x)) p.1)
    (pow_mem_riemannRochSpace_zsmul (riemannRochSpace_mono (le_sup_right (a := Divisor.poles hF x))
      (mem_riemannRochSpace_poles hF y)) p.2)
  rw [← add_zsmul] at hmem
  exact riemannRochSpace_mono (hH.zsmul_le_zsmul (by simp only [Set.mem_ofPred_eq] at hp; omega))
    hmem
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
section
section
open IntermediateField
namespace TauCeti
open AlgebraicGeometry
open scoped IntermediateField.algebraAdjoinAdjoin
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
private theorem degree_zeros_le_finrank_adjoin (hF : IsFunctionField k F) {z : F} (hz : z ≠ 0)
    [FiniteDimensional k⟮z⟯ F] :
    Divisor.degree (Divisor.zeros hF (Units.mk0 z hz)) ≤ (Module.finrank k⟮z⟯ F : ℤ) := by
  have hsupport : ∀ P ∈ (Divisor.zeros hF (Units.mk0 z hz)).support, 0 < P.ord z :=
    fun P hP ↦ (Divisor.mem_support_zeros_iff hF).mp hP
  have hbound := Place.sum_ord_mul_degree_le_finrank hsupport
  calc
    Divisor.degree (Divisor.zeros hF (Units.mk0 z hz)) =
        ∑ P ∈ (Divisor.zeros hF (Units.mk0 z hz)).support,
          (Divisor.zeros hF (Units.mk0 z hz)) P * P.degree :=
      Divisor.degree_eq_sum_support _
    _ = ∑ P ∈ (Divisor.zeros hF (Units.mk0 z hz)).support,
          P.ord z * P.degree := Finset.sum_congr rfl fun P hP ↦ by
      change (Divisor.zeros hF (Units.mk0 z hz)).coeff P * P.degree =
        P.ord z * P.degree
      rw [Divisor.coeff_zeros, Units.val_mk0]
      rw [max_eq_left (hsupport P hP).le]
    _ ≤ (Module.finrank k⟮z⟯ F : ℤ) := hbound
theorem Divisor.card_mul_succ_le_dim_nsmul_poles_add (hF : IsFunctionField k F) (x : Fˣ)
    (hx : Transcendental k (x : F)) {ι : Type*} [Fintype ι]
    (c : ι → Fˣ) (hc : LinearIndependent k⟮(x : F)⟯ fun i ↦ (c i : F)) {C : Divisor k F}
    (hC : ∀ i, Divisor.poles hF (c i) ≤ C) (l : ℕ) :
    Fintype.card ι * (l + 1) ≤ Divisor.dim (l • Divisor.poles hF x + C) := by
  classical
  have hmem : ∀ p : ι × Fin (l + 1),
      (c p.1 : F) * (x : F) ^ (p.2 : ℕ) ∈ riemannRochSpace (l • Divisor.poles hF x + C) := by
    rintro ⟨i, j⟩
    have hjle : (j : ℕ) ≤ l := Nat.lt_succ_iff.mp j.isLt
    have hpow : Divisor.principal hF (x ^ (j : ℕ)) =
        (j : ℕ) • Divisor.principal hF x := by
      rw [← zpow_natCast x (j : ℕ), Divisor.principal_zpow, natCast_zsmul]
    have hsplit : l • Divisor.poles hF x =
        (j : ℕ) • Divisor.poles hF x + (l - (j : ℕ)) • Divisor.poles hF x := by
      rw [← add_nsmul, Nat.add_sub_cancel' hjle]
    have hkey : Divisor.principal hF (c i * x ^ (j : ℕ)) +
          (l • Divisor.poles hF x + C) =
        Divisor.zeros hF (c i) + (C - Divisor.poles hF (c i)) +
          (j : ℕ) • Divisor.zeros hF x + (l - (j : ℕ)) • Divisor.poles hF x := by
      rw [Divisor.principal_mul, hpow, hsplit,
        ← Divisor.zeros_sub_poles hF (c i), ← Divisor.zeros_sub_poles hF x]
      module
    have hnonneg : (0 : Divisor k F) ≤
        Divisor.principal hF (c i * x ^ (j : ℕ)) + (l • Divisor.poles hF x + C) := by
      rw [hkey]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · exact WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_zeros hF (c i))
      · exact sub_nonneg.mpr (hC i)
      · exact nsmul_nonneg
          (WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_zeros hF x)) _
      · exact nsmul_nonneg
          (WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF x)) _
    have hval : ((c i * x ^ (j : ℕ) : Fˣ) : F) = (c i : F) * (x : F) ^ (j : ℕ) := by
      rw [Units.val_mul, Units.val_pow_eq_pow_val]
    rw [← hval]
    exact (mem_riemannRochSpace_units_iff hF).mpr hnonneg
  have hfam := Transcendental.linearIndependent_mul_pow_fin hx hc (l + 1)
  have hv : LinearIndependent k fun p : ι × Fin (l + 1) ↦
      (⟨(c p.1 : F) * (x : F) ^ (p.2 : ℕ), hmem p⟩ :
        riemannRochSpace (l • Divisor.poles hF x + C)) := by
    refine LinearIndependent.of_comp (riemannRochSpace (l • Divisor.poles hF x + C)).subtype ?_
    simpa [Function.comp_def] using hfam
  have _ := finiteDimensional_riemannRochSpace hF (l • Divisor.poles hF x + C)
  have hcard := hv.fintype_card_le_finrank
  rw [Divisor.dim_def]
  simpa using hcard
private theorem degree_poles_eq_finrank_adjoin (hF : IsFunctionField k F) {x : F}
    (hx : Transcendental k x) (hx0 : x ≠ 0) :
    Divisor.degree (Divisor.poles hF (Units.mk0 x hx0)) =
      (Module.finrank k⟮x⟯ F : ℤ) := by
  classical
  let _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  let b := Module.finBasis k⟮x⟯ F
  let c : Fin (Module.finrank k⟮x⟯ F) → Fˣ := fun i ↦ Units.mk0 (b i) (b.ne_zero i)
  have hcLI : LinearIndependent k⟮x⟯ fun i ↦ (c i : F) := by
    simpa only [c, Units.val_mk0] using b.linearIndependent
  let B : Divisor k F := Divisor.poles hF (Units.mk0 x hx0)
  let C : Divisor k F := ∑ i, Divisor.poles hF (c i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
    WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF (c i))
  have hCi (i) : Divisor.poles hF (c i) ≤ C :=
    Finset.single_le_sum
      (fun j _ ↦ WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF (c j)))
      (Finset.mem_univ i)
  have hlower (n : ℕ) :
      Module.finrank k⟮x⟯ F * (n + 1) ≤
        Divisor.dim (n • B + C) := by
    simpa only [B, Fintype.card_fin] using
      Divisor.card_mul_succ_le_dim_nsmul_poles_add hF (Units.mk0 x hx0) hx c hcLI hCi n
  have hB : 0 ≤ B :=
    WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF _)
  have hBdeg : 0 ≤ Divisor.degree B := Divisor.degree_nonneg hB
  let d := (Divisor.degree B).toNat
  have hd : (d : ℤ) = Divisor.degree B := by
    exact Int.toNat_of_nonneg hBdeg
  have hCdeg : 0 ≤ Divisor.degree C := Divisor.degree_nonneg hC
  let e := (Divisor.degree C).toNat
  have he : (e : ℤ) = Divisor.degree C := Int.toNat_of_nonneg hCdeg
  let q := Module.finrank k (algebraicClosure k F)
  let n := e + q
  let E : Divisor k F := n • B + C
  have hE : 0 ≤ E := add_nonneg (nsmul_nonneg hB _) hC
  have hlow : Module.finrank k⟮x⟯ F * (n + 1) ≤ Divisor.dim E := by
    simpa only [E] using hlower n
  have hupp := Divisor.dim_le_degree_posPart_add_finrank hF E
  rw [WeilDivisor.posPart_eq_self_iff_isEffective.mpr
    (WeilDivisor.isEffective_iff_zero_le.mpr hE), Divisor.degree_add, map_nsmul] at hupp
  have hineq : ((Module.finrank k⟮x⟯ F * (n + 1) : ℕ) : ℤ) ≤
      (n : ℤ) * d + e + q := by
    calc
      ((Module.finrank k⟮x⟯ F * (n + 1) : ℕ) : ℤ) ≤ Divisor.dim E := by
        exact_mod_cast hlow
      _ ≤ (n : ℤ) * Divisor.degree B + Divisor.degree C + q := by
        simpa only [E, q, nsmul_eq_mul] using hupp
      _ = (n : ℤ) * d + e + q := by rw [← hd, ← he]
  have hle : Module.finrank k⟮x⟯ F ≤ d := by
    by_contra hnot
    have hgt : d < Module.finrank k⟮x⟯ F := Nat.lt_of_not_ge hnot
    have hgtZ : (d : ℤ) + 1 ≤ Module.finrank k⟮x⟯ F := by exact_mod_cast hgt
    dsimp only [n] at hineq
    push_cast at hineq
    have hfactor : 0 ≤ (e : ℤ) + q + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hgtZ hfactor
    nlinarith
  have hdegree_ge : (Module.finrank k⟮x⟯ F : ℤ) ≤ Divisor.degree B := by
    rw [← hd]
    exact_mod_cast hle
  let _ : FiniteDimensional k⟮x⁻¹⟯ F := by
    rw [IntermediateField.adjoin_simple_inv]
    exact hF.finiteDimensional_adjoin hx
  have hdegree_le := degree_zeros_le_finrank_adjoin hF (inv_ne_zero hx0)
  have hunit : Units.mk0 x⁻¹ (inv_ne_zero hx0) = (Units.mk0 x hx0)⁻¹ := by
    ext
    simp only [Units.val_mk0, Units.val_inv_eq_inv_val]
  rw [hunit, ← Divisor.poles_eq_zeros_inv hF (Units.mk0 x hx0),
    IntermediateField.adjoin_simple_inv] at hdegree_le
  exact le_antisymm (by simpa only [B] using hdegree_le) hdegree_ge
namespace Divisor
@[simp]
theorem degree_poles (hF : IsFunctionField k F) (z : Fˣ)
    (hz : ¬ IsAlgebraic k (z : F)) :
    degree (poles hF z) = (Module.finrank k⟮(z : F)⟯ F : ℤ) := by
  have hunit : Units.mk0 (z : F) (Units.ne_zero z) = z := by ext; rfl
  simpa only [hunit] using degree_poles_eq_finrank_adjoin hF hz (Units.ne_zero z)
@[simp]
theorem degree_zeros (hF : IsFunctionField k F) (z : Fˣ)
    (hz : ¬ IsAlgebraic k (z : F)) :
    degree (zeros hF z) = (Module.finrank k⟮(z : F)⟯ F : ℤ) := by
  have hzinv : ¬IsAlgebraic k (z⁻¹ : F) := fun h ↦ hz (IsAlgebraic.inv_iff.mp h)
  have hzinv' : ¬IsAlgebraic k ((z⁻¹ : Fˣ) : F) := by
    simpa only [Units.val_inv_eq_inv_val] using hzinv
  have h := degree_poles hF z⁻¹ hzinv'
  rw [poles_eq_zeros_inv, inv_inv, Units.val_inv_eq_inv_val,
    IntermediateField.adjoin_simple_inv] at h
  exact h
theorem finrank_adjoin_le_degree_of_mem_riemannRochSpace (hF : IsFunctionField k F)
    {W : Divisor k F} (hW : 0 ≤ W) {x : F} (hxW : x ∈ riemannRochSpace W)
    (hxt : Transcendental k x) :
    (Module.finrank k⟮x⟯ F : ℤ) ≤ degree W := by
  have hdeg := degree_le_of_le ((poles_le_iff_mem_riemannRochSpace hF
    (WeilDivisor.isEffective_iff_zero_le.mpr hW) (Units.mk0 x hxt.ne_zero)).mpr hxW)
  rwa [degree_poles hF (Units.mk0 x hxt.ne_zero) hxt, Units.val_mk0] at hdeg
@[simp]
theorem degree_principal (hF : IsFunctionField k F) (z : Fˣ) :
    degree (principal hF z) = 0 := by
  by_cases hz : IsAlgebraic k (z : F)
  · rw [principal_eq_zero_of_isAlgebraic hF hz, degree_zero]
  · rw [← zeros_sub_poles hF z, degree_sub, degree_zeros hF z hz, degree_poles hF z hz,
      sub_self]
theorem degree_zeros_eq_degree_poles (hF : IsFunctionField k F) (z : Fˣ) :
    degree (zeros hF z) = degree (poles hF z) := by
  rw [← sub_eq_zero, ← degree_sub, zeros_sub_poles, degree_principal]
private theorem weightedDegree_placeDegree_eq_degree (D : Divisor k F) :
    WeilDivisor.weightedDegree (fun P : Place k F ↦ (P.degree : ℤ)) D = degree D := by
  rw [WeilDivisor.weightedDegree_apply, degree_apply]
end Divisor
namespace Place
theorem isWeightedDegreeZero_orderSystem (hF : IsFunctionField k F) :
    (Place.orderSystem hF).IsWeightedDegreeZero fun P ↦ (P.degree : ℤ) := by
  intro g
  rw [Divisor.principalDivisor_eq, Divisor.weightedDegree_placeDegree_eq_degree,
    Divisor.degree_principal]
theorem finrank_adjoin_eq_mul_degree_of_ord_eq_neg (hF : IsFunctionField k F) {z : F}
    {P : Place k F} {n : ℕ} (hn : n ≠ 0) (hP : P.ord z = -(n : ℤ))
    (hQ : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord z) :
    Module.finrank k⟮z⟯ F = n * P.degree := by
  have hz : z ≠ 0 := fun h0 ↦ hn (by simpa [h0] using hP)
  have hdeg := Divisor.degree_poles hF (Units.mk0 z hz)
    (P.transcendental_of_ord_ne_zero (by rw [Units.val_mk0, hP]; omega))
  rw [Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF (z := Units.mk0 z hz) hP hQ,
    Divisor.degree_zsmul, Divisor.degree_ofPoint, Units.val_mk0] at hdeg
  exact_mod_cast hdeg.symm
end Place
namespace Divisor
noncomputable def degreeClass (hF : IsFunctionField k F) :
    (Place.orderSystem hF).ClassGroup →+ ℤ :=
  (Place.orderSystem hF).weightedDegreeClass (fun P ↦ (P.degree : ℤ))
    (Place.isWeightedDegreeZero_orderSystem hF)
@[simp]
theorem degreeClass_divisorClass (hF : IsFunctionField k F) (D : Divisor k F) :
    degreeClass hF ((Place.orderSystem hF).divisorClass D) = degree D := by
  rw [degreeClass, (Place.orderSystem hF).weightedDegreeClass_divisorClass,
    weightedDegree_placeDegree_eq_degree]
theorem ker_degreeClass_eq_picZero (hF : IsFunctionField k F) :
    (degreeClass hF).ker = (Place.orderSystem hF).picZero (fun P ↦ (P.degree : ℤ))
      (Place.isWeightedDegreeZero_orderSystem hF) := (rfl)
noncomputable def degreeZeroClassHom (hF : IsFunctionField k F) :
    (degree (k := k) (F := F)).ker →+ (degreeClass hF).ker :=
  ((Place.orderSystem hF).weightedDegreeZeroClassHom (fun P ↦ (P.degree : ℤ))
      (Place.isWeightedDegreeZero_orderSystem hF)).comp
    (AddSubgroup.inclusion ker_degree_eq_weightedDegreeZeroSubgroup.le)
@[simp]
theorem coe_degreeZeroClassHom_apply (hF : IsFunctionField k F)
    (D : (degree (k := k) (F := F)).ker) :
    (degreeZeroClassHom hF D : (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass (D : Divisor k F) := (rfl)
theorem degreeZeroClassHom_surjective (hF : IsFunctionField k F) :
    Function.Surjective (degreeZeroClassHom hF) := fun c ↦ by
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).weightedDegreeZeroClassHom_surjective
    (Place.isWeightedDegreeZero_orderSystem hF) c
  refine ⟨⟨D, ker_degree_eq_weightedDegreeZeroSubgroup.ge D.2⟩, Subtype.ext ?_⟩
  rw [coe_degreeZeroClassHom_apply, ← hD,
    (Place.orderSystem hF).coe_weightedDegreeZeroClassHom_apply]
@[simp]
theorem degreeZeroClassHom_eq_zero_iff (hF : IsFunctionField k F)
    {D : (degree (k := k) (F := F)).ker} :
    degreeZeroClassHom hF D = 0 ↔ ∃ z : Fˣ, principal hF z = (D : Divisor k F) := by
  rw [Subtype.ext_iff, coe_degreeZeroClassHom_apply, ZeroMemClass.coe_zero,
    divisorClass_eq_zero_iff hF]
theorem degree_eq_of_linearlyEquivalent (hF : IsFunctionField k F) {A B : Divisor k F}
    (h : (Place.orderSystem hF).LinearlyEquivalent A B) : degree A = degree B := by
  simpa only [weightedDegree_placeDegree_eq_degree] using
    (Place.orderSystem hF).weightedDegree_eq_of_linearlyEquivalent
      (fun P ↦ (P.degree : ℤ)) (Place.isWeightedDegreeZero_orderSystem hF) h
end Divisor
theorem riemannRochSpace_eq_bot_of_degree_neg (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : Divisor.degree D < 0) : riemannRochSpace D = ⊥ := by
  apply not_ne_iff.mp
  rw [riemannRochSpace_ne_bot_iff hF]
  rintro ⟨D', hD', hlin⟩
  have hmem : D' ∈ (Place.orderSystem hF).completeLinearSystem D :=
    (Place.orderSystem hF).mem_completeLinearSystem.mpr
      ⟨WeilDivisor.isEffective_iff_zero_le.mpr hD', hlin⟩
  have hempty := (Place.orderSystem hF).completeLinearSystem_eq_empty_of_weightedDegree_neg
    (fun P ↦ by positivity) (Place.isWeightedDegreeZero_orderSystem hF)
    (by simpa only [Divisor.weightedDegree_placeDegree_eq_degree] using hD)
  rw [hempty] at hmem
  exact hmem
theorem Divisor.dim_eq_zero_of_degree_neg (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : Divisor.degree D < 0) : Divisor.dim D = 0 := by
  exact (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF D).mpr
    (riemannRochSpace_eq_bot_of_degree_neg hF hD)
theorem Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : riemannRochSpace D ≠ ⊥) :
    (Divisor.dim D : ℤ) ≤ Divisor.degree D + Module.finrank k (algebraicClosure k F) := by
  obtain ⟨D', hD', hlin⟩ := (riemannRochSpace_ne_bot_iff hF).mp hD
  rw [Divisor.dim_eq_of_linearlyEquivalent hF hlin,
    Divisor.degree_eq_of_linearlyEquivalent hF hlin]
  simpa only [posPart_eq_self.mpr hD'] using Divisor.dim_le_degree_posPart_add_finrank hF D'
theorem Divisor.exists_mem_dim_sub_ofPoint_lt (hF : IsFunctionField k F) {D : Divisor k F}
    {T : Finset (Place k F)} (hD : 0 < Divisor.dim D)
    (hdeg : Divisor.degree D + Module.finrank k (algebraicClosure k F) <
      Divisor.dim D + ∑ P ∈ T, (P.degree : ℤ)) :
    ∃ P ∈ T, Divisor.dim (D - WeilDivisor.ofPoint P) < Divisor.dim D := by
  by_contra! h
  have := finiteDimensional_riemannRochSpace hF D
  have heq : riemannRochSpace (D - WeilDivisor.ofFinset T) = riemannRochSpace D :=
    riemannRochSpace_sub_ofFinset_eq fun P hP ↦
      Submodule.eq_of_le_of_finrank_le
        (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.isEffective_iff_zero_le.mp
          (WeilDivisor.isEffective_ofPoint P))))
        (by rw [← Divisor.dim_def, ← Divisor.dim_def]; exact h P hP)
  have hne : riemannRochSpace (D - WeilDivisor.ofFinset T) ≠ ⊥ := by
    rw [heq, ← Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF]
    exact hD
  have hle := Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF hne
  rw [Divisor.dim_def, heq, ← Divisor.dim_def, Divisor.degree_sub,
    Divisor.degree_eq_weightedDegree (WeilDivisor.ofFinset T),
    WeilDivisor.weightedDegree_ofFinset] at hle
  omega
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
section
section
open scoped IntermediateField
namespace TauCeti
open AlgebraicGeometry
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
private theorem exists_growth_ladder (hF : IsFunctionField k F) :
    ∃ (B C : Divisor k F) (n : ℕ), 0 < n ∧ Divisor.degree B = n ∧ 0 ≤ C ∧
      ∀ l : ℕ, n * (l + 1) ≤ Divisor.dim (l • B + C) := by
  classical
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have hfin : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx isAlgebraic_zero
  obtain ⟨n, hnrank⟩ : ∃ n : ℕ, Module.finrank k⟮x⟯ F = n := ⟨_, rfl⟩
  have hn : 0 < n := hnrank ▸ Module.finrank_pos
  obtain ⟨u⟩ : Nonempty (Module.Basis (Fin n) k⟮x⟯ F) :=
    ⟨Module.finBasisOfFinrankEq k⟮x⟯ F hnrank⟩
  obtain ⟨c, hcval⟩ : ∃ w : Fin n → Fˣ, ∀ i, (w i : F) = u i :=
    ⟨fun i ↦ Units.mk0 (u i) (u.ne_zero i), fun _ ↦ rfl⟩
  refine ⟨Divisor.poles hF (Units.mk0 x hx0), ∑ i : Fin n, Divisor.poles hF (c i), n, hn,
    ?_, ?_, ?_⟩
  · have h := Divisor.degree_poles hF (Units.mk0 x hx0) hx
    rwa [Units.val_mk0, hnrank] at h
  · exact Finset.sum_nonneg fun i _ ↦
      WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF (c i))
  · intro l
    have hC : ∀ i, Divisor.poles hF (c i) ≤ ∑ j : Fin n, Divisor.poles hF (c j) :=
      fun i ↦ Finset.single_le_sum
        (f := fun j : Fin n ↦ Divisor.poles hF (c j))
        (fun j _ ↦ WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF (c j)))
        (Finset.mem_univ i)
    have hli : LinearIndependent k⟮x⟯ fun i ↦ (c i : F) := by
      have hfun : (fun i ↦ (c i : F)) = ⇑u := funext hcval
      rw [hfun]
      exact u.linearIndependent
    have hgrowth :=
      Divisor.card_mul_succ_le_dim_nsmul_poles_add hF (Units.mk0 x hx0) hx c hli hC l
    simpa using hgrowth
theorem Divisor.dim_sub_degree_le_of_riemannRochSpace_ne_bot (hF : IsFunctionField k F)
    {A E : Divisor k F} (h : riemannRochSpace (E - A) ≠ ⊥) :
    (Divisor.dim E : ℤ) - Divisor.degree E ≤ Divisor.dim A - Divisor.degree A := by
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp h
  have hzmem : (0 : Divisor k F) ≤ Divisor.principal hF (Units.mk0 z hz0) + (E - A) :=
    (mem_riemannRochSpace_units_iff hF (z := Units.mk0 z hz0)).mp hz
  have hAle : A - Divisor.principal hF (Units.mk0 z hz0) ≤ E := by
    refine sub_le_iff_le_add'.mpr (sub_nonneg.mp ?_)
    rw [add_sub_assoc]
    exact hzmem
  have hstep := Divisor.dim_le_dim_add_degree_sub hF hAle
  rw [Divisor.dim_sub_principal hF (Units.mk0 z hz0) A, Divisor.degree_sub,
    Divisor.degree_principal, sub_zero] at hstep
  linarith
theorem Divisor.bddAbove_range_degree_sub_dim (hF : IsFunctionField k F) :
    BddAbove (Set.range fun D : Divisor k F ↦ Divisor.degree D - (Divisor.dim D : ℤ)) := by
  obtain ⟨B, C, n, hn, hdegB, hC, hladder⟩ := exists_growth_ladder hF
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hdeg : ∀ l : ℕ, Divisor.degree (l • B) = (l : ℤ) * n := fun l ↦ by
    rw [map_nsmul, hdegB, nsmul_eq_mul]
  have hlow : ∀ l : ℕ, (n : ℤ) * (l + 1) - Divisor.degree C ≤ Divisor.dim (l • B) := by
    intro l
    have hmono := Divisor.dim_le_dim_add_degree_sub hF
      (le_add_of_nonneg_right hC : l • B ≤ l • B + C)
    have hgrow : ((n : ℤ) * (l + 1)) ≤ (Divisor.dim (l • B + C) : ℤ) := by
      exact_mod_cast hladder l
    rw [Divisor.degree_add, hdeg l] at hmono
    linarith
  refine ⟨Divisor.degree C - n, ?_⟩
  rintro _ ⟨A, rfl⟩
  obtain ⟨l, hlge⟩ : ∃ l : ℕ, Divisor.degree C + Divisor.degree A⁺ ≤ (l : ℤ) :=
    ⟨(Divisor.degree C + Divisor.degree A⁺).toNat, Int.self_le_toNat _⟩
  have hposA : (0 : Divisor k F) ≤ A⁺ :=
    WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_posPart A)
  have hdrop := Divisor.dim_le_dim_add_degree_sub hF (sub_le_self (l • B) hposA)
  rw [Divisor.degree_sub, hdeg l] at hdrop
  have hbig : (l : ℤ) + 1 ≤ (n : ℤ) * (l + 1) :=
    le_mul_of_one_le_left (by positivity) hn'
  have hpos : 1 ≤ Divisor.dim (l • B - A⁺) := by
    have h : (1 : ℤ) ≤ Divisor.dim (l • B - A⁺) := by linarith [hlow l]
    exact_mod_cast h
  have hne : riemannRochSpace (l • B - A) ≠ ⊥ :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp
      (hpos.trans (Divisor.dim_mono hF (sub_le_sub_left (le_posPart A) (l • B))))
  have hfinal := Divisor.dim_sub_degree_le_of_riemannRochSpace_ne_bot hF hne
  rw [hdeg l] at hfinal
  linarith [hlow l]
variable (k F) in
noncomputable def genus : ℕ :=
  sSup (Set.range fun D : Divisor k F ↦ (Divisor.degree D + 1 - Divisor.dim D).toNat)
theorem genus_def :
    genus k F =
      sSup (Set.range fun D : Divisor k F ↦ (Divisor.degree D + 1 - Divisor.dim D).toNat) := (rfl)
private theorem bddAbove_range_genusValue (hF : IsFunctionField k F) :
    BddAbove (Set.range fun D : Divisor k F ↦ (Divisor.degree D + 1 - Divisor.dim D).toNat) := by
  obtain ⟨γ, hγ⟩ := Divisor.bddAbove_range_degree_sub_dim hF
  refine ⟨(γ + 1).toNat, ?_⟩
  rintro _ ⟨D, rfl⟩
  have h : Divisor.degree D - (Divisor.dim D : ℤ) ≤ γ := hγ ⟨D, rfl⟩
  have hbound : (Divisor.degree D + 1 - (Divisor.dim D : ℤ)).toNat ≤ (γ + 1).toNat := by omega
  exact hbound
theorem genus_le {c : ℕ}
    (h : ∀ D : Divisor k F, Divisor.degree D + 1 - Divisor.dim D ≤ (c : ℤ)) :
    genus k F ≤ c := by
  rw [genus]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨D, rfl⟩
  exact Int.toNat_le.mpr (h D)
theorem Divisor.degree_add_one_sub_dim_le_genus (hF : IsFunctionField k F) (D : Divisor k F) :
    Divisor.degree D + 1 - Divisor.dim D ≤ (genus k F : ℤ) := by
  refine Int.self_le_toNat _ |>.trans ?_
  exact_mod_cast le_csSup (bddAbove_range_genusValue hF) (Set.mem_range_self D)
theorem Divisor.degree_add_one_sub_genus_le_dim (hF : IsFunctionField k F) (D : Divisor k F) :
    Divisor.degree D + 1 - (genus k F : ℤ) ≤ Divisor.dim D := by
  have h := Divisor.degree_add_one_sub_dim_le_genus hF D
  linarith
theorem exists_degree_add_one_sub_dim_eq_genus_of_pos (hF : IsFunctionField k F)
    (hg : 0 < genus k F) :
    ∃ D : Divisor k F, Divisor.degree D + 1 - Divisor.dim D = (genus k F : ℤ) := by
  obtain ⟨D, hD⟩ : genus k F ∈ Set.range fun D : Divisor k F ↦
      (Divisor.degree D + 1 - Divisor.dim D).toNat :=
    Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_genusValue hF)
  have hD' : (Divisor.degree D + 1 - (Divisor.dim D : ℤ)).toNat = genus k F := hD
  exact ⟨D, by omega⟩
theorem exists_degree_add_one_sub_dim_eq_genus (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ D : Divisor k F, Divisor.degree D + 1 - Divisor.dim D = (genus k F : ℤ) := by
  rcases Nat.eq_zero_or_pos (genus k F) with hg | hg
  · refine ⟨0, ?_⟩
    rw [Divisor.degree_zero, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex, hg]
    norm_num
  · exact exists_degree_add_one_sub_dim_eq_genus_of_pos hF hg
theorem exists_forall_dim_eq_degree_add_one_sub_genus (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ c : ℤ, ∀ D : Divisor k F, c ≤ Divisor.degree D →
      (Divisor.dim D : ℤ) = Divisor.degree D + 1 - genus k F := by
  obtain ⟨A, hA⟩ := exists_degree_add_one_sub_dim_eq_genus hF hex
  refine ⟨Divisor.degree A + genus k F, fun D hD ↦ ?_⟩
  have hgap : (1 : ℤ) ≤ Divisor.dim (D - A) := by
    have := Divisor.degree_add_one_sub_genus_le_dim hF (D - A)
    rw [Divisor.degree_sub] at this
    linarith
  have hne : riemannRochSpace (D - A) ≠ ⊥ :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp (by exact_mod_cast hgap)
  have hstep := Divisor.dim_sub_degree_le_of_riemannRochSpace_ne_bot hF hne
  have hupper := Divisor.degree_add_one_sub_dim_le_genus hF D
  linarith
theorem Place.exists_ord_neg_and_forall_ne_ord_nonneg (hF : IsFunctionField k F)
    (P : Place k F) : ∃ z : F, P.ord z < 0 ∧ ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord z := by
  set D : ℕ → Divisor k F := fun n ↦ Finsupp.single P (n : ℤ) with hD
  have hself : ∀ n : ℕ, (D n).coeff P = (n : ℤ) := fun _ ↦ Finsupp.single_eq_same
  have hother : ∀ (n : ℕ) (Q : Place k F), Q ≠ P → (D n).coeff Q = 0 :=
    fun _ _ hQ ↦ Finsupp.single_eq_of_ne hQ
  have hstep : ∃ m : ℕ, riemannRochSpace (D m) ≠ riemannRochSpace (D (m + 1)) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ n : ℕ, riemannRochSpace (D n) = riemannRochSpace (D 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih => rw [← hcon m, ih]
    set n : ℕ := Divisor.dim (D 0) + genus k F with hn
    have hdim : Divisor.dim (D n) = Divisor.dim (D 0) := by
      rw [Divisor.dim_def, Divisor.dim_def, hall n]
    have hR := Divisor.degree_add_one_sub_genus_le_dim hF (D n)
    have hPdeg : (1 : ℤ) ≤ P.degree := by
      exact_mod_cast P.one_le_degree_of_isFunctionField hF
    have hmul : (n : ℤ) ≤ n * P.degree :=
      le_mul_of_one_le_right (Int.natCast_nonneg n) hPdeg
    have hncast : (n : ℤ) = Divisor.dim (D 0) + genus k F := by rw [hn]; push_cast; ring
    rw [hdim, hD, Divisor.degree_single] at hR
    linarith
  obtain ⟨m, hm⟩ := hstep
  have hle : riemannRochSpace (D m) ≤ riemannRochSpace (D (m + 1)) :=
    riemannRochSpace_mono (WeilDivisor.le_iff.mpr fun Q ↦ by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [hself, hself]
        exact_mod_cast Nat.le_succ m
      · rw [hother _ _ hQ, hother _ _ hQ])
  obtain ⟨z, hz1, hz2⟩ : ∃ z ∈ riemannRochSpace (D (m + 1)), z ∉ riemannRochSpace (D m) := by
    by_contra h
    push Not at h
    exact hm (le_antisymm hle h)
  have hz0 : z ≠ 0 := fun h ↦ hz2 (h ▸ Submodule.zero_mem _)
  have hQ : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord z := fun Q hQP ↦ by
    have h := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz1 Q
    rwa [hother _ _ hQP, neg_zero] at h
  refine ⟨z, ?_, hQ⟩
  rw [mem_riemannRochSpace_iff_neg_le_ord hz0] at hz2
  push Not at hz2
  obtain ⟨Q, hQlt⟩ := hz2
  rcases eq_or_ne Q P with rfl | hne
  · rw [hself] at hQlt
    have : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    omega
  · rw [hother _ _ hne, neg_zero] at hQlt
    exact absurd (hQ Q hne) (by omega)
noncomputable def Divisor.indexOfSpecialty (D : Divisor k F) : ℤ :=
  Divisor.dim D - Divisor.degree D - 1 + genus k F
theorem Divisor.indexOfSpecialty_def (D : Divisor k F) :
    Divisor.indexOfSpecialty D = Divisor.dim D - Divisor.degree D - 1 + genus k F := (rfl)
@[simp]
theorem Divisor.indexOfSpecialty_sub_principal (hF : IsFunctionField k F) (z : Fˣ)
    (D : Divisor k F) :
    Divisor.indexOfSpecialty (D - Divisor.principal hF z) = Divisor.indexOfSpecialty D := by
  rw [Divisor.indexOfSpecialty_def, Divisor.indexOfSpecialty_def,
    Divisor.dim_sub_principal, Divisor.degree_sub, Divisor.degree_principal, sub_zero]
theorem Divisor.indexOfSpecialty_nonneg (hF : IsFunctionField k F) (D : Divisor k F) :
    0 ≤ Divisor.indexOfSpecialty D := by
  have := Divisor.degree_add_one_sub_genus_le_dim hF D
  rw [Divisor.indexOfSpecialty_def]
  omega
theorem exists_forall_indexOfSpecialty_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ c : ℤ, ∀ D : Divisor k F, c ≤ Divisor.degree D → Divisor.indexOfSpecialty D = 0 := by
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  refine ⟨c, fun D hD ↦ ?_⟩
  have := hc D hD
  rw [Divisor.indexOfSpecialty_def]
  omega
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
section
section
namespace TauCeti
open AlgebraicGeometry
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
def holomorphyRing (S : Set (Place k F)) : Subalgebra k F :=
  { carrier := {z : F | ∀ P ∈ S, z ∈ P.integers}, add_mem' ha hb P hP := add_mem (ha P hP) (hb P hP)
    mul_mem' ha hb P hP := mul_mem (ha P hP) (hb P hP)
    one_mem' _ _ := one_mem _
    zero_mem' _ _ := zero_mem _
    algebraMap_mem' c P _ := P.algebraMap_mem_integers c
  }
@[simp]
theorem mem_holomorphyRing_iff {S : Set (Place k F)} {z : F} :
    z ∈ holomorphyRing S ↔ ∀ P ∈ S, z ∈ P.integers :=
  (Iff.rfl)
theorem mem_holomorphyRing_iff_forall_ord_nonneg {S : Set (Place k F)} {z : F} :
    z ∈ holomorphyRing S ↔ ∀ P ∈ S, 0 ≤ P.ord z :=
  forall₂_congr fun P _ ↦ P.mem_integers_iff_ord_nonneg
theorem coe_holomorphyRing_subset_integers {S : Set (Place k F)} {P : Place k F} (hP : P ∈ S) :
    (holomorphyRing S : Set F) ⊆ P.integers :=
  fun _ hz ↦ hz P hP
theorem holomorphyRing_antitone :
    Antitone (holomorphyRing : Set (Place k F) → Subalgebra k F) :=
  fun _ _ hST _ hz P hP ↦ hz P (hST hP)
@[simp]
theorem holomorphyRing_empty : holomorphyRing (∅ : Set (Place k F)) = ⊤ := by
  ext z
  simp
@[simp]
theorem holomorphyRing_univ (hF : IsFunctionField k F) :
    holomorphyRing (Set.univ : Set (Place k F)) = (algebraicClosure k F).toSubalgebra := by
  ext z
  rw [mem_holomorphyRing_iff, IntermediateField.mem_toSubalgebra,
    Place.mem_algebraicClosure_iff_forall_mem_integers hF]
  simp
instance isIntegrallyClosedIn_holomorphyRing (S : Set (Place k F)) :
    IsIntegrallyClosedIn ↥(holomorphyRing S) F :=
  Subring.isIntegrallyClosedIn_iff.mpr fun {_} hz P hP ↦
    P.mem_integers_of_isIntegral (fun r ↦ r.2 P hP) hz
theorem exists_ne_zero_mem_holomorphyRing_and_mul_mem (hF : IsFunctionField k F)
    {S : Set (Place k F)} {Q : Place k F} (hQ : Q ∉ S) (z : F) :
    ∃ y : F, y ≠ 0 ∧ y ∈ holomorphyRing S ∧ y * z ∈ holomorphyRing S := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩
  set A : Divisor k F := Divisor.poles hF (Units.mk0 z hz) with hA
  have hAcoeff : ∀ P : Place k F, A.coeff P = -P.ord z ⊔ 0 := fun P ↦ by
    rw [hA, Divisor.coeff_poles, Units.val_mk0]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Divisor.degree A + genus k F ≤ (n : ℤ) :=
    ⟨(Divisor.degree A + genus k F).toNat, Int.self_le_toNat _⟩
  set D : Divisor k F := Finsupp.single Q (n : ℤ) - A with hD
  have hQdeg : (1 : ℤ) ≤ Q.degree := by
    exact_mod_cast Q.one_le_degree_of_isFunctionField hF
  have hsingle : ∀ P : Place k F, P ≠ Q →
      WeilDivisor.coeff (Finsupp.single Q (n : ℤ) : Divisor k F) P = 0 :=
    fun _ hPQ ↦ Finsupp.single_eq_of_ne hPQ
  have hDcoeff : ∀ P : Place k F, P ≠ Q → D.coeff P = -A.coeff P := fun P hPQ ↦ by
    rw [hD, WeilDivisor.coeff_sub, hsingle P hPQ, zero_sub]
  have hdim : 1 ≤ Divisor.dim D := by
    have hR := Divisor.degree_add_one_sub_genus_le_dim hF D
    rw [hD, Divisor.degree_sub, Divisor.degree_single] at hR
    have hmul : (n : ℤ) ≤ n * Q.degree :=
      le_mul_of_one_le_right (Int.natCast_nonneg n) hQdeg
    have h1 : (1 : ℤ) ≤ (Divisor.dim D : ℤ) := by linarith
    exact_mod_cast h1
  obtain ⟨y, hyD, hy0⟩ := Submodule.ne_bot_iff _ |>.1
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp hdim)
  have hyord : ∀ P : Place k F, P ∈ S → A.coeff P ≤ P.ord y := fun P hP ↦ by
    have hPQ : P ≠ Q := fun hPQ ↦ hQ (hPQ ▸ hP)
    have h := (mem_riemannRochSpace_iff_neg_le_ord hy0).mp hyD P
    rwa [hDcoeff P hPQ, neg_neg] at h
  refine ⟨y, hy0, mem_holomorphyRing_iff_forall_ord_nonneg.mpr fun P hP ↦ ?_,
    mem_holomorphyRing_iff_forall_ord_nonneg.mpr fun P hP ↦ ?_⟩
  · have h1 := hyord P hP
    have h2 := hAcoeff P
    omega
  · rw [P.ord_mul hy0 hz]
    have h1 := hyord P hP
    have h2 := hAcoeff P
    omega
theorem isFractionRing_holomorphyRing (hF : IsFunctionField k F) {S : Set (Place k F)}
    (hS : Sᶜ.Nonempty) : IsFractionRing ↥(holomorphyRing S) F where
  map_units y :=
    (Units.mk0 (y : F) fun h ↦ nonZeroDivisors.ne_zero y.2 (Subtype.ext h)).isUnit
  surj z := by
    obtain ⟨Q, hQ⟩ := hS
    obtain ⟨y, hy0, hyS, hyzS⟩ := exists_ne_zero_mem_holomorphyRing_and_mul_mem hF hQ z
    refine ⟨⟨⟨y * z, hyzS⟩, ⟨⟨y, hyS⟩, mem_nonZeroDivisors_of_ne_zero fun h ↦ hy0 ?_⟩⟩, ?_⟩
    · exact congrArg Subtype.val h
    · exact mul_comm z y
  exists_of_eq h := ⟨1, by simpa using Subtype.ext h⟩
theorem isFractionRing_holomorphyRing_setOf_mem (hF : IsFunctionField k F) {x : F}
    (hx : Transcendental k x) :
    IsFractionRing ↥(holomorphyRing {P : Place k F | x ∈ P.integers}) F := by
  obtain ⟨P, hP⟩ := Place.exists_ord_neg hF hx
  exact isFractionRing_holomorphyRing hF
    ⟨P, fun h ↦ (P.mem_integers_iff_ord_nonneg.mp h).not_gt hP⟩
theorem exists_pow_mul_mem_holomorphyRing (hF : IsFunctionField k F) {S : Set (Place k F)}
    {x : F} (hx : x ∈ holomorphyRing S) {z : F}
    (hz : ∀ P ∈ S, x⁻¹ ∈ P.integers → z ∈ P.integers) :
    ∃ n : ℕ, x ^ n * z ∈ holomorphyRing S := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simpa using fun P hP ↦ hz P hP (by simp)⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨0, by simp⟩
  classical
  have hT : {P : Place k F | P.ord z < 0}.Finite := Place.finite_setOf_ord_neg hF z
  set n : ℕ := hT.toFinset.sup fun P ↦ (-P.ord z).toNat
  refine ⟨n, mem_holomorphyRing_iff_forall_ord_nonneg.mpr fun P hP ↦ ?_⟩
  have hxP : 0 ≤ P.ord x := mem_holomorphyRing_iff_forall_ord_nonneg.mp hx P hP
  rw [P.ord_mul (pow_ne_zero n hx0) hz0, P.ord_pow]
  rcases le_or_gt 0 (P.ord z) with hzP | hzP
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg n) hxP) hzP
  have hxpos : 0 < P.ord x := by
    by_contra h
    have hxinv : x⁻¹ ∈ P.integers := by
      rw [P.mem_integers_iff_ord_nonneg, P.ord_inv]
      omega
    have := P.mem_integers_iff_ord_nonneg.mp (hz P hP hxinv)
    omega
  have hle : (-P.ord z).toNat ≤ n :=
    Finset.le_sup (f := fun P : Place k F ↦ (-P.ord z).toNat) (hT.mem_toFinset.mpr hzP)
  have h1 : ((-P.ord z).toNat : ℤ) = -P.ord z := Int.toNat_of_nonneg (by omega)
  have h3 : (n : ℤ) ≤ n * P.ord x := le_mul_of_one_le_right (Nat.cast_nonneg n) hxpos
  linarith
theorem holomorphyRing_setOf_subset_integers (hF : IsFunctionField k F) (R : Subalgebra k F)
    [IsIntegrallyClosedIn ↥R F] :
    holomorphyRing {P : Place k F | (R : Set F) ⊆ P.integers} = R := by
  refine le_antisymm (fun z hz ↦ ?_) fun z hz P hP ↦ hP hz
  by_contra hzR
  have : IsIntegrallyClosedIn ↥R.toSubring F := inferInstanceAs (IsIntegrallyClosedIn ↥R F)
  obtain ⟨V, hRV, hzV⟩ :=
    Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := R.toSubring) hzR
  have hk : ∀ c : k, algebraMap k F c ∈ V := fun c ↦ hRV (R.algebraMap_mem c)
  have hV : V ≠ ⊤ := fun h ↦ hzV (h ▸ ValuationSubring.mem_top _)
  have hmem : (R : Set F) ⊆ (Place.ofValuationSubring hF hk hV).integers := by
    rw [Place.integers_ofValuationSubring]
    exact fun x hx ↦ hRV hx
  exact hzV (Place.integers_ofValuationSubring hF hk hV ▸ hz _ hmem)
theorem restrictScalars_integralClosure_eq_holomorphyRing (hF : IsFunctionField k F)
    (R : Subalgebra k F) :
    (integralClosure R F).restrictScalars k =
      holomorphyRing {P : Place k F | (R : Set F) ⊆ P.integers} := by
  have : IsIntegrallyClosedIn ↥((integralClosure R F).restrictScalars k) F :=
    inferInstanceAs (IsIntegrallyClosedIn ↥(integralClosure R F) F)
  rw [← holomorphyRing_setOf_subset_integers hF ((integralClosure R F).restrictScalars k)]
  congr 1
  ext P
  refine ⟨fun h z hz ↦ h ((integralClosure R F).algebraMap_mem ⟨z, hz⟩), fun h z hz ↦ ?_⟩
  exact P.mem_integers_of_isIntegral (fun r ↦ h r.2) hz
@[simp]
theorem coe_holomorphyRing_subset_integers_iff (hF : IsFunctionField k F)
    {S : Set (Place k F)} {P : Place k F} :
    (holomorphyRing S : Set F) ⊆ P.integers ↔ P ∈ S := by
  refine ⟨fun h ↦ by_contra fun hP ↦ ?_, coe_holomorphyRing_subset_integers⟩
  obtain ⟨z, hz1, hz2⟩ := Place.exists_ord_neg_and_forall_ne_ord_nonneg hF P
  have hzS : z ∈ holomorphyRing S :=
    mem_holomorphyRing_iff_forall_ord_nonneg.mpr fun Q hQ ↦ hz2 Q fun h ↦ hP (h ▸ hQ)
  have hzP := h hzS
  rw [SetLike.mem_coe, P.mem_integers_iff_ord_nonneg] at hzP
  omega
theorem exists_setOf_mem_integers_eq_compl (hF : IsFunctionField k F) {T : Set (Place k F)}
    (hT : T.Finite) : ∃ x : F, {P : Place k F | x ∈ P.integers} = Tᶜ := by
  choose z hzneg hzpos using fun Q : Place k F ↦ Q.exists_ord_neg_and_forall_ne_ord_nonneg hF
  refine ⟨∑ Q ∈ hT.toFinset, z Q, Set.ext fun P ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
  by_cases hP : P ∈ T
  ·
    have hz0 : z P ≠ 0 := fun h ↦ by simpa [h] using hzneg P
    rw [P.mem_integers_iff_ord_nonneg,
      P.ord_sum_eq_of_forall_lt (hT.mem_toFinset.mpr hP) hz0
        fun Q _ hQP ↦ (hzneg P).trans_le (hzpos Q P (Ne.symm hQP))]
    simpa [hP] using hzneg P
  · refine iff_of_true (sum_mem fun Q hQ ↦ ?_) hP
    exact P.mem_integers_iff_ord_nonneg.mpr
      (hzpos Q P fun h ↦ hP (h ▸ hT.mem_toFinset.mp hQ))
section Principal
variable {S : Set (Place k F)}
theorem ord_nonneg_of_mem_holomorphyRing {P : Place k F} (hP : P ∈ S)
    (z : ↥(holomorphyRing S)) : 0 ≤ P.ord (z : F) :=
  mem_holomorphyRing_iff_forall_ord_nonneg.mp z.2 P hP
theorem dvd_holomorphyRing_iff_forall_ord_le {t z : ↥(holomorphyRing S)} (ht : (t : F) ≠ 0)
    (hz : (z : F) ≠ 0) : t ∣ z ↔ ∀ P ∈ S, P.ord (t : F) ≤ P.ord (z : F) := by
  constructor
  · rintro ⟨w, rfl⟩ P hP
    have hw : (w : F) ≠ 0 := fun h ↦ hz (by rw [Subalgebra.coe_mul, h, mul_zero])
    rw [Subalgebra.coe_mul, P.ord_mul ht hw]
    have := ord_nonneg_of_mem_holomorphyRing hP w
    omega
  · intro h
    have hmem : (z : F) / (t : F) ∈ holomorphyRing S :=
      mem_holomorphyRing_iff_forall_ord_nonneg.mpr fun P hP ↦ by
        rw [P.ord_div hz ht]
        have := h P hP
        omega
    exact ⟨⟨_, hmem⟩, Subtype.ext (by rw [Subalgebra.coe_mul]; field_simp)⟩
private theorem exists_mem_ideal_ord_le {P : Place k F} (hP : P ∈ S)
    {I : Ideal ↥(holomorphyRing S)}
    (hI : I ≠ ⊥) : ∃ z ∈ I, (z : F) ≠ 0 ∧
      ∀ w ∈ I, (w : F) ≠ 0 → P.ord (z : F) ≤ P.ord (w : F) := by
  obtain ⟨z₀, hz₀I, hz₀⟩ := Submodule.ne_bot_iff I |>.mp hI
  have hz₀F : (z₀ : F) ≠ 0 := fun h ↦ hz₀ (Subtype.ext h)
  have hne : {m : ℕ | ∃ z ∈ I, (z : F) ≠ 0 ∧ P.ord (z : F) = m}.Nonempty :=
    ⟨_, z₀, hz₀I, hz₀F, (Int.toNat_of_nonneg (ord_nonneg_of_mem_holomorphyRing hP z₀)).symm⟩
  obtain ⟨z, hzI, hz, hzord⟩ := Nat.sInf_mem hne
  refine ⟨z, hzI, hz, fun w hwI hw ↦ ?_⟩
  have hw' : (P.ord (w : F)).toNat ∈ {m : ℕ | ∃ z ∈ I, (z : F) ≠ 0 ∧ P.ord (z : F) = m} :=
    ⟨w, hwI, hw, (Int.toNat_of_nonneg (ord_nonneg_of_mem_holomorphyRing hP w)).symm⟩
  have hle := Nat.sInf_le hw'
  have := ord_nonneg_of_mem_holomorphyRing hP w
  omega
private theorem exists_mem_ideal_forall_ord_le (hS : S.Finite) {I : Ideal ↥(holomorphyRing S)}
    (hI : I ≠ ⊥) : ∃ t ∈ I, (t : F) ≠ 0 ∧
      ∀ P ∈ S, ∀ z ∈ I, (z : F) ≠ 0 → P.ord (t : F) ≤ P.ord (z : F) := by
  classical
  obtain ⟨z₀, hz₀I, hz₀⟩ := Submodule.ne_bot_iff I |>.mp hI
  have hz₀F : (z₀ : F) ≠ 0 := fun h ↦ hz₀ (Subtype.ext h)
  have key : ∀ P : Place k F, ∃ z : ↥(holomorphyRing S), z ∈ I ∧ (z : F) ≠ 0 ∧
      (P ∈ S → ∀ w ∈ I, (w : F) ≠ 0 → P.ord (z : F) ≤ P.ord (w : F)) := by
    intro P
    by_cases hP : P ∈ S
    · obtain ⟨z, hzI, hz, hzmin⟩ := exists_mem_ideal_ord_le hP hI
      exact ⟨z, hzI, hz, fun _ ↦ hzmin⟩
    · exact ⟨z₀, hz₀I, hz₀F, fun h ↦ absurd h hP⟩
  choose z hzI hz hzmin using key
  rcases hS.toFinset.eq_empty_or_nonempty with hempty | ⟨Q₀, hQ₀⟩
  · exact ⟨z₀, hz₀I, hz₀F, fun P hP ↦
      absurd (hS.mem_toFinset.mpr hP) (by simp [hempty])⟩
  have hdamp : ∀ P : Place k F, ∃ u : F, u ≠ 0 ∧ P.ord u = 0 ∧
      ∀ Q ∈ hS.toFinset, Q ≠ P → Q.ord u = 1 := by
    intro P
    obtain ⟨u, hu0, hu⟩ := Place.exists_ne_zero_forall_mem_ord_eq (insert P hS.toFinset)
      fun Q ↦ if Q = P then 0 else 1
    refine ⟨u, hu0, by simpa using hu P (Finset.mem_insert_self _ _), fun Q hQ hQP ↦ ?_⟩
    simpa [hQP] using hu Q (Finset.mem_insert_of_mem hQ)
  choose u hu0 huP huQ using hdamp
  have huS : ∀ P : Place k F, u P ∈ holomorphyRing S := fun P ↦
    mem_holomorphyRing_iff_forall_ord_nonneg.mpr fun Q hQ ↦ by
      rcases eq_or_ne Q P with rfl | hQP
      · exact (huP Q).ge
      · rw [huQ P Q (hS.mem_toFinset.mpr hQ) hQP]
        norm_num
  have hf0 : ∀ P : Place k F, u P * (z P : F) ≠ 0 := fun P ↦ mul_ne_zero (hu0 P) (hz P)
  have hlt : ∀ Q ∈ hS.toFinset, ∀ P ∈ hS.toFinset, P ≠ Q →
      Q.ord (u Q * (z Q : F)) < Q.ord (u P * (z P : F)) := by
    intro Q hQ P _ hPQ
    rw [Q.ord_mul (hu0 Q) (hz Q), Q.ord_mul (hu0 P) (hz P), huP Q,
      huQ P Q hQ fun h ↦ hPQ h.symm]
    have := hzmin Q (hS.mem_toFinset.mp hQ) (z P) (hzI P) (hz P)
    omega
  have hord : ∀ Q ∈ hS.toFinset,
      Q.ord (∑ P ∈ hS.toFinset, u P * (z P : F)) = Q.ord (z Q : F) := by
    intro Q hQ
    rw [Q.ord_sum_eq_of_forall_lt (f := fun P ↦ u P * (z P : F)) hQ (hf0 Q) (hlt Q hQ),
      Q.ord_mul (hu0 Q) (hz Q), huP Q, zero_add]
  have hsum : ((∑ P ∈ hS.toFinset, (⟨u P, huS P⟩ * z P : ↥(holomorphyRing S)) : _) : F) =
      ∑ P ∈ hS.toFinset, u P * (z P : F) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun P _ ↦ Subalgebra.coe_mul _ _ _
  refine ⟨∑ P ∈ hS.toFinset, ⟨u P, huS P⟩ * z P, Ideal.sum_mem _ fun P _ ↦
    Ideal.mul_mem_left _ _ (hzI P), ?_, ?_⟩
  · rw [hsum]
    exact Q₀.sum_ne_zero_of_forall_ord_lt (f := fun P ↦ u P * (z P : F)) hQ₀
      (hf0 Q₀) (hlt Q₀ hQ₀)
  · intro P hP w hwI hw
    rw [hsum, hord P (hS.mem_toFinset.mpr hP)]
    exact hzmin P hP w hwI hw
theorem isPrincipalIdealRing_holomorphyRing (hS : S.Finite) :
    IsPrincipalIdealRing ↥(holomorphyRing S) where
  principal I := by
    rcases eq_or_ne I ⊥ with rfl | hI
    · exact ⟨0, by simp⟩
    obtain ⟨t, htI, ht, hmin⟩ := exists_mem_ideal_forall_ord_le hS hI
    refine ⟨t, le_antisymm (fun w hw ↦ ?_) ?_⟩
    · rcases eq_or_ne (w : F) 0 with hw0 | hw0
      · have hw0' : w = 0 := Subtype.ext hw0
        rw [hw0']
        exact zero_mem _
      · exact Ideal.mem_span_singleton.mpr
          ((dvd_holomorphyRing_iff_forall_ord_le ht hw0).mpr fun P hP ↦ hmin P hP w hw hw0)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact htI
end Principal
section AffineModel
variable {S : Set (Place k F)}
theorem forall_algebraMap_mem_integers_holomorphyRing_iff (hF : IsFunctionField k F)
    {P : Place k F} :
    (∀ r : ↥(holomorphyRing S), algebraMap (↥(holomorphyRing S)) F r ∈ P.integers) ↔ P ∈ S := by
  refine ⟨fun h ↦ (coe_holomorphyRing_subset_integers_iff hF).mp fun z hz ↦ h ⟨z, hz⟩,
    fun h r ↦ ?_⟩
  exact coe_holomorphyRing_subset_integers h r.2
end AffineModel
end TauCeti
end
end
