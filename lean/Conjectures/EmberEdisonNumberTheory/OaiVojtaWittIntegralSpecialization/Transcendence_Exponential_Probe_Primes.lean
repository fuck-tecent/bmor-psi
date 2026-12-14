import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument

open Polynomial Filter
open Real (exp log)

section PolynomialValues

 
theorem values (F : ℤ[X]) (hm : F.Monic) (hd : 0 < F.natDegree) :
    ∃ (d k : ℕ) (m : ℕ → ℕ), 0 < d ∧ Function.Injective m ∧ ∀ n,
      0 < m n ∧ m n ≤ (n+k)^d ∧ (m n : ℤ) = F.eval ↑(n+k) := by
  let P := F.map (Int.castRingHom ℝ)
  have hl : P.leadingCoeff = 1 := hm.map _
  have hpd : 0 < P.natDegree := by unfold P; rwa [hm.natDegree_map]
  have hder : 0 < (derivative P).leadingCoeff := by
    rw [leadingCoeff_derivative, hl, one_mul]
    exact Nat.cast_pos.mpr hpd
  have hp : ∀ᶠ x in atTop, 0 < P.eval x :=
    P.isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos (hl.symm ▸ zero_lt_one) (pow_pos hx _))
  have hdp : ∀ᶠ x in atTop, 0 < (derivative P).eval x :=
    (derivative P).isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos hder (pow_pos hx _))
  let d := P.natDegree + 1
  have hdeg : P.degree < (X ^ d : ℝ[X]).degree := by
    rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  have hbound : ∀ᶠ x in atTop, P.eval x ≤ x^d := by
    have ht := div_tendsto_atTop_zero_of_degree_lt hdeg
    filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds zero_lt_one)] with x hx hu
    have h : P.eval x / x ^ d ≤ 1 := by simpa only [eval_pow, eval_X] using hu
    simpa only [one_mul] using (div_le_iff₀ (pow_pos hx d)).mp h
  obtain ⟨z,hz⟩ := eventually_atTop.mp (hp.and (hdp.and hbound))
  have hmono : StrictMonoOn (fun x => P.eval x) (Set.Ici z) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn ?_
    intro x hx
    rw [P.deriv]
    exact (hz x (interior_subset hx)).2.1
  obtain ⟨k,hk⟩ := exists_nat_gt z
  have hn (n : ℕ) : z ≤ ((n+k : ℕ) : ℝ) :=
    hk.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have ht (n : ℕ) :
      ((F.eval ↑(n+k : ℕ) : ℤ) : ℝ) = P.eval ↑(n+k : ℕ) :=
    (eval_natCast_map (Int.castRingHom ℝ) F _).symm
  let m n := (F.eval ↑(n+k : ℕ)).toNat
  have hme n : (m n : ℤ) = F.eval ↑(n+k : ℕ) :=
    Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ) |>.mp (by rw [ht]; exact (hz _ (hn n)).1.le))
  have hmP n : (m n : ℝ) = P.eval ↑(n+k : ℕ) := by rw [← ht, ← hme, Int.cast_natCast]
  refine ⟨d,k,m,Nat.succ_pos _,?_,?_⟩
  · intro i j e
    have h : ((i+k : ℕ) : ℝ) = ((j+k : ℕ) : ℝ) :=
      hmono.injOn (hn i) (hn j) (by rw [← hmP, ← hmP, e])
    exact Nat.add_right_cancel (Nat.cast_injective h)
  · intro n
    rw [← Nat.cast_pos (α := ℝ), ← Nat.cast_le (α := ℝ), hmP, Nat.cast_pow]
    exact ⟨(hz _ (hn n)).1, (hz _ (hn n)).2.2, hme n⟩

end PolynomialValues

section Support

open IntermediateField

variable (E : Type*) [Field E] [NumberField E]

theorem generator : ∃ x : E, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨y,hy⟩ := Field.exists_primitive_element ℚ E
  have hai : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨a,ha,hx⟩ := hai.exists_integral_multiple
  refine ⟨a • y, hx, top_unique ?_⟩
  rw [← hy, adjoin_simple_le_iff]
  let K := ℚ⟮a • y⟯
  have h := K.div_mem (mem_adjoin_simple_self _ _) (K.intCast_mem a)
  rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr ha)] at h
  exact h

 
theorem support :
    ∃ (F : ℤ[X]) (B : ℕ), F.Monic ∧ 0 < F.natDegree ∧
      ∀ (p : ℕ) [Fact p.Prime], B < p → ∀ t, (p : ℤ) ∣ F.eval t → Nonempty (E →+* ℚ_[p]) := by
  obtain ⟨x,hx,hE⟩ := generator E
  let F := minpoly ℤ x
  let G := derivative F
  have hd : 0 < F.natDegree := minpoly.natDegree_pos hx
  have hmap : minpoly ℚ x = F.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) (G.map (algebraMap ℤ ℚ)) := by
    rw [← derivative_map, ← hmap]
    exact Algebra.IsSeparable.isSeparable ℚ x
  have hnz : F.resultant G ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hcop
    have hi : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    rw [resultant_map_map, natDegree_map_eq_of_injective hi,
      natDegree_map_eq_of_injective hi, h, map_zero]
  refine ⟨F,(F.resultant G).natAbs, minpoly.monic hx, hd, ?_⟩
  intro p _ hp t ht
  have ht' : ¬ (p : ℤ) ∣ G.eval t := by
    obtain ⟨a,b,-,-,h⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (Or.inl hd.ne')
    intro hg
    have hh := congrArg (eval t) h
    rw [eval_add, eval_mul, eval_mul, eval_C] at hh
    have hr : (p : ℤ) ∣ F.resultant G := by
      rw [← hh]
      exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_left hg _)
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz)
      (Int.natAbs_dvd_natAbs.mpr hr))
  let u := algebraMap ℤ ℤ_[p] t
  have hh : ‖aeval u F‖ < ‖aeval u (derivative F)‖ ^ 2 := by
    have hu (H : ℤ[X]) : aeval u H = ↑(H.eval t) := eval₂_at_apply (algebraMap ℤ ℤ_[p]) t
    rw [hu, hu]
    exact ((PadicInt.norm_int_lt_one_iff_dvd _).mpr ht).trans_le (one_le_pow₀
      (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd _).mp ht')))
  obtain ⟨z,hz,-⟩ := hensels_lemma hh
  have hz' : aeval (algebraMap ℤ_[p] ℚ_[p] z) (minpoly ℚ x) = 0 := by
    rw [hmap, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero]
  let ψ : AdjoinRoot (minpoly ℚ x) →+* ℚ_[p] :=
    AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) _ hz'
  have hadj : Nonempty (ℚ⟮x⟯ →+* ℚ_[p]) :=
    ⟨ψ.comp (adjoinRootEquivAdjoin ℚ (Algebra.IsIntegral.isIntegral x)).symm.toRingEquiv.toRingHom⟩
  rw [hE] at hadj
  exact ⟨hadj.some.comp topEquiv.symm.toRingEquiv.toRingHom⟩

end Support

end OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument
