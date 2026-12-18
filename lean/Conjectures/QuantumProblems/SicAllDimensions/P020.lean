import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.ZetaValues
import Conjectures.QuantumProblems.SicAllDimensions.P003
import Conjectures.QuantumProblems.SicAllDimensions.P013
import Conjectures.QuantumProblems.SicAllDimensions.P019

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Set Filter
open scoped Topology
namespace SIC
lemma continuousOn_barnesDoubleGammaInvFactor (p : BarnesDoubleGammaIndex) :
    ContinuousOn (fun q : ℂ × ℂ => barnesDoubleGammaInvFactor q.1 1 q.2 p)
      {q | q.2 ∈ Complex.slitPlane} := by
  have ha : Continuous (fun q : ℂ × ℂ => barnesDoubleGammaLatticePoint 1 q.2 p) := by
    unfold barnesDoubleGammaLatticePoint
    fun_prop
  have hdiv := continuous_fst.continuousOn.div ha.continuousOn
    (fun q (hq : q ∈ {q : ℂ × ℂ | q.2 ∈ Complex.slitPlane}) =>
      barnesDoubleGammaLatticePoint_one_ne_zero q.2 hq p)
  simp_rw [barnesDoubleGammaInvFactor_eq_genusTwoFactor, barnesGenusTwoFactor]
  exact (continuousOn_const.add hdiv).mul
    ((hdiv.neg.add ((hdiv.pow 2).div_const 2)).cexp)
theorem hasProdLocallyUniformlyOn_barnesDoubleGammaInvFactor :
    HasProdLocallyUniformlyOn
      (fun p : BarnesDoubleGammaIndex => fun q : ℂ × ℂ =>
        barnesDoubleGammaInvFactor q.1 1 q.2 p)
      (fun q => ∏' p : BarnesDoubleGammaIndex, barnesDoubleGammaInvFactor q.1 1 q.2 p)
      {q | q.2 ∈ Complex.slitPlane} := by
  apply hasProdLocallyUniformlyOn_of_forall_compact
    (Complex.isOpen_slitPlane.preimage continuous_snd)
  intro K hK hKc
  obtain ⟨B, hB⟩ := hKc.bddAbove_image (continuous_fst.norm.continuousOn.mul
    (continuousOn_digammaRayConstant.comp continuous_snd.continuousOn hK))
  let C := max B 0
  have hbound (q : ℂ × ℂ) (hq : q ∈ K) : ‖q.1‖ * digammaRayConstant q.2 ≤ C :=
    (hB (mem_image_of_mem _ hq)).trans (le_max_left _ _)
  have hu : Summable (fun p : BarnesDoubleGammaIndex =>
      (2 * (1 + C) ^ 4 * Real.exp ((1 + C) ^ 2) * C ^ 3) *
        ‖(barnesDoubleGammaLatticePoint 1 I p)⁻¹‖ ^ 3) :=
    (summable_barnesDoubleGammaLatticePoint_inv_cube I (by simp)).mul_left _
  have hprod : HasProdUniformlyOn
      (fun p : BarnesDoubleGammaIndex => fun q : ℂ × ℂ =>
        1 + (barnesDoubleGammaInvFactor q.1 1 q.2 p - 1))
      (fun q => ∏' p : BarnesDoubleGammaIndex,
        (1 + (barnesDoubleGammaInvFactor q.1 1 q.2 p - 1))) K := by
    apply hu.hasProdUniformlyOn_one_add hKc
    · exact Filter.Eventually.of_forall fun p q hq =>
        norm_barnesDoubleGammaInvFactor_sub_one_le (hK hq) (hbound q hq) p
    · intro p
      exact ((continuousOn_barnesDoubleGammaInvFactor p).mono hK).sub continuousOn_const
  simpa only [← add_sub_assoc, add_sub_cancel_left] using hprod
lemma continuousOn_barnesDoubleGammaInvFactor_tprod :
    ContinuousOn (fun q : ℂ × ℂ =>
      ∏' p : BarnesDoubleGammaIndex, barnesDoubleGammaInvFactor q.1 1 q.2 p)
      {q | q.2 ∈ Complex.slitPlane} := by
  apply hasProdLocallyUniformlyOn_barnesDoubleGammaInvFactor.continuousOn
  exact Filter.Eventually.frequently (Filter.Eventually.of_forall fun s =>
    continuousOn_finsetProd s fun p _ => continuousOn_barnesDoubleGammaInvFactor p)
theorem continuousAt_barnesDoubleGammaInv {z tau : ℂ}
    (htau : tau ∈ Complex.slitPlane) :
    ContinuousAt (fun p : ℂ × ℂ => barnesDoubleGammaInv p.1 1 p.2) (z, tau) := by
  have h21 : ContinuousAt (fun w : ℂ => barnesGamma21 1 w) tau :=
    (differentiableAt_barnesGamma21_comp (differentiableAt_const 1) differentiableAt_id
      htau (by simpa using htau)).continuousAt
  have h22 : ContinuousAt (fun w : ℂ => barnesGamma22 1 w) tau :=
    (differentiableAt_barnesGamma22_comp (differentiableAt_const 1) differentiableAt_id
      Complex.one_mem_slitPlane (by simpa using htau)).continuousAt
  have h21p : ContinuousAt (fun p : ℂ × ℂ => barnesGamma21 1 p.2) (z, tau) :=
    ContinuousAt.comp (f := Prod.snd) (g := fun w => barnesGamma21 1 w) h21 continuousAt_snd
  have h22p : ContinuousAt (fun p : ℂ × ℂ => barnesGamma22 1 p.2) (z, tau) :=
    ContinuousAt.comp (f := Prod.snd) (g := fun w => barnesGamma22 1 w) h22 continuousAt_snd
  have hprod := continuousOn_barnesDoubleGammaInvFactor_tprod.continuousAt (x := (z, tau))
    ((Complex.isOpen_slitPlane.preimage continuous_snd).mem_nhds htau)
  unfold barnesDoubleGammaInv
  exact (continuousAt_fst.mul ((h22p.mul continuousAt_fst).add
    (((continuousAt_fst.pow 2).div_const 2).mul h21p)).cexp).mul hprod
end SIC
end
end

section
noncomputable section
open Complex Filter
open scoped Topology
namespace SIC
private lemma barnesGenusTwoFactor_prod (a z : ℂ) (N : ℕ)
    (ha : ∀ m ∈ Finset.range (N + 1), a + m ≠ 0) :
    (∏ m ∈ Finset.range (N + 1), barnesGenusTwoFactor (z / (a + m))) =
      ((∏ m ∈ Finset.range (N + 1), (a + z + m)) /
        ∏ m ∈ Finset.range (N + 1), (a + m)) *
      Complex.exp (-z * (∑ m ∈ Finset.range (N + 1), (a + m)⁻¹) +
        z ^ 2 / 2 * gammaSeqTrigamma a N) := by
  simp only [barnesGenusTwoFactor, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1
  · rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro m hm
    field_simp [ha m hm]
    ring
  · congr 1
    simp only [gammaSeqTrigamma, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    ring
private lemma barnesGenusTwoFactor_prod_mul_gammaSeq (a z : ℂ) (N : ℕ) (hN : N ≠ 0)
    (ha : ∀ m ∈ Finset.range (N + 1), a + m ≠ 0)
    (haz : ∀ m ∈ Finset.range (N + 1), a + z + m ≠ 0) :
    (∏ m ∈ Finset.range (N + 1), barnesGenusTwoFactor (z / (a + m))) *
        Complex.GammaSeq (a + z) N =
      Complex.GammaSeq a N * Complex.exp
        (z * gammaSeqLogDeriv a N + z ^ 2 / 2 * gammaSeqTrigamma a N) := by
  have hpa := Finset.prod_ne_zero_iff.mpr ha
  have hpaz := Finset.prod_ne_zero_iff.mpr haz
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [barnesGenusTwoFactor_prod a z N ha]
  simp only [Complex.GammaSeq, Complex.cpow_def_of_ne_zero hNC]
  field_simp [hpa, hpaz]
  rw [← Complex.exp_add]
  conv_rhs => rw [mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  unfold gammaSeqLogDeriv
  simp only [one_div]
  ring
lemma summable_norm_barnesGenusTwoFactor_row_sub_one (a z : ℂ) (ha : a ∈ Complex.slitPlane) :
    Summable (fun m : ℕ => ‖barnesGenusTwoFactor (z / (a + m)) - 1‖) := by
  let row : ℕ → BarnesDoubleGammaIndex := fun m => ⟨(m, 1), by simp⟩
  have hrow : Function.Injective row := by
    intro m n h
    exact congrArg (fun p : BarnesDoubleGammaIndex => p.1.1) h
  apply ((summable_norm_barnesDoubleGammaInvFactor_sub_one z a ha).comp_injective
    hrow).congr
  intro m
  rw [Function.comp_apply, barnesDoubleGammaInvFactor_eq_genusTwoFactor]
  simp only [barnesDoubleGammaLatticePoint, row, Nat.cast_one, mul_one, one_mul, add_comm a]
private lemma barnesGenusTwoFactor_hasProd_gamma_of_limits (a z : ℂ)
    (ha : ∀ m : ℕ, a + m ≠ 0)
    (hs : Summable (fun m : ℕ => ‖barnesGenusTwoFactor (z / (a + m)) - 1‖))
    (hlog : Tendsto (fun N => gammaSeqLogDeriv a (N + 1)) atTop
      (𝓝 (Complex.digamma a)))
    (htri : Tendsto (fun N => gammaSeqTrigamma a (N + 1)) atTop
      (𝓝 (deriv Complex.digamma a)))
    (haz : ∀ m : ℕ, a + z ≠ -(m : ℂ)) :
    HasProd (fun m : ℕ => barnesGenusTwoFactor (z / (a + m)))
      (Complex.Gamma a / Complex.Gamma (a + z) *
        Complex.exp (z * Complex.digamma a + z ^ 2 / 2 * deriv Complex.digamma a)) := by
  have hp : Multipliable (fun m : ℕ => barnesGenusTwoFactor (z / (a + m))) := by
    simpa using multipliable_one_add_of_summable hs
  have hleft := (hp.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 2)).mul
    ((Complex.GammaSeq_tendsto_Gamma (a + z)).comp (tendsto_add_atTop_nat 1))
  have hright := ((Complex.GammaSeq_tendsto_Gamma a).comp
    (tendsto_add_atTop_nat 1)).mul
      ((hlog.const_mul z).add (htri.const_mul (z ^ 2 / 2))).cexp
  have heq := tendsto_nhds_unique hleft (hright.congr' <|
    Filter.Eventually.of_forall fun N => by
      simpa only [Function.comp_apply, Nat.add_assoc] using
        (barnesGenusTwoFactor_prod_mul_gammaSeq a z (N + 1) (Nat.add_one_ne_zero N)
          (fun m _ => ha m)
          (fun m _ hm => haz m (eq_neg_of_add_eq_zero_left hm))).symm)
  have hvalue : (∏' m : ℕ, barnesGenusTwoFactor (z / (a + m))) =
      Complex.Gamma a / Complex.Gamma (a + z) *
        Complex.exp (z * Complex.digamma a + z ^ 2 / 2 * deriv Complex.digamma a) := by
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (Complex.Gamma_ne_zero haz)).mpr heq
  exact hvalue ▸ hp.hasProd
private lemma barnesGenusTwoFactor_hasProd_zero (a z : ℂ) (m : ℕ) (hm : a + z = -m)
    (ha : a + m ≠ 0) :
    HasProd (fun n : ℕ => barnesGenusTwoFactor (z / (a + n))) 0 := by
  apply hasProd_zero_of_exists_eq_zero
  refine ⟨m, ?_⟩
  have hz : z = -(a + m) := by linear_combination hm
  rw [barnesGenusTwoFactor, hz, neg_div, div_self ha]
  simp
theorem barnesGenusTwoFactor_hasProd_gamma (a z : ℂ) (ha : a ∈ Complex.slitPlane) :
    HasProd (fun m : ℕ => barnesGenusTwoFactor (z / (a + m)))
      (Complex.Gamma a / Complex.Gamma (a + z) *
        Complex.exp (z * Complex.digamma a + z ^ 2 / 2 * deriv Complex.digamma a)) := by
  by_cases haz : ∀ m : ℕ, a + z ≠ -(m : ℂ)
  · exact barnesGenusTwoFactor_hasProd_gamma_of_limits a z
      (fun m hm => by
        rcases ha with h | h
        · have := congrArg Complex.re hm
          simp at this
          linarith [Nat.cast_nonneg (α := ℝ) m]
        · exact h (by simpa using congrArg Complex.im hm))
      (summable_norm_barnesGenusTwoFactor_row_sub_one a z ha)
      (tendsto_gammaSeqLogDeriv_of_mem_slitPlane a ha)
      (tendsto_gammaSeqTrigamma_of_mem_slitPlane a ha) haz
  push Not at haz
  obtain ⟨m, hm⟩ := haz
  rw [hm, Complex.Gamma_neg_nat_eq_zero, div_zero, zero_mul]
  exact barnesGenusTwoFactor_hasProd_zero a z m hm
    fun h => by
      rcases ha with hr | hi
      · have := congrArg Complex.re h
        simp at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      · exact hi (by simpa using congrArg Complex.im h)
lemma hasSum_inv_one_add_natCast_sq :
    HasSum (fun m : ℕ => (1 + (m : ℂ))⁻¹ ^ 2) ((Real.pi : ℂ) ^ 2 / 6) := by
  have h := hasSum_zeta_two.map Complex.ofRealCLM Complex.ofRealCLM.continuous
  have hshift := (hasSum_nat_add_iff' 1).mpr h
  simpa [Function.comp_def, Complex.ofRealCLM_apply, Finset.sum_range_one,
    one_div, inv_pow, add_comm] using hshift
private lemma deriv_digamma_one : deriv Complex.digamma 1 = (Real.pi : ℂ) ^ 2 / 6 := by
  have hlim := hasSum_inv_one_add_natCast_sq.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  exact tendsto_nhds_unique (tendsto_gammaSeqTrigamma 1 (by simp))
    (by simpa [gammaSeqTrigamma, Nat.add_assoc, Function.comp_def] using hlim)
theorem barnesGenusTwoFactor_hasProd_axis (z : ℂ) :
    HasProd (fun m : ℕ => barnesGenusTwoFactor (z / (1 + m)))
      ((Complex.Gamma (1 + z))⁻¹ *
        Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z +
          (Real.pi : ℂ) ^ 2 * z ^ 2 / 12)) := by
  convert barnesGenusTwoFactor_hasProd_gamma 1 z Complex.one_mem_slitPlane using 1
  rw [Complex.Gamma_one, Complex.digamma_one, deriv_digamma_one, one_div]
  congr 2
  ring
end SIC
end
end

section
noncomputable section
open Complex Filter
open scoped Topology
namespace SIC
private def barnesDoubleGammaRowsEquiv : ℕ ⊕ (ℕ × ℕ) ≃ BarnesDoubleGammaIndex where
  toFun
    | .inl m => ⟨(m + 1, 0), by simp⟩
    | .inr p => ⟨(p.2, p.1 + 1), by simp⟩
  invFun p := if p.1.2 = 0 then Sum.inl (p.1.1 - 1)
    else Sum.inr (p.1.2 - 1, p.1.1)
  left_inv := by
    rintro (m | ⟨n, m⟩) <;> simp
  right_inv := by
    intro p
    dsimp only
    split_ifs with hn
    · apply Subtype.ext
      apply Prod.ext
      · have hm : p.1.1 ≠ 0 := fun hm => p.2 (Prod.ext hm hn)
        exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)
      · exact hn.symm
    · apply Subtype.ext
      change (p.1.1, p.1.2 - 1 + 1) = p.1
      exact Prod.ext rfl (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn))
private def barnesDoubleGammaPositiveRow (p : ℕ × ℕ) : BarnesDoubleGammaIndex :=
  barnesDoubleGammaRowsEquiv (Sum.inr p)
private lemma barnesDoubleGammaPositiveRow_injective :
    Function.Injective barnesDoubleGammaPositiveRow :=
  barnesDoubleGammaRowsEquiv.injective.comp Sum.inr_injective
private lemma barnesDoubleGammaInvFactor_positiveRow (z tau : ℂ) (p : ℕ × ℕ) :
    barnesDoubleGammaInvFactor z 1 tau (barnesDoubleGammaPositiveRow p) =
      barnesGenusTwoFactor (z / (((p.1 + 1 : ℕ) : ℂ) * tau + p.2)) := by
  rw [barnesDoubleGammaInvFactor_eq_genusTwoFactor]
  simp only [barnesDoubleGammaLatticePoint, barnesDoubleGammaPositiveRow,
    barnesDoubleGammaRowsEquiv, Equiv.coe_fn_mk, mul_one, add_comm (p.2 : ℂ)]
private lemma multipliable_barnesDoubleGammaPositiveRows (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    Multipliable (fun p : ℕ × ℕ =>
      barnesDoubleGammaInvFactor z 1 tau (barnesDoubleGammaPositiveRow p)) := by
  have hs :=
    (summable_norm_barnesDoubleGammaInvFactor_sub_one z tau htau).comp_injective
      barnesDoubleGammaPositiveRow_injective
  simpa using multipliable_one_add_of_summable hs
private lemma barnesDoubleGammaGammaRows_hasProd (z tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    HasProd (fun n : ℕ =>
      Complex.Gamma (((n + 1 : ℕ) : ℂ) * tau) /
          Complex.Gamma (((n + 1 : ℕ) : ℂ) * tau + z) *
        Complex.exp (z * Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) +
          z ^ 2 / 2 * deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau)))
      (∏' p : ℕ × ℕ, barnesDoubleGammaInvFactor z 1 tau (barnesDoubleGammaPositiveRow p)) := by
  apply (multipliable_barnesDoubleGammaPositiveRows z tau htau).hasProd.prod_fiberwise
  intro n
  simpa only [barnesDoubleGammaInvFactor_positiveRow] using
    barnesGenusTwoFactor_hasProd_gamma (((n + 1 : ℕ) : ℂ) * tau) z (by
      rcases htau with h | h
      · left
        simpa using mul_pos (show (0 : ℝ) < n + 1 by positivity) h
      · right
        simpa using mul_ne_zero (show (n : ℝ) + 1 ≠ 0 by positivity) h)
lemma barnesDoubleGammaInvFactor_tprod_eq_rows (z tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    (∏' p : BarnesDoubleGammaIndex, barnesDoubleGammaInvFactor z 1 tau p) =
      ((Complex.Gamma (1 + z))⁻¹ * Complex.exp
        (-(Real.eulerMascheroniConstant : ℂ) * z + (Real.pi : ℂ) ^ 2 * z ^ 2 / 12)) *
      ∏' n : ℕ,
        Complex.Gamma (((n + 1 : ℕ) : ℂ) * tau) /
            Complex.Gamma (((n + 1 : ℕ) : ℂ) * tau + z) *
          Complex.exp (z * Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) +
            z ^ 2 / 2 * deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau)) := by
  have hp := multipliable_barnesDoubleGammaPositiveRows z tau htau
  have hrows := barnesDoubleGammaGammaRows_hasProd z tau htau
  let f := fun p => barnesDoubleGammaInvFactor z 1 tau (barnesDoubleGammaRowsEquiv p)
  have haxis : HasProd (f ∘ Sum.inl) _ :=
    (barnesGenusTwoFactor_hasProd_axis z).congr_fun fun m => by
      dsimp only [f, Function.comp_apply]
      rw [barnesDoubleGammaInvFactor_eq_genusTwoFactor]
      simp only [barnesDoubleGammaLatticePoint, barnesDoubleGammaRowsEquiv, Equiv.coe_fn_mk,
        Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_one, zero_mul, add_zero, add_comm (m : ℂ)]
  have hprod : HasProd f _ := HasProd.sum (f := f) haxis hp.hasProd
  have hfull := (barnesDoubleGammaRowsEquiv.hasProd_iff
    (f := fun p => barnesDoubleGammaInvFactor z 1 tau p)).mp hprod
  exact hfull.tprod_eq.trans (congrArg (_ * ·) hrows.tprod_eq.symm)
def barnesDoubleGammaNormalizedRow (z tau : ℂ) (n : ℕ) : ℂ :=
  Complex.Gamma (((n + 1 : ℕ) : ℂ) * tau) /
      Complex.Gamma (((n + 1 : ℕ) : ℂ) * tau + z) *
    Complex.exp (z * Complex.log (((n + 1 : ℕ) : ℂ) * tau) +
      (z ^ 2 - z) / (2 * ((n + 1 : ℕ) : ℂ) * tau))
private def barnesDoubleGammaRowCorrection (z tau : ℂ) (n : ℕ) : ℂ :=
  z * (Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
      Complex.log (((n + 1 : ℕ) : ℂ) * tau) +
      1 / (2 * ((n + 1 : ℕ) : ℂ) * tau)) +
    z ^ 2 / 2 * (deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
      1 / (((n + 1 : ℕ) : ℂ) * tau))
private lemma summable_barnesDoubleGammaRowCorrection (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) : Summable (barnesDoubleGammaRowCorrection z tau) := by
  have hratio : tau / 1 ∈ Complex.slitPlane := by
    rw [div_one]
    exact htau
  have h22 := (summable_barnesGamma22Series 1 tau hratio).mul_left z
  have h21 := (summable_barnesGamma21Series 1 tau hratio).mul_left (z ^ 2 / 2)
  unfold barnesDoubleGammaRowCorrection
  simpa only [div_one] using h22.add h21
private lemma barnesDoubleGammaGammaRow_eq_normalized (z tau : ℂ) (n : ℕ) :
    Complex.Gamma (((n + 1 : ℕ) : ℂ) * tau) /
        Complex.Gamma (((n + 1 : ℕ) : ℂ) * tau + z) *
      Complex.exp (z * Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) +
        z ^ 2 / 2 * deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau)) =
      barnesDoubleGammaNormalizedRow z tau n *
        Complex.exp (barnesDoubleGammaRowCorrection z tau n) := by
  unfold barnesDoubleGammaNormalizedRow barnesDoubleGammaRowCorrection
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
private lemma barnesDoubleGammaNormalizedRow_hasProd (z tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    HasProd (barnesDoubleGammaNormalizedRow z tau)
      ((∏' n : ℕ,
        Complex.Gamma (((n + 1 : ℕ) : ℂ) * tau) /
            Complex.Gamma (((n + 1 : ℕ) : ℂ) * tau + z) *
          Complex.exp (z * Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) +
            z ^ 2 / 2 * deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau))) *
        Complex.exp (-(∑' n, barnesDoubleGammaRowCorrection z tau n))) := by
  have hraw := (barnesDoubleGammaGammaRows_hasProd z tau htau).multipliable.hasProd
  have hcor := (summable_barnesDoubleGammaRowCorrection z tau htau).hasSum.neg.cexp
  apply (hraw.mul hcor).congr_fun
  intro n
  rw [barnesDoubleGammaGammaRow_eq_normalized, mul_assoc]
  simp only [Function.comp_apply, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
lemma multipliable_barnesDoubleGammaNormalizedRow (z tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    Multipliable (barnesDoubleGammaNormalizedRow z tau) :=
  (barnesDoubleGammaNormalizedRow_hasProd z tau htau).multipliable
private lemma barnesDoubleGamma_normalization_cancellation (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    barnesGamma22 1 tau * z + z ^ 2 / 2 * barnesGamma21 1 tau -
        (Real.eulerMascheroniConstant : ℂ) * z + (Real.pi : ℂ) ^ 2 * z ^ 2 / 12 +
        ∑' n, barnesDoubleGammaRowCorrection z tau n =
      (z ^ 2 - z) * (Complex.log tau - (Real.eulerMascheroniConstant : ℂ)) / (2 * tau) +
        z * (Complex.log tau - (Real.log (2 * Real.pi) : ℂ)) / 2 := by
  have hratio : tau / 1 ∈ Complex.slitPlane := by
    rw [div_one]
    exact htau
  have h22 := summable_barnesGamma22Series 1 tau hratio
  have h21 := summable_barnesGamma21Series 1 tau hratio
  simp only [div_one] at h22 h21
  simp only [barnesDoubleGammaRowCorrection]
  rw [(h22.mul_left z).tsum_add (h21.mul_left (z ^ 2 / 2)), tsum_mul_left, tsum_mul_left]
  simp only [barnesGamma22, barnesGamma21, inv_one, Complex.log_one, mul_zero, zero_div, add_zero, div_one, one_pow, mul_one, one_mul]
  generalize (∑' n : ℕ, (Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
    Complex.log (((n + 1 : ℕ) : ℂ) * tau) + 1 / (2 * ((n + 1 : ℕ) : ℂ) * tau))) = A
  generalize (∑' n : ℕ, (deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
    1 / (((n + 1 : ℕ) : ℂ) * tau))) = B
  have htau0 : tau ≠ 0 := Complex.slitPlane_ne_zero htau
  field_simp [htau0]
  ring
theorem barnesDoubleGammaInv_eq_normalizedRow_tprod (z tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    barnesDoubleGammaInv z 1 tau = (Complex.Gamma z)⁻¹ *
      Complex.exp ((z ^ 2 - z) * (Complex.log tau - (Real.eulerMascheroniConstant : ℂ)) /
        (2 * tau) + z * (Complex.log tau - (Real.log (2 * Real.pi) : ℂ)) / 2) *
      ∏' n, barnesDoubleGammaNormalizedRow z tau n := by
  have hprod := (barnesDoubleGammaNormalizedRow_hasProd z tau htau).tprod_eq
  have hraw := congrArg (· * Complex.exp (∑' n, barnesDoubleGammaRowCorrection z tau n))
    hprod
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at hraw
  rw [barnesDoubleGammaInv, barnesDoubleGammaInvFactor_tprod_eq_rows z tau htau, ← hraw]
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z, add_comm z 1,
    ← barnesDoubleGamma_normalization_cancellation z tau htau]
  simp only [neg_mul, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
  ring
end SIC
end
end

section
noncomputable section
open Complex Filter
open scoped Topology
namespace SIC
private lemma barnesGamma_quadratic_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => (z / (1 + n)) ^ 2 / 2)
      ((Real.pi : ℂ) ^ 2 * z ^ 2 / 12) := by
  convert! hasSum_inv_one_add_natCast_sq.mul_left (z ^ 2 / 2) using 1
  · ext n
    ring
  · ring
lemma barnesGamma_hasProd_euler (z : ℂ) :
    HasProd (fun n : ℕ => (1 + z / (1 + n)) * Complex.exp (-z / (1 + n)))
      ((Complex.Gamma (1 + z))⁻¹ *
        Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z)) := by
  have hp := (barnesGenusTwoFactor_hasProd_axis z).mul
    (barnesGamma_quadratic_hasSum z).neg.cexp
  convert hp using 1
  · ext n
    simp only [Function.comp_apply, barnesGenusTwoFactor, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  · rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
private lemma barnesDoubleGammaRow_exponential_add_one (a z : ℂ) (ha : a ≠ 0) :
    Complex.exp ((z + 1) * Complex.log a + ((z + 1) ^ 2 - (z + 1)) / (2 * a)) *
        Complex.exp (-z / a) =
      a * Complex.exp (z * Complex.log a + (z ^ 2 - z) / (2 * a)) := by
  calc
    _ = Complex.exp (Complex.log a +
        (z * Complex.log a + (z ^ 2 - z) / (2 * a))) := by
      rw [← Complex.exp_add]
      congr 1
      field_simp
      ring
    _ = _ := by rw [Complex.exp_add, Complex.exp_log ha]
lemma barnesDoubleGammaNormalizedRow_add_one (z tau : ℂ) (n : ℕ)
    (htau : tau ≠ 0) :
    barnesDoubleGammaNormalizedRow (z + 1) tau n *
        ((1 + z / (((n + 1 : ℕ) : ℂ) * tau)) *
          Complex.exp (-z / (((n + 1 : ℕ) : ℂ) * tau))) =
      barnesDoubleGammaNormalizedRow z tau n := by
  let a : ℂ := ((n + 1 : ℕ) : ℂ) * tau
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast n.succ_ne_zero) htau
  have hrec := (Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a + z)).symm
  rw [show a + z + 1 = a + (z + 1) by ring] at hrec
  simp only [barnesDoubleGammaNormalizedRow, mul_assoc (2 : ℂ)]
  change Complex.Gamma a / Complex.Gamma (a + (z + 1)) *
      Complex.exp ((z + 1) * Complex.log a + ((z + 1) ^ 2 - (z + 1)) / (2 * a)) *
        ((1 + z / a) * Complex.exp (-z / a)) =
    Complex.Gamma a / Complex.Gamma (a + z) *
      Complex.exp (z * Complex.log a + (z ^ 2 - z) / (2 * a))
  rw [show (1 + z / a) = (a + z) / a by field_simp]
  simp only [div_eq_mul_inv]
  calc
    _ = Complex.Gamma a * ((a + z) * (Complex.Gamma (a + (z + 1)))⁻¹) * a⁻¹ *
        (Complex.exp ((z + 1) * Complex.log a + ((z + 1) ^ 2 - (z + 1)) / (2 * a)) *
          Complex.exp (-z / a)) := by simp only [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [hrec, barnesDoubleGammaRow_exponential_add_one a z ha]; field_simp
lemma barnesDoubleGammaNormalizedRow_tprod_add_one (z tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    (∏' n, barnesDoubleGammaNormalizedRow (z + 1) tau n) *
        ((Complex.Gamma (1 + z / tau))⁻¹ *
          Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * (z / tau))) =
      ∏' n, barnesDoubleGammaNormalizedRow z tau n := by
  have htau0 : tau ≠ 0 := Complex.slitPlane_ne_zero htau
  have hp := (multipliable_barnesDoubleGammaNormalizedRow (z + 1) tau htau).hasProd.mul
    (barnesGamma_hasProd_euler (z / tau))
  have hrow : (fun n : ℕ => barnesDoubleGammaNormalizedRow (z + 1) tau n *
      ((1 + z / tau / (1 + n)) * Complex.exp (-(z / tau) / (1 + n)))) =
        barnesDoubleGammaNormalizedRow z tau := by
    funext n
    simpa only [Nat.cast_add, Nat.cast_one, div_div, neg_div, mul_comm tau, add_comm (1 : ℂ)] using barnesDoubleGammaNormalizedRow_add_one z tau n htau0
  rw [hrow] at hp
  exact hp.tprod_eq.symm
private lemma barnesDoubleGamma_normalization_add_one (z tau : ℂ) (htau : tau ≠ 0) :
    Complex.exp (((z + 1) ^ 2 - (z + 1)) *
        (Complex.log tau - (Real.eulerMascheroniConstant : ℂ)) / (2 * tau) +
      (z + 1) * (Complex.log tau - (Real.log (2 * Real.pi) : ℂ)) / 2) =
    tau * Complex.exp ((z ^ 2 - z) *
        (Complex.log tau - (Real.eulerMascheroniConstant : ℂ)) / (2 * tau) +
      z * (Complex.log tau - (Real.log (2 * Real.pi) : ℂ)) / 2) *
      Complex.exp ((z / tau - 1 / 2) * Complex.log tau -
        (Real.log (2 * Real.pi) : ℂ) / 2) *
      Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * (z / tau)) := by
  conv_rhs => lhs; lhs; lhs; rw [← Complex.exp_log htau]
  simp only [← Complex.exp_add]
  congr 1
  field_simp
  ring
theorem barnesDoubleGammaInv_add_one_mul_inv_Gamma (z tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    barnesDoubleGammaInv (z + 1) 1 tau * (Complex.Gamma (z / tau))⁻¹ =
      Complex.exp ((z / tau - 1 / 2) * Complex.log tau -
        (Real.log (2 * Real.pi) : ℂ) / 2) * barnesDoubleGammaInv z 1 tau := by
  have htau0 : tau ≠ 0 := Complex.slitPlane_ne_zero htau
  have hrows := barnesDoubleGammaNormalizedRow_tprod_add_one z tau htau
  rw [barnesDoubleGammaInv_eq_normalizedRow_tprod (z + 1) tau htau,
    barnesDoubleGammaInv_eq_normalizedRow_tprod z tau htau,
    barnesDoubleGamma_normalization_add_one z tau htau0,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z / tau),
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z]
  rw [add_comm (z / tau) 1]
  calc
    _ = Complex.exp ((z / tau - 1 / 2) * Complex.log tau -
          (Real.log (2 * Real.pi) : ℂ) / 2) *
        (z * (Complex.Gamma (z + 1))⁻¹ *
          Complex.exp ((z ^ 2 - z) *
              (Complex.log tau - (Real.eulerMascheroniConstant : ℂ)) / (2 * tau) +
            z * (Complex.log tau - (Real.log (2 * Real.pi) : ℂ)) / 2)) *
        ((∏' n, barnesDoubleGammaNormalizedRow (z + 1) tau n) *
          ((Complex.Gamma (1 + z / tau))⁻¹ *
            Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * (z / tau)))) := by
      field_simp
    _ = _ := by rw [hrows]; ring
private lemma barnesDoubleGamma_inv_mem_slitPlane {tau : ℂ}
    (htau : tau ∈ Complex.slitPlane) : tau⁻¹ ∈ Complex.slitPlane := by
  have hnorm := Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero htau)
  rcases htau with h | h
  · left
    simpa [Complex.inv_re] using div_pos h hnorm
  · right
    simpa [Complex.inv_im] using div_ne_zero (neg_ne_zero.mpr h) hnorm.ne'
set_option maxHeartbeats 4000000 in
private lemma barnesDoubleGammaInv_swapped_rescale (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    barnesDoubleGammaInv z tau 1 = tau *
      Complex.exp ((z ^ 2 - (tau + 1) * z) / (2 * tau) * Complex.log tau) *
      barnesDoubleGammaInv (z / tau) 1 tau⁻¹ := by
  have htau0 := Complex.slitPlane_ne_zero htau
  rw [barnesDoubleGammaInv_rescale z tau 1 htau0 one_ne_zero]
  simp only [one_div, mul_one, inv_one, Complex.log_one,
    Complex.log_inv tau (Complex.slitPlane_arg_ne_pi htau)]
  congr 2
  congr 1
  field_simp
  ring
set_option maxHeartbeats 4000000 in
theorem barnesDoubleGammaInv_add_tau_mul_inv_Gamma (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    barnesDoubleGammaInv (z + tau) 1 tau * (Complex.Gamma z)⁻¹ =
      Complex.exp (-(Real.log (2 * Real.pi) : ℂ) / 2) *
        barnesDoubleGammaInv z 1 tau := by
  have htau0 := Complex.slitPlane_ne_zero htau
  have hrow := barnesDoubleGammaInv_add_one_mul_inv_Gamma (z / tau) tau⁻¹
    (barnesDoubleGamma_inv_mem_slitPlane htau)
  have hshift : (z + tau) / tau = z / tau + 1 := by field_simp
  have hdiv : z / tau / tau⁻¹ = z := by field_simp
  rw [hdiv, Complex.log_inv tau (Complex.slitPlane_arg_ne_pi htau)] at hrow
  have hsym (w : ℂ) : barnesDoubleGammaInv w 1 tau = barnesDoubleGammaInv w tau 1 := by
    simpa using barnesDoubleGammaInv_symm w 1 tau (by norm_num) htau
  rw [hsym (z + tau), hsym z,
    barnesDoubleGammaInv_swapped_rescale (z + tau) tau htau,
    barnesDoubleGammaInv_swapped_rescale z tau htau, hshift, mul_assoc, hrow]
  simp only [← mul_assoc]
  congr 1
  simp only [mul_assoc, ← Complex.exp_add]
  rw [mul_left_comm (Complex.exp _) tau, ← Complex.exp_add]
  congr 2
  field_simp
  ring
private lemma barnesDoubleGammaNormalizedRow_one (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) (n : ℕ) :
    barnesDoubleGammaNormalizedRow 1 tau n = 1 := by
  let a : ℂ := ((n + 1 : ℕ) : ℂ) * tau
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast n.succ_ne_zero)
    (Complex.slitPlane_ne_zero htau)
  have hGamma : Complex.Gamma a ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have hn : (0 : ℝ) < n + 1 := by positivity
    rcases htau with ht | ht
    · have : 0 < a.re := by simpa [a, mul_re] using mul_pos hn ht
      have : a.re ≤ 0 := by rw [hm]; simp
      linarith
    · have he := congrArg Complex.im hm
      simp [a, mul_im] at he
      exact ht (he.resolve_left (ne_of_gt hn))
  simp only [barnesDoubleGammaNormalizedRow, one_pow, sub_self, zero_div,
    one_mul, add_zero]
  change Complex.Gamma a / Complex.Gamma (a + 1) * Complex.exp (Complex.log a) = 1
  rw [Complex.Gamma_add_one a ha, Complex.exp_log ha]
  field_simp
lemma barnesDoubleGammaInv_one (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    barnesDoubleGammaInv 1 1 tau =
      Complex.exp ((Complex.log tau - (Real.log (2 * Real.pi) : ℂ)) / 2) := by
  rw [barnesDoubleGammaInv_eq_normalizedRow_tprod 1 tau htau]
  simp [barnesDoubleGammaNormalizedRow_one tau htau]
lemma barnesDoubleGammaInv_one_add_tau (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    barnesDoubleGammaInv (1 + tau) 1 tau =
      Complex.exp (Complex.log tau / 2 - (Real.log (2 * Real.pi) : ℂ)) := by
  have h := barnesDoubleGammaInv_add_tau_mul_inv_Gamma 1 tau htau
  simpa only [Complex.Gamma_one, inv_one, mul_one, barnesDoubleGammaInv_one tau htau,
    ← Complex.exp_add, show -(Real.log (2 * Real.pi) : ℂ) / 2 +
      (Complex.log tau - (Real.log (2 * Real.pi) : ℂ)) / 2 =
      Complex.log tau / 2 - (Real.log (2 * Real.pi) : ℂ) by ring] using h
end SIC
end
end

section
noncomputable section
open Complex Filter
open scoped Topology
namespace SIC
noncomputable def barnesDoubleSineGamma (z omega₁ omega₂ : ℂ) : ℂ :=
  barnesDoubleGammaInv z omega₁ omega₂ /
    barnesDoubleGammaInv (omega₁ + omega₂ - z) omega₁ omega₂
noncomputable def shintaniDoubleSineGamma (z tau : ℂ) : ℂ :=
  barnesDoubleSineGamma z 1 tau
lemma shintaniDoubleSineGamma_ne_zero_of_re_pos (z tau : ℂ)
    (htau : 0 < tau.re) (hz : 0 < z.re) (hzUpper : z.re < tau.re + 1) :
    shintaniDoubleSineGamma z tau ≠ 0 := by
  have htauSlit : tau ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl htau)
  have hdenRe : 0 < (1 + tau - z).re := by
    simp only [sub_re, add_re, one_re]
    linarith
  unfold shintaniDoubleSineGamma barnesDoubleSineGamma
  exact div_ne_zero
    (barnesDoubleGammaInv_ne_zero_of_re_pos z tau htauSlit htau.le hz)
    (barnesDoubleGammaInv_ne_zero_of_re_pos
      (1 + tau - z) tau htauSlit htau.le hdenRe)
theorem continuousAt_shintaniDoubleSineGamma {z tau : ℂ}
    (htau : tau ∈ Complex.slitPlane)
    (hden : barnesDoubleGammaInv (1 + tau - z) 1 tau ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => shintaniDoubleSineGamma p.1 p.2) (z, tau) := by
  unfold shintaniDoubleSineGamma barnesDoubleSineGamma
  have hmap : ContinuousAt (fun p : ℂ × ℂ => (1 + p.2 - p.1, p.2)) (z, tau) :=
    ((continuousAt_const.add continuousAt_snd).sub continuousAt_fst).prodMk continuousAt_snd
  have hdenCont : ContinuousAt
      (fun p : ℂ × ℂ => barnesDoubleGammaInv (1 + p.2 - p.1) 1 p.2) (z, tau) :=
    ContinuousAt.comp
      (f := fun p : ℂ × ℂ => (1 + p.2 - p.1, p.2))
      (g := fun p : ℂ × ℂ => barnesDoubleGammaInv p.1 1 p.2)
      (continuousAt_barnesDoubleGammaInv (z := 1 + tau - z) htau) hmap
  exact (continuousAt_barnesDoubleGammaInv (z := z) htau).div hdenCont hden
theorem analyticAt_barnesDoubleGammaInv_reflect (z τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun w => barnesDoubleGammaInv (1 + τ - w) 1 τ) z := by
  have hreflect : AnalyticAt ℂ (fun w : ℂ => 1 + τ - w) z := by fun_prop
  simpa only [Function.comp_def] using
    ((differentiable_barnesDoubleGammaInv τ hτ).analyticAt
      (1 + τ - z)).comp hreflect
theorem meromorphicAt_shintaniDoubleSineGamma (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane) :
    MeromorphicAt (fun w => shintaniDoubleSineGamma w τ) z := by
  have hnum := (differentiable_barnesDoubleGammaInv τ hτ).analyticAt z
  have hden := analyticAt_barnesDoubleGammaInv_reflect z τ hτ
  change MeromorphicAt
    ((fun w : ℂ => barnesDoubleGammaInv w 1 τ) /
      (fun w : ℂ => barnesDoubleGammaInv (1 + τ - w) 1 τ)) z
  exact hnum.meromorphicAt.div hden.meromorphicAt
theorem analyticAt_shintaniDoubleSineGamma (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane)
    (hz : barnesDoubleGammaInv (1 + τ - z) 1 τ ≠ 0) :
    AnalyticAt ℂ (fun w => shintaniDoubleSineGamma w τ) z := by
  have hnum := (differentiable_barnesDoubleGammaInv τ hτ).analyticAt z
  have hden := analyticAt_barnesDoubleGammaInv_reflect z τ hτ
  change AnalyticAt ℂ
    ((fun w : ℂ => barnesDoubleGammaInv w 1 τ) /
      (fun w : ℂ => barnesDoubleGammaInv (1 + τ - w) 1 τ)) z
  exact hnum.div hden hz
private lemma inv_Gamma_mul_inv_Gamma_one_sub (w : ℂ) :
    (Complex.Gamma w)⁻¹ * (Complex.Gamma (1 - w))⁻¹ =
      Complex.sin (Real.pi * w) / Real.pi := by
  rw [← mul_inv, Complex.Gamma_mul_Gamma_one_sub, inv_div]
private lemma barnesDoubleGamma_reflected_multiplier_mul (z tau : ℂ) (htau : tau ≠ 0) :
    Complex.exp ((z / tau - 1 / 2) * Complex.log tau -
        (Real.log (2 * Real.pi) : ℂ) / 2) *
      Complex.exp (((tau - z) / tau - 1 / 2) * Complex.log tau -
        (Real.log (2 * Real.pi) : ℂ) / 2) = (2 * (Real.pi : ℂ))⁻¹ := by
  rw [← Complex.exp_add]
  have hexp : (z / tau - 1 / 2) * Complex.log tau -
        (Real.log (2 * Real.pi) : ℂ) / 2 +
      (((tau - z) / tau - 1 / 2) * Complex.log tau -
        (Real.log (2 * Real.pi) : ℂ) / 2) = -(Real.log (2 * Real.pi) : ℂ) := by
    field_simp
    ring
  rw [hexp, Complex.exp_neg, Complex.ofReal_log (by positivity),
    Complex.exp_log (by exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * Real.pi)))]
  norm_cast
theorem barnesDoubleGammaInv_reflect_add_one (z tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    barnesDoubleGammaInv (z + 1) 1 tau * barnesDoubleGammaInv (1 + tau - z) 1 tau *
        (2 * Complex.sin (Real.pi * z / tau)) =
      barnesDoubleGammaInv z 1 tau * barnesDoubleGammaInv (tau - z) 1 tau := by
  have htau0 : tau ≠ 0 := Complex.slitPlane_ne_zero htau
  have h := congrArg₂ (· * ·)
    (barnesDoubleGammaInv_add_one_mul_inv_Gamma z tau htau)
    (barnesDoubleGammaInv_add_one_mul_inv_Gamma (tau - z) tau htau)
  rw [show tau - z + 1 = 1 + tau - z by ring] at h
  have harg : (tau - z) / tau = 1 - z / tau := by field_simp
  have hleft :
      barnesDoubleGammaInv (z + 1) 1 tau * (Complex.Gamma (z / tau))⁻¹ *
          (barnesDoubleGammaInv (1 + tau - z) 1 tau *
            (Complex.Gamma ((tau - z) / tau))⁻¹) =
        barnesDoubleGammaInv (z + 1) 1 tau * barnesDoubleGammaInv (1 + tau - z) 1 tau *
          (Complex.sin (Real.pi * z / tau) / Real.pi) := by
    rw [harg]
    rw [mul_mul_mul_comm, inv_Gamma_mul_inv_Gamma_one_sub, mul_div_assoc]
  rw [hleft, mul_mul_mul_comm, barnesDoubleGamma_reflected_multiplier_mul z tau htau0] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at h
  rw [mul_comm z (Real.pi : ℂ)] at h
  linear_combination h
theorem shintaniDoubleSineGamma_eq_two_sin_mul_add_one (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane)
    (hz1 : barnesDoubleGammaInv (tau - z) 1 tau ≠ 0) :
    shintaniDoubleSineGamma z tau =
      2 * Complex.sin (Real.pi * z / tau) * shintaniDoubleSineGamma (z + 1) tau := by
  have hz : barnesDoubleGammaInv (1 + tau - z) 1 tau ≠ 0 := by
    intro hzero
    apply hz1
    have h := barnesDoubleGammaInv_eq_zero_of_eq_zero_sub_one
      (1 + tau - z) tau htau hzero
    simpa only [show 1 + tau - z - 1 = tau - z by ring] using h
  have h := barnesDoubleGammaInv_reflect_add_one z tau htau
  unfold shintaniDoubleSineGamma barnesDoubleSineGamma
  rw [show 1 + tau - (z + 1) = tau - z by ring]
  field_simp
  rw [mul_comm z (Real.pi : ℂ)]
  linear_combination -h
theorem shintaniDoubleSineGamma_add_one_of_source_chamber (z tau : ℂ)
    (hz : 0 < z.re) (hzUpper : z.re < tau.re) :
    shintaniDoubleSineGamma (z + 1) tau =
      shintaniDoubleSineGamma z tau / (2 * Complex.sin (Real.pi * z / tau)) := by
  have htauRe : 0 < tau.re := hz.trans hzUpper
  have hslit : tau ∈ Complex.slitPlane := Or.inl htauRe
  have hden1 := barnesDoubleGammaInv_ne_zero_of_re_pos
    (tau - z) tau hslit htauRe.le (by simp only [sub_re]; linarith)
  have hshift := shintaniDoubleSineGamma_eq_two_sin_mul_add_one z tau hslit hden1
  have hnonzero := shintaniDoubleSineGamma_ne_zero_of_re_pos z tau htauRe
    hz (by linarith)
  rw [hshift, mul_ne_zero_iff] at hnonzero
  exact (eq_div_iff hnonzero.1).2 (by rw [hshift]; ring)
theorem barnesDoubleGammaInv_reflect_add_tau (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    barnesDoubleGammaInv (z + tau) 1 tau * barnesDoubleGammaInv (1 + tau - z) 1 tau *
        (2 * Complex.sin (Real.pi * z)) =
      barnesDoubleGammaInv z 1 tau * barnesDoubleGammaInv (1 - z) 1 tau := by
  have h := congrArg₂ (· * ·)
    (barnesDoubleGammaInv_add_tau_mul_inv_Gamma z tau htau)
    (barnesDoubleGammaInv_add_tau_mul_inv_Gamma (1 - z) tau htau)
  rw [show 1 - z + tau = 1 + tau - z by ring, mul_mul_mul_comm,
    inv_Gamma_mul_inv_Gamma_one_sub, mul_mul_mul_comm, ← Complex.exp_add,
    show -(Real.log (2 * Real.pi) : ℂ) / 2 + -(Real.log (2 * Real.pi) : ℂ) / 2 =
      -(Real.log (2 * Real.pi) : ℂ) by ring,
    Complex.exp_neg, Complex.ofReal_log (by positivity),
    Complex.exp_log (by exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * Real.pi)))] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast at h
  field_simp at h
  rw [mul_comm z (Real.pi : ℂ)] at h
  linear_combination h
theorem shintaniDoubleSineGamma_eq_two_sin_mul_add_tau (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane)
    (hzτ : barnesDoubleGammaInv (1 - z) 1 tau ≠ 0) :
    shintaniDoubleSineGamma z tau =
      2 * Complex.sin (Real.pi * z) * shintaniDoubleSineGamma (z + tau) tau := by
  have hz : barnesDoubleGammaInv (1 + tau - z) 1 tau ≠ 0 := by
    intro hzero
    apply hzτ
    have h := barnesDoubleGammaInv_eq_zero_of_eq_zero_sub_period
      (1 + tau - z) tau htau hzero
    simpa only [show 1 + tau - z - tau = 1 - z by ring] using h
  have h := barnesDoubleGammaInv_reflect_add_tau z tau htau
  unfold shintaniDoubleSineGamma barnesDoubleSineGamma
  rw [show 1 + tau - (z + tau) = 1 - z by ring]
  field_simp
  rw [mul_comm z (Real.pi : ℂ)]
  linear_combination -h
theorem shintaniDoubleSineGamma_add_tau_of_source_chamber (z tau : ℂ)
    (htauRe : 0 < tau.re) (hz : 0 < z.re) (hzUpper : z.re < 1) :
    shintaniDoubleSineGamma (z + tau) tau =
      shintaniDoubleSineGamma z tau / (2 * Complex.sin (Real.pi * z)) := by
  have hslit : tau ∈ Complex.slitPlane := Or.inl htauRe
  have hdenτ := barnesDoubleGammaInv_ne_zero_of_re_pos
    (1 - z) tau hslit htauRe.le (by simp only [sub_re, one_re]; linarith)
  have hshift := shintaniDoubleSineGamma_eq_two_sin_mul_add_tau z tau hslit hdenτ
  have hnonzero := shintaniDoubleSineGamma_ne_zero_of_re_pos z tau htauRe
    hz (by linarith)
  rw [hshift, mul_ne_zero_iff] at hnonzero
  exact (eq_div_iff hnonzero.1).2 (by rw [hshift]; ring)
lemma barnesDoubleGammaInv_one_add_tau_eq_sqrt (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    barnesDoubleGammaInv (1 + tau) 1 tau = Complex.sqrt tau / (2 * Real.pi) := by
  rw [barnesDoubleGammaInv_one_add_tau tau htau, Complex.exp_sub,
    ← sqrt_eq_exp (Complex.slitPlane_ne_zero htau),
    Complex.ofReal_log (by positivity),
    Complex.exp_log (by exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * Real.pi)))]
  norm_cast
lemma tendsto_shintaniDoubleSineGamma_div (tau : ℂ) (htau : 0 < tau.im) :
    Tendsto (fun z : ℂ => shintaniDoubleSineGamma z tau / z)
      (nhdsWithin 0 ({0} : Set ℂ)ᶜ) (nhds (2 * Real.pi / Complex.sqrt tau)) := by
  have hder :=
    (differentiable_barnesDoubleGammaInv tau (Or.inr htau.ne') 0).hasDerivAt
  rw [deriv_barnesDoubleGammaInv_zero tau (Or.inr htau.ne')] at hder
  have hnum : Tendsto (fun z : ℂ => barnesDoubleGammaInv z 1 tau / z)
      (nhdsWithin 0 ({0} : Set ℂ)ᶜ) (nhds 1) := by
    simpa only [zero_add, barnesDoubleGammaInv_zero, sub_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hder.tendsto_slope_zero
  have hden : ContinuousAt (fun z : ℂ => barnesDoubleGammaInv (1 + tau - z) 1 tau) 0 :=
    (differentiable_barnesDoubleGammaInv tau
      (Or.inr htau.ne')).continuous.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hnz : barnesDoubleGammaInv (1 + tau) 1 tau ≠ 0 := by
    rw [barnesDoubleGammaInv_one_add_tau tau (Or.inr htau.ne')]
    exact Complex.exp_ne_zero _
  have h := hnum.div (by simpa using hden.tendsto.mono_left nhdsWithin_le_nhds) hnz
  convert h using 1
  · funext z
    simp only [shintaniDoubleSineGamma, barnesDoubleSineGamma, Pi.div_apply, div_right_comm]
  · rw [barnesDoubleGammaInv_one_add_tau_eq_sqrt tau (Or.inr htau.ne'), one_div_div]
end SIC
end
end

section
noncomputable section
open Complex Real Filter
namespace SIC
def faddeevS (z τ : ℂ) : ℂ :=
  shintaniDoubleSineGamma (z + 1) τ * Complex.exp (-faddeevSExpArg z τ)
theorem faddeevS_denominator_ne_zero_of_ne_zero {z τ : ℂ} (hz : faddeevS z τ ≠ 0) :
    barnesDoubleGammaInv (τ - z) 1 τ ≠ 0 := by
  intro hden
  apply hz
  simp [faddeevS, shintaniDoubleSineGamma, barnesDoubleSineGamma,
    show (1 : ℂ) + τ - (z + 1) = τ - z by ring, hden]
theorem continuousAt_faddeevS {z τ : ℂ} (hτ : τ ∈ Complex.slitPlane)
    (hz : barnesDoubleGammaInv (τ - z) 1 τ ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => faddeevS p.1 p.2) (z, τ) := by
  have hden : barnesDoubleGammaInv (1 + τ - (z + 1)) 1 τ ≠ 0 := by
    simpa only [show (1 : ℂ) + τ - (z + 1) = τ - z by ring] using hz
  have hshift : ContinuousAt (fun p : ℂ × ℂ => (p.1 + 1, p.2)) (z, τ) :=
    (continuousAt_fst.add continuousAt_const).prodMk continuousAt_snd
  have hSbase : ContinuousAt (fun p : ℂ × ℂ =>
      shintaniDoubleSineGamma p.1 p.2) (z + 1, τ) :=
    continuousAt_shintaniDoubleSineGamma hτ hden
  have hS : ContinuousAt (fun p : ℂ × ℂ =>
      shintaniDoubleSineGamma (p.1 + 1) p.2) (z, τ) := by
    simpa only [Function.comp_def] using
      (hSbase.comp (f := fun p : ℂ × ℂ => (p.1 + 1, p.2)) hshift)
  have hExp : ContinuousAt (fun p : ℂ × ℂ =>
      Complex.exp (-faddeevSExpArg p.1 p.2)) (z, τ) := by
    exact Complex.continuous_exp.continuousAt.comp
      (continuousAt_faddeevSExpArg (Complex.slitPlane_ne_zero hτ)).neg
  change ContinuousAt (fun p : ℂ × ℂ =>
    shintaniDoubleSineGamma (p.1 + 1) p.2 *
      Complex.exp (-faddeevSExpArg p.1 p.2)) (z, τ)
  exact hS.mul hExp
theorem continuousAt_faddeevS_zero_of_re_pos {τ : ℂ} (hτ : 0 < τ.re) :
    ContinuousAt (fun z : ℂ => faddeevS z τ) 0 := by
  have hslit : τ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hτ)
  have hden : barnesDoubleGammaInv τ 1 τ ≠ 0 :=
    barnesDoubleGammaInv_ne_zero_of_re_pos τ τ hslit hτ.le hτ
  have hpair : ContinuousAt (fun z : ℂ => (z, τ)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  simpa only [Function.comp_def] using
    (continuousAt_faddeevS (z := 0) (τ := τ) hslit (by simpa using hden)).comp_of_eq
      hpair rfl
theorem meromorphicAt_faddeevS (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane) :
    MeromorphicAt (fun w => faddeevS w τ) z := by
  have hshift : AnalyticAt ℂ (fun w : ℂ => w + 1) z := by fun_prop
  have hS : MeromorphicAt (fun w => shintaniDoubleSineGamma (w + 1) τ) z := by
    simpa only [Function.comp_def] using
      (meromorphicAt_shintaniDoubleSineGamma (z + 1) τ hτ).comp_analyticAt
        (g := fun w : ℂ => w + 1) hshift
  have hExp : AnalyticAt ℂ (fun w => Complex.exp (-faddeevSExpArg w τ)) z :=
    analyticAt_exp_neg_faddeevSExpArg z τ
  change MeromorphicAt
    ((fun w => shintaniDoubleSineGamma (w + 1) τ) *
      (fun w => Complex.exp (-faddeevSExpArg w τ))) z
  exact hS.mul hExp.meromorphicAt
theorem analyticAt_faddeevS (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane)
    (hz : barnesDoubleGammaInv (τ - z) 1 τ ≠ 0) :
    AnalyticAt ℂ (fun w => faddeevS w τ) z := by
  have hden : barnesDoubleGammaInv (1 + τ - (z + 1)) 1 τ ≠ 0 := by
    simpa only [show 1 + τ - (z + 1) = τ - z by ring] using hz
  have hshift : AnalyticAt ℂ (fun w : ℂ => w + 1) z := by fun_prop
  have hS : AnalyticAt ℂ (fun w => shintaniDoubleSineGamma (w + 1) τ) z := by
    simpa only [Function.comp_def] using
      (analyticAt_shintaniDoubleSineGamma (z + 1) τ hτ hden).comp
        (f := fun w : ℂ => w + 1) hshift
  have hExp : AnalyticAt ℂ (fun w => Complex.exp (-faddeevSExpArg w τ)) z :=
    analyticAt_exp_neg_faddeevSExpArg z τ
  change AnalyticAt ℂ
    ((fun w => shintaniDoubleSineGamma (w + 1) τ) *
      (fun w => Complex.exp (-faddeevSExpArg w τ))) z
  exact hS.mul hExp
theorem faddeevS_mul_neg (z τ : ℂ) (hτ : τ ≠ 0)
    (hz : barnesDoubleGammaInv (1 - z) 1 τ ≠ 0)
    (hzτ : barnesDoubleGammaInv (z + τ) 1 τ ≠ 0) :
    faddeevS (z + τ - 1) τ * faddeevS (-z) τ =
      Complex.exp (-π * I *
        (z ^ 2 / τ + (1 - τ⁻¹) * z + (τ + τ⁻¹) / 6 - 1 / 2)) := by
  have hS : shintaniDoubleSineGamma (z + τ) τ *
      shintaniDoubleSineGamma (1 - z) τ = 1 := by
    unfold shintaniDoubleSineGamma barnesDoubleSineGamma
    rw [show (1 : ℂ) + τ - (z + τ) = 1 - z by ring,
      show (1 : ℂ) + τ - (1 - z) = z + τ by ring]
    field_simp
  have hX : -faddeevSExpArg (z + τ - 1) τ +
      -faddeevSExpArg (-z) τ =
      -π * I * (z ^ 2 / τ + (1 - τ⁻¹) * z + (τ + τ⁻¹) / 6 - 1 / 2) := by
    unfold faddeevSExpArg
    field_simp
    ring
  unfold faddeevS
  rw [show z + τ - 1 + 1 = z + τ by ring, show -z + 1 = 1 - z by ring]
  calc
    _ = (shintaniDoubleSineGamma (z + τ) τ *
          shintaniDoubleSineGamma (1 - z) τ) *
          Complex.exp (-faddeevSExpArg (z + τ - 1) τ +
            -faddeevSExpArg (-z) τ) := by
        rw [Complex.exp_add]
        ring
    _ = _ := by rw [hS, hX, one_mul]
private lemma faddeevS_exp_shift (a b x : ℂ)
    (h : b - a = π * I * x - π * I / 2) :
    Complex.exp (-b) * (1 - Complex.exp (2 * π * I * x)) =
      2 * Complex.sin (π * x) * Complex.exp (-a) := by
  have hfactor : (1 : ℂ) - Complex.exp (2 * π * I * x) =
      2 * Complex.sin (π * x) * Complex.exp (π * I * x - π * I / 2) := by
    rw [one_sub_exp_two_pi_I_eq_two_exp_shift,
      show π * I * x - π * I / 2 = π * I * x - π / 2 * I by ring]
    ring
  have hphase : Complex.exp (-b) * Complex.exp (π * I * x - π * I / 2) =
      Complex.exp (-a) := by
    rw [← Complex.exp_add]
    congr 1
    linear_combination -h
  rw [hfactor]
  calc
    Complex.exp (-b) * (2 * Complex.sin (π * x) *
        Complex.exp (π * I * x - π * I / 2)) =
        2 * Complex.sin (π * x) *
          (Complex.exp (-b) * Complex.exp (π * I * x - π * I / 2)) := by ring
    _ = _ := by rw [hphase]
theorem faddeevS_add_one (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane)
    (hz1 : barnesDoubleGammaInv (τ - z - 1) 1 τ ≠ 0) :
    faddeevS (z + 1) τ * (1 - Complex.exp (2 * π * I * ((z + 1) / τ))) =
      faddeevS z τ := by
  have hS := shintaniDoubleSineGamma_eq_two_sin_mul_add_one (z + 1) τ hτ
    (by simpa only [show τ - (z + 1) = τ - z - 1 by ring] using hz1)
  have hX := faddeevSExpArg_add_one z τ (Complex.slitPlane_ne_zero hτ)
  calc
    faddeevS (z + 1) τ * (1 - Complex.exp (2 * π * I * ((z + 1) / τ))) =
        shintaniDoubleSineGamma (z + 1 + 1) τ *
          (Complex.exp (-faddeevSExpArg (z + 1) τ) *
            (1 - Complex.exp (2 * π * I * ((z + 1) / τ)))) := by
        unfold faddeevS
        ring
    _ = shintaniDoubleSineGamma (z + 1 + 1) τ *
          (2 * Complex.sin (π * ((z + 1) / τ)) *
            Complex.exp (-faddeevSExpArg z τ)) := by
        rw [faddeevS_exp_shift _ _ _ hX]
    _ = faddeevS z τ := by
        unfold faddeevS
        rw [hS]
        ring_nf
theorem faddeevS_add_tau (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane)
    (hzτ : barnesDoubleGammaInv (-z) 1 τ ≠ 0) :
    faddeevS (z + τ) τ * (1 - Complex.exp (2 * π * I * z)) = faddeevS z τ := by
  have hS := shintaniDoubleSineGamma_eq_two_sin_mul_add_tau (z + 1) τ hτ
    (by simpa only [show 1 - (z + 1) = -z by ring] using hzτ)
  have hX := faddeevSExpArg_add_tau z τ (Complex.slitPlane_ne_zero hτ)
  have hperiod : Complex.exp (2 * π * I * (z + 1)) =
      Complex.exp (2 * π * I * z) :=
    exp_two_pi_I_eq_of_sub_intCast (z + 1) z 1 (by ring)
  calc
    faddeevS (z + τ) τ * (1 - Complex.exp (2 * π * I * z)) =
        shintaniDoubleSineGamma ((z + 1) + τ) τ *
          (Complex.exp (-faddeevSExpArg (z + τ) τ) *
            (1 - Complex.exp (2 * π * I * (z + 1)))) := by
        unfold faddeevS
        rw [hperiod]
        ring_nf
    _ = shintaniDoubleSineGamma ((z + 1) + τ) τ *
          (2 * Complex.sin (π * (z + 1)) *
            Complex.exp (-faddeevSExpArg z τ)) := by
        rw [faddeevS_exp_shift _ _ _ hX]
    _ = faddeevS z τ := by
        unfold faddeevS
        rw [hS]
        ring_nf
theorem faddeevS_transfer_one (u v σ τ : ℂ) (k : ℤ)
    (hσ : σ ∈ Complex.slitPlane) (hτ : τ ∈ Complex.slitPlane)
    (huv : u - v / τ = k)
    (huσ : barnesDoubleGammaInv (-u) 1 σ ≠ 0)
    (hv1 : barnesDoubleGammaInv (τ - v) 1 τ ≠ 0) :
    faddeevS (u + σ) σ * faddeevS (v - 1) τ =
      faddeevS u σ * faddeevS v τ := by
  have hvden1 : barnesDoubleGammaInv (τ - (v - 1) - 1) 1 τ ≠ 0 := by
    simpa only [show τ - (v - 1) - 1 = τ - v by ring] using hv1
  have hunit : faddeevS v τ * (1 - Complex.exp (2 * π * I * (v / τ))) =
      faddeevS (v - 1) τ := by
    simpa only [sub_add_cancel] using
      (faddeevS_add_one (v - 1) τ hτ hvden1)
  have hphase := exp_two_pi_I_eq_of_sub_intCast u (v / τ) k huv
  have hperiod := faddeevS_add_tau u σ hσ huσ
  calc
    faddeevS (u + σ) σ * faddeevS (v - 1) τ =
        faddeevS (u + σ) σ *
          (faddeevS v τ * (1 - Complex.exp (2 * π * I * (v / τ)))) := by
            rw [hunit]
    _ = (faddeevS (u + σ) σ *
          (1 - Complex.exp (2 * π * I * u))) * faddeevS v τ := by
            rw [hphase]
            ring
    _ = faddeevS u σ * faddeevS v τ := by rw [hperiod]
def FaddeevSRegularPath (τ : ℂ) (r : ℤ) (arg : ℤ → ℂ) : Prop :=
  ∀ j ∈ Set.uIcc (0 : ℤ) r, barnesDoubleGammaInv (τ - arg j) 1 τ ≠ 0
theorem FaddeevSRegularPath.of_forall {τ : ℂ} {r : ℤ} {arg : ℤ → ℂ}
    (h : ∀ j ∈ Set.uIcc (0 : ℤ) r, barnesDoubleGammaInv (τ - arg j) 1 τ ≠ 0) :
    FaddeevSRegularPath τ r arg := by
  exact h
theorem FaddeevSRegularPath.denominator_ne_zero {τ : ℂ} {r : ℤ} {arg : ℤ → ℂ}
    (h : FaddeevSRegularPath τ r arg) (j : ℤ) (hj : j ∈ Set.uIcc (0 : ℤ) r) :
    barnesDoubleGammaInv (τ - arg j) 1 τ ≠ 0 := by
  exact h j hj
theorem FaddeevSRegularPath.mono {τ : ℂ} {r s : ℤ} {arg : ℤ → ℂ}
    (h : FaddeevSRegularPath τ r arg) (hsub : Set.uIcc (0 : ℤ) s ⊆ Set.uIcc 0 r) :
    FaddeevSRegularPath τ s arg := by
  exact FaddeevSRegularPath.of_forall (fun j hj => h.denominator_ne_zero j (hsub hj))
private lemma barnesDoubleGammaInv_eq_zero_sub_nat_period (w τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (n : ℕ)
    (hw : barnesDoubleGammaInv w 1 τ = 0) :
    barnesDoubleGammaInv (w - n * τ) 1 τ = 0 := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
      have h := barnesDoubleGammaInv_eq_zero_of_eq_zero_sub_period
        (w - n * τ) τ hτ ih
      simpa [Nat.cast_succ, add_mul, sub_add_eq_sub_sub] using h
private lemma barnesDoubleGammaInv_eq_zero_sub_nat_one (w τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (n : ℕ)
    (hw : barnesDoubleGammaInv w 1 τ = 0) :
    barnesDoubleGammaInv (w - n) 1 τ = 0 := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
      have h := barnesDoubleGammaInv_eq_zero_of_eq_zero_sub_one
        (w - n) τ hτ ih
      simpa [Nat.cast_succ, sub_add_eq_sub_sub] using h
theorem FaddeevSRegularPath.of_endpoint_add_mul (u τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (r : ℤ)
    (hu : barnesDoubleGammaInv (τ - (u + (max r 0 : ℤ) * τ)) 1 τ ≠ 0) :
    FaddeevSRegularPath τ r (fun j => u + j * τ) := by
  intro j hj hzero
  have hjle : j ≤ max r 0 := by
    rcases Set.mem_uIcc.mp hj with h | h <;> omega
  have hn : 0 ≤ max r 0 - j := by omega
  let n := (max r 0 - j).toNat
  have hncast : (n : ℤ) = max r 0 - j := Int.toNat_of_nonneg hn
  have hlast := barnesDoubleGammaInv_eq_zero_sub_nat_period
    (τ - (u + j * τ)) τ hτ n hzero
  have hnC : (n : ℂ) = (max r 0 - j : ℤ) := by exact_mod_cast hncast
  have harg : τ - (u + (max r 0 : ℤ) * τ) =
      τ - (u + j * τ) - n * τ := by
    rw [hnC]
    push_cast
    ring
  exact hu (by simpa only [← harg] using hlast)
theorem FaddeevSRegularPath.of_endpoint_sub (v τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (r : ℤ)
    (hv : barnesDoubleGammaInv (τ - (v - (min r 0 : ℤ))) 1 τ ≠ 0) :
    FaddeevSRegularPath τ r (fun j => v - j) := by
  intro j hj hzero
  have hjge : min r 0 ≤ j := by
    rcases Set.mem_uIcc.mp hj with h | h <;> omega
  have hn : 0 ≤ j - min r 0 := by omega
  let n := (j - min r 0).toNat
  have hncast : (n : ℤ) = j - min r 0 := Int.toNat_of_nonneg hn
  have hfirst := barnesDoubleGammaInv_eq_zero_sub_nat_one
    (τ - (v - j)) τ hτ n hzero
  have hnC : (n : ℂ) = (j - min r 0 : ℤ) := by exact_mod_cast hncast
  have harg : τ - (v - (min r 0 : ℤ)) = τ - (v - j) - n := by
    rw [hnC]
    push_cast
    ring
  exact hv (by simpa only [← harg] using hfirst)
private theorem faddeevS_transfer_step (u v σ τ : ℂ) (k l j : ℤ)
    (hσ : σ ∈ Complex.slitPlane) (hτ : τ ∈ Complex.slitPlane)
    (hστ : σ + 1 / τ = l) (huv : u - v / τ = k)
    (hu₁ : barnesDoubleGammaInv (σ - (u + (j + 1 : ℤ) * σ)) 1 σ ≠ 0)
    (hv₀ : barnesDoubleGammaInv (τ - (v - j)) 1 τ ≠ 0) :
    faddeevS (u + (j + 1 : ℤ) * σ) σ * faddeevS (v - (j + 1 : ℤ)) τ =
      faddeevS (u + j * σ) σ * faddeevS (v - j) τ := by
  have hphase : (u + j * σ) - (v - j) / τ = (k + j * l : ℤ) := by
    calc
      (u + j * σ) - (v - j) / τ = (u - v / τ) + j * (σ + 1 / τ) := by ring
      _ = (k + j * l : ℤ) := by rw [huv, hστ]; push_cast; ring
  have hu' : barnesDoubleGammaInv (-(u + j * σ)) 1 σ ≠ 0 := by
    convert hu₁ using 1; push_cast; ring_nf
  have hstep := faddeevS_transfer_one (u + j * σ) (v - j) σ τ (k + j * l)
    hσ hτ hphase hu' hv₀
  convert hstep using 1; push_cast; ring_nf
private theorem faddeevS_transfer_int_of_regularPath (u v σ τ : ℂ) (k l r : ℤ)
    (hσ : σ ∈ Complex.slitPlane) (hτ : τ ∈ Complex.slitPlane)
    (hστ : σ + 1 / τ = l) (huv : u - v / τ = k)
    (hu : FaddeevSRegularPath σ r (fun j => u + j * σ))
    (hv : FaddeevSRegularPath τ r (fun j => v - j)) :
    faddeevS (u + r * σ) σ * faddeevS (v - r) τ =
      faddeevS u σ * faddeevS v τ := by
  induction r using Int.induction_on with
  | zero => simp
  | succ i ih =>
      have hj : (i : ℤ) ∈ Set.uIcc 0 ((i : ℤ) + 1) :=
        Set.mem_uIcc_of_le (by omega) (by omega)
      have hsub := Set.uIcc_subset_uIcc Set.left_mem_uIcc hj
      have hprev := ih (hu.mono hsub) (hv.mono hsub)
      exact (faddeevS_transfer_step u v σ τ k l (i : ℤ) hσ hτ hστ huv
        (hu.denominator_ne_zero ((i : ℤ) + 1) Set.right_mem_uIcc)
        (hv.denominator_ne_zero (i : ℤ) hj)).trans hprev
  | pred i ih =>
      have hj : -(i : ℤ) ∈ Set.uIcc 0 (-(i : ℤ) - 1) :=
        Set.mem_uIcc_of_ge (by omega) (by omega)
      have hsub := Set.uIcc_subset_uIcc Set.left_mem_uIcc hj
      have hprev := ih (hu.mono hsub) (hv.mono hsub)
      have hidx : -(i : ℤ) - 1 + 1 = -(i : ℤ) := by omega
      have hstep := faddeevS_transfer_step u v σ τ k l (-(i : ℤ) - 1) hσ hτ hστ huv
        (by simpa only [hidx] using hu.denominator_ne_zero (-(i : ℤ)) hj)
        (hv.denominator_ne_zero (-(i : ℤ) - 1) Set.right_mem_uIcc)
      have hstep' := by simpa only [hidx] using hstep
      exact hstep'.symm.trans hprev
theorem faddeevS_transfer_int (u v σ τ : ℂ) (k l r : ℤ)
    (hσ : σ ∈ Complex.slitPlane) (hτ : τ ∈ Complex.slitPlane)
    (hστ : σ + 1 / τ = l) (huv : u - v / τ = k)
    (hu : barnesDoubleGammaInv (σ - (u + (max r 0 : ℤ) * σ)) 1 σ ≠ 0)
    (hv : barnesDoubleGammaInv (τ - (v - (min r 0 : ℤ))) 1 τ ≠ 0) :
    faddeevS (u + r * σ) σ * faddeevS (v - r) τ =
      faddeevS u σ * faddeevS v τ := by
  exact faddeevS_transfer_int_of_regularPath u v σ τ k l r hσ hτ hστ huv
    (FaddeevSRegularPath.of_endpoint_add_mul u σ hσ r hu)
    (FaddeevSRegularPath.of_endpoint_sub v τ hτ r hv)
end SIC
end
end

section
noncomputable section
namespace SIC
theorem meromorphicAt_faddeevS_div_add (τ : ℂ) (hτ : τ ∈ Complex.slitPlane)
    (q c z : ℂ) : MeromorphicAt (fun w : ℂ => faddeevS (w / q + c) τ) z := by
  exact (meromorphicAt_faddeevS (z / q + c) τ hτ).comp_analyticAt
    (g := fun w : ℂ => w / q + c) ((analyticAt_id.div_const).add analyticAt_const)
theorem meromorphicOrderAt_faddeevS_div_add (τ q c z : ℂ) (hq : q ≠ 0) :
    meromorphicOrderAt (fun w : ℂ => faddeevS (w / q + c) τ) z =
      meromorphicOrderAt (fun w : ℂ => faddeevS w τ) (z / q + c) := by
  have ha : AnalyticAt ℂ (fun w : ℂ => w / q + c) z :=
    (analyticAt_id.div_const).add analyticAt_const
  have hderiv : deriv (fun w : ℂ => w / q + c) z ≠ 0 := by
    simpa [deriv_add_const, deriv_div_const] using
      (div_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0) hq)
  simpa only [Function.comp_def] using
    (meromorphicOrderAt_comp_of_deriv_ne_zero
      (f := fun w : ℂ => faddeevS w τ) ha hderiv)
private lemma barnesDoubleGammaInv_eq_zero_iff_nat (u τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) :
    barnesDoubleGammaInv u 1 τ = 0 ↔
      ∃ a b : ℕ, u = -((a : ℂ) + b * τ) := by
  rw [barnesDoubleGammaInv_eq_zero_iff u τ hτ]
  constructor
  · rintro (hu | ⟨p, hp⟩)
    · exact ⟨0, 0, by simp [hu]⟩
    · exact ⟨p.1.1, p.1.2, by simpa [barnesDoubleGammaLatticePoint] using hp⟩
  · rintro ⟨a, b, hu⟩
    by_cases hab : (a, b) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      exact Or.inl (by simpa using hu)
    · exact Or.inr ⟨⟨(a, b), hab⟩, by simpa [barnesDoubleGammaLatticePoint] using hu⟩
theorem faddeevS_numerator_eq_zero_iff (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane) :
    barnesDoubleGammaInv (z + 1) 1 τ = 0 ↔
      ∃ a b : ℕ, z = -((a : ℂ) + 1) - b * τ := by
  rw [barnesDoubleGammaInv_eq_zero_iff_nat _ τ hτ]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, by linear_combination h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, by linear_combination h⟩
theorem faddeevS_denominator_eq_zero_iff (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane) :
    barnesDoubleGammaInv (τ - z) 1 τ = 0 ↔
      ∃ a b : ℕ, z = a + ((b : ℂ) + 1) * τ := by
  rw [barnesDoubleGammaInv_eq_zero_iff_nat _ τ hτ]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, by linear_combination -h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, by linear_combination -h⟩
theorem faddeevS_eq_zero_iff (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane) :
    faddeevS z τ = 0 ↔
      (∃ a b : ℕ, z = -((a : ℂ) + 1) - b * τ) ∨
        (∃ a b : ℕ, z = a + ((b : ℂ) + 1) * τ) := by
  have hquot : faddeevS z τ = 0 ↔
      barnesDoubleGammaInv (z + 1) 1 τ = 0 ∨
        barnesDoubleGammaInv (τ - z) 1 τ = 0 := by
    simp [faddeevS, shintaniDoubleSineGamma, barnesDoubleSineGamma,
      show (1 : ℂ) + τ - (z + 1) = τ - z by ring]
  exact hquot.trans ((faddeevS_numerator_eq_zero_iff z τ hτ).or
    (faddeevS_denominator_eq_zero_iff z τ hτ))
private lemma periodCone_im_mul_div_im_nonpos (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (τ : ℂ) :
    ((a : ℂ) + (b : ℂ) * τ).im * (((a : ℂ) + (b : ℂ) * τ) / τ).im ≤ 0 := by
  have him : ((a : ℂ) + (b : ℂ) * τ).im = b * τ.im := by
    simp [Complex.mul_im]
  have hdiv : (((a : ℂ) + (b : ℂ) * τ) / τ).im =
      -a * τ.im / Complex.normSq τ := by
    rw [Complex.div_im]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.add_re, Complex.ofReal_re, zero_mul, add_zero, Complex.mul_re]
    ring
  rw [him, hdiv]
  have hprod : b * τ.im * (-a * τ.im) ≤ 0 := by
    rw [show b * τ.im * (-a * τ.im) = -(a * b * τ.im ^ 2) by ring]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  simpa only [mul_div_assoc] using
    div_nonpos_of_nonpos_of_nonneg hprod (Complex.normSq_nonneg τ)
theorem faddeevS_numerator_ne_zero_of_same_sign (z τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (hsign : 0 < z.im * (z / τ).im) :
    barnesDoubleGammaInv (z + 1) 1 τ ≠ 0 := by
  intro hzero
  obtain ⟨a, b, hz⟩ := (faddeevS_numerator_eq_zero_iff z τ hτ).mp hzero
  let w : ℂ := (((a : ℝ) + 1 : ℝ) : ℂ) + (b : ℝ) * τ
  have hcone := periodCone_im_mul_div_im_nonpos
    ((a : ℝ) + 1) b (by positivity) (Nat.cast_nonneg b) τ
  have hw : w.im * (w / τ).im ≤ 0 := by simpa [w] using hcone
  have hneg : (-w).im * ((-w) / τ).im ≤ 0 := by
    calc
      _ = w.im * (w / τ).im := by rw [neg_div, Complex.neg_im, Complex.neg_im]; ring
      _ ≤ 0 := hw
  have hzw : z = -w := by rw [hz]; dsimp [w]; push_cast; ring
  exact (not_lt_of_ge (by simpa only [hzw] using hneg)) hsign
theorem faddeevS_denominator_ne_zero_of_same_sign (z τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (hsign : 0 < z.im * (z / τ).im) :
    barnesDoubleGammaInv (τ - z) 1 τ ≠ 0 := by
  intro hzero
  obtain ⟨a, b, hz⟩ := (faddeevS_denominator_eq_zero_iff z τ hτ).mp hzero
  have hcone := periodCone_im_mul_div_im_nonpos
    a ((b : ℝ) + 1) (Nat.cast_nonneg a) (by positivity) τ
  rw [hz] at hsign
  exact (not_lt_of_ge (by simpa only [Complex.ofReal_natCast, Complex.ofReal_add,
    Complex.ofReal_one] using hcone)) hsign
theorem faddeevS_denominator_ne_zero_of_pos_im (z τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (hz : 0 < z.im) (hdiv : 0 < (z / τ).im) :
    barnesDoubleGammaInv (τ - z) 1 τ ≠ 0 :=
  faddeevS_denominator_ne_zero_of_same_sign z τ hτ (mul_pos hz hdiv)
theorem faddeevS_numerator_ne_zero_of_neg_im (z τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (hz : z.im < 0) (hdiv : (z / τ).im < 0) :
    barnesDoubleGammaInv (z + 1) 1 τ ≠ 0 :=
  faddeevS_numerator_ne_zero_of_same_sign z τ hτ (mul_pos_of_neg_of_neg hz hdiv)
theorem faddeevS_denominator_ne_zero_of_neg_im (z τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (hz : z.im < 0) (hdiv : (z / τ).im < 0) :
    barnesDoubleGammaInv (τ - z) 1 τ ≠ 0 :=
  faddeevS_denominator_ne_zero_of_same_sign z τ hτ (mul_pos_of_neg_of_neg hz hdiv)
private lemma faddeevS_gamma_analytic (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun w => barnesDoubleGammaInv (w + 1) 1 τ) z ∧
      AnalyticAt ℂ (fun w => barnesDoubleGammaInv (τ - w) 1 τ) z := by
  have hbase := differentiable_barnesDoubleGammaInv τ hτ
  constructor
  · simpa only [Function.comp_def] using
      (hbase.analyticAt (z + 1)).comp (f := fun w : ℂ => w + 1) (by fun_prop)
  · have h := analyticAt_barnesDoubleGammaInv_reflect (z + 1) τ hτ
    convert h.comp (f := fun w : ℂ => w + 1) (by fun_prop) using 1
    ext w
    congr 1
    ring
private lemma faddeevS_order_eq_sub (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane) :
    meromorphicOrderAt (fun w => faddeevS w τ) z =
      meromorphicOrderAt (fun w => barnesDoubleGammaInv (w + 1) 1 τ) z -
        meromorphicOrderAt (fun w => barnesDoubleGammaInv (τ - w) 1 τ) z := by
  obtain ⟨hn, hd⟩ := faddeevS_gamma_analytic z τ hτ
  have he : AnalyticAt ℂ (fun w => Complex.exp (-faddeevSExpArg w τ)) z :=
    analyticAt_exp_neg_faddeevSExpArg z τ
  have heorder : meromorphicOrderAt
      (fun w => Complex.exp (-faddeevSExpArg w τ)) z = 0 := by
    rw [he.meromorphicOrderAt_eq, (he.analyticOrderAt_eq_zero).2 (Complex.exp_ne_zero _)]
    simp
  have hfun : (fun w => faddeevS w τ) =
      (fun w => barnesDoubleGammaInv (w + 1) 1 τ /
        barnesDoubleGammaInv (τ - w) 1 τ) *
        (fun w => Complex.exp (-faddeevSExpArg w τ)) := by
    funext w
    simp only [faddeevS, shintaniDoubleSineGamma, barnesDoubleSineGamma,
      Pi.mul_apply, show (1 : ℂ) + τ - (w + 1) = τ - w by ring]
  rw [hfun]
  change meromorphicOrderAt
    (((fun w => barnesDoubleGammaInv (w + 1) 1 τ) /
      (fun w => barnesDoubleGammaInv (τ - w) 1 τ)) *
      (fun w => Complex.exp (-faddeevSExpArg w τ))) z = _
  rw [meromorphicOrderAt_mul (hn.meromorphicAt.div hd.meromorphicAt)
    he.meromorphicAt, meromorphicOrderAt_div hn.meromorphicAt hd.meromorphicAt,
    heorder, add_zero]
private lemma faddeevS_numerator_lattice_iff (τ : ℝ) (hτ : 0 < τ)
    (hirr : Irrational τ) (k l : ℤ) :
    barnesDoubleGammaInv ((k : ℂ) * τ + l + 1) 1 τ = 0 ↔
      k ≤ 0 ∧ l < 0 := by
  rw [faddeevS_numerator_eq_zero_iff _ _ (Complex.ofReal_mem_slitPlane.mpr hτ)]
  constructor
  · rintro ⟨a, b, h⟩
    have heq : (k : ℂ) * τ + l =
        ((-(b : ℤ) : ℤ) : ℂ) * τ + ((-(a : ℤ) - 1 : ℤ) : ℂ) := by
      rw [h]
      push_cast
      ring
    have hcoords :=
      (intCast_add_intCast_mul_eq_iff_of_irrational τ hirr l k
        (-(a : ℤ) - 1) (-(b : ℤ))).mp (by simpa only [add_comm] using heq)
    obtain ⟨hl, hk⟩ := hcoords
    constructor <;> omega
  · rintro ⟨hk, hl⟩
    let a : ℕ := Int.toNat (-l - 1)
    let b : ℕ := Int.toNat (-k)
    refine ⟨a, b, ?_⟩
    have ha : (a : ℤ) = -l - 1 := Int.toNat_of_nonneg (by omega)
    have hb : (b : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have ha' : (a : ℂ) = -(l : ℂ) - 1 := by exact_mod_cast ha
    have hb' : (b : ℂ) = -(k : ℂ) := by exact_mod_cast hb
    rw [ha', hb']
    ring
private lemma faddeevS_denominator_lattice_iff (τ : ℝ) (hτ : 0 < τ)
    (hirr : Irrational τ) (k l : ℤ) :
    barnesDoubleGammaInv ((τ : ℂ) - ((k : ℂ) * τ + l)) 1 τ = 0 ↔
      0 < k ∧ 0 ≤ l := by
  rw [faddeevS_denominator_eq_zero_iff _ _ (Complex.ofReal_mem_slitPlane.mpr hτ)]
  constructor
  · rintro ⟨a, b, h⟩
    have heq : (k : ℂ) * τ + l =
        (((b : ℤ) + 1 : ℤ) : ℂ) * τ + (a : ℂ) := by
      rw [h]
      push_cast
      ring
    have hcoords :=
      (intCast_add_intCast_mul_eq_iff_of_irrational τ hirr l k
        (a : ℤ) ((b : ℤ) + 1)).mp (by simpa only [add_comm, Int.cast_natCast] using heq)
    obtain ⟨hl, hk⟩ := hcoords
    constructor <;> omega
  · rintro ⟨hk, hl⟩
    let a : ℕ := Int.toNat l
    let b : ℕ := Int.toNat (k - 1)
    refine ⟨a, b, ?_⟩
    have ha : (a : ℤ) = l := Int.toNat_of_nonneg hl
    have hb : (b : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    have ha' : (a : ℂ) = (l : ℂ) := by exact_mod_cast ha
    have hb' : (b : ℂ) = (k : ℂ) - 1 := by exact_mod_cast hb
    rw [ha', hb']
    ring
theorem meromorphicOrderAt_faddeevS_real_lattice (τ : ℝ) (hτ : 0 < τ)
    (hirr : Irrational τ) (k l : ℤ) :
    meromorphicOrderAt (fun w => faddeevS w τ) ((k : ℂ) * τ + l) =
      (((if k ≤ 0 then (1 : ℤ) else 0) -
        (if 0 ≤ l then 1 else 0) : ℤ) : WithTop ℤ) := by
  let z : ℂ := (k : ℂ) * τ + l
  have hslit : (τ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hτ
  have hn : meromorphicOrderAt (fun w => barnesDoubleGammaInv (w + 1) 1 τ) z =
      if barnesDoubleGammaInv (z + 1) 1 τ = 0 then 1 else 0 := by
    simpa only [Function.comp_def] using
      (meromorphicOrderAt_comp_of_deriv_ne_zero
        (f := fun w => barnesDoubleGammaInv w 1 τ)
        (g := fun w : ℂ => w + 1) (by fun_prop) (by simp)).trans
        (meromorphicOrderAt_barnesDoubleGammaInv (z + 1) τ hτ hirr)
  have hd : meromorphicOrderAt (fun w => barnesDoubleGammaInv (τ - w) 1 τ) z =
      if barnesDoubleGammaInv (τ - z) 1 τ = 0 then 1 else 0 := by
    simpa only [Function.comp_def] using
      (meromorphicOrderAt_comp_of_deriv_ne_zero
        (f := fun w => barnesDoubleGammaInv w 1 τ)
        (g := fun w : ℂ => τ - w) (by fun_prop) (by simp)).trans
        (meromorphicOrderAt_barnesDoubleGammaInv (τ - z) τ hτ hirr)
  rw [show (k : ℂ) * τ + l = z from rfl, faddeevS_order_eq_sub z τ hslit, hn, hd]
  simp only [z, (faddeevS_numerator_lattice_iff τ hτ hirr k l),
    (faddeevS_denominator_lattice_iff τ hτ hirr k l)]
  by_cases hk : k ≤ 0
  · by_cases hl : 0 ≤ l
    · simp [hk, hl, show ¬l < 0 by omega, show ¬0 < k by omega]
    · have hl' : l < 0 := by omega
      simp [hk, hl, hl', show ¬0 < k by omega]
  · have hk' : 0 < k := by omega
    by_cases hl : 0 ≤ l
    · simp [hk, hk', hl, show ¬l < 0 by omega]
    · have hl' : l < 0 := by omega
      simp [hk, hk', hl, hl']
theorem faddeevS_ne_zero_of_not_mem_lattice (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane)
    (hz : ¬ IsPeriodLatticePoint τ z) : faddeevS z τ ≠ 0 := by
  have hz' := (not_isPeriodLatticePoint_iff τ z).mp hz
  intro hzero
  rcases (faddeevS_eq_zero_iff z τ hτ).mp hzero with
    ⟨a, b, ha⟩ | ⟨a, b, ha⟩
  · apply hz' (-(a : ℤ) - 1) (-(b : ℤ))
    rw [ha]
    push_cast
    ring
  · apply hz' (a : ℤ) ((b : ℤ) + 1)
    rw [ha]
    push_cast
    ring
theorem faddeevS_denominator_ne_zero_of_not_mem_lattice (z τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (hz : ¬ IsPeriodLatticePoint τ z) :
    barnesDoubleGammaInv (τ - z) 1 τ ≠ 0 := by
  intro hzero
  exact (faddeevS_ne_zero_of_not_mem_lattice z τ hτ hz)
    ((faddeevS_eq_zero_iff z τ hτ).2
      (Or.inr ((faddeevS_denominator_eq_zero_iff z τ hτ).1 hzero)))
theorem analyticAt_faddeevS_of_not_mem_lattice (z τ : ℂ) (hτ : τ ∈ Complex.slitPlane)
    (hz : ¬ IsPeriodLatticePoint τ z) : AnalyticAt ℂ (fun w => faddeevS w τ) z := by
  exact analyticAt_faddeevS z τ hτ
    (faddeevS_denominator_ne_zero_of_not_mem_lattice z τ hτ hz)
theorem meromorphicOrderAt_faddeevS_eq_zero (z : ℂ) (τ : ℝ)
    (hτ : 0 < τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    meromorphicOrderAt (fun w => faddeevS w τ) z = 0 := by
  have hslit : (τ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hτ
  have hn := faddeevS_ne_zero_of_not_mem_lattice z τ hslit hz
  have han := analyticAt_faddeevS_of_not_mem_lattice z τ hslit hz
  rw [han.meromorphicOrderAt_eq, (han.analyticOrderAt_eq_zero).2 hn]
  simp
theorem faddeevS_denominator_ne_zero_of_im_ne_zero (z : ℂ) (τ : ℝ)
    (hτ : 0 < τ) (hz : z.im ≠ 0) :
    barnesDoubleGammaInv ((τ : ℂ) - z) 1 τ ≠ 0 := by
  exact faddeevS_denominator_ne_zero_of_not_mem_lattice z τ
    (Complex.ofReal_mem_slitPlane.mpr hτ)
    (not_isPeriodLatticePoint_of_im_ne_zero z τ hz)
theorem FaddeevSRegularPath.of_im_ne_zero {τ : ℝ} (hτ : 0 < τ)
    {r : ℤ} {arg : ℤ → ℂ}
    (h : ∀ j ∈ Set.uIcc (0 : ℤ) r, (arg j).im ≠ 0) :
    FaddeevSRegularPath τ r arg := by
  exact FaddeevSRegularPath.of_forall fun j hj =>
    faddeevS_denominator_ne_zero_of_im_ne_zero (arg j) τ hτ (h j hj)
private lemma eq_apply_zero_of_forall_Ico_step {X : Sort*} (f : ℤ → X) (n : ℤ) :
    (∀ j ∈ Set.Ico (min n 0) (max n 0), f (j + 1) = f j) → f n = f 0 := by
  intro hstep
  have hrel : Relation.ReflTransGen (fun i j : ℤ => f i = f j) n 0 :=
    reflTransGen_of_succ _
      (fun i hi => (hstep i (by rcases hi with ⟨hi0, hi1⟩; constructor <;> omega)).symm)
      (fun i hi => hstep i (by rcases hi with ⟨hi0, hi1⟩; constructor <;> omega))
  exact hrel.head_induction_on rfl (fun hab _ ih => hab.trans ih)
private lemma faddeevS_add_intCast_mul_qPochhammerFin_step (z τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (j : ℤ)
    (hden : barnesDoubleGammaInv (τ - (z + j) - 1) 1 τ ≠ 0)
    (hfactor : j < 0 → 1 - Complex.exp (2 * Real.pi * Complex.I *
      ((z + 1) / τ + (j : ℂ) * τ⁻¹)) ≠ 0) :
    faddeevS (z + (j + 1 : ℤ)) τ *
      qPochhammerFin (j + 1) ((z + 1) / τ) τ⁻¹ =
    faddeevS (z + j) τ * qPochhammerFin j ((z + 1) / τ) τ⁻¹ := by
  let x : ℂ := (z + 1) / τ
  let q : ℂ := τ⁻¹
  let F : ℂ := 1 - Complex.exp (2 * Real.pi * Complex.I * (x + j * q))
  have harg : x + (j : ℂ) * q = (z + j + 1) / τ := by
    dsimp [x, q]
    simp only [div_eq_mul_inv]
    ring
  have hrec : qPochhammerFin (j + 1) x q = qPochhammerFin j x q * F :=
    qPochhammerFin_add_one j x q (fun hj => by simpa [F, x, q] using hfactor hj)
  have hshift : faddeevS (z + j + 1) τ * F = faddeevS (z + j) τ := by
    dsimp [F]
    rw [harg]
    simpa only [add_assoc] using faddeevS_add_one (z + j) τ hτ hden
  change faddeevS (z + (j + 1 : ℤ)) τ * qPochhammerFin (j + 1) x q =
    faddeevS (z + j) τ * qPochhammerFin j x q
  rw [hrec]
  calc
    _ = (faddeevS (z + j + 1) τ * F) * qPochhammerFin j x q := by push_cast; ring_nf
    _ = faddeevS (z + j) τ * qPochhammerFin j x q := by rw [hshift]
theorem faddeevS_add_intCast_mul_qPochhammerFin_of_regular (z τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (n : ℤ)
    (hden : ∀ j ∈ Set.Ico (min n 0) (max n 0),
      barnesDoubleGammaInv (τ - (z + j) - 1) 1 τ ≠ 0)
    (hfactor : ∀ j ∈ Set.Ico (min n 0) (max n 0),
      j < 0 → 1 - Complex.exp (2 * Real.pi * Complex.I *
        ((z + 1) / τ + (j : ℂ) * τ⁻¹)) ≠ 0) :
    faddeevS (z + n) τ * qPochhammerFin n ((z + 1) / τ) τ⁻¹ = faddeevS z τ := by
  let f : ℤ → ℂ := fun j =>
    faddeevS (z + j) τ * qPochhammerFin j ((z + 1) / τ) τ⁻¹
  have hf : f n = f 0 := eq_apply_zero_of_forall_Ico_step f n fun j hj =>
    faddeevS_add_intCast_mul_qPochhammerFin_step z τ hτ j
      (hden j hj) (hfactor j hj)
  simpa [f, qPochhammerFin] using hf
theorem faddeevS_add_intCast_mul_qPochhammerFin_of_pos_im (z τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (hz : 0 < z.im) (n : ℤ)
    (hphase : ∀ j ∈ Set.Ico (min n 0) (max n 0),
      0 < ((z + 1) / τ + (j : ℂ) * τ⁻¹).im) :
    faddeevS (z + n) τ * qPochhammerFin n ((z + 1) / τ) τ⁻¹ = faddeevS z τ := by
  apply faddeevS_add_intCast_mul_qPochhammerFin_of_regular z τ hτ n
  · intro j hj
    have harg : (z + 1) / τ + (j : ℂ) * τ⁻¹ = (z + j + 1) / τ := by
      simp only [div_eq_mul_inv]
      ring
    have hzj : 0 < (z + j + 1).im := by simpa using hz
    have hdivj : 0 < ((z + j + 1) / τ).im := by rw [← harg]; exact hphase j hj
    simpa only [show τ - (z + j) - 1 = τ - (z + j + 1) by ring] using
      faddeevS_denominator_ne_zero_of_pos_im (z + j + 1) τ hτ hzj hdivj
  · intro j hj _hjneg
    exact one_sub_exp_two_pi_I_ne_zero_of_im_ne_zero (ne_of_gt (hphase j hj))
theorem faddeevS_add_intCast_mul_qPochhammerFin (z : ℂ) (τ : ℝ) (hτ : 0 < τ)
    (hz : z.im ≠ 0) (n : ℤ) :
    faddeevS (z + n) τ * qPochhammerFin n ((z + 1) / τ) (τ : ℂ)⁻¹ = faddeevS z τ := by
  apply faddeevS_add_intCast_mul_qPochhammerFin_of_regular z τ
    (Complex.ofReal_mem_slitPlane.mpr hτ) n
  · intro j _hj
    have him : (z + j + 1).im ≠ 0 := by simpa using hz
    simpa only [show (τ : ℂ) - (z + j) - 1 = (τ : ℂ) - (z + j + 1) by ring] using
      faddeevS_denominator_ne_zero_of_im_ne_zero (z + j + 1) τ hτ him
  · intro j _hj _hjneg
    apply one_sub_exp_two_pi_I_ne_zero_of_im_ne_zero
    have harg : (z + 1) / (τ : ℂ) + (j : ℂ) * (τ : ℂ)⁻¹ =
        (z + j + 1) / τ := by
      simp only [div_eq_mul_inv]
      ring
    rw [harg, Complex.div_ofReal_im]
    exact div_ne_zero (by simpa using hz) hτ.ne'
end SIC
end
end
