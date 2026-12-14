import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace EpsExceptionalProductKernelTransferAux

private lemma integral_prod_weight_le
    (μ : MeasureTheory.Measure (ℤ × ℤ)) [MeasureTheory.IsProbabilityMeasure μ]
    (P S R : ℝ) (W : ℤ → ℝ) (k : ℤ × ℤ)
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hR : 1 ≤ R)
    (hW : ∀ j, 0 ≤ W j ∧ W j ≤ 1 / R) (hWsum : Summable W) (hWle : (∑' j : ℤ, W j) ≤ S)
    (hμ : ∀ x : ℤ × ℤ, μ.real {x} ≤ P) :
    ‖MeasureTheory.integral μ
      (fun x : ℤ × ℤ => ((W (x.1 - k.1) * W (x.2 - k.2) : ℝ) : ℂ))‖ ≤ P * S ^ 2 := by
  let f : ℤ × ℤ → ℝ := fun x => W (x.1 - k.1) * W (x.2 - k.2)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x =>
    mul_nonneg (hW (x.1 - k.1)).1 (hW (x.2 - k.2)).1
  have hf_le : ∀ x, f x ≤ 1 / R ^ 2 := by
    intro x
    have h1 := (hW (x.1 - k.1)).2
    have h2 := (hW (x.2 - k.2)).2
    have h10 := (hW (x.1 - k.1)).1
    have hR0 : 0 ≤ 1 / R := by positivity
    calc
      W (x.1 - k.1) * W (x.2 - k.2) ≤ (1 / R) * (1 / R) := mul_le_mul h1 h2 (hW _).1 hR0
      _ = 1 / R ^ 2 := by ring
  have hnorm_le :
      ‖MeasureTheory.integral μ (fun x => (f x : ℂ))‖ ≤ MeasureTheory.integral μ f := by
    calc
      ‖MeasureTheory.integral μ (fun x => (f x : ℂ))‖
          ≤ MeasureTheory.integral μ (fun x => ‖(f x : ℂ)‖) :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ = MeasureTheory.integral μ f := by
            congr 1
            ext x
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
  have hW1 : Summable (fun a : ℤ => W (a - k.1)) :=
    hWsum.comp_injective (Equiv.subRight k.1).injective
  have hW2 : Summable (fun b : ℤ => W (b - k.2)) :=
    hWsum.comp_injective (Equiv.subRight k.2).injective
  have hW1_eq : (∑' a : ℤ, W (a - k.1)) = ∑' j : ℤ, W j :=
    Equiv.tsum_eq (Equiv.subRight k.1) W
  have hW2_eq : (∑' b : ℤ, W (b - k.2)) = ∑' j : ℤ, W j :=
    Equiv.tsum_eq (Equiv.subRight k.2) W
  have hf_sum : Summable f :=
    hW1.mul_of_nonneg hW2 (fun a => (hW (a - k.1)).1) (fun b => (hW (b - k.2)).1)
  have hf_tsum : (∑' x : ℤ × ℤ, f x) = (∑' j : ℤ, W j) ^ 2 := by
    have hprod : (∑' x : ℤ × ℤ, W (x.1 - k.1) * W (x.2 - k.2)) =
        (∑' a : ℤ, W (a - k.1)) * (∑' b : ℤ, W (b - k.2)) := by
      rw [Summable.tsum_prod' hf_sum (fun a => hW2.mul_left (W (a - k.1)))]
      simp only [f]
      simp_rw [tsum_mul_left]
      rw [tsum_mul_right]
    rw [hprod, hW1_eq, hW2_eq, sq]
  have hsum_le : (∑' x : ℤ × ℤ, f x) ≤ S ^ 2 := by
    rw [hf_tsum]
    have h0 : 0 ≤ ∑' j : ℤ, W j := tsum_nonneg (fun j => (hW j).1)
    nlinarith
  have hlint :
      (∫⁻ x : ℤ × ℤ, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (P * S ^ 2) := by
    rw [MeasureTheory.lintegral_countable']
    have hterm : ∀ x : ℤ × ℤ, ENNReal.ofReal (f x) * μ {x} ≤
        ENNReal.ofReal P * ENNReal.ofReal (f x) := by
      intro x
      have hfin : μ {x} ≠ ⊤ := MeasureTheory.measure_ne_top μ {x}
      have hμx : μ {x} ≤ ENNReal.ofReal P := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal (hμ x)
      rw [mul_comm]
      gcongr
    calc
      (∑' x : ℤ × ℤ, ENNReal.ofReal (f x) * μ {x})
          ≤ ∑' x : ℤ × ℤ, ENNReal.ofReal P * ENNReal.ofReal (f x) :=
            tsum_le_tsum hterm
      _ = ENNReal.ofReal P * ∑' x : ℤ × ℤ, ENNReal.ofReal (f x) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal P * ENNReal.ofReal (∑' x : ℤ × ℤ, f x) := by
            rw [ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_sum]
      _ = ENNReal.ofReal (P * ∑' x : ℤ × ℤ, f x) := by
            rw [ENNReal.ofReal_mul hP]
      _ ≤ ENNReal.ofReal (P * S ^ 2) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_le hP)
  have hmeas : MeasureTheory.AEStronglyMeasurable f μ :=
    (Measurable.of_discrete).aestronglyMeasurable
  have hint_le : MeasureTheory.integral μ f ≤ P * S ^ 2 := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hf_nonneg) hmeas]
    have hne : ENNReal.ofReal (P * S ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc
      (∫⁻ x : ℤ × ℤ, ENNReal.ofReal (f x) ∂μ).toReal
          ≤ (ENNReal.ofReal (P * S ^ 2)).toReal := ENNReal.toReal_mono hne hlint
      _ = P * S ^ 2 := ENNReal.toReal_ofReal (mul_nonneg hP (sq_nonneg S))
  exact hnorm_le.trans hint_le

end EpsExceptionalProductKernelTransferAux

theorem Conjectures.Erdos.EpsExceptionalProductKernelTransfer : (by
  classical
  exact ∀ (I : Finset ℕ) (A Z : ℕ → ℤ × ℤ)
    (μ : MeasureTheory.Measure (ℤ × ℤ)), MeasureTheory.IsProbabilityMeasure μ →
    ∀ (σ R d ε δ P S a b : ℝ) (K : ℤ → ℂ) (W : ℤ → ℝ),
    0 ≤ σ → 1 ≤ R → 0 ≤ d → d ≤ R →
    0 ≤ ε → 0 ≤ δ → 0 ≤ P → 0 ≤ S → 0 ≤ a → 0 ≤ b →
    (∀ j, 0 ≤ W j ∧ W j ≤ 1 / R) → Summable W → (∑' j : ℤ, W j) ≤ S →
    (∀ j, ‖K j‖ ≤ a * W j) →
    (∀ j e : ℤ, |(e : ℝ)| ≤ R →
      ‖K (j + e) - K j‖ ≤ b * (|(e : ℝ)| / R) * W j) →
    (∀ x : ℤ × ℤ, μ.real {x} ≤ P) →
    (∀ (G : ℤ × ℤ → ℂ) (B : ℝ), 0 ≤ B → (∀ x, ‖G x‖ ≤ B) →
      ‖(σ : ℂ) * Finset.sum I (fun n => G (A n)) -
        MeasureTheory.integral μ G‖ ≤ ε * B) →
    σ * ((I.filter (fun n =>
      d < |(((Z n).1 - (A n).1 : ℤ) : ℝ)| ∨
      d < |(((Z n).2 - (A n).2 : ℤ) : ℝ)|)).card : ℝ) ≤ δ →
    ∀ k : ℤ × ℤ,
      let F : ℤ × ℤ → ℂ := fun x => K (x.1 - k.1) * K (x.2 - k.2)
      ‖(σ : ℂ) * Finset.sum I (fun n => F (Z n)) -
        MeasureTheory.integral μ F‖ ≤
        b * (2 * a + b) * (d / R) * (P * S ^ 2 + ε / R ^ 2) +
        (a ^ 2 / R ^ 2) * (2 * δ + ε)) := by
  classical
  intro I A Z μ hμprob σ R d ε δ P S a b K W
    hσ hR hd hdR hε hδ hP hS ha hb hW hWsum hWle hK hKlip hμatom htrans hbad k
  dsimp only
  let F : ℤ × ℤ → ℂ := fun x => K (x.1 - k.1) * K (x.2 - k.2)
  have hRpos : 0 < R := by linarith
  have hK_unif : ∀ j : ℤ, ‖K j‖ ≤ a / R := by
    intro j
    calc
      ‖K j‖ ≤ a * W j := hK j
      _ ≤ a * (1 / R) := mul_le_mul_of_nonneg_left (hW j).2 ha
      _ = a / R := by ring
  have hF_unif : ∀ x : ℤ × ℤ, ‖F x‖ ≤ a ^ 2 / R ^ 2 := by
    intro x
    simp only [F, norm_mul]
    calc
      ‖K (x.1 - k.1)‖ * ‖K (x.2 - k.2)‖ ≤ (a / R) * (a / R) :=
        mul_le_mul (hK_unif _) (hK_unif _) (norm_nonneg _) (div_nonneg ha (le_of_lt hRpos))
      _ = a ^ 2 / R ^ 2 := by ring
  have hterm2 :
      ‖(σ : ℂ) * Finset.sum I (fun n => F (A n)) - MeasureTheory.integral μ F‖ ≤
        ε * (a ^ 2 / R ^ 2) :=
    htrans F (a ^ 2 / R ^ 2) (by positivity) hF_unif
  let badPred : ℕ → Prop := fun n =>
    d < |(((Z n).1 - (A n).1 : ℤ) : ℝ)| ∨ d < |(((Z n).2 - (A n).2 : ℤ) : ℝ)|
  let I_bad := I.filter badPred
  let I_good := I.filter (fun n => ¬ badPred n)
  have hsplit :
      Finset.sum I (fun n => F (Z n) - F (A n)) =
        Finset.sum I_bad (fun n => F (Z n) - F (A n)) +
          Finset.sum I_good (fun n => F (Z n) - F (A n)) := by
    exact (Finset.sum_filter_add_sum_filter_not I badPred (fun n => F (Z n) - F (A n))).symm
  have hbad_bound :
      ‖(σ : ℂ) * Finset.sum I_bad (fun n => F (Z n) - F (A n))‖ ≤
        (a ^ 2 / R ^ 2) * (2 * δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ]
    have hsum_bad :
        ‖Finset.sum I_bad (fun n => F (Z n) - F (A n))‖ ≤
          (I_bad.card : ℝ) * (2 * (a ^ 2 / R ^ 2)) := by
      calc
        ‖Finset.sum I_bad (fun n => F (Z n) - F (A n))‖
            ≤ Finset.sum I_bad (fun n => ‖F (Z n) - F (A n)‖) := norm_sum_le _ _
        _ ≤ Finset.sum I_bad (fun _ => 2 * (a ^ 2 / R ^ 2)) := by
              apply Finset.sum_le_sum
              intro n _
              have h1 := hF_unif (Z n)
              have h2 := hF_unif (A n)
              have htri := norm_sub_le (F (Z n)) (F (A n))
              linarith
        _ = (I_bad.card : ℝ) * (2 * (a ^ 2 / R ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hmul :
        σ * ‖Finset.sum I_bad (fun n => F (Z n) - F (A n))‖ ≤
          (σ * (I_bad.card : ℝ)) * (2 * (a ^ 2 / R ^ 2)) := by
      calc
        σ * ‖Finset.sum I_bad (fun n => F (Z n) - F (A n))‖
            ≤ σ * ((I_bad.card : ℝ) * (2 * (a ^ 2 / R ^ 2))) :=
              mul_le_mul_of_nonneg_left hsum_bad hσ
        _ = (σ * (I_bad.card : ℝ)) * (2 * (a ^ 2 / R ^ 2)) := by ring
    have h2a : 0 ≤ 2 * (a ^ 2 / R ^ 2) := by positivity
    have hmul2 :
        (σ * (I_bad.card : ℝ)) * (2 * (a ^ 2 / R ^ 2)) ≤ δ * (2 * (a ^ 2 / R ^ 2)) :=
      mul_le_mul_of_nonneg_right hbad h2a
    linarith
  have hgood_pt :
      ∀ n ∈ I_good,
        ‖F (Z n) - F (A n)‖ ≤
          b * (2 * a + b) * (d / R) * (W ((A n).1 - k.1) * W ((A n).2 - k.2)) := by
    intro n hn
    have hnotbad : ¬ badPred n := (Finset.mem_filter.mp hn).2
    have he1 : |(((Z n).1 - (A n).1 : ℤ) : ℝ)| ≤ d := by
      by_contra hgt
      exact hnotbad (Or.inl (lt_of_not_ge hgt))
    have he2 : |(((Z n).2 - (A n).2 : ℤ) : ℝ)| ≤ d := by
      by_contra hgt
      exact hnotbad (Or.inr (lt_of_not_ge hgt))
    set j1 : ℤ := (A n).1 - k.1
    set j2 : ℤ := (A n).2 - k.2
    set e1 : ℤ := (Z n).1 - (A n).1
    set e2 : ℤ := (Z n).2 - (A n).2
    have hz1 : (Z n).1 - k.1 = j1 + e1 := by simp [j1, e1]
    have hz2 : (Z n).2 - k.2 = j2 + e2 := by simp [j2, e2]
    have hdiff :
        F (Z n) - F (A n) =
          (K (j1 + e1) - K j1) * K j2 +
            K j1 * (K (j2 + e2) - K j2) +
            (K (j1 + e1) - K j1) * (K (j2 + e2) - K j2) := by
      simp only [F, hz1, hz2]
      ring
    have hd1 : ‖K (j1 + e1) - K j1‖ ≤ b * (d / R) * W j1 := by
      have hl := hKlip j1 e1 (he1.trans hdR)
      have hdiv : |(e1 : ℝ)| / R ≤ d / R := div_le_div_of_nonneg_right he1 (le_of_lt hRpos)
      have h1 : b * (|(e1 : ℝ)| / R) * W j1 ≤ b * (d / R) * W j1 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hb) (hW j1).1
      exact hl.trans h1
    have hd2 : ‖K (j2 + e2) - K j2‖ ≤ b * (d / R) * W j2 := by
      have hl := hKlip j2 e2 (he2.trans hdR)
      have hdiv : |(e2 : ℝ)| / R ≤ d / R := div_le_div_of_nonneg_right he2 (le_of_lt hRpos)
      have h1 : b * (|(e2 : ℝ)| / R) * W j2 ≤ b * (d / R) * W j2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hb) (hW j2).1
      exact hl.trans h1
    have hk1 := hK j1
    have hk2 := hK j2
    have hW10 := (hW j1).1
    have hW20 := (hW j2).1
    have hdR_le1 : d / R ≤ 1 := (div_le_one hRpos).mpr hdR
    have hdR_nonneg : 0 ≤ d / R := div_nonneg hd (le_of_lt hRpos)
    have h1 : ‖(K (j1 + e1) - K j1) * K j2‖ ≤ b * a * (d / R) * (W j1 * W j2) := by
      rw [norm_mul]
      calc
        ‖K (j1 + e1) - K j1‖ * ‖K j2‖ ≤ (b * (d / R) * W j1) * (a * W j2) :=
          mul_le_mul hd1 hk2 (norm_nonneg _) (by positivity)
        _ = b * a * (d / R) * (W j1 * W j2) := by ring
    have h2 : ‖K j1 * (K (j2 + e2) - K j2)‖ ≤ a * b * (d / R) * (W j1 * W j2) := by
      rw [norm_mul]
      calc
        ‖K j1‖ * ‖K (j2 + e2) - K j2‖ ≤ (a * W j1) * (b * (d / R) * W j2) :=
          mul_le_mul hk1 hd2 (norm_nonneg _) (by positivity)
        _ = a * b * (d / R) * (W j1 * W j2) := by ring
    have h3 : ‖(K (j1 + e1) - K j1) * (K (j2 + e2) - K j2)‖ ≤
        b * b * (d / R) * (W j1 * W j2) := by
      rw [norm_mul]
      have hsq : (d / R) * (d / R) ≤ d / R := by nlinarith
      calc
        ‖K (j1 + e1) - K j1‖ * ‖K (j2 + e2) - K j2‖
            ≤ (b * (d / R) * W j1) * (b * (d / R) * W j2) :=
              mul_le_mul hd1 hd2 (norm_nonneg _) (by positivity)
        _ = b * b * ((d / R) * (d / R)) * (W j1 * W j2) := by ring
        _ ≤ b * b * (d / R) * (W j1 * W j2) := by
              have hbbw : 0 ≤ b * b * (W j1 * W j2) := by positivity
              nlinarith
    rw [hdiff]
    have htri1 := norm_add_le
      ((K (j1 + e1) - K j1) * K j2 + K j1 * (K (j2 + e2) - K j2))
      ((K (j1 + e1) - K j1) * (K (j2 + e2) - K j2))
    have htri2 := norm_add_le
      ((K (j1 + e1) - K j1) * K j2)
      (K j1 * (K (j2 + e2) - K j2))
    linarith
  let H : ℤ × ℤ → ℂ := fun x => ((W (x.1 - k.1) * W (x.2 - k.2) : ℝ) : ℂ)
  have hH_unif : ∀ x : ℤ × ℤ, ‖H x‖ ≤ 1 / R ^ 2 := by
    intro x
    simp only [H, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hW _).1 (hW _).1)]
    calc
      W (x.1 - k.1) * W (x.2 - k.2) ≤ (1 / R) * (1 / R) :=
        mul_le_mul (hW _).2 (hW _).2 (hW _).1 (by positivity)
      _ = 1 / R ^ 2 := by ring
  have hH_trans :
      ‖(σ : ℂ) * Finset.sum I (fun n => H (A n)) - MeasureTheory.integral μ H‖ ≤
        ε * (1 / R ^ 2) :=
    htrans H (1 / R ^ 2) (by positivity) hH_unif
  have hH_int : ‖MeasureTheory.integral μ H‖ ≤ P * S ^ 2 :=
    EpsExceptionalProductKernelTransferAux.integral_prod_weight_le
      μ P S R W k hP hS hR hW hWsum hWle hμatom
  have hW_emp :
      σ * Finset.sum I (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2)) ≤
        P * S ^ 2 + ε / R ^ 2 := by
    have hreal :
        (σ : ℂ) * Finset.sum I (fun n => H (A n)) =
          ((σ * Finset.sum I (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2)) : ℝ) : ℂ) := by
      simp only [H]
      push_cast
      rfl
    have hnonneg : 0 ≤ σ * Finset.sum I (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2)) :=
      mul_nonneg hσ (Finset.sum_nonneg (fun n _ => mul_nonneg (hW _).1 (hW _).1))
    have hnorm_eq :
        ‖(σ : ℂ) * Finset.sum I (fun n => H (A n))‖ =
          σ * Finset.sum I (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2)) := by
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have htri :
        ‖(σ : ℂ) * Finset.sum I (fun n => H (A n))‖ ≤
          ‖(σ : ℂ) * Finset.sum I (fun n => H (A n)) - MeasureTheory.integral μ H‖ +
            ‖MeasureTheory.integral μ H‖ := by
      simpa [sub_add_cancel] using
        norm_add_le ((σ : ℂ) * Finset.sum I (fun n => H (A n)) - MeasureTheory.integral μ H)
          (MeasureTheory.integral μ H)
    have hdiv : ε * (1 / R ^ 2) = ε / R ^ 2 := by ring
    linarith
  have hgood_bound :
      ‖(σ : ℂ) * Finset.sum I_good (fun n => F (Z n) - F (A n))‖ ≤
        b * (2 * a + b) * (d / R) * (P * S ^ 2 + ε / R ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ]
    have hsum1 :
        ‖Finset.sum I_good (fun n => F (Z n) - F (A n))‖ ≤
          b * (2 * a + b) * (d / R) *
            Finset.sum I_good (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2)) := by
      calc
        ‖Finset.sum I_good (fun n => F (Z n) - F (A n))‖
            ≤ Finset.sum I_good (fun n => ‖F (Z n) - F (A n)‖) := norm_sum_le _ _
        _ ≤ Finset.sum I_good (fun n =>
              b * (2 * a + b) * (d / R) * (W ((A n).1 - k.1) * W ((A n).2 - k.2))) :=
              Finset.sum_le_sum hgood_pt
        _ = b * (2 * a + b) * (d / R) *
              Finset.sum I_good (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2)) := by
              rw [Finset.mul_sum]
    have hsub :
        Finset.sum I_good (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2)) ≤
          Finset.sum I (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro n _ _
        exact mul_nonneg (hW _).1 (hW _).1
    have hc_nonneg : 0 ≤ b * (2 * a + b) * (d / R) := by positivity
    calc
      σ * ‖Finset.sum I_good (fun n => F (Z n) - F (A n))‖
          ≤ σ * (b * (2 * a + b) * (d / R) *
              Finset.sum I_good (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2))) :=
            mul_le_mul_of_nonneg_left hsum1 hσ
      _ = b * (2 * a + b) * (d / R) *
            (σ * Finset.sum I_good (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2))) := by ring
      _ ≤ b * (2 * a + b) * (d / R) *
            (σ * Finset.sum I (fun n => W ((A n).1 - k.1) * W ((A n).2 - k.2))) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub hσ) hc_nonneg
      _ ≤ b * (2 * a + b) * (d / R) * (P * S ^ 2 + ε / R ^ 2) :=
            mul_le_mul_of_nonneg_left hW_emp hc_nonneg
  have hdecomp :
      (σ : ℂ) * Finset.sum I (fun n => F (Z n)) - MeasureTheory.integral μ F =
        (σ : ℂ) * Finset.sum I_bad (fun n => F (Z n) - F (A n)) +
          (σ : ℂ) * Finset.sum I_good (fun n => F (Z n) - F (A n)) +
          ((σ : ℂ) * Finset.sum I (fun n => F (A n)) - MeasureTheory.integral μ F) := by
    have hsubsum :
        Finset.sum I (fun n => F (Z n)) - Finset.sum I (fun n => F (A n)) =
          Finset.sum I (fun n => F (Z n) - F (A n)) := by
      rw [Finset.sum_sub_distrib]
    rw [← mul_add, ← hsplit, ← hsubsum]
    ring
  rw [hdecomp]
  have htri1 := norm_add_le
    ((σ : ℂ) * Finset.sum I_bad (fun n => F (Z n) - F (A n)) +
      (σ : ℂ) * Finset.sum I_good (fun n => F (Z n) - F (A n)))
    ((σ : ℂ) * Finset.sum I (fun n => F (A n)) - MeasureTheory.integral μ F)
  have htri2 := norm_add_le
    ((σ : ℂ) * Finset.sum I_bad (fun n => F (Z n) - F (A n)))
    ((σ : ℂ) * Finset.sum I_good (fun n => F (Z n) - F (A n)))
  linarith
