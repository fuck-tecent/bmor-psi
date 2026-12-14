import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part012Lists
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part063HomogeneousEvaluation
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part087Construction
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part090Recovery

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.GlobalSavings
section

/-!
# Global savings

Deduces cheap probes, given a match and a winning tuple, for
height high enough by a margin depending on the given plan.
See Main, One local estimate at all places.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open NumberField Real OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α]

lemma retained_lower {T J : ℕ} (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E)
    (b : β) (e : τ) :
    T * ((1 / (card α : ℝ) - 2 / E) * F.mass b e - 1 / card α) ≤
      F.retained T J b e := by
  rcases (F.mass b e).eq_zero_or_pos with hz | hp
  · rw [hz, Nat.cast_zero, mul_zero]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (by positivity))) (by positivity)
  have hJ' := hJ.trans (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hp))
  have hr : (F.quota T b e : ℝ) ≤ F.retained T J b e + 3 * J := by
    exact_mod_cast show F.quota T b e ≤ F.retained T J b e + 3 * J from by
      rw [retained, quota']; omega
  have hq : (T : ℝ) * (((F.mass b e : ℝ) - 1) / card α - F.mass b e / E) ≤
      F.quota T b e + (1 : ℝ) :=
    (Nat.lt_floor_add_one _).le
  linear_combination hJ' + hr + hq

variable [Fintype γ] {K : Type} [Field K] [NumberField K] {a : γ → K}

lemma split_mass (b : β) {v : Place K} {D}
    (hD : Splits E F.mult a v D) :
    ∑ e, F.mass b e * D e = ∑ i, lam a v (idx b i) := by
  simp only [mass, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [hD.split]

lemma recovery_lower {T J : ℕ} (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E)
    (b : β) {v : Place K} {D} (hD : Splits E F.mult a v D) :
    T * ((1 / (card α : ℝ) - 2 / E) * (∑ i, lam a v (idx b i)) -
      (1 / (card α : ℝ)) * (localRad a v + (1 / (E : ℝ)) * ∑ j, lam a v j)) ≤
      ∑ e, F.retained T J b e * D e := by
  rw [one_div (E : ℝ), ← div_eq_inv_mul, ← F.split_mass b hD]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hD.budget (by positivity)))
    (by positivity)) ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_assoc _ (F.mass b e : ℝ), ← sub_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (F.retained_lower hJ b e) (hD.nonneg e)

private lemma net {n q e H R X : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (he : 0 < e) (hH : 0 ≤ H)
    (win : (n + 100 * n ^ 2 * q / e) * H + R ≤ X)
    (crude : X ≤ n * q * H) :
    (1 + 6 / e) * H -
      ((1 / n - 2 / e) * X - (1 / n) * (R + (1 / e) * (q * H))) ≤
    -(1 / e) * H := by
  have hn' : 0 < n := by linarith
  have h1 : n ≤ n ^ 2 * q :=
    (le_self_pow₀ hn two_ne_zero).trans (le_mul_of_one_le_right (by positivity) hq)
  have h2 : q ≤ n ^ 2 * q :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
  have h : 7 * n + q ≤ 98 * n ^ 2 * q := by linarith
  field_simp at win ⊢
  linear_combination win + 2 * n * crude + H * h

variable [Nonempty α] [Nonempty γ] [DecidableEq β] {F}
    {z : σ → 𝓞 K}

lemma saving {T J : ℕ} (hp : F.Paid (projectiveHeight a))
    (ha : ∀ j, a j ≠ 0) (hw : Win idx E a)
    (hm : F.Matches a (projectiveHeight a) z)
    (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E) :
    F.HasSavings T J (projectiveHeight a) z := by
  have hE : (4 : ℝ) ≤ E := by exact_mod_cast hp.emin
  constructor
  · intro b v i m
    obtain ⟨D, hD, h⟩ := Recovery.bound hp hm T J v
    have h0 : 0 ≤ ∑ e, F.retained T J b e * D e :=
      Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hD.nonneg e)
    refine (h b i m).trans (exp_le_exp.mpr ((sub_le_self _ h0).trans (arch_mono _ ?_)))
    rw [mul_left_comm 3]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hp.height) (by positivity)
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    linarith
  · obtain ⟨sel, hw⟩ := hw
    have hr : HasMean (localRad a) (radical a) :=
      ⟨localRad_fin ha, (radical_eq_mean a).symm⟩
    have hx := (light_sum_lam a (fun v => idx (sel v))).hasMean
    have hmean :=
      (hasMean_arch (T * ((1 + 6 / (E : ℝ)) * projectiveHeight a))).sub
        (((hx.const_mul (1 / (card α : ℝ) - 2 / E)).sub
          ((hr.add ((hasMean_sum_lam a).const_mul (1 / E))).const_mul (1 / card α))).const_mul T)
    refine ⟨_, hmean.light, hmean.eq.trans_le ?_, fun v => ⟨sel v, fun i m => ?_⟩⟩
    · rw [← mul_sub, mul_left_comm (-_)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact net (Nat.one_le_cast.mpr Fintype.card_pos)
        (Nat.one_le_cast.mpr Fintype.card_pos) (by linarith) hp.height hw.le
        (mean_sum_lam_le ha (fun v => idx (sel v)))
    · obtain ⟨D, hD, h⟩ := Recovery.bound hp hm T J v
      exact (h _ i m).trans (exp_le_exp.mpr
        (sub_le_sub le_rfl (F.recovery_lower hJ _ hD)))

open Filter in
lemma eventually_cheap (hp : F.Paid (projectiveHeight a))
    (ha : ∀ j, a j ≠ 0) (hw : Win idx E a)
    (hm : F.Matches a (projectiveHeight a) z)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / (10 * E : ℝ)) :
    ∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ (projectiveHeight a) z := by
  filter_upwards [eventually_ge_atTop (2 * E)] with T hT
  apply saving hp ha hw hm
  have hE : 0 < (E : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hp.emin
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hρ' (by positivity)))
    (by positivity))) ?_
  have : (2 : ℝ) * E ≤ T := by exact_mod_cast hT
  field_simp
  linarith

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.SavingsBound
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open Filter
open OAI.NumberTheory.Transcendence.Arith Gauge
open Encode

theorem savingsBound : SavingsBound := by
  intro α β γ _ _ _ _ _ idx E ρ hE hρ hρ'
  classical
  have hn : 0 < card α := Fintype.card_pos
  have hE' : 0 < E := by omega
  let τ := Factors γ E
  filter_upwards [eventually_ge_atTop E, eventually_ge_atTop ((E + 1) * (card τ * E))]
    with k hk hroom
  have hk' := hE'.trans_le hk
  let plans := Set.range (make (k := k) idx (powers_le hE'))
  have hfin : plans.Finite := Set.finite_range _
  obtain ⟨C, hC⟩ := ((hfin.image toll).insert
    ((E : ℝ) * card (Pattern γ E) + 1)).bddAbove
  have hC' : (E : ℝ) * card (Pattern γ E) + 1 ≤ C := hC (Set.mem_insert ..)
  have hC1 : 1 ≤ C := (le_add_of_nonneg_left (by positivity)).trans hC'
  refine ⟨τ, Axis τ k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    plans, hfin, (E : ℝ) * k * C, ?_⟩
  intro K _ _ a hhigh ha hw
  have hΔ : 1 ≤ fieldLoss K := by linarith [fieldLoss_ge K]
  have hslack : C * fieldLoss K ≤ slack E k (projectiveHeight a) :=
    le_slack hE' hk' (by rwa [← mul_assoc])
  have hH : 0 < projectiveHeight a := lt_of_lt_of_le (by positivity) hhigh
  obtain ⟨A⟩ := Encode.factor ha hE' hC'
  obtain ⟨F, hF, z, hz, hm⟩ := digits idx A (powers_le hE') (powers_pos hE')
    hE' hk' hroom hH rfl hC1 hslack
  have htoll : F.toll ≤ C := hC (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hF))
  have hp : F.Paid (projectiveHeight a) :=
    ⟨by omega, hk, hH.le,
      htoll.trans ((le_mul_of_one_le_right (by positivity) hΔ).trans hslack)⟩
  refine ⟨F, hF, z, hz, ?_, eventually_cheap hp ha hw hm hρ hρ'⟩
  exact fun i v => (hm.small i v).trans (Real.exp_le_exp.mpr (pad_small hH.le (by omega)))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

end
