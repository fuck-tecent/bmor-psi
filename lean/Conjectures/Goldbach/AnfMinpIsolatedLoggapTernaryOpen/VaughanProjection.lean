import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.MinorArcProjection
import Conjectures.Goldbach.VinogradovPolylogMinorSaving

open Finset Filter
open scoped BigOperators ArithmeticFunction

namespace Goldbach.IsolatedLoggap.MinorArc

noncomputable section

def vaughanBudget (X P : ℕ) : ℝ :=
  16200 * Real.log X ^ 4 * (2 * (X : ℝ) / Real.sqrt P + (X : ℝ) ^ (4 / 5 : ℝ))

lemma vaughanBudget_nonneg (X P : ℕ) : 0 ≤ vaughanBudget X P := by
  unfold vaughanBudget
  positivity

private lemma approximationEnvelope_le {X P y d : ℕ} (hP : 0 < P) (hyX : y ≤ X)
    (hPd : P ≤ d) (hd : d ≤ X / P) :
    OAI.Problem337.Vaughan.approximationEnvelope y d ≤
      2 * (X : ℝ) / Real.sqrt P + (X : ℝ) ^ (4 / 5 : ℝ) := by
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hsP := Real.sqrt_pos.2 hPr
  have hx : (y : ℝ) ≤ X := Nat.cast_le.mpr hyX
  have hdX : (d : ℝ) * P ≤ X := by exact_mod_cast (Nat.le_div_iff_mul_le hP).mp hd
  have hfirst : (y : ℝ) / Real.sqrt d ≤ (X : ℝ) / Real.sqrt P := by
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg y) hsP
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hPd))).trans
        (div_le_div_of_nonneg_right hx hsP.le)
  have hsecond := Real.rpow_le_rpow (Nat.cast_nonneg y) hx (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have hthird : Real.sqrt ((y : ℝ) * d) ≤ (X : ℝ) / Real.sqrt P := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hPr.le, le_div_iff₀ hPr, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hdX (Nat.cast_nonneg y)).trans
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg X))
  unfold OAI.Problem337.Vaughan.approximationEnvelope
  rw [mul_div_assoc]
  linarith

private lemma trivial_prefix_le {X P y : ℕ} (hP : 0 < P) (hlog : 1 ≤ Real.log X)
    (hyX : y ≤ X) (hy : y ≤ X / P) (θ : ℝ) :
    ‖exponentialSum (Ioc 0 y) (fun n => (Λ n : ℂ)) θ‖ ≤ vaughanBudget X P := by
  have hPX : (y : ℝ) * P ≤ X := by exact_mod_cast (Nat.le_div_iff_mul_le hP).mp hy
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hPr : (0 : ℝ) < P := by positivity
  have hsP := Real.sqrt_pos.2 hPr
  have hsP_le : Real.sqrt (P : ℝ) ≤ P := by
    exact (Real.sqrt_le_iff).2 ⟨hPr.le, by nlinarith only [hP1, mul_nonneg hPr.le (sub_nonneg.mpr hP1)]⟩
  have hyP : (y : ℝ) ≤ (X : ℝ) / Real.sqrt P := by
    apply (le_div_iff₀ hsP).2
    exact (mul_le_mul_of_nonneg_left hsP_le (Nat.cast_nonneg y)).trans hPX
  have hlog4 : Real.log X ≤ Real.log X ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hlog (show 1 ≤ 4 by decide)
  unfold exponentialSum
  calc
    _ ≤ ∑ n ∈ Ioc 0 y, Real.log X := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro n hn
      obtain ⟨hn0, hny⟩ := mem_Ioc.mp hn
      rw [norm_mul, norm_phase, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hn0)
        (Nat.cast_le.mpr (hny.trans hyX)))
    _ = (y : ℝ) * Real.log X := by simp [Nat.card_Ioc, nsmul_eq_mul]
    _ ≤ ((X : ℝ) / Real.sqrt P) * Real.log X ^ 4 := by
      exact mul_le_mul hyP hlog4 (by linarith) (by positivity)
    _ ≤ vaughanBudget X P := by
      unfold vaughanBudget
      rw [mul_div_assoc]
      nlinarith only [mul_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log X) 4)
        (show 0 ≤ (X : ℝ) / Real.sqrt P by positivity),
        mul_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log X) 4)
        (show 0 ≤ (X : ℝ) ^ (4 / 5 : ℝ) by positivity)]

private lemma range_sum_eq_Ioc (f : ℕ → ℂ) (hf : f 0 = 0) (y : ℕ) :
    ∑ n ∈ range (y + 1), f n = ∑ n ∈ Ioc 0 y, f n := by
  rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le y), hf, zero_add]



theorem exists_vaughan_residue_prefix_threshold :
    ∃ X₀ : ℕ, 0 < X₀ ∧ ∀ (W P X y : ℕ) [NeZero W],
      0 < P → X₀ ≤ X / P → 1 ≤ Real.log X → y ≤ X →
      ∀ (b : ZMod W) (α : ℝ), (W : ℝ) * α ∉ majorArcs W P X →
      ‖restrictedSum b (range (y + 1)) (fun n => (Λ n : ℂ)) α‖ ≤ vaughanBudget X P := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound
  refine ⟨max 1 K, by omega, ?_⟩
  intro W P X y _ hP hcutoff hlog hyX b α hminor
  have hPX : P ≤ X := by
    by_contra! hPX
    rw [Nat.div_eq_of_lt hPX] at hcutoff
    omega
  apply norm_restrictedSum_le
  intro j
  let θ := α + (j.val : ℝ) / W
  have hsum : exponentialSum (range (y + 1)) (fun n => (Λ n : ℂ)) θ =
      exponentialSum (Ioc 0 y) (fun n => (Λ n : ℂ)) θ := by
    unfold exponentialSum
    apply range_sum_eq_Ioc
    simp
  change ‖exponentialSum (range (y + 1)) (fun n => (Λ n : ℂ)) θ‖ ≤ vaughanBudget X P
  rw [hsum]
  by_cases hy : y ≤ X / P
  · exact trivial_prefix_le hP hlog hyX hy θ
  · obtain ⟨s, hPs, hsX, hclose⟩ := shifted_minor_approximant (NeZero.pos W) hP hPX hminor j.val
    have hKy : K ≤ y := by omega
    have hc : IsCoprime s.num (s.den : ℤ) := Rat.isCoprime_num_den s
    rw [Rat.cast_def] at hclose
    have hv := hK y hKy θ s.num s.den s.pos hc hclose (hsX.trans (le_of_not_ge hy))
    change ‖exponentialSum (Ioc 0 y) (fun n => (Λ n : ℂ)) θ‖ ≤ vaughanBudget X P
    have hsum' : exponentialSum (Ioc 0 y) (fun n => (Λ n : ℂ)) θ =
        OAI.Problem337.Vaughan.weightedSum (Ioc 0 y)
          (fun n => OAI.Problem337.VaughanBilinear.phase (θ * n)) Λ := by
      simp only [exponentialSum, OAI.Problem337.Vaughan.weightedSum, phase,
        OAI.Problem337.VaughanBilinear.phase, Real.fourierChar_apply]
    rw [hsum']
    refine hv.trans ?_
    have hlog' : Real.log y ≤ Real.log X := Real.log_le_log
      (Nat.cast_pos.mpr (s.pos.trans_le (hsX.trans (le_of_not_ge hy)))) (Nat.cast_le.mpr hyX)
    have hmod := approximationEnvelope_le hP hyX hPs.le hsX
    unfold vaughanBudget
    refine mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_natCast_nonneg y) hlog' 4) (by norm_num))
      hmod (OAI.Problem337.Vaughan.approximationEnvelope_nonneg _ _ (by positivity)) (by positivity)


theorem exists_vaughan_sqrt_weight_threshold :
    ∃ X₀ : ℕ, 0 < X₀ ∧ ∀ (W P Z : ℕ) [NeZero W],
      0 < P → X₀ ≤ (2 * Z) / P → 1 ≤ Real.log (2 * Z : ℕ) → 0 < Z →
      ∀ (b : ZMod W) (α : ℝ), (W : ℝ) * α ∉ majorArcs W P (2 * Z) →
      ‖restrictedSum b (Icc 1 (2 * Z))
        (fun n => (Real.sqrt ((n : ℝ) / Z) : ℂ) * (Λ n : ℂ)) α‖ ≤
        2 * Real.sqrt 2 * vaughanBudget (2 * Z) P := by
  obtain ⟨X₀, hX₀, hprefix⟩ := exists_vaughan_residue_prefix_threshold
  refine ⟨X₀, hX₀, ?_⟩
  intro W P Z _ hP hcut hlog hZ b α hminor
  let w (n : ℕ) := Real.sqrt ((n : ℝ) / Z)
  let g (n : ℕ) := if (n : ZMod W) = b then (Λ n : ℂ) * phase (α * n) else 0
  have hw : Monotone w := by
    intro n m hnm
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnm) (Nat.cast_nonneg Z))
  have hw0 : 0 ≤ w 0 := Real.sqrt_nonneg _
  have hwZ : w (2 * Z) = Real.sqrt 2 := by
    unfold w
    push_cast
    rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hZ.ne')]
  have h := norm_weightedSum_le hw hw0 (vaughanBudget_nonneg _ _) (2 * Z)
    (fun y hy => hprefix W P (2 * Z) y hP hcut hlog hy b α hminor)
  rw [hwZ, range_sum_eq_Ioc (fun n => w n • g n) (by simp [g])] at h
  rw [show Icc 1 (2 * Z) = Ioc 0 (2 * Z) by ext n; simp only [mem_Icc, mem_Ioc]; omega]
  rw [← show (∑ n ∈ Ioc 0 (2 * Z), w n • g n) =
      restrictedSum b (Ioc 0 (2 * Z)) (fun n => (w n : ℂ) * (Λ n : ℂ)) α by
    unfold restrictedSum
    apply sum_congr rfl
    intro n _
    by_cases hn : (n : ZMod W) = b <;> simp [g, hn, Complex.real_smul, mul_assoc]]
  exact h

end

end Goldbach.IsolatedLoggap.MinorArc
