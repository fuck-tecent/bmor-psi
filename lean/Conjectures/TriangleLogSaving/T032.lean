import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Real

private def slot (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat + 1

private lemma slot_injective : Function.Injective slot := by
  intro a b h
  unfold slot at h
  split_ifs at h <;> omega

private lemma slot_size (z : ℤ) : (slot z : ℝ) + 2 ≤ 2 * (|(z : ℝ)| + 3) := by
  have h : (slot z : ℤ) + 2 ≤ 2 * (|z| + 3) := by
    unfold slot
    rw [abs_eq_max_neg]
    split <;> omega
  exact_mod_cast h

private lemma log_half {u : ℝ} (hu : 2 ≤ u) : 1 / 2 ≤ log u := by
  refine le_trans ?_ (log_le_log (by norm_num : (0 : ℝ) < 2) hu)
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

set_option maxHeartbeats 600000 in
private lemma exponent_bound {A K s t B : ℝ} (ha : 1 ≤ A) (hk : 3 ≤ K) (hs : 1 ≤ s)
    (hb : 0 < B) (hB : B ≤ t*s + K^2 + 4)
    (ht : 32*A*sqrt (log K + log (s+2)) < t) :
    8*A*K^2*B^3 ≤ exp (t^2/2) := by
  have hA : 0 < A := by linarith
  have hK : 0 < K := by linarith
  have hS : 0 < s := by linarith
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
  have hkl := log_half (show 2 ≤ K by linarith)
  have hsl := log_half (show 2 ≤ s+2 by linarith)
  have hL : 1 ≤ log K + log (s+2) := by linarith
  have h1 : 32^2 * A^2 * (log K + log (s+2)) ≤ t^2 := by
    have hi := pow_le_pow_left₀ (by positivity) ht.le 2
    rw [mul_pow, mul_pow, sq_sqrt (by linarith : 0 ≤ log K + log (s+2))] at hi
    exact hi
  have h2 := mul_le_mul_of_nonneg_left hL (sq_nonneg A)
  have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ A^2 by nlinarith)
    (show 0 ≤ log K + log (s+2) by linarith)
  have h4 : B ≤ (t+2)*(s+2)*K^2 := by
    have h5 : 4 ≤ K^2 := by nlinarith
    have h6 : 0 ≤ t*s := by positivity
    have h7 := mul_le_mul_of_nonneg_right (show t*s+2 ≤ (t+2)*(s+2) by nlinarith)
      (sq_nonneg K)
    nlinarith only [hB, h5, h6, h7, mul_nonneg h6 (sub_nonneg.mpr h5)]
  have hlog := log_le_log hb h4
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow] at hlog
  apply le_exp_of_log_le
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  norm_num at hlog ⊢
  linarith only [hlog, h1, h2, h3, hsl, hkl, show A ≤ A^2 by nlinarith,
    log_le_self (by norm_num : (0 : ℝ) ≤ 8), log_le_self hA.le,
    log_le_self (show 0 ≤ t + 2 by positivity), sq_nonneg (t-6)]

set_option maxHeartbeats 700000 in
private lemma one_term {A K s c x : ℝ} (z : ℤ) (ha : 1 ≤ A) (hk : 3 ≤ K) (hs : 1 ≤ s)
    (hc : |c| ≤ K^2) (hz : (z : ℝ) ≤ x ∧ x < (z : ℝ) + 1)
    (ht : 32*A*s*sqrt (log K + log (s+2)) < |x-c|) :
    exp (-(x-c)^2 / (2*s^2)) ≤
      1 / (A * (|(z:ℝ)| + 3) * (2*K^2*((slot z:ℝ)+1)*((slot z:ℝ)+2))) := by
  have hA : 0 < A := by linarith
  have hK : 0 < K := by linarith
  have hS : 0 < s := by linarith
  let t := |x-c|/s
  have ht' : 32*A*sqrt (log K + log (s+2)) < t := by
    apply (lt_div_iff₀ hS).mpr
    linarith only [ht]
  have hB : |(z:ℝ)| + 3 ≤ t*s + K^2 + 4 := by
    dsimp [t]
    rw [div_mul_cancel₀ _ hS.ne']
    have h := abs_le.mp hc
    have h' := abs_le.mp (le_refl |x-c|)
    rw [← le_sub_iff_add_le]
    apply abs_le.mpr
    constructor <;> linarith only [h.1, h.2, h'.1, h'.2, hz.1, hz.2]
  have h := exponent_bound ha hk hs (by positivity) hB ht'
  have hid : -(x-c)^2 / (2*s^2) = -(t^2/2) := by
    dsimp [t]
    rw [div_pow, sq_abs]
    ring
  rw [hid, exp_neg, one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  refine le_trans ?_ h
  have hslot := slot_size z
  have hslot' : (slot z:ℝ)+1 ≤ 2*(|(z:ℝ)| + 3) := by linarith only [hslot]
  calc
    _ ≤ A * (|(z:ℝ)|+3) * (2*K^2*(2*(|(z:ℝ)|+3))*(2*(|(z:ℝ)|+3))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem Conjectures.TriangleLogSaving.T032 : (∀ (A : ℝ), 1 ≤ A →
  ∃ C : ℝ, 0 < C ∧
    ∀ (K s c : ℝ) (γ : ℕ → ℝ),
      3 ≤ K → 1 ≤ s → |c| ≤ K ^ 2 →
      (∀ t : ℝ, ∀ S : Finset ℕ,
        (∀ n ∈ S, t ≤ γ n ∧ γ n < t + 1) →
        (S.card : ℝ) ≤ A * Real.log (|t| + 3)) →
      let R : ℝ := C * s * Real.sqrt (Real.log K + Real.log (s + 2));
      ∀ S : Finset ℕ,
        (∀ n ∈ S, R < |γ n - c|) →
        (∑ n ∈ S, Real.exp (-(γ n - c) ^ 2 / (2 * s ^ 2))) ≤ K ^ (-2 : ℤ) / 2) := by
  intro A ha
  have hA : 0 < A := by linarith
  refine ⟨32*A, by positivity, ?_⟩
  intro K s c γ hk hs hc hcount R S hfar
  have hK : 0 < K := by linarith
  let g : ℕ → ℕ := fun i => slot ⌊γ i⌋
  let w : ℕ → ℝ := fun i => exp (-(γ i-c)^2/(2*s^2))
  let F : ℕ → ℝ := fun n => 1 / (2*K^2*((n:ℝ)+1))
  let N := S.sup g + 1
  have hmap : ∀ i ∈ S, g i ∈ range N := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := g) hi))
  change (∑ i ∈ S, w i) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap w]
  calc
    _ ≤ ∑ n ∈ range N, (F n - F (n+1)) := by
      apply sum_le_sum
      intro n _
      let T := S.filter (fun i => g i = n)
      change (∑ i ∈ T, w i) ≤ _
      have hF : F n - F (n+1) = 1/(2*K^2*((n:ℝ)+1)*((n:ℝ)+2)) := by
        dsimp [F]
        push_cast
        rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
        field_simp
        <;> ring
      rw [hF]
      by_cases he : T.Nonempty
      · obtain ⟨j,hj⟩ := he
        let z := ⌊γ j⌋
        have hz : slot z = n := (mem_filter.mp hj).2
        have hbin : ∀ i ∈ T, (z:ℝ) ≤ γ i ∧ γ i < (z:ℝ) + 1 := by
          intro i hi
          have heq : ⌊γ i⌋ = z := slot_injective ((mem_filter.mp hi).2.trans hz.symm)
          rw [← heq]
          exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
        have hcard := (hcount z T hbin).trans
          (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) hA.le)
        let B := |(z:ℝ)|+3
        let D := 2*K^2*((n:ℝ)+1)*((n:ℝ)+2)
        have hB : 0 < B := by unfold B; positivity
        have hD : 0 < D := by unfold D; positivity
        calc
          _ ≤ ∑ _i ∈ T, 1/(A*B*D) := by
            apply sum_le_sum
            intro i hi
            have hw := one_term z ha hk hs hc (hbin i hi) (hfar i (mem_filter.mp hi).1)
            rw [hz] at hw
            exact hw
          _ = (T.card:ℝ)*(1/(A*B*D)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ A*B*(1/(A*B*D)) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 1/D := by field_simp
      · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
        positivity
    _ = F 0 - F N := sum_range_sub' F N
    _ ≤ F 0 := sub_le_self _ (by unfold F; positivity)
    _ = K ^ (-2 : ℤ) / 2 := by
      simp only [F, Nat.cast_zero, zero_add, mul_one, zpow_neg, zpow_ofNat]
      field_simp
