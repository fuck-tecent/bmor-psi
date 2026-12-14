import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomCount
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomPrefixBound

namespace OrdinaryPairInput
open Finset Filter Topology Real

private lemma floor_squeeze {f b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ X in atTop, 0 ≤ f X ∧ f X ≤ b X) : Tendsto (fun X => -f X) atTop (𝓝 0) := by
  have h' := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (h.mono (fun _ hX => hX.1)) (h.mono (fun _ hX => hX.2))
  simpa using h'.neg

private lemma prime_range {X Y : ℝ} {p : ℕ} (hy : 1 ≤ Y) (hyx : Y ≤ X)
    (h : p ∈ primes Y) : 1 ≤ (p:ℝ) ∧ (p:ℝ) ≤ Y ∧ 0 ≤ u X p ∧ u X p ≤ 1 := by
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (mem_filter.mp h).2.pos
  have h2 : (p:ℝ) ≤ Y := (Nat.le_floor_iff (by linarith : 0 ≤ Y)).mp
    (mem_Icc.mp (mem_filter.mp h).1).2
  have h3 := log_nonneg h1
  exact ⟨h1,h2,div_nonneg h3 (log_nonneg (hy.trans hyx)),
    div_le_one_of_le₀ (log_le_log (by linarith) (h2.trans hyx)) (log_nonneg (hy.trans hyx))⟩

private lemma normalized (X Y : ℝ) (k : ℕ) :
    moment k Y / (log X)^k = ∑ p ∈ primes Y, (u X p)^k / p := by
  unfold moment u
  rw [sum_div]
  exact sum_congr rfl fun p _ => by rw [div_pow]; ring

private noncomputable def rowFloor (k : ℕ) (X Y : ℝ) (p : ℕ) : ℝ :=
  (u X p)^k * (⌊Y / p⌋₊:ℝ) / Y

private lemma term_floor {X Y : ℝ} (hy : 1 ≤ Y) (hyx : Y ≤ X) (k : ℕ) (hk : 1 ≤ k)
    {p : ℕ} (h : p ∈ primes Y) :
    0 ≤ rowFloor k X Y p ∧ rowFloor k X Y p ≤ (u X p)^k/p ∧
      (u X p)^k/p - rowFloor k X Y p ≤ log (p:ℝ)/log X/Y := by
  obtain ⟨hp,_,h0,h1⟩ := prime_range hy hyx h
  have hy' : 0 < Y := by linarith
  have hp' : 0 < (p:ℝ) := by linarith
  have hh : (u X p)^k/p = (u X p)^k * (Y/p) / Y := by field_simp
  unfold rowFloor
  rw [hh]
  refine ⟨by positivity, div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)) hy'.le, ?_⟩
  rw [← sub_div, ← mul_sub]
  apply div_le_div_of_nonneg_right _ hy'.le
  exact (mul_le_of_le_one_right (by positivity) (by linarith [Nat.lt_floor_add_one (Y/p)])).trans
    (pow_le_of_le_one h0 h1 (by omega))

private lemma row_error {X Y : ℝ} (hy : 1 ≤ Y) (hyx : Y ≤ X) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ moment k Y / (log X)^k - ∑ p ∈ primes Y, rowFloor k X Y p ∧
    moment k Y / (log X)^k - (∑ p ∈ primes Y, rowFloor k X Y p) ≤ log 4 / log X := by
  rw [normalized, ← sum_sub_distrib]
  refine ⟨sum_nonneg fun _ h => sub_nonneg.mpr (term_floor hy hyx k hk h).2.1,
    (sum_le_sum fun _ h => (term_floor hy hyx k hk h).2.2).trans ?_⟩
  rw [← sum_div, ← sum_div]
  have hy' : 0 < Y := by linarith
  have hl := log_nonneg (hy.trans hyx)
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (theta_upper Y hy) hl)
    hy'.le).trans_eq (by field_simp)

theorem one_floor (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun X => oneCount k X - moment k X / (log X)^k) atTop (𝓝 0) := by
  simp_rw [← neg_sub (moment k _ / _) (oneCount k _)]
  apply floor_squeeze ((tendsto_const_nhds (x := log 4)).div_atTop tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
  exact row_error hx le_rfl k hk

private noncomputable def offFloor (X : ℝ) (p : ℕ) : ℝ :=
  ∑ q ∈ primes (X/p), if p = q then 0 else rowFloor 2 X (X/p) q

private lemma off_error {X : ℝ} (hx : 1 < X) {p : ℕ} (hp : p ∈ primes X) :
    0 ≤ moment 2 (X/p) / (log X)^2 - offFloor X p ∧
    moment 2 (X/p) / (log X)^2 - offFloor X p ≤ (log 4 + 1) / log X := by
  obtain ⟨h1,h2,h0,hu⟩ := prime_range hx.le le_rfl hp
  have hp' : 0 < (p:ℝ) := by linarith
  have hl := log_pos hx
  have hy : 1 ≤ X/p := (one_le_div hp').mpr h2
  have hyx := div_le_self (show 0 ≤ X by linarith) h1
  have base := row_error hy hyx 2 (by decide)
  have diag : 0 ≤ (∑ q ∈ primes (X/p), rowFloor 2 X (X/p) q) - offFloor X p ∧
      (∑ q ∈ primes (X/p), rowFloor 2 X (X/p) q) - offFloor X p ≤ 1 / log X := by
    have e : (∑ q ∈ primes (X/p), rowFloor 2 X (X/p) q) - offFloor X p =
        if p ∈ primes (X/p) then rowFloor 2 X (X/p) p else 0 := by
      unfold offFloor
      rw [← sum_sub_distrib]
      trans ∑ q ∈ primes (X/p), if p = q then rowFloor 2 X (X/p) q else 0
      · apply sum_congr rfl
        intro q _
        split <;> simp
      · rw [sum_ite_eq]
    rw [e]
    split
    · rename_i h
      obtain ⟨hn,hb,_⟩ := term_floor hy hyx 2 (by decide) h
      refine ⟨hn,hb.trans ?_⟩
      apply (div_le_div_of_nonneg_right (pow_le_of_le_one h0 hu two_ne_zero) hp'.le).trans
      unfold u
      rw [div_right_comm]
      apply div_le_div_of_nonneg_right _ hl.le
      exact (div_le_one hp').mpr (by linarith [log_le_sub_one_of_pos hp'])
    · exact ⟨le_rfl,by positivity⟩
  rw [add_div]
  constructor <;> linarith only [base.1,base.2,diag.1,diag.2]

private lemma rewrite_two {X : ℝ} (hx : 1 < X) :
    twoCount X = ∑ p ∈ primes X, (u X p)^2 / p * offFloor X p := by
  unfold twoCount offFloor
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
  have hx0 : 0 < X := by linarith
  split
  · simp
  · unfold rowFloor
    rw [← div_div_eq_mul_div]
    field_simp

theorem two_floor (hm : Tendsto (fun X => moment 2 X / (log X)^2) atTop (𝓝 (1/2))) :
    Tendsto (fun X => twoCount X - kernel X) atTop (𝓝 0) := by
  have hb := hm.mul ((tendsto_const_nhds (x := log 4 + 1)).div_atTop tendsto_log_atTop)
  rw [mul_zero] at hb
  simp_rw [← neg_sub (kernel _) (twoCount _)]
  apply floor_squeeze hb
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  change 0 ≤ kernel X - twoCount X ∧ kernel X - twoCount X ≤
    moment 2 X / (log X)^2 * ((log 4 + 1)/log X)
  rw [kernel, rewrite_two hx, ← sum_sub_distrib, normalized X X, sum_mul]
  simp_rw [← mul_sub]
  constructor
  · exact sum_nonneg fun p hp => mul_nonneg (by positivity) (off_error hx hp).1
  · exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (off_error hx hp).2 (by positivity)

end OrdinaryPairInput
