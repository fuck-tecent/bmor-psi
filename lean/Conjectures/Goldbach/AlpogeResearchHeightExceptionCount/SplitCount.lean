import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.SplitGrid

noncomputable section
namespace Goldbach.Splits
open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

def bin (H : ℝ) (x : ℕ) : ℕ := ⌊H * log (x : ℝ)⌋₊

lemma no_close {x y : ℕ} (hx : 0 < x) (hxy : x < y) (T : ℝ)
    (hb : bin (exp T) x = bin (exp T) y) :
    T + log ((y-x : ℕ) : ℝ) < log (y : ℝ) := by
  have hy := hx.trans hxy
  have hx' : 0 < (x : ℝ) := by positivity
  have hy' : 0 < (y : ℝ) := by positivity
  have hxlog : 0 ≤ log (x : ℝ) := log_nonneg (by exact_mod_cast hx)
  have he : exp T * (log (y : ℝ) - log (x : ℝ)) < 1 := by
    unfold bin at hb
    have hh := Nat.lt_floor_add_one (exp T * log (y : ℝ))
    rw [← hb] at hh
    have hl := Nat.floor_le (mul_nonneg (exp_pos T).le hxlog)
    linarith
  have h : ((y-x : ℕ) : ℝ) / y ≤ log (y : ℝ) - log (x : ℝ) := by
    have q := log_le_sub_one_of_pos (div_pos hx' hy')
    rw [log_div hx'.ne' hy'.ne'] at q
    rw [Nat.cast_sub hxy.le, sub_div, div_self hy'.ne']
    linarith
  have h' := (mul_le_mul_of_nonneg_left h (exp_pos T).le).trans_lt he
  rw [← mul_div_assoc, div_lt_iff₀ hy', one_mul] at h'
  rw [← log_exp T, ← log_mul (exp_pos T).ne' (by exact_mod_cast (Nat.sub_pos_of_lt hxy).ne')]
  exact log_lt_log (mul_pos (exp_pos _) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hxy))) h'

lemma bin_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (C : ℝ), ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ,
      (∀ x ∈ s, Good N x ∧ 2*x ≤ N) →
      s.card ≤ k * (bin (exp (δ * log (N : ℝ) + C)) N + 1) := by
  obtain ⟨P, C, hp, ⟨d, hd⟩, h⟩ := spacing hδ
  obtain ⟨k, hk⟩ := grid_bound P hp hd
  refine ⟨k, C, ?_⟩
  filter_upwards [hk] with N hN
  intro s hs
  let T := δ * log (N : ℝ) + C
  let f := bin (exp T)
  have hf (a : ℕ) (ha : a ∈ s) : f a ∈ Finset.range (f N + 1) := by
    rw [Finset.mem_range]
    have hx := (hs a ha).1
    exact Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (log_le_log (by exact_mod_cast hx.pos) (by exact_mod_cast hx.lt.le)) (exp_pos T).le))
  rw [← Finset.card_range (f N + 1)]
  refine Finset.card_le_mul_card_image_of_maps_to hf k ?_
  intro i _
  apply hN
  intro x hx y hy hxy
  obtain ⟨hx, ex⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, ey⟩ := Finset.mem_filter.mp hy
  obtain ⟨gx, _⟩ := hs x hx
  obtain ⟨gy, hy'⟩ := hs y hy
  by_contra hn
  have hl := h gx gy hxy hy' hn
  have hu := no_close gx.pos hxy T (ex.trans ey.symm)
  unfold T at hu
  linarith

lemma Good.reflect {N x : ℕ} (hx : Good N x) : Good N (N-x) := by
  refine ⟨Nat.sub_pos_of_lt hx.lt, Nat.sub_lt (hx.pos.trans hx.lt) hx.pos,
    (Nat.coprime_self_sub_left hx.lt.le).mpr hx.prim, ?_⟩
  rw [Nat.sub_sub_self hx.lt.le, mul_comm (N-x)]
  exact hx.small

open Classical in
def lower (N : ℕ) := (Finset.range N).filter (fun x => Good N x ∧ 2*x ≤ N)

lemma reflect_count {N : ℕ} (s : Finset ℕ) (hs : ∀ x ∈ s, Good N x) :
    s.card ≤ 2 * (lower N).card := by
  classical
  let f (x : ℕ) := min x (N-x)
  have hf (x : ℕ) (hx : x ∈ s) : f x ∈ lower N := by
    have h := hs x hx
    simp only [lower, Finset.mem_filter, Finset.mem_range]
    refine ⟨lt_of_le_of_lt (min_le_left ..) h.lt, ?_, by unfold f; omega⟩
    rcases min_choice x (N-x) with e|e
    · exact (show f x = x from e).symm ▸ h
    · exact (show f x = N-x from e).symm ▸ h.reflect
  refine Finset.card_le_mul_card_image_of_maps_to hf 2 ?_
  intro y _
  calc
    _ ≤ ({y, N-y} : Finset ℕ).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
      have h := (hs x hx).lt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      unfold f at he
      omega
    _ ≤ 2 := by
      by_cases e : y = N-y
      · rw [← e]; simp
      · simp [e]

lemma growth {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      ((2 * (k * (bin (exp (δ * log (N : ℝ) + C)) N + 1)) : ℕ) : ℝ) ≤
        (N : ℝ) ^ (δ + δ) := by
  have h := ((isLittleO_log_rpow_atTop hδ).const_mul_left
    (2 * (k : ℝ) * (exp C + 1))).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with N hN hl hn
  change 1 ≤ log (N : ℝ) at hl
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (N : ℝ) := by linarith
  have hl₀ : 0 ≤ log (N : ℝ) := zero_le_one.trans hl
  have hr := one_le_rpow hn' hδ.le
  have hb : 2 * (k : ℝ) * (exp C + 1) * log (N : ℝ) ≤ (N : ℝ) ^ δ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 2 * (k : ℝ) * (exp C + 1) * log (N : ℝ)), abs_of_nonneg (zero_le_one.trans hr),
      one_mul] using hN
  unfold bin
  push_cast
  rw [rpow_add hn₀, exp_add, mul_comm δ, ← rpow_def_of_pos hn₀]
  have hf := Nat.floor_le (show 0 ≤ (N : ℝ) ^ δ * exp C * log (N : ℝ) by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (zero_le_one.trans hr))
  have haux := add_le_add hf (one_le_mul_of_one_le_of_one_le hr hl)
  linarith only [mul_le_mul_of_nonneg_left haux (Nat.cast_nonneg (α := ℝ) k)]

theorem count_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ, (∀ x ∈ s, Good N x) → (s.card : ℝ) ≤ (N : ℝ)^ε := by
  classical
  have hd := half_pos hε
  obtain ⟨k, C, hb⟩ := bin_bound hd
  filter_upwards [hb, growth hd k C] with N hN hg
  intro s hs
  have hh := hN (lower N) (fun x h => (Finset.mem_filter.mp h).2)
  rw [add_halves] at hg
  exact le_trans (by exact_mod_cast (reflect_count s hs).trans (Nat.mul_le_mul_left 2 hh)) hg

end Goldbach.Splits
