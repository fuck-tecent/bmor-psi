import Conjectures.Goldbach.AlpogeResearchHeightPairTail.FamilyCount

noncomputable section
namespace Goldbach.SplitFamily
open Filter Real Goldbach.Splits OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms

lemma third {N x : ℕ} (hp : 0 < x) (hlt : x < N) (h : (rad x : ℝ)^3 ≤ (x : ℝ)^2) :
    3 * log (rad x : ℝ) ≤ 2 * log (N : ℝ) := by
  have := rad_pos hp
  have hlog := log_le_log (by positivity) h
  rw [log_pow, log_pow] at hlog
  push_cast at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (by exact_mod_cast hlt.le)) (by norm_num))

lemma third_growth {δ : ℝ} (hδ : 0 < δ) (c : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((c * (bin (exp (1/3 * log (N : ℝ) + δ * log (N : ℝ))) N + 1) : ℕ) : ℝ) ≤
        (N : ℝ) ^ (1/3 + (δ + δ)) := by
  have h := ((isLittleO_log_rpow_atTop hδ).const_mul_left (2 * (c : ℝ))).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with N hN hl hn
  change 1 ≤ log (N : ℝ) at hl
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hl₀ := zero_le_one.trans hl
  have hb : 2 * (c : ℝ) * log (N : ℝ) ≤ (N : ℝ) ^ δ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * (c : ℝ) * log (N : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)^δ), one_mul] using hN
  have hr := one_le_rpow hn' (show 0 ≤ (1:ℝ)/3 + δ by positivity)
  unfold bin
  push_cast
  rw [← add_assoc ((1:ℝ)/3) δ δ, rpow_add hn₀, ← add_mul, mul_comm ((1:ℝ)/3 + δ) (log (N : ℝ)),
    ← rpow_def_of_pos hn₀]
  have hf := Nat.floor_le (show 0 ≤ (N : ℝ) ^ ((1:ℝ)/3 + δ) * log (N : ℝ) by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hr))
  have haux := add_le_add hf (one_le_mul_of_one_le_of_one_le hr hl)
  linarith only [mul_le_mul_of_nonneg_left haux (Nat.cast_nonneg (α := ℝ) c)]

theorem pair_tail {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ,
    (∀ x ∈ s, 0 < x ∧ x < N ∧ x.Coprime N ∧
      (rad x : ℝ)^3 ≤ (x : ℝ)^2 ∧ (rad (N-x) : ℝ)^3 ≤ ((N-x : ℕ) : ℝ)^2) →
    (s.card : ℝ) ≤ (N : ℝ)^((1:ℝ)/3+ε) := by
  have hδ := half_pos hε
  obtain ⟨c, hc⟩ := uniform_card hδ
  filter_upwards [hc, third_growth hδ c] with N hN hg
  intro s hs
  rw [add_halves] at hg
  refine le_trans ?_ hg
  apply Nat.cast_le.mpr
  refine hN _ s ?_
  intro x hx
  obtain ⟨hp, hl, hp', ha, hb⟩ := hs x hx
  refine ⟨hp, hl, hp', ?_⟩
  unfold weight
  linarith only [third hp hl ha, third (Nat.sub_pos_of_lt hl) (Nat.sub_lt (hp.trans hl) hp) hb]

end Goldbach.SplitFamily
