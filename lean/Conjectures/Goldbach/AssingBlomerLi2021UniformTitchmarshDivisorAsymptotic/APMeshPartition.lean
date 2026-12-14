import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshDefs

/-! Geometric partition of an integer interval. Cells are upper closed,
so repeated integer endpoints produce empty cells. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

variable {x B n k j : ℕ}

theorem ratio_ge_one (hx : 1 ≤ L x) : 1 ≤ ratio x := by
  have hl := zero_le_one.trans hx
  exact le_add_of_nonneg_right (by positivity : 0 ≤ 1 / L x ^ 350)

theorem ceiling_pos (hx : 1 ≤ L x) (hB : 1 ≤ B) (k : ℕ) : 1 ≤ ceiling x B k := by
  refine le_min hB (Nat.le_floor ?_)
  rw [Nat.cast_one]
  exact one_le_pow₀ (ratio_ge_one hx)

theorem ceiling_le (x B k : ℕ) : ceiling x B k ≤ B :=
  min_le_left _ _

theorem cell_subset (x B k : ℕ) : cell x B k ⊆ Ioc 0 B := by
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hl, hu.trans (ceiling_le x B k)⟩

theorem cell_slim (hx : 1 ≤ L x) (hn : n ∈ cell x B k) :
    (ceiling x B k : ℝ) ≤ ratio x * n := by
  have hr := ratio_ge_one hx
  have hr₀ := zero_le_one.trans hr
  have ha := (mem_Ioc.mp (cell_subset x B k hn)).1
  have hb := (mem_Ioc.mp (cell_subset x B k hn)).2
  have hu : (ceiling x B k : ℝ) ≤ ratio x ^ k :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  apply hu.trans
  cases k with
  | zero =>
    rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le hr (by exact_mod_cast (show 1 ≤ n from ha))
  | succ k =>
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ hr₀
    have hl := (mem_Ioc.mp hn).1
    simp only [floor, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, ceiling] at hl
    have hv : ⌊ratio x ^ k⌋₊ < n := lt_of_not_ge fun h => (not_le_of_gt hl) (le_min hb h)
    exact ((Nat.floor_lt (by positivity)).mp hv).le

private theorem ceiling_mono (hx : 1 ≤ L x) (B : ℕ) : Monotone (ceiling x B) :=
  fun _ _ h => min_le_min le_rfl (Nat.floor_mono (pow_le_pow_right₀ (ratio_ge_one hx) h))

private theorem no_jump (hx : 1 ≤ L x) (hk : n ∈ cell x B k) (hj : n ∈ cell x B j) :
    ¬ k < j := by
  intro h
  have hl := (mem_Ioc.mp hj).1
  rw [floor, ite_eq_right (by omega : j ≠ 0)] at hl
  exact (not_le_of_gt hl) (((mem_Ioc.mp hk).2).trans (ceiling_mono hx B (by omega)))

theorem cell_unique (hx : 1 ≤ L x) (hk : n ∈ cell x B k) (hj : n ∈ cell x B j) :
    k = j :=
  le_antisymm (le_of_not_gt (no_jump hx hj hk)) (le_of_not_gt (no_jump hx hk hj))

private theorem log_step {a : ℝ} (ha : 0 < a) :
    1 / (a + 1) ≤ Real.log (1 + 1 / a) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / a)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have heq : 1 / (a + 1) = 1 - (1 + 1 / a)⁻¹ := by
    field_simp
    ring
  rw [heq]
  linarith

set_option maxRecDepth 4096 in
private theorem last_power : ∀ᶠ x : ℕ in atTop, (x : ℝ) ≤ ratio x ^ ⌊L x ^ 354⌋₊ := by
  filter_upwards [eventually_ge_atTop 1, tendsto_L.eventually (eventually_ge_atTop 3),
    log_small 1] with x hx ht hlog
  rw [pow_one] at hlog
  have hl : 1 ≤ L x := one_le_L hx
  have hp : 0 < L x := lt_of_lt_of_le zero_lt_one hl
  have hr : 0 < ratio x := by unfold ratio; positivity
  have hbound : L x * (L x ^ 350 + 1) + 1 ≤ L x ^ 354 := by
    have h₁ : L x ≤ L x ^ 351 := le_self_pow₀ hl (by decide)
    have h₂ : 1 ≤ L x ^ 351 := hl.trans h₁
    calc
      _ = L x ^ 351 + L x + 1 := by rw [mul_add, mul_one, ← pow_succ']
      _ ≤ 3 * L x ^ 351 := by linarith
      _ ≤ L x * L x ^ 351 := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = L x ^ 352 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hl (by decide)
  have hfloor : L x * (L x ^ 350 + 1) ≤ (⌊L x ^ 354⌋₊ : ℝ) :=
    le_of_add_le_add_right (hbound.trans (Nat.lt_floor_add_one _).le)
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr (show 0 < x from hx)) (pow_pos hr _)).mp
  rw [Real.log_pow]
  calc
    Real.log x ≤ L x := hlog
    _ ≤ (⌊L x ^ 354⌋₊ : ℝ) * (1 / (L x ^ 350 + 1)) := by
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ (by positivity)).mpr hfloor
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_step (pow_pos hp 350)) (by positivity)

theorem cell_cover : ∀ᶠ x : ℕ in atTop, ∀ {B n : ℕ}, B ≤ x → n ∈ Ioc 0 B →
    ∃ k ∈ bins x, n ∈ cell x B k := by
  filter_upwards [last_power] with x hp
  intro B n hB hn
  obtain ⟨hn₀, hnB⟩ := mem_Ioc.mp hn
  have he : n ≤ ceiling x B ⌊L x ^ 354⌋₊ :=
    le_min hnB (Nat.le_floor ((Nat.cast_le.mpr (hnB.trans hB)).trans hp))
  have hex : ∃ k, n ≤ ceiling x B k := ⟨_, he⟩
  refine ⟨Nat.find hex, mem_Icc.mpr ⟨Nat.zero_le _, Nat.find_min' hex he⟩,
    mem_Ioc.mpr ⟨?_, Nat.find_spec hex⟩⟩
  rw [floor]
  split
  · exact hn₀
  · exact lt_of_not_ge (Nat.find_min hex (by omega))

theorem bins_card : ∀ᶠ x : ℕ in atTop, ((bins x).card : ℝ) ≤ L x ^ 355 := by
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop 2)] with x ht
  have hl : 1 ≤ L x := le_trans (by norm_num) ht
  have h1 : 1 ≤ L x ^ 354 := one_le_pow₀ hl
  rw [bins, Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ L x ^ 354 + 1 := add_le_add_left (Nat.floor_le (by positivity)) _
    _ ≤ 2 * L x ^ 354 := by linarith
    _ ≤ L x * L x ^ 354 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = L x ^ 355 := (pow_succ' _ _).symm

private theorem grow_eight {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (m : ℕ) :
    (1 + t) ^ m ≤ 1 + 2 ^ m * t := by
  induction m with
  | zero => simpa using ht
  | succ m ih =>
    have hu : (1 + t) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hm := mul_le_mul_of_nonneg_right hu ht
    rw [pow_succ, pow_succ]
    linarith

theorem ratio_eight : ∀ᶠ x : ℕ in atTop, ratio x ^ 8 ≤ 1 + 1 / L x ^ 345 := by
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop 256)] with x ht
  have hl : 1 ≤ L x := le_trans (by norm_num) ht
  have h1 : 1 ≤ L x ^ 350 := one_le_pow₀ hl
  have h2 : (2:ℝ) ^ 8 ≤ L x ^ 5 :=
    le_trans (show (2:ℝ) ^ 8 ≤ 256 by norm_num) (ht.trans (le_self_pow₀ hl (by decide)))
  refine (grow_eight (t := 1 / L x ^ 350) (by positivity)
    (one_div_le_one_div_of_le zero_lt_one h1 |>.trans (by simp)) 8).trans ?_
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (pow_add (L x) 5 345).symm

set_option maxRecDepth 4096 in
theorem ratio_eight_lt : ∀ᶠ x : ℕ in atTop, ratio x ^ 8 < 2 := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop 1), ratio_eight] with x hl h
  have h1 : 1 < L x ^ 345 := hl.trans_le (le_self_pow₀ hl.le (by decide))
  have h2 := one_div_lt_one_div_of_lt zero_lt_one h1
  apply h.trans_lt
  linarith

theorem grid_facts : ∀ᶠ x : ℕ in atTop,
    (1 ≤ ratio x ∧ (ratio x)^8 ≤ 1 + 1 / L x ^ 342 ∧ ((bins x).card : ℝ) ≤ L x ^ 355 ∧
      ∀ B : ℕ, 1 ≤ B → B ≤ x →
        (∀ n ∈ Ioc 0 B, ∃! k, k ∈ bins x ∧ n ∈ cell x B k) ∧
        (∀ k ∈ bins x, 1 ≤ ceiling x B k ∧ ceiling x B k ≤ B ∧
          ∀ n ∈ cell x B k, (ceiling x B k : ℝ) ≤ ratio x * n)) := by
  filter_upwards [eventually_ge_atTop 1, ratio_eight, bins_card, cell_cover]
    with x hx h8 hc hcov
  have hl := one_le_L hx
  refine ⟨ratio_ge_one hl, h8.trans ?_, hc, ?_⟩
  · exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hl (by decide)))
  intro B hB hBx
  constructor
  · intro n hn
    obtain ⟨k, hk, hnk⟩ := hcov hBx hn
    exact ⟨k, ⟨hk, hnk⟩, fun _ hj => cell_unique hl hj.2 hnk⟩
  · exact fun k _ => ⟨ceiling_pos hl hB k, ceiling_le x B k, fun _ hn => cell_slim hl hn⟩

end TDAP.Mesh
end
