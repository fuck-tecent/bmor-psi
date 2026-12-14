import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace Conjectures.Goldbach.OddDoubleHarmonicSupport

private noncomputable def odd (x : ℝ) : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter Odd
private def kOdd (j : ℕ) : ℕ := 2*j+3
private noncomputable def pot (x : ℝ) (j : ℕ) : ℝ :=
  max 0 (Real.log x - Real.log (kOdd j : ℝ))

private lemma log3_bound : Real.log 3 ≤ 11/10 := by
  apply le_of_lt
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (11/10 : ℝ)) (by positivity) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma odd_prop {x : ℝ} {u : ℕ} (hu : u ∈ odd x) :
    0 < (u : ℝ) ∧ (u : ℝ) ≤ x := by
  simp only [odd, Finset.mem_filter, Finset.mem_range] at hu
  have hpos : 0 < u := by obtain ⟨i, hi⟩ := hu.2; omega
  have hc : u ≤ ⌊x⌋₊ := by omega
  have hx : 0 ≤ x := by
    by_contra! hh
    rw [Nat.floor_eq_zero.mpr (by linarith)] at hc
    omega
  exact ⟨by exact_mod_cast hpos, (Nat.cast_le.mpr hc).trans (Nat.floor_le hx)⟩

private lemma odd_layout {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, odd x = insert 1 ((Finset.range k).image kOdd) ∧
      x ≤ (kOdd k : ℝ) := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  let k := (n-1)/2
  refine ⟨k, ?_, ?_⟩
  · ext u
    simp only [odd, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    change (u < n + 1 ∧ Odd u) ↔ u = 1 ∨ ∃ a : ℕ, a < k ∧ kOdd a = u
    constructor
    · rintro ⟨hu, ⟨a, ha⟩⟩
      by_cases h : a = 0
      · left; omega
      · right; exact ⟨a-1, by dsimp [k]; omega, by dsimp [kOdd]; omega⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨by omega, by decide⟩
      · exact ⟨by dsimp [kOdd, k] at *; omega, ⟨a+1, by simp [kOdd]; omega⟩⟩
  · have hle : n+1 ≤ kOdd k := by dsimp [kOdd,k]; omega
    have ht : x < (n : ℝ)+1 := Nat.lt_floor_add_one x
    exact ht.le.trans (by exact_mod_cast hle)

private lemma layout_sum {x : ℝ} {k : ℕ}
    (h : odd x = insert 1 ((Finset.range k).image kOdd)) (f : ℕ → ℝ) :
    (∑ u ∈ odd x, f u) = f 1 + ∑ j ∈ Finset.range k, f (kOdd j) := by
  have h1 : 1 ∉ (Finset.range k).image kOdd := by
    simp only [Finset.mem_image, not_exists]
    intro a hp
    simp [kOdd] at hp
  rw [h, Finset.sum_insert h1, Finset.sum_image]
  intro a _ b _ hab
  simp only [kOdd] at hab
  omega

private lemma telescope (P f : ℕ → ℝ) (h : ∀ j, P j - P (j+1) ≤ f j) (k : ℕ) :
    P 0 - P k ≤ ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [h k]

private lemma pot_step (x : ℝ) (j : ℕ) :
    0 ≤ pot x (j+1) ∧ pot x (j+1) ≤ pot x j ∧
      pot x j - pot x (j+1) ≤ 2 / (kOdd j : ℝ) := by
  have hp : 0 < (kOdd j : ℝ) := by unfold kOdd; positivity
  have hn : (kOdd (j+1) : ℝ) = (kOdd j : ℝ) + 2 := by
    simp only [kOdd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hmon : Real.log (kOdd j : ℝ) ≤ Real.log (kOdd (j+1) : ℝ) :=
    Real.log_le_log hp (by rw [hn]; linarith)
  have hlog : Real.log (kOdd (j+1) : ℝ) - Real.log (kOdd j : ℝ) ≤ 2 / (kOdd j : ℝ) := by
    rw [hn, ← Real.log_div (by positivity) hp.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity : 0 < ((kOdd j : ℝ)+2)/(kOdd j : ℝ))).trans
    field_simp
    linarith
  unfold pot
  refine ⟨le_max_left _ _, max_le_max_left _ (by linarith), ?_⟩
  have hnon : 0 ≤ (2 : ℝ) / (kOdd j : ℝ) := by positivity
  have hbase := le_max_right (0 : ℝ) (Real.log x - Real.log (kOdd (j+1) : ℝ))
  have hz := le_max_left (0 : ℝ) (Real.log x - Real.log (kOdd (j+1) : ℝ))
  apply sub_le_iff_le_add.mpr
  exact max_le (by linarith) (by linarith)

private lemma pot_ends {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hk : x ≤ (kOdd k : ℝ)) :
    pot x 0 = max 0 (Real.log x - Real.log 3) ∧ pot x k = 0 := by
  constructor
  · norm_num [pot, kOdd]
  · unfold pot
    rw [max_eq_left]
    have h := Real.log_le_log (by linarith : 0 < x) hk
    linarith

private lemma harmonic {x : ℝ} (hx : 1 ≤ x) :
    Real.log x/2 + 45/100 ≤ ∑ u ∈ odd x, 1/(u : ℝ) := by
  obtain ⟨k, hset, hk⟩ := odd_layout hx
  have h := telescope (pot x) (fun j => 1/(kOdd j : ℝ)*2)
    (fun j => (pot_step x j).2.2.trans_eq (by ring)) k
  rw [(pot_ends hx hk).1, (pot_ends hx hk).2, sub_zero, ← Finset.sum_mul] at h
  rw [layout_sum hset]
  push_cast
  have hmax := le_max_right (0 : ℝ) (Real.log x - Real.log 3)
  linarith [log3_bound]

private lemma weighted {x : ℝ} (hx : 1 ≤ x) :
    Real.log x^2/4 + 45/100*Real.log x ≤ ∑ u ∈ odd x, Real.log (x/(u : ℝ))/(u : ℝ) := by
  obtain ⟨k, hset, hk⟩ := odd_layout hx
  let w : ℕ → ℝ := fun j => pot x j/(kOdd j : ℝ)
  have h := telescope (fun j => pot x j ^ 2 / 4) w (fun j => by
    obtain ⟨h0,h1,h2⟩ := pot_step x j
    dsimp [w]
    have ha : 0 ≤ pot x j := h0.trans h1
    have h3 := mul_le_mul_of_nonneg_right h2 ha
    have hs := sq_nonneg (pot x j - pot x (j+1))
    have hh : 2 / (kOdd j : ℝ) * pot x j = 2 * (pot x j / (kOdd j : ℝ)) := by ring
    rw [hh] at h3
    nlinarith) k
  simp only [(pot_ends hx hk).1, (pot_ends hx hk).2, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero] at h
  rw [layout_sum hset]
  have hc : ∀ j ∈ Finset.range k, w j = Real.log (x/(kOdd j : ℝ))/(kOdd j : ℝ) := by
    intro j hj
    have hm : kOdd j ∈ odd x := by
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem kOdd hj)
    obtain ⟨hp,hle⟩ := odd_prop hm
    have hmon := Real.log_le_log hp hle
    simp only [w, pot, Real.log_div (by linarith : x ≠ 0) hp.ne', max_eq_right (sub_nonneg.mpr hmon)]
  rw [Finset.sum_congr rfl hc] at h
  simp only [Nat.cast_one, div_one]
  have hl := Real.log_nonneg hx
  rcases le_total (Real.log x) (Real.log 3) with ht | ht
  · rw [max_eq_left (sub_nonpos.mpr ht)] at h
    have hh := mul_nonneg hl (show 0 ≤ 11/5 - Real.log x by linarith [log3_bound])
    nlinarith
  · rw [max_eq_right (sub_nonneg.mpr ht)] at h
    have ht' := mul_nonneg hl (show 0 ≤ 11/10 - Real.log 3 by exact sub_nonneg.mpr log3_bound)
    nlinarith [sq_nonneg (Real.log 3)]

private noncomputable def double (x : ℝ) : ℝ :=
  ∑ u ∈ odd x, ∑ v ∈ odd (x / (u : ℝ)), 1 / ((u : ℝ) * (v : ℝ))

lemma main_ge {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 / 8 + 45 / 100 * Real.log x + 2025 / 10000 ≤ double x := by
  have each (u : ℕ) (hu : u ∈ odd x) :
      Real.log (x / (u : ℝ)) / (u : ℝ) / 2 + (45/100) * (1/(u : ℝ)) ≤
        ∑ v ∈ odd (x / (u : ℝ)), 1 / ((u : ℝ) * (v : ℝ)) := by
    obtain ⟨hp,hxu⟩ := odd_prop hu
    have hh := harmonic ((le_div_iff₀ hp).mpr (by simpa using hxu))
    have ht := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1/(u : ℝ) by positivity)
    rw [Finset.sum_mul] at ht
    have hs : ∑ v ∈ odd (x / (u : ℝ)), (1 / (v : ℝ)) * (1 / (u : ℝ)) =
        ∑ v ∈ odd (x / (u : ℝ)), 1 / ((u : ℝ) * (v : ℝ)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [one_div_mul_one_div, mul_comm]
    rw [hs] at ht
    convert ht using 1; ring
  have h := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at h
  unfold double
  linarith [harmonic hx, weighted hx]

lemma weak_ge {x : ℝ} (hx : 0 < x) :
    (max 0 (Real.log x)) ^ 2 / 8 + 45 / 100 * max 0 (Real.log x) ≤ double x := by
  rcases le_or_gt 1 x with h | h
  · rw [max_eq_right (Real.log_nonneg h)]
    linarith [main_ge h]
  · rw [max_eq_left (Real.log_neg hx h).le]
    have hn : 0 ≤ double x := by
      unfold double
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    linarith

end Conjectures.Goldbach.OddDoubleHarmonicSupport

theorem Conjectures.Goldbach.PortOddDoubleHarmonicDenominator : (by
  classical
  exact
    let oddUpTo := fun x : ℝ => (Finset.range (⌊x⌋₊ + 1)).filter Odd
      let oddDouble := fun x : ℝ =>
        ∑ u ∈ oddUpTo x, ∑ v ∈ oddUpTo (x / (u : ℝ)), 1 / ((u : ℝ) * (v : ℝ))
      (∀ x : ℝ, 1 ≤ x →
          Real.log x ^ 2 / 8 + 45 / 100 * Real.log x + 2025 / 10000 ≤ oddDouble x) ∧
      (∀ x : ℝ, 0 < x →
          (max 0 (Real.log x)) ^ 2 / 8 + 45 / 100 * max 0 (Real.log x) ≤ oddDouble x)) := by
  exact ⟨fun _ h => OddDoubleHarmonicSupport.main_ge h, fun _ h => OddDoubleHarmonicSupport.weak_ge h⟩
