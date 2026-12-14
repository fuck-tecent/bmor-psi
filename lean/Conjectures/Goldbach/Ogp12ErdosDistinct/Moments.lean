import Conjectures.Goldbach.Ogp12ErdosDistinct.Counting
import Conjectures.Goldbach.Ogp12ErdosDistinct.HalfArea
import Conjectures.Goldbach.Ogp12ErdosDistinct.LocalDensity

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter Topology
noncomputable section

lemma log_large (a : ℝ) : ∀ᶠ X : ℝ in atTop, a ≤ Real.log X :=
  Real.tendsto_log_atTop.eventually (eventually_ge_atTop a)

lemma power_saving {b : ℝ} (hb : b < 1) (C : ℝ) (k j : ℕ) :
    ∀ᶠ X : ℝ in atTop, C * Real.log X ^ k * X ^ b ≤ X / Real.log X ^ j := by
  have ht : Tendsto (fun X : ℝ => C * (Real.log X ^ (k + j) / X ^ (1 - b))) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.rpow_natCast] using (tendsto_const_nhds (x := C)).mul
      (isLittleO_log_rpow_rpow_atTop (↑(k + j)) (by linarith : 0 < 1 - b)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 0, log_large 1, (tendsto_order.mp ht).2 1 zero_lt_one]
    with X hx hl he
  have hl' : 0 < Real.log X := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, pow_add,
    Real.rpow_sub hx, Real.rpow_one, lt_div_iff₀ (by positivity)] at he
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) he.le

lemma main_nonneg {X : ℝ} (hX : 0 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    0 ≤ mainTerm X q c :=
  mul_nonneg (density_nonneg hq c) (area_zero.symm.le.trans (area_mono hX))

lemma main_mono {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : Monotone (fun y => mainTerm y q c) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left (area_mono h) (density_nonneg hq c)

def total (X : ℝ) (q c : ℕ) := mass X q c + density q c * Real.pi * X

lemma total_nonneg {X : ℝ} (hX : 0 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    0 ≤ total X q c := add_nonneg (mass_nonneg _ _ _)
      (mul_nonneg (mul_nonneg (density_nonneg hq c) Real.pi_pos.le) hX)

lemma err_le_total {X y : ℝ} {q : ℕ} (hq : 1 ≤ q) (c : ℕ) (hy : 0 ≤ y) (hyX : y ≤ X) :
    err y q c ≤ total X q c := by
  rw [err, total]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mass_nonneg _ _ _), abs_of_nonneg (main_nonneg hy hq c)]
  refine add_le_add (mass_mono q c hyX) ((main_mono hq c hyX).trans ?_)
  change density q c * area X ≤ density q c * Real.pi * X
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (density_nonneg hq c)
  simpa only [area_zero, sub_zero] using area_increment le_rfl (hy.trans hyX)

def majorantConst := 16 + psi 1 * Real.pi

lemma majorantConst_pos : 0 < majorantConst := by
  have := psi_one.1
  unfold majorantConst
  positivity

lemma total_le {X : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X) {q : ℕ}
    (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X) (c : ℕ) :
    total X q c ≤ majorantConst * Real.log X ^ 2 * X * (tau q ^ 4 / q) := by
  have ht := one_le_tau hq
  have hψ := psi_one.1
  have hx : 0 < X := by linarith
  have ht' : 0 < tau q := by linarith
  have hπ := Real.pi_pos
  have hl' : 0 < Real.log X := by linarith
  rw [total, majorantConst, add_mul, add_mul, add_mul]
  refine add_le_add ((mass_le hX hL hq hqX c).trans ?_) ?_
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))
      (by positivity)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (density_le hq c)
      Real.pi_pos.le) hx.le).trans ?_
    calc
      _ = psi 1 * Real.pi * 1 * X * (tau q ^ 4 / q) := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ hL

lemma tau_submul (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  rw [Nat.divisors_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr Finset.card_mul_le

lemma harmonic_step (R k : ℕ) : (∑ n ∈ Icc 1 R, tau n ^ (k + 1) / n) ≤
    (∑ n ∈ Icc 1 R, tau n ^ k / n) ^ 2 := by
  let S := Icc 1 R
  let prodIndex (p : ℕ × ℕ) := p.1 * p.2
  let weight (n : ℕ) := tau n ^ k / n
  have hw (n : ℕ) : 0 ≤ weight n := by unfold weight tau; positivity
  have hcard (n : ℕ) (hn : n ∈ S) : n.divisors.card ≤
      ((S ×ˢ S).filter fun p => prodIndex p = n).card := by
    have hmem {d : ℕ} (hd : d ∈ n.divisors) : d ∈ S := mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd (mem_Icc.mp hn).1
        (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hn).2⟩
    refine card_le_card_of_injOn (fun d => (d, n / d)) (fun d hd => ?_)
      (fun _ _ _ _ he => congrArg Prod.fst he)
    have hd' := Nat.dvd_of_mem_divisors hd
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hmem hd, hmem (Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd hd', (Nat.mem_divisors.mp hd).2⟩)⟩, Nat.mul_div_cancel' hd'⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ S ×ˢ S with prodIndex p = n, weight n := by
      refine sum_le_sum fun n hn => ?_
      rw [sum_const, nsmul_eq_mul, pow_succ', mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard n hn)) (hw n)
    _ = ∑ p ∈ S ×ˢ S with prodIndex p ∈ S, weight (prodIndex p) :=
      sum_fiberwise_eq_sum_filter' _ _ prodIndex weight
    _ ≤ ∑ p ∈ S ×ˢ S, weight p.1 * weight p.2 := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hw _)).trans ?_
      refine sum_le_sum fun p _ => ?_
      dsimp only [weight, prodIndex]
      rw [div_mul_div_comm, Nat.cast_mul, ← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold tau; positivity)
        (tau_submul _ _) _) (by positivity)
    _ = _ := by rw [sum_product, sq, sum_mul_sum]

lemma harmonic_majorant {R : ℕ} (_hR : 1 ≤ R) (k : ℕ) :
    ∑ n ∈ Icc 1 R, tau n ^ k / n ≤ (1 + Real.log R) ^ (2 ^ k : ℕ) := by
  induction k with
  | zero =>
    simpa only [pow_zero, pow_one, one_div, harmonic_eq_sum_Icc, Rat.cast_sum,
      Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log R
  | succ k ih =>
    rw [pow_succ 2, pow_mul]
    exact (harmonic_step R k).trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ => by unfold tau; positivity) ih 2)

lemma weighted_total {X : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X)
    (C : ℝ) (k : ℕ) (hk : C + 4 ≤ k) (N : ℕ) (hN : 1 ≤ N) (hNX : (N : ℝ) ≤ X)
    (c : ℕ → ℕ) :
    ∑ q ∈ Icc 1 N, tau q ^ C * total X q (c q) ≤
      majorantConst * Real.log X ^ 2 * X * (1 + Real.log X) ^ (2 ^ k : ℕ) := by
  have hx : 0 < X := by linarith
  have hc := majorantConst_pos
  have hl : 0 < Real.log X := by linarith
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    _ ≤ majorantConst * Real.log X ^ 2 * X * ∑ q ∈ Icc 1 N, tau q ^ k / q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq, hqN⟩ := mem_Icc.mp hq
      have ht := one_le_tau hq
      have ht' : 0 < tau q := by linarith
      refine (mul_le_mul_of_nonneg_left (total_le hX hL hq ((Nat.cast_le.mpr hqN).trans hNX) (c q))
        (by positivity : 0 ≤ tau q ^ C)).trans ?_
      rw [mul_left_comm, ← mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_add ht', Real.rpow_natCast, Real.rpow_ofNat] using
        Real.rpow_le_rpow_of_exponent_le ht hk
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (harmonic_majorant hN k).trans (pow_le_pow_left₀
        (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
        (by linarith [Real.log_le_log hn hNX]) _)

theorem moments (C : ℝ) : ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ X →
    ∀ c : ℕ → ℕ, ∑ q ∈ Icc 1 N, tau q ^ C * total X q (c q) ≤ X * Real.log X ^ k := by
  let d := ⌈C + 4⌉₊
  let m := 2 ^ d
  refine ⟨1 + 2 + m, ?_⟩
  filter_upwards [eventually_ge_atTop 1, log_large 1, log_large (majorantConst * 2 ^ m)]
    with X hx hl hlarge
  intro N hN hNX c
  have hx' : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  have hc := majorantConst_pos
  refine (weighted_total hx hl C d (Nat.le_ceil _) N hN hNX c).trans ?_
  calc
    _ ≤ majorantConst * Real.log X ^ 2 * X * (2 * Real.log X) ^ m := by gcongr; linarith
    _ = X * (majorantConst * 2 ^ m) * Real.log X ^ 2 * Real.log X ^ m := by rw [mul_pow]; ring
    _ ≤ X * Real.log X * Real.log X ^ 2 * Real.log X ^ m := by gcongr
    _ = _ := by rw [pow_add, pow_add, pow_one]; ring

theorem total_moment : ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ X →
    ∀ c : ℕ → ℕ, ∑ q ∈ Icc 1 N, total X q (c q) ≤ X * Real.log X ^ k := by
  simpa only [Real.rpow_zero, one_mul] using moments 0

lemma modulus_range {X θ : ℝ} (hX : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    1 ≤ ⌊X ^ θ⌋₊ ∧ (⌊X ^ θ⌋₊ : ℝ) ≤ X := by
  have h := Real.one_le_rpow hX hθ
  exact ⟨Nat.le_floor (by simpa using h), (Nat.floor_le (zero_le_one.trans h)).trans
    ((Real.rpow_le_rpow_of_exponent_le hX hθ').trans_eq (Real.rpow_one X))⟩

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
