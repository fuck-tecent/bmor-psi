import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchingMass
import Conjectures.Goldbach.KcOmegaNestedSieveBound.FiniteFactors

namespace KcNestedSieve

open Finset Filter
open scoped BigOperators Topology Classical

noncomputable section

lemma rectangle_support (X j n : ℕ) (hn : n ∈ Icc 1 (switchM X j * switchU X j))
    (hw : 0 < rectangleSequence (switchAlphaBox X j) (switchM X j) (switchL X j) (switchU X j) n) :
    ∃ a ∈ switchPairs X j, a.1 * a.2 = n := by
  have he := switch_rectangle_sum X j (fun v => if v = n then (1 : ℝ) else 0)
  rw [sum_eq_single n (fun x _ hx => by rw [if_neg hx, mul_zero])
    (fun h => (h hn).elim), if_pos rfl, mul_one] at he
  by_contra! h
  rw [sum_eq_zero (fun a ha => if_neg (h a ha))] at he
  linarith only [he, hw]

lemma divisor_card_bound {n k : ℕ} {Z Y : ℝ} (hn : 0 < n) (hZ : 1 ≤ Z)
    (hsmall : (n : ℝ) ≤ Y) (hcut : Y < Z ^ (k + 1))
    (hrough : ∀ p ∈ n.primeFactors, Z ≤ (p : ℝ)) :
    n.primeFactors.card ≤ k := by
  by_contra! h
  have hpow : Z ^ (k + 1) ≤ Z ^ n.primeFactors.card := pow_le_pow_right₀ hZ (by omega)
  have hprod : Z ^ n.primeFactors.card ≤ (∏ p ∈ n.primeFactors, (p : ℝ)) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => zero_le_one.trans hZ) hrough
  have hnP : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ (n : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  exact not_lt_of_ge (hpow.trans (hprod.trans (hnP.trans hsmall))) hcut

lemma switch_pair_rough {X j e p : ℕ} (hpair : (e, p) ∈ switchPairs X j)
    (hZ : (X : ℝ) ^ wideLow < zLower (X : ℝ) / 2)
    (hL : zLower (X : ℝ) / 2 ≤ (switchL X j : ℝ)) :
    ((X : ℝ) ^ wideLow) ^ (3 : ℕ) ≤ ((e * p : ℕ) : ℝ) ∧
      rough ((X : ℝ) ^ wideLow) (e * p) := by
  let Z := (X : ℝ) ^ wideLow
  obtain ⟨he, hpl, _, hc, hpp⟩ := mem_switchPairs.mp hpair
  obtain ⟨p₁, p₂, k, h₁, h₂, _, _, hk, hkrough, hprod⟩ := hc.factors
  have hpp' : Z ≤ (p : ℝ) := hZ.le.trans (hL.trans (Nat.cast_le.mpr hpl))
  have hz_pos : 0 ≤ Z := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have hZ₀ : Z ≤ zLower (X : ℝ) := by
    have hp : 0 ≤ zLower (X : ℝ) := by unfold zLower sieveLevel; positivity
    linarith
  have h₁Z := hZ₀.trans (mem_band_prime h₁).2.1
  have h₂Z := hZ₀.trans (mem_band_prime h₂).2.1
  refine ⟨?_, ?_⟩
  · rw [← hprod]
    simp only [Nat.cast_mul]
    calc
      Z ^ 3 = Z * Z * Z := by ring
      _ ≤ (p₁ : ℝ) * p₂ * p :=
        mul_le_mul (mul_le_mul h₁Z h₂Z hz_pos (Nat.cast_nonneg _)) hpp' hz_pos (by positivity)
      _ ≤ _ := by
        have h := le_mul_of_one_le_right (show 0 ≤ (p₁ : ℝ) * p₂ * p by positivity)
          (show 1 ≤ (k : ℝ) by exact_mod_cast hk)
        exact h.trans_eq (by ring)
  · intro q hq
    have hpr := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rw [← hprod] at hqd
    rcases hpr.dvd_mul.mp hqd with hqd | hqd
    · rcases hpr.dvd_mul.mp hqd with hqd | hqd
      · rcases hpr.dvd_mul.mp hqd with hqd | hqd
        · rwa [(Nat.prime_dvd_prime_iff_eq hpr (mem_band_prime h₁).1).mp hqd]
        · rwa [(Nat.prime_dvd_prime_iff_eq hpr (mem_band_prime h₂).1).mp hqd]
      · exact hZ₀.trans (switchCofactor_rough h₁ h₂ hkrough q
          (Nat.mem_primeFactors.mpr ⟨hpr, hqd, hk.ne'⟩))
    · rwa [(Nat.prime_dvd_prime_iff_eq hpr hpp).mp hqd]

lemma switch_log_comparison :
    ∀ᶠ X : ℕ in atTop,
      1 ≤ Real.log (X : ℝ) ∧ Real.log (X : ℝ) ≤ Real.log (switchN X : ℝ) ∧
        Real.log (switchN X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (20 : ℕ), h.eventually_ge_atTop 1] with X hX hL
  have hX₀ : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX₂ : 0 < (20 : ℝ) := by norm_num
  have hN : (switchN X : ℝ) = 20 * (X : ℝ) := by push_cast; rfl
  refine ⟨hL, Real.log_le_log hX₀ (by rw [hN]; linarith), ?_⟩
  rw [hN, Real.log_mul hX₂.ne' hX₀.ne']
  linarith only [Real.log_le_log hX₂ (Nat.cast_le.mpr hX)]

lemma pan_z_upper_for_switch :
    ∀ᶠ X : ℕ in atTop, (pan_z (switchN X) : ℝ) ≤ (switchN X : ℝ) ^ (1 / 4 : ℝ) + 1 := by
  filter_upwards [switch_log_comparison, eventually_ge_atTop (1 : ℕ)] with X hlog hX
  let N := switchN X
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hL : 1 ≤ Real.log (N : ℝ) := hlog.1.trans hlog.2.1
  have hD : (pan_D N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    unfold pan_D Taske724d7d203de1af512de02c5_level
    exact (Nat.floor_le (by positivity)).trans
      (div_le_self (by positivity) (one_le_pow₀ hL))
  have hS := Real.rpow_le_rpow (Nat.cast_nonneg (pan_D N)) hD
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [← Real.rpow_mul hn, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at hS
  unfold pan_z
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add hS le_rfl)

theorem switching_prime_scale (b : ℤ) :
    ∀ᶠ X : ℕ in atTop, ∀ j ∈ switchBoxes X, ∀ a ∈ switchPairs X j,
      let n := a.1 * a.2
      0 < n ∧ n.primeFactors.card ≤ 9 ∧ rough ((X : ℝ) ^ wideLow) n ∧
        ∀ d : ℕ, 0 < d → (pan_z (switchN X) : ℤ) ≤ b + (d : ℤ) * (n : ℤ) := by
  let A := (20 : ℝ) ^ (1 / 4 : ℝ) + (b.natAbs : ℝ) + 1
  filter_upwards [switch_box_scale, wideBand_eventually_contains, pan_z_upper_for_switch,
    ((tendsto_rpow_atTop wideLow_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    const_rpow_lt_rpow (a := 1) (c := wideLow * 10) (by norm_num [wideLow, lowPower, theta]) 20,
    const_rpow_lt_rpow (a := 1 / 4) (c := wideLow * 3) (by norm_num [wideLow, lowPower, theta]) A,
    eventually_ge_atTop (1 : ℕ)] with X hbox hwide hupper hZ hZ10 hZ3 hX
  simp only [Function.comp_apply] at hZ
  intro j hj a ha n
  have ha' := mem_switchPairs.mp (show (a.1, a.2) ∈ switchPairs X j by simpa only [Prod.eta] using ha)
  have hn : 0 < n := Nat.mul_pos (mem_Icc.mp ha'.1).1 ha'.2.2.2.2.pos
  have hgeom := hbox.2.1 j hj
  have hP := switch_pair_rough (show (a.1, a.2) ∈ switchPairs X j by simpa only [Prod.eta] using ha) hwide.1 hgeom.2.2.1
  have hX₀ : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  have hN : (switchN X : ℝ) = 20 * (X : ℝ) := by push_cast; rfl
  have hZcut : (switchN X : ℝ) < ((X : ℝ) ^ wideLow) ^ (10 : ℕ) := by
    rw [hN, ← Real.rpow_natCast, ← Real.rpow_mul hX₀]
    simpa only [Real.rpow_one, Nat.cast_ofNat] using hZ10
  have hPn : (n : ℝ) ≤ (switchN X : ℝ) := by
    rw [show n = a.1 * a.2 from rfl, Nat.cast_mul]
    exact (mul_le_mul (Nat.cast_le.mpr (mem_Icc.mp ha'.1).2) (Nat.cast_le.mpr ha'.2.2.1)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hgeom.1.product_le
  refine ⟨hn, divisor_card_bound hn (by linarith : 1 ≤ (X : ℝ) ^ wideLow) hPn hZcut hP.2, hP.2, ?_⟩
  intro d hd
  have hpan : (pan_z (switchN X) : ℝ) + (b.natAbs : ℝ) ≤ (n : ℝ) := by
    have hA₃ : (20 : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) + 1 + (b.natAbs : ℝ)
        ≤ A * (X : ℝ) ^ (1 / 4 : ℝ) := by
      unfold A
      have hpow := Real.one_le_rpow (Nat.cast_le.mpr hX) (by norm_num : 0 ≤ (1 / 4 : ℝ))
      nlinarith only [mul_nonneg (show 0 ≤ (b.natAbs : ℝ) + 1 by positivity) (sub_nonneg.mpr hpow)]
    have h := hupper.trans (le_of_lt (show (switchN X : ℝ) ^ (1 / 4 : ℝ) + 1 <
      (X : ℝ) ^ (wideLow * 3) - (b.natAbs : ℝ) by
      rw [hN, Real.mul_rpow (by norm_num) hX₀]
      linarith only [hA₃, hZ3]))
    have hN₃ := hP.1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX₀] at hN₃
    simp only [Nat.cast_ofNat] at hN₃
    change (X : ℝ) ^ (wideLow * 3) ≤ (n : ℝ) at hN₃
    linarith only [h, hN₃]
  have hb : -(b.natAbs : ℤ) ≤ b := by rcases Int.natAbs_eq b with h | h <;> omega
  have hn' : (n : ℤ) ≤ (d : ℤ) * (n : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left n hd
  have hcast : (pan_z (switchN X) : ℤ) + (b.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hpan
  linarith only [hcast, hb, hn']

end
end KcNestedSieve
