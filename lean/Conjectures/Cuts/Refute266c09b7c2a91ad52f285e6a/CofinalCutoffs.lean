import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.AnalyticErrorScales
import Mathlib.Tactic.Ring

open Filter
namespace SignedArcs

theorem eventual_frozen_cutoff_fit (B : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ K : ℝ,
      Real.exp ((Real.log X)^(1/5:ℝ)/2)≤K →
      K≤Real.exp ((Real.log X)^(1/5:ℝ)) →
      let Q := ⌊Real.log X^B⌋₊
      1≤Q ∧ (Q:ℝ)≤K ∧ (Q:ℝ)^2≤2*K ∧ 2*K<X ∧ 4*K^2<X := by
  have h1 := Real.tendsto_log_atTop.eventually
    (eventual_power_le_stretched_exp ((2*B : ℕ):ℝ) (1/5) (1/2) 1
      (by norm_num) (by norm_num) (by norm_num))
  have h2 := eventually_stretched_exp_lt_power (1/5) 2 1 4 (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h1,h2,Real.tendsto_log_atTop.eventually_ge_atTop 1] with X h1 h2 hL K hlo hhi
  let Q := ⌊Real.log X^B⌋₊
  have hQ : 1≤Q := Nat.floor_pos.mpr (one_le_pow₀ hL)
  have hQr : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hQl := Nat.floor_le (pow_nonneg (zero_le_one.trans hL) B)
  have hK0 : 0<K := (Real.exp_pos _).trans_le hlo
  have hK1 : 1≤K := (Real.one_le_exp (by positivity)).trans hlo
  have h3 : (Q:ℝ)^2≤K := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQl _).trans
    rw [← pow_mul,mul_comm B]
    apply le_trans _ hlo
    simpa only [one_mul,Real.rpow_natCast,div_eq_mul_inv,mul_comm] using h1.le
  have h4 : 4*K^2<X := by
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0.le hhi 2) (by norm_num : (0:ℝ)≤4)
    apply he.trans_lt
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat,Real.rpow_one] using h2
  have hsep : 2*K<X := by
    have hh := mul_le_mul_of_nonneg_left hK1 (show 0≤K by positivity)
    nlinarith only [h4,hh,hK1]
  exact ⟨hQ,((le_mul_of_one_le_right (Nat.cast_nonneg Q) hQr).trans_eq (pow_two (Q:ℝ)).symm).trans h3,
    h3.trans (by linarith), hsep,h4⟩

theorem sparse_infinite_tail_floor_cutoff {M : ℕ} {K : ℝ}
    (hK : 1≤K) (hM : (M:ℝ)≤K^(1/10:ℝ)) (hk : 3≤K^(3/20:ℝ)) :
    2*M*⌊K^(1/4:ℝ)⌋₊≤⌊Real.sqrt K⌋₊ := by
  have hK0 : 0<K := zero_lt_one.trans_le hK
  have hprod : K^(1/10:ℝ)*K^(1/4:ℝ)=K^(7/20:ℝ) := by
    rw [← Real.rpow_add hK0]; norm_num
  rw [Nat.le_floor_iff (Real.sqrt_nonneg K)]
  push_cast
  calc _ ≤ 2*(K^(1/10:ℝ))*K^(1/4:ℝ) := by
          gcongr
          exact Nat.floor_le (by positivity)
       _ = 2*K^(7/20:ℝ) := by rw [mul_assoc,hprod]
       _ ≤ K^(3/20:ℝ)*K^(7/20:ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
       _ = _ := by rw [← Real.rpow_add hK0,Real.sqrt_eq_rpow]; norm_num

end SignedArcs
