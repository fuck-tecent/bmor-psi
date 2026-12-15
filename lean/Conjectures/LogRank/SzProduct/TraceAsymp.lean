import Conjectures.LogRank.SzProduct.TraceScales

/- Uniform numerical absorption at the end of Song–Zhang, Lemma 3.13.
The scale-count, information and potential bounds are uniform in the rank
d of the signed matrix, provided that 1 ≤ d ≤ n+1. -/
namespace SZC.Trace
open Real Filter
noncomputable section

def k (n : ℕ) := 10^4 * (n:ℝ)^(1/3:ℝ)
def A (d : ℕ) :=
  let L := Gram.levels d
  (L+1:ℝ)*(Gram.logCap d L + 3)

def B (n d : ℕ) :=
  let L := Gram.levels d
  (4+4*(17/4)*(2*(4*scale n (k n)*L)))*Real.log ((n:ℝ)+2)

def C (d : ℕ) := 40*(A d+4)*Real.log (2+A d*d)

variable {n d : ℕ}

lemma k_cube (n : ℕ) : (k n)^3 = 10^12 * (n:ℝ) := by
  rw [k,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (1/3:ℝ) * (↑(3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  ring

lemma k_bounds (hn : 10^24 ≤ n) : 1 ≤ k n ∧ (k n)^2 ≤ (n:ℝ) := by
  have hn' : (10:ℝ)^24 ≤ n := by exact_mod_cast hn
  have hk : 0 ≤ k n := by unfold k; positivity
  have hh : (10:ℝ)^12 ≤ k n := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hk (by decide : 3 ≠ 0)).mp
    rw [k_cube]
    linarith only [hn']
  refine ⟨by linarith only [hh], ?_⟩
  have h := mul_le_mul_of_nonneg_right hh (sq_nonneg (k n))
  linarith only [k_cube n,h]

lemma A_nonneg (d : ℕ) : 0 ≤ A d := by
  have h : 0 ≤ Gram.logCap d (Gram.levels d) := by
    unfold Gram.logCap
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  unfold A
  positivity

lemma C_nonneg (d : ℕ) : 0 ≤ C d := by
  have ha := A_nonneg d
  have hl : 0 ≤ Real.log (2+A d*d) := Real.log_nonneg
    ((show (1:ℝ) ≤ 2 by norm_num).trans (le_add_of_nonneg_right (by positivity)))
  unfold C
  positivity

lemma B_nonneg (n d : ℕ) : 0 ≤ B n d := by
  have hl : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg
    ((show (1:ℝ) ≤ 2 by norm_num).trans (le_add_of_nonneg_left (by positivity)))
  unfold B scale k
  positivity

lemma A_upper (hn : 3 ≤ n) (hd : 0 < d) (hle : d ≤ n+1) :
    A d ≤ 360 * Real.log (2*(n:ℝ))^2 := by
  have hl := one_le_log2n hn
  have h1 : (Gram.levels d:ℝ)+1 ≤ 9*Real.log (2*(n:ℝ)) := by
    linarith only [hl,levels_upper hn hd hle]
  have h2 : Gram.logCap d (Gram.levels d) + 3 ≤ 40*Real.log (2*(n:ℝ)) := by
    linarith only [hl, logCap_upper hn hd hle]
  have hh : 0 ≤ Gram.logCap d (Gram.levels d) := Real.log_nonneg
    (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)

lemma C_upper (hn : 3 ≤ n) (hd : 0 < d) (hle : d ≤ n+1) :
    C d ≤ 110000 * Real.log (2*(n:ℝ))^3 := by
  let x := 2*(n:ℝ)
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 6 ≤ x := by unfold x; linarith only [hn']
  have hd' : (d:ℝ) ≤ x := by
    unfold x
    exact_mod_cast (show d ≤ 2*n by omega)
  have hl : 1 ≤ Real.log x := one_le_log2n hn
  have ha := A_nonneg d
  have hu : A d ≤ 360 * Real.log x ^ 2 := A_upper hn hd hle
  have hb : A d + 4 ≤ 364 * Real.log x ^ 2 := by
    linarith only [hu,one_le_pow₀ hl (n:=2)]
  have hlog : Real.log x ≤ x :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  have hp : 2 + A d*d ≤ x^7 := by
    have hA : A d ≤ 360 * x^2 := hu.trans (by gcongr)
    have hB := mul_le_mul hA hd' (Nat.cast_nonneg _) (by positivity)
    have hx4 : (6:ℝ)^4 ≤ x^4 := pow_le_pow_left₀ (by norm_num) hx _
    have hx3 : 1 ≤ x^3 := one_le_pow₀ (by linarith only [hx])
    linarith only [hB, hx3, mul_le_mul_of_nonneg_right hx4 (show 0 ≤ x^3 by positivity)]
  have hc := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hc
  have hℓ : 0 ≤ Real.log (2 + A d*d) := Real.log_nonneg
    ((show (1:ℝ) ≤ 2 by norm_num).trans (le_add_of_nonneg_right (by positivity)))
  norm_num at hc
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 40 by norm_num))
    hc hℓ (by positivity)).trans ?_
  change _ ≤ 110000 * Real.log x ^ 3
  linarith only [show 0 ≤ Real.log x ^ 3 by positivity]

lemma B_upper (hn : 3 ≤ n) (hd : 0 < d) (hle : d ≤ n+1) (hk : 1 ≤ k n) :
    B n d ≤ 36000000 * k n * Real.log (2*(n:ℝ))^4 := by
  let y := Real.log (2*(n:ℝ))
  have hy : 1 ≤ y := one_le_log2n hn
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : scale n (k n) ≤ 33000 * k n * y^2 := scale_upper hn hk
  have hl : (Gram.levels d:ℝ) ≤ 8*y := levels_upper hn hd hle
  have hb : 4 + 4*(17/4)*(2*(4*scale n (k n)*Gram.levels d)) ≤
      36000000 * k n * y^3 := by
    have h := mul_le_mul ht hl (Nat.cast_nonneg _) (by positivity)
    have hu := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (n:=3) hy)
    linarith only [h,hu]
  have hℓ : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith)
  have hc : Real.log ((n:ℝ)+2) ≤ y := Real.log_le_log (by positivity) (by linarith)
  exact (mul_le_mul hb hc hℓ (by positivity)).trans_eq (by change _ = 36000000*k n*y^4; ring)

private lemma eventual_log :
    ∀ᶠ n : ℕ in atTop, Real.log (2*(n:ℝ))^3 ≤ (n:ℝ) / 10^17 := by
  have h := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/10^18)
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually h,eventually_ge_atTop 3] with n hh hn
  have hlog := one_le_log2n hn
  change ‖(Real.log (2*(n:ℝ)))^(3:ℝ)‖ ≤ 1/10^18 * ‖(2*(n:ℝ))^(1:ℝ)‖ at hh
  rw [Real.rpow_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), show (3:ℝ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast] at hh
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) n]

lemma tail_cost (hn : 3 ≤ n) (hd : 0 < d) (hle : d ≤ n+1)
    (hl : Real.log (2*(n:ℝ))^3 ≤ (n:ℝ) / 10^17) :
    C d * (((Gram.cut d (Gram.levels d))^2)⁻¹ * (16*d*(n:ℝ)⁻¹^10)) ≤ 1 := by
  have hC := (C_upper hn hd hle).trans
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 110000))
  have hd' : (d:ℝ) ≤ 2*n := by exact_mod_cast (show d ≤ 2*n by omega)
  have hc := Gram.cut_pos hd (Gram.levels d)
  have hcut := (Gram.cut_inv hd).trans
    (show (2:ℝ)^13 * d^4 ≤ 2^13 * (2*(n:ℝ))^4 by gcongr)
  rw [← inv_pow]
  calc
    _ ≤ (110000 * ((n:ℝ) / 10^17)) *
        (((2:ℝ)^13 * (2*(n:ℝ))^4)^2 * (16*(2*(n:ℝ))*(n:ℝ)⁻¹^10)) := by gcongr
    _ ≤ 1 := by
      have h : (0:ℝ) < n := by positivity
      field_simp
      norm_num

lemma budget_all (hn : 3 ≤ n) (hd : 0 < d) (hle : d ≤ n+1) (hk : 1 ≤ k n) :
    2*(140*k n*Real.log (2*(n:ℝ))) + (8*(C d*B n d)+4*(C d*fee n (k n))+12) +
      Real.log 2 ≤ SZC.bound (4*10^17) n := by
  let y := Real.log (2*(n:ℝ))
  have hy : 1 ≤ y := one_le_log2n hn
  have hC : C d ≤ 110000*y^3 := C_upper hn hd hle
  have hB : B n d ≤ 36000000 * k n * y^4 := B_upper hn hd hle hk
  have hF : fee n (k n) ≤ 18 * k n * y^2 := fee_upper hn hk
  have hCB := mul_le_mul hC hB (B_nonneg n d) (by positivity)
  have hCF := mul_le_mul hC hF (fee_nonneg _ (zero_le_one.trans hk)) (by positivity)
  have h5 : k n * y^5 ≤ k n * y^7 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide)) (by positivity)
  have h1 : k n * y ≤ k n * y^7 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hy (by decide)) (by positivity)
  have h0 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hy (n:=7))
  have he : SZC.bound (4*10^17) n = 4*10^13 * k n * y^7 := by
    unfold SZC.bound k y
    ring
  rw [he]
  change 2*(140*k n*y) + (8*(C d*B n d)+4*(C d*fee n (k n))+12) + Real.log 2 ≤ _
  linarith only [hCB,hCF,h5,h1,h0,Real.log_two_lt_d9]

theorem asymptotic :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ n : ℕ in atTop,
      256 ≤ n ∧ 1 ≤ k n ∧ (k n)^2 ≤ (n:ℝ) ∧ 10^12*(n:ℝ) ≤ (k n)^3 ∧
      ∀ d : ℕ, 0 < d → d ≤ n+1 →
        C d * (((Gram.cut d (Gram.levels d))^2)⁻¹ * (16*d*(n:ℝ)⁻¹^10)) ≤ 1 ∧
        2*(140*k n*Real.log (2*(n:ℝ))) + (8*(C d*B n d)+4*(C d*fee n (k n))+12) +
          Real.log 2 ≤ SZC.bound T n := by
  refine ⟨4*10^17, by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (10^24:ℕ),eventual_log] with n hn hl
  obtain ⟨hk,hk2⟩ := k_bounds hn
  have hn' : 3 ≤ n := (by norm_num : 3 ≤ (10:ℕ)^24).trans hn
  refine ⟨(by norm_num : 256 ≤ (10:ℕ)^24).trans hn, hk, hk2, (k_cube n).ge, ?_⟩
  exact fun _ hd hle => ⟨tail_cost hn' hd hle hl,budget_all hn' hd hle hk⟩

end
end SZC.Trace
