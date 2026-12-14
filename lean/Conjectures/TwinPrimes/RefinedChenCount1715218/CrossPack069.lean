import Conjectures.TwinPrimes.RefinedChenCount1715218.LirawPack068
import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack023
import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack055

open Filter Finset Real
open scoped Classical

namespace Chen1715.Li

noncomputable section

 
def auxiliaryScale (x : ℝ) : ℕ :=
  ⌊x^(6/10^10 : ℝ)⌋₊

def smoothY (x : ℝ) : ℝ :=
  x^(1/10^10 : ℝ)

def smoothZ (x : ℝ) : ℝ :=
  x^(45/10^11 : ℝ)

def frequencyCutoff (x : ℝ) (M Q R S : ℕ) : ℕ :=
  ⌊smoothY x * (Q : ℝ) * ((R * S : ℕ) : ℝ)^2 / M⌋₊

private theorem eventually_nat_rpow_ge {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C ≤ (X : ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

 
theorem eventually_auxiliaryScale_bounds :
    ∀ᶠ X : ℕ in atTop,
      1 < auxiliaryScale X ∧ (auxiliaryScale X : ℝ) ≤ (X : ℝ)^(1/10^9 : ℝ) ∧
      ∀ e ∈ High.aux (auxiliaryScale X),
        auxiliaryScale X ≤ e ∧ (X : ℝ)^(55/10^11 : ℝ) ≤ e ∧
          (e : ℝ) ≤ (X : ℝ)^(65/10^11 : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_nat_rpow_ge (show 0 < (5/10^11 : ℝ) by norm_num) 2,
    eventually_nat_rpow_ge (show 0 < (55/10^11 : ℝ) by norm_num) 2]
    with X hX hstep hbase
  let x : ℝ := X
  let E := auxiliaryScale x
  have hx1 : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hEup : (E : ℝ) ≤ x^(6/10^10 : ℝ) := Nat.floor_le (by positivity)
  have hElo : x^(55/10^11 : ℝ) ≤ (E : ℝ) := by
    have hf : x^(6/10^10 : ℝ) < (E : ℝ) + 1 := Nat.lt_floor_add_one _
    have hh : 2 * x^(55/10^11 : ℝ) ≤ x^(6/10^10 : ℝ) := by
      rw [show (6/10^10 : ℝ) = 5/10^11 + 55/10^11 by norm_num, Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_right hstep (by positivity)
    change 2 ≤ x^(55/10^11 : ℝ) at hbase
    linarith
  have hE : 1 < E := by
    have hh : (2 : ℝ) ≤ E := hbase.trans hElo
    exact_mod_cast hh
  refine ⟨hE, hEup.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)), ?_⟩
  intro e he
  rw [High.aux, ite_eq_right (by omega : E ≠ 1)] at he
  obtain ⟨heL, heU⟩ := mem_Ioc.mp (mem_filter.mp he).1
  have heU' : (e : ℝ) ≤ 2 * E := by exact_mod_cast heU
  refine ⟨heL.le, hElo.trans (by exact_mod_cast heL.le), heU'.trans ?_⟩
  calc
    _ ≤ 2 * x^(6/10^10 : ℝ) := by gcongr
    _ ≤ _ := by
      rw [show (65/10^11 : ℝ) = 5/10^11 + 6/10^10 by norm_num, Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_right hstep (by positivity)

set_option maxHeartbeats 1000000 in

 
theorem eventually_li_ranges (P : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {M N Q R S : ℕ} {q r s : ℝ},
      let t := Real.log (N : ℝ) / Real.log (X : ℝ)
      1 ≤ Q → 1 ≤ R → 1 ≤ S → 4 ≤ N → N ≤ M → M * N ≤ X →
      (X : ℝ) ≤ 4 * (M : ℝ) * N * (Real.log (X : ℝ))^P →
      333/1000 ≤ t → t ≤ 1/2 →
      Weight.Shape t q r s →
      s ≤ 1 - 2*t →
      t/2 + q/2 + 4*(r+s) - s/2 + 1/10^8 ≤ 1 →
      t + q/2 + (5/2)*(r+s) - s/4 + 1/10^8 ≤ 1 →
      (Q : ℝ) ≤ (X : ℝ)^q → (R : ℝ) ≤ (X : ℝ)^r → (S : ℝ) ≤ (X : ℝ)^s →
      (X : ℝ)^(1/2-1/10^14 : ℝ) ≤ ((8 * Q * R * S : ℕ) : ℝ) →
      ∀ e ∈ High.aux (auxiliaryScale X),
        RangesE X (smoothY X) (smoothZ X) e M N Q R S (frequencyCutoff X M Q R S) := by
  have hlog : ∀ᶠ X : ℕ in atTop, (4 : ℝ) * Real.log (X : ℝ)^P ≤ (X : ℝ)^(1/10^11 : ℝ) := by
    have ht := ((isLittleO_log_rpow_rpow_atTop (P : ℝ)
      (by norm_num : (0 : ℝ) < 1/10^11)).const_mul_left 4).eventuallyLE
    have hn := tendsto_natCast_atTop_atTop.eventually ht
    filter_upwards [hn, eventually_ge_atTop (1 : ℕ)] with X hx hX
    have hnn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
    exact hx
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog, eventually_auxiliaryScale_bounds,
    eventually_nat_rpow_ge (show 0 < (1/2 : ℝ) by norm_num) 16,
    eventually_nat_rpow_ge (show 0 < (1/10^8 : ℝ) by norm_num) 16,
    eventually_nat_rpow_ge (show 0 < (45/10^11 : ℝ) by norm_num) 768]
    with X hX hlog hAux h16 h8small h768
  intro M N Q R S q r s t hQ hR hS hN hNM hMN hLow htL htU hshape hLiS hLi8 hLi5 hq hr hs
    hhigh e he
  let x : ℝ := X
  let T : ℝ := (R : ℝ) * S
  let κ : ℝ := 1/10^11
  let ell : ℝ := 55/10^11
  let u : ℝ := 65/10^11
  let y : ℝ := 1/10^10
  let z : ℝ := 45/10^11
  have hx1 : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hx2 : 1 < x := by unfold x; exact_mod_cast (show 1 < X by omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM : 1 ≤ M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hNpow : x ^ t = (N : ℝ) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
    dsimp [x, t]
    rw [div_mul_cancel₀ _ (Real.log_pos hx2).ne', Real.exp_log hNr]
  have hMpow : x^(1 - t - κ) ≤ M := by
    have hl : x ≤ (M : ℝ) * N * x^κ := by
      calc
        _ ≤ 4 * (M : ℝ) * N * (Real.log x)^P := hLow
        _ = (M : ℝ) * N * (4 * (Real.log x)^P) := by ring
        _ ≤ _ := by gcongr
    apply le_of_mul_le_mul_right _ (show 0 < x^(t+κ) by positivity)
    rw [← Real.rpow_add hx0, show 1 - t - κ + (t + κ) = 1 by ring, Real.rpow_one,
      Real.rpow_add hx0, hNpow, ← mul_assoc]
    exact hl
  have hTR : 1 ≤ T := by
    unfold T
    exact_mod_cast Nat.mul_pos hR hS
  have hT0 : 0 < T := zero_lt_one.trans_le hTR
  have hTpow : T ≤ x^(r + s) := by
    rw [Real.rpow_add hx0]
    exact mul_le_mul hr hs (Nat.cast_nonneg _) (by positivity)
  have heL : x^ell ≤ (e : ℝ) := (hAux.2.2 e he).2.1
  have heU : (e : ℝ) ≤ x^u := (hAux.2.2 e he).2.2
  have he0r : (0 : ℝ) < e := (by positivity : (0 : ℝ) < x^ell).trans_le heL
  have he1 : 1 ≤ e := by exact_mod_cast he0r
  have hQ0 : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hNhi : N ≤ X := by simpa using (Nat.mul_le_mul_right N hM).trans hMN
  have hY : smoothY x = x^y := rfl
  have hZ : smoothZ x = x^z := rfl
  have hpow {a b : ℝ} (hab : a ≤ b) : x^a ≤ x^b :=
    Real.rpow_le_rpow_of_exponent_le hx1 hab
  have hTlo : x^(2/10^8 : ℝ) ≤ T := by
    have hqx : (Q : ℝ) ≤ x^(1/2 - 1/10^7 : ℝ) :=
      hq.trans (hpow (by linarith [hshape.short]))
    have hh : x^(3/10^8 : ℝ) * x^(1/2 - 1/10^7 : ℝ) ≤
        (8 * T) * x^(1/2 - 1/10^7 : ℝ) := by
      calc
        _ = x^(3/10^8 + (1/2 - 1/10^7) : ℝ) := (Real.rpow_add hx0 _ _).symm
        _ ≤ x^(1/2 - 1/10^14 : ℝ) := hpow (by norm_num)
        _ ≤ (8 : ℝ) * T * Q := by
          push_cast at hhigh
          unfold T
          linarith [show (8 : ℝ) * ((R : ℝ) * S) * Q = 8 * Q * R * S by ring]
        _ ≤ _ := by gcongr
    have heq := le_of_mul_le_mul_right hh (show 0 < x^(1/2 - 1/10^7 : ℝ) by positivity)
    have h8' : (8 : ℝ) ≤ x^(1/10^8 : ℝ) := (by norm_num : (8 : ℝ) ≤ 16).trans h8small
    apply le_of_mul_le_mul_right _ (show 0 < x^(1/10^8 : ℝ) by positivity)
    calc
      _ = x^(3/10^8 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
      _ ≤ 8 * T := heq
      _ ≤ _ := by
        rw [mul_comm (8 : ℝ) T]
        exact mul_le_mul_of_nonneg_left h8' hT0.le
  refine ⟨hM, by omega, hQ, hR, hS, he1, heU.trans (hpow (by norm_num [u])),
    by rw [hY]; exact Real.one_le_rpow hx1 (by norm_num [y]),
    by rw [hY, hZ]; exact hpow (by norm_num [y, z]), ?_, by exact_mod_cast hNhi, ?_, ?_,
    ?_, (by unfold frequencyCutoff smoothY; exact Nat.floor_le (by positivity)), ?_, ?_, ?_, ?_⟩
  · rw [← hNpow]
    exact hpow (by linarith)
  · have hqe : (Q : ℝ) * e ≤ (N : ℝ) := by
      calc
        _ ≤ x^q * x^u := mul_le_mul hq heU he0r.le (by positivity)
        _ = x^(q+u) := (Real.rpow_add hx0 _ _).symm
        _ ≤ x^t := hpow (by unfold u; linarith [hshape.short])
        _ = _ := hNpow
    exact_mod_cast hqe
  · intro _
    have hxsmall : (2 : ℝ) ≤ x^(1/10^8 : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ 16).trans h8small
    have hh : 2 * x^(1/10^8 : ℝ) ≤ T^2 := by
      calc
        _ ≤ x^(1/10^8 : ℝ) * x^(1/10^8 : ℝ) :=
          mul_le_mul_of_nonneg_right hxsmall (by positivity)
        _ = x^(2/10^8 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
        _ ≤ T := hTlo
        _ ≤ _ := by nlinarith
    change x^(1/10^8 : ℝ) ≤ ((R * S : ℕ) : ℝ)^2 / 2
    push_cast
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact (mul_comm _ _).le.trans hh
  · change 16 * ((R * S : ℕ) : ℝ)^2 ≤ x
    push_cast
    have hTquarter : T ≤ x^(1/4 : ℝ) := hTpow.trans (hpow hshape.linked)
    calc
      _ ≤ x^(1/2 : ℝ) * (x^(1/4 : ℝ))^2 := by
        exact mul_le_mul h16 (pow_le_pow_left₀ hT0.le hTquarter 2) (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast (x^(1/4 : ℝ)) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        norm_num
  · rw [hY]
    calc
      _ = (N : ℝ) * (768 * x^y) := by ring
      _ ≤ (N : ℝ) * x^ell := by
        apply mul_le_mul_of_nonneg_left _ hNr.le
        have hdiff : (ell - y) = (45/10^11 : ℝ) := by norm_num [ell, y]
        have hh := mul_le_mul_of_nonneg_right h768 (show 0 ≤ x^y by positivity)
        rwa [← hdiff, ← Real.rpow_add hx0, sub_add_cancel] at hh
      _ ≤ _ := mul_le_mul (by exact_mod_cast hNM) heL (by positivity) hMr.le
  · rw [hZ, ← hNpow]
    calc
      _ ≤ x^t * x^s * x^z := by gcongr
      _ = x^(t+s+z) := by simp only [Real.rpow_add hx0]
      _ ≤ x^((1-t-κ)+ell) := hpow (by unfold z κ ell; linarith)
      _ = x^(1-t-κ) * x^ell := Real.rpow_add hx0 _ _
      _ ≤ _ := mul_le_mul hMpow heL (by positivity) hMr.le
  · rw [hZ]
    calc
      _ ≤ x^q * (x^r)^8 * (x^s)^7 * (x^z)^2 * (x^u)^7 := by gcongr
      _ = x^(q+r*8+s*7+z*2+u*7) := by
        simp only [Real.rpow_add hx0, Real.rpow_mul hx0.le]
        norm_num [Real.rpow_ofNat]
      _ ≤ x^((1-t-κ)*2+t) := hpow (by unfold κ z u; linarith)
      _ = (x^(1-t-κ))^2 * N := by rw [Real.rpow_add hx0, hNpow, Real.rpow_mul hx0.le, Real.rpow_two]
      _ ≤ _ := by gcongr
  · rw [hZ]
    have hsqrt : Real.sqrt (S : ℝ) ≤ x^(s/2) := by
      apply (Real.sqrt_le_sqrt hs).trans_eq
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      congr 1
      ring
    calc
      _ ≤ x^q * (x^r)^5 * (x^s)^4 * x^(s/2) * (x^z)^2 * (x^u)^7 := by gcongr
      _ = x^(q+r*5+s*4+s/2+z*2+u*7) := by
        simp only [Real.rpow_add hx0, Real.rpow_mul hx0.le]
        norm_num [Real.rpow_ofNat]
      _ ≤ x^((1-t-κ)*2) := hpow (by unfold κ z u; linarith)
      _ = (x^(1-t-κ))^2 := by rw [Real.rpow_mul hx0.le, Real.rpow_two]
      _ ≤ _ := by gcongr

end

end Chen1715.Li
