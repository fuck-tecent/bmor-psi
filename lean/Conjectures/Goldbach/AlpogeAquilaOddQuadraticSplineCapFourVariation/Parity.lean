import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.KernelBounds
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Exclusions
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.MediumTail
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.DustIntegral

noncomputable section

open Finset Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

def parityPoint (m : ℕ) (c a x : ℝ) :=
  ∑' k, if Odd (k+1+m) then scaledLayer k c a x else 0

def normalScale (c : ℝ) := normalizer (4/3)*c^(-(4/3) : ℝ)

theorem all_layer_finite {c : ℝ} (_hc : 0 < c) (x : ℝ) : ∃ N : ℕ,
    ∀ k ∉ range N, ∀ a : ℝ, scaledLayer k c a x = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (x/c)
  refine ⟨N,?_⟩
  intro k hk a
  have h : N ≤ k := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
  rw [scaledLayer, layer_vanish k (hN.trans_le (Nat.cast_le.mpr (by omega))),mul_zero]

theorem parity_identity (m : ℕ) {c : ℝ} (hc : 0 < c) (a x : ℝ) :
    2*parityPoint m c a x = hardDensity c a x + (-1:ℝ)^(m+1)*hardDensity c (-a) x := by
  obtain ⟨N,hN⟩ := all_layer_finite hc x
  have hpf (k : ℕ) (hk : k ∉ range N) : (if Odd (k+1+m) then scaledLayer k c a x else 0) = 0 := by simp [hN k hk]
  rw [parityPoint, tsum_eq_sum hpf, hardDensity_eq_sum hc, hardDensity_eq_sum hc,
    tsum_eq_sum (fun k hk ↦ hN k hk a), tsum_eq_sum (fun k hk ↦ hN k hk (-a)),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have he : (m+1)+(k+1) = (k+1+m)+1 := by omega
  have H : (-1:ℝ)^(m+1)*scaledLayer k c (-a) x =
      (-1:ℝ)^((k+1+m)+1)*scaledLayer k c a x := by
    simp only [scaledLayer, ← he, pow_add, show -a = (-1)*a by ring, mul_pow]
    ring
  rw [H]
  rcases Nat.even_or_odd (k+1+m) with h | h
  · have ho : Odd ((k+1+m)+1) := h.add_one
    rw [ite_eq_right (Nat.not_odd_iff_even.mpr h), ho.neg_one_pow]
    ring
  · have he' : Even ((k+1+m)+1) := h.add_one
    rw [ite_eq_left h, he'.neg_one_pow]
    ring

theorem parity_bounds (m : ℕ) {c : ℝ} (hc : 0 < c) (a x : ℝ) :
    hardDensity c a x-|hardDensity c (-a) x| ≤ 2*parityPoint m c a x ∧
    2*parityPoint m c a x ≤ hardDensity c a x+|hardDensity c (-a) x| := by
  rw [parity_identity m hc]
  have h : |(-1:ℝ)^(m+1)*hardDensity c (-a) x| = |hardDensity c (-a) x| := by simp
  exact ⟨by linarith [neg_abs_le ((-1:ℝ)^(m+1)*hardDensity c (-a) x)],
    by linarith [le_abs_self ((-1:ℝ)^(m+1)*hardDensity c (-a) x)]⟩

theorem parity_list (m : ℕ) {c a x : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hx : 0 < x) :
    (∑' k, if Odd (k+1+m) then listTerm k (floorWeight c (ENNReal.ofReal a)) x else 0) =
      ENNReal.ofReal (parityPoint m c a x) := by
  obtain ⟨N,hN⟩ := all_layer_finite hc x
  have hs : Summable (fun k ↦ if Odd (k+1+m) then scaledLayer k c a x else 0) := by
    apply summable_of_ne_finset_zero (s := range N)
    intro k hk
    simp [hN k hk]
  have hn (k : ℕ) : 0 ≤ (if Odd (k+1+m) then scaledLayer k c a x else 0) := by
    split <;> first | exact scaledLayer_nonneg _ hc ha _ | rfl
  rw [parityPoint,ENNReal.ofReal_tsum_of_nonneg hn hs]
  apply tsum_congr
  intro k
  split <;> simp [listTerm_scaled k hc ha hx]

theorem normalizer_four_thirds : (3/8:ℝ) ≤ normalizer (4/3) := by
  have hn := lowerRatio_le_normalizer (a := (4/3:ℝ)) (by norm_num) (x := 2) (by norm_num)
  have hc := mediumTail_initial (4/3) (x := 2) ⟨by norm_num,le_rfl⟩
  have hc' : 17/9 ≤ cumulative (4/3) 2 := by
    dsimp only [mediumTail] at hc
    linarith [Real.log_two_gt_d9]
  have htwo : (2:ℝ)^(4/3:ℝ) ≤ 13/5 := by
    by_contra! h
    have he : ((2:ℝ)^(4/3:ℝ))^3 = 16 := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    have hp := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 13/5) (by decide : (3:ℕ) ≠ 0)
    linarith
  have hxp : 2/5 ≤ Real.exp (-(8/9)) := by
    have h := Real.add_one_le_exp (1/9)
    have he : Real.exp (1/9) = Real.exp (-(8/9))*Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [he] at h
    nlinarith [mul_nonneg (Real.exp_pos (-(8/9))).le (sub_nonneg.mpr Real.exp_one_lt_d9.le)]
  have hquot : (17/9)/(13/5) ≤ ratio (4/3) 2 := by
    rw [ratio]
    apply div_le_div₀ (by linarith) hc' (by positivity) htwo
  have hpr := mul_le_mul hquot hxp (by norm_num) (ratio_pos (by norm_num) (by norm_num : (0:ℝ) < 2)).le
  dsimp only [lowerRatio,rate] at hn
  norm_num at hn
  linarith

theorem normalScale_floor {c : ℝ} (hc : 0 < c) (he : c ≤ 1/998) : 3739 ≤ normalScale c := by
  have hav : (9973:ℝ) ≤ (998:ℝ)^(4/3:ℝ) := by
    by_contra! hh
    have he' : ((998:ℝ)^(4/3:ℝ))^3 = 998^4 := by rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
    have hp := pow_lt_pow_left₀ hh (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 998) _) (by decide : (3:ℕ) ≠ 0)
    linarith
  have hr := Real.rpow_le_rpow_of_nonpos hc he (by norm_num : -(4/3:ℝ) ≤ 0)
  rw [one_div,Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num),inv_inv] at hr
  have hv := mul_le_mul normalizer_four_thirds (hav.trans hr) (by norm_num) (normalizer_pos (by norm_num) : 0 < normalizer (4/3)).le
  dsimp only [normalScale]
  linarith

theorem signed_hard_cap {c x : ℝ} (hc : 0 < c) (hx : 3*c ≤ x) :
    |hardDensity c (-(4/3)) x| ≤ 1/(3*x) := by
  rw [hardDensity,ite_eq_left (by linarith : c ≤ x)]
  exact signed_actual.bound_density hc hx

theorem parity_dust_lower (m : ℕ) {c x : ℝ} (hc : 0 < c) (he : c ≤ 1/998) (hx : 3/998 ≤ x) :
    normalScale c*dust x ≤ 2*parityPoint m c (4/3) x := by
  have hx' : 0 < x := by linarith
  have hx3 : 3*c ≤ x := by linarith
  have hn := normalScale_floor hc he
  have hp := (hardDensity_local (a := (4/3:ℝ)) (by norm_num) hc hx3).1
  have hs := signed_hard_cap hc hx3
  have hw := (parity_bounds m hc (4/3) x).1
  have hg := one_add_mul_self_le_rpow_one_add (s := -c/x) (by
    apply (le_div_iff₀ hx').mpr
    linarith) (by norm_num : (1:ℝ) ≤ 4/3)
  have hl : 1-dustAlpha/x ≤ (1-c/x)^(4/3:ℝ) := by
    rw [neg_div,←sub_eq_add_neg] at hg
    have h := div_le_div_of_nonneg_right he hx'.le
    have hq : 1-dustAlpha/x = 1-(4/3)*((1/998)/x) := by dsimp [dustAlpha]; ring
    rw [hq]
    linarith
  have hxpow := Real.rpow_pos_of_pos hx' (1/3:ℝ)
  have Hp : normalScale c*x^(1/3:ℝ)*(1-dustAlpha/x) ≤ hardDensity c (4/3) x := by
    refine (mul_le_mul_of_nonneg_left hl (mul_nonneg (by linarith) hxpow.le)).trans ?_
    simpa only [normalScale,principal,show (4/3:ℝ)-1=1/3 by norm_num,mul_assoc] using hp
  have hb : 1/(3*x) ≤ normalScale c*(dustBeta/x) := by
    apply (le_of_mul_le_mul_right (a := x) (by
      field_simp [hx'.ne']
      dsimp only [dustBeta]
      linarith) hx')
  dsimp only [dust]
  linarith

theorem exp_majorant {x : ℝ} (h : x < 1) : Real.exp x ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr h)).mpr
  calc
    _ ≤ Real.exp x*Real.exp (-x) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; simp

theorem rational_loss {c : ℝ} (hc : 0 ≤ c) (he : c ≤ 1/998) :
    (1-c)/(1-((16/9)*c/(1-c))) ≤ (1-1/998)/(1-(16/9)*(1/998)/(1-1/998)) := by
  have h1 : 0 < 1-c := by linarith
  have h2 : 0 < 9-25*c := by linarith
  have h3 : (16/9)*c/(1-c) < 1 := (div_lt_one h1).mpr (by linarith)
  have h (y : ℝ) (hy1 : 0 < 1-y) (hy2 : 0 < 9-25*y) (hy3 : (16/9)*y/(1-y) < 1) :
      (1-y)/(1-(16/9)*y/(1-y)) = 1+(7*y+9*y^2)/(9-25*y) := by
    have h4 : 1-(16/9)*y/(1-y) = (9-25*y)/(9*(1-y)) := by field_simp [hy1.ne']; ring
    rw [h4,div_div_eq_mul_div]
    apply (div_eq_iff hy2.ne').2
    rw [add_mul,one_mul,div_mul_cancel₀ _ hy2.ne']
    ring
  rw [h c h1 h2 h3,h (1/998) (by norm_num) (by norm_num) (by norm_num)]
  apply add_le_add_right
  apply div_le_div₀ (by norm_num) ?_ (by norm_num) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (add_nonneg hc (by norm_num : (0:ℝ) ≤ 1/998))]

theorem parity_unit_upper (m : ℕ) {c : ℝ} (hc : 0 < c) (he : c ≤ 1/998) :
    2*parityPoint m c (4/3) 1 ≤ normalScale c*(100357129663/100269727662) := by
  have h3 : 3*c ≤ 1 := by linarith
  have h1 : 0 < 1-c := by linarith
  have hs := (parity_bounds m hc (4/3) 1).2
  have H := (hardDensity_local (a := (4/3:ℝ)) (by norm_num) hc h3).2
  have hp : hardDensity c (4/3) 1 ≤ normalScale c*(1-c)^(4/3:ℝ)*Real.exp ((16/9)*c/(1-c)) := by
    norm_num [normalScale,principal,rate] at H ⊢
    exact H
  have he' : (16/9)*c/(1-c) < 1 := (div_lt_one h1).mpr (by linarith)
  have hscale := normalScale_floor hc he
  have hpr := Real.rpow_le_self_of_le_one h1.le (by linarith : 1-c ≤ 1) (by norm_num : (1:ℝ) ≤ 4/3)
  have H' : hardDensity c (4/3) 1 ≤ normalScale c*((1-1/998)/(1-(16/9)*(1/998)/(1-1/998))) := by
    calc
      _ ≤ _ := hp
      _ = normalScale c*((1-c)^(4/3:ℝ)*Real.exp ((16/9)*c/(1-c))) := by ring
      _ ≤ normalScale c*((1-c)*(1/(1-(16/9)*c/(1-c)))) := mul_le_mul_of_nonneg_left
        (mul_le_mul hpr (exp_majorant he') (Real.exp_pos _).le h1.le) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [mul_one_div] using rational_loss hc.le he) (by linarith)
  have hsign := signed_hard_cap hc h3
  norm_num at hsign
  norm_num at H'
  linarith

end HardFloor
end AquilaSpline
