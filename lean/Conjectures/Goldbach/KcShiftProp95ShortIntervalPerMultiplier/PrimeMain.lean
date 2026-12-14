import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.PairBounds
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.PrimeTheta
namespace KcShift95
open scoped BigOperators
open Finset Classical KcShiftP71 Bilinear
noncomputable section

lemma main_scaled {H k : ℕ} (hH : 1 ≤ H) (N : ℤ) (hN : (N.natAbs:ℝ) ≤ H)
    (lam : ℕ → ℝ) (u v : ℕ → ℝ) (ha : ∀ a ∈ Aset71 k lam, 1 ≤ a) :
    Real.log (5*(H:ℝ))*main71 (H:ℝ) N k lam (logWeight H) u v =
      ∑ a ∈ Aset71 k lam,Sa N a*
        PNT.intervalTheta ((H:ℝ)+(N.natAbs:ℝ)) ((u a-N)/(a:ℝ)) ((v a-N)/(a:ℝ)) := by
  have hH0 : 0 ≤ (H:ℝ) := by positivity
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hL : Real.log (5*(H:ℝ)) ≠ 0 := (Real.log_pos (by linarith)).ne'
  unfold main71 PNT.intervalTheta
  rw [mul_sum]
  refine sum_congr rfl fun a haa => ?_
  rw [mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  have ha0 : (0:ℝ) < a := by exact_mod_cast (by have := ha a haa; omega : 0 < a)
  have he : (q.Prime ∧ u a ≤ (a:ℝ)*(q:ℝ)+N ∧ (a:ℝ)*(q:ℝ)+N ≤ v a) ↔
      q.Prime ∧ (u a-(N:ℝ))/(a:ℝ) ≤ q ∧ (q:ℝ) ≤ (v a-(N:ℝ))/(a:ℝ) := by
    rw [div_le_iff₀ ha0,le_div_iff₀ ha0]
    constructor <;> rintro ⟨h,h1,h2⟩ <;> exact ⟨h,by linarith,by linarith⟩
  by_cases h : q.Prime ∧ u a ≤ (a:ℝ)*(q:ℝ)+N ∧ (a:ℝ)*(q:ℝ)+N ≤ v a
  · rw [if_pos h,if_pos (he.mp h)]
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast h.1.one_lt.le
    have hq5 : (q:ℝ) ≤ 5*(H:ℝ) := by
      have hh := (mem_rng_iff hH0).mp hq
      linarith
    rw [logWeight_eq hH hq1 hq5]
    field_simp
  · rw [if_neg h,if_neg (fun h' => h (he.mpr h')),mul_zero]

lemma set_card_le {A : Finset ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (h : ∀ a ∈ A, 1 ≤ a ∧ (a:ℝ) ≤ Y) : (A.card:ℝ) ≤ Y := by
  have hs : A ⊆ Icc 1 ⌊Y⌋₊ := fun a ha => mem_Icc.mpr ⟨(h a ha).1,Nat.le_floor (h a ha).2⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (by exact_mod_cast hc : (A.card:ℝ) ≤ (⌊Y⌋₊:ℕ)).trans (Nat.floor_le hY)

lemma pnt_power_cap {H : ℝ} (hH : 1 ≤ H) :
    Real.log (2*H)+2*(2*H)^((2:ℝ)/3) ≤ 8*H^((2:ℝ)/3) := by
  have h2 : 0 < 2*H := by linarith
  have hp := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2 (1/2:ℝ))
  rw [Real.log_rpow h2] at hp
  have hL : Real.log (2*H) ≤ 2*(2*H)^((1:ℝ)/2) := by linarith
  have h1 : (2*H)^((1:ℝ)/2) ≤ (2*H)^((2:ℝ)/3) := by
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3 : (2*H)^((2:ℝ)/3) ≤ 2*H^((2:ℝ)/3) := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ)≤2) (by norm_num : (2:ℝ)/3 ≤ 1)) (by positivity)
  linarith

theorem main_error {H k : ℕ} (hH : 1 ≤ H) (N : ℤ) (hN : (N.natAbs:ℝ) ≤ (H:ℝ)^((3:ℝ)/4))
    (lam : ℕ → ℝ) (u v : ℕ → ℝ)
    (ha : ∀ a ∈ Aset71 k lam, 1 ≤ a ∧ (a:ℝ) ≤ (H:ℝ)^((1:ℝ)/4) ∧ a.primeFactors.card=k)
    (huv : ∀ a ∈ Aset71 k lam, 4*(H:ℝ)^((3:ℝ)/4) ≤ u a ∧ u a ≤ v a ∧ v a ≤ H)
    (T : ℝ) (hT : 1 ≤ T) (hTH : T ≤ (H:ℝ)^((1:ℝ)/2))
    (ht : ∀ y : ℝ, T ≤ y → |PNT.theta y-y| ≤ y^((2:ℝ)/3)) :
    |Real.log (5*(H:ℝ))*main71 (H:ℝ) N k lam (logWeight H) u v -
      ∑ a ∈ Aset71 k lam,Sa N a*(v a-u a)/(a:ℝ)| ≤
      (8*|Ser N| * 2^k)*(H:ℝ)^((11:ℝ)/12) := by
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0:ℝ) < H := by linarith
  have hN' : (N.natAbs:ℝ) ≤ H := hN.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num : (3:ℝ)/4 ≤ 1))
  let Y := (H:ℝ)+(N.natAbs:ℝ)
  have hY1 : 1 ≤ Y := by unfold Y; linarith [Nat.cast_nonneg (α:=ℝ) N.natAbs]
  have hY2 : Y ≤ 2*(H:ℝ) := by unfold Y; linarith
  let A := Aset71 k lam
  rw [main_scaled hH N hN' lam u v (fun a ha' => (ha a ha').1),← sum_sub_distrib]
  have hterm : ∀ a ∈ A, |Sa N a*PNT.intervalTheta Y ((u a-(N:ℝ))/(a:ℝ)) ((v a-(N:ℝ))/(a:ℝ)) -
      Sa N a*(v a-u a)/(a:ℝ)| ≤ (8*|Ser N| * 2^k)*(H:ℝ)^((2:ℝ)/3) := by
    intro a haa
    obtain ⟨ha1,ha2,hak⟩ := ha a haa
    obtain ⟨hu,huv',hv⟩ := huv a haa
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha1
    have ha0 : (0:ℝ) < a := by linarith
    let lo := (u a-(N:ℝ))/(a:ℝ)
    let hi := (v a-(N:ℝ))/(a:ℝ)
    have hlr : lo ≤ hi := div_le_div_of_nonneg_right (by linarith) ha0.le
    have hmin : T ≤ lo := by
      apply hTH.trans
      apply (le_div_iff₀ ha0).mpr
      have hh := mul_le_mul_of_nonneg_left ha2 (Real.rpow_nonneg hH0.le ((1:ℝ)/2))
      rw [← Real.rpow_add hH0,show (1:ℝ)/2+1/4=3/4 by norm_num] at hh
      have hn := le_abs_self (N:ℝ)
      rw [absN_cast] at hn
      linarith [Real.rpow_nonneg hH0.le ((3:ℝ)/4)]
    have hmax : hi ≤ Y := by
      apply (div_le_iff₀ ha0).mpr
      have hn := neg_abs_le (N:ℝ)
      rw [absN_cast] at hn
      have hh : Y ≤ Y*(a:ℝ) := le_mul_of_one_le_right (by linarith) ha'
      unfold Y at hh
      linarith
    have hp := (PNT.prime_window_power hH1 hY1 hY2 hT ht hmin hlr hmax).trans (pnt_power_cap hH1)
    have he : Sa N a*PNT.intervalTheta Y lo hi-Sa N a*(v a-u a)/(a:ℝ) =
        Sa N a*(PNT.intervalTheta Y lo hi-(hi-lo)) := by unfold hi lo; ring
    rw [he,abs_mul]
    exact (mul_le_mul (local_Sa_abs N hak) hp (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  have hc := set_card_le (A:=A) (Real.rpow_nonneg hH0.le ((1:ℝ)/4))
    (fun a haa => ⟨(ha a haa).1,(ha a haa).2.1⟩)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [← mul_assoc, mul_comm ((H:ℝ)^((1:ℝ)/4)) _,mul_assoc,← Real.rpow_add hH0]
  norm_num
end
end KcShift95
