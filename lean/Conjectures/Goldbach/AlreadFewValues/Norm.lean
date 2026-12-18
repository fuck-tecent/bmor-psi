import Conjectures.Goldbach.AlreadFewValues.Convolution
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries

/-!
# 二次范数的平方因子分解及分层估计
分歧素数收进 2D 的约数，惰性素数的指数必须为偶数。对剩余的分裂整数
使用前一模块的调和和及对数权估计。
-/
namespace Conjectures.Goldbach.ValueCount
open Finset
noncomputable section

/-- 二次范数在惰性素数处可同时除去两个坐标中的同一素因子。 -/
theorem inert {D p a : ℕ} (hp : p.Prime) (hj : jacobiSym (-(D:ℤ)) p = -1)
    (ha : Squarefree a) (hpa : p ∣ a) (b : ℕ) (hb : 0 < b)
    (x y : ℤ) (he : x^2+D*y^2 = (b:ℤ)^2*a) : False := by
  let : Fact p.Prime := ⟨hp⟩
  induction b using Nat.strong_induction_on generalizing x y with
  | ind b ih =>
    have hd : (p:ℤ) ∣ x^2-(-(D:ℤ))*y^2 := by
      rw [neg_mul,sub_neg_eq_add,he]
      exact dvd_mul_of_dvd_right (by exact_mod_cast hpa) _
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := jacobiSym.prime_dvd_of_eq_neg_one hj hd
    rw [hu,hv,mul_pow,mul_pow] at he
    by_cases hpb : p ∣ b
    · obtain ⟨c,hc⟩ := hpb
      have hc' : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp [hc] at hb)
      refine ih c (by rw [hc]; exact lt_mul_of_one_lt_left hc' hp.one_lt) hc' u v ?_
      rw [hc,Nat.cast_mul,mul_pow] at he
      apply mul_left_cancel₀ (pow_ne_zero 2 (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero))
      linear_combination he
    · have hd' : p^2 ∣ b^2*a := by
        have hh : (p:ℤ)^2 ∣ (b:ℤ)^2*a :=
          ⟨u^2+D*v^2,by rw [← he]; ring⟩
        exact_mod_cast hh
      have cp := (hp.coprime_iff_not_dvd.mpr hpb).pow 2 2
      exact Nat.squarefree_iff_prime_squarefree.mp ha p hp
        (by simpa [sq] using cp.dvd_of_dvd_mul_left hd')

/-- 正范数是一个平方、一个有界分歧因子及一个分裂整数之积。 -/
theorem factor_norm (D n : ℕ) (hd : 0 < D) (hn : 0 < n) (x y : ℤ)
    (he : x^2+D*y^2 = (n:ℤ)) :
    ∃ c ∈ Icc 1 (2*D), ∃ b ∈ Icc 1 n, ∃ s : ℕ, 0 < s ∧ Split D s ∧ c*(b^2*s) = n := by
  obtain ⟨a,b,ha,hb,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos hn
  let c := a.gcd (2*D)
  have cp : 0 < c := Nat.gcd_pos_of_pos_left _ ha
  have cd : c ∣ 2*D := Nat.gcd_dvd_right _ _
  obtain ⟨s,hs⟩ := (show c ∣ a from Nat.gcd_dvd_left _ _)
  have sp : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp [hs] at ha)
  have co : c.Coprime s := Nat.coprime_of_squarefree_mul (hs ▸ sf)
  have bn : b ∣ n := by rw [← eq,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  refine ⟨c,mem_Icc.mpr ⟨cp,Nat.le_of_dvd (by positivity) cd⟩,b,
    mem_Icc.mpr ⟨hb,Nat.le_of_dvd hn bn⟩,s,sp,?_,by rw [← eq,hs]; ring⟩
  intro p hp hps
  have hpa : p ∣ a := by rw [hs]; exact dvd_mul_of_dvd_right hps _
  have hnd : ¬ p ∣ 2*D := by
    intro h
    have hh : p ∣ c.gcd s := Nat.dvd_gcd (Nat.dvd_gcd hpa h) hps
    rw [co.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
    rintro rfl
    exact hnd (dvd_mul_right _ _))
  have cg := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ D from fun h =>
    hnd (dvd_mul_of_dvd_right h _))
  have hg : (-(D:ℤ)).gcd p = 1 := by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using cg.symm.gcd_eq_one
  rcases jacobiSym.eq_one_or_neg_one hg with h|h
  · simp [chi,ho,h]
  · exact (inert hp h sf hpa b hb x y (by rw [he,← eq]; push_cast; rfl)).elim

/-- 分裂整数的调和估计，统一使用外层实参数 X。 -/
theorem harmonic_outer (D : ℕ) (hd : 0 < D) (N : ℕ) (X : ℝ) (hx : 2 ≤ X)
    (hn : (N:ℝ) ≤ X) :
    ∑ n ∈ Icc 1 N, harmonicBit D n ≤
      Real.sqrt ((1/Real.log 2+2)*(4*D)) * Real.sqrt (Real.log X) := by
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by norm_num) hx
  have le : Real.log ((N:ℝ)^2) ≤ 2 * Real.log X := by
    rw [Real.log_pow,Nat.cast_ofNat]
    by_cases hz : N = 0
    · simp [hz,(hh.trans_le hl).le]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hn) (by norm_num)
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  refine (harmonic_square D hd N).trans ?_
  have he : 1 ≤ 1/Real.log 2 * Real.log X := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hh,one_mul]
    exact hl
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add he le) (by positivity : 0 ≤ (4:ℝ)*D)]

open scoped Classical in
/-- 给定平方因子后剩下的候选整数。 -/
def layer (D b : ℕ) (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X/(b:ℝ)^2⌋₊).filter (Split D)

/-- 分层计数中使用的常数。 -/
def layerConst (D : ℕ) : ℝ :=
  (Real.log 4 + 9) * Real.sqrt ((1/Real.log 2+2)*(4*D))

/-- 提取固定平方因子后的计数，额外的对数损失用平方根吸收。 -/
theorem layer_bound (D : ℕ) (hd : 0 < D) (X : ℝ) (hx : 2 ≤ X) (b : ℕ) (hb : 0 < b) :
    ((layer D b X).card:ℝ) * Real.log X ≤
      (layerConst D * X * Real.sqrt (Real.log X)) * ((b:ℝ) ^ (3/2:ℝ))⁻¹ := by
  classical
  let Y := X/(b:ℝ)^2
  let N := ⌊Y⌋₊
  let B := (b:ℝ) ^ (1/2:ℝ)
  let K := Real.sqrt ((1/Real.log 2+2)*(4*D))
  let S := ∑ n ∈ Icc 1 N, harmonicBit D n
  have xp : 0 < X := by linarith
  have bp : (0:ℝ) < b := by positivity
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have B1 : 1 ≤ B := Real.one_le_rpow b1 (by norm_num)
  have yp : 0 < Y := by unfold Y; positivity
  have ny : (N:ℝ) ≤ Y := Nat.floor_le yp.le
  have yx : Y ≤ X := div_le_self xp.le (one_le_pow₀ b1)
  have sp : 0 ≤ S := sum_nonneg fun _ _ => harmonicBit_nn _ _
  have sh : S ≤ K * Real.sqrt (Real.log X) := harmonic_outer D hd N X hx (ny.trans yx)
  have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have lb : Real.log X ≤ Real.log Y + 4*B := by
    have hy : Real.log Y = Real.log X - 2*Real.log b := by
      rw [show Y = _ from rfl,Real.log_div xp.ne' (by positivity),Real.log_pow,Nat.cast_ofNat]
    unfold B
    linarith [Real.log_le_rpow_div bp.le (by norm_num : (0:ℝ)<1/2)]
  have bound (n : ℕ) (hn : n ∈ Icc 1 N) :
      bit D n * Real.log X ≤ bit D n * Real.log n + 5*B*Y*harmonicBit D n := by
    have np : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    have hny : (n:ℝ) ≤ Y := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans ny
    have div : 1 ≤ Y/n := (one_le_div np).mpr hny
    have low := Real.log_le_sub_one_of_pos (div_pos yp np)
    rw [Real.log_div yp.ne' np.ne'] at low
    have h : Real.log X ≤ Real.log n + 5*B*(Y/n) := by nlinarith
    apply (mul_le_mul_of_nonneg_left h (bit_nn D n)).trans_eq
    unfold harmonicBit
    ring
  have mass : ((layer D b X).card:ℝ) = ∑ n ∈ Icc 1 N, bit D n := by
    simp [layer,bit,N,Y]
  rw [mass,sum_mul]
  apply (sum_le_sum bound).trans
  rw [sum_add_distrib,← mul_sum]
  have hc : (Real.log 4 + 4)*N + 5*B*Y ≤ (Real.log 4 + 9)*B*Y := by
    have step := mul_le_mul_of_nonneg_left (ny.trans (le_mul_of_one_le_left yp.le B1))
      (by positivity : 0 ≤ Real.log 4+4)
    linarith
  refine (add_le_add_left (log_weight D N) _).trans ?_
  change (Real.log 4 + 4)*N*S + 5*B*Y*S ≤ _
  rw [← add_mul]
  refine (mul_le_mul hc sh sp (by have : 0 < B := (by linarith); positivity)).trans_eq ?_
  have he : B * (b:ℝ)^(3/2:ℝ) = (b:ℝ)^2 := by
    unfold B
    rw [← Real.rpow_add bp]
    norm_num
  change (Real.log 4+9)*B*Y*(K*Real.sqrt (Real.log X)) =
    (Real.log 4+9)*K*X*Real.sqrt (Real.log X)*_
  rw [← div_eq_mul_inv,eq_div_iff (by positivity)]
  unfold Y
  field_simp
  linear_combination K*Real.sqrt (Real.log X)*he

end
end Conjectures.Goldbach.ValueCount
