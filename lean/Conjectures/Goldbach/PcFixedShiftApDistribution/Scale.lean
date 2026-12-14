import Conjectures.Goldbach.PcFixedShiftApDistribution.Harmonic

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

structure Scale (b X D : ℕ) (U : ℝ) : Prop where
  base : 100 ≤ b
  big : (b:ℝ) ≤ U
  size : (X:ℝ) = U^250
  level : (D:ℝ) ≤ U^66

def height (U : ℝ) := ⌈U^158⌉₊
def order (U : ℝ) (d : ℕ) := height U / d + 1
def start (b : ℕ) (U : ℝ) := 2000 * b * height U

namespace Scale
variable {b X D : ℕ} {U : ℝ} (s : Scale b X D U)
include s

theorem bu : 100 ≤ U := (by exact_mod_cast s.base : (100:ℝ) ≤ b).trans s.big
theorem one : 1 ≤ U := le_trans (by norm_num) s.bu
theorem pos : 0 < U := zero_lt_one.trans_le s.one
theorem bp : 0 < b := lt_of_lt_of_le (by decide) s.base

theorem ten : 10 ≤ X := by
  have h := pow_le_pow_right₀ s.one (by decide : 1 ≤ 250)
  rw [pow_one,← s.size] at h
  exact_mod_cast (show (10:ℝ) ≤ X by linarith [s.bu])

set_option maxRecDepth 4000 in
theorem tpos : 0 < height U := Nat.ceil_pos.mpr (pow_pos s.pos 158)

theorem ht : U^158 ≤ height U := by
  have := s.one
  exact Nat.le_ceil _
set_option maxRecDepth 4000 in
theorem ht' : (height U:ℝ) ≤ 2 * U^158 := by
  have hu := s.pos
  have h : (height U:ℝ) < U^158+1 := Nat.ceil_lt_add_one (by positivity)
  linarith [one_le_pow₀ (n := 158) s.one]

theorem level_le : D ≤ height U := by
  have h := s.level.trans ((pow_le_pow_right₀ s.one (by decide : 66 ≤ 158)).trans s.ht)
  exact_mod_cast h

theorem dX : D ≤ X := by
  exact_mod_cast (s.level.trans ((pow_le_pow_right₀ s.one (by decide : 66 ≤ 250)).trans_eq s.size.symm))

theorem dll : D*D ≤ X := by
  have h := mul_le_mul s.level s.level (Nat.cast_nonneg _) (pow_nonneg s.pos.le _)
  rw [← pow_add] at h
  exact_mod_cast (h.trans ((pow_le_pow_right₀ s.one (by decide : 66+66 ≤ 250)).trans_eq s.size.symm))

theorem start_le : (start b U:ℝ) + 1 ≤ U^165 := by
  have h := mul_le_mul s.big s.ht' (Nat.cast_nonneg _) s.pos.le
  have h0 : (2001:ℝ) * 2 ≤ U^6 := by
    exact le_trans (by norm_num : (2001:ℝ) * 2 ≤ 100^6) (pow_le_pow_left₀ (by norm_num) s.bu 6)
  have h1 := one_le_pow₀ (n := 159) s.one
  unfold start
  push_cast
  rw [show 165 = 6+159 by decide,pow_add]
  nlinarith only [mul_le_mul_of_nonneg_right h0 (zero_le_one.trans h1),h,h1]

theorem start_lt : start b U < X := by
  have h := s.start_le.trans ((pow_le_pow_right₀ s.one (by decide : 165 ≤ 250)).trans_eq s.size.symm)
  exact_mod_cast (show (start b U:ℝ) + 1 ≤ X from h)

theorem order_mul {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ D) :
    height U ≤ d * order U d ∧ d * order U d ≤ 2 * height U := by
  have h := Nat.div_mul_le_self (height U) d
  have h' := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (height U/d))
  unfold order
  rw [mul_comm,add_mul,one_mul]
  rw [Nat.succ_mul] at h'
  have hh := hd'.trans s.level_le
  omega

theorem xjt {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ D) :
    X ≤ order U d * height U := by
  have h1 : (d:ℝ) * X ≤ (height U:ℝ) * height U := by
    calc
      _ ≤ U^66 * U^250 := by
        rw [s.size]
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr hd').trans s.level) (pow_nonneg s.pos.le _)
      _ = U^158 * U^158 := by rw [← pow_add,← pow_add]
      _ ≤ _ := mul_le_mul s.ht s.ht (pow_nonneg s.pos.le _) (by positivity)
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← mul_assoc]
  exact le_trans (by exact_mod_cast h1) (Nat.mul_le_mul_right _ (s.order_mul hd hd').1)

theorem start_bounds {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ D) :
    1000 * order U d ≤ start b U ∧ b*d*order U d ≤ start b U := by
  have h := (s.order_mul hd hd').2
  have hj := (Nat.le_mul_of_pos_left _ hd).trans h
  have hb := Nat.le_mul_of_pos_left (height U) s.bp
  have hh := Nat.mul_le_mul_left b h
  unfold start
  rw [mul_assoc 2000,mul_assoc b d]
  constructor
  · omega
  · nlinarith only [hh,Nat.zero_le (b*height U)]

theorem sum_orders (w : Finset ℕ) (hw : w ⊆ Icc 1 D) :
    ∑ d ∈ w, (order U d:ℝ) ≤ 8 * U^158 * logs X := by
  have hu := s.pos
  have hl := zero_le_one.trans (one_le_logs s.ten)
  calc
    _ ≤ ∑ d ∈ Icc 1 D, 4 * U^158 * (d:ℝ)⁻¹ := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => Nat.cast_nonneg _)) ?_
      apply sum_le_sum
      intro d hd
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      have h := (s.order_mul h1 h2).2
      have h' : (d:ℝ) * order U d ≤ 2 * height U := by exact_mod_cast h
      rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast h1 : (0:ℝ) < d)]
      linarith [s.ht']
    _ = 4 * U^158 * harm D := (mul_sum _ _ _).symm
    _ ≤ 4 * U^158 * (2 * logs X) :=
      mul_le_mul_of_nonneg_left (harm_logs s.ten s.dX) (by positivity)
    _ = _ := by ring

theorem sum_roots (w : Finset ℕ) (hw : w ⊆ Icc 1 D) :
    ∑ d ∈ w, Real.sqrt (order U d) ≤ 3 * U^112 * logs X := by
  have hp := s.pos
  have h1 := one_le_logs s.ten
  have hl := zero_le_one.trans h1
  have h := sum_mul_sq_le_sq_mul_sq w (fun _ => (1:ℝ)) (fun d => Real.sqrt (order U d))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hc : (w.card:ℝ) ≤ U^66 := by
    refine le_trans ?_ s.level
    exact_mod_cast (by simpa using card_le_card hw : w.card ≤ D)
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ((mul_le_mul hc (s.sum_orders w hw) (by positivity) (by positivity)).trans ?_)
  rw [mul_pow,mul_pow,← pow_mul]
  have hh : 8 * logs X ≤ 3^2 * (logs X)^2 := by nlinarith
  calc
    _ = U^(112*2) * (8 * logs X) := by ring
    _ ≤ U^(112*2) * (3^2 * (logs X)^2) := by gcongr
    _ = _ := by ring

end Scale
end PCDist
