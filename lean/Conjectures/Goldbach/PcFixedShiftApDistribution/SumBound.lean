import Conjectures.Goldbach.PcFixedShiftApDistribution.Rational

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D Y j d v : ℕ} {U C : ℝ}

def errRow (b X : ℕ) (U C : ℝ) (d : ℕ) :=
  2 * ((start b U:ℝ)+1) * logs X +
    C * Real.sqrt (order U d) * Real.sqrt X * logs X ^ 3 +
    30 * logs X ^ 2 * U^236 * (d:ℝ)⁻¹

def errAll (X : ℕ) (U C : ℝ) := (62+3*C) * U^237 * logs X ^ 4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem err_sum_le (s : Scale b X D U) (hc : 0 < C) (w : Finset ℕ) (hw : w ⊆ Icc 1 D) :
    ∑ d ∈ w, errRow b X U C d ≤ errAll X U C := by
  have hl := one_le_logs s.ten
  have hl' := zero_le_one.trans hl
  have hu := s.pos
  have hc' : (w.card:ℝ) ≤ U^66 := by
    refine le_trans ?_ s.level
    exact_mod_cast (by simpa using card_le_card hw : w.card ≤ D)
  have h1 : ∑ _d ∈ w, 2 * ((start b U:ℝ)+1) * logs X ≤ 2 * U^237 * logs X ^ 4 := by
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ U^66 * (2 * U^165 * logs X) := by
        have := s.start_le
        gcongr
      _ = 2 * U^231 * logs X ^ 1 := by ring
      _ ≤ _ := by have := s.one; gcongr <;> norm_num
  have h2 : ∑ d ∈ w, C * Real.sqrt (order U d) * Real.sqrt X * logs X ^ 3 ≤
      3*C * U^237 * logs X ^ 4 := by
    have hx : Real.sqrt X = U^125 := by
      rw [s.size,show U^250 = (U^125)^2 by rw [← pow_mul],Real.sqrt_sq (by positivity)]
    rw [← sum_mul,← sum_mul,← mul_sum,hx]
    calc
      _ ≤ C * (3 * U^112 * logs X) * U^125 * logs X ^ 3 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (s.sum_roots w hw) hc.le) (by positivity)) (by positivity)
      _ = _ := by ring
  have h3 : ∑ d ∈ w, 30 * logs X ^ 2 * U^236 * (d:ℝ)⁻¹ ≤ 60 * U^237 * logs X ^ 4 := by
    rw [← mul_sum]
    have hh : ∑ d ∈ w, (d:ℝ)⁻¹ ≤ 2*logs X :=
      (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => by positivity)).trans (harm_logs s.ten s.dX)
    calc
      _ ≤ 30 * logs X ^ 2 * U^236 * (2*logs X) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 60 * U^236 * logs X ^ 3 := by ring
      _ ≤ _ := by have := s.one; gcongr <;> norm_num
  unfold errRow errAll
  rw [sum_add_distrib,sum_add_distrib]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

def Usable (C : ℝ) : Prop := ∀ (m q v X J T A : ℕ) (a : ℤ) (β : ℝ),
      v < m → v.Coprime m → a.natAbs.Coprime q → 10 ≤ X → X ≤ J*T → 1 ≤ q → q ≤ J →
      |β| ≤ 1 / ((q:ℝ)*T) → 1000*J ≤ A → m*q ≤ A → A < X →
      ‖four X (ap m v pw) ((a:ℝ)/↑(m*q : ℕ) + β) - amp m q v a * kernel X β‖ ≤
        2 * ((A:ℝ)+1) * logs X + C * Real.sqrt J * Real.sqrt X * logs X ^ 3

theorem estimate_at (s : Scale b X D U) (h : Usable C) (hd : 1 ≤ d) (hd' : d ≤ D)
    (hv : v < b*d) (hc : v.Coprime (b*d)) {θ : ℝ}
    (p : Approx (b*d) X (order U d) (height U) θ) :
    ‖four X (ap (b*d) v pw) θ - amp (b*d) p.q v p.a * kernel X p.β‖ ≤
      2 * ((start b U:ℝ)+1) * logs X +
        C * Real.sqrt (order U d) * Real.sqrt X * logs X ^ 3 := by
  have ha := s.start_bounds hd hd'
  have he := h (b*d) p.q v X (order U d) (height U) (start b U) p.a p.β
    hv hc p.cop s.ten (s.xjt hd hd') p.qpos p.qle p.small ha.1
    ((Nat.mul_le_mul_left _ p.qle).trans ha.2) s.start_lt
  rw [← p.eqn] at he
  exact he

theorem row_zero (s : Scale b X D U) (h : Usable C) (hd : 1 ≤ d) (hd' : d ≤ D)
    (hv : v < b*d) (hc : v.Coprime (b*d)) :
    ‖four X (ap (b*d) v pw) 0 - (X:ℂ) / (↑(b*d).totient:ℂ)‖ ≤ errRow b X U C d := by
  obtain ⟨p,hq,ha,hβ⟩ := atZero (m := b*d) (X := X) (J := order U d)
    (Nat.succ_pos _) s.tpos
  have he := estimate_at s h hd hd' hv hc p
  have h0 : kernel X 0 = X := by simp [kernel,ee_zero]
  rw [hq,ha,hβ,h0,amp,lead_one hv hc,mul_one,one_div,inv_mul_eq_div] at he
  exact he.trans (le_add_of_nonneg_right (by have := s.pos; positivity))

theorem row_nonzero (s : Scale b X D U) (h : Usable C) (hX : X = b*Y)
    (hj : 0 < j) (hj' : j < Y) (c : Center U ((j:ℝ)/Y))
    (hd : 1 ≤ d) (hd' : d ≤ D) (hdb : d.Coprime b)
    (hv : v < b*d) (hc : v.Coprime (b*d)) :
    ‖four X (ap (b*d) v pw) ((j:ℝ)/X)‖ ≤ errRow b X U C d +
      60 * logs X ^ 2 * X * arcWt b Y j c.r c.t * (↑(c.r.lcm d):ℝ)⁻¹ := by
  have hh : height U ≤ b*d*order U d := by
    rw [mul_assoc]
    exact (s.order_mul hd hd').1.trans (Nat.le_mul_of_pos_left _ s.bp)
  obtain ⟨p⟩ := findApprox (X := X) (Nat.mul_pos s.bp hd)
    (show 0 < order U d from Nat.succ_pos _) s.tpos hh ((j:ℝ)/X)
  have h1 := estimate_at s h hd hd' hv hc p
  have h2 := main_arc s hX hj hj' hd hd' hdb c p hv hc
  unfold errRow
  rw [add_assoc (_ + _)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h1 h2)

end PCDist
