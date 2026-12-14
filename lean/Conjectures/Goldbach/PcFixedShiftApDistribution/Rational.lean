import Conjectures.Goldbach.PcFixedShiftApDistribution.Center

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D Y j d m v q : ℕ} {U : ℝ}

theorem amp_logs {a : ℤ} (hv : v < m) (hc : v.Coprime m)
    (hq : 0 < q) (ha : a.natAbs.Coprime q) (hx : 10 ≤ X) (hm : m*q ≤ X) :
    ‖amp m q v a‖ ≤ 30 * logs X ^ 2 * (↑(m*q : ℕ):ℝ)⁻¹ := by
  have h1 := Nat.mul_pos (by omega : 0 < m) hq
  have h2 : (10:ℝ) ≤ X := by exact_mod_cast hx
  have h3 : (↑(m*q : ℕ):ℝ) ≤ X := by exact_mod_cast hm
  have h4 := KcOmegaVeryShortAsymptotic.MinorArcs.div_totient_le h1
  have h5 : Real.log (↑(m*q : ℕ)+2 : ℝ) ≤ logs X := small_log hx (by positivity) (by nlinarith)
  have h6 : 0 ≤ Real.log (↑(m*q : ℕ)+2 : ℝ) := Real.log_nonneg
    (by linarith [Nat.cast_nonneg (α := ℝ) (m*q)])
  refine (amp_bound hv hc hq ha).trans ?_
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [one_div,mul_comm,← div_eq_mul_inv]
  exact h4.trans (by gcongr)

def offset (Y j r : ℕ) (t : ℤ) := (j:ℝ) - (Y:ℝ)*((t:ℝ)/r)

def arcWt (b Y j r : ℕ) (t : ℤ) :=
  if 1 < r ∧ r.Coprime b then (1 + |offset Y j r t|)⁻¹ else 0

theorem arcWt_nn (b Y j r : ℕ) (t : ℤ) : 0 ≤ arcWt b Y j r t := by
  unfold arcWt
  split <;> positivity


theorem small_beta (s : Scale b X D U) {θ : ℝ}
    (p : Approx m X (order U d) (height U) θ) : |p.β| ≤ 1/2 := by
  have ht : 2 ≤ (height U:ℝ) := by
    apply le_trans _ s.ht
    have h := pow_le_pow_right₀ s.one (by decide : 1 ≤ 158)
    rw [pow_one] at h
    linarith [s.bu]
  have hq : 1 ≤ (p.q:ℝ) := by exact_mod_cast p.qpos
  exact p.small.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))

theorem arc_kernel (s : Scale b X D U) (hX : X = b*Y) (hj : 0 < j) (hj' : j < Y)
    (hd : 1 ≤ d) (hd' : d ≤ D) (hdb : d.Coprime b)
    (c : Center U ((j:ℝ)/Y)) (p : Approx (b*d) X (order U d) (height U) ((j:ℝ)/X))
    (hq : (p.q:ℝ) ≤ U^14) (hne : lead (b*d) p.q v p.a ≠ 0)
    (hv : v < b*d) (hc : v.Coprime (b*d)) :
    ‖kernel X p.β‖ ≤ 2 * X * arcWt b Y j c.r c.t := by
  obtain ⟨hrq,he⟩ := matching s hX hd hd' c p hq
  have hqb := (lead_spec hv hc p.qpos p.cop).2 hne
  have hcb := (hdb.mul_left (hqb.coprime_dvd_right (dvd_mul_right b d))).coprime_dvd_left hrq
  have hβ := small_beta s p
  have hx : 0 < X := lt_of_lt_of_le (by decide) s.ten
  have hy : 0 < Y := by omega
  have hr := c.pos
  by_cases h : 1 < c.r
  · rw [arcWt,ite_eq_left ⟨h,hcb⟩,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have he' : offset Y j c.r c.t = X * p.β := by
      unfold offset
      have hbx : (X:ℝ) = b* (Y:ℝ) := by exact_mod_cast hX
      refine Eq.trans ?_ (congrArg (fun z : ℝ => z*p.β) hbx.symm)
      have h' := congrArg ((Y:ℝ) * ·) he
      rw [mul_sub,mul_div_cancel₀ _ (by positivity)] at h'
      linarith
    rw [he']
    exact kernel_decay hβ X
  · rw [show c.r = 1 by omega,Nat.cast_one,div_one] at he
    rw [kernel_zero hx hj hj' s.bp hX he,norm_zero]
    exact mul_nonneg (by positivity) (arcWt_nn _ _ _ _ _)

theorem main_arc (s : Scale b X D U) (hX : X = b*Y) (hj : 0 < j) (hj' : j < Y)
    (hd : 1 ≤ d) (hd' : d ≤ D) (hdb : d.Coprime b)
    (c : Center U ((j:ℝ)/Y)) (p : Approx (b*d) X (order U d) (height U) ((j:ℝ)/X))
    (hv : v < b*d) (hc : v.Coprime (b*d)) :
    ‖amp (b*d) p.q v p.a * kernel X p.β‖ ≤
      30 * logs X ^ 2 * U^236 * (d:ℝ)⁻¹ +
      60 * logs X ^ 2 * X * arcWt b Y j c.r c.t * (↑(c.r.lcm d):ℝ)⁻¹ := by
  have hu := s.pos
  have hb := s.bp
  have hq := p.qpos
  have hm := (Nat.mul_le_mul_left (b*d) p.qle).trans
    ((s.start_bounds hd hd').2.trans s.start_lt.le)
  have ha := amp_logs hv hc hq p.cop s.ten hm
  have hn := arcWt_nn b Y j c.r c.t
  rw [norm_mul]
  by_cases h : (p.q:ℝ) ≤ U^14
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    by_cases hz : lead (b*d) p.q v p.a = 0
    · rw [amp,hz,zero_div,norm_zero,zero_mul]
      positivity
    have hk := arc_kernel s hX hj hj' hd hd' hdb c p h hz hv hc
    have hr := (matching s hX hd hd' c p h).1
    have hl := Nat.le_of_dvd (Nat.mul_pos hd hq) (Nat.lcm_dvd hr (dvd_mul_right d p.q))
    have hl' : c.r.lcm d ≤ b*d*p.q := by
      rw [mul_assoc]
      exact hl.trans (Nat.le_mul_of_pos_left _ hb)
    have hpos := Nat.lcm_pos c.pos hd
    have hi : (↑(b*d*p.q : ℕ):ℝ)⁻¹ ≤ (↑(c.r.lcm d):ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast hl')
    refine (mul_le_mul (ha.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
      hk (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine (mul_le_mul ha (kernel_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    have ht : (d:ℝ)*U^14 ≤ ↑(b*d*p.q : ℕ) := by
      rw [Nat.cast_mul,Nat.cast_mul]
      exact mul_le_mul (by exact_mod_cast Nat.le_mul_of_pos_left d hb)
        (not_le.mp h).le (by positivity) (by positivity)
    have hi := inv_anti₀ (by positivity) ht
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
      (show 0 ≤ 30 * logs X ^ 2 by positivity)) (Nat.cast_nonneg (α := ℝ) X)).trans_eq ?_
    rw [s.size,show U^250 = U^14 * U^236 by rw [← pow_add]]
    field_simp

end PCDist
