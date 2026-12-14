import Conjectures.Goldbach.PcFixedShiftApDistribution.Scale
import Conjectures.Goldbach.PcFixedShiftApDistribution.Estimate

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

structure Center (U y : ℝ) where
  r : ℕ
  t : ℤ
  pos : 0 < r
  bound : (r:ℝ) ≤ U^87
  cop : t.natAbs.Coprime r
  near : |y - (t:ℝ)/r| ≤ 1 / ((r:ℝ)*U^86)

variable {b X D Y j d : ℕ} {U : ℝ}

set_option maxRecDepth 4000 in
theorem center_exists (s : Scale b X D U) (y : ℝ) : Nonempty (Center U y) := by
  have hp := s.pos
  let R := ⌈U^86⌉₊
  have hr : 0 < R := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨r,t,h1,h2,hc,he⟩ := KcOmegaVeryShortAsymptotic.ShortParseval.dirichlet_approx y R hr
  have h3 : U^86 ≤ R := Nat.le_ceil _
  have h4 : (R:ℝ) < U^86+1 := Nat.ceil_lt_add_one (by positivity)
  have h5 : 1 ≤ U^86 := one_le_pow₀ s.one
  exact ⟨⟨r,t,h1,by
    have h : (r:ℝ) ≤ R := by exact_mod_cast h2
    rw [pow_succ]
    nlinarith [s.bu],hc,he.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩⟩

theorem close_rat {r z : ℕ} (hr : 0 < r) (hz : 0 < z) (t a : ℤ)
    (h : (r:ℝ)*z*|(t:ℝ)/r-(a:ℝ)/z| < 1) :
    (t:ℝ)/r = (a:ℝ)/z ∧ t*z = a*r := by
  have he : ((t*z-a*r : ℤ):ℝ) = (r:ℝ)*z*((t:ℝ)/r-(a:ℝ)/z) := by
    push_cast
    field_simp
  have hz' : t*z-a*r = 0 := by
    by_contra hn
    have h1 := int_gap hn
    rw [he,abs_mul,abs_of_pos (by positivity : (0:ℝ)<r*z)] at h1
    exact not_lt_of_ge h1 h
  refine ⟨?_,sub_eq_zero.mp hz'⟩
  rw [hz',Int.cast_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by positivity))

theorem times_small (s : Scale b X D U) {x y : ℝ} {k l : ℕ}
    (hx : x ≤ U^k) (hy : U^l ≤ y) (hkl : k < l) : x / y < 1/2 := by
  have hp := s.pos
  have h1 := pow_pos hp k
  have h2 := pow_le_pow_right₀ s.one (show k+1 ≤ l from hkl)
  rw [pow_succ] at h2
  rw [div_lt_iff₀ (lt_of_lt_of_le (pow_pos hp _) hy)]
  nlinarith [s.bu]

theorem grid_eq (hb : 0 < b) (hX : X = b*Y) (j : ℕ) :
    (j:ℝ)/Y = b*((j:ℝ)/X) := by
  rw [hX,Nat.cast_mul,div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem matching (s : Scale b X D U) (hX : X = b*Y) (hd : 1 ≤ d) (hd' : d ≤ D)
    (c : Center U ((j:ℝ)/Y)) (p : Approx (b*d) X (order U d) (height U) ((j:ℝ)/X))
    (hq : (p.q:ℝ) ≤ U^14) :
    c.r ∣ d*p.q ∧ (j:ℝ)/Y - (c.t:ℝ)/c.r = b*p.β := by
  have hr := c.pos
  have hq' := p.qpos
  have hp := s.pos
  have hb := s.bp
  have ht := s.tpos
  have hdR : (d:ℝ) ≤ U^66 := (Nat.cast_le.mpr hd').trans s.level
  have hy : (j:ℝ)/Y = (p.a:ℝ)/↑(d*p.q : ℕ) + b*p.β := by
    refine (grid_eq hb hX j).trans ((congrArg (fun z : ℝ => b*z) p.eqn).trans ?_)
    rw [mul_add]
    push_cast
    field_simp
  have h1 : (↑(d*p.q : ℕ):ℝ) / U^86 < 1/2 := by
    refine times_small (k := 66+14) (l := 86) s ?_ le_rfl (by decide)
    rw [Nat.cast_mul,pow_add]
    exact mul_le_mul hdR hq (by positivity) (by positivity)
  have h2 : ((b:ℝ)*d*c.r) / height U < 1/2 := by
    refine times_small (k := 1+66+87) (l := 158) s ?_ s.ht (by decide)
    rw [pow_add,pow_add,pow_one]
    exact mul_le_mul (mul_le_mul s.big hdR (by positivity) (by positivity)) c.bound
      (by positivity) (by positivity)
  have h3 : |(c.t:ℝ)/c.r - (p.a:ℝ)/↑(d*p.q : ℕ)| ≤
      1 / ((c.r:ℝ)*U^86) + (b:ℝ)*(1 / ((p.q:ℝ)*height U)) := by
    refine (abs_sub_le _ ((j:ℝ)/Y) _).trans (add_le_add ?_ ?_)
    · rw [abs_sub_comm]
      exact c.near
    · rw [hy,add_sub_cancel_left,abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left p.small (by positivity)
  have h4 : (c.r:ℝ) * ↑(d*p.q : ℕ) * |(c.t:ℝ)/c.r - (p.a:ℝ)/↑(d*p.q : ℕ)| < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h3 (by positivity)) ?_
    calc
      _ = (↑(d*p.q : ℕ):ℝ) / U^86 + ((b:ℝ)*d*c.r) / height U := by
        push_cast
        field_simp
      _ < _ := by linarith only [h1,h2]
  obtain ⟨he,he'⟩ := close_rat hr (Nat.mul_pos hd hq') c.t p.a h4
  have hc : IsCoprime (c.r:ℤ) c.t :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using c.cop.symm)
  refine ⟨Int.natCast_dvd_natCast.mp (hc.dvd_of_dvd_mul_left ⟨p.a,he'.trans (mul_comm _ _)⟩),?_⟩
  rw [he]
  exact sub_eq_iff_eq_add'.mpr hy

theorem kernel_decay {β : ℝ} (hβ : |β| ≤ 1/2) (X : ℕ) :
    ‖kernel X β‖ * (1 + |(X:ℝ)*β|) ≤ 2 * X := by
  have h := kernel_le X β
  rw [abs_mul,Nat.abs_cast,mul_add,mul_one]
  by_cases hz : β = 0
  · subst β
    rw [abs_zero,mul_zero,mul_zero]
    linarith [Nat.cast_nonneg (α := ℝ) X]
  have he : geom 0 X β = ee β * kernel X β := by
    unfold geom kernel
    rw [mul_sum]
    symm
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      rw [mem_Ioc]
      omega
    · intro i _ j _ he
      omega
    · intro i hi
      rw [mem_Ioc] at hi
      exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
    · intro i _
      rw [← ee_add]
      congr 1
      push_cast
      ring
  have hu := abs_pos.mpr hz
  have h1 : ‖geom 0 X β‖ ≤ 1 / (2*|β|) :=
    KcOmegaVeryShortAsymptotic.ShortParseval.norm_sum_Ioc_ee_le _ _ hu hβ
  rw [he,norm_mul,norm_ee,one_mul,le_div_iff₀ (by positivity)] at h1
  linarith only [h,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) X),
    Nat.cast_nonneg (α := ℝ) X]

theorem kernel_zero (hx : 0 < X) (hj : 0 < j) (hj' : j < Y) (hb : 0 < b)
    (hX : X = b*Y) {t : ℤ} {β : ℝ}
    (he : (j:ℝ)/Y - t = b*β) :
    kernel X β = 0 := by
  have hy : 0 < Y := by omega
  let k := (j:ℤ)-t*Y
  have hk : β = (k:ℝ)/X := by
    rw [hX,Nat.cast_mul]
    dsimp [k]
    push_cast
    field_simp at he ⊢
    linarith
  rw [kernel,hk,geom_ortho hx,ite_eq_right]
  rintro ⟨z,hz⟩
  have h1 : (Y:ℤ) ∣ j := by
    refine ⟨t + b*z,?_⟩
    dsimp only [k] at hz
    rw [hX,Nat.cast_mul] at hz
    linarith
  exact not_le.mpr hj' (Nat.le_of_dvd hj (Int.natCast_dvd_natCast.mp h1))

end PCDist
