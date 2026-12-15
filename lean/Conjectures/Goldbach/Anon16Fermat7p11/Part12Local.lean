import Conjectures.Goldbach.Anon16Fermat7p11.Part12Units

noncomputable section
namespace F711.Dyadic
open WithZero
variable {E : Type} [Field E]

def approx (π c x y : E) := (π^2*x-c+4*x^11)/y^2

def scale (π s x y : E) := (π/y+2*x^5/y)/(1+s*(2*x^5/y/π))

set_option maxHeartbeats 800000 in
theorem scale_identity (π c s x y : E) (hπ : π ≠ 0) (hy : y ≠ 0)
    (hz : 1+s*(2*x^5/y/π) ≠ 0) :
    ((x-c/π^2)*scale π s x y ^ 2 - approx π c x y)*(1+s*(2*x^5/y/π))^2 =
    4*π*x^5*(x-c/π^2)/y^2 - 2*approx π c x y*s*(2*x^5/y/π)
      - (c+s^2*approx π c x y)*(2*x^5/y/π)^2 := by
  rw [scale,sub_mul,mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  unfold approx
  field_simp
  ring

theorem exp_pow (a : ℤ) (n : ℕ) : exp a ^ n = exp ((n:ℤ)*a) := by
  rw [← exp_nsmul,nsmul_eq_mul]

variable (v : Valuation E ℤᵐ⁰)

theorem exp_ne {a : E} {n : ℤ} (h : v a = exp n) : a ≠ 0 :=
  v.ne_zero_iff.mp (by rw [h]; exact exp_ne_zero)

/-- Positive exponents denote poles. This is the dichotomy for dyadic points
of residue extension degree at most five. -/
def Sizes (e X Y : ℤ) : Prop := (X ≤ 0 ∧ Y = 0) ∨ (22*e ≤ 5*X ∧ 2*Y = 11*X-22*e)

set_option maxHeartbeats 600000 in
theorem estimates {π a b c x y : E} {e X Y : ℤ} (he : 0 < e)
    (h2 : v 2 = exp (-11*e)) (hπ : v π = exp (-e)) (hc : v c = 1)
    (ha : v a = 1) (hb : v b = 1) (hcurve : y^2 = a+4*b*x^11)
    (hx : v x ≤ exp X) (hy : v y = exp Y) (hsz : Sizes e X Y) :
    v (approx π c x y) = 1 ∧ (0 < X → v (b*approx π c x y-1) ≤ v 2) := by
  have h4 : v 4 = exp (-22*e) := by
    rw [show (4:E)=2^2 by norm_num,map_pow,h2,exp_pow]
    congr 1
    omega
  have hpx : v (π^2*x) ≤ exp (-2*e+X) := by
    rw [map_mul,map_pow,hπ,exp_pow]
    convert mul_le_mul_right hx (exp ((2:ℤ)* -e)) using 1
    rw [← exp_add]; congr 1; omega
  have hxy : v (π^2*x-c) ≤ exp (max (-2*e+X) 0) := by
    apply v.map_sub_le
    · exact hpx.trans (exp_le_exp.mpr (le_max_left _ _))
    · rw [hc,← exp_zero,exp_le_exp]; exact le_max_right _ _
  have hnum : v (4*x^11) ≤ exp (-22*e+11*X) := by
    rw [map_mul,map_pow,h4,exp_add]
    apply mul_le_mul_right
    simpa only [exp_pow,Nat.cast_ofNat] using pow_le_pow_left₀ zero_le hx 11
  have hy0 := exp_ne v hy
  rcases hsz with ⟨hx0,hyv⟩|⟨hx0,hyv⟩
  · refine ⟨?_,fun h => False.elim (by omega)⟩
    have hv : v (π^2*x-c) = 1 := by
      rw [v.map_sub_eq_of_lt_right,hc]
      rw [hc,← exp_zero]
      exact hpx.trans_lt (exp_lt_exp.mpr (by omega))
    have ht : v (4*x^11) < v (π^2*x-c) := by
      rw [hv,← exp_zero]
      exact hnum.trans_lt (exp_lt_exp.mpr (by omega))
    rw [approx,Valuation.map_div,v.map_add_eq_of_lt_left ht,hv,map_pow,hy,hyv,exp_zero,one_pow,div_one]
  have hdiff : v (b*approx π c x y-1) ≤ v 2 := by
    have h : b*approx π c x y - 1 = (b*(π^2*x-c)-a)/y^2 := by
      rw [approx,mul_div_assoc',div_sub_one (pow_ne_zero _ hy0)]
      rw [hcurve]; ring
    rw [h,Valuation.map_div,map_pow,hy,exp_pow,h2]
    have hh : v (b*(π^2*x-c)-a) ≤ exp (max (-2*e+X) 0) := by
      apply v.map_sub_le
      · rw [map_mul,hb,one_mul]; exact hxy
      · rw [ha,← exp_zero,exp_le_exp]; exact le_max_right _ _
    apply (div_le_div_of_nonneg_right hh zero_le).trans
    rw [← exp_sub,exp_le_exp]
    omega
  refine ⟨?_,fun _ => hdiff⟩
  have ht : v (b*approx π c x y-1) < 1 := by
    rw [h2] at hdiff
    rw [← exp_zero]
    exact hdiff.trans_lt (exp_lt_exp.mpr (by omega))
  have h := v.map_one_add_of_lt ht
  rw [add_sub_cancel, map_mul,hb,one_mul] at h
  exact h

set_option maxHeartbeats 800000 in
theorem normalized {π a b c x y s : E} {e X Y : ℤ} (he : 0 < e)
    (h2 : v 2 = exp (-11*e)) (hπ : v π = exp (-e)) (hc : v c = 1)
    (ha : v a = 1) (hb : v b = 1) (hcurve : y^2 = a+4*b*x^11)
    (hx : v x ≤ exp X) (hy : v y = exp Y) (hsz : Sizes e X Y)
    (hs : v s ≤ 1) (hsq : v (s^2+c*b) ≤ v 2) :
    v (approx π c x y) = 1 ∧
    v ((x-c/π^2)*scale π s x y ^ 2 - approx π c x y) ≤ v 2 := by
  obtain ⟨hH,hbH⟩ := estimates v he h2 hπ hc ha hb hcurve hx hy hsz
  refine ⟨hH,?_⟩
  have hw : v (2*x^5/y/π) ≤ exp (-10*e+5*X-Y) := by
    rw [Valuation.map_div,Valuation.map_div,map_mul,map_pow,h2,hy,hπ]
    have h := mul_le_mul_right (pow_le_pow_left₀ zero_le hx 5) (exp (-11*e))
    apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h zero_le) zero_le).trans
    rw [exp_pow,← exp_add,← exp_sub,← exp_sub,exp_le_exp]
    omega
  have hw' : v (2*x^5/y/π) < 1 := by
    rw [← exp_zero]
    exact hw.trans_lt (exp_lt_exp.mpr (by unfold Sizes at hsz; omega))
  have hz : v (1+s*(2*x^5/y/π)) = 1 := by
    apply v.map_one_add_of_lt
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hs zero_le).trans_lt (by rwa [one_mul])
  have ht : v (x-c/π^2) ≤ exp (max X (2*e)) := by
    apply v.map_sub_le
    · exact hx.trans (exp_le_exp.mpr (le_max_left _ _))
    rw [Valuation.map_div,map_pow,hc,hπ,exp_pow,← exp_zero,← exp_sub,exp_le_exp]
    omega
  have h4 : v 4 = exp (-22*e) := by
    rw [show (4:E)=2^2 by norm_num,map_pow,h2,exp_pow]
    congr 1
    omega
  have first : v (4*π*x^5*(x-c/π^2)/y^2) ≤ v 2 := by
    rw [Valuation.map_div,map_mul,map_mul,map_mul,map_pow,map_pow,h2,h4,hπ,hy]
    have hu := mul_le_mul (mul_le_mul_right (pow_le_pow_left₀ zero_le hx 5)
      (exp (-22*e)*exp (-e))) ht zero_le zero_le
    apply (div_le_div_of_nonneg_right hu zero_le).trans
    rw [exp_pow,exp_pow,← exp_add,← exp_add,← exp_add,← exp_sub,exp_le_exp]
    unfold Sizes at hsz
    omega
  have second : v (2*approx π c x y*s*(2*x^5/y/π)) ≤ v 2 := by
    rw [map_mul,map_mul,map_mul,hH,mul_one]
    exact (mul_le_mul (mul_le_mul_right hs _) hw'.le zero_le zero_le).trans
      (by rw [mul_one,mul_one])
  have last : v ((c+s^2*approx π c x y)*(2*x^5/y/π)^2) ≤ v 2 := by
    rw [map_mul,map_pow]
    by_cases h : 0 < X
    · have ht' : v (c+s^2*approx π c x y) ≤ v 2 := by
        rw [show c+s^2*approx π c x y = (s^2+c*b)*approx π c x y-c*(b*approx π c x y-1) by ring]
        apply v.map_sub_le
        · rwa [map_mul,hH,mul_one]
        rw [map_mul,hc,one_mul]; exact hbH h
      exact (mul_le_mul ht' (pow_le_one₀ zero_le hw'.le) zero_le zero_le).trans
        (by rw [mul_one])
    have ht' : v (c+s^2*approx π c x y) ≤ 1 := by
      apply v.map_add_le hc.le
      rw [map_mul,map_pow,hH,mul_one]
      exact pow_le_one₀ zero_le hs
    apply (mul_le_mul ht' (pow_le_pow_left₀ zero_le hw 2) zero_le zero_le).trans
    rw [one_mul,exp_pow,h2,exp_le_exp]
    unfold Sizes at hsz
    omega
  have H := v.map_sub_le (v.map_sub_le first second) last
  rw [← scale_identity _ _ _ _ _ (exp_ne v hπ) (exp_ne v hy) (v.ne_zero_iff.mp
    (hz.symm ▸ one_ne_zero)),map_mul,map_pow,hz,one_pow,mul_one] at H
  exact H

/-- Given the step r in the value group of the closed point field, the
curve equation rules out a pole of odd order there. The ramification
index d of that field above two is bounded by its relative degree. -/
theorem sizes_of_curve {a b x y : E} {e r d m n : ℤ} (he : 0 < e)
    (hr : 0 < r) (hd : d ≤ 5) (hd' : r*d = 11*e)
    (h2 : v 2 = exp (-11*e)) (ha : v a = 1) (hb : v b = 1)
    (hcurve : y^2 = a+4*b*x^11) (hx : v x = exp (r*m)) (hy : v y = exp (r*n)) :
    Sizes e (r*m) (r*n) := by
  have h4 : v 4 = exp (-22*e) := by
    rw [show (4:E)=2^2 by norm_num,map_pow,h2,exp_pow]
    congr 1
    omega
  have hv : v (4*b*x^11) = exp (11*(r*m)-22*e) := by
    rw [map_mul,map_mul,h4,hb,mul_one,map_pow,hx,exp_pow,← exp_add]
    congr 1
    omega
  have heq : exp (2*(r*n)) = v (a+4*b*x^11) := by
    rw [← hcurve,map_pow,hy,exp_pow]
    norm_num
  rcases le_or_gt m 0 with hm|hm
  · have hle : r*m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le hm
    have ht : v (4*b*x^11) < v a := by
      rw [hv,ha,← exp_zero,exp_lt_exp]; omega
    rw [v.map_add_eq_of_lt_left ht,ha,← exp_zero,exp_inj] at heq
    exact Or.inl ⟨hle,by omega⟩
  have hle : r*d ≤ r*5 := mul_le_mul_of_nonneg_left hd hr.le
  have hpos : r ≤ r*m := by simpa using mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) hr.le
  have ht : v a < v (4*b*x^11) := by
    rw [hv,ha,← exp_zero,exp_lt_exp]; omega
  rw [v.map_add_eq_of_lt_right ht,hv,exp_inj] at heq
  have heven : 2*n = 11*m - 2*d := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination heq + 2*hd'
  have hge : r*2 ≤ r*m := mul_le_mul_of_nonneg_left (by omega) hr.le
  exact Or.inr ⟨by omega,heq⟩

theorem approx_eq (π c x y : E) :
    approx π c x y = (4*x^11-c)/y^2 + π^2*(x/y^2) := by
  unfold approx
  ring

/-- Both coefficients of the linear polynomial in π squared are integral.
Its norm is thus still a polynomial in π squared with integral coefficients. -/
theorem coefficient_bounds {c x y : E} {e X Y : ℤ} (he : 0 < e)
    (h2 : v 2 = exp (-11*e)) (hc : v c = 1)
    (hx : v x ≤ exp X) (hy : v y = exp Y) (hsz : Sizes e X Y) :
    v ((4*x^11-c)/y^2) ≤ 1 ∧ v (x/y^2) ≤ 1 := by
  have h4 : v 4 = exp (-22*e) := by
    rw [show (4:E)=2^2 by norm_num,map_pow,h2,exp_pow]
    congr 1
    omega
  unfold Sizes at hsz
  rw [Valuation.map_div,Valuation.map_div,map_pow,hy,exp_pow]
  constructor
  · have h : v (4*x^11-c) ≤ exp ((↑(2:ℕ):ℤ)*Y) := by
      apply v.map_sub_le
      · rw [map_mul,map_pow,h4]
        apply (mul_le_mul_right (pow_le_pow_left₀ zero_le hx 11) _).trans
        rw [exp_pow,← exp_add,exp_le_exp]
        omega
      rw [hc,← exp_zero,exp_le_exp]
      omega
    exact (div_le_div_of_nonneg_right h zero_le).trans (div_self exp_ne_zero).le
  apply (div_le_div_of_nonneg_right hx zero_le).trans
  rw [← exp_sub,← exp_zero,exp_le_exp]
  omega

end F711.Dyadic
end
