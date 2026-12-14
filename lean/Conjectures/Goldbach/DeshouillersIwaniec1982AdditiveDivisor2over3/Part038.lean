import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part002

section
namespace DiAdditiveResearch
open MeasureTheory Complex Set
open scoped Topology
noncomputable section

/-- Two integrations by parts with a normalized reciprocal phase speed.
The expression on the right contains only the weight and the reciprocal speed
through their second derivatives. -/
theorem twice_parts_weight {a b L : ℝ} (hab : a ≤ b)
    (w w' w'' k k' k'' E E' : ℝ → ℂ)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (w' x) x)
    (hw' : ∀ x ∈ Icc a b, HasDerivAt w' (w'' x) x)
    (hk : ∀ x ∈ Icc a b, HasDerivAt k (k' x) x)
    (hk' : ∀ x ∈ Icc a b, HasDerivAt k' (k'' x) x)
    (he : ∀ x ∈ Icc a b, HasDerivAt E (E' x) x)
    (hcw : ContinuousOn w'' (Icc a b)) (hck : ContinuousOn k'' (Icc a b))
    (hce : ContinuousOn E' (Icc a b))
    (hid : ∀ x ∈ Icc a b, k x * E' x = (L : ℂ) * E x)
    (hwa : w a = 0) (hwb : w b = 0) (hw'a : w' a = 0) (hw'b : w' b = 0) :
    (L : ℂ)^2 * (∫ x in a..b, w x * E x) =
      ∫ x in a..b, (w'' x * k x^2 + 3*w' x*k x*k' x +
        w x*((k' x)^2+k x*k'' x)) * E x := by
  have cw : ContinuousOn w (Icc a b) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have cw' : ContinuousOn w' (Icc a b) := fun x hx => (hw' x hx).continuousAt.continuousWithinAt
  have ck : ContinuousOn k (Icc a b) := fun x hx => (hk x hx).continuousAt.continuousWithinAt
  have ck' : ContinuousOn k' (Icc a b) := fun x hx => (hk' x hx).continuousAt.continuousWithinAt
  have step (u U : ℝ → ℂ) (hu : ∀ x ∈ Icc a b, HasDerivAt (fun t => u t*k t) (U x) x)
      (hc : ContinuousOn U (Icc a b)) (ua : u a = 0) (ub : u b = 0) :
      (L : ℂ) * (∫ x in a..b, u x * E x) = -(∫ x in a..b, U x * E x) := by
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun x (hx : x ∈ uIcc a b) => (hu x (by rwa [uIcc_of_le hab] at hx)).hasDerivWithinAt)
      (fun x (hx : x ∈ uIcc a b) => (he x (by rwa [uIcc_of_le hab] at hx)).hasDerivWithinAt)
      ((show ContinuousOn U (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable)
      ((show ContinuousOn E' (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable)
    calc
      _ = ∫ x in a..b, (u x*k x)*E' x := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        change (L : ℂ) * (u x * E x) = (u x*k x)*E' x
        rw [mul_assoc (u x), hid x hx]
        ring
      _ = _ := by simpa only [ua,ub,zero_mul,sub_zero,zero_sub] using hparts
  let U := fun x => w' x*k x + w x*k' x
  let U' := fun x => (w'' x*k x + w' x*k' x) + (w' x*k' x + w x*k'' x)
  have hU (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt U (U' x) x := by
    exact ((hw' x hx).mul (hk x hx)).add ((hw x hx).mul (hk' x hx))
  have cU : ContinuousOn U (Icc a b) := (cw'.mul ck).add (cw.mul ck')
  have cU' : ContinuousOn U' (Icc a b) := ((hcw.mul ck).add (cw'.mul ck')).add
    ((cw'.mul ck').add (cw.mul hck))
  have one := step w U (fun x hx => (hw x hx).mul (hk x hx)) cU hwa hwb
  have two := step U (fun x => U' x*k x + U x*k' x)
    (fun x hx => (hU x hx).mul (hk x hx)) ((cU'.mul ck).add (cU.mul ck'))
    (by simp [U,hwa,hw'a]) (by simp [U,hwb,hw'b])
  calc
    _ = (L : ℂ) * ((L : ℂ) * (∫ x in a..b, w x * E x)) := by ring
    _ = ∫ x in a..b, (U' x*k x+U x*k' x)*E x := by rw [one,mul_neg,two,neg_neg]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [U,U']
      ring

end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch
open Set
noncomputable section

/-- Separation from the stationary frequency on the normalized interval [1,8]. -/
theorem separated_log_speed {v r t : ℝ} (ht : t ∈ Icc (1:ℝ) 8)
    (h : 2*|r| ≤ |v| ∨ 16*|v| ≤ |r|) : |v|+|r| ≤ 3*|v*t+r| := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hlow : |v| ≤ |v*t| := by
    rw [abs_mul,abs_of_nonneg ht0]
    nlinarith [mul_nonneg (abs_nonneg v) (sub_nonneg.mpr ht.1)]
  have hupp : |v*t| ≤ 8*|v| := by
    rw [abs_mul,abs_of_nonneg ht0]
    nlinarith [mul_nonneg (abs_nonneg v) (sub_nonneg.mpr ht.2)]
  rcases h with h | h
  · have hh := abs_add_le (v*t+r) (-r)
    rw [show v*t+r+-r=v*t by ring,abs_neg] at hh
    linarith
  · have hh := abs_add_le (v*t+r) (-(v*t))
    rw [show v*t+r+ -(v*t)=r by ring,abs_neg] at hh
    linarith

/-- Derivatives of the normalized reciprocal speed for v*t + r*log t.
The factor -i that converts the real speed to the exponential speed is constant. -/
theorem reciprocal_log_speed_derivs (L v r t : ℝ) (h : v*t+r ≠ 0) :
    HasDerivAt (fun x : ℝ => L*x/(v*x+r)) (L*r/(v*t+r)^2) t ∧
    HasDerivAt (fun x : ℝ => L*r/(v*x+r)^2) (-(2*L*r*v)/(v*t+r)^3) t := by
  have hden : HasDerivAt (fun x : ℝ => v*x+r) v t := by
    simpa using (((hasDerivAt_id t).const_mul v).add_const r)
  have hnum : HasDerivAt (fun x : ℝ => L*x) L t := by
    simpa using (hasDerivAt_id t).const_mul L
  constructor
  · convert hnum.div hden h using 1 <;> first | rfl | (field_simp [h] <;> ring)
  · convert (hasDerivAt_const t (L*r)).div (hden.pow 2) (pow_ne_zero 2 h) using 1 <;>
      first | rfl | (simp only [Pi.pow_apply] <;> field_simp [h] <;> ring)

/-- Uniform bounds for the reciprocal speed and its first two derivatives
when the frequency sum dominates each separate term and the phase is separated. -/
theorem reciprocal_log_speed_bounds {L v r t : ℝ} (hL : 0 < L) (ht : |t| ≤ 8)
    (hv : |v| ≤ L) (hr : |r| ≤ L) (hs : L ≤ 3*|v*t+r|) :
    |L*t/(v*t+r)| ≤ 24 ∧ |L*r/(v*t+r)^2| ≤ 9 ∧
      |-(2*L*r*v)/(v*t+r)^3| ≤ 54 := by
  let d := |v*t+r|
  have hd : 0 < d := by dsimp [d]; linarith
  have h3 : L ≤ 3*d := hs
  have h2 : L*|r| ≤ (3*d)*(3*d) :=
    mul_le_mul h3 (hr.trans h3) (abs_nonneg r) (by positivity)
  have hc : L*|r| * |v| ≤ (3*d)*(3*d)*(3*d) :=
    mul_le_mul h2 (hv.trans h3) (abs_nonneg v) (by positivity)
  simp only [abs_div,abs_neg,abs_mul,abs_pow,abs_of_pos hL,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change L*|t| / d ≤ 24 ∧ L*|r| / d^2 ≤ 9 ∧ 2*L*|r| * |v| / d^3 ≤ 54
  refine ⟨(div_le_iff₀ hd).2 ?_, (div_le_iff₀ (pow_pos hd 2)).2 ?_,
    (div_le_iff₀ (pow_pos hd 3)).2 ?_⟩
  · have hh := mul_le_mul h3 ht (abs_nonneg t) (by positivity : 0 ≤ 3*d)
    linarith
  · nlinarith only [h2]
  · nlinarith only [hc]

end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch
open MeasureTheory Complex Set
noncomputable section

/-- The off-resonant oscillatory integral in the normalized physical variable:
two powers of the frequency sum for a compact C² weight, with an explicit constant. -/
theorem nonresonant_weighted_log_linear {a b v r W : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 8)
    (hfreq : 0 < |v|+|r|) (hsep : 2*|r| ≤ |v| ∨ 16*|v| ≤ |r|)
    (w w' w'' : ℝ → ℂ)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc a b, HasDerivAt w' (w'' t) t)
    (hcw : ContinuousOn w'' (Icc a b))
    (hW : ∀ t ∈ Icc a b, ‖w t‖ ≤ W ∧ ‖w' t‖ ≤ W ∧ ‖w'' t‖ ≤ W)
    (hwa : w a = 0) (hwb : w b = 0) (hw'a : w' a = 0) (hw'b : w' b = 0) :
    ‖∫ t in a..b, w t*Complex.exp (((v*t+r*Real.log t : ℝ):ℂ)*I)‖ ≤
      2601*(b-a)*W / (|v|+|r|)^2 := by
  let L := |v|+|r|
  let F (t : ℝ) := v*t+r*Real.log t
  let p (t : ℝ) := v+r/t
  let E (t : ℝ) := Complex.exp ((F t : ℂ)*I)
  let E' (t : ℝ) := (p t : ℂ)*I*E t
  let K (t : ℝ) := L*t/(v*t+r)
  let K1 (t : ℝ) := L*r/(v*t+r)^2
  let K2 (t : ℝ) := -(2*L*r*v)/(v*t+r)^3
  let k (t : ℝ) := -I*(K t : ℂ)
  let k' (t : ℝ) := -I*(K1 t : ℂ)
  let k'' (t : ℝ) := -I*(K2 t : ℂ)
  have hL : 0 < L := hfreq
  have ht0 (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (ha.trans ht.1)
  have hs (t : ℝ) (ht : t ∈ Icc a b) : L ≤ 3*|v*t+r| :=
    separated_log_speed ⟨ha.trans ht.1,ht.2.trans hb⟩ hsep
  have hden (t : ℝ) (ht : t ∈ Icc a b) : v*t+r ≠ 0 := by
    intro hz
    have h := hs t ht
    simp only [hz,abs_zero,mul_zero] at h
    exact (not_lt_of_ge h) hL
  have hder (t : ℝ) (ht : t ∈ Icc a b) := reciprocal_log_speed_derivs L v r t (hden t ht)
  have hk (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt k (k' t) t :=
    (hder t ht).1.ofReal_comp.const_mul (-I)
  have hk' (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt k' (k'' t) t :=
    (hder t ht).2.ofReal_comp.const_mul (-I)
  have hck : ContinuousOn k'' (Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hn := hden t ht
    dsimp [k'',K2]
    fun_prop (disch := first | assumption | positivity)
  have hF (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F (p t) t := by
    have hd := ((hasDerivAt_id t).const_mul v).add ((Real.hasDerivAt_log (ht0 t ht).ne').const_mul r)
    convert hd using 1 <;> simp [F,p,id_eq,div_eq_mul_inv,Pi.add_def]
  have he (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt E (E' t) t := by
    convert ((hF t ht).ofReal_comp.mul_const I).cexp using 1
    dsimp [E',E]
    ring
  have hce : ContinuousOn E' (Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hn := (ht0 t ht).ne'
    have hec : ContinuousAt E t := (he t ht).continuousAt
    unfold E' p
    fun_prop (disch := assumption)
  have hid (t : ℝ) (ht : t ∈ Icc a b) : k t*E' t = (L:ℂ)*E t := by
    have hreal : K t*p t = L := by
      dsimp [K,p]
      have hx : t*(v+r/t) = v*t+r := by field_simp [(ht0 t ht).ne'] <;> ring
      calc _ = L * ((t*(v+r/t))/(v*t+r)) := by ring
           _ = L := by rw [hx,div_self (hden t ht),mul_one]
    have hcomplex : (K t:ℂ)*(p t:ℂ) = (L:ℂ) := by exact_mod_cast hreal
    calc k t*E' t = -(I*I)*((K t:ℂ)*(p t:ℂ))*E t := by dsimp [k,E']; ring
         _ = _ := by rw [Complex.I_mul_I,neg_neg,one_mul,hcomplex]
  have hparts := twice_parts_weight hab w w' w'' k k' k'' E E' hw hw' hk hk' he hcw hck hce hid
    hwa hwb hw'a hw'b
  let V (t : ℝ) := w'' t*k t^2 + 3*w' t*k t*k' t + w t*((k' t)^2+k t*k'' t)
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW a (left_mem_Icc.mpr hab)).1
  have hB (t : ℝ) (ht : t ∈ Icc a b) : ‖k t‖ ≤ 24 ∧ ‖k' t‖ ≤ 9 ∧ ‖k'' t‖ ≤ 54 := by
    have h := reciprocal_log_speed_bounds hL (show |t| ≤ 8 by rw [abs_of_pos (ht0 t ht)]; exact ht.2.trans hb)
      (show |v| ≤ L by dsimp [L]; linarith [abs_nonneg r])
      (show |r| ≤ L by dsimp [L]; linarith [abs_nonneg v]) (hs t ht)
    simpa only [k,k',k'',K,K1,K2,norm_mul,norm_neg,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs] using h
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : ‖V t * E t‖ ≤ 2601*W := by
    obtain ⟨b0,b1,b2⟩ := hB t ht
    obtain ⟨w0,w1,w2⟩ := hW t ht
    rw [norm_mul,show ‖E t‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
    dsimp only [V]
    calc
      _ ≤ (‖w'' t*k t^2‖ + ‖3*w' t*k t*k' t‖) + ‖w t*((k' t)^2+k t*k'' t)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖w'' t‖*‖k t‖^2 + 3*‖w' t‖*‖k t‖*‖k' t‖) +
          ‖w t‖*(‖k' t‖^2+‖k t‖*‖k'' t‖) := by
        simp only [norm_mul,norm_pow,Complex.norm_ofNat]
        gcongr
        exact (norm_add_le _ _).trans_eq (by simp only [norm_pow,norm_mul])
      _ ≤ (W*24^2 + 3*W*24*9) + W*(9^2+24*54) := by gcongr
      _ = _ := by ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (f:=fun t => V t*E t) (C:=2601*W) (fun t ht => by
      rw [uIoc_of_le hab] at ht
      exact hpoint t ⟨ht.1.le,ht.2⟩)
  change ‖∫ t in a..b, w t*E t‖ ≤ 2601*(b-a)*W/L^2
  apply (le_div_iff₀ (sq_pos_of_pos hL)).2
  have hn := congrArg norm hparts
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL] at hn
  change L^2 * ‖∫ t in a..b, w t*E t‖ = ‖∫ t in a..b, V t*E t‖ at hn
  rw [mul_comm _ (L^2),hn]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab),mul_comm,mul_left_comm,mul_assoc] using hi

end
end DiAdditiveResearch
end
