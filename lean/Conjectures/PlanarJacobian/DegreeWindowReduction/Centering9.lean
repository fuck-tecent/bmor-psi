import Conjectures.PlanarJacobian.DegreeWindowReduction.RightDefect

/-! Center the sextic with the affine variable t = r²x + p₅/6.
The argument stays over k[y]. It compares squares after substitution,
so no division by a polynomial in y is required. -/
namespace DegreeWindow

open Polynomial
noncomputable section

section Shift
variable {R : Type*} [CommRing R]

private theorem shiftIdentity9 (x r t a b c d e p₅ p₄ p₃ p₂ p₁ p₀ : R)
    (ht : 6*t = p₅)
    (ha : 2*a = r^2*p₄ - 15*t^2)
    (hb : 2*b = r^4*p₃ - 8*a*t - 20*t^3)
    (hc : 2*c = r^6*p₂ - 15*t^4 - 12*a*t^2 - 6*b*t - a^2)
    (hd : 2*d = r^8*p₁ - 6*t^5 - 8*a*t^3 - 6*b*t^2 - 2*(a^2+2*c)*t - 2*a*b)
    (he : 2*e = r^10*p₀ - t^6 - 2*a*t^4 - 2*b*t^3 - (a^2+2*c)*t^2 -
      (2*d+2*a*b)*t - b^2 - 2*a*c) :
    let s := r^2*x + t
    s^6 + 2*a*s^4 + 2*b*s^3 + (a^2+2*c)*s^2 + (2*d+2*a*b)*s +
      (b^2+2*a*c+2*e) =
    r^10*(p₀ + p₁*x + p₂*x^2 + p₃*x^3 + p₄*x^4 + p₅*x^5 + r^2*x^6) := by
  dsimp only
  linear_combination (r^2*x)^5*ht + (r^2*x)^4*ha + (r^2*x)^3*hb +
    (r^2*x)^2*hc + (r^2*x)*hd + he

private theorem polySix9 (P : R[X]) (hp : P.natDegree ≤ 6) (r : R)
    (hc : P.coeff 6 = r^2) :
    P = C (P.coeff 0) + C (P.coeff 1)*X + C (P.coeff 2)*X^2 +
      C (P.coeff 3)*X^3 + C (P.coeff 4)*X^4 + C (P.coeff 5)*X^5 + C r^2*X^6 := by
  have h := P.as_sum_range_C_mul_X_pow' (n := 7) (by omega)
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one, hc, map_pow] using h

private theorem shiftMap9 {S : Type*} [CommRing S] (j : R →+* S)
    (x : S) (r t a b c d e p₅ p₄ p₃ p₂ p₁ p₀ : R)
    (ht : 6*t = p₅)
    (ha : 2*a = r^2*p₄ - 15*t^2)
    (hb : 2*b = r^4*p₃ - 8*a*t - 20*t^3)
    (hc : 2*c = r^6*p₂ - 15*t^4 - 12*a*t^2 - 6*b*t - a^2)
    (hd : 2*d = r^8*p₁ - 6*t^5 - 8*a*t^3 - 6*b*t^2 - 2*(a^2+2*c)*t - 2*a*b)
    (he : 2*e = r^10*p₀ - t^6 - 2*a*t^4 - 2*b*t^3 - (a^2+2*c)*t^2 -
      (2*d+2*a*b)*t - b^2 - 2*a*c) :
    let s := j r^2*x + j t
    s^6 + j (2*a)*s^4 + j (2*b)*s^3 + j (a^2+2*c)*s^2 + j (2*d+2*a*b)*s +
      j (b^2+2*a*c+2*e) =
    j r^10*(j p₀ + j p₁*x + j p₂*x^2 + j p₃*x^3 + j p₄*x^4 + j p₅*x^5 + j r^2*x^6) := by
  have et := congrArg j ht
  have ea := congrArg j ha
  have eb := congrArg j hb
  have ec := congrArg j hc
  have ed := congrArg j hd
  have ee := congrArg j he
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at et ea eb ec ed ee ⊢
  exact shiftIdentity9 x (j r) (j t) (j a) (j b) (j c) (j d) (j e)
    (j p₅) (j p₄) (j p₃) (j p₂) (j p₁) (j p₀) et ea eb ec ed ee

theorem centerShape9 (P : R[X]) (r t a b v : R)
    (hv : 2*v = 1) (hp : P.natDegree ≤ 6) (h6 : P.coeff 6 = r^2)
    (ht : 6*t = P.coeff 5)
    (ha : 2*a = r^2*P.coeff 4 - 15*t^2)
    (hb : 2*b = r^4*P.coeff 3 - 8*a*t - 20*t^3) :
    ∃ c d e : R, (sextic9 a b c d e).comp (C r^2*X + C t) = C r^10 * P := by
  have half (z : R) : ∃ w, 2*w = z := ⟨v*z, by rw [← mul_assoc, hv, one_mul]⟩
  obtain ⟨c,hc⟩ := half (r^6*P.coeff 2 - 15*t^4 - 12*a*t^2 - 6*b*t - a^2)
  obtain ⟨d,hd⟩ := half (r^8*P.coeff 1 - 6*t^5 - 8*a*t^3 - 6*b*t^2 - 2*(a^2+2*c)*t - 2*a*b)
  obtain ⟨e,he⟩ := half (r^10*P.coeff 0 - t^6 - 2*a*t^4 - 2*b*t^3 - (a^2+2*c)*t^2 -
    (2*d+2*a*b)*t - b^2 - 2*a*c)
  have H := shiftMap9 (C : R →+* R[X]) X r t a b c d e _ _ _ _ _ _ ht ha hb hc hd he
  refine ⟨c,d,e,?_⟩
  rw [sextic9_shape]
  simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp]
  exact H.trans (congrArg (fun f : R[X] => C r^10*f) (polySix9 P hp r h6).symm)

end Shift

section Reflection

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private theorem approxData9 (s f v l : R[X])
    (hs : s.natDegree = 3) (hf : f.natDegree ≤ 2) (hv : v.natDegree ≤ 1)
    (hl : l.natDegree ≤ 0) (he : (s*v-f^2).natDegree ≤ 2) :
    ∃ T : R[X], T.natDegree = 9 ∧
      (T^2 - 4*((s^2 + 2*f)^3 + l*(s^2 + 2*f))).natDegree ≤ 8 := by
  let T := 2*s^3 + (6*(s*f) + 3*v)
  have hnum (n : ℕ) : (n : R[X]).natDegree ≤ 0 := (natDegree_natCast n).le
  refine ⟨T, ?_, ?_⟩
  · have sn : s ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hs]; decide)
    have hleft : (2*s^3).natDegree = 9 := by
      rw [natDegree_mul (by norm_num : (2 : R[X]) ≠ 0) (pow_ne_zero _ sn),
        natDegree_ofNat, natDegree_pow, hs]
    have hright := natDegree_add_le_of_le
      (natDegree_mul_le_of_le (hnum 6) (natDegree_mul_le_of_le hs.le hf))
      (natDegree_mul_le_of_le (hnum 3) hv)
    exact (natDegree_add_eq_left_of_natDegree_lt
      (hright.trans_lt (by rw [hleft]; decide))).trans hleft
  · have form : T^2 - 4*((s^2 + 2*f)^3 + l*(s^2 + 2*f)) =
        s^2*(12*(s*v-f^2) - 4*l) +
        (4*(s*(f*v)) + (9*v^2 + 32*(f*(s*v-f^2)) - 8*(l*f))) := by
      unfold T
      linear_combination -(defectIdentity9 s f v l 0)
    rw [form]
    have h₁ := natDegree_sub_le_of_le (natDegree_mul_le_of_le (hnum 12) he)
      (natDegree_mul_le_of_le (hnum 4) hl)
    have h₂ := natDegree_sub_le_of_le
      (natDegree_add_le_of_le
        (natDegree_mul_le_of_le (hnum 9) (natDegree_pow_le_of_le 2 hv))
        (natDegree_mul_le_of_le (hnum 32) (natDegree_mul_le_of_le hf he)))
      (natDegree_mul_le_of_le (hnum 8) (natDegree_mul_le_of_le hl hf))
    exact natDegree_add_le_of_le
      (natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 hs.le) h₁)
      (natDegree_add_le_of_le (natDegree_mul_le_of_le (hnum 4)
        (natDegree_mul_le_of_le hs.le (natDegree_mul_le_of_le hf hv))) h₂)

theorem approx9 (a b c d e l : R) :
    ∃ T : R[X], T.natDegree = 9 ∧
      (T^2 - 4*((sextic9 a b c d e)^3 + C l*sextic9 a b c d e)).natDegree ≤ 8 := by
  apply approxData9 (cubic9 a b) (quad9 a c d e) (line9 c d) _ (cubicDegree9 a b)
  · unfold quad9; compute_degree!
  · unfold line9; compute_degree!
  · simp
  · rw [smallError9]
    compute_degree!

private theorem reflectSquare9 (F S Q : R[X]) (v : R) (hv : 2*v = 1)
    (hs : S.natDegree = 1) (h : (Q^2 - F.comp S).natDegree ≤ 5)
    (ht : ∃ T : R[X], T.natDegree = 9 ∧ (T^2-4*F).natDegree ≤ 8) :
    ∃ q : R[X], (q^2).comp S = Q^2 := by
  obtain ⟨T,h9,h8⟩ := ht
  have h9' : (T.comp S).natDegree = 9 := by rw [natDegree_comp, h9, hs, mul_one]
  have h8' : ((T^2 - 4*F).comp S).natDegree ≤ 8 := by
    rwa [natDegree_comp, hs, mul_one]
  have h4 : (4 : R[X]).natDegree ≤ 0 := by simp
  have hsub := natDegree_sub_le_of_le (natDegree_mul_le_of_le h4 h) h8'
  have hexp : (2*Q-T.comp S)*(2*Q+T.comp S) =
      4*(Q^2-F.comp S) - (T^2 - 4*F).comp S := by
    rw [sub_comp, pow_comp, mul_comp, ofNat_comp]
    ring
  have hz := productZero9 Q (T.comp S) h9' (by rw [hexp]; exact hsub)
  refine ⟨C v*T, ?_⟩
  have hvc : 2*C v = (1 : R[X]) := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (C : R →+* R[X]) hv
  rw [pow_comp, mul_comp, C_comp]
  apply mul_left_cancel₀ (by norm_num : (4 : R[X]) ≠ 0)
  calc
    4 * (C v*T.comp S)^2 = (2*C v)^2 * (T.comp S)^2 := by ring
    _ = 4*Q^2 := by
      rw [hvc, one_pow, one_mul]
      linear_combination -hz

theorem scaledDefect9 (p P Q W : R[X]) (l r t v : R) (hr : r ≠ 0)
    (hv : 2*v = 1) (h : W = Q^2-P^3-C l*P) (hw : W.natDegree ≤ 5)
    (hP : p.comp (C r^2*X+C t) = C r^10*P)
    (ht : ∃ T : R[X], T.natDegree = 9 ∧ (T^2-4*(p^3+C (r^20*l)*p)).natDegree ≤ 8) :
    ∃ q : R[X], (q^2-p^3-C (r^20*l)*p).natDegree ≤ 5 ∧
      (q^2-p^3-C (r^20*l)*p).coeff 5 = r^20*W.coeff 5 := by
  let S := C r^2*X+C t
  have hs : S.natDegree = 1 := by
    unfold S
    rw [natDegree_add_C, ← map_pow, natDegree_C_mul_X _ (pow_ne_zero _ hr)]
  have hx : S.leadingCoeff = r^2 := by
    rw [leadingCoeff, hs]
    simp [S, ← map_pow, coeff_C]
  let F := p^3+C (r^20*l)*p
  have hf : (C r^15*Q)^2 - F.comp S = C (r^30)*W := by
    unfold F S
    rw [add_comp, pow_comp, mul_comp, C_comp, hP, h, map_mul, map_pow, map_pow]
    ring
  have hu : (C (r^30)*W).natDegree ≤ 5 := by rwa [natDegree_C_mul (pow_ne_zero _ hr)]
  obtain ⟨q,hq⟩ := reflectSquare9 F S (C r^15*Q) v hv hs (by rw [hf]; exact hu) ht
  let D := q^2-p^3-C (r^20*l)*p
  have hd : D.comp S = C (r^30)*W := by
    change (q^2-p^3-C (r^20*l)*p).comp S = _
    rw [sub_sub, sub_comp, hq]
    exact hf
  have hd5 : D.natDegree ≤ 5 := by
    have : (D.comp S).natDegree ≤ 5 := by rw [hd]; exact hu
    rwa [natDegree_comp, hs, mul_one] at this
  refine ⟨q,hd5,?_⟩
  have hc : (D.comp S).coeff 5 = D.coeff 5 * (r^2)^5 := by
    rcases hd5.eq_or_lt with h5|h5
    · have hh := D.coeff_comp_degree_mul_degree (ne_zero_of_eq_one hs)
      simpa only [hs, mul_one, h5, hx, show D.leadingCoeff = D.coeff 5 by rw [leadingCoeff,h5]]
        using hh
    · have h5' : (D.comp S).natDegree < 5 := by rwa [natDegree_comp, hs, mul_one]
      rw [coeff_eq_zero_of_natDegree_lt h5', coeff_eq_zero_of_natDegree_lt h5, zero_mul]
  rw [hd, coeff_C_mul] at hc
  change D.coeff 5 = _
  apply mul_right_cancel₀ (pow_ne_zero 5 (pow_ne_zero 2 hr))
  rw [← hc]
  ring

end Reflection

section Bounds
variable {k : Type*} [Field k] [CharZero k]

theorem lowBounds9 {S : Type*} [CommRing S] (x p₄ p₃ t v r : S)
    (v₄ : x^10 ∣ p₄) (v₃ : x^7 ∣ p₃) (vt : x^13 ∣ t) (vr : x^8 ∣ r) :
    let a := v * (r^2*p₄ - 15*t^2)
    let b := v * (r^4*p₃ - 8*a*t - 20*t^3)
    x^26 ∣ a ∧ x^39 ∣ b := by
  obtain ⟨r',rfl⟩ := vr
  obtain ⟨t',rfl⟩ := vt
  obtain ⟨u,rfl⟩ := v₄
  obtain ⟨w,rfl⟩ := v₃
  let a' := v*(r'^2*u - 15*t'^2)
  dsimp only
  constructor
  · exact ⟨a', by unfold a'; ring⟩
  · exact ⟨v*(r'^4*w - 8*a'*t' - 20*t'^3), by unfold a'; ring⟩

omit [CharZero k] in
private theorem highBounds9 (p₄ p₃ t v r : k[X])
    (h₄ : p₄.natDegree ≤ 17) (h₃ : p₃.natDegree ≤ 17)
    (ht : t.natDegree ≤ 17) (hv : v.natDegree ≤ 0) (hr : r.natDegree ≤ 9) :
    let a := v * (r^2*p₄ - 15*t^2)
    let b := v * (r^4*p₃ - 8*a*t - 20*t^3)
    a.natDegree ≤ 35 ∧ b.natDegree ≤ 53 := by
  have hnum (n : ℕ) : (n : k[X]).natDegree ≤ 0 := (natDegree_natCast n).le
  have ha : (v * (r^2*p₄ - 15*t^2)).natDegree ≤ 35 := natDegree_mul_le_of_le hv
    (natDegree_sub_le_of_le (natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 hr) h₄)
      (natDegree_mul_le_of_le (hnum 15) (natDegree_pow_le_of_le 2 ht)))
  exact ⟨ha, natDegree_mul_le_of_le hv
    (natDegree_sub_le_of_le
      (natDegree_sub_le_of_le (natDegree_mul_le_of_le (natDegree_pow_le_of_le 4 hr) h₃)
        (natDegree_mul_le_of_le (natDegree_mul_le_of_le (hnum 8) ha) ht))
      (natDegree_mul_le_of_le (hnum 20) (natDegree_pow_le_of_le 3 ht)))⟩

private theorem shiftCoefficients9 (p₅ p₄ p₃ : k[X])
    (h₅ : p₅.natDegree ≤ 17) (h₄ : p₄.natDegree ≤ 17) (h₃ : p₃.natDegree ≤ 17)
    (v₅ : X^13 ∣ p₅) (v₄ : X^10 ∣ p₄) (v₃ : X^7 ∣ p₃) :
    ∃ t a b : k[X], 6*t = p₅ ∧ 2*a = (face9 k)^2*p₄ - 15*t^2 ∧
    2*b = (face9 k)^4*p₃ - 8*a*t - 20*t^3 ∧
    a.natDegree ≤ 35 ∧ b.natDegree ≤ 53 ∧ X^26 ∣ a ∧ X^39 ∣ b := by
  let v := C ((2 : k)⁻¹)
  let v' := C ((6 : k)⁻¹)
  let t := v' * p₅
  let a := v * ((face9 k)^2*p₄ - 15*t^2)
  let b := v * ((face9 k)^4*p₃ - 8*a*t - 20*t^3)
  have hv : 2*v = 1 := by
    have := congrArg (C : k →+* k[X]) (mul_inv_cancel₀ (by norm_num : (2 : k) ≠ 0))
    simpa only [map_mul, map_ofNat, map_one] using this
  have hv' : 6*v' = 1 := by
    have := congrArg (C : k →+* k[X]) (mul_inv_cancel₀ (by norm_num : (6 : k) ≠ 0))
    simpa only [map_mul, map_ofNat, map_one] using this
  have hr : (face9 k).natDegree ≤ 9 := by unfold face9; compute_degree!
  have ht : t.natDegree ≤ 17 := natDegree_mul_le_of_le (natDegree_C _).le h₅
  have vr : X^8 ∣ face9 k := dvd_mul_right _ _
  have vt : X^13 ∣ t := dvd_mul_of_dvd_right v₅ v'
  have hbnd := highBounds9 p₄ p₃ t v _ h₄ h₃ ht (natDegree_C _).le hr
  have vbnd := lowBounds9 X p₄ p₃ t v _ v₄ v₃ vt vr
  have ha : a.natDegree ≤ 35 := hbnd.1
  have hb : b.natDegree ≤ 53 := hbnd.2
  have va : X^26 ∣ a := vbnd.1
  have vb : X^39 ∣ b := vbnd.2
  refine ⟨t,a,b,?_,?_,?_,ha,hb,va,vb⟩
  · unfold t; rw [← mul_assoc, hv', one_mul]
  · unfold a; rw [← mul_assoc, hv, one_mul]
  · unfold b; rw [← mul_assoc, hv, one_mul]

/-- The uncentered chart can be excluded using only the three adjacent
coefficient bounds for P and the order-five defect equation. -/
theorem excludeSexticChart9 [IsAlgClosed k] {u : k} (hu : u ≠ 0)
    (P Q W : Polynomial (Polynomial k)) (l : k[X])
    (hp : P.natDegree ≤ 6) (h6 : P.coeff 6 = (face9 k)^2)
    (h₅ : (P.coeff 5).natDegree ≤ 17) (h₄ : (P.coeff 4).natDegree ≤ 17)
    (h₃ : (P.coeff 3).natDegree ≤ 17)
    (v₅ : X^13 ∣ P.coeff 5) (v₄ : X^10 ∣ P.coeff 4) (v₃ : X^7 ∣ P.coeff 3)
    (hW : W = Q^2-P^3-C l*P) (hw : W.natDegree ≤ 5)
    (hj : (P.derivative * dy9 W - dy9 P * W.derivative).coeff 10 =
      2*C (-455*u)*(face9 k)^3) : False := by
  obtain ⟨t,a,b,ht,ha,hb,da,db,va,vb⟩ :=
    shiftCoefficients9 _ _ _ h₅ h₄ h₃ v₅ v₄ v₃
  have hv : 2*C ((2 : k)⁻¹) = 1 := by
    have := congrArg (C : k →+* k[X]) (mul_inv_cancel₀ (by norm_num : (2 : k) ≠ 0))
    simpa only [map_mul, map_ofNat, map_one] using this
  obtain ⟨c,d,e,hc⟩ := centerShape9 P (face9 k) t a b _ hv hp h6 ht ha hb
  have hr : face9 k ≠ 0 := by
    unfold face9
    exact mul_ne_zero (pow_ne_zero 8 X_ne_zero)
      (by simpa using X_sub_C_ne_zero (-1 : k))
  obtain ⟨q,hq,hq5⟩ := scaledDefect9 _ P Q W l _ t _ hr hv hW hw hc
    (approx9 a b c d e _)
  exact excludeRight9 hu P W hp hw h6 hj a b c d e _ q da db va vb hq hq5

end Bounds

end
end DegreeWindow
