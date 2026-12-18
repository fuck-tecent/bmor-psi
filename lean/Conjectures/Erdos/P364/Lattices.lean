import Mathlib

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Frame.lean -/
section
namespace BealWork.Lattice

abbrev O (b : ℤ) := Zsqrtd (-b)
variable {b h w : ℤ}

def alpha (b h : ℤ) : O b := ⟨1,h⟩
def onLine (w h : ℤ) (z : O b) : Prop := w ∣ z.im - h*z.re
def det (z u : O b) : ℤ := z.im*u.re - z.re*u.im
def dot (z u : O b) : ℤ := z.re*u.re + b*z.im*u.im

structure Frame (w h : ℤ) (z u : O b) : Prop where
  left : onLine w h z
  right : onLine w h u
  volume : det z u = w

structure Reduced (w h : ℤ) (z u : O b) : Prop extends Frame w h z u where
  ordered : z.norm ≤ u.norm
  acute : 0 ≤ dot z u
  short : 2 * dot z u ≤ z.norm

theorem det_same (z : O b) : det z z = 0 := by simp [det,mul_comm]
theorem norm_self (z : O b) : dot z z = z.norm := by
  rw [Zsqrtd.norm_def]; unfold dot; ring

theorem det_dvd {z u : O b} (hz : onLine w h z) (hu : onLine w h u) :
    w ∣ det z u := by
  obtain ⟨p,hp⟩ := hz
  obtain ⟨q,hq⟩ := hu
  refine ⟨p*u.re - z.re*q, ?_⟩
  unfold det
  linear_combination u.re * hp - z.re * hq

theorem dot_dvd {z u : O b} (hw : w ∣ 1+b*h^2)
    (hz : onLine w h z) (hu : onLine w h u) : w ∣ dot z u := by
  obtain ⟨p,hp⟩ := hz
  obtain ⟨q,hq⟩ := hu
  obtain ⟨t,ht⟩ := hw
  refine ⟨t*z.re*u.re + b*p*u.im + b*h*z.re*q, ?_⟩
  unfold dot
  linear_combination z.re*u.re*ht + b*u.im*hp + b*h*z.re*hq

theorem norm_dvd {z : O b} (hw : w ∣ 1+b*h^2) (hz : onLine w h z) :
    w ∣ z.norm := by rw [← norm_self]; exact dot_dvd hw hz hz

lemma line_neg {z : O b} (e : onLine w h z) : onLine w h (-z) := by
  unfold onLine
  rw [Zsqrtd.im_neg, Zsqrtd.re_neg, show -z.im - h * -z.re = -(z.im-h*z.re) by ring]
  exact dvd_neg.mpr e

lemma line_add {z u : O b} (e : onLine w h z) (f : onLine w h u) :
    onLine w h (z+u) := by
  unfold onLine
  rw [Zsqrtd.im_add, Zsqrtd.re_add,
    show z.im+u.im - h*(z.re+u.re) = (z.im-h*z.re)+(u.im-h*u.re) by ring]
  exact dvd_add e f

lemma line_star {z : O b} (e : onLine w h z) : onLine w (-h) (star z) := by
  unfold onLine
  rw [Zsqrtd.im_star, Zsqrtd.re_star, show -z.im - -h * z.re = -(z.im-h*z.re) by ring]
  exact dvd_neg.mpr e

lemma Frame.transposed {z u : O b} (r : Frame w h z u) : Frame w h (-u) z := by
  refine ⟨line_neg r.right, r.left, ?_⟩
  rw [← r.volume]
  simp only [det, Zsqrtd.im_neg, Zsqrtd.re_neg]
  ring

lemma Frame.slide {z u : O b} (r : Frame w h z u) : Frame w h z (u+z) := by
  refine ⟨r.left, line_add r.right r.left, ?_⟩
  rw [← r.volume]
  simp only [det, Zsqrtd.im_add, Zsqrtd.re_add]
  ring

lemma Frame.slideBack {z u : O b} (r : Frame w h z u) : Frame w h z (u+ -z) := by
  refine ⟨r.left, line_add r.right (line_neg r.left), ?_⟩
  rw [← r.volume]
  simp only [det, Zsqrtd.im_add, Zsqrtd.re_add, Zsqrtd.im_neg, Zsqrtd.re_neg]
  ring

lemma Frame.mirror {z u : O b} (r : Frame w h z u) : Frame w (-h) (star z) (-star u) := by
  refine ⟨line_star r.left, line_neg (line_star r.right), ?_⟩
  rw [← r.volume]
  simp only [det, Zsqrtd.im_star, Zsqrtd.re_star, Zsqrtd.im_neg, Zsqrtd.re_neg]
  ring

lemma norm_add (u z : O b) : (u+z).norm = u.norm + z.norm + 2 * dot z u := by
  simp only [Zsqrtd.norm_def,Zsqrtd.re_add,Zsqrtd.im_add,dot]
  ring

lemma norm_sub (u z : O b) : (u+ -z).norm = u.norm + z.norm - 2 * dot z u := by
  simp only [Zsqrtd.norm_def,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_neg,Zsqrtd.im_neg,dot]
  ring

theorem trace_minimal (hb : 0 < b) (w h : ℤ) :
    ∃ z u : O b, Frame w h z u ∧
        (∀ z' u' : O b, Frame w h z' u' → z.norm + u.norm ≤ z'.norm + u'.norm) ∧
        z.norm ≤ u.norm := by
  let P := fun m : ℤ => ∃ z u : O b, Frame w h z u ∧ m = z.norm + u.norm
  have h0 : ∃ k, ∀ m, P m → k ≤ m := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z,u,_,rfl⟩
    exact add_nonneg (Zsqrtd.norm_nonneg (by omega) z) (Zsqrtd.norm_nonneg (by omega) u)
  have hx : ∃ m, P m := by
    refine ⟨_,alpha b h,⟨0,-w⟩,?_,rfl⟩
    constructor <;> simp [onLine,det,alpha]
  obtain ⟨_,⟨z,u,r,rfl⟩,hm⟩ := Int.exists_least_of_bdd h0 hx
  have hmin : ∀ z' u' : O b, Frame w h z' u' → z.norm+u.norm ≤ z'.norm+u'.norm :=
    fun z' u' hf => hm _ ⟨z', u', hf, rfl⟩
  rcases le_total z.norm u.norm with hn | hn
  · exact ⟨z,u,r,hmin,hn⟩
  · refine ⟨-u,z,r.transposed,?_,by rw [Zsqrtd.norm_neg]; exact hn⟩
    intro z' u' hf
    rw [Zsqrtd.norm_neg,add_comm]
    exact hmin _ _ hf

theorem reduced_frame (hb : 0 < b) (w h : ℤ) :
    ∃ h' : ℤ, (h'=h ∨ h'= -h) ∧ ∃ z u : O b, Reduced w h' z u := by
  obtain ⟨z,u,r,hmin,hord⟩ := trace_minimal hb w h
  have hplus := hmin _ _ r.slide
  have hminus := hmin _ _ r.slideBack
  rw [norm_add] at hplus
  rw [norm_sub] at hminus
  by_cases hp : 0 ≤ dot z u
  · exact ⟨h,Or.inl rfl,z,u,⟨r,hord,hp,by linarith⟩⟩
  have hmir : dot (star z) (-star u) = -dot z u := by
    simp only [dot,Zsqrtd.im_neg,Zsqrtd.re_neg,Zsqrtd.re_star,Zsqrtd.im_star]
    ring
  refine ⟨-h,Or.inr rfl,star z,-star u,r.mirror,?_,?_,?_⟩
  · simpa only [Zsqrtd.norm_conj,Zsqrtd.norm_neg] using hord
  · rw [hmir]; omega
  · rw [hmir,Zsqrtd.norm_conj]; linarith

theorem norm_det (z u : O b) :
    z.norm * u.norm - dot z u ^ 2 = b * det z u ^ 2 := by
  simp only [Zsqrtd.norm_def, dot, det]
  ring

theorem norm_pos {z u : O b} (hb : 0 < b) (hw : 0 < w)
    (r : Frame w h z u) : 0 < z.norm := by
  have hn : z ≠ 0 := by
    rintro hzero
    have := r.volume
    simp [hzero,det] at this
    omega
  exact lt_of_le_of_ne (Zsqrtd.norm_nonneg (by omega) z)
    (Ne.symm (mt (Zsqrtd.norm_eq_zero_iff (by omega) z).mp hn))

end BealWork.Lattice
end

/- Quadratic.lean -/
section
namespace BealWork.Lattice

variable {b w h a x c : ℤ} {z u : O b}

def edge (b x : ℤ) : O b := ⟨x,1⟩

def J (b a x : ℤ) : Ideal (O b) := Ideal.span {(a : O b), edge b x}

 
structure Shape (b a x c : ℤ) : Prop where
  pos : 1 ≤ a
  ordered : a ≤ c
  left : 0 ≤ 2*x
  right : 2*x ≤ a
  discr : a*c-x^2 = b
  prim : ∀ k : ℤ, k ∣ a → k ∣ 2*x → k ∣ c → k ∣ 1

structure Basis (w h a x c : ℤ) (z u : O b) : Prop extends Reduced w h z u where
  nz : z.norm = w*a
  nu : u.norm = w*c
  cross : dot z u = w*x

lemma cancel_int {t : ℤ} (ht : t ≠ 0) (y v : O b) (e : (t : O b)*y = t*v) :
    y = v := by
  have e1 := congrArg Zsqrtd.re e
  have e2 := congrArg Zsqrtd.im e
  simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
    mul_zero,zero_mul,add_zero] at e1 e2
  exact Zsqrtd.ext (mul_left_cancel₀ ht e1) (mul_left_cancel₀ ht e2)

 
theorem Frame.coords (r : Frame w h z u) (hw : 0 < w) {y : O b} (hy : onLine w h y) :
    ∃ p q : ℤ, y.re = p*z.re+q*u.re ∧ y.im = p*z.im+q*u.im := by
  obtain ⟨p,hp⟩ := det_dvd hy r.right
  obtain ⟨q,hq⟩ := det_dvd r.left hy
  have hd := r.volume
  unfold det at hp hq hd
  refine ⟨p,q,?_,?_⟩
  · apply mul_left_cancel₀ hw.ne'
    linear_combination z.re*hp + u.re*hq - y.re*hd
  · apply mul_left_cancel₀ hw.ne'
    linear_combination z.im*hp + u.im*hq - y.im*hd

theorem Basis.binary (r : Basis w h a x c z u) (hw : 0 < w) {y : O b} (hy : onLine w h y) :
    ∃ p q : ℤ, y.norm = w * (a*p^2+(2*x)*p*q+c*q^2) := by
  obtain ⟨p,q,hp,hq⟩ := r.toFrame.coords hw hy
  refine ⟨p,q,?_⟩
  have e1 := r.nz
  have e2 := r.nu
  have e3 := r.cross
  rw [Zsqrtd.norm_def,hp,hq]
  rw [Zsqrtd.norm_def] at e1 e2
  unfold dot at e3
  linear_combination p^2 * e1 + q^2 * e2 + 2*p*q * e3

lemma onLine_w (b w h : ℤ) : onLine w h (w : O b) := by
  simp [onLine]

lemma onLine_alpha (b w h : ℤ) : onLine w h (alpha b h) := by
  simp [onLine,alpha]

lemma Basis.det_eq (r : Basis w h a x c z u) (hw : 0 < w) : a*c-x^2 = b := by
  have he := norm_det z u
  rw [r.nz,r.nu,r.cross,r.volume] at he
  apply mul_left_cancel₀ (show w^2 ≠ 0 by positivity)
  linear_combination he

theorem Basis.shape (r : Basis w h a x c z u) (hb : 0 < b) (hw : 0 < w)
    (hm : w ∣ 1+b*h^2) (h4 : 4 ∣ b*h^2) : Shape b a x c := by
  have hpos := norm_pos hb hw r.toFrame
  rw [r.nz] at hpos
  have hpos' : 0 < a := pos_of_mul_pos_right hpos hw.le
  have hle := r.ordered
  rw [r.nz,r.nu] at hle
  have hd := r.det_eq hw
  have h2 := r.acute
  have h3 := r.short
  rw [r.cross] at h2
  rw [r.cross,r.nz] at h3
  refine ⟨by omega,le_of_mul_le_mul_left hle hw,?_,?_,hd,?_⟩
  · have hx : 0 ≤ x := nonneg_of_mul_nonneg_right h2 hw
    omega
  · apply le_of_mul_le_mul_left _ hw
    linarith
  · intro k hk hx hc
    obtain ⟨p,q,hpq⟩ := r.binary hw (onLine_w b w h)
    rw [Zsqrtd.norm_intCast] at hpq
    have kw : k ∣ w := by
      rw [mul_left_cancel₀ hw.ne' hpq]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left hx _) _)) (dvd_mul_of_dvd_left hc _)
    have kb : k ∣ 4*b := by
      rw [show 4*b = a*(4*c)-(2*x)^2 by linear_combination -4*hd]
      exact dvd_sub (dvd_mul_of_dvd_left hk _) (dvd_pow hx (by decide : 2 ≠ 0))
    have km := kw.trans hm
    have k4 : k ∣ 4 := by
      have ht := dvd_sub (dvd_mul_of_dvd_right km 4) (dvd_mul_of_dvd_left kb (h^2))
      rwa [show 4*(1+b*h^2)-4*b*h^2 = 4 by ring] at ht
    simpa using dvd_sub km (k4.trans h4)

lemma Shape.reduced_bound (s : Shape b a x c) : 3*a^2 ≤ 4*b := by
  have hx := s.left
  have hr := s.right
  have ha := s.pos
  nlinarith [s.discr, mul_le_mul_of_nonneg_left s.ordered (by omega : 0 ≤ a),
    mul_self_le_mul_self hx hr]

theorem basis_exists (hb : 0 < b) (hm : w ∣ 1+b*h^2) :
    ∃ h' : ℤ, (h'=h ∨ h'= -h) ∧ ∃ (z u : O b) (a x c : ℤ), Basis w h' a x c z u := by
  obtain ⟨h',hs,z,u,r⟩ := reduced_frame hb w h
  have hm' : w ∣ 1+b*h'^2 := by
    rcases hs with rfl | rfl
    · exact hm
    · rwa [neg_sq]
  obtain ⟨a,ha⟩ := norm_dvd hm' r.left
  obtain ⟨c,hc⟩ := norm_dvd hm' r.right
  obtain ⟨x,hx⟩ := dot_dvd hm' r.left r.right
  exact ⟨h',hs,z,u,a,x,c,r,ha,hc,hx⟩

theorem Basis.edge_eq (r : Basis w h a x c z u) :
    z * star u = (w : O b) * edge b x := by
  apply Zsqrtd.ext
  · simp [edge]
    have e := r.cross
    unfold dot at e
    linear_combination e
  · simp [edge]
    have e := r.volume
    unfold det at e
    linear_combination e

theorem Basis.generator (r : Basis w h a x c z u) (hw : 0 < w)
    {y : O b} (hy : onLine w h y) :
    ∃ v ∈ J b a x, z * star y = (w : O b) * v := by
  obtain ⟨p,q,hp,hq⟩ := r.toFrame.coords hw hy
  have hy' : y = p*z+q*u := by
    apply Zsqrtd.ext <;> simp [hp,hq]
  have ha : (a : O b) ∈ J b a x := Ideal.subset_span (by simp)
  have he : edge b x ∈ J b a x := Ideal.subset_span (by simp)
  refine ⟨p*(a : O b) + q*edge b x, (J b a x).add_mem
    (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ he), ?_⟩
  have hz := Zsqrtd.norm_eq_mul_conj z
  rw [r.nz,Int.cast_mul] at hz
  rw [hy',star_add, star_mul, star_mul,star_intCast,star_intCast]
  linear_combination -(p : O b) * hz + (q : O b) * r.edge_eq

theorem Basis.left_mem (r : Basis w h a x c z u) (hw : 0 < w) :
    z ∈ J b a x := by
  obtain ⟨v,hv,e⟩ := r.generator hw (onLine_w b w h)
  rw [star_intCast,mul_comm] at e
  rwa [cancel_int hw.ne' _ _ e]

end BealWork.Lattice
end

/- Products.lean -/
section
namespace BealWork.Lattice
variable {b h w a x c D E : ℤ} {z u : O b}

lemma alpha_norm (b h : ℤ) : (alpha b h).norm = 1+b*h^2 := by
  simp [Zsqrtd.norm_def,alpha]
  ring

lemma alpha_trace (b h : ℤ) : alpha b h + star (alpha b h) = 2 := by
  have e : (2 : O b) = 1+1 := by norm_num
  rw [e]
  apply Zsqrtd.ext <;> simp [alpha]

lemma alpha_product (b h : ℤ) :
    alpha b h * star (alpha b h) = ((1+b*h^2 : ℤ) : O b) := by
  rw [← Zsqrtd.norm_eq_mul_conj,alpha_norm]

lemma pow_cancel {i : ℕ} (hw : 0 < w) {v y : O b}
    (eq : (w : O b)^i * v = (w : O b)^i * y) : v = y := by
  rw [← Int.cast_pow] at eq
  exact cancel_int (show w^i ≠ 0 by positivity) _ _ eq

lemma lift_two (I : Ideal (O b)) (hwE : 1+b*h^2 = w^2*E)
    (h4 : 4 ∣ b*h^2) {v f : O b} (hv : v ∈ I) (hf : f ∈ I)
    (he : 2*v = (w : O b)^2*f) : ∃ y ∈ I, (w : O b)^2*y = v := by
  obtain ⟨k,hk⟩ := h4
  have hi : 1 = w^2*E - 2*(2*k) := by linarith
  have hi' : (1 : O b) = (w : O b)^2*E - 2*((2 : O b)*k) := by
    exact_mod_cast hi
  refine ⟨(E : O b)*v - (2*(k : O b))*f,
    I.sub_mem (I.mul_mem_left _ hv) (I.mul_mem_left _ hf),?_⟩
  linear_combination -v * hi' + (2*(k : O b))*he

lemma sq_mem {v : O b} {I : Ideal (O b)} (h : v ∈ I) : v^2 ∈ I^2 := by
  rw [sq,sq]
  exact Ideal.mul_mem_mul h h

lemma cube_mem {v : O b} {I : Ideal (O b)} (h : v ∈ I) : v^3 ∈ I^3 := by
  rw [pow_succ,pow_succ]
  exact Ideal.mul_mem_mul (sq_mem h) h

lemma square_factor (r : Basis w h a x c z u) (hw : 0 < w)
    (hwE : 1+b*h^2 = w^2*E) (h4 : 4 ∣ b*h^2)
    {G : O b} (hG : G ∈ J b a x) (eG : z * star (alpha b h) = (w : O b) * G) :
    ∃ v ∈ J b a x ^ 2, (w : O b)^2*v = z^2*star (alpha b h) := by
  have hz := r.left_mem hw
  have hnorm : alpha b h * star (alpha b h) = (w : O b)^2 * E := by
    rw [alpha_product,hwE,Int.cast_mul,Int.cast_pow]
  have hv := sq_mem hz
  have hf := sq_mem hG
  refine lift_two _ hwE h4 ?_ (Ideal.add_mem _ hf (Ideal.mul_mem_left _ (E : O b) hv)) ?_
  · rw [mul_comm]
    exact Ideal.mul_mem_left _ _ hv
  calc
    _ = (alpha b h + star (alpha b h)) * (z^2 * star (alpha b h)) := by rw [alpha_trace]
    _ = (z * star (alpha b h))^2 + alpha b h * star (alpha b h) * z^2 := by ring
    _ = _ := by rw [eG,hnorm]; ring

lemma cubic_factor (r : Basis w h a x c z u) (hw : 0 < w)
    (hwE : 1+b*h^2 = w^2*E) (h4 : 4 ∣ b*h^2) (hDE : D*E = w)
    {G : O b} (hG : G ∈ J b a x) (eG : z * star (alpha b h) = (w : O b) * G)
    {v : O b} (hv : v ∈ J b a x ^ 2) (ev : (w : O b)^2*v = z^2*star (alpha b h)) :
    ∃ t ∈ J b a x ^ 3, (w : O b)^3*t = D*z^3*star (alpha b h) := by
  have hz := r.left_mem hw
  have hnorm : alpha b h * star (alpha b h) = (w : O b)^2 * E := by
    rw [alpha_product,hwE,Int.cast_mul,Int.cast_pow]
  have e' : G * alpha b h = w*(E : O b)*z := by
    apply cancel_int hw.ne'
    calc
      _ = (z * star (alpha b h)) * alpha b h := by rw [eG]; ring
      _ = z * (alpha b h * star (alpha b h)) := by ring
      _ = _ := by rw [hnorm]; ring
  have em : (D : O b)*E = w := by exact_mod_cast hDE
  have e2 : (2 : O b)*(D*G*z^2) = (w : O b)^2*(D*G*v+z^3) := by
    calc
      _ = (alpha b h + star (alpha b h)) * (D*G*z^2) := by rw [alpha_trace]
      _ = (D : O b)*(G*alpha b h)*z^2 + D*G*(z^2*star (alpha b h)) := by ring
      _ = _ := by
        rw [e',← ev]
        linear_combination (w : O b)*z^3*em
  have hq {v' : O b} (hv' : v' ∈ J b a x ^ 2) :
      D*G*v' ∈ J b a x ^ 3 := by
    rw [pow_succ',mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hG hv')
  obtain ⟨t, ht, et⟩ := lift_two _ hwE h4 (hq (sq_mem hz))
    (Ideal.add_mem _ (hq hv) (cube_mem hz)) e2
  refine ⟨t,ht,?_⟩
  calc
    _ = (w : O b) * ((w : O b)^2*t) := by ring
    _ = (D : O b)*z^2*((w : O b)*G) := by rw [et]; ring
    _ = _ := by rw [← eG]; ring

lemma both_factors (r : Basis w h a x c z u) (hw : 0 < w)
    (hwE : 1+b*h^2 = w^2*E) (h4 : 4 ∣ b*h^2) (hDE : D*E = w) :
    ∃ t ∈ J b a x ^ 3, ∃ v ∈ J b a x ^ 2,
      (w : O b)^3*t = D*z^3*star (alpha b h) ∧
      (w : O b)^2*v = z^2*star (alpha b h) := by
  obtain ⟨G,hG,eG⟩ := r.generator hw (onLine_alpha b w h)
  obtain ⟨v,hv,ev⟩ := square_factor r hw hwE h4 hG eG
  obtain ⟨t,ht,et⟩ := cubic_factor r hw hwE h4 hDE hG eG hv ev
  exact ⟨t,ht,v,hv,et,ev⟩

end BealWork.Lattice
end

/- TwoLattices.lean -/
section
namespace BealWork.Lattice

variable {b w h a x c D E : ℤ} {z u t v : O b}

lemma norm_pow (z : O b) (i : ℕ) : (z^i).norm = z.norm^i :=
  map_pow Zsqrtd.normMonoidHom z i

lemma vector_norms (hw : 0 < w) (hwE : 1+b*h^2 = w^2*E) (hDE : D*E = w)
    (hnz : z.norm = w*a)
    (et : (w : O b)^3*t = D*z^3*star (alpha b h))
    (ev : (w : O b)^2*v = z^2*star (alpha b h)) :
    t.norm = a^3*D ∧ v.norm = a^2*E := by
  constructor
  · have ht := congrArg Zsqrtd.norm et
    simp only [Zsqrtd.norm_mul,norm_pow,Zsqrtd.norm_intCast,Zsqrtd.norm_conj,hnz,
      alpha_norm,hwE] at ht
    apply mul_left_cancel₀ (show (w*w)^3 ≠ 0 by positivity)
    rw [ht]
    linear_combination D*w^5*a^3*hDE
  · have hv := congrArg Zsqrtd.norm ev
    simp only [Zsqrtd.norm_mul,norm_pow,Zsqrtd.norm_intCast,Zsqrtd.norm_conj,hnz,
      alpha_norm,hwE] at hv
    apply mul_left_cancel₀ (show (w*w)^2 ≠ 0 by positivity)
    rw [hv]
    ring

set_option maxHeartbeats 1000000 in
theorem vector_product (hw : 0 < w) (hwE : 1+b*h^2 = w^2*E) (hDE : D*E = w)
    (hnz : z.norm = w*a)
    (et : (w : O b)^3*t = D*z^3*star (alpha b h))
    (ev : (w : O b)^2*v = z^2*star (alpha b h)) :
    t^2 * (star v)^3 = (a : O b)^6 * alpha b h := by
  have h1 : z*star z = (w : O b)*a := by
    rw [← Zsqrtd.norm_eq_mul_conj,hnz,Int.cast_mul]
  have h2 : alpha b h * star (alpha b h) = (w : O b)^2*E := by
    rw [alpha_product,hwE,Int.cast_mul,Int.cast_pow]
  have h3 : (D : O b)*E = w := by exact_mod_cast hDE
  apply pow_cancel (i := 12) hw
  calc
    _ = ((w : O b)^3*t)^2 * (star ((w : O b)^2*v))^3 := by
      rw [star_mul,star_pow,star_intCast]; ring
    _ = (D : O b)^2 * (z * star z)^6 * (alpha b h * star (alpha b h))^2 * alpha b h := by
      rw [et,ev,star_mul,star_star,star_pow]; ring
    _ = ((D : O b)*E)^2 * w^10 * a^6 * alpha b h := by
      rw [h1,h2]; ring
    _ = _ := by rw [h3]; ring

 
structure Vectors (b h D E a x : ℤ) (t v : O b) : Prop where
  cube : t ∈ J b a x ^ 3
  square : v ∈ J b a x ^ 2
  nt : t.norm = a^3*D
  nv : v.norm = a^2*E
  value : t^2 * (star v)^3 = (a : O b)^6 * alpha b h

theorem two_lattices (hb : 0 < b) (hD : 0 < D) (hE : 0 < E)
    (h4 : 4 ∣ b*h^2) (he : 1 + b*h^2 = D^2*E^3) :
    ∃ y a x c : ℤ, (y=h ∨ y= -h) ∧ Shape b a x c ∧
      ∃ t v : O b, Vectors b y D E a x t v := by
  let w := D*E
  have hw : 0 < w := mul_pos hD hE
  have hm : 1+b*h^2 = w^2*E := by rw [he]; dsimp [w]; ring
  have hd : w ∣ 1+b*h^2 := ⟨w*E,by rw [hm]; ring⟩
  obtain ⟨y,hs,z,u,a,x,c,r⟩ := basis_exists hb hd
  have hy : y^2 = h^2 := by rcases hs with rfl|rfl <;> simp
  have hm' : 1+b*y^2 = w^2*E := by rwa [hy]
  have hd' : w ∣ 1+b*y^2 := by rwa [hy]
  have h4' : 4 ∣ b*y^2 := by rwa [hy]
  obtain ⟨t,ht,v,hv,et,ev⟩ := both_factors r hw hm' h4' (show D*E=w from rfl)
  obtain ⟨hnt,hnv⟩ := vector_norms hw hm' rfl r.nz et ev
  exact ⟨y,a,x,c,hs,r.shape hb hw hd' h4',t,v,ht,hv,hnt,hnv,vector_product hw hm' rfl r.nz et ev⟩

theorem Vectors.real_part (f : Vectors b h D E a x t v) :
    (t^2 * (star v)^3).re = a^6 := by
  rw [f.value,← Int.cast_pow,Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast]
  simp [alpha]

theorem Vectors.imaginary_part (f : Vectors b h D E a x t v) :
    (t^2 * (star v)^3).im = a^6 * h := by
  rw [f.value,← Int.cast_pow,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast]
  simp [alpha]

end BealWork.Lattice
end

/- Integral.lean -/
section
namespace BealWork.Lattice

variable {b h D E a x c : ℤ} {t v : O b}

def conjJ (b a x : ℤ) := (J b a x).map (starRingEnd (O b))

lemma conjJ_eq (b a x : ℤ) :
    conjJ b a x = Ideal.span {(a : O b), star (edge b x)} := by
  unfold conjJ J
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  simp only [starRingEnd_apply,star_intCast]

lemma edge_prod (s : Shape b a x c) :
    edge b x * star (edge b x) = (a : O b) * c := by
  have hn : (edge b x).norm = a*c := by
    simp [edge,Zsqrtd.norm_def]
    linear_combination -s.discr
  rw [← Zsqrtd.norm_eq_mul_conj,hn,Int.cast_mul]

lemma edge_trace (b x : ℤ) :
    edge b x + star (edge b x) = ((2*x : ℤ) : O b) := by
  rw [Zsqrtd.intCast_val]
  apply Zsqrtd.ext <;> simp [edge]
  ring

theorem Shape.ideal_le (s : Shape b a x c) :
    J b a x * conjJ b a x ≤ Ideal.span {(a : O b)} := by
  rw [conjJ_eq,J,Ideal.span_pair_mul_span_pair,Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  apply Ideal.mem_span_singleton.mpr
  rcases hp with rfl|rfl|rfl|rfl
  · exact dvd_mul_right _ _
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _
  · rw [edge_prod s]; exact dvd_mul_right _ _

lemma in_prod_gcd (I : Ideal (O b)) (a i j : ℤ)
    (hi : (a : O b)*i ∈ I) (hj : (a : O b)*j ∈ I) :
    (a : O b) * ((i.gcd j : ℤ) : O b) ∈ I := by
  rw [Int.gcd_eq_gcd_ab,Int.cast_add,Int.cast_mul,Int.cast_mul,mul_add,← mul_assoc,
      ← mul_assoc]
  exact I.add_mem (I.mul_mem_right _ hi) (I.mul_mem_right _ hj)

 
theorem Shape.ideal_eq (s : Shape b a x c) :
    J b a x * conjJ b a x = Ideal.span {(a : O b)} := by
  refine le_antisymm s.ideal_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  let I := J b a x * conjJ b a x
  have h1 : (a : O b) ∈ J b a x := Ideal.subset_span (by simp)
  have h2 : edge b x ∈ J b a x := Ideal.subset_span (by simp)
  have h3 : (a : O b) ∈ conjJ b a x := by
    rw [conjJ_eq]; exact Ideal.subset_span (by simp)
  have h4 : star (edge b x) ∈ conjJ b a x := by
    rw [conjJ_eq]; exact Ideal.subset_span (by simp)
  have ha : (a : O b) * a ∈ I := Ideal.mul_mem_mul h1 h3
  have hc : (a : O b) * c ∈ I := edge_prod s ▸ Ideal.mul_mem_mul h2 h4
  have hx : (a : O b) * ((2*x : ℤ) : O b) ∈ I := by
    rw [← edge_trace,mul_add,mul_comm (a : O b) (edge b x)]
    exact I.add_mem (Ideal.mul_mem_mul h2 h3) (Ideal.mul_mem_mul h1 h4)
  let g : ℤ := Int.gcd a (2*x)
  let f : ℤ := Int.gcd g c
  have hg : f ∣ g := Int.gcd_dvd_left g c
  have hf := s.prim f (hg.trans (Int.gcd_dvd_left _ _))
    (hg.trans (Int.gcd_dvd_right _ _)) (Int.gcd_dvd_right g c)
  have hi : (a : O b)*f ∈ I := in_prod_gcd I a g c (in_prod_gcd I a a (2*x) ha hx) hc
  obtain ⟨u,hu⟩ := hf
  have heu : (1 : O b) = f * (u : O b) := by exact_mod_cast hu
  have hm := I.mul_mem_right (u : O b) hi
  rwa [mul_assoc,← heu,mul_one] at hm

 
theorem pairing (s : Shape b a x c) {k : ℕ} {p q : O b}
    (hp : p ∈ J b a x ^ k) (hq : q ∈ J b a x ^ k) :
    (a : O b)^k ∣ p * star q := by
  have hq' : star q ∈ conjJ b a x ^ k := by
    unfold conjJ
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem (starRingEnd (O b)) hq
  have h := Ideal.mul_mem_mul hp hq'
  rw [← mul_pow,s.ideal_eq,Ideal.span_singleton_pow] at h
  exact Ideal.mem_span_singleton.mp h

theorem six_integral (s : Shape b a x c) {t₁ t₂ v₁ v₂ v₃ : O b}
    (h₁ : t₁ ∈ J b a x ^ 3) (h₂ : t₂ ∈ J b a x ^ 3)
    (e₁ : v₁ ∈ J b a x ^ 2) (e₂ : v₂ ∈ J b a x ^ 2) (e₃ : v₃ ∈ J b a x ^ 2) :
    (a : O b)^6 ∣ (t₁*t₂) * star (v₁*v₂*v₃) := by
  apply pairing s
  · rw [show 6 = 3+3 from rfl, pow_add]
    exact Ideal.mul_mem_mul h₁ h₂
  · rw [show 6 = 2+2+2 from rfl,pow_add,pow_add]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul e₁ e₂) e₃

def Primitive (I : Ideal (O b)) (p : O b) : Prop :=
  ∀ (m : ℤ) (q : O b), q ∈ I → p = m*q → m ∣ 1

lemma primitive_aux (ha : 1 ≤ a) {m : ℤ} {p : O b}
    (hd : (a : O b)^6 ∣ p)
    (he : (m : O b)*p = (a : O b)^6*alpha b h) : m ∣ 1 := by
  obtain ⟨z,rfl⟩ := hd
  have h0 : 0 < a := by omega
  rw [mul_left_comm] at he
  have hh := pow_cancel h0 he
  have hm := congrArg Zsqrtd.re hh
  rw [Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast] at hm
  refine ⟨z.re,?_⟩
  simpa [alpha] using hm.symm

theorem vectors_primitive (s : Shape b a x c) (f : Vectors b h D E a x t v) :
    Primitive (J b a x ^ 3) t ∧ Primitive (J b a x ^ 2) v := by
  constructor
  · intro m p hp he
    refine primitive_aux (h := h) s.pos (six_integral s hp f.cube f.square f.square f.square) ?_
    rw [← f.value,he,star_mul,star_mul]
    ring
  · intro m p hp he
    refine primitive_aux (h := h) s.pos (six_integral s f.cube f.cube hp f.square f.square) ?_
    rw [← f.value,he]
    simp only [star_mul,star_intCast]
    ring

end BealWork.Lattice
end
