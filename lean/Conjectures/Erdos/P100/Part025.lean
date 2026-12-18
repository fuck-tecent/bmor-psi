import Conjectures.Erdos.P100.Part024

namespace Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def conicChart (U V W : Polynomial ℝ) (t : ℝ) : ℂ :=
  ⟨U.eval t/W.eval t,V.eval t/W.eval t⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_conic_chart (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (S : Finset ℂ) (hS : S.Nonempty)
    (hzero : ∀ p ∈ S, eval (complexRealCoordinates p) P = 0) :
    ∃ (U V W : Polynomial ℝ) (X : Finset ℝ), U.natDegree ≤ 2 ∧
      V.natDegree ≤ 2 ∧ W.natDegree ≤ 2 ∧ S.card ≤ X.card+2 ∧
      Set.InjOn (conicChart U V W) (X : Set ℝ) ∧
      ∀ t ∈ X, W.eval t ≠ 0 ∧ conicChart U V W t ∈ S := by
  classical
  obtain ⟨o,ho⟩ := hS
  obtain ⟨a,b,c,d,e,f,hshape⟩ := exists_planarQuadraticPolynomial P hP₂.le
  have he (p : ℂ) : eval (complexRealCoordinates p) P =
      planeQuadraticValue a b c d e f (p.re,p.im) := by
    rw [hshape,eval_planarQuadraticPolynomial]
    simp [planeQuadraticValue]
  have hline (t : ℝ) : ∃ s : ℝ,
      planeQuadraticValue a b c d e f (o.re+s,o.im+s*t) ≠ 0 := by
    let v : Fin 2 → ℝ := fun i => if i = 0 then 1 else t
    have hv : v ≠ 0 := by
      intro h
      have hz := congrFun h (0:Fin 2)
      norm_num [v] at hz
    obtain ⟨s,hs⟩ := prime_conic_no_line P hP hP₂ (complexRealCoordinates o) v hv
    refine ⟨s,?_⟩
    have harg : (fun i => complexRealCoordinates o i+s*v i) =
        complexRealCoordinates ⟨o.re+s,o.im+s*t⟩ := by
      funext i
      by_cases hi : i = 0 <;> simp [complexRealCoordinates,v,hi]
    rw [harg,he] at hs
    exact hs
  obtain ⟨U,V,W,hU,hV,hW,hchart⟩ := rational_conic_chart_from_base_point a b c d e f
    (o.re,o.im) ((he o).symm.trans (hzero o ho)) hline
  let S₀ := S.filter fun p => p.re = o.re
  let S₁ := S.filter fun p => p.re ≠ o.re
  let slope (p : ℂ) := (p.im-o.im)/(p.re-o.re)
  let X := S₁.image slope
  have hleft (p : ℂ) (hp : p ∈ S₁) :
      W.eval (slope p) ≠ 0 ∧ conicChart U V W (slope p) = p := by
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hw,hp⟩ := hchart (p.re,p.im) ((he p).symm.trans (hzero p hs)) hn
    refine ⟨hw,Complex.ext ?_ ?_⟩
    · exact (congrArg Prod.fst hp).symm
    · exact (congrArg Prod.snd hp).symm
  have hm₀ : S₀.card ≤ 2 := by
    let v : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    have hv : v ≠ 0 := by
      intro h
      have hz := congrFun h (1:Fin 2)
      norm_num [v] at hz
    have him : Set.InjOn Complex.im (S₀ : Set ℂ) := by
      intro p hp q hq h
      exact Complex.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
    have hcap := prime_conic_line_intersections_le_two P hP hP₂ (complexRealCoordinates ⟨o.re,0⟩)
      v hv (S₀.image Complex.im) (by
        intro t ht
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hpS,hp₀⟩ := Finset.mem_filter.mp hp
        have harg : (fun i => complexRealCoordinates ⟨o.re,0⟩ i+p.im*v i) =
            complexRealCoordinates p := by
          funext i
          by_cases hi : i = 0 <;> simp [complexRealCoordinates,v,hi,hp₀]
        exact harg ▸ hzero p hpS)
    rwa [Finset.card_image_of_injOn him] at hcap
  have hm₁ : X.card = S₁.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq h
    exact (hleft p hp).2.symm.trans ((congrArg (conicChart U V W) h).trans (hleft q hq).2)
  have hm : S.card ≤ X.card+2 := by
    have hsplit : S₀.card+S₁.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun p : ℂ => p.re = o.re)
    omega
  refine ⟨U,V,W,X,hU,hV,hW,hm,?_,?_⟩
  · intro t ht u hu h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    rw [(hleft p hp).2,(hleft q hq).2] at h
    exact congrArg slope h
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(hleft p hp).1,(hleft p hp).2.symm ▸ (Finset.mem_filter.mp hp).1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conicChart_sq_norm (U V W : Polynomial ℝ) (p : ℂ) (t : ℝ) (ht : W.eval t ≠ 0) :
    ‖conicChart U V W t-p‖^2 =
      ((U-Polynomial.C p.re*W)^2+(V-Polynomial.C p.im*W)^2).eval t/(W^2).eval t := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  dsimp only [conicChart]
  rw [← pow_two,← pow_two]
  exact conic_chart_squared_distance U V W (p.re,p.im) t ht
end Diameter100.AlgebraicGeometry
namespace Diameter100.Iteration
open Diameter100.AlgebraicGeometry MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem noncircular_conic_squared_distance_fiber_le_four (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (p : ℂ) (k : ℝ) (S : Finset ℂ)
    (hS : ∀ x ∈ S, eval (complexRealCoordinates x) P = 0 ∧ ‖x-p‖^2 = k) :
    S.card ≤ 4 := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨o,ho⟩ := h
    apply noncircular_conic_circle_fiber_le_four P hP hP₂ hnc p ‖o-p‖ S
    intro z hz
    refine ⟨(hS z hz).1,?_⟩
    have hsq := (hS z hz).2.trans (hS o ho).2.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · linarith only [h,norm_nonneg (z-p),norm_nonneg (o-p)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_chart_distance_monotone_cover (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (U V W : Polynomial ℝ) (hU : U.natDegree ≤ 2) (hV : V.natDegree ≤ 2) (hW : W.natDegree ≤ 2)
    (X : Finset ℝ) (hX : 5 ≤ X.card) (hI : Set.InjOn (conicChart U V W) (X : Set ℝ))
    (hzero : ∀ t ∈ X, W.eval t ≠ 0 ∧ eval (complexRealCoordinates (conicChart U V W t)) P = 0)
    (p : ℂ) :
    ∃ R : Finset ℝ, R.card ≤ 11 ∧ ∃ Z : Fin (R.card+1) ⊕ R → Set X,
      (∀ t, ∃ i, t ∈ Z i) ∧ ∀ i,
      StrictMonoOn (fun t : X => ‖conicChart U V W t.val-p‖^2) (Z i) ∨
      StrictAntiOn (fun t : X => ‖conicChart U V W t.val-p‖^2) (Z i) := by
  classical
  let N := (U-Polynomial.C p.re*W)^2+(V-Polynomial.C p.im*W)^2
  let Q := W^2
  let H := N.derivative*Q-N*Q.derivative
  have hd (t : ℝ) (ht : t ∈ X) : ‖conicChart U V W t-p‖^2 = N.eval t/Q.eval t :=
    conicChart_sq_norm U V W p t (hzero t ht).1
  have hQ : Q ≠ 0 := by
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    intro he
    have heval : Q.eval t ≠ 0 := by simpa only [Q,Polynomial.eval_pow] using pow_ne_zero 2 (hzero t ht).1
    exact heval (by simp [he])
  have hH : H ≠ 0 := by
    intro ht
    obtain ⟨k,hk⟩ := rational_polynomials_proportional_of_derivative_zero N Q hQ ht
    have hk' (t : ℝ) (ht : t ∈ X) : ‖conicChart U V W t-p‖^2 = k := by
      rw [hd t ht,hk,Polynomial.eval_mul,Polynomial.eval_C]
      change k*(W^2).eval t/(W^2).eval t = k
      rw [Polynomial.eval_pow]
      exact mul_div_cancel_right₀ k (pow_ne_zero 2 (hzero t ht).1)
    let S := X.image (conicChart U V W)
    have hS : S.card = X.card := Finset.card_image_of_injOn hI
    have hcap := noncircular_conic_squared_distance_fiber_le_four P hP hP₂ hnc p k S (by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(hzero t ht).2,hk' t ht⟩)
    omega
  have hQd : Q.natDegree ≤ 4 := by
    change (W^2).natDegree ≤ 4
    rw [Polynomial.natDegree_pow]
    omega
  have hNd : N.natDegree ≤ 4 := by
    have ht (F : Polynomial ℝ) (hF : F.natDegree ≤ 2) (r : ℝ) :
        ((F-Polynomial.C r*W)^2).natDegree ≤ 4 := by
      have h₁ : (Polynomial.C r*W).natDegree ≤ 2 :=
        Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,zero_add] using hW)
      have h₂ := (Polynomial.natDegree_sub_le F (Polynomial.C r*W)).trans (max_le hF h₁)
      rw [Polynomial.natDegree_pow]
      omega
    exact (Polynomial.natDegree_add_le ..).trans (max_le (ht U hU _) (ht V hV _))
  have hHd : H.natDegree ≤ 7 := by
    have h₁ : (N.derivative*Q).natDegree ≤ N.natDegree-1+Q.natDegree :=
      Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add_right (Polynomial.natDegree_derivative_le N) Q.natDegree)
    have h₂ : (N*Q.derivative).natDegree ≤ N.natDegree+(Q.natDegree-1) :=
      Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add_left (Polynomial.natDegree_derivative_le Q) N.natDegree)
    exact (Polynomial.natDegree_sub_le ..).trans (max_le (h₁.trans (by omega)) (h₂.trans (by omega)))
  obtain ⟨R,hR,Z,hZ,hm⟩ := rational_distance_monotone_cover N Q hQ hH
  change R.card ≤ Q.natDegree+H.natDegree at hR
  refine ⟨R,by omega,fun i => Subtype.val ⁻¹' Z i,fun t => hZ t.val,?_⟩
  intro i
  rcases hm i with h | h
  · exact Or.inl (fun t ht u hu htu => by
      change ‖conicChart U V W t.val-p‖^2 < ‖conicChart U V W u.val-p‖^2
      rw [hd t.val t.property,hd u.val u.property]
      exact h ht hu htu)
  · exact Or.inr (fun t ht u hu htu => by
      change ‖conicChart U V W u.val-p‖^2 < ‖conicChart U V W t.val-p‖^2
      rw [hd t.val t.property,hd u.val u.property]
      exact h ht hu htu)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_chart_distance_grid_visits (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (U V W : Polynomial ℝ) (hU : U.natDegree ≤ 2) (hV : V.natDegree ≤ 2) (hW : W.natDegree ≤ 2)
    (X : Finset ℝ) (hX : 5 ≤ X.card) (hI : Set.InjOn (conicChart U V W) (X : Set ℝ))
    (hzero : ∀ t ∈ X, W.eval t ≠ 0 ∧ eval (complexRealCoordinates (conicChart U V W t)) P = 0)
    (p q : ℂ) {i j : ℕ} (a : X → Fin i) (b : X → Fin j) (ha : Monotone a) (hb : Monotone b) :
    (((Finset.univ : Finset (X × X)).filter fun z =>
      ‖conicChart U V W z.1.val-p‖^2 = ‖conicChart U V W z.2.val-q‖^2).image
        fun z => (a z.1,b z.2)).card ≤ 529*(i+j) := by
  classical
  obtain ⟨R,hR,Z,hZ,hm⟩ := conic_chart_distance_monotone_cover P hP hP₂ hnc U V W
    hU hV hW X hX hI hzero p
  obtain ⟨S,hS,T,hT,hn⟩ := conic_chart_distance_monotone_cover P hP hP₂ hnc U V W
    hU hV hW X hX hI hzero q
  let f (t : X) := ‖conicChart U V W t.val-p‖^2
  let g (t : X) := ‖conicChart U V W t.val-q‖^2
  let B := (Finset.univ : Finset (X × X)).filter fun z => f z.1 = g z.2
  have h₁ : Fintype.card (Fin (R.card+1) ⊕ R) ≤ 23 := by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    omega
  have h₂ : Fintype.card (Fin (S.card+1) ⊕ S) ≤ 23 := by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    omega
  have h := equal_value_grid_card_of_monotone_covers B Z T f g a b ha hb
    (fun z hz => (Finset.mem_filter.mp hz).2) (fun z _ => hZ z.1) (fun z _ => hT z.2) hm hn
  exact h.trans (Nat.mul_le_mul_right (i+j) (Nat.mul_le_mul h₁ h₂))
end Diameter100.Iteration
namespace Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_conic_projection_fiber_le_two (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (a b k : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (S : Finset ℂ) (hS : ∀ z ∈ S, eval (complexRealCoordinates z) P = 0 ∧
      a*z.re+b*z.im = k) :
    S.card ≤ 2 := by
  classical
  let R := a^2+b^2
  have hR : R ≠ 0 := by
    intro h
    have ha : a = 0 := by nlinarith only [h,sq_nonneg a,sq_nonneg b]
    have hb : b = 0 := by nlinarith only [h,sq_nonneg a,sq_nonneg b]
    exact hab.elim (fun hn => hn ha) (fun hn => hn hb)
  let o : ℂ := ⟨a*k/R,b*k/R⟩
  let d : ℂ := ⟨-b,a⟩
  let t (z : ℂ) := (-b*z.re+a*z.im)/R
  have hd : complexRealCoordinates d ≠ 0 := by
    intro h
    have h₀ := congrFun h (0:Fin 2)
    have h₁ := congrFun h (1:Fin 2)
    simp [complexRealCoordinates,d] at h₀ h₁
    exact hab.elim (fun hn => hn h₁) (fun hn => hn h₀)
  have hre (z : ℂ) (hz : z ∈ S) : o.re+t z*d.re = z.re := by
    have h := (hS z hz).2
    dsimp only [o,d,t]
    field_simp [hR]
    dsimp only [R]
    linear_combination -a*h
  have him (z : ℂ) (hz : z ∈ S) : o.im+t z*d.im = z.im := by
    have h := (hS z hz).2
    dsimp only [o,d,t]
    field_simp [hR]
    dsimp only [R]
    linear_combination -b*h
  have hinj : Set.InjOn t (S : Set ℂ) := by
    intro z hz w hw h
    exact Complex.ext ((hre z hz).symm.trans (h ▸ hre w hw))
      ((him z hz).symm.trans (h ▸ him w hw))
  have hc := prime_conic_line_intersections_le_two P hP hP₂ (complexRealCoordinates o)
    (complexRealCoordinates d) hd (S.image t) (by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
      have he : (fun i => complexRealCoordinates o i+t z*complexRealCoordinates d i) =
          complexRealCoordinates z := by
        funext i
        by_cases hi : i = 0
        · simpa [complexRealCoordinates,hi] using hre z hz
        · simpa [complexRealCoordinates,hi] using him z hz
      rw [he]
      exact (hS z hz).1)
  rwa [Finset.card_image_of_injOn hinj] at hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_conic_pin_det_ne_zero (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (p q r : ℂ)
    (hp : eval (complexRealCoordinates p) P = 0) (hq : eval (complexRealCoordinates q) P = 0)
    (hr : eval (complexRealCoordinates r) P = 0) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (q.re-p.re)*(r.im-p.im)-(r.re-p.re)*(q.im-p.im) ≠ 0 := by
  classical
  intro h
  let a := p.im-q.im
  let b := q.re-p.re
  let k := a*p.re+b*p.im
  have hd : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hpq (Complex.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))
  have hqk : a*q.re+b*q.im = k := by dsimp [a,b,k]; ring
  have hrk : a*r.re+b*r.im = k := by dsimp [a,b,k]; linear_combination h
  have hc := prime_conic_projection_fiber_le_two P hP hP₂ a b k hd ({p,q,r} : Finset ℂ) (by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨hp,rfl⟩
    · exact ⟨hq,hqk⟩
    · exact ⟨hr,hrk⟩)
  have hcard : ({p,q,r} : Finset ℂ).card = 3 := by simp [hpq,hpr,hqr]
  omega
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parabolic_equation_affine_norm_rigidity
    {p e f g a b c d u v μ t : ℝ} (hp : p ≠ 0) (hf : f ≠ 0)
    (hlevel : ∀ x y : ℝ,
      p*(a*x+b*y+u)^2+e*(a*x+b*y+u)+f*(c*x+d*y+v)+g =
        μ*(p*x^2+e*x+f*y+g))
    (hnorm : ∀ x y : ℝ,
      (a*x+b*y)^2+(c*x+d*y)^2-(x^2+y^2) = t*p*x^2) :
    t = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ v = 0 := by
  obtain ⟨ha,_,hb,hx,hy,hconst⟩ := planar_quadratic_coefficients_eq
    (a := p*a^2) (b := 2*p*a*b) (c := p*b^2)
    (d := 2*p*a*u+e*a+f*c) (e := 2*p*b*u+e*b+f*d) (f := p*u^2+e*u+f*v+g)
    (A := μ*p) (B := 0) (C := 0) (D := μ*e) (E := μ*f) (F := μ*g)
    (fun x y => by linear_combination hlevel x y)
  have hbSq : b^2 = 0 := (mul_eq_zero.mp hb).resolve_left hp
  have hb₀ : b = 0 := by simpa only [pow_two,mul_eq_zero,or_self] using hbSq
  have hμ : μ = a^2 := by
    have h : p*(μ-a^2) = 0 := by linear_combination -ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp)
  have hd : d = a^2 := by
    rw [hb₀,hμ] at hy
    have h : f*(d-a^2) = 0 := by linear_combination hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hf)
  obtain ⟨hn₁,hn₁₂,hn₂,_,_,_⟩ := planar_quadratic_coefficients_eq
    (a := a^2+c^2-1) (b := 2*(a*b+c*d)) (c := b^2+d^2-1) (d := 0) (e := 0) (f := 0)
    (A := t*p) (B := 0) (C := 0) (D := 0) (E := 0) (F := 0)
    (fun x y => by linear_combination hnorm x y)
  have ht := parabola_affine_norm_rigidity hp hb₀ hd hn₁ hn₂ (by linarith only [hn₁₂])
  have hdSq : d^2 = 1 := by simpa [hb₀] using sub_eq_zero.mp hn₂
  have hd₁ : d = 1 := by
    have h : (d-1)*(d+1) = 0 := by linear_combination hdSq
    have hpos : 0 < d+1 := by rw [hd]; positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hpos.ne')
  have hc : c = 0 := by simpa [hb₀,hd₁] using hn₁₂
  have hμ₁ := hμ.trans (hd.symm.trans hd₁)
  have hu : p*u^2+e*u = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show a^2 = (1:ℝ)^2 by simpa using hd.symm.trans hd₁) with h | h
    · rw [h,hc,hμ₁] at hx
      have hu : p*u = 0 := by linear_combination hx/2
      simp [(mul_eq_zero.mp hu).resolve_left hp]
    · rw [h,hc,hμ₁] at hx
      linear_combination (-u/2)*hx
  rw [hμ₁] at hconst
  have hv : f*v = 0 := by linear_combination hconst-hu
  exact ⟨ht,hb₀,hc,hd₁,(mul_eq_zero.mp hv).resolve_left hf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_one_conic_affine_norm_rigidity
    {p q r e f g a b c d u v μ t : ℝ} (hp : p ≠ 0) (hdet : p*r = q^2)
    (hf : f-(q/p)*e ≠ 0)
    (hlevel : ∀ x y : ℝ,
      planarSymmetricForm p q r (a*x+b*y+u) (c*x+d*y+v)+e*(a*x+b*y+u)+f*(c*x+d*y+v)+g =
        μ*(planarSymmetricForm p q r x y+e*x+f*y+g))
    (hnorm : ∀ x y : ℝ,
      (a*x+b*y)^2+(c*x+d*y)^2-(x^2+y^2) = t*planarSymmetricForm p q r x y) :
    t = 0 ∧ ∀ x y : ℝ,
      (c*x+d*y+v)-(q/p)*(a*x+b*y+u) = y-(q/p)*x := by
  let w := q/p
  let s := 1+w^2
  have hs : 0 < s := by dsimp only [s]; positivity
  have hw : p*w = q := by dsimp [w]; field_simp
  have hr : p*w^2 = r := by
    dsimp only [w]
    field_simp
    linear_combination -hdet
  have hform (x y : ℝ) : planarSymmetricForm p q r (x-w*y) (w*x+y) = p*s^2*x^2 := by
    unfold planarSymmetricForm
    rw [← hw,← hr]
    dsimp only [s]
    ring
  have hm (x y : ℝ) : (x-w*y)^2+(w*x+y)^2 = s*(x^2+y^2) := by
    dsimp only [s]
    ring
  let A := ((a+b*w)+w*(c+d*w))/s
  let B := ((b-a*w)+w*(d-c*w))/s
  let C := ((c+d*w)-w*(a+b*w))/s
  let D := ((d-c*w)-w*(b-a*w))/s
  let U := (u+w*v)/s
  let V := (v-w*u)/s
  have h₁ (x y : ℝ) : a*(x-w*y)+b*(w*x+y) = (A*x+B*y)-w*(C*x+D*y) := by
    dsimp only [A,B,C,D]
    field_simp [hs.ne']
    dsimp only [s]
    ring
  have h₂ (x y : ℝ) : c*(x-w*y)+d*(w*x+y) = w*(A*x+B*y)+(C*x+D*y) := by
    dsimp only [A,B,C,D]
    field_simp [hs.ne']
    dsimp only [s]
    ring
  have hU : u = U-w*V := by
    dsimp only [U,V]
    field_simp [hs.ne']
    dsimp only [s]
    ring
  have hV : v = w*U+V := by
    dsimp only [U,V]
    field_simp [hs.ne']
    dsimp only [s]
    ring
  have hlevel' (x y : ℝ) :
      (p*s^2)*(A*x+B*y+U)^2+(e+w*f)*(A*x+B*y+U)+(f-w*e)*(C*x+D*y+V)+g =
        μ*((p*s^2)*x^2+(e+w*f)*x+(f-w*e)*y+g) := by
    have h := hlevel (x-w*y) (w*x+y)
    rw [h₁,h₂,hU,hV] at h
    have h₃ : A*x+B*y-w*(C*x+D*y)+(U-w*V) = (A*x+B*y+U)-w*(C*x+D*y+V) := by ring
    have h₄ : w*(A*x+B*y)+(C*x+D*y)+(w*U+V) = w*(A*x+B*y+U)+(C*x+D*y+V) := by ring
    rw [h₃,h₄,hform,hform] at h
    linear_combination h
  have hnorm' (x y : ℝ) :
      (A*x+B*y)^2+(C*x+D*y)^2-(x^2+y^2) = (t/s)*(p*s^2)*x^2 := by
    have h := hnorm (x-w*y) (w*x+y)
    rw [h₁,h₂,hm,hm,hform] at h
    have hR : s*((t/s)*(p*s^2)*x^2) = t*(p*s^2*x^2) := by
      calc
        _ = (t/s*s)*(p*s^2*x^2) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hs.ne']
    apply (mul_left_cancel₀ hs.ne')
    rw [hR,mul_sub]
    exact h
  obtain ⟨ht,hb,hc,hd,hv⟩ := parabolic_equation_affine_norm_rigidity
    (mul_ne_zero hp (pow_ne_zero 2 hs.ne'))
    (show f-w*e ≠ 0 from hf) hlevel' hnorm'
  refine ⟨(div_eq_zero_iff.mp ht).resolve_right hs.ne',?_⟩
  intro x y
  change (c*x+d*y+v)-w*(a*x+b*y+u) = y-w*x
  let X := (x+w*y)/s
  let Y := (y-w*x)/s
  have hx : x = X-w*Y := by
    dsimp only [X,Y]
    field_simp [hs.ne']
    dsimp only [s]
    ring
  have hy : y = w*X+Y := by
    dsimp only [X,Y]
    field_simp [hs.ne']
    dsimp only [s]
    ring
  conv_lhs =>
    rw [hx,hy,h₁,h₂,hU,hV,hb,hc,hd,hv]
  conv_rhs =>
    rw [hy,hx]
  ring
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def planarAffinePoint (a b c d u v : ℝ) (z : ℂ) : ℂ :=
  ⟨a*z.re+b*z.im+u,c*z.re+d*z.im+v⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_quadratic_substitution_degree
    (A B : MvPolynomial (Fin 2) ℝ) (hA : A.totalDegree ≤ 1) (hB : B.totalDegree ≤ 1)
    (a b c d e f : ℝ) :
    (C a*A^2+C b*(A*B)+C c*B^2+C d*A+C e*B+C f).totalDegree ≤ 2 := by
  have hs (Q R : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2) :
      (Q+R).totalDegree ≤ 2 := (totalDegree_add ..).trans (max_le hQ hR)
  have hm (k : ℝ) (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ 2) :
      (C k*Q).totalDegree ≤ 2 := (totalDegree_mul ..).trans (by simpa using hQ)
  have hmul (Q R : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ 1) (hR : R.totalDegree ≤ 1) :
      (Q*R).totalDegree ≤ 2 := (totalDegree_mul ..).trans (by omega)
  rw [pow_two,pow_two]
  exact hs _ _ (hs _ _ (hs _ _ (hs _ _ (hs _ _
    (hm _ _ (hmul A A hA hA)) (hm _ _ (hmul A B hA hB))) (hm _ _ (hmul B B hB hB)))
      (hm _ _ (hA.trans (by decide)))) (hm _ _ (hB.trans (by decide)))) (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planarAffinePolynomial_degree (u v w : ℝ) :
    (C u*X 0+C v*X 1+C w : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  have h (k : ℝ) (i : Fin 2) : (C k*X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (totalDegree_mul ..).trans (by simp)
  exact (totalDegree_add ..).trans
    (max_le ((totalDegree_add ..).trans (max_le (h u 0) (h v 1))) (by simp))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_affine_proportionality_of_five_points
    (P : MvPolynomial (Fin 2) ℝ) (hP : Prime P) (hP₂ : P.totalDegree = 2)
    (a b c d u v : ℝ) (p q : ℂ) (S : Finset ℂ) (hS : 5 ≤ S.card)
    (h : ∀ z ∈ S, eval (complexRealCoordinates z) P = 0 ∧
      eval (complexRealCoordinates (planarAffinePoint a b c d u v z)) P = 0 ∧
      ‖planarAffinePoint a b c d u v z-q‖^2 = ‖z-p‖^2) :
    ∃ μ t : ℝ, ∀ z : ℂ,
      eval (complexRealCoordinates (planarAffinePoint a b c d u v z)) P =
        μ*eval (complexRealCoordinates z) P ∧
      ‖planarAffinePoint a b c d u v z-q‖^2-‖z-p‖^2 = t*eval (complexRealCoordinates z) P := by
  classical
  obtain ⟨p₂,r₂,q₂,p₁,q₁,k,hform⟩ := exists_planarQuadraticPolynomial P hP₂.le
  let A : MvPolynomial (Fin 2) ℝ := C a*X 0+C b*X 1+C u
  let B : MvPolynomial (Fin 2) ℝ := C c*X 0+C d*X 1+C v
  let Q := C p₂*A^2+C r₂*(A*B)+C q₂*B^2+C p₁*A+C q₁*B+C k
  have hA : A.totalDegree ≤ 1 := planarAffinePolynomial_degree ..
  have hB : B.totalDegree ≤ 1 := planarAffinePolynomial_degree ..
  have hQ : Q.totalDegree ≤ 2 := planar_quadratic_substitution_degree A B hA hB ..
  let R : MvPolynomial (Fin 2) ℝ :=
    (A-C q.re)^2+(B-C q.im)^2-((X 0-C p.re)^2+(X 1-C p.im)^2)
  have hR : R.totalDegree ≤ 2 := by
    have hdist (F G : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1)
        (x y : ℝ) : ((F-C x)^2+(G-C y)^2).totalDegree ≤ 2 := by
      have hl (T : MvPolynomial (Fin 2) ℝ) (ht : T.totalDegree ≤ 1) (r : ℝ) :
          (T-C r).totalDegree ≤ 1 := (totalDegree_sub ..).trans (max_le ht (by simp))
      have hs (T : MvPolynomial (Fin 2) ℝ) (ht : T.totalDegree ≤ 1) : (T^2).totalDegree ≤ 2 := by
        rw [pow_two]
        exact (totalDegree_mul ..).trans (by omega)
      exact (totalDegree_add ..).trans (max_le (hs _ (hl F hF x)) (hs _ (hl G hG y)))
    exact (totalDegree_sub ..).trans (max_le (hdist A B hA hB q.re q.im)
      (hdist (X 0) (X 1) (by simp) (by simp) p.re p.im))
  have hQeval (z : ℂ) : eval (complexRealCoordinates z) Q =
      eval (complexRealCoordinates (planarAffinePoint a b c d u v z)) P := by
    rw [hform,eval_planarQuadraticPolynomial]
    simp [Q,A,B,planarAffinePoint,complexRealCoordinates,mul_assoc]
  have hReval (z : ℂ) : eval (complexRealCoordinates z) R =
      ‖planarAffinePoint a b c d u v z-q‖^2-‖z-p‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp [R,A,B,planarAffinePoint,complexRealCoordinates,pow_two]
  let x (z : S) := complexRealCoordinates z.val
  have hx : Function.Injective x := by
    intro z w hzw
    apply Subtype.ext
    exact Complex.ext
      (by simpa [x,complexRealCoordinates] using congrFun hzw (0:Fin 2))
      (by simpa [x,complexRealCoordinates] using congrFun hzw (1:Fin 2))
  have hcard : 5 ≤ Fintype.card S := by simpa only [Fintype.card_coe] using hS
  obtain ⟨μ,hμ⟩ := conic_proportional_of_five_common_zeros x hx hcard P Q hP hP₂ hQ (fun z => by
    change eval (complexRealCoordinates z.val) P = 0 ∧ eval (complexRealCoordinates z.val) Q = 0
    exact ⟨(h z z.property).1,(hQeval z).trans (h z z.property).2.1⟩)
  obtain ⟨t,ht⟩ := conic_proportional_of_five_common_zeros x hx hcard P R hP hP₂ hR (fun z => by
    change eval (complexRealCoordinates z.val) P = 0 ∧ eval (complexRealCoordinates z.val) R = 0
    exact ⟨(h z z.property).1,(hReval z).trans (sub_eq_zero.mpr (h z z.property).2.2)⟩)
  refine ⟨μ,t,fun z => ⟨?_,?_⟩⟩
  · rw [← hQeval,hμ,map_mul,eval_C]
  · rw [← hReval,ht,map_mul,eval_C]
end Diameter100.AlgebraicGeometry
namespace Diameter100.Iteration
open Diameter100.AlgebraicGeometry MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure ConicAffineInvariant (P : MvPolynomial (Fin 2) ℝ) (J : ℂ → ℝ) : Prop where
  fiber (k : ℝ) (S : Finset ℂ) :
    (∀ z ∈ S, eval (complexRealCoordinates z) P = 0 ∧ J z = k) → S.card ≤ 4
  matched (a b c d u v : ℝ) (hdet : a*d-b*c ≠ 0) (p q : ℂ) (μ t : ℝ) :
    (∀ z : ℂ, eval (complexRealCoordinates (planarAffinePoint a b c d u v z)) P =
        μ*eval (complexRealCoordinates z) P) →
    (∀ z : ℂ, ‖planarAffinePoint a b c d u v z-q‖^2-‖z-p‖^2 =
        t*eval (complexRealCoordinates z) P) →
    J p = J q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_distance_norm_defect
    (a b c d u v p₀ p₁ q₀ q₁ t A B C D E F : ℝ)
    (h : ∀ x y : ℝ, (a*x+b*y+u-q₀)^2+(c*x+d*y+v-q₁)^2-
      ((x-p₀)^2+(y-p₁)^2) = t*(planarSymmetricForm A B C x y+D*x+E*y+F)) :
    ∀ x y : ℝ, (a*x+b*y)^2+(c*x+d*y)^2-(x^2+y^2) = t*planarSymmetricForm A B C x y := by
  obtain ⟨h₁,h₁₂,h₂,_,_,_⟩ := planar_quadratic_coefficients_eq
    (a := a^2+c^2-1) (b := 2*(a*b+c*d)) (c := b^2+d^2-1)
    (d := 2*(a*(u-q₀)+c*(v-q₁)+p₀)) (e := 2*(b*(u-q₀)+d*(v-q₁)+p₁))
    (f := (u-q₀)^2+(v-q₁)^2-p₀^2-p₁^2)
    (A := t*A) (B := 2*t*B) (C := t*C) (D := t*D) (E := t*E) (F := t*F)
    (fun x y => by
      have hh := h x y
      unfold planarSymmetricForm at hh
      linear_combination hh)
  intro x y
  unfold planarSymmetricForm
  linear_combination x^2*h₁+x*y*h₁₂+y^2*h₂
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_matches_pin_of_zero_defect (a b c d u v : ℝ) (p q : ℂ)
    (h : ∀ z : ℂ, ‖planarAffinePoint a b c d u v z-q‖^2-‖z-p‖^2 = 0) :
    planarAffinePoint a b c d u v p = q := by
  have he := h p
  rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,pow_two,mul_eq_zero,or_self,
    norm_eq_zero,sub_eq_zero] at he
  exact he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_rank_one_kernel_coefficient (A B C D E F x y : ℝ)
    (hA : A ≠ 0) (hdet : A*C = B^2)
    (hz : planarSymmetricForm A B C x y+D*x+E*y+F = 0)
    (hline : ∃ t : ℝ, planarSymmetricForm A B C (x+t*(-(B/A))) (y+t)+
        D*(x+t*(-(B/A)))+E*(y+t)+F ≠ 0) :
    E-(B/A)*D ≠ 0 := by
  intro hf
  obtain ⟨t,ht⟩ := hline
  let w := B/A
  have hw : A*w = B := by dsimp only [w]; field_simp
  have hc : A*w^2 = C := by
    dsimp only [w]
    field_simp
    linear_combination -hdet
  change E-w*D = 0 at hf
  apply ht
  change planarSymmetricForm A B C (x+t*(-w)) (y+t)+D*(x+t*(-w))+E*(y+t)+F = 0
  rw [← hw,← hc] at hz ⊢
  unfold planarSymmetricForm at hz ⊢
  linear_combination hz+t*hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem noncircular_conic_has_affine_invariant (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (z₀ z₁ : ℂ) (hz₀ : eval (complexRealCoordinates z₀) P = 0)
    (hz₁ : eval (complexRealCoordinates z₁) P = 0) (hz₀₁ : z₀ ≠ z₁) :
    ∃ J : ℂ → ℝ, ConicAffineInvariant P J := by
  classical
  obtain ⟨A,M,C,D,E,F,hPform⟩ := exists_planarQuadraticPolynomial P hP₂.le
  let B := M/2
  have hB : 2*B = M := by dsimp only [B]; ring
  let Φ (x y : ℝ) := planarSymmetricForm A B C x y+D*x+E*y+F
  have he (z : ℂ) : eval (complexRealCoordinates z) P = Φ z.re z.im := by
    rw [hPform,eval_planarQuadraticPolynomial]
    simp only [Φ,planarSymmetricForm,hB]
  have hline (x y dx dy : ℝ) (hdir : dx ≠ 0 ∨ dy ≠ 0) :
      ∃ t : ℝ, Φ (x+t*dx) (y+t*dy) ≠ 0 := by
    let v := complexRealCoordinates ⟨dx,dy⟩
    have hv : v ≠ 0 := by
      intro h
      have h₀ := congrFun h (0:Fin 2)
      have h₁ := congrFun h (1:Fin 2)
      simp [v,complexRealCoordinates] at h₀ h₁
      exact hdir.elim (fun h => h h₀) (fun h => h h₁)
    obtain ⟨t,ht⟩ := prime_conic_no_line P hP hP₂ (complexRealCoordinates ⟨x,y⟩) v hv
    have harg : (fun i => complexRealCoordinates ⟨x,y⟩ i+t*v i) =
        complexRealCoordinates ⟨x+t*dx,y+t*dy⟩ := by
      funext i
      by_cases hi : i = 0 <;> simp [complexRealCoordinates,v,hi]
    rw [harg,he] at ht
    exact ⟨t,ht⟩
  by_cases hcentral : A*C-B^2 ≠ 0
  · obtain ⟨U,V,L,hcenter⟩ := planar_quadratic_translate_to_center A B C D E F hcentral
    let o : ℂ := ⟨U,V⟩
    have hL : L ≠ 0 := by
      intro h
      have hz : ∃ z : ℂ, z ≠ o ∧ eval (complexRealCoordinates z) P = 0 := by
        by_cases h₀ : z₀ = o
        · exact ⟨z₁,fun h₁ => hz₀₁ (h₀.trans h₁.symm),hz₁⟩
        · exact ⟨z₀,h₀,hz₀⟩
      obtain ⟨z,hz,hz'⟩ := hz
      let dx := z.re-U
      let dy := z.im-V
      have hdir : dx ≠ 0 ∨ dy ≠ 0 := by
        by_contra! hdir
        exact hz (Complex.ext (sub_eq_zero.mp hdir.1) (sub_eq_zero.mp hdir.2))
      have heval := hcenter dx dy
      change Φ (dx+U) (dy+V) = _ at heval
      rw [show dx+U = z.re by dsimp only [dx]; ring,
        show dy+V = z.im by dsimp only [dy]; ring,← he,hz',h,sub_zero] at heval
      obtain ⟨k,hk⟩ := hline U V dx dy hdir
      refine hk ?_
      rw [add_comm U,add_comm V]
      change Φ (k*dx+U) (k*dy+V) = 0
      change ∀ x y, Φ (x+U) (y+V) = _ at hcenter
      rw [hcenter,h,sub_zero]
      unfold planarSymmetricForm at heval ⊢
      linear_combination -k^2*heval
    refine ⟨fun z => ‖z-o‖^2,⟨?_,?_⟩⟩
    · exact fun k S => noncircular_conic_squared_distance_fiber_le_four P hP hP₂ hnc o k S
    · intro a b c d u v hdet p q μ t hlevel hdist
      let u' := a*U+b*V+u-U
      let v' := c*U+d*V+v-V
      have h₁ (x y : ℝ) : a*(x+U)+b*(y+V)+u = (a*x+b*y+u')+U := by
        dsimp only [u']; ring
      have h₂ (x y : ℝ) : c*(x+U)+d*(y+V)+v = (c*x+d*y+v')+V := by
        dsimp only [v']; ring
      change ∀ x y, Φ (x+U) (y+V) = _ at hcenter
      have hl (x y : ℝ) : planarSymmetricForm A B C (a*x+b*y+u') (c*x+d*y+v')-L =
          μ*(planarSymmetricForm A B C x y-L) := by
        have h := hlevel ⟨x+U,y+V⟩
        simp only [he,planarAffinePoint] at h
        change Φ (a*(x+U)+b*(y+V)+u) (c*(x+U)+d*(y+V)+v) = μ*Φ (x+U) (y+V) at h
        rw [h₁,h₂,hcenter,hcenter] at h
        exact h
      have hd (x y : ℝ) :
          (a*x+b*y+u'-(q.re-U))^2+(c*x+d*y+v'-(q.im-V))^2-
            ((x-(p.re-U))^2+(y-(p.im-V))^2) = t*(planarSymmetricForm A B C x y-L) := by
        have h := hdist ⟨x+U,y+V⟩
        simp only [he,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,planarAffinePoint] at h
        change _ = t*Φ (x+U) (y+V) at h
        rw [hcenter] at h
        dsimp only [u',v']
        linear_combination h
      obtain ⟨hu,hv,_,ht⟩ := central_conic_affine_level_rigidity hcentral hL hdet hl hd
      have hFo : planarAffinePoint a b c d u v o = o := by
        apply Complex.ext
        · exact sub_eq_zero.mp hu
        · exact sub_eq_zero.mp hv
      have h := hdist o
      rw [hFo,ht,zero_mul] at h
      have hsq := sub_eq_zero.mp h
      rw [norm_sub_rev o p,norm_sub_rev o q] at hsq
      exact hsq.symm
  · have hdet : A*C = B^2 := sub_eq_zero.mp (not_ne_iff.mp hcentral)
    by_cases hA : A ≠ 0
    · have hf := conic_rank_one_kernel_coefficient A B C D E F z₀.re z₀.im hA hdet
        ((he z₀).symm.trans hz₀) (by
          obtain ⟨t,ht⟩ := hline z₀.re z₀.im (-(B/A)) 1 (Or.inr one_ne_zero)
          refine ⟨t,?_⟩
          simpa only [Φ,mul_one] using ht)
      refine ⟨fun z => z.im-(B/A)*z.re,⟨?_,?_⟩⟩
      · intro k S hS
        apply (prime_conic_projection_fiber_le_two P hP hP₂ (-(B/A)) 1 k
          (Or.inr one_ne_zero) S ?_).trans (by decide)
        intro z hz
        exact ⟨(hS z hz).1,by linear_combination (hS z hz).2⟩
      · intro a b c d u v _ p q μ t hlevel hdist
        have hl (x y : ℝ) : Φ (a*x+b*y+u) (c*x+d*y+v) = μ*Φ x y := by
          simpa only [he,planarAffinePoint] using hlevel ⟨x,y⟩
        have hd (x y : ℝ) : (a*x+b*y+u-q.re)^2+(c*x+d*y+v-q.im)^2-
            ((x-p.re)^2+(y-p.im)^2) = t*Φ x y := by
          have h := hdist ⟨x,y⟩
          simp only [he,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
            planarAffinePoint] at h
          simpa only [pow_two] using h
        have hn := planar_distance_norm_defect a b c d u v p.re p.im q.re q.im t A B C D E F hd
        obtain ⟨ht,hi⟩ := rank_one_conic_affine_norm_rigidity hA hdet hf hl hn
        have hmatch := affine_matches_pin_of_zero_defect a b c d u v p q (by
          simpa only [ht,zero_mul] using hdist)
        have hh := hi p.re p.im
        change (planarAffinePoint a b c d u v p).im-(B/A)*(planarAffinePoint a b c d u v p).re =
          p.im-(B/A)*p.re at hh
        rw [hmatch] at hh
        exact hh.symm
    · have hA₀ := not_ne_iff.mp hA
      have hB₀ : B = 0 := by
        have hz : B^2 = 0 := by simpa only [hA₀,zero_mul] using hdet.symm
        simpa only [pow_two,mul_eq_zero,or_self] using hz
      have hC : C ≠ 0 := by
        intro hC
        have hM : M = 0 := by rw [← hB,hB₀,mul_zero]
        rw [hA₀,hM,hC] at hPform
        have hpol : P = MvPolynomial.C D*X 0+MvPolynomial.C E*X 1+MvPolynomial.C F := by
          simpa [planarQuadraticPolynomial] using hPform
        rw [hpol] at hP₂
        have hd := planarAffinePolynomial_degree D E F
        omega
      have hswap (x y : ℝ) :
          Φ x y = planarSymmetricForm C B A y x+E*y+D*x+F := by
        dsimp only [Φ]
        unfold planarSymmetricForm
        ring
      have hd' := conic_rank_one_kernel_coefficient C B A E D F z₀.im z₀.re hC
        (by linarith only [hdet] : C*A = B^2)
        (by rw [← hswap]; exact (he z₀).symm.trans hz₀) (by
          obtain ⟨t,ht⟩ := hline z₀.re z₀.im 1 (-(B/C)) (Or.inl one_ne_zero)
          refine ⟨t,?_⟩
          rw [← hswap]
          simpa only [mul_one] using ht)
      refine ⟨fun z => z.re-(B/C)*z.im,⟨?_,?_⟩⟩
      · intro k S hS
        apply (prime_conic_projection_fiber_le_two P hP hP₂ 1 (-(B/C)) k
          (Or.inl one_ne_zero) S ?_).trans (by decide)
        intro z hz
        exact ⟨(hS z hz).1,by linear_combination (hS z hz).2⟩
      · intro a b c d u v _ p q μ t hlevel hdist
        have hl (x y : ℝ) :
            planarSymmetricForm C B A (d*x+c*y+v) (b*x+a*y+u)+E*(d*x+c*y+v)+D*(b*x+a*y+u)+F =
              μ*(planarSymmetricForm C B A x y+E*x+D*y+F) := by
          rw [← hswap,← hswap]
          have h := hlevel ⟨y,x⟩
          simp only [he,planarAffinePoint] at h
          change Φ (a*y+b*x+u) (c*y+d*x+v) = μ*Φ y x at h
          simpa only [add_comm (a*y),add_comm (c*y)] using h
        have hd (x y : ℝ) : (d*x+c*y+v-q.im)^2+(b*x+a*y+u-q.re)^2-
            ((x-p.im)^2+(y-p.re)^2) = t*(planarSymmetricForm C B A x y+E*x+D*y+F) := by
          have h := hdist ⟨y,x⟩
          simp only [he,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,planarAffinePoint] at h
          change _ = t*Φ y x at h
          rw [hswap] at h
          linear_combination h
        have hn := planar_distance_norm_defect d c b a v u p.im p.re q.im q.re t C B A E D F hd
        obtain ⟨ht,hi⟩ := rank_one_conic_affine_norm_rigidity hC
          (by linarith only [hdet] : C*A = B^2) hd' hl hn
        have hmatch := affine_matches_pin_of_zero_defect a b c d u v p q (by
          simpa only [ht,zero_mul] using hdist)
        have hh := hi p.im p.re
        rw [add_comm (b*p.im),add_comm (d*p.im)] at hh
        change (planarAffinePoint a b c d u v p).re-(B/C)*(planarAffinePoint a b c d u v p).im =
          p.re-(B/C)*p.im at hh
        rw [hmatch] at hh
        exact hh.symm
end Diameter100.Iteration
namespace Diameter100.Iteration
open Diameter100.AlgebraicGeometry
open Diameter100.CircleDistances (affine_graph_of_planar_projection_matches)
open MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def conicPinMatch (z p : ℂ × ℂ) : Prop := ‖z.1-p.1‖^2 = ‖z.2-p.2‖^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_matches_card_le_four_mul_second_image (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P) (p : ℂ × ℂ)
    (S : Finset (ℂ × ℂ))
    (hS : ∀ z ∈ S, eval (complexRealCoordinates z.1) P = 0 ∧ conicPinMatch z p) :
    S.card ≤ 4*(S.image Prod.snd).card := by
  classical
  let U := S.image Prod.snd
  have hcap (q : ℂ) : (S.filter fun z => z.2 = q).card ≤ 4 := by
    let T := S.filter fun z => z.2 = q
    let V := T.image Prod.fst
    have he : V.card = T.card := Finset.card_image_of_injOn (by
      intro z hz w hw h
      exact Prod.ext h ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm))
    change T.card ≤ _
    rw [← he]
    apply noncircular_conic_squared_distance_fiber_le_four P hP hP₂ hnc p.1 (‖q-p.2‖^2) V
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hwS,hq⟩ := Finset.mem_filter.mp hw
    refine ⟨(hS w hwS).1,?_⟩
    have hm := (hS w hwS).2
    unfold conicPinMatch at hm
    rwa [hq] at hm
  calc
    S.card = ∑ q ∈ U, (S.filter fun z => z.2 = q).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ hz => Finset.mem_image_of_mem _ hz)
    _ ≤ ∑ _ ∈ U, 4 := Finset.sum_le_sum (fun q _ => hcap q)
    _ = _ := by simp [U,Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_shared_first_pin_at_most_eight (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (p q : ℂ × ℂ) (hpq : p ≠ q) (hfirst : p.1 = q.1) (S : Finset (ℂ × ℂ))
    (hS : ∀ z ∈ S, eval (complexRealCoordinates z.1) P = 0 ∧
      eval (complexRealCoordinates z.2) P = 0 ∧ conicPinMatch z p ∧ conicPinMatch z q) :
    S.card ≤ 8 := by
  classical
  let A := 2*(q.2.re-p.2.re)
  let B := 2*(q.2.im-p.2.im)
  let K := q.2.re^2+q.2.im^2-p.2.re^2-p.2.im^2
  have hdir : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    have h₁ : p.2.re = q.2.re := by dsimp only [A] at h; linarith only [h.1]
    have h₂ : p.2.im = q.2.im := by dsimp only [B] at h; linarith only [h.2]
    exact hpq (Prod.ext hfirst (Complex.ext h₁ h₂))
  have hcap := prime_conic_projection_fiber_le_two P hP hP₂ A B K hdir (S.image Prod.snd) (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_,hzero,hp,hq⟩ := hS z hz
    refine ⟨hzero,?_⟩
    unfold conicPinMatch at hp hq
    rw [← hfirst] at hq
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hp hq
    dsimp only [A,B,K]
    linear_combination hq-hp)
  exact (conic_matches_card_le_four_mul_second_image P hP hP₂ hnc p S
    (fun z hz => ⟨(hS z hz).1,(hS z hz).2.2.1⟩)).trans (Nat.mul_le_mul_left 4 hcap)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_matching_pins_have_distinct_coordinates (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (p q : ℂ × ℂ) (hpq : p ≠ q) (S : Finset (ℂ × ℂ)) (hcard : 9 ≤ S.card)
    (hS : ∀ z ∈ S, eval (complexRealCoordinates z.1) P = 0 ∧
      eval (complexRealCoordinates z.2) P = 0 ∧ conicPinMatch z p ∧ conicPinMatch z q) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  classical
  constructor
  · intro h
    have hc := conic_shared_first_pin_at_most_eight P hP hP₂ hnc p q hpq h S hS
    omega
  · intro h
    have hpq' : p.swap ≠ q.swap := fun h => hpq (Prod.swap_injective h)
    have hc := conic_shared_first_pin_at_most_eight P hP hP₂ hnc p.swap q.swap hpq' h
      (S.image Prod.swap) (by
        intro z hz
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨h₁,h₂,hp,hq⟩ := hS w hw
        exact ⟨h₂,h₁,Eq.symm hp,Eq.symm hq⟩)
    rw [Finset.card_image_of_injective _ Prod.swap_injective] at hc
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_three_pin_pairs_of_nine_matches (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (J : ℂ → ℝ) (hJ : ConicAffineInvariant P J)
    (p q r : ℂ × ℂ) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpin : ∀ w : ℂ × ℂ, w = p ∨ w = q ∨ w = r →
      eval (complexRealCoordinates w.1) P = 0 ∧ eval (complexRealCoordinates w.2) P = 0)
    (S : Finset (ℂ × ℂ)) (hcard : 9 ≤ S.card)
    (hS : ∀ z ∈ S, eval (complexRealCoordinates z.1) P = 0 ∧ eval (complexRealCoordinates z.2) P = 0 ∧
      ‖z.1-p.1‖^2 = ‖z.2-p.2‖^2 ∧ ‖z.1-q.1‖^2 = ‖z.2-q.2‖^2 ∧ ‖z.1-r.1‖^2 = ‖z.2-r.2‖^2) :
    J p.1 = J p.2 := by
  classical
  have h₁ := conic_matching_pins_have_distinct_coordinates P hP hP₂ hnc p q hpq S hcard
    (fun z hz => ⟨(hS z hz).1,(hS z hz).2.1,(hS z hz).2.2.1,(hS z hz).2.2.2.1⟩)
  have h₂ := conic_matching_pins_have_distinct_coordinates P hP hP₂ hnc p r hpr S hcard
    (fun z hz => ⟨(hS z hz).1,(hS z hz).2.1,(hS z hz).2.2.1,(hS z hz).2.2.2.2⟩)
  have h₃ := conic_matching_pins_have_distinct_coordinates P hP hP₂ hnc q r hqr S hcard
    (fun z hz => ⟨(hS z hz).1,(hS z hz).2.1,(hS z hz).2.2.2.1,(hS z hz).2.2.2.2⟩)
  let u := ((q.1-p.1).re,(q.1-p.1).im)
  let v := ((q.2-p.2).re,(q.2-p.2).im)
  let u' := ((r.1-p.1).re,(r.1-p.1).im)
  let v' := ((r.2-p.2).re,(r.2-p.2).im)
  have hp := hpin p (Or.inl rfl)
  have hq := hpin q (Or.inr (Or.inl rfl))
  have hr := hpin r (Or.inr (Or.inr rfl))
  have hdet₁ : Diameter100.CircleDistances.rowDet u u' ≠ 0 := by
    simpa only [Diameter100.CircleDistances.rowDet,u,u',Complex.sub_re,Complex.sub_im,mul_comm] using
      prime_conic_pin_det_ne_zero P hP hP₂ p.1 q.1 r.1 hp.1 hq.1 hr.1 h₁.1 h₂.1 h₃.1
  have hdet₂ : Diameter100.CircleDistances.rowDet v v' ≠ 0 := by
    simpa only [Diameter100.CircleDistances.rowDet,v,v',Complex.sub_re,Complex.sub_im,mul_comm] using
      prime_conic_pin_det_ne_zero P hP hP₂ p.2 q.2 r.2 hp.2 hq.2 hr.2 h₁.2 h₂.2 h₃.2
  let K (w : ℂ × ℂ) := (‖w.1‖^2-‖p.1‖^2-(‖w.2‖^2-‖p.2‖^2))/2
  obtain ⟨a,b,c,d,x,y,hdet,_,hgraph⟩ :=
    affine_graph_of_planar_projection_matches u v u' v' (K q) (K r) hdet₁ hdet₂
  let F := planarAffinePoint a b c d x y
  have hF (z : ℂ × ℂ) (hz : z ∈ S) : z.2 = F z.1 := by
    obtain ⟨_,_,hp,hq,hr⟩ := hS z hz
    have h := hgraph (z.1.re,z.1.im) (z.2.re,z.2.im)
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hp hq hr
    have hq' : Diameter100.CircleDistances.dot (z.1.re,z.1.im) u -
        Diameter100.CircleDistances.dot (z.2.re,z.2.im) v = K q := by
      simp only [Diameter100.CircleDistances.dot,u,v,K,Complex.sq_norm,Complex.normSq_apply,
        Complex.sub_re,Complex.sub_im]
      linear_combination (hp-hq)/2
    have hr' : Diameter100.CircleDistances.dot (z.1.re,z.1.im) u' -
        Diameter100.CircleDistances.dot (z.2.re,z.2.im) v' = K r := by
      simp only [Diameter100.CircleDistances.dot,u',v',K,Complex.sq_norm,Complex.normSq_apply,
        Complex.sub_re,Complex.sub_im]
      linear_combination (hp-hr)/2
    exact Complex.ext (congrArg Prod.fst (h hq' hr')) (congrArg Prod.snd (h hq' hr'))
  have hI : Set.InjOn Prod.fst (S : Set (ℂ × ℂ)) := by
    intro z hz w hw h
    exact Prod.ext h ((hF z hz).trans ((congrArg F h).trans (hF w hw).symm))
  have hm : 5 ≤ (S.image Prod.fst).card := by
    rw [Finset.card_image_of_injOn hI]
    omega
  obtain ⟨μ,t,ht⟩ := conic_affine_proportionality_of_five_points
    P hP hP₂ a b c d x y p.1 p.2 (S.image Prod.fst) hm (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      have h := hS w hw
      change _ = 0 ∧ eval (complexRealCoordinates (F w.1)) P = 0 ∧ ‖F w.1-p.2‖^2 = _
      rw [← hF w hw]
      exact ⟨h.1,h.2.1,h.2.2.1.symm⟩)
  exact hJ.matched a b c d x y hdet p.1 p.2 μ t (fun z => (ht z).1) (fun z => (ht z).2)
end Diameter100.Iteration
namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nine_point_distance_energy_bound {β γ : Type*}
    (X : Finset ℝ) (A : Finset β) (v : ℝ → β → γ) (D : Finset γ)
    (hA : A.card = X.card) (hX : 1 ≤ X.card)
    (hD : ∀ x ∈ X, ∀ p ∈ A, v x p ∈ D)
    (C : Finset (β × β)) (hC : C ⊆ A ×ˢ A) (H E : ℕ)
    (hvisit : ∀ {i j : ℕ} (a : X → Fin i) (b : X → Fin j), Monotone a → Monotone b →
      ∀ p ∈ C, (((Finset.univ : Finset (X × X)).filter fun z => v z.1.val p.1 = v z.2.val p.2).image
        fun z => (a z.1,b z.2)).card ≤ H*(i+j))
    (hK : ∀ T : Finset (X × X), T.card = 9 →
      (C.filter fun p => ∀ z ∈ T, v z.1.val p.1 = v z.2.val p.2).card ≤ 2)
    (hbad : ((productValueMatches X A v).filter fun z => z.2 ∉ C).card ≤ E*X.card^2) :
    (X.card:ℝ)^(19/18:ℝ) ≤ (72*(H:ℝ)+160*((H:ℝ)+1)^8+E)*D.card := by
  classical
  let m : ℝ := X.card
  let t := m^(1/144:ℝ)
  let r := t^135
  let N : ℝ := C.card
  let I (z : ℝ × ℝ) (p : β × β) := v z.1 p.1 = v z.2 p.2
  let T := productValueMatches X A v
  let T₀ := ((X ×ˢ X) ×ˢ C).filter fun z => I z.1 z.2
  let T₁ := T.filter fun z => z.2 ∉ C
  have hm : 1 ≤ m := by dsimp only [m]; exact_mod_cast hX
  have ht : 1 ≤ t := Real.one_le_rpow hm (by norm_num)
  have htp : 0 < t := zero_lt_one.trans_le ht
  have hpow (k : ℕ) : t^k = m^((k:ℝ)/144) := by
    dsimp only [t]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hm)]
    congr 1
    ring
  have hm' : m = t^144 := by rw [hpow]; norm_num
  have hr : 1 ≤ r := one_le_pow₀ ht
  have hrX : r ≤ (X.card:ℝ) := by
    change t^135 ≤ m
    rw [hm']
    exact pow_le_pow_right₀ ht (by decide : (135:ℕ) ≤ 144)
  have hN : N ≤ t^288 := by
    have hh : C.card ≤ X.card^2 := by
      rw [← hA,pow_two,← Finset.card_product]
      exact Finset.card_le_card hC
    have hn : N ≤ m^2 := by dsimp only [N,m]; exact_mod_cast hh
    exact hn.trans_eq (by rw [hm',← pow_mul])
  have hNp : 0 ≤ N := Nat.cast_nonneg C.card
  have hH₀ : 0 ≤ (H:ℝ) := Nat.cast_nonneg H
  have ht₀ := htp.le
  have hm₀ := zero_le_one.trans hm
  have hHp : 1 ≤ (H:ℝ)+1 := by linarith only [hH₀]
  have hholder : Real.HolderConjugate (9:ℝ) (9/8:ℝ) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have hreg : (T₀.card:ℝ) ≤ 72*H*N*r +
      32*(725760:ℝ)^(1/9:ℝ)*m*m*((H:ℝ)*N/r)^(8/9:ℝ) := by
    have h := ordered_product_curve_incidence_at_scale X X C
      (fun z p => I (z.1.val,z.2.val) p) 9 2 H (by decide) hholder r hr hrX hrX hvisit hK
    dsimp only [T₀]
    rw [product_incidence_card_eq_sum]
    norm_num [Nat.factorial_succ] at h ⊢
    exact h
  have hfac₁ : (725760:ℝ)^(1/9:ℝ) ≤ 5 := by
    calc
      _ ≤ ((5:ℝ)^9)^(1/9:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
  have hfac₂ : ((H:ℝ)*N/r)^(8/9:ℝ) ≤ ((H:ℝ)+1)^8*t^136 := by
    have hbase : (H:ℝ)*N/r ≤ (((H:ℝ)+1)*t^17)^9 := by
      apply (div_le_iff₀ (pow_pos htp 135)).mpr
      calc
        _ ≤ (H:ℝ)*t^288 := mul_le_mul_of_nonneg_left hN hH₀
        _ ≤ ((H:ℝ)+1)^9*t^288 := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht₀ 288)
          exact (le_add_of_nonneg_right zero_le_one).trans
            (le_self_pow₀ hHp (by decide : (9:ℕ) ≠ 0))
        _ = _ := by ring
    calc
      _ ≤ ((((H:ℝ)+1)*t^17)^9)^(8/9:ℝ) :=
        Real.rpow_le_rpow (div_nonneg (mul_nonneg hH₀ hNp) (pow_nonneg ht₀ 135)) hbase (by norm_num)
      _ = (((H:ℝ)+1)*t^17)^8 := by
        rw [← Real.rpow_natCast_mul (mul_nonneg (zero_le_one.trans hHp) (pow_nonneg ht₀ 17))]
        norm_num [Real.rpow_natCast]
      _ = _ := by ring
  have hlinear : 72*H*N*r ≤ 72*H*t^424 := by
    calc
      _ ≤ 72*H*t^288*r := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN (mul_nonneg (by norm_num) hH₀)) (pow_nonneg ht₀ 135)
      _ = 72*H*t^423 := by dsimp only [r]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : (423:ℕ) ≤ 424))
        (mul_nonneg (by norm_num) hH₀)
  have hmoment : 32*(725760:ℝ)^(1/9:ℝ)*m*m*((H:ℝ)*N/r)^(8/9:ℝ) ≤
      160*((H:ℝ)+1)^8*t^424 := by
    calc
      _ ≤ 32*5*m*m*(((H:ℝ)+1)^8*t^136) := by
        have hf₀ := Real.rpow_nonneg (div_nonneg (mul_nonneg hH₀ hNp) (pow_nonneg ht₀ 135)) (8/9:ℝ)
        have hc₀ : 0 ≤ (32:ℝ)*5*m*m := mul_nonneg (mul_nonneg (by norm_num) hm₀) hm₀
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac₁ (by norm_num)) hm₀) hm₀) hfac₂ hf₀ hc₀
      _ = _ := by rw [hm']; ring
  have hsplit : T.card = T₀.card+T₁.card := by
    have he : T.filter (fun z => z.2 ∈ C) = T₀ := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzT,hzC⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzA,hm⟩ := Finset.mem_filter.mp hzT
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hzA).1,hzC⟩,hm⟩
      · intro hz
        obtain ⟨hz₀,hm⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzX,hzC⟩ := Finset.mem_product.mp hz₀
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzX,hC hzC⟩,hm⟩,hzC⟩
    rw [← he]
    exact (Finset.card_filter_add_card_filter_not (s := T) (fun z : (ℝ × ℝ) × (β × β) => z.2 ∈ C)).symm
  have hdiscard : (T₁.card:ℝ) ≤ E*t^424 := by
    have hh : (T₁.card:ℝ) ≤ E*m^2 := by dsimp only [m]; exact_mod_cast hbad
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hm',← pow_mul]
    exact pow_le_pow_right₀ ht (by decide : (288:ℕ) ≤ 424)
  have hupper : (T.card:ℝ) ≤ (72*H+160*((H:ℝ)+1)^8+E)*t^424 := by
    rw [hsplit,Nat.cast_add]
    nlinarith only [hreg,hlinear,hmoment,hdiscard]
  have hlow₀ := product_value_energy_lower X A v D hD
  rw [hA,← pow_two,← pow_mul] at hlow₀
  have hlow : m^4 ≤ (D.card:ℝ)*T.card := by
    change (X.card:ℝ)^4 ≤ (D.card:ℝ)*T.card
    rw [← Nat.cast_pow,← Nat.cast_mul]
    exact Nat.cast_le.mpr hlow₀
  have hfin := hlow.trans (mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg D.card))
  have htarget : (X.card:ℝ)^(19/18:ℝ) = t^152 := by
    change m^(19/18:ℝ) = t^152
    rw [hpow]
    norm_num
  rw [htarget]
  by_contra! hfail
  have hh := mul_lt_mul_of_pos_right hfail (pow_pos htp 424)
  rw [hm'] at hfin
  nlinarith only [hfin,hh]
end Diameter100.AlgebraicGeometry
namespace Diameter100.Iteration
open Diameter100.AlgebraicGeometry MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def conicRegularPins (J : ℂ → ℝ) (A : Finset ℂ) : Finset (ℂ × ℂ) :=
  (A ×ˢ A).filter fun l => J l.1 ≠ J l.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_equal_invariant_pin_count (P : MvPolynomial (Fin 2) ℝ)
    (J : ℂ → ℝ) (hJ : ConicAffineInvariant P J) (A : Finset ℂ)
    (hA : ∀ p ∈ A, eval (complexRealCoordinates p) P = 0) :
    ((A ×ˢ A).filter fun l => J l.1 = J l.2).card ≤ 4*A.card := by
  classical
  let B := (A ×ˢ A).filter fun l => J l.1 = J l.2
  have hB (l : ℂ × ℂ) (hl : l ∈ B) : l.1 ∈ A :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hl).1).1
  have hcap (p : ℂ) : (B.filter fun l => l.1 = p).card ≤ 4 := by
    let S := B.filter fun l => l.1 = p
    let Z := S.image Prod.snd
    have hI : Set.InjOn Prod.snd (S : Set (ℂ × ℂ)) := by
      intro l hl r hr h
      exact Prod.ext ((Finset.mem_filter.mp hl).2.trans (Finset.mem_filter.mp hr).2.symm) h
    change S.card ≤ 4
    rw [← Finset.card_image_of_injOn hI]
    apply hJ.fiber (J p) Z
    intro q hq
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hmem,hp⟩ := Finset.mem_filter.mp hl
    obtain ⟨hA',he⟩ := Finset.mem_filter.mp hmem
    exact ⟨hA _ (Finset.mem_product.mp hA').2,he.symm.trans (congrArg J hp)⟩
  calc
    _ = ∑ p ∈ A, (B.filter fun l => l.1 = p).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) hB
    _ ≤ ∑ _ ∈ A, 4 := Finset.sum_le_sum (fun p _ => hcap p)
    _ = _ := by simp [Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_exceptional_energy (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (J : ℂ → ℝ) (hJ : ConicAffineInvariant P J) (X : Finset ℝ) (f : ℝ → ℂ)
    (hf : Set.InjOn f (X : Set ℝ)) (A : Finset ℂ) (hA : A = X.image f)
    (hz : ∀ p ∈ A, eval (complexRealCoordinates p) P = 0) :
    ((productValueMatches X A (fun x p => ‖f x-p‖^2)).filter
      fun z => z.2 ∉ conicRegularPins J A).card ≤ 16*X.card^2 := by
  classical
  let B := (A ×ˢ A).filter fun l => J l.1 = J l.2
  let T := (productValueMatches X A (fun x p => ‖f x-p‖^2)).filter
    fun z => z.2 ∉ conicRegularPins J A
  let F (z : (ℝ × ℝ) × (ℂ × ℂ)) := (f z.1.1,f z.1.2)
  have hdata (z : (ℝ × ℝ) × (ℂ × ℂ)) (hz : z ∈ T) :
      z.1.1 ∈ X ∧ z.1.2 ∈ X ∧ z.2 ∈ B ∧ conicPinMatch (F z) z.2 := by
    obtain ⟨hm,hno⟩ := Finset.mem_filter.mp hz
    obtain ⟨hprod,hval⟩ := Finset.mem_filter.mp hm
    obtain ⟨hX,hA'⟩ := Finset.mem_product.mp hprod
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hX
    exact ⟨hx,hy,Finset.mem_filter.mpr ⟨hA',by
      by_contra h
      exact hno (Finset.mem_filter.mpr ⟨hA',h⟩)⟩,hval⟩
  have hT (l : ℂ × ℂ) : (T.filter fun z => z.2 = l).card ≤ 4*X.card := by
    let U := T.filter fun z => z.2 = l
    let S := U.image F
    have hI : Set.InjOn F (U : Set ((ℝ × ℝ) × (ℂ × ℂ))) := by
      intro z hz w hw h
      obtain ⟨hzT,hzl⟩ := Finset.mem_filter.mp hz
      obtain ⟨hwT,hwl⟩ := Finset.mem_filter.mp hw
      obtain ⟨hz₁,hz₂,_,_⟩ := hdata z hzT
      obtain ⟨hw₁,hw₂,_,_⟩ := hdata w hwT
      exact Prod.ext (Prod.ext (hf hz₁ hw₁ (congrArg Prod.fst h))
        (hf hz₂ hw₂ (congrArg Prod.snd h))) (hzl.trans hwl.symm)
    have hsubset : S.image Prod.snd ⊆ A := by
      intro p hp
      obtain ⟨z,hzS,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hzS
      rw [hA]
      exact Finset.mem_image_of_mem f (hdata w (Finset.mem_filter.mp hw).1).2.1
    have hS := conic_matches_card_le_four_mul_second_image P hP hP₂ hnc l S (by
      intro z hzS
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hzS
      obtain ⟨hwT,hwL⟩ := Finset.mem_filter.mp hw
      have hmem : (F w).1 ∈ A := by
        rw [hA]
        exact Finset.mem_image_of_mem f (hdata w hwT).1
      exact ⟨hz _ hmem,hwL ▸ (hdata w hwT).2.2.2⟩)
    have hAc : A.card = X.card := by rw [hA,Finset.card_image_of_injOn hf]
    change U.card ≤ _
    rw [← Finset.card_image_of_injOn hI]
    exact hS.trans (Nat.mul_le_mul_left 4 ((Finset.card_le_card hsubset).trans_eq hAc))
  have hB := conic_equal_invariant_pin_count P J hJ A hz
  have hAc : A.card = X.card := by rw [hA,Finset.card_image_of_injOn hf]
  change B.card ≤ 4*A.card at hB
  calc
    T.card = ∑ l ∈ B, (T.filter fun z => z.2 = l).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun z hz => (hdata z hz).2.2.1)
    _ ≤ ∑ _ ∈ B, 4*X.card := Finset.sum_le_sum (fun l _ => hT l)
    _ = B.card*(4*X.card) := by simp
    _ ≤ (4*X.card)*(4*X.card) := Nat.mul_le_mul_right _ (hB.trans_eq (by rw [hAc]))
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chart_nine_point_budget (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (J : ℂ → ℝ) (hJ : ConicAffineInvariant P J) (X : Finset ℝ) (f : ℝ → ℂ)
    (hf : Set.InjOn f (X : Set ℝ)) (A : Finset ℂ)
    (hx : ∀ t ∈ X, eval (complexRealCoordinates (f t)) P = 0)
    (hA : ∀ p ∈ A, eval (complexRealCoordinates p) P = 0)
    (S : Finset (X × X)) (hS : S.card = 9) :
    ((conicRegularPins J A).filter fun l => ∀ z ∈ S,
      ‖f z.1.val-l.1‖^2 = ‖f z.2.val-l.2‖^2).card ≤ 2 := by
  classical
  let L := (conicRegularPins J A).filter fun l => ∀ z ∈ S,
    ‖f z.1.val-l.1‖^2 = ‖f z.2.val-l.2‖^2
  change L.card ≤ 2
  by_contra! h
  obtain ⟨T,hTL,hT⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ L.card)
  obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := Finset.card_eq_three.mp hT
  have hp : p ∈ L := hTL (by simp)
  have hq : q ∈ L := hTL (by simp)
  have hr : r ∈ L := hTL (by simp)
  let F (z : X × X) := (f z.1.val,f z.2.val)
  have hF : Function.Injective F := by
    intro z w h
    exact Prod.ext (Subtype.ext (hf z.1.property w.1.property (congrArg Prod.fst h)))
      (Subtype.ext (hf z.2.property w.2.property (congrArg Prod.snd h)))
  have hcard : 9 ≤ (S.image F).card := by rw [Finset.card_image_of_injective _ hF,hS]
  have hzeros (l : ℂ × ℂ) (hl : l ∈ L) :
      eval (complexRealCoordinates l.1) P = 0 ∧ eval (complexRealCoordinates l.2) P = 0 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    exact ⟨hA _ h₁,hA _ h₂⟩
  have he := conic_three_pin_pairs_of_nine_matches P hP hP₂ hnc J hJ p q r hpq hpr hqr (by
    intro l hl
    rcases hl with rfl | rfl | rfl
    · exact hzeros _ hp
    · exact hzeros _ hq
    · exact hzeros _ hr) (S.image F) hcard (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨hx _ w.1.property,hx _ w.2.property,(Finset.mem_filter.mp hp).2 w hw,
        (Finset.mem_filter.mp hq).2 w hw,(Finset.mem_filter.mp hr).2 w hw⟩)
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def conicDistanceConstant : ℝ := 72*529+160*(529+1)^8+16
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem noncircular_conic_chart_distance_bound (P : MvPolynomial (Fin 2) ℝ)
    (hP : Prime P) (hP₂ : P.totalDegree = 2) (hnc : ¬ ConicCircle P)
    (U V W : Polynomial ℝ) (hU : U.natDegree ≤ 2) (hV : V.natDegree ≤ 2) (hW : W.natDegree ≤ 2)
    (X : Finset ℝ) (hX : 5 ≤ X.card) (hI : Set.InjOn (conicChart U V W) (X : Set ℝ))
    (hzero : ∀ t ∈ X, W.eval t ≠ 0 ∧ eval (complexRealCoordinates (conicChart U V W t)) P = 0)
    (D : Finset ℝ)
    (hD : ∀ x ∈ X, ∀ y ∈ X, ‖conicChart U V W x-conicChart U V W y‖^2 ∈ D) :
    (X.card:ℝ)^(19/18:ℝ) ≤ conicDistanceConstant*D.card := by
  classical
  let f := conicChart U V W
  let A := X.image f
  let v (t : ℝ) (p : ℂ) := ‖f t-p‖^2
  have hAc : A.card = X.card := Finset.card_image_of_injOn hI
  have hA (p : ℂ) (hp : p ∈ A) : eval (complexRealCoordinates p) P = 0 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    exact (hzero t ht).2
  obtain ⟨z₀,hz₀,z₁,hz₁,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  obtain ⟨J,hJ⟩ := noncircular_conic_has_affine_invariant P hP hP₂ hnc z₀ z₁
    (hA _ hz₀) (hA _ hz₁) hne
  have hD' : ∀ x ∈ X, ∀ p ∈ A, v x p ∈ D := by
    intro x hx p hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    exact hD x hx t ht
  let L := conicRegularPins J A
  have hL : L ⊆ A ×ˢ A := Finset.filter_subset ..
  have h := nine_point_distance_energy_bound X A v D hAc (by omega : 1 ≤ X.card) hD' L hL 529 16
    (fun {i j} a b ha hb p _ =>
      conic_chart_distance_grid_visits P hP hP₂ hnc U V W hU hV hW X hX hI hzero p.1 p.2 a b ha hb)
    (chart_nine_point_budget P hP hP₂ hnc J hJ X f hI A (fun t ht => (hzero t ht).2) hA)
    (conic_exceptional_energy P hP hP₂ hnc J hJ X f hI A rfl hA)
  simpa only [conicDistanceConstant,Nat.cast_ofNat] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavy_noncircular_conic_distance_bound : HeavyNoncircularConicDistanceBound := by
  classical
  refine ⟨2^100,4*conicDistanceConstant,by unfold conicDistanceConstant; positivity,?_⟩
  intro A X P hN hXA hP hP₂ hnc hzero hm
  let n : ℝ := A.card
  let S := X.image planeIso.symm
  have hS : S.card = X.card := Finset.card_image_of_injective _ planeIso.symm.injective
  have hN' : (2:ℝ)^100 ≤ n := by
    change (2:ℝ)^100 ≤ (A.card:ℝ)
    exact_mod_cast hN
  have hn : 1 ≤ n := (by norm_num : (1:ℝ) ≤ 2^100).trans hN'
  have hlarge : 7 ≤ n^(19/20:ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) hN' (by norm_num : 0 ≤ (19/20:ℝ))
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))] at h
    have he : (↑(100:ℕ):ℝ)*(19/20:ℝ) = (↑(95:ℕ):ℝ) := by norm_num
    rw [he,Real.rpow_natCast] at h
    exact (by norm_num : (7:ℝ) ≤ 2^95).trans h
  have hSpos : S.Nonempty := Finset.card_pos.mp (by
    have h : (7:ℝ) ≤ S.card := by rw [hS]; exact hlarge.trans hm
    exact_mod_cast (show (0:ℝ) < S.card by linarith only [h]))
  obtain ⟨U,V,W,T,hU,hV,hW,hT,hI,hchart⟩ := finite_conic_chart P hP hP₂ S hSpos (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact hzero p hp)
  have hmT : n^(19/20:ℝ) ≤ (T.card:ℝ)+2 := hm.trans (by rw [← hS]; exact_mod_cast hT)
  have hT₅ : 5 ≤ T.card := by
    have h : (5:ℝ) ≤ T.card := by linarith only [hmT,hlarge]
    exact_mod_cast h
  let E := (lengths A).image (fun d : ℝ => d^2)
  have hD (t : ℝ) (ht : t ∈ T) (u : ℝ) (hu : u ∈ T) :
      ‖conicChart U V W t-conicChart U V W u‖^2 ∈ E := by
    obtain ⟨x,hx,hxt⟩ := Finset.mem_image.mp (hchart t ht).2
    obtain ⟨y,hy,hyu⟩ := Finset.mem_image.mp (hchart u hu).2
    have he : ‖planeIso.symm x-planeIso.symm y‖ = dist x y := by
      rw [← dist_eq_norm,planeIso.symm.isometry.dist_eq]
    exact Finset.mem_image.mpr ⟨dist x y,mem_lengths.mpr ⟨x,hXA hx,y,hXA hy,rfl⟩,
      by rw [← hxt,← hyu,he]⟩
  have he := noncircular_conic_chart_distance_bound P hP hP₂ hnc U V W hU hV hW T hT₅ hI (by
    intro t ht
    obtain ⟨hw,hs⟩ := hchart t ht
    obtain ⟨p,hp,hpt⟩ := Finset.mem_image.mp hs
    exact ⟨hw,hpt ▸ hzero p hp⟩) E hD
  have hT₂ : (2:ℝ) ≤ T.card := by exact_mod_cast (show 2 ≤ T.card by omega)
  have hpow : (n^(19/20:ℝ))^(19/18:ℝ) = n^(361/360:ℝ) := by
    rw [← Real.rpow_mul (zero_le_one.trans hn)]
    norm_num
  have h2pow : (2:ℝ)^(19/18:ℝ) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num [Real.rpow_natCast]
  have hC₀ : 0 ≤ conicDistanceConstant := by unfold conicDistanceConstant; positivity
  have hE : (E.card:ℝ) ≤ (lengths A).card := by exact_mod_cast (Finset.card_image_le (s := lengths A))
  change n ≤ _
  calc
    n = n^(1:ℝ) := (Real.rpow_one n).symm
    _ ≤ n^(361/360:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    _ = (n^(19/20:ℝ))^(19/18:ℝ) := hpow.symm
    _ ≤ (2*(T.card:ℝ))^(19/18:ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hn) _)
        (hmT.trans (by linarith only [hT₂])) (by norm_num)
    _ = (2:ℝ)^(19/18:ℝ)*(T.card:ℝ)^(19/18:ℝ) :=
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg T.card)
    _ ≤ 4*(conicDistanceConstant*E.card) :=
      mul_le_mul h2pow he (Real.rpow_nonneg (Nat.cast_nonneg T.card) _) (by norm_num)
    _ ≤ 4*conicDistanceConstant*(lengths A).card := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hC₀) (by norm_num)
end Diameter100.Iteration
open Diameter100.Iteration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target : Erdos100PublicTarget := by
  exact target_of_conic_cap (sublinearConicCap_of_heavyConicDistanceBound
    (heavyConicDistanceBound_of_primeQuadratics
      (heavyPrimeQuadraticDistanceBound_of_noncircular heavy_noncircular_conic_distance_bound)))

