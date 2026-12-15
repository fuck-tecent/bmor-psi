import Conjectures.Goldbach.Anon16Fermat7p5.Part4Mumford
import Conjectures.Goldbach.Anon16Fermat7p5.Part4Quartics

noncomputable section
namespace Fermat75.Descent
open Polynomial Kum Height
open scoped Classical
variable {p : K[X]} {l : K}

def quad (s t : K) : K[X] := X^2 - C s*X + C t
def lin (m n : K) : K[X] := C m*X+C n

theorem quad_deg (s t : K) : (quad s t).natDegree = 2 := by unfold quad; compute_degree!
theorem quad_mon (s t : K) : (quad s t).Monic := by unfold quad; monicity!
theorem lin_deg (m n : K) : (lin m n).natDegree ≤ 1 := by unfold lin; compute_degree!

theorem lin_zero (m n : K) (h : lin m n = 0) : m = 0 ∧ n = 0 := by
  have e := congrArg (fun z : K[X] => z.coeff 1) h
  have f := congrArg (fun z : K[X] => z.coeff 0) h
  simp [lin] at e f
  exact ⟨e,f⟩

theorem lin_dvd (s t m n : K) (h : quad s t ∣ lin m n) : m = 0 ∧ n = 0 := by
  apply lin_zero
  by_contra hn
  have h1 := natDegree_le_of_dvd h hn
  rw [quad_deg] at h1
  have h2 := lin_deg m n
  omega

theorem deg_one_form (u : K[X]) (hu : u.Monic) (hd : u.natDegree = 1) :
    u = X-C (-(u.coeff 0)) := by
  have h1 : u.coeff 1 = 1 := hd ▸ hu.leadingCoeff
  ext i
  rcases i with _|_|i
  · simp
  · simp [h1]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [coeff_X]

theorem deg_two_form (u : K[X]) (hu : u.Monic) (hd : u.natDegree = 2) :
    u = quad (-(u.coeff 1)) (u.coeff 0) := by
  have h2 : u.coeff 2 = 1 := hd ▸ hu.leadingCoeff
  ext i
  rcases i with _|_|_|i
  · simp [quad]
  · simp [quad,coeff_X_pow]
  · simp [quad,coeff_X_pow,h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [quad,coeff_X_pow]

theorem lin_form (z : K[X]) (hd : z.natDegree ≤ 1) : z = lin (z.coeff 1) (z.coeff 0) := by
  ext i
  rcases i with _|_|i
  · simp [lin]
  · simp [lin]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [lin]

structure Reduced (P : Jac p) (u z : K[X]) : Prop where
  mon : u.Monic
  bound : u.natDegree ≤ 2
  small : z = 0 ∨ z.natDegree < u.natDegree
  dvd : u ∣ p-z^2
  eq : cls (mum p u z) = P

def chart (l : K) (u z : K[X]) : Fin 4 → K :=
  let s := -u.coeff 1
  let t := u.coeff 0
  if u.natDegree = 0 then ![0,0,0,1]
  else if u.natDegree = 1 then ![0,1,-t,l*t^2]
  else ![1,s,t,(z.coeff 1)^2-l*s*(s^2-t)]

theorem chart_quad (l s t m n : K) : chart l (quad s t) (lin m n) =
    ![1,s,t,m^2-l*s*(s^2-t)] := by
  simp [chart,quad_deg]
  simp [quad,lin,coeff_X_pow,sub_eq_add_neg]

theorem chart_one (l a b : K) : chart l (X-C a) (C b) = ![0,1,a,l*a^2] := by
  simp [chart]

theorem Reduced.unique {P : Jac p} (h : Target p) {u z a b : K[X]}
    (hu : Reduced P u z) (ha : Reduced P a b) : u = a ∧ z = b := by
  obtain ⟨rfl,hd⟩ := unique_mum h u z a b hu.mon ha.mon hu.bound ha.bound hu.dvd ha.dvd
    (hu.eq.trans ha.eq.symm)
  refine ⟨rfl,sub_eq_zero.mp ?_⟩
  by_contra hn
  have hl := natDegree_le_of_dvd hd hn
  have hm := natDegree_sub_le z b
  rcases hu.small with rfl|hz <;> rcases ha.small with rfl|hb
  · simp at hn
  all_goals try simp only [natDegree_zero] at hm
  all_goals omega

theorem rem_congr (u z : K[X]) : u ∣ z-z % u := ⟨z/u,by
  linear_combination -(EuclideanDomain.mod_add_div z u)⟩

theorem rem_dvd {u z : K[X]} (hz : u ∣ p-z^2) : u ∣ p-(z % u)^2 := by
  rw [show p-(z % u)^2 = p-z^2 + (z-z % u)*(z+z % u) by ring]
  exact dvd_add hz (dvd_mul_of_dvd_left (rem_congr u z) _)

theorem exists_red (h : Target p) (P : Jac p) : ∃ u z, Reduced P u z := by
  obtain ⟨u,_,hu,z,hz,e⟩ := reduced h P
  refine ⟨u,z % u,hu.1,hu.2.1,?_,rem_dvd hz,?_⟩
  · by_cases hd : u.natDegree = 0
    · left; rw [hu.1.natDegree_eq_zero.mp hd]; simp
    · exact Or.inr (natDegree_mod_lt _ hd)
  · rwa [← mum_congr u z _ (rem_congr _ _)]

theorem on_quad (hl : p = 1+C l*X^5) (s t m n : K)
    (hz : quad s t ∣ p-(lin m n)^2) :
    OnQuad l s t (m^2-l*s*(s^2-t)) m n := by
  let d := m^2-l*s*(s^2-t)
  let a := l*(t^2-2*s^2*t)-s*d-2*m*n
  let b := 1+l*s*t^2+t*d-n^2
  have he : p-(lin m n)^2 =
      quad s t * (C l*X^3+C (l*s)*X^2+C (l*(s^2-t))*X-C (d+l*s*t)) + lin a b := by
    rw [hl]
    simp only [quad,lin,a,b,d,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one]
    ring
  rw [he,dvd_add_right (dvd_mul_right _ _)] at hz
  obtain ⟨ha,hb⟩ := lin_dvd _ _ _ _ hz
  exact ⟨by ring, (sub_eq_zero.mp ha).symm,(sub_eq_zero.mp hb).symm⟩

/- Same-support multiplication from cavendish1026, Faltings1983HyperellipticCurveRationalPointsFinite, Chunk003. -/
theorem same_mumford_product_of_bezout {B : Type*} [CommRing B]
    (p q z y r a b e : B) (hq : y^2-z^2=(p*q)*r)
    (hbez : a*p+b*q+e*(2*z)=1) :
    Ideal.span ({p,y+z} : Set B) * Ideal.span {q,y+z} =
      Ideal.span {p*q,y+z} := by
  rw [Ideal.span_pair_mul_span_pair]
  let J : Ideal B := Ideal.span {p*q,p*(y+z),(y+z)*q,(y+z)*(y+z)}
  let I : Ideal B := Ideal.span {p*q,y+z}
  change J = I
  have hsq : (y+z)*(y+z) = (p*q)*r + (2*z)*(y+z) := by
    linear_combination hq
  have hP : p*q ∈ I := Ideal.subset_span (by simp)
  have hY : y+z ∈ I := Ideal.subset_span (by simp)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with h|h|h|h
    · exact h ▸ hP
    · exact h ▸ I.mul_mem_left p hY
    · exact h ▸ I.mul_mem_right q hY
    · exact h ▸ I.mul_mem_left (y+z) hY
  · have hJp : p*q ∈ J := Ideal.subset_span (by simp)
    have hJl : p*(y+z) ∈ J := Ideal.subset_span (by simp)
    have hJr : q*(y+z) ∈ J := by
      rw [mul_comm]
      exact Ideal.subset_span (by simp)
    have hJs : (y+z)*(y+z) ∈ J := Ideal.subset_span (by simp)
    have hJe : (2*z)*(y+z) ∈ J := by
      rw [show (2*z)*(y+z) = (y+z)*(y+z)-(p*q)*r by rw [hsq,add_sub_cancel_left]]
      exact J.sub_mem hJs (J.mul_mem_right r hJp)
    have hComb := J.add_mem (J.add_mem (J.mul_mem_left a hJl) (J.mul_mem_left b hJr))
      (J.mul_mem_left e hJe)
    have hEq : a*(p*(y+z))+b*(q*(y+z))+e*((2*z)*(y+z))=y+z := by
      calc
        _ = (a*p+b*q+e*(2*z))*(y+z) := by ring
        _ = _ := by rw [hbez,one_mul]
    apply Ideal.span_le.mpr
    intro t ht
    rcases (Set.mem_insert_iff.mp ht) with h|h
    · exact h ▸ hJp
    · exact (Set.mem_singleton_iff.mp h) ▸ (hEq ▸ hComb)

theorem double_support (h : Target p) (u v r : K[X]) (hr : p-v^2=u^2*r) :
    (2:ℕ) • cls (mum p u v) = cls (mum p r (-v)) := by
  have htwo : IsUnit (2:K[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:K) ≠ 0)).map C
  have he : p-v^2=u*(u*r) := by rw [hr,sq,mul_assoc]
  obtain ⟨a,b,d,e⟩ := squarefree_mumford_bezout _ _ _ _ (irreducible h).separable.squarefree he htwo
  let i := base p
  let y := Y p
  have he' : i a*i u+i (b*r)*i u+i d*(2*i v) = 1 := by
    have ee : a*u+(b*r)*u+d*(2*v)=1 := by linear_combination e
    simpa only [map_add,map_mul,map_ofNat,map_one] using congrArg i ee
  have hq : y^2-(i v)^2=i u*i u*i r := by
    have hy : y^2=i p := by
      ext <;> simp [sq, y, i, base, Y, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [hy]
    simpa only [map_sub,map_pow,map_mul,sq] using congrArg i hr
  have hm : mum p u v * mum p u v = mum p (u^2) v := by
    unfold mum
    rw [sq,map_mul,add_comm (base p v)]
    exact same_mumford_product_of_bezout _ _ _ _ _ _ _ _ hq he'
  rw [two_smul,← cls_mul (mum_ne _ _ _) (mum_ne _ _ _),hm,neg_mum h r v
    ⟨u^2,hr.trans (mul_comm _ _)⟩,← sub_eq_zero,sub_neg_eq_add,
    ← cls_mul (mum_ne _ _ _) (mum_ne _ _ _),(products h _ _ _ hr).2,cls_principal]

theorem double_chart (h : Target p) (u v w a b : K[X]) (c : K) (hc : c ≠ 0)
    (h1 : u ∣ v-w) (h2 : p-w^2 = u^2*(C c*a)) (h3 : a ∣ -w-b) :
    a ∣ p-b^2 ∧ cls (mum p a b) = (2:ℕ) • cls (mum p u v) := by
  have ha : a ∣ p-w^2 := h2 ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hca : mum p (C c*a) (-w) = mum p a (-w) := by
    rw [mum,mum,Ideal.span_insert,Ideal.span_insert,map_mul,
      ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr (((isUnit_iff_ne_zero.mpr hc).map C).map (base p)),
      ← Ideal.one_eq_top,one_mul]
  constructor
  · rw [show p-b^2=p-w^2+(-w-b)*(-w+b) by ring]
    exact dvd_add ha (dvd_mul_of_dvd_left h3 _)
  · rw [mum_congr _ _ _ h1,double_support h u w _ h2,hca,mum_congr _ _ _ h3]

theorem den_ne (h : Target p) {s t d m n : K} (hq : OnQuad l s t d m n)
    (hz : quad s t ∣ p - (lin m n)^2) : den l s t d ≠ 0 := by
  have hc : IsCoprime (quad s t) p := by
    apply IsCoprime.symm
    apply (irreducible h).coprime_iff_not_dvd.mpr
    intro e
    have := natDegree_le_of_dvd e (quad_mon s t).ne_zero
    rw [quintic h,quad_deg] at this
    omega
  have hv : IsCoprime (quad s t) (lin m n) := by
    obtain ⟨a,b,he⟩ := hc
    obtain ⟨r,hr⟩ := hz
    exact ⟨a+b*r,b*lin m n,by linear_combination he-b*hr⟩
  intro e
  have he : m^2*t+s*(m*n)+n^2 = 0 := by
    unfold den at e
    linear_combination t*hq.hM+s*hq.hP/2+hq.hN+e/2
  have hd : quad s t ∣ lin m n * lin (-m) (m*s+n) := by
    refine ⟨-C (m^2),?_⟩
    have he' := congrArg C he
    simp only [lin,quad,map_add,map_neg,map_mul,map_pow,map_zero] at he' ⊢
    linear_combination he'
  obtain ⟨hm,hn⟩ := lin_dvd _ _ _ _ (hv.dvd_of_dvd_mul_left hd)
  have hm0 := neg_eq_zero.mp hm
  simp [hm0] at hn
  rw [hm0,hn,show lin 0 0 = 0 by simp [lin]] at hv
  have hdeg := Polynomial.isUnit_iff_degree_eq_zero.mp (isCoprime_zero_right.mp hv)
  rw [degree_eq_natDegree (quad_mon s t).ne_zero,quad_deg] at hdeg
  norm_num at hdeg

structure Tangent (l s t A B F E w i j k z : K) : Prop where
  c0 : E^2-w^2=t^2*k
  c1 : 2*F*E = -t^2*j-2*s*t*k
  c2 : 2*B*E+F^2 = t^2*i+2*s*t*j+(s^2+2*t)*k
  c3 : 2*A*E+2*B*F = -2*s*t*i-(s^2+2*t)*j-2*s*k
  c4 : 2*A*F+B^2 = (s^2+2*t)*i+2*s*j+k
  c5 : 2*A*B-l*w^2 = -2*s*i-j
  c6 : A^2 = i
  c7 : (j^2-i*k)*(s^2+2*t)+B^2*k+2*B*F*j+F^2*i = w^2*z

def poly3 (A B F E : K) : K[X] := C A*X^3+C B*X^2+C F*X+C E

variable {s t A B F E w i j k z : K}

set_option maxHeartbeats 800000 in
theorem Tangent.factor (H : Tangent l s t A B F E w i j k z) (hl : p = 1+C l*X^5) :
    poly3 A B F E ^ 2 - C w ^ 2 * p = quad s t ^ 2 * (C i*X^2 - C j*X + C k) := by
  have e0 := congrArg C H.c0
  have e1 := congrArg C H.c1
  have e2 := congrArg C H.c2
  have e3 := congrArg C H.c3
  have e4 := congrArg C H.c4
  have e5 := congrArg C H.c5
  have e6 := congrArg C H.c6
  simp only [map_mul,map_sub,map_neg,map_add,map_pow,map_ofNat] at e0 e1 e2 e3 e4 e5 e6
  rw [hl]
  unfold poly3 quad
  linear_combination e0 + X*e1 + X^2*e2 + X^3*e3 + X^4*e4 + X^5*e5 + X^6*e6

theorem Tangent.linear (H : Tangent l s t A B F E w i j k z) (hi : i = 0)
    (hl : l ≠ 0) (hw : w ≠ 0) : j ≠ 0 ∧ z = j*(l*(k/j)^2) := by
  subst i
  have ha : A = 0 := eq_zero_of_pow_eq_zero H.c6
  subst A
  have hj : j = l*w^2 := by linear_combination H.c5
  have hj0 : j ≠ 0 := by rw [hj]; exact mul_ne_zero hl (pow_ne_zero _ hw)
  refine ⟨hj0,?_⟩
  have he : w^2*z = k^2 := by linear_combination -H.c7+j*H.c3+k*H.c4
  field_simp
  linear_combination z*hj + l*he

theorem Tangent.quadratic (H : Tangent l s t A B F E w i j k z) (hi : i ≠ 0)
    (hw : w ≠ 0) : z = i * (((A*((j/i)^2-k/i)+B*(j/i)+F)/w)^2 -
      l*(j/i)*((j/i)^2-k/i)) := by
  field_simp
  linear_combination -i^3*H.c7 - (j^2-k*i)^2*H.c6 -
    i*j*(j^2-k*i)*H.c5 - i^2*(j^2-k*i)*H.c4

def Image (l : K) (P : Jac p) (v : Fin 4 → K) : Prop :=
  ∃ (a b : K[X]) (c : K), Reduced P a b ∧ c ≠ 0 ∧ v = c • chart l a b

theorem cubic_mod (s t A B F E r : K) :
    quad s t ∣ -(C r * poly3 A B F E) -
      lin (-(r*(A*(s^2-t)+B*s+F))) (-(r*(E-(A*s+B)*t))) := by
  refine ⟨-C r * (C A * X + C (A*s+B)),?_⟩
  simp only [poly3,lin,quad,map_mul,map_add,map_sub,map_neg,map_pow]
  ring

theorem Tangent.map_class (h : Target p) (hl : p = 1+C l*X^5) (hl0 : l ≠ 0)
    (H : Tangent l s t A B F E w i j k z) (hw : w ≠ 0) (v : K[X])
    (hv : quad s t ∣ v-C w⁻¹*poly3 A B F E) :
    Image l ((2:ℕ) • cls (mum p (quad s t) v)) ![i,j,k,z] := by
  let W := C w⁻¹ * poly3 A B F E
  have hc : p-W^2 = (quad s t)^2 * (-C (w⁻¹)^2 * (C i*X^2-C j*X+C k)) := by
    have he := H.factor hl
    rw [mul_left_comm,← he]
    dsimp only [W]
    rw [mul_pow]
    have hw' : C (w⁻¹) * C w = 1 := by rw [← map_mul,inv_mul_cancel₀ hw,map_one]
    linear_combination -p * (C w⁻¹ * C w + 1) * hw'
  by_cases hi : i = 0
  · obtain ⟨hj,hz⟩ := H.linear hi hl0 hw
    let a := k/j
    have hf : p-W^2 = (quad s t)^2 * (C ((w⁻¹)^2*j) * (X-C a)) := by
      rw [hc,hi,map_zero,map_mul,map_pow,show k = j*a from (mul_div_cancel₀ _ hj).symm,map_mul]
      ring
    have hd : X-C a ∣ -W-C ((-W).eval a) :=
      dvd_iff_isRoot.mpr (by simp [IsRoot])
    obtain ⟨hdv,he⟩ := double_chart h _ _ _ _ _ _ (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw)) hj)
      hv hf hd
    refine ⟨_,_,j,⟨monic_X_sub_C _,by simp,Or.inr (by simp),hdv,he⟩,hj,?_⟩
    rw [chart_one]
    ext r
    fin_cases r <;> simp [hi,hz,a,mul_div_cancel₀ _ hj]
  · let S := j/i
    let T := k/i
    let M := -(w⁻¹*(A*(S^2-T)+B*S+F))
    let N := -(w⁻¹*(E-(A*S+B)*T))
    have hf : p-W^2 = (quad s t)^2 * (C (-(w⁻¹)^2*i) * quad S T) := by
      rw [hc,show j = i*S from (mul_div_cancel₀ _ hi).symm,show k = i*T from (mul_div_cancel₀ _ hi).symm]
      simp only [quad,map_mul,map_pow,map_neg]
      ring
    have hd : quad S T ∣ -W-lin M N := cubic_mod _ _ _ _ _ _ _
    obtain ⟨hdv,he⟩ := double_chart h _ _ _ _ _ _
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hw))) hi) hv hf hd
    have hm : (lin M N).natDegree < (quad S T).natDegree :=
      (lin_deg _ _).trans_lt (by rw [quad_deg]; decide)
    refine ⟨_,_,i,⟨quad_mon _ _,(quad_deg _ _).le,Or.inr hm,hdv,he⟩,hi,?_⟩
    rw [chart_quad]
    ext r
    fin_cases r <;> simp [M,S,T,mul_div_cancel₀ _ hi]
    simpa only [div_eq_inv_mul] using H.quadratic hi hw

set_option maxHeartbeats 800000 in
theorem quad_image (h : Target p) (hl : p = 1+C l*X^5) (hl0 : l ≠ 0) (s t m n : K)
    (hv : quad s t ∣ p-(lin m n)^2) :
    surface l (chart l (quad s t) (lin m n)) ∧
      Image l ((2:ℕ) • cls (mum p (quad s t) (lin m n))) (dup l (chart l (quad s t) (lin m n))) := by
  rw [chart_quad]
  let d := m^2-l*s*(s^2-t)
  have H : OnQuad l s t d m n := on_quad hl s t m n hv
  let w := den l s t d
  have hW : w ≠ 0 := den_ne h H hv
  have ht : Tangent l s t (ca l s t d m n) (cb l s t d m n) (cc l s t d m n)
      (ce l s t d m n) w (D0 l 1 s t d) (D1 l 1 s t d) (D2 l 1 s t d) (D3 l 1 s t d / 4) :=
    ⟨H.co0,H.co1,H.co2,H.co3,H.co4,H.co5,H.co6,H.co7⟩
  refine ⟨H.surface,ht.map_class h hl hl0 hW _ ?_⟩
  refine ⟨-C w⁻¹*(C (ca l s t d m n)*X + C (-d*m*s-d*n-2*l*m*t^2-3*l*n*s*t)),?_⟩
  have hw : C w⁻¹ * C (den l s t d) = 1 := by rw [← map_mul,inv_mul_cancel₀ hW,map_one]
  simp only [lin,quad,poly3,den,ca,cb,cc,ce,map_mul,map_pow,map_add,map_neg,map_sub,map_ofNat] at hw ⊢
  linear_combination -(C m*X+C n)*hw

set_option maxHeartbeats 800000 in
theorem one_image (h : Target p) (hl : p = 1+C l*X^5) (hl0 : l ≠ 0) (a b : K)
    (hv : X-C a ∣ p-(C b)^2) :
    surface l (chart l (X-C a) (C b)) ∧
      Image l ((2:ℕ) • cls (mum p (X-C a) (C b))) (dup l (chart l (X-C a) (C b))) := by
  have hb : b^2 = 1+l*a^5 := by
    rw [hl,dvd_iff_isRoot,IsRoot.def] at hv
    simpa using (sub_eq_zero.mp (by simpa only [eval_sub] using hv :
      eval a (1 + C l * X^5) - eval a (C b ^2) = 0)).symm
  have hb0 : b ≠ 0 := by
    intro e
    rw [e,map_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hv
    obtain ⟨q,hq⟩ := hv
    rcases (irreducible h).isUnit_or_isUnit hq with hu|hu
    · exact not_isUnit_X_sub_C a hu
    · have he := quintic h
      rw [hq,natDegree_mul (X_sub_C_ne_zero _) hu.ne_zero,natDegree_X_sub_C,
        natDegree_eq_zero_of_isUnit hu] at he
      contradiction
  let m := 5*l*a^4/(2*b)
  let n := b-m*a
  have hm : 2*b*m = 5*l*a^4 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hb0)
  have e : p-(lin m n)^2 = (X-C a)^2 *
      (C l*(X^3+2*C a*X^2+3*(C a)^2*X+4*(C a)^3)-C m^2) := by
    have h1 := congrArg C hm
    have h2 := congrArg C hb
    rw [hl]
    simp only [lin,n,map_mul,map_add,map_sub,map_one,map_pow,map_ofNat] at h1 h2 ⊢
    linear_combination -(X-C a)*h1-h2
  have hd : X-C a ∣ C b-lin m n := by
    refine ⟨-C m,?_⟩
    simp only [n,lin,map_sub,map_mul]; ring
  have heq : quad (2*a) (a^2) = (X-C a)^2 := by
    simp only [quad,map_mul,map_ofNat,map_pow]; ring
  have hc : cls (mum p (quad (2*a) (a^2)) (lin m n)) =
      (2:ℕ) • cls (mum p (X-C a) (C b)) := by
    rw [heq,mum_congr _ _ _ hd]
    obtain ⟨r,hr⟩ := (show (X-C a)^2 ∣ p-(lin m n)^2 from ⟨_,e⟩)
    rw [double_support h _ _ _ hr,neg_mum h _ _ ⟨_,hr.trans (mul_comm _ _)⟩]
    have hm' := cls_mul (mum_ne p ((X-C a)^2) (lin m n)) (mum_ne p r (lin m n))
    rw [(products h _ _ _ hr).2,cls_principal] at hm'
    exact eq_neg_of_add_eq_zero_left hm'.symm
  rw [chart_one]
  refine ⟨?_,_,_,l^2*b^2,⟨quad_mon _ _,(quad_deg _ _).le,Or.inr
    ((lin_deg _ _).trans_lt (by rw [quad_deg]; decide)),by rw [heq]; exact ⟨_,e⟩,hc⟩,
    mul_ne_zero (pow_ne_zero _ hl0) (pow_ne_zero _ hb0),?_⟩
  · simp [surface,D4]; ring
  · rw [chart_quad]
    have hm2 := congrArg (fun x : K => x^2) hm
    change (2*b*m)^2 = (5*l*a^4)^2 at hm2
    ext i
    fin_cases i <;> simp [dup,D0,D1,D2,D3]
    · linear_combination -l^2*hb
    · linear_combination -2*a*l^2*hb
    · linear_combination -a^2*l^2*hb
    · linear_combination -l^2*hm2/4 + 6*l^3*a^3*hb

local instance cubicField : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f

theorem image_all (h : Target p) (hl : p = 1+C l*X^5) (hl0 : l ≠ 0)
    {P : Jac p} {u z : K[X]} (hr : Reduced P u z) :
    surface l (chart l u z) ∧ Image l ((2:ℕ) • P) (dup l (chart l u z)) := by
  obtain ⟨hu,hd,hz,hdiv,rfl⟩ := hr
  rcases (show u.natDegree = 0 ∨ u.natDegree = 1 ∨ u.natDegree = 2 by omega) with e|e|e
  · have hv : u = 1 := hu.natDegree_eq_zero.mp e
    subst u
    have he : mum p 1 z = Ideal.span {1} := by simp [mum,Ideal.span_insert]
    rw [he,cls_principal,smul_zero]
    refine ⟨by simp [chart,surface,D4],1,0,(1/4 : K),⟨monic_one,by simp,Or.inl rfl,one_dvd _,?_⟩,by norm_num,?_⟩
    · rw [show mum p 1 0 = Ideal.span {1} by simp [mum,Ideal.span_insert],cls_principal]
    · ext i
      fin_cases i <;> norm_num [chart,dup,D0,D1,D2,D3]
  · have hz0 : z.natDegree = 0 := by rcases hz with rfl|hx; simp; omega
    obtain ⟨a,ha⟩ : ∃ a : K, u = X-C a := ⟨_,deg_one_form u hu e⟩
    obtain ⟨b,hb⟩ : ∃ b : K, z = C b := ⟨_,eq_C_of_natDegree_eq_zero hz0⟩
    subst u z
    exact one_image h hl hl0 a b hdiv
  · have hz1 : z.natDegree ≤ 1 := by rcases hz with rfl|hx; simp; omega
    obtain ⟨a,b,ha⟩ : ∃ a b : K, u = quad a b := ⟨_,_,deg_two_form u hu e⟩
    obtain ⟨m,n,hb⟩ : ∃ m n : K, z = lin m n := ⟨_,_,lin_form z hz1⟩
    subst u z
    exact quad_image h hl hl0 a b m n hdiv

def U (h : Target p) (P : Jac p) := (exists_red h P).choose
def V (h : Target p) (P : Jac p) := (exists_red h P).choose_spec.choose
theorem UV (h : Target p) (P : Jac p) : Reduced P (U h P) (V h P) :=
  (exists_red h P).choose_spec.choose_spec

def ht (h : Target p) (l : K) (P : Jac p) : ℝ := logHeight (chart l (U h P) (V h P))

theorem ht_eq (h : Target p) {P : Jac p} {u z : K[X]} (hr : Reduced P u z) :
    ht h l P = logHeight (chart l u z) := by
  obtain ⟨e,f⟩ := (UV h P).unique h hr
  rw [ht,e,f]

theorem ht_growth (h : Target p) (hl : p = 1+C l*X^5) (hl0 : l ≠ 0) :
    ∃ c : ℝ, ∀ P : Jac p, 4 * ht h l P - c ≤ ht h l (2 • P) := by
  obtain ⟨c,hc⟩ := growth l hl0
  refine ⟨c,fun P => ?_⟩
  obtain ⟨hs,u,z,a,hr,ha,he⟩ := image_all h hl hl0 (UV h P)
  have hh := hc _ hs
  rw [he,logHeight_smul_eq_logHeight _ ha, ← ht_eq h hr] at hh
  exact hh

end Fermat75.Descent
end
