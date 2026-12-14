import Conjectures.Goldbach.Anon16Fermat5p7.Part058
import Conjectures.Goldbach.Anon16Fermat5p7.Part059

section
namespace F57Half.Ideals
open Polynomial

theorem splitPair {R : Type*} [CommRing R] {u q s t : R}
    (h : u*q^2 = -(s*t)) (hc : IsCoprime (s+t) (u*q^2)) :
    Ideal.span {u,s} * Ideal.span {q,s}^2 = Ideal.span {s} := by
  apply le_antisymm
  · have h0 : s ∣ u*(q*q) := by
      rw [← sq, h]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    simp only [sq, Ideal.span_insert, Ideal.mul_sup, Ideal.sup_mul,
      Ideal.span_singleton_mul_span_singleton, sup_le_iff, Ideal.span_singleton_le_span_singleton]
    simp [h0, dvd_mul_of_dvd_right]
  · rw [Ideal.span_singleton_le_iff_mem]
    let I := Ideal.span {u,s}
    let J := Ideal.span {q,s}
    let P := I*J^2
    have h1 : s^3 ∈ P := by
      rw [show s^3=s*(s*s) by ring]
      unfold P
      rw [sq]
      exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.mul_mem_mul
        (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
    have h2 : u*q^2 ∈ P := by
      unfold P
      rw [sq,sq]
      exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.mul_mem_mul
        (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
    have h3 : s*(s+t)^2 ∈ P := by
      rw [show s*(s+t)^2=s^3-(2*s+t)*(u*q^2) by rw [h];ring]
      exact P.sub_mem h1 (P.mul_mem_left _ h2)
    obtain ⟨a,b,hab⟩ := hc.pow_left (m:=2)
    change s ∈ P
    rw [show s=a*(s*(s+t)^2)+(b*s)*(u*q^2) by linear_combination -s*hab]
    exact P.add_mem (P.mul_mem_left _ h3) (P.mul_mem_left _ h2)

theorem coprimeQR {r q u f : ℚ[X]} (h : r^2+u*q^2=f)
    (hc : IsCoprime f (derivative f)) : IsCoprime r q := by
  subst f
  obtain ⟨a,b,hb⟩ := hc
  simp only [map_add, derivative_pow, derivative_mul, Nat.cast_ofNat, map_ofNat] at hb
  refine ⟨a*r+b*2*derivative r, a*u*q + b*(derivative u*q + u*2*derivative q),?_⟩
  linear_combination hb

theorem modelSep : IsCoprime model (derivative model) := by
  have h : IsUnit (7*5^9 : ℚ[X]) := by
    convert (isUnit_iff_ne_zero.mpr (show (7*5^9:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
    simp only [map_mul, map_pow, map_ofNat]
  obtain ⟨a,ha⟩ := h.exists_left_inv
  refine ⟨a*7,-(a*X),?_⟩
  unfold model
  simp only [map_add, derivative_pow, derivative_mul, derivative_ofNat, derivative_X, Nat.cast_ofNat, map_ofNat]
  linear_combination ha

noncomputable def sectionY (f r : ℚ[X]) : Curve f := ⟨-r,1⟩
noncomputable def pairIdeal (f u r : ℚ[X]) : Ideal (Curve f) :=
  Ideal.span {embed f u, sectionY f r}

theorem pairCongr (f : ℚ[X]) {u r v : ℚ[X]} (h : u ∣ r-v) :
    pairIdeal f u r = pairIdeal f u v := by
  obtain ⟨w,hw⟩ := h
  have e : sectionY f r = sectionY f v + embed f u * embed f (-w) := by
    rw [← map_mul]
    change (⟨-r,1⟩ : Curve f) = (⟨-v,1⟩ : Curve f) + (⟨u*(-w),0⟩ : Curve f)
    apply QuadraticAlgebra.ext
    · change -r = -v + u * (-w)
      linear_combination -hw
    · change (1 : ℚ[X]) = 1 + 0
      rw [add_zero]
  unfold pairIdeal
  rw [e,Ideal.span_pair_add_left_mul]

theorem halvePair {f u q r v : ℚ[X]} (h : r^2 + u*q^2 = f)
    (hmod : u ∣ r-v) (hc : IsCoprime f u) (hsep : IsCoprime f (derivative f)) :
    pairIdeal f u v * (pairIdeal f q r)^2 = Ideal.span {sectionY f r} := by
  have hr : IsCoprime r u := by
    obtain ⟨a,b,hb⟩ := hc
    refine ⟨a*r, a*q^2+b,?_⟩
    rw [← h] at hb
    linear_combination hb
  have h2 : IsUnit (-2 : ℚ[X]) := by
    convert (isUnit_iff_ne_zero.mpr (show (-2:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
    rw [map_neg,map_ofNat]
  have hu : IsCoprime (-2*r) (u*q^2) :=
    (isCoprime_mul_unit_left_left h2 _ _).mpr (hr.mul_right (coprimeQR h hsep).pow_right)
  rw [← pairCongr f hmod]
  apply splitPair (t:=star (sectionY f r))
  · rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← map_pow, ← map_mul]
    change embed f (u*q^2) = -(embed f _)
    rw [← map_neg]
    apply congrArg (embed f)
    rw [QuadraticAlgebra.norm_def]
    change u*q^2 = -((-r)*(-r) + 0*(-r)*1 - f*1*1)
    linear_combination h
  · have he : sectionY f r + star (sectionY f r) = embed f (-2*r) := by
      change (⟨-r,1⟩ : Curve f) + star (⟨-r,1⟩ : Curve f) = (⟨-2*r,0⟩ : Curve f)
      rw [QuadraticAlgebra.star_mk]
      ext <;> simp; ring
    rw [he, ← map_pow, ← map_mul]
    exact hu.map (embed f)

theorem scaledHalf {x y : ℚ} (h : y^2 = 4*x^7+5^9) (hy : y ≠ 0)
    (hsq : IsSquare (AdjoinRoot.mk D7 (C (4*x) - X))) :
    ∃ r q : ℚ[X], r.eval x = y ∧ r^2+(X-C x)*q^2=model := by
  obtain ⟨r,q,_,_,hr,hn⟩ := d7PointHalf h hy hsq
  have hh := congrArg (fun p : ℚ[X] => p.comp (C 4 * X)) hn
  unfold D7 at hh
  simp only [add_comp, mul_comp, sub_comp, pow_comp, C_comp, X_comp] at hh
  have h4 : (C (4:ℚ) : ℚ[X]) = 4 := by rw [map_ofNat]
  refine ⟨C (64:ℚ)⁻¹ * r.comp (C 4 * X), C (64:ℚ)⁻¹ * 2 * q.comp (C 4*X), ?_, ?_⟩
  · simp only [eval_mul, eval_C, eval_comp, eval_X, hr]
    ring
  · have ha : C (64:ℚ)⁻¹ * (64 : ℚ[X]) = 1 := by
      rw [← map_ofNat (C : ℚ →+* ℚ[X]) 64, ← map_mul, inv_mul_cancel₀ (by norm_num : (64:ℚ) ≠ 0), map_one]
    let a : ℚ[X] := C (64:ℚ)⁻¹
    change a * 64 = 1 at ha
    simp only [map_pow, map_mul, map_ofNat] at hh
    rw [h4]
    unfold model
    change (a * _)^2 + _ * (a * 2 * _)^2 = _
    linear_combination a^2 * hh + ((64*a+1)*(4*X^7+5^9))*ha

theorem d7HalveIdeal {x y : ℚ} (h : y^2 = 4*x^7+5^9) (hy : y ≠ 0)
    (hsq : IsSquare (AdjoinRoot.mk D7 (C (4*x) - X))) :
    ∃ (J : Ideal (Curve model)) (s : Curve model), s ≠ 0 ∧
      pointIdeal model x y * J^2 = Ideal.span {s} := by
  obtain ⟨r,q,hr,hn⟩ := scaledHalf h hy hsq
  refine ⟨pairIdeal model q r, sectionY model r,?_,?_⟩
  · intro hz
    have hi := congrArg QuadraticAlgebra.im hz
    exact one_ne_zero (show (1:ℚ[X]) = 0 from hi)
  · change pairIdeal model (X-C x) (C y) * _ = _
    apply halvePair hn _ _ modelSep
    · rw [dvd_iff_isRoot]
      change (r-C y).eval x = 0
      simp [hr]
    · apply IsCoprime.symm
      apply (prime_X_sub_C x).coprime_iff_not_dvd.mpr
      intro he
      have hx : model.eval x = 0 := dvd_iff_isRoot.mp he
      exact pow_ne_zero _ hy (h.trans (by simpa [model] using hx))
end F57Half.Ideals
end

section
namespace F57Half.Ideals
variable {R : Type*} [CommRing R]

theorem squareOfCoprime {H K Q : Ideal R} (hc : H ⊔ K = ⊤) (hp : H*K = Q^2) :
    (H ⊔ Q)^2 = H := by
  apply le_antisymm
  · rw [sq, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right)
      (sup_le Ideal.mul_le_left (by rw [← sq,← hp]; exact Ideal.mul_le_left))
  · calc
      H = H*(H ⊔ K) := by rw [hc,Ideal.mul_top]
      _ = H*H ⊔ Q^2 := by rw [Ideal.mul_sup,hp]
      _ ≤ (H ⊔ Q)^2 := by
        rw [sq,sq,Ideal.mul_sup,Ideal.sup_mul,Ideal.sup_mul]
        exact sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_right)

theorem quadSpan {u l t g a : R} (hc : IsCoprime u (l+t)) :
    Ideal.span {u*a,t*a,l*a,g*a} = Ideal.span {a} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> exact dvd_mul_left _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    let P := Ideal.span {u*a,t*a,l*a,g*a}
    change a ∈ P
    obtain ⟨c,d,he⟩ := hc
    have h1 : u*a ∈ P := Ideal.subset_span (by simp)
    have h2 : l*a ∈ P := Ideal.subset_span (by simp)
    have h3 : t*a ∈ P := Ideal.subset_span (by simp)
    rw [show a=c*(u*a)+d*(l*a+t*a) by linear_combination -a*he]
    exact P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ (P.add_mem h2 h3))

def aux (u g m w l t : R) : Ideal R := Ideal.span {m*l-u*w,m*g-w*t}

theorem auxLeft {u g l t : R} (h : l*t = u*g) (hc : IsCoprime u (l+t)) (m w : R) :
    Ideal.span {u,l} * aux u g m w l t = Ideal.span {m*l-u*w} := by
  unfold aux
  rw [Ideal.span_pair_mul_span_pair,
    show u*(m*g-w*t)=t*(m*l-u*w) by linear_combination -m*h,
    show l*(m*g-w*t)=g*(m*l-u*w) by linear_combination -w*h]
  exact quadSpan hc

theorem auxNorm {u g l t m w q : R} (h : l*t=u*g) (hc : IsCoprime u (l+t))
    (hn : g*m^2-(l+t)*m*w+u*w^2 = q^2) :
    aux u g m w l t * aux u g m w t l = Ideal.span {q}^2 := by
  unfold aux
  rw [Ideal.span_pair_mul_span_pair,Ideal.span_singleton_pow,← hn]
  let n := g*m^2-(l+t)*m*w+u*w^2
  rw [show (m*l-u*w)*(m*t-u*w)=u*n by unfold n;linear_combination m^2*h,
    show (m*l-u*w)*(m*g-w*l)=l*n by unfold n;linear_combination m*w*h,
    show (m*g-w*t)*(m*t-u*w)=t*n by unfold n;linear_combination m*w*h,
    show (m*g-w*t)*(m*g-w*l)=g*n by unfold n;linear_combination w^2*h]
  exact quadSpan (l:=t) (t:=l) (by rw [add_comm t];exact hc)

end F57Half.Ideals
end

section
namespace F57Half.Ideals
open Polynomial

theorem vanishesTwice {f u r m q : ℚ[X]} {P : Ideal ℚ[X]}
    (hsep : IsCoprime f (derivative f)) (hn : r^2-u*q^2=f*m^2)
    (hr : r ∈ P) (hq : q ∈ P) (hm : f*m ∈ P) : m^2 ∈ P := by
  have hd := congrArg derivative hn
  simp only [map_sub, derivative_mul, derivative_pow,Nat.cast_ofNat,map_ofNat] at hd
  have h2 : derivative f * m^2 ∈ P := by
    rw [show derivative f*m^2 = (2*derivative r)*r -
        (derivative u*q+2*u*derivative q)*q - (2*derivative m)*(f*m)
      by linear_combination -hd]
    exact P.sub_mem (P.sub_mem (P.mul_mem_left _ hr) (P.mul_mem_left _ hq)) (P.mul_mem_left _ hm)
  obtain ⟨a,b,he⟩ := hsep
  rw [show m^2=(a*m)*(f*m)+b*(derivative f*m^2) by linear_combination -(m^2)*he]
  exact P.add_mem (P.mul_mem_left _ hm) (P.mul_mem_left _ h2)

theorem traceTop {f u v g m w q : ℚ[X]} (P : Ideal ℚ[X])
    (hf : f=v^2-u*g) (hsep : IsCoprime f (derivative f))
    (hp : IsCoprime m w) (hn : g*m^2+2*v*m*w+u*w^2=q^2)
    (hr : m*v+u*w ∈ P) (hk : m*g+v*w ∈ P) (hq : q^2 ∈ P) : P = ⊤ := by
  have hq' : q ∈ P.radical := ⟨2,hq⟩
  have hm : m ∈ P.radical := by
    apply Ideal.mem_radical_of_pow_mem (m:=2)
    apply vanishesTwice (u:=u) hsep _ (Ideal.le_radical hr) hq'
    · rw [show f*m = v*(m*v+u*w)-u*(m*g+v*w) by rw [hf];ring]
      exact Ideal.le_radical (P.sub_mem (P.mul_mem_left _ hr) (P.mul_mem_left _ hk))
    · rw [hf]; linear_combination u*hn
  have hw : w ∈ P.radical := by
    apply Ideal.mem_radical_of_pow_mem (m:=2)
    apply vanishesTwice (u:=g) hsep _ (Ideal.le_radical hk) hq'
    · rw [show f*w = v*(m*g+v*w)-g*(m*v+u*w) by rw [hf];ring]
      exact Ideal.le_radical (P.sub_mem (P.mul_mem_left _ hk) (P.mul_mem_left _ hr))
    · rw [hf]; linear_combination g*hn
  obtain ⟨a,b,h⟩ := hp
  rw [← Ideal.radical_eq_top,Ideal.eq_top_iff_one]
  exact h ▸ P.radical.add_mem (P.radical.mul_mem_left a hm) (P.radical.mul_mem_left b hw)

theorem traceAux {R : Type*} [CommRing R] (φ : ℚ[X] →+* R)
    {f u v g m w q : ℚ[X]} {l t : R} (hf : f=v^2-u*g)
    (hsep : IsCoprime f (derivative f)) (hp : IsCoprime m w)
    (hn : g*m^2+2*v*m*w+u*w^2=q^2)
    (hlt : l+t=φ (-2*v))
    (ha : aux (φ u) (φ g) (φ m) (φ w) l t * aux (φ u) (φ g) (φ m) (φ w) t l =
        Ideal.span {φ q}^2) :
    aux (φ u) (φ g) (φ m) (φ w) l t ⊔ aux (φ u) (φ g) (φ m) (φ w) t l = ⊤ := by
  let H := aux (φ u) (φ g) (φ m) (φ w) l t
  let K := aux (φ u) (φ g) (φ m) (φ w) t l
  let P := (H ⊔ K).comap φ
  have h2 : IsUnit (2:ℚ[X]) := by
    convert (isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
    rw [map_ofNat]
  obtain ⟨b,hb⟩ := h2.exists_left_inv
  have hr : m*v+u*w ∈ P := by
    have h1 : φ m*l-φ u*φ w ∈ H := Ideal.subset_span (by simp)
    have h3 : φ m*t-φ u*φ w ∈ K := Ideal.subset_span (by simp)
    have h4 : -(2*(m*v+u*w)) ∈ P := by
      change φ _ ∈ H ⊔ K
      rw [show φ (-(2*(m*v+u*w))) = (φ m*l-φ u*φ w)+(φ m*t-φ u*φ w) by
        simp only [map_mul,map_add,map_neg,map_ofNat] at hlt ⊢
        linear_combination -(φ m)*hlt]
      exact Submodule.mem_sup.mpr ⟨_,h1,_,h3,rfl⟩
    have h5 := P.mul_mem_left b (P.neg_mem h4)
    rwa [neg_neg,← mul_assoc,hb,one_mul] at h5
  have hk : m*g+v*w ∈ P := by
    have h1 : φ m*φ g-φ w*t ∈ H := Ideal.subset_span (by simp)
    have h3 : φ m*φ g-φ w*l ∈ K := Ideal.subset_span (by simp)
    have h4 : 2*(m*g+v*w) ∈ P := by
      change φ _ ∈ H ⊔ K
      rw [show φ (2*(m*g+v*w)) = (φ m*φ g-φ w*t)+(φ m*φ g-φ w*l) by
        simp only [map_mul,map_add,map_neg,map_ofNat] at hlt ⊢
        linear_combination (φ w)*hlt]
      exact Submodule.mem_sup.mpr ⟨_,h1,_,h3,rfl⟩
    have h5 := P.mul_mem_left b h4
    rwa [← mul_assoc,hb,one_mul] at h5
  have hq : q^2 ∈ P := by
    change φ (q^2) ∈ H ⊔ K
    rw [map_pow,← Ideal.span_singleton_le_iff_mem,← Ideal.span_singleton_pow, ← ha]
    exact Ideal.mul_le_left.trans le_sup_left
  have htop := traceTop P hf hsep hp hn hr hk hq
  have h1 := (Ideal.eq_top_iff_one P).mp htop
  change φ 1 ∈ H ⊔ K at h1
  rw [map_one] at h1
  exact (Ideal.eq_top_iff_one _).mpr h1
end F57Half.Ideals
end

section
namespace F57Half.Ideals
open Polynomial

theorem primitiveHalf {u v g m w q : ℚ[X]} (hq : q ≠ 0)
    (hn : g*m^2 + 2*v*m*w + u*w^2 = q^2) :
    ∃ a b c : ℚ[X], c ≠ 0 ∧ IsCoprime a b ∧ g*a^2+2*v*a*b+u*b^2=c^2 := by
  let d := GCDMonoid.gcd m w
  have hm : d ∣ m := gcd_dvd_left _ _
  have hw : d ∣ w := gcd_dvd_right _ _
  have hd : d ∣ q := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← hn]
    obtain ⟨a,ha⟩ := hm
    obtain ⟨b,hb⟩ := hw
    rw [ha,hb]
    exact ⟨g*a^2 + 2*v*a*b + u*b^2,by ring⟩
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hq hd
  obtain ⟨c,hc⟩ := hd
  have hc0 : c ≠ 0 := by intro e; exact hq (by rw [hc,e,mul_zero])
  refine ⟨m/d,w/d,c,hc0,isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hd0,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hd0)
  calc
    _ = g*(d*(m/d))^2 + 2*v*(d*(m/d))*(d*(w/d)) + u*(d*(w/d))^2 := by ring
    _ = _ := by rw [EuclideanDomain.mul_div_cancel' hd0 hm, EuclideanDomain.mul_div_cancel' hd0 hw,
        hn,hc,mul_pow]

theorem primitiveForm {f u v : ℚ[X]} (hu : u ≠ 0) (hd : u ∣ f-v^2)
    {r m q : ℚ[X]} (hq : q ≠ 0) (hr : u ∣ r-v*m) (hn : r^2-u*q^2=f*m^2) :
    ∃ g m w q : ℚ[X], f=v^2-u*g ∧ q ≠ 0 ∧ IsCoprime m w ∧ g*m^2+2*v*m*w+u*w^2=q^2 := by
  obtain ⟨g,hg⟩ := (dvd_sub_comm.mp hd)
  have hf : f=v^2-u*g := by linear_combination -hg
  obtain ⟨w,hw⟩ := hr
  have he : r = v*m+u*w := by linear_combination hw
  rw [he,hf] at hn
  have hh : g*m^2+2*v*m*w+u*w^2=q^2 := by
    apply mul_left_cancel₀ hu
    linear_combination hn
  obtain ⟨a,b,c,hc,hcop,heq⟩ := primitiveHalf hq hh
  exact ⟨g,a,b,c,hf,hc,hcop,heq⟩

theorem halvePrimitive {f u v g m w q : ℚ[X]}
    (hu : u ≠ 0) (hcop : IsCoprime f u) (hsep : IsCoprime f (derivative f))
    (hf : f=v^2-u*g) (hq : q ≠ 0) (hp : IsCoprime m w) (hn : g*m^2+2*v*m*w+u*w^2=q^2) :
    ∃ (J : Ideal (Curve f)) (s : Curve f), s ≠ 0 ∧ pairIdeal f u v * J^2 = Ideal.span {s} := by
  let φ := embed f
  let l := sectionY f v
  let t := star l
  have hsum : l+t = φ (-2*v) := by
    change (⟨-v,1⟩ : Curve f) + star (⟨-v,1⟩ : Curve f) = (⟨-2*v,0⟩ : Curve f)
    rw [QuadraticAlgebra.star_mk]
    ext <;> simp;ring
  have hprod : l*t = φ u * φ g := by
    change l*star l = _
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,← map_mul]
    apply congrArg φ
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v) + 0*(-v)*1 - f*1*1 = u*g
    rw [hf];ring
  have hc : IsCoprime (φ u) (l+t) := by
    rw [hsum]
    apply IsCoprime.map
    have h2 : IsUnit (-2:ℚ[X]) := by
      convert (isUnit_iff_ne_zero.mpr (show (-2:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
      rw [map_neg,map_ofNat]
    apply IsCoprime.symm
    apply (isCoprime_mul_unit_left_left h2 _ _).mpr
    obtain ⟨a,b,he⟩ := hcop
    rw [hf] at he
    exact ⟨a*v,b-a*g,by linear_combination he⟩
  have hn' : φ g * φ m^2-(l+t)*φ m*φ w+φ u*φ w^2=φ q^2 := by
    rw [hsum]
    have hh := congrArg φ hn
    simp only [map_add,map_neg,map_mul,map_pow,map_ofNat] at hh ⊢
    linear_combination hh
  have he := auxNorm hprod hc hn'
  have ht := traceAux φ hf hsep hp hn hsum he
  have hs := squareOfCoprime ht he
  refine ⟨_,_,?_,hs ▸ auxLeft hprod hc (φ m) (φ w)⟩
  intro hz
  have hN : (φ m*l-φ u*φ w)*(φ m*t-φ u*φ w)=φ (u*q^2) := by
    rw [map_mul,map_pow,← hn']
    linear_combination (φ m)^2*hprod
  rw [hz,zero_mul] at hN
  have ho := congrArg QuadraticAlgebra.re hN
  exact mul_ne_zero hu (pow_ne_zero _ hq) (show 0=u*q^2 from ho).symm


theorem halveSmall {f u v : ℚ[X]} (hf : f.Monic) (hd : f.natDegree = 7)
    (hsep : IsCoprime f (derivative f)) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree) (hi : u.natDegree ≤ 3)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f ((-1)^u.natDegree*u))) :
    ∃ (J : Ideal (Curve f)) (s : Curve f), s ≠ 0 ∧ pairIdeal f u v * J^2 = Ideal.span {s} := by
  rcases Nat.even_or_odd u.natDegree with he|ho
  · rw [he.neg_one_pow,one_mul] at hsq
    obtain ⟨D⟩ := halfFromSquare hf hd hu lo hi (dvd_refl u) rfl hcop hp hsq
    obtain ⟨g,m,w,q,hform,hq,hprim,hn⟩ := primitiveForm hu.ne_zero hp D.hq D.hpoint D.hnorm
    exact halvePrimitive hu.ne_zero hcop hsep hform hq hprim hn
  · rw [ho.neg_one_pow,neg_one_mul] at hsq
    obtain ⟨D⟩ := halfFromSquare hf hd hu lo hi (dvd_neg.mpr (dvd_refl u))
      (natDegree_neg _) hcop hp hsq
    have hu' := neg_ne_zero.mpr hu.ne_zero
    obtain ⟨g,m,w,q,hform,hq,hprim,hn⟩ := primitiveForm hu' (neg_dvd.mpr hp)
      D.hq (neg_dvd.mpr D.hpoint) D.hnorm
    have hc : IsCoprime f (-u) := by
      obtain ⟨a,b,h⟩ := hcop
      exact ⟨a,-b, by rw [neg_mul_neg,h]⟩
    have hh := halvePrimitive hu' hc hsep hform hq hprim hn
    unfold pairIdeal at hh ⊢
    rw [map_neg,Ideal.span_insert_neg] at hh
    exact hh

end F57Half.Ideals
end
