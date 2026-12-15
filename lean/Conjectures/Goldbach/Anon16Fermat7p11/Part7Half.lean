import Conjectures.Goldbach.Anon16Fermat7p11.Part5Presentation

/- Adapted from bangbangcow, Anon16Fermat5p11.Parts 003, 109 and 114
(55c73d3df). The interpolation works with a nonmonic curve polynomial.
The base field here is the cubic field of the seventh-power descent. -/
noncomputable section
namespace F711.D0
open Polynomial
abbrev Curve := Coord
abbrev embed := Descent.base
def sectionY (f v : K[X]) : Curve f := ⟨-v,1⟩
def pairIdeal (f u v : K[X]) : Ideal (Curve f) :=
  Ideal.span {embed f u,sectionY f v}

open Submodule.IsPrincipal


def imIdeal {f : K[X]} (I : Ideal (Curve f)) : Ideal K[X] := by
  refine { carrier := {b | ∃ z ∈ I, z.im = b}, zero_mem' := ⟨0,I.zero_mem,rfl⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,I.add_mem hz hw,rfl⟩
  · rintro a b ⟨z,hz,rfl⟩
    refine ⟨embed f a*z,I.mul_mem_left _ hz,?_⟩
    change a*z.im+0*z.re+0*0*z.im=a*z.im
    ring

theorem spanPairHNF {f : K[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (a b : K[X]) (z : Curve f), b ≠ 0 ∧ z.im = b ∧ b ∣ a ∧ b ∣ z.re ∧
      (∀ t, embed f t ∈ I ↔ a ∣ t) ∧ I = Ideal.span {embed f a,z} := by
  let a := generator (I.comap (embed f))
  let b := generator (imIdeal I)
  have ha : ∀ t, embed f t ∈ I ↔ a ∣ t :=
    fun _ => mem_iff_generator_dvd (I.comap (embed f))
  have hb : ∀ z ∈ I, b ∣ z.im :=
    fun z hz => (mem_iff_generator_dvd (imIdeal I)).mp ⟨z,hz,rfl⟩
  have hb' : ∀ z ∈ I, b ∣ z.re := by
    intro z hz
    have hh := hb _ (I.mul_mem_left (⟨0,1⟩ : Curve f) hz)
    change b ∣ 0*z.im+1*z.re+0*1*z.im at hh
    simpa using hh
  have h0 : b ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    apply QuadraticAlgebra.ext
    · exact zero_dvd_iff.mp ((congrArg (fun q : K[X] => q ∣ z.re) e).mp (hb' z hz))
    · exact zero_dvd_iff.mp ((congrArg (fun q : K[X] => q ∣ z.im) e).mp (hb z hz))
  obtain ⟨z,hz,hz'⟩ := (show ∃ z ∈ I, z.im = b from generator_mem (imIdeal I))
  have ha' := (ha a).mpr (dvd_refl _)
  refine ⟨a,b,z,h0,hz',hb' _ ha',hb' z hz,ha,?_⟩
  apply le_antisymm
  · intro t ht
    obtain ⟨c,hc⟩ := hb t ht
    let w := t - embed f c * z
    have hw : w ∈ I := I.sub_mem ht (I.mul_mem_left _ hz)
    have he : embed f w.re = w := by
      apply QuadraticAlgebra.ext
      · rfl
      · change 0=t.im-(c*z.im+0*z.re+0*0*z.im)
        rw [hc,hz'];ring
    have hw' := (ha w.re).mp (he.symm ▸ hw)
    obtain ⟨d,hd⟩ := hw'
    rw [hd,map_mul] at he
    exact Ideal.mem_span_pair.mpr ⟨embed f d,embed f c,by rw [mul_comm,he];unfold w;ring⟩
  · rw [Ideal.span_le]
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact ha'
    · exact hz

theorem normalPair {f : K[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ b u v : K[X], b ≠ 0 ∧ u ∣ f-v^2 ∧
      I = Ideal.span {embed f b} * pairIdeal f u v := by
  obtain ⟨a,b,z,hb,hz,⟨u,hu⟩,⟨w,hw⟩,ha,hI⟩ := spanPairHNF I hi
  let v := -w
  have he : z = embed f b * sectionY f v := by
    apply QuadraticAlgebra.ext
    · change z.re=b*(-v)+f*0*1
      rw [hw];unfold v;ring
    · change z.im=b*1+0*(-v)+0*0*1
      rw [hz];ring
  refine ⟨b,u,v,hb,?_,?_⟩
  · have hl : (sectionY f v)*star (sectionY f v)=embed f (v^2-f) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      apply congrArg (embed f)
      rw [QuadraticAlgebra.norm_def]
      change (-v)*(-v)+0*(-v)*1-f*1*1=v^2-f
      ring
    have hz' : z ∈ I := by rw [hI]; exact Ideal.subset_span (by simp)
    have hh := I.mul_mem_right (star (sectionY f v)) hz'
    rw [he,mul_assoc,hl,← map_mul] at hh
    have hd := (ha _).mp hh
    rw [hu] at hd
    exact dvd_sub_comm.mp ((mul_dvd_mul_iff_left hb).mp hd)
  · rw [hI,he,hu,map_mul]
    unfold pairIdeal
    rw [Ideal.span_insert,Ideal.span_insert (embed f u),Ideal.mul_sup,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]


theorem notFSquare {f : K[X]} (hd : f.natDegree=11) (v : K[X]) : f-v^2 ≠ 0 := by
  intro e
  have hh := congrArg natDegree (sub_eq_zero.mp e)
  rw [hd,natDegree_pow] at hh
  omega


namespace CInterp
private theorem small {n : ℕ} (hn : 0 < n) (g : degreeLT K n) :
    (g.val).natDegree < n := by
  by_cases h : g.val = 0
  · simpa [h] using hn
  exact (natDegree_lt_iff_degree_lt h).2 (mem_degreeLT.mp g.property)

private theorem ltFin (n : ℕ) :
    Module.finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private theorem aqFin (f : K[X]) : Module.finrank K (AdjoinRoot f) = f.natDegree :=
  finrank_quotient_span_eq_natDegree (f := f)

theorem interpolate {f u : K[X]} (hf : f ≠ 0) (hu : u.Monic) (s v : K[X])
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlt : f.natDegree + u.natDegree < a + (b + c)) :
    ∃ r q m : K[X], r.natDegree < a ∧ q.natDegree < b ∧ m.natDegree < c ∧
      f ∣ r - s * q ∧ u ∣ r - v * m ∧ ¬(r = 0 ∧ q = 0 ∧ m = 0) := by
  let _ := (AdjoinRoot.powerBasis hf).finite
  let _ := hu.finite_adjoinRoot
  let _ := FiniteDimensional.of_injective (degreeLTEquiv K a).toLinearMap
    (degreeLTEquiv K a).injective
  let _ := FiniteDimensional.of_injective (degreeLTEquiv K b).toLinearMap
    (degreeLTEquiv K b).injective
  let _ := FiniteDimensional.of_injective (degreeLTEquiv K c).toLinearMap
    (degreeLTEquiv K c).injective
  let L : (degreeLT K a × degreeLT K b × degreeLT K c) →ₗ[K]
      (AdjoinRoot f × AdjoinRoot u) :=
    { toFun := fun z => (AdjoinRoot.mkₐ f (z.1.val - s * z.2.1.val),
                         AdjoinRoot.mkₐ u (z.1.val - v * z.2.2.val))
      map_add' := by
        intro x y
        ext <;> simp [mul_add] <;> ring
      map_smul' := by
        intro t x
        ext <;> simp [← smul_sub] }
  have hn : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod, aqFin, ltFin]
    exact hlt
  obtain ⟨⟨r,q,m⟩,hk,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hz := LinearMap.mem_ker.mp hk
  refine ⟨r.val,q.val,m.val,small ha r,small hb q,small hc m,
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.fst hz),
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.snd hz), ?_⟩
  rintro ⟨hr,hq,hm⟩
  exact hne (Prod.ext (Subtype.ext hr) (Prod.ext (Subtype.ext hq) (Subtype.ext hm)))








structure HalfData (f u v w : K[X]) where
  r : K[X]
  q : K[X]
  m : K[X]
  hq : q ≠ 0
  hrdeg : r.natDegree < (10 + u.natDegree)/2 + 1
  hqdeg : q.natDegree < 6
  hmdeg : m.natDegree < (u.natDegree-1)/2 + 1
  hpoint : u ∣ r - v*m
  hnorm : r^2 - w*q^2 = f*m^2

theorem halfFromSquare {f u v w : K[X]}
    (hf : f ≠ 0) (hd : f.natDegree = 11) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree)
    (hw : u ∣ w) (hwdeg : w.natDegree = u.natDegree)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f w)) :
    Nonempty (HalfData f u v w) := by
  obtain ⟨z,hz⟩ := hsq
  obtain ⟨s,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r,q,m,hr,hq,hm,hs,hv,hne⟩ :=
    interpolate hf hu s v ((10+u.natDegree)/2 + 1) 6 ((u.natDegree-1)/2 + 1)
      (by omega) (by decide) (by omega) (by omega)
  have hdv : f*u ∣ r^2 - w*q^2 - f*m^2 := by
    apply hcop.mul_dvd
    · rw [← AdjoinRoot.mk_eq_zero]
      have hh := AdjoinRoot.mk_eq_mk.mpr hs
      simp only [map_sub, map_pow, hh, map_mul, hz, AdjoinRoot.mk_self]
      ring
    · rw [← AdjoinRoot.mk_eq_zero]
      have hh := AdjoinRoot.mk_eq_mk.mpr hv
      have hh' := AdjoinRoot.mk_eq_mk.mpr hp
      simp only [map_sub, map_pow, hh, map_mul, AdjoinRoot.mk_eq_zero.mpr hw, hh']
      ring
  have hn : r^2 - w*q^2 = f*m^2 := by
    by_contra hz'
    have hbig := natDegree_le_of_dvd hdv (sub_ne_zero.mpr hz')
    rw [natDegree_mul hf hu.ne_zero, hd] at hbig
    have hh1 := natDegree_sub_le (r^2 - w*q^2) (f*m^2)
    have hh2 := natDegree_sub_le (r^2) (w*q^2)
    have hh3 := natDegree_mul_le (p := w) (q := q^2)
    have hh4 := natDegree_mul_le (p := f) (q := m^2)
    rw [natDegree_pow] at hh2
    rw [natDegree_pow, hwdeg] at hh3
    rw [natDegree_pow, hd] at hh4
    omega
  have hq0 : q ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hn
    by_cases hm0 : m = 0
    · rw [hm0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hn
      exact hne ⟨by by_contra hh; exact pow_ne_zero 2 hh hn, he, hm0⟩
    have ht := congrArg natDegree hn
    rw [natDegree_pow, natDegree_mul hf (pow_ne_zero _ hm0), hd, natDegree_pow] at ht
    omega
  exact ⟨⟨r,q,m,hq0,hr,hq,hm,hv,hn⟩⟩



end CInterp

variable {R : Type*} [CommRing R]

theorem squareOfCoprime {H B Q : Ideal R} (hc : H ⊔ B = ⊤) (hp : H*B = Q^2) :
    (H ⊔ Q)^2 = H := by
  apply le_antisymm
  · rw [sq, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right)
      (sup_le Ideal.mul_le_left (by rw [← sq,← hp]; exact Ideal.mul_le_left))
  · calc
      H = H*(H ⊔ B) := by rw [hc,Ideal.mul_top]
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






theorem vanishesTwice {f u r m q : K[X]} {P : Ideal K[X]}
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

theorem traceTop {f u v g m w q : K[X]} (P : Ideal K[X])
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

theorem traceAux {R : Type*} [CommRing R] (φ : K[X] →+* R)
    {f u v g m w q : K[X]} {l t : R} (hf : f=v^2-u*g)
    (hsep : IsCoprime f (derivative f)) (hp : IsCoprime m w)
    (hn : g*m^2+2*v*m*w+u*w^2=q^2)
    (hlt : l+t=φ (-2*v))
    (ha : aux (φ u) (φ g) (φ m) (φ w) l t * aux (φ u) (φ g) (φ m) (φ w) t l =
        Ideal.span {φ q}^2) :
    aux (φ u) (φ g) (φ m) (φ w) l t ⊔ aux (φ u) (φ g) (φ m) (φ w) t l = ⊤ := by
  let H := aux (φ u) (φ g) (φ m) (φ w) l t
  let B := aux (φ u) (φ g) (φ m) (φ w) t l
  let P := (H ⊔ B).comap φ
  have h2 : IsUnit (2:K[X]) := by
    convert (isUnit_iff_ne_zero.mpr (show (2:K) ≠ 0 by norm_num)).map (C : K →+* K[X]) using 1
    rw [map_ofNat]
  obtain ⟨b,hb⟩ := h2.exists_left_inv
  have hr : m*v+u*w ∈ P := by
    have h1 : φ m*l-φ u*φ w ∈ H := Ideal.subset_span (by simp)
    have h3 : φ m*t-φ u*φ w ∈ B := Ideal.subset_span (by simp)
    have h4 : -(2*(m*v+u*w)) ∈ P := by
      change φ _ ∈ H ⊔ B
      rw [show φ (-(2*(m*v+u*w))) = (φ m*l-φ u*φ w)+(φ m*t-φ u*φ w) by
        simp only [map_mul,map_add,map_neg,map_ofNat] at hlt ⊢
        linear_combination -(φ m)*hlt]
      exact Submodule.mem_sup.mpr ⟨_,h1,_,h3,rfl⟩
    have h5 := P.mul_mem_left b (P.neg_mem h4)
    rwa [neg_neg,← mul_assoc,hb,one_mul] at h5
  have hk : m*g+v*w ∈ P := by
    have h1 : φ m*φ g-φ w*t ∈ H := Ideal.subset_span (by simp)
    have h3 : φ m*φ g-φ w*l ∈ B := Ideal.subset_span (by simp)
    have h4 : 2*(m*g+v*w) ∈ P := by
      change φ _ ∈ H ⊔ B
      rw [show φ (2*(m*g+v*w)) = (φ m*φ g-φ w*t)+(φ m*φ g-φ w*l) by
        simp only [map_mul,map_add,map_neg,map_ofNat] at hlt ⊢
        linear_combination (φ w)*hlt]
      exact Submodule.mem_sup.mpr ⟨_,h1,_,h3,rfl⟩
    have h5 := P.mul_mem_left b h4
    rwa [← mul_assoc,hb,one_mul] at h5
  have hq : q^2 ∈ P := by
    change φ (q^2) ∈ H ⊔ B
    rw [map_pow,← Ideal.span_singleton_le_iff_mem,← Ideal.span_singleton_pow, ← ha]
    exact Ideal.mul_le_left.trans le_sup_left
  have htop := traceTop P hf hsep hp hn hr hk hq
  have h1 := (Ideal.eq_top_iff_one P).mp htop
  change φ 1 ∈ H ⊔ B at h1
  rw [map_one] at h1
  exact (Ideal.eq_top_iff_one _).mpr h1





theorem primitiveHalf {u v g m w q : K[X]} (hq : q ≠ 0)
    (hn : g*m^2 + 2*v*m*w + u*w^2 = q^2) :
    ∃ a b c : K[X], c ≠ 0 ∧ IsCoprime a b ∧ g*a^2+2*v*a*b+u*b^2=c^2 := by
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

theorem primitiveForm {f u v : K[X]} (hu : u ≠ 0) (hd : u ∣ f-v^2)
    {r m q : K[X]} (hq : q ≠ 0) (hr : u ∣ r-v*m) (hn : r^2-u*q^2=f*m^2) :
    ∃ g m w q : K[X], f=v^2-u*g ∧ q ≠ 0 ∧ IsCoprime m w ∧ g*m^2+2*v*m*w+u*w^2=q^2 := by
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

theorem halvePrimitive {f u v g m w q : K[X]}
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
    have h2 : IsUnit (-2:K[X]) := by
      convert (isUnit_iff_ne_zero.mpr (show (-2:K) ≠ 0 by norm_num)).map (C : K →+* K[X]) using 1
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


theorem halveSmall {f u v : K[X]} (hf : f ≠ 0) (hd : f.natDegree = 11)
    (hsep : IsCoprime f (derivative f)) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f ((-1)^u.natDegree*u))) :
    ∃ (J : Ideal (Curve f)) (s : Curve f), s ≠ 0 ∧ pairIdeal f u v * J^2 = Ideal.span {s} := by
  rcases Nat.even_or_odd u.natDegree with he|ho
  · rw [he.neg_one_pow,one_mul] at hsq
    obtain ⟨D⟩ := CInterp.halfFromSquare hf hd hu lo (dvd_refl u) rfl hcop hp hsq
    obtain ⟨g,m,w,q,hform,hq,hprim,hn⟩ := primitiveForm hu.ne_zero hp D.hq D.hpoint D.hnorm
    exact halvePrimitive hu.ne_zero hcop hsep hform hq hprim hn
  · rw [ho.neg_one_pow,neg_one_mul] at hsq
    obtain ⟨D⟩ := CInterp.halfFromSquare hf hd hu lo (dvd_neg.mpr (dvd_refl u))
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



end F711.D0
end
