import Conjectures.Goldbach.FctCube8.P02
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Conjectures.Goldbach.FctCube8.P01
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Order
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.Northcott
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/- C5MapsKernel -/
section Bundled_C5MapsKernel

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine FctCube8.C5.IsogenyAlgebra
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {a b c d t : K}

def origin (a b : K) [(curve a b).IsElliptic] : (curve a b).Point :=
  .some 0 0 (equation_iff_nonsingular.mp (eqn.mpr (by simp)))

omit [CharZero K] [DecidableEq K] in
theorem origin_ne_zero [(curve a b).IsElliptic] :
    origin a b ≠ 0 := Point.some_ne_zero _

theorem maps_kernel_iff [(curve a b).IsElliptic]
    (f : (curve a b).Point →+ (curve c d).Point)
    (hf : ∀ P, Maps t P (f P)) (P : (curve a b).Point) :
    f P=0 ↔ P=0 ∨ P=origin a b := by
  constructor
  · intro he
    have h := hf P
    rw [he] at h
    cases P with
    | zero => exact Or.inl rfl
    | some x y hxy =>
      have hx : x=0 := h
      have hy : y=0 := by simpa [hx] using eqn.mp hxy.1
      right
      rw [origin, Point.some.injEq]
      exact ⟨hx,hy⟩
  · rintro (rfl|rfl)
    · exact f.map_zero
    · have h := hf (origin a b)
      cases e : f (origin a b) with
      | zero => rfl
      | some X Y hXY =>
        rw [e] at h
        change (0:K)≠0 ∧ _ at h
        exact (h.1 rfl).elim

theorem card_maps_ker [(curve a b).IsElliptic]
    (f : (curve a b).Point →+ (curve c d).Point)
    (hf : ∀ P, Maps t P (f P)) : Nat.card f.ker=2 := by
  let F : Bool → f.ker := fun z =>
    if z then ⟨origin a b, (maps_kernel_iff f hf _).mpr (Or.inr rfl)⟩
    else ⟨0,f.map_zero⟩
  have hinj : Function.Injective F := by
    intro x y he
    cases x <;> cases y <;> try rfl
    · exact ((origin_ne_zero (a:=a) (b:=b)) (congrArg Subtype.val he).symm).elim
    · exact ((origin_ne_zero (a:=a) (b:=b)) (congrArg Subtype.val he)).elim
  have hsurj : Function.Surjective F := by
    rintro ⟨P,hP⟩
    rcases (maps_kernel_iff f hf P).mp hP with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective F ⟨hinj,hsurj⟩)).symm.trans (by rw [Nat.card_eq_fintype_card]; rfl)

theorem range_inf_ker_eq_bot [(curve c d).IsElliptic]
    (no_quad : ∀ x : K, x^2+a*x+b≠0)
    (f : (curve a b).Point →+ (curve c d).Point)
    (g : (curve c d).Point →+ (curve a b).Point)
    {s : K} (hf : ∀ P, Maps t P (f P)) (hg : ∀ P, Maps s P (g P)) :
    f.range ⊓ g.ker=⊥ := by
  apply le_antisymm _ bot_le
  rintro Q ⟨⟨P,rfl⟩,h⟩
  rw [AddSubgroup.mem_bot]
  change g (f P)=0 at h
  rcases (maps_kernel_iff g hg _).mp h with h|h
  · exact h
  · have hF := hf P
    rw [h] at hF
    cases P with
    | zero =>
      exact ((origin_ne_zero (a:=c) (b:=d)) hF).elim
    | some x y hxy =>
      have hF' : x≠0 ∧ 0*t^2=x+a+b/x ∧ 0*t^3=y*(1-b/x^2) := hF
      have hx := hF'.1
      have hz := hF'.2.1
      rw [zero_mul] at hz
      have hzz := congrArg (fun q : K => q*x) hz
      rw [zero_mul,add_mul,add_mul,div_mul_cancel₀ _ hx] at hzz
      apply (no_quad x _).elim
      linear_combination -hzz

end FctCube8.Kummer

end
end Bundled_C5MapsKernel

/- C5MapsDouble -/
section Bundled_C5MapsDouble

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine FctCube8.C5.IsogenyAlgebra
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {a b : K}

theorem Maps.comp_double {P R : (curve a b).Point}
    {Q : (curve (-2*a) (a^2-4*b)).Point}
    (hP : Maps (1:K) P Q) (hQ : Maps (2:K) Q R) : R=P+P := by
  cases P with
  | zero =>
    have h : Q=0 := hP
    subst Q
    have h : R=0 := hQ
    simpa [← Point.zero_def] using h
  | some x y hPxy =>
    have he := eqn.mp hPxy.1
    have hneg : (curve a b).negY x y = -y := by simp [curve,negY]
    cases Q with
    | zero =>
      have hx : x=0 := hP
      have hy : y=0 := by simpa [hx] using he
      have h : R=0 := hQ
      rw [h,Point.add_self_of_Y_eq (show y=(curve a b).negY x y by rw [hneg,hy,neg_zero])]
    | some X Y hQxy =>
      obtain ⟨hx,hX,hY⟩ := hP
      simp only [one_pow,mul_one] at hX hY
      by_cases hy : y=0
      · have hh := (map_ordinary hx he).2
        have hX0 : X=0 := by rw [hX,hh,hy,zero_div,zero_pow (by decide)]
        cases R with
        | zero =>
          symm
          exact Point.add_self_of_Y_eq (show y=(curve a b).negY x y by rw [hneg,hy,neg_zero])
        | some Z W hR => exact (hQ.1 hX0).elim
      · have hX0 : X≠0 := by
          rw [hX,(map_ordinary hx he).2]
          exact pow_ne_zero _ (div_ne_zero hy hx)
        cases R with
        | zero => exact (hX0 hQ).elim
        | some Z W hR =>
          obtain ⟨_,hZ,hW⟩ := hQ
          have hneg' : y≠(curve a b).negY x y := by
            rw [hneg]
            intro hz
            apply hy
            linear_combination (1/2:K)*hz
          obtain ⟨h₁,h₂⟩ := compose_ordinary hx hy he
          have hZ' : Z=doubleX a b x y := by
            have ha : doubleX a b x y * 4 =
                (x+a+b/x)-2*a+(a^2-4*b)/(x+a+b/x) :=
              (eq_div_iff (by norm_num : (4:K)≠0)).mp h₁.symm
            rw [hX] at hZ
            norm_num at hZ
            exact mul_right_cancel₀ (by norm_num : (4:K)≠0) (hZ.trans (by simpa only [sub_eq_add_neg] using ha.symm))
          have hW' : W=doubleY a b x y := by
            have hb : doubleY a b x y * 8 =
                (y*(1-b/x^2))*(1-(a^2-4*b)/(x+a+b/x)^2) :=
              (eq_div_iff (by norm_num : (8:K)≠0)).mp h₂.symm
            rw [hX,hY] at hW
            norm_num at hW
            exact mul_right_cancel₀ (by norm_num : (8:K)≠0) (hW.trans hb.symm)
          rw [Point.add_self_of_Y_ne hneg']
          have hSlope : (curve a b).slope x x y y=slope2 a b x y := by
            rw [slope_of_Y_ne rfl hneg',hneg]
            simp only [curve,zero_mul,sub_zero,slope2]
            congr 1
            ring
          have hDX : (curve a b).addX x x ((curve a b).slope x x y y)=doubleX a b x y := by
            rw [hSlope]
            unfold addX doubleX
            simp only [curve,zero_mul,add_zero]
            ring
          have hDY : (curve a b).addY x x y ((curve a b).slope x x y y)=doubleY a b x y := by
            unfold addY negAddY
            rw [hDX,hSlope]
            unfold negY doubleY
            simp only [curve,zero_mul,sub_zero]
            ring
          congr 1
          · exact hZ'.trans hDX.symm
          · exact hW'.trans hDY.symm

end FctCube8.Kummer

end
end Bundled_C5MapsDouble

/- C5MapsIndex -/
section Bundled_C5MapsIndex

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {a b c d t : K}

theorem range_eq_ker (ht : t≠0) (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    (hb : b≠0) (hd0 : d≠0) [(curve a b).IsElliptic]
    (f : (curve a b).Point →+ (curve c d).Point)
    (hf : ∀ P, Maps t P (f P)) :
    f.range = (alpha c hd0).ker := by
  ext Q
  rw [AddMonoidHom.mem_ker,alpha_eq_zero_iff hd0 Q,← Maps.preimage_iff_square ht hc hd hb Q]
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨P,hf P⟩
  · rintro ⟨P,h⟩
    exact ⟨P,Maps.unique (hf P) h ht⟩

theorem graph_addHom (ht : t≠0) (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    [(curve c d).IsElliptic]
    (hadd : ∀ {P Q : (curve a b).Point} {U V W : (curve c d).Point},
      Maps t P U → Maps t Q V → Maps t (P+Q) W → U+V=W) :
    ∃ f : (curve a b).Point →+ (curve c d).Point, ∀ P, Maps t P (f P) := by
  let F := fun P => Classical.choose (Maps.exists_point ht hc hd P)
  have HF (P) : Maps t P (F P) := Classical.choose_spec (Maps.exists_point ht hc hd P)
  refine ⟨{toFun := F, map_zero' := ?_, map_add' := ?_}, HF⟩
  · exact HF (0 : (curve a b).Point)
  · intro P Q
    exact (hadd (HF P) (HF Q) (HF (P+Q))).symm

end FctCube8.Kummer

end
end Bundled_C5MapsIndex

/- FctChordLine -/
section Bundled_FctChordLine

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K] {a b x y z u v w l n : K}

theorem chord_data {h : (curve a b).Nonsingular x u} {g : (curve a b).Nonsingular y v}
    (hv : ¬ (x=y ∧ u=(curve a b).negY y v)) :
    let l := (curve a b).slope x y u v
    let n := u-l*x
    let z := (curve a b).addX x y l
    let w := (curve a b).negAddY x y u l
    u=l*x+n ∧ v=l*y+n ∧ w=l*z+n ∧
      x+y+z=l^2-a ∧ x*y+x*z+y*z=b-2*l*n ∧ x*y*z=n^2 := by
  have hc := addPolynomial_slope h.1 g.1 hv
  rw [addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at hc
  let l := (curve a b).slope x y u v
  let z := (curve a b).addX x y l
  have h₀ := congrArg Cubic.d hc
  have h₁ := congrArg Cubic.c hc
  have h₂ := congrArg Cubic.b hc
  change -x^2*l^2+(2*x*u+0*x)*l-(u^2+0*u-0)= -(x*y*z) at h₀
  change 2*x*l^2+(0*x-2*u-0)*l+(-0*u+b)= x*y+x*z+y*z at h₁
  change -l^2-0*l+a= -(x+y+z) at h₂
  refine ⟨by ring,?_,?_,?_,?_,?_⟩
  · by_cases hx : x=y
    · have hy := Y_eq_of_Y_ne h.1 g.1 hx (fun e => hv ⟨hx,e⟩)
      rw [hy,hx]
      ring
    · rw [slope_of_X_ne hx]
      field_simp
      ring
  · change l*(z-x)+u=l*z+(u-l*x)
    ring
  · linear_combination h₂
  · linear_combination -h₁
  · linear_combination h₀

theorem sum_of_data {h : (curve a b).Nonsingular x u} {g : (curve a b).Nonsingular y v}
    {k : (curve a b).Nonsingular z w}
    (hu : u=l*x+n) (hv : v=l*y+n) (hw : w=l*z+n)
    (hs : x+y+z=l^2-a) (hp : x*y+x*z+y*z=b-2*l*n) :
    Point.some _ _ h + Point.some _ _ g + Point.some _ _ k = 0 := by
  have ht : (¬ (x=y ∧ u=(curve a b).negY y v)) ∧ (curve a b).slope x y u v=l := by
    by_cases hx : x=y
    · subst y
      have hvu : v=u := hv.trans hu.symm
      rw [hvu]
      have he : 3*x^2+2*a*x+b=(u-(-u))*l := by
        linear_combination 2*x*hs-hp-2*l*hu
      have hy : u≠(curve a b).negY x u := by
        simp only [curve,negY,zero_mul,sub_zero]
        have hn := ((nonsingular_iff ..).mp h).2
        simp only [curve,zero_mul,sub_zero] at hn
        intro heq
        exact hn.elim (fun hne => hne (by rw [he,heq,neg_neg]; linear_combination heq*l))
          (fun hne => hne heq)
      refine ⟨fun e => hy e.2,?_⟩
      rw [slope_of_Y_ne rfl hy,div_eq_iff (sub_ne_zero.mpr hy)]
      simp only [curve,negY,zero_mul,sub_zero]
      rw [he,mul_comm]
    · refine ⟨fun e => hx e.1,?_⟩
      rw [slope_of_X_ne hx,div_eq_iff (sub_ne_zero.mpr hx)]
      linear_combination hu-hv
  rw [← eq_neg_iff_add_eq_zero,Point.add_some ht.1,Point.neg_some,Point.some.injEq]
  rw [ht.2]
  have he : (curve a b).addX x y l=z := by
    change l^2+0*l-a-x-y=z
    linear_combination -hs
  rw [he,addY,negAddY,he]
  refine ⟨rfl,?_⟩
  congr 1
  linear_combination hu-hw

end FctCube8.Kummer

end
end Bundled_FctChordLine

/- FctMapExceptional -/
section Bundled_FctMapExceptional

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] {a b c d t x y z u v w l : K}
  {h : (curve a b).Nonsingular x u} {g : (curve a b).Nonsingular y v}
  {k : (curve a b).Nonsingular z w}
  {P Q R : (curve c d).Point}

theorem Maps.zero_of_x (m : Maps t (.some x u h) P) (hx : x=0) : P=0 := by
  cases P with
  | zero => rfl
  | some X U _ => exact (m.1 hx).elim

theorem Maps.ordinary (m : Maps t (.some x u h) P) (hx : x≠0) :
    ∃ X U, ∃ H : (curve c d).Nonsingular X U,
      P=.some X U H ∧ X*t^2=x+a+b/x ∧ U*t^3=u*(1-b/x^2) := by
  cases P with
  | zero => exact (hx m).elim
  | some X U H => exact ⟨X,U,H,rfl,m.2⟩

variable [DecidableEq K]

theorem maps_opposite (ht : t≠0) (hb : b≠0) (hxy : x*y=b)
    (hu : u=l*x) (hv : v=l*y) (m : Maps t (.some x u h) P) (m' : Maps t (.some y v g) Q) :
    P+Q=0 := by
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (hxy.symm ▸ hb : x*y≠0)
  obtain ⟨X,U,H,rfl,hX,hU⟩ := m.ordinary hx
  obtain ⟨Y,V,G,rfl,hY,hV⟩ := m'.ordinary hy
  apply Point.add_of_Y_eq
  · apply mul_right_cancel₀ (pow_ne_zero 2 ht)
    rw [hX,hY,← hxy]
    field_simp
    ring
  · apply mul_right_cancel₀ (pow_ne_zero 3 ht)
    simp only [curve,negY,zero_mul,sub_zero,neg_mul]
    rw [hU,hV,hu,hv,← hxy]
    field_simp
    ring

theorem maps_line_zero (ht : t≠0) (hb : b≠0)
    (hu : u=l*x) (hv : v=l*y) (hw : w=l*z)
    (hp : x*y+x*z+y*z=b) (hr : x*y*z=0)
    (m : Maps t (.some x u h) P) (m' : Maps t (.some y v g) Q)
    (m'' : Maps t (.some z w k) R) : P+Q+R=0 := by
  rcases mul_eq_zero.mp hr with hxy|hz
  · rcases mul_eq_zero.mp hxy with hx|hy
    · rw [m.zero_of_x hx,zero_add]
      exact maps_opposite ht hb (by simpa [hx] using hp) hv hw m' m''
    · rw [m'.zero_of_x hy,add_zero]
      exact maps_opposite ht hb (by simpa [hy] using hp) hu hw m m''
  · rw [m''.zero_of_x hz,add_zero]
    exact maps_opposite ht hb (by simpa [hz] using hp) hu hv m m'

end FctCube8.Kummer

end
end Bundled_FctMapExceptional

/- FctMapVieta -/
section Bundled_FctMapVieta

namespace FctCube8.Kummer
variable {K : Type*} [Field K] {a b c d t x y z u X Y Z l n : K}

theorem map_line (ht : t≠0) (hn : n≠0) (hx : x≠0)
    (he : u^2=x^3+a*x^2+b*x) (hu : u=l*x+n)
    (hX : X*t^2=x+a+b/x) (hY : Y*t^3=u*(1-b/x^2)) :
    Y=(l-b/n)/t*X+(n-a*l+b*l^2/n)/t^3 := by
  have h : Y*t^3=(l-b/n)*(X*t^2)+(n-a*l+b*l^2/n) := by
    rw [hY,hX,hu]
    rw [hu] at he
    field_simp
    linear_combination -b*he
  apply mul_right_cancel₀ (pow_ne_zero 3 ht)
  rw [h]
  field_simp

private theorem map_pair_aux {q : K} :
    (x+a+q*(y*z))*(y+a+q*(x*z)) + (x+a+q*(y*z))*(z+a+q*(x*y)) +
      (y+a+q*(x*z))*(z+a+q*(x*y)) =
      (x*y+x*z+y*z)+2*a*(x+y+z)+3*a^2 +
      q*((x+y+z)*(x*y+x*z+y*z)-3*(x*y*z))+2*a*q*(x*y+x*z+y*z)+
      q^2*(x+y+z)*(x*y*z) := by ring

theorem map_vieta (ht : t≠0) (hn : n≠0)
    (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    (hs : x+y+z=l^2-a) (hp : x*y+x*z+y*z=b-2*l*n) (hr : x*y*z=n^2)
    (hX : X*t^2=x+a+b/x) (hY : Y*t^2=y+a+b/y) (hZ : Z*t^2=z+a+b/z) :
    X+Y+Z=((l-b/n)/t)^2-c ∧
      X*Y+X*Z+Y*Z=d-2*((l-b/n)/t)*((n-a*l+b*l^2/n)/t^3) := by
  have hxyz : x*y*z≠0 := by rw [hr]; exact pow_ne_zero 2 hn
  obtain ⟨hxy,hz⟩ := mul_ne_zero_iff.mp hxyz
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hxy
  let q := b/n^2
  have ex : b/x=q*(y*z) := by
    apply (div_eq_iff hx).mpr
    rw [mul_assoc,mul_comm (y*z),← mul_assoc x y z,hr]
    exact (div_mul_cancel₀ b (pow_ne_zero 2 hn)).symm
  have ey : b/y=q*(x*z) := by
    apply (div_eq_iff hy).mpr
    rw [mul_assoc,mul_assoc x z y,mul_comm z y,← mul_assoc x,hr]
    exact (div_mul_cancel₀ b (pow_ne_zero 2 hn)).symm
  have ez : b/z=q*(x*y) := by
    apply (div_eq_iff hz).mpr
    rw [mul_assoc,hr]
    exact (div_mul_cancel₀ b (pow_ne_zero 2 hn)).symm
  rw [ex] at hX
  rw [ey] at hY
  rw [ez] at hZ
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 2 ht)
    rw [add_mul,add_mul,hX,hY,hZ,sub_mul,hc,
      show x+a+q*(y*z)+(y+a+q*(x*z))+(z+a+q*(x*y)) =
        x+y+z+3*a+q*(x*y+x*z+y*z) by ring, hs,hp]
    unfold q
    field_simp
    ring
  · apply mul_right_cancel₀ (pow_ne_zero 4 ht)
    rw [show (X*Y+X*Z+Y*Z)*t^4=(X*t^2)*(Y*t^2)+(X*t^2)*(Z*t^2)+(Y*t^2)*(Z*t^2) by ring,
      hX,hY,hZ,map_pair_aux,hs,hp,hr,sub_mul d,hd]
    unfold q
    field_simp
    ring

end FctCube8.Kummer

end Bundled_FctMapVieta

/- FctMapAdd -/
section Bundled_FctMapAdd

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K] {a b c d t x y z u v w l n : K}

theorem maps_line {h : (curve a b).Nonsingular x u} {g : (curve a b).Nonsingular y v}
    {k : (curve a b).Nonsingular z w} {P Q R : (curve c d).Point}
    (ht : t≠0) (hb : b≠0) (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    (hu : u=l*x+n) (hv : v=l*y+n) (hw : w=l*z+n)
    (hs : x+y+z=l^2-a) (hp : x*y+x*z+y*z=b-2*l*n) (hr : x*y*z=n^2)
    (m : Maps t (.some x u h) P) (m' : Maps t (.some y v g) Q)
    (m'' : Maps t (.some z w k) R) : P+Q+R=0 := by
  by_cases hn : n=0
  · simp only [hn,add_zero,mul_zero,sub_zero,zero_pow (by decide : 2≠0)] at hu hv hw hp hr
    exact maps_line_zero ht hb hu hv hw hp hr m m' m''
  have hxyz : x*y*z≠0 := by rw [hr]; exact pow_ne_zero 2 hn
  obtain ⟨hxy,hz⟩ := mul_ne_zero_iff.mp hxyz
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hxy
  obtain ⟨X,U,H,rfl,hX,hU⟩ := m.ordinary hx
  obtain ⟨Y,V,G,rfl,hY,hV⟩ := m'.ordinary hy
  obtain ⟨Z,W,J,rfl,hZ,hW⟩ := m''.ordinary hz
  obtain ⟨hS,hP⟩ := map_vieta ht hn hc hd hs hp hr hX hY hZ
  exact sum_of_data (map_line ht hn hx (eqn.mp h.1) hu hX hU)
    (map_line ht hn hy (eqn.mp g.1) hv hY hV)
    (map_line ht hn hz (eqn.mp k.1) hw hZ hW) hS hP

theorem maps_add {P Q : (curve a b).Point} {U V W : (curve c d).Point}
    (ht : t≠0) (hb : b≠0) (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    (hp : Maps t P U) (hq : Maps t Q V) (hr : Maps t (P+Q) W) : U+V=W := by
  cases P with
  | zero =>
    rw [← Point.zero_def,zero_add] at hr
    rw [show U=0 from hp,zero_add]
    exact hq.unique hr ht
  | some x u h =>
    cases Q with
    | zero =>
      rw [← Point.zero_def,add_zero] at hr
      rw [show V=0 from hq,add_zero]
      exact hp.unique hr ht
    | some y v g =>
      by_cases hv : x=y ∧ u=(curve a b).negY y v
      · rw [Point.add_of_Y_eq hv.1 hv.2] at hr
        have e : Point.some _ _ h = -Point.some _ _ g := by
          rw [Point.neg_some,Point.some.injEq]
          exact hv
        rw [e] at hp
        rw [hp.unique hq.neg ht,neg_add_cancel]
        exact (show W=0 from hr).symm
      rw [Point.add_some hv] at hr
      change Maps t (-(Point.some _ _ (nonsingular_negAdd h g hv))) W at hr
      have hm := hr.neg
      rw [neg_neg] at hm
      obtain ⟨hu,hv',hw,hs,hd',hz⟩ := chord_data (h:=h) (g:=g) hv
      rw [← sub_eq_zero,sub_eq_add_neg]
      exact maps_line ht hb hc hd hu hv' hw hs hd' hz hp hq hm

def mapHom (ht : t≠0) (hb : b≠0) (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    (f : (curve a b).Point → (curve c d).Point) (hf : ∀ P, Maps t P (f P)) :
    (curve a b).Point →+ (curve c d).Point where
  toFun := f
  map_zero' := hf 0
  map_add' P Q := (maps_add ht hb hc hd (hf P) (hf Q) (hf (P+Q))).symm

end FctCube8.Kummer

end
end Bundled_FctMapAdd

/- K4MWTwo -/
section Bundled_K4MWTwo

open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.E7

namespace FctCube8.MW

variable {K : Type*} [Field K] [CharZero K] {D : K}

theorem unique_real_root (σ : K →+* ℝ) (hD : D≠0) {x : K}
    (h : (curve D).Equation x 0) : x=0 := by
  have h' := eqn.mp h
  have q : x*((x+D)^2+D^2)=0 := by linear_combination -h'
  rcases mul_eq_zero.mp q with hx|hx
  · exact hx
  · have e := congrArg σ hx
    rw [map_add,map_pow,map_pow,map_zero] at e
    have hs : σ D ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hD
    exact False.elim ((add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hs)).ne' e)

variable [DecidableEq K]

theorem two_kernel_card (σ : K →+* ℝ) (hD : D≠0) :
    Nat.card (nsmulAddMonoidHom (α:=(curve D).Point) 2).ker = 2 := by
  let _ := elliptic hD
  have h : (curve D).Nonsingular 0 0 := equation_iff_nonsingular.mp (by rw [eqn]; ring)
  have ht : Point.some _ _ h ∈ (nsmulAddMonoidHom (α:=(curve D).Point) 2).ker := by
    rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,two_smul]
    exact Point.add_of_Y_eq rfl (by rw [C5.E7.negY,neg_zero])
  apply (Nat.card_eq_two_iff' 0).mpr
  refine ⟨⟨_,ht⟩,fun e => Point.some_ne_zero h (congrArg Subtype.val e),?_⟩
  rintro ⟨P,hP⟩ hne
  cases P with
  | zero => exact (hne rfl).elim
  | some x y hm =>
    rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,two_smul] at hP
    have hh := eq_neg_of_add_eq_zero_left hP
    rw [Point.neg_some,Point.some.injEq,C5.E7.negY] at hh
    have hy : y=0 := by linear_combination hh.2 / 2
    subst y
    have hx := unique_real_root σ hD hm.1
    subst x
    rfl

end FctCube8.MW

end Bundled_K4MWTwo

/- C5Index -/
section Bundled_C5Index

namespace FctCube8.C5
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem index_comp_le_eight (p : G →+ H) (q : H →+ G)
    (hp : p.range.index ≤ 4) (hq : q.range.index ≤ 4)
    (hker : Nat.card q.ker = 2) (hdisj : p.range ⊓ q.ker = ⊥) :
    (q.comp p).range.index ≤ 8 := by
  have hrel : p.range.relIndex (p.range ⊔ q.ker) = 2 := by
    rw [AddSubgroup.relIndex_sup_left,← AddSubgroup.inf_relIndex_right,hdisj,
      AddSubgroup.relIndex_bot_left,hker]
  have hprod := AddSubgroup.relIndex_mul_index
    (show p.range ≤ p.range ⊔ q.ker from le_sup_left)
  rw [hrel] at hprod
  have hi : (p.range ⊔ q.ker).index ≤ 2 := by omega
  rw [AddMonoidHom.range_comp,AddSubgroup.index_map]
  calc
    _ ≤ 2*4 := Nat.mul_le_mul hi hq
    _ = 8 := rfl

theorem rank_le_two_of_indices (p : G →+ H) (q : H →+ G)
    (hp : p.range.index ≤ 4) (hq : q.range.index ≤ 4)
    (hker : Nat.card q.ker = 2) (hdisj : p.range ⊓ q.ker = ⊥)
    {rank : ℕ} (hindex : (q.comp p).range.index = 2^rank*2) : rank ≤ 2 := by
  have hi := index_comp_le_eight p q hp hq hker hdisj
  rw [hindex] at hi
  by_contra h
  have hn : 3 ≤ rank := by omega
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

end FctCube8.C5

end Bundled_C5Index

/- K4MWDescent -/
section Bundled_K4MWDescent

open WeierstrassCurve WeierstrassCurve.Affine Height Module
open FctCube8.C5.E7

namespace FctCube8.MW

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
  [AdmissibleAbsValues K] [Northcott (logHeight₁ (K:=K))]

omit [CharZero K] in
theorem finite_of_finite_doubling (W : Affine K) [W.IsElliptic]
    (hfin : (nsmulAddMonoidHom (α:=W.Point) 2).range.FiniteIndex) :
    Module.Finite ℤ W.Point := by
  obtain ⟨C,hC⟩ := approx_parallelogram_law W
  apply Module.Finite.iff_addGroup_fg.mpr
  exact AddCommGroup.fg_of_descent' (h:=Point.naiveHeight (W:=W)) hfin (fun P => logHeight_nonneg P.xRep) hC

variable {D : K}

theorem e7_index_eq (σ : K →+* ℝ) (hD : D≠0)
    (hfin : (nsmulAddMonoidHom (α:=(curve D).Point) 2).range.FiniteIndex) :
    (nsmulAddMonoidHom (α:=(curve D).Point) 2).range.index =
      2 ^ finrank ℤ (curve D).Point * 2 := by
  let _ := elliptic hD
  have := finite_of_finite_doubling (curve D) hfin
  have := finite_torsion (W:=curve D)
  rw [index_nsmul _ (by decide : 2≠0),two_kernel_card σ hD]

theorem e7_rank_of_index (σ : K →+* ℝ) (hD : D≠0)
    (hfin : (nsmulAddMonoidHom (α:=(curve D).Point) 2).range.FiniteIndex)
    (hidx : (nsmulAddMonoidHom (α:=(curve D).Point) 2).range.index ≤ 8) :
    Module.Finite ℤ (curve D).Point ∧ finrank ℤ (curve D).Point ≤ 2 := by
  let _ := elliptic hD
  refine ⟨finite_of_finite_doubling _ hfin,?_⟩
  rw [e7_index_eq σ hD hfin] at hidx
  by_contra h
  have hn : 3 ≤ finrank ℤ (curve D).Point := by omega
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

theorem e7_rank_of_cover (σ : K →+* ℝ) (hD : D≠0)
    {ι : Type*} [Finite ι] (r : ι → (curve D).Point)
    (hc : Nat.card ι ≤ 8)
    (h : ∀ x, ∃ i, x - r i ∈ (nsmulAddMonoidHom (α:=(curve D).Point) 2).range) :
    Module.Finite ℤ (curve D).Point ∧ finrank ℤ (curve D).Point ≤ 2 := by
  obtain ⟨hf,hn⟩ := cover_index _ r h
  exact e7_rank_of_index σ hD hf (hn.trans hc)

theorem e7_rank_of_isogenies (σ : K →+* ℝ) (hD : D≠0)
    {H : Type*} [AddCommGroup H] (p : (curve D).Point →+ H) (q : H →+ (curve D).Point)
    (hp : p.range.FiniteIndex) (hq : q.range.FiniteIndex)
    (hpi : p.range.index ≤ 4) (hqi : q.range.index ≤ 4)
    (hk : Nat.card q.ker = 2) (hj : p.range ⊓ q.ker = ⊥)
    (hd : q.comp p = nsmulAddMonoidHom 2) :
    Module.Finite ℤ (curve D).Point ∧ finrank ℤ (curve D).Point ≤ 2 := by
  have hf := finite_index_comp p q hp hq
  have hn := C5.index_comp_le_eight p q hpi hqi hk hj
  rw [hd] at hf hn
  exact e7_rank_of_index σ hD hf hn

end FctCube8.MW

end Bundled_K4MWDescent

/- C5E7RankProof -/
section Bundled_C5E7RankProof

noncomputable section
namespace FctCube8.C5
open WeierstrassCurve WeierstrassCurve.Affine Height Module
open FctCube8.QuarticReduce FctCube8.QuarticDescent

variable {O K : Type*} [CommRing O] [IsDomain O] [CharZero O] [IsPrincipalIdealRing O]
    [Field K] [CharZero K] [DecidableEq K] [Algebra O K] [IsFractionRing O K]
    [AdmissibleAbsValues K] [Northcott (logHeight₁ (K:=K))]

theorem rank_e7 {b : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (σ : K →+* ℝ) (δ : K)
    (hδ : δ=algebraMap O K (-b*(1+b))) (hδ0 : δ≠0) :
    Module.Finite ℤ (E7.curve δ).Point ∧ finrank ℤ (E7.curve δ).Point ≤ 2 := by
  let a : K := 2*δ
  let B : K := 2*δ^2
  let c : K := -2*a
  let d : K := a^2-4*B
  have hc' : c=(-4)*δ := by dsimp [c,a]; ring
  have hd' : d=(-4)*δ^2 := by dsimp [d,a,B]; ring
  have hB : B≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hδ0)
  have hd : d≠0 := by rw [hd']; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hδ0)
  letI : (Kummer.curve a B).IsElliptic := E7.elliptic hδ0
  letI : (Kummer.curve c d).IsElliptic := by
    constructor
    apply isUnit_iff_ne_zero.mpr
    have hdisc : (Kummer.curve c d).Δ=(8192:K)*δ^6 := by
      simp only [Kummer.curve,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,hc',hd']
      ring
    rw [hdisc]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hδ0)
  have hp1 : (1:K)≠0 := one_ne_zero
  have hpc : c*(1:K)^2 = -2*a := by simp [c]
  have hpd : d*(1:K)^4 = a^2-4*B := by simp [d]
  have hq2 : (2:K)≠0 := by norm_num
  have hqa : a*(2:K)^2 = -2*c := by dsimp [c]; ring
  have hqB : B*(2:K)^4 = c^2-4*d := by dsimp [c,d]; ring
  obtain ⟨p,hp⟩ := Kummer.graph_addHom hp1 hpc hpd
    (fun h₁ h₂ h₃ => Kummer.maps_add hp1 hB hpc hpd h₁ h₂ h₃)
  obtain ⟨q,hq⟩ := Kummer.graph_addHom hq2 hqa hqB
    (fun h₁ h₂ h₃ => Kummer.maps_add hq2 hd hqa hqB h₁ h₂ h₃)
  have pi := Kummer.primal_bound hb bij δ hδ hB
  have qi : Finite (Kummer.image c hd) ∧ Nat.card (Kummer.image c hd) ≤ 4 := by
    have h4 : (-4:K)*δ^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hδ0)
    simpa only [hc',hd'] using Kummer.dual_bound hb bij δ hδ h4

  obtain ⟨hpfin,hpi⟩ := Kummer.graph_range_cover hp1 hpc hpd hB hd p hp qi.1
  obtain ⟨hqfin,hqi⟩ := Kummer.graph_range_cover hq2 hqa hqB hd hB q hq pi.1
  have htor := Kummer.card_maps_ker q hq
  have no_quad (x : K) : x^2+a*x+B≠0 := by
    intro h
    have h0 := congrArg σ h
    have hn : σ δ≠0 := fun hz => hδ0 (σ.injective (hz.trans (map_zero σ).symm))
    dsimp [a,B] at h0
    simp only [map_add,map_zero,map_mul,map_pow,map_ofNat] at h0
    nlinarith [sq_nonneg (σ x + σ δ),pow_pos (abs_pos.mpr hn) 2, sq_abs (σ δ)]
  have hdisj := Kummer.range_inf_ker_eq_bot no_quad p q hp hq
  have hcomp : q.comp p=nsmulAddMonoidHom 2 := by
    ext x
    change q (p x) = 2 • x
    rw [two_nsmul]
    exact Kummer.Maps.comp_double (hp x) (hq (p x))
  exact MW.e7_rank_of_isogenies σ hδ0 p q hpfin hqfin (hpi.trans qi.2)
    (hqi.trans pi.2) htor hdisj hcomp

end FctCube8.C5

end
end Bundled_C5E7RankProof

/- K4Maximal -/
section Bundled_K4Maximal

open Polynomial Algebra NumberField Module
open scoped IntermediateField

namespace FctCube8.K4

variable {K : Type*} [Field K] [NumberField K]

theorem power_of_min {x : K} (hi : IsIntegral ℤ x)
    (hd : (minpoly ℤ x).natDegree = finrank ℚ K) :
    ∃ B : PowerBasis ℚ K, B.gen = x := by
  have hq : IsIntegral ℚ x := hi.tower_top
  have ht : ℚ⟮x⟯ = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.adjoin.finrank hq,IntermediateField.finrank_top',
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,(minpoly.monic hi).natDegree_map,hd]
  exact ⟨PowerBasis.ofAdjoinSimpleEqTop hq ht,PowerBasis.ofAdjoinSimpleEqTop_gen hq ht⟩

theorem power_of_root {b : K} (hb : b^4=3) (hd : finrank ℚ K=4) :
    ∃ B : PowerBasis ℚ K, B.gen=b :=
  power_of_min (integral_b hb) (by rw [minpoly_b hb,degree_F,hd])

theorem power_of_shift {b : K} (hb : b^4=3) (hd : finrank ℚ K=4) :
    ∃ B : PowerBasis ℚ K, B.gen=b-1 :=
  power_of_min ((integral_b hb).sub isIntegral_one) (by rw [minpoly_shift hb,degree_G,hd])

theorem discr_power (B : PowerBasis ℚ K) (hb : B.gen^4=3) (hd : finrank ℚ K=4) :
    Algebra.discr ℚ B.basis = -6912 := by
  have hq : minpoly ℚ B.gen = X^4-C (3:ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (integral_b hb), minpoly_b hb]
    rw [F,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]; norm_num
  have hdim : B.dim=4 := B.finrank.symm.trans hd
  have hN : Algebra.norm ℚ B.gen = -3 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,hq,hdim]
    norm_num [coeff_X_pow]
  have hN4 : Algebra.norm ℚ (4:K) = (4:ℚ)^4 := by
    simpa [hd] using (Algebra.norm_natCast (S:=K) ℚ 4)
  have hh : aeval B.gen (minpoly ℚ B.gen).derivative = (4:K)*B.gen^3 := by
    rw [hq,derivative_sub,derivative_X_pow,derivative_C,sub_zero,map_mul,map_pow,aeval_X]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hd,hh,map_mul,map_pow,hN,hN4]
  norm_num

omit [NumberField K] in
theorem shift_adjoin (b : K) : adjoin ℤ ({b-1}:Set K) = adjoin ℤ ({b}:Set K) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    exact Subalgebra.sub_mem _ (Algebra.self_mem_adjoin_singleton ℤ b) (Subalgebra.one_mem _)
  · apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    have h := Subalgebra.add_mem _ (Algebra.self_mem_adjoin_singleton ℤ (b-1))
      (Subalgebra.one_mem _)
    simpa using h

theorem in_adjoin {b x : K} (hb : b^4=3) (hd : finrank ℚ K=4) (hx : IsIntegral ℤ x) :
    x ∈ adjoin ℤ ({b}:Set K) := by
  obtain ⟨B,rfl⟩ := power_of_root hb hd
  obtain ⟨C,hC⟩ := power_of_shift hb hd
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=B) (integral_b hb) hx
  rw [discr_power B hb hd] at h1
  have h2 : (2:ℤ)^8 • ((3:ℤ)^3 • x) ∈ adjoin ℤ ({B.gen}:Set K) := by
    convert Subalgebra.neg_mem _ h1 using 1
    rw [← mul_smul,zsmul_eq_mul,Algebra.smul_def]
    norm_num
  have h3 : (3:ℤ)^3 • x ∈ adjoin ℤ ({B.gen}:Set K) := by
    have hgen : IsIntegral ℤ C.gen := by rw [hC]; exact (integral_b hb).sub isIntegral_one
    have hd2 : (2:ℤ)^8 • ((3:ℤ)^3 • x) ∈ adjoin ℤ ({C.gen}:Set K) := by
      rw [hC,shift_adjoin]; exact h2
    have e2 : (minpoly ℤ C.gen).IsEisensteinAt (Ideal.span {(2:ℤ)}) := by
      rw [hC,minpoly_shift hb]; exact eisenstein_G
    have h4 := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=C)
      (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2:ℤ).natAbs)) hgen
      (hx.smul ((3:ℤ)^3)) hd2 e2
    rw [hC,shift_adjoin] at h4
    exact h4
  refine mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=B)
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (3:ℤ).natAbs)) (integral_b hb) hx h3 ?_
  rw [minpoly_b hb]
  exact eisenstein_F

theorem maximal_order {b : K} (hb : b^4=3) (hd : finrank ℚ K=4) :
    IsIntegralClosure (adjoin ℤ ({b}:Set K)) ℤ K := by
  refine ⟨Subtype.val_injective,fun {x} => ⟨fun h => ⟨⟨x,in_adjoin hb hd h⟩,rfl⟩,?_⟩⟩
  rintro ⟨y,rfl⟩
  exact IsIntegral.algebraMap ((le_integralClosure_iff_isIntegral.1
    (adjoin_le_integralClosure (integral_b hb))).isIntegral y)

omit [NumberField K] in
theorem coe_root {b : 𝓞 K} (hb : b^4=3) : (algebraMap (𝓞 K) K b)^4=3 := by
  rw [← map_pow,hb]; exact map_ofNat _ _

theorem integralCoordinates {b : 𝓞 K} (hb : b^4=3) (hd : finrank ℚ K=4) (x : 𝓞 K) :
    ∃ p q r s : ℤ, x=(p:𝓞 K)+q*b+r*b^2+s*b^3 := by
  obtain ⟨p,q,r,s,he⟩ := adjoinCoordinates (coe_root hb)
    (in_adjoin (coe_root hb) hd x.isIntegral_coe)
  refine ⟨p,q,r,s,RingOfIntegers.coe_injective ?_⟩
  simpa only [map_add,map_pow,map_mul,map_intCast] using he

theorem discr_K {b : K} (hb : b^4=3) (hd : finrank ℚ K=4) :
    NumberField.discr K = -6912 := by
  obtain ⟨B,rfl⟩ := power_of_root hb hd
  have hi := integral_b hb
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  apply Int.cast_injective (α:=ℚ)
  rw [NumberField.coe_discr]
  convert (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K
    (b:=integralBasis K) (b':=B.basis) ?_ ?_).trans (discr_power B hb hd) using 1
  · norm_num
  · intro i j
    rw [Basis.toMatrix_apply,B.basis_eq_pow]
    let y : 𝓞 K := ⟨B.gen^j.val,hi.pow j.val⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K y) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  · intro i j
    rw [Basis.toMatrix_apply,NumberField.integralBasis_apply]
    have had := in_adjoin hb hd (RingOfIntegers.basis K j).isIntegral_coe
    rw [Algebra.adjoin_singleton_eq_range_aeval] at had
    obtain ⟨P,hP⟩ := had
    change aeval B.gen P = _ at hP
    rw [← hP,aeval_eq_sum_range,map_sum,Finset.sum_apply']
    refine IsIntegral.sum _ fun n _ => ?_
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℤ ℚ K,← Algebra.smul_def,
      map_smul,algebraMap_smul]
    exact (PowerBasis.repr_gen_pow_isIntegral hi hmin _ _).smul _

end FctCube8.K4

end Bundled_K4Maximal

/- K4Field -/
section Bundled_K4Field

open Polynomial Algebra NumberField Module

namespace FctCube8.K4

noncomputable def FQ : ℚ[X] := X^4-C 3

theorem irr_FQ : Irreducible FQ := by
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    monic_F.isPrimitive).mp irreducible_F
  rw [F,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C] at h
  norm_num [FQ] at h ⊢
  exact h

instance FQ_fact : Fact (Irreducible FQ) := ⟨irr_FQ⟩

abbrev QuarticField := AdjoinRoot FQ

theorem root_four : (AdjoinRoot.root FQ)^4=3 := by
  have h : AdjoinRoot.mk FQ FQ = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk FQ (X^4-C (3:ℚ)) = 0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
  exact (sub_eq_zero.mp h).trans (map_ofNat _ _)

noncomputable def quarticRoot : 𝓞 QuarticField := ⟨AdjoinRoot.root FQ,integral_b root_four⟩

theorem quarticRoot_four : quarticRoot^4=3 := by
  apply NumberField.RingOfIntegers.coe_injective
  rw [map_pow,map_ofNat]
  exact root_four

theorem quartic_degree : finrank ℚ QuarticField=4 := by
  rw [(AdjoinRoot.powerBasis irr_FQ.ne_zero).finrank]
  change FQ.natDegree = 4
  exact natDegree_X_pow_sub_C _

theorem quartic_discr : NumberField.discr QuarticField = -6912 := discr_K root_four quartic_degree

theorem quartic_coordinates (x : 𝓞 QuarticField) :
    ∃ p q r s : ℤ, x=(p:𝓞 QuarticField)+q*quarticRoot+r*quarticRoot^2+s*quarticRoot^3 :=
  integralCoordinates quarticRoot_four quartic_degree x

end FctCube8.K4

end Bundled_K4Field

/- K4Padic -/
section Bundled_K4Padic

open Polynomial NumberField

namespace FctCube8.K4

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

noncomputable def rho : ℤ_[13] →+* ZMod 13 := PadicInt.toZMod
noncomputable def tau : ℤ_[13] →+* ZMod 169 := PadicInt.toZModPow (p:=13) 2
noncomputable def iota : ℤ_[13] →+* ℚ_[13] := PadicInt.Coe.ringHom

theorem iota_injective : Function.Injective iota := fun _ _ h => PadicInt.coe_inj.mp h

theorem rho_eq_zero_iff (x : ℤ_[13]) : rho x=0 ↔ 13 ∣ x := by
  rw [rho,← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  norm_num

theorem tau_eq_zero_iff (x : ℤ_[13]) : tau x=0 ↔ 169 ∣ x := by
  change PadicInt.toZModPow 2 x=0 ↔ 169 ∣ x
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  norm_num

theorem rho_of_tau_zero {x : ℤ_[13]} (h : tau x=0) : rho x=0 := by
  rw [rho_eq_zero_iff]
  exact dvd_trans (show (13:ℤ_[13]) ∣ 169 from ⟨13,by norm_num⟩) ((tau_eq_zero_iff x).mp h)

theorem rho_tau (x : ℤ_[13]) : rho x=((tau x).val : ZMod 13) := by
  have h : tau (x - (tau x).val) = 0 := by rw [map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  have hr := rho_of_tau_zero h
  rw [map_sub,map_natCast] at hr
  exact sub_eq_zero.mp hr

theorem rho_ne_zero_unit {x : ℤ_[13]} (h : rho x≠0) : IsUnit x := by
  by_contra hn
  exact h ((rho_eq_zero_iff x).mpr (by
    simpa using (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn)))

theorem lift_square {Y : ℚ_[13]} {x : ℤ_[13]} (h : Y^2=iota x) :
    ∃ y, iota y=Y := by
  have h₂ : ‖Y‖^2 ≤ 1 := by rw [← norm_pow,h]; exact x.2
  have h₁ : ‖Y‖ ≤ 1 := by nlinarith
  exact ⟨⟨Y,h₁⟩,rfl⟩

theorem lift_quartic_root (a : ℤ_[13]) (ha : (tau a)^4=3) :
    ∃ b : ℤ_[13], b^4=3 ∧ tau b=tau a ∧ rho b=rho a := by
  have hr : rho (a^4-3)=0 := rho_of_tau_zero (by rw [map_sub,map_pow,map_ofNat,ha,sub_self])
  have h0 : rho a ≠ 0 := by
    intro hn
    rw [map_sub,map_pow,map_ofNat,hn] at hr
    exact (show (0:ZMod 13)^4-3 ≠ 0 by decide) hr
  have hd : rho (4*a^3) ≠ 0 := by
    rw [map_mul,map_ofNat,map_pow]
    exact mul_ne_zero (by decide) (pow_ne_zero _ h0)
  have heval (x : ℤ_[13]) : F.aeval x=x^4-3 := by simp [F,map_ofNat]
  have hder : F.derivative.aeval a=4*a^3 := by
    simp [F,map_ofNat]
  have hn : ‖F.derivative.aeval a‖=1 := by
    rw [hder]
    exact PadicInt.isUnit_iff.mp (rho_ne_zero_unit hd)
  have hs : ‖F.aeval a‖ < ‖F.derivative.aeval a‖^2 := by
    rw [hn,one_pow,heval,PadicInt.norm_lt_one_iff_dvd]
    simpa using (rho_eq_zero_iff _).mp hr
  obtain ⟨b,hb,hba,_,_⟩ := hensels_lemma hs
  rw [heval] at hb
  rw [hn,PadicInt.norm_lt_one_iff_dvd] at hba
  have hb4 := sub_eq_zero.mp hb
  have hrb : rho b=rho a := by
    rw [← sub_eq_zero,← map_sub,rho_eq_zero_iff]
    simpa using hba
  refine ⟨b,hb4,?_,hrb⟩
  have hu : IsUnit (b^3+b^2*a+b*a^2+a^3) := by
    apply rho_ne_zero_unit
    simp only [map_add,map_pow,map_mul,hrb]
    rw [map_mul,map_ofNat,map_pow] at hd
    convert hd using 2
    ring
  rw [← sub_eq_zero,← map_sub,tau_eq_zero_iff,← hu.dvd_mul_right,← tau_eq_zero_iff]
  rw [show (b-a)*(b^3+b^2*a+b*a^2+a^3)=b^4-a^4 by ring,hb4,map_sub,
    map_pow,map_ofNat,ha,sub_self]

theorem quartic_lift (r : ℕ) (hr : (r:ZMod 169)^4=3) :
    ∃ (f : QuarticField →+* ℚ_[13]) (b : ℤ_[13]),
      b^4=3 ∧ tau b=(r:ZMod 169) ∧ rho b=(r:ZMod 13) ∧ iota b=f (quarticRoot : QuarticField) := by
  obtain ⟨b,hb,ht,hs⟩ := lift_quartic_root (r:ℤ_[13]) (by rw [map_natCast,hr])
  rw [map_natCast] at ht hs
  have h : FQ.eval₂ (algebraMap ℚ ℚ_[13]) (iota b) = 0 := by
    rw [FQ,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_ofNat,← map_pow,hb,map_ofNat,sub_self]
  refine ⟨AdjoinRoot.lift _ _ h,b,hb,ht,hs,?_⟩
  exact (AdjoinRoot.lift_root h).symm

theorem quartic_lift_four (r : ℕ) (hr : r=68 ∨ r=141 ∨ r=101 ∨ r=28) :
    ∃ (f : QuarticField →+* ℚ_[13]) (b : ℤ_[13]),
      b^4=3 ∧ tau b=(r:ZMod 169) ∧ rho b=(r:ZMod 13) ∧ iota b=f (quarticRoot : QuarticField) := by
  apply quartic_lift
  rcases hr with rfl|rfl|rfl|rfl <;> decide

end FctCube8.K4

end Bundled_K4Padic

/- K4PadicResidue -/
section Bundled_K4PadicResidue

namespace FctCube8.K4

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

noncomputable def padicResidue : C5.E7.Residue ℤ_[13] ℚ_[13] where
  ι := iota
  inj := iota_injective
  ρ := rho
  τ := tau
  unit := rho_ne_zero_unit
  ker := rho_eq_zero_iff
  compat := rho_tau
  lift := lift_square

end FctCube8.K4

end Bundled_K4PadicResidue

/- K4Branch -/
section Bundled_K4Branch

noncomputable section
namespace FctCube8.K4
open C5.E7

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem twist_unit : ∀ z : ZMod 13, z^4=3 → twist z≠0 := by decide +kernel

theorem actual_branch (i : Fin 4) :
    ∃ (J : Branch ℤ_[13] ℚ_[13] (twist (quarticRoot : QuarticField))) (b : ℤ_[13]),
      J.R.ι b=J.f (quarticRoot : QuarticField) ∧ J.d=twist b ∧
      J.R.τ b=((rows i).r:ZMod 169) := by
  obtain ⟨f,b,hb,ht,_,he⟩ := quartic_lift_four _ ((rows_valid i).2.2.2.2.2)
  have hfd : f (twist (quarticRoot : QuarticField))=iota (twist b) := by
    simp only [twist,map_neg,map_add,map_pow,he]
  have hd : rho (twist b)≠0 := by
    have hu := twist_unit (rho b) (by rw [← map_pow,hb,map_ofNat])
    simpa only [twist,map_neg,map_add,map_pow] using hu
  exact ⟨⟨padicResidue,f,twist b,hfd,hd⟩,b,he,rfl,ht⟩

end FctCube8.K4

end
end Bundled_K4Branch

/- K4Real -/
section Bundled_K4Real

open NumberField Polynomial

namespace FctCube8.K4

theorem real_root : (Real.sqrt (Real.sqrt 3))^4 = 3 := by
  rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]

theorem real_eval : FQ.eval₂ (algebraMap ℚ ℝ) (Real.sqrt (Real.sqrt 3)) = 0 := by
  rw [FQ,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_ofNat,real_root,sub_self]

noncomputable def realEmbedding : QuarticField →+* ℝ := AdjoinRoot.lift _ _ real_eval

theorem realEmbedding_root : realEmbedding (quarticRoot : QuarticField) = Real.sqrt (Real.sqrt 3) :=
  AdjoinRoot.lift_root real_eval

noncomputable def realIntegerEmbedding : 𝓞 QuarticField →+* ℝ :=
  realEmbedding.comp (algebraMap (𝓞 QuarticField) QuarticField)

theorem realIntegerEmbedding_root : realIntegerEmbedding quarticRoot = Real.sqrt (Real.sqrt 3) :=
  realEmbedding_root

end FctCube8.K4

end Bundled_K4Real

/- BruinGaussian -/
section Bundled_BruinGaussian

namespace FctCube8.Bruin

theorem sq_mod4 (a : ℕ) : a^2 % 4 = a % 2 := by
  rw [Nat.pow_mod]
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> norm_num <;> omega

theorem y_odd {x y z : ℕ} (hyz : y.Coprime z) (h : x^2 + z^8 = y^3) : Odd y := by
  rw [Nat.odd_iff]
  by_contra hn
  have hd : 2 ∣ y := by omega
  have hz : z % 2 = 1 := Nat.odd_iff.mp <| Nat.coprime_two_left.mp
    <| Nat.Coprime.of_dvd_left hd hyz
  have mz : (z^4) % 2 = 1 := by rw [Nat.pow_mod,hz]
  have my : y^3 % 4 = 0 := by
    rw [Nat.pow_mod]
    rcases (show y % 4 = 0 ∨ y % 4 = 2 by omega) with h'|h' <;> rw [h']
  rw [← h,show z^8 = (z^4)^2 by ring,Nat.add_mod,sq_mod4,sq_mod4,mz] at my
  omega

theorem unit_four (e : GaussianIntˣ) : (e : GaussianInt)^4 = 1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) (e : GaussianInt)).mpr e.isUnit
  generalize (e : GaussianInt) = w at *
  rcases w with ⟨r,i⟩
  simp [Zsqrtd.norm_def] at h
  have hr : r = -1 ∨ r = 0 ∨ r = 1 := by
    have h1 : -1 ≤ r := by nlinarith [sq_nonneg i]
    have h2 : r ≤ 1 := by nlinarith [sq_nonneg i]
    omega
  have hi : i = -1 ∨ i = 0 ∨ i = 1 := by
    have h1 : -1 ≤ i := by nlinarith [sq_nonneg r]
    have h2 : i ≤ 1 := by nlinarith [sq_nonneg r]
    omega
  rcases hr with rfl|rfl|rfl <;> rcases hi with rfl|rfl|rfl <;> norm_num at h <;> decide

theorem gaussian_cube {x y z : ℕ} (hyz : y.Coprime z)
    (h : x^2 + z^8 = y^3) :
    ∃ w : GaussianInt, w^3 = ⟨(z : ℤ)^4,(x : ℤ)⟩ := by
  let A : GaussianInt := ⟨(z : ℤ)^4,(x : ℤ)⟩
  let B : GaussianInt := ⟨(z : ℤ)^4,-(x : ℤ)⟩
  have he : (x : ℤ)^2 + (z : ℤ)^8 = (y : ℤ)^3 := by exact_mod_cast h
  have hab : A * B = (y : GaussianInt)^3 := by
    rw [← Nat.cast_pow]
    ext <;> simp [A,B,pow_succ] <;> linarith only [he]
  have hsum : A + B = ((2 * z^4 : ℕ) : GaussianInt) := by
    ext <;> simp [A,B,pow_succ]; ring
  have hc : Nat.Coprime (2 * z^4) (y^3) :=
    ((Nat.coprime_two_left.mpr (y_odd hyz h)).mul_left (hyz.symm.pow_left 4)).pow_right 3
  have hcp : IsCoprime (A + B) (A * B) := by
    rw [hsum,hab,← Nat.cast_pow]
    exact hc.cast
  have hp : IsCoprime A B := by
    apply IsCoprime.of_add_mul_left_left (z := 1)
    simpa using hcp.of_mul_right_right
  obtain ⟨w,e,hw⟩ := exists_associated_pow_of_mul_eq_pow' hp hab
  refine ⟨w * (e : GaussianInt)^3,?_⟩
  change _ = A
  rw [mul_pow, ← pow_mul, show 3 * 3 = (4:ℕ) * 2 + 1 by decide,
    pow_succ (e : GaussianInt),pow_mul,unit_four,one_pow,one_mul,hw]

theorem gaussian_cubic_factors {x y z : ℕ} (hx : 0 < x) (hz : 0 < z)
    (hyz : y.Coprime z) (h : x^2 + z^8 = y^3) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ y = a^2 + b^2 ∧
      (b^3 = z^4 + 3*b*a^2 ∨ 3*b*a^2 = z^4 + b^3) := by
  obtain ⟨⟨r,i⟩,hw⟩ := gaussian_cube hyz h
  have hr : r^3 - 3*r*i^2 = (z : ℤ)^4 := by
    have H := congrArg Zsqrtd.re hw
    simp [pow_succ] at H
    linarith only [H]
  have hi : 3*r^2*i - i^3 = (x : ℤ) := by
    have H := congrArg Zsqrtd.im hw
    simp [pow_succ] at H
    linarith only [H]
  have hp : i ≠ 0 := by intro h0; rw [h0] at hi; simp at hi; omega
  have hq : r ≠ 0 := by
    intro h0; rw [h0] at hr
    have hz' : 0 < (z:ℤ)^4 := pow_pos (by omega) _
    linarith only [hr,hz']
  have gy : y = i.natAbs^2 + r.natAbs^2 := by
    apply (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 3 ≠ 0)).mp
    rw [← h]
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add,Nat.cast_pow]
    rw [Int.natAbs_sq,Int.natAbs_sq,← hi,show (z:ℤ)^8 = ((z:ℤ)^4)^2 by ring,← hr]
    ring
  have hd : r.natAbs ∣ z^4 := by
    have hd' : r ∣ (z : ℤ)^4 := ⟨r^2 - 3*i^2,by rw [← hr]; ring⟩
    simpa using Int.natAbs_dvd_natAbs.mpr hd'
  have hc := Nat.Coprime.of_dvd_right hd (hyz.pow_right 4)
  rw [gy, Nat.coprime_comm, Nat.coprime_add_iff_left (dvd_pow_self _ (by decide : 2 ≠ 0)), Nat.coprime_comm] at hc
  have hcop : i.natAbs.Coprime r.natAbs := (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp hc
  refine ⟨i.natAbs,r.natAbs,by omega,by omega,hcop,gy,?_⟩
  rcases le_total 0 r with hp'|hn'
  · left
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    rw [Int.natAbs_sq,Int.natAbs_of_nonneg hp']
    linarith only [hr]
  · right
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    rw [Int.natAbs_sq,show (r.natAbs:ℤ) = -r by omega]
    linarith only [hr]

end FctCube8.Bruin

end Bundled_BruinGaussian

/- BruinSplit -/
section Bundled_BruinSplit

namespace FctCube8.Bruin

theorem split_pow {A B z n : ℕ} (hp : A.Coprime B) (h : A*B=z^n) :
    ∃ s t : ℕ, A=s^n ∧ B=t^n := by
  have hu : IsUnit (gcd A B) := by rw [gcd_eq_nat_gcd,hp.gcd_eq_one]; exact isUnit_one
  have hv : IsUnit (gcd B A) := by rw [gcd_eq_nat_gcd,hp.symm.gcd_eq_one]; exact isUnit_one
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow hu h
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow hv ((mul_comm B A).trans h)
  exact ⟨s,t,hs,ht⟩

theorem split_prime_left {A B p C e : ℕ} (hp : Nat.Prime p) (hcop : A.Coprime B)
    (h : A*B=p^e*C) (hB : ¬ p ∣ B) : ∃ P : ℕ, A=p^e*P ∧ P*B=C ∧ P.Coprime B := by
  have hpb := (hp.coprime_iff_not_dvd.mpr hB).pow_left e
  have hd : p^e ∣ A := hpb.dvd_of_dvd_mul_right ⟨C,h⟩
  obtain ⟨P,rfl⟩ := hd
  rw [mul_assoc] at h
  exact ⟨P,rfl,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) h,
    Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hcop⟩

theorem split_prime {A B p C e : ℕ} (hp : Nat.Prime p) (hcop : A.Coprime B)
    (h : A*B=p^e*C) :
    (∃ P : ℕ, A=p^e*P ∧ P*B=C ∧ P.Coprime B) ∨
    (∃ Q : ℕ, B=p^e*Q ∧ Q*A=C ∧ Q.Coprime A) := by
  by_cases hb : p ∣ B
  · have ha : ¬ p ∣ A := by
      intro ha
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop ha hb)
    exact Or.inr (split_prime_left hp hcop.symm ((mul_comm B A).trans h) ha)
  exact Or.inl (split_prime_left hp hcop h hb)

theorem split_prime_pow {A B p z n e : ℕ} (hp : Nat.Prime p) (hcop : A.Coprime B)
    (h : A*B=p^e*z^n) :
    (∃ m k : ℕ, A=p^e*m^n ∧ B=k^n) ∨
    (∃ m k : ℕ, B=p^e*m^n ∧ A=k^n) := by
  rcases split_prime hp hcop h with ⟨P,hA,hP,hc⟩ | ⟨Q,hB,hQ,hc⟩
  · obtain ⟨m,k,hm,hk⟩ := split_pow hc hP
    exact Or.inl ⟨m,k,by rw [hA,hm],hk⟩
  · obtain ⟨m,k,hm,hk⟩ := split_pow hc hQ
    exact Or.inr ⟨m,k,by rw [hB,hm],hk⟩

theorem split_eighth {A B z e : ℕ} (hcop : A.Coprime B)
    (h : A*B=2^e*(243*z^8)) :
    (∃ m k : ℕ, A=2^e*(243*m^8) ∧ B=k^8) ∨
    (∃ m k : ℕ, A=2^e*m^8 ∧ B=243*k^8) ∨
    (∃ m k : ℕ, B=2^e*(243*m^8) ∧ A=k^8) ∨
    (∃ m k : ℕ, B=2^e*m^8 ∧ A=243*k^8) := by
  rcases split_prime Nat.prime_two hcop h with ⟨P,hA,hP,hc⟩ | ⟨Q,hB,hQ,hc⟩
  · rcases split_prime_pow (e:=5) Nat.prime_three hc hP with ⟨m,k,hm,hk⟩ | ⟨m,k,hm,hk⟩
    · exact Or.inl ⟨m,k,by rw [hA,hm]; rfl,hk⟩
    · exact Or.inr (Or.inl ⟨k,m,by rw [hA,hk],hm⟩)
  · rcases split_prime_pow (e:=5) Nat.prime_three hc hQ with ⟨m,k,hm,hk⟩ | ⟨m,k,hm,hk⟩
    · exact Or.inr (Or.inr (Or.inl ⟨m,k,by rw [hB,hm]; rfl,hk⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k,m,by rw [hB,hk],hm⟩))

theorem extract_factor {a b z : ℕ} (hb : 0 < b)
    (h : b^3 = z^4 + 3*b*a^2 ∨ 3*b*a^2 = z^4 + b^3) :
    ∃ c : ℕ, b*c=z^4 ∧ (b^2=3*a^2+c ∨ 3*a^2=b^2+c) := by
  have hd : b ∣ z^4 := by
    have hd1 : b ∣ b^3 := dvd_pow_self _ (by decide)
    have hd2 : b ∣ 3*b*a^2 := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rcases h with h|h
    · exact (Nat.dvd_add_iff_left hd2).mpr (h ▸ hd1 : b ∣ z^4 + 3*b*a^2)
    · exact (Nat.dvd_add_iff_left hd1).mpr (h ▸ hd2 : b ∣ z^4 + b^3)
  obtain ⟨c,hc⟩ := hd
  refine ⟨c,hc.symm,?_⟩
  rcases h with h|h
  · left; apply Nat.eq_of_mul_eq_mul_left hb
    linarith only [h,hc]
  · right; apply Nat.eq_of_mul_eq_mul_left hb
    linarith only [h,hc]

theorem cp_of_plus_or {b c d m : ℕ} (hd : b.Coprime d) (hm : b ∣ m)
    (h : m=d+c ∨ d=m+c) : b.Coprime c := by
  rcases h with h|h
  · rw [h] at hm
    apply Nat.coprime_of_dvd
    intro p hp hpb hpc
    have hpd := (Nat.dvd_add_iff_left hpc).mpr (dvd_trans hpb hm)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hd hpb hpd)
  · rw [h] at hd
    exact (Nat.coprime_add_iff_right hm).mp hd

theorem sq_mod3_one {u : ℕ} (h : ¬ 3 ∣ u) : u^2 % 3 = 1 := by
  rw [Nat.pow_mod]
  rcases (show u % 3 = 1 ∨ u % 3 = 2 by omega) with h'|h' <;> rw [h']

theorem sq_mod3_total (u : ℕ) : u^2 % 3 = 0 ∨ u^2 % 3 = 1 := by
  by_cases h : 3 ∣ u
  · exact Or.inl (Nat.dvd_iff_mod_eq_zero.mp <| dvd_pow h (by decide))
  exact Or.inr (sq_mod3_one h)

theorem not_sq_add_sq {u v : ℕ} (h : ¬ 3 ∣ u) (he : 3 ∣ u^2 + v^2) : False := by
  have hu := sq_mod3_one h
  have hv := sq_mod3_total v
  omega

theorem away_three {a b c z : ℕ} (hcop : a.Coprime b)
    (h : b^2=3*a^2+c ∨ 3*a^2=b^2+c) (hbc : b*c=z^4) (hb : ¬ 3 ∣ b) :
    ∃ u v : ℕ, b=u^4 ∧ c=v^4 ∧ u.Coprime v ∧ u^8=v^4+3*a^2 := by
  have hpd := (Nat.prime_three.coprime_iff_not_dvd.mpr hb).symm.mul_right (hcop.symm.pow_right 2)
  have hc := cp_of_plus_or hpd (dvd_pow_self _ (by decide : 2 ≠ 0)) h
  obtain ⟨u,v,hu,hv⟩ := split_pow hc hbc
  rw [hu,hv,Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at hc
  refine ⟨u,v,hu,hv,hc,?_⟩
  rcases h with h|h
  · rw [show u^8=(u^4)^2 by ring,← hu,← hv,h,add_comm]
  · exfalso
    apply not_sq_add_sq (v:=v^2) hb
    rw [show (v^2)^2=v^4 by ring,← hv,← h]
    exact dvd_mul_right _ _

theorem at_three {a b c z : ℕ} (hcop : a.Coprime b)
    (h : b^2=3*a^2+c ∨ 3*a^2=b^2+c) (hbc : b*c=z^4) (hb : 3 ∣ b) :
    ∃ u v : ℕ, b=27*u^4 ∧ c=3*v^4 ∧ a.Coprime v ∧ u.Coprime v ∧
      a^2=v^4+243*u^8 ∧ z=3*u*v := by
  have ha : ¬ 3 ∣ a := by
    intro h3
    exact Nat.prime_three.ne_one (Nat.eq_one_of_dvd_coprimes hcop h3 hb)
  have hc : 3 ∣ c := by
    have ht := dvd_pow hb (by decide : 2 ≠ 0)
    omega
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨C,rfl⟩ := hc
  have h' : 3*B^2=a^2+C ∨ a^2=3*B^2+C := by
    rcases h with h|h
    · left; linarith only [h]
    · right; linarith only [h]
  have hcB := Nat.Coprime.of_dvd_right (dvd_mul_left B 3) hcop
  have hBC := cp_of_plus_or (hcB.symm.pow_right 2)
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) 3) h'
  have hnC : ¬ 3 ∣ C := by
    have h3 := sq_mod3_one ha
    omega
  have hp : (9*B).Coprime C :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hnC).pow_left 2).mul_left hBC
  have he : (9*B)*C=z^4 := by linarith only [hbc]
  obtain ⟨t,v,ht,hv⟩ := split_pow hp he
  have ht' : 3 ∣ t := Nat.prime_three.dvd_of_dvd_pow (n:=4) (by rw [← ht]; omega)
  obtain ⟨u,rfl⟩ := ht'
  have hB : B=9*u^4 := by linarith only [ht]
  have hu : u.Coprime v := by
    rw [hB,hv] at hBC
    exact Nat.Coprime.of_dvd (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
      (dvd_pow_self _ (by decide)) hBC
  have hea : a^2=v^4+243*u^8 := by
    rw [hB,hv] at h'
    rcases h' with h'|h'
    · exfalso
      apply not_sq_add_sq (v:=v^2) ha
      rw [show (v^2)^2=v^4 by ring,← h']
      exact dvd_mul_right _ _
    · linarith only [h']
  have hav : a.Coprime v := by
    apply Nat.coprime_of_dvd
    intro p hpr hpa hpv
    have hpd : p ∣ 243*u^8 := (Nat.dvd_add_iff_right (dvd_pow hpv (by decide : 4 ≠ 0))).mpr
      (by rw [← hea]; exact dvd_pow hpa (by decide))
    rcases hpr.dvd_mul.mp hpd with hp3|hpu
    · have hp3' : p ∣ 3 := hpr.dvd_of_dvd_pow (n:=5) hp3
      have hpn : p ∣ 3*B := dvd_mul_of_dvd_left hp3' _
      exact hpr.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpa hpn)
    · exact hpr.ne_one (Nat.eq_one_of_dvd_coprimes hu (hpr.dvd_of_dvd_pow hpu) hpv)
  refine ⟨u,v,by rw [hB]; ring,by rw [hv],hav,hu,hea,?_⟩
  apply (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4 ≠ 0)).mp
  rw [← he,ht,hv,← mul_pow]

end FctCube8.Bruin

end Bundled_BruinSplit

/- FctGenocchiPort -/
/- Adapted from yachi/lean-playground, PerfectCuboid files FermatTriangle and Genocchi,
including IsCongruent. Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
Source blobs a403e9332678ade2d043a55d14bbde1d99ccb82b and f42da602e4cf04efbedbaa7c1a96d02cdc3fc347.
Standalone port omitting elliptic-curve and unused two-times-prime results. -/
section Bundled_FctGenocchiPort

namespace FermatTriangle

def IsSqAreaTriangle (x y z s : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < s ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y = 2 * s ^ 2

namespace IsSqAreaTriangle

variable {x y z s : ℤ}

theorem swap (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle y x z s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hy, hx, hs, by linear_combination h1, by linear_combination h2⟩

theorem abs_hyp (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle x y |z| s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hx, hy, hs, by rw [sq_abs]; exact h1, h2⟩

theorem hyp_pos (h : IsSqAreaTriangle x y z s) (hz : 0 ≤ z) : 0 < z := by
  obtain ⟨hx, hy, -, h1, -⟩ := h
  rcases hz.lt_or_eq with hz | rfl
  · exact hz
  · nlinarith

end IsSqAreaTriangle

theorem exists_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) : ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime h heq
  · refine ⟨|r|, abs_pos.mpr ?_, by rw [sq_abs, hr]⟩
    rintro rfl
    simp at hr
    omega
  · nlinarith [sq_nonneg r]

theorem exists_sq_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) (hb : 0 < b) : ∃ r t : ℤ, 0 < r ∧ 0 < t ∧ a = r ^ 2 ∧ b = t ^ 2 := by
  obtain ⟨r, hr, hr'⟩ := exists_sq_eq_of_isCoprime h heq ha
  obtain ⟨t, ht, ht'⟩ := exists_sq_eq_of_isCoprime h.symm (by rw [mul_comm]; exact heq) hb
  exact ⟨r, t, hr, ht, hr', ht'⟩

theorem isCoprime_left_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, -v, by linear_combination huv⟩

theorem isCoprime_left_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u - v, v, by linear_combination huv⟩

theorem isCoprime_right_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v + u, u, by linear_combination huv⟩

theorem isCoprime_right_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v - u, u, by linear_combination huv⟩

theorem isCoprime_sub_add_of_odd {m n : ℤ} (h : IsCoprime m n) (hodd : Odd (m - n)) :
    IsCoprime (m - n) (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, hk⟩ := hodd
  exact ⟨1 - k * (u - v), -(k * (u + v)), by linear_combination (-2 * k) * huv + hk⟩

theorem isCoprime_of_isCoprime_add_sub {u v : ℤ} (h : IsCoprime (u + v) (u - v)) :
    IsCoprime u v := by
  obtain ⟨α, β, hαβ⟩ := h
  exact ⟨α + β, α - β, by linear_combination hαβ⟩

theorem descent_of_odd {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z)
    (hc : IsCoprime x y) (hx : x % 2 = 1) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  obtain ⟨hx0, hy0, hs0, h1, h2⟩ := h
  have hpt : PythagoreanTriple x y z := by unfold PythagoreanTriple; linear_combination h1
  obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
    hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hx hz
  have hm : 0 < m := by
    rcases hm0.lt_or_eq with hm | rfl
    · exact hm
    · simp at hy0
  have hn : 0 < n := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  have hnm : n < m := by
    by_contra hnm
    rw [not_lt] at hnm
    nlinarith
  have hcop : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hodd : Odd (m - n) := by
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hprod : m * (n * ((m - n) * (m + n))) = s ^ 2 := by
    have : 2 * (m * (n * ((m - n) * (m + n)))) = 2 * s ^ 2 := by linear_combination h2
    exact mul_left_cancel₀ two_ne_zero this
  have hsub : 0 < m - n := by omega
  have hadd : 0 < m + n := by omega

  have hc1 : IsCoprime m (n * ((m - n) * (m + n))) :=
    hcop.mul_right ((isCoprime_left_sub hcop).mul_right (isCoprime_left_add hcop))
  obtain ⟨a, e, ha, -, ham, hen⟩ := exists_sq_sq_eq_of_isCoprime hc1 hprod hm (by positivity)
  have hc2 : IsCoprime n ((m - n) * (m + n)) :=
    (isCoprime_right_sub hcop).mul_right (isCoprime_right_add hcop)
  obtain ⟨b, f, hb, -, hbn, hf⟩ := exists_sq_sq_eq_of_isCoprime hc2 hen hn (by positivity)
  have hc3 : IsCoprime (m - n) (m + n) := isCoprime_sub_add_of_odd hcop hodd
  obtain ⟨d, c, hd, hc, hdmn, hcmn⟩ := exists_sq_sq_eq_of_isCoprime hc3 hf hsub hadd

  have hcd : Even (c + d) := by
    have h2m : Even (c ^ 2 + d ^ 2) := ⟨m, by linear_combination -hcmn - hdmn⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2m
    exact Int.even_add.mpr h2m
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, c = u + v := ⟨c - u, by ring⟩
  obtain rfl : d = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega

  have hsq : u ^ 2 + v ^ 2 = a ^ 2 := by
    have : 2 * (u ^ 2 + v ^ 2) = 2 * a ^ 2 := by linear_combination -hcmn - hdmn + 2 * ham
    exact mul_left_cancel₀ two_ne_zero this
  have h2uv : 2 * (u * v) = b ^ 2 := by
    have : 2 * (2 * (u * v)) = 2 * b ^ 2 := by linear_combination hdmn - hcmn + 2 * hbn
    exact mul_left_cancel₀ two_ne_zero this
  have hbe : Even b := by
    rw [← Int.even_pow' two_ne_zero, ← h2uv]
    exact even_two_mul _
  obtain ⟨b', rfl⟩ := hbe
  have hb' : 0 < b' := by omega
  have huv : u * v = 2 * b' ^ 2 := by
    have : 2 * (u * v) = 2 * (2 * b' ^ 2) := by linear_combination h2uv
    exact mul_left_cancel₀ two_ne_zero this
  have hcop' : IsCoprime u v := by
    apply isCoprime_of_isCoprime_add_sub
    have := hc3.symm
    rw [hcmn, hdmn] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)
  have hlt : a < m ^ 2 + n ^ 2 := by
    have h1 : a ≤ a ^ 2 := by rw [sq]; exact le_mul_of_one_le_left ha.le (by omega)
    have h2 : m ≤ m ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hm.le (by omega)
    have h3 : 1 ≤ n ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    linarith
  exact ⟨u, v, a, b', ⟨hu0, hv, hb', hsq, huv⟩, ha, hcop', hlt⟩

theorem descent {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z) (hc : IsCoprime x y) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · rcases Int.emod_two_eq_zero_or_one y with hy | hy
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy)
      rw [Int.isUnit_iff] at this
      omega
    · exact descent_of_odd h.swap hz hc.symm hy
  · exact descent_of_odd h hz hc hx

theorem not_isSqAreaTriangle_of_isCoprime :
    ∀ (k : ℕ) {x y z s : ℤ}, 0 < z → z ≤ k → IsSqAreaTriangle x y z s → IsCoprime x y → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z s hz hzk h hc
    obtain ⟨x', y', z', s', h', hz', hc', hlt⟩ := descent h hz hc
    refine ih z'.toNat ?_ hz' (Int.self_le_toNat z') h' hc'
    omega

theorem IsSqAreaTriangle.exists_isCoprime {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ IsCoprime x' y' := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := by
    by_contra hx'
    rw [not_lt] at hx'
    nlinarith
  have hy' : 0 < y' := by
    by_contra hy'
    rw [not_lt] at hy'
    nlinarith

  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -h1⟩
  have h1' : x' ^ 2 + y' ^ 2 = z' ^ 2 := by
    have : (g : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2) = (g : ℤ) ^ 2 * z' ^ 2 := by linear_combination h1
    exact mul_left_cancel₀ hg2 this

  obtain ⟨t, ht⟩ : (g : ℤ) ∣ 2 * s := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨2 * (x' * y'), by linear_combination -2 * h2⟩
  have ht2 : t ^ 2 = 2 * (x' * y') := by
    have : (g : ℤ) ^ 2 * t ^ 2 = (g : ℤ) ^ 2 * (2 * (x' * y')) := by
      linear_combination -(2 * s + g * t) * ht - 2 * h2
    exact mul_left_cancel₀ hg2 this
  have hte : Even t := by
    rw [← Int.even_pow' two_ne_zero, ht2]
    exact even_two_mul _
  obtain ⟨t', rfl⟩ := hte
  have hs' : s = g * t' := by
    have : 2 * s = 2 * (g * t') := by linear_combination ht
    exact mul_left_cancel₀ two_ne_zero this
  have hxy : x' * y' = 2 * t' ^ 2 := by
    have : 2 * (x' * y') = 2 * (2 * t' ^ 2) := by linear_combination -ht2
    exact mul_left_cancel₀ two_ne_zero this
  have ht' : 0 < t' := by
    by_contra ht'
    rw [not_lt] at ht'
    nlinarith
  exact ⟨x', y', z', t', ⟨hx', hy', ht', h1', hxy⟩, Int.isCoprime_iff_gcd_eq_one.mpr hcop⟩

theorem not_isSqAreaTriangle (x y z s : ℤ) : ¬ IsSqAreaTriangle x y z s := by
  intro h
  obtain ⟨x', y', z', s', h', hc⟩ := h.exists_isCoprime
  have h'' := h'.abs_hyp
  exact not_isSqAreaTriangle_of_isCoprime |z'|.toNat (h''.hyp_pos (abs_nonneg _))
    (Int.self_le_toNat _) h'' hc

theorem not_isSquare_mul_mul_sq_sub_sq {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    ¬ IsSquare (m * n * (m ^ 2 - n ^ 2)) := by
  rintro ⟨s, hs⟩
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
  have hlt : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hnm two_ne_zero
  apply not_isSqAreaTriangle ((m : ℤ) ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) s
  have hs' : (m : ℤ) * n * (m ^ 2 - n ^ 2) = s * s := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub hle]
    exact_mod_cast hs
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hn.trans hnm
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hsub : (0 : ℤ) < m ^ 2 - n ^ 2 := by
    have : (n : ℤ) ^ 2 < m ^ 2 := by exact_mod_cast hlt
    linarith
  have hs0 : (0 : ℤ) < s := by
    have : (0 : ℤ) < m * n * (m ^ 2 - n ^ 2) := mul_pos (mul_pos hm0 hn0) hsub
    rw [hs'] at this
    nlinarith
  exact ⟨hsub, mul_pos (mul_pos two_pos hm0) hn0, hs0, by ring, by linear_combination 2 * hs'⟩

theorem not_isSquare_sq_add_sq_and_sq_sub_sq {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    ¬ (IsSquare (a ^ 2 + b ^ 2) ∧ IsSquare (a ^ 2 - b ^ 2)) := by
  rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  have hle : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba.le 2
  have hc' : (a : ℤ) ^ 2 + b ^ 2 = c * c := by exact_mod_cast hc
  have hd' : (a : ℤ) ^ 2 - b ^ 2 = d * d := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub hle]
    exact_mod_cast hd
  have hcd : (d : ℤ) < c := by
    by_contra h
    rw [not_lt] at h
    have : (c : ℤ) * c ≤ d * d := by
      have h0 : (0 : ℤ) ≤ c := by positivity
      nlinarith
    have : (0 : ℤ) < b := by exact_mod_cast hb
    nlinarith
  apply not_isSqAreaTriangle ((c : ℤ) + d) (c - d) (2 * a) b
  have : (0 : ℤ) ≤ d := by positivity
  have : (0 : ℤ) < b := by exact_mod_cast hb
  exact ⟨by omega, by omega, this, by linear_combination -2 * hc' - 2 * hd',
    by linear_combination -hc' + hd'⟩

theorem not_congruent_one : ¬ ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y = 2 := by
  rintro ⟨x, y, z, hx, hy, h1, h2⟩

  set D : ℤ := x.den * y.den * z.den with hD
  have hDq : (D : ℚ) = x.den * y.den * z.den := by simp [hD]
  have hD0 : (0 : ℚ) < D := by rw [hDq]; positivity
  have hX : (x.num : ℚ) * y.den * z.den = x * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hY : (y.num : ℚ) * x.den * z.den = y * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hZ : (z.num : ℚ) * x.den * y.den = z * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  apply not_isSqAreaTriangle (x.num * y.den * z.den) (y.num * x.den * z.den)
    (z.num * x.den * y.den) D
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℚ) < x.num * y.den * z.den := by rw [hX]; positivity
    exact_mod_cast this
  · have : (0 : ℚ) < y.num * x.den * z.den := by rw [hY]; positivity
    exact_mod_cast this
  · exact_mod_cast hD0
  · have : ((x.num : ℚ) * y.den * z.den) ^ 2 + ((y.num : ℚ) * x.den * z.den) ^ 2 =
        ((z.num : ℚ) * x.den * y.den) ^ 2 := by
      rw [hX, hY, hZ]; linear_combination (D : ℚ) ^ 2 * h1
    exact_mod_cast this
  · have : ((x.num : ℚ) * y.den * z.den) * ((y.num : ℚ) * x.den * z.den) = 2 * (D : ℚ) ^ 2 := by
      rw [hX, hY]; linear_combination (D : ℚ) ^ 2 * h2
    exact_mod_cast this

end FermatTriangle

namespace PerfectCuboid.CongruentRank
def IsCongruent (N : ℚ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * N
end PerfectCuboid.CongruentRank

namespace FermatTriangle

theorem sq_split {p a b w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hab : IsCoprime a b) (ha : 0 < a)
    (hb : 0 < b) (h : a * b = p * w ^ 2) :
    (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = p * A ^ 2 ∧ b = B ^ 2) ∨
      (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = A ^ 2 ∧ b = p * B ^ 2) := by
  rcases hp.dvd_or_dvd (⟨w ^ 2, h⟩ : p ∣ a * b) with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · have ha' : 0 < a' := pos_of_mul_pos_right ha hp0.le
    have h' : a' * b = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_left_right) h' ha' hb
    exact Or.inl ⟨A, B, hA, hB, rfl, rfl⟩
  · have hb' : 0 < b' := pos_of_mul_pos_right hb hp0.le
    have h' : a * b' = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_right_right) h' ha hb'
    exact Or.inr ⟨A, B, hA, hB, rfl, rfl⟩

theorem four_factor {p F₁ F₂ F₃ F₄ w : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (h12 : IsCoprime F₁ F₂) (h13 : IsCoprime F₁ F₃) (h14 : IsCoprime F₁ F₄)
    (h23 : IsCoprime F₂ F₃) (h24 : IsCoprime F₂ F₄) (h34 : IsCoprime F₃ F₄)
    (h1 : 0 < F₁) (h2 : 0 < F₂) (h3 : 0 < F₃) (h4 : 0 < F₄)
    (h : F₁ * F₂ * F₃ * F₄ = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((F₁ = p * A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = p * B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = p * C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = p * D ^ 2)) := by
  have hc1 : IsCoprime F₁ (F₂ * (F₃ * F₄)) := h12.mul_right (h13.mul_right h14)
  have hc2 : IsCoprime F₂ (F₃ * F₄) := h23.mul_right h24
  rcases sq_split hp hp0 hc1 h1 (by positivity)
      (by rw [← h]; ring : F₁ * (F₂ * (F₃ * F₄)) = p * w ^ 2) with
    ⟨A, R, hA, -, rfl, hR⟩ | ⟨A, R, hA, -, rfl, hR⟩
  ·
    obtain ⟨B, S, hB, -, rfl, hS⟩ :=
      exists_sq_sq_eq_of_isCoprime hc2 hR h2 (by positivity)
    obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
    exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · rcases sq_split hp hp0 hc2 h2 (by positivity) hR with
      ⟨B, S, hB, -, rfl, hS⟩ | ⟨B, S, hB, -, rfl, hS⟩
    · obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
      exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    · rcases sq_split hp hp0 h34 h3 h4 hS with
        ⟨C, D, hC, hD, rfl, rfl⟩ | ⟨C, D, hC, hD, rfl, rfl⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩

theorem dvd_of_dvd_sq_sub_mul_sq {p : ℕ} [Fact p.Prime] {c x y : ℤ}
    (hc : ¬ IsSquare (c : ZMod p)) (h : (p : ℤ) ∣ x ^ 2 - c * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hy : (p : ℤ) ∣ y := by
    by_contra hy
    have hy0 : (y : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : ((x ^ 2 - c * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at h0
    apply hc
    refine ⟨(x : ZMod p) / y, ?_⟩
    field_simp
    linear_combination -h0
  refine ⟨hpr.dvd_of_dvd_pow (n := 2) ?_, hy⟩
  obtain ⟨k, hk⟩ := hy
  obtain ⟨l, hl⟩ := h
  exact ⟨l + c * p * k ^ 2, by rw [hk] at hl; linear_combination hl⟩

theorem exists_rs {u v A : ℤ} (hu : 0 < u) (hv : 0 < v) (hA : 0 < A) (h : u ^ 2 + v ^ 2 = A ^ 2)
    (hc : IsCoprime u v) :
    ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by

  have key : ∀ {u v : ℤ}, 0 < u → 0 < v → u ^ 2 + v ^ 2 = A ^ 2 → IsCoprime u v → u % 2 = 1 →
      ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
        u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
    intro u v hu hv h hc hodd
    have hpt : PythagoreanTriple u v A := by unfold PythagoreanTriple; linear_combination h
    obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
      hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hodd hA
    have hm : 0 < m := by
      rcases hm0.lt_or_eq with hm | rfl
      · exact hm
      · simp at hv
    have hn : 0 < n := by
      by_contra hn
      rw [not_lt] at hn
      nlinarith
    have hnm : n < m := by
      by_contra hnm
      rw [not_lt] at hnm
      nlinarith
    refine ⟨m, n, hn, hnm, Int.isCoprime_iff_gcd_eq_one.mpr hmn, ?_, by ring, rfl⟩
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2
  · rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hu2) (Int.dvd_of_emod_eq_zero hv2)
      rw [Int.isUnit_iff] at this
      omega
    · obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ :=
        key hv hu (by linear_combination h) hc.symm hv2
      exact ⟨r, s, h1, h2, h3, h4, by rw [mul_comm]; exact h5, h6⟩
  · exact key hu hv h hc hu2

theorem exists_half {r s A C D : ℤ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hr : r = A ^ 2)
    (h3 : r - s = C ^ 2) (h4 : r + s = D ^ 2) (hcop : IsCoprime (r - s) (r + s)) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u ^ 2 + v ^ 2 = A ^ 2 ∧ 2 * (u * v) = s ∧ IsCoprime u v := by
  have hcd : Even (C + D) := by
    have h2 : Even (C ^ 2 + D ^ 2) := ⟨r, by linear_combination -h3 - h4⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2
    exact Int.even_add.mpr h2
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, D = u + v := ⟨D - u, by ring⟩
  obtain rfl : C = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  refine ⟨u, v, hu0, hv, ?_, ?_, ?_⟩
  · have : 2 * (u ^ 2 + v ^ 2) = 2 * A ^ 2 := by linear_combination -h3 - h4 + 2 * hr
    exact mul_left_cancel₀ two_ne_zero this
  · have : 2 * (2 * (u * v)) = 2 * s := by linear_combination h3 - h4
    exact mul_left_cancel₀ two_ne_zero this
  · apply isCoprime_of_isCoprime_add_sub
    have := hcop.symm
    rw [h3, h4] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)

theorem four_factor_rs {p r s w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hs : 0 < s) (hsr : s < r)
    (hc : IsCoprime r s) (hodd : Odd (r - s)) (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((r = p * A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = p * B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = p * C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = p * D ^ 2)) :=
  four_factor hp hp0 hc (isCoprime_left_sub hc) (isCoprime_left_add hc) (isCoprime_right_sub hc)
    (isCoprime_right_add hc) (isCoprime_sub_add_of_odd hc hodd) (by omega) hs (by omega)
    (by omega) h

theorem descent_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ} (hs : 0 < s)
    (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn1 : ¬ IsSquare (((-1 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor_rs hP hP0 hs hsr hc hodd h
  rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  ·
    exfalso
    obtain ⟨-, k, hk⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨2 * A ^ 2, by linear_combination -h3 - h4 + 2 * h1⟩ : (p : ℤ) ∣ C ^ 2 - -1 * D ^ 2)
    exact hcop ⟨⟨A ^ 2, h1⟩, ⟨p * k ^ 2 - A ^ 2, by linear_combination h4 - h1 + (D + p * k) * hk⟩⟩
  ·
    obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ :=
      exists_half hC hD hs h1 h3 h4 (isCoprime_sub_add_of_odd hc hodd)
    obtain ⟨r', s', hs', hsr', hc', hodd', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv

    have hBe : Even B := by
      have : Even ((p : ℤ) * B ^ 2) := ⟨u * v, by linear_combination -h2 - h2uv⟩
      rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
      refine this.resolve_left fun hpe ↦ ?_
      have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
      omega
    obtain ⟨B', rfl⟩ := hBe
    refine ⟨r', s', B', hs', hsr', hc', hodd', ?_, ?_⟩
    · have : 4 * (r' * s' * (r' - s') * (r' + s')) = 4 * (p * B' ^ 2) := by
        linear_combination -2 * hprod + h2uv + h2
      exact mul_left_cancel₀ four_ne_zero this
    · have h1 : A ≤ A ^ 2 := by nlinarith
      nlinarith
  ·
    exfalso
    obtain ⟨hD', hA'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
      (⟨-C ^ 2, by linear_combination -h4 - h3 + 2 * h1⟩ : (p : ℤ) ∣ D ^ 2 - 2 * A ^ 2)
    have hr : (p : ℤ) ∣ r := h1 ▸ dvd_pow hA' two_ne_zero
    have hrs : (p : ℤ) ∣ r + s := h4 ▸ dvd_pow hD' two_ne_zero
    exact hcop ⟨hr, by simpa using dvd_sub hrs hr⟩
  ·
    exfalso
    obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨D ^ 2, by linear_combination -h1 - h2 + h4⟩ : (p : ℤ) ∣ A ^ 2 - -1 * B ^ 2)
    exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, h2 ▸ dvd_pow hB' two_ne_zero⟩

theorem ne_mul_sq_of_descent {m : ℤ}
    (step : ∀ {r s w : ℤ}, 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) = m * w ^ 2 →
      ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
        r' * s' * (r' - s') * (r' + s') = m * w' ^ 2 ∧ r' < r)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ m * w ^ 2 := by
  suffices ∀ k : ℕ, ∀ {r s w : ℤ}, r ≤ k → 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) ≠ m * w ^ 2 from
    this r.toNat (Int.self_le_toNat r) hs hsr hc hodd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r s w hrk hs hsr hc hodd h
    obtain ⟨r', s', w', hs', hsr', hc', hodd', h', hlt⟩ := step hs hsr hc hodd h
    exact ih r'.toNat (by omega) (Int.self_le_toNat r') hs' hsr' hc' hodd' h'

theorem eq_mul_sq_of_squarefree {m R g D : ℤ} (hm : Squarefree m) (hg : g ≠ 0)
    (h : R * g ^ 2 = m * D ^ 2) : ∃ w : ℤ, R = m * w ^ 2 := by
  obtain ⟨k, g₁, D₁, hk, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left D hg)
  have hk2 : ((k : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hk.ne')
  have h' : R * g₁ ^ 2 = m * D₁ ^ 2 :=
    mul_right_cancel₀ hk2 (by linear_combination h)
  have hdvd : g₁ ^ 2 ∣ m * D₁ ^ 2 := ⟨R, by linear_combination -h'⟩
  have hg₁ : g₁ * g₁ ∣ m := by
    rw [← sq]
    exact ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow).dvd_of_dvd_mul_right hdvd
  rcases Int.isUnit_iff.mp (hm g₁ hg₁) with rfl | rfl <;>
    exact ⟨D₁, by linear_combination h'⟩

theorem exists_rs_of_isCongruent {m : ℕ} (hm : Squarefree m)
    (h : PerfectCuboid.CongruentRank.IsCongruent (m : ℚ)) :
    ∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = m * w ^ 2 := by
  obtain ⟨x, y, z, hx, hy, h1, h2⟩ := h

  set D : ℤ := x.den * y.den * z.den with hD
  have hDq : (D : ℚ) = x.den * y.den * z.den := by simp [hD]
  have hD0 : (0 : ℚ) < D := by rw [hDq]; positivity
  have hX : (x.num : ℚ) * y.den * z.den = x * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hY : (y.num : ℚ) * x.den * z.den = y * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hZ : (z.num : ℚ) * x.den * y.den = z * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  set X : ℤ := x.num * y.den * z.den
  set Y : ℤ := y.num * x.den * z.den
  set Z : ℤ := z.num * x.den * y.den
  have hX0 : 0 < X := by
    have : (0 : ℚ) < X := by push_cast [X]; rw [hX]; positivity
    exact_mod_cast this
  have hY0 : 0 < Y := by
    have : (0 : ℚ) < Y := by push_cast [Y]; rw [hY]; positivity
    exact_mod_cast this
  have hXYZ : X ^ 2 + Y ^ 2 = Z ^ 2 := by
    have : (X : ℚ) ^ 2 + (Y : ℚ) ^ 2 = (Z : ℚ) ^ 2 := by
      push_cast [X, Y, Z]; rw [hX, hY, hZ]; linear_combination (D : ℚ) ^ 2 * h1
    exact_mod_cast this
  have hXY : X * Y = 2 * m * D ^ 2 := by
    have : (X : ℚ) * Y = 2 * m * (D : ℚ) ^ 2 := by
      push_cast [X, Y]; rw [hX, hY]; linear_combination (D : ℚ) ^ 2 * h2
    exact_mod_cast this
  clear_value X Y Z D

  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left Y hX0.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := pos_of_mul_pos_left hX0 hg.le
  have hy' : 0 < y' := pos_of_mul_pos_left hY0 hg.le
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ Z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -hXYZ⟩
  have h1' : x' ^ 2 + y' ^ 2 = |z'| ^ 2 := by
    rw [sq_abs]
    exact mul_right_cancel₀ hg2 (by linear_combination hXYZ)
  have hz' : 0 < |z'| := by
    rcases (abs_nonneg z').lt_or_eq with h | h
    · exact h
    · rw [← h] at h1'; nlinarith
  obtain ⟨r, s, hs, hsr, hc, hodd, hprod, -⟩ :=
    exists_rs hx' hy' hz' h1' (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  obtain ⟨w, hw⟩ := eq_mul_sq_of_squarefree (Int.squarefree_natCast.mpr hm) hg.ne'
    (R := r * s * (r - s) * (r + s)) (D := D)
    (mul_left_cancel₀ two_ne_zero (by linear_combination -(g : ℤ) ^ 2 * hprod + hXY))
  exact ⟨r, s, w, hs, hsr, hc, hodd, hw⟩

theorem ne_prime_mul_sq_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_three_mod_eight hp h8) hs hsr hc hodd

theorem not_isCongruent_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    ¬ PerfectCuboid.CongruentRank.IsCongruent (p : ℚ) := fun h ↦ by
  obtain ⟨r, s, w, hs, hsr, hc, hodd, h⟩ := exists_rs_of_isCongruent hp.prime.squarefree h
  exact ne_prime_mul_sq_three_mod_eight hp h8 hs hsr hc hodd h

end FermatTriangle

namespace FctCube8
theorem no_three_mul_square {u v w : ℕ} (hv : 0 < v) (hw : 0 < w)
    (he : u^4 = v^4 + 3*w^2) : False := by
  have hu : 0 < u := by
    by_contra h
    have hz : u = 0 := by omega
    rw [hz] at he
    have hw0 : 0 < w^2 := pow_pos hw _
    omega
  have hu' : (0 : ℚ) < u := by exact_mod_cast hu
  have hv' : (0 : ℚ) < v := by exact_mod_cast hv
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw
  have H : (u:ℚ)^4 = (v:ℚ)^4 + 3*(w:ℚ)^2 := by exact_mod_cast he
  let U : ℚ := u
  let V : ℚ := v
  let W : ℚ := w
  change U^4 = V^4 + 3*W^2 at H
  let D := U*V*W
  have hD : 0 < D := mul_pos (mul_pos hu' hv') hw'
  have hn : ¬ PerfectCuboid.CongruentRank.IsCongruent (3 : ℚ) :=
    FermatTriangle.not_isCongruent_prime_three_mod_eight (p := 3) (by decide) (by decide)
  apply hn
  refine ⟨3*W^2/D, 2*(U*V)^2/D, (U^4+V^4)/D, ?_, ?_, ?_, ?_⟩
  · exact div_pos (by exact mul_pos (by decide) (pow_pos hw' _)) hD
  · exact div_pos (by exact mul_pos (by decide) (pow_pos (mul_pos hu' hv') _)) hD
  · rw [div_pow, div_pow, div_pow, ← add_div]
    congr 1
    have d : (U^4 - V^4)^2 = 9*W^4 := by
      rw [show U^4 - V^4 = 3*W^2 by linarith only [H]]
      ring
    linear_combination -d
  · have hmul : (3 * W^2) * (2 * (U*V)^2) = 2*3*D^2 := by
      dsimp [D]
      ring
    calc
      _ = (2*3*D^2)/D^2 := by rw [div_mul_div_comm, ← pow_two, hmul]
      _ = _ := mul_div_cancel_right₀ _ (pow_ne_zero 2 hD.ne')

end FctCube8

end Bundled_FctGenocchiPort

/- BruinDescent -/
section Bundled_BruinDescent

namespace FctCube8.Bruin

theorem odd_sq_mod8 {x : ℕ} (hx : Odd x) : x^2 % 8 = 1 := by
  rw [Nat.odd_iff] at hx
  rw [Nat.pow_mod]
  have hh : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases hh with h|h|h|h <;> rw [h]

theorem eighth_mod8 (x : ℕ) : x^8 % 8 = 0 ∨ x^8 % 8 = 1 := by
  rcases Nat.even_or_odd x with ⟨y,hy⟩|ho
  · left
    rw [hy,← two_mul,mul_pow]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (by decide : 8 ∣ 2^8) _)
  · right; rw [show x^8=(x^2)^4 by ring,Nat.pow_mod,odd_sq_mod8 ho]

theorem halved_factors {x y C : ℕ} (hp : x.Coprime y) (h : x^2=y^2+4*C) :
    ∃ A B : ℕ, x=A+B ∧ A=y+B ∧ A*B=C ∧ A.Coprime B := by
  have hxy : y ≤ x := by nlinarith
  have hx := sq_mod4 x
  have hy := sq_mod4 y
  obtain ⟨B,hB⟩ : ∃ B, x=y+2*B := ⟨(x-y)/2,by omega⟩
  refine ⟨y+B,B,by omega,rfl,?_,?_⟩
  · rw [hB] at h
    linarith only [h]
  · apply Nat.coprime_of_dvd'
    intro p _ hpa hpb
    have hpy := (Nat.dvd_add_iff_left hpb).mpr hpa
    have hpx : p ∣ x := by rw [hB]; exact dvd_add hpy (dvd_mul_of_dvd_right hpb _)
    rw [Nat.eq_one_of_dvd_coprimes hp hpx hpy]

theorem full_factors {x y C : ℕ} (hp : x.Coprime y) (h : x^2=y^2+C) (ho : Odd C) :
    ∃ A B : ℕ, A=x+y ∧ x=y+B ∧ A*B=C ∧ A.Coprime B := by
  have hxy : y ≤ x := by nlinarith
  obtain ⟨B,hB⟩ := Nat.exists_eq_add_of_le hxy
  have he : (x+y)*B=C := by rw [hB] at h ⊢; linarith only [h]
  refine ⟨x+y,B,rfl,hB,he,?_⟩
  apply Nat.coprime_of_dvd'
  intro p hprime hpa hpb
  have hpd : p ∣ 2*y := by
    apply (Nat.dvd_add_iff_left hpb).mpr
    rw [show 2*y+B=x+y by omega]; exact hpa
  have hp2 : ¬ p ∣ 2 := by
    intro hp2
    have hpc : p ∣ C := by rw [← he]; exact dvd_mul_of_dvd_left hpa _
    exact hprime.ne_one (Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr ho) hp2 hpc)
  have hpy := (hprime.dvd_mul.mp hpd).resolve_left hp2
  have hpx : p ∣ x := by rw [hB]; exact dvd_add hpy hpb
  rw [Nat.eq_one_of_dvd_coprimes hp hpx hpy]

theorem no_second_split {k v m : ℕ} (hc : (k^4).Coprime v)
    (hm : 0 < m) (he : k^8=v^2+15552*m^8) : False := by
  have hh : (k^4)^2=v^2+4*(3*(6*m^2)^4) := by linarith only [he]
  obtain ⟨A,B,hk,_,hp,hcp⟩ := halved_factors hc hh
  have hp' : 0 < A*B := by rw [hp]; positivity
  rcases split_prime_pow (e:=1) Nat.prime_three hcp hp with ⟨a,b,ha,hb⟩ | ⟨a,b,ha,hb⟩
  · have ha' : 0 < a := by
      by_contra h; have : a=0 := by omega
      rw [ha,this] at hp'; simp at hp'
    have hb' : 0 < b := by
      by_contra h; have : b=0 := by omega
      rw [hb,this] at hp'; simp at hp'
    apply FctCube8.no_three_mul_square (u:=k) hb' (pow_pos ha' 2)
    rw [hk,ha,hb]; ring
  · have ha' : 0 < a := by
      by_contra h; have : a=0 := by omega
      rw [ha,this] at hp'; simp at hp'
    have hb' : 0 < b := by
      by_contra h; have : b=0 := by omega
      rw [hb,this] at hp'; simp at hp'
    apply FctCube8.no_three_mul_square (u:=k) hb' (pow_pos ha' 2)
    rw [hk,ha,hb]; ring

theorem no_even_u {a u v : ℕ} (hu : 0 < u) (huv : u.Coprime v)
    (hav : a.Coprime v) (he : a^2=v^4+243*u^8) (heu : Even u) : False := by
  obtain ⟨w,hw⟩ := heu
  rw [← two_mul] at hw
  have hv : Odd v := Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left ⟨w,hw⟩ huv)
  have hv8 := odd_sq_mod8 hv
  have he' : a^2=(v^2)^2+4*(2^6*(243*w^8)) := by
    rw [hw] at he
    linarith only [he]
  obtain ⟨A,B,_,hA,hprod,hcp⟩ := halved_factors (hav.pow_right 2) he'
  rcases split_eighth hcp hprod with ⟨m,k,h1,h2⟩|⟨m,k,h1,h2⟩|⟨m,k,h1,h2⟩|⟨m,k,h1,h2⟩
  · have hk := eighth_mod8 k
    rw [h1,h2] at hA
    norm_num at hA; omega
  · have hk := eighth_mod8 k
    rw [h1,h2] at hA
    norm_num at hA; omega
  · have hm : 0 < m := by
      by_contra hn
      have hm0 : m=0 := by omega
      have hw0 : 0 < w := by omega
      have hp : 0 < A*B := by rw [hprod]; positivity
      rw [h1,hm0] at hp; simp at hp
    have hkv : A.Coprime (v^2) := by
      rw [hA] at hcp ⊢
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_add_self_left.mp hcp).symm
    rw [h2] at hkv
    have hkv' : (k^4).Coprime v :=
      Nat.Coprime.of_dvd (pow_dvd_pow k (by decide)) (dvd_pow_self _ (by decide)) hkv
    apply no_second_split hkv' hm
    rw [h1,h2] at hA
    linarith only [hA]
  · have hk := eighth_mod8 k
    rw [h1,h2] at hA
    norm_num at hA; omega

theorem not_three_v {a u v : ℕ} (hav : a.Coprime v) (he : a^2=v^4+243*u^8) : ¬ 3 ∣ v := by
  intro h3
  have hd : 3 ∣ a^2 := by
    rw [he]; exact dvd_add (dvd_pow h3 (by decide)) (dvd_mul_of_dvd_left (by decide) _)
  exact Nat.prime_three.ne_one (Nat.eq_one_of_dvd_coprimes hav (Nat.prime_three.dvd_of_dvd_pow hd) h3)

theorem odd_u_factors {a u v : ℕ} (hu : 0 < u) (huv : u.Coprime v)
    (hav : a.Coprime v) (he : a^2=v^4+243*u^8) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ Odd m ∧ Odd n ∧ ¬ 3 ∣ n ∧
      u=m*n ∧ 243*m^8=n^8+2*v^2 := by
  have ho : Odd u := Nat.not_even_iff_odd.mp (no_even_u hu huv hav he)
  have ho' : Odd (243*u^8) := Odd.mul (by decide) ho.pow
  have he' : a^2=(v^2)^2+243*u^8 := by linarith only [he]
  obtain ⟨A,B,hA,hB,hprod,hcp⟩ := full_factors (hav.pow_right 2) he' ho'
  have hv3 := not_three_v hav he
  rcases split_prime_pow (e:=5) Nat.prime_three hcp hprod with ⟨m,n,hm,hn⟩ | ⟨m,n,hm,hn⟩
  · have hum : u=m*n := by
      apply (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 8 ≠ 0)).mp
      rw [hm,hn] at hprod
      linarith only [hprod]
    have hp : (243*m^8).Coprime (n^8) := by rw [hm,hn] at hcp; exact hcp
    have hm0 : 0 < m := by
      by_contra h; have : m=0 := by omega
      rw [hum,this] at hu; simp at hu
    have hn0 : 0 < n := by
      by_contra h; have : n=0 := by omega
      rw [hum,this] at hu; simp at hu
    have hmn : m.Coprime n := Nat.Coprime.of_dvd
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) (dvd_pow_self _ (by decide)) hp
    have h3n : ¬ 3 ∣ n := Nat.prime_three.coprime_iff_not_dvd.mp <|
      Nat.Coprime.of_dvd (dvd_mul_of_dvd_left (by decide) _) (dvd_pow_self _ (by decide)) hp
    rw [hum,Nat.odd_mul] at ho
    refine ⟨m,n,hm0,hn0,hmn,ho.1,ho.2,h3n,hum,?_⟩
    linarith only [hA,hB,hm,hn]
  · have h1 := sq_mod3_one hv3
    have h2 := sq_mod3_total (n^4)
    rw [show (n^4)^2=n^8 by ring] at h2
    norm_num at hm; omega

end FctCube8.Bruin

end Bundled_BruinDescent

/- FctCube8Reduction -/
section Bundled_FctCube8Reduction

namespace FctCube8

def Orient (x y z : ℕ) : Prop :=
  x^2+y^3=z^8 ∨ x^2+z^8=y^3 ∨ y^3+z^8=x^2

def Largest (x y z : ℕ) : ℕ := max (x^2) (max (y^3) (z^8))

def cutoff : ℕ := 902576261010649

def Class1999 : Prop :=
  ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z →
    x.Coprime y → x.Coprime z → y.Coprime z →
    x^2+z^8=y^3 → x = 1549034 ∧ y = 15613 ∧ z = 33

def Class2003 : Prop :=
  ∀ (x : ℕ) (v : ℤ) (z : ℕ), 1 < x → 1 < v.natAbs → 1 < z →
    x.Coprime v.natAbs → x.Coprime z → v.natAbs.Coprime z →
    (z : ℤ)^8 + v^3 = (x : ℤ)^2 →
    x = 30042907 ∧ v = 96222 ∧ z = 43

theorem classify_orient (c99 : Class1999) (c03 : Class2003)
    (x y z : ℕ) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (h : Orient x y z) :
    (x = 1549034 ∧ y = 15613 ∧ z = 33) ∨
    (x = 30042907 ∧ y = 96222 ∧ z = 43) := by
  rcases h with h | h | h
  · have he : (x : ℤ)^2 + (y : ℤ)^3 = (z : ℤ)^8 := by exact_mod_cast h
    have he' : (z : ℤ)^8 + (-(y : ℤ))^3 = (x : ℤ)^2 := by
      rw [neg_pow]; norm_num; linarith only [he]
    have h3 := c03 x (-(y : ℤ)) z hx (by simpa using hy) hz
      (by simpa using hxy) hxz (by simpa using hyz) he'
    omega
  · exact Or.inl (c99 x y z hx hy hz hxy hxz hyz h)
  · have he : (y : ℤ)^3 + (z : ℤ)^8 = (x : ℤ)^2 := by exact_mod_cast h
    obtain ⟨h1,h2,h3⟩ := c03 x (y : ℤ) z hx (by simpa using hy) hz
      (by simpa using hxy) hxz (by simpa using hyz) ((add_comm _ _).trans he)
    exact Or.inr ⟨h1,by exact_mod_cast h2,h3⟩

theorem cutoff_from_classification (c99 : Class1999) (c03 : Class2003) :
  ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
   (x^2+y^3=z^8 ∨ x^2+z^8=y^3 ∨ y^3+z^8=x^2) →
   max (x^2) (max (y^3) (z^8)) ≤ 902576261010649 := by
  intro x y z hx hy hz hxy hxz hyz h
  rcases classify_orient c99 c03 x y z hx hy hz hxy hxz hyz h with h | h
  · rcases h with ⟨rfl,rfl,rfl⟩
    norm_num [max_def]
  · rcases h with ⟨rfl,rfl,rfl⟩
    norm_num [max_def]

theorem solutions_verified :
    Orient 1549034 15613 33 ∧ Orient 30042907 96222 43 ∧
    Nat.Coprime 1549034 15613 ∧ Nat.Coprime 1549034 33 ∧ Nat.Coprime 15613 33 ∧
    Nat.Coprime 30042907 96222 ∧ Nat.Coprime 30042907 43 ∧ Nat.Coprime 96222 43 ∧
    Largest 30042907 96222 43 = cutoff := by
  norm_num [Orient, Largest, cutoff, Nat.Coprime, max_def]

theorem sharp_lower (B : ℕ)
    (h : ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z →
      x.Coprime y → x.Coprime z → y.Coprime z → Orient x y z → Largest x y z ≤ B) :
    cutoff ≤ B := by
  obtain ⟨_, he, _, _, _, ha, hb, hc, hm⟩ := solutions_verified
  rw [← hm]
  exact h 30042907 96222 43 (by decide) (by decide) (by decide) ha hb hc he

end FctCube8

end Bundled_FctCube8Reduction

/- BruinBridge -/
section Bundled_BruinBridge

namespace FctCube8.Bruin

theorem reduced_data {x y z : ℕ} (hx : 0 < x) (hz : 0 < z)
    (hyz : y.Coprime z) (h : x^2+z^8=y^3) :
    ∃ m n v : ℕ, 0 < m ∧ 0 < n ∧ 0 < v ∧ m.Coprime n ∧ Odd m ∧ Odd n ∧
      ¬ 3 ∣ n ∧ 243*m^8=n^8+2*v^2 ∧ z=3*(m*n)*v ∧ y=v^4+972*(m*n)^8 := by
  obtain ⟨a,b,ha,hb,hab,hy,he⟩ := gaussian_cubic_factors hx hz hyz h
  obtain ⟨c,hc,hac⟩ := extract_factor hb he
  have h3 : 3 ∣ b := by
    by_contra h3
    obtain ⟨u,v,_,hv,_,heq⟩ := away_three hab hac hc h3
    have hv0 : 0 < v := by
      by_contra hn
      have : v=0 := by omega
      have hp : 0 < z^4 := pow_pos hz _
      rw [hv,this] at hc; norm_num at hc; omega
    apply FctCube8.no_three_mul_square (u:=u^2) hv0 ha
    rw [← pow_mul]; exact heq
  obtain ⟨u,v,hu,_,hav,huv,hea,hz'⟩ := at_three hab hac hc h3
  have hu0 : 0 < u := by
    by_contra hn
    have : u=0 := by omega
    rw [this] at hu; simp at hu; omega
  have hv0 : 0 < v := by
    by_contra hn
    have : v=0 := by omega
    rw [this] at hz'; simp at hz'; omega
  obtain ⟨m,n,hm,hn,hmn,hmo,hno,h3n,hum,hfinal⟩ := odd_u_factors hu0 huv hav hea
  refine ⟨m,n,v,hm,hn,hv0,hmn,hmo,hno,h3n,hfinal,by rw [hz',hum],?_⟩
  rw [← hum,hy,hea,hu]; ring

def OcticDiagonal : Prop :=
  ∀ m n v : ℕ, 0 < m → 0 < n → 0 < v → m.Coprime n → Odd m → Odd n →
    ¬ 3 ∣ n → 243*m^8=n^8+2*v^2 → m=n

theorem class1999_of_octic (hd : OcticDiagonal) : Class1999 := by
  intro x y z hx _ hz _ _ hyz h
  obtain ⟨m,n,v,hm,hn,hv,hcp,hmo,hno,h3n,hf,hz',hy'⟩ :=
    reduced_data (by omega : 0 < x) (by omega : 0 < z) hyz h
  have hmn := hd m n v hm hn hv hcp hmo hno h3n hf
  subst n
  have hm1 := Nat.eq_one_of_dvd_coprimes hcp (dvd_refl m) (dvd_refl m)
  subst m
  have hv1 : v=11 := by
    apply (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
    linarith only [hf]
  subst v
  norm_num at hz' hy'
  subst z; subst y
  refine ⟨?_,rfl,rfl⟩
  apply (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
  linarith only [h]

def C5Negative : Prop := ∀ X Y : ℚ, X < 0 → Y^2=X^5-3888*X → X = -2

theorem c5_map {m n v : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hf : 243*m^8=n^8+2*v^2) :
    let X : ℚ := -2*(n:ℚ)^2/(m:ℚ)^2
    let Y : ℚ := 8*(n:ℚ)*(v:ℚ)/(m:ℚ)^5
    X < 0 ∧ Y^2=X^5-3888*X ∧ (X = -2 → m=n) := by
  have hm' : 0 < (m:ℚ) := by exact_mod_cast hm
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have hf' : 243*(m:ℚ)^8=(n:ℚ)^8+2*(v:ℚ)^2 := by exact_mod_cast hf
  dsimp only
  refine ⟨div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (pow_pos hn' _))
    (pow_pos hm' _),?_,?_⟩
  · field_simp
    linear_combination -32 * hf'
  · intro he
    have hs : (m:ℚ)^2=(n:ℚ)^2 := by
      field_simp at he
      linarith only [he]
    exact_mod_cast (pow_left_inj₀ hm'.le hn'.le (by decide : 2 ≠ 0)).mp hs

theorem octic_of_c5 (h5 : C5Negative) : OcticDiagonal := by
  intro m n v hm hn _ _ _ _ _ hf
  obtain ⟨hX,hY,hdiag⟩ := c5_map hm hn hf
  exact hdiag (h5 _ _ hX hY)

theorem class1999_of_c5 (h5 : C5Negative) : Class1999 := class1999_of_octic (octic_of_c5 h5)

end FctCube8.Bruin

end Bundled_BruinBridge

/- C5Complete -/
section Bundled_C5Complete

namespace FctCube8.K4
open NumberField Height C5 C5.E7 QuarticReduce QuarticDescent
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

variable [IsPrincipalIdealRing (𝓞 QuarticField)] [AdmissibleAbsValues QuarticField]
    [Northcott (logHeight₁ (K:=QuarticField))]

theorem octic_of_number_field : Bruin.OcticDiagonal := by
  classical
  letI : NormalizedGCDMonoid (𝓞 QuarticField) := Classical.choice inferInstance
  have hβ : (quarticRoot : QuarticField)^4=3 := root_four
  have bij := eval_bijective_of_coordinates quarticRoot_four quartic_coordinates
  let ι := algebraMap (𝓞 QuarticField) QuarticField
  have hd : twist (quarticRoot : QuarticField)=ι (-quarticRoot*(1+quarticRoot)) := by
    change twist (ι quarticRoot)=_
    rw [map_mul,map_neg,map_add,map_one,twist]
    ring
  obtain ⟨fg,hr⟩ := rank_e7 quarticRoot_four bij realEmbedding _ hd (twist_ne hβ)
  intro m n v hm hn hv hc hmo hno h3 he
  obtain ⟨⟨hu,hs⟩,X,Y,hxy,hphi⟩ := lift_octic_disk quarticRoot quarticRoot_four bij.1 bij.2 ι
    realIntegerEmbedding hm hn hv hmo hno hc (Nat.prime_three.coprime_iff_not_dvd.mpr h3) he
  exact E7.diagonal hβ actual_branch hr hu hs (X:=X) (Y:=Y) hxy hphi

theorem classify_of_number_field : Class1999 := Bruin.class1999_of_octic octic_of_number_field

end FctCube8.K4

end Bundled_C5Complete

/- K4PrimeNorm -/
section Bundled_K4PrimeNorm

open Polynomial Algebra NumberField Module
open scoped nonZeroDivisors

namespace FctCube8.K4

variable {K : Type*} [Field K] [NumberField K]

theorem norm_of_int_minpoly {x : 𝓞 K} (hd : finrank ℚ K=4)
    (hdeg : (minpoly ℤ (algebraMap (𝓞 K) K x)).natDegree=4) :
    Algebra.norm ℤ x = (minpoly ℤ (algebraMap (𝓞 K) K x)).coeff 0 := by
  have hi := x.isIntegral_coe
  obtain ⟨B,hB⟩ := power_of_min hi (hdeg.trans hd.symm)
  have hdim := B.finrank.symm.trans hd
  apply (IsFractionRing.injective ℤ ℚ)
  rw [← Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ (nonZeroDivisors ℤ),
    ← hB,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,hB,hdim,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,coeff_map]
  norm_num

theorem norm_root {b : 𝓞 K} (hb : b^4=3) (hd : finrank ℚ K=4) :
    Algebra.norm ℤ b = -3 := by
  have he := minpoly_b (coe_root hb)
  rw [norm_of_int_minpoly hd (by rw [he,degree_F]),he]
  norm_num [F,coeff_X_pow]

theorem norm_shift {b : 𝓞 K} (hb : b^4=3) (hd : finrank ℚ K=4) :
    Algebra.norm ℤ (b-1) = -2 := by
  have he : minpoly ℤ (algebraMap (𝓞 K) K (b-1)) = G := by
    rw [map_sub,map_one,minpoly_shift (coe_root hb)]
  rw [norm_of_int_minpoly hd (by rw [he,degree_G]),he,G_expansion]
  norm_num [coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X]

theorem norm_plus {b : 𝓞 K} (hb : b^4=3) (hd : finrank ℚ K=4) :
    Algebra.norm ℤ (b+1) = -2 := by
  have hn := norm_shift (b:=-b) (by rw [show (-b)^4=b^4 by ring,hb]) hd
  rw [show -b-1=(-1)*(b+1) by ring,map_mul] at hn
  have h1 : Algebra.norm ℤ (-1:𝓞 K)=1 := by
    rw [show (-1:𝓞 K)=algebraMap ℤ (𝓞 K) (-1) by simp,Algebra.norm_algebraMap,
      RingOfIntegers.rank,hd]
    norm_num
  rw [h1,one_mul] at hn
  exact hn

end FctCube8.K4

end Bundled_K4PrimeNorm
