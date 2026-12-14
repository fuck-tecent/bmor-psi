import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.CrestBilinear

/-!
# A finite conic projection atlas in four dimensions

A cubic polynomial vanishing on three reference rays forces bounded overlap.
For repeated frequencies in two transverse difference plates the thin
coordinate has slope (2*s+t)/3, not s. Integer projection plates are counted
by reduction modulo four; no volume approximation is used. The binary
broad/narrow lemma loses only a power of the tree depth.
-/

noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


structure Jet (Γ : Type*) [AddCommGroup Γ] where
  a : Γ →+ ℝ
  b : Γ →+ ℝ
  c : Γ →+ ℝ
  d : Γ →+ ℝ

namespace Jet
variable (j : Jet Γ)

def line (s : ℝ) := j.b - s • j.a
def quad (s : ℝ) := j.c - (2*s) • j.b + (s^2) • j.a
def cube (s : ℝ) := j.d - (3*s) • j.c + (3*s^2) • j.b - (s^3) • j.a
def test (p q r : ℝ) := j.d - (p+q+r) • j.c + (p*q+p*r+q*r) • j.b - (p*q*r) • j.a

structure Cap (s δ : ℝ) (x : Γ) : Prop where
  base : 1/16≤ j.a x
  one : |j.line s x| ≤ 10^9*δ
  two : |j.quad s x| ≤ 10^9*δ^2
  three : |j.cube s x| ≤ 10^9*δ^3

theorem test_expansion (s p q r : ℝ) (x : Γ) :
    j.test p q r x - (s-p)*(s-q)*(s-r)*j.a x =
    j.cube s x+((s-p)+(s-q)+(s-r))*j.quad s x+
      ((s-p)*(s-q)+(s-p)*(s-r)+(s-q)*(s-r))*j.line s x := by
  simp only [test,line,quad,cube,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply,smul_eq_mul];ring

variable {j} {s t u v δ R : ℝ} {x y z w : Γ}

theorem Cap.evaluate (hx : j.Cap s δ x) {p q r : ℝ}
    (hδ : 0< δ) (hR : δ≤ R)
    (hp : |s-p|≤ 16*R) (hq : |s-q|≤ 16*R) (hr : |s-r|≤ 16*R) :
    |j.test p q r x - (s-p)*(s-q)*(s-r)*j.a x| ≤ 10^12*δ*R^2 := by
  have hR0 := hδ.trans_le hR
  have h1 : |(s-p)+(s-q)+(s-r)|≤ 48*R := by
    refine (abs_add_le ..).trans ?_
    linarith only [abs_add_le (s-p) (s-q),hp,hq,hr]
  have h2 : |(s-p)*(s-q)+(s-p)*(s-r)+(s-q)*(s-r)|≤ 768*R^2 := by
    refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
    simp only [abs_mul]
    linarith only [mul_le_mul hp hq (abs_nonneg _) (by positivity),
      mul_le_mul hp hr (abs_nonneg _) (by positivity),
      mul_le_mul hq hr (abs_nonneg _) (by positivity)]
  rw [test_expansion]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  linarith only [hx.three,mul_le_mul h1 hx.two (abs_nonneg _) (by positivity),
    mul_le_mul h2 hx.one (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hR 2) hδ.le,
    mul_le_mul_of_nonneg_right hR (show 0≤ δ*R by positivity),
    show 0≤ δ*R^2 by positivity]

/-- A cubic test annihilating the three other rays isolates the first. -/
theorem isolate (hδ : 0< δ) (hR : δ≤ R)
    (hx : j.Cap s δ x) (hy : j.Cap t δ y) (hz : j.Cap u δ z) (hw : j.Cap v δ w)
    (he : x-y=z-w)
    (hst : R≤|s-t|) (hsv : R≤|s-v|)
    (h0 : |s-t|≤ 16*R) (h1 : |s-u|≤ 16*R) (h2 : |s-v|≤ 16*R)
    (h3 : |t-u|≤ 16*R) (h4 : |t-v|≤ 16*R) (h5 : |u-v|≤ 16*R) :
    |s-u| ≤ 10^14*δ := by
  have hr := hδ.trans_le hR
  have h00 : |(0:ℝ)| ≤ 16*R := by rw [abs_zero];positivity
  have ha := hx.evaluate hδ hR h0 h1 h2
  have hb := hy.evaluate (p:=t) hδ hR (by rwa [sub_self]) h3 h4
  have hc := hz.evaluate (p:=t) (q:=u) hδ hR (by rwa [abs_sub_comm]) (by rwa [sub_self]) h5
  have hd := hw.evaluate (p:=t) (q:=u) (r:=v) hδ hR (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (by rwa [sub_self])
  simp only [sub_self,zero_mul,mul_zero,sub_zero] at hb hc hd
  have he' := congrArg (j.test t u v) he
  rw [map_sub,map_sub] at he'
  have h6 : |(s-t)*(s-u)*(s-v)*j.a x| ≤ 4*10^12*δ*R^2 := by
    obtain ⟨a,b⟩ := abs_le.mp ha
    obtain ⟨c,d⟩ := abs_le.mp hb
    obtain ⟨e,f⟩ := abs_le.mp hc
    obtain ⟨g,h⟩ := abs_le.mp hd
    exact abs_le.mpr ⟨by linarith only [he',a,b,c,d,e,f,g,h],by linarith only [he',a,b,c,d,e,f,g,h]⟩
  have hb0 := hx.base
  simp only [abs_mul,abs_of_nonneg (show 0≤ j.a x by linarith)] at h6
  have h7 := mul_le_mul (mul_le_mul hst hsv hr.le (abs_nonneg _)) hb0
    (by norm_num) (by positivity)
  have h8 := mul_le_mul_of_nonneg_right h7 (abs_nonneg (s-u))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [h6,h8,show 0≤ δ*R^2 by positivity]

end Jet

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

end

noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


namespace Jet
variable {j : Jet Γ} {s t u v δ : ℝ} {x y z : Γ}

structure Thin (j : Jet Γ) (s δ : ℝ) (x : Γ) : Prop where
  two : |j.quad s x|≤ 10^9*δ^2
  three : |j.cube s x|≤ 10^9*δ^3

structure Model (j : Jet Γ) (u δ : ℝ) (x : Γ) : Prop where
  line : j.b x = u*j.a x
  quad : |j.c x - u^2*j.a x| ≤ 10^5*δ^3

theorem along (j : Jet Γ) (s t : ℝ) (z : Γ) :
    j.quad t z-j.quad s z= -2*(t-s)*j.line s z+(t-s)^2*j.a z ∧
    j.cube t z-j.cube s z+3*(t-s)*j.quad s z=
      3*(t-s)^2*j.line s z-(t-s)^3*j.a z := by
  simp only [quad,cube,line,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply,smul_eq_mul]
  constructor <;> ring

theorem Thin.fresh (hs : j.Thin s δ z) (ht : j.Thin t δ z) (hδ : 0< δ)
    (hd : δ≤|t-s|) :
    |t-s| *|j.line s z| ≤ 10^10*δ^2 ∧ |t-s|^2*|j.a z| ≤ 10^11*δ^2 := by
  let d := t-s
  let Q := j.quad t z-j.quad s z
  let C := j.cube t z-j.cube s z+3*d*j.quad s z
  have hp := hδ.trans_le hd
  have h2 : |Q| ≤ 2*10^9*δ^2 :=
    (abs_sub ..).trans (by linarith only [hs.two,ht.two])
  have h3 : |C| ≤ 5*10^9*|d| *δ^2 := by
    unfold C
    refine (abs_add_le ..).trans ((add_le_add (abs_sub ..) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)< 3)]
    change δ≤|d| at hd
    linarith only [hs.three,ht.three,mul_le_mul_of_nonneg_left hs.two (abs_nonneg d),
      mul_le_mul_of_nonneg_right hd (sq_nonneg δ)]
  have h4 : |d*Q| ≤ 2*10^9*|d| *δ^2 := by
    rw [abs_mul];linarith only [mul_le_mul_of_nonneg_left h2 (abs_nonneg d)]
  obtain ⟨eq1,eq2⟩ := j.along s t z
  change Q = -2*d*j.line s z+d^2*j.a z at eq1
  change C = 3*d^2*j.line s z-d^3*j.a z at eq2
  constructor
  · have he : d^2*j.line s z=C+d*Q := by rw [eq1,eq2];ring
    have hh := (le_of_eq (congrArg abs he)).trans (abs_add_le ..)
    rw [abs_mul,abs_pow] at hh
    change |d| *|j.line s z| ≤ _
    apply le_of_mul_le_mul_left _ (show 0< |d| from hp)
    linarith only [h3,h4,hh,show 0≤|d| *δ^2 by positivity]
  have he : d^3*j.a z=2*C+3*(d*Q) := by rw [eq1,eq2];ring
  have hh := (le_of_eq (congrArg abs he)).trans (abs_add_le ..)
  rw [abs_mul,abs_pow,abs_mul,abs_mul (3:ℝ),abs_of_pos (by norm_num : (0:ℝ)< 2),
    abs_of_pos (by norm_num : (0:ℝ)< 3)] at hh
  change |d|^2*|j.a z| ≤ _
  apply le_of_mul_le_mul_left _ (show 0< |d| from hp)
  linarith only [h3,h4,hh,show 0≤|d| *δ^2 by positivity]

theorem Model.shift (hx : j.Model u δ x) (s v : ℝ) :
    |j.quad s x - (((u-s)+(v-s))*j.line s x-(u-s)*(v-s)*j.a x)| ≤
      10^5*δ^3 := by
  have h : j.quad s x - (((u-s)+(v-s))*j.line s x-(u-s)*(v-s)*j.a x) =
      j.c x-u^2*j.a x := by
    simp only [Jet.quad,Jet.line,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
      AddMonoidHom.smul_apply,smul_eq_mul,hx.line]
    ring
  rw [h];exact hx.quad

theorem Model.better (hx : j.Model u δ x) (hy : j.Model v δ y)
    (hu : |u-s|≤ δ) (hv : |v-s|≤ δ) :
    |j.quad s (x-y)| ≤ 2*10^5*δ^3 +
      2*δ*|j.line s (x-y)|+δ^2*|j.a (x-y)| := by
  have h0 := hx.shift s v
  have h1 := hy.shift s u
  have h2 : |j.quad s (x-y)-(((u-s)+(v-s))*j.line s (x-y)-
      (u-s)*(v-s)*j.a (x-y))|≤ 2*10^5*δ^3 := by
    simp only [map_sub]
    obtain ⟨a,b⟩ := abs_le.mp h0
    obtain ⟨c,d⟩ := abs_le.mp h1
    exact abs_le.mpr ⟨by linarith only [a,b,c,d],by linarith only [a,b,c,d]⟩
  have h3 : |(u-s)+(v-s)| ≤ 2*δ := (abs_add_le ..).trans (by linarith only [hu,hv])
  have h4 : |(u-s)*(v-s)|≤ δ^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  let A := ((u-s)+(v-s))*j.line s (x-y)
  let B := (u-s)*(v-s)*j.a (x-y)
  have h5 : |A| ≤ 2*δ*|j.line s (x-y)| :=
    (le_of_eq (abs_mul ..)).trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have h6 : |B| ≤ δ^2*|j.a (x-y)| :=
    (le_of_eq (abs_mul ..)).trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
  have he := abs_add_le (j.quad s (x-y)-(A-B)) (A-B)
  rw [sub_add_cancel] at he
  change |j.quad s (x-y)-(A-B)|≤_ at h2
  linarith only [he,h2,h5,h6,abs_sub A B]

theorem transverse (hx : j.Model u δ x) (hy : j.Model v δ y)
    (hs : j.Thin s δ (x-y)) (ht : j.Thin t δ (x-y))
    (hu : |u-s|≤ δ) (hv : |v-s|≤ δ) (hδ : 0< δ) (hd : δ≤|t-s|) (hd' : |t-s|≤ 8) :
    |t-s|^2*|j.a (x-y)| ≤ 10^11*δ^2 ∧
    |t-s|^2*|j.line ((2*s+t)/3) (x-y)| ≤ 10^12*δ^3 := by
  obtain ⟨h1,h2⟩ := hs.fresh ht hδ hd
  refine ⟨h2,?_⟩
  let z := x-y
  have hp := hδ.trans_le hd
  have h3 : |t-s| *δ^2*|j.a z| ≤ 10^11*δ^3 := by
    change |t-s|^2*|j.a z|≤_ at h2
    linarith only [mul_le_mul_of_nonneg_right hd
      (show 0≤|t-s| *δ*|j.a z| by positivity),mul_le_mul_of_nonneg_left h2 hδ.le]
  have h4 := mul_le_mul_of_nonneg_left (hx.better hy hu hv) hp.le
  have h5 : |t-s| *|j.quad s (x-y)| ≤ 2*10^11*δ^3 := by
    unfold z at h3
    linarith only [h3,h4,mul_le_mul_of_nonneg_left h1 hδ.le,
      mul_le_mul_of_nonneg_right hd' (show 0≤ δ^3 by positivity),show 0≤ δ^3 by positivity]
  have he : 3*(t-s)^2*j.line ((2*s+t)/3) z =
      j.cube t z-j.cube s z+3*(t-s)*j.quad s z := by
    rw [(j.along s t z).2]
    simp only [line,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,smul_eq_mul]
    ring
  have hh := (le_of_eq (congrArg abs he)).trans
    ((abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl))
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)< 3)] at hh
  unfold z at hh
  linarith only [hh,h5,hs.three,ht.three,show 0≤ δ^3 by positivity]

end Jet

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

end


/-!
Integer plates and high-value dichotomy
-/

/- JetPlate3 -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


abbrev Code := Fin 4 → ℤ
abbrev Grade := Fin 4 → ℕ

def Within (N : Grade) (d : ℕ) (x : Code) := ∀ i,(x i).natAbs ≤ d*N i
def enclosure (N : Grade) (d : ℕ) :=
  Fintype.piFinset (fun i => Finset.Icc (-(d:ℤ)*N i) ((d:ℤ)*N i))

theorem in_enc {N : Grade} {d : ℕ} {x : Code} :
    x ∈ enclosure N d ↔ Within N d x := by
  simp only [enclosure,Fintype.mem_piFinset,Within,mem_Icc]
  refine forall_congr' (fun i => ?_)
  rw [neg_mul,← Nat.cast_mul]
  omega

namespace Within
variable {N : Grade} {d e : ℕ} {x y : Code}
theorem add (hx : Within N d x) (hy : Within N e y) : Within N (d+e) (x+y) := by
  intro i
  rw [Pi.add_apply,Nat.add_mul]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hx i) (hy i))
theorem sub (hx : Within N d x) (hy : Within N e y) : Within N (d+e) (x-y) := by
  intro i
  rw [Pi.sub_apply,Nat.add_mul]
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (hx i) (hy i))
theorem mono (hx : Within N d x) (h : d≤ e) : Within N e x :=
  fun i => (hx i).trans (Nat.mul_le_mul_right _ h)
theorem zero (N : Grade) (d : ℕ) : Within N d 0 := by
  intro i;simp
theorem fourth (h : Within N 4 ((4:ℤ) • x)) : Within N 1 x := by
  intro i
  have h1 := h i
  simp only [Pi.smul_apply,zsmul_eq_mul,Int.natAbs_mul] at h1
  norm_num at h1
  omega
end Within

namespace Jet

structure Slab (j : Jet Code) (N : Grade) (s δ : ℝ) (d : ℕ) (x : Code) : Prop where
  inside : Within N d x
  base : |j.a x| ≤ d/512
  one : |j.line s x| ≤ d*(10^7*δ)
  two : |j.quad s x| ≤ d*(10^7*δ^2)
  three : |j.cube s x| ≤ d*(10^7*δ^3)

open scoped Classical in
def plate (j : Jet Code) (N : Grade) (s δ : ℝ) (d : ℕ) :=
  (enclosure N d).filter (j.Slab N s δ d)

variable {j : Jet Code} {N : Grade} {s δ : ℝ} {d e : ℕ} {x y : Code}

theorem in_plate : x ∈ j.plate N s δ d ↔ j.Slab N s δ d x := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨in_enc.mpr h.inside,h⟩⟩

theorem Slab.zero (j : Jet Code) (N : Grade) (s : ℝ) (hδ : 0< δ) (d : ℕ) :
    j.Slab N s δ d 0 := by
  refine ⟨Within.zero _ _,?_,?_,?_,?_⟩ <;> rw [map_zero,abs_zero] <;> positivity

theorem Slab.add (hx : j.Slab N s δ d x) (hy : j.Slab N s δ e y) :
    j.Slab N s δ (d+e) (x+y) := by
  refine ⟨hx.inside.add hy.inside,?_,?_,?_,?_⟩
  all_goals
    rw [map_add,Nat.cast_add]
    refine (abs_add_le ..).trans ?_
    linarith only [hx.base,hy.base,hx.one,hy.one,hx.two,hy.two,hx.three,hy.three]

theorem Slab.sub (hx : j.Slab N s δ d x) (hy : j.Slab N s δ e y) :
    j.Slab N s δ (d+e) (x-y) := by
  refine ⟨hx.inside.sub hy.inside,?_,?_,?_,?_⟩
  all_goals
    rw [map_sub,Nat.cast_add]
    refine (abs_sub ..).trans ?_
    linarith only [hx.base,hy.base,hx.one,hy.one,hx.two,hy.two,hx.three,hy.three]

theorem Slab.fourth (hx : j.Slab N s δ 4 ((4:ℤ) • x)) :
    j.Slab N s δ 1 x := by
  have hb := hx.base
  have h1 := hx.one
  have h2 := hx.two
  have h3 := hx.three
  rw [map_zsmul] at hb h1 h2 h3
  norm_num [zsmul_eq_mul,abs_mul] at hb h1 h2 h3
  refine ⟨hx.inside.fourth,?_,?_,?_,?_⟩ <;> push_cast <;> linarith only [hb,h1,h2,h3]

def shade (x : Code) (i : Fin 4) : Fin 4 :=
  ⟨(x i % 4).toNat,by omega⟩

theorem shade_quot {x y : Code} (h : shade x=shade y) :
    ∃ z : Code, (4:ℤ) • z=x-y := by
  refine ⟨fun i => x i/4-y i/4,?_⟩
  ext i
  have he := congrArg Fin.val (congrFun h i)
  simp only [shade,Pi.smul_apply,zsmul_eq_mul,Pi.sub_apply] at he ⊢
  norm_num
  omega

theorem plate_cost (j : Jet Code) (N : Grade) (s δ : ℝ) :
    (j.plate N s δ 2).card ≤ 256*(j.plate N s δ 1).card := by
  let C := j.plate N s δ 2
  let B := j.plate N s δ 1
  have hh (k) (_ : k ∈ (univ : Finset (Fin 4 → Fin 4))) :
      (C.filter (fun x => shade x=k)).card ≤ B.card := by
    let A := C.filter (fun x => shade x=k)
    change A.card ≤ B.card
    rcases A.eq_empty_or_nonempty with h|⟨y,hy⟩
    · rw [h,card_empty];exact Nat.zero_le _
    have hg (x) (hx : x ∈ A) : ∃ z : Code,z ∈ B ∧ (4:ℤ) • z=x-y := by
      obtain ⟨hx,hk⟩ := mem_filter.mp hx
      obtain ⟨hy,hl⟩ := mem_filter.mp hy
      obtain ⟨z,hz⟩ := shade_quot (hk.trans hl.symm)
      have hs := (in_plate.mp hx).sub (in_plate.mp hy)
      rw [←hz] at hs
      exact ⟨z,in_plate.mpr hs.fourth,hz⟩
    choose! f hf hfe using hg
    refine card_le_card_of_injOn f (fun x hx => hf _ hx) ?_
    intro x hx y' hy' he
    have hh : x-y=y'-y := by rw [←hfe x hx,he,hfe y' hy']
    exact sub_left_inj.mp hh
  have he := sum_le_sum hh
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (by simp),
    sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul] at he
  exact he

end Jet

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JetSeed -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


namespace Jet
variable {j : Jet Code} {N : Grade} {s t u v δ : ℝ} {x y : Code}

structure Seed (j : Jet Code) (N : Grade) (u δ : ℝ) (x : Code) : Prop extends j.Model u δ x where
  inside : Within N 1 x
  low : 1/8 ≤ j.a x
  high : j.a x ≤ 2
  three : |j.cube u x| ≤ 10^5*δ^3

namespace Seed
variable (a : j.Seed N u δ x)
include a

theorem linear : j.line u x=0 := by
  simp only [Jet.line,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,smul_eq_mul,a.line,
    sub_self]

theorem quadratic : |j.quad u x|≤ 10^5*δ^3 := by
  have he : j.quad u x=j.c x-u^2*j.a x := by
    simp only [Jet.quad,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
      AddMonoidHom.smul_apply,smul_eq_mul,a.line]
    ring
  rw [he];exact a.quad

theorem around (hδ : 0< δ) (hδ' : δ≤ 8) (hu : |u-s|≤ δ) :
    |j.line s x| ≤ 2*δ ∧ |j.quad s x|≤ 10^6*δ^2 ∧ |j.cube s x|≤ 3*10^6*δ^3 := by
  have h := a.low
  have ha : |j.a x|≤ 2 := by rw [abs_of_nonneg (by linarith only [h])];exact a.high
  have h1 : j.line s x=(u-s)*j.a x := by
    simp only [Jet.line,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,smul_eq_mul,a.line];ring
  obtain ⟨h2,h3⟩ := j.along u s x
  rw [a.linear] at h2 h3
  have e2 : j.quad s x = (u-s)^2*j.a x+j.quad u x := by linarith only [h2]
  have e3 : j.cube s x = (u-s)^3*j.a x+3*(u-s)*j.quad u x+j.cube u x :=
    by linarith only [h3]
  refine ⟨?_,?_,?_⟩
  · rw [h1,abs_mul]
    exact (mul_le_mul hu ha (abs_nonneg _) hδ.le).trans_eq (mul_comm _ _)
  · rw [e2]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_pow]
    linarith only [mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu 2) ha
      (abs_nonneg _) (by positivity),a.quadratic,
      mul_le_mul_of_nonneg_right hδ' (sq_nonneg δ),sq_nonneg δ]
  rw [e3]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)< 3)]
  linarith only [mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu 3) ha
    (abs_nonneg _) (by positivity),a.three,mul_le_mul hu a.quadratic (abs_nonneg _) hδ.le,
    mul_le_mul_of_nonneg_right hδ' (show 0≤ δ^3 by positivity),show 0≤ δ^3 by positivity]

theorem fits (b : j.Seed N v δ y) (hδ : 0< δ) (hδ' : δ≤ 8)
    (hu : |u-s|≤ δ) (hv : |v-s|≤ δ)
    (hr : |j.a x-j.a y|≤ 1/512) (ht : Within N 1 (x-y)) :
    j.Slab N s δ 1 (x-y) := by
  obtain ⟨a1,a2,a3⟩ := a.around hδ hδ' hu
  obtain ⟨b1,b2,b3⟩ := b.around hδ hδ' hv
  refine ⟨ht,by simpa only [map_sub,Nat.cast_one] using hr,?_,?_,?_⟩
  all_goals
    rw [map_sub,Nat.cast_one]
    refine (abs_sub ..).trans ?_
    linarith only [a1,a2,a3,b1,b2,b3,hδ,sq_nonneg δ,show 0≤ δ^3 by positivity]

end Seed

structure Room {X : Type*} (g : Plane X Code) (N : Grade) : Prop where
  safe : ∀ x,Within N 8 x → g.good x

variable {g : Plane X Code} {a : Code}

def screen (j : Jet Code) (h : Room g N) (s : ℝ) (hδ : 0< δ) (ha : Within N 1 a) : Screen g where
  a := a
  B := j.plate N s δ 1
  C := j.plate N s δ 2
  size := card_pos.mpr ⟨0,in_plate.mpr (Slab.zero j N s hδ 1)⟩
  sub := by
    intro x hx
    have hz := (in_plate.mp hx).add (Slab.zero j N s hδ 1)
    rw [add_zero] at hz
    exact in_plate.mpr hz
  cost := plate_cost .. 
  center := h.safe _ (Within.zero _ _)
  shift := by
    intro b hb c hc
    have hu := (ha.add (in_plate.mp hc).inside).sub (in_plate.mp hb).inside
    exact h.safe _ (hu.mono (by decide))
  ext := by
    intro b hb c hc
    have hu := (in_plate.mp hc).inside.sub (in_plate.mp hb).inside
    exact h.safe _ (hu.mono (by decide))

theorem keep (h : Room g N) (hδ : 0< δ) (ha : Within N 1 a) (hx : Within N 1 x)
    (hs : j.Slab N s δ 1 (x-a)) :
    (j.screen h s hδ ha).kept x := by
  refine ⟨h.safe _ (hx.mono (by decide)),fun b hb => ?_⟩
  exact in_plate.mpr (hs.add (in_plate.mp hb))

theorem differ (h : Room g N) (hδ : 0< δ) (ha : Within N 1 a)
    (hx : (j.screen h s hδ ha).diff x) : j.Thin s δ x := by
  obtain ⟨b,hb,c,hc,rfl⟩ := hx
  have he : j.Slab N s δ 4 (c-b) := (in_plate.mp hc).sub (in_plate.mp hb)
  have h2 := he.two
  have h3 := he.three
  push_cast at h2 h3
  exact ⟨by linarith only [h2,sq_nonneg δ],by linarith only [h3,show 0≤ δ^3 by positivity]⟩

theorem polar (h : Room g N) (hδ : 0< δ) (hb' : δ≤ 8) (ha : j.Seed N s δ a)
    (hx : (j.screen h s hδ ha.inside).hull x) : j.Cap s δ x := by
  obtain ⟨b,hb,c,hc,rfl⟩ := hx
  have he : j.Slab N s δ 3 (c-b) := (in_plate.mp hc).sub (in_plate.mp hb)
  have h1 := he.one
  have h2 := he.two
  have h3 := he.three
  have h0 := abs_le.mp he.base
  push_cast at h1 h2 h3 h0
  change j.Cap s δ (a+c-b)
  rw [add_sub_assoc]
  refine ⟨?_,?_,?_,?_⟩
  · rw [map_add]
    linarith only [h0.1,ha.low]
  · rw [map_add,ha.linear,zero_add]
    linarith only [h1,hδ]
  · rw [map_add]
    refine (abs_add_le ..).trans ?_
    linarith only [ha.quadratic,h2,mul_le_mul_of_nonneg_right hb' (sq_nonneg δ),sq_nonneg δ]
  rw [map_add]
  refine (abs_add_le ..).trans ?_
  linarith only [ha.three,h3,show 0≤ δ^3 by positivity]
end Jet

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JetSpread -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


namespace Jet
variable {g : Plane X Code} {j : Jet Code} {N : Grade}
variable {A B : Finset ℕ} {s : ℕ → ℝ} {K : ℕ → Screen g} {R δ : ℝ}

structure Band (j : Jet Code) (N : Grade) (A : Finset ℕ) (s : ℕ → ℝ)
    (K : ℕ → Screen g) (δ R : ℝ) : Prop where
  small : ∀ i ∈ A,∀ i' ∈ A, |s i-s i'| ≤ R
  spaced : ∀ i ∈ A,∀ i' ∈ A, (i:ℝ)*δ ≤ i'*δ+|s i-s i'|+δ
  safe : ∀ i ∈ A,∀ x,(K i).hull x → Within N 4 x
  cap : ∀ i ∈ A,∀ x,(K i).hull x → j.Cap (s i) δ x

structure Apart (j : Jet Code) (N : Grade) (A B : Finset ℕ) (s : ℕ → ℝ)
    (K : ℕ → Screen g) (δ R : ℝ) : Prop where
  room : Room g N
  pos : 0< δ
  thick : δ≤ R
  left : Band j N A s K δ R
  right : Band j N B s K δ R
  gap : ∀ i ∈ A,∀ k ∈ B,R ≤ |s i-s k| ∧ |s i-s k|≤ 16*R

namespace Apart
variable (a : Apart j N A B s K δ R)
include a

theorem symm : Apart j N B A s K δ R := by
  refine ⟨a.room,a.pos,a.thick,a.right,a.left,fun i hi k hk => ?_⟩
  rw [abs_sub_comm]
  exact a.gap k hk i hi

theorem neighboring {i i' l l' : ℕ} (hi : i ∈ A) (hi' : i' ∈ A)
    (hl : l ∈ B) (hl' : l' ∈ B)
    {x y u v : Code}
    (hx : (K i).hull x) (hy : (K l).hull y)
    (hu : (K i').hull u) (hv : (K l').hull v)
    (he : x-y=u-v) : i'≤ i+10^15 ∧ i≤ i'+10^15 := by
  have hR : R ≤ 16*R := by linarith only [a.thick,a.pos]
  have h1 := a.gap i hi l hl
  have h2 := a.gap i hi l' hl'
  have h3 := a.gap i' hi' l hl
  have h4 := a.gap i' hi' l' hl'
  have hs := isolate a.pos a.thick (a.left.cap i hi _ hx) (a.right.cap l hl _ hy)
    (a.left.cap i' hi' _ hu) (a.right.cap l' hl' _ hv) he h1.1 h2.1 h1.2
    ((a.left.small i hi i' hi').trans hR) h2.2 (by rw [abs_sub_comm];exact h3.2)
    ((a.right.small l hl l' hl').trans hR) h4.2
  have ht := a.left.spaced i' hi' i hi
  rw [abs_sub_comm] at ht
  have hu := a.left.spaced i hi i' hi'
  have hp := a.pos
  constructor
  · suffices (i':ℝ)≤ i+10^15 by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hp
    linarith only [ht,hs,hp]
  suffices (i:ℝ)≤ i'+10^15 by exact_mod_cast this
  apply le_of_mul_le_mul_right _ hp
  linarith only [hu,hs,hp]

theorem touching_near {ij kl : ℕ × ℕ} (hij : ij ∈ A ×ˢ B)
    (hkl : kl ∈ nearby (A ×ˢ B) (fun ij => (K ij.1).choir (K ij.2)) ij) :
    (kl.1≤ ij.1+10^15 ∧ ij.1≤ kl.1+10^15) ∧
    (kl.2≤ ij.2+10^15 ∧ ij.2≤ kl.2+10^15) := by
  classical
  have hi := (mem_product.mp hij).1
  have hj := (mem_product.mp hij).2
  have hk := (mem_product.mp (mem_filter.mp hkl).1).1
  have hl := (mem_product.mp (mem_filter.mp hkl).1).2
  have he : touching (fun ij : ℕ × ℕ => (K ij.1).choir (K ij.2)) ij kl := (mem_filter.mp hkl).2
  obtain ⟨ξ,⟨x,hx,y,hy,h1⟩,⟨u,hu,v,hv,h2⟩⟩ := he
  have hh := h1.symm.trans h2
  have hh' : y-x=v-u := by rw [←neg_sub x y,hh,neg_sub]
  exact ⟨a.neighboring hi hk hj hl hx hy hu hv hh,
    a.symm.neighboring hj hl hi hk hy hx hv hu hh'⟩

theorem spread : Spread g (A ×ˢ B) (fun ij => (K ij.1).choir (K ij.2)) (10^32) := by
  classical
  refine ⟨?_,?_⟩
  · intro ij hij
    let G := fun i : ℕ => Icc (i-10^15) (i+10^15)
    have hc (i : ℕ) : (G i).card≤ 10^16 := by
      unfold G;rw [Nat.card_Icc];omega
    have hu : nearby (A ×ˢ B) (fun ij => (K ij.1).choir (K ij.2)) ij ⊆ G ij.1 ×ˢ G ij.2 := by
      intro kl hkl
      have hx := a.touching_near hij hkl
      simp only [G,mem_product,mem_Icc];omega
    have ht := card_le_card hu
    rw [card_product] at ht
    exact_mod_cast ht.trans (Nat.mul_le_mul (hc _) (hc _))
  intro ij hij ξ hξ
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨x,hx,y,hy,rfl⟩ := hξ
  exact a.room.safe _ ((a.left.safe _ hi _ hx).sub (a.right.safe _ hj _ hy))

end Apart
end Jet

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- CrestSplit -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


/-- Stop at a pair of separated child bins, or at the terminal scale. -/
def east (K : ℕ) := range (2*2^K)
def coupled (K : ℕ) :=
  ((east (K+1)) ×ˢ (east (K+1))).filter (fun ij => ij.1+2≤ ij.2 ∧ ij.2≤ ij.1+3)

theorem fork {a b c d η : ℝ}
    (h : ¬ ((η≤ a ∧ η≤ c) ∨ (η≤ a ∧ η≤ d) ∨ (η≤ b ∧ η≤ d))) :
    a+b+c+d≤ a+b+2*η ∨ a+b+c+d≤ b+c+2*η ∨ a+b+c+d≤ c+d+2*η := by
  rcases le_total η a with ha|ha
  · left
    have hc : ¬η≤ c := fun hc => h (Or.inl ⟨ha,hc⟩)
    have hd : ¬η≤ d := fun hd => h (Or.inr (Or.inl ⟨ha,hd⟩))
    linarith
  rcases le_total η d with hd|hd
  · right;right
    have hb : ¬η≤ b := fun hb => h (Or.inr (Or.inr ⟨hb,hd⟩))
    linarith
  right;left;linarith

theorem desert {f : ℕ → ℕ → ℂ} {η : ℝ} (K : ℕ)
    (hs : ∀ n ∈ range K,∀ i ∈ east n,f n i=f (n+1) (2*i)+f (n+1) (2*i+1))
    (hb : ∀ n ∈ range K,∀ ij ∈ coupled n,
      ¬ (η≤‖f (n+1) ij.1‖ ∧ η≤‖f (n+1) ij.2‖)) :
    ∃ i, i+1< 2*2^K ∧ ‖f 0 0‖ ≤ ‖f K i‖+‖f K (i+1)‖+2*K*η := by
  induction K with
  | zero =>
    exact ⟨0,by decide,by simp [norm_nonneg]⟩
  | succ K ih =>
    obtain ⟨i,hi,he⟩ := ih
      (fun n hn => hs n (mem_range.mpr ((mem_range.mp hn).trans (by omega))))
      (fun n hn => hb n (mem_range.mpr ((mem_range.mp hn).trans (by omega))))
    have hm : K ∈ range (K+1) := mem_range.mpr (by omega)
    have h1 := hs K hm i (mem_range.mpr (by omega))
    have h2 := hs K hm (i+1) (mem_range.mpr hi)
    rw [show 2*(i+1)=2*i+2 by omega,show 2*i+2+1=2*i+3 by omega] at h2
    have hx : 2*i+3< 2*2^(K+1) := by rw [pow_succ];omega
    have left := hb K hm (2*i,2*i+2) (by simp only [coupled,mem_filter,mem_product,east,mem_range];omega)
    have mid := hb K hm (2*i,2*i+3) (by simp only [coupled,mem_filter,mem_product,east,mem_range];omega)
    have right := hb K hm (2*i+1,2*i+3) (by simp only [coupled,mem_filter,mem_product,east,mem_range];omega)
    dsimp only at left mid right
    have hh := fork (η:=η) (a:=‖f (K+1) (2*i)‖) (b:=‖f (K+1) (2*i+1)‖)
      (c:=‖f (K+1) (2*i+2)‖) (d:=‖f (K+1) (2*i+3)‖) (by
        rintro (h|h|h)
        · exact left h
        · exact mid h
        exact right h)
    rw [h1,h2] at he
    have hu := norm_add_le (f (K+1) (2*i)) (f (K+1) (2*i+1))
    have hv := norm_add_le (f (K+1) (2*i+2)) (f (K+1) (2*i+3))
    rcases hh with h|h|h
    · refine ⟨2*i,by omega,?_⟩
      push_cast;linarith only [he,hu,hv,h]
    · refine ⟨2*i+1,by omega,?_⟩
      rw [show 2*i+1+1=2*i+2 by omega]
      push_cast;linarith only [he,hu,hv,h]
    refine ⟨2*i+2,by omega,?_⟩
    rw [show 2*i+2+1=2*i+3 by omega]
    push_cast;linarith only [he,hu,hv,h]

theorem fork_out {f : ℕ → ℕ → ℂ} {η : ℝ} (K : ℕ)
    (hs : ∀ n ∈ range K,∀ i ∈ east n,f n i=f (n+1) (2*i)+f (n+1) (2*i+1))
    (hη : 2*(K+1:ℝ)*η ≤ ‖f 0 0‖) :
    (∃ i ∈ east K, η≤‖f K i‖) ∨ (∃ n ∈ range K, ∃ ij ∈ coupled n,
      η≤‖f (n+1) ij.1‖ ∧ η≤‖f (n+1) ij.2‖) := by
  by_cases hh : ∀ n ∈ range K,∀ ij ∈ coupled n,
      ¬ (η≤‖f (n+1) ij.1‖ ∧ η≤‖f (n+1) ij.2‖)
  · obtain ⟨i,hi,he⟩ := desert K hs hh
    left
    by_cases h : η≤‖f K i‖
    · exact ⟨i,mem_range.mpr (by omega),h⟩
    exact ⟨i+1,mem_range.mpr hi,by linarith only [hη,h,he]⟩
  right
  by_contra hn
  exact hh (fun n hw ij hq h => hn ⟨n,hw,ij,hq,h⟩)


end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- CrestEnvelope -/
noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


def liftCost (K : ℕ) : ℝ := 4*((K:ℝ)+1)
def atHeight (L₀ : ℝ) (z : ℂ) : ℝ := if L₀≤‖z‖ then ‖z‖^4 else 0

theorem pick_node {K n : ℕ} {ij : ℕ × ℕ}
    (f : ℕ → (ℕ × ℕ) → ℝ) (hf : ∀ n i,0≤ f n i) (hn : n ∈ range K) (hij : ij ∈ coupled n) :
    f n ij ≤ ∑ m ∈ range K,∑ q ∈ coupled m,f m q := by
  have he : f n ij≤∑ q ∈ coupled n,f n q :=
    single_le_sum (f:=f n) (fun i _ => hf n i) hij
  exact he.trans (single_le_sum (f:=fun m => ∑ q ∈ coupled m,f m q)
    (fun m _ => sum_nonneg (fun q _ => hf m q)) hn)

theorem high_point {f h : ℕ → ℕ → ℂ} {L₀ : ℝ} (K : ℕ)
    (hs : ∀ n ∈ range K,∀ i ∈ east n, f n i=f (n+1) (2*i)+f (n+1) (2*i+1))
    (hh : ∀ n ∈ range K,∀ i ∈ east (n+1), ‖f (n+1) i-h n i‖≤ L₀/liftCost K) :
    atHeight L₀ (f 0 0) ≤ (liftCost K)^4 *
    ((∑ i ∈ east K,‖f K i‖^4) +
      ∑ n ∈ range K, ∑ ij ∈ coupled n, ‖h n ij.1 * conj (h n ij.2)‖^2) := by
  let W := liftCost K
  have hw : 0< W := by unfold W liftCost;positivity
  have h1 : 0≤∑ i ∈ east K,‖f K i‖^4 := sum_nonneg fun _ _ => by positivity
  have h2 (n) : 0≤∑ ij ∈ coupled n, ‖h n ij.1 * conj (h n ij.2)‖^2 :=
    sum_nonneg fun _ _ => by positivity
  have h3 := sum_nonneg (s:=range K) (fun n _ => h2 n)
  unfold atHeight
  split
  · rename_i hp
    let u := ‖f 0 0‖/W
    have hu : 0≤ u := div_nonneg (norm_nonneg _) hw.le
    have he : ‖f 0 0‖=W*u := (mul_div_cancel₀ _ hw.ne').symm
    have hη : 2*(K+1:ℝ)*(2*u)≤‖f 0 0‖ := by
      exact le_of_eq ((by unfold W liftCost;ring : 2*(K+1:ℝ)*(2*u)=W*u).trans he.symm)
    have hq (n) (hn : n ∈ range K) (i) (hi : i ∈ east (n+1))
        (ht : 2*u≤‖f (n+1) i‖) : u≤‖h n i‖ := by
      have hb := (hh n hn i hi).trans (div_le_div_of_nonneg_right hp hw.le)
      change ‖f (n+1) i-h n i‖≤ u at hb
      linarith only [ht,hb,norm_sub_norm_le (f (n+1) i) (h n i)]
    rw [he,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0≤ W^4)
    rcases fork_out K hs hη with ⟨i,hi,hf⟩|⟨n,hn,ij,hij,hx,hy⟩
    · refine le_trans (pow_le_pow_left₀ hu (show u≤‖f K i‖ by linarith) 4) ?_
      exact (single_le_sum (f:=fun j => ‖f K j‖^4) (fun _ _ => by positivity) hi).trans
        (le_add_of_nonneg_right h3)
    · obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hij).1
      have h4 : u^4 ≤ ‖h n ij.1 * conj (h n ij.2)‖^2 := by
        rw [norm_mul,RCLike.norm_conj,show u^4=(u*u)^2 by ring]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hq n hn _ hi hx)
          (hq n hn _ hj hy) hu (norm_nonneg _)) _
      refine h4.trans ?_
      exact (pick_node (fun k q => ‖h k q.1 * conj (h k q.2)‖^2) (fun _ _ => sq_nonneg _)
        hn hij).trans (le_add_of_nonneg_left h1)
  · exact mul_nonneg (by positivity) (add_nonneg h1 h3)

theorem high_sum {P : Finset X} {f h : ℕ → ℕ → X → ℂ} {L₀ : ℝ} (K : ℕ)
    (hs : ∀ p ∈ P,∀ n ∈ range K,∀ i ∈ east n,
      f n i p=f (n+1) (2*i) p+f (n+1) (2*i+1) p)
    (hh : ∀ p ∈ P,∀ n ∈ range K,∀ i ∈ east (n+1),
      ‖f (n+1) i p-h n i p‖≤ L₀/liftCost K) :
    (∑ p ∈ P,atHeight L₀ (f 0 0 p)) ≤ (liftCost K)^4 *
    ((∑ i ∈ east K,∑ p ∈ P,‖f K i p‖^4) +
      ∑ n ∈ range K, ∑ ij ∈ coupled n,∑ p ∈ P, ‖h n ij.1 p * conj (h n ij.2 p)‖^2) := by
  have he := sum_le_sum (s:=P) (fun p hp => high_point (f:=fun n i => f n i p)
    (h:=fun n i => h n i p) K (hs p hp) (hh p hp))
  refine he.trans_eq ?_
  rw [←mul_sum,sum_add_distrib,sum_comm]
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm


end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
