import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.SwitchUniformFinal

/-!
# Narrow conic arcs: nearest-neighbour counting in determinant coordinates

For an arbitrary subfamily of lattice points on one thin ellipse with axis
(a,b), track its next horizontal gap h and the corresponding vertical gap p.
Parallel steps cannot persist over distance exceeding O(M τ / (t h)).
The slope labels are averaged over (a,b), without requiring any regularity
of the ellipse, the horizontal location or the point set as the axis varies.
All coordinates are unscaled; t is angular size, τ is effective vertical
thickness.  The gap charge is uniform, including rational directions.
-/

/- ArcHead2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


/-- Short chords on one half of an elliptic arc in determinant coordinates. -/
structure Arc (M a t τ Λ r q : ℝ) : Prop where
  scale : 0 < M
  height : 0 < t
  thick : 0 ≤ τ
  st : M/4 ≤ a
  su : a ≤ 2*M
  bot : 0 ≤ r
  top : r ≤ M
  lo : M^2*t ≤ q
  hi : q ≤ 10^20*M^2*t
  cur : M^2*t^2 ≤ Λ
  curb : Λ ≤ 10^20*M^2*t^2
  err : |q^2-Λ*r*(a-r)| ≤ M^3*t*τ

namespace Arc
variable {M a t τ Λ r q s p u v j k : ℝ}
variable (x : Arc M a t τ Λ r q)
include x

theorem chord (y : Arc M a t τ Λ s p) :
    |(q+p)*(p-q)-Λ*(s-r)*(a-r-s)| ≤ 2*M^3*t*τ := by
  rw [show (q+p)*(p-q)-Λ*(s-r)*(a-r-s) =
    (p^2-Λ*s*(a-s))-(q^2-Λ*r*(a-r)) by ring]
  exact (abs_sub ..).trans (by linarith only [x.err,y.err])

theorem slope (y : Arc M a t τ Λ s p) (h : r ≤ s) :
    |p-q| ≤ M*(10^20*t*(s-r)+τ) := by
  have hm := x.scale
  have ht := x.height
  have hτ := x.thick
  have hΛ := (show 0 ≤ M^2*t^2 by positivity).trans x.cur
  have h0 := sub_nonneg.mpr h
  have hs : |a-r-s| ≤ 2*M :=
    abs_le.mpr ⟨by linarith only [x.st,x.top,y.top,hm],by linarith only [x.su,x.bot,y.bot]⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*M^2*t by positivity)
  calc
    _ ≤ |(q+p)*(p-q)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((show 2*M^2*t ≤ q+p by linarith only [x.lo,y.lo]).trans
        (le_abs_self _)) (abs_nonneg _)
    _ ≤ |(q+p)*(p-q)-Λ*(s-r)*(a-r-s)|+|Λ*(s-r)*(a-r-s)| := by
      simpa only [sub_add_cancel] using abs_add_le ((q+p)*(p-q)-Λ*(s-r)*(a-r-s)) (Λ*(s-r)*(a-r-s))
    _ ≤ 2*M^3*t*τ+10^20*M^2*t^2*(s-r)*(2*M) := by
      refine add_le_add (x.chord y) ?_
      rw [abs_mul,abs_of_nonneg (show 0≤ Λ*(s-r) by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right x.curb h0) hs (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem monotoneSign (y : Arc M a t τ Λ s p) (h : r ≤ s) :
    (r+s ≤ a → -M*τ ≤ p-q) ∧ (a ≤ r+s → p-q ≤ M*τ) := by
  have hm := x.scale
  have ht := x.height
  have hτ := x.thick
  have hΛ := (show 0 ≤ M^2*t^2 by positivity).trans x.cur
  have hs : 0 < q+p := lt_of_lt_of_le (show 0< 2*M^2*t by positivity)
    (by linarith only [x.lo,y.lo])
  have h0 := sub_nonneg.mpr h
  have he := mul_le_mul_of_nonneg_right (show 2*M^2*t ≤ q+p by linarith only [x.lo,y.lo])
    (show 0 ≤ M*τ by positivity)
  obtain ⟨h1,h2⟩ := abs_le.mp (x.chord y)
  constructor
  · intro h'
    apply le_of_mul_le_mul_left _ hs
    have hh : 0 ≤ a-r-s := by linarith only [h']
    linarith only [he,h1,mul_nonneg (mul_nonneg hΛ h0) hh]
  · intro h'
    apply le_of_mul_le_mul_left _ hs
    have hh : a-r-s ≤ 0 := by linarith only [h']
    linarith only [he,h2,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hΛ h0) hh]

/-- The increment of any chord can have only a small component contrary to
the monotonicity of its half of the ellipse.  This prevents two parallel
lattice steps from persisting for a long distance. -/
theorem signProd (y : Arc M a t τ Λ s p) (z : Arc M a t τ Λ u v)
    (h : r ≤ s) (g : r ≤ u)
    (ha : (r+s ≤ a ∧ r+u ≤ a) ∨ (a ≤ r+s ∧ a ≤ r+u)) :
    -10^20*M^3*t*τ ≤ (p-q)*(v-q) := by
  have hm := x.scale
  have ht := x.height
  have hτ := x.thick
  have bound {A B U T : ℝ} (ha : -T ≤ A) (hb : -T ≤ B) (ha' : A ≤ U)
      (hb' : B ≤ U) (hU : 0 ≤ U) (hT : 0 ≤ T) : -(U*T) ≤ A*B := by
    rcases le_total 0 A with hA|hA
    · linarith only [mul_le_mul_of_nonneg_left hb hA,mul_le_mul_of_nonneg_right ha' hT]
    linarith only [mul_le_mul_of_nonpos_left hb' hA,mul_le_mul_of_nonneg_left ha hU]
  have hx := x.monotoneSign y h
  have hy := x.monotoneSign z g
  have hu : 0 ≤ M^2*t := by positivity
  rw [show -10^20*M^3*t*τ = -(10^20*M^2*t*(M*τ)) by ring]
  rcases ha with ⟨a1,a2⟩|⟨a1,a2⟩
  · apply bound (by linarith only [hx.1 a1]) (by linarith only [hy.1 a2])
    · linarith only [y.hi,x.lo,hu]
    · linarith only [z.hi,x.lo,hu]
    · positivity
    · positivity
  rw [← neg_mul_neg (p-q) (v-q)]
  apply bound (by linarith only [hx.2 a1]) (by linarith only [hy.2 a2])
  · linarith only [x.hi,y.lo,hu]
  · linarith only [x.hi,z.lo,hu]
  · positivity
  · positivity

theorem parallel (y : Arc M a t τ Λ s p) (z : Arc M a t τ Λ u v)
    (w : Arc M a t τ Λ j k)
    (h : r ≤ s) (g : r ≤ u)
    (ha : (r+s ≤ a ∧ r+u ≤ a) ∨ (a ≤ r+s ∧ a ≤ r+u))
    (hj : j = u+(s-r)) (hk : k = v+(p-q)) :
    t*(s-r)*(u-r) ≤ 10^21*M*τ := by
  have hm := x.scale
  have ht := x.height
  have hτ := x.thick
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x.cur
    (sub_nonneg.mpr h)) (sub_nonneg.mpr g)
  have h1 := (abs_le.mp (x.chord y)).1
  have h2 := (abs_le.mp (z.chord w)).2
  rw [hj,hk] at h2
  apply le_of_mul_le_mul_left _ (show 0 < M^2*t by positivity)
  linarith only [x.signProd y z h g ha,hs,h1,h2,show 0 ≤ M^3*t*τ by positivity]

end Arc


end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArcProbe2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


def det (S z : Ray) := (wedge S z : ℝ)
theorem det_eq (S z : Ray) :
    det S z = (S.1:ℝ)*z.2-(S.2:ℝ)*z.1 := by unfold det wedge;push_cast;rfl

theorem det_add (S z : Ray) (h : ℕ) (p : ℤ) :
    det S (z+((h:ℤ),p)) = det S z + ((S.1:ℝ)*p-(S.2:ℝ)*h) := by
  simp only [det_eq,Prod.fst_add,Prod.snd_add];push_cast;ring

def Cold (J : Finset Ray) (h : ℕ) (r : ℤ) :=
  ∀ z ∈ J,r < z.1 → r+h ≤ z.1
open scoped Classical in
def lonely (J : Finset Ray) (H : ℕ) :=
  (J.image Prod.fst).filter (Cold J H)

open scoped Classical in
def probe (J : Finset Ray) (h : ℕ) (p : ℤ) :=
  (J.filter (fun z => Cold J h z.1 ∧ z+((h:ℤ),p) ∈ J)).image Prod.fst

def slopes (M : ℕ) (S : Ray) (t τ : ℝ) (h : ℕ) :=
  (axisBox M).filter (fun p : ℤ => |(S.1:ℝ)*p-(S.2:ℝ)*h| ≤ (M:ℝ)*(10^20*t*h+τ))

theorem cold_pack {J : Finset Ray} {A : Finset ℤ} {h : ℕ} {D : ℝ}
    (hh : 0< h) (hd : 0≤ D)
    (hs : ∀ r ∈ A,r ∈ J.image Prod.fst ∧ Cold J h r)
    (hb : ∀ r ∈ A,∀ s ∈ A,r< s → (s:ℝ)-r ≤ D) :
    (A.card:ℝ) ≤ D/h+1 := by
  have hx : 0<(h:ℝ) := by exact_mod_cast hh
  have lo (r : ℤ) (hr : r ∈ A) (s : ℤ) (hs' : s ∈ A) (lt : r< s) :
      1 ≤ (s:ℝ)/h-r/h ∧ (s:ℝ)/h-r/h ≤ D/h := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hs _ hs').1
    have he : (r:ℝ)+h≤ z.1 := by exact_mod_cast (hs _ hr).2 z hz lt
    rw [←sub_div]
    exact ⟨(le_div_iff₀ hx).mpr (by linarith only [he]),
      div_le_div_of_nonneg_right (hb r hr _ hs' lt) hx.le⟩
  apply pack_real (fun r : ℤ => (r:ℝ)/h) (by positivity)
  · intro r hr s hs'
    rcases lt_trichotomy r s with h|h|h
    · obtain ⟨h1,h2⟩ := lo _ hr _ hs' h
      exact abs_le.mpr ⟨by linarith only [h1,h2],by linarith only [h1,h2]⟩
    · rw [h,sub_self,abs_zero];positivity
    · obtain ⟨h1,h2⟩ := lo _ hs' _ hr h
      exact abs_le.mpr ⟨by linarith only [h1,h2],h2⟩
  intro r hr s hs' hn
  rcases lt_or_gt_of_ne hn with h|h
  · rw [abs_sub_comm];exact (lo _ hr _ hs' h).1.trans (le_abs_self _)
  exact (lo _ hs' _ hr h).1.trans (le_abs_self _)

structure Tube (M : ℕ) (S : Ray) (t τ Λ D : ℝ) (J : Finset Ray) : Prop where
  base : 1 ≤ M
  rad : 0 < t
  thick : 0 ≤ τ
  width : 0 ≤ D
  arc : ∀ z ∈ J, Arc M S.1 t τ Λ z.1 (det S z)
  vert : ∀ z ∈ J,0 ≤ z.2 ∧ z.2 ≤ M
  span : ∀ z ∈ J,∀ y ∈ J,(y.1:ℝ)-z.1 ≤ D

namespace Tube
variable {M h H : ℕ} {S : Ray} {t τ Λ D : ℝ} {J : Finset Ray}
variable (a : Tube M S t τ Λ D J)
include a

theorem small (hH : 0< H) : ((lonely J H).card:ℝ) ≤ D/H+1 := by
  classical
  apply cold_pack (J:=J) hH a.width (fun _ hr => mem_filter.mp hr)
  intro r hr s hs _
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hr).1
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
  exact a.span x hx y hy

theorem cover :
    J.image Prod.fst ⊆ lonely J H ∪
      (Icc 1 H).biUnion (fun h => (slopes M S t τ h).biUnion (probe J h)) := by
  classical
  intro r hr
  by_cases hc : Cold J H r
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hr,hc⟩))
  unfold Cold at hc
  push Not at hc
  obtain ⟨y,hy,hry,hry'⟩ := hc
  let U := J.filter (fun y => r< y.1)
  have hy' : y ∈ U := mem_filter.mpr ⟨hy,hry⟩
  obtain ⟨z,hz,hmin⟩ := exists_min_image U Prod.fst ⟨y,hy'⟩
  obtain ⟨hz',hzr⟩ := mem_filter.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  let h := (z.1-x.1).toNat
  let p := z.2-x.2
  have lo : (h:ℤ) = z.1-x.1 := by dsimp [h];omega
  have hlo : (h:ℝ) = (z.1:ℝ)-x.1 := by exact_mod_cast lo
  have hm := hmin y hy'
  have hh : h ∈ Icc 1 H := mem_Icc.mpr ⟨by omega,by omega⟩
  have he : x+((h:ℤ),p)=z := Prod.ext (by simp [lo]) (by simp [p])
  have hp : p ∈ slopes M S t τ h := by
    refine mem_filter.mpr ⟨axisBox_mem.mpr ?_,?_⟩
    · obtain ⟨h1,h2⟩ := a.vert z hz'
      obtain ⟨h3,h4⟩ := a.vert x hx
      dsimp [p];omega
    have hm := (a.arc x hx).slope (a.arc z hz') (by exact_mod_cast hzr.le)
    rw [←hlo,← he,det_add,add_sub_cancel_left] at hm
    exact hm
  refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨h,hh,mem_biUnion.mpr ⟨p,hp,?_⟩⟩))
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,?_,by rwa [he]⟩,rfl⟩
  intro v hv hv'
  have hh := hmin v (mem_filter.mpr ⟨hv,hv'⟩)
  omega

theorem fibers :
    (J.card:ℝ) ≤ ((J.image Prod.fst).card:ℝ)*(8*τ+1) := by
  have hτ := a.thick
  apply pack_fibers Prod.fst (by positivity) le_rfl
  intro V hv k _ hk
  apply pack_real (fun z : Ray => (z.2:ℝ)) (by positivity)
  · intro x hx y hy
    have he := (hk x hx).trans (hk y hy).symm
    have ax := a.arc x (hv hx)
    have h := ax.slope (a.arc y (hv hy)) (by rw [he])
    have hs : det S y-det S x = (S.1:ℝ)*(y.2-x.2) := by rw [det_eq,det_eq,he];ring
    have hp : 0 < (S.1:ℝ) := lt_of_lt_of_le (by have := ax.scale;positivity) ax.st
    rw [hs,abs_mul,abs_of_pos hp,he,sub_self,mul_zero,zero_add] at h
    rw [abs_sub_comm]
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,mul_le_mul_of_nonneg_right ax.st hτ,mul_nonneg hp.le hτ]
  intro x hx y hy hne
  have hn : x.2≠y.2 := fun h => hne (Prod.ext ((hk x hx).trans (hk y hy).symm) h)
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)

end Tube

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArcCharge -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


def OneSide (S : Ray) (J : Finset Ray) :=
  (∀ z ∈ J,2*z.1 ≤ S.1) ∨ (∀ z ∈ J,S.1 ≤ 2*z.1)

def cost (M : ℕ) (t τ : ℝ) (h : ℕ) :=
  min (M:ℝ) (10^21*M*τ/(t*h))/h+1

def bill (M H : ℕ) (S : Ray) (t τ D : ℝ) :=
  D/H+1+(M:ℝ)*τ+∑ h ∈ Icc 1 H,((slopes M S t τ h).card:ℝ)*cost M t τ h

theorem cost_nn {M h : ℕ} {t τ : ℝ} (ht : 0< t) (hτ : 0≤ τ) : 0 ≤ cost M t τ h := by
  unfold cost;positivity

theorem bill_nn {M H : ℕ} {S : Ray} {t τ D : ℝ} (ht : 0< t) (hτ : 0≤ τ) (hD : 0≤ D) :
    0 ≤ bill M H S t τ D := by
  unfold bill
  exact add_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (cost_nn ht hτ))

namespace Tube
variable {M h H : ℕ} {S : Ray} {t τ Λ D : ℝ} {J : Finset Ray}
variable (a : Tube M S t τ Λ D J)
include a

theorem probes (hb : OneSide S J) (hh : 0< h) (p : ℤ) :
    ((probe J h p).card:ℝ) ≤ cost M t τ h := by
  classical
  have ht := a.rad
  have hτ := a.thick
  apply cold_pack (J:=J) hh (by positivity)
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact ⟨mem_image_of_mem Prod.fst (mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  intro r hr s hs hrs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
  obtain ⟨hx,_,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,_,hy'⟩ := mem_filter.mp hy
  have ax := a.arc x hx
  have ay := a.arc y hy
  refine le_min (by linarith only [ax.bot,ay.top]) ?_
  have h1 := ax.parallel (a.arc _ hx') ay (a.arc _ hy') (by simp)
    (by exact_mod_cast hrs.le) ?_ (by simp) ?_
  · rw [Prod.fst_add,Int.cast_add,Int.cast_natCast,add_sub_cancel_left] at h1
    exact (le_div_iff₀ (by positivity : 0< t*h)).mpr (by linarith only [h1])
  · rcases hb with hb|hb
    · left
      have hx1 := hb x hx
      have hx2 := hb _ hx'
      have hy1 := hb y hy
      exact ⟨by exact_mod_cast (show x.1+(x+((h:ℤ),p)).1≤ S.1 by omega),
        by exact_mod_cast (show x.1+y.1≤ S.1 by omega)⟩
    right
    have hx1 := hb x hx
    have hx2 := hb _ hx'
    have hy1 := hb y hy
    exact ⟨by exact_mod_cast (show S.1≤ x.1+(x+((h:ℤ),p)).1 by omega),
      by exact_mod_cast (show S.1≤ x.1+y.1 by omega)⟩
  · rw [det_add,det_add];ring

theorem projection (hb : OneSide S J) (hH : 0< H) :
    ((J.image Prod.fst).card:ℝ) ≤ bill M H S t τ D := by
  have hτ := a.thick
  have hc := (card_le_card (a.cover (H:=H))).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le) _))
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_add,Nat.cast_sum]
  unfold bill
  refine add_le_add ((a.small hH).trans (le_add_of_nonneg_right (by positivity))) ?_
  refine sum_le_sum fun h hh => ?_
  refine le_trans (Nat.cast_le.mpr (card_biUnion_le)) ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p _ => a.probes hb (mem_Icc.mp hh).1 p

theorem one (hb : OneSide S J) (hH : 0< H) :
    (J.card:ℝ) ≤ 18*bill M H S t τ D := by
  have hτ := a.thick
  rcases le_total τ 1 with he|he
  · have h := mul_le_mul (a.projection hb hH) (show 8*τ+1≤ 18 by linarith)
      (by positivity) (bill_nn a.rad hτ a.width)
    rw [mul_comm (bill ..)] at h
    exact a.fibers.trans h
  have hm : (1:ℝ) ≤ M := by exact_mod_cast a.base
  have hc : ((J.image Prod.fst).card:ℝ) ≤ (M:ℝ)+1 := by
    apply pack_real (fun r : ℤ => (r:ℝ)) (by positivity)
    · intro r hr s hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
      have ax := a.arc x hx
      have ay := a.arc y hy
      exact abs_le.mpr ⟨by linarith only [ax.bot,ay.top],by linarith only [ax.top,ay.bot]⟩
    intro r _ s _ hn
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
  have hx : (M:ℝ)*τ ≤ bill M H S t τ D := by
    unfold bill
    have hD := a.width
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => mul_nonneg (by positivity) (cost_nn a.rad hτ)))
  refine a.fibers.trans ((mul_le_mul (hc.trans (show (M:ℝ)+1 ≤ 2*M by linarith))
    (show 8*τ+1≤ 9*τ by linarith) (by positivity) (by positivity)).trans ?_)
  linarith only [hx]

theorem count (hH : 0< H) :
    (J.card:ℝ) ≤ 36*bill M H S t τ D := by
  have sub (A : Finset Ray) (ha : A ⊆ J) : Tube M S t τ Λ D A :=
    ⟨a.base,a.rad,a.thick,a.width,fun z hz => a.arc z (ha hz),
     fun z hz => a.vert z (ha hz),fun z hz y hy => a.span z (ha hz) y (ha hy)⟩
  let f := fun z : Ray => 2*z.1 ≤ S.1
  have h1 := (sub _ (filter_subset f J)).one (Or.inl fun _ hz => (mem_filter.mp hz).2) hH
  have h2 := (sub _ (filter_subset (fun z => ¬f z) J)).one
    (Or.inr fun _ hz => (lt_of_not_ge (mem_filter.mp hz).2).le) hH
  have hc : (J.card:ℝ)=((J.filter f).card:ℝ)+((J.filter fun z => ¬ f z).card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=J) f).symm
  linarith only [h1,h2,hc]

end Tube

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArcStripe2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


def content (S : Ray) := Int.gcd S.1 S.2

theorem primitive_content {v : Ray} (hv : primitiveRay v) : content v = 1 := by
  obtain ⟨a,b,he⟩ := hv
  have hd : (content v:ℤ) ∣ (1:ℤ) := he ▸ dvd_add
    (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) a)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) b)
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast hd)

theorem process {M : ℕ} {S : Ray} (hM : 1≤ M) (hS : (M:ℝ)/4≤ S.1) :
    ∃ v, primitiveRay v ∧ S=scaleRay (content S) v ∧
      1 ≤ content S ∧ (M:ℝ) ≤ 4*content S*rayNorm v := by
  have hm : (1:ℝ)≤ M := by exact_mod_cast hM
  have hs : 0< S.1 := by exact_mod_cast (show (0:ℝ)< S.1 by linarith)
  obtain ⟨q,v,hq,hv,he,hen⟩ := decompose_ray (x:=S) (by intro h;rw [h] at hs;exact lt_irrefl _ hs)
  have hd : content S=q := by
    rw [he]
    change Int.gcd ((q:ℤ)*v.1) ((q:ℤ)*v.2)=q
    rw [Int.gcd_mul_left,Int.natAbs_natCast,show Int.gcd v.1 v.2=1 from primitive_content hv,mul_one]
  refine ⟨v,hv,by rwa [hd],by rwa [hd],?_⟩
  have hh : (S.1:ℝ) ≤ rayNorm S := by
    have hh : S.1 ≤ (rayNorm S:ℤ) := by unfold rayNorm;omega
    exact_mod_cast hh
  rw [hen,Nat.cast_mul] at hh
  rw [hd]
  linarith only [hh,hS]

theorem content_le {M : ℕ} {S y : Ray} (hM : 1≤ M) (hS : (M:ℝ)/4≤ S.1)
    (hy : det S y ≠ 0) : (content S:ℝ) ≤ |det S y| := by
  obtain ⟨v,_,he,hq,_⟩ := process hM hS
  have he' : det S y = (content S:ℝ)*det v y := by
    rw [det_eq,det_eq]
    conv_lhs => rw [he]
    simp only [scaleRay,Int.cast_mul,Int.cast_natCast];ring
  have hn : wedge v y ≠ 0 := by
    intro h
    apply hy;rw [he',det,h];simp
  rw [he',abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_mul_of_one_le_right (by positivity) (by unfold det;exact_mod_cast Int.one_le_abs hn)

theorem stripe {M : ℕ} {S : Ray} {Y : Finset Ray} {B : ℝ}
    (hM : 1≤ M) (hS : (M:ℝ)/4≤ S.1) (hB : 0≤ B)
    (hs : Y ⊆ raySquare (2*M)) (hb : ∀ y ∈ Y, |det S y|≤ B) :
    (Y.card:ℝ) ≤ 66*(B+content S) := by
  obtain ⟨v,hv,he,hq,hc⟩ := process hM hS
  have hq' : (1:ℝ)≤ content S := by exact_mod_cast hq
  have hq0 : (0:ℝ)< content S := by linarith
  have hp : (0:ℝ)< rayNorm v := by exact_mod_cast primitive_nonzero hv
  have hw (y) (hy : y ∈ Y) : |(wedge v y:ℝ)| ≤ B/content S := by
    apply (le_div_iff₀ hq0).mpr
    have hh := hb _ hy
    have hh' : det S y = (wedge v y:ℝ)*content S := by
      rw [det_eq]
      conv_lhs => rw [he]
      simp only [scaleRay,wedge,Int.cast_mul,Int.cast_natCast,Int.cast_sub];ring
    rwa [hh',abs_mul,abs_of_pos hq0] at hh
  have hh := pack_int_image (J:=Y) (wedge v) (by positivity) hw
  refine le_trans (pack_fibers (wedge v) (B:=33*content S) (by positivity) hh ?_) ?_
  swap
  · field_simp
    linarith only [hq0]
  intro V hV d _ hd
  have hf : V ⊆ (raySquare (2*M)).filter (fun y => wedge v y=d) :=
    fun y hy => mem_filter.mpr ⟨hs (hV hy),hd _ hy⟩
  apply le_of_mul_le_mul_right _ hp
  have hk := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hf))
      hp.le).trans (rayStripe_count hv d)
  push_cast at hk
  linarith only [hk,hc,mul_le_mul_of_nonneg_right hq' hp.le]

theorem stripe_nonzero {M : ℕ} {S : Ray} {Y : Finset Ray} {B : ℝ}
    (hM : 1≤ M) (hS : (M:ℝ)/4≤ S.1) (hB : 0≤ B)
    (hs : Y ⊆ raySquare (2*M)) (hb : ∀ y ∈ Y, 0 < |det S y| ∧ |det S y|≤ B) :
    (Y.card:ℝ) ≤ 132*B := by
  rcases Y.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp only [h,card_empty,Nat.cast_zero];positivity
  have hc := content_le hM hS (abs_pos.mp (hb _ hy).1)
  linarith only [hc,(hb _ hy).2,stripe hM hS hB hs (fun y hy => (hb _ hy).2)]

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArcGcd2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


theorem gcd_sum (X : ℕ) {h : ℕ} (hh : 1≤ h) (f : ℕ → ℝ) (hf : ∀ i,0≤ f i) :
    (∑ a ∈ Icc 1 X, (a.gcd h:ℝ)*f (a.gcd h)) ≤ X * ∑ e ∈ h.divisors, f e := by
  have hg (a : ℕ) (_ : a ∈ Icc 1 X) : a.gcd h ∈ h.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,by omega⟩
  rw [← sum_fiberwise_of_maps_to hg (fun a => (a.gcd h:ℝ)*f (a.gcd h)),mul_sum]
  refine sum_le_sum fun e he => ?_
  let U := (Icc 1 X).filter (fun a => a.gcd h=e)
  have h1 : 1≤ e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hh
  have hs : U ⊆ multiples X e := by
    intro a ha
    obtain ⟨ha,hg⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,hg ▸ Nat.gcd_dvd_left _ _⟩
  have hc : U.card*e ≤ X := (Nat.mul_le_mul_right _ ((card_le_card hs).trans
    (multiples_le _ h1))).trans (Nat.div_mul_le_self _ _)
  have he : (∑ a ∈ U, (a.gcd h:ℝ)*f (a.gcd h)) = ∑ _ ∈ U, (e:ℝ)*f e := by
    refine sum_congr rfl fun a ha => ?_
    rw [(mem_filter.mp ha).2]
  rw [he,sum_const,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hf e)

theorem gcd_first (X : ℕ) {h : ℕ} (hh : 1≤ h) :
    (∑ a ∈ Icc 1 X,(a.gcd h:ℝ)) ≤ (X:ℝ)*h.divisors.card := by
  simpa using gcd_sum X hh (fun _ => 1) (fun _ => zero_le_one)

theorem gcd_second (X : ℕ) :
    (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 0 X, (a.gcd b:ℝ)^2) ≤ 2*(X:ℝ)^3 := by
  have hh : ∀ b ∈ Icc 1 X, (∑ a ∈ Icc 1 X,(a.gcd b:ℝ)^2) ≤
      X * ∑ e ∈ b.divisors, (e:ℝ) := by
    intro b hb
    simpa only [sq] using gcd_sum X (mem_Icc.mp hb).1 ((↑) : ℕ → ℝ) (by intros;positivity)
  have h0 : ∑ a ∈ Icc 1 X,(a.gcd 0:ℝ)^2 ≤ (X:ℝ)^3 := by
    refine (sum_le_sum (g:=fun _ => (X:ℝ)^2) ?_).trans ?_
    · intro a ha
      simp only [Nat.gcd_zero_right]
      gcongr;exact (mem_Icc.mp ha).2
    simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel];exact le_of_eq (by ring)
  have he : ∑ b ∈ Icc 1 X, ∑ e ∈ b.divisors, (e:ℝ) ≤ (X:ℝ)^2 := by
    rw [weighted_region]
    have h1 (d : ℕ) (hd : d ∈ Icc 1 X) :
        (∑ p ∈ (region X).filter (fun p => p.1=d), (p.1:ℝ)) ≤ X := by
      let A := (region X).filter (fun p => p.1=d)
      have hp := (mem_Icc.mp hd).1
      have hc : A.card ≤ (Icc 1 (X/d)).card := by
        apply card_le_card_of_injOn Prod.snd
        · intro p h
          obtain ⟨hy,he⟩ := mem_filter.mp h
          obtain ⟨hs,hb⟩ := mem_filter.mp hy
          rw [he,mul_comm] at hb
          exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_product.mp hs).2).1,
            (Nat.le_div_iff_mul_le hp).mpr hb⟩
        intro p hp q hq h
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
      have he : ∑ p ∈ A, (p.1:ℝ) = ∑ _ ∈ A,(d:ℝ) :=
        sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])
      rw [he,sum_const,nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self X d)
    have hi : ∀ p ∈ region X, p.1 ∈ Icc 1 X :=
      fun p hp => (mem_product.mp (mem_filter.mp hp).1).1
    rw [← sum_fiberwise_of_maps_to hi (fun p => (p.1:ℝ))]
    exact (sum_le_sum h1).trans (by simp [Nat.card_Icc,sq])
  rw [sum_comm,Icc_eq_cons_Ioc (Nat.zero_le X),sum_cons,
    show Ioc 0 X = Icc 1 X by ext n; simp only [mem_Icc,mem_Ioc];omega]
  have h := sum_le_sum hh
  rw [←mul_sum] at h
  linarith only [h0,h,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg X)]

theorem divisor_harmonic {H : ℕ} (hh : 1 ≤ H) :
    ∑ h ∈ Icc 1 H, (h.divisors.card:ℝ) * (1/h) ≤ (1 + Real.log H)^2 := by
  let A := (Icc 1 H).sigma (fun n => n.divisors)
  let T := (Icc 1 H) ×ˢ (Icc 1 H)
  let e := fun p : (Σ _ : ℕ,ℕ) => (p.2,p.1/p.2)
  have ef (p) (hp : p ∈ A) : (e p).1*(e p).2=p.1 :=
    Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
  have h1 : Set.InjOn e ↑A := by
    intro p hp q hq he
    have h : p.1=q.1 := by rw [←ef p hp,←ef q hq,he]
    exact Sigma.ext h (heq_of_eq (congrArg Prod.fst he))
  have ht : A.image e ⊆ T := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb⟩ := mem_sigma.mp hp
    obtain ⟨h,h'⟩ := mem_Icc.mp ha
    have hd := (Nat.mem_divisors.mp hb).1
    have hq := Nat.le_of_dvd h hd
    have hh := Nat.pos_of_dvd_of_pos hd h
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hh,hq.trans h'⟩,
      mem_Icc.mpr ⟨Nat.div_pos hq hh,(Nat.div_le_self _ _).trans h'⟩⟩
  calc
    _ = ∑ p ∈ A, 1/(p.1:ℝ) := by simp [A,sum_sigma,nsmul_eq_mul]
    _ ≤ ∑ y ∈ T, (1/(y.1:ℝ))*(1/(y.2:ℝ)) := by
      apply sum_le_sum_of_injOn e h1 ht
      · intro p hp
        rw [one_div,one_div,one_div,←mul_inv,← Nat.cast_mul,ef p hp]
      intros;positivity
    _ = (∑ n ∈ Icc 1 H, 1/(n:ℝ))^2 := by
      unfold T; rw [sq,sum_mul_sum,sum_product]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (sum_Icc_inv_le H hh) _

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArcWall2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


def panel (M : ℕ) := (Icc 1 (2*M)).filter (fun a => M≤ 4*a)
def wall (M : ℕ) := ((panel M) ×ˢ (Icc 0 (2*M))).image (fun p => ((p.1:ℤ),(p.2:ℤ)))

theorem wall_sum (M : ℕ) (f : Ray → ℝ) :
    (∑ S ∈ wall M, f S) = ∑ a ∈ panel M, ∑ b ∈ Icc 0 (2*M),f ((a:ℤ),(b:ℤ)) := by
  unfold wall
  rw [sum_image,sum_product]
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
  simpa using h

theorem wall_mem {M : ℕ} {x y : Ray} (hx : RayBox M M x) (hy : RayBox M M y) :
    x+y ∈ wall M := by
  have hm := hx.hv
  have h : (M:ℝ)/4 ≤ (x.1:ℝ)+y.1 := by linarith only [hx.lo,hy.lo]
  have h1 : (M:ℤ) ≤ 4*(x.1+y.1) :=
    by exact_mod_cast (show (M:ℝ) ≤ 4*((x.1:ℝ)+y.1) by linarith)
  have h2 : x.1+y.1 ≤ 2*(M:ℤ) :=
    by exact_mod_cast (show (x.1:ℝ)+y.1 ≤ 2*M by linarith only [hx.hi,hy.hi])
  have h3 : x.2+y.2 ≤ 2*(M:ℤ) :=
    by exact_mod_cast (show (x.2:ℝ)+y.2 ≤ 2*M by linarith only [hx.top,hy.top])
  have h4 : (0:ℤ)≤ x.2+y.2 :=
    by exact_mod_cast (show (0:ℝ)≤(x.2:ℝ)+y.2 by linarith only [hx.bot,hy.bot])
  have h5 : 0< M := by exact_mod_cast hm
  refine mem_image.mpr ⟨((x.1+y.1).toNat,(x.2+y.2).toNat),?_,?_⟩
  · simp only [panel,mem_product,mem_filter,mem_Icc];omega
  exact Prod.ext (by simp;omega) (by simp;omega)

theorem wall_tip {M : ℕ} {S : Ray} (hs : S ∈ wall M) :
    (M:ℝ)/4 ≤ S.1 ∧ (S.1:ℝ) ≤ 2*M ∧ 0 ≤ S.2 ∧ S.2 ≤ 2*(M:ℤ) := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hs
  simp only [panel,mem_product,mem_filter,mem_Icc] at ha
  simp only [Int.cast_natCast]
  refine ⟨?_,by exact_mod_cast ha.1.1.2,by omega,by omega⟩
  have h : (M:ℝ)≤ 4*a := by exact_mod_cast ha.1.2
  linarith

theorem wall_card {M : ℕ} (hM : 1 ≤ M) :
    ((wall M).card:ℝ) ≤ 6*(M:ℝ)^2 := by
  have hp : (panel M).card ≤ 2*M := by
    simpa [panel,Nat.card_Icc] using card_le_card (filter_subset (fun a => M≤ 4*a) (Icc 1 (2*M)))
  have he : (wall M).card ≤ 6*M^2 := by
    refine le_trans card_image_le ?_
    rw [card_product,Nat.card_Icc,Nat.sub_zero]
    exact (Nat.mul_le_mul_right _ hp).trans (by nlinarith)
  exact_mod_cast he

theorem wall_second (M : ℕ) :
    ∑ S ∈ wall M, (content S:ℝ)^2 ≤ 16*(M:ℝ)^3 := by
  rw [wall_sum]
  simp only [content,Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
  have h : panel M ⊆ Icc 1 (2*M) := filter_subset _ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sum_nonneg fun _ _ =>
    sq_nonneg _)) ((gcd_second _).trans ?_)
  push_cast;ring_nf;exact le_rfl

theorem slope_row {M h a : ℕ} (hM : 1 ≤ M) (ha : a ∈ panel M) {t τ : ℝ}
    (ht : 0< t) (hτ : 0≤ τ) :
    (∑ b ∈ Icc 0 (2*M), ((slopes M ((a:ℤ),(b:ℤ)) t τ h).card:ℝ)) ≤
      66*((M:ℝ)*(10^20*t*h+τ)+(a.gcd h:ℝ)) := by
  let S : Ray := ((a:ℤ),(h:ℤ))
  let U := (Icc 0 (2*M)).sigma (fun b => slopes M ((a:ℤ),(b:ℤ)) t τ h)
  let e := fun p : (Σ _ : ℕ,ℤ) => ((p.1:ℤ),p.2)
  have he : Set.InjOn e ↑U := by
    rintro ⟨b,c⟩ _ ⟨d,f⟩ _ h
    have hb : b=d := by simpa [e] using (congrArg Prod.fst h)
    exact Sigma.ext hb (heq_of_eq (congrArg Prod.snd h))
  have hs : U.image e ⊆ raySquare (2*M) := by
    intro y hy
    obtain ⟨⟨b,p⟩,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hb,hp⟩ := mem_sigma.mp hp
    have h1 := (mem_Icc.mp hb).2
    have h2 := axisBox_mem.mp (mem_filter.mp hp).1
    dsimp at h1 h2
    rw [raySquare_mem,rayNorm]
    simp only [e,Int.natAbs_natCast];omega
  have hb : ∀ y ∈ U.image e, |det S y|≤ (M:ℝ)*(10^20*t*h+τ) := by
    intro y hy
    obtain ⟨⟨b,p⟩,hp,rfl⟩ := mem_image.mp hy
    have hv := (mem_filter.mp (mem_sigma.mp hp).2).2
    simpa only [det_eq,S,e,Int.cast_natCast,mul_comm] using hv
  have hlo : (M:ℝ)/4 ≤ S.1 := by
    simp only [S,Int.cast_natCast]
    have h1 : (M:ℝ) ≤ 4*a := by exact_mod_cast (mem_filter.mp ha).2
    linarith
  have hc := stripe hM hlo (by positivity) hs hb
  rw [card_image_of_injOn he] at hc
  simpa only [U,card_sigma,Nat.cast_sum,S,content,Int.gcd_eq_natAbs_gcd_natAbs,
    Int.natAbs_natCast] using hc

theorem slope_sum {M h : ℕ} (hM : 1 ≤ M) (hh : 1 ≤ h) {t τ : ℝ}
    (ht : 0< t) (hτ : 0≤ τ) :
    (∑ S ∈ wall M,((slopes M S t τ h).card:ℝ)) ≤
      132*(M:ℝ)*((M:ℝ)*(10^20*t*h+τ)+h.divisors.card) := by
  rw [wall_sum]
  refine le_trans (sum_le_sum fun a ha => slope_row hM ha ht hτ) ?_
  have hsub : panel M ⊆ Icc 1 (2*M) := filter_subset _ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
  rw [←mul_sum,sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  have hg := gcd_first (2*M) hh
  push_cast at hg ⊢
  linarith only [hg]

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArcBill -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


theorem cost_step {M h : ℕ} {t τ d : ℝ} (ht : 0< t) (hτ : 0≤ τ)
    (hd : 0≤ d) (hh : 1≤ h) (hh' : h≤ M) :
    132*(M:ℝ)*((M:ℝ)*(10^20*t*h+τ)+d)*cost M t τ h ≤
      10^45*(M:ℝ)^2*(t*h+M*τ*(1/h)+d*(1/h)) := by
  have hp : (0:ℝ)< h := by exact_mod_cast hh
  have hm : (h:ℝ)≤ M := by exact_mod_cast hh'
  let L := min (M:ℝ) (10^21*M*τ/(t*h))
  have h1 : L ≤ M := min_le_left _ _
  have h2 : L*(t*h) ≤ 10^21*M*τ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  change 132*(M:ℝ)*(M*(10^20*t*h+τ)+d)*(L/h+1) ≤ _
  field_simp
  have hmp := hp.trans_le hm
  linarith only [h2,mul_le_mul_of_nonneg_right h2 hmp.le,mul_le_mul_of_nonneg_right h2 (sq_nonneg (M:ℝ)),
    mul_le_mul_of_nonneg_right h1 (show 0≤(M:ℝ)*τ by positivity),
    mul_le_mul_of_nonneg_right h1 (show 0≤(M:ℝ)^2*τ by positivity),
    mul_le_mul_of_nonneg_right hm (show 0≤(M:ℝ)*τ by positivity),
    mul_le_mul_of_nonneg_right hm (show 0≤(M:ℝ)^2*τ by positivity),
    mul_le_mul_of_nonneg_right h1 hd,mul_le_mul_of_nonneg_right hm hd,
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hmp.le hd),
    mul_le_mul_of_nonneg_right hm (mul_nonneg hmp.le hd),
    show 0≤(M:ℝ)*t*h^2 by positivity,show 0≤(M:ℝ)^2*t*h^2 by positivity,
    show 0≤(M:ℝ)^2*τ by positivity,show 0≤(M:ℝ)^3*τ by positivity,
    mul_nonneg hmp.le hd,mul_nonneg (sq_nonneg (M:ℝ)) hd]

theorem small_sum {M H : ℕ} {t τ : ℝ} (ht : 0< t) (hτ : 0≤ τ)
    (hH : 1 ≤ H) (hh : H≤ M) :
    ∑ h ∈ Icc 1 H, (∑ S ∈ wall M,((slopes M S t τ h).card:ℝ))*cost M t τ h ≤
      10^45*(M:ℝ)^2*(t*H^2+M*τ*(1+Real.log M)+(1+Real.log M)^2) := by
  have hm := hH.trans hh
  have hlog : 1+Real.log H ≤ 1+Real.log M := add_le_add le_rfl
    (Real.log_le_log (by positivity) (by exact_mod_cast hh))
  have hg : 0≤ 1+Real.log H := add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast hH))
  calc
    _ ≤ ∑ h ∈ Icc 1 H, 10^45*(M:ℝ)^2*(t*h+M*τ*(1/h)+(h.divisors.card:ℝ)*(1/h)) := by
      refine sum_le_sum fun h h' => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp h'
      exact (mul_le_mul_of_nonneg_right (slope_sum hm h1 ht hτ) (cost_nn ht hτ)).trans
        (cost_step ht hτ (by positivity) h1 (h2.trans hh))
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum]
      have hs : ∑ h ∈ Icc 1 H, (h:ℝ) ≤ (H:ℝ)^2 := by
        refine (sum_le_sum (g:=fun _ => (H:ℝ)) (fun h h' => ?_)).trans ?_
        · exact_mod_cast (mem_Icc.mp h').2
        simp [Nat.card_Icc,sq]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hs ht.le)
        (mul_le_mul_of_nonneg_left ((sum_Icc_inv_le H hH).trans hlog) (by positivity)))
        ((divisor_harmonic hH).trans (pow_le_pow_left₀ hg hlog _))) (by positivity)

theorem total {M H : ℕ} {t τ D : ℝ} (ht : 0< t) (hτ : 0≤ τ) (hD : 0≤ D)
    (hH : 1≤ H) (hh : H≤ M) :
    (∑ S ∈ wall M,bill M H S t τ D) ≤
      10^46*(M:ℝ)^2*(D/H+t*H^2+M*τ+1)*(1+Real.log M)^2 := by
  have hm := hH.trans hh
  have hx : 1≤ 1+Real.log M := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hm))
  have hx' : 1+Real.log M ≤ (1+Real.log M)^2 := by nlinarith only [hx]
  have hy := hx.trans hx'
  unfold bill
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  have he : (∑ h ∈ Icc 1 H, ∑ S ∈ wall M,((slopes M S t τ h).card:ℝ)*cost M t τ h) =
      ∑ h ∈ Icc 1 H,(∑ S ∈ wall M,((slopes M S t τ h).card:ℝ))*cost M t τ h :=
    sum_congr rfl fun h _ => (sum_mul _ _ _).symm
  rw [he]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (wall_card hm)
    (by positivity)) (small_sum ht hτ hH hh)) ?_
  let A := D/H+t*H^2+(M:ℝ)*τ+1
  have hA : 0≤ A := by unfold A;positivity
  have h1 : D/H+1+(M:ℝ)*τ ≤ A*(1+Real.log M)^2 :=
    (show D/H+1+(M:ℝ)*τ ≤ A by unfold A;linarith only [show 0≤ t*H^2 by positivity]).trans
      (le_mul_of_one_le_right hA hy)
  have h2 : t*H^2+M*τ*(1+Real.log M)+(1+Real.log M)^2 ≤ A*(1+Real.log M)^2 := by
    unfold A
    linarith only [mul_le_mul_of_nonneg_left hx' (show 0≤(M:ℝ)*τ by positivity),
      mul_le_mul_of_nonneg_left hy (show 0≤ t*H^2 by positivity),
      show 0≤ D/H*(1+Real.log M)^2 by positivity]
  change _ ≤ 10^46*(M:ℝ)^2*A*(1+Real.log M)^2
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (M:ℝ)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (M:ℝ)),
    show 0≤(M:ℝ)^2*A*(1+Real.log M)^2 by positivity]

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArcPaid3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Bow


structure Zoom (M Z B : ℝ) : Prop where
  base : 1 ≤ M
  resolution : 1 ≤ Z
  gain : 0 < B
  cap : B^9 * M^6 ≤ Z^4
  wide : B^3 * M ≤ Z
  flat : B * M^2 ≤ Z
  small : B ≤ M

structure Span (M Z B t ω : ℝ) : Prop extends Zoom M Z B where
  rad : 0< t
  short : t≤ 1
  pct : 0< ω
  unit : ω≤ 1
  coarse : ω*Z*t^3 ≤ 10^40*M

def thick (M Z t ω : ℝ) := 10^40*M/(ω*Z*t)
def width (M Z t ω : ℝ) := min M (10^40*M/(ω*Z*t^3))
def cutoff (M : ℕ) (Z B t ω : ℝ) :=
  min M ⌈ω*t*B*width M Z t ω⌉₊

namespace Span
variable {M Z B t ω : ℝ}
variable (s : Span M Z B t ω)
include s

theorem width_unit : 1 ≤ width M Z t ω := by
  have hm := s.base
  have hz := s.resolution
  have ht := s.rad
  have hw := s.pct
  exact le_min hm ((le_div_iff₀ (by positivity)).mpr (by simpa using s.coarse))

theorem pay : ω*t*B ≤ 10^14 := by
  have hm := s.base
  have hz := s.resolution
  have hb := s.gain
  have ht := s.rad
  have hw := s.pct
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num)
  apply le_of_mul_le_mul_left _ (show 0< M*Z by positivity)
  calc
    _ = ω^2*(ω*Z*t^3)*(B^3*M) := by ring
    _ ≤ 1^2*(10^40*M)*Z := by
      gcongr ?_^2 * ?_ * ?_
      · exact s.unit
      · exact s.coarse
      · exact s.wide
    _ ≤ _ := by linarith only [show 0≤ M*Z by positivity]

theorem pay2 : ω^3*t^4*B^3*(width M Z t ω)^2 ≤ 10^54 := by
  have hm := s.base
  have hz := s.resolution
  have hb := s.gain
  have ht := s.rad
  have hw := s.pct
  let D := width M Z t ω
  have hd : 0 < D := zero_lt_one.trans_le s.width_unit
  have hd' : D ≤ M := min_le_left _ _
  have hh : D * (ω*Z*t^3) ≤ 10^40*M :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num)
  apply le_of_mul_le_mul_left _ (show 0< Z^4 by positivity)
  calc
    _ = ω^5 * (D*(ω*Z*t^3))^4 * D^2 * B^9 := by unfold D;ring
    _ ≤ 1^5 * (10^40*M)^4 * M^2 * B^9 := by gcongr; exact s.unit
    _ ≤ _ := by linarith only [s.cap,show 0 ≤ Z^4 by positivity]

theorem charge : ω*t*B*(M*thick M Z t ω) ≤ 10^40 := by
  have hz := s.resolution
  have ht := s.rad
  have hw := s.pct
  unfold thick
  field_simp
  linarith only [s.flat]

end Span

theorem selected {M : ℕ} {Z B t ω : ℝ} (s : Span M Z B t ω) :
    1 ≤ cutoff M Z B t ω ∧ cutoff M Z B t ω ≤ M ∧
    ω*t*B * (width M Z t ω/cutoff M Z B t ω + t*(cutoff M Z B t ω:ℝ)^2 +
      M*thick M Z t ω+1) ≤ 10^56 := by
  let A := ω*t*B
  let D := width M Z t ω
  let H := cutoff M Z B t ω
  have hm := s.base
  have hz := s.resolution
  have hb := s.gain
  have ht := s.rad
  have hw := s.pct
  have hd : 0 < D := zero_lt_one.trans_le s.width_unit
  have hd' : D ≤ M := min_le_left _ _
  have ha : 0< A := by unfold A;positivity
  have h1 : 1 ≤ H := le_min (by exact_mod_cast hm) (Nat.ceil_pos.mpr (by positivity))
  have hp : (0:ℝ)< H := by exact_mod_cast h1
  refine ⟨h1,min_le_left _ _,?_⟩
  have h2 : A*(D/H) ≤ 10^14 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    unfold H cutoff
    rw [Nat.cast_min]
    rcases le_total (M:ℝ) ⌈ω*t*B*width M Z t ω⌉₊ with h|h
    · rw [min_eq_left h]
      exact mul_le_mul s.pay hd' hd.le (by norm_num)
    rw [min_eq_right h]
    exact (Nat.le_ceil (A*D)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h3 : (H:ℝ) ≤ A*D+1 := by
    refine le_trans (Nat.cast_le.mpr (min_le_right M ⌈A*D⌉₊)) ?_
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have h4 : A*(t*(H:ℝ)^2) ≤ 10^55 := by
    have hc : (H:ℝ)^2 ≤ 2*(A*D)^2+2 := by
      nlinarith only [pow_le_pow_left₀ hp.le h3 2,sq_nonneg (A*D-1)]
    have hf : A*t ≤ 10^14 := (mul_le_of_le_one_right ha.le s.short).trans s.pay
    have he : A*t*(A*D)^2 ≤ 10^54 := by unfold A D;convert s.pay2 using 1;ring
    linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg ha.le ht.le),hf,he]
  change A*(D/H+t*(H:ℝ)^2+M*thick M Z t ω+1) ≤ _
  have hp : A≤ 10^14 := s.pay
  have hq : A*(M*thick M Z t ω)≤ 10^40 := s.charge
  linarith only [h2,h4,hp,hq]

def quoteArc (M : ℕ) (Z B t ω : ℝ) (S : Ray) :=
  bill M (cutoff M Z B t ω) S t (thick M Z t ω) (width M Z t ω)

theorem paid_total {M : ℕ} {Z B t ω : ℝ} (s : Span M Z B t ω) :
    ω*t*B * (∑ S ∈ wall M,quoteArc M Z B t ω S) ≤
      10^102*(M:ℝ)^2*(1+Real.log M)^2 := by
  obtain ⟨h1,h2,h3⟩ := selected s
  have hz := s.resolution
  have hb := s.gain
  have ht := s.rad
  have hw := s.pct
  have hτ : 0≤ thick M Z t ω := by unfold thick;positivity
  have hD : 0≤ width M Z t ω := zero_le_one.trans s.width_unit
  unfold quoteArc
  refine le_trans (mul_le_mul_of_nonneg_left (total ht hτ hD h1 h2) (by positivity)) ?_
  have h := mul_le_mul_of_nonneg_right h3 (show 0≤ 10^46*(M:ℝ)^2*(1+Real.log M)^2 by positivity)
  linarith only [h]

end Bow
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
