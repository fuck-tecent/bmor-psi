import Mathlib
import Conjectures.Erdos.P132.Core
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

section

namespace Erdos132

def angularThreshold (H D k : ℕ) :=
  let s := 16*k*H+1
  16*k + 8*k*D^2*H^2*s^2

def blockTableThreshold (K D M : ℕ) :=
  angularThreshold ((2*K)*((2*K*D)^2)^3) D (M^4)

end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

def table (R T : ℝ) (z : Circle) : ℝ := R^2 + T^2 - 2*R*T*(z : ℂ).re
def palette (R : ℕ → ℝ) (z : ℕ → Circle) (A B : Finset ℕ) : Finset ℝ :=
  (A ×ˢ B).image fun p => table (R p.1) (R p.2) (z p.1 / z p.2)
def block (w i : ℕ) := Ico (i*w) ((i+1)*w)
def pad (L w i : ℕ) := (range L).filter fun p => p/w ≤ i+1 ∧ i ≤ p/w+1
def changes (R : ℕ → ℝ) (L : ℕ) :=
  (range L).filter fun i => i+1 < L ∧ R i ≠ R (i+1)

structure EarlierSections where

  (n L m s density K E M D r B H₀ : ℕ)

  R : ℕ → ℝ

  z : ℕ → Circle

  positive : 0 < n ∧ 0 < density ∧ 0 < s ∧ 0 < K ∧ 0 < M

  constants : 10^6*density ≤ K ∧ E = 100*K ∧ 8*K*(2*E) < M ∧
    2*E ≤ D ∧ 4*M ≤ D ∧ 2*((2*K*D)^2)^2 ≤ r

  scaleRoom : 100*B*M^4 < H₀ ∧ 100*H₀*density < s

  rankCount : 2*m ≤ n

  chain : n ≤ density*L ∧ (changes R L).card*(2*s) ≤ n

  points : (∀ i < L, 0 < R i) ∧ Set.InjOn (fun i => (R i,z i)) (range L : Finset ℕ)

  occupancy : ∀ a : ℝ, 4000000*(2*E)*density*((range L).filter (R · = a)).card ≤ n

  weight : ℕ × ℕ → ℕ

  variation : ∑ p ∈ range L ×ˢ range L, weight p ≤ 4*L*m

  corner : ∀ w i j, 0 < w → 0 < i → 0 < j → (i+2)*w ≤ L → (j+2)*w ≤ L →
    (i+3 ≤ j ∨ j+3 ≤ i) →
    w*((palette R z (block w i) (block w j)).card-1) ≤
      ∑ p ∈ pad L w i ×ˢ pad L w j, weight p
  phaseScale : blockTableThreshold K D M ≤ H₀

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem sum_cap {α : Type*} (S : Finset α) (f : α → ℕ) (c : ℕ)
    (h : ∀ i ∈ S, f i ≤ c) : ∑ i ∈ S, f i ≤ S.card*c := by
  simpa using sum_le_sum h

theorem sum_floor {α : Type*} (S : Finset α) (f : α → ℕ) (c : ℕ)
    (h : ∀ i ∈ S, c ≤ f i) : S.card*c ≤ ∑ i ∈ S, f i := by
  simpa using sum_le_sum h

theorem weighted_cover {α β : Type*} (F : Finset α) (B : Finset β)
    (tiles : α → Finset β) (cost : β → ℕ) (k : ℕ) (cover : ∀ f ∈ F, tiles f ⊆ B)
    (overlap : ∀ z ∈ B, (F.filter (fun f => z ∈ tiles f)).card ≤ k) :
    (∑ f ∈ F, ∑ z ∈ tiles f, cost z) ≤ k*∑ z ∈ B, cost z := by
  have row (f) (hf : f ∈ F) :
      (∑ z ∈ tiles f, cost z) = ∑ z ∈ B, if z ∈ tiles f then cost z else 0 := by
    rw [← sum_filter]
    congr 1
    ext z
    simp only [mem_filter]
    exact ⟨fun hz => ⟨cover f hf hz,hz⟩,And.right⟩
  calc _ = ∑ f ∈ F, ∑ z ∈ B, if z ∈ tiles f then cost z else 0 := sum_congr rfl row
       _ = ∑ z ∈ B, ∑ f ∈ F, if z ∈ tiles f then cost z else 0 := sum_comm
       _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro z hz
        simpa only [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] using
          (Nat.mul_le_mul_right (cost z) (overlap z hz))

theorem fiber_bound {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (k : ℕ)
    (bound : ∀ v ∈ S.image f, (S.filter (f · = v)).card ≤ k) :
    S.card ≤ (S.image f).card*k :=
  (card_eq_sum_card_image f S).le.trans (sum_cap _ _ _ bound)

theorem overlap_in {α β : Type*} [DecidableEq β] (I : Finset α) (T : α → Finset β)
    (V : Finset β) (B : ℕ) (sub : ∀ i ∈ I, T i ⊆ V)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (T i ∩ T j).card ≤ B) :
    ∑ i ∈ I, (T i).card ≤ V.card + I.card^2*B := by
  classical
  suffices h : ∑ i ∈ I, (T i).card ≤ (I.biUnion T).card + I.card^2*B by
    exact h.trans (Nat.add_le_add_right (card_le_card (biUnion_subset.mpr sub)) _)
  clear sub
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a S fresh ih =>
    have mem {i : α} (hi : i ∈ S) : i ∈ insert a S := Finset.mem_insert.mpr (Or.inr hi)
    have old := ih (fun i hi j hj => sep i (mem hi) j (mem hj))
    let joint (i : α) := T a ∩ T i
    have cap : (T a ∩ S.biUnion T).card ≤ S.card*B := by
      apply le_trans _ (sum_cap S (fun i => (joint i).card) B (fun i hi =>
        sep _ (mem_insert_self ..) _ (mem hi) (fun eq => fresh (eq ▸ hi))))
      apply le_trans _ card_biUnion_le
      apply card_le_card
      intro z hz
      obtain ⟨left,inside⟩ := mem_inter.mp hz
      obtain ⟨i,hi,right⟩ := mem_biUnion.mp inside
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨left,right⟩⟩
    have inclusion := card_union_add_card_inter (T a) (S.biUnion T)
    rw [sum_insert fresh,biUnion_insert,card_insert_of_notMem fresh]
    nlinarith only [old,cap,inclusion,Nat.zero_le (S.card*B),Nat.zero_le B]

theorem overlap_sum {α β : Type*} [DecidableEq β] (I : Finset α) (T : α → Finset β)
    (B : ℕ) (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (T i ∩ T j).card ≤ B) :
    ∑ i ∈ I, (T i).card ≤ (I.biUnion T).card + I.card^2*B :=
  overlap_in I T _ B (fun i hi _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩) sep

@[simp] theorem card_block (w i : ℕ) : (block w i).card = w := by
  simp [block,Nat.add_mul]

theorem block_in {w i L : ℕ} (h : (i+1)*w ≤ L) : block w i ⊆ range L :=
  fun _ hx => mem_range.mpr ((mem_Ico.mp hx).2.trans_le h)

theorem member_block {w i j : ℕ} (hw : 0 < w) : j ∈ block w i ↔ j/w=i := by
  constructor
  · intro h; exact Nat.div_eq_of_lt_le (mem_Ico.mp h).1 (mem_Ico.mp h).2
  · rintro rfl
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)⟩

theorem palette_mono (H : EarlierSections) {A A' B B' : Finset ℕ} (ha : A ⊆ A') (hb : B ⊆ B') :
    palette H.R H.z A B ⊆ palette H.R H.z A' B' :=
  image_subset_image (Finset.product_subset_product ha hb)

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

def lengths (A B : Finset ℂ) := (A ×ˢ B).image fun p => dist p.1 p.2
def distances (X : Finset ℂ) := (lengths X X).erase 0
def pairLength : Sym2 ℂ → ℝ := Sym2.lift ⟨dist,dist_comm⟩
def mult (X : Finset ℂ) (d : ℝ) := (X.sym2.filter (pairLength · = d)).card
def layer (X : Finset ℂ) := X.filter fun p => p ∈ (convexHull ℝ (X : Set ℂ)).extremePoints ℝ

end
end Erdos132
namespace Erdos132
noncomputable section

def Motion := Circle × ℂ
namespace Motion
abbrev rot (g : Motion) : Circle := Prod.fst g
abbrev shift (g : Motion) : ℂ := Prod.snd g
instance : DecidableEq Motion := Classical.decEq _

theorem ext' {f g : Motion} (r : f.rot = g.rot) (s : f.shift = g.shift) : f=g :=
  Prod.ext r s

def act (f : Motion) (z : ℂ) : ℂ := (f.rot:ℂ)*z + f.shift

theorem eq_of_action {f g : Motion} (same : ∀ z, f.act z = g.act z) : f = g := by
  have origin : f.shift=g.shift := by simpa [act] using same 0
  apply ext' _ origin
  apply Subtype.ext
  simpa [act,origin] using same 1

instance : One Motion := ⟨((1:Circle),(0:ℂ))⟩
instance : Mul Motion := ⟨fun f g => (f.rot*g.rot,(f.rot:ℂ)*g.shift+f.shift)⟩
instance : Inv Motion := ⟨fun f => (f.rot⁻¹,-((f.rot⁻¹ : Circle):ℂ)*f.shift)⟩

@[simp] theorem rot_one : (1:Motion).rot=1 := rfl
@[simp] theorem shift_one : (1:Motion).shift=0 := rfl
@[simp] theorem rot_mul (f g : Motion) : (f*g).rot=f.rot*g.rot := rfl
@[simp] theorem shift_mul (f g : Motion) : (f*g).shift=(f.rot:ℂ)*g.shift+f.shift := rfl
@[simp] theorem rot_inv (f : Motion) : f⁻¹.rot=f.rot⁻¹ := rfl
@[simp] theorem shift_inv (f : Motion) : f⁻¹.shift= -((f.rot:ℂ)⁻¹)*f.shift := rfl

@[simp] theorem act_one (z : ℂ) : act 1 z=z := by simp [act]
@[simp] theorem act_mul (f g : Motion) (z : ℂ) : (f*g).act z=f.act (g.act z) := by
  simp [act,mul_add,mul_assoc,add_assoc]

@[simp] theorem act_inv_act (f : Motion) (z : ℂ) : f⁻¹.act (f.act z)=z := by
  have nz : (f.rot:ℂ) ≠ 0 := Circle.coe_ne_zero _
  simp [act,mul_add,nz]

instance : Group Motion where
  mul_assoc f g h := eq_of_action (fun _ => by simp)
  one_mul f := eq_of_action (fun _ => by simp)
  mul_one f := eq_of_action (fun _ => by simp)
  inv_mul_cancel f := eq_of_action (fun _ => by simp)

@[simp] theorem act_act_inv (f : Motion) (z : ℂ) : f.act (f⁻¹.act z)=z := by
  simpa using act_inv_act f⁻¹ z

@[simp] theorem dist_act (f : Motion) (x y : ℂ) : dist (f.act x) (f.act y)=dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  simp only [act,add_sub_add_right_eq_sub,←mul_sub,norm_mul,Circle.norm_coe,one_mul]

end Motion
end
end Erdos132
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

structure Quad where
  (xx xy yy x y k : ℝ)
deriving DecidableEq
def Quad.atPoint (f : Quad) (p : ℂ) :=
  f.xx*p.re^2 + f.xy*p.re*p.im + f.yy*p.im^2 + f.x*p.re + f.y*p.im + f.k
def Quad.hasLine (f : Quad) : Prop := ∃ o v : ℂ, v ≠ 0 ∧ ∀ t : ℝ, f.atPoint (o+t*v)=0
def Quad.hasCircle (f : Quad) : Prop :=
  ∃ o : ℂ, ∃ R : ℝ, 0 < R ∧ ∀ p : ℂ, dist p o=R → f.atPoint p=0

end
end Erdos132
end

section

namespace RarePlane
open Finset

def det3 (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

theorem chord_unique {T : Finset ℕ} {p : ℕ → ℂ}
    (increasing : StrictMonoOn (fun i => (p i).re) T)
    (turn : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c → 0 < det3 (p a) (p b) (p c))
    {a b c d : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (off : a ≠ b) (equal : p b - p a = p d - p c) : a = c ∧ b = d := by
  have disallow (i j k l : ℕ) (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T)
      (ij : i < j) (ik : i < k) (eq : p j - p i = p l - p k) : False := by
    have x := congrArg Complex.re eq
    have y := congrArg Complex.im eq
    simp only [Complex.sub_re, Complex.sub_im] at x y
    have jl : j < l := (increasing.lt_iff_lt hj hl).mp (by linarith [increasing hi hk ik])
    have kl : k < l := (increasing.lt_iff_lt hk hl).mp (by linarith [increasing hi hj ij])
    have left := turn i hi j hj l hl ij jl
    have right := turn i hi k hk l hl ik kl
    have lx : (p l).re = (p j).re - (p i).re + (p k).re := by linarith
    have ly : (p l).im = (p j).im - (p i).im + (p k).im := by linarith
    simp only [det3, lx, ly] at left right
    linarith only [left, right]
  have forward (i j k l : ℕ) (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T)
      (ij : i < j) (eq : p j - p i = p l - p k) : i = k ∧ j = l := by
    have x := congrArg Complex.re eq
    simp only [Complex.sub_re] at x
    have kl := (increasing.lt_iff_lt hk hl).mp (by linarith [increasing hi hj ij])
    rcases lt_trichotomy i k with lt | rfl | gt
    · exact False.elim (disallow _ _ _ _ hi hj hk hl ij lt eq)
    · exact ⟨rfl, increasing.injOn hj hl (by linarith)⟩
    · exact False.elim (disallow _ _ _ _ hk hl hi hj kl gt eq.symm)
  rcases lt_or_gt_of_ne off with ab | ba
  · exact forward _ _ _ _ ha hb hc hd ab equal
  · have negated : p a - p b = p c - p d := by linear_combination -equal
    exact (forward _ _ _ _ hb ha hd hc ba negated).symm

end RarePlane

namespace Erdos132
noncomputable section

def area (p q r : ℂ) : ℝ :=
  (q.re-p.re)*(r.im-p.im) - (q.im-p.im)*(r.re-p.re)

def euclidSq (p q : ℂ) : ℝ := (p.re-q.re)^2 + (p.im-q.im)^2

theorem euclidSq_eq (p q : ℂ) : euclidSq p q = dist p q ^ 2 := by
  rw [dist_eq_norm,Complex.sq_norm]
  simp only [euclidSq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,sq]

structure Form where
  x : ℝ
  y : ℝ
  k : ℝ

def Form.eval (l : Form) (p : ℂ) : ℝ := l.x*p.re + l.y*p.im + l.k

private def coord (a b c : ℝ) (u v : Form) : Form :=
  ⟨(a*u.x+b*v.x)/c,(a*u.y+b*v.y)/c,(a*u.k+b*v.k)/c⟩

private theorem coord_eval (a b c : ℝ) (u v : Form) (z : ℂ) :
    (coord a b c u v).eval z = (a*u.eval z+b*v.eval z)/c := by
  unfold coord Form.eval
  ring

private def projection (a b d e : ℂ) : Form :=
  ⟨b.re-a.re,b.im-a.im,(a.re^2+a.im^2-b.re^2-b.im^2+e.re^2+e.im^2-d.re^2-d.im^2)/2⟩

private theorem measured {a b d e p q : ℂ} (h : dist p a=dist q d) (j : dist p b=dist q e) :
    (e.re-d.re)*q.re + (e.im-d.im)*q.im = (projection a b d e).eval p := by
  have left : euclidSq p a=euclidSq q d := by rw [euclidSq_eq,euclidSq_eq,h]
  have right : euclidSq p b=euclidSq q e := by rw [euclidSq_eq,euclidSq_eq,j]
  unfold euclidSq at left right
  unfold projection Form.eval
  linear_combination (right-left)/2

theorem triangle_correspondence (a b c d e f : ℂ) (sign : 0 < area a b c*area d e f) :
    ∃ l r : Form, 0 < l.x*r.y-l.y*r.x ∧ ∀ p q, dist p a=dist q d → dist p b=dist q e →
      dist p c=dist q f → (⟨l.eval p,r.eval p⟩:ℂ)=q := by
  let V := projection a b d e
  let W := projection a c d f
  let det := area d e f
  let l := coord (f.im-d.im) (d.im-e.im) det V W
  let r := coord (d.re-f.re) (e.re-d.re) det V W
  have nz : det ≠ 0 := fun eq => by change area d e f = 0 at eq; simp [eq] at sign
  have numerator : (l.x*r.y-l.y*r.x)*det^2 = area a b c * det := by
    dsimp [l,r,coord,V,W,projection]
    field_simp [nz]
    dsimp [det,area,RarePlane.det3]
    ring
  refine ⟨l,r,pos_of_mul_pos_left (numerator.symm ▸ sign) (sq_nonneg det),?_⟩
  intro p q h j k
  have v := measured h j
  have w := measured h k
  apply Complex.ext
  · change (coord _ _ det V W).eval p = q.re
    rw [coord_eval,div_eq_iff nz]
    change (f.im-d.im)*(projection a b d e).eval p + (d.im-e.im)*(projection a c d f).eval p = _
    rw [←v,←w]
    dsimp [det,area,RarePlane.det3]; ring
  · change (coord _ _ det V W).eval p = q.im
    rw [coord_eval,div_eq_iff nz]
    change (d.re-f.re)*(projection a b d e).eval p + (e.re-d.re)*(projection a c d f).eval p = _
    rw [←v,←w]
    dsimp [det,area,RarePlane.det3]; ring

def residual (a b : ℂ) (f g : Form) : Quad :=
  let u := f.k-b.re
  let v := g.k-b.im
  {xx := f.x*f.x + g.x*g.x - 1, xy := (f.x*f.y+g.x*g.y)*2,
   yy := f.y*f.y + g.y*g.y - 1, x := (u*f.x+v*g.x+a.re)*2,
   y := (u*f.y+v*g.y+a.im)*2, k := u*u+v*v-a.re*a.re-a.im*a.im}

theorem eval_residual (a b : ℂ) (f g : Form) (p : ℂ) :
    (residual a b f g).atPoint p=euclidSq ⟨f.eval p,g.eval p⟩ b-euclidSq p a := by
  dsimp [residual,Quad.atPoint,euclidSq,Form.eval]
  ring

private theorem direct_frame (f g : Form) (orient : 0 < f.x*g.y-f.y*g.x)
    (u : f.x^2+g.x^2=1) (v : f.y^2+g.y^2=1) (perp : f.x*f.y+g.x*g.y=0) :
    ∃ m : Motion, ∀ p, m.act p = (⟨f.eval p,g.eval p⟩:ℂ) := by
  have det : (f.x*g.y-f.y*g.x)^2=1 := by
    linear_combination (f.y^2+g.y^2)*u + v - (f.x*f.y+g.x*g.y)*perp
  have unit : f.x*g.y-f.y*g.x=1 := by nlinarith only [det,orient]
  have x : f.x=g.y := by nlinarith only [u,v,unit,sq_nonneg (f.x-g.y),sq_nonneg (f.y+g.x)]
  have y : f.y= -g.x := by nlinarith only [u,v,unit,sq_nonneg (f.x-g.y),sq_nonneg (f.y+g.x)]
  let z : ℂ := ⟨f.x,g.x⟩
  have norm : ‖z‖=1 := by
    have sqnorm := Complex.sq_norm z
    simp only [Complex.normSq_apply,z] at sqnorm
    nlinarith only [sqnorm,u,norm_nonneg z]
  let c : Circle := ⟨z,by change dist z 0 = 1; simpa only [dist_zero_right] using norm⟩
  refine ⟨⟨c,⟨f.k,g.k⟩⟩,?_⟩
  intro p
  apply Complex.ext
  · change f.x*p.re - g.x*p.im + f.k = f.x*p.re + f.y*p.im + f.k
    rw [y]; ring
  · change f.x*p.im + g.x*p.re + g.k = g.x*p.re + g.y*p.im + g.k
    rw [←x]; ring

def constantOne : Quad := {xx:=0,xy:=0,yy:=0,x:=0,y:=0,k:=1}
theorem constantOne_nonzero : ∃ z, constantOne.atPoint z≠0 :=
  ⟨0,by simp [constantOne,Quad.atPoint]⟩

theorem three_matches (a b c d e f : ℂ) (sign : 0 < area a b c*area d e f) :
    ∃ Z : Quad, (∃ x, Z.atPoint x≠0) ∧ ∃ m : Motion, ∀ p q, dist p a=dist q d →
      dist p b=dist q e → dist p c=dist q f → Z.atPoint p=0 ∨ m.act p=q := by
  classical
  obtain ⟨l,r,orient,transform⟩ := triangle_correspondence _ _ _ _ _ _ sign
  let Q := residual a d l r
  by_cases nonzero : ∃ x, Q.atPoint x ≠ 0
  · refine ⟨Q,nonzero,1,?_⟩
    intro p q h j k
    left
    rw [show Q.atPoint p = _ from eval_residual a d l r p,transform _ _ h j k,euclidSq_eq,euclidSq_eq,h,sub_self]
  · push_neg at nonzero
    have axis (x y : ℝ) := nonzero (⟨x,y⟩ : ℂ)
    dsimp only [Q,residual,Quad.atPoint] at axis
    have u : l.x^2+r.x^2=1 := by linear_combination (axis 1 0 + axis (-1) 0)/2 - axis 0 0
    have v : l.y^2+r.y^2=1 := by linear_combination (axis 0 1 + axis 0 (-1))/2 - axis 0 0
    have perp : l.x*l.y+r.x*r.y=0 := by linear_combination (axis 1 1 + axis 0 0 - axis 1 0 - axis 0 1)/2
    obtain ⟨m,act⟩ := direct_frame l r orient u v perp
    exact ⟨constantOne,constantOne_nonzero,m,fun p q h j k => Or.inr ((act p).trans (transform _ _ h j k))⟩

end
end Erdos132
end

section

namespace Erdos132
noncomputable section
open Classical

def affinePoint (l r : Form) (p : ℂ) : ℂ := ⟨l.eval p,r.eval p⟩

def Quad.affinePull (f : Quad) (l r : Form) : Quad :=
  ⟨f.xx*l.x^2+f.xy*l.x*r.x+f.yy*r.x^2,
   2*f.xx*l.x*l.y+f.xy*(l.x*r.y+l.y*r.x)+2*f.yy*r.x*r.y,
   f.xx*l.y^2+f.xy*l.y*r.y+f.yy*r.y^2,
   2*f.xx*l.x*l.k+f.xy*(l.x*r.k+l.k*r.x)+2*f.yy*r.x*r.k+f.x*l.x+f.y*r.x,
   2*f.xx*l.y*l.k+f.xy*(l.y*r.k+l.k*r.y)+2*f.yy*r.y*r.k+f.x*l.y+f.y*r.y,
   f.atPoint ⟨l.k,r.k⟩⟩

theorem Quad.affinePull_eval (f : Quad) (l r : Form) (p : ℂ) :
    (f.affinePull l r).atPoint p=f.atPoint (affinePoint l r p) := by
  dsimp [Quad.affinePull,Quad.atPoint,affinePoint,Form.eval]; ring

def Quad.discriminant (f : Quad) : ℝ :=
  4*f.xx*f.yy*f.k+f.xy*f.x*f.y-f.xx*f.y^2-f.yy*f.x^2-f.k*f.xy^2

set_option maxHeartbeats 1500000 in
theorem Quad.discriminant_pull (f : Quad) (l r : Form) :
    (f.affinePull l r).discriminant=(l.x*r.y-l.y*r.x)^2*f.discriminant := by
  dsimp [Quad.discriminant,Quad.affinePull,Quad.atPoint]; ring

theorem Quad.coeff_proportional (f g : Quad) (μ : ℝ) (h : ∀ p, g.atPoint p=μ*f.atPoint p) :
    g.xx=μ*f.xx ∧ g.xy=μ*f.xy ∧ g.yy=μ*f.yy ∧ g.x=μ*f.x ∧ g.y=μ*f.y ∧ g.k=μ*f.k := by
  have h₀ := h 0; have h₁ := h 1; have h₂ := h (-1)
  have h₃ := h Complex.I; have h₄ := h (-Complex.I); have h₅ := h (1+Complex.I)
  simp [Quad.atPoint] at h₀ h₁ h₂ h₃ h₄ h₅
  constructor <;> repeat' apply And.intro
  all_goals linarith

theorem Quad.discriminant_multiplier (f : Quad) (l r : Form) {μ : ℝ}
    (nz : f.discriminant≠0) (h : ∀ p, f.atPoint (affinePoint l r p)=μ*f.atPoint p) :
    (l.x*r.y-l.y*r.x)^2=μ^3 := by
  have eq := f.coeff_proportional (f.affinePull l r) μ (fun p => (f.affinePull_eval l r p).trans (h p))
  apply mul_right_cancel₀ nz
  rw [← f.discriminant_pull,Quad.discriminant,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2]
  dsimp [Quad.discriminant]; ring

theorem Quad.discriminant_ne_of_three (f : Quad) (p q u : ℂ)
    (pq : p≠q) (pu : p≠u) (qu : q≠u) (hp : f.atPoint p=0)
    (hq : f.atPoint q=0) (hu : f.atPoint u=0) (noLine : ¬f.hasLine) : f.discriminant≠0 := by
  let l : Form := ⟨q.re-p.re,u.re-p.re,p.re⟩
  let r : Form := ⟨q.im-p.im,u.im-p.im,p.im⟩
  let g := f.affinePull l r
  have aff (s t : ℝ) : affinePoint l r ⟨s,t⟩=p+s*(q-p)+t*(u-p) := by
    apply Complex.ext <;> simp [affinePoint,Form.eval,l,r,Complex.mul_re,Complex.mul_im] <;> ring
  have val (s t : ℝ) : g.atPoint ⟨s,t⟩=f.atPoint (p+s*(q-p)+t*(u-p)) :=
    (f.affinePull_eval l r _).trans (congrArg f.atPoint (aff s t))
  have g₀ := val 0 0
  have g₁ := val 1 0
  have g₂ := val 0 1
  simp [Quad.atPoint] at g₀ g₁ g₂ hp hq hu
  have k0 : g.k=0 := by simpa [Quad.atPoint] using g₀.trans hp
  have gx : g.x= -g.xx := by linarith only [g₁,hq,k0]
  have gy : g.y= -g.yy := by linarith only [g₂,hu,k0]
  have xx : g.xx≠0 := by
    intro bad
    apply noLine
    refine ⟨p,q-p,sub_ne_zero.mpr pq.symm,fun t => ?_⟩
    have eq := val t 0
    simpa [Quad.atPoint,k0,gx,bad] using eq.symm
  have yy : g.yy≠0 := by
    intro bad
    apply noLine
    refine ⟨p,u-p,sub_ne_zero.mpr pu.symm,fun t => ?_⟩
    have eq := val 0 t
    simpa [Quad.atPoint,k0,gy,bad] using eq.symm
  have diag : g.xy-g.xx-g.yy≠0 := by
    intro bad
    apply noLine
    refine ⟨q,u-q,sub_ne_zero.mpr qu.symm,fun t => ?_⟩
    have eq := val (1-t) t
    rw [show p+((1-t:ℝ):ℂ)*(q-p)+(t:ℂ)*(u-p)=q+(t:ℂ)*(u-q) by push_cast; ring] at eq
    rw [←eq]
    dsimp [Quad.atPoint]; rw [k0,gx,gy]
    linear_combination ((1-t)*t)*bad
  intro bad
  have prod := f.discriminant_pull l r
  change g.discriminant=_ at prod
  rw [bad,mul_zero,Quad.discriminant,k0,gx,gy] at prod
  exact (mul_ne_zero (mul_ne_zero xx yy) diag) (by linear_combination prod)

end
end Erdos132
end

section

namespace Erdos132

theorem conic_linear_part {a b c x y z w μ v : ℝ}
    (nonzero : a≠0 ∨ b≠0 ∨ c≠0) (nonscalar : a≠c ∨ b≠0)
    (orient : 0 < x*w-y*z) (cube : (x*w-y*z)^2=μ^3)
    (s₁ : x^2+z^2=1+v*a) (s₂ : x*y+z*w=v*b) (s₃ : y^2+w^2=1+v*c)
    (p₁ : a*x^2+2*b*x*z+c*z^2=μ*a)
    (p₂ : a*x*y+b*(x*w+y*z)+c*z*w=μ*b)
    (p₃ : a*y^2+2*b*y*w+c*w^2=μ*c) :
    (x=1 ∧ y=0 ∧ z=0 ∧ w=1) ∨ (x= -1 ∧ y=0 ∧ z=0 ∧ w= -1) := by
  let Δ := a*c-b^2
  let tr := a+c
  let h := x*w-y*z
  have hp : 0 < h := orient
  have muPos : 0 < μ := by
    by_contra! neg
    have n : μ^3 ≤ 0 := by simpa only [pow_succ] using mul_nonpos_of_nonneg_of_nonpos (sq_nonneg μ) neg
    nlinarith only [cube,n,sq_pos_of_pos orient]
  have detS : h^2=1+v*tr+v^2*Δ := by
    calc h^2 = (x^2+z^2)*(y^2+w^2)-(x*y+z*w)^2 := by dsimp [h]; ring
         _ = _ := by rw [s₁,s₂,s₃]; dsimp [tr,Δ]; ring
  have detP : h^2*Δ=μ^2*Δ := by
    calc h^2*Δ = (a*x^2+2*b*x*z+c*z^2)*(a*y^2+2*b*y*w+c*w^2)-
            (a*x*y+b*(x*w+y*z)+c*z*w)^2 := by dsimp [h,Δ]; ring
         _ = _ := by rw [p₁,p₂,p₃]; dsimp [Δ]; ring
  have traceP : h^2*tr=μ*(tr+2*v*Δ) := by
    calc h^2*tr = (x^2+z^2)*(a*y^2+2*b*y*w+c*w^2)+
            (y^2+w^2)*(a*x^2+2*b*x*z+c*z^2)-2*(x*y+z*w)*(a*x*y+b*(x*w+y*z)+c*z*w) := by
            dsimp [h,tr]; ring
         _ = _ := by rw [s₁,s₂,s₃,p₁,p₂,p₃]; dsimp [tr,Δ]; ring
  change h^2=μ^3 at cube
  have params : μ=1 ∧ v=0 := by
    by_cases flat : Δ=0
    · have tn : tr≠0 := by
        intro eq
        change a+c=0 at eq
        change a*c-b^2=0 at flat
        have az : a=0 := by nlinarith only [flat,congrArg (a*·) eq,sq_nonneg b,sq_nonneg a]
        have bz : b=0 := by rw [az] at flat; nlinarith only [flat,sq_nonneg b]
        rcases nonzero with hn|hn|hn <;> simp_all [tr]
      rw [flat,mul_zero,add_zero] at traceP
      have comp : h^2=μ := mul_right_cancel₀ tn traceP
      have one : μ=1 := by
        have factor : μ*(μ+1)*(μ-1)=0 := by linear_combination comp-cube
        exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (mul_ne_zero muPos.ne' (by linarith)))
      refine ⟨one,?_⟩
      rw [one] at comp
      rw [comp,flat,mul_zero,add_zero] at detS
      exact (mul_eq_zero.mp (by linarith only [detS] : v*tr=0)).resolve_right tn
    · have comp := mul_right_cancel₀ flat detP
      have one : μ=1 := by
        have factor : μ^2*(μ-1)=0 := by linear_combination comp-cube
        exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (pow_ne_zero _ muPos.ne'))
      refine ⟨one,?_⟩
      rw [one] at comp traceP
      simp only [one_pow] at comp
      rw [comp] at traceP
      have zero : v*Δ=0 := by linarith only [traceP]
      exact (mul_eq_zero.mp zero).resolve_right flat
  obtain ⟨rfl,rfl⟩ := params
  norm_num at cube s₁ s₂ s₃ p₁ p₂ p₃
  have hd : h=1 := cube.resolve_right (by linarith only [hp])
  change x*w-y*z=1 at hd
  have sq : (y+z)^2+(w-x)^2=0 := by linear_combination s₁+s₃-2*hd
  have hxw : w=x := by nlinarith only [sq,sq_nonneg (y+z),sq_nonneg (w-x)]
  have hyz : y= -z := by nlinarith only [sq,sq_nonneg (w-x),sq_nonneg (y+z)]
  subst w y
  have bz : 2*b*z=0 := by linear_combination x*p₁-z*p₂-(a*x+b*z)*s₁
  have ac : (c-a)*z=0 := by linear_combination z*p₁+x*p₂-(c*z+b*x)*s₁
  have zz : z=0 := by
    by_contra zn
    have hh := (mul_eq_zero.mp bz).resolve_right zn
    have eq := (mul_eq_zero.mp ac).resolve_right zn
    rcases nonscalar with na|nb
    · exact na (by linarith only [eq])
    · exact nb (by linarith only [hh])
  subst z
  simp at s₁ ⊢
  exact s₁

end Erdos132
end

section

namespace Erdos132
noncomputable section
open Finset
open Classical

private abbrev Coefficients := Fin 6 → ℝ

private def conicEval (z : ℂ) : Coefficients →ₗ[ℝ] ℝ where
  toFun c := c 0*z.re^2+c 1*z.re*z.im+c 2*z.im^2+c 3*z.re+c 4*z.im+c 5
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' r a := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private def line (a b : ℂ) : Form :=
  ⟨a.im-b.im,b.re-a.re,b.im*a.re-b.re*a.im⟩

private def twoLines (f g : Form) : Coefficients :=
  ![f.x*g.x,f.x*g.y+f.y*g.x,f.y*g.y,f.x*g.k+f.k*g.x,f.y*g.k+f.k*g.y,f.k*g.k]

private theorem evaluate_lines (a b c d z : ℂ) :
    conicEval z (twoLines (line a b) (line c d)) = area a b z * area c d z := by
  simp [conicEval,twoLines,line,area]; ring

private theorem interpolate_five (p : Fin 5 → ℂ)
    (general : ∀ i j k, i≠j → j≠k → i≠k → area (p i) (p j) (p k) ≠ 0) (i : Fin 5) :
    ∃ q : Coefficients, ∀ j : Fin 5, conicEval (p j) q = if j=i then 1 else 0 := by
  let e := Equiv.swap (0 : Fin 5) i
  let q := twoLines (line (p (e 1)) (p (e 2))) (line (p (e 3)) (p (e 4)))
  have ei : e 0 = i := Equiv.swap_apply_left _ _
  have nonzero : conicEval (p i) q ≠ 0 := by
    rw [←ei]
    exact (evaluate_lines ..).trans_ne (mul_ne_zero
      (general _ _ _ (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)))
      (general _ _ _ (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))))
  have other (j : Fin 5) (diff : j ≠ i) : conicEval (p j) q=0 := by
    obtain ⟨k,rfl⟩ := e.surjective j
    dsimp only [q]
    rw [evaluate_lines]
    fin_cases k <;> first | exact (diff ei).elim | simp [area,mul_comm]
  refine ⟨(conicEval (p i) q)⁻¹ • q,?_⟩
  intro j
  by_cases same : j=i
  · subst j; simp [nonzero]
  · simp [same,other j same]

theorem quadratics_proportional_on_five (p : Fin 5 → ℂ)
    (general : ∀ i j k, i≠j → j≠k → i≠k → area (p i) (p j) (p k) ≠ 0)
    (f g : Quad) (nz : ∃ z, f.atPoint z≠0)
    (hf : ∀ i, f.atPoint (p i)=0) (hg : ∀ i, g.atPoint (p i)=0) :
    ∃ r : ℝ, ∀ z, g.atPoint z = r*f.atPoint z := by
  let E := LinearMap.pi (fun i => conicEval (p i))
  choose q hq using interpolate_five p general
  have onto : Function.Surjective E := by
    intro y
    refine ⟨∑ i, y i • q i,?_⟩
    ext j
    change conicEval (p j) (∑ i, y i • q i) = y j
    simp [map_sum,hq]
  have dim := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto] at dim
  have one : Module.finrank ℝ E.ker = 1 := by
    have hd : 5 + Module.finrank ℝ E.ker = 6 := by
      simpa only [finrank_top,Module.finrank_fin_fun] using dim
    omega
  let coeff (t : Quad) : Coefficients := ![t.xx,t.xy,t.yy,t.x,t.y,t.k]
  have eval (t : Quad) (z : ℂ) : conicEval z (coeff t) = t.atPoint z := by
    simp [conicEval,coeff,Quad.atPoint]
  have inKer (t : Quad) (h : ∀ i, t.atPoint (p i)=0) : coeff t ∈ E.ker :=
    LinearMap.mem_ker.mpr (funext (fun i => (eval t _).trans (h i)))
  let F : E.ker := ⟨coeff f,inKer f hf⟩
  let G : E.ker := ⟨coeff g,inKer g hg⟩
  have nonzero : F ≠ 0 := by
    intro h
    obtain ⟨z,hz⟩ := nz
    have hz' : coeff f = 0 := congrArg Subtype.val h
    exact hz (by rw [←eval,hz',map_zero])
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' F nonzero).mp one G
  have hvec : r • coeff f = coeff g := congrArg Subtype.val hr
  exact ⟨r,fun z => by rw [←eval,←hvec,map_smul,smul_eq_mul,eval]⟩

end
end Erdos132
end

section

namespace Erdos132
noncomputable section
open Classical

theorem Quad.nonscalar_of_two (f : Quad) (p q : ℂ) (pq : p≠q) (hp : f.atPoint p=0)
    (hq : f.atPoint q=0) (det : f.discriminant≠0) (noCircle : ¬f.hasCircle) :
    f.xx≠f.yy ∨ f.xy/2≠0 := by
  by_contra! eq
  have xy : f.xy=0 := by linarith only [eq.2]
  have xx : f.xx≠0 := by
    intro z
    exact det (by simp [Quad.discriminant,xy,←eq.1,z])
  let o : ℂ := ⟨-f.x/(2*f.xx),-f.y/(2*f.xx)⟩
  obtain ⟨s,ns,zero⟩ : ∃ s : ℂ, s≠o ∧ f.atPoint s=0 := by
    by_cases n : p=o
    · exact ⟨q,fun h => pq (n.trans h.symm),hq⟩
    · exact ⟨p,n,hp⟩
  apply noCircle
  refine ⟨o,dist s o,dist_pos.mpr ns,?_⟩
  intro z same
  have h : euclidSq z o=euclidSq s o := by rw [euclidSq_eq,euclidSq_eq,same]
  have form : f.atPoint z-f.atPoint s=f.xx*(euclidSq z o-euclidSq s o) := by
    dsimp [Quad.atPoint,euclidSq,o]; rw [xy,←eq.1]
    field_simp [xx]; ring
  rw [h,sub_self,mul_zero,zero,sub_zero] at form
  exact form

private theorem identity_shift {f : Quad} {t p : ℂ} (noLine : ¬f.hasLine) (zero : f.atPoint p=0)
    (sh : ∀ z, f.atPoint (z+t)=f.atPoint z) : t=0 := by
  by_contra nt
  apply noLine
  refine ⟨p,t,nt,fun s => ?_⟩
  have h₁ := (sh p).trans zero
  have h₂ := (sh (p+t)).trans h₁
  dsimp [Quad.atPoint] at zero h₁ h₂ ⊢
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero] at *
  linear_combination (1-s)*(2-s)/2*zero+s*(2-s)*h₁+s*(s-1)/2*h₂

theorem conic_affine_rigidity (f : Quad) (p : Fin 5 → ℂ) (l r : Form) (a d : ℂ)
    (general : ∀ i j k, i≠j → j≠k → i≠k → area (p i) (p j) (p k)≠0)
    (nz : ∃ z, f.atPoint z≠0)
    (noLine : ¬f.hasLine) (noCircle : ¬f.hasCircle)
    (onF : ∀ i, f.atPoint (p i)=0) (onImage : ∀ i, f.atPoint (affinePoint l r (p i))=0)
    (orient : 0 < l.x*r.y-l.y*r.x)
    (pins : ∀ i, dist (p i) a=dist (affinePoint l r (p i)) d) :
    (∀ z, affinePoint l r z=z) ∨ ∃ t, ∀ z, affinePoint l r z=t-z := by
  obtain ⟨μ,scale⟩ := quadratics_proportional_on_five p general f (f.affinePull l r) nz onF
    (fun i => (f.affinePull_eval l r _).trans (onImage i))
  have sc (z) : f.atPoint (affinePoint l r z)=μ*f.atPoint z := (f.affinePull_eval l r z).symm.trans (scale z)
  have tri := general 0 1 2 (by decide) (by decide) (by decide)
  have pair : p 0≠p 1 := fun h => tri (by simp [area,h])
  have det := f.discriminant_ne_of_three (p 0) (p 1) (p 2) pair
    (fun h => tri (by simp [area,h])) (fun h => tri (by simp [area,h]; ring)) (onF 0) (onF 1) (onF 2) noLine
  have ns := f.nonscalar_of_two _ _ pair (onF 0) (onF 1) det noCircle
  let G := residual a d l r
  obtain ⟨v,hv⟩ := quadratics_proportional_on_five p general f G nz onF (fun i => by
    change (residual a d l r).atPoint _=0
    rw [eval_residual,euclidSq_eq,euclidSq_eq,pins i]; exact sub_self _)
  have m := f.coeff_proportional (f.affinePull l r) μ scale
  have s := f.coeff_proportional G v hv
  dsimp only [G,residual] at s
  dsimp only [Quad.affinePull] at m
  have nonzero : f.xx≠0 ∨ f.xy/2≠0 ∨ f.yy≠0 := by
    by_contra! h
    have xy : f.xy=0 := by linarith only [h.2.1]
    exact det (by simp [Quad.discriminant,h.1,h.2.2,xy])
  have parts := conic_linear_part (v:=v) nonzero ns orient (f.discriminant_multiplier l r det sc)
    (by linarith only [s.1]) (by linarith only [s.2.1]) (by linarith only [s.2.2.1])
    (by linarith only [m.1]) (by linarith only [m.2.1]) (by linarith only [m.2.2.1])
  let t : ℂ := ⟨l.k,r.k⟩
  rcases parts with ⟨x,y,z,w⟩|⟨x,y,z,w⟩
  · have trans (u : ℂ) : affinePoint l r u=u+t := by
      apply Complex.ext <;> simp [affinePoint,Form.eval,t,x,y,z,w]
    have mu : μ=1 := by
      have h := f.discriminant_multiplier l r det sc
      rw [x,y,z,w] at h
      have fact : (μ-1)*((μ+1/2)^2+3/4)=0 := by linear_combination -h
      exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (by positivity))
    have tz := identity_shift noLine (onF 0) (fun z => by rw [←trans,sc,mu,one_mul])
    exact Or.inl (fun z => by rw [trans,tz,add_zero])
  · exact Or.inr ⟨t,fun u => by apply Complex.ext <;> simp [affinePoint,Form.eval,t,x,y,z,w] <;> ring⟩

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

structure AcuteChain (X : Finset ℂ) where
  ell : ℕ
  P : ℕ → ℂ
  mem : ∀ j < ell, P j ∈ X
  reMono : StrictMonoOn (fun j => (P j).re) (range ell : Finset ℕ)
  imMono : StrictMonoOn (fun j => (P j).im) (range ell : Finset ℕ)
  turn : ∀ i j k, i < j → j < k → k < ell → 0 < area (P i) (P j) (P k)

theorem AcuteChain.injective {X} (H : AcuteChain X) : Set.InjOn H.P (range H.ell : Finset ℕ) := by
  intro i hi j hj eq
  exact H.imMono.injOn hi hj (congrArg Complex.im eq)

theorem AcuteChain.length_le {X} (H : AcuteChain X) : H.ell ≤ X.card := by
  have sub : (range H.ell).image H.P ⊆ X := image_subset_iff.mpr (fun i h => H.mem i (mem_range.mp h))
  simpa only [card_image_of_injOn H.injective,card_range] using card_le_card sub

theorem exposing_of_notMem_hull_erase (Y : Finset ℂ) (p : ℂ)
    (miss : p ∉ convexHull ℝ ((Y.erase p : Finset ℂ) : Set ℂ)) :
    ∃ u v : ℝ, ∀ q ∈ Y, q ≠ p → u*q.re+v*q.im < u*p.re+v*p.im := by
  obtain ⟨g,t,lower,upper⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Y.erase p).finite_toSet.isClosed_convexHull ℝ) miss
  have form (z : ℂ) : g 1*z.re+g Complex.I*z.im=g z := by
    have decomp : z.re • (1:ℂ) + z.im • Complex.I=z := by
      apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
    calc _ = g (z.re • (1:ℂ) + z.im • Complex.I) := by
           rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring
         _ = g z := congrArg g decomp
  refine ⟨g 1,g Complex.I,?_⟩
  intro q hq ne
  rw [form,form]
  exact (lower q (subset_convexHull ℝ _ (mem_erase.mpr ⟨ne,hq⟩))).trans upper

private def supportData (S : Finset ℂ) : Prop :=
  ∀ p ∈ S, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
    ∀ q ∈ S, q≠p → u*q.re-v*q.im < u*p.re-v*p.im

private theorem no_dominance {S : Finset ℂ} (supports : supportData S)
    {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) (ne : p≠q) (hx : p.re ≤ q.re) : p.im < q.im := by
  obtain ⟨u,v,pu,pv,top⟩ := supports p hp
  by_contra! opposite
  exact (not_lt_of_ge (sub_le_sub (mul_le_mul_of_nonneg_left hx pu)
    (mul_le_mul_of_nonneg_left opposite pv))) (top q hq ne.symm)

private theorem arc_from_supports {S X : Finset ℂ} (into : S ⊆ X) (supp : supportData S) :
    ∃ H : AcuteChain X, H.ell=S.card := by
  let height (p : ℂ) := p.re+p.im
  have strict {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) (lt : height p < height q) :
      p.re < q.re ∧ p.im < q.im := by
    have ne : p≠q := fun eq => lt.ne (congrArg height eq)
    have left : p.re < q.re := by
      by_contra! back
      have right := no_dominance supp hq hp ne.symm back
      dsimp only [height] at lt; linarith
    exact ⟨left,no_dominance supp hp hq ne left.le⟩
  have heightInj : Set.InjOn height S := by
    intro p hp q hq eq
    by_contra ne
    rcases le_total p.re q.re with left | right
    · have h := no_dominance supp hp hq ne left
      dsimp only [height] at eq; linarith
    · have h := no_dominance supp hq hp (Ne.symm ne) right
      dsimp only [height] at eq; linarith
  let V := S.image height
  let F := V.orderIsoOfFin (card_image_of_injOn heightInj)
  have pointOf (x : ↥V) : ∃ p ∈ S, height p=x.val := mem_image.mp x.property
  choose atHeight inS atValue using pointOf
  let P (i : ℕ) := if hi : i < S.card then atHeight (F ⟨i,hi⟩) else 0
  have mem (i : ℕ) (hi : i < S.card) : P i ∈ S := by simpa [P,hi] using inS (F ⟨i,hi⟩)
  have ordered {i j : ℕ} (lt : i < j) (bound : j < S.card) : (P i).re < (P j).re ∧ (P i).im < (P j).im := by
    have hi := lt.trans bound
    apply strict (mem _ hi) (mem _ bound)
    simpa only [P,dif_pos hi,dif_pos bound,atValue] using
      (show (F ⟨i,hi⟩).val < (F ⟨j,bound⟩).val from F.strictMono (show (⟨i,hi⟩:Fin S.card)<⟨j,bound⟩ from lt))
  refine ⟨⟨S.card,P,fun i hi => into (mem i hi),?_,?_,?_⟩,rfl⟩
  · exact fun _ _ _ hj lt => (ordered lt (mem_range.mp hj)).1
  · exact fun _ _ _ hj lt => (ordered lt (mem_range.mp hj)).2
  intro i j k ij jk hk
  let a := P i
  let m := P j
  let c := P k
  obtain ⟨u,v,_,nonneg,expose⟩ := supp m (mem _ (jk.trans hk))
  have l : 0 < m.re-a.re := sub_pos.mpr (ordered ij (jk.trans hk)).1
  have r : 0 < c.re-m.re := sub_pos.mpr (ordered jk hk).1
  have h₁ := expose a (mem _ (ij.trans (jk.trans hk))) (fun eq => l.ne' (by rw [eq]; ring))
  have h₂ := expose c (mem _ hk) (fun eq => r.ne' (by rw [eq]; ring))
  have ia := mul_lt_mul_of_pos_right h₁ r
  have ic := mul_lt_mul_of_pos_right h₂ l
  have sign : 0 < v*area a m c := by unfold area; nlinarith only [add_lt_add ia ic]
  exact pos_of_mul_pos_right sign nonneg

private def axisSign (b : Bool) : ℝ := if b then 1 else -1
private theorem unitSign (b : Bool) : axisSign b*axisSign b=1 := by cases b <;> norm_num [axisSign]
private def orientAxes (b : Bool×Bool) (z : ℂ) : ℂ := ⟨axisSign b.1*z.re,axisSign b.2*z.im⟩

theorem chain_of_exposed_subset (X L : Finset ℂ) (subL : L ⊆ X)
    (expose : ∀ p ∈ L, ∃ u v : ℝ, ∀ q ∈ L, q ≠ p →
      u*q.re+v*q.im < u*p.re+v*p.im) :
    ∃ f : ℂ → ℂ, Isometry f ∧ ∃ H : AcuteChain (X.image f), L.card ≤ 4*H.ell := by
  choose! u v maximum using expose
  let dir (p : ℂ) := (decide (0 ≤ u p),decide (v p ≤ 0))
  let bin (b : Bool×Bool) := L.filter (dir · = b)
  obtain ⟨d,_,big⟩ := (univ : Finset (Bool×Bool)).exists_max_image (fun d => (bin d).card) univ_nonempty
  have count : L.card ≤ 4*(bin d).card := by
    have sum := card_eq_sum_card_fiberwise (s:=L) (t:=(univ : Finset (Bool×Bool)))
      (f:=dir) (fun _ _ => mem_univ _)
    exact sum.le.trans (by simpa [bin] using sum_cap univ (fun q => (bin q).card) _ big)
  let f := orientAxes d
  have iso : Isometry f := Isometry.of_dist_eq (by
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [←euclidSq_eq,←euclidSq_eq]
    dsimp only [euclidSq,f,orientAxes]
    linear_combination (x.re-y.re)^2*unitSign d.1 + (x.im-y.im)^2*unitSign d.2)
  have support : supportData ((bin d).image f) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨pL,direction⟩ := mem_filter.mp hp
    have signs : 0 ≤ u p * axisSign d.1 ∧ 0 ≤ -(v p * axisSign d.2) := by
      rw [←direction]
      simp only [dir,axisSign,decide_eq_true_eq]
      constructor <;> split <;> simp_all <;> linarith
    refine ⟨u p*axisSign d.1,-(v p*axisSign d.2),signs.1,signs.2,?_⟩
    intro z hz ne
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    have val (z : ℂ) : (u p*axisSign d.1)*(f z).re - (-(v p*axisSign d.2))*(f z).im =
        u p*z.re + v p*z.im := by
      dsimp only [f,orientAxes]
      linear_combination (u p*z.re)*unitSign d.1 + (v p*z.im)*unitSign d.2
    rw [val,val]
    exact maximum p pL q (mem_filter.mp hq).1 (fun eq => ne (congrArg f eq))
  obtain ⟨H,size⟩ := arc_from_supports (image_subset_image ((filter_subset ..).trans subL)) support
  exact ⟨f,iso,H,by simpa [size,card_image_of_injective _ iso.injective] using count⟩

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

variable {G : Type*} [Group G] [DecidableEq G]

private def starts (A : Finset G) (u : G) := A.filter (fun a => a*u ∈ A)

private theorem starts_inv (A : Finset G) (u : G) :
    (starts A u⁻¹).card = (starts A u).card := by
  apply card_bij' (fun a _ => a*u⁻¹) (fun a _ => a*u)
  · intro a ha
    obtain ⟨h,hu⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hu,by simpa [mul_assoc] using h⟩
  · intro a ha
    obtain ⟨h,hu⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hu,by simpa [mul_assoc] using h⟩
  · intro a _; simp [mul_assoc]
  · intro a _; simp [mul_assoc]

private theorem energy_switch (A : Finset G) : mulEnergy A A⁻¹ ≤ mulEnergy A⁻¹ A := by
  unfold mulEnergy
  apply card_le_card_of_injOn (fun p : (G × G) × G × G => ((p.1.2⁻¹,p.2.2),(p.1.1,p.2.1⁻¹)))
  · rintro ⟨⟨a,b⟩,x,y⟩ hp
    obtain ⟨hm,eq⟩ := mem_filter.mp hp
    simp only [mem_product,mem_inv'] at hm
    refine mem_filter.mpr ⟨?_,?_⟩
    · simp only [mem_product,mem_inv',inv_inv]
      exact ⟨⟨hm.1.2,hm.2.2⟩,hm.1.1,hm.2.1⟩
    change a*x=b*y at eq
    change b⁻¹*a=y*x⁻¹
    calc b⁻¹*a = b⁻¹*(a*x)*x⁻¹ := by group
         _ = y*x⁻¹ := by rw [eq]; group
  · rintro ⟨⟨a,b⟩,x,y⟩ _ ⟨⟨c,d⟩,z,w⟩ _ h
    simpa only [Prod.mk.injEq,inv_inj,and_assoc,and_left_comm,and_comm] using h

private theorem product_fibre (A : Finset G) (u : G) :
    ((A⁻¹ ×ˢ A).filter (fun xy => xy.1*xy.2=u)).card = (starts A u).card := by
  apply card_bij' (fun p _ => p.1⁻¹) (fun a _ => (a⁻¹,a*u))
  · rintro ⟨x,y⟩ hp
    obtain ⟨h,eq⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change x*y=u at eq
    exact mem_filter.mpr ⟨mem_inv'.mp hx,by simpa [←eq] using hy⟩
  · intro a ha
    obtain ⟨h,hu⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨inv_mem_inv h,hu⟩,by simp⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨_,eq⟩ := mem_filter.mp h
    change x*y=u at eq
    simp [←eq]
  · intro a _; simp

private theorem many_popular (A : Finset G) (Q : ℕ) (ne : A.Nonempty)
    (small : (A*A⁻¹).card ≤ Q*A.card) :
    ∃ U : Finset G, U⁻¹=U ∧ A.card ≤ 2*Q*U.card ∧
      ∀ u ∈ U, A.card < 2*Q*(starts A u).card := by
  let S := A⁻¹*A
  let f := fun u => (starts A u).card
  let U := S.filter (fun u => A.card < 2*Q*f u)
  have hmem (u) : u ∈ U ↔ A.card < 2*Q*f u := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    have pos : 0 < f u := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at h; omega
    obtain ⟨a,ha⟩ := card_pos.mp pos
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    simpa using mul_mem_mul (inv_mem_inv ha) hu
  have total : ∑ u ∈ S, f u = A.card^2 := by
    simp only [f,←product_fibre]
    rw [←card_eq_sum_card_fiberwise (fun p (hp : p ∈ A⁻¹ ×ˢ A) =>
      mul_mem_mul (mem_product.mp hp).1 (mem_product.mp hp).2),card_product,card_inv,pow_two]
  have en : mulEnergy A⁻¹ A = ∑ u ∈ S, (f u)^2 := by
    rw [mulEnergy_eq_sum_sq']; simp only [product_fibre,f,S]
  have low := le_card_mul_mul_mulEnergy A A⁻¹
  rw [card_inv] at low
  have l := low.trans (Nat.mul_le_mul small (energy_switch A))
  have cube : A.card^3 ≤ Q * ∑ u ∈ S, (f u)^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=A.card) _ ne.card_pos
    rw [←en]; nlinarith only [l]
  have each (u : G) : 2*Q*(f u)^2 ≤
      (if A.card < 2*Q*f u then 2*Q*A.card^2 else 0) + A.card*f u := by
    by_cases h : A.card < 2*Q*f u
    · rw [if_pos h]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_filter_le ..) 2)).trans
        (Nat.le_add_right _ _)
    · rw [if_neg h,zero_add]
      simpa [pow_two,mul_assoc] using Nat.mul_le_mul_right (f u) (Nat.le_of_not_gt h)
  have upper := sum_le_sum (fun u (_ : u ∈ S) => each u)
  rw [←mul_sum,sum_add_distrib,←sum_filter, sum_const, nsmul_eq_mul,←mul_sum,total] at upper
  change 2*Q*∑ u ∈ S, (f u)^2 ≤ U.card*(2*Q*A.card^2) + A.card*A.card^2 at upper
  refine ⟨U,?_,?_,fun u hu => (hmem u).mp hu⟩
  · ext u
    simp only [mem_inv',hmem,f,starts_inv]
  · apply Nat.le_of_mul_le_mul_right (c:=A.card^2) _ (pow_pos ne.card_pos _)
    nlinarith only [upper,cube]

private theorem insert_popular (A B U : Finset G) (Q : ℕ) (ne : A.Nonempty)
    (small : (A*A⁻¹).card ≤ Q*A.card)
    (pop : ∀ u ∈ U, A.card < 2*Q*(starts A u).card) :
    (B*U*A⁻¹).card ≤ 2*Q^2*(B*A⁻¹).card := by
  let S := B*U*A⁻¹
  have rep (x) (hx : x ∈ S) :
      ∃ b ∈ B, ∃ u ∈ U, ∃ c ∈ A, b*u*c⁻¹=x := by
    obtain ⟨y,hy,z,hz,eq⟩ := mem_mul.mp hx
    obtain ⟨b,hb,u,hu,rfl⟩ := mem_mul.mp hy
    exact ⟨b,hb,u,hu,z⁻¹,mem_inv'.mp hz,by simpa using eq⟩
  choose! b hb u hu c hc eq using rep
  let W := (S ×ˢ A).filter (fun p => p.2*u p.1 ∈ A)
  let split (p : G × G) := (b p.1*p.2⁻¹, p.2*u p.1*(c p.1)⁻¹)
  have product (p : G × G) (hp : p ∈ W) : (split p).1*(split p).2 = p.1 := by
    have hx := (mem_product.mp (mem_filter.mp hp).1).1
    calc _ = b p.1*u p.1*(c p.1)⁻¹ := by dsimp [split]; group
         _ = _ := eq p.1 hx
  have maps : Set.MapsTo split W ((B*A⁻¹) ×ˢ (A*A⁻¹) : Finset _) := by
    intro p hp
    obtain ⟨hm,ha⟩ := mem_filter.mp hp
    obtain ⟨hx,h⟩ := mem_product.mp hm
    exact mem_product.mpr ⟨mul_mem_mul (hb _ hx) (inv_mem_inv h),
      mul_mem_mul ha (inv_mem_inv (hc _ hx))⟩
  have inj : Set.InjOn split (W : Set _) := by
    rintro ⟨x,a⟩ hp ⟨y,d⟩ hq he
    have first := congrArg (fun q : G × G => q.1*q.2) he
    change (split (x,a)).1*(split (x,a)).2 = (split (y,d)).1*(split (y,d)).2 at first
    obtain rfl : x=y := (product _ hp).symm.trans (first.trans (product _ hq))
    have second := congrArg Prod.fst he
    change b x*a⁻¹=b x*d⁻¹ at second
    exact Prod.ext rfl (inv_injective (mul_left_cancel second))
  have cap := card_le_card_of_injOn split maps inj
  rw [card_product] at cap
  have sz : W.card = ∑ x ∈ S, (starts A (u x)).card := by
    simp only [W,starts,card_eq_sum_ones,sum_filter,sum_product]
  have count := sum_le_sum (fun x (hx : x ∈ S) => (pop _ (hu _ hx)).le)
  rw [sum_const,nsmul_eq_mul,←mul_sum,←sz] at count
  have bound := count.trans (Nat.mul_le_mul_left (2*Q)
    (cap.trans (Nat.mul_le_mul_left (B*A⁻¹).card small)))
  apply Nat.le_of_mul_le_mul_right (c:=A.card) _ ne.card_pos
  change S.card*A.card ≤ _
  calc _ ≤ _ := bound
       _ = _ := by ring

theorem popular_products (A : Finset G) (Q : ℕ) (ne : A.Nonempty)
    (_positive : 0 < Q) (small : (A*A⁻¹).card ≤ Q*A.card) :
    ∃ U : Finset G, U⁻¹=U ∧ A.card ≤ 2*Q*U.card ∧
    (∀ u ∈ U, A.card < 2*Q*(A.filter (fun a => a*u ∈ A)).card) ∧
    (∀ j : ℕ, 0 < j → (A*U^j*A⁻¹).card ≤ 2^j*Q^(2*j+1)*A.card) := by
  obtain ⟨U,sym,size,pop⟩ := many_popular A Q ne small
  refine ⟨U,sym,size,pop,?_⟩
  have sizes (j : ℕ) : (A*U^j*A⁻¹).card ≤ 2^j*Q^(2*j+1)*A.card := by
    induction j with
    | zero => simpa using small
    | succ j ih =>
      rw [pow_succ U,←mul_assoc A]
      have h := (insert_popular A (A*U^j) U Q ne small pop).trans
        (Nat.mul_le_mul_left (2*Q^2) ih)
      calc _ ≤ _ := h
           _ = _ := by rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add,pow_succ 2]; ring
  exact fun j _ => sizes j

end
end Erdos132
end

section

namespace Erdos132
open Finset Motion
open scoped Pointwise
noncomputable section
open Classical

private theorem dense_slice {G : Type*} [Group G] [DecidableEq G]
    (A U : Finset G) {c : ℕ} (ne : A.Nonempty)
    (freq : ∀ g ∈ U, A.card ≤ c*(A.filter fun a => a*g ∈ A).card) :
    ∃ a ∈ A, U.card ≤ c*(U.filter fun g => a*g ∈ A).card := by
  let hits (a : G) := U.filter fun g => a*g ∈ A
  obtain ⟨v,hv,maxRow⟩ := A.exists_max_image (fun a => (hits a).card) ne
  have transpose : (∑ g ∈ U, (A.filter fun a => a*g ∈ A).card) =
      ∑ a ∈ A, (hits a).card := by
    simp only [hits,card_eq_sum_ones,sum_filter]
    exact sum_comm
  have total := sum_le_sum freq
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum,transpose] at total
  refine ⟨v,hv,Nat.le_of_mul_le_mul_right (c:=A.card) ?_ ne.card_pos⟩
  calc _ ≤ c * ∑ a ∈ A, (hits a).card := total
       _ ≤ c * (A.card*(hits v).card) := Nat.mul_le_mul_left c (sum_cap A _ _ maxRow)
       _ = _ := by ring

private theorem commutator_growth (U W : Finset Motion) (inverse : U⁻¹=U) (sub : W ⊆ U)
    (unique : Set.InjOn Motion.rot W) {a b : Motion} (ha : a ∈ W) (hb : b ∈ W)
    (ne : a*b ≠ b*a) : W.card^2 ≤ (U^7).card := by
  let t := (a*b)*(b*a)⁻¹
  have invMem {m : Motion} (h : m ∈ W) : m⁻¹ ∈ U := inverse ▸ inv_mem_inv (sub h)
  have linear : t.rot=1 := by simp [t,mul_comm,mul_left_comm,mul_assoc]
  have nz : t.shift≠0 := by
    intro zero
    have id : t=1 := Motion.ext' linear zero
    exact ne (mul_inv_eq_one.mp id)
  have transIn : t ∈ U^4 := by
    have base := mul_mem_mul (mul_mem_mul (sub ha) (sub hb)) (mul_mem_mul (invMem ha) (invMem hb))
    simpa only [t,mul_inv_rev,show (4:ℕ)=2+2 by decide,pow_add,pow_two] using base
  let spin (x : Motion) := x*t*x⁻¹
  have coeff (x : Motion) : (spin x).rot=1 := by simp [spin,linear]
  have vec (x : Motion) : (spin x).shift=(x.rot:ℂ)*t.shift := by simp [spin,linear]
  let code (p : Motion × Motion) := p.2*spin p.1
  have inSet (p : Motion×Motion) (hp : p ∈ W ×ˢ W) : code p ∈ U^7 := by
    obtain ⟨first,second⟩ := mem_product.mp hp
    have member := mul_mem_mul (sub second) (mul_mem_mul (mul_mem_mul (sub first) transIn) (invMem first))
    change code p ∈ U*((U*U^4)*U) at member
    simpa only [←pow_succ',←pow_succ] using member
  have inject : Set.InjOn code (W ×ˢ W : Finset _) := by
    rintro ⟨x,y⟩ a' ⟨u,v⟩ b' eq
    obtain ⟨hx,hy⟩ := mem_product.mp a'
    obtain ⟨hu,hv⟩ := mem_product.mp b'
    change y*spin x=v*spin u at eq
    have rotation := congrArg Motion.rot eq
    simp only [rot_mul,coeff,mul_one] at rotation
    obtain rfl := unique hy hv rotation
    have displacement := congrArg Motion.shift (mul_left_cancel eq)
    rw [vec,vec] at displacement
    exact Prod.ext (unique hx hu (Circle.ext (mul_right_cancel₀ nz displacement))) rfl
  simpa only [card_product,pow_two] using card_le_card_of_injOn code inSet inject

private theorem shared_fixed_point {W : Finset Motion} (many : 1 < W.card)
    (rotUnique : Set.InjOn Motion.rot W)
    (comm : ∀ g ∈ W, ∀ v ∈ W, g*v=v*g) : ∃ o : ℂ, ∀ v ∈ W, v.act o=o := by
  obtain ⟨g,hg,h,hh,neq⟩ := one_lt_card.mp many
  have pick : ∃ r ∈ W, r.rot≠1 := by
    by_cases e : g.rot=1
    · exact ⟨h,hh,fun f => neq (rotUnique hg hh (e.trans f.symm))⟩
    · exact ⟨g,hg,e⟩
  obtain ⟨r,hr,ne⟩ := pick
  have den : (1:ℂ)-(r.rot:ℂ)≠0 := sub_ne_zero.mpr (fun e => ne (Circle.ext e.symm))
  refine ⟨r.shift/(1-(r.rot:ℂ)),?_⟩
  intro v hv
  have relation := congrArg Motion.shift (comm v hv r hr)
  simp only [shift_mul] at relation
  unfold Motion.act
  field_simp [den]
  linear_combination relation

theorem small_products (S T : Finset Motion) (k J Q s : ℕ)
    (hQ : Q=(k*J)^2) (posQ : 0 < Q) (posJ : 0 < J)
    (room : 4096*Q^19*J < s) (sS : s ≤ J*S.card) (sT : s ≤ J*T.card)
    (mixed : (S⁻¹*T).card ≤ k*s) (rot : Set.InjOn Motion.rot S) (p : ℂ) :
    ∃ V : Finset Motion, V ⊆ S ∧ s ≤ (4*Q^2*J)*V.card ∧
      ∃ o : ℂ, ∃ R : ℝ, ∀ v ∈ V, dist (v.act p) o=R := by
  let A := S⁻¹
  have nA : A.card=S.card := card_inv _
  have enough : 4096*Q^19 < A.card := by
    by_contra! short
    rw [nA] at short
    nlinarith only [Nat.mul_le_mul_left J short,sS,room]
  have existsA : A.Nonempty := card_pos.mp (by omega)
  have nT : 0 < T.card := by
    by_contra! h
    have z : T.card=0 := by omega
    rw [z,mul_zero] at sT
    omega
  have doubling : (A*A⁻¹).card ≤ Q*A.card := by
    have triangle := ruzsa_triangle_inequality_mulInv_mul_mul A T A
    have l := Nat.pow_le_pow_left mixed 2
    change (A*T).card^2 ≤ (k*s)^2 at l
    have counts := Nat.mul_le_mul_left (k^2) (Nat.mul_le_mul sS sT)
    rw [←nA] at counts
    apply Nat.le_of_mul_le_mul_right (c:=T.card) _ nT
    rw [hQ]; nlinarith only [triangle,l,counts]
  obtain ⟨U,sym,cover,pop,iter⟩ := popular_products A Q existsA posQ doubling
  obtain ⟨a,ha,rich⟩ := dense_slice A U existsA (fun u hu => (pop u hu).le)
  let W := U.filter fun g => a*g ∈ A
  let embed (g : Motion) := (a*g)⁻¹
  have isIn (g) (h : g ∈ W) : embed g ∈ S := by
    have m := inv_mem_inv (mem_filter.mp h).2
    simpa [A,embed] using m
  have unique : Set.InjOn Motion.rot W := by
    intro x hx y hy equal
    have eq := rot (isIn _ hx) (isIn _ hy) (by simp [embed,equal])
    exact mul_left_cancel (inv_injective eq)
  have mass : A.card ≤ 4*Q^2*W.card := by
    change U.card ≤ 2*Q*W.card at rich
    nlinarith only [cover,Nat.mul_le_mul_left (2*Q) rich]
  have limit : (U^7).card ≤ 128*Q^15*A.card := by
    have embedU : (U^7).card ≤ (A*U^7*A⁻¹).card := card_le_card_of_injOn (fun x => a*x*a⁻¹)
      (fun x hx => mul_mem_mul (mul_mem_mul ha hx) (inv_mem_inv ha))
      (fun _ _ _ _ eq => mul_left_cancel (mul_right_cancel eq))
    exact embedU.trans (by simpa using iter 7 (by decide))
  have commute (x) (hx : x ∈ W) (y) (hy : y ∈ W) : x*y=y*x := by
    by_contra ne
    have upper := (commutator_growth U W sym (filter_subset ..) unique hx hy ne).trans limit
    have sq := Nat.pow_le_pow_left mass 2
    have scale := Nat.mul_le_mul_left (16*Q^4) upper
    have contradiction := Nat.mul_lt_mul_of_pos_right enough existsA.card_pos
    nlinarith only [sq,scale,contradiction,Nat.zero_le (Q^19*A.card)]
  have two : 1 < W.card := by
    by_contra! small
    have powers : Q^2 ≤ Q^19 := Nat.pow_le_pow_right posQ (by decide)
    nlinarith only [Nat.mul_le_mul_left (4*Q^2) small,powers,mass,enough,Nat.zero_le (Q^19)]
  obtain ⟨o,fixed⟩ := shared_fixed_point two unique commute
  have embedInj : Function.Injective embed := fun _ _ eq => mul_left_cancel (inv_injective eq)
  refine ⟨W.image embed,?_,?_,o,dist (a⁻¹.act p) o,?_⟩
  · rintro _ h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact isIn g hg
  · rw [card_image_of_injective W embedInj]
    rw [←nA] at sS
    nlinarith only [sS,Nat.mul_le_mul_left J mass]
  · intro m hm
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hm
    have eq := dist_act g ((embed g).act p) o
    simpa only [embed,mul_inv_rev,act_mul,act_act_inv,fixed g hg] using eq.symm

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

def blockPairs {α : Type*} (I : Finset α) (P : α → α → Prop) : Finset (α × α) :=
  (I ×ˢ I).filter (fun ij => P ij.1 ij.2)

@[simp] theorem mem_blockPairs {α : Type*} {I : Finset α} {P : α → α → Prop} {q : α × α} :
    q ∈ blockPairs I P ↔ q ∈ I ×ˢ I ∧ P q.1 q.2 := Finset.mem_filter

private theorem indicator_card {α : Type*} (I : Finset α) (P : α → Prop) :
    (I.filter P).card = ∑ i ∈ I, if P i then 1 else 0 := by
  simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) P I)

theorem rows_count {α : Type*} (I : Finset α) (P : α → α → Prop) :
    (blockPairs I P).card = ∑ x ∈ I, (I.filter (P x)).card := by
  simp only [blockPairs, indicator_card, Finset.sum_product]

theorem cols_count {α : Type*} (I : Finset α) (P : α → α → Prop) :
    (blockPairs I P).card = ∑ y ∈ I, (I.filter (fun x => P x y)).card := by
  rw [rows_count]
  simp only [indicator_card]
  exact sum_comm

theorem thin_row {α : Type*} {I : Finset α} (hn : I.Nonempty) (P : α → α → Prop) :
    ∃ x ∈ I, I.card * (I.filter (P x)).card ≤ (blockPairs I P).card := by
  obtain ⟨i,hi,least⟩ := I.exists_min_image (fun t => (I.filter (P t)).card) hn
  use i, hi
  rw [rows_count]
  simpa using Finset.sum_le_sum least

theorem few_missing {α : Type*} [DecidableEq α] (I : Finset α) (P : α → α → Prop) :
    (I.filter (fun i => ∀ j ∈ I, P i j)).card * I.card ≤ (blockPairs I P).card := by
  rw [← card_product]
  exact card_le_card (fun q h => by
    obtain ⟨i,j⟩ := mem_product.mp h
    obtain ⟨mem,all⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem,j⟩,all _ j⟩)

theorem act_collision {u v : Motion} (hne : u ≠ v) {p q : ℂ}
    (hp : u.act p = v.act p) (hq : u.act q = v.act q) : p=q := by
  by_contra pq
  unfold Motion.act at hp hq
  have cancel : ((u.rot:ℂ) - (v.rot:ℂ)) * (p-q) = 0 := by linear_combination hp - hq
  have rot := sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_right (sub_ne_zero.mpr pq))
  have sh : u.shift = v.shift := by simpa [rot] using hp
  exact hne (Motion.ext' (Subtype.ext rot) sh)

private theorem motion_pair_bound (I : Finset ℕ) (p : ℕ → ℂ) (u v : Motion) (uv : u ≠ v)
    (unique : Set.InjOn p I)
    (bis : ∀ a b : ℂ, a ≠ b → (I.filter (fun i => dist (p i) a=dist (p i) b)).card ≤ 2) :
    (blockPairs I (fun i j => dist (p i) (u.act (p j)) = dist (p i) (v.act (p j)))).card
      ≤ 3*I.card := by
  let E := I.filter (fun j => u.act (p j) = v.act (p j))
  have cap : E.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    unique (mem_filter.mp hi).1 (mem_filter.mp hj).1
      (act_collision uv (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [cols_count]
  calc
    _ ≤ ∑ j ∈ I, ((if j ∈ E then 1 else 0)*I.card + 2) := by
      apply sum_le_sum
      intro j hj
      by_cases h : j ∈ E
      · simp only [h,ite_true,one_mul]
        exact (card_filter_le ..).trans (by omega)
      · simp only [h,ite_false,zero_mul,zero_add]
        exact bis _ _ (fun eq => h (mem_filter.mpr ⟨hj,eq⟩))
    _ = (I.filter (· ∈ E)).card * I.card + I.card * 2 := by
      rw [sum_add_distrib, ← sum_mul, sum_boole]
      simp
    _ ≤ 3*I.card := by
      have sub : I.filter (· ∈ E) ⊆ E := fun _ h => (mem_filter.mp h).2
      have mult := Nat.mul_le_mul_right I.card ((card_le_card sub).trans cap)
      omega

theorem collision_count (I : Finset ℕ) (p : ℕ → ℂ) (M : Finset Motion)
    (hinj : Set.InjOn p I)
    (bis : ∀ a b : ℂ, a ≠ b → (I.filter (fun i => dist (p i) a=dist (p i) b)).card ≤ 2) :
    (blockPairs I (fun i j => ¬Set.InjOn (fun f : Motion => dist (p i) (f.act (p j))) M)).card
      ≤ M.card^2*(3*I.card) := by
  let F (uv : Motion × Motion) := blockPairs I (fun i j =>
    dist (p i) (uv.1.act (p j)) = dist (p i) (uv.2.act (p j)))
  calc
    _ ≤ (M.offDiag.biUnion F).card := by
      apply card_le_card
      intro q h
      have hpair := (@Finset.mem_filter (ℕ × ℕ) (fun ij =>
        ¬Set.InjOn (fun f : Motion => dist (p ij.1) (f.act (p ij.2))) M)
        (fun _ => Classical.propDecidable _) (I ×ˢ I) q).mp h
      obtain ⟨mem,bad⟩ := hpair
      have witness : ∃ u ∈ M, ∃ v ∈ M, dist (p q.1) (u.act (p q.2)) =
          dist (p q.1) (v.act (p q.2)) ∧ u ≠ v := by
        by_contra! no
        exact bad (fun _ hu _ hv eq => no _ hu _ hv eq)
      obtain ⟨u,hum,v,hvm,eq,ne⟩ := witness
      exact mem_biUnion.mpr ⟨(u,v),mem_offDiag.mpr ⟨hum,hvm,ne⟩,mem_filter.mpr ⟨mem,eq⟩⟩
    _ ≤ ∑ uv ∈ M.offDiag, (F uv).card := card_biUnion_le
    _ ≤ ∑ _uv ∈ M.offDiag, 3*I.card := sum_le_sum (fun uv huv =>
      motion_pair_bound I p uv.1 uv.2 (mem_offDiag.mp huv).2.2 hinj bis)
    _ ≤ _ := by
      have bound : M.offDiag.card ≤ M.card^2 := by
        rw [sq, ← card_product]
        exact card_le_card (fun q h => mem_product.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩)
      simpa using Nat.mul_le_mul_right (3*I.card) bound

theorem relative_count {S T M : Finset Motion} (hS : S ⊆ M) (hT : T ⊆ M)
    (a b : ℂ) (A B : Finset ℂ) (hA : ∀ g ∈ S, g.act a ∈ A) (hB : ∀ g ∈ T, g.act b ∈ B)
    (hinj : Set.InjOn (fun f : Motion => dist a (f.act b)) (M⁻¹*M : Finset Motion)) :
    (S⁻¹*T).card ≤ (lengths A B).card := by
  apply card_le_card_of_injOn (fun f : Motion => dist a (f.act b)) _ (hinj.mono ?_)
  · intro f h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp h
    obtain ⟨t,ht,rfl⟩ := mem_inv.mp hu
    apply mem_image.mpr
    refine ⟨(t.act a,v.act b),mem_product.mpr ⟨hA _ ht,hB _ hv⟩,?_⟩
    change dist (t.act a) (v.act b) = dist a ((t⁻¹*v).act b)
    rw [← t.dist_act a ((t⁻¹*v).act b)]
    simp
  · intro f h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp h
    obtain ⟨t,ht,rfl⟩ := mem_inv.mp hu
    exact mul_mem_mul (inv_mem_inv (hS ht)) (hT hv)

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

def admissible (V : ℕ → Finset ℂ) (k s i j : ℕ) : Prop :=
  i ≠ j ∧ (lengths (V i) (V j)).card ≤ k*s

def Anchors (V : ℕ → Finset ℂ) (b k s J F : ℕ) : Prop :=
  ∀ a < b, ∃ M : Finset Motion, ∃ Z : Finset Quad, M.card ≤ F ∧ Z.card ≤ F ∧
    (∀ f ∈ Z, ∃ z, f.atPoint z ≠ 0) ∧ ∀ i < b, admissible V k s a i →
    (∀ f ∈ Z, ∀ x ∈ V i, f.atPoint x ≠ 0) →
    ∃ p ∈ V i, ∃ S : Finset Motion, S ⊆ M ∧ s ≤ J*S.card ∧
      Set.InjOn (fun u : Motion => u.act p) S ∧ ∀ u ∈ S, u.act p ∈ V i

private theorem union_budget {α β : Type*} [DecidableEq β]
    (A : Finset α) (sets : α → Finset β) (k c : ℕ) (bound : ∀ i ∈ A, k*(sets i).card ≤ c) :
    k*(A.biUnion sets).card ≤ A.card*c := by
  calc _ ≤ k*∑ i ∈ A, (sets i).card := Nat.mul_le_mul_left k card_biUnion_le
       _ ≤ _ := by rw [mul_sum]; simpa using sum_le_sum bound

theorem select_motions (V : ℕ → Finset ℂ) (b k s J F : ℕ) (hb : 0 < b)
    (hF : 200*F^2 ≤ b)
    (few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2)
    (locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
      200*F*((range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)).card ≤ b)
    (once : ∀ v : ℂ, v ≠ 0 → ((range b).filter (fun i =>
      ∃ x ∈ V i, ∃ y ∈ V i, x-y=v)).card ≤ 1)
    (anchor : Anchors V b k s J F) :
    ∃ I : Finset ℕ, I ⊆ range b ∧ b ≤ 2*I.card ∧
    ∃ M : Finset Motion, M.card ≤ F ∧ ∃ p : ℕ → ℂ, ∃ S : ℕ → Finset Motion,
    ∀ i ∈ I, p i ∈ V i ∧ S i ⊆ M ∧ s ≤ J*(S i).card ∧
      Set.InjOn (fun u : Motion => u.act (p i)) (S i) ∧
      (∀ u ∈ S i, u.act (p i) ∈ V i) ∧ Set.InjOn Motion.rot (S i) := by
  let forbidden (i j : ℕ) : Prop := ¬admissible V k s i j
  obtain ⟨a,ha,thin⟩ := thin_row (Finset.nonempty_range_iff.mpr (by omega : b ≠ 0)) forbidden
  obtain ⟨M,Z,sm,sz,proper,chooseAt⟩ := anchor a (mem_range.mp ha)
  let row := @Finset.filter ℕ (forbidden a) (fun j => Classical.propDecidable (forbidden a j)) (range b)
  have sparseRow : 10000*row.card < b := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    simpa only [row,card_range,sq,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      (Nat.mul_le_mul_left 10000 thin).trans_lt few
  let meet (f : Quad) := (range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)
  let loci := Z.biUnion meet
  have sparseLoci : 200*loci.card ≤ b := by
    by_cases z : F=0
    · have : Z=∅ := card_eq_zero.mp (by omega)
      simp [loci,this]
    · apply Nat.le_of_mul_le_mul_left (c:=F) _ (Nat.pos_of_ne_zero z)
      calc F*(200*loci.card) = (200*F)*loci.card := by ring
           _ ≤ Z.card*b := union_budget Z meet _ _ (fun f hf => locus f (proper f hf))
           _ ≤ F*b := Nat.mul_le_mul_right _ sz
  let pairs := M.offDiag.filter (fun q => q.1.rot=q.2.rot)
  let repeatAt (q : Motion × Motion) := (range b).filter (fun i =>
    ∃ x ∈ V i, ∃ y ∈ V i, x-y=q.1.shift-q.2.shift)
  let repeats := pairs.biUnion repeatAt
  have rep : repeats.card ≤ F^2 := by
    have r := union_budget pairs repeatAt 1 1 (fun q hq => by
      obtain ⟨edge,same⟩ := mem_filter.mp hq
      have delta : q.1.shift-q.2.shift≠0 := fun t =>
        (mem_offDiag.mp edge).2.2 (Motion.ext' same (sub_eq_zero.mp t))
      simpa [repeatAt] using once _ delta)
    have sub : pairs ⊆ M ×ˢ M := fun _ h =>
      let t := mem_offDiag.mp (mem_filter.mp h).1
      mem_product.mpr ⟨t.1,t.2.1⟩
    have cs := card_le_card sub
    rw [card_product] at cs
    simpa only [one_mul,mul_one,sq] using r.trans (by
      simpa only [mul_one,sq] using cs.trans (Nat.mul_le_mul sm sm))
  let discarded := row ∪ loci ∪ repeats
  let I := range b \ discarded
  have inv (i) (hi : i ∈ I) : i < b ∧ i ∉ row ∧ i ∉ loci ∧ i ∉ repeats := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hi
    simp only [discarded,mem_union,not_or] at out
    exact ⟨mem_range.mp mem,out.1.1,out.1.2,out.2⟩
  have residual (i) (hi : i ∈ I) := chooseAt i (inv i hi).1
    (by by_contra bad; exact (inv i hi).2.1 ((@Finset.mem_filter ℕ (forbidden a) (fun j => Classical.propDecidable (forbidden a j)) (range b) i).mpr ⟨mem_range.mpr (inv i hi).1,bad⟩))
    (fun f hf x hx zero => (inv i hi).2.2.1 (mem_biUnion.mpr
      ⟨f,hf,mem_filter.mpr ⟨mem_range.mpr (inv i hi).1,x,hx,zero⟩⟩))
  choose! p hp S sub mass inject hits using residual
  refine ⟨I,sdiff_subset,?_,M,sm,p,S,?_⟩
  · have del := card_union_le (row ∪ loci) repeats
    have first := card_union_le row loci
    have bound := (Nat.mul_le_mul_left 200 rep).trans hF
    have gap := le_card_sdiff discarded (range b)
    simp only [card_range] at gap
    change b-discarded.card ≤ I.card at gap
    change discarded.card ≤ (row ∪ loci).card + repeats.card at del
    omega
  · intro i hi
    refine ⟨hp i hi,sub i hi,mass i hi,inject i hi,hits i hi,?_⟩
    intro u hu v hv equal
    by_contra ne
    apply (inv i hi).2.2.2
    apply mem_biUnion.mpr
    refine ⟨(u,v),mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub i hi hu,sub i hi hv,ne⟩,equal⟩,?_⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (inv i hi).1,_,hits i hi u hu,_,hits i hi v hv,?_⟩
    change (u.rot:ℂ)*p i+u.shift-((v.rot:ℂ)*p i+v.shift)=u.shift-v.shift
    rw [equal]
    ring

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

structure OrderedSamples (V : ℕ → Finset ℂ) (b s : ℕ) where
  point : ℕ → Fin s → ℂ
  card : ∀ i < b, (V i).card = s
  values : ∀ i < b, univ.image (point i) = V i
  orientation : ∀ i < b, ∀ a b' c d e f : Fin s, a < b' → b' < c → d < e → e < f →
    0 < area (point i a) (point i b') (point i c) * area (point i d) (point i e) (point i f)
  order : ∀ i < b, ∀ j < b, i ≠ j →
    (∀ p ∈ V j, StrictMono (fun l => dist p (point i l))) ∨
    (∀ p ∈ V j, StrictAnti (fun l => dist p (point i l)))

def pins (A : Finset ℂ) (p : ℂ) := image (dist p) A

theorem pin_enum {s : ℕ} {f : Fin s → ℂ} {A : Finset ℂ} (h : univ.image f = A) (p : ℂ) :
    pins A p = univ.image (fun i => dist p (f i)) := by
  subst A
  exact image_image ..

private theorem select_triples {s : ℕ} (x y : Fin s → ℝ)
    (aligned : (StrictMono x ∧ StrictMono y) ∨ (StrictAnti x ∧ StrictAnti y))
    (many : 3 ≤ (univ.image x ∩ univ.image y).card) :
    ∃ a b : Fin 3 → Fin s, StrictMono a ∧ StrictMono b ∧ ∀ k, x (a k) = y (b k) := by
  let L := univ.filter fun i => x i ∈ univ.image y
  have cover : univ.image x ∩ univ.image y ⊆ L.image x := by
    intro v h
    obtain ⟨i,_,eq⟩ := mem_image.mp (mem_inter.mp h).1
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_inter.mp h).2⟩,eq⟩
  let f := L.orderEmbOfCardLe (many.trans ((card_le_card cover).trans card_image_le))
  have matchingIndex (k : Fin 3) : ∃ i : Fin s, x (f k) = y i := by
    have source : f k ∈ L := L.orderEmbOfCardLe_mem _ k
    obtain ⟨i,_,eq⟩ := mem_image.mp (mem_filter.mp source).2
    exact ⟨i,eq.symm⟩
  choose g eq using matchingIndex
  refine ⟨f,g,f.strictMono,?_,eq⟩
  intro a b h
  rcases aligned with ⟨mx,my⟩ | ⟨mx,my⟩
  · apply my.lt_iff_lt.mp
    rw [←eq,←eq]
    exact mx (f.strictMono h)
  · apply my.lt_iff_gt.mp
    rw [←eq,←eq]
    exact mx (f.strictMono h)

theorem lists {V b s} (H : OrderedSamples V b s) (hs : 0 < s) (i : ℕ) (hi : i < b) :
    ∃ M : Finset Motion, ∃ Z : Finset Quad, M.card ≤ 2*s^6 ∧ Z.card ≤ 2*s^6 ∧
      (∀ f ∈ Z, ∃ z, f.atPoint z ≠ 0) ∧ (1:Motion) ∈ M ∧
      ∀ j < b, i ≠ j → ∀ p ∈ V j, ∀ q ∈ V j, 3 ≤ (pins (V i) p ∩ pins (V i) q).card →
      (∀ f ∈ Z, f.atPoint p ≠ 0) → ∃ g ∈ M, g.act p = q := by
  let v := H.point i
  let idx := (univ : Finset ((Fin 3 → Fin s) × (Fin 3 → Fin s))).filter
    fun t => StrictMono t.1 ∧ StrictMono t.2
  have bound : idx.card ≤ s^6 := by
    have h := card_filter_le (s:= (univ : Finset ((Fin 3 → Fin s) × (Fin 3 → Fin s))))
      (p:=fun t => StrictMono t.1 ∧ StrictMono t.2)
    calc
      _ ≤ s^3*s^3 := by simpa [idx] using h
      _ = s^6 := by ring
  have cert (t : ↥idx) := by
    have ord := (mem_filter.mp t.property).2
    have ab : (0 : Fin 3) < 1 := by decide
    have bc : (1 : Fin 3) < 2 := by decide
    exact three_matches (v (t.val.1 0)) (v (t.val.1 1)) (v (t.val.1 2))
      (v (t.val.2 0)) (v (t.val.2 1)) (v (t.val.2 2))
      (H.orientation i hi _ _ _ _ _ _ (ord.1 ab) (ord.1 bc) (ord.2 ab) (ord.2 bc))
  choose locus nz motion certifies using cert
  let polynomials := univ.image locus
  let library := univ.image motion
  have nZ : polynomials.card ≤ idx.card := by simpa [polynomials] using
    (card_image_le (f:=locus) (s:=univ))
  have nM : library.card ≤ idx.card := by simpa [library] using
    (card_image_le (f:=motion) (s:=univ))
  have pos : 0 < s^6 := Nat.pow_pos hs
  have inc := card_insert_le (1:Motion) library
  refine ⟨insert 1 library,polynomials,by omega,by omega,?_,mem_insert_self ..,?_⟩
  · intro f h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact nz t
  · intro j hj diff p hp q hq many clear
    rw [pin_enum (H.values i hi),pin_enum (H.values i hi)] at many
    obtain ⟨a,b',oa,ob,match_at⟩ := select_triples _ _
      ((H.order i hi j hj diff).imp (fun h => ⟨h p hp,h q hq⟩) (fun h => ⟨h p hp,h q hq⟩)) many
    let t : ↥idx := ⟨(a,b'),mem_filter.mpr ⟨mem_univ _,oa,ob⟩⟩
    exact ⟨motion t,mem_insert_of_mem (mem_image_of_mem _ (mem_univ t)),
      (certifies t p q (match_at 0) (match_at 1) (match_at 2)).resolve_left
        (clear _ (mem_image_of_mem _ (mem_univ t)))⟩

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

def AcuteChain.subseq {X} (H : AcuteChain X) {L : ℕ} (f : ℕ → ℕ)
    (mono : StrictMonoOn f (range L : Finset ℕ)) (bound : ∀ i < L, f i < H.ell) :
    AcuteChain X := by
  have maps : Set.MapsTo f (range L : Finset ℕ) (range H.ell : Finset ℕ) :=
    fun _ hi => mem_range.mpr (bound _ (mem_range.mp hi))
  refine ⟨L,H.P ∘ f,fun i hi => H.mem _ (bound i hi),
    H.reMono.comp mono maps,H.imMono.comp mono maps,?_⟩
  intro i j k hij hjk hk
  have hj := mem_range.mpr (hjk.trans hk)
  exact H.turn _ _ _ (mono (mem_range.mpr (hij.trans (hjk.trans hk))) hj hij)
    (mono hj (mem_range.mpr hk) hjk) (bound k hk)

private theorem two_sides (p q r : ℂ) (a : p.re ≤ q.re) (b : q.re ≤ r.re)
    (c : p.im ≤ q.im) (d : q.im ≤ r.im) :
    dist p q ^ 2 + dist q r ^ 2 ≤ dist p r ^ 2 := by
  simp only [←euclidSq_eq, euclidSq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
    mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr d)]

private theorem AcuteChain.triangle_budget {X} (H : AcuteChain X) {i j k : ℕ}
    (h : i ≤ j) (t : j ≤ k) (endpt : k < H.ell) :
    dist (H.P i) (H.P j)^2 + dist (H.P j) (H.P k)^2 ≤ dist (H.P i) (H.P k)^2 := by
  have m := fun n (hn : n ≤ k) => mem_range.mpr (hn.trans_lt endpt)
  exact two_sides _ _ _ (H.reMono.monotoneOn (m i (h.trans t)) (m j t) h)
    (H.reMono.monotoneOn (m j t) (m k le_rfl) t)
    (H.imMono.monotoneOn (m i (h.trans t)) (m j t) h)
    (H.imMono.monotoneOn (m j t) (m k le_rfl) t)

private theorem AcuteChain.separation {X} (H : AcuteChain X) {i j : ℕ}
    (h : i < j) (endpt : j < H.ell) : 0 < dist (H.P i) (H.P j)^2 := by
  apply sq_pos_of_pos
  apply dist_pos.mpr
  exact fun eq => h.ne (H.injective (mem_range.mpr (h.trans endpt)) (mem_range.mpr endpt) eq)

theorem AcuteChain.far_right {X} (H : AcuteChain X) {i j k : ℕ} (h : i ≤ j)
    (t : j < k) (endpt : k < H.ell) : dist (H.P i) (H.P j) < dist (H.P i) (H.P k) := by
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [H.triangle_budget h t.le endpt,H.separation t endpt]

theorem AcuteChain.far_left {X} (H : AcuteChain X) {i j k : ℕ} (h : i < j)
    (t : j ≤ k) (endpt : k < H.ell) : dist (H.P k) (H.P j) < dist (H.P k) (H.P i) := by
  rw [dist_comm (H.P k) (H.P j),dist_comm (H.P k) (H.P i)]
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [H.triangle_budget h.le t endpt,H.separation h (t.trans_lt endpt)]

private theorem normal_vanishes (p q r : ℂ) {u v : ℝ} (indep : 0 < area p q r)
    (ab : u*(q.re-p.re) + v*(q.im-p.im) = 0)
    (ac : u*(r.re-p.re) + v*(r.im-p.im) = 0) : u = 0 ∧ v = 0 := by
  constructor
  · apply (mul_eq_zero.mp (_ : u * area p q r = 0)).resolve_right indep.ne'
    unfold area
    linear_combination (r.im-p.im)*ab - (q.im-p.im)*ac
  · apply (mul_eq_zero.mp (_ : v * area p q r = 0)).resolve_right indep.ne'
    unfold area
    linear_combination (q.re-p.re)*ac - (r.re-p.re)*ab

theorem AcuteChain.line_count {X} (H : AcuteChain X) (u v w : ℝ)
    (proper : u ≠ 0 ∨ v ≠ 0) :
    ((range H.ell).filter fun i => u*(H.P i).re+v*(H.P i).im+w=0).card ≤ 2 := by
  let T := (range H.ell).filter fun i => u*(H.P i).re+v*(H.P i).im+w=0
  by_contra! excess
  let F := T.orderEmbOfCardLe (show 3 ≤ T.card from excess)
  have valid (j : Fin 3) := mem_filter.mp (show F j ∈ T from T.orderEmbOfCardLe_mem _ j)
  have turn := H.turn _ _ _ (F.strictMono (show (0 : Fin 3) < 1 by decide))
    (F.strictMono (show (1 : Fin 3) < 2 by decide)) (mem_range.mp (valid 2).1)
  obtain ⟨hu,hv⟩ := normal_vanishes (u:=u) (v:=v) _ _ _ turn
    (by linear_combination (valid 1).2 - (valid 0).2)
    (by linear_combination (valid 2).2 - (valid 0).2)
  exact proper.elim (fun h => h hu) (fun h => h hv)

def central (P : ℕ → ℂ) (s i : ℕ) : Finset ℂ := image P (block s (2*i))

theorem central_inside {s i b ell : ℕ} (hi : i < b) (fits : b*(2*s) ≤ ell) :
    block s (2*i) ⊆ range ell := by
  apply block_in
  calc
    (2*i+1)*s ≤ (2*b)*s := Nat.mul_le_mul_right _ (by omega)
    _ ≤ ell := by simpa [Nat.mul_left_comm,Nat.mul_assoc] using fits

theorem central_before {s i j x y : ℕ} (lt : i < j) (hx : x ∈ block s (2*i))
    (hy : y ∈ block s (2*j)) : x < y :=
  (mem_Ico.mp hx).2.trans_le ((Nat.mul_le_mul_right s (show 2*i+1 ≤ 2*j by omega)).trans
    (mem_Ico.mp hy).1)

theorem central_disjoint {X} (H : AcuteChain X) {s b i j} (hi : i < b) (hj : j < b)
    (fits : b*(2*s) ≤ H.ell) (ne : i ≠ j) : Disjoint (central H.P s i) (central H.P s j) := by
  apply disjoint_left.mpr
  rintro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨d,hd,eq⟩ := mem_image.mp hy
  obtain rfl := H.injective (central_inside hj fits hd) (central_inside hi fits ha) eq
  have pos : 0 < s := by
    by_contra! z
    have hs : s = 0 := by omega
    simpa [hs,block] using ha
  have e := ((member_block pos).mp ha).symm.trans ((member_block pos).mp hd)
  omega

theorem sample_order {X} (H : AcuteChain X) (s b : ℕ) (fits : b*(2*s) ≤ H.ell) :
    Nonempty (OrderedSamples (central H.P s) b s) := by
  let B i := block s (2*i)
  let idx (i : ℕ) : Fin s ↪o ℕ := (B i).orderEmbOfFin (card_block _ _)
  have inside (i : ℕ) (v : Fin s) : idx i v ∈ B i := (B i).orderEmbOfFin_mem _ _
  have last (i : ℕ) (hi : i < b) (v : Fin s) := mem_range.mp (central_inside hi fits (inside i v))
  refine ⟨{point := fun i => H.P ∘ idx i, card := ?_, values := ?_, orientation := ?_, order := ?_}⟩
  · intro i hi
    exact (card_image_of_injOn (H.injective.mono (by exact_mod_cast central_inside hi fits))).trans
      (card_block _ _)
  · intro i _
    change univ.image (H.P ∘ idx i) = (B i).image H.P
    rw [←image_image,(B i).image_orderEmbOfFin_univ (card_block _ _)]
  · intro i hi a c d e f g ac cd ef fg
    have turn {l m n : Fin s} (lm : l < m) (mn : m < n) :=
      H.turn _ _ _ ((idx i).strictMono lm) ((idx i).strictMono mn) (last i hi n)
    exact mul_pos (turn ac cd) (turn ef fg)
  · intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with before | after
    · right
      rintro p hp a d ad
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact H.far_left ((idx i).strictMono ad) (central_before before (inside i d) hq).le
        (mem_range.mp (central_inside hj fits hq))
    · left
      rintro p hp a d ad
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact H.far_right (central_before after hq (inside i a)).le ((idx i).strictMono ad) (last i hi d)

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem AcuteChain.area_ne {X} (H : AcuteChain X) {i j k : ℕ} (hi : i < H.ell) (hj : j < H.ell)
    (hk : k < H.ell) (ij : i≠j) (ik : i≠k) (jk : j≠k) : area (H.P i) (H.P j) (H.P k)≠0 := by
  intro zero
  have absurd {a b c} (ab : a < b) (bc : b < c) (lim : c < H.ell) (z : area (H.P a) (H.P b) (H.P c)=0) :=
    (H.turn a b c ab bc lim).ne' z
  have order : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) := by omega
  rcases order with h|h|h|h|h|h
  · exact absurd h.1 h.2 hk zero
  · apply absurd h.1 h.2 hj; dsimp [area] at zero ⊢; linear_combination -zero
  · apply absurd h.1 h.2 hk; dsimp [area] at zero ⊢; linear_combination -zero
  · apply absurd h.1 h.2 hi; dsimp [area] at zero ⊢; linear_combination zero
  · apply absurd h.1 h.2 hj; dsimp [area] at zero ⊢; linear_combination zero
  · apply absurd h.1 h.2 hi; dsimp [area] at zero ⊢; linear_combination -zero

private theorem pins_unique (p : Fin 5 → ℂ) (noncol : area (p 0) (p 1) (p 2)≠0)
    (a b : ℂ) (eq : ∀ i, dist (p i) a=dist (p i) b) : a=b := by
  have row i : euclidSq (p i) a=euclidSq (p i) b := by rw [euclidSq_eq,euclidSq_eq,eq i]
  have h₀ := row 0; have h₁ := row 1; have h₂ := row 2
  dsimp only [euclidSq] at h₀ h₁ h₂
  have rx : area (p 0) (p 1) (p 2)*(a.re-b.re)=0 := by
    dsimp [area]
    linear_combination ((p 2).im-(p 0).im)*(h₀-h₁)/2-((p 1).im-(p 0).im)*(h₀-h₂)/2
  have ry : area (p 0) (p 1) (p 2)*(a.im-b.im)=0 := by
    dsimp [area]
    linear_combination ((p 1).re-(p 0).re)*(h₀-h₂)/2-((p 2).re-(p 0).re)*(h₀-h₁)/2
  exact Complex.ext (sub_eq_zero.mp ((mul_eq_zero.mp rx).resolve_left noncol))
    (sub_eq_zero.mp ((mul_eq_zero.mp ry).resolve_left noncol))

theorem ordered_conic_codegree {X} (H : AcuteChain X) (f : Quad) (noLine : ¬f.hasLine)
    (noCircle : ¬f.hasCircle) (C : Finset (ℕ×ℕ)) (u v : Fin 3 → ℕ)
    (cu : StrictMono u) (cv : StrictMono v) (lu : u 2 < H.ell) (lv : v 2 < H.ell)
    (off : u 0≠v 0)
    (valid : ∀ c ∈ C, c.1 < H.ell ∧ c.2 < H.ell ∧ f.atPoint (H.P c.1)=0 ∧ f.atPoint (H.P c.2)=0)
    (hit : ∀ c ∈ C, ∀ i, dist (H.P c.1) (H.P (u i))=dist (H.P c.2) (H.P (v i))) : C.card ≤ 4 := by
  by_contra! big
  let A := fun i => H.P (u i)
  let D := fun i => H.P (v i)
  have au : 0 < area (A 0) (A 1) (A 2) := H.turn _ _ _ (cu (by decide)) (cu (by decide)) lu
  have av : 0 < area (D 0) (D 1) (D 2) := H.turn _ _ _ (cv (by decide)) (cv (by decide)) lv
  obtain ⟨l,r,orient,solve⟩ := triangle_correspondence _ _ _ _ _ _ (mul_pos au av)
  have corr (c) (hc : c∈C) : affinePoint l r (H.P c.1)=H.P c.2 :=
    solve _ _ (hit c hc 0) (hit c hc 1) (hit c hc 2)
  have inj : Set.InjOn Prod.fst (C : Set (ℕ×ℕ)) := by
    intro x hx y hy eq
    apply Prod.ext eq
    apply H.injective (mem_range.mpr (valid _ hx).2.1) (mem_range.mpr (valid _ hy).2.1)
    rw [←corr x hx,←corr y hy,eq]
  let I := C.image Prod.fst
  have ci : I.card=C.card := card_image_of_injOn inj
  let e := I.orderEmbOfCardLe (show 5 ≤ I.card by omega)
  choose! c hc fst using fun i : Fin 5 => mem_image.mp (show e i∈I from I.orderEmbOfCardLe_mem ..)
  let p := fun i : Fin 5 => H.P (e i)
  have lim i : e i < H.ell := fst i ▸ (valid _ (hc i)).1
  have pval i : p i=H.P (c i).1 := congrArg H.P (fst i).symm
  have fit i : affinePoint l r (p i)=H.P (c i).2 := by rw [pval]; exact corr _ (hc i)
  have general i j k (ij : i≠j) (jk : j≠k) (ik : i≠k) : area (p i) (p j) (p k)≠0 :=
    H.area_ne (lim i) (lim j) (lim k) (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
  have nz : ∃ z, f.atPoint z≠0 := by
    by_contra! zero
    exact noLine ⟨0,1,one_ne_zero,fun t => zero _⟩
  have rows (i : Fin 5) (j : Fin 3) : dist (p i) (A j)=dist (affinePoint l r (p i)) (D j) := by
    rw [fit,pval]; exact hit _ (hc i) j
  have result := conic_affine_rigidity f p l r (A 0) (D 0) general nz noLine noCircle
    (fun i => by rw [pval]; exact (valid _ (hc i)).2.2.1)
    (fun i => by rw [fit]; exact (valid _ (hc i)).2.2.2)
    orient (fun i => rows i 0)
  have first := general 0 1 2 (by decide) (by decide) (by decide)
  have u₀ : u 0 < u 1 := cu (by decide); have v₀ : v 0 < v 1 := cv (by decide)
  have u₁ : u 1 < u 2 := cu (by decide); have v₁ : v 1 < v 2 := cv (by decide)
  rcases result with id|⟨t,half⟩
  · have eq := pins_unique p first (A 0) (D 0) (fun i => by simpa only [id] using rows i 0)
    exact off (H.injective (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq)
  · have targets (j : Fin 3) : A j=t-D j := by
      apply pins_unique p first
      intro i
      rw [rows i j,half,dist_eq_norm,dist_eq_norm,←norm_neg (p i-(t-D j))]
      congr 1; ring
    have ar := H.reMono (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) u₀
    have dr := H.reMono (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) v₀
    change (A 0).re < (A 1).re at ar
    change (D 0).re < (D 1).re at dr
    rw [targets 0,targets 1,Complex.sub_re,Complex.sub_re] at ar
    linarith

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem incidence_bound_from_cells {α β ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P : Finset α) (C : Finset β) (R : α → β → Prop) (cell : α → ι) (L K B : ℕ)
    (visits : ∀ c ∈ C, ((P.filter (R · c)).image cell).card ≤ L)
    (cellSize : ∀ p ∈ P, (P.filter (fun q => cell q = cell p)).card ≤ K)
    (overlap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → cell q = cell p →
      (C.filter (fun c => R p c ∧ R q c)).card ≤ B) :
    ∑ c ∈ C, (P.filter (R · c)).card ≤ C.card*L + P.card*K*B := by
  classical
  let near (p : α) := P.filter (fun q => p ≠ q ∧ cell q = cell p)
  let hit (p q : α) (c : β) : ℕ := if R p c ∧ R q c then 1 else 0
  have count (c : β) (hc : c ∈ C) :
      (P.filter (R · c)).card ≤ L + ∑ p ∈ P, ∑ q ∈ near p, hit p q c := by
    let V := P.filter (R · c)
    let I := V.image cell
    by_cases nonempty : Nonempty α
    · letI := Classical.inhabited_of_nonempty nonempty
      choose! first belongs label using fun i (hi : i ∈ I) => mem_image.mp hi
      let keep := V.filter (fun p => first (cell p)=p)
      have free : keep.card ≤ L := by
        apply le_trans _ (visits c hc)
        apply card_le_card_of_injOn cell
        · exact fun p hp => mem_image_of_mem cell (mem_filter.mp hp).1
        · intro p hp q hq same
          exact (mem_filter.mp hp).2.symm.trans ((congrArg first same).trans (mem_filter.mp hq).2)
      have paid (p : α) (hp : p ∈ V \ keep) : 1 ≤ ∑ q ∈ near p, hit p q c := by
        obtain ⟨hv,hk⟩ := mem_sdiff.mp hp
        have idx := mem_image_of_mem cell hv
        have hfirst := belongs (cell p) idx
        have ne : p ≠ first (cell p) := fun eq => hk (mem_filter.mpr ⟨hv,eq.symm⟩)
        have hq : first (cell p) ∈ near p :=
          mem_filter.mpr ⟨(mem_filter.mp hfirst).1,ne,label _ idx⟩
        have one : hit p (first (cell p)) c=1 := if_pos ⟨(mem_filter.mp hv).2,(mem_filter.mp hfirst).2⟩
        exact one ▸ single_le_sum (f:=fun q => hit p q c) (fun _ _ => Nat.zero_le _) hq
      have rest : (V \ keep).card ≤ ∑ p ∈ P, ∑ q ∈ near p, hit p q c := by
        calc
          _ = ∑ _p ∈ V \ keep, 1 := by simp
          _ ≤ ∑ p ∈ V \ keep, ∑ q ∈ near p, hit p q c := sum_le_sum paid
          _ ≤ _ := sum_le_sum_of_subset (sdiff_subset.trans (filter_subset ..))
      have partition := card_sdiff_add_card_eq_card (show keep ⊆ V from filter_subset ..)
      change V.card ≤ _
      omega
    · have emp : P = ∅ := eq_empty_iff_forall_notMem.mpr (fun p _ => nonempty ⟨p⟩)
      simp [emp]
  have pairs (p : α) (hp : p ∈ P) : ∑ q ∈ near p, ∑ c ∈ C, hit p q c ≤ K*B := by
    have bounds (q : α) (hq : q ∈ near p) : ∑ c ∈ C, hit p q c ≤ B := by
      obtain ⟨hq,nq,same⟩ := mem_filter.mp hq
      simpa only [hit,card_eq_sum_ones,sum_filter] using overlap p hp q hq nq same
    have sz : (near p).card ≤ K := (card_le_card (show near p ⊆ P.filter (fun q => cell q = cell p)
      from fun q h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)).trans (cellSize p hp)
    exact (sum_le_sum bounds).trans (by simpa using Nat.mul_le_mul_right B sz)
  have rearrange : (∑ c ∈ C, ∑ p ∈ P, ∑ q ∈ near p, hit p q c) =
      ∑ p ∈ P, ∑ q ∈ near p, ∑ c ∈ C, hit p q c := by
    rw [sum_comm]; exact sum_congr rfl (fun p _ => sum_comm)
  have total := sum_le_sum count
  rw [sum_add_distrib,rearrange,sum_const,nsmul_eq_mul] at total
  have bound := sum_le_sum pairs
  rw [sum_const,nsmul_eq_mul] at bound
  exact total.trans (Nat.add_le_add_left (by simpa [Nat.mul_assoc] using bound) _)

theorem intersecting_value_ranges {α β γ : Type*} [LinearOrder γ]
    (I : Finset α) (J : Finset β) (lo hi : α → γ) (left right : β → γ)
    (M N : ℕ)
    (depthI : ∀ v, (I.filter (fun i => lo i ≤ v ∧ v ≤ hi i)).card ≤ M)
    (depthJ : ∀ v, (J.filter (fun j => left j ≤ v ∧ v ≤ right j)).card ≤ N) :
    ((I ×ˢ J).filter (fun p => ∃ v, (lo p.1 ≤ v ∧ v ≤ hi p.1) ∧
      (left p.2 ≤ v ∧ v ≤ right p.2))).card ≤ I.card*N+J.card*M := by
  classical
  let A := (I ×ˢ J).filter (fun p => left p.2 ≤ lo p.1 ∧ lo p.1 ≤ right p.2)
  let B := (I ×ˢ J).filter (fun p => lo p.1 ≤ left p.2 ∧ left p.2 ≤ hi p.1)
  have sub : (I ×ˢ J).filter (fun p => ∃ v, (lo p.1 ≤ v ∧ v ≤ hi p.1) ∧
      (left p.2 ≤ v ∧ v ≤ right p.2)) ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hm,v,⟨a,b⟩,c,d⟩ := mem_filter.mp hp
    rcases le_total (lo p.1) (left p.2) with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h,c.trans b⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,h,a.trans d⟩)
  have first : A.card ≤ I.card*N := by
    have eq : A.card = ∑ i ∈ I, (J.filter (fun j => left j ≤ lo i ∧ lo i ≤ right j)).card := by
      simp only [A,card_eq_sum_ones,sum_filter,sum_product]
    rw [eq]; simpa using sum_le_sum (fun i (_ : i ∈ I) => depthJ (lo i))
  have second : B.card ≤ J.card*M := by
    have eq : B.card = ∑ j ∈ J, (I.filter (fun i => lo i ≤ left j ∧ left j ≤ hi i)).card := by
      simp only [B,card_eq_sum_ones,sum_filter,sum_product]
      rw [sum_comm]
    rw [eq]; simpa using sum_le_sum (fun j (_ : j ∈ J) => depthI (left j))
  exact (card_le_card sub).trans ((card_union_le A B).trans (Nat.add_le_add first second))

theorem depth_of_disjoint_parameter_sets {α β ι : Type*} [LinearOrder β]
    (I : Finset ι) (domain : ι → Set α) (f : α → β) (lo hi : ι → β)
    (disjoint : (I : Set ι).PairwiseDisjoint domain)
    (cover : ∀ i ∈ I, Set.Icc (lo i) (hi i) ⊆ f '' domain i)
    (K : ℕ) (fibres : ∀ (v : β) (S : Finset α),
      (∀ x ∈ S, (∃ i ∈ I, x ∈ domain i) ∧ f x=v) → S.card ≤ K)
    (v : β) : (I.filter (fun i => lo i ≤ v ∧ v ≤ hi i)).card ≤ K := by
  classical
  let T := I.filter (fun i => lo i ≤ v ∧ v ≤ hi i)
  by_cases h : T.Nonempty
  · obtain ⟨i,hm⟩ := h
    have pre (j : ι) (hj : j ∈ T) : ∃ x ∈ domain j, f x=v :=
      cover j (mem_filter.mp hj).1 (mem_filter.mp hj).2
    letI : Nonempty α := ⟨(pre i hm).choose⟩
    choose! g hg eq using fun j hj => pre j hj
    have inj : Set.InjOn g (T : Set ι) := by
      intro j hj k hk same
      by_contra diff
      have d := disjoint (mem_filter.mp hj).1 (mem_filter.mp hk).1 diff
      exact Set.disjoint_left.mp d (hg j hj) (same ▸ hg k hk)
    rw [show (I.filter (fun i => lo i ≤ v ∧ v ≤ hi i)).card = (T.image g).card from
      (card_image_of_injOn inj).symm]
    apply fibres v
    rintro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ⟨⟨j,(mem_filter.mp hj).1,hg j hj⟩,eq j hj⟩
  · change T.card ≤ K
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le K

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem triple_incidence_bound {α β ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P : Finset α) (C : Finset β) (R : α → β → Prop) (cell : α → ι) (L K B : ℕ)
    (visits : ∀ c ∈ C, ((P.filter (R · c)).image cell).card ≤ L)
    (cellSize : ∀ p ∈ P, (P.filter (fun q => cell q=cell p)).card ≤ K)
    (codegree : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p≠q → p≠r → q≠r →
      (C.filter (fun c => R p c ∧ R q c ∧ R r c)).card ≤ B) :
    ∑ c ∈ C, (P.filter (R · c)).card ≤ C.card*(L*2)+P.card*(K^2*B) := by
  classical
  let near (p : α) := P.filter (fun q => cell q=cell p)
  let Q (p : α) := (near p ×ˢ near p).filter (fun x => p≠x.1 ∧ p≠x.2 ∧ x.1≠x.2)
  let hit (p : α) (x : α×α) (c : β) : ℕ := if R p c ∧ R x.1 c ∧ R x.2 c then 1 else 0
  have count (c : β) (hc : c∈C) :
      (P.filter (R · c)).card ≤ L*2+∑ p ∈ P, ∑ x ∈ Q p, hit p x c := by
    let V := P.filter (R · c)
    let group (i : ι) := V.filter (fun x => cell x=i)
    let light := V.filter (fun p => (group (cell p)).card ≤ 2)
    have free : light.card ≤ L*2 := by
      have small : light.card ≤ (light.image cell).card*2 := by
        apply fiber_bound
        intro i hi
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (mem_filter.mp hp).2
      exact small.trans (Nat.mul_le_mul_right _ ((card_le_card (image_subset_image (filter_subset ..))).trans (visits c hc)))
    have paid (p : α) (hp : p ∈ V \ light) : 1≤∑ x ∈ Q p, hit p x c := by
      obtain ⟨pv,pl⟩ := mem_sdiff.mp hp
      have big : 2 < (group (cell p)).card := lt_of_not_ge (fun h => pl (mem_filter.mpr ⟨pv,h⟩))
      let S := group (cell p)
      have ps : p ∈ S := mem_filter.mpr ⟨pv,rfl⟩
      have size := card_erase_of_mem ps
      obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (S.erase p).card by change 2 < S.card at big; omega)
      have size' := card_erase_of_mem hq
      obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((S.erase p).erase q).card by change 2 < S.card at big; omega)
      obtain ⟨qp,qs⟩ := mem_erase.mp hq
      obtain ⟨rq,hr⟩ := mem_erase.mp hr
      obtain ⟨rp,rs⟩ := mem_erase.mp hr
      have belongs {y} (hy : y∈S) : y∈near p ∧ R y c := by
        obtain ⟨vy,same⟩ := mem_filter.mp hy
        obtain ⟨py,ry⟩ := mem_filter.mp vy
        exact ⟨mem_filter.mpr ⟨py,same⟩,ry⟩
      have inQ : (q,r)∈Q p := mem_filter.mpr ⟨mem_product.mpr ⟨(belongs qs).1,(belongs rs).1⟩,
        qp.symm,rp.symm,rq.symm⟩
      have one : hit p (q,r) c=1 := if_pos ⟨(mem_filter.mp pv).2,(belongs qs).2,(belongs rs).2⟩
      exact one ▸ single_le_sum (f:=fun x => hit p x c) (fun _ _ => Nat.zero_le _) inQ
    have rest : (V \ light).card≤∑ p ∈ P, ∑ x ∈ Q p, hit p x c := by
      calc _ = ∑ _p ∈ V \ light, 1 := by simp
           _ ≤ ∑ p ∈ V \ light, ∑ x ∈ Q p, hit p x c := sum_le_sum paid
           _ ≤ _ := sum_le_sum_of_subset (sdiff_subset.trans (filter_subset ..))
    have part := card_sdiff_add_card_eq_card (show light⊆V from filter_subset ..)
    change V.card ≤ _
    omega
  have pay (p : α) (hp : p ∈ P) : ∑ x ∈ Q p, ∑ c ∈ C, hit p x c ≤ K^2*B := by
    have each (x) (hx : x∈Q p) : ∑ c ∈ C, hit p x c ≤ B := by
      obtain ⟨hx,n₁,n₂,n₃⟩ := mem_filter.mp hx
      obtain ⟨hq,hr⟩ := mem_product.mp hx
      simpa only [hit,card_eq_sum_ones,sum_filter] using
        codegree p hp x.1 (mem_filter.mp hq).1 x.2 (mem_filter.mp hr).1 n₁ n₂ n₃
    have sz : (Q p).card ≤ K^2 := (card_le_card (filter_subset ..)).trans
      ((card_product ..).le.trans (by simpa [pow_two] using Nat.mul_le_mul (cellSize p hp) (cellSize p hp)))
    exact (sum_cap _ _ B each).trans (Nat.mul_le_mul_right _ sz)
  have rearrange : (∑ c ∈ C, ∑ p ∈ P, ∑ x ∈ Q p, hit p x c)=∑ p ∈ P, ∑ x ∈ Q p, ∑ c ∈ C, hit p x c := by
    rw [sum_comm]; exact sum_congr rfl (fun p _ => sum_comm)
  have total := sum_le_sum count
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,rearrange] at total
  exact total.trans (Nat.add_le_add_left (sum_cap _ _ _ pay) _)

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem select_without_conflicts {α : Type*} [DecidableEq α] (A : Finset α)
    (conflict : α → α → Prop) (sym : ∀ x y, conflict x y → conflict y x) (D : ℕ)
    (degree : ∀ x ∈ A, (A.filter (fun y => y=x ∨ conflict x y)).card ≤ D) :
    ∃ S ⊆ A, (S : Set α).Pairwise (fun x y => ¬conflict x y) ∧ A.card ≤ D*S.card := by
  let H := A.powerset.filter (fun S : Finset α => (S : Set α).Pairwise (fun x y => ¬conflict x y))
  obtain ⟨S,hS,maximal⟩ := exists_max_image H card (show H.Nonempty from ⟨∅, by simp [H]⟩)
  obtain ⟨sub,clean⟩ := mem_filter.mp hS
  have subset := mem_powerset.mp sub
  let N (x : α) := A.filter (fun y => y=x ∨ conflict x y)
  have cover : A ⊆ S.biUnion N := by
    intro x hx
    by_contra miss
    have hn (y : α) (hy : y ∈ S) : x≠y ∧ ¬conflict y x := by
      have h : ¬(x=y ∨ conflict y x) := fun h => miss (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,h⟩⟩)
      exact not_or.mp h
    have xs : x∉S := fun h => (hn _ h).1 rfl
    have hi : insert x S ∈ H := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hx subset),?_⟩
      rw [coe_insert]
      letI : Std.Symm (fun x y => ¬conflict x y) := ⟨fun x y h h' => h (sym _ _ h')⟩
      apply clean.insert_of_symm
      exact fun y hy _ h => (hn y hy).2 (sym _ _ h)
    have h := maximal _ hi
    rw [card_insert_of_notMem xs] at h
    omega
  refine ⟨S,subset,clean,?_⟩
  have bound := sum_le_sum (fun x (hx : x∈S) => degree x (subset hx))
  exact (card_le_card cover).trans (card_biUnion_le.trans (by simpa [N,Nat.mul_comm] using bound))

def distanceCollisions {α β γ : Type*} (A : Finset α) (B : Finset β) (L : α → β → γ) :=
  ∑ p ∈ A ×ˢ A, ((B ×ˢ B).filter (fun q => L p.1 q.1 = L p.2 q.2)).card

theorem palette_times_collisions {α β γ : Type*} [DecidableEq γ]
    (A : Finset α) (B : Finset β) (L : α → β → γ) :
    (A.card*B.card)^2 ≤ ((A ×ˢ B).image (fun p => L p.1 p.2)).card * distanceCollisions A B L := by
  let P := A ×ˢ B
  let f (p : α × β) := L p.1 p.2
  let D := P.image f
  let fibre (d : γ) := P.filter (fun p => f p=d)
  let Q := (P ×ˢ P).filter (fun q => f q.1=f q.2)
  have total : P.card = ∑ d ∈ D, (fibre d).card :=
    card_eq_sum_card_fiberwise (fun x h => mem_image_of_mem _ h)
  have energy : Q.card = ∑ d ∈ D, (fibre d).card^2 := by
    rw [card_eq_sum_card_fiberwise (s:=Q) (t:=D) (f:=fun p => f p.1) (fun p hp =>
      mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1)]
    apply sum_congr rfl
    intro d _
    rw [pow_two,←card_product]
    congr 1
    ext p
    simp only [Q,fibre,mem_product,mem_filter]
    grind
  have byRows : Q.card = distanceCollisions A B L := by
    let E := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter (fun x => L x.1.1 x.2.1 = L x.1.2 x.2.2)
    have swap : Q.card=E.card := by
      apply card_equiv (Equiv.prodProdProdComm α β α β)
      intro p
      obtain ⟨⟨a,x⟩,b,y⟩ := p
      simp [Q,E,P,f,and_assoc,and_left_comm,and_comm]
    rw [swap]
    simp only [E,distanceCollisions,card_eq_sum_ones,sum_filter,sum_product]
    repeat' apply sum_congr rfl <;> intro _ _
    split <;> rename_i h <;> simp [h]
  have cs := sum_mul_sq_le_sq_mul_sq (R:=ℕ) D (fun _ => 1) (fun d => (fibre d).card)
  change (A.card*B.card)^2 ≤ D.card * distanceCollisions A B L
  rw [←byRows,energy,←card_product]
  change P.card^2 ≤ _
  rw [total]
  simpa using cs

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem monotone_grid_visits {n s : ℕ} (T : Finset (ℕ×ℕ)) (hs : 0 < s)
    (lim : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    (ord : ∀ p ∈ T, ∀ q ∈ T, p.1 ≤ q.1 → p.2 ≤ q.2) :
    (T.image (fun p => (p.1/s,p.2/s))).card ≤ 2*(n/s+1) := by
  let cells := T.image (fun p => (p.1/s,p.2/s))
  change cells.card ≤ _
  calc cells.card ≤ (range (2*(n/s+1))).card := by
         apply card_le_card_of_injOn (fun p : ℕ×ℕ => p.1+p.2)
         · intro p hp
           obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
           have a := Nat.div_le_div_right (lim v hv).1.le (c:=s)
           have b := Nat.div_le_div_right (lim v hv).2.le (c:=s)
           exact mem_range.mpr (by dsimp; omega)
         · intro p hp q hq eq
           obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
           obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
           dsimp at eq ⊢
           rcases le_total v.1 w.1 with h|h
           · have a := Nat.div_le_div_right h (c:=s)
             have b := Nat.div_le_div_right (ord _ hv _ hw h) (c:=s)
             exact Prod.ext (by omega) (by omega)
           · have a := Nat.div_le_div_right h (c:=s)
             have b := Nat.div_le_div_right (ord _ hw _ hv h) (c:=s)
             exact Prod.ext (by omega) (by omega)
       _ = _ := card_range _

private theorem grid_cell_size (T : Finset (ℕ×ℕ)) (s : ℕ) (hs : 0 < s) (p : ℕ×ℕ) :
    (T.filter (fun q => (q.1/s,q.2/s)=(p.1/s,p.2/s))).card ≤ s*s := by
  let block (i : ℕ) := Ico (i*s) (i*s+s)
  have mem (a b : ℕ) (eq : a/s=b/s) : a∈block (b/s) := by
    rw [←eq]; apply mem_Ico.mpr
    exact ⟨Nat.div_mul_le_self _ _,by
      have h := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (a/s))
      nlinarith only [h]⟩
  have sub : T.filter (fun q => (q.1/s,q.2/s)=(p.1/s,p.2/s)) ⊆ block (p.1/s) ×ˢ block (p.2/s) := by
    intro q h
    have eq := Prod.ext_iff.mp (mem_filter.mp h).2
    exact mem_product.mpr ⟨mem _ _ eq.1,mem _ _ eq.2⟩
  simpa [block] using card_le_card sub

def gridHit (L : ℕ → ℕ → ℝ) (p c : ℕ×ℕ) := L c.1 p.1=L c.2 p.2

theorem grid_hits_order {n} {L : ℕ → ℕ → ℝ}
    (inc : ∀ i < n, StrictMonoOn (L i) (range n : Finset ℕ))
    {p q c : ℕ×ℕ} (pc : p∈range n ×ˢ range n) (qc : q∈range n ×ˢ range n)
    (hc : c∈range n ×ˢ range n) (hp : gridHit L p c) (hq : gridHit L q c) :
    (p.1 ≤ q.1 ↔ p.2 ≤ q.2) ∧ (p.1 < q.1 ↔ p.2 < q.2) := by
  obtain ⟨p₁,p₂⟩ := mem_product.mp pc
  obtain ⟨q₁,q₂⟩ := mem_product.mp qc
  obtain ⟨c₁,c₂⟩ := mem_product.mp hc
  have i := inc c.1 (mem_range.mp c₁)
  have j := inc c.2 (mem_range.mp c₂)
  change L c.1 p.1=L c.2 p.2 at hp
  change L c.1 q.1=L c.2 q.2 at hq
  constructor
  · rw [←i.le_iff_le p₁ q₁,←j.le_iff_le p₂ q₂,hp,hq]
  · rw [←i.lt_iff_lt p₁ q₁,←j.lt_iff_lt p₂ q₂,hp,hq]

theorem ordered_grid_energy (n s : ℕ) (hs : 0 < s) (L : ℕ → ℕ → ℝ)
    (inc : ∀ i < n, StrictMonoOn (L i) (range n : Finset ℕ))
    (inj : ∀ j < n, Set.InjOn (fun i => L i j) (range n : Finset ℕ))
    (cap : ∀ (G C : Finset (ℕ×ℕ)), G⊆range n ×ˢ range n → C⊆range n ×ˢ range n →
      G.card=3 → (∀ p ∈ G, p.1≠p.2) → (∀ c ∈ C, ∀ p ∈ G, gridHit L p c) → C.card ≤ 4) :
    distanceCollisions (range n) (range n) L ≤ n^2*(4*(n/s+1)+1+4*s^4) := by
  let V := (range n) ×ˢ (range n)
  let P := V.filter (fun p => p.1≠p.2)
  let cell := fun p : ℕ×ℕ => (p.1/s,p.2/s)
  have vc : V.card=n^2 := by simp [V,pow_two]
  have pc : P.card ≤ n^2 := (card_le_card (filter_subset ..)).trans_eq vc
  have bound := triple_incidence_bound P V (gridHit L) cell (2*(n/s+1)) (s*s) 4
    (fun c hc => monotone_grid_visits _ hs (fun p hp => by
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
      exact ⟨mem_range.mp a,mem_range.mp b⟩) (fun p hp q hq =>
      (grid_hits_order inc (mem_filter.mp (mem_filter.mp hp).1).1 (mem_filter.mp (mem_filter.mp hq).1).1
        hc (mem_filter.mp hp).2 (mem_filter.mp hq).2).1.mp))
    (fun p _ => grid_cell_size P s hs p) (by
      intro p hp q hq r hr pq pr qr
      let G : Finset (ℕ×ℕ) := {p,q,r}
      have sub : G ⊆ P := by simpa [G,insert_subset_iff] using And.intro hp (And.intro hq hr)
      apply cap G _ (sub.trans (filter_subset ..)) (filter_subset ..) (by simp [G,pq,pr,qr])
        (fun a ha => (mem_filter.mp (sub ha)).2)
      intro c hc a ha
      obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hc
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> assumption)
  let D := V.filter (fun p => p.1=p.2)
  have dc : D.card ≤ n := by
    apply le_trans _ (card_range n).le
    apply card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
    intro p hp q hq eq
    exact Prod.ext eq ((mem_filter.mp hp).2.symm.trans (eq.trans (mem_filter.mp hq).2))
  have diag (p) (hp : p∈D) : (V.filter (gridHit L p)).card ≤ n := by
    apply (card_le_card (fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1,?_⟩)).trans dc
    have rr := (mem_filter.mp hp).2
    have hit := (mem_filter.mp hc).2
    change L c.1 p.1=L c.2 p.2 at hit
    rw [←rr] at hit
    have j := (mem_product.mp (mem_filter.mp hp).1).1
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hc).1
    exact inj _ (mem_range.mp j) a b hit
  have diagTotal : (∑ c ∈ V, (D.filter (gridHit L · c)).card) ≤ n^2 := by
    have total := sum_cap D (fun p => (V.filter (gridHit L p)).card) n diag
    rw [show n^2=n*n by ring]
    apply le_trans _ (total.trans (Nat.mul_le_mul_right n dc))
    simp only [card_eq_sum_ones,sum_filter]; rw [sum_comm]
  have split (c : ℕ×ℕ) : (V.filter (gridHit L · c)).card =
      (P.filter (gridHit L · c)).card+(D.filter (gridHit L · c)).card := by
    have h := card_filter_add_card_filter_not (s:=V.filter (gridHit L · c)) (fun p => p.1=p.2)
    simpa only [P,D,filter_filter,and_comm,add_comm] using h.symm
  change (∑ c ∈ V, (V.filter (gridHit L · c)).card) ≤ _
  rw [sum_congr rfl (fun c (_ : c∈V) => split c),sum_add_distrib]
  rw [vc] at bound
  have boost := Nat.mul_le_mul_right ((s*s)^2*4) pc
  nlinarith only [bound,diagTotal,boost]

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

def chainLabel {X} (H : AcuteChain X) (n i j : ℕ) := dist (H.P i) (H.P (n+j))

theorem conic_chain_energy {X} (H : AcuteChain X) (f : Quad) (noLine : ¬f.hasLine)
    (noCircle : ¬f.hasCircle) (zero : ∀ i < H.ell, f.atPoint (H.P i)=0) (n s : ℕ)
    (length : 2*n ≤ H.ell) (hs : 0 < s) :
    distanceCollisions (range n) (range n) (chainLabel H n) ≤ n^2*(4*(n/s+1)+1+4*s^4) := by
  let L := chainLabel H n
  have inc (i) (hi : i < n) : StrictMonoOn (L i) (range n : Finset ℕ) := by
    intro a ha b hb ab
    have bl := mem_range.mp hb
    exact H.far_right (by omega : i ≤ n+a) (by omega : n+a < n+b) (by omega)
  have inj (j) (hj : j < n) : Set.InjOn (fun i => L i j) (range n : Finset ℕ) := by
    apply StrictAntiOn.injOn
    intro a ha b hb ab
    have bl := mem_range.mp hb
    simpa only [L,chainLabel,dist_comm (H.P (n+j))] using
      H.far_left ab (by omega : b ≤ n+j) (by omega)
  apply ordered_grid_energy n s hs L inc inj
  intro G C subG subC size off hit
  by_cases ne : C.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨c₀,hc₀⟩ := ne
  have ord (p) (hp : p∈G) (q) (hq : q∈G) := grid_hits_order inc (subG hp) (subG hq) (subC hc₀)
    (hit _ hc₀ _ hp) (hit _ hc₀ _ hq)
  have injG : Set.InjOn Prod.fst (G : Set (ℕ×ℕ)) := by
    intro p hp q hq eq
    exact Prod.ext eq (le_antisymm ((ord p hp q hq).1.mp eq.le) ((ord q hq p hp).1.mp eq.ge))
  let U := G.image Prod.fst
  have cu : U.card=3 := (card_image_of_injOn injG).trans size
  let e := U.orderEmbOfFin cu
  choose! pair member fst using fun i : Fin 3 => mem_image.mp (show e i∈U from U.orderEmbOfFin_mem cu i)
  let u := fun i : Fin 3 => n+(pair i).1
  let v := fun i : Fin 3 => n+(pair i).2
  have first : StrictMono (fun i : Fin 3 => (pair i).1) := by
    intro i j ij
    change (pair i).1 < (pair j).1
    rw [fst i,fst j]
    exact e.strictMono ij
  have second : StrictMono (fun i : Fin 3 => (pair i).2) := fun i j ij =>
    (ord _ (member i) _ (member j)).2.mp (first ij)
  have limp (i : Fin 3) := mem_product.mp (subG (member i))
  have lu : u 2 < H.ell := by have := mem_range.mp (limp 2).1; dsimp only [u]; omega
  have lv : v 2 < H.ell := by have := mem_range.mp (limp 2).2; dsimp only [v]; omega
  apply ordered_conic_codegree H f noLine noCircle C u v
    (fun i j h => Nat.add_lt_add_left (first h) _) (fun i j h => Nat.add_lt_add_left (second h) _) lu lv
    (fun eq => off _ (member 0) (Nat.add_left_cancel eq))
  · intro c hc
    obtain ⟨a,b⟩ := mem_product.mp (subC hc)
    have ca := mem_range.mp a; have cb := mem_range.mp b
    exact ⟨by omega,by omega,zero _ (by omega),zero _ (by omega)⟩
  · exact fun c hc i => hit c hc (pair i) (member i)

theorem chain_distance_budget {X} (H : AcuteChain X) {n : ℕ} (len : 2*n ≤ H.ell)
    (rank : (distances X).card ≤ X.card) :
    (n*n)^2 ≤ X.card*distanceCollisions (range n) (range n) (chainLabel H n) := by
  let palette := (range n ×ˢ range n).image (fun p => chainLabel H n p.1 p.2)
  have sub : palette⊆distances X := by
    intro t ht
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hi,hj⟩ := mem_product.mp h
    have a := mem_range.mp hi; have b := mem_range.mp hj
    apply mem_erase.mpr
    refine ⟨dist_ne_zero.mpr (fun eq => ?_),?_⟩
    · have same := H.injective (mem_range.mpr (by omega : i < H.ell)) (mem_range.mpr (by omega : n+j < H.ell)) eq
      omega
    · exact mem_image.mpr ⟨(H.P i,H.P (n+j)),mem_product.mpr ⟨H.mem _ (by omega),H.mem _ (by omega)⟩,rfl⟩
  have budget := palette_times_collisions (range n) (range n) (chainLabel H n)
  simp only [card_range] at budget
  exact budget.trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans rank))

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

def sqDist (p q : ℂ) := dist p q ^ 2
def pinned (S : Finset ℂ) (p : ℂ) := image (sqDist p) S
def sqLengths (S T : Finset ℂ) := image (fun (z : ℂ × ℂ) => sqDist z.1 z.2) (S ×ˢ T)
def pairSq (e : Sym2 ℂ) := pairLength e ^ 2
def sqMult (S : Finset ℂ) (u : ℝ) := (S.sym2.filter (pairSq · = u)).card
@[simp] theorem pairSq_mk (p q : ℂ) : pairSq s(p,q) = sqDist p q := rfl
theorem sq_mem {X Y : Finset ℂ} {p q : ℂ} (hp : p ∈ X) (hq : q ∈ Y) : sqDist p q ∈ sqLengths X Y := by
  unfold sqLengths
  apply Finset.mem_image.mpr
  exact ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩

structure BoundedFailureCounts (X : Finset ℂ) (b : ℕ) : Prop where
  count : (sqLengths X X).card ≤ X.card
  popular : ∃ E : Finset ℝ, E.card ≤ b ∧
    ∀ t ∈ sqLengths X X, t ≠ 0 → t ∉ E → X.card < sqMult X t

theorem BoundedFailureCounts.similarity {X : Finset ℂ} {b : ℕ} (old : BoundedFailureCounts X b)
    (f : ℂ → ℂ) (c : ℝ) (inj : Function.Injective f)
    (scale : ∀ p q, sqDist (f p) (f q)=c*sqDist p q) : BoundedFailureCounts (X.image f) b := by
  have cpos : 0 < c := by
    have positive : 0 < sqDist (f 0) (f 1) :=
      sq_pos_of_pos (dist_pos.mpr (inj.ne (zero_ne_one : (0:ℂ) ≠ 1)))
    simpa only [scale,show sqDist 0 1=1 by norm_num [sqDist],mul_one] using positive
  have labels : sqLengths (X.image f) (X.image f) = (sqLengths X X).image (c*·) := by
    simp only [sqLengths,←prodMap_image_product,image_image]
    apply image_congr
    intro e _
    exact scale e.1 e.2
  have tally (u : ℝ) : sqMult (X.image f) (c*u)=sqMult X u := by
    have maps (e : Sym2 ℂ) : pairSq (e.map f)=c*pairSq e :=
      e.ind (fun a b => scale a b)
    simp only [sqMult,sym2_image,filter_image,maps,mul_right_inj' cpos.ne',
      card_image_of_injective _ (Sym2.map.injective inj)]
  obtain ⟨E,small,pop⟩ := old.popular
  have nx := card_image_of_injective X inj
  refine ⟨?_,E.image (c*·),card_image_le.trans small,?_⟩
  · rw [labels,nx]
    exact card_image_le.trans old.count
  · intro v hv nz out
    rw [labels] at hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [tally,nx]
    exact pop u hu (fun h => nz (by rw [h,mul_zero]))
      (fun inside => out (mem_image_of_mem (c*·) inside))

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

structure Rim (H : EarlierSections) (I : Finset ℕ) (a : ℝ) : Prop where
  nonempty : I.Nonempty
  valid : I ⊆ range H.L
  radius : ∀ i ∈ I, H.R i=a

def Ranked (H : EarlierSections) (I : Finset ℕ) : Prop :=
  (I.image H.z / I.image H.z).card ≤ (2*H.K*H.D)^2*(I.image H.z).card

theorem Rim.pos {H I a} (h : Rim H I a) : 0 < a :=
  let ⟨i,hi⟩ := h.nonempty
  (h.radius i hi) ▸ H.points.1 i (mem_range.mp (h.valid hi))

theorem Rim.phases {H I a} (h : Rim H I a) : (I.image H.z).card=I.card := by
  apply card_image_of_injOn
  intro i hi j hj eq
  apply H.points.2 (h.valid hi) (h.valid hj)
  simp only [h.radius i hi,h.radius j hj,eq]

theorem phase_card_le_twice_image (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (A : Finset Circle) :
    A.card ≤ (A.image (table a b)).card*2 := by
  let code (z : Circle) := (table a b z,decide (0 ≤ (z:ℂ).im))
  have inj : Function.Injective code := by
    intro x y eq
    obtain ⟨distance,side⟩ := Prod.mk.inj eq
    change decide (0 ≤ (x:ℂ).im) = decide (0 ≤ (y:ℂ).im) at side
    have same : (0 ≤ (x:ℂ).im) ↔ (0 ≤ (y:ℂ).im) := decide_eq_decide.mp side
    have re : (x:ℂ).re=(y:ℂ).re := by
      unfold table at distance
      have product : (2*a*b)*((x:ℂ).re-(y:ℂ).re)=0 := by linear_combination -distance
      exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (by positivity))
    apply Subtype.ext
    apply Complex.ext re
    have n1 := Circle.normSq_coe x; have n2 := Circle.normSq_coe y
    simp only [Complex.normSq_apply,re] at n1 n2
    have factors : ((x:ℂ).im-(y:ℂ).im)*((x:ℂ).im+(y:ℂ).im)=0 := by linear_combination n1 - n2
    rcases mul_eq_zero.mp factors with h|h
    · exact sub_eq_zero.mp h
    · by_cases h₀ : 0 ≤ (x:ℂ).im
      · linarith [same.mp h₀]
      · have := mt same.mpr h₀; linarith
  have bound : A.card ≤ (A.image (table a b) ×ˢ (univ : Finset Bool)).card :=
    card_le_card_of_injOn code (fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩) inj.injOn
  simpa using bound

theorem angle_image {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    ((I.image H.z / J.image H.z).image (table a b))=palette H.R H.z I J := by
  ext t
  constructor
  · intro h
    obtain ⟨u,mem,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_div.mp mem
    obtain ⟨i,ii,rfl⟩ := mem_image.mp hx
    obtain ⟨j,jj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨ii,jj⟩,by dsimp; rw [hi.radius i ii,hj.radius j jj]⟩
  · intro h
    obtain ⟨⟨i,j⟩,mem,rfl⟩ := mem_image.mp h
    obtain ⟨ii,jj⟩ := mem_product.mp mem
    exact mem_image.mpr ⟨_,Finset.div_mem_div (mem_image_of_mem H.z ii) (mem_image_of_mem H.z jj),
      by dsimp; rw [hi.radius i ii,hj.radius j jj]⟩

theorem quotient_bound {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    (I.image H.z / J.image H.z).card ≤ (palette H.R H.z I J).card*2 := by
  rw [←angle_image hi hj]
  exact phase_card_le_twice_image a b hi.pos hj.pos _

theorem palette_left {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    I.card ≤ (palette H.R H.z I J).card*2 := by
  rw [←hi.phases]
  exact (card_le_card_div_right (hj.nonempty.image _)).trans (quotient_bound hi hj)

theorem palette_right {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    J.card ≤ (palette H.R H.z I J).card*2 := by
  rw [←hj.phases]
  exact (card_le_card_div_left (hi.nonempty.image _)).trans (quotient_bound hi hj)

theorem palette_swap {H : EarlierSections} {I J : Finset ℕ} :
    palette H.R H.z J I = palette H.R H.z I J := by
  have transpose (I J : Finset ℕ) : palette H.R H.z I J ⊆ palette H.R H.z J I := by
    rintro t h
    obtain ⟨⟨i,j⟩,pair,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_product.mp pair
    apply mem_image.mpr
    refine ⟨(j,i),mem_product.mpr ⟨b,a⟩,?_⟩
    dsimp only [table]
    have conj : H.z j / H.z i = (H.z i / H.z j)⁻¹ := by simp
    rw [conj,Circle.coe_inv_eq_conj,Complex.conj_re]; ring
  exact Subset.antisymm (transpose ..) (transpose ..)

theorem angularRank {H I J a b w} (hi : Rim H I a) (hj : Rim H J b)
    (di : w ≤ H.D*I.card) (dj : w ≤ H.D*J.card) (good : (palette H.R H.z I J).card ≤ H.K*w) :
    Ranked H I := by
  let A := I.image H.z
  let B := J.image H.z
  have bd : (A/B).card ≤ (2*H.K)*w :=
    (quotient_bound hi hj).trans (by nlinarith only [Nat.mul_le_mul_right 2 good])
  have estimate := (ruzsa_triangle_inequality_div_div_div A B A).trans (Nat.mul_le_mul bd bd)
  have dens : w*w ≤ (H.D*A.card)*(H.D*B.card) := by
    simpa only [A,B,hi.phases,hj.phases] using Nat.mul_le_mul di dj
  have res := Nat.mul_le_mul_left ((2*H.K)^2) dens
  apply Nat.le_of_mul_le_mul_right (c:=B.card) _ (card_pos.mpr (hj.nonempty.image H.z))
  change (A/A).card*B.card ≤ (2*H.K*H.D)^2*A.card*B.card
  nlinarith only [estimate,res]

end
end Erdos132

namespace Erdos132
theorem single_ranked (H : EarlierSections) (i : ℕ) : Ranked H {i} := by
  classical
  have k := H.positive.2.2.2.1
  have m := H.positive.2.2.2.2
  have d : 1 ≤ H.D := by have bound := H.constants.2.2.2.2.1; omega
  have enough : 1 ≤ (2*H.K*H.D)^2 := Nat.pow_pos (by positivity)
  simpa [Ranked] using enough
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

theorem sq_formula (p z : ℂ) :
    sqDist p z = ‖p‖^2+‖z‖^2-2*(conj p*z).re := by
  simp only [sqDist,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem circle_degree (S : Finset ℂ) (R : ℝ) (rad : ∀ x ∈ S, ‖x‖=R) (p : ℂ)
    (hp : p≠0) (t : ℝ) : (S.filter fun x => sqDist p x=t).card ≤ 2 := by
  let D := S.filter fun x => sqDist p x=t
  have spheres (x : ℂ) (h : x ∈ D) : dist x p = Real.sqrt t ∧ dist x 0 = R := by
    obtain ⟨member,hx⟩ := mem_filter.mp h
    rw [←hx,sqDist,Real.sqrt_sq dist_nonneg,dist_comm x p,dist_zero_right]
    exact ⟨rfl,rad x member⟩
  by_contra! large
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp large
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    Complex.finrank_real_complex hp ab (spheres _ ha).1 (spheres _ hb).1 (spheres _ hc).1
      (spheres _ ha).2 (spheres _ hb).2 (spheres _ hc).2 with u | u
  · exact ac u.symm
  · exact bc u.symm

theorem circle_pins (S : Finset ℂ) (R : ℝ) (rad : ∀ x ∈ S, ‖x‖=R) (p : ℂ) (hp : p≠0) :
    S.card ≤ (pinned S p).card*2 := by
  rw [card_eq_sum_card_image (sqDist p) S]
  exact sum_cap _ _ _ (fun t _ => circle_degree S R rad p hp t)

def phase (x : ℂ) := Circle.exp (Complex.arg x)
def unitRim (X : Finset ℂ) := X.filter (fun p => ‖p‖=1)

end
end Erdos132
end

section

namespace Erdos132
open Polynomial
open scoped ComplexConjugate
noncomputable section

theorem affine_circle_five (S : Finset ℂ) (a b c : ℂ)
    (unit : ∀ z ∈ S, z ≠ 0 ∧ conj z=z⁻¹)
    (imageUnit : ∀ z ∈ S, (a*z+b*conj z+c)*conj (a*z+b*conj z+c)=1) :
    S.card ≤ 4 ∨ (a=0 ∧ b=0) ∨ (c=0 ∧ (a=0 ∨ b=0)) := by
  classical
  let u := a*conj b
  let v := a*conj c+c*conj b
  let d := a*conj a+b*conj b+c*conj c-1
  let p : Polynomial ℂ := C u*X^4 + C v*X^3 + C d*X^2 + C (conj v)*X + C (conj u)
  by_cases nz : p ≠ 0
  · left
    apply (card_le_degree_of_subset_roots (p:=p) ?_).trans
    · dsimp only [p]; compute_degree
    · intro z hz
      obtain ⟨hn,inv⟩ := unit z hz
      have eq := imageUnit z hz
      simp only [map_add,map_mul,Complex.conj_conj] at eq
      rw [inv] at eq
      apply (mem_roots nz).mpr
      change p.eval z=0
      simp only [p,eval_add,eval_mul,eval_C,eval_pow,eval_X,u,v,d,map_add,map_mul,Complex.conj_conj]
      field_simp [hn] at eq
      linear_combination eq
  · have zero := not_ne_iff.mp nz
    have hu := congrArg (fun q : Polynomial ℂ => q.coeff 4) zero
    have hv := congrArg (fun q : Polynomial ℂ => q.coeff 3) zero
    simp [p,coeff_C_mul,coeff_X_pow] at hu hv
    change a*conj b=0 at hu
    change a*conj c+c*conj b=0 at hv
    rcases mul_eq_zero.mp hu with ha|hb
    · rw [ha,zero_mul,zero_add,mul_eq_zero] at hv
      rcases hv with hc|hb
      · exact Or.inr (Or.inr ⟨hc,Or.inl ha⟩)
      · exact Or.inr (Or.inl ⟨ha,by simpa using hb⟩)
    · have hb' : b=0 := by simpa using hb
      rw [hb,mul_zero,add_zero,mul_eq_zero] at hv
      rcases hv with ha|hc
      · exact Or.inr (Or.inl ⟨ha,hb'⟩)
      · exact Or.inr (Or.inr ⟨by simpa using hc,Or.inr hb'⟩)

private theorem three_unit_zeros {S : Finset ℂ} (many : 2 < S.card)
    (unit : ∀ z ∈ S, ‖z‖=1) (u v c : ℂ)
    (roots : ∀ z ∈ S, u*z+v*conj z+c=0) : u=0 ∧ v=0 ∧ c=0 := by
  let p : Polynomial ℂ := C u*X^2+C c*X+C v
  have eq : p=0 := by
    by_contra nz
    have cap : S.card ≤ p.natDegree := card_le_degree_of_subset_roots (by
      intro z hz
      have h := roots z hz
      have hn : z≠0 := by intro he; simpa [he] using unit z hz
      rw [←Complex.inv_eq_conj (unit z hz)] at h
      field_simp [hn] at h
      apply (mem_roots nz).mpr
      change p.eval z=0
      simp only [p,eval_add,eval_mul,eval_pow,eval_C,eval_X]
      linear_combination h)
    have degree : p.natDegree ≤ 2 := by dsimp only [p]; compute_degree
    omega
  have hu := congrArg (fun q : Polynomial ℂ => q.coeff 2) eq
  have hv := congrArg (fun q : Polynomial ℂ => q.coeff 0) eq
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) eq
  simpa [p,coeff_C_mul,coeff_X_pow] using And.intro hu (And.intro hv hc)

theorem affine_phase_table_bound (S : Finset ℂ) (u v δ a b c : ℂ)
    (nonzero : u≠0) (different : δ≠0 ∨ ‖u‖≠‖v‖)
    (unit : ∀ z ∈ S, ‖z‖=1) (imageUnit : ∀ z ∈ S, ‖a*z+b*conj z+c‖=1)
    (equation : ∀ z ∈ S, u*z+conj u*conj z -
      (v*(a*z+b*conj z+c)+conj v*conj (a*z+b*conj z+c))=δ) : S.card ≤ 4 := by
  by_contra! many
  have phase (z : ℂ) (hz : z ∈ S) : z≠0 ∧ conj z=z⁻¹ :=
    ⟨by intro eq; simpa [eq] using unit z hz,(Complex.inv_eq_conj (unit z hz)).symm⟩
  have sphere (z : ℂ) (hz : z ∈ S) := imageUnit z hz
  obtain small | flat | pure := affine_circle_five S a b c phase (fun z hz => by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,sphere z hz]; norm_num)
  · omega
  · obtain ⟨rfl,rfl⟩ := flat
    have h := three_unit_zeros (by omega : 2 < S.card) unit u (conj u) (-(v*c+conj v*conj c)-δ)
      (fun z hz => by have he := equation z hz; simp only [zero_mul,zero_add] at he; linear_combination he)
    exact nonzero h.1
  · obtain ⟨rfl,ha|hb⟩ := pure
    · subst a
      have h := three_unit_zeros (by omega : 2 < S.card) unit (u-conj v*conj b) (conj u-v*b) (-δ)
        (fun z hz => by
          have he := equation z hz
          simp only [zero_mul,zero_add,add_zero,map_mul,Complex.conj_conj] at he
          linear_combination he)
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have nb : ‖b‖=1 := by simpa [norm_mul,unit z hz] using sphere z hz
      have same := congrArg norm (sub_eq_zero.mp h.1)
      simp [norm_mul,nb] at same
      exact different.elim (fun hn => hn (neg_eq_zero.mp h.2.2)) (fun hn => hn same)
    · subst b
      have h := three_unit_zeros (by omega : 2 < S.card) unit (u-v*a) (conj u-conj v*conj a) (-δ)
        (fun z hz => by
          have he := equation z hz
          simp only [zero_mul,add_zero,map_mul] at he
          linear_combination he)
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have na : ‖a‖=1 := by simpa [norm_mul,unit z hz] using sphere z hz
      have same := congrArg norm (sub_eq_zero.mp h.1)
      simp [norm_mul,na] at same
      exact different.elim (fun hn => hn (neg_eq_zero.mp h.2.2)) (fun hn => hn same)

theorem two_unit_equations (T : Finset (ℂ × ℂ)) (u v h k δ ε : ℂ)
    (nu : u≠0) (different : δ≠0 ∨ ‖u‖≠‖v‖)
    (independent : v*conj k-k*conj v≠0)
    (units : ∀ p ∈ T, ‖p.1‖=1 ∧ ‖p.2‖=1)
    (one : ∀ p ∈ T, u*p.1+conj u*conj p.1-(v*p.2+conj v*conj p.2)=δ)
    (two : ∀ p ∈ T, h*p.1+conj h*conj p.1-(k*p.2+conj k*conj p.2)=ε) :
    T.card ≤ 4 := by
  classical
  let D := v*conj k-k*conj v
  let a := (u*conj k-h*conj v)/D
  let b := (conj u*conj k-conj h*conj v)/D
  let c := (ε*conj v-δ*conj k)/D
  have solve (p : ℂ × ℂ) (hp : p ∈ T) : p.2=a*p.1+b*conj p.1+c := by
    dsimp only [a,b,c]
    field_simp [show D≠0 from independent]
    dsimp only [D]
    linear_combination -(conj k)*(one p hp)+(conj v)*(two p hp)
  have inj : Set.InjOn Prod.fst (T : Set (ℂ × ℂ)) := by
    intro p hp q hq eq
    exact Prod.ext eq (by rw [solve p hp,solve q hq,eq])
  rw [← Finset.card_image_of_injOn inj]
  apply affine_phase_table_bound _ u v δ a b c nu different
  · rintro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact (units p hp).1
  · rintro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [← solve p hp]
    exact (units p hp).2
  · rintro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [← solve p hp]
    exact one p hp

theorem nonconstant_projection (T : Finset ℂ) (u v c : ℂ) (nonzero : u≠0)
    (unit : ∀ z ∈ T, ‖z‖=1) (eq : ∀ z ∈ T, u*z+v*conj z+c=0) : T.card ≤ 2 := by
  by_contra! many
  exact nonzero (three_unit_zeros many unit u v c eq).1

theorem two_unit_equations_same_side (T : Finset (ℂ × ℂ)) (u v h δ ε : ℂ)
    (diff : u≠h) (nv : v≠0) (units : ∀ p ∈ T, ‖p.1‖=1 ∧ ‖p.2‖=1)
    (one : ∀ p ∈ T, u*p.1+conj u*conj p.1-(v*p.2+conj v*conj p.2)=δ)
    (two : ∀ p ∈ T, h*p.1+conj h*conj p.1-(v*p.2+conj v*conj p.2)=ε) :
    T.card ≤ 4 := by
  classical
  let S := T.image Prod.fst
  have cap : S.card ≤ 2 := by
    apply nonconstant_projection S (u-h) (conj u-conj h) (ε-δ) (sub_ne_zero.mpr diff)
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact (units p hp).1
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      linear_combination one p hp-two p hp
  have each (z : ℂ) : (T.filter (fun p => p.1=z)).card ≤ 2 := by
    let V := T.filter (fun p => p.1=z)
    have inject : Set.InjOn Prod.snd (V : Set (ℂ × ℂ)) := fun p hp q hq h =>
      Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
    change V.card ≤ 2
    rw [← Finset.card_image_of_injOn inject]
    apply nonconstant_projection _ v (conj v) (δ-(u*z+conj u*conj z)) nv
    · intro w hw
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
      exact (units p (Finset.mem_filter.mp hp).1).2
    · intro w hw
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hp
      have he := one p hp
      rw [hz] at he
      linear_combination -he
  have count := Finset.card_eq_sum_card_fiberwise (s:=T) (t:=S) (f:=Prod.fst)
    (fun p hp => Finset.mem_image_of_mem _ hp)
  rw [count]
  have upper := Finset.sum_le_sum (fun z (_ : z ∈ S) => each z)
  simpa using upper.trans (by simpa using Nat.mul_le_mul_right 2 cap)

end
end Erdos132
end
