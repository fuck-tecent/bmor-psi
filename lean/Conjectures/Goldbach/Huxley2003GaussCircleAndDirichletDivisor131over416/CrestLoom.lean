import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.BendOffGrid
import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.CrestHigh

/-!
Integer four-coordinate packet for the reciprocal pencil.
The labels record (u,v), floor(Z g(c)), floor(Z (g(c)-g(c+1/W))),
where g(c)=M v²/(L² (u+c v)). The last coordinate resolves the
third-order jet at scale 1/S. This file verifies both lattice population
hypotheses and injects every residual additive collision into Bow.Hit,
so the all-grid restricted fourth moment has no unproved geometry.
-/

/- DeckLattice -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


abbrev Deck := (ℕ × ℕ) × ℕ × ℕ

def doublet (x : Code) (i j : Fin 4) : Ray := (x i,x j)
def tile (N : Grade) (i : Fin 4) := 32*N i
def domain (N : Grade) :=
  (range (tile N 0) ×ˢ range (tile N 1)) ×ˢ range (tile N 2) ×ˢ range (tile N 3)
def tune (N : Grade) (x : Code) (p : Deck) :=
  hRay (grid (tile N 0) p.1.1) (grid (tile N 1) p.1.2) (doublet x 0 1) *
  hRay (grid (tile N 2) p.2.1) (grid (tile N 3) p.2.2) (doublet x 2 3)
def bump (N : Grade) : Code := fun i => 8*(N i:ℤ)

theorem tune_unit (N : Grade) (x : Code) (p : Deck) : ‖tune N x p‖=1 := by
  simp [tune,hRay,norm_e]

theorem tune_zero (N : Grade) (p : Deck) : tune N 0 p=1 := by
  simp [tune,hRay,doublet,e]

theorem tune_add (N : Grade) (x y : Code) (p : Deck) :
    tune N (x+y) p=tune N x p*tune N y p := by
  have h (i j : Fin 4) : doublet (x+y) i j=doublet x i j+doublet y i j := rfl
  simp only [tune,h,←hRay_mul]
  ring

theorem tune_shift (N : Grade) (x y z : Code) (p : Deck) :
    tune N x p * conj (tune N y p)=tune N (x+z) p * conj (tune N (y+z) p) := by
  have hh : tune N z p * conj (tune N z p)=1 := by
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,tune_unit]
  rw [tune_add,tune_add,map_mul,mul_mul_mul_comm,hh,mul_one]

theorem bump_bounds {N : Grade} (hp : ∀ i,0< N i) {x : Code} (hx : Within N 8 x) (i j) :
    noWrap (tile N i) (tile N j) (doublet (x+bump N) i j) := by
  have h1 := hx i
  have h2 := hx j
  have h3 := hp i
  have h4 := hp j
  simp only [noWrap,doublet,Pi.add_apply,bump,tile]
  omega

theorem tune_pair {N : Grade} {x y : Code}
    (hx : ∀ i j,noWrap (tile N i) (tile N j) (doublet x i j))
    (hy : ∀ i j,noWrap (tile N i) (tile N j) (doublet y i j))
    (hne : x≠y) :
    ∑ p ∈ domain N,tune N x p * conj (tune N y p) = 0 := by
  let H := fun i j (u : Code) (p : ℕ × ℕ) =>
    hRay (grid (tile N i) p.1) (grid (tile N j) p.2) (doublet u i j)
  let S := fun i j => ∑ p ∈ range (tile N i) ×ˢ range (tile N j),
      H i j x p*conj (H i j y p)
  have hs (i j) : S i j = if doublet x i j=doublet y i j then
      (tile N i:ℂ)*(tile N j) else 0 := by
    unfold S H
    rw [sum_product]
    exact hRay_pair (hx i j) (hy i j)
  have he : (∑ p ∈ domain N,tune N x p * conj (tune N y p))=S 0 1*S 2 3 := by
    unfold S
    rw [sum_mul_sum,domain,sum_product]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    simp only [tune,map_mul,H]
    ring
  rw [he,hs,hs]
  split_ifs with h1 h2 <;> simp
  exfalso
  apply hne
  simp only [doublet,Prod.mk.injEq] at h1 h2
  ext i
  fin_cases i
  · exact h1.1
  · exact h1.2
  · exact h2.1
  · exact h2.2

def lattice (N : Grade) (hp : ∀ i,0< N i) : Plane Deck Code where
  P := domain N
  tone := tune N
  good := Within N 8
  size := by
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    rw [Nat.one_le_iff_ne_zero]
    simp only [domain,card_product,card_range,tile]
    positivity
  unit := tune_unit N
  zero := tune_zero N
  add := tune_add N
  orth := by
    intro n m hn hm h
    simp_rw [tune_shift N n m (bump N)]
    exact tune_pair (bump_bounds hp hn) (bump_bounds hp hm)
      (fun he => h (add_right_cancel he))

theorem lattice_room (N : Grade) (hp : ∀ i,0< N i) : Jet.Room (lattice N hp) N :=
  ⟨fun _ h => h⟩


end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomBase -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


def quartet {τ : Type*} (x y z w : τ) (i : Fin 4) :=
  if i=0 then x else if i=1 then y else if i=2 then z else w

structure Loom where
  M : ℕ
  L : ℕ
  Z : ℕ
  S : ℕ
  W : ℕ
  length : 1≤ L
  long : L≤ M
  budget : 1≤ Z
  depth : 1≤ S
  gridCount : 1≤ W
  gradual : Z≤ S^2
  balance : S^2≤ 4*Z
  spread : S*L≤ M*W
  tight : M*W≤ 2*S*L

namespace Loom
variable (a : Loom)

def α := a.L/((a.M:ℝ)*a.W)
def grade : Grade := quartet (2*a.M) (2*a.L) (32*a.Z) (10^4*a.S)
def left (i : ℕ) := (i:ℝ)/a.W
def right (i : ℕ) := (i+1:ℝ)/a.W
def wide (c : ℝ) (x : Ray) := baseLine c x/a.M
def high (x : Ray) := (x.2:ℝ)/a.L
def slope (c : ℝ) (x : Ray) := a.high x/a.wide c x
def phase (c : ℝ) (x : Ray) := 64*tilt a.M a.L c x
def fall (i : ℕ) (x : Ray) := a.phase (a.left i) x-a.phase (a.right i) x
def mark (i : ℕ) (x : Ray) := ⌊a.Z*a.phase (a.left i) x⌋₊
def slip (i : ℕ) (x : Ray) := ⌊a.Z*a.fall i x⌋₊
def label (i : ℕ) (x : Ray) : Code := quartet x.1 x.2 (a.mark i x) (a.slip i x)
def Box (x : Ray) := RayBox a.M a.L x

def axis (i : Fin 4) : Code →+ ℝ where
  toFun x := (x i:ℝ)
  map_zero' := by simp
  map_add' := by simp

def source (c : ℝ) : Jet Code where
  a := (a.M:ℝ)⁻¹ • (axis 0 + c • axis 1)
  b := (a.L:ℝ)⁻¹ • axis 1
  c := (a.Z:ℝ)⁻¹ • axis 2
  d := ((a.Z:ℝ)*a.α)⁻¹ • axis 3

theorem full : 1≤ a.M := a.length.trans a.long
theorem hm : (1:ℝ)≤ a.M := by exact_mod_cast a.full
theorem hl : (1:ℝ)≤ a.L := by exact_mod_cast a.length
theorem hs : (1:ℝ)≤ a.S := by exact_mod_cast a.depth
theorem hw : (1:ℝ)≤ a.W := by exact_mod_cast a.gridCount
theorem hz : (1:ℝ)≤ a.Z := by exact_mod_cast a.budget
theorem lm : (a.L:ℝ)≤ a.M := by exact_mod_cast a.long

theorem grid_pos (i) : 0< a.grade i := by
  have h1 := a.full
  have h2 := a.length
  have h3 := a.budget
  have h4 := a.depth
  fin_cases i
  · exact Nat.mul_pos (by decide) h1
  · exact Nat.mul_pos (by decide) h2
  · exact Nat.mul_pos (by decide) h3
  · exact Nat.mul_pos (by decide) h4

def net := lattice a.grade a.grid_pos

theorem net_card :
    (a.net.P.card:ℝ) = 32^4*2*2*32*10^4*(a.M:ℝ)*a.L*a.Z*a.S := by
  change ((domain a.grade).card:ℝ)=_
  simp only [domain,card_product,card_range,tile,grade]
  change (((32*(2*a.M) * (32*(2*a.L)) * (32*(32*a.Z) * (32*(10^4*a.S)))):ℕ):ℝ)=_
  push_cast;ring

theorem positive : 0< a.α := by
  have := a.hw
  have := a.hm
  have := a.hl
  unfold α;positivity

theorem light : a.S*a.α≤ 1 := by
  have := a.hw
  have := a.hm
  rw [α,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast a.spread

theorem heavy : 1≤ 2*a.S*a.α := by
  have := a.hw
  have := a.hm
  rw [α,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast a.tight

theorem minor : a.α≤ 1 := (le_mul_of_one_le_left a.positive.le a.hs).trans a.light

theorem load_lo : a.S≤ 8*(a.Z:ℝ)*a.α := by
  have hh : (a.S:ℝ)^2≤ 4*a.Z := by exact_mod_cast a.balance
  linarith only [mul_le_mul_of_nonneg_right hh a.positive.le,
    mul_le_mul_of_nonneg_left a.heavy (Nat.cast_nonneg (α:=ℝ) a.S)]

theorem load_hi : a.Z*a.α≤ a.S := by
  have hh : (a.Z:ℝ)≤(a.S:ℝ)^2 := by exact_mod_cast a.gradual
  linarith only [mul_le_mul_of_nonneg_right hh a.positive.le,
    mul_le_mul_of_nonneg_left a.light (Nat.cast_nonneg (α:=ℝ) a.S)]

theorem load : (a.S:ℝ)≤ 8*a.Z :=
  a.load_lo.trans (mul_le_of_le_one_right (by positivity) a.minor)

theorem source_a (c : ℝ) (i : ℕ) (x : Ray) :
    (a.source c).a (a.label i x)=a.wide c x := by
  change (a.M:ℝ)⁻¹*((x.1:ℝ)+c*x.2)=_
  rw [wide,baseLine,div_eq_inv_mul]

theorem source_b (c : ℝ) (i : ℕ) (x : Ray) :
    (a.source c).b (a.label i x)=a.high x := by
  change (a.L:ℝ)⁻¹*(x.2:ℝ)=_
  rw [high,div_eq_inv_mul]

theorem source_c (c : ℝ) (i : ℕ) (x : Ray) :
    (a.source c).c (a.label i x)=a.mark i x/(a.Z:ℝ) := by
  change (a.Z:ℝ)⁻¹*(((a.mark i x:ℕ):ℤ):ℝ)=_
  rw [Int.cast_natCast,div_eq_inv_mul]

theorem source_d (c : ℝ) (i : ℕ) (x : Ray) :
    (a.source c).d (a.label i x)=a.slip i x/(a.Z*a.α) := by
  change ((a.Z:ℝ)*a.α)⁻¹*(((a.slip i x:ℕ):ℤ):ℝ)=_
  rw [Int.cast_natCast,div_eq_inv_mul]

theorem injective (i : ℕ) : Function.Injective (a.label i) := by
  intro x y h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

theorem endpoints {i} (hi : i ∈ range a.W) :
    0≤ a.left i ∧ a.left i≤ 1 ∧ 0≤ a.right i ∧ a.right i≤ 1 := by
  have hw := a.hw
  unfold left right
  have hi' := mem_range.mp hi
  refine ⟨by positivity,?_,by positivity,?_⟩ <;> rw [div_le_iff₀ (by positivity),one_mul]
  · exact_mod_cast hi'.le
  exact_mod_cast hi'

theorem advance (i : ℕ) (x : Ray) : a.wide (a.right i) x=a.wide (a.left i) x+a.α*a.high x := by
  have hw := a.hw
  have hm := a.hm
  have hl := a.hl
  unfold wide left right baseLine α high
  field_simp;ring

end Loom


end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomBounds2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}

namespace Box
variable (b : a.Box x)
include b

theorem square : RayBox a.M a.M x :=
  ⟨zero_lt_one.trans_le a.hm,le_rfl,b.lo,b.hi,b.bot,b.top.trans a.lm⟩

theorem height : 0≤ a.high x ∧ a.high x≤ 1 := by
  have hh := a.hl
  exact ⟨div_nonneg b.bot (by positivity),(div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact b.top)⟩

theorem bounds (hc : 0≤ c) (hu : c≤ 1) :
    1/8≤ a.wide c x ∧ a.wide c x≤ 2 := by
  have hm := a.hm
  unfold wide
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact (show 1/8*(a.M:ℝ)=a.M/8 by ring).le.trans
      (b.lo.trans (le_add_of_nonneg_right (mul_nonneg hc b.bot)))
  exact (div_le_iff₀ (by positivity)).mpr (b.bound hc hu).2.1

theorem pos (hc : 0≤ c) (hu : c≤ 1) : 0< a.wide c x :=
  (by norm_num : (0:ℝ)< 1/8).trans_le (b.bounds hc hu).1

theorem angle (hc : 0≤ c) (hu : c≤ 1) :
    0≤ a.slope c x ∧ a.slope c x≤ 8 := by
  have hp := b.pos hc hu
  rw [slope]
  exact ⟨div_nonneg b.height.1 hp.le,(div_le_iff₀ hp).mpr
    (by linarith only [(b.bounds hc hu).1,b.height.2])⟩

theorem line (hc : 0≤ c) (hu : c≤ 1) : a.high x=a.slope c x*a.wide c x :=
  (div_mul_cancel₀ _ (b.pos hc hu).ne').symm

theorem transverse (hc : 0≤ c) (hu : c≤ 1) :
    1/16≤ 1-a.slope c x*c*(a.L:ℝ)/a.M := by
  have hw := b.pos hc hu
  have h1 := b.line hc hu
  have hm := a.hm
  have hl := a.hl
  have he : a.wide c x*(1-a.slope c x*c*(a.L:ℝ)/a.M)=(x.1:ℝ)/a.M := by
    rw [show a.wide c x*(1-a.slope c x*c*(a.L:ℝ)/a.M)=
      a.wide c x-(a.slope c x*a.wide c x)*c*a.L/a.M by ring,←h1]
    unfold wide baseLine high
    field_simp;ring
  apply le_of_mul_le_mul_left _ hw
  rw [he]
  have hh : 1/8≤(x.1:ℝ)/a.M :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [b.lo])
  linarith only [hh,(b.bounds hc hu).2]

theorem norm_phase (hc : 0≤ c) (hu : c≤ 1) :
    0≤ a.phase c x ∧ a.phase c x≤ 8 := by
  obtain ⟨_,_,h,h'⟩ := b.bound hc hu
  rw [phase]
  exact ⟨by positivity,by linarith only [h']⟩

theorem combine (hc : 0≤ c) (hu : c≤ 1) :
    a.phase c x*a.wide c x = a.high x^2 := by
  have hb := (b.bound hc hu).1
  have hm := a.hm
  have hl := a.hl
  unfold phase tilt bend wide high
  field_simp

theorem model (hc : 0≤ c) (hu : c≤ 1) :
    a.phase c x=a.slope c x^2*a.wide c x := by
  apply mul_right_cancel₀ (b.pos hc hu).ne'
  rw [b.combine hc hu,b.line hc hu]
  ring

theorem advance_div (hi : i ∈ range a.W) :
    a.phase (a.right i) x*(1+a.α*a.slope (a.left i) x)=a.phase (a.left i) x := by
  obtain ⟨h1,h2,h3,h4⟩ := a.endpoints hi
  apply mul_right_cancel₀ (b.pos h1 h2).ne'
  rw [mul_assoc,show (1+a.α*a.slope (a.left i) x)*a.wide (a.left i) x =
    a.wide (a.right i) x by rw [advance,b.line h1 h2];ring,
    b.combine h1 h2,b.combine h3 h4]

theorem falling (hi : i ∈ range a.W) :
    a.fall i x = a.α*a.slope (a.left i) x*a.phase (a.right i) x := by
  rw [fall]
  linarith only [b.advance_div hi]

theorem fall_range (hi : i ∈ range a.W) :
    0≤ a.fall i x ∧ a.fall i x≤ 64*a.α := by
  obtain ⟨h1,h2,h3,h4⟩ := a.endpoints hi
  obtain ⟨ha,hb⟩ := b.angle h1 h2
  obtain ⟨hc,hd⟩ := b.norm_phase h3 h4
  have := a.positive
  rw [b.falling hi]
  exact ⟨by positivity,(mul_le_mul
    (mul_le_mul_of_nonneg_left hb this.le) hd hc (by positivity)).trans_eq (by ring)⟩

theorem third (hi : i ∈ range a.W) :
    |a.fall i x/a.α-a.slope (a.left i) x ^3*a.wide (a.left i) x|≤ 512*a.α := by
  obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
  obtain ⟨ha,hb⟩ := b.angle h1 h2
  obtain ⟨hc,hd⟩ := b.fall_range hi
  have he : a.fall i x/a.α-a.slope (a.left i) x ^3*a.wide (a.left i) x =
      -(a.slope (a.left i) x*a.fall i x) := by
    have hh : a.fall i x/a.α = a.slope (a.left i) x*a.phase (a.right i) x := by
      rw [b.falling hi,mul_assoc,mul_div_cancel_left₀ _ a.positive.ne']
    rw [hh,fall,b.model h1 h2]
    ring
  rw [he,abs_neg,abs_of_nonneg (mul_nonneg ha hc)]
  exact (mul_le_mul hb hd hc (by norm_num)).trans_eq (by ring)

theorem mark_range (hi : i ∈ range a.W) :
    (a.mark i x:ℝ)≤ a.Z*a.phase (a.left i) x ∧
    a.Z*a.phase (a.left i) x<(a.mark i x:ℝ)+1 := by
  obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
  exact ⟨Nat.floor_le (mul_nonneg (by positivity) (b.norm_phase h1 h2).1),
    Nat.lt_floor_add_one _⟩

theorem slip_range (hi : i ∈ range a.W) :
    (a.slip i x:ℝ)≤ a.Z*a.fall i x ∧ a.Z*a.fall i x<(a.slip i x:ℝ)+1 :=
  ⟨Nat.floor_le (mul_nonneg (by positivity) (b.fall_range hi).1),Nat.lt_floor_add_one _⟩

theorem inside (hi : i ∈ range a.W) :
    ∀ k,2*(a.label i x k).natAbs ≤ a.grade k := by
  obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
  have hM : (a.mark i x:ℝ)≤ 8*a.Z :=
    (b.mark_range hi).1.trans ((mul_le_mul_of_nonneg_left
      (b.norm_phase h1 h2).2 (Nat.cast_nonneg _)).trans_eq (by ring))
  have hS : (a.slip i x:ℝ)≤ 64*a.S :=
    (b.slip_range hi).1.trans (by linarith only [mul_le_mul_of_nonneg_left (b.fall_range hi).2 (Nat.cast_nonneg (α:=ℝ) a.Z),a.load_hi])
  have h3 : a.mark i x ≤ 8*a.Z := by exact_mod_cast hM
  have h4 : a.slip i x ≤ 64*a.S := by exact_mod_cast hS
  obtain ⟨p1,p2,p3,p4⟩ := RayBox.in_square b
  have p5 : x.2 ≤ a.L := by exact_mod_cast p4
  have h5 : x.1.natAbs ≤ a.M := by omega
  have h6 : x.2.natAbs ≤ a.L := by omega
  intro k
  fin_cases k
  · exact Nat.mul_le_mul_left 2 h5
  · exact Nat.mul_le_mul_left 2 h6
  · change 2*((a.mark i x:ℤ).natAbs)≤ 32*a.Z
    omega
  · change 2*((a.slip i x:ℤ).natAbs)≤ 10000*a.S
    omega

end Box

end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomJet2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}

theorem floor_delta {u v m : ℝ} (ha : 0< v) (hs : 1≤(a.S:ℝ))
    (hlo : (a.S:ℝ)≤ 8*v) (hl : m≤ v*u) (hu : v*u< m+1) :
    |m/v-u|≤ 8*(1/(a.S:ℝ)) := by
  have h0 : m/v-u≤ 0 := sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith only [hl]))
  rw [abs_of_nonpos h0]
  refine le_trans (b:=1/v) ?_ ?_
  · field_simp;linarith only [hu]
  field_simp
  linarith only [hlo]

namespace Box
variable (b : a.Box x)
include b

theorem quad (hi : i ∈ range a.W) :
    |(a.source (a.left i)).c (a.label i x) -
      a.slope (a.left i) x ^2*a.wide (a.left i) x|≤ 8*(1/(a.S:ℝ)) := by
  obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
  rw [source_c,←b.model h1 h2]
  exact floor_delta (zero_lt_one.trans_le a.hz) a.hs a.load
    (b.mark_range hi).1 (b.mark_range hi).2

theorem skew (hi : i ∈ range a.W) :
    |(a.source (a.left i)).d (a.label i x) -
      a.slope (a.left i) x ^3*a.wide (a.left i) x|≤ 520*(1/(a.S:ℝ)) := by
  have hs := a.hs
  have h1 := b.slip_range hi
  have hh : a.Z*a.α*(a.fall i x/a.α)=a.Z*a.fall i x := by
    rw [mul_assoc,mul_div_cancel₀ _ a.positive.ne']
  have h2 := floor_delta (mul_pos (zero_lt_one.trans_le a.hz) a.positive) a.hs (by linarith only [a.load_lo])
    (u:=a.fall i x/a.α) (m:=a.slip i x) (by rw [hh];exact h1.1) (by rw [hh];exact h1.2)
  have h3 : a.α≤ 1/(a.S:ℝ) := (le_div_iff₀ (by positivity)).mpr
    ((mul_comm _ _).le.trans a.light)
  rw [source_d]
  refine (abs_sub_le _ (a.fall i x/a.α) _).trans ?_
  linarith only [h2,h3,b.third hi]

theorem cube (hi : i ∈ range a.W) :
    |(a.source (a.left i)).cube (a.slope (a.left i) x) (a.label i x)| ≤
      712*(1/(a.S:ℝ)) := by
  obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
  let j := a.source (a.left i)
  let y := a.label i x
  let s := a.slope (a.left i) x
  let u := a.wide (a.left i) x
  have he : j.cube s y=(j.d y-s^3*u) - (3*s)*(j.c y-s^2*u) := by
    simp only [Jet.cube,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,
      smul_eq_mul,y,s,j,u,source_a,source_b,b.line h1 h2]
    ring
  rw [he]
  have hs : 0≤ s := (b.angle h1 h2).1
  have hp : 3*s≤ 24 := by unfold s; linarith only [(b.angle h1 h2).2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show 0≤ 3*s by positivity)]
  exact (add_le_add (b.skew hi) (mul_le_mul hp (b.quad hi) (abs_nonneg _) (by norm_num))).trans_eq
    (by ring)

theorem seed (hi : i ∈ range a.W) {δ : ℝ} (he : 1/(a.S:ℝ) ≤ δ^3) :
    (a.source (a.left i)).Seed a.grade (a.slope (a.left i) x) δ (a.label i x) := by
  obtain ⟨hc,hu,_,_⟩ := a.endpoints hi
  have hn : 0≤ 1/(a.S:ℝ) := by positivity
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rw [source_a,source_b,b.line hc hu]
  · rw [source_a]
    linarith only [b.quad hi,he,hn]
  · intro k
    have ht := b.inside hi k
    omega
  · rw [source_a];exact (b.bounds hc hu).1
  · rw [source_a];exact (b.bounds hc hu).2
  linarith only [b.cube hi,he,hn]

theorem within (hi : i ∈ range a.W) (d : a.Box y) :
    Within a.grade 1 (a.label i x - a.label i y) := by
  intro k
  rw [Pi.sub_apply]
  have hx := b.inside hi k
  have hy := d.inside hi k
  omega

end Box

end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomPack -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}

variable {Q : Finset Ray} {D K δ : ℝ}

def slant (a : Loom) (c s : ℝ) (x : Ray) := a.high x-s*a.wide c x
def Trans (a : Loom) (c s : ℝ) := 1/16≤ 1-s*c*(a.L:ℝ)/a.M

theorem slant_sep (ht : a.Trans c σ) (he : x.1=y.1) :
    |(x.2:ℝ)-y.2|≤ 16*(a.L:ℝ)*|a.slant c σ x-a.slant c σ y| := by
  have hl := a.hl
  have hn : 0≤ 1-σ*c*(a.L:ℝ)/a.M := (by norm_num : (0:ℝ)≤ 1/16).trans ht
  have hh :
      a.L*(a.slant c σ x-a.slant c σ y)= ((x.2:ℝ)-y.2)*(1-σ*c*(a.L:ℝ)/a.M) := by
    unfold slant wide high baseLine
    rw [he]
    have := a.hm
    field_simp;ring
  rw [mul_assoc,←abs_of_nonneg (show 0≤(a.L:ℝ) by positivity),←abs_mul,hh,
    abs_mul,abs_of_nonneg hn]
  unfold Trans at ht
  linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg ((x.2:ℝ)-y.2))]

theorem slant_count (ht : a.Trans c σ) (hd : 0≤ D)
    (hk : ((Q.image Prod.fst).card:ℝ)≤ K)
    (hc : ∀ x ∈ Q,∀ y ∈ Q,|a.slant c σ x-a.slant c σ y|≤ D) :
    (Q.card:ℝ)≤ K*(16*a.L*D+1) := by
  refine pack_fibers Prod.fst (by positivity) hk ?_
  intro U hu k _ hf
  refine pack_real (D:=16*a.L*D) (fun x : Ray => (x.2:ℝ)) (by positivity) ?_ ?_
  · intro x hx y hy
    exact (slant_sep ht ((hf _ hx).trans (hf _ hy).symm)).trans
      (mul_le_mul_of_nonneg_left (hc _ (hu hx) _ (hu hy)) (by positivity))
  · intro x hx y hy he
    have hne : x.2≠y.2 := fun h => he (Prod.ext ((hf _ hx).trans (hf _ hy).symm) h)
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)

theorem base_count (h : ∀ x ∈ Q,a.Box x) :
    ((Q.image Prod.fst).card:ℝ) ≤ 2*a.M := by
  have hM := a.hm
  refine (pack_real (D:=(a.M:ℝ)) (fun i : ℤ => (i:ℝ)) (by positivity) ?_ ?_).trans
    (by linarith only [hM])
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact abs_le.mpr ⟨by linarith only [(h _ hx).lo,(h _ hy).hi,hM],
      by linarith only [(h _ hx).hi,(h _ hy).lo,hM]⟩
  intro i _ j _ he
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr he)

theorem area_count (h : ∀ x ∈ Q,a.Box x) :
    (Q.card:ℝ)≤ 4*((a.M:ℝ)*a.L) := by
  have hL := a.hl
  rw [show 4*((a.M:ℝ)*a.L)=2*a.M*(2*(a.L:ℝ)) by ring]
  refine pack_fibers Prod.fst (by positivity) (base_count h) ?_
  intro U hu k _ hf
  refine (pack_real (D:=(a.L:ℝ)) (fun x : Ray => (x.2:ℝ)) (by positivity) ?_ ?_).trans
    (by linarith only [hL])
  · intro x hx y hy
    exact abs_le.mpr ⟨by linarith only [(h _ (hu hx)).bot,(h _ (hu hy)).top],
      by linarith only [(h _ (hu hx)).top,(h _ (hu hy)).bot]⟩
  intro x hx y hy he
  have hne : x.2≠y.2 := fun h => he (Prod.ext ((hf _ hx).trans (hf _ hy).symm) h)
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)

theorem area_pos (a : Loom) : 1≤(a.M:ℝ)*a.L := one_le_mul_of_one_le_of_one_le a.hm a.hl

theorem cap_count (hc : 0≤ c) (hu : c≤ 1) (hd : 0< δ) (hv : 1≤ a.L*δ)
    (h : ∀ x ∈ Q,a.Box x)
    (he : ∀ x ∈ Q,∀ y ∈ Q,|a.slope c x-a.slope c y|≤ δ) :
    (Q.card:ℝ)≤ 10^10*((a.M:ℝ)*a.L)*δ := by
  rcases Q.eq_empty_or_nonempty with h0|⟨z,hz⟩
  · rw [h0,card_empty,Nat.cast_zero];positivity
  have hl (x) (hx : x ∈ Q) : |a.slant c (a.slope c z) x|≤ δ*2 := by
    rw [slant,(h _ hx).line hc hu,←sub_mul,abs_mul,abs_of_pos ((h _ hx).pos hc hu)]
    exact mul_le_mul (he x hx z hz) ((h _ hx).bounds hc hu).2
      ((h _ hx).pos hc hu).le hd.le
  have hf (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) :
      |a.slant c (a.slope c z) x-a.slant c (a.slope c z) y|≤ 4*δ :=
    (abs_sub _ _).trans (by linarith only [hl x hx,hl y hy])
  refine (slant_count (σ:=a.slope c z) ((h _ hz).transverse hc hu)
    (by positivity) (base_count h) hf).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) a.M),
    Nat.cast_nonneg (α:=ℝ) a.M]


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomEdge2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}

variable {Q : Finset Ray} {D E R δ : ℝ}

theorem edge_span (h1 : 0≤ c) (h2 : c≤ 1) (ht : 0≤ σ) (hu : σ≤ 8)
    (hd : 0≤ D) (he : E≤ 8*D)
    (hb : |a.wide c x-a.wide c y|≤ 10^11*D)
    (hw : |a.slant c σ x-a.slant c σ y|≤ 10^12*E) :
    |(x.1:ℝ)-y.1|≤ 10^14*(a.M:ℝ)*D := by
  have hm := a.hm
  have hl := a.hl
  have h3 : |a.high x-a.high y|≤ 10^13*D := by
    have hh : a.high x-a.high y = a.slant c σ x-a.slant c σ y+
        σ*(a.wide c x-a.wide c y) := by unfold slant;ring
    rw [hh]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg ht]
    linarith only [mul_le_mul hu hb (abs_nonneg _) (by norm_num),hw,he,hd]
  have hh : (x.1:ℝ)-y.1=a.M*(a.wide c x-a.wide c y)-c*a.L*(a.high x-a.high y) := by
    unfold wide high baseLine
    field_simp;ring
  rw [hh]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤(a.M:ℝ) by positivity),
    abs_of_nonneg (show 0≤ c*a.L by positivity)]
  have h4 : c*a.L≤(a.M:ℝ) := (mul_le_of_le_one_left (by positivity) h2).trans a.lm
  linarith only [mul_le_mul h4 h3 (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) a.M),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.M) hd]

theorem tight_count (h1 : 0≤ c) (h2 : c≤ 1) (ht : 0≤ σ) (hu : σ≤ 8)
    (hσ : a.Trans c σ) (hd : 0≤ D) (he : 0≤ E) (hle : E≤ 8*D) (hv : 1≤ a.L*E)
    (hc : ∀ y ∈ Q, |a.wide c x-a.wide c y|≤ 10^11*D ∧
      |a.slant c σ x-a.slant c σ y|≤ 10^12*E) :
    (Q.card:ℝ)≤ 10^40*((a.M:ℝ)*a.L)*D*E := by
  have hM : 1≤ 8*a.M*D :=
    hv.trans ((mul_le_mul a.lm hle he (by positivity)).trans_eq (by ring))
  have hk : ((Q.image Prod.fst).card:ℝ)≤ 10^15*a.M*D := by
    let K := 10^14*a.M*D
    have hx (y) (hy : y ∈ Q) : |(x.1:ℝ)-y.1|≤ K :=
      edge_span h1 h2 ht hu hd hle (hc y hy).1 (hc y hy).2
    refine (pack_real (D:=K+K) (fun i : ℤ => (i:ℝ))
      (by unfold K;positivity) ?_ ?_).trans (by unfold K; linarith only [hM])
    · intro i hi j hj
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
      refine (abs_sub_le _ (x.1:ℝ) _).trans ?_
      rw [abs_sub_comm]
      exact add_le_add (hx y hy) (hx z hz)
    intro i _ j _ hij
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
  have H (y) (hy : y ∈ Q) (z) (hz : z ∈ Q) :
      |a.slant c σ y-a.slant c σ z|≤ 2*10^12*E := by
    refine (abs_sub_le _ (a.slant c σ x) _).trans ?_
    rw [abs_sub_comm]
    linarith only [(hc y hy).2,(hc z hz).2]
  refine (slant_count hσ (by positivity) hk H).trans ?_
  have hb : 16*a.L*(2*10^12*E)+1≤ 10^14*a.L*E := by linarith only [hv]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  linarith only [show 0≤(a.M:ℝ)*a.L*D*E by positivity]

theorem oblique {z t : Ray} (h1 : 0≤ c) (h2 : c≤ 1) (hz : a.Box z) (ht : a.Box t) :
    0≤(2*a.slope c z+a.slope c t)/3 ∧ (2*a.slope c z+a.slope c t)/3≤ 8 ∧
    a.Trans c ((2*a.slope c z+a.slope c t)/3) := by
  obtain ⟨ha,hb⟩ := hz.angle h1 h2
  obtain ⟨hc,hd⟩ := ht.angle h1 h2
  refine ⟨by positivity,by linarith only [hb,hd],?_⟩
  unfold Trans
  rw [show 1-(2*a.slope c z+a.slope c t)/3*c*(a.L:ℝ)/a.M =
    (2*(1-a.slope c z*c*(a.L:ℝ)/a.M)+(1-a.slope c t*c*(a.L:ℝ)/a.M))/3 by ring]
  linarith only [hz.transverse h1 h2,ht.transverse h1 h2]

theorem edge_count {z t : Ray} (hc : 0≤ c) (hu : c≤ 1)
    (hz : a.Box z) (ht : a.Box t) (hd : 0< δ) (hd' : δ≤ R) (hr : R≤ 8)
    (hv : 1≤ a.L*δ^3/R^2)
    (hh : ∀ y ∈ Q, |(a.source c).a (a.label i x-a.label i y)|≤ 10^11*δ^2/R^2 ∧
      |(a.source c).line ((2*a.slope c z+a.slope c t)/3)
        (a.label i x-a.label i y)|≤ 10^12*δ^3/R^2) :
    (Q.card:ℝ)≤ 10^40*((a.M:ℝ)*a.L)*δ^5/R^4 := by
  have hp := hd.trans_le hd'
  obtain ⟨h1,h2,h3⟩ := oblique hc hu hz ht
  have h4 : δ^3/R^2≤ 8*(δ^2/R^2) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left (hd'.trans hr) (sq_nonneg δ)]) (sq_nonneg _)
  rw [mul_div_assoc] at hv
  refine (tight_count (Q:=Q) (x:=x) hc hu h1 h2 h3 (by positivity)
    (by positivity) h4 hv ?_).trans_eq (by ring)
  intro y hy
  obtain ⟨h5,h6⟩ := hh y hy
  simp only [map_sub,Jet.line,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,smul_eq_mul,
    source_a,source_b,mul_div_assoc] at h5 h6
  exact ⟨h5,h6⟩


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomDisk2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}

variable {P Q : Finset Ray} {w : Ray → ℂ} {r : ℝ} {J K : ℕ}

def rings := range 1025
def rim (a : Loom) (i : ℕ) (x : Ray) := ⌊512*a.wide (a.left i) x⌋₊
def disk (a : Loom) (P : Finset Ray) (i k : ℕ) := P.filter fun x => a.rim i x=k
def area (a : Loom) := (a.M:ℝ)*a.L
def turn (a : Loom) (P : Finset Ray) (i : ℕ) (w : Ray → ℂ) (z : Deck) :=
  a.net.packet P (a.label i) w z
def level (r : ℝ) (J K : ℕ) := 1025*height r J K

theorem rim_bounds (hi : i ∈ range a.W) (hx : a.Box x) :
    (a.rim i x:ℝ)≤ 512*a.wide (a.left i) x ∧
      512*a.wide (a.left i) x< a.rim i x+1 := by
  obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
  have hh := hx.pos h1 h2
  exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem rim_mem (hi : i ∈ range a.W) (hx : a.Box x) : a.rim i x ∈ rings := by
  obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
  have hh : (a.rim i x:ℝ)< 1025 :=
    by linarith only [(rim_bounds hi hx).1,(hx.bounds h1 h2).2]
  exact mem_range.mpr (by exact_mod_cast hh : a.rim i x< 1025)

theorem quilt (hi : i ∈ range a.W) (hb : ∀ x ∈ P,a.Box x)
    (hw : ∀ x ∈ P,‖w x‖≤ 1) (k : ℕ) :
    Quilt a.net (a.source (a.left i)) a.grade (a.disk P i k)
      (a.label i) (a.slope (a.left i)) w a.area a.L (1/(a.S:ℝ)) := by
  have hd : a.disk P i k ⊆ P := filter_subset _ _
  have hx : ∀ x ∈ a.disk P i k,a.Box x := fun x h => hb x (hd h)
  obtain ⟨h1,h2,_,_⟩ := a.endpoints hi
  refine ⟨lattice_room _ _,a.area_pos,area_count hx,a.hl,fun _ h => hw _ (hd h),
    fun _ h => (hx _ h).angle h1 h2,fun _ h _ hy => (hx _ h).within hi (hx _ hy),
    ?_,fun _ _ he _ h => (hx _ h).seed hi he,?_,?_⟩
  · intro x h y hy
    rw [a.source_a,a.source_a]
    have hh := rim_bounds hi (hx _ h)
    have ht := rim_bounds hi (hx _ hy)
    rw [(mem_filter.mp h).2] at hh
    rw [(mem_filter.mp hy).2] at ht
    exact abs_le.mpr ⟨by linarith only [hh,ht],by linarith only [hh,ht]⟩
  · intro δ hδ hv Q hQ he
    exact cap_count h1 h2 hδ hv (fun _ h => hx _ (hQ h)) he
  intro R δ hδ hδ' hr hv z hz t ht x _ Q _ he
  exact edge_count h1 h2 (hx _ hz) (hx _ ht) hδ hδ' hr hv he

theorem all_rings (hi : i ∈ range a.W) (hb : ∀ x ∈ P,a.Box x) (w : Ray → ℂ) (z : Deck) :
    a.turn P i w z = ∑ k ∈ rings,a.turn (a.disk P i k) i w z := by
  have hh : ∀ x ∈ P,a.rim i x ∈ rings := fun _ h => rim_mem hi (hb _ h)
  exact (sum_fiberwise_of_maps_to hh _).symm

theorem atHeight_radial (f : ℕ → ℂ) (t : ℝ) :
    atHeight (1025*t) (∑ k ∈ rings,f k) ≤
      1025^4 * ∑ k ∈ rings,atHeight t (f k) := by
  have hnn (k) (_ : k ∈ rings) : 0≤ atHeight t (f k) := by unfold atHeight;split <;> positivity
  obtain ⟨k,hk,hm⟩ := exists_max_image rings (fun i => ‖f i‖)
    (show rings.Nonempty from ⟨0,mem_range.mpr (by decide : 0< 1025)⟩)
  have hh : ‖∑ k ∈ rings,f k‖≤ 1025*‖f k‖ :=
    (norm_sum_le _ _).trans ((sum_le_sum hm).trans_eq (by
      rw [sum_const,nsmul_eq_mul,rings,card_range];norm_num))
  unfold atHeight
  split
  · rename_i h
    have hu : t≤‖f k‖ := by linarith only [h,hh]
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 4).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he := single_le_sum hnn hk
    rw [atHeight,ite_eq_left hu] at he
    exact he
  exact mul_nonneg (by positivity) (sum_nonneg hnn)

theorem residual_mem {g : Ray → Γ} {p : Ray4} :
    p ∈ residual P g ↔ p ∈ P.offDiag.offDiag ∧ delta g p.1=delta g p.2 := by
  classical
  exact mem_filter

theorem pledge_mono (h : Q ⊆ P) :
    pledge Q (a.label i) a.area r J K ≤ pledge P (a.label i) a.area r J K := by
  classical
  have hs : residual Q (a.label i) ⊆ residual P (a.label i) :=
    fun _ hp => residual_mem.mpr ⟨offDiag_mono (offDiag_mono h) (residual_mem.mp hp).1,
      (residual_mem.mp hp).2⟩
  unfold pledge pool
  exact add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (by positivity)))

theorem restricted (hi : i ∈ range a.W) (hb : ∀ x ∈ P,a.Box x)
    (hw : ∀ x ∈ P,‖w x‖≤ 1) (e : Cutoff a.area a.L (1/(a.S:ℝ)) r J K) :
    (∑ z ∈ a.net.P,atHeight (level r J K) (a.turn P i w z)) ≤
      10^103*((K:ℝ)+1)^5*a.net.P.card*pledge P (a.label i) a.area r J K := by
  have he (z) (_ : z ∈ a.net.P) :
      atHeight (level r J K) (a.turn P i w z) ≤ 1025^4*
      ∑ k ∈ rings,atHeight (height r J K) (a.turn (a.disk P i k) i w z) := by
    rw [all_rings hi hb]
    exact atHeight_radial _ _
  have hk (k) (_ : k ∈ rings) : (∑ z ∈ a.net.P,
      atHeight (height r J K) (a.turn (a.disk P i k) i w z)) ≤
      10^86*((K:ℝ)+1)^5*a.net.P.card*pledge P (a.label i) a.area r J K :=
    ((quilt hi hb hw k).restricted e).trans
      (mul_le_mul_of_nonneg_left (pledge_mono (filter_subset _ _)) (by positivity))
  refine (sum_le_sum he).trans ?_
  rw [←mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hk) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,rings,card_range]
  push_cast
  have hp : 0≤ pledge P (a.label i) a.area r J K := pledge_nn _ _ a.area_pos _ _ _
  linarith only [show 0≤((K:ℝ)+1)^5*a.net.P.card*pledge P (a.label i) a.area r J K by positivity]


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomHits -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}

variable {P : Finset Ray} {z w : Ray} {B : ℝ}

theorem round_left (b : a.Box x) (hi : i ∈ range a.W) :
    |a.Z*a.phase (a.left i) x-axis 2 (a.label i x)|≤ 2 := by
  change |a.Z*a.phase (a.left i) x-(((a.mark i x:ℕ):ℤ):ℝ)|≤ 2
  rw [Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [(b.mark_range hi).1],
    by linarith only [(b.mark_range hi).2]⟩

theorem round_right (b : a.Box x) (hi : i ∈ range a.W) :
    |a.Z*a.phase (a.right i) x-(axis 2-axis 3) (a.label i x)|≤ 2 := by
  change |a.Z*a.phase (a.right i) x-
    ((((a.mark i x:ℕ):ℤ):ℝ)-(((a.slip i x:ℕ):ℤ):ℝ))|≤ 2
  rw [Int.cast_natCast,Int.cast_natCast]
  have h := b.slip_range hi
  rw [fall] at h
  exact abs_le.mpr ⟨by linarith only [(b.mark_range hi).1,h],
    by linarith only [(b.mark_range hi).2,h]⟩

theorem near_endpoint (f : Code →+ ℝ)
    (hx : |a.Z*a.phase c x-f (a.label i x)|≤ 2)
    (hy : |a.Z*a.phase c y-f (a.label i y)|≤ 2)
    (hz : |a.Z*a.phase c z-f (a.label i z)|≤ 2)
    (hw : |a.Z*a.phase c w-f (a.label i w)|≤ 2)
    (he : a.label i x-a.label i y=a.label i z-a.label i w) :
    a.Z*|Bow.gap ((x,w),(z,y)) c|≤ 10^6*a.M := by
  have hh := congrArg f he
  rw [map_sub,map_sub] at hh
  have h1 : |a.Z*(a.phase c x+a.phase c w-a.phase c z-a.phase c y)|≤ 8 := by
    rw [abs_le] at hx hy hz hw ⊢
    constructor <;> linarith only [hx,hy,hz,hw,hh]
  have hm := a.hm
  have hl := a.hl
  have h2 : (a.phase c x+a.phase c w-a.phase c z-a.phase c y) =
      (a.M:ℝ)/a.L^2 * Bow.gap ((x,w),(z,y)) c := by
    simp only [Bow.gap,bendDelta,phase,tilt]
    ring
  rw [h2,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) a.Z),
    abs_of_nonneg (show 0≤(a.M:ℝ)/a.L^2 by positivity)] at h1
  have h3 := pow_le_pow_left₀ (by positivity) a.lm 2
  apply le_of_mul_le_mul_right _ (show (0:ℝ)< a.M by positivity)
  field_simp at h1
  linarith only [h1,h3,sq_nonneg (a.M:ℝ)]

def rearrange (p : Ray4) : Ray4 := ((p.1.1,p.2.2),(p.2.1,p.1.2))

theorem rearrange_inj : Function.Injective rearrange := by
  have h : Function.Involutive rearrange := fun _ => rfl
  exact h.injective

theorem hit (hi : i ∈ range a.W) (hb : ∀ x ∈ P,a.Box x) {p : Ray4}
    (hp : p ∈ residual P (a.label i)) :
    Bow.Hit a.M a.W a.Z (i,rearrange p) := by
  rcases p with ⟨⟨x,y⟩,⟨z,w⟩⟩
  obtain ⟨h1,he⟩ := residual_mem.mp hp
  obtain ⟨h2,h3,h4⟩ := mem_offDiag.mp h1
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h2
  obtain ⟨hz,hw,_⟩ := mem_offDiag.mp h3
  change a.label i x-a.label i y=a.label i z-a.label i w at he
  have hc : x+w=z+y := by
    have h : x-y=z-w := Prod.ext (congrFun he 0) (congrFun he 1)
    exact sub_eq_sub_iff_add_eq_add.mp h
  have hn : x≠z := by
    intro h
    subst z
    have hey := a.injective i (sub_right_inj.mp he)
    exact h4 (Prod.ext rfl hey)
  refine ⟨mem_range.mp hi,
    ⟨(hb _ hx).square,(hb _ hw).square,(hb _ hz).square,(hb _ hy).square,hc⟩,
    hn,hxy,?_,?_⟩
  · exact near_endpoint (axis 2) (round_left (hb _ hx) hi)
      (round_left (hb _ hy) hi) (round_left (hb _ hz) hi) (round_left (hb _ hw) hi) he
  exact near_endpoint (axis 2-axis 3) (round_right (hb _ hx) hi)
    (round_right (hb _ hy) hi) (round_right (hb _ hz) hi) (round_right (hb _ hw) hi) he

theorem sum_off (hb : ∀ x ∈ P,a.Box x) (h : Bow.Zoom a.M a.Z B) :
    B*(∑ i ∈ range a.W,((residual P (a.label i)).card:ℝ)) ≤ 4*Bow.expense a.M a.W*a.W := by
  let J := fun i => (residual P (a.label i)).image rearrange
  have hh (i) (hi : i ∈ range a.W) (p) (hp : p ∈ J i) : Bow.Hit a.M a.W a.Z (i,p) := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact hit hi hb hq
  have h1 := Bow.offdiag_sum h a.gridCount hh
  simpa only [J,card_image_of_injective _ rearrange_inj] using h1


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LoomRip -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]

namespace Loom

variable {a : Loom} {x y : Ray} {i : ℕ} {c σ : ℝ}

variable {P : Finset Ray} {r B : ℝ} {J K : ℕ}

def price (a : Loom) (B r : ℝ) (J K : ℕ) :=
  a.area^2*stepWidth K+
    (a.area^3/(J*r^2)+a.area^2/J^4+J*(4*Bow.expense a.M a.W/B))

def rip (a : Loom) (B r : ℝ) (J K : ℕ) :=
  10^120*((K:ℝ)+1)^5*a.area*a.Z*a.S*a.W*a.price B r J K

theorem price_nn (a : Loom) (hb : 0≤ B) (r : ℝ) (J K : ℕ) :
    0≤ a.price B r J K := by
  have ht := stepWidth_pos K
  have ha : 1≤ a.area := a.area_pos
  unfold price Bow.expense
  positivity

theorem rip_nn (a : Loom) (hb : 0≤ B) (r : ℝ) (J K : ℕ) :
    0≤ a.rip B r J K := by
  have ha : 1≤ a.area := a.area_pos
  have hp := a.price_nn hb r J K
  unfold rip
  positivity

theorem sum_pledge (hb : ∀ x ∈ P,a.Box x) (h : Bow.Zoom a.M a.Z B) (r : ℝ) (J K : ℕ) :
    (∑ i ∈ range a.W, pledge P (a.label i) a.area r J K) ≤
      a.W*a.price B r J K := by
  have hh := sum_off hb h
  have hg := h.gain
  have hv : (∑ i ∈ range a.W,((residual P (a.label i)).card:ℝ)) ≤
      a.W*(4*Bow.expense a.M a.W/B) := by
    rw [←mul_div_assoc,le_div_iff₀ hg]
    linarith only [hh]
  simp only [pledge,pool,price,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range]
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) J)]

theorem rip_bound (hb : ∀ x ∈ P,a.Box x) (h : Bow.Zoom a.M a.Z B)
    (e : Cutoff a.area a.L (1/(a.S:ℝ)) r J K) {w : ℕ → Ray → ℂ}
    (hw : ∀ i,∀ x ∈ P,‖w i x‖≤ 1) :
    (∑ i ∈ range a.W,∑ z ∈ a.net.P,
      atHeight (level r J K) (a.turn P i (w i) z)) ≤ a.rip B r J K := by
  refine (sum_le_sum fun i hi => restricted hi hb (hw i) e).trans ?_
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_pledge hb h r J K) (by positivity)).trans ?_
  rw [net_card,rip,area]
  have hp := a.price_nn h.gain.le r J K
  linarith only [show 0≤((K:ℝ)+1)^5*a.M*a.L*a.Z*a.S*a.W*a.price B r J K by positivity]


end Loom

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
