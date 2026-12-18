import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer026
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src249

noncomputable section
namespace Singmaster.Transport

open Singmaster.Graph OAI.NumberTheory.ABC.Transport
open scoped Classical

variable {σ I D E R : Type} [Fintype σ] [CommRing R] [IsDomain R]
  {s b : ℕ} [NeZero s] {P : Profile σ s} [Fintype D] [Fintype E]
  {L : I → ℕ} {h k : ℝ × ℝ} {r t : ℝ}

def Joint (R : Type) [CommRing R] (P : Profile σ s) (L : I → ℕ) (b : ℕ)
    (x y : D → G σ s ℤ) (x' y' : I → D → G σ s ℤ) (h : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ A : Matrix D D R, Works P x y A h.1 r ∧
    ∀ i, ∃ C : Matrix D D R, Works P (x' i) (y' i) C h.2 r ∧ Copies (L i) b C A

namespace Joint
variable {x y z : D → G σ s ℤ} {x' y' z' : I → D → G σ s ℤ}

omit [IsDomain R] in
theorem mono (u : Joint R P L b x y x' y' h r) (hh : h ≤ k) (hr : r ≤ t) :
    Joint R P L b x y x' y' k t := by
  obtain ⟨A,ha,ha'⟩ := u
  refine ⟨A,ha.mono hh.1 hr, fun i => ?_⟩
  obtain ⟨C,hc,hc'⟩ := ha' i
  exact ⟨C,hc.mono hh.2 hr,hc'⟩

theorem trans (u : Joint R P L b x y x' y' h r) (v : Joint R P L b y z y' z' k t) :
    Joint R P L b x z x' z' (h+k) (r+t) := by
  obtain ⟨A,ha,ha'⟩ := u
  obtain ⟨B,hb,hb'⟩ := v
  refine ⟨B*A,ha.trans hb, fun i => ?_⟩
  obtain ⟨C,hc,hc'⟩ := ha' i
  obtain ⟨D,hd,hd'⟩ := hb' i
  exact ⟨D*C,hc.trans hd,hc'.trans hd'⟩

theorem reindex (u : Joint R P L b x y x' y' h r) (e f : E ≃ D) :
    Joint R P L b (x ∘ e) (y ∘ f) (fun i => x' i ∘ e) (fun i => y' i ∘ f) h r := by
  obtain ⟨A,ha,ha'⟩ := u
  refine ⟨A.submatrix f e,ha.reindex e f, fun i => ?_⟩
  obtain ⟨C,hc,hc'⟩ := ha' i
  exact ⟨C.submatrix f e,hc.reindex e f,hc'.reindex e f⟩

theorem first {x y : E × D → G σ s ℤ} {x' y' : I → E × D → G σ s ℤ}
    (u : ∀ e, Joint R P L b (fun j => x (e,j)) (fun j => y (e,j))
      (fun i j => x' i (e,j)) (fun i j => y' i (e,j)) h r) :
    Joint R P L b x y x' y' h r := by
  choose A ha ha' using u
  refine ⟨firstBlock A,Works.first ha,fun i => ?_⟩
  choose C hc hc' using fun e => ha' e i
  exact ⟨firstBlock C,Works.first hc,Copies.first hc'⟩

theorem block {x y : D × E → G σ s ℤ} {x' y' : I → D × E → G σ s ℤ}
    (u : ∀ e, Joint R P L b (fun j => x (j,e)) (fun j => y (j,e))
      (fun i j => x' i (j,e)) (fun i j => y' i (j,e)) h r) :
    Joint R P L b x y x' y' h r := by
  choose A ha ha' using u
  refine ⟨Matrix.blockDiagonal A,Works.block ha,fun i => ?_⟩
  choose C hc hc' using fun e => ha' e i
  exact ⟨Matrix.blockDiagonal C,Works.block hc,Copies.block hc'⟩

theorem perm {X : Type} {u v : D → X} (hu : Match u v r)
    (f : X → G σ s ℤ) (g : I → X → G σ s ℤ) :
    Joint R P L b (f ∘ u) (f ∘ v) (fun i => g i ∘ u) (fun i => g i ∘ v) 0 r := by
  obtain ⟨e,he⟩ := hu
  have ht (j : X → G σ s ℤ) : Works P (j ∘ u) (j ∘ v) (shuffle R e) 0 r := by
    apply Works.perm
    refine le_trans (b:=((Nat.card {i // u i ≠ v (e i)}):ℝ)) ?_ he
    apply Nat.cast_le.mpr
    exact Nat.card_le_card_of_injective
      (fun i => ⟨i.val,fun h => i.property (congrArg j h)⟩)
      (by intro i k h; apply Subtype.ext; exact Subtype.mk.inj h)
  exact ⟨shuffle R e,ht f,fun i => ⟨shuffle R e,ht (g i),Copies.refl _ _ _⟩⟩

end Joint
end Singmaster.Transport
end

end Src249

section Src250

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph OAI.NumberTheory.ABC.Transport

structure Display (σ : Type) (s : ℕ) [NeZero s] (I A X : Type) where
  main : A → X → G σ s ℤ
  aux : I → A → X → G σ s ℤ

namespace Display
variable {σ I A X D E : Type} {s : ℕ} [NeZero s] [Fintype σ]
  (R : Type) [CommRing R] [IsDomain R]
  (P : Profile σ s) (L : I → ℕ) (b : ℕ)
  (d : Display σ s I A X) [Fintype A] [Fintype D] [Fintype E]

def actual (x : D → X) (j : D × A) := d.main j.2 (x j.1)
def proxy (x : D → X) (i : I) (j : D × A) := d.aux i j.2 (x j.1)
def Forward (x y : D → X) (h : ℝ × ℝ) (r : ℝ) :=
  Joint R P L b (d.actual x) (d.actual y) (d.proxy x) (d.proxy y) h r

variable {R P L b d} {x y z : D → X} {h k : ℝ × ℝ} {r t : ℝ}

theorem Forward.reindex (u : d.Forward R P L b x y h r) (e f : E ≃ D) :
    d.Forward R P L b (x ∘ e) (y ∘ f) h r :=
  Joint.reindex u (e.prodCongr (.refl A)) (f.prodCongr (.refl A))

theorem Forward.batch {x y : E × D → X}
    (u : ∀ e, d.Forward R P L b (fun j => x (e,j)) (fun j => y (e,j)) h r) :
    d.Forward R P L b x y h r := by
  have v : Joint R P L b
      (fun j : E × D × A => d.main j.2.2 (x (j.1,j.2.1)))
      (fun j => d.main j.2.2 (y (j.1,j.2.1)))
      (fun i j => d.aux i j.2.2 (x (j.1,j.2.1)))
      (fun i j => d.aux i j.2.2 (y (j.1,j.2.1))) h r :=
    Joint.first u
  exact v.reindex (.prodAssoc _ _ _) (.prodAssoc _ _ _)

theorem Forward.perm (u : Match x y r) : d.Forward R P L b x y 0 r := by
  exact Joint.block fun a => Joint.perm u (d.main a) (fun i => d.aux i a)

variable [Semigroup X]
def route (R : Type) [CommRing R] [IsDomain R]
    (P : Profile σ s) (L : I → ℕ) (b : ℕ) (d : Display σ s I A X) :
    Routing X (ℝ × ℝ) where
  ride x y h r := ∀ a : X, d.Forward R P L b (a * x ·) (a * y ·) h r ∧
    d.Forward R P L b (a * y ·) (a * x ·) h r
  mono u hh hr a := ⟨Joint.mono (u a).1 hh hr,Joint.mono (u a).2 hh hr⟩
  symm u a := (u a).symm
  trans := by
    intro _ _ x y z h k r t u v a
    refine ⟨Joint.trans (u a).1 (v a).1,?_⟩
    rw [add_comm h k,add_comm r t]
    exact Joint.trans (v a).2 (u a).2
  reindex u e f a := ⟨(u a).1.reindex e f,(u a).2.reindex f e⟩
  of_match u a := ⟨Forward.perm (u.map (a * ·)),Forward.perm (u.symm.map (a * ·))⟩
  batch u a := ⟨Forward.batch (fun e => (u e a).1),Forward.batch (fun e => (u e a).2)⟩
  leftTranslate hassoc u g a := by simpa only [hassoc] using u (a*g)

section Extract
variable {Y : Type} [Monoid Y] {x y : D → Y} {d : Display σ s I A Y}

theorem forward (u : (d.route R P L b).ride x y h r) : d.Forward R P L b x y h r := by
  simpa only [one_mul] using (u 1).1

theorem backward (u : (d.route R P L b).ride x y h r) : d.Forward R P L b y x h r := by
  simpa only [one_mul] using (u 1).2

end Extract
end Display

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s] {P : Profile σ s}
  {D : Type} [Fintype D]

abbrev Γ (σ : Type) [DecidableEq σ] (s : ℕ) [NeZero s] := ↥(lattice σ s)

def box {B : ℝ} (a : Level σ s B) : Γ σ s := ⟨a.val,a.mem⟩
def stroke (d : Direction σ s) (z : ℤ) : Γ σ s := ⟨line d z,line_mem d z⟩
def row (m : Mesh P) (d : Direction σ s) (z : ℤ) (j : m.Slots) : Γ σ s :=
  stroke d (z+(j.1.val:ℤ))

omit [Fintype σ] in
theorem match_lift {x y : D → Γ σ s} {r : ℝ}
    (u : Match (fun i => (x i).val) (fun i => (y i).val) r) : Match x y r := by
  classical
  let f : G σ s ℤ → Γ σ s := fun g => if h : g ∈ lattice σ s then ⟨g,h⟩ else 1
  have e (a : Γ σ s) : f a.val = a := dite_eq_left a.property
  simpa only [e] using u.map f

omit [Fintype σ] in
theorem stroke_add (d : Direction σ s) (z t : ℤ) :
    stroke d (z+t) = stroke d z * stroke d t := Subtype.ext (line_add ..)

theorem row_shift (m : Mesh P) (d : Direction σ s) (z t : ℤ) (j : m.Slots) :
    stroke d z * row m d t j = row m d (z+t) j := by
  rw [row,row,← stroke_add,add_assoc]

theorem row_slide (m : Mesh P) (d : Direction σ s) (t : ℤ) (j : m.Slots) :
    row m d 0 j * stroke d t = row m d t j := by
  rw [row,row,← stroke_add,zero_add,add_comm]

variable {I A R : Type} [CommRing R] [IsDomain R] [Fintype A]
  {L : I → ℕ} {b : ℕ} {h : ℝ × ℝ} {r : ℝ}
  {d : Display σ s I A (Γ σ s)}

theorem row_ride (m : Mesh P) (l : Direction σ s) (t : ℤ)
    (u : ∀ (a : Γ σ s) (z : ℤ), z.natAbs = t.natAbs →
      d.Forward R P L b (a * row m l 0 ·) (a * row m l z ·) h r) :
    (d.route R P L b).ride (row m l 0) (row m l t) h r := by
  intro a
  refine ⟨u a t rfl,?_⟩
  simpa only [mul_assoc,row_shift,add_zero,add_neg_cancel] using
    u (a*stroke l t) (-t) (Int.natAbs_neg _)

def ordinary (σ : Type) [DecidableEq σ] (s : ℕ) [NeZero s] :
    Display σ s Empty Unit (Γ σ s) := ⟨fun _ a => a.val,fun i => nomatch i⟩

def simple (R : Type) [CommRing R] [IsDomain R] (P : Profile σ s) :=
  (ordinary σ s).route R P (fun _ : Empty => 0) 0

theorem simple_ride [CharZero R] (m : Mesh P) (l : Direction σ s)
    (t : ℤ) (T : ℝ) (hT : 0 ≤ T) (hm : (m.m:ℝ) ≤ Real.exp T)
    (ht : (t.natAbs:ℝ) ≤ Real.exp T) :
    (simple R P).ride (row m l 0) (row m l t) (m.fee T,0) m.err := by
  apply row_ride
  intro a z hz
  have u := plain_works (R:=R) (P:=P) l a.val m.fit m.orders hT hm (hz ▸ ht : (z.natAbs:ℝ) ≤ _)
  exact ⟨_,u.reindex (.prodPUnit _) (.prodPUnit _),fun i => nomatch i⟩

theorem simple_works {x y : D → Γ σ s} (u : (simple R P).ride x y h r) :
    ∃ C : Matrix D D R, Works P (fun i => (x i).val) (fun i => (y i).val) C h.1 r := by
  obtain ⟨C,hc,-⟩ := Display.forward u
  exact ⟨_,hc.reindex (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm⟩

end Singmaster.Transport
end

end Src250

section Src251

noncomputable section
namespace Singmaster.Transport.Window
open Singmaster.Graph OAI.NumberTheory.ABC.Transport
open Real (exp)
open scoped Classical

variable {σ I D R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [IsDomain R]
  [CharZero R] {s : ℕ} [NeZero s] {P : Profile σ s} [Fintype D] {L : I → ℕ}
  (w : Window P)

def modulus (s ℓ : ℕ) := ℓ^(2*s-1)

theorem dvd_modulus (ℓ : ℕ) : ℓ ∣ modulus s ℓ :=
  dvd_pow_self ℓ (by have := NeZero.pos s; omega)

def rep (ℓ : ℕ) (g : G σ s ℤ) := small w.geom.c₀ (modulus s ℓ) g

theorem rep_reduce (ℓ : ℕ) (g : G σ s ℤ) :
    reduce (modulus s ℓ) (w.rep ℓ g) = reduce (modulus s ℓ) g :=
  reduce_of_dvd (dvd_mul_left ..) (small_reduce ..)

theorem rep_bounded {ℓ : ℕ} (h : 0 < ℓ) (g : G σ s ℤ) :
    Bounded (w.geom.c₀*modulus s ℓ) (w.rep ℓ g) := by
  intro r
  apply le_trans _ (Nat.le_self_pow (step_pos r).ne' _)
  obtain ⟨h₀,h₁⟩ := small_range w.geom.basis.pos (show 0 < modulus s ℓ from pow_pos h _) g r
  unfold rep
  omega

theorem rep_mem (ℓ : ℕ) {g : G σ s ℤ} (hg : g ∈ lattice σ s) :
    w.rep ℓ g ∈ lattice σ s := w.geom.basis.small_mem _ hg

def folded (L : I → ℕ) : Display σ s I w.Pad (Γ σ s) where
  main j g := w.edge g.val j
  aux i j g := w.edge (w.rep (L i) g.val) j

def route (R : Type) [CommRing R] [IsDomain R] (L : I → ℕ) :=
  (w.folded L).route R P L w.b

def liftEdge (x : D → G σ s ℤ) (k : D × w.Pad) := w.edge (x k.1) k.2

theorem switch (hl : ∀ i, w.Allowed (L i)) (x : D → G σ s ℤ)
    (u v : I → D → G σ s ℤ)
    (hu : ∀ i j, w.End (u i j)) (hv : ∀ i j, w.End (v i j))
    (he : ∀ i j, reduce (modulus s (L i)) (u i j) = reduce (modulus s (L i)) (v i j)) :
    Joint R P L w.b (w.liftEdge x) (w.liftEdge x)
      (fun i => w.liftEdge (u i)) (fun i => w.liftEdge (v i))
      (w.fee,w.fee) w.err := by
  refine Joint.first fun j => ⟨w.pad R,?_,fun i => ?_⟩
  · exact (w.pad_edge (x j)).mono le_rfl w.err_nonneg
  · exact w.repair (hl i) (hu i j) (hv i j) (he i j)

structure Room (L : I → ℕ) (k : ℕ) : Prop where
  good : ∀ i, w.Allowed (L i)
  bound : ∀ i, (gain σ s+1)*(w.geom.c₀*modulus s (L i)+k) ≤ w.M

variable {w} {k : ℕ}

theorem Room.rep_end (u : w.Room L k) (i : I) {g : G σ s ℤ} (hg : g ∈ lattice σ s) :
    w.End (w.rep (L i) g) := by
  refine ⟨w.rep_mem _ hg,(w.rep_bounded (u.good i).pos g).mono ?_⟩
  exact (Nat.le_add_right ..).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos (gain σ s))).trans (u.bound i))

theorem Room.mul_end (u : w.Room L k) (i : I) {g y : G σ s ℤ}
    (hg : g ∈ lattice σ s) (hy : y ∈ lattice σ s) (hb : Bounded k y) :
    w.End (w.rep (L i) g * y) := by
  refine ⟨(lattice σ s).mul_mem (w.rep_mem _ hg) hy,?_⟩
  exact (((w.rep_bounded (u.good i).pos g).mono (Nat.le_add_right _ k)).mul
    (hb.mono (Nat.le_add_left ..))).mono (u.bound i)

theorem Room.mono (u : w.Room L k) {n : ℕ} (hn : n ≤ k) : w.Room L n := by
  exact ⟨u.good,fun i => (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _)).trans (u.bound i)⟩

theorem Room.le_exp (u : w.Room L k) (i : I) : (k:ℝ) ≤ exp w.T := by
  have h := (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos (gain σ s))).trans (u.bound i))
  exact (Nat.cast_le.mpr (h.trans (Nat.le_mul_of_pos_left _ w.geom.repair_pos))).trans w.steps

def jump (s ℓ : ℕ) (z : ℤ) := z % (modulus s ℓ:ℤ)

omit [Fintype σ] in
theorem jump_reduce (ℓ : ℕ) (d : Direction σ s) (z : ℤ) :
    reduce (modulus s ℓ) (line d (jump s ℓ z)) = reduce (modulus s ℓ) (line d z) := by
  simp only [reduce,map_line,Int.coe_castRingHom]
  exact congrArg (line d) ((ZMod.intCast_eq_intCast_iff ..).mpr (Int.mod_modEq _ _))

theorem jump_dvd (ℓ : ℕ) (z : ℤ) : (ℓ:ℤ) ∣ z - jump s ℓ z :=
  (show (ℓ:ℤ) ∣ (modulus s ℓ:ℤ) by exact_mod_cast dvd_modulus (s:=s) ℓ).trans
    (Int.modEq_iff_dvd.mp (Int.mod_modEq _ _))

theorem Room.line_end (u : w.Room L k) (i : I) {m : Mesh P}
    (hk : modulus s (L i) + m.m ≤ k) (d : Direction σ s) (g : Γ σ s) (z : ℤ) (j : m.Slots) :
    w.End (lineBlock d (jump s (L i) z) (w.rep (L i) g.val) j) := by
  apply u.mul_end i g.property (line_mem ..)
  apply bounded_line
  exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add
    (natAbs_residue (show 0 < modulus s (L i) from pow_pos (u.good i).pos _) _)
    (by rw [Int.natAbs_natCast]; exact j.1.isLt.le)).trans hk)

theorem Room.line_switch (u : w.Room L k) {m : Mesh P}
    (hk : ∀ i, modulus s (L i) + m.m ≤ k) (d : Direction σ s) (g : Γ σ s) (z : ℤ) :
    let x := fun j => (g * row m d z j).val
    let a := fun i => w.liftEdge (fun j => w.rep (L i) (x j))
    let c := fun i => w.liftEdge (fun j : m.Slots =>
      lineBlock d (jump s (L i) z) (w.rep (L i) g.val) j)
    Joint R P L w.b (w.liftEdge x) (w.liftEdge x) a c (w.fee,w.fee) w.err ∧
    Joint R P L w.b (w.liftEdge x) (w.liftEdge x) c a (w.fee,w.fee) w.err := by
  let x := fun j => (g * row m d z j).val
  let a := fun i j => w.rep (L i) (x j)
  let c := fun i (j : m.Slots) => lineBlock d (jump s (L i) z) (w.rep (L i) g.val) j
  have ha (i j) : w.End (a i j) := u.rep_end i (g * row m d z j).property
  have hc (i j) : w.End (c i j) := u.line_end (m:=m) i (hk i) d g z j
  have he (i j) : reduce (modulus s (L i)) (a i j) = reduce (modulus s (L i)) (c i j) := by
    change reduce _ (w.rep _ (g.val * line d (z+(j.1.val:ℤ)))) =
      reduce _ (w.rep _ g.val * line d (jump _ _ z+(j.1.val:ℤ)))
    rw [w.rep_reduce,line_add,line_add,map_mul,map_mul,map_mul,map_mul,w.rep_reduce,jump_reduce]
  exact ⟨w.switch u.good x a c ha hc he,w.switch u.good x c a hc ha (fun i j => (he i j).symm)⟩

def lineFee (w : Window P) (m : Mesh P) (T : ℝ) : ℝ × ℝ :=
  (w.fee,w.fee) + (m.fee T,w.W + m.fee w.T) + (w.fee,w.fee)

def lineErr (w : Window P) (m : Mesh P) (ε : ℝ) : ℝ :=
  w.err + (m.err + dimCap σ s P.a * ε) + w.err

theorem Room.line_forward (u : w.Room L k) (m : Mesh P) {T ε : ℝ}
    (hk : ∀ i, modulus s (L i) + m.m ≤ k) (hb : w.b ≤ m.ν)
    (he : (w.b:ℝ) ≤ ε * m.ν)
    (hT : 0 ≤ T) (hm : (m.m:ℝ) ≤ exp T)
    (d : Direction σ s) (g : Γ σ s) (z : ℤ) (hz : (z.natAbs:ℝ) ≤ exp T) :
    (w.folded L).Forward R P L w.b (g * row m d 0 ·) (g * row m d z ·)
      (w.lineFee m T) (w.lineErr m ε) := by
  have h₀ := (u.line_switch (R:=R) (m:=m) hk d g 0).1
  have h₁ := (u.line_switch (R:=R) (m:=m) hk d g z).2
  have hr : 0 ≤ dimCap σ s P.a*ε := by
    have hp := P.pos
    have hε : 0 ≤ ε := by
      by_contra! hh
      have hv : (0:ℝ) < m.ν := by exact_mod_cast m.orders
      exact (mul_neg_of_neg_of_pos hh hv).not_ge ((Nat.cast_nonneg _).trans he)
    unfold dimCap Graph.cap
    positivity
  refine Joint.trans (Joint.trans (k:=(m.fee T,w.W + m.fee w.T))
    (t:=m.err + dimCap σ s P.a*ε) h₀ ?_) h₁
  refine Joint.block fun a => ⟨plainLine R m.m m.ν z,?_,fun i => ?_⟩
  · exact ((plain_works (P:=P) d g.val m.fit m.orders hT hm hz).left a.2.val).mono le_rfl
      (le_add_of_nonneg_right hr)
  · have hgood := u.good i
    have hkm : (m.m:ℝ) ≤ exp w.T :=
      (Nat.cast_le.mpr ((Nat.le_add_left ..).trans (hk i))).trans (u.le_exp i)
    have hkz : ((jump s (L i) z).natAbs:ℝ) ≤ exp w.T := by
      exact (Nat.cast_le.mpr
        ((natAbs_residue (show 0 < modulus s (L i) from pow_pos hgood.pos _) _).trans
        ((Nat.le_add_right ..).trans (hk i)))).trans (u.le_exp i)
    refine ⟨_,?_,repairLine_copies (jump_dvd (s:=s) (L i) z)⟩
    have v := (repair_works (P:=P) (R:=R) (z':=z) d (w.rep (L i) g.val) m.fit
      hgood.pos w.bpos hb w.Tpos hkm hkz hgood.cost he).left a.2.val
    have hj : jump s (L i) 0 = 0 := Int.zero_emod _
    dsimp only
    rw [hj]
    exact v

theorem Room.line_ride (u : w.Room L k) (m : Mesh P) {T ε : ℝ}
    (hk : ∀ i, modulus s (L i) + m.m ≤ k) (hb : w.b ≤ m.ν)
    (he : (w.b:ℝ) ≤ ε * m.ν)
    (hT : 0 ≤ T) (hm : (m.m:ℝ) ≤ exp T)
    (d : Direction σ s) (z : ℤ) (hz : (z.natAbs:ℝ) ≤ exp T) :
    (w.route R L).ride (row m d 0) (row m d z)
      (w.lineFee m T) (w.lineErr m ε) := by
  apply row_ride
  intro g t ht
  exact u.line_forward m hk hb he hT hm d g t (ht ▸ hz)

end Singmaster.Transport.Window
end

end Src251

section Src252

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph OAI.NumberTheory.ABC.Transport
open Real (exp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s]
  {P : Profile σ s} {D E : Type} [Fintype D] [Fintype E]
  {h : ℝ × ℝ} {r : ℝ} (C : Routing (Γ σ s) (ℝ × ℝ))

omit [Fintype σ] in
theorem batch_right {x y : D × E → Γ σ s}
    (u : ∀ e, C.ride (fun j => x (j,e)) (fun j => y (j,e)) h r) : C.ride x y h r := by
  let e := Equiv.prodComm D E
  have v : C.ride (x ∘ e.symm) (y ∘ e.symm) h r := C.batch u
  exact C.reindex v e e

def growth (s : ℕ) (L : ℝ) := L + gap s L

theorem le_growth (s : ℕ) {L : ℝ} (hL : 0 ≤ L) : L ≤ growth s L :=
  le_add_of_nonneg_right (by unfold gap; positivity)

namespace Geometry
variable (Gm : Geometry σ s) (m : Mesh P) (L d : ℝ)

def off := offsetCost σ s Gm.c₀ Gm.A * exp d * exp (-13*L/16)
def lossTail := (Box.cost σ s Gm.c₀:ℝ)*exp 1*exp (L-growth s L)
def stepErr (r : ℝ) := (Gm.n:ℝ)*(Gm.off L d + r + Gm.off L d) + Gm.lossTail L
def stepH (h : ℝ × ℝ) := Gm.n • h
abbrev LengthSpace := Level σ s (growth s L) × Level σ s L × m.Slots

variable {Gm m L d C}
variable {y : Γ σ s} (Q : Path y.val 1 (Gm.A*radius (growth s L)) Gm.n)

def place (k : ℕ) : Γ σ s := ⟨Q.mask k,Q.integral k⟩

@[simp] theorem place_zero : Gm.place Q 0 = 1 := Subtype.ext Q.start
@[simp] theorem place_top : Gm.place Q Gm.n = y := Subtype.ext Q.finish
theorem place_step (k : ℕ) :
    Gm.place Q (k+1) = Gm.place Q k * stroke (Q.dir k) (Q.t k) := Subtype.ext (Q.step_eq k)

variable (hL : 0 ≤ L) (hd : d ≤ 15*L/16) (hm : (m.m:ℝ) ≤ exp (d+L/16))
  (u : ∀ i t, Int.natAbs t ≤ Gm.A*radius (growth s L) →
    C.ride (row m i 0) (row m i t) h r)

include hL hd hm in
theorem offset_match (k : ℕ) (j : m.Slots) :
    Match (fun a : Level σ s L => box a * Gm.place Q k * row m (Q.dir k) 0 j)
      (fun a => box a * Gm.place Q k) (Gm.off L d) := by
  apply match_lift
  have hj : (((j.1.val:ℤ).natAbs):ℝ) ≤ exp (d+L/16) := by
    rw [Int.natAbs_natCast]
    exact (Nat.cast_le.mpr j.1.isLt.le).trans hm
  simp only [row,zero_add]
  exact match_expansion_offset Gm.basis Gm.factor_pos hL hd Q k (Q.dir k) _ hj

include hL hd hm u in
theorem move (k : ℕ) :
    C.ride (fun a : Level σ s L × m.Slots => box a.1 * Gm.place Q k)
      (fun a => box a.1 * Gm.place Q (k+1)) h (Gm.off L d + r + Gm.off L d) := by
  have A : C.ride
      (fun a : Level σ s L × m.Slots => box a.1 * Gm.place Q k * row m (Q.dir k) 0 a.2)
      (fun a => box a.1 * Gm.place Q k) 0 (Gm.off L d) :=
    batch_right C fun j => C.of_match (Gm.offset_match Q hL hd hm k j)
  have B : C.ride
      (fun a : Level σ s L × m.Slots => box a.1 * Gm.place Q k * row m (Q.dir k) 0 a.2)
      (fun a => box a.1 * Gm.place Q k * row m (Q.dir k) (Q.t k) a.2) h r :=
    C.batch fun a => C.leftTranslate mul_assoc (u _ _ (Q.step_bound k)) (box a * Gm.place Q k)
  have E : C.ride
      (fun a : Level σ s L × m.Slots => box a.1 * Gm.place Q k * row m (Q.dir k) (Q.t k) a.2)
      (fun a => box a.1 * Gm.place Q (k+1)) 0 (Gm.off L d) := by
    apply batch_right
    intro j
    apply C.of_match
    have hm₁ := Gm.offset_match Q hL hd hm k j
    simpa only [place_step,mul_assoc,row_slide] using hm₁.map (· * stroke (Q.dir k) (Q.t k))
  simpa only [zero_add,add_zero] using C.trans (C.trans (C.symm A) B) E

include hL hd hm u in
theorem walk (k : ℕ) :
    C.ride (fun a : Level σ s L × m.Slots => box a.1)
      (fun a => box a.1 * Gm.place Q k) (k • h)
      ((k:ℝ)*(Gm.off L d + r + Gm.off L d)) := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,zero_smul,place_zero,mul_one] using
      C.refl (fun a : Level σ s L × m.Slots => box a.1)
  | succ k ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact C.trans ih (Gm.move Q hL hd hm u k)

include hL hd hm u in
theorem walk_to (y : Level σ s (growth s L)) :
    C.ride (fun a : Level σ s L × m.Slots => box a.1)
      (fun a => box a.1 * box y) (Gm.stepH h)
      ((Gm.n:ℝ)*(Gm.off L d + r + Gm.off L d)) := by
  obtain ⟨Q⟩ := Gm.path _ (radius_pos _) y.val y.mem y.bounded
  have e := Gm.walk (y:=box y) Q hL hd hm u Gm.n
  rw [place_top (y:=box y) Q] at e
  exact e

include hL in
theorem tail (Gm : Geometry σ s) (a : Level σ s L) :
    Match (fun y : Level σ s (growth s L) => box a * box y) box (Gm.lossTail L) := by
  apply match_lift
  change Match (fun y : Level σ s (growth s L) => a.val*y.val) Box.val _
  exact match_left_level (g:=a.val) (L:=L) (Y:=growth s L) Gm.basis hL
    (le_growth s hL) a.mem a.bounded

include hL hd hm u in
theorem expand :
    C.Shuttle (box : Level σ s L → Γ σ s) (box : Level σ s (growth s L) → Γ σ s)
      (Gm.stepH h) (Gm.stepErr L d r) (Fintype.card (LengthSpace m L)) := by
  have U : C.ride (fun a : LengthSpace m L => box a.2.1)
      (fun a => box a.2.1 * box a.1) (Gm.stepH h)
      ((Gm.n:ℝ)*(Gm.off L d + r + Gm.off L d)) :=
    C.batch fun y => Gm.walk_to hL hd hm u y
  have V : C.ride (fun a : LengthSpace m L => box a.2.1 * box a.1) (fun a => box a.1)
      0 (Gm.lossTail L) := by
    apply batch_right
    intro j
    exact C.of_match (Gm.tail hL j.1)
  have hf : EvenFibers (fun a : LengthSpace m L => a.2.1) :=
    EvenFibers.fst.comp EvenFibers.snd
  refine Routing.Shuttle.of_ride (f:=fun a : LengthSpace m L => a.2.1)
    (g:=(Prod.fst : LengthSpace m L → _)) hf EvenFibers.fst ?_
  have t := C.trans U V
  rw [add_zero] at t
  exact t

variable {R I : Type} [CommRing R] [IsDomain R] [CharZero R] {T : ℝ}
variable (hT : 0 ≤ T) (hnode : (m.m:ℝ) ≤ exp T)
  (hstep : ((Gm.A*radius (growth s L):ℕ):ℝ) ≤ exp T)

include hL hd hm hT hnode hstep in
theorem simple_step :
    (simple R P).Shuttle (box : Level σ s L → Γ σ s) (box : Level σ s (growth s L) → Γ σ s)
      (Gm.stepH (m.fee T,0)) (Gm.stepErr L d m.err) (Fintype.card (LengthSpace m L)) :=
  Gm.expand hL hd hm fun l t ht => simple_ride m l t T hT hnode ((Nat.cast_le.mpr ht).trans hstep)

include hL hd hm hT hnode hstep in
theorem folded_step {w : Window P} {ℓ : I → ℕ} {k : ℕ} {ε : ℝ}
    (hr : w.Room ℓ k) (hk : ∀ i, Window.modulus s (ℓ i) + m.m ≤ k) (hb : w.b ≤ m.ν)
    (he : (w.b:ℝ) ≤ ε*m.ν) :
    (w.route R ℓ).Shuttle (box : Level σ s L → Γ σ s) (box : Level σ s (growth s L) → Γ σ s)
      (Gm.stepH (w.lineFee m T)) (Gm.stepErr L d (w.lineErr m ε)) (Fintype.card (LengthSpace m L)) :=
  Gm.expand hL hd hm fun l t ht =>
    hr.line_ride m hk hb he hT hnode l t ((Nat.cast_le.mpr ht).trans hstep)

end Geometry
end Singmaster.Transport
end

end Src252

section Src253

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph OAI.NumberTheory.ABC.Transport
open Real (exp)

variable {σ I D E R : Type} [Fintype σ] [CommRing R] [IsDomain R] {s b : ℕ}
  [NeZero s] {P : Profile σ s} [Fintype D] [Fintype E] {L : I → ℕ}
  {h k : ℝ × ℝ} {r t : ℝ}

structure Both (R : Type) [CommRing R] (P : Profile σ s) (L : I → ℕ) (b : ℕ)
    (x y : D → G σ s ℤ) (x' y' : I → D → G σ s ℤ) (h : ℝ × ℝ) (r : ℝ) : Prop where
  outward : Joint R P L b x y x' y' h r
  inward : Joint R P L b y x y' x' h r

namespace Both
variable {x y z : D → G σ s ℤ} {x' y' z' : I → D → G σ s ℤ}

theorem trans (u : Both R P L b x y x' y' h r) (v : Both R P L b y z y' z' k t) :
    Both R P L b x z x' z' (h+k) (r+t) := by
  refine ⟨u.outward.trans v.outward,?_⟩
  rw [add_comm h k,add_comm r t]
  exact v.inward.trans u.inward

theorem block {x y : D × E → G σ s ℤ} {x' y' : I → D × E → G σ s ℤ}
    (u : ∀ e, Both R P L b (fun j => x (j,e)) (fun j => y (j,e))
      (fun i j => x' i (j,e)) (fun i j => y' i (j,e)) h r) :
    Both R P L b x y x' y' h r :=
  ⟨Joint.block fun e => (u e).outward,Joint.block fun e => (u e).inward⟩

theorem first {x y : E × D → G σ s ℤ} {x' y' : I → E × D → G σ s ℤ}
    (u : ∀ e, Both R P L b (fun j => x (e,j)) (fun j => y (e,j))
      (fun i j => x' i (e,j)) (fun i j => y' i (e,j)) h r) :
    Both R P L b x y x' y' h r :=
  ⟨Joint.first fun e => (u e).outward,Joint.first fun e => (u e).inward⟩

theorem reindex (u : Both R P L b x y x' y' h r) (e : E ≃ D) :
    Both R P L b (x ∘ e) (y ∘ e) (fun i => x' i ∘ e) (fun i => y' i ∘ e) h r :=
  ⟨u.outward.reindex e e,u.inward.reindex e e⟩

theorem same (hu : Match x y r) :
    Both R P L b x y (fun _ => x) (fun _ => y) 0 r :=
  ⟨Joint.perm hu id (fun _ => id), Joint.perm hu.symm id (fun _ => id)⟩

end Both

variable [DecidableEq σ] {w : Window P} {Z Y : ℝ} {K : ℕ}

structure Masks (s : ℕ) [NeZero s] (L : I → ℕ)
    (x : D → G σ s ℤ) (u : I → D → G σ s ℤ) (Y : ℝ) (K : ℕ) : Prop where
  inside : ∀ j, x j ∈ lattice σ s
  inside' : ∀ i j, u i j ∈ lattice σ s
  large : ∀ j, Bounded (radius Y) (x j)
  small : ∀ i j, Bounded K (u i j)
  congr : ∀ i j, reduce (Window.modulus s (L i)) (x j) =
    reduce (Window.modulus s (L i)) (u i j)

namespace Window

theorem route_both {x y : D → Γ σ s} (h₀ : (w.route R L).ride x y h r) :
    Both R P L w.b ((w.folded L).actual x) ((w.folded L).actual y)
      ((w.folded L).proxy x) ((w.folded L).proxy y) h r :=
  ⟨Display.forward h₀,Display.backward h₀⟩

variable [CharZero R]

theorem switch_both (hl : ∀ i, w.Allowed (L i)) (x : D → G σ s ℤ)
    (u v : I → D → G σ s ℤ)
    (hu : ∀ i j, w.End (u i j)) (hv : ∀ i j, w.End (v i j))
    (he : ∀ i j, reduce (modulus s (L i)) (u i j) = reduce (modulus s (L i)) (v i j)) :
    Both R P L w.b (w.liftEdge x) (w.liftEdge x)
      (fun i => w.liftEdge (u i)) (fun i => w.liftEdge (v i))
      (w.fee,w.fee) w.err :=
  ⟨w.switch hl x u v hu hv he,w.switch hl x v u hv hu fun i j => (he i j).symm⟩

def rim (w : Window P) (Y Z : ℝ) :=
  (Box.cost σ s w.geom.c₀:ℝ)*exp 1*exp (Y-Z)

theorem enter {T : ℝ} (hr : w.Room L K) (ht : 0 ≤ T) (ht' : T ≤ w.B)
    (hs : radius T ≤ w.M) (f : D → Level σ s T) :
    Both R P L w.b (fun a : D × w.Pad => a.2.2.val)
      ((w.folded L).actual (box ∘ f)) (fun _ a => a.2.2.val)
      ((w.folded L).proxy (box ∘ f)) (0 + (w.fee,w.fee)) (w.rim T w.B + w.err) := by
  let x := fun j => (f j).val
  have p : Both R P L w.b (fun a : D × w.Pad => a.2.2.val)
      (w.liftEdge x) (fun _ a => a.2.2.val) (fun _ => w.liftEdge x) 0 (w.rim T w.B) := by
    refine Both.first fun j => Both.first fun _ => Both.same ?_
    exact (match_right_level (L:=T) (Y:=w.B) (g:=x j)
      w.geom.basis ht ht' (f j).mem (f j).bounded).symm
  refine p.trans (switch_both hr.good x (fun _ => x) (fun i j => w.rep (L i) (x j))
    (fun _ j => ⟨(f j).mem,(f j).bounded.mono hs⟩) (fun i j => hr.rep_end i (f j).mem)
    (fun i j => (w.rep_reduce _ _).symm))

variable {x : D → G σ s ℤ} {u : I → D → G σ s ℤ}

def reach (w : Window P) (f : E → Level σ s Z) (x : D → G σ s ℤ)
    (a : (E × D) × w.Pad) := w.edge ((f a.1.1).val * x a.1.2) a.2

def reachAux (w : Window P) (L : I → ℕ) (f : E → Level σ s Z)
    (u : I → D → G σ s ℤ) (i : I) (a : (E × D) × w.Pad) :=
  w.edge (w.rep (L i) (f a.1.1).val * u i a.1.2) a.2

theorem insert (hr : w.Room L K) (hy : 0 ≤ Y) (hy' : Y ≤ Z)
    (hx : Masks s L x u Y K) {f : E → Level σ s Z} (hf : EvenFibers f) :
    Both R P L w.b ((w.folded L).actual (fun a : E × D => box (f a.1)))
      (w.reach f x) ((w.folded L).proxy (fun a : E × D => box (f a.1)))
      (w.reachAux L f u) (0 + (w.fee,w.fee)) (w.rim Y Z + w.err) := by
  let g (j : D) : Γ σ s := ⟨x j,hx.inside j⟩
  let a := fun j : E × D => box (f j.1)
  let c := fun j : E × D => box (f j.1) * g j.2
  have p : (w.route R L).ride a c 0 (w.rim Y Z) := by
    apply batch_right
    intro j
    have mt : Match (fun v : Level σ s Z => box v * g j) box (w.rim Y Z) := by
      apply match_lift
      change Match (fun v : Level σ s Z => v.val*x j) Box.val _
      exact match_right_level (L:=Y) (Y:=Z) (g:=x j)
        w.geom.basis hy hy' (hx.inside j) (hx.large j)
    exact (w.route R L).pullback ((w.route R L).of_match mt.symm) hf
  let left := fun i j => w.rep (L i) (c j).val
  let right := fun i (j : E × D) => w.rep (L i) (f j.1).val * u i j.2
  have hl (i j) : w.End (left i j) := hr.rep_end i (c j).property
  have hu (i j) : w.End (right i j) :=
    hr.mul_end i (f j.1).mem (hx.inside' i j.2) (hx.small i j.2)
  have he (i j) : reduce (modulus s (L i)) (left i j) = reduce (modulus s (L i)) (right i j) := by
    change reduce _ (w.rep _ ((f j.1).val*x j.2)) =
      reduce _ (w.rep _ (f j.1).val*u i j.2)
    rw [w.rep_reduce,map_mul,map_mul,w.rep_reduce,hx.congr i j.2]
  exact (route_both p).trans
    (switch_both hr.good (fun j => (c j).val) left right hl hu he)

def mouth (w : Window P) := (0 : ℝ × ℝ) + (w.fee,w.fee)
def arm (w : Window P) (h : ℝ × ℝ) := w.mouth + h + w.mouth
def toll (w : Window P) (T Y Z r : ℝ) :=
  (w.rim T w.B + w.err) + r + (w.rim Y Z + w.err)

theorem embark {T : ℝ} (hr : w.Room L K) (ht : 0 ≤ T) (ht' : T ≤ w.B)
    (hs : radius T ≤ w.M) (hy : 0 ≤ Y) (hy' : Y ≤ Z) (hx : Masks s L x u Y K)
    {f₀ : E → Level σ s T} {f : E → Level σ s Z} (hf : EvenFibers f)
    (p : (w.route R L).ride (box ∘ f₀) (box ∘ f) h r) :
    Both R P L w.b (fun a : (E × D) × w.Pad => a.2.2.val)
      (w.reach f x) (fun _ a => a.2.2.val) (w.reachAux L f u)
      (w.arm h) (w.toll T Y Z r) := by
  have t : (w.route R L).ride
      (fun a : E × D => box (f₀ a.1)) (fun a => box (f a.1)) h r :=
    batch_right _ fun _ => p
  exact ((enter hr ht ht' hs (fun a : E × D => f₀ a.1)).trans
    (route_both t)).trans (insert hr hy hy' hx hf)

end Window
end Singmaster.Transport
end

end Src253

section Src254

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt Filter
open scoped Classical

variable {σ I D E A R S : Type} [Fintype σ] [CommRing R] [IsDomain R] [CommRing S]
  {s b : ℕ} [NeZero s] {P : Profile σ s}
  [Fintype D] [Fintype E] [Fintype A] {L : I → ℕ}
  {h k r t : ℝ}

abbrev Deck (E D A : Type) := (E × D) × A
def attach (a : E → A → G σ s ℤ) (x : D → G σ s ℤ) (j : Deck E D A) :=
  a j.1.1 j.2 * x j.1.2

structure Shell (R : Type) [CommRing R] (P : Profile σ s)
    (y : Deck E D A → G σ s ℤ) (a : E → A → G σ s ℤ) (x : D → G σ s ℤ)
    (h r : ℝ) where
  go : Matrix (Deck E D A) (Deck E D A) R
  back : Matrix (Deck E D A) (Deck E D A) R
  outward : Works P y (attach a x) go h r
  inward : Works P (attach a x) y back h r

namespace Shell
variable {y : Deck E D A → G σ s ℤ} {a : E → A → G σ s ℤ} {x : D → G σ s ℤ}
  (c : Shell R P y a x h r)

def replicate (E A : Type) (M : Matrix D D R) : Matrix (Deck E D A) (Deck E D A) R :=
  Matrix.blockDiagonal (fun _ : A => firstBlock (fun _ : E => M))
def run (M : Matrix D D R) := c.back * (replicate E A M * c.go)

theorem design {M : Matrix D D R} (hm : Design M k) :
    Design (c.run M) (h + k + h) :=
  (c.outward.toDesign.trans (Design.block fun _ => Design.first fun _ => hm)).trans c.inward.toDesign

variable {a' : E → A → G σ s ℤ} {x' : D → G σ s ℤ} {h' r' : ℝ}

def CopiesTo (u : Shell R P y a' x' h' r') (ℓ b : ℕ) :=
  Copies ℓ b u.go c.go ∧ Copies ℓ b u.back c.back

omit [IsDomain R] in
theorem models {u : Shell R P y a' x' h' r'} {ℓ : ℕ} (hu : c.CopiesTo u ℓ b)
    {f : R →+* S} (hf : (ℓ:S)^b = 0) {M N : Matrix D D R}
    (hm : Models f N M) : Models f (u.run N) (c.run M) :=
  ((Models.exact' (hu.1 S f hf)).trans (hm.first_copies.copies)).trans
    (Models.exact' (hu.2 S f hf))

variable {p : ℕ} [Fact p.Prime]

omit [IsDomain R] in
theorem replicate_sends {f : R →+* ZMod p} {g : Wig σ s p} {z : W p s (ZMod p)}
    {M : Matrix D D R}
    (hm : ∀ g : Wig σ s p, Sends f (P.view g x) (P.view (g*tau z) x) M t) :
    Sends f (P.view g (attach a x)) (P.view (g*tau z) (attach a x)) (replicate E A M) t := by
  apply Sends.block
  intro i
  apply Sends.first
  intro j
  have he (u : Wig σ s p) :
      (fun d => P.view u (attach a x) ((j,d),i)) = P.view (u * castMask p (a j i)) x := by
    funext d
    simp only [Profile.view,attach,map_mul,mul_assoc]
  rw [he,he,mul_assoc g,(tau_commute z _).eq,← mul_assoc]
  exact hm _

omit [IsDomain R] in
theorem sends :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
      (g : Wig σ s p) (z : W p s (ZMod p)) (M : Matrix D D R) (t : ℝ),
      (∀ v : Wig σ s p, Sends f (P.view v x) (P.view (v*tau z) x) M t) →
      Sends f (P.view g y) (P.view (g*tau z) y) (c.run M) (r+t+r) := by
  filter_upwards [c.outward.sends,c.inward.sends] with p h₀ h₁
  intro _ f g z M t hm
  exact ((h₀ f g).trans (replicate_sends (a:=a) (g:=g) hm)).trans (h₁ f (g*tau z))

omit [IsDomain R] in
theorem of_both {v : ℝ × ℝ} {a' : I → E → A → G σ s ℤ} {x' : I → D → G σ s ℤ}
    (h₀ : Both R P L b y (attach a x) (fun _ => y) (fun i => attach (a' i) (x' i)) v r) :
    ∃ c : Shell R P y a x v.1 r, ∀ i, ∃ u : Shell R P y (a' i) (x' i) v.2 r,
      c.CopiesTo u (L i) b := by
  obtain ⟨M,hm,hm'⟩ := h₀.outward
  obtain ⟨N,hn,hn'⟩ := h₀.inward
  refine ⟨⟨M,N,hm,hn⟩,fun i => ?_⟩
  obtain ⟨M',hp,hp'⟩ := hm' i
  obtain ⟨N',hq,hq'⟩ := hn' i
  exact ⟨⟨M',N',hp,hq⟩,hp',hq'⟩

end Shell

namespace Window
variable [DecidableEq σ] [CharZero R] {w : Window P} {T Y Z : ℝ} {K : ℕ}
  {x : D → G σ s ℤ} {u : I → D → G σ s ℤ} {v : ℝ × ℝ}

def buffer (w : Window P) (a : Deck E D w.Pad) := a.2.2.val
def outside (w : Window P) (f : E → Level σ s Z) (j : E) (a : w.Pad) :=
  a.2.val * (f j).val
def inside (w : Window P) (f : E → Level σ s Z) (ℓ : ℕ) (j : E) (a : w.Pad) :=
  a.2.val * w.rep ℓ (f j).val

theorem shells (hr : w.Room L K) (ht : 0 ≤ T) (ht' : T ≤ w.B)
    (hs : radius T ≤ w.M) (hy : 0 ≤ Y) (hy' : Y ≤ Z) (hx : Masks s L x u Y K)
    {f₀ : E → Level σ s T} {f : E → Level σ s Z} (hf : EvenFibers f)
    (p : (w.route R L).ride (box ∘ f₀) (box ∘ f) v r) :
    ∃ c : Shell R P w.buffer (w.outside f) x (w.arm v).1 (w.toll T Y Z r),
      ∀ i, ∃ a : Shell R P w.buffer (w.inside f (L i)) (u i) (w.arm v).2 (w.toll T Y Z r),
        c.CopiesTo a (L i) w.b := by
  refine Shell.of_both (a':=fun i => w.inside f (L i)) (x':=u) ?_
  have h₀ : w.reach f x = attach (w.outside f) x := by
    funext j
    exact (mul_assoc ..).symm
  have h₁ : w.reachAux L f u = fun i => attach (w.inside f (L i)) (u i) := by
    funext i j
    exact (mul_assoc ..).symm
  rw [← h₀, ← h₁]
  exact embark hr ht ht' hs hy hy' hx hf p

end Window
end Singmaster.Transport
end

end Src254

section Src255

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt Filter
open scoped Classical

variable {σ I D E A U R S : Type} [Fintype σ] [CommRing R] [IsDomain R] [CommRing S]
  {s b : ℕ} [NeZero s] {P : Profile σ s}
  [Fintype D] [Fintype E] [Fintype A] [Fintype U] {L : I → ℕ}
  {h h' k r r' t : ℝ}

structure Jacket (R : Type) [CommRing R] (P : Profile σ s) (y : U → G σ s ℤ)
    (x : D → G σ s ℤ) (h r : ℝ) where
  run : Matrix D D R → Matrix U U R
  design : ∀ {M k}, Design M k → Design (run M) (h+k+h)
  sends : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
    (g : Wig σ s p) (z : W p s (ZMod p)) (M : Matrix D D R) (t : ℝ),
    (∀ v : Wig σ s p, Sends f (P.view v x) (P.view (v*tau z) x) M t) →
    Sends f (P.view g y) (P.view (g*tau z) y) (run M) (r+t+r)

namespace Jacket
variable {x x' : D → G σ s ℤ} {y y₀ : U → G σ s ℤ}
  (c : Jacket R P y x h r) (u : Jacket R P y x' h' r')

def Simulates (ℓ b : ℕ) : Prop :=
  ∀ (S : Type) [CommRing S] (f : R →+* S), (ℓ:S)^b = 0 →
    ∀ {N M}, Models f N M → Models f (u.run N) (c.run M)

def layout {A B : Matrix U U R} (e : Works P y₀ y A k t) (d : Works P y y₀ B k t) :
    Jacket R P y₀ x (k+h) (t+r) where
  run M := B*(c.run M*A)
  design := by
    intro M l hm
    have hg := (e.toDesign.trans (c.design hm)).trans d.toDesign
    rwa [show k+(h+l+h)+k=k+h+l+(k+h) by ring] at hg
  sends := by
    filter_upwards [e.sends,d.sends,c.sends] with p ha hb hc
    intro _ f g z M l hm
    have hg := ((ha f g).trans (hc f g z M l hm)).trans (hb f (g*tau z))
    rwa [show t+(r+l+r)+t=t+r+l+(t+r) by ring] at hg

theorem layout_simulates {ℓ : ℕ} (hu : c.Simulates u ℓ b)
    {A B : Matrix U U R} (e : Works P y₀ y A k t) (d : Works P y y₀ B k t) :
    (c.layout e d).Simulates (u.layout e d) ℓ b := by
  intro S _ f hf N M hm
  exact ((Models.exact' (A:=A) (C:=A) rfl).trans (hu S f hf hm)).trans
    (Models.exact' (A:=B) (C:=B) rfl)

omit [IsDomain R] in
theorem Simulates.model {ℓ : ℕ} {c : Jacket R P y x h r} {u : Jacket R P y x' h' r'}
    (hu : c.Simulates u ℓ b) {f : R →+* S} (hf : (ℓ:S)^b = 0)
    {N M : Matrix D D R} (hm : Models f N M) : Models f (u.run N) (c.run M) :=
  hu S f hf hm

end Jacket
namespace Shell
variable {y : Deck E D A → G σ s ℤ} {a a' : E → A → G σ s ℤ}
  {x x' : D → G σ s ℤ}

def jacket (c : Shell R P y a x h r) : Jacket R P y x h r :=
  ⟨c.run, fun hm => c.design hm,c.sends⟩

theorem CopiesTo.simulates {ℓ : ℕ} {c : Shell R P y a x h r} {u : Shell R P y a' x' h' r'}
    (hu : c.CopiesTo u ℓ b) : c.jacket.Simulates u.jacket ℓ b := by
  intro S _ f hf N M hm
  exact c.models hu hf hm

end Shell

structure Encloses (R : Type) [CommRing R] (P : Profile σ s) (y : U → G σ s ℤ)
    (L : I → ℕ) (b : ℕ) (x : D → G σ s ℤ) (u : I → D → G σ s ℤ) (h : ℝ × ℝ) (r : ℝ) where
  actual : Jacket R P y x h.1 r
  proxy : ∀ i, Jacket R P y (u i) h.2 r
  sim : ∀ i, actual.Simulates (proxy i) (L i) b

theorem enclose {v : ℝ × ℝ} {x : D → G σ s ℤ} {u : I → D → G σ s ℤ}
    {a : E → A → G σ s ℤ} {a' : I → E → A → G σ s ℤ}
    {y₀ y : Deck E D A → G σ s ℤ} {B C : Matrix (Deck E D A) (Deck E D A) R}
    (e : Works P y₀ y B k t) (d : Works P y y₀ C k t)
    (h₀ : Both R P L b y (attach a x) (fun _ => y) (fun i => attach (a' i) (u i)) v r) :
    Nonempty (Encloses R P y₀ L b x u ((k,k)+v) (t+r)) := by
  obtain ⟨c,hu⟩ := Shell.of_both h₀
  choose j hj using hu
  exact ⟨⟨c.jacket.layout e d,fun i => (j i).jacket.layout e d,
    fun i => Jacket.layout_simulates _ _ (hj i).simulates e d⟩⟩

end Singmaster.Transport
end

end Src255
