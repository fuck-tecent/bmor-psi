import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo14

/-!
Erdős #188: discrete radial positive-definite kernels.
This chapter reduces the abstract target to one finite signed-span statement
for the constructible real numbers. The concrete complex chart is separate.
Mathematical provenance (original formalization):
* OpenAI, The Euclidean plane is not five-colorable (2026), rigidity section.
  The quadratic identity in RadiusPair and finite angular selection are motivated
  by https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/rigidity.tex
  (openai/math: Apache-2.0). No source-code excerpt from the cited work is inserted here.
* R. Hoff, G. Hu and Y. Liu, Euclidean Ramsey Theory for Lines and Finite
  Configurations, arXiv:2611.14131, §2 (context).
* S. Simons, A convergence theorem with boundary, Pac. J. Math. 40 (1972).
  See RadiusBoundary in P188Station for a finite-deficit form.
All the used mathematical implications, including averaging, remain subject
to the kernel. Each submodule is marked to preserve reproducibility.
-/

-- RadiusGramOps.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
variable {κ η : X→X→R} {L T : List (R×X)} {x y : X}


def row (κ : X→X→R) (x : X) (L : List (R×X)) := total L (fun i => i.1*κ x i.2)
def mass (L : List (R×X)) := total L Prod.fst
def draw (f : X→Y) (L : List (R×X)) := L.map (fun i => (i.1,f i.2))
def scaleRow (f : X→R) (L : List (R×X)) := L.map (fun i => (i.1*f i.2,i.2))

section Ring
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem gram_cons_l (κ : X→X→R) (x : X) (a : R) (L T : List (R×X)) :
    gram κ ((a,x)::L) T = a*row κ x T + gram κ L T := by
  unfold gram row
  rw [total,←tsum_mul]
  congr 1;congr 1
  funext i
  grind

theorem gram_append_l (κ : X→X→R) (L T V : List (R×X)) :
    gram κ (L++T) V = gram κ L V + gram κ T V := by
  unfold gram
  rw [tsum_app]

theorem gram_draw (κ : Y→Y→R) (f g : X→Y) (L T : List (R×X)) :
    gram κ (draw f L) (draw g T) = gram (fun x y => κ (f x) (g y)) L T := by
  unfold gram draw
  simp only [tsum_map]

theorem gram_scale (κ : X→X→R) (f : X→R) (L T : List (R×X)) :
    gram κ (scaleRow f L) (scaleRow f T) =
      gram (fun x y => f x*f y*κ x y) L T := by
  unfold gram scaleRow
  simp only [tsum_map]
  congr 1;funext i
  congr 1;funext j
  grind

theorem gram_const (L T : List (R×X)) (a : R) :
    gram (fun _ _ => a) L T = a*mass L*mass T := by
  unfold gram mass
  rw [←tsum_mul L a,←tsum_mul' L]
  congr 1;funext i
  rw [←tsum_mul]
  congr 1;funext j
  grind

theorem gram_sub (L T : List (R×X)) (κ η : X→X→R) :
    gram (fun x y => κ x y - η x y) L T = gram κ L T - gram η L T := by
  have e := gram_lin L T κ η 1 (-1)
  rw [show (fun x y => 1*κ x y+-1*η x y)=(fun x y => κ x y-η x y)
    by funext x y;grind] at e
  grind

theorem gram_fac (L T : List (R×X)) (κ : X→X→R) (a : R) :
    gram (fun x y => a*κ x y) L T = a*gram κ L T := by
  have e := gram_lin L T κ κ a 0
  rw [show (fun x y => a*κ x y+0*κ x y)=(fun x y => a*κ x y)
    by funext x y;grind] at e
  grind

theorem gram_sum (L T : List (R×X)) (κ η : X→X→R) :
    gram (fun x y => κ x y + η x y) L T = gram κ L T + gram η L T := by
  have e := gram_lin L T κ η 1 1
  rw [show (fun x y => 1*κ x y+1*η x y)=(fun x y => κ x y+η x y)
    by funext x y;grind] at e
  grind

theorem gram_sym (h : ∀ x y,κ x y=κ y x) (L T : List (R×X)) :
    gram κ L T = gram κ T L := by
  unfold gram
  rw [tsum_swap L T (fun i j => i.1*j.1*κ i.2 j.2)]
  congr 1;funext i
  congr 1;funext j
  rw [h]
  grind

theorem gram_cons (h : ∀ x y,κ x y=κ y x) (x : X) (a : R) (L : List (R×X)) :
    gram κ ((a,x)::L) ((a,x)::L) = gram κ L L + 2*a*row κ x L+a*a*κ x x := by
  rw [gram_cons_l,gram_sym h L,gram_cons_l]
  unfold row
  rw [total]
  grind

end Ring

section PSD
omit [IsStrictOrderedRing R]

theorem PSD.pull {κ : Y→Y→R} (p : PSD κ) (f : X→Y) :
    PSD (fun x y => κ (f x) (f y)) :=
  ⟨fun x y => p.sym _ _,fun L => by rw [←gram_draw];exact p.pos _⟩

theorem PSD.reweight (p : PSD κ) (f : X→R) :
    PSD (fun x y => f x*f y*κ x y) :=
  ⟨fun x y => by rw [p.sym];grind,fun L => by rw [←gram_scale];exact p.pos _⟩

end PSD

theorem PSD.pair (p : PSD κ) (x y : X) (a b : R) :
    0 ≤ a*a*κ x x + 2*a*b*κ x y + b*b*κ y y := by
  have z := p.pos [(a,x),(b,y)]
  simp only [gram,total] at z
  rw [p.sym y x] at z
  grind

theorem PSD.diag (p : PSD κ) (x : X) : 0≤κ x x := by
  have := p.pair x x 1 0
  grind

theorem PSD.abs (p : PSD κ) (x y : X) : -(κ x x + κ y y) ≤ 2*κ x y ∧
    2*κ x y ≤ κ x x + κ y y := by
  have := p.pair x y 1 1
  have := p.pair x y 1 (-1)
  grind

theorem PSD.zero_row (p : PSD κ) (h : κ x x = 0) (y : X) : κ x y = 0 := by
  have k := p.pair x y (κ y y+1) (-(κ x y))
  rw [h] at k
  have u := p.diag y
  have q := Erdos188.OrderFacts.rule_sq_nonneg (a:=κ x y)
  have := Erdos188.OrderFacts.rule_mul_nonneg q u
  have z : κ x y ^ 2=0 := by grind
  grind


/-- Polarization without taking a square root. -/
theorem PSD.gram_bound (p : PSD κ) (L T : List (R×X)) :
    -(gram κ L L + gram κ T T) ≤ 2*gram κ L T ∧
    2*gram κ L T ≤ gram κ L L + gram κ T T := by
  have f (a : R) : 0≤gram κ L L + 2*a*gram κ L T + a*a*gram κ T T := by
    let l := scaleRow (fun _ : X => a) T
    have h := p.pos (L++l)
    rw [gram_append_l,gram_sym p.sym _ (L++l),gram_append_l,gram_sym p.sym l (L++l),
      gram_append_l,gram_sym p.sym l L] at h
    have e : gram κ l l = a*a*gram κ T T := by
      rw [gram_scale,gram_fac]
    have j : gram κ L l = a*gram κ L T := by
      unfold l scaleRow gram
      rw [←tsum_mul]
      congr 1;funext i
      rw [tsum_map,←tsum_mul]
      congr 1;funext k
      dsimp
      grind
    grind
  have := f 1
  have := f (-1)
  grind

end Radius
end Erdos188

-- RadiusSchur.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
variable {κ η : X→X→R} {L T : List (R×X)} {x y : X}


def rest (x : X) (κ : X→X→R) := fun y z => κ y z - (κ x x)⁻¹*(κ x y*κ x z)

theorem PSD.rest (p : PSD κ) (x : X) : PSD (rest x κ) := by
  constructor
  · intro y z
    unfold Radius.rest
    rw [p.sym y z]
    grind
  · intro L
    have e := p.pos ((-(κ x x)⁻¹*row κ x L,x)::L)
    rw [gram_cons p.sym] at e
    unfold Radius.rest
    rw [gram_sub,gram_fac,gram_one]
    unfold row at *
    by_cases h : κ x x = 0
    · rw [h, Erdos188.OrderFacts.rule_inv_zero]
      have := p.pos L
      grind
    · grind

theorem PSD.rest_zero (p : PSD κ) (x y : X) : Radius.rest x κ x y = 0 := by
  unfold Radius.rest
  by_cases h : κ x x = 0
  · rw [p.zero_row h y,h];grind
  · grind

theorem PSD.schur (p : PSD κ) (q : PSD η) :
    PSD (fun x y => κ x y*η x y) := by
  constructor
  · intro x y;rw [p.sym x y,q.sym x y]
  · intro L
    induction L generalizing κ with
    | nil => exact Std.le_refl _
    | cons i L ih =>
      obtain ⟨a,x⟩ := i
      let d := (κ x x)⁻¹
      have t : 0≤d := by
        have t := p.diag x
        by_cases h : κ x x = 0
        · unfold d;rw [h,Erdos188.OrderFacts.rule_inv_zero]
        · have u := Erdos188.OrderFacts.rule_mul_nonneg (Erdos188.OrderFacts.rule_sq_nonneg (a:=d)) t
          unfold d at *
          grind
      let r := fun y z => Radius.rest x κ y z * η y z
      let s := fun y z => d * (κ x y*κ x z*η y z)
      have e : (fun y z => κ y z * η y z) = (fun y z => r y z + s y z) := by
        funext y z
        dsimp [r,s,d,Radius.rest]
        grind
      rw [e,gram_sum]
      have i : 0 ≤ gram s ((a,x)::L) ((a,x)::L) := ((q.reweight (κ x)).scale t).pos _
      have j : 0 ≤ gram r L L := ih (p.rest x)
      have u (y z) : r y z=r z y := by
        unfold r
        rw [(p.rest x).sym y z,q.sym y z]
      have b (y) : r x y=0 := by unfold r;rw [p.rest_zero];grind
      have c : row r x L = 0 := by
        unfold row
        rw [show (fun i : R×X => i.1*r x i.2)=(fun _ => 0)
          by funext w;rw [b];grind,collapse]
        grind
      rw [gram_cons u x,c,b]
      grind

end Radius
end Erdos188

-- RadiusMoment.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
variable {κ η : X→X→R} {L T : List (R×X)} {x y : X}


variable {f g : X→R}
theorem mean_ge (M : Mean X R) (h : Bounded f) (m : ∀ x,a≤f x) : a≤M.val f := by
  have := M.mono _ _ (Bounded.const a) h m
  rwa [M.const] at this

theorem mean_le (M : Mean X R) (h : Bounded f) (m : ∀ x,f x≤a) : M.val f≤a := by
  have := M.mono _ _ h (Bounded.const a) m
  rwa [M.const] at this

theorem mean_bound (M : Mean X R) (h : ∀ x,-a≤f x ∧ f x≤a) :
    -a≤M.val f ∧ M.val f≤a :=
  ⟨mean_ge M ⟨a,h⟩ (fun x => (h x).1),mean_le M ⟨a,h⟩ (fun x => (h x).2)⟩

theorem mean_sub (M : Mean X R) (h : Bounded f) (k : Bounded g) :
    M.val (fun x => f x-g x) = M.val f-M.val g := by
  rw [show (fun x => f x-g x)=(fun x => f x+(-1)*g x) by funext x;grind,
    M.add _ _ h (k.scale _),M.mul _ _ k]
  grind

theorem abs_mul {s:R} (h : -a≤r ∧ r≤a) (q : -b≤s ∧ s≤b) :
    -(a*b)≤r*s ∧ r*s≤a*b := by
  have := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤a-r by grind) (show 0≤b+s by grind)
  have := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤a-r by grind) (show 0≤b-s by grind)
  have := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤a+r by grind) (show 0≤b+s by grind)
  have := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤a+r by grind) (show 0≤b-s by grind)
  grind

theorem bd_mul (h : Bounded f) (k : Bounded g) : Bounded (fun x => f x*g x) := by
  obtain ⟨a,t⟩ := h
  obtain ⟨b,u⟩ := k
  exact ⟨a*b,fun x => abs_mul (t x) (u x)⟩

theorem bd_sub (h : Bounded f) (k : Bounded g) : Bounded (fun x => f x-g x) := by
  rw [show (fun x => f x-g x)=(fun x => f x+(-1)*g x) by funext x;grind]
  exact h.add (k.scale _)

theorem mean_sq (M : Mean X R) (h : Bounded f) :
    M.val f*M.val f ≤ M.val (fun x => f x*f x) := by
  let a := M.val f
  have z (x) : -(a*a) ≤ f x*f x - (2*a)*f x := by
    have := Erdos188.OrderFacts.rule_sq_nonneg (a:=f x - a)
    grind
  have b := mean_ge M (bd_sub (bd_mul h h) (h.scale (2*a))) z
  rw [mean_sub M (bd_mul h h) (h.scale _),M.mul _ _ h] at b
  unfold a at *
  grind

theorem mean_shift (M : Mean X R) (h : Bounded f) (k : Bounded g) (p : ∀x,f x ≤ g x+a) :
    M.val f ≤ M.val g+a := by
  have t := M.mono f _ h (k.add (Bounded.const a)) p
  rwa [M.add _ _ k (Bounded.const a),M.const] at t

theorem row_mean (M : Mean X R) (L : List (R×X)) (κ : X→X→R)
    (bd : ∀ y,Bounded (fun x => κ x y)) (e : ∀ y,M.val (fun x => κ x y)=a) :
    Bounded (fun x => row κ x L) ∧ M.val (fun x => row κ x L)=mass L*a := by
  obtain ⟨h,t⟩ := tsum_mean M L (fun i x => i.1*κ x i.2) (fun i => (bd i.2).scale _)
  refine ⟨h,t.trans ?_⟩
  unfold mass
  rw [←tsum_mul']
  congr 1;funext i
  rw [M.mul _ _ (bd i.2),e]

structure Flat (M : Mean X R) (κ : X→X→R) (d c : R) : Prop where
  bd : ∀ y,Bounded (fun x => κ x y)
  row : ∀ y,M.val (fun x => κ x y)=c
  diag : ∀ x,κ x x=d

variable {M : Mean X R} {c d : R}

theorem PSD.iterate (p : PSD κ) (m : Flat M κ d c) (a : R) (n : Nat) (L : List (R×X)) :
    0 ≤ gram κ L L + (n:R)*a*a*d +
      (2*(n:R)*a*mass L + ((n:R)*(n:R)-(n:R))*a*a)*c := by
  induction n generalizing L with
  | zero =>
    rw [Erdos188.OrderFacts.rule_natCast_zero]
    have := p.pos L
    grind
  | succ n ih =>
    obtain ⟨u,k⟩ := row_mean M L κ m.bd m.row
    let b := gram κ L L + a*a*d + (n:R)*a*a*d +
      (2*(n:R)*a*(a+mass L) + ((n:R)*(n:R)-(n:R))*a*a)*c
    have z (x) : 0 ≤ 2*a*row κ x L + b := by
      have z := ih ((a,x)::L)
      rw [gram_cons p.sym, m.diag,show mass ((a,x)::L)=a+mass L by rfl] at z
      unfold b
      grind
    have t := mean_ge M ((u.scale (2*a)).add (Bounded.const b)) z
    rw [M.add _ _ (u.scale _) (Bounded.const b),M.mul _ _ u,k,M.const] at t
    rw [Erdos188.OrderFacts.rule_natCast_succ]
    unfold b at *
    grind


theorem eventually_slope (complete : Complete R) (h : ∀n:Nat,0<(n:R) →0≤(n:R)*a+b) :
    0≤a := by
  apply Std.not_lt.mp
  intro z
  obtain ⟨k,l⟩ := arch complete (b/(-a))
  have q := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right l (show 0< -a by grind)
  have t := count_nn (R:=R) (List.replicate k ())
  rw [List.length_replicate] at t
  have r := h (k+1) (by rw [Erdos188.OrderFacts.rule_natCast_succ];grind)
  rw [Erdos188.OrderFacts.rule_natCast_succ] at r
  rw [show b/(-a)*(-a)=b by grind] at q
  grind

theorem PSD.mean_nonneg (p : PSD κ) (complete : Complete R) (m : Flat M κ d c) : 0≤c := by
  apply eventually_slope (b:=d-c) complete
  intro n h
  have q := p.iterate m 1 n []
  simp only [gram,mass,total] at q
  apply Std.not_lt.mp
  intro k
  have := Erdos188.OrderFacts.rule_mul_neg_of_pos_of_neg h k
  grind

theorem PSD.centered (p : PSD κ) (complete : Complete R) (m : Flat M κ d c) :
    PSD (fun x y => κ x y-c) := by
  constructor
  · intro x y;rw [p.sym]
  · intro L
    rw [gram_sub,gram_const]
    apply eventually_slope (b:=(d-c)*mass L*mass L) complete
    intro n h
    have q := p.iterate m (-(mass L)/(n:R)) n L
    have := Erdos188.OrderFacts.rule_mul_nonneg (Std.le_of_lt h) q
    grind

theorem PSD.projection (p : PSD κ) (complete : Complete R) (m : Flat M κ d c)
    (L : List (R×X)) : c*mass L*mass L ≤ gram κ L L := by
  have k := (p.centered complete m).pos L
  rw [gram_sub,gram_const] at k
  grind

end Radius
end Erdos188

-- RadiusCorrelation.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
variable {κ η : X→X→R} {L T : List (R×X)} {x y : X}


variable {M : Mean X R} {c d e p q : R}

theorem PSD.correlation (complete : Complete R) (h : PSD κ) (k : PSD η)
    (m : Flat M κ d c) (n : Flat M η p q)
    (z : ∀ y,M.val (fun x => κ x y * η x y)=e) :
    c*q ≤ e := by
  have P := (h.centered complete m).schur k
  have t : Flat M (fun x y => (κ x y-c)*η x y) ((d-c)*p) (e-c*q) := by
    constructor
    · intro y
      exact bd_mul (bd_sub (m.bd y) (Bounded.const c)) (n.bd y)
    · intro y
      rw [show (fun x => (κ x y-c)*η x y)=(fun x => κ x y*η x y-c*η x y)
        by funext x;grind]
      rw [mean_sub M (bd_mul (m.bd y) (n.bd y)) ((n.bd y).scale c), M.mul _ _ (n.bd y),
        z y,n.row y]
    · intro x;rw [m.diag,n.diag]
  have := P.mean_nonneg complete t
  grind

/-- The Gram matrix of a mean ensemble, enlarged by a fixed anchor, is PSD.
Eliminating the anchor subtracts the square of its constant mean overlap. -/
theorem PSD.mean_anchor {κ : Y→Y→R} (h : PSD κ) (M : Mean G R)
    (bd : ∀ i j,-1≤κ i j ∧ κ i j≤1) (u : Y) (hn : κ u u=1)
    (z : G→X→Y) (av : ∀ x, M.val (fun g => κ u (z g x))=a) :
    PSD (fun x y => M.val (fun g => κ (z g x) (z g y)) - a*a) := by
  let f := fun g (x : Option X) => x.elim u (z g)
  let k := fun i j => M.val (fun g => κ (f g i) (f g j))
  have p : PSD k := PSD.of_mean M (fun g i j => κ (f g i) (f g j))
    (fun i j => ⟨1,fun g => bd _ _⟩) (fun g => h.pull (f g))
  have r := (p.rest none).pull (@some X)
  have e : k none none=1 := by
    change M.val (fun _ => κ u u)=1
    rw [hn,M.const]
  have t (i) : k none (some i)=a := av i
  have b : (fun x y => Radius.rest none k (some x) (some y)) =
      (fun x y => M.val (fun g => κ (z g x) (z g y)) - a*a) := by
    funext x y
    unfold Radius.rest
    rw [e,t,t]
    change k (some x) (some y) - (1:R)⁻¹*(a*a) = k (some x) (some y) - a*a
    grind
  rwa [b] at r

theorem PSD.anchor (h : PSD κ) (x : X) (hn : κ x x=1) (L : List (R×X)) :
    row κ x L*row κ x L ≤ gram κ L L := by
  have e := h.pos ((-(row κ x L),x)::L)
  rw [gram_cons h.sym,hn] at e
  grind

theorem PSD.diag_bound (p : PSD κ) (h : ∀ x,κ x x=1) (x y : X) :
    -1 ≤ κ x y ∧ κ x y ≤ 1 := by
  have e := p.abs x y
  rw [h,h] at e
  grind

end Radius
end Erdos188

-- RadiusOrbit.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
namespace Orbit
variable {S : Base F} {φ ψ : Plane F→R} {x y z : Plane F} {u' v' : Turn F}

section Arithmetic
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem fzero (S : Base F) : F 0 := Erdos188.OrderFacts.rule_natCast_zero (α:=R) ▸ S.nat 0
theorem fone (S : Base F) : F 1 := Erdos188.OrderFacts.rule_natCast_one (α:=R) ▸ S.nat 1
theorem fneg (S : Base F) (h : F a) : F (-a) :=
  (show 0-a = -a by grind) ▸ S.sub (fzero S) h

theorem fsq (S : Base F) (h : F a) : F (a^2) := (show a*a=a^2 by grind) ▸ S.mul h h

theorem fnorm (S : Base F) (x : Plane F) : F (norm2 x.val) :=
  S.add (fsq S x.property.1) (fsq S x.property.2)

theorem cm_dist (x y : Pt R) : norm2 (cm x y) = norm2 x*norm2 y := by
  dsimp [cm,norm2]
  grind

def ofT (u : Turn F) : Plane F := ⟨u.val,u.property.1⟩

def add (S : Base F) (x y : Plane F) : Plane F :=
  ⟨(x.val.1+y.val.1,x.val.2+y.val.2),S.add x.property.1 y.property.1,
    S.add x.property.2 y.property.2⟩

def neg (S : Base F) (x : Plane F) : Plane F :=
  ⟨(-x.val.1,-x.val.2),fneg S x.property.1,fneg S x.property.2⟩

def axis (S : Base F) (a : R) (fa : F a) : Plane F := ⟨(a,0),fa,fzero S⟩

def unit (S : Base F) : Turn F :=
  ⟨(1,0),⟨fone S,fzero S⟩,by dsimp [norm2];grind⟩

def mirror (S : Base F) (u : Turn F) : Turn F :=
  ⟨(u.val.1,-u.val.2),⟨u.property.1.1,fneg S u.property.1.2⟩,
    by have h := u.property.2;dsimp [norm2] at *;grind⟩

def minus (S : Base F) (u : Turn F) : Turn F :=
  ⟨(neg S (ofT u)).val,(neg S (ofT u)).property,
    by have h := u.property.2;dsimp [norm2,neg,ofT] at *;grind⟩

def conjP (S : Base F) (x : Plane F) : Plane F :=
  ⟨(x.val.1,-x.val.2),x.property.1,fneg S x.property.2⟩

def prod (S : Base F) (x y : Plane F) : Plane F :=
  ⟨cm x.val y.val,
    S.sub (S.mul x.property.1 y.property.1) (S.mul x.property.2 y.property.2),
    S.add (S.mul x.property.1 y.property.2) (S.mul x.property.2 y.property.1)⟩

def mulT (S : Base F) (u v : Turn F) : Turn F :=
  ⟨cm u.val v.val, (prod S (ofT u) (ofT v)).property,
    by rw [cm_dist,u.property.2,v.property.2];grind⟩

def rot (S : Base F) (u : Turn F) (x : Plane F) : Plane F := prod S (ofT u) x

def negT (S : Base F) (x : Plane F) (u : Turn F) :=
  delta S x (rot S u x)

theorem delta_self (S : Base F) (x : Plane F) : delta S x x=origin S := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [delta,origin] <;> grind

theorem delta_zero (S : Base F) (x : Plane F) : delta S x (origin S)=x := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [delta,origin] <;> grind

theorem dist_prod (S : Base F) (x y : Plane F) :
    norm2 (prod S x y).val=norm2 x.val*norm2 y.val := cm_dist _ _

theorem dist_rot (S : Base F) (u : Turn F) (x : Plane F) :
    norm2 (rot S u x).val=norm2 x.val := by
  change norm2 (cm u.val x.val)=_
  rw [cm_dist,u.property.2]
  grind

theorem dist_neg (S : Base F) (x : Plane F) : norm2 (neg S x).val=norm2 x.val := by
  dsimp [neg,norm2]
  grind

theorem dist_axis (S : Base F) (a : R) (fa : F a) :
    norm2 (axis S a fa).val=a^2 := by
  dsimp [axis,norm2]
  grind

theorem rot_zero (S : Base F) (u : Turn F) : rot S u (origin S)=origin S := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [rot,prod,cm,origin] <;> grind

theorem mul_comm (S : Base F) (u v : Turn F) : mulT S u v=mulT S v u := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [mulT,cm] <;> grind

theorem mul_assoc (S : Base F) (u v w : Turn F) :
    mulT S (mulT S u v) w=mulT S u (mulT S v w) := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [mulT,cm] <;> grind

end Arithmetic

theorem mul_mirror (S : Base F) (u : Turn F) : mulT S u (mirror S u) = unit S := by
  have h := u.property.2
  dsimp [norm2] at h
  apply Subtype.ext
  apply Prod.ext <;> dsimp [mulT,cm,mirror,unit] <;> grind

section Arithmetic
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem mul_one (S : Base F) (u : Turn F) : mulT S (unit S) u = u := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [mulT,cm,unit] <;> grind

theorem rot_assoc (S : Base F) (u v : Turn F) (x : Plane F) :
    rot S (mulT S u v) x=rot S u (rot S v x) := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [rot,prod,ofT,mulT,cm] <;> grind

theorem rot_one (S : Base F) (x : Plane F) : rot S (unit S) x=x := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [rot,prod,ofT,cm,unit] <;> grind

end Arithmetic

theorem norm_nn (x : Pt R) : 0≤norm2 x := by
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=x.1)
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=x.2)
  unfold norm2;grind

theorem norm_pos (h : x≠origin S) : 0<norm2 x.val := by
  apply Std.not_le.mp
  intro z
  have k : norm2 x.val=0 := Std.le_antisymm z (norm_nn _)
  have p := sqd_nonzero (show x.val ≠ (origin S).val from fun e => h (Subtype.ext e))
  dsimp [sqd,origin] at p
  dsimp [norm2] at k
  grind

theorem bound (h : Radial S φ) (x : Plane F) : -1≤φ x ∧ φ x≤1 := by
  have k := h.pd.diag_bound (fun y => by rw [delta_self,h.norm]) x (origin S)
  rw [delta_zero] at k
  exact k


def Roots (F : R→Prop) := ∀ a : R,F a→0≤a→∃b:R,F b∧0≤b∧b*b=a

omit [LinearOrder R] [IsStrictOrderedRing R] in
def ratio (S : Base F) (x y : Plane F) (n : norm2 y.val≠0) : Plane F :=
  prod S (axis S _ (S.inv (fnorm S y) n)) (prod S x (conjP S y))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ratio_mul (S : Base F) (x y : Plane F) (n : norm2 y.val≠0) :
    prod S (ratio S x y n) y=x := by
  apply Subtype.ext
  have k : y.val.1^2+y.val.2^2 ≠ 0 := n
  apply Prod.ext <;> dsimp [prod,ratio,axis,cm,conjP,norm2] <;> grind

theorem quotient (h : y≠origin S) (x : Plane F) :
    ∃ z, prod S z y = x := by
  have n := norm_pos h
  exact ⟨_,ratio_mul S x y (by grind)⟩

theorem orbit (S : Base F) (e : norm2 x.val=norm2 y.val) :
    ∃ u, rot S u x=y := by
  by_cases h : x=origin S
  · subst x
    have q : y=origin S := by
      apply Classical.byContradiction;intro j
      have k := norm_pos j
      dsimp [origin,norm2] at *
      grind
    exact ⟨unit S,by rw [rot_zero,q]⟩
  · obtain ⟨z,m⟩ := quotient h y
    have d := dist_prod S z x
    rw [m,←e] at d
    have t := norm_pos h
    have k : norm2 z.val=1 := by
      have : norm2 z.val*norm2 x.val = 1*norm2 x.val := by grind
      grind
    exact ⟨⟨z.val,z.property,k⟩,m⟩

theorem root_turn (S : Base F) (sq : Roots F) (u : Turn F) :
    ∃w,mulT S w w = u := by
  have d := u.property.2
  dsimp [norm2] at d
  have f2 : F (2:R) := (show (1:R)+1=2 by grind) ▸ S.add (fone S) (fone S)
  have i2 := S.inv f2 (by grind)
  have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=u.val.2)
  have l := Erdos188.OrderFacts.rule_sq_nonneg (a:=u.val.1-1)
  have r := Erdos188.OrderFacts.rule_sq_nonneg (a:=u.val.1+1)
  obtain ⟨x,X,_,p⟩ := sq _ (S.mul (S.add (fone S) u.property.1.1) i2) (by grind)
  obtain ⟨y,Y,_,q⟩ := sq _ (S.mul (S.sub (fone S) u.property.1.1) i2) (by grind)
  have c : x^2+y^2=1 := by grind
  have t : x^2-y^2=u.val.1 := by grind
  have k : (2*x*y)^2=u.val.2^2 := by grind
  by_cases z : 2*x*y=u.val.2
  · refine ⟨⟨(x,y),⟨X,Y⟩,c⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext <;> dsimp [mulT,cm] <;> grind
  · have m : 2*x*y= -u.val.2 := by grind
    refine ⟨⟨(x,-y),⟨X,fneg S Y⟩,show x^2+(-y)^2=1 by grind⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext <;> dsimp [mulT,cm] <;> grind

end Orbit
end Radius
end Erdos188

-- RadiusMinor.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
namespace Orbit
variable {S : Base F} {φ ψ : Plane F→R} {x y z : Plane F} {u' v' : Turn F}

def DGram (S : Base F) (φ : Plane F→R) := fun x y => φ (delta S x y)

def Minor (S : Base F) (φ ψ : Plane F→R) :=
  ∀ L,-gram (DGram S φ) L L ≤ gram (DGram S ψ) L L ∧
        gram (DGram S ψ) L L ≤ gram (DGram S φ) L L

theorem minor_shift (h : Radial S φ) (z : Plane F) :
    Minor S φ (fun x => φ (add S x z)) := by
  intro L
  let f := fun x => add S x z
  let g := fun x : Plane F => x
  have k := h.pd.gram_bound (draw f L) (draw g L)
  rw [gram_draw,gram_draw,gram_draw] at k
  have e : (fun x y => φ (delta S (f x) (f y)))=DGram S φ := by
    funext x y
    unfold DGram
    congr 1
    apply Subtype.ext
    apply Prod.ext <;> dsimp [f,add,delta] <;> grind
  have b : (fun x y => φ (delta S (f x) (g y)))=DGram S (fun x => φ (add S x z)) := by
    funext x y
    unfold DGram
    congr 1
    apply Subtype.ext
    apply Prod.ext <;> dsimp [f,g,add,delta] <;> grind
  rw [e,b] at k
  change -(_ + gram (DGram S φ) L L) ≤ _ ∧ _ ≤ _ + gram (DGram S φ) L L at k
  grind

theorem minor_mean (M : Mean X R) (g : X→Plane F→R)
    (h : ∀u,Minor S φ (g u)) (b : ∀ x,Bounded (fun u => g u x)) :
    Minor S φ (fun x => M.val (fun u => g u x)) := by
  intro L
  obtain ⟨k,e⟩ := gram_mean M L L (fun u => DGram S (g u)) (fun _ _ => b _)
  exact e ▸ mean_bound M (fun u => h u L)

def Shape (φ : Plane F→R) :=
  ∀ x y : Plane F,norm2 x.val=norm2 y.val → φ x=φ y

theorem ext_aux (h : Radial S φ) (m : Minor S φ ψ) (s : Shape ψ)
    (b : -1 ≤ ψ (origin S) ∧ ψ (origin S) ≤ 1) :
    Radial S (fun x => φ x + (ψ x-ψ (origin S)*φ x)/2) := by
  let a := ψ (origin S)
  constructor
  · rw [h.norm];grind
  · intro x y e;rw [s x y e, h.radial x y e]
  · constructor
    · intro x y
      have e : norm2 (delta S x y).val=norm2 (delta S y x).val := by
        dsimp [delta,norm2];grind
      rw [h.radial _ _ e,s _ _ e]
    · intro L
      have q := h.pd.pos L
      have z := (m L).1
      have t := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤1-a by unfold a;grind) q
      rw [show (fun x y => φ (delta S x y) + (ψ (delta S x y)-ψ (origin S)*φ (delta S x y))/2)=
          (fun x y => (1-a/2)*φ (delta S x y)+(1/2)*ψ (delta S x y)) by
            funext x y;unfold a;grind,gram_lin]
      unfold DGram at z
      grind

theorem ext_value (h : Extreme (Radial S) φ) (m : Minor S φ ψ) (s : Shape ψ)
    (b : -1 ≤ ψ (origin S) ∧ ψ (origin S) ≤ 1) (x : Plane F) :
    ψ x=φ x*ψ (origin S) := by
  have n : Minor S φ (fun x => -ψ x) := by
    intro L
    have e := m L
    rw [show DGram S (fun x => -ψ x)=(fun x y => -1*DGram S ψ x y)
      by funext x y;unfold DGram;grind,gram_fac]
    grind
  have q := ext_aux h.1 m s b
  have r := ext_aux h.1 n (fun x y e => congrArg Neg.neg (s x y e)) (by grind)
  have t := h.2 _ _ q r (by funext y;dsimp [Mid];grind)
  have := congrFun t x
  grind


def Invariant (S : Base F) (M : Mean (Turn F) R) :=
  ∀ u f,Bounded f→M.val (fun w => f (mulT S u w))=M.val f

variable {M : Mean (Turn F) R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem turn_add (S : Base F) (u : Turn F) (x y : Plane F) :
    rot S u (add S x y)= add S (rot S u x) (rot S u y) := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [rot,prod,cm,add] <;> grind

omit [IsStrictOrderedRing R] in
theorem rotate_shift (h : Radial S φ) (u w : Turn F) (x y : Plane F) :
    φ (add S (rot S u x) (rot S (mulT S u w) y))=φ (add S x (rot S w y)) := by
  rw [rot_assoc,←turn_add]
  exact h.radial _ _ (dist_rot _ _ _)

theorem bnd (h : Radial S φ) (f : X → Plane F) : Bounded (fun x => φ (f x)) :=
  ⟨1,fun _ => bound h _⟩

theorem spherical (h : Extreme (Radial S) φ) (p : Invariant S M) (x y : Plane F) :
    M.val (fun u => φ (add S x (rot S u y))) = φ x*φ y := by
  let g := fun u z => φ (add S z (rot S u y))
  let ψ := fun z => M.val (fun u => g u z)
  have m : Minor S φ ψ := minor_mean M g (fun u => minor_shift h.1 _)
    (fun z => bnd h.1 (fun u => add S z (rot S u y)))
  have t : Shape ψ := by
    intro i j e
    obtain ⟨u,rfl⟩ := orbit S e
    unfold ψ
    rw [←p u (fun v => g v (rot S u i)) (bnd h.1 (fun v => add S (rot S u i) (rot S v y)))]
    congr 1;funext w
    exact (rotate_shift h.1 u w i y).symm
  have k : ψ (origin S)=φ y := by
    unfold ψ
    rw [show (fun u => g u (origin S))=(fun _ => φ y) by
      funext u
      have e : add S (origin S) (rot S u y)=rot S u y := by
        apply Subtype.ext
        apply Prod.ext <;> dsimp [origin,add] <;> grind
      unfold g
      rw [e]
      exact h.1.radial _ _ (dist_rot _ _ _),M.const]
  have z := ext_value h m t (by rw [k];exact bound h.1 _) x
  rw [k] at z
  exact z


section Transform
omit [IsStrictOrderedRing R]

theorem bd_map {f : X→R} (p : Bounded f) (h : Y→X) :
    Bounded (fun y => f (h y)) := by
  obtain ⟨a,q⟩ := p
  exact ⟨a,fun y => q (h y)⟩

def pushed (M : Mean X R) (h : X→Y) : Mean Y R where
  val f := M.val (fun x => f (h x))
  const c := M.const c
  add _ _ p q := M.add _ _ (bd_map p h) (bd_map q h)
  mul c _ p := M.mul c _ (bd_map p h)
  mono _ _ p q m := M.mono _ _ (bd_map p h) (bd_map q h) (fun x => m (h x))
end Transform

theorem square_inv (p : Invariant S M) (sq : Roots F) :
    Invariant S (pushed M (fun u => mulT S u u)) := by
  intro u f b
  obtain ⟨q,rfl⟩ := root_turn S sq u
  have n := p q _ (bd_map b (fun v => mulT S v v))
  have e (w : Turn F) :
      mulT S (mulT S q w) (mulT S q w) = mulT S (mulT S q q) (mulT S w w) := by
    rw [mul_assoc S q w,←mul_assoc S w q,mul_comm S w q,
      mul_assoc S q w, mul_assoc S q q]
  simp only [e] at n
  exact n

theorem spherical_square (h : Extreme (Radial S) φ) (p : Invariant S M) (sq : Roots F)
    (x y : Plane F) :
    M.val (fun u => φ (add S x (rot S (mulT S u u) y))) = φ x*φ y :=
  spherical h (square_inv p sq) x y

end Orbit
end Radius
end Erdos188

-- RadiusSmoothing.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
namespace Orbit
variable {S : Base F} {φ ψ : Plane F→R} {x y z : Plane F} {u' v' : Turn F}

variable {M : Mean (Turn F) R} {I : Mean (Plane F) R} {c : Plane F}

def Continuous (S : Base F) (φ : Plane F→R) :=
  ∀ ε:R,0<ε → ∃ d:R,0<d ∧ ∀x y:Plane F,norm2 (delta S x y).val<d →
        φ x-ε ≤ φ y ∧ φ y ≤ φ x+ε

def Soft (I : Mean (Plane F) R) :=
  ∀ ε:R,0<ε→∃ δ:R,0<δ ∧ ∀ (h : Plane F) (f g : Plane F→R),
    norm2 h.val<δ→(∀ x,-1≤f x ∧ f x≤1)→
    (∀ x y,y.val=(x.val.1+h.val.1,x.val.2+h.val.2)→g x=f y)→
    I.val f-ε≤I.val g ∧ I.val g≤I.val f+ε

def blur (S : Base F) (I : Mean (Plane F) R)
    (φ : Plane F→R) (c : Plane F) (x : Plane F) (u : Turn F) :=
  I.val (fun t => φ (add S x (rot S u (prod S c t))))

theorem bd_blur (I : Mean (Plane F) R) (h : Radial S φ) (c x : Plane F) :
    Bounded (blur S I φ c x) :=
  ⟨1,fun _ => mean_bound I (fun _ => bound h _)⟩

theorem blur_equation (h : Extreme (Radial S) φ) (p : Invariant S M)
    (I : Mean (Plane F) R) (c x : Plane F) :
    M.val (blur S I φ c x) = φ x*I.val (fun t => φ (prod S c t)) := by
  let g := fun u z => blur S I φ c z u
  let ψ := fun z => M.val (fun u => g u z)
  have b (u) : Minor S φ (g u) :=
    minor_mean I (fun t z => φ (add S z (rot S u (prod S c t))))
      (fun _ => minor_shift h.1 _) (fun _ => ⟨1,fun _ => bound h.1 _⟩)
  have m : Minor S φ ψ := minor_mean M g b (bd_blur I h.1 c)
  have t : Shape ψ := by
    intro i j e
    obtain ⟨u,rfl⟩ := orbit S e
    unfold ψ
    rw [←p u _ (bd_blur I h.1 c (rot S u i))]
    congr 1;funext w
    unfold g blur
    congr 1;funext t
    exact (rotate_shift h.1 u w i (prod S c t)).symm
  have k : ψ (origin S)=I.val (fun t => φ (prod S c t)) := by
    unfold ψ
    rw [show (fun u => g u (origin S))=(fun _ => I.val (fun t => φ (prod S c t))) by
      funext u
      unfold g blur
      congr 1;funext t
      have e : add S (origin S) (rot S u (prod S c t))=rot S u (prod S c t) := by
        apply Subtype.ext
        apply Prod.ext <;> dsimp [origin,add] <;> grind
      rw [e]
      exact h.1.radial _ _ (dist_rot _ _ _),M.const]
  have z := ext_value h m t (by rw [k];exact mean_bound I (fun _ => bound h.1 _)) x
  rw [k] at z
  exact z

theorem shift_radius (ne : c≠origin S) (u : Turn F) (x y : Plane F) (a : R)
    (h : norm2 (delta S x y).val<a*norm2 c.val) :
    ∃ d : Plane F, norm2 d.val<a ∧ ∀ t t' : Plane F, t'.val=(t.val.1+d.val.1,t.val.2+d.val.2)→
      add S y (rot S u (prod S c t))=add S x (rot S u (prod S c t')) := by
  have b := norm_pos ne
  have n : rot S u c ≠ origin S := by
    intro z
    have e := dist_rot S u c
    rw [z] at e
    rw [show norm2 (origin S).val=0 by dsimp [origin,norm2];grind] at e
    grind
  obtain ⟨d,e⟩ := quotient n (delta S y x)
  have q : norm2 (delta S x y).val=norm2 (delta S y x).val := by dsimp [norm2,delta];grind
  have r := dist_prod S d (rot S u c)
  rw [e,dist_rot,←q] at r
  refine ⟨d,?_,?_⟩
  · apply Std.not_le.mp;intro bad
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right bad (Std.le_of_lt b)
    grind
  · intro t t' k
    have e1 := congrArg (fun z => z.val.1) e
    have e2 := congrArg (fun z => z.val.2) e
    apply Subtype.ext
    apply Prod.ext <;> dsimp [rot,prod,cm,delta,add] at e1 e2 ⊢ <;> rw [k] <;> dsimp <;> grind


theorem smooth (h : Extreme (Radial S) φ) (p : Invariant S M)
    (soft : Soft I) (ne : c≠origin S) :
    Continuous S (fun x => φ x*I.val (fun t => φ (prod S c t))) := by
  intro ε k
  obtain ⟨δ,b,u⟩ := soft ε k
  refine ⟨δ*norm2 c.val,Erdos188.OrderFacts.rule_mul_pos b (norm_pos ne),?_⟩
  intro x y e
  have t (w) : blur S I φ c x w - ε ≤ blur S I φ c y w ∧
      blur S I φ c y w ≤ blur S I φ c x w + ε := by
    obtain ⟨d,r,m⟩ := shift_radius ne w x y _ e
    exact u d (fun t => φ (add S x (rot S w (prod S c t))))
      (fun t => φ (add S y (rot S w (prod S c t)))) r (fun _ => bound h.1 _)
      (fun i j l => congrArg φ (m i j l))
  have upper := mean_shift M (bd_blur I h.1 c y) (bd_blur I h.1 c x) (fun w => (t w).2)
  have lower := mean_shift M (a:=ε) (bd_blur I h.1 c x) (bd_blur I h.1 c y)
    (fun w => by have := (t w).1;grind)
  dsimp only
  rw [←blur_equation h p I c x,←blur_equation h p I c y]
  grind

theorem cancel_smooth (h : Continuous S (fun x => φ x*a)) (ne : a≠0) :
    Continuous S φ := by
  intro ε p
  by_cases z : 0<a
  · obtain ⟨d,k,b⟩ := h _ (Erdos188.OrderFacts.rule_mul_pos p z)
    refine ⟨d,k,?_⟩
    intro x y t
    have q := b x y t
    constructor
    · apply Std.not_lt.mp;intro f
      have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right f z
      grind
    · apply Std.not_lt.mp;intro f
      have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right f z
      grind
  · have n : 0< -a := by grind
    obtain ⟨d,k,b⟩ := h _ (Erdos188.OrderFacts.rule_mul_pos p n)
    refine ⟨d,k,?_⟩
    intro x y t
    have q := b x y t
    constructor
    · apply Std.not_lt.mp;intro f
      have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right f n
      grind
    · apply Std.not_lt.mp;intro f
      have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right f n
      grind

theorem zero_mean (h : Extreme (Radial S) φ) (p : Invariant S M)
    (soft : Soft I) (bad : ¬Continuous S φ) (c : Plane F) (ne : c≠origin S) :
    I.val (fun t => φ (prod S c t))=0 :=
  Classical.byContradiction (fun n => bad (cancel_smooth (smooth h p soft ne) n))

end Orbit
end Radius
end Erdos188

-- RadiusNet.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
namespace Orbit
variable {S : Base F} {φ ψ : Plane F→R} {x y z : Plane F} {u' v' : Turn F}

def uniform (R : Type) [Field R] (L : List X) : List (R×X) := L.map (fun x => (1,x))

/-- A strictly negative threshold cannot be avoided by an unbounded
greedy family of bounded diagonal. Works for any real PSD kernel. -/
theorem net {κ : X→X→R} (complete : Complete R) (p : PSD κ)
    (d : R) (same : ∀x,κ x x=d) (a : R) (n : a<0) :
    ∃L:List X,∀x,∃y∈L,a≤κ x y := by
  apply Classical.byContradiction
  intro no
  have choose (L : List X) : ∃ x,∀ y∈L,κ x y≤a := by
    apply Classical.byContradiction
    intro bad
    refine no ⟨L,fun x => Classical.byContradiction (fun b => bad ⟨x,?_⟩)⟩
    intro y mem
    exact Std.le_of_lt (Std.not_le.mp (fun he => b ⟨y,mem,he⟩))
  have build (k : Nat) : ∃L:List X, L.length=k ∧
      gram κ (uniform R L) (uniform R L) ≤ (k:R)*d+((k:R)*(k:R)-(k:R))*a := by
    induction k with
    | zero =>
      refine ⟨[],rfl,?_⟩
      rw [Erdos188.OrderFacts.rule_natCast_zero]
      change 0 ≤ _
      grind
    | succ k ih =>
      obtain ⟨L,h,e⟩ := ih
      obtain ⟨x,u⟩ := choose L
      have b : row κ x (uniform R L) ≤ (k:R)*a := by
        unfold row uniform
        rw [tsum_map,←h,←collapse]
        exact total_mono L (fun y m => by dsimp;have := u y m;grind)
      refine ⟨x::L,by simp [h],?_⟩
      change gram κ ((1,x)::uniform R L) ((1,x)::uniform R L) ≤ _
      rw [gram_cons p.sym,same,Erdos188.OrderFacts.rule_natCast_succ]
      grind
  apply (Std.not_le.mpr n)
  apply eventually_slope (b:=d-a) complete
  intro k t
  obtain ⟨L,_,e⟩ := build k
  have q := p.pos (uniform R L)
  apply Std.not_lt.mp
  intro f
  have := Erdos188.OrderFacts.rule_mul_neg_of_pos_of_neg t f
  grind

theorem out_turn (S : Base F) (sq : Roots F) (complete : Complete R)
    (L : List (Turn F)) : ∃u:Turn F,u∉L := by
  have tiny (L : List (Turn F)) :
      ∃ r : R, 0 < r ∧ r ≤ 1 ∧ ∀ u ∈ L, 0 < u.val.1 → r ≤ u.val.1 := by
    induction L with
    | nil => exact ⟨1,by grind,by grind,by simp⟩
    | cons u L ih =>
      obtain ⟨r,p,b,h⟩ := ih
      by_cases t : 0<u.val.1 ∧ u.val.1<r
      · refine ⟨u.val.1,t.1,by grind,?_⟩
        intro v mem pos
        rcases List.mem_cons.mp mem with w | w
        · rw [w]
        · have := h v w pos;grind
      · refine ⟨r,p,b,?_⟩
        intro v mem pos
        rcases List.mem_cons.mp mem with w | w
        · subst v;grind
        · exact h v w pos
  obtain ⟨r,p,b,h⟩ := tiny L
  obtain ⟨k,t⟩ := arch complete r⁻¹
  have q := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right t p
  rw [show r⁻¹*r=1 by grind] at q
  have j : 0<(k:R) := by
    apply Std.not_le.mp
    intro bad
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right bad (Std.le_of_lt p)
    grind
  have d := S.inv (S.nat k) (show (k:R)≠0 by grind)
  let x := (k:R)⁻¹
  have e : x*(k:R)=1 := by unfold x;grind
  have z : 0<x := by
    apply Std.not_le.mp;intro bad
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right bad (Std.le_of_lt j)
    grind
  have xr : x<r := by
    apply Std.not_le.mp;intro bad
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right bad (Std.le_of_lt j)
    grind
  have y := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤1-x by grind) (show 0≤1+x by grind)
  obtain ⟨v,f,_,m⟩ := sq _ (S.sub (fone S) (fsq S (a:=x) d)) (by grind)
  let u : Turn F := ⟨(x,v),⟨d,f⟩,by change x^2+v^2=1;grind⟩
  exact ⟨u,fun mem => Std.not_le.mpr xr (h u mem z)⟩

end Orbit
end Radius
end Erdos188

-- RadiusAngular.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
namespace Orbit
variable {S : Base F} {φ ψ : Plane F→R} {x y z : Plane F} {u' v' : Turn F}

variable {M : Mean (Turn F) R}

def ang (S : Base F) (φ : Plane F→R) (x : Plane F) (u v : Turn F) :=
  φ (delta S (rot S u x) (rot S v x))

def Neutral (S : Base F) (k : Turn F→Turn F→R) :=
  ∀ w u v,k (mulT S w u) (mulT S w v)=k u v

def next (S : Base F) (M : Mean (Turn F) R) (φ : Plane F→R) (x : Plane F) :=
  M.val (fun u => φ (negT S x u))

omit [IsStrictOrderedRing R] in
theorem neutral_mean {κ : Turn F→Turn F→R} (p : Invariant S M) (q : Neutral S κ)
    (b : ∀v,Bounded (fun u => κ u v)) (v : Turn F) :
    M.val (fun u => κ u v) = M.val (fun u => κ u (unit S)) := by
  rw [←p v _ (b v)]
  congr 1
  funext u
  have e := q v u (unit S)
  rw [mul_comm S v (unit S),mul_one] at e
  exact e

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem rot_delta (S : Base F) (u : Turn F) (x y : Plane F) :
    delta S (rot S u x) (rot S u y)=rot S u (delta S x y) := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [delta,rot,prod,cm] <;> grind

omit [IsStrictOrderedRing R] in
theorem ang_pd (h : Radial S φ) (x : Plane F) : PSD (ang S φ x) :=
  h.pd.pull (fun u => rot S u x)

omit [IsStrictOrderedRing R] in
theorem ang_same (h : Radial S φ) (x : Plane F) : Neutral S (ang S φ x) := by
  intro w u v
  unfold ang
  rw [rot_assoc,rot_assoc,rot_delta]
  exact h.radial _ _ (dist_rot _ _ _)

omit [IsStrictOrderedRing R] in
theorem ang_unit (h : Radial S φ) (x : Plane F) (u : Turn F) :
    ang S φ x u (unit S)=φ (negT S x u) := by
  rw [(ang_pd h x).sym]
  unfold ang negT
  rw [rot_one]

theorem ang_flat (h : Radial S φ) (p : Invariant S M) (x : Plane F) :
    Flat M (ang S φ x) 1 (next S M φ x) := by
  have b (v) : Bounded (fun u => ang S φ x u v) := ⟨1,fun _ => bound h _⟩
  refine ⟨b,?_,?_⟩
  · intro v
    rw [neutral_mean p (ang_same h x) b v]
    unfold next
    congr 1;funext u
    exact ang_unit h x u
  · intro u;unfold ang;rw [delta_self,h.norm]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem negT_norm (S : Base F) (x : Plane F) (u : Turn F) :
    norm2 (negT S x u).val =
      norm2 x.val*norm2 (delta S (ofT (unit S)) (ofT u)).val := by
  dsimp [negT,ofT,rot,prod,delta,unit,norm2,cm]
  grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem negT_delta (S : Base F) (x y : Plane F) (u : Turn F) :
    negT S (delta S x y) u=delta S (negT S x u) (negT S y u) := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [negT,rot,prod,delta,cm] <;> grind

theorem next_radial (h : Radial S φ) (M : Mean (Turn F) R) :
    Radial S (next S M φ) := by
  constructor
  · unfold next negT
    simp only [rot_zero,delta_self,h.norm,M.const]
  · intro x y e
    unfold next
    congr 1;funext u
    apply h.radial
    rw [negT_norm,negT_norm,e]
  · apply PSD.of_mean M (fun u x y => φ (negT S (delta S x y) u))
    · exact fun _ _ => ⟨1,fun _ => bound h _⟩
    · intro u
      simp only [negT_delta]
      exact h.pd.pull (fun x => negT S x u)

theorem next_square (h : Extreme (Radial S) φ) (p : Invariant S M) (x : Plane F) :
    next S M φ x=φ x*φ x := by
  have z := spherical h p x (neg S x)
  have e (u) : add S x (rot S u (neg S x)) = negT S x u := by
    apply Subtype.ext
    apply Prod.ext <;> dsimp [add,negT,rot,prod,neg,delta,cm] <;> grind
  simp only [e,h.1.radial _ _ (dist_neg S x)] at z
  exact z

theorem next_nn (complete : Complete R) (h : Radial S φ) (p : Invariant S M)
    (x : Plane F) : 0≤next S M φ x :=
  (ang_pd h x).mean_nonneg complete (ang_flat h p x)


theorem next_product (complete : Complete R) (h : Radial S φ) (p : Invariant S M)
    (x y : Plane F) :
    next S M φ x * next S M φ y ≤
    M.val (fun u => φ (negT S x u) * φ (negT S y u)) := by
  apply PSD.correlation complete (ang_pd h x) (ang_pd h y) (ang_flat h p x) (ang_flat h p y)
  intro v
  let k := fun i j => ang S φ x i j*ang S φ y i j
  have t : Neutral S k :=
    fun w i j => by unfold k;rw [ang_same h x w i j,ang_same h y w i j]
  have b (w) : Bounded (fun u => k u w) := bd_mul ((ang_flat h p x).bd w) ((ang_flat h p y).bd w)
  have e := neutral_mean p t b v
  unfold k at e
  simp only [ang_unit h] at e
  exact e

theorem projection_mean (complete : Complete R) (h : Radial S φ) (p : Invariant S M)
    (x : Plane F) :
    PSD (fun u v => ang S φ x u v-next S M φ x) :=
  (ang_pd h x).centered complete (ang_flat h p x)

end Orbit
end Radius
end Erdos188

-- RadiusPair.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
namespace Orbit
variable {S : Base F} {φ ψ : Plane F→R} {x y z : Plane F} {u' v' : Turn F}

variable {M : Mean (Turn F) R} {d ℓ : Plane F}

def curve (S : Base F) (d ℓ : Plane F) (u : Turn F) :=
  add S (rot S u d) (rot S (mulT S u u) ℓ)

def twin (S : Base F) (φ : Plane F→R) (d ℓ : Plane F) (u v : Turn F) :=
  ang S φ d u v * ang S φ ℓ (mulT S u u) (mulT S v v)

section Ring
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem sq_turn (S : Base F) (u v : Turn F) :
    mulT S (mulT S u v) (mulT S u v) = mulT S (mulT S u u) (mulT S v v) := by
  rw [mul_assoc S u v,←mul_assoc S v u,mul_comm S v u,mul_assoc S u v,mul_assoc S u u]

theorem curve_rot (S : Base F) (d ℓ : Plane F) (w u : Turn F) :
    curve S d ℓ (mulT S w u) =
      rot S w (add S (rot S u d) (rot S w (rot S (mulT S u u) ℓ))) := by
  unfold curve
  rw [sq_turn,rot_assoc S w u,rot_assoc S (mulT S w w),rot_assoc S w w,turn_add]

theorem add_delta (S : Base F) (a b c d : Plane F) :
    delta S (add S a b) (add S c d) = add S (delta S a c) (delta S b d) := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [delta,add] <;> grind

theorem curve_diff (S : Base F) (d ℓ : Plane F) (w u v : Turn F) :
    delta S (curve S d ℓ (mulT S w u)) (curve S d ℓ (mulT S w v)) =
      rot S w (add S (delta S (rot S u d) (rot S v d))
        (rot S w (delta S (rot S (mulT S u u) ℓ) (rot S (mulT S v v) ℓ)))) := by
  rw [curve_rot,curve_rot,rot_delta,add_delta,rot_delta]

theorem modulus_id (a b t x y : R) (zt : t*t=a*b) (xy : x^2+y^2=1) :
    (t-((a-b)*x+t*(x*x-y*y)))^2 + (0-((a-b)*y+t*(x*y+y*x)))^2 =
      (a-b*(x*x-y*y))^2+(b*(x*y+y*x))^2 := by
  have e : (t-((a-b)*x+t*(x*x-y*y)))^2 + (0-((a-b)*y+t*(x*y+y*x)))^2 =
      (a-b)^2+4*a*b*y*y := by grind
  rw [e]
  grind

theorem modulus (S : Base F) (fa : F a) (fb : F b) (ft : F r)
    (hr : r*r=a*b) (u : Turn F) :
    norm2 (delta S (axis S r ft) (curve S (axis S (a-b) (S.sub fa fb)) (axis S r ft) u)).val =
    norm2 (add S (axis S a fa) (rot S (mulT S u u) (neg S (axis S b fb)))).val := by
  have q := modulus_id a b r u.val.1 u.val.2 hr u.property.2
  dsimp [norm2,delta,curve,axis,rot,mulT,prod,ofT,neg,add,cm]
  grind

end Ring

theorem mean_curve (h : Extreme (Radial S) φ) (p : Invariant S M)
    (d ℓ : Plane F) (u v : Turn F) :
    M.val (fun w => φ (delta S (curve S d ℓ (mulT S w u)) (curve S d ℓ (mulT S w v)))) =
      twin S φ d ℓ u v := by
  unfold twin ang
  rw [←spherical h p]
  congr 1
  funext w
  rw [curve_diff]
  exact h.1.radial _ _ (dist_rot _ _ _)

theorem twin_pd (h : Extreme (Radial S) φ) (p : Invariant S M)
    (n : M.val (fun u => φ (delta S ℓ (curve S d ℓ u)))=a) :
    PSD (fun u v => twin S φ d ℓ u v - a*a) := by
  have g (x : Turn F) :
      M.val (fun w => φ (delta S ℓ (curve S d ℓ (mulT S w x))))=a := by
    have b : Bounded (fun w => φ (delta S ℓ (curve S d ℓ w))) := ⟨1,fun _ => bound h.1 _⟩
    simp only [mul_comm S _ x]
    exact (p x _ b).trans n
  have y := h.1.pd.mean_anchor M (fun _ _ => bound h.1 _) ℓ
    (by rw [delta_self,h.1.norm]) (fun w x => curve S d ℓ (mulT S w x)) g
  simp only [mean_curve h p] at y
  exact y


theorem twin_mean (complete : Complete R) (h : Extreme (Radial S) φ) (p : Invariant S M)
    (n : M.val (fun u => φ (delta S ℓ (curve S d ℓ u)))=a) :
    a*a ≤ M.val (fun u => twin S φ d ℓ u (unit S)) := by
  let k := twin S φ d ℓ
  have b (v) : Bounded (fun u => k u v) :=
    bd_mul ((ang_flat h.1 p d).bd v)
      (bd_map ((ang_flat h.1 p ℓ).bd (mulT S v v)) (fun u => mulT S u u))
  have t : Neutral S k := by
    intro w u v
    unfold k twin
    rw [sq_turn,sq_turn,ang_same h.1 d w,ang_same h.1 ℓ (mulT S w w)]
  let c := M.val (fun u => k u (unit S))
  have f : Flat M (fun u v => k u v-a*a) (1-a*a) (c-a*a) := by
    constructor
    · exact fun v => bd_sub (b v) (Bounded.const _)
    · intro v;rw [mean_sub M (b v) (Bounded.const _),M.const,neutral_mean p t b v]
    · intro u;unfold k twin ang;rw [delta_self,delta_self,h.1.norm];grind
  have z := (twin_pd h p n).mean_nonneg complete f
  change a*a ≤ c
  grind

theorem twin_loss (complete : Complete R) (h : Extreme (Radial S) φ) (p : Invariant S M)
    (n : M.val (fun u => φ (delta S ℓ (curve S d ℓ u)))=a) :
    (a*a)^2 ≤ next S M (next S M φ) d := by
  let k := fun u => twin S φ d ℓ u (unit S)
  have b : Bounded k :=
    bd_mul ((ang_flat h.1 p d).bd _)
      (bd_map ((ang_flat h.1 p ℓ).bd (mulT S (unit S) (unit S))) (fun u => mulT S u u))
  have low : a*a ≤ M.val k := twin_mean complete h p n
  have x := Erdos188.OrderFacts.rule_sq_nonneg (a:=a)
  have q := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤M.val k-a*a by grind) (show 0≤M.val k+a*a by grind)
  have sq := mean_sq M b
  have j : M.val (fun u => k u*k u) ≤ next S M (next S M φ) d := by
    have s : Bounded (fun u => next S M φ (negT S d u)) := ⟨1,fun _ => bound (next_radial h.1 M) _⟩
    apply M.mono _ _ (bd_mul b b) s
    intro u
    unfold k twin
    rw [ang_unit h.1, mul_one S (unit S),ang_unit h.1, next_square h p]
    have t := bound h.1 (negT S ℓ (mulT S u u))
    have y := Erdos188.OrderFacts.rule_mul_nonneg
      (show 0≤1-φ (negT S ℓ (mulT S u u)) by grind)
      (show 0≤1+φ (negT S ℓ (mulT S u u)) by grind)
    have z := Erdos188.OrderFacts.rule_mul_nonneg (Erdos188.OrderFacts.rule_sq_nonneg (a:=φ (negT S d u))) y
    grind
  grind

def Diff (S : Base F) (φ ψ : Plane F→R) :=
  ∀ (a b : R) (fa : F a) (fb : F b),0≤a→0≤b→
    (φ (axis S a fa)*φ (axis S b fb))^2 ≤ ψ (axis S (a-b) (S.sub fa fb))

theorem base_diff (complete : Complete R) (sq : Roots F)
    (h : Extreme (Radial S) φ) (p : Invariant S M) :
    Diff S (next S M φ) (next S M (next S M φ)) := by
  intro a b fa fb ha hb
  obtain ⟨r,fr,_,e⟩ := sq _ (S.mul fa fb) (Erdos188.OrderFacts.rule_mul_nonneg ha hb)
  let d := axis S (a-b) (S.sub fa fb)
  let ℓ := axis S r fr
  have n : M.val (fun u => φ (delta S ℓ (curve S d ℓ u))) =
      φ (axis S a fa)*φ (axis S b fb) := by
    have t := spherical_square h p sq (axis S a fa) (neg S (axis S b fb))
    rw [h.1.radial _ _ (dist_neg S (axis S b fb))] at t
    rw [←t]
    congr 1;funext u
    exact h.1.radial _ _ (modulus S fa fb fr e u)
  have z := twin_loss complete h p n
  rw [next_square h p,next_square h p]
  exact Std.le_trans (Std.le_of_eq (by grind)) z

end Orbit
end Radius
end Erdos188

-- RadiusThin.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
namespace Orbit
variable {S : Base F} {φ ψ : Plane F→R} {x y z : Plane F} {u' v' : Turn F}

variable {M : Mean (Turn F) R} {I : Mean (Plane F) R}

def Thin (S : Base F) (I : Mean (Plane F) R) (φ : Plane F→R) :=
  ∀ c : Plane F, c≠origin S → I.val (fun t => φ (prod S c t))=0

theorem prod_ne (h : x≠origin S) (k : y≠origin S) :
    prod S x y ≠ origin S := by
  have q := Erdos188.OrderFacts.rule_mul_pos (norm_pos h) (norm_pos k)
  rw [←dist_prod S] at q
  intro e
  rw [e,show norm2 (origin S).val=0 by dsimp [norm2,origin];grind] at q
  exact Std.lt_irrefl q

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sep (S : Base F) (u v : Turn F) (h : u≠v) :
    delta S (ofT u) (ofT v) ≠ origin S := by
  intro k
  have k1 := congrArg (fun z => z.val.1) k
  have k2 := congrArg (fun z => z.val.2) k
  dsimp [delta,ofT,origin] at k1 k2
  apply h
  apply Subtype.ext
  apply Prod.ext <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ang_base (S : Base F) (x t : Plane F) (u v : Turn F) :
    delta S (rot S u (prod S x t)) (rot S v (prod S x t)) =
      prod S (prod S x (delta S (ofT u) (ofT v))) t := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [delta,rot,prod,ofT,cm] <;> grind

theorem thin_off (t : Thin S I φ) (c : Plane F) (ne : c≠origin S)
    (u v : Turn F) (h : u≠v) : I.val (fun x => ang S φ (prod S c x) u v)=0 := by
  unfold ang
  simp only [ang_base]
  exact t _ (prod_ne ne (sep S u v h))

theorem next_thin (complete : Complete R) (sq : Roots F) (h : Radial S φ)
    (p : Invariant S M) (t : Thin S I φ) : Thin S I (next S M φ) := by
  intro c ne
  let f := fun x => next S M φ (prod S c x)
  have bf : Bounded f := ⟨1,fun x => bound (next_radial h M) _⟩
  have n : 0≤I.val f := mean_ge I bf (fun _ => next_nn complete h p _)
  by_cases z : I.val f=0
  · exact z
  let k := fun x u v => ang S φ (prod S c x) u v - f x
  let K := fun u v => I.val (fun x => k x u v)
  have b (u v) : Bounded (fun x => ang S φ (prod S c x) u v) := ⟨1,fun _ => bound h _⟩
  have P : PSD K := PSD.of_mean I k (fun u v => bd_sub (b u v) bf)
    (fun _ => projection_mean complete h p _)
  have r (u v) : K u v = I.val (fun x => ang S φ (prod S c x) u v)-I.val f :=
    mean_sub I (b u v) bf
  have d (u) : K u u=1-I.val f := by
    rw [r]
    unfold ang
    simp only [delta_self,h.norm,I.const]
  obtain ⟨L,e⟩ := net complete P _ d (-(I.val f)/2) (by grind)
  obtain ⟨u,g⟩ := out_turn S sq complete L
  obtain ⟨v,w,m⟩ := e u
  have ne' : u≠v := fun a => g (a.symm ▸ w)
  rw [r,thin_off t c ne u v ne'] at m
  exfalso
  grind

end Orbit
end Radius
end Erdos188

-- RadiusRadii.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample.Smooth Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G I J : Type} {a b c s t ε : R}

/-- The first profile below is already nonnegative (usually the square
of the original kernel), hence the zero-based indexing. -/
structure Radii (F : R→Prop) (m : Nat→R→R) : Prop where
  good : ∀ j x,F x→0≤x→0≤m j x
  one : ∀ j,m j 0=1
  ineq : ∀ j a b,F a→F b→0≤b→b≤a→(m j a*m j b)^2≤m (j+1) (a-b)

namespace Radii
variable {F : R→Prop} {m : Nat→R→R} {j k : Nat} {x y p d z : R}

def threshold (d : R) : Nat→R
  | 0 => d
  | j+1 => (threshold d j*threshold d j)^2

def Cert (F : R→Prop) (m : Nat→R→R) (d : R) (j : Nat) (x : R) :=
  F x ∧ 0≤x ∧ threshold d j≤m j x

theorem bounds (dc : 0<d ∧ d≤1) (j : Nat) : 0<threshold d j ∧ threshold d j≤1 := by
  have times {u : R} (e : 0<u ∧ u≤1) : 0<u*u ∧ u*u≤1 := by
    have h := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left e.2 (Std.le_of_lt e.1)
    exact ⟨Erdos188.OrderFacts.rule_mul_pos e.1 e.1,by grind⟩
  induction j with
  | zero => exact dc
  | succ j h =>
    rw [threshold,Erdos188.OrderFacts.rule_pow_two];exact times (times h)

theorem initial (B : Base F) (dc : 0<d ∧ d≤1) (rad : Radii F m) (j : Nat) :
    Cert F m d j 0 := by
  have zz : F 0 := by simpa only [Erdos188.OrderFacts.rule_natCast_zero] using B.nat 0
  exact ⟨zz,Std.le_refl _,by rw [rad.one];exact (bounds dc j).2⟩

theorem Cert.sub (a : Cert F m d j x) (b : Cert F m d j y) (xy : y≤x)
    (B : Base F) (dc : 0<d ∧ d≤1) (rad : Radii F m) :
    Cert F m d (j+1) (x-y) := by
  obtain ⟨fx,px,u⟩ := a;obtain ⟨fy,py,v⟩ := b
  refine ⟨B.sub fx fy,by grind,Std.le_trans ?_ (rad.ineq j x y fx fy py xy)⟩
  have dp := (bounds dc j).1
  have q := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right u (Std.le_of_lt dp)
  have s := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left v (rad.good j x fx px)
  have l := Std.le_trans q s
  have h := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left l (Std.le_of_lt (Erdos188.OrderFacts.rule_mul_pos dp dp))
  have k := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right l (Erdos188.OrderFacts.rule_mul_nonneg
    (rad.good j x fx px) (rad.good j y fy py))
  rw [threshold]
  grind only

theorem Cert.lift (a : Cert F m d j x) (B : Base F) (dc : 0<d ∧ d≤1)
    (rad : Radii F m) (jk : j≤k) : Cert F m d k x := by
  induction jk with
  | refl => exact a
  | @step n _ h =>
    have z := h.sub (initial B dc rad n) a.2.1 B dc rad
    rw [show x-0=x by grind] at z
    exact z

/-- Equality modulo p, witnessed with two naturals rather than an integer coercion. -/
def Residue (p z y : R) := ∃ u v : Nat,z=y+p*((u:R)-(v:R))

theorem Residue.unique (h : Residue p z y) (p0 : 0<p) (z0 : 0<z) (zp : z<p)
    (y0 : 0≤y) (yp : y≤p) : z=y := by
  obtain ⟨u,v,e⟩ := h
  rcases Nat.lt_trichotomy u v with t|t|t
  · have a := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) (u+1) v t
    rw [Erdos188.OrderFacts.rule_natCast_succ] at a
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left a (Std.le_of_lt p0)
    grind
  · rw [t] at e;grind
  · have a := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) (v+1) u t
    rw [Erdos188.OrderFacts.rule_natCast_succ] at a
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left a (Std.le_of_lt p0)
    grind

section Ring
omit [LinearOrder R] [IsStrictOrderedRing R]
theorem Residue.same (h : Residue p z y) (x:R) : Residue p (x+z) (x+y) := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨u,v,by grind⟩
theorem Residue.down (h : Residue p z y) (x:R) : Residue p (x+z) (x+y-p) := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨u+1,v,by rw [Erdos188.OrderFacts.rule_natCast_succ];grind⟩
theorem Residue.up (h : Residue p z y) (x:R) : Residue p (x+z) (x+y+p) := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨u,v+1,by rw [Erdos188.OrderFacts.rule_natCast_succ];grind⟩
end Ring

/-- Three ordinary nonnegative differences implement one signed addition
modulo p, including exactly the two possible boundary carries. -/
theorem merge (B : Base F) (dc : 0<d ∧ d≤1) (rad : Radii F m)
    (a : Cert F m d j p) (b : Cert F m d j y) (yp : y≤p) (e : Residue p z y)
    (xl : -p≤x) (xu : x≤p) (c : Cert F m d j x ∨ Cert F m d j (-x)) :
    ∃ w,Cert F m d (j+3) w ∧ w≤p ∧ Residue p (x+z) w := by
  have y0 := b.2.1
  have p1 := a.lift B dc rad (Nat.le_succ j)
  have y1 := b.lift B dc rad (Nat.le_succ j)
  rcases c with cx|cx
  · have d1 := a.sub cx xu B dc rad
    by_cases q : x+y≤p
    · have h := d1.sub y1 (show y≤p-x by grind) B dc rad
      rw [show p-x-y=p-(x+y) by grind] at h
      have x0 := cx.2.1
      have h' := (p1.lift B dc rad (Nat.le_succ _)).sub h (by grind) B dc rad
      rw [show p-(p-(x+y))=x+y by grind] at h'
      exact ⟨_,h',q,e.same x⟩
    · have h := y1.sub d1 (show p-x≤y by grind) B dc rad
      rw [show y-(p-x)=x+y-p by grind] at h
      exact ⟨_,h.lift B dc rad (Nat.le_succ _),by grind,e.down x⟩
  · have neg := cx.2.1
    by_cases q : 0≤x+y
    · have h := b.sub cx (show -x≤y by grind) B dc rad
      rw [show y- -x=x+y by grind] at h
      exact ⟨_,h.lift B dc rad (by omega),by grind,e.same x⟩
    · have h := cx.sub b (show y≤ -x by grind) B dc rad
      have l := p1.sub h (show -x-y≤p by grind) B dc rad
      rw [show p-(-x-y)=x+y+p by grind] at l
      exact ⟨_,l.lift B dc rad (Nat.le_succ _),by grind,e.up x⟩

theorem combine (B : Base F) (dc : 0<d ∧ d≤1) (rad : Radii F m)
    {δ : R} (dδ : d≤δ) (fp : F p) (pp : 0<p) (pδ : δ≤m 0 p)
    (L : List R)
    (cost : ∀ x∈L,F x ∧ -p≤x ∧ x≤p ∧ ((0≤x ∧ δ≤m 0 x) ∨ (x≤0 ∧ δ≤m 0 (-x)))) :
    ∃ w,Cert F m d (3*L.length) w ∧ w≤p ∧ Residue p (total L id) w := by
  have z : F 0 := by simpa only [Erdos188.OrderFacts.rule_natCast_zero] using B.nat 0
  have cap : Cert F m d 0 p := ⟨fp,Std.le_of_lt pp,Std.le_trans dδ pδ⟩
  induction L with
  | nil =>
    exact ⟨0,initial B dc rad _,Std.le_of_lt pp,0,0,by rw [total];grind⟩
  | cons x l ih =>
    obtain ⟨w,h,k,e⟩ := ih (fun i m=>cost i (List.mem_cons_of_mem _ m))
    obtain ⟨fx,xl,xu,q⟩ := cost x (by simp)
    have a : Cert F m d (3*l.length) x ∨ Cert F m d (3*l.length) (-x) := by
      rcases q with ⟨v,t⟩|⟨v,t⟩
      · have c : Cert F m d 0 x := ⟨fx,v,Std.le_trans dδ t⟩
        exact .inl (c.lift B dc rad (Nat.zero_le _))
      · have g : F (-x) := by rw [show -x=0-x by grind];exact B.sub z fx
        have c : Cert F m d 0 (-x) := ⟨g,by grind,Std.le_trans dδ t⟩
        exact .inr (c.lift B dc rad (Nat.zero_le _))
    rw [List.length_cons,Nat.mul_succ,total]
    exact merge B dc rad (cap.lift B dc rad (Nat.zero_le _)) h k e xl xu a

theorem propagate (rad : Radii F m) (B : Base F) (M : Nat) (δ ρ : R) (dp : 0<δ)
    (rp : 0<ρ) (cover : ∀ z:R,F z→0≤z→z<ρ→∃ (p:R) (L:List R),
      F p ∧ z<p ∧ δ≤m 0 p ∧ L.length≤M ∧ total L id=z ∧
      ∀ x∈L,F x ∧ -p≤x ∧ x≤p ∧ ((0≤x ∧ δ≤m 0 x) ∨ (x≤0 ∧ δ≤m 0 (-x)))) :
    ∃ (j:Nat) (η:R),0<η ∧ ∀ z:R,F z→0≤z→z<ρ→η≤m j z := by
  have _ := rp
  obtain ⟨d,dc,dδ⟩ : ∃ d:R,(0<d ∧ d≤1) ∧ d≤δ := by
    by_cases e : δ≤1
    · exact ⟨δ,⟨dp,e⟩,Std.le_refl _⟩
    · exact ⟨1,by grind⟩
  refine ⟨3*M,threshold d (3*M),(bounds dc _).1,?_⟩
  intro z fz nz zρ
  by_cases e : z=0
  · subst z;rw [rad.one];exact (bounds dc _).2
  obtain ⟨p,L,fp,zp,l,b,t,h⟩ := cover z fz nz zρ
  obtain ⟨w,g,k,u⟩ := combine B dc rad dδ fp (by grind) l L h
  rw [t] at u
  have q := u.unique (by grind) (by grind) zp g.2.1 k
  rw [q]
  exact (g.lift B dc rad (Nat.mul_le_mul_left 3 b)).2.2

end Radii
end Erdos188.Radius

-- RadiusCascade.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
namespace Orbit
variable {S : Base F} {φ ψ : Plane F→R} {x y z : Plane F} {u' v' : Turn F}

variable {M : Mean (Turn F) R} {I : Mean (Plane F) R}

omit [IsStrictOrderedRing R] in
theorem scaled_angle (h : Radial S φ) (u : Turn F) (fa : F a) (fr : F r)
    (e : r*r=norm2 (delta S (ofT (unit S)) (ofT u)).val) :
    φ (negT S (axis S a fa) u)=φ (axis S (a*r) (S.mul fa fr)) := by
  apply h.radial
  rw [negT_norm,dist_axis,dist_axis,←e]
  grind

theorem lift_diff (sq : Roots F) (h : Radial S φ) (d : Diff S φ (next S M φ))
    (a b : R) (fa : F a) (fb : F b) (ha : 0≤a) (hb : 0≤b) (u : Turn F) :
    (φ (negT S (axis S a fa) u)*φ (negT S (axis S b fb) u))^2 ≤
      next S M φ (negT S (axis S (a-b) (S.sub fa fb)) u) := by
  obtain ⟨r,fr,p,e⟩ := sq _ (fnorm S (delta S (ofT (unit S)) (ofT u))) (norm_nn _)
  rw [scaled_angle h u fa fr e,scaled_angle h u fb fr e,
    scaled_angle (next_radial h M) u (S.sub fa fb) fr e]
  have t : axis S ((a-b)*r) (S.mul (S.sub fa fb) fr) =
      axis S (a*r-b*r) (S.sub (S.mul fa fr) (S.mul fb fr)) := by
    apply Subtype.ext;apply Prod.ext <;> dsimp [axis]; grind
  rw [t]
  exact d _ _ _ _ (Erdos188.OrderFacts.rule_mul_nonneg ha p) (Erdos188.OrderFacts.rule_mul_nonneg hb p)

theorem next_diff (complete : Complete R) (sq : Roots F) (h : Radial S φ)
    (p : Invariant S M) (d : Diff S φ (next S M φ)) :
    Diff S (next S M φ) (next S M (next S M φ)) := by
  intro a b fa fb ha hb
  let x := axis S a fa
  let y := axis S b fb
  let z := axis S (a-b) (S.sub fa fb)
  let k := fun u => φ (negT S x u)*φ (negT S y u)
  have bk : Bounded k :=
    bd_mul (bnd h (negT S x)) (bnd h (negT S y))
  have t : next S M φ x * next S M φ y ≤ M.val k := next_product complete h p x y
  have n := Erdos188.OrderFacts.rule_mul_nonneg (next_nn complete h p x) (next_nn complete h p y)
  have m := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤ M.val k-next S M φ x*next S M φ y by grind)
    (show 0≤ M.val k+next S M φ x*next S M φ y by grind)
  have l := mean_sq M bk
  have q : M.val (fun u => k u*k u) ≤ next S M (next S M φ) z := by
    apply M.mono _ _ (bd_mul bk bk) (bnd (next_radial h M) (negT S z))
    intro u
    rw [show k u*k u=(k u)^2 by grind]
    exact lift_diff sq h d a b fa fb ha hb u
  change (next S M φ x*next S M φ y)^2 ≤ next S M (next S M φ) z
  grind

def cascade (S : Base F) (M : Mean (Turn F) R) (φ : Plane F→R) : Nat→Plane F→R
  | 0 => next S M φ
  | n+1 => next S M (cascade S M φ n)

theorem cascade_rad (h : Radial S φ) (M : Mean (Turn F) R) (n : Nat) :
    Radial S (cascade S M φ n) := by
  induction n with
  | zero => exact next_radial h M
  | succ n ih => exact next_radial ih M

theorem cascade_diff (complete : Complete R) (sq : Roots F)
    (h : Extreme (Radial S) φ) (p : Invariant S M) (n : Nat) :
    Diff S (cascade S M φ n) (next S M (cascade S M φ n)) := by
  induction n with
  | zero => exact base_diff complete sq h p
  | succ n ih => exact next_diff complete sq (cascade_rad h.1 M n) p ih

theorem cascade_thin (complete : Complete R) (sq : Roots F)
    (h : Radial S φ) (p : Invariant S M) (t : Thin S I φ) (n : Nat) :
    Thin S I (cascade S M φ n) := by
  induction n with
  | zero => exact next_thin complete sq h p t
  | succ n ih => exact next_thin complete sq (cascade_rad h M n) p ih

noncomputable def ray (S : Base F) (M : Mean (Turn F) R) (φ : Plane F→R)
    (n : Nat) (x : R) : R := by
  classical
  exact if hx : F x then cascade S M φ n (axis S x hx) else 0

omit [IsStrictOrderedRing R] in
theorem ray_eq (S : Base F) (M : Mean (Turn F) R) (φ : Plane F→R)
    (n : Nat) (x : R) (hx : F x) :
    ray S M φ n x = cascade S M φ n (axis S x hx) := by
  unfold ray
  exact dite_eq_left hx

theorem rays (complete : Complete R) (sq : Roots F)
    (h : Extreme (Radial S) φ) (p : Invariant S M) : Radii F (ray S M φ) := by
  constructor
  · intro j a fa _
    rw [ray_eq S M φ j a fa]
    cases j with
    | zero => exact next_nn complete h.1 p _
    | succ n => exact next_nn complete (cascade_rad h.1 M n) p _
  · intro j
    rw [ray_eq S M φ j 0 (fzero S)]
    exact (cascade_rad h.1 M j).norm
  · intro j a b fa fb hb e
    rw [ray_eq S M φ j a fa,ray_eq S M φ j b fb,ray_eq S M φ (j+1) _ (S.sub fa fb)]
    exact cascade_diff complete sq h p j a b fa fb (Std.le_trans hb e) hb

end Orbit
end Radius
end Erdos188

-- RadiusSpan.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Bounded signed witnesses for the finite angular cover step.
The list may repeat entries; no sign choice for the input is fixed. -/
def Span (F : R → Prop) : Prop :=
  ∀ (Q : List (Turn F)) (r : R) (g : R → Prop), F r → 0<r →
    (∀ v : Turn F,∃ q∈Q,∀ x:R,F x → 0≤x → x^2=(2*r*(cm q.val v.val).1)^2 → g x) →
    ∃ (M:Nat) (ρ:R),0<ρ ∧ ∀ z:R,F z → 0≤z → z<ρ →
      ∃ (p:R) (L:List R),F p ∧ z<p ∧ g p ∧ L.length≤M ∧ total L id=z ∧
        ∀ x∈L,F x ∧ -p≤x ∧ x≤p ∧ ((0≤x ∧ g x) ∨ (x≤0 ∧ g (-x)))

end Erdos188.Radius

-- RadiusCover.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
namespace Orbit
variable {S : Base F} {φ ψ : Plane F→R} {x y z : Plane F} {u' v' : Turn F}

variable {M : Mean (Turn F) R}

theorem net_gram (h : Radial S φ) (x : Plane F) :
    PSD (fun u v => ang S φ x u v - φ x*φ x) := by
  have c := (h.pd.rest (origin S)).pull (fun u => rot S u x)
  have t (u) : φ (delta S (origin S) (rot S u x))=φ x := by
    rw [h.pd.sym (origin S) (rot S u x),delta_zero]
    exact h.radial _ _ (dist_rot S u x)
  unfold Radius.rest at c
  simp only [t,delta_self,h.norm] at c
  have e : (1:R)⁻¹=1 := by grind
  rw [e] at c
  simp only [Erdos188.OrderFacts.rule_one_mul] at c
  exact c

theorem angular_net (complete : Complete R) (h : Radial S φ) (x : Plane F)
    (p : 0<φ x) : ∃ (η:R) (L:List (Turn F)),0<η ∧
      ∀u,∃v∈L,η≤ang S φ x u v := by
  have t := Erdos188.OrderFacts.rule_mul_pos p p
  have d (u) : ang S φ x u u - φ x*φ x = 1 - φ x*φ x := by
    unfold ang;rw [delta_self,h.norm]
  obtain ⟨L,l⟩ := net complete (net_gram h x) _ d (-(φ x*φ x)/2) (by grind)
  refine ⟨φ x*φ x/2,L,by grind,?_⟩
  intro u
  obtain ⟨v,m,e⟩ := l u
  exact ⟨v,m,by grind⟩

theorem correction (S : Base F) (sq : Roots F) (z : Turn F) :
    ∃ q,mulT S (mulT S q q) z=minus S (unit S) := by
  obtain ⟨q,e⟩ := root_turn S sq (minus S (mirror S z))
  refine ⟨q,?_⟩
  rw [e]
  have k := z.property.2
  dsimp [norm2] at k
  apply Subtype.ext
  apply Prod.ext <;> dsimp [minus,mirror,mulT,cm,ofT,neg,unit] <;> grind

theorem rotated_net (h : Radial S φ) (x : Plane F) (v q z : Turn F)
    (eq : mulT S (mulT S q q) z=minus S (unit S)) :
    ang S φ x (mulT S v v) z =
      ang S φ x (mulT S (mulT S q v) (mulT S q v)) (minus S (unit S)) := by
  rw [sq_turn,←eq,ang_same h x (mulT S q q)]

theorem net_norm (S : Base F) (fr : F r) (u : Turn F) :
    norm2 (delta S (rot S (mulT S u u) (axis S r fr)) (rot S (minus S (unit S)) (axis S r fr))).val =
      (2*r*u.val.1)^2 := by
  have t := u.property.2
  dsimp [norm2] at t
  dsimp [norm2,delta,rot,prod,ofT,mulT,cm,axis,unit,minus,neg]
  grind

theorem cover (complete : Complete R) (sq : Roots F) (h : Radial S φ) (fr : F r)
    (p : 0<φ (axis S r fr)) :
    ∃(η:R)(Q:List (Turn F)),0<η ∧ ∀ v : Turn F,∃ q∈Q,
      ∀ a:R,∀ fa:F a,a^2=(2*r*(cm q.val v.val).1)^2→η≤φ (axis S a fa) := by
  obtain ⟨η,L,b,z⟩ := angular_net complete h _ p
  let k := fun y => Classical.choose (correction S sq y)
  have t (y) : mulT S (mulT S (k y) (k y)) y=minus S (unit S) :=
    Classical.choose_spec (correction S sq y)
  refine ⟨η,L.map k,b,?_⟩
  intro v
  obtain ⟨w,m,e⟩ := z (mulT S v v)
  refine ⟨k w,List.mem_map.mpr ⟨w,m,rfl⟩,?_⟩
  intro a fa f
  rw [rotated_net h _ _ _ _ (t w)] at e
  apply Std.le_trans e
  apply Std.le_of_eq
  apply h.radial
  rw [net_norm,dist_axis,f]
  rfl

theorem bump (complete : Complete R) (sq : Roots F) (span : Span F)
    (h : Extreme (Radial S) φ) (p : Invariant S M)
    (ne : x≠origin S) (nz : φ x≠0) :
    ∃(j:Nat)(η ρ:R),0<η∧0<ρ∧∀ t:Plane F,norm2 t.val<ρ→η≤cascade S M φ j t := by
  obtain ⟨r,fr,n,k⟩ := sq _ (fnorm S x) (norm_nn _)
  have q := norm_pos ne
  have rp : 0<r := by grind
  have b : 0<next S M φ (axis S r fr) := by
    rw [next_square h p,h.1.radial (axis S r fr) x (by rw [dist_axis];grind)]
    have := Erdos188.OrderFacts.rule_sq_pos nz
    grind
  obtain ⟨δ,Q,u,m⟩ := cover complete sq (next_radial h.1 M) fr b
  let g := fun a => δ≤ray S M φ 0 a
  have v (z:Turn F) : ∃q∈Q,∀a:R,F a→0≤a→a^2=(2*r*(cm q.val z.val).1)^2→g a := by
    obtain ⟨y,w,e⟩ := m z
    refine ⟨y,w,?_⟩
    intro a fa _ eq
    unfold g
    rw [ray_eq S M φ 0 a fa]
    exact e a fa eq
  obtain ⟨l,ρ,w,t⟩ := span Q r g fr rp v
  obtain ⟨j,η,i,a⟩ := (rays complete sq h p).propagate S l δ ρ u w t
  refine ⟨j,η,ρ*ρ,i,Erdos188.OrderFacts.rule_mul_pos w w,?_⟩
  intro y f
  obtain ⟨r',fr',b',k'⟩ := sq _ (fnorm S y) (norm_nn _)
  have s : r'<ρ := by
    apply Std.not_le.mp;intro no
    have := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤r'-ρ by grind) (show 0≤r'+ρ by grind)
    grind
  have y' := a r' fr' b' s
  rw [ray_eq S M φ j _ fr',
    (cascade_rad h.1 M j).radial _ y (by rw [dist_axis];grind)] at y'
  exact y'

end Orbit
end Radius
end Erdos188

-- RadiusLocal.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample.Smooth Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G I J : Type} {a b c s t ε : R}

namespace Toral

variable {F : R→Prop} {r L H : R}

/-- An arbitrarily small positive period in the ground field. -/
theorem period (complete : Complete R) (B : Base F) (p : 0<r) :
    ∃ L:R,F L ∧ 0<L ∧ 2*L^2<r := by
  let d := basicScale complete
  obtain ⟨n,u,v⟩ := ((d.null 1 (by grind)).both (d.null (r/2) (by grind))).pick
  have q := d.pos n
  have a : F 1 := (plane_base B).cardinal.2.1
  have b : F (d.val n) := B.inv (B.add (B.nat n) a)
    (by have := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=n);grind)
  have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left (show d.val n<1 by grind) q
  exact ⟨_,b,q,by grind⟩

structure Period (F : R→Prop) (L : R) (w : R→R) : Prop where
  pos : 0<L
  ok : ∀ x,F x→F (w x)
  range : ∀ x,0≤w x ∧ w x<L
  carry : ∀ x,∃ a b:Nat, x=w x+L*((a:R)-(b:R))

theorem wrap (complete : Complete R) (B : Base F) (fl : F L) (lp : 0<L) :
    ∃ w:R→R,Period F L w := by
  have pick (x:R) : ∃ w:R, (F x→F w) ∧ (0≤w ∧ w<L) ∧
       ∃ a b:Nat,x=w+L*((a:R)-(b:R)) := by
    obtain ⟨a,b,d,e⟩ := floor0 complete (x*L⁻¹)
    have h := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right d (Std.le_of_lt lp)
    have k := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right e lp
    have g : x*L⁻¹*L=x := by grind
    rw [g] at h k
    exact ⟨x-L*((a:R)-(b:R)),fun fx => B.sub fx (B.mul fl (B.sub (B.nat a) (B.nat b))),
      by grind, a,b,by grind⟩
  exact ⟨fun x=>Classical.choose (pick x),lp,
    fun x=>(Classical.choose_spec (pick x)).1,
    fun x=>(Classical.choose_spec (pick x)).2.1,
    fun x=>(Classical.choose_spec (pick x)).2.2⟩

variable {w : R→R}

theorem Period.jump (W : Period F L w) (x h : R) :
    w x+h=w (x+h) ∨ w (x+h)+L ≤ w x+h ∨ w x+h+L ≤ w (x+h) := by
  obtain ⟨a,b,e⟩ := W.carry x
  obtain ⟨c,d,j⟩ := W.carry (x+h)
  have q : w x+h-w (x+h)=L*(((c+b:Nat):R)-((a+d:Nat):R)) := by
    rw [Erdos188.OrderFacts.rule_natCast_add,Erdos188.OrderFacts.rule_natCast_add];grind
  rcases Nat.lt_trichotomy (a+d) (c+b) with u|u|u
  · have z := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) (a+d+1) (c+b) u
    rw [Erdos188.OrderFacts.rule_natCast_succ] at z
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left z (Std.le_of_lt W.pos)
    exact .inr (.inl (by grind))
  · rw [u] at q
    exact .inl (by grind)
  · have z := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) (c+b+1) (a+d) u
    rw [Erdos188.OrderFacts.rule_natCast_succ] at z
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left z (Std.le_of_lt W.pos)
    exact .inr (.inr (by grind))

theorem Period.component (W : Period F L w) {h:R} (a : -H≤h ∧ h≤H) :
    ∃ p:R→R,(∀ x, -L≤p x ∧ p x≤L) ∧
      ∀ x, p (x+h)≤p x+H ∧ (w (x+h)=w x+h ∨ p (x+h)+L≤p x+H) := by
  by_cases s : 0≤h
  · refine ⟨w,fun x=>by have := W.range x;grind,?_⟩
    intro x
    have := W.jump x h;have := W.range x;have := W.range (x+h);grind
  · refine ⟨fun x=>-w x,fun x=>by have := W.range x;grind,?_⟩
    intro x
    have := W.jump x h;have := W.range x;have := W.range (x+h);grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
def plus (B : Base F) (h x : Radius.Plane F) : Radius.Plane F :=
  ⟨(x.val.1+h.val.1,x.val.2+h.val.2),B.add x.property.1 h.property.1,
    B.add x.property.2 h.property.2⟩

def push (W : Period F L w) (x : Radius.Plane F) : Radius.Plane F :=
  ⟨(w x.val.1,w x.val.2),W.ok _ x.property.1,W.ok _ x.property.2⟩

theorem near (W : Period F L w) (small : 2*L^2<r) (x : Radius.Plane F) :
    norm2 (push W x).val < r := by
  have piece (t:R) : (w t)^2<L^2 := by
    have h := W.range t
    have := Erdos188.OrderFacts.rule_mul_pos (show 0<L-w t by grind) (show 0<L+w t by grind)
    grind
  have := piece x.val.1;have := piece x.val.2
  dsimp [norm2,push]
  grind


omit [IsStrictOrderedRing R] in
theorem under {f : G→R} (b : Bounded f) (t : I→G) : Bounded (fun x=>f (t x)) := by
  obtain ⟨k,u⟩ := b
  exact ⟨k,fun x=>u _⟩

def forward (M : Mean G R) (t : G→G) : Mean G R where
  val f := M.val (fun g=>f (t g))
  const := M.const
  add _ _ b d := M.add _ _ (under b t) (under d t)
  mul c _ b := M.mul c _ (under b t)
  mono _ _ b d e := M.mono _ _ (under b t) (under d t) (fun x=>e (t x))

theorem compare (M : Mean G R) {f g p q : G→R}
    (bf : Bounded f) (bg : Bounded g) (bp : Bounded p) (bq : Bounded q)
    (eq : M.val q = M.val p)
    (k : ∀ x,L*f x+2*q x ≤ (L*g x+2*p x)+4*H) :
    L*M.val f ≤ L*M.val g+4*H := by
  have l := M.mono _ _ ((bf.scale L).add (bq.scale 2))
    (((bg.scale L).add (bp.scale 2)).add (Bounded.const (4*H))) k
  rw [M.add _ _ (bf.scale L) (bq.scale 2),
    M.add _ _ ((bg.scale L).add (bp.scale 2)) (Bounded.const (4*H)),
    M.add _ _ (bg.scale L) (bp.scale 2),M.mul _ _ bf,M.mul _ _ bg,M.mul _ _ bp,
    M.mul _ _ bq,M.const,eq] at l
  grind only

theorem potential (W : Period F L w) (B : Base F) {h : Radius.Plane F}
    (hp : 0≤H) (small : norm2 h.val < H^2) :
    ∃ p : Radius.Plane F→R, Bounded p ∧ ∀ x,
      p (plus B h x)≤p x+2*H ∧
      (push W (plus B h x)=plus B h (push W x) ∨ p (plus B h x)+L≤p x+2*H) := by
  unfold norm2 at small
  have nn := Erdos188.OrderFacts.rule_sq_nonneg (a:=h.val.1)
  have mm := Erdos188.OrderFacts.rule_sq_nonneg (a:=h.val.2)
  obtain ⟨p,b,p1⟩ := W.component (sq_le_bounds (a:=h.val.1) (by grind only) hp)
  obtain ⟨q,c,q1⟩ := W.component (sq_le_bounds (a:=h.val.2) (by grind only) hp)
  refine ⟨fun x=>p x.val.1+q x.val.2, ⟨2*L,fun x=>?_⟩,fun x=>?_⟩
  · have b1:= b x.val.1;have c1 := c x.val.2;clear b c p1 q1;grind only
  · obtain ⟨a,a1⟩ := p1 x.val.1
    obtain ⟨d,d1⟩ := q1 x.val.2
    clear b c p1 q1
    dsimp only [plus,push]
    refine ⟨by grind only,?_⟩
    rcases a1 with u|j
    · rcases d1 with v|k
      · exact .inl (Subtype.ext (Prod.ext u v))
      · exact .inr (by grind only)
    · exact .inr (by grind only)

theorem transfer (W : Period F L w) (B : Base F)
    (M : Mean (Radius.Plane F) R)
    (inv : ∀ i f,Bounded f→M.val (fun x=>f (plus B i x))=M.val f)
    (hp : 0≤H) (h : Radius.Plane F)
    (f : Radius.Plane F→R) (small : norm2 h.val < H^2) (b : ∀x,-1≤f x ∧ f x≤1) :
    let N := forward M (push W)
    L*N.val f - 4*H ≤ L*N.val (fun x=>f (plus B h x)) ∧
    L*N.val (fun x=>f (plus B h x)) ≤ L*N.val f+4*H := by
  obtain ⟨p,bp,charges⟩ := potential W B hp small
  let P := push W
  let Y := fun x => f (P (plus B h x))
  let Z := fun x => f (plus B h (P x))
  let Q := fun x => p (plus B h x)
  have bq : Bounded Q := under bp _
  have by' : Bounded Y := ⟨1,fun x=>b _⟩
  have bz : Bounded Z := ⟨1,fun x=>b _⟩
  have pair (x) :
      L*Y x+2*Q x ≤ L*Z x+2*p x+4*H ∧
      L*Z x+2*Q x ≤ L*Y x+2*p x+4*H := by
    obtain ⟨a,e⟩ := charges x
    clear charges inv bp bq by' bz
    rcases e with u|u
    · have j : Y x=Z x := congrArg f u
      dsimp only [Q];grind only
    · have by'' : -1≤Y x ∧ Y x≤1 := b _
      have bz' : -1≤Z x ∧ Z x≤1 := b _
      have m := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left by''.1 (Std.le_of_lt W.pos)
      have n := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left by''.2 (Std.le_of_lt W.pos)
      have m' := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left bz'.1 (Std.le_of_lt W.pos)
      have n' := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left bz'.2 (Std.le_of_lt W.pos)
      dsimp only [Q];grind only
  have eq : M.val Q = M.val p := inv h p bp
  have l := compare M by' bz bp bq eq (fun x=>(pair x).1)
  have k := compare M bz by' bp bq eq (fun x=>(pair x).2)
  have v : M.val Y = (forward M P).val f :=
    inv h (fun x=>f (P x)) ⟨1,fun x=>b _⟩
  clear charges inv bp bq by' bz pair
  rw [v] at l k
  change L*(forward M P).val f - 4*H≤ L*M.val Z ∧ L*M.val Z≤L*(forward M P).val f+4*H
  grind only

end Toral

open Toral in
/-- A locally supported mean. Its translation modulus follows by charging
wrap-around errors to the telescoping signed coordinate potentials, not by
a countable-additivity argument. -/
theorem locale (complete : Complete R) {F : R→Prop} (B : Base F) (r : R) (pos : 0<r) :
    ∃ M : Mean (Radius.Plane F) R,
      (∀ a f,Bounded f→(∀ x,norm2 x.val<r→a≤f x)→a≤M.val f) ∧
      ∀ ε:R,0<ε→∃ δ:R,0<δ ∧ ∀ (h : Radius.Plane F) (f g : Radius.Plane F→R),
        norm2 h.val<δ→(∀ x,-1≤f x ∧ f x≤1)→
        (∀ x y,y.val=(x.val.1+h.val.1,x.val.2+h.val.2)→g x=f y)→
        M.val f-ε≤M.val g ∧ M.val g≤M.val f+ε := by
  obtain ⟨L,fl,lp,small⟩ := period complete B pos
  obtain ⟨w,W⟩ := wrap complete B fl lp
  have a : F 0 := (plane_base B).cardinal.1
  let _ : Nonempty (Radius.Plane F) := ⟨⟨(0,0),a,a⟩⟩
  have comm (i j x : Radius.Plane F) : plus B i (plus B j x)=plus B j (plus B i x) := by
    apply Subtype.ext;apply Prod.ext <;> dsimp [plus] <;> grind
  obtain ⟨M,u⟩ := amenable complete (plus B) comm
  let N := forward M (push W)
  refine ⟨N,?_,?_⟩
  · intro a f b k
    have l := M.mono _ _ (Bounded.const a) (under b (push W)) (fun x=>k _ (near W small x))
    rw [M.const] at l
    exact l
  intro ε ep
  let H := L*ε/4
  have hp : 0<H := by have := Erdos188.OrderFacts.rule_mul_pos lp ep;unfold H;grind
  refine ⟨H^2,Erdos188.OrderFacts.rule_sq_pos (show H≠0 by grind),?_⟩
  intro h f g h2 k e
  have eq : g=(fun x=>f (plus B h x)) := funext (fun x=>e x _ rfl)
  have q := transfer W B M u (Std.le_of_lt hp) h f h2 k
  change L*N.val f-4*H≤L*N.val (fun x=>f (plus B h x)) ∧
      L*N.val (fun x=>f (plus B h x))≤L*N.val f+4*H at q
  rw [←eq] at q
  clear u e k
  have h4 : 4*H=L*ε := by unfold H;grind
  constructor
  · apply Std.not_lt.mp
    intro bad
    have y := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left bad lp
    grind only
  · apply Std.not_lt.mp
    intro bad
    have y := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left bad lp
    grind only


end Erdos188.Radius

-- RadiusFinal.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {F : R → Prop} {x y z : Plane F} {φ : Plane F → R}
namespace SmoothOff

variable (base : Base F)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sub_self (x : Plane F) : delta base x x = origin base := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [delta,origin] <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sub_origin (x : Plane F) : delta base x (origin base) = x := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [delta,origin] <;> grind

theorem bound (h : Radial base φ) (x : Plane F) : -1 ≤ φ x ∧ φ x ≤ 1 := by
  have p := h.pd.abs x (origin base)
  rw [sub_self,sub_self,sub_origin,h.norm] at p
  grind

theorem total_lim {I : Type} (L : List I) {g : I → Nat → R} {b : I→R}
    (h : ∀ i,Lim (g i) (b i)) :
    Lim (fun n => total L (fun i => g i n)) (total L b) := by
  induction L with
  | nil => exact Lim.const 0
  | cons i L ih => exact (h i).add ih

theorem gram_lim {s : Nat → Plane F → R} (q : Pointwise s φ) (L T : List (R×Plane F)) :
    Lim (fun i => gram (fun x y=> s i (delta base x y)) L T)
      (gram (fun x y=>φ (delta base x y)) L T) := by
  unfold gram
  apply total_lim L (g:=fun a n=>total T (fun b=>a.1*b.1*s n (delta base a.2 b.2)))
  intro a
  apply total_lim T (g:=fun b n=>a.1*b.1*s n (delta base a.2 b.2))
  intro b
  exact (Lim.const _).mul (q _)

theorem closed (s : Nat→Plane F→R) (φ : Plane F→R) (q : Pointwise s φ)
    (h : ∀ i,Radial base (s i)) : Radial base φ := by
  constructor
  · exact (q _).unique ((Lim.const _).same (fun i=>(h i).norm))
  · intro x y e
    exact (q x).unique ((q y).same (fun i=>(h i).radial _ _ e))
  · constructor
    · intro x y
      exact (q _).unique ((q _).same (fun i=>(h i).pd.sym x y))
    · intro L
      exact lim_ge (gram_lim base q L L) ⟨0,fun i _=>(h i).pd.pos L⟩

theorem space (complete : Complete R) (code : Nat→Plane F) (onto : ∀ x,∃n,code n=x) :
    Space (Radial base) code := by
  apply space_of_closed complete code onto _ (fun _ h=>bound base h) (closed base)
  exact ⟨fun _=>1,rfl,fun _ _ _=>rfl,PSD.constant (by grind)⟩

def Dichotomy (base : Base F) :=
  ∀ φ,Extreme (Radial base) φ →
    (∀ x,x≠origin base → φ x=0) ∨
    (∀ ε:R,0<ε → ∃ d:R,0<d ∧ ∀x y:Plane F,norm2 (delta base x y).val<d →
      φ x-ε ≤ φ y ∧ φ y ≤ φ x+ε)

def Off (base : Base F) (φ : Plane F→R) :=
  ∀ ε:R,0<ε → ∃ d:R,0<d ∧ ∀x y:Plane F,x≠origin base → y≠origin base →
    norm2 (delta base x y).val<d → φ x-ε < φ y ∧ φ y < φ x+ε

theorem off_zero {code : Nat→Plane F} (k : Space (Radial base) code)
    (extreme : Dichotomy base) (h : Radial base φ) : Off base φ := by
  intro ε ep
  apply Classical.byContradiction
  intro no
  let s := basicScale k.complete
  let trouble (n : Nat) (p : Plane F × Plane F) :=
    p.1≠origin base ∧ p.2≠origin base ∧ norm2 (delta base p.1 p.2).val < s.val n ∧
    ¬(φ p.1-ε<φ p.2 ∧ φ p.2<φ p.1+ε)
  have get (n : Nat) : ∃ p,trouble n p := by
    apply Classical.byContradiction
    exact fun bad=>no ⟨s.val n,s.pos n,fun x y a b l=>
      Classical.byContradiction fun u=>bad ⟨(x,y),a,b,l,u⟩⟩
  let P (n) := Classical.choose (get n)
  have c (n) : trouble n (P n) := Classical.choose_spec (get n)
  let x (n) := (P n).1
  let y (n) := (P n).2
  have step (ψ : Plane F→R) (ex : Extreme (Radial base) ψ) :
      Lim (fun n=>ψ (x n)-ψ (y n)) 0 := by
    rcases extreme ψ ex with spike|uc
    · apply (Lim.const (0:R)).same
      intro i
      rw [spike _ (c i).1,spike _ (c i).2.1];grind
    · intro r rp
      obtain ⟨d,p,z⟩ := uc (r/2) (by grind)
      apply (s.null.below d p).map
      intro i l
      have := z (x i) (y i) (Std.lt_trans (c i).2.2.1 l)
      grind
  obtain ⟨i,u⟩ := (boundary_diff k (fun _=>bound base) x y step h ε ep).pick
  apply (c i).2.2.2
  change φ (x i)-ε<φ (y i) ∧ φ (y i)<φ (x i)+ε
  grind

theorem distance_le (x y : Plane F) :
    norm2 (delta base x y).val ≤ 2*(norm2 x.val+norm2 y.val) := by
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=x.val.1+y.val.1)
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=x.val.2+y.val.2)
  dsimp [delta,norm2]
  grind

theorem approach (complete : Complete R) :
    ∃ p : Nat→Plane F,(∀ n,p n≠origin base) ∧ Lim (fun n=>norm2 (p n).val) 0 := by
  let s := basicScale complete
  have f (i : Nat) : F (s.val i) := by
    have hn := base.nat (i+1)
    rw [Erdos188.OrderFacts.rule_natCast_succ] at hn
    have := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=i)
    exact base.inv hn (by grind)
  have z := base.nat 0
  rw [Erdos188.OrderFacts.rule_natCast_zero] at z
  refine ⟨fun i=>⟨(s.val i,0),f i,z⟩,?_,?_⟩
  · intro i h
    have l := congrArg (fun q : Plane F=>q.val.1) h
    change s.val i=0 at l
    have := s.pos i;grind
  · have h := s.null.square
    rw [show (0:R)^2=0 by grind] at h
    apply h.same
    intro i
    dsimp [norm2];grind

theorem at_origin (complete : Complete R) (h : Radial base φ) (g : Off base φ) :
    ∃ c:R,∀ ε:R,0<ε→∃ d:R,0<d ∧ ∀ x : Plane F,x≠origin base→norm2 x.val<d→
      c-ε<φ x ∧ φ x<c+ε := by
  obtain ⟨p,a,l⟩ := approach base complete
  obtain ⟨σ,k,c,b⟩ := subsequence complete (fun n=>φ (p n)) (fun i=>bound base h _)
  refine ⟨c,?_⟩
  intro ε ep
  obtain ⟨d,dp,q⟩ := g (ε/2) (by grind)
  obtain ⟨i,s,r⟩ := (((l.subseq k).below (d/4) (by grind)).both (b (ε/2) (by grind))).pick
  refine ⟨d/4,by grind,?_⟩
  intro x nx xe
  have t := distance_le base (p (σ i)) x
  have := q (p (σ i)) x (a _) nx (by grind)
  grind

def SquareClosed (F : R → Prop) :=
  ∀ x:R,F x → 0≤x → ∃ y:R,F y ∧ 0≤y ∧ y*y=x

include base in
theorem axis (sq : SquareClosed F) (x : Plane F) :
    ∃ t:R,F t ∧ 0≤t ∧ t*t=norm2 x.val := by
  have p : 0≤x.val.1^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have q : 0≤x.val.2^2 := Erdos188.OrderFacts.rule_sq_nonneg
  apply sq
  · rw [show norm2 x.val = x.val.1*x.val.1 + x.val.2*x.val.2 by unfold norm2;grind]
    exact base.add (base.mul x.property.1 x.property.1) (base.mul x.property.2 x.property.2)
  · unfold norm2;grind

theorem squared_gap {a d : R} (ap : 0≤a) (l : 1-d<a*a) (u : a*a<1+d) :
    (a-1)^2<d := by
  by_cases le : a≤1
  · have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left le ap
    grind
  · grind

theorem near_unit (sq : SquareClosed F) (h : Radial base φ) (g : Off base φ)
    {ε:R} (ep : 0<ε) :
    ∃ d : R, 0<d ∧ ∀ x : Plane F,1-d<norm2 x.val→norm2 x.val<1+d→
      ∀ u : Plane F,norm2 u.val=1→φ x<φ u+ε := by
  obtain ⟨d,dp,t⟩ := g _ ep
  obtain ⟨m,mp,md,ml⟩ := Repair.cutoff dp (show (0:R)<1 by grind)
  refine ⟨m,mp,?_⟩
  intro x a b u un
  have f₀ := base.nat 0
  have f₁ := base.nat 1
  rw [Erdos188.OrderFacts.rule_natCast_zero] at f₀
  rw [Erdos188.OrderFacts.rule_natCast_one] at f₁
  obtain ⟨r,fr,rp,k⟩ := axis base sq x
  let y : Plane F := ⟨(r,0),fr,f₀⟩
  let w : Plane F := ⟨(1,0),f₁,f₀⟩
  have ny : norm2 y.val = norm2 x.val := by dsimp [y,norm2] at *;grind
  have nw : norm2 w.val = 1 := by dsimp [w,norm2];grind
  have o : norm2 (origin base).val=0 := by dsimp [origin,norm2];grind
  have nony : y≠origin base := by intro h;rw [h,o] at ny;grind
  have nonw : w≠origin base := by intro h;rw [h,o] at nw;grind
  have near : norm2 (delta base w y).val<d := by
    have v := squared_gap (d:=d) rp (by grind) (by grind)
    dsimp [delta,w,y,norm2]
    grind
  rw [←h.radial y x ny,←h.radial w u (nw.trans un.symm)]
  exact (t w y nonw nony near).2
end SmoothOff

theorem regularity (base : Base F) (complete : Complete R)
    (code : Nat→Plane F) (onto : ∀ x,∃ n,code n=x)
    (sq : ∀ x:R,F x→0≤x→∃ y:R,F y∧0≤y∧y*y=x)
    (extreme : ∀ φ,Extreme (Radial base) φ →
      (∀ x,x≠origin base → φ x=0) ∨
      (∀ ε:R,0<ε → ∃ d:R,0<d ∧ ∀x y:Plane F,norm2 (delta base x y).val<d →
        φ x-ε ≤ φ y ∧ φ y ≤ φ x+ε)) : Regularity base := by
  intro φ h
  have u := SmoothOff.off_zero base (SmoothOff.space base complete code onto) extreme h
  obtain ⟨c,a⟩ := SmoothOff.at_origin base complete h u
  refine ⟨c,?_⟩
  intro ε ep
  obtain ⟨d,p,b⟩ := a _ ep
  obtain ⟨t,q,g⟩ := SmoothOff.near_unit base sq h u ep
  obtain ⟨s,z,r,k⟩ := Repair.cutoff p q
  exact ⟨s,z,fun x => ⟨fun ne l => b x ne (Std.lt_of_lt_of_le l r),
    fun l m => g x (by grind) (by grind)⟩⟩

end Erdos188.Radius

-- RadiusConstruct.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates Repair.Sample.Smooth Repair.Sample

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G I J : Type} {a b c s t ε : R}


namespace Construct
open CompactTests
inductive Term where
  | lit (n : Nat)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  | inv (a : Term)
  | root (a : Term)

def num : Term→Nat
  | .lit n => 6*n
  | .add a b => 6*pair (num a) (num b)+1
  | .sub a b => 6*pair (num a) (num b)+2
  | .mul a b => 6*pair (num a) (num b)+3
  | .inv a => 6*num a+4
  | .root a => 6*num a+5

theorem injective (x y : Term) (e : num x=num y) : x=y := by
  induction x generalizing y <;> cases y <;> simp only [num] at e <;> try omega
  · congr 1;omega
  · rename_i a b u v s t
    have j := pair_inj (show pair (num a) (num b)=pair (num s) (num t) by omega)
    rw [u s j.1,v t j.2]
  · rename_i a b u v s t
    have j := pair_inj (show pair (num a) (num b)=pair (num s) (num t) by omega)
    rw [u s j.1,v t j.2]
  · rename_i a b u v s t
    have j := pair_inj (show pair (num a) (num b)=pair (num s) (num t) by omega)
    rw [u s j.1,v t j.2]
  · rename_i a u b
    rw [u b (by omega)]
  · rename_i a u b
    rw [u b (by omega)]

open Classical in
noncomputable def val (S : Root R) : Term→R
  | .lit n => (n:R)
  | .add a b => val S a + val S b
  | .sub a b => val S a - val S b
  | .mul a b => val S a * val S b
  | .inv a => if val S a≠0 then (val S a)⁻¹ else 0
  | .root a => if 0<val S a then S.root (val S a) else 0

def field (S : Root R) (x : R) := ∃ e, val S e=x

variable (S : Root R)

omit [IsStrictOrderedRing R] in
theorem base : Base (field S) where
  nat n := ⟨.lit n,rfl⟩
  add := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨.add x y,rfl⟩
  sub := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨.sub x y,rfl⟩
  mul := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨.mul x y,rfl⟩
  inv := by
    rintro _ ⟨x,rfl⟩ n
    exact ⟨.inv x,by rw [val,ite_eq_left n]⟩

theorem roots : Orbit.Roots (field S) := by
  rintro _ ⟨x,rfl⟩ p
  by_cases q : 0<val S x
  · refine ⟨_,⟨.root x,rfl⟩,?_,?_⟩
    · rw [val,ite_eq_left q];exact Std.le_of_lt (S.positive _ q)
    · rw [val,ite_eq_left q,←Erdos188.OrderFacts.rule_pow_two];exact S.square _ q
  · exact ⟨0,Orbit.fzero (base S),Std.le_refl _,by grind⟩

omit [IsStrictOrderedRing R] in
theorem enumeration : ∃ code : Nat→Radius.Plane (field S),∀ x,∃ n,code n=x := by
  let P (n : Nat) (x : Radius.Plane (field S)) :=
    ∃ a b : Term, n=pair (num a) (num b) ∧ val S a=x.val.1 ∧ val S b=x.val.2
  have unique (n x y) (p : P n x) (q : P n y) : x=y := by
    obtain ⟨a,b,j,r,t⟩ := p
    obtain ⟨d,e,l,k,m⟩ := q
    obtain ⟨g,h⟩ := pair_inj (j.symm.trans l)
    rw [injective a d g] at r;rw [injective b e h] at t
    exact Subtype.ext (Prod.ext (r.symm.trans k) (t.symm.trans m))
  have pick (n) : ∃ x,∀ y,P n y→x=y := by
    by_cases q : ∃ x,P n x
    · obtain ⟨x,h⟩ := q;exact ⟨x,fun y=>unique n x y h⟩
    · exact ⟨origin (base S),fun y h=>False.elim (q ⟨y,h⟩)⟩
  refine ⟨fun n=>Classical.choose (pick n),?_⟩
  intro x
  obtain ⟨a,u⟩ := x.property.1
  obtain ⟨b,v⟩ := x.property.2
  exact ⟨_,Classical.choose_spec (pick (pair (num a) (num b))) x ⟨a,b,rfl,u,v⟩⟩


omit [IsStrictOrderedRing R] in
theorem induction_field (P : R→Prop) (Pnat : ∀ n:Nat,P (n:R))
    (Padd : ∀ {x y},P x→P y→P (x+y))
    (Psub : ∀ {x y},P x→P y→P (x-y))
    (Pmul : ∀ {x y},P x→P y→P (x*y))
    (Pinv : ∀ {x},P x→x≠0→P (x⁻¹))
    (Psq : ∀ {x y},P x→0<y→y*y=x→P y) : ∀ x,field S x→P x := by
  have z : P 0 := by simpa only [Erdos188.OrderFacts.rule_natCast_zero] using Pnat 0
  rintro _ ⟨t,rfl⟩
  induction t with
  | lit n => exact Pnat n
  | add _ _ a b => exact Padd a b
  | sub _ _ a b => exact Psub a b
  | mul _ _ a b => exact Pmul a b
  | inv t a =>
    by_cases q : val S t≠0
    · rw [val,ite_eq_left q];exact Pinv a q
    · rw [val,ite_eq_right q];exact z
  | root t a =>
    by_cases q : 0< val S t
    · rw [val,ite_eq_left q]
      exact Psq a (S.positive _ q) (by rw [← Erdos188.OrderFacts.rule_pow_two];exact S.square _ q)
    · rw [val,ite_eq_right q];exact z

end Construct


theorem construct (complete : Complete R) : ∃ F:R→Prop,
    Base F ∧ Orbit.Roots F ∧ ∃ code : Nat→Radius.Plane F,∀x,∃n,code n=x := by
  obtain ⟨S⟩ := root_exists complete
  exact ⟨Construct.field S,Construct.base S,Construct.roots S,Construct.enumeration S⟩

end Erdos188.Radius

-- RadiusEndgame.lean
namespace Erdos188
namespace Radius
open Mixed Mixed.Coordinates
variable {X Y R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {A B C : (X→R) → Prop} {u v w : X→R}
    {s : Nat→X→R} {r a b : R}
open Repair.Sample Repair.Sample.Smooth
variable {F : R→Prop} {G : Type}
namespace Orbit
variable {S : Base F} {φ ψ : Plane F→R} {x y z : Plane F} {u' v' : Turn F}

theorem invariant_turns (complete : Complete R) (S : Base F) :
    ∃ M:Mean (Turn F) R,Invariant S M := by
  let _ : Nonempty (Turn F) := ⟨unit S⟩
  apply amenable complete (mulT S)
  intro i j x
  rw [←mul_assoc,mul_comm S i j,mul_assoc]

theorem dichotomy (complete : Complete R) (sq : Roots F) (span : Span F)
    (h : Extreme (Radial S) φ) :
    (∀ x,x≠origin S→φ x=0) ∨ Continuous S φ := by
  by_cases g : Continuous S φ
  · exact .inr g
  left
  intro x ne
  apply Classical.byContradiction
  intro nz
  obtain ⟨M,p⟩ := invariant_turns complete S
  obtain ⟨j,η,ρ,hη,hρ,b⟩ := bump complete sq span h p ne nz
  obtain ⟨I,s,t⟩ := Erdos188.Radius.locale complete S ρ hρ
  have init : Thin S I φ := zero_mean h p t g
  have th := cascade_thin complete sq h.1 p init j
  have f : ofT (unit S)≠origin S := by
    intro eq
    have t := congrArg (fun z => z.val.1) eq
    dsimp [ofT,unit,origin] at t
    grind
  have z := th (ofT (unit S)) f
  change I.val (fun v => cascade S M φ j (rot S (unit S) v))=0 at z
  simp only [rot_one] at z
  have l := s η _ (show Bounded (cascade S M φ j) from ⟨1,bound (cascade_rad h.1 M j)⟩) b
  rw [z] at l
  grind

theorem of_span (S : Base F) (complete : Complete R) (sq : Roots F) (span : Span F)
    (count : ∃ code:Nat→Plane F,∀x,∃n,code n=x) :
    Regularity S := by
  obtain ⟨code,onto⟩ := count
  exact regularity S complete code onto sq (fun _ e => dichotomy complete sq span e)

theorem refute_span {P : Type} (chart : Prelim.Chart P R)
    (complete : Complete R) (S : Base F) (sq : Roots F) (span : Span F)
    (count : ∃ code:Nat→Plane F,∀x,∃n,code n=x) :
    ¬Prelim.FrozenAtEight chart :=
  Station.refute S chart complete (of_span S complete sq span count)

/-- Single remaining finite-algebra premise for the abstract target. -/
theorem refute_constructible {P : Type} (chart : Prelim.Chart P R)
    (complete : Complete R)
    (finite : ∀s : Root R, Span (Construct.field s)) : ¬Prelim.FrozenAtEight chart := by
  obtain ⟨s⟩ := root_exists complete
  exact refute_span chart complete (Construct.base s) (Construct.roots s) (finite s)
    (Construct.enumeration s)

end Orbit
end Radius
end Erdos188
