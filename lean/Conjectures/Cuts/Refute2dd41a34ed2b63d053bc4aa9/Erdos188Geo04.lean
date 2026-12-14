import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo03



/-!
Erdős 188: merged finite-chain-to-charge proof, split sources as indicated.
Purely algebraic, combinatorial and countable-selection part of the argument.
No assumption-free claim about the real plane is made by this file.
-/

-- FiniteChains.lean

/-!
Erdős 188: elementary finite affine chains over two elements.

This file proves the algebraic kernel of the finite carrier construction.
Its vertices are arbitrary; affine estimates and topology are separate.
The grading is the *length* of an ordered list, so length zero represents
the augmentation and length four represents a tetrahedron.
-/

namespace Erdos188

inductive Chain (V : Type) where
  | zero
  | gen (s : List V)
  | sum (c d : Chain V)

namespace Chain

variable {V W : Type}



/-- Pairing with an arbitrary Boolean cochain. -/
def eval (f : List V → Bool) : Chain V → Bool
  | .zero => false
  | .gen s => f s
  | .sum c d => eval f c ^^ eval f d

def Same (c d : Chain V) : Prop := ∀ f, eval f c = eval f d


theorem Same.refl (c : Chain V) : (Chain.Same (c) (c)) := fun _ => rfl

theorem Same.symm {c d : Chain V} (h : (Chain.Same (c) (d))) : (Chain.Same (d) (c)) :=
  fun f => (h f).symm

theorem Same.trans {c d e : Chain V} (h : (Chain.Same (c) (d))) (k : (Chain.Same (d) (e))) : (Chain.Same (c) (e)) :=
  fun f => (h f).trans (k f)

theorem Same.add {c d u w : Chain V} (h : (Chain.Same (c) (d))) (k : (Chain.Same (u) (w))) :
    (Chain.Same (((Chain.sum (c) (u)))) (((Chain.sum (d) (w))))) := by
  intro f
  simp only [eval, h f, k f]

theorem add_self (c : Chain V) : (Chain.Same (((Chain.sum (c) (c)))) (zero)) := by
  intro f
  simp [eval]

theorem add_zero (c : Chain V) : (Chain.Same (((Chain.sum (c) (zero)))) (c)) := by
  intro f
  simp [eval]

theorem cancel_pair {c d : Chain V} (h : (Chain.Same (c) (d))) : (Chain.Same (((Chain.sum (c) (d)))) (zero)) :=
  (h.add (.refl d)).trans (add_self d)

/-- Extension of a prescription on individual lists by linearity. -/
def lin (g : List V → Chain W) : Chain V → Chain W
  | .zero => zero
  | .gen s => g s
  | .sum c d => (Chain.sum (lin g c) (lin g d))

theorem eval_lin (f : List W → Bool) (g : List V → Chain W) (c : Chain V) :
    eval f (lin g c) = eval (fun s => eval f (g s)) c := by
  induction c with
  | zero | gen => rfl
  | sum c d ih ik => simp only [lin, eval, ih, ik]

theorem Same.lin_map {c d : Chain V} (h : (Chain.Same (c) (d))) (g : List V → Chain W) :
    (Chain.Same (lin g c) (lin g d)) := by
  intro f
  rw [eval_lin, eval_lin, h]

theorem lin_gen (c : Chain V) : lin gen c = c := by
  induction c with
  | zero | gen => rfl
  | sum c d ih ik => simp only [lin, ih, ik]

def cone (v : V) : Chain V → Chain V := lin (fun s => .gen (v :: s))

theorem Same.cone_map {c d : Chain V} (h : (Chain.Same (c) (d))) (v : V) :
    (Chain.Same (cone v c) (cone v d)) := h.lin_map _

def faces : List V → Chain V
  | [] => zero
  | v :: t => (Chain.sum (gen t) (cone v (faces t)))

def bd : Chain V → Chain V := lin faces

theorem Same.boundary {c d : Chain V} (h : (Chain.Same (c) (d))) : (Chain.Same (bd c) (bd d)) :=
  h.lin_map _

theorem bd_add (c d : Chain V) : bd ((Chain.sum (c) (d))) = (Chain.sum (bd c) (bd d)) := rfl

theorem bd_gen (s : List V) : bd (gen s) = faces s := rfl

theorem bd_cone (v : V) (c : Chain V) : (Chain.Same (bd (cone v c)) (((Chain.sum (c) (cone v (bd c)))))) := by
  induction c with
  | zero => intro f; simp [bd, cone, lin, eval]
  | gen s => exact Same.refl _
  | sum c d ih ik =>
    intro f
    change (eval f (bd (cone v c)) ^^ eval f (bd (cone v d))) =
      ((eval f c ^^ eval f d) ^^
        (eval f (cone v (bd c)) ^^ eval f (cone v (bd d))))
    rw [ih, ik]
    simp only [eval, Bool.xor_assoc]
    rw [Bool.xor_left_comm (eval f (cone v (bd c)))]

theorem cone_fill (v : V) {c : Chain V} (h : (Chain.Same (bd c) (zero))) : (Chain.Same (bd (cone v c)) (c)) :=
  (bd_cone v c).trans (((Same.refl c).add (h.cone_map v)).trans (add_zero c))

theorem bd_faces (s : List V) : (Chain.Same (bd (faces s)) (zero)) := by
  induction s with
  | nil => exact Same.refl _
  | cons v t ih =>
    rw [faces, bd_add, bd_gen]
    exact cancel_pair (cone_fill v ih).symm

theorem bd_bd (c : Chain V) : (Chain.Same (bd (bd c)) (zero)) := by
  induction c with
  | zero => exact Same.refl _
  | gen s => exact bd_faces s
  | sum c d ih ik =>
    rw [bd_add, bd_add]
    exact (ih.add ik).trans (add_zero zero)

/-- The chosen center of a nonempty list can be its affine barycenter.
The index is the grading. No consistency assumptions between centers are needed. -/
def sdOne (center : List V → V) : Nat → List V → Chain V
  | 0, s => gen s
  | n+1, s => cone (center s) (lin (sdOne center n) (faces s))

def sd (center : List V → V) (n : Nat) := lin (sdOne center n)

theorem sd_zero (center : List V → V) (c : Chain V) : sd center 0 c = c :=
  lin_gen c

theorem sd_one_succ (center : List V → V) (n : Nat) (s : List V) :
    sd center (n+1) (gen s) = cone (center s) (sd center n (faces s)) := by
  unfold sd
  rw [lin, sdOne]

theorem bd_sd (center : List V → V) (n : Nat) (c : Chain V) :
    (Chain.Same (bd (sd center (n+1) c)) (sd center n (bd c))) := by
  induction n generalizing c with
  | zero =>
    induction c with
    | zero => exact Same.refl _
    | gen s =>
      rw [sd_one_succ, sd_zero, sd_zero, bd_gen]
      exact cone_fill _ (bd_faces s)
    | sum c d ih ik => exact ih.add ik
  | succ n prior =>
    induction c with
    | zero => exact Same.refl _
    | gen s =>
      rw [sd_one_succ, bd_gen]
      apply cone_fill
      exact (prior (faces s)).trans ((bd_faces s).lin_map _)
    | sum c d ih ik => exact ih.add ik


/-- Syntactic containment is deliberately stronger than containment after
mod-two cancellation. Filtering below reconciles the two notions. -/
def All (P : List V → Prop) : Chain V → Prop
  | .zero => True
  | .gen s => P s
  | .sum c d => All P c ∧ All P d

theorem All.imp {P Q : List V → Prop} {c : Chain V} (h : All P c)
    (k : ∀ s, P s → Q s) : All Q c := by
  induction c with
  | zero => trivial
  | gen s => exact k s h
  | sum c d ih ik => exact ⟨ih h.1, ik h.2⟩

theorem All.linear {P : List V → Prop} {Q : List W → Prop} {c : Chain V}
    (h : All P c) {g : List V → Chain W} (k : ∀ s, P s → All Q (g s)) :
    All Q (lin g c) := by
  induction c with
  | zero => trivial
  | gen s => exact k s h
  | sum c d ih ik => exact ⟨ih h.1, ik h.2⟩

theorem All.cone {P Q : List V → Prop} {c : Chain V} (h : All P c)
    (v : V) (k : ∀ s, P s → Q (v :: s)) : All Q (Chain.cone v c) :=
  h.linear (fun s hs => k s hs)

theorem All.annihilate {P : List V → Prop} {c : Chain V} (h : All P c)
    (f : List V → Bool) (k : ∀ s, P s → f s = false) : eval f c = false := by
  induction c with
  | zero => rfl
  | gen s => exact k s h
  | sum c d ih ik =>
    rw [eval, ih h.1, ik h.2]
    rfl

theorem face_control (s : List V) :
    All (fun t => t.Sublist s ∧ s.length = t.length + 1) (faces s) := by
  induction s with
  | nil => trivial
  | cons v s ih =>
    rw [faces, All]
    refine ⟨⟨List.Sublist.cons v (List.Sublist.refl _), rfl⟩, ?_⟩
    apply ih.cone
    intro t ht
    exact ⟨List.Sublist.cons_cons v ht.1, congrArg Nat.succ ht.2⟩

def Layer (n : Nat) : Chain V → Prop := All fun s => s.length = n

theorem Layer.boundary {n : Nat} {c : Chain V} (h : Layer (n+1) c) :
    Layer n (bd c) := by
  apply All.linear h
  intro s hs
  apply (face_control s).imp
  intro t ht
  exact Nat.succ.inj (ht.2.symm.trans hs)

theorem Layer.prepend {n : Nat} {c : Chain V} (h : Layer n c) (v : V) :
    Layer (n+1) (cone v c) := by
  apply All.cone h
  intro s hs
  exact congrArg Nat.succ hs

/-- Each subdivided simplex is a complete flag of its original simplex. -/
inductive Flag (center : List V → V) : List V → List V → Prop where
  | nil : Flag center [] []
  | step {s t u : List V} (sub : t.Sublist s) (len : s.length = t.length + 1)
      (tail : Flag center t u) : Flag center s (center s :: u)

theorem sd_flag (center : List V → V) (s : List V) (n : Nat) (hs : s.length = n) :
    All (Flag center s) (sd center n (gen s)) := by
  induction n generalizing s with
  | zero =>
    rw [sd_zero]
    cases s with
    | nil => exact Flag.nil
    | cons => simp at hs
  | succ n ih =>
    rw [sd_one_succ]
    refine All.cone (P := fun u => Flag center s (center s :: u)) ?_ _ (fun _ h => h)
    apply (face_control s).linear
    intro t ht
    have h := ih t (Nat.succ.inj (ht.2.symm.trans hs))
    apply h.imp
    intro u hu
    exact Flag.step ht.1 ht.2 hu

theorem Flag.length {b : List V → V} {s t : List V} (h : Flag b s t) :
    t.length = s.length := by
  induction h with
  | nil => rfl
  | step sub len tail ih => rw [List.length_cons, ih, len]

theorem Flag.vertex {b : List V → V} {s t : List V} (h : Flag b s t)
    {x : V} (hx : x ∈ t) : ∃ u, u.Sublist s ∧ u ≠ [] ∧ x = b u := by
  induction h with
  | nil => cases hx
  | @step s t u sub len tail ih =>
    rcases List.mem_cons.mp hx with k | k
    · exact ⟨s, List.Sublist.refl _, by intro e; simp [e] at len, k⟩
    · obtain ⟨r,hr,hn,he⟩ := ih k
      exact ⟨r, hr.trans sub, hn, he⟩

/-- A geometric bound on a center and a subcenter bounds every new edge.
The relation can for instance be distance at most 3/4 the old diameter. -/
theorem Flag.edge {b : List V → V} {s t : List V} (h : Flag b s t)
    (R : V → V → Prop) (sym : ∀ x y, R x y → R y x)
    (nested : ∀ u v, u.Sublist v → v.Sublist s → u ≠ [] → R (b u) (b v))
    {x y : V} (hx : x ∈ t) (hy : y ∈ t) : R x y := by
  induction h with
  | nil => cases hx
  | @step s t u sub len tail ih =>
    rcases List.mem_cons.mp hx with ex | ex <;> rcases List.mem_cons.mp hy with ey | ey
    · rw [ex, ey]
      exact nested s s (List.Sublist.refl _) (List.Sublist.refl _)
        (by intro e; simp [e] at len)
    · obtain ⟨r,hr,hn,he⟩ := tail.vertex ey
      rw [ex, he]
      exact sym _ _ (nested r s (hr.trans sub) (List.Sublist.refl _) hn)
    · obtain ⟨r,hr,hn,he⟩ := tail.vertex ex
      rw [ey, he]
      exact nested r s (hr.trans sub) (List.Sublist.refl _) hn
    · exact ih (fun a d ha hd => nested a d ha (hd.trans sub)) ex ey

theorem Layer.subdivide {n : Nat} {c : Chain V} (h : Layer n c)
    (center : List V → V) : Layer n (sd center n c) := by
  apply All.linear h
  intro s hs
  exact (sd_flag center s n hs).imp fun _ h' => h'.length.trans hs


theorem All.both {P Q : List V → Prop} {c : Chain V}
    (h : All P c) (k : All Q c) : All (fun s => P s ∧ Q s) c := by
  induction c with
  | zero => trivial
  | gen s => exact ⟨h,k⟩
  | sum c d ih ik => exact ⟨ih h.1 k.1, ik h.2 k.2⟩

theorem All.split {P Q : List V → Prop} {c : Chain V}
    (h : All (fun s => P s ∨ Q s) c) :
    ∃ u w : Chain V, All P u ∧ All Q w ∧ (Chain.Same (((Chain.sum (u) (w)))) (c)) := by
  induction c with
  | zero => exact ⟨zero, zero, trivial, trivial, add_zero _⟩
  | gen s =>
    rcases h with hp | hq
    · exact ⟨gen s, zero, hp, trivial, add_zero _⟩
    · refine ⟨zero, gen s, trivial, hq, ?_⟩
      intro f
      simp [eval]
  | sum c d ih ik =>
    obtain ⟨a,b,ha,hb,hab⟩ := ih h.1
    obtain ⟨r,t,hr,ht,hrt⟩ := ik h.2
    refine ⟨(Chain.sum (a) (r)),(Chain.sum (b) (t)),⟨ha,hr⟩,⟨hb,ht⟩,?_⟩
    intro f
    rw [show eval f ((Chain.sum (c) (d))) = (eval f c ^^ eval f d) from rfl, ← hab f, ← hrt f]
    simp only [eval, Bool.xor_assoc]
    rw [Bool.xor_left_comm (eval f r)]

def gate (Q : List V → Prop) [DecidablePred Q] (s : List V) : Chain V :=
  if Q s then gen s else zero

theorem All.gate_id {Q : List V → Prop} [DecidablePred Q] {c : Chain V}
    (h : All Q c) : lin (gate Q) c = c := by
  induction c with
  | zero => rfl
  | gen s => exact ite_eq_left h
  | sum c d ih ik => rw [lin, ih h.1, ik h.2]

/-- A chain possessing two presentations has a presentation with both
support constraints. This avoids identifying syntactic support with the
set surviving cancellations. -/
theorem Same.inter {P Q : List V → Prop} {c d : Chain V} (e : (Chain.Same (c) (d)))
    (hc : All P c) (hd : All Q d) :
    ∃ u, All (fun s => P s ∧ Q s) u ∧ (Chain.Same (u) (c)) := by
  classical
  refine ⟨lin (gate Q) c, ?_, ?_⟩
  · apply hc.linear
    intro s hs
    by_cases h : Q s
    · rw [gate, ite_eq_left h]
      exact ⟨hs,h⟩
    · rw [gate, ite_eq_right h]
      trivial
  · have q := e.lin_map (gate Q)
    rw [hd.gate_id] at q
    exact q.trans e.symm

private theorem square {a b r t : Bool} (h : (a ^^ b) = (r ^^ t)) :
    (r ^^ a) = (t ^^ b) := by
  cases a <;> cases b <;> cases r <;> cases t <;> simp_all

/-- Algebraic step in the minimal-obstacle lemma. The predicates can include
the desired list length, as well as the requirement to miss a compact set. -/
theorem patch {P Q : List V → Prop} {u w z : Chain V}
    (hu : All P u) (hw : All Q w)
    (hz : All (fun s => All P (faces s) ∨ All Q (faces s)) z)
    (e : (Chain.Same (bd z) (((Chain.sum (u) (w)))))) :
    ∃ t, All (fun s => P s ∧ Q s) t ∧ (Chain.Same (bd t) (bd u)) := by
  obtain ⟨a,b,ha,hb,h⟩ := All.split hz
  have h' : (Chain.Same (((Chain.sum (bd a) (bd b)))) (((Chain.sum (u) (w))))) := h.boundary.trans e
  have eq : (Chain.Same (((Chain.sum (u) (bd a)))) (((Chain.sum (w) (bd b))))) := by
    intro f
    exact square (h' f)
  have pa : All P (bd a) := ha.linear (fun _ k => k)
  have qb : All Q (bd b) := hb.linear (fun _ k => k)
  obtain ⟨t,ht,et⟩ := eq.inter
    (show All P ((Chain.sum (u) (bd a))) from ⟨hu,pa⟩)
    (show All Q ((Chain.sum (w) (bd b))) from ⟨hw,qb⟩)
  refine ⟨t,ht,et.boundary.trans ?_⟩
  rw [bd_add]
  exact ((Same.refl _).add (bd_bd a)).trans (add_zero _)

/-- Repeated subdivisions, graded by list length. -/
def refineN (b : List V → V) (k : Nat) : Nat → Chain V → Chain V
  | 0, c => c
  | n+1, c => sd b k (refineN b k n c)

theorem Same.refine_map {c d : Chain V} (h : (Chain.Same (c) (d))) (b : List V → V) (k n : Nat) :
    (Chain.Same (refineN b k n c) (refineN b k n d)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.lin_map _

theorem Layer.refine {k : Nat} {c : Chain V} (h : Layer k c)
    (b : List V → V) (n : Nat) : Layer k (refineN b k n c) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.subdivide b

theorem bd_refine (b : List V → V) (k n : Nat) (c : Chain V) :
    (Chain.Same (bd (refineN b (k+1) n c)) (refineN b k n (bd c))) := by
  induction n with
  | zero => exact Same.refl _
  | succ n ih =>
    rw [refineN, refineN]
    exact (bd_sd b k _).trans (ih.lin_map _)

theorem refine_add (b : List V → V) (k n : Nat) (c d : Chain V) :
    refineN b k n ((Chain.sum (c) (d))) = (Chain.sum (refineN b k n c) (refineN b k n d)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [refineN, refineN, refineN, ih]
    rfl

theorem refine_plus (b : List V → V) (k n m : Nat) (c : Chain V) :
    refineN b k (n+m) c = refineN b k m (refineN b k n c) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, refineN, ih]; rfl

theorem matching_boundary {c u w : Chain V} (hu : (Chain.Same (bd u) (c))) (hw : (Chain.Same (bd w) (c)))
    (v : V) : (Chain.Same (bd (cone v ((Chain.sum (u) (w))))) (((Chain.sum (u) (w))))) :=
  cone_fill _ (cancel_pair (hu.trans hw.symm))


theorem refine_zero (b : List V → V) (k n : Nat) :
    refineN b k n (zero : Chain V) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [refineN, ih]; rfl

/-- Existence of a filling after some number of barycentric subdivisions.
The predicate P can package ambient containment, avoidance, and length. -/
def Fills (b : List V → V) (k : Nat) (c : Chain V) (P : List V → Prop) : Prop :=
  ∃ n u, All P u ∧ (Chain.Same (bd u) (refineN b k n c))

/-- Geometric subdivision only needs to preserve each separate avoidance
constraint and to separate two disjoint compact obstructions at some level. -/
theorem merge_fillings (b : List V → V) (k : Nat) (c : Chain V)
    {P Q : List V → Prop}
    (stableP : ∀ u, All P u → ∀ n, All P (refineN b (k+1) n u))
    (stableQ : ∀ u, All Q u → ∀ n, All Q (refineN b (k+1) n u))
    (separate : ∀ u w, All P u → All Q w →
      ∃ (p : V) (m : Nat), All (fun s => All P (faces s) ∨ All Q (faces s))
        (refineN b (k+2) m (cone p ((Chain.sum (u) (w))))))
    (hp : Fills b k c P) (hq : Fills b k c Q) :
    Fills b k c (fun s => P s ∧ Q s) := by
  obtain ⟨i,u,hu,eu⟩ := hp
  obtain ⟨j,w,hw,ew⟩ := hq
  let a := refineN b (k+1) j u
  let d := refineN b (k+1) i w
  have ha : All P a := stableP u hu j
  have hd : All Q d := stableQ w hw i
  have ea : (Chain.Same (bd a) (refineN b k (i+j) c)) := by
    rw [refine_plus]
    exact (bd_refine b k j u).trans (eu.refine_map b k j)
  have ed : (Chain.Same (bd d) (refineN b k (i+j) c)) := by
    rw [Nat.add_comm i j, refine_plus]
    exact (bd_refine b k i w).trans (ew.refine_map b k i)
  obtain ⟨p,m,hm⟩ := separate a d ha hd
  have ez := (bd_refine b (k+1) m (cone p ((Chain.sum (a) (d))))).trans
    ((matching_boundary ea ed p).refine_map b (k+1) m)
  rw [refine_add] at ez
  obtain ⟨t,ht,et⟩ := patch (stableP a ha m) (stableQ d hd m) hm ez
  refine ⟨i+j+m,t,ht,?_⟩
  rw [refine_plus]
  exact et.trans ((bd_refine b k m a).trans (ea.refine_map b k m))

/-- Boundary compatibility is only assumed on the lists actually used,
recursively down to their faces. A transfer need not be defined correctly
on unrelated simplices. -/
def Compatible (f g : Nat → List V → Chain W) : Nat → List V → Prop
  | 0, s => (Chain.Same (f 0 s) (g 0 s))
  | k+1, s =>
      ((Chain.Same (bd (f (k+1) s)) (lin (f k) (faces s)))) ∧
      ((Chain.Same (bd (g (k+1) s)) (lin (g k) (faces s)))) ∧
      All (Compatible f g k) (faces s)

def hom (p : List V → W) (f g : Nat → List V → Chain W) :
    Nat → List V → Chain W
  | 0, _ => zero
  | k+1, s => cone (p s) ((Chain.sum (((Chain.sum (f (k+1) s) (g (k+1) s)))) (lin (hom p f g k) (faces s))))

private theorem xor_swap (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  simp only [Bool.xor_assoc]
  rw [Bool.xor_left_comm b]

/-- The affine chain homotopy construction, including transfers on subchains. -/
theorem hom_bd (p : List V → W) (f g : Nat → List V → Chain W) (k : Nat)
    (c : Chain V) (h : All (Compatible f g k) c) :
    (Chain.Same (bd (lin (hom p f g k) c)) (((Chain.sum (((Chain.sum (lin (f k) c) (lin (g k) c)))) (lin (hom p f g (k-1)) (bd c)))))) := by
  induction k generalizing c with
  | zero =>
    have hz (u : Chain V) : (Chain.Same (lin (hom p f g 0) u) (zero)) := by
      induction u with
      | zero | gen => exact Same.refl _
      | sum a b ha hb => exact (ha.add hb).trans (add_zero zero)
    have hc : (Chain.Same (lin (f 0) c) (lin (g 0) c)) := by
      induction c with
      | zero => exact Same.refl _
      | gen s => exact h
      | sum a b ha hb => exact (ha h.1).add (hb h.2)
    exact (hz c).boundary.trans (((cancel_pair hc).add (hz (bd c))).trans
      (add_zero zero)).symm
  | succ k ih =>
    induction c with
    | zero =>
      intro t
      simp [bd, lin, eval]
    | gen s =>
      rw [All, Compatible] at h
      have ht := ih (faces s) h.2.2
      have elim : (Chain.Same (lin (hom p f g (k-1)) (bd (faces s))) (zero)) :=
        (bd_faces s).lin_map _
      have e := ht.trans (((Same.refl _).add elim).trans (add_zero _))
      rw [lin, hom, lin, lin, bd_gen, Nat.succ_sub_one]
      apply cone_fill
      rw [bd_add, bd_add]
      exact cancel_pair ((h.1.add h.2.1).trans e.symm)
    | sum a b ha hb =>
      have he := (ha h.1).add (hb h.2)
      apply he.trans
      intro t
      rw [bd_add]
      simp only [lin, eval]
      rw [xor_swap (eval t (lin (f (k+1)) a) ^^ eval t (lin (g (k+1)) a)),
        xor_swap (eval t (lin (f (k+1)) a))]

theorem hom_on_cycle (p : List V → W) (f g : Nat → List V → Chain W) (k : Nat)
    (c : Chain V) (h : All (Compatible f g k) c) (hc : (Chain.Same (bd c) (zero))) :
    (Chain.Same (bd (lin (hom p f g k) c)) (((Chain.sum (lin (f k) c) (lin (g k) c))))) :=
  (hom_bd p f g k c h).trans
    (((Same.refl _).add (hc.lin_map (hom p f g (k-1)))).trans (add_zero _))


theorem eval_cone (v : V) (c : Chain V) (f : List V → Bool) :
    eval f (cone v c) = eval (fun s => f (v :: s)) c := eval_lin _ _ _

theorem eval_faces (c : Chain V) (f : List V → Bool) :
    eval f (bd c) = eval (fun s => eval f (faces s)) c := eval_lin _ _ _

/-- The geometric fact needed about five vertices is precisely zero or two
deletions containing the test point. The proof of this implication uses
only Boolean arithmetic verified by kernel reduction. -/
theorem deletion_parity (a b c d e : V) (f : List V → Bool)
    (h : let n := (f [b,c,d,e]).toNat + (f [a,c,d,e]).toNat +
      (f [a,b,d,e]).toNat + (f [a,b,c,e]).toNat + (f [a,b,c,d]).toNat
         n = 0 ∨ n = 2) :
    eval f (faces [a,b,c,d,e]) = false := by
  have k : ∀ x y z p q : Bool,
      (x.toNat + y.toNat + z.toNat + p.toNat + q.toNat = 0 ∨
       x.toNat + y.toNat + z.toNat + p.toNat + q.toNat = 2) →
      (x ^^ (y ^^ (z ^^ (p ^^ q)))) = false := by decide
  simp only [faces, eval, eval_cone, Bool.xor_false]
  exact k _ _ _ _ _ h

/-- Finite, not global, cocycle condition. Genericity is required only for
the finitely many lists of the chosen cone. -/
theorem parity_on_cycle (v : V) (f : List V → Bool) (c : Chain V)
    (hc : (Chain.Same (bd c) (zero)))
    (hf : All (fun s => eval f (faces (v :: s)) = false) c) :
    eval f c = false := by
  rw [← cone_fill v hc f, eval_faces, eval_cone]
  exact hf.annihilate _ (fun _ h => h)

/-- Glue the transferred boundary, the two homotopies and the original
tetrahedron. If the outer and vertical fillings miss the chosen point,
the original tetrahedron cannot contain it. -/
theorem top_nonvanishing (v : V) (f : List V → Bool)
    (D d X Y Z F : Chain V)
    (hX : (Chain.Same (bd X) (((Chain.sum (bd D) (bd d))))))
    (hY : (Chain.Same (bd Y) (((Chain.sum (bd d) (F))))))
    (hZ : (Chain.Same (bd Z) (F)))
    (generic : All (fun s => eval f (faces (v :: s)) = false) ((Chain.sum (((Chain.sum (((Chain.sum (D) (X)))) (Y)))) (Z))))
    (x : eval f X = false) (y : eval f Y = false) (z : eval f Z = false) :
    eval f D = false := by
  have hc : (Chain.Same (bd ((Chain.sum (((Chain.sum (((Chain.sum (D) (X)))) (Y)))) (Z)))) (zero)) := by
    intro t
    simp only [bd_add, eval, hX t, hY t, hZ t]
    cases eval t (bd D) <;> cases eval t (bd d) <;> cases eval t F <;> rfl
  have q := parity_on_cycle v f _ hc generic
  simpa only [eval, x, y, z, Bool.xor_false] using q

/-- An explicit finite Boolean audit of the possible two-cycles of the
eight-label carrier. All entries encode coefficients of the listed facets
of the independence complex. -/
structure Facets where
  e024 : Bool
  e026 : Bool
  e046 : Bool
  e246 : Bool
  o135 : Bool
  o137 : Bool
  o157 : Bool
  o357 : Bool
  m025 : Bool
  m035 : Bool
  m036 : Bool
  m136 : Bool
  m146 : Bool
  m147 : Bool
  m247 : Bool
  m257 : Bool

def Facets.Closed (r : Facets) : Prop :=
  (r.e024 ^^ r.e026 ^^ r.m025) = false ∧
  (r.m035 ^^ r.m036) = false ∧
  (r.e024 ^^ r.e046) = false ∧
  (r.m025 ^^ r.m035) = false ∧
  (r.e026 ^^ r.e046 ^^ r.m036) = false ∧
  (r.o135 ^^ r.o137 ^^ r.m136) = false ∧
  (r.m146 ^^ r.m147) = false ∧
  (r.o135 ^^ r.o157) = false ∧
  (r.m136 ^^ r.m146) = false ∧
  (r.o137 ^^ r.o157 ^^ r.m147) = false ∧
  (r.e024 ^^ r.e246 ^^ r.m247) = false ∧
  (r.m025 ^^ r.m257) = false ∧
  (r.e026 ^^ r.e246) = false ∧
  (r.m247 ^^ r.m257) = false ∧
  (r.o135 ^^ r.o357 ^^ r.m035) = false ∧
  (r.m036 ^^ r.m136) = false ∧
  (r.o137 ^^ r.o357) = false ∧
  (r.e046 ^^ r.e246 ^^ r.m146) = false ∧
  (r.m147 ^^ r.m247) = false ∧
  (r.o157 ^^ r.o357 ^^ r.m257) = false

private theorem xor0 {x y : Bool} (h : (x ^^ y) = false) : x = y := by
  cases x <;> cases y <;> simp_all

theorem Facets.closed_normal_form (r : Facets) (h : r.Closed) :
    r.m025 = r.m035 ∧ r.m025 = r.m036 ∧ r.m025 = r.m136 ∧
    r.m025 = r.m146 ∧ r.m025 = r.m147 ∧ r.m025 = r.m247 ∧
    r.m025 = r.m257 ∧ r.e024 = r.e046 ∧ r.e026 = r.e246 ∧
    r.o135 = r.o157 ∧ r.o137 = r.o357 ∧
    (r.e024 ^^ r.e026) = r.m025 ∧ (r.o135 ^^ r.o137) = r.m025 := by
  rcases h with ⟨a,b,c,d,_,g,i,j,k,_,_,l,m,n,_,p,q,_,_,_⟩
  have e1 := xor0 d
  have e2 := e1.trans (xor0 b)
  have e3 := e2.trans (xor0 p)
  have e4 := e3.trans (xor0 k)
  have e5 := e4.trans (xor0 i)
  have e7 := xor0 l
  exact ⟨e1,e2,e3,e4,e5,e7.trans (xor0 n).symm,e7,xor0 c,xor0 m,
    xor0 j,xor0 q,xor0 a,(xor0 g).trans e3.symm⟩

end Chain
end Erdos188

-- FiniteCharge.lean

/-!
Erdős 188, Sections 4.3–4.5: countable diagonal selection of mod-two
coefficient charges, preservation of local equations, and conditioning.

All selection is on natural numbers. A test can be an admissible
compact-open set together with a coordinate of a triangle chain. Nothing
requires a finitely additive charge to be a finite signed measure.
-/

namespace Erdos188
namespace Charge

def Cofinal (p : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ p m

def Eventually (p : Nat → Prop) : Prop := ∃ n, ∀ m, n ≤ m → p m

theorem Eventually.and {p q : Nat → Prop} (hp : Eventually p) (hq : Eventually q) :
    Eventually (fun n => p n ∧ q n) := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  exact ⟨max i j,fun k hk => ⟨hi k (Nat.le_trans (Nat.le_max_left _ _) hk),
    hj k (Nat.le_trans (Nat.le_max_right _ _) hk)⟩⟩

theorem Eventually.imp {p q : Nat → Prop} (hp : Eventually p) (f : ∀ n, p n → q n) :
    Eventually q := by
  obtain ⟨i,hi⟩ := hp
  exact ⟨i,fun k hk => f _ (hi k hk)⟩

theorem Eventually.some {p : Nat → Prop} (h : Eventually p) : ∃ n, p n := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn n (Nat.le_refl _)⟩

theorem Eventually.finite {α : Type} (l : List α) (p : α → Nat → Prop)
    (h : ∀ a, Eventually (p a)) :
    Eventually (fun n => ∀ a ∈ l, p a n) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    apply ((h a).and ih).imp
    intro n hn x hx
    rcases List.mem_cons.mp hx with he | ht
    · exact he ▸ hn.1
    · exact hn.2 x ht

theorem Cofinal.half {p : Nat → Prop} (hp : Cofinal p) (f : Nat → Bool) :
    ∃ v : Bool, Cofinal (fun n => p n ∧ f n = v) := by
  by_cases h : Cofinal (fun n => p n ∧ f n = true)
  · exact ⟨true,h⟩
  refine ⟨false,?_⟩
  unfold Cofinal at h
  obtain ⟨N,hN⟩ := Classical.not_forall.mp h
  intro n
  obtain ⟨m,hm,hp'⟩ := hp (max N n)
  refine ⟨m,Nat.le_trans (Nat.le_max_right _ _) hm,hp',?_⟩
  cases hfm : f m with
  | false => rfl
  | true => exact False.elim (hN ⟨m,Nat.le_trans (Nat.le_max_left _ _) hm,hp',hfm⟩)

structure Pool where
  good : Nat → Prop
  unbounded : Cofinal good

noncomputable def Pool.pick (s : Pool) (f : Nat → Bool) : Bool :=
  Classical.choose (s.unbounded.half f)

noncomputable def Pool.next (s : Pool) (f : Nat → Bool) : Pool :=
  ⟨fun n => s.good n ∧ f n = s.pick f,
    Classical.choose_spec (s.unbounded.half f)⟩

variable {T : Type}

noncomputable def pools (row : T → Nat → Bool) (code : Nat → T) : Nat → Pool
  | 0 => ⟨fun _ => True,fun n => ⟨n,Nat.le_refl n,trivial⟩⟩
  | i+1 => (pools row code i).next (row (code i))

theorem pools_nested (r : T → Nat → Bool) (c : Nat → T) {i j n : Nat} (h : i ≤ j)
    (x : (pools r c j).good n) : (pools r c i).good n := by
  induction h with
  | refl => exact x
  | @step j h ih =>
    rw [pools] at x
    exact ih x.1

structure Diagonal (row : T → Nat → Bool) where
  sample : Nat → Nat
  later : ∀ n, n ≤ sample n
  value : T → Bool
  stable : ∀ t, Eventually (fun n => row t (sample n) = value t)

theorem diagonal (row : T → Nat → Bool) (code : Nat → T)
    (onto : ∀ t, ∃ i, code i = t) : Nonempty (Diagonal row) := by
  let idx (t : T) := Classical.choose (onto t)
  let pick (k : Nat) := Classical.choose ((pools row code k).unbounded k)
  have hp (k : Nat) : k ≤ pick k ∧ (pools row code k).good (pick k) :=
    Classical.choose_spec ((pools row code k).unbounded k)
  refine ⟨⟨pick,fun k => (hp k).1,fun t => (pools row code (idx t)).pick
    (row (code (idx t))),?_⟩⟩
  intro t
  refine ⟨idx t + 1,?_⟩
  intro n hn
  have h := pools_nested row code hn (hp n).2
  rw [pools] at h
  have ht : code (idx t) = t := Classical.choose_spec (onto t)
  change row t (pick n) = _
  exact (congrArg (fun u => row u (pick n)) ht.symm).trans h.2


/-- A constraint is local if it refers only to a fixed finite list of
tests. The family of constraints itself need not be countable. -/
def Local (p : (T → Bool) → Prop) : Prop :=
  ∃ l : List T, ∀ x y : T → Bool, (∀ t ∈ l, x t = y t) → p x → p y

theorem Diagonal.transfer {r : T → Nat → Bool} (d : Diagonal r)
    {p : (T → Bool) → Prop} (loc : Local p)
    (h : Eventually (fun n => p (fun t => r t n))) : p d.value := by
  obtain ⟨l,hl⟩ := loc
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := Eventually.finite l (fun t k => r t (d.sample k) = d.value t)
    d.stable
  let k := max N M
  exact hl _ _ (hM k (Nat.le_max_right _ _))
    (hN _ (Nat.le_trans (Nat.le_max_left _ _) (d.later k)))

/-- Noncancellation on a fixed finite family survives extraction even
when the test on which it is witnessed varies with the mesh. -/
theorem Diagonal.nonzero {r : T → Nat → Bool} (d : Diagonal r) (l : List T)
    (h : Eventually (fun n => ∃ t ∈ l, r t n = true)) :
    ∃ t ∈ l, d.value t = true := by
  refine d.transfer (p := fun x => ∃ t ∈ l, x t = true) ?_ h
  refine ⟨l,?_⟩
  intro x y e hx
  obtain ⟨t,ht,hxt⟩ := hx
  exact ⟨t,ht,(e _ ht).symm.trans hxt⟩

theorem Diagonal.prescribed {r : T → Nat → Bool} (d : Diagonal r)
    {t : T} {b : Bool} (h : Eventually (fun n => r t n = b)) :
    d.value t = b := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := d.stable t
  let k := max N M
  exact (hM k (Nat.le_max_right _ _)).symm.trans
    (hN _ (Nat.le_trans (Nat.le_max_left _ _) (d.later k)))

theorem Diagonal.additive {r : T → Nat → Bool} (d : Diagonal r)
    {a b c : T} (h : Eventually (fun n => r c n = (r a n ^^ r b n))) :
    d.value c = (d.value a ^^ d.value b) := by
  refine d.transfer (p := fun x => x c = (x a ^^ x b)) ?_ h
  refine ⟨[a,b,c],?_⟩
  intro x y he hx
  rw [← he a (by simp), ← he b (by simp), ← he c (by simp)]
  exact hx

/-- Abstract version of the limit used in §4.3. 'cut' can encode every
compact open subset of any three-label carrier, 'add' disjoint unions
of scalar tests. 'laws' encodes the finite incidence and support equations
at each compact-open set. -/
theorem finite_charge_limit {D : Type}
    (code : Nat → T) (onto : ∀ t, ∃ i, code i = t)
    (r : T → Nat → Bool) (l : List T)
    (add : T → T → T → Prop) (cut : T → Prop) (laws : D → (T → Bool) → Prop)
    (localLaws : ∀ d, Local (laws d))
    (ha : ∀ a b c, add a b c → Eventually (fun n => r c n = (r a n ^^ r b n)))
    (hc : ∀ t, cut t → Eventually (fun n => r t n = false))
    (hl : ∀ i, Eventually (fun n => laws i (fun t => r t n)))
    (hn : Eventually (fun n => ∃ t ∈ l, r t n = true)) :
    ∃ μ : T → Bool, (∃ t ∈ l, μ t = true) ∧
      (∀ a b c, add a b c → μ c = (μ a ^^ μ b)) ∧
      (∀ t, cut t → μ t = false) ∧
      (∀ i, laws i μ) := by
  obtain ⟨d⟩ := diagonal r code onto
  exact ⟨d.value,d.nonzero l hn,fun a b c h => d.additive (ha a b c h),
    fun t h => d.prescribed (hc t h),fun i => d.transfer (localLaws i) (hl i)⟩


/-- A compact-open test system on a closed support X. The tests may be
encoded by an abstract countable type; injectivity of the coding is not
needed. Each bit can represent a compact clopen component separator at
one of the retained physical positions. -/
structure Scheme (T X : Type) where
  mem : T → X → Prop
  bit : Nat → X → Bool
  split : Nat → Bool → T → T
  split_spec : ∀ i b t x, mem (split i b t) x ↔ mem t x ∧ bit i x = b

namespace Scheme

variable {X : Type} (s : Scheme T X)

def Join (a b c : T) : Prop :=
  (∀ x, s.mem c x ↔ s.mem a x ∨ s.mem b x) ∧
  (∀ x, s.mem a x → ¬s.mem b x)

def Additive (μ : T → Bool) : Prop :=
  ∀ a b c, s.Join a b c → μ c = (μ a ^^ μ b)

def CompactNest : Prop :=
  ∀ u : Nat → T, (∀ n x, s.mem (u (n+1)) x → s.mem (u n) x) →
    (∀ n, ∃ x, s.mem (u n) x) → ∃ x, ∀ n, s.mem (u n) x

def Carried (μ : T → Bool) (A : X → Prop) : Prop :=
  ∀ t, μ t = true → ∃ x, s.mem t x ∧ A x

def SameCell (x y : X) : Prop := ∀ n, s.bit n x = s.bit n y

theorem split_join (i : Nat) (t : T) :
    s.Join (s.split i true t) (s.split i false t) t := by
  constructor
  · intro x
    rw [s.split_spec,s.split_spec]
    cases s.bit i x <;> simp
  · intro x
    rw [s.split_spec,s.split_spec]
    intro h k
    exact Bool.false_ne_true (k.2.symm.trans h.2)

theorem join_split {a b c : T} (h : s.Join a b c) (i : Nat) (v : Bool) :
    s.Join (s.split i v a) (s.split i v b) (s.split i v c) := by
  constructor
  · intro x
    rw [s.split_spec,s.split_spec,s.split_spec,h.1]
    exact or_and_right
  · intro x
    rw [s.split_spec,s.split_spec]
    exact fun ha hb => h.2 x ha.1 hb.1

theorem inhabited {μ : T → Bool} (add : s.Additive μ) {t : T} (ht : μ t = true) :
    ∃ x, s.mem t x := by
  apply Classical.byContradiction
  intro h
  have j : s.Join t t t :=
    ⟨fun x => ⟨fun hx => .inl hx,fun hx => Or.elim hx id id⟩,
      fun x hx _ => h ⟨x,hx⟩⟩
  have hn := add t t t j
  rw [ht] at hn
  contradiction

/-- Retain a unit-charge piece on each binary refinement of W. -/
def picks (μ : T → Bool) (W : T) : Nat → T
  | 0 => W
  | n+1 =>
    let t := picks μ W n
    s.split n (μ (s.split n true t)) t

def choiceAt (μ : T → Bool) (W : T) (n : Nat) : Bool :=
  μ (s.split n true (s.picks μ W n))

theorem picks_unit {μ : T → Bool} (add : s.Additive μ) {W : T} (hw : μ W = true)
    (n : Nat) : μ (s.picks μ W n) = true := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    have he := add _ _ _ (s.split_join n (s.picks μ W n))
    rw [ih] at he
    rw [picks]
    cases h : μ (s.split n true (s.picks μ W n)) with
    | true => exact h
    | false =>
      rw [h] at he
      simpa using he.symm

/-- Restrict every global test, not just W, to the selected cell. -/
def branch (μ : T → Bool) (W t : T) : Nat → T
  | 0 => t
  | n+1 => s.split n (s.choiceAt μ W n) (branch μ W t n)

theorem branch_self (μ : T → Bool) (W : T) (n : Nat) :
    s.branch μ W W n = s.picks μ W n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [branch,ih,picks]; rfl

theorem branch_join (μ : T → Bool) (W : T) {a b c : T}
    (h : s.Join a b c) (n : Nat) :
    s.Join (s.branch μ W a n) (s.branch μ W b n) (s.branch μ W c n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [branch,branch,branch]
    exact s.join_split ih _ _

theorem branch_spec (μ : T → Bool) (W t : T) (n : Nat) (x : X) :
    s.mem (s.branch μ W t n) x ↔ s.mem t x ∧ ∀ i, i < n → s.bit i x = s.choiceAt μ W i := by
  induction n with
  | zero => simp [branch]
  | succ n ih =>
    rw [branch,s.split_spec,ih]
    constructor
    · rintro ⟨⟨ht,h⟩,hn⟩
      refine ⟨ht,fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | h'
      · exact h j h'
      · exact h' ▸ hn
    · rintro ⟨ht,h⟩
      exact ⟨⟨ht,fun j hj => h j (Nat.lt_succ_of_lt hj)⟩,h n (Nat.lt_succ_self n)⟩

end Scheme


namespace Scheme

variable {X : Type} (s : Scheme T X)

theorem branch_cuts (μ : T → Bool) (W : T) (cut : T → Prop)
    (stable : ∀ t, cut t → ∀ n b, cut (s.split n b t))
    {t : T} (h : cut t) (n : Nat) : cut (s.branch μ W t n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [branch]
    exact stable _ ih _ _

theorem branch_subset (μ : T → Bool) (W t : T) {n m : Nat} (h : n ≤ m)
    (x : X) (hx : s.mem (s.branch μ W t m) x) : s.mem (s.branch μ W t n) x := by
  rw [s.branch_spec] at hx ⊢
  exact ⟨hx.1,fun i hi => hx.2 i (Nat.lt_of_lt_of_le hi h)⟩

def restricted (μ : T → Bool) (W : T) (t : T) (n : Nat) : Bool :=
  μ (s.branch μ W t n)

theorem diagonal_carried {μ : T → Bool} (add : s.Additive μ) (compact : s.CompactNest)
    {W : T} (d : Diagonal (s.restricted μ W)) :
    s.Carried d.value (fun x => ∀ i, s.bit i x = s.choiceAt μ W i) := by
  intro t ht
  obtain ⟨N,hN⟩ := d.stable t
  have nonempty' (n : Nat) : ∃ x, s.mem (s.branch μ W t n) x := by
    let j := max n N
    have h : μ (s.branch μ W t (d.sample j)) = true :=
      (hN j (Nat.le_max_right _ _)).trans ht
    obtain ⟨x,hx⟩ := s.inhabited add h
    exact ⟨x,s.branch_subset _ _ _ (Nat.le_trans (Nat.le_max_left _ _) (d.later j)) _ hx⟩
  obtain ⟨x,hx⟩ := compact (s.branch μ W t)
    (fun i => s.branch_subset μ W t (Nat.le_succ i)) nonempty'
  exact ⟨x,hx 0,fun i => ((s.branch_spec μ W t (i+1) x).mp (hx (i+1))).2 i
    (Nat.lt_succ_self i)⟩

/-- Conditioning theorem (§4.5). Under compactness of nested nonempty
compact-open tests, pass to a new additive charge with the same chosen
unit, satisfying every preserved cutting rule. Its support is carried on one
fiber of the separating bits, and therefore on the chosen fixed components.
This works for infinitely many clopen refinements and arbitrary large cuts. -/
theorem condition (code : Nat → T) (onto : ∀ t, ∃ i, code i = t)
    (compact : s.CompactNest) (cut : T → Prop)
    (stable : ∀ t, cut t → ∀ n b, cut (s.split n b t))
    {μ : T → Bool} (add : s.Additive μ) (kills : ∀ t, cut t → μ t = false)
    {W : T} (hw : μ W = true) :
    ∃ (ν : T → Bool) (x : X), s.mem W x ∧ ν W = true ∧
      s.Additive ν ∧ (∀ t, cut t → ν t = false) ∧ s.Carried ν (s.SameCell x) := by
  obtain ⟨d⟩ := diagonal (s.restricted μ W) code onto
  have hw' : d.value W = true := by
    apply d.prescribed
    refine ⟨0,?_⟩
    intro n _
    rw [restricted,s.branch_self]
    exact s.picks_unit add hw n
  have h := s.diagonal_carried add compact d
  obtain ⟨x,hx,ex⟩ := h W hw'
  refine ⟨d.value,x,hx,hw',?_,?_,?_⟩
  · intro a b c hj
    exact d.additive ⟨0,fun k _ => add _ _ _ (s.branch_join μ W hj k)⟩
  · intro t ht
    exact d.prescribed ⟨0,fun k _ => kills _ (s.branch_cuts μ W cut stable ht k)⟩
  · intro t ht
    obtain ⟨y,hy,ey⟩ := h t ht
    exact ⟨y,hy,fun i => (ex i).trans (ey i).symm⟩

end Scheme


namespace Scheme

variable {X : Type} (s : Scheme T X)

def Differences : Prop :=
  ∀ a b, ∃ t, ∀ x, s.mem t x ↔ s.mem a x ∧ ¬s.mem b x

theorem intersection (diff : s.Differences) (a b : T) :
    ∃ t, ∀ x, s.mem t x ↔ s.mem a x ∧ s.mem b x := by
  obtain ⟨d,hd⟩ := diff a b
  obtain ⟨t,ht⟩ := diff a d
  refine ⟨t,fun x => ?_⟩
  rw [ht,hd]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,Classical.byContradiction (fun j => k ⟨h,j⟩)⟩
  · rintro ⟨h,k⟩
    exact ⟨h,fun j => j.2 k⟩

theorem trace_join {μ : T → Bool} {Y : X → Prop} (diff : s.Differences)
    (add : s.Additive μ) (hY : s.Carried μ Y)
    (a b c : T) (sub : ∀ x, s.mem c x ↔ s.mem a x ∧ s.mem b x)
    (h : ∀ x, Y x → s.mem a x → s.mem b x) : μ a = μ c := by
  obtain ⟨t,ht⟩ := diff a b
  have eq : s.Join c t a := by
    constructor
    · intro x
      rw [sub,ht]
      by_cases hb : s.mem b x <;> simp [hb]
    · intro x hc hx
      exact ((ht x).mp hx).2 ((sub x).mp hc).2
  have hfalse : μ t = false := by
    cases e : μ t with
    | false => rfl
    | true =>
      obtain ⟨x,hx,hy⟩ := hY t e
      obtain ⟨ha,hb⟩ := (ht x).mp hx
      exact False.elim (hb (h x hy ha))
  rw [add _ _ _ eq,hfalse,Bool.xor_false]

/-- Compact-open extensions agreeing on a closed carrier have the same
charge. This uses finite additivity, not total variation. -/
theorem agree {μ : T → Bool} {Y : X → Prop} (diff : s.Differences)
    (add : s.Additive μ) (hY : s.Carried μ Y) {a b : T}
    (eq : ∀ x, Y x → (s.mem a x ↔ s.mem b x)) : μ a = μ b := by
  obtain ⟨c,hc⟩ := s.intersection diff a b
  exact (s.trace_join diff add hY a b c hc (fun x hx => (eq x hx).mp)).trans
    (s.trace_join diff add hY b a c (fun x => (hc x).trans and_comm)
      (fun x hx => (eq x hx).mpr)).symm

/-- The compact separation input: if no linked component meets both
compact traces, a carrier cut agreeing with the first trace exists. -/
def Separates (Y : X → Prop) (link : X → X → Prop) (cut : T → Prop)
    (H B : T) : Prop :=
  (∀ x y, Y x → Y y → s.mem B x → s.mem H y → ¬s.mem B y → ¬link x y) →
    ∃ t, cut t ∧ ∀ x, Y x → (s.mem B x ↔ s.mem t x)

/-- Linked-pair principle of §4.4. Once the entire support lies in Y,
a unit-charge subtest of a carrier cut H must see a linked pair crossing
its boundary. This produces two points, not an arm at their limit. -/
theorem linked {μ : T → Bool} {Y : X → Prop} {link : X → X → Prop}
    {cut : T → Prop} (diff : s.Differences)
    (add : s.Additive μ) (hY : s.Carried μ Y) (kills : ∀ t, cut t → μ t = false)
    {H B : T} (sep : s.Separates Y link cut H B) (unit : μ B = true)
    (sub : ∀ x, Y x → s.mem B x → s.mem H x) :
    ∃ x y, Y x ∧ Y y ∧ s.mem H x ∧ s.mem H y ∧ s.mem B x ∧ ¬s.mem B y ∧
      x ≠ y ∧ link x y := by
  apply Classical.byContradiction
  intro h
  have no : ∀ x y, Y x → Y y → s.mem B x → s.mem H y → ¬s.mem B y → ¬link x y := by
    intro x y hx hy bx by' nby l
    exact h ⟨x,y,hx,hy,sub x hx bx,by',bx,nby,fun e => nby (e ▸ bx),l⟩
  obtain ⟨t,ht,et⟩ := sep no
  have he := s.agree diff add hY et
  rw [unit,kills _ ht] at he
  contradiction

end Scheme


namespace Scheme

variable {X : Type} (s : Scheme T X)

def Cross (Y : X → Prop) (link : X → X → Prop) (H B : T) : Prop :=
  ∃ x y, Y x ∧ Y y ∧ s.mem H x ∧ s.mem H y ∧ s.mem B x ∧ ¬s.mem B y ∧
    x ≠ y ∧ link x y

private theorem collide (f : Fin 3 → Bool) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  have h : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  rcases h (f 0) (f 1) (f 2) with p | p | p
  · exact ⟨0,1,by decide,p⟩
  · exact ⟨0,2,by decide,p⟩
  · exact ⟨1,2,by decide,p⟩

/-- Angular two-cut argument of §6.4. For three carriers take their
three compact-open traces H and prefixes L, R at two common cut angles.
Between the cuts the traces agree on the test I. Geometric exclusion
says at most one carrier can cross each cut. Then I has zero charge.
No uniform bound on the number of linked pairs or atoms is assumed. -/
theorem angular_cuts {μ : T → Bool} {Y : X → Prop}
    (diff : s.Differences) (add : s.Additive μ) (hY : s.Carried μ Y)
    (link : Fin 3 → X → X → Prop) (cut : Fin 3 → T → Prop)
    (kills : ∀ i t, cut i t → μ t = false)
    (H L R : Fin 3 → T) {I : T}
    (join : ∀ i, s.Join (L i) I (R i))
    (sub : ∀ i x, Y x → s.mem (R i) x → s.mem (H i) x)
    (sepL : ∀ i, s.Separates Y (link i) (cut i) (H i) (L i))
    (sepR : ∀ i, s.Separates Y (link i) (cut i) (H i) (R i))
    (uniqL : ∀ i j, s.Cross Y (link i) (H i) (L i) →
      s.Cross Y (link j) (H j) (L j) → i = j)
    (uniqR : ∀ i j, s.Cross Y (link i) (H i) (R i) →
      s.Cross Y (link j) (H j) (R j) → i = j) :
    μ I = false := by
  cases hI : μ I with
  | false => rfl
  | true =>
    have lc (i : Fin 3) (h : μ (L i) = true) :
        s.Cross Y (link i) (H i) (L i) :=
      s.linked diff add hY (kills i) (sepL i) h
        (fun x h' hx => sub i x h' (((join i).1 x).mpr (.inl hx)))
    have rc (i : Fin 3) (h : μ (L i) = false) :
        s.Cross Y (link i) (H i) (R i) := by
      have hr := add _ _ _ (join i)
      rw [hI,h] at hr
      exact s.linked diff add hY (kills i) (sepR i) hr (sub i)
    obtain ⟨i,j,ne,e⟩ := collide (fun k => μ (L k))
    change μ (L i) = μ (L j) at e
    cases hi : μ (L i) with
    | false => exact False.elim (ne (uniqR i j (rc i hi) (rc j (e.symm.trans hi))))
    | true => exact False.elim (ne (uniqL i j (lc i hi) (lc j (e.symm.trans hi))))

end Scheme


namespace Scheme

variable {X : Type} (s : Scheme T X)

/-- A direct strengthening of the linked-pair argument. Enumerate clopen
separators of the carrier, restricted to the support, as bits. The
conditioning theorem fixes one whole component and gives a charged point
on each side of B. No separate clopen-separation hypothesis is needed. -/
theorem linked_by_bits (code : Nat → T) (onto : ∀ t, ∃ i, code i = t)
    (compact : s.CompactNest) (diff : s.Differences)
    (cut : T → Prop) (stable : ∀ t, cut t → ∀ n b, cut (s.split n b t))
    {μ : T → Bool} (add : s.Additive μ) (kills : ∀ t, cut t → μ t = false)
    {H B : T} (hh : cut H) (unit : μ B = true) (sub : ∀ x, s.mem B x → s.mem H x) :
    ∃ x y, s.mem H x ∧ s.mem H y ∧ s.mem B x ∧ ¬s.mem B y ∧ x ≠ y ∧ s.SameCell x y := by
  obtain ⟨ν,x,hx,vb,va,vk,vc⟩ := s.condition code onto compact cut stable add kills unit
  obtain ⟨D,hd⟩ := diff H B
  have j : s.Join B D H := by
    constructor
    · intro y
      rw [hd]
      by_cases h : s.mem B y
      · exact ⟨fun _ => .inl h,fun _ => sub y h⟩
      · exact ⟨fun a => .inr ⟨a,h⟩,fun l => l.elim (sub y) And.left⟩
    · intro y hy h
      exact ((hd y).mp h).2 hy
  have vd : ν D = true := by
    have he := va _ _ _ j
    rw [vb,vk H hh] at he
    cases e : ν D with
    | true => rfl
    | false => rw [e] at he; contradiction
  obtain ⟨y,hy,cell⟩ := vc D vd
  obtain ⟨yh,yb⟩ := (hd y).mp hy
  exact ⟨x,y,sub x hx,yh,hx,yb,fun e => yb (e ▸ hx),cell⟩

end Scheme

end Charge
end Erdos188

-- FiniteCarrier.lean

/-!
Erdős 188, finite carrier lemmas for the two-skeleton. Works directly in
the finite mod-two chain language. Vertices may be tagged; repeated edges
are represented by the zero chain in the target. The interval-nerve
lemma uses vertex elimination and constructs a filling by actual triangle
chains, without a topological nerve theorem or an infinite-dimensional
vector-space duality argument.
-/

namespace Erdos188
namespace Carrier
open Chain

variable {V W : Type}



def Bounds (Q : List W → Prop) (c : Chain W) : Prop :=
  ∃ u : Chain W, All Q u ∧ (Chain.Same (bd u) (c))

variable {Q : List W → Prop}

theorem Bounds.empty : Bounds Q zero := ⟨zero,trivial,.refl _⟩

theorem Bounds.eq {c d : Chain W} (h : Bounds Q c) (e : (Chain.Same (c) (d))) :
    Bounds Q d := by
  obtain ⟨u,hu,eu⟩ := h
  exact ⟨u,hu,eu.trans e⟩

theorem Bounds.add {c d : Chain W} (h : Bounds Q c) (k : Bounds Q d) :
    Bounds Q ((Chain.sum (c) (d))) := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := k
  exact ⟨(Chain.sum (u) (v)),⟨hu,hv⟩,eu.add ev⟩

def Tri (Q : List W → Prop) (e : V → V → Chain W) (a b c : V) : Prop :=
  Bounds Q ((Chain.sum (((Chain.sum (e a b) (e b c)))) (e a c)))

def Path (e : V → V → Chain W) : V → List V → V → Chain W
  | a, [], b => e a b
  | a, x::l, b => (Chain.sum (e a x) (Path e x l b))

def Walk (R : V → V → Prop) : V → List V → V → Prop
  | a, [], b => R a b
  | a, x::l, b => R a x ∧ Walk R x l b

def last : V → List V → V
  | a, [] => a
  | _, x::l => last x l

def first : V → List V → V
  | b, [] => b
  | _, x::_ => x

theorem last_mem (a : V) (l : List V) : last a l ∈ a::l := by
  induction l generalizing a with
  | nil => exact .head _
  | cons x l ih => exact .tail _ (ih x)

theorem first_mem (b : V) (l : List V) : first b l ∈ b::l := by
  cases l with
  | nil => exact .head _
  | cons x l => exact .tail _ (.head _)

variable {R : V → V → Prop} {e : V → V → Chain W}

theorem Walk.ends {a b : V} {l : List V} (h : Walk R a l b) :
    R a (first b l) ∧ R (last a l) b := by
  induction l generalizing a with
  | nil => exact ⟨h,h⟩
  | cons x l ih => exact ⟨h.1,(ih h.2).2⟩

theorem Walk.replace {a b c : V} {l : List V}
    (h : Walk R a l b) (k : R (last a l) c) : Walk R a l c := by
  induction l generalizing a with
  | nil => exact k
  | cons x l ih => exact ⟨h.1,ih h.2 k⟩

theorem Walk.splice {a b t : V} {l r : List V} (h : Walk R a (l ++ t::r) b) :
    R (last a l) t ∧ R t (first b r) ∧
      (R (last a l) (first b r) → Walk R a (l ++ r) b) := by
  induction l generalizing a with
  | nil =>
    cases r with
    | nil => exact ⟨h.1,h.2,fun k => k⟩
    | cons x l => exact ⟨h.1,h.2.1,fun k => ⟨k,h.2.2⟩⟩
  | cons x l ih =>
    have s := ih h.2
    exact ⟨s.1,s.2.1,fun k => ⟨h.1,s.2.2 k⟩⟩

private theorem carry (a b c d : Bool) :
    (a ^^ (b ^^ c)) = ((a ^^ d) ^^ ((b ^^ c) ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem Path.splice (e : V → V → Chain W) (a b t : V) (l r : List V) :
    (Chain.Same (Path e a (l ++ t::r) b) (((Chain.sum (Path e a (l ++ r) b) (((Chain.sum (((Chain.sum (e (last a l) t) (e t (first b r))))) (e (last a l) (first b r))))))))) := by
  induction l generalizing a with
  | nil =>
    cases r with
    | nil =>
      intro f
      simp only [List.nil_append,Path,last,first,eval]
      rw [Bool.xor_left_comm (eval f (e a b)),Bool.xor_self, Bool.xor_false]
    | cons x l =>
      intro f
      simp only [List.nil_append,Path,last,first,eval]
      rw [← Bool.xor_assoc (eval f (e a t)), Bool.xor_comm
        (eval f (e a t) ^^ eval f (e t x)), Bool.xor_comm (eval f (e a x))]
      exact carry _ _ _ _
  | cons x l ih =>
    intro f
    simp only [List.cons_append,Path,last,eval]
    rw [ih x]
    simp only [eval,Bool.xor_assoc]

theorem Path.replace (e : V → V → Chain W) (a b : V) (l : List V) :
    (Chain.Same (Path e a l b) (((Chain.sum (Path e a l a) (((Chain.sum (e (last a l) b) (e (last a l) a)))))))) := by
  suffices ∀ c, (Chain.Same (Path e a l b) (((Chain.sum (Path e a l c) (((Chain.sum (e (last a l) b) (e (last a l) c))))))))
    from this a
  intro c
  induction l generalizing a with
  | nil =>
    intro f
    simp only [Path,last,eval]
    rw [Bool.xor_left_comm,Bool.xor_self,Bool.xor_false]
  | cons x l ih =>
    intro f
    simp only [Path,last,eval]
    rw [ih x]
    simp only [eval,Bool.xor_assoc]


private theorem least (rank : V → Nat) (a : V) (l : List V) :
    ∃ t ∈ a::l, ∀ v ∈ a::l, rank t ≤ rank v := by
  induction l generalizing a with
  | nil =>
    exact ⟨a,.head _,by simp⟩
  | cons x l ih =>
    obtain ⟨t,ht,hmin⟩ := ih x
    by_cases h : rank a ≤ rank t
    · refine ⟨a,.head _,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with he | he
      · exact he ▸ Nat.le_refl _
      · exact Nat.le_trans h (hmin v he)
    · refine ⟨t,.tail _ ht,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with he | he
      · rw [he]; exact Nat.le_of_lt (Nat.lt_of_not_le h)
      · exact hmin v he

def Elimination (R : V → V → Prop) (rank : V → Nat) : Prop :=
  ∀ u t v, R u t → R t v → rank t ≤ rank u → rank t ≤ rank v → R u v

theorem Path.close (e : V → V → Chain W) (a x : V) (l : List V) :
    (Chain.Same (Path e a (x::l) a) (((Chain.sum (Path e x l x) (((Chain.sum (((Chain.sum (e (last x l) a) (e a x)))) (e (last x l) x)))))))) := by
  intro f
  rw [Path,eval,Path.replace e x a l f]
  simp only [eval,Bool.xor_assoc]
  rw [Bool.xor_left_comm (eval f (e a x)),Bool.xor_left_comm (eval f (e a x))]

/-- Delete an eligible vertex of a cycle, including the cyclic splice
when the chosen vertex is the first one. -/
theorem bypass (edges : ∀ v, (Chain.Same (e v v) (zero)))
    (step : ∀ a l, Walk R a l a → Bounds Q (Path e a l a) ∨
      ∃ t ∈ a::l, ∀ u ∈ a::l, ∀ v ∈ a::l, R u t → R t v → R u v ∧ Tri Q e u t v)
    (a : V) (l : List V) (h : Walk R a l a) :
    Bounds Q (Path e a l a) := by
  suffices ∀ n, ∀ (a : V) (l : List V), l.length ≤ n →
      Walk R a l a → Bounds Q (Path e a l a) from
    this l.length a l (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro a l hl _
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    rw [he,Path]
    exact Bounds.empty.eq (edges _).symm
  | succ n ih =>
    intro a l hl h
    cases l with
    | nil => exact Bounds.empty.eq (edges _).symm
    | cons x xs =>
      rcases step a (x::xs) h with done' | ⟨t,ht,hm⟩
      · exact done'
      rcases List.mem_cons.mp ht with he | he
      · subst t
        have hu := h.2.ends.2
        have hv := h.1
        obtain ⟨huv,fill⟩ := hm _ (.tail _ (last_mem x xs)) _
          (.tail _ (.head _)) hu hv
        have k := h.2.replace huv
        have ih' := ih x xs (Nat.le_of_succ_le_succ hl) k
        exact (ih'.add fill).eq (Path.close e a x xs).symm
      · obtain ⟨u,r,er⟩ := List.append_of_mem he
        rw [er] at hm hl h ⊢
        obtain ⟨hu,hv,join⟩ := h.splice
        have lu : last a u ∈ a::(u ++ t::r) := by
          rcases List.mem_cons.mp (last_mem a u) with e' | e'
          · exact List.mem_cons.mpr (.inl e')
          · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl e')))
        have rv : first a r ∈ a::(u ++ t::r) := by
          rcases List.mem_cons.mp (first_mem a r) with e' | e'
          · exact List.mem_cons.mpr (.inl e')
          · exact List.mem_cons.mpr (.inr (List.mem_append.mpr
              (.inr (List.mem_cons.mpr (.inr e')))))
        obtain ⟨huv,fill⟩ := hm _ lu _ rv hu hv
        have short : (u ++ r).length ≤ n := by
          simp only [List.length_append,List.length_cons] at hl ⊢
          omega
        have ih' := ih a (u ++ r) short (join huv)
        exact (ih'.add fill).eq (Path.splice e a a t u r).symm

/-- Every edge loop in a graph with an elimination order bounds by triangles.
Ranks may have ties. Neither V nor the graph is required to be finite. -/
theorem cycle (rank : V → Nat) (elim : Elimination R rank)
    (edges : ∀ v, (Chain.Same (e v v) (zero)))
    (triangle : ∀ u t v, R u t → R t v → R u v → Tri Q e u t v)
    (a : V) (l : List V) (h : Walk R a l a) :
    Bounds Q (Path e a l a) := by
  apply bypass edges _ a l h
  intro a l _
  obtain ⟨t,ht,hm⟩ := least rank a l
  refine Or.inr ⟨t,ht,?_⟩
  intro u hu v hv h₁ h₂
  have h₃ := elim _ _ _ h₁ h₂ (hm u hu) (hm v hv)
  exact ⟨h₃,triangle _ _ _ h₁ h₂ h₃⟩

def Touch (lo hi : V → Nat) (u v : V) : Prop :=
  lo u ≤ hi v ∧ lo v ≤ hi u

theorem touch_order (lo hi : V → Nat) : Elimination (Touch lo hi) hi := by
  intro u t v hut htv htu htv'
  exact ⟨Nat.le_trans hut.1 htv', Nat.le_trans htv.2 htu⟩

/-- The interval nerve of §3.3, using ranks of finitely many cutoffs.
The argument works for singletons, coincidences and degenerate paths. -/
theorem interval (lo hi : V → Nat) (edges : ∀ v, (Chain.Same (e v v) (zero)))
    (triangle : ∀ u t v, Touch lo hi u t → Touch lo hi t v → Touch lo hi u v →
      Tri Q e u t v)
    (a : V) (l : List V) (h : Walk (Touch lo hi) a l a) :
    Bounds Q (Path e a l a) :=
  cycle hi (touch_order lo hi) edges triangle a l h


/-- Delete all occurrences of a stationary temporal label, which can
include a sign decoration in V. Here R contains the bypass edges on
ordinary labels as well. -/
theorem stationary (bad : V → Prop) (edges : ∀ v, (Chain.Same (e v v) (zero)))
    (skip : ∀ u t v, bad t → R u t → R t v → R u v ∧ Tri Q e u t v)
    (ordinary : ∀ a l, Walk R a l a → (∀ t ∈ a::l, ¬bad t) → Bounds Q (Path e a l a))
    (a : V) (l : List V) (h : Walk R a l a) :
    Bounds Q (Path e a l a) := by
  apply bypass edges _ a l h
  intro u r p
  by_cases k : ∃ t ∈ u::r, bad t
  · obtain ⟨t,ht,bt⟩ := k
    exact .inr ⟨t,ht,fun x _ y _ => skip x t y bt⟩
  · exact .inl (ordinary _ _ p (fun t ht bt => k ⟨t,ht,bt⟩))

private theorem cone_cancel (a b c d e : Bool) :
    (((a ^^ b) ^^ c) ^^ (d ^^ (b ^^ e))) = ((a ^^ d) ^^ (c ^^ e)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- Fan triangulation of a path closed through a common cone vertex. -/
theorem fan (z : V) (coneTriangle : ∀ u v, R u v → Tri Q e u v z)
    (a b : V) (l : List V) (h : Walk R a l b) :
    Bounds Q ((Chain.sum (Path e a l b) (((Chain.sum (e a z) (e b z)))))) := by
  induction l generalizing a with
  | nil =>
    apply Bounds.eq (coneTriangle a b h)
    intro f
    simp only [Path,eval,Bool.xor_assoc]
    rw [Bool.xor_comm (eval f (e b z))]
  | cons x l ih =>
    apply Bounds.eq (Bounds.add (coneTriangle a x h.1) (ih x h.2))
    intro f
    simp only [Path,eval]
    exact cone_cancel _ _ _ _ _

/-- A temporal vertex with no temporal neighbor cones off every edge,
even if it never occurred on the initial labeled loop. -/
theorem cone_loop (z : V) (coneTriangle : ∀ u v, R u v → Tri Q e u v z)
    (a : V) (l : List V) (h : Walk R a l a) :
    Bounds Q (Path e a l a) := by
  apply (fan z coneTriangle a a l h).eq
  exact ((Same.refl _).add (add_self _)).trans (add_zero _)

/-- A single elementary refinement step in a label star. -/
theorem refine_edge {u t v : V} (tri : Tri Q e u t v) (left right : Chain W)
    (h : Bounds Q ((Chain.sum (((Chain.sum (left) (e u v)))) (right)))) :
    Bounds Q ((Chain.sum (((Chain.sum (left) (((Chain.sum (e u t) (e t v))))))) (right))) := by
  apply (h.add tri).eq
  intro f
  simp only [eval]
  have aux : ∀ a b c d : Bool, (((a ^^ b) ^^ c) ^^ (d ^^ b)) = ((a ^^ d) ^^ c) :=
    by decide
  exact aux _ _ _ _


def Edge (rank : V → Nat) (a b : V) : Chain V :=
  if rank a < rank b then gen [a,b] else if rank b < rank a then gen [b,a] else zero

theorem Edge.refl (rank : V → Nat) (a : V) : Edge rank a a = zero := by
  simp [Edge]

theorem Edge.symm (rank : V → Nat) (a b : V) : Edge rank a b = Edge rank b a := by
  unfold Edge
  by_cases h : rank a < rank b
  · simp [h,Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · simp [h]

theorem Edge.inc {rank : V → Nat} {a b : V} (h : rank a < rank b) :
    Edge rank a b = gen [a,b] := ite_eq_left h

variable {P : List V → Prop} {rank : V → Nat} {a b c : V}

theorem Tri.turn (h : Tri P (Edge rank) a b c) : Tri P (Edge rank) c a b := by
  apply Bounds.eq h
  intro f
  simp only [eval,Edge.symm rank c a,Edge.symm rank c b,Bool.xor_assoc]
  rw [Bool.xor_comm (eval f (Edge rank b c)),Bool.xor_left_comm]

theorem Tri.flip (h : Tri P (Edge rank) a b c) : Tri P (Edge rank) b a c := by
  apply Bounds.eq h
  intro f
  simp only [eval,Edge.symm rank b a,Bool.xor_assoc]
  rw [Bool.xor_comm (eval f (Edge rank b c))]

theorem tri_increasing (hab : rank a < rank b) (hbc : rank b < rank c)
    (p : P [a,b,c]) : Tri P (Edge rank) a b c := by
  refine ⟨gen [a,b,c],p,?_⟩
  intro f
  rw [bd_gen,Edge.inc hab,Edge.inc hbc,Edge.inc (Nat.lt_trans hab hbc)]
  simp only [faces,eval,eval_cone,Bool.xor_false]
  rw [Bool.xor_assoc,Bool.xor_comm (f [a,b]),Bool.xor_assoc]

theorem tri_weak (inj : ∀ x y, rank x = rank y → x = y)
    (hab : rank a ≤ rank b) (hbc : rank b ≤ rank c)
    (p : rank a < rank b → rank b < rank c → P [a,b,c]) :
    Tri P (Edge rank) a b c := by
  rcases Nat.lt_or_eq_of_le hab with hx | hx
  · rcases Nat.lt_or_eq_of_le hbc with hy | hy
    · exact tri_increasing hx hy (p hx hy)
    · have e' := inj _ _ hy
      subst c
      apply Bounds.empty.eq
      intro f
      simp [Edge.refl,eval]
  · have e' := inj _ _ hx
    subst b
    apply Bounds.empty.eq
    intro f
    simp [Edge.refl,eval]

/-- Each nondegenerate permitted triangle is filled by the actual
three-entry list in increasing order. Repetitions require no filling. -/
theorem tri_ordered (inj : ∀ x y, rank x = rank y → x = y)
    (p : ∀ u ∈ [a,b,c], ∀ t ∈ [a,b,c], ∀ v ∈ [a,b,c],
      rank u < rank t → rank t < rank v → P [u,t,v]) :
    Tri P (Edge rank) a b c := by
  have m (u t v : V) (hu : u ∈ [a,b,c]) (ht : t ∈ [a,b,c]) (hv : v ∈ [a,b,c])
      (h : rank u ≤ rank t) (k : rank t ≤ rank v) :
      Tri P (Edge rank) u t v :=
    tri_weak inj h k (p u hu t ht v hv)
  have ha : a ∈ [a,b,c] := by simp
  have hb : b ∈ [a,b,c] := by simp
  have hc : c ∈ [a,b,c] := by simp
  rcases Nat.le_total (rank a) (rank b) with h | h
  · rcases Nat.le_total (rank b) (rank c) with j | j
    · exact m _ _ _ ha hb hc h j
    · rcases Nat.le_total (rank a) (rank c) with k | k
      · exact (m _ _ _ ha hc hb k j).turn.flip
      · exact (m _ _ _ hc ha hb k h).turn.turn
  · rcases Nat.le_total (rank a) (rank c) with j | j
    · exact (m _ _ _ hb ha hc h j).flip
    · rcases Nat.le_total (rank b) (rank c) with k | k
      · exact (m _ _ _ hb hc ha k j).turn
      · exact (m _ _ _ hc hb ha k h).flip.turn


/-- Passage from fillings on the individual lists of a finite chain to
a filling of the sum. -/
theorem sum_bounds {c : Chain V} (f : List V → Chain W)
    (h : All (fun t => Bounds Q (f t)) c) :
    Bounds Q (lin f c) := by
  induction c with
  | zero => exact Bounds.empty
  | gen t => exact h
  | sum u v hu hv => exact (hu h.1).add (hv h.2)

/-- Cancellation step in §3.5: transfer an ordered ambient boundary
through paths chosen once per ordered edge. -/
theorem glue {c d : Chain V} (path : List V → Chain W)
    (h : All (fun t => Bounds Q (lin path (faces t))) c)
    (e' : (Chain.Same (bd c) (d))) :
    Bounds Q (lin path d) := by
  have he : (Chain.Same (lin (fun t => lin path (faces t)) c) (lin path d)) := by
    intro f
    rw [eval_lin,eval_lin,← e',eval_faces]
    have x : (fun t => eval f (lin path (faces t))) =
        (fun t => eval (fun w => eval f (path w)) (faces t)) :=
      funext (fun t => eval_lin f path (faces t))
    rw [x]
  exact (sum_bounds _ h).eq he

/-- First identity in §4.1. If every face has the specified edge boundary,
then the sum around an ordered tetrahedron is closed. This works for any
length and does not use nondegeneracy or any manifold incidence rule. -/
theorem face_cycle (path face : List V → Chain W) (d : Chain V)
    (h : All (fun t => (Chain.Same (bd (face t)) (lin path (faces t)))) (bd d)) :
    (Chain.Same (bd (lin face (bd d))) (zero)) := by
  have general (c : Chain V) (hh : All (fun t => (Chain.Same (bd (face t)) (lin path (faces t)))) c) :
      (Chain.Same (bd (lin face c)) (lin path (bd c))) := by
    induction c with
    | zero => exact .refl _
    | gen t => exact hh
    | sum u v hu hv => exact (hu hh.1).add (hv hh.2)
  exact (general _ h).trans ((bd_bd _).lin_map _)

theorem eval_congr {c : Chain V} {f g : List V → Bool}
    (h : All (fun t => f t = g t) c) :
    eval f c = eval g c := by
  induction c with
  | zero => rfl
  | gen t => exact h
  | sum a b ha hb => rw [eval,eval,ha h.1,hb h.2]

/-- §4.3: every marked face is counted once per incidence modulo two.
If the marks vanish on the outer boundary and the local sum agrees with
the chosen triangle-coordinate contribution, that total contribution is
zero. Only the support of the actual outer-boundary presentation matters. -/
theorem cut_cancellation (d outer : Chain V) (mark contribution : List V → Bool)
    (e' : (Chain.Same (bd d) (outer))) (outside : All (fun t => mark t = false) outer)
    (localSum : All (fun t => contribution t = eval mark (faces t)) d) :
    eval contribution d = false := by
  rw [eval_congr localSum,← eval_faces,e']
  exact outside.annihilate _ (fun _ e'' => e'')

/-- The local hypothesis for cut cancellation: within a good star the
active indicators are constant for all occurrences of the triangle T.
This includes the case of zero tetrahedron coefficient. -/
theorem cut_local (t : List V) (face : List V → Chain W) (coord : List W → Bool)
    (mark : List V → Bool) (b : Bool)
    (h : All (fun r => mark r = (b && eval coord (face r))) (faces t)) :
    (b && eval coord (lin face (faces t))) = eval mark (faces t) := by
  rw [eval_congr h,eval_lin]
  cases b with
  | true => rfl
  | false =>
    symm
    have triv : All (fun _ => True) (faces t) := (face_control t).imp (fun _ _ => trivial)
    exact triv.annihilate _ (fun _ _ => rfl)


theorem Edge.boundary (inj : ∀ x y, rank x = rank y → x = y) (a b : V) :
    (Chain.Same (bd (Edge rank a b)) (((Chain.sum (gen [a]) (gen [b]))))) := by
  rcases Nat.lt_trichotomy (rank a) (rank b) with h | h | h
  · intro f
    rw [Edge.inc h,bd_gen]
    simp only [faces,eval,eval_cone,Bool.xor_false]
    rw [Bool.xor_comm]
  · have he := inj a b h
    subst b
    rw [Edge.refl]
    exact (add_self _).symm
  · intro f
    rw [Edge.symm rank a b,Edge.inc h,bd_gen]
    simp only [faces,eval,eval_cone,Bool.xor_false]

theorem Path.boundary (inj : ∀ x y, rank x = rank y → x = y) (a b : V) (l : List V) :
    (Chain.Same (bd (Path (Edge rank) a l b)) (((Chain.sum (gen [a]) (gen [b]))))) := by
  induction l generalizing a with
  | nil => exact Edge.boundary inj a b
  | cons t l ih =>
    intro f
    rw [Path,bd_add,eval,Edge.boundary inj a t f,ih t f]
    simp only [eval,Bool.xor_assoc]
    rw [← Bool.xor_assoc (f [t]),Bool.xor_self,Bool.false_xor]

theorem lin_congr {c : Chain V} {f g : List V → Chain W}
    (h : All (fun t => (Chain.Same (f t) (g t))) c) : (Chain.Same (lin f c) (lin g c)) := by
  induction c with
  | zero => exact .refl _
  | gen t => exact h
  | sum a b ha hb => exact (ha h.1).add (hb h.2)

def tips (p : List W → W) (s : List W) : Chain W := gen (p s :: s)

/-- Coning cycles on several vertical lines at once. The chosen apex
must agree only on a list and its faces. For positive-dimensional
lists supported within a vertical line we use one fixed point of that line. -/
theorem tipped (p : List W → W) (c : Chain W)
    (h : All (fun s => All (fun r => p r = p s) (faces s)) c) :
    (Chain.Same (bd (lin (tips p) c)) (((Chain.sum (c) (lin (tips p) (bd c)))))) := by
  induction c with
  | zero => exact (add_zero _).symm
  | gen s =>
    change All (fun r => p r = p s) (faces s) at h
    have a : (Chain.Same (cone (p s) (faces s)) (lin (tips p) (faces s))) := by
      apply lin_congr
      apply All.imp h
      intro r he
      simp only [tips,he]
      exact .refl _
    exact (Same.refl _).add a
  | sum u v hu hv =>
    intro f
    rw [lin,bd_add,eval,hu h.1 f,hv h.2 f,bd_add]
    simp only [lin,eval,Bool.xor_assoc]
    rw [Bool.xor_left_comm (eval f (lin (tips p) (bd u)))]

theorem fill_lines (p : List W → W) (c : Chain W)
    (h : All (fun s => All (fun r => p r = p s) (faces s)) c)
    (valid : All (fun s => Q (p s :: s)) c)
    (closed : (Chain.Same (bd c) (zero))) : Bounds Q c := by
  refine ⟨lin (tips p) c,?_,?_⟩
  · exact valid.linear (fun _ hs => hs)
  · exact (tipped p c h).trans
      (((Same.refl _).add (closed.lin_map (tips p))).trans (add_zero _))


theorem lin_plus {A : Type} (f : List V → Chain W)
    (g : List V → Chain A) (lift : List A → Chain W) (c : Chain V) :
    (Chain.Same (lin (fun t => (Chain.sum (lin lift (g t)) (f t))) c) (((Chain.sum (lin lift (lin g c)) (lin f c))))) := by
  induction c with
  | zero => exact (add_zero _).symm
  | gen t => exact .refl _
  | sum u v hu hv =>
    intro w
    rw [lin,eval,hu w,hv w]
    simp only [lin,eval,Bool.xor_assoc]
    rw [Bool.xor_left_comm (eval w (lin f u))]

/-- Coarse-star cancellation from §4.2. The lift from a tagged triangle
to its canonical polygon has to be the same only within this group of
tetrahedra. The corrections live on vertical lines. No support or type
assumption is made on the nonvertical polygons after cancellation. -/
theorem fill_group {A : Type} (d : Chain V)
    (path face residual : List V → Chain W)
    (label : List V → Chain A) (lift : List A → Chain W) (p : List W → W)
    (paths : All (fun t => (Chain.Same (bd (face t)) (lin path (faces t)))) (bd d))
    (decompose : All (fun t => (Chain.Same (face t) (((Chain.sum (lin lift (label t)) (residual t)))))) (bd d))
    (cancel : (Chain.Same (lin label (bd d)) (zero)))
    (lines : All (fun s => All (fun r => p r = p s) (faces s)) (lin residual (bd d)))
    (valid : All (fun s => Q (p s :: s)) (lin residual (bd d))) :
    Bounds Q (lin face (bd d)) := by
  have eq := (lin_congr decompose).trans (lin_plus residual label lift (bd d))
  have red : (Chain.Same (lin face (bd d)) (lin residual (bd d))) := by
    apply eq.trans
    apply ((cancel.lin_map lift).add (Same.refl _)).trans
    intro f
    exact Bool.false_xor _
  have closed := red.symm.boundary.trans (face_cycle path face d paths)
  exact (fill_lines p _ lines valid closed).eq red.symm

/-- Far-away tetrahedra may use independent local cone points. -/
theorem fill_far (d : Chain V) (path face : List V → Chain W) (p : W)
    (paths : All (fun t => (Chain.Same (bd (face t)) (lin path (faces t)))) (bd d))
    (valid : All (fun s => Q (p :: s)) (lin face (bd d))) :
    Bounds Q (lin face (bd d)) :=
  ⟨cone p (lin face (bd d)), valid.cone _ (fun _ hs => hs),
    cone_fill p (face_cycle _ _ _ paths)⟩

/-- A decomposition into charged-star, zero and far-away groups suffices;
the groups may overlap provided the overall mod-two equality holds. -/
theorem combine_groups (face : List V → Chain W) (d : Chain V) (groups : List (Chain V))
    (sum : (Chain.Same (groups.foldr Chain.sum zero) (d)))
    (fills : ∀ g ∈ groups, Bounds Q (lin face (bd g))) :
    Bounds Q (lin face (bd d)) := by
  have h : Bounds Q (lin face (bd (groups.foldr Chain.sum zero))) := by
    clear sum
    induction groups with
    | nil => exact Bounds.empty
    | cons g gs ih =>
      exact (fills g (.head _)).add (ih (fun h' hh => fills h' (.tail _ hh)))
  exact h.eq (sum.boundary.lin_map face)


def lineTip {A : Type} (key : W → A) (base : A → W) (fallback : W) : List W → W
  | [] => fallback
  | v::_ => base (key v)

theorem lineTip_eq {A : Type} (key : W → A) (base : A → W) (fallback : W)
    (t : List W) (k : A) (len : 1 ≤ t.length)
    (h : ∀ v ∈ t, key v = k) : lineTip key base fallback t = base k := by
  cases t with
  | nil => exact False.elim (Nat.not_succ_le_zero 0 len)
  | cons v l => exact congrArg base (h v (.head _))

theorem vertical_face {A : Type} (key : W → A) (base : A → W) (fallback : W)
    (t : List W) (k : A) (len : 2 ≤ t.length)
    (h : ∀ v ∈ t, key v = k) :
    All (fun r => lineTip key base fallback r = lineTip key base fallback t) (faces t) := by
  apply (face_control t).imp
  intro r hr
  have hl := hr.2
  have he := lineTip_eq key base fallback r k (by omega)
    (fun v hv => h v (hr.1.subset hv))
  exact he.trans (lineTip_eq key base fallback t k (by omega) h).symm

/-- A cycle made of simplices in fibers of a map admits a filling
inside those same fibers. Unlike a decomposition by line labels, no
enumeration of the fibers is needed. -/
theorem vertical_bounds {A : Type} (key : W → A) (base : A → W) (fallback : W)
    (c : Chain W)
    (h : All (fun t => 2 ≤ t.length ∧ ∃ k, ∀ v ∈ t, key v = k) c)
    (valid : All (fun t => Q (lineTip key base fallback t :: t)) c)
    (closed : (Chain.Same (bd c) (zero))) : Bounds Q c := by
  apply fill_lines _ _ _ valid closed
  apply h.imp
  rintro t ⟨len,k,hk⟩
  exact vertical_face key base fallback t k len hk

/-- The algebraic noncancellation conclusion with point genericity chosen
*after* the putative filling. Geometric support tests are in Q and in
the finite parity hypothesis, not asserted for arbitrary vertices. -/
theorem top_detect (D d X Y : Chain W) (face : List W → Chain W)
    (hX : (Chain.Same (bd X) (((Chain.sum (bd D) (bd d))))))
    (hY : (Chain.Same (bd Y) (((Chain.sum (bd d) (lin face (bd d)))))))
    (test : ∀ Z : Chain W, All Q Z →
      ∃ (p : W) (f : List W → Bool),
        All (fun t => eval f (faces (p :: t)) = false) ((Chain.sum (((Chain.sum (((Chain.sum (D) (X)))) (Y)))) (Z))) ∧
        eval f D = true ∧ eval f X = false ∧ eval f Y = false ∧ eval f Z = false)
    (groups : List (Chain W)) (sum : (Chain.Same (groups.foldr Chain.sum zero) (d))) :
    ∃ g ∈ groups, ¬Bounds Q (lin face (bd g)) := by
  apply Classical.byContradiction
  intro h
  have fills : ∀ g ∈ groups, Bounds Q (lin face (bd g)) := by
    intro g hg
    exact Classical.byContradiction (fun k => h ⟨g,hg,k⟩)
  obtain ⟨Z,hz,ez⟩ := combine_groups face d groups sum fills
  obtain ⟨p,f,gen',fd,fx,fy,fz⟩ := test Z hz
  have k := top_nonvanishing p f D d X Y Z _ hX hY ez gen' fx fy fz
  rw [fd] at k
  contradiction

end Carrier
end Erdos188

-- FiniteIncidence.lean

/-!
Erdős 188, §§4.1–4.3: identify the incidence equations of the
two-skeleton of the independence complex of the eight-cycle, directly
from ordered-list boundaries. The generic coefficient lemmas below
also justify detecting nonzero chains by individual coordinates.
-/

namespace Erdos188
namespace Incidence
open Chain




variable {V : Type}

theorem cochain_add (c : Chain V) (f g : List V → Bool) :
    (eval f c ^^ eval g c) = eval (fun s => f s ^^ g s) c := by
  induction c with
  | zero | gen => rfl
  | sum u v hu hv =>
    simp only [eval,← hu,← hv,Bool.xor_assoc]
    rw [Bool.xor_left_comm (eval f v)]

theorem support {P : List V → Prop} {c : Chain V} (hc : All P c) :
    ∃ l : List (List V), (∀ t ∈ l, P t) ∧ All (fun t => t ∈ l) c := by
  induction c with
  | zero => exact ⟨[],by simp,trivial⟩
  | gen t => exact ⟨[t],by simpa [All] using hc,.head _⟩
  | sum u v hu hv =>
    obtain ⟨l,hl,lu⟩ := hu hc.1
    obtain ⟨r,hr,rv⟩ := hv hc.2
    refine ⟨l++r,?_,lu.imp (fun _ h => List.mem_append.mpr (.inl h)),
      rv.imp (fun _ h => List.mem_append.mpr (.inr h))⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (hl t) (hr t)

variable [DecidableEq V]

def atList (t s : List V) : Bool := decide (s = t)
def coeff (c : Chain V) (t : List V) : Bool := eval (atList t) c

theorem zero_eval {c : Chain V} (l : List (List V))
    (zeroes : ∀ t ∈ l, coeff c t = false) (f : List V → Bool)
    (cover : All (fun t => f t = true → t ∈ l) c) : eval f c = false := by
  induction l generalizing f with
  | nil =>
    apply cover.annihilate
    intro s hs
    cases h : f s with
    | false => rfl
    | true => exact False.elim (List.not_mem_nil (hs h))
  | cons a l ih =>
    let g (t : List V) := if f a then f t ^^ atList a t else f t
    have he : eval g c = eval f c := by
      dsimp only [g]
      cases h : f a with
      | false => rfl
      | true =>
        change eval (fun t => f t ^^ atList a t) c = eval f c
        rw [← cochain_add,show eval (atList a) c = false from zeroes a (.head _),
          Bool.xor_false]
    rw [← he]
    apply ih (fun t ht => zeroes t (.tail _ ht))
    apply cover.imp
    intro t ht hg
    by_cases h : t = a
    · subst t
      cases ha : f a <;> simp [g,atList,ha] at hg
    · have h' : f t = true := by simpa [g,atList,h] using hg
      exact (List.mem_cons.mp (ht h')).resolve_left h

theorem zero_chain {P : List V → Prop} {c : Chain V}
    (hc : All P c) (h : ∀ t, P t → coeff c t = false) : (Chain.Same (c) (zero)) := by
  obtain ⟨l,hl,cov⟩ := support hc
  intro f
  exact zero_eval l (fun t ht => h t (hl t ht)) f (cov.imp (fun _ e _ => e))

theorem detected {P : List V → Prop} {c : Chain V} {t : List V}
    (hc : All P c) (h : coeff c t = true) : P t := by
  apply Classical.byContradiction
  intro hn
  have hh : coeff c t = false := by
    apply hc.annihilate
    intro s hs
    have ne : s ≠ t := fun e => hn (e ▸ hs)
    simp [atList,ne]
  rw [h] at hh
  contradiction


inductive Tag
  | e024
  | e026
  | e046
  | e246
  | o135
  | o137
  | o157
  | o357
  | m025
  | m035
  | m036
  | m136
  | m146
  | m147
  | m247
  | m257
  deriving DecidableEq, Repr

def Tag.word : Tag → List Nat
  | .e024 => [0,2,4]
  | .e026 => [0,2,6]
  | .e046 => [0,4,6]
  | .e246 => [2,4,6]
  | .o135 => [1,3,5]
  | .o137 => [1,3,7]
  | .o157 => [1,5,7]
  | .o357 => [3,5,7]
  | .m025 => [0,2,5]
  | .m035 => [0,3,5]
  | .m036 => [0,3,6]
  | .m136 => [1,3,6]
  | .m146 => [1,4,6]
  | .m147 => [1,4,7]
  | .m247 => [2,4,7]
  | .m257 => [2,5,7]

/-- Increasing triples with no consecutive vertices, also around the
cyclic seam 7–0. -/
def Legal (s : List Nat) : Prop :=
  ∃ a b c : Nat, s = [a,b,c] ∧ a+1 < b ∧ b+1 < c ∧ c < 8 ∧ c < a+7

theorem Tag.legal (t : Tag) : Legal t.word := by
  cases t
  · exact ⟨0,2,4,rfl,by decide⟩
  · exact ⟨0,2,6,rfl,by decide⟩
  · exact ⟨0,4,6,rfl,by decide⟩
  · exact ⟨2,4,6,rfl,by decide⟩
  · exact ⟨1,3,5,rfl,by decide⟩
  · exact ⟨1,3,7,rfl,by decide⟩
  · exact ⟨1,5,7,rfl,by decide⟩
  · exact ⟨3,5,7,rfl,by decide⟩
  · exact ⟨0,2,5,rfl,by decide⟩
  · exact ⟨0,3,5,rfl,by decide⟩
  · exact ⟨0,3,6,rfl,by decide⟩
  · exact ⟨1,3,6,rfl,by decide⟩
  · exact ⟨1,4,6,rfl,by decide⟩
  · exact ⟨1,4,7,rfl,by decide⟩
  · exact ⟨2,4,7,rfl,by decide⟩
  · exact ⟨2,5,7,rfl,by decide⟩

theorem complete {s : List Nat} (h : Legal s) : ∃ t : Tag, s = t.word := by
  obtain ⟨a,b,c,rfl,h₁,h₂,h₃,h₄⟩ := h
  have a_eq : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases a_eq with rfl | rfl | rfl | rfl
  · have b_eq : b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases b_eq with rfl | rfl | rfl
    · have c_eq : c = 4 ∨ c = 5 ∨ c = 6 := by omega
      rcases c_eq with rfl | rfl | rfl
      · exact ⟨.e024,rfl⟩
      · exact ⟨.m025,rfl⟩
      · exact ⟨.e026,rfl⟩
    · have c_eq : c = 5 ∨ c = 6 := by omega
      rcases c_eq with rfl | rfl
      · exact ⟨.m035,rfl⟩
      · exact ⟨.m036,rfl⟩
    · have c_eq : c = 6 := by omega
      subst c
      exact ⟨.e046,rfl⟩
  · have b_eq : b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases b_eq with rfl | rfl | rfl
    · have c_eq : c = 5 ∨ c = 6 ∨ c = 7 := by omega
      rcases c_eq with rfl | rfl | rfl
      · exact ⟨.o135,rfl⟩
      · exact ⟨.m136,rfl⟩
      · exact ⟨.o137,rfl⟩
    · have c_eq : c = 6 ∨ c = 7 := by omega
      rcases c_eq with rfl | rfl
      · exact ⟨.m146,rfl⟩
      · exact ⟨.m147,rfl⟩
    · have c_eq : c = 7 := by omega
      subst c
      exact ⟨.o157,rfl⟩
  · have b_eq : b = 4 ∨ b = 5 := by omega
    rcases b_eq with rfl | rfl
    · have c_eq : c = 6 ∨ c = 7 := by omega
      rcases c_eq with rfl | rfl
      · exact ⟨.e246,rfl⟩
      · exact ⟨.m247,rfl⟩
    · have c_eq : c = 7 := by omega
      subst c
      exact ⟨.m257,rfl⟩
  · have b_eq : b = 5 := by omega
    subst b
    have c_eq : c = 7 := by omega
    subst c
    exact ⟨.o357,rfl⟩

def profile (c : Chain Nat) : Facets where
  e024 := coeff c Tag.e024.word
  e026 := coeff c Tag.e026.word
  e046 := coeff c Tag.e046.word
  e246 := coeff c Tag.e246.word
  o135 := coeff c Tag.o135.word
  o137 := coeff c Tag.o137.word
  o157 := coeff c Tag.o157.word
  o357 := coeff c Tag.o357.word
  m025 := coeff c Tag.m025.word
  m035 := coeff c Tag.m035.word
  m036 := coeff c Tag.m036.word
  m136 := coeff c Tag.m136.word
  m146 := coeff c Tag.m146.word
  m147 := coeff c Tag.m147.word
  m247 := coeff c Tag.m247.word
  m257 := coeff c Tag.m257.word

theorem from_boundary {c : Chain Nat} (hc : All Legal c) (hb : (Chain.Same (bd c) (zero)))
    (a b : Nat) (f : List Nat → Bool)
    (h : ∀ t : Tag, f t.word = eval (atList [a,b]) (faces t.word)) :
    eval f c = false := by
  have agree : eval f c = eval (fun t => eval (atList [a,b]) (faces t)) c := by
    clear hb
    induction c with
    | zero => rfl
    | gen u =>
      obtain ⟨t,rfl⟩ := complete hc
      exact h t
    | sum u v hu hv => rw [eval,eval,hu hc.1,hv hc.2]
  rw [agree,← eval_faces,hb]
  rfl


theorem profile_closed {c : Chain Nat} (hc : All Legal c) (hb : (Chain.Same (bd c) (zero))) :
    (profile c).Closed := by
  unfold Facets.Closed
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [profile,coeff,cochain_add]
  · apply from_boundary hc hb 0 2
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 0 3
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 0 4
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 0 5
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 0 6
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 1 3
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 1 4
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 1 5
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 1 6
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 1 7
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 2 4
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 2 5
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 2 6
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 2 7
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 3 5
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 3 6
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 3 7
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 4 6
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 4 7
    intro t; cases t <;> rfl
  · apply from_boundary hc hb 5 7
    intro t; cases t <;> rfl


inductive Kind where
  | even
  | odd
  | mixed
  deriving DecidableEq

def Tag.kind : Tag → Kind
  | .e024 => .even
  | .e026 => .even
  | .e046 => .even
  | .e246 => .even
  | .o135 => .odd
  | .o137 => .odd
  | .o157 => .odd
  | .o357 => .odd
  | .m025 => .mixed
  | .m035 => .mixed
  | .m036 => .mixed
  | .m136 => .mixed
  | .m146 => .mixed
  | .m147 => .mixed
  | .m247 => .mixed
  | .m257 => .mixed

def readAt (p : Facets) : Tag → Bool
  | .e024 => p.e024
  | .e026 => p.e026
  | .e046 => p.e046
  | .e246 => p.e246
  | .o135 => p.o135
  | .o137 => p.o137
  | .o157 => p.o157
  | .o357 => p.o357
  | .m025 => p.m025
  | .m035 => p.m035
  | .m036 => p.m036
  | .m136 => p.m136
  | .m146 => p.m146
  | .m147 => p.m147
  | .m247 => p.m247
  | .m257 => p.m257

theorem profile_value (c : Chain Nat) (t : Tag) :
    readAt (profile c) t = coeff c t.word := by cases t <;> rfl

theorem mixed_value {p : Facets} (hp : p.Closed) (t : Tag) (m : t.kind = .mixed) :
    readAt p t = p.m025 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,_⟩ := p.closed_normal_form hp
  cases t <;> simp [Tag.kind] at m <;>
    simp only [readAt,← h1,← h2,← h3,← h4,← h5,← h6,← h7]

private theorem xor_eq {x y : Bool} (h : (x ^^ y) = false) : x = y := by
  cases x <;> cases y <;> simp_all

theorem pure_values {p : Facets} (hp : p.Closed) (hm : p.m025 = false) (t : Tag) :
    readAt p t = match t.kind with
      | .mixed => false
      | .even => p.e024
      | .odd => p.o135 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,e1,e2,o1,o2,he,ho⟩ := p.closed_normal_form hp
  have e3 := xor_eq (he.trans hm)
  have o3 := xor_eq (ho.trans hm)
  cases t <;> simp only [readAt,Tag.kind,← h1,← h2,← h3,← h4,← h5,← h6,← h7,
    ← e1, ← e2, ← o1, ← o2, ← e3, ← o3, hm]

theorem profile_detect {c : Chain Nat} (hc : All Legal c) (hb : (Chain.Same (bd c) (zero)))
    (hne : ¬(Chain.Same (c) (zero))) :
    ∃ k : Kind, ∀ t : Tag, t.kind = k → coeff c t.word = true := by
  have hp := profile_closed hc hb
  cases hm : (profile c).m025 with
  | true =>
    exact ⟨.mixed,fun t ht => (profile_value c t).symm.trans
      ((mixed_value hp t ht).trans hm)⟩
  | false =>
    have v (t : Tag) := (profile_value c t).symm.trans (pure_values hp hm t)
    cases he : (profile c).e024 with
    | true =>
      refine ⟨.even,?_⟩
      intro t ht
      exact (v t).trans (by rw [ht]; exact he)
    | false =>
      cases ho : (profile c).o135 with
      | true =>
        refine ⟨.odd,?_⟩
        intro t ht
        exact (v t).trans (by rw [ht]; exact ho)
      | false =>
        apply False.elim
        apply hne
        apply zero_chain hc
        intro s hs
        obtain ⟨t,rfl⟩ := complete hs
        apply (v t).trans
        cases t.kind <;> simp [he,ho]

/-- A genuine nonzero cycle over the eight temporal labels forces all
four even labels or all four odd labels at a common supporting star. -/
theorem pure_or_mixed {c : Chain Nat} (hc : All Legal c) (hb : (Chain.Same (bd c) (zero)))
    (hne : ¬(Chain.Same (c) (zero))) (P : Nat → Prop) (hP : All (fun s => ∀ v ∈ s, P v) c) :
    (P 0 ∧ P 2 ∧ P 4 ∧ P 6) ∨ (P 1 ∧ P 3 ∧ P 5 ∧ P 7) := by
  obtain ⟨k,hk⟩ := profile_detect hc hb hne
  have take (t : Tag) (ht : t.kind = k) (j : Nat) (hj : j ∈ t.word) : P j :=
    detected hP (hk t ht) j hj
  cases k with
  | even =>
    exact .inl ⟨take .e024 rfl 0 (by decide), take .e024 rfl 2 (by decide),
      take .e024 rfl 4 (by decide), take .e026 rfl 6 (by decide)⟩
  | odd =>
    exact .inr ⟨take .o135 rfl 1 (by decide), take .o135 rfl 3 (by decide),
      take .o135 rfl 5 (by decide), take .o137 rfl 7 (by decide)⟩
  | mixed =>
    exact .inl ⟨take .m025 rfl 0 (by decide), take .m025 rfl 2 (by decide),
      take .m146 rfl 4 (by decide), take .m146 rfl 6 (by decide)⟩


/-- A nonzero mixed coordinate forces every temporal label, not only a
pure subfamily. Label 0 here means both physical endpoints at 0 and 8. -/
theorem all_eight {c : Chain Nat} (hc : All Legal c) (hb : (Chain.Same (bd c) (zero)))
    (ht : (profile c).m025 = true) (P : Nat → Prop)
    (hP : All (fun s => ∀ v ∈ s, P v) c) :
    P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 := by
  have m (t : Tag) (hk : t.kind = .mixed) :
      ∀ v ∈ t.word, P v :=
    detected hP ((profile_value c t).symm.trans
      ((mixed_value (profile_closed hc hb) t hk).trans ht))
  exact ⟨m .m025 rfl 0 (by decide), m .m136 rfl 1 (by decide),
    m .m025 rfl 2 (by decide), m .m035 rfl 3 (by decide), m .m146 rfl 4 (by decide),
    m .m025 rfl 5 (by decide), m .m036 rfl 6 (by decide), m .m147 rfl 7 (by decide)⟩

def Kind.rep : Kind → Tag
  | .even => .e024
  | .odd => .o135
  | .mixed => .m025

theorem Kind.rep_kind (k : Kind) : k.rep.kind = k := by cases k <;> rfl

/-- A global choice of one nonzero scalar charge simultaneously shared
by all triangles of the chosen kind. Choosing a potentially different
kind on each test would not suffice. -/
theorem global_kind {U : Type} (p : U → Facets) (hc : ∀ u, (p u).Closed)
    (hne : ∃ u t, readAt (p u) t = true) :
    ∃ k : Kind, (∃ u, readAt (p u) k.rep = true) ∧
      ∀ u t, t.kind = k → readAt (p u) t = readAt (p u) k.rep := by
  by_cases h : ∃ u, (p u).m025 = true
  · exact ⟨.mixed,h,fun u t h' => mixed_value (hc u) t h'⟩
  have hm (u : U) : (p u).m025 = false := by
    cases g : (p u).m025 with
    | false => rfl
    | true => exact False.elim (h ⟨u,g⟩)
  have eq (u : U) (t r : Tag) (he : t.kind = r.kind) :
      readAt (p u) t = readAt (p u) r := by
    rw [pure_values (hc u) (hm u) t,pure_values (hc u) (hm u) r,he]
  obtain ⟨v,t,ht⟩ := hne
  exact ⟨t.kind,⟨v,(eq v _ t t.kind.rep_kind).trans ht⟩,
    fun u a ha => eq u a t.kind.rep (ha.trans t.kind.rep_kind.symm)⟩

/-- The 16 triangle coordinates separate every legal chain, even before
its boundary has been checked. -/
theorem zero_iff {c : Chain Nat} (hc : All Legal c) :
    (Chain.Same (c) (zero)) ↔ ∀ t : Tag, readAt (profile c) t = false := by
  constructor
  · intro he t
    rw [profile_value]
    exact he (atList _)
  · intro h
    apply zero_chain hc
    intro s hs
    obtain ⟨t,rfl⟩ := complete hs
    exact (profile_value c t).symm.trans (h t)

end Incidence
end Erdos188

-- FiniteBridge.lean

/-!
Erdős 188: the mesh-to-charge implication, integrating the affine chain,
carrier, incidence and diagonal-selection modules. Hypotheses record
what must be supplied by geometry: actual face choices, their geometric
lift within each coarse star, a generic point test for finite chains,
and the separation of the two sides of each compact-open carrier cut.
No nonzero charge, global degree or chain noncancellation is assumed.
-/

namespace Erdos188
namespace Bridge

open Chain Incidence Charge Carrier



variable {V U : Type}

def ident (_ : Nat) (s : List V) : Chain V := gen s

def subdiv (b : List V → V) (m k : Nat) (s : List V) :=
  refineN b k m (gen s)

theorem subdiv_lin (b : List V → V) (m k : Nat) (c : Chain V) :
    lin (subdiv b m k) c = refineN b k m c := by
  induction c with
  | zero => exact (refine_zero _ _ _).symm
  | gen t => rfl
  | sum a d ha hd => rw [lin,ha,hd,refine_add]

theorem subdiv_compatible (b : List V → V) (m k : Nat) (s : List V) :
    Compatible ident (subdiv b m) k s := by
  induction k generalizing s with
  | zero =>
    have h (n : Nat) : refineN b 0 n (gen s) = gen s := by
      induction n with
      | zero => rfl
      | succ n ih => rw [refineN,sd_zero,ih]
    rw [Compatible,subdiv,h]
    exact .refl _
  | succ k ih =>
    rw [Compatible]
    refine ⟨?_,?_,(face_control s).imp (fun t _ => ih t)⟩
    · unfold ident
      rw [lin_gen]
      exact .refl _
    · rw [subdiv_lin]
      exact bd_refine b k m (gen s)

theorem hom_id (p : List V → V) (g : Nat → List V → Chain V)
    (c : Chain V) (hc : All (Compatible ident g 3) (bd c)) :
    (Chain.Same (bd (lin (hom p ident g 3) (bd c))) (((Chain.sum (bd c) (lin (g 3) (bd c)))))) := by
  have h := hom_on_cycle p ident g 3 (bd c) hc (bd_bd c)
  have he : lin (ident 3) (bd c) = bd c := lin_gen _
  rw [he] at h
  exact h

/-- Mesh data. For a real application D is the large tetrahedron and
U indexes compact-open tests of the high locus. sel u t records whether
the star point for tetrahedron t belongs to the test u. -/
structure Mesh (V U : Type) where
  D : Chain V
  bary : List V → V
  rounds : Nat
  tip : List V → V
  path : List V → Chain Nat
  face : List V → Chain Nat
  transfer : Nat → List V → Chain V
  sel : U → List V → Bool
  safe : List V → Prop

namespace Mesh

variable (M : Mesh V U)

def grid := refineN M.bary 4 M.rounds M.D

def firstHom := lin (hom M.tip ident (subdiv M.bary M.rounds) 3) (bd M.D)

def secondHom := lin (hom M.tip ident M.transfer 3) (bd M.grid)

def atom (t : List V) := lin M.face (faces t)

def part (u : U) (t : List V) : Chain Nat :=
  if M.sel u t then M.atom t else zero

def total (u : U) : Chain Nat := lin (M.part u) M.grid

def row (w : U × Tag) : Bool := coeff (M.total w.1) w.2.word

def Admissible : Prop :=
  All (fun t => All (fun f => All Legal (M.face f) ∧
    (Chain.Same (bd (M.face f)) (lin M.path (faces f)))) (faces t)) M.grid

theorem first_boundary :
    (Chain.Same (bd M.firstHom) (((Chain.sum (bd M.D) (bd M.grid))))) := by
  have h : All (Compatible ident (subdiv M.bary M.rounds) 3) (bd M.D) := by
    generalize bd M.D = c
    induction c with
    | zero => trivial
    | gen a => exact subdiv_compatible _ _ _ a
    | sum u v hu hv => exact ⟨hu,hv⟩
  apply (hom_id M.tip _ M.D h).trans
  rw [subdiv_lin]
  exact (Same.refl _).add (bd_refine _ _ _ _).symm

theorem cycle_total (h : M.Admissible) (u : U) :
    All Legal (M.total u) ∧ (Chain.Same (bd (M.total u)) (zero)) := by
  have ha : All (fun t => All Legal (M.part u t) ∧ (Chain.Same (bd (M.part u t)) (zero)))
      M.grid := by
    apply All.imp h
    intro t ht
    unfold part
    cases M.sel u t with
    | false => exact ⟨trivial,.refl _⟩
    | true =>
      have hb := face_cycle M.path M.face (gen t) (ht.imp (fun _ he => he.2))
      exact ⟨ht.linear (fun _ he => he.1),hb⟩
  unfold total
  refine ⟨ha.linear (fun _ x => x.1),?_⟩
  clear h
  generalize M.grid = c at ha ⊢
  induction c with
  | zero => exact .refl _
  | gen t => exact ha.2
  | sum a b h₁ h₂ => exact ((h₁ ha.1).add (h₂ ha.2)).trans (add_zero _)

end Mesh

namespace Mesh

variable (M : Mesh V U)

/-- A coherent lift of all the face triangles in a star group. The
correction apex need only respect face restrictions on vertical chains.
For example one can use lineTip and vertical_face. -/
def Star (g : Chain V) : Prop :=
  ∃ (lift : List Nat → Chain V) (line : List V → Chain V) (p : List V → V),
    All (fun t => (Chain.Same (M.transfer 3 t) (((Chain.sum (lin lift (M.face t)) (line t)))))) (bd g) ∧
    All (fun t => All (fun r => p r = p t) (faces t)) (lin line (bd g)) ∧
    All (fun t => M.safe (p t :: t)) (lin line (bd g))

/-- The three kinds of groups of §4.2: far away; a coherent zero group;
or a coherent group carrying exactly one of the finitely many tests.
The decomposition need only be true as an equality of mod-two chains. -/
def Group (windows : List U) (g : Chain V) : Prop :=
  All (fun t => (Chain.Same (bd (M.transfer 3 t)) (lin (M.transfer 2) (faces t)))) (bd g) ∧
  ((∃ p : V, All (fun t => M.safe (p :: t)) (lin (M.transfer 3) (bd g))) ∨
    (M.Star g ∧ ((Chain.Same (lin M.face (bd g)) (zero)) ∨
      ∃ u ∈ windows, (Chain.Same (lin M.face (bd g)) (M.total u)))))

/-- Generic point test in the large tetrahedron, on a *finite* list of
vertices. It may depend on Z. The Boolean condition for a five-entry
list follows from Chain.deletion_parity. -/
def PointTest : Prop :=
  ∀ Z, All M.safe Z → ∃ (p : V) (f : List V → Bool),
    All (fun t => eval f (faces (p :: t)) = false)
      ((Chain.sum (((Chain.sum (((Chain.sum (M.D) (M.firstHom)))) (M.secondHom)))) (Z))) ∧
    eval f M.D = true ∧ eval f M.firstHom = false ∧ eval f M.secondHom = false ∧
    eval f Z = false

def TopData (windows : List U) : Prop :=
  All (Compatible ident M.transfer 3) (bd M.grid) ∧ M.PointTest ∧
  ∃ groups : List (Chain V), (Chain.Same (groups.foldr Chain.sum zero) (M.grid)) ∧
    ∀ g ∈ groups, M.Group windows g

theorem nonzero {windows : List U} (data : M.TopData windows) :
    ∃ u ∈ windows, ¬(Chain.Same (M.total u) (zero)) := by
  obtain ⟨hc,pt,groups,hs,hg⟩ := data
  have hY := hom_id M.tip M.transfer M.grid hc
  obtain ⟨g,hg',bad⟩ := top_detect M.D M.grid M.firstHom M.secondHom
    (M.transfer 3) M.first_boundary hY pt groups hs
  obtain ⟨paths,far | ⟨star,id'⟩⟩ := hg g hg'
  · obtain ⟨p,hp⟩ := far
    exact False.elim (bad (fill_far _ _ _ p paths hp))
  · obtain ⟨lift,line,p,hd,hl,hv⟩ := star
    have nz : ¬(Chain.Same (lin M.face (bd g)) (zero)) :=
      fun hz => bad (fill_group g _ _ line M.face lift p paths hd hz hl hv)
    rcases id' with hz | ⟨u,hu,eq⟩
    · exact False.elim (nz hz)
    · exact ⟨u,hu,fun x => nz (eq.trans x)⟩

theorem nonzero_coord {windows : List U} (data : M.TopData windows)
    (ha : M.Admissible) : ∃ u ∈ windows, ∃ t : Tag, M.row (u,t) = true := by
  obtain ⟨u,hu,hn⟩ := M.nonzero data
  obtain ⟨leg,cyc⟩ := M.cycle_total ha u
  obtain ⟨k,hk⟩ := profile_detect leg cyc hn
  exact ⟨u,hu,k.rep,hk _ k.rep_kind⟩

def AddOn (a b c : U) : Prop :=
  All (fun t => M.sel c t = (M.sel a t ^^ M.sel b t)) M.grid

theorem coord_eval (u : U) (t : Tag) :
    M.row (u,t) = eval (fun d => M.sel u d && coeff (M.atom d) t.word) M.grid := by
  change eval _ (lin (M.part u) M.grid) = _
  rw [eval_lin]
  apply congrArg (fun f => eval f M.grid)
  funext x
  unfold part
  cases M.sel u x <;> rfl

theorem add_on {a b c : U} (h : M.AddOn a b c) (t : Tag) :
    M.row (c,t) = (M.row (a,t) ^^ M.row (b,t)) := by
  rw [M.coord_eval,M.coord_eval,M.coord_eval,cochain_add]
  apply eval_congr
  apply All.imp h
  intro d hd
  rw [hd]
  cases M.sel a d <;> cases M.sel b d <;> cases coeff (M.atom d) t.word <;> rfl

/-- Locality on a particular compact-open cut. For every ordered face,
mark the witnessing occurrence of this triangle when its carrier is on
the chosen side. In a small enough star the same bit agrees at all
contributing faces, and on tetrahedra of nonzero coefficient it agrees
with the selected side of the star point. -/
def CutData (u : U) (t : Tag) : Prop :=
  ∃ (mark : List V → Bool) (outer : Chain V),
    (Chain.Same (bd M.grid) (outer)) ∧ All (fun f => mark f = false) outer ∧
    All (fun d => ∃ b : Bool,
      All (fun r => mark r = (b && coeff (M.face r) t.word)) (faces d) ∧
      (coeff (M.atom d) t.word = true → b = M.sel u d)) M.grid

theorem cut_zero {u : U} {t : Tag} (data : M.CutData u t) :
    M.row (u,t) = false := by
  obtain ⟨mark,o',bd',out',near'⟩ := data
  rw [M.coord_eval]
  apply cut_cancellation _ o' mark _ bd' out'
  apply near'.imp
  rintro d ⟨b,hb,h⟩
  have eq : (b && coeff (M.atom d) t.word) = eval mark (faces d) :=
    cut_local d M.face (atList t.word) mark b hb
  rw [← eq]
  cases v : coeff (M.atom d) t.word with
  | false => simp
  | true => rw [h v]

end Mesh


def tags : List Tag := [.e024,.e026,.e046,.e246,.o135,.o137,.o157,.o357,.m025,.m035,.m036,.m136,.m146,.m147,.m247,.m257]

theorem tags_all (t : Tag) : t ∈ tags := by cases t <;> decide

def num : Tag → Nat
  | .e024 => 0
  | .e026 => 1
  | .e046 => 2
  | .e246 => 3
  | .o135 => 4
  | .o137 => 5
  | .o157 => 6
  | .o357 => 7
  | .m025 => 8
  | .m035 => 9
  | .m036 => 10
  | .m136 => 11
  | .m146 => 12
  | .m147 => 13
  | .m247 => 14
  | .m257 => 15

def tagAt : Nat → Tag
  | 0 => .e024
  | 1 => .e026
  | 2 => .e046
  | 3 => .e246
  | 4 => .o135
  | 5 => .o137
  | 6 => .o157
  | 7 => .o357
  | 8 => .m025
  | 9 => .m035
  | 10 => .m036
  | 11 => .m136
  | 12 => .m146
  | 13 => .m147
  | 14 => .m247
  | 15 => .m257
  | _ => .e024

theorem num_lt (t : Tag) : num t < 16 := by cases t <;> decide
theorem tagAt_num (t : Tag) : tagAt (num t) = t := by cases t <;> rfl

def pairCode (code : Nat → U) (n : Nat) : U × Tag :=
  (code (n / 16),tagAt (n % 16))

theorem pair_onto {code : Nat → U} (onto : ∀ u, ∃ n, code n = u) :
    ∀ w, ∃ n, pairCode code n = w := by
  rintro ⟨u,t⟩
  obtain ⟨m,rfl⟩ := onto u
  refine ⟨16*m + num t,?_⟩
  have h := num_lt t
  have e : (16*m + num t)/16 = m := by omega
  have r : (16*m + num t) % 16 = num t := by omega
  rw [pairCode,e,r,tagAt_num]

def fibre (x : U × Tag → Bool) (u : U) : Facets where
  e024 := x (u,.e024)
  e026 := x (u,.e026)
  e046 := x (u,.e046)
  e246 := x (u,.e246)
  o135 := x (u,.o135)
  o137 := x (u,.o137)
  o157 := x (u,.o157)
  o357 := x (u,.o357)
  m025 := x (u,.m025)
  m035 := x (u,.m035)
  m036 := x (u,.m036)
  m136 := x (u,.m136)
  m146 := x (u,.m146)
  m147 := x (u,.m147)
  m247 := x (u,.m247)
  m257 := x (u,.m257)

theorem fibre_eval (x : U × Tag → Bool) (u : U) (t : Tag) :
    readAt (fibre x u) t = x (u,t) := by cases t <;> rfl

theorem fibre_eq {x y : U × Tag → Bool} {u : U}
    (h : ∀ t : Tag, x (u,t) = y (u,t)) : fibre x u = fibre y u := by
  simp only [fibre,h]

def tests (u : U) := tags.map (fun t => (u,t))

theorem mem_tests (u : U) (t : Tag) : (u,t) ∈ tests u :=
  List.mem_map.mpr ⟨t,tags_all t,rfl⟩

theorem local_fibre (u : U) : Local (fun x => (fibre x u).Closed) := by
  refine ⟨tests u,?_⟩
  intro x y e hx
  have h : fibre x u = fibre y u := fibre_eq (fun t => e (u,t) (mem_tests u t))
  exact h ▸ hx

theorem row_fibre (M : Mesh V U) (u : U) : fibre M.row u = profile (M.total u) := rfl

/-- Each scalar cut is required only for one triangle kind. The
coordinate universe U is arbitrary and need not have any decidable
equality or enumeration of points of the high locus. -/
def Scalar (add : U → U → U → Prop) (cut : Tag → U → Prop)
    (k : Kind) (μ : U → Bool) : Prop :=
  (∃ u, μ u = true) ∧
  (∀ a b c, add a b c → μ c = (μ a ^^ μ b)) ∧
  (∀ t : Tag, t.kind = k → ∀ u, cut t u → μ u = false)


/-- Main finite-to-limit implication.

The top hypothesis contains the coarse-star grouping and generic-point
geometric tests. The valid hypothesis contains face eligibility and the
local boundary equations. Partition is the pointwise disjoint-union
equation. Separation need hold eventually for each cut separately.
Together these imply a single nonzero additive scalar charge satisfying
every cutting identity of one fixed kind (all mixed, even, or odd faces).
The operations on compact-open sets and the geometry of the real plane
are left as parameters to this theorem. -/
theorem mesh_to_charge (code : Nat → U) (onto : ∀ u, ∃ n, code n = u)
    (M : Nat → Mesh V U) (windows : List U)
    (add : U → U → U → Prop) (cut : Tag → U → Prop)
    (valid : Eventually (fun n => (M n).Admissible))
    (top : Eventually (fun n => (M n).TopData windows))
    (partition : ∀ a b c, add a b c → Eventually (fun n => (M n).AddOn a b c))
    (separated : ∀ t u, cut t u → Eventually (fun n => (M n).CutData u t)) :
    ∃ (k : Kind) (μ : U → Bool), Scalar add cut k μ := by
  let r (w : U × Tag) (n : Nat) := (M n).row w
  obtain ⟨d⟩ := diagonal r (pairCode code) (pair_onto onto)
  have closed (u : U) : (fibre d.value u).Closed := by
    apply d.transfer (local_fibre _)
    apply valid.imp
    intro n hn
    change (fibre (M n).row u).Closed
    rw [row_fibre]
    obtain ⟨al,bd'⟩ := (M n).cycle_total hn u
    exact profile_closed al bd'
  let l := windows.flatMap tests
  have nonzero : Eventually (fun n => ∃ w ∈ l, r w n = true) := by
    apply (valid.and top).imp
    intro n hn
    obtain ⟨u,hu,t,ht⟩ := (M n).nonzero_coord hn.2 hn.1
    exact ⟨(u,t),List.mem_flatMap.mpr ⟨u,hu,mem_tests u t⟩,ht⟩
  obtain ⟨⟨a,b⟩,_,nz⟩ := d.nonzero l nonzero
  have eq : readAt (fibre d.value a) b = true := (fibre_eval _ _ _).trans nz
  obtain ⟨k,⟨w,hw⟩,common⟩ := global_kind _ closed ⟨a,b,eq⟩
  let μ (u : U) := d.value (u,k.rep)
  refine ⟨k,μ,⟨w,(fibre_eval _ _ _).symm.trans hw⟩,?_,?_⟩
  · intro a b c h
    exact d.additive ((partition a b c h).imp (fun n hn => (M n).add_on hn k.rep))
  · intro t ht u hu
    have ez : d.value (u,t) = false :=
      d.prescribed ((separated t u hu).imp (fun n hn => (M n).cut_zero hn))
    exact (fibre_eval d.value u k.rep).symm.trans
      ((common u t ht).symm.trans ((fibre_eval d.value u t).trans ez))

/-- Direct interface to the choice of all eight mixed carriers or one
of the two pure boundary families. -/
theorem charge_obstruction (code : Nat → U) (onto : ∀ u, ∃ n, code n = u)
    (M : Nat → Mesh V U) (windows : List U)
    (add : U → U → U → Prop) (cut : Tag → U → Prop)
    (valid : Eventually (fun n => (M n).Admissible))
    (top : Eventually (fun n => (M n).TopData windows))
    (partition : ∀ a b c, add a b c → Eventually (fun n => (M n).AddOn a b c))
    (separated : ∀ t u, cut t u → Eventually (fun n => (M n).CutData u t))
    (even : ∀ μ, ¬Scalar add cut .even μ)
    (odd : ∀ μ, ¬Scalar add cut .odd μ)
    (mixed : ∀ μ, ¬Scalar add cut .mixed μ) : False := by
  obtain ⟨k,μ,hμ⟩ := mesh_to_charge code onto M windows add cut valid top partition separated
  cases k with
  | even => exact even μ hμ
  | odd => exact odd μ hμ
  | mixed => exact mixed μ hμ

end Bridge
end Erdos188
