import Mathlib

/-!
Adapted from the Apache-2.0 formalization by Ruonan Li and Chuandong Xu,
Counterexamples to the KNRS Conjecture from Subdivisions of K_4
(arXiv:2612.01621v1, github.com/Yazum/knrs-counterexamples).
-/

-- Module 0: Support.Sampling.FiniteGraphProfiles
section KNRSMod0
/-!
# Homomorphism counts and densities of finite ordinary graphs

The count is the cardinality of Mathlib's graph-homomorphism type. The
density divides by the number of all vertex assignments. Hosts are unweighted simple graphs.
-/

open scoped Classical BigOperators

namespace KNRSCounts

variable {V V' W W' U : Type*}

/-- The number of graph homomorphisms; used below for finite vertex types. -/
noncomputable def homCount (F : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card (F →g G)

/-- The fraction of all vertex assignments that are homomorphisms.
For an empty host this uses real division by zero; its boundary values
are recorded explicitly below. -/
noncomputable def homDensity (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (homCount F G : ℝ) / (Nat.card W : ℝ) ^ Nat.card V

/-- Graph homomorphisms are exactly adjacency-preserving vertex assignments. -/
def homEquivAssignments (F : SimpleGraph V) (G : SimpleGraph W) :
    (F →g G) ≃ {f : V → W // ∀ u v, F.Adj u v → G.Adj (f u) (f v)} where
  toFun f := ⟨f, fun _ _ h => f.map_adj h⟩
  invFun f := ⟨f.1, fun h => f.2 _ _ h⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Finite

variable [Fintype V] [Fintype W]

theorem homCount_eq_card (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G = Fintype.card (F →g G) :=
  Nat.card_eq_fintype_card

theorem homCount_pos_iff (F : SimpleGraph V) (G : SimpleGraph W) :
    0 < homCount F G ↔ Nonempty (F →g G) := by
  rw [homCount_eq_card]
  exact Fintype.card_pos_iff

theorem homCount_eq_card_filter (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G =
      (Finset.univ.filter (fun f : V → W => ∀ u v, F.Adj u v → G.Adj (f u) (f v))).card := by
  rw [homCount, Nat.card_congr (homEquivAssignments F G), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem homCount_eq_sum (F : SimpleGraph V) (G : SimpleGraph W) :
    (homCount F G : ℝ) =
      ∑ f : V → W, if (∀ u v, F.Adj u v → G.Adj (f u) (f v)) then 1 else 0 := by
  rw [homCount_eq_card_filter, Finset.sum_boole]

theorem homCount_le_card_pow (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G ≤ Nat.card W ^ Nat.card V := by
  calc
    _ ≤ Nat.card (V → W) := Nat.card_le_card_of_injective
      (fun f : F →g G => (f : V → W)) DFunLike.coe_injective
    _ = _ := Nat.card_fun

omit [Fintype V] [Fintype W] in
theorem homDensity_nonneg (F : SimpleGraph V) (G : SimpleGraph W) :
    0 ≤ homDensity F G := by
  unfold homDensity
  positivity

theorem homDensity_le_one (F : SimpleGraph V) (G : SimpleGraph W) :
    homDensity F G ≤ 1 := by
  have hbound : (homCount F G : ℝ) ≤ (Nat.card W : ℝ) ^ Nat.card V := by
    exact_mod_cast homCount_le_card_pow F G
  exact div_le_one_of_le₀ hbound (by positivity)

theorem homDensity_pos_iff [Nonempty W] (F : SimpleGraph V) (G : SimpleGraph W) :
    0 < homDensity F G ↔ Nonempty (F →g G) := by
  have hden : 0 < (Nat.card W : ℝ) ^ Nat.card V :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  rw [homDensity, div_pos_iff_of_pos_right hden, Nat.cast_pos, homCount_pos_iff]

theorem homDensity_eq_zero_iff [Nonempty W] (F : SimpleGraph V) (G : SimpleGraph W) :
    homDensity F G = 0 ↔ IsEmpty (F →g G) := by
  rw [← not_nonempty_iff, ← homDensity_pos_iff]
  exact ⟨fun h => by rw [h]; exact lt_irrefl 0,
    fun h => le_antisymm (not_lt.mp h) (homDensity_nonneg F G)⟩

end Finite

end KNRSCounts
end KNRSMod0

-- Module 1: Projects.HG.KNRS.Statements
section KNRSMod1
/-! # The finite versions of the two KNRS conjectures

Bradač–Sudakov–Wigderson, arXiv:2406.12418, Definition 1.1 and
Conjectures 1.2 and 1.8. All regularity conditions are imposed on the host.
-/

namespace HG.KNRS
open SimpleGraph KNRSCounts
noncomputable section

variable {V U : Type} [Fintype V] [Fintype U]

def Local (G : SimpleGraph U) (p δ : ℝ) : Prop :=
  ∀ S : Set U, δ * Fintype.card U ≤ S.ncard →
    p * (S.ncard : ℝ)^2 ≤ 2 * ((G.induce S).edgeSet.ncard : ℝ)

def Exceptional (G : SimpleGraph U) (p δ : ℝ) : Set U :=
  {x | ((G.neighborSet x).ncard : ℝ) ∉
    Set.Icc ((p-δ) * Fintype.card U) ((p+δ) * Fintype.card U)}

def NearlyRegular (G : SimpleGraph U) (p δ : ℝ) : Prop :=
  ((Exceptional G p δ).ncard : ℝ) ≤ δ * Fintype.card U

def Bound (H : SimpleGraph V) (reg : Bool) : Prop :=
  ∀ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 → ε ∈ Set.Ioo (0:ℝ) 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Type) [Fintype U] [Nonempty U] (G : SimpleGraph U),
      Local G p δ → (reg = true → NearlyRegular G p δ) →
      p^H.edgeSet.ncard - ε ≤ homDensity H G

def OrdinaryConjecture : Prop := ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Bound H false
def RegularConjecture : Prop := ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Bound H true

def Witnesses (H : SimpleGraph V) (p ε : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (G : SimpleGraph U),
    Local G p δ ∧ NearlyRegular G p δ ∧ homDensity H G < p^H.edgeSet.ncard - ε

def Counterexample (H : SimpleGraph V) : Prop :=
  ∃ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧ Witnesses H p ε

omit [Fintype V] in
theorem Counterexample.refutes {H : SimpleGraph V} (h : Counterexample H) (reg : Bool) :
    ¬Bound H reg := by
  obtain ⟨p,ε,hp,he,hw⟩ := h
  intro hb
  obtain ⟨δ,hδ,hg⟩ := hb p ε hp he
  obtain ⟨U,fi,ne,G,hl,hr,hx⟩ := hw δ hδ
  exact hx.not_ge (hg U G hl (fun _ => hr))

theorem Counterexample.both {H : SimpleGraph V} (h : Counterexample H) :
    ¬OrdinaryConjecture ∧ ¬RegularConjecture :=
  ⟨fun hc => h.refutes false (hc V H),fun hc => h.refutes true (hc V H)⟩

end
end HG.KNRS
end KNRSMod1

-- Module 2: Projects.HG.KNRS.Tetrahedron
section KNRSMod2
/-! # The three matching subdivisions of the tetrahedron

Each original edge has its own summand of internal vertices. The colours of
the four corners are 0,1,0,1. The two edges of length four join like colours.
-/

namespace HG.KNRS.Tetra
open SimpleGraph

abbrev Corner := Fin 4
abbrev Link := Fin 6

def tail : Link → Corner := ![0, 2, 0, 1, 0, 1]
def head : Link → Corner := ![1, 3, 2, 3, 3, 2]
def internal : Link → ℕ := ![2, 2, 3, 3, 4, 4]
def length (e : Link) := internal e + 1

abbrev Node := Corner ⊕ Σ e : Link, Fin (internal e)
abbrev Step := Σ e : Link, Fin (length e)

def inner (e : Link) (i : Fin (internal e)) : Node := .inr ⟨e,i⟩
def src (s : Step) : Node :=
  Fin.cons (α := fun _ => Node) (.inl (tail s.1)) (inner s.1) s.2
def dst (s : Step) : Node :=
  Fin.snoc (α := fun _ => Node) (inner s.1) (.inl (head s.1)) s.2

def edge (s : Step) : Sym2 Node := s(src s, dst s)
def graph := fromEdgeSet (Set.range edge)

def colour : Node → Fin 2
  | .inl v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩
  | .inr ⟨e,i⟩ => ⟨((tail e).val + i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩

theorem opposite : ∀ e : Link, ∀ i : Fin (length e),
    colour (src ⟨e,i⟩) ≠ colour (dst ⟨e,i⟩) := by decide

theorem steps_opposite (s : Step) : colour (src s) ≠ colour (dst s) := opposite s.1 s.2

theorem bipartite : graph.IsBipartite := by
  refine ⟨Coloring.mk colour ?_⟩
  intro v w h
  obtain ⟨s,hs⟩ := ((fromEdgeSet_adj _).mp h).1
  rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact steps_opposite s
  · exact (steps_opposite s).symm

theorem edges : graph.edgeSet = Set.range edge := by
  rw [graph, edgeSet_fromEdgeSet]
  ext z
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨s,rfl⟩ := h
  exact fun he => steps_opposite s (congrArg colour (Sym2.mk_isDiag_iff.mp he))

set_option maxHeartbeats 4000000 in
theorem edge_injective : Function.Injective edge := by
  have h : ∀ e : Link, ∀ i : Fin (length e), ∀ f : Link, ∀ j : Fin (length f),
      (src ⟨e,i⟩ = src ⟨f,j⟩ ∧ dst ⟨e,i⟩ = dst ⟨f,j⟩ ∨
        src ⟨e,i⟩ = dst ⟨f,j⟩ ∧ dst ⟨e,i⟩ = src ⟨f,j⟩) →
          (⟨e,i⟩ : Step) = ⟨f,j⟩ := by decide +kernel
  exact fun s t ht => h s.1 s.2 t.1 t.2 (Sym2.eq_iff.mp ht)

theorem order : Fintype.card Node = 22 := by
  simp only [Node, Corner, Link, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

theorem steps : Fintype.card Step = 24 := by
  simp only [Step, Link, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

theorem size : graph.edgeSet.ncard = 24 := by
  rw [edges, Set.ncard_range_of_injective edge_injective, Nat.card_eq_fintype_card, steps]

open scoped Classical in
theorem edge_prod {M : Type*} [CommMonoid M] (f : Sym2 Node → M) :
    ∏ z ∈ graph.edgeFinset, f z = ∏ s : Step, f (edge s) := by
  symm
  apply Finset.prod_bij (fun s _ => edge s)
  · exact fun s _ => mem_edgeFinset.mpr (by rw [edges]; exact ⟨s,rfl⟩)
  · exact fun _ _ _ _ h => edge_injective h
  · intro b hb
    rw [mem_edgeFinset, edges] at hb
    obtain ⟨s,rfl⟩ := hb
    exact ⟨s,Finset.mem_univ _,rfl⟩
  · exact fun _ _ => rfl

end HG.KNRS.Tetra
end KNRSMod2

-- Module 3: Projects.HG.KNRS.Refinement
section KNRSMod3
/-! # The four refining questions for the 3,4,5 subdivision

The six classes, in order, are corners, the interiors of 3-paths, the
outside and middle of 4-paths, and the outside and middle of 5-paths.
Count all neighbours, then corner neighbours, then neighbours next to
corners, then neighbours at the middle of a 4-path.
-/

namespace HG.KNRS.Tetra
open Finset

abbrev Class := Fin 6
abbrev Round := Fin 4

def layer (e : Link) (i : Fin (internal e)) : Class :=
  if e.val < 2 then 1 else if e.val < 4 then (if i.val = 1 then 3 else 2)
    else if i.val = 0 ∨ i.val = 3 then 4 else 5

def cls : Node → Class
  | .inl _ => 0
  | .inr ⟨e,i⟩ => layer e i

def flag : Round → Class → ℕ :=
  ![![1,1,1,1,1,1], ![1,0,0,0,0,0], ![0,1,1,0,1,0], ![0,0,0,1,0,0]]

def tally : Round → Class → ℕ :=
  ![![3,2,2,2,2,2], ![0,1,1,0,1,0], ![3,1,0,2,0,1], ![0,0,1,0,0,0]]

def readAt (f : Node → ℕ) (x : Node) :=
  ∑ s : Step, ((if src s = x then f (dst s) else 0) +
                (if dst s = x then f (src s) else 0))

set_option maxHeartbeats 4000000 in
theorem tally_correct : ∀ (i : Round) (x : Node),
    readAt (fun y => flag i (cls y)) x = tally i (cls x) := by decide +kernel

theorem flag_determined : ∀ (i : Round) (a b : Class),
    (∀ j : Round, j < i → tally j a = tally j b) → flag i a = flag i b := by decide +kernel

theorem tally_separates : ∀ a b : Class,
    (∀ i, tally i a = tally i b) → a = b := by decide +kernel

theorem tally_bound : ∀ (i : Round) (a : Class), tally i a ≤ 3 := by decide

theorem flag_bound : ∀ (i : Round) (a : Class), flag i a ≤ 1 := by decide

theorem readAt_duality (f : Node → ℕ) (g : Node → ℝ) :
    (∑ s : Step, (g (src s) * f (dst s) + g (dst s) * f (src s))) =
      ∑ x, g x * readAt f x := by
  simp only [readAt,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,mul_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp [mul_add,mul_ite,sum_add_distrib]

end HG.KNRS.Tetra
end KNRSMod3

-- Module 4: Projects.HG.KNRS.RoundScore
section KNRSMod4
/-! # A finite version of the colour scoring argument

For one question, add six for equal old flags. This term is constant on
assignments preserving those flags and covers the largest possible diagonal
defect. The remaining loss is exactly a sum of squares.
-/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

structure Score where
  vertex : Class → ℝ
  pair : Class → Class → ℝ
  symm : ∀ a b, pair a b = pair b a
  diag : ∀ a b, 2 * pair a b ≤ pair a a + pair b b

def Score.total (L : Score) (f : Node → Class) :=
  ∑ x, L.vertex (f x) + ∑ s : Step, L.pair (f (src s)) (f (dst s))

def pairNat (i : Round) (a b : Class) :=
  (if flag i a = flag i b then 6 else 0) +
    2*(tally i a * flag i b + tally i b * flag i a)

theorem pair_sym : ∀ (i : Round) (a b : Class), pairNat i a b = pairNat i b a := by
  decide +kernel

theorem pair_diag : ∀ (i : Round) (a b : Class),
    2 * pairNat i a b ≤ pairNat i a a + pairNat i b b := by decide +kernel

def question (i : Round) : Score where
  vertex a := -(tally i a : ℝ)^2
  pair a b := pairNat i a b
  symm a b := congrArg Nat.cast (pair_sym i a b)
  diag a b := by exact_mod_cast pair_diag i a b

def agrees (n : ℕ) (f : Node → Class) : Prop :=
  ∀ x, ∀ i : Round, i.val < n → tally i (f x) = tally i (cls x)

theorem same_flag (i : Round) {f : Node → Class} (hf : agrees i.val f) (x : Node) :
    flag i (f x) = flag i (cls x) :=
  flag_determined i _ _ fun j hj => hf x j hj

def bonus (i : Round) := ∑ s : Step,
  if flag i (cls (src s)) = flag i (cls (dst s)) then (6:ℝ) else 0

theorem question_total (i : Round) {f : Node → Class} (hf : agrees i.val f) :
    (question i).total f =
      (∑ x, -(tally i (f x) : ℝ)^2) + (bonus i +
        2 * ∑ x, (tally i (f x) : ℝ) * tally i (cls x)) := by
  have hd := readAt_duality (fun x => flag i (cls x)) (fun x => (tally i (f x) : ℝ))
  simp only [tally_correct] at hd
  unfold Score.total
  rw [← hd]
  simp only [question,pairNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_ofNat,same_flag i hf,bonus,sum_add_distrib,mul_sum,mul_add]

theorem question_loss (i : Round) {f : Node → Class} (hf : agrees i.val f) :
    (question i).total cls - (question i).total f =
      ∑ x, ((tally i (f x) : ℝ) - tally i (cls x))^2 := by
  rw [question_total i (f := cls) (fun _ _ _ => rfl), question_total i hf]
  simp only [sub_sq, sum_add_distrib,sum_sub_distrib, ← mul_sum, sum_neg_distrib,
    mul_assoc, ← sq]
  ring

theorem question_refines (i : Round) {f : Node → Class} (hf : agrees i.val f)
    (hn : ¬agrees (i.val + 1) f) : (question i).total f < (question i).total cls := by
  rw [← sub_pos,question_loss i hf]
  apply sum_pos' (fun _ _ => sq_nonneg _)
  by_contra! hh
  apply hn
  intro x j hj
  by_cases hj' : j.val < i.val
  · exact hf x j hj'
  have he : j = i := Fin.ext (by omega)
  subst j
  have hz := hh x (mem_univ x)
  have h0 := le_antisymm hz (sq_nonneg _)
  exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))

end
end HG.KNRS.Tetra
end KNRSMod4

-- Module 5: Projects.HG.KNRS.Pinning
section KNRSMod5
/-! # Strict pinning of the six vertex classes

Combine each exact square loss with a sufficiently large multiple of the
previous score. The finite multiplier is explicit. We add no identity matrix.
-/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

def Score.combine (P Q : Score) (r : ℝ) (hr : 0 < r) : Score where
  vertex a := r * P.vertex a + Q.vertex a
  pair a b := r * P.pair a b + Q.pair a b
  symm a b := by rw [P.symm a b, Q.symm a b]
  diag a b := by linarith [mul_le_mul_of_nonneg_left (P.diag a b) hr.le, Q.diag a b]

theorem Score.combine_total (P Q : Score) (r : ℝ) (hr : 0 < r) (f : Node → Class) :
    (P.combine Q r hr).total f = r * P.total f + Q.total f := by
  simp only [total, combine, sum_add_distrib, ← mul_sum]
  ring

theorem priority (P Q : Score) :
    ∃ r : ℝ, 0 < r ∧ ∀ f, P.total f < P.total cls →
      r * P.total f + Q.total f < r * P.total cls + Q.total cls := by
  let cost (f : Node → Class) : ℝ := (Q.total f - Q.total cls) / (P.total cls - P.total f)
  have hfin : (Set.range cost).Finite := Set.finite_range cost
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨max 1 (M + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro f hf
  have hle : cost f ≤ M := hM ⟨f, rfl⟩
  have hk : cost f < max 1 (M + 1) :=
    lt_of_le_of_lt hle (lt_of_lt_of_le (lt_add_one M) (le_max_right _ _))
  have ht := (div_lt_iff₀ (sub_pos.mpr hf)).mp hk
  linarith

def Refines (P : Score) (n : ℕ) : Prop :=
  ∀ f, (agrees n f → P.total f = P.total cls) ∧
    (¬ agrees n f → P.total f < P.total cls)

theorem Refines.next {P : Score} (i : Round) (hp : Refines P i.val) :
    ∃ R : Score, Refines R (i.val + 1) := by
  obtain ⟨r,hr,hprior⟩ := priority P (question i)
  refine ⟨P.combine (question i) r hr, ?_⟩
  intro f
  rw [Score.combine_total,Score.combine_total]
  constructor
  · intro h
    have h' : agrees i.val f := fun x j hj => h x j (by omega)
    have he (x : Node) : tally i (f x) = tally i (cls x) := h x i (by omega)
    have hq := question_loss i h'
    simp only [he,sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero] at hq
    rw [(hp f).1 h',sub_eq_zero.mp hq]
  · intro hn
    by_cases h : agrees i.val f
    · rw [(hp f).1 h]
      exact add_lt_add_right (question_refines i h hn) _
    · exact hprior f ((hp f).2 h)

theorem exists_refining (n : ℕ) (hn : n ≤ 4) : ∃ P : Score, Refines P n := by
  induction n with
  | zero =>
    let P : Score := ⟨fun _ => 0,fun _ _ => 0,fun _ _ => rfl,fun _ _ => by norm_num⟩
    refine ⟨P, ?_⟩
    intro f
    exact ⟨fun _ => rfl, fun h => (h (fun _ _ hi => by omega)).elim⟩
  | succ n ih =>
    obtain ⟨P,hp⟩ := ih (by omega)
    exact Refines.next (P := P) ⟨n,hn⟩ hp

def Pins (P : Score) := ∀ f, f ≠ cls → P.total f < P.total cls

theorem pinning : ∃ P : Score, Pins P := by
  obtain ⟨P,hP⟩ := exists_refining 4 le_rfl
  refine ⟨P, fun f hf => (hP f).2 ?_⟩
  intro h
  exact hf (funext fun x => tally_separates _ _ (fun i => h x i i.isLt))

end
end HG.KNRS.Tetra
end KNRSMod5

-- Module 6: Projects.HG.KNRS.Roles
section KNRSMod6
/-! # The role dichotomy for the corner labels

Number the corners by the two-bit numbers and use the three nonzero XOR
differences as colours. The index of a face is the corner it omits.
-/

namespace HG.KNRS.Tetra
open Finset

abbrev Hue := Fin 3
def hue : Link → Hue := ![0,0,1,1,2,2]
def port : Corner → Hue → Link :=
  ![![0,2,4], ![0,3,5], ![1,2,5], ![1,3,4]]
def translate : Corner → Corner → Corner :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]
def move (b : Corner) (e : Link) := port (translate b (tail e)) (hue e)
def dual : Link → Link := ![1,0,3,2,5,4]

def outgoing (v : Corner) (i : Hue) : Bool := decide (tail (port v i) = v)

theorem port_hue : ∀ v i, hue (port v i) = i := by decide
theorem port_tail : ∀ e, port (tail e) (hue e) = e := by decide
theorem port_head : ∀ e, port (head e) (hue e) = e := by decide
theorem port_ends : ∀ v i, v = tail (port v i) ∨ v = head (port v i) := by decide
theorem port_distinct : ∀ e, tail e ≠ head e := by decide
theorem port_sign : ∀ v w i, port v i = port w i →
    (outgoing v i = outgoing w i ↔ v = w) := by decide +kernel

theorem translate_zero : ∀ b, translate b 0 = b := by decide
theorem translate_inv : ∀ b v, translate b (translate b v) = v := by decide
theorem translate_ne : ∀ b, translate b 0 ≠ translate b 1 := by decide
theorem move_head : ∀ b e, port (translate b (head e)) (hue e) = move b e := by decide
theorem move_inv : ∀ b e, move b (move b e) = e := by decide
theorem move_hue : ∀ b e, hue (move b e) = hue e := by decide
theorem move_dual : ∀ b e, dual (move b e) = move b (dual e) := by decide
theorem move_ends : ∀ b e,
    (translate b (tail e) = tail (move b e) ∧ translate b (head e) = head (move b e)) ∨
    (translate b (tail e) = head (move b e) ∧ translate b (head e) = tail (move b e)) := by
  decide +kernel

def roles (r : Corner → Corner) : Prop :=
  ∀ e, port (r (tail e)) (hue e) = port (r (head e)) (hue e)

theorem translation_roles (b : Corner) : roles (translate b) :=
  fun e => (move_head b e).symm

theorem translation_change (b : Corner) (e : Link) :
    translate b (tail e) ≠ translate b (head e) := by
  intro h
  have he := congrArg (translate b) h
  rw [translate_inv,translate_inv] at he
  exact port_distinct e he

set_option maxHeartbeats 2500000 in
theorem roles_dichotomy {r : Corner → Corner} (h : roles r) :
    r = translate (r 0) ∨ r = fun _ => r 0 := by
  have key : ∀ a b c d : Corner,
      (∀ e, port (![a,b,c,d] (tail e)) (hue e) = port (![a,b,c,d] (head e)) (hue e)) →
      (∀ v : Corner, ![a,b,c,d] v = translate a v) ∨ (∀ v : Corner, ![a,b,c,d] v = a) := by
    decide +kernel
  have hr : ![r 0,r 1,r 2,r 3] = r := by
    funext i
    fin_cases i <;> rfl
  have hk := key (r 0) (r 1) (r 2) (r 3)
  rw [hr] at hk
  exact (hk h).imp (fun h₁ => funext h₁) (fun h₂ => funext h₂)

def roleEquiv (b : Corner) : Corner ≃ Corner :=
  ⟨translate b,translate b,translate_inv b,translate_inv b⟩
def linkEquiv (b : Corner) : Link ≃ Link :=
  ⟨move b,move b,move_inv b,move_inv b⟩

end HG.KNRS.Tetra
end KNRSMod6

-- Module 7: Projects.HG.KNRS.Conservation
section KNRSMod7
/-! # Oriented conservation and the two ranks of the flow constraints

The three outward currents at a corner are x,y,-x-y. A translation makes
the two outward currents opposite at every link. A constant role makes
them equal. Explicit inverse charts exhibit the dimensions three and two.
-/

namespace HG.KNRS.Tetra
open Finset

abbrev Currents (F : Type) := Corner → F × F
variable {F : Type} [Field F]

def current (c : F × F) : Hue → F := ![c.1,c.2,-c.1-c.2]

theorem balanced (c : F × F) : ∑ i, current c i = 0 := by
  simp [current, Fin.sum_univ_succ]

def label (r : Corner) (c : F × F) (i : Hue) : F :=
  if outgoing r i then current c i else -current c i

theorem balance_label (r : Corner) (c : F × F) :
    ∑ i, (if outgoing r i then label r c i else -label r c i) = 0 := by
  refine Eq.trans ?_ (balanced c)
  apply sum_congr rfl
  intro i _
  unfold label
  split <;> simp

def compatible (r : Corner → Corner) (z : Currents F) : Prop :=
  ∀ e, label (r (tail e)) (z (tail e)) (hue e) = label (r (head e)) (z (head e)) (hue e)

def directed (z : Currents F) : Prop :=
  ∀ e, current (z (tail e)) (hue e) = -current (z (head e)) (hue e)
def folded (z : Currents F) : Prop :=
  ∀ e, current (z (tail e)) (hue e) = current (z (head e)) (hue e)

theorem translation_iff (b : Corner) (z : Currents F) :
    compatible (translate b) z ↔ directed z := by
  unfold compatible directed
  apply forall_congr'
  intro e
  have hn := mt (port_sign _ _ _ (translation_roles b e)).mp (translation_change b e)
  unfold label
  cases ha : outgoing (translate b (tail e)) (hue e) <;>
    cases hc : outgoing (translate b (head e)) (hue e) <;>
    simp [ha,hc,neg_eq_iff_eq_neg] at hn ⊢

theorem constant_iff (b : Corner) (z : Currents F) :
    compatible (fun _ => b) z ↔ folded z := by
  unfold compatible folded
  apply forall_congr'
  intro e
  unfold label
  split <;> simp

def freeFlow (a : F × F × F) : Currents F :=
  let x := a.1
  let y := a.2.1
  let z := a.2.2
  ![(x,y),(-x,z),(x+y-z,-y),(-x-y+z,-z)]

theorem free_directed (a : F × F × F) : directed (freeFlow a) := by
  intro e
  fin_cases e <;> simp [freeFlow,current,tail,head,hue] <;> ring

theorem directed_unique {z : Currents F} (h : directed z) :
    freeFlow ((z 0).1,(z 0).2,(z 1).2) = z := by
  have h0 : (z 0).1 = -(z 1).1 := h 0
  have h1 : (z 2).1 = -(z 3).1 := h 1
  have h2 : (z 0).2 = -(z 2).2 := h 2
  have h3 : (z 1).2 = -(z 3).2 := h 3
  have h4 : -(z 0).1 - (z 0).2 = -(-(z 3).1 - (z 3).2) := h 4
  have ha : -(z 0).1 = (z 1).1 := neg_eq_iff_eq_neg.mpr h0
  have hb : -(z 0).2 = (z 2).2 := neg_eq_iff_eq_neg.mpr h2
  have hc : -(z 1).2 = (z 3).2 := neg_eq_iff_eq_neg.mpr h3
  have hd : -(z 0).1 - (z 0).2 + (z 1).2 = (z 3).1 := by linear_combination h4 + h3
  have he : (z 0).1 + (z 0).2 - (z 1).2 = (z 2).1 := by linear_combination -hd - h1
  funext v
  fin_cases v
  · rfl
  · exact Prod.ext ha rfl
  · exact Prod.ext he hb
  · exact Prod.ext hd hc

theorem folded_unique (h2 : (2:F) ≠ 0) {z : Currents F} (h : folded z) :
    (fun _ : Corner => z 0) = z := by
  have f0 : (z 0).1 = (z 1).1 := h 0
  have f1 : (z 2).1 = (z 3).1 := h 1
  have f2 : (z 0).2 = (z 2).2 := h 2
  have f3 : (z 1).2 = (z 3).2 := h 3
  have f4 : -(z 0).1 - (z 0).2 = -(z 3).1 - (z 3).2 := h 4
  have f5 : -(z 1).1 - (z 1).2 = -(z 2).1 - (z 2).2 := h 5
  have hx : (z 0).1 = (z 2).1 := by
    apply mul_left_cancel₀ h2
    linear_combination f0 - f1 - f2 - f3 - f4 - f5
  have hy : (z 0).2 = (z 1).2 := by linear_combination -f0 + hx + f5 + f2
  funext v
  fin_cases v
  · rfl
  · exact Prod.ext f0 hy
  · exact Prod.ext hx f2
  · exact Prod.ext (hx.trans f1) (hy.trans f3)

def directedEquiv (b : Corner) : (F × F × F) ≃ {z : Currents F // compatible (translate b) z} where
  toFun a := ⟨freeFlow a, (translation_iff _ _).mpr (free_directed a)⟩
  invFun z := ((z.val 0).1,(z.val 0).2,(z.val 1).2)
  left_inv _ := rfl
  right_inv z := Subtype.ext (directed_unique ((translation_iff _ _).mp z.property))

def foldedEquiv (h2 : (2:F) ≠ 0) (b : Corner) :
    (F × F) ≃ {z : Currents F // compatible (fun _ => b) z} where
  toFun a := ⟨fun _ => a,fun _ => rfl⟩
  invFun z := z.val 0
  left_inv _ := rfl
  right_inv z := Subtype.ext (folded_unique h2 ((constant_iff _ _).mp z.property))

theorem directed_count [Fintype F] (b : Corner) :
    Nat.card {z : Currents F // compatible (translate b) z} = Fintype.card F ^ 3 := by
  rw [← Nat.card_congr (directedEquiv b),Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_prod]
  ring

theorem folded_count [Fintype F] (h2 : (2:F) ≠ 0) (b : Corner) :
    Nat.card {z : Currents F // compatible (fun _ => b) z} = Fintype.card F ^ 2 := by
  rw [← Nat.card_congr (foldedEquiv h2 b),Nat.card_eq_fintype_card,Fintype.card_prod,sq]

end HG.KNRS.Tetra
end KNRSMod7

-- Module 8: Projects.HG.KNRS.Types
section KNRSMod8
/-! # Port types, folded half-path positions and edge tags -/

namespace HG.KNRS.Tetra
open Finset

abbrev Long := {e : Link // hue e ≠ 0}
abbrev Spin (F : Type) := Corner × F × F
abbrev Wire (F : Type) := Link × F
abbrev Tube (F : Type) := Long × F
abbrev Atom (F : Type) := Spin F ⊕ Wire F ⊕ Tube F
abbrev Tag (F : Type) := (Spin F × Hue) ⊕ Tube F

variable {F : Type}

def outerClass : Hue → Class := ![1,2,4]
def deepClass : Hue → Class := ![1,3,5]

def core (x : Spin F) : Atom F := .inl x
def near (w : Wire F) : Atom F := .inr (.inl w)
def deep (w : Tube F) : Atom F := .inr (.inr w)
def wireOf (w : Tube F) : Wire F := (w.1.val,w.2)

def kind : Atom F → Class
  | .inl _ => 0
  | .inr (.inl w) => outerClass (hue w.1)
  | .inr (.inr w) => deepClass (hue w.1.val)

def isDeep (c : Class) : Bool := decide (c = 3 ∨ c = 5)
def atHue : Class → Hue := ![0,0,1,1,2,2]
def serves (i : Hue) (c : Class) : Prop := c = 0 ∨ atHue c = i

theorem outer_props : ∀ i, outerClass i ≠ 0 ∧ atHue (outerClass i) = i ∧
    isDeep (outerClass i) = false := by decide
theorem deep_props : ∀ i, deepClass i ≠ 0 ∧ atHue (deepClass i) = i ∧
    (i ≠ 0 → isDeep (deepClass i) = true ∧ deepClass i ≠ outerClass i) := by decide

theorem layer_props : ∀ e, ∀ j : Fin (internal e), layer e j = outerClass (hue e) ∨
    (hue e ≠ 0 ∧ layer e j = deepClass (hue e)) := by decide +kernel

theorem core_iff (a : Atom F) : kind a = 0 ↔ ∃ x, a = core x := by
  rcases a with x | w | w
  · exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩
  · exact iff_of_false (outer_props _).1 (by simp [core])
  · exact iff_of_false (deep_props _).1 (by simp [core])

def place (c : Class) (w : Wire F) : Atom F :=
  if h : hue w.1 ≠ 0 ∧ isDeep c = true then deep (⟨w.1,h.1⟩,w.2) else near w

theorem place_outer (w : Wire F) : place (outerClass (hue w.1)) w = near w := by
  simp [place,(outer_props _).2.2]

theorem place_deep (w : Tube F) :
    place (deepClass (hue w.1.val)) (wireOf w) = deep w := by
  simp [place,wireOf,w.1.property,((deep_props _).2.2 w.1.property).1]

variable [Field F]

def outlet (x : Spin F) (i : Hue) : Wire F := (port x.1 i, label x.1 x.2 i)
def readWire (i : Hue) : Atom F → Wire F
  | .inl x => outlet x i
  | .inr (.inl w) => w
  | .inr (.inr w) => wireOf w

theorem read_place (i : Hue) (c : Class) (w : Wire F) : readWire i (place c w) = w := by
  unfold place
  split <;> rfl

theorem restore (i : Hue) (a : Atom F) (ha : kind a ≠ 0) :
    place (kind a) (readWire i a) = a := by
  rcases a with x | w | w
  · exact (ha rfl).elim
  · exact place_outer w
  · exact place_deep w

def left : Tag F → Atom F
  | .inl t => core t.1
  | .inr w => near (wireOf w)
def right : Tag F → Atom F
  | .inl t => near (outlet t.1 t.2)
  | .inr w => deep w
def owner : Tag F → Link
  | .inl t => port t.1.1 t.2
  | .inr w => w.1.val

def joins (a b : Atom F) (t : Tag F) : Prop :=
  (a = left t ∧ b = right t) ∨ (a = right t ∧ b = left t)

def allowed (a b : Atom F) := a = b ∨ ∃ t, joins a b t

theorem allowed_symm {a b : Atom F} (h : allowed a b) : allowed b a := by
  rcases h with h|⟨t,h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨t,h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩

theorem different (t : Tag F) : kind (left t) ≠ kind (right t) := by
  rcases t with ⟨x,i⟩|w
  · exact (outer_props _).1.symm
  · exact ((deep_props _).2.2 w.1.property).2.symm

theorem tag_reads (i : Hue) (t : Tag F) (hl : serves i (kind (left t)))
    (hr : serves i (kind (right t))) :
    readWire i (left t) = readWire i (right t) ∧
      (readWire i (left t)).1 = owner t := by
  rcases t with ⟨x,j⟩|w
  · change serves i (outerClass (hue (port x.1 j))) at hr
    rw [port_hue] at hr
    have he : j = i := (outer_props j).2.1.symm.trans (hr.resolve_left (outer_props j).1)
    subst j
    exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem allowed_read {a b : Atom F} (i : Hue) (h : allowed a b)
    (ha : serves i (kind a)) (hb : serves i (kind b)) : readWire i a = readWire i b := by
  rcases h with rfl|⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · rfl
  · exact (tag_reads i t ha hb).1
  · exact (tag_reads i t hb ha).1.symm

end HG.KNRS.Tetra
end KNRSMod8

-- Module 9: Projects.HG.KNRS.Paths
section KNRSMod9
/-! # What is carried along each path -/

namespace HG.KNRS.Tetra
open Finset

theorem step_shape : ∀ (e : Link) (i : Fin (length e)),
    (src ⟨e,i⟩ = .inl (tail e) ∧
      ∃ j, dst ⟨e,i⟩ = inner e j ∧ layer e j = outerClass (hue e)) ∨
    (dst ⟨e,i⟩ = .inl (head e) ∧
      ∃ j, src ⟨e,i⟩ = inner e j ∧ layer e j = outerClass (hue e)) ∨
    (∃ j k, src ⟨e,i⟩ = inner e j ∧ dst ⟨e,i⟩ = inner e k) := by
  decide +kernel

theorem serves_inner (e : Link) (j : Fin (internal e)) : serves (hue e) (cls (inner e j)) := by
  right
  change atHue (layer e j) = hue e
  rcases layer_props e j with h|⟨_,h⟩
  · rw [h,(outer_props _).2.1]
  · rw [h,(deep_props _).2.1]

theorem serves_step (s : Step) :
    serves (hue s.1) (cls (src s)) ∧ serves (hue s.1) (cls (dst s)) := by
  obtain ⟨e,i⟩ := s
  rcases step_shape e i with ⟨h,j,k,_⟩|⟨h,j,k,_⟩|⟨j,l,h,k⟩
  · rw [h,k]
    exact ⟨Or.inl rfl, serves_inner _ _⟩
  · rw [h,k]
    exact ⟨serves_inner _ _, Or.inl rfl⟩
  · rw [h,k]
    exact ⟨serves_inner _ _, serves_inner _ _⟩

theorem layer_ne_zero (e : Link) (j : Fin (internal e)) : layer e j ≠ 0 := by
  rcases layer_props e j with h|⟨_,h⟩
  · rw [h]
    exact (outer_props _).1
  · rw [h]
    exact (deep_props _).1

theorem src0 (e : Link) : src ⟨e,(0 : Fin (internal e+1))⟩ = .inl (tail e) := rfl

theorem src_succ (e : Link) (i : Fin (internal e)) : src ⟨e,i.succ⟩ = inner e i := by
  simp [src,Fin.cons_succ]
theorem dst_cast (e : Link) (i : Fin (internal e)) : dst ⟨e,i.castSucc⟩ = inner e i := by
  simp [dst,Fin.snoc_castSucc]
theorem dst_last (e : Link) : dst ⟨e,Fin.last (internal e)⟩ = .inl (head e) := by
  simp [dst,Fin.snoc_last]

theorem constant_path {Y : Type} (e : Link) (g : Node → Y)
    (h : ∀ i : Fin (length e), g (src ⟨e,i⟩) = g (dst ⟨e,i⟩)) :
    g (.inl (tail e)) = g (.inl (head e)) ∧
    ∀ j : Fin (internal e), g (inner e j) = g (.inl (tail e)) := by
  change ∀ i : Fin (internal e + 1), g (src ⟨e,i⟩) = g (dst ⟨e,i⟩) at h
  have go : ∀ i : Fin (internal e + 1), g (src ⟨e,i⟩) = g (.inl (tail e)) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [src0]
    | succ i ih => rw [src_succ, ← dst_cast, ← h, ih]
  constructor
  · exact (go _).symm.trans ((h (Fin.last (internal e))).trans (congrArg g (dst_last e)))
  · intro j
    rw [← src_succ, go]

variable {F : Type} [Field F]

def Pinned (f : Node → Atom F) := ∀ x, kind (f x) = cls x

def Good (f : Node → Atom F) : Prop := Pinned f ∧ ∀ s, allowed (f (src s)) (f (dst s))

theorem Good.read {f : Node → Atom F} (h : Good f) (e : Link) :
    readWire (hue e) (f (.inl (tail e))) = readWire (hue e) (f (.inl (head e))) ∧
    ∀ j, readWire (hue e) (f (inner e j)) = readWire (hue e) (f (.inl (tail e))) := by
  apply constant_path e (fun v => readWire (hue e) (f v))
  intro i
  apply allowed_read _ (h.2 ⟨e,i⟩)
  · rw [h.1]
    exact (serves_step ⟨e,i⟩).1
  · rw [h.1]
    exact (serves_step ⟨e,i⟩).2

omit [Field F] in
theorem kind_place {e : Link} (w : Wire F) (hw : hue w.1 = hue e) (i : Fin (internal e)) :
    kind (place (layer e i) w) = layer e i := by
  rcases layer_props e i with h | ⟨hne,h⟩
  · rw [h,← hw,place_outer]
    rfl
  · have hh : hue w.1 ≠ 0 := hw ▸ hne
    let z : Tube F := (⟨w.1,hh⟩,w.2)
    rw [h,← hw]
    exact congrArg kind (place_deep z)

theorem allowed_layers {e : Link} (w : Wire F) (hw : hue w.1 = hue e)
    (i j : Fin (internal e)) : allowed (place (layer e i) w) (place (layer e j) w) := by
  by_cases hh : hue w.1 = 0
  · simp only [place,hh,ne_eq,not_true_eq_false,false_and,↓reduceDIte]
    exact Or.inl rfl
  let t : Tag F := .inr (⟨w.1,hh⟩,w.2)
  have he (k : Fin (internal e)) :
      place (layer e k) w = left t ∨ place (layer e k) w = right t := by
    rcases layer_props e k with h | ⟨_,h⟩
    · left
      rw [h,← hw,place_outer]
      rfl
    · right
      rw [h,← hw]
      exact place_deep (⟨w.1,hh⟩,w.2)
  rcases he i with hi|hi <;> rcases he j with hj|hj
  · exact Or.inl (hi.trans hj.symm)
  · exact Or.inr ⟨t,Or.inl ⟨hi,hj⟩⟩
  · exact Or.inr ⟨t,Or.inr ⟨hi,hj⟩⟩
  · exact Or.inl (hi.trans hj.symm)

end HG.KNRS.Tetra
end KNRSMod9

-- Module 10: Projects.HG.KNRS.Assembly
section KNRSMod10
/-! # Recovering an admissible class-preserving map from its corners -/

namespace HG.KNRS.Tetra
open Finset

variable {F : Type} [Field F]

def pin (r : Corner → Corner) (z : Currents F) (v : Corner) : Spin F := (r v,z v)

def along (r : Corner → Corner) (z : Currents F) (e : Link) :=
  outlet (pin r z (tail e)) (hue e)

theorem along_hue (r : Corner → Corner) (z : Currents F) (e : Link) :
    hue (along r z e).1 = hue e := port_hue _ _

def assemble (r : Corner → Corner) (z : Currents F) : Node → Atom F
  | .inl v => core (pin r z v)
  | .inr ⟨e,i⟩ => place (layer e i) (along r z e)

theorem pinned_assemble (r : Corner → Corner) (z : Currents F) : Pinned (assemble r z) := by
  rintro (v | ⟨e,i⟩)
  · rfl
  · exact kind_place _ (along_hue r z e) i

theorem good_assemble {r : Corner → Corner} {z : Currents F}
    (hr : roles r) (hz : compatible r z) : Good (assemble r z) := by
  refine ⟨pinned_assemble r z,?_⟩
  rintro ⟨e,i⟩
  have ho (j : Fin (internal e)) (hj : layer e j = outerClass (hue e)) :
      assemble r z (inner e j) = near (along r z e) := by
    change place (layer e j) _ = _
    rw [hj,← along_hue r z e]
    exact place_outer _
  rcases step_shape e i with ⟨h,j,h',hj⟩|⟨h,j,h',hj⟩|⟨j,k,h,h'⟩
  · rw [h,h',ho j hj]
    exact Or.inr ⟨.inl (pin r z (tail e),hue e),Or.inl ⟨rfl,rfl⟩⟩
  · have he : along r z e = outlet (pin r z (head e)) (hue e) :=
      Prod.ext (hr e) (hz e)
    rw [h,h',ho j hj,he]
    exact Or.inr ⟨.inl (pin r z (head e),hue e),Or.inr ⟨rfl,rfl⟩⟩
  · rw [h,h']
    exact allowed_layers _ (along_hue r z e) _ _

theorem Good.recover {f : Node → Atom F} (h : Good f) :
    ∃ (r : Corner → Corner) (z : Currents F), roles r ∧ compatible r z ∧ f = assemble r z := by
  have hc (v : Corner) : ∃ x, f (.inl v) = core x := (core_iff _).mp (h.1 _)
  choose x hx using hc
  let r (v : Corner) := (x v).1
  let z (v : Corner) := (x v).2
  have he (e : Link) : outlet (x (tail e)) (hue e) = outlet (x (head e)) (hue e) := by
    have he := (h.read e).1
    rw [hx,hx] at he
    exact he
  refine ⟨r,z,fun e => congrArg Prod.fst (he e),fun e => congrArg Prod.snd (he e),?_⟩
  funext u
  rcases u with v|⟨e,i⟩
  · exact hx v
  · have hi : kind (f (inner e i)) = layer e i := h.1 _
    have hw := (h.read e).2 i
    rw [hx] at hw
    change f (inner e i) = place (layer e i) (along r z e)
    have hk := restore (hue e) (f (inner e i)) (hi ▸ layer_ne_zero e i)
    rw [hi,hw] at hk
    exact hk.symm

theorem assemble_inj {r r' : Corner → Corner} {z z' : Currents F}
    (h : assemble r z = assemble r' z') : r = r' ∧ z = z' := by
  have he (v : Corner) : pin r z v = pin r' z' v :=
    Sum.inl.inj (congrFun h (.inl v))
  exact ⟨funext fun v => congrArg Prod.fst (he v),funext fun v => congrArg Prod.snd (he v)⟩

abbrev Live (F : Type) := Corner × F × F × F
abbrev Fold (F : Type) := Corner × F × F

def liveMap (u : Live F) : Node → Atom F := assemble (translate u.1) (freeFlow u.2)
def foldMap (u : Fold F) : Node → Atom F := assemble (fun _ => u.1) (fun _ => u.2)

theorem live_good (u : Live F) : Good (liveMap u) :=
  good_assemble (translation_roles _) ((translation_iff _ _).mpr (free_directed _))
theorem fold_good (u : Fold F) : Good (foldMap u) :=
  good_assemble (fun _ => rfl) (fun _ => rfl)

theorem live_inj : Function.Injective (liveMap (F := F)) := by
  intro u v h
  obtain ⟨hr,hz⟩ := assemble_inj h
  have he := congrFun hr 0
  rw [translate_zero,translate_zero] at he
  exact Prod.ext he (congrArg (fun z : Currents F => ((z 0).1,(z 0).2,(z 1).2)) hz)

theorem fold_inj : Function.Injective (foldMap (F := F)) := by
  intro u v h
  obtain ⟨hr,hz⟩ := assemble_inj h
  exact Prod.ext (congrFun hr 0) (congrFun hz 0)

theorem live_ne_fold (u : Live F) (v : Fold F) : liveMap u ≠ foldMap v := by
  intro h
  have he := (assemble_inj h).1
  exact translate_ne u.1 ((congrFun he 0).trans (congrFun he 1).symm)

theorem good_iff (h2 : (2:F) ≠ 0) (f : Node → Atom F) :
    Good f ↔ (∃ u, f = liveMap u) ∨ (∃ v, f = foldMap v) := by
  constructor
  · intro h
    obtain ⟨r,z,hr,hz,rfl⟩ := h.recover
    rcases roles_dichotomy hr with he | he
    · left
      rw [he] at hz ⊢
      have ht := directed_unique ((translation_iff _ _).mp hz)
      exact ⟨(r 0,(z 0).1,(z 0).2,(z 1).2),congrArg (assemble _) ht.symm⟩
    · right
      rw [he] at hz ⊢
      have ht := folded_unique h2 ((constant_iff _ _).mp hz)
      exact ⟨(r 0,z 0),congrArg (assemble _) ht.symm⟩
  · rintro (⟨u,rfl⟩ | ⟨v,rfl⟩)
    · exact live_good u
    · exact fold_good v

end HG.KNRS.Tetra
end KNRSMod10

-- Module 11: Projects.HG.KNRS.Tags
section KNRSMod11
/-! # Common incident tags in the two-space construction -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F]

def incident (a : Atom F) (t : Tag F) := a = left t ∨ a = right t
def common (a b : Atom F) (t : Tag F) := incident a t ∧ incident b t

theorem common_joins {a b : Atom F} {t : Tag F} (h : common a b t) (hn : a ≠ b) :
    joins a b t := by
  rcases h with ⟨ha|ha,hb|hb⟩
  · exact (hn (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hn (ha.trans hb.symm)).elim

theorem joins_common {a b : Atom F} {t : Tag F} (h : joins a b t) : common a b t := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨Or.inl ha,Or.inr hb⟩
  · exact ⟨Or.inr ha,Or.inl hb⟩

theorem common_allowed {a b : Atom F} {t : Tag F} (h : common a b t) : allowed a b :=
  or_iff_not_imp_left.mpr fun hn => ⟨t,common_joins h hn⟩

theorem identifies {t u : Tag F} (ha : left t = left u) (hb : right t = right u) : t = u := by
  rcases t with ⟨x,i⟩|x <;> rcases u with ⟨y,j⟩|y
  · have h : x = y := Sum.inl.inj ha
    subst y
    have he : port x.1 i = port x.1 j :=
      congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hb))
    have hi := congrArg hue he
    rw [port_hue,port_hue] at hi
    rw [hi]
  · cases ha
  · cases ha
  · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj hb))

theorem no_reverse {t u : Tag F} (ha : left t = right u) (hb : right t = left u) : False := by
  rcases t with ⟨x,i⟩|x <;> rcases u with ⟨y,j⟩|y <;> first | cases ha | cases hb

theorem off_unique {a b : Atom F} (hn : a ≠ b) {t u : Tag F}
    (ht : common a b t) (hu : common a b u) : t = u := by
  rcases common_joins ht hn with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases common_joins hu hn with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · exact identifies (ha.symm.trans hc) (hb.symm.trans hd)
  · exact (no_reverse (ha.symm.trans hc) (hb.symm.trans hd)).elim
  · exact (no_reverse (hb.symm.trans hd) (ha.symm.trans hc)).elim
  · exact identifies (hb.symm.trans hd) (ha.symm.trans hc)

theorem deep_incident (w : Tube F) (t : Tag F) : incident (deep w) t ↔ t = .inr w := by
  rcases t with ⟨x,i⟩|z <;> simp [incident,deep,left,right,near,core,eq_comm]

theorem near_incident (w : Wire F) (hw : hue w.1 = 0) (t : Tag F) :
    incident (near w) t ↔ ∃ x : Spin F, t = .inl (x,0) ∧ outlet x 0 = w := by
  rcases t with ⟨x,i⟩|z
  · constructor
    · intro h
      have he : outlet x i = w := (Sum.inl.inj (Sum.inr.inj
        (h.resolve_left (by intro hh; cases hh)))).symm
      have hi : i = 0 := (port_hue x.1 i).symm.trans ((congrArg (fun z : Wire F => hue z.1) he).trans hw)
      subst i
      exact ⟨x,rfl,he⟩
    · rintro ⟨y,h,hy⟩
      rw [h,← hy]
      exact Or.inr rfl
  · constructor
    · intro h
      have he : w = wireOf z := Sum.inl.inj (Sum.inr.inj
        (h.resolve_right (by intro hh; cases hh)))
      exact (z.1.property ((congrArg (fun z : Wire F => hue z.1) he).symm.trans hw)).elim
    · rintro ⟨y,h,_⟩
      cases h

theorem inner_owner (a : Atom F) (ha : kind a ≠ 0) (t : Tag F) (ht : incident a t)
    (i : Hue) : owner t = (readWire i a).1 := by
  rcases ht with rfl | rfl <;> rcases t with ⟨x,j⟩ | w
  · exact (ha rfl).elim
  all_goals rfl

theorem common_owner {a b : Atom F} {t : Tag F} (ht : common a b t) (i : Hue)
    (ha : serves i (kind a)) (hb : serves i (kind b)) (hi : kind a ≠ 0 ∨ kind b ≠ 0) :
    owner t = (readWire i a).1 := by
  rcases hi with h|h
  · exact inner_owner _ h t ht.1 i
  · rw [allowed_read i (common_allowed ht) ha hb]
    exact inner_owner _ h t ht.2 i

end
end HG.KNRS.Tetra
end KNRSMod11

-- Module 12: Projects.HG.KNRS.CentralTags
section KNRSMod12
/-! # The equal-type step is counted with its full multiplicity -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F]

abbrev both (a b : Atom F) := {t : Tag F // common a b t}

theorem distinct_count {a b : Atom F} (h : allowed a b) (hne : a ≠ b) :
    Nat.card (both a b) = 1 := by
  obtain ⟨t,ht⟩ := h.resolve_left hne
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨t, joins_common ht⟩, fun u => Subtype.ext (off_unique hne u.property (joins_common ht))⟩

theorem deep_count (w : Tube F) : Nat.card (both (deep w) (deep w)) = 1 := by
  have h := (deep_incident w (.inr w)).mpr rfl
  exact Nat.card_eq_one_iff_exists.mpr
    ⟨⟨.inr w,h,h⟩,fun u => Subtype.ext ((deep_incident w _).mp u.property.1)⟩

def spinAt (w : Wire F) (b : Bool × F) : Spin F :=
  if b.1 then (tail w.1,w.2,b.2) else (head w.1,-w.2,b.2)

theorem tail_zero (e : Link) (h : hue e = 0) :
    port (tail e) 0 = e ∧ outgoing (tail e) 0 = true := by
  rw [← h]
  simp [outgoing,port_tail]

theorem head_zero (e : Link) (h : hue e = 0) :
    port (head e) 0 = e ∧ outgoing (head e) 0 = false := by
  rw [← h]
  simp [outgoing,port_head,port_distinct]

theorem spin_outlet (w : Wire F) (hw : hue w.1 = 0) (b : Bool × F) :
    outlet (spinAt w b) 0 = w := by
  rcases b with ⟨_|_,y⟩ <;>
    simp [outlet,spinAt,label,current,(head_zero _ hw).1,(head_zero _ hw).2,
      (tail_zero _ hw).1,(tail_zero _ hw).2]

theorem spin_exists (w : Wire F) (hw : hue w.1 = 0) (x : Spin F) (h : outlet x 0 = w) :
    ∃ b, spinAt w b = x := by
  have he : port x.1 0 = w.1 := congrArg Prod.fst h
  have hx : label x.1 x.2 0 = w.2 := congrArg Prod.snd h
  rcases port_ends x.1 0 with ha|ha <;> rw [he] at ha
  · rw [ha,label,(tail_zero _ hw).2] at hx
    have hc : x.2.1 = w.2 := hx
    exact ⟨(true,x.2.2),Prod.ext ha.symm (Prod.ext hc.symm rfl)⟩
  · rw [ha,label,(head_zero _ hw).2] at hx
    have hc : -x.2.1 = w.2 := hx
    exact ⟨(false,x.2.2),Prod.ext ha.symm (Prod.ext (neg_eq_iff_eq_neg.mpr hc.symm) rfl)⟩

theorem spin_inj (w : Wire F) : Function.Injective (spinAt w) := by
  rintro ⟨_|_,a⟩ ⟨_|_,b⟩ <;>
    simp [spinAt,port_distinct w.1,(port_distinct w.1).symm]

def nearTag (w : Wire F) (hw : hue w.1 = 0) (b : Bool × F) : both (near w) (near w) :=
  let t : Tag F := .inl (spinAt w b,0)
  let h := (near_incident w hw t).mpr ⟨_,rfl,spin_outlet _ hw b⟩
  ⟨t,h,h⟩

theorem near_bijective (w : Wire F) (hw : hue w.1 = 0) : Function.Bijective (nearTag w hw) := by
  constructor
  · intro a b he
    exact spin_inj w (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val he)))
  · rintro ⟨t,ht⟩
    obtain ⟨x,rfl,hx⟩ := (near_incident w hw t).mp ht.1
    obtain ⟨b,rfl⟩ := spin_exists w hw x hx
    exact ⟨b,rfl⟩

theorem near_count [Fintype F] (w : Wire F) (hw : hue w.1 = 0) :
    Nat.card (both (near w) (near w)) = 2 * Fintype.card F := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (near_bijective w hw)),Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_bool]

theorem same_kind : ∀ (e : Link) (i : Fin (length e)),
    cls (src ⟨e,i⟩) = cls (dst ⟨e,i⟩) →
      cls (src ⟨e,i⟩) = 1 ∨ cls (src ⟨e,i⟩) = 5 := by decide +kernel

theorem same_count [Fintype F] (a : Atom F) (ha : kind a = 1 ∨ kind a = 5) :
    Nat.card (both a a) = if kind a = 1 then 2 * Fintype.card F else 1 := by
  have ho : ∀ i, (outerClass i = 1 ∨ outerClass i = 5) → i = 0 := by decide
  have hd : ∀ i, i ≠ 0 → deepClass i ≠ 1 := by decide
  rcases a with x|w|w
  · change (0 : Class) = 1 ∨ (0 : Class) = 5 at ha
    exact (by decide : ¬ ((0 : Class) = 1 ∨ (0 : Class) = 5)) ha |>.elim
  · have hw := ho (hue w.1) ha
    change _ = if outerClass (hue w.1) = 1 then _ else _
    rw [hw,if_pos (by decide)]
    exact near_count w hw
  · change _ = if deepClass (hue w.1.val) = 1 then _ else _
    rw [if_neg (hd _ w.1.property)]
    exact deep_count w

def multiplicity (F : Type) [Fintype F] (s : Step) :=
  if cls (src s) = cls (dst s) ∧ cls (src s) = 1 then 2 * Fintype.card F else 1

theorem Good.count [Fintype F] {f : Node → Atom F} (h : Good f) (s : Step) :
    Nat.card (both (f (src s)) (f (dst s))) = multiplicity F s := by
  unfold multiplicity
  have hs := h.1 (src s)
  have ht := h.1 (dst s)
  by_cases he : f (src s) = f (dst s)
  · have hc := hs.symm.trans ((congrArg kind he).trans ht)
    have hk := same_kind s.1 s.2 hc
    rw [← he,same_count _ (hs.symm ▸ hk),hs]
    simp [hc]
  · rw [distinct_count (h.2 s) he]
    obtain ⟨t,hw⟩ := (h.2 s).resolve_left he
    have hc : cls (src s) ≠ cls (dst s) := by
      rw [← hs,← ht]
      rcases hw with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
      · exact different t
      · exact (different t).symm
    simp [hc]

end
end HG.KNRS.Tetra
end KNRSMod12

-- Module 13: Projects.HG.KNRS.Signs
section KNRSMod13
/-! # One negative corner incidence, including after a role translation -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

def sign (b : Bool) : ℝ := if b then -1 else 1
theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

def marked {F : Type} (a : Atom F) (i : Hue) : Bool :=
  match a with
  | .inl x => decide (x.1 = 0 ∧ i = 0)
  | .inr _ => false

def markAt (b : Corner) (x : Node) (i : Hue) : Bool :=
  match x with
  | .inl v => decide (translate b v = 0 ∧ i = 0)
  | .inr _ => false

def stepMark (b : Corner) (s : Step) : Bool :=
  xor (markAt b (src s) (hue s.1)) (markAt b (dst s) (hue s.1))

set_option maxHeartbeats 2000000 in
theorem single_mark : ∀ b : Corner, ∃ s : Step, ∀ t : Step,
    stepMark b t = true ↔ t = s := by decide +kernel

theorem product_mark (b : Corner) : ∏ s, sign (stepMark b s) = -1 := by
  obtain ⟨s,hs⟩ := single_mark b
  simp [sign,hs]

theorem no_two_cores : ∀ e : Link, ∀ j : Fin (length e),
    cls (src ⟨e,j⟩) ≠ 0 ∨ cls (dst ⟨e,j⟩) ≠ 0 := by decide +kernel

variable {F : Type} [Field F]

theorem Good.edge_owner {f : Node → Atom F} (h : Good f) (s : Step) {t : Tag F}
    (ht : common (f (src s)) (f (dst s)) t) :
    owner t = (readWire (hue s.1) (f (.inl (tail s.1)))).1 := by
  have he := common_owner ht (hue s.1)
    (by rw [h.1]; exact (serves_step s).1) (by rw [h.1]; exact (serves_step s).2)
    (by rw [h.1,h.1]; exact no_two_cores s.1 s.2)
  rw [he]
  obtain ⟨e,i⟩ := s
  rcases step_shape e i with ⟨ha,_⟩|⟨_,j,ha,_⟩|⟨j,_,ha,_⟩
  · rw [ha]
  · rw [ha]
    exact congrArg Prod.fst ((h.read e).2 j)
  · rw [ha]
    exact congrArg Prod.fst ((h.read e).2 j)

theorem live_owner (u : Live F) (s : Step) {t : Tag F}
    (ht : common (liveMap u (src s)) (liveMap u (dst s)) t) :
    owner t = move u.1 s.1 := (live_good u).edge_owner s ht

theorem mark_live (u : Live F) (x : Node) (i : Hue) :
    marked (liveMap u x) i = markAt u.1 x i := by
  rcases x with v|⟨e,j⟩
  · rfl
  · change marked (place (layer e j) (along _ _ e)) i = false
    unfold place
    split <;> rfl

def pole (a : Atom F) (t : Tag F) := marked a (hue (owner t))

theorem sign_pair (b c : Bool) : sign b * sign c = sign (xor b c) := by
  cases b <;> cases c <;> norm_num [sign]

theorem live_pair (u : Live F) (s : Step) {t : Tag F}
    (ht : common (liveMap u (src s)) (liveMap u (dst s)) t) :
    sign (pole (liveMap u (src s)) t) * sign (pole (liveMap u (dst s)) t) =
      sign (stepMark u.1 s) := by
  simp only [pole, live_owner u s ht, move_hue,mark_live,sign_pair,stepMark]

end
end HG.KNRS.Tetra
end KNRSMod13

-- Module 14: Projects.HG.KNRS.Faces
section KNRSMod14
/-! # Incidences in the self-dual tetrahedron -/

namespace HG.KNRS.Tetra
open Finset
open scoped symmDiff

def sideA (e : Link) := tail (dual e)
def sideB (e : Link) := head (dual e)

abbrev Mask := Finset Link
abbrev Pattern := Corner → Mask

def boundary : Corner → Mask := ![{1,3,5},{1,2,4},{0,3,4},{0,2,5}]
def cover (e : Link) := boundary (sideA e) ∪ boundary (sideB e)
def fringe (e : Link) := (cover e).erase e
def mask (e : Link) (b : Bool) := if b then fringe e else cover e

theorem boundary_def : ∀ v e, e ∈ boundary v ↔ v ≠ tail e ∧ v ≠ head e := by
  decide +kernel
theorem sides : ∀ v e, e ∈ boundary v ↔ v = sideA e ∨ v = sideB e := by decide +kernel
theorem paired : ∀ a b : Corner, a ≠ b → ∃ e : Link,
    (sideA e = a ∧ sideB e = b) ∨ (sideA e = b ∧ sideB e = a) := by decide +kernel

theorem crosses : ∀ e, boundary (sideA e) ∩ boundary (sideB e) = {e} := by decide +kernel
theorem fringe_eq : ∀ e, boundary (sideA e) ∆ boundary (sideB e) = fringe e := by decide +kernel
theorem in_cover : ∀ e, e ∈ cover e := by decide +kernel
theorem fringe_nonempty : ∀ e, fringe e ≠ ∅ := by decide +kernel
theorem boundary_nonempty : ∀ v, boundary v ≠ ∅ := by decide +kernel
theorem mask_le (e : Link) (b : Bool) : mask e b ⊆ cover e := by
  cases b
  · exact Subset.rfl
  · exact erase_subset _ _

def target (b : Corner) (v : Corner) := boundary (translate b v)

theorem moved_sides : ∀ b e,
    (translate b (sideA e) = sideA (move b e) ∧ translate b (sideB e) = sideB (move b e)) ∨
    (translate b (sideA e) = sideB (move b e) ∧ translate b (sideB e) = sideA (move b e)) := by
  decide +kernel

theorem moved_boundary : ∀ b v e, move b e ∈ target b v ↔ e ∈ boundary v := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem intersections : ∀ b v γ,
    (∀ e, e ∈ boundary v → γ ∈ cover (move b e)) → γ ∈ target b v := by decide +kernel

theorem common_coordinate (b : Corner) (e : Link) :
    target b (sideA e) ∩ target b (sideB e) = {move b e} := by
  unfold target
  rcases moved_sides b e with ⟨h,k⟩|⟨h,k⟩
  · rw [h,k,crosses]
  · rw [h,k,inter_comm,crosses]

def Fits (b : Corner) (β : Pattern) : Prop :=
  ∀ e, β (sideA e) ∪ β (sideB e) ⊆ cover (move b e)
def Linked (β : Pattern) : Prop :=
  ∀ e, Disjoint (β (sideA e)) (β (sideB e)) → β (sideA e) = ∅ ∧ β (sideB e) = ∅

theorem Fits.sub {b : Corner} {β : Pattern} (h : Fits b β) (v : Corner) :
    β v ⊆ target b v := by
  intro γ hγ
  apply intersections
  intro e he
  apply h e
  rcases (sides v e).mp he with rfl|rfl
  · exact mem_union_left _ hγ
  · exact mem_union_right _ hγ

theorem Linked.all {β : Pattern} (h : Linked β) (hne : β ≠ fun _ => ∅) (v : Corner) :
    (β v).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro hv
  apply hne
  funext w
  by_cases hw : v = w
  · exact hw ▸ hv
  obtain ⟨e,he⟩ := paired v w hw
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [← hb]
    exact (h e (by rw [ha,hv]; exact disjoint_empty_left _)).2
  · rw [← ha]
    exact (h e (by rw [hb,hv]; exact disjoint_empty_right _)).1

theorem pattern_unique {b : Corner} {β : Pattern} (h : Fits b β) (k : Linked β)
    (hne : β ≠ fun _ => ∅) : β = target b := by
  have both (e : Link) : move b e ∈ β (sideA e) ∩ β (sideB e) := by
    have hn : ¬ Disjoint (β (sideA e)) (β (sideB e)) :=
      fun hd => (k.all hne _).ne_empty (k e hd).1
    obtain ⟨γ,hγ,hγ'⟩ := not_disjoint_iff.mp hn
    have hm : γ ∈ target b (sideA e) ∩ target b (sideB e) :=
      mem_inter.mpr ⟨h.sub _ hγ,h.sub _ hγ'⟩
    rw [common_coordinate,mem_singleton] at hm
    exact hm ▸ mem_inter.mpr ⟨hγ,hγ'⟩
  funext v
  refine Subset.antisymm (h.sub v) ?_
  intro γ hγ
  have he := (moved_boundary b v (move b γ)).mp (by rwa [move_inv])
  have hx := both (move b γ)
  rw [move_inv,mem_inter] at hx
  rcases (sides _ _).mp he with rfl|rfl
  · exact hx.1
  · exact hx.2

theorem pattern_count : Fintype.card Pattern = 2^24 := by
  simp only [Pattern,Mask,Link,Corner,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin]
  rfl

end HG.KNRS.Tetra
end KNRSMod14

-- Module 15: Projects.HG.KNRS.Walsh
section KNRSMod15
/-! # The two-branch law on the six signs -/

namespace HG.KNRS.Tetra
open Finset
open scoped symmDiff
noncomputable section

abbrev Signs := Link → Bool
abbrev Draw := Bool × Signs

def walsh (s : Mask) (ξ : Signs) := ∏ i ∈ s, sign (ξ i)

theorem walsh_univ (s : Mask) (ξ : Signs) :
    walsh s ξ = ∏ i, if i ∈ s then sign (ξ i) else 1 := by
  simp only [prod_ite_mem_eq,walsh]

theorem walsh_mul (s t : Mask) (ξ : Signs) :
    walsh s ξ * walsh t ξ = walsh (s ∆ t) ξ := by
  rw [walsh_univ,walsh_univ,walsh_univ,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [hs,ht,mem_symmDiff,← sq,sign_sq]

theorem walsh_sum (s : Mask) :
    ∑ ξ, walsh s ξ = if s = ∅ then (Fintype.card Signs : ℝ) else 0 := by
  by_cases h : s = ∅
  · simp [h,walsh]
  rw [if_neg h]
  simp_rw [walsh_univ]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if i ∈ s then sign b else 1)]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  apply prod_eq_zero (mem_univ i)
  simp [hi,sign]

theorem walsh_abs (s : Mask) (ξ : Signs) : |walsh s ξ| = 1 := by
  simp [walsh,abs_prod,sign_abs]

theorem signs_pos : (0:ℝ) < Fintype.card Signs := Nat.cast_pos.mpr Fintype.card_pos

/-- At theta = 1/2 the two signs of the modulation have densities 3/2 and 1/2. -/
def bias (e : Link) (σ b : Bool) (ξ : Signs) :=
  1 + sign b * sign σ / 2 * walsh (fringe e) ξ

def drawWeight (e : Link) (σ : Bool) (d : Draw) :=
  bias e σ d.1 d.2 / (2 * Fintype.card Signs)

theorem draw_nonneg (e : Link) (σ : Bool) (d : Draw) : 0 ≤ drawWeight e σ d := by
  apply div_nonneg _ (mul_nonneg (by norm_num) signs_pos.le)
  unfold bias
  have h : |sign d.1 * sign σ / 2 * walsh (fringe e) d.2| = 1/2 := by
    rw [abs_mul,abs_div,abs_mul,sign_abs,sign_abs,walsh_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num
  linarith [(abs_le.mp h.le).1]

def branchMoment (e : Link) (σ b : Bool) (s : Mask) :=
  (if s = ∅ then (1:ℝ) else 0) + if fringe e = s then sign b * sign σ / 2 else 0

theorem branch_sum (e : Link) (σ b : Bool) (s : Mask) :
    ∑ ξ, drawWeight e σ (b,ξ) * walsh s ξ = branchMoment e σ b s / 2 := by
  have hd : (Fintype.card Signs : ℝ) ≠ 0 := signs_pos.ne'
  simp only [drawWeight, div_eq_inv_mul]
  simp only [bias,add_mul,one_mul,mul_assoc,
    walsh_mul,sum_add_distrib,← mul_sum,walsh_sum,symmDiff_eq_empty,branchMoment]
  split_ifs <;> field_simp <;> ring

theorem draw_total (e : Link) (σ : Bool) : ∑ d, drawWeight e σ d = 1 := by
  have h (b : Bool) : ∑ ξ, drawWeight e σ (b,ξ) = 1/2 := by
    simpa [walsh,branchMoment,fringe_nonempty] using branch_sum e σ b ∅
  rw [Fintype.sum_prod_type,Fintype.sum_bool,h,h]
  norm_num

end
end HG.KNRS.Tetra
end KNRSMod15

-- Module 16: Support.Kernels.FiniteKernels
section KNRSMod16
/-!
# Finite weighted kernels

Weights may vanish. No result here is presented as the arbitrary-space
kernel-testing theorem.
-/

open scoped BigOperators Classical

namespace KNRSKernels

/-- A symmetric real-valued kernel, before any measure is chosen. -/
structure SymmetricKernel (Ω : Type*) where
  val : Ω → Ω → ℝ
  symm : ∀ x y, val x y = val y x

instance {Ω : Type*} : CoeFun (SymmetricKernel Ω) (fun _ => Ω → Ω → ℝ) :=
  ⟨SymmetricKernel.val⟩

namespace SymmetricKernel

variable {Ω V : Type*}

/-- The value of an undirected edge under a vertex assignment. -/
def edgeValue (K : SymmetricKernel Ω) (x : V → Ω) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => K (x u) (x v), fun u v => K.symm (x u) (x v)⟩

@[simp] theorem edgeValue_mk (K : SymmetricKernel Ω) (x : V → Ω) (u v : V) :
    K.edgeValue x s(u, v) = K (x u) (x v) := rfl

theorem edgeValue_nonneg (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y)
    (x : V → Ω) (e : Sym2 V) : 0 ≤ K.edgeValue x e := by
  induction e using Sym2.inductionOn with
  | hf u v => exact hK (x u) (x v)

/-- Constant kernel, including the zero kernel. -/
def const (c : ℝ) : SymmetricKernel Ω := ⟨fun _ _ => c, fun _ _ => rfl⟩

@[simp] theorem const_apply (c : ℝ) (x y : Ω) : const c x y = c := rfl

@[simp] theorem edgeValue_const (c : ℝ) (x : V → Ω) (e : Sym2 V) :
    (const c).edgeValue x e = c := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

/-- Multiplication of a kernel by a scalar. -/
def scale (c : ℝ) (K : SymmetricKernel Ω) : SymmetricKernel Ω :=
  ⟨fun x y => c * K x y, fun x y => congrArg (c * ·) (K.symm x y)⟩

@[simp] theorem scale_apply (c : ℝ) (K : SymmetricKernel Ω) (x y : Ω) :
    K.scale c x y = c * K x y := rfl

@[simp] theorem edgeValue_scale (c : ℝ) (K : SymmetricKernel Ω)
    (x : V → Ω) (e : Sym2 V) :
    (K.scale c).edgeValue x e = c * K.edgeValue x e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

/-- Finite probability weights; zero weights are deliberately allowed. -/
structure FiniteProbability (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace FiniteProbability

variable {Ω V : Type*} [Fintype Ω]

/-- Product mass of one vertex assignment. -/
def assignmentMass [Fintype V] (μ : FiniteProbability Ω) (x : V → Ω) : ℝ :=
  ∏ v, μ.weight (x v)

theorem assignmentMass_nonneg [Fintype V] (μ : FiniteProbability Ω) (x : V → Ω) :
    0 ≤ μ.assignmentMass x :=
  Finset.prod_nonneg fun _ _ => μ.nonneg _

@[simp] theorem sum_assignmentMass [Fintype V] (μ : FiniteProbability Ω) :
    ∑ x : V → Ω, μ.assignmentMass x = 1 := by
  unfold assignmentMass
  rw [← Fintype.prod_sum]
  simp [μ.total]

/-- The edge integral of a finite weighted kernel. -/
def mean (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : ℝ :=
  ∑ x, ∑ y, μ.weight x * μ.weight y * K x y

/-- Markov row normalization on the support of the probability measure. -/
def IsMarkov (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : Prop :=
  ∀ x, μ.weight x ≠ 0 → ∑ y, μ.weight y * K x y = 1

theorem mean_nonneg (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : ∀ x y, 0 ≤ K x y) : 0 ≤ μ.mean K := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (mul_nonneg (μ.nonneg x) (μ.nonneg y)) (hK x y)

@[simp] theorem mean_const (μ : FiniteProbability Ω) (c : ℝ) :
    μ.mean (SymmetricKernel.const c) = c := by
  simp only [mean, SymmetricKernel.const_apply, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [μ.total]
  ring

theorem mean_eq_one (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) : μ.mean K = 1 := by
  calc
    μ.mean K = ∑ x, μ.weight x * (∑ y, μ.weight y * K x y) := by
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = ∑ x, μ.weight x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : μ.weight x = 0
      · simp [hx]
      · rw [hK x hx, mul_one]
    _ = 1 := μ.total

end FiniteProbability

section Density

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

/-- Homomorphism density as a finite expectation over all vertex maps.
The product is over undirected edges, so no edge is counted twice. -/
noncomputable def finiteDensity (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) : ℝ := by
  classical
  exact ∑ x : V → Ω, μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e

theorem finiteDensity_nonneg (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y) : 0 ≤ finiteDensity H μ K := by
  classical
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (μ.assignmentMass_nonneg x)
    (Finset.prod_nonneg fun e _ => K.edgeValue_nonneg hK x e)

@[simp] theorem finiteDensity_const (H : SimpleGraph V) (μ : FiniteProbability Ω) (c : ℝ) :
    finiteDensity H μ (SymmetricKernel.const c) = c ^ H.edgeSet.ncard := by
  classical
  simp only [finiteDensity, SymmetricKernel.edgeValue_const, Finset.prod_const]
  rw [← Finset.sum_mul, μ.sum_assignmentMass, one_mul]
  exact congrArg (c ^ ·) (Set.ncard_eq_toFinset_card' H.edgeSet).symm

@[simp] theorem finiteDensity_bot (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    finiteDensity (⊥ : SimpleGraph V) μ K = 1 := by
  classical
  simp [finiteDensity, SimpleGraph.edgeFinset]

theorem finiteDensity_scale (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (c : ℝ) :
    finiteDensity H μ (K.scale c) = c ^ H.edgeSet.ncard * finiteDensity H μ K := by
  classical
  simp only [finiteDensity, SymmetricKernel.edgeValue_scale, Finset.prod_mul_distrib,
    Finset.prod_const]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Density

end KNRSKernels
end KNRSMod16

-- Module 17: Projects.HG.KNRS.Activation
section KNRSMod17
/-! # Exact overlap moments of the half law -/

namespace HG.KNRS.Tetra
open Finset
open scoped symmDiff
open KNRSKernels
noncomputable section

def draw (e : Link) (σ : Bool) : FiniteProbability Draw where
  weight := drawWeight e σ
  nonneg := draw_nonneg e σ
  total := draw_total e σ

def active (e : Link) (d : Draw) (γ : Link) := if γ ∈ mask e d.1 then sign (d.2 γ) else 0

def phi (e : Link) (s : Mask) (d : Draw) := ∏ γ ∈ s, active e d γ

def moment (e : Link) (σ : Bool) (s t : Mask) :=
  ∑ d, drawWeight e σ d * (phi e s d * phi e t d)

theorem phi_eq (e : Link) (s : Mask) (d : Draw) :
    phi e s d = if s ⊆ mask e d.1 then walsh s d.2 else 0 := by
  split
  next h =>
    exact prod_congr rfl fun γ hγ => if_pos (h hγ)
  next h =>
    obtain ⟨γ,hγ,hn⟩ := not_subset.mp h
    exact prod_eq_zero hγ (if_neg hn)

theorem phi_le (e : Link) (s : Mask) (d : Draw) : |phi e s d| ≤ 1 := by
  rw [phi_eq]
  split <;> simp [walsh_abs]

theorem moment_le (e : Link) (σ : Bool) (s t : Mask) : |moment e σ s t| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum ?_).trans_eq (draw_total e σ)
  intro d _
  rw [abs_mul,abs_mul,abs_of_nonneg (draw_nonneg e σ d)]
  exact mul_le_of_le_one_right (draw_nonneg _ _ _)
    (mul_le_one₀ (phi_le e _ _) (abs_nonneg _) (phi_le e _ _))

theorem moment_empty (e : Link) (σ : Bool) : moment e σ ∅ ∅ = 1 := by
  simp [moment,phi,draw_total]

theorem branch_calc (e : Link) (σ b : Bool) (s t : Mask) :
    ∑ ξ, drawWeight e σ (b,ξ) * (phi e s (b,ξ) * phi e t (b,ξ)) =
      if s ∪ t ⊆ mask e b then branchMoment e σ b (s ∆ t) / 2 else 0 := by
  simp only [union_subset_iff]
  by_cases hs : s ⊆ mask e b <;> by_cases ht : t ⊆ mask e b <;>
    simp [phi_eq,hs,ht,walsh_mul,branch_sum]

theorem moment_formula (e : Link) (σ : Bool) (s t : Mask) :
    moment e σ s t =
      (if s ∪ t ⊆ fringe e then branchMoment e σ true (s ∆ t) / 2 else 0) +
      (if s ∪ t ⊆ cover e then branchMoment e σ false (s ∆ t) / 2 else 0) := by
  rw [moment,Fintype.sum_prod_type,Fintype.sum_bool,branch_calc,branch_calc]
  rfl

theorem moment_support {e : Link} {σ : Bool} {s t : Mask} (h : moment e σ s t ≠ 0) :
    s ∪ t ⊆ cover e := by
  by_contra hn
  have hn' : ¬ s ∪ t ⊆ fringe e := fun hs => hn (hs.trans (erase_subset _ _))
  exact h (by rw [moment_formula, if_neg hn', if_neg hn, add_zero])

theorem moment_disjoint (e : Link) (σ : Bool) {s t : Mask} (hd : Disjoint s t)
    (hn : ¬ (s = ∅ ∧ t = ∅)) : moment e σ s t = 0 := by
  have hu : s ∪ t ≠ ∅ := by simpa using hn
  rw [moment_formula,symmDiff_eq_union hd]
  by_cases he : fringe e = s ∪ t
  · rw [← he, if_pos (Subset.rfl),if_pos (show fringe e ⊆ cover e from erase_subset _ _)]
    cases σ <;> norm_num [branchMoment,fringe_nonempty,sign]
  · simp [branchMoment,hu,he]

theorem moment_first (e : Link) (σ : Bool) {s : Mask} (hn : s ≠ ∅) :
    ∑ d, drawWeight e σ d * phi e s d = 0 := by
  simpa [moment,phi] using moment_disjoint e σ (disjoint_empty_right s) (by simp [hn])

theorem moment_symm (e : Link) (σ : Bool) (s t : Mask) : moment e σ s t = moment e σ t s :=
  sum_congr rfl fun d _ => by rw [mul_comm (phi e s d)]

theorem moment_cross (e : Link) (σ : Bool) :
    moment e σ (boundary (sideA e)) (boundary (sideB e)) = sign σ / 4 := by
  have hn : ¬ cover e ⊆ fringe e := fun h => notMem_erase e _ (h (in_cover e))
  rw [moment_formula,fringe_eq]
  change (if cover e ⊆ fringe e then _ else _) + (if cover e ⊆ cover e then _ else _) = _
  rw [if_neg hn,if_pos (Subset.rfl),zero_add]
  cases σ <;> norm_num [branchMoment,fringe_nonempty,sign]

theorem moment_target (b : Corner) (e : Link) (σ : Bool) :
    moment (move b e) σ (target b (sideA e)) (target b (sideB e)) = sign σ / 4 := by
  unfold target
  rcases moved_sides b e with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb,moment_cross]
  · rw [ha,hb,moment_symm,moment_cross]

end
end HG.KNRS.Tetra
end KNRSMod17

-- Module 18: Projects.HG.KNRS.Charges
section KNRSMod18
/-! # Splitting the score deficit between the two ends

The endpoint in class 1 or 5 pays no penalty. Its equal-type middle
step therefore has precisely the same exponential factor as predicted by
the vertex and edge scores.
-/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

def central (c : Class) := c = 1 ∨ c = 5

variable {F : Type} [Field F] (P : Score)

theorem not_both_central (t : Tag F) :
    ¬ (central (kind (left t)) ∧ central (kind (right t))) := by
  rcases t with ⟨x,i⟩|w
  · exact fun h => (by decide : ¬ ((0:Class) = 1 ∨ (0:Class) = 5)) h.1
  · have he : ∀ i, i ≠ (0 : Hue) → ¬ (outerClass i = 1 ∨ outerClass i = 5) := by decide
    exact fun h => he _ w.1.property h.1

def gap (t : Tag F) := P.pair (kind (left t)) (kind (left t)) +
    P.pair (kind (right t)) (kind (right t)) - 2 * P.pair (kind (left t)) (kind (right t))

def charge (a : Atom F) (t : Tag F) :=
  if central (kind a) then 0
  else if central (kind (left t)) ∨ central (kind (right t)) then gap P t else gap P t / 2

theorem charge_nonneg (a : Atom F) (t : Tag F) : 0 ≤ charge P a t := by
  have h : 0 ≤ gap P t := sub_nonneg.mpr (P.diag _ _)
  unfold charge
  split_ifs <;> linarith

theorem charge_sum (t : Tag F) : charge P (left t) t + charge P (right t) t = gap P t := by
  have h := not_both_central t
  unfold charge
  by_cases ha : central (kind (left t)) <;> by_cases hb : central (kind (right t)) <;>
    simp_all

def topScore := ∑ c : Class, |P.pair c c|

theorem diagonal_le (c : Class) : P.pair c c ≤ topScore P :=
  (le_abs_self _).trans (single_le_sum (fun i _ => abs_nonneg (P.pair i i)) (mem_univ c))

def power (a : Atom F) (t : Tag F) := (P.pair (kind a) (kind a) - topScore P - charge P a t)/2

def rate (ρ : ℝ) (a : Atom F) (t : Tag F) :=
  if incident a t then Real.exp (ρ * power P a t) else 0

def attenuation (ρ : ℝ) (a b : Atom F) (t : Tag F) :=
  if a = b then Real.exp (-(ρ * charge P a t)) else 1

theorem rate_range {ρ : ℝ} (hρ : 0 ≤ ρ) (a : Atom F) (t : Tag F) :
    rate P ρ a t ∈ Set.Icc (0:ℝ) 1 := by
  have h : power P a t ≤ 0 := by
    unfold power
    linarith [diagonal_le P (kind a),charge_nonneg P a t]
  unfold rate
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hρ h)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem attenuation_range {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : Atom F) (t : Tag F) :
    attenuation P ρ a b t ∈ Set.Icc (0:ℝ) 1 := by
  unfold attenuation
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hρ (charge_nonneg P a t)))⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem attenuation_pinned (ρ : ℝ) {f : Node → Atom F} (hf : Pinned f)
    (s : Step) (t : Tag F) : attenuation P ρ (f (src s)) (f (dst s)) t = 1 := by
  unfold attenuation
  split
  next he =>
    have hx := (hf _).symm.trans ((congrArg kind he).trans (hf _))
    have ha : central (kind (f (src s))) := by
      rw [hf]
      exact same_kind s.1 s.2 hx
    simp [charge,ha]
  · rfl

theorem power_sum {a b : Atom F} {t : Tag F} (ht : joins a b t) :
    power P a t + power P b t = P.pair (kind a) (kind b) - topScore P := by
  have he := charge_sum P t
  unfold gap at he
  unfold power
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · linarith
  · rw [P.symm (kind (right t)) (kind (left t))]
    linarith

theorem rate_product (ρ : ℝ) {a b : Atom F} {t : Tag F} (ht : common a b t) :
    rate P ρ a t * rate P ρ b t =
      Real.exp (ρ * (P.pair (kind a) (kind b) - topScore P)) * attenuation P ρ a b t := by
  rw [rate,rate,if_pos ht.1,if_pos ht.2,← Real.exp_add,← mul_add]
  unfold attenuation
  by_cases he : a = b
  · subst b
    rw [if_pos rfl,← Real.exp_add]
    unfold power
    congr 1
    ring
  · rw [if_neg he, mul_one,power_sum P (common_joins ht he)]

end
end HG.KNRS.Tetra
end KNRSMod18

-- Module 19: Projects.HG.KNRS.Coupling
section KNRSMod19
/-! # Merging the two half laws at a common tag -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def overlapAt (a b : Atom F) (s t : Mask) (k : Tag F) : ℝ :=
  moment (owner k) (pole a k) s t * moment (owner k) (pole b k) s t

def coupling (a b : Atom F) (s t : Mask) :=
  ∑ k : both a b, attenuation P ρ a b k.val * overlapAt a b s t k.val

def factor (f : Node → Atom F) (β : Pattern) (s : Step) : ℝ :=
  coupling P ρ (f (src s)) (f (dst s)) (β (sideA s.1)) (β (sideB s.1))

omit [Fintype F] [Field F] in
theorem overlap_bound (a b : Atom F) (s t : Mask) (k : Tag F) :
    |overlapAt a b s t k| ≤ 1 := by
  rw [overlapAt,abs_mul]
  exact mul_le_one₀ (moment_le ..) (abs_nonneg _) (moment_le ..)

theorem coupling_bound (hρ : 0 ≤ ρ) (a b : Atom F) (s t : Mask) :
    |coupling P ρ a b s t| ≤ (Nat.card (both a b) : ℝ) := by
  unfold coupling
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.card_eq_fintype_card]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro k _
  have he := attenuation_range P hρ a b k.val
  rw [abs_mul,abs_of_nonneg he.1]
  exact mul_le_one₀ he.2 (abs_nonneg _) (overlap_bound ..)

theorem coupling_support {a b : Atom F} {s t : Mask}
    (h : coupling P ρ a b s t ≠ 0) :
    ∃ k : Tag F, common a b k ∧ s ∪ t ⊆ cover (owner k) ∧
      (Disjoint s t → s = ∅ ∧ t = ∅) := by
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
  have hm := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).2).1
  refine ⟨k.val,k.property,moment_support hm,?_⟩
  intro hd
  by_contra hn
  exact hm (moment_disjoint _ _ hd hn)

theorem coupling_live (u : Live F) (s : Step) :
    factor P ρ (liveMap u) (target u.1) s =
      (multiplicity F s : ℝ) * (sign (stepMark u.1 s) / 16) := by
  let a := liveMap u (src s)
  let b := liveMap u (dst s)
  let f := target u.1 (sideA s.1)
  let g := target u.1 (sideB s.1)
  have he (k : both a b) :
      attenuation P ρ a b k.val * overlapAt a b f g k.val = sign (stepMark u.1 s) / 16 := by
    have hh := live_owner u s k.property
    have hs := live_pair u s k.property
    dsimp only [a,b,f,g,overlapAt]
    rw [attenuation_pinned P ρ (live_good u).1 s, one_mul,hh,moment_target,moment_target,← hs]
    ring
  change (∑ k : both a b, attenuation P ρ a b k.val * overlapAt a b f g k.val) = _
  have hc : Fintype.card (both a b) = multiplicity F s := by
    rw [← Nat.card_eq_fintype_card]
    exact (live_good u).count s
  simp only [he,sum_const,card_univ,hc,nsmul_eq_mul]

def patternTerm (f : Node → Atom F) (β : Pattern) := ∏ s, factor P ρ f β s

theorem term_allowed {f : Node → Atom F} {β : Pattern} (h : patternTerm P ρ f β ≠ 0) :
    ∀ s : Step, allowed (f (src s)) (f (dst s)) := by
  intro s
  have hn := (prod_ne_zero_iff.mp h) s (mem_univ _)
  obtain ⟨_,hk,_⟩ := coupling_support P ρ hn
  exact common_allowed hk

theorem term_linked {f : Node → Atom F} {β : Pattern} (h : patternTerm P ρ f β ≠ 0) :
    Linked β := by
  intro e
  let s : Step := ⟨e,(0 : Fin (internal e+1))⟩
  have hn := (prod_ne_zero_iff.mp h) s (mem_univ _)
  obtain ⟨_,_,_,hk⟩ := coupling_support P ρ hn
  exact hk

theorem live_fits {u : Live F} {β : Pattern} (h : patternTerm P ρ (liveMap u) β ≠ 0) :
    Fits u.1 β := by
  intro e
  let s : Step := ⟨e,(0 : Fin (internal e+1))⟩
  have hn := (prod_ne_zero_iff.mp h) s (mem_univ _)
  obtain ⟨t,ht,hk,_⟩ := coupling_support P ρ hn
  rw [live_owner u s ht] at hk
  exact hk

end
end HG.KNRS.Tetra
end KNRSMod19

-- Module 20: Projects.HG.KNRS.PatternSum
section KNRSMod20
/-! # Signed leading terms and absolute bounds -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def blank : Pattern := fun _ => ∅
def leading (f : Node → Atom F) :=
  ∑ β : Pattern, if β = blank then 0 else patternTerm P ρ f β

def repetitions (F : Type) [Fintype F] := ∏ s, (multiplicity F s : ℝ)

theorem repetitions_pos : 0 < repetitions F := by
  apply prod_pos
  intro s _
  unfold multiplicity
  split <;> positivity

theorem live_exact (u : Live F) :
    leading P ρ (liveMap u) = -(repetitions F / 16^24) := by
  have ht : target u.1 ≠ blank := fun he => boundary_nonempty _ (congrFun he 0)
  unfold leading
  rw [sum_eq_single (target u.1)]
  · rw [if_neg ht,patternTerm]
    simp only [coupling_live,prod_mul_distrib,prod_div_distrib,product_mark,prod_const,
      card_univ,steps]
    unfold repetitions
    ring
  · intro β _ hne
    split
    · rfl
    next hb =>
      by_contra hn
      exact hne (pattern_unique (live_fits P ρ hn) (term_linked P ρ hn) hb)
  · simp

theorem leading_zero {f : Node → Atom F} (hf : Pinned f) (hg : ¬ Good f) :
    leading P ρ f = 0 := by
  apply sum_eq_zero
  intro β _
  split
  · rfl
  · exact by_contra fun hn => hg ⟨hf,term_allowed P ρ hn⟩

theorem leading_bound {f : Node → Atom F} (hρ : 0 ≤ ρ) :
    |leading P ρ f| ≤ 2^24 *
      ∏ s : Step, (Nat.card (both (f (src s)) (f (dst s))) : ℝ) := by
  let r (s : Step) := (Nat.card (both (f (src s)) (f (dst s))) : ℝ)
  have hb (β : Pattern) : |if β = blank then 0 else patternTerm P ρ f β| ≤ ∏ s, r s := by
    split
    · rw [abs_zero]
      exact prod_nonneg fun _ _ => Nat.cast_nonneg _
    · rw [patternTerm,abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun s _ => coupling_bound P ρ hρ _ _ _ _)
  unfold leading
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun β _ => hb β)).trans_eq ?_)
  rw [sum_const,card_univ,pattern_count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem good_bound {f : Node → Atom F} (hρ : 0 ≤ ρ) (hg : Good f) :
    |leading P ρ f| ≤ 2^24 * repetitions F := by
  simpa only [hg.count,repetitions] using leading_bound P ρ (f := f) hρ

theorem all_bound (f : Node → Atom F) (hρ : 0 ≤ ρ) :
    |leading P ρ f| ≤ 2^24 * (Fintype.card (Tag F) : ℝ)^24 := by
  refine (leading_bound P ρ hρ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : (Fintype.card (Tag F) : ℝ)^24 =
      ∏ _s : Step, (Fintype.card (Tag F) : ℝ) := by rw [prod_const,card_univ,steps]
  rw [he]
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro s _
  rw [Nat.card_eq_fintype_card]
  exact Nat.cast_le.mpr (Fintype.card_subtype_le _)

end
end HG.KNRS.Tetra
end KNRSMod20

-- Module 21: Projects.HG.KNRS.Dominance
section KNRSMod21
/-! # The extra free current dominates every folded contribution -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def assembleBoth : Live F ⊕ Fold F → {f : Node → Atom F // Good f}
  | .inl u => ⟨liveMap u, live_good u⟩
  | .inr v => ⟨foldMap v, fold_good v⟩

omit [Fintype F] in
theorem assemble_bijective (h2 : (2:F) ≠ 0) : Function.Bijective (assembleBoth (F := F)) := by
  constructor
  · rintro (u|u) (v|v) he
    · exact congrArg Sum.inl (live_inj (congrArg Subtype.val he))
    · exact (live_ne_fold u v (congrArg Subtype.val he)).elim
    · exact (live_ne_fold v u (congrArg Subtype.val he.symm)).elim
    · exact congrArg Sum.inr (fold_inj (congrArg Subtype.val he))
  · rintro ⟨f,hf⟩
    rcases (good_iff h2 f).mp hf with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact ⟨.inl u,rfl⟩
    · exact ⟨.inr v,rfl⟩

theorem good_sum (h2 : (2:F) ≠ 0) (a : (Node → Atom F) → ℝ) :
    ∑ f : {f : Node → Atom F // Good f}, a f.val =
    (∑ u : Live F, a (liveMap u)) + ∑ v : Fold F, a (foldMap v) := by
  rw [← (Equiv.ofBijective _ (assemble_bijective h2)).sum_comp (fun f => a f.val),
    Fintype.sum_sum_type]
  rfl

omit [Field F] in
theorem counts :
    Fintype.card (Live F) = Fintype.card (Fold F) * Fintype.card F := by
  simp only [Live,Fold,Fintype.card_prod,mul_assoc]

def Large (F : Type) [Fintype F] := (2:ℝ)^24 * 16^24 < Fintype.card F

theorem dominance (h2 : (2:F) ≠ 0) (hl : Large F) (hρ : 0 ≤ ρ) :
    ∑ f : {f : Node → Atom F // Good f}, leading P ρ f.val < 0 := by
  rw [good_sum h2 (leading P ρ)]
  have hm := repetitions_pos (F := F)
  have hn : 0 < (Fintype.card (Fold F) : ℝ) := by positivity
  have hf (v : Fold F) : leading P ρ (foldMap v) ≤ 2^24 * repetitions F :=
    (le_abs_self _).trans (good_bound P ρ hρ (fold_good v))
  refine (add_le_add le_rfl (sum_le_sum (fun v _ => hf v))).trans_lt ?_
  simp only [live_exact, sum_const,card_univ,nsmul_eq_mul,counts,Nat.cast_mul]
  have he : (Fintype.card F : ℝ) / 16^24 > 2^24 :=
    (lt_div_iff₀ (by norm_num : (0:ℝ) < 16^24)).mpr hl
  calc
    _ = (Fintype.card (Fold F) : ℝ) * repetitions F *
        (2^24 - (Fintype.card F : ℝ) / 16^24) := by ring
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos hn hm) (sub_neg.mpr he)

theorem auxiliary_field : ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p),
    (2 : ZMod p) ≠ 0 ∧ Large (ZMod p) := by
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (2^24 * 16^24 + 1)
  letI : Fact (Nat.Prime p) := ⟨hq⟩
  refine ⟨p,inferInstance,?_,?_⟩
  · rw [← Nat.cast_two,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  · unfold Large
    rw [ZMod.card]
    exact_mod_cast (show 2^24 * 16^24 < p by omega)

end
end HG.KNRS.Tetra
end KNRSMod21

-- Module 22: Projects.HG.KNRS.Negative
section KNRSMod22
/-! # Choosing the auxiliary prime, score and finite pinning strength -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)
open Filter
open scoped Topology

def relative (f : Node → Atom F) : ℝ :=
  Real.exp (ρ * (P.total (kind ∘ f) - P.total cls)) * leading P ρ f

theorem relative_good {f : Node → Atom F} (h : Good f) :
    relative P ρ f = leading P 0 f := by
  have hf : kind ∘ f = cls := funext h.1
  rw [relative,hf,sub_self,mul_zero,Real.exp_zero,one_mul]
  apply sum_congr rfl
  intro β _
  split
  · rfl
  apply prod_congr rfl
  intro s _
  unfold factor coupling
  apply sum_congr rfl
  intro k _
  rw [attenuation_pinned P ρ h.1,attenuation_pinned P 0 h.1]

theorem relative_bad (hp : Pins P) {f : Node → Atom F} (h : ¬ Good f) :
    Tendsto (fun r : ℝ => relative P r f) atTop (𝓝 0) := by
  by_cases hf : Pinned f
  · simp only [relative,leading_zero P _ hf h,mul_zero]
    exact tendsto_const_nhds
  have hn : kind ∘ f ≠ cls := fun he => hf (fun x => congrFun he x)
  let d := P.total (kind ∘ f) - P.total cls
  have hd : d < 0 := sub_neg.mpr (hp _ hn)
  let M := (2:ℝ)^24 * (Fintype.card (Tag F) : ℝ)^24
  have he : Tendsto (fun r : ℝ => Real.exp (r*d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_neg hd).mpr tendsto_id)
  have hl : Tendsto (fun r : ℝ => Real.exp (r*d)*M) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hl.neg) hl
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    have hb : |relative P r f| ≤ Real.exp (r*d)*M := by
      rw [relative,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (all_bound P r f hr) (Real.exp_pos _).le
    exact (abs_le.mp hb).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (all_bound P r f hr)) (Real.exp_pos _).le

theorem relative_limit (hp : Pins P) :
    Tendsto (fun r : ℝ => ∑ f : Node → Atom F, relative P r f) atTop
      (𝓝 (∑ f : {f : Node → Atom F // Good f}, leading P 0 f.val)) := by
  let S := ∑ f : {f : Node → Atom F // Good f}, leading P 0 f.val
  have hb : Tendsto (fun r : ℝ => ∑ f : {f : Node → Atom F // ¬ Good f},
      relative P r f.val) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum
      (univ : Finset {f : Node → Atom F // ¬ Good f}) (fun f _ => relative_bad P hp f.property)
  have ht : Tendsto (fun r : ℝ => S + ∑ f : {f : Node → Atom F // ¬ Good f},
      relative P r f.val) atTop (𝓝 S) := by simpa only [add_zero] using hb.const_add S
  apply ht.congr'
  filter_upwards with r
  rw [← Fintype.sum_subtype_add_sum_subtype Good (relative P r)]
  exact congrArg (· + _) (sum_congr rfl fun f _ => (relative_good P r f.property).symm)

theorem negative (hp : Pins P) (h2 : (2:F) ≠ 0) (hl : Large F) :
    ∃ r : ℝ, 0 < r ∧ ∑ f : Node → Atom F, relative P r f < 0 := by
  have ht := (relative_limit (F := F) P hp).eventually
    (gt_mem_nhds (dominance P 0 h2 hl le_rfl))
  exact ((eventually_gt_atTop 0).and ht).exists

theorem pinning_parameters :
    ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p), ∃ L : Score, ∃ r : ℝ,
      0 < r ∧ ∑ f : Node → Atom (ZMod p), relative L r f < 0 := by
  obtain ⟨p,hp,h2,hl⟩ := auxiliary_field
  obtain ⟨L,hL⟩ := pinning
  exact ⟨p,hp,L,negative L hL h2 hl⟩

end
end HG.KNRS.Tetra
end KNRSMod22

-- Module 23: Projects.HG.KNRS.Switches
section KNRSMod23
/-! # A switch implements the constant part of each half-kernel -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

abbrev Setting := Option Bool
abbrev Switch := Option Draw

def signal : Setting → ℝ
  | none => 0
  | some σ => sign σ

def channel (e : Link) (d : Switch) (γ : Link) : Setting :=
  match d with
  | none => none
  | some u => if γ ∈ mask e u.1 then some (u.2 γ) else none

def amplitude (e : Link) (d : Switch) (s : Mask) := ∏ γ ∈ s, signal (channel e d γ)

theorem amplitude_some (e : Link) (d : Draw) (s : Mask) :
    amplitude e (some d) s = phi e s d := by
  apply prod_congr rfl
  intro γ _
  simp only [channel,active]
  split <;> rfl

theorem amplitude_none (e : Link) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    amplitude e none s * amplitude e none t = 0 := by
  by_cases hs : s = ∅
  · have ht : t ≠ ∅ := fun he => h ⟨hs,he⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
    exact mul_eq_zero_of_right _ (prod_eq_zero hi rfl)
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
    exact mul_eq_zero_of_left (prod_eq_zero hi rfl) _

def gate (e : Link) (σ : Bool) (r : ℝ) : Switch → ℝ
  | none => 1-r
  | some d => r * drawWeight e σ d

theorem gate_total (e : Link) (σ : Bool) (r : ℝ) : ∑ d, gate e σ r d = 1 := by
  rw [Fintype.sum_option]
  simp only [gate,← mul_sum,draw_total,mul_one,sub_add_cancel]

theorem gate_nonneg (e : Link) (σ : Bool) {r : ℝ} (h : r ∈ Set.Icc (0:ℝ) 1) (d : Switch) :
    0 ≤ gate e σ r d := by
  cases d
  · exact sub_nonneg.mpr h.2
  · exact mul_nonneg h.1 (draw_nonneg _ _ _)

theorem gate_moment (e : Link) (σ : Bool) (r : ℝ) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    ∑ d, gate e σ r d * (amplitude e d s * amplitude e d t) = r * moment e σ s t := by
  rw [Fintype.sum_option,amplitude_none e h,mul_zero,zero_add]
  simp only [gate,amplitude_some,moment,mul_assoc,mul_sum]

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

abbrev ChoicePair (F : Type) := Tag F × Switch × Switch

def halfWeight (a : Atom F) (k : Tag F) : Switch → ℝ :=
  gate (owner k) (pole a k) (rate P ρ a k)

def edgeWeight (a b : Atom F) (u : ChoicePair F) :=
  (Fintype.card (Tag F) : ℝ)⁻¹ *
    (halfWeight P ρ a u.1 u.2.1 * halfWeight P ρ b u.1 u.2.2)

theorem tag_pos : 0 < (Fintype.card (Tag F) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨.inl ((0,0,0),0)⟩)

theorem edge_total (a b : Atom F) : ∑ u, edgeWeight P ρ a b u = 1 := by
  simp only [edgeWeight,Fintype.sum_prod_type,halfWeight,← mul_sum,gate_total,mul_one,
    sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel₀ (tag_pos (F := F)).ne'

def word (u : ChoicePair F) (γ : Link) : Setting × Setting :=
  (channel (owner u.1) u.2.1 γ,channel (owner u.1) u.2.2 γ)

def pairSignal (w : Setting × Setting) := signal w.1 * signal w.2
def maskValue (w : Link → Setting × Setting) (s : Mask) := ∏ γ ∈ s, pairSignal (w γ)

omit [Fintype F] [Field F] in
theorem word_value (u : ChoicePair F) (s : Mask) :
    maskValue (word u) s = amplitude (owner u.1) u.2.1 s * amplitude (owner u.1) u.2.2 s := by
  simp only [maskValue,pairSignal,word,prod_mul_distrib,amplitude]

def edgeMoment (a b : Atom F) (s t : Mask) := ∑ u, edgeWeight P ρ a b u *
    (maskValue (word u) s * maskValue (word u) t)

theorem edge_empty (a b : Atom F) : edgeMoment P ρ a b ∅ ∅ = 1 := by
  simp [edgeMoment,maskValue,edge_total]

theorem edge_raw (a b : Atom F) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    edgeMoment P ρ a b s t = (Fintype.card (Tag F) : ℝ)⁻¹ *
      ∑ k, rate P ρ a k * rate P ρ b k * overlapAt a b s t k := by
  rw [edgeMoment,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro k _
  let m (a : Atom F) (d : Switch) :=
    halfWeight P ρ a k d * (amplitude (owner k) d s * amplitude (owner k) d t)
  have he (a : Atom F) : ∑ d, m a d = rate P ρ a k * moment (owner k) (pole a k) s t :=
    gate_moment _ _ _ h
  calc
    _ = (Fintype.card (Tag F) : ℝ)⁻¹ * ((∑ d, m a d) * ∑ d, m b d) := by
      rw [Fintype.sum_prod_type,Fintype.sum_mul_sum,mul_sum]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [edgeWeight,word_value,m]
      ring
    _ = _ := by rw [he,he,overlapAt]; ring

end
end HG.KNRS.Tetra
end KNRSMod23

-- Module 24: Projects.HG.KNRS.FaceMoments
section KNRSMod24
/-! # Eliminate the independent edge variables from a face-labelled product -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def mixScale (a b : Atom F) := (Fintype.card (Tag F) : ℝ)⁻¹ *
    Real.exp (ρ * (P.pair (kind a) (kind b) - topScore P))

theorem edge_nonempty (a b : Atom F) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    edgeMoment P ρ a b s t = mixScale P ρ a b * coupling P ρ a b s t := by
  rw [edge_raw P ρ a b h, mixScale, mul_assoc]
  congr 1
  let v (k : Tag F) := rate P ρ a k * rate P ρ b k * overlapAt a b s t k
  have hn : ∑ k : {k : Tag F // ¬ common a b k}, v k.val = 0 := by
    apply sum_eq_zero
    intro k _
    have hh := k.property
    unfold v rate
    split_ifs with ha hb
    · exact (hh ⟨ha,hb⟩).elim
    all_goals simp
  rw [← Fintype.sum_subtype_add_sum_subtype (common a b) v,hn,add_zero]
  unfold coupling
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold v
  rw [rate_product P ρ k.property,mul_assoc]

def weightFactor (f : Node → Atom F) (β : Pattern) (s : Step) :=
  edgeMoment P ρ (f (src s)) (f (dst s)) (β (sideA s.1)) (β (sideB s.1))

def totalScale (f : Node → Atom F) :=
  ∏ s : Step, mixScale P ρ (f (src s)) (f (dst s))

theorem weight_not_linked (f : Node → Atom F) {β : Pattern} (hn : ¬ Linked β) :
    (∏ s : Step, weightFactor P ρ f β s) = 0 := by
  unfold Linked at hn
  push Not at hn
  obtain ⟨e,hd,hh⟩ := hn
  have h : ¬ (β (sideA e) = ∅ ∧ β (sideB e) = ∅) := fun he => (hh he.1).ne_empty he.2
  let s : Step := ⟨e,(0 : Fin (internal e+1))⟩
  apply prod_eq_zero (mem_univ s)
  unfold weightFactor
  rw [edge_nonempty P ρ _ _ h]
  apply mul_eq_zero_of_right
  unfold coupling
  apply sum_eq_zero
  intro k _
  simp only [overlapAt,moment_disjoint _ _ hd h,mul_zero]

theorem weight_product (f : Node → Atom F) {β : Pattern} (hne : β ≠ blank) :
    (∏ s : Step, weightFactor P ρ f β s) = totalScale P ρ f * patternTerm P ρ f β := by
  by_cases h : Linked β
  · unfold totalScale patternTerm
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro s _
    exact edge_nonempty P ρ _ _ (fun he => (h.all hne _).ne_empty he.1)
  · rw [weight_not_linked P ρ f h,not_ne_iff.mp (mt (term_linked P ρ) h),mul_zero]

theorem weight_blank (f : Node → Atom F) :
    (∏ s : Step, weightFactor P ρ f blank s) = 1 :=
  prod_eq_one fun _ _ => edge_empty _ _ _ _

theorem face_sum (f : Node → Atom F) :
    (∑ β : Pattern, ∏ s : Step, weightFactor P ρ f β s) =
      1 + totalScale P ρ f * leading P ρ f := by
  have he (β : Pattern) :
      (∏ s : Step, weightFactor P ρ f β s) =
        (if β = blank then 1 else 0) +
          totalScale P ρ f * (if β = blank then 0 else patternTerm P ρ f β) := by
    by_cases h : β = blank
    · subst β
      simp [weight_blank]
    · rw [if_neg h,if_neg h,zero_add,weight_product P ρ f h]
  simp only [he,sum_add_distrib, ← mul_sum,leading]
  simp

end
end HG.KNRS.Tetra
end KNRSMod24

-- Module 25: Projects.HG.KNRS.TypeLaw
section KNRSMod25
/-! # Exact normalization of the type sum and strict inequality for the limiting law -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)
open KNRSKernels

def normalizer (F : Type) [Fintype F] :=
  ∑ a : Atom F, Real.exp (ρ * P.vertex (kind a))

theorem normalizer_pos : 0 < normalizer P ρ F := by
  unfold normalizer
  exact sum_pos (fun _ _ => Real.exp_pos _) (univ_nonempty)

def typeLaw : FiniteProbability (Atom F) where
  weight a := Real.exp (ρ * P.vertex (kind a)) / normalizer P ρ F
  nonneg _ := div_nonneg (Real.exp_pos _).le (normalizer_pos P ρ).le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (normalizer_pos P ρ (F := F)).ne'

def commonScale (F : Type) [Fintype F] :=
  (normalizer P ρ F)⁻¹ ^ 22 * (Fintype.card (Tag F) : ℝ)⁻¹ ^ 24 *
    Real.exp (ρ * (P.total cls - 24 * topScore P))

theorem commonScale_pos : 0 < commonScale P ρ F := by
  unfold commonScale
  exact mul_pos (mul_pos (pow_pos (inv_pos.mpr (normalizer_pos P ρ)) _)
    (pow_pos (inv_pos.mpr tag_pos) _)) (Real.exp_pos _)

theorem scale_assignment (f : Node → Atom F) :
    (typeLaw P ρ).assignmentMass f * totalScale P ρ f =
      commonScale P ρ F * Real.exp (ρ * (P.total (kind ∘ f) - P.total cls)) := by
  simp only [FiniteProbability.assignmentMass,typeLaw,div_eq_mul_inv,totalScale,mixScale,
    prod_mul_distrib,prod_const,card_univ,order,steps,← Real.exp_sum,← mul_sum,
    sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_ofNat,commonScale]
  let v := ∑ x, P.vertex (kind (f x))
  let m := ∑ s : Step, P.pair (kind (f (src s))) (kind (f (dst s)))
  have he : Real.exp (ρ * v) * Real.exp (ρ * (m - 24 * topScore P)) =
      Real.exp (ρ * (P.total cls - 24 * topScore P)) *
        Real.exp (ρ * (P.total (kind ∘ f) - P.total cls)) := by
    rw [← Real.exp_add,← Real.exp_add]
    change Real.exp _ = Real.exp (_ + ρ * (v+m - P.total cls))
    congr 1
    ring
  rw [mul_assoc (_ * _) (Real.exp _) (Real.exp _), ← he]
  ring

def limitValue (F : Type) [Field F] [Fintype F] : ℝ :=
  ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
    (∑ β : Pattern, ∏ s : Step, weightFactor P ρ f β s)

theorem limit_formula :
    limitValue P ρ F = 1 + commonScale P ρ F *
      ∑ f : Node → Atom F, relative P ρ f := by
  unfold limitValue
  simp only [face_sum,mul_add,mul_one,sum_add_distrib]
  rw [mul_sum]
  congr 1
  · unfold FiniteProbability.assignmentMass
    rw [← Fintype.prod_sum]
    simp only [FiniteProbability.total,prod_const_one]
  apply sum_congr rfl
  intro f _
  rw [← mul_assoc,scale_assignment,mul_assoc,relative]

theorem negative_limit (h : ∑ f : Node → Atom F, relative P ρ f < 0) :
    limitValue P ρ F < 1 := by
  rw [limit_formula]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (commonScale_pos P ρ) h)

theorem exists_negative_limit :
    ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p), ∃ L : Score, ∃ r : ℝ,
      0 < r ∧ limitValue L r (ZMod p) < 1 := by
  obtain ⟨p,hp,L,r,hr,h⟩ := pinning_parameters
  exact ⟨p,hp,L,r,hr,negative_limit L r h⟩

end
end HG.KNRS.Tetra
end KNRSMod25
