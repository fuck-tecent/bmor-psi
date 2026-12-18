import Mathlib

/-!
# Shared Core Interface for Refutation of Kaplansky Idempotent Conjecture

This module freezes all shared definitions, structures, and quantitative
constants used across the six parallel builder modules:
- Signed letters, words, and immersed labeled graphs (`LabeledGraph`)
- Cone group (`ConeGroup`) and cellular chain complex boundary `d2`
- Combinatorial dart maps (`DartMap`), planarity, and reduced cone pictures
- Path systems, interval pairings, and `PatternFree`
- Abstract two-part design (`TwoPartDesign`) and labeled configuration space
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section AlphabetAndGraphs

/-- A signed letter over a generator set `S`: `(s, true)` represents `s`,
    and `(s, false)` represents its inverse. -/
abbrev SignedLetter (S : Type) : Type := S × Bool

/-- Fixed-point-free involution on signed letters. -/
def invLetter {S : Type} (l : SignedLetter S) : SignedLetter S :=
  (l.1, !l.2)

@[simp]
lemma invLetter_invLetter {S : Type} (l : SignedLetter S) :
    invLetter (invLetter l) = l := by
  cases l with
  | mk s b =>
    cases b <;> rfl

lemma invLetter_ne_self {S : Type} (l : SignedLetter S) :
    invLetter l ≠ l := by
  cases l with
  | mk s b =>
    cases b <;> simp [invLetter]

/-- Formal inverse of a word of signed letters. -/
def invWord {S : Type} (w : List (SignedLetter S)) : List (SignedLetter S) :=
  (w.map invLetter).reverse

@[simp]
lemma invWord_nil {S : Type} : invWord ([] : List (SignedLetter S)) = [] := rfl

lemma invWord_append {S : Type} (w₁ w₂ : List (SignedLetter S)) :
    invWord (w₁ ++ w₂) = invWord w₂ ++ invWord w₁ := by
  simp [invWord, List.map_append, List.reverse_append]

lemma invWord_invWord {S : Type} (w : List (SignedLetter S)) :
    invWord (invWord w) = w := by
  simp [invWord, List.map_reverse, List.map_map, Function.comp_def]

/-- A finite immersed labeled graph on vertex type `V` over the signed alphabet `S × Bool`.
    Each vertex has at most one outgoing edge per signed letter, and reversing
    an edge negates its letter. -/
structure LabeledGraph (S V : Type) [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V] where
  step : V → SignedLetter S → Option V
  step_symm : ∀ x l y, step x l = some y → step y (invLetter l) = some x

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

lemma LabeledGraph.step_iff (Γ : LabeledGraph S V) (x y : V) (l : SignedLetter S) :
    Γ.step x l = some y ↔ Γ.step y (invLetter l) = some x := by
  constructor
  · exact Γ.step_symm x l y
  · intro h
    have h2 := Γ.step_symm y (invLetter l) x h
    simpa using h2

/-- Follow a word of signed letters starting from a vertex in `Γ`. -/
def LabeledGraph.follow (Γ : LabeledGraph S V) : V → List (SignedLetter S) → Option V
  | x, [] => some x
  | x, l :: w => (Γ.step x l).bind (fun y => Γ.follow y w)

@[simp]
lemma LabeledGraph.follow_nil (Γ : LabeledGraph S V) (x : V) :
    Γ.follow x [] = some x := rfl

@[simp]
lemma LabeledGraph.follow_cons (Γ : LabeledGraph S V) (x : V)
    (l : SignedLetter S) (w : List (SignedLetter S)) :
    Γ.follow x (l :: w) = (Γ.step x l).bind (fun y => Γ.follow y w) := rfl

lemma LabeledGraph.follow_append (Γ : LabeledGraph S V) (x : V)
    (w₁ w₂ : List (SignedLetter S)) :
    Γ.follow x (w₁ ++ w₂) = (Γ.follow x w₁).bind (fun y => Γ.follow y w₂) := by
  induction w₁ generalizing x with
  | nil => simp
  | cons l w ih =>
    simp only [List.cons_append, follow_cons]
    cases h : Γ.step x l with
    | none => simp
    | some y => exact ih y

lemma LabeledGraph.follow_invWord (Γ : LabeledGraph S V) (x y : V)
    (w : List (SignedLetter S)) (h : Γ.follow x w = some y) :
    Γ.follow y (invWord w) = some x := by
  induction w generalizing x y with
  | nil =>
    simp only [follow_nil, Option.some.injEq] at h
    subst h
    rfl
  | cons l w ih =>
    simp only [follow_cons] at h
    cases hs : Γ.step x l with
    | none => simp [hs] at h
    | some z =>
      simp only [hs, Option.bind_some] at h
      have h1 := ih z y h
      have h2 := Γ.step_symm x l z hs
      have hw : invWord (l :: w) = invWord w ++ [invLetter l] := by
        simp [invWord]
      rw [hw, Γ.follow_append, h1]
      simp [h2]

/-- The set of outgoing edge labels (link) at a vertex of `Γ`. -/
def LabeledGraph.outLabels (Γ : LabeledGraph S V) (x : V) : Finset (SignedLetter S) :=
  Finset.univ.filter (fun l => (Γ.step x l).isSome)

/-- An oriented edge of `Γ`. -/
structure OrientedEdge (Γ : LabeledGraph S V) where
  src : V
  letter : SignedLetter S
  dst : V
  hstep : Γ.step src letter = some dst

lemma OrientedEdge.ext {Γ : LabeledGraph S V}
    {e₁ e₂ : OrientedEdge Γ} (hs : e₁.src = e₂.src) (hl : e₁.letter = e₂.letter) :
    e₁ = e₂ := by
  cases e₁ with
  | mk s₁ l₁ d₁ h₁ =>
    cases e₂ with
    | mk s₂ l₂ d₂ h₂ =>
      simp only at hs hl
      subst hs
      subst hl
      have hd : d₁ = d₂ := Option.some.inj (h₁.symm.trans h₂)
      subst hd
      rfl

instance instDecidableEqOrientedEdge (Γ : LabeledGraph S V) :
    DecidableEq (OrientedEdge Γ) := fun e₁ e₂ =>
  if h : e₁.src = e₂.src ∧ e₁.letter = e₂.letter then
    isTrue (OrientedEdge.ext h.1 h.2)
  else
    isFalse (fun heq => h (by cases heq; exact ⟨rfl, rfl⟩))

/-- Equivalence between oriented edges and valid `(src, letter)` pairs. -/
def OrientedEdge.equivSubtype (Γ : LabeledGraph S V) :
    OrientedEdge Γ ≃ { p : V × SignedLetter S // (Γ.step p.1 p.2).isSome } where
  toFun e := ⟨(e.src, e.letter), by rw [e.hstep]; rfl⟩
  invFun p := ⟨p.1.1, p.1.2, (Γ.step p.1.1 p.1.2).get p.2, by simp⟩
  left_inv _ := OrientedEdge.ext rfl rfl
  right_inv _ := by ext <;> rfl

instance instFintypeOrientedEdge (Γ : LabeledGraph S V) : Fintype (OrientedEdge Γ) :=
  Fintype.ofEquiv _ (OrientedEdge.equivSubtype Γ).symm

/-- Reversed oriented edge. -/
def OrientedEdge.rev {Γ : LabeledGraph S V} (e : OrientedEdge Γ) : OrientedEdge Γ where
  src := e.dst
  letter := invLetter e.letter
  dst := e.src
  hstep := Γ.step_symm e.src e.letter e.dst e.hstep

@[simp]
lemma OrientedEdge.rev_rev {Γ : LabeledGraph S V} (e : OrientedEdge Γ) :
    e.rev.rev = e := by
  apply OrientedEdge.ext
  · rfl
  · exact invLetter_invLetter e.letter

lemma OrientedEdge.rev_ne_self {Γ : LabeledGraph S V} (e : OrientedEdge Γ) :
    e.rev ≠ e := by
  intro h
  have hl : e.rev.letter = e.letter := congrArg OrientedEdge.letter h
  exact invLetter_ne_self e.letter hl

/-- Two oriented edges traverse the same undirected edge of `Γ`. -/
def OrientedEdge.sameUndirected {Γ : LabeledGraph S V} (e₁ e₂ : OrientedEdge Γ) : Prop :=
  e₁ = e₂ ∨ e₁ = e₂.rev

/-- Positive oriented edges of `Γ` (indexing 2-cells of the cone complex). -/
abbrev LabeledGraph.PosEdge (Γ : LabeledGraph S V) : Type :=
  { p : V × S // (Γ.step p.1 (p.2, true)).isSome }

def LabeledGraph.PosEdge.src {Γ : LabeledGraph S V} (e : Γ.PosEdge) : V := e.1.1

def LabeledGraph.PosEdge.gen {Γ : LabeledGraph S V} (e : Γ.PosEdge) : S := e.1.2

def LabeledGraph.PosEdge.dst {Γ : LabeledGraph S V} (e : Γ.PosEdge) : V :=
  (Γ.step e.1.1 (e.1.2, true)).get e.2

lemma LabeledGraph.PosEdge.hstep {Γ : LabeledGraph S V} (e : Γ.PosEdge) :
    Γ.step e.src (e.gen, true) = some e.dst := by
  simp [PosEdge.src, PosEdge.gen, PosEdge.dst]

/-- A non-empty valid path of oriented edges in `Γ`. -/
def IsValidPath (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ)) : Prop :=
  p ≠ [] ∧
  ∀ (i : ℕ) (h : i + 1 < p.length),
    (p[i + 1]'h).src = (p[i]'(Nat.lt_of_succ_lt h)).dst

/-- An immersed (non-backtracking) non-empty path in `Γ`. -/
def IsImmersedPath (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ)) : Prop :=
  IsValidPath Γ p ∧
  ∀ (i : ℕ) (h : i + 1 < p.length),
    (p[i + 1]'h).letter ≠ invLetter (p[i]'(Nat.lt_of_succ_lt h)).letter

/-- A cyclically immersed non-empty closed path in `Γ`. -/
def IsCyclicallyImmersed (Γ : LabeledGraph S V) (p : List (OrientedEdge Γ)) : Prop :=
  IsImmersedPath Γ p ∧
  ∀ (h : 0 < p.length),
    (p[0]'h).src = (p[p.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).dst ∧
    (p[0]'h).letter ≠ invLetter (p[p.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).letter

/-- Every non-empty cyclically immersed closed path in `Γ` has length at least `L`. -/
def GirthGe (Γ : LabeledGraph S V) (L : ℕ) : Prop :=
  ∀ p : List (OrientedEdge Γ), IsCyclicallyImmersed Γ p → L ≤ p.length

lemma girthGe_mono {Γ : LabeledGraph S V} {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) (hg : GirthGe Γ L₂) :
    GirthGe Γ L₁ :=
  fun p hp => le_trans h (hg p hp)

lemma girthGe_two_no_loops {Γ : LabeledGraph S V} (hg : GirthGe Γ 2)
    (x : V) (l : SignedLetter S) :
    Γ.step x l ≠ some x := by
  intro hstep
  let e : OrientedEdge Γ := ⟨x, l, x, hstep⟩
  have hcyc : IsCyclicallyImmersed Γ [e] := by
    refine ⟨⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩, ?_⟩
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · intro _
      refine ⟨rfl, ?_⟩
      exact (invLetter_ne_self l).symm
  have hlen := hg [e] hcyc
  simp at hlen

/-- Vertex `v` is reachable from `u` in at most `k` steps in `Γ`. -/
def ReachableIn (Γ : LabeledGraph S V) (k : ℕ) (u v : V) : Prop :=
  ∃ w : List (SignedLetter S), w.length ≤ k ∧ Γ.follow u w = some v

/-- Vertices `u` and `v` lie in the same connected component of `Γ`. -/
def SameComponent (Γ : LabeledGraph S V) (u v : V) : Prop :=
  ∃ k : ℕ, ReachableIn Γ k u v

/-- Every connected component of `Γ` has diameter at most `D`. -/
def DiameterLe (Γ : LabeledGraph S V) (D : ℕ) : Prop :=
  ∀ u v : V, SameComponent Γ u v → ReachableIn Γ D u v

end AlphabetAndGraphs

section ConeGroupAndChains

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Relators of the cone presentation: labels of all closed paths in `Γ`. -/
def ConeRels (Γ : LabeledGraph S V) : Set (FreeGroup S) :=
  { g | ∃ (x : V) (w : List (SignedLetter S)), Γ.follow x w = some x ∧ g = FreeGroup.mk w }

/-- The group `G_Γ` defined by the labeled graph `Γ`. -/
abbrev ConeGroup (Γ : LabeledGraph S V) : Type :=
  PresentedGroup (ConeRels Γ)

/-- Image of a signed letter in `ConeGroup Γ`. -/
def evalLetter (Γ : LabeledGraph S V) (l : SignedLetter S) : ConeGroup Γ :=
  if l.2 then PresentedGroup.of l.1 else (PresentedGroup.of l.1)⁻¹

/-- Image of a word of signed letters in `ConeGroup Γ`. -/
def evalWord (Γ : LabeledGraph S V) (w : List (SignedLetter S)) : ConeGroup Γ :=
  PresentedGroup.mk (ConeRels Γ) (FreeGroup.mk w)

@[simp]
lemma evalWord_nil (Γ : LabeledGraph S V) :
    evalWord Γ [] = 1 := rfl

lemma evalWord_append (Γ : LabeledGraph S V) (w₁ w₂ : List (SignedLetter S)) :
    evalWord Γ (w₁ ++ w₂) = evalWord Γ w₁ * evalWord Γ w₂ := by
  simp only [evalWord, ← map_mul]
  rfl

lemma evalWord_singleton (Γ : LabeledGraph S V) (l : SignedLetter S) :
    evalWord Γ [l] = evalLetter Γ l := by
  cases l with
  | mk s b =>
    cases b
    · simp only [evalWord, evalLetter, Bool.false_eq_true, ↓reduceIte, PresentedGroup.of,
        ← map_inv]
      congr 1
    · simp only [evalWord, evalLetter, ↓reduceIte, PresentedGroup.of]
      rfl

lemma evalWord_closed_eq_one (Γ : LabeledGraph S V)
    (x : V) (w : List (SignedLetter S)) (h : Γ.follow x w = some x) :
    evalWord Γ w = 1 := by
  change QuotientGroup.mk (FreeGroup.mk w) =
    (1 : FreeGroup S ⧸ Subgroup.normalClosure (ConeRels Γ))
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨x, w, h, rfl⟩

/-- Root protection at `r`: no path in `Γ` from `r` to a different vertex has
    trivial label in `ConeGroup Γ`. -/
def RootProtected (Γ : LabeledGraph S V) (r : V) : Prop :=
  ∀ (y : V) (w : List (SignedLetter S)),
    Γ.follow r w = some y → y ≠ r → evalWord Γ w ≠ 1

/-- Cellular 2-chains of the universal cover of the cone complex of `Γ`. -/
abbrev Chain2 (Γ : LabeledGraph S V) : Type :=
  (ConeGroup Γ × Γ.PosEdge) →₀ ℤ

/-- Cellular 1-chains of the universal cover of the cone complex of `Γ`. -/
abbrev Chain1 (Γ : LabeledGraph S V) : Type :=
  (ConeGroup Γ × (S ⊕ V)) →₀ ℤ

/-- Boundary of a basis 2-cell `(g, e)` in the universal cover of the cone complex. -/
noncomputable def d2Basis (Γ : LabeledGraph S V) (p : ConeGroup Γ × Γ.PosEdge) : Chain1 Γ :=
  Finsupp.single (p.1, Sum.inl p.2.gen) 1
    + Finsupp.single (p.1 * PresentedGroup.of p.2.gen, Sum.inr p.2.dst) 1
    - Finsupp.single (p.1, Sum.inr p.2.src) 1

/-- Cellular boundary map `∂₂ : C₂ → C₁` of the universal cover of the cone complex. -/
noncomputable def d2 (Γ : LabeledGraph S V) : Chain2 Γ →ₗ[ℤ] Chain1 Γ :=
  Finsupp.linearCombination ℤ (d2Basis Γ)

end ConeGroupAndChains

section DartMapsAndPictures

/-- A finite combinatorial dart map (rotation system) with explicit vertex set
    (allowing isolated vertices). Non-empty vertex fibers are single `σ`-orbits,
    and `α` is a fixed-point-free involution pairing the two half-edges of each edge. -/
structure DartMap where
  V : Type
  finV : Fintype V
  decV : DecidableEq V
  D : Type
  finD : Fintype D
  decD : DecidableEq D
  src : D → V
  α : Equiv.Perm D
  σ : Equiv.Perm D
  α_invol : ∀ d, α (α d) = d
  α_ne_self : ∀ d, α d ≠ d
  src_σ : ∀ d, src (σ d) = src d
  σ_trans : ∀ d₁ d₂, src d₁ = src d₂ → ∃ k : ℕ, (σ ^ k) d₁ = d₂

instance instFintypeDartMapV (M : DartMap) : Fintype M.V := M.finV
instance instDecidableEqDartMapV (M : DartMap) : DecidableEq M.V := M.decV
instance instFintypeDartMapD (M : DartMap) : Fintype M.D := M.finD
instance instDecidableEqDartMapD (M : DartMap) : DecidableEq M.D := M.decD

/-- Face permutation `φ = α ∘ σ⁻¹`. Group elements on a cone dart map are
    constant along `φ`-orbits. -/
def DartMap.φ (M : DartMap) : Equiv.Perm M.D := M.α * M.σ⁻¹

/-- Vertex adjacency relation induced by the edges of `M`. -/
def DartMap.Adj (M : DartMap) (u v : M.V) : Prop :=
  ∃ d : M.D, M.src d = u ∧ M.src (M.α d) = v

/-- Connected component equivalence relation on vertices of `M`. -/
def DartMap.SameComp (M : DartMap) : M.V → M.V → Prop :=
  Relation.ReflTransGen M.Adj

/-- Face equivalence relation on darts of `M` (`φ`-orbits). -/
def DartMap.SameFace (M : DartMap) (d₁ d₂ : M.D) : Prop :=
  ∃ k : ℕ, (M.φ ^ k) d₁ = d₂

/-- Number of connected components of `M` (including isolated vertices). -/
noncomputable def DartMap.numComponents (M : DartMap) : ℕ :=
  Nat.card (Quot M.SameComp)

/-- Number of face cycles (`φ`-orbits) on the darts of `M`. -/
noncomputable def DartMap.numDartFaces (M : DartMap) : ℕ :=
  Nat.card (Quot M.SameFace)

/-- Number of isolated vertices of `M`. -/
def DartMap.numIsolated (M : DartMap) : ℕ :=
  (Finset.univ.filter (fun v : M.V => ∀ d : M.D, M.src d ≠ v)).card

/-- Total face count of `M` (counting each isolated vertex as one sphere face). -/
noncomputable def DartMap.numFaces (M : DartMap) : ℕ :=
  M.numDartFaces + M.numIsolated

/-- Number of undirected edges of `M`. -/
def DartMap.numEdges (M : DartMap) : ℕ :=
  Fintype.card M.D / 2

/-- Planarity of a combinatorial dart map: Euler characteristic equals `2 * C`. -/
def DartMap.IsPlanar (M : DartMap) : Prop :=
  (Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) =
    2 * (M.numComponents : ℤ)

/-- Adjacency in `M` restricted to vertices outside `S`. -/
def DartMap.AdjAvoid (M : DartMap) (S : Finset M.V) (u v : M.V) : Prop :=
  u ∉ S ∧ v ∉ S ∧ M.Adj u v

/-- Same connected component in `M` after deleting vertices in `S`. -/
def DartMap.SameCompAfterDelete (M : DartMap) (S : Finset M.V) (u v : M.V) : Prop :=
  u ∉ S ∧ v ∉ S ∧ Relation.ReflTransGen (M.AdjAvoid S) u v

/-- `C` is a connected component of `M` after deleting vertex set `S`. -/
def DartMap.IsComponentAfterDelete (M : DartMap) (S C : Finset M.V) : Prop :=
  C.Nonempty ∧ ∃ u ∈ C, ∀ v : M.V, v ∈ C ↔ M.SameCompAfterDelete S u v

/-- A reduced spherical cone picture over `Γ`. -/
structure ReducedSphericalPicture {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V) where
  map : DartMap
  planar : map.IsPlanar
  nonempty_disks : Nonempty map.V
  disk_nonempty : ∀ v : map.V, ∃ d : map.D, map.src d = v
  edge : map.D → OrientedEdge Γ
  follow_σ : ∀ d : map.D, (edge (map.σ d)).src = (edge d).dst
  immersed_σ : ∀ d : map.D, (edge (map.σ d)).letter ≠ invLetter (edge d).letter
  match_α : ∀ d : map.D, (edge (map.α d)).letter = invLetter (edge d).letter
  reduced_α : ∀ d : map.D, ¬ (edge d).sameUndirected (edge (map.α d))

/-- A reduced rooted cone picture over `Γ` with root `r`. -/
structure ReducedRootedPicture {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V) (r : V) where
  map : DartMap
  planar : map.IsPlanar
  outer : map.V
  has_cone_disk : ∃ v : map.V, v ≠ outer
  disk_nonempty : ∀ v : map.V, ∃ d : map.D, map.src d = v
  breakDart : map.D
  breakDart_src : map.src breakDart = outer
  edge : map.D → OrientedEdge Γ
  starts_at_root : (edge breakDart).src = r
  follow_σ : ∀ d : map.D, map.σ d ≠ breakDart → (edge (map.σ d)).src = (edge d).dst
  immersed_σ : ∀ d : map.D, map.σ d ≠ breakDart →
    (edge (map.σ d)).letter ≠ invLetter (edge d).letter
  match_α : ∀ d : map.D, (edge (map.α d)).letter = invLetter (edge d).letter
  reduced_α : ∀ d : map.D, ¬ (edge d).sameUndirected (edge (map.α d))

end DartMapsAndPictures

section PatternFreeSection

/-- Recursive planar separation constant `2 * sqrt 2 / (1 - sqrt (2 / 3))`. -/
noncomputable def Csep : ℝ :=
  2 * Real.sqrt 2 / (1 - Real.sqrt (2 / 3))

/-- Short-closure length constant `D_0`. -/
noncomputable def patD0 (d : ℕ) (lam : ℝ) : ℕ :=
  Nat.ceil ((d : ℝ) + 4 * lam + 8)

/-- Piece-length threshold `U`. -/
noncomputable def patU (ε : ℝ) (d : ℕ) (lam : ℝ) : ℕ :=
  max 3 (Nat.ceil (96 * (patD0 d lam : ℝ) / ε))

/-- Planar separator deletion fraction `η`. -/
noncomputable def patEta (ε : ℝ) (d : ℕ) (lam : ℝ) : ℝ :=
  min (1 / (32 * (patU ε d lam : ℝ))) (ε / (64 * (patU ε d lam : ℝ)))

/-- Maximum number of paths in a bounded pattern `K_0`. -/
noncomputable def patK0 (ε : ℝ) (d : ℕ) (lam : ℝ) : ℕ :=
  max 1 (Nat.ceil ((Csep / patEta ε d lam) ^ 2))

/-- Maximum total length multiplier `C = K_0 (U + D_0)`. -/
noncomputable def patC (ε : ℝ) (d : ℕ) (lam : ℝ) : ℝ :=
  (patK0 ε d lam : ℝ) * ((patU ε d lam : ℝ) + (patD0 d lam : ℝ))

/-- Maximum number of interval pairs `I = ceil(192 C)`. -/
noncomputable def patI (ε : ℝ) (d : ℕ) (lam : ℝ) : ℕ :=
  Nat.ceil (192 * patC ε d lam)

lemma one_le_patK0 (ε : ℝ) (d : ℕ) (lam : ℝ) : 1 ≤ patK0 ε d lam :=
  le_max_left 1 _

lemma one_le_patC (ε : ℝ) (d : ℕ) (lam : ℝ) : 1 ≤ patC ε d lam := by
  have hk : (1 : ℝ) ≤ (patK0 ε d lam : ℝ) := by
    exact_mod_cast one_le_patK0 ε d lam
  have hu0 : 3 ≤ patU ε d lam := le_max_left 3 _
  have hu : (3 : ℝ) ≤ (patU ε d lam : ℝ) := by exact_mod_cast hu0
  have hd : (0 : ℝ) ≤ (patD0 d lam : ℝ) := Nat.cast_nonneg _
  dsimp only [patC]
  nlinarith

/-- A pair of linear intervals on two paths among `Fin k`. -/
structure IntervalPair (k : ℕ) where
  p1 : Fin k
  a1 : ℕ
  p2 : Fin k
  a2 : ℕ
  len : ℕ
  len_pos : 0 < len

/-- Membership of an occurrence `(f, pos)` in side `b` (`false` = left, `true` = right)
    of an interval pair `ip`. -/
def IntervalPair.contains {k : ℕ} (ip : IntervalPair k) (b : Bool)
    (f : Fin k) (pos : ℕ) : Prop :=
  if b then f = ip.p2 ∧ ip.a2 ≤ pos ∧ pos < ip.a2 + ip.len
  else f = ip.p1 ∧ ip.a1 ≤ pos ∧ pos < ip.a1 + ip.len

/-- A violating paired path system in `Γ` with parameters `(K0, C, I, ε, L)`
    and possible rooted path at root `r`. -/
structure PairedPathSystem {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V]
    (Γ : LabeledGraph S V) (r : V) (K0 : ℕ) (C : ℝ) (I : ℕ) (ε : ℝ) (L : ℕ) where
  k : ℕ
  hk_le : k ≤ K0
  hasRoot : Bool
  paths : Fin k → List (OrientedEdge Γ)
  root_spec : hasRoot = true →
    ∃ hk0 : 0 < k,
      IsImmersedPath Γ (paths ⟨0, hk0⟩) ∧
      ∀ hlen : 0 < (paths ⟨0, hk0⟩).length, ((paths ⟨0, hk0⟩)[0]'hlen).src = r
  closed_spec : ∀ i : Fin k, (hasRoot = true → i.1 ≠ 0) → IsCyclicallyImmersed Γ (paths i)
  total_len_ge : L ≤ ∑ i : Fin k, (paths i).length
  total_len_le : ((∑ i : Fin k, (paths i).length : ℕ) : ℝ) ≤ C * (L : ℝ)
  m : ℕ
  hm_le : m ≤ I
  pairs : Fin m → IntervalPair k
  in_bounds_1 : ∀ j : Fin m, (pairs j).a1 + (pairs j).len ≤ (paths (pairs j).p1).length
  in_bounds_2 : ∀ j : Fin m, (pairs j).a2 + (pairs j).len ≤ (paths (pairs j).p2).length
  disjoint_sides : ∀ (j₁ j₂ : Fin m) (b₁ b₂ : Bool),
    (j₁, b₁) ≠ (j₂, b₂) →
    ∀ (f : Fin k) (pos : ℕ), ¬ ((pairs j₁).contains b₁ f pos ∧ (pairs j₂).contains b₂ f pos)
  match_rev : ∀ (j : Fin m) (t : ℕ) (ht : t < (pairs j).len),
    let ip := pairs j
    let h1 : ip.a1 + t < (paths ip.p1).length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) (in_bounds_1 j)
    let h2 : ip.a2 + (ip.len - 1 - t) < (paths ip.p2).length := by
      have hsub : (pairs j).len - 1 - t < (pairs j).len := by omega
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsub _) (in_bounds_2 j)
    let e1 := (paths ip.p1)[ip.a1 + t]'h1
    let e2 := (paths ip.p2)[ip.a2 + (ip.len - 1 - t)]'h2
    e2.letter = invLetter e1.letter ∧ ¬ e1.sameUndirected e2
  unpaired_le :
    let H := ∑ i : Fin k, (paths i).length
    let P := 2 * ∑ j : Fin m, (pairs j).len
    (H : ℝ) - (P : ℝ) ≤ ε * (H : ℝ)

/-- Deterministic pattern-free criterion at scale `L` with root `r`. -/
structure PatternFree {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V]
    (ε : ℝ) (d : ℕ) (lam : ℝ) (L : ℕ) (Γ : LabeledGraph S V) (r : V) : Prop where
  min_deg : ∀ x : V, 5 ≤ (Γ.outLabels x).card
  girth_ge : GirthGe Γ L
  diam_le : DiameterLe Γ (d * L)
  card_log_le : Real.log (Fintype.card V : ℝ) ≤ lam * (L : ℝ) * Real.log 2
  no_pattern : ¬ Nonempty (PairedPathSystem Γ r (patK0 ε d lam) (patC ε d lam) (patI ε d lam) ε L)

end PatternFreeSection

section DesignAndConfigModel

/-- Weight of a word of length `h` with respect to a turn matrix `wMat`. -/
def wordWeight {S : Type} (wMat : SignedLetter S → SignedLetter S → ℝ)
    {h : ℕ} (w : Fin h → SignedLetter S) : ℝ :=
  ∏ i : Fin (h - 1), wMat (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)

/-- Abstract interface of a balanced two-part finite-geometry design with
    char-2 parity handshake and exponential collision-matrix decay. -/
structure TwoPartDesign where
  S : Type
  finS : Fintype S
  decS : DecidableEq S
  nonemptyS : Nonempty S
  dMin : ℕ
  dMax : ℕ
  hdMin : 5 ≤ dMin
  hdLe : dMin ≤ dMax
  pMin : ℝ
  hpMin_pos : 0 < pMin
  hpMin_le_one : pMin ≤ 1
  wMat : SignedLetter S → SignedLetter S → ℝ
  wMat_nonneg : ∀ a b, 0 ≤ wMat a b
  wMat_le_one : ∀ a b, wMat a b ≤ 1
  wMat_inv_zero : ∀ a, wMat a (invLetter a) = 0
  wMin : ℝ
  hwMin_pos : 0 < wMin
  hwMin_le : ∀ a b, b ≠ invLetter a → wMin ≤ wMat a b
  δ : ℝ
  hδ_pos : 0 < δ
  h0 : ℕ
  wordWeight_sq_sum_le : ∀ h : ℕ, h0 ≤ h →
    ∑ w : Fin h → SignedLetter S, (wordWeight wMat w) ^ 2 ≤ Real.exp (-2 * δ * (h : ℝ))
  VA : ℕ → Type
  finVA : ∀ r, Fintype (VA r)
  decVA : ∀ r, DecidableEq (VA r)
  VB : ℕ → Type
  finVB : ∀ r, Fintype (VB r)
  decVB : ∀ r, DecidableEq (VB r)
  linkA : ∀ r, VA r → Finset (SignedLetter S)
  linkB : ∀ r, VB r → Finset (SignedLetter S)
  xA : ∀ r, VA r
  xB : ∀ r, VB r
  degA : ∀ r (x : VA r), dMin ≤ (linkA r x).card ∧ (linkA r x).card ≤ dMax
  degB : ∀ r (y : VB r), dMin ≤ (linkB r y).card ∧ (linkB r y).card ≤ dMax
  balancedA : ∀ r (t : SignedLetter S),
    (@Finset.univ (VA r) (finVA r) |>.filter (fun x => t ∈ linkA r x)).card =
      (@Finset.univ (VA r) (finVA r) |>.filter (fun x => invLetter t ∈ linkA r x)).card
  balancedB : ∀ r (t : SignedLetter S),
    (@Finset.univ (VB r) (finVB r) |>.filter (fun y => t ∈ linkB r y)).card =
      (@Finset.univ (VB r) (finVB r) |>.filter (fun y => invLetter t ∈ linkB r y)).card
  pMinA : ∀ r (t : SignedLetter S),
    pMin * ((@Fintype.card (VA r) (finVA r) + @Fintype.card (VB r) (finVB r) : ℕ) : ℝ) ≤
      ((@Finset.univ (VA r) (finVA r) |>.filter (fun x => t ∈ linkA r x)).card : ℝ)
  pMinB : ∀ r (t : SignedLetter S),
    pMin * ((@Fintype.card (VA r) (finVA r) + @Fintype.card (VB r) (finVB r) : ℕ) : ℝ) ≤
      ((@Finset.univ (VB r) (finVB r) |>.filter (fun y => t ∈ linkB r y)).card : ℝ)
  turnA : ∀ r (a b : SignedLetter S), b ≠ invLetter a →
    ((@Finset.univ (VA r) (finVA r) |>.filter (fun x => invLetter a ∈ linkA r x ∧ b ∈ linkA r x)).card : ℝ) ≤
      ((@Finset.univ (VA r) (finVA r) |>.filter (fun x => a ∈ linkA r x)).card : ℝ) *
        (1 + 1 / (4 * ((r : ℝ) + 1))) * wMat a b
  turnB : ∀ r (a b : SignedLetter S), b ≠ invLetter a →
    ((@Finset.univ (VB r) (finVB r) |>.filter (fun y => invLetter a ∈ linkB r y ∧ b ∈ linkB r y)).card : ℝ) ≤
      ((@Finset.univ (VB r) (finVB r) |>.filter (fun y => a ∈ linkB r y)).card : ℝ) *
        (1 + 1 / (4 * ((r : ℝ) + 1))) * wMat a b
  even_xA : ∀ r, Even (linkA r (xA r)).card
  odd_AA : ∀ r (x x' : VA r), (x, x') ≠ (xA r, xA r) → Odd ((linkA r x ∩ linkA r x').card)
  odd_AB : ∀ r (x : VA r) (y : VB r), Odd ((linkA r x ∩ linkB r y).card)
  hn_tendsto : ∀ N : ℕ, ∃ R : ℕ, ∀ r ≥ R,
    N ≤ @Fintype.card (VA r) (finVA r) + @Fintype.card (VB r) (finVB r)

instance instFintypeDesignS (D : TwoPartDesign) : Fintype D.S := D.finS
instance instDecidableEqDesignS (D : TwoPartDesign) : DecidableEq D.S := D.decS
instance instNonemptyDesignS (D : TwoPartDesign) : Nonempty D.S := D.nonemptyS
instance instFintypeDesignVA (D : TwoPartDesign) (r : ℕ) : Fintype (D.VA r) := D.finVA r
instance instDecidableEqDesignVA (D : TwoPartDesign) (r : ℕ) : DecidableEq (D.VA r) := D.decVA r
instance instFintypeDesignVB (D : TwoPartDesign) (r : ℕ) : Fintype (D.VB r) := D.finVB r
instance instDecidableEqDesignVB (D : TwoPartDesign) (r : ℕ) : DecidableEq (D.VB r) := D.decVB r

/-- Total number of vertices `n_r = |VA r| + |VB r|`. -/
def TwoPartDesign.n (D : TwoPartDesign) (r : ℕ) : ℕ :=
  Fintype.card (D.VA r) + Fintype.card (D.VB r)

/-- Vertices of part `A` carrying outlabel `t`. -/
abbrev VA_at (D : TwoPartDesign) (r : ℕ) (t : SignedLetter D.S) : Type :=
  { x : D.VA r // t ∈ D.linkA r x }

/-- Vertices of part `B` carrying outlabel `t`. -/
abbrev VB_at (D : TwoPartDesign) (r : ℕ) (t : SignedLetter D.S) : Type :=
  { y : D.VB r // t ∈ D.linkB r y }

/-- Two-part labeled configuration space at scale `r`. -/
structure ConfigSpace (D : TwoPartDesign) (r : ℕ) where
  matchA : ∀ s : D.S, VA_at D r (s, true) ≃ VA_at D r (s, false)
  matchB : ∀ s : D.S, VB_at D r (s, true) ≃ VB_at D r (s, false)

lemma ConfigSpace.ext {D : TwoPartDesign} {r : ℕ} {Φ₁ Φ₂ : ConfigSpace D r}
    (hA : Φ₁.matchA = Φ₂.matchA) (hB : Φ₁.matchB = Φ₂.matchB) : Φ₁ = Φ₂ := by
  cases Φ₁
  cases Φ₂
  simp only at hA hB
  subst hA
  subst hB
  rfl

/-- Equivalence identifying `ConfigSpace D r` with a finite product of `Equiv`s. -/
def ConfigSpace.equivProd (D : TwoPartDesign) (r : ℕ) :
    ConfigSpace D r ≃
      ((∀ s : D.S, VA_at D r (s, true) ≃ VA_at D r (s, false)) ×
       (∀ s : D.S, VB_at D r (s, true) ≃ VB_at D r (s, false))) where
  toFun Φ := (Φ.matchA, Φ.matchB)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeConfigSpace (D : TwoPartDesign) (r : ℕ) :
    Fintype (ConfigSpace D r) :=
  letI : DecidableEq (ConfigSpace D r) := Classical.decEq _
  Fintype.ofEquiv _ (ConfigSpace.equivProd D r).symm

/-- Step function for the two-part configuration graph `Γ_Φ`. -/
def configStep (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r) :
    (D.VA r ⊕ D.VB r) → SignedLetter D.S → Option (D.VA r ⊕ D.VB r)
  | Sum.inl x, (s, true) =>
    if h : (s, true) ∈ D.linkA r x then some (Sum.inl (Φ.matchA s ⟨x, h⟩).1) else none
  | Sum.inl x, (s, false) =>
    if h : (s, false) ∈ D.linkA r x then some (Sum.inl ((Φ.matchA s).symm ⟨x, h⟩).1) else none
  | Sum.inr y, (s, true) =>
    if h : (s, true) ∈ D.linkB r y then some (Sum.inr (Φ.matchB s ⟨y, h⟩).1) else none
  | Sum.inr y, (s, false) =>
    if h : (s, false) ∈ D.linkB r y then some (Sum.inr ((Φ.matchB s).symm ⟨y, h⟩).1) else none

@[simp]
lemma configStep_inl_true (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (x : D.VA r) (s : D.S) :
    configStep D r Φ (Sum.inl x) (s, true) =
      if h : (s, true) ∈ D.linkA r x then some (Sum.inl (Φ.matchA s ⟨x, h⟩).1) else none := rfl

@[simp]
lemma configStep_inl_false (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (x : D.VA r) (s : D.S) :
    configStep D r Φ (Sum.inl x) (s, false) =
      if h : (s, false) ∈ D.linkA r x then some (Sum.inl ((Φ.matchA s).symm ⟨x, h⟩).1) else none := rfl

@[simp]
lemma configStep_inr_true (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (y : D.VB r) (s : D.S) :
    configStep D r Φ (Sum.inr y) (s, true) =
      if h : (s, true) ∈ D.linkB r y then some (Sum.inr (Φ.matchB s ⟨y, h⟩).1) else none := rfl

@[simp]
lemma configStep_inr_false (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (y : D.VB r) (s : D.S) :
    configStep D r Φ (Sum.inr y) (s, false) =
      if h : (s, false) ∈ D.linkB r y then some (Sum.inr ((Φ.matchB s).symm ⟨y, h⟩).1) else none := rfl

/-- The two-part immersed labeled graph `Γ_Φ = Γ_A ⊔ Γ_B` induced by `Φ`. -/
def configGraph (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r) :
    LabeledGraph D.S (D.VA r ⊕ D.VB r) where
  step := configStep D r Φ
  step_symm v l w hstep := by
    cases v with
    | inl x =>
      cases l with
      | mk s b =>
        cases b
        · simp only [configStep_inl_false] at hstep
          split_ifs at hstep with h
          simp only [Option.some.injEq] at hstep
          subst hstep
          have h' : (s, true) ∈ D.linkA r ((Φ.matchA s).symm ⟨x, h⟩).1 :=
            ((Φ.matchA s).symm ⟨x, h⟩).2
          simp [invLetter, h']
        · simp only [configStep_inl_true] at hstep
          split_ifs at hstep with h
          simp only [Option.some.injEq] at hstep
          subst hstep
          have h' : (s, false) ∈ D.linkA r (Φ.matchA s ⟨x, h⟩).1 :=
            (Φ.matchA s ⟨x, h⟩).2
          simp [invLetter, h']
    | inr y =>
      cases l with
      | mk s b =>
        cases b
        · simp only [configStep_inr_false] at hstep
          split_ifs at hstep with h
          simp only [Option.some.injEq] at hstep
          subst hstep
          have h' : (s, true) ∈ D.linkB r ((Φ.matchB s).symm ⟨y, h⟩).1 :=
            ((Φ.matchB s).symm ⟨y, h⟩).2
          simp [invLetter, h']
        · simp only [configStep_inr_true] at hstep
          split_ifs at hstep with h
          simp only [Option.some.injEq] at hstep
          subst hstep
          have h' : (s, false) ∈ D.linkB r (Φ.matchB s ⟨y, h⟩).1 :=
            (Φ.matchB s ⟨y, h⟩).2
          simp [invLetter, h']

lemma configGraph_card_V (D : TwoPartDesign) (r : ℕ) :
    Fintype.card (D.VA r ⊕ D.VB r) = D.n r :=
  Fintype.card_sum

lemma configGraph_outLabels_inl (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r) (x : D.VA r) :
    (configGraph D r Φ).outLabels (Sum.inl x) = D.linkA r x := by
  ext l
  simp only [LabeledGraph.outLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  cases l with
  | mk s b =>
    cases b
    · change (configStep D r Φ (Sum.inl x) (s, false)).isSome = true ↔ (s, false) ∈ D.linkA r x
      simp only [configStep_inl_false]
      split_ifs with h <;> simp [h]
    · change (configStep D r Φ (Sum.inl x) (s, true)).isSome = true ↔ (s, true) ∈ D.linkA r x
      simp only [configStep_inl_true]
      split_ifs with h <;> simp [h]

lemma configGraph_outLabels_inr (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r) (y : D.VB r) :
    (configGraph D r Φ).outLabels (Sum.inr y) = D.linkB r y := by
  ext l
  simp only [LabeledGraph.outLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  cases l with
  | mk s b =>
    cases b
    · change (configStep D r Φ (Sum.inr y) (s, false)).isSome = true ↔ (s, false) ∈ D.linkB r y
      simp only [configStep_inr_false]
      split_ifs with h <;> simp [h]
    · change (configStep D r Φ (Sum.inr y) (s, true)).isSome = true ↔ (s, true) ∈ D.linkB r y
      simp only [configStep_inr_true]
      split_ifs with h <;> simp [h]

lemma configGraph_follow_inl (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (x : D.VA r) (w : List (SignedLetter D.S)) (v : D.VA r ⊕ D.VB r)
    (h : (configGraph D r Φ).follow (Sum.inl x) w = some v) :
    ∃ x' : D.VA r, v = Sum.inl x' := by
  induction w generalizing x with
  | nil =>
    simp only [LabeledGraph.follow_nil, Option.some.injEq] at h
    exact ⟨x, h.symm⟩
  | cons l w ih =>
    simp only [LabeledGraph.follow_cons] at h
    cases hs : (configGraph D r Φ).step (Sum.inl x) l with
    | none => simp [hs] at h
    | some u =>
      simp only [hs, Option.bind_some] at h
      have hu : ∃ x₁ : D.VA r, u = Sum.inl x₁ := by
        cases l with
        | mk s b =>
          cases b
          · simp only [configGraph, configStep_inl_false] at hs
            split_ifs at hs with hmem
            exact ⟨_, (Option.some.inj hs).symm⟩
          · simp only [configGraph, configStep_inl_true] at hs
            split_ifs at hs with hmem
            exact ⟨_, (Option.some.inj hs).symm⟩
      rcases hu with ⟨x₁, rfl⟩
      exact ih x₁ h

lemma configGraph_follow_inr (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (y : D.VB r) (w : List (SignedLetter D.S)) (v : D.VA r ⊕ D.VB r)
    (h : (configGraph D r Φ).follow (Sum.inr y) w = some v) :
    ∃ y' : D.VB r, v = Sum.inr y' := by
  induction w generalizing y with
  | nil =>
    simp only [LabeledGraph.follow_nil, Option.some.injEq] at h
    exact ⟨y, h.symm⟩
  | cons l w ih =>
    simp only [LabeledGraph.follow_cons] at h
    cases hs : (configGraph D r Φ).step (Sum.inr y) l with
    | none => simp [hs] at h
    | some u =>
      simp only [hs, Option.bind_some] at h
      have hu : ∃ y₁ : D.VB r, u = Sum.inr y₁ := by
        cases l with
        | mk s b =>
          cases b
          · simp only [configGraph, configStep_inr_false] at hs
            split_ifs at hs with hmem
            exact ⟨_, (Option.some.inj hs).symm⟩
          · simp only [configGraph, configStep_inr_true] at hs
            split_ifs at hs with hmem
            exact ⟨_, (Option.some.inj hs).symm⟩
      rcases hu with ⟨y₁, rfl⟩
      exact ih y₁ h

lemma configGraph_sameComp_inl (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (x : D.VA r) (v : D.VA r ⊕ D.VB r)
    (h : SameComponent (configGraph D r Φ) (Sum.inl x) v) :
    ∃ x' : D.VA r, v = Sum.inl x' := by
  rcases h with ⟨_, w, _, hw⟩
  exact configGraph_follow_inl D r Φ x w v hw

lemma configGraph_sameComp_inr (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (y : D.VB r) (v : D.VA r ⊕ D.VB r)
    (h : SameComponent (configGraph D r Φ) (Sum.inr y) v) :
    ∃ y' : D.VB r, v = Sum.inr y' := by
  rcases h with ⟨_, w, _, hw⟩
  exact configGraph_follow_inr D r Φ y w v hw

lemma configGraph_no_cross_comp (D : TwoPartDesign) (r : ℕ) (Φ : ConfigSpace D r)
    (x : D.VA r) (y : D.VB r) :
    ¬ SameComponent (configGraph D r Φ) (Sum.inl x) (Sum.inr y) := by
  intro h
  rcases configGraph_sameComp_inl D r Φ x (Sum.inr y) h with ⟨x', hx'⟩
  cases hx'

/-- A single-edge prescription in the two-part configuration space. -/
inductive Prescription (D : TwoPartDesign) (r : ℕ) where
  | inA (s : D.S) (x : VA_at D r (s, true)) (y : VA_at D r (s, false))
  | inB (s : D.S) (x : VB_at D r (s, true)) (y : VB_at D r (s, false))

/-- Predicate asserting that prescription `e` holds in configuration `Φ`. -/
def Prescription.holds {D : TwoPartDesign} {r : ℕ}
    (Φ : ConfigSpace D r) : Prescription D r → Prop
  | .inA s x y => Φ.matchA s x = y
  | .inB s x y => Φ.matchB s x = y

/-- Number of matching candidates in the part and generator of prescription `e`. -/
def Prescription.partSize {D : TwoPartDesign} {r : ℕ} : Prescription D r → ℕ
  | .inA s _ _ => Fintype.card (VA_at D r (s, true))
  | .inB s _ _ => Fintype.card (VB_at D r (s, true))

/-- Girth-constant threshold `c_*` of a two-part design. -/
noncomputable def cStar (D : TwoPartDesign) : ℝ :=
  min (1 / Real.log (2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin))
      (1 / (2 * Real.log (D.dMax : ℝ)))

lemma cStar_pos (D : TwoPartDesign) : 0 < cStar D := by
  have hS : 1 ≤ Fintype.card D.S := Fintype.card_pos_iff.mpr D.nonemptyS
  have hT : (2 : ℝ) ≤ (Fintype.card (SignedLetter D.S) : ℝ) := by
    have hcard : Fintype.card (SignedLetter D.S) = Fintype.card D.S * 2 := by
      rw [Fintype.card_prod, Fintype.card_bool]
    rw [hcard]
    have hS' : (1 : ℝ) ≤ (Fintype.card D.S : ℝ) := by exact_mod_cast hS
    push_cast
    linarith
  have h1 : 1 < 2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin := by
    rw [one_lt_div D.hpMin_pos]
    have := D.hpMin_le_one
    linarith
  have hlog1 : 0 < Real.log (2 * (Fintype.card (SignedLetter D.S) : ℝ) / D.pMin) :=
    Real.log_pos h1
  have hd : (1 : ℝ) < (D.dMax : ℝ) := by
    have : 5 ≤ D.dMax := le_trans D.hdMin D.hdLe
    have : (5 : ℝ) ≤ (D.dMax : ℝ) := by exact_mod_cast this
    linarith
  have hlog2 : 0 < Real.log (D.dMax : ℝ) := Real.log_pos hd
  dsimp only [cStar]
  exact lt_min (one_div_pos.mpr hlog1) (one_div_pos.mpr (by linarith))

/-- Target girth scale `L_r = floor(c * log n_r)`. -/
noncomputable def girthScale (D : TwoPartDesign) (r : ℕ) (c : ℝ) : ℕ :=
  Nat.floor (c * Real.log (D.n r : ℝ))

/-- The finite set of girth-conditioned configurations `Ω_r^c`. -/
noncomputable def GirthConfigs (D : TwoPartDesign) (r L : ℕ) : Finset (ConfigSpace D r) :=
  letI := Classical.decPred (fun Φ : ConfigSpace D r => GirthGe (configGraph D r Φ) L)
  Finset.univ.filter (fun Φ => GirthGe (configGraph D r Φ) L)

end DesignAndConfigModel

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5
