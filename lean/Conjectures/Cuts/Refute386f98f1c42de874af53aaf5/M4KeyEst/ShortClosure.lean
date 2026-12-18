import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core

/-!
# Short Closures for Immersed Paths

Proves `exists_short_closure`: in a finite immersed labeled graph with minimum degree at least 5,
girth at least `L ≥ 3`, diameter at most `d * L`, and `log |V| ≤ lam * L * log 2`, every non-empty
immersed path extends to a cyclically immersed closed path by appending at most `patD0 d lam * L`
edges.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section PathHelpers

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Reverse a path of oriented edges. -/
def revPath {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ)) : List (OrientedEdge Γ) :=
  (p.map OrientedEdge.rev).reverse

@[simp]
lemma revPath_length {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ)) :
    (revPath p).length = p.length := by
  simp [revPath]

lemma revPath_ne_nil {Γ : LabeledGraph S V} {p : List (OrientedEdge Γ)} (hp : p ≠ []) :
    revPath p ≠ [] := by
  intro h
  apply hp
  have hlen : (revPath p).length = 0 := by simp [h]
  rw [revPath_length] at hlen
  exact List.eq_nil_of_length_eq_zero hlen

lemma revPath_getElem {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ))
    (i : ℕ) (hi : i < (revPath p).length) :
    (revPath p)[i]'hi = (p[p.length - 1 - i]'(by rw [revPath_length] at hi; omega)).rev := by
  simp [revPath]

lemma mem_revPath_iff {Γ : LabeledGraph S V} {p : List (OrientedEdge Γ)} {e : OrientedEdge Γ} :
    e ∈ revPath p ↔ e.rev ∈ p := by
  simp only [revPath, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨e.rev, h, by simp⟩

lemma isValidPath_revPath {Γ : LabeledGraph S V} {p : List (OrientedEdge Γ)}
    (hp : IsValidPath Γ p) : IsValidPath Γ (revPath p) := by
  refine ⟨revPath_ne_nil hp.1, ?_⟩
  intro i hi
  rw [revPath_getElem, revPath_getElem]
  have hi' : i + 1 < p.length := by simpa [revPath_length] using hi
  have hj : p.length - 1 - (i + 1) + 1 < p.length := by omega
  have hstep := hp.2 (p.length - 1 - (i + 1)) hj
  have hidx : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
  simp only [OrientedEdge.rev]
  have hstep' : (p[p.length - 1 - i]'(by omega)).src =
      (p[p.length - 1 - (i + 1)]'(by omega)).dst := by
    have heq : p[p.length - 1 - i]'(by omega) = p[p.length - 1 - (i + 1) + 1]'hj := by
      congr 1; exact hidx.symm
    rw [heq]
    exact hstep
  exact hstep'.symm

lemma isImmersedPath_revPath {Γ : LabeledGraph S V} {p : List (OrientedEdge Γ)}
    (hp : IsImmersedPath Γ p) : IsImmersedPath Γ (revPath p) := by
  refine ⟨isValidPath_revPath hp.1, ?_⟩
  intro i hi
  rw [revPath_getElem, revPath_getElem]
  have hi' : i + 1 < p.length := by simpa [revPath_length] using hi
  have hj : p.length - 1 - (i + 1) + 1 < p.length := by omega
  have hnb := hp.2 (p.length - 1 - (i + 1)) hj
  have hidx : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
  have hnb' : (p[p.length - 1 - i]'(by omega)).letter ≠
      invLetter (p[p.length - 1 - (i + 1)]'(by omega)).letter := by
    have heq : p[p.length - 1 - i]'(by omega) = p[p.length - 1 - (i + 1) + 1]'hj := by
      congr 1; exact hidx.symm
    rw [heq]
    exact hnb
  simp only [OrientedEdge.rev, invLetter_invLetter]
  intro heq
  exact hnb' heq.symm

lemma isValidPath_append {Γ : LabeledGraph S V} {p q : List (OrientedEdge Γ)}
    (hp : IsValidPath Γ p) (hq : IsValidPath Γ q)
    (hjoin : (q[0]'(List.length_pos_of_ne_nil hq.1)).src =
      (p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hp.1) Nat.zero_lt_one)).dst) :
    IsValidPath Γ (p ++ q) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil hp.1 q, ?_⟩
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < p.length
  · rw [List.getElem_append_left h1, List.getElem_append_left (Nat.lt_of_succ_lt h1)]
    exact hp.2 i h1
  · by_cases h2 : i < p.length
    · rw [List.getElem_append_right (by omega), List.getElem_append_left h2]
      have hq0 : q[i + 1 - p.length]'(by omega) = q[0]'(List.length_pos_of_ne_nil hq.1) := by
        congr 1; omega
      have hpL : p[i]'h2 = p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hp.1) Nat.zero_lt_one) := by
        congr 1; omega
      rw [hq0, hpL]
      exact hjoin
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hqidx : i - p.length + 1 < q.length := by omega
      have hstep := hq.2 (i - p.length) hqidx
      have hsub : q[i + 1 - p.length]'(by omega) = q[i - p.length + 1]'hqidx := by
        congr 1; omega
      rw [hsub]
      exact hstep

lemma isImmersedPath_append {Γ : LabeledGraph S V} {p q : List (OrientedEdge Γ)}
    (hp : IsImmersedPath Γ p) (hq : IsImmersedPath Γ q)
    (hjoin : (q[0]'(List.length_pos_of_ne_nil hq.1.1)).src =
      (p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hp.1.1) Nat.zero_lt_one)).dst)
    (hnb : (q[0]'(List.length_pos_of_ne_nil hq.1.1)).letter ≠
      invLetter (p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hp.1.1) Nat.zero_lt_one)).letter) :
    IsImmersedPath Γ (p ++ q) := by
  refine ⟨isValidPath_append hp.1 hq.1 hjoin, ?_⟩
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < p.length
  · rw [List.getElem_append_left h1, List.getElem_append_left (Nat.lt_of_succ_lt h1)]
    exact hp.2 i h1
  · by_cases h2 : i < p.length
    · rw [List.getElem_append_right (by omega), List.getElem_append_left h2]
      have hq0 : q[i + 1 - p.length]'(by omega) = q[0]'(List.length_pos_of_ne_nil hq.1.1) := by
        congr 1; omega
      have hpL : p[i]'h2 = p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hp.1.1) Nat.zero_lt_one) := by
        congr 1; omega
      rw [hq0, hpL]
      exact hnb
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hqidx : i - p.length + 1 < q.length := by omega
      have hstep := hq.2 (i - p.length) hqidx
      have hsub : q[i + 1 - p.length]'(by omega) = q[i - p.length + 1]'hqidx := by
        congr 1; omega
      rw [hsub]
      exact hstep

lemma isImmersedPath_take {Γ : LabeledGraph S V} {p : List (OrientedEdge Γ)}
    (hp : IsImmersedPath Γ p) {m : ℕ} (hm0 : 0 < m) (hm : m ≤ p.length) :
    IsImmersedPath Γ (p.take m) := by
  have hlen : (p.take m).length = m := by simp [List.length_take, Nat.min_eq_left hm]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hnil
    rw [hnil] at hlen
    simp at hlen
    omega
  · intro i hi
    simp only [List.getElem_take]
    exact hp.1.2 i (by omega)
  · intro i hi
    simp only [List.getElem_take]
    exact hp.2 i (by omega)

lemma isValidPath_follow_map_letter {Γ : LabeledGraph S V} (p : List (OrientedEdge Γ))
    (hp : IsValidPath Γ p) :
    Γ.follow (p[0]'(List.length_pos_of_ne_nil hp.1)).src (p.map OrientedEdge.letter) =
      some (p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hp.1) Nat.zero_lt_one)).dst := by
  induction p with
  | nil => exact absurd rfl hp.1
  | cons e rest ih =>
    cases rest with
    | nil =>
      simp [LabeledGraph.follow, e.hstep]
    | cons e2 rest2 =>
      have hrest : IsValidPath Γ (e2 :: rest2) := by
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        intro i hi
        exact hp.2 (i + 1) (by simpa using hi)
      have hjoin : e2.src = e.dst := hp.2 0 (by simp)
      simp only [List.map_cons, LabeledGraph.follow_cons, List.getElem_cons_zero]
      rw [e.hstep, Option.bind_some, ← hjoin]
      simpa using ih hrest

lemma sameComponent_of_isValidPath {Γ : LabeledGraph S V} {p : List (OrientedEdge Γ)}
    (hp : IsValidPath Γ p) :
    SameComponent Γ
      (p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hp.1) Nat.zero_lt_one)).dst
      (p[0]'(List.length_pos_of_ne_nil hp.1)).src := by
  have hfol := isValidPath_follow_map_letter p hp
  have hinv := Γ.follow_invWord _ _ _ hfol
  exact ⟨(invWord (p.map OrientedEdge.letter)).length,
    invWord (p.map OrientedEdge.letter), le_rfl, hinv⟩

/-- Convert a valid word follow into a list of oriented edges. -/
def wordToEdges {Γ : LabeledGraph S V} :
    ∀ (x : V) (w : List (SignedLetter S)) (y : V),
      Γ.follow x w = some y → List (OrientedEdge Γ)
  | _, [], _, _ => []
  | x, l :: w, y, h =>
    let hsome : (Γ.step x l).isSome := by
      cases hs : Γ.step x l with
      | none => simp [LabeledGraph.follow_cons, hs] at h
      | some z => rfl
    let z := (Γ.step x l).get hsome
    let hs : Γ.step x l = some z := by simp [z]
    ⟨x, l, z, hs⟩ :: wordToEdges z w y (by simpa [LabeledGraph.follow_cons, hs] using h)

lemma wordToEdges_length {Γ : LabeledGraph S V} (x : V) (w : List (SignedLetter S)) (y : V)
    (h : Γ.follow x w = some y) :
    (wordToEdges x w y h).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    simp only [wordToEdges, List.length_cons]
    rw [ih]

lemma wordToEdges_valid {Γ : LabeledGraph S V} (x : V) (w : List (SignedLetter S)) (y : V)
    (h : Γ.follow x w = some y) (hw : w ≠ []) :
    let p := wordToEdges x w y h
    IsValidPath Γ p ∧
    (p[0]'(by rw [wordToEdges_length]; exact List.length_pos_of_ne_nil hw)).src = x ∧
    (p[p.length - 1]'(by rw [wordToEdges_length]; exact Nat.sub_lt (List.length_pos_of_ne_nil hw) Nat.zero_lt_one)).dst = y := by
  induction w generalizing x with
  | nil => exact absurd rfl hw
  | cons l w ih =>
    have hsome : (Γ.step x l).isSome := by
      cases hs : Γ.step x l with
      | none => simp [LabeledGraph.follow_cons, hs] at h
      | some z => rfl
    set z := (Γ.step x l).get hsome
    have hs : Γ.step x l = some z := by simp [z]
    have h' : Γ.follow z w = some y := by simpa [LabeledGraph.follow_cons, hs] using h
    have hpeq : wordToEdges x (l :: w) y h = ⟨x, l, z, hs⟩ :: wordToEdges z w y h' := rfl
    cases w with
    | nil =>
      simp only [LabeledGraph.follow_nil, Option.some.injEq] at h'
      subst h'
      refine ⟨⟨by rw [hpeq]; exact List.cons_ne_nil _ _, ?_⟩, rfl, rfl⟩
      intro i hi
      simp [wordToEdges] at hi
    | cons l2 w2 =>
      have hih := ih z h' (List.cons_ne_nil _ _)
      rcases hih with ⟨hval, hsrc, hdst⟩
      have hlen : (wordToEdges z (l2 :: w2) y h').length = w2.length + 1 :=
        wordToEdges_length z (l2 :: w2) y h'
      refine ⟨⟨by rw [hpeq]; exact List.cons_ne_nil _ _, ?_⟩, rfl, ?_⟩
      · intro i hi
        simp only [hpeq]
        cases i with
        | zero =>
          simp only [Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero]
          exact hsrc
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hval.2 j (by simpa [hpeq] using hi)
      · have hpos : 0 < (wordToEdges z (l2 :: w2) y h').length := by omega
        simp only [hpeq, List.length_cons, Nat.add_sub_cancel]
        have hidx : (⟨x, l, z, hs⟩ :: wordToEdges z (l2 :: w2) y h')[(wordToEdges z (l2 :: w2) y h').length]'(by simp) =
            (wordToEdges z (l2 :: w2) y h')[(wordToEdges z (l2 :: w2) y h').length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
          simp only [List.getElem_cons]
          split_ifs with h0
          · omega
          · rfl
        rw [hidx]
        exact hdst

lemma wordToEdges_letter {Γ : LabeledGraph S V} (x : V) (w : List (SignedLetter S)) (y : V)
    (h : Γ.follow x w = some y) (i : ℕ) (hi : i < (wordToEdges x w y h).length) :
    ((wordToEdges x w y h)[i]'hi).letter = w[i]'(by rwa [wordToEdges_length] at hi) := by
  induction w generalizing x i with
  | nil =>
    rw [wordToEdges_length] at hi
    simp at hi
  | cons l w ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [wordToEdges, List.getElem_cons_succ]
      exact ih _ _ j (by simpa [wordToEdges] using hi)

end PathHelpers

section ShortestPath

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- A shortest path between distinct vertices `b ≠ a` within distance `D` is immersed. -/
lemma exists_immersed_path_between {Γ : LabeledGraph S V} {D : ℕ} {b a : V}
    (hreach : ReachableIn Γ D b a) (hne : b ≠ a) :
    ∃ R : List (OrientedEdge Γ),
      ∃ hR : IsImmersedPath Γ R,
        R.length ≤ D ∧
        (R[0]'(List.length_pos_of_ne_nil hR.1.1)).src = b ∧
        (R[R.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hR.1.1) Nat.zero_lt_one)).dst = a := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List (SignedLetter S), w.length = n ∧ Γ.follow b w = some a := by
    rcases hreach with ⟨w, _, hw⟩
    exact ⟨w.length, w, rfl, hw⟩
  let n0 := Nat.find hex
  have hn0_spec : ∃ w : List (SignedLetter S), w.length = n0 ∧ Γ.follow b w = some a :=
    Nat.find_spec hex
  have hn0_le : n0 ≤ D := by
    rcases hreach with ⟨w, hlen, hw⟩
    exact le_trans (Nat.find_min' hex ⟨w, rfl, hw⟩) hlen
  rcases hn0_spec with ⟨w, hwlen, hfol⟩
  have hwne : w ≠ [] := by
    intro hnil
    subst hnil
    simp only [LabeledGraph.follow_nil, Option.some.injEq] at hfol
    exact hne hfol
  have hnb_w : ∀ (i : ℕ) (hi : i + 1 < w.length),
      w[i + 1]'hi ≠ invLetter (w[i]'(Nat.lt_of_succ_lt hi)) := by
    intro i hi heq
    let w1 := w.take i
    let w2 := w.drop (i + 2)
    have hw_split : w = w1 ++ [w[i]'(Nat.lt_of_succ_lt hi), w[i + 1]'hi] ++ w2 := by
      have h1 : w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
      have h2 : w.drop i = (w[i]'(Nat.lt_of_succ_lt hi)) :: w.drop (i + 1) :=
        List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hi)
      have h3 : w.drop (i + 1) = (w[i + 1]'hi) :: w.drop (i + 2) :=
        List.drop_eq_getElem_cons hi
      calc w = w.take i ++ w.drop i := h1
        _ = w.take i ++ (w[i]'(Nat.lt_of_succ_lt hi) :: w.drop (i + 1)) := by rw [h2]
        _ = w.take i ++ (w[i]'(Nat.lt_of_succ_lt hi) :: w[i + 1]'hi :: w.drop (i + 2)) := by rw [h3]
        _ = w1 ++ [w[i]'(Nat.lt_of_succ_lt hi), w[i + 1]'hi] ++ w2 := by simp [w1, w2]
    have hfol' : Γ.follow b (w1 ++ w2) = some a := by
      rw [hw_split, Γ.follow_append, Γ.follow_append] at hfol
      cases hmid : Γ.follow b w1 with
      | none => simp [hmid] at hfol
      | some u =>
        simp only [hmid, Option.bind_some] at hfol
        cases hs1 : Γ.step u (w[i]'(Nat.lt_of_succ_lt hi)) with
        | none => simp [LabeledGraph.follow, hs1] at hfol
        | some v =>
          have hs2 : Γ.step v (w[i + 1]'hi) = some u := by
            rw [heq]
            exact Γ.step_symm u _ v hs1
          simp only [LabeledGraph.follow_cons, hs1, Option.bind_some, hs2,
            LabeledGraph.follow_nil] at hfol
          rw [Γ.follow_append, hmid, Option.bind_some]
          exact hfol
    have hlt : (w1 ++ w2).length < n0 := by
      have hlen1 : w1.length = i := by simp [w1, List.length_take]; omega
      have hlen2 : w2.length = w.length - (i + 2) := by simp [w2, List.length_drop]
      rw [List.length_append, hlen1, hlen2]
      omega
    exact Nat.find_min hex hlt ⟨w1 ++ w2, rfl, hfol'⟩
  let R := wordToEdges b w a hfol
  have hval := wordToEdges_valid b w a hfol hwne
  have hR : IsImmersedPath Γ R := by
    refine ⟨hval.1, ?_⟩
    intro i hi
    rw [wordToEdges_letter, wordToEdges_letter]
    exact hnb_w i (by rwa [wordToEdges_length] at hi)
  refine ⟨R, hR, ?_, hval.2.1, hval.2.2⟩
  rw [wordToEdges_length, hwlen]
  exact hn0_le

end ShortestPath

section ShortLoop

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Undirected edges incident to `z` with labels `l₁` or `l₂` (both orientations). -/
def forbidEdges (Γ : LabeledGraph S V) (z : V) (l₁ l₂ : SignedLetter S) :
    Finset (OrientedEdge Γ) :=
  Finset.univ.filter (fun e =>
    (e.src = z ∧ (e.letter = l₁ ∨ e.letter = l₂)) ∨
    (e.dst = z ∧ (e.letter = invLetter l₁ ∨ e.letter = invLetter l₂)))

lemma forbidEdges_rev_iff (Γ : LabeledGraph S V) (z : V) (l₁ l₂ : SignedLetter S)
    (e : OrientedEdge Γ) :
    e.rev ∈ forbidEdges Γ z l₁ l₂ ↔ e ∈ forbidEdges Γ z l₁ l₂ := by
  simp only [forbidEdges, Finset.mem_filter, Finset.mem_univ, true_and, OrientedEdge.rev]
  constructor
  · rintro (⟨hd, hl | hl⟩ | ⟨hs, hl | hl⟩)
    · right; exact ⟨hd, Or.inl (by have := congrArg invLetter hl; simpa using this)⟩
    · right; exact ⟨hd, Or.inr (by have := congrArg invLetter hl; simpa using this)⟩
    · left; exact ⟨hs, Or.inl (by have := congrArg invLetter hl; simpa using this)⟩
    · left; exact ⟨hs, Or.inr (by have := congrArg invLetter hl; simpa using this)⟩
  · rintro (⟨hs, hl | hl⟩ | ⟨hd, hl | hl⟩)
    · right; exact ⟨hs, Or.inl (by rw [hl])⟩
    · right; exact ⟨hs, Or.inr (by rw [hl])⟩
    · left; exact ⟨hd, Or.inl (by rw [hl, invLetter_invLetter])⟩
    · left; exact ⟨hd, Or.inr (by rw [hl, invLetter_invLetter])⟩

/-- Allowed oriented edges leaving vertex `x` outside forbidden set `F`. -/
def allowedEdgesAt (Γ : LabeledGraph S V) (F : Finset (OrientedEdge Γ)) (x : V) :
    Finset (OrientedEdge Γ) :=
  Finset.univ.filter (fun e => e.src = x ∧ e ∉ F)

lemma card_edges_at (Γ : LabeledGraph S V) (x : V) :
    (Finset.univ.filter (fun e : OrientedEdge Γ => e.src = x)).card = (Γ.outLabels x).card := by
  refine Finset.card_bij (fun e _ => e.letter) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [LabeledGraph.outLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← he, e.hstep]
    rfl
  · intro e₁ he₁ e₂ he₂ hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact OrientedEdge.ext (he₁.trans he₂.symm) hl
  · intro l hl
    simp only [LabeledGraph.outLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    cases hs : Γ.step x l with
    | none => simp [hs] at hl
    | some y =>
      refine ⟨⟨x, l, y, hs⟩, ?_, rfl⟩
      simp

lemma card_allowedEdgesAt_ge_three (Γ : LabeledGraph S V) (z : V) (l₁ l₂ : SignedLetter S)
    (hdeg : ∀ x : V, 5 ≤ (Γ.outLabels x).card) (hgirth : GirthGe Γ 2) (x : V) :
    3 ≤ (allowedEdgesAt Γ (forbidEdges Γ z l₁ l₂) x).card := by
  let allAt := Finset.univ.filter (fun e : OrientedEdge Γ => e.src = x)
  let badAt := Finset.univ.filter (fun e : OrientedEdge Γ => e.src = x ∧ e ∈ forbidEdges Γ z l₁ l₂)
  have hpart : allAt.card = (allowedEdgesAt Γ (forbidEdges Γ z l₁ l₂) x).card + badAt.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [allAt, allowedEdgesAt, badAt, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [allowedEdgesAt, badAt, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact he1.2 he2.2
  have hbad_le : badAt.card ≤ 2 := by
    by_cases hxz : x = z
    · have hsub : badAt.image OrientedEdge.letter ⊆ {l₁, l₂} := by
        intro l hl
        rcases Finset.mem_image.mp hl with ⟨e, he, rfl⟩
        simp only [badAt, forbidEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he.2 with ⟨_, hll⟩ | ⟨hd, _⟩
        · simp [hll]
        · exfalso
          have hloop : Γ.step x e.letter = some x := by
            calc Γ.step x e.letter = Γ.step e.src e.letter := by rw [he.1]
              _ = some e.dst := e.hstep
              _ = some x := by rw [hd, hxz]
          exact girthGe_two_no_loops hgirth x e.letter hloop
      have hinj : Set.InjOn OrientedEdge.letter (badAt : Set (OrientedEdge Γ)) := by
        intro e₁ he₁ e₂ he₂ hl
        simp only [badAt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        exact OrientedEdge.ext (he₁.1.trans he₂.1.symm) hl
      rw [← Finset.card_image_of_injOn hinj]
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    · have hsub : badAt.image OrientedEdge.letter ⊆ {invLetter l₁, invLetter l₂} := by
        intro l hl
        rcases Finset.mem_image.mp hl with ⟨e, he, rfl⟩
        simp only [badAt, forbidEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he.2 with ⟨hs, _⟩ | ⟨_, hll⟩
        · exact absurd (he.1.symm.trans hs) hxz
        · simp [hll]
      have hinj : Set.InjOn OrientedEdge.letter (badAt : Set (OrientedEdge Γ)) := by
        intro e₁ he₁ e₂ he₂ hl
        simp only [badAt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        exact OrientedEdge.ext (he₁.1.trans he₂.1.symm) hl
      rw [← Finset.card_image_of_injOn hinj]
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have hall : 5 ≤ allAt.card := by
    rw [card_edges_at]
    exact hdeg x
  omega

/-- Non-backtracking walks of length `m + 1` starting at `z` avoiding edge set `F`. -/
def allowedWalks (Γ : LabeledGraph S V) (F : Finset (OrientedEdge Γ)) (z : V) :
    ℕ → Finset (List (OrientedEdge Γ))
  | 0 => (allowedEdgesAt Γ F z).image (fun e => [e])
  | m + 1 =>
    (allowedWalks Γ F z m).biUnion (fun p =>
      match p.getLast? with
      | none => ∅
      | some e =>
        ((allowedEdgesAt Γ F e.dst).filter (fun e' => e'.letter ≠ invLetter e.letter)).image
          (fun e' => p ++ [e']))

lemma allowedWalks_props (Γ : LabeledGraph S V) (F : Finset (OrientedEdge Γ)) (z : V) (m : ℕ)
    (p : List (OrientedEdge Γ)) (hp : p ∈ allowedWalks Γ F z m) :
    p.length = m + 1 ∧
    IsImmersedPath Γ p ∧
    (p[0]'(by
      have : p.length = m + 1 := by
        induction m generalizing p with
        | zero =>
          rcases Finset.mem_image.mp hp with ⟨e, _, rfl⟩
          rfl
        | succ m ih =>
          rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
          cases hlast : q.getLast? with
          | none => simp [hlast] at hpq
          | some e =>
            simp only [hlast] at hpq
            rcases Finset.mem_image.mp hpq with ⟨e', _, rfl⟩
            simp [ih q hq]
      omega)).src = z ∧
    (∀ e ∈ p, e ∉ F) := by
  induction m generalizing p with
  | zero =>
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    simp only [allowedEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨rfl, ⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩, he.1, ?_⟩
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · intro e' he'
      simp only [List.mem_singleton] at he'
      subst he'
      exact he.2
  | succ m ih =>
    rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
    have hq_props := ih q hq
    rcases hq_props with ⟨hqlen, hqimm, hqsrc, hqF⟩
    have hqpos : 0 < q.length := by omega
    have hqlast : q.getLast? = some (q[q.length - 1]'(Nat.sub_lt hqpos Nat.zero_lt_one)) := by
      rw [List.getLast?_eq_getElem?]
      simp [hqpos]
    simp only [hqlast] at hpq
    rcases Finset.mem_image.mp hpq with ⟨e', he', rfl⟩
    simp only [allowedEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    have hsing : IsImmersedPath Γ [e'] := by
      refine ⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩
      · intro i hi; simp at hi
      · intro i hi; simp at hi
    refine ⟨by simp [hqlen], ?_, ?_, ?_⟩
    · exact isImmersedPath_append hqimm hsing he'.1.1 he'.2
    · rw [List.getElem_append_left hqpos]
      exact hqsrc
    · intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hqF e he
      · exact he'.1.2

lemma card_allowedWalks_ge (Γ : LabeledGraph S V) (F : Finset (OrientedEdge Γ)) (z : V)
    (h3 : ∀ x : V, 3 ≤ (allowedEdgesAt Γ F x).card) (m : ℕ) :
    3 * 2 ^ m ≤ (allowedWalks Γ F z m).card := by
  induction m with
  | zero =>
    simp only [allowedWalks, pow_zero, mul_one]
    rw [Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.1)]
    exact h3 z
  | succ m ih =>
    simp only [allowedWalks]
    have hdisj : Set.PairwiseDisjoint (allowedWalks Γ F z m : Set (List (OrientedEdge Γ)))
        (fun p => match p.getLast? with
          | none => ∅
          | some e =>
            ((allowedEdgesAt Γ F e.dst).filter (fun (e' : OrientedEdge Γ) => e'.letter ≠ invLetter e.letter)).image
              (fun e' => p ++ [e'])) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      cases hl1 : p₁.getLast? with
      | none => simp [hl1] at hr₁
      | some e₁ =>
        cases hl2 : p₂.getLast? with
        | none => simp [hl2] at hr₂
        | some e₂ =>
          simp only [hl1] at hr₁
          simp only [hl2] at hr₂
          rcases Finset.mem_image.mp hr₁ with ⟨a₁, _, ha₁⟩
          rcases Finset.mem_image.mp hr₂ with ⟨a₂, _, ha₂⟩
          have hlen1 := (allowedWalks_props Γ F z m p₁ hp₁).1
          have hlen2 := (allowedWalks_props Γ F z m p₂ hp₂).1
          have hEq := ha₁.trans ha₂.symm
          have hpeq : p₁ = p₂ := (List.append_inj hEq (hlen1.trans hlen2.symm)).1
          exact hne hpeq
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ p ∈ allowedWalks Γ F z m,
        2 ≤ (match p.getLast? with
          | none => ∅
          | some e =>
            ((allowedEdgesAt Γ F e.dst).filter (fun (e' : OrientedEdge Γ) => e'.letter ≠ invLetter e.letter)).image
              (fun e' => p ++ [e'])).card := by
      intro p hp
      have hlen := (allowedWalks_props Γ F z m p hp).1
      have hpos : 0 < p.length := by omega
      have hlast : p.getLast? = some (p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) := by
        rw [List.getLast?_eq_getElem?]
        simp [hpos]
      rw [hlast]
      set e := p[p.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := List.append_cancel_left h
        exact (List.cons.inj this).1)]
      have hpart : (allowedEdgesAt Γ F e.dst).card =
          ((allowedEdgesAt Γ F e.dst).filter (fun (e' : OrientedEdge Γ) => e'.letter ≠ invLetter e.letter)).card +
          ((allowedEdgesAt Γ F e.dst).filter (fun (e' : OrientedEdge Γ) => ¬ (e'.letter ≠ invLetter e.letter))).card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hle1 : ((allowedEdgesAt Γ F e.dst).filter
          (fun (e' : OrientedEdge Γ) => ¬ (e'.letter ≠ invLetter e.letter))).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [allowedEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha hb
        exact OrientedEdge.ext (ha.1.1.trans hb.1.1.symm) (ha.2.trans hb.2.symm)
      have h3e := h3 e.dst
      omega
    calc 3 * 2 ^ (m + 1) = 2 * (3 * 2 ^ m) := by ring
      _ ≤ 2 * (allowedWalks Γ F z m).card := Nat.mul_le_mul_left 2 ih
      _ = ∑ _p ∈ allowedWalks Γ F z m, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hterm

/-- Strip longest common initial segment of two unequal lists of equal length. -/
lemma strip_common_head {α : Type} :
    ∀ (a b : List α), a.length = b.length → a ≠ b →
      ∃ (head a' b' : List α),
        a = head ++ a' ∧ b = head ++ b' ∧
        ∃ (hl : a'.length = b'.length) (hpos : 0 < a'.length),
          a'[0]'hpos ≠ b'[0]'(hl ▸ hpos)
  | [], [], _, hne => absurd rfl hne
  | x :: xs, y :: ys, hlen, hne => by
    by_cases hxy : x = y
    · subst hxy
      have hne' : xs ≠ ys := fun h => hne (by rw [h])
      have hlen' : xs.length = ys.length := by simpa using hlen
      rcases strip_common_head xs ys hlen' hne' with ⟨head, a', b', ha, hb, hl, hpos, hhd⟩
      exact ⟨x :: head, a', b', by simp [ha], by simp [hb], hl, hpos, hhd⟩
    · exact ⟨[], x :: xs, y :: ys, rfl, rfl, hlen, Nat.zero_lt_succ _, hxy⟩

/-- Strip longest common trailing segment of two unequal lists of equal length. -/
lemma strip_common_tail {α : Type} {a b : List α} (hlen : a.length = b.length) (hne : a ≠ b) :
    ∃ (a' b' suff : List α),
      a = a' ++ suff ∧ b = b' ++ suff ∧
      ∃ (hl : a'.length = b'.length) (hpos : 0 < a'.length),
        a'[a'.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) ≠
          b'[b'.length - 1]'(Nat.sub_lt (hl ▸ hpos) Nat.zero_lt_one) := by
  have hlenR : a.reverse.length = b.reverse.length := by simpa using hlen
  have hneR : a.reverse ≠ b.reverse := fun h => hne (by simpa using congrArg List.reverse h)
  rcases strip_common_head a.reverse b.reverse hlenR hneR with
    ⟨head, ar, br, haR, hbR, hlR, hposR, hhdR⟩
  refine ⟨ar.reverse, br.reverse, head.reverse, ?_, ?_, by simpa using hlR, by simpa using hposR, ?_⟩
  · have := congrArg List.reverse haR
    simpa [List.reverse_append] using this
  · have := congrArg List.reverse hbR
    simpa [List.reverse_append] using this
  · intro heq
    apply hhdR
    have ha0 : ar.reverse[ar.reverse.length - 1]'(Nat.sub_lt (by simpa using hposR) Nat.zero_lt_one) =
        ar[0]'hposR := by
      simp [List.getElem_reverse]
    have hb0 : br.reverse[br.reverse.length - 1]'(Nat.sub_lt (by rw [List.length_reverse, ← hlR]; exact hposR) Nat.zero_lt_one) =
        br[0]'(hlR ▸ hposR) := by
      simp [List.getElem_reverse]
    rw [← ha0, ← hb0]
    exact heq

/-- Existence of a short non-empty immersed closed loop at `z` avoiding two letters `l₁, l₂`. -/
lemma exists_short_loop_avoiding (Γ : LabeledGraph S V)
    (hdeg : ∀ x : V, 5 ≤ (Γ.outLabels x).card) (hgirth : GirthGe Γ 2)
    (k : ℕ) (hk : 1 ≤ k) (hV : Fintype.card V ≤ 2 ^ k)
    (z : V) (l₁ l₂ : SignedLetter S) :
    ∃ J : List (OrientedEdge Γ),
      ∃ hJ : IsImmersedPath Γ J,
        J.length ≤ 2 * k ∧
        (J[0]'(List.length_pos_of_ne_nil hJ.1.1)).src = z ∧
        (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hJ.1.1) Nat.zero_lt_one)).dst = z ∧
        (J[0]'(List.length_pos_of_ne_nil hJ.1.1)).letter ≠ l₁ ∧
        (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hJ.1.1) Nat.zero_lt_one)).letter ≠
          invLetter l₂ := by
  let F := forbidEdges Γ z l₁ l₂
  have h3 : ∀ x : V, 3 ≤ (allowedEdgesAt Γ F x).card :=
    card_allowedEdgesAt_ge_three Γ z l₁ l₂ hdeg hgirth
  let W := allowedWalks Γ F z (k - 1)
  have hWcard : 3 * 2 ^ (k - 1) ≤ W.card := card_allowedWalks_ge Γ F z h3 (k - 1)
  have hlt : (Finset.univ : Finset V).card < W.card := by
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
    rw [Finset.card_univ]
    omega
  let endV : List (OrientedEdge Γ) → V := fun p =>
    match p.getLast? with
    | none => z
    | some e => e.dst
  have hmaps : ∀ p ∈ W, endV p ∈ (Finset.univ : Finset V) := fun _ _ => Finset.mem_univ _
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps with ⟨P, hP, Q, hQ, hPQne, hEndEq⟩
  have hPprops := allowedWalks_props Γ F z (k - 1) P hP
  have hQprops := allowedWalks_props Γ F z (k - 1) Q hQ
  have hPlen : P.length = k := by omega
  have hQlen : Q.length = k := by omega
  rcases strip_common_tail (hPlen.trans hQlen.symm) hPQne with
    ⟨P1, Q1, suff, hPeq, hQeq, hlen1, hpos1, hlastne⟩
  have hP1le : P1.length ≤ P.length := by rw [hPeq, List.length_append]; omega
  have hQ1le : Q1.length ≤ Q.length := by rw [hQeq, List.length_append]; omega
  have hP1eqTake : P1 = P.take P1.length := by rw [hPeq, List.take_left]
  have hQ1eqTake : Q1 = Q.take Q1.length := by rw [hQeq, List.take_left]
  have hP1imm : IsImmersedPath Γ P1 := by
    rw [hP1eqTake]
    exact isImmersedPath_take hPprops.2.1 hpos1 hP1le
  have hQ1imm : IsImmersedPath Γ Q1 := by
    rw [hQ1eqTake]
    exact isImmersedPath_take hQprops.2.1 (by omega) hQ1le
  have hP1src : (P1[0]'hpos1).src = z := by
    have h0 : P1[0]'hpos1 = P[0]'(by omega) := by
      simp [hPeq, List.getElem_append_left hpos1]
    rw [h0]
    exact hPprops.2.2.1
  have hQ1src : (Q1[0]'(by omega)).src = z := by
    have h0 : Q1[0]'(by omega) = Q[0]'(by omega) := by
      simp [hQeq, List.getElem_append_left (show 0 < Q1.length by omega)]
    rw [h0]
    exact hQprops.2.2.1
  have hP1Q1dst :
      (P1[P1.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)).dst =
        (Q1[Q1.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)).dst := by
    cases suff with
    | nil =>
      simp only [List.append_nil] at hPeq hQeq
      have hPlast : P.getLast? = some (P1[P1.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)) := by
        rw [hPeq, List.getLast?_eq_getElem?]; simp [hpos1]
      have hQlast : Q.getLast? = some (Q1[Q1.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)) := by
        rw [hQeq, List.getLast?_eq_getElem?]; simp [show 0 < Q1.length by omega]
      simp only [endV, hPlast, hQlast] at hEndEq
      exact hEndEq
    | cons e s =>
      have hPv := hPprops.2.1.1.2 (P1.length - 1) (by rw [hPeq, List.length_append]; simp; omega)
      have hQv := hQprops.2.1.1.2 (Q1.length - 1) (by rw [hQeq, List.length_append]; simp; omega)
      have hPstep : (P[P1.length - 1 + 1]'(by rw [hPeq, List.length_append]; simp; omega)) = e := by
        simp [hPeq, List.getElem_append_right (show P1.length ≤ P1.length - 1 + 1 by omega),
          show P1.length - 1 + 1 - P1.length = 0 by omega]
      have hQstep : (Q[Q1.length - 1 + 1]'(by rw [hQeq, List.length_append]; simp; omega)) = e := by
        simp [hQeq, List.getElem_append_right (show Q1.length ≤ Q1.length - 1 + 1 by omega),
          show Q1.length - 1 + 1 - Q1.length = 0 by omega]
      have hPprev : P[P1.length - 1]'(by omega) = P1[P1.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one) := by
        simp [hPeq, List.getElem_append_left (Nat.sub_lt hpos1 Nat.zero_lt_one)]
      have hQprev : Q[Q1.length - 1]'(by omega) = Q1[Q1.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one) := by
        simp [hQeq, List.getElem_append_left (Nat.sub_lt (show 0 < Q1.length by omega) Nat.zero_lt_one)]
      rw [hPstep, hPprev] at hPv
      rw [hQstep, hQprev] at hQv
      exact hPv.symm.trans hQv
  let J := P1 ++ revPath Q1
  have hQ1rev := isImmersedPath_revPath hQ1imm
  have hjoin : (revPath Q1)[0]'(List.length_pos_of_ne_nil hQ1rev.1.1) =
      (Q1[Q1.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)).rev := by
    rw [revPath_getElem]
    simp
  have hJjoin : ((revPath Q1)[0]'(List.length_pos_of_ne_nil hQ1rev.1.1)).src =
      (P1[P1.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)).dst := by
    rw [hjoin]
    exact hP1Q1dst.symm
  have hJnb : ((revPath Q1)[0]'(List.length_pos_of_ne_nil hQ1rev.1.1)).letter ≠
      invLetter (P1[P1.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)).letter := by
    rw [hjoin]
    simp only [OrientedEdge.rev]
    intro heq
    apply hlastne
    have hleq : (Q1[Q1.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)).letter =
        (P1[P1.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)).letter := by
      have := congrArg invLetter heq
      simpa using this
    have hrevEq : (P1[P1.length - 1]'(Nat.sub_lt hpos1 Nat.zero_lt_one)).rev =
        (Q1[Q1.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one)).rev := by
      apply OrientedEdge.ext
      · exact hP1Q1dst
      · simp [OrientedEdge.rev, hleq]
    have := congrArg OrientedEdge.rev hrevEq
    simpa using this
  have hJimm : IsImmersedPath Γ J := isImmersedPath_append hP1imm hQ1rev hJjoin hJnb
  have hJ0 : J[0]'(List.length_pos_of_ne_nil hJimm.1.1) = P1[0]'hpos1 := by
    simp [J, List.getElem_append_left hpos1]
  have hJlast : J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hJimm.1.1) Nat.zero_lt_one) =
      (Q1[0]'(by omega)).rev := by
    have hlenJ : J.length = P1.length + Q1.length := by simp [J]
    have hge : P1.length ≤ J.length - 1 := by omega
    simp only [J, List.getElem_append_right hge]
    rw [revPath_getElem]
    congr 1
    congr 1
    simp only [List.length_append, revPath_length]
    omega
  have hP0notF : P1[0]'hpos1 ∉ F := by
    have hmem : P1[0]'hpos1 ∈ P := by
      rw [hPeq]
      exact List.mem_append_left _ (List.getElem_mem hpos1)
    exact hPprops.2.2.2 _ hmem
  have hQ0notF : Q1[0]'(by omega) ∉ F := by
    have hmem : Q1[0]'(by omega) ∈ Q := by
      rw [hQeq]
      exact List.mem_append_left _ (List.getElem_mem (show 0 < Q1.length by omega))
    exact hQprops.2.2.2 _ hmem
  refine ⟨J, hJimm, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [J, List.length_append, revPath_length]
    omega
  · rw [hJ0]; exact hP1src
  · rw [hJlast]; exact hQ1src
  · rw [hJ0]
    intro hl1
    apply hP0notF
    simp only [F, forbidEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl ⟨hP1src, Or.inl hl1⟩
  · rw [hJlast]
    simp only [OrientedEdge.rev]
    intro hl2
    apply hQ0notF
    simp only [F, forbidEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    have hl2' : (Q1[0]'(by omega)).letter = l₂ := by
      have := congrArg invLetter hl2
      simpa using this
    exact Or.inl ⟨hQ1src, Or.inr hl2'⟩

end ShortLoop

section MainClosure

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Short closure lemma: every non-empty immersed path extends to a cyclically immersed closed
    path by appending at most `patD0 d lam * L` edges. -/
theorem exists_short_closure {d L : ℕ} {lam : ℝ} {Γ : LabeledGraph S V}
    (_hd : 1 ≤ d) (hlam : 1 ≤ lam) (hL : 3 ≤ L)
    (hdeg : ∀ x : V, 5 ≤ (Γ.outLabels x).card)
    (hgirth : GirthGe Γ L)
    (hdiam : DiameterLe Γ (d * L))
    (hcard : Real.log (Fintype.card V : ℝ) ≤ lam * (L : ℝ) * Real.log 2)
    (p : List (OrientedEdge Γ)) (hp : IsImmersedPath Γ p) :
    ∃ q : List (OrientedEdge Γ),
      q.length ≤ patD0 d lam * L ∧ IsCyclicallyImmersed Γ (p ++ q) := by
  have hpPos : 0 < p.length := List.length_pos_of_ne_nil hp.1.1
  let a := (p[0]'hpPos).src
  let b := (p[p.length - 1]'(Nat.sub_lt hpPos Nat.zero_lt_one)).dst
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  let k : ℕ := Nat.ceil (lam * (L : ℝ))
  have hk1 : 1 ≤ k := by
    have h1 : (1 : ℝ) ≤ lam * (L : ℝ) := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
      nlinarith
    have h2 : (1 : ℝ) ≤ (k : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hVle : Fintype.card V ≤ 2 ^ k := by
    have hVreal : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVpos
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log (Fintype.card V : ℝ) ≤ Real.log ((2 : ℝ) ^ k) := by
      rw [Real.log_pow]
      have hceil : lam * (L : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
      exact le_trans hcard (mul_le_mul_of_nonneg_right hceil hlog2.le)
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hVreal, Real.exp_log (by positivity)] at hexp
    exact_mod_cast hexp
  have hlenBound : d * L + 4 * k ≤ patD0 d lam * L := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hlamL0 : (0 : ℝ) ≤ lam * (L : ℝ) := by positivity
    have hklt : (k : ℝ) < lam * (L : ℝ) + 1 := Nat.ceil_lt_add_one hlamL0
    have hD0 : (d : ℝ) + 4 * lam + 8 ≤ (patD0 d lam : ℝ) := Nat.le_ceil _
    have hineq : ((d * L + 4 * k : ℕ) : ℝ) ≤ ((patD0 d lam * L : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hineq
  have hgirth2 : GirthGe Γ 2 := girthGe_mono (by omega) hgirth
  by_cases hab : b = a
  · rcases exists_short_loop_avoiding Γ hdeg hgirth2 k hk1 hVle b
        (invLetter (p[p.length - 1]'(Nat.sub_lt hpPos Nat.zero_lt_one)).letter)
        (p[0]'hpPos).letter with ⟨J, hJ, hJlen, hJsrc, hJdst, hJ0, hJlast⟩
    have hJpos : 0 < J.length := List.length_pos_of_ne_nil hJ.1.1
    have hpJ : IsImmersedPath Γ (p ++ J) := isImmersedPath_append hp hJ hJsrc hJ0
    have hcyc : IsCyclicallyImmersed Γ (p ++ J) := by
      refine ⟨hpJ, ?_⟩
      intro hpos
      have h0 : (p ++ J)[0]'hpos = p[0]'hpPos := List.getElem_append_left hpPos
      have hlast : (p ++ J)[(p ++ J).length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) =
          J[J.length - 1]'(Nat.sub_lt hJpos Nat.zero_lt_one) := by
        rw [List.getElem_append_right (by simp; omega)]
        congr 1
        simp only [List.length_append]
        omega
      rw [h0, hlast]
      refine ⟨hab.symm.trans hJdst.symm, ?_⟩
      intro heq
      apply hJlast
      have := congrArg invLetter heq
      simpa using this.symm
    exact ⟨J, by omega, hcyc⟩
  · have hsame : SameComponent Γ b a := sameComponent_of_isValidPath hp.1
    have hreach : ReachableIn Γ (d * L) b a := hdiam b a hsame
    rcases exists_immersed_path_between hreach hab with ⟨R, hR, hRlen, hRsrc, hRdst⟩
    have hRpos : 0 < R.length := List.length_pos_of_ne_nil hR.1.1
    rcases exists_short_loop_avoiding Γ hdeg hgirth2 k hk1 hVle b
        (invLetter (p[p.length - 1]'(Nat.sub_lt hpPos Nat.zero_lt_one)).letter)
        (R[0]'hRpos).letter with ⟨Jb, hJb, hJblen, hJbsrc, hJbdst, hJb0, hJblast⟩
    rcases exists_short_loop_avoiding Γ hdeg hgirth2 k hk1 hVle a
        (invLetter (R[R.length - 1]'(Nat.sub_lt hRpos Nat.zero_lt_one)).letter)
        (p[0]'hpPos).letter with ⟨Ja, hJa, hJalen, hJasrc, hJadst, hJa0, hJalast⟩
    have hJbpos : 0 < Jb.length := List.length_pos_of_ne_nil hJb.1.1
    have hJapos : 0 < Ja.length := List.length_pos_of_ne_nil hJa.1.1
    have hJbR : IsImmersedPath Γ (Jb ++ R) := by
      refine isImmersedPath_append hJb hR (hRsrc.trans hJbdst.symm) ?_
      intro heq
      apply hJblast
      have := congrArg invLetter heq
      simpa using this.symm
    have hJbRlast : (Jb ++ R)[(Jb ++ R).length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hJbR.1.1) Nat.zero_lt_one) =
        R[R.length - 1]'(Nat.sub_lt hRpos Nat.zero_lt_one) := by
      rw [List.getElem_append_right (by simp; omega)]
      congr 1
      simp only [List.length_append]
      omega
    have hq : IsImmersedPath Γ ((Jb ++ R) ++ Ja) := by
      refine isImmersedPath_append hJbR hJa ?_ ?_
      · rw [hJbRlast]; exact hJasrc.trans hRdst.symm
      · rw [hJbRlast]; exact hJa0
    let q := (Jb ++ R) ++ Ja
    have hqpos : 0 < q.length := List.length_pos_of_ne_nil hq.1.1
    have hq0 : q[0]'hqpos = Jb[0]'hJbpos := by
      simp only [q]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hJbpos]
    have hqlast : q[q.length - 1]'(Nat.sub_lt hqpos Nat.zero_lt_one) =
        Ja[Ja.length - 1]'(Nat.sub_lt hJapos Nat.zero_lt_one) := by
      simp only [q]
      rw [List.getElem_append_right (by simp; omega)]
      congr 1
      simp only [List.length_append]
      omega
    have hpq : IsImmersedPath Γ (p ++ q) := by
      refine isImmersedPath_append hp hq ?_ ?_
      · rw [hq0]; exact hJbsrc
      · rw [hq0]; exact hJb0
    have hcyc : IsCyclicallyImmersed Γ (p ++ q) := by
      refine ⟨hpq, ?_⟩
      intro hpos
      have h0 : (p ++ q)[0]'hpos = p[0]'hpPos := List.getElem_append_left hpPos
      have hlast : (p ++ q)[(p ++ q).length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) =
          Ja[Ja.length - 1]'(Nat.sub_lt hJapos Nat.zero_lt_one) := by
        rw [List.getElem_append_right (by simp; omega)]
        have hsub : (p ++ q).length - 1 - p.length = q.length - 1 := by
          simp only [List.length_append]; omega
        simp only [hsub]
        exact hqlast
      rw [h0, hlast]
      refine ⟨hJadst.symm, ?_⟩
      intro heq
      apply hJalast
      have := congrArg invLetter heq
      simpa using this.symm
    refine ⟨q, ?_, hcyc⟩
    simp only [q, List.length_append]
    omega

end MainClosure

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst
