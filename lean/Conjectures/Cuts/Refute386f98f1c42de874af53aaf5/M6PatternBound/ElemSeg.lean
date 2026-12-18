import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound.ThinGraph

/-!
# M6 Submodule 5: Elementary Segments, Comparison Maps, Dirichlet Piece Length, Pieces & Joins

Proves:
- Cutting interval pairs at traversal boundaries into at most `k0Const K0 C_nat I`
  elementary segments (`elemPairs`, `elemPairs_spec`)
- Comparison maps on chain coordinates (`compMap`, `elemSeg_comparison`)
- Dirichlet pigeonhole choice of piece length `t` (`dirichletQ`, `PatternBlueprint.pieceLen`)
- Pieces (`BpPiece`), occurrences (`BpOcc`), overlap lemma (`align_overlap`)
- Joined occurrences (`occJoined`) and the joins lemma (`occJoined_unique`, `unjoined_occ_bound`)
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section ElementarySegments

variable {K0 C_nat I L : ℕ}

/-- Split a single `IntervalPair` at cut position `(f, c)` if `c` lies strictly inside
    either of its two sides. -/
def cutPairAt {k : ℕ} (f : Fin k) (c : ℕ) (ip : IntervalPair k) : List (IntervalPair k) :=
  if h1 : ip.p1 = f ∧ ip.a1 < c ∧ c < ip.a1 + ip.len then
    let δ := c - ip.a1
    [ ⟨ip.p1, ip.a1, ip.p2, ip.a2 + (ip.len - δ), δ, by omega⟩,
      ⟨ip.p1, c, ip.p2, ip.a2, ip.len - δ, by omega⟩ ]
  else if h2 : ip.p2 = f ∧ ip.a2 < c ∧ c < ip.a2 + ip.len then
    let δ2 := c - ip.a2
    let δ1 := ip.len - δ2
    [ ⟨ip.p1, ip.a1, ip.p2, c, δ1, by omega⟩,
      ⟨ip.p1, ip.a1 + δ1, ip.p2, ip.a2, δ2, by omega⟩ ]
  else
    [ip]

/-- Cut every interval pair in a list at `(f, c)`. -/
def cutPairListAt {k : ℕ} (fc : Fin k × ℕ) (l : List (IntervalPair k)) : List (IntervalPair k) :=
  l.flatMap (cutPairAt fc.1 fc.2)

/-- List of all traversal-start cut points `(f, travOffset f idx)` across all paths of `bp`. -/
def cutPoints (bp : PatternBlueprint K0 C_nat I L) : List (Fin bp.k × ℕ) :=
  (List.finRange bp.k).flatMap (fun f =>
    (List.finRange (bp.traversals f).length).map (fun idx => (f, bp.travOffset f idx.1)))

lemma cutPoints_length (bp : PatternBlueprint K0 C_nat I L) :
    (cutPoints bp).length = ∑ f : Fin bp.k, (bp.traversals f).length := by
  unfold cutPoints
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange]
  exact (Fin.sum_univ_def _).symm

/-- Elementary segments obtained by cutting `bp.pairs` at all traversal boundaries. -/
def elemPairs (bp : PatternBlueprint K0 C_nat I L) : List (IntervalPair bp.k) :=
  (cutPoints bp).foldl (fun acc fc => cutPairListAt fc acc)
    ((List.finRange bp.m).map bp.pairs)

/-- Invariant maintained while cutting `bp.pairs` at traversal boundaries. -/
structure ValidPairList (bp : PatternBlueprint K0 C_nat I L) (l : List (IntervalPair bp.k)) : Prop where
  in_bounds_1 : ∀ ip ∈ l, ip.a1 + ip.len ≤ bp.pathLen ip.p1
  in_bounds_2 : ∀ ip ∈ l, ip.a2 + ip.len ≤ bp.pathLen ip.p2
  disjoint_sides : ∀ (i₁ i₂ : Fin l.length) (b₁ b₂ : Bool),
    (i₁, b₁) ≠ (i₂, b₂) →
    ∀ (f : Fin bp.k) (pos : ℕ),
      ¬ ((l[i₁.1]'i₁.2).contains b₁ f pos ∧ (l[i₂.1]'i₂.2).contains b₂ f pos)
  origin : ∀ ip ∈ l, ∀ t : ℕ, t < ip.len →
    ∃ (j : Fin bp.m) (t' : ℕ), t' < (bp.pairs j).len ∧
      ip.p1 = (bp.pairs j).p1 ∧ ip.a1 + t = (bp.pairs j).a1 + t' ∧
      ip.p2 = (bp.pairs j).p2 ∧ ip.a2 + (ip.len - 1 - t) = (bp.pairs j).a2 + ((bp.pairs j).len - 1 - t')
  sum_len : (l.map IntervalPair.len).sum = ∑ j : Fin bp.m, (bp.pairs j).len
  covers_orig : ∀ (j : Fin bp.m) (b : Bool) (f : Fin bp.k) (pos : ℕ),
    (bp.pairs j).contains b f pos → ∃ ip ∈ l, ip.contains b f pos

private lemma cutPairAt_contains_iff {k : ℕ} (f : Fin k) (c : ℕ) (ip : IntervalPair k)
    (b : Bool) (g : Fin k) (pos : ℕ) :
    (∃ ip' ∈ cutPairAt f c ip, ip'.contains b g pos) ↔ ip.contains b g pos := by
  unfold cutPairAt
  split_ifs with h1 h2
  · cases b <;> simp only [IntervalPair.contains, Bool.false_eq_true, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] <;> omega
  · cases b <;> simp only [IntervalPair.contains, Bool.false_eq_true, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] <;> omega
  · simp

private lemma cutPairAt_sum_len {k : ℕ} (f : Fin k) (c : ℕ) (ip : IntervalPair k) :
    ((cutPairAt f c ip).map IntervalPair.len).sum = ip.len := by
  unfold cutPairAt
  split_ifs with h1 h2 <;> simp <;> omega

private lemma cutPairAt_in_bounds {k : ℕ} (plen : Fin k → ℕ) (f : Fin k) (c : ℕ)
    (ip : IntervalPair k)
    (h1b : ip.a1 + ip.len ≤ plen ip.p1) (h2b : ip.a2 + ip.len ≤ plen ip.p2)
    (ip' : IntervalPair k) (hip' : ip' ∈ cutPairAt f c ip) :
    ip'.a1 + ip'.len ≤ plen ip'.p1 ∧ ip'.a2 + ip'.len ≤ plen ip'.p2 := by
  unfold cutPairAt at hip'
  split_ifs at hip' with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hip'
    rcases hip' with rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hip'
    rcases hip' with rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega⟩
  · simp only [List.mem_singleton] at hip'
    subst hip'; exact ⟨h1b, h2b⟩

private lemma cutPairAt_origin {k : ℕ} (f : Fin k) (c : ℕ) (ip ip' : IntervalPair k)
    (hip' : ip' ∈ cutPairAt f c ip) (t : ℕ) (ht : t < ip'.len) :
    ∃ t0 : ℕ, t0 < ip.len ∧
      ip'.p1 = ip.p1 ∧ ip'.a1 + t = ip.a1 + t0 ∧
      ip'.p2 = ip.p2 ∧ ip'.a2 + (ip'.len - 1 - t) = ip.a2 + (ip.len - 1 - t0) := by
  unfold cutPairAt at hip'
  split_ifs at hip' with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hip'
    rcases hip' with rfl | rfl
    · dsimp only at ht ⊢; exact ⟨t, by omega, rfl, rfl, rfl, by omega⟩
    · dsimp only at ht ⊢; exact ⟨(c - ip.a1) + t, by omega, rfl, by omega, rfl, by omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hip'
    rcases hip' with rfl | rfl
    · dsimp only at ht ⊢; exact ⟨t, by omega, rfl, rfl, rfl, by omega⟩
    · dsimp only at ht ⊢; exact ⟨(ip.len - (c - ip.a2)) + t, by omega, rfl, by omega, rfl, by omega⟩
  · simp only [List.mem_singleton] at hip'
    subst hip'
    exact ⟨t, ht, rfl, rfl, rfl, rfl⟩

private lemma cutPairAt_disjoint_self {k : ℕ} (f : Fin k) (c : ℕ) (ip : IntervalPair k)
    (hdisj : ∀ g pos, ¬ (ip.contains false g pos ∧ ip.contains true g pos))
    (i₁ i₂ : Fin (cutPairAt f c ip).length) (b₁ b₂ : Bool)
    (hne : (i₁, b₁) ≠ (i₂, b₂)) (g : Fin k) (pos : ℕ) :
    ¬ (((cutPairAt f c ip)[i₁.1]'i₁.2).contains b₁ g pos ∧
       ((cutPairAt f c ip)[i₂.1]'i₂.2).contains b₂ g pos) := by
  intro ⟨hc1, hc2⟩
  have hmem1 : ip.contains b₁ g pos :=
    (cutPairAt_contains_iff f c ip b₁ g pos).mp ⟨_, List.getElem_mem i₁.2, hc1⟩
  have hmem2 : ip.contains b₂ g pos :=
    (cutPairAt_contains_iff f c ip b₂ g pos).mp ⟨_, List.getElem_mem i₂.2, hc2⟩
  by_cases hb : b₁ = b₂
  · subst hb
    have hine : i₁ ≠ i₂ := fun h => hne (by rw [h])
    rcases i₁ with ⟨n1, hn1⟩; rcases i₂ with ⟨n2, hn2⟩
    have hval : n1 ≠ n2 := fun h => hine (Fin.ext h)
    unfold cutPairAt at hn1 hn2 hc1 hc2
    split_ifs at hn1 hn2 hc1 hc2 with h1 h2
    · simp only [List.length_cons, List.length_nil] at hn1 hn2
      cases n1 with
      | zero =>
        cases n2 with
        | zero => exact hval rfl
        | succ m2 =>
          cases m2 with
          | zero => cases b₁ <;> simp [IntervalPair.contains] at hc1 hc2 <;> omega
          | succ _ => omega
      | succ m1 =>
        cases m1 with
        | zero =>
          cases n2 with
          | zero => cases b₁ <;> simp [IntervalPair.contains] at hc1 hc2 <;> omega
          | succ _ => omega
        | succ _ => omega
    · simp only [List.length_cons, List.length_nil] at hn1 hn2
      cases n1 with
      | zero =>
        cases n2 with
        | zero => exact hval rfl
        | succ m2 =>
          cases m2 with
          | zero => cases b₁ <;> simp [IntervalPair.contains] at hc1 hc2 <;> omega
          | succ _ => omega
      | succ m1 =>
        cases m1 with
        | zero =>
          cases n2 with
          | zero => cases b₁ <;> simp [IntervalPair.contains] at hc1 hc2 <;> omega
          | succ _ => omega
        | succ _ => omega
    · simp only [List.length_cons, List.length_nil] at hn1 hn2
      omega
  · cases b₁ <;> cases b₂
    · exact hb rfl
    · exact hdisj g pos ⟨hmem1, hmem2⟩
    · exact hdisj g pos ⟨hmem2, hmem1⟩
    · exact hb rfl

private lemma cutPairAt_strict_elim {k : ℕ} (f : Fin k) (c : ℕ) (ip : IntervalPair k)
    (hdisj : ∀ g pos, ¬ (ip.contains false g pos ∧ ip.contains true g pos))
    (ip' : IntervalPair k) (hip' : ip' ∈ cutPairAt f c ip) :
    ¬ (ip'.p1 = f ∧ ip'.a1 < c ∧ c < ip'.a1 + ip'.len) ∧
    ¬ (ip'.p2 = f ∧ ip'.a2 < c ∧ c < ip'.a2 + ip'.len) := by
  unfold cutPairAt at hip'
  split_ifs at hip' with h1 h2
  · have hnot2 : ¬ ip.contains true f c := fun hc2 =>
      hdisj f c ⟨by simp [IntervalPair.contains, h1.1]; omega, hc2⟩
    simp only [IntervalPair.contains, ↓reduceIte] at hnot2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hip'
    rcases hip' with rfl | rfl <;> dsimp only <;>
      refine ⟨by omega, fun h => hnot2 ⟨h.1.symm, by omega, by omega⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hip'
    rcases hip' with rfl | rfl <;> dsimp only <;>
      refine ⟨fun h => h1 ⟨h.1, by omega, by omega⟩, by omega⟩
  · simp only [List.mem_singleton] at hip'
    subst hip'
    exact ⟨h1, h2⟩

private lemma cutPairAt_preserves_elim {k : ℕ} (f : Fin k) (c : ℕ)
    (f' : Fin k) (c' : ℕ) (ip : IntervalPair k)
    (hno1 : ¬ (ip.p1 = f' ∧ ip.a1 < c' ∧ c' < ip.a1 + ip.len))
    (hno2 : ¬ (ip.p2 = f' ∧ ip.a2 < c' ∧ c' < ip.a2 + ip.len))
    (ip' : IntervalPair k) (hip' : ip' ∈ cutPairAt f c ip) :
    ¬ (ip'.p1 = f' ∧ ip'.a1 < c' ∧ c' < ip'.a1 + ip'.len) ∧
    ¬ (ip'.p2 = f' ∧ ip'.a2 < c' ∧ c' < ip'.a2 + ip'.len) := by
  unfold cutPairAt at hip'
  split_ifs at hip' with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hip'
    rcases hip' with rfl | rfl <;> dsimp only <;>
      exact ⟨fun h => hno1 ⟨h.1, by omega, by omega⟩, fun h => hno2 ⟨h.1, by omega, by omega⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hip'
    rcases hip' with rfl | rfl <;> dsimp only <;>
      exact ⟨fun h => hno1 ⟨h.1, by omega, by omega⟩, fun h => hno2 ⟨h.1, by omega, by omega⟩⟩
  · simp only [List.mem_singleton] at hip'
    subst hip'
    exact ⟨hno1, hno2⟩

private lemma list_sum_flatMap {α : Type} (g : α → List ℕ) :
    ∀ l : List α, (l.flatMap g).sum = (l.map (fun a => (g a).sum)).sum
  | [] => rfl
  | a :: tl => by simp [List.flatMap_cons, List.sum_append, list_sum_flatMap g tl]

private lemma flatMap_getElem_locate {α β : Type} (g : α → List β) :
    ∀ (l : List α) (idx : Fin (l.flatMap g).length),
      ∃ (i : Fin l.length) (j : Fin (g (l[i.1]'i.2)).length),
        (l.flatMap g)[idx.1]'idx.2 = (g (l[i.1]'i.2))[j.1]'j.2 ∧
        idx.1 = ((l.take i.1).map (fun x => (g x).length)).sum + j.1
  | [], idx => absurd idx.2 (by simp)
  | a :: tl, ⟨pos, hpos⟩ => by
    simp only [List.flatMap_cons, List.length_append] at hpos ⊢
    by_cases hlt : pos < (g a).length
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨pos, hlt⟩, ?_, by simp⟩
      simp [List.getElem_append_left hlt]
    · have hrest : pos - (g a).length < (tl.flatMap g).length := by omega
      obtain ⟨i, j, heq, hidx⟩ := flatMap_getElem_locate g tl ⟨pos - (g a).length, hrest⟩
      dsimp only at hidx
      refine ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, j, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        exact heq
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

private lemma cutPairListAt_valid (bp : PatternBlueprint K0 C_nat I L)
    (fc : Fin bp.k × ℕ) (l : List (IntervalPair bp.k)) (hv : ValidPairList bp l) :
    ValidPairList bp (cutPairListAt fc l) ∧
    (cutPairListAt fc l).length ≤ l.length + 1 ∧
    (∀ ip' ∈ cutPairListAt fc l,
      ¬ (ip'.p1 = fc.1 ∧ ip'.a1 < fc.2 ∧ fc.2 < ip'.a1 + ip'.len) ∧
      ¬ (ip'.p2 = fc.1 ∧ ip'.a2 < fc.2 ∧ fc.2 < ip'.a2 + ip'.len)) := by
  rcases fc with ⟨f, c⟩
  have hval : ValidPairList bp (cutPairListAt (f, c) l) :=
    { in_bounds_1 := fun ip' hip' => by
        rw [cutPairListAt, List.mem_flatMap] at hip'
        rcases hip' with ⟨ip, hip, hmem⟩
        exact (cutPairAt_in_bounds bp.pathLen f c ip (hv.in_bounds_1 ip hip)
          (hv.in_bounds_2 ip hip) ip' hmem).1
      in_bounds_2 := fun ip' hip' => by
        rw [cutPairListAt, List.mem_flatMap] at hip'
        rcases hip' with ⟨ip, hip, hmem⟩
        exact (cutPairAt_in_bounds bp.pathLen f c ip (hv.in_bounds_1 ip hip)
          (hv.in_bounds_2 ip hip) ip' hmem).2
      disjoint_sides := fun i₁ i₂ b₁ b₂ hne g pos => by
        let i₁' : Fin (l.flatMap (cutPairAt f c)).length := ⟨i₁.1, i₁.2⟩
        let i₂' : Fin (l.flatMap (cutPairAt f c)).length := ⟨i₂.1, i₂.2⟩
        obtain ⟨k₁, j₁, heq₁, hpos₁⟩ := flatMap_getElem_locate (cutPairAt f c) l i₁'
        obtain ⟨k₂, j₂, heq₂, hpos₂⟩ := flatMap_getElem_locate (cutPairAt f c) l i₂'
        intro ⟨hc1, hc2⟩
        have hc1' : ((l.flatMap (cutPairAt f c))[i₁'.1]'i₁'.2).contains b₁ g pos := hc1
        have hc2' : ((l.flatMap (cutPairAt f c))[i₂'.1]'i₂'.2).contains b₂ g pos := hc2
        rw [heq₁] at hc1'; rw [heq₂] at hc2'
        by_cases hk : k₁ = k₂
        · subst hk
          have hjne : (j₁, b₁) ≠ (j₂, b₂) := by
            intro h
            have hb : b₁ = b₂ := congrArg Prod.snd h
            have hj : j₁ = j₂ := congrArg Prod.fst h
            apply hne
            have hi : i₁ = i₂ := Fin.ext (show i₁'.1 = i₂'.1 by rw [hpos₁, hpos₂, hj])
            rw [hi, hb]
          exact cutPairAt_disjoint_self f c (l[k₁.1]'k₁.2)
            (fun g' pos' => hv.disjoint_sides k₁ k₁ false true (fun h => Bool.noConfusion (congrArg Prod.snd h)) g' pos')
            j₁ j₂ b₁ b₂ hjne g pos ⟨hc1', hc2'⟩
        · have hm1 := (cutPairAt_contains_iff f c (l[k₁.1]'k₁.2) b₁ g pos).mp
            ⟨_, List.getElem_mem j₁.2, hc1'⟩
          have hm2 := (cutPairAt_contains_iff f c (l[k₂.1]'k₂.2) b₂ g pos).mp
            ⟨_, List.getElem_mem j₂.2, hc2'⟩
          exact hv.disjoint_sides k₁ k₂ b₁ b₂ (fun h => hk (congrArg Prod.fst h)) g pos ⟨hm1, hm2⟩
      origin := fun ip' hip' t ht => by
        rw [cutPairListAt, List.mem_flatMap] at hip'
        rcases hip' with ⟨ip, hip, hmem⟩
        obtain ⟨t0, ht0, hp1, ha1, hp2, ha2⟩ := cutPairAt_origin f c ip ip' hmem t ht
        obtain ⟨j, t', ht', jp1, ja1, jp2, ja2⟩ := hv.origin ip hip t0 ht0
        exact ⟨j, t', ht', hp1.trans jp1, ha1.trans ja1, hp2.trans jp2, ha2.trans ja2⟩
      sum_len := by
        rw [cutPairListAt, List.map_flatMap, list_sum_flatMap]
        have hcongr : l.map (fun ip => ((cutPairAt f c ip).map IntervalPair.len).sum) =
            l.map IntervalPair.len :=
          List.map_congr_left (fun ip _ => cutPairAt_sum_len f c ip)
        rw [hcongr]
        exact hv.sum_len
      covers_orig := fun j b g pos hcov => by
        obtain ⟨ip, hip, hcip⟩ := hv.covers_orig j b g pos hcov
        obtain ⟨ip', hip', hcip'⟩ := (cutPairAt_contains_iff f c ip b g pos).mpr hcip
        exact ⟨ip', List.mem_flatMap.mpr ⟨ip, hip, hip'⟩, hcip'⟩ }
  have hlen : (cutPairListAt (f, c) l).length ≤ l.length + 1 := by
    rw [cutPairListAt, List.length_flatMap]
    let splitPred : Fin l.length → Prop := fun i =>
      (l[i.1]'i.2).contains false f c ∨ (l[i.1]'i.2).contains true f c
    let _ : DecidablePred splitPred := Classical.decPred _
    have hcard_le1 : (Finset.univ.filter splitPred).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro i₁ hi₁ i₂ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitPred] at hi₁ hi₂
      by_contra hne
      rcases hi₁ with h1 | h1 <;> rcases hi₂ with h2 | h2
      · exact hv.disjoint_sides i₁ i₂ false false (fun h => hne (congrArg Prod.fst h)) f c ⟨h1, h2⟩
      · exact hv.disjoint_sides i₁ i₂ false true (fun h => hne (congrArg Prod.fst h)) f c ⟨h1, h2⟩
      · exact hv.disjoint_sides i₁ i₂ true false (fun h => hne (congrArg Prod.fst h)) f c ⟨h1, h2⟩
      · exact hv.disjoint_sides i₁ i₂ true true (fun h => hne (congrArg Prod.fst h)) f c ⟨h1, h2⟩
    have hsum_fin : (l.map (fun ip => (cutPairAt f c ip).length)).sum =
        ∑ i : Fin l.length, (cutPairAt f c (l[i.1]'i.2)).length := by
      symm
      rw [Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    rw [hsum_fin]
    have hbound : ∑ i : Fin l.length, (cutPairAt f c (l[i.1]'i.2)).length ≤
        ∑ i : Fin l.length, (1 + if splitPred i then 1 else 0) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold cutPairAt
      by_cases h1 : (l[i.1]'i.2).p1 = f ∧ (l[i.1]'i.2).a1 < c ∧ c < (l[i.1]'i.2).a1 + (l[i.1]'i.2).len
      · have hcf : splitPred i := Or.inl (by simp [IntervalPair.contains, h1.1]; omega)
        simp [h1, hcf]
      · by_cases h2 : (l[i.1]'i.2).p2 = f ∧ (l[i.1]'i.2).a2 < c ∧ c < (l[i.1]'i.2).a2 + (l[i.1]'i.2).len
        · have hct : splitPred i := Or.inr (by simp [IntervalPair.contains, h2.1]; omega)
          simp [h1, h2, hct]
        · simp [h1, h2]
    calc ∑ i : Fin l.length, (cutPairAt f c (l[i.1]'i.2)).length
        ≤ ∑ i : Fin l.length, (1 + if splitPred i then 1 else 0) := hbound
      _ = l.length + (Finset.univ.filter splitPred).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
      _ ≤ l.length + 1 := Nat.add_le_add_left hcard_le1 _
  have helim : ∀ ip' ∈ cutPairListAt (f, c) l,
      ¬ (ip'.p1 = f ∧ ip'.a1 < c ∧ c < ip'.a1 + ip'.len) ∧
      ¬ (ip'.p2 = f ∧ ip'.a2 < c ∧ c < ip'.a2 + ip'.len) := by
    intro ip' hip'
    rw [cutPairListAt, List.mem_flatMap] at hip'
    rcases hip' with ⟨ip, hip, hmem⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hip
    exact cutPairAt_strict_elim f c (l[i]'hi)
      (fun g pos => hv.disjoint_sides ⟨i, hi⟩ ⟨i, hi⟩ false true
        (fun h => Bool.noConfusion (congrArg Prod.snd h)) g pos) ip' hmem
  exact ⟨hval, hlen, helim⟩

lemma elemPairs_spec {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε) :
    ValidPairList bp (elemPairs bp) ∧
    (elemPairs bp).length ≤ k0Const K0 C_nat I ∧
    (∀ ip ∈ elemPairs bp, ∀ fc ∈ cutPoints bp,
      ¬ (ip.p1 = fc.1 ∧ ip.a1 < fc.2 ∧ fc.2 < ip.a1 + ip.len) ∧
      ¬ (ip.p2 = fc.1 ∧ ip.a2 < fc.2 ∧ fc.2 < ip.a2 + ip.len)) := by
  have hinit : ValidPairList bp ((List.finRange bp.m).map bp.pairs) :=
    { in_bounds_1 := fun ip hip => by
        rw [List.mem_map] at hip; rcases hip with ⟨j, _, rfl⟩; exact hv.in_bounds_1 j
      in_bounds_2 := fun ip hip => by
        rw [List.mem_map] at hip; rcases hip with ⟨j, _, rfl⟩; exact hv.in_bounds_2 j
      disjoint_sides := fun i₁ i₂ b₁ b₂ hne f pos => by
        have hlen : ((List.finRange bp.m).map bp.pairs).length = bp.m := by simp
        let j₁ : Fin bp.m := ⟨i₁.1, by omega⟩
        let j₂ : Fin bp.m := ⟨i₂.1, by omega⟩
        have heq1 : ((List.finRange bp.m).map bp.pairs)[i₁.1]'i₁.2 = bp.pairs j₁ := by simp [j₁]
        have heq2 : ((List.finRange bp.m).map bp.pairs)[i₂.1]'i₂.2 = bp.pairs j₂ := by simp [j₂]
        rw [heq1, heq2]
        have hjne : (j₁, b₁) ≠ (j₂, b₂) := fun h => hne (by
          have hf : j₁ = j₂ := congrArg Prod.fst h
          have hb : b₁ = b₂ := congrArg Prod.snd h
          have hval : j₁.1 = j₂.1 := congrArg Fin.val hf
          have hi : i₁ = i₂ := Fin.ext hval
          rw [hi, hb])
        exact hv.disjoint_sides j₁ j₂ b₁ b₂ hjne f pos
      origin := fun ip hip t ht => by
        rw [List.mem_map] at hip; rcases hip with ⟨j, _, rfl⟩
        exact ⟨j, t, ht, rfl, rfl, rfl, rfl⟩
      sum_len := by
        rw [List.map_map]
        exact (Fin.sum_univ_def _).symm
      covers_orig := fun j b f pos hcov =>
        ⟨bp.pairs j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, hcov⟩ }
  have hfold : ∀ (pts : List (Fin bp.k × ℕ)) (acc : List (IntervalPair bp.k)),
      ValidPairList bp acc →
      let res := pts.foldl (fun a fc => cutPairListAt fc a) acc
      ValidPairList bp res ∧
      res.length ≤ acc.length + pts.length ∧
      (∀ fc ∈ pts, ∀ ip ∈ res,
        ¬ (ip.p1 = fc.1 ∧ ip.a1 < fc.2 ∧ fc.2 < ip.a1 + ip.len) ∧
        ¬ (ip.p2 = fc.1 ∧ ip.a2 < fc.2 ∧ fc.2 < ip.a2 + ip.len)) := by
    intro pts
    induction pts with
    | nil =>
      intro acc hacc
      exact ⟨hacc, by simp, fun _ h => by simp at h⟩
    | cons fc tl ih =>
      intro acc hacc
      obtain ⟨hstep_v, hstep_len, hstep_elim⟩ := cutPairListAt_valid bp fc acc hacc
      obtain ⟨hres_v, hres_len, hres_elim⟩ := ih (cutPairListAt fc acc) hstep_v
      refine ⟨hres_v, ?_, ?_⟩
      · simp only [List.foldl_cons, List.length_cons] at hres_len ⊢; omega
      · intro fc' hfc' ip hip
        simp only [List.mem_cons] at hfc'
        rcases hfc' with rfl | htl
        · have hpres : ∀ (ps : List (Fin bp.k × ℕ)) (a : List (IntervalPair bp.k)),
              (∀ ip0 ∈ a,
                ¬ (ip0.p1 = fc'.1 ∧ ip0.a1 < fc'.2 ∧ fc'.2 < ip0.a1 + ip0.len) ∧
                ¬ (ip0.p2 = fc'.1 ∧ ip0.a2 < fc'.2 ∧ fc'.2 < ip0.a2 + ip0.len)) →
              ∀ ip1 ∈ ps.foldl (fun x y => cutPairListAt y x) a,
                ¬ (ip1.p1 = fc'.1 ∧ ip1.a1 < fc'.2 ∧ fc'.2 < ip1.a1 + ip1.len) ∧
                ¬ (ip1.p2 = fc'.1 ∧ ip1.a2 < fc'.2 ∧ fc'.2 < ip1.a2 + ip1.len) := by
            intro ps
            induction ps with
            | nil => intro a ha; exact ha
            | cons p ps' ihp =>
              intro a ha
              apply ihp
              intro ip1 hip1
              dsimp only [cutPairListAt] at hip1
              rw [List.mem_flatMap] at hip1
              rcases hip1 with ⟨ip0, hip0, hmem⟩
              exact cutPairAt_preserves_elim p.1 p.2 fc'.1 fc'.2 ip0 (ha ip0 hip0).1 (ha ip0 hip0).2 ip1 hmem
          exact hpres tl (cutPairListAt fc' acc) hstep_elim ip hip
        · exact hres_elim fc' htl ip hip
  obtain ⟨hv_res, hlen_res, helim_res⟩ := hfold (cutPoints bp) ((List.finRange bp.m).map bp.pairs) hinit
  refine ⟨hv_res, ?_, fun ip hip fc hfc => helim_res fc hfc ip hip⟩
  have h1 : ((List.finRange bp.m).map bp.pairs).length = bp.m := by simp
  have h2 := cutPoints_length bp
  have h3 := bp.hm_le
  have h4 := bp.htrav_tot
  unfold elemPairs k0Const
  omega

/-- Extensionality helper for `BpFacet bp`. -/
lemma bpFacet_ext {bp : PatternBlueprint K0 C_nat I L}
    {f₁ f₂ : Fin bp.k} {p₁ : Fin (bp.pathLen f₁)} {p₂ : Fin (bp.pathLen f₂)}
    (hf : f₁ = f₂) (hp : p₁.1 = p₂.1) :
    (⟨f₁, p₁⟩ : BpFacet bp) = ⟨f₂, p₂⟩ := by
  subst hf
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hp))

/-- Extensionality helper for `BpEdge bp`. -/
lemma bpEdge_ext {bp : PatternBlueprint K0 C_nat I L}
    {c₁ c₂ : Fin bp.numChains} {p₁ : Fin (bp.chainLen c₁)} {p₂ : Fin (bp.chainLen c₂)}
    (hc : c₁ = c₂) (hp : p₁.1 = p₂.1) :
    (⟨c₁, p₁⟩ : BpEdge bp) = ⟨c₂, p₂⟩ := by
  subst hc
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hp))

/-- An interval `[a, a + len)` inside path `f` that does not cross any traversal boundary
    lies entirely within a single traversal of `bp.traversals f`. -/
lemma interval_inside_single_trav (bp : PatternBlueprint K0 C_nat I L)
    (f : Fin bp.k) (a len : ℕ) (hlen_pos : 0 < len) (hbound : a + len ≤ bp.pathLen f)
    (hnocut : ∀ idx : Fin (bp.traversals f).length,
      ¬ (a < bp.travOffset f idx.1 ∧ bp.travOffset f idx.1 < a + len)) :
    let res := locateInList (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
      (bp.traversals f) a (by change a < bp.pathLen f; omega)
    res.2.1 + len ≤ bp.chainLen ((bp.traversals f)[res.1.1]'res.1.2).1 ∧
    (∀ (t : ℕ) (ht : t < len),
      bp.facetEquiv ⟨f, ⟨a + t, by omega⟩⟩ =
        ⟨f, res.1, ⟨res.2.1 + t, by
          have h1 : res.2.1 + len ≤ bp.chainLen ((bp.traversals f)[res.1.1]'res.1.2).1 := by
            -- proved right below, so use `∃ h` or state cleanly:
            have ha_eq := locateInList_offset (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
              (bp.traversals f) a (by change a < bp.pathLen f; omega)
            have hnext : bp.travOffset f res.1.1 + bp.chainLen ((bp.traversals f)[res.1.1]'res.1.2).1 =
                bp.travOffset f (res.1.1 + 1) := by
              unfold PatternBlueprint.travOffset
              rw [List.take_add_one, List.getElem?_eq_getElem res.1.2, Option.toList_some,
                List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            by_cases hlt : res.1.1 + 1 < (bp.traversals f).length
            · have hnc := hnocut ⟨res.1.1 + 1, hlt⟩
              dsimp only at hnc
              have : bp.travOffset f res.1.1 + res.2.1 = a := ha_eq
              have := res.2.2
              omega
            · have heq : res.1.1 + 1 = (bp.traversals f).length := by have := res.1.2; omega
              have htot : bp.travOffset f (res.1.1 + 1) = bp.pathLen f := by
                unfold PatternBlueprint.travOffset PatternBlueprint.pathLen
                rw [heq, List.take_length]
              have : bp.travOffset f res.1.1 + res.2.1 = a := ha_eq
              omega
          omega⟩⟩) := by
  let res := locateInList (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
    (bp.traversals f) a (by change a < bp.pathLen f; omega)
  have ha_eq : bp.travOffset f res.1.1 + res.2.1 = a :=
    locateInList_offset (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
      (bp.traversals f) a (by change a < bp.pathLen f; omega)
  have hoff_lt : res.2.1 < bp.chainLen ((bp.traversals f)[res.1.1]'res.1.2).1 := res.2.2
  have hnext : bp.travOffset f res.1.1 + bp.chainLen ((bp.traversals f)[res.1.1]'res.1.2).1 =
      bp.travOffset f (res.1.1 + 1) := by
    unfold PatternBlueprint.travOffset
    rw [List.take_add_one, List.getElem?_eq_getElem res.1.2, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hoff_len : res.2.1 + len ≤ bp.chainLen ((bp.traversals f)[res.1.1]'res.1.2).1 := by
    by_cases hlt : res.1.1 + 1 < (bp.traversals f).length
    · have hnc := hnocut ⟨res.1.1 + 1, hlt⟩
      dsimp only at hnc
      omega
    · have heq : res.1.1 + 1 = (bp.traversals f).length := by have := res.1.2; omega
      have htot : bp.travOffset f (res.1.1 + 1) = bp.pathLen f := by
        unfold PatternBlueprint.travOffset PatternBlueprint.pathLen
        rw [heq, List.take_length]
      omega
  refine ⟨hoff_len, fun t ht => ?_⟩
  have hsum : bp.travOffset f res.1.1 + (res.2.1 + t) = a + t := by omega
  have hinv := bp.facetEquiv.apply_symm_apply
    (⟨f, res.1, ⟨res.2.1 + t, by omega⟩⟩ : BpTravFacet bp)
  have hfeq : bp.facetEquiv.symm ⟨f, res.1, ⟨res.2.1 + t, by omega⟩⟩ =
      (⟨f, ⟨a + t, by omega⟩⟩ : BpFacet bp) := by
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    exact hsum
  rw [← hfeq, hinv]

/-- Comparison map on integer chain edge indices:
    `sameSign = true` corresponds to `σ = +1` (`p ↦ p + d`),
    `sameSign = false` corresponds to `σ = -1` (`p ↦ d - 1 - p`). -/
def compMap (sameSign : Bool) (d : ℤ) (p : ℕ) : ℤ :=
  if sameSign then (p : ℤ) + d else d - 1 - (p : ℤ)

lemma compMap_half_int (sameSign : Bool) (d : ℤ) (p : ℕ) :
    (compMap sameSign d p : ℝ) + 1 / 2 =
      (if sameSign then (1 : ℝ) else -1) * ((p : ℝ) + 1 / 2) + (d : ℝ) := by
  unfold compMap
  cases sameSign <;> simp <;> ring

/-- Unconditional extraction of the comparison sign and shift `(sameSign, d)` from an interval pair
    on `bp` (with `side = false` mapping side 1 → side 2, `side = true` mapping side 2 → side 1). -/
def segCompData (bp : PatternBlueprint K0 C_nat I L) (ip : IntervalPair bp.k) (side : Bool) :
    Bool × ℤ :=
  if h1 : ip.a1 < bp.pathLen ip.p1 then
    if h2 : ip.a2 < bp.pathLen ip.p2 then
      let res1 := bp.facetEquiv ⟨ip.p1, ⟨ip.a1, h1⟩⟩
      let res2 := bp.facetEquiv ⟨ip.p2, ⟨ip.a2, h2⟩⟩
      let t1 := (bp.traversals ip.p1)[res1.2.1.1]'res1.2.1.2
      let t2 := (bp.traversals ip.p2)[res2.2.1.1]'res2.2.1.2
      let off1 : ℤ := res1.2.2.1
      let off2 : ℤ := res2.2.2.1
      let L1 : ℤ := bp.chainLen t1.1
      let L2 : ℤ := bp.chainLen t2.1
      let len : ℤ := ip.len
      let sameSign := t1.2 != t2.2
      let d12 : ℤ :=
        match t1.2, t2.2 with
        | true, true => off1 + off2 + len
        | false, false => L1 + L2 - off1 - off2 - len
        | true, false => L2 - off2 - len - off1
        | false, true => off2 + len + off1 - L1
      if side then (sameSign, if sameSign then -d12 else d12) else (sameSign, d12)
    else (false, 0)
  else (false, 0)

/-- The comparison lemma (`lem:comparison`) for an elementary segment `ip ∈ elemPairs bp`. -/
lemma elemSeg_comparison {C ε : ℝ} (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (ip : IntervalPair bp.k) (hip : ip ∈ elemPairs bp) (side : Bool) :
    let hsp := elemPairs_spec bp hv
    let hb1 : ip.a1 + ip.len ≤ bp.pathLen ip.p1 := hsp.1.in_bounds_1 ip hip
    let hb2 : ip.a2 + ip.len ≤ bp.pathLen ip.p2 := hsp.1.in_bounds_2 ip hip
    let res1 := bp.facetEquiv ⟨ip.p1, ⟨ip.a1, by have := ip.len_pos; omega⟩⟩
    let res2 := bp.facetEquiv ⟨ip.p2, ⟨ip.a2, by have := ip.len_pos; omega⟩⟩
    let idx1 := res1.2.1
    let idx2 := res2.2.1
    let c1 := ((bp.traversals ip.p1)[idx1.1]'idx1.2).1
    let c2 := ((bp.traversals ip.p2)[idx2.1]'idx2.2).1
    let cA := if side then c2 else c1
    let cB := if side then c1 else c2
    let sd := segCompData bp ip side
    ((cA = cB ∧ sd.1 = true) → sd.2 ≠ 0) ∧
    (∀ (t : ℕ) (ht : t < ip.len),
      let ξ1 : BpFacet bp := ⟨ip.p1, ⟨ip.a1 + t, by omega⟩⟩
      let ξ2 : BpFacet bp := ⟨ip.p2, ⟨ip.a2 + (ip.len - 1 - t), by omega⟩⟩
      let ξA := if side then ξ2 else ξ1
      let ξB := if side then ξ1 else ξ2
      (bp.facetEdge ξA).1 = cA ∧ (bp.facetEdge ξB).1 = cB ∧
      ((bp.facetEdge ξB).2.1 : ℤ) = compMap sd.1 sd.2 (bp.facetEdge ξA).2.1 ∧
      (∀ (D : TwoPartDesign) (ℓ : BpEdge bp → SignedLetter D.S),
        bp.IsAdmissible ℓ →
        ℓ (bp.facetEdge ξB) =
          if sd.1 then ℓ (bp.facetEdge ξA) else invLetter (ℓ (bp.facetEdge ξA)))) := by
  have hsp := elemPairs_spec bp hv
  have hb1 : ip.a1 + ip.len ≤ bp.pathLen ip.p1 := hsp.1.in_bounds_1 ip hip
  have hb2 : ip.a2 + ip.len ≤ bp.pathLen ip.p2 := hsp.1.in_bounds_2 ip hip
  have ha1_lt : ip.a1 < bp.pathLen ip.p1 := by have := ip.len_pos; omega
  have ha2_lt : ip.a2 < bp.pathLen ip.p2 := by have := ip.len_pos; omega
  have hnc1 : ∀ idx : Fin (bp.traversals ip.p1).length,
      ¬ (ip.a1 < bp.travOffset ip.p1 idx.1 ∧ bp.travOffset ip.p1 idx.1 < ip.a1 + ip.len) := by
    intro idx ⟨h1, h2⟩
    have hmem : (ip.p1, bp.travOffset ip.p1 idx.1) ∈ cutPoints bp := by
      unfold cutPoints
      exact List.mem_flatMap.mpr ⟨ip.p1, List.mem_finRange _,
        List.mem_map.mpr ⟨idx, List.mem_finRange _, rfl⟩⟩
    exact (hsp.2.2 ip hip _ hmem).1 ⟨rfl, h1, h2⟩
  have hnc2 : ∀ idx : Fin (bp.traversals ip.p2).length,
      ¬ (ip.a2 < bp.travOffset ip.p2 idx.1 ∧ bp.travOffset ip.p2 idx.1 < ip.a2 + ip.len) := by
    intro idx ⟨h1, h2⟩
    have hmem : (ip.p2, bp.travOffset ip.p2 idx.1) ∈ cutPoints bp := by
      unfold cutPoints
      exact List.mem_flatMap.mpr ⟨ip.p2, List.mem_finRange _,
        List.mem_map.mpr ⟨idx, List.mem_finRange _, rfl⟩⟩
    exact (hsp.2.2 ip hip _ hmem).2 ⟨rfl, h1, h2⟩
  have hs1 := interval_inside_single_trav bp ip.p1 ip.a1 ip.len ip.len_pos hb1 hnc1
  have hs2 := interval_inside_single_trav bp ip.p2 ip.a2 ip.len ip.len_pos hb2 hnc2
  let res1 := locateInList (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
    (bp.traversals ip.p1) ip.a1 (by change ip.a1 < bp.pathLen ip.p1; exact ha1_lt)
  let res2 := locateInList (fun t : Fin bp.numChains × Bool => bp.chainLen t.1)
    (bp.traversals ip.p2) ip.a2 (by change ip.a2 < bp.pathLen ip.p2; exact ha2_lt)
  let idx1 : Fin (bp.traversals ip.p1).length := res1.1
  let idx2 : Fin (bp.traversals ip.p2).length := res2.1
  let off1 : ℕ := res1.2.1
  let off2 : ℕ := res2.2.1
  let t1 := (bp.traversals ip.p1)[idx1.1]'idx1.2
  let t2 := (bp.traversals ip.p2)[idx2.1]'idx2.2
  have h1len : off1 + ip.len ≤ bp.chainLen t1.1 := hs1.1
  have h2len : off2 + ip.len ≤ bp.chainLen t2.1 := hs2.1
  have hpoint : ∀ (t : ℕ) (ht : t < ip.len),
      let ξ1 : BpFacet bp := ⟨ip.p1, ⟨ip.a1 + t, by omega⟩⟩
      let ξ2 : BpFacet bp := ⟨ip.p2, ⟨ip.a2 + (ip.len - 1 - t), by omega⟩⟩
      let ξA := if side then ξ2 else ξ1
      let ξB := if side then ξ1 else ξ2
      (bp.facetEdge ξA).1 = (if side then t2.1 else t1.1) ∧
      (bp.facetEdge ξB).1 = (if side then t1.1 else t2.1) ∧
      ((bp.facetEdge ξB).2.1 : ℤ) =
        compMap (segCompData bp ip side).1 (segCompData bp ip side).2 (bp.facetEdge ξA).2.1 ∧
      (∀ (D : TwoPartDesign) (ℓ : BpEdge bp → SignedLetter D.S),
        bp.IsAdmissible ℓ →
        ℓ (bp.facetEdge ξB) =
          if (segCompData bp ip side).1 then ℓ (bp.facetEdge ξA)
          else invLetter (ℓ (bp.facetEdge ξA))) := by
    intro t ht
    let ξ1 : BpFacet bp := ⟨ip.p1, ⟨ip.a1 + t, by omega⟩⟩
    let ξ2 : BpFacet bp := ⟨ip.p2, ⟨ip.a2 + (ip.len - 1 - t), by omega⟩⟩
    have heq1 := hs1.2 t ht
    have heq2 := hs2.2 (ip.len - 1 - t) (by omega)
    have hedge1 : bp.facetEdge ξ1 =
        if t1.2 then ⟨t1.1, ⟨off1 + t, by omega⟩⟩
        else ⟨t1.1, ⟨bp.chainLen t1.1 - 1 - (off1 + t), by omega⟩⟩ := by
      unfold PatternBlueprint.facetEdge PatternBlueprint.travFacetEdge
      rw [heq1]
    have hedge2 : bp.facetEdge ξ2 =
        if t2.2 then ⟨t2.1, ⟨off2 + (ip.len - 1 - t), by omega⟩⟩
        else ⟨t2.1, ⟨bp.chainLen t2.1 - 1 - (off2 + (ip.len - 1 - t)), by omega⟩⟩ := by
      unfold PatternBlueprint.facetEdge PatternBlueprint.travFacetEdge
      rw [heq2]
    have hdir1 : bp.facetDir ξ1 = t1.2 := by
      unfold PatternBlueprint.facetDir PatternBlueprint.travFacetDir
      rw [heq1]
    have hdir2 : bp.facetDir ξ2 = t2.2 := by
      unfold PatternBlueprint.facetDir PatternBlueprint.travFacetDir
      rw [heq2]
    have hsd : segCompData bp ip side =
        let sameSign := t1.2 != t2.2
        let d12 : ℤ :=
          match t1.2, t2.2 with
          | true, true => (off1 : ℤ) + (off2 : ℤ) + (ip.len : ℤ)
          | false, false => (bp.chainLen t1.1 : ℤ) + (bp.chainLen t2.1 : ℤ) - (off1 : ℤ) - (off2 : ℤ) - (ip.len : ℤ)
          | true, false => (bp.chainLen t2.1 : ℤ) - (off2 : ℤ) - (ip.len : ℤ) - (off1 : ℤ)
          | false, true => (off2 : ℤ) + (ip.len : ℤ) + (off1 : ℤ) - (bp.chainLen t1.1 : ℤ)
        if side then (sameSign, if sameSign then -d12 else d12) else (sameSign, d12) := by
      unfold segCompData
      simp only [ha1_lt, ha2_lt, ↓reduceDIte]
      rfl
    have hmatch_adm : ∀ (D : TwoPartDesign) (ℓ : BpEdge bp → SignedLetter D.S),
        bp.IsAdmissible ℓ →
        bp.facetLabel ℓ ξ2 = invLetter (bp.facetLabel ℓ ξ1) := by
      intro D ℓ hadm
      obtain ⟨j, t', ht', hp1, ha1, hp2, ha2⟩ := hsp.1.origin ip hip t ht
      have h1j : (bp.pairs j).a1 + t' < bp.pathLen (bp.pairs j).p1 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht' _) (hv.in_bounds_1 j)
      have h2j : (bp.pairs j).a2 + ((bp.pairs j).len - 1 - t') < bp.pathLen (bp.pairs j).p2 := by
        have : (bp.pairs j).len - 1 - t' < (bp.pairs j).len := by omega
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left this _) (hv.in_bounds_2 j)
      have hpm := hadm.pair_match j t' ht' h1j h2j
      have hξ1eq : ξ1 = ⟨(bp.pairs j).p1, ⟨(bp.pairs j).a1 + t', h1j⟩⟩ := bpFacet_ext hp1 ha1
      have hξ2eq : ξ2 = ⟨(bp.pairs j).p2, ⟨(bp.pairs j).a2 + ((bp.pairs j).len - 1 - t'), h2j⟩⟩ := bpFacet_ext hp2 ha2
      rw [hξ1eq, hξ2eq]
      exact hpm
    cases side
    · dsimp only
      simp only [Bool.false_eq_true, ite_false] at hsd ⊢
      rw [hsd]
      cases hd1 : t1.2 <;> cases hd2 : t2.2 <;>
        simp only [hd1, hd2, Bool.false_eq_true, ite_false, ite_true, bne_self_eq_false,
          bne_iff_ne, ne_eq, not_false_eq_true] at hedge1 hedge2 hdir1 hdir2 ⊢
      · refine ⟨by rw [hedge1], by rw [hedge2], ?_, ?_⟩
        · change ((bp.facetEdge ξ2).2.1 : ℤ) = compMap _ _ (bp.facetEdge ξ1).2.1
          rw [hedge1, hedge2]; unfold compMap; simp only [Bool.false_eq_true, ite_false]; omega
        · intro D ℓ hadm
          have hm := hmatch_adm D ℓ hadm
          unfold PatternBlueprint.facetLabel at hm
          rw [hdir1, hdir2] at hm
          simp only [Bool.false_eq_true, ite_false] at hm
          have := congrArg invLetter hm
          simpa [invLetter_invLetter] using this
      · refine ⟨by rw [hedge1], by rw [hedge2], ?_, ?_⟩
        · change ((bp.facetEdge ξ2).2.1 : ℤ) = compMap _ _ (bp.facetEdge ξ1).2.1
          rw [hedge1, hedge2]; simp [compMap]; omega
        · intro D ℓ hadm
          have hm := hmatch_adm D ℓ hadm
          unfold PatternBlueprint.facetLabel at hm
          rw [hdir1, hdir2] at hm
          simp only [Bool.false_eq_true, ite_false, ite_true, invLetter_invLetter] at hm
          exact hm
      · refine ⟨by rw [hedge1], by rw [hedge2], ?_, ?_⟩
        · change ((bp.facetEdge ξ2).2.1 : ℤ) = compMap _ _ (bp.facetEdge ξ1).2.1
          rw [hedge1, hedge2]; simp [compMap]; omega
        · intro D ℓ hadm
          have hm := hmatch_adm D ℓ hadm
          unfold PatternBlueprint.facetLabel at hm
          rw [hdir1, hdir2] at hm
          simp only [Bool.false_eq_true, ite_false, ite_true] at hm
          have := congrArg invLetter hm
          simpa [invLetter_invLetter] using this
      · refine ⟨by rw [hedge1], by rw [hedge2], ?_, ?_⟩
        · change ((bp.facetEdge ξ2).2.1 : ℤ) = compMap _ _ (bp.facetEdge ξ1).2.1
          rw [hedge1, hedge2]; unfold compMap; simp only [Bool.false_eq_true, ite_false]; omega
        · intro D ℓ hadm
          have hm := hmatch_adm D ℓ hadm
          unfold PatternBlueprint.facetLabel at hm
          rw [hdir1, hdir2] at hm
          simp only [ite_true] at hm
          exact hm
    · dsimp only
      simp only [ite_true] at hsd ⊢
      rw [hsd]
      cases hd1 : t1.2 <;> cases hd2 : t2.2 <;>
        simp only [hd1, hd2, Bool.false_eq_true, ite_false, ite_true, bne_self_eq_false,
          bne_iff_ne, ne_eq, not_false_eq_true] at hedge1 hedge2 hdir1 hdir2 ⊢
      · refine ⟨by rw [hedge2], by rw [hedge1], ?_, ?_⟩
        · change ((bp.facetEdge ξ1).2.1 : ℤ) = compMap _ _ (bp.facetEdge ξ2).2.1
          rw [hedge1, hedge2]; unfold compMap; simp only [Bool.false_eq_true, ite_false]; omega
        · intro D ℓ hadm
          have hm := hmatch_adm D ℓ hadm
          unfold PatternBlueprint.facetLabel at hm
          rw [hdir1, hdir2] at hm
          simp only [Bool.false_eq_true, ite_false, invLetter_invLetter] at hm
          exact hm.symm
      · refine ⟨by rw [hedge2], by rw [hedge1], ?_, ?_⟩
        · change ((bp.facetEdge ξ1).2.1 : ℤ) = compMap _ _ (bp.facetEdge ξ2).2.1
          rw [hedge1, hedge2]; simp [compMap]; omega
        · intro D ℓ hadm
          have hm := hmatch_adm D ℓ hadm
          unfold PatternBlueprint.facetLabel at hm
          rw [hdir1, hdir2] at hm
          simp only [Bool.false_eq_true, ite_false, ite_true, invLetter_invLetter] at hm
          exact hm.symm
      · refine ⟨by rw [hedge2], by rw [hedge1], ?_, ?_⟩
        · change ((bp.facetEdge ξ1).2.1 : ℤ) = compMap _ _ (bp.facetEdge ξ2).2.1
          rw [hedge1, hedge2]; simp [compMap]; omega
        · intro D ℓ hadm
          have hm := hmatch_adm D ℓ hadm
          unfold PatternBlueprint.facetLabel at hm
          rw [hdir1, hdir2] at hm
          simp only [Bool.false_eq_true, ite_false, ite_true] at hm
          have := congrArg invLetter hm
          simpa [invLetter_invLetter] using this.symm
      · refine ⟨by rw [hedge2], by rw [hedge1], ?_, ?_⟩
        · change ((bp.facetEdge ξ1).2.1 : ℤ) = compMap _ _ (bp.facetEdge ξ2).2.1
          rw [hedge1, hedge2]; unfold compMap; simp only [Bool.false_eq_true, ite_false]; omega
        · intro D ℓ hadm
          have hm := hmatch_adm D ℓ hadm
          unfold PatternBlueprint.facetLabel at hm
          rw [hdir1, hdir2] at hm
          simp only [ite_true] at hm
          have := congrArg invLetter hm
          simpa [invLetter_invLetter] using this.symm
  refine ⟨?_, hpoint⟩
  rintro ⟨hceq, hss⟩ hd0
  have hp0 := hpoint 0 ip.len_pos
  rcases hp0 with ⟨hcA, hcB, hpos, _⟩
  rw [hss, hd0] at hpos
  unfold compMap at hpos
  simp only [↓reduceIte, add_zero] at hpos
  have hpos_nat : (bp.facetEdge (if side then ⟨ip.p2, ⟨ip.a2 + (ip.len - 1 - 0), by omega⟩⟩
        else ⟨ip.p1, ⟨ip.a1 + 0, by omega⟩⟩)).2.1 =
      (bp.facetEdge (if side then ⟨ip.p1, ⟨ip.a1 + 0, by omega⟩⟩
        else ⟨ip.p2, ⟨ip.a2 + (ip.len - 1 - 0), by omega⟩⟩)).2.1 := by omega
  have hedge_eq : bp.facetEdge ⟨ip.p1, ⟨ip.a1 + 0, by omega⟩⟩ =
      bp.facetEdge ⟨ip.p2, ⟨ip.a2 + (ip.len - 1 - 0), by omega⟩⟩ := by
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hceq hcA hcB hpos_nat
    · exact bpEdge_ext (hcA.trans (hceq.trans hcB.symm)) hpos_nat
    · exact bpEdge_ext (hcB.trans (hceq.symm.trans hcA.symm)) hpos_nat.symm
  obtain ⟨j, t', ht', hp1, ha1, hp2, ha2⟩ := hsp.1.origin ip hip 0 ip.len_pos
  have h1j : (bp.pairs j).a1 + t' < bp.pathLen (bp.pairs j).p1 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht' _) (hv.in_bounds_1 j)
  have h2j : (bp.pairs j).a2 + ((bp.pairs j).len - 1 - t') < bp.pathLen (bp.pairs j).p2 := by
    have : (bp.pairs j).len - 1 - t' < (bp.pairs j).len := by omega
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left this _) (hv.in_bounds_2 j)
  have hne := hv.pair_ne_edge j t' ht'
  dsimp only at hne
  apply hne
  have hξ1eq : (⟨ip.p1, ⟨ip.a1 + 0, by omega⟩⟩ : BpFacet bp) =
      ⟨(bp.pairs j).p1, ⟨(bp.pairs j).a1 + t', h1j⟩⟩ := bpFacet_ext hp1 ha1
  have hξ2eq : (⟨ip.p2, ⟨ip.a2 + (ip.len - 1 - 0), by omega⟩⟩ : BpFacet bp) =
      ⟨(bp.pairs j).p2, ⟨(bp.pairs j).a2 + ((bp.pairs j).len - 1 - t'), h2j⟩⟩ := bpFacet_ext hp2 ha2
  rw [← hξ1eq, ← hξ2eq]
  exact hedge_eq

end ElementarySegments

section DirichletPieceLength

/-- Simultaneous Diophantine parameter `Q = floor(L^(1 / (2*k0 + 2)))`. -/
noncomputable def dirichletQ (k0 L : ℕ) : ℕ :=
  Nat.floor ((L : ℝ) ^ (1 / (2 * (k0 : ℝ) + 2)))

lemma dirichletQ_ge_four {k0 L : ℕ} (h : 4 ^ (2 * k0 + 2) ≤ L) :
    4 ≤ dirichletQ k0 L := by
  unfold dirichletQ
  rw [Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg L) _)]
  have hpos : (0 : ℝ) < 2 * (k0 : ℝ) + 2 := by positivity
  have hpow : (4 : ℝ) ^ (2 * (k0 : ℝ) + 2) ≤ (L : ℝ) := by
    have hnat : ((4 ^ (2 * k0 + 2) : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h
    have hcast : ((4 ^ (2 * k0 + 2) : ℕ) : ℝ) = (4 : ℝ) ^ (2 * (k0 : ℝ) + 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    linarith
  calc (4 : ℝ)
      = ((4 : ℝ) ^ (2 * (k0 : ℝ) + 2)) ^ (1 / (2 * (k0 : ℝ) + 2)) := by
        rw [← Real.rpow_mul (by norm_num)]
        have hne : (2 * (k0 : ℝ) + 2) ≠ 0 := ne_of_gt hpos
        rw [mul_one_div_cancel hne, Real.rpow_one]
    _ ≤ (L : ℝ) ^ (1 / (2 * (k0 : ℝ) + 2)) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)

lemma dirichletQ_pow_le_sqrt (k0 L : ℕ) :
    ((dirichletQ k0 L : ℝ)) ^ (k0 + 1) ≤ Real.sqrt (L : ℝ) := by
  have hq : (dirichletQ k0 L : ℝ) ≤ (L : ℝ) ^ (1 / (2 * (k0 : ℝ) + 2)) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg L) _)
  calc ((dirichletQ k0 L : ℝ)) ^ (k0 + 1)
      ≤ ((L : ℝ) ^ (1 / (2 * (k0 : ℝ) + 2))) ^ (k0 + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hq _
    _ = ((L : ℝ) ^ (1 / (2 * (k0 : ℝ) + 2))) ^ ((k0 + 1 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
    _ = (L : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg L)]
        congr 1
        have hne : (k0 : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp
    _ = Real.sqrt (L : ℝ) := (Real.sqrt_eq_rpow _).symm

/-- Dirichlet pigeonhole: there exists `1 ≤ j0 ≤ Q^k0` simultaneously aligning all `k0` shifts. -/
lemma dirichlet_pigeonhole {k0 L Q : ℕ} (hQ : 1 ≤ Q) (_hL : 1 ≤ L) (ds : Fin k0 → ℤ) :
    ∃ j0 : ℕ, 1 ≤ j0 ∧ j0 ≤ Q ^ k0 ∧
      ∀ i : Fin k0, ∃ k1 : ℤ,
        |((j0 * Q : ℕ) : ℝ) * (ds i : ℝ) / (L : ℝ) - (k1 : ℝ)| ≤ 1 / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let x : ℕ → Fin k0 → ℝ := fun m i => ((m * Q : ℕ) : ℝ) * (ds i : ℝ) / (L : ℝ)
  let box : Fin (Q ^ k0 + 1) → (Fin k0 → Fin Q) := fun m i =>
    ⟨Nat.floor (Int.fract (x m.1 i) * (Q : ℝ)), by
      rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQ_pos))]
      calc Int.fract (x m.1 i) * (Q : ℝ) < 1 * (Q : ℝ) :=
            mul_lt_mul_of_pos_right (Int.fract_lt_one _) hQ_pos
        _ = (Q : ℝ) := one_mul _⟩
  have hcard : Fintype.card (Fin k0 → Fin Q) < Fintype.card (Fin (Q ^ k0 + 1)) := by
    simp
  obtain ⟨m₁, m₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hpair : ∀ (a b : Fin (Q ^ k0 + 1)), a.1 < b.1 → box a = box b →
      ∃ j0 : ℕ, 1 ≤ j0 ∧ j0 ≤ Q ^ k0 ∧
        ∀ i : Fin k0, ∃ k1 : ℤ,
          |((j0 * Q : ℕ) : ℝ) * (ds i : ℝ) / (L : ℝ) - (k1 : ℝ)| ≤ 1 / (Q : ℝ) := by
    intro a b hab hba
    refine ⟨b.1 - a.1, by omega, by have := b.2; omega, fun i => ?_⟩
    refine ⟨Int.floor (x b.1 i) - Int.floor (x a.1 i), ?_⟩
    have hfi : Nat.floor (Int.fract (x a.1 i) * (Q : ℝ)) =
        Nat.floor (Int.fract (x b.1 i) * (Q : ℝ)) :=
      congrArg Fin.val (congrFun hba i)
    set n0 := Nat.floor (Int.fract (x a.1 i) * (Q : ℝ))
    have ha_lo : (n0 : ℝ) ≤ Int.fract (x a.1 i) * (Q : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQ_pos))
    have ha_hi : Int.fract (x a.1 i) * (Q : ℝ) < (n0 : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb_lo : (n0 : ℝ) ≤ Int.fract (x b.1 i) * (Q : ℝ) := by
      rw [hfi]; exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQ_pos))
    have hb_hi : Int.fract (x b.1 i) * (Q : ℝ) < (n0 : ℝ) + 1 := by
      rw [hfi]; exact Nat.lt_floor_add_one _
    have hdiff_q : |(Int.fract (x b.1 i) - Int.fract (x a.1 i)) * (Q : ℝ)| ≤ 1 := by
      rw [sub_mul, abs_le]
      constructor <;> linarith
    have hdiff : |Int.fract (x b.1 i) - Int.fract (x a.1 i)| ≤ 1 / (Q : ℝ) := by
      rw [abs_mul, abs_of_pos hQ_pos] at hdiff_q
      exact (le_div_iff₀ hQ_pos).mpr hdiff_q
    have heq_val : ((b.1 - a.1) * Q : ℕ) * (ds i : ℝ) / (L : ℝ) -
        ((Int.floor (x b.1 i) - Int.floor (x a.1 i) : ℤ) : ℝ) =
        Int.fract (x b.1 i) - Int.fract (x a.1 i) := by
      have hsub : (((b.1 - a.1) * Q : ℕ) : ℝ) = ((b.1 * Q : ℕ) : ℝ) - ((a.1 * Q : ℕ) : ℝ) := by
        have hle : a.1 ≤ b.1 := le_of_lt hab
        have hnat : (b.1 - a.1) * Q + a.1 * Q = b.1 * Q := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        have hreal : (((b.1 - a.1) * Q + a.1 * Q : ℕ) : ℝ) = ((b.1 * Q : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hreal ⊢
        linarith
      rw [hsub]
      simp only [Int.fract, x, Int.cast_sub]
      ring
    rw [heq_val]
    exact hdiff
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact hpair m₁ m₂ hlt hbox
  · exact hpair m₂ m₁ hgt hbox.symm

/-- Canonical shift vector of length `k0Const K0 C_nat I` for a blueprint `bp`. -/
def bpShiftVec {K0 C_nat I L : ℕ} (bp : PatternBlueprint K0 C_nat I L) :
    Fin (k0Const K0 C_nat I) → ℤ := fun i =>
  if h : i.1 < (elemPairs bp).length then
    (segCompData bp ((elemPairs bp)[i.1]'h) false).2
  else 0

/-- Deterministic Dirichlet multiplier `j0` for `bp`. -/
noncomputable def PatternBlueprint.dirichletJ0 {K0 C_nat I L : ℕ}
    (bp : PatternBlueprint K0 C_nat I L) : ℕ :=
  let k0 := k0Const K0 C_nat I
  let Q := dirichletQ k0 L
  if h : 1 ≤ Q ∧ 1 ≤ L then
    Classical.choose (dirichlet_pigeonhole h.1 h.2 (bpShiftVec bp))
  else 1

/-- Deterministic piece length `t = L / (j0 * Q)` for `bp`. -/
noncomputable def PatternBlueprint.pieceLen {K0 C_nat I L : ℕ}
    (bp : PatternBlueprint K0 C_nat I L) : ℝ :=
  let Q := dirichletQ (k0Const K0 C_nat I) L
  if 1 ≤ Q ∧ 1 ≤ L then
    (L : ℝ) / ((bp.dirichletJ0 : ℝ) * (Q : ℝ))
  else 1

/-- Alignment slack `κ = 1 / Q + 2 / t` for `bp`. -/
noncomputable def PatternBlueprint.pieceKappa {K0 C_nat I L : ℕ}
    (bp : PatternBlueprint K0 C_nat I L) : ℝ :=
  let Q := dirichletQ (k0Const K0 C_nat I) L
  1 / (Q : ℝ) + 2 / bp.pieceLen

lemma PatternBlueprint.pieceLen_spec {K0 C_nat I L : ℕ}
    (bp : PatternBlueprint K0 C_nat I L)
    (hQ : 1 ≤ dirichletQ (k0Const K0 C_nat I) L) (hL : 1 ≤ L) :
    Real.sqrt (L : ℝ) ≤ bp.pieceLen ∧
    bp.pieceLen ≤ (L : ℝ) / (dirichletQ (k0Const K0 C_nat I) L : ℝ) ∧
    ∀ i : Fin (k0Const K0 C_nat I), ∃ k1 : ℤ,
      |(bpShiftVec bp i : ℝ) - (k1 : ℝ) * bp.pieceLen| ≤
        bp.pieceLen / (dirichletQ (k0Const K0 C_nat I) L : ℝ) := by
  have hj_spec := Classical.choose_spec (dirichlet_pigeonhole hQ hL (bpShiftVec bp))
  have hj_eq : bp.dirichletJ0 = Classical.choose (dirichlet_pigeonhole hQ hL (bpShiftVec bp)) := by
    unfold PatternBlueprint.dirichletJ0
    simp only [hQ, hL, and_self, ↓reduceDIte]
  have ht_eq : bp.pieceLen = (L : ℝ) / ((bp.dirichletJ0 : ℝ) * (dirichletQ (k0Const K0 C_nat I) L : ℝ)) := by
    unfold PatternBlueprint.pieceLen
    simp only [hQ, hL, and_self, ↓reduceIte]
  set k0 := k0Const K0 C_nat I
  set Q := dirichletQ k0 L
  rw [← hj_eq] at hj_spec
  rcases hj_spec with ⟨hj_ge1, hj_le, happrox⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hj_pos : (0 : ℝ) < (bp.dirichletJ0 : ℝ) := by exact_mod_cast hj_ge1
  have ht_pos : 0 < bp.pieceLen := by rw [ht_eq]; positivity
  refine ⟨?_, ?_, ?_⟩
  · have hjQ_le : (bp.dirichletJ0 : ℝ) * (Q : ℝ) ≤ (Q : ℝ) ^ (k0 + 1) := by
      have h1 : (bp.dirichletJ0 : ℝ) ≤ (Q : ℝ) ^ k0 := by exact_mod_cast hj_le
      calc (bp.dirichletJ0 : ℝ) * (Q : ℝ)
          ≤ (Q : ℝ) ^ k0 * (Q : ℝ) := mul_le_mul_of_nonneg_right h1 (le_of_lt hQ_pos)
        _ = (Q : ℝ) ^ (k0 + 1) := (pow_succ (Q : ℝ) k0).symm
    have hsqrt_le := dirichletQ_pow_le_sqrt k0 L
    have hjQ_sqrt : (bp.dirichletJ0 : ℝ) * (Q : ℝ) ≤ Real.sqrt (L : ℝ) := le_trans hjQ_le hsqrt_le
    rw [ht_eq, le_div_iff₀ (mul_pos hj_pos hQ_pos)]
    calc Real.sqrt (L : ℝ) * ((bp.dirichletJ0 : ℝ) * (Q : ℝ))
        ≤ Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) :=
          mul_le_mul_of_nonneg_left hjQ_sqrt (Real.sqrt_nonneg _)
      _ = (L : ℝ) := Real.mul_self_sqrt (le_of_lt hL_pos)
  · rw [ht_eq]
    have hj1 : (1 : ℝ) ≤ (bp.dirichletJ0 : ℝ) := by exact_mod_cast hj_ge1
    exact div_le_div_of_nonneg_left (le_of_lt hL_pos) hQ_pos (by nlinarith)
  · intro i
    obtain ⟨k1, hk1⟩ := happrox i
    refine ⟨k1, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hk1 (le_of_lt ht_pos)
    have hmul' : |(((bp.dirichletJ0 * Q : ℕ) : ℝ) * (bpShiftVec bp i : ℝ) / (L : ℝ) - (k1 : ℝ)) *
        bp.pieceLen| ≤ 1 / (Q : ℝ) * bp.pieceLen := by
      rw [abs_mul, abs_of_pos ht_pos]
      exact hmul
    have hlhs : (((bp.dirichletJ0 * Q : ℕ) : ℝ) * (bpShiftVec bp i : ℝ) / (L : ℝ) - (k1 : ℝ)) *
        bp.pieceLen = (bpShiftVec bp i : ℝ) - (k1 : ℝ) * bp.pieceLen := by
      rw [ht_eq]
      push_cast
      have hLne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
      have hjne : (bp.dirichletJ0 : ℝ) ≠ 0 := ne_of_gt hj_pos
      have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos
      field_simp
    rw [hlhs] at hmul'
    calc |(bpShiftVec bp i : ℝ) - (k1 : ℝ) * bp.pieceLen|
        ≤ 1 / (Q : ℝ) * bp.pieceLen := hmul'
      _ = bp.pieceLen / (Q : ℝ) := by ring

lemma PatternBlueprint.pieceLen_large {K0 C_nat I L : ℕ}
    (bp : PatternBlueprint K0 C_nat I L) (hK0 : 1 ≤ K0)
    (hQ4 : 4 ≤ dirichletQ (k0Const K0 C_nat I) L) :
    16 ≤ bp.pieceLen ∧
    8 ≤ bp.pieceLen ∧
    (bp.pieceLen + 1) / 2 < (1 - bp.pieceKappa) * bp.pieceLen ∧
    0 < bp.pieceKappa ∧ bp.pieceKappa ≤ 3 / 8 := by
  set k0 := k0Const K0 C_nat I
  set Q := dirichletQ k0 L
  have hk0_pos : 1 ≤ k0 := k0Const_pos K0 C_nat I hK0
  have hQ_pow : (16 : ℝ) ≤ (Q : ℝ) ^ (k0 + 1) := by
    have h4 : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ4
    have h2 : (2 : ℕ) ≤ k0 + 1 := by omega
    calc (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (4 : ℝ) ^ (k0 + 1) := pow_le_pow_right₀ (by norm_num) h2
      _ ≤ (Q : ℝ) ^ (k0 + 1) := pow_le_pow_left₀ (by norm_num) h4 _
  have hsqrt16 : (16 : ℝ) ≤ Real.sqrt (L : ℝ) := le_trans hQ_pow (dirichletQ_pow_le_sqrt k0 L)
  have hL_ge : 256 ≤ L := by
    have hsq : (16 : ℝ) ^ 2 ≤ (Real.sqrt (L : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hsqrt16 2
    rw [Real.sq_sqrt (Nat.cast_nonneg L)] at hsq
    have : (256 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hsp := bp.pieceLen_spec (le_trans (by decide : 1 ≤ 4) hQ4) (by omega)
  have ht16 : 16 ≤ bp.pieceLen := le_trans hsqrt16 hsp.1
  have hQ_real : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ4
  have hQ_inv : 1 / (Q : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hQ_real
  have ht_inv : 2 / bp.pieceLen ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hkap_pos : 0 < bp.pieceKappa := by
    unfold PatternBlueprint.pieceKappa
    positivity
  have hkap_le : bp.pieceKappa ≤ 3 / 8 := by
    unfold PatternBlueprint.pieceKappa
    linarith
  have hoverlap : (bp.pieceLen + 1) / 2 < (1 - bp.pieceKappa) * bp.pieceLen := by
    nlinarith
  exact ⟨ht16, by linarith, hoverlap, hkap_pos, hkap_le⟩

lemma PatternBlueprint.elemSeg_shift_approx {K0 C_nat I L : ℕ} {C ε : ℝ}
    (bp : PatternBlueprint K0 C_nat I L) (hv : bp.IsValid C ε)
    (hQ : 1 ≤ dirichletQ (k0Const K0 C_nat I) L) (hL : 1 ≤ L)
    (ip : IntervalPair bp.k) (hip : ip ∈ elemPairs bp) (side : Bool) :
    ∃ k1 : ℤ,
      |((segCompData bp ip side).2 : ℝ) - (k1 : ℝ) * bp.pieceLen| ≤
        bp.pieceLen / (dirichletQ (k0Const K0 C_nat I) L : ℝ) := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hip
  have hlen_le := (elemPairs_spec bp hv).2.1
  have hlt : idx < k0Const K0 C_nat I := lt_of_lt_of_le hidx hlen_le
  obtain ⟨k1, hk1⟩ := (bp.pieceLen_spec hQ hL).2.2 ⟨idx, hlt⟩
  have hvec : bpShiftVec bp ⟨idx, hlt⟩ = (segCompData bp ((elemPairs bp)[idx]'hidx) false).2 := by
    unfold bpShiftVec; simp [hidx]
  rw [hvec] at hk1
  have hside_abs : (segCompData bp ((elemPairs bp)[idx]'hidx) side).2 =
      (segCompData bp ((elemPairs bp)[idx]'hidx) false).2 ∨
      (segCompData bp ((elemPairs bp)[idx]'hidx) side).2 =
      -(segCompData bp ((elemPairs bp)[idx]'hidx) false).2 := by
    cases side
    · left; rfl
    · unfold segCompData
      by_cases h1 : ((elemPairs bp)[idx]'hidx).a1 < bp.pathLen ((elemPairs bp)[idx]'hidx).p1
      · by_cases h2 : ((elemPairs bp)[idx]'hidx).a2 < bp.pathLen ((elemPairs bp)[idx]'hidx).p2
        · simp only [h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp
        · simp [h1, h2]
      · simp [h1]
  rcases hside_abs with hsame | hneg
  · exact ⟨k1, by rw [hsame]; exact hk1⟩
  · refine ⟨-k1, ?_⟩
    rw [hneg]
    push_cast
    have : -((segCompData bp ((elemPairs bp)[idx]'hidx) false).2 : ℝ) - -(k1 : ℝ) * bp.pieceLen =
        -(((segCompData bp ((elemPairs bp)[idx]'hidx) false).2 : ℝ) - (k1 : ℝ) * bp.pieceLen) := by ring
    rw [this, abs_neg]
    exact hk1

end DirichletPieceLength

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound
