import Mathlib
import Conjectures.Cuts.Refute1afdb45ad851fa30ad925751.Defs

namespace PCP4Refute.Part3

/-!
# Guarded Binary Tag to 4-Pair Binary PCP

Formalization of Halava-Salo Sections 3 and 4:
the 4-pair binary PCP instance constructed from a guarded binary tag
ruleset has a solution if and only if the tag computation halts.
-/

/-- Three-letter intermediate alphabet `{0, a, z}`. -/
inductive Sym3
  | zero
  | a
  | z
  deriving DecidableEq

/-- Fixed-length two-bit binary code for `Sym3`. -/
def binSym : Sym3 → List Bool
  | Sym3.zero => [false, false]
  | Sym3.a    => [false, true]
  | Sym3.z    => [true, false]

/-- Homomorphic extension of `binSym` to words over `Sym3`. -/
def binWord (w : List Sym3) : List Bool :=
  w.flatMap binSym

lemma binWord_nil : binWord [] = [] := rfl

lemma binWord_cons (s : Sym3) (w : List Sym3) :
    binWord (s :: w) = binSym s ++ binWord w := rfl

lemma binWord_append (w1 w2 : List Sym3) :
    binWord (w1 ++ w2) = binWord w1 ++ binWord w2 := by
  simp [binWord, List.flatMap_append]

lemma binWord_injective : Function.Injective binWord := by
  intro w1
  induction w1 with
  | nil =>
    intro w2 h
    cases w2 with
    | nil => rfl
    | cons s t =>
      cases s <;> simp [binWord, binSym] at h
  | cons s1 t1 ih =>
    intro w2 h
    cases w2 with
    | nil =>
      cases s1 <;> simp [binWord, binSym] at h
    | cons s2 t2 =>
      cases s1 <;> cases s2 <;> simp [binWord, binSym] at h
      · exact congrArg (Sym3.zero :: ·) (ih h)
      · exact congrArg (Sym3.a :: ·) (ih h)
      · exact congrArg (Sym3.z :: ·) (ih h)

/-- Tag-letter encoding `E` over `Sym3` with parameter `k = d - 1`. -/
def E (k : ℕ) : Bool → List Sym3
  | false => List.replicate k Sym3.zero ++ [Sym3.a, Sym3.z]
  | true  => [Sym3.a]

/-- Homomorphic extension of `E k` to binary tag words. -/
def EWord (k : ℕ) (w : List Bool) : List Sym3 :=
  w.flatMap (E k)

lemma EWord_nil (k : ℕ) : EWord k [] = [] := rfl

lemma EWord_cons (k : ℕ) (b : Bool) (w : List Bool) :
    EWord k (b :: w) = E k b ++ EWord k w := rfl

lemma EWord_append (k : ℕ) (w1 w2 : List Bool) :
    EWord k (w1 ++ w2) = EWord k w1 ++ EWord k w2 := by
  simp [EWord, List.flatMap_append]

lemma binWord_EWord (k : ℕ) (w : List Bool) :
    binWord (EWord k w) = w.flatMap (fun b => binWord (E k b)) := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    simp [EWord_cons, binWord_append, ih]

lemma E_ne_nil (k : ℕ) (b : Bool) : E k b ≠ [] := by
  cases b <;> simp [E]

lemma E_eq_false_cons (k : ℕ) (hk : 0 < k) :
    E k false = Sym3.zero :: (List.replicate (k - 1) Sym3.zero ++ [Sym3.a, Sym3.z]) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp [E, List.replicate_succ]

lemma EWord_ne_z_cons (k : ℕ) (hk : 0 < k) (w : List Bool) (r : List Sym3) :
    EWord k w ≠ Sym3.z :: r := by
  cases w with
  | nil => simp [EWord]
  | cons b t =>
    cases b with
    | false =>
      rw [EWord_cons, E_eq_false_cons k hk]
      simp
    | true =>
      simp [EWord_cons, E]

lemma EWord_cancel_init (k : ℕ) (hk : 0 < k) (u w : List Bool) (r : List Sym3)
    (h : EWord k w = EWord k u ++ r) :
    ∃ w', w = u ++ w' ∧ EWord k w' = r := by
  induction u generalizing w with
  | nil =>
    exact ⟨w, rfl, h⟩
  | cons b u' ih =>
    cases w with
    | nil =>
      rw [EWord_nil, EWord_cons, List.append_assoc] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (E_ne_nil k b)
    | cons b' w1 =>
      rw [EWord_cons, EWord_cons, List.append_assoc] at h
      have hbb : b' = b := by
        cases b' <;> cases b
        · rfl
        · rw [E_eq_false_cons k hk] at h
          simp [E] at h
        · rw [E_eq_false_cons k hk] at h
          simp [E] at h
        · rfl
      subst hbb
      have htail : EWord k w1 = EWord k u' ++ r := List.append_cancel_left h
      obtain ⟨w', hw1, hr⟩ := ih w1 htail
      exact ⟨w', by simp [hw1], hr⟩

lemma EWord_injective (k : ℕ) (hk : 0 < k) : Function.Injective (EWord k) := by
  intro w1 w2 h
  have h1 : EWord k w1 = EWord k w2 ++ [] := by simpa using h
  obtain ⟨w', hw1, hw'nil⟩ := EWord_cancel_init k hk w2 w1 [] h1
  cases w' with
  | nil => simpa using hw1
  | cons b t =>
    rw [EWord_cons] at hw'nil
    exact absurd (List.append_eq_nil_iff.mp hw'nil).1 (E_ne_nil k b)

/-- The initial part `U = P.take (P.length - 1)` of `P`. -/
def UWord (P : List Bool) : List Bool :=
  P.take (P.length - 1)

/-- The rotated word `Q = b U = false :: U`. -/
def QWord (P : List Bool) : List Bool :=
  false :: UWord P

/-- The four-pair binary PCP instance constructed from `(d, P)`. -/
def pcp4Instance (d : ℕ) (P : List Bool) : List (List Bool × List Bool) :=
  let k := d - 1
  let U := UWord P
  [ (binWord (E k false), binWord [Sym3.zero]),
    (binWord (E k true),  binWord [Sym3.zero]),
    (binWord (E k false), binWord [Sym3.a, Sym3.z]),
    (binWord (E k true),  binWord ([Sym3.a, Sym3.z] ++ EWord k U)) ]

theorem pcp4Instance_primrec (d : ℕ) : Primrec (pcp4Instance d) := by
  let k := d - 1
  have hU : Primrec UWord :=
    Primrec.list_take.comp
      (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
      Primrec.id
  have hF : Primrec (fun b : Bool => binWord (E k b)) :=
    (Primrec.cond Primrec.id
      (Primrec.const (binWord (E k true)))
      (Primrec.const (binWord (E k false)))).of_eq (fun b => by cases b <;> rfl)
  have hFW : Primrec (fun P : List Bool => binWord (EWord k (UWord P))) :=
    (Primrec.list_flatMap hU (hF.comp Primrec.snd).to₂).of_eq (fun P =>
      (binWord_EWord k (UWord P)).symm)
  have hBot3 : Primrec (fun P : List Bool =>
      binWord ([Sym3.a, Sym3.z] ++ EWord k (UWord P))) :=
    (Primrec.list_append.comp (Primrec.const (binWord [Sym3.a, Sym3.z])) hFW).of_eq (fun P =>
      (binWord_append [Sym3.a, Sym3.z] (EWord k (UWord P))).symm)
  have hPair3 : Primrec (fun P : List Bool =>
      (binWord (E k true), binWord ([Sym3.a, Sym3.z] ++ EWord k (UWord P)))) :=
    Primrec.pair (Primrec.const (binWord (E k true))) hBot3
  have hTail3 : Primrec (fun P : List Bool =>
      [(binWord (E k true), binWord ([Sym3.a, Sym3.z] ++ EWord k (UWord P)))]) :=
    Primrec.list_cons.comp hPair3 (Primrec.const [])
  have hTail2 : Primrec (fun P : List Bool =>
      (binWord (E k false), binWord [Sym3.a, Sym3.z]) ::
      [(binWord (E k true), binWord ([Sym3.a, Sym3.z] ++ EWord k (UWord P)))]) :=
    Primrec.list_cons.comp (Primrec.const (binWord (E k false), binWord [Sym3.a, Sym3.z])) hTail3
  have hTail1 : Primrec (fun P : List Bool =>
      (binWord (E k true), binWord [Sym3.zero]) ::
      (binWord (E k false), binWord [Sym3.a, Sym3.z]) ::
      [(binWord (E k true), binWord ([Sym3.a, Sym3.z] ++ EWord k (UWord P)))]) :=
    Primrec.list_cons.comp (Primrec.const (binWord (E k true), binWord [Sym3.zero])) hTail2
  exact (Primrec.list_cons.comp
    (Primrec.const (binWord (E k false), binWord [Sym3.zero])) hTail1).of_eq (fun _ => rfl)

/-! ### Three-letter tile presentation -/

/-- Top word of tile `i` (0 = D, 1 = C, 2 = B, 3 = A) over `Sym3`. -/
def tile3Top (k : ℕ) : ℕ → List Sym3
  | 0 => E k false
  | 1 => E k true
  | 2 => E k false
  | _ => E k true

/-- Bottom word of tile `i` (0 = D, 1 = C, 2 = B, 3 = A) over `Sym3`. -/
def tile3Bot (k : ℕ) (U : List Bool) : ℕ → List Sym3
  | 0 => [Sym3.zero]
  | 1 => [Sym3.zero]
  | 2 => [Sym3.a, Sym3.z]
  | _ => [Sym3.a, Sym3.z] ++ EWord k U

/-- Concatenated top word of a tile index sequence over `Sym3`. -/
def tiles3Top (k : ℕ) (I : List ℕ) : List Sym3 :=
  I.flatMap (tile3Top k)

/-- Concatenated bottom word of a tile index sequence over `Sym3`. -/
def tiles3Bot (k : ℕ) (U : List Bool) (I : List ℕ) : List Sym3 :=
  I.flatMap (tile3Bot k U)

lemma tiles3Top_nil (k : ℕ) : tiles3Top k [] = [] := rfl

lemma tiles3Top_cons (k : ℕ) (a : ℕ) (I : List ℕ) :
    tiles3Top k (a :: I) = tile3Top k a ++ tiles3Top k I := rfl

lemma tiles3Top_append (k : ℕ) (I1 I2 : List ℕ) :
    tiles3Top k (I1 ++ I2) = tiles3Top k I1 ++ tiles3Top k I2 := by
  simp [tiles3Top, List.flatMap_append]

lemma tiles3Bot_nil (k : ℕ) (U : List Bool) : tiles3Bot k U [] = [] := rfl

lemma tiles3Bot_cons (k : ℕ) (U : List Bool) (a : ℕ) (I : List ℕ) :
    tiles3Bot k U (a :: I) = tile3Bot k U a ++ tiles3Bot k U I := rfl

lemma tiles3Bot_append (k : ℕ) (U : List Bool) (I1 I2 : List ℕ) :
    tiles3Bot k U (I1 ++ I2) = tiles3Bot k U I1 ++ tiles3Bot k U I2 := by
  simp [tiles3Bot, List.flatMap_append]

lemma pcp4Instance_length (d : ℕ) (P : List Bool) :
    (pcp4Instance d P).length = 4 := rfl

lemma pcp4Instance_getD_fst (d : ℕ) (P : List Bool) (i : ℕ) (hi : i < 4) :
    ((pcp4Instance d P).getD i ([], [])).1 = binWord (tile3Top (d - 1) i) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => omega

lemma pcp4Instance_getD_snd (d : ℕ) (P : List Bool) (i : ℕ) (hi : i < 4) :
    ((pcp4Instance d P).getD i ([], [])).2 = binWord (tile3Bot (d - 1) (UWord P) i) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => omega

lemma pcp4_top_eq_binWord (d : ℕ) (P : List Bool) (I : List ℕ)
    (hI : ∀ i ∈ I, i < 4) :
    (I.flatMap fun i => ((pcp4Instance d P).getD i ([], [])).1) =
      binWord (tiles3Top (d - 1) I) := by
  induction I with
  | nil => rfl
  | cons a t ih =>
    have ha : a < 4 := hI a List.mem_cons_self
    have ht : ∀ i ∈ t, i < 4 := fun i hi => hI i (List.mem_cons_of_mem a hi)
    rw [List.flatMap_cons, tiles3Top_cons, binWord_append, pcp4Instance_getD_fst d P a ha, ih ht]

lemma pcp4_bot_eq_binWord (d : ℕ) (P : List Bool) (I : List ℕ)
    (hI : ∀ i ∈ I, i < 4) :
    (I.flatMap fun i => ((pcp4Instance d P).getD i ([], [])).2) =
      binWord (tiles3Bot (d - 1) (UWord P) I) := by
  induction I with
  | nil => rfl
  | cons a t ih =>
    have ha : a < 4 := hI a List.mem_cons_self
    have ht : ∀ i ∈ t, i < 4 := fun i hi => hI i (List.mem_cons_of_mem a hi)
    rw [List.flatMap_cons, tiles3Bot_cons, binWord_append, pcp4Instance_getD_snd d P a ha, ih ht]

lemma hasPCP4Sol_iff_sym3 (d : ℕ) (P : List Bool) :
    HasPCP4Sol (pcp4Instance d P) ↔
      ∃ I : List ℕ, I ≠ [] ∧ (∀ i ∈ I, i < 4) ∧
        tiles3Top (d - 1) I = tiles3Bot (d - 1) (UWord P) I := by
  unfold HasPCP4Sol
  rw [pcp4Instance_length]
  constructor
  · rintro ⟨_, I, hIne, hI, heq⟩
    rw [pcp4_top_eq_binWord d P I hI, pcp4_bot_eq_binWord d P I hI] at heq
    exact ⟨I, hIne, hI, binWord_injective heq⟩
  · rintro ⟨I, hIne, hI, heq⟩
    refine ⟨rfl, I, hIne, hI, ?_⟩
    rw [pcp4_top_eq_binWord d P I hI, pcp4_bot_eq_binWord d P I hI, heq]

/-! ### Groups and Lemma 3 (unique factorization into groups) -/

/-- Deletion tile index for a tag letter (`false` -> D = 0, `true` -> C = 1). -/
def delTile (b : Bool) : ℕ := if b then 1 else 0

/-- Production tile index for a tag letter (`false` -> B = 2, `true` -> A = 3). -/
def prodTile (x : Bool) : ℕ := if x then 3 else 2

/-- Tile indices of a single group `G(v, x)`. -/
def groupTiles (v : List Bool) (x : Bool) : List ℕ :=
  v.map delTile ++ [prodTile x]

/-- Tile indices of a sequence of groups. -/
def groupsTiles (gs : List (List Bool × Bool)) : List ℕ :=
  gs.flatMap (fun g => groupTiles g.1 g.2)

/-- Decoded bottom word `T_x` of a group ending in production letter `x`. -/
def T (Q : List Bool) (x : Bool) : List Bool :=
  if x then Q else [false]

/-- Tag appendant `R_x` for letter `x`. -/
def R (P : List Bool) (x : Bool) : List Bool :=
  if x then P else [false]

/-- Decoded top word of a sequence of groups. -/
def groupsTop (gs : List (List Bool × Bool)) : List Bool :=
  gs.flatMap (fun g => g.1 ++ [g.2])

/-- Decoded bottom word of a sequence of groups. -/
def groupsBot (Q : List Bool) (gs : List (List Bool × Bool)) : List Bool :=
  gs.flatMap (fun g => T Q g.2)

lemma groupsTiles_nil : groupsTiles [] = [] := rfl

lemma groupsTiles_cons (g : List Bool × Bool) (gs : List (List Bool × Bool)) :
    groupsTiles (g :: gs) = groupTiles g.1 g.2 ++ groupsTiles gs := rfl

lemma groupsTiles_append (gs1 gs2 : List (List Bool × Bool)) :
    groupsTiles (gs1 ++ gs2) = groupsTiles gs1 ++ groupsTiles gs2 := by
  simp [groupsTiles, List.flatMap_append]

lemma groupsTop_nil : groupsTop [] = [] := rfl

lemma groupsTop_cons (g : List Bool × Bool) (gs : List (List Bool × Bool)) :
    groupsTop (g :: gs) = (g.1 ++ [g.2]) ++ groupsTop gs := rfl

lemma groupsTop_append (gs1 gs2 : List (List Bool × Bool)) :
    groupsTop (gs1 ++ gs2) = groupsTop gs1 ++ groupsTop gs2 := by
  simp [groupsTop, List.flatMap_append]

lemma groupsBot_nil (Q : List Bool) : groupsBot Q [] = [] := rfl

lemma groupsBot_cons (Q : List Bool) (g : List Bool × Bool) (gs : List (List Bool × Bool)) :
    groupsBot Q (g :: gs) = T Q g.2 ++ groupsBot Q gs := rfl

lemma groupsBot_append (Q : List Bool) (gs1 gs2 : List (List Bool × Bool)) :
    groupsBot Q (gs1 ++ gs2) = groupsBot Q gs1 ++ groupsBot Q gs2 := by
  simp [groupsBot, List.flatMap_append]

lemma groupTiles_lt_four (v : List Bool) (x : Bool) :
    ∀ i ∈ groupTiles v x, i < 4 := by
  intro i hi
  simp only [groupTiles, List.mem_append, List.mem_map, List.mem_singleton] at hi
  rcases hi with ⟨b, _, rfl⟩ | rfl
  · cases b <;> simp [delTile]
  · cases x <;> simp [prodTile]

lemma groupsTiles_lt_four (gs : List (List Bool × Bool)) :
    ∀ i ∈ groupsTiles gs, i < 4 := by
  intro i hi
  simp only [groupsTiles, List.mem_flatMap] at hi
  rcases hi with ⟨g, _, hgi⟩
  exact groupTiles_lt_four g.1 g.2 i hgi

lemma groupsTiles_ne_nil (gs : List (List Bool × Bool)) (hgs : gs ≠ []) :
    groupsTiles gs ≠ [] := by
  cases gs with
  | nil => contradiction
  | cons g rest =>
    simp [groupsTiles, groupTiles]

lemma delTiles_top (k : ℕ) (v : List Bool) :
    tiles3Top k (v.map delTile) = EWord k v := by
  induction v with
  | nil => rfl
  | cons b t ih =>
    rw [List.map_cons, tiles3Top_cons, EWord_cons, ih]
    cases b <;> simp [delTile, tile3Top]

lemma delTiles_bot (k : ℕ) (U v : List Bool) :
    tiles3Bot k U (v.map delTile) = List.replicate v.length Sym3.zero := by
  induction v with
  | nil => rfl
  | cons b t ih =>
    rw [List.map_cons, tiles3Bot_cons, ih, List.length_cons, List.replicate_succ]
    cases b <;> simp [delTile, tile3Bot]

lemma groupTiles_top (k : ℕ) (v : List Bool) (x : Bool) :
    tiles3Top k (groupTiles v x) = EWord k (v ++ [x]) := by
  rw [groupTiles, tiles3Top_append, delTiles_top, EWord_append]
  cases x <;> simp [tiles3Top, tile3Top, prodTile, EWord]

lemma groupsTiles_top (k : ℕ) (gs : List (List Bool × Bool)) :
    tiles3Top k (groupsTiles gs) = EWord k (groupsTop gs) := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    rw [groupsTiles_cons, groupsTop_cons, tiles3Top_append, EWord_append, groupTiles_top, ih]

lemma groupTiles_bot_raw (k : ℕ) (U v : List Bool) (x : Bool) :
    tiles3Bot k U (groupTiles v x) =
      List.replicate v.length Sym3.zero ++
        Sym3.a :: Sym3.z :: (if x then EWord k U else []) := by
  rw [groupTiles, tiles3Bot_append, delTiles_bot]
  cases x <;> simp [tiles3Bot, prodTile, tile3Bot]

lemma groupTiles_bot (k : ℕ) (U v : List Bool) (x : Bool) (hv : v.length = k) :
    tiles3Bot k U (groupTiles v x) = EWord k (T (false :: U) x) := by
  rw [groupTiles_bot_raw, hv]
  cases x <;> simp [T, EWord, E, List.append_assoc]

lemma groupsTiles_bot (k : ℕ) (U : List Bool) (gs : List (List Bool × Bool))
    (hgs : ∀ g ∈ gs, g.1.length = k) :
    tiles3Bot k U (groupsTiles gs) = EWord k (groupsBot (false :: U) gs) := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hg : g.1.length = k := hgs g List.mem_cons_self
    have hrest : ∀ g' ∈ rest, g'.1.length = k := fun g' h => hgs g' (List.mem_cons_of_mem g h)
    rw [groupsTiles_cons, groupsBot_cons, tiles3Bot_append, EWord_append,
      groupTiles_bot k U g.1 g.2 hg, ih hrest]

lemma replicate_zero_a_eq (m n : ℕ) (s1 s2 : List Sym3)
    (h : List.replicate m Sym3.zero ++ Sym3.a :: s1 =
         List.replicate n Sym3.zero ++ Sym3.a :: s2) :
    m = n ∧ s1 = s2 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp at h
      exact ⟨rfl, h⟩
    | succ n' =>
      simp [List.replicate_succ] at h
  | succ m' ih =>
    cases n with
    | zero =>
      simp [List.replicate_succ] at h
    | succ n' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      obtain ⟨hm, hs⟩ := ih n' h.2
      exact ⟨congrArg Nat.succ hm, hs⟩

lemma groups_lengths_eq (k : ℕ) (hk : 0 < k) (U : List Bool)
    (gs : List (List Bool × Bool)) (w : List Bool)
    (h : EWord k w = tiles3Bot k U (groupsTiles gs)) :
    ∀ g ∈ gs, g.1.length = k := by
  induction gs generalizing w with
  | nil =>
    intro g hg
    cases hg
  | cons g rest ih =>
    rcases g with ⟨v, x⟩
    have hbot : tiles3Bot k U (groupsTiles ((v, x) :: rest)) =
        List.replicate v.length Sym3.zero ++
          Sym3.a :: Sym3.z ::
            ((if x then EWord k U else []) ++ tiles3Bot k U (groupsTiles rest)) := by
      rw [groupsTiles_cons, tiles3Bot_append, groupTiles_bot_raw]
      simp [List.append_assoc]
    rw [hbot] at h
    cases w with
    | nil =>
      have hlen := congrArg List.length h
      simp [EWord] at hlen
    | cons b w' =>
      cases b with
      | true =>
        simp only [EWord_cons, E, List.singleton_append] at h
        cases hv : v.length with
        | zero =>
          rw [hv] at h
          simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h
          exact absurd h.2 (EWord_ne_z_cons k hk w' _)
        | succ v' =>
          rw [hv] at h
          simp [List.replicate_succ] at h
      | false =>
        simp only [EWord_cons, E, List.append_assoc, List.cons_append, List.nil_append] at h
        obtain ⟨hvk, htail⟩ := replicate_zero_a_eq k v.length _ _ h
        simp only [List.cons.injEq, true_and] at htail
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hmem
        · exact hvk.symm
        · cases x with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at htail
            exact ih w' htail g' hmem
          | true =>
            simp only [↓reduceIte] at htail
            obtain ⟨w'', _, hw''⟩ := EWord_cancel_init k hk U w' _ htail
            exact ih w'' hw'' g' hmem

lemma tile3Top_getLast?_ne_zero (k : ℕ) (i : ℕ) :
    (tile3Top k i).getLast? ≠ some Sym3.zero := by
  have hEfalse : (E k false).getLast? = some Sym3.z := by
    simp [E]
  have hEtrue : (E k true).getLast? = some Sym3.a := by
    simp [E]
  match i with
  | 0 => simp [tile3Top, hEfalse]
  | 1 => simp [tile3Top, hEtrue]
  | 2 => simp [tile3Top, hEfalse]
  | _ + 3 => simp [tile3Top, hEtrue]

lemma last_tile_is_prod (k : ℕ) (U : List Bool) (I : List ℕ)
    (hIne : I ≠ []) (hI : ∀ i ∈ I, i < 4)
    (heq : tiles3Top k I = tiles3Bot k U I) :
    ∃ I' last, I = I' ++ [last] ∧ (last = 2 ∨ last = 3) := by
  have hsplit : I = I.dropLast ++ [I.getLast hIne] := (List.dropLast_append_getLast hIne).symm
  set I' := I.dropLast
  set last := I.getLast hIne
  have hlast_lt : last < 4 := hI last (List.getLast_mem hIne)
  have htop_last : (tiles3Top k I).getLast? = (tile3Top k last).getLast? := by
    have hne : tile3Top k last ≠ [] := by
      match last with
      | 0 => exact E_ne_nil k false
      | 1 => exact E_ne_nil k true
      | 2 => exact E_ne_nil k false
      | _ + 3 => exact E_ne_nil k true
    rw [hsplit, tiles3Top_append]
    simp [tiles3Top, List.getLast?_append_of_ne_nil _ hne]
  have hbot_last : (tiles3Bot k U I).getLast? = (tile3Bot k U last).getLast? := by
    have hne : tile3Bot k U last ≠ [] := by
      match last with
      | 0 => simp [tile3Bot]
      | 1 => simp [tile3Bot]
      | 2 => simp [tile3Bot]
      | _ + 3 => simp [tile3Bot]
    rw [hsplit, tiles3Bot_append]
    simp [tiles3Bot, List.getLast?_append_of_ne_nil _ hne]
  have hgl : (tile3Top k last).getLast? = (tile3Bot k U last).getLast? := by
    rw [← htop_last, ← hbot_last, heq]
  have hne0 := tile3Top_getLast?_ne_zero k last
  match last with
  | 0 =>
    simp [tile3Bot] at hgl
    exact absurd hgl hne0
  | 1 =>
    simp [tile3Bot] at hgl
    exact absurd hgl hne0
  | 2 => exact ⟨I', 2, hsplit, Or.inl rfl⟩
  | 3 => exact ⟨I', 3, hsplit, Or.inr rfl⟩
  | n + 4 => omega

lemma split_into_groups_aux (I : List ℕ) :
    (∀ i ∈ I, i < 4) →
    (∃ I' last, I = I' ++ [last] ∧ (last = 2 ∨ last = 3)) →
    ∀ v : List Bool, ∃ gs : List (List Bool × Bool),
      v.map delTile ++ I = groupsTiles gs := by
  induction I with
  | nil =>
    rintro _ ⟨I', last, h, _⟩ _
    have hlen := congrArg List.length h
    simp at hlen
  | cons a t ih =>
    rintro hI ⟨I', last, hlast, h23⟩ v
    have ha : a < 4 := hI a List.mem_cons_self
    have ht : ∀ i ∈ t, i < 4 := fun i hi => hI i (List.mem_cons_of_mem a hi)
    have ht_end : t ≠ [] → ∃ t' last', t = t' ++ [last'] ∧ (last' = 2 ∨ last' = 3) := by
      intro htne
      cases I' with
      | nil =>
        simp at hlast
        exact absurd hlast.2 htne
      | cons a' I'' =>
        simp at hlast
        exact ⟨I'', last, hlast.2, h23⟩
    match a with
    | 0 =>
      have htne : t ≠ [] := by
        intro hnil
        subst hnil
        cases I' with
        | nil =>
          simp at hlast
          omega
        | cons _ _ =>
          have hlen := congrArg List.length hlast
          simp at hlen
      obtain ⟨gs, hgs⟩ := ih ht (ht_end htne) (v ++ [false])
      refine ⟨gs, ?_⟩
      simpa [delTile, List.map_append, List.append_assoc] using hgs
    | 1 =>
      have htne : t ≠ [] := by
        intro hnil
        subst hnil
        cases I' with
        | nil =>
          simp at hlast
          omega
        | cons _ _ =>
          have hlen := congrArg List.length hlast
          simp at hlen
      obtain ⟨gs, hgs⟩ := ih ht (ht_end htne) (v ++ [true])
      refine ⟨gs, ?_⟩
      simpa [delTile, List.map_append, List.append_assoc] using hgs
    | 2 =>
      by_cases htne : t = []
      · subst htne
        exact ⟨[(v, false)], by simp [groupsTiles, groupTiles, prodTile]⟩
      · obtain ⟨gs, hgs⟩ := ih ht (ht_end htne) []
        simp only [List.map_nil, List.nil_append] at hgs
        refine ⟨(v, false) :: gs, ?_⟩
        rw [groupsTiles_cons, ← hgs]
        simp [groupTiles, prodTile]
    | 3 =>
      by_cases htne : t = []
      · subst htne
        exact ⟨[(v, true)], by simp [groupsTiles, groupTiles, prodTile]⟩
      · obtain ⟨gs, hgs⟩ := ih ht (ht_end htne) []
        simp only [List.map_nil, List.nil_append] at hgs
        refine ⟨(v, true) :: gs, ?_⟩
        rw [groupsTiles_cons, ← hgs]
        simp [groupTiles, prodTile]
    | n + 4 => omega

/-- Lemma 3: every solution of the four-tile instance factors into valid groups
    whose decoded top and bottom words agree. -/
lemma pcp4_iff_groups (d : ℕ) (P : List Bool) (hd : 2 ≤ d) :
    HasPCP4Sol (pcp4Instance d P) ↔
      ∃ gs : List (List Bool × Bool), gs ≠ [] ∧
        (∀ g ∈ gs, g.1.length = d - 1) ∧
        groupsTop gs = groupsBot (QWord P) gs := by
  set k := d - 1
  have hk : 0 < k := by omega
  rw [hasPCP4Sol_iff_sym3 d P]
  constructor
  · rintro ⟨I, hIne, hI, heq⟩
    have hend := last_tile_is_prod k (UWord P) I hIne hI heq
    obtain ⟨gs, hgs_eq⟩ := split_into_groups_aux I hI hend []
    simp only [List.map_nil, List.nil_append] at hgs_eq
    have hgs_ne : gs ≠ [] := by
      intro hnil
      subst hnil
      simp [groupsTiles] at hgs_eq
      exact hIne hgs_eq
    rw [hgs_eq, groupsTiles_top] at heq
    have hlen : ∀ g ∈ gs, g.1.length = k := groups_lengths_eq k hk (UWord P) gs (groupsTop gs) heq
    rw [groupsTiles_bot k (UWord P) gs hlen] at heq
    exact ⟨gs, hgs_ne, hlen, EWord_injective k hk heq⟩
  · rintro ⟨gs, hgs_ne, hlen, heq⟩
    refine ⟨groupsTiles gs, groupsTiles_ne_nil gs hgs_ne, groupsTiles_lt_four gs, ?_⟩
    rw [groupsTiles_top, groupsTiles_bot k (UWord P) gs hlen, ← QWord, heq]

/-! ### Guard properties of `UWord P` and `QWord P` -/

lemma guarded_P_eq_U_append_false (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P) :
    P = UWord P ++ [false] := by
  obtain ⟨q, hq, hlen⟩ := hg.hlen
  have hPpos : 0 < P.length := by omega
  have hdrop_len : (P.drop (P.length - 1)).length = 1 := by simp; omega
  have hget : P[P.length - 1]? = some false := hg.hlast
  have hdrop_eq : P.drop (P.length - 1) = [false] := by
    cases h : P.drop (P.length - 1) with
    | nil => simp [h] at hdrop_len
    | cons b t =>
      have ht : t = [] := by
        have := congrArg List.length h
        simp [hdrop_len] at this
        exact this
      subst ht
      have hb : (P.drop (P.length - 1))[0]? = some b := by simp [h]
      rw [List.getElem?_drop, Nat.add_zero] at hb
      rw [hget] at hb
      cases hb
      rfl
  conv_lhs => rw [← List.take_append_drop (P.length - 1) P]
  rw [hdrop_eq, UWord]

lemma guarded_Q_append_false (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P) :
    QWord P ++ [false] = false :: P := by
  simp [QWord, ← guarded_P_eq_U_append_false d P hg]

lemma guarded_Q_length (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P) :
    (QWord P).length = P.length := by
  obtain ⟨q, hq, hlen⟩ := hg.hlen
  simp [QWord, UWord]
  omega

lemma QWord_getElem?_succ (P : List Bool) (i : ℕ) (hi : i + 1 < P.length) :
    (QWord P)[i + 1]? = P[i]? := by
  simp only [QWord, UWord, List.getElem?_cons_succ]
  rw [List.getElem?_take_of_lt (by omega)]

lemma guarded_Q_k (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P) :
    (QWord P)[d - 1]? = some true := by
  have hd := hg.hd
  obtain ⟨q, hq, hlen⟩ := hg.hlen
  have h1 : d - 1 = (d - 2) + 1 := by omega
  have h2 : (d - 2) + 1 < P.length := by
    have : 2 * (d - 1) ≤ q * (d - 1) := Nat.mul_le_mul_right (d - 1) hq
    omega
  rw [h1, QWord_getElem?_succ P (d - 2) h2]
  exact hg.hfirst

lemma guarded_Q_mult (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P)
    (j : ℕ) (hj2 : 2 ≤ j) (hjlt : j * (d - 1) < P.length) :
    (QWord P)[j * (d - 1)]? = some false := by
  have hd := hg.hd
  have hpos : 0 < j * (d - 1) := Nat.mul_pos (by omega) (by omega)
  have h1 : j * (d - 1) = (j * (d - 1) - 1) + 1 := by omega
  rw [h1, QWord_getElem?_succ P (j * (d - 1) - 1) (by omega)]
  exact hg.hrest j hj2 hjlt

lemma T_append_false (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P) (x : Bool) :
    T (QWord P) x ++ [false] = false :: R P x := by
  cases x with
  | false => rfl
  | true => exact guarded_Q_append_false d P hg

/-! ### Shared suffix-step lemma (Lemma 4 mechanics) -/

lemma init_suffix_represents (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P) :
    (((QWord P).drop d) ++ [false]).drop (d - 1) = P.drop (2 * (d - 1)) := by
  have hd := hg.hd
  obtain ⟨q, hq, hlen⟩ := hg.hlen
  have hQlen : (QWord P).length = P.length := guarded_Q_length d P hg
  have hd_le : d ≤ (QWord P).length := by
    have : 2 * (d - 1) ≤ q * (d - 1) := Nat.mul_le_mul_right (d - 1) hq
    omega
  rw [← List.drop_append_of_le_length hd_le, guarded_Q_append_false d P hg, List.drop_drop]
  have hsum : d + (d - 1) = (2 * (d - 1)) + 1 := by omega
  rw [hsum, List.drop_succ_cons]

lemma suffix_tagStep (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P)
    (S : List Bool) (m : ℕ) (hm : 2 ≤ m) (hSlen : S.length = m * (d - 1))
    (x : Bool) (hx : S[d - 1]? = some x) :
    (∃ m', 1 ≤ m' ∧ (S.drop d ++ T (QWord P) x).length = m' * (d - 1)) ∧
    tagStep d P ((S ++ [false]).drop (d - 1)) =
      some (((S.drop d ++ T (QWord P) x) ++ [false]).drop (d - 1)) := by
  set k := d - 1
  set S' := S.drop d ++ T (QWord P) x
  have hd := hg.hd
  obtain ⟨q, hq, hPlen⟩ := hg.hlen
  have hQlen : (QWord P).length = 1 + q * k := by
    rw [guarded_Q_length d P hg, hPlen]
  have h2k_le : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm
  have hd_le_S : d ≤ S.length := by omega
  have hk_lt_S : k < S.length := by omega
  constructor
  · cases x with
    | false =>
      refine ⟨m - 1, by omega, ?_⟩
      simp only [S', T, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_drop,
        List.length_singleton, hSlen]
      have hmul : (m - 1) * k + k = m * k := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    | true =>
      refine ⟨m - 1 + q, by omega, ?_⟩
      simp only [S', T, ↓reduceIte, List.length_append, List.length_drop, hSlen, hQlen]
      have hmul1 : (m - 1) * k + k = m * k := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have hmul2 : (m - 1 + q) * k = (m - 1) * k + q * k :=
        Nat.add_mul (m - 1) q k
      omega
  · set W := (S ++ [false]).drop k
    have hWlen : d ≤ W.length := by
      simp only [W, List.length_drop, List.length_append, List.length_singleton, hSlen]
      omega
    have hWnotlt : ¬ W.length < d := Nat.not_lt.mpr hWlen
    have hSdrop : S.drop k = x :: S.drop d := by
      have h1 := List.drop_eq_getElem_cons hk_lt_S
      have h2 : S[k] = x := by
        have hget : S[k]? = some S[k] := List.getElem?_eq_getElem hk_lt_S
        rw [hx] at hget
        exact Option.some.inj hget.symm
      have h3 : k + 1 = d := by omega
      rw [h2, h3] at h1
      exact h1
    have hWcons : W = x :: (S.drop d ++ [false]) := by
      simp only [W]
      rw [List.drop_append_of_le_length (by omega : k ≤ S.length), hSdrop, List.cons_append]
    have hstep : tagStep d P W = some (W.drop d ++ R P x) := by
      unfold tagStep
      simp only [hWnotlt, ↓reduceIte]
      congr 1
      rw [hWcons]
      cases x <;> rfl
    rw [hstep]
    congr 1
    have hS'f : S' ++ [false] = ((S ++ [false]).drop d) ++ R P x := by
      simp only [S', List.append_assoc]
      rw [T_append_false d P hg x]
      have hre : S.drop d ++ false :: R P x = (S.drop d ++ [false]) ++ R P x := by simp
      rw [hre, List.drop_append_of_le_length hd_le_S]
    have hdrop_len : k ≤ ((S ++ [false]).drop d).length := by
      simp only [List.length_drop, List.length_append, List.length_singleton, hSlen]
      omega
    rw [hS'f, List.drop_append_of_le_length hdrop_len, List.drop_drop]
    simp only [List.drop_drop]
    rw [Nat.add_comm]

/-! ### Forward direction: halting tag computation yields a PCP solution -/

lemma forward_sim (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P) :
    ∀ t W, tagStepN d P t (P.drop (2 * (d - 1))) = some W →
      ∃ gs : List (List Bool × Bool), ∃ S : List Bool, ∃ m : ℕ,
        gs ≠ [] ∧
        (∀ g ∈ gs, g.1.length = d - 1) ∧
        groupsBot (QWord P) gs = groupsTop gs ++ S ∧
        1 ≤ m ∧ S.length = m * (d - 1) ∧
        (S ++ [false]).drop (d - 1) = W := by
  set k := d - 1
  have hd := hg.hd
  obtain ⟨q, hq, hPlen⟩ := hg.hlen
  have hQlen : (QWord P).length = 1 + q * k := by
    rw [guarded_Q_length d P hg, hPlen]
  intro t
  induction t with
  | zero =>
    intro W hW
    simp only [tagStepN, Option.some.injEq] at hW
    subst hW
    have hk_lt_Q : k < (QWord P).length := by
      have : 2 * k ≤ q * k := Nat.mul_le_mul_right k hq
      omega
    have hQtake_d : (QWord P).take d = (QWord P).take k ++ [true] := by
      have hdk : d = k + 1 := by omega
      rw [hdk, List.take_succ_eq_append_getElem hk_lt_Q]
      have hget : (QWord P)[k]? = some (QWord P)[k] := List.getElem?_eq_getElem hk_lt_Q
      have hQk : (QWord P)[k]? = some true := guarded_Q_k d P hg
      rw [hQk] at hget
      have : (QWord P)[k] = true := Option.some.inj hget.symm
      rw [this]
    refine ⟨[((QWord P).take k, true)], (QWord P).drop d, q - 1,
      List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hgmem
      simp only [List.mem_singleton] at hgmem
      subst hgmem
      simp only [List.length_take]
      omega
    · simp only [groupsBot, groupsTop, T, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ↓reduceIte]
      rw [← hQtake_d, List.take_append_drop]
    · omega
    · simp only [List.length_drop, hQlen]
      have hmul : (q - 1) * k + k = q * k := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    · exact init_suffix_represents d P hg
  | succ t ih =>
    intro W' hW'
    simp only [tagStepN, Option.bind_eq_some_iff] at hW'
    obtain ⟨W, hW, hstep⟩ := hW'
    obtain ⟨gs, S, m, hgs_ne, hgs_len, hbot, hm1, hSlen, hrep⟩ := ih W hW
    have hWlen : d ≤ W.length := by
      by_contra hlt
      unfold tagStep at hstep
      simp [Nat.not_le.mp hlt] at hstep
    have hm2 : 2 ≤ m := by
      have hWcalc : W.length = (m * k + 1) - k := by
        rw [← hrep]
        simp [hSlen]
      by_contra hlt
      have hm_eq : m = 1 := by omega
      rw [hm_eq, one_mul] at hWcalc
      omega
    have hk_lt_S : k < S.length := by
      have : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm2
      omega
    set x := S[k]
    have hx : S[k]? = some x := List.getElem?_eq_getElem hk_lt_S
    obtain ⟨⟨m', hm'1, hS'len⟩, hstep'⟩ := suffix_tagStep d P hg S m hm2 hSlen x hx
    rw [hrep, hstep] at hstep'
    have hrep' : ((S.drop d ++ T (QWord P) x) ++ [false]).drop k = W' :=
      Option.some.inj hstep'.symm
    have hStake_d : S.take d = S.take k ++ [x] := by
      have hdk : d = k + 1 := by omega
      rw [hdk, List.take_succ_eq_append_getElem hk_lt_S]
    refine ⟨gs ++ [(S.take k, x)], S.drop d ++ T (QWord P) x, m', by simp, ?_, ?_,
      hm'1, hS'len, hrep'⟩
    · intro g hgmem
      simp only [List.mem_append, List.mem_singleton] at hgmem
      rcases hgmem with hmem | rfl
      · exact hgs_len g hmem
      · simp only [List.length_take]
        omega
    · rw [groupsBot_append, groupsTop_append, hbot]
      simp only [groupsBot_cons, groupsBot_nil, groupsTop_cons, groupsTop_nil, List.append_nil]
      rw [List.append_assoc, List.append_assoc]
      congr 1
      rw [← List.append_assoc, ← hStake_d, List.take_append_drop]

lemma tagHalts_imp_pcp4 (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P)
    (h : TagHalts d P (P.drop (2 * (d - 1)))) :
    HasPCP4Sol (pcp4Instance d P) := by
  set k := d - 1
  have hd := hg.hd
  obtain ⟨t, W', hW', hW'lt⟩ := h
  obtain ⟨gs, S, m, hgs_ne, hgs_len, hbot, hm1, hSlen, hrep⟩ := forward_sim d P hg t W' hW'
  have hm_eq : m = 1 := by
    have hW'len : W'.length = (m * k + 1) - k := by
      rw [← hrep]
      simp [hSlen, k]
    by_contra hne
    have hm2 : 2 ≤ m := by omega
    have : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm2
    omega
  have hSk : S.length = k := by
    rw [hSlen, hm_eq, one_mul]
  rw [pcp4_iff_groups d P hd]
  refine ⟨gs ++ [(S, false)], by simp, ?_, ?_⟩
  · intro g hgmem
    simp only [List.mem_append, List.mem_singleton] at hgmem
    rcases hgmem with hmem | rfl
    · exact hgs_len g hmem
    · exact hSk
  · rw [groupsTop_append, groupsBot_append, hbot]
    simp [groupsTop_cons, groupsTop_nil, groupsBot_cons, groupsBot_nil, T, List.append_assoc]

/-! ### Converse direction: a PCP solution yields halting -/

lemma groupsTop_take_succ (gs : List (List Bool × Bool)) (i : ℕ) (hi : i < gs.length) :
    groupsTop (gs.take (i + 1)) = groupsTop (gs.take i) ++ (gs[i].1 ++ [gs[i].2]) := by
  rw [List.take_succ_eq_append_getElem hi, groupsTop_append, groupsTop_cons, groupsTop_nil,
    List.append_nil]

lemma groupsBot_take_succ (Q : List Bool) (gs : List (List Bool × Bool))
    (i : ℕ) (hi : i < gs.length) :
    groupsBot Q (gs.take (i + 1)) = groupsBot Q (gs.take i) ++ T Q gs[i].2 := by
  rw [List.take_succ_eq_append_getElem hi, groupsBot_append, groupsBot_cons, groupsBot_nil,
    List.append_nil]

lemma groupsTop_take_init (gs : List (List Bool × Bool)) (i : ℕ) :
    groupsTop gs = groupsTop (gs.take i) ++ groupsTop (gs.drop i) := by
  conv_lhs => rw [← List.take_append_drop i gs]
  exact groupsTop_append (gs.take i) (gs.drop i)

lemma groupsBot_take_init (Q : List Bool) (gs : List (List Bool × Bool)) (i : ℕ) :
    groupsBot Q gs = groupsBot Q (gs.take i) ++ groupsBot Q (gs.drop i) := by
  conv_lhs => rw [← List.take_append_drop i gs]
  exact groupsBot_append Q (gs.take i) (gs.drop i)

lemma exists_crossing_nonneg (f : ℕ → ℤ) (N : ℕ) (hN : 0 ≤ f N)
    (i : ℕ) (hi : i ≤ N) (hneg : f i < 0) :
    ∃ j < N, f j < 0 ∧ 0 ≤ f (j + 1) := by
  induction hn : N - i generalizing i with
  | zero =>
    have hiN : i = N := by omega
    subst hiN
    omega
  | succ n ih =>
    have hi_lt : i < N := by omega
    by_cases hnext : 0 ≤ f (i + 1)
    · exact ⟨i, hi_lt, hneg, hnext⟩
    · exact ih (i + 1) (by omega) (by omega) (by omega)

lemma balance_dvd_k (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P)
    (gs : List (List Bool × Bool)) (hgs_len : ∀ g ∈ gs, g.1.length = d - 1) :
    ∀ i ≤ gs.length,
      ((d - 1 : ℕ) : ℤ) ∣
        ((groupsBot (QWord P) (gs.take i)).length : ℤ) -
        ((groupsTop (gs.take i)).length : ℤ) := by
  set k := d - 1
  have hd := hg.hd
  obtain ⟨q, hq, hPlen⟩ := hg.hlen
  have hQlen : (QWord P).length = 1 + q * k := by
    rw [guarded_Q_length d P hg, hPlen]
  intro i
  induction i with
  | zero =>
    intro _
    simp [groupsBot, groupsTop]
  | succ i ih =>
    intro hi
    have hi_lt : i < gs.length := by omega
    obtain ⟨c, hc⟩ := ih (by omega)
    rw [groupsTop_take_succ gs i hi_lt, groupsBot_take_succ (QWord P) gs i hi_lt]
    have hg1 : gs[i].1.length = k := hgs_len gs[i] (List.getElem_mem hi_lt)
    simp only [List.length_append, List.length_singleton, hg1]
    cases hx : gs[i].2 with
    | false =>
      refine ⟨c - 1, ?_⟩
      simp only [T, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
      push_cast
      linarith
    | true =>
      refine ⟨c + (q : ℤ) - 1, ?_⟩
      simp only [T, ↓reduceIte, hQlen]
      push_cast
      linarith

/-- Lemma 5: at every group boundary of a solution, the decoded bottom
    is at least as long as the decoded top. -/
lemma no_deficit (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P)
    (gs : List (List Bool × Bool))
    (hgs_len : ∀ g ∈ gs, g.1.length = d - 1)
    (heq : groupsTop gs = groupsBot (QWord P) gs) :
    ∀ i ≤ gs.length,
      (groupsTop (gs.take i)).length ≤ (groupsBot (QWord P) (gs.take i)).length := by
  set k := d - 1
  have hd := hg.hd
  obtain ⟨q, hq, hPlen⟩ := hg.hlen
  have hQlen : (QWord P).length = 1 + q * k := by
    rw [guarded_Q_length d P hg, hPlen]
  let f : ℕ → ℤ := fun i =>
    ((groupsBot (QWord P) (gs.take i)).length : ℤ) - ((groupsTop (gs.take i)).length : ℤ)
  have hfN : 0 ≤ f gs.length := by
    simp only [f, List.take_length, heq, sub_self, le_refl]
  intro i hi
  by_contra hlt
  have hneg : f i < 0 := by
    simp only [f]
    omega
  obtain ⟨j, hj_lt, hj_neg, hj1_nonneg⟩ := exists_crossing_nonneg f gs.length hfN i hi hneg
  have hg1 : gs[j].1.length = k := hgs_len gs[j] (List.getElem_mem hj_lt)
  set t := (groupsTop (gs.take j)).length
  set l := (groupsBot (QWord P) (gs.take j)).length
  have htop_succ := groupsTop_take_succ gs j hj_lt
  have hbot_succ := groupsBot_take_succ (QWord P) gs j hj_lt
  have hg2 : gs[j].2 = true := by
    cases hx : gs[j].2 with
    | true => rfl
    | false =>
      have hstep_f : f (j + 1) = f j - (k : ℤ) := by
        simp only [f, htop_succ, hbot_succ, hx, T, Bool.false_eq_true, ↓reduceIte,
          List.length_append, List.length_singleton, hg1]
        push_cast
        ring
      omega
  obtain ⟨c, hc⟩ := balance_dvd_k d P hg gs hgs_len j (by omega)
  have hc_neg : c < 0 := by
    have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
    have hfl : (l : ℤ) - (t : ℤ) < 0 := hj_neg
    rw [hc] at hfl
    nlinarith
  set r : ℕ := (-c).toNat
  have hr1 : 1 ≤ r := by omega
  have hr_eq : (r : ℤ) = -c := by omega
  have ht_eq : t = l + r * k := by
    have h1 : (l : ℤ) - (t : ℤ) = -(r : ℤ) * (k : ℤ) := by
      rw [hr_eq]
      linarith
    have h2 : (t : ℤ) = (l : ℤ) + (r : ℤ) * (k : ℤ) := by linarith
    exact_mod_cast h2
  have hbot1_ge : t + k + 1 ≤ l + 1 + q * k := by
    have h1 : 0 ≤ f (j + 1) := hj1_nonneg
    simp only [f, htop_succ, hbot_succ, hg2, T, ↓reduceIte, List.length_append,
      List.length_singleton, hg1, hQlen] at h1
    omega
  have hr1_le_q : r + 1 ≤ q := by
    have h1 : (r + 1) * k ≤ q * k := by
      rw [Nat.add_one_mul]
      omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega : 0 < k)
  have hpos_top : (groupsTop gs)[t + k]? = some true := by
    rw [groupsTop_take_init gs (j + 1)]
    have hlt_top : t + k < (groupsTop (gs.take (j + 1))).length := by
      simp [htop_succ, hg1, t]
    rw [List.getElem?_append_left hlt_top, htop_succ]
    rw [List.getElem?_append_right (by omega : (groupsTop (gs.take j)).length ≤ t + k)]
    have hsub : t + k - t = k := by omega
    simp only [t] at hsub ⊢
    rw [hsub, List.getElem?_append_right (by omega : gs[j].1.length ≤ k)]
    simp [hg1, hg2]
  have hpos_bot : (groupsBot (QWord P) gs)[t + k]? = some false := by
    rw [groupsBot_take_init (QWord P) gs (j + 1)]
    have hlt_bot : t + k < (groupsBot (QWord P) (gs.take (j + 1))).length := by
      simp only [hbot_succ, hg2, T, ↓reduceIte, List.length_append, hQlen]
      omega
    rw [List.getElem?_append_left hlt_bot, hbot_succ]
    rw [List.getElem?_append_right (by omega : (groupsBot (QWord P) (gs.take j)).length ≤ t + k)]
    have hsub : t + k - l = (r + 1) * k := by
      rw [ht_eq, Nat.add_one_mul]
      omega
    simp only [l] at hsub ⊢
    rw [hsub, hg2]
    simp only [T, ↓reduceIte]
    have hmul_lt : (r + 1) * k < P.length := by
      have h1 : (r + 1) * k ≤ q * k := Nat.mul_le_mul_right k hr1_le_q
      have hPlen' : P.length = 1 + q * k := hPlen
      omega
    exact guarded_Q_mult d P hg (r + 1) (by omega) hmul_lt
  rw [heq] at hpos_top
  rw [hpos_top] at hpos_bot
  cases hpos_bot

lemma init_segments_drop_append {α : Type*} (W u v : List α)
    (hu : ∃ r1, W = u ++ r1) (hv : ∃ r2, W = v ++ r2) (hlen : u.length ≤ v.length) :
    v = u ++ v.drop u.length := by
  obtain ⟨r1, hW1⟩ := hu
  obtain ⟨r2, hW2⟩ := hv
  have htake : v.take u.length = u := by
    have h1 : W.take u.length = u := by
      rw [hW1, List.take_left]
    have h2 : W.take u.length = v.take u.length := by
      rw [hW2, List.take_append_of_le_length hlen]
    rw [← h2, h1]
  conv_lhs => rw [← List.take_append_drop u.length v]
  rw [htake]

lemma converse_walk (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P)
    (gs : List (List Bool × Bool))
    (hgs_len : ∀ g ∈ gs, g.1.length = d - 1)
    (heq : groupsTop gs = groupsBot (QWord P) gs)
    (hnodef : ∀ i ≤ gs.length,
      (groupsTop (gs.take i)).length ≤ (groupsBot (QWord P) (gs.take i)).length) :
    ∀ n i t, gs.length - i = n → i ≤ gs.length →
      (∃ m, 1 ≤ m ∧
        ((groupsBot (QWord P) (gs.take i)).drop (groupsTop (gs.take i)).length).length =
          m * (d - 1)) →
      tagStepN d P t (P.drop (2 * (d - 1))) =
        some ((((groupsBot (QWord P) (gs.take i)).drop
          (groupsTop (gs.take i)).length) ++ [false]).drop (d - 1)) →
      TagHalts d P (P.drop (2 * (d - 1))) := by
  set k := d - 1
  have hd := hg.hd
  intro n
  induction n with
  | zero =>
    intro i t hni hi ⟨m, hm1, hSlen⟩ _
    have hi_eq : i = gs.length := by omega
    subst hi_eq
    simp only [List.take_length, heq, List.drop_length, List.length_nil] at hSlen
    have : 0 < m * k := Nat.mul_pos (by omega) (by omega)
    omega
  | succ n ih =>
    intro i t hni hi ⟨m, hm1, hSlen⟩ hstepN
    set S := (groupsBot (QWord P) (gs.take i)).drop (groupsTop (gs.take i)).length
    by_cases hm1_eq : m = 1
    · refine ⟨t, (S ++ [false]).drop k, hstepN, ?_⟩
      simp only [List.length_drop, List.length_append, List.length_singleton, hSlen, hm1_eq,
        one_mul]
      omega
    · have hm2 : 2 ≤ m := by omega
      have hi_lt : i < gs.length := by omega
      have hbot_i : groupsBot (QWord P) (gs.take i) = groupsTop (gs.take i) ++ S :=
        init_segments_drop_append (groupsTop gs) (groupsTop (gs.take i))
          (groupsBot (QWord P) (gs.take i))
          ⟨groupsTop (gs.drop i), groupsTop_take_init gs i⟩
          ⟨groupsBot (QWord P) (gs.drop i), by rw [heq]; exact groupsBot_take_init (QWord P) gs i⟩
          (hnodef i hi)
      set Snext := (groupsBot (QWord P) (gs.take (i + 1))).drop
        (groupsTop (gs.take (i + 1))).length
      have hbot_i1 : groupsBot (QWord P) (gs.take (i + 1)) =
          groupsTop (gs.take (i + 1)) ++ Snext :=
        init_segments_drop_append (groupsTop gs)
          (groupsTop (gs.take (i + 1))) (groupsBot (QWord P) (gs.take (i + 1)))
          ⟨groupsTop (gs.drop (i + 1)), groupsTop_take_init gs (i + 1)⟩
          ⟨groupsBot (QWord P) (gs.drop (i + 1)),
            by rw [heq]; exact groupsBot_take_init (QWord P) gs (i + 1)⟩
          (hnodef (i + 1) (by omega))
      rw [groupsTop_take_succ gs i hi_lt, groupsBot_take_succ (QWord P) gs i hi_lt, hbot_i,
        List.append_assoc, List.append_assoc] at hbot_i1
      have hcancel : S ++ T (QWord P) gs[i].2 = (gs[i].1 ++ [gs[i].2]) ++ Snext :=
        List.append_cancel_left hbot_i1
      have hg1 : gs[i].1.length = k := hgs_len gs[i] (List.getElem_mem hi_lt)
      have hd_le_S : d ≤ S.length := by
        have : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm2
        omega
      have hsplit : S.take d ++ (S.drop d ++ T (QWord P) gs[i].2) =
          (gs[i].1 ++ [gs[i].2]) ++ Snext := by
        rw [← List.append_assoc, List.take_append_drop, hcancel]
      have hlen_eq : (S.take d).length = (gs[i].1 ++ [gs[i].2]).length := by
        simp only [List.length_take, List.length_append, List.length_singleton, hg1]
        omega
      obtain ⟨htake_eq, hSnext_eq⟩ := List.append_inj hsplit hlen_eq
      have hx : S[k]? = some gs[i].2 := by
        have h1 : (S.take d)[k]? = S[k]? := List.getElem?_take_of_lt (by omega)
        rw [← h1, htake_eq, List.getElem?_append_right (by omega : gs[i].1.length ≤ k)]
        simp [hg1]
      obtain ⟨hm', hstep⟩ := suffix_tagStep d P hg S m hm2 hSlen gs[i].2 hx
      rw [hSnext_eq] at hm' hstep
      have hstepN' : tagStepN d P (t + 1) (P.drop (2 * k)) =
          some ((Snext ++ [false]).drop k) := by
        simp only [tagStepN, hstepN, Option.bind_some]
        exact hstep
      exact ih (i + 1) (t + 1) (by omega) (by omega) hm' hstepN'

lemma pcp4_imp_tagHalts (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P)
    (h : HasPCP4Sol (pcp4Instance d P)) :
    TagHalts d P (P.drop (2 * (d - 1))) := by
  set k := d - 1
  have hd := hg.hd
  obtain ⟨q, hq, hPlen⟩ := hg.hlen
  have hQlen : (QWord P).length = 1 + q * k := by
    rw [guarded_Q_length d P hg, hPlen]
  rw [pcp4_iff_groups d P hd] at h
  obtain ⟨gs, hgs_ne, hgs_len, heq⟩ := h
  have hnodef := no_deficit d P hg gs hgs_len heq
  have h1_le : 1 ≤ gs.length := List.length_pos_of_ne_nil hgs_ne
  have h0_lt : 0 < gs.length := h1_le
  have hg0_len : gs[0].1.length = k := hgs_len gs[0] (List.getElem_mem h0_lt)
  have hg0_true : gs[0].2 = true := by
    have h1 := hnodef 1 h1_le
    rw [groupsTop_take_succ gs 0 h0_lt, groupsBot_take_succ (QWord P) gs 0 h0_lt] at h1
    cases hx : gs[0].2 with
    | true => rfl
    | false =>
      simp only [List.take_zero, groupsTop, groupsBot, List.flatMap_nil, List.nil_append,
        hx, T, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton,
        hg0_len] at h1
      omega
  have htop1_len : (groupsTop (gs.take 1)).length = d := by
    rw [groupsTop_take_succ gs 0 h0_lt]
    simp only [List.take_zero, groupsTop, List.flatMap_nil, List.nil_append,
      List.length_append, List.length_singleton, hg0_len]
    omega
  have hbot1 : groupsBot (QWord P) (gs.take 1) = QWord P := by
    rw [groupsBot_take_succ (QWord P) gs 0 h0_lt]
    simp [groupsBot, hg0_true, T]
  have hS1 : (groupsBot (QWord P) (gs.take 1)).drop (groupsTop (gs.take 1)).length =
      (QWord P).drop d := by
    rw [hbot1, htop1_len]
  have hS1_len : ∃ m, 1 ≤ m ∧
      ((groupsBot (QWord P) (gs.take 1)).drop (groupsTop (gs.take 1)).length).length = m * k := by
    rw [hS1]
    refine ⟨q - 1, by omega, ?_⟩
    simp only [List.length_drop, hQlen]
    have hmul : (q - 1) * k + k = q * k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hstep0 : tagStepN d P 0 (P.drop (2 * k)) =
      some ((((groupsBot (QWord P) (gs.take 1)).drop
        (groupsTop (gs.take 1)).length) ++ [false]).drop k) := by
    rw [hS1, init_suffix_represents d P hg]
    rfl
  exact converse_walk d P hg gs hgs_len heq hnodef (gs.length - 1) 1 0 rfl h1_le hS1_len hstep0

/-- Main bridge theorem (Halava-Salo Proposition 5):
    the 4-pair binary PCP instance has a solution if and only if the guarded
    binary tag computation halts from `P.drop (2 * (d - 1))`. -/
theorem pcp4Instance_iff (d : ℕ) (P : List Bool) (hg : GuardedTagProp d P) :
    HasPCP4Sol (pcp4Instance d P) ↔ TagHalts d P (P.drop (2 * (d - 1))) :=
  ⟨pcp4_imp_tagHalts d P hg, tagHalts_imp_pcp4 d P hg⟩

end PCP4Refute.Part3
