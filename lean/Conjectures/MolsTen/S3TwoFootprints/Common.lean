import Mathlib

namespace Conjectures.MolsTen.S3TwoFootprints

abbrev Label := Fin 10
abbrev Axis := Fin 3
abbrev Point := Label × Label
abbrev Levels := Axis → Point → Label

def IsArray (L : Levels) : Prop :=
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

def z3Val (x : Fin 9) : Axis → Label :=
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

def anchor : Fin 9 → Point :=
  ![(0,0), (1,1), (2,2), (2,3), (3,0), (4,4), (5,5), (2,6), (6,0)]

def p0 : List Point :=
  [(0,1), (0,8), (1,4), (1,6), (3,3), (3,9), (4,1), (4,5), (5,8), (5,9), (6,5), (6,7),
   (7,2), (7,3), (7,9), (8,2), (8,4), (8,7), (9,6), (9,7), (9,8)]

def p1 : List Point :=
  [(0,7), (0,9), (1,7), (1,8), (3,7), (3,8), (4,2), (4,8), (5,3), (5,6), (6,4), (6,9),
   (7,1), (7,4), (7,6), (8,3), (8,5), (8,9), (9,1), (9,2), (9,5)]

def old2 : List Point :=
  [(0,4), (0,6), (1,3), (1,9), (3,2), (3,5), (4,7), (4,9), (5,2), (5,7), (6,1), (6,8),
   (7,5), (7,7), (7,8), (8,1), (8,6), (8,8), (9,3), (9,4), (9,9)]

def Foot (L : Levels) (a : Axis) (footprint : List Point) : Prop :=
  ∀ p : Point, ((∀ x : Fin 9, p ≠ anchor x) ∧ (L a p).val < 3) ↔ p ∈ footprint

def ValidArray (L : Levels) : Prop :=
  IsArray L ∧
  (∀ x : Fin 9, ∀ a : Axis, L a (anchor x) = z3Val x a) ∧
  Foot L 0 p0 ∧ Foot L 1 p1 ∧ ¬ Foot L 2 old2

-- Cell indexing 0..99
def cellIdx (p : Point) : Nat := p.1.val * 10 + p.2.val

lemma cellIdx_lt (p : Point) : cellIdx p < 100 := by
  unfold cellIdx; omega

lemma cellIdx_inj {p q : Point} (h : cellIdx p = cellIdx q) : p = q := by
  unfold cellIdx at h
  have h1 : p.1.val = q.1.val := by omega
  have h2 : p.2.val = q.2.val := by omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

def pointOf (i : Nat) (hi : i < 100) : Point :=
  (⟨i / 10, by omega⟩, ⟨i % 10, by omega⟩)

lemma cellIdx_pointOf (i : Nat) (hi : i < 100) : cellIdx (pointOf i hi) = i := by
  unfold cellIdx pointOf; dsimp; omega

-- Fast bit helpers
def bitOf (i : Nat) : Nat := 2 ^ i

lemma nbeq_eq_true (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  (Nat.beq_eq_true_eq a b).to_iff

lemma nbeq_eq_false (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp [(nbeq_eq_true a b).not.mp (by rw [h]; decide)]
  · simp [(nbeq_eq_true a b).mp h]

lemma testBit_nland (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_land a b i

lemma testBit_nlor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_lor a b i

lemma land_bitOf_eq_zero_iff (m i : Nat) :
    Nat.beq (Nat.land m (bitOf i)) 0 = !m.testBit i := by
  unfold bitOf
  cases h : m.testBit i
  · simp only [Bool.not_false]
    rw [nbeq_eq_true]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_nland, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : i = j
    · subst hj; simp [h]
    · simp [hj]
  · simp only [Bool.not_true]
    rw [nbeq_eq_false]
    intro heq
    have := congrArg (fun n => n.testBit i) heq
    rw [testBit_nland, Nat.testBit_two_pow, Nat.zero_testBit] at this
    simp [h] at this

lemma land_eq_zero_iff (a b : Nat) :
    Nat.beq (Nat.land a b) 0 = true ↔ ∀ i, a.testBit i = true → b.testBit i = false := by
  rw [nbeq_eq_true]
  constructor
  · intro h i ha
    have := congrArg (fun n => n.testBit i) h
    rw [testBit_nland, Nat.zero_testBit, ha, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_nland, Nat.zero_testBit]
    cases ha : a.testBit i
    · rfl
    · simp [h i ha]

def ov1 (t u : Nat) : Bool :=
  let x := Nat.land t u
  match Nat.beq x 0 with
  | true => false
  | false => Nat.beq (Nat.land x (Nat.sub x 1)) 0

lemma ov1_of_unique_bit {t u : Nat} {k : Nat}
    (hk : t.testBit k = true ∧ u.testBit k = true)
    (huniq : ∀ i, t.testBit i = true → u.testBit i = true → i = k) :
    ov1 t u = true := by
  have hx : Nat.land t u = 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_nland, Nat.testBit_two_pow]
    by_cases hik : k = i
    · subst hik; simp [hk.1, hk.2]
    · simp only [hik, decide_false]
      cases ht : t.testBit i
      · rfl
      · cases hu : u.testBit i
        · rfl
        · exact False.elim (hik (huniq i ht hu).symm)
  unfold ov1
  dsimp only
  rw [hx]
  have hne : Nat.beq (2 ^ k) 0 = false :=
    (nbeq_eq_false (2 ^ k) 0).mpr (Nat.ne_of_gt (Nat.two_pow_pos k))
  rw [hne]
  dsimp only
  rw [nbeq_eq_true]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_nland, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hik : k = i
  · subst hik
    simp only [decide_true, Bool.true_and]
    exact Nat.testBit_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
  · simp [hik]

-- Mask of a list of points
def listMask : List Point → Nat
  | [] => 0
  | p :: ps => Nat.lor (bitOf (cellIdx p)) (listMask ps)

lemma testBit_listMask (ps : List Point) (i : Nat) :
    (listMask ps).testBit i = true ↔ ∃ p ∈ ps, cellIdx p = i := by
  induction ps with
  | nil => simp [listMask]
  | cons p ps ih =>
    simp only [listMask, testBit_nlor, Bool.or_eq_true, bitOf, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, hi⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, hi⟩
    · rintro ⟨q, rfl | hq, hi⟩
      · exact Or.inl hi
      · exact Or.inr ⟨q, hq, hi⟩

-- Transversal mask for (L, a, k)
noncomputable def colOf (L : Levels) (hL : IsArray L) (a : Axis) (k : Label) (r : Label) : Label :=
  (Classical.choose ((hL.1 a).2 (r, k))).2

lemma colOf_spec (L : Levels) (hL : IsArray L) (a : Axis) (k r : Label) :
    L a (r, colOf L hL a k r) = k := by
  unfold colOf
  have h := Classical.choose_spec ((hL.1 a).2 (r, k))
  have h1 : (Classical.choose ((hL.1 a).2 (r, k))).1 = r := congrArg Prod.fst h
  have h2 : L a (Classical.choose ((hL.1 a).2 (r, k))) = k := congrArg Prod.snd h
  have hp : (r, (Classical.choose ((hL.1 a).2 (r, k))).2) = Classical.choose ((hL.1 a).2 (r, k)) :=
    Prod.ext h1.symm rfl
  rw [hp]
  exact h2

lemma eq_colOf_iff (L : Levels) (hL : IsArray L) (a : Axis) (k r c : Label) :
    c = colOf L hL a k r ↔ L a (r, c) = k := by
  constructor
  · rintro rfl; exact colOf_spec L hL a k r
  · intro h
    have hinj := (hL.1 a).1
    have hp : ((r, c).1, L a (r, c)) = ((r, colOf L hL a k r).1, L a (r, colOf L hL a k r)) :=
      Prod.ext rfl (h.trans (colOf_spec L hL a k r).symm)
    exact congrArg Prod.snd (hinj hp)

lemma colOf_inj (L : Levels) (hL : IsArray L) (a : Axis) (k : Label) :
    Function.Injective (colOf L hL a k) := by
  intro r1 r2 h
  have h1 := colOf_spec L hL a k r1
  have h2 := colOf_spec L hL a k r2
  have hinj := (hL.2.1 a).1
  have hp : ((r1, colOf L hL a k r1).2, L a (r1, colOf L hL a k r1)) =
            ((r2, colOf L hL a k r2).2, L a (r2, colOf L hL a k r2)) :=
    Prod.ext h (h1.trans h2.symm)
  exact congrArg Prod.fst (hinj hp)

noncomputable def transMask (L : Levels) (hL : IsArray L) (a : Axis) (k : Label) : Nat :=
  listMask ((List.finRange 10).map (fun r => (r, colOf L hL a k r)))

lemma testBit_transMask (L : Levels) (hL : IsArray L) (a : Axis) (k : Label) (i : Nat) :
    (transMask L hL a k).testBit i = true ↔ ∃ p : Point, cellIdx p = i ∧ L a p = k := by
  unfold transMask
  rw [testBit_listMask]
  constructor
  · rintro ⟨p, hp, hi⟩
    rw [List.mem_map] at hp
    obtain ⟨r, _, rfl⟩ := hp
    exact ⟨(r, colOf L hL a k r), hi, colOf_spec L hL a k r⟩
  · rintro ⟨⟨r, c⟩, hi, hLrc⟩
    have hc : c = colOf L hL a k r := (eq_colOf_iff L hL a k r c).mpr hLrc
    subst hc
    exact ⟨(r, colOf L hL a k r), List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, hi⟩

lemma transMask_disj (L : Levels) (hL : IsArray L) (a : Axis) {k1 k2 : Label} (hne : k1 ≠ k2) :
    Nat.beq (Nat.land (transMask L hL a k1) (transMask L hL a k2)) 0 = true := by
  rw [land_eq_zero_iff]
  intro i h1
  cases h2 : (transMask L hL a k2).testBit i
  · rfl
  · rw [testBit_transMask] at h1 h2
    obtain ⟨p1, hp1, hk1⟩ := h1
    obtain ⟨p2, hp2, hk2⟩ := h2
    have hp : p1 = p2 := cellIdx_inj (hp1.trans hp2.symm)
    subst hp
    exact False.elim (hne (hk1.symm.trans hk2))

lemma transMask_ov1 (L : Levels) (hL : IsArray L) {a e : Axis} (hae : a ≠ e) (k1 k2 : Label) :
    ov1 (transMask L hL a k1) (transMask L hL e k2) = true := by
  obtain ⟨p, hp⟩ := (hL.2.2 a e hae).2 (k1, k2)
  have hpa : L a p = k1 := congrArg Prod.fst hp
  have hpe : L e p = k2 := congrArg Prod.snd hp
  apply ov1_of_unique_bit (k := cellIdx p)
  · exact ⟨(testBit_transMask L hL a k1 (cellIdx p)).mpr ⟨p, rfl, hpa⟩,
           (testBit_transMask L hL e k2 (cellIdx p)).mpr ⟨p, rfl, hpe⟩⟩
  · intro i h1 h2
    rw [testBit_transMask] at h1 h2
    obtain ⟨q1, hq1, ha1⟩ := h1
    obtain ⟨q2, hq2, he2⟩ := h2
    have hq : q1 = q2 := cellIdx_inj (hq1.trans hq2.symm)
    subst hq
    have hpq : q1 = p := (hL.2.2 a e hae).1 (Prod.ext (ha1.trans hpa.symm) (he2.trans hpe.symm))
    subst hpq
    exact hq1.symm

-- Fast tag-first transversal verifier (generic, proved complete once!)
def tagCells (forb m : Nat) : List (Nat × Nat) :=
  (List.range 10).flatMap fun r =>
    (List.range 10).filterMap fun c =>
      let b := bitOf (Nat.add (Nat.mul r 10) c)
      match Nat.beq (Nat.land forb b) 0 with
      | false => none
      | true =>
        match Nat.beq (Nat.land m b) 0 with
        | true => none
        | false => some (Nat.lor (bitOf r) (bitOf (Nat.add 10 c)), b)

def farRowCells (forb allTags r : Nat) : List (Nat × Nat) :=
  (List.range 10).filterMap fun c =>
    let b := bitOf (Nat.add (Nat.mul r 10) c)
    match Nat.beq (Nat.land forb b) 0 with
    | false => none
    | true =>
      match Nat.beq (Nat.land allTags b) 0 with
      | false => none
      | true => some (bitOf (Nat.add 10 c), b)

def cFarOpts (go : Nat → Nat → List Nat → Option (List Nat)) (rc cur : Nat) :
    List (Nat × Nat) → List Nat → Option (List Nat)
  | [], rem => some rem
  | (cb, b) :: os, rem =>
    match Nat.beq (Nat.land rc cb) 0 with
    | false => cFarOpts go rc cur os rem
    | true =>
      match go (Nat.lor rc cb) (Nat.lor cur b) rem with
      | none => none
      | some rem' => cFarOpts go rc cur os rem'

def cFarRows : List (Nat × List (Nat × Nat)) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, cur, rem =>
    match rem with
    | x :: xs =>
      match Nat.beq cur x with
      | true => some xs
      | false => none
    | [] => none
  | (rb, opts) :: rest, rc, cur, rem =>
    match Nat.beq (Nat.land rc rb) 0 with
    | false => cFarRows rest rc cur rem
    | true => cFarOpts (cFarRows rest) rc cur opts rem

def cTagOpts (go : Nat → Nat → List Nat → Option (List Nat)) (rc cur : Nat) :
    List (Nat × Nat) → List Nat → Option (List Nat)
  | [], rem => some rem
  | (rcb, b) :: os, rem =>
    match Nat.beq (Nat.land rc rcb) 0 with
    | false => cTagOpts go rc cur os rem
    | true =>
      match go (Nat.lor rc rcb) (Nat.lor cur b) rem with
      | none => none
      | some rem' => cTagOpts go rc cur os rem'

def cTags (farRows : List (Nat × List (Nat × Nat))) :
    List (List (Nat × Nat)) → Nat → Nat → List Nat → Option (List Nat)
  | [], rc, cur, rem => cFarRows farRows rc cur rem
  | opts :: rest, rc, cur, rem => cTagOpts (cTags farRows rest) rc cur opts rem

def checkTagFirst (forb m0 m1 m2 m3 m4 m5 : Nat) (ts : List Nat) : Bool :=
  let allTags := Nat.lor m0 (Nat.lor m1 (Nat.lor m2 (Nat.lor m3 (Nat.lor m4 m5))))
  let tLists := [tagCells forb m0, tagCells forb m1, tagCells forb m2,
                 tagCells forb m3, tagCells forb m4, tagCells forb m5]
  let fRows := (List.range 10).map fun r => (bitOf r, farRowCells forb allTags r)
  match cTags fRows tLists 0 0 ts with
  | some _ => true
  | none => false

lemma cFarOpts_sub {go : Nat → Nat → List Nat → Option (List Nat)}
    (hgo : ∀ rc cur rem rem', go rc cur rem = some rem' → ∀ u ∈ rem', u ∈ rem)
    (rc cur : Nat) (os : List (Nat × Nat)) :
    ∀ rem rem', cFarOpts go rc cur os rem = some rem' → ∀ u ∈ rem', u ∈ rem := by
  induction os with
  | nil =>
    intro rem rem' h
    simp only [cFarOpts, Option.some.injEq] at h
    subst h; exact fun _ hu => hu
  | cons p os ih =>
    rcases p with ⟨cb, b⟩
    intro rem rem' h
    unfold cFarOpts at h
    cases hland : Nat.beq (Nat.land rc cb) 0
    · rw [hland] at h; exact ih rem rem' h
    · rw [hland] at h
      cases hcall : go (Nat.lor rc cb) (Nat.lor cur b) rem with
      | none => rw [hcall] at h; cases h
      | some rem1 =>
        rw [hcall] at h
        intro u hu
        exact hgo _ _ rem rem1 hcall u (ih rem1 rem' h u hu)

lemma cFarRows_sub (rows : List (Nat × List (Nat × Nat))) :
    ∀ rc cur rem rem', cFarRows rows rc cur rem = some rem' → ∀ u ∈ rem', u ∈ rem := by
  induction rows with
  | nil =>
    intro rc cur rem rem' h
    unfold cFarRows at h
    cases rem with
    | nil => cases h
    | cons x xs =>
      dsimp only at h
      cases hbeq : Nat.beq cur x
      · rw [hbeq] at h; cases h
      · rw [hbeq] at h
        simp only [Option.some.injEq] at h
        subst h
        exact fun u hu => List.mem_cons_of_mem x hu
  | cons p rest ih =>
    rcases p with ⟨rb, opts⟩
    intro rc cur rem rem' h
    unfold cFarRows at h
    cases hland : Nat.beq (Nat.land rc rb) 0
    · rw [hland] at h; exact ih rc cur rem rem' h
    · rw [hland] at h; exact cFarOpts_sub ih rc cur opts rem rem' h

lemma cTagOpts_sub {go : Nat → Nat → List Nat → Option (List Nat)}
    (hgo : ∀ rc cur rem rem', go rc cur rem = some rem' → ∀ u ∈ rem', u ∈ rem)
    (rc cur : Nat) (os : List (Nat × Nat)) :
    ∀ rem rem', cTagOpts go rc cur os rem = some rem' → ∀ u ∈ rem', u ∈ rem := by
  induction os with
  | nil =>
    intro rem rem' h
    simp only [cTagOpts, Option.some.injEq] at h
    subst h; exact fun _ hu => hu
  | cons p os ih =>
    rcases p with ⟨rcb, b⟩
    intro rem rem' h
    unfold cTagOpts at h
    cases hland : Nat.beq (Nat.land rc rcb) 0
    · rw [hland] at h; exact ih rem rem' h
    · rw [hland] at h
      cases hcall : go (Nat.lor rc rcb) (Nat.lor cur b) rem with
      | none => rw [hcall] at h; cases h
      | some rem1 =>
        rw [hcall] at h
        intro u hu
        exact hgo _ _ rem rem1 hcall u (ih rem1 rem' h u hu)

lemma cTags_sub (farRows : List (Nat × List (Nat × Nat))) (tLists : List (List (Nat × Nat))) :
    ∀ rc cur rem rem', cTags farRows tLists rc cur rem = some rem' → ∀ u ∈ rem', u ∈ rem := by
  induction tLists with
  | nil => intro rc cur rem rem' h; exact cFarRows_sub farRows rc cur rem rem' h
  | cons opts rest ih =>
    intro rc cur rem rem' h
    unfold cTags at h
    exact cTagOpts_sub ih rc cur opts rem rem' h

lemma cFarOpts_hit {go : Nat → Nat → List Nat → Option (List Nat)}
    (hgo : ∀ rc cur rem rem', go rc cur rem = some rem' → ∀ u ∈ rem', u ∈ rem)
    (rc cur : Nat) (os : List (Nat × Nat)) (cb b : Nat)
    (hmem : (cb, b) ∈ os) (hdisj : Nat.beq (Nat.land rc cb) 0 = true) :
    ∀ rem rem', cFarOpts go rc cur os rem = some rem' →
      ∃ rem1 rem2, (∀ u ∈ rem1, u ∈ rem) ∧ go (Nat.lor rc cb) (Nat.lor cur b) rem1 = some rem2 := by
  induction os with
  | nil => cases hmem
  | cons p os ih =>
    rcases p with ⟨cb0, b0⟩
    intro rem rem' h
    unfold cFarOpts at h
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hcb hb
      subst hcb; subst hb
      rw [hdisj] at h
      cases hcall : go (Nat.lor rc cb) (Nat.lor cur b) rem with
      | none => rw [hcall] at h; cases h
      | some rem2 => exact ⟨rem, rem2, fun _ hu => hu, hcall⟩
    · cases hland : Nat.beq (Nat.land rc cb0) 0
      · rw [hland] at h; exact ih htail rem rem' h
      · rw [hland] at h
        cases hcall : go (Nat.lor rc cb0) (Nat.lor cur b0) rem with
        | none => rw [hcall] at h; cases h
        | some remNext =>
          rw [hcall] at h
          obtain ⟨rem1, rem2, hsub, hres⟩ := ih htail remNext rem' h
          exact ⟨rem1, rem2, fun u hu => hgo _ _ rem remNext hcall u (hsub u hu), hres⟩

lemma cTagOpts_hit {go : Nat → Nat → List Nat → Option (List Nat)}
    (hgo : ∀ rc cur rem rem', go rc cur rem = some rem' → ∀ u ∈ rem', u ∈ rem)
    (rc cur : Nat) (os : List (Nat × Nat)) (rcb b : Nat)
    (hmem : (rcb, b) ∈ os) (hdisj : Nat.beq (Nat.land rc rcb) 0 = true) :
    ∀ rem rem', cTagOpts go rc cur os rem = some rem' →
      ∃ rem1 rem2, (∀ u ∈ rem1, u ∈ rem) ∧ go (Nat.lor rc rcb) (Nat.lor cur b) rem1 = some rem2 := by
  induction os with
  | nil => cases hmem
  | cons p os ih =>
    rcases p with ⟨rcb0, b0⟩
    intro rem rem' h
    unfold cTagOpts at h
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hrcb hb
      subst hrcb; subst hb
      rw [hdisj] at h
      cases hcall : go (Nat.lor rc rcb) (Nat.lor cur b) rem with
      | none => rw [hcall] at h; cases h
      | some rem2 => exact ⟨rem, rem2, fun _ hu => hu, hcall⟩
    · cases hland : Nat.beq (Nat.land rc rcb0) 0
      · rw [hland] at h; exact ih htail rem rem' h
      · rw [hland] at h
        cases hcall : go (Nat.lor rc rcb0) (Nat.lor cur b0) rem with
        | none => rw [hcall] at h; cases h
        | some remNext =>
          rw [hcall] at h
          obtain ⟨rem1, rem2, hsub, hres⟩ := ih htail remNext rem' h
          exact ⟨rem1, rem2, fun u hu => hgo _ _ rem remNext hcall u (hsub u hu), hres⟩

lemma mem_tagCells {forb m r c : Nat}
    (hr : r < 10) (hc : c < 10)
    (hforb : forb.testBit (r * 10 + c) = false)
    (hm : m.testBit (r * 10 + c) = true) :
    (Nat.lor (bitOf r) (bitOf (10 + c)), bitOf (r * 10 + c)) ∈ tagCells forb m := by
  unfold tagCells
  rw [List.mem_flatMap]
  refine ⟨r, List.mem_range.mpr hr, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨c, List.mem_range.mpr hc, ?_⟩
  change (match Nat.beq (Nat.land forb (bitOf (r * 10 + c))) 0 with
    | false => none
    | true =>
      match Nat.beq (Nat.land m (bitOf (r * 10 + c))) 0 with
      | true => none
      | false => some (Nat.lor (bitOf r) (bitOf (10 + c)), bitOf (r * 10 + c))) = _
  rw [land_bitOf_eq_zero_iff, land_bitOf_eq_zero_iff, hforb, hm]
  rfl

lemma mem_farRowCells {forb allTags r c : Nat}
    (hc : c < 10)
    (hforb : forb.testBit (r * 10 + c) = false)
    (htags : allTags.testBit (r * 10 + c) = false) :
    (bitOf (10 + c), bitOf (r * 10 + c)) ∈ farRowCells forb allTags r := by
  unfold farRowCells
  rw [List.mem_filterMap]
  refine ⟨c, List.mem_range.mpr hc, ?_⟩
  change (match Nat.beq (Nat.land forb (bitOf (r * 10 + c))) 0 with
    | false => none
    | true =>
      match Nat.beq (Nat.land allTags (bitOf (r * 10 + c))) 0 with
      | false => none
      | true => some (bitOf (10 + c), bitOf (r * 10 + c))) = _
  rw [land_bitOf_eq_zero_iff, land_bitOf_eq_zero_iff, hforb, htags]
  rfl

lemma mem_of_cFarRows (forb allTags : Nat) (col : Nat → Nat) :
    ∀ (rs : List Nat) (rc cur : Nat) (rem rem' : List Nat),
      cFarRows (rs.map fun r => (bitOf r, farRowCells forb allTags r)) rc cur rem = some rem' →
      (∀ r ∈ rs, r < 10) →
      (∀ r ∈ rs, rc.testBit r = false → (bitOf (10 + col r), bitOf (r * 10 + col r)) ∈ farRowCells forb allTags r) →
      (∀ r ∈ rs, rc.testBit r = false → rc.testBit (10 + col r) = false) →
      ((rs.filter (fun r => !rc.testBit r)).map col).Nodup →
      (rs.foldl (fun acc r => if rc.testBit r then acc else Nat.lor acc (bitOf (r * 10 + col r))) cur) ∈ rem := by
  intro rs
  induction rs with
  | nil =>
    intro rc cur rem rem' h _ _ _ _
    simp only [List.map_nil, List.foldl_nil] at h ⊢
    unfold cFarRows at h
    cases rem with
    | nil => cases h
    | cons x xs =>
      dsimp only at h
      cases hbeq : Nat.beq cur x
      · rw [hbeq] at h; cases h
      · have heq : cur = x := (nbeq_eq_true cur x).mp hbeq
        rw [heq]; exact List.mem_cons_self ..
  | cons r rs ih =>
    intro rc cur rem rem' h hrlt hin hdisj hnd
    simp only [List.map_cons, List.foldl_cons] at h ⊢
    unfold cFarRows at h
    rw [land_bitOf_eq_zero_iff] at h
    cases hr : rc.testBit r
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      rw [hr] at h
      simp only [Bool.not_false] at h
      have hcb_in := hin r (List.mem_cons_self ..) hr
      have hcb_disj : Nat.beq (Nat.land rc (bitOf (10 + col r))) 0 = true := by
        rw [land_bitOf_eq_zero_iff, hdisj r (List.mem_cons_self ..) hr]; rfl
      obtain ⟨rem1, rem2, hsub, hres⟩ := cFarOpts_hit (cFarRows_sub _) rc cur _ _ _ hcb_in hcb_disj rem rem' h
      let rc' := Nat.lor rc (bitOf (10 + col r))
      have hrc'_r : ∀ r' ∈ rs, rc'.testBit r' = rc.testBit r' := by
        intro r' hr'
        have hr'lt : r' < 10 := hrlt r' (List.mem_cons_of_mem _ hr')
        simp only [rc', testBit_nlor, bitOf, Nat.testBit_two_pow]
        have hne : 10 + col r ≠ r' := by omega
        simp [hne]
      have hfilt_eq : rs.filter (fun r' => !rc'.testBit r') = rs.filter (fun r' => !rc.testBit r') :=
        List.filter_congr fun r' hr' => by rw [hrc'_r r' hr']
      have hnd' : ((rs.filter (fun r' => !rc.testBit r')).map col).Nodup ∧
          col r ∉ (rs.filter (fun r' => !rc.testBit r')).map col := by
        rw [List.filter_cons, hr] at hnd
        simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.nodup_cons] at hnd
        exact ⟨hnd.2, hnd.1⟩
      have hfold_eq :
          rs.foldl (fun acc r' => if rc.testBit r' then acc else Nat.lor acc (bitOf (r' * 10 + col r')))
            (Nat.lor cur (bitOf (r * 10 + col r))) =
          rs.foldl (fun acc r' => if rc'.testBit r' then acc else Nat.lor acc (bitOf (r' * 10 + col r')))
            (Nat.lor cur (bitOf (r * 10 + col r))) := by
        have hgen : ∀ (l : List Nat) (acc : Nat), (∀ r' ∈ l, rc'.testBit r' = rc.testBit r') →
            l.foldl (fun acc r' => if rc.testBit r' then acc else Nat.lor acc (bitOf (r' * 10 + col r'))) acc =
            l.foldl (fun acc r' => if rc'.testBit r' then acc else Nat.lor acc (bitOf (r' * 10 + col r'))) acc := by
          intro l
          induction l with
          | nil => intro acc _; rfl
          | cons a as iha =>
            intro acc hagree
            simp only [List.foldl_cons, hagree a (List.mem_cons_self ..)]
            exact iha _ (fun r' hr' => hagree r' (List.mem_cons_of_mem _ hr'))
        exact hgen rs _ hrc'_r
      rw [hfold_eq]
      apply hsub
      apply ih rc' (Nat.lor cur (bitOf (r * 10 + col r))) rem1 rem2 hres
      · exact fun r' hr' => hrlt r' (List.mem_cons_of_mem _ hr')
      · intro r' hr' hrf
        rw [hrc'_r r' hr'] at hrf
        exact hin r' (List.mem_cons_of_mem _ hr') hrf
      · intro r' hr' hrf
        rw [hrc'_r r' hr'] at hrf
        simp only [rc', testBit_nlor, hdisj r' (List.mem_cons_of_mem _ hr') hrf, bitOf, Nat.testBit_two_pow]
        have hne_col : col r ≠ col r' := fun heq =>
          hnd'.2 (List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨hr', by simp [hrf]⟩, heq.symm⟩)
        simp [hne_col]
      · rw [hfilt_eq]; exact hnd'.1
    · simp only [hr, ↓reduceIte]
      rw [hr] at h
      simp only [Bool.not_true] at h
      apply ih rc cur rem rem' h
      · exact fun r' hr' => hrlt r' (List.mem_cons_of_mem _ hr')
      · exact fun r' hr' => hin r' (List.mem_cons_of_mem _ hr')
      · exact fun r' hr' => hdisj r' (List.mem_cons_of_mem _ hr')
      · rw [List.filter_cons, hr] at hnd
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnd
        exact hnd

lemma mem_of_cTags (fRows : List (Nat × List (Nat × Nat))) :
    ∀ (chosen : List (Nat × Nat × List (Nat × Nat))) (rc cur : Nat) (rem rem' : List Nat),
      cTags fRows (chosen.map fun x => x.2.2) rc cur rem = some rem' →
      (∀ x ∈ chosen, (Nat.lor (bitOf x.1) (bitOf (10 + x.2.1)), bitOf (x.1 * 10 + x.2.1)) ∈ x.2.2) →
      (∀ x ∈ chosen, rc.testBit x.1 = false ∧ rc.testBit (10 + x.2.1) = false) →
      (∀ x ∈ chosen, x.1 < 10) →
      (chosen.map fun x => x.1).Nodup →
      (chosen.map fun x => x.2.1).Nodup →
      ∃ rem1 rem2, (∀ u ∈ rem1, u ∈ rem) ∧
        cFarRows fRows
          (chosen.foldl (fun a x => Nat.lor a (Nat.lor (bitOf x.1) (bitOf (10 + x.2.1)))) rc)
          (chosen.foldl (fun a x => Nat.lor a (bitOf (x.1 * 10 + x.2.1))) cur)
          rem1 = some rem2 := by
  intro chosen
  induction chosen with
  | nil =>
    intro rc cur rem rem' h _ _ _ _ _
    simp only [List.map_nil, List.foldl_nil] at h ⊢
    exact ⟨rem, rem', fun _ hu => hu, h⟩
  | cons x xs ih =>
    rcases x with ⟨r, c, opts⟩
    intro rc cur rem rem' h hin hdisj hrlt hrnd hcnd
    simp only [List.map_cons, List.foldl_cons] at h ⊢
    unfold cTags at h
    have hmem := hin (r, c, opts) (List.mem_cons_self ..)
    have hrc_d := hdisj (r, c, opts) (List.mem_cons_self ..)
    have hland : Nat.beq (Nat.land rc (Nat.lor (bitOf r) (bitOf (10 + c)))) 0 = true := by
      rw [land_eq_zero_iff]
      intro i hrc
      rw [testBit_nlor, bitOf, bitOf, Nat.testBit_two_pow, Nat.testBit_two_pow]
      have h1 : r ≠ i := fun heq => by subst heq; rw [hrc_d.1] at hrc; cases hrc
      have h2 : 10 + c ≠ i := fun heq => by subst heq; rw [hrc_d.2] at hrc; cases hrc
      simp [h1, h2]
    obtain ⟨remA, remB, hsubA, hresA⟩ :=
      cTagOpts_hit (cTags_sub fRows _) rc cur opts _ _ hmem hland rem rem' h
    rw [List.map_cons, List.nodup_cons] at hrnd hcnd
    let rc' := Nat.lor rc (Nat.lor (bitOf r) (bitOf (10 + c)))
    obtain ⟨rem1, rem2, hsubB, hresB⟩ :=
      ih rc' (Nat.lor cur (bitOf (r * 10 + c))) remA remB hresA
        (fun y hy => hin y (List.mem_cons_of_mem _ hy))
        (fun y hy => by
          have hyd := hdisj y (List.mem_cons_of_mem _ hy)
          have hylt := hrlt y (List.mem_cons_of_mem _ hy)
          have hrne : r ≠ y.1 := fun heq => hrnd.1 (List.mem_map.mpr ⟨y, hy, heq.symm⟩)
          have hcne : c ≠ y.2.1 := fun heq => hcnd.1 (List.mem_map.mpr ⟨y, hy, heq.symm⟩)
          have hrcne1 : 10 + c ≠ y.1 := by omega
          have hrcne2 : r ≠ 10 + y.2.1 := by
            have := hrlt (r, c, opts) (List.mem_cons_self ..); omega
          have hrcne3 : 10 + c ≠ 10 + y.2.1 := by omega
          constructor
          · simp [rc', hyd.1, bitOf, hrne, hrcne1]
          · simp [rc', hyd.2, bitOf, hrcne2, hcne])
        (fun y hy => hrlt y (List.mem_cons_of_mem _ hy))
        hrnd.2 hcnd.2
    exact ⟨rem1, rem2, fun u hu => hsubA u (hsubB u hu), hresB⟩

-- Bridge: for any valid L, axes (a, e1, e2), label k >= 3, checkTagFirst ... ts = true → transMask ∈ ts
theorem mem_of_checkTagFirst_of_array
    (L : Levels) (hL : IsArray L)
    (a e1 e2 : Axis) (hae1 : a ≠ e1) (hae2 : a ≠ e2)
    (forb m0 m1 m2 m3 m4 m5 : Nat)
    (k : Label) (hk : 3 ≤ k.val)
    (h_forb : ∀ p : Point, forb.testBit (cellIdx p) = true → (L a p).val < 3)
    (h_m0 : ∀ p : Point, (L a p).val ≥ 3 → (m0.testBit (cellIdx p) = true ↔ L e1 p = 0))
    (h_m1 : ∀ p : Point, (L a p).val ≥ 3 → (m1.testBit (cellIdx p) = true ↔ L e1 p = 1))
    (h_m2 : ∀ p : Point, (L a p).val ≥ 3 → (m2.testBit (cellIdx p) = true ↔ L e1 p = 2))
    (h_m3 : ∀ p : Point, (L a p).val ≥ 3 → (m3.testBit (cellIdx p) = true ↔ L e2 p = 0))
    (h_m4 : ∀ p : Point, (L a p).val ≥ 3 → (m4.testBit (cellIdx p) = true ↔ L e2 p = 1))
    (h_m5 : ∀ p : Point, (L a p).val ≥ 3 → (m5.testBit (cellIdx p) = true ↔ L e2 p = 2))
    (h_disj12 : ∀ p : Point, (L a p).val ≥ 3 → (L e1 p).val < 3 → ¬ (L e2 p).val < 3)
    (ts : List Nat)
    (hchk : checkTagFirst forb m0 m1 m2 m3 m4 m5 ts = true) :
    transMask L hL a k ∈ ts := by
  unfold checkTagFirst at hchk
  dsimp only at hchk
  set allTags := Nat.lor m0 (Nat.lor m1 (Nat.lor m2 (Nat.lor m3 (Nat.lor m4 m5))))
  set fRows := (List.range 10).map fun r => (bitOf r, farRowCells forb allTags r)
  cases hct : cTags fRows [tagCells forb m0, tagCells forb m1, tagCells forb m2,
                           tagCells forb m3, tagCells forb m4, tagCells forb m5] 0 0 ts with
  | none => rw [hct] at hchk; cases hchk
  | some remEnd =>
    -- Obtain the 6 unique points with L a p = k and (L e1 p ∈ {0,1,2} or L e2 p ∈ {0,1,2})
    obtain ⟨p0', hp0'⟩ := (hL.2.2 a e1 hae1).2 (k, 0)
    obtain ⟨p1', hp1'⟩ := (hL.2.2 a e1 hae1).2 (k, 1)
    obtain ⟨p2', hp2'⟩ := (hL.2.2 a e1 hae1).2 (k, 2)
    obtain ⟨p3', hp3'⟩ := (hL.2.2 a e2 hae2).2 (k, 0)
    obtain ⟨p4', hp4'⟩ := (hL.2.2 a e2 hae2).2 (k, 1)
    obtain ⟨p5', hp5'⟩ := (hL.2.2 a e2 hae2).2 (k, 2)
    have hp0a : L a p0' = k := congrArg Prod.fst hp0'
    have hp0e : L e1 p0' = 0 := congrArg Prod.snd hp0'
    have hp1a : L a p1' = k := congrArg Prod.fst hp1'
    have hp1e : L e1 p1' = 1 := congrArg Prod.snd hp1'
    have hp2a : L a p2' = k := congrArg Prod.fst hp2'
    have hp2e : L e1 p2' = 2 := congrArg Prod.snd hp2'
    have hp3a : L a p3' = k := congrArg Prod.fst hp3'
    have hp3e : L e2 p3' = 0 := congrArg Prod.snd hp3'
    have hp4a : L a p4' = k := congrArg Prod.fst hp4'
    have hp4e : L e2 p4' = 1 := congrArg Prod.snd hp4'
    have hp5a : L a p5' = k := congrArg Prod.fst hp5'
    have hp5e : L e2 p5' = 2 := congrArg Prod.snd hp5'
    -- Helper: any p with L a p = k satisfies forb.testBit (cellIdx p) = false and p.2 = colOf p.1
    have hnf_of_k : ∀ p : Point, L a p = k → forb.testBit (cellIdx p) = false := by
      intro p hp
      cases hf : forb.testBit (cellIdx p)
      · rfl
      · have := h_forb p hf; rw [hp] at this; omega
    have hcol_of_k : ∀ p : Point, L a p = k → p.2 = colOf L hL a k p.1 := by
      intro p hp; exact (eq_colOf_iff L hL a k p.1 p.2).mpr hp
    have hrow_inj : ∀ p q : Point, L a p = k → L a q = k → p.1 = q.1 → p = q := by
      intro p q hp hq h1
      exact (hL.1 a).1 (Prod.ext h1 (hp.trans hq.symm))
    have hcol_inj_pt : ∀ p q : Point, L a p = k → L a q = k → p.2 = q.2 → p = q := by
      intro p q hp hq h2
      exact (hL.2.1 a).1 (Prod.ext h2 (hp.trans hq.symm))
    have hne_01 : p0' ≠ p1' := fun h => by rw [h] at hp0e; rw [hp0e] at hp1e; cases hp1e
    have hne_02 : p0' ≠ p2' := fun h => by rw [h] at hp0e; rw [hp0e] at hp2e; cases hp2e
    have hne_12 : p1' ≠ p2' := fun h => by rw [h] at hp1e; rw [hp1e] at hp2e; cases hp2e
    have hne_34 : p3' ≠ p4' := fun h => by rw [h] at hp3e; rw [hp3e] at hp4e; cases hp4e
    have hne_35 : p3' ≠ p5' := fun h => by rw [h] at hp3e; rw [hp3e] at hp5e; cases hp5e
    have hne_45 : p4' ≠ p5' := fun h => by rw [h] at hp4e; rw [hp4e] at hp5e; cases hp5e
    have hne_e12 : ∀ p q : Point, L a p = k → (L e1 p).val < 3 → (L e2 q).val < 3 → p ≠ q := by
      intro p q hpa h1 h2 heq
      subst heq
      exact h_disj12 p (hpa.symm ▸ hk) h1 h2
    have hne_03 : p0' ≠ p3' := hne_e12 p0' p3' hp0a (by simp [hp0e]) (by simp [hp3e])
    have hne_04 : p0' ≠ p4' := hne_e12 p0' p4' hp0a (by simp [hp0e]) (by simp [hp4e])
    have hne_05 : p0' ≠ p5' := hne_e12 p0' p5' hp0a (by simp [hp0e]) (by simp [hp5e])
    have hne_13 : p1' ≠ p3' := hne_e12 p1' p3' hp1a (by simp [hp1e]) (by simp [hp3e])
    have hne_14 : p1' ≠ p4' := hne_e12 p1' p4' hp1a (by simp [hp1e]) (by simp [hp4e])
    have hne_15 : p1' ≠ p5' := hne_e12 p1' p5' hp1a (by simp [hp1e]) (by simp [hp5e])
    have hne_23 : p2' ≠ p3' := hne_e12 p2' p3' hp2a (by simp [hp2e]) (by simp [hp3e])
    have hne_24 : p2' ≠ p4' := hne_e12 p2' p4' hp2a (by simp [hp2e]) (by simp [hp4e])
    have hne_25 : p2' ≠ p5' := hne_e12 p2' p5' hp2a (by simp [hp2e]) (by simp [hp5e])
    let chosen : List (Nat × Nat × List (Nat × Nat)) :=
      [(p0'.1.val, p0'.2.val, tagCells forb m0),
       (p1'.1.val, p1'.2.val, tagCells forb m1),
       (p2'.1.val, p2'.2.val, tagCells forb m2),
       (p3'.1.val, p3'.2.val, tagCells forb m3),
       (p4'.1.val, p4'.2.val, tagCells forb m4),
       (p5'.1.val, p5'.2.val, tagCells forb m5)]
    have hchosen_in : ∀ x ∈ chosen,
        (Nat.lor (bitOf x.1) (bitOf (10 + x.2.1)), bitOf (x.1 * 10 + x.2.1)) ∈ x.2.2 := by
      intro x hx
      simp only [chosen, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_tagCells p0'.1.isLt p0'.2.isLt (hnf_of_k p0' hp0a) ((h_m0 p0' (hp0a.symm ▸ hk)).mpr hp0e)
      · exact mem_tagCells p1'.1.isLt p1'.2.isLt (hnf_of_k p1' hp1a) ((h_m1 p1' (hp1a.symm ▸ hk)).mpr hp1e)
      · exact mem_tagCells p2'.1.isLt p2'.2.isLt (hnf_of_k p2' hp2a) ((h_m2 p2' (hp2a.symm ▸ hk)).mpr hp2e)
      · exact mem_tagCells p3'.1.isLt p3'.2.isLt (hnf_of_k p3' hp3a) ((h_m3 p3' (hp3a.symm ▸ hk)).mpr hp3e)
      · exact mem_tagCells p4'.1.isLt p4'.2.isLt (hnf_of_k p4' hp4a) ((h_m4 p4' (hp4a.symm ▸ hk)).mpr hp4e)
      · exact mem_tagCells p5'.1.isLt p5'.2.isLt (hnf_of_k p5' hp5a) ((h_m5 p5' (hp5a.symm ▸ hk)).mpr hp5e)
    have hr_nd : (chosen.map fun x => x.1).Nodup := by
      simp only [chosen, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨fun h => hne_01 (hrow_inj p0' p1' hp0a hp1a (Fin.ext h)),
               fun h => hne_02 (hrow_inj p0' p2' hp0a hp2a (Fin.ext h)),
               fun h => hne_03 (hrow_inj p0' p3' hp0a hp3a (Fin.ext h)),
               fun h => hne_04 (hrow_inj p0' p4' hp0a hp4a (Fin.ext h)),
               fun h => hne_05 (hrow_inj p0' p5' hp0a hp5a (Fin.ext h))⟩,
              ⟨fun h => hne_12 (hrow_inj p1' p2' hp1a hp2a (Fin.ext h)),
               fun h => hne_13 (hrow_inj p1' p3' hp1a hp3a (Fin.ext h)),
               fun h => hne_14 (hrow_inj p1' p4' hp1a hp4a (Fin.ext h)),
               fun h => hne_15 (hrow_inj p1' p5' hp1a hp5a (Fin.ext h))⟩,
              ⟨fun h => hne_23 (hrow_inj p2' p3' hp2a hp3a (Fin.ext h)),
               fun h => hne_24 (hrow_inj p2' p4' hp2a hp4a (Fin.ext h)),
               fun h => hne_25 (hrow_inj p2' p5' hp2a hp5a (Fin.ext h))⟩,
              ⟨fun h => hne_34 (hrow_inj p3' p4' hp3a hp4a (Fin.ext h)),
               fun h => hne_35 (hrow_inj p3' p5' hp3a hp5a (Fin.ext h))⟩,
              fun h => hne_45 (hrow_inj p4' p5' hp4a hp5a (Fin.ext h))⟩
    have hc_nd : (chosen.map fun x => x.2.1).Nodup := by
      simp only [chosen, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨fun h => hne_01 (hcol_inj_pt p0' p1' hp0a hp1a (Fin.ext h)),
               fun h => hne_02 (hcol_inj_pt p0' p2' hp0a hp2a (Fin.ext h)),
               fun h => hne_03 (hcol_inj_pt p0' p3' hp0a hp3a (Fin.ext h)),
               fun h => hne_04 (hcol_inj_pt p0' p4' hp0a hp4a (Fin.ext h)),
               fun h => hne_05 (hcol_inj_pt p0' p5' hp0a hp5a (Fin.ext h))⟩,
              ⟨fun h => hne_12 (hcol_inj_pt p1' p2' hp1a hp2a (Fin.ext h)),
               fun h => hne_13 (hcol_inj_pt p1' p3' hp1a hp3a (Fin.ext h)),
               fun h => hne_14 (hcol_inj_pt p1' p4' hp1a hp4a (Fin.ext h)),
               fun h => hne_15 (hcol_inj_pt p1' p5' hp1a hp5a (Fin.ext h))⟩,
              ⟨fun h => hne_23 (hcol_inj_pt p2' p3' hp2a hp3a (Fin.ext h)),
               fun h => hne_24 (hcol_inj_pt p2' p4' hp2a hp4a (Fin.ext h)),
               fun h => hne_25 (hcol_inj_pt p2' p5' hp2a hp5a (Fin.ext h))⟩,
              ⟨fun h => hne_34 (hcol_inj_pt p3' p4' hp3a hp4a (Fin.ext h)),
               fun h => hne_35 (hcol_inj_pt p3' p5' hp3a hp5a (Fin.ext h))⟩,
              fun h => hne_45 (hcol_inj_pt p4' p5' hp4a hp5a (Fin.ext h))⟩
    obtain ⟨rem1, rem2, hsub1, hfar⟩ :=
      mem_of_cTags fRows chosen 0 0 ts remEnd hct hchosen_in
        (fun _ _ => by simp)
        (fun x hx => by
          simp only [chosen, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Fin.isLt _)
        hr_nd hc_nd
    set rc6 := chosen.foldl (fun a x => Nat.lor a (Nat.lor (bitOf x.1) (bitOf (10 + x.2.1)))) 0
    set cur6 := chosen.foldl (fun a x => Nat.lor a (bitOf (x.1 * 10 + x.2.1))) 0
    -- Characterize bits of rc6 and cur6
    have hrc6_bit : ∀ i, rc6.testBit i = true ↔
        (i = p0'.1.val ∨ i = p1'.1.val ∨ i = p2'.1.val ∨ i = p3'.1.val ∨ i = p4'.1.val ∨ i = p5'.1.val) ∨
        (i = 10 + p0'.2.val ∨ i = 10 + p1'.2.val ∨ i = 10 + p2'.2.val ∨ i = 10 + p3'.2.val ∨ i = 10 + p4'.2.val ∨ i = 10 + p5'.2.val) := by
      intro i
      simp only [rc6, chosen, List.foldl_cons, List.foldl_nil, testBit_nlor, Nat.zero_testBit,
        Bool.false_or, Bool.or_eq_true, bitOf, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro ((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h))
        all_goals simp only [h, true_or, or_true]
      · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl))
        all_goals simp only [true_or, or_true]
    have hcur6_bit : ∀ i, cur6.testBit i = true ↔
        i = cellIdx p0' ∨ i = cellIdx p1' ∨ i = cellIdx p2' ∨
        i = cellIdx p3' ∨ i = cellIdx p4' ∨ i = cellIdx p5' := by
      intro i
      simp only [cur6, chosen, List.foldl_cons, List.foldl_nil, testBit_nlor, Nat.zero_testBit,
        Bool.false_or, Bool.or_eq_true, bitOf, Nat.testBit_two_pow, decide_eq_true_eq, cellIdx]
      constructor
      · rintro (((((h | h) | h) | h) | h) | h)
        all_goals simp only [h, true_or, or_true]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        all_goals simp only [true_or, or_true]
    let col : Nat → Nat := fun r =>
      if hr : r < 10 then (colOf L hL a k ⟨r, hr⟩).val else 0
    have hfar_mem : ((List.range 10).foldl
        (fun acc r => if rc6.testBit r then acc else Nat.lor acc (bitOf (r * 10 + col r))) cur6) ∈ rem1 := by
      apply mem_of_cFarRows forb allTags col (List.range 10) rc6 cur6 rem1 rem2 hfar
      · intro r hr; exact List.mem_range.mp hr
      · intro r hr hrcf
        have hrlt : r < 10 := List.mem_range.mp hr
        let p : Point := (⟨r, hrlt⟩, colOf L hL a k ⟨r, hrlt⟩)
        have hpa : L a p = k := colOf_spec L hL a k ⟨r, hrlt⟩
        have hcolr : col r = p.2.val := by simp [col, hrlt, p]
        rw [hcolr]
        apply mem_farRowCells p.2.isLt (hnf_of_k p hpa)
        -- Show allTags.testBit (cellIdx p) = false
        cases hat : allTags.testBit (cellIdx p)
        · exact hat
        · exfalso
          have hr_not : r ≠ p0'.1.val ∧ r ≠ p1'.1.val ∧ r ≠ p2'.1.val ∧
                        r ≠ p3'.1.val ∧ r ≠ p4'.1.val ∧ r ≠ p5'.1.val := by
            have hfalse : ¬ (rc6.testBit r = true) := by rw [hrcf]; decide
            rw [hrc6_bit] at hfalse
            exact ⟨fun h => hfalse (Or.inl (Or.inl h)),
                   fun h => hfalse (Or.inl (Or.inr (Or.inl h))),
                   fun h => hfalse (Or.inl (Or.inr (Or.inr (Or.inl h)))),
                   fun h => hfalse (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                   fun h => hfalse (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
                   fun h => hfalse (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))⟩
          simp only [allTags, testBit_nlor, Bool.or_eq_true] at hat
          rcases hat with hm | hm | hm | hm | hm | hm
          · have he := (h_m0 p (hpa.symm ▸ hk)).mp hm
            have hpq := (hL.2.2 a e1 hae1).1 (Prod.ext (hpa.trans hp0a.symm) (he.trans hp0e.symm))
            exact hr_not.1 (congrArg (fun q : Point => q.1.val) hpq)
          · have he := (h_m1 p (hpa.symm ▸ hk)).mp hm
            have hpq := (hL.2.2 a e1 hae1).1 (Prod.ext (hpa.trans hp1a.symm) (he.trans hp1e.symm))
            exact hr_not.2.1 (congrArg (fun q : Point => q.1.val) hpq)
          · have he := (h_m2 p (hpa.symm ▸ hk)).mp hm
            have hpq := (hL.2.2 a e1 hae1).1 (Prod.ext (hpa.trans hp2a.symm) (he.trans hp2e.symm))
            exact hr_not.2.2.1 (congrArg (fun q : Point => q.1.val) hpq)
          · have he := (h_m3 p (hpa.symm ▸ hk)).mp hm
            have hpq := (hL.2.2 a e2 hae2).1 (Prod.ext (hpa.trans hp3a.symm) (he.trans hp3e.symm))
            exact hr_not.2.2.2.1 (congrArg (fun q : Point => q.1.val) hpq)
          · have he := (h_m4 p (hpa.symm ▸ hk)).mp hm
            have hpq := (hL.2.2 a e2 hae2).1 (Prod.ext (hpa.trans hp4a.symm) (he.trans hp4e.symm))
            exact hr_not.2.2.2.2.1 (congrArg (fun q : Point => q.1.val) hpq)
          · have he := (h_m5 p (hpa.symm ▸ hk)).mp hm
            have hpq := (hL.2.2 a e2 hae2).1 (Prod.ext (hpa.trans hp5a.symm) (he.trans hp5e.symm))
            exact hr_not.2.2.2.2.2 (congrArg (fun q : Point => q.1.val) hpq)
      · intro r hr hrcf
        have hrlt : r < 10 := List.mem_range.mp hr
        let p : Point := (⟨r, hrlt⟩, colOf L hL a k ⟨r, hrlt⟩)
        have hpa : L a p = k := colOf_spec L hL a k ⟨r, hrlt⟩
        have hcolr : col r = p.2.val := by simp [col, hrlt, p]
        cases hcb : rc6.testBit (10 + col r)
        · rfl
        · exfalso
          rw [hrc6_bit] at hcb
          have hfalse : ¬ (rc6.testBit r = true) := by rw [hrcf]; decide
          rw [hrc6_bit] at hfalse
          rcases hcb with hlow | hhi
          · rcases hlow with h | h | h | h | h | h
            · have := p0'.1.isLt; omega
            · have := p1'.1.isLt; omega
            · have := p2'.1.isLt; omega
            · have := p3'.1.isLt; omega
            · have := p4'.1.isLt; omega
            · have := p5'.1.isLt; omega
          · rw [hcolr] at hhi
            rcases hhi with h | h | h | h | h | h
            · have hpq := hcol_inj_pt p p0' hpa hp0a (Fin.ext (by omega))
              exact hfalse (Or.inl (Or.inl (congrArg (fun q : Point => q.1.val) hpq)))
            · have hpq := hcol_inj_pt p p1' hpa hp1a (Fin.ext (by omega))
              exact hfalse (Or.inl (Or.inr (Or.inl (congrArg (fun q : Point => q.1.val) hpq))))
            · have hpq := hcol_inj_pt p p2' hpa hp2a (Fin.ext (by omega))
              exact hfalse (Or.inl (Or.inr (Or.inr (Or.inl (congrArg (fun q : Point => q.1.val) hpq)))))
            · have hpq := hcol_inj_pt p p3' hpa hp3a (Fin.ext (by omega))
              exact hfalse (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (congrArg (fun q : Point => q.1.val) hpq))))))
            · have hpq := hcol_inj_pt p p4' hpa hp4a (Fin.ext (by omega))
              exact hfalse (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg (fun q : Point => q.1.val) hpq)))))))
            · have hpq := hcol_inj_pt p p5' hpa hp5a (Fin.ext (by omega))
              exact hfalse (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg (fun q : Point => q.1.val) hpq)))))))
      · rw [List.nodup_map_iff_inj_on ((List.nodup_range (n := 10)).filter _)]
        intro r1 hr1 r2 hr2 heq
        have hr1lt : r1 < 10 := List.mem_range.mp (List.mem_filter.mp hr1).1
        have hr2lt : r2 < 10 := List.mem_range.mp (List.mem_filter.mp hr2).1
        simp only [col, hr1lt, hr2lt, ↓reduceDIte] at heq
        exact congrArg Fin.val (colOf_inj L hL a k (Fin.ext heq))
    have hmask_eq : ((List.range 10).foldl
        (fun acc r => if rc6.testBit r then acc else Nat.lor acc (bitOf (r * 10 + col r))) cur6) =
        transMask L hL a k := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hfold_bit : ∀ (l : List Nat) (acc : Nat),
          (l.foldl (fun acc r => if rc6.testBit r then acc else Nat.lor acc (bitOf (r * 10 + col r))) acc).testBit i = true ↔
            acc.testBit i = true ∨ ∃ r ∈ l, rc6.testBit r = false ∧ r * 10 + col r = i := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons r rs ihr =>
          intro acc
          rw [List.foldl_cons, ihr]
          cases hr : rc6.testBit r
          · simp only [Bool.false_eq_true, ↓reduceIte, testBit_nlor, Bool.or_eq_true, bitOf,
              Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
            constructor
            · rintro ((hacc | hri) | ⟨r', hr', hrf, hri⟩)
              · exact Or.inl hacc
              · exact Or.inr ⟨r, Or.inl rfl, hr, hri⟩
              · exact Or.inr ⟨r', Or.inr hr', hrf, hri⟩
            · rintro (hacc | ⟨r', rfl | hr', hrf, hri⟩)
              · exact Or.inl (Or.inl hacc)
              · exact Or.inl (Or.inr hri)
              · exact Or.inr ⟨r', hr', hrf, hri⟩
          · simp only [↓reduceIte, List.mem_cons]
            constructor
            · rintro (hacc | ⟨r', hr', hrf, hri⟩)
              · exact Or.inl hacc
              · exact Or.inr ⟨r', Or.inr hr', hrf, hri⟩
            · rintro (hacc | ⟨r', rfl | hr', hrf, hri⟩)
              · exact Or.inl hacc
              · rw [hr] at hrf; cases hrf
              · exact Or.inr ⟨r', hr', hrf, hri⟩
      apply Bool.eq_iff_iff.mpr
      rw [hfold_bit, hcur6_bit, testBit_transMask]
      constructor
      · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨r, hr, _, hri⟩)
        · exact ⟨p0', rfl, hp0a⟩
        · exact ⟨p1', rfl, hp1a⟩
        · exact ⟨p2', rfl, hp2a⟩
        · exact ⟨p3', rfl, hp3a⟩
        · exact ⟨p4', rfl, hp4a⟩
        · exact ⟨p5', rfl, hp5a⟩
        · have hrlt := List.mem_range.mp hr
          simp only [col, hrlt, ↓reduceDIte] at hri
          exact ⟨(⟨r, hrlt⟩, colOf L hL a k ⟨r, hrlt⟩), hri, colOf_spec L hL a k ⟨r, hrlt⟩⟩
      · rintro ⟨⟨r, c⟩, hri, hval⟩
        cases hr : rc6.testBit r.val
        · right
          have hc : c = colOf L hL a k r := (eq_colOf_iff L hL a k r c).mpr hval
          refine ⟨r.val, List.mem_range.mpr r.isLt, hr, ?_⟩
          simp only [col, r.isLt, ↓reduceDIte]
          rw [← hc]; exact hri
        · left
          rw [hrc6_bit] at hr
          rcases hr with hlow | hhi
          · rcases hlow with h | h | h | h | h | h
            · exact Or.inl (congrArg cellIdx (hrow_inj (r, c) p0' hval hp0a (Fin.ext h)) |>.symm.trans hri).symm
            · exact Or.inr (Or.inl (congrArg cellIdx (hrow_inj (r, c) p1' hval hp1a (Fin.ext h)) |>.symm.trans hri).symm)
            · exact Or.inr (Or.inr (Or.inl (congrArg cellIdx (hrow_inj (r, c) p2' hval hp2a (Fin.ext h)) |>.symm.trans hri).symm))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg cellIdx (hrow_inj (r, c) p3' hval hp3a (Fin.ext h)) |>.symm.trans hri).symm)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg cellIdx (hrow_inj (r, c) p4' hval hp4a (Fin.ext h)) |>.symm.trans hri).symm))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg cellIdx (hrow_inj (r, c) p5' hval hp5a (Fin.ext h)) |>.symm.trans hri).symm))))
          · exfalso
            rcases hhi with h | h | h | h | h | h <;> have := r.isLt <;> omega
    rw [← hmask_eq]
    exact hsub1 _ hfar_mem

-- Certificate checker & soundness
def filterDisj (t : Nat) : List Nat → List Nat
  | [] => []
  | u :: us =>
    match Nat.beq (Nat.land t u) 0 with
    | true => u :: filterDisj t us
    | false => filterDisj t us

def filterHit (b : Nat) : List Nat → List Nat
  | [] => []
  | u :: us =>
    match Nat.beq (Nat.land u b) 0 with
    | true => filterHit b us
    | false => u :: filterHit b us

def allNoHit (b : Nat) : List Nat → Bool
  | [] => true
  | u :: us =>
    match Nat.beq (Nat.land u b) 0 with
    | true => allNoHit b us
    | false => false

def anyNotOv1 (u : Nat) : List Nat → Bool
  | [] => false
  | t :: ts =>
    match ov1 t u with
    | false => true
    | true => anyNotOv1 u ts

def allDeadHit (b : Nat) (chosen : List Nat) : List Nat → Bool
  | [] => true
  | u :: us =>
    match Nat.beq (Nat.land u b) 0 with
    | true => allDeadHit b chosen us
    | false =>
      match anyNotOv1 u chosen with
      | true => allDeadHit b chosen us
      | false => false

def req0Mask : Nat :=
  let forb := listMask (List.ofFn anchor ++ p0)
  (List.range 100).foldl (fun acc i =>
    if Nat.beq (Nat.land forb (bitOf i)) 0 then Nat.lor acc (bitOf i) else acc) 0

def req1Mask : Nat :=
  let forb := listMask (List.ofFn anchor ++ p1)
  (List.range 100).foldl (fun acc i =>
    if Nat.beq (Nat.land forb (bitOf i)) 0 then Nat.lor acc (bitOf i) else acc) 0

def req0Lit : Nat := 712873922790545679598258927356
def req1Lit : Nat := 1219941454264431903512358155646

set_option maxRecDepth 2048 in
lemma req0Lit_eq : req0Lit = req0Mask := rfl

set_option maxRecDepth 2048 in
lemma req1Lit_eq : req1Lit = req1Mask := rfl

def isReq0 (c : Nat) : Bool := !Nat.beq (Nat.land req0Lit (bitOf c)) 0
def isReq1 (c : Nat) : Bool := !Nat.beq (Nat.land req1Lit (bitOf c)) 0

inductive Cert where
  | dead (cell : Nat)
  | kill (c0 c1 : Nat)
  | br (cell : Nat) (kids : List Cert)

mutual
def checkCert (t10 t11 : List Nat) (alive : List Nat) (chosen : List Nat) : Cert → Bool
  | .dead cell =>
    let b := bitOf cell
    isReq0 cell && allNoHit b chosen && allNoHit b alive
  | .kill c0 c1 =>
    Nat.beq chosen.length 7 && isReq1 c0 && isReq1 c1 &&
    allDeadHit (bitOf c0) chosen t10 && allDeadHit (bitOf c1) chosen t11
  | .br cell kids =>
    let b := bitOf cell
    isReq0 cell && allNoHit b chosen && checkKids t10 t11 alive chosen (filterHit b alive) kids

def checkKids (t10 t11 : List Nat) (alive : List Nat) (chosen : List Nat) : List Nat → List Cert → Bool
  | [], [] => true
  | t :: ts, k :: ks =>
    match checkCert t10 t11 (filterDisj t alive) (t :: chosen) k with
    | true => checkKids t10 t11 alive chosen ts ks
    | false => false
  | _, _ => false
end

lemma mem_filterDisj {t u : Nat} {us : List Nat}
    (hu : u ∈ us) (hd : Nat.beq (Nat.land t u) 0 = true) : u ∈ filterDisj t us := by
  induction us with
  | nil => cases hu
  | cons x xs ih =>
    unfold filterDisj
    rcases List.mem_cons.mp hu with rfl | hxs
    · rw [hd]; exact List.mem_cons_self ..
    · cases Nat.beq (Nat.land t x) 0
      · exact ih hxs
      · exact List.mem_cons_of_mem _ (ih hxs)

lemma mem_filterHit {b u : Nat} {us : List Nat}
    (hu : u ∈ us) (hh : Nat.beq (Nat.land u b) 0 = false) : u ∈ filterHit b us := by
  induction us with
  | nil => cases hu
  | cons x xs ih =>
    unfold filterHit
    rcases List.mem_cons.mp hu with rfl | hxs
    · rw [hh]; exact List.mem_cons_self ..
    · cases Nat.beq (Nat.land x b) 0
      · exact List.mem_cons_of_mem _ (ih hxs)
      · exact ih hxs

lemma allNoHit_spec {b : Nat} {us : List Nat} (h : allNoHit b us = true) :
    ∀ u ∈ us, Nat.beq (Nat.land u b) 0 = true := by
  induction us with
  | nil => intro u hu; cases hu
  | cons x xs ih =>
    unfold allNoHit at h
    cases hx : Nat.beq (Nat.land x b) 0
    · rw [hx] at h; cases h
    · rw [hx] at h
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hxs
      · exact hx
      · exact ih h u hxs

lemma anyNotOv1_spec {u : Nat} {ts : List Nat} (h : anyNotOv1 u ts = true) :
    ∃ t ∈ ts, ov1 t u = false := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    unfold anyNotOv1 at h
    cases ht : ov1 t u
    · exact ⟨t, List.mem_cons_self .., ht⟩
    · rw [ht] at h
      obtain ⟨t', ht', hv⟩ := ih h
      exact ⟨t', List.mem_cons_of_mem _ ht', hv⟩

lemma allDeadHit_spec {b : Nat} {chosen us : List Nat} (h : allDeadHit b chosen us = true) :
    ∀ u ∈ us, Nat.beq (Nat.land u b) 0 = false → ∃ t ∈ chosen, ov1 t u = false := by
  induction us with
  | nil => intro u hu; cases hu
  | cons x xs ih =>
    unfold allDeadHit at h
    cases hx : Nat.beq (Nat.land x b) 0
    · rw [hx] at h
      cases ha : anyNotOv1 x chosen
      · rw [ha] at h; cases h
      · rw [ha] at h
        intro u hu hhit
        rcases List.mem_cons.mp hu with rfl | hxs
        · exact anyNotOv1_spec ha
        · exact ih h u hxs hhit
    · rw [hx] at h
      intro u hu hhit
      rcases List.mem_cons.mp hu with rfl | hxs
      · rw [hx] at hhit; cases hhit
      · exact ih h u hxs hhit

lemma checkKids_mem {t10 t11 alive chosen ts : List Nat} {ks : List Cert}
    (h : checkKids t10 t11 alive chosen ts ks = true) {t : Nat} (ht : t ∈ ts) :
    ∃ k, checkCert t10 t11 (filterDisj t alive) (t :: chosen) k = true := by
  induction ts generalizing ks with
  | nil => cases ht
  | cons x xs ih =>
    cases ks with
    | nil => unfold checkKids at h; cases h
    | cons k ks' =>
      unfold checkKids at h
      cases hk : checkCert t10 t11 (filterDisj x alive) (x :: chosen) k
      · rw [hk] at h; cases h
      · rw [hk] at h
        rcases List.mem_cons.mp ht with rfl | hxs
        · exact ⟨k, hk⟩
        · exact ih h hxs

lemma testBit_req_fold (forb : Nat) :
    ∀ (l : List Nat) (acc : Nat) (i : Nat),
      (l.foldl (fun acc j => if Nat.beq (Nat.land forb (bitOf j)) 0 then Nat.lor acc (bitOf j) else acc) acc).testBit i = true ↔
        acc.testBit i = true ∨ (i ∈ l ∧ forb.testBit i = false) := by
  intro l
  induction l with
  | nil => intro acc i; simp
  | cons j js ih =>
    intro acc i
    simp only [List.foldl_cons, ih, List.mem_cons]
    rw [land_bitOf_eq_zero_iff]
    cases hj : forb.testBit j
    · simp only [Bool.not_false, ↓reduceIte, testBit_nlor, Bool.or_eq_true, bitOf,
        Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro ((hacc | rfl) | ⟨hin, hf⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨Or.inl rfl, hj⟩
        · exact Or.inr ⟨Or.inr hin, hf⟩
      · rintro (hacc | ⟨rfl | hin, hf⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hin, hf⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (hacc | ⟨hin, hf⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨Or.inr hin, hf⟩
      · rintro (hacc | ⟨rfl | hin, hf⟩)
        · exact Or.inl hacc
        · rw [hj] at hf; cases hf
        · exact Or.inr ⟨hin, hf⟩

lemma isReq0_spec {c : Nat} (hc : isReq0 c = true) :
    ∃ p : Point, cellIdx p = c ∧ (∀ x : Fin 9, p ≠ anchor x) ∧ p ∉ p0 := by
  unfold isReq0 at hc
  rw [req0Lit_eq] at hc
  unfold req0Mask at hc
  rw [land_bitOf_eq_zero_iff, Bool.not_not] at hc
  have ht := (testBit_req_fold _ (List.range 100) 0 c).mp hc
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range] at ht
  rcases ht with ⟨hlt, hnf⟩
  refine ⟨pointOf c hlt, cellIdx_pointOf c hlt, ?_, ?_⟩
  · intro x heq
    have hmem : pointOf c hlt ∈ List.ofFn anchor ++ p0 :=
      List.mem_append_left _ (heq ▸ List.mem_ofFn.mpr ⟨x, rfl⟩)
    have htrue : (listMask (List.ofFn anchor ++ p0)).testBit c = true :=
      (testBit_listMask _ c).mpr ⟨pointOf c hlt, hmem, cellIdx_pointOf c hlt⟩
    rw [hnf] at htrue; cases htrue
  · intro hmem
    have hmem' : pointOf c hlt ∈ List.ofFn anchor ++ p0 := List.mem_append_right _ hmem
    have htrue : (listMask (List.ofFn anchor ++ p0)).testBit c = true :=
      (testBit_listMask _ c).mpr ⟨pointOf c hlt, hmem', cellIdx_pointOf c hlt⟩
    rw [hnf] at htrue; cases htrue

lemma isReq1_spec {c : Nat} (hc : isReq1 c = true) :
    ∃ p : Point, cellIdx p = c ∧ (∀ x : Fin 9, p ≠ anchor x) ∧ p ∉ p1 := by
  unfold isReq1 at hc
  rw [req1Lit_eq] at hc
  unfold req1Mask at hc
  rw [land_bitOf_eq_zero_iff, Bool.not_not] at hc
  have ht := (testBit_req_fold _ (List.range 100) 0 c).mp hc
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range] at ht
  rcases ht with ⟨hlt, hnf⟩
  refine ⟨pointOf c hlt, cellIdx_pointOf c hlt, ?_, ?_⟩
  · intro x heq
    have hmem : pointOf c hlt ∈ List.ofFn anchor ++ p1 :=
      List.mem_append_left _ (heq ▸ List.mem_ofFn.mpr ⟨x, rfl⟩)
    have htrue : (listMask (List.ofFn anchor ++ p1)).testBit c = true :=
      (testBit_listMask _ c).mpr ⟨pointOf c hlt, hmem, cellIdx_pointOf c hlt⟩
    rw [hnf] at htrue; cases htrue
  · intro hmem
    have hmem' : pointOf c hlt ∈ List.ofFn anchor ++ p1 := List.mem_append_right _ hmem
    have htrue : (listMask (List.ofFn anchor ++ p1)).testBit c = true :=
      (testBit_listMask _ c).mpr ⟨pointOf c hlt, hmem', cellIdx_pointOf c hlt⟩
    rw [hnf] at htrue; cases htrue

def bigLabels : List Label := [3, 4, 5, 6, 7, 8, 9]

lemma mem_bigLabels_iff (k : Label) : k ∈ bigLabels ↔ 3 ≤ k.val := by
  fin_cases k <;> decide

lemma transMask_inj (L : Levels) (hL : IsArray L) (a : Axis) :
    Function.Injective (transMask L hL a) := by
  intro k1 k2 heq
  have h1 : (transMask L hL a k1).testBit (cellIdx (0, colOf L hL a k1 0)) = true :=
    (testBit_transMask L hL a k1 _).mpr ⟨(0, colOf L hL a k1 0), rfl, colOf_spec L hL a k1 0⟩
  rw [heq, testBit_transMask] at h1
  obtain ⟨p, hp, hk2⟩ := h1
  have := cellIdx_inj hp
  subst this
  exact (colOf_spec L hL a k1 0).symm.trans hk2

-- Main soundness theorem for checkCert!
theorem checkCert_sound
    (L : Levels) (hL : IsArray L)
    (hF0 : Foot L 0 p0) (hF1 : Foot L 1 p1)
    (t10 t11 : List Nat)
    (h_t1 : (∀ k : Label, 3 ≤ k.val → transMask L hL 1 k ∈ t10) ∨
            (∀ k : Label, 3 ≤ k.val → transMask L hL 1 k ∈ t11))
    (cert : Cert)
    (alive chosen : List Nat)
    (hnd : chosen.Nodup)
    (h_sub : ∀ m ∈ chosen, ∃ k : Label, 3 ≤ k.val ∧ m = transMask L hL 0 k)
    (h_alive : ∀ k : Label, 3 ≤ k.val → transMask L hL 0 k ∉ chosen → transMask L hL 0 k ∈ alive)
    (hchk : checkCert t10 t11 alive chosen cert = true) :
    False := by
  cases cert with
  | dead cell =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hreq, hnoC⟩, hnoA⟩ := hchk
    obtain ⟨p, hpc, hna, hnp0⟩ := isReq0_spec hreq
    have hk_ge : 3 ≤ (L 0 p).val := by
      by_contra hlt
      have : p ∈ p0 := (hF0 p).mp ⟨hna, Nat.lt_of_not_le hlt⟩
      exact hnp0 this
    let m := transMask L hL 0 (L 0 p)
    have hm_hit : Nat.beq (Nat.land m (bitOf cell)) 0 = false := by
      rw [land_bitOf_eq_zero_iff]
      have ht : m.testBit cell = true := (testBit_transMask L hL 0 (L 0 p) cell).mpr ⟨p, hpc, rfl⟩
      rw [ht]; rfl
    have hm_notC : m ∉ chosen := by
      intro hmem
      have := allNoHit_spec hnoC m hmem
      rw [hm_hit] at this; cases this
    have hm_inA : m ∈ alive := h_alive (L 0 p) hk_ge hm_notC
    have := allNoHit_spec hnoA m hm_inA
    rw [hm_hit] at this; cases this
  | kill c0 c1 =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, nbeq_eq_true] at hchk
    obtain ⟨⟨⟨⟨hlen, hreq0⟩, hreq1⟩, hd0⟩, hd1⟩ := hchk
    let S0 := bigLabels.map (transMask L hL 0)
    have h_all : ∀ k : Label, 3 ≤ k.val → transMask L hL 0 k ∈ chosen := by
      have hsub : chosen.toFinset ⊆ S0.toFinset := by
        intro m hm
        rw [List.mem_toFinset] at hm ⊢
        obtain ⟨k, hk, rfl⟩ := h_sub m hm
        exact List.mem_map.mpr ⟨k, (mem_bigLabels_iff k).mpr hk, rfl⟩
      have hcard_c : chosen.toFinset.card = 7 := by
        rw [List.toFinset_card_of_nodup hnd, hlen]
      have hcard_s : S0.toFinset.card ≤ 7 := by
        calc S0.toFinset.card ≤ S0.length := List.toFinset_card_le S0
          _ = 7 := by simp [S0, bigLabels]
      have heq : chosen.toFinset = S0.toFinset :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      intro k hk
      have hmem : transMask L hL 0 k ∈ S0.toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, (mem_bigLabels_iff k).mpr hk, rfl⟩)
      rw [← heq, List.mem_toFinset] at hmem
      exact hmem
    rcases h_t1 with ht10 | ht11
    · obtain ⟨p, hpc, hna, hnp1⟩ := isReq1_spec hreq0
      have hk1 : 3 ≤ (L 1 p).val := by
        by_contra hlt
        exact hnp1 ((hF1 p).mp ⟨hna, Nat.lt_of_not_le hlt⟩)
      let u := transMask L hL 1 (L 1 p)
      have hu_mem : u ∈ t10 := ht10 (L 1 p) hk1
      have hu_hit : Nat.beq (Nat.land u (bitOf c0)) 0 = false := by
        rw [land_bitOf_eq_zero_iff]
        have ht : u.testBit c0 = true := (testBit_transMask L hL 1 (L 1 p) c0).mpr ⟨p, hpc, rfl⟩
        rw [ht]; rfl
      obtain ⟨t, htC, hnotov⟩ := allDeadHit_spec hd0 u hu_mem hu_hit
      obtain ⟨k0, _, rfl⟩ := h_sub t htC
      have hov := transMask_ov1 L hL (by decide : (0 : Axis) ≠ 1) k0 (L 1 p)
      rw [hov] at hnotov; cases hnotov
    · obtain ⟨p, hpc, hna, hnp1⟩ := isReq1_spec hreq1
      have hk1 : 3 ≤ (L 1 p).val := by
        by_contra hlt
        exact hnp1 ((hF1 p).mp ⟨hna, Nat.lt_of_not_le hlt⟩)
      let u := transMask L hL 1 (L 1 p)
      have hu_mem : u ∈ t11 := ht11 (L 1 p) hk1
      have hu_hit : Nat.beq (Nat.land u (bitOf c1)) 0 = false := by
        rw [land_bitOf_eq_zero_iff]
        have ht : u.testBit c1 = true := (testBit_transMask L hL 1 (L 1 p) c1).mpr ⟨p, hpc, rfl⟩
        rw [ht]; rfl
      obtain ⟨t, htC, hnotov⟩ := allDeadHit_spec hd1 u hu_mem hu_hit
      obtain ⟨k0, _, rfl⟩ := h_sub t htC
      have hov := transMask_ov1 L hL (by decide : (0 : Axis) ≠ 1) k0 (L 1 p)
      rw [hov] at hnotov; cases hnotov
  | br cell kids =>
    unfold checkCert at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hreq, hnoC⟩, hkids⟩ := hchk
    obtain ⟨p, hpc, hna, hnp0⟩ := isReq0_spec hreq
    have hk_ge : 3 ≤ (L 0 p).val := by
      by_contra hlt
      exact hnp0 ((hF0 p).mp ⟨hna, Nat.lt_of_not_le hlt⟩)
    let m := transMask L hL 0 (L 0 p)
    have hm_hit : Nat.beq (Nat.land m (bitOf cell)) 0 = false := by
      rw [land_bitOf_eq_zero_iff]
      have ht : m.testBit cell = true := (testBit_transMask L hL 0 (L 0 p) cell).mpr ⟨p, hpc, rfl⟩
      rw [ht]; rfl
    have hm_notC : m ∉ chosen := by
      intro hmem
      have := allNoHit_spec hnoC m hmem
      rw [hm_hit] at this; cases this
    have hm_inA : m ∈ alive := h_alive (L 0 p) hk_ge hm_notC
    have hm_hitA : m ∈ filterHit (bitOf cell) alive := mem_filterHit hm_inA hm_hit
    have hkids_ex : ∀ (ts : List Nat) (ks : List Cert),
        checkKids t10 t11 alive chosen ts ks = true →
        ∀ t ∈ ts, ∃ k ∈ ks, checkCert t10 t11 (filterDisj t alive) (t :: chosen) k = true := by
      intro ts
      induction ts with
      | nil => intro ks _ t ht; cases ht
      | cons x xs ihx =>
        intro ks hck t ht
        cases ks with
        | nil => unfold checkKids at hck; cases hck
        | cons k0 ks0 =>
          unfold checkKids at hck
          cases hk0 : checkCert t10 t11 (filterDisj x alive) (x :: chosen) k0
          · rw [hk0] at hck; cases hck
          · rw [hk0] at hck
            rcases List.mem_cons.mp ht with rfl | hxs
            · exact ⟨k0, List.mem_cons_self .., hk0⟩
            · obtain ⟨k', hk', hchk'⟩ := ihx ks0 hck t hxs
              exact ⟨k', List.mem_cons_of_mem _ hk', hchk'⟩
    obtain ⟨k, _, hk_chk⟩ := hkids_ex (filterHit (bitOf cell) alive) kids hkids m hm_hitA
    exact checkCert_sound L hL hF0 hF1 t10 t11 h_t1 k (filterDisj m alive) (m :: chosen)
      (List.nodup_cons.mpr ⟨hm_notC, hnd⟩)
      (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | huc
        · exact ⟨L 0 p, hk_ge, rfl⟩
        · exact h_sub u huc)
      (fun k' hk' hnotC' => by
        have hne_m : transMask L hL 0 k' ≠ m := fun heq => hnotC' (heq ▸ List.mem_cons_self ..)
        have hnotC : transMask L hL 0 k' ∉ chosen := fun hmem => hnotC' (List.mem_cons_of_mem _ hmem)
        have hne_k : L 0 p ≠ k' := fun heq => hne_m (congrArg (transMask L hL 0) heq.symm)
        exact mem_filterDisj (h_alive k' hk' hnotC) (transMask_disj L hL 0 hne_k))
      hk_chk

end Conjectures.MolsTen.S3TwoFootprints
