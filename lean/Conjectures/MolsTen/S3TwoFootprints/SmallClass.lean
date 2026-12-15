import Conjectures.MolsTen.S3TwoFootprints.Common

namespace Conjectures.MolsTen.S3TwoFootprints

-- 1. All 9 small-label pairs appear at anchor 0..8
lemma z3Val_pair_surj (a e : Axis) (hae : a ≠ e) (u v : Fin 3) :
    ∃ x : Fin 9, z3Val x a = ⟨u.val, by omega⟩ ∧ z3Val x e = ⟨v.val, by omega⟩ := by
  fin_cases a <;> fin_cases e <;> fin_cases u <;> fin_cases v
  all_goals first | exact False.elim (hae rfl) | decide

lemma small_disjoint (L : Levels) (hV : ValidArray L)
    (p : Point) (hna : ∀ x : Fin 9, p ≠ anchor x)
    (a e : Axis) (hae : a ≠ e)
    (ha : (L a p).val < 3) : ¬ (L e p).val < 3 := by
  intro he
  obtain ⟨x, hxa, hxe⟩ := z3Val_pair_surj a e hae ⟨(L a p).val, ha⟩ ⟨(L e p).val, he⟩
  have h1 : L a (anchor x) = L a p := by
    rw [hV.2.1 x a, hxa]
  have h2 : L e (anchor x) = L e p := by
    rw [hV.2.1 x e, hxe]
  have hp : anchor x = p := (hV.1.2.2 a e hae).1 (Prod.ext h1 h2)
  exact hna x hp.symm

lemma small_disjoint_of_ge3 (L : Levels) (hV : ValidArray L)
    (a e1 e2 : Axis) (he12 : e1 ≠ e2) (p : Point)
    (hge : (L a p).val ≥ 3) (h1 : (L e1 p).val < 3) : ¬ (L e2 p).val < 3 := by
  have hna : ∀ x : Fin 9, p ≠ anchor x := by
    intro x heq
    subst heq
    have hv := hV.2.1 x a
    have hlt : (z3Val x a).val < 3 := by
      fin_cases x <;> fin_cases a <;> decide
    rw [hv] at hge
    omega
  exact small_disjoint L hV p hna e1 e2 he12 h1

-- 2. Missing rows and cols for each (axis, small value)
def ancRows (a : Axis) (v : Fin 3) : List Nat :=
  (List.finRange 9).filterMap fun x =>
    if z3Val x a = ⟨v.val, by omega⟩ then some (anchor x).1.val else none

def ancCols (a : Axis) (v : Fin 3) : List Nat :=
  (List.finRange 9).filterMap fun x =>
    if z3Val x a = ⟨v.val, by omega⟩ then some (anchor x).2.val else none

def missRows (a : Axis) (v : Fin 3) : List Nat :=
  (List.range 10).filter fun r => !(ancRows a v).contains r

def missCols (a : Axis) (v : Fin 3) : List Nat :=
  (List.range 10).filter fun c => !(ancCols a v).contains c

lemma mem_missRows_iff (a : Axis) (v : Fin 3) (r : Label) :
    r.val ∈ missRows a v ↔ ∀ x : Fin 9, z3Val x a = ⟨v.val, by omega⟩ → (anchor x).1 ≠ r := by
  fin_cases a <;> fin_cases v <;> fin_cases r <;> decide

lemma mem_missCols_iff (a : Axis) (v : Fin 3) (c : Label) :
    c.val ∈ missCols a v ↔ ∀ x : Fin 9, z3Val x a = ⟨v.val, by omega⟩ → (anchor x).2 ≠ c := by
  fin_cases a <;> fin_cases v <;> fin_cases c <;> decide

-- Non-anchor mask for (L, a, v)
noncomputable def smallMask (L : Levels) (hL : IsArray L) (a : Axis) (v : Fin 3) : Nat :=
  (missRows a v).foldl (fun acc r =>
    if hr : r < 10 then Nat.lor acc (bitOf (r * 10 + (colOf L hL a ⟨v.val, by omega⟩ ⟨r, hr⟩).val))
    else acc) 0

lemma testBit_smallMask (L : Levels) (hV : ValidArray L) (a : Axis) (v : Fin 3) (i : Nat) :
    (smallMask L hV.1 a v).testBit i = true ↔
      ∃ p : Point, cellIdx p = i ∧ (∀ x : Fin 9, p ≠ anchor x) ∧ L a p = ⟨v.val, by omega⟩ := by
  have hfold : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (fun acc r =>
        if hr : r < 10 then Nat.lor acc (bitOf (r * 10 + (colOf L hV.1 a ⟨v.val, by omega⟩ ⟨r, hr⟩).val))
        else acc) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ r ∈ l, ∃ hr : r < 10, r * 10 + (colOf L hV.1 a ⟨v.val, by omega⟩ ⟨r, hr⟩).val = i := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons r rs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      by_cases hr : r < 10
      · rw [dif_pos hr, testBit_nlor, Bool.or_eq_true, bitOf, Nat.testBit_two_pow, decide_eq_true_eq]
        simp only [List.mem_cons]
        constructor
        · rintro ((hacc | hri) | ⟨r', hr', hr'lt, heq⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨r, Or.inl rfl, hr, hri⟩
          · exact Or.inr ⟨r', Or.inr hr', hr'lt, heq⟩
        · rintro (hacc | ⟨r', rfl | hr', hr'lt, heq⟩)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr heq)
          · exact Or.inr ⟨r', hr', hr'lt, heq⟩
      · rw [dif_neg hr]
        simp only [List.mem_cons]
        constructor
        · rintro (hacc | ⟨r', hr', hr'lt, heq⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨r', Or.inr hr', hr'lt, heq⟩
        · rintro (hacc | ⟨r', rfl | hr', hr'lt, heq⟩)
          · exact Or.inl hacc
          · exact False.elim (hr hr'lt)
          · exact Or.inr ⟨r', hr', hr'lt, heq⟩
  unfold smallMask
  rw [hfold]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨r, hrm, hr, hi⟩
    let c := colOf L hV.1 a ⟨v.val, by omega⟩ ⟨r, hr⟩
    refine ⟨(⟨r, hr⟩, c), hi, ?_, colOf_spec L hV.1 a ⟨v.val, by omega⟩ ⟨r, hr⟩⟩
    intro x heq
    have hxval : z3Val x a = ⟨v.val, by omega⟩ := by
      rw [← hV.2.1 x a, ← heq]
      exact colOf_spec L hV.1 a ⟨v.val, by omega⟩ ⟨r, hr⟩
    have hneq := (mem_missRows_iff a v ⟨r, hr⟩).mp hrm x hxval
    exact hneq (congrArg Prod.fst heq.symm)
  · rintro ⟨⟨r, c⟩, hi, hna, hval⟩
    have hc : c = colOf L hV.1 a ⟨v.val, by omega⟩ r := (eq_colOf_iff L hV.1 a ⟨v.val, by omega⟩ r c).mpr hval
    refine ⟨r.val, ?_, r.isLt, ?_⟩
    · rw [mem_missRows_iff]
      intro x hxv hr_eq
      have hxL : L a (anchor x) = L a (r, c) := by
        rw [hV.2.1 x a, hxv, hval]
      have hp_eq : anchor x = (r, c) :=
        (hV.1.1 a).1 (Prod.ext hr_eq hxL)
      exact hna x hp_eq.symm
    · rw [← hc]; exact hi

-- Matching enumerator for 7 rows -> 7 cols inside an allowed cell mask
def enumMatchAux (availMask : Nat) (cols : List Nat) :
    List Nat → Nat → Nat → List Nat
  | [], _, cur => [cur]
  | r :: rs, colMask, cur =>
    cols.flatMap fun c =>
      let idx := r * 10 + c
      if Nat.beq (Nat.land colMask (bitOf c)) 0 &&
         !Nat.beq (Nat.land availMask (bitOf idx)) 0 then
        enumMatchAux availMask cols rs (Nat.lor colMask (bitOf c)) (Nat.lor cur (bitOf idx))
      else []

def enumMatch (availMask : Nat) (a : Axis) (v : Fin 3) : List Nat :=
  enumMatchAux availMask (missCols a v) (missRows a v) 0 0

lemma mem_enumMatchAux_of_valid
    (availMask : Nat) (cols : List Nat) (col : Nat → Nat)
    (rows : List Nat) (colMask cur : Nat)
    (h_col_in : ∀ r ∈ rows, col r ∈ cols)
    (h_avail : ∀ r ∈ rows, availMask.testBit (r * 10 + col r) = true)
    (h_col_disj : ∀ r ∈ rows, colMask.testBit (col r) = false)
    (h_col_inj : (rows.map col).Nodup) :
    rows.foldl (fun acc r => Nat.lor acc (bitOf (r * 10 + col r))) cur ∈
      enumMatchAux availMask cols rows colMask cur := by
  induction rows generalizing colMask cur with
  | nil => simp [enumMatchAux]
  | cons r rs ih =>
    simp only [List.foldl_cons, enumMatchAux, List.mem_flatMap]
    refine ⟨col r, h_col_in r (List.mem_cons_self ..), ?_⟩
    have hc_f : colMask.testBit (col r) = false := h_col_disj r (List.mem_cons_self ..)
    have ha_t : availMask.testBit (r * 10 + col r) = true := h_avail r (List.mem_cons_self ..)
    rw [land_bitOf_eq_zero_iff, land_bitOf_eq_zero_iff, hc_f, ha_t]
    simp only [Bool.not_false, Bool.not_true, Bool.and_self, ↓reduceIte]
    rw [List.map_cons, List.nodup_cons] at h_col_inj
    apply ih
    · exact fun r' hr' => h_col_in r' (List.mem_cons_of_mem _ hr')
    · exact fun r' hr' => h_avail r' (List.mem_cons_of_mem _ hr')
    · intro r' hr'
      rw [testBit_nlor, h_col_disj r' (List.mem_cons_of_mem _ hr'), bitOf, Nat.testBit_two_pow]
      have hne : col r ≠ col r' := fun heq => h_col_inj.1 (List.mem_map.mpr ⟨r', hr', heq.symm⟩)
      simp [hne]
    · exact h_col_inj.2

lemma smallMask_mem_enumMatch (L : Levels) (hV : ValidArray L)
    (a : Axis) (v : Fin 3) (availMask : Nat)
    (h_avail : ∀ p : Point, (∀ x : Fin 9, p ≠ anchor x) → L a p = ⟨v.val, by omega⟩ →
      availMask.testBit (cellIdx p) = true) :
    smallMask L hV.1 a v ∈ enumMatch availMask a v := by
  let col : Nat → Nat := fun r =>
    if hr : r < 10 then (colOf L hV.1 a ⟨v.val, by omega⟩ ⟨r, hr⟩).val else 0
  have hrm_lt : ∀ r ∈ missRows a v, r < 10 := by
    intro r hr
    unfold missRows at hr
    exact List.mem_range.mp (List.mem_filter.mp hr).1
  have hrm_nd : (missRows a v).Nodup := by
    unfold missRows
    exact (List.nodup_range (n := 10)).filter _
  have h_eq : (missRows a v).foldl (fun acc r => Nat.lor acc (bitOf (r * 10 + col r))) 0 =
      smallMask L hV.1 a v := by
    unfold smallMask
    have hgen : ∀ (l : List Nat) (acc : Nat), (∀ r ∈ l, r < 10) →
        l.foldl (fun acc r => Nat.lor acc (bitOf (r * 10 + col r))) acc =
        l.foldl (fun acc r =>
          if hr : r < 10 then Nat.lor acc (bitOf (r * 10 + (colOf L hV.1 a ⟨v.val, by omega⟩ ⟨r, hr⟩).val))
          else acc) acc := by
      intro l
      induction l with
      | nil => intro acc _; rfl
      | cons r rs ih =>
        intro acc hlt
        have hr : r < 10 := hlt r (List.mem_cons_self ..)
        simp only [List.foldl_cons, dif_pos hr]
        have hcr : col r = (colOf L hV.1 a ⟨v.val, by omega⟩ ⟨r, hr⟩).val := by simp [col, hr]
        rw [hcr]
        exact ih _ (fun r' hr' => hlt r' (List.mem_cons_of_mem _ hr'))
    exact hgen (missRows a v) 0 hrm_lt
  rw [← h_eq]
  unfold enumMatch
  apply mem_enumMatchAux_of_valid availMask (missCols a v) col (missRows a v) 0 0
  · intro r hr
    have hlt := hrm_lt r hr
    simp only [col, dif_pos hlt]
    rw [mem_missCols_iff]
    intro x hxv hc_eq
    have hxL : L a (anchor x) = L a (⟨r, hlt⟩, colOf L hV.1 a ⟨v.val, by omega⟩ ⟨r, hlt⟩) := by
      rw [hV.2.1 x a, hxv, colOf_spec L hV.1 a ⟨v.val, by omega⟩ ⟨r, hlt⟩]
    have hp_eq : anchor x = (⟨r, hlt⟩, colOf L hV.1 a ⟨v.val, by omega⟩ ⟨r, hlt⟩) :=
      (hV.1.2.1 a).1 (Prod.ext hc_eq hxL)
    exact (mem_missRows_iff a v ⟨r, hlt⟩).mp hr x hxv (congrArg Prod.fst hp_eq)
  · intro r hr
    have hlt := hrm_lt r hr
    simp only [col, dif_pos hlt]
    let p : Point := (⟨r, hlt⟩, colOf L hV.1 a ⟨v.val, by omega⟩ ⟨r, hlt⟩)
    have hna : ∀ x : Fin 9, p ≠ anchor x := by
      intro x heq
      have hxv : z3Val x a = ⟨v.val, by omega⟩ := by
        rw [← hV.2.1 x a, ← heq]; exact colOf_spec L hV.1 a ⟨v.val, by omega⟩ ⟨r, hlt⟩
      exact (mem_missRows_iff a v ⟨r, hlt⟩).mp hr x hxv (congrArg Prod.fst heq.symm)
    exact h_avail p hna (colOf_spec L hV.1 a ⟨v.val, by omega⟩ ⟨r, hlt⟩)
  · intro r _; simp
  · rw [List.nodup_map_iff_inj_on hrm_nd]
    intro r1 hr1 r2 hr2 heq
    have hlt1 := hrm_lt r1 hr1
    have hlt2 := hrm_lt r2 hr2
    simp only [col, dif_pos hlt1, dif_pos hlt2] at heq
    have := colOf_inj L hV.1 a ⟨v.val, by omega⟩ (Fin.ext heq)
    exact congrArg Fin.val this

-- Concrete masks and enumeration of small triples!
def ancMask : Nat := listMask (List.ofFn anchor)
def p0Mask : Nat := listMask p0
def p1Mask : Nat := listMask p1
def old2Mask : Nat := listMask old2
def forb0Mask : Nat := Nat.lor ancMask p0Mask
def forb1Mask : Nat := Nat.lor ancMask p1Mask
def forb0Lit : Nat := 554776677437683721898444278019
def forb1Lit : Nat := 47709145963797497984345049729
lemma forb0Lit_eq : forb0Lit = forb0Mask := rfl
lemma forb1Lit_eq : forb1Lit = forb1Mask := rfl
def avail2Mask : Nat :=
  let used := Nat.lor ancMask (Nat.lor p0Mask p1Mask)
  (List.range 100).foldl (fun acc i =>
    if Nat.beq (Nat.land used (bitOf i)) 0 then Nat.lor acc (bitOf i) else acc) 0

def enumTriples (availMask : Nat) (a : Axis) (exclUnion : Option Nat) : List (Nat × Nat × Nat) :=
  let m0s := enumMatch availMask a 0
  let m1s := enumMatch availMask a 1
  let m2s := enumMatch availMask a 2
  m0s.flatMap fun m0 =>
    m1s.flatMap fun m1 =>
      if Nat.beq (Nat.land m0 m1) 0 then
        let m01 := Nat.lor m0 m1
        m2s.filterMap fun m2 =>
          if Nat.beq (Nat.land m01 m2) 0 then
            let u := Nat.lor m01 m2
            match exclUnion with
            | none => some (m0, m1, m2)
            | some bad => if Nat.beq u bad then none else some (m0, m1, m2)
          else none
      else []

lemma smallTriple_mem_enumTriples (L : Levels) (hV : ValidArray L)
    (a : Axis) (availMask : Nat) (exclUnion : Option Nat)
    (h_avail : ∀ (v : Fin 3) (p : Point), (∀ x : Fin 9, p ≠ anchor x) →
      L a p = ⟨v.val, by omega⟩ → availMask.testBit (cellIdx p) = true)
    (h_excl : ∀ bad, exclUnion = some bad →
      Nat.lor (Nat.lor (smallMask L hV.1 a 0) (smallMask L hV.1 a 1)) (smallMask L hV.1 a 2) ≠ bad) :
    (smallMask L hV.1 a 0, smallMask L hV.1 a 1, smallMask L hV.1 a 2) ∈
      enumTriples availMask a exclUnion := by
  let m0 := smallMask L hV.1 a 0
  let m1 := smallMask L hV.1 a 1
  let m2 := smallMask L hV.1 a 2
  have hm0 : m0 ∈ enumMatch availMask a 0 := smallMask_mem_enumMatch L hV a 0 availMask (h_avail 0)
  have hm1 : m1 ∈ enumMatch availMask a 1 := smallMask_mem_enumMatch L hV a 1 availMask (h_avail 1)
  have hm2 : m2 ∈ enumMatch availMask a 2 := smallMask_mem_enumMatch L hV a 2 availMask (h_avail 2)
  have hd01 : Nat.beq (Nat.land m0 m1) 0 = true := by
    rw [land_eq_zero_iff]
    intro i h0
    cases h1 : m1.testBit i
    · rfl
    · rw [testBit_smallMask L hV a 0 i] at h0
      rw [testBit_smallMask L hV a 1 i] at h1
      obtain ⟨p0', hp0, _, hv0⟩ := h0
      obtain ⟨p1', hp1, _, hv1⟩ := h1
      have hp := cellIdx_inj (hp0.trans hp1.symm)
      subst hp
      have : (0 : Label) = 1 := hv0.symm.trans hv1
      cases this
  have hd012 : Nat.beq (Nat.land (Nat.lor m0 m1) m2) 0 = true := by
    rw [land_eq_zero_iff]
    intro i h01
    cases h2 : m2.testBit i
    · rfl
    · rw [testBit_nlor, Bool.or_eq_true] at h01
      rw [testBit_smallMask L hV a 2 i] at h2
      obtain ⟨p2', hp2, _, hv2⟩ := h2
      rcases h01 with h0 | h1
      · rw [testBit_smallMask L hV a 0 i] at h0
        obtain ⟨p0', hp0, _, hv0⟩ := h0
        have hp := cellIdx_inj (hp0.trans hp2.symm)
        subst hp
        have : (0 : Label) = 2 := hv0.symm.trans hv2
        cases this
      · rw [testBit_smallMask L hV a 1 i] at h1
        obtain ⟨p1', hp1, _, hv1⟩ := h1
        have hp := cellIdx_inj (hp1.trans hp2.symm)
        subst hp
        have : (1 : Label) = 2 := hv1.symm.trans hv2
        cases this
  unfold enumTriples
  rw [List.mem_flatMap]
  refine ⟨m0, hm0, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨m1, hm1, ?_⟩
  rw [hd01]
  simp only [↓reduceIte, List.mem_filterMap]
  refine ⟨m2, hm2, ?_⟩
  rw [hd012]
  simp only [↓reduceIte]
  cases hex : exclUnion with
  | none => rfl
  | some bad =>
    dsimp only
    have hne := h_excl bad hex
    rw [(nbeq_eq_false _ _).mpr hne]
    rfl

-- Classification of small triples for axes 0, 1, 2
def s0List : List (Nat × Nat × Nat) := enumTriples p0Mask 0 none
def s1List : List (Nat × Nat × Nat) := enumTriples p1Mask 1 none
def s2List : List (Nat × Nat × Nat) := enumTriples avail2Mask 2 (some old2Mask)

lemma small0_mem_s0List (L : Levels) (hV : ValidArray L) :
    (smallMask L hV.1 0 0, smallMask L hV.1 0 1, smallMask L hV.1 0 2) ∈ s0List := by
  apply smallTriple_mem_enumTriples L hV 0 p0Mask none
  · intro v p hna hval
    have hp0 : p ∈ p0 := (hV.2.2.1 p).mp ⟨hna, by rw [hval]; exact v.isLt⟩
    exact (testBit_listMask p0 (cellIdx p)).mpr ⟨p, hp0, rfl⟩
  · intro _ h; cases h

lemma small1_mem_s1List (L : Levels) (hV : ValidArray L) :
    (smallMask L hV.1 1 0, smallMask L hV.1 1 1, smallMask L hV.1 1 2) ∈ s1List := by
  apply smallTriple_mem_enumTriples L hV 1 p1Mask none
  · intro v p hna hval
    have hp1 : p ∈ p1 := (hV.2.2.2.1 p).mp ⟨hna, by rw [hval]; exact v.isLt⟩
    exact (testBit_listMask p1 (cellIdx p)).mpr ⟨p, hp1, rfl⟩
  · intro _ h; cases h

lemma small2_mem_s2List (L : Levels) (hV : ValidArray L) :
    (smallMask L hV.1 2 0, smallMask L hV.1 2 1, smallMask L hV.1 2 2) ∈ s2List := by
  apply smallTriple_mem_enumTriples L hV 2 avail2Mask (some old2Mask)
  · intro v p hna hval
    unfold avail2Mask
    rw [testBit_req_fold]
    right
    refine ⟨List.mem_range.mpr (cellIdx_lt p), ?_⟩
    cases h : (Nat.lor ancMask (Nat.lor p0Mask p1Mask)).testBit (cellIdx p)
    · rfl
    · rw [testBit_nlor, Bool.or_eq_true, testBit_nlor, Bool.or_eq_true] at h
      rcases h with ha | (hp0 | hp1)
      · rw [ancMask, testBit_listMask] at ha
        obtain ⟨q, hq, hi⟩ := ha
        have hpq := cellIdx_inj hi
        subst hpq
        obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hq
        exact False.elim (hna x rfl)
      · rw [p0Mask, testBit_listMask] at hp0
        obtain ⟨q, hq, hi⟩ := hp0
        have hpq := cellIdx_inj hi
        subst hpq
        have hlt0 : (L 0 q).val < 3 := ((hV.2.2.1 q).mpr hq).2
        have hlt2 : (L 2 q).val < 3 := by rw [hval]; exact v.isLt
        exact False.elim (small_disjoint L hV q hna 0 2 (by decide) hlt0 hlt2)
      · rw [p1Mask, testBit_listMask] at hp1
        obtain ⟨q, hq, hi⟩ := hp1
        have hpq := cellIdx_inj hi
        subst hpq
        have hlt1 : (L 1 q).val < 3 := ((hV.2.2.2.1 q).mpr hq).2
        have hlt2 : (L 2 q).val < 3 := by rw [hval]; exact v.isLt
        exact False.elim (small_disjoint L hV q hna 1 2 (by decide) hlt1 hlt2)
  · intro bad hbad heq
    cases hbad
    apply hV.2.2.2.2
    intro p
    have hbit := congrArg (fun n => n.testBit (cellIdx p)) heq
    have hiff := Bool.eq_iff_iff.mp hbit
    rw [testBit_nlor, testBit_nlor, Bool.or_eq_true, Bool.or_eq_true,
        testBit_smallMask L hV 2 0, testBit_smallMask L hV 2 1, testBit_smallMask L hV 2 2,
        old2Mask, testBit_listMask] at hiff
    constructor
    · rintro ⟨hna, hlt⟩
      have hcases : L 2 p = 0 ∨ L 2 p = 1 ∨ L 2 p = 2 := by
        have : (L 2 p).val = 0 ∨ (L 2 p).val = 1 ∨ (L 2 p).val = 2 := by omega
        rcases this with h0 | h1 | h2
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Fin.ext h2))
      have hlhs : (∃ q, cellIdx q = cellIdx p ∧ (∀ x, q ≠ anchor x) ∧ L 2 q = 0) ∨
                  (∃ q, cellIdx q = cellIdx p ∧ (∀ x, q ≠ anchor x) ∧ L 2 q = 1) ∨
                  (∃ q, cellIdx q = cellIdx p ∧ (∀ x, q ≠ anchor x) ∧ L 2 q = 2) := by
        rcases hcases with h0 | h1 | h2
        · exact Or.inl ⟨p, rfl, hna, h0⟩
        · exact Or.inr (Or.inl ⟨p, rfl, hna, h1⟩)
        · exact Or.inr (Or.inr ⟨p, rfl, hna, h2⟩)
      have hrhs : ∃ q ∈ old2, cellIdx q = cellIdx p := by
        rcases hlhs with h0 | h1 | h2
        · exact hiff.mp (Or.inl (Or.inl h0))
        · exact hiff.mp (Or.inl (Or.inr h1))
        · exact hiff.mp (Or.inr h2)
      obtain ⟨q, hq, hi⟩ := hrhs
      exact cellIdx_inj hi ▸ hq
    · intro hp
      have hlhs := hiff.mpr ⟨p, hp, rfl⟩
      rcases hlhs with (⟨q, hi, hna, hv⟩ | ⟨q, hi, hna, hv⟩) | ⟨q, hi, hna, hv⟩
      · have := cellIdx_inj hi; subst this; exact ⟨hna, by rw [hv]; decide⟩
      · have := cellIdx_inj hi; subst this; exact ⟨hna, by rw [hv]; decide⟩
      · have := cellIdx_inj hi; subst this; exact ⟨hna, by rw [hv]; decide⟩

-- Helper: forb0Mask and forb1Mask satisfy h_forb
lemma forb0Mask_spec (L : Levels) (hV : ValidArray L) (p : Point)
    (h : forb0Mask.testBit (cellIdx p) = true) : (L 0 p).val < 3 := by
  unfold forb0Mask at h
  rw [testBit_nlor, Bool.or_eq_true, ancMask, p0Mask, testBit_listMask, testBit_listMask] at h
  rcases h with ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩
  · have := cellIdx_inj hi; subst this
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hq
    rw [hV.2.1 x 0]
    fin_cases x <;> decide
  · have := cellIdx_inj hi; subst this
    exact ((hV.2.2.1 q).mpr hq).2

lemma forb1Mask_spec (L : Levels) (hV : ValidArray L) (p : Point)
    (h : forb1Mask.testBit (cellIdx p) = true) : (L 1 p).val < 3 := by
  unfold forb1Mask at h
  rw [testBit_nlor, Bool.or_eq_true, ancMask, p1Mask, testBit_listMask, testBit_listMask] at h
  rcases h with ⟨q, hq, hi⟩ | ⟨q, hq, hi⟩
  · have := cellIdx_inj hi; subst this
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hq
    rw [hV.2.1 x 1]
    fin_cases x <;> decide
  · have := cellIdx_inj hi; subst this
    exact ((hV.2.2.2.1 q).mpr hq).2

lemma smallMask_spec_of_ge3 (L : Levels) (hV : ValidArray L)
    (a e : Axis) (v : Fin 3) (p : Point) (hge : (L a p).val ≥ 3) :
    (smallMask L hV.1 e v).testBit (cellIdx p) = true ↔ L e p = ⟨v.val, by omega⟩ := by
  rw [testBit_smallMask L hV e v (cellIdx p)]
  have hna : ∀ x : Fin 9, p ≠ anchor x := by
    intro x heq
    subst heq
    have hv := hV.2.1 x a
    have hlt : (z3Val x a).val < 3 := by fin_cases x <;> fin_cases a <;> decide
    rw [hv] at hge
    omega
  constructor
  · rintro ⟨q, hi, _, hq⟩; exact cellIdx_inj hi ▸ hq
  · intro hv; exact ⟨p, rfl, hna, hv⟩

-- Master case killer: given fixed small triples for axis 1 & axis 2, and the 2 options for axis 0,
-- if checkCert returns true on the enumerated transversal lists, then False!
theorem kill_case
    (L : Levels) (hV : ValidArray L)
    (s0a s0b s1t s2t : Nat × Nat × Nat)
    (h_s0 : (smallMask L hV.1 0 0, smallMask L hV.1 0 1, smallMask L hV.1 0 2) = s0a ∨
            (smallMask L hV.1 0 0, smallMask L hV.1 0 1, smallMask L hV.1 0 2) = s0b)
    (h_s1 : (smallMask L hV.1 1 0, smallMask L hV.1 1 1, smallMask L hV.1 1 2) = s1t)
    (h_s2 : (smallMask L hV.1 2 0, smallMask L hV.1 2 1, smallMask L hV.1 2 2) = s2t)
    (t0 t10 t11 : List Nat) (cert : Cert)
    (ht0 : checkTagFirst forb0Lit s1t.1 s1t.2.1 s1t.2.2 s2t.1 s2t.2.1 s2t.2.2 t0 = true)
    (ht10 : checkTagFirst forb1Lit s0a.1 s0a.2.1 s0a.2.2 s2t.1 s2t.2.1 s2t.2.2 t10 = true)
    (ht11 : checkTagFirst forb1Lit s0b.1 s0b.2.1 s0b.2.2 s2t.1 s2t.2.1 s2t.2.2 t11 = true)
    (hchk : checkCert t10 t11 t0 [] cert = true) : False := by
  rw [forb0Lit_eq] at ht0
  rw [forb1Lit_eq] at ht10 ht11
  have hm10 : s1t.1 = smallMask L hV.1 1 0 := (congrArg Prod.fst h_s1).symm
  have hm11 : s1t.2.1 = smallMask L hV.1 1 1 := (congrArg (fun x => x.2.1) h_s1).symm
  have hm12 : s1t.2.2 = smallMask L hV.1 1 2 := (congrArg (fun x => x.2.2) h_s1).symm
  have hm20 : s2t.1 = smallMask L hV.1 2 0 := (congrArg Prod.fst h_s2).symm
  have hm21 : s2t.2.1 = smallMask L hV.1 2 1 := (congrArg (fun x => x.2.1) h_s2).symm
  have hm22 : s2t.2.2 = smallMask L hV.1 2 2 := (congrArg (fun x => x.2.2) h_s2).symm
  have h_alive0 : ∀ k : Label, 3 ≤ k.val → transMask L hV.1 0 k ∈ t0 := by
    intro k hk
    rw [hm10, hm11, hm12, hm20, hm21, hm22] at ht0
    exact mem_of_checkTagFirst_of_array L hV.1 0 1 2 (by decide) (by decide)
      forb0Mask _ _ _ _ _ _ k hk (forb0Mask_spec L hV)
      (smallMask_spec_of_ge3 L hV 0 1 0) (smallMask_spec_of_ge3 L hV 0 1 1) (smallMask_spec_of_ge3 L hV 0 1 2)
      (smallMask_spec_of_ge3 L hV 0 2 0) (smallMask_spec_of_ge3 L hV 0 2 1) (smallMask_spec_of_ge3 L hV 0 2 2)
      (small_disjoint_of_ge3 L hV 0 1 2 (by decide)) t0 ht0
  have h_t1 : (∀ k : Label, 3 ≤ k.val → transMask L hV.1 1 k ∈ t10) ∨
              (∀ k : Label, 3 ≤ k.val → transMask L hV.1 1 k ∈ t11) := by
    rcases h_s0 with hs0a | hs0b
    · left
      have hm00 : s0a.1 = smallMask L hV.1 0 0 := (congrArg Prod.fst hs0a).symm
      have hm01 : s0a.2.1 = smallMask L hV.1 0 1 := (congrArg (fun x => x.2.1) hs0a).symm
      have hm02 : s0a.2.2 = smallMask L hV.1 0 2 := (congrArg (fun x => x.2.2) hs0a).symm
      intro k hk
      rw [hm00, hm01, hm02, hm20, hm21, hm22] at ht10
      exact mem_of_checkTagFirst_of_array L hV.1 1 0 2 (by decide) (by decide)
        forb1Mask _ _ _ _ _ _ k hk (forb1Mask_spec L hV)
        (smallMask_spec_of_ge3 L hV 1 0 0) (smallMask_spec_of_ge3 L hV 1 0 1) (smallMask_spec_of_ge3 L hV 1 0 2)
        (smallMask_spec_of_ge3 L hV 1 2 0) (smallMask_spec_of_ge3 L hV 1 2 1) (smallMask_spec_of_ge3 L hV 1 2 2)
        (small_disjoint_of_ge3 L hV 1 0 2 (by decide)) t10 ht10
    · right
      have hm00 : s0b.1 = smallMask L hV.1 0 0 := (congrArg Prod.fst hs0b).symm
      have hm01 : s0b.2.1 = smallMask L hV.1 0 1 := (congrArg (fun x => x.2.1) hs0b).symm
      have hm02 : s0b.2.2 = smallMask L hV.1 0 2 := (congrArg (fun x => x.2.2) hs0b).symm
      intro k hk
      rw [hm00, hm01, hm02, hm20, hm21, hm22] at ht11
      exact mem_of_checkTagFirst_of_array L hV.1 1 0 2 (by decide) (by decide)
        forb1Mask _ _ _ _ _ _ k hk (forb1Mask_spec L hV)
        (smallMask_spec_of_ge3 L hV 1 0 0) (smallMask_spec_of_ge3 L hV 1 0 1) (smallMask_spec_of_ge3 L hV 1 0 2)
        (smallMask_spec_of_ge3 L hV 1 2 0) (smallMask_spec_of_ge3 L hV 1 2 1) (smallMask_spec_of_ge3 L hV 1 2 2)
        (small_disjoint_of_ge3 L hV 1 0 2 (by decide)) t11 ht11
  exact checkCert_sound L hV.1 hV.2.2.1 hV.2.2.2.1 t10 t11 h_t1 cert t0 []
    List.nodup_nil (fun _ h => by cases h) (fun k hk _ => h_alive0 k hk) hchk

end Conjectures.MolsTen.S3TwoFootprints
