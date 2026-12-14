import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo01


/-!
Erdős 188, §§5–6: a sufficient finite obstruction for a dual physical index.
This is a finite sign lemma, NOT the geometric claim. All tables reduce
inside the kernel. The table implementation follows EightMixedFull.lean.
-/
namespace Erdos188.Pure

def full (d : Nat) : Nat := (1 <<< (2^d)) - 1

theorem full_bit (d x : Nat) : (full d).testBit x = decide (x < 2^d) := by
  simp [full, Nat.shiftLeft_eq]

/-- All assignments of d Boolean variables in parallel. -/
def column : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, j =>
    if j = d then full d <<< (2^d)
    else
      let c := column d j
      c ||| (c <<< (2^d))

theorem column_bit (d j x : Nat) :
    (column d j).testBit x = (decide (x < 2^d) && x.testBit j) := by
  induction d generalizing x with
  | zero =>
    by_cases h : x = 0
    · subst x; simp [column]
    · have : ¬ x < 1 := by omega
      simp [column, this]
  | succ d ih =>
    have hd : 2^(d+1) = 2^d + (2^d : Nat) := by rw [Nat.pow_succ]; omega
    rw [column]
    by_cases e : j = d
    · subst j
      rw [ite_eq_left rfl, Nat.testBit_shiftLeft, full_bit]
      by_cases h : x < 2^(d+1)
      · by_cases b : x < 2^d
        · simp [h, Nat.not_le.mpr b, Nat.testBit_lt_two_pow b]
        · have h₁ := Nat.le_of_not_gt b
          have h₂ : x - 2^d < 2^d := by omega
          simp [h, h₁, h₂, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h₁ h]
      · have h₂ : ¬ x - 2^d < 2^d := by omega
        simp [h,h₂]
    · rw [ite_eq_right e, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
      by_cases h : x < 2^(d+1)
      · by_cases b : x < 2^d
        · simp [h,b,Nat.not_le.mpr b]
        · have h₁ := Nat.le_of_not_gt b
          have h₂ : x - 2^d < 2^d := by omega
          simp only [h, b, h₁, h₂, decide_true, decide_false, Bool.false_and,
             Bool.true_and, Bool.false_or]
          rcases Nat.lt_or_gt_of_ne e with lt | gt
          · have h₃ := Nat.testBit_two_pow_add_gt lt (x - 2^d)
            rw [Nat.add_sub_of_le h₁] at h₃
            exact h₃.symm
          · have hj := Nat.pow_le_pow_right (n:=2) (by decide) gt
            rw [Nat.testBit_lt_two_pow (show x - 2^d < 2^j by omega)]
            rw [Nat.testBit_lt_two_pow (show x < 2^j by omega)]
      · have r : ¬ x < 2^d := by omega
        have h₂ : ¬ x - 2^d < 2^d := by omega
        simp [r,h,h₂]


/-- A Boolean predicate and, provably, all its 2^16 values. -/
structure Rule where
  holds : Nat → Bool
  table : Nat
  sound : ∀ x, x < 2^16 → table.testBit x = holds x

namespace Rule
def atom (j : Nat) : Rule :=
  ⟨fun x => x.testBit j, column 16 j, by
    intro x h
    rw [column_bit]
    simp only [h, decide_true, Bool.true_and]⟩
def yes : Rule := ⟨fun _ => true, full 16, by intro x h; simp only [full_bit, h, decide_true]⟩
def no : Rule := ⟨fun _ => false, 0, by intro x _; simp⟩
def neg (f : Rule) : Rule :=
  ⟨fun x => !(f.holds x), f.table ^^^ full 16, by
    intro x h
    simp only [Nat.testBit_xor, full_bit, f.sound x h, h, decide_true, Bool.xor_true]⟩
def meet (f g : Rule) : Rule :=
  ⟨fun x => f.holds x && g.holds x, f.table &&& g.table, by
    intro x h
    simp only [Nat.testBit_and, f.sound x h, g.sound x h]⟩
def join (f g : Rule) : Rule :=
  ⟨fun x => f.holds x || g.holds x, f.table ||| g.table, by
    intro x h
    simp only [Nat.testBit_or, f.sound x h, g.sound x h]⟩
def all {α : Type} (l : List α) (f : α → Rule) : Rule :=
  l.foldr (fun i z => meet (f i) z) yes
def any {α : Type} (l : List α) (f : α → Rule) : Rule :=
  l.foldr (fun i z => join (f i) z) no
end Rule

theorem Rule.all_iff {α : Type} (l : List α) (f : α → Rule) (x : Nat) :
    (Rule.all l f).holds x = true ↔ ∀ a ∈ l, (f a).holds x = true := by
  induction l with
  | nil => simp [Rule.all, Rule.yes]
  | cons a l ih =>
    change ((f a).holds x && (Rule.all l f).holds x) = true ↔ _
    simp only [Bool.and_eq_true, ih, List.forall_mem_cons]

theorem Rule.any_iff {α : Type} (l : List α) (f : α → Rule) (x : Nat) :
    (Rule.any l f).holds x = true ↔ ∃ a ∈ l, (f a).holds x = true := by
  induction l with
  | nil => simp [Rule.any, Rule.no]
  | cons a l ih =>
    change ((f a).holds x || (Rule.any l f).holds x) = true ↔ _
    simp [ih, List.mem_cons, or_and_right, exists_or]

/-- False = negative and true = positive. For a normal, either order can be used. -/
def signs : List Bool := [false, true]

def retained (c : Nat) := [0,1,2,3].filter (· != c)

def idx (n : Bool) (i : Nat) (s : Bool) : Nat :=
  (if n then 8 else 0) + 2*i + (if s then 1 else 0)

def loc (n : Bool) (i : Nat) (s : Bool) : Rule := Rule.atom (idx n i s)

def hit (n : Bool) (i : Nat) : Rule := (loc n i false).join (loc n i true)

def singleMiddle := Rule.all [1,2] fun i => ((hit false i).meet (hit true i)).neg

/-- A zero-slope nonzero direction, or a common nonzero slope of either
sign with no two weak constraints in the wrong order for that slope. -/
def arm (t : List Nat) : Rule :=
  let flat := Rule.any signs fun n => Rule.any signs fun s =>
    Rule.all t fun j => (loc n j s).neg
  let tilt := Rule.any signs fun up => Rule.all signs fun n =>
    Rule.all t fun i => Rule.all t fun j =>
      if i < j then ((loc n i up).meet (loc n j (!up))).neg else Rule.yes
  flat.join tilt

def arms (c : Nat) : Rule := Rule.all (retained c) fun d => arm (retained d)

/-- (k,l,r) with k distinct from c and l,r the remaining two in order. -/
def choices (c : Nat) : List (Nat × Nat × Nat) :=
  if c == 0 then [(1,2,3),(2,1,3),(3,1,2)] else [(0,2,3),(2,0,3),(3,0,2)]

def altElse (c : Nat) (n : Bool) := Rule.any signs fun t =>
  ((loc (!n) (if c == 0 then 1 else 0) t).meet (loc (!n) 2 (!t))).meet (loc (!n) 3 t)

def extra (c k : Nat) (n s : Bool) : Rule :=
  if c == 0 && k != 1 then
    (loc (!n) 0 (!s)).join (if k == 2 then loc n 3 (!s) else loc (!n) 3 s)
  else Rule.yes

def opposed (c : Nat) (n s : Bool) : Rule :=
  Rule.any (choices c) fun p =>
    let (k,l,r) := p
    let t := if c > k then s else !s
    (((loc n k (!s)).meet (loc (!n) l t)).meet (loc (!n) r (!t))).meet (extra c k n s)

def side (c : Nat) (n : Bool) : Rule := Rule.any signs fun s =>
  (loc n c s).meet ((altElse c n).join (opposed c n s))

def test (c : Nat) : Rule :=
  (((arms c).meet (side c false)).meet (side c true)).meet
    (if c == 0 then singleMiddle else Rule.yes)

theorem no_table : (test 0).table = 0 ∧ (test 1).table = 0 := by decide +kernel

theorem no_dual (c x : Nat) (hc : c ≤ 1) (hx : x < 2^16) : (test c).holds x = false := by
  rw [← (test c).sound x hx]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
  · rw [no_table.1, Nat.zero_testBit]
  · rw [no_table.2, Nat.zero_testBit]

/-! A predicate-level formulation: no bit or truth-table encodings. -/

abbrev Mask := Bool → Nat → Bool → Prop

/-- A nonzero affine velocity meets the following necessary conditions:
  at slope zero one sign is absent altogether for one normal; at nonzero
  slope the rising sign cannot precede the falling sign on either normal. -/
def Movable (R : Mask) (T : List Nat) : Prop :=
  (∃ n s, ∀ j ∈ T, ¬ R n j s) ∨
  (∃ up : Bool, ∀ n, ∀ i ∈ T, ∀ j ∈ T, i < j → ¬(R n i up ∧ R n j (!up)))

def NoInteriorDual (R : Mask) : Prop :=
  ∀ i ∈ [1,2], ∀ s t, R false i s → R true i t → False

def SideWitness (R : Mask) (c : Nat) (n : Bool) : Prop :=
  ∃ s, R n c s ∧
   ((∃ t, R (!n) (if c = 0 then 1 else 0) t ∧ R (!n) 2 (!t) ∧ R (!n) 3 t) ∨
    (∃ k l r, k < 4 ∧ l < r ∧ r < 4 ∧ c ≠ k ∧ c ≠ l ∧ c ≠ r ∧ k ≠ l ∧ k ≠ r ∧
       R n k (!s) ∧
       R (!n) l (if c > k then s else !s) ∧ R (!n) r (!(if c > k then s else !s)) ∧
       (c = 0 → k ≠ 1 → R (!n) 0 (!s) ∨
         (if k = 2 then R n 3 (!s) else R (!n) 3 s))))

theorem bit_encode (f : Nat → Bool) (d : Nat) :
    ∃ x < 2^d, ∀ j < d, x.testBit j = f j := by
  induction d with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ d ih =>
    obtain ⟨x,hx,hf⟩ := ih
    have hd : 2^(d+1) = 2^d + (2^d : Nat) := by rw [Nat.pow_succ]; omega
    cases he : f d with
    | false =>
      refine ⟨x, by omega, ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le (show j ≤ d by omega) with rfl|lt
      · exact (Nat.testBit_lt_two_pow hx).trans he.symm
      · exact hf j lt
    | true =>
      refine ⟨2^d+x, by omega, ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le (show j ≤ d by omega) with rfl|lt
      · exact (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
          (show 2^j ≤ 2^j+x by omega) (by omega)).trans he.symm
      · exact (Nat.testBit_two_pow_add_gt lt x).trans (hf j lt)

def Models (x : Nat) (R : Mask) :=
  ∀ n j s, j < 4 → ((loc n j s).holds x = true ↔ R n j s)

theorem encoding (R : Mask) : ∃ x < 2^16, Models x R := by
  classical
  let f : Nat → Bool := fun k => decide (∃ n i s, i < 4 ∧ idx n i s = k ∧ R n i s)
  obtain ⟨x,hx,hf⟩ := bit_encode f 16
  refine ⟨x,hx,?_⟩
  intro n j s hj
  change x.testBit (idx n j s) = true ↔ _
  rw [hf _ (by unfold idx; split <;> split <;> omega)]
  simp only [f, decide_eq_true_eq]
  constructor
  · rintro ⟨m,i,u,hi,eq,h⟩
    have he : m = n ∧ i = j ∧ u = s := by
      cases m <;> cases n <;> cases u <;> cases s <;> simp [idx] at eq ⊢ <;> omega
    rw [←he.1, ←he.2.1, ←he.2.2]
    exact h
  · exact fun h => ⟨n,j,s,hj,rfl,h⟩

theorem bmem (s : Bool) : s ∈ signs := by cases s <;> simp [signs]

theorem retained_lt {d i : Nat} (hi : i ∈ retained d) : i < 4 := by
  simp [retained] at hi
  omega

theorem Rule.yes_holds (x : Nat) : Rule.yes.holds x = true := rfl

theorem Rule.meet_iff (f g : Rule) (x : Nat) :
    (f.meet g).holds x = true ↔ f.holds x = true ∧ g.holds x = true := by simp [Rule.meet]

theorem Rule.join_iff (f g : Rule) (x : Nat) :
    (f.join g).holds x = true ↔ f.holds x = true ∨ g.holds x = true := by simp [Rule.join]

theorem Rule.neg_iff (f : Rule) (x : Nat) :
    f.neg.holds x = true ↔ ¬ f.holds x = true := by simp [Rule.neg]

theorem movable_test {x d : Nat} {R : Mask} (enc : Models x R)
    (motion : Movable R (retained d)) : (arm (retained d)).holds x = true := by
  simp only [arm, Rule.join_iff, Rule.any_iff, Rule.all_iff, Rule.neg_iff]
  rcases motion with ⟨n,s,h⟩ | ⟨up,h⟩
  · refine Or.inl ⟨n,bmem n,s,bmem s,?_⟩
    intro j hj
    exact mt (enc n j s (retained_lt hj)).mp (h j hj)
  · refine Or.inr ⟨up,bmem up,?_⟩
    intro n _ i hi j hj
    split
    · rename_i lt
      rw [Rule.neg_iff, Rule.meet_iff, enc n i up (retained_lt hi), enc n j (!up) (retained_lt hj)]
      exact h n i hi j hj lt
    · rfl


theorem middle_test {x : Nat} {R : Mask} (enc : Models x R) (h : NoInteriorDual R) :
    singleMiddle.holds x = true := by
  apply (Rule.all_iff _ _ _).mpr
  intro i hi
  have lt : i < 4 := by simp at hi; omega
  simp only [Rule.neg_iff, Rule.meet_iff, hit, Rule.join_iff, enc _ i _ lt]
  rintro ⟨hf,ht⟩
  rcases hf with hf|hf <;> rcases ht with ht|ht <;> exact h i hi _ _ hf ht

theorem chosen {c k l r : Nat} (hc : c ≤ 1) (hk : k < 4) (hl : l < r) (hr : r < 4)
    (ck : c ≠ k) (cl : c ≠ l) (cr : c ≠ r) (kl : k ≠ l) (kr : k ≠ r) :
    (k,l,r) ∈ choices c := by
  unfold choices
  split <;> simp_all <;> omega

theorem witness_test {x c : Nat} {R : Mask} (enc : Models x R)
    (hc : c ≤ 1) {n : Bool} (h : SideWitness R c n) :
    (side c n).holds x = true := by
  obtain ⟨s,cs,h⟩ := h
  apply (Rule.any_iff _ _ _).mpr
  refine ⟨s,bmem s,?_⟩
  rw [Rule.meet_iff, Rule.join_iff, enc n c s (by omega)]
  refine ⟨cs, ?_⟩
  rcases h with ⟨t,h₁,h₂,h₃⟩ | ⟨k,l,r,hk,hl,hr,ck,cl,cr,kl,kr,hs,ht,hu,he⟩
  · left
    apply (Rule.any_iff _ _ _).mpr
    refine ⟨t,bmem t,?_⟩
    rw [Rule.meet_iff, Rule.meet_iff, enc _ _ _ (by split <;> decide),
      enc _ 2 _ (by decide), enc _ 3 _ (by decide)]
    simpa using And.intro (And.intro h₁ h₂) h₃
  · right
    apply (Rule.any_iff _ _ _).mpr
    refine ⟨(k,l,r),chosen hc hk hl hr ck cl cr kl kr,?_⟩
    dsimp only
    rw [Rule.meet_iff, Rule.meet_iff, Rule.meet_iff,
      enc _ k _ hk, enc _ l _ (by omega), enc _ r _ hr]
    refine ⟨⟨⟨hs,ht⟩,hu⟩, ?_⟩
    unfold extra
    split
    · rename_i hcond
      simp at hcond
      have h' := he hcond.1 hcond.2
      rw [Rule.join_iff, enc _ 0 _ (by decide)]
      by_cases e : k = 2
      · subst k
        simpa [enc _ 3 _ (by decide)] using h'
      · simpa [e, enc _ 3 _ (by decide)] using h'
    · rfl

/-- No mask satisfies the three necessary conditions at a dual mark. -/
theorem pure_projection (R : Mask) (c : Nat) (hc : c ≤ 1)
    (hm : c = 0 → NoInteriorDual R) (hs : ∀ n, SideWitness R c n)
    (ha : ∀ d ∈ retained c, Movable R (retained d)) : False := by
  obtain ⟨x,hx,enc⟩ := encoding R
  have good : (test c).holds x = true := by
    unfold test
    rw [Rule.meet_iff, Rule.meet_iff, Rule.meet_iff]
    refine ⟨⟨⟨?_,witness_test enc hc (hs false)⟩,witness_test enc hc (hs true)⟩,?_⟩
    · exact (Rule.all_iff _ _ _).mpr fun d hd => movable_test enc (ha d hd)
    · split
      · rename_i h
        exact middle_test enc (hm (by simpa using h))
      · rfl
  rw [no_dual c x hc hx] at good
  contradiction


/-! Single-side reduction, checked independently on each 16-bit mask. -/
def marks : List Nat := [0,1,2,3]
def lft (d : Nat) : Nat := if d = 0 then 1 else 0
def mid (d : Nat) : Nat := if d ≤ 1 then 2 else 1
def rgt (d : Nat) : Nat := if d = 3 then 2 else 3

def alternatingRule (n : Bool) (d : Nat) : Rule :=
  Rule.any signs fun s =>
    ((loc n (lft d) s).meet (loc n (mid d) (!s))).meet (loc n (rgt d) s)

def notAlternating (c : Nat) : Rule :=
  Rule.all (retained c) fun d => Rule.all signs fun n => (alternatingRule n d).neg

def flatTests : Rule := Rule.all signs fun n => Rule.all signs fun s =>
  (Rule.any marks fun j => loc n j s).join
    (Rule.any marks fun d => Rule.all (retained d) fun j => hit (!n) j)

def tiltedTests : Rule := Rule.all signs fun h => Rule.any signs fun n =>
  Rule.all marks fun r => Rule.any marks fun j =>
    if j = r then Rule.no else loc n j ((decide (j < r)) == h)

def shape : Rule := Rule.all signs fun n =>
  ((hit n 0).meet (hit (!n) 1)).neg.join
    (Rule.any marks fun i => (hit false i).meet (hit true i))

def sideAssumptions (c : Nat) : Rule :=
  (((((arms c).meet (notAlternating c)).meet flatTests).meet tiltedTests).meet shape).meet
    (if c == 0 then singleMiddle else Rule.yes)

def violation (c : Nat) : Rule :=
  (sideAssumptions c).meet (Rule.any signs fun n => (hit n c).meet (side c n).neg)

theorem side_table : (violation 0).table = 0 ∧ (violation 1).table = 0 := by
  decide +kernel

def Has (T : Mask) (n : Bool) (j : Nat) := ∃ s, T n j s
def Dual (T : Mask) (j : Nat) := Has T false j ∧ Has T true j
def Alternates (T : Mask) (n : Bool) (d : Nat) :=
  ∃ s, T n (lft d) s ∧ T n (mid d) (!s) ∧ T n (rgt d) s

/-- If a normal lacks one sign, its opposite normal occupies at least three marks. -/
def FlatProbes (T : Mask) :=
  ∀ n s, (∃ i < 4, T n i s) ∨ (∃ d < 4, ∀ i ∈ retained d, Has T (!n) i)

/-- Each direction of slope has a normal surviving every possible root. -/
def TiltProbes (T : Mask) :=
  ∀ h : Bool, ∃ n, ∀ r < 4, ∃ j < 4, j ≠ r ∧ T n j ((decide (j < r)) == h)

/-- On a side with no dual mark, the first two normal types must agree. -/
def InOrder (T : Mask) :=
  ∀ n, Has T n 0 → Has T (!n) 1 → ∃ i < 4, Dual T i

theorem in_marks {i : Nat} : i ∈ marks ↔ i < 4 := by simp [marks]; omega

theorem hit_iff {x : Nat} {T : Mask} (enc : Models x T) (n : Bool)
    {i : Nat} (lt : i < 4) : (hit n i).holds x = true ↔ Has T n i := by
  rw [hit, Rule.join_iff, enc n i false lt, enc n i true lt]
  constructor
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨s,hs⟩
    cases s
    · exact .inl hs
    · exact .inr hs

theorem alt_iff {x : Nat} {T : Mask} (enc : Models x T) (n : Bool)
    (d : Nat) : (alternatingRule n d).holds x = true ↔ Alternates T n d := by
  have a : lft d < 4 := by unfold lft; split <;> decide
  have b : mid d < 4 := by unfold mid; split <;> decide
  have c : rgt d < 4 := by unfold rgt; split <;> decide
  simp only [alternatingRule, Rule.any_iff, Rule.meet_iff, enc n _ _ a,
    enc n _ _ b, enc n _ _ c, bmem, true_and, Alternates, and_assoc]

theorem probes_test {x c : Nat} {T : Mask} (enc : Models x T)
    (hm : c = 0 → NoInteriorDual T)
    (ha : ∀ d ∈ retained c, Movable T (retained d))
    (hn : ∀ d ∈ retained c, ∀ n, ¬ Alternates T n d)
    (hflat : FlatProbes T) (htilt : TiltProbes T) (ho : InOrder T) :
    (sideAssumptions c).holds x = true := by
  unfold sideAssumptions
  simp only [Rule.meet_iff]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · exact (Rule.all_iff _ _ _).mpr fun d hd => movable_test enc (ha d hd)
  · simp only [notAlternating, Rule.all_iff, Rule.neg_iff, alt_iff enc, bmem]
    exact fun d hd n _ => hn d hd n
  · simp only [flatTests, Rule.all_iff, Rule.any_iff, Rule.join_iff, in_marks, bmem]
    intro n _ s _
    rcases hflat n s with ⟨j,hj,h⟩ | ⟨d,hd,h⟩
    · exact Or.inl ⟨j,hj,(enc n j s hj).mpr h⟩
    · exact Or.inr ⟨d,hd,fun j hj => (hit_iff enc _ (retained_lt hj)).mpr (h j hj)⟩
  · simp only [tiltedTests, Rule.all_iff, Rule.any_iff, in_marks, bmem, true_and]
    intro h _
    obtain ⟨n,hn⟩ := htilt h
    refine ⟨n, ?_⟩
    intro r hr
    obtain ⟨j,hj,hne,hv⟩ := hn r hr
    refine ⟨j,hj,?_⟩
    rw [ite_eq_right hne, enc _ _ _ hj]
    exact hv
  · simp only [shape, Rule.all_iff, Rule.any_iff, Rule.join_iff, Rule.neg_iff,
      Rule.meet_iff, in_marks, hit_iff enc _ (show 0 < 4 by decide),
      hit_iff enc _ (show 1 < 4 by decide)]
    intro n _
    by_cases p : Has T n 0 ∧ Has T (!n) 1
    · obtain ⟨i,hi,hu,hv⟩ := ho n p.1 p.2
      exact Or.inr ⟨i,hi,(hit_iff enc _ hi).mpr hu,(hit_iff enc _ hi).mpr hv⟩
    · exact Or.inl p
  · split
    · rename_i h
      exact middle_test enc (hm (by simpa using h))
    · rfl


theorem from_choices {c k l r : Nat} (hc : c ≤ 1) (h : (k,l,r) ∈ choices c) :
    k < 4 ∧ l < r ∧ r < 4 ∧ c ≠ k ∧ c ≠ l ∧ c ≠ r ∧ k ≠ l ∧ k ≠ r := by
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
    simp [choices] at h <;> rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem reduction {c : Nat} {T : Mask} (hc : c ≤ 1)
    (hm : c = 0 → NoInteriorDual T)
    (ha : ∀ d ∈ retained c, Movable T (retained d))
    (hn : ∀ d ∈ retained c, ∀ n, ¬ Alternates T n d)
    (hflat : FlatProbes T) (htilt : TiltProbes T) (ho : InOrder T)
    {n : Bool} (has : Has T n c) : SideWitness T c n := by
  obtain ⟨x,hx,enc⟩ := encoding T
  have h : (side c n).holds x = true := by
    have no : (violation c).holds x = false := by
      rw [← (violation c).sound x hx]
      rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
      · rw [side_table.1, Nat.zero_testBit]
      · rw [side_table.2, Nat.zero_testBit]
    apply Classical.byContradiction
    intro bad
    have hitbad : (violation c).holds x = true := by
      apply (Rule.meet_iff _ _ _).mpr
      refine ⟨probes_test enc hm ha hn hflat htilt ho,?_⟩
      apply (Rule.any_iff _ _ _).mpr
      refine ⟨n,bmem n,?_⟩
      rw [Rule.meet_iff, Rule.neg_iff, hit_iff enc _ (by omega)]
      exact ⟨has,bad⟩
    rw [no] at hitbad
    contradiction
  obtain ⟨s,_,p⟩ := (Rule.any_iff _ _ _).mp h
  rw [Rule.meet_iff, Rule.join_iff, enc n c s (by omega)] at p
  refine ⟨s,p.1,?_⟩
  rcases p.2 with h'|h'
  · obtain ⟨t,_,ht⟩ := (Rule.any_iff _ _ _).mp h'
    rw [Rule.meet_iff, Rule.meet_iff, enc _ _ _ (by split <;> decide),
      enc _ 2 _ (by decide), enc _ 3 _ (by decide)] at ht
    left
    exact ⟨t,by simpa using ht.1.1,ht.1.2,ht.2⟩
  · obtain ⟨⟨k,l,r⟩,hk,ht⟩ := (Rule.any_iff _ _ _).mp h'
    obtain ⟨lk,lr,rt,ck,cl,cr,kl,kr⟩ := from_choices hc hk
    dsimp only at ht
    rw [Rule.meet_iff, Rule.meet_iff, Rule.meet_iff, enc _ k _ lk, enc _ l _ (by omega),
      enc _ r _ rt] at ht
    right
    refine ⟨k,l,r,lk,lr,rt,ck,cl,cr,kl,kr,ht.1.1.1,ht.1.1.2,ht.1.2,?_⟩
    intro hz hne
    have he := ht.2
    unfold extra at he
    rw [ite_eq_left (by simp [hz,hne]), Rule.join_iff, enc _ 0 _ (by decide)] at he
    by_cases e : k = 2
    · subst k
      simpa [enc _ 3 _ (by decide)] using he
    · simpa [e,enc _ 3 _ (by decide)] using he

theorem SideWitness.weaken {T R : Mask} {c : Nat} {n : Bool}
    (h : SideWitness T c n) (incl : ∀ m j s, T m j s → R m j s) : SideWitness R c n := by
  obtain ⟨s,hs,h⟩ := h
  refine ⟨s,incl _ _ _ hs,?_⟩
  rcases h with ⟨t,p,q,r⟩ | ⟨k,l,r,hk,hl,hr,ck,cl,cr,kl,kr,p,q,u,w⟩
  · exact Or.inl ⟨t,incl _ _ _ p,incl _ _ _ q,incl _ _ _ r⟩
  · right
    refine ⟨k,l,r,hk,hl,hr,ck,cl,cr,kl,kr,incl _ _ _ p,incl _ _ _ q,incl _ _ _ u,?_⟩
    intro hz hne
    rcases w hz hne with a | b
    · exact Or.inl (incl _ _ _ a)
    · right
      split at b <;> split <;> first | exact incl _ _ _ b | contradiction

theorem Movable.restrict {T R : Mask} {t : List Nat}
    (h : Movable R t) (incl : ∀ m j s, T m j s → R m j s) : Movable T t := by
  rcases h with ⟨n,s,no⟩ | ⟨up,hv⟩
  · exact Or.inl ⟨n,s,fun i hi => mt (incl _ _ _) (no i hi)⟩
  · exact Or.inr ⟨up,fun n i hi j hj lt p => hv n i hi j hj lt
      ⟨incl _ _ _ p.1,incl _ _ _ p.2⟩⟩

/-- The two signs at each mark pooled across the two sides. -/
abbrev PairMask := Bool → Mask
def pool (U : PairMask) : Mask := fun n j s => ∃ e, U e n j s

theorem pair_obstruction (U : PairMask) (c : Nat) (hc : c ≤ 1)
    (hm : c = 0 → NoInteriorDual (pool U))
    (dual : Dual (pool U) c) (ha : ∀ d ∈ retained c, Movable (pool U) (retained d))
    (hn : ∀ e, ∀ d ∈ retained c, ∀ n, ¬ Alternates (U e) n d)
    (hflat : ∀ e, FlatProbes (U e)) (htilt : ∀ e, TiltProbes (U e))
    (ho : ∀ e, InOrder (U e)) : False := by
  apply pure_projection _ c hc hm _ ha
  intro n
  have hs : Has (pool U) n c := by cases n; exact dual.1; exact dual.2
  obtain ⟨s,e,he⟩ := hs
  have incl : ∀ m j t, U e m j t → pool U m j t := fun _ _ _ h => ⟨e,h⟩
  have middle : c = 0 → NoInteriorDual (U e) := by
    intro hz i hi p q hp hq
    exact hm hz i hi p q (incl _ _ _ hp) (incl _ _ _ hq)
  exact (reduction hc middle (fun d hd => (ha d hd).restrict incl) (hn e)
    (hflat e) (htilt e) (ho e) (n := n) ⟨s,he⟩).weaken incl


/-! Circular contact laws. Only their finite consequences are used here. -/

/-- Without a mark carrying both normals on this side, the type pattern
    must be constant on each of the blocks 01, 23. -/
def Shape (T : Mask) :=
  (∃ i < 4, Dual T i) ∨
  ∃ a b, ∀ n, (Has T n 0 ↔ n = a) ∧ (Has T n 1 ↔ n = a) ∧
    (Has T n 2 ↔ n = b) ∧ (Has T n 3 ↔ n = b)

/-- Every alternating triple retaining c has the circular-arm consequences:
    interior omission, forced opposite-side signs, contacts bracketing d. -/
def MirrorLaw (U : PairMask) (c : Nat) :=
  ∀ e n, ∀ d ∈ retained c, Alternates (U e) n d →
    (d = 1 ∨ d = 2) ∧
    (∀ j ∈ retained d, ∀ s, U (!e) n j s → s = e) ∧
    ∃ η, U (!e) (!n) d (!η) ∧
      (∀ j ∈ retained d, ∀ s, pool U (!n) j s → s = η) ∧
      (∃ i < d, U (!e) (!n) i η) ∧ (∃ j < 4, d < j ∧ U (!e) (!n) j η)

theorem Shape.ordered {T : Mask} (shapeOK : Shape T) : InOrder T := by
  intro n h0 h1
  rcases shapeOK with h | ⟨a,b,h⟩
  · exact h
  · have eq : n = (!n) := ((h n).1.mp h0).trans ((h (!n)).2.1.mp h1).symm
    cases n <;> contradiction

theorem separate {R : Mask} (hm : NoInteriorDual R) {j : Nat} (hj : j = 1 ∨ j = 2)
    (n : Bool) (hn : Has R n j) (hb : Has R (!n) j) : False := by
  obtain ⟨s,p⟩ := hn
  obtain ⟨t,q⟩ := hb
  have mem : j ∈ [1,2] := by simpa using hj
  cases n
  · exact hm j mem s t p q
  · exact hm j mem t s q p

theorem has_normal {R : Mask} (h : Dual R 0) (n : Bool) : Has R n 0 := by
  cases n; exact h.1; exact h.2

theorem pool_has {U : PairMask} {e n : Bool} {j : Nat} :
    Has (U e) n j → Has (pool U) n j := by
  rintro ⟨s,p⟩
  exact ⟨s,e,p⟩

theorem end_extra {U : PairMask} {e n : Bool} (sh : Shape (U e))
    (hm : NoInteriorDual (pool U)) (p : Has (U e) n 0) (q : Has (U e) n 3)
    {d : Nat} (hd : d = 1 ∨ d = 2) (hr : Has (pool U) (!n) d) :
    Has (U e) (!n) 0 ∨ Has (U e) (!n) 3 := by
  rcases sh with ⟨i,hi,u,v⟩ | ⟨a,b,h⟩
  · rcases (show i = 0 ∨ i = 3 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|h
    · left; cases n; exact v; exact u
    · right; cases n; exact v; exact u
    · exact False.elim (separate hm h false (pool_has u) (pool_has v))
  · have hr' : Has (U e) n d := by
      rcases hd with rfl|rfl
      · exact (h n).2.1.mpr ((h n).1.mp p)
      · exact (h n).2.2.1.mpr ((h n).2.2.2.mp q)
    exact False.elim (separate hm hd n (pool_has hr') hr)

def Opp (R : Mask) (T : List Nat) (n s : Bool) :=
  ∃ i ∈ T, ∃ j ∈ T, i < j ∧ R n i s ∧ R n j (!s)

theorem opp_blocks {R : Mask} {T : List Nat} {n s t : Bool} (v : Movable R T)
    (pa : Opp R T n s) (pb : Opp R T (!n) t)
    (ordered : ∀ up, ∃ m, Opp R T m up) : False := by
  rcases v with ⟨m,r,flat⟩ | ⟨up,tilt⟩
  · have never {w : Bool} (p : Opp R T m w) : False := by
      obtain ⟨i,hi,j,hj,_,a,b⟩ := p
      by_cases eq : w = r
      · exact flat i hi (eq ▸ a)
      · have eq' : (!w) = r := by cases w <;> cases r <;> first | rfl | contradiction
        exact flat j hj (eq' ▸ b)
    by_cases eq : n = m
    · subst n; exact never pa
    · have eq' : (!n) = m := by cases n <;> cases m <;> first | rfl | contradiction
      rw [eq'] at pb
      exact never pb
  · obtain ⟨m,i,hi,j,hj,lt,a,b⟩ := ordered up
    exact tilt m i hi j hj lt ⟨a,b⟩

theorem no_inner_alternation {U : PairMask} (du : Dual (pool U) 1)
    (ha : ∀ d ∈ retained 1, Movable (pool U) (retained d)) (law : MirrorLaw U 1)
    (e : Bool) (d : Nat) (hd : d ∈ retained 1) (n : Bool) :
    ¬ Alternates (U e) n d := by
  intro alt
  obtain ⟨hd',_,η,md,uniq,_,j,hj,hj',mj⟩ := law e n d hd alt
  have dn : d ≠ 1 := by simp [retained] at hd; omega
  have de : d = 2 := by omega
  subst d
  have je : j = 3 := by omega
  subst j
  obtain ⟨s,_,nk,n3⟩ := alt
  have hh : Has (pool U) (!n) 1 := by cases n; exact du.2; exact du.1
  obtain ⟨v,hv⟩ := hh
  have ve : v = η := uniq 1 (by decide) v hv
  subst v
  have pa : Opp (pool U) (retained 0) n (!s) := by
    refine ⟨1,by decide,3,by decide,by decide,⟨e,nk⟩,?_⟩
    rw [Bool.not_not]
    exact ⟨e,n3⟩
  have pb : Opp (pool U) (retained 0) (!n) η :=
    ⟨1,by decide,2,by decide,by decide,hv,⟨!e,md⟩⟩
  have pc : Opp (pool U) (retained 0) (!n) (!η) := by
    refine ⟨2,by decide,3,by decide,by decide,⟨!e,md⟩,?_⟩
    rw [Bool.not_not]
    exact ⟨!e,mj⟩
  apply opp_blocks (ha 0 (by decide)) pa pb
  intro up
  refine ⟨!n,?_⟩
  cases η <;> cases up <;> first | exact pb | exact pc


/-- Here an endpoint-retaining alternate triple is 0,k,3. -/
def Edge (T : Mask) (n : Bool) (k : Nat) (s : Bool) :=
  T n 0 s ∧ T n k (!s) ∧ T n 3 s

def InteriorPair (k d : Nat) := (k = 1 ∧ d = 2) ∨ (k = 2 ∧ d = 1)

theorem InteriorPair.swap {k d : Nat} (h : InteriorPair k d) : InteriorPair d k := by
  unfold InteriorPair at *
  omega

theorem InteriorPair.second {k d : Nat} (h : InteriorPair k d) : d = 1 ∨ d = 2 := by
  unfold InteriorPair at h
  omega

theorem InteriorPair.in_list {k d : Nat} (h : InteriorPair k d) : d ∈ retained 0 := by
  rcases h.second with rfl|rfl <;> decide

theorem Edge.alternates {T : Mask} {n s : Bool} {k d : Nat}
    (h : Edge T n k s) (pair : InteriorPair k d) : Alternates T n d := by
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨s,h⟩

theorem end_opposite {U : PairMask} (hm : NoInteriorDual (pool U)) (law : MirrorLaw U 0)
    {e n s : Bool} {k d : Nat} (pair : InteriorPair k d) (ha : Edge (U e) n k s) :
    ∃ t, Edge (U (!e)) (!n) d t := by
  obtain ⟨_,_,η,md,_,⟨i,hi,mi⟩,j,hj,hj',mj⟩ :=
    law e n d pair.in_list (ha.alternates pair)
  have no : ¬ (U (!e)) (!n) k η := by
    intro m
    exact separate hm pair.swap.second n ⟨!s,e,ha.2.1⟩ ⟨η,!e,m⟩
  have ne : i ≠ k := fun eq => no (eq ▸ mi)
  have ne' : j ≠ k := fun eq => no (eq ▸ mj)
  unfold InteriorPair at pair
  have ie : i = 0 := by omega
  have je : j = 3 := by omega
  subst i
  subst j
  exact ⟨η,mi,md,mj⟩

/-- The opposite side has an extra normal at one endpoint, forcing s=e.
    The first arm fixes that sign there; the second locks all endpoint
    contacts of this normal, on both sides, to a common sign. -/
theorem end_sign {U : PairMask} (hm : NoInteriorDual (pool U)) (law : MirrorLaw U 0)
    (sh : ∀ e, Shape (U e)) {e n s t : Bool} {k d : Nat} (pair : InteriorPair k d)
    (ha : Edge (U e) n k s) (hb : Edge (U (!e)) (!n) d t) : s = e := by
  have extra : Has (U (!e)) n 0 ∨ Has (U (!e)) n 3 := by
    have help : Has (pool U) (!(!n)) k := by
      rw [Bool.not_not]
      exact ⟨!s,e,ha.2.1⟩
    have h := end_extra (sh (!e)) hm ⟨t,hb.1⟩ ⟨t,hb.2.2⟩ pair.swap.second help
    rwa [Bool.not_not] at h
  obtain ⟨_,fixed,_⟩ := law e n d pair.in_list (ha.alternates pair)
  obtain ⟨_,_,η,_,locked,_⟩ := law (!e) (!n) k pair.swap.in_list (hb.alternates pair.swap)
  rw [Bool.not_not] at locked
  have k0 : 0 ∈ retained k := by rcases pair.swap.second with rfl|rfl <;> decide
  have d0 : 0 ∈ retained d := by rcases pair.second with rfl|rfl <;> decide
  have k3 : 3 ∈ retained k := by rcases pair.swap.second with rfl|rfl <;> decide
  have d3 : 3 ∈ retained d := by rcases pair.second with rfl|rfl <;> decide
  have se := locked 0 k0 s ⟨e,ha.1⟩
  rcases extra with ⟨u,h0⟩ | ⟨u,h3⟩
  · exact se.trans ((locked 0 k0 u ⟨!e,h0⟩).symm.trans (fixed 0 d0 u h0))
  · exact se.trans ((locked 3 k3 u ⟨!e,h3⟩).symm.trans (fixed 3 d3 u h3))

theorem no_end_alternation {U : PairMask} (hm : NoInteriorDual (pool U))
    (ha : ∀ d ∈ retained 0, Movable (pool U) (retained d))
    (law : MirrorLaw U 0) (sh : ∀ e, Shape (U e))
    (e : Bool) (d : Nat) (hd : d ∈ retained 0) (n : Bool) :
    ¬ Alternates (U e) n d := by
  intro alt
  have di := (law e n d hd alt).1
  let k := mid d
  have pair : InteriorPair k d := by
    rcases di with rfl|rfl
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
  obtain ⟨s,hs⟩ := alt
  have pa : Edge (U e) n k s := by rcases di with rfl|rfl <;> exact hs
  obtain ⟨t,pb⟩ := end_opposite hm law pair pa
  have se : s = e := end_sign hm law sh pair pa pb
  have te : t = (!e) := by
    have ha' : Edge (U (!(!e))) (!(!n)) k s := by simpa using pa
    exact end_sign hm law sh pair.swap pb ha'
  subst s
  subst t
  have ki := pair.swap.second
  have ka : k ∈ retained 3 := by simp [retained]; omega
  have da : d ∈ retained 3 := by simp [retained]; omega
  have p : Opp (pool U) (retained 3) n e :=
    ⟨0,by decide,k,ka,by omega,⟨e,pa.1⟩,⟨e,pa.2.1⟩⟩
  have q : Opp (pool U) (retained 3) (!n) (!e) :=
    ⟨0,by decide,d,da,by omega,⟨!e,pb.1⟩,⟨!e,pb.2.1⟩⟩
  apply opp_blocks (ha 3 (by decide)) p q
  intro up
  cases e <;> cases up <;> first | exact ⟨n,p⟩ | exact ⟨!n,q⟩

/-- The weak motion version of the two-sided sign lemma. -/
theorem pure_pair (U : PairMask) (c : Nat) (hc : c ≤ 1)
    (hm : c = 0 → NoInteriorDual (pool U))
    (dual : Dual (pool U) c) (ha : ∀ d ∈ retained c, Movable (pool U) (retained d))
    (law : MirrorLaw U c) (hflat : ∀ e, FlatProbes (U e))
    (htilt : ∀ e, TiltProbes (U e)) (sh : ∀ e, Shape (U e)) : False := by
  apply pair_obstruction U c hc hm dual ha _ hflat htilt (fun e => (sh e).ordered)
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
  · exact no_end_alternation (hm rfl) ha law sh
  · exact no_inner_alternation dual ha law




/-! Reflection of the four mark indices. The two normal names need not
    be swapped: reversing j swaps the intercepts' slope sign instead. -/

def reverseMask (T : Mask) : Mask := fun n j s => T n (3-j) s
def reversePair (U : PairMask) : PairMask := fun e => reverseMask (U e)

theorem kept {j d : Nat} : j ∈ retained d ↔ j < 4 ∧ j ≠ d := by
  simp [retained]
  omega

theorem rev_mem {j d : Nat} (hd : d < 4) (hj : j ∈ retained d) :
    3-j ∈ retained (3-d) := by
  rw [kept] at *
  omega

theorem opp_index {d : Nat} (hd : d < 4) : 3-(3-d) = d := by omega

theorem Shape.reverse {T : Mask} (h : Shape T) : Shape (reverseMask T) := by
  rcases h with ⟨i,hi,h⟩ | ⟨a,b,p⟩
  · left
    refine ⟨3-i,by omega,?_⟩
    change Dual T (3-(3-i))
    rwa [opp_index hi]
  · exact Or.inr ⟨b,a,fun n => ⟨(p n).2.2.2,(p n).2.2.1,(p n).2.1,(p n).1⟩⟩

theorem FlatProbes.reverse {T : Mask} (h : FlatProbes T) : FlatProbes (reverseMask T) := by
  intro n s
  rcases h n s with ⟨j,hj,h⟩ | ⟨d,hd,h⟩
  · left
    refine ⟨3-j,by omega,?_⟩
    unfold reverseMask
    rwa [opp_index hj]
  · right
    refine ⟨3-d,by omega,?_⟩
    intro i hi
    apply h (3-i)
    rw [kept] at *
    omega

theorem TiltProbes.reverse {T : Mask} (h : TiltProbes T) : TiltProbes (reverseMask T) := by
  intro up
  obtain ⟨n,p⟩ := h (!up)
  refine ⟨n,?_⟩
  intro r hr
  obtain ⟨j,hj,ne,q⟩ := p (3-r) (by omega)
  refine ⟨3-j,by omega,by omega,?_⟩
  unfold reverseMask
  rw [opp_index hj]
  have eq : decide (3-j < r) = !decide (j < 3-r) := by
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [eq]
  cases up <;> simpa using q

theorem Alternates.reverse {T : Mask} {n : Bool} {d : Nat} (hd : d < 4)
    (h : Alternates (reverseMask T) n d) : Alternates T n (3-d) := by
  obtain ⟨s,p,q,r⟩ := h
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl|rfl|rfl|rfl <;>
    exact ⟨s,r,q,p⟩

theorem Movable.reverse {T : Mask} {d : Nat} (hd : d < 4)
    (h : Movable T (retained d)) : Movable (reverseMask T) (retained (3-d)) := by
  have kept' : ∀ i ∈ retained (3-d), 3-i ∈ retained d := by
    intro i hi
    rw [kept] at *
    omega
  rcases h with ⟨n,s,f⟩ | ⟨up,h⟩
  · exact Or.inl ⟨n,s,fun i hi => f _ (kept' i hi)⟩
  · right
    refine ⟨!up,?_⟩
    rintro n i hi j hj lt ⟨a,b⟩
    rw [Bool.not_not] at b
    have j4 := retained_lt hj
    exact h n _ (kept' j hj) _ (kept' i hi) (by omega) ⟨b,a⟩

theorem MirrorLaw.reverse {U : PairMask} {c : Nat} (hc : c < 4) (h : MirrorLaw U c) :
    MirrorLaw (reversePair U) (3-c) := by
  intro e n d hd alt
  have d4 := retained_lt hd
  have mem : 3-d ∈ retained c := by rw [kept] at *; omega
  have kept' : ∀ j ∈ retained d, 3-j ∈ retained (3-d) := fun _ hj => rev_mem d4 hj
  obtain ⟨di,fix,η,md,common,⟨i,hi,mi⟩,j,hj,dj,mj⟩ :=
    h e n (3-d) mem (Alternates.reverse d4 alt)
  refine ⟨by omega, fun k hk => fix _ (kept' k hk),η,md,
    fun k hk => common _ (kept' k hk),⟨3-j,by omega,?_⟩,3-i,by omega,by omega,?_⟩
  · unfold reversePair reverseMask
    rwa [opp_index hj]
  · unfold reversePair reverseMask
    rwa [opp_index (show i < 4 by omega)]

structure Admissible (U : PairMask) (c : Nat) : Prop where
  flat : ∀ e, FlatProbes (U e)
  tilt : ∀ e, TiltProbes (U e)
  form : ∀ e, Shape (U e)
  mirror : MirrorLaw U c
  moves : ∀ d ∈ retained c, Movable (pool U) (retained d)

theorem Admissible.reverse {U : PairMask} {c : Nat} (hc : c < 4) (h : Admissible U c) :
    Admissible (reversePair U) (3-c) := by
  refine ⟨fun e => (h.flat e).reverse,fun e => (h.tilt e).reverse,
    fun e => (h.form e).reverse,h.mirror.reverse hc,?_⟩
  intro d hd
  have d4 := retained_lt hd
  have mem : 3-d ∈ retained c := by rw [kept] at *; omega
  have p := (h.moves _ mem).reverse (by omega)
  rw [opp_index d4] at p
  exact p

theorem forbid_one {U : PairMask} (data : Admissible U 1) (h : Dual (pool U) 1) : False :=
  pure_pair U 1 (by decide) (fun hz => by contradiction) h data.moves data.mirror data.flat
    data.tilt data.form

theorem forbid_two {U : PairMask} (data : Admissible U 2) (h : Dual (pool U) 2) : False :=
  forbid_one (U := reversePair U) (data.reverse (by decide)) h

/-- Different dual indices may be realized at unrelated configurations. We
    ask only that their four dual-status bits agree; even the unsigned masks
    may otherwise differ. -/
def Realized (D : Nat → Prop) := ∀ c < 4, D c → ∃ U, Admissible U c ∧
    ∀ j < 4, Dual (pool U) j ↔ D j

theorem no_dual_status {D : Nat → Prop} (data : Realized D) :
    ∀ c < 4, ¬ D c := by
  have no1 : ¬ D 1 := by
    intro h
    obtain ⟨U,p,q⟩ := data _ (by decide) h
    exact forbid_one p ((q _ (by decide)).mpr h)
  have no2 : ¬ D 2 := by
    intro h
    obtain ⟨U,p,q⟩ := data _ (by decide) h
    exact forbid_two p ((q _ (by decide)).mpr h)
  intro c hc h
  obtain ⟨U,p,q⟩ := data c hc h
  have hm : NoInteriorDual (pool U) := by
    intro i hi s t a b
    have ii : i = 1 ∨ i = 2 := by simpa using hi
    have di := (q i (by omega)).mp ⟨⟨s,a⟩,⟨t,b⟩⟩
    rcases ii with rfl|rfl
    · exact no1 di
    · exact no2 di
  have du := (q _ hc).mpr h
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl|rfl|rfl|rfl
  · exact pure_pair U 0 (by decide) (fun _ => hm) du p.moves p.mirror p.flat p.tilt p.form
  · exact no1 h
  · exact no2 h
  · have hm' : NoInteriorDual (pool (reversePair U)) := by
      intro i hi s t a b
      have ii : i = 1 ∨ i = 2 := by simpa using hi
      exact hm (3-i) (by simp; omega) s t a b
    have z := p.reverse (by decide)
    exact pure_pair (reversePair U) 0 (by decide) (fun _ => hm') du
        z.moves z.mirror z.flat z.tilt z.form




/-! From nonzero affine velocities of three arms to the weak tests. -/

section Affine
variable {α : Type} [LT α] [Add α] [OfNat α 0]

/-- `proj A h j` means `A + j h`, implemented by repeated addition. -/
def proj (A h : α) : Nat → α
  | 0 => A
  | j+1 => proj A h j + h

def signOf (s : Bool) (v : α) : Prop := if s then 0 < v else v < 0

/-- Sign law for both actual sides, with separate velocities for separate
    omitted indices d. A strict projection may not oppose any permitted sign. -/
def Compatible (U : PairMask) (c : Nat) (A : Nat → Bool → α) (h : Nat → α) :=
  ∀ d ∈ retained c, ∀ i ∈ retained d, ∀ e n s,
    U e n i s → ¬signOf (!s) (proj (A d n) (h d) i)

def Nonzero (c : Nat) (A : Nat → Bool → α) (h : Nat → α) :=
  ∀ d ∈ retained c, ¬(A d false = 0 ∧ A d true = 0 ∧ h d = 0)

variable [Std.Trichotomous (fun a b : α => a < b)]
  [Trans (fun a b : α => a < b) (fun a b : α => a < b) (fun a b : α => a < b)]

structure AdditionLaw (α : Type) [LT α] [Add α] [OfNat α 0] : Prop where
  zero_right : ∀ a : α, a + 0 = a
  order : ∀ a b t : α, a < b → t + a < t + b

omit [Std.Trichotomous (fun a b : α => a < b)] in
theorem proj_strict (law : AdditionLaw α) {h : α} (a : α) {up : Bool}
    (dir : signOf up h) {i j : Nat} (lt : i < j) :
    if up then proj a h i < proj a h j else proj a h j < proj a h i := by
  have step (k) : if up then proj a h k < proj a h (k+1)
      else proj a h (k+1) < proj a h k := by
    cases up
    · exact (law.zero_right (proj a h k)) ▸
        (show proj a h (k+1) < proj a h k + 0 from law.order h 0 _ dir)
    · exact (law.zero_right (proj a h k)) ▸
        (show proj a h k + 0 < proj a h (k+1) from law.order 0 h _ dir)
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst i; exact step j
    · have p := ih (by omega)
      have q := step j
      cases up
      · exact Std.lt_trans q p
      · exact Std.lt_trans p q

omit [Std.Trichotomous (fun a b : α => a < b)]
    [Trans (fun a b : α => a < b) (fun a b : α => a < b) (fun a b : α => a < b)] in
theorem proj_zero (law : AdditionLaw α) (a : α) (j : Nat) : proj a 0 j = a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [proj,law.zero_right,ih]

omit [Add α] in
theorem split_at_zero {a b : α} (lt : a < b) : a < 0 ∨ 0 < b := by
  rcases Std.lt_trichotomy a 0 with x|x|x
  · exact Or.inl x
  · exact Or.inr (x ▸ lt)
  · exact Or.inr (Std.lt_trans x lt)

omit [Add α] [Trans (fun a b : α => a < b) (fun a b : α => a < b) (fun a b : α => a < b)] in
theorem direction {a : α} (ne : a ≠ 0) : ∃ s, signOf s a := by
  rcases Std.lt_trichotomy a 0 with h|h|h
  · exact ⟨false,h⟩
  · exact (ne h).elim
  · exact ⟨true,h⟩

theorem affine_motion {U : PairMask} {c : Nat} {A : Nat → Bool → α} {h : Nat → α}
    (law : AdditionLaw α) (nz : Nonzero c A h) (ha : Compatible U c A h)
    (d : Nat) (hd : d ∈ retained c) : Movable (pool U) (retained d) := by
  by_cases hz : h d = 0
  · left
    have ne : ∃ n, A d n ≠ 0 := by
      by_cases h₀ : A d false = 0
      · exact ⟨true,fun h₁ => nz d hd ⟨h₀,h₁,hz⟩⟩
      · exact ⟨false,h₀⟩
    obtain ⟨n,hne⟩ := ne
    obtain ⟨s,p⟩ := direction hne
    refine ⟨n,!s,?_⟩
    rintro i hi ⟨e,t⟩
    apply ha d hd i hi e n (!s) t
    rwa [Bool.not_not,hz,proj_zero law]
  · right
    obtain ⟨up,v⟩ := direction hz
    refine ⟨up,?_⟩
    rintro n i hi j hj lt ⟨⟨e,b⟩,⟨f,a⟩⟩
    have p := ha d hd i hi e n up b
    have q := ha d hd j hj f n (!up) a
    rw [Bool.not_not] at q
    have strictly := proj_strict law (A d n) v lt
    cases up
    · exact (split_at_zero (a := proj (A d n) (h d) j)
        (b := proj (A d n) (h d) i) strictly).elim q p
    · exact (split_at_zero (a := proj (A d n) (h d) i)
        (b := proj (A d n) (h d) j) strictly).elim p q

/-- Dual-status exclusion with affine inputs. The status D deliberately
    permits a different point, sign pair and arm data for each dual c. -/
theorem pure_affine (D : Nat → Prop) (law : AdditionLaw α)
    (data : ∀ c < 4, D c → ∃ (U : PairMask) (A : Nat → Bool → α) (h : Nat → α),
      (∀ j < 4, Dual (pool U) j ↔ D j) ∧ Nonzero c A h ∧ Compatible U c A h ∧
      (∀ e, Shape (U e)) ∧ (∀ e, FlatProbes (U e)) ∧
      (∀ e, TiltProbes (U e)) ∧ MirrorLaw U c) :
    ∀ c < 4, ¬ D c := by
  apply no_dual_status
  intro c hc active
  obtain ⟨U,A,h,du,nz,cmp,sh,flat,tilt,mir⟩ := data c hc active
  exact ⟨U,⟨flat,tilt,sh,mir,affine_motion law nz cmp⟩,du⟩
end Affine




/-! ## Strict-distance interfaces for the pure masks

These definitions do not presuppose the full coloring theorem. They
express the exact distance and pinning hypotheses still needed from it.
The tails use only eventual comparisons; no analytic library is needed.
-/
def Tail (P : Nat → Prop) : Prop := ∃ n, ∀ k, n ≤ k → P k

theorem Tail.pick {P : Nat → Prop} (h : Tail P) : ∃ k, P k := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn n (Nat.le_refl _)⟩

theorem Tail.both {P Q : Nat → Prop} (h : Tail P) (g : Tail Q) :
    Tail (fun k => P k ∧ Q k) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨max n m,fun k hk => ⟨hn k (by omega),hm k (by omega)⟩⟩

theorem Tail.map {P Q : Nat → Prop} (h : Tail P) (f : ∀ n, P n → Q n) : Tail Q := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,fun k hk => f k (hn k hk)⟩

theorem tail_all {P : Nat → Nat → Prop} (n : Nat)
    (h : ∀ j < n, Tail (P j)) : Tail (fun k => ∀ j < n, P j k) := by
  induction n with
  | zero => exact ⟨0,fun _ _ j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ n ih =>
    have before := ih (fun j hj => h j (by omega))
    have last := h n (Nat.lt_succ_self _)
    apply (before.both last).map
    intro k hk j hj
    by_cases e : j = n
    · subst j; exact hk.2
    · exact hk.1 _ (by omega)

/-- Each of the two mirror progressions is indexed by the normal name
    and by one of the four physical marks. Window order is supplied separately. -/
structure Frame (X α : Type) where
  dist : X → X → α
  unit : α
  C : X → Prop
  O : X → Prop
  K : Nat → X → Prop
  p : Nat → X
  z : Bool → Bool → Nat → X
  window : (Bool → Nat → X) → Prop

section Metric
variable {X α : Type} [LT α]

def compareAt (u v : α) (short : Bool) := if short then u < v else v < u

/-- A plus sign on the upper side permits only short or equal distances.
    A plus sign on the lower side permits only long or equal distances. -/
def signMask (G : Frame X α) : PairMask := fun e n i s =>
  G.C (G.z e n i) ∧ ∀ x, G.K i x →
    ¬compareAt (G.dist (G.z e n i) x) G.unit (!(e == s))

def actualDual (G : Frame X α) (i : Nat) :=
  (∃ e, G.C (G.z e false i)) ∧ (∃ e, G.C (G.z e true i))

structure Cover (G : Frame X α) : Prop where
  base : ∀ i < 4, G.K i (G.p i)
  openUnit : ∀ z x, G.C z → G.O x → G.dist z x ≠ G.unit
  noStraddle : ∀ i < 4, ∀ z x y, G.C z → G.K i x → G.K i y →
    G.dist z x < G.unit → G.unit < G.dist z y → False
  cover : ∀ Y, G.window Y → ∃ n i, i < 4 ∧ G.C (Y n i)

theorem no_opposite {G : Frame X α} (law : Cover G) {i : Nat} (hi : i < 4)
    {z x y : X} (hz : G.C z) (hx : G.K i x) (hy : G.K i y) {u : Bool}
    (p : compareAt (G.dist z x) G.unit u) (q : compareAt (G.dist z y) G.unit (!u)) :
    False := by
  cases u
  · exact law.noStraddle _ hi _ _ _ hz hy hx q p
  · exact law.noStraddle _ hi _ _ _ hz hx hy p q

theorem has_sign {G : Frame X α} (law : Cover G) (e n : Bool) {i : Nat} (hi : i < 4) :
    Has (signMask G e) n i ↔ G.C (G.z e n i) := by
  constructor
  · rintro ⟨s,h,_⟩
    exact h
  · intro h
    by_cases short : ∃ x, G.K i x ∧ G.dist (G.z e n i) x < G.unit
    · obtain ⟨x,hx,p⟩ := short
      refine ⟨e,h,?_⟩
      intro y hy q
      have eq : (!(e == e)) = false := by cases e <;> rfl
      rw [eq] at q
      exact law.noStraddle _ hi _ _ _ h hx hy p q
    · refine ⟨!e,h,?_⟩
      intro y hy q
      have eq : (!(e == (!e))) = true := by cases e <;> rfl
      rw [eq] at q
      exact short ⟨y,hy,q⟩

theorem pooled_signs {G : Frame X α} (law : Cover G) {i : Nat} (hi : i < 4) (n : Bool) :
    Has (pool (signMask G)) n i ↔ ∃ e, G.C (G.z e n i) := by
  constructor
  · rintro ⟨s,e,p,_⟩
    exact ⟨e,p⟩
  · rintro ⟨e,p⟩
    exact pool_has ((has_sign law e n hi).mpr p)

theorem dual_iff {G : Frame X α} (law : Cover G) {i : Nat} (hi : i < 4) :
    Dual (pool (signMask G)) i ↔ actualDual G i := by
  rw [Dual, pooled_signs law hi, pooled_signs law hi]
  rfl

/-- Strict comparisons and noncontact status persist along the sequence. -/
structure Near (G : Frame X α) (z : X) (y : Nat → X) : Prop where
  outside : ¬G.C z → Tail fun k => ¬G.C (y k)
  fixed : ∀ x s, compareAt (G.dist z x) G.unit s →
    Tail fun k => compareAt (G.dist (y k) x) G.unit s

/-- A frequently covered moving slot with a strict comparison to its
    fixed mark supplies a permitted sign at the limiting slot. -/
theorem recurring_sign {G : Frame X α} (law : Cover G)
    {e n s : Bool} {i : Nat} (hi : i < 4) {y : Nat → X}
    (near : Near G (G.z e n i) y) (freq : ¬ Tail fun k => ¬G.C (y k))
    (test : Tail fun k => compareAt (G.dist (y k) (G.p i)) G.unit (e == s)) :
    signMask G e n i s := by
  refine ⟨Classical.byContradiction (fun h => freq (near.outside h)),?_⟩
  intro x hx p
  apply freq
  apply (test.both (near.fixed _ _ p)).map
  intro k hk h
  exact no_opposite law hi h (law.base i hi) hx hk.1 hk.2

/-- none means pin. some s is the sign opposite to the test projection.
    Only contacts need to be pinned or assigned a strict comparison. -/
structure Probe (G : Frame X α) (e : Bool) (plan : Bool → Nat → Option Bool)
    (Y : Nat → Bool → Nat → X) : Prop where
  window : ∀ k, G.window (Y k)
  near : ∀ n i, i < 4 → Near G (G.z e n i) (fun k => Y k n i)
  pin : ∀ n i, i < 4 → G.C (G.z e n i) → plan n i = none →
    Tail fun k => ∃ o, G.O o ∧ G.dist (Y k n i) o = G.unit
  strict : ∀ n i, i < 4 → ∀ s, plan n i = some s →
    Tail fun k => compareAt (G.dist (Y k n i) (G.p i)) G.unit (e == s)

theorem frequent_slot {G : Frame X α} (law : Cover G) {Y : Nat → Bool → Nat → X}
    (win : ∀ k, G.window (Y k)) : ∃ n i, i < 4 ∧ ¬Tail fun k => ¬G.C (Y k n i) := by
  apply Classical.byContradiction
  intro bad
  have all (n : Bool) : Tail (fun k => ∀ i < 4, ¬G.C (Y k n i)) := by
    apply tail_all (P := fun i k => ¬G.C (Y k n i)) 4
    intro i hi
    exact Classical.byContradiction (fun t => bad ⟨n,i,hi,t⟩)
  obtain ⟨k,h₀,h₁⟩ := ((all false).both (all true)).pick
  obtain ⟨n,i,hi,h⟩ := law.cover _ (win k)
  cases n
  · exact h₀ i hi h
  · exact h₁ i hi h

theorem probe_survives {G : Frame X α} (law : Cover G)
    {e : Bool} {plan : Bool → Nat → Option Bool} {Y : Nat → Bool → Nat → X}
    (p : Probe G e plan Y) :
    ∃ n i s, i < 4 ∧ plan n i = some s ∧ signMask G e n i s := by
  obtain ⟨n,i,hi,fr⟩ := frequent_slot law p.window
  have near := p.near n i hi
  have contact : G.C (G.z e n i) := Classical.byContradiction (fun h => fr (near.outside h))
  cases eq : plan n i with
  | none =>
    apply False.elim
    apply fr
    apply (p.pin n i hi contact eq).map
    rintro k ⟨o,ho,hu⟩ h
    exact law.openUnit _ _ h ho hu
  | some s =>
    exact ⟨n,i,s,hi,eq,recurring_sign law hi near fr (p.strict n i hi s eq)⟩

def flatPlan (m s : Bool) (n : Bool) (_ : Nat) : Option Bool :=
  if n = m then some s else none

def tiltPlan (r : Bool → Nat) (up n : Bool) (j : Nat) : Option Bool :=
  if j = r n then none else some ((decide (j < r n)) == up)

structure Pinning (G : Frame X α) : Prop where
  flat : ∀ e m s, (¬ ∃ d < 4, ∀ i ∈ retained d, G.C (G.z e (!m) i)) →
    ∃ Y, Probe G e (flatPlan m s) Y
  tilt : ∀ e up (r : Bool → Nat), (∀ n, r n < 4) →
    ∃ Y, Probe G e (tiltPlan r up) Y

theorem zeros_from_pins {G : Frame X α} (law : Cover G) (pins : Pinning G) (e : Bool) :
    FlatProbes (signMask G e) := by
  intro m s
  by_cases occupied : ∃ d < 4, ∀ i ∈ retained d, G.C (G.z e (!m) i)
  · obtain ⟨d,hd,ha⟩ := occupied
    exact Or.inr ⟨d,hd,fun i hi => (has_sign law _ _ (retained_lt hi)).mpr (ha i hi)⟩
  obtain ⟨Y,p⟩ := pins.flat e m s occupied
  obtain ⟨n,i,t,hi,hplan,h⟩ := probe_survives law p
  unfold flatPlan at hplan
  split at hplan
  · rename_i eq
    subst n
    have eq' := Option.some.inj hplan
    subst t
    exact Or.inl ⟨i,hi,h⟩
  · contradiction

theorem slopes_from_pins {G : Frame X α} (law : Cover G) (pins : Pinning G) (e : Bool) :
    TiltProbes (signMask G e) := by
  intro up
  apply Classical.byContradiction
  intro bad
  have badroot (n : Bool) : ∃ r < 4, ¬∃ j < 4, j ≠ r ∧
        signMask G e n j ((decide (j < r)) == up) := by
    apply Classical.byContradiction
    intro fail
    exact bad ⟨n,fun r hr => Classical.byContradiction (fun nf => fail ⟨r,hr,nf⟩)⟩
  let r := fun n => Classical.choose (badroot n)
  have desc := fun n => Classical.choose_spec (badroot n)
  obtain ⟨Y,p⟩ := pins.tilt e up r (fun n => (desc n).1)
  obtain ⟨n,i,t,hi,hplan,h⟩ := probe_survives law p
  unfold tiltPlan at hplan
  split at hplan
  · contradiction
  · rename_i ne
    have eq := Option.some.inj hplan
    subst t
    exact (desc n).2 ⟨i,hi,ne,h⟩

end Metric



/-! From the circular-arc metric data to the two mirror sign rules.
    The path at the end of §5.4 is an explicit premise. -/
section Circular
variable {X α : Type} [LT α]
abbrev Window (X : Type) := Bool → Nat → X

def Narrow (G : Frame X α) (d : Nat) (Y : Window X) :=
  G.window Y ∧ ∀ n i, i < 4 → i ≠ d → ¬G.C (Y n i)

/-- The pointwise part of §2.1: the active member of the last adjacent
    pair lies in O; the other member is outside C. -/
def Adjacent (G : Frame X α) :=
  ∀ d < 4, ∀ Y, Narrow G d Y → ∀ n,
    (G.O (Y n d) ∧ ¬ G.C (Y (!n) d)) ∨ (G.O (Y (!n) d) ∧ ¬ G.C (Y n d))

/-- `Open` can be the relatively open sets on a real interval. Only
    continuity of the two active slots with respect to O is needed. -/
structure Path (G : Frame X α) (d : Nat) where
  parameter : Type
  Open : (parameter → Prop) → Prop
  continuous : parameter → Window X
  gap : ∀ t, Narrow G d (continuous t)
  preimage : ∀ n, Open (fun t => G.O (continuous t n d))
  connected : ∀ P Q, Open P → Open Q → (∀ t, P t ∨ Q t) → (∀ t, P t → Q t → False) →
    ∀ a b, P a → P b

def Joined (G : Frame X α) (d : Nat) (Y Z : Window X) :=
  ∃ f : Path G d, ∃ a b, f.continuous a = Y ∧ f.continuous b = Z

structure Adjacency (G : Frame X α) : Prop where
  inside : ∀ z, G.O z → G.C z
  pair : Adjacent G

omit [LT α] in
theorem Joined.transfer {G : Frame X α} (adj : Adjacency G) {d : Nat} (hd : d < 4)
    {Y Z : Window X} (p : Joined G d Y Z) {n : Bool} (h : G.O (Y n d)) :
    G.O (Z n d) := by
  obtain ⟨f,a,b,rfl,rfl⟩ := p
  apply f.connected _ _ (f.preimage n) (f.preimage (!n)) _ _ a b h
  · intro t
    exact (adj.pair d hd _ (f.gap t) n).imp And.left And.left
  · intro t u v
    rcases adj.pair d hd _ (f.gap t) n with ⟨_,x⟩ | ⟨_,x⟩
    · exact x (adj.inside _ v)
    · exact x (adj.inside _ u)

def Bracket (G : Frame X α) (e n : Bool) (d : Nat) :=
  (∃ i < d, G.C (G.z (!e) (!n) i)) ∧ (∃ j < 4, d < j ∧ G.C (G.z (!e) (!n) j))

/-- Data produced by the circular translations and path construction.
    No sign assignment of the omitted contact is assumed. The bridge
    ends at a point unit-distant from an anchor in C. -/
structure Arc (G : Frame X α) (e n : Bool) (d : Nat) where
  η : Bool
  normal : ∀ i ∈ retained d, ∃ x, G.K i x ∧ G.unit < G.dist (G.z (!e) n i) x
  transverse : ∀ i ∈ retained d, ∀ b, ∃ x, G.K i x ∧
    compareAt (G.dist (G.z b (!n) i) x) G.unit (b == η)
  translate : Nat → Window X
  gap : ∀ k, Narrow G d (translate k)
  tangent : ∀ k, G.dist (translate k n d) (G.p d) = G.unit
  near : Near G (G.z (!e) (!n) d) (fun k => translate k (!n) d)
  drift : Tail fun k => compareAt (G.dist (translate k (!n) d) (G.p d)) G.unit ((!e) == (!η))
  bridge : ¬ Bracket G e n d → ∃ k Z, Joined G d (translate k) Z ∧
    G.dist (Z (!n) d) (G.p d) = G.unit

/-- This orientation of the unit exclusion is also needed, for O first. -/
structure Geometry (G : Frame X α) : Prop extends Cover G, Adjacency G where
  mark : ∀ i < 4, G.C (G.p i)
  openFirst : ∀ z x, G.O z → G.C x → G.dist z x ≠ G.unit

theorem Arc.open_slot {G : Frame X α} (law : Geometry G)
    {e n : Bool} {d : Nat} (hd : d < 4) (a : Arc G e n d) (k : Nat) :
    G.O (a.translate k (!n) d) := by
  rcases law.pair d hd _ (a.gap k) n with ⟨h,_⟩ | ⟨h,_⟩
  · exact False.elim (law.openFirst _ _ h (law.mark d hd) (a.tangent k))
  · exact h

theorem Arc.brackets {G : Frame X α} (law : Geometry G)
    {e n : Bool} {d : Nat} (hd : d < 4) (a : Arc G e n d) : Bracket G e n d := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,Z,connected,contact⟩ := a.bridge bad
  have h := connected.transfer law.toAdjacency hd (a.open_slot law hd k)
  exact law.openFirst _ _ h (law.mark d hd) contact

theorem Arc.fixed_transverse {G : Frame X α} {e n : Bool} {d : Nat} (a : Arc G e n d)
    {i : Nat} (hi : i ∈ retained d) {s : Bool} (p : pool (signMask G) (!n) i s) :
    s = a.η := by
  obtain ⟨b,_,h⟩ := p
  obtain ⟨x,hx,hx'⟩ := a.transverse i hi b
  apply Classical.byContradiction
  intro ne
  have eq : (b == a.η) = !(b == s) := by
    have help : ∀ t : Bool, s ≠ t → (b == t) = !(b == s) := by
      intro t ne'
      cases b <;> cases s <;> cases t <;> first | rfl | contradiction
    exact help _ ne
  rw [eq] at hx'
  exact h x hx hx'

def ArcInputs (G : Frame X α) (c : Nat) :=
  ∀ e n, ∀ d ∈ retained c, Alternates (signMask G e) n d → Nonempty (Arc G e n d)

theorem mirror_signs {G : Frame X α} (law : Geometry G)
    {c : Nat} (data : ArcInputs G c) : MirrorLaw (signMask G) c := by
  intro e n d hd alt
  have hd4 := retained_lt hd
  obtain ⟨a⟩ := data e n d hd alt
  obtain ⟨⟨i,lt,hi⟩,j,hj,gt,hh⟩ := a.brackets law hd4
  have fixed : ∀ k ∈ retained d, ∀ s, signMask G (!e) n k s → s = e := by
    rintro k hk s ⟨_,h⟩
    obtain ⟨x,hx,dist⟩ := a.normal k hk
    apply Classical.byContradiction
    intro ne
    have eq : (!((!e) == s)) = false := by
      cases s <;> cases e <;> first | rfl | contradiction
    exact h x hx (by rw [eq]; exact dist)
  have freq : ¬Tail fun k => ¬G.C (a.translate k (!n) d) := by
    intro t
    obtain ⟨k,no⟩ := t.pick
    exact no (law.inside _ (a.open_slot law hd4 k))
  have om := recurring_sign law.toCover hd4 a.near freq a.drift
  have report (k : Nat) (hk : k ∈ retained d) (hz : G.C (G.z (!e) (!n) k)) :
      signMask G (!e) (!n) k a.η := by
    obtain ⟨s,hs⟩ := (has_sign law.toCover _ _ (retained_lt hk)).mpr hz
    have eq := a.fixed_transverse hk (s:=s) ⟨!e,hs⟩
    exact eq ▸ hs
  exact ⟨by omega,fixed,a.η,om,fun _ hk _ hs => a.fixed_transverse hk hs,
    ⟨i,lt,report i (kept.mpr (by omega)) hi⟩,j,hj,gt,report j (kept.mpr (by omega)) hh⟩
end Circular




section Finish
variable {X α : Type} [LT α]

/-- Raw unsigned version of the §6.3 shape conclusion. -/
def ShapeInput (G : Frame X α) (e : Bool) :=
  (∃ i < 4, G.C (G.z e false i) ∧ G.C (G.z e true i)) ∨
  ∃ a b, ∀ n, (G.C (G.z e n 0) ↔ n = a) ∧ (G.C (G.z e n 1) ↔ n = a) ∧
    (G.C (G.z e n 2) ↔ n = b) ∧ (G.C (G.z e n 3) ↔ n = b)

theorem shape_from_cover {G : Frame X α} (law : Cover G) {e : Bool} (h : ShapeInput G e) :
    Shape (signMask G e) := by
  rcases h with ⟨i,hi,p,q⟩ | ⟨a,b,p⟩
  · exact Or.inl ⟨i,hi,(has_sign law _ _ hi).mpr p,(has_sign law _ _ hi).mpr q⟩
  · right
    refine ⟨a,b,?_⟩
    intro n
    rw [has_sign law e n (show 0 < 4 by decide), has_sign law e n (show 1 < 4 by decide),
      has_sign law e n (show 2 < 4 by decide), has_sign law e n (show 3 < 4 by decide)]
    exact p n

variable [Add α] [OfNat α 0]

/-- The metric content of the nonzero projected velocity at a retained
    mark: a displacement in the component yields a strict comparison. -/
def ArmTracks (G : Frame X α) (c : Nat) (A : Nat → Bool → α) (h : Nat → α) :=
  ∀ d ∈ retained c, ∀ i ∈ retained d, ∀ n s,
    signOf s (proj (A d n) (h d) i) →
    ∀ e, ∃ x, G.K i x ∧ compareAt (G.dist (G.z e n i) x) G.unit (e == s)

theorem compatible_tracks {G : Frame X α} {c : Nat} {A : Nat → Bool → α} {h : Nat → α}
    (tracks : ArmTracks G c A h) : Compatible (signMask G) c A h := by
  rintro d hd i hi e n s ⟨_,p⟩ v
  obtain ⟨x,hx,sg⟩ := tracks d hd i hi n (!s) v e
  apply p _ hx
  have eq : (!(e == s)) = (e == (!s)) := by cases e <;> cases s <;> rfl
  rwa [eq]

/-- The full geometric interface for the finite step. The analytic
    pinning, circular and velocity inputs are genuine hypotheses. -/
structure MetricInputs (G : Frame X α) (c : Nat) (A : Nat → Bool → α) (h : Nat → α) : Prop where
  geometry : Geometry G
  shape : ∀ e, ShapeInput G e
  nonzero : Nonzero c A h
  tracks : ArmTracks G c A h
  pins : Pinning G
  arcs : ArcInputs G c

variable [Std.Trichotomous (fun a b : α => a < b)]
  [Trans (fun a b : α => a < b) (fun a b : α => a < b) (fun a b : α => a < b)]

/-- A metric reformulation of the dual-mark elimination in §6.5.
    All choices after c are local to that c, except the fixed profile D.
    This is NOT a formal proof of the arbitrary-coloring theorem. -/
theorem pure_metric (X : Type) (D : Nat → Prop) (law : AdditionLaw α)
    (data : ∀ c < 4, D c → ∃ (G : Frame X α) (A : Nat → Bool → α) (h : Nat → α),
      (∀ j < 4, actualDual G j ↔ D j) ∧ MetricInputs G c A h) :
    ∀ c < 4, ¬ D c := by
  apply pure_affine D law
  intro c hc active
  obtain ⟨G,A,h,du,hyp⟩ := data c hc active
  have cv := hyp.geometry.toCover
  exact ⟨signMask G,A,h,fun j hj => (dual_iff cv hj).trans (du j hj),
    hyp.nonzero,compatible_tracks hyp.tracks,fun e => shape_from_cover cv (hyp.shape e),
    zeros_from_pins cv hyp.pins,slopes_from_pins cv hyp.pins,mirror_signs hyp.geometry hyp.arcs⟩
end Finish




end Erdos188.Pure



/-! Coordinate realization of the open-anchor probes for §6.5.
    The mixed branch provides the ordered-field jet algebra.
    This module treats two same-normal pins as well as two different
    normals. No nonzero-rate radial derivative is required of sqrt. -/
namespace Erdos188.Pure.Coordinates

open Erdos188.Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]


def cost (x y D : R) := (4-((x+2*D)^2+y^2))*(2*D)⁻¹
def rad (x y c : R) := 16*y^2-4*c*(4*x+c)
def denom (s : Root R) (e x y c : R) := 4*e*y+s.root (rad x y c)
def smallRoot (s : Root R) (e x y c : R) := (2*e*c)*(denom s e x y c)⁻¹
def turn (q : R) : Pt R := (2-4*q^2*(1+q^2)⁻¹,4*q*(1+q^2)⁻¹)

omit [IsStrictOrderedRing R] in
theorem convert_root (s : Root R) (e x y c : R) (esq : e^2 = 1)
    (hr : 0 < rad x y c) (hn : denom s e x y c ≠ 0) :
    let q := smallRoot s e x y c
    (4*x+c)*q^2-4*y*q+c = 0 := by
  let q := smallRoot s e x y c
  let d := denom s e x y c
  have hq : q*d = 2*e*c := by
    change (2*e*c)*d⁻¹*d = _
    have ne : d ≠ 0 := hn
    grind
  have hd : d^2-8*e*y*d+4*c*(4*x+c)=0 := by
    have sq := s.square _ hr
    dsimp [d,denom]
    unfold rad at *
    grind
  have eq : ((4*x+c)*q^2-4*y*q+c)*d^2 = 0 := by
    calc
      _ = (4*x+c)*(q*d)^2-4*y*(q*d)*d+c*d^2 := by grind
      _ = c*(d^2-8*e*y*d+4*c*(4*x+c)) := by rw [hq]; grind
      _ = 0 := by rw [hd]; grind
  have ne : d^2 ≠ 0 := by
    have hd' : d ≠ 0 := hn
    grind
  exact (Erdos188.OrderFacts.rule_of_mul_eq_zero eq).resolve_right ne

theorem turn_length (q : R) : norm2 (turn q) = 4 := by
  have pos : 0 ≤ q^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have nz : 1+q^2 ≠ 0 := by grind
  unfold norm2 turn
  dsimp
  grind

theorem turn_cost (x y c q : R) (eq : (4*x+c)*q^2-4*y*q+c = 0) :
    x*(turn q).1 + y*(turn q).2 - 2*x = c := by
  have pos : 0 ≤ q^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have nz : 1+q^2 ≠ 0 := by grind
  calc
    _ = (-4*x*q^2+4*y*q)*(1+q^2)⁻¹ := by dsimp [turn]; grind
    _ = (c*(1+q^2))*(1+q^2)⁻¹ := by rw [show -4*x*q^2+4*y*q=c*(1+q^2) by grind]
    _ = c := by grind

theorem flat_intersection (s : Root R) (e x y D : R) (esq : e^2=1) (nz : D ≠ 0)
    (hr : 0 < rad x y (cost x y D)) (hn : 0 < denom s e x y (cost x y D)) :
    let v := turn (smallRoot s e x y (cost x y D))
    (x+D*v.1)^2+(y+D*v.2)^2=4 := by
  let c := cost x y D
  let q := smallRoot s e x y c
  let v := turn q
  have nv : v.1^2+v.2^2 = 4 := turn_length q
  have eq : x*v.1+y*v.2-2*x=c :=
    turn_cost _ _ _ _ (convert_root s e x y c esq hr (by grind))
  have hc : 2*D*c = 4-((x+2*D)^2+y^2) := by
    have u : 2*D ≠ 0 := by grind
    dsimp [c,cost]; grind
  change (x+D*v.1)^2+(y+D*v.2)^2=4
  calc
    _ = (x+2*D)^2+y^2 + D^2*(v.1^2+v.2^2-4) + 2*D*(x*v.1+y*v.2-2*x) := by grind
    _ = 4 := by rw [nv,eq]; grind


variable {t : Scale R} {f g : Nat → R} {p : R}

theorem flat_mul (h : Jet t f 0 0) (b : Lim g p) :
    Jet t (fun i => f i * g i) 0 0 := by
  constructor
  · apply (b.mul_zero h.lim).same
    intro i; grind
  · apply (b.mul_zero h.rate).same
    intro i; grind

theorem jet_turn (hz : Jet t f 0 0) :
    PointJet t (fun i => turn (f i)) (2,0) (0,0) := by
  have h₁ : Jet t (fun i => 1+(f i)^2) 1 0 :=
    ((Jet.const t 1).add hz.square).cast (by grind) (by grind)
  have h₂ := h₁.inv_flat (by grind)
  constructor
  · apply ((Jet.const t 2).sub (((Jet.const t 4).mul hz.square).mul h₂)).cast <;> grind
  · apply (((Jet.const t 4).mul hz).mul h₂).cast <;> grind

theorem flat_jet (s : Root R) {e x y a b D r : R}
    (hx : Jet t f x a) (hy : Jet t g y b)
    (hr : 0 < r) (he : e*y = r) (esq : e^2 = 1)
    (norm : (x+2*D)^2+y^2=4) (tangent0 : (x+2*D)*a+y*b=0) :
    let c := fun i => cost (f i) (g i) D
    let q := fun i => smallRoot s e (f i) (g i) (c i)
    PointJet t (fun i => turn (q i)) (2,0) (0,0) ∧
    Tail (fun i => 0 < rad (f i) (g i) (c i) ∧ 0 < denom s e (f i) (g i) (c i)) := by
  let c := fun i => cost (f i) (g i) D
  have c₀ : Jet t c 0 0 := by
    apply (((Jet.const t 4).sub (((hx.add (Jet.const t (2*D))).square).add hy.square)).mul
      (Jet.const t (2*D)⁻¹)).cast <;> grind
  let z := fun i => rad (f i) (g i) (c i)
  have z₀ : Lim z (16*y^2) := by
    have eq : 16*y^2 - 4*0*(4*x+0) = 16*y^2 := by grind
    rw [←eq]
    exact ((Lim.const 16).mul hy.lim.square).sub
      (((Lim.const 4).mul c₀.lim).mul (((Lim.const 4).mul hx.lim).add c₀.lim))
  have hz : (4*r)^2 = 16*y^2 := by
    rw [←he]; grind
  have root₀ := z₀.root s (4*r) (by grind) hz
  let d := fun i => denom s e (f i) (g i) (c i)
  have d₀ : Lim d (4*e*y+4*r) := ((Lim.const (4*e)).mul hy.lim).add root₀
  have dp : 0 < 4*e*y+4*r := by grind
  have num : Jet t (fun i => 2*e*c i) 0 0 :=
    ((Jet.const t (2*e)).mul c₀).cast (by grind) (by grind)
  exact ⟨jet_turn (flat_mul num (d₀.inv dp)),
    (z₀.above 0 (by rw [←hz]; exact Erdos188.OrderFacts.rule_sq_pos (by grind))).both (d₀.above 0 dp)⟩


/-- Normalization: unit length 2; pure marks at (4i+2,0).  This places
    both mirrors in the same eight-slot grid even at i=0. -/
def odd (j : Nat) := 2*j+1
def addr (e n : Bool) (i : Nat) := if e = n then odd i else 2*i

structure Model (R : Type) [Field R] [LT R] where
  C : Pt R → Prop
  O : Pt R → Prop
  K : Nat → Pt R → Prop
  root : Root R

def Model.r (F : Model R) := F.root.root 3
theorem Model.r_pos (F : Model R) : 0 < F.r := F.root.positive 3 (by grind)
theorem Model.r_sq (F : Model R) : F.r^2 = 3 := F.root.square 3 (by grind)

def grid (e : Bool) (W : Nat → Pt R) : Window (Pt R) := fun n i => W (addr e n i)
def valid (W : Nat → Pt R) := ∃ a v, norm2 v = 4 ∧ W = window a v

def Model.frame (F : Model R) : Frame (Pt R) R where
  dist := sqd
  unit := 4
  C := F.C
  O := F.O
  K := F.K
  p := fun i => anchor R (odd i)
  z := fun e n i => slot F.r e (addr e n i)
  window := fun Y => ∃ e W, valid W ∧ Y = grid e W

variable {F : Model R}

/-- Direct closedness and approximation at the four marked points. -/
structure DenseMarks (F : Model R) : Prop where
  dense : ∀ i < 4, accessible F.O (anchor R (odd i))
  closed : ∀ z, ¬ F.C z → ∃ ε : R, 0 < ε ∧ ∀ x, sqd x z < ε → ¬ F.C x

theorem near_jet (law : DenseMarks F) {z w : Pt R} {Y : Nat → Pt R}
    (jet : PointJet t Y z w) (N : Nat) :
    Near F.frame z (fun k => Y (k+N)) := by
  constructor
  · intro hz
    obtain ⟨ε,ep,h⟩ := law.closed z hz
    have zz : sqd z z < ε := by dsimp [sqd]; grind
    exact shift_tail (((jet.dist z).lim.below ε zz).map (fun i hi => h (Y i) hi)) N
  · intro x u d
    exact shift_tail (jet.near x u d) N

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem slot_base (r : R) (e n : Bool) (j : Nat) :
    slot r e (addr e n j) =
      (2*((odd j : Nat):R)+sgn R e*sgn R n, sgn R e*r) := by
  cases e <;> cases n <;> dsimp [slot,addr,sgn,odd] <;>
    rw [Erdos188.OrderFacts.rule_natCast_succ] <;> exact Prod.ext (by grind) (by grind)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem slot_gap (e n : Bool) (j i : Nat) :
    (addr e n j:R)-(addr e n i:R) = (odd j:R)-(odd i:R) := by
  unfold addr
  split
  · rfl
  · unfold odd
    rw [Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_succ]; grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem window_shift (Z V : Pt R) (m : Nat) (hv : norm2 V = 4) :
    valid (fun j => move Z V ((j:R)-(m:R))) := by
  refine ⟨move Z V (-(m:R)),V,hv,?_⟩
  funext j
  dsimp [window,move]
  exact Prod.ext (by grind) (by grind)

/-- A tilt always uses two distinct normals. The following is the
    two-circle construction, requiring accessibility of just two anchors. -/
theorem make_tilt (t : Scale R) (m n : Nat) (up e : Bool)
    (hm : accessible F.O (anchor R m)) (hn : accessible F.O (anchor R n)) :
    ∃ W : Nat → Nat → Pt R,
      (Tail fun i => valid (W i)) ∧
      (∀ j, PointJet t (fun i => W i j) (slot F.r e j) (tangent F.r e up m n j)) ∧
      (∀ j, j=m ∨ j+1=n → Tail fun i => ∃ o, F.O o ∧ sqd (W i j) o = 4) := by
  obtain ⟨a,ao,ha⟩ := open_approx t hm
  obtain ⟨b,bo,hb⟩ := open_approx t hn
  let D := (n:R)-1-(m:R)
  let V := step t F.root (sgn R up)
  obtain ⟨hv,hunit⟩ := step_data t F.root _ (sgn_sq up)
  let q := fun i => delta (a i) (b i) (V i) D
  have hq : PointJet t q (2,0) (0,-D*sgn R up) := delta_data m n _ ha hb hv
  obtain ⟨hl,good⟩ := norm_data F.root F.r F.r_pos F.r_sq hq
  let Z := fun i => pinBase (a i) (q i) (sgn R e) (F.root.root (ratio (norm2 (q i))))
  have hz := pin_data m F.r (sgn R e) _ ha hq hl
  let W := fun i (j : Nat) => move (Z i) (V i) ((j:R)-(m:R))
  refine ⟨W,?_,fun j => test_motion m n F.r e up (Z:=Z) (V:=V) hv hz j,?_⟩
  · exact hunit.map (fun i hi => window_shift (Z i) (V i) m hi)
  · intro j root
    apply good.map
    intro i hi
    have pins : sqd (Z i) (a i) = 4 ∧ sqd (move (Z i) (V i) D) (b i) = 4 :=
      pin_both _ _ _ D (sgn R e) F.root (sgn_sq e) hi.1 hi.2
    rcases root with left | right
    · subst j
      refine ⟨a i,ao i,?_⟩
      have eq : W i m = Z i := by
        change move (Z i) (V i) ((m:R)-(m:R)) = Z i
        dsimp [move]
        exact Prod.ext (by grind) (by grind)
      rw [eq]; exact pins.1
    · refine ⟨b i,bo i,?_⟩
      have diff : (j:R)-(m:R) = D := by
        dsimp [D]
        rw [←right,Erdos188.OrderFacts.rule_natCast_succ]; grind
      change sqd (move (Z i) (V i) ((j:R)-(m:R))) (b i) = 4
      rw [diff]; exact pins.2


theorem realize_tilt (law : DenseMarks F) (t : Scale R) (e up : Bool) (r : Bool → Nat)
    (hr : ∀ n, r n < 4) : ∃ Y, Probe F.frame e (tiltPlan r up) Y := by
  let m := odd (r e)
  let n := odd (r (!e))
  obtain ⟨W,⟨N,hw⟩,mot,pins⟩ := make_tilt (F:=F) t m n up e
    (law.dense _ (hr _)) (law.dense _ (hr _))
  refine ⟨fun i => grid e (W (i+N)),fun i => ⟨e,_,hw _ (by omega),rfl⟩,?_,?_,?_⟩
  · intro a j _
    exact near_jet law (mot (addr e a j)) N
  · intro a j _ _ pin
    have eq : j = r a := by unfold tiltPlan at pin; split at pin <;> first | assumption | contradiction
    apply shift_tail (pins (addr e a j) _) N
    by_cases ea : e = a
    · subst a
      left
      simp [addr,eq,m]
    · have b : a = (!e) := by cases a <;> cases e <;> first | rfl | contradiction
      right
      simp [addr,eq,n,b,odd]
  · intro a j _ s plan
    unfold tiltPlan at plan
    split at plan
    · contradiction
    · rename_i ne
      have eq := Option.some.inj plan
      subst s
      by_cases ea : e = a
      · subst a
        have der := left_rate m n (odd j) F.r e up F.r_sq (mot (odd j))
        have cmp := compare_root _ _ _ _ _ F.r_pos der (by unfold m odd; omega)
        have same : odd j < m ↔ j < r e := by unfold m odd; omega
        simp only [same] at cmp
        change Tail fun k => compareAt (sqd (W (k+N) (addr e e j)) (anchor R (odd j))) 4 _
        rw [show addr e e j = odd j by simp [addr]]
        exact shift_tail cmp N
      · have b : a = (!e) := by cases a <;> cases e <;> first | rfl | contradiction
        subst a
        have der := right_rate m n (2*j) F.r e up F.r_sq (mot (2*j))
        have cmp := compare_root _ _ _ _ _ F.r_pos der (by unfold n odd; omega)
        have same : 2*j+1 < n ↔ j < r (!e) := by unfold n odd; omega
        simp only [same] at cmp
        change Tail fun k => compareAt (sqd (W (k+N) (addr e (!e) j)) (anchor R (odd j))) 4 _
        rw [show addr e (!e) j = 2*j by simp [addr,ea]]
        exact shift_tail cmp N


def freeVelocity (r : R) (m s : Bool) : Pt R :=
  (-sgn R m*sgn R s*r,-sgn R s)

/-- For a flat test choose the first pinned slot by moving on its
    radius-two circle. At the other normal the derivative is strict. -/
theorem flat_start (t : Scale R) (r : R) (e m s : Bool) (rs : r^2=3) (root : Root R)
    (i : Nat) {a : Nat → Pt R} (ha : PointJet t a (anchor R (odd i)) (0,0)) :
    ∃ Z : Nat → Pt R, PointJet t Z (slot r e (addr e (!m) i)) (freeVelocity r m s) ∧
      Tail (fun k => sqd (Z k) (a k) = 4) := by
  let u := -sgn R e*sgn R m
  let v := sgn R e*r
  let w := freeVelocity r m s
  have unit : u^2+v^2=4 := by dsimp [u,v]; have p := sgn_sq (R:=R) e; have q := sgn_sq (R:=R) m; grind
  have vel : w.1^2+w.2^2=4 := by
    have p := sgn_sq (R:=R) s
    have q := sgn_sq (R:=R) m
    dsimp [w,freeVelocity]; grind
  have orth : u*w.1+v*w.2 = 0 := by
    have q := sgn_sq (R:=R) m
    dsimp [u,v,w,freeVelocity]; grind
  let b := fun k => root.root (1-(t.val k)^2)
  have hj : Jet t (fun k => 1-(t.val k)^2) 1 0 :=
    ((Jet.const t 1).sub (Jet.scale t).square).cast (by grind) (by grind)
  have bj : Jet t b 1 0 := hj.root_flat root 1 (by grind) (by grind)
  let Z : Nat → Pt R := fun k =>
    ((a k).1+(u*b k+w.1*t.val k),(a k).2+(v*b k+w.2*t.val k))
  refine ⟨Z,?_,?_⟩
  · rw [slot_base]
    constructor
    · apply (ha.fst.add (((Jet.const t u).mul bj).add ((Jet.const t w.1).mul (Jet.scale t)))).cast
      · cases m <;> dsimp [anchor,u,sgn] <;> grind
      · dsimp [w]; grind
    · apply (ha.snd.add (((Jet.const t v).mul bj).add ((Jet.const t w.2).mul (Jet.scale t)))).cast
      · dsimp [anchor,v]; grind
      · dsimp [w]; grind
  · apply (hj.lim.above 0 (by grind)).map
    intro k h
    have eq : (b k)^2 = 1-(t.val k)^2 := root.square _ h
    calc
      _ = (u^2+v^2)*(b k)^2+(w.1^2+w.2^2)*(t.val k)^2+2*b k*t.val k*(u*w.1+v*w.2) := by
        dsimp [sqd,Z]; grind
      _ = 4 := by rw [unit,vel,orth,eq]; grind

theorem flat_second (r : R) (e m s : Bool) (rp : 0 < r) (rs : r^2=3)
    (root : Root R) {i j : Nat} (ij : i < j) {Z b : Nat → Pt R}
    (hz : PointJet t Z (slot r e (addr e (!m) i)) (freeVelocity r m s))
    (hb : PointJet t b (anchor R (odd j)) (0,0)) :
    ∃ V : Nat → Pt R, PointJet t V (2,0) (0,0) ∧
      (∀ k, norm2 (V k) = 4) ∧ Tail (fun k =>
        sqd (move (Z k) (V k) ((odd j:R)-(odd i:R))) (b k) = 4) := by
  let D : R := (odd j:R)-(odd i:R)
  have nz : D ≠ 0 := by
    have less := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) (odd i) (odd j) (by unfold odd; omega)
    unfold D; grind
  let u := -sgn R e*sgn R m
  let v := sgn R e*r
  let w := freeVelocity r m s
  let x := fun k => (Z k).1-(b k).1
  let y := fun k => (Z k).2-(b k).2
  rw [slot_base] at hz
  have xjet : Jet t x (u-2*D) w.1 := by
    apply (hz.fst.sub hb.fst).cast
    · cases m <;> dsimp [u,D,sgn,anchor] <;> grind
    · dsimp [w]; grind
  have yjet : Jet t y v w.2 := by
    apply (hz.snd.sub hb.snd).cast
    · dsimp [v,anchor]; grind
    · dsimp [w]; grind
  have e2 := sgn_sq (R:=R) e
  have m2 := sgn_sq (R:=R) m
  have ey : sgn R e*v = r := by dsimp [v]; grind
  have norm : (u-2*D+2*D)^2+v^2=4 := by dsimp [u,v]; grind
  have ortho : (u-2*D+2*D)*w.1+v*w.2=0 := by dsimp [u,v,w,freeVelocity]; grind
  obtain ⟨jet,ok⟩ := flat_jet root xjet yjet rp ey e2 norm ortho
  let V := fun k => turn (smallRoot root (sgn R e) (x k) (y k) (cost (x k) (y k) D))
  refine ⟨V,jet,fun _ => turn_length _,?_⟩
  apply ok.map
  intro k hk
  have fixed : (x k+D*(V k).1)^2+(y k+D*(V k).2)^2=4 :=
    flat_intersection root (sgn R e) _ _ D e2 nz hk.1 hk.2
  change ((Z k).1+D*(V k).1-(b k).1)^2+((Z k).2+D*(V k).2-(b k).2)^2=4
  rw [show (Z k).1+D*(V k).1-(b k).1 = x k+D*(V k).1 by dsimp [x]; grind,
      show (Z k).2+D*(V k).2-(b k).2 = y k+D*(V k).2 by dsimp [y]; grind]
  exact fixed

theorem move_jet {r : R} {e : Bool} {i : Nat} {w : Pt R} {Z V : Nat → Pt R}
    (hz : PointJet t Z (slot r e i) w) (hv : PointJet t V (2,0) (0,0)) (j : Nat) :
    PointJet t (fun k => move (Z k) (V k) ((j:R)-(i:R))) (slot r e j) w := by
  constructor
  · apply (hz.fst.add ((Jet.const t ((j:R)-(i:R))).mul hv.fst)).cast
    · dsimp [slot]; grind
    · grind
  · apply (hz.snd.add ((Jet.const t ((j:R)-(i:R))).mul hv.snd)).cast
    · dsimp [slot]; grind
    · grind

theorem flat_rate (r : R) (e m s : Bool) (rp : 0 < r) (rs : r^2=3)
    {Y : Nat → Pt R} (j : Nat)
    (hy : PointJet t Y (slot r e (addr e m j)) (freeVelocity r m s)) :
    Tail fun k => compareAt (sqd (Y k) (anchor R (odd j))) 4 (e == s) := by
  rw [slot_base] at hy
  have e2 := sgn_sq (R:=R) e
  have m2 := sgn_sq (R:=R) m
  have diff : Jet t (fun k => sqd (Y k) (anchor R (odd j))) 4 (-4*sgn R e*sgn R s*r) := by
    apply (hy.dist _).cast
    · dsimp [sqd,anchor]; grind
    · dsimp [anchor,freeVelocity]; grind
  cases e <;> cases s <;> simp [compareAt] <;>
    first | apply diff.neg; dsimp [sgn]; grind | apply diff.pos; dsimp [sgn]; grind


/-- At most two active indices: pad to exactly two distinct anchors. -/
theorem two_anchors {P : Nat → Prop} (h : ¬ ∃ d < 4, ∀ i ∈ retained d, P i) :
    ∃ i j, i < j ∧ j < 4 ∧ ∀ k < 4, P k → (k = i ∨ k = j) := by
  have no0 : ¬ (P 1 ∧ P 2 ∧ P 3) := by
    intro p; apply h; exact ⟨0,by decide,by simpa [retained] using p⟩
  have no1 : ¬ (P 0 ∧ P 2 ∧ P 3) := by
    intro p; apply h; exact ⟨1,by decide,by simpa [retained] using p⟩
  have no2 : ¬ (P 0 ∧ P 1 ∧ P 3) := by
    intro p; apply h; exact ⟨2,by decide,by simpa [retained] using p⟩
  have no3 : ¬ (P 0 ∧ P 1 ∧ P 2) := by
    intro p; apply h; exact ⟨3,by decide,by simpa [retained] using p⟩
  have v (k : Nat) (hk : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  by_cases a : P 0
  · by_cases b : P 1
    · exact ⟨0,1,by decide,by decide,by intro k hk p; have := v k hk; grind⟩
    by_cases c : P 2
    · exact ⟨0,2,by decide,by decide,by intro k hk p; have := v k hk; grind⟩
    exact ⟨0,3,by decide,by decide,by intro k hk p; have := v k hk; grind⟩
  by_cases b : P 1
  · by_cases c : P 2
    · exact ⟨1,2,by decide,by decide,by intro k hk p; have := v k hk; grind⟩
    exact ⟨1,3,by decide,by decide,by intro k hk p; have := v k hk; grind⟩
  exact ⟨2,3,by decide,by decide,by intro k hk p; have := v k hk; grind⟩

theorem realize_flat (law : DenseMarks F) (t : Scale R) (e m s : Bool)
    (h : ¬ ∃ d < 4, ∀ i ∈ retained d, F.C (F.frame.z e (!m) i)) :
    ∃ Y, Probe F.frame e (flatPlan m s) Y := by
  obtain ⟨i,j,ij,hj,other⟩ := two_anchors (P:=fun i => F.C (F.frame.z e (!m) i)) h
  obtain ⟨a,ao,ha⟩ := open_approx t (law.dense i (by omega))
  obtain ⟨b,bo,hb⟩ := open_approx t (law.dense j hj)
  obtain ⟨Z,hz,first⟩ := flat_start t F.r e m s F.r_sq F.root i ha
  obtain ⟨V,hv,unit,second⟩ := flat_second F.r e m s F.r_pos F.r_sq F.root ij hz hb
  let u := addr e (!m) i
  let W := fun k (l : Nat) => move (Z k) (V k) ((l:R)-(u:R))
  refine ⟨fun k => grid e (W k),fun k => ⟨e,W k,window_shift _ _ _ (unit k),rfl⟩,
    ?_,?_,?_⟩
  · intro n j _
    exact near_jet law (move_jet hz hv (addr e n j)) 0
  · intro n l hl contact pin
    have nm : n = (!m) := by
      unfold flatPlan at pin
      split at pin
      · contradiction
      · cases n <;> cases m <;> first | rfl | contradiction
    subst n
    rcases other l hl contact with il|jl
    · subst l
      apply first.map
      intro k hk
      refine ⟨a k,ao k,?_⟩
      change sqd (W k u) (a k) = 4
      have eq : W k u = Z k := by
        dsimp [W,move]; exact Prod.ext (by grind) (by grind)
      rwa [eq]
    · subst l
      apply second.map
      intro k hk
      refine ⟨b k,bo k,?_⟩
      change sqd (move (Z k) (V k)
        ((addr e (!m) j:R)-(addr e (!m) i:R))) (b k) = 4
      rwa [slot_gap]
  · intro n l _ s' eq
    unfold flatPlan at eq
    split at eq
    · rename_i ne
      subst n
      have ss := Option.some.inj eq
      subst s'
      exact flat_rate F.r e m s F.r_pos F.r_sq l (move_jet hz hv (addr e m l))
    · contradiction

/-- Both slope-zero and slope-nonzero pinning are now consequences
    of the four approximation properties and closedness. -/
theorem pinning (law : DenseMarks F) (t : Scale R) : Pinning F.frame :=
  ⟨realize_flat law t,realize_tilt law t⟩




/-! ## Nonzero velocities and first-order signs from connected arms -/

def retainedMarks (d : Nat) := (retained d).map odd

def KeptArms (C : Pt R → Prop) (c : Nat) :=
  ∀ d ∈ retained c, ∃ S, GenuineArm C (retainedMarks d) S

omit [IsStrictOrderedRing R] in
theorem kept_anchor {c : Nat} (_hc : c < 4) (arms : KeptArms F.C c)
    (i : Nat) (hi : i < 4) : F.C (anchor R (odd i)) := by
  have ex : ∃ d ∈ retained c, i ∈ retained d := by
    by_cases a : c ≠ 0 ∧ i ≠ 0
    · exact ⟨0,kept.mpr (by omega),kept.mpr (by omega)⟩
    by_cases b : c ≠ 1 ∧ i ≠ 1
    · exact ⟨1,kept.mpr (by omega),kept.mpr (by omega)⟩
    exact ⟨2,kept.mpr (by omega),kept.mpr (by omega)⟩
  obtain ⟨d,hd,he⟩ := ex
  obtain ⟨S,arm⟩ := arms d hd
  rw [←start_marks]
  exact arm.kept _ arm.through _ (List.mem_map.mpr ⟨i,he,rfl⟩)

noncomputable def datum (C O : Pt R → Prop) (s : Root R) : Model R :=
  ⟨C,O,fun i => cell C O (odd i),s⟩

variable {C O : Pt R → Prop} {c : Nat}

def initial (r : R) (M : Motion R) (n : Bool) :=
  sgn R n*M.a + r*(M.b+M.c)
def slope (r : R) (M : Motion R) := 2*r*M.c

omit [IsStrictOrderedRing R] in
theorem rate_formula (r : R) (M : Motion R) (n : Bool) (i : Nat) :
    proj (initial r M n) (slope r M) i =
    sgn R n*M.a + r*(M.b+(odd i:R)*M.c) := by
  have affine (j : Nat) (a b : R) : proj a b j = a + (j:R)*b := by
    induction j with
    | zero => rw [proj,Erdos188.OrderFacts.rule_natCast_zero]; grind
    | succ j ih => rw [proj,ih,Erdos188.OrderFacts.rule_natCast_succ]; grind
  rw [affine]
  unfold odd initial slope
  have two : ((2:Nat):R) = 2 := by
    change (((0+1)+1:Nat):R) = 2
    rw [Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_zero]
    grind
  rw [Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_mul,two]
  grind

theorem velocity_nontrivial (r : R) (rp : 0 < r) {M : Motion R} {S : State R → Prop}
    (s : Secant S M) :
    ¬(initial r M false = 0 ∧ initial r M true = 0 ∧ slope r M = 0) := by
  rintro ⟨a,b,h⟩
  dsimp [initial,sgn] at a b
  unfold slope at h
  have rn : r ≠ 0 := by grind
  have c0 := (Erdos188.OrderFacts.rule_of_mul_eq_zero h).resolve_left (by grind)
  have b0 := (Erdos188.OrderFacts.rule_of_mul_eq_zero (show r*M.b = 0 by grind)).resolve_left rn
  exact s.nz ⟨by grind,b0,c0⟩

theorem arm_comparison (r : R) (rs : r^2 = 3)
    {M : Motion R} {S : State R → Prop} (sec : Secant S M)
    (i : Nat) (n s e : Bool)
    (h : signOf s (proj (initial r M n) (slope r M) i)) :
    Tail fun k => compareAt
      (sqd (slot r e (addr e n i)) (markAt (M.state k) (odd i))) 4 (e == s) := by
  have inc : Erdos188.Mixed.incident e (addr e n i) (odd i) n := by
    by_cases eq : e = n
    · subst n; exact Or.inl ⟨by simp [addr],rfl⟩
    · right
      exact ⟨by simp [addr,eq,odd],by cases e <;> cases n <;> first | rfl | contradiction⟩
  rw [rate_formula] at h
  have jet := trace_incident rs inc (sec.mark (odd i))
  cases e <;> cases s <;> dsimp [sgn,compareAt,signOf] at h jet ⊢ <;>
    first | apply jet.pos; grind | apply jet.neg; grind

theorem tracks_from_arms (complete : Complete R) (env : Envelope C O)
    (root : Root R) (arms : KeptArms C c) :
    ∃ A : Nat → Bool → R, ∃ h : Nat → R, Nonzero c A h ∧
      ArmTracks (datum C O root).frame c A h := by
  have ch (d : Nat) :
      ∃ M : Motion R, d ∈ retained c → ∃ S, GenuineArm C (retainedMarks d) S ∧ Secant S M := by
    by_cases h : d ∈ retained c
    · obtain ⟨S,arm⟩ := arms _ h
      obtain ⟨M,sec⟩ := extract_secant complete root arm
      exact ⟨M,fun _ => ⟨S,arm,sec⟩⟩
    · exact ⟨⟨basicScale complete,fun _ => start R,0,0,0⟩,fun e => False.elim (h e)⟩
  let G := datum C O root
  let M := fun d => Classical.choose (ch d)
  have good (d) (hd : d ∈ retained c) : ∃ S,
      GenuineArm C (retainedMarks d) S ∧ Secant S (M d) :=
    Classical.choose_spec (ch d) hd
  refine ⟨fun d => initial G.r (M d),fun d => slope G.r (M d),?_,?_⟩
  · intro d hd
    obtain ⟨_,_,sec⟩ := good d hd
    exact velocity_nontrivial _ G.r_pos sec
  · intro d hd i hi n s dir e
    obtain ⟨S,arm,sec⟩ := good d hd
    obtain ⟨k,hk⟩ := (arm_comparison _ G.r_sq sec i n s e dir).pick
    exact ⟨markAt ((M d).state k) (odd i),
      arm.to_cell env (sec.member k) (List.mem_map.mpr ⟨i,hi,rfl⟩),hk⟩

theorem index_full (e : Bool) {j : Nat} (hj : j < 8) :
    ∃ n i, i < 4 ∧ addr e n i = j := by
  by_cases h : HMod.hMod j 2 = 0
  · refine ⟨!e,j/2,by omega,?_⟩
    have ne : e ≠ (!e) := by cases e <;> decide
    simp [addr,ne]; omega
  · refine ⟨e,j/2,by omega,?_⟩
    simp [addr,odd]; omega

theorem coord_cover (complete : Complete R) (env : Envelope C O)
    (root : Root R) (hc : c < 4) (arms : KeptArms C c) : Cover (datum C O root).frame := by
  refine ⟨fun i hi => ⟨kept_anchor (F:=datum C O root) hc arms i hi,fun _ _ => Iff.rfl⟩,
    env.excludes,fun i _ => no_straddle complete env (odd i),?_⟩
  rintro _ ⟨e,W,⟨a,v,u,rfl⟩,rfl⟩
  obtain ⟨j,hj,p⟩ := env.cover a v u
  obtain ⟨n,i,hi,haddr⟩ := index_full e hj
  refine ⟨n,i,hi,?_⟩
  change C (window a v (addr e n i))
  rwa [haddr]

def ClosedEnvelope (C : Pt R → Prop) :=
  ∀ z, ¬ C z → ∃ ε : R, 0 < ε ∧ ∀ x, sqd x z < ε → ¬ C x

/-- Pointwise geometric inputs not handled by the coordinate
    normalizations and exact pinning formulas. -/
structure PureScene (C O : Pt R → Prop) (root : Root R) (c : Nat) : Prop where
  env : Envelope C O
  closed : ClosedEnvelope C
  inside : ∀ z, O z → C z
  pair : Adjacent (datum C O root).frame
  arms : KeptArms C c
  shape : ∀ e, ShapeInput (datum C O root).frame e
  arcs : ArcInputs (datum C O root).frame c

theorem scene_data (complete : Complete R) {root : Root R} (hc : c < 4)
    (sc : PureScene C O root c) :
    ∃ A : Nat → Bool → R, ∃ h, MetricInputs (datum C O root).frame c A h := by
  obtain ⟨A,h,nz,tr⟩ := tracks_from_arms complete sc.env root sc.arms
  have pts : ∀ i < 4, C (anchor R (odd i)) :=
    kept_anchor (F:=datum C O root) hc sc.arms
  have law : Geometry (datum C O root).frame := by
    refine ⟨coord_cover complete sc.env root hc sc.arms,⟨sc.inside,sc.pair⟩,pts,?_⟩
    intro z x hz hx
    change sqd z x ≠ 4
    rw [sqd_symm]
    exact sc.env.excludes x z hx hz
  have dense : DenseMarks (datum C O root) :=
    ⟨fun i hi => sc.env.dense _ (pts i hi),sc.closed⟩
  exact ⟨A,h,law,sc.shape,nz,tr,pinning dense (basicScale complete),sc.arcs⟩

theorem pure_coordinates (complete : Complete R) (D : Nat → Prop)
    (data : ∀ c < 4, D c → ∃ (C O : Pt R → Prop) (s : Root R),
      (∀ j < 4, actualDual (datum C O s).frame j ↔ D j) ∧ PureScene C O s c) :
    ∀ c < 4, ¬ D c := by
  have law : AdditionLaw R := ⟨fun _ => by grind,fun _ _ _ _ => by grind⟩
  apply pure_metric (Pt R) D law
  intro c hc h
  obtain ⟨C,O,s,m,sc⟩ := data c hc h
  obtain ⟨A,k,hk⟩ := scene_data complete hc sc
  exact ⟨_,A,k,m,hk⟩



end Erdos188.Pure.Coordinates


/-! Section 2.1: the last adjacent pair.
    All distances are doubled. We use explicit nearby circle
    intersections, not a Jacobian or inverse-function theorem. -/

namespace Erdos188.Pure.Coordinates

open Erdos188.Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]


def plus (a b : Pt R) : Pt R := (a.1+b.1,a.2+b.2)
def diff (a b : Pt R) : Pt R := (a.1-b.1,a.2-b.2)

structure Nearby (Y : Nat → Pt R) (x : Pt R) : Prop where
  fst : Lim (fun i => (Y i).1) x.1
  snd : Lim (fun i => (Y i).2) x.2

variable {Y Z : Nat → Pt R} {a b v w : Pt R}

theorem Nearby.const (x : Pt R) : Nearby (fun _ => x) x := ⟨Lim.const _,Lim.const _⟩

theorem Nearby.add (p : Nearby Y a) (q : Nearby Z b) :
    Nearby (fun k => plus (Y k) (Z k)) (plus a b) := ⟨p.fst.add q.fst,p.snd.add q.snd⟩

theorem Nearby.sub (p : Nearby Y a) (q : Nearby Z b) :
    Nearby (fun k => diff (Y k) (Z k)) (diff a b) := ⟨p.fst.sub q.fst,p.snd.sub q.snd⟩

theorem Nearby.motion (p : Nearby Y a) (q : Nearby Z b) (d : R) :
    Nearby (fun k => move (Y k) (Z k) d) (move a b d) :=
  ⟨p.fst.add ((Lim.const d).mul q.fst),p.snd.add ((Lim.const d).mul q.snd)⟩

variable {C O : Pt R → Prop}

/-- In the usual real topology this is int C ⊆ O. -/
def Regular (C O : Pt R → Prop) :=
  ∀ x, (∀ Y, Nearby Y x → Tail (fun k => C (Y k))) → O x

theorem Nearby.off (cl : ClosedEnvelope C) (p : Nearby Y a) (h : ¬C a) :
    Tail fun k => ¬C (Y k) := by
  obtain ⟨ε,ep,d⟩ := cl a h
  have e : sqd a a < ε := by dsimp [sqd]; grind
  exact ((point_continuity a p.fst p.snd).below _ e).map (fun i hi => d _ hi)

/-- a is slot l and a+v is slot l+1. -/
def Sparse (C : Pt R → Prop) (l : Nat) (a v : Pt R) :=
  ∀ i < 8, i ≠ l → i ≠ l+1 → ¬ C (move a v ((i:R)-(l:R)))

variable {l : Nat}

theorem Sparse.near (cl : ClosedEnvelope C) (p : Sparse C l a v)
    (ha : Nearby Y a) (hv : Nearby Z v) :
    Tail fun k => Sparse C l (Y k) (Z k) := by
  apply tail_all (P:=fun i k => i ≠ l → i ≠ l+1 → ¬C (move (Y k) (Z k) ((i:R)-(l:R)))) 8
  intro i hi
  by_cases ne : i ≠ l ∧ i ≠ l+1
  · exact ((ha.motion hv _).off cl (p i hi ne.1 ne.2)).map fun k h _ _ => h
  · exact ⟨0,fun _ _ x y => (ne ⟨x,y⟩).elim⟩

omit [IsStrictOrderedRing R] in
theorem Sparse.either (env : Envelope C O) (p : Sparse C l a v) (unit : norm2 v = 4) :
    C a ∨ C (plus a v) := by
  obtain ⟨j,hj,c⟩ := env.cover (move a v (-(l:R))) v unit
  have eq : window (move a v (-(l:R))) v j = move a v ((j:R)-(l:R)) := by
    dsimp [move,window]
    exact Prod.ext (by grind) (by grind)
  rw [eq] at c
  by_cases e : j = l
  · subst j
    have id : move a v ((l:R)-(l:R)) = a := by dsimp [move]; exact Prod.ext (by grind) (by grind)
    rw [id] at c
    exact Or.inl c
  by_cases f : j = l+1
  · subst j
    have id : move a v (((l+1:Nat):R)-(l:R)) = plus a v := by
      rw [Erdos188.OrderFacts.rule_natCast_succ]
      dsimp [move,plus]; exact Prod.ext (by grind) (by grind)
    rw [id] at c
    exact Or.inr c
  exact (p j hj e f c).elim

theorem Sparse.left (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (other : ¬ C (plus a v)) : O a := by
  apply reg
  intro Y ha
  have hv := Nearby.const v
  exact ((p.near cl ha hv).both ((ha.add hv).off cl other)).map
    (fun _ h => (h.1.either env unit).resolve_right h.2)

theorem Sparse.right (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (other : ¬ C a) : O (plus a v) := by
  apply reg
  intro Y hb
  have hv := Nearby.const v
  have ha := hb.sub hv
  rw [show diff (plus a v) v = a by dsimp [diff,plus]; exact Prod.ext (by grind) (by grind)] at ha
  apply ((p.near cl ha hv).both (ha.off cl other)).map
  intro k h
  have hh := (h.1.either env unit).resolve_left h.2
  rwa [show plus (diff (Y k) v) v = Y k by
    dsimp [diff,plus]; exact Prod.ext (by grind) (by grind)] at hh

theorem Sparse.keep_right (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (other : ¬ O a) : C (plus a v) :=
  Classical.byContradiction (fun hc => other (p.left env cl reg unit hc))

theorem Sparse.keep_left (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (other : ¬ O (plus a v)) : C a :=
  Classical.byContradiction (fun hc => other (p.right env cl reg unit hc))


def crossStep (v : Pt R) (q t : R) : Pt R :=
  (q*v.1-t*v.2,q*v.2+t*v.1)
def displacement (v : Pt R) (t : R) : Pt R := (-2*t*v.2,2*t*v.1)
def chord (d : Pt R) (r : R) := correction (-1) r d.1 d.2

section Algebra
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem distance_add (a v : Pt R) : sqd a (plus a v) = norm2 v := by
  dsimp [sqd,plus,norm2]; grind

theorem cross_norm {q t : R} (unit : norm2 v = 4) (qt : q^2 = 1-t^2) :
    norm2 (crossStep v q t) = 4 := by
  calc
    _ = (q^2+t^2)*norm2 v := by dsimp [crossStep,norm2]; grind
    _ = 4 := by rw [qt,unit]; grind

theorem displacement_norm (unit : norm2 v = 4) (t : R) :
    norm2 (displacement v t) = 16*t^2 := by
  calc
    _ = 4*t^2*norm2 v := by dsimp [norm2,displacement]; grind
    _ = 16*t^2 := by rw [unit]; grind

theorem cross_match (a v : Pt R) (q t : R) :
    plus (plus a (displacement v t)) (crossStep v q (-t)) = plus a (crossStep v q t) := by
  dsimp [plus,crossStep,displacement]
  exact Prod.ext (by grind) (by grind)

end Algebra

theorem chord_match (v : Pt R) (q t : R) (nt : t ≠ 0) :
    chord (displacement v t) (q*t⁻¹) = crossStep v q t := by
  dsimp [chord,displacement,correction,crossStep]
  exact Prod.ext (by grind) (by grind)

theorem cross_near {q t : Nat → R} (v : Pt R) (hq : Lim q 1) (ht : Lim t 0) :
    Nearby (fun k => crossStep v (q k) (t k)) v := by
  have h : Nearby (fun k => crossStep v (q k) (t k)) (crossStep v 1 0) :=
    ⟨(hq.mul (Lim.const v.1)).sub (ht.mul (Lim.const v.2)),
     (hq.mul (Lim.const v.2)).add (ht.mul (Lim.const v.1))⟩
  rwa [show crossStep v 1 0 = v by
    dsimp [crossStep]; exact Prod.ext (by grind) (by grind)] at h

theorem perturb_near {t : Nat → R} (a v : Pt R) (ht : Lim t 0) :
    Nearby (fun k => plus a (displacement v (t k))) a := by
  have hd : Nearby (fun k => displacement v (t k)) (displacement v 0) :=
    ⟨((Lim.const (-2:R)).mul ht).mul (Lim.const v.2),
     ((Lim.const 2).mul ht).mul (Lim.const v.1)⟩
  have h := (Nearby.const a).add hd
  rwa [show plus a (displacement v 0) = a by
    dsimp [plus,displacement]; exact Prod.ext (by grind) (by grind)] at h

theorem cross_point (scale : Scale R) (s : Root R)
    (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (ca : C a) :
    ∃ d r, 0 < norm2 d ∧ 0 < r ∧ r^2 = ratio (norm2 d) ∧
      C (plus a d) ∧ Sparse C l a (chord d r) := by
  let q := fun k => s.root (1-(scale.val k)^2)
  have rad : Lim (fun k => 1-(scale.val k)^2) 1 := by
    have u := (Lim.const 1).sub scale.null.square
    rwa [show (1:R) - 0^2 = 1 by grind] at u
  have limq : Lim q 1 := rad.root s 1 (by grind) (by grind)
  have neg : Lim (fun k => -scale.val k) 0 := by
    have u := (Lim.const 0).sub scale.null
    rw [show (0:R) - 0 = 0 by grind] at u
    exact u.same (fun k => by grind)
  have p₁ := p.near cl (Nearby.const a) (cross_near v limq scale.null)
  have p₂ := p.near cl (perturb_near a v scale.null) (cross_near v limq neg)
  obtain ⟨k,⟨u,w⟩,h⟩ := ((p₁.both p₂).both (rad.above 0 (by grind))).pick
  let t := scale.val k
  let d := displacement v t
  have tp : 0 < t := scale.pos k
  have nz : t ≠ 0 := by grind
  have qp : 0 < q k := s.positive _ h
  have qt : (q k)^2=1-t^2 := s.square _ h
  have hp : 0 < norm2 d := by
    have sq := Erdos188.OrderFacts.rule_sq_pos nz
    rw [show norm2 d = 16*t^2 from displacement_norm unit t]; grind
  have up : norm2 (crossStep v (q k) t) = 4 := cross_norm unit qt
  have wp : norm2 (crossStep v (q k) (-t)) = 4 := cross_norm unit (by grind)
  have ob : ¬O (plus a (crossStep v (q k) t)) := by
    intro b
    exact env.excludes _ _ ca b ((distance_add _ _).trans up)
  have left : C (plus a d) := by
    apply w.keep_left env cl reg wp
    rw [cross_match]
    exact ob
  have rp := Erdos188.OrderFacts.rule_mul_pos qp (Erdos188.OrderFacts.rule_inv_pos_iff.mpr tp)
  refine ⟨d,q k*t⁻¹,hp,rp,?_,left,?_⟩
  · dsimp [ratio,d]
    rw [displacement_norm unit]
    have ne : 16*t^2 ≠ 0 := by grind
    grind
  · dsimp [d]
    rw [chord_match v _ _ nz]
    exact u


theorem lifted_intersection (s : Root R) {d : Pt R} {r : R}
    (np : 0 < norm2 d) (rp : 0 < r) (rr : r^2 = ratio (norm2 d))
    (z : Nearby Y d) :
    ∃ V : Nat → Pt R, Nearby V (chord d r) ∧
      Tail fun k => norm2 (V k) = 4 ∧ sqd (V k) (Y k) = 4 := by
  have n : Lim (fun k => norm2 (Y k)) (norm2 d) := z.fst.square.add z.snd.square
  have L : Lim (fun k => ratio (norm2 (Y k))) (ratio (norm2 d)) :=
    ((Lim.const 16).mul (n.inv np)).sub (Lim.const 1)
  have lr := L.root s r rp rr
  have live : 0 < ratio (norm2 d) := by
    rw [←rr]
    exact Erdos188.OrderFacts.rule_sq_pos (by grind)
  let V := fun k => chord (Y k) (s.root (ratio (norm2 (Y k))))
  refine ⟨V,?_,?_⟩
  · have b := (Lim.const (-1:R)).mul lr
    exact ⟨(z.fst.sub (b.mul z.snd)).mul (Lim.const 2⁻¹),
           (z.snd.add (b.mul z.fst)).mul (Lim.const 2⁻¹)⟩
  · apply ((n.above _ np).both (L.above _ live)).map
    rintro k ⟨pn,pr⟩
    apply circle_identity _ _ _ _ (by grind)
    change s.root (ratio (norm2 (Y k))) ^ 2 * norm2 (Y k) = 16 - norm2 (Y k)
    rw [s.square _ pr]
    unfold ratio
    grind

/-- Any covered left slot in an otherwise empty adjacent pair belongs
    to O. Density at the intermediate crossed point supplies a genuine
    O-anchor; the lifted intersection forces a forbidden unit neighbor. -/
theorem Sparse.promote (scale : Scale R) (s : Root R) (env : Envelope C O)
    (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (ca : C a) : O a := by
  apply Classical.byContradiction
  intro oa
  obtain ⟨d,r,np,rp,sq,cd,sp⟩ := cross_point scale s env cl reg p unit ca
  obtain ⟨Y,oy,jet⟩ := open_approx scale (env.dense _ cd)
  have ny : Nearby Y (plus a d) := ⟨jet.fst.lim,jet.snd.lim⟩
  have step := ny.sub (Nearby.const a)
  rw [show diff (plus a d) a = d by dsimp [diff,plus]; exact Prod.ext (by grind) (by grind)] at step
  obtain ⟨V,nv,circle⟩ := lifted_intersection s np rp sq step
  obtain ⟨k,gap,un,uc⟩ := ((sp.near cl (Nearby.const a) nv).both circle).pick
  apply env.excludes _ _ (gap.keep_right env cl reg un oa) (oy k)
  rw [show sqd (plus a (V k)) (Y k) = sqd (V k) (diff (Y k) a) by
    dsimp [sqd,plus,diff]; grind]
  exact uc

theorem adjacent_slots (scale : Scale R) (s : Root R)
    (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) :
    (O a ∧ ¬ C (plus a v)) ∨ (O (plus a v) ∧ ¬ C a) := by
  by_cases ca : C a
  · have oa := p.promote scale s env cl reg unit ca
    exact Or.inl ⟨oa,fun cb => env.excludes _ _ cb oa
      ((sqd_symm _ _).trans ((distance_add a v).trans unit))⟩
  · exact Or.inr ⟨p.right env cl reg unit ca,ca⟩




omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem rebase_window (x v : Pt R) (l i : Nat) :
    move (window x v l) v ((i:R)-(l:R)) = window x v i := by
  dsimp [window,move]
  exact Prod.ext (by grind) (by grind)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem window_succ (x v : Pt R) (l : Nat) :
    window x v (l+1) = plus (window x v l) v := by
  dsimp [window,plus]
  rw [Erdos188.OrderFacts.rule_natCast_succ]
  exact Prod.ext (by grind) (by grind)

/-- Apply the arbitrary adjacent-pair result to the normal-labelled
    grid of a pure configuration. -/
theorem adjacent_grid (scale : Scale R) (s : Root R)
    (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O) :
    Adjacent (datum C O s).frame := by
  rintro d hd _ ⟨⟨e,W,⟨x,v,u,rfl⟩,rfl⟩,gap⟩ n
  have p : Sparse C (2*d) (window x v (2*d)) v := by
    intro j hj ne0 ne1
    obtain ⟨k,i,hi,h⟩ := index_full e hj
    have nd : i ≠ d := by
      intro eq
      subst i
      unfold addr at h
      split at h
      · exact ne1 h.symm
      · exact ne0 h.symm
    have no : ¬C (window x v (addr e k i)) := gap k i hi nd
    rwa [rebase_window,←h]
  have h := adjacent_slots scale s env cl reg p u
  rw [←window_succ] at h
  change (O (window x v (addr e n d)) ∧ ¬C (window x v (addr e (!n) d))) ∨
    (O (window x v (addr e (!n) d)) ∧ ¬C (window x v (addr e n d)))
  cases n <;> cases e <;> first | exact h | exact h.symm

structure LocalEnvelope (C O : Pt R → Prop) : Prop where
  env : Envelope C O
  closed : ClosedEnvelope C
  inside : ∀ z, O z → C z
  regular : Regular C O

theorem pure_adjacent (complete : Complete R) (D : Nat → Prop)
    (data : ∀ c < 4, D c → ∃ (C O : Pt R → Prop) (s : Root R),
      (∀ j < 4, actualDual (datum C O s).frame j ↔ D j) ∧ LocalEnvelope C O ∧
      KeptArms C c ∧ (∀ e, ShapeInput (datum C O s).frame e) ∧
      ArcInputs (datum C O s).frame c) : ∀ c < 4, ¬ D c := by
  apply pure_coordinates complete
  intro c hc hd
  obtain ⟨C,O,s,same,loc,arms,shape,arcs⟩ := data c hc hd
  have pair := adjacent_grid (basicScale complete) s loc.env loc.closed loc.regular
  exact ⟨C,O,s,same,loc.env,loc.closed,loc.inside,pair,arms,shape,arcs⟩



end Erdos188.Pure.Coordinates


/-! The dual-mark argument does not require the path part of §5.4.
    Root tests on the opposite side recover both bracketing contacts.
    This reduction is for the pure dual branch only. -/
namespace Erdos188.Pure

/-- The sign at the lesser index, for signs s at i and !s at d. -/
def dir (i d : Nat) (s : Bool) := if i < d then s else !s

theorem flip_dir (i d : Nat) (s : Bool) : dir i d (!s) = !(dir i d s) := by
  unfold dir; split <;> rfl

theorem dir_iff {i j d : Nat} {s : Bool} :
    dir i d s = dir j d s ↔ ((i < d) ↔ (j < d)) := by
  unfold dir
  split <;> split <;> cases s <;> simp_all <;> omega

theorem oriented {T : Mask} {d i : Nat} {s n : Bool} {t : List Nat}
    (p : T n i s) (q : T n d (!s)) (ne : i ≠ d)
    (hi : i ∈ t) (hd : d ∈ t) : Opp T t n (dir i d s) := by
  unfold dir
  split
  · rename_i lt
    exact ⟨i,hi,d,hd,lt,p,q⟩
  · exact ⟨d,hd,i,hi,by omega,q,by simpa using p⟩

def Motions (T : Mask) (c : Nat) :=
  ∀ d ∈ retained c, Movable T (retained d)

theorem omit_one (c i d : Nat) : ∃ k < 4, k ≠ c ∧ i ≠ k ∧ d ≠ k := by
  by_cases z : 0 ≠ c ∧ i ≠ 0 ∧ d ≠ 0
  · exact ⟨0,by decide,z⟩
  by_cases a : 1 ≠ c ∧ i ≠ 1 ∧ d ≠ 1
  · exact ⟨1,by decide,a⟩
  by_cases b : 2 ≠ c ∧ i ≠ 2 ∧ d ≠ 2
  · exact ⟨2,by decide,b⟩
  exact ⟨3,by decide,by omega⟩

/-- If two opposing pairs share an end, one retained arm contains all
    their indices and must be stationary. -/
theorem same_dir {T : Mask} {c i j d : Nat} {n s b : Bool}
    (moves : Motions T c) (hi : i < 4) (hj : j < 4) (hd : d < 4)
    (ni : i ≠ d) (nj : j ≠ d) (meet : i = c ∨ j = c ∨ i = j)
    (a : T n i s) (a' : T n d (!s)) (u : T (!n) j b) (u' : T (!n) d (!b)) :
    dir i d s = dir j d b := by
  have pick : ∃ k < 4, k ≠ c ∧ i ≠ k ∧ j ≠ k ∧ d ≠ k := by
    rcases meet with rfl|rfl|rfl
    · obtain ⟨k,hk,x,y,z⟩ := omit_one i j d
      exact ⟨k,hk,by omega⟩
    · obtain ⟨k,hk,x,y,z⟩ := omit_one j i d
      exact ⟨k,hk,by omega⟩
    · obtain ⟨k,hk,x,y,z⟩ := omit_one c i d
      exact ⟨k,hk,by omega⟩
  obtain ⟨k,hk,ck,ik,jk,dk⟩ := pick
  have p := oriented a a' ni (t:=retained k) (kept.mpr ⟨hi,ik⟩) (kept.mpr ⟨hd,dk⟩)
  have q := oriented u u' nj (t:=retained k) (kept.mpr ⟨hj,jk⟩) (kept.mpr ⟨hd,dk⟩)
  apply Classical.byContradiction
  intro ne
  apply opp_blocks (moves k (kept.mpr ⟨hk,ck⟩)) p q
  intro up
  by_cases eq : dir i d s = up
  · exact ⟨n,eq ▸ p⟩
  · have eq' : dir j d b = up := by
      generalize dir i d s = z at *
      generalize dir j d b = y at *
      cases z <;> cases y <;> cases up <;> first | contradiction | rfl
    exact ⟨!n,eq' ▸ q⟩

/-- If all signs away from d are s and every root test in a given
    direction survives, an actual pair in that direction uses d. -/
theorem pair_at {T : Mask} {d : Nat} (hd : d < 4) {n s up : Bool}
    (same : ∀ i ∈ retained d, ∀ t, T n i t → t = s)
    (hits : ∀ r < 4, ∃ j < 4, j ≠ r ∧ T n j ((decide (j < r)) == up)) :
    T n d (!s) ∧ ∃ i ∈ retained d, T n i s ∧ dir i d s = up := by
  constructor
  · have endSign : ∃ j < 4, T n j (!s) := by
      by_cases h : up = s
      · subst up
        obtain ⟨j,hj,_,u⟩ := hits 0 (by decide)
        exact ⟨j,hj,by cases s <;> simpa using u⟩
      · obtain ⟨j,hj,ne,u⟩ := hits 3 (by decide)
        have lt : j < 3 := by omega
        refine ⟨j,hj,?_⟩
        cases up <;> cases s <;> first | contradiction | simpa [lt] using u
    obtain ⟨j,hj,u⟩ := endSign
    by_cases e : j = d
    · exact e ▸ u
    · have impossible := same j (kept.mpr ⟨hj,e⟩) _ u
      cases s <;> contradiction
  · obtain ⟨i,hi,ne,p⟩ := hits d hd
    have keptI := kept.mpr ⟨hi,ne⟩
    have eq := same i keptI _ p
    refine ⟨i,keptI,eq ▸ p,?_⟩
    rw [←eq]
    unfold dir
    split <;> rename_i lt <;> cases up <;> simp [lt]

theorem hit_pair {T : Mask} {n s t : Bool} {d : Nat} (hd : d < 4)
    (p : TiltProbes T)
    (same1 : ∀ i ∈ retained d, ∀ r, T n i r → r = s)
    (same2 : ∀ i ∈ retained d, ∀ r, T (!n) i r → r = t)
    (up : Bool) :
    (T n d (!s) ∧ ∃ i ∈ retained d, T n i s ∧ dir i d s = up) ∨
    (T (!n) d (!t) ∧ ∃ i ∈ retained d, T (!n) i t ∧ dir i d t = up) := by
  obtain ⟨m,q⟩ := p up
  by_cases e : m = n
  · subst m; exact Or.inl (pair_at hd same1 q)
  · have neq : m = (!n) := by cases m <;> cases n <;> first | contradiction | rfl
    subst m; exact Or.inr (pair_at hd same2 q)


def Endpoint (c : Nat) := c = 0 ∨ c = 3

def BothSides (U : PairMask) (c : Nat) := ∀ e, ∃ n, Has (U e) n c

/-- The bracketing needed for a circular arc can be recovered from the
    two tilt probes, the signed contact at d and the three motions. -/
theorem recover_bracket {U : PairMask} {e n η : Bool} {c d : Nat}
    (hc : c < 4) (hd : d ∈ retained c) (du : Dual (pool U) c)
    (occ : BothSides U c) (hm : Endpoint c → NoInteriorDual (pool U))
    (moves : Motions (pool U) c) (probes : TiltProbes (U (!e)))
    (fix : ∀ i ∈ retained d, ∀ r, U (!e) n i r → r = e)
    (om : U (!e) (!n) d (!η))
    (lock : ∀ i ∈ retained d, ∀ r, pool U (!n) i r → r = η) :
    (d = 1 ∨ d = 2) ∧ (∃ i < d, U (!e) (!n) i η) ∧
      (∃ j < 4, d < j ∧ U (!e) (!n) j η) := by
  obtain ⟨d4,dc⟩ := kept.mp hd
  have cmark := kept.mpr (show c < 4 ∧ c ≠ d from ⟨hc,Ne.symm dc⟩)
  have mc : pool U (!n) c η := by
    have h : Has (pool U) (!n) c := by cases n; exact du.2; exact du.1
    obtain ⟨t,ht⟩ := h
    exact (lock c cmark t ht) ▸ ht
  have md : pool U (!n) d (!η) := ⟨!e,om⟩
  have fit := hit_pair d4 probes fix
    (fun i hi r hr => lock i hi r ⟨!e,hr⟩)
  have away : ∃ j ∈ retained d, U (!e) (!n) j η ∧ dir j d η ≠ dir c d η := by
    rcases fit (!(dir c d η)) with ⟨nd,i,hi,u,eq⟩ | ⟨_,j,hj,v,eq⟩
    · obtain ⟨i4,id⟩ := kept.mp hi
      have same := same_dir moves i4 hc d4 id (Ne.symm dc) (Or.inr (Or.inl rfl))
        (n:=n) (s:=e) ⟨!e,u⟩ ⟨!e,nd⟩ mc md
      rw [same] at eq
      exact False.elim ((show ∀ r : Bool, r ≠ (!r) by decide) _ eq)
    · exact ⟨j,hj,v,by rw [eq]; cases dir c d η <;> decide⟩
  obtain ⟨j,hj,v,diff⟩ := away
  obtain ⟨j4,jd⟩ := kept.mp hj
  have splitSides : ¬(j < d ↔ c < d) := mt dir_iff.mpr diff
  have di : d = 1 ∨ d = 2 := by omega
  have near : ∃ i ∈ retained d, U (!e) (!n) i η ∧ dir i d η = dir c d η := by
    rcases fit (dir c d η) with ⟨nd,i,hi,u,eq⟩ | ⟨_,m,hg,g,ok⟩
    · have inner : ¬Endpoint c := by
        intro endpt
        exact separate (hm endpt) di n ⟨!e,!e,nd⟩ ⟨!η,md⟩
      have cI : c = 1 ∨ c = 2 := by unfold Endpoint at inner; omega
      obtain ⟨i4,id⟩ := kept.mp hi
      by_cases ij : i = j
      · have p := same_dir moves i4 j4 d4 id jd (Or.inr (Or.inr ij))
          (n:=n) (s:=e) ⟨!e,u⟩ ⟨!e,nd⟩ (b:=η) ⟨!e,v⟩ md
        exact (diff (p.symm.trans eq)).elim
      have ci : dir c d e = dir i d e := dir_iff.mpr (by omega)
      obtain ⟨m,r,h⟩ := occ (!e)
      by_cases mn : m = n
      · subst m
        have nr := fix c cmark r h
        subst r
        have p := same_dir moves hc j4 d4 (Ne.symm dc) jd (Or.inl rfl)
          (n:=n) (s:=e) ⟨!e,h⟩ ⟨!e,nd⟩ (b:=η) ⟨!e,v⟩ md
        exact (diff (p.symm.trans (ci.trans eq))).elim
      · have mb : m = (!n) := by cases m <;> cases n <;> first | rfl | contradiction
        subst m
        exact ⟨c,cmark,(lock c cmark r ⟨!e,h⟩) ▸ h,rfl⟩
    · exact ⟨m,hg,g,ok⟩
  obtain ⟨i,hi,u,eq⟩ := near
  obtain ⟨i4,id⟩ := kept.mp hi
  have sides := dir_iff.mp eq
  by_cases l : i < d
  · exact ⟨di,⟨i,l,u⟩,j,j4,by omega,v⟩
  · exact ⟨di,⟨j,by omega,v⟩,i,i4,by omega,u⟩

/-- The reduced one-arm rule makes NO bracketing or position assumption. -/
def ReducedMirror (U : PairMask) (c : Nat) :=
  ∀ e n, ∀ d ∈ retained c, Alternates (U e) n d →
    (∀ i ∈ retained d, ∀ r, U (!e) n i r → r = e) ∧
    ∃ η, U (!e) (!n) d (!η) ∧
      ∀ i ∈ retained d, ∀ r, pool U (!n) i r → r = η

theorem restore_mirror {U : PairMask} {c : Nat} (hc : c < 4)
    (du : Dual (pool U) c) (occ : BothSides U c)
    (hm : Endpoint c → NoInteriorDual (pool U))
    (moves : Motions (pool U) c) (probes : ∀ e, TiltProbes (U e))
    (a : ReducedMirror U c) : MirrorLaw U c := by
  intro e n d hd alt
  obtain ⟨fix,η,om,lock⟩ := a e n d hd alt
  obtain ⟨di,br⟩ := recover_bracket hc hd du occ hm moves (probes (!e)) fix om lock
  exact ⟨di,fix,η,om,lock,br⟩




structure ReducedData (U : PairMask) (c : Nat) : Prop where
  flat : ∀ e, FlatProbes (U e)
  tilt : ∀ e, TiltProbes (U e)
  shape : ∀ e, Shape (U e)
  both : BothSides U c
  moves : Motions (pool U) c
  law : ReducedMirror U c

theorem ReducedData.full {U : PairMask} {c : Nat} (r : ReducedData U c)
    (hc : c < 4) (du : Dual (pool U) c)
    (hm : Endpoint c → NoInteriorDual (pool U)) : Admissible U c :=
  ⟨r.flat,r.tilt,r.shape,restore_mirror hc du r.both hm r.moves r.tilt r.law,r.moves⟩

theorem no_reduced_dual {D : Nat → Prop}
    (data : ∀ c < 4, D c → ∃ U, ReducedData U c ∧
      ∀ i < 4, Dual (pool U) i ↔ D i) : ∀ c < 4, ¬D c := by
  have inner (j : Nat) (h : j = 1 ∨ j = 2) : ¬D j := by
    intro yes
    obtain ⟨U,r,u⟩ := data j (by omega) yes
    have du := (u j (by omega)).mpr yes
    have full := r.full (by omega) du (fun ep => False.elim (by unfold Endpoint at ep; omega))
    rcases h with rfl|rfl
    · exact forbid_one full du
    · exact forbid_two full du
  apply no_dual_status
  intro c hc active
  obtain ⟨U,r,u⟩ := data c hc active
  refine ⟨U,r.full hc ((u c hc).mpr active) ?_,u⟩
  intro _ j hj s t p q
  have ji : j = 1 ∨ j = 2 := by simpa using hj
  exact inner j ji ((u j (by omega)).mp ⟨⟨s,p⟩,⟨t,q⟩⟩)



end Erdos188.Pure
