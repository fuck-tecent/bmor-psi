import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq

namespace Switch
def binBit (b : Bool) (n : Nat) : Nat := cond b (2 * n + 1) (2 * n)
abbrev R := Fin 10
abbrev A := Fin 3
abbrev J := Fin 2
abbrev Shadow := A → A → R → R
def main (a : J) : A := if a = 0 then 1 else 2
def other (a : J) : A := if a = 0 then 2 else 1
namespace BucketProof

def bit (r c : R) : Nat := 2 ^ (10*r.val + c.val)

def flags (q : Shadow) (a : J) (r c : R) : Nat :=
   2 ^ c.val |||
   (if c = q (other a) 0 r then 1024 else 0) |||
   (if c = q (other a) 1 r then 2048 else 0) |||
   (if c = q (other a) 2 r then 4096 else 0)

def opts (q : Shadow) (a : J) (h t r : R) : List (Nat × Nat) :=
   (List.finRange 10).filterMap (fun c =>
     if (∀ v, c ≠ q (main a) v r) ∧
       (c = q 0 0 r ↔ r = h) ∧ (c = q 0 1 r ↔ r = t)
     then some (flags q a r c, bit r c) else none)

def run : List (List (Nat × Nat)) → Nat → Nat → List Nat
 | [], m, z => if m &&& 8191 = 8191 then [z] else []
 | row :: rest, m, z => row.flatMap (fun p =>
     if m &&& p.1 &&& 8191 = 0 then run rest (m ||| p.1) (z ||| p.2) else [])

def enumSet (q : Shadow) (a : J) (h t : R) (rs : List R) : List Nat :=
  run (rs.map (opts q a h t)) 0 0

end BucketProof

namespace Net
abbrev Line := R × Nat

def compat (a b : J) (h k : R) (x y : Line) : Bool :=
  let z := x.2 &&& y.2
  if a == b then
    x.1 != y.1 && z == 0
  else
    (h != k || x.1 != y.1) && z != 0 && (z &&& (z-1)) == 0

abbrev Key := J × R
abbrev Pool := Key → List Line

def sortRows (h t : R) : List R :=
  h :: t :: (([5,6,7,8,9,0,1,3,4,2] : List R).filter (fun r => r != h && r != t))

def candidates (q : Shadow) (k : Key) : List Line :=
  (List.finRange 10).flatMap fun t =>
    if (t ∈ ([0,1,5,6,7,8,9] : List R) ∧ t ≠ k.2 ∧ q 0 1 t ≠ q 0 0 k.2) then
      (BucketProof.enumSet q k.1 k.2 t (sortRows k.2 t)).map fun z => (t,z)
    else []

def mask (a b : J) (h k : R) (x : Line) : List Line → Nat
  | [] => 0
  | y :: ys => binBit (compat a b h k x y) (mask a b h k x ys)

end Net
end Switch

namespace Switch

def anchor : Fin 9 → R × R :=
    ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]
def z3Val : Fin 9 → A → A := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, by omega⟩]
def marks : List (R × R × A × A) :=
    [(0, 2, 1, 1), (0, 8, 2, 1), (0, 9, 2, 2), (1, 4, 2, 2), (1, 6, 1, 0), (1, 9, 2, 0), (3, 1, 1, 0), (3, 6, 2, 1), (3, 8, 2, 0), (4, 5, 1, 1), (4, 7, 1, 0), (4, 8, 2, 2), (4, 9, 2, 1), (5, 1, 2, 0), (5, 7, 2, 1), (5, 9, 1, 1), (6, 1, 2, 2), (6, 4, 1, 1), (6, 9, 1, 0), (7, 3, 2, 2), (7, 4, 2, 1), (7, 5, 2, 0), (7, 7, 1, 1), (7, 8, 1, 0), (8, 2, 1, 0), (8, 5, 2, 1), (8, 7, 2, 2), (8, 8, 1, 1), (9, 2, 2, 1), (9, 3, 1, 1), (9, 4, 1, 0), (9, 6, 2, 2), (9, 7, 2, 0)]
def valid : Shadow → Prop := fun q =>
    (∀ a v, Function.Bijective (q a v)) ∧
    (∀ a v w r, q a v r = q a w r → v = w) ∧
    (∀ i a, q a (z3Val i a) (anchor i).1 = (anchor i).2) ∧
    (∀ a b v w r, a ≠ b → q a v r = q b w r →
      ∃ i, anchor i = (r, q a v r)) ∧
    (∀ m ∈ marks, q m.2.2.1 m.2.2.2 m.1 = m.2.1)

def bigHome : Shadow → R → Prop := fun q h =>
    ∀ a : J, ∀ v : A, q (main a) v h ≠ q 0 0 h
def geometry : Shadow → (R → R) → (J → R → R) → Prop :=
    fun q σ s =>
      Function.Bijective σ ∧
      (∀ r, q 0 0 (σ r) = q 0 1 r) ∧
      (∀ a, Function.Bijective (s a)) ∧
      (∀ r, r ≠ σ r ∧ r ≠ s 0 r ∧ r ≠ s 1 r ∧
        σ r ≠ s 0 r ∧ σ r ≠ s 1 r ∧ s 0 r ≠ s 1 r) ∧
      (∀ a v r h, q (main a) v h = q 0 0 h →
        (s a r = h ↔ q (main a) v r = q 0 1 r))
def liftOn : Shadow → (J → R → R) → Finset R → Prop :=
    fun q s S =>
      ∃ F : J → R → R → R,
        (∀ a h, h ∈ S →
          Function.Bijective (F a h) ∧
          (∀ r v, F a h r ≠ q (main a) v r) ∧
          (∀ r, F a h r = q 0 0 r ↔ r = h) ∧
          (∀ r, F a h r = q 0 1 r ↔ s a r = h) ∧
          (∀ v : A, ∃! r, F a h r = q (other a) v r)) ∧
        (∀ a h k, h ∈ S → k ∈ S → h ≠ k → ∀ r, F a h r ≠ F a k r) ∧
        (∀ h k, h ∈ S → k ∈ S → ∃! r, F 0 h r = F 1 k r)

def homes : Finset R := {3, 4, 5, 6, 7, 8, 9}

end Switch

namespace Switch

variable {q : Shadow} {σ τ : R → R} {s t : J → R → R}

/-- Every intersection of the first transversal with another axis comes from
one of the three anchors having first coordinate label zero. -/
theorem hit_first (hq : valid q) (a : J) (v : A) (h : R)
    (he : q (main a) v h = q 0 0 h) : h = 0 ∨ h = 1 ∨ h = 2 := by
  have hne : ∀ a : J, 0 ≠ main a := by decide +kernel
  obtain ⟨i, hi⟩ := hq.2.2.2.1 0 (main a) 0 v h (hne a) he.symm
  have ha := hq.2.2.1 i 0
  rw [hi] at ha
  have hz := hq.2.1 0 (z3Val i 0) 0 h ha
  have tab : ∀ i : Fin 9, z3Val i 0 = 0 →
      (anchor i).1 = 0 ∨ (anchor i).1 = 1 ∨ (anchor i).1 = 2 := by decide +kernel
  simpa only [hi] using tab i hz

theorem bigHome_iff (hq : valid q) (h : R) : bigHome q h ↔ h ∈ homes := by
  have hm : ∀ h : R, h ∈ homes ↔ ¬ (h = 0 ∨ h = 1 ∨ h = 2) := by decide +kernel
  rw [hm]
  constructor
  · intro hb
    rintro (rfl | rfl | rfl)
    · exact hb 0 0 ((hq.2.2.1 0 1).trans (hq.2.2.1 0 0).symm)
    · exact hb 0 1 ((hq.2.2.1 1 1).trans (hq.2.2.1 1 0).symm)
    · exact hb 0 2 ((hq.2.2.1 2 1).trans (hq.2.2.1 2 0).symm)
  · exact fun hn a v he => hn (hit_first hq a v h he)

theorem sigma_unique (hq : valid q) (hs : geometry q σ s) (ht : geometry q τ t) :
    σ = τ := by
  funext r
  exact (hq.1 0 0).injective ((hs.2.1 r).trans (ht.2.1 r).symm)

theorem sigma_iff (hq : valid q) (hs : geometry q σ s) (r h : R) :
    σ r = h ↔ q 0 1 r = q 0 0 h := by
  rw [← hs.2.1 r]
  exact (hq.1 0 0).injective.eq_iff.symm

def fixed (s : J → R → R) : Prop :=
  s 0 2 = 0 ∧ s 0 3 = 1 ∧ s 0 4 = 2 ∧
  s 1 4 = 0 ∧ s 1 2 = 1 ∧ s 1 3 = 2

theorem geometry_fixed (hq : valid q) (hs : geometry q σ s) : fixed s := by
  have H := hs.2.2.2.2
  have h := hq.2.2.1
  exact ⟨(H 0 0 2 0 ((h 0 1).trans (h 0 0).symm)).mpr ((h 3 1).trans (h 3 0).symm),
    (H 0 1 3 1 ((h 1 1).trans (h 1 0).symm)).mpr ((h 4 1).trans (h 4 0).symm),
    (H 0 2 4 2 ((h 2 1).trans (h 2 0).symm)).mpr ((h 5 1).trans (h 5 0).symm),
    (H 1 0 4 0 ((h 0 2).trans (h 0 0).symm)).mpr ((h 5 2).trans (h 5 0).symm),
    (H 1 1 2 1 ((h 1 2).trans (h 1 0).symm)).mpr ((h 3 2).trans (h 3 0).symm),
    (H 1 2 3 2 ((h 2 2).trans (h 2 0).symm)).mpr ((h 4 2).trans (h 4 0).symm)⟩

def freeRows : Finset R := {0,1,5,6,7,8,9}

theorem geometry_free (hq : valid q) (hs : geometry q σ s) (a : J) (r : R) :
    s a r ∈ homes ↔ r ∈ freeRows := by
  obtain ⟨h02,h03,h04,h14,h12,h13⟩ := geometry_fixed hq hs
  have hm : ∀ h : R, h ∈ homes ↔ ¬ (h = 0 ∨ h = 1 ∨ h = 2) := by decide +kernel
  have hr : ∀ r : R, r ∈ freeRows ↔ ¬ (r = 2 ∨ r = 3 ∨ r = 4) := by decide +kernel
  rw [hm, hr]
  have hinj := (hs.2.2.1 a).injective
  have haa : ∀ i : J, i = 0 ∨ i = 1 := by decide +kernel
  rcases haa a with rfl | rfl
  · rw [← h02, ← h03, ← h04, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff]
  · rw [← h14, ← h12, ← h13, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff]
    tauto

/-- At a free row, the two axes give distinct permitted homes.
These domains depend on the shadow only through σ. -/
theorem geometry_row (hq : valid q) (hs : geometry q σ s) {r : R} (hr : r ∈ freeRows) :
    s 0 r ∈ (homes.erase r).erase (σ r) ∧
    s 1 r ∈ (homes.erase r).erase (σ r) ∧ s 0 r ≠ s 1 r := by
  obtain ⟨_,h0,h1,hσ0,hσ1,hne⟩ := hs.2.2.2.1 r
  simp only [Finset.mem_erase]
  exact ⟨⟨hσ0.symm,h0.symm,(geometry_free hq hs 0 r).mpr hr⟩,
    ⟨hσ1.symm,h1.symm,(geometry_free hq hs 1 r).mpr hr⟩, hne⟩

theorem geometry_image (hq : valid q) (hs : geometry q σ s) (a : J) :
    freeRows.image (s a) = homes := by
  ext h
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact (geometry_free hq hs a r).mpr hr
  · intro hh
    obtain ⟨r,rfl⟩ := (hs.2.2.1 a).surjective h
    exact ⟨r,(geometry_free hq hs a r).mp hh,rfl⟩

theorem geometry_return (hq : valid q) (hs : geometry q σ s) {h : R} (hh : h ∈ homes) :
    ∃ r t : R,
      r ∈ freeRows ∧ t ∈ freeRows ∧ s 0 r = h ∧ s 1 t = h ∧ r ≠ t ∧
      r ≠ h ∧ t ≠ h ∧ σ r ≠ h ∧ σ t ≠ h := by
  obtain ⟨r,hr⟩ := (hs.2.2.1 0).surjective h
  obtain ⟨t,ht⟩ := (hs.2.2.1 1).surjective h
  have h0 := hs.2.2.2.1 r
  have h1 := hs.2.2.2.1 t
  refine ⟨r,t,(geometry_free hq hs 0 r).mp (hr.symm ▸ hh),
    (geometry_free hq hs 1 t).mp (ht.symm ▸ hh),hr,ht,?_,?_,?_,?_,?_⟩
  · intro e
    subst t
    exact h0.2.2.2.2.2 (hr.trans ht.symm)
  · exact hr ▸ h0.2.1
  · exact ht ▸ h1.2.2.1
  · exact hr ▸ h0.2.2.2.1
  · exact ht ▸ h1.2.2.2.2.1

/-- An upper-bound search only needs the two permutations with six fixed
entries and the pointwise tests on the seven remaining rows.  The σ test
can be read directly from columns of the shadow. -/
def reducedGeometry (q : Shadow) (s : J → R → R) : Prop :=
  fixed s ∧ (∀ a, Function.Bijective (s a)) ∧
  ∀ r ∈ freeRows,
    s 0 r ∈ homes ∧ s 1 r ∈ homes ∧ s 0 r ≠ s 1 r ∧
    r ≠ s 0 r ∧ r ≠ s 1 r ∧
    q 0 1 r ≠ q 0 0 (s 0 r) ∧ q 0 1 r ≠ q 0 0 (s 1 r)

theorem reduce_geometry (hq : valid q) (hs : geometry q σ s) : reducedGeometry q s := by
  refine ⟨geometry_fixed hq hs, hs.2.2.1, ?_⟩
  intro r hr
  obtain ⟨_,h0,h1,hσ0,hσ1,hne⟩ := hs.2.2.2.1 r
  exact ⟨(geometry_free hq hs 0 r).mpr hr,(geometry_free hq hs 1 r).mpr hr,
    hne,h0,h1,fun e => hσ0 ((sigma_iff hq hs r _).mpr e),
    fun e => hσ1 ((sigma_iff hq hs r _).mpr e)⟩

theorem upper_of_reduced
    (H : ∀ (q : Shadow) (s : J → R → R), valid q → reducedGeometry q s →
      ∃ S : Finset R, S.card = 4 ∧ S ⊆ homes ∧ ¬ liftOn q s S) :
    ∀ (q : Shadow) (σ : R → R) (s : J → R → R), valid q → geometry q σ s →
      ∃ S : Finset R, S.card ≤ 4 ∧ (∀ h ∈ S, bigHome q h) ∧ ¬ liftOn q s S := by
  intro Q P T hQ hT
  obtain ⟨S,hc,hm,hn⟩ := H Q T hQ (reduce_geometry hQ hT)
  exact ⟨S,hc.le,fun h hh => (bigHome_iff hQ h).mpr (hm hh),hn⟩

end Switch


namespace Switch

def Good (q : Shadow) (a : J) (h t : R) (f : R → R) : Prop :=
    Function.Bijective f ∧
    (∀ r v, f r ≠ q (main a) v r) ∧
    (∀ r, f r = q 0 0 r ↔ r = h) ∧
    (∀ r, f r = q 0 1 r ↔ r = t) ∧
    (∀ v : A, ∃! r, f r = q (other a) v r)

def encode (f : R → R) : Nat :=
  (List.finRange 10).foldr (fun r x => 2 ^ (10*r.val + (f r).val) ||| x) 0

namespace BucketProof

theorem flags_spec (q : Shadow) (a : J) (r c : R) (i : Fin 13) :
    (flags q a r c).testBit i.val = true ↔
      if hi : i.val < 10 then c = (⟨i.val, hi⟩ : R)
      else c = q (other a) ⟨i.val - 10, by omega⟩ r := by
  have help : ∀ (c : R) (x y z : Bool) (i : Fin 13),
      (2 ^ c.val ||| (if x then 1024 else 0) ||| (if y then 2048 else 0) |||
       (if z then 4096 else 0) : Nat).testBit i.val = true ↔
      if hi : i.val < 10 then c = (⟨i.val, hi⟩ : R) else
        if i.val = 10 then x = true else if i.val = 11 then y = true else z = true := by
    decide +kernel
  have hx := help c (decide (c = q (other a) 0 r))
    (decide (c = q (other a) 1 r)) (decide (c = q (other a) 2 r)) i
  simp only [decide_eq_true_eq] at hx
  unfold flags
  rw [hx]
  fin_cases i <;> rfl

theorem exact_hit {q : Shadow} {a : J} {h t : R} {f : R → R} (hf : Good q a h t f) (i : Fin 13) :
    ∃! r : R, (flags q a r (f r)).testBit i.val = true := by
  simp only [flags_spec]
  by_cases hi : i.val < 10
  · simp only [dite_eq_left hi]
    obtain ⟨r, hr⟩ := hf.1.2 ⟨i.val, hi⟩
    exact ⟨r, hr, fun _ hx => hf.1.1 (hx.trans hr.symm)⟩
  · simp only [dite_eq_right hi]
    exact hf.2.2.2.2 ⟨i.val - 10, by omega⟩

theorem has_opt {q : Shadow} {a : J} {h t : R} {f : R → R} (hf : Good q a h t f) (r : R) :
    (flags q a r (f r), bit r (f r)) ∈ opts q a h t r := by
  apply List.mem_filterMap.mpr
  exact ⟨f r, List.mem_finRange _, ite_eq_left ⟨hf.2.1 r, hf.2.2.1 r, hf.2.2.2.1 r⟩⟩

theorem disj {m u : Nat}
    (hd : ∀ i : Fin 13, m.testBit i.val = true → u.testBit i.val ≠ true) :
    m &&& u &&& 8191 = 0 := by
  change m &&& u &&& (2^13-1) = 0
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · have hn : m.testBit i = true → u.testBit i ≠ true := hd ⟨i, hi⟩
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]; simp [hi]
    simpa using hn
  · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]; simp [hi]

theorem filled {m : Nat} (hd : ∀ i : Fin 13, m.testBit i.val = true) :
    m &&& 8191 = 8191 := by
  change m &&& (2^13-1) = 2^13-1
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · have hn : m.testBit i = true := hd ⟨i,hi⟩
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]; simp [hi, hn]
  · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]; simp [hi]

def pack (f : R → R) (rs : List R) : Nat :=
  rs.foldr (fun r x => bit r (f r) ||| x) 0

theorem pack_spec (f : R → R) (rs : List R) (i : Nat) :
    (pack f rs).testBit i = true ↔ ∃ r ∈ rs, (bit r (f r)).testBit i = true := by
  induction rs with
  | nil => simp [pack]
  | cons r rs ih =>
    change (bit r (f r) ||| pack f rs).testBit i = true ↔ _
    simp [ih]

theorem pack_eq {rs : List R} (f : R → R) (hall : ∀ r : R, r ∈ rs) :
    pack f rs = encode f := by
  change pack f rs = pack f (List.finRange 10)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, pack_spec, pack_spec]
  simp only [hall, List.mem_finRange]

theorem search_mem {q : Shadow} {a : J} {h t : R} {f : R → R} (hf : Good q a h t f)
    (rs : List R) (m z : Nat) (hn : rs.Nodup)
    (hs : ∀ i : Fin 13, m.testBit i.val = true ↔
       ¬ ∃ t ∈ rs, (flags q a t (f t)).testBit i.val = true) :
    z ||| pack f rs ∈ run (rs.map (opts q a h t)) m z := by
  induction rs generalizing m z with
  | nil =>
    have hx := filled (m := m) (fun i => (hs i).mpr (by simp))
    simp [run, pack, hx]
  | cons r rs ih =>
    obtain ⟨hr,hnd⟩ := List.nodup_cons.mp hn
    have hd : m &&& flags q a r (f r) &&& 8191 = 0 := by
      apply disj
      intro i hm ht
      exact (hs i).mp hm ⟨r, List.mem_cons_self, ht⟩
    have hs' : ∀ i : Fin 13, (m ||| flags q a r (f r)).testBit i.val = true ↔
          ¬ ∃ t ∈ rs, (flags q a t (f t)).testBit i.val = true := by
      intro i
      rw [Nat.testBit_or, Bool.or_eq_true, hs]
      constructor
      · rintro (hnone|hit) ⟨t, ht, hft⟩
        · exact hnone ⟨t, List.mem_cons_of_mem _ ht, hft⟩
        · exact hr ((exact_hit hf i).unique hft hit ▸ ht)
      · intro hrem
        by_cases hit : (flags q a r (f r)).testBit i.val = true
        · exact Or.inr hit
        · left
          rintro ⟨t, ht, hft⟩
          rcases List.mem_cons.mp ht with he|ht
          · exact hit (he ▸ hft)
          · exact hrem ⟨t,ht,hft⟩
    rw [List.map_cons, run, List.mem_flatMap]
    refine ⟨_, has_opt hf r, ?_⟩
    change z ||| (bit r (f r) ||| pack f rs) ∈
      if m &&& flags q a r (f r) &&& 8191 = 0 then
        run (rs.map (opts q a h t)) (m ||| flags q a r (f r)) (z ||| bit r (f r)) else []
    rw [ite_eq_left hd, ← Nat.or_assoc]
    exact ih _ _ hnd hs'

theorem bucket_mem {q : Shadow} {a : J} {h t : R} {f : R → R} (hf : Good q a h t f) (rs : List R)
    (hn : rs.Nodup) (hall : ∀ r : R, r ∈ rs) :
    encode f ∈ enumSet q a h t rs := by
  have hs : ∀ i : Fin 13, (0 : Nat).testBit i.val = true ↔
       ¬ ∃ t ∈ rs, (flags q a t (f t)).testBit i.val = true := by
    intro i
    obtain ⟨r, hhit, _⟩ := exact_hit hf i
    exact ⟨fun H => by simp at H, fun H => False.elim (H ⟨r,hall r,hhit⟩)⟩
  have hx := search_mem hf rs 0 0 hn hs
  rw [Nat.zero_or, pack_eq f hall] at hx
  exact hx

end BucketProof

end Switch


namespace Switch.Net

def fits (P : Pool) (s : J → R → R) (ks : List Key) (w : Key → Line) : Prop :=
  (∀ k ∈ ks, w k ∈ P k ∧ s k.1 (w k).1 = k.2) ∧
  ks.Pairwise (fun k l => compat k.1 l.1 k.2 l.2 (w k) (w l) = true)

def Shape (ks : List Key) : Prop :=
  ks.Nodup ∧ (ks.map Prod.snd).toFinset.card ≤ 4 ∧ ∀ k ∈ ks, k.2 ∈ homes

def AllLift (q : Shadow) (s : J → R → R) : Prop :=
  ∀ S : Finset R, S.card ≤ 4 → S ⊆ homes → liftOn q s S

end Switch.Net

namespace Switch.Net
namespace LiftDetail

def pos (f : R → R) (r : R) : Nat := 10 * r.val + (f r).val

theorem test_encode (f : R → R) (i : Nat) :
    (encode f).testBit i = true ↔ ∃ r, pos f r = i := by
  change (BucketProof.pack f (List.finRange 10)).testBit i = true ↔ _
  rw [BucketProof.pack_spec]
  simp [BucketProof.bit, Nat.testBit_two_pow, pos]

theorem test_common (f g : R → R) (i : Nat) :
    (encode f &&& encode g).testBit i = true ↔ ∃ r, f r = g r ∧ pos f r = i := by
  rw [Nat.testBit_and, Bool.and_eq_true, test_encode, test_encode]
  constructor
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    refine ⟨r,?_,hr⟩
    unfold pos at hr hs
    have he := hr.trans hs.symm
    have hrs : r = s := by
      apply Fin.ext
      have hr₁ := (f r).isLt
      have hs₁ := (g s).isLt
      omega
    subst s
    exact Fin.ext (Nat.add_left_cancel he)
  · rintro ⟨r,he,hr⟩
    exact ⟨⟨r,hr⟩, ⟨r,by simpa [pos, he] using hr⟩⟩

theorem same (a : J) (h k t u : R) (f g : R → R)
    (htu : t ≠ u) (hd : ∀ r, f r ≠ g r) :
    compat a a h k (t,encode f) (u,encode g) = true := by
  have hz : encode f &&& encode g = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, test_common]
    simp [hd]
  simp [compat, htu, hz]

theorem cross (a b : J) (h k t u : R) (f g : R → R) (hab : a ≠ b)
    (hsep : h ≠ k ∨ t ≠ u) (ho : ∃! r, f r = g r) :
    compat a b h k (t,encode f) (u,encode g) = true := by
  obtain ⟨r,hr,hu⟩ := ho
  have hz : encode f &&& encode g = 2 ^ pos f r := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, test_common, Nat.testBit_two_pow, decide_eq_true_iff]
    constructor
    · rintro ⟨s,hs,hp⟩
      rwa [hu s hs] at hp
    · exact fun hp => ⟨r,hr,hp⟩
  have ht := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mpr
      (show (encode f &&& encode g).isPowerOfTwo from ⟨pos f r, hz⟩)
  simp [compat, hab, ht.1, ht.2, hsep]

variable {q : Shadow} {s : J → R → R}

theorem allowed (g : reducedGeometry q s) (a : J) (h t : R)
    (hh : h ∈ homes) (ht : s a t = h) :
    t ∈ freeRows ∧ t ≠ h ∧ q 0 1 t ≠ q 0 0 h := by
  subst h
  have hax : ∀ a : J, a = 0 ∨ a = 1 := by decide +kernel
  have hfree : t ∈ freeRows := by
    obtain ⟨h02,h03,h04,h14,h12,h13⟩ := g.1
    have hr : ∀ r : R, r ∉ freeRows → r = 2 ∨ r = 3 ∨ r = 4 := by decide +kernel
    by_contra hn
    rcases hax a with rfl|rfl <;> rcases hr t hn with rfl|rfl|rfl <;>
      simp only [h02,h03,h04,h14,h12,h13] at hh <;> exact (by decide +kernel : _ ∉ homes) hh
  obtain ⟨_,_,_,h0,h1,e0,e1⟩ := g.2.2 t hfree
  rcases hax a with rfl|rfl
  · exact ⟨hfree,h0,e0⟩
  · exact ⟨hfree,h1,e1⟩

theorem candidate {a : J} {h t : R} {f : R → R}
    (ht : t ∈ freeRows ∧ t ≠ h ∧ q 0 1 t ≠ q 0 0 h) (hf : Good q a h t f) :
    (t,encode f) ∈ candidates q (a,h) := by
  apply List.mem_flatMap.mpr
  refine ⟨t, List.mem_finRange _, ?_⟩
  have ft : ∀ r : R, r ∈ freeRows → r ∈ ([0,1,5,6,7,8,9] : List R) := by decide +kernel
  rw [ite_eq_left (And.intro (ft _ ht.1) ht.2)]
  have hn : ∀ h t : R, t ≠ h → (sortRows h t).Nodup := by decide +kernel
  have hall : ∀ h t r : R, r ∈ sortRows h t := by decide +kernel
  exact List.mem_map.mpr ⟨_,BucketProof.bucket_mem hf _ (hn h t ht.2.1) (hall h t),rfl⟩

end LiftDetail

theorem fits_of_lift {q : Shadow} {s : J → R → R} (g : reducedGeometry q s)
    (hl : AllLift q s) {ks : List Key} (hs : Shape ks) :
    ∃ w, fits (candidates q) s ks w := by
  let S := (ks.map Prod.snd).toFinset
  have hmem : ∀ k ∈ ks, k.2 ∈ S := fun k hk =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,hk,rfl⟩)
  have hsub : S ⊆ homes := by
    intro h hh
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
    exact hs.2.2 k hk
  obtain ⟨F,hF,hd,ho⟩ := hl S hs.2.1 hsub
  let t : J → R → R := fun a => Function.invFun (s a)
  have hr : ∀ a h, s a (t a h) = h := fun a =>
    Function.rightInverse_invFun (g.2.1 a).surjective
  let w : Key → Line := fun k => (t k.1 k.2, encode (F k.1 k.2))
  refine ⟨w, ?_, hs.1.pairwise_of_forall_ne ?_⟩
  · rintro ⟨a,h⟩ hk
    refine ⟨?_,hr a h⟩
    apply LiftDetail.candidate (LiftDetail.allowed g a h (t a h) (hs.2.2 _ hk) (hr a h))
    obtain ⟨hb,hn,h0,h1,hu⟩ := hF a h (hmem _ hk)
    refine ⟨hb,hn,h0,fun r => (h1 r).trans ?_,hu⟩
    exact ⟨fun he => (g.2.1 a).injective (he.trans (hr a h).symm),
           fun he => he.symm ▸ hr a h⟩
  · rintro ⟨a,h⟩ hh ⟨b,k⟩ hk hne
    have hh' : h ∈ S := hmem _ hh
    have hk' : k ∈ S := hmem _ hk
    by_cases hab : a = b
    · subst b
      have hnk : h ≠ k := fun e => hne (congrArg (Prod.mk a) e)
      apply LiftDetail.same a h k (t a h) (t a k) _ _ _ (hd a h k hh' hk' hnk)
      intro e
      exact hnk ((hr a h).symm.trans ((congrArg (s a) e).trans (hr a k)))
    have hax : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) :=
      (show ∀ x y : J, x ≠ y → ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) by decide +kernel) a b hab
    apply LiftDetail.cross a b h k (t a h) (t b k) _ _ hab
    · by_cases hnk : h = k
      · right
        have hf := (LiftDetail.allowed g a h (t a h) (hsub hh') (hr a h)).1
        have hdif := (g.2.2 _ hf).2.2.1
        intro eq
        have heq := (hr a h).trans (hnk.trans ((hr b k).symm.trans (congrArg (s b) eq.symm)))
        rcases hax with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hdif heq
        · exact hdif heq.symm
      · exact Or.inl hnk
    · rcases hax with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ho h k hh' hk'
      · obtain ⟨r,hr',hu⟩ := ho k h hk' hh'
        exact ⟨r,hr'.symm,fun z e => hu z e.symm⟩

end Switch.Net

namespace Switch

theorem binBit_eq (b : Bool) (n : Nat) : binBit b n = Nat.bit b n := rfl

end Switch


namespace Switch.Net

theorem mask_mem {a b : J} {h k : R} {x y : Line} {i : Nat} {ys : List Line}
    (hy : ys[i]? = some y) (ok : compat a b h k x y = true) :
    (mask a b h k x ys).testBit i = true := by
  induction ys generalizing i with
  | nil => simp at hy
  | cons c cs ih =>
    cases i with
    | zero =>
      simp at hy
      subst c
      simp [mask, binBit_eq, ok]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hy
      rw [mask, binBit_eq, Nat.testBit_bit_succ]
      exact ih hy

end Switch.Net


namespace Switch.Net

end Switch.Net

namespace Switch.Fast

structure Row where
  tags : Nat
  matrix : Nat

def tag (r : Row) (i : Nat) : Nat :=
  Nat.land (Nat.shiftRight r.tags (Nat.mul 4 i)) 15

def step (z t : Nat) : Nat := Nat.add (Nat.shiftLeft z 4) t

def adjacency (r : Row) (n i : Nat) : Nat :=
  Nat.shiftRight r.matrix (Nat.mul (Nat.mul 256 n) i)

def Clean (d n : Nat) : Prop :=
  ∀ j : Nat, j < n → d.testBit (256*j + 255) = false

def Active (d : Nat) (is : List Nat) : Prop :=
  ∀ j i : Nat, is[j]? = some i → i < 255 ∧ d.testBit (256*j + i) = true

def Clique : List Row → List Nat → Prop
  | [], [] => True
  | r :: rs, i :: is => Active (adjacency r rs.length i) is ∧ Clique rs is
  | _, _ => False

def code : List Row → List Nat → Nat → Nat
  | r :: rs, i :: is, z => code rs is (step z (tag r i))
  | _, _, z => z

def top : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (top n) 256) (2^255)

def low : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (low n) 256) (2^255 - 1)

def live (n d : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add d (low n)) (top n)) (top n)

def cell (d : Nat) : Nat := Nat.land d (2^255 - 1)

def advance (r : Row) (n d i : Nat) : Nat :=
  Nat.land (Nat.shiftRight d 256) (adjacency r n i)

def drop (d : Nat) : Nat := Nat.land d (Nat.sub d 1)

def position (b : Nat) : Nat :=
  Nat.land (Nat.shiftRight (nat_lit 0x8687f3884af49989544b60f5089ab78aef55594c00612af60e09c19b35b87d8bcdf05d56be5a754d42007862182ba6f7ac0f500a3ec2249cc63645b9927e678cd8ce00f1975eb55728bf7b5b7376a44e22436500b379a263a0191b2ceaa71df800ad2e108351ec0bca3fa9c3d5251f9dfdc7fa37e24600ba3a93af7fde68308de5d912cf6c0085f24998535f07b6ee5800290dc0347ccc5cbd74417717a5ab4f3d23c5449166d70096b4277a72a32164b2a19f1ae91cff2d82ebc9a8d41efcf9e10039aedd2fe4116b84485206ed000c33cbbc4016aa3cc490d695267120b19ee8fe81c8d3fbe038dce36a47050032bb153b8f9470b0e780d2dfdb690431148e6fe6d1da03136ed0026d010000) (Nat.mul 8 (Nat.mod b 269))) 255

noncomputable def sweep (f : Nat → List Nat → List Nat) (n : Nat) :
    Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ t => t)
    (fun _ ih d out =>
      Bool.rec (motive := fun _ => List Nat)
        (let r := drop d
         let i := position (Nat.xor d r)
         ih r (f i out))
        out (Nat.beq d 0)) n

def indexed (r : Row) (n d i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (advance r n d 0) (fun j _ => advance r n d j.succ) i

theorem indexed_eq (r : Row) (n d i : Nat) : indexed r n d i = advance r n d i := by
  cases i <;> rfl

noncomputable def walk : List Row → Nat → Nat → List Nat → List Nat
  | [], _, z, out => z :: out
  | r :: rs, d, z, out =>
    sweep (fun i acc =>
      let next := indexed r rs.length d i
      Bool.rec (motive := fun _ => List Nat) acc
        (walk rs next (step z (tag r i)) acc) (live rs.length next))
      255 (cell d) out

noncomputable def blocks (rs : List Row) (ds : List Nat) : List Nat :=
  ds.flatMap (fun d => walk rs d 0 [])

theorem position_correct (i : Nat) (hi : i < 255) : position (2^i) = i := by
  have h : ∀ j : Fin 255, position (2^j.val) = j.val := by decide +kernel
  exact h ⟨i,hi⟩

theorem least_low {d j : Nat} (hj : d.testBit j = true)
    (hmin : ∀ k < j, d.testBit k = false) :
    d % 2^(j+1) = 2^j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow]
  rcases lt_trichotomy k j with h|h|h
  · simp [hmin _ h, Nat.ne_of_gt h]
  · subst k; simp [hj]
  · simp [show ¬k < j+1 by omega,Nat.ne_of_lt h]

theorem drop_spec {d j : Nat} (hj : d.testBit j = true)
    (hmin : ∀ k < j, d.testBit k = false) (k : Nat) :
    (drop d).testBit k = if k ≤ j then false else d.testBit k := by
  have hl := least_low hj hmin
  let a := d / 2^(j+1)
  have eq : d = 2^(j+1) * a + 2^j := by
    simpa only [a,hl,add_comm] using (Nat.mod_add_div d (2^(j+1))).symm
  have lt : 2^j < (2:Nat)^(j+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < (2:Nat)^j := Nat.two_pow_pos j
  have eq' : d - 1 = 2^(j+1) * a + (2^j - 1) := by omega
  change (d &&& (d-1)).testBit k = _
  rw [Nat.testBit_and,eq',eq,Nat.testBit_two_pow_mul_add _ lt,
    Nat.testBit_two_pow_mul_add _ (show 2^j-1 < (2:Nat)^(j+1) by omega)]
  by_cases hk : k ≤ j
  · rw [ite_eq_left (show k < j+1 by omega), ite_eq_left (show k < j+1 by omega), ite_eq_left hk,
       Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
    by_cases he : j = k
    · subst k; simp
    · simp [he]
  · simp [show ¬ k < j+1 by omega,hk]

theorem isolate {d j : Nat} (hj : d.testBit j = true)
    (hmin : ∀ k < j, d.testBit k = false) :
    Nat.xor d (drop d) = 2^j := by
  change d ^^^ drop d = 2^j
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor,drop_spec hj hmin,Nat.testBit_two_pow]
  rcases lt_trichotomy k j with h|h|h
  · simp [hmin _ h, h.le, Nat.ne_of_gt h]
  · subst k; simp [hj]
  · simp [Nat.not_le.mpr h,Nat.ne_of_lt h]

theorem sweep_succ (f : Nat → List Nat → List Nat) (n d : Nat) (out : List Nat) :
    sweep f (n+1) d out =
      if d = 0 then out else
        sweep f n (drop d) (f (position (Nat.xor d (drop d))) out) := by
  change Bool.rec (motive := fun _ => List Nat)
    (sweep f n (drop d) (f (position (Nat.xor d (drop d))) out))
    out (d == 0) = _
  by_cases he : d = 0
  · subst d; rfl
  · rw [show (d == 0) = false from beq_eq_false_iff_ne.mpr he, ite_eq_right he]

theorem sweep_keep {f : Nat → List Nat → List Nat}
    (hf : ∀ i acc x, x ∈ acc → x ∈ f i acc)
    (n d : Nat) {out : List Nat} {x : Nat} (hx : x ∈ out) :
    x ∈ sweep f n d out := by
  induction n generalizing d out with
  | zero => exact hx
  | succ n ih =>
    rw [sweep_succ]
    split
    · exact hx
    · exact ih _ (hf _ _ _ hx)

theorem sweep_hit {f : Nat → List Nat → List Nat}
    (hf : ∀ i acc x, x ∈ acc → x ∈ f i acc)
    {i x : Nat} (hi : i < 255) (hx : ∀ acc, x ∈ f i acc)
    {n d l : Nat} (hl : i < l+n)
    (zero : ∀ k < l, d.testBit k = false) (bit : d.testBit i = true)
    (out : List Nat) : x ∈ sweep f n d out := by
  induction n generalizing d l out with
  | zero => simp [zero _ hl] at bit
  | succ n ih =>
    have hn : d ≠ 0 := by intro e; simp [e] at bit
    rw [sweep_succ, ite_eq_right hn]
    have hex : ∃ j, d.testBit j = true := ⟨i,bit⟩
    let j := Nat.find hex
    have hj : d.testBit j = true := Nat.find_spec hex
    have hmin : ∀ k < j, d.testBit k = false :=
      fun _ hk => Bool.eq_false_iff.mpr (Nat.find_min hex hk)
    have hlower : l ≤ j := by
      by_contra! h
      simp [zero _ h] at hj
    have hupper : j ≤ i := Nat.find_min' hex bit
    rw [isolate hj hmin,position_correct _ (by omega)]
    rcases hupper.eq_or_lt with he|hlt
    · rw [he]
      exact sweep_keep hf _ _ (hx _)
    · apply ih (l:=j+1) (by omega)
      · intro k hk
        rw [drop_spec hj hmin, ite_eq_left (by omega)]
      · rw [drop_spec hj hmin, ite_eq_right (by omega)]
        exact bit

theorem clean_tail {d n : Nat} (h : Clean d (n+1)) : Clean (d >>> 256) n := by
  intro j hj
  rw [Nat.testBit_shiftRight, show 256 + (256*j + 255) = 256*(j+1)+255 by omega]
  exact h _ (by omega)

theorem clean_and {d n : Nat} (h : Clean d n) (m : Nat) : Clean (d &&& m) n := by
  intro j hj
  rw [Nat.testBit_and,h _ hj]
  rfl

theorem active_head {d i : Nat} {is : List Nat} (h : Active d (i :: is)) :
    i < 255 ∧ d.testBit i = true := by
  simpa only [Nat.mul_zero,Nat.zero_add] using h 0 i (by simp)

theorem active_tail {d i : Nat} {is : List Nat} (h : Active d (i :: is)) :
    Active (d >>> 256) is := by
  intro j k hj
  obtain ⟨hk,ht⟩ := h (j+1) k (by simpa using hj)
  exact ⟨hk, by rw [Nat.testBit_shiftRight, show 256 + (256*j + k) = 256*(j+1)+k by omega,ht]⟩

theorem active_and {d m : Nat} {is : List Nat} (h : Active d is) (hm : Active m is) :
    Active (d &&& m) is := by
  intro j k hj
  obtain ⟨hk,ht⟩ := h _ _ hj
  exact ⟨hk, by rw [Nat.testBit_and,ht,(hm _ _ hj).2]; rfl⟩

theorem two_chunks_and {x y : Nat} (a b : Nat) (hx : x < 2^256) (hy : y < 2^256) :
    (2^256 * a + x) &&& (2^256 * b + y) = 2^256 * (a &&& b) + (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
      Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow x hy),
      Nat.testBit_and, Nat.testBit_and]
  split <;> rfl

theorem live_iff {n d : Nat} :
    live n d = true ↔ (d + low n) &&& top n = top n := by
  change (((d + low n) &&& top n) == top n) = true ↔ _
  exact beq_iff_eq

theorem live_cons {d n i : Nat} (hs : d.testBit 255 = false) (hi : i < 255)
    (hd : d.testBit i = true) (hl : live n (d >>> 256) = true) :
    live (n+1) d = true := by
  let a := d >>> 256
  let b := d % 2^256
  have eq : d = 2^256 * a + b := by
    unfold a b
    rw [Nat.shiftRight_eq_div_pow, Nat.add_comm, Nat.mod_add_div]
  have hb : b < 2^256 := Nat.mod_lt _ (by decide)
  have hb' : b < 2^255 := by
    by_contra! h
    have hh := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i:=255) h hb
    unfold b at hh
    rw [Nat.testBit_mod_two_pow,hs] at hh
    contradiction
  have bp : 0 < b := by
    have hh : b.testBit i = true := by
      unfold b
      rw [Nat.testBit_mod_two_pow,hd,decide_eq_true (by omega)]
      rfl
    by_contra! h
    simp [show b = 0 by omega] at hh
  have hbt : (b + (2^255-1)) &&& (2^255) = 2^255 := by
    rw [Nat.and_two_pow,
        Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)]
    rfl
  have hl' : (a + low n) &&& top n = top n := live_iff.mp hl
  rw [live_iff,eq,top,low]
  change ((2^256 * a + b) + ((low n <<< 256) + (2^255-1))) &&&
      ((top n <<< 256) + 2^255) = (top n <<< 256) + 2^255
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq, Nat.mul_comm (top n),
      show 2^256*a + b + (low n * 2^256 + (2^255 - 1)) =
        2^256 * (a + low n) + (b + (2^255 - 1)) by ring,
      two_chunks_and _ _ (by omega) (by decide), hl', hbt]

theorem clique_len {rs : List Row} {is : List Nat} (h : Clique rs is) :
    is.length = rs.length := by
  induction rs generalizing is with
  | nil => cases is <;> simp_all [Clique]
  | cons r rs ih =>
    cases is with
    | nil => simp [Clique] at h
    | cons i is =>
      rw [Clique] at h
      simp only [List.length_cons,ih h.2]

theorem live_of_active {d : Nat} {is : List Nat} (hs : Clean d is.length)
    (hd : Active d is) : live is.length d = true := by
  induction is generalizing d with
  | nil => simp [live_iff,top]
  | cons i is ih =>
    obtain ⟨hi,bit⟩ := active_head hd
    exact live_cons (hs 0 (by simp)) hi bit (ih (clean_tail hs) (active_tail hd))

noncomputable def branch (r : Row) (rs : List Row) (d z i : Nat) (acc : List Nat) :
    List Nat :=
  let next := indexed r rs.length d i
  Bool.rec (motive := fun _ => List Nat) acc
    (walk rs next (step z (tag r i)) acc) (live rs.length next)

theorem walk_cons (r : Row) (rs : List Row) (d z : Nat) (out : List Nat) :
    walk (r :: rs) d z out = sweep (branch r rs d z) 255 (cell d) out := by
  rw [walk]
  rfl

theorem walk_keep (rs : List Row) (d z : Nat) {x : Nat} {out : List Nat}
    (hx : x ∈ out) : x ∈ walk rs d z out := by
  induction rs generalizing x out d z with
  | nil => rw [walk]; exact List.mem_cons_of_mem _ hx
  | cons r rs ih =>
    rw [walk_cons]
    apply sweep_keep _ _ _ hx
    intro i acc v hv
    unfold branch
    dsimp only
    cases live rs.length (indexed r rs.length d i)
    · exact hv
    · exact ih _ _ hv

theorem branch_keep (r : Row) (rs : List Row) (d z i : Nat) (acc : List Nat)
    (x : Nat) (hx : x ∈ acc) : x ∈ branch r rs d z i acc := by
  unfold branch
  dsimp only
  cases live rs.length (indexed r rs.length d i)
  · exact hx
  · exact walk_keep _ _ _ hx

theorem cell_bit {i : Nat} (hi : i < 255) (d : Nat) :
    (cell d).testBit i = d.testBit i := by
  change (d &&& (2^255 - 1)).testBit i = _
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.and_true]

theorem walk_mem {rs : List Row} {is : List Nat} {d : Nat}
    (hs : Clean d rs.length) (hd : Active d is) (hc : Clique rs is)
    (z : Nat) (out : List Nat) : code rs is z ∈ walk rs d z out := by
  induction rs generalizing d is z out with
  | nil => simp [code,walk]
  | cons r rs ih =>
    cases is with
    | nil => simp [Clique] at hc
    | cons i is =>
      rw [Clique] at hc
      let next := advance r rs.length d i
      have hs' : Clean next rs.length := clean_and (clean_tail hs) _
      have hd' : Active next is := active_and (active_tail hd) hc.1
      have hlen := clique_len hc.2
      have hl : live rs.length next = true := by
        rw [← hlen]
        exact live_of_active (by rw [hlen]; exact hs') hd'
      obtain ⟨hi,bit⟩ := active_head hd
      rw [code, walk_cons]
      apply sweep_hit (branch_keep r rs d z) hi _ (l:=0) (by omega) (by simp)
        (by rw [cell_bit hi]; exact bit)
      intro acc
      unfold branch
      dsimp only
      rw [indexed_eq,show live rs.length (advance r rs.length d i) = true from hl]
      exact ih hs' hd' hc.2 _ acc

theorem blocks_mem {rs : List Row} {is ds : List Nat}
    (hs : ∀ d ∈ ds, Clean d rs.length) (hd : ∃ d ∈ ds, Active d is)
    (hc : Clique rs is) : code rs is 0 ∈ blocks rs ds := by
  obtain ⟨d,hmem,h⟩ := hd
  exact List.mem_flatMap.mpr ⟨d,hmem,walk_mem (hs d hmem) h hc 0 []⟩

def restrictHead (d m : Nat) : Nat :=
  d &&& (((d >>> 256) <<< 256) ||| cell m)

def segments (d : Nat) (ms : List Nat) : List Nat :=
  ms.map (restrictHead d)

def Covers (d : Nat) (ms : List Nat) : Prop :=
  ∀ i : Nat, i < 255 → d.testBit i = true → ∃ m ∈ ms, m.testBit i = true

theorem head_unchanged {d m j : Nat} (hj : 256 ≤ j) :
    (restrictHead d m).testBit j = d.testBit j := by
  unfold restrictHead
  rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  simp only [decide_eq_true hj,Bool.true_and, Nat.add_sub_of_le hj]
  cases d.testBit j <;> rfl

theorem active_restrict {d m i : Nat} {is : List Nat} (h : Active d (i :: is))
    (hm : m.testBit i = true) : Active (restrictHead d m) (i :: is) := by
  intro j k hj
  obtain ⟨hk,ht⟩ := h j k hj
  refine ⟨hk,?_⟩
  cases j with
  | zero =>
    simp at hj
    subst k
    simp only [Nat.mul_zero,Nat.zero_add] at ht ⊢
    unfold restrictHead
    rw [Nat.testBit_and, Nat.testBit_or, cell_bit hk, hm, ht]
    simp
  | succ j =>
    rw [head_unchanged (by omega)]
    exact ht

theorem segments_mem {r : Row} {rs : List Row} {i d : Nat} {is ms : List Nat}
    (hs : Clean d (rs.length + 1)) (hd : Active d (i :: is))
    (hc : Clique (r :: rs) (i :: is)) (cov : Covers d ms) :
    code (r :: rs) (i :: is) 0 ∈ blocks (r :: rs) (segments d ms) := by
  apply blocks_mem _ _ hc
  · intro v hv
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hv
    exact clean_and hs _
  · obtain ⟨hi,bit⟩ := active_head hd
    obtain ⟨m,hm,b⟩ := cov i hi bit
    exact ⟨_,List.mem_map_of_mem hm,active_restrict hd b⟩

def window (start size : Nat) : Nat := ((2^size - 1) <<< start)

theorem window_bit {start size i : Nat} :
    (window start size).testBit i = true ↔ start ≤ i ∧ i < start + size := by
  simp only [window,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq]
  omega

def windows (size count : Nat) : List Nat :=
  (List.range count).map fun j => window (j * size) size

theorem covers_windows {size count d : Nat} (hp : 0 < size) (h : 255 ≤ count * size) :
    Covers d (windows size count) := by
  intro i hi _
  have hj : i / size < count := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  refine ⟨window (i / size * size) size,
    List.mem_map.mpr ⟨i/size, List.mem_range.mpr hj,rfl⟩, window_bit.mpr ?_⟩
  obtain hm := Nat.mod_lt i hp
  have he := Nat.mod_add_div i size
  rw [Nat.mul_comm size] at he
  omega

noncomputable def reject (f : Nat → Bool) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih d =>
      Bool.rec (motive := fun _ => Bool)
        (let r := drop d
         let i := position (Nat.xor d r)
         Bool.rec (motive := fun _ => Bool) false (ih r) (Nat.rec (motive := fun _ => Bool) (f 0) (fun j _ => f j.succ) i))
        true (Nat.beq d 0)) n

noncomputable def empty : List Row → Nat → Bool
  | [], _ => false
  | r :: rs, d =>
    reject (fun i =>
      let next := advance r rs.length d i
      Bool.rec (motive := fun _ => Bool) true (empty rs next)
        (live rs.length next))
      255 (cell d)

theorem reject_step (f : Nat → Bool) (n d : Nat) (hd : d ≠ 0) :
    reject f (n+1) d =
    Bool.rec (motive := fun _ => Bool) false (reject f n (drop d))
      (f (position (Nat.xor d (drop d)))) := by
  let i := position (Nat.xor d (drop d))
  change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (reject f n (drop d))
        (Nat.rec (motive := fun _ => Bool) (f 0) (fun j _ => f j.succ) i))
      true (d == 0) = _
  rw [show (d == 0) = false from beq_eq_false_iff_ne.mpr hd]
  rw [show Nat.rec (motive := fun _ => Bool) (f 0) (fun j _ => f j.succ) i = f i by
    cases i <;> rfl]

theorem reject_hit {f : Nat → Bool} {i : Nat} (hi : i < 255) (hx : f i = false)
    {n d l : Nat} (hl : i < l+n) (zero : ∀ k < l, d.testBit k = false)
    (bit : d.testBit i = true) : reject f n d = false := by
  induction n generalizing d l with
  | zero => simp [zero _ hl] at bit
  | succ n ih =>
    have hn : d ≠ 0 := by intro e; simp [e] at bit
    have hex : ∃ j, d.testBit j = true := ⟨i,bit⟩
    let j := Nat.find hex
    have hj : d.testBit j = true := Nat.find_spec hex
    have hmin : ∀ k < j, d.testBit k = false :=
      fun _ hk => Bool.eq_false_iff.mpr (Nat.find_min hex hk)
    have hlower : l ≤ j := by
      by_contra! h
      simp [zero _ h] at hj
    have hu : j ≤ i := Nat.find_min' hex bit
    rw [reject_step f n d hn,isolate hj hmin,position_correct _ (by omega)]
    rcases hu.eq_or_lt with he|hlt
    · rw [he,hx]
    · cases f j
      · rfl
      · exact ih (d:=drop d) (l:=j+1) (by omega)
          (fun k hk => by rw [drop_spec hj hmin, ite_eq_left (by omega)])
          (by rw [drop_spec hj hmin, ite_eq_right (by omega)]; exact bit)

theorem not_empty {rs : List Row} {is : List Nat} {d : Nat}
    (hs : Clean d rs.length) (hd : Active d is) (hc : Clique rs is) :
    empty rs d = false := by
  induction rs generalizing d is with
  | nil => rw [empty]
  | cons r rs ih =>
    cases is with
    | nil => simp [Clique] at hc
    | cons i is =>
      rw [Clique] at hc
      let next := advance r rs.length d i
      have hs' : Clean next rs.length := clean_and (clean_tail hs) _
      have hd' : Active next is := active_and (active_tail hd) hc.1
      have hlen := clique_len hc.2
      have hl : live rs.length next = true := by
        rw [← hlen]
        exact live_of_active (by rw [hlen]; exact hs') hd'
      obtain ⟨hi,bit⟩ := active_head hd
      rw [empty]
      apply reject_hit hi _ (l:=0) (by omega) (by simp) (by rw [cell_bit hi]; exact bit)
      dsimp only
      rw [show live rs.length (advance r rs.length d i) = true from hl]
      exact ih hs' hd' hc.2

end Switch.Fast

namespace Switch.Net.Wide

def chunks (f : Line → Nat) : List Line → Nat
  | [] => 0
  | y :: ys => 2^256 * chunks f ys + f y

def column (y : Line) : Nat :=
  2^100 * (3 * 2^(2*y.1.val)) + y.2

def row (a b : J) (h k : R) (x : Line) : Nat :=
  if a == b || h == k then column x else x.2

def signs (same : Bool) (z one : Nat) : Nat :=
  let top := 2^120 * one
  let low := (2^120 - 1) * one
  let hit := (z + low) &&& top
  bif same then top ^^^ hit else hit ^^^ (((z &&& (z + low)) + low) &&& top)

def fast (a b : J) (h k : R) (x : Line) (ys : List Line) : Nat :=
  let one := chunks (fun _ => 1) ys
  (signs (a == b) ((row a b h k x * one) &&& chunks column ys) one / 2^120) % (2^255 - 1)

def mask (a b : J) (h k : R) (x : Line) (ys : List Line) : Nat :=
  if x.2 < 2^100 ∧ ys.length < 255 ∧ ys.all (fun y => decide (y.2 < 2^100)) then
    fast a b h k x ys
  else Switch.Net.mask a b h k x ys



theorem join_and {s x y : Nat} (a b : Nat) (hx : x < 2^s) (hy : y < 2^s) :
    (2^s * a + x) &&& (2^s * b + y) = 2^s * (a &&& b) + (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow x hy), Nat.testBit_and, Nat.testBit_and]
  split <;> rfl

theorem join_xor {s x y : Nat} (a b : Nat) (hx : x < 2^s) (hy : y < 2^s) :
    (2^s * a + x) ^^^ (2^s * b + y) = 2^s * (a ^^^ b) + (x ^^^ y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hx hy), Nat.testBit_xor, Nat.testBit_xor]
  split <;> rfl

theorem chunks_and {f g : Line → Nat} {ys : List Line}
    (hf : ∀ y ∈ ys, f y < 2^256) (hg : ∀ y ∈ ys, g y < 2^256) :
    chunks f ys &&& chunks g ys = chunks (fun y => f y &&& g y) ys := by
  induction ys with
  | nil => simp [chunks]
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at hf hg
    rw [chunks, chunks, chunks, join_and _ _ hf.1 hg.1, ih hf.2 hg.2]

theorem chunks_xor {f g : Line → Nat} {ys : List Line}
    (hf : ∀ y ∈ ys, f y < 2^256) (hg : ∀ y ∈ ys, g y < 2^256) :
    chunks f ys ^^^ chunks g ys = chunks (fun y => f y ^^^ g y) ys := by
  induction ys with
  | nil => simp [chunks]
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at hf hg
    rw [chunks, chunks, chunks, join_xor _ _ hf.1 hg.1, ih hf.2 hg.2]

theorem chunks_add (f g : Line → Nat) (ys : List Line) :
    chunks f ys + chunks g ys = chunks (fun y => f y + g y) ys := by
  induction ys with
  | nil => simp [chunks]
  | cons y ys ih =>
    rw [chunks, chunks, chunks, ← ih]
    ring

theorem chunks_mul (n : Nat) (f : Line → Nat) (ys : List Line) :
    n * chunks f ys = chunks (fun y => n * f y) ys := by
  induction ys with
  | nil => simp [chunks]
  | cons y ys ih =>
    rw [chunks, chunks, ← ih]
    ring

theorem replicate (n : Nat) (ys : List Line) :
    n * chunks (fun _ => 1) ys = chunks (fun _ => n) ys := by
  rw [chunks_mul]; simp only [mul_one]

def liftHit (z : Nat) : Nat := (z + (2^120 - 1)) &&& 2^120

theorem liftHit_spec {z : Nat} (hz : z < 2^120) :
    liftHit z = if z = 0 then 0 else 2^120 := by
  unfold liftHit
  rw [Nat.and_two_pow]
  split
  · subst z; rfl
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)]
    rfl

theorem liftHit_chunks {f : Line → Nat} {ys : List Line} (hf : ∀ y ∈ ys, f y < 2^120) :
    (chunks f ys + (2^120 - 1)*chunks (fun _ => 1) ys) &&& (2^120 * chunks (fun _ => 1) ys) =
    chunks (fun y => liftHit (f y)) ys := by
  rw [replicate, replicate, chunks_add]
  exact chunks_and (fun y hy => by have := hf y hy; dsimp; omega) (fun _ _ => by decide)

def clear (z : Nat) : Nat := z &&& (z + (2^120 - 1))

theorem clear_eq {z : Nat} (hz : z < 2^120) : clear z = z &&& (z-1) := by
  by_cases h : z = 0
  · subst z; rfl
  have h1 : (z + (2^120 - 1)) % 2^120 = z-1 := by
    rw [show z + (2^120 - 1) = z-1 + 2^120 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  unfold clear
  conv_lhs =>
    lhs
    rw [← Nat.and_two_pow_sub_one_of_lt_two_pow hz]
  rw [Nat.and_assoc, Nat.and_comm (2^120-1), Nat.and_two_pow_sub_one_eq_mod, h1]

theorem chunks_congr {f g : Line → Nat} {ys : List Line} (he : ∀ y ∈ ys, f y = g y) :
    chunks f ys = chunks g ys := by
  induction ys with
  | nil => simp [chunks]
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at he
    rw [chunks, chunks, he.1, ih he.2]

def accept (same : Bool) (z : Nat) : Bool :=
  bif same then z == 0 else z != 0 && (z &&& (z-1)) == 0

theorem signs_chunks (same : Bool) {f : Line → Nat} {ys : List Line}
    (hf : ∀ y ∈ ys, f y < 2^120) :
    signs same (chunks f ys) (chunks (fun _ => 1) ys) =
      2^120 * chunks (fun y => (accept same (f y)).toNat) ys := by
  have hc : ∀ y ∈ ys, clear (f y) < 2^120 :=
    fun y hy => Nat.lt_of_le_of_lt Nat.and_le_left (hf y hy)
  have hl {g : Line → Nat} (h : ∀ y ∈ ys, g y < 2^120) :
      ∀ y ∈ ys, liftHit (g y) < 2^256 := by
    intro y hy
    rw [liftHit_spec (h y hy)]
    split <;> decide
  have hm : chunks f ys &&& (chunks f ys + (2^120 - 1) * chunks (fun _ => 1) ys) =
      chunks (fun y => clear (f y)) ys := by
    rw [replicate, chunks_add]
    apply chunks_and
    · intro y hy; have := hf y hy; omega
    · intro y hy; have := hf y hy; dsimp; omega
  unfold signs
  dsimp only
  rw [liftHit_chunks hf]
  conv_rhs => rw [chunks_mul]
  cases same
  · simp only [Bool.cond_false]
    rw [hm, liftHit_chunks hc, chunks_xor (hl hf) (hl hc)]
    apply chunks_congr
    intro y hy
    rw [liftHit_spec (hf y hy), liftHit_spec (hc y hy), clear_eq (hf y hy)]
    by_cases hz : f y = 0
    · rw [hz]; rfl
    by_cases hh : f y &&& (f y - 1) = 0
    · simp [accept, hz, hh]
    · simp [accept, hz, hh]
  · simp only [Bool.cond_true]
    rw [replicate, chunks_xor (fun _ _ => by decide) (hl hf)]
    apply chunks_congr
    intro y hy
    rw [liftHit_spec (hf y hy)]
    by_cases hz : f y = 0 <;> simp [accept,hz]

def bits (f : Line → Bool) : List Line → Nat
  | [] => 0
  | y :: ys => Nat.bit (f y) (bits f ys)

theorem bits_lt (f : Line → Bool) (ys : List Line) : bits f ys < 2^ys.length := by
  induction ys with
  | nil => simp [bits]
  | cons y ys ih =>
    rw [bits, List.length_cons, pow_succ]
    cases f y <;> simp only [Nat.bit_false, Nat.bit_true] <;> omega

theorem bits_mod (f : Line → Bool) (ys : List Line) :
    chunks (fun y => (f y).toNat) ys ≡ bits f ys [MOD 2^255 - 1] := by
  induction ys with
  | nil => rw [chunks,bits]
  | cons y ys ih =>
    rw [chunks, bits]
    have hh : 2^256 ≡ 2 [MOD 2^255 - 1] := by decide +kernel
    have h := (hh.mul ih).add (Nat.ModEq.refl (f y).toNat)
    cases he : f y <;> rw [he] at h <;> simpa [Nat.bit_false, Nat.bit_true] using h

theorem bits_compress (f : Line → Bool) {ys : List Line} (h : ys.length < 255) :
    chunks (fun y => (f y).toNat) ys % (2^255 - 1) = bits f ys := by
  have ht : bits f ys < 2^255 - 1 := by
    have hl := bits_lt f ys
    have hp : 2^ys.length ≤ (2:Nat)^254 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact Eq.trans (bits_mod f ys) (Nat.mod_eq_of_lt ht)

theorem bits_mem {f : Line → Bool} {ys : List Line} {i : Nat} {y : Line}
    (hy : ys[i]? = some y) (ok : f y = true) : (bits f ys).testBit i = true := by
  induction ys generalizing i with
  | nil => simp at hy
  | cons c cs ih =>
    cases i with
    | zero => simp at hy; subst c; simp [bits,ok]
    | succ j =>
      rw [bits,Nat.testBit_bit_succ]
      exact ih (by simpa using hy)

theorem column_lt {y : Line} (hy : y.2 < 2^100) : column y < 2^120 := by
  have h : 2^(2*y.1.val) ≤ (2:Nat)^18 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold column
  omega

theorem row_lt (a b : J) (h k : R) {x : Line} (hx : x.2 < 2^100) :
    row a b h k x < 2^120 := by
  unfold row
  split
  · exact column_lt hx
  · omega

theorem fast_eq (a b : J) (h k : R) {x : Line} {ys : List Line}
    (hx : x.2 < 2^100) (hl : ys.length < 255) (hs : ∀ y ∈ ys, y.2 < 2^100) :
    fast a b h k x ys =
      bits (fun y => accept (a == b) (row a b h k x &&& column y)) ys := by
  have hr := row_lt a b h k hx
  have hz : ∀ y ∈ ys, (row a b h k x &&& column y) < 2^120 :=
    fun _ _ => lt_of_le_of_lt Nat.and_le_left hr
  unfold fast
  dsimp only
  rw [replicate, chunks_and, signs_chunks _ hz, Nat.mul_div_cancel_left _ (by decide)]
  · exact bits_compress _ hl
  · intro y hy; dsimp; omega
  · intro y hy; have := column_lt (hs y hy); omega

theorem row_compat {a b : J} {h k : R} {x y : Line}
    (hx : x.2 < 2^100) (hy : y.2 < 2^100) (ok : compat a b h k x y = true) :
    accept (a == b) (row a b h k x &&& column y) = true := by
  have no_ret : a = b ∨ h = k → x.1 ≠ y.1 := by
    unfold compat at ok
    by_cases ha : a = b
    · intro _; simp [ha] at ok; exact ok.1
    · intro hor
      have he := hor.resolve_left ha
      simp [ha,he] at ok
      exact ok.1.1
  have he : (row a b h k x &&& column y) = (x.2 &&& y.2) := by
    unfold row
    split
    · rename_i hsame
      have hne := no_ret (by simpa using hsame)
      have hdis : ∀ i j : R, i ≠ j → ((3 * 2^(2*i.val)) &&& (3 * 2^(2*j.val)) : Nat) = 0 :=
        by decide +kernel
      unfold column
      rw [join_and _ _ hx hy, hdis _ _ hne, Nat.mul_zero, Nat.zero_add]
    · have hz := join_and 0 (3 * 2^(2*y.1.val)) hx hy
      simpa [column] using hz
  rw [he]
  unfold compat at ok
  unfold accept
  by_cases ha : a = b
  · simp [ha] at ok ⊢
    exact ok.2
  · simp [ha] at ok ⊢
    exact ⟨ok.1.2,ok.2⟩

theorem mask_mem {a b : J} {h k : R} {x y : Line} {i : Nat} {ys : List Line}
    (hy : ys[i]? = some y) (ok : compat a b h k x y = true) :
    (mask a b h k x ys).testBit i = true := by
  unfold mask
  split
  · rename_i hs
    simp only [List.all_eq_true, decide_eq_true_eq] at hs
    rw [fast_eq a b h k hs.1 hs.2.1 hs.2.2]
    exact bits_mem hy (row_compat hs.1 (hs.2.2 _ (List.mem_of_getElem? hy)) ok)
  · exact Switch.Net.mask_mem hy ok

end Switch.Net.Wide
namespace Switch.Net.Matrix

def tags : List Line → Nat
  | [] => 0
  | x :: xs => x.1.val ||| (tags xs <<< 4)

def line (P : Pool) (k : Key) (x : Line) : List Key → Nat
  | [] => 0
  | l :: ls =>
    Wide.mask k.1 l.1 k.2 l.2 x (P l) ||| (line P k x ls <<< 256)

def rows (P : Pool) (k : Key) (ls : List Key) : List Line → Nat
  | [] => 0
  | x :: xs => line P k x ls ||| (rows P k ls xs <<< (256*ls.length))

def table (P : Pool) (k : Key) (ks : List Key) : Nat := rows P k ks (P k)

end Switch.Net.Matrix
namespace Switch.Net.Matrix

theorem tagged_row (xs : List Line) (x : Line) :
    tags (x :: xs) = 16 * tags xs + x.1.val := by
  have hlt : x.1.val < 2^4 := by omega
  rw [tags, show (16 : Nat) = 2^4 by rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul_add _ hlt]
  by_cases hi : i < 4
  · simp [hi, show ¬4 ≤ i by omega]
  · have hh := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) (le_of_not_gt hi)))
    simp [hi, le_of_not_gt hi, hh]

theorem tags_get {xs : List Line} {x : Line} {i : Nat} (hx : xs[i]? = some x) :
    ((tags xs >>> (4 * i)) &&& 15) = x.1.val := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a as ih =>
    rw [tagged_row]
    cases i with
    | zero =>
      simp at hx
      subst x
      rw [Nat.mul_zero, Nat.shiftRight_zero, show (15 : Nat) = 2^4-1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod, show (2:Nat)^4 = 16 by rfl, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (4*i) 4, Nat.shiftRight_add]
      have h : (16*tags as+a.1.val) >>> 4 = tags as := by
        rw [Nat.shiftRight_eq_div_pow, show (2:Nat)^4 = 16 by rfl, Nat.mul_add_div (by decide),
          Nat.div_eq_of_lt (show a.1.val < 16 by omega), Nat.add_zero]
      rw [h]
      exact ih (by simpa using hx)

theorem line_mem {P : Pool} {k l : Key} {ks : List Key} {j t : Nat} {x y : Line}
    (hl : ks[j]? = some l) (hy : (P l)[t]? = some y)
    (ok : compat k.1 l.1 k.2 l.2 x y = true) :
    (line P k x ks).testBit (256*j+t) = true := by
  induction ks generalizing j with
  | nil => simp at hl
  | cons a as ih =>
    rw [line,Nat.testBit_or,Bool.or_eq_true]
    cases j with
    | zero =>
      simp at hl
      subst a
      left
      simpa using Wide.mask_mem hy ok
    | succ j =>
      right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.mul_succ]
      refine ⟨by simp; omega, ?_⟩
      rw [show 256*j+256+t-256 = 256*j+t by omega]
      exact ih (by simpa using hl)

theorem rows_mem {P : Pool} {k l : Key} {ks : List Key} {xs : List Line}
    {i j t : Nat} {x y : Line} (hx : xs[i]? = some x) (hl : ks[j]? = some l)
    (hy : (P l)[t]? = some y) (ok : compat k.1 l.1 k.2 l.2 x y = true) :
    (rows P k ks xs).testBit (256 * ks.length * i + (256*j+t)) = true := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a as ih =>
    rw [rows,Nat.testBit_or,Bool.or_eq_true]
    cases i with
    | zero =>
      simp at hx
      subst a
      left
      simpa using line_mem (k:=k) hl hy ok
    | succ i =>
      right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.mul_succ]
      refine ⟨by simp; omega, ?_⟩
      rw [show 256 * ks.length * i + 256 * ks.length + (256*j+t) - 256 * ks.length =
        256 * ks.length * i + (256*j+t) by omega]
      exact ih (by simpa using hx)

theorem table_mem {P : Pool} {k l : Key} {ks : List Key} {i j t : Nat} {x y : Line}
    (hx : (P k)[i]? = some x) (hl : ks[j]? = some l) (hy : (P l)[t]? = some y)
    (ok : compat k.1 l.1 k.2 l.2 x y = true) :
    ((table P k ks) >>> (256 * ks.length * i)).testBit (256*j+t) = true := by
  rw [Nat.testBit_shiftRight]
  exact rows_mem hx hl hy ok

end Switch.Net.Matrix

namespace Switch.Net.Matrix

def build (P : Pool) : List Key → List Fast.Row
  | [] => []
  | k :: ks => ⟨tags (P k), table P k ks⟩ :: build P ks

def Aligned (P : Pool) (ks : List Key) (w : Key → Line) (is : List Nat) : Prop :=
  ∀ j i : Nat, is[j]? = some i → ∃ k, ks[j]? = some k ∧ (P k)[i]? = some (w k)

theorem build_length (P : Pool) (ks : List Key) : (build P ks).length = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [build,List.length_cons,ih,List.length_cons]

theorem connect {P : Pool} {s : J → R → R} {ks : List Key} {w : Key → Line}
    (f : fits P s ks w) (h : ∀ k ∈ ks, (P k).length ≤ 254) :
    ∃ is : List Nat, Fast.Clique (build P ks) is ∧ Aligned P ks w is ∧
      ∀ z, Fast.code (build P ks) is z = ks.foldl (fun acc k => Fast.step acc (w k).1.val) z := by
  induction ks with
  | nil =>
    refine ⟨[], trivial, ?_, fun z => rfl⟩
    intro j i hj
    simp at hj
  | cons k ks ih =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (f.1 k (by simp)).1
    obtain ⟨hc,ht⟩ := List.pairwise_cons.mp f.2
    obtain ⟨is,cl,al,cd⟩ :=
      ih ⟨fun l hl => f.1 l (List.mem_cons_of_mem _ hl),ht⟩
        (fun l hl => h l (List.mem_cons_of_mem _ hl))
    refine ⟨i :: is,?_,?_,?_⟩
    · rw [build, Fast.Clique]
      refine ⟨?_,cl⟩
      intro j t hj
      obtain ⟨l,hl,hlt⟩ := al j t hj
      have hmem := List.mem_of_getElem? hl
      have hlen := h l (List.mem_cons_of_mem _ hmem)
      have hpos := (List.getElem?_eq_some_iff.mp hlt).choose
      refine ⟨by omega, ?_⟩
      rw [build_length]
      exact table_mem hi hl hlt (hc l hmem)
    · intro j t hj
      cases j with
      | zero =>
        simp at hj
        subst t
        exact ⟨k,rfl,hi⟩
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        obtain ⟨l,hl,hlt⟩ := al j t hj
        exact ⟨l,by simpa using hl,hlt⟩
    · intro z
      rw [build,Fast.code,List.foldl_cons,cd]
      have htag : Fast.tag ⟨tags (P k), table P k ks⟩ i = (w k).1.val := tags_get hi
      rw [htag]

end Switch.Net.Matrix

namespace Switch.Join

def digit (x : R) : Nat := if x.val < 2 then x.val else x.val - 3

def pack (t : J → R → R) : Nat :=
  (((((digit (t 0 3) * 7 + digit (t 0 4)) * 7 + digit (t 0 5)) * 7 +
    digit (t 1 3)) * 7 + digit (t 1 4)) * 7 + digit (t 1 5))

def mark (t : J → R → R) (h : R) : Nat := 7 * digit (t 0 h) + digit (t 1 h)

def row (code : Nat) (a : J) (h : R) : Nat :=
  (code >>> ((h.val - 3) * 8 + a.val * 4)) &&& 15

def Match (s : J → R → R) (code : Nat) : Prop :=
  ∀ a h, h ∈ homes → ∀ t, s a t = h → row code a h = t.val

def back (d : Nat) : Nat := if d < 2 then d else d+3

def first (z p : Nat) : Nat :=
  7 * (Nat.mod (z / (343 * p)) 7) + Nat.mod (z / p) 7

def flags (i : Nat) : Nat :=
  (1 <<< (i / 7)) ||| (128 <<< (Nat.mod i 7))

def octet (i : Nat) : Nat := back (i / 7) + 16 * back (Nat.mod i 7)

def codeOf (i j k l m n o : Nat) : Nat :=
  octet i + 256 * (octet j + 256 * (octet k + 256 *
    (octet l + 256 * (octet m + 256 * (octet n + 256 * octet o)))))

def isolated (x : Nat) : Nat := x ^^^ (x &&& (x - 1))

def position (b : Nat) : Nat :=
  let table := 3762508819988097413073072872543584677525223375037184394338996487988414181932085329055353629958208714152624052174912
  (table >>> (6 * (((b * 285870213051386505) >>> 58) &&& 63))) &&& 63

def gather : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, x, d =>
    if x == 0 then [] else
      let k := position (isolated x)
      (d+k) :: gather n (x >>> (k+1)) (d+k+1)

def choices (bits used : Nat) : List Nat :=
  (gather 49 bits 0).filter (fun i => flags i &&& used == 0)

def run (key m6 m7 m8 m9 : Nat) : List Nat :=
  let i := first key 49
  let j := first key 7
  let k := first key 1
  let p := flags i ||| flags j ||| flags k
  (choices m6 p).flatMap fun l =>
    let u := p ||| flags l
    (choices m7 u).flatMap fun m =>
      let v := u ||| flags m
      (choices m8 v).flatMap fun n =>
        (choices m9 (v ||| flags n)).map fun o => codeOf i j k l m n o

end Switch.Join

namespace Switch.Join

theorem and_bit (a : Bool) (m : Nat) (b : Bool) (n : Nat) :
    (Nat.bit a m &&& Nat.bit b n) = Nat.bit (a && b) (m &&& n) := by
  apply Nat.eq_of_testBit_eq
  rintro (_|i) <;> simp only [Nat.testBit_and, Nat.testBit_bit_zero, Nat.testBit_bit_succ]

theorem isolated_spec {x i : Nat} (h : x.testBit i = true) :
    ∃ k ≤ i, isolated x = 2^k := by
  induction x using Nat.binaryRec' generalizing i with
  | zero => simp at h
  | bit b x hn ih =>
    cases b with
    | true =>
      refine ⟨0,Nat.zero_le _,?_⟩
      have hx : Nat.bit true x - 1 = Nat.bit false x := by simp
      rw [isolated,hx,and_bit,Nat.xor_bit]
      simp
    | false =>
      cases i with
      | zero => simp at h
      | succ i =>
        rw [Nat.testBit_bit_succ] at h
        obtain ⟨k,hki,he⟩ := ih h
        refine ⟨k+1,by omega,?_⟩
        have nz : x ≠ 0 := fun e => Bool.false_ne_true (hn e)
        have hx : Nat.bit false x - 1 = Nat.bit true (x-1) := by
          simp only [Nat.bit_true,Nat.bit_false]
          omega
        rw [isolated,hx,and_bit,Nat.xor_bit]
        change Nat.bit false (isolated x) = _
        rw [he,Nat.bit_false,pow_succ,Nat.mul_comm]

theorem position_spec (k : Nat) (hk : k < 49) : position (2^k) = k :=
  (show ∀ i : Fin 49, position (2^i.val) = i.val by decide +kernel) ⟨k,hk⟩

theorem gather_mem {x i n : Nat} (h : x.testBit i = true) (hi : i < n)
    (hn : n ≤ 49) (d : Nat) : d + i ∈ gather n x d := by
  induction n generalizing x i d with
  | zero => omega
  | succ n ih =>
    obtain ⟨k,hki,he⟩ := isolated_spec h
    have nz : x ≠ 0 := by intro hx; simp [hx] at h
    simp only [gather,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,ite_false,he,
      position_spec k (by omega),List.mem_cons]
    rcases hki.eq_or_lt with rfl|hlt
    · left; rfl
    · right
      have hh : (x >>> (k+1)).testBit (i-(k+1)) = true := by
        rw [Nat.testBit_shiftRight,Nat.add_sub_of_le hlt]
        exact h
      rw [show d+i = d+k+1+(i-(k+1)) by omega]
      exact ih hh (by omega) (by omega) _

theorem rem (x n : Nat) : Nat.mod x n = x % n := rfl

theorem digit_lt (r : R) : digit r < 7 :=
  (show ∀ r : R, digit r < 7 by decide +kernel) r

theorem digit_back {r : R} (hr : r ∈ freeRows) : back (digit r) = r.val :=
  (show ∀ r : R, r ∈ freeRows → back (digit r) = r.val by decide +kernel) r hr

theorem fields (t : J → R → R) :
    first (pack t) 49 = mark t 3 ∧
    first (pack t) 7 = mark t 4 ∧ first (pack t) 1 = mark t 5 := by
  have u := digit_lt (t 0 3)
  have v := digit_lt (t 0 4)
  have w := digit_lt (t 0 5)
  have x := digit_lt (t 1 3)
  have y := digit_lt (t 1 4)
  have z := digit_lt (t 1 5)
  simp only [first, pack, mark, rem]
  omega

theorem mark_bound (t : J → R → R) (h : R) : mark t h < 49 := by
  have x := digit_lt (t 0 h)
  have y := digit_lt (t 1 h)
  unfold mark
  omega

theorem mark_split (t : J → R → R) (h : R) :
    mark t h / 7 = digit (t 0 h) ∧ Nat.mod (mark t h) 7 = digit (t 1 h) := by
  have he := digit_lt (t 1 h)
  simp only [mark,rem]
  omega

theorem flags_spec (t : J → R → R) (h : R) (n : Nat) :
    (flags (mark t h)).testBit n = true ↔
      digit (t 0 h) = n ∨ 7 + digit (t 1 h) = n := by
  rw [flags, (mark_split t h).1, (mark_split t h).2, Nat.one_shiftLeft,
    Nat.shiftLeft_eq, show (128 : Nat) = 2^7 by rfl, ← pow_add, Nat.testBit_or,
    Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_iff, decide_eq_true_iff]

variable {q : Shadow} {s t : J → R → R}

def Returns (s t : J → R → R) : Prop := ∀ a h, h ∈ homes → s a (t a h) = h

theorem free (g : reducedGeometry q s) (ht : Returns s t)
    (a : J) {h : R} (hh : h ∈ homes) : t a h ∈ freeRows :=
  (Net.LiftDetail.allowed g a h _ hh (ht a h hh)).1

theorem distinct (g : reducedGeometry q s) (ht : Returns s t) (a : J)
    {h k : R} (hh : h ∈ homes) (hk : k ∈ homes) (hne : h ≠ k) :
    digit (t a h) ≠ digit (t a k) := by
  intro he
  have hx := congrArg back he
  rw [digit_back (free g ht a hh), digit_back (free g ht a hk)] at hx
  exact hne ((ht a h hh).symm.trans ((congrArg (s a) (Fin.ext hx)).trans (ht a k hk)))

theorem no_conflict (g : reducedGeometry q s) (ht : Returns s t)
    {h k : R} (hh : h ∈ homes) (hk : k ∈ homes) (hne : h ≠ k) :
    flags (mark t h) &&& flags (mark t k) = 0 := by
  have d0 := distinct g ht 0 hh hk hne
  have d1 := distinct g ht 1 hh hk hne
  have h0 := digit_lt (t 0 h)
  have k0 := digit_lt (t 0 k)
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Bool.eq_iff_iff,Nat.testBit_and,Bool.and_eq_true,flags_spec,flags_spec]
  simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false]
  rintro ⟨u, v⟩
  rcases u with hu|hu <;> rcases v with hv|hv <;> omega

theorem extend_mem {h : R} {bits used : Nat}
    (hb : bits.testBit (mark t h) = true)
    (hd : flags (mark t h) &&& used = 0) : mark t h ∈ choices bits used := by
  apply List.mem_filter.mpr
  refine ⟨?_,beq_iff_eq.mpr hd⟩
  simpa only [Nat.zero_add] using gather_mem hb (mark_bound t h) (le_refl _) 0

def full (t : J → R → R) :=
  codeOf (mark t 3) (mark t 4) (mark t 5) (mark t 6)
    (mark t 7) (mark t 8) (mark t 9)

theorem full_mem {m6 m7 m8 m9 : Nat}
    (g : reducedGeometry q s) (ht : Returns s t)
    (h6 : m6.testBit (mark t 6) = true)
    (h7 : m7.testBit (mark t 7) = true)
    (h8 : m8.testBit (mark t 8) = true)
    (h9 : m9.testBit (mark t 9) = true) :
    full t ∈ run (pack t) m6 m7 m8 m9 := by
  obtain ⟨h3,h4,h5⟩ := fields t
  simp only [run,h3,h4,h5,List.mem_flatMap,List.mem_map]
  refine ⟨mark t 6, extend_mem h6 ?_, mark t 7, extend_mem h7 ?_,
          mark t 8, extend_mem h8 ?_, mark t 9, extend_mem h9 ?_, rfl⟩
  all_goals
    simp only [Nat.and_or_distrib_left]
    repeat' first
      | apply no_conflict g ht <;> decide +kernel
      | apply show ∀ {x y : Nat}, x = 0 → y = 0 → x ||| y = 0 by
          rintro x y rfl rfl; rfl

theorem octet_mark (g : reducedGeometry q s) (ht : Returns s t)
    {h : R} (hh : h ∈ homes) :
    octet (mark t h) = (t 0 h).val + 16 * (t 1 h).val := by
  rw [octet,(mark_split t h).1,(mark_split t h).2,
      digit_back (free g ht 0 hh),digit_back (free g ht 1 hh)]

theorem read_row (code : Nat) (a : J) (h : R) :
    row code a h = Nat.mod (code / 2 ^ ((h.val - 3) * 8 + a.val * 4)) 16 := by
  rw [row,Nat.shiftRight_eq_div_pow,show (15:Nat) = 2^4-1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rfl

set_option maxHeartbeats 1000000 in
theorem full_match (g : reducedGeometry q s) (ht : Returns s t) :
    Match s (full t) := by
  intro a h hh r hr
  have he : r = t a h := (g.2.1 a).injective (hr.trans (ht a h hh).symm)
  subst r
  rw [read_row,rem,full,codeOf,
      octet_mark g ht (h:=3) (by decide +kernel),octet_mark g ht (h:=4) (by decide +kernel),
      octet_mark g ht (h:=5) (by decide +kernel),octet_mark g ht (h:=6) (by decide +kernel),
      octet_mark g ht (h:=7) (by decide +kernel),octet_mark g ht (h:=8) (by decide +kernel),
      octet_mark g ht (h:=9) (by decide +kernel)]
  have ha : ∀ i : J, i = 0 ∨ i = 1 := by decide +kernel
  have hm : ∀ i : R, i ∈ homes →
      i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by decide +kernel
  rcases ha a with rfl|rfl <;>
    rcases hm h hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num <;> omega

theorem run_complete {key m6 m7 m8 m9 : Nat} (g : reducedGeometry q s)
    (ht : ∀ a h, h ∈ homes → s a (t a h) = h) (hk : key = pack t)
    (h6 : m6.testBit (mark t 6) = true)
    (h7 : m7.testBit (mark t 7) = true)
    (h8 : m8.testBit (mark t 8) = true)
    (h9 : m9.testBit (mark t 9) = true) :
    ∃ code ∈ run key m6 m7 m8 m9, Match s code := by
  subst key
  exact ⟨full t, full_mem g ht h6 h7 h8 h9, full_match g ht⟩

end Switch.Join

namespace Switch.Net.Late

/-- Each 256-bit field stores positions selecting the same return row. -/
def labels : List Line → Nat
  | [] => 0
  | x :: xs => Nat.lor (Nat.shiftLeft 1 (Nat.mul 256 x.1.val)) (Nat.shiftLeft (labels xs) 1)

def bins (P : Pool) (ks : List Key) : List (Nat × Nat) :=
  ks.map fun k => ((k.2.val - 3) * 8 + k.1.val * 4, labels (P k))

def readBin (x : Nat × Nat) (code : Nat) : Nat :=
  Fast.cell (Nat.shiftRight x.2
    (Nat.mul 256 (Nat.land (Nat.shiftRight code x.1) 15)))

def initial (code : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | x :: ls => Nat.lor (readBin x code) (Nat.shiftLeft (initial code ls) 256)

structure Data where
  rs : List Fast.Row
  bs : List (Nat × Nat)

def pack (ks : List Key) (P : Pool) : Data := ⟨Matrix.build P ks, bins P ks⟩

noncomputable def run (d : Data) (code : Nat) : Bool :=
  Fast.empty d.rs (initial code d.bs)

noncomputable def check (ks : List Key) (P : Pool) (code : Nat) : Bool :=
  run (pack ks P) code

theorem labels_bit {xs : List Line} {x : Line} {i : Nat} (hx : xs[i]? = some x) :
    (labels xs).testBit (256 * x.1.val + i) = true := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a as ih =>
    change ((1 <<< (256 * a.1.val) : Nat) ||| (labels as <<< 1)).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    cases i with
    | zero =>
      simp at hx
      subst a
      exact Or.inl (by simp [Nat.shiftLeft_eq])
    | succ i =>
      right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
      refine ⟨by simp; omega,?_⟩
      rw [show 256 * x.1.val + (i+1) - 1 = 256 * x.1.val + i by omega]
      exact ih (by simpa using hx)

theorem read_high (x : Nat × Nat) (code i : Nat) (hi : 255 ≤ i) :
    (readBin x code).testBit i = false := by
  unfold readBin
  generalize Nat.shiftRight _ _ = z
  change (z &&& (2^255 - 1)).testBit i = false
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false (Nat.not_lt.mpr hi),Bool.and_false]

theorem initial_test {bs : List (Nat × Nat)} {b : Nat × Nat} {j : Nat}
    (hb : bs[j]? = some b) (code i : Nat) (hi : i < 256) :
    (initial code bs).testBit (256*j+i) = (readBin b code).testBit i := by
  induction bs generalizing j with
  | nil => simp at hb
  | cons a as ih =>
    change (readBin a code ||| (initial code as <<< 256)).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero =>
      simp at hb
      subst a
      simp [Nat.not_le.mpr hi]
    | succ j =>
      rw [read_high _ _ _ (by omega), Nat.mul_succ, decide_eq_true (by omega : 256 ≤ 256*j+256+i),
        Bool.true_and, Bool.false_or]
      rw [show 256*j+256+i-256 = 256*j+i by omega]
      exact ih (by simpa using hb)

theorem initial_clean (code : Nat) (bs : List (Nat × Nat)) :
    Fast.Clean (initial code bs) bs.length := by
  intro j hj
  rw [initial_test (List.getElem?_eq_getElem hj) _ _ (by decide), read_high _ _ _ (by decide)]

variable {q : Shadow} {s : J → R → R} {P : Pool} {ks : List Key} {code : Nat}

theorem initial_active {w : Key → Line} {is : List Nat}
    (hs : Shape ks) (hb : ∀ k ∈ ks, (P k).length ≤ 254) (hm : Join.Match s code)
    (f : fits P s ks w) (ha : Matrix.Aligned P ks w is) :
    Fast.Active (initial code (bins P ks)) is := by
  intro j i hj
  obtain ⟨k,hk,hi⟩ := ha j i hj
  have hk' := List.mem_of_getElem? hk
  have hc := hm k.1 k.2 (hs.2.2 k hk') (w k).1 (f.1 k hk').2
  have hlen := hb k hk'
  have hit := (List.getElem?_eq_some_iff.mp hi).choose
  have hlt : i < 255 := by omega
  refine ⟨hlt,?_⟩
  have hget : (bins P ks)[j]? =
      some ((k.2.val - 3) * 8 + k.1.val * 4, labels (P k)) := by
    simp only [bins, List.getElem?_map,hk, Option.map_some]
  rw [initial_test hget code i (by omega)]
  change (Fast.cell (labels (P k) >>> (256 * Join.row code k.1 k.2))).testBit i = true
  rw [hc,Fast.cell_bit hlt,Nat.testBit_shiftRight]
  exact labels_bit hi

theorem reject (g : reducedGeometry q s) (hl : AllLift q s) (hp : P = candidates q)
    (hs : Shape ks) (hb : ∀ k ∈ ks, (P k).length ≤ 254) (hm : Join.Match s code) :
    check ks P code = false := by
  subst P
  obtain ⟨w,fw⟩ := fits_of_lift g hl hs
  obtain ⟨is,cl,al,_⟩ := Matrix.connect fw hb
  refine Fast.not_empty ?_ (initial_active hs hb hm fw al) cl
  dsimp only [pack]
  rw [Matrix.build_length]
  simpa only [bins,List.length_map] using initial_clean code (bins (candidates q) ks)

end Switch.Net.Late

namespace Switch.Net.Late

def Valid (P : Pool) (d : Data) : Prop :=
  ∃ ks, Shape ks ∧ (∀ k ∈ ks, (P k).length ≤ 254) ∧ pack ks P = d

noncomputable def approve (ds : List Data) (xs : List Nat) : Bool :=
  xs.all fun x =>
    match ds[Nat.land x (nat_lit 15)]? with
    | none => false
    | some d => run d (Nat.shiftRight x (nat_lit 4))

variable {P : Pool} {ds : List Data} {ls : List (List Nat)}

theorem valid_of_pack {d : Data} {ks : List Key}
    (hb : ∀ a h, h ∈ homes → (P (a,h)).length ≤ 254)
    (hs : Shape ks) (he : pack ks P = d) : Valid P d :=
  ⟨ks,hs,fun k hk => hb k.1 k.2 (hs.2.2 k hk),he⟩

theorem valid_cons {d : Data} (hd : Valid P d) (ht : ∀ e ∈ ds, Valid P e) :
    ∀ e ∈ d :: ds, Valid P e :=
  List.forall_mem_cons.mpr ⟨hd,ht⟩

theorem valid_nil (P : Pool) : ∀ d ∈ ([] : List Data), Valid P d :=
  fun _ h => (List.not_mem_nil h).elim

theorem approve_cons {xs : List Nat} (ha : approve ds xs = true)
    (ht : ∀ ys ∈ ls, approve ds ys = true) :
    ∀ ys ∈ xs :: ls, approve ds ys = true :=
  List.forall_mem_cons.mpr ⟨ha,ht⟩

theorem approve_nil (ds : List Data) : ∀ xs ∈ ([] : List (List Nat)), approve ds xs = true :=
  fun _ h => (List.not_mem_nil h).elim

theorem rejectAll {q : Shadow} {s : J → R → R} {c : Nat}
    (g : reducedGeometry q s) (hl : AllLift q s) (hp : P = candidates q)
    (v : ∀ d ∈ ds, Valid P d) (a : ∀ xs ∈ ls, approve ds xs = true)
    (m : c ∈ ls.flatten.map (fun x => x >>> 4)) (hm : Join.Match s c) : False := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  obtain ⟨xs,hxs,hmem⟩ := List.mem_flatten.mp hx
  have ht := List.all_eq_true.mp (a xs hxs) x hmem
  split at ht
  · contradiction
  · rename_i d hd
    obtain ⟨ks,hs,hb,he⟩ := v d (List.mem_of_getElem? hd)
    rw [← he] at ht
    exact Bool.false_ne_true ((reject g hl hp hs hb hm).symm.trans ht)

end Switch.Net.Late

namespace Switch.Compact

structure Summary where
  cap : Nat
  buckets : Nat
  offsets : Nat
  veto : Nat
  records : Nat

def index (T : Summary) (k : Nat) : Nat :=
  Nat.mod (Nat.add k (Nat.land
    (Nat.shiftRight T.offsets (Nat.mul 16 (Nat.mod k T.buckets))) 65535))
    (Nat.add T.cap 1)

def bits (w start mask : Nat) := Nat.land (Nat.shiftRight w start) mask

def recordAt (T : Summary) (i : Nat) : Nat :=
  bits T.records (Nat.mul 213 i) (2^213-1)

def key (v : Nat) : Nat := Nat.shiftRight v 196

def mask (v j : Nat) : Nat := bits v (Nat.mul 49 j) (2^49-1)

def check (T : Summary) (j k b : Nat) : Bool :=
  let v := recordAt T (index T k)
  bif Nat.beq (key v) k then
    Nat.beq (bits (mask v j) b 1) 1
  else
    !(Nat.beq (bits T.veto (Nat.mul 2 k) 3) j)

def expand (v : Nat) :=
  Join.run (key v) (mask v 0) (mask v 1) (mask v 2) (mask v 3)

def survivors (T : Summary) (i n : Nat) : List Nat :=
  (List.range n).flatMap (fun j => expand (recordAt T (i+j)))

theorem single_bit (x b : Nat) :
    Nat.beq (bits x b 1) 1 = true → x.testBit b = true := by
  intro h
  change (bits x b 1 == 1) = true at h
  have he := beq_iff_eq.mp h
  have ht := congrArg (fun n => Nat.testBit n 0) he
  simpa [bits,Nat.testBit_and,Nat.testBit_shiftRight] using ht

variable {q : Shadow} {s t : J → R → R}

theorem reduces (g : reducedGeometry q s) (ht : ∀ a h, h ∈ homes → s a (t a h) = h)
    (T : Summary)
    (h6 : check T 0 (Join.pack t) (Join.mark t 6) = true)
    (h7 : check T 1 (Join.pack t) (Join.mark t 7) = true)
    (h8 : check T 2 (Join.pack t) (Join.mark t 8) = true)
    (h9 : check T 3 (Join.pack t) (Join.mark t 9) = true) :
    ∃ c ∈ survivors T 0 (T.cap+1), Join.Match s c := by
  let k := Join.pack t
  let i := index T k
  let v := recordAt T i
  have hi : i < T.cap+1 := Nat.mod_lt _ (Nat.succ_pos _)
  by_cases hv : key v = k
  · have hx : Nat.beq (key v) k = true := beq_iff_eq.mpr hv
    unfold check at h6 h7 h8 h9
    change Nat.beq (key (recordAt T (index T (Join.pack t)))) (Join.pack t) = true at hx
    simp only [hx,Bool.cond_true] at h6 h7 h8 h9
    have ex : ∃ c ∈ expand v, Join.Match s c :=
      Join.run_complete g ht hv (single_bit _ _ h6) (single_bit _ _ h7)
        (single_bit _ _ h8) (single_bit _ _ h9)
    obtain ⟨c,mc,hc⟩ := ex
    refine ⟨c,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩,hc⟩
    rwa [Nat.zero_add]
  · have hx : Nat.beq (key (recordAt T (index T (Join.pack t)))) (Join.pack t) = false :=
      beq_eq_false_iff_ne.mpr hv
    unfold check at h6 h7 h8 h9
    simp only [hx,Bool.cond_false,Bool.not_eq_true'] at h6 h7 h8 h9
    let n := bits T.veto (Nat.mul 2 (Join.pack t)) 3
    have le : n ≤ 3 := Nat.and_le_right
    have h0 : n ≠ 0 := beq_eq_false_iff_ne.mp h6
    have h1 : n ≠ 1 := beq_eq_false_iff_ne.mp h7
    have h2 : n ≠ 2 := beq_eq_false_iff_ne.mp h8
    have h3 : n ≠ 3 := beq_eq_false_iff_ne.mp h9
    omega

end Switch.Compact

namespace Switch.Net

def patch (q : Shadow) (k : Key)
    (xs : {v : List Line // candidates q k = v}) (P : Pool) : Pool :=
  fun j => if j = k then xs.val else P j

theorem patch_eq (q : Shadow) (k : Key)
    (xs : {v : List Line // candidates q k = v}) :
    patch q k xs (candidates q) = candidates q := by
  funext j
  unfold patch
  by_cases h : j = k
  · subst j; simp [xs.property]
  · simp [h]

def Bounded (P : Pool) := ∀ a h, h ∈ homes → (P (a,h)).length ≤ 254

def quartet (h : R) : List Key := [(0,3),(0,4),(0,5),(0,h),(1,3),(1,4),(1,5),(1,h)]

end Switch.Net

namespace Switch.Compact
open Net

def pop (z : Nat) : Nat := Nat.shiftRight z (nat_lit 4)
def tip (z : Nat) : Nat := Nat.land z (nat_lit 15)
def dig (z : Nat) : Nat :=
  let t := tip z
  Bool.rec (motive := fun _ => Nat) (Nat.sub t 3) t (Nat.ble t 1)

theorem pop_step (z : Nat) (r : R) : pop (Fast.step z r.val) = z := by
  change ((z <<< 4) + r.val) >>> 4 = z
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem dig_step (z : Nat) (r : R) : dig (Fast.step z r.val) = Join.digit r := by
  have h : tip (Fast.step z r.val) = r.val := by
    change ((z <<< 4) + r.val) &&& (2^4-1) = r.val
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  unfold dig
  rw [h]
  exact (show ∀ i : R, Bool.rec (motive := fun _ => Nat)
    (Nat.sub i.val 3) i.val (Nat.ble i.val 1) = Join.digit i by decide +kernel) r

def extend (k t : Nat) : Nat := Nat.add (Nat.mul k (nat_lit 7)) t
def lookupKey (z : Nat) : Nat :=
  let b := pop z
  let c := pop b
  let d := pop c
  let e := pop (pop d)
  let f := pop e
  let g := pop f
  extend (extend (extend (extend (extend (dig g) (dig f)) (dig e)) (dig d)) (dig c)) (dig b)

def lookupPair (z : Nat) : Nat := extend (dig (pop (pop (pop (pop z))))) (dig z)

def accept (T : Summary) (j z : Nat) : Bool :=
  check T j (lookupKey z) (lookupPair z)

def seed (t : J → R → R) (h : R) : Nat :=
  (quartet h).foldl (fun z k => Fast.step z (t k.1 k.2).val) 0

theorem decode (T : Summary) (j : Nat) (t : J → R → R) (h : R) :
    accept T j (seed t h) = check T j (Join.pack t) (Join.mark t h) := by
  simp only [accept, seed, quartet, lookupKey, lookupPair, List.foldl_cons, List.foldl_nil,
    pop_step, dig_step]
  rw [Join.mark, Nat.mul_comm 7]
  rfl

def init : Nat := Fast.low 8

theorem clear_init : Fast.Clean init 8 := by
  unfold Fast.Clean
  decide +kernel

theorem init_bits : ∀ j < 8, ∀ i < 255, init.testBit (256*j+i) = true := by
  decide +kernel

noncomputable def gate (T : Summary) (j : Nat) (rs : List Fast.Row) (m : Nat) : Bool :=
  (Fast.walk rs (Fast.restrictHead init m) 0 []).all (accept T j)

noncomputable def groupOK (T : Summary) (j : Nat) (rs : List Fast.Row) : Prop :=
  ∀ m ∈ Fast.windows 8 32, gate T j rs m = true

theorem gate_mem {T : Summary} {j : Nat} {rs : List Fast.Row} {is : List Nat}
    (sz : rs.length = 8) (hc : Fast.Clique rs is)
    (bound : ∀ l i : Nat, is[l]? = some i → i < 255)
    (h : groupOK T j rs) : accept T j (Fast.code rs is 0) = true := by
  have hm : Fast.Active init is := by
    intro l i hi
    have hl := (List.getElem?_eq_some_iff.mp hi).choose
    have hs := Fast.clique_len hc
    have hb := bound l i hi
    exact ⟨hb, init_bits l (by omega) i hb⟩
  have hv : Fast.code rs is 0 ∈ Fast.blocks rs
      (Fast.segments init (Fast.windows 8 32)) := by
    cases rs with
    | nil => contradiction
    | cons r rs =>
      cases is with
      | nil => contradiction
      | cons i is =>
        apply Fast.segments_mem (hd:=hm) (hc:=hc)
        · exact (show Fast.Clean init (r::rs).length by rw [sz]; exact clear_init)
        · exact Fast.covers_windows (by decide) (by decide)
  obtain ⟨_,hd,hb⟩ := List.mem_flatMap.mp hv
  obtain ⟨m,hmm,rfl⟩ := List.mem_map.mp hd
  exact List.all_eq_true.mp (h m hmm) _ hb

end Switch.Compact

namespace Switch.Compact

open Net

variable {q : Shadow} {P : Pool} {s t : J → R → R}

theorem bounds_of_shape {ks : List Key} (h : Shape ks) (hP : Bounded P) :
    ∀ k ∈ ks, (P k).length ≤ 254 := fun k hk => hP _ _ (h.2.2 k hk)

theorem checks_seed (g : reducedGeometry q s) (ha : AllLift q s)
    (ht : ∀ a h, h ∈ homes → s a (t a h) = h)
    (hp : P = candidates q) (hb : Bounded P) {h : R} {j : Nat}
    (hs : Shape (quartet h)) {T : Summary}
    (ok : groupOK T j (Matrix.build P (quartet h))) :
    check T j (Join.pack t) (Join.mark t h) = true := by
  subst P
  obtain ⟨w,f⟩ := fits_of_lift g ha hs
  have hlen := bounds_of_shape hs hb
  obtain ⟨is,hc,hal,hcode⟩ := Matrix.connect f hlen
  have hm := gate_mem (by rw [Matrix.build_length]; rfl) hc (by
    intro l i hi
    obtain ⟨k,hk,hik⟩ := hal l i hi
    have h₁ := (List.getElem?_eq_some_iff.mp hik).choose
    have h₂ := hlen k (List.mem_of_getElem? hk)
    omega) ok
  have eq : ∀ k ∈ quartet h, (w k).1 = t k.1 k.2 := by
    intro k hk
    exact (g.2.1 k.1).injective ((f.1 k hk).2.trans (ht _ _ (hs.2.2 k hk)).symm)
  rw [hcode] at hm
  have transfer : ∀ ks : List Key, (∀ k ∈ ks, (w k).1 = t k.1 k.2) → ∀ z,
      ks.foldl (fun acc k => Fast.step acc (w k).1.val) z =
        ks.foldl (fun acc k => Fast.step acc (t k.1 k.2).val) z := by
    intro ks
    induction ks with
    | nil => exact fun _ _ => rfl
    | cons k ks ih =>
      intro hw z
      rw [List.foldl_cons,List.foldl_cons,hw k (by simp)]
      exact ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)) _
  rw [transfer _ eq] at hm
  rw [← decode T j t h]
  exact hm

theorem sh6 : Shape (quartet 6) := by unfold Shape; decide +kernel
theorem sh7 : Shape (quartet 7) := by unfold Shape; decide +kernel
theorem sh8 : Shape (quartet 8) := by unfold Shape; decide +kernel
theorem sh9 : Shape (quartet 9) := by unfold Shape; decide +kernel

theorem reaches (g : reducedGeometry q s) (ha : AllLift q s)
    (hp : P = candidates q) (hb : Bounded P) {T : Summary}
    (h6 : groupOK T 0 (Matrix.build P (quartet 6)))
    (h7 : groupOK T 1 (Matrix.build P (quartet 7)))
    (h8 : groupOK T 2 (Matrix.build P (quartet 8)))
    (h9 : groupOK T 3 (Matrix.build P (quartet 9))) :
    ∃ c ∈ survivors T 0 (T.cap+1), Join.Match s c := by
  let t : J → R → R := fun a => Function.invFun (s a)
  have ht : ∀ a h, h ∈ homes → s a (t a h) = h :=
    fun a h _ => Function.rightInverse_invFun (g.2.1 a).surjective h
  exact reduces g ht T
    (checks_seed g ha ht hp hb sh6 h6)
    (checks_seed g ha ht hp hb sh7 h7)
    (checks_seed g ha ht hp hb sh8 h8)
    (checks_seed g ha ht hp hb sh9 h9)

def Result (q : Shadow) : Prop := ∀ s, reducedGeometry q s → AllLift q s → False

theorem change_rows {T : Summary} {j : Nat} {rs vs : List Fast.Row}
    (e : rs = vs) (h : groupOK T j vs) : groupOK T j rs := e.symm ▸ h

noncomputable def blockOK (T : Summary) (j : Nat) (rs : List Fast.Row) (i : Nat) : Bool :=
  gate T j rs (Fast.window (i*8) 8)

theorem byBlocks {T : Summary} {j : Nat} {rs : List Fast.Row}
    (b0 : blockOK T j rs 0 = true)
    (b1 : blockOK T j rs 1 = true)
    (b2 : blockOK T j rs 2 = true)
    (b3 : blockOK T j rs 3 = true)
    (b4 : blockOK T j rs 4 = true)
    (b5 : blockOK T j rs 5 = true)
    (b6 : blockOK T j rs 6 = true)
    (b7 : blockOK T j rs 7 = true)
    (b8 : blockOK T j rs 8 = true)
    (b9 : blockOK T j rs 9 = true)
    (b10 : blockOK T j rs 10 = true)
    (b11 : blockOK T j rs 11 = true)
    (b12 : blockOK T j rs 12 = true)
    (b13 : blockOK T j rs 13 = true)
    (b14 : blockOK T j rs 14 = true)
    (b15 : blockOK T j rs 15 = true)
    (b16 : blockOK T j rs 16 = true)
    (b17 : blockOK T j rs 17 = true)
    (b18 : blockOK T j rs 18 = true)
    (b19 : blockOK T j rs 19 = true)
    (b20 : blockOK T j rs 20 = true)
    (b21 : blockOK T j rs 21 = true)
    (b22 : blockOK T j rs 22 = true)
    (b23 : blockOK T j rs 23 = true)
    (b24 : blockOK T j rs 24 = true)
    (b25 : blockOK T j rs 25 = true)
    (b26 : blockOK T j rs 26 = true)
    (b27 : blockOK T j rs 27 = true)
    (b28 : blockOK T j rs 28 = true)
    (b29 : blockOK T j rs 29 = true)
    (b30 : blockOK T j rs 30 = true)
    (b31 : blockOK T j rs 31 = true)
    : groupOK T j rs := by
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  let k : Fin 32 := ⟨i, List.mem_range.mp hi⟩
  suffices h : ∀ k : Fin 32, blockOK T j rs k.val = true from h k
  intro a
  fin_cases a
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
end Switch.Compact
