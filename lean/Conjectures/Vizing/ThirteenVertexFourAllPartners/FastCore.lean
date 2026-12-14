import Conjectures.Vizing.ThirteenVertexFourAllPartners.StrongNormal

section

open Finset
open scoped Classical

namespace Vizing13

/-! # Direct bitwise primitives and fast Array-backed decks -/

abbrev fsL := Nat.land
abbrev fsO := Nat.lor
abbrev fsX := Nat.xor
abbrev fsSL := Nat.shiftLeft
abbrev fsSR := Nat.shiftRight

theorem natShl_tb (a n k : ℕ) :
    (Nat.shiftLeft a n).testBit k = (decide (n ≤ k) && a.testBit (k - n)) :=
  Nat.testBit_shiftLeft a

theorem one_shl_tb (x k : ℕ) :
    (Nat.shiftLeft 1 x).testBit k = decide (k = x) := by
  rw [natShl_tb]
  by_cases hkx : k = x
  · subst hkx; simp
  · by_cases hle : x ≤ k
    · have hpos : k - x ≠ 0 := by omega
      have h1 : (1 : ℕ).testBit (k - x) = false := by
        have hlt : 1 < 2 ^ (k - x) := by
          have : 1 ≤ k - x := by omega
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (k - x) := Nat.pow_le_pow_right (by decide) this
        exact Nat.testBit_eq_false_of_lt hlt
      simp [hle, hkx, h1]
    · simp [hle, hkx]

theorem firstIncreaseF {a b m : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) (hab : a < b) :
    ∃ k < m, a.testBit k = false ∧ b.testBit k = true ∧
      ∀ u, k < u → a.testBit u = b.testBit u := by
  let dif := (range m).filter fun k => a.testBit k ≠ b.testBit k
  have hlarge (k : ℕ) (hk : m ≤ k) : a.testBit k = b.testBit k := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
    rw [Nat.testBit_eq_false_of_lt (ha.trans_le hpow), Nat.testBit_eq_false_of_lt (hb.trans_le hpow)]
  have hne : dif.Nonempty := by
    by_contra hn
    apply hab.ne
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < m
    · by_contra h
      exact hn ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, h⟩⟩
    · exact hlarge k (le_of_not_gt hk)
  let k := dif.max' hne
  have hk : k ∈ dif := dif.max'_mem hne
  have hkm : k < m := mem_range.mp (mem_filter.mp hk).1
  have hdiff : a.testBit k ≠ b.testBit k := (mem_filter.mp hk).2
  have high (u : ℕ) (hu : k < u) : a.testBit u = b.testBit u := by
    by_cases hm : u < m
    · by_contra hd
      exact (not_le_of_gt hu) (dif.le_max' _ (mem_filter.mpr ⟨mem_range.mpr hm, hd⟩))
    · exact hlarge u (le_of_not_gt hm)
  refine ⟨k, hkm, ?_⟩
  cases he : a.testBit k <;> cases hf : b.testBit k
  · exact (hdiff (he.trans hf.symm)).elim
  · exact ⟨rfl, rfl, high⟩
  · exact (not_lt_of_gt hab (Nat.lt_of_testBit k hf he (fun u hu => (high u hu).symm))).elim
  · exact (hdiff (he.trans hf.symm)).elim

def allB (full : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => full
  | n + 1 => fsL (allB full f n) (f n)

def anyB (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => fsO (anyB f n) (f n)

theorem allB_bit {full h : ℕ} (hf : full.testBit h = true) (f : ℕ → ℕ) :
    ∀ n, (allB full f n).testBit h = true ↔ ∀ i < n, (f i).testBit h = true
  | 0 => ⟨fun _ _ hi => (Nat.not_lt_zero _ hi).elim, fun _ => hf⟩
  | n + 1 => by
    rw [allB, natLand_bit, allB_bit hf f n]
    constructor
    · rintro ⟨ha, hb⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ha i hlt
      · exact hb
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

theorem anyB_bit {h : ℕ} (f : ℕ → ℕ) :
    ∀ n, (anyB f n).testBit h = true ↔ ∃ i < n, (f i).testBit h = true
  | 0 => ⟨fun h0 => by simp [anyB] at h0, fun ⟨_, hi, _⟩ => (Nat.not_lt_zero _ hi).elim⟩
  | n + 1 => by
    rw [anyB, natLor_bit, anyB_bit f n]
    constructor
    · rintro (⟨i, hi, hfi⟩ | hn)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
      · exact ⟨n, Nat.lt_succ_self n, hn⟩
    · rintro ⟨i, hi, hfi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hfi⟩
      · exact Or.inr hfi

def addThreshF (edge lower : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: xs => fsO a (fsL lower edge) :: addThreshF edge a xs

def threshF (full : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ → List ℕ
  | 0 => List.replicate k 0
  | n + 1 => addThreshF (f n) full (threshF full f k n)

def atLeastBitsF (full n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => full
  | k + 1 => (threshF full f (k + 1) n)[k]?.getD 0

private theorem addThreshF_len (edge lower : ℕ) (xs : List ℕ) :
    (addThreshF edge lower xs).length = xs.length := by
  induction xs generalizing lower with
  | nil => rfl
  | cons a xs ih => simp [addThreshF, ih]

private theorem addThreshF_get (edge lower : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (addThreshF edge lower xs)[i]?.getD 0 =
      fsO (xs[i]?.getD 0) (fsL (if i = 0 then lower else xs[i - 1]?.getD 0) edge) := by
  induction xs generalizing i lower with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => simp [addThreshF]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hsub := ih a i hi'
      cases i with
      | zero => simpa [addThreshF] using hsub
      | succ j => simpa [addThreshF] using hsub

private theorem threshF_len (full : ℕ) (f : ℕ → ℕ) (k n : ℕ) :
    (threshF full f k n).length = k := by
  induction n with
  | zero => simp [threshF]
  | succ n ih => rw [threshF, addThreshF_len, ih]

private theorem threshF_get_bit {full h : ℕ} (hf : full.testBit h = true) (f : ℕ → ℕ) (k n : ℕ) :
    ∀ i < k, ((threshF full f k n)[i]?.getD 0).testBit h = true ↔
      i + 1 ≤ ((List.range n).filter fun t => (f t).testBit h).length := by
  induction n with
  | zero =>
    intro i hi
    have heq : (List.replicate k 0)[i]?.getD 0 = 0 := by
      rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_replicate]; rfl
    simp [threshF, heq]
  | succ n ih =>
    intro i hi
    rw [threshF, addThreshF_get _ _ _ _ (by rw [threshF_len]; exact hi)]
    rw [natLor_bit, natLand_bit, ih i hi]
    have hrange : ((List.range (n + 1)).filter fun t => (f t).testBit h).length =
        ((List.range n).filter fun t => (f t).testBit h).length + ((f n).testBit h).toNat := by
      rw [List.range_succ, List.filter_append, List.length_append]
      cases hb : (f n).testBit h <;> simp [hb]
    rw [hrange]
    cases i with
    | zero =>
      simp only [ite_true, hf, true_and]
      cases (f n).testBit h <;> simp
    | succ j =>
      have hj : j < k := by omega
      have hne : j + 1 ≠ 0 := by omega
      simp only [ite_eq_right hne, Nat.add_sub_cancel, ih j hj]
      cases (f n).testBit h
      · simp
      · simp; omega

theorem atLeastBitsF_bit {full h : ℕ} (hf : full.testBit h = true) (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (atLeastBitsF full n f k).testBit h = true ↔
      k ≤ ((List.range n).filter fun t => (f t).testBit h).length := by
  cases k with
  | zero => simp [atLeastBitsF, hf]
  | succ k => exact threshF_get_bit hf f (k + 1) n k (Nat.lt_succ_self k)


/-! # Zero-Array fixed-width kernel structures R8T/M8 and R13T/M13 -/

structure R8T (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α

def R8T.get {α : Type} (r : R8T α) : ℕ → α
  | 0 => r.v0
  | 1 => r.v1
  | 2 => r.v2
  | 3 => r.v3
  | 4 => r.v4
  | 5 => r.v5
  | 6 => r.v6
  | _ => r.v7

def R8T.ofFn {α : Type} (f : ℕ → α) : R8T α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

def R8T.set {α : Type} (r : R8T α) (k : ℕ) (x : α) : R8T α :=
  match k with
  | 0 => ⟨x, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6, r.v7⟩
  | 1 => ⟨r.v0, x, r.v2, r.v3, r.v4, r.v5, r.v6, r.v7⟩
  | 2 => ⟨r.v0, r.v1, x, r.v3, r.v4, r.v5, r.v6, r.v7⟩
  | 3 => ⟨r.v0, r.v1, r.v2, x, r.v4, r.v5, r.v6, r.v7⟩
  | 4 => ⟨r.v0, r.v1, r.v2, r.v3, x, r.v5, r.v6, r.v7⟩
  | 5 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, x, r.v6, r.v7⟩
  | 6 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, x, r.v7⟩
  | 7 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6, x⟩
  | _ => r

def R8T.map {α β : Type} (f : α → β) (r : R8T α) : R8T β :=
  ⟨f r.v0, f r.v1, f r.v2, f r.v3, f r.v4, f r.v5, f r.v6, f r.v7⟩

def R8T.zipWith {α β γ : Type} (f : α → β → γ) (a : R8T α) (b : R8T β) : R8T γ :=
  ⟨f a.v0 b.v0, f a.v1 b.v1, f a.v2 b.v2, f a.v3 b.v3,
   f a.v4 b.v4, f a.v5 b.v5, f a.v6 b.v6, f a.v7 b.v7⟩

def R8T.cons {α : Type} (x : α) (r : R8T α) : R8T α :=
  ⟨x, r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6⟩

theorem R8T.get_ofFn {α : Type} (f : ℕ → α) {i : ℕ} (hi : i < 8) :
    (R8T.ofFn f).get i = f i := by
  interval_cases i <;> rfl

theorem R8T.get_map {α β : Type} (f : α → β) (r : R8T α) (i : ℕ) :
    (r.map f).get i = f (r.get i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => rfl

theorem R8T.get_zipWith {α β γ : Type} (f : α → β → γ) (a : R8T α) (b : R8T β) (i : ℕ) :
    (R8T.zipWith f a b).get i = f (a.get i) (b.get i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => rfl

theorem R8T.get_set {α : Type} (r : R8T α) {k i : ℕ} (hk : k < 8) (hi : i < 8) (x : α) :
    (r.set k x).get i = if i = k then x else r.get i := by
  interval_cases k <;> interval_cases i <;> rfl

theorem R8T.get_cons {α : Type} (x : α) (r : R8T α) {i : ℕ} (hi : i < 8) :
    (r.cons x).get i = if i = 0 then x else r.get (i - 1) := by
  interval_cases i <;> rfl

abbrev R8 := R8T ℕ
abbrev M8 := R8T R8

def R8.zero : R8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def M8.zero : M8 := ⟨R8.zero, R8.zero, R8.zero, R8.zero, R8.zero, R8.zero, R8.zero, R8.zero⟩

def m8get (M : M8) (i j : ℕ) : ℕ := (M.get i).get j

def m8ofFn (f : ℕ → ℕ → ℕ) : M8 := R8T.ofFn fun i => R8T.ofFn (f i)

def m8map (f : ℕ → ℕ) (M : M8) : M8 := M.map (R8T.map f)

def m8zipWith (f : ℕ → ℕ → ℕ) (A B : M8) : M8 := R8T.zipWith (R8T.zipWith f) A B

theorem m8get_zero (i j : ℕ) : m8get M8.zero i j = 0 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _ + 8 => rfl
  | _ + 8 =>
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _ + 8 => rfl

theorem m8get_ofFn (f : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    m8get (m8ofFn f) i j = f i j := by
  unfold m8get m8ofFn; rw [R8T.get_ofFn _ hi, R8T.get_ofFn _ hj]

theorem m8get_map (f : ℕ → ℕ) (M : M8) (i j : ℕ) :
    m8get (m8map f M) i j = f (m8get M i j) := by
  unfold m8get m8map; rw [R8T.get_map, R8T.get_map]

theorem m8get_zipWith (f : ℕ → ℕ → ℕ) (A B : M8) (i j : ℕ) :
    m8get (m8zipWith f A B) i j = f (m8get A i j) (m8get B i j) := by
  unfold m8get m8zipWith; rw [R8T.get_zipWith, R8T.get_zipWith]

structure R13T (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α
  v10 : α
  v11 : α
  v12 : α

def R13T.get {α : Type} (r : R13T α) : ℕ → α
  | 0 => r.v0
  | 1 => r.v1
  | 2 => r.v2
  | 3 => r.v3
  | 4 => r.v4
  | 5 => r.v5
  | 6 => r.v6
  | 7 => r.v7
  | 8 => r.v8
  | 9 => r.v9
  | 10 => r.v10
  | 11 => r.v11
  | _ => r.v12

def R13T.ofFn {α : Type} (f : ℕ → α) : R13T α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12⟩

def R13T.set {α : Type} (r : R13T α) (k : ℕ) (x : α) : R13T α :=
  match k with
  | 0 => ⟨x, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6, r.v7, r.v8, r.v9, r.v10, r.v11, r.v12⟩
  | 1 => ⟨r.v0, x, r.v2, r.v3, r.v4, r.v5, r.v6, r.v7, r.v8, r.v9, r.v10, r.v11, r.v12⟩
  | 2 => ⟨r.v0, r.v1, x, r.v3, r.v4, r.v5, r.v6, r.v7, r.v8, r.v9, r.v10, r.v11, r.v12⟩
  | 3 => ⟨r.v0, r.v1, r.v2, x, r.v4, r.v5, r.v6, r.v7, r.v8, r.v9, r.v10, r.v11, r.v12⟩
  | 4 => ⟨r.v0, r.v1, r.v2, r.v3, x, r.v5, r.v6, r.v7, r.v8, r.v9, r.v10, r.v11, r.v12⟩
  | 5 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, x, r.v6, r.v7, r.v8, r.v9, r.v10, r.v11, r.v12⟩
  | 6 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, x, r.v7, r.v8, r.v9, r.v10, r.v11, r.v12⟩
  | 7 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6, x, r.v8, r.v9, r.v10, r.v11, r.v12⟩
  | 8 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6, r.v7, x, r.v9, r.v10, r.v11, r.v12⟩
  | 9 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6, r.v7, r.v8, x, r.v10, r.v11, r.v12⟩
  | 10 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6, r.v7, r.v8, r.v9, x, r.v11, r.v12⟩
  | 11 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6, r.v7, r.v8, r.v9, r.v10, x, r.v12⟩
  | 12 => ⟨r.v0, r.v1, r.v2, r.v3, r.v4, r.v5, r.v6, r.v7, r.v8, r.v9, r.v10, r.v11, x⟩
  | _ => r

def R13T.map {α β : Type} (f : α → β) (r : R13T α) : R13T β :=
  ⟨f r.v0, f r.v1, f r.v2, f r.v3, f r.v4, f r.v5, f r.v6,
   f r.v7, f r.v8, f r.v9, f r.v10, f r.v11, f r.v12⟩

def R13T.zipWith {α β γ : Type} (f : α → β → γ) (a : R13T α) (b : R13T β) : R13T γ :=
  ⟨f a.v0 b.v0, f a.v1 b.v1, f a.v2 b.v2, f a.v3 b.v3, f a.v4 b.v4, f a.v5 b.v5, f a.v6 b.v6,
   f a.v7 b.v7, f a.v8 b.v8, f a.v9 b.v9, f a.v10 b.v10, f a.v11 b.v11, f a.v12 b.v12⟩

theorem R13T.get_ofFn {α : Type} (f : ℕ → α) {i : ℕ} (hi : i < 13) :
    (R13T.ofFn f).get i = f i := by
  interval_cases i <;> rfl

theorem R13T.get_map {α β : Type} (f : α → β) (r : R13T α) (i : ℕ) :
    (r.map f).get i = f (r.get i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => rfl

theorem R13T.get_zipWith {α β γ : Type} (f : α → β → γ) (a : R13T α) (b : R13T β) (i : ℕ) :
    (R13T.zipWith f a b).get i = f (a.get i) (b.get i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => rfl

theorem R13T.get_set {α : Type} (r : R13T α) {k i : ℕ} (hk : k < 13) (hi : i < 13) (x : α) :
    (r.set k x).get i = if i = k then x else r.get i := by
  interval_cases k <;> interval_cases i <;> rfl

abbrev R13 := R13T ℕ
abbrev M13 := R13T R13

def R13.zero : R13 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def M13.zero : M13 :=
  ⟨R13.zero, R13.zero, R13.zero, R13.zero, R13.zero, R13.zero, R13.zero,
   R13.zero, R13.zero, R13.zero, R13.zero, R13.zero, R13.zero⟩

def m13get (M : M13) (i j : ℕ) : ℕ := (M.get i).get j

def m13ofFn (f : ℕ → ℕ → ℕ) : M13 := R13T.ofFn fun i => R13T.ofFn (f i)

def m13map (f : ℕ → ℕ) (M : M13) : M13 := M.map (R13T.map f)

def m13zipWith (f : ℕ → ℕ → ℕ) (A B : M13) : M13 := R13T.zipWith (R13T.zipWith f) A B

def m13set (M : M13) (r c v : ℕ) : M13 := M.set r ((M.get r).set c v)

theorem m13get_ofFn (f : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < 13) (hj : j < 13) :
    m13get (m13ofFn f) i j = f i j := by
  unfold m13get m13ofFn; rw [R13T.get_ofFn _ hi, R13T.get_ofFn _ hj]

theorem m13get_map (f : ℕ → ℕ) (M : M13) (i j : ℕ) :
    m13get (m13map f M) i j = f (m13get M i j) := by
  unfold m13get m13map; rw [R13T.get_map, R13T.get_map]

theorem m13get_zipWith (f : ℕ → ℕ → ℕ) (A B : M13) (i j : ℕ) :
    m13get (m13zipWith f A B) i j = f (m13get A i j) (m13get B i j) := by
  unfold m13get m13zipWith; rw [R13T.get_zipWith, R13T.get_zipWith]

theorem m13get_set (M : M13) {r c i j : ℕ} (hr : r < 13) (hc : c < 13) (hi : i < 13) (hj : j < 13) (v : ℕ) :
    m13get (m13set M r c v) i j = if i = r ∧ j = c then v else m13get M i j := by
  unfold m13get m13set
  rw [R13T.get_set _ hr hi]
  by_cases hir : i = r
  · subst hir; simp only [ite_true, true_and]; exact R13T.get_set _ hc hj v
  · simp [hir]

/-! # Fast zero-Array CDeck (M8) and GDeck (M13) with Route-bridged narrow -/

structure CDeck where
  width : ℕ
  cells : M8

def CDeck.empty : CDeck := ⟨0, M8.zero⟩

def cdJoin (a b : CDeck) : CDeck :=
  if a.width = 0 then b
  else if b.width = 0 then a
  else
    let m1 := ones a.width
    let w := a.width
    ⟨a.width + b.width, m8zipWith (fun x y =>
      if x = 0 && y = 0 then 0 else fsO (fsL x m1) (fsSL y w)) a.cells b.cells⟩

theorem cdJoin_width (a b : CDeck) : (cdJoin a b).width = a.width + b.width := by
  unfold cdJoin
  by_cases ha : a.width = 0
  · rw [ite_eq_left ha, ha, Nat.zero_add]
  · rw [ite_eq_right ha]
    by_cases hb : b.width = 0
    · rw [ite_eq_left hb, hb, Nat.add_zero]
    · rw [ite_eq_right hb]

theorem cdJoin_left (a b : CDeck) {h : ℕ} (hh : h < a.width) (i j : ℕ) :
    (m8get (cdJoin a b).cells i j).testBit h = (m8get a.cells i j).testBit h := by
  unfold cdJoin
  have ha0 : a.width ≠ 0 := by omega
  rw [ite_eq_right ha0]
  by_cases hb0 : b.width = 0
  · rw [ite_eq_left hb0]
  · rw [ite_eq_right hb0]; dsimp only
    rw [m8get_zipWith]
    by_cases hz : (m8get a.cells i j == 0 && m8get b.cells i j == 0) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hz
      have : (m8get a.cells i j = 0 && m8get b.cells i j = 0) = true := by simp [hz.1, hz.2]
      rw [ite_eq_left this, hz.1]
    · simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hz
      have hne : ¬ ((m8get a.cells i j = 0 && m8get b.cells i j = 0) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]; exact hz
      rw [ite_eq_right hne, natLor_tb, natLand_tb, ones_bit.mpr hh, natShl_tb]
      have hge : ¬ a.width ≤ h := by omega
      simp [hge]

theorem cdJoin_right (a b : CDeck) {h : ℕ} (hh : h < b.width) (i j : ℕ) :
    (m8get (cdJoin a b).cells i j).testBit (a.width + h) = (m8get b.cells i j).testBit h := by
  unfold cdJoin
  by_cases ha0 : a.width = 0
  · rw [ite_eq_left ha0, ha0, Nat.zero_add]
  · have hb0 : b.width ≠ 0 := by omega
    rw [ite_eq_right ha0, ite_eq_right hb0]; dsimp only
    rw [m8get_zipWith]
    by_cases hz : (m8get a.cells i j = 0 && m8get b.cells i j = 0) = true
    · rw [ite_eq_left hz]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      rw [hz.2]; simp
    · rw [ite_eq_right hz, natLor_tb, natLand_tb, natShl_tb]
      have hge : a.width ≤ a.width + h := by omega
      have hnot : ¬ (a.width + h < a.width) := by omega
      have hones : (ones a.width).testBit (a.width + h) = false :=
        Bool.eq_false_iff.mpr fun ht => hnot (ones_bit.mp ht)
      simp [hones, hge]

structure GDeck where
  width : ℕ
  cells : M13

def GDeck.empty : GDeck := ⟨0, M13.zero⟩

def gdJoin (a b : GDeck) : GDeck :=
  if a.width = 0 then b
  else if b.width = 0 then a
  else
    let m1 := ones a.width
    let w := a.width
    ⟨a.width + b.width, m13zipWith (fun x y =>
      if x = 0 && y = 0 then 0 else fsO (fsL x m1) (fsSL y w)) a.cells b.cells⟩

theorem gdJoin_width (a b : GDeck) : (gdJoin a b).width = a.width + b.width := by
  unfold gdJoin
  by_cases ha : a.width = 0
  · rw [ite_eq_left ha, ha, Nat.zero_add]
  · rw [ite_eq_right ha]
    by_cases hb : b.width = 0
    · rw [ite_eq_left hb, hb, Nat.add_zero]
    · rw [ite_eq_right hb]

theorem gdJoin_left (a b : GDeck) {h : ℕ} (hh : h < a.width) (i j : ℕ) :
    (m13get (gdJoin a b).cells i j).testBit h = (m13get a.cells i j).testBit h := by
  unfold gdJoin
  have ha0 : a.width ≠ 0 := by omega
  rw [ite_eq_right ha0]
  by_cases hb0 : b.width = 0
  · rw [ite_eq_left hb0]
  · rw [ite_eq_right hb0]; dsimp only
    rw [m13get_zipWith]
    by_cases hz : (m13get a.cells i j = 0 && m13get b.cells i j = 0) = true
    · rw [ite_eq_left hz]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      rw [hz.1]
    · rw [ite_eq_right hz, natLor_tb, natLand_tb, ones_bit.mpr hh, natShl_tb]
      have hge : ¬ a.width ≤ h := by omega
      simp [hge]

theorem gdJoin_right (a b : GDeck) {h : ℕ} (hh : h < b.width) (i j : ℕ) :
    (m13get (gdJoin a b).cells i j).testBit (a.width + h) = (m13get b.cells i j).testBit h := by
  unfold gdJoin
  by_cases ha0 : a.width = 0
  · rw [ite_eq_left ha0, ha0, Nat.zero_add]
  · have hb0 : b.width ≠ 0 := by omega
    rw [ite_eq_right ha0, ite_eq_right hb0]; dsimp only
    rw [m13get_zipWith]
    by_cases hz : (m13get a.cells i j = 0 && m13get b.cells i j = 0) = true
    · rw [ite_eq_left hz]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      rw [hz.2]; simp
    · rw [ite_eq_right hz, natLor_tb, natLand_tb, natShl_tb]
      have hge : a.width ≤ a.width + h := by omega
      have hnot : ¬ (a.width + h < a.width) := by omega
      have hones : (ones a.width).testBit (a.width + h) = false :=
        Bool.eq_false_iff.mpr fun ht => hnot (ones_bit.mp ht)
      simp [hones, hge]

private def parityF : ℕ → ℕ → ℕ
  | 0, b => b
  | q + 1, b => let p := parityF q b; fsX p (fsSL p (fsSL 1 q))

private theorem parityF_eq (q b : ℕ) : parityF q b = Route.parity q b := by
  induction q generalizing b with
  | zero => rfl
  | succ q ih => simp only [parityF, Route.parity, ih]; rfl

private def slideF (dist stay up x : ℕ) : ℕ :=
  if x = 0 then 0 else fsO (fsL x stay) (fsSR (fsL x up) dist)

private theorem slideF_eq (dist stay up x : ℕ) : slideF dist stay up x = Route.slide dist stay up x := by
  unfold slideF Route.slide
  by_cases hx : x = 0
  · subst hx; simp
  · rw [ite_eq_right hx]; rfl

private def goodStepF (dist stay up : ℕ) : Bool :=
  (fsL up (ones dist) == 0) && (fsL stay (fsSR up dist) == 0)

private theorem goodStepF_eq (dist stay up : ℕ) : goodStepF dist stay up = Route.goodStep dist stay up := rfl

private structure CRouteState where
  live : ℕ
  cells : M8
  gaps : ℕ
  safe : Bool

private def cStep (q full dist : ℕ) (s : CRouteState) : CRouteState :=
  let p := fsL (parityF q s.gaps) full
  let up := fsL s.live p
  let stay := fsX s.live up
  ⟨fsO stay (fsSR up dist), m8map (slideF dist stay up) s.cells,
    fsL s.gaps (fsX full p), s.safe && goodStepF dist stay up⟩

private def cRun (q full live : ℕ) (cells : M8) : ℕ → CRouteState
  | 0 => ⟨live, cells, fsSL (fsX full live) 1, true⟩
  | i + 1 => cStep q full (fsSL 1 i) (cRun q full live cells i)

private def cToState (s : CRouteState) : Route.State :=
  ⟨⟨s.live, m8get s.cells⟩, s.gaps, s.safe⟩

private theorem cStep_bridge (q full dist : ℕ) (s : CRouteState) :
    cToState (cStep q full dist s) = Route.step q full dist (cToState s) := by
  simp only [cToState, cStep, Route.step, parityF_eq, goodStepF_eq]
  congr 1; congr 1
  funext i j
  rw [m8get_map, slideF_eq]; rfl

private theorem cRun_bridge (q full live : ℕ) (cells : M8) (i : ℕ) :
    cToState (cRun q full live cells i) = Route.run q full ⟨live, m8get cells⟩ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cRun, Route.run, cStep_bridge, ih]; rfl

def narrowCols (full width active : ℕ) (cells : M8) : CDeck × Bool :=
  if active = 0 then (CDeck.empty, true)
  else
    let steps := spanWidth 25 width
    let s := cRun steps full active cells steps
    let width' := spanWidth steps s.live
    (⟨width', s.cells⟩, s.safe && (s.live == ones width'))

theorem narrowCols_moves {full width active : ℕ} {cells : M8}
    (hv : (narrowCols full width active cells).2 = true) (hact : active ≠ 0) :
    let out := (narrowCols full width active cells).1
    Moves ⟨active, m8get cells⟩ ⟨ones out.width, m8get out.cells⟩ := by
  unfold narrowCols at hv ⊢
  rw [ite_eq_right hact] at hv ⊢
  dsimp only at hv ⊢
  rw [Bool.and_eq_true, beq_iff_eq] at hv
  let steps := spanWidth 25 width
  have hbr := cRun_bridge steps full active cells steps
  have hsafe : (Route.run steps full ⟨active, m8get cells⟩ steps).safe = true := by
    rw [← hbr]; exact hv.1
  have hm := Route.run_works steps full ⟨active, m8get cells⟩ steps hsafe
  rw [← hbr] at hm
  change Moves ⟨active, m8get cells⟩ ⟨(cRun steps full active cells steps).live, m8get (cRun steps full active cells steps).cells⟩ at hm
  rw [hv.2] at hm
  exact hm

private structure GRouteState where
  live : ℕ
  cells : M13
  gaps : ℕ
  safe : Bool

private def gStep (q full dist : ℕ) (s : GRouteState) : GRouteState :=
  let p := fsL (parityF q s.gaps) full
  let up := fsL s.live p
  let stay := fsX s.live up
  ⟨fsO stay (fsSR up dist), m13map (slideF dist stay up) s.cells,
    fsL s.gaps (fsX full p), s.safe && goodStepF dist stay up⟩

private def gRun (q full live : ℕ) (cells : M13) : ℕ → GRouteState
  | 0 => ⟨live, cells, fsSL (fsX full live) 1, true⟩
  | i + 1 => gStep q full (fsSL 1 i) (gRun q full live cells i)

private def gToState (s : GRouteState) : Route.State :=
  ⟨⟨s.live, m13get s.cells⟩, s.gaps, s.safe⟩

private theorem gStep_bridge (q full dist : ℕ) (s : GRouteState) :
    gToState (gStep q full dist s) = Route.step q full dist (gToState s) := by
  simp only [gToState, gStep, Route.step, parityF_eq, goodStepF_eq]
  congr 1; congr 1
  funext i j
  rw [m13get_map, slideF_eq]; rfl

private theorem gRun_bridge (q full live : ℕ) (cells : M13) (i : ℕ) :
    gToState (gRun q full live cells i) = Route.run q full ⟨live, m13get cells⟩ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [gRun, Route.run, gStep_bridge, ih]; rfl

def narrowGraph (full width active : ℕ) (cells : M13) : GDeck × Bool :=
  if active = 0 then (GDeck.empty, true)
  else
    let steps := spanWidth 25 width
    let s := gRun steps full active cells steps
    let width' := spanWidth steps s.live
    (⟨width', s.cells⟩, s.safe && (s.live == ones width'))

theorem narrowGraph_moves {full width active : ℕ} {cells : M13}
    (hv : (narrowGraph full width active cells).2 = true) (hact : active ≠ 0) :
    let out := (narrowGraph full width active cells).1
    Moves ⟨active, m13get cells⟩ ⟨ones out.width, m13get out.cells⟩ := by
  unfold narrowGraph at hv ⊢
  rw [ite_eq_right hact] at hv ⊢
  dsimp only at hv ⊢
  rw [Bool.and_eq_true, beq_iff_eq] at hv
  let steps := spanWidth 25 width
  have hbr := gRun_bridge steps full active cells steps
  have hsafe : (Route.run steps full ⟨active, m13get cells⟩ steps).safe = true := by
    rw [← hbr]; exact hv.1
  have hm := Route.run_works steps full ⟨active, m13get cells⟩ steps hsafe
  rw [← hbr] at hm
  change Moves ⟨active, m13get cells⟩ ⟨(gRun steps full active cells steps).live, m13get (gRun steps full active cells steps).cells⟩ at hm
  rw [hv.2] at hm
  exact hm

def CarriesCols (G : SimpleGraph V) (m : ℕ) (cells : M8) (h : ℕ) : Prop :=
  ∀ i j : V, i.val < m → m ≤ j.val → j.val < 12 →
    ((m8get cells i.val (j.val - m)).testBit h = true ↔ Cvr G i j)

def PresentCols (G : SimpleGraph V) (m : ℕ) (D : CDeck) : Prop :=
  ∃ h < D.width, CarriesCols G m D.cells h

theorem PresentCols.left {G : SimpleGraph V} {m : ℕ} {a : CDeck}
    (hp : PresentCols G m a) (b : CDeck) : PresentCols G m (cdJoin a b) := by
  obtain ⟨h, hh, hc⟩ := hp
  refine ⟨h, by rw [cdJoin_width]; omega, fun i j hi hj1 hj2 => ?_⟩
  rw [cdJoin_left a b hh]
  exact hc i j hi hj1 hj2

theorem PresentCols.right {G : SimpleGraph V} {m : ℕ} {b : CDeck}
    (hp : PresentCols G m b) (a : CDeck) : PresentCols G m (cdJoin a b) := by
  obtain ⟨h, hh, hc⟩ := hp
  refine ⟨a.width + h, by rw [cdJoin_width]; omega, fun i j hi hj1 hj2 => ?_⟩
  rw [cdJoin_right a b hh]
  exact hc i j hi hj1 hj2

theorem narrowCols_presentCols {G : SimpleGraph V} {m full width active : ℕ} {cells : M8}
    {h : ℕ} (ha : active.testBit h = true) (hc : CarriesCols G m cells h)
    (hv : (narrowCols full width active cells).2 = true) :
    PresentCols G m (narrowCols full width active cells).1 := by
  have hne : active ≠ 0 := fun h0 => by subst h0; simp at ha
  have hm := narrowCols_moves hv hne
  obtain ⟨h', hh', hkeep⟩ := hm.reach h ha
  refine ⟨h', ones_bit.mp hh', fun i j hi hj1 hj2 => ?_⟩
  dsimp only at hkeep; rw [hkeep i.val (j.val - m)]
  exact hc i j hi hj1 hj2

/-! # Fast bottom-up wordsDP on CDeck -/

def cdTakeHead (x : ℕ) (D : CDeck) : CDeck :=
  if D.width = 0 then CDeck.empty
  else
    let full := ones D.width
    let b0 := if x.testBit 0 then full else 0
    let b1 := if x.testBit 1 then full else 0
    let b2 := if x.testBit 2 then full else 0
    let b3 := if x.testBit 3 then full else 0
    let b4 := if x.testBit 4 then full else 0
    let b5 := if x.testBit 5 then full else 0
    let b6 := if x.testBit 6 then full else 0
    let b7 := if x.testBit 7 then full else 0
    ⟨D.width, ⟨D.cells.v0.cons b0, D.cells.v1.cons b1, D.cells.v2.cons b2, D.cells.v3.cons b3,
               D.cells.v4.cons b4, D.cells.v5.cons b5, D.cells.v6.cons b6, D.cells.v7.cons b7⟩⟩

private theorem cdTakeHead_get {x : ℕ} {D : CDeck} (hw : 0 < D.width)
    {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    m8get (cdTakeHead x D).cells i j =
      if j = 0 then (if x.testBit i then ones D.width else 0)
      else m8get D.cells i (j - 1) := by
  have hne : D.width ≠ 0 := by omega
  unfold cdTakeHead
  rw [ite_eq_right hne]
  dsimp only [m8get]
  interval_cases i <;> exact R8T.get_cons _ _ hj

def cdGrowDP : List ℕ → List CDeck → List CDeck
  | [], _ => []
  | x :: xs, p :: ps =>
    let rest := cdGrowDP xs ps
    let tailD := match rest with | [] => CDeck.empty | r :: _ => r
    let cur := cdJoin tailD (cdTakeHead x p)
    cur :: rest
  | _, _ => []

def wordsDPList (cs : List ℕ) : ℕ → List CDeck
  | 0 => cs.map fun _ => ⟨1, M8.zero⟩
  | d + 1 => cdGrowDP cs (wordsDPList cs d)

def wordsDP (cs : List ℕ) (d : ℕ) : CDeck :=
  match wordsDPList cs d with
  | [] => CDeck.empty
  | D :: _ => D

def CoversDP (m d : ℕ) (D : CDeck) (f : ℕ → ℕ) : Prop :=
  ∃ h < D.width, ∀ i < m, ∀ j < d, (m8get D.cells i j).testBit h = (f j).testBit i

private theorem CoversDP.left {m d : ℕ} {a : CDeck} {f : ℕ → ℕ}
    (hc : CoversDP m d a f) (b : CDeck) : CoversDP m d (cdJoin a b) f := by
  obtain ⟨h, hh, hf⟩ := hc
  exact ⟨h, by rw [cdJoin_width]; omega, fun i hi j hj => by rw [cdJoin_left a b hh]; exact hf i hi j hj⟩

private theorem CoversDP.right {m d : ℕ} {b : CDeck} {f : ℕ → ℕ}
    (hc : CoversDP m d b f) (a : CDeck) : CoversDP m d (cdJoin a b) f := by
  obtain ⟨h, hh, hf⟩ := hc
  exact ⟨a.width + h, by rw [cdJoin_width]; omega, fun i hi j hj => by rw [cdJoin_right a b hh]; exact hf i hi j hj⟩

private theorem CoversDP.prepend {m d : ℕ} {a : CDeck} {f : ℕ → ℕ}
    (hm : m ≤ 8) (hd : d + 1 ≤ 8)
    (hc : CoversDP m d a (fun j => f (j + 1))) :
    CoversDP m (d + 1) (cdTakeHead (f 0) a) f := by
  obtain ⟨h, hh, hf⟩ := hc
  have hne : a.width ≠ 0 := by omega
  have hw : (cdTakeHead (f 0) a).width = a.width := by unfold cdTakeHead; rw [ite_eq_right hne]
  refine ⟨h, hw.symm ▸ hh, fun i hi j hj => ?_⟩
  rw [cdTakeHead_get (by omega) (by omega) (by omega)]
  cases j with
  | zero =>
    simp only [ite_true]
    cases hb : (f 0).testBit i
    · simp
    · simp [ones_bit.mpr hh]
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    exact hf i hi j (by omega)

private theorem cdGrowDP_length :
    ∀ (cs : List ℕ) (ps : List CDeck), cs.length = ps.length → (cdGrowDP cs ps).length = cs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ps, h => by
    simp only [cdGrowDP, List.length_cons] at h ⊢
    rw [cdGrowDP_length xs ps (Nat.succ.inj h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem wordsDPList_length (cs : List ℕ) :
    ∀ d, (wordsDPList cs d).length = cs.length
  | 0 => by simp [wordsDPList]
  | d + 1 => cdGrowDP_length cs _ (wordsDPList_length cs d).symm

private theorem cdGrowDP_drop :
    ∀ (cs : List ℕ) (ps : List CDeck) (k : ℕ), cs.length = ps.length →
      (cdGrowDP cs ps).drop k = cdGrowDP (cs.drop k) (ps.drop k)
  | [], [], _, _ => by simp [cdGrowDP]
  | x :: xs, p :: ps, 0, _ => rfl
  | x :: xs, p :: ps, k + 1, h => by
    simp only [cdGrowDP, List.drop_succ_cons]
    exact cdGrowDP_drop xs ps k (Nat.succ.inj h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

private theorem wordsDPList_drop :
    ∀ (d : ℕ) (cs : List ℕ) (k : ℕ),
      (wordsDPList cs d).drop k = wordsDPList (cs.drop k) d
  | 0, cs, k => by simp [wordsDPList, List.map_drop]
  | d + 1, cs, k => by
    simp only [wordsDPList]
    rw [cdGrowDP_drop cs _ k (wordsDPList_length cs d).symm, wordsDPList_drop d cs k]

private theorem cdGrowDP_head_covers (m d : ℕ) (hm : m ≤ 8) (hd : d + 1 ≤ 8) (f : ℕ → ℕ) :
    ∀ (cs : List ℕ) (ps : List CDeck),
      cs.length = ps.length →
      cs.Pairwise (· > ·) →
      f 0 ∈ cs →
      (∀ k (hk : k < cs.length), cs[k] = f 0 →
        match ps.drop k with
        | [] => False
        | p :: _ => CoversDP m d p (fun j => f (j + 1))) →
      match cdGrowDP cs ps with
      | [] => False
      | D :: _ => CoversDP m (d + 1) D f
  | [], [], _, _, hmem, _ => by simp at hmem
  | x :: xs, p :: ps, hlen, hsort, hmem, hprev => by
    dsimp only [cdGrowDP]
    rcases List.mem_cons.mp hmem with hfx | hrest
    · have hp0 : CoversDP m d p (fun j => f (j + 1)) := by
        have h := hprev 0 (Nat.zero_lt_succ _) hfx.symm
        simpa using h
      rw [← hfx]
      exact (CoversDP.prepend hm hd hp0).right _
    · have hlen' : xs.length = ps.length := Nat.succ.inj (by simpa using hlen)
      have hsort' : xs.Pairwise (· > ·) := (List.pairwise_cons.mp hsort).2
      have hprev' : ∀ k (hk : k < xs.length), xs[k] = f 0 →
          match ps.drop k with
          | [] => False
          | q :: _ => CoversDP m d q (fun j => f (j + 1)) := by
        intro k hk heq
        have h := hprev (k + 1) (Nat.succ_lt_succ hk) heq
        simpa using h
      have ih := cdGrowDP_head_covers m d hm hd f xs ps hlen' hsort' hrest hprev'
      cases hgr : cdGrowDP xs ps with
      | nil => rw [hgr] at ih; exact ih.elim
      | cons r rs =>
        rw [hgr] at ih
        exact ih.left _
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

private theorem wordsDPList_head_covers (m : ℕ) (hm : m ≤ 8) :
    ∀ (d : ℕ), d ≤ 8 → ∀ (cs : List ℕ) (f : ℕ → ℕ),
      cs.Pairwise (· > ·) →
      (∀ j < d, f j ∈ cs) →
      (∀ i j, i < j → j < d → f j ≤ f i) →
      (cs ≠ []) →
      match wordsDPList cs d with
      | [] => False
      | D :: _ => CoversDP m d D f
  | 0, _, cs, f, _, _, _, hne => by
    cases cs with
    | nil => exact (hne rfl).elim
    | cons x xs =>
      simp only [wordsDPList, List.map_cons]
      exact ⟨0, Nat.zero_lt_one, fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | d + 1, hd, cs, f, hsort, hmem, hord, _ => by
    simp only [wordsDPList]
    apply cdGrowDP_head_covers m d hm hd f cs (wordsDPList cs d)
      (wordsDPList_length cs d).symm hsort (hmem 0 (Nat.zero_lt_succ d))
    intro k hk heq
    rw [wordsDPList_drop d cs k]
    have hcs_drop_ne : cs.drop k ≠ [] := by
      intro he; have := congrArg List.length he; simp at this; omega
    have hsort_drop : (cs.drop k).Pairwise (· > ·) := hsort.drop
    have hmem_drop : ∀ j < d, f (j + 1) ∈ cs.drop k := by
      intro j hj
      have hmemj : f (j + 1) ∈ cs := hmem (j + 1) (Nat.succ_lt_succ hj)
      obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hmemj
      have hle : k ≤ idx := by
        by_contra hlt
        have hlt' : idx < k := Nat.lt_of_not_ge hlt
        have hgt : cs[idx] > cs[k] := List.pairwise_iff_getElem.mp hsort idx k hidx hk hlt'
        have hord0 := hord 0 (j + 1) (Nat.zero_lt_succ j) (Nat.succ_lt_succ hj)
        rw [hval, heq] at hgt
        omega
      rw [List.mem_iff_getElem]
      refine ⟨idx - k, by simp; omega, ?_⟩
      simp [Nat.add_sub_cancel' hle, hval]
    exact wordsDPList_head_covers m hm d (by omega) (cs.drop k) (fun j => f (j + 1))
      hsort_drop hmem_drop (fun i j hij hj => hord (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)) hcs_drop_ne

theorem wordsDP_covers {m d : ℕ} {cs : List ℕ} {f : ℕ → ℕ}
    (hm : m ≤ 8) (hd : d ≤ 8)
    (hsort : cs.Pairwise (· > ·))
    (hmem : ∀ j < d, f j ∈ cs)
    (hord : ∀ i j, i < j → j < d → f j ≤ f i)
    (hne : cs ≠ []) :
    CoversDP m d (wordsDP cs d) f := by
  unfold wordsDP
  have h := wordsDPList_head_covers m hm d hd cs f hsort hmem hord hne
  cases hw : wordsDPList cs d with
  | nil => rw [hw] at h; exact h.elim
  | cons D Ds => rw [hw] at h; exact h

def cdPrependCol (c : ℕ) (D : CDeck) : CDeck := cdTakeHead c D

theorem CoversDP.prependCol {m d c : ℕ} {D : CDeck} {f : ℕ → ℕ}
    (hm : m ≤ 8) (hd : d ≤ 8) (h0 : f 0 = c) (hdpos : 0 < d)
    (hc : CoversDP m (d - 1) D (fun j => f (j + 1))) :
    CoversDP m d (cdPrependCol c D) f := by
  have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hdpos
  rw [← hd_eq, ← h0]
  exact CoversDP.prepend hm (by omega) hc

/-! # Automorphism validation and incremental Aut(A) column bounds -/

def permValid (m : ℕ) (p : List ℕ) : Bool :=
  (p.length == m) && (List.range m).all fun i => p.contains i

def autValid (m a : ℕ) (p : List ℕ) : Bool :=
  permValid m p && (List.range m).all fun i =>
    (List.range m).all fun j => aCell a (p.getD i 0) (p.getD j 0) == aCell a i j

def permBits (p : List ℕ) (m c : ℕ) : ℕ :=
  (List.range m).foldl (fun acc i => if c.testBit (p.getD i 0) then fsO acc (fsSL 1 i) else acc) 0

private theorem foldl_permBits_tb (p : List ℕ) (c : ℕ) :
    ∀ (l : List ℕ) (acc k : ℕ),
      (l.foldl (fun a i => if c.testBit (p.getD i 0) then fsO a (fsSL 1 i) else a) acc).testBit k =
        (acc.testBit k || (l.contains k && c.testBit (p.getD k 0)))
  | [], acc, k => by simp
  | x :: xs, acc, k => by
    simp only [List.foldl_cons, List.contains_cons]
    rw [foldl_permBits_tb p c xs]
    by_cases hkx : k = x
    · subst hkx
      simp only [beq_self_eq_true, Bool.true_or]
      cases c.testBit (p.getD k 0)
      · simp
      · simp only [ite_true]
        rw [natLor_tb, one_shl_tb]
        simp
    · have hne : (k == x) = false := beq_eq_false_iff_ne.mpr hkx
      simp only [hne, Bool.false_or]
      cases c.testBit (p.getD x 0)
      · simp
      · simp only [ite_true]
        rw [natLor_tb, one_shl_tb]
        simp [hkx]

theorem permBits_testBit (p : List ℕ) (m c k : ℕ) :
    (permBits p m c).testBit k = (decide (k < m) && c.testBit (p.getD k 0)) := by
  rw [permBits, foldl_permBits_tb]
  simp only [Nat.zero_testBit, Bool.false_or]
  have hmem : (List.range m).contains k = decide (k < m) := by
    by_cases hk : k < m <;> simp [hk]
  rw [hmem]

theorem permBits_lt (p : List ℕ) (m c : ℕ) : permBits p m c < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [permBits_testBit]
  simp [not_lt_of_ge hk]

theorem permValid_equiv {m : ℕ} {p : List ℕ} (hp : permValid m p = true) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, (σ i).val = p.getD i.val 0 := by
  rw [permValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
  have hsurj : ∀ y : Fin m, ∃ x : Fin m, p.getD x.val 0 = y.val := by
    intro y
    have hmem : y.val ∈ p := List.contains_iff_mem.mp (hp.2 y.val (List.mem_range.mpr y.isLt))
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨i, hp.1 ▸ hi⟩, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]
  have hlt : ∀ x : Fin m, p.getD x.val 0 < m := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x0, hx0⟩ := hnot
    let S : Finset (Fin m) := univ.erase x0
    have hsub : (univ : Finset (Fin m)).image (fun y => y.val) ⊆ S.image (fun x => p.getD x.val 0) := by
      intro v hv
      obtain ⟨y, _, rfl⟩ := mem_image.mp hv
      obtain ⟨x, hx⟩ := hsurj y
      have hne : x ≠ x0 := fun heq => by subst heq; omega
      exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hne, mem_univ _⟩, hx⟩
    have hc1 : ((univ : Finset (Fin m)).image (fun y => y.val)).card = m := by
      rw [card_image_of_injective _ (fun _ _ h => Fin.ext h), card_univ, Fintype.card_fin]
    have hc2 : (S.image (fun x => p.getD x.val 0)).card ≤ S.card := card_image_le
    have hc3 : S.card = m - 1 := by simp [S, card_erase_of_mem (mem_univ x0)]
    have hpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by have := x0.isLt; omega
    have hle := card_le_card hsub
    omega
  let f : Fin m → Fin m := fun x => ⟨p.getD x.val 0, hlt x⟩
  have hf_surj : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, Fin.ext hx⟩
  have hf_bij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun i => rfl⟩

private def extendPermV {m : ℕ} (hm : m ≤ 12) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin (12 - m))) :
    Equiv.Perm V :=
  let f : V → V := fun x =>
    if hx : x.val < m then ⟨(σ ⟨x.val, hx⟩).val, (σ ⟨x.val, hx⟩).isLt.trans_le (by omega)⟩
    else if hx2 : x.val < 12 then ⟨m + (τ ⟨x.val - m, by omega⟩).val, by have := (τ ⟨x.val - m, by omega⟩).isLt; omega⟩
    else 12
  let g : V → V := fun x =>
    if hx : x.val < m then ⟨(σ.symm ⟨x.val, hx⟩).val, (σ.symm ⟨x.val, hx⟩).isLt.trans_le (by omega)⟩
    else if hx2 : x.val < 12 then ⟨m + (τ.symm ⟨x.val - m, by omega⟩).val, by have := (τ.symm ⟨x.val - m, by omega⟩).isLt; omega⟩
    else 12
  ⟨f, g, by
    intro x
    dsimp only [f, g]
    by_cases hx : x.val < m
    · have h1 := (σ ⟨x.val, hx⟩).isLt
      simp [hx, h1]
    · by_cases hx2 : x.val < 12
      · have h1 := (τ ⟨x.val - m, by omega⟩).isLt
        have hge : ¬ m + (τ ⟨x.val - m, by omega⟩).val < m := by omega
        have hlt12 : m + (τ ⟨x.val - m, by omega⟩).val < 12 := by omega
        simp only [dite_eq_right hx, dite_eq_left hx2, dite_eq_right hge, dite_eq_left hlt12,
          Nat.add_sub_cancel_left]
        apply Fin.ext
        simp [Nat.add_sub_of_le (le_of_not_gt hx)]
      · have hx12 : x = 12 := Fin.ext (by omega)
        subst hx12
        simp [show ¬ (12 : ℕ) < m by omega]
  , by
    intro x
    dsimp only [f, g]
    by_cases hx : x.val < m
    · have h1 := (σ.symm ⟨x.val, hx⟩).isLt
      simp [hx, h1]
    · by_cases hx2 : x.val < 12
      · have h1 := (τ.symm ⟨x.val - m, by omega⟩).isLt
        have hge : ¬ m + (τ.symm ⟨x.val - m, by omega⟩).val < m := by omega
        have hlt12 : m + (τ.symm ⟨x.val - m, by omega⟩).val < 12 := by omega
        simp only [dite_eq_right hx, dite_eq_left hx2, dite_eq_right hge, dite_eq_left hlt12,
          Nat.add_sub_cancel_left]
        apply Fin.ext
        simp [Nat.add_sub_of_le (le_of_not_gt hx)]
      · have hx12 : x = 12 := Fin.ext (by omega)
        subst hx12
        simp [show ¬ (12 : ℕ) < m by omega]⟩

private theorem extendPermV_root {m : ℕ} (hm : m ≤ 12) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin (12 - m))) : extendPermV hm σ τ 12 = 12 := by
  simp [extendPermV, show ¬ (12 : ℕ) < m by omega]

private theorem extendPermV_cut {m : ℕ} (hm : m ≤ 12) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin (12 - m))) (x : V) :
    (extendPermV hm σ τ x).val < m ↔ x.val < m := by
  simp only [extendPermV, Equiv.coe_fn_mk]
  by_cases hx : x.val < m
  · simp [hx, (σ ⟨x.val, hx⟩).isLt]
  · by_cases hx2 : x.val < 12
    · rw [dite_eq_right hx, dite_eq_left hx2]
      dsimp only
      constructor <;> intro h <;> omega
    · rw [dite_eq_right hx, dite_eq_right hx2]
      constructor <;> intro h <;> omega

private theorem extendPermV_lt {m : ℕ} (hm : m ≤ 12) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin (12 - m))) {x : V} (hx : x.val < m) :
    (extendPermV hm σ τ x).val = (σ ⟨x.val, hx⟩).val := by
  simp only [extendPermV, Equiv.coe_fn_mk]
  rw [dite_eq_left hx]

private theorem extendPermV_mid {m : ℕ} (hm : m ≤ 12) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin (12 - m))) {x : V} (hx1 : m ≤ x.val) (hx2 : x.val < 12) :
    (extendPermV hm σ τ x).val = m + (τ ⟨x.val - m, by omega⟩).val := by
  have hnot : ¬ x.val < m := by omega
  simp only [extendPermV, Equiv.coe_fn_mk]
  rw [dite_eq_right hnot, dite_eq_left hx2]

theorem aut_perm_lex_ge {G : SimpleGraph V} {m a : ℕ} {p : List ℕ}
    (hm : m ≤ 8) (hn : Normal G m) (ha : KnownA G m a)
    (hp : autValid m a p = true) (τ : Equiv.Perm (Fin (12 - m)))
    (f : ℕ → ℕ)
    (hf : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩)
    (hflt : ∀ j < 12 - m, f j < 2 ^ m) :
    ∀ t (ht : t < 12 - m),
      (∀ s (hs : s < t), f s = permBits p m (f (τ ⟨s, hs.trans ht⟩).val)) →
      permBits p m (f (τ ⟨t, ht⟩).val) ≤ f t := by
  rw [autValid, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨σ, hσ⟩ := permValid_equiv hp.1
  have haut : ∀ (x y : V) (hx : x.val < m) (hy : y.val < m),
      Cvr G ⟨(σ ⟨x.val, hx⟩).val, (σ ⟨x.val, hx⟩).isLt.trans_le (by omega)⟩
            ⟨(σ ⟨y.val, hy⟩).val, (σ ⟨y.val, hy⟩).isLt.trans_le (by omega)⟩ ↔ Cvr G x y := by
    intro x y hx hy
    have hcell := List.all_eq_true.mp (hp.2 x.val (List.mem_range.mpr hx)) y.val (List.mem_range.mpr hy)
    rw [beq_iff_eq] at hcell
    rw [← hσ ⟨x.val, hx⟩, ← hσ ⟨y.val, hy⟩] at hcell
    rw [← ha.aCell_iff (σ ⟨x.val, hx⟩).isLt (σ ⟨y.val, hy⟩).isLt, hcell, ha.aCell_iff hx hy]
  intro t ht hprev
  by_contra hlt
  have hlt' : f t < permBits p m (f (τ ⟨t, ht⟩).val) := Nat.lt_of_not_ge hlt
  obtain ⟨k, hkm, hk0, hk1, hhigh⟩ := firstIncreaseF (hflt t ht) (permBits_lt p m _) hlt'
  let e := extendPermV (by omega : m ≤ 12) σ τ
  let xi : V := ⟨k, by omega⟩
  let xj : V := ⟨m + t, by omega⟩
  have hxi_lt : xi < xj := by change k < m + t; omega
  have hnot : ¬ Cvr G xi xj := fun hc => by
    have htb := (hf k hkm t ht).mpr hc
    rw [hk0] at htb; exact Bool.false_ne_true htb
  have hyes : Cvr G (e xi) (e xj) := by
    have he1 : (e xi).val = (σ ⟨k, hkm⟩).val := extendPermV_lt _ σ τ hkm
    have he2 : (e xj).val = m + (τ ⟨t, ht⟩).val := by
      have := extendPermV_mid (by omega : m ≤ 12) σ τ (x := xj) (by change m ≤ m + t; omega) (by change m + t < 12; omega)
      simpa [xj] using this
    rw [permBits_testBit, decide_eq_true hkm, Bool.true_and, ← hσ ⟨k, hkm⟩] at hk1
    have hcv := (hf (σ ⟨k, hkm⟩).val (σ ⟨k, hkm⟩).isLt (τ ⟨t, ht⟩).val (τ ⟨t, ht⟩).isLt).mp hk1
    convert hcv using 1 <;> exact Fin.ext (by omega)
  obtain ⟨a', b', hab, hwt, hGab, hnotE⟩ :=
    hn.order e (extendPermV_root _ σ τ) (extendPermV_cut _ σ τ) xi xj hxi_lt hnot hyes
  have hwt_ij : wt m xi.val xj.val = 400 - ((m + t) * 13 + (12 - k)) := by
    unfold wt
    have h1 : ¬ xj.val < m := by change ¬ m + t < m; omega
    have h2 : xi.val < m := hkm
    simp [h1, h2, xi, xj]
  by_cases hbA : b'.val < m
  · have haA : a'.val < m := (show a'.val < b'.val from hab).trans hbA
    have heA : (e a').val = (σ ⟨a'.val, haA⟩).val := extendPermV_lt _ σ τ haA
    have heB : (e b').val = (σ ⟨b'.val, hbA⟩).val := extendPermV_lt _ σ τ hbA
    have hcv := (haut a' b' haA hbA).mpr hGab
    apply hnotE
    convert hcv using 1 <;> exact Fin.ext (by omega)
  · by_cases haA : a'.val < m
    · by_cases hb12 : b'.val < 12
      · have hwt_ab : wt m a'.val b'.val = 400 - (b'.val * 13 + (12 - a'.val)) := by
          unfold wt; simp [hbA, haA]
        rw [hwt_ij, hwt_ab] at hwt
        have hbs : b'.val ≤ m + t := by omega
        let s := b'.val - m
        have hs_lt : s < 12 - m := by omega
        have hbm : m + s = b'.val := by omega
        have heA : (e a').val = (σ ⟨a'.val, haA⟩).val := extendPermV_lt _ σ τ haA
        have heB : (e b').val = m + (τ ⟨s, hs_lt⟩).val := extendPermV_mid _ σ τ (by omega) hb12
        have hold : (f s).testBit a'.val = true := by
          apply (hf a'.val haA s hs_lt).mpr
          convert hGab using 1; exact Fin.ext hbm
        have hnew : (permBits p m (f (τ ⟨s, hs_lt⟩).val)).testBit a'.val = false := by
          rw [permBits_testBit, decide_eq_true haA, Bool.true_and, ← hσ ⟨a'.val, haA⟩]
          apply Bool.eq_false_iff.mpr
          intro htb
          apply hnotE
          have hcv := (hf (σ ⟨a'.val, haA⟩).val (σ ⟨a'.val, haA⟩).isLt (τ ⟨s, hs_lt⟩).val (τ ⟨s, hs_lt⟩).isLt).mp htb
          convert hcv using 1 <;> exact Fin.ext (by omega)
        rcases lt_or_eq_of_le hbs with hltB | heqB
        · have hs_t : s < t := by omega
          rw [hprev s hs_t] at hold
          rw [hold] at hnew; exact Bool.false_ne_true hnew.symm
        · have hs_eq : s = t := by omega
          have hk_lt_a : k < a'.val := by
            by_cases hka : k = a'.val
            · exfalso; subst hs_eq
              rw [← hka] at hold; rw [hk0] at hold; exact Bool.false_ne_true hold
            · omega
          subst hs_eq
          have heqbit := hhigh a'.val hk_lt_a
          rw [hold, hnew] at heqbit; exact Bool.false_ne_true heqbit.symm
      · have hb_eq : b' = 12 := Fin.ext (by omega)
        subst hb_eq
        have : Cvr G 12 a' := cvr_comm.mp hGab
        have := (hn.root a').mp this
        omega
    · have hwt_ab : wt m a'.val b'.val = 200 - (a'.val * 13 + b'.val) := by
        unfold wt; simp [hbA, haA]
      rw [hwt_ij, hwt_ab] at hwt
      have : a'.val < 13 := a'.isLt
      have : b'.val < 13 := b'.isLt
      omega

theorem aut_col_le {G : SimpleGraph V} {m a : ℕ} {p : List ℕ}
    (hm : m ≤ 8) (hn : Normal G m) (ha : KnownA G m a) (hp : autValid m a p = true)
    (f : ℕ → ℕ)
    (hf : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩)
    (hflt : ∀ j < 12 - m, f j < 2 ^ m) :
    ∀ j < 12 - m, permBits p m (f j) ≤ f 0 := by
  intro j hj
  let τ : Equiv.Perm (Fin (12 - m)) := Equiv.swap ⟨0, by omega⟩ ⟨j, hj⟩
  have h0 := aut_perm_lex_ge hm hn ha hp τ f hf hflt 0 (by omega) (fun _ hs => (Nat.not_lt_zero _ hs).elim)
  simpa [τ] using h0

theorem stab_col_le {G : SimpleGraph V} {m a : ℕ} {p : List ℕ}
    (hm : m ≤ 8) (hn : Normal G m) (ha : KnownA G m a) (hp : autValid m a p = true)
    (f : ℕ → ℕ)
    (hf : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩)
    (hflt : ∀ j < 12 - m, f j < 2 ^ m)
    (hstab : permBits p m (f 0) = f 0) :
    ∀ j, 1 ≤ j → j < 12 - m → permBits p m (f j) ≤ f 1 := by
  intro j hj1 hj
  let τ : Equiv.Perm (Fin (12 - m)) := Equiv.swap ⟨1, by omega⟩ ⟨j, hj⟩
  have h1 := aut_perm_lex_ge hm hn ha hp τ f hf hflt 1 (by omega) (by
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    have hne01 : (⟨0, by omega⟩ : Fin (12 - m)) ≠ ⟨1, by omega⟩ := fun e => by
      have := congrArg Fin.val e; dsimp at this; omega
    have hne0j : (⟨0, by omega⟩ : Fin (12 - m)) ≠ ⟨j, hj⟩ := fun e => by
      have := congrArg Fin.val e; dsimp at this; omega
    simp only [τ, Equiv.swap_apply_of_ne_of_ne hne01 hne0j]
    exact hstab.symm)
  simpa [τ] using h1

theorem pair_not_allA {G : SimpleGraph V} {m : ℕ} (hm : m ≤ 8) (hg : Good G) (hn : Normal G m)
    (f : ℕ → ℕ)
    (hf : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩)
    {t1 t2 : ℕ} (ht1 : t1 < 12 - m) (ht2 : t2 < 12 - m) :
    fsO (f t1) (f t2) ≠ (fsSL 1 m) - 1 := by
  intro heq
  obtain ⟨z, hz12, hzt1, hzt2⟩ := hg.1 12 ⟨m + t1, by omega⟩ ⟨m + t2, by omega⟩
  have hzm : z.val < m := lt_of_not_ge fun hge => hz12 ((hn.root z).mpr hge)
  have hbit : (fsO (f t1) (f t2)).testBit z.val = true := by
    rw [heq]
    exact ones_bit.mpr hzm
  rw [natLor_bit] at hbit
  rcases hbit with h1 | h2
  · exact hzt1 (cvr_comm.mp ((hf z.val hzm t1 ht1).mp h1))
  · exact hzt2 (cvr_comm.mp ((hf z.val hzm t2 ht2).mp h2))

theorem degA_bound {G : SimpleGraph V} {m a : ℕ} (hm : m ≤ 8) (hn : Normal G m) (ha : KnownA G m a)
    (f : ℕ → ℕ)
    (hf : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
      (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩)
    {i : ℕ} (hi : i < m) :
    aDegree m a i + ((List.range (12 - m)).filter fun t => (f t).testBit i).length ≤ 12 - m := by
  let x : V := ⟨i, by omega⟩
  let SA : Finset V := (neighbors G x).filter fun y => y.val < m
  let SB : Finset V := (neighbors G x).filter fun y => m ≤ y.val ∧ y.val < 12
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have h1 := (mem_filter.mp hvA).2
    have h2 := (mem_filter.mp hvB).2.1
    omega
  have hsub : SA ∪ SB ⊆ neighbors G x := by
    intro v hv
    rcases mem_union.mp hv with hvA | hvB
    · exact (mem_filter.mp hvA).1
    · exact (mem_filter.mp hvB).1
  have hcA : aDegree m a i = SA.card := by
    unfold aDegree
    refine Finset.card_bij (fun y _ => (⟨y.val, y.isLt.trans_le (by omega)⟩ : V)) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hne, hcell⟩ := (mem_filter.mp hy).2
      let yV : V := ⟨y.val, y.isLt.trans_le (by omega)⟩
      have hcv : Cvr G x yV := (ha.aCell_iff (x := x) (y := yV) hi y.isLt).mp hcell
      exact mem_filter.mpr ⟨mem_neighbors.mpr (hcv.resolve_left (fun e => hne (congrArg Fin.val e))), y.isLt⟩
    · intro y1 _ y2 _ heq
      exact Fin.ext (congrArg (fun z : V => z.val) heq)
    · intro v hv
      obtain ⟨hvn, hvm⟩ := mem_filter.mp hv
      have hadj : G.Adj x v := mem_neighbors.mp hvn
      refine ⟨⟨v.val, hvm⟩, mem_filter.mpr ⟨mem_univ _, fun heq => hadj.ne (Fin.ext heq), ?_⟩, Fin.ext rfl⟩
      exact (ha.aCell_iff (x := x) (y := v) hi hvm).mpr (Or.inr hadj)
  have hnd : ((List.range (12 - m)).filter fun t => (f t).testBit i).Nodup :=
    List.nodup_range.filter _
  have hcB : ((List.range (12 - m)).filter fun t => (f t).testBit i).length = SB.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun t _ => if h : m + t < 13 then (⟨m + t, h⟩ : V) else 12) ?_ ?_ ?_
    · intro t ht
      obtain ⟨htr, htb⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht)
      have htlt : t < 12 - m := List.mem_range.mp htr
      have hmt : m + t < 13 := by omega
      rw [dite_eq_left hmt]
      have hcv := (hf i hi t htlt).mp htb
      have hadj : G.Adj x ⟨m + t, hmt⟩ :=
        hcv.resolve_left (fun e => by have := congrArg Fin.val e; dsimp [x] at this; omega)
      exact mem_filter.mpr ⟨mem_neighbors.mpr hadj, by change m ≤ m + t; omega, by change m + t < 12; omega⟩
    · intro t1 ht1 t2 ht2 heq
      have h1 : t1 < 12 - m := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ht1)).1
      have h2 : t2 < 12 - m := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ht2)).1
      rw [dite_eq_left (show m + t1 < 13 by omega), dite_eq_left (show m + t2 < 13 by omega)] at heq
      have hv := congrArg (fun z : V => z.val) heq
      dsimp at hv; omega
    · intro v hv
      obtain ⟨hvn, hvm, hv12⟩ := mem_filter.mp hv
      have hadj : G.Adj x v := mem_neighbors.mp hvn
      have htlt : v.val - m < 12 - m := by omega
      have htb : (f (v.val - m)).testBit i = true := by
        apply (hf i hi (v.val - m) htlt).mpr
        have hv_eq : (⟨m + (v.val - m), by omega⟩ : V) = v := Fin.ext (by change m + (v.val - m) = v.val; omega)
        rw [hv_eq]
        exact Or.inr hadj
      refine ⟨v.val - m, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr htlt, htb⟩), ?_⟩
      rw [dite_eq_left (show m + (v.val - m) < 13 by omega)]
      exact Fin.ext (by change m + (v.val - m) = v.val; omega)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, ← hcA, ← hcB] at hle
  exact hle.trans (hn.cap x)


/-! # Fast zero-Array front filters on CDeck (M8) -/


def pop8F (m c : ℕ) : ℕ :=
  (if 0 < m && c.testBit 0 then 1 else 0) +
  (if 1 < m && c.testBit 1 then 1 else 0) +
  (if 2 < m && c.testBit 2 then 1 else 0) +
  (if 3 < m && c.testBit 3 then 1 else 0) +
  (if 4 < m && c.testBit 4 then 1 else 0) +
  (if 5 < m && c.testBit 5 then 1 else 0) +
  (if 6 < m && c.testBit 6 then 1 else 0) +
  (if 7 < m && c.testBit 7 then 1 else 0)

private theorem sum_fin_eq_8 (f : ℕ → ℕ) {m : ℕ} (hm : m ≤ 8) :
    (∑ i : Fin m, f i.val) =
      (if 0 < m then f 0 else 0) + (if 1 < m then f 1 else 0) +
      (if 2 < m then f 2 else 0) + (if 3 < m then f 3 else 0) +
      (if 4 < m then f 4 else 0) + (if 5 < m then f 5 else 0) +
      (if 6 < m then f 6 else 0) + (if 7 < m then f 7 else 0) := by
  interval_cases m <;> simp [Fin.sum_univ_succ] <;> omega

theorem pop8F_eq {m c : ℕ} (hm : m ≤ 8) : pop8F m c = maskCard m c := by
  have hsum : maskCard m c = ∑ i : Fin m, (if c.testBit i.val = true then 1 else 0) := by
    rw [maskCard, bitSet, Finset.card_filter]
  rw [hsum, sum_fin_eq_8 (fun k => if c.testBit k = true then 1 else 0) hm, pop8F]
  have h (k : ℕ) : (if (decide (k < m) && c.testBit k) = true then (1 : ℕ) else 0) =
      (if k < m then if c.testBit k = true then 1 else 0 else 0) := by
    by_cases hk : k < m <;> simp [hk]
  simp only [h]

def aDegF (m a i : ℕ) : ℕ :=
  (if 0 < m && i != 0 && aCell a i 0 then 1 else 0) +
  (if 1 < m && i != 1 && aCell a i 1 then 1 else 0) +
  (if 2 < m && i != 2 && aCell a i 2 then 1 else 0) +
  (if 3 < m && i != 3 && aCell a i 3 then 1 else 0) +
  (if 4 < m && i != 4 && aCell a i 4 then 1 else 0) +
  (if 5 < m && i != 5 && aCell a i 5 then 1 else 0) +
  (if 6 < m && i != 6 && aCell a i 6 then 1 else 0) +
  (if 7 < m && i != 7 && aCell a i 7 then 1 else 0)

theorem aDegF_eq {m a i : ℕ} (hm : m ≤ 8) : aDegF m a i = aDegree m a i := by
  have hsum : aDegree m a i = ∑ x : Fin m, (if i ≠ x.val ∧ aCell a i x.val = true then 1 else 0) := by
    rw [aDegree, Finset.card_filter]
  rw [hsum, sum_fin_eq_8 (fun k => if i ≠ k ∧ aCell a i k = true then 1 else 0) hm, aDegF]
  have h (k : ℕ) : (if ((decide (k < m) && i != k) && aCell a i k) = true then (1 : ℕ) else 0) =
      (if k < m then if i ≠ k ∧ aCell a i k = true then 1 else 0 else 0) := by
    by_cases hk : k < m <;> by_cases hik : i = k <;> simp [hk, hik]
  simp only [h]

def fastDegA (full m a : ℕ) (cells : M8) : ℕ :=
  let b := 12 - m
  allB full (fun i =>
    let cap := b - aDegF m a i
    if b ≤ cap then full
    else fsX full (atLeastBitsF full b (fun t => m8get cells i t) (cap + 1))) m

private theorem foldl_colBits_tb (h : ℕ) (cells : M8) (t : ℕ) :
    ∀ (l : List ℕ) (acc u : ℕ),
      (l.foldl (fun a v => if (m8get cells v t).testBit h then fsO a (fsSL 1 v) else a) acc).testBit u =
        (acc.testBit u || (l.contains u && (m8get cells u t).testBit h))
  | [], acc, u => by simp
  | x :: xs, acc, u => by
    simp only [List.foldl_cons, List.contains_cons]
    rw [foldl_colBits_tb h cells t xs]
    by_cases hux : u = x
    · subst hux
      simp only [beq_self_eq_true, Bool.true_or]
      cases (m8get cells u t).testBit h
      · simp
      · simp only [ite_true]; rw [natLor_tb, one_shl_tb]; simp
    · have hne : (u == x) = false := beq_eq_false_iff_ne.mpr hux
      simp only [hne, Bool.false_or]
      cases (m8get cells x t).testBit h
      · simp
      · simp only [ite_true]; rw [natLor_tb, one_shl_tb]; simp [hux]

theorem fastDegA_bit {G : SimpleGraph V} {m a full h : ℕ} {cells : M8}
    (hf : full.testBit h = true) (hm : m ≤ 8) (hn : Normal G m) (ha : KnownA G m a)
    (hc : CarriesCols G m cells h) :
    (fastDegA full m a cells).testBit h = true := by
  unfold fastDegA
  rw [allB_bit hf]
  intro i hi
  rw [aDegF_eq hm]
  by_cases hcap : 12 - m ≤ 12 - m - aDegree m a i
  · rw [ite_eq_left hcap]; exact hf
  · rw [ite_eq_right hcap, natNeg_bit hf]
    intro hge
    rw [atLeastBitsF_bit hf] at hge
    let f : ℕ → ℕ := fun t =>
      (List.range m).foldl (fun acc u =>
        if (m8get cells u t).testBit h then fsO acc (fsSL 1 u) else acc) 0
    have hftb (u t : ℕ) (hu : u < m) : (f t).testBit u = (m8get cells u t).testBit h := by
      dsimp only [f]
      rw [foldl_colBits_tb, List.contains_iff_mem.mpr (List.mem_range.mpr hu)]
      simp
    have hfc : ∀ (u : ℕ) (hu : u < m) (j : ℕ) (hj : j < 12 - m),
        (f j).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + j, by omega⟩ := by
      intro u hu j hj
      rw [hftb u j hu]
      have h1 := hc ⟨u, by omega⟩ ⟨m + j, by omega⟩ hu (by change m ≤ m + j; omega) (by change m + j < 12; omega)
      simpa only [Nat.add_sub_cancel_left] using h1
    have hbd := degA_bound hm hn ha f hfc hi
    have hflt : ((List.range (12 - m)).filter fun t => (f t).testBit i) =
        ((List.range (12 - m)).filter fun t => (m8get cells i t).testBit h) := by
      congr 1; funext t; exact hftb i t hi
    rw [hflt] at hbd
    omega

def noPairCoverA (full m : ℕ) (cells : M8) : ℕ :=
  let b := 12 - m
  allB full (fun t2 =>
    allB full (fun t1 =>
      fsX full (allB full (fun i =>
        fsO (m8get cells i t1) (m8get cells i t2)) m)) t2) b

theorem noPairCoverA_bit {G : SimpleGraph V} {m full h : ℕ} {cells : M8}
    (hf : full.testBit h = true) (hm : m ≤ 8) (hg : Good G) (hn : Normal G m)
    (hc : CarriesCols G m cells h) :
    (noPairCoverA full m cells).testBit h = true := by
  unfold noPairCoverA
  rw [allB_bit hf]
  intro t2 ht2
  rw [allB_bit hf]
  intro t1 ht1
  rw [natNeg_bit hf]
  intro hall
  rw [allB_bit hf] at hall
  obtain ⟨z, hz12, hz1, hz2⟩ := hg.1 12 ⟨m + t1, by omega⟩ ⟨m + t2, by omega⟩
  have hzm : z.val < m := lt_of_not_ge fun hge => hz12 ((hn.root z).mpr hge)
  have hcov := hall z.val hzm
  rw [natLor_bit] at hcov
  rcases hcov with h1 | h2
  · exact hz1 (cvr_comm.mp ((hc z ⟨m + t1, by omega⟩ hzm (by change m ≤ m + t1; omega) (by change m + t1 < 12; omega)).mp (by simpa [Nat.add_sub_cancel_left] using h1)))
  · exact hz2 (cvr_comm.mp ((hc z ⟨m + t2, by omega⟩ hzm (by change m ≤ m + t2; omega) (by change m + t2 < 12; omega)).mp (by simpa [Nat.add_sub_cancel_left] using h2)))

def aRowMask (m a i : ℕ) : ℕ :=
  (List.range m).foldl (fun acc j => if aCell a i j then fsO acc (fsSL 1 j) else acc) 0

private theorem foldl_aRowMask_tb (a i : ℕ) :
    ∀ (l : List ℕ) (acc k : ℕ),
      (l.foldl (fun r j => if aCell a i j then fsO r (fsSL 1 j) else r) acc).testBit k =
        (acc.testBit k || (l.contains k && aCell a i k))
  | [], acc, k => by simp
  | x :: xs, acc, k => by
    simp only [List.foldl_cons, List.contains_cons]
    rw [foldl_aRowMask_tb a i xs]
    by_cases hkx : k = x
    · subst hkx
      simp only [beq_self_eq_true, Bool.true_or]
      cases aCell a i k
      · simp
      · simp only [ite_true]; rw [natLor_tb, one_shl_tb]; simp
    · have hne : (k == x) = false := beq_eq_false_iff_ne.mpr hkx
      simp only [hne, Bool.false_or]
      cases aCell a i x
      · simp
      · simp only [ite_true]; rw [natLor_tb, one_shl_tb]; simp [hkx]

theorem aRowMask_testBit (m a i k : ℕ) :
    (aRowMask m a i).testBit k = (decide (k < m) && aCell a i k) := by
  rw [aRowMask, foldl_aRowMask_tb]
  simp only [Nat.zero_testBit, Bool.false_or]
  have hmem : (List.range m).contains k = decide (k < m) := by
    by_cases hk : k < m <;> simp [hk]
  rw [hmem]


def choicesFast (m a : ℕ) : List ℕ :=
  let aRows : R8 := R8T.ofFn fun i => aRowMask m a i
  let aDegs : R8 := R8T.ofFn fun i => aDegF m a i
  let b := 12 - m
  let allA := (fsSL 1 m) - 1
  let test (c : ℕ) : Bool :=
    decide (pop8F m c < b) && (List.range m).all fun i =>
      (!c.testBit i || decide (aDegs.get i < b)) &&
      (fsL (fsO (aRows.get i) c) allA != allA)
  ((List.range (2 ^ m)).filter test).reverse

theorem choicesFast_eq {m a : ℕ} (hm : m ≤ 8) : choicesFast m a = choices m a := by
  unfold choicesFast choices
  dsimp only
  congr 1
  apply List.filter_congr
  intro c _
  unfold choiceTest
  rw [pop8F_eq hm]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  apply Bool.eq_iff_iff.mp
  have him : i < m := List.mem_range.mp hi
  have hdeg : (R8T.ofFn fun u => aDegF m a u).get i = aDegree m a i := by
    rw [R8T.get_ofFn _ (by omega), aDegF_eq hm]
  have hrow : (R8T.ofFn fun u => aRowMask m a u).get i = aRowMask m a i :=
    R8T.get_ofFn _ (by omega)
  rw [hdeg, hrow]
  congr 1
  set allA := (fsSL 1 m) - 1
  have hallA_tb (j : ℕ) : allA.testBit j = decide (j < m) := by
    change (ones m).testBit j = decide (j < m)
    by_cases hj : j < m
    · rw [decide_eq_true hj]; exact ones_bit.mpr hj
    · rw [decide_eq_false hj]
      exact Bool.eq_false_iff.mpr fun h => hj (ones_bit.mp h)
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    rw [natLand_tb, natLor_tb, hallA_tb]
    by_cases hj : j < m
    · rw [decide_eq_true hj, Bool.and_true]
      have h1 := hall j hj
      rw [aRowMask_testBit, decide_eq_true hj, Bool.true_and]
      cases ha : aCell a i j <;> cases hc : c.testBit j <;> simp_all
    · rw [decide_eq_false hj, Bool.and_false]
  · rintro ⟨j, hj, haj, hcj⟩ heq
    have htb := congrArg (fun n => n.testBit j) heq
    rw [natLand_tb, natLor_tb, hallA_tb, decide_eq_true hj, Bool.and_true,
        aRowMask_testBit, decide_eq_true hj, Bool.true_and, haj, hcj] at htb
    simp at htb

private def skipOneF (full : ℕ) : ℕ → List ℕ → ℕ × List ℕ
  | _, [] => (full, [])
  | before, a :: rest =>
    let (after, output) := skipOneF full (fsL before a) rest
    (fsL a after, fsL before after :: output)

private theorem skipOneF_full {full h : ℕ} (hf : full.testBit h = true) (before : ℕ) (l : List ℕ)
    (hc : ∀ a ∈ l, a.testBit h = true) : (skipOneF full before l).1.testBit h = true := by
  induction l generalizing before with
  | nil => exact hf
  | cons a l ih =>
    exact natLand_bit.mpr ⟨hc a List.mem_cons_self, ih _ (fun b hb => hc b (List.mem_cons_of_mem _ hb))⟩

private theorem skipOneF_bit {full h : ℕ} (hf : full.testBit h = true)
    (l : List ℕ) (i before : ℕ) (hi : i < l.length) (hb : before.testBit h = true)
    (hc : ∀ a < l.length, a ≠ i → (l[a]?.getD 0).testBit h = true) :
    (((skipOneF full before l).2)[i]?.getD 0).testBit h = true := by
  induction l generalizing i before with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      have hall : ∀ a ∈ rest, a.testBit h = true := by
        intro a ha
        obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp ha
        simpa [List.getElem?_eq_getElem hs] using hc (s + 1) (by simpa using hs) (by omega)
      exact natLand_bit.mpr ⟨hb, skipOneF_full hf _ _ hall⟩
    | succ i =>
      have hx : x.testBit h = true := by simpa using hc 0 (by simp) (by omega)
      apply ih i (fsL before x) (by simpa using hi) (natLand_bit.mpr ⟨hb, hx⟩)
      intro a ha hne
      simpa using hc (a + 1) (by simpa using ha) (by omega)

private def andOverList (full : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => full
  | x :: xs => fsL (f x) (andOverList full f xs)

private theorem andOverList_bit {full h : ℕ} (hf : full.testBit h = true) (f : ℕ → ℕ) (l : List ℕ) :
    (andOverList full f l).testBit h = true ↔ ∀ x ∈ l, (f x).testBit h = true := by
  induction l with
  | nil => simp [andOverList, hf]
  | cons x xs ih =>
    simp only [andOverList, natLand_bit, ih, List.mem_cons]
    constructor
    · rintro ⟨hx, hxs⟩ y (rfl | hy)
      · exact hx
      · exact hxs y hy
    · intro h
      exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩


def fastRootSmart (full m a : ℕ) (cells : M8) : ℕ :=
  let b := 12 - m
  let allA := (fsSL 1 m) - 1
  let aRows : R8 := R8T.ofFn fun i => aRowMask m a i
  let bbMasks : R8T (R8T (List ℕ)) := R8T.ofFn fun t1 =>
    R8T.ofFn fun t2 =>
      if t1 < b ∧ t2 ≤ t1 then
        (skipOneF full full ((List.range m).map fun x =>
          fsO (m8get cells x t1) (m8get cells x t2))).2
      else []
  allB full (fun i =>
    let need := fsX allA (fsSL 1 i)
    let aaOK : Bool := (List.range m).any fun j =>
      !(aRows.get j).testBit i &&
      (List.range (j + 1)).any fun k =>
        !(aRows.get k).testBit i &&
        (fsL (fsO (aRows.get j) (aRows.get k)) need == need)
    if aaOK then full
    else
      let abTerm := anyB (fun k =>
        let rk := aRows.get k
        if rk.testBit i then 0
        else
          let rem := fsL need (fsX allA rk)
          let remList := (List.range m).filter fun x => rem.testBit x
          anyB (fun t =>
            fsL (fsX full (m8get cells i t))
              (andOverList full (fun x => m8get cells x t) remList)) b) m
      let bbTerm := anyB (fun t1 =>
        anyB (fun t2 =>
          let sk := (((bbMasks.get t1).get t2)[i]?).getD 0
          fsL sk (fsX full (fsO (m8get cells i t1) (m8get cells i t2)))) (t1 + 1)) b
      let ri := aRows.get i
      let inTerm := anyB (fun j =>
        let rij := fsO ri (aRows.get j)
        anyB (fun k =>
          if fsL (fsO rij (aRows.get k)) allA == allA then
            allB full (fun t =>
              fsO (m8get cells i t)
                (fsO (m8get cells j t) (m8get cells k t))) b
          else 0) (j + 1)) m
      fsO abTerm (fsO bbTerm inTerm)) m

private theorem allA_testBit (m x : ℕ) : ((fsSL 1 m) - 1).testBit x = decide (x < m) := by
  change (ones m).testBit x = decide (x < m)
  by_cases hx : x < m
  · rw [decide_eq_true hx]; exact ones_bit.mpr hx
  · rw [decide_eq_false hx]
    have hpow : ones m < 2 ^ m := by
      have := Nat.two_pow_pos m; unfold ones; rw [Nat.shiftLeft_eq, one_mul]; omega
    exact Nat.testBit_eq_false_of_lt (hpow.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hx)))

theorem fastRootSmart_bit {G : SimpleGraph V} {m a full h : ℕ} {cells : M8}
    (hf : full.testBit h = true) (hmlo : 4 ≤ m) (hm : m ≤ 8) (hg : Good G) (hn : Normal G m)
    (ha : KnownA G m a) (hc : CarriesCols G m cells h) :
    (fastRootSmart full m a cells).testBit h = true := by
  unfold fastRootSmart
  set b := 12 - m
  set allA := (fsSL 1 m) - 1
  set aRows : R8 := R8T.ofFn fun i => aRowMask m a i
  set bbMasks : R8T (R8T (List ℕ)) := R8T.ofFn fun t1 =>
    R8T.ofFn fun t2 =>
      if t1 < b ∧ t2 ≤ t1 then
        (skipOneF full full ((List.range m).map fun x =>
          fsO (m8get cells x t1) (m8get cells x t2))).2
      else []
  have haRow (u : ℕ) (hu : u < m) : aRows.get u = aRowMask m a u :=
    R8T.get_ofFn _ (by omega)
  have haRow_cvr (u v : V) (hu : u.val < m) (hv : v.val < m) :
      (aRows.get u.val).testBit v.val = true ↔ Cvr G u v := by
    rw [haRow u.val hu, aRowMask_testBit, decide_eq_true hv, Bool.true_and]
    exact ha.aCell_iff hu hv
  rw [allB_bit hf]
  intro i hi
  by_cases haa : ((List.range m).any fun j =>
      !(aRows.get j).testBit i &&
      (List.range (j + 1)).any fun k =>
        !(aRows.get k).testBit i &&
        (fsL (fsO (aRows.get j) (aRows.get k)) (fsX allA (fsSL 1 i)) == fsX allA (fsSL 1 i))) = true
  · rw [ite_eq_left haa]; exact hf
  · rw [ite_eq_right haa]
    let vi : V := ⟨i, by omega⟩
    have hnot12 : ¬ Cvr G 12 vi := fun hc12 => (Nat.not_le_of_lt hi) ((hn.root vi).mp hc12)
    rcases (edge_witness hg 12 vi).resolve_left hnot12 with ⟨j, k, hcov, hncov⟩ | ⟨j, k, hcov, hncov⟩
    · have hpair : ∃ u w : V, u.val < 12 ∧ w.val < 12 ∧ ¬ Cvr G u vi ∧ ¬ Cvr G w vi ∧
          ∀ x : V, x.val < m → x.val ≠ i → Cvr G u x ∨ Cvr G w x := by
        have hstep : ∀ x : V, x.val < m → x.val ≠ i → Cvr G j x ∨ Cvr G k x := fun x hxm hxi => by
          have hne : x ≠ vi := fun e => hxi (congrArg Fin.val e)
          have h12x : ¬ Cvr G 12 x := fun c => (Nat.not_le_of_lt hxm) ((hn.root x).mp c)
          exact (hcov x hne).resolve_left h12x
        have hnj : ¬ Cvr G j vi := fun c => hncov (Or.inr (Or.inl c))
        have hnk : ¬ Cvr G k vi := fun c => hncov (Or.inr (Or.inr c))
        by_cases hj12 : j.val < 12
        · by_cases hk12 : k.val < 12
          · exact ⟨j, k, hj12, hk12, hnj, hnk, hstep⟩
          · have hk_eq : k = 12 := Fin.ext (by omega)
            subst hk_eq
            refine ⟨j, j, hj12, hj12, hnj, hnj, fun x hxm hxi => ?_⟩
            have h12x : ¬ Cvr G 12 x := fun c => (Nat.not_le_of_lt hxm) ((hn.root x).mp c)
            rcases hstep x hxm hxi with h1 | h2
            · exact Or.inl h1
            · exact (h12x h2).elim
        · have hj_eq : j = 12 := Fin.ext (by omega)
          subst hj_eq
          by_cases hk12 : k.val < 12
          · refine ⟨k, k, hk12, hk12, hnk, hnk, fun x hxm hxi => ?_⟩
            have h12x : ¬ Cvr G 12 x := fun c => (Nat.not_le_of_lt hxm) ((hn.root x).mp c)
            rcases hstep x hxm hxi with h1 | h2
            · exact (h12x h1).elim
            · exact Or.inl h2
          · exfalso
            have hk_eq : k = 12 := Fin.ext (by omega)
            subst hk_eq
            let x0 : V := if i = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
            have hx0m : x0.val < m := by
              by_cases hi0 : i = 0 <;> simp [x0, hi0] <;> omega
            have hne : x0.val ≠ i := by
              by_cases hi0 : i = 0
              · simp [x0, hi0]
              · simp [x0, hi0]; omega
            have h12x : ¬ Cvr G 12 x0 := fun c => (Nat.not_le_of_lt hx0m) ((hn.root x0).mp c)
            rcases hstep x0 hx0m hne with h1 | h2 <;> exact h12x ‹_›
      obtain ⟨u, w, hu12, hw12, hnu, hnw, hux⟩ := hpair
      rw [natLor_bit]
      by_cases huA : u.val < m
      · by_cases hwA : w.val < m
        · exfalso
          apply haa
          have hcheck (p1 p2 : V) (hp1 : p1.val < m) (hp2 : p2.val < m) (hle : p2.val ≤ p1.val)
              (hn1 : ¬ Cvr G p1 vi) (hn2 : ¬ Cvr G p2 vi)
              (hcov12 : ∀ x : V, x.val < m → x.val ≠ i → Cvr G p1 x ∨ Cvr G p2 x) :
              ((List.range m).any fun jj =>
                !(aRows.get jj).testBit i &&
                (List.range (jj + 1)).any fun kk =>
                  !(aRows.get kk).testBit i &&
                  (fsL (fsO (aRows.get jj) (aRows.get kk)) (fsX allA (fsSL 1 i)) == fsX allA (fsSL 1 i))) = true := by
            rw [List.any_eq_true]
            refine ⟨p1.val, List.mem_range.mpr hp1, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
            · have hf1 : (aRows.get p1.val).testBit i = false :=
                Bool.eq_false_iff.mpr fun ht => hn1 ((haRow_cvr p1 vi hp1 hi).mp ht)
              rw [hf1]; rfl
            · rw [List.any_eq_true]
              refine ⟨p2.val, List.mem_range.mpr (Nat.lt_succ_of_le hle), Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
              · have hf2 : (aRows.get p2.val).testBit i = false :=
                  Bool.eq_false_iff.mpr fun ht => hn2 ((haRow_cvr p2 vi hp2 hi).mp ht)
                rw [hf2]; rfl
              · rw [beq_iff_eq]
                apply Nat.eq_of_testBit_eq
                intro x
                rw [natLand_tb, natLor_tb, natXor_tb, allA_testBit, one_shl_tb]
                by_cases hxm : x < m
                · by_cases hxi : x = i
                  · subst hxi; simp [hxm]
                  · simp only [hxm, decide_true, hxi, decide_false, Bool.xor_false, Bool.and_true]
                    rcases hcov12 ⟨x, by omega⟩ hxm hxi with c1 | c2
                    · rw [(haRow_cvr p1 ⟨x, by omega⟩ hp1 hxm).mpr c1]; rfl
                    · rw [(haRow_cvr p2 ⟨x, by omega⟩ hp2 hxm).mpr c2]; simp
                · have hxi : x ≠ i := by omega
                  simp [hxm, hxi]
          rcases le_total w.val u.val with hle | hle
          · exact hcheck u w huA hwA hle hnu hnw hux
          · exact hcheck w u hwA huA hle hnw hnu (fun x hxm hne => (hux x hxm hne).symm)
        · apply Or.inl
          rw [anyB_bit]
          refine ⟨u.val, huA, ?_⟩
          dsimp only
          have huf : (aRows.get u.val).testBit i = false :=
            Bool.eq_false_iff.mpr fun ht => hnu ((haRow_cvr u vi huA hi).mp ht)
          rw [huf]
          simp only [Bool.false_eq_true, ite_false, anyB_bit]
          let t := w.val - m
          have htb : t < b := by omega
          refine ⟨t, htb, natLand_bit.mpr ⟨?_, ?_⟩⟩
          · rw [natNeg_bit hf]
            intro ht1
            exact hnw (cvr_comm.mp ((hc vi w hi (le_of_not_gt hwA) hw12).mp ht1))
          · rw [andOverList_bit hf]
            intro x hx
            obtain ⟨hxr, hrem⟩ := List.mem_filter.mp hx
            have hxm : x < m := List.mem_range.mp hxr
            rw [natLand_bit] at hrem
            have h1 := hrem.1
            have h2 := hrem.2
            rw [natXor_tb, allA_testBit, one_shl_tb] at h1
            rw [natXor_tb, allA_testBit] at h2
            have hne : x ≠ i := by
              intro heq; subst heq; simp [hxm] at h1
            have hnotu : ¬ Cvr G u ⟨x, by omega⟩ := by
              intro hcu
              rw [(haRow_cvr u ⟨x, by omega⟩ huA hxm).mpr hcu] at h2
              simp [hxm] at h2
            have hcw := (hux ⟨x, by omega⟩ hxm hne).resolve_left hnotu
            exact (hc ⟨x, by omega⟩ w hxm (le_of_not_gt hwA) hw12).mpr (cvr_comm.mp hcw)
      · by_cases hwA : w.val < m
        · apply Or.inl
          rw [anyB_bit]
          refine ⟨w.val, hwA, ?_⟩
          dsimp only
          have hwf : (aRows.get w.val).testBit i = false :=
            Bool.eq_false_iff.mpr fun ht => hnw ((haRow_cvr w vi hwA hi).mp ht)
          rw [hwf]
          simp only [Bool.false_eq_true, ite_false, anyB_bit]
          let t := u.val - m
          have htb : t < b := by omega
          refine ⟨t, htb, natLand_bit.mpr ⟨?_, ?_⟩⟩
          · rw [natNeg_bit hf]
            intro ht1
            exact hnu (cvr_comm.mp ((hc vi u hi (le_of_not_gt huA) hu12).mp ht1))
          · rw [andOverList_bit hf]
            intro x hx
            obtain ⟨hxr, hrem⟩ := List.mem_filter.mp hx
            have hxm : x < m := List.mem_range.mp hxr
            rw [natLand_bit] at hrem
            have h1 := hrem.1
            have h2 := hrem.2
            rw [natXor_tb, allA_testBit, one_shl_tb] at h1
            rw [natXor_tb, allA_testBit] at h2
            have hne : x ≠ i := by
              intro heq; subst heq; simp [hxm] at h1
            have hnotw : ¬ Cvr G w ⟨x, by omega⟩ := by
              intro hcw
              rw [(haRow_cvr w ⟨x, by omega⟩ hwA hxm).mpr hcw] at h2
              simp [hxm] at h2
            have hcu := (hux ⟨x, by omega⟩ hxm hne).resolve_right hnotw
            exact (hc ⟨x, by omega⟩ u hxm (le_of_not_gt huA) hu12).mpr (cvr_comm.mp hcu)
        · apply Or.inr
          rw [natLor_bit]
          apply Or.inl
          let tu := u.val - m
          let tw := w.val - m
          have htu : tu < b := by omega
          have htw : tw < b := by omega
          have hbb (t1 t2 : ℕ) (ht1 : t1 < b) (ht2 : t2 < t1 + 1)
              (hv1 : V) (hv2 : V) (heq1 : hv1.val = m + t1) (heq2 : hv2.val = m + t2)
              (hn1 : ¬ Cvr G hv1 vi) (hn2 : ¬ Cvr G hv2 vi)
              (hcov12 : ∀ x : V, x.val < m → x.val ≠ i → Cvr G hv1 x ∨ Cvr G hv2 x) :
              (anyB (fun s1 => anyB (fun s2 =>
                fsL ((((bbMasks.get s1).get s2)[i]?).getD 0)
                  (fsX full (fsO (m8get cells i s1) (m8get cells i s2)))) (s1 + 1)) b).testBit h = true := by
            rw [anyB_bit]
            refine ⟨t1, ht1, (anyB_bit _ _).mpr ⟨t2, ht2, natLand_bit.mpr ⟨?_, ?_⟩⟩⟩
            · have hget : (bbMasks.get t1).get t2 =
                  (skipOneF full full ((List.range m).map fun x =>
                    fsO (m8get cells x t1) (m8get cells x t2))).2 := by
                have hb8 : b ≤ 8 := by omega
                rw [show (bbMasks.get t1).get t2 = (if t1 < b ∧ t2 ≤ t1 then (skipOneF full full ((List.range m).map fun x => fsO (m8get cells x t1) (m8get cells x t2))).2 else []) by
                  dsimp only [bbMasks]; rw [R8T.get_ofFn _ (by omega), R8T.get_ofFn _ (by omega)]]
                rw [ite_eq_left ⟨ht1, by omega⟩]
              rw [hget]
              apply skipOneF_bit hf _ i full (by simpa using hi) hf
              intro x hx hne
              have hxm : x < m := by simpa using hx
              have hxe : (((List.range m).map fun y =>
                  fsO (m8get cells y t1) (m8get cells y t2))[x]?).getD 0 =
                  fsO (m8get cells x t1) (m8get cells x t2) := by
                rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hxm), List.getElem_range]
                rfl
              rw [hxe, natLor_bit]
              rcases hcov12 ⟨x, by omega⟩ hxm hne with c1 | c2
              · left
                have hc1 := (hc ⟨x, by omega⟩ hv1 hxm (by omega) (by omega)).mpr (cvr_comm.mp c1)
                simpa [heq1, Nat.add_sub_cancel_left] using hc1
              · right
                have hc2 := (hc ⟨x, by omega⟩ hv2 hxm (by omega) (by omega)).mpr (cvr_comm.mp c2)
                simpa [heq2, Nat.add_sub_cancel_left] using hc2
            · rw [natNeg_bit hf]
              intro hor
              rw [natLor_bit] at hor
              rcases hor with h1 | h2
              · apply hn1; apply cvr_comm.mp
                exact (hc vi hv1 hi (by omega) (by omega)).mp (by simpa [heq1, Nat.add_sub_cancel_left] using h1)
              · apply hn2; apply cvr_comm.mp
                exact (hc vi hv2 hi (by omega) (by omega)).mp (by simpa [heq2, Nat.add_sub_cancel_left] using h2)
          rcases le_total tw tu with hle | hle
          · exact hbb tu tw htu (Nat.lt_succ_of_le hle) u w (by omega) (by omega) hnu hnw hux
          · exact hbb tw tu htw (Nat.lt_succ_of_le hle) w u (by omega) (by omega) hnw hnu
              (fun x hxm hne => (hux x hxm hne).symm)
    · have hjA : j.val < m := lt_of_not_ge fun hge => hncov (Or.inr (Or.inl (cvr_comm.mp ((hn.root j).mpr hge))))
      have hkA : k.val < m := lt_of_not_ge fun hge => hncov (Or.inr (Or.inr (cvr_comm.mp ((hn.root k).mpr hge))))
      rw [natLor_bit]; apply Or.inr
      rw [natLor_bit]; apply Or.inr
      have hin (u w : V) (huA : u.val < m) (hwA : w.val < m) (hwu : w.val ≤ u.val)
          (hcov' : ∀ a : V, a ≠ 12 → Cvr G vi a ∨ Cvr G u a ∨ Cvr G w a) :
          (anyB (fun jj =>
            anyB (fun kk =>
              if fsL (fsO (fsO (aRows.get i) (aRows.get jj)) (aRows.get kk)) allA == allA then
                allB full (fun t =>
                  fsO (m8get cells i t)
                    (fsO (m8get cells jj t) (m8get cells kk t))) b
              else 0) (jj + 1)) m).testBit h = true := by
        rw [anyB_bit]
        refine ⟨u.val, huA, (anyB_bit _ _).mpr ⟨w.val, Nat.lt_succ_of_le hwu, ?_⟩⟩
        have hcond : (fsL (fsO (fsO (aRows.get i) (aRows.get u.val)) (aRows.get w.val)) allA == allA) = true := by
          rw [beq_iff_eq]
          apply Nat.eq_of_testBit_eq
          intro x
          rw [natLand_tb, natLor_tb, natLor_tb, allA_testBit]
          by_cases hxm : x < m
          · simp only [hxm, decide_true, Bool.and_true]
            have hne12 : (⟨x, by omega⟩ : V) ≠ 12 := fun e => by have := congrArg Fin.val e; dsimp at this; omega
            rcases hcov' ⟨x, by omega⟩ hne12 with c1 | c2 | c3
            · rw [(haRow_cvr vi ⟨x, by omega⟩ hi hxm).mpr c1]; rfl
            · rw [(haRow_cvr u ⟨x, by omega⟩ huA hxm).mpr c2]; simp
            · rw [(haRow_cvr w ⟨x, by omega⟩ hwA hxm).mpr c3]; simp
          · simp [hxm]
        rw [ite_eq_left hcond, allB_bit hf]
        intro t ht
        let vt : V := ⟨m + t, by omega⟩
        have hv1 : m ≤ vt.val := by change m ≤ m + t; omega
        have hv2 : vt.val < 12 := by change m + t < 12; omega
        have hne12 : vt ≠ 12 := fun e => by have := congrArg Fin.val e; dsimp [vt] at this; omega
        rw [natLor_bit, natLor_bit]
        rcases hcov' vt hne12 with c1 | c2 | c3
        · exact Or.inl (by simpa [vt, Nat.add_sub_cancel_left] using (hc vi vt hi hv1 hv2).mpr c1)
        · exact Or.inr (Or.inl (by simpa [vt, Nat.add_sub_cancel_left] using (hc u vt huA hv1 hv2).mpr c2))
        · exact Or.inr (Or.inr (by simpa [vt, Nat.add_sub_cancel_left] using (hc w vt hwA hv1 hv2).mpr c3))
      rcases le_total k.val j.val with hle | hle
      · exact hin j k hjA hkA hle hcov
      · exact hin k j hkA hjA hle (fun a ha => by specialize hcov a ha; tauto)

/-! # Bit-parallel Aut(A) + Batcher sorting network on B columns -/

def netPairs : ℕ → List (ℕ × ℕ)
  | 4 => [(0,1),(2,3),(0,2),(1,3),(1,2)]
  | 5 => [(0,1),(3,4),(2,4),(2,3),(1,4),(0,3),(0,2),(1,3),(1,2)]
  | 6 => [(1,2),(4,5),(0,2),(3,5),(0,1),(3,4),(2,5),(0,3),(1,4),(2,4),(1,3),(2,3)]
  | 7 => [(1,2),(3,4),(5,6),(0,2),(3,5),(4,6),(0,1),(4,5),(2,6),(0,4),(1,5),(0,3),(2,5),(1,3),(2,4),(2,3)]
  | 8 => [(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(1,2),(5,6),(0,4),(1,5),(2,6),(3,7),(2,4),(3,5),(1,4),(3,6),(1,2),(3,4),(5,6)]
  | _ => []


private def colGtAux (full : ℕ) (u v : R8) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let ui := u.get i
    let vi := v.get i
    let gt := fsL (fsX full ui) vi
    let eq := fsX full (fsX ui vi)
    fsO gt (fsL eq (colGtAux full u v i))

private def cswapStep (full m b : ℕ) (ys : M8) (uv : ℕ × ℕ) : M8 :=
  let u := uv.1
  let v := uv.2
  if u < b ∧ v < b ∧ u ≠ v then
    let cu := ys.get u
    let cv := ys.get v
    let sw := colGtAux full cu cv m
    let kp := fsX full sw
    let nu := R8T.zipWith (fun a c => fsO (fsL kp a) (fsL sw c)) cu cv
    let nv := R8T.zipWith (fun a c => fsO (fsL kp c) (fsL sw a)) cu cv
    (ys.set u nu).set v nv
  else ys

private def colLexGeAux (full m : ℕ) (orig cand : M8) (t : ℕ) : ℕ → ℕ → ℕ
  | 0, rest => rest
  | i + 1, rest =>
    let oi := m8get orig t i
    let ci := m8get cand t i
    let gt := fsL oi (fsX full ci)
    let eq := fsX full (fsX oi ci)
    fsO gt (fsL eq (colLexGeAux full m orig cand t i rest))

private def colsLexGe (full m b : ℕ) (orig cand : M8) : ℕ → ℕ
  | 0 => full
  | rem + 1 =>
    let t := b - (rem + 1)
    colLexGeAux full m orig cand t m (colsLexGe full m b orig cand rem)

def autAsortBOne (full m : ℕ) (p : List ℕ) (orig : M8) : ℕ :=
  let b := 12 - m
  let pR : R8 := R8T.ofFn fun i => p.getD i 0
  let init : M8 := R8T.ofFn fun t =>
    R8T.ofFn fun i => m8get orig t (pR.get i)
  let sorted := (netPairs b).foldl (cswapStep full m b) init
  colsLexGe full m b orig sorted b

def autAsortBPass (full m : ℕ) (auts : List (List ℕ)) (cells : M8) : ℕ :=
  let orig : M8 := R8T.ofFn fun t => R8T.ofFn fun i => m8get cells i t
  auts.foldl (fun acc p => fsL acc (autAsortBOne full m p orig)) full

private theorem cswapStep_perm {full m b h : ℕ} (hf : full.testBit h = true)
    (hb : b ≤ 8) (ys : M8) (uv : ℕ × ℕ) :
    ∃ π : Equiv.Perm (Fin b), ∀ t : Fin b, ∀ i < m,
      (m8get (cswapStep full m b ys uv) t.val i).testBit h =
        (m8get ys (π t).val i).testBit h := by
  unfold cswapStep
  by_cases hcond : uv.1 < b ∧ uv.2 < b ∧ uv.1 ≠ uv.2
  · rw [ite_eq_left hcond]
    obtain ⟨hub, hvb, hne⟩ := hcond
    set cu := ys.get uv.1
    set cv := ys.get uv.2
    set sw := colGtAux full cu cv m
    set kp := fsX full sw
    set nu := R8T.zipWith (fun a c => fsO (fsL kp a) (fsL sw c)) cu cv
    set nv := R8T.zipWith (fun a c => fsO (fsL kp c) (fsL sw a)) cu cv
    set out := (ys.set uv.1 nu).set uv.2 nv
    have hout_get (t : ℕ) (ht : t < b) :
        out.get t = if t = uv.2 then nv else if t = uv.1 then nu else ys.get t := by
      change ((ys.set uv.1 nu).set uv.2 nv).get t = _
      rw [R8T.get_set _ (by omega) (by omega)]
      by_cases htv : t = uv.2
      · simp [htv]
      · simp only [ite_eq_right htv]
        exact R8T.get_set ys (by omega) (by omega) nu
    by_cases hsw : sw.testBit h = true
    · refine ⟨Equiv.swap ⟨uv.1, hub⟩ ⟨uv.2, hvb⟩, fun t i _ => ?_⟩
      change ((out.get t.val).get i).testBit h = _
      rw [hout_get t.val t.isLt]
      have hkp : kp.testBit h = false := by simp [kp, hf, hsw]
      by_cases htv : t.val = uv.2
      · have hteq : t = ⟨uv.2, hvb⟩ := Fin.ext htv
        rw [ite_eq_left htv, hteq, Equiv.swap_apply_right]
        dsimp only [nv, m8get]
        rw [R8T.get_zipWith, natLor_tb, natLand_tb, natLand_tb, hkp, hsw]
        simp [cu]
      · by_cases htu : t.val = uv.1
        · have hteq : t = ⟨uv.1, hub⟩ := Fin.ext htu
          rw [ite_eq_right htv, ite_eq_left htu, hteq, Equiv.swap_apply_left]
          dsimp only [nu, m8get]
          rw [R8T.get_zipWith, natLor_tb, natLand_tb, natLand_tb, hkp, hsw]
          simp [cv]
        · have hn1 : t ≠ ⟨uv.1, hub⟩ := fun e => htu (congrArg Fin.val e)
          have hn2 : t ≠ ⟨uv.2, hvb⟩ := fun e => htv (congrArg Fin.val e)
          rw [ite_eq_right htv, ite_eq_right htu, Equiv.swap_apply_of_ne_of_ne hn1 hn2]; rfl
    · refine ⟨Equiv.refl _, fun t i _ => ?_⟩
      change ((out.get t.val).get i).testBit h = _
      rw [hout_get t.val t.isLt]
      have hswf : sw.testBit h = false := Bool.eq_false_iff.mpr hsw
      have hkp : kp.testBit h = true := by simp [kp, hf, hswf]
      by_cases htv : t.val = uv.2
      · rw [ite_eq_left htv]
        dsimp only [nv, m8get]
        rw [R8T.get_zipWith, natLor_tb, natLand_tb, natLand_tb, hkp, hswf]
        simp [cv, htv]
      · by_cases htu : t.val = uv.1
        · rw [ite_eq_right htv, ite_eq_left htu]
          dsimp only [nu, m8get]
          rw [R8T.get_zipWith, natLor_tb, natLand_tb, natLand_tb, hkp, hswf]
          simp [cu, htu]
        · rw [ite_eq_right htv, ite_eq_right htu]; rfl
  · rw [ite_eq_right hcond]
    exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩

private theorem foldl_cswap_perm {full m b h : ℕ} (hf : full.testBit h = true)
    (hb : b ≤ 8) (l : List (ℕ × ℕ)) (ys : M8) :
    ∃ π : Equiv.Perm (Fin b), ∀ t : Fin b, ∀ i < m,
      (m8get (l.foldl (cswapStep full m b) ys) t.val i).testBit h =
        (m8get ys (π t).val i).testBit h := by
  induction l generalizing ys with
  | nil => exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩
  | cons uv rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨π1, hπ1⟩ := cswapStep_perm hf hb ys uv
    obtain ⟨π2, hπ2⟩ := ih (cswapStep full m b ys uv)
    refine ⟨π2.trans π1, fun t i hi => ?_⟩
    rw [hπ2 t i hi, hπ1 (π2 t) i hi]
    rfl

private theorem colLexGeAux_bit {full m h : ℕ} (hf : full.testBit h = true)
    (orig cand : M8) (t : ℕ) (rest : ℕ) :
    ∀ k, (colLexGeAux full m orig cand t k rest).testBit h = true ↔
      (∃ i < k, (m8get orig t i).testBit h = true ∧
        (m8get cand t i).testBit h = false ∧
        ∀ j, i < j → j < k → (m8get orig t j).testBit h = (m8get cand t j).testBit h) ∨
      ((∀ j < k, (m8get orig t j).testBit h = (m8get cand t j).testBit h) ∧ rest.testBit h = true)
  | 0 => by
    simp only [colLexGeAux]
    constructor
    · intro hr; exact Or.inr ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim, hr⟩
    · rintro (⟨_, hi, _⟩ | ⟨_, hr⟩)
      · exact (Nat.not_lt_zero _ hi).elim
      · exact hr
  | k + 1 => by
    simp only [colLexGeAux]
    rw [natLor_bit, natLand_bit, natLand_bit, natNeg_bit hf, natNeg_bit hf, natXor_tb,
      colLexGeAux_bit hf orig cand t rest k]
    constructor
    · rintro (⟨ho, hc⟩ | ⟨heq, htail⟩)
      · left
        refine ⟨k, Nat.lt_succ_self k, ho, Bool.eq_false_iff.mpr hc, fun j hj1 hj2 => by omega⟩
      · have hk_eq : (m8get orig t k).testBit h = (m8get cand t k).testBit h := by
          cases h1 : (m8get orig t k).testBit h <;> cases h2 : (m8get cand t k).testBit h <;> simp_all
        rcases htail with ⟨i, hik, hoi, hci, habove⟩ | ⟨hall, hr⟩
        · left
          refine ⟨i, Nat.lt_succ_of_lt hik, hoi, hci, fun j hj1 hj2 => ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact hk_eq
          · exact habove j hj1 (by omega)
        · right
          refine ⟨fun j hj => ?_, hr⟩
          by_cases hjk : j = k
          · subst hjk; exact hk_eq
          · exact hall j (by omega)
    · rintro (⟨i, hik, hoi, hci, habove⟩ | ⟨hall, hr⟩)
      · by_cases hik_eq : i = k
        · subst hik_eq
          left; exact ⟨hoi, by rw [hci]; exact Bool.false_ne_true⟩
        · right
          have hk_eq := habove k (by omega) (Nat.lt_succ_self k)
          refine ⟨by rw [hk_eq]; simp, Or.inl ⟨i, by omega, hoi, hci, fun j hj1 hj2 => habove j hj1 (Nat.lt_succ_of_lt hj2)⟩⟩
      · right
        have hk_eq := hall k (Nat.lt_succ_self k)
        refine ⟨by rw [hk_eq]; simp, Or.inr ⟨fun j hj => hall j (Nat.lt_succ_of_lt hj), hr⟩⟩

private theorem colVal_ge_of_lex {m h : ℕ} (a b : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (c1 c2 : R8)
    (h1 : ∀ i < m, (c1.get i).testBit h = a.testBit i)
    (h2 : ∀ i < m, (c2.get i).testBit h = b.testBit i)
    (hgt : b < a) :
    ∃ i < m, (c1.get i).testBit h = true ∧ (c2.get i).testBit h = false ∧
      ∀ j, i < j → j < m → (c1.get j).testBit h = (c2.get j).testBit h := by
  obtain ⟨i, him, hi0, hi1, hhigh⟩ := firstIncreaseF hb ha hgt
  refine ⟨i, him, (h1 i him).trans hi1, (h2 i him).trans hi0, fun j hij hjm => ?_⟩
  rw [h1 j hjm, h2 j hjm, hhigh j hij]


theorem autAsortBOne_bit {G : SimpleGraph V} {m a full h : ℕ} {p : List ℕ} {cells : M8}
    (hf : full.testBit h = true) (hlo : 4 ≤ m) (hm : m ≤ 8) (hn : Normal G m) (ha : KnownA G m a)
    (hp : autValid m a p = true) (hc : CarriesCols G m cells h) :
    let orig : M8 := R8T.ofFn fun t => R8T.ofFn fun i => m8get cells i t
    (autAsortBOne full m p orig).testBit h = true := by
  dsimp only
  set b := 12 - m
  have hb8 : b ≤ 8 := by omega
  set orig : M8 := R8T.ofFn fun t => R8T.ofFn fun i => m8get cells i t
  set pR : R8 := R8T.ofFn fun i => p.getD i 0
  set init : M8 := R8T.ofFn fun t => R8T.ofFn fun i => m8get orig t (pR.get i)
  obtain ⟨τ, hτ⟩ := foldl_cswap_perm hf hb8 (netPairs b) init
  set sorted := (netPairs b).foldl (cswapStep full m b) init
  let f : ℕ → ℕ := fun t =>
    (List.range m).foldl (fun acc u =>
      if (m8get cells u t).testBit h then fsO acc (fsSL 1 u) else acc) 0
  have hftb (u t : ℕ) (hu : u < m) :
      (f t).testBit u = (m8get cells u t).testBit h := by
    dsimp only [f]
    rw [foldl_colBits_tb, List.contains_iff_mem.mpr (List.mem_range.mpr hu)]
    simp
  have hflt (t : ℕ) : f t < 2 ^ m := by
    apply Nat.lt_pow_two_of_testBit
    intro u hu
    dsimp only [f]
    rw [foldl_colBits_tb]
    have hnot : (List.range m).contains u = false :=
      Bool.eq_false_iff.mpr fun hmem => (not_lt_of_ge hu) (List.mem_range.mp (List.contains_iff_mem.mp hmem))
    rw [hnot]; simp
  have hfc : ∀ (u : ℕ) (hu : u < m) (t : ℕ) (ht : t < 12 - m),
      (f t).testBit u = true ↔ Cvr G ⟨u, by omega⟩ ⟨m + t, by omega⟩ := by
    intro u hu t ht
    rw [hftb u t hu]
    have h1 := hc ⟨u, by omega⟩ ⟨m + t, by omega⟩ hu (by change m ≤ m + t; omega) (by change m + t < 12; omega)
    simpa only [Nat.add_sub_cancel_left] using h1
  have horig_tb (t : ℕ) (ht : t < b) (i : ℕ) (hi : i < m) :
      (m8get orig t i).testBit h = (f t).testBit i := by
    have hget : m8get orig t i = m8get cells i t := by
      dsimp only [orig, m8get]; rw [R8T.get_ofFn _ (by omega), R8T.get_ofFn _ (by omega)]
    rw [hget, hftb i t hi]
  have hsorted_tb (t : ℕ) (ht : t < b) (i : ℕ) (hi : i < m) :
      (m8get sorted t i).testBit h = (permBits p m (f (τ ⟨t, ht⟩).val)).testBit i := by
    rw [hτ ⟨t, ht⟩ i hi]
    have hlt_pi : p.getD i 0 < m := by
      obtain ⟨σ, hσ⟩ := permValid_equiv (Bool.and_eq_true _ _ |>.mp hp).1
      rw [← hσ ⟨i, hi⟩]
      exact (σ ⟨i, hi⟩).isLt
    have hpR : pR.get i = p.getD i 0 := R8T.get_ofFn _ (by omega)
    have hgt : m8get init (τ ⟨t, ht⟩).val i = m8get orig (τ ⟨t, ht⟩).val (p.getD i 0) := by
      dsimp only [init, m8get]
      rw [R8T.get_ofFn _ (by omega), R8T.get_ofFn _ (by omega), hpR]
    rw [hgt, horig_tb (τ ⟨t, ht⟩).val (τ ⟨t, ht⟩).isLt (p.getD i 0) hlt_pi, permBits_testBit]
    simp [hi]
  have hge := aut_perm_lex_ge hm hn ha hp τ f hfc (fun t _ => hflt t)
  have hrem : ∀ rem (hle : rem ≤ b),
      (∀ s (hs : s < b - rem), f s = permBits p m (f (τ ⟨s, by omega⟩).val)) →
      (colsLexGe full m b orig sorted rem).testBit h = true := by
    intro rem
    induction rem with
    | zero => intro _ _; exact hf
    | succ rem ih =>
      intro hle hprev
      rw [colsLexGe, colLexGeAux_bit hf]
      let t := b - (rem + 1)
      have ht : t < b := by omega
      have hle_t := hge t ht hprev
      rcases lt_or_eq_of_le hle_t with hlt | heq
      · left
        exact colVal_ge_of_lex (f t) (permBits p m (f (τ ⟨t, ht⟩).val))
          (hflt t) (permBits_lt p m _) (orig.get t) (sorted.get t)
          (horig_tb t ht) (hsorted_tb t ht) hlt
      · right
        refine ⟨fun j hj => ?_, ih (by omega) (fun s hs => ?_)⟩
        · rw [horig_tb t ht j hj, hsorted_tb t ht j hj, heq]
        · have hs_le : s ≤ t := by omega
          rcases lt_or_eq_of_le hs_le with hs_lt | hs_eq
          · exact hprev s hs_lt
          · subst hs_eq; exact heq.symm
  exact hrem b le_rfl (fun s hs => by omega)

theorem autAsortBPass_bit {G : SimpleGraph V} {m a full h : ℕ} {auts : List (List ℕ)} {cells : M8}
    (hf : full.testBit h = true) (hlo : 4 ≤ m) (hm : m ≤ 8) (hn : Normal G m) (ha : KnownA G m a)
    (hauts : auts.all (autValid m a) = true) (hc : CarriesCols G m cells h) :
    (autAsortBPass full m auts cells).testBit h = true := by
  unfold autAsortBPass
  dsimp only
  have hfold : ∀ (l : List (List ℕ)) (acc : ℕ),
      acc.testBit h = true → l.all (autValid m a) = true →
      (l.foldl (fun r p => fsL r (autAsortBOne full m p
        (R8T.ofFn fun t => R8T.ofFn fun i => m8get cells i t))) acc).testBit h = true := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons p ps ih =>
      intro acc hacc hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [List.foldl_cons]
      apply ih _ _ hall.2
      exact natLand_bit.mpr ⟨hacc, autAsortBOne_bit hf hlo hm hn ha hall.1 hc⟩
  exact hfold auts full hf hauts

/-! # Balanced tree joins, fast top-level wordsDPFast, GDeck.slice, and M8 noTriFrontM8 -/

def cdPairJoin : List CDeck → List CDeck
  | [] => []
  | [x] => [x]
  | a :: b :: rest => cdJoin a b :: cdPairJoin rest

def cdJoinTreeGo : ℕ → List CDeck → CDeck
  | 0, xs => xs.foldl cdJoin CDeck.empty
  | k + 1, xs =>
    match xs with
    | [] => CDeck.empty
    | [x] => x
    | _ => cdJoinTreeGo k (cdPairJoin xs)

def cdJoinTree (xs : List CDeck) : CDeck := cdJoinTreeGo 14 xs

private theorem cdPairJoin_present {G : SimpleGraph V} {m : ℕ} :
    ∀ (xs : List CDeck) (D : CDeck), D ∈ xs → PresentCols G m D →
      ∃ E ∈ cdPairJoin xs, PresentCols G m E
  | [], _, hmem, _ => by simp at hmem
  | [x], D, hmem, hp => by
    simp only [List.mem_singleton] at hmem; subst hmem
    exact ⟨D, List.mem_singleton.mpr rfl, hp⟩
  | a :: b :: rest, D, hmem, hp => by
    rcases List.mem_cons.mp hmem with rfl | hmem1
    · exact ⟨cdJoin D b, List.mem_cons_self, hp.left b⟩
    · rcases List.mem_cons.mp hmem1 with rfl | hmem2
      · exact ⟨cdJoin a D, List.mem_cons_self, hp.right a⟩
      · obtain ⟨E, hE, hpE⟩ := cdPairJoin_present rest D hmem2 hp
        exact ⟨E, List.mem_cons_of_mem _ hE, hpE⟩

private theorem cdFoldl_present {G : SimpleGraph V} {m : ℕ} :
    ∀ (xs : List CDeck) (acc : CDeck),
      (PresentCols G m acc ∨ ∃ D ∈ xs, PresentCols G m D) →
      PresentCols G m (xs.foldl cdJoin acc)
  | [], acc, h => h.resolve_right (by rintro ⟨_, hm, _⟩; simp at hm)
  | x :: xs, acc, h => by
    simp only [List.foldl_cons]
    apply cdFoldl_present xs (cdJoin acc x)
    rcases h with ha | ⟨D, hmem, hp⟩
    · exact Or.inl (ha.left x)
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inl (hp.right acc)
      · exact Or.inr ⟨D, hrest, hp⟩

private theorem cdJoinTreeGo_present {G : SimpleGraph V} {m : ℕ} :
    ∀ (k : ℕ) (xs : List CDeck) (D : CDeck), D ∈ xs → PresentCols G m D →
      PresentCols G m (cdJoinTreeGo k xs)
  | 0, xs, D, hmem, hp => cdFoldl_present xs CDeck.empty (Or.inr ⟨D, hmem, hp⟩)
  | k + 1, xs, D, hmem, hp => by
    cases xs with
    | nil => simp at hmem
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at hmem; subst hmem; exact hp
      | cons b rest' =>
        obtain ⟨E, hE, hpE⟩ := cdPairJoin_present (a :: b :: rest') D hmem hp
        exact cdJoinTreeGo_present k _ E hE hpE

theorem PresentCols.of_joinTree {G : SimpleGraph V} {m : ℕ} {xs : List CDeck} {D : CDeck}
    (hmem : D ∈ xs) (hp : PresentCols G m D) : PresentCols G m (cdJoinTree xs) :=
  cdJoinTreeGo_present 14 xs D hmem hp

private theorem cdPairJoin_covers {m d : ℕ} {f : ℕ → ℕ} :
    ∀ (xs : List CDeck) (D : CDeck), D ∈ xs → CoversDP m d D f →
      ∃ E ∈ cdPairJoin xs, CoversDP m d E f
  | [], _, hmem, _ => by simp at hmem
  | [x], D, hmem, hp => by
    simp only [List.mem_singleton] at hmem; subst hmem
    exact ⟨D, List.mem_singleton.mpr rfl, hp⟩
  | a :: b :: rest, D, hmem, hp => by
    rcases List.mem_cons.mp hmem with rfl | hmem1
    · exact ⟨cdJoin D b, List.mem_cons_self, hp.left b⟩
    · rcases List.mem_cons.mp hmem1 with rfl | hmem2
      · exact ⟨cdJoin a D, List.mem_cons_self, hp.right a⟩
      · obtain ⟨E, hE, hpE⟩ := cdPairJoin_covers rest D hmem2 hp
        exact ⟨E, List.mem_cons_of_mem _ hE, hpE⟩

private theorem cdFoldl_covers {m d : ℕ} {f : ℕ → ℕ} :
    ∀ (xs : List CDeck) (acc : CDeck),
      (CoversDP m d acc f ∨ ∃ D ∈ xs, CoversDP m d D f) →
      CoversDP m d (xs.foldl cdJoin acc) f
  | [], acc, h => h.resolve_right (by rintro ⟨_, hm, _⟩; simp at hm)
  | x :: xs, acc, h => by
    simp only [List.foldl_cons]
    apply cdFoldl_covers xs (cdJoin acc x)
    rcases h with ha | ⟨D, hmem, hp⟩
    · exact Or.inl (ha.left x)
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inl (hp.right acc)
      · exact Or.inr ⟨D, hrest, hp⟩

private theorem cdJoinTreeGo_covers {m d : ℕ} {f : ℕ → ℕ} :
    ∀ (k : ℕ) (xs : List CDeck) (D : CDeck), D ∈ xs → CoversDP m d D f →
      CoversDP m d (cdJoinTreeGo k xs) f
  | 0, xs, D, hmem, hp => cdFoldl_covers xs CDeck.empty (Or.inr ⟨D, hmem, hp⟩)
  | k + 1, xs, D, hmem, hp => by
    cases xs with
    | nil => simp at hmem
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at hmem; subst hmem; exact hp
      | cons b rest' =>
        obtain ⟨E, hE, hpE⟩ := cdPairJoin_covers (a :: b :: rest') D hmem hp
        exact cdJoinTreeGo_covers k _ E hE hpE

def wordsDPFast (cs : List ℕ) : ℕ → CDeck
  | 0 => if cs.isEmpty then CDeck.empty else ⟨1, M8.zero⟩
  | d + 1 => cdJoinTree (List.zipWith cdTakeHead cs (wordsDPList cs d))

theorem wordsDPFast_covers {m d : ℕ} {cs : List ℕ} {f : ℕ → ℕ}
    (hm : m ≤ 8) (hd : d ≤ 8)
    (hsort : cs.Pairwise (· > ·))
    (hmem : ∀ j < d, f j ∈ cs)
    (hord : ∀ i j, i < j → j < d → f j ≤ f i)
    (hne : cs ≠ []) :
    CoversDP m d (wordsDPFast cs d) f := by
  cases d with
  | zero =>
    unfold wordsDPFast
    cases cs with
    | nil => exact (hne rfl).elim
    | cons _ _ => exact ⟨0, Nat.zero_lt_one, fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ d =>
    unfold wordsDPFast
    have hf0 : f 0 ∈ cs := hmem 0 (Nat.zero_lt_succ d)
    obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hf0
    have hplen : (wordsDPList cs d).length = cs.length := wordsDPList_length cs d
    have hdrop_eq := wordsDPList_drop d cs k
    have hcs_drop_ne : cs.drop k ≠ [] := by
      intro he; have := congrArg List.length he; simp at this; omega
    have hsort_drop : (cs.drop k).Pairwise (· > ·) := hsort.drop
    have hmem_drop : ∀ j < d, f (j + 1) ∈ cs.drop k := by
      intro j hj
      obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp (hmem (j + 1) (Nat.succ_lt_succ hj))
      have hle : k ≤ idx := by
        by_contra hlt
        have hgt : cs[idx] > cs[k] := List.pairwise_iff_getElem.mp hsort idx k hidx hk (Nat.lt_of_not_ge hlt)
        have hord0 := hord 0 (j + 1) (Nat.zero_lt_succ j) (Nat.succ_lt_succ hj)
        rw [hval, hck] at hgt; omega
      rw [List.mem_iff_getElem]
      refine ⟨idx - k, by simp; omega, ?_⟩
      simp [Nat.add_sub_cancel' hle, hval]
    have hcov_drop := wordsDPList_head_covers m hm d (by omega) (cs.drop k) (fun j => f (j + 1))
      hsort_drop hmem_drop (fun i j hij hj => hord (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)) hcs_drop_ne
    rw [← hdrop_eq] at hcov_drop
    have hk_p : k < (wordsDPList cs d).length := hplen.symm ▸ hk
    have hdrop_cons : (wordsDPList cs d).drop k = (wordsDPList cs d)[k]'hk_p :: (wordsDPList cs d).drop (k + 1) :=
      List.drop_eq_getElem_cons hk_p
    rw [hdrop_cons] at hcov_drop
    have hprep : CoversDP m (d + 1) (cdTakeHead (cs[k]'hk) ((wordsDPList cs d)[k]'hk_p)) f := by
      rw [hck]; exact CoversDP.prepend hm hd hcov_drop
    have hmem_zip : cdTakeHead (cs[k]'hk) ((wordsDPList cs d)[k]'hk_p) ∈ List.zipWith cdTakeHead cs (wordsDPList cs d) := by
      rw [List.mem_iff_getElem]
      refine ⟨k, by simp [hplen, hk], ?_⟩
      simp
    exact cdJoinTreeGo_covers 14 _ _ hmem_zip hprep

def gdPairJoin : List GDeck → List GDeck
  | [] => []
  | [x] => [x]
  | a :: b :: rest => gdJoin a b :: gdPairJoin rest

def gdJoinTreeGo : ℕ → List GDeck → GDeck
  | 0, xs => xs.foldl gdJoin GDeck.empty
  | k + 1, xs =>
    match xs with
    | [] => GDeck.empty
    | [x] => x
    | _ => gdJoinTreeGo k (gdPairJoin xs)

def gdJoinTree (xs : List GDeck) : GDeck := gdJoinTreeGo 14 xs

def GDeck.slice (D : GDeck) (start len : ℕ) : GDeck :=
  let w := min len (D.width - start)
  if w = 0 then GDeck.empty
  else
    let mask := ones w
    ⟨w, m13map (fun x => if x = 0 then 0 else fsL (fsSR x start) mask) D.cells⟩

theorem gdSlice_width (D : GDeck) (start len : ℕ) :
    (D.slice start len).width = min len (D.width - start) := by
  unfold GDeck.slice
  by_cases hw : min len (D.width - start) = 0
  · rw [ite_eq_left hw, hw]; rfl
  · rw [ite_eq_right hw]

theorem gdSlice_bit (D : GDeck) (start len : ℕ) {h : ℕ} (hh : h < min len (D.width - start)) (i j : ℕ) :
    (m13get (D.slice start len).cells i j).testBit h = (m13get D.cells i j).testBit (start + h) := by
  have hne : min len (D.width - start) ≠ 0 := by omega
  unfold GDeck.slice
  rw [ite_eq_right hne]
  dsimp only
  rw [m13get_map]
  by_cases hz : m13get D.cells i j = 0
  · rw [ite_eq_left hz, hz]; simp
  · rw [ite_eq_right hz, natLand_tb, ones_bit.mpr hh, Bool.and_true]
    exact Nat.testBit_shiftRight _

def noTriFrontM8 (full m a : ℕ) (cells : M8) : ℕ :=
  let b := 12 - m
  let allA := (fsSL 1 m) - 1
  let aRows : R8 := R8T.ofFn fun i => aRowMask m a i
  let aab := anyB (fun i =>
    let ri := aRows.get i
    anyB (fun j =>
      let miss := fsX allA (fsO ri (aRows.get j))
      let missL := (List.range m).filter fun x => miss.testBit x
      anyB (fun t =>
        let covA := andOverList full (fun x => m8get cells x t) missL
        let covB := allB full (fun s => if s == t then full else fsO (m8get cells i s) (m8get cells j s)) b
        fsL covA covB) b) i) m
  let abb := anyB (fun i =>
    let miss := fsX allA (aRows.get i)
    let missL := (List.range m).filter fun x => miss.testBit x
    anyB (fun t1 =>
      anyB (fun t2 =>
        let covA := andOverList full (fun x => fsO (m8get cells x t1) (m8get cells x t2)) missL
        let covB := allB full (fun s => if s == t1 || s == t2 then full else m8get cells i s) b
        fsL covA covB) t1) b) m
  fsX full (fsO aab abb)

theorem noTriFrontM8_bit {G : SimpleGraph V} {m a full h : ℕ} {cells : M8}
    (hf : full.testBit h = true) (hm : m ≤ 8) (hg : Robust G) (hn : Normal G m)
    (ha : KnownA G m a) (hc : CarriesCols G m cells h) :
    (noTriFrontM8 full m a cells).testBit h = true := by
  unfold noTriFrontM8
  set b := 12 - m
  set allA := (fsSL 1 m) - 1
  set aRows : R8 := R8T.ofFn fun i => aRowMask m a i
  have haRow_cvr (u v : V) (hu : u.val < m) (hv : v.val < m) :
      (aRows.get u.val).testBit v.val = true ↔ Cvr G u v := by
    have hr : aRows.get u.val = aRowMask m a u.val := R8T.get_ofFn _ (by omega)
    rw [hr, aRowMask_testBit, decide_eq_true hv, Bool.true_and]
    exact ha.aCell_iff hu hv
  rw [natNeg_bit hf]
  intro hor
  rw [natLor_bit] at hor
  rcases hor with haab | habb
  · rw [anyB_bit] at haab; obtain ⟨i, hi, haab⟩ := haab
    rw [anyB_bit] at haab; obtain ⟨j, hj, haab⟩ := haab
    rw [anyB_bit] at haab; obtain ⟨t, ht, hcov⟩ := haab
    rw [natLand_bit, andOverList_bit hf, allB_bit hf] at hcov
    obtain ⟨hcovA, hcovB⟩ := hcov
    let vi : V := ⟨i, by omega⟩
    let vj : V := ⟨j, by omega⟩
    let vt : V := ⟨m + t, by omega⟩
    obtain ⟨z, hzi, hzj, hzt⟩ := hg vi vj vt
    by_cases hzm : z.val < m
    · have hni : (aRows.get i).testBit z.val = false :=
        Bool.eq_false_iff.mpr fun ht => hzi ((haRow_cvr vi z hi hzm).mp ht)
      have hnj : (aRows.get j).testBit z.val = false :=
        Bool.eq_false_iff.mpr fun ht => hzj ((haRow_cvr vj z (by change j < m; omega) hzm).mp ht)
      have hmiss : z.val ∈ (List.range m).filter fun x => (fsX allA (fsO (aRows.get i) (aRows.get j))).testBit x := by
        rw [List.mem_filter]
        refine ⟨List.mem_range.mpr hzm, ?_⟩
        rw [natXor_tb, allA_testBit, decide_eq_true hzm, natLor_tb, hni, hnj]; rfl
      have hct := hcovA z.val hmiss
      have hcv := (hc z vt hzm (by change m ≤ m + t; omega) (by change m + t < 12; omega)).mp (by simpa [vt, Nat.add_sub_cancel_left] using hct)
      exact hzt (cvr_comm.mp hcv)
    · by_cases hz12 : z.val < 12
      · let s := z.val - m
        have hs : s < b := by omega
        have hzeq : (⟨m + s, by omega⟩ : V) = z := Fin.ext (by change m + (z.val - m) = z.val; omega)
        by_cases hst : s = t
        · have hz_eq : z = vt := Fin.ext (by dsimp [vt, s] at hst ⊢; omega)
          exact hzt (hz_eq ▸ Or.inl rfl)
        · have hcb := hcovB s hs
          rw [ite_eq_right (by simp [hst]), natLor_bit] at hcb
          rcases hcb with h1 | h2
          · exact hzi ((hc vi z hi (by omega) hz12).mp h1)
          · exact hzj ((hc vj z (by change j < m; omega) (by omega) hz12).mp h2)
      · have hz_eq : z = 12 := Fin.ext (by omega)
        subst hz_eq
        exact hzt (cvr_comm.mp ((hn.root vt).mpr (by change m ≤ m + t; omega)))
  · rw [anyB_bit] at habb; obtain ⟨i, hi, habb⟩ := habb
    rw [anyB_bit] at habb; obtain ⟨t1, ht1, habb⟩ := habb
    rw [anyB_bit] at habb; obtain ⟨t2, ht2, hcov⟩ := habb
    rw [natLand_bit, andOverList_bit hf, allB_bit hf] at hcov
    obtain ⟨hcovA, hcovB⟩ := hcov
    let vi : V := ⟨i, by omega⟩
    let vt1 : V := ⟨m + t1, by omega⟩
    let vt2 : V := ⟨m + t2, by omega⟩
    obtain ⟨z, hzi, hzt1, hzt2⟩ := hg vi vt1 vt2
    by_cases hzm : z.val < m
    · have hni : (aRows.get i).testBit z.val = false :=
        Bool.eq_false_iff.mpr fun ht => hzi ((haRow_cvr vi z hi hzm).mp ht)
      have hmiss : z.val ∈ (List.range m).filter fun x => (fsX allA (aRows.get i)).testBit x := by
        rw [List.mem_filter]
        refine ⟨List.mem_range.mpr hzm, ?_⟩
        rw [natXor_tb, allA_testBit, decide_eq_true hzm, hni]; rfl
      have hct := hcovA z.val hmiss
      rw [natLor_bit] at hct
      rcases hct with h1 | h2
      · exact hzt1 (cvr_comm.mp ((hc z vt1 hzm (by change m ≤ m + t1; omega) (by change m + t1 < 12; omega)).mp (by simpa [vt1, Nat.add_sub_cancel_left] using h1)))
      · exact hzt2 (cvr_comm.mp ((hc z vt2 hzm (by change m ≤ m + t2; omega) (by change m + t2 < 12; omega)).mp (by simpa [vt2, Nat.add_sub_cancel_left] using h2)))
    · by_cases hz12 : z.val < 12
      · let s := z.val - m
        have hs : s < b := by omega
        have hzeq : (⟨m + s, by omega⟩ : V) = z := Fin.ext (by change m + (z.val - m) = z.val; omega)
        by_cases hst : s = t1 ∨ s = t2
        · rcases hst with rfl | rfl
          · exact hzt1 (hzeq ▸ Or.inl rfl)
          · exact hzt2 (hzeq ▸ Or.inl rfl)
        · have hcb := hcovB s hs
          have hne : ¬ ((s == t1 || s == t2) = true) := by
            simp only [Bool.or_eq_true, beq_iff_eq]; exact hst
          rw [ite_eq_right hne] at hcb
          exact hzi ((hc vi z hi (by omega) hz12).mp hcb)
      · have hz_eq : z = 12 := Fin.ext (by omega)
        subst hz_eq
        exact hzt1 (cvr_comm.mp ((hn.root vt1).mpr (by change m ≤ m + t1; omega)))

end Vizing13

end
