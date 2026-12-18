import Conjectures.MolsTen.UuTargetKleinFour.Model
import Conjectures.MolsTen.UuTargetKleinFour.IsoFormula

namespace KTen

namespace Top

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 2000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
theorem pair_mem : ∀ a b : Un, a ≠ b → ∀ c : Un, a ≠ c → b ≠ c → ∀ d : Un, a ≠ d → b ≠ d → c ≠ d →
    ∀ x : Un, x ≠ a → x ≠ b → x ≠ c → x ≠ d → ∀ y : Un, y ≠ a → y ≠ b → y ≠ c → y ≠ d → x ≠ y →
    (x.val,y.val) ∈ pair a.val b.val c.val d.val := by decide +kernel

def slot (h : Mark) (i : Mark) : Place :=
  ⟨point h.val i.val, by fin_cases h <;> fin_cases i <;> decide⟩

theorem on_top : ∀ h i : Mark, onLine h false (slot h i) := by
  unfold onLine
  decide +kernel

theorem apart : ∀ h i j : Mark, i ≠ j → slot h i ≠ slot h j ∧
    (row (slot h i) = row (slot h j) ∨ column (slot h i) = column (slot h j)) := by
  decide +kernel

theorem choice_mem (w : Packed) (hw : Legal (decode w)) (a : Ax) (h : Mark)
    (x y : Un) (hx : Fresh (decode w) a h false x) (hy : Fresh (decode w) a h false y)
    (hne : x ≠ y) :
    (x.val,y.val) ∈ choices (coord w a) h.val := by
  let q := fun i => decode w a (slot h i)
  have hh (i j : Mark) (hij : i ≠ j) : q i ≠ q j := by
    intro he
    obtain ⟨hn,hs⟩ := apart h i j hij
    obtain ⟨hr,hc⟩ := hw.2.1 _ _ _ hn he
    exact hs.elim hr hc
  exact pair_mem (q 0) (q 1) (hh _ _ (by decide)) (q 2) (hh _ _ (by decide)) (hh _ _ (by decide))
    (q 3) (hh _ _ (by decide)) (hh _ _ (by decide)) (hh _ _ (by decide)) x
    (hx _ (on_top h 0)) (hx _ (on_top h 1)) (hx _ (on_top h 2)) (hx _ (on_top h 3))
    y (hy _ (on_top h 0)) (hy _ (on_top h 1)) (hy _ (on_top h 2)) (hy _ (on_top h 3)) hne

def label (e : Edge) : Nat := 6 * e.1.val + e.2.val
def codes (v : Ax → Edge) : Packed := (label (v 0), label (v 1), label (v 2))

theorem label_lt (e : Edge) : label e < 36 := by unfold label; omega
theorem label_ne {e d : Edge} (h : e ≠ d) : label e ≠ label d := by
  intro he
  apply h
  unfold label at he
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem mask_disjoint (u v : Ax → Edge) (h : ∀ i, u i ≠ v i) :
    mask (codes u) &&& mask (codes v) = 0 := by
  have h0 := label_ne (h 0)
  have h1 := label_ne (h 1)
  have h2 := label_ne (h 2)
  have hx0 := label_lt (u 0)
  have hx1 := label_lt (u 1)
  have hx2 := label_lt (u 2)
  have hy0 := label_lt (v 0)
  have hy1 := label_lt (v 1)
  have hy2 := label_lt (v 2)
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [codes,mask,bit,Nat.lor_eq,Nat.shiftLeft_eq',Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hint
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq] at hint
  omega

def links (f : FMap) (p : Place) : Ax → Edge := fun a => (f (a+1) p,f (a+2) p)

theorem blocked_eq (f : Packed) (p : Place) :
    blocked f p.val = mask (codes (links (decode f) p)) := by rfl

def core (t : TMap) (h : Mark) (a : Ax) := t a h

theorem barred (f : Packed) {t : TMap} {c : ColMap} (ht : Paint (decode f) t c)
    (h : Mark) : banned f &&& mask (codes (core t h)) = 0 := by
  have hf (p : Place) : blocked f p.val &&& mask (codes (core t h)) = 0 := by
    rw [blocked_eq]
    apply mask_disjoint
    intro a hq
    have hv : c a (t a h) = 4 := (ht.missing _ _).mpr ⟨p,hq.symm⟩
    rw [ht.tint a h] at hv
    omega
  unfold banned
  have hh : ∀ i ∈ List.range 12, i < 12 := by simp
  generalize List.range 12 = l at *
  induction l with
  | nil => simp
  | cons i is ih =>
    rw [List.foldr_cons,Nat.lor_eq,Nat.and_or_distrib_right]
    have hi := hf ⟨i,hh _ (by simp)⟩
    rw [hi,ih (fun a ha => hh a (List.mem_cons_of_mem _ ha)),Nat.or_zero]

theorem avoid (f : Packed) {t : TMap} {c : ColMap} (ht : Paint (decode f) t c)
    (i j : Mark) (hn : i ≠ j) :
    mask (codes (core t i)) &&& mask (codes (core t j)) = 0 := by
  apply mask_disjoint
  intro a h
  apply hn
  apply Fin.ext
  rw [← ht.tint a i,← ht.tint a j]
  exact congrArg _ h

def sel (t : TMap) (h : Mark) : Packed × Nat :=
  (codes (core t h),mask (codes (core t h)))

theorem picks_mem (f : Packed) (hf : Legal (decode f)) {t : TMap} {c : ColMap}
    (ht : Paint (decode f) t c) (h : Mark) : sel t h ∈ picks f (banned f) h.val := by
  have h0 := choice_mem f hf 0 h (t 2 h).1 (t 1 h).2 (ht.left 2 h) (ht.right 1 h)
    (Ne.symm (ht.apart 1 h))
  have h1 := choice_mem f hf 1 h (t 0 h).1 (t 2 h).2 (ht.left 0 h) (ht.right 2 h)
    (Ne.symm (ht.apart 2 h))
  have h2 := choice_mem f hf 2 h (t 1 h).1 (t 0 h).2 (ht.left 1 h) (ht.right 0 h)
    (Ne.symm (ht.apart 0 h))
  refine List.mem_flatMap.mpr ⟨_,h0,List.mem_flatMap.mpr ⟨_,h1,List.mem_flatMap.mpr ⟨_,h2,?_⟩⟩⟩
  change sel t h ∈ if banned f &&& mask (codes (core t h)) == 0 then [sel t h] else []
  rw [barred f ht h]
  simp

theorem lists_mem (f : Packed) (hf : Legal (decode f)) {t : TMap} {c : ColMap}
    (ht : Paint (decode f) t c) :
    assemble (sel t 0).1 (sel t 1).1 (sel t 2).1 (sel t 3).1 ∈ tops f := by
  have h01 := avoid f ht 0 1 (by decide)
  have h02 := avoid f ht 0 2 (by decide)
  have h12 := avoid f ht 1 2 (by decide)
  have h03 := avoid f ht 0 3 (by decide)
  have h13 := avoid f ht 1 3 (by decide)
  have h23 := avoid f ht 2 3 (by decide)
  refine List.mem_flatMap.mpr ⟨_,picks_mem f hf ht 0, List.mem_flatMap.mpr ⟨_,picks_mem f hf ht 1,?_⟩⟩
  simp only [sel,Nat.land_eq,Nat.lor_eq,h01,beq_self_eq_true,ite_true]
  refine List.mem_flatMap.mpr ⟨_,picks_mem f hf ht 2,?_⟩
  simp only [sel,Nat.and_or_distrib_right,h02,h12,Nat.or_zero,beq_self_eq_true,ite_true]
  refine List.mem_flatMap.mpr ⟨_,picks_mem f hf ht 3,?_⟩
  simp only [sel,h03,h13,h23,Nat.or_zero,beq_self_eq_true,ite_true,
    List.mem_singleton]

theorem digit (t : TMap) (a : Ax) (h : Mark) :
    Nat.land (Nat.shiftRight
      (word (label (t a 0)) (label (t a 1)) (label (t a 2)) (label (t a 3))) (6*h.val)) 63 =
      label (t a h) := by
  have h0 := label_lt (t a 0)
  have h1 := label_lt (t a 1)
  have h2 := label_lt (t a 2)
  have h3 := label_lt (t a 3)
  rw [Nat.land_eq,Nat.shiftRight_eq',Nat.shiftRight_eq_div_pow,show (63:Nat)=2^6-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  unfold word
  have hh : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by fin_cases h <;> decide
  rcases hh with rfl|rfl|rfl|rfl <;>
    simp only [Fin.val_zero,Fin.val_one,show (2 : Mark).val = 2 by rfl,
      show (3 : Mark).val = 3 by rfl,Nat.reduceMul,
      Nat.mul_zero,Nat.mul_one,Nat.reducePow,Nat.div_one] <;> omega

theorem read_assembled (t : TMap) :
    readT (assemble (sel t 0).1 (sel t 1).1 (sel t 2).1 (sel t 3).1) = t := by
  funext a h
  have he : coord (assemble (sel t 0).1 (sel t 1).1 (sel t 2).1 (sel t 3).1) a =
      word (label (t a 0)) (label (t a 1)) (label (t a 2)) (label (t a 3)) := by
    fin_cases a <;> rfl
  unfold readT
  rw [he,digit]
  apply Prod.ext
  · apply Fin.ext
    change (label (t a h) / 6) % 6 = (t a h).1.val
    unfold label
    omega
  · apply Fin.ext
    change label (t a h) % 6 = (t a h).2.val
    unfold label
    omega

end Top

theorem tops_complete (f : Packed) (t : TMap) (c : ColMap) :
    Legal (decode f) → Paint (decode f) t c → ∃ u ∈ tops f, readT u = t := by
  intro hf ht
  exact ⟨_,Top.lists_mem f hf ht, Top.read_assembled t⟩

end KTen

