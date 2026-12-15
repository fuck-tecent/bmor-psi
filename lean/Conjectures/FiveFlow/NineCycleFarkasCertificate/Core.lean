import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Conjectures.FiveFlow.NineCycleFarkasCertificate.Lit

namespace Conjectures.FiveFlow.NineCycleFarkasCertificateAux

open scoped Classical

abbrev K5 := ZMod 5

lemma k5_mul_ne_zero {x y : K5} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  revert x y hx hy; decide

lemma k5_mul_left_cancel {s x y : K5} (hs : s ≠ 0) (h : s * x = s * y) : x = y := by
  revert s x y hs h; decide

lemma sum_finK {α : Type} [AddCommMonoid α] (f : Fin 9 → α) :
    (∑ i : Fin 9, f i) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

lemma nbeq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  simp [Nat.beq_eq]

lemma nbeq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, nbeq_true]

lemma testBit_nland (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

lemma testBit_nlor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

lemma nshr_zero (a : ℕ) : Nat.shiftRight a 0 = a := Nat.shiftRight_zero

lemma nshl_one (k : ℕ) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k
  rw [Nat.shiftLeft_eq, one_mul]

lemma testBit_nshr (a k i : ℕ) : (Nat.shiftRight a k).testBit i = a.testBit (k + i) := by
  change (a >>> k).testBit i = a.testBit (k + i)
  rw [Nat.testBit_shiftRight]

lemma testBit_nshl (a k i : ℕ) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _
  rw [Nat.testBit_shiftLeft]

lemma testBit_two_pow_sub_one (n i : ℕ) : (2 ^ n - 1).testBit i = decide (i < n) := by
  rw [Nat.testBit_two_pow_sub_one]

lemma land_two_pow_zero (a k : ℕ) : Nat.beq (Nat.land a (2 ^ k)) 0 = !(a.testBit k) := by
  cases h : a.testBit k
  · simp only [Bool.not_false, nbeq_true]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_nland, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : k = j
    · subst hj; simp [h]
    · simp [hj]
  · simp only [Bool.not_true, nbeq_false]
    intro h0
    have := congrArg (fun n => n.testBit k) h0
    rw [testBit_nland, Nat.testBit_two_pow, h, Nat.zero_testBit] at this
    simp at this

lemma testBit_add_of_disj : ∀ (a b : ℕ),
    (∀ k, a.testBit k = true → b.testBit k = false) →
    ∀ k, (a + b).testBit k = (a.testBit k || b.testBit k) := by
  intro a b hdisj k
  induction k generalizing a b with
  | zero =>
    simp only [Nat.testBit_zero]
    have h0 := hdisj 0
    simp only [Nat.testBit_zero] at h0
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · have : (a + b) % 2 = 0 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 1 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 1 := by omega
      simp [ha, hb, this]
    · have h1 : decide (a % 2 = 1) = true := by simp [ha]
      have h2 := h0 h1
      simp [hb] at h2
  | succ k ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h0 := hdisj 0
    simp only [Nat.testBit_zero] at h0
    have hmod : a % 2 + b % 2 < 2 := by
      by_cases ha : a % 2 = 1
      · have hb := h0 (by simp [ha]); simp at hb; omega
      · omega
    have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
    rw [hdiv]
    apply ih
    intro j hj
    have := hdisj (j + 1)
    rw [Nat.testBit_succ, Nat.testBit_succ] at this
    exact this hj

def fCnt : ℕ → K5 → ℤ
  | 0, t => if t = 0 then 1 else 0
  | m + 1, t => fCnt m (t - 1) + fCnt m (t - 2) + fCnt m (t - 3) + fCnt m (t - 4)

lemma sum_nz_fin (m : ℕ) : ∀ t : K5,
    (∑ a : Fin m → K5, if (∀ i, a i ≠ 0) ∧ (∑ i, a i) = t then (1 : ℤ) else 0) = fCnt m t := by
  induction m with
  | zero =>
    intro t
    have huniq : (Finset.univ : Finset (Fin 0 → K5)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
    rw [huniq, Finset.sum_singleton]; simp [fCnt, eq_comm]
  | succ m ih =>
    intro t
    let e : (K5 × (Fin m → K5)) ≃ (Fin (m + 1) → K5) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨x, f⟩ => by ext <;> simp
        right_inv := fun g => by funext i; refine Fin.cases (by simp) (fun j => by simp) i }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep : ∀ x : K5,
        (∑ f : Fin m → K5,
          if (∀ i : Fin (m + 1), e (x, f) i ≠ 0) ∧ (∑ i : Fin (m + 1), e (x, f) i) = t
          then (1 : ℤ) else 0) =
        if x ≠ 0 then fCnt m (t - x) else 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        apply Finset.sum_eq_zero; intro f _
        rw [ite_eq_right]; rintro ⟨hall, _⟩; have h0 := hall 0; simp [e] at h0
      · simp only [ne_eq, hx, not_false_eq_true, ↓reduceIte]
        rw [← ih (t - x)]
        apply Finset.sum_congr rfl; intro f _
        have hiff : ((∀ i : Fin (m + 1), e (x, f) i ≠ 0) ∧ (∑ i : Fin (m + 1), e (x, f) i) = t) ↔
            ((∀ i : Fin m, f i ≠ 0) ∧ (∑ i : Fin m, f i) = t - x) := by
          constructor
          · rintro ⟨hall, hsum⟩
            refine ⟨fun i => by simpa [e] using hall i.succ, ?_⟩
            rw [Fin.sum_univ_succ] at hsum
            have h0 : e (x, f) 0 = x := by simp [e]
            have hs : ∀ i : Fin m, e (x, f) i.succ = f i := fun i => by simp [e]
            simp only [h0, hs] at hsum; rw [← hsum]; abel
          · rintro ⟨hall, hsum⟩
            refine ⟨fun i => Fin.cases (by simpa [e] using hx) (fun j => by simpa [e] using hall j) i, ?_⟩
            rw [Fin.sum_univ_succ]
            have h0 : e (x, f) 0 = x := by simp [e]
            have hs : ∀ i : Fin m, e (x, f) i.succ = f i := fun i => by simp [e]
            simp only [h0, hs, hsum]; abel
        simp only [hiff]
    simp_rw [hstep]
    let e5 : Fin 5 ≃ K5 := Equiv.refl (Fin 5)
    rw [← Equiv.sum_comp e5, Fin.sum_univ_five]
    have h0 : ¬ (e5 0) ≠ 0 := by decide
    have h1 : (e5 1) ≠ 0 := by decide
    have h2 : (e5 2) ≠ 0 := by decide
    have h3 : (e5 3) ≠ 0 := by decide
    have h4 : (e5 4) ≠ 0 := by decide
    rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, zero_add]
    rfl

def fPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => let p := fPair m; (4 * p.2, p.1 + 3 * p.2)

lemma fCnt_eq_fPair (m : ℕ) : ∀ t : K5,
    fCnt m t = if t = 0 then (fPair m).1 else (fPair m).2 := by
  induction m with
  | zero => intro t; rfl
  | succ m ih =>
    intro t
    simp only [fCnt, ih, fPair]
    rcases (by revert t; decide : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
    · simp only [show (0 : K5) - 1 ≠ 0 by decide, show (0 : K5) - 2 ≠ 0 by decide,
        show (0 : K5) - 3 ≠ 0 by decide, show (0 : K5) - 4 ≠ 0 by decide, ↓reduceIte]; ring
    · simp only [show (1 : K5) - 1 = 0 by decide, show (1 : K5) - 2 ≠ 0 by decide,
        show (1 : K5) - 3 ≠ 0 by decide, show (1 : K5) - 4 ≠ 0 by decide,
        show (1 : K5) ≠ 0 by decide, ↓reduceIte]; ring
    · simp only [show (2 : K5) - 1 ≠ 0 by decide, show (2 : K5) - 2 = 0 by decide,
        show (2 : K5) - 3 ≠ 0 by decide, show (2 : K5) - 4 ≠ 0 by decide,
        show (2 : K5) ≠ 0 by decide, ↓reduceIte]; ring
    · simp only [show (3 : K5) - 1 ≠ 0 by decide, show (3 : K5) - 2 ≠ 0 by decide,
        show (3 : K5) - 3 = 0 by decide, show (3 : K5) - 4 ≠ 0 by decide,
        show (3 : K5) ≠ 0 by decide, ↓reduceIte]; ring
    · simp only [show (4 : K5) - 1 ≠ 0 by decide, show (4 : K5) - 2 ≠ 0 by decide,
        show (4 : K5) - 3 ≠ 0 by decide, show (4 : K5) - 4 = 0 by decide,
        show (4 : K5) ≠ 0 by decide, ↓reduceIte]; ring

lemma fCnt_zero_eq_nz0Count (m : ℕ) (hm : m ≤ 9) : fCnt m 0 = nz0Count m := by
  rw [fCnt_eq_fPair]; simp only [↓reduceIte]
  interval_cases m <;> rfl

lemma sum_nz0_subtype (B : Finset (Fin 9)) :
    (∑ f : B → K5, if (∀ i : B, f i ≠ 0) ∧ (∑ i : B, f i) = 0 then (1 : ℤ) else 0) =
      nz0Count B.card := by
  let eqB : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let e : (Fin B.card → K5) ≃ (B → K5) := Equiv.arrowCongr eqB.symm (Equiv.refl K5)
  rw [← Equiv.sum_comp e]
  have hcongr : ∀ a : Fin B.card → K5,
      ((∀ i : B, e a i ≠ 0) ∧ (∑ i : B, e a i) = 0) ↔
      ((∀ i : Fin B.card, a i ≠ 0) ∧ (∑ i : Fin B.card, a i) = 0) := by
    intro a
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => by simpa [e] using h1 (eqB.symm i), ?_⟩
      rw [← h2]; exact (Equiv.sum_comp eqB a).symm
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => by simpa [e] using h1 (eqB i), ?_⟩
      rw [← h2]; exact Equiv.sum_comp eqB a
  simp_rw [hcongr]
  rw [sum_nz_fin B.card 0, fCnt_zero_eq_nz0Count B.card (by simpa using Finset.card_le_univ B)]

def IsPart2 (P : Finset (Finset (Fin 9))) : Prop :=
  (∀ B ∈ P, 2 ≤ B.card) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  (∀ i : Fin 9, ∃ B ∈ P, i ∈ B)

def PartInd (P : Finset (Finset (Fin 9))) (a : Fin 9 → K5) : ℤ :=
  if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K5)) then (1 : ℤ) else (0 : ℤ)

def NZ0 (a : Fin 9 → K5) : Prop :=
  (∀ i : Fin 9, a i ≠ (0 : K5)) ∧ (∑ i : Fin 9, a i) = (0 : K5)

def PrefixCard (a : Fin 9 → K5) : ℕ :=
  ((Finset.univ : Finset (Fin 9)).image
    (fun i : Fin 9 => ∑ j : Fin 9, if j.val < i.val then a j else (0 : K5))).card

lemma part_biUnion_univ {P : Finset (Finset (Fin 9))} (hP : IsPart2 P) :
    P.biUnion id = Finset.univ := by
  ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]; exact hP.2.2 i

lemma sum_coe_eq_sum (B : Finset (Fin 9)) (a : Fin 9 → K5) :
    (∑ i : B, a i.1) = ∑ i ∈ B, a i := by
  rw [Finset.univ_eq_attach]; exact Finset.sum_attach B a

lemma sum_partInd_eq_prod (P : Finset (Finset (Fin 9))) (hP : IsPart2 P) :
    (∑ a : Fin 9 → K5, if NZ0 a then PartInd P a else (0 : ℤ)) =
      ∏ B ∈ P, nz0Count B.card := by
  have hprod : ∏ B ∈ P, nz0Count B.card =
      ∏ B : P, (∑ f : B.1 → K5, if (∀ i : B.1, f i ≠ 0) ∧ (∑ i : B.1, f i) = 0 then (1 : ℤ) else 0) := by
    rw [← Finset.prod_coe_sort P (fun B => nz0Count B.card)]
    exact Finset.prod_congr rfl fun B _ => (sum_nz0_subtype B.1).symm
  rw [hprod, Fintype.prod_sum]
  have huniq : ∀ i : Fin 9, ∃! B : P, i ∈ B.1 := by
    intro i
    obtain ⟨B, hBP, hiB⟩ := hP.2.2 i
    refine ⟨⟨B, hBP⟩, hiB, ?_⟩
    rintro ⟨C, hCP⟩ hiC
    apply Subtype.ext; by_contra hne
    exact Finset.disjoint_left.mp (hP.2.1 C hCP B hBP hne) hiC hiB
  let blkOf : Fin 9 → P := fun i => Classical.choose (huniq i)
  have hmem_blk : ∀ i : Fin 9, i ∈ (blkOf i).1 := fun i => (Classical.choose_spec (huniq i)).1
  have hblk_eq : ∀ (B : P) (i : Fin 9), i ∈ B.1 → blkOf i = B := fun B i hi =>
    ((Classical.choose_spec (huniq i)).2 B hi).symm
  let e : (Fin 9 → K5) ≃ (∀ B : P, B.1 → K5) :=
    { toFun := fun a B i => a i.1
      invFun := fun g i => g (blkOf i) ⟨i, hmem_blk i⟩
      left_inv := fun _ => rfl
      right_inv := fun g => by
        funext B ⟨i, hi⟩; have hbe : blkOf i = B := hblk_eq B i hi; cases hbe; rfl }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro a _
  have hsum_all : (∀ B ∈ P, ∑ i ∈ B, a i = 0) → ∑ i : Fin 9, a i = 0 := by
    intro hall
    have hdisj : (P : Set (Finset (Fin 9))).PairwiseDisjoint id := fun B hB C hC hne =>
      hP.2.1 B hB C hC hne
    rw [← part_biUnion_univ hP, Finset.sum_biUnion hdisj]
    exact Finset.sum_eq_zero fun B hB => hall B hB
  by_cases hcond : (∀ B : P, (∀ i : B.1, a i.1 ≠ 0) ∧ (∑ i : B.1, a i.1) = 0)
  · have hnz : NZ0 a := by
      refine ⟨fun i => (hcond (blkOf i)).1 ⟨i, hmem_blk i⟩, hsum_all fun B hB => ?_⟩
      rw [← sum_coe_eq_sum B a]; exact (hcond ⟨B, hB⟩).2
    have hpi : PartInd P a = 1 := by
      unfold PartInd; rw [ite_eq_left]; intro B hB; rw [← sum_coe_eq_sum B a]; exact (hcond ⟨B, hB⟩).2
    rw [ite_eq_left hnz, hpi]; symm; exact Finset.prod_eq_one fun B _ => ite_eq_left (hcond B)
  · have hleft : (if NZ0 a then PartInd P a else (0 : ℤ)) = 0 := by
      by_cases hnz : NZ0 a
      · rw [ite_eq_left hnz]; unfold PartInd; rw [ite_eq_right]
        intro hall; apply hcond; intro B
        refine ⟨fun i => hnz.1 i.1, ?_⟩; rw [sum_coe_eq_sum B.1 a]; exact hall B.1 B.2
      · rw [ite_eq_right hnz]
    rw [hleft]; symm; push Not at hcond; obtain ⟨B, hB⟩ := hcond
    apply Finset.prod_eq_zero (Finset.mem_univ B); rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hB h1 h2

def rotFun (sh : Fin 9) (i : Fin 9) : Fin 9 :=
  ⟨(i.val + sh.val) % 9, Nat.mod_lt _ (by decide)⟩

def rotInvFun (sh : Fin 9) (i : Fin 9) : Fin 9 :=
  ⟨(i.val + 9 - sh.val) % 9, Nat.mod_lt _ (by decide)⟩

def rotPerm (sh : Fin 9) : Equiv.Perm (Fin 9) where
  toFun := rotFun sh
  invFun := rotInvFun sh
  left_inv := fun i => Fin.ext (by simp only [rotFun, rotInvFun]; omega)
  right_inv := fun i => Fin.ext (by simp only [rotFun, rotInvFun]; omega)

def revFun (i : Fin 9) : Fin 9 := ⟨8 - i.val, by omega⟩

def revPerm : Equiv.Perm (Fin 9) where
  toFun := revFun
  invFun := revFun
  left_inv := fun i => Fin.ext (by simp only [revFun]; omega)
  right_inv := fun i => Fin.ext (by simp only [revFun]; omega)

def dihPerm (d : Fin 18) : Equiv.Perm (Fin 9) :=
  if h : d.val < 9 then rotPerm ⟨d.val, h⟩
  else (rotPerm ⟨d.val - 9, by omega⟩).trans revPerm

lemma dihPerm_inj (a b : Fin 18) (h : dihPerm a = dihPerm b) : a = b := by
  by_contra hne
  have : ∀ x y : Fin 18, x ≠ y → ∃ i : Fin 9, dihPerm x i ≠ dihPerm y i := by decide
  obtain ⟨i, hi⟩ := this a b hne
  exact hi (congrArg (fun p => p i) h)

def scaleOf (s : Fin 4) : K5 := ((s.val + 1 : ℕ) : K5)

lemma scaleOf_ne_zero (s : Fin 4) : scaleOf s ≠ 0 := by fin_cases s <;> decide

def actVec (d : Fin 18) (s : Fin 4) (a : Fin 9 → K5) : Fin 9 → K5 :=
  fun i => scaleOf s * a (dihPerm d i)

def dihVec (d : Fin 18) (a : Fin 9 → K5) : Fin 9 → K5 :=
  fun i => a (dihPerm d i)

lemma nz0_actVec {a : Fin 9 → K5} (ha : NZ0 a) (d : Fin 18) (s : Fin 4) : NZ0 (actVec d s a) := by
  refine ⟨fun i => k5_mul_ne_zero (scaleOf_ne_zero s) (ha.1 _), ?_⟩
  unfold actVec; rw [← Finset.mul_sum, Equiv.sum_comp (dihPerm d) a, ha.2, mul_zero]

lemma partInd_scale (P : Finset (Finset (Fin 9))) (s : Fin 4) (a : Fin 9 → K5) :
    PartInd P (fun i => scaleOf s * a i) = PartInd P a := by
  unfold PartInd
  have hiff : (∀ B ∈ P, (∑ i ∈ B, scaleOf s * a i) = 0) ↔ (∀ B ∈ P, (∑ i ∈ B, a i) = 0) := by
    constructor <;> intro h B hB
    · have h1 := h B hB; rw [← Finset.mul_sum] at h1
      exact k5_mul_left_cancel (scaleOf_ne_zero s) (h1.trans (mul_zero _).symm)
    · rw [← Finset.mul_sum, h B hB, mul_zero]
  simp only [hiff]

def prefSum (a : Fin 9 → K5) (i : Fin 9) : K5 :=
  ∑ j : Fin 9, if j.val < i.val then a j else (0 : K5)

lemma prefixCard_scale (s : Fin 4) (a : Fin 9 → K5) :
    PrefixCard (fun i => scaleOf s * a i) = PrefixCard a := by
  unfold PrefixCard
  have hfun : (fun i : Fin 9 => ∑ j : Fin 9, if j.val < i.val then scaleOf s * a j else (0 : K5)) =
      (fun x => scaleOf s * x) ∘ prefSum a := by
    funext i; simp only [Function.comp_apply, prefSum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [hfun, ← Finset.image_image]
  exact Finset.card_image_of_injective _ (fun _ _ hxy => k5_mul_left_cancel (scaleOf_ne_zero s) hxy)

lemma prefSum_rot (sh : Fin 9) (a : Fin 9 → K5) (hsum : ∑ j : Fin 9, a j = 0) (i : Fin 9) :
    prefSum (fun j => a (rotPerm sh j)) i = prefSum a (rotPerm sh i) - prefSum a sh := by
  apply eq_sub_of_add_eq; unfold prefSum
  have hre : (∑ j : Fin 9, if j.val < i.val then a (rotPerm sh j) else (0 : K5)) =
      ∑ m : Fin 9, if ((rotPerm sh).symm m).val < i.val then a m else (0 : K5) := by
    rw [← Equiv.sum_comp (rotPerm sh).symm]; apply Finset.sum_congr rfl; intro m _; simp
  rw [hre, ← Finset.sum_add_distrib]
  by_cases hlt : i.val + sh.val < 9
  · apply Finset.sum_congr rfl; intro m _
    have h1 : ((rotPerm sh).symm m).val = (m.val + 9 - sh.val) % 9 := rfl
    have h2 : (rotPerm sh i).val = i.val + sh.val := by change (i.val + sh.val) % 9 = i.val + sh.val; omega
    rw [h1, h2]
    by_cases hms : m.val < sh.val
    · have ha : ¬ (m.val + 9 - sh.val) % 9 < i.val := by omega
      have hb : m.val < i.val + sh.val := by omega
      simp [hms, ha, hb]
    · by_cases hmi : m.val < i.val + sh.val
      · have ha : (m.val + 9 - sh.val) % 9 < i.val := by omega
        simp [hms, ha, hmi]
      · have ha : ¬ (m.val + 9 - sh.val) % 9 < i.val := by omega
        simp [hms, ha, hmi]
  · have hEq : (∑ m : Fin 9, ((if ((rotPerm sh).symm m).val < i.val then a m else (0 : K5)) +
        (if m.val < sh.val then a m else (0 : K5)))) =
      ∑ m : Fin 9, (a m + if m.val < (rotPerm sh i).val then a m else (0 : K5)) := by
      apply Finset.sum_congr rfl; intro m _
      have h1 : ((rotPerm sh).symm m).val = (m.val + 9 - sh.val) % 9 := rfl
      have h2 : (rotPerm sh i).val = i.val + sh.val - 9 := by change (i.val + sh.val) % 9 = i.val + sh.val - 9; omega
      rw [h1, h2]
      by_cases hms : m.val < sh.val
      · by_cases hmi : m.val < i.val + sh.val - 9
        · have ha : (m.val + 9 - sh.val) % 9 < i.val := by omega
          simp [hms, ha, hmi]
        · have ha : ¬ (m.val + 9 - sh.val) % 9 < i.val := by omega
          simp [hms, ha, hmi]
      · have ha : (m.val + 9 - sh.val) % 9 < i.val := by omega
        have hmi : ¬ m.val < i.val + sh.val - 9 := by omega
        simp [hms, ha, hmi]
    rw [hEq, Finset.sum_add_distrib, hsum, zero_add]

lemma prefixCard_rot (sh : Fin 9) (a : Fin 9 → K5) (hsum : ∑ j : Fin 9, a j = 0) :
    PrefixCard (fun j => a (rotPerm sh j)) = PrefixCard a := by
  change ((Finset.univ : Finset (Fin 9)).image (prefSum (fun j => a (rotPerm sh j)))).card =
    ((Finset.univ : Finset (Fin 9)).image (prefSum a)).card
  have hfun : prefSum (fun j => a (rotPerm sh j)) = (fun x => x - prefSum a sh) ∘ prefSum a ∘ rotPerm sh :=
    funext (prefSum_rot sh a hsum)
  rw [hfun, ← Finset.image_image, ← Finset.image_image]
  have himg : Finset.image (rotPerm sh) Finset.univ = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨(rotPerm sh).symm x, (rotPerm sh).apply_symm_apply x⟩
  rw [himg]
  exact Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

def revIdx (i : Fin 9) : Fin 9 :=
  if h : i.val = 0 then 0 else ⟨9 - i.val, by omega⟩

lemma revIdx_invol (i : Fin 9) : revIdx (revIdx i) = i := by
  apply Fin.ext; unfold revIdx
  by_cases h : i.val = 0
  · simp [h]
  · have h1 : (9 - i.val) ≠ 0 := by omega
    simp [h, h1]; omega

lemma revIdx_bij : Function.Bijective revIdx :=
  ⟨fun x y h => by rw [← revIdx_invol x, ← revIdx_invol y, h], fun y => ⟨revIdx y, revIdx_invol y⟩⟩

lemma prefSum_rev (a : Fin 9 → K5) (hsum : ∑ j : Fin 9, a j = 0) (i : Fin 9) :
    prefSum (fun j => a (revPerm j)) i = -prefSum a (revIdx i) := by
  apply eq_neg_of_add_eq_zero_left; unfold prefSum
  have hre : (∑ j : Fin 9, if j.val < i.val then a (revPerm j) else (0 : K5)) =
      ∑ m : Fin 9, if (revPerm m).val < i.val then a m else (0 : K5) := by
    rw [← Equiv.sum_comp revPerm]; apply Finset.sum_congr rfl; intro m _
    have hrr : revPerm (revPerm m) = m := revPerm.left_inv m; rw [hrr]
  rw [hre, ← Finset.sum_add_distrib]
  by_cases hi : i.val = 0
  · apply Finset.sum_eq_zero; intro m _
    have hri : (revIdx i).val = 0 := by simp [revIdx, hi]
    rw [hri, hi]; simp
  · have hEq : (∑ m : Fin 9, ((if (revPerm m).val < i.val then a m else (0 : K5)) +
        (if m.val < (revIdx i).val then a m else (0 : K5)))) = ∑ m : Fin 9, a m := by
      apply Finset.sum_congr rfl; intro m _
      have h1 : (revPerm m).val = 8 - m.val := rfl
      have h2 : (revIdx i).val = 9 - i.val := by simp [revIdx, hi]
      rw [h1, h2]
      by_cases hm : m.val < 9 - i.val
      · have ha : ¬ 8 - m.val < i.val := by omega
        simp [hm, ha]
      · have ha : 8 - m.val < i.val := by omega
        simp [hm, ha]
    rw [hEq, hsum]

lemma prefixCard_rev (a : Fin 9 → K5) (hsum : ∑ j : Fin 9, a j = 0) :
    PrefixCard (fun j => a (revPerm j)) = PrefixCard a := by
  change ((Finset.univ : Finset (Fin 9)).image (prefSum (fun j => a (revPerm j)))).card =
    ((Finset.univ : Finset (Fin 9)).image (prefSum a)).card
  have hfun : prefSum (fun j => a (revPerm j)) = (fun x => -x) ∘ prefSum a ∘ revIdx :=
    funext (prefSum_rev a hsum)
  rw [hfun, ← Finset.image_image, ← Finset.image_image]
  have himg : Finset.image revIdx Finset.univ = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact revIdx_bij.2 x
  rw [himg]
  exact Finset.card_image_of_injective _ neg_injective

lemma prefixCard_dih (d : Fin 18) (a : Fin 9 → K5) (hsum : ∑ j : Fin 9, a j = 0) :
    PrefixCard (dihVec d a) = PrefixCard a := by
  unfold dihVec dihPerm
  split_ifs with h
  · exact prefixCard_rot ⟨d.val, h⟩ a hsum
  · have hsum_rev : ∑ j : Fin 9, a (revPerm j) = 0 := by rw [Equiv.sum_comp revPerm a, hsum]
    exact (prefixCard_rot ⟨d.val - 9, by omega⟩ (fun j => a (revPerm j)) hsum_rev).trans
      (prefixCard_rev a hsum)

lemma prefixCard_actVec (d : Fin 18) (s : Fin 4) (a : Fin 9 → K5) (hsum : ∑ j : Fin 9, a j = 0) :
    PrefixCard (actVec d s a) = PrefixCard a :=
  (prefixCard_scale s (dihVec d a)).trans (prefixCard_dih d a hsum)

def decVecNat (code : ℕ) (i : Fin 9) : ℕ :=
  ((code / (4 ^ (8 - i.val))) % 4) + 1

def decVec (code : ℕ) : Fin 9 → K5 :=
  fun i => (decVecNat code i : K5)

def yFun (a : Fin 9 → K5) : ℤ :=
  C_const + (witnessList.map fun p =>
    p.2 * (∑ d : Fin 18, ∑ s : Fin 4, if actVec d s (decVec p.1) = a then (1 : ℤ) else 0)).sum

lemma checkVecExt_sound (code : ℕ) (h : checkVecExt code = true) :
    NZ0 (decVec code) ∧ PrefixCard (decVec code) < 5 := by
  unfold checkVecExt at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', nbeq_true, nbeq_false] at h
  obtain ⟨hsum_nat, hmask_ne⟩ := h
  have hnz_each : ∀ i : Fin 9, decVec code i ≠ 0 := by
    intro i
    have hlt : 1 ≤ decVecNat code i ∧ decVecNat code i ≤ 4 := by unfold decVecNat; omega
    have hne : decVecNat code i % 5 ≠ 0 := by omega
    intro heq
    have := congrArg ZMod.val heq
    rw [decVec, ZMod.val_natCast, ZMod.val_zero] at this
    exact hne this
  have hps : ∀ i : Fin 9, (prefSum (decVec code) i).val =
      (∑ j : Fin 9, if j.val < i.val then decVecNat code j else 0) % 5 := by
    intro i; unfold prefSum
    have hcast : (∑ j : Fin 9, if j.val < i.val then decVec code j else (0 : K5)) =
        (((∑ j : Fin 9, if j.val < i.val then decVecNat code j else 0) : ℕ) : K5) := by
      push_cast; apply Finset.sum_congr rfl; intro j _; split_ifs <;> rfl
    rw [hcast, ZMod.val_natCast]
  have hsum_eq : (∑ i : Fin 9, decVec code i) = 0 := by
    have hcast : (∑ i : Fin 9, decVec code i) = (((∑ i : Fin 9, decVecNat code i) : ℕ) : K5) := by
      push_cast; rfl
    rw [hcast]
    have hmod : (∑ i : Fin 9, decVecNat code i) % 5 = 0 := by
      rw [sum_finK]; simp only [decVecNat]
      simp only [zero_add, Nat.mod_add_mod, add_assoc] at hsum_nat
      simpa [add_assoc] using hsum_nat
    exact (ZMod.natCast_eq_zero_iff _ 5).mpr (Nat.dvd_of_mod_eq_zero hmod)
  refine ⟨⟨hnz_each, hsum_eq⟩, ?_⟩
  let m0 : ℕ := 0
  let m1 : ℕ := (((code / 65536) % 4 + 1)) % 5
  let m2 : ℕ := (((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1)) % 5
  let m3 : ℕ := (((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1)) % 5
  let m4 : ℕ := (((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1) + ((code / 1024) % 4 + 1)) % 5
  let m5 : ℕ := (((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1) + ((code / 1024) % 4 + 1) + ((code / 256) % 4 + 1)) % 5
  let m6 : ℕ := (((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1) + ((code / 1024) % 4 + 1) + ((code / 256) % 4 + 1) + ((code / 64) % 4 + 1)) % 5
  let m7 : ℕ := (((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1) + ((code / 1024) % 4 + 1) + ((code / 256) % 4 + 1) + ((code / 64) % 4 + 1) + ((code / 16) % 4 + 1)) % 5
  let m8 : ℕ := (((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1) + ((code / 1024) % 4 + 1) + ((code / 256) % 4 + 1) + ((code / 64) % 4 + 1) + ((code / 16) % 4 + 1) + ((code / 4) % 4 + 1)) % 5
  have hm_lt : m0 < 5 ∧ m1 < 5 ∧ m2 < 5 ∧ m3 < 5 ∧ m4 < 5 ∧ m5 < 5 ∧ m6 < 5 ∧ m7 < 5 ∧ m8 < 5 := ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  have hex : ∃ r : Fin 5, ¬ (r.val = m0 ∨ r.val = m1 ∨ r.val = m2 ∨ r.val = m3 ∨ r.val = m4 ∨ r.val = m5 ∨ r.val = m6 ∨ r.val = m7 ∨ r.val = m8) := by
    by_contra hall
    push Not at hall
    simp only [zero_add, Nat.mod_add_mod] at hmask_ne
    apply hmask_ne
    apply Nat.eq_of_testBit_eq
    intro b
    have htb : ∀ t : ℕ, (Nat.shiftLeft 1 t).testBit b = decide (t = b) := by
      intro t; rw [nshl_one, Nat.testBit_two_pow]
    simp only [testBit_nlor, htb]
    change ((decide (m0 = b) || (decide (m1 = b) || (decide (m2 = b) || (decide (m3 = b) || (decide (m4 = b) || (decide (m5 = b) || (decide (m6 = b) || (decide (m7 = b) || decide (m8 = b)))))))))) = (31 : ℕ).testBit b
    by_cases hb : b < 5
    · have h31 : (31 : ℕ).testBit b = true := by interval_cases b <;> rfl
      rw [h31]
      rcases hall ⟨b, hb⟩ with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
      · simp [h0.symm]
      · simp [h1.symm]
      · simp [h2.symm]
      · simp [h3.symm]
      · simp [h4.symm]
      · simp [h5.symm]
      · simp [h6.symm]
      · simp [h7.symm]
      · simp [h8.symm]
    · have h31 : (31 : ℕ).testBit b = false := by
        have h5 : 2 ^ 5 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.testBit_lt_two_pow (by omega)
      rw [h31]
      have hn0 : m0 ≠ b := by omega
      have hn1 : m1 ≠ b := by omega
      have hn2 : m2 ≠ b := by omega
      have hn3 : m3 ≠ b := by omega
      have hn4 : m4 ≠ b := by omega
      have hn5 : m5 ≠ b := by omega
      have hn6 : m6 ≠ b := by omega
      have hn7 : m7 ≠ b := by omega
      have hn8 : m8 ≠ b := by omega
      simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]
  obtain ⟨r, hmiss_r⟩ := hex
  have hmiss : (r.val : K5) ∉ (Finset.univ : Finset (Fin 9)).image (prefSum (decVec code)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have hv := congrArg ZMod.val hi
    rw [hps i, ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt] at hv
    fin_cases i
    · have hEq : r.val = m0 := by
        rw [sum_finK] at hv
        simpa [m0] using hv.symm
      exact hmiss_r (Or.inl hEq)
    · have hEq : r.val = m1 := by
        rw [sum_finK] at hv
        simpa [m1, decVecNat, add_assoc] using hv.symm
      exact hmiss_r (Or.inr (Or.inl hEq))
    · have hEq : r.val = m2 := by
        rw [sum_finK] at hv
        simpa [m2, decVecNat, add_assoc] using hv.symm
      exact hmiss_r (Or.inr (Or.inr (Or.inl hEq)))
    · have hEq : r.val = m3 := by
        rw [sum_finK] at hv
        simpa [m3, decVecNat, add_assoc] using hv.symm
      exact hmiss_r (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
    · have hEq : r.val = m4 := by
        rw [sum_finK] at hv
        simpa [m4, decVecNat, add_assoc] using hv.symm
      exact hmiss_r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))))
    · have hEq : r.val = m5 := by
        rw [sum_finK] at hv
        simpa [m5, decVecNat, add_assoc] using hv.symm
      exact hmiss_r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))))
    · have hEq : r.val = m6 := by
        rw [sum_finK] at hv
        simpa [m6, decVecNat, add_assoc] using hv.symm
      exact hmiss_r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))))))
    · have hEq : r.val = m7 := by
        rw [sum_finK] at hv
        simpa [m7, decVecNat, add_assoc] using hv.symm
      exact hmiss_r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))))))
    · have hEq : r.val = m8 := by
        rw [sum_finK] at hv
        simpa [m8, decVecNat, add_assoc] using hv.symm
      exact hmiss_r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hEq)))))))))
  have hss : (Finset.univ : Finset (Fin 9)).image (prefSum (decVec code)) ⊂ (Finset.univ : Finset K5) :=
    Finset.ssubset_univ_iff.mpr fun heq => hmiss (heq ▸ Finset.mem_univ _)
  exact Finset.card_lt_card hss

lemma yFun_pos_of_prefix5 (a : Fin 9 → K5) (h5 : PrefixCard a = 5) : 0 < yFun a := by
  unfold yFun
  have hzero : (witnessList.map fun p =>
      p.2 * (∑ d : Fin 18, ∑ s : Fin 4, if actVec d s (decVec p.1) = a then (1 : ℤ) else 0)).sum = 0 := by
    apply List.sum_eq_zero; intro x hx
    rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
    have hchk : checkVecExt p.1 = true := List.all_eq_true.mp witness_all_ext p hp
    obtain ⟨hnz, hlt⟩ := checkVecExt_sound p.1 hchk
    have hsum0 : (∑ d : Fin 18, ∑ s : Fin 4, if actVec d s (decVec p.1) = a then (1 : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro d _
      apply Finset.sum_eq_zero; intro s _
      rw [ite_eq_right]; intro heq
      have hpc := prefixCard_actVec d s (decVec p.1) hnz.2
      rw [heq, h5] at hpc; omega
    rw [hsum0, mul_zero]
  rw [hzero, add_zero]; decide

lemma sum_yFun_partInd (P : Finset (Finset (Fin 9))) (hP : IsPart2 P) :
    (∑ a : Fin 9 → K5, if NZ0 a then yFun a * PartInd P a else (0 : ℤ)) =
      C_const * (∏ B ∈ P, nz0Count B.card) +
      4 * (witnessList.map fun p =>
        p.2 * (∑ d : Fin 18, PartInd P (dihVec d (decVec p.1)))).sum := by
  have hsplit : ∀ a : Fin 9 → K5,
      (if NZ0 a then yFun a * PartInd P a else (0 : ℤ)) =
      (if NZ0 a then C_const * PartInd P a else 0) +
      (witnessList.map fun p =>
        if NZ0 a then p.2 * (∑ d : Fin 18, ∑ s : Fin 4,
          if actVec d s (decVec p.1) = a then (1 : ℤ) else 0) * PartInd P a else 0).sum := by
    intro a
    by_cases hnz : NZ0 a
    · simp only [ite_eq_left hnz, yFun, add_mul, List.sum_map_mul_right]
    · simp only [ite_eq_right hnz, zero_add]; symm
      exact List.sum_eq_zero fun x hx => by rw [List.mem_map] at hx; obtain ⟨p, _, rfl⟩ := hx; rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ a : Fin 9 → K5, if NZ0 a then C_const * PartInd P a else 0) =
      C_const * (∏ B ∈ P, nz0Count B.card) := by
    rw [← sum_partInd_eq_prod P hP, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; split_ifs <;> simp
  rw [h1]; congr 1
  have hswap : ∀ (l : List (ℕ × ℤ)),
      (∀ p ∈ l, NZ0 (decVec p.1)) →
      (∑ a : Fin 9 → K5, (l.map fun p =>
        if NZ0 a then p.2 * (∑ d : Fin 18, ∑ s : Fin 4,
          if actVec d s (decVec p.1) = a then (1 : ℤ) else 0) * PartInd P a else 0).sum) =
      4 * (l.map fun p => p.2 * (∑ d : Fin 18, PartInd P (dihVec d (decVec p.1)))).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hnz
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add]
      rw [ih (fun q hq => hnz q (List.mem_cons_of_mem _ hq))]; congr 1
      have hp_nz : NZ0 (decVec p.1) := hnz p (List.mem_cons_self ..)
      have hterm : (∑ a : Fin 9 → K5, if NZ0 a then p.2 * (∑ d : Fin 18, ∑ s : Fin 4,
          if actVec d s (decVec p.1) = a then (1 : ℤ) else 0) * PartInd P a else 0) =
          p.2 * (∑ d : Fin 18, ∑ s : Fin 4, ∑ a : Fin 9 → K5,
            if actVec d s (decVec p.1) = a then PartInd P a else 0) := by
        have hrew : ∀ a : Fin 9 → K5,
            (if NZ0 a then p.2 * (∑ d : Fin 18, ∑ s : Fin 4,
              if actVec d s (decVec p.1) = a then (1 : ℤ) else 0) * PartInd P a else 0) =
            p.2 * (∑ d : Fin 18, ∑ s : Fin 4,
              if actVec d s (decVec p.1) = a then PartInd P a else 0) := by
          intro a
          by_cases ha : NZ0 a
          · rw [ite_eq_left ha, mul_assoc, Finset.sum_mul]; congr 1
            apply Finset.sum_congr rfl; intro d _; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp
          · rw [ite_eq_right ha]; symm; rw [mul_eq_zero]; right
            apply Finset.sum_eq_zero; intro d _
            apply Finset.sum_eq_zero; intro s _
            rw [ite_eq_right]; intro heq; exact ha (heq ▸ nz0_actVec hp_nz d s)
        simp_rw [hrew, ← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro d _; rw [Finset.sum_comm]
      rw [hterm]
      have hinner : ∀ (d : Fin 18) (s : Fin 4),
          (∑ a : Fin 9 → K5, if actVec d s (decVec p.1) = a then PartInd P a else 0) =
          PartInd P (dihVec d (decVec p.1)) := by
        intro d s
        rw [Finset.sum_ite_eq Finset.univ (actVec d s (decVec p.1)) (PartInd P)]
        simp only [Finset.mem_univ, ↓reduceIte]
        exact partInd_scale P s (dihVec d (decVec p.1))
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; rw [← Finset.mul_sum]; ring
  exact hswap witnessList (fun p hp => (checkVecExt_sound p.1 (List.all_eq_true.mp witness_all_ext p hp)).1)

-- Mask representation
def maskOf (B : Finset (Fin 9)) : ℕ :=
  ∑ i ∈ B, 2 ^ i.val

lemma testBit_maskOf (B : Finset (Fin 9)) (i : Fin 9) :
    (maskOf B).testBit i.val = decide (i ∈ B) := by
  have hgen : ∀ (S : Finset (Fin 9)) (n : ℕ),
      (∑ j ∈ S, 2 ^ j.val).testBit n = true ↔ ∃ j ∈ S, j.val = n := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro n; simp
    | insert a s ha ih =>
      intro n; rw [Finset.sum_insert ha]
      have hdisj : ∀ k, (2 ^ a.val).testBit k = true → (∑ j ∈ s, 2 ^ j.val).testBit k = false := by
        intro k hk; rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk; subst hk
        cases h : (∑ j ∈ s, 2 ^ j.val).testBit a.val
        · rfl
        · obtain ⟨j, hjs, hjv⟩ := (ih a.val).mp h; exact (ha (Fin.ext hjv ▸ hjs)).elim
      rw [testBit_add_of_disj _ _ hdisj n, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
      simp only [Finset.mem_insert]
      exact ⟨fun h => h.elim (fun he => ⟨a, Or.inl rfl, he⟩) (fun ⟨j, hj, he⟩ => ⟨j, Or.inr hj, he⟩),
             fun ⟨j, hj, he⟩ => hj.elim (fun h => Or.inl (h ▸ he)) (fun h => Or.inr ⟨j, h, he⟩)⟩
  apply Bool.eq_iff_iff.mpr; rw [maskOf, hgen B i.val, decide_eq_true_iff]
  exact ⟨fun ⟨j, hjB, hjv⟩ => Fin.ext hjv ▸ hjB, fun hiB => ⟨i, hiB, rfl⟩⟩

lemma testBit_maskOf_ge (B : Finset (Fin 9)) {n : ℕ} (hn : 9 ≤ n) :
    (maskOf B).testBit n = false := by
  have hlt : maskOf B < 2 ^ 9 := by
    calc maskOf B = ∑ i ∈ B, 2 ^ i.val := rfl
      _ ≤ ∑ i : Fin 9, 2 ^ i.val := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 511 := by decide
      _ < 512 := by decide
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hn))

lemma maskOf_disj_add {B C : Finset (Fin 9)} (h : Disjoint B C) :
    maskOf (B ∪ C) = maskOf B + maskOf C := Finset.sum_union h

lemma maskOf_univ : maskOf (Finset.univ : Finset (Fin 9)) = 511 := by decide

lemma popK_maskOf (B : Finset (Fin 9)) : popK (maskOf B) = B.card := by
  have hbit : ∀ i : Fin 9, Nat.land (Nat.shiftRight (maskOf B) i.val) 1 = if i ∈ B then 1 else 0 := by
    intro i
    have htb := testBit_maskOf B i
    have h1 : Nat.land (Nat.shiftRight (maskOf B) i.val) 1 = (Nat.shiftRight (maskOf B) i.val) % 2 :=
      Nat.and_one_is_mod _
    have h2 : (maskOf B).testBit i.val = ((Nat.shiftRight (maskOf B) i.val) % 2 != 0) := by
      change (1 &&& (maskOf B >>> i.val) != 0) = _
      rw [Nat.and_comm, Nat.and_one_is_mod]; rfl
    rw [h2] at htb; rw [h1]
    rcases Nat.mod_two_eq_zero_or_one (Nat.shiftRight (maskOf B) i.val) with hm | hm
    · rw [hm] at htb ⊢; by_cases hi : i ∈ B <;> simp [hi] at htb ⊢
    · rw [hm] at htb ⊢; by_cases hi : i ∈ B <;> simp [hi] at htb ⊢
  have hcard : B.card = ∑ i : Fin 9, if i ∈ B then 1 else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
  rw [hcard, sum_finK]; unfold popK
  have h0 : Nat.land (maskOf B) 1 = if (⟨0, by decide⟩ : Fin 9) ∈ B then 1 else 0 := by simpa [nshr_zero] using hbit ⟨0, by decide⟩
  have h1 : Nat.land (Nat.shiftRight (maskOf B) 1) 1 = if (⟨1, by decide⟩ : Fin 9) ∈ B then 1 else 0 := hbit ⟨1, by decide⟩
  have h2 : Nat.land (Nat.shiftRight (maskOf B) 2) 1 = if (⟨2, by decide⟩ : Fin 9) ∈ B then 1 else 0 := hbit ⟨2, by decide⟩
  have h3 : Nat.land (Nat.shiftRight (maskOf B) 3) 1 = if (⟨3, by decide⟩ : Fin 9) ∈ B then 1 else 0 := hbit ⟨3, by decide⟩
  have h4 : Nat.land (Nat.shiftRight (maskOf B) 4) 1 = if (⟨4, by decide⟩ : Fin 9) ∈ B then 1 else 0 := hbit ⟨4, by decide⟩
  have h5 : Nat.land (Nat.shiftRight (maskOf B) 5) 1 = if (⟨5, by decide⟩ : Fin 9) ∈ B then 1 else 0 := hbit ⟨5, by decide⟩
  have h6 : Nat.land (Nat.shiftRight (maskOf B) 6) 1 = if (⟨6, by decide⟩ : Fin 9) ∈ B then 1 else 0 := hbit ⟨6, by decide⟩
  have h7 : Nat.land (Nat.shiftRight (maskOf B) 7) 1 = if (⟨7, by decide⟩ : Fin 9) ∈ B then 1 else 0 := hbit ⟨7, by decide⟩
  have h8 : Nat.land (Nat.shiftRight (maskOf B) 8) 1 = if (⟨8, by decide⟩ : Fin 9) ∈ B then 1 else 0 := hbit ⟨8, by decide⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]

-- ============================================================
-- Soundness of QTree (sumQTree)
-- ============================================================
def sumListMask : ℕ → List ℤ → ℤ
  | _, [] => 0
  | m, w :: ws => (if Nat.beq (Nat.land m 1) 0 then 0 else w) + sumListMask (Nat.shiftRight m 1) ws

lemma sumListMask_zero (ws : List ℤ) : sumListMask 0 ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp [sumListMask, ih]

lemma sumListMask_take_drop : ∀ (sh m : ℕ) (ws : List ℤ),
    sumListMask m ws =
      sumListMask (Nat.land m (Nat.shiftLeft 1 sh - 1)) (ws.take sh) +
      sumListMask (Nat.shiftRight m sh) (ws.drop sh) := by
  intro sh
  induction sh with
  | zero =>
    intro m ws
    simp [sumListMask]
  | succ sh ih =>
    intro m ws
    cases ws with
    | nil => simp [sumListMask]
    | cons w rest =>
      simp only [List.take_succ_cons, List.drop_succ_cons, sumListMask]
      have hbit0 : Nat.land (Nat.land m (Nat.shiftLeft 1 (sh + 1) - 1)) 1 = Nat.land m 1 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [testBit_nland, testBit_nland, testBit_nland, nshl_one, testBit_two_pow_sub_one]
        by_cases hk : k = 0
        · subst hk; simp
        · have h1 : (1 : ℕ).testBit k = false := by
            have : 1 < 2 ^ k := by
              have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            exact Nat.testBit_lt_two_pow this
          rw [h1, Bool.and_false, Bool.and_false]
      have hshr1 : Nat.shiftRight (Nat.land m (Nat.shiftLeft 1 (sh + 1) - 1)) 1 =
          Nat.land (Nat.shiftRight m 1) (Nat.shiftLeft 1 sh - 1) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [testBit_nshr, testBit_nland, testBit_nland, testBit_nshr,
            nshl_one, nshl_one, testBit_two_pow_sub_one, testBit_two_pow_sub_one]
        have hlt : (1 + k < sh + 1) ↔ (k < sh) := by omega
        simp [hlt]
      have hshrs : Nat.shiftRight (Nat.shiftRight m 1) sh = Nat.shiftRight m (sh + 1) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [testBit_nshr, testBit_nshr, testBit_nshr]
        have : 1 + (sh + k) = (sh + 1) + k := by omega
        rw [this]
      rw [hbit0, hshr1, ih (Nat.shiftRight m 1) rest, hshrs]
      ring

lemma sumQTree_buildQTree : ∀ (d : ℕ) (ws : List ℤ),
    ws.length ≤ 4 ^ d → ∀ (m : ℕ), sumQTree m (buildQTree d ws) = sumListMask m ws := by
  intro d
  induction d with
  | zero =>
    intro ws hlen m
    cases ws with
    | nil => rfl
    | cons w rest =>
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, pow_zero] at hlen; omega)
      subst hr
      simp [buildQTree, sumQTree, sumListMask]
  | succ d ih =>
    intro ws hlen m
    cases ws with
    | nil => rfl
    | cons w0 ws0 =>
      set ws := w0 :: ws0
      change sumQTree m (QTree.node (4 ^ d) (Nat.shiftLeft 1 (4 ^ d) - 1)
        (buildQTree d (ws.take (4 ^ d)))
        (buildQTree d ((ws.drop (4 ^ d)).take (4 ^ d)))
        (buildQTree d (((ws.drop (4 ^ d)).drop (4 ^ d)).take (4 ^ d)))
        (buildQTree d (((ws.drop (4 ^ d)).drop (4 ^ d)).drop (4 ^ d)))) = sumListMask m ws
      unfold sumQTree
      cases hm : Nat.beq m 0
      · have hne : m ≠ 0 := nbeq_false.mp hm
        dsimp only
        have hlen0 : (ws.take (4 ^ d)).length ≤ 4 ^ d := by simp
        have hlen1 : ((ws.drop (4 ^ d)).take (4 ^ d)).length ≤ 4 ^ d := by simp
        have hlen2 : (((ws.drop (4 ^ d)).drop (4 ^ d)).take (4 ^ d)).length ≤ 4 ^ d := by simp
        have hlen3 : (((ws.drop (4 ^ d)).drop (4 ^ d)).drop (4 ^ d)).length ≤ 4 ^ d := by
          simp only [List.length_drop]
          have hpow : 4 ^ (d + 1) = 4 ^ d + 4 ^ d + 4 ^ d + 4 ^ d := by ring
          omega
        have hbranch : ∀ (a0 b0 c0 e0 a1 b1 c1 e1 : ℤ),
            a0 = a1 → b0 = b1 → c0 = c1 → e0 = e1 → a0 + b0 + c0 + e0 = a1 + b1 + c1 + e1 := by
          intros; omega
        trans (sumListMask (Nat.land m (Nat.shiftLeft 1 (4 ^ d) - 1)) (ws.take (4 ^ d)) +
               sumListMask (Nat.land (Nat.shiftRight m (4 ^ d)) (Nat.shiftLeft 1 (4 ^ d) - 1)) ((ws.drop (4 ^ d)).take (4 ^ d)) +
               sumListMask (Nat.land (Nat.shiftRight (Nat.shiftRight m (4 ^ d)) (4 ^ d)) (Nat.shiftLeft 1 (4 ^ d) - 1)) (((ws.drop (4 ^ d)).drop (4 ^ d)).take (4 ^ d)) +
               sumListMask (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight m (4 ^ d)) (4 ^ d)) (4 ^ d)) (((ws.drop (4 ^ d)).drop (4 ^ d)).drop (4 ^ d)))
        · refine hbranch _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
          · cases hx : Nat.beq (Nat.land m (Nat.shiftLeft 1 (4 ^ d) - 1)) 0
            · exact ih _ hlen0 _
            · rw [nbeq_true.mp hx, sumListMask_zero]
          · cases hx : Nat.beq (Nat.land (Nat.shiftRight m (4 ^ d)) (Nat.shiftLeft 1 (4 ^ d) - 1)) 0
            · exact ih _ hlen1 _
            · rw [nbeq_true.mp hx, sumListMask_zero]
          · cases hx : Nat.beq (Nat.land (Nat.shiftRight (Nat.shiftRight m (4 ^ d)) (4 ^ d)) (Nat.shiftLeft 1 (4 ^ d) - 1)) 0
            · exact ih _ hlen2 _
            · rw [nbeq_true.mp hx, sumListMask_zero]
          · cases hx : Nat.beq (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight m (4 ^ d)) (4 ^ d)) (4 ^ d)) 0
            · exact ih _ hlen3 _
            · rw [nbeq_true.mp hx, sumListMask_zero]
        · have s0 := sumListMask_take_drop (4 ^ d) m ws
          have s1 := sumListMask_take_drop (4 ^ d) (Nat.shiftRight m (4 ^ d)) (ws.drop (4 ^ d))
          have s2 := sumListMask_take_drop (4 ^ d) (Nat.shiftRight (Nat.shiftRight m (4 ^ d)) (4 ^ d))
            ((ws.drop (4 ^ d)).drop (4 ^ d))
          rw [s0, s1, s2]; ring
      · rw [nbeq_true.mp hm, sumListMask_zero]

lemma sumListMask_eq_map (l : List (ℕ × ℤ)) (P : ℕ → Prop) [DecidablePred P] :
    ∀ (m : ℕ), (∀ i (hi : i < l.length), m.testBit i = decide (P (l[i]'hi).1)) →
      sumListMask m (l.map Prod.snd) = (l.map fun p => if P p.1 then p.2 else 0).sum := by
  induction l with
  | nil => intro _ _; rfl
  | cons p ps ih =>
    intro m hm
    simp only [List.map_cons, sumListMask, List.sum_cons]
    have h0 := hm 0 (by simp)
    have hbit0 : Nat.beq (Nat.land m 1) 0 = !(decide (P p.1)) := by
      have hl := land_two_pow_zero m 0
      simpa [h0] using hl
    rw [hbit0]
    have hhead : (if (!decide (P p.1)) = true then 0 else p.2) = if P p.1 then p.2 else 0 := by
      by_cases hp : P p.1 <;> simp [hp]
    rw [hhead, ih (Nat.shiftRight m 1)]
    intro i hi
    rw [testBit_nshr]
    have hsi := hm (i + 1) (by simp; omega)
    simpa [Nat.add_comm] using hsi

-- ============================================================
-- Soundness of ZTree (mkCoordMasksAux + buildZTree + zGet)
-- ============================================================
lemma mkCoordMasksAux_testBit (j : ℕ) (hj : j < 9) (codes : List ℕ) :
    ∀ (off c1 c2 c3 c4 : ℕ),
      (∀ t ≥ off, c1.testBit t = false ∧ c2.testBit t = false ∧ c3.testBit t = false ∧ c4.testBit t = false) →
      let r := mkCoordMasksAux j codes (2 ^ off) (c1, c2, c3, c4)
      (∀ t < off, r.1.testBit t = c1.testBit t ∧ r.2.1.testBit t = c2.testBit t ∧
                  r.2.2.1.testBit t = c3.testBit t ∧ r.2.2.2.testBit t = c4.testBit t) ∧
      (∀ i (hi : i < codes.length),
        let v := decVecNat (codes[i]'hi) ⟨j, hj⟩
        r.1.testBit (off + i) = decide (v = 1) ∧
        r.2.1.testBit (off + i) = decide (v = 2) ∧
        r.2.2.1.testBit (off + i) = decide (v = 3) ∧
        r.2.2.2.testBit (off + i) = decide (v = 4)) ∧
      (∀ t ≥ off + codes.length, r.1.testBit t = false ∧ r.2.1.testBit t = false ∧
                                 r.2.2.1.testBit t = false ∧ r.2.2.2.testBit t = false) := by
  induction codes with
  | nil =>
    intro off c1 c2 c3 c4 hge
    refine ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun i hi => by simp at hi, fun t ht => hge t (by simpa using ht)⟩
  | cons code rest ih =>
    intro off c1 c2 c3 c4 hge
    have hsh : Nat.shiftLeft (2 ^ off) 1 = 2 ^ (off + 1) := by
      change 2 ^ off <<< 1 = 2 ^ (off + 1)
      rw [Nat.shiftLeft_eq, Nat.pow_one, ← Nat.pow_succ]
    have hv_def : (code / 4 ^ (8 - j)) % 4 + 1 = decVecNat code ⟨j, hj⟩ := rfl
    have hv_rng : decVecNat code ⟨j, hj⟩ = 1 ∨ decVecNat code ⟨j, hj⟩ = 2 ∨
        decVecNat code ⟨j, hj⟩ = 3 ∨ decVecNat code ⟨j, hj⟩ = 4 := by
      unfold decVecNat; omega
    have hstep : ∀ (d1 d2 d3 d4 : ℕ),
        (∀ t < off, d1.testBit t = c1.testBit t ∧ d2.testBit t = c2.testBit t ∧
                    d3.testBit t = c3.testBit t ∧ d4.testBit t = c4.testBit t) →
        (d1.testBit off = decide (decVecNat code ⟨j, hj⟩ = 1) ∧
         d2.testBit off = decide (decVecNat code ⟨j, hj⟩ = 2) ∧
         d3.testBit off = decide (decVecNat code ⟨j, hj⟩ = 3) ∧
         d4.testBit off = decide (decVecNat code ⟨j, hj⟩ = 4)) →
        (∀ t ≥ off + 1, d1.testBit t = false ∧ d2.testBit t = false ∧
                        d3.testBit t = false ∧ d4.testBit t = false) →
        let r := mkCoordMasksAux j rest (2 ^ (off + 1)) (d1, d2, d3, d4)
        (∀ t < off, r.1.testBit t = c1.testBit t ∧ r.2.1.testBit t = c2.testBit t ∧
                    r.2.2.1.testBit t = c3.testBit t ∧ r.2.2.2.testBit t = c4.testBit t) ∧
        (∀ i (hi : i < (code :: rest).length),
          let v := decVecNat ((code :: rest)[i]'hi) ⟨j, hj⟩
          r.1.testBit (off + i) = decide (v = 1) ∧
          r.2.1.testBit (off + i) = decide (v = 2) ∧
          r.2.2.1.testBit (off + i) = decide (v = 3) ∧
          r.2.2.2.testBit (off + i) = decide (v = 4)) ∧
        (∀ t ≥ off + (code :: rest).length, r.1.testBit t = false ∧ r.2.1.testBit t = false ∧
                                             r.2.2.1.testBit t = false ∧ r.2.2.2.testBit t = false) := by
      intro d1 d2 d3 d4 hlt hcur hge1
      have ⟨a1, a2, a3⟩ := ih (off + 1) d1 d2 d3 d4 hge1
      refine ⟨fun t ht => ?_, fun i hi => ?_, fun t ht => a3 t (by simp at ht ⊢; omega)⟩
      · have h1 := a1 t (by omega); have h2 := hlt t ht
        exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
      · cases i with
        | zero =>
          have h1 := a1 off (by omega)
          simpa [Nat.add_zero] using ⟨h1.1.trans hcur.1, h1.2.1.trans hcur.2.1,
            h1.2.2.1.trans hcur.2.2.1, h1.2.2.2.trans hcur.2.2.2⟩
        | succ i' =>
          have hi' : i' < rest.length := by simp at hi; omega
          have h2 := a2 i' hi'
          have hadd : off + (i' + 1) = (off + 1) + i' := by omega
          simpa [hadd] using h2
    unfold mkCoordMasksAux
    dsimp only
    rw [hsh]
    rcases hv_rng with h1 | h2 | h3 | h4
    · have hveq : (code / 4 ^ (8 - j)) % 4 + 1 = 1 := h1
      rw [hveq]
      apply hstep
      · intro t ht; simp [show off ≠ t by omega]
      · have hg := hge off le_rfl
        simp [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, h1]
      · intro t ht; have hg := hge t (by omega)
        simp [show off ≠ t by omega, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]
    · have hveq : (code / 4 ^ (8 - j)) % 4 + 1 = 2 := h2
      rw [hveq]
      apply hstep
      · intro t ht; simp [show off ≠ t by omega]
      · have hg := hge off le_rfl
        simp [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, h2]
      · intro t ht; have hg := hge t (by omega)
        simp [show off ≠ t by omega, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]
    · have hveq : (code / 4 ^ (8 - j)) % 4 + 1 = 3 := h3
      rw [hveq]
      apply hstep
      · intro t ht; simp [show off ≠ t by omega]
      · have hg := hge off le_rfl
        simp [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, h3]
      · intro t ht; have hg := hge t (by omega)
        simp [show off ≠ t by omega, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]
    · have hveq : (code / 4 ^ (8 - j)) % 4 + 1 = 4 := h4
      rw [hveq]
      apply hstep
      · intro t ht; simp [show off ≠ t by omega]
      · have hg := hge off le_rfl
        simp [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, h4]
      · intro t ht; have hg := hge t (by omega)
        simp [show off ≠ t by omega, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]

lemma buildZTree_testBit_gen :
    ∀ (len j : ℕ), j + len = 9 →
      ∀ (m0 m1 m2 m3 m4 : ℕ) (b : ℕ),
        (∀ (t : ℕ) (ht : t < witnessCodes.length),
          let s := (∑ i : Fin 9, if i.val < j ∧ b.testBit i.val then decVecNat (witnessCodes[t]'ht) i else 0) % 5
          m0.testBit t = decide (s = 0) ∧ m1.testBit t = decide (s = 1) ∧
          m2.testBit t = decide (s = 2) ∧ m3.testBit t = decide (s = 3) ∧
          m4.testBit t = decide (s = 4)) →
        ∀ (t : ℕ) (ht : t < witnessCodes.length),
          (zGet (buildZTree ((List.range' j len).map fun k => mkCoordMasksAux k witnessCodes 1 (0, 0, 0, 0))
            (m0, m1, m2, m3, m4)) (Nat.shiftRight b j)).testBit t =
          decide ((∑ i : Fin 9, if b.testBit i.val then decVecNat (witnessCodes[t]'ht) i else 0) % 5 = 0) := by
  intro len
  induction len with
  | zero =>
    intro j hj m0 m1 m2 m3 m4 b hm t ht
    have hjk : j = 9 := by omega
    subst hjk
    simp only [List.range'_zero, List.map_nil, buildZTree, zGet]
    have h0 := (hm t ht).1
    rw [h0]
    congr 1; congr 1; congr 1
    apply Finset.sum_congr rfl; intro i _
    simp [i.isLt]
  | succ len ih =>
    intro j hj m0 m1 m2 m3 m4 b hm t ht
    have hjlt : j < 9 := by omega
    rw [List.range'_succ, List.map_cons, buildZTree, zGet]
    have hland0 : Nat.beq (Nat.land (Nat.shiftRight b j) 1) 0 = !(b.testBit j) := by
      have hl := land_two_pow_zero (Nat.shiftRight b j) 0
      simpa [testBit_nshr, Nat.add_zero] using hl
    rw [hland0]
    have hshr_next : Nat.shiftRight (Nat.shiftRight b j) 1 = Nat.shiftRight b (j + 1) := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [testBit_nshr, testBit_nshr, testBit_nshr]
      have : j + (1 + k) = (j + 1) + k := by omega
      rw [this]
    rw [hshr_next]
    cases hbj : b.testBit j
    · apply ih (j + 1) (by omega) m0 m1 m2 m3 m4 b _ t ht
      intro u hu
      have hsame : (∑ i : Fin 9, if i.val < j + 1 ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) =
          ∑ i : Fin 9, if i.val < j ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases hij : i.val = j
        · rw [hij, hbj]; simp
        · have hiff : (i.val < j + 1) ↔ (i.val < j) := by omega
          simp [hiff]
      rw [hsame]; exact hm u hu
    · apply ih (j + 1) (by omega) _ _ _ _ _ b _ t ht
      intro u hu
      have hcm := (mkCoordMasksAux_testBit j hjlt witnessCodes 0 0 0 0 0 (by simp)).2.1 u hu
      simp only [Nat.pow_zero, Nat.zero_add] at hcm
      have hcur := hm u hu
      set sPrev := (∑ i : Fin 9, if i.val < j ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) % 5
      set v := decVecNat (witnessCodes[u]'hu) ⟨j, hjlt⟩
      have hsum_step : (∑ i : Fin 9, if i.val < j + 1 ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) =
          (∑ i : Fin 9, if i.val < j ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) + v := by
        have hsplit : ∀ i : Fin 9,
            (if i.val < j + 1 ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) =
            (if i.val < j ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) +
            (if i = ⟨j, hjlt⟩ then decVecNat (witnessCodes[u]'hu) i else 0) := by
          intro i
          by_cases hij : i.val = j
          · have hie : i = ⟨j, hjlt⟩ := Fin.ext hij
            subst hie; simp [hbj]
          · have hne : i ≠ ⟨j, hjlt⟩ := fun h => hij (congrArg Fin.val h)
            have hiff : (i.val < j + 1) ↔ (i.val < j) := by omega
            simp [hne, hiff]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [v]
      have hmod_step : (∑ i : Fin 9, if i.val < j + 1 ∧ b.testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) % 5 =
          (sPrev + v) % 5 := by
        rw [hsum_step]; exact (Nat.mod_add_mod _ 5 v).symm
      rw [hmod_step]
      have hs_lt : sPrev < 5 := Nat.mod_lt _ (by decide)
      have hv1 : 1 ≤ v := by unfold v decVecNat; omega
      have hv4 : v ≤ 4 := by unfold v decVecNat; omega
      simp only [testBit_nlor, testBit_nland, hcur.1, hcur.2.1, hcur.2.2.1, hcur.2.2.2.1, hcur.2.2.2.2,
                 hcm.1, hcm.2.1, hcm.2.2.1, hcm.2.2.2]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (interval_cases sPrev <;> interval_cases v <;> decide)

lemma zGet_zTree_testBit (B : Finset (Fin 9)) (t : ℕ) (ht : t < witnessCodes.length) :
    (zGet zTree (maskOf B)).testBit t =
      decide ((∑ i ∈ B, decVec (witnessCodes[t]'ht) i) = (0 : K5)) := by
  have hrange : List.range 9 = List.range' 0 9 := by decide
  unfold zTree coordMasks
  rw [hrange]
  have hgen := buildZTree_testBit_gen 9 0 (by omega) fullRayMask 0 0 0 0 (maskOf B) (by
    intro u hu
    have h0 : (∑ i : Fin 9, if i.val < 0 ∧ (maskOf B).testBit i.val then decVecNat (witnessCodes[u]'hu) i else 0) % 5 = 0 := by
      simp
    rw [h0]
    have hfull : fullRayMask.testBit u = true := by
      unfold fullRayMask; rw [nshl_one, testBit_two_pow_sub_one]; simp [hu]
    simp [hfull]) t ht
  rw [nshr_zero] at hgen
  rw [hgen]
  have hsum : (∑ i ∈ B, decVec (witnessCodes[t]'ht) i) =
      (((∑ i : Fin 9, if (maskOf B).testBit i.val then decVecNat (witnessCodes[t]'ht) i else 0) : ℕ) : K5) := by
    simp_rw [testBit_maskOf, decide_eq_true_eq]
    rw [← Finset.sum_filter]
    have hfe : Finset.univ.filter (fun i : Fin 9 => i ∈ B) = B := by ext x; simp
    rw [hfe, Nat.cast_sum]; rfl
  rw [hsum]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

-- ============================================================
-- Soundness of rot1Mask, revMask, hitMaskRaw, sumRotK, checkOnePartRot
-- ============================================================
lemma rot1Mask_maskOf (B : Finset (Fin 9)) :
    rot1Mask (maskOf B) = maskOf (B.image (rotPerm ⟨1, by decide⟩)) := by
  apply Nat.eq_of_testBit_eq; intro k
  unfold rot1Mask
  rw [testBit_nlor, testBit_nland, testBit_nshl, testBit_nshr]
  by_cases hk : k < 9
  · rw [testBit_maskOf _ ⟨k, hk⟩]
    have hfull : (511 : ℕ).testBit k = true := by
      have : 511 = 2 ^ 9 - 1 := by decide
      rw [this, testBit_two_pow_sub_one]; simp [hk]
    rw [hfull, Bool.and_true]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [show ¬ (1 ≤ 0) by decide, decide_false, Bool.false_and, Bool.false_or, Nat.add_zero]
      rw [testBit_maskOf B ⟨8, by decide⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Finset.mem_image]
      constructor
      · intro h; exact ⟨⟨8, by decide⟩, h, Fin.ext (by change (8 + 1) % 9 = 0; decide)⟩
      · rintro ⟨x, hx, hxe⟩
        have hxval : x = ⟨8, by decide⟩ := by
          apply Fin.ext; have hv := congrArg Fin.val hxe; have := x.isLt
          change (x.val + 1) % 9 = 0 at hv; dsimp only; omega
        exact hxval ▸ hx
    · have hge : 9 ≤ 8 + k := by omega
      rw [testBit_maskOf_ge B hge, Bool.or_false]
      have h1k : 1 ≤ k := by omega
      simp only [decide_eq_true h1k, Bool.true_and]
      rw [testBit_maskOf B ⟨k - 1, by omega⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Finset.mem_image]
      constructor
      · intro h
        refine ⟨⟨k - 1, by omega⟩, h, Fin.ext ?_⟩
        change (k - 1 + 1) % 9 = k; omega
      · rintro ⟨x, hx, hxe⟩
        have hxval : x = ⟨k - 1, by omega⟩ := by
          apply Fin.ext; have hv := congrArg Fin.val hxe; have := x.isLt
          change (x.val + 1) % 9 = k at hv; dsimp only; omega
        exact hxval ▸ hx
  · have hfull : (511 : ℕ).testBit k = false := by
      have : 511 = 2 ^ 9 - 1 := by decide
      rw [this, testBit_two_pow_sub_one]; simp [show ¬ k < 9 by omega]
    rw [hfull, Bool.and_false, Bool.false_or, testBit_maskOf_ge B (by omega), testBit_maskOf_ge _ (by omega)]

lemma revMask_maskOf (B : Finset (Fin 9)) :
    revMask (maskOf B) = maskOf (B.image revPerm) := by
  have hbit : ∀ i : Fin 9, Nat.beq (Nat.land (maskOf B) (2 ^ i.val)) 0 = !(decide (i ∈ B)) := by
    intro i; rw [land_two_pow_zero, testBit_maskOf]
  have hR : maskOf (B.image revPerm) = ∑ i : Fin 9, if i ∈ B then 2 ^ (revPerm i).val else 0 := by
    unfold maskOf
    rw [Finset.sum_image (fun x _ y _ hxy => revPerm.injective hxy), ← Finset.sum_filter]
    have hfe : Finset.univ.filter (fun i : Fin 9 => i ∈ B) = B := by ext x; simp
    rw [hfe]
  rw [hR, sum_finK]; unfold revMask
  have h0 : Nat.beq (Nat.land (maskOf B) 1) 0 = !(decide ((⟨0, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨0, by decide⟩
  have h1 : Nat.beq (Nat.land (maskOf B) 2) 0 = !(decide ((⟨1, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨1, by decide⟩
  have h2 : Nat.beq (Nat.land (maskOf B) 4) 0 = !(decide ((⟨2, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨2, by decide⟩
  have h3 : Nat.beq (Nat.land (maskOf B) 8) 0 = !(decide ((⟨3, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨3, by decide⟩
  have h4 : Nat.beq (Nat.land (maskOf B) 16) 0 = !(decide ((⟨4, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨4, by decide⟩
  have h5 : Nat.beq (Nat.land (maskOf B) 32) 0 = !(decide ((⟨5, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨5, by decide⟩
  have h6 : Nat.beq (Nat.land (maskOf B) 64) 0 = !(decide ((⟨6, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨6, by decide⟩
  have h7 : Nat.beq (Nat.land (maskOf B) 128) 0 = !(decide ((⟨7, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨7, by decide⟩
  have h8 : Nat.beq (Nat.land (maskOf B) 256) 0 = !(decide ((⟨8, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨8, by decide⟩
  have hc : ∀ (b : Bool) (x : ℕ), (if (!b) = true then 0 else x) = (if b = true then x else 0) := by
    intro b x; cases b <;> rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [hc, decide_eq_true_eq]
  rfl

lemma hitMaskRaw_testBit (bs : List (Finset (Fin 9))) (acc : ℕ) (t : ℕ) (ht : t < witnessCodes.length) :
    (hitMaskRaw zTree acc (bs.map maskOf)).testBit t =
      (acc.testBit t && decide (∀ B ∈ bs, (∑ i ∈ B, decVec (witnessCodes[t]'ht) i) = (0 : K5))) := by
  induction bs generalizing acc with
  | nil => simp [hitMaskRaw]
  | cons B rest ih =>
    simp only [List.map_cons, hitMaskRaw, List.mem_cons, forall_eq_or_imp]
    cases hz : Nat.beq (Nat.land acc (zGet zTree (maskOf B))) 0
    · rw [ih, testBit_nland, zGet_zTree_testBit B t ht]
      by_cases h1 : (∑ i ∈ B, decVec (witnessCodes[t]'ht) i) = 0 <;>
      by_cases h2 : ∀ C ∈ rest, (∑ i ∈ C, decVec (witnessCodes[t]'ht) i) = 0 <;>
      simp [h1, h2]
    · have h0 := nbeq_true.mp hz
      have htb := congrArg (fun n => n.testBit t) h0
      rw [testBit_nland, zGet_zTree_testBit B t ht, Nat.zero_testBit] at htb
      rw [Nat.zero_testBit]
      cases ha : acc.testBit t
      · simp
      · rw [ha, Bool.true_and] at htb
        have hne : ¬ (∑ i ∈ B, decVec (witnessCodes[t]'ht) i) = 0 := by
          intro h; simp [h] at htb
        simp [hne]

set_option maxRecDepth 8192 in
lemma witnessWeights_len : witnessWeights.length ≤ 4 ^ 4 := by decide

lemma sumRotK_eq (bs : List (Finset (Fin 9))) :
    ∀ (r : ℕ), r ≤ 9 → ∀ (sh : Fin 9) (acc : ℤ),
      sumRotK zTree wTree fullRayMask r ((bs.map fun B => B.image (rotPerm sh)).map maskOf) acc =
        acc + (witnessList.map fun p => p.2 *
          ∑ k : Fin 9, if k.val < r then
            (if (∀ B ∈ bs, (∑ i ∈ B, decVec p.1 (rotPerm ⟨(sh.val + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
             then (1 : ℤ) else 0) else 0).sum := by
  intro r
  induction r with
  | zero => intro _ _ acc; simp [sumRotK]
  | succ r ih =>
    intro hr sh acc
    unfold sumRotK
    have hmap_rot : ((bs.map fun B => B.image (rotPerm sh)).map maskOf).map rot1Mask =
        (bs.map fun B => B.image (rotPerm ⟨(sh.val + 1) % 9, Nat.mod_lt _ (by decide)⟩)).map maskOf := by
      simp only [List.map_map]
      apply List.map_congr_left; intro B _
      simp only [Function.comp_apply, rot1Mask_maskOf, Finset.image_image]
      congr 1; apply Finset.image_congr; intro i _
      apply Fin.ext; change ((i.val + sh.val) % 9 + 1) % 9 = (i.val + (sh.val + 1) % 9) % 9; omega
    rw [hmap_rot, ih (by omega) ⟨(sh.val + 1) % 9, Nat.mod_lt _ (by decide)⟩]
    -- Combine s + ih sum!
    have hcomb : ∀ (l : List (ℕ × ℤ)),
        (l.map fun p => if (∀ B ∈ bs, (∑ i ∈ B, decVec p.1 (rotPerm sh i)) = (0 : K5)) then p.2 else 0).sum +
        (l.map fun p => p.2 * ∑ k : Fin 9, if k.val < r then
          (if (∀ B ∈ bs, (∑ i ∈ B, decVec p.1 (rotPerm ⟨((sh.val + 1) % 9 + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
           then (1 : ℤ) else 0) else 0).sum =
        (l.map fun p => p.2 * ∑ k : Fin 9, if k.val < r + 1 then
          (if (∀ B ∈ bs, (∑ i ∈ B, decVec p.1 (rotPerm ⟨(sh.val + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
           then (1 : ℤ) else 0) else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ihp =>
        simp only [List.map_cons, List.sum_cons]
        have hstep_p :
            (if (∀ B ∈ bs, (∑ i ∈ B, decVec p.1 (rotPerm sh i)) = (0 : K5)) then p.2 else 0) +
            p.2 * (∑ k : Fin 9, if k.val < r then
              (if (∀ B ∈ bs, (∑ i ∈ B, decVec p.1 (rotPerm ⟨((sh.val + 1) % 9 + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
               then (1 : ℤ) else 0) else 0) =
            p.2 * (∑ k : Fin 9, if k.val < r + 1 then
              (if (∀ B ∈ bs, (∑ i ∈ B, decVec p.1 (rotPerm ⟨(sh.val + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
               then (1 : ℤ) else 0) else 0) := by
          -- Reindex k in Fin K by rotPerm 1!
          let F (k : Fin 9) : ℤ :=
            if (∀ B ∈ bs, (∑ i ∈ B, decVec p.1 (rotPerm ⟨(sh.val + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
            then 1 else 0
          have hF0 : (if (∀ B ∈ bs, (∑ i ∈ B, decVec p.1 (rotPerm sh i)) = (0 : K5)) then p.2 else 0) =
              p.2 * F 0 := by
            have hsh0 : (⟨(sh.val + (0 : Fin 9).val) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = sh := by
              apply Fin.ext; simp [Nat.mod_eq_of_lt sh.isLt]
            unfold F; rw [hsh0]; split_ifs <;> ring
          have hsum_shift : (∑ k : Fin 9, if k.val < r then
              (if (∀ B ∈ bs, (∑ i ∈ B, decVec p.1 (rotPerm ⟨((sh.val + 1) % 9 + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
               then (1 : ℤ) else 0) else 0) =
              ∑ k : Fin 9, if 1 ≤ k.val ∧ k.val < r + 1 then F k else 0 := by
            symm; rw [← Equiv.sum_comp (rotPerm ⟨1, by decide⟩)]; symm
            apply Finset.sum_congr rfl; intro k _
            by_cases hk : k.val < r
            · have h1 : (rotPerm ⟨1, by decide⟩ k).val = k.val + 1 := by
                change (k.val + 1) % 9 = k.val + 1; omega
              have hcond : 1 ≤ (rotPerm ⟨1, by decide⟩ k).val ∧ (rotPerm ⟨1, by decide⟩ k).val < r + 1 := by omega
              simp only [hk, hcond, and_self, ↓reduceIte, F]
              have harg : (⟨((sh.val + 1) % 9 + k.val) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) =
                  ⟨(sh.val + (rotPerm ⟨1, by decide⟩ k).val) % 9, Nat.mod_lt _ (by decide)⟩ := by
                apply Fin.ext; dsimp only; rw [h1]; omega
              rw [harg]
            · have hnc : ¬ (1 ≤ (rotPerm ⟨1, by decide⟩ k).val ∧ (rotPerm ⟨1, by decide⟩ k).val < r + 1) := by
                change ¬ (1 ≤ (k.val + 1) % 9 ∧ (k.val + 1) % 9 < r + 1); omega
              split_ifs; rfl
          rw [hF0, hsum_shift, ← mul_add]; congr 1
          have hsplit : (∑ k : Fin 9, if k.val < r + 1 then F k else 0) =
              (∑ k : Fin 9, if k = 0 then F k else 0) +
              (∑ k : Fin 9, if 1 ≤ k.val ∧ k.val < r + 1 then F k else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _
            by_cases hk0 : k = 0
            · subst hk0; simp
            · have hkpos : 1 ≤ k.val := by have := Fin.val_ne_of_ne hk0; omega
              by_cases hkr : k.val < r + 1 <;> simp [hk0, hkpos, hkr]
          rw [hsplit, Finset.sum_ite_eq']; simp
        omega
    rw [add_assoc]; congr 1
    refine (congrArg (· + _) ?_).trans (hcomb witnessList)
    set h := hitMaskRaw zTree fullRayMask ((bs.map fun B => B.image (rotPerm sh)).map maskOf)
    trans (sumListMask h witnessWeights)
    · cases h0 : Nat.beq h 0
      · unfold wTree
        exact sumQTree_buildQTree 4 witnessWeights witnessWeights_len h
      · rw [nbeq_true.mp h0, sumListMask_zero]
    · unfold witnessWeights
      apply sumListMask_eq_map witnessList (fun code => ∀ B ∈ bs, (∑ i ∈ B, decVec code (rotPerm sh i)) = (0 : K5))
      intro i hi
      have hi' : i < witnessCodes.length := by simpa [witnessCodes] using hi
      have htb := hitMaskRaw_testBit (bs.map fun B => B.image (rotPerm sh)) fullRayMask i hi'
      have hfull : fullRayMask.testBit i = true := by
        unfold fullRayMask; rw [nshl_one, testBit_two_pow_sub_one]; simp [hi']
      rw [htb, hfull, Bool.true_and]
      have hcode_eq : witnessCodes[i]'hi' = (witnessList[i]'hi).1 := by simp [witnessCodes]
      rw [hcode_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor <;> intro hall B hB
      · have := hall B hB; rwa [Finset.sum_image (fun x _ y _ hxy => (rotPerm sh).injective hxy)] at this
      · rw [Finset.sum_image (fun x _ y _ hxy => (rotPerm sh).injective hxy)]; exact hall B hB

lemma prodNz0_eq (bs : List (Finset (Fin 9))) (acc : ℤ) :
    prodNz0 (bs.map maskOf) acc = acc * (bs.map fun B => nz0Count B.card).prod := by
  induction bs generalizing acc with
  | nil => simp [prodNz0]
  | cons B rest ih =>
    simp only [List.map_cons, prodNz0, popK_maskOf, List.prod_cons]
    rw [ih]; ring

lemma checkOnePartRot_sound (P : Finset (Finset (Fin 9))) (hP : IsPart2 P)
    (bs : List (Finset (Fin 9))) (hnd : bs.Nodup) (hmem : ∀ B, B ∈ bs ↔ B ∈ P)
    (hchk : checkOnePartRot zTreeLit wTreeLit fullRayMask (bs.map maskOf) = true) :
    (∑ a : Fin 9 → K5, if NZ0 a then yFun a * PartInd P a else (0 : ℤ)) = 0 := by
  rw [zTreeLit_eq, wTreeLit_eq] at hchk
  rw [sum_yFun_partInd P hP]
  unfold checkOnePartRot at hchk
  rw [decide_eq_true_iff, prodNz0_eq, one_mul] at hchk
  -- Relate bs.tail sum to full P sum!
  have hPne : bs ≠ [] := by
    intro he; obtain ⟨B, hBP, _⟩ := hP.2.2 0; have := (hmem B).mpr hBP; rw [he] at this; cases this
  cases hbc : bs with
  | nil => exact (hPne hbc).elim
  | cons B0 tail =>
    subst hbc
    simp only [List.map_cons, List.tail_cons] at hchk
    have ht1 : tail.map maskOf = (tail.map fun B => B.image (rotPerm 0)).map maskOf := by
      simp only [List.map_map]; apply List.map_congr_left; intro B _
      have hid : B.image (rotPerm 0) = B := by
        ext i; simp only [Finset.mem_image]
        exact ⟨fun ⟨j, hj, hji⟩ => by
                 have h0 : rotPerm 0 j = j := Fin.ext (by change (j.val + 0) % 9 = j.val; omega)
                 exact (h0 ▸ hji) ▸ hj,
               fun hi => ⟨i, hi, Fin.ext (by change (i.val + 0) % 9 = i.val; omega)⟩⟩
      simp [hid]
    have ht2 : (tail.map maskOf).map revMask =
        ((tail.map fun B => B.image revPerm).map fun B => B.image (rotPerm 0)).map maskOf := by
      simp only [List.map_map]; apply List.map_congr_left; intro B _
      simp only [Function.comp_apply, revMask_maskOf]
      have hid : (B.image revPerm).image (rotPerm 0) = B.image revPerm := by
        ext i; simp only [Finset.mem_image]
        exact ⟨fun ⟨j, hj, hji⟩ => by
                 have h0 : rotPerm 0 j = j := Fin.ext (by change (j.val + 0) % 9 = j.val; omega)
                 exact (h0 ▸ hji) ▸ hj,
               fun hi => ⟨i, hi, Fin.ext (by change (i.val + 0) % 9 = i.val; omega)⟩⟩
      rw [hid]
    rw [ht2, sumRotK_eq (tail.map fun B => B.image revPerm) 9 le_rfl 0,
        ht1, sumRotK_eq tail 9 le_rfl 0, zero_add] at hchk
    simp only [Fin.val_zero] at hchk
    have hPeq : P = (B0 :: tail).toFinset := by ext B; rw [List.mem_toFinset, hmem]
    have hprod : (∏ B ∈ P, nz0Count B.card) = ((B0 :: tail).map fun B => nz0Count B.card).prod := by
      rw [hPeq, List.prod_toFinset _ hnd]
    -- Show for every p in witnessList, s1_p + s2_p = ∑ d : Fin D, PartInd P (dihVec d (decVec p.1))!
    have htail_iff : ∀ (code : ℕ) (hsum0 : ∑ i : Fin 9, decVec code i = 0) (π : Equiv.Perm (Fin 9)),
        (∀ B ∈ tail, (∑ i ∈ B, decVec code (π i)) = 0) ↔
        (∀ B ∈ P, (∑ i ∈ B, decVec code (π i)) = 0) := by
      intro code hsum0 π
      constructor
      · intro ht B hBP
        have hBm : B ∈ B0 :: tail := (hmem B).mpr hBP
        rcases List.mem_cons.mp hBm with hBeq | hBt
        · subst hBeq
          have hdisj : (P : Set (Finset (Fin 9))).PairwiseDisjoint id := fun X hX Y hY hne =>
            hP.2.1 X hX Y hY hne
          have htot : ∑ X ∈ P, ∑ i ∈ X, decVec code (π i) = 0 := by
            change ∑ X ∈ P, ∑ i ∈ id X, decVec code (π i) = 0
            rw [← Finset.sum_biUnion hdisj, part_biUnion_univ hP, Equiv.sum_comp π, hsum0]
          rw [← Finset.add_sum_erase _ _ hBP] at htot
          have herase : ∑ X ∈ P.erase B, ∑ i ∈ X, decVec code (π i) = 0 := by
            apply Finset.sum_eq_zero; intro X hX
            rw [Finset.mem_erase] at hX
            have hXm := (hmem X).mpr hX.2
            rcases List.mem_cons.mp hXm with rfl | hXt
            · exact (hX.1 rfl).elim
            · exact ht X hXt
          rw [herase, add_zero] at htot; exact htot
        · exact ht B hBt
      · intro hP_all B hBt
        exact hP_all B ((hmem B).mp (List.mem_cons_of_mem _ hBt))
    have hcomb_list : ∀ (l : List (ℕ × ℤ)),
        (∀ p ∈ l, (∑ i : Fin 9, decVec p.1 i) = 0) →
        (l.map fun p => p.2 * ∑ k : Fin 9, if k.val < 9 then
          (if (∀ B ∈ tail, (∑ i ∈ B, decVec p.1 (rotPerm ⟨(0 + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
           then (1 : ℤ) else 0) else 0).sum +
        (l.map fun p => p.2 * ∑ k : Fin 9, if k.val < 9 then
          (if (∀ B ∈ tail.map (fun B => B.image revPerm),
              (∑ i ∈ B, decVec p.1 (rotPerm ⟨(0 + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
           then (1 : ℤ) else 0) else 0).sum =
        (l.map fun p => p.2 * ∑ d : Fin 18, PartInd P (dihVec d (decVec p.1))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons p ps ih =>
        intro hzs
        simp only [List.map_cons, List.sum_cons]
        have hp0 : (∑ i : Fin 9, decVec p.1 i) = 0 := hzs p (List.mem_cons_self ..)
        have hih := ih (fun q hq => hzs q (List.mem_cons_of_mem _ hq))
        have hterm :
            (p.2 * ∑ k : Fin 9, if k.val < 9 then
              (if (∀ B ∈ tail, (∑ i ∈ B, decVec p.1 (rotPerm ⟨(0 + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
               then (1 : ℤ) else 0) else 0) +
            (p.2 * ∑ k : Fin 9, if k.val < 9 then
              (if (∀ B ∈ tail.map (fun B => B.image revPerm),
                  (∑ i ∈ B, decVec p.1 (rotPerm ⟨(0 + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5))
               then (1 : ℤ) else 0) else 0) =
            p.2 * ∑ d : Fin 18, PartInd P (dihVec d (decVec p.1)) := by
          rw [← mul_add]; congr 1
          -- Split Fin D into d < K and d >= K!
          have hsplitD : (∑ d : Fin 18, PartInd P (dihVec d (decVec p.1))) =
              (∑ k : Fin 9, PartInd P (dihVec ⟨k.val, by omega⟩ (decVec p.1))) +
              (∑ k : Fin 9, PartInd P (dihVec ⟨k.val + 9, by omega⟩ (decVec p.1))) := by
            let eD : Fin 9 ⊕ Fin 9 ≃ Fin 18 :=
              { toFun := Sum.elim (fun k => ⟨k.val, by omega⟩) (fun k => ⟨k.val + 9, by omega⟩)
                invFun := fun d => if h : d.val < 9 then Sum.inl ⟨d.val, h⟩ else Sum.inr ⟨d.val - 9, by omega⟩
                left_inv := fun s => by cases s with | inl k => simp [k.isLt] | inr k => simp [show ¬ (k.val + 9 < 9) by omega]
                right_inv := fun d => by
                  by_cases h : d.val < 9
                  · simp [h]
                  · simp [h]; apply Fin.ext; simp; omega }
            rw [← Equiv.sum_comp eD, Fintype.sum_sum_type]
            rfl
          rw [hsplitD]
          congr 1
          · apply Finset.sum_congr rfl; intro k _
            simp only [k.isLt, ↓reduceIte, PartInd, dihVec]
            have hperm : dihPerm ⟨k.val, by omega⟩ = rotPerm ⟨(0 + k.val) % 9, Nat.mod_lt _ (by decide)⟩ := by
              unfold dihPerm; simp only [k.isLt, ↓reduceDIte]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt k.isLt]
            have hiff_k : (∀ B ∈ tail, (∑ i ∈ B, decVec p.1 (rotPerm ⟨(0 + k.val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5)) ↔
                (∀ B ∈ P, (∑ i ∈ B, decVec p.1 (dihPerm ⟨k.val, by omega⟩ i)) = (0 : K5)) := by
              rw [hperm]; exact htail_iff p.1 hp0 _
            exact ite_congr (propext hiff_k) (fun _ => rfl) (fun _ => rfl)
          · let negK : Equiv.Perm (Fin 9) :=
              { toFun := fun k => ⟨(9 - k.val) % 9, Nat.mod_lt _ (by decide)⟩
                invFun := fun k => ⟨(9 - k.val) % 9, Nat.mod_lt _ (by decide)⟩
                left_inv := fun k => Fin.ext (by dsimp only; have := k.isLt; omega)
                right_inv := fun k => Fin.ext (by dsimp only; have := k.isLt; omega) }
            rw [← Equiv.sum_comp negK]
            apply Finset.sum_congr rfl; intro k _
            simp only [(negK k).isLt, ↓reduceIte, PartInd, dihVec]
            have hiff1 : (∀ B ∈ tail.map (fun B => B.image revPerm),
                (∑ i ∈ B, decVec p.1 (rotPerm ⟨(0 + (negK k).val) % 9, Nat.mod_lt _ (by decide)⟩ i)) = (0 : K5)) ↔
                (∀ B ∈ tail, (∑ i ∈ B, decVec p.1 (dihPerm ⟨k.val + 9, by omega⟩ i)) = (0 : K5)) := by
              simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
              have harg : ∀ i : Fin 9,
                  rotPerm ⟨(0 + (negK k).val) % 9, Nat.mod_lt _ (by decide)⟩ (revPerm i) =
                  dihPerm ⟨k.val + 9, by omega⟩ i := by
                intro i
                unfold dihPerm; simp only [show ¬ (k.val + 9 < 9) by omega, ↓reduceDIte]
                apply Fin.ext
                simp only [rotPerm, revPerm, rotFun, revFun, Equiv.trans_apply, Equiv.coe_fn_mk, negK]
                have := i.isLt; have := k.isLt; omega
              constructor <;> intro hall B hB
              · have h1 := hall B hB
                rw [Finset.sum_image (fun x _ y _ hxy => revPerm.injective hxy)] at h1
                simpa only [harg] using h1
              · rw [Finset.sum_image (fun x _ y _ hxy => revPerm.injective hxy)]
                simpa only [harg] using hall B hB
            have hiff2 := hiff1.trans (htail_iff p.1 hp0 (dihPerm ⟨k.val + 9, by omega⟩))
            exact ite_congr (propext hiff2) (fun _ => rfl) (fun _ => rfl)
        omega
    rw [hcomb_list witnessList (fun p hp => (checkVecExt_sound p.1 (List.all_eq_true.mp witness_all_ext p hp)).1.2)] at hchk
    rw [hprod]
    exact hchk

-- ============================================================
-- Dihedral invariance & submask-jumping enumeration soundness
-- ============================================================
def dihPart (d : Fin 18) (P : Finset (Finset (Fin 9))) : Finset (Finset (Fin 9)) :=
  P.image (fun B => B.image (dihPerm d))

lemma isPart2_dihPart (d : Fin 18) {P : Finset (Finset (Fin 9))} (hP : IsPart2 P) :
    IsPart2 (dihPart d P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B' hB'; obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
    rw [Finset.card_image_of_injective _ (dihPerm d).injective]; exact hP.1 B hBP
  · intro B' hB' C' hC' hne
    obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
    obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hC'
    have hBC : B ≠ C := fun h => hne (h ▸ rfl)
    rw [Finset.disjoint_left]; intro x hxB hxC
    obtain ⟨u, huB, rfl⟩ := Finset.mem_image.mp hxB
    obtain ⟨v, hvC, huv⟩ := Finset.mem_image.mp hxC
    exact Finset.disjoint_left.mp (hP.2.1 B hBP C hCP hBC) huB ((dihPerm d).injective huv ▸ hvC)
  · intro i
    obtain ⟨B, hBP, hiB⟩ := hP.2.2 ((dihPerm d).symm i)
    refine ⟨B.image (dihPerm d), Finset.mem_image.mpr ⟨B, hBP, rfl⟩,
      Finset.mem_image.mpr ⟨(dihPerm d).symm i, hiB, (dihPerm d).apply_symm_apply i⟩⟩

lemma dihPerm_comp (d1 d2 : Fin 18) : ∃ d3 : Fin 18, ∀ i : Fin 9, dihPerm d1 (dihPerm d2 i) = dihPerm d3 i := by
  fin_cases d1 <;> fin_cases d2 <;> decide

lemma dih_group_sum (P : Finset (Finset (Fin 9))) (v : Fin 9 → K5) (d0 : Fin 18) :
    (∑ d : Fin 18, PartInd (dihPart d0 P) (dihVec d v)) =
      ∑ d : Fin 18, PartInd P (dihVec d v) := by
  have hpi : ∀ d : Fin 18, PartInd (dihPart d0 P) (dihVec d v) =
      PartInd P (fun i => v (dihPerm d (dihPerm d0 i))) := by
    intro d; unfold PartInd dihPart dihVec
    have hiff : (∀ B' ∈ P.image (fun B => B.image (dihPerm d0)), (∑ j ∈ B', v (dihPerm d j)) = 0) ↔
        (∀ B ∈ P, (∑ i ∈ B, v (dihPerm d (dihPerm d0 i))) = 0) := by
      constructor
      · intro h B hB
        have := h (B.image (dihPerm d0)) (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
        rwa [Finset.sum_image (fun x _ y _ hxy => (dihPerm d0).injective hxy)] at this
      · intro h B' hB'
        obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
        rw [Finset.sum_image (fun x _ y _ hxy => (dihPerm d0).injective hxy)]; exact h B hBP
    simp only [hiff]
  simp_rw [hpi]
  choose f hf using fun d => dihPerm_comp d d0
  have hinj : Function.Injective f := by
    intro a b hab; apply dihPerm_inj; ext i
    have h1 := hf a ((dihPerm d0).symm i); have h2 := hf b ((dihPerm d0).symm i)
    rw [Equiv.apply_symm_apply] at h1 h2; rw [h1, h2, hab]
  have hfb : Function.Bijective f := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hcongr : ∀ d : Fin 18, PartInd P (fun i => v (dihPerm d (dihPerm d0 i))) = PartInd P (dihVec (f d) v) := by
    intro d; congr 1; funext i; exact congrArg v (hf d i)
  simp_rw [hcongr]
  exact Equiv.sum_comp (Equiv.ofBijective f hfb) (fun d => PartInd P (dihVec d v))

lemma sum_yFun_dihPart (d0 : Fin 18) (P : Finset (Finset (Fin 9))) (hP : IsPart2 P) :
    (∑ a : Fin 9 → K5, if NZ0 a then yFun a * PartInd (dihPart d0 P) a else (0 : ℤ)) =
      ∑ a : Fin 9 → K5, if NZ0 a then yFun a * PartInd P a else (0 : ℤ) := by
  rw [sum_yFun_partInd (dihPart d0 P) (isPart2_dihPart d0 hP), sum_yFun_partInd P hP]
  have hprod : (∏ B' ∈ dihPart d0 P, nz0Count B'.card) = ∏ B ∈ P, nz0Count B.card := by
    unfold dihPart; rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun B _ => by rw [Finset.card_image_of_injective _ (dihPerm d0).injective]
    · intro B _ C _ hBC; dsimp only at hBC; ext i
      constructor <;> intro hi
      · have h1 : dihPerm d0 i ∈ B.image (dihPerm d0) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        rw [hBC] at h1; obtain ⟨j, hjC, hji⟩ := Finset.mem_image.mp h1; exact (dihPerm d0).injective hji ▸ hjC
      · have h1 : dihPerm d0 i ∈ C.image (dihPerm d0) := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        rw [← hBC] at h1; obtain ⟨j, hjB, hji⟩ := Finset.mem_image.mp h1; exact (dihPerm d0).injective hji ▸ hjB
  rw [hprod]; congr 2; apply congrArg List.sum; apply List.map_congr_left; intro p _
  rw [dih_group_sum P (decVec p.1) d0]

lemma dihMask_eq (d : Fin 18) (B : Finset (Fin 9)) :
    dihMask d.val (maskOf B) = maskOf (B.image (dihPerm d)) := by
  have hbit : ∀ i : Fin 9, Nat.beq (Nat.land (maskOf B) (2 ^ i.val)) 0 = !(decide (i ∈ B)) := by
    intro i; rw [land_two_pow_zero, testBit_maskOf]
  have hR : maskOf (B.image (dihPerm d)) = ∑ i : Fin 9, if i ∈ B then 2 ^ (dihPerm d i).val else 0 := by
    unfold maskOf
    rw [Finset.sum_image (fun x _ y _ hxy => (dihPerm d).injective hxy), ← Finset.sum_filter]
    have hfe : Finset.univ.filter (fun i : Fin 9 => i ∈ B) = B := by ext x; simp
    rw [hfe]
  rw [hR, sum_finK]; unfold dihMask
  have h0 : Nat.beq (Nat.land (maskOf B) 1) 0 = !(decide ((⟨0, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨0, by decide⟩
  have h1 : Nat.beq (Nat.land (maskOf B) 2) 0 = !(decide ((⟨1, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨1, by decide⟩
  have h2 : Nat.beq (Nat.land (maskOf B) 4) 0 = !(decide ((⟨2, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨2, by decide⟩
  have h3 : Nat.beq (Nat.land (maskOf B) 8) 0 = !(decide ((⟨3, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨3, by decide⟩
  have h4 : Nat.beq (Nat.land (maskOf B) 16) 0 = !(decide ((⟨4, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨4, by decide⟩
  have h5 : Nat.beq (Nat.land (maskOf B) 32) 0 = !(decide ((⟨5, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨5, by decide⟩
  have h6 : Nat.beq (Nat.land (maskOf B) 64) 0 = !(decide ((⟨6, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨6, by decide⟩
  have h7 : Nat.beq (Nat.land (maskOf B) 128) 0 = !(decide ((⟨7, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨7, by decide⟩
  have h8 : Nat.beq (Nat.land (maskOf B) 256) 0 = !(decide ((⟨8, by decide⟩ : Fin 9) ∈ B)) := hbit ⟨8, by decide⟩
  have hc : ∀ (b : Bool) (x : ℕ), (if (!b) = true then 0 else x) = (if b = true then x else 0) := by
    intro b x; cases b <;> rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [hc, decide_eq_true_eq, nshl_one]
  have hd : ∀ i : Fin 9, (dihPerm d i).val =
      if d.val < 9 then (i.val + d.val) % 9 else 8 - ((i.val + (d.val - 9)) % 9) := by
    intro i; unfold dihPerm; split_ifs <;> rfl
  rw [hd ⟨0, by decide⟩, hd ⟨1, by decide⟩, hd ⟨2, by decide⟩, hd ⟨3, by decide⟩, hd ⟨4, by decide⟩, hd ⟨5, by decide⟩, hd ⟨6, by decide⟩, hd ⟨7, by decide⟩, hd ⟨8, by decide⟩]

lemma minDihAux_le (m : ℕ) : ∀ n best, minDihAux m n best ≤ best ∧ ∀ d < n, minDihAux m n best ≤ dihMask d m := by
  intro n
  induction n with
  | zero => intro best; exact ⟨le_rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    intro best; unfold minDihAux
    have ⟨h1, h2⟩ := ih (if dihMask n m < best then dihMask n m else best)
    refine ⟨le_trans h1 (by split_ifs <;> omega), fun d hd => ?_⟩
    by_cases hdn : d < n
    · exact h2 d hdn
    · have heq : d = n := by omega
      subst heq; exact le_trans h1 (by split_ifs <;> omega)

lemma minDihAux_ge (m m0 : ℕ) : ∀ n best, m0 ≤ best → (∀ d < n, m0 ≤ dihMask d m) → m0 ≤ minDihAux m n best := by
  intro n
  induction n with
  | zero => intro best hb _; exact hb
  | succ n ih =>
    intro best hb hall; unfold minDihAux; apply ih
    · split_ifs
      · exact hall n (Nat.lt_succ_self n)
      · exact hb
    · intro d hd; exact hall d (Nat.lt_succ_of_lt hd)

lemma le_minDihMask_of (m m0 : ℕ) (h0 : m0 ≤ m) (hall : ∀ d : Fin 18, m0 ≤ dihMask d.val m) :
    m0 ≤ minDihMask m :=
  minDihAux_ge m m0 18 m h0 (fun d hd => hall ⟨d, hd⟩)

lemma checkMinDihAux_sound : ∀ n, checkMinDihAux n = true → ∀ m < n, zGet minDihTree m = minDihMask m := by
  intro n
  induction n with
  | zero => intro _ _ h; exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro h m hm; unfold checkMinDihAux at h
    cases heq : Nat.beq (zGet minDihTree n) (minDihMask n)
    · rw [heq] at h; cases h
    · rw [heq] at h
      by_cases hlt : m < n
      · exact ih h m hlt
      · have hmn : m = n := by omega
        subst hmn; exact nbeq_true.mp heq

lemma zGet_minDihTree {m : ℕ} (hm : m < 512) : zGet minDihTree m = minDihMask m :=
  checkMinDihAux_sound 512 checkMinDih_ok m hm

lemma firstBitK_mem {S : Finset (Fin 9)} (hS : S.Nonempty) :
    ∃ h : firstBitK (maskOf S) < 9, ⟨firstBitK (maskOf S), h⟩ ∈ S := by
  have hbit : ∀ i : Fin 9, (!Nat.beq (Nat.land (maskOf S) (2 ^ i.val)) 0) = decide (i ∈ S) := by
    intro i; rw [land_two_pow_zero, testBit_maskOf, Bool.not_not]
  unfold firstBitK
  have h0 : (!Nat.beq (Nat.land (maskOf S) 1) 0) = decide ((⟨0, by decide⟩ : Fin 9) ∈ S) := hbit ⟨0, by decide⟩
  have h1 : (!Nat.beq (Nat.land (maskOf S) 2) 0) = decide ((⟨1, by decide⟩ : Fin 9) ∈ S) := hbit ⟨1, by decide⟩
  have h2 : (!Nat.beq (Nat.land (maskOf S) 4) 0) = decide ((⟨2, by decide⟩ : Fin 9) ∈ S) := hbit ⟨2, by decide⟩
  have h3 : (!Nat.beq (Nat.land (maskOf S) 8) 0) = decide ((⟨3, by decide⟩ : Fin 9) ∈ S) := hbit ⟨3, by decide⟩
  have h4 : (!Nat.beq (Nat.land (maskOf S) 16) 0) = decide ((⟨4, by decide⟩ : Fin 9) ∈ S) := hbit ⟨4, by decide⟩
  have h5 : (!Nat.beq (Nat.land (maskOf S) 32) 0) = decide ((⟨5, by decide⟩ : Fin 9) ∈ S) := hbit ⟨5, by decide⟩
  have h6 : (!Nat.beq (Nat.land (maskOf S) 64) 0) = decide ((⟨6, by decide⟩ : Fin 9) ∈ S) := hbit ⟨6, by decide⟩
  have h7 : (!Nat.beq (Nat.land (maskOf S) 128) 0) = decide ((⟨7, by decide⟩ : Fin 9) ∈ S) := hbit ⟨7, by decide⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  by_cases c0 : (⟨0, by decide⟩ : Fin 9) ∈ S
  · simp only [c0, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
  · simp only [c0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : (⟨1, by decide⟩ : Fin 9) ∈ S
    · simp only [c1, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
    · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : (⟨2, by decide⟩ : Fin 9) ∈ S
      · simp only [c2, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases c3 : (⟨3, by decide⟩ : Fin 9) ∈ S
        · simp only [c3, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
        · simp only [c3, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases c4 : (⟨4, by decide⟩ : Fin 9) ∈ S
          · simp only [c4, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
          · simp only [c4, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases c5 : (⟨5, by decide⟩ : Fin 9) ∈ S
            · simp only [c5, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
            · simp only [c5, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases c6 : (⟨6, by decide⟩ : Fin 9) ∈ S
              · simp only [c6, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
              · simp only [c6, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases c7 : (⟨7, by decide⟩ : Fin 9) ∈ S
                · simp only [c7, decide_true, ↓reduceIte]; exact ⟨by decide, trivial⟩
                · simp only [c7, decide_false, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨by decide, ?_⟩
                  obtain ⟨x, hx⟩ := hS
                  fin_cases x <;> first | exact (c0 hx).elim | exact (c1 hx).elim | exact (c2 hx).elim | exact (c3 hx).elim | exact (c4 hx).elim | exact (c5 hx).elim | exact (c6 hx).elim | exact (c7 hx).elim | exact hx


-- Submask-jumping correctness!
lemma land_le_left (a b : ℕ) : Nat.land a b ≤ a := by
  change a &&& b ≤ a; exact Nat.and_le_left

lemma land_pred_submask : ∀ (n b x rem : ℕ), b < 2 ^ n →
    Nat.land b rem = b → Nat.land x rem = x → x < b → x ≤ Nat.land (b - 1) rem := by
  intro n
  induction n with
  | zero => intro b x _ hb _ _ hxb; omega
  | succ n ih =>
    intro b x rem hbn hbr hxr hxb
    have hdiv_land : ∀ u v : ℕ, Nat.land u v = 2 * Nat.land (u / 2) (v / 2) + (u % 2) * (v % 2) := by
      intro u v
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero =>
        rw [testBit_nland, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
        rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp [hu, hv]
      | succ k =>
        rw [testBit_nland, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hlt : (u % 2) * (v % 2) < 2 := by
          rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
          rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp [hu, hv]
        have hdiv : (2 * Nat.land (u / 2) (v / 2) + (u % 2) * (v % 2)) / 2 = Nat.land (u / 2) (v / 2) := by omega
        rw [hdiv, testBit_nland]
    have hbr_d : Nat.land (b / 2) (rem / 2) = b / 2 := by
      have := hdiv_land b rem; rw [hbr] at this
      have hle : Nat.land (b / 2) (rem / 2) ≤ b / 2 := land_le_left _ _
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one rem with hr | hr <;> (rw [hb, hr] at this; omega)
    have hxr_d : Nat.land (x / 2) (rem / 2) = x / 2 := by
      have := hdiv_land x rem; rw [hxr] at this
      have hle : Nat.land (x / 2) (rem / 2) ≤ x / 2 := land_le_left _ _
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one rem with hr | hr <;> (rw [hx, hr] at this; omega)
    have hx_bit : x % 2 ≤ rem % 2 := by
      have := hdiv_land x rem; rw [hxr, hxr_d] at this
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one rem with hr | hr <;> (rw [hx, hr] at this; omega)
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · have hb_pos : 0 < b / 2 := by omega
      have hx_lt : x / 2 < b / 2 := by omega
      have hsub_div : (b - 1) / 2 = b / 2 - 1 := by omega
      have hsub_mod : (b - 1) % 2 = 1 := by omega
      have hstep := ih (b / 2) (x / 2) (rem / 2) (by rw [Nat.pow_succ] at hbn; omega) hbr_d hxr_d hx_lt
      rw [hdiv_land (b - 1) rem, hsub_div, hsub_mod]
      omega
    · have hsub_div : (b - 1) / 2 = b / 2 := by omega
      have hsub_mod : (b - 1) % 2 = 0 := by omega
      rw [hdiv_land (b - 1) rem, hsub_div, hsub_mod, hbr_d]
      omega

lemma land_idem_right (a r : ℕ) : Nat.land (Nat.land a r) r = Nat.land a r := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_nland, testBit_nland]; cases a.testBit k <;> cases r.testBit k <;> rfl

lemma checkSubMask_sound {go : ℕ → List ℕ → Bool} {rem m0 fb : ℕ} {acc : List ℕ} :
    ∀ fuel b, b < fuel → b < 512 → Nat.land b rem = b →
      checkSubMask go rem m0 fb acc fuel b = true →
      ∀ x, 0 < x → x ≤ b → Nat.land x rem = x →
        Nat.beq (Nat.land x fb) 0 = false →
        2 ≤ popK x → m0 ≤ minDihMask x →
        (rem - x = 0 ∨ 2 ≤ popK (rem - x)) →
        go (rem - x) (x :: acc) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ h; exact (Nat.not_lt_zero _ h).elim
  | succ fuel ih =>
    intro b hbf hblt hbr hchk x hxpos hxb hxr hfb hpop hmin hrem
    cases b with
    | zero => exact (Nat.not_lt_zero _ (lt_of_lt_of_le hxpos hxb)).elim
    | succ b0 =>
      simp only [checkSubMask] at hchk
      have hmd : zGet minDihTree (b0 + 1) = minDihMask (b0 + 1) := zGet_minDihTree hblt
      cases hok : (if !Nat.beq (Nat.land (b0 + 1) fb) 0 && decide (2 ≤ popK (b0 + 1)) &&
          decide (m0 ≤ zGet minDihTree (b0 + 1)) then
          if Nat.beq (rem - (b0 + 1)) 0 || decide (2 ≤ popK (rem - (b0 + 1))) then
            go (rem - (b0 + 1)) ((b0 + 1) :: acc)
          else true
        else true)
      · rw [hok] at hchk; cases hchk
      · rw [hok] at hchk
        by_cases heq : x = b0 + 1
        · subst heq
          rw [hmd] at hok
          simp only [hfb, Bool.not_false, decide_eq_true hpop, decide_eq_true hmin, Bool.and_self, ↓reduceIte] at hok
          rcases hrem with hr0 | hr2
          · have hb0 : Nat.beq (rem - (b0 + 1)) 0 = true := nbeq_true.mpr hr0
            simp only [hb0, Bool.true_or, ↓reduceIte] at hok; exact hok
          · have hb2 : decide (2 ≤ popK (rem - (b0 + 1))) = true := decide_eq_true hr2
            simp only [hb2, Bool.or_true, ↓reduceIte] at hok; exact hok
        · have hlt : x < b0 + 1 := by omega
          have hnext_le : Nat.land b0 rem ≤ b0 := land_le_left b0 rem
          have hxb' : x ≤ Nat.land b0 rem :=
            land_pred_submask 9 (b0 + 1) x rem (by change b0 + 1 < 512; exact hblt) hbr hxr hlt
          exact ih (Nat.land b0 rem) (by omega) (by omega) (land_idem_right b0 rem) hchk
            x hxpos hxb' hxr hfb hpop hmin hrem

lemma checkRemFast_pos_eq (fuel rem m0 : ℕ) (hpos : 0 < rem) (acc : List ℕ) :
    checkRemFast zTreeLit wTreeLit fullRayMask (fuel + 1) rem m0 acc =
      checkSubMask (fun rem' acc' => checkRemFast zTreeLit wTreeLit fullRayMask fuel rem' m0 acc')
        rem m0 (Nat.shiftLeft 1 (firstBitK rem)) acc (rem + 1) rem := by
  cases rem with
  | zero => omega
  | succ r => rfl

lemma maskOf_subset_land_eq {B S : Finset (Fin 9)} (h : B ⊆ S) :
    Nat.land (maskOf B) (maskOf S) = maskOf B := by
  apply Nat.eq_of_testBit_eq; intro k; rw [testBit_nland]
  by_cases hk : k < 9
  · rw [testBit_maskOf B ⟨k, hk⟩, testBit_maskOf S ⟨k, hk⟩]
    by_cases hB : (⟨k, hk⟩ : Fin 9) ∈ B
    · simp [hB, h hB]
    · simp [hB]
  · rw [testBit_maskOf_ge B (by omega)]; simp

lemma maskOf_mem_land {B : Finset (Fin 9)} {i : Fin 9} (hi : i ∈ B) :
    Nat.beq (Nat.land (maskOf B) (Nat.shiftLeft 1 i.val)) 0 = false := by
  rw [nshl_one, land_two_pow_zero, testBit_maskOf]; simp [hi]

lemma maskOf_lt (B : Finset (Fin 9)) : maskOf B < 512 := by
  have hle : maskOf B ≤ maskOf (Finset.univ : Finset (Fin 9)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [maskOf_univ] at hle; omega

lemma checkRemFast_sound (fuel : ℕ) :
    ∀ (Q : Finset (Finset (Fin 9))) (acc : List (Finset (Fin 9))) (m0 : ℕ),
      Q.card < fuel →
      (∀ B ∈ Q, 2 ≤ B.card) →
      (∀ B ∈ Q, ∀ C ∈ Q, B ≠ C → Disjoint B C) →
      (∀ B ∈ Q, m0 ≤ minDihMask (maskOf B)) →
      checkRemFast zTreeLit wTreeLit fullRayMask fuel (maskOf (Q.biUnion id)) m0 (acc.map maskOf) = true →
      ∃ bs : List (Finset (Fin 9)), bs.Nodup ∧ (∀ B, B ∈ bs ↔ B ∈ Q) ∧
        checkOnePartRot zTreeLit wTreeLit fullRayMask ((bs ++ acc).map maskOf) = true := by
  induction fuel with
  | zero => intro _ _ _ h; exact (Nat.not_lt_zero _ h).elim
  | succ fuel ih =>
    intro Q acc m0 hcard hsz hdisj hmin hchk
    by_cases hQe : Q = ∅
    · subst hQe; simp only [Finset.biUnion_empty, maskOf, Finset.sum_empty] at hchk
      unfold checkRemFast at hchk; exact ⟨[], List.nodup_nil, by simp, hchk⟩
    · have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQe
      have hSne : (Q.biUnion id).Nonempty := by
        obtain ⟨B, hBQ⟩ := hQne
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < B.card by have := hsz B hBQ; omega)
        exact ⟨x, Finset.mem_biUnion.mpr ⟨B, hBQ, hx⟩⟩
      have hrem_pos : 0 < maskOf (Q.biUnion id) := by
        obtain ⟨x, hx⟩ := hSne
        have hle : 2 ^ x.val ≤ maskOf (Q.biUnion id) :=
          Finset.single_le_sum (f := fun i : Fin 9 => 2 ^ i.val) (fun _ _ => Nat.zero_le _) hx
        have hpos : 0 < 2 ^ x.val := Nat.two_pow_pos _; omega
      rw [checkRemFast_pos_eq fuel _ m0 hrem_pos] at hchk
      obtain ⟨hfb_lt, hfb_mem⟩ := firstBitK_mem hSne
      let x0 : Fin 9 := ⟨firstBitK (maskOf (Q.biUnion id)), hfb_lt⟩
      obtain ⟨B0, hB0Q, hx0B0⟩ := Finset.mem_biUnion.mp hfb_mem
      have hB0_sub : B0 ⊆ Q.biUnion id := fun u hu => Finset.mem_biUnion.mpr ⟨B0, hB0Q, hu⟩
      have hB0_le : maskOf B0 ≤ maskOf (Q.biUnion id) :=
        Finset.sum_le_sum_of_subset_of_nonneg hB0_sub fun _ _ _ => Nat.zero_le _
      have hB0_pos : 0 < maskOf B0 := by
        have hle : 2 ^ x0.val ≤ maskOf B0 :=
          Finset.single_le_sum (f := fun i : Fin 9 => 2 ^ i.val) (fun _ _ => Nat.zero_le _) hx0B0
        have hpos : 0 < 2 ^ x0.val := Nat.two_pow_pos _; omega
      have hQ'_disj : Disjoint B0 ((Q.erase B0).biUnion id) := by
        rw [Finset.disjoint_left]; intro u huB0 huR
        obtain ⟨C, hCQ', huC⟩ := Finset.mem_biUnion.mp huR
        rw [Finset.mem_erase] at hCQ'
        exact Finset.disjoint_left.mp (hdisj B0 hB0Q C hCQ'.2 hCQ'.1.symm) huB0 huC
      have hunion : B0 ∪ (Q.erase B0).biUnion id = Q.biUnion id := by
        ext u; simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_erase]
        constructor
        · rintro (hu | ⟨C, ⟨_, hCQ⟩, huC⟩)
          · exact ⟨B0, hB0Q, hu⟩
          · exact ⟨C, hCQ, huC⟩
        · rintro ⟨C, hCQ, huC⟩
          by_cases hCB : C = B0
          · exact Or.inl (hCB ▸ huC)
          · exact Or.inr ⟨C, ⟨hCB, hCQ⟩, huC⟩
      have hsub_mask : maskOf (Q.biUnion id) - maskOf B0 = maskOf ((Q.erase B0).biUnion id) := by
        have hadd := maskOf_disj_add hQ'_disj; rw [hunion] at hadd; omega
      have hrem_cond : maskOf (Q.biUnion id) - maskOf B0 = 0 ∨
          2 ≤ popK (maskOf (Q.biUnion id) - maskOf B0) := by
        rw [hsub_mask, popK_maskOf]
        by_cases he : Q.erase B0 = ∅
        · left; simp [he, maskOf]
        · right
          obtain ⟨C, hCQ'⟩ := Finset.nonempty_iff_ne_empty.mpr he
          have hCsub : C ⊆ (Q.erase B0).biUnion id := fun u hu => Finset.mem_biUnion.mpr ⟨C, hCQ', hu⟩
          exact le_trans (hsz C (Finset.mem_of_mem_erase hCQ')) (Finset.card_le_card hCsub)
      have hgo := checkSubMask_sound (maskOf (Q.biUnion id) + 1) (maskOf (Q.biUnion id)) (by omega)
        (maskOf_lt _) (maskOf_subset_land_eq (Finset.Subset.refl _)) hchk (maskOf B0) hB0_pos hB0_le
        (maskOf_subset_land_eq hB0_sub) (maskOf_mem_land hx0B0)
        (by rw [popK_maskOf]; exact hsz B0 hB0Q) (hmin B0 hB0Q) hrem_cond
      rw [hsub_mask] at hgo
      have hQpos : 0 < Q.card := Finset.card_pos.mpr hQne
      have hcard' : (Q.erase B0).card < fuel := by rw [Finset.card_erase_of_mem hB0Q]; omega
      obtain ⟨bs', hnd', hmem', hchk'⟩ := ih (Q.erase B0) (B0 :: acc) m0 hcard'
        (fun B hB => hsz B (Finset.mem_of_mem_erase hB))
        (fun B hB C hC => hdisj B (Finset.mem_of_mem_erase hB) C (Finset.mem_of_mem_erase hC))
        (fun B hB => hmin B (Finset.mem_of_mem_erase hB)) hgo
      have hB0_not : B0 ∉ bs' := fun h => (Finset.notMem_erase B0 Q) ((hmem' B0).mp h)
      refine ⟨bs' ++ [B0], List.nodup_append.mpr ⟨hnd', List.nodup_singleton B0, fun x hx y hy => ?_⟩, ?_, ?_⟩
      · rw [List.mem_singleton] at hy; subst hy; exact fun heq => hB0_not (heq ▸ hx)
      · intro B; simp only [List.mem_append, List.mem_singleton, hmem', Finset.mem_erase]
        constructor
        · rintro (⟨_, hBQ⟩ | rfl) <;> assumption
        · intro hBQ; by_cases hBB : B = B0
          · exact Or.inr hBB
          · exact Or.inl ⟨hBB, hBQ⟩
      · simpa [List.append_assoc] using hchk'

lemma checkRangeFast_sound (lo : ℕ) : ∀ len,
    checkRangeFast zTreeLit wTreeLit fullRayMask lo len = true →
    ∀ m0, lo ≤ m0 → m0 < lo + len → m0 < 512 →
      2 ≤ popK m0 → minDihMask m0 = m0 → (511 - m0 = 0 ∨ 2 ≤ popK (511 - m0)) →
      checkRemFast zTreeLit wTreeLit fullRayMask 6 (511 - m0) m0 [m0] = true := by
  intro len
  induction len with
  | zero => intro _ _ h1 h2; omega
  | succ len ih =>
    intro h m0 hlo hhi hlt hpop hmin hrem
    simp only [checkRangeFast] at h
    cases hok : (if decide (2 ≤ popK (lo + len)) && Nat.beq (zGet minDihTree (lo + len)) (lo + len) &&
        (Nat.beq (511 - (lo + len)) 0 || decide (2 ≤ popK (511 - (lo + len)))) then
        checkRemFast zTreeLit wTreeLit fullRayMask 6 (511 - (lo + len)) (lo + len) [lo + len]
      else true)
    · rw [hok] at h; cases h
    · rw [hok] at h
      by_cases hlt' : m0 < lo + len
      · exact ih h m0 hlo hlt' hlt hpop hmin hrem
      · have heq : m0 = lo + len := by omega
        subst heq
        have hmd := zGet_minDihTree hlt
        rw [hmd] at hok
        have hminb : Nat.beq (minDihMask (lo + len)) (lo + len) = true := nbeq_true.mpr hmin
        simp only [decide_eq_true hpop, hminb, Bool.and_self] at hok
        rcases hrem with hr0 | hr2
        · have hb0 : Nat.beq (511 - (lo + len)) 0 = true := nbeq_true.mpr hr0
          simp only [hb0, Bool.true_or, Bool.and_true, ↓reduceIte] at hok; exact hok
        · have hb2 : decide (2 ≤ popK (511 - (lo + len))) = true := decide_eq_true hr2
          simp only [hb2, Bool.or_true, Bool.and_true, ↓reduceIte] at hok; exact hok

lemma ortho_from_all
    (hall_m0 : ∀ m0 < 512, 2 ≤ popK m0 → minDihMask m0 = m0 →
      (511 - m0 = 0 ∨ 2 ≤ popK (511 - m0)) →
      checkRemFast zTreeLit wTreeLit fullRayMask 6 (511 - m0) m0 [m0] = true)
    (P : Finset (Finset (Fin 9))) (hP : IsPart2 P) :
    (∑ a : Fin 9 → K5, if NZ0 a then yFun a * PartInd P a else (0 : ℤ)) = 0 := by
  have hPne : P.Nonempty := by obtain ⟨B, hBP, _⟩ := hP.2.2 0; exact ⟨B, hBP⟩
  have hprod_ne : (P ×ˢ (Finset.univ : Finset (Fin 18))).Nonempty :=
    Finset.Nonempty.product hPne Finset.univ_nonempty
  obtain ⟨⟨B0, d0⟩, hmem0, hmin0⟩ := Finset.exists_min_image
    (P ×ˢ (Finset.univ : Finset (Fin 18))) (fun p => maskOf (p.1.image (dihPerm p.2))) hprod_ne
  rw [Finset.mem_product] at hmem0
  have hB0P : B0 ∈ P := hmem0.1
  rw [← sum_yFun_dihPart d0 P hP]
  let P' := dihPart d0 P
  have hP' : IsPart2 P' := isPart2_dihPart d0 hP
  let B0' := B0.image (dihPerm d0)
  have hB0'P' : B0' ∈ P' := Finset.mem_image.mpr ⟨B0, hB0P, rfl⟩
  let m0 := maskOf B0'
  have hall_le : ∀ B' ∈ P', ∀ d : Fin 18, m0 ≤ dihMask d.val (maskOf B') := by
    intro B' hB' d
    obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
    rw [dihMask_eq]
    obtain ⟨d3, hd3⟩ := dihPerm_comp d d0
    have himg : (B.image (dihPerm d0)).image (dihPerm d) = B.image (dihPerm d3) := by
      rw [Finset.image_image]; exact Finset.image_congr fun i _ => hd3 i
    rw [himg]
    exact hmin0 (B, d3) (Finset.mem_product.mpr ⟨hBP, Finset.mem_univ _⟩)
  have hm0_le : ∀ B' ∈ P', m0 ≤ maskOf B' := by
    intro B' hB'
    have h0 := hall_le B' hB' 0; rw [dihMask_eq] at h0
    have hid : B'.image (dihPerm 0) = B' := by
      ext i; simp only [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, hji⟩
        have : dihPerm 0 j = j := by fin_cases j <;> rfl
        rw [this] at hji; exact hji ▸ hj
      · intro hi; exact ⟨i, hi, by fin_cases i <;> rfl⟩
    rwa [hid] at h0
  have hm0_min : minDihMask m0 = m0 :=
    le_antisymm (minDihAux_le m0 18 m0).1 (le_minDihMask_of m0 m0 le_rfl (hall_le B0' hB0'P'))
  have hm0_lt : m0 < 512 := maskOf_lt B0'
  have hQ_disj : Disjoint B0' ((P'.erase B0').biUnion id) := by
    rw [Finset.disjoint_left]; intro u hu0 huR
    obtain ⟨C, hCP', huC⟩ := Finset.mem_biUnion.mp huR
    rw [Finset.mem_erase] at hCP'
    exact Finset.disjoint_left.mp (hP'.2.1 B0' hB0'P' C hCP'.2 hCP'.1.symm) hu0 huC
  have hunion : B0' ∪ (P'.erase B0').biUnion id = Finset.univ := by
    rw [← part_biUnion_univ hP']; ext u
    simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_erase]
    constructor
    · rintro (hu | ⟨C, ⟨_, hC⟩, huC⟩)
      · exact ⟨B0', hB0'P', hu⟩
      · exact ⟨C, hC, huC⟩
    · rintro ⟨C, hC, huC⟩
      by_cases hCB : C = B0'
      · exact Or.inl (hCB ▸ huC)
      · exact Or.inr ⟨C, ⟨hCB, hC⟩, huC⟩
  have hsub_mask : 511 - m0 = maskOf ((P'.erase B0').biUnion id) := by
    have hadd := maskOf_disj_add hQ_disj; rw [hunion, maskOf_univ] at hadd; omega
  have hrem_cond : 511 - m0 = 0 ∨ 2 ≤ popK (511 - m0) := by
    rw [hsub_mask, popK_maskOf]
    by_cases he : P'.erase B0' = ∅
    · left; simp [he, maskOf]
    · right
      obtain ⟨C, hCP'⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hCsub : C ⊆ (P'.erase B0').biUnion id := fun u hu => Finset.mem_biUnion.mpr ⟨C, hCP', hu⟩
      exact le_trans (hP'.1 C (Finset.mem_of_mem_erase hCP')) (Finset.card_le_card hCsub)
  have htop := hall_m0 m0 hm0_lt (by rw [popK_maskOf]; exact hP'.1 B0' hB0'P') hm0_min hrem_cond
  rw [hsub_mask] at htop
  have hcard_lt : (P'.erase B0').card < 6 := by
    have hsum_card : ∑ B ∈ P', B.card = 9 := by
      have hdisj : (P' : Set (Finset (Fin 9))).PairwiseDisjoint id := fun B hB C hC hne =>
        hP'.2.1 B hB C hC hne
      have h := Finset.card_biUnion hdisj
      rw [part_biUnion_univ hP', Finset.card_univ, Fintype.card_fin] at h; exact h.symm
    have h2card : 2 * P'.card ≤ ∑ B ∈ P', B.card := by
      calc 2 * P'.card = ∑ _B ∈ P', 2 := by simp [mul_comm]
        _ ≤ ∑ B ∈ P', B.card := Finset.sum_le_sum fun B hB => hP'.1 B hB
    rw [Finset.card_erase_of_mem hB0'P']; omega
  obtain ⟨bs', hnd', hmem', hchk'⟩ := checkRemFast_sound 6 (P'.erase B0') [B0'] m0 hcard_lt
    (fun B hB => hP'.1 B (Finset.mem_of_mem_erase hB))
    (fun B hB C hC => hP'.2.1 B (Finset.mem_of_mem_erase hB) C (Finset.mem_of_mem_erase hC))
    (fun B hB => le_minDihMask_of (maskOf B) m0 (hm0_le B (Finset.mem_of_mem_erase hB))
      (hall_le B (Finset.mem_of_mem_erase hB)))
    htop
  have hB0'_not : B0' ∉ bs' := fun h => (Finset.notMem_erase B0' P') ((hmem' B0').mp h)
  apply checkOnePartRot_sound P' hP' (bs' ++ [B0'])
  · exact List.nodup_append.mpr ⟨hnd', List.nodup_singleton B0', fun x hx y hy => by
      rw [List.mem_singleton] at hy; subst hy; exact fun heq => hB0'_not (heq ▸ hx)⟩
  · intro B; simp only [List.mem_append, List.mem_singleton, hmem', Finset.mem_erase]
    constructor
    · rintro (⟨_, hB⟩ | rfl) <;> assumption
    · intro hB; by_cases hBB : B = B0'
      · exact Or.inr hBB
      · exact Or.inl ⟨hBB, hB⟩
  · exact hchk'

end Conjectures.FiveFlow.NineCycleFarkasCertificateAux
