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
import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Lit
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).

namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux

open scoped Classical

abbrev K5 := ZMod 5

lemma k5_mul_ne_zero {x y : K5} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  revert x y hx hy; decide

lemma k5_mul_left_cancel {s x y : K5} (hs : s ≠ 0) (h : s * x = s * y) : x = y := by
  revert s x y hs h; decide

lemma sum_finK {α : Type} [AddCommMonoid α] (f : Fin 11 → α) :
    (∑ i : Fin 11, f i) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

lemma nbeq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  simp [Nat.beq_eq]

lemma nbeq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, nbeq_true]

lemma testBit_nland (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

lemma testBit_nlor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

lemma testBit_nlxor (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) :=
  Nat.testBit_xor a b i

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

lemma fCnt_zero_eq_nz0Count (m : ℕ) (hm : m ≤ 11) : fCnt m 0 = nz0Count m := by
  rw [fCnt_eq_fPair]; simp only [↓reduceIte]
  interval_cases m <;> rfl

lemma sum_nz0_subtype (B : Finset (Fin 11)) :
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

def IsPart2 (P : Finset (Finset (Fin 11))) : Prop :=
  (∀ B ∈ P, 2 ≤ B.card) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  (∀ i : Fin 11, ∃ B ∈ P, i ∈ B)

def PartInd (P : Finset (Finset (Fin 11))) (a : Fin 11 → K5) : ℤ :=
  if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K5)) then (1 : ℤ) else (0 : ℤ)

def NZ0 (a : Fin 11 → K5) : Prop :=
  (∀ i : Fin 11, a i ≠ (0 : K5)) ∧ (∑ i : Fin 11, a i) = (0 : K5)

def PrefixCard (a : Fin 11 → K5) : ℕ :=
  ((Finset.univ : Finset (Fin 11)).image
    (fun i : Fin 11 => ∑ j : Fin 11, if j.val < i.val then a j else (0 : K5))).card

lemma part_biUnion_univ {P : Finset (Finset (Fin 11))} (hP : IsPart2 P) :
    P.biUnion id = Finset.univ := by
  ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]; exact hP.2.2 i

lemma sum_coe_eq_sum (B : Finset (Fin 11)) (a : Fin 11 → K5) :
    (∑ i : B, a i.1) = ∑ i ∈ B, a i := by
  rw [Finset.univ_eq_attach]; exact Finset.sum_attach B a

lemma sum_partInd_eq_prod (P : Finset (Finset (Fin 11))) (hP : IsPart2 P) :
    (∑ a : Fin 11 → K5, if NZ0 a then PartInd P a else (0 : ℤ)) =
      ∏ B ∈ P, nz0Count B.card := by
  have hprod : ∏ B ∈ P, nz0Count B.card =
      ∏ B : P, (∑ f : B.1 → K5, if (∀ i : B.1, f i ≠ 0) ∧ (∑ i : B.1, f i) = 0 then (1 : ℤ) else 0) := by
    rw [← Finset.prod_coe_sort P (fun B => nz0Count B.card)]
    exact Finset.prod_congr rfl fun B _ => (sum_nz0_subtype B.1).symm
  rw [hprod, Fintype.prod_sum]
  have huniq : ∀ i : Fin 11, ∃! B : P, i ∈ B.1 := by
    intro i
    obtain ⟨B, hBP, hiB⟩ := hP.2.2 i
    refine ⟨⟨B, hBP⟩, hiB, ?_⟩
    rintro ⟨C, hCP⟩ hiC
    apply Subtype.ext; by_contra hne
    exact Finset.disjoint_left.mp (hP.2.1 C hCP B hBP hne) hiC hiB
  let blkOf : Fin 11 → P := fun i => Classical.choose (huniq i)
  have hmem_blk : ∀ i : Fin 11, i ∈ (blkOf i).1 := fun i => (Classical.choose_spec (huniq i)).1
  have hblk_eq : ∀ (B : P) (i : Fin 11), i ∈ B.1 → blkOf i = B := fun B i hi =>
    ((Classical.choose_spec (huniq i)).2 B hi).symm
  let e : (Fin 11 → K5) ≃ (∀ B : P, B.1 → K5) :=
    { toFun := fun a B i => a i.1
      invFun := fun g i => g (blkOf i) ⟨i, hmem_blk i⟩
      left_inv := fun _ => rfl
      right_inv := fun g => by
        funext B ⟨i, hi⟩; have hbe : blkOf i = B := hblk_eq B i hi; cases hbe; rfl }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro a _
  have hsum_all : (∀ B ∈ P, ∑ i ∈ B, a i = 0) → ∑ i : Fin 11, a i = 0 := by
    intro hall
    have hdisj : (P : Set (Finset (Fin 11))).PairwiseDisjoint id := fun B hB C hC hne =>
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

def rotFun (sh : Fin 11) (i : Fin 11) : Fin 11 :=
  ⟨(i.val + sh.val) % 11, Nat.mod_lt _ (by decide)⟩

def rotInvFun (sh : Fin 11) (i : Fin 11) : Fin 11 :=
  ⟨(i.val + 11 - sh.val) % 11, Nat.mod_lt _ (by decide)⟩

def rotPerm (sh : Fin 11) : Equiv.Perm (Fin 11) where
  toFun := rotFun sh
  invFun := rotInvFun sh
  left_inv := fun i => Fin.ext (by simp only [rotFun, rotInvFun]; omega)
  right_inv := fun i => Fin.ext (by simp only [rotFun, rotInvFun]; omega)

def revFun (i : Fin 11) : Fin 11 := ⟨10 - i.val, by omega⟩

def revPerm : Equiv.Perm (Fin 11) where
  toFun := revFun
  invFun := revFun
  left_inv := fun i => Fin.ext (by simp only [revFun]; omega)
  right_inv := fun i => Fin.ext (by simp only [revFun]; omega)

def dihPerm (d : Fin 22) : Equiv.Perm (Fin 11) :=
  if h : d.val < 11 then rotPerm ⟨d.val, h⟩
  else (rotPerm ⟨d.val - 11, by omega⟩).trans revPerm

lemma dihPerm_inj (a b : Fin 22) (h : dihPerm a = dihPerm b) : a = b := by
  by_contra hne
  have : ∀ x y : Fin 22, x ≠ y → ∃ i : Fin 11, dihPerm x i ≠ dihPerm y i := by decide
  obtain ⟨i, hi⟩ := this a b hne
  exact hi (congrArg (fun p => p i) h)

def scaleOf (s : Fin 4) : K5 := ((s.val + 1 : ℕ) : K5)

lemma scaleOf_ne_zero (s : Fin 4) : scaleOf s ≠ 0 := by fin_cases s <;> decide

def actVec (d : Fin 22) (s : Fin 4) (a : Fin 11 → K5) : Fin 11 → K5 :=
  fun i => scaleOf s * a (dihPerm d i)

def dihVec (d : Fin 22) (a : Fin 11 → K5) : Fin 11 → K5 :=
  fun i => a (dihPerm d i)

lemma nz0_actVec {a : Fin 11 → K5} (ha : NZ0 a) (d : Fin 22) (s : Fin 4) : NZ0 (actVec d s a) := by
  refine ⟨fun i => k5_mul_ne_zero (scaleOf_ne_zero s) (ha.1 _), ?_⟩
  unfold actVec; rw [← Finset.mul_sum, Equiv.sum_comp (dihPerm d) a, ha.2, mul_zero]

lemma partInd_scale (P : Finset (Finset (Fin 11))) (s : Fin 4) (a : Fin 11 → K5) :
    PartInd P (fun i => scaleOf s * a i) = PartInd P a := by
  unfold PartInd
  have hiff : (∀ B ∈ P, (∑ i ∈ B, scaleOf s * a i) = 0) ↔ (∀ B ∈ P, (∑ i ∈ B, a i) = 0) := by
    constructor <;> intro h B hB
    · have h1 := h B hB; rw [← Finset.mul_sum] at h1
      exact k5_mul_left_cancel (scaleOf_ne_zero s) (h1.trans (mul_zero _).symm)
    · rw [← Finset.mul_sum, h B hB, mul_zero]
  simp only [hiff]

def prefSum (a : Fin 11 → K5) (i : Fin 11) : K5 :=
  ∑ j : Fin 11, if j.val < i.val then a j else (0 : K5)

lemma prefixCard_scale (s : Fin 4) (a : Fin 11 → K5) :
    PrefixCard (fun i => scaleOf s * a i) = PrefixCard a := by
  unfold PrefixCard
  have hfun : (fun i : Fin 11 => ∑ j : Fin 11, if j.val < i.val then scaleOf s * a j else (0 : K5)) =
      (fun x => scaleOf s * x) ∘ prefSum a := by
    funext i; simp only [Function.comp_apply, prefSum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [hfun, ← Finset.image_image]
  exact Finset.card_image_of_injective _ (fun _ _ hxy => k5_mul_left_cancel (scaleOf_ne_zero s) hxy)

lemma prefSum_rot (sh : Fin 11) (a : Fin 11 → K5) (hsum : ∑ j : Fin 11, a j = 0) (i : Fin 11) :
    prefSum (fun j => a (rotPerm sh j)) i = prefSum a (rotPerm sh i) - prefSum a sh := by
  apply eq_sub_of_add_eq; unfold prefSum
  have hre : (∑ j : Fin 11, if j.val < i.val then a (rotPerm sh j) else (0 : K5)) =
      ∑ m : Fin 11, if ((rotPerm sh).symm m).val < i.val then a m else (0 : K5) := by
    rw [← Equiv.sum_comp (rotPerm sh).symm]; apply Finset.sum_congr rfl; intro m _; simp
  rw [hre, ← Finset.sum_add_distrib]
  by_cases hlt : i.val + sh.val < 11
  · apply Finset.sum_congr rfl; intro m _
    have h1 : ((rotPerm sh).symm m).val = (m.val + 11 - sh.val) % 11 := rfl
    have h2 : (rotPerm sh i).val = i.val + sh.val := by change (i.val + sh.val) % 11 = i.val + sh.val; omega
    rw [h1, h2]
    by_cases hms : m.val < sh.val
    · have ha : ¬ (m.val + 11 - sh.val) % 11 < i.val := by omega
      have hb : m.val < i.val + sh.val := by omega
      simp [hms, ha, hb]
    · by_cases hmi : m.val < i.val + sh.val
      · have ha : (m.val + 11 - sh.val) % 11 < i.val := by omega
        simp [hms, ha, hmi]
      · have ha : ¬ (m.val + 11 - sh.val) % 11 < i.val := by omega
        simp [hms, ha, hmi]
  · have hEq : (∑ m : Fin 11, ((if ((rotPerm sh).symm m).val < i.val then a m else (0 : K5)) +
        (if m.val < sh.val then a m else (0 : K5)))) =
      ∑ m : Fin 11, (a m + if m.val < (rotPerm sh i).val then a m else (0 : K5)) := by
      apply Finset.sum_congr rfl; intro m _
      have h1 : ((rotPerm sh).symm m).val = (m.val + 11 - sh.val) % 11 := rfl
      have h2 : (rotPerm sh i).val = i.val + sh.val - 11 := by change (i.val + sh.val) % 11 = i.val + sh.val - 11; omega
      rw [h1, h2]
      by_cases hms : m.val < sh.val
      · by_cases hmi : m.val < i.val + sh.val - 11
        · have ha : (m.val + 11 - sh.val) % 11 < i.val := by omega
          simp [hms, ha, hmi]
        · have ha : ¬ (m.val + 11 - sh.val) % 11 < i.val := by omega
          simp [hms, ha, hmi]
      · have ha : (m.val + 11 - sh.val) % 11 < i.val := by omega
        have hmi : ¬ m.val < i.val + sh.val - 11 := by omega
        simp [hms, ha, hmi]
    rw [hEq, Finset.sum_add_distrib, hsum, zero_add]

lemma prefixCard_rot (sh : Fin 11) (a : Fin 11 → K5) (hsum : ∑ j : Fin 11, a j = 0) :
    PrefixCard (fun j => a (rotPerm sh j)) = PrefixCard a := by
  change ((Finset.univ : Finset (Fin 11)).image (prefSum (fun j => a (rotPerm sh j)))).card =
    ((Finset.univ : Finset (Fin 11)).image (prefSum a)).card
  have hfun : prefSum (fun j => a (rotPerm sh j)) = (fun x => x - prefSum a sh) ∘ prefSum a ∘ rotPerm sh :=
    funext (prefSum_rot sh a hsum)
  rw [hfun, ← Finset.image_image, ← Finset.image_image]
  have himg : Finset.image (rotPerm sh) Finset.univ = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨(rotPerm sh).symm x, (rotPerm sh).apply_symm_apply x⟩
  rw [himg]
  exact Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

def revIdx (i : Fin 11) : Fin 11 :=
  if h : i.val = 0 then 0 else ⟨11 - i.val, by omega⟩

lemma revIdx_invol (i : Fin 11) : revIdx (revIdx i) = i := by
  apply Fin.ext; unfold revIdx
  by_cases h : i.val = 0
  · simp [h]
  · have h1 : (11 - i.val) ≠ 0 := by omega
    simp [h, h1]; omega

lemma revIdx_bij : Function.Bijective revIdx :=
  ⟨fun x y h => by rw [← revIdx_invol x, ← revIdx_invol y, h], fun y => ⟨revIdx y, revIdx_invol y⟩⟩

lemma prefSum_rev (a : Fin 11 → K5) (hsum : ∑ j : Fin 11, a j = 0) (i : Fin 11) :
    prefSum (fun j => a (revPerm j)) i = -prefSum a (revIdx i) := by
  apply eq_neg_of_add_eq_zero_left; unfold prefSum
  have hre : (∑ j : Fin 11, if j.val < i.val then a (revPerm j) else (0 : K5)) =
      ∑ m : Fin 11, if (revPerm m).val < i.val then a m else (0 : K5) := by
    rw [← Equiv.sum_comp revPerm]; apply Finset.sum_congr rfl; intro m _
    have hrr : revPerm (revPerm m) = m := revPerm.left_inv m; rw [hrr]
  rw [hre, ← Finset.sum_add_distrib]
  by_cases hi : i.val = 0
  · apply Finset.sum_eq_zero; intro m _
    have hri : (revIdx i).val = 0 := by simp [revIdx, hi]
    rw [hri, hi]; simp
  · have hEq : (∑ m : Fin 11, ((if (revPerm m).val < i.val then a m else (0 : K5)) +
        (if m.val < (revIdx i).val then a m else (0 : K5)))) = ∑ m : Fin 11, a m := by
      apply Finset.sum_congr rfl; intro m _
      have h1 : (revPerm m).val = 10 - m.val := rfl
      have h2 : (revIdx i).val = 11 - i.val := by simp [revIdx, hi]
      rw [h1, h2]
      by_cases hm : m.val < 11 - i.val
      · have ha : ¬ 10 - m.val < i.val := by omega
        simp [hm, ha]
      · have ha : 10 - m.val < i.val := by omega
        simp [hm, ha]
    rw [hEq, hsum]

lemma prefixCard_rev (a : Fin 11 → K5) (hsum : ∑ j : Fin 11, a j = 0) :
    PrefixCard (fun j => a (revPerm j)) = PrefixCard a := by
  change ((Finset.univ : Finset (Fin 11)).image (prefSum (fun j => a (revPerm j)))).card =
    ((Finset.univ : Finset (Fin 11)).image (prefSum a)).card
  have hfun : prefSum (fun j => a (revPerm j)) = (fun x => -x) ∘ prefSum a ∘ revIdx :=
    funext (prefSum_rev a hsum)
  rw [hfun, ← Finset.image_image, ← Finset.image_image]
  have himg : Finset.image revIdx Finset.univ = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact revIdx_bij.2 x
  rw [himg]
  exact Finset.card_image_of_injective _ neg_injective

lemma prefixCard_dih (d : Fin 22) (a : Fin 11 → K5) (hsum : ∑ j : Fin 11, a j = 0) :
    PrefixCard (dihVec d a) = PrefixCard a := by
  unfold dihVec dihPerm
  split_ifs with h
  · exact prefixCard_rot ⟨d.val, h⟩ a hsum
  · have hsum_rev : ∑ j : Fin 11, a (revPerm j) = 0 := by rw [Equiv.sum_comp revPerm a, hsum]
    exact (prefixCard_rot ⟨d.val - 11, by omega⟩ (fun j => a (revPerm j)) hsum_rev).trans
      (prefixCard_rev a hsum)

lemma prefixCard_actVec (d : Fin 22) (s : Fin 4) (a : Fin 11 → K5) (hsum : ∑ j : Fin 11, a j = 0) :
    PrefixCard (actVec d s a) = PrefixCard a :=
  (prefixCard_scale s (dihVec d a)).trans (prefixCard_dih d a hsum)

def decVecNat (code : ℕ) (i : Fin 11) : ℕ :=
  ((code / (4 ^ (10 - i.val))) % 4) + 1

def decVec (code : ℕ) : Fin 11 → K5 :=
  fun i => (decVecNat code i : K5)

def yFun (a : Fin 11 → K5) : ℤ :=
  C_const + (witnessList.map fun p =>
    p.2 * (∑ d : Fin 22, ∑ s : Fin 4, if actVec d s (decVec p.1) = a then (1 : ℤ) else 0)).sum

lemma checkVecExt_sound (code : ℕ) (h : checkVecExt code = true) :
    NZ0 (decVec code) ∧ PrefixCard (decVec code) < 5 := by
  unfold checkVecExt at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', nbeq_true, nbeq_false] at h
  obtain ⟨hsum_nat, hmask_ne⟩ := h
  have hnz_each : ∀ i : Fin 11, decVec code i ≠ 0 := by
    intro i
    have hlt : 1 ≤ decVecNat code i ∧ decVecNat code i ≤ 4 := by unfold decVecNat; omega
    have hne : decVecNat code i % 5 ≠ 0 := by omega
    intro heq
    have := congrArg ZMod.val heq
    rw [decVec, ZMod.val_natCast, ZMod.val_zero] at this
    exact hne this
  have hps : ∀ i : Fin 11, (prefSum (decVec code) i).val =
      (∑ j : Fin 11, if j.val < i.val then decVecNat code j else 0) % 5 := by
    intro i; unfold prefSum
    have hcast : (∑ j : Fin 11, if j.val < i.val then decVec code j else (0 : K5)) =
        (((∑ j : Fin 11, if j.val < i.val then decVecNat code j else 0) : ℕ) : K5) := by
      push_cast; apply Finset.sum_congr rfl; intro j _; split_ifs <;> rfl
    rw [hcast, ZMod.val_natCast]
  have hsum_eq : (∑ i : Fin 11, decVec code i) = 0 := by
    have hcast : (∑ i : Fin 11, decVec code i) = (((∑ i : Fin 11, decVecNat code i) : ℕ) : K5) := by
      push_cast; rfl
    rw [hcast]
    have hmod : (∑ i : Fin 11, decVecNat code i) % 5 = 0 := by
      rw [sum_finK]; simp only [decVecNat]
      simp only [zero_add, Nat.mod_add_mod, add_assoc] at hsum_nat
      simpa [add_assoc] using hsum_nat
    exact (ZMod.natCast_eq_zero_iff _ 5).mpr (Nat.dvd_of_mod_eq_zero hmod)
  refine ⟨⟨hnz_each, hsum_eq⟩, ?_⟩
  let m0 : ℕ := 0
  let m1 : ℕ := (((code / 1048576) % 4 + 1)) % 5
  let m2 : ℕ := (((code / 1048576) % 4 + 1) + ((code / 262144) % 4 + 1)) % 5
  let m3 : ℕ := (((code / 1048576) % 4 + 1) + ((code / 262144) % 4 + 1) + ((code / 65536) % 4 + 1)) % 5
  let m4 : ℕ := (((code / 1048576) % 4 + 1) + ((code / 262144) % 4 + 1) + ((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1)) % 5
  let m5 : ℕ := (((code / 1048576) % 4 + 1) + ((code / 262144) % 4 + 1) + ((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1)) % 5
  let m6 : ℕ := (((code / 1048576) % 4 + 1) + ((code / 262144) % 4 + 1) + ((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1) + ((code / 1024) % 4 + 1)) % 5
  let m7 : ℕ := (((code / 1048576) % 4 + 1) + ((code / 262144) % 4 + 1) + ((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1) + ((code / 1024) % 4 + 1) + ((code / 256) % 4 + 1)) % 5
  let m8 : ℕ := (((code / 1048576) % 4 + 1) + ((code / 262144) % 4 + 1) + ((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1) + ((code / 1024) % 4 + 1) + ((code / 256) % 4 + 1) + ((code / 64) % 4 + 1)) % 5
  let m9 : ℕ := (((code / 1048576) % 4 + 1) + ((code / 262144) % 4 + 1) + ((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1) + ((code / 1024) % 4 + 1) + ((code / 256) % 4 + 1) + ((code / 64) % 4 + 1) + ((code / 16) % 4 + 1)) % 5
  let m10 : ℕ := (((code / 1048576) % 4 + 1) + ((code / 262144) % 4 + 1) + ((code / 65536) % 4 + 1) + ((code / 16384) % 4 + 1) + ((code / 4096) % 4 + 1) + ((code / 1024) % 4 + 1) + ((code / 256) % 4 + 1) + ((code / 64) % 4 + 1) + ((code / 16) % 4 + 1) + ((code / 4) % 4 + 1)) % 5
  have hm_lt : m0 < 5 ∧ m1 < 5 ∧ m2 < 5 ∧ m3 < 5 ∧ m4 < 5 ∧ m5 < 5 ∧ m6 < 5 ∧ m7 < 5 ∧ m8 < 5 ∧ m9 < 5 ∧ m10 < 5 := ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  have hex : ∃ r : Fin 5, ¬ (r.val = m0 ∨ r.val = m1 ∨ r.val = m2 ∨ r.val = m3 ∨ r.val = m4 ∨ r.val = m5 ∨ r.val = m6 ∨ r.val = m7 ∨ r.val = m8 ∨ r.val = m9 ∨ r.val = m10) := by
    by_contra hall
    push Not at hall
    simp only [zero_add, Nat.mod_add_mod] at hmask_ne
    apply hmask_ne
    apply Nat.eq_of_testBit_eq
    intro b
    have htb : ∀ t : ℕ, (Nat.shiftLeft 1 t).testBit b = decide (t = b) := by
      intro t; rw [nshl_one, Nat.testBit_two_pow]
    simp only [testBit_nlor, htb]
    change ((decide (m0 = b) || (decide (m1 = b) || (decide (m2 = b) || (decide (m3 = b) || (decide (m4 = b) || (decide (m5 = b) || (decide (m6 = b) || (decide (m7 = b) || (decide (m8 = b) || (decide (m9 = b) || decide (m10 = b)))))))))))) = (31 : ℕ).testBit b
    by_cases hb : b < 5
    · have h31 : (31 : ℕ).testBit b = true := by interval_cases b <;> rfl
      rw [h31]
      rcases hall ⟨b, hb⟩ with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
      · simp [h0.symm]
      · simp [h1.symm]
      · simp [h2.symm]
      · simp [h3.symm]
      · simp [h4.symm]
      · simp [h5.symm]
      · simp [h6.symm]
      · simp [h7.symm]
      · simp [h8.symm]
      · simp [h9.symm]
      · simp [h10.symm]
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
      have hn10 : m10 ≠ b := by omega
      have hn9 : m9 ≠ b := by omega
      simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10]
  obtain ⟨r, hmiss_r⟩ := hex
  have hmiss : (r.val : K5) ∉ (Finset.univ : Finset (Fin 11)).image (prefSum (decVec code)) := by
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
      exact hmiss_r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))))))))
    · have hEq : r.val = m9 := by
        rw [sum_finK] at hv
        simpa [m9, decVecNat, add_assoc] using hv.symm
      exact hmiss_r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))))))))
    · have hEq : r.val = m10 := by
        rw [sum_finK] at hv
        simpa [m10, decVecNat, add_assoc] using hv.symm
      exact hmiss_r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hEq))))))))))
  have hss : (Finset.univ : Finset (Fin 11)).image (prefSum (decVec code)) ⊂ (Finset.univ : Finset K5) :=
    Finset.ssubset_univ_iff.mpr fun heq => hmiss (heq ▸ Finset.mem_univ _)
  exact Finset.card_lt_card hss

lemma yFun_pos_of_prefix5 (a : Fin 11 → K5) (h5 : PrefixCard a = 5) : 0 < yFun a := by
  unfold yFun
  have hzero : (witnessList.map fun p =>
      p.2 * (∑ d : Fin 22, ∑ s : Fin 4, if actVec d s (decVec p.1) = a then (1 : ℤ) else 0)).sum = 0 := by
    apply List.sum_eq_zero; intro x hx
    rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
    have hchk : checkVecExt p.1 = true := List.all_eq_true.mp witness_all_ext p hp
    obtain ⟨hnz, hlt⟩ := checkVecExt_sound p.1 hchk
    have hsum0 : (∑ d : Fin 22, ∑ s : Fin 4, if actVec d s (decVec p.1) = a then (1 : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro d _
      apply Finset.sum_eq_zero; intro s _
      rw [ite_eq_right]; intro heq
      have hpc := prefixCard_actVec d s (decVec p.1) hnz.2
      rw [heq, h5] at hpc; omega
    rw [hsum0, mul_zero]
  rw [hzero, add_zero]; decide

lemma sum_yFun_partInd (P : Finset (Finset (Fin 11))) (hP : IsPart2 P) :
    (∑ a : Fin 11 → K5, if NZ0 a then yFun a * PartInd P a else (0 : ℤ)) =
      C_const * (∏ B ∈ P, nz0Count B.card) +
      4 * (witnessList.map fun p =>
        p.2 * (∑ d : Fin 22, PartInd P (dihVec d (decVec p.1)))).sum := by
  have hsplit : ∀ a : Fin 11 → K5,
      (if NZ0 a then yFun a * PartInd P a else (0 : ℤ)) =
      (if NZ0 a then C_const * PartInd P a else 0) +
      (witnessList.map fun p =>
        if NZ0 a then p.2 * (∑ d : Fin 22, ∑ s : Fin 4,
          if actVec d s (decVec p.1) = a then (1 : ℤ) else 0) * PartInd P a else 0).sum := by
    intro a
    by_cases hnz : NZ0 a
    · simp only [ite_eq_left hnz, yFun, add_mul, List.sum_map_mul_right]
    · simp only [ite_eq_right hnz, zero_add]; symm
      exact List.sum_eq_zero fun x hx => by rw [List.mem_map] at hx; obtain ⟨p, _, rfl⟩ := hx; rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ a : Fin 11 → K5, if NZ0 a then C_const * PartInd P a else 0) =
      C_const * (∏ B ∈ P, nz0Count B.card) := by
    rw [← sum_partInd_eq_prod P hP, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; split_ifs <;> simp
  rw [h1]; congr 1
  have hswap : ∀ (l : List (ℕ × ℤ)),
      (∀ p ∈ l, NZ0 (decVec p.1)) →
      (∑ a : Fin 11 → K5, (l.map fun p =>
        if NZ0 a then p.2 * (∑ d : Fin 22, ∑ s : Fin 4,
          if actVec d s (decVec p.1) = a then (1 : ℤ) else 0) * PartInd P a else 0).sum) =
      4 * (l.map fun p => p.2 * (∑ d : Fin 22, PartInd P (dihVec d (decVec p.1)))).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hnz
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add]
      rw [ih (fun q hq => hnz q (List.mem_cons_of_mem _ hq))]; congr 1
      have hp_nz : NZ0 (decVec p.1) := hnz p (List.mem_cons_self ..)
      have hterm : (∑ a : Fin 11 → K5, if NZ0 a then p.2 * (∑ d : Fin 22, ∑ s : Fin 4,
          if actVec d s (decVec p.1) = a then (1 : ℤ) else 0) * PartInd P a else 0) =
          p.2 * (∑ d : Fin 22, ∑ s : Fin 4, ∑ a : Fin 11 → K5,
            if actVec d s (decVec p.1) = a then PartInd P a else 0) := by
        have hrew : ∀ a : Fin 11 → K5,
            (if NZ0 a then p.2 * (∑ d : Fin 22, ∑ s : Fin 4,
              if actVec d s (decVec p.1) = a then (1 : ℤ) else 0) * PartInd P a else 0) =
            p.2 * (∑ d : Fin 22, ∑ s : Fin 4,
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
      have hinner : ∀ (d : Fin 22) (s : Fin 4),
          (∑ a : Fin 11 → K5, if actVec d s (decVec p.1) = a then PartInd P a else 0) =
          PartInd P (dihVec d (decVec p.1)) := by
        intro d s
        rw [Finset.sum_ite_eq Finset.univ (actVec d s (decVec p.1)) (PartInd P)]
        simp only [Finset.mem_univ, ↓reduceIte]
        exact partInd_scale P s (dihVec d (decVec p.1))
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; rw [← Finset.mul_sum]; ring
  exact hswap witnessList (fun p hp => (checkVecExt_sound p.1 (List.all_eq_true.mp witness_all_ext p hp)).1)

def maskOf (B : Finset (Fin 11)) : ℕ :=
  ∑ i ∈ B, 2 ^ i.val

lemma testBit_maskOf (B : Finset (Fin 11)) (i : Fin 11) :
    (maskOf B).testBit i.val = decide (i ∈ B) := by
  have hgen : ∀ (S : Finset (Fin 11)) (n : ℕ),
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

lemma testBit_maskOf_ge (B : Finset (Fin 11)) {n : ℕ} (hn : 11 ≤ n) :
    (maskOf B).testBit n = false := by
  have hlt : maskOf B < 2 ^ 11 := by
    calc maskOf B = ∑ i ∈ B, 2 ^ i.val := rfl
      _ ≤ ∑ i : Fin 11, 2 ^ i.val := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2047 := by decide
      _ < 2048 := by decide
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hn))

lemma maskOf_disj_add {B C : Finset (Fin 11)} (h : Disjoint B C) :
    maskOf (B ∪ C) = maskOf B + maskOf C := Finset.sum_union h

lemma maskOf_univ : maskOf (Finset.univ : Finset (Fin 11)) = 2047 := by decide

lemma popK_maskOf (B : Finset (Fin 11)) : popK (maskOf B) = B.card := by
  have hbit : ∀ i : Fin 11, Nat.land (Nat.shiftRight (maskOf B) i.val) 1 = if i ∈ B then 1 else 0 := by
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
  have hcard : B.card = ∑ i : Fin 11, if i ∈ B then 1 else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
  rw [hcard, sum_finK]; unfold popK
  have h0 : Nat.land (maskOf B) 1 = if (⟨0, by decide⟩ : Fin 11) ∈ B then 1 else 0 := by simpa [nshr_zero] using hbit ⟨0, by decide⟩
  have h1 : Nat.land (Nat.shiftRight (maskOf B) 1) 1 = if (⟨1, by decide⟩ : Fin 11) ∈ B then 1 else 0 := hbit ⟨1, by decide⟩
  have h2 : Nat.land (Nat.shiftRight (maskOf B) 2) 1 = if (⟨2, by decide⟩ : Fin 11) ∈ B then 1 else 0 := hbit ⟨2, by decide⟩
  have h3 : Nat.land (Nat.shiftRight (maskOf B) 3) 1 = if (⟨3, by decide⟩ : Fin 11) ∈ B then 1 else 0 := hbit ⟨3, by decide⟩
  have h4 : Nat.land (Nat.shiftRight (maskOf B) 4) 1 = if (⟨4, by decide⟩ : Fin 11) ∈ B then 1 else 0 := hbit ⟨4, by decide⟩
  have h5 : Nat.land (Nat.shiftRight (maskOf B) 5) 1 = if (⟨5, by decide⟩ : Fin 11) ∈ B then 1 else 0 := hbit ⟨5, by decide⟩
  have h6 : Nat.land (Nat.shiftRight (maskOf B) 6) 1 = if (⟨6, by decide⟩ : Fin 11) ∈ B then 1 else 0 := hbit ⟨6, by decide⟩
  have h7 : Nat.land (Nat.shiftRight (maskOf B) 7) 1 = if (⟨7, by decide⟩ : Fin 11) ∈ B then 1 else 0 := hbit ⟨7, by decide⟩
  have h8 : Nat.land (Nat.shiftRight (maskOf B) 8) 1 = if (⟨8, by decide⟩ : Fin 11) ∈ B then 1 else 0 := hbit ⟨8, by decide⟩
  have h9 : Nat.land (Nat.shiftRight (maskOf B) 9) 1 = if (⟨9, by decide⟩ : Fin 11) ∈ B then 1 else 0 := hbit ⟨9, by decide⟩
  have h10 : Nat.land (Nat.shiftRight (maskOf B) 10) 1 = if (⟨10, by decide⟩ : Fin 11) ∈ B then 1 else 0 := hbit ⟨10, by decide⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
