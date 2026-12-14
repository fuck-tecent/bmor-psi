import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Rosser.GroupClosed

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.GroupBound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace ChenRay.Rosser

open Finset

lemma pass_mono (j : ℕ) : ∀ (r : ℕ) (ε : Bool) (k : ℕ), pass j ε (r + 1) k = true →
    pass j ε r k = true
  | 0, ε, k, _ => by cases ε <;> rfl
  | r + 1, true, k, h => by
    simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, pass_mono j r false (k - j) h.2⟩
  | r + 1, false, k, h => by
    simp only [pass] at h ⊢
    exact pass_mono j r true (k - j) h

lemma pass_of_le (j : ℕ) (ε : Bool) (k : ℕ) {r s : ℕ} (hrs : r ≤ s) (h : pass j ε s k = true) :
    pass j ε r k = true := by
  induction s with
  | zero => have : r = 0 := by omega
            subst this; cases ε <;> rfl
  | succ s ih =>
    rcases Nat.lt_or_eq_of_le hrs with hlt | heq
    · exact ih (by omega) (pass_mono j s ε k h)
    · rw [heq]; exact h

def passCount (j N : ℕ) (ε : Bool) (k : ℕ) : ℕ :=
  ((range N).filter fun r => pass j ε r k = true).card

lemma filter_pass_eq (j : ℕ) (ε : Bool) (k : ℕ) :
    ∀ N, (range N).filter (fun r => pass j ε r k = true) = range (passCount j N ε k)
  | 0 => by simp [passCount]
  | N + 1 => by
    have ih := filter_pass_eq j ε k N
    by_cases hN : pass j ε N k = true
    · have hall : ∀ r ∈ range (N + 1), pass j ε r k = true := fun r hr =>
        pass_of_le j ε k (by simp at hr; omega) hN
      have : (range (N + 1)).filter (fun r => pass j ε r k = true) = range (N + 1) :=
        filter_true_of_mem hall
      simp only [passCount, this, card_range]
    · have e : (range (N + 1)).filter (fun r => pass j ε r k = true) =
          (range N).filter (fun r => pass j ε r k = true) := by
        simp only [range_add_one, filter_insert, hN, Bool.false_eq_true, ↓reduceIte]
      have hpc : passCount j (N + 1) ε k = passCount j N ε k := by
        simp only [passCount]; rw [e]
      rw [hpc, e, ih]

lemma one_le_passCount (j N : ℕ) (ε : Bool) (k : ℕ) (hN : 1 ≤ N) : 1 ≤ passCount j N ε k := by
  unfold passCount
  apply card_pos.2
  exact ⟨0, by simp; refine ⟨by omega, ?_⟩; cases ε <;> rfl⟩

lemma passCount_le (j N : ℕ) (ε : Bool) (k : ℕ) : passCount j N ε k ≤ N := by
  unfold passCount; exact (card_filter_le _ _).trans (by simp)

lemma lsum_nonneg : ∀ {gs : List ℝ}, (∀ g ∈ gs, 0 ≤ g) → 0 ≤ lsum gs
  | [], _ => by simp [lsum]
  | g :: gs, h => by
    simp only [lsum]
    exact add_nonneg (h g (by simp)) (lsum_nonneg fun x hx => h x (by simp [hx]))

noncomputable def GSE (j N : ℕ) (E : ℕ → ℝ) (P : ℝ) (T : Tab) (ε : Bool) (k : ℕ) : ℝ :=
  (E (passCount j N ε k) +
    ∑ r ∈ range (passCount j N ε k), E r * T (stAfter ε r) (k - r * j)) / P

noncomputable def GS (j N : ℕ) (m P : ℝ) (T : Tab) (ε : Bool) (k : ℕ) : ℝ :=
  GSE j N (fun r => m ^ r / r.factorial) P T ε k

lemma sign_baseOf (T : Tab) (ε : Bool) (r m : ℕ) :
    (-1 : ℝ) ^ r * baseOf T (stAfter ε r) m =
      (-1) ^ r + (if ε then 1 else -1) * T (stAfter ε r) m := by
  unfold stAfter
  rcases Nat.even_or_odd r with ⟨a, ha⟩ | ⟨a, ha⟩
  · have h2 : r % 2 = 0 := by omega
    have hp : (-1 : ℝ) ^ r = 1 := by rw [ha, ← two_mul, pow_mul]; norm_num
    cases ε
    · simp [h2, hp, baseOf]; ring
    · simp [h2, hp, baseOf]
  · have h2 : r % 2 = 1 := by omega
    have hp : (-1 : ℝ) ^ r = -1 := by rw [ha, pow_succ, pow_mul]; norm_num
    cases ε
    · simp [h2, hp, baseOf]; ring
    · simp [h2, hp, baseOf]; ring

lemma altS_eq_sum (gs : List ℝ) : ∀ R, altS gs R = ∑ r ∈ range (R + 1), (-1) ^ r * esym gs r
  | 0 => by simp [altS]
  | R + 1 => by rw [altS, altS_eq_sum gs R, sum_range_succ _ (R + 1)]

lemma cf_stable (j : ℕ) (gs : List ℝ) (T : Tab) (ε : Bool) (k N : ℕ)
    (hN : pass j ε N k = false) : ∀ N', N ≤ N' → cf j gs T ε k N' = cf j gs T ε k N := by
  intro N' hN'
  induction N' with
  | zero => have : N = 0 := by omega
            subst this; rfl
  | succ M ih =>
    rcases Nat.lt_or_eq_of_le hN' with hlt | heq
    · rw [cf, sum_range_succ, ← cf, ih (by omega)]
      have : pass j ε M k = false := by
        by_contra h
        have := pass_of_le j ε k (show N ≤ M by omega) (Bool.eq_true_of_not_eq_false h)
        simp [hN] at this
      simp [this]
    · rw [heq]

theorem stepsDet_le_GSE (j N : ℕ) (gs : List ℝ) (E : ℕ → ℝ) (P : ℝ) (T : Tab)
    (hg : ∀ g ∈ gs, 0 ≤ g ∧ g < 1) (hE : ∀ r ≤ N, esym gs r ≤ E r) (hP : 0 < P)
    (hPQ : P ≤ prodc gs) (hT : ∀ ε k, 0 ≤ T ε k) (ε : Bool) (k : ℕ)
    (hN : pass j ε N k = false) :
    stepsDet j gs T ε k ≤ GSE j N E P T ε k := by
  have hg1 : ∀ g ∈ gs, g < 1 := fun g h => (hg g h).2
  have hg01 : ∀ g ∈ gs, 0 ≤ g ∧ g ≤ 1 := fun g h => ⟨(hg g h).1, (hg g h).2.le⟩
  have hg0 : ∀ g ∈ gs, 0 ≤ g := fun g h => (hg g h).1
  have hQ : 0 < prodc gs := lt_of_lt_of_le hP hPQ
  have hN1 : 1 ≤ N := by
    rcases N with _ | N
    · cases ε <;> simp [pass] at hN
    · omega
  set c := passCount j N ε k with hc
  have hc1 : 1 ≤ c := one_le_passCount j N ε k hN1

  have hcf := cf_eq j T gs hg1 ε k (max N (gs.length + 1)) (le_max_right _ _)
  rw [cf_stable j gs T ε k N hN _ (le_max_left _ _)] at hcf
  have hsum : cf j gs T ε k N = ∑ r ∈ range c, (-1 : ℝ) ^ r * esym gs r *
      baseOf T (stAfter ε r) (k - r * j) := by
    unfold cf
    rw [← sum_filter_add_sum_filter_not (range N) (fun r => pass j ε r k = true)]
    rw [filter_pass_eq j ε k N]
    have h0 : ∑ r ∈ (range N).filter (fun r => ¬ pass j ε r k = true), (-1 : ℝ) ^ r * esym gs r *
        (if pass j ε r k then baseOf T (stAfter ε r) (k - r * j) else 0) = 0 := by
      apply sum_eq_zero; intro r hr; simp at hr; simp [hr.2]
    rw [h0, add_zero]
    apply sum_congr rfl; intro r hr
    have : pass j ε r k = true := by
      have := filter_pass_eq j ε k N
      have hr' : r ∈ (range N).filter (fun r => pass j ε r k = true) := by rw [this]; exact hr
      exact (mem_filter.1 hr').2
    simp [this]
  rw [hsum] at hcf
  have hsplit : ∑ r ∈ range c, (-1 : ℝ) ^ r * esym gs r * baseOf T (stAfter ε r) (k - r * j) =
      altS gs (c - 1) + (if ε then 1 else -1) *
        ∑ r ∈ range c, esym gs r * T (stAfter ε r) (k - r * j) := by
    rw [altS_eq_sum, show c - 1 + 1 = c by omega, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro r _
    have := sign_baseOf T ε r (k - r * j)
    rw [mul_comm ((-1 : ℝ) ^ r) (esym gs r), mul_assoc, this]; ring
  rw [hsplit] at hcf
  have hB := bonferroni hg01 (c - 1)
  rw [show c - 1 + 1 = c by omega] at hB
  have hBabs : |altS gs (c - 1) - prodc gs| ≤ esym gs c := by
    rcases neg_one_pow_eq_or ℝ (c - 1) with h | h
    · rw [h, one_mul] at hB; rw [abs_le]; constructor <;> linarith [hB.1, hB.2]
    · rw [h] at hB; rw [abs_le]; constructor <;> linarith [hB.1, hB.2]

  have hcN : c ≤ N := passCount_le j N ε k
  have hem : ∀ r ≤ c, esym gs r ≤ E r := fun r hr => hE r (by omega)
  have hsumle : ∑ r ∈ range c, esym gs r * T (stAfter ε r) (k - r * j) ≤
      ∑ r ∈ range c, E r * T (stAfter ε r) (k - r * j) :=
    sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hem r (by simp at hr; omega)) (hT _ _)
  have hS0 : 0 ≤ ∑ r ∈ range c, esym gs r * T (stAfter ε r) (k - r * j) :=
    sum_nonneg fun r _ => mul_nonneg (esym_nonneg hg0 r) (hT _ _)
  have key : stepsDet j gs T ε k * prodc gs ≤
      esym gs c + ∑ r ∈ range c, esym gs r * T (stAfter ε r) (k - r * j) := by
    have habs := abs_le.1 hBabs
    cases ε
    · simp only [baseOf, Bool.false_eq_true, ↓reduceIte] at hcf
      nlinarith
    · simp only [baseOf, ↓reduceIte] at hcf
      nlinarith
  have hnum : 0 ≤ E c + ∑ r ∈ range c, E r * T (stAfter ε r) (k - r * j) := by
    have := esym_nonneg hg0 c
    have : 0 ≤ ∑ r ∈ range c, E r * T (stAfter ε r) (k - r * j) :=
      sum_nonneg fun r hr => mul_nonneg ((esym_nonneg hg0 r).trans (hem r (by simp at hr; omega))) (hT _ _)
    linarith [hem c le_rfl]
  unfold GSE
  rw [← hc]
  calc stepsDet j gs T ε k
      ≤ (esym gs c + ∑ r ∈ range c, esym gs r * T (stAfter ε r) (k - r * j)) / prodc gs := by
        rw [le_div_iff₀ hQ]; exact key
    _ ≤ (E c + ∑ r ∈ range c, E r * T (stAfter ε r) (k - r * j)) / prodc gs :=
        div_le_div_of_nonneg_right (by linarith [hem c le_rfl]) hQ.le
    _ ≤ _ := div_le_div_of_nonneg_left hnum hP hPQ

theorem stepsDet_le_GS (j N : ℕ) (gs : List ℝ) (m P : ℝ) (T : Tab)
    (hg : ∀ g ∈ gs, 0 ≤ g ∧ g < 1) (hm : lsum gs ≤ m) (hP : 0 < P) (hPQ : P ≤ prodc gs)
    (hT : ∀ ε k, 0 ≤ T ε k) (ε : Bool) (k : ℕ) (hN : pass j ε N k = false) :
    stepsDet j gs T ε k ≤ GS j N m P T ε k := by
  have hg0 : ∀ g ∈ gs, 0 ≤ g := fun g h => (hg g h).1
  have hl : 0 ≤ lsum gs := lsum_nonneg hg0
  refine stepsDet_le_GSE j N gs _ P T hg (fun r _ => ?_) hP hPQ hT ε k hN
  exact (esym_le hg0 r).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hm r)
    (by positivity))

theorem GS_mono (j N : ℕ) {m P : ℝ} (hm : 0 ≤ m) (hP : 0 < P) {T T' : Tab} (h : TLe T T') :
    TLe (GS j N m P T) (GS j N m P T') := by
  intro ε k
  unfold GS GSE
  apply div_le_div_of_nonneg_right _ hP.le
  apply add_le_add le_rfl
  apply sum_le_sum; intro r _
  exact mul_le_mul_of_nonneg_left (h _ _) (by positivity)

theorem GS_nonneg (j N : ℕ) {m P : ℝ} (hm : 0 ≤ m) (hP : 0 < P) {T : Tab}
    (hT : ∀ ε k, 0 ≤ T ε k) : ∀ ε k, 0 ≤ GS j N m P T ε k := by
  intro ε k
  unfold GS GSE
  apply div_nonneg _ hP.le
  exact add_nonneg (by positivity) (sum_nonneg fun r _ => mul_nonneg (by positivity) (hT _ _))

theorem GSE_mono (j N : ℕ) {E : ℕ → ℝ} {P : ℝ} (hE : ∀ r, 0 ≤ E r) (hP : 0 < P) {T T' : Tab}
    (h : TLe T T') : TLe (GSE j N E P T) (GSE j N E P T') := by
  intro ε k
  unfold GSE
  apply div_le_div_of_nonneg_right _ hP.le
  apply add_le_add le_rfl
  apply sum_le_sum; intro r _
  exact mul_le_mul_of_nonneg_left (h _ _) (hE r)

theorem GSE_nonneg (j N : ℕ) {E : ℕ → ℝ} {P : ℝ} (hE : ∀ r, 0 ≤ E r) (hP : 0 < P) {T : Tab}
    (hT : ∀ ε k, 0 ≤ T ε k) : ∀ ε k, 0 ≤ GSE j N E P T ε k := by
  intro ε k
  unfold GSE
  exact div_nonneg (add_nonneg (hE _) (sum_nonneg fun r _ => mul_nonneg (hE r) (hT _ _))) hP.le

lemma esym_single (g : ℝ) (r : ℕ) :
    esym [g] r ≤ (if r = 0 then 1 else if r = 1 then g else 0) := by
  rcases r with _ | _ | r <;> simp [esym]

end ChenRay.Rosser
