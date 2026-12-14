import Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser.GroupBound

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/tree/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay
Adapted for Goldbach Proofs.
-/

namespace Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Support

open Finset Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser

def M : Bool → ℤ → List Item → ℝ
  | _, _, [] => 1
  | true, k, x :: L => M true k L +
      psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * M false (k - p.1) L else 0) x.parts
  | false, k, x :: L => M false k L + psum (fun p => p.2 * M true (k - p.1) L) x.parts

@[simp] lemma M_nil (ε : Bool) (k : ℤ) : M ε k [] = 1 := by cases ε <;> rfl

def NN (x : Item) : Prop := ∀ p ∈ x.parts, 0 ≤ p.2

lemma M_nonneg : ∀ {L : List Item}, (∀ x ∈ L, NN x) → ∀ ε k, 0 ≤ M ε k L
  | [], _, ε, k => by simp
  | x :: L, h, ε, k => by
    have hx := h x (by simp)
    have hL : ∀ y ∈ L, NN y := fun y hy => h y (by simp [hy])
    cases ε
    · simp only [M]
      exact add_nonneg (M_nonneg hL _ _)
        (psum_nonneg fun p hp => mul_nonneg (hx p hp) (M_nonneg hL _ _))
    · simp only [M]
      refine add_nonneg (M_nonneg hL _ _) (psum_nonneg fun p hp => ?_)
      split_ifs
      · exact mul_nonneg (hx p hp) (M_nonneg hL _ _)
      · exact le_rfl

noncomputable def MStep (x : Item) (T : Tab) : Tab
  | true, k => T true k + psum (fun p => p.2 * (if 3 * p.1 < k then T false (k - p.1) else 0))
      x.parts
  | false, k => T false k + psum (fun p => p.2 * T true (k - p.1)) x.parts

def MBnd (L : List Item) (T : Tab) : Prop :=
  ∀ ε (k : ℤ), M ε k L ≤ T ε k.toNat

theorem mbnd_nil (T : Tab) (h : ∀ ε k, 1 ≤ T ε k) : MBnd [] T := by
  intro ε k; simp [h]

theorem mbnd_cons {x : Item} {L : List Item} {T : Tab} (hx : NN x) (hB : MBnd L T) :
    MBnd (x :: L) (MStep x T) := by
  intro ε k
  cases ε
  · simp only [M, MStep]
    refine add_le_add (hB false k) (psum_le fun p hp => ?_)
    have := hB true (k - p.1)
    rw [toNat_sub_nat] at this
    exact mul_le_mul_of_nonneg_left this (hx p hp)
  · simp only [M, MStep]
    refine add_le_add (hB true k) (psum_le fun p hp => ?_)
    by_cases hc : 3 * (p.1 : ℤ) < k
    · simp only [hc, (three_lt_iff k p.1).1 hc, ↓reduceIte]
      have := hB false (k - p.1)
      rw [toNat_sub_nat] at this
      exact mul_le_mul_of_nonneg_left this (hx p hp)
    · have hc' : ¬ 3 * p.1 < k.toNat := fun h => hc ((three_lt_iff k p.1).2 h)
      simp [hc, hc']

theorem mstep_mono {x : Item} {T T' : Tab} (hx : NN x) (h : TLe T T') :
    TLe (MStep x T) (MStep x T') := by
  intro ε k
  cases ε
  · simp only [MStep]
    exact add_le_add (h false k) (psum_le fun p hp => mul_le_mul_of_nonneg_left (h _ _) (hx p hp))
  · simp only [MStep]
    refine add_le_add (h true k) (psum_le fun p hp => mul_le_mul_of_nonneg_left ?_ (hx p hp))
    split_ifs
    · exact h _ _
    · exact le_rfl

theorem mbnd_mono {L : List Item} {T T' : Tab} (hB : MBnd L T) (h : TLe T T') : MBnd L T' :=
  fun ε k => (hB ε k).trans (h _ _)

theorem mstep_nonneg {x : Item} {T : Tab} (hx : NN x) (h : ∀ ε k, 0 ≤ T ε k) :
    ∀ ε k, 0 ≤ MStep x T ε k := by
  intro ε k
  cases ε
  · simp only [MStep]
    exact add_nonneg (h _ _) (psum_nonneg fun p hp => mul_nonneg (hx p hp) (h _ _))
  · simp only [MStep]
    refine add_nonneg (h _ _) (psum_nonneg fun p hp => mul_nonneg (hx p hp) ?_)
    split_ifs
    · exact h _ _
    · exact le_rfl

noncomputable def MstepsDet (j : ℕ) : List ℝ → Tab → Tab
  | [], T => T
  | u :: us, T => MStep (det j u) (MstepsDet j us T)

def mcf (j : ℕ) (us : List ℝ) (T : Tab) (ε : Bool) (k N : ℕ) : ℝ :=
  ∑ r ∈ range N, esym us r * (if pass j ε r k then T (stAfter ε r) (k - r * j) else 0)

lemma mstep_det (j : ℕ) (u : ℝ) (S : Tab) (ε : Bool) (k : ℕ) :
    MStep (det j u) S ε k = S ε k + u * (if pass j ε 1 k then S (!ε) (k - j) else 0) := by
  cases ε
  · simp [MStep, det, pass]
  · simp only [MStep, det, psum_cons, psum_nil, add_zero, pass, Bool.not_true, Bool.and_true]
    by_cases hc : 3 * j < k
    · simp [hc]
    · simp [hc]

theorem mcf_eq (j : ℕ) (T : Tab) : ∀ (us : List ℝ) (ε : Bool) (k N : ℕ), us.length + 1 ≤ N →
    MstepsDet j us T ε k = mcf j us T ε k N
  | [], ε, k, N, hN => by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [mcf, sum_range_succ']
    have : ∀ r ∈ range M, esym [] (r + 1) *
        (if pass j ε (r + 1) k then T (stAfter ε (r + 1)) (k - (r + 1) * j) else 0) = 0 := by
      intro r _; simp [esym]
    rw [sum_eq_zero this]
    simp [MstepsDet, pass, stAfter]
  | u :: us, ε, k, N, hN => by
    simp only [List.length_cons] at hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have ihε := mcf_eq j T us ε k (M + 1) (by omega)
    have ihn := mcf_eq j T us (!ε) (k - j) M (by omega)
    have e1 : MstepsDet j (u :: us) T ε k = MstepsDet j us T ε k +
        u * (if pass j ε 1 k then MstepsDet j us T (!ε) (k - j) else 0) := by
      simp only [MstepsDet]; rw [mstep_det]
    rw [e1, ihε, ihn]
    unfold mcf
    rw [sum_range_succ' _ M, sum_range_succ' (fun r => esym (u :: us) r * _) M]
    have hsplit : ∀ r ∈ range M, esym (u :: us) (r + 1) *
        (if pass j ε (r + 1) k then T (stAfter ε (r + 1)) (k - (r + 1) * j) else 0) =
        esym us (r + 1) *
          (if pass j ε (r + 1) k then T (stAfter ε (r + 1)) (k - (r + 1) * j) else 0) +
        u * (if pass j ε 1 k then esym us r *
          (if pass j (!ε) r (k - j) then T (stAfter (!ε) r) (k - j - r * j) else 0)
          else 0) := by
      intro r _
      rw [pass_succ, stAfter_succ, show k - (r + 1) * j = k - j - r * j by
        rw [Nat.sub_sub]; congr 1; ring]
      simp only [esym]
      by_cases h1 : pass j ε 1 k
      · simp only [h1, Bool.true_and, ↓reduceIte]; split_ifs <;> ring
      · simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ring
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have hpull : ∑ r ∈ range M, u * (if pass j ε 1 k then esym us r *
        (if pass j (!ε) r (k - j) then T (stAfter (!ε) r) (k - j - r * j) else 0) else 0) =
        u * (if pass j ε 1 k then ∑ r ∈ range M, esym us r *
        (if pass j (!ε) r (k - j) then T (stAfter (!ε) r) (k - j - r * j) else 0) else 0) := by
      rw [← Finset.mul_sum]; congr 1; split_ifs <;> simp
    rw [hpull]
    simp only [esym_zero, one_mul, zero_mul, Nat.sub_zero]
    ring

noncomputable def MGSE (j N : ℕ) (E : ℕ → ℝ) (T : Tab) (ε : Bool) (k : ℕ) : ℝ :=
  ∑ r ∈ range (passCount j N ε k), E r * T (stAfter ε r) (k - r * j)

noncomputable def MGS (j N : ℕ) (m : ℝ) (T : Tab) (ε : Bool) (k : ℕ) : ℝ :=
  MGSE j N (fun r => m ^ r / r.factorial) T ε k

theorem msteps_le_MGSE (j N : ℕ) (us : List ℝ) (E : ℕ → ℝ) (T : Tab)
    (_hu : ∀ u ∈ us, 0 ≤ u) (hE : ∀ r < N, esym us r ≤ E r) (hT : ∀ ε k, 0 ≤ T ε k)
    (ε : Bool) (k : ℕ) (hN : pass j ε N k = false) :
    MstepsDet j us T ε k ≤ MGSE j N E T ε k := by
  set N' := max N (us.length + 1)
  rw [mcf_eq j T us ε k N' (le_max_right _ _)]
  unfold mcf MGSE

  have hzero : ∀ r ∈ range N', r ∉ range N →
      esym us r * (if pass j ε r k then T (stAfter ε r) (k - r * j) else 0) = 0 := by
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    have : pass j ε r k = false := by
      by_contra h
      have := pass_of_le j ε k hr (Bool.eq_true_of_not_eq_false h)
      simp [hN] at this
    simp [this]
  rw [← sum_subset (range_subset_range.2 (le_max_left N _)) hzero]
  rw [← sum_filter_add_sum_filter_not (range N) (fun r => pass j ε r k = true)]
  have h0 : ∑ r ∈ (range N).filter (fun r => ¬ pass j ε r k = true), esym us r *
      (if pass j ε r k then T (stAfter ε r) (k - r * j) else 0) = 0 := by
    apply sum_eq_zero; intro r hr; simp at hr; simp [hr.2]
  rw [h0, add_zero, filter_pass_eq j ε k N]
  apply sum_le_sum
  intro r hr
  have hrN : r < N := by
    have := passCount_le j N ε k; simp at hr; omega
  have hp : pass j ε r k = true := by
    have hr' : r ∈ (range N).filter (fun r => pass j ε r k = true) := by
      rw [filter_pass_eq]; exact hr
    exact (mem_filter.1 hr').2
  simp only [hp, ↓reduceIte]
  exact mul_le_mul_of_nonneg_right (hE r hrN) (hT _ _)

theorem msteps_le_MGS (j N : ℕ) (us : List ℝ) (m : ℝ) (T : Tab)
    (hu : ∀ u ∈ us, 0 ≤ u) (hm : lsum us ≤ m) (hT : ∀ ε k, 0 ≤ T ε k)
    (ε : Bool) (k : ℕ) (hN : pass j ε N k = false) :
    MstepsDet j us T ε k ≤ MGS j N m T ε k := by
  refine msteps_le_MGSE j N us _ T hu (fun r _ => ?_) hT ε k hN
  have hs0 : 0 ≤ lsum us := lsum_nonneg hu
  calc esym us r ≤ lsum us ^ r / r.factorial := esym_le hu r
    _ ≤ m ^ r / r.factorial := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ hs0 hm r

theorem MGSE_mono (j N : ℕ) {E : ℕ → ℝ} (hE : ∀ r, 0 ≤ E r) {T T' : Tab} (h : TLe T T') :
    TLe (MGSE j N E T) (MGSE j N E T') := by
  intro ε k
  unfold MGSE
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h _ _) (hE r)

theorem MGSE_nonneg (j N : ℕ) {E : ℕ → ℝ} (hE : ∀ r, 0 ≤ E r) {T : Tab}
    (hT : ∀ ε k, 0 ≤ T ε k) : ∀ ε k, 0 ≤ MGSE j N E T ε k := by
  intro ε k
  unfold MGSE
  exact sum_nonneg fun r _ => mul_nonneg (hE r) (hT _ _)

theorem mbnd_stepsDet {j : ℕ} {us : List ℝ} {L : List Item} {T : Tab}
    (hu : ∀ u ∈ us, 0 ≤ u) (hB : MBnd L T) :
    MBnd (us.map (det j) ++ L) (MstepsDet j us T) := by
  induction us with
  | nil => simpa [MstepsDet] using hB
  | cons u us ih =>
    have hu0 : 0 ≤ u := hu u (by simp)
    have ih' := ih (fun v hv => hu v (by simp [hv]))
    simp only [List.map_cons, List.cons_append, MstepsDet]
    refine mbnd_cons (fun p hp => ?_) ih'
    simp [det] at hp; rw [hp]; exact hu0

end Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Support
