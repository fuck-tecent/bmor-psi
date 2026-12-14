import Mathlib

namespace TwinPrimesBothNeighborsAux

noncomputable section

open Finset

/-! ### 1. Elementary symmetric polynomials and disjoint pairs sum -/

def elemSym (k : ℕ) (U : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ T ∈ U.powersetCard k, ∏ r ∈ T, w r

lemma elemSym_zero (U : Finset ℕ) (w : ℕ → ℝ) : elemSym 0 U w = 1 := by
  simp [elemSym]

lemma elemSym_one (U : Finset ℕ) (w : ℕ → ℝ) : elemSym 1 U w = ∑ r ∈ U, w r := by
  unfold elemSym
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

lemma elemSym_nonneg (k : ℕ) (U : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ r ∈ U, 0 ≤ w r) :
    0 ≤ elemSym k U w := by
  refine Finset.sum_nonneg fun T hT => Finset.prod_nonneg fun r hr =>
    hw r ((Finset.mem_powersetCard.mp hT).1 hr)

lemma disjoint_pairs_sum_eq (U : Finset ℕ) (a b : ℕ) (w : ℕ → ℝ) :
    (∑ z ∈ ((U.powersetCard a) ×ˢ (U.powersetCard b)).filter (fun z => Disjoint z.1 z.2),
      (∏ r ∈ z.1, w r) * (∏ s ∈ z.2, w s)) =
    ((a + b).choose a : ℝ) * elemSym (a + b) U w := by
  classical
  let Pairs := ((U.powersetCard a) ×ˢ (U.powersetCard b)).filter (fun z => Disjoint z.1 z.2)
  have hmaps : ∀ z ∈ Pairs, z.1 ∪ z.2 ∈ U.powersetCard (a + b) := by
    intro z hz
    have ⟨hprod, hdisj⟩ := Finset.mem_filter.mp hz
    have ⟨hz1, hz2⟩ := Finset.mem_product.mp hprod
    have ⟨h1sub, h1card⟩ := Finset.mem_powersetCard.mp hz1
    have ⟨h2sub, h2card⟩ := Finset.mem_powersetCard.mp hz2
    refine Finset.mem_powersetCard.mpr ⟨Finset.union_subset h1sub h2sub, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, h1card, h2card]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Pairs) (t := U.powersetCard (a + b))
    (g := fun z => z.1 ∪ z.2) (f := fun z => (∏ r ∈ z.1, w r) * (∏ s ∈ z.2, w s)) hmaps
  rw [← hfib]
  unfold elemSym
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
  have hterm : ∀ z ∈ Pairs.filter (fun z => z.1 ∪ z.2 = T),
      (∏ r ∈ z.1, w r) * (∏ s ∈ z.2, w s) = ∏ r ∈ T, w r := by
    intro z hz
    have ⟨hzP, hunion⟩ := Finset.mem_filter.mp hz
    have hdisj := (Finset.mem_filter.mp hzP).2
    rw [← hunion, Finset.prod_union hdisj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_eq : (Pairs.filter (fun z => z.1 ∪ z.2 = T)).card = (T.powersetCard a).card := by
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      have ⟨hzP, hunion⟩ := Finset.mem_filter.mp hz
      have ⟨hprod, _⟩ := Finset.mem_filter.mp hzP
      have h1card := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod).1).2
      refine Finset.mem_powersetCard.mpr ⟨?_, h1card⟩
      rw [← hunion]
      exact Finset.subset_union_left
    · intro z₁ hz₁ z₂ hz₂ heq
      have ⟨hz₁P, hu₁⟩ := Finset.mem_filter.mp hz₁
      have ⟨hz₂P, hu₂⟩ := Finset.mem_filter.mp hz₂
      have hd₁ := (Finset.mem_filter.mp hz₁P).2
      have hd₂ := (Finset.mem_filter.mp hz₂P).2
      have h2eq : z₁.2 = z₂.2 := by
        have h1 : T \ z₁.1 = z₁.2 := by rw [← hu₁, Finset.union_sdiff_cancel_left hd₁]
        have h2 : T \ z₂.1 = z₂.2 := by rw [← hu₂, Finset.union_sdiff_cancel_left hd₂]
        rw [← h1, ← h2, heq]
      exact Prod.ext heq h2eq
    · intro A hA
      have ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
      refine ⟨(A, T \ A), ?_, rfl⟩
      have hdisj : Disjoint A (T \ A) := Finset.disjoint_sdiff
      have hunion : A ∪ (T \ A) = T := Finset.union_sdiff_of_subset hAsub
      have hBcard : (T \ A).card = b := by
        rw [Finset.card_sdiff_of_subset hAsub, hTcard, hAcard]
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hdisj⟩, hunion⟩
      · exact Finset.mem_powersetCard.mpr ⟨hAsub.trans hTsub, hAcard⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hTsub, hBcard⟩
  rw [hcard_eq, Finset.card_powersetCard, hTcard]

private lemma elemSym_succ_mul (k : ℕ) (U : Finset ℕ) (w : ℕ → ℝ) :
    ((k + 1 : ℕ) : ℝ) * elemSym (k + 1) U w =
      ∑ T ∈ U.powersetCard k, (∏ x ∈ T, w x) * (∑ r ∈ U \ T, w r) := by
  classical
  let Pairs := (U.powersetCard k).sigma (fun T => U \ T)
  have hL : ((k + 1 : ℕ) : ℝ) * elemSym (k + 1) U w =
      ∑ T ∈ U.powersetCard (k + 1), ∑ _r ∈ T, ∏ x ∈ T, w x := by
    unfold elemSym
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hT).2]
  rw [hL]
  let Pairs2 := (U.powersetCard (k + 1)).sigma (fun T => T)
  have h1 : (∑ T ∈ U.powersetCard (k + 1), ∑ _r ∈ T, ∏ x ∈ T, w x) =
      ∑ z ∈ Pairs2, ∏ x ∈ z.1, w x := by
    rw [Finset.sum_sigma]
  have h2 : (∑ T ∈ U.powersetCard k, (∏ x ∈ T, w x) * (∑ r ∈ U \ T, w r)) =
      ∑ z ∈ Pairs, (∏ x ∈ z.1, w x) * w z.2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma]
  rw [h1, h2]
  refine Finset.sum_bij (fun z _ => ⟨z.1.erase z.2, z.2⟩) ?_ ?_ ?_ ?_
  · intro z hz
    have ⟨hz1, hz2⟩ := Finset.mem_sigma.mp hz
    have ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hz1
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset z.2 z.1).trans hsub, ?_⟩
      rw [Finset.card_erase_of_mem hz2, hcard]
      omega
    · exact Finset.mem_sdiff.mpr ⟨hsub hz2, Finset.notMem_erase z.2 z.1⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have hz₁2 : z₁.2 ∈ z₁.1 := (Finset.mem_sigma.mp hz₁).2
    have hz₂2 : z₂.2 ∈ z₂.1 := (Finset.mem_sigma.mp hz₂).2
    have h2eq : z₁.2 = z₂.2 := congrArg Sigma.snd heq
    have h1eq : z₁.1.erase z₁.2 = z₂.1.erase z₂.2 := congrArg Sigma.fst heq
    have hset : z₁.1 = z₂.1 := by
      rw [← Finset.insert_erase hz₁2, ← Finset.insert_erase hz₂2, h1eq, h2eq]
    cases z₁; cases z₂
    simp only at hset h2eq
    subst hset; subst h2eq; rfl
  · intro y hy
    have ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
    have ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hy1
    have ⟨hyU, hynot⟩ := Finset.mem_sdiff.mp hy2
    refine ⟨⟨insert y.2 y.1, y.2⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_insert_self y.2 y.1⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hyU hsub, ?_⟩
      rw [Finset.card_insert_of_notMem hynot, hcard]
    · simp [Finset.erase_insert hynot]
  · intro z hz
    have hz2 : z.2 ∈ z.1 := (Finset.mem_sigma.mp hz).2
    have hmul := Finset.mul_prod_erase z.1 w hz2
    linarith only [hmul]

private lemma elemSym_diag_le (k : ℕ) (U : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ r ∈ U, 0 ≤ w r) :
    (∑ T ∈ U.powersetCard (k + 1), (∏ x ∈ T, w x) * (∑ r ∈ T, w r)) ≤
      (∑ r ∈ U, w r ^ 2) * elemSym k U w := by
  classical
  have h1 : (∑ T ∈ U.powersetCard (k + 1), (∏ x ∈ T, w x) * (∑ r ∈ T, w r)) =
      ∑ T ∈ U.powersetCard k, (∏ x ∈ T, w x) * (∑ r ∈ U \ T, w r ^ 2) := by
    let Pairs1 := (U.powersetCard (k + 1)).sigma (fun T => T)
    let Pairs2 := (U.powersetCard k).sigma (fun T => U \ T)
    have hL : (∑ T ∈ U.powersetCard (k + 1), (∏ x ∈ T, w x) * (∑ r ∈ T, w r)) =
        ∑ z ∈ Pairs1, (∏ x ∈ z.1, w x) * w z.2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma]
    have hR : (∑ T ∈ U.powersetCard k, (∏ x ∈ T, w x) * (∑ r ∈ U \ T, w r ^ 2)) =
        ∑ z ∈ Pairs2, (∏ x ∈ z.1, w x) * w z.2 ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma]
    rw [hL, hR]
    refine Finset.sum_bij (fun z _ => ⟨z.1.erase z.2, z.2⟩) ?_ ?_ ?_ ?_
    · intro z hz
      have ⟨hz1, hz2⟩ := Finset.mem_sigma.mp hz
      have ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hz1
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset z.2 z.1).trans hsub, ?_⟩
        rw [Finset.card_erase_of_mem hz2, hcard]
        omega
      · exact Finset.mem_sdiff.mpr ⟨hsub hz2, Finset.notMem_erase z.2 z.1⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have hz₁2 : z₁.2 ∈ z₁.1 := (Finset.mem_sigma.mp hz₁).2
      have hz₂2 : z₂.2 ∈ z₂.1 := (Finset.mem_sigma.mp hz₂).2
      have h2eq : z₁.2 = z₂.2 := congrArg Sigma.snd heq
      have h1eq : z₁.1.erase z₁.2 = z₂.1.erase z₂.2 := congrArg Sigma.fst heq
      have hset : z₁.1 = z₂.1 := by
        rw [← Finset.insert_erase hz₁2, ← Finset.insert_erase hz₂2, h1eq, h2eq]
      cases z₁; cases z₂
      simp only at hset h2eq
      subst hset; subst h2eq; rfl
    · intro y hy
      have ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
      have ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hy1
      have ⟨hyU, hynot⟩ := Finset.mem_sdiff.mp hy2
      refine ⟨⟨insert y.2 y.1, y.2⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_insert_self y.2 y.1⟩
        refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hyU hsub, ?_⟩
        rw [Finset.card_insert_of_notMem hynot, hcard]
      · simp [Finset.erase_insert hynot]
    · intro z hz
      have hz2 : z.2 ∈ z.1 := (Finset.mem_sigma.mp hz).2
      have hmul := Finset.mul_prod_erase z.1 w hz2
      rw [← hmul]
      ring
  rw [h1, mul_comm]
  unfold elemSym
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun T hT => ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun x hx =>
    hw x ((Finset.mem_powersetCard.mp hT).1 hx))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)

lemma elemSym_fact_le_pow (k : ℕ) (U : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ r ∈ U, 0 ≤ w r) :
    (k.factorial : ℝ) * elemSym k U w ≤ (∑ r ∈ U, w r) ^ k := by
  induction k with
  | zero => simp [elemSym_zero]
  | succ k ih =>
    have hmul := elemSym_succ_mul k U w
    have hle : ((k + 1 : ℕ) : ℝ) * elemSym (k + 1) U w ≤
        (∑ r ∈ U, w r) * elemSym k U w := by
      rw [hmul, mul_comm]
      unfold elemSym
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun T hT => ?_
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun x hx =>
        hw x ((Finset.mem_powersetCard.mp hT).1 hx))
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun r hr _ => hw r hr)
    have hS1 : 0 ≤ ∑ r ∈ U, w r := Finset.sum_nonneg hw
    have hfac : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    calc
      ((k + 1).factorial : ℝ) * elemSym (k + 1) U w
          = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * elemSym (k + 1) U w) := by
            rw [hfac]; ring
      _ ≤ (k.factorial : ℝ) * ((∑ r ∈ U, w r) * elemSym k U w) :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = (∑ r ∈ U, w r) * ((k.factorial : ℝ) * elemSym k U w) := by ring
      _ ≤ (∑ r ∈ U, w r) * (∑ r ∈ U, w r) ^ k :=
            mul_le_mul_of_nonneg_left ih hS1
      _ = (∑ r ∈ U, w r) ^ (k + 1) := by rw [pow_succ']

lemma pow_sub_elemSym_fact_le (k : ℕ) (U : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ r ∈ U, 0 ≤ w r) :
    (∑ r ∈ U, w r) ^ k - (k.factorial : ℝ) * elemSym k U w ≤
      (k : ℝ) ^ 2 * (∑ r ∈ U, w r ^ 2) * (max (∑ r ∈ U, w r) 1) ^ k := by
  let S1 := ∑ r ∈ U, w r
  let S2 := ∑ r ∈ U, w r ^ 2
  let M := max S1 1
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg hw
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hM1 : 1 ≤ M := le_max_right S1 1
  have hS1M : S1 ≤ M := le_max_left S1 1
  have hM0 : 0 ≤ M := by linarith only [hM1]
  induction k with
  | zero =>
    rw [elemSym_zero]
    norm_num
  | succ k ih =>
    cases k with
    | zero =>
      rw [zero_add, elemSym_one, pow_one, Nat.factorial_one, Nat.cast_one, one_mul]
      change S1 - S1 ≤ _
      rw [sub_self]
      positivity
    | succ m =>
      have hsucc := elemSym_succ_mul (m + 1) U w
      have hdiff_elem : S1 * elemSym (m + 1) U w - ((m + 2 : ℕ) : ℝ) * elemSym (m + 2) U w ≤
          S2 * elemSym m U w := by
        have hdecomp : S1 * elemSym (m + 1) U w - ((m + 2 : ℕ) : ℝ) * elemSym (m + 2) U w =
            ∑ T ∈ U.powersetCard (m + 1), (∏ x ∈ T, w x) * (∑ r ∈ T, w r) := by
          rw [hsucc, mul_comm S1]
          unfold elemSym
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hsub : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
          have hsplit : (∑ r ∈ U \ T, w r) + (∑ r ∈ T, w r) = S1 :=
            Finset.sum_sdiff hsub
          rw [← hsplit]
          ring
        rw [hdecomp]
        exact elemSym_diag_le m U w hw
      have hfac_m : ((m + 1).factorial : ℝ) * elemSym m U w ≤ ((m + 1 : ℕ) : ℝ) * S1 ^ m := by
        have h1 := elemSym_fact_le_pow m U w hw
        have hf : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hf, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have hS1_pow_le : S1 ^ m ≤ M ^ (m + 2) := by
        calc
          S1 ^ m ≤ M ^ m := pow_le_pow_left₀ hS1 hS1M m
          _ ≤ M ^ (m + 2) := pow_le_pow_right₀ hM1 (by omega)
      have hstep1 : S1 * (S1 ^ (m + 1) - ((m + 1).factorial : ℝ) * elemSym (m + 1) U w) ≤
          ((m + 1 : ℕ) : ℝ) ^ 2 * S2 * M ^ (m + 2) := by
        calc
          S1 * (S1 ^ (m + 1) - ((m + 1).factorial : ℝ) * elemSym (m + 1) U w)
              ≤ S1 * (((m + 1 : ℕ) : ℝ) ^ 2 * S2 * M ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left ih hS1
          _ ≤ M * (((m + 1 : ℕ) : ℝ) ^ 2 * S2 * M ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right hS1M (by positivity)
          _ = ((m + 1 : ℕ) : ℝ) ^ 2 * S2 * M ^ (m + 2) := by
                rw [pow_succ']; ring
      have hstep2 : ((m + 1).factorial : ℝ) *
          (S1 * elemSym (m + 1) U w - ((m + 2 : ℕ) : ℝ) * elemSym (m + 2) U w) ≤
          ((m + 1 : ℕ) : ℝ) * S2 * M ^ (m + 2) := by
        calc
          ((m + 1).factorial : ℝ) *
              (S1 * elemSym (m + 1) U w - ((m + 2 : ℕ) : ℝ) * elemSym (m + 2) U w)
              ≤ ((m + 1).factorial : ℝ) * (S2 * elemSym m U w) :=
                mul_le_mul_of_nonneg_left hdiff_elem (Nat.cast_nonneg _)
          _ = S2 * (((m + 1).factorial : ℝ) * elemSym m U w) := by ring
          _ ≤ S2 * (((m + 1 : ℕ) : ℝ) * S1 ^ m) := mul_le_mul_of_nonneg_left hfac_m hS2
          _ ≤ S2 * (((m + 1 : ℕ) : ℝ) * M ^ (m + 2)) := by
                apply mul_le_mul_of_nonneg_left _ hS2
                exact mul_le_mul_of_nonneg_left hS1_pow_le (Nat.cast_nonneg _)
          _ = ((m + 1 : ℕ) : ℝ) * S2 * M ^ (m + 2) := by ring
      have hfac2 : ((m + 2).factorial : ℝ) = ((m + 1).factorial : ℝ) * ((m + 2 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
      have hdecomp2 : S1 ^ (m + 2) - ((m + 2).factorial : ℝ) * elemSym (m + 2) U w =
          S1 * (S1 ^ (m + 1) - ((m + 1).factorial : ℝ) * elemSym (m + 1) U w) +
          ((m + 1).factorial : ℝ) *
            (S1 * elemSym (m + 1) U w - ((m + 2 : ℕ) : ℝ) * elemSym (m + 2) U w) := by
        rw [hfac2, pow_succ']
        ring
      have hcoef : ((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
        push_cast
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith only [hm]
      have hcomb : ((m + 1 : ℕ) : ℝ) ^ 2 * S2 * M ^ (m + 2) +
          ((m + 1 : ℕ) : ℝ) * S2 * M ^ (m + 2) ≤
          ((m + 2 : ℕ) : ℝ) ^ 2 * S2 * M ^ (m + 2) := by
        have := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ S2 * M ^ (m + 2) by positivity)
        linarith only [this]
      linarith only [hdecomp2, hstep1, hstep2, hcomb]

/-! ### 2. Third-order inclusion-exclusion polynomial and log(7/4) lower bound -/

def incExcl3 (y₁ y₂ : ℕ) : ℝ :=
  (y₁.choose 1 : ℝ) * (y₂.choose 1 : ℝ)
  - 2 * (y₁.choose 2 : ℝ) * (y₂.choose 1 : ℝ)
  - 2 * (y₁.choose 1 : ℝ) * (y₂.choose 2 : ℝ)
  + 3 * (y₁.choose 3 : ℝ) * (y₂.choose 1 : ℝ)
  + 4 * (y₁.choose 2 : ℝ) * (y₂.choose 2 : ℝ)
  + 3 * (y₁.choose 1 : ℝ) * (y₂.choose 3 : ℝ)
  - 4 * (y₁.choose 4 : ℝ) * (y₂.choose 1 : ℝ)
  - 6 * (y₁.choose 3 : ℝ) * (y₂.choose 2 : ℝ)
  - 6 * (y₁.choose 2 : ℝ) * (y₂.choose 3 : ℝ)
  - 4 * (y₁.choose 1 : ℝ) * (y₂.choose 4 : ℝ)

private lemma choose_one_real (n : ℕ) : (n.choose 1 : ℝ) = (n : ℝ) := by
  simp

private lemma choose_two_real (n : ℕ) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.choose_two_right]
    have hmul : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
      have hev : Even ((k + 1) * k) := Nat.even_mul_pred_self (k + 1)
      obtain ⟨r, hr⟩ := hev
      omega
    have hcast : (2 : ℝ) * (((k + 1) * k / 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast hmul
    push_cast at hcast ⊢
    linarith only [hcast]

private lemma choose_three_real (n : ℕ) :
    6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add]
    have h2 := choose_two_real k
    push_cast
    linarith only [ih, h2]

private lemma choose_four_real (n : ℕ) :
    24 * (n.choose 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add]
    have h3 := choose_three_real k
    push_cast
    linarith only [ih, h3]

lemma incExcl3_le_ind (y₁ y₂ : ℕ) :
    incExcl3 y₁ y₂ ≤ if y₁ = 1 ∧ y₂ = 1 then (1 : ℝ) else 0 := by
  cases y₁ with
  | zero =>
    simp [incExcl3]
  | succ m₁ =>
    cases y₂ with
    | zero =>
      simp [incExcl3]
    | succ m₂ =>
      have hid : 6 * incExcl3 (m₁ + 1) (m₂ + 1) =
          -((m₁ : ℝ) + 1) * ((m₂ : ℝ) + 1) *
            ((m₁ : ℝ) + (m₂ : ℝ) - 1) * ((m₁ : ℝ) + (m₂ : ℝ) - 2) * ((m₁ : ℝ) + (m₂ : ℝ) - 3) := by
        unfold incExcl3
        have c1a := choose_one_real (m₁ + 1)
        have c2a := choose_two_real (m₁ + 1)
        have c3a := choose_three_real (m₁ + 1)
        have c4a := choose_four_real (m₁ + 1)
        have c1b := choose_one_real (m₂ + 1)
        have c2b := choose_two_real (m₂ + 1)
        have c3b := choose_three_real (m₂ + 1)
        have c4b := choose_four_real (m₂ + 1)
        have h2a : ((m₁ + 1).choose 2 : ℝ) = ((m₁ + 1 : ℕ) : ℝ) * (((m₁ + 1 : ℕ) : ℝ) - 1) / 2 := by
          linarith only [c2a]
        have h3a : ((m₁ + 1).choose 3 : ℝ) = ((m₁ + 1 : ℕ) : ℝ) * (((m₁ + 1 : ℕ) : ℝ) - 1) * (((m₁ + 1 : ℕ) : ℝ) - 2) / 6 := by
          linarith only [c3a]
        have h4a : ((m₁ + 1).choose 4 : ℝ) = ((m₁ + 1 : ℕ) : ℝ) * (((m₁ + 1 : ℕ) : ℝ) - 1) * (((m₁ + 1 : ℕ) : ℝ) - 2) * (((m₁ + 1 : ℕ) : ℝ) - 3) / 24 := by
          linarith only [c4a]
        have h2b : ((m₂ + 1).choose 2 : ℝ) = ((m₂ + 1 : ℕ) : ℝ) * (((m₂ + 1 : ℕ) : ℝ) - 1) / 2 := by
          linarith only [c2b]
        have h3b : ((m₂ + 1).choose 3 : ℝ) = ((m₂ + 1 : ℕ) : ℝ) * (((m₂ + 1 : ℕ) : ℝ) - 1) * (((m₂ + 1 : ℕ) : ℝ) - 2) / 6 := by
          linarith only [c3b]
        have h4b : ((m₂ + 1).choose 4 : ℝ) = ((m₂ + 1 : ℕ) : ℝ) * (((m₂ + 1 : ℕ) : ℝ) - 1) * (((m₂ + 1 : ℕ) : ℝ) - 2) * (((m₂ + 1 : ℕ) : ℝ) - 3) / 24 := by
          linarith only [c4b]
        rw [c1a, c1b, h2a, h2b, h3a, h3b, h4a, h4b]
        push_cast
        ring
      by_cases hm : m₁ + m₂ = 0
      · have hm1 : m₁ = 0 := by omega
        have hm2 : m₂ = 0 := by omega
        subst hm1; subst hm2
        simp only [zero_add, and_self, ↓reduceIte]
        norm_num [incExcl3, Nat.choose]
      · have hne : ¬ (m₁ + 1 = 1 ∧ m₂ + 1 = 1) := by omega
        simp only [hne, ↓reduceIte]
        have hnonpos : 6 * incExcl3 (m₁ + 1) (m₂ + 1) ≤ 0 := by
          rw [hid]
          have hpos1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
          have hpos2 : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
          have hprod : 0 ≤ ((m₁ : ℝ) + (m₂ : ℝ) - 1) * ((m₁ : ℝ) + (m₂ : ℝ) - 2) *
              ((m₁ : ℝ) + (m₂ : ℝ) - 3) := by
            rcases lt_or_ge (m₁ + m₂) 4 with hlt | hge
            · have : m₁ + m₂ = 1 ∨ m₁ + m₂ = 2 ∨ m₁ + m₂ = 3 := by omega
              rcases this with h | h | h
              · have hr : (m₁ : ℝ) + (m₂ : ℝ) = 1 := by exact_mod_cast h
                rw [hr]; norm_num
              · have hr : (m₁ : ℝ) + (m₂ : ℝ) = 2 := by exact_mod_cast h
                rw [hr]; norm_num
              · have hr : (m₁ : ℝ) + (m₂ : ℝ) = 3 := by exact_mod_cast h
                rw [hr]; norm_num
            · have hr : (4 : ℝ) ≤ (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast hge
              have f1 : 0 ≤ (m₁ : ℝ) + (m₂ : ℝ) - 1 := by linarith only [hr]
              have f2 : 0 ≤ (m₁ : ℝ) + (m₂ : ℝ) - 2 := by linarith only [hr]
              have f3 : 0 ≤ (m₁ : ℝ) + (m₂ : ℝ) - 3 := by linarith only [hr]
              exact mul_nonneg (mul_nonneg f1 f2) f3
          have hbig : 0 ≤ ((m₁ : ℝ) + 1) * ((m₂ : ℝ) + 1) *
              (((m₁ : ℝ) + (m₂ : ℝ) - 1) * ((m₁ : ℝ) + (m₂ : ℝ) - 2) * ((m₁ : ℝ) + (m₂ : ℝ) - 3)) :=
            mul_nonneg (mul_nonneg hpos1.le hpos2.le) hprod
          linarith only [hbig]
        linarith only [hnonpos]

lemma log_seven_fourths_bounds :
    (1 / 2 : ℝ) < Real.log (7 / 4 : ℝ) ∧ Real.log (7 / 4 : ℝ) < 3 / 5 := by
  constructor
  · have he := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (7 / 4 : ℝ) ^ 2 := by
      have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      rw [this]
      linarith only [he]
    have hlt : Real.exp (1 / 2 : ℝ) < 7 / 4 := by
      nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
    have hlog := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hlt
    rwa [Real.log_exp] at hlog
  · have he := Real.exp_one_gt_d9
    have hpow : (7 / 4 : ℝ) ^ 5 < Real.exp (3 / 5 : ℝ) ^ 5 := by
      have h1 : Real.exp (3 / 5 : ℝ) ^ 5 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      rw [h1]
      have h2 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ (by linarith only [he]) (by norm_num) (by decide)
      linarith only [h2]
    have hlt : (7 / 4 : ℝ) < Real.exp (3 / 5 : ℝ) := by
      by_contra hge
      have hle := not_lt.mp hge
      have := pow_le_pow_left₀ (Real.exp_pos (3 / 5 : ℝ)).le hle 5
      linarith only [hpow, this]
    have hlog := Real.log_lt_log (by norm_num) hlt
    rwa [Real.log_exp] at hlog

lemma incExcl3_poisson_lower :
    let μ := Real.log (7 / 4 : ℝ)
    (1 / 40 : ℝ) ≤
      μ ^ 2 / 2
      - 2 * (μ ^ 3 / (2 * 2)) - 2 * (μ ^ 3 / (2 * 2))
      + 3 * (μ ^ 4 / (2 * 6)) + 4 * (μ ^ 4 / (2 * 4)) + 3 * (μ ^ 4 / (2 * 6))
      - 4 * (μ ^ 5 / (2 * 24)) - 6 * (μ ^ 5 / (2 * 12))
      - 6 * (μ ^ 5 / (2 * 12)) - 4 * (μ ^ 5 / (2 * 24)) := by
  intro μ
  have ⟨hlo, hhi⟩ := log_seven_fourths_bounds
  change (1 / 2 : ℝ) < μ at hlo
  change μ < 3 / 5 at hhi
  have hrew : μ ^ 2 / 2
      - 2 * (μ ^ 3 / (2 * 2)) - 2 * (μ ^ 3 / (2 * 2))
      + 3 * (μ ^ 4 / (2 * 6)) + 4 * (μ ^ 4 / (2 * 4)) + 3 * (μ ^ 4 / (2 * 6))
      - 4 * (μ ^ 5 / (2 * 24)) - 6 * (μ ^ 5 / (2 * 12))
      - 6 * (μ ^ 5 / (2 * 12)) - 4 * (μ ^ 5 / (2 * 24)) =
      (μ ^ 2 / 2) * (1 - 2 * μ + (2 * μ) ^ 2 / 2 - (2 * μ) ^ 3 / 6) := by
    ring
  rw [hrew]
  let t : ℝ := 2 * μ
  have ht_hi : t < 6 / 5 := by dsimp only [t]; linarith only [hhi]
  have hpoly : (29 / 125 : ℝ) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
    have hfac : (1 - t + t ^ 2 / 2 - t ^ 3 / 6) - 29 / 125 =
        (6 / 5 - t) * ((t - 9 / 10) ^ 2 + 303 / 100) / 6 := by ring
    have hpos : 0 ≤ (6 / 5 - t) * ((t - 9 / 10) ^ 2 + 303 / 100) / 6 := by
      have h1 : 0 ≤ 6 / 5 - t := by linarith only [ht_hi]
      have h2 : 0 ≤ (t - 9 / 10) ^ 2 + 303 / 100 := by positivity
      positivity
    linarith only [hfac, hpos]
  have hmu_sq : (1 / 8 : ℝ) ≤ μ ^ 2 / 2 := by nlinarith only [hlo]
  have hprod := mul_le_mul hmu_sq hpoly (by norm_num) (by positivity)
  change (1 / 8 : ℝ) * (29 / 125) ≤ (μ ^ 2 / 2) * (1 - 2 * μ + (2 * μ) ^ 2 / 2 - (2 * μ) ^ 3 / 6) at hprod
  linarith only [hprod]

/-! ### 3. CRT for opposite shifts `p + 2` and `p - 2` -/

lemma exists_crt_coprime_residue {A B : Finset ℕ}
    (hA : ∀ r ∈ A, r.Prime ∧ 5 ≤ r) (hB : ∀ s ∈ B, s.Prime ∧ 5 ≤ s) (hdisj : Disjoint A B) :
    let qA := ∏ r ∈ A, r
    let qB := ∏ s ∈ B, s
    let q := qA * qB
    1 ≤ q ∧ q.totient = (∏ r ∈ A, (r - 1)) * (∏ s ∈ B, (s - 1)) ∧
    ∃ c : ℕ, c.Coprime q ∧
      ∀ p : ℕ, 2 ≤ p → ((∀ r ∈ A, r ∣ p + 2) ∧ (∀ s ∈ B, s ∣ p - 2) ↔ p ≡ c [MOD q]) := by
  intro qA qB q
  have hA_odd : ∀ r ∈ A, Odd r := fun r hr =>
    (hA r hr).1.odd_of_ne_two (by have := (hA r hr).2; omega)
  have hB_odd : ∀ s ∈ B, Odd s := fun s hs =>
    (hB s hs).1.odd_of_ne_two (by have := (hB s hs).2; omega)
  have hqA_pos : 0 < qA := Finset.prod_pos (fun r hr => (hA r hr).1.pos)
  have hqB_pos : 0 < qB := Finset.prod_pos (fun s hs => (hB s hs).1.pos)
  have hq_ge1 : 1 ≤ q := Nat.mul_pos hqA_pos hqB_pos
  have hcopAB : qA.Coprime qB := by
    refine Nat.Coprime.prod_left fun r hr => Nat.Coprime.prod_right fun s hs => ?_
    have hne : r ≠ s := fun heq => Finset.disjoint_left.mp hdisj hr (heq ▸ hs)
    exact (Nat.coprime_primes (hA r hr).1 (hB s hs).1).mpr hne
  have htotA : qA.totient = ∏ r ∈ A, (r - 1) := by
    have hprim : ∀ r ∈ A, r.Prime := fun r hr => (hA r hr).1
    clear hA_odd hB_odd hqA_pos hqB_pos hq_ge1 hcopAB hA hB hdisj qB q
    induction A using Finset.induction_on with
    | empty => simp [qA]
    | insert r S hr ih =>
      have hrP : r.Prime := hprim r (Finset.mem_insert_self r S)
      have hSP : ∀ x ∈ S, x.Prime := fun x hx => hprim x (Finset.mem_insert_of_mem hx)
      have hcop : r.Coprime (∏ x ∈ S, x) := Nat.Coprime.prod_right fun x hx =>
        (Nat.coprime_primes hrP (hSP x hx)).mpr (fun heq => hr (heq ▸ hx))
      dsimp only [qA]
      rw [Finset.prod_insert hr, Finset.prod_insert hr, Nat.totient_mul hcop,
        Nat.totient_prime hrP, ih hSP]
  have htotB : qB.totient = ∏ s ∈ B, (s - 1) := by
    have hprim : ∀ s ∈ B, s.Prime := fun s hs => (hB s hs).1
    clear hA_odd hB_odd hqA_pos hqB_pos hq_ge1 hcopAB hA hB hdisj qA q htotA
    induction B using Finset.induction_on with
    | empty => simp [qB]
    | insert s S hs ih =>
      have hsP : s.Prime := hprim s (Finset.mem_insert_self s S)
      have hSP : ∀ x ∈ S, x.Prime := fun x hx => hprim x (Finset.mem_insert_of_mem hx)
      have hcop : s.Coprime (∏ x ∈ S, x) := Nat.Coprime.prod_right fun x hx =>
        (Nat.coprime_primes hsP (hSP x hx)).mpr (fun heq => hs (heq ▸ hx))
      dsimp only [qB]
      rw [Finset.prod_insert hs, Finset.prod_insert hs, Nat.totient_mul hcop,
        Nat.totient_prime hsP, ih hSP]
  have htot : q.totient = (∏ r ∈ A, (r - 1)) * (∏ s ∈ B, (s - 1)) := by
    dsimp only [q]
    rw [Nat.totient_mul hcopAB, htotA, htotB]
  have hprod_odd : ∀ S : Finset ℕ, (∀ x ∈ S, Odd x) → Odd (∏ x ∈ S, x) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert x T hx ih =>
      rw [Finset.prod_insert hx]
      exact (hS x (Finset.mem_insert_self x T)).mul
        (ih (fun y hy => hS y (Finset.mem_insert_of_mem hy)))
  have hqA_odd : Odd qA := hprod_odd A hA_odd
  have hqB_odd : Odd qB := hprod_odd B hB_odd
  let aRes : ℕ := if qA = 1 then 0 else qA - 2
  have haRes_add : qA ∣ aRes + 2 := by
    dsimp only [aRes]
    split_ifs with h1
    · rw [h1]; exact one_dvd _
    · have : 3 ≤ qA := by
        obtain ⟨k, hk⟩ := hqA_odd
        omega
      rw [Nat.sub_add_cancel (by omega : 2 ≤ qA)]
  let crt := Nat.chineseRemainder hcopAB aRes 2
  refine ⟨hq_ge1, htot, crt.val, ?_, ?_⟩
  · have hcA : crt.val ≡ aRes [MOD qA] := crt.property.1
    have hcB : crt.val ≡ 2 [MOD qB] := crt.property.2
    have hcopA : crt.val.Coprime qA := by
      rw [Nat.Coprime]
      have hgcd : crt.val.gcd qA = aRes.gcd qA := hcA.gcd_eq
      rw [hgcd]
      dsimp only [aRes]
      split_ifs with h1
      · simp [h1]
      · have hqA3 : 3 ≤ qA := by obtain ⟨k, hk⟩ := hqA_odd; omega
        have h2 : (qA - 2).Coprime qA := by
          have hcop2 : Nat.Coprime 2 qA := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
            (by obtain ⟨k, hk⟩ := hqA_odd; omega)
          have hsub : (qA - 2) + 2 = qA := Nat.sub_add_cancel (by omega)
          rw [Nat.Coprime]
          have hd : Nat.gcd (qA - 2) qA ∣ 2 := by
            have hd1 : Nat.gcd (qA - 2) qA ∣ qA - 2 := Nat.gcd_dvd_left _ _
            have hd2 : Nat.gcd (qA - 2) qA ∣ qA := Nat.gcd_dvd_right _ _
            have hd2' : Nat.gcd (qA - 2) qA ∣ (qA - 2) + 2 := by rw [hsub]; exact hd2
            exact (Nat.dvd_add_right hd1).mp hd2'
          have hdq : Nat.gcd (qA - 2) qA ∣ qA := Nat.gcd_dvd_right _ _
          exact Nat.eq_one_of_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd hd hdq)
        exact h2.gcd_eq_one
    have hcopB : crt.val.Coprime qB := by
      rw [Nat.Coprime, hcB.gcd_eq]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
        (by obtain ⟨k, hk⟩ := hqB_odd; omega)).gcd_eq_one
    exact hcopA.mul_right hcopB
  · intro p hp2
    have hprod_dvd : ∀ (S : Finset ℕ) (m : ℕ), (∀ x ∈ S, x.Prime) → (∀ x ∈ S, x ∣ m) →
        (∏ x ∈ S, x) ∣ m := by
      intro S m hSp hSm
      induction S using Finset.induction_on with
      | empty => simp
      | insert x T hx ih =>
        rw [Finset.prod_insert hx]
        have hxP : x.Prime := hSp x (Finset.mem_insert_self x T)
        have hTP : ∀ y ∈ T, y.Prime := fun y hy => hSp y (Finset.mem_insert_of_mem hy)
        have hcop : x.Coprime (∏ y ∈ T, y) := Nat.Coprime.prod_right fun y hy =>
          (Nat.coprime_primes hxP (hTP y hy)).mpr (fun heq => hx (heq ▸ hy))
        exact hcop.mul_dvd_of_dvd_of_dvd (hSm x (Finset.mem_insert_self x T))
          (ih hTP (fun y hy => hSm y (Finset.mem_insert_of_mem hy)))
    have hiffA : (∀ r ∈ A, r ∣ p + 2) ↔ qA ∣ p + 2 := by
      constructor
      · intro h
        exact hprod_dvd A (p + 2) (fun r hr => (hA r hr).1) h
      · intro h r hr
        exact (Finset.dvd_prod_of_mem _ hr).trans h
    have hiffB : (∀ s ∈ B, s ∣ p - 2) ↔ qB ∣ p - 2 := by
      constructor
      · intro h
        exact hprod_dvd B (p - 2) (fun s hs => (hB s hs).1) h
      · intro h s hs
        exact (Finset.dvd_prod_of_mem _ hs).trans h
    have hmodA : qA ∣ p + 2 ↔ p ≡ aRes [MOD qA] := by
      constructor
      · intro h
        have h1 : p + 2 ≡ aRes + 2 [MOD qA] := by
          rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp h, Nat.dvd_iff_mod_eq_zero.mp haRes_add]
        exact Nat.ModEq.add_right_cancel' 2 h1
      · intro h
        have h1 : p + 2 ≡ aRes + 2 [MOD qA] := h.add_right 2
        rw [Nat.dvd_iff_mod_eq_zero]
        rw [Nat.ModEq] at h1
        rw [h1, Nat.dvd_iff_mod_eq_zero.mp haRes_add]
    have hmodB : qB ∣ p - 2 ↔ p ≡ 2 [MOD qB] := by
      constructor
      · intro h
        have h1 : p - 2 ≡ 0 [MOD qB] := Nat.modEq_zero_iff_dvd.mpr h
        have h2 := h1.add_right 2
        rwa [Nat.sub_add_cancel hp2, zero_add] at h2
      · intro h
        have h1 : (p - 2) + 2 ≡ 0 + 2 [MOD qB] := by
          rwa [Nat.sub_add_cancel hp2, zero_add]
        exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 2 h1)
    rw [hiffA, hiffB, hmodA, hmodB]
    constructor
    · rintro ⟨h1, h2⟩
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcopAB).mp
        ⟨h1.trans crt.property.1.symm, h2.trans crt.property.2.symm⟩
    · intro h
      have ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcopAB).mpr h
      exact ⟨h1.trans crt.property.1, h2.trans crt.property.2⟩

/-! ### 4. Elementary reciprocal-square tail sum bound -/

lemma sum_inv_sq_tail_le (L U : ℕ) (hL : 2 ≤ L) :
    (∑ k ∈ Finset.Icc L U, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 1 / ((L : ℝ) - 1) := by
  have hLr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith only [hLr]
  have hstep : ∀ k ∈ Finset.Icc L U,
      (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := hL.trans (Finset.mem_Icc.mp hk).1
    have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith only [hkr]
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hkr]
    rw [div_sub_div _ _ hk1.ne' hk0.ne', div_le_div_iff₀ (sq_pos_of_pos hk0) (mul_pos hk1 hk0)]
    nlinarith only [hkr]
  have hsum := Finset.sum_le_sum hstep
  have hexact : ∀ d : ℕ,
      (∑ k ∈ Finset.Icc L (L + d), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) =
        1 / ((L : ℝ) - 1) - 1 / ((L + d : ℕ) : ℝ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ihd =>
      have hI : Finset.Icc L (L + (d + 1)) = insert (L + d + 1) (Finset.Icc L (L + d)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : L + d + 1 ∉ Finset.Icc L (L + d) := by simp
      rw [hI, Finset.sum_insert hnm, ihd]
      push_cast
      ring
  refine hsum.trans ?_
  by_cases hLU : U < L
  · have : Finset.Icc L U = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    exact div_nonneg zero_le_one hL1_pos.le
  · have hU : U = L + (U - L) := by omega
    rw [hU, hexact (U - L)]
    have hpos : (0 : ℝ) ≤ 1 / ((L + (U - L) : ℕ) : ℝ) := by positivity
    linarith only [hpos]

end
end TwinPrimesBothNeighborsAux
