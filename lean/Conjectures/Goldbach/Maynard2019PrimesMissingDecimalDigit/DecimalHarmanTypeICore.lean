import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanTypeII1

/-!
# Harman Type I Closure Core Toolkit for Maynard (2019) Base-10 Missing Digit

Provides the combinatorial and analytic machinery needed to bound `harmanTypeISum`:
1. Exact downward Buchstab tree identity (`buchstab_tree_identity`) expanding `siftSum w X d z`
   down to `z₀` while stopping immediately at any node `inTypeII C`.
2. Global injectivity of `(d, S) ↦ d * ∏ S` for `C.z₁`-rough `d` and `S ⊆ primeIco z₀ C.z₁`,
   together with Brun-leaf upper bounds (`< C.z₅`) and exit-leaf minimum-prime identification.
3. Prime-factor count bound `primeFactors_card_le_2500` and general smooth/rough reciprocal sum
   bound `sum_inv_rough_le_exp` (`∑_{1 ≤ m < 10^k, isRough z₀ m} 1 / m ≤ 4 * 10^9`).
4. Type II exit-leaf bucketed off-diagonal and two-case diagonal Brun closure
   (`eventually_typeI_exit_leaves_le`).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset Filter

section BuchstabTree

/-- Elements of `S` that are `≥ p` (inclusive upper slice in descending prime order). -/
def upperSlice (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun q => p ≤ q)

/-- Elements of `S` that are `> p` (strict upper slice in descending prime order). -/
def strictUpperSlice (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun q => p < q)

/-- A subset `S` of primes is a Brun leaf from `d` if `d` and all descending initial products
`d * ∏_{q ∈ S, q ≥ p} q` avoid `inTypeII C`. -/
def isBrunLeaf (C : HarmanCutoffs) (d : ℕ) (S : Finset ℕ) : Prop :=
  ¬ inTypeII C d ∧ ∀ p ∈ S, ¬ inTypeII C (d * ∏ q ∈ upperSlice S p, q)

instance instDecidableIsBrunLeaf (C : HarmanCutoffs) (d : ℕ) (S : Finset ℕ) :
    Decidable (isBrunLeaf C d S) := by
  unfold isBrunLeaf; infer_instance

/-- A nonempty subset `S` of primes is a Type II exit leaf from `d` if `d` and all strict
descending initial products avoid `inTypeII C`, while the full product `d * ∏ S` satisfies
`inTypeII C`. -/
def isExitLeaf (C : HarmanCutoffs) (d : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ ¬ inTypeII C d ∧
    (∀ p ∈ S, ¬ inTypeII C (d * ∏ q ∈ strictUpperSlice S p, q)) ∧
    inTypeII C (d * ∏ q ∈ S, q)

instance instDecidableIsExitLeaf (C : HarmanCutoffs) (d : ℕ) (S : Finset ℕ) :
    Decidable (isExitLeaf C d S) := by
  unfold isExitLeaf; infer_instance

lemma isBrunLeaf_empty {C : HarmanCutoffs} {d : ℕ} (hd : ¬ inTypeII C d) :
    isBrunLeaf C d ∅ :=
  ⟨hd, fun _ hp => absurd hp (Finset.notMem_empty _)⟩

lemma not_isExitLeaf_empty (C : HarmanCutoffs) (d : ℕ) : ¬ isExitLeaf C d ∅ :=
  fun h => Finset.not_nonempty_empty h.1

lemma upperSlice_insert_of_gt {T : Finset ℕ} {p r : ℕ} (hTp : ∀ q ∈ T, q < p) :
    upperSlice (insert p T) p = {p} ∧
      (r ∈ T → upperSlice (insert p T) r = insert p (upperSlice T r)) := by
  constructor
  · ext q
    simp only [upperSlice, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hqT, hle⟩
      · rfl
      · exact absurd (hTp q hqT) (not_lt.mpr hle)
    · rintro rfl
      exact ⟨Or.inl rfl, le_rfl⟩
  · intro hr
    ext q
    simp only [upperSlice, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hqT, hle⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hqT, hle⟩
    · rintro (rfl | ⟨hqT, hle⟩)
      · exact ⟨Or.inl rfl, (hTp r hr).le⟩
      · exact ⟨Or.inr hqT, hle⟩

lemma strictUpperSlice_insert_of_gt {T : Finset ℕ} {p r : ℕ} (hTp : ∀ q ∈ T, q < p) :
    strictUpperSlice (insert p T) p = ∅ ∧
      (r ∈ T → strictUpperSlice (insert p T) r = insert p (strictUpperSlice T r)) := by
  constructor
  · ext q
    simp only [strictUpperSlice, Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | hqT) hlt
    · exact lt_irrefl _ hlt
    · exact lt_asymm (hTp q hqT) hlt
  · intro hr
    ext q
    simp only [strictUpperSlice, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hqT, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hqT, hlt⟩
    · rintro (rfl | ⟨hqT, hlt⟩)
      · exact ⟨Or.inl rfl, hTp r hr⟩
      · exact ⟨Or.inr hqT, hlt⟩

lemma isBrunLeaf_insert_iff {C : HarmanCutoffs} {d p : ℕ} {T : Finset ℕ}
    (hd : ¬ inTypeII C d) (hTp : ∀ q ∈ T, q < p) :
    isBrunLeaf C d (insert p T) ↔ ¬ inTypeII C (d * p) ∧ isBrunLeaf C (d * p) T := by
  have hp_not_T : p ∉ T := fun h => lt_irrefl p (hTp p h)
  constructor
  · intro ⟨_, hAll⟩
    have hdp : ¬ inTypeII C (d * p) := by
      have h1 := hAll p (Finset.mem_insert_self p T)
      rw [(upperSlice_insert_of_gt hTp (r := p)).1, Finset.prod_singleton] at h1
      exact h1
    refine ⟨hdp, hdp, fun r hr => ?_⟩
    have h1 := hAll r (Finset.mem_insert_of_mem hr)
    rw [(upperSlice_insert_of_gt hTp (r := r)).2 hr] at h1
    have hp_not_up : p ∉ upperSlice T r := fun h => hp_not_T (Finset.mem_filter.mp h).1
    rw [Finset.prod_insert hp_not_up, ← mul_assoc] at h1
    exact h1
  · rintro ⟨hdp, _, hT⟩
    refine ⟨hd, fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hrT
    · rw [(upperSlice_insert_of_gt hTp (r := r)).1, Finset.prod_singleton]
      exact hdp
    · rw [(upperSlice_insert_of_gt hTp (r := r)).2 hrT]
      have hp_not_up : p ∉ upperSlice T r := fun h => hp_not_T (Finset.mem_filter.mp h).1
      rw [Finset.prod_insert hp_not_up, ← mul_assoc]
      exact hT r hrT

lemma isExitLeaf_singleton_iff {C : HarmanCutoffs} {d p : ℕ} (hd : ¬ inTypeII C d) :
    isExitLeaf C d {p} ↔ inTypeII C (d * p) := by
  constructor
  · intro ⟨_, _, _, hfull⟩
    simpa using hfull
  · intro hdp
    refine ⟨Finset.singleton_nonempty p, hd, fun r hr => ?_, by simpa using hdp⟩
    rcases Finset.mem_singleton.mp hr with rfl
    have hem : strictUpperSlice {r} r = ∅ := by
      ext q
      simp only [strictUpperSlice, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro rfl; exact lt_irrefl _
    rw [hem, Finset.prod_empty, mul_one]
    exact hd

lemma isExitLeaf_insert_nonempty_iff {C : HarmanCutoffs} {d p : ℕ} {T : Finset ℕ}
    (hd : ¬ inTypeII C d) (hTp : ∀ q ∈ T, q < p) (hTne : T.Nonempty) :
    isExitLeaf C d (insert p T) ↔ ¬ inTypeII C (d * p) ∧ isExitLeaf C (d * p) T := by
  have hp_not_T : p ∉ T := fun h => lt_irrefl p (hTp p h)
  constructor
  · intro ⟨_, _, hAll, hfull⟩
    have hdp : ¬ inTypeII C (d * p) := by
      let r₀ := T.max' hTne
      have hr₀ : r₀ ∈ T := Finset.max'_mem T hTne
      have h1 := hAll r₀ (Finset.mem_insert_of_mem hr₀)
      rw [(strictUpperSlice_insert_of_gt hTp (r := r₀)).2 hr₀] at h1
      have hem : strictUpperSlice T r₀ = ∅ := by
        ext q
        simp only [strictUpperSlice, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hq hlt
        exact not_lt.mpr (Finset.le_max' T q hq) hlt
      rw [hem] at h1
      simpa using h1
    refine ⟨hdp, hTne, hdp, fun r hr => ?_, ?_⟩
    · have h1 := hAll r (Finset.mem_insert_of_mem hr)
      rw [(strictUpperSlice_insert_of_gt hTp (r := r)).2 hr] at h1
      have hp_not_up : p ∉ strictUpperSlice T r := fun h => hp_not_T (Finset.mem_filter.mp h).1
      rw [Finset.prod_insert hp_not_up, ← mul_assoc] at h1
      exact h1
    · rw [Finset.prod_insert hp_not_T, ← mul_assoc] at hfull
      exact hfull
  · rintro ⟨hdp, _, _, hT, hfull⟩
    refine ⟨Finset.insert_nonempty p T, hd, fun r hr => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hr with rfl | hrT
      · rw [(strictUpperSlice_insert_of_gt hTp (r := r)).1, Finset.prod_empty, mul_one]
        exact hd
      · rw [(strictUpperSlice_insert_of_gt hTp (r := r)).2 hrT]
        have hp_not_up : p ∉ strictUpperSlice T r := fun h => hp_not_T (Finset.mem_filter.mp h).1
        rw [Finset.prod_insert hp_not_up, ← mul_assoc]
        exact hT r hrT
    · rw [Finset.prod_insert hp_not_T, ← mul_assoc]
      exact hfull

/-- Smallest element of a finite set, defaulting to `0` on `∅`. -/
def finsetMin (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.min' h else 0

lemma finsetMin_eq_min' {S : Finset ℕ} (h : S.Nonempty) : finsetMin S = S.min' h :=
  dite_eq_left h

lemma finsetMin_singleton (p : ℕ) : finsetMin {p} = p := by
  simp [finsetMin]

lemma finsetMin_insert_of_gt {T : Finset ℕ} {p : ℕ} (hTp : ∀ q ∈ T, q < p) (hTne : T.Nonempty) :
    finsetMin (insert p T) = finsetMin T := by
  rw [finsetMin_eq_min' (Finset.insert_nonempty p T), finsetMin_eq_min' hTne]
  apply le_antisymm
  · exact Finset.min'_le (insert p T) (T.min' hTne) (Finset.mem_insert_of_mem (Finset.min'_mem T hTne))
  · apply Finset.le_min'
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqT
    · exact (hTp (T.min' hTne) (Finset.min'_mem T hTne)).le
    · exact Finset.min'_le T q hqT

/-- Exact downward Buchstab tree identity from `z` to `z₀` stopping whenever `inTypeII C`. -/
theorem buchstab_tree_identity (C : HarmanCutoffs) (w : ℕ → ℝ) (X z₀ : ℕ) :
    ∀ (z d : ℕ), 1 ≤ d → z₀ ≤ z → ¬ inTypeII C d →
      siftSum w X d z =
        ∑ S ∈ (primeIco z₀ z).powerset.filter (isBrunLeaf C d),
          (-1 : ℝ) ^ S.card * siftSum w X (d * ∏ q ∈ S, q) z₀
        + ∑ S ∈ (primeIco z₀ z).powerset.filter (isExitLeaf C d),
            (-1 : ℝ) ^ S.card * siftSum w X (d * ∏ q ∈ S, q) (finsetMin S) := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro d hd hz hd_not
    have hstep := buchstab_identity w X d z₀ z hd hz
    change siftSum w X d z =
      siftSum w X d z₀ - ∑ p ∈ primeIco z₀ z, siftSum w X (d * p) p at hstep
    rw [hstep]
    -- Split `primeIco z₀ z` into immediate Type II exits and continuing branches
    rw [sum_split_pred (primeIco z₀ z) (fun p => inTypeII C (d * p))]
    -- Apply IH to each continuing branch `p` (`z₀ ≤ p < z`, `¬ inTypeII C (d * p)`)
    have hcont :
        ∑ p ∈ (primeIco z₀ z).filter (fun p => ¬ inTypeII C (d * p)), siftSum w X (d * p) p =
          (∑ p ∈ (primeIco z₀ z).filter (fun p => ¬ inTypeII C (d * p)),
            ∑ T ∈ (primeIco z₀ p).powerset.filter (isBrunLeaf C (d * p)),
              (-1 : ℝ) ^ T.card * siftSum w X (d * p * ∏ q ∈ T, q) z₀) +
          (∑ p ∈ (primeIco z₀ z).filter (fun p => ¬ inTypeII C (d * p)),
            ∑ T ∈ (primeIco z₀ p).powerset.filter (isExitLeaf C (d * p)),
              (-1 : ℝ) ^ T.card * siftSum w X (d * p * ∏ q ∈ T, q) (finsetMin T)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_filter.mp hp
      have hp_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp'.1).1
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp'.1).2
      exact ih p hp_ico.2 (d * p) (Nat.mul_pos hd hp_prime.one_le) hp_ico.1 hp'.2
    -- Identify the Brun leaves sum by peeling off `∅` and `S.max'`
    have hbrun_eq :
        ∑ S ∈ (primeIco z₀ z).powerset.filter (isBrunLeaf C d),
          (-1 : ℝ) ^ S.card * siftSum w X (d * ∏ q ∈ S, q) z₀ =
        siftSum w X d z₀ -
          ∑ p ∈ (primeIco z₀ z).filter (fun p => ¬ inTypeII C (d * p)),
            ∑ T ∈ (primeIco z₀ p).powerset.filter (isBrunLeaf C (d * p)),
              (-1 : ℝ) ^ T.card * siftSum w X (d * p * ∏ q ∈ T, q) z₀ := by
      have hem_mem : (∅ : Finset ℕ) ∈ (primeIco z₀ z).powerset.filter (isBrunLeaf C d) :=
        Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, isBrunLeaf_empty hd_not⟩
      rw [← Finset.add_sum_erase _ _ hem_mem]
      simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, mul_one]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      have hneg :
          ∑ p ∈ (primeIco z₀ z).filter (fun p => ¬ inTypeII C (d * p)),
            -(∑ T ∈ (primeIco z₀ p).powerset.filter (isBrunLeaf C (d * p)),
              (-1 : ℝ) ^ T.card * siftSum w X (d * p * ∏ q ∈ T, q) z₀) =
          ∑ x ∈ ((primeIco z₀ z).filter (fun p => ¬ inTypeII C (d * p))).sigma
            (fun p => (primeIco z₀ p).powerset.filter (isBrunLeaf C (d * p))),
            (-1 : ℝ) ^ (x.2.card + 1) * siftSum w X (d * x.1 * ∏ q ∈ x.2, q) z₀ := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T _ => by rw [pow_succ]; ring
      rw [hneg]
      refine (Finset.sum_bij (fun (x : Σ _ : ℕ, Finset ℕ) _ => insert x.1 x.2) ?_ ?_ ?_ ?_).symm
      · intro ⟨p, T⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hp, hT⟩
        have hp' := Finset.mem_filter.mp hp
        have hT' := Finset.mem_filter.mp hT
        have hTsub : T ⊆ primeIco z₀ p := Finset.mem_powerset.mp hT'.1
        have hTp : ∀ q ∈ T, q < p := fun q hq =>
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (hTsub hq)).1).2
        have hp_lt_z : p < z := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp'.1).1).2
        have hins_sub : insert p T ⊆ primeIco z₀ z := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqT
          · exact hp'.1
          · have hq' := Finset.mem_filter.mp (hTsub hqT)
            have hq_ico := Finset.mem_Ico.mp hq'.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ico.1, hq_ico.2.trans hp_lt_z⟩, hq'.2⟩
        exact Finset.mem_erase.mpr ⟨Finset.insert_ne_empty p T,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub,
            (isBrunLeaf_insert_iff hd_not hTp).mpr ⟨hp'.2, hT'.2⟩⟩⟩
      · intro ⟨p₁, T₁⟩ hx₁ ⟨p₂, T₂⟩ hx₂ heq
        rcases Finset.mem_sigma.mp hx₁ with ⟨_, hT₁⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨_, hT₂⟩
        have hTp₁ : ∀ q ∈ T₁, q < p₁ := fun q hq =>
          (Finset.mem_Ico.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1) hq)).1).2
        have hTp₂ : ∀ q ∈ T₂, q < p₂ := fun q hq =>
          (Finset.mem_Ico.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1) hq)).1).2
        have hmax₁ : (insert p₁ T₁).max' (Finset.insert_nonempty p₁ T₁) = p₁ :=
          le_antisymm (Finset.max'_le _ _ _ fun q hq => by
            rcases Finset.mem_insert.mp hq with rfl | hqT; exact le_rfl; exact (hTp₁ q hqT).le)
            (Finset.le_max' _ _ (Finset.mem_insert_self p₁ T₁))
        have hmax₂ : (insert p₂ T₂).max' (Finset.insert_nonempty p₂ T₂) = p₂ :=
          le_antisymm (Finset.max'_le _ _ _ fun q hq => by
            rcases Finset.mem_insert.mp hq with rfl | hqT; exact le_rfl; exact (hTp₂ q hqT).le)
            (Finset.le_max' _ _ (Finset.mem_insert_self p₂ T₂))
        have hp_eq : p₁ = p₂ := by rw [← hmax₁, ← hmax₂]; congr 1
        subst hp_eq
        have hp_not₁ : p₁ ∉ T₁ := fun h => lt_irrefl p₁ (hTp₁ p₁ h)
        have hp_not₂ : p₁ ∉ T₂ := fun h => lt_irrefl p₁ (hTp₂ p₁ h)
        have hT_eq : T₁ = T₂ := by
          have := congrArg (fun s => s.erase p₁) heq
          simpa [Finset.erase_insert hp_not₁, Finset.erase_insert hp_not₂] using this
        subst hT_eq; rfl
      · intro S hS
        have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
        have hS' := Finset.mem_filter.mp (Finset.mem_erase.mp hS).2
        have hSsub : S ⊆ primeIco z₀ z := Finset.mem_powerset.mp hS'.1
        let p := S.max' hSne
        let T := S.erase p
        have hpS : p ∈ S := Finset.max'_mem S hSne
        have hS_eq : insert p T = S := Finset.insert_erase hpS
        have hTp : ∀ q ∈ T, q < p := fun q hq =>
          lt_of_le_of_ne (Finset.le_max' S q (Finset.mem_erase.mp hq).2) (Finset.mem_erase.mp hq).1
        have hTsub : T ⊆ primeIco z₀ p := fun q hq => by
          have hq' := Finset.mem_filter.mp (hSsub (Finset.mem_erase.mp hq).2)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hq'.1).1, hTp q hq⟩, hq'.2⟩
        have hbr : ¬ inTypeII C (d * p) ∧ isBrunLeaf C (d * p) T :=
          (isBrunLeaf_insert_iff hd_not hTp).mp (hS_eq.symm ▸ hS'.2)
        refine ⟨⟨p, T⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hSsub hpS, hbr.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hbr.2⟩⟩, hS_eq⟩
      · intro ⟨p, T⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨_, hT⟩
        have hTp : ∀ q ∈ T, q < p := fun q hq =>
          (Finset.mem_Ico.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hq)).1).2
        have hp_not : p ∉ T := fun h => lt_irrefl p (hTp p h)
        rw [Finset.card_insert_of_notMem hp_not, Finset.prod_insert hp_not, ← mul_assoc]
    -- Identify the Type II exit leaves sum by splitting `S.card = 1` vs `S.card ≥ 2`
    have hexit_eq :
        ∑ S ∈ (primeIco z₀ z).powerset.filter (isExitLeaf C d),
          (-1 : ℝ) ^ S.card * siftSum w X (d * ∏ q ∈ S, q) (finsetMin S) =
        -(∑ p ∈ (primeIco z₀ z).filter (fun p => inTypeII C (d * p)), siftSum w X (d * p) p) -
          ∑ p ∈ (primeIco z₀ z).filter (fun p => ¬ inTypeII C (d * p)),
            ∑ T ∈ (primeIco z₀ p).powerset.filter (isExitLeaf C (d * p)),
              (-1 : ℝ) ^ T.card * siftSum w X (d * p * ∏ q ∈ T, q) (finsetMin T) := by
      rw [sum_split_pred ((primeIco z₀ z).powerset.filter (isExitLeaf C d)) (fun S => S.card = 1)]
      have hcard1 :
          ∑ S ∈ ((primeIco z₀ z).powerset.filter (isExitLeaf C d)).filter (fun S => S.card = 1),
            (-1 : ℝ) ^ S.card * siftSum w X (d * ∏ q ∈ S, q) (finsetMin S) =
          -(∑ p ∈ (primeIco z₀ z).filter (fun p => inTypeII C (d * p)), siftSum w X (d * p) p) := by
        rw [← Finset.sum_neg_distrib]
        refine (Finset.sum_bij (fun p _ => ({p} : Finset ℕ)) ?_ ?_ ?_ ?_).symm
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.singleton_subset_iff.mpr hp'.1), (isExitLeaf_singleton_iff hd_not).mpr hp'.2⟩,
            Finset.card_singleton p⟩
        · intro p₁ _ p₂ _ h; exact Finset.singleton_injective h
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSe, hc1⟩
          obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc1
          have hSe' := Finset.mem_filter.mp hSe
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hSe'.1),
            (isExitLeaf_singleton_iff hd_not).mp hSe'.2⟩, rfl⟩
        · intro p _
          simp [finsetMin_singleton]
      have hcard_gt1 :
          ∑ S ∈ ((primeIco z₀ z).powerset.filter (isExitLeaf C d)).filter (fun S => ¬ S.card = 1),
            (-1 : ℝ) ^ S.card * siftSum w X (d * ∏ q ∈ S, q) (finsetMin S) =
          -(∑ p ∈ (primeIco z₀ z).filter (fun p => ¬ inTypeII C (d * p)),
            ∑ T ∈ (primeIco z₀ p).powerset.filter (isExitLeaf C (d * p)),
              (-1 : ℝ) ^ T.card * siftSum w X (d * p * ∏ q ∈ T, q) (finsetMin T)) := by
        rw [← Finset.sum_neg_distrib]
        have hneg :
            ∑ p ∈ (primeIco z₀ z).filter (fun p => ¬ inTypeII C (d * p)),
              -(∑ T ∈ (primeIco z₀ p).powerset.filter (isExitLeaf C (d * p)),
                (-1 : ℝ) ^ T.card * siftSum w X (d * p * ∏ q ∈ T, q) (finsetMin T)) =
            ∑ x ∈ ((primeIco z₀ z).filter (fun p => ¬ inTypeII C (d * p))).sigma
              (fun p => (primeIco z₀ p).powerset.filter (isExitLeaf C (d * p))),
              (-1 : ℝ) ^ (x.2.card + 1) * siftSum w X (d * x.1 * ∏ q ∈ x.2, q) (finsetMin x.2) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T _ => by rw [pow_succ]; ring
        rw [hneg]
        refine (Finset.sum_bij (fun (x : Σ _ : ℕ, Finset ℕ) _ => insert x.1 x.2) ?_ ?_ ?_ ?_).symm
        · intro ⟨p, T⟩ hx
          rcases Finset.mem_sigma.mp hx with ⟨hp, hT⟩
          have hp' := Finset.mem_filter.mp hp
          have hT' := Finset.mem_filter.mp hT
          have hTsub : T ⊆ primeIco z₀ p := Finset.mem_powerset.mp hT'.1
          have hTp : ∀ q ∈ T, q < p := fun q hq =>
            (Finset.mem_Ico.mp (Finset.mem_filter.mp (hTsub hq)).1).2
          have hp_not : p ∉ T := fun h => lt_irrefl p (hTp p h)
          have hTne : T.Nonempty := hT'.2.1
          have hp_lt_z : p < z := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp'.1).1).2
          have hins_sub : insert p T ⊆ primeIco z₀ z := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hqT
            · exact hp'.1
            · have hq' := Finset.mem_filter.mp (hTsub hqT)
              have hq_ico := Finset.mem_Ico.mp hq'.1
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ico.1, hq_ico.2.trans hp_lt_z⟩, hq'.2⟩
          have hc_ne1 : (insert p T).card ≠ 1 := by
            rw [Finset.card_insert_of_notMem hp_not]
            have hpos := Finset.card_pos.mpr hTne
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub,
            (isExitLeaf_insert_nonempty_iff hd_not hTp hTne).mpr ⟨hp'.2, hT'.2⟩⟩, hc_ne1⟩
        · intro ⟨p₁, T₁⟩ hx₁ ⟨p₂, T₂⟩ hx₂ heq
          rcases Finset.mem_sigma.mp hx₁ with ⟨_, hT₁⟩
          rcases Finset.mem_sigma.mp hx₂ with ⟨_, hT₂⟩
          have hTp₁ : ∀ q ∈ T₁, q < p₁ := fun q hq =>
            (Finset.mem_Ico.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1) hq)).1).2
          have hTp₂ : ∀ q ∈ T₂, q < p₂ := fun q hq =>
            (Finset.mem_Ico.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1) hq)).1).2
          have hmax₁ : (insert p₁ T₁).max' (Finset.insert_nonempty p₁ T₁) = p₁ :=
            le_antisymm (Finset.max'_le _ _ _ fun q hq => by
              rcases Finset.mem_insert.mp hq with rfl | hqT; exact le_rfl; exact (hTp₁ q hqT).le)
              (Finset.le_max' _ _ (Finset.mem_insert_self p₁ T₁))
          have hmax₂ : (insert p₂ T₂).max' (Finset.insert_nonempty p₂ T₂) = p₂ :=
            le_antisymm (Finset.max'_le _ _ _ fun q hq => by
              rcases Finset.mem_insert.mp hq with rfl | hqT; exact le_rfl; exact (hTp₂ q hqT).le)
              (Finset.le_max' _ _ (Finset.mem_insert_self p₂ T₂))
          have hp_eq : p₁ = p₂ := by rw [← hmax₁, ← hmax₂]; congr 1
          subst hp_eq
          have hp_not₁ : p₁ ∉ T₁ := fun h => lt_irrefl p₁ (hTp₁ p₁ h)
          have hp_not₂ : p₁ ∉ T₂ := fun h => lt_irrefl p₁ (hTp₂ p₁ h)
          have hT_eq : T₁ = T₂ := by
            have := congrArg (fun s => s.erase p₁) heq
            simpa [Finset.erase_insert hp_not₁, Finset.erase_insert hp_not₂] using this
          subst hT_eq; rfl
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSe, hc_ne1⟩
          have hSe' := Finset.mem_filter.mp hSe
          have hSne : S.Nonempty := hSe'.2.1
          have hSsub : S ⊆ primeIco z₀ z := Finset.mem_powerset.mp hSe'.1
          let p := S.max' hSne
          let T := S.erase p
          have hpS : p ∈ S := Finset.max'_mem S hSne
          have hS_eq : insert p T = S := Finset.insert_erase hpS
          have hTne : T.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hTem
            have : S.card = 1 := by rw [← hS_eq, hTem]; simp
            exact hc_ne1 this
          have hTp : ∀ q ∈ T, q < p := fun q hq =>
            lt_of_le_of_ne (Finset.le_max' S q (Finset.mem_erase.mp hq).2) (Finset.mem_erase.mp hq).1
          have hTsub : T ⊆ primeIco z₀ p := fun q hq => by
            have hq' := Finset.mem_filter.mp (hSsub (Finset.mem_erase.mp hq).2)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hq'.1).1, hTp q hq⟩, hq'.2⟩
          have hex : ¬ inTypeII C (d * p) ∧ isExitLeaf C (d * p) T :=
            (isExitLeaf_insert_nonempty_iff hd_not hTp hTne).mp (hS_eq.symm ▸ hSe'.2)
          refine ⟨⟨p, T⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hSsub hpS, hex.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hex.2⟩⟩, hS_eq⟩
        · intro ⟨p, T⟩ hx
          rcases Finset.mem_sigma.mp hx with ⟨_, hT⟩
          have hT' := Finset.mem_filter.mp hT
          have hTp : ∀ q ∈ T, q < p := fun q hq =>
            (Finset.mem_Ico.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp hT'.1) hq)).1).2
          have hp_not : p ∉ T := fun h => lt_irrefl p (hTp p h)
          rw [Finset.card_insert_of_notMem hp_not, Finset.prod_insert hp_not, ← mul_assoc,
            finsetMin_insert_of_gt hTp hT'.2.1]
      linarith
    linarith

/-- Every Brun leaf starting from `d < C.z₅` with `S ⊆ primeIco z₀ C.z₁` satisfies
`d * ∏ S < C.z₅` whenever `C.z₅ * C.z₁ ≤ C.z₆`. -/
lemma isBrunLeaf_prod_lt_z5 {C : HarmanCutoffs} {z₀ d : ℕ} {S : Finset ℕ}
    (hz51 : C.z₅ * C.z₁ ≤ C.z₆) (hd5 : d < C.z₅)
    (hS : S ⊆ primeIco z₀ C.z₁) (hbr : isBrunLeaf C d S) :
    d * ∏ q ∈ S, q < C.z₅ := by
  induction S using Finset.strongInduction generalizing d with
  | H S ih =>
    by_cases hSne : S.Nonempty
    · let p := S.max' hSne
      let T := S.erase p
      have hpS : p ∈ S := Finset.max'_mem S hSne
      have hS_eq : insert p T = S := Finset.insert_erase hpS
      have hTp : ∀ q ∈ T, q < p := fun q hq =>
        lt_of_le_of_ne (Finset.le_max' S q (Finset.mem_erase.mp hq).2) (Finset.mem_erase.mp hq).1
      have hp_lt : p < C.z₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hS hpS)).1).2
      have hbr' : ¬ inTypeII C (d * p) ∧ isBrunLeaf C (d * p) T :=
        (isBrunLeaf_insert_iff hbr.1 hTp).mp (hS_eq.symm ▸ hbr)
      have hdp_lt6 : d * p < C.z₆ :=
        lt_of_lt_of_le (Nat.mul_lt_mul'' hd5 hp_lt) hz51
      have hdp_lt5 : d * p < C.z₅ := by
        by_contra hge
        exact hbr'.1 (Or.inr ⟨not_lt.mp hge, hdp_lt6⟩)
      have hTss : T ⊂ S := Finset.erase_ssubset hpS
      have hTsub : T ⊆ primeIco z₀ C.z₁ := (Finset.erase_subset p S).trans hS
      have hrec := ih T hTss hdp_lt5 hTsub hbr'.2
      have hp_not : p ∉ T := Finset.notMem_erase p S
      rw [← hS_eq, Finset.prod_insert hp_not, ← mul_assoc]
      exact hrec
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.prod_empty, mul_one]
      exact hd5

/-- If a prime `q` divides a finite product `∏ r ∈ S, r`, then `q` divides some `r ∈ S`. -/
private lemma prime_dvd_finset_prod_id {q : ℕ} (hq : q.Prime) (S : Finset ℕ)
    (hdvd : q ∣ ∏ r ∈ S, r) : ∃ r ∈ S, q ∣ r := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by have := hq.two_le; omega)
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · obtain ⟨r, hrs, hqr⟩ := ih hqs
      exact ⟨r, Finset.mem_insert_of_mem hrs, hqr⟩

/-- Prime factors `< z₁` of `d * ∏ S` (with `d` `z₁`-rough and `S ⊆ primeIco z₀ z₁`) recover `S`. -/
lemma primeFactors_filter_lt_mul_prod {z₀ z₁ d : ℕ} {S : Finset ℕ}
    (hd1 : 1 ≤ d) (hdr : isRough z₁ d) (hS : S ⊆ primeIco z₀ z₁) :
    (d * ∏ q ∈ S, q).primeFactors.filter (fun q => q < z₁) = S := by
  have hprod_pos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hS hq)).2.pos
  have hmul_ne : d * ∏ q ∈ S, q ≠ 0 := (Nat.mul_pos hd1 hprod_pos).ne'
  ext q
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hq_prime, hq_dvd, _⟩, hq_lt⟩
    rcases hq_prime.dvd_mul.mp hq_dvd with hqd | hqS
    · exact absurd (hdr q hq_prime hqd) (not_le.mpr hq_lt)
    · obtain ⟨p, hpS, hqp⟩ := prime_dvd_finset_prod_id hq_prime S hqS
      have hp_prime : p.Prime := (Finset.mem_filter.mp (hS hpS)).2
      rwa [(Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp]
  · intro hqS
    have hq' := Finset.mem_filter.mp (hS hqS)
    exact ⟨⟨hq'.2, dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqS) d, hmul_ne⟩,
      (Finset.mem_Ico.mp hq'.1).2⟩

/-- Global injectivity of `(d, S) ↦ d * ∏ S` when `d` is `z₁`-rough (`1 ≤ d`) and `S ⊆ primeIco z₀ z₁`. -/
lemma mul_prod_inj_of_isRough {z₀ z₁ d₁ d₂ : ℕ} {S₁ S₂ : Finset ℕ}
    (hd₁ : 1 ≤ d₁) (hdr₁ : isRough z₁ d₁) (hS₁ : S₁ ⊆ primeIco z₀ z₁)
    (hd₂ : 1 ≤ d₂) (hdr₂ : isRough z₁ d₂) (hS₂ : S₂ ⊆ primeIco z₀ z₁)
    (heq : d₁ * ∏ q ∈ S₁, q = d₂ * ∏ q ∈ S₂, q) :
    d₁ = d₂ ∧ S₁ = S₂ := by
  have hSeq : S₁ = S₂ := by
    rw [← primeFactors_filter_lt_mul_prod hd₁ hdr₁ hS₁,
      ← primeFactors_filter_lt_mul_prod hd₂ hdr₂ hS₂, heq]
  subst hSeq
  have hprod_pos : 0 < ∏ q ∈ S₁, q := Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hS₁ hq)).2.pos
  exact ⟨Nat.eq_of_mul_eq_mul_right hprod_pos heq, rfl⟩

/-- For nonempty `S ⊆ primeIco z₀ z₁` and `z₁`-rough `d ≥ 1`, `(d * ∏ S).minFac = finsetMin S`. -/
lemma minFac_mul_prod_eq_finsetMin {z₀ z₁ d : ℕ} {S : Finset ℕ}
    (hd1 : 1 ≤ d) (hdr : isRough z₁ d) (hS : S ⊆ primeIco z₀ z₁) (hSne : S.Nonempty) :
    (d * ∏ q ∈ S, q).minFac = finsetMin S := by
  rw [finsetMin_eq_min' hSne]
  let p := S.min' hSne
  have hpS : p ∈ S := Finset.min'_mem S hSne
  have hp' := Finset.mem_filter.mp (hS hpS)
  have hp_prime : p.Prime := hp'.2
  have hp_lt : p < z₁ := (Finset.mem_Ico.mp hp'.1).2
  have hprod_eq : ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S id hpS).symm
  have hrest_pos : 1 ≤ d * ∏ q ∈ S.erase p, q :=
    Nat.mul_pos hd1 (Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hS (Finset.mem_erase.mp hq).2)).2.pos)
  have hrest_rough : isRough p (d * ∏ q ∈ S.erase p, q) := by
    refine isRough_mul (isRough_of_le hp_lt.le hdr) ?_
    intro q hq hqdvd
    obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod_id hq (S.erase p) hqdvd
    have hrS : r ∈ S := (Finset.mem_erase.mp hr).2
    have hr_prime : r.Prime := (Finset.mem_filter.mp (hS hrS)).2
    have hqr_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr_prime).mp hqr
    rw [hqr_eq]
    exact Finset.min'_le S r hrS
  have hrew : d * ∏ q ∈ S, q = p * (d * ∏ q ∈ S.erase p, q) := by rw [hprod_eq]; ring
  rw [hrew]
  exact minFac_mul_of_isRough hp_prime hrest_pos hrest_rough

end BuchstabTree

section RoughReciprocalAndCount

/-- Any `z`-rough integer `1 ≤ n < 10^k` with `z ≥ (10^k)^(1/2500)` has at most `2500` prime
factors counted with multiplicity. -/
lemma primeFactorsList_length_le_2500 {k z n : ℕ} (hn1 : 1 ≤ n) (hn_lt : n < 10 ^ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ)) (hr : isRough z n) :
    n.primeFactorsList.length ≤ 2500 := by
  by_contra hgt
  push Not at hgt
  have hprod_eq : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
  have hge_pow : z ^ n.primeFactorsList.length ≤ n := by
    conv_rhs => rw [← hprod_eq]
    have hge : ∀ p ∈ n.primeFactorsList, z ≤ p := fun p hp =>
      hr p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    have haux : ∀ l : List ℕ, (∀ p ∈ l, z ≤ p) → z ^ l.length ≤ l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hmem
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hmem a (by simp)) (ih fun p hp => hmem p (by simp [hp]))
    exact haux n.primeFactorsList hge
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by
    have hX1 : (1 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
    exact (Real.one_le_rpow hX1 (by norm_num)).trans hz
  have hpow2500 : ((10 ^ k : ℕ) : ℝ) ≤ (z : ℝ) ^ (2500 : ℕ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hz 2500
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have hexp : ((1 : ℝ) / 2500) * ((2500 : ℕ) : ℝ) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at h1
  have hpow_ge : (z : ℝ) ^ (2500 : ℕ) ≤ (z : ℝ) ^ n.primeFactorsList.length :=
    pow_le_pow_right₀ hz1 (by omega)
  have hgeR : (z : ℝ) ^ n.primeFactorsList.length ≤ (n : ℝ) := by exact_mod_cast hge_pow
  have hltR : (n : ℝ) < ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast hn_lt
  linarith

lemma primeFactors_card_le_2500 {k z n : ℕ} (hn1 : 1 ≤ n) (hn_lt : n < 10 ^ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ)) (hr : isRough z n) :
    n.primeFactors.card ≤ 2500 := by
  have hsub : n.primeFactors = n.primeFactorsList.toFinset := rfl
  rw [hsub]
  exact (List.toFinset_card_le _).trans (primeFactorsList_length_le_2500 hn1 hn_lt hz hr)

lemma factorization_le_2500 {k z n p : ℕ} (hn1 : 1 ≤ n) (hn_lt : n < 10 ^ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ)) (hr : isRough z n) :
    n.factorization p ≤ 2500 := by
  by_cases h0 : n.factorization p = 0
  · omega
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h0)
    have hp_dvd : p ∣ n := (hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
    have hzp : z ≤ p := hr p hp hp_dvd
    have hpow_le : z ^ n.factorization p ≤ n :=
      (Nat.pow_le_pow_left hzp _).trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p))
    by_contra hgt
    push Not at hgt
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by
      have hX1 : (1 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
      exact (Real.one_le_rpow hX1 (by norm_num)).trans hz
    have hpow2500 : ((10 ^ k : ℕ) : ℝ) ≤ (z : ℝ) ^ (2500 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hz 2500
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      have hexp : ((1 : ℝ) / 2500) * ((2500 : ℕ) : ℝ) = 1 := by norm_num
      rwa [hexp, Real.rpow_one] at h1
    have hpow_ge : (z : ℝ) ^ (2500 : ℕ) ≤ (z : ℝ) ^ n.factorization p :=
      pow_le_pow_right₀ hz1 (by omega)
    have hgeR : (z : ℝ) ^ n.factorization p ≤ (n : ℝ) := by exact_mod_cast hpow_le
    have hltR : (n : ℝ) < ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast hn_lt
    linarith

/-- Geometric series bound for prime `p ≥ 2`: `∑_{e ≤ E} (1 / p)^e ≤ exp (2 / p)`. -/
lemma sum_geom_inv_prime_le_exp {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), (1 : ℝ) / ((p ^ e : ℕ) : ℝ) ≤ Real.exp (2 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hr_lt1 : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
  have hr_ne1 : (1 : ℝ) / (p : ℝ) ≠ 1 := hr_lt1.ne
  have hrew : ∑ e ∈ Finset.range (E + 1), (1 : ℝ) / ((p ^ e : ℕ) : ℝ) =
      ∑ e ∈ Finset.range (E + 1), ((1 : ℝ) / (p : ℝ)) ^ e := by
    refine Finset.sum_congr rfl fun e _ => by rw [Nat.cast_pow, one_div_pow]
  rw [hrew, geom_sum_eq hr_ne1]
  have h1sub_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
  have hnum_le : 1 - ((1 : ℝ) / (p : ℝ)) ^ (E + 1) ≤ 1 := by
    have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (E + 1) := by positivity
    linarith
  have hge : (((1 : ℝ) / (p : ℝ)) ^ (E + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
      (1 - ((1 : ℝ) / (p : ℝ)) ^ (E + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [hge]
  have hdiv_le : (1 - ((1 : ℝ) / (p : ℝ)) ^ (E + 1)) / (1 - (1 : ℝ) / (p : ℝ)) ≤
      1 / (1 - (1 : ℝ) / (p : ℝ)) := div_le_div_of_nonneg_right hnum_le h1sub_pos.le
  have hinv_le : 1 / (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 + 2 / (p : ℝ) := by
    rw [div_le_iff₀ h1sub_pos]
    have hident : (1 + 2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) = 1 + ((p : ℝ) - 2) / (p : ℝ) ^ 2 := by
      field_simp [hp_pos.ne']; ring
    rw [hident]
    have hnn : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
    linarith
  exact (hdiv_le.trans hinv_le).trans (by linarith [Real.add_one_le_exp (2 / (p : ℝ))])

/-- Reciprocal sum over any finite set `S` of positive integers supported on primes in `Q` with
exponents `≤ E` is bounded by `exp (2 * ∑_{p ∈ Q} 1 / p)`. -/
lemma sum_inv_smooth_le_exp (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (E : ℕ) :
    ∀ S : Finset ℕ,
      (∀ m ∈ S, 1 ≤ m ∧ (∀ p ∈ m.primeFactors, p ∈ Q) ∧ (∀ p ∈ Q, m.factorization p ≤ E)) →
      ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ Real.exp (2 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) := by
  induction Q using Finset.induction_on with
  | empty =>
    intro S hS
    have hsub : S ⊆ {1} := by
      intro m hm
      rw [Finset.mem_singleton]
      have ⟨hm1, hpf, _⟩ := hS m hm
      by_contra hne
      have hp := Nat.minFac_prime hne
      have hmem := hpf m.minFac (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩)
      exact Finset.notMem_empty _ hmem
    calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = Real.exp (2 * ∑ p ∈ (∅ : Finset ℕ), (1 : ℝ) / (p : ℝ)) := by simp
  | @insert p Q hpQ ih =>
    intro S hS
    have hp_prime : p.Prime := hQ p (Finset.mem_insert_self p Q)
    have hQ' : ∀ q ∈ Q, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hmaps : ∀ m ∈ S, m.factorization p ∈ Finset.range (E + 1) := fun m hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((hS m hm).2.2 p (Finset.mem_insert_self p Q)))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hper : ∀ e ∈ Finset.range (E + 1),
        ∑ m ∈ S.filter (fun m => m.factorization p = e), (1 : ℝ) / (m : ℝ) ≤
          ((1 : ℝ) / ((p ^ e : ℕ) : ℝ)) * Real.exp (2 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by
      intro e _
      set Se := S.filter (fun m => m.factorization p = e)
      set Te := Se.image (fun m => m / p ^ e)
      have hdvd_pe : ∀ m ∈ Se, p ^ e ∣ m := fun m hm => by
        have hm' := Finset.mem_filter.mp hm
        rw [← hm'.2]
        exact Nat.ordProj_dvd m p
      have hinj : Set.InjOn (fun m => m / p ^ e) (Se : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (hdvd_pe m₁ hm₁)
        have h2 := Nat.mul_div_cancel' (hdvd_pe m₂ hm₂)
        rw [← h1, ← h2, heq]
      have hTe_eq : ∑ m ∈ Se, (1 : ℝ) / (m : ℝ) =
          ((1 : ℝ) / ((p ^ e : ℕ) : ℝ)) * ∑ n ∈ Te, (1 : ℝ) / (n : ℝ) := by
        rw [Finset.mul_sum]
        dsimp only [Te]
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmul : p ^ e * (m / p ^ e) = m := Nat.mul_div_cancel' (hdvd_pe m hm)
        have hmulR : ((p ^ e : ℕ) : ℝ) * ((m / p ^ e : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hmul
        rw [← hmulR]; ring
      rw [hTe_eq]
      refine mul_le_mul_of_nonneg_left (ih hQ' Te ?_) (by positivity)
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨m, hmSe, rfl⟩
      have hmS : m ∈ S := (Finset.mem_filter.mp hmSe).1
      have hfe : m.factorization p = e := (Finset.mem_filter.mp hmSe).2
      have hm1 : 1 ≤ m := (hS m hmS).1
      have hpe_pos : 0 < p ^ e := pow_pos hp_prime.pos e
      have hmul : p ^ e * (m / p ^ e) = m := Nat.mul_div_cancel' (hdvd_pe m hmSe)
      have hn1 : 1 ≤ m / p ^ e := by
        rcases Nat.eq_zero_or_pos (m / p ^ e) with h0 | hpos
        · rw [h0, mul_zero] at hmul; omega
        · exact hpos
      have hfac_add : ∀ q, m.factorization q = (p ^ e).factorization q + (m / p ^ e).factorization q := by
        intro q
        have := Nat.factorization_mul hpe_pos.ne' (by omega : m / p ^ e ≠ 0)
        rw [hmul] at this
        exact congrArg (fun f => f q) this
      refine ⟨hn1, ?_, ?_⟩
      · intro q hq
        have hq' := Nat.mem_primeFactors.mp hq
        have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hq'.1, dvd_trans hq'.2.1 (Nat.div_dvd_of_dvd (hdvd_pe m hmSe)), by omega⟩
        rcases Finset.mem_insert.mp ((hS m hmS).2.1 q hqm) with rfl | hqQ
        · exfalso
          have h1 := hfac_add q
          rw [hfe, Nat.Prime.factorization_pow hp_prime, Finsupp.single_eq_same] at h1
          have hpos : 1 ≤ (m / q ^ e).factorization q :=
            (hq'.1.dvd_iff_one_le_factorization (by omega)).mp hq'.2.1
          omega
        · exact hqQ
      · intro q hqQ
        have h1 := hfac_add q
        have hle := (hS m hmS).2.2 q (Finset.mem_insert_of_mem hqQ)
        omega
    calc ∑ e ∈ Finset.range (E + 1), ∑ m ∈ S.filter (fun m => m.factorization p = e), (1 : ℝ) / (m : ℝ)
        ≤ ∑ e ∈ Finset.range (E + 1),
            ((1 : ℝ) / ((p ^ e : ℕ) : ℝ)) * Real.exp (2 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) :=
          Finset.sum_le_sum hper
      _ = (∑ e ∈ Finset.range (E + 1), (1 : ℝ) / ((p ^ e : ℕ) : ℝ)) *
            Real.exp (2 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp (2 / (p : ℝ)) * Real.exp (2 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_geom_inv_prime_le_exp hp_prime E) (Real.exp_pos _).le
      _ = Real.exp (2 * ∑ q ∈ insert p Q, (1 : ℝ) / (q : ℝ)) := by
          rw [← Real.exp_add, Finset.sum_insert hpQ]; congr 1; ring

/-- Rough reciprocal sum bound: for `k` large, `∑_{1 ≤ m < 10^k, isRough z₀ m} 1 / m ≤ 4 * 10^9`. -/
lemma sum_inv_rough_z0_le {k z₀ z₁ : ℕ}
    (hz₀_lo : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z₀ : ℝ))
    (hz₀_lt_z₁ : z₀ ≤ z₁) (hz₁_le_X : z₁ ≤ 10 ^ k)
    (hsum1 : ∑ p ∈ primeIco z₀ z₁, (1 : ℝ) / (p : ℝ) ≤ 6)
    (hsum2 : ∑ p ∈ primeIco z₁ (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 4) :
    ∑ m ∈ (Finset.Ico 1 (10 ^ k)).filter (isRough z₀), (1 : ℝ) / (m : ℝ) ≤ 4 * (10 : ℝ) ^ 9 := by
  have hQ : ∀ p ∈ primeIco z₀ (10 ^ k), p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have h1 := sum_inv_smooth_le_exp (primeIco z₀ (10 ^ k)) hQ 2500
    ((Finset.Ico 1 (10 ^ k)).filter (isRough z₀)) (fun m hm => by
      rcases Finset.mem_filter.mp hm with ⟨hmIco, hmr⟩
      rcases Finset.mem_Ico.mp hmIco with ⟨hm1, hmX⟩
      refine ⟨hm1, fun p hp => ?_, fun p _ => factorization_le_2500 hm1 hmX hz₀_lo hmr⟩
      have hp' := Nat.mem_primeFactors.mp hp
      have hp_ge : z₀ ≤ p := hmr p hp'.1 hp'.2.1
      have hp_lt : p < 10 ^ k := (Nat.le_of_dvd (by omega) hp'.2.1).trans_lt hmX
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ge, hp_lt⟩, hp'.1⟩)
  have hpart : primeIco z₀ (10 ^ k) = primeIco z₀ z₁ ∪ primeIco z₁ (10 ^ k) := by
    ext p
    simp only [primeIco, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      by_cases h : p < z₁
      · exact Or.inl ⟨⟨hlo, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hhi⟩, hp⟩
    · rintro (⟨⟨hlo, hhi⟩, hp⟩ | ⟨⟨hlo, hhi⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint (primeIco z₀ z₁) (primeIco z₁ (10 ^ k)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have h1' := Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1
    have h2' := Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1
    omega
  have hsum_le : ∑ p ∈ primeIco z₀ (10 ^ k), (1 : ℝ) / (p : ℝ) ≤ 10 := by
    rw [hpart, Finset.sum_union hdisj]; linarith
  have hexp20 : Real.exp 20 ≤ 4 * (10 : ℝ) ^ 9 := by
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h20 : Real.exp 20 = (Real.exp 1) ^ (20 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    rw [h20]
    calc (Real.exp 1) ^ (20 : ℕ) ≤ (3 : ℝ) ^ (20 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 20
      _ ≤ 4 * (10 : ℝ) ^ 9 := by norm_num
  exact h1.trans ((Real.exp_le_exp.mpr (by linarith)).trans hexp20)

end RoughReciprocalAndCount

section ExitLeavesClosure

set_option maxHeartbeats 400000 in
/-- Bucketed off-diagonal and two-case diagonal closure for any finite set `U_exit` of Type II
exit leaves `u ∈ [C.z₂, C.z₃) ∪ [C.z₅, C.z₆)` with `u.minFac ∈ primeIco z₀ C.z₁`, bounded
weights `|α u| ≤ 1`, and bounded reciprocal sum `∑ u ∈ U_exit, 1 / u ≤ C_U`. -/
theorem eventually_typeI_exit_leaves_le {a₀ : ℕ} (ha₀ : a₀ < 10)
    {ε C_U : ℝ} (hε : 0 < ε) (hCU : 1 ≤ C_U) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ (hX : 2 ^ 40 ≤ 10 ^ k),
      let C := maynardDecimalCutoffs (10 ^ k) hX
      let z₀ : ℕ := ⌊((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2000)⌋₊
      ∀ (U_exit : Finset ℕ) (α : ℕ → ℝ),
        (∀ u ∈ U_exit, inTypeII C u ∧ isRough z₀ u ∧ u.minFac ∈ primeIco z₀ C.z₁ ∧ |α u| ≤ 1) →
        (∑ u ∈ U_exit, (1 : ℝ) / (u : ℝ)) ≤ C_U →
        |∑ u ∈ U_exit, α u * siftSum (decimalHarmanWeight a₀ k) (10 ^ k) u u.minFac| ≤
          ε * ((9 : ℝ) ^ k / (k : ℝ)) := by
  -- Choose fixed geometric bucket count `M` large enough that both diagonal Brun errors ≤ ε / 8
  set M : ℕ := max 1000000 (Nat.ceil ((10 : ℝ) ^ 29 * C_U / ε) + 1)
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hM_big : (1000000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1000000 _
  have hM_eps : (10 : ℝ) ^ 29 * C_U / ε ≤ (M : ℝ) := by
    have h1 : (Nat.ceil ((10 : ℝ) ^ 29 * C_U / ε) : ℝ) ≤ (M : ℝ) := by
      have hnat : Nat.ceil ((10 : ℝ) ^ 29 * C_U / ε) ≤ M :=
        le_trans (Nat.le_succ _) (le_max_right 1000000 _)
      exact_mod_cast hnat
    exact (Nat.le_ceil _).trans h1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  obtain ⟨K_cut, _, hK_cut⟩ := maynardDecimalCutoffs_eventually_bounds
  obtain ⟨K_pi, _, hK_pi⟩ := eventually_primeIco_inv_bounds
  obtain ⟨K_sm, _, hK_sm⟩ := harmanWeight_small_d_sum_le ha₀ (ε := ε / 4) (C_w := 1) (by positivity) (by norm_num)
  obtain ⟨K_eng, _, hK_eng⟩ := typeII_uncoupled_siftSet_le ha₀
    (ε := ε / (8 * (M : ℝ))) (C_w := 1) (C_mult := 1) (C_UV := C_U)
    (by positivity) le_rfl le_rfl hCU
  obtain ⟨K_br, _, hK_br⟩ := diag_indexed_brun_le ha₀
  obtain ⟨K_gap, hK_gap⟩ := eventually_poly_le_pow10_rpow (2 : ℝ) 0 (show (0 : ℝ) < 1 / (M : ℝ) by positivity)
  obtain ⟨K_z0, hK_z0⟩ := eventually_poly_le_pow10_rpow (4 : ℝ) 0 (show (0 : ℝ) < 1 / 2000 - 1 / 2500 - 1 / (M : ℝ) by
    have : (1 : ℝ) / (M : ℝ) ≤ 1 / 1000000 := one_div_le_one_div_of_le (by norm_num) hM_big
    linarith)
  obtain ⟨K_dm, hK_dm⟩ := eventually_poly_le_pow10_rpow (2 : ℝ) 0 (show (0 : ℝ) < 6445 / 10000 - 5 / 10 by norm_num)
  set K_tail : ℕ := max (Nat.ceil ((10 : ℝ) ^ 18 * (M : ℝ) * C_U / ε) + 1) (max (10 ^ 15 * M) 500000)
  refine ⟨max (max (max K_cut K_pi) (max K_sm K_eng)) (max (max K_br K_gap) (max (max K_z0 K_dm) K_tail)),
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun k hk hX => ?_⟩
  intro C z₀ U_exit α hU hU_inv
  have hk_cut : K_cut ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pi : K_pi ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_sm : K_sm ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_eng : K_eng ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_br : K_br ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_gap : K_gap ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_z0 : K_z0 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hk_dm : K_dm ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hk_tail : K_tail ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hk500 : 500000 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk_tail
  have hk_M : (10 : ℝ) ^ 15 * (M : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_tail
  have hk_big : (10 : ℝ) ^ 18 * (M : ℝ) * C_U / ε ≤ (k : ℝ) := by
    have h1 : (Nat.ceil ((10 : ℝ) ^ 18 * (M : ℝ) * C_U / ε) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hk_tail)
    exact (Nat.le_ceil _).trans h1
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX1N : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hcut := hK_cut k hk_cut hX
  have hz₀_lo : X ^ ((1 : ℝ) / 2500) ≤ (z₀ : ℝ) := hcut.1
  have hz₀_lt_z1 : z₀ < C.z₁ := hcut.2.2.1
  have hz1_hi : (C.z₁ : ℝ) ≤ X ^ ((648 : ℝ) / 10000) := hcut.2.2.2.2.2.1
  have hz2_lo : X ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ) := hcut.2.2.2.2.2.2.1
  have hz3_hi : (C.z₃ : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) := hcut.2.2.2.2.2.2.2.2.2.1
  have hz5_lo : X ^ ((57505 : ℝ) / 100000) ≤ (C.z₅ : ℝ) := hcut.2.2.2.2.2.2.2.2.2.2.1
  have hz6_hi : (C.z₆ : ℝ) ≤ X ^ ((63991 : ℝ) / 100000) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpi := hK_pi k hk_pi
  have hpi_gen := hpi.1
  have hgap : (2 : ℝ) ≤ X ^ ((1 : ℝ) / (M : ℝ)) := by
    have h := hK_gap k hk_gap; rwa [pow_zero, mul_one] at h
  have hdm_gap : (2 : ℝ) ≤ X ^ ((6445 : ℝ) / 10000 - 5 / 10) := by
    have h := hK_dm k hk_dm; rwa [pow_zero, mul_one] at h
  have hz0_gap : (4 : ℝ) ≤ X ^ ((1 : ℝ) / 2000 - 1 / 2500 - 1 / (M : ℝ)) := by
    have h := hK_z0 k hk_z0; rwa [pow_zero, mul_one] at h
  -- Bucket partition of `U_exit` by `u.minFac ∈ primeBucket (10^k) M j`
  let U_b : ℕ → Finset ℕ := fun j => U_exit.filter (fun u => u.minFac ∈ primeBucket (10 ^ k) M j)
  have hU_minFac_lt : ∀ u ∈ U_exit, 1 ≤ u.minFac ∧ u.minFac < 10 ^ k := fun u hu => by
    have hm := Finset.mem_filter.mp (hU u hu).2.2.1
    exact ⟨hm.2.one_le, lt_of_lt_of_le (Finset.mem_Ico.mp hm.1).2
      (le_trans C.h12 (le_trans C.h23 (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 C.h6X)))))⟩
  have hU_lt_X : ∀ u ∈ U_exit, 1 ≤ u ∧ u < 10 ^ k := fun u hu => by
    have hz1_ge : 2 ≤ C.z₁ := C.hz₁
    have h12 := C.h12; have h23 := C.h23; have h34 := C.h34; have h45 := C.h45
    have h56 := C.h56; have h6X : C.z₆ ≤ 10 ^ k := C.h6X
    rcases (hU u hu).1 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> exact ⟨by omega, by omega⟩
  -- Key bucket lower bound: whenever `U_b j` is nonempty, `L_j ≥ X^{1/2500}` and `z₀ ≤ L_{j+1}`
  have hLj_lo : ∀ j ∈ Finset.range M, (U_b j).Nonempty →
      X ^ ((1 : ℝ) / 2500) ≤ (bucketEdge (10 ^ k) M j : ℝ) ∧ z₀ ≤ bucketEdge (10 ^ k) M (j + 1) := by
    intro j _ ⟨u, hu⟩
    have huU := (Finset.mem_filter.mp hu).1
    have hpb := mem_primeBucket.mp (Finset.mem_filter.mp hu).2
    have hge_z0 : z₀ ≤ u.minFac := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hU u huU).2.2.1).1).1
    refine ⟨?_, hge_z0.trans hpb.2.1.le⟩
    have hz0_real : X ^ ((1 : ℝ) / 2000) - 1 < (z₀ : ℝ) := by
      have h := Nat.lt_floor_add_one (X ^ ((1 : ℝ) / 2000)); dsimp [z₀]; linarith
    have hhi_real : (u.minFac : ℝ) < X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) :=
      (by exact_mod_cast hpb.2.1 : (u.minFac : ℝ) < (bucketEdge (10 ^ k) M (j + 1) : ℝ)).trans_le
        (Nat.floor_le (by positivity))
    have hsplit : X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) = X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
      rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
    have hX2000_ge : 4 * (X ^ ((1 : ℝ) / 2500) * X ^ ((1 : ℝ) / (M : ℝ))) ≤ X ^ ((1 : ℝ) / 2000) := by
      have hm := mul_le_mul_of_nonneg_right hz0_gap (show 0 ≤ X ^ ((1 : ℝ) / 2500) * X ^ ((1 : ℝ) / (M : ℝ)) by positivity)
      calc 4 * (X ^ ((1 : ℝ) / 2500) * X ^ ((1 : ℝ) / (M : ℝ)))
          ≤ X ^ ((1 : ℝ) / 2000 - 1 / 2500 - 1 / (M : ℝ)) * (X ^ ((1 : ℝ) / 2500) * X ^ ((1 : ℝ) / (M : ℝ))) := hm
        _ = X ^ ((1 : ℝ) / 2000) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
    have hX1M : 1 ≤ X ^ ((1 : ℝ) / (M : ℝ)) := Real.one_le_rpow hX1 (by positivity)
    have hX2500 : 1 ≤ X ^ ((1 : ℝ) / 2500) := Real.one_le_rpow hX1 (by norm_num)
    have hprod1 : 1 ≤ X ^ ((1 : ℝ) / 2500) * X ^ ((1 : ℝ) / (M : ℝ)) := by nlinarith
    have hz0_ge : 2 * (X ^ ((1 : ℝ) / 2500) * X ^ ((1 : ℝ) / (M : ℝ))) ≤ (z₀ : ℝ) := by linarith
    have hXj_ge : 2 * X ^ ((1 : ℝ) / 2500) ≤ X ^ ((j : ℝ) / (M : ℝ)) := by
      have h1 : 2 * X ^ ((1 : ℝ) / 2500) * X ^ ((1 : ℝ) / (M : ℝ)) ≤
          X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
        have hzm : (z₀ : ℝ) ≤ (u.minFac : ℝ) := by exact_mod_cast hge_z0
        rw [← hsplit]; linarith
      exact le_of_mul_le_mul_right h1 (by positivity)
    have hfl := Nat.lt_floor_add_one (X ^ ((j : ℝ) / (M : ℝ)))
    change X ^ ((1 : ℝ) / 2500) ≤ (⌊X ^ ((j : ℝ) / (M : ℝ))⌋₊ : ℝ)
    linarith
  -- Rewrite the sum over `U_exit` as a sum over `j ∈ range M` and split each bucket at `L_{j+1}`
  have hpart : ∑ u ∈ U_exit, α u * siftSum (decimalHarmanWeight a₀ k) (10 ^ k) u u.minFac =
      ∑ j ∈ Finset.range M, ∑ u ∈ U_b j, α u * siftSum (decimalHarmanWeight a₀ k) (10 ^ k) u u.minFac := by
    have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) U_b := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun, U_b]
      rw [Finset.disjoint_left]; intro u h1 h2
      have hb1 := mem_primeBucket.mp (Finset.mem_filter.mp h1).2
      have hb2 := mem_primeBucket.mp (Finset.mem_filter.mp h2).2
      exact hne (bucketEdge_idx_unique hX1N hM1 ⟨hb1.1, hb1.2.1⟩ ⟨hb2.1, hb2.2.1⟩)
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, U_b, Finset.mem_filter]
    constructor
    · intro hu
      obtain ⟨j₀, hj₀, hlo, hhi⟩ := exists_unique_bucketEdge hX1N hM1 (hU_minFac_lt u hu).1 (hU_minFac_lt u hu).2
      exact ⟨j₀, hj₀, hu, mem_primeBucket.mpr ⟨hlo, hhi, (Finset.mem_filter.mp (hU u hu).2.2.1).2⟩⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  have hsplit : ∑ j ∈ Finset.range M, ∑ u ∈ U_b j, α u * siftSum (decimalHarmanWeight a₀ k) (10 ^ k) u u.minFac =
      (∑ u ∈ U_exit, α u * decimalHarmanWeight a₀ k u) +
      (∑ j ∈ Finset.range M, ∑ u ∈ U_b j, α u *
        ∑ n ∈ (siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1, decimalHarmanWeight a₀ k (u * n)) +
      (∑ j ∈ Finset.range M, ∑ u ∈ U_b j, α u *
        ∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          decimalHarmanWeight a₀ k (u * n)) := by
    have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) U_b := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun, U_b]
      rw [Finset.disjoint_left]; intro u h1 h2
      have hb1 := mem_primeBucket.mp (Finset.mem_filter.mp h1).2
      have hb2 := mem_primeBucket.mp (Finset.mem_filter.mp h2).2
      exact hne (bucketEdge_idx_unique hX1N hM1 ⟨hb1.1, hb1.2.1⟩ ⟨hb2.1, hb2.2.1⟩)
    have hbiU : (Finset.range M).biUnion U_b = U_exit := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_range, U_b, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hu, _⟩; exact hu
      · intro hu
        obtain ⟨j₀, hj₀, hlo, hhi⟩ := exists_unique_bucketEdge hX1N hM1 (hU_minFac_lt u hu).1 (hU_minFac_lt u hu).2
        exact ⟨j₀, hj₀, hu, mem_primeBucket.mpr ⟨hlo, hhi, (Finset.mem_filter.mp (hU u hu).2.2.1).2⟩⟩
    rw [← hbiU, Finset.sum_biUnion hdisj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huU := (Finset.mem_filter.mp hu).1
    have hpb := mem_primeBucket.mp (Finset.mem_filter.mp hu).2
    have hsp := siftSum_split_cutoff (decimalHarmanWeight a₀ k) (hU_lt_X u huU).1 hpb.2.1.le (X := 10 ^ k)
    simp only [hU_lt_X u huU, ↓reduceIte] at hsp
    rw [hsp]; ring
  -- Part A: `n = 1` terms
  have hpow_sm : X ^ ((9 : ℝ) / 10) < ((10 ^ (k - k / 30000) : ℕ) : ℝ) := by
    have hexp : (9 : ℝ) / 10 * (k : ℝ) < ((k - k / 30000 : ℕ) : ℝ) := by
      have hk_div : k / 30000 ≤ k := Nat.div_le_self k 30000
      have h1R : 30000 * ((k / 30000 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 30000
      have hsub : ((k - k / 30000 : ℕ) : ℝ) = (k : ℝ) - ((k / 30000 : ℕ) : ℝ) := Nat.cast_sub hk_div
      have hk500R : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk500
      linarith
    dsimp [X]; rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm ((k : ℝ))]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have hpartA : |∑ u ∈ U_exit, α u * decimalHarmanWeight a₀ k u| ≤ (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    refine hK_sm k hk_sm U_exit α fun u hu => ⟨?_, (hU u hu).2.2.2⟩
    have hu_lt6 : u < C.z₆ := by
      have h36 : C.z₃ ≤ C.z₆ := le_trans C.h34 (le_trans C.h45 C.h56)
      rcases (hU u hu).1 with ⟨_, h3⟩ | ⟨_, h6⟩ <;> omega
    have huR : (u : ℝ) < X ^ ((9 : ℝ) / 10) :=
      (by exact_mod_cast hu_lt6 : (u : ℝ) < (C.z₆ : ℝ)).trans_le
        (hz6_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
    exact_mod_cast (huR.trans hpow_sm)
  -- Part B: Off-diagonal `L_{j+1}`-rough terms via `typeII_uncoupled_siftSet_le`
  have hpartB : |∑ j ∈ Finset.range M, ∑ u ∈ U_b j, α u *
      ∑ n ∈ (siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1, decimalHarmanWeight a₀ k (u * n)| ≤
      (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    have hper_j : ∀ j ∈ Finset.range M,
        |∑ u ∈ U_b j, α u *
          ∑ n ∈ (siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1, decimalHarmanWeight a₀ k (u * n)| ≤
        (ε / (4 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)) := by
      intro j hj
      by_cases hne : (U_b j).Nonempty
      · have ⟨_, hz₀_le_L⟩ := hLj_lo j hj hne
        set U_lo := (U_b j).filter (fun u => u < C.z₃)
        set U_hi := (U_b j).filter (fun u => ¬ u < C.z₃)
        rw [sum_split_pred (U_b j) (fun u => u < C.z₃)]
        have hbd_sub : ∀ (U' : Finset ℕ), U' ⊆ U_b j →
            ((∀ u ∈ U', X ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ^ ((42495 : ℝ) / 100000)) ∨
             (∀ u ∈ U', X ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ^ ((63991 : ℝ) / 100000))) →
            |∑ u ∈ U', α u *
              ∑ n ∈ (siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1, decimalHarmanWeight a₀ k (u * n)| ≤
            (ε / (8 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)) := by
          intro U' hU' hrange
          have hrew : ∑ u ∈ U', α u *
              ∑ n ∈ (siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1, decimalHarmanWeight a₀ k (u * n) =
              ∑ u ∈ U', ∑ v ∈ ({1} : Finset ℕ),
                ∑ n ∈ (siftSet (10 ^ k) (u * v) (bucketEdge (10 ^ k) M (j + 1))).erase 1,
                  α u * (1 : ℝ) * decimalHarmanWeight a₀ k (u * v * n) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [Finset.sum_singleton, mul_one, Finset.mul_sum]
          rw [hrew]
          have hinv' : ∑ u ∈ U', (1 : ℝ) / (u : ℝ) ≤ C_U :=
            (Finset.sum_le_sum_of_subset_of_nonneg (hU'.trans (Finset.filter_subset _ _))
              (fun _ _ _ => by positivity)).trans hU_inv
          refine hK_eng k hk_eng z₀ (bucketEdge (10 ^ k) M (j + 1)) U' {1} α (fun _ => 1)
            hz₀_lo hz₀_le_L hrange ?_ ?_ ?_ ?_ ?_
          · intro u hu
            have huU := (Finset.mem_filter.mp (hU' hu)).1
            exact ⟨(hU_lt_X u huU).1, (hU u huU).2.1, (hU u huU).2.2.2⟩
          · intro v hv; rcases Finset.mem_singleton.mp hv with rfl
            exact ⟨le_rfl, isRough_one z₀, by norm_num⟩
          · intro m _
            calc ∑ v ∈ ({1} : Finset ℕ).filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough (bucketEdge (10 ^ k) M (j + 1)) (m / v)), |(1 : ℝ)|
                ≤ ∑ _v ∈ ({1} : Finset ℕ), (1 : ℝ) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num) |>
                    le_trans (Finset.sum_le_sum fun _ _ => by norm_num)
              _ = 1 := by simp
          · simpa using hinv'
          · simpa using hCU
        have hlo_bd := hbd_sub U_lo (Finset.filter_subset _ _) (Or.inl fun u hu => by
          have huU := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
          have hlt3 := (Finset.mem_filter.mp hu).2
          have h35 : C.z₃ ≤ C.z₅ := le_trans C.h34 C.h45
          rcases (hU u huU).1 with ⟨h2, _⟩ | ⟨h5, _⟩
          · exact ⟨hz2_lo.trans (by exact_mod_cast h2), (by exact_mod_cast hlt3.le : (u : ℝ) ≤ (C.z₃ : ℝ)).trans hz3_hi⟩
          · omega)
        have hhi_bd := hbd_sub U_hi (Finset.filter_subset _ _) (Or.inr fun u hu => by
          have huU := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
          have hge3 := not_lt.mp (Finset.mem_filter.mp hu).2
          rcases (hU u huU).1 with ⟨_, h3⟩ | ⟨h5, h6⟩
          · omega
          · exact ⟨hz5_lo.trans (by exact_mod_cast h5), (by exact_mod_cast h6.le : (u : ℝ) ≤ (C.z₆ : ℝ)).trans hz6_hi⟩)
        refine (abs_add_le _ _).trans (le_trans (add_le_add hlo_bd hhi_bd) (le_of_eq (by ring)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
        positivity
    calc |∑ j ∈ Finset.range M, ∑ u ∈ U_b j, α u *
            ∑ n ∈ (siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1, decimalHarmanWeight a₀ k (u * n)|
        ≤ ∑ j ∈ Finset.range M, |∑ u ∈ U_b j, α u *
            ∑ n ∈ (siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1, decimalHarmanWeight a₀ k (u * n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range M, (ε / (4 * (M : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)) := Finset.sum_le_sum hper_j
      _ = (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hMpos.ne']
  -- Part C: Diagonal terms split into `u < C.z₃` (Case 1) and `C.z₅ ≤ u` (Case 2)
  set D_max : ℕ := ⌊X ^ ((6445 : ℝ) / 10000)⌋₊
  have hD_max_le : (D_max : ℝ) ≤ X ^ ((6445 : ℝ) / 10000) := Nat.floor_le (by positivity)
  have hD_max_ge : X ^ ((5 : ℝ) / 10) ≤ (D_max : ℝ) := by
    have h1 : 2 * X ^ ((5 : ℝ) / 10) ≤ X ^ ((6445 : ℝ) / 10000) := by
      have hm := mul_le_mul_of_nonneg_right hdm_gap (Real.rpow_nonneg hXpos.le ((5 : ℝ) / 10))
      rwa [← Real.rpow_add hXpos, sub_add_cancel] at hm
    have hX5 : 1 ≤ X ^ ((5 : ℝ) / 10) := Real.one_le_rpow hX1 (by norm_num)
    have hfl := Nat.lt_floor_add_one (X ^ ((6445 : ℝ) / 10000))
    dsimp [D_max]; linarith
  have hdiag_split :
      |∑ j ∈ Finset.range M, ∑ u ∈ U_b j, α u *
          ∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (u * n)| ≤
      (∑ j ∈ Finset.range M, ∑ u ∈ (U_b j).filter (fun u => u < C.z₃),
          ∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            |decimalHarmanWeight a₀ k (u * n)|) +
      (∑ j ∈ Finset.range M, ∑ u ∈ (U_b j).filter (fun u => ¬ u < C.z₃),
          ∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            |decimalHarmanWeight a₀ k (u * n)|) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← sum_split_pred (U_b j) (fun u => u < C.z₃)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    have huU := (Finset.mem_filter.mp hu).1
    rw [abs_mul]
    calc |α u| * |∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            decimalHarmanWeight a₀ k (u * n)|
        ≤ 1 * ∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            |decimalHarmanWeight a₀ k (u * n)| :=
          mul_le_mul (hU u huU).2.2.2 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  -- Diagonal Case 1 (`u < C.z₃`): factor `n = p' * m` with `p' ∈ primeBucket (10^k) M j` and `d = u * p' ≤ D_max`
  have hpartC1 :
      ∑ j ∈ Finset.range M, ∑ u ∈ (U_b j).filter (fun u => u < C.z₃),
        ∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          |decimalHarmanWeight a₀ k (u * n)| ≤ (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    set I₁ : Finset (ℕ × ℕ × ℕ) :=
      ((Finset.range M).sigma (fun j =>
        ((U_b j).filter (fun u => u < C.z₃)).sigma (fun _u =>
          (primeBucket (10 ^ k) M j).filter (fun p => z₀ ≤ p)))).image
        (fun t => (t.1, t.2.1, t.2.2))
    have hbound_I1 :
        ∑ j ∈ Finset.range M, ∑ u ∈ (U_b j).filter (fun u => u < C.z₃),
          ∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            |decimalHarmanWeight a₀ k (u * n)| ≤
        ∑ t ∈ I₁, (1 : ℝ) * ∑ m ∈ siftSet (10 ^ k) (t.2.1 * t.2.2) z₀,
          |decimalHarmanWeight a₀ k (t.2.1 * t.2.2 * m)| := by
      simp_rw [one_mul]
      dsimp only [I₁]
      rw [Finset.sum_image (fun a _ b _ h => by
        rcases a with ⟨j₁, u₁, p₁⟩; rcases b with ⟨j₂, u₂, p₂⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)]
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun u hu => ?_
      have huUb := (Finset.mem_filter.mp hu).1
      have huU := (Finset.mem_filter.mp huUb).1
      have hpb := mem_primeBucket.mp (Finset.mem_filter.mp huUb).2
      have hge_z0 : z₀ ≤ u.minFac := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hU u huU).2.2.1).1).1
      have h1 := abs_sum_siftSet_sdiff_le (fun x => |decimalHarmanWeight a₀ k x|)
        (hU_lt_X u huU).1 (X := 10 ^ k) (s := u.minFac) (L := bucketEdge (10 ^ k) M (j + 1))
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
      simp_rw [abs_abs] at h1
      refine h1.trans ?_
      have hsub_p : primeIco u.minFac (bucketEdge (10 ^ k) M (j + 1)) ⊆
          (primeBucket (10 ^ k) M j).filter (fun p => z₀ ≤ p) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp_ico := Finset.mem_Ico.mp hp'.1
        exact Finset.mem_filter.mpr ⟨mem_primeBucket.mpr ⟨hpb.1.trans hp_ico.1, hp_ico.2, hp'.2⟩,
          hge_z0.trans hp_ico.1⟩
      refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg
        (siftSet_subset_of_le hge_z0) (fun _ _ _ => abs_nonneg _)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_p (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hI1_prop : ∀ t ∈ I₁, (0 : ℝ) ≤ 1 ∧ 1 ≤ t.2.1 * t.2.2 ∧ t.2.1 * t.2.2 ≤ D_max ∧
        isRough z₀ (t.2.1 * t.2.2) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨⟨j, u, p⟩, hsig, rfl⟩
      rcases Finset.mem_sigma.mp hsig with ⟨hj, hup⟩
      rcases Finset.mem_sigma.mp hup with ⟨hu, hp⟩
      have huUb := (Finset.mem_filter.mp hu).1
      have huU := (Finset.mem_filter.mp huUb).1
      have hu_lt3 := (Finset.mem_filter.mp hu).2
      have hpB := (Finset.mem_filter.mp hp).1
      have hp_ge_z0 := (Finset.mem_filter.mp hp).2
      have hpb_p := mem_primeBucket.mp hpB
      have ⟨hA_lo, _⟩ := hLj_lo j hj ⟨u, huUb⟩
      have hp_ub := (primeBucket_bounds hM1 hA_lo hgap hpB).2.1.trans
        (primeBucket_bounds hM1 hA_lo hgap (Finset.mem_filter.mp huUb).2).2.2.1
      have hu_min_lt : (u.minFac : ℝ) ≤ X ^ ((648 : ℝ) / 10000) :=
        (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (hU u huU).2.2.1).1).2.le :
          (u.minFac : ℝ) ≤ (C.z₁ : ℝ)).trans hz1_hi
      have hp_le_rpow : (p : ℝ) ≤ X ^ ((648 : ℝ) / 10000 + 2 / (M : ℝ)) := by
        calc (p : ℝ) ≤ (u.minFac : ℝ) * X ^ ((2 : ℝ) / (M : ℝ)) := hp_ub
          _ ≤ X ^ ((648 : ℝ) / 10000) * X ^ ((2 : ℝ) / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right hu_min_lt (by positivity)
          _ = X ^ ((648 : ℝ) / 10000 + 2 / (M : ℝ)) := (Real.rpow_add hXpos _ _).symm
      have hup_le_X5 : ((u * p : ℕ) : ℝ) ≤ X ^ ((5 : ℝ) / 10) := by
        rw [Nat.cast_mul]
        calc (u : ℝ) * (p : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) * X ^ ((648 : ℝ) / 10000 + 2 / (M : ℝ)) :=
              mul_le_mul ((by exact_mod_cast hu_lt3.le : (u : ℝ) ≤ (C.z₃ : ℝ)).trans hz3_hi) hp_le_rpow
                (by positivity) (by positivity)
          _ = X ^ ((42495 : ℝ) / 100000 + ((648 : ℝ) / 10000 + 2 / (M : ℝ))) := (Real.rpow_add hXpos _ _).symm
          _ ≤ X ^ ((5 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hX1 (by
              have : (2 : ℝ) / (M : ℝ) ≤ 2 / 1000000 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM_big
              linarith)
      have hup_le_D : u * p ≤ D_max := by exact_mod_cast hup_le_X5.trans hD_max_ge
      exact ⟨zero_le_one, Nat.mul_pos (hU_lt_X u huU).1 hpb_p.2.2.one_le, hup_le_D,
        isRough_mul (hU u huU).2.1 (prime_isRough_of_ge hpb_p.2.2 hp_ge_z0)⟩
    have hD_lt_X : D_max < 10 ^ k := by
      have h1 : (D_max : ℝ) < ((10 ^ k : ℕ) : ℝ) := by
        refine hD_max_le.trans_lt ?_
        have hXgt1 : 1 < X := by
          dsimp [X]; exact_mod_cast (show 1 < 10 ^ k by
            calc 1 < 10 ^ 1 := by norm_num
              _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))
        have h := Real.rpow_lt_rpow_of_exponent_lt hXgt1 (show (6445 : ℝ) / 10000 < 1 by norm_num)
        rwa [Real.rpow_one] at h
      exact_mod_cast h1
    have hfib1 : ∀ d ∈ Finset.Icc 1 D_max,
        ∑ _t ∈ I₁.filter (fun t => t.2.1 * t.2.2 = d), (1 : ℝ) ≤ 2500 := by
      intro d hd
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      set F := I₁.filter (fun t => t.2.1 * t.2.2 = d)
      by_cases hFne : F.Nonempty
      · obtain ⟨t₀, ht₀⟩ := hFne
        have hprop0 := hI1_prop t₀ (Finset.mem_filter.mp ht₀).1
        have hdr : isRough z₀ d := (Finset.mem_filter.mp ht₀).2 ▸ hprop0.2.2.2
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdX : d < 10 ^ k := (Finset.mem_Icc.mp hd).2.trans_lt hD_lt_X
        have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => t.2.2) (F : Set (ℕ × ℕ × ℕ)) := by
          intro t₁ ht₁ t₂ ht₂ heq
          have h1F := Finset.mem_filter.mp ht₁; have h2F := Finset.mem_filter.mp ht₂
          rcases Finset.mem_image.mp h1F.1 with ⟨⟨j₁, u₁, p₁⟩, hsig₁, rfl⟩
          rcases Finset.mem_image.mp h2F.1 with ⟨⟨j₂, u₂, p₂⟩, hsig₂, rfl⟩
          dsimp only at heq; subst heq
          have hp1 : p₁.Prime := (mem_primeBucket.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hsig₁).2).2).1).2.2
          have hu_eq : u₁ = u₂ := Nat.eq_of_mul_eq_mul_right hp1.pos (h1F.2.trans h2F.2.symm)
          subst hu_eq
          have hb1 := mem_primeBucket.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hsig₁).2).1).1).2
          have hb2 := mem_primeBucket.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hsig₂).2).1).1).2
          have hj_eq : j₁ = j₂ := bucketEdge_idx_unique hX1N hM1 ⟨hb1.1, hb1.2.1⟩ ⟨hb2.1, hb2.2.1⟩
          rw [hj_eq]
        have hmaps : F.image (fun t : ℕ × ℕ × ℕ => t.2.2) ⊆ d.primeFactors := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨t, htF, rfl⟩
          have hF' := Finset.mem_filter.mp htF
          rcases Finset.mem_image.mp hF'.1 with ⟨⟨j, u, p⟩, hsig, rfl⟩
          have hp_prime := (mem_primeBucket.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hsig).2).2).1).2.2
          exact Nat.mem_primeFactors.mpr ⟨hp_prime, ⟨u, by rw [mul_comm, hF'.2]⟩, by omega⟩
        have hcard : F.card ≤ 2500 := by
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card hmaps).trans (primeFactors_card_le_2500 hd1 hdX hz₀_lo hdr)
        exact_mod_cast hcard
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]; norm_num
    have hinv1 : ∑ t ∈ I₁, (1 : ℝ) / ((t.2.1 * t.2.2 : ℕ) : ℝ) ≤
        C_U * (12000 / (M : ℝ) + 6000 / (k : ℝ)) := by
      dsimp only [I₁]
      rw [Finset.sum_image (fun a _ b _ h => by
        rcases a with ⟨j₁, u₁, p₁⟩; rcases b with ⟨j₂, u₂, p₂⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)]
      rw [Finset.sum_sigma]
      have hper : ∀ j ∈ Finset.range M,
          ∑ x ∈ ((U_b j).filter (fun u => u < C.z₃)).sigma (fun _u => (primeBucket (10 ^ k) M j).filter (fun p => z₀ ≤ p)),
            (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) ≤
          (∑ u ∈ U_b j, (1 : ℝ) / (u : ℝ)) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) := by
        intro j hj
        rw [Finset.sum_sigma]
        have hfac : ∑ u ∈ (U_b j).filter (fun u => u < C.z₃),
            ∑ p ∈ (primeBucket (10 ^ k) M j).filter (fun p => z₀ ≤ p), (1 : ℝ) / ((u * p : ℕ) : ℝ) =
            (∑ u ∈ (U_b j).filter (fun u => u < C.z₃), (1 : ℝ) / (u : ℝ)) *
            (∑ p ∈ (primeBucket (10 ^ k) M j).filter (fun p => z₀ ≤ p), (1 : ℝ) / (p : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_mul]; ring
        rw [hfac]
        by_cases hne : (U_b j).Nonempty
        · have ⟨hA_lo, _⟩ := hLj_lo j hj hne
          have hpb_sum : ∑ p ∈ (primeBucket (10 ^ k) M j).filter (fun p => z₀ ≤ p), (1 : ℝ) / (p : ℝ) ≤
              12000 / (M : ℝ) + 6000 / (k : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
              (sum_inv_primeBucket_le hM1 (Finset.mem_range.mp hj) hA_lo hgap hpi_gen)
          have hu_sum : ∑ u ∈ (U_b j).filter (fun u => u < C.z₃), (1 : ℝ) / (u : ℝ) ≤
              ∑ u ∈ U_b j, (1 : ℝ) / (u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          exact mul_le_mul hu_sum hpb_sum (Finset.sum_nonneg fun _ _ => by positivity)
            (Finset.sum_nonneg fun _ _ => by positivity)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      have hU_sum_eq : ∑ j ∈ Finset.range M, ∑ u ∈ U_b j, (1 : ℝ) / (u : ℝ) =
          ∑ u ∈ U_exit, (1 : ℝ) / (u : ℝ) := by
        have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) U_b := by
          intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun, U_b]
          rw [Finset.disjoint_left]; intro u h1 h2
          have hb1 := mem_primeBucket.mp (Finset.mem_filter.mp h1).2
          have hb2 := mem_primeBucket.mp (Finset.mem_filter.mp h2).2
          exact hne (bucketEdge_idx_unique hX1N hM1 ⟨hb1.1, hb1.2.1⟩ ⟨hb2.1, hb2.2.1⟩)
        rw [← Finset.sum_biUnion hdisj]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp only [Finset.mem_biUnion, Finset.mem_range, U_b, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hu, _⟩; exact hu
        · intro hu
          obtain ⟨j₀, hj₀, hlo, hhi⟩ := exists_unique_bucketEdge hX1N hM1 (hU_minFac_lt u hu).1 (hU_minFac_lt u hu).2
          exact ⟨j₀, hj₀, hu, mem_primeBucket.mpr ⟨hlo, hhi, (Finset.mem_filter.mp (hU u hu).2.2.1).2⟩⟩
      calc ∑ j ∈ Finset.range M,
              ∑ x ∈ ((U_b j).filter (fun u => u < C.z₃)).sigma (fun _u => (primeBucket (10 ^ k) M j).filter (fun p => z₀ ≤ p)),
                (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)
          ≤ ∑ j ∈ Finset.range M, (∑ u ∈ U_b j, (1 : ℝ) / (u : ℝ)) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) :=
            Finset.sum_le_sum hper
        _ = (∑ u ∈ U_exit, (1 : ℝ) / (u : ℝ)) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) := by
            rw [← Finset.sum_mul, hU_sum_eq]
        _ ≤ C_U * (12000 / (M : ℝ) + 6000 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hU_inv (by positivity)
    have hbr1 := hK_br k hk_br I₁ (fun t => t.2.1 * t.2.2) (fun _ => 1) D_max z₀ 2500
      (C_U * (12000 / (M : ℝ) + 6000 / (k : ℝ))) (by norm_num) hD_max_le hz₀_lo hI1_prop hfib1 hinv1
    refine (hbound_I1.trans hbr1).trans ?_
    have hcoeff1 : 2 * (10 : ℝ) ^ 9 * (C_U * (12000 / (M : ℝ))) ≤ ε / 12 := by
      have hm := (div_le_iff₀ hε).mp hM_eps
      have h1 : 2 * (10 : ℝ) ^ 9 * (C_U * (12000 / (M : ℝ))) = 24 * (10 : ℝ) ^ 12 * C_U / (M : ℝ) := by ring
      rw [h1, div_le_iff₀ hMpos]
      have h2 : 24 * (10 : ℝ) ^ 12 * C_U ≤ (1 / 12) * ((10 : ℝ) ^ 29 * C_U) := by
        have h3 := mul_le_mul_of_nonneg_right (show (24 : ℝ) * (10 : ℝ) ^ 12 ≤ (1 / 12) * (10 : ℝ) ^ 29 by norm_num) (show 0 ≤ C_U by linarith only [hCU])
        linarith only [h3]
      linarith only [hm, h2]
    have hcoeff2 : 2 * (10 : ℝ) ^ 9 * (C_U * (6000 / (k : ℝ))) ≤ ε / 12 := by
      have hm := (div_le_iff₀ hε).mp hk_big
      have h1 : 2 * (10 : ℝ) ^ 9 * (C_U * (6000 / (k : ℝ))) = 12 * (10 : ℝ) ^ 12 * C_U / (k : ℝ) := by ring
      rw [h1, div_le_iff₀ hkpos]
      have h2 : 12 * (10 : ℝ) ^ 12 * C_U ≤ (1 / 12) * ((10 : ℝ) ^ 18 * (M : ℝ) * C_U) := by
        have h3 : 12 * (10 : ℝ) ^ 12 ≤ (1 / 12) * (10 : ℝ) ^ 18 * (M : ℝ) := by linarith only [hM_big]
        have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ C_U by linarith only [hCU])
        linarith only [h4]
      linarith only [hm, h2]
    have hcoeff3 : (5000 : ℝ) / (k : ℝ) ^ 2 ≤ ε / 12 := by
      have hm := (div_le_iff₀ hε).mp hk_big
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1]
      have h1 : (5000 : ℝ) ≤ (1 / 12) * ((10 : ℝ) ^ 18 * (M : ℝ) * C_U) := by nlinarith only [hM_big, hCU]
      rw [div_le_iff₀ (sq_pos_of_pos hkpos)]
      nlinarith only [hm, hk_sq, h1, hε]
    have hrew_rhs : 2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (C_U * (12000 / (M : ℝ) + 6000 / (k : ℝ))) +
        2 * 2500 * (9 : ℝ) ^ k / (k : ℝ) ^ 3 =
        (2 * (10 : ℝ) ^ 9 * (C_U * (12000 / (M : ℝ))) + 2 * (10 : ℝ) ^ 9 * (C_U * (6000 / (k : ℝ))) +
          5000 / (k : ℝ) ^ 2) * ((9 : ℝ) ^ k / (k : ℝ)) := by ring
    rw [hrew_rhs]
    exact mul_le_mul_of_nonneg_right (by linarith only [hcoeff1, hcoeff2, hcoeff3]) (by positivity)
  -- Diagonal Case 2 (`C.z₅ ≤ u`): swap to `d = u.minFac * n ≤ D_max` and `v = u / u.minFac ∈ siftSet (10^k) d z₀`
  have hpartC2 :
      ∑ j ∈ Finset.range M, ∑ u ∈ (U_b j).filter (fun u => ¬ u < C.z₃),
        ∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
          |decimalHarmanWeight a₀ k (u * n)| ≤ (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    set S₂ := (Finset.range M).sigma (fun j =>
      ((U_b j).filter (fun u => ¬ u < C.z₃)).sigma (fun u =>
        (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1))
    set I₂ : Finset ℕ := S₂.image (fun t => t.2.1.minFac * t.2.2)
    have hS2_props : ∀ t ∈ S₂,
        let j := t.1
        let u := t.2.1
        let n := t.2.2
        j ∈ Finset.range M ∧ u ∈ U_b j ∧ C.z₅ ≤ u ∧
        u.minFac ∈ primeBucket (10 ^ k) M j ∧ n.minFac ∈ primeBucket (10 ^ k) M j ∧
        1 ≤ u.minFac * n ∧ u.minFac * n ≤ D_max ∧ isRough z₀ (u.minFac * n) ∧
        u / u.minFac ∈ siftSet (10 ^ k) (u.minFac * n) z₀ ∧
        (u.minFac * n) * (u / u.minFac) = u * n ∧
        (u.minFac * n).minFac = u.minFac ∧
        1 ≤ n / n.minFac ∧ n / n.minFac < 10 ^ k ∧ isRough z₀ (n / n.minFac) := by
      intro ⟨j, u, n⟩ ht
      rcases Finset.mem_sigma.mp ht with ⟨hj, hun⟩
      rcases Finset.mem_sigma.mp hun with ⟨hu, hn⟩
      have huUb := (Finset.mem_filter.mp hu).1
      have huU := (Finset.mem_filter.mp huUb).1
      have hge3 := not_lt.mp (Finset.mem_filter.mp hu).2
      have hu5 : C.z₅ ≤ u := by
        rcases (hU u huU).1 with ⟨_, h3⟩ | ⟨h5, _⟩
        · exact absurd h3 (not_lt.mpr hge3)
        · exact h5
      have hpb_u := mem_primeBucket.mp (Finset.mem_filter.mp huUb).2
      have hne1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
      rcases Finset.mem_sdiff.mp (Finset.mem_erase.mp hn).2 with ⟨hns, hnotL⟩
      rcases mem_siftSet.mp hns with ⟨hn1, hnX, hunX, hnr⟩
      have hp'_prime : n.minFac.Prime := Nat.minFac_prime hne1
      have hp'_ge : u.minFac ≤ n.minFac := hnr n.minFac hp'_prime (Nat.minFac_dvd n)
      have hp'_lt : n.minFac < bucketEdge (10 ^ k) M (j + 1) := by
        by_contra hge; push Not at hge
        apply hnotL
        exact mem_siftSet.mpr ⟨hn1, hnX, hunX, fun q hq hqd => hge.trans (Nat.minFac_le_of_dvd hq.two_le hqd)⟩
      have hpb_n : n.minFac ∈ primeBucket (10 ^ k) M j :=
        mem_primeBucket.mpr ⟨hpb_u.1.trans hp'_ge, hp'_lt, hp'_prime⟩
      have hu_eq : u.minFac * (u / u.minFac) = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
      have hprod_eq : (u.minFac * n) * (u / u.minFac) = u * n := by
        calc (u.minFac * n) * (u / u.minFac) = (u.minFac * (u / u.minFac)) * n := by ring
          _ = u * n := by rw [hu_eq]
      have hmin_lt_z1 : u.minFac < C.z₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hU u huU).2.2.1).1).2
      have hv1 : 1 ≤ u / u.minFac := by
        have hle : u.minFac ≤ u := le_trans hmin_lt_z1.le (le_trans C.h12 (le_trans C.h23 (le_trans C.h34 (le_trans C.h45 hu5))))
        exact Nat.div_pos hle hpb_u.2.2.pos
      have hv_geR : X ^ ((51025 : ℝ) / 100000) ≤ ((u / u.minFac : ℕ) : ℝ) := by
        have hmulR : (u.minFac : ℝ) * ((u / u.minFac : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast hu_eq
        have hmin_pos : (0 : ℝ) < (u.minFac : ℝ) := by exact_mod_cast hpb_u.2.2.pos
        have hmin_le : (u.minFac : ℝ) ≤ X ^ ((648 : ℝ) / 10000) :=
          (by exact_mod_cast hmin_lt_z1.le : (u.minFac : ℝ) ≤ (C.z₁ : ℝ)).trans hz1_hi
        have hu_ge : X ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) := hz5_lo.trans (by exact_mod_cast hu5)
        have h1 : X ^ ((51025 : ℝ) / 100000) * (u.minFac : ℝ) ≤ (u : ℝ) := by
          calc X ^ ((51025 : ℝ) / 100000) * (u.minFac : ℝ)
              ≤ X ^ ((51025 : ℝ) / 100000) * X ^ ((648 : ℝ) / 10000) :=
                mul_le_mul_of_nonneg_left hmin_le (by positivity)
            _ = X ^ ((57505 : ℝ) / 100000) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
            _ ≤ (u : ℝ) := hu_ge
        rw [← hmulR] at h1
        exact le_of_mul_le_mul_left (by linarith) hmin_pos
      have hd_le_D : u.minFac * n ≤ D_max := by
        have hmul_lt : ((u.minFac * n : ℕ) : ℝ) * ((u / u.minFac : ℕ) : ℝ) < X := by
          have hlt : (u.minFac * n) * (u / u.minFac) < 10 ^ k := hprod_eq.symm ▸ hunX
          dsimp only [X]; rw [← Nat.cast_mul]; exact_mod_cast hlt
        have hd_le_X5 : ((u.minFac * n : ℕ) : ℝ) ≤ X ^ ((5 : ℝ) / 10) := by
          have h1 : ((u.minFac * n : ℕ) : ℝ) * X ^ ((51025 : ℝ) / 100000) ≤ X :=
            (mul_le_mul_of_nonneg_left hv_geR (by positivity)).trans hmul_lt.le
          have h2 : X = X ^ ((48975 : ℝ) / 100000) * X ^ ((51025 : ℝ) / 100000) := by
            rw [← Real.rpow_add hXpos]; norm_num
          have h1' : ((u.minFac * n : ℕ) : ℝ) * X ^ ((51025 : ℝ) / 100000) ≤
              X ^ ((48975 : ℝ) / 100000) * X ^ ((51025 : ℝ) / 100000) := h1.trans_eq h2
          have h3 := le_of_mul_le_mul_right h1' (Real.rpow_pos_of_pos hXpos _)
          exact h3.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
        exact_mod_cast hd_le_X5.trans hD_max_ge
      have hge_z0 : z₀ ≤ u.minFac := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hU u huU).2.2.1).1).1
      have hd_rough : isRough z₀ (u.minFac * n) :=
        isRough_mul (prime_isRough_of_ge hpb_u.2.2 hge_z0) (isRough_of_le hge_z0 hnr)
      have hv_rough : isRough z₀ (u / u.minFac) := fun q hq hqv =>
        (hU u huU).2.1 q hq (dvd_trans hqv (Nat.div_dvd_of_dvd (Nat.minFac_dvd u)))
      have hv_lt : u / u.minFac < 10 ^ k :=
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos hpb_u.2.2.one_le hn1)).trans_lt (hprod_eq.symm ▸ hunX)
      have hm_eq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm1 : 1 ≤ n / n.minFac := by
        rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | hpos
        · rw [h0, mul_zero] at hm_eq
          exact absurd hm_eq.symm (Nat.pos_iff_ne_zero.mp hn1)
        · exact hpos
      have hm_lt : n / n.minFac < 10 ^ k := (Nat.div_le_self n n.minFac).trans_lt hnX
      have hm_rough : isRough z₀ (n / n.minFac) := fun q hq hqm =>
        isRough_of_le hge_z0 hnr q hq (dvd_trans hqm (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)))
      exact ⟨hj, huUb, hu5, (Finset.mem_filter.mp huUb).2, hpb_n,
        Nat.mul_pos hpb_u.2.2.one_le hn1, hd_le_D, hd_rough,
        mem_siftSet.mpr ⟨hv1, hv_lt, hprod_eq.symm ▸ hunX, hv_rough⟩,
        hprod_eq, minFac_mul_of_isRough hpb_u.2.2 hn1 hnr, hm1, hm_lt, hm_rough⟩
    have hbound_I2 :
        ∑ j ∈ Finset.range M, ∑ u ∈ (U_b j).filter (fun u => ¬ u < C.z₃),
          ∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
            |decimalHarmanWeight a₀ k (u * n)| ≤
        ∑ d ∈ I₂, (1 : ℝ) * ∑ v ∈ siftSet (10 ^ k) d z₀, |decimalHarmanWeight a₀ k (d * v)| := by
      simp_rw [one_mul]
      have hS2_sum :
          ∑ j ∈ Finset.range M, ∑ u ∈ (U_b j).filter (fun u => ¬ u < C.z₃),
            ∑ n ∈ (siftSet (10 ^ k) u u.minFac \ siftSet (10 ^ k) u (bucketEdge (10 ^ k) M (j + 1))).erase 1,
              |decimalHarmanWeight a₀ k (u * n)| =
          ∑ t ∈ S₂, |decimalHarmanWeight a₀ k ((t.2.1.minFac * t.2.2) * (t.2.1 / t.2.1.minFac))| := by
        dsimp only [S₂]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun u hu => ?_
        refine Finset.sum_congr rfl fun n hn => ?_
        have hp := hS2_props ⟨j, u, n⟩ (Finset.mem_sigma.mpr ⟨hj, Finset.mem_sigma.mpr ⟨hu, hn⟩⟩)
        rw [hp.2.2.2.2.2.2.2.2.2.1]
      have hsig_rhs : ∑ d ∈ I₂, ∑ v ∈ siftSet (10 ^ k) d z₀, |decimalHarmanWeight a₀ k (d * v)| =
          ∑ x ∈ I₂.sigma (fun d => siftSet (10 ^ k) d z₀), |decimalHarmanWeight a₀ k (x.1 * x.2)| :=
        (Finset.sum_sigma I₂ (fun d => siftSet (10 ^ k) d z₀) (fun x => |decimalHarmanWeight a₀ k (x.1 * x.2)|)).symm
      rw [hS2_sum, hsig_rhs]
      let f_map : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun t => ⟨t.2.1.minFac * t.2.2, t.2.1 / t.2.1.minFac⟩
      have hmaps : ∀ t ∈ S₂, f_map t ∈ I₂.sigma (fun d => siftSet (10 ^ k) d z₀) := fun t ht =>
        Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ ht, (hS2_props t ht).2.2.2.2.2.2.2.2.1⟩
      have hinj : Set.InjOn f_map (S₂ : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)) := by
        intro t₁ ht₁ t₂ ht₂ heq
        rcases t₁ with ⟨j₁, u₁, n₁⟩; rcases t₂ with ⟨j₂, u₂, n₂⟩
        have hp1 := hS2_props ⟨j₁, u₁, n₁⟩ ht₁; have hp2 := hS2_props ⟨j₂, u₂, n₂⟩ ht₂
        have hfst : u₁.minFac * n₁ = u₂.minFac * n₂ := congrArg Sigma.fst heq
        have hsnd : u₁ / u₁.minFac = u₂ / u₂.minFac := by simpa [f_map] using congrArg Sigma.snd heq
        have hmin_eq : u₁.minFac = u₂.minFac := by
          rw [← hp1.2.2.2.2.2.2.2.2.2.2.1, hfst, hp2.2.2.2.2.2.2.2.2.2.2.1]
        have hu_eq : u₁ = u₂ := by
          have h1 := Nat.mul_div_cancel' (Nat.minFac_dvd u₁)
          have h2 := Nat.mul_div_cancel' (Nat.minFac_dvd u₂)
          rw [← h1, ← h2, hsnd, hmin_eq]
        have hpos : 0 < u₁.minFac := (mem_primeBucket.mp hp1.2.2.2.1).2.2.pos
        have hn_eq : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hpos (by rwa [← hmin_eq] at hfst)
        have hb1 := mem_primeBucket.mp hp1.2.2.2.1; have hb2 := mem_primeBucket.mp hp2.2.2.2.1
        have hj_eq : j₁ = j₂ := bucketEdge_idx_unique hX1N hM1 ⟨hb1.1, hb1.2.1⟩ ⟨hmin_eq ▸ hb2.1, hmin_eq ▸ hb2.2.1⟩
        subst hj_eq; subst hu_eq; subst hn_eq; rfl
      calc ∑ t ∈ S₂, |decimalHarmanWeight a₀ k ((t.2.1.minFac * t.2.2) * (t.2.1 / t.2.1.minFac))|
          = ∑ x ∈ S₂.image f_map, |decimalHarmanWeight a₀ k (x.1 * x.2)| :=
            (Finset.sum_image (f := fun x : Σ _ : ℕ, ℕ => |decimalHarmanWeight a₀ k (x.1 * x.2)|) hinj).symm
        _ ≤ ∑ x ∈ I₂.sigma (fun d => siftSet (10 ^ k) d z₀), |decimalHarmanWeight a₀ k (x.1 * x.2)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => abs_nonneg _
    have hI2_prop : ∀ d ∈ I₂, (0 : ℝ) ≤ 1 ∧ 1 ≤ d ∧ d ≤ D_max ∧ isRough z₀ d := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨t, ht, rfl⟩
      have hp := hS2_props t ht
      exact ⟨zero_le_one, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩
    have hfib2 : ∀ d ∈ Finset.Icc 1 D_max, ∑ _x ∈ I₂.filter (fun x => x = d), (1 : ℝ) ≤ 1 := by
      intro d _
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : I₂.filter (fun x => x = d) ⊆ {d} := fun x hx => Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    -- Bound `∑ d ∈ I₂, 1 / d` via same-bucket `(p₁, p₂)` and `z₀`-rough `m`
    set J_valid := (Finset.range M).filter (fun j => X ^ ((1 : ℝ) / 2500) ≤ (bucketEdge (10 ^ k) M j : ℝ))
    set R_z0 := (Finset.Ico 1 (10 ^ k)).filter (isRough z₀)
    have hR_sum : ∑ m ∈ R_z0, (1 : ℝ) / (m : ℝ) ≤ 4 * (10 : ℝ) ^ 9 := by
      have hz1_eq_C : C.z₁ = ⌊X ^ ((648 : ℝ) / 10000)⌋₊ := by
        dsimp [C, maynardDecimalCutoffs, maynardParamCutoffs, X]; congr 2; norm_num
      have hz1_le_X : C.z₁ ≤ 10 ^ k := le_trans C.h12 (le_trans C.h23 (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 C.h6X))))
      exact sum_inv_rough_z0_le hz₀_lo hz₀_lt_z1.le hz1_le_X
        (by rw [hz1_eq_C]; exact hpi.2.2) (by rw [hz1_eq_C]; exact hpi.2.1)
    have hinv2 : ∑ d ∈ I₂, (1 : ℝ) / (d : ℝ) ≤
        2 * (10 : ℝ) ^ 18 / (M : ℝ) + 2 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 := by
      set T₂ := (J_valid.sigma (fun j => primeBucket (10 ^ k) M j ×ˢ primeBucket (10 ^ k) M j)) ×ˢ R_z0
      classical
      let g : ℕ → (Σ _ : ℕ, ℕ × ℕ) × ℕ := fun d =>
        if h : d ∈ I₂ then
          let t := (Finset.mem_image.mp h).choose
          (⟨t.1, (t.2.1.minFac, t.2.2.minFac)⟩, t.2.2 / t.2.2.minFac)
        else (⟨0, (0, 0)⟩, 0)
      have hg_spec : ∀ d (hd : d ∈ I₂), g d ∈ T₂ ∧
          (g d).1.2.1 * (g d).1.2.2 * (g d).2 = d := by
        intro d hd
        have hch := (Finset.mem_image.mp hd).choose_spec
        set t := (Finset.mem_image.mp hd).choose
        have hp := hS2_props t hch.1
        have hj_val : t.1 ∈ J_valid :=
          Finset.mem_filter.mpr ⟨hp.1, (hLj_lo t.1 hp.1 ⟨t.2.1, hp.2.1⟩).1⟩
        have hm_R : t.2.2 / t.2.2.minFac ∈ R_z0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
            hp.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        have hmem : (⟨t.1, (t.2.1.minFac, t.2.2.minFac)⟩, t.2.2 / t.2.2.minFac) ∈ T₂ :=
          Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨hj_val,
            Finset.mem_product.mpr ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩⟩, hm_R⟩
        have hprod : t.2.1.minFac * t.2.2.minFac * (t.2.2 / t.2.2.minFac) = d := by
          rw [mul_assoc, Nat.mul_div_cancel' (Nat.minFac_dvd t.2.2), hch.2]
        simpa [g, hd] using And.intro hmem hprod
      have hginj : Set.InjOn g (I₂ : Set ℕ) := fun d₁ hd₁ d₂ hd₂ heq => by
        have h1 := (hg_spec d₁ hd₁).2; have h2 := (hg_spec d₂ hd₂).2
        rw [← h1, ← h2, heq]
      have hsum_le_T2 : ∑ d ∈ I₂, (1 : ℝ) / (d : ℝ) ≤
          ∑ y ∈ T₂, (1 : ℝ) / ((y.1.2.1 * y.1.2.2 * y.2 : ℕ) : ℝ) := by
        calc ∑ d ∈ I₂, (1 : ℝ) / (d : ℝ)
            = ∑ d ∈ I₂, (1 : ℝ) / (((g d).1.2.1 * (g d).1.2.2 * (g d).2 : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun d hd => by rw [(hg_spec d hd).2]
          _ = ∑ y ∈ I₂.image g, (1 : ℝ) / ((y.1.2.1 * y.1.2.2 * y.2 : ℕ) : ℝ) :=
              (Finset.sum_image (f := fun y : (Σ _ : ℕ, ℕ × ℕ) × ℕ =>
                (1 : ℝ) / ((y.1.2.1 * y.1.2.2 * y.2 : ℕ) : ℝ)) hginj).symm
          _ ≤ ∑ y ∈ T₂, (1 : ℝ) / ((y.1.2.1 * y.1.2.2 * y.2 : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun d hd => (hg_spec d hd).1)
                fun _ _ _ => by positivity
      have hT2_eq : ∑ y ∈ T₂, (1 : ℝ) / ((y.1.2.1 * y.1.2.2 * y.2 : ℕ) : ℝ) =
          (∑ j ∈ J_valid, (∑ p ∈ primeBucket (10 ^ k) M j, (1 : ℝ) / (p : ℝ)) ^ 2) *
          (∑ m ∈ R_z0, (1 : ℝ) / (m : ℝ)) := by
        dsimp only [T₂]
        rw [Finset.sum_product, Finset.sum_sigma, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_product, sq, mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [Nat.cast_mul, Nat.cast_mul]; ring
      have hJ_le : ∑ j ∈ J_valid, (∑ p ∈ primeBucket (10 ^ k) M j, (1 : ℝ) / (p : ℝ)) ^ 2 ≤
          (M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 := by
        calc ∑ j ∈ J_valid, (∑ p ∈ primeBucket (10 ^ k) M j, (1 : ℝ) / (p : ℝ)) ^ 2
            ≤ ∑ _j ∈ J_valid, (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj' := Finset.mem_filter.mp hj
              exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
                (sum_inv_primeBucket_le hM1 (Finset.mem_range.mp hj'.1) hj'.2 hgap hpi_gen) 2
          _ = (J_valid.card : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 := by
              have hcard : J_valid.card ≤ M := (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      have hsq_le : (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 ≤
          2 * (12000 / (M : ℝ)) ^ 2 + 2 * (6000 / (k : ℝ)) ^ 2 := by
        have hnn : 0 ≤ (12000 / (M : ℝ) - 6000 / (k : ℝ)) ^ 2 := sq_nonneg _
        linarith
      have hM_mul : (M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2 ≤
          (2 * 12000 ^ 2) / (M : ℝ) + (2 * 6000 ^ 2) * (M : ℝ) / (k : ℝ) ^ 2 := by
        calc (M : ℝ) * (12000 / (M : ℝ) + 6000 / (k : ℝ)) ^ 2
            ≤ (M : ℝ) * (2 * (12000 / (M : ℝ)) ^ 2 + 2 * (6000 / (k : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_le hMpos.le
          _ = (2 * 12000 ^ 2) / (M : ℝ) + (2 * 6000 ^ 2) * (M : ℝ) / (k : ℝ) ^ 2 := by
              field_simp [hMpos.ne', hkpos.ne']
      refine (hsum_le_T2.trans_eq hT2_eq).trans ?_
      have hprod_le : (∑ j ∈ J_valid, (∑ p ∈ primeBucket (10 ^ k) M j, (1 : ℝ) / (p : ℝ)) ^ 2) *
            (∑ m ∈ R_z0, (1 : ℝ) / (m : ℝ)) ≤
          ((2 * 12000 ^ 2) / (M : ℝ) + (2 * 6000 ^ 2) * (M : ℝ) / (k : ℝ) ^ 2) * (4 * (10 : ℝ) ^ 9) :=
        mul_le_mul (hJ_le.trans hM_mul) hR_sum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      refine hprod_le.trans ?_
      have h1 : (2 * (12000 : ℝ) ^ 2) / (M : ℝ) * (4 * (10 : ℝ) ^ 9) ≤ 2 * (10 : ℝ) ^ 18 / (M : ℝ) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by norm_num) hMpos.le
      have h2 : (2 * (6000 : ℝ) ^ 2) * (M : ℝ) / (k : ℝ) ^ 2 * (4 * (10 : ℝ) ^ 9) ≤
          2 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 := by
        rw [div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hnum : 2 * (6000 : ℝ) ^ 2 * (4 * (10 : ℝ) ^ 9) ≤ 2 * (10 : ℝ) ^ 18 := by norm_num
        have := mul_le_mul_of_nonneg_right hnum hMpos.le; linarith
      linarith
    have hbr2 := hK_br k hk_br I₂ id (fun _ => 1) D_max z₀ 1
      (2 * (10 : ℝ) ^ 18 / (M : ℝ) + 2 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2)
      zero_le_one hD_max_le hz₀_lo hI2_prop hfib2 hinv2
    refine (hbound_I2.trans hbr2).trans ?_
    have hrew_rhs : 2 * (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) *
          (2 * (10 : ℝ) ^ 18 / (M : ℝ) + 2 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2) +
          2 * 1 * (9 : ℝ) ^ k / (k : ℝ) ^ 3 =
        (4 * (10 : ℝ) ^ 27 / (M : ℝ) + 4 * (10 : ℝ) ^ 27 * (M : ℝ) / (k : ℝ) ^ 2 + 2 / (k : ℝ) ^ 2) *
          ((9 : ℝ) ^ k / (k : ℝ)) := by ring
    rw [hrew_rhs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : 4 * (10 : ℝ) ^ 27 / (M : ℝ) ≤ ε / 12 := by
      have hm := (div_le_iff₀ hε).mp hM_eps
      rw [div_le_iff₀ hMpos]
      nlinarith only [hm, hCU]
    have h2 : 4 * (10 : ℝ) ^ 27 * (M : ℝ) / (k : ℝ) ^ 2 ≤ ε / 12 := by
      have hm := (div_le_iff₀ hε).mp hk_big
      have hksq : ((10 : ℝ) ^ 15 * (M : ℝ)) * ((10 : ℝ) ^ 18 * (M : ℝ) * C_U) ≤ (k : ℝ) ^ 2 * ε := by
        have h1' := mul_le_mul hk_M hm (by positivity) (by positivity)
        have h2' : (k : ℝ) * ((k : ℝ) * ε) = (k : ℝ) ^ 2 * ε := by ring
        linarith only [h1', h2']
      rw [div_le_iff₀ (sq_pos_of_pos hkpos)]
      have h3 : 4 * (10 : ℝ) ^ 27 * (M : ℝ) ≤ (1 / 12) * (((10 : ℝ) ^ 15 * (M : ℝ)) * ((10 : ℝ) ^ 18 * (M : ℝ) * C_U)) := by
        have h4 : (4 : ℝ) * (10 : ℝ) ^ 27 ≤ (1 / 12) * (10 : ℝ) ^ 33 * (M : ℝ) * C_U := by nlinarith only [hM_big, hCU]
        have h5 := mul_le_mul_of_nonneg_right h4 hMpos.le
        linarith only [h5]
      linarith only [hksq, h3]
    have h3 : (2 : ℝ) / (k : ℝ) ^ 2 ≤ ε / 12 := by
      have hm := (div_le_iff₀ hε).mp hk_big
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1]
      have h0 : (2 : ℝ) ≤ (1 / 12) * ((10 : ℝ) ^ 18 * (M : ℝ) * C_U) := by nlinarith only [hM_big, hCU]
      rw [div_le_iff₀ (sq_pos_of_pos hkpos)]
      nlinarith only [hm, hksq, h0, hε]
    linarith only [h1, h2, h3]
  -- Assemble Parts A, B, C1, C2
  rw [hpart, hsplit]
  have htri : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z =>
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hC := hdiag_split.trans (add_le_add hpartC1 hpartC2)
  have hfin : (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) + (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) +
      ((ε / 4) * ((9 : ℝ) ^ k / (k : ℝ)) + (ε / 4) * ((9 : ℝ) ^ k / (k : ℝ))) =
      ε * ((9 : ℝ) ^ k / (k : ℝ)) := by ring
  exact ((htri _ _ _).trans (add_le_add (add_le_add hpartA hpartB) hC)).trans_eq hfin

end ExitLeavesClosure

end Maynard2019PrimesMissingDecimalDigit
