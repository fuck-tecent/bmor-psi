import Conjectures.Cuts.Refute280c13264ade189b489321f9.FirstMoment

/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
Adapted to Mathlib 4.36 and split into modules for the platform.
Source: https://github.com/miraleung/formal-conjectures-proofs/tree/c1c94d8ad5cf4b2b9718d0fc8488249825257322/arxiv-1701-08900-second-moment
Formalization by Mira Leung, following Tohid Atashbar's disproof.
Original disproof and verification: https://hexagonmath.org/abs/2611.01507v1
-/

namespace StableMarketCounterexample

open Filter MeasureTheory Finset
open scoped Topology BigOperators Nat

/- ### Module 3c: Second Moment Combinatorial Lower Bound -/

def IsSplitDerangement {n : ℕ} (A B : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  Disjoint A B ∧
    (∀ i ∈ A, σ i ∈ A ∧ σ i ≠ i) ∧
    (∀ i ∈ B, σ i ∈ B ∧ σ i ≠ i) ∧
    (∀ i, i ∉ A → i ∉ B → σ i = i)

lemma isSplitDerangement_mem_A_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) (i : Fin n) :
    σ i ∈ A ↔ i ∈ A := by
  have himg : A.image σ = A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases mem_image.mp hx with ⟨y, hy, rfl⟩
      exact (h.2.1 y hy).1
    · rw [Finset.card_image_of_injective A σ.injective]
  constructor
  · intro hi
    have : σ i ∈ A.image σ := himg.symm ▸ hi
    rcases mem_image.mp this with ⟨j, hj, hjeq⟩
    exact (σ.injective hjeq) ▸ hj
  · intro hi; exact (h.2.1 i hi).1

lemma isSplitDerangement_mem_B_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) (i : Fin n) :
    σ i ∈ B ↔ i ∈ B := by
  have himg : B.image σ = B := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases mem_image.mp hx with ⟨y, hy, rfl⟩
      exact (h.2.2.1 y hy).1
    · rw [Finset.card_image_of_injective B σ.injective]
  constructor
  · intro hi
    have : σ i ∈ B.image σ := himg.symm ▸ hi
    rcases mem_image.mp this with ⟨j, hj, hjeq⟩
    exact (σ.injective hjeq) ▸ hj
  · intro hi; exact (h.2.2.1 i hi).1

lemma isSplitDerangement_symm_mem_A_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) (i : Fin n) :
    σ.symm i ∈ A ↔ i ∈ A := by
  simpa using (isSplitDerangement_mem_A_iff h (σ.symm i)).symm

lemma isSplitDerangement_symm_mem_B_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) (i : Fin n) :
    σ.symm i ∈ B ↔ i ∈ B := by
  simpa using (isSplitDerangement_mem_B_iff h (σ.symm i)).symm

lemma isSplitDerangement_symm_ne_of_A {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) {i : Fin n} (hi : i ∈ A) :
    σ.symm i ≠ i := by
  intro heq
  exact (h.2.1 i hi).2 (by simpa [heq] using σ.apply_symm_apply i)

lemma isSplitDerangement_symm_ne_of_B {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) {i : Fin n} (hi : i ∈ B) :
    σ.symm i ≠ i := by
  intro heq
  exact (h.2.2.1 i hi).2 (by simpa [heq] using σ.apply_symm_apply i)

lemma isSplitDerangement_symm_eq {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) {i : Fin n}
    (hA : i ∉ A) (hB : i ∉ B) : σ.symm i = i := by
  have h1 := h.2.2.2 i hA hB
  exact (σ.symm_apply_eq).mpr h1.symm

lemma isSplitDerangement_ne_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) (i : Fin n) :
    σ i ≠ i ↔ i ∈ A ∪ B := by
  constructor
  · intro hne
    by_contra hmem
    rw [mem_union, not_or] at hmem
    exact hne (h.2.2.2 i hmem.1 hmem.2)
  · intro hmem
    rcases mem_union.mp hmem with hA | hB
    · exact (h.2.1 i hA).2
    · exact (h.2.2.1 i hB).2

def Mperm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    StableMarriage.Unbalanced.Matching n (n + 1) :=
  σ.toEmbedding.trans (M0 n)

def worstFirm {n : ℕ} (B : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    Fin n :=
  if j ∈ B then σ.symm j else j

def Bpair {n : ℕ} (B : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (w : Fin (n + 1) → Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin (n + 1)) :=
  insert (Fin.last n)
    ((((Finset.univ.erase i).erase (σ i)).filter
      (fun j ↦ w j.castSucc i < w j.castSucc (worstFirm B σ j))).image Fin.castSucc)

def GoodW {n : ℕ} (A B : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (w : Fin (n + 1) → Equiv.Perm (Fin n)) : Prop :=
  (∀ j ∈ A, w j.castSucc (σ.symm j) < w j.castSucc j) ∧
  (∀ j ∈ B, w j.castSucc j < w j.castSucc (σ.symm j))

def GoodF {n : ℕ} (A B : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (w : Fin (n + 1) → Equiv.Perm (Fin n)) (i : Fin n)
    (π : Equiv.Perm (Fin (n + 1))) : Prop :=
  if i ∈ A then
    π i.castSucc < π (σ i).castSucc ∧ ∀ b ∈ Bpair B σ w i, π (σ i).castSucc < π b
  else if i ∈ B then
    π (σ i).castSucc < π i.castSucc ∧ ∀ b ∈ Bpair B σ w i, π i.castSucc < π b
  else
    ∀ b ∈ Bpair B σ w i, π i.castSucc < π b

def GoodPair {n : ℕ} (A B : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (p : StableMarriage.Unbalanced.Profile n (n + 1)) : Prop :=
  GoodW A B σ p.workerRank ∧ ∀ i : Fin n, GoodF A B σ p.workerRank i (p.firmRank i)

lemma goodF_lt_Bpair {n : ℕ} {A B : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hs : IsSplitDerangement A B σ) {w : Fin (n + 1) → Equiv.Perm (Fin n)}
    {i : Fin n} {π : Equiv.Perm (Fin (n + 1))} (hf : GoodF A B σ w i π)
    {b : Fin (n + 1)} (hb : b ∈ Bpair B σ w i) :
    π i.castSucc < π b ∧ π (σ i).castSucc < π b := by
  unfold GoodF at hf
  by_cases hA : i ∈ A
  · rw [ite_eq_left hA] at hf
    exact ⟨lt_trans hf.1 (hf.2 b hb), hf.2 b hb⟩
  · rw [ite_eq_right hA] at hf
    by_cases hB : i ∈ B
    · rw [ite_eq_left hB] at hf
      exact ⟨hf.2 b hb, lt_trans hf.1 (hf.2 b hb)⟩
    · rw [ite_eq_right hB] at hf
      have hfix : σ i = i := hs.2.2.2 i hA hB
      exact ⟨hf b hb, by rw [hfix]; exact hf b hb⟩

lemma goodW_le_worstFirm {n : ℕ} {A B : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hs : IsSplitDerangement A B σ) {w : Fin (n + 1) → Equiv.Perm (Fin n)}
    (hw : GoodW A B σ w) (k : Fin n) :
    w k.castSucc k ≤ w k.castSucc (worstFirm B σ k) ∧
      w k.castSucc (σ.symm k) ≤ w k.castSucc (worstFirm B σ k) := by
  unfold worstFirm
  by_cases hB : k ∈ B
  · rw [ite_eq_left hB]
    exact ⟨le_of_lt (hw.2 k hB), le_rfl⟩
  · rw [ite_eq_right hB]
    by_cases hA : k ∈ A
    · exact ⟨le_rfl, le_of_lt (hw.1 k hA)⟩
    · rw [isSplitDerangement_symm_eq hs hA hB]
      exact ⟨le_rfl, le_rfl⟩

lemma goodPair_imp_isStable {n : ℕ} {A B : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hs : IsSplitDerangement A B σ) {p : StableMarriage.Unbalanced.Profile n (n + 1)}
    (hp : GoodPair A B σ p) :
    StableMarriage.Unbalanced.IsStable p (M0 n) ∧
      StableMarriage.Unbalanced.IsStable p (Mperm σ) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rintro ⟨_, hlt, _⟩
      exact lt_asymm hlt (goodF_lt_Bpair hs (hp.2 i) (mem_insert_self _ _)).1
    · rintro ⟨hne, hlt_f, hlt_w⟩
      have hki : k ≠ i := fun heq ↦ hne (congrArg Fin.castSucc heq.symm)
      have hwk : p.workerRank k.castSucc i < p.workerRank k.castSucc k := hlt_w k rfl
      by_cases hkσ : k = σ i
      · subst hkσ
        have hiAB : i ∈ A ∪ B := (isSplitDerangement_ne_iff hs i).mp hki
        rcases mem_union.mp hiAB with hA | hB
        · have hf := hp.2 i
          unfold GoodF at hf; rw [ite_eq_left hA] at hf
          exact lt_asymm hlt_f hf.1
        · have hσB : σ i ∈ B := (hs.2.2.1 i hB).1
          have hwB := hp.1.2 (σ i) hσB
          rw [Equiv.symm_apply_apply] at hwB
          exact lt_asymm hwk hwB
      · have hlt_worst :
            p.workerRank k.castSucc i < p.workerRank k.castSucc (worstFirm B σ k) :=
          lt_of_lt_of_le hwk (goodW_le_worstFirm hs hp.1 k).1
        have hmem : k.castSucc ∈ Bpair B σ p.workerRank i :=
          mem_insert_of_mem (mem_image.mpr ⟨k, mem_filter.mpr
            ⟨mem_erase.mpr ⟨hkσ, mem_erase.mpr ⟨hki, mem_univ k⟩⟩, hlt_worst⟩, rfl⟩)
        exact lt_asymm hlt_f (goodF_lt_Bpair hs (hp.2 i) hmem).1
  · intro i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rintro ⟨_, hlt, _⟩
      exact lt_asymm hlt (goodF_lt_Bpair hs (hp.2 i) (mem_insert_self _ _)).2
    · rintro ⟨hne, hlt_f, hlt_w⟩
      have hkσ : k ≠ σ i := fun heq ↦ hne (congrArg Fin.castSucc heq.symm)
      have hwk : p.workerRank k.castSucc i < p.workerRank k.castSucc (σ.symm k) :=
        hlt_w (σ.symm k) (by simp [Mperm, M0])
      by_cases hki : k = i
      · rcases hki with rfl
        have hiAB : k ∈ A ∪ B := (isSplitDerangement_ne_iff hs k).mp hkσ.symm
        rcases mem_union.mp hiAB with hA | hB
        · exact lt_asymm hwk (hp.1.1 k hA)
        · have hf := hp.2 k
          unfold GoodF at hf
          have hnotA : k ∉ A := Finset.disjoint_right.mp hs.1 hB
          rw [ite_eq_right hnotA, ite_eq_left hB] at hf
          exact lt_asymm hlt_f hf.1
      · have hlt_worst :
            p.workerRank k.castSucc i < p.workerRank k.castSucc (worstFirm B σ k) :=
          lt_of_lt_of_le hwk (goodW_le_worstFirm hs hp.1 k).2
        have hmem : k.castSucc ∈ Bpair B σ p.workerRank i :=
          mem_insert_of_mem (mem_image.mpr ⟨k, mem_filter.mpr
            ⟨mem_erase.mpr ⟨hkσ, mem_erase.mpr ⟨hki, mem_univ k⟩⟩, hlt_worst⟩, rfl⟩)
        exact lt_asymm hlt_f (goodF_lt_Bpair hs (hp.2 i) hmem).2

lemma goodPair_disjoint {n : ℕ} {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (hs₁ : IsSplitDerangement A₁ B₁ σ)
    (hs₂ : IsSplitDerangement A₂ B₂ σ) (hne : (A₁, B₁) ≠ (A₂, B₂))
    (p : StableMarriage.Unbalanced.Profile n (n + 1)) :
    ¬ (GoodPair A₁ B₁ σ p ∧ GoodPair A₂ B₂ σ p) := by
  rintro ⟨hp₁, hp₂⟩
  have hunion : A₁ ∪ B₁ = A₂ ∪ B₂ := by
    ext i
    rw [← isSplitDerangement_ne_iff hs₁, ← isSplitDerangement_ne_iff hs₂]
  have hAne : A₁ ≠ A₂ := by
    intro hA
    apply hne
    have hB : B₁ = B₂ := by
      ext i
      constructor
      · intro hi
        have hu : i ∈ A₂ ∪ B₂ := hunion ▸ mem_union_right A₁ hi
        have hnotA : i ∉ A₂ := hA ▸ Finset.disjoint_right.mp hs₁.1 hi
        exact (mem_union.mp hu).resolve_left hnotA
      · intro hi
        have hu : i ∈ A₁ ∪ B₁ := hunion.symm ▸ mem_union_right A₂ hi
        have hnotA : i ∉ A₁ := hA.symm ▸ Finset.disjoint_right.mp hs₂.1 hi
        exact (mem_union.mp hu).resolve_left hnotA
    exact Prod.ext hA hB
  have hcontra : ∀ {X₁ Y₁ X₂ Y₂ : Finset (Fin n)},
      IsSplitDerangement X₁ Y₁ σ → IsSplitDerangement X₂ Y₂ σ →
      GoodPair X₁ Y₁ σ p → GoodPair X₂ Y₂ σ p →
      ∀ i ∈ X₁, i ∉ X₂ → False := by
    intro X₁ Y₁ X₂ Y₂ h1 h2 g1 g2 i hiX1 hiX2
    have hiU : i ∈ X₂ ∪ Y₂ :=
      (isSplitDerangement_ne_iff h2 i).mp ((isSplitDerangement_ne_iff h1 i).mpr
        (mem_union_left Y₁ hiX1))
    have hiY2 : i ∈ Y₂ := (mem_union.mp hiU).resolve_left hiX2
    have hf1 := g1.2 i
    unfold GoodF at hf1; rw [ite_eq_left hiX1] at hf1
    have hf2 := g2.2 i
    unfold GoodF at hf2; rw [ite_eq_right hiX2, ite_eq_left hiY2] at hf2
    exact lt_asymm hf1.1 hf2.1
  by_cases hsub : A₁ ⊆ A₂
  · have hssub : A₁ ⊂ A₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hAne⟩
    obtain ⟨i, hiA2, hiA1⟩ := Finset.exists_of_ssubset hssub
    exact hcontra hs₂ hs₁ hp₂ hp₁ i hiA2 hiA1
  · rw [Finset.not_subset] at hsub
    obtain ⟨i, hiA1, hiA2⟩ := hsub
    exact hcontra hs₁ hs₂ hp₁ hp₂ i hiA1 hiA2

lemma continuous_A0 {n : ℕ} (j : Fin n) : Continuous (fun x : Fin n → ℝ ↦ A0 x j) := by
  have heq : (fun x : Fin n → ℝ ↦ A0 x j) = fun x ↦
      (∑ τ : Equiv.Perm (Fin n), ∏ i ∈ Finset.univ.erase j, if τ i < τ j then 1 - x i else 1) /
        (n.factorial : ℝ) := by
    ext x; exact (worker_expectation_unmoved j x).symm
  rw [heq]
  refine Continuous.div_const (continuous_finsetSum _ fun τ _ ↦
    continuous_finsetProd _ fun i _ ↦ ?_) _
  split_ifs
  · exact continuous_const.sub (continuous_apply i)
  · exact continuous_const

lemma continuous_A1 {n : ℕ} (j : Fin n) : Continuous (fun x : Fin n → ℝ ↦ A1 x j) := by
  have heq : (fun x : Fin n → ℝ ↦ A1 x j) = fun x ↦
      ∑ T ∈ (Finset.univ.erase j).powerset,
        (∏ i ∈ T, (-x i)) * ∫ t in (0 : ℝ)..1, t ^ (T.card + 1) := by
    ext x
    unfold A1
    have hpoly : ∀ t : ℝ,
        t * ∏ i ∈ Finset.univ.erase j, (1 - x i * t) =
          ∑ T ∈ (Finset.univ.erase j).powerset, (∏ i ∈ T, (-x i)) * t ^ (T.card + 1) := by
      intro t
      have h1 : ∀ i ∈ Finset.univ.erase j, 1 - x i * t = (-x i * t) + 1 := fun i _ ↦ by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, pow_succ']
      ring
    simp_rw [hpoly]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun T _ ↦ ?_
      exact intervalIntegral.integral_const_mul _ _
    · intro T _
      apply Continuous.intervalIntegrable
      fun_prop
  rw [heq]
  exact continuous_finsetSum _ fun T _ ↦
    (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).neg).mul continuous_const

open Classical in
lemma prob_goodPair_ge_Jval {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (hs : IsSplitDerangement A B σ) :
    Jval (A ∪ B) ≤
      (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ GoodPair A B σ p)).card : ℝ) /
        (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
  classical
  have hcard_sum :
      (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ GoodPair A B σ p)).card : ℝ) =
        ∑ p : StableMarriage.Unbalanced.Profile n (n + 1),
          if GoodPair A B σ p then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [hcard_sum, sum_profile, card_profile]
  have hBpair_not_i : ∀ w i, i.castSucc ∉ Bpair B σ w i := by
    intro w i hmem
    rcases mem_insert.mp hmem with hlast | himg
    · exact Fin.castSucc_ne_last i hlast
    · rcases mem_image.mp himg with ⟨j, hj, hjeq⟩
      have hji : j = i := Fin.castSucc_injective n hjeq
      exact (mem_erase.mp (mem_of_mem_erase (mem_filter.mp hj).1)).1 hji
  have hBpair_not_σ : ∀ w i, (σ i).castSucc ∉ Bpair B σ w i := by
    intro w i hmem
    rcases mem_insert.mp hmem with hlast | himg
    · exact Fin.castSucc_ne_last (σ i) hlast
    · rcases mem_image.mp himg with ⟨j, hj, hjeq⟩
      have hjσ : j = σ i := Fin.castSucc_injective n hjeq
      exact (mem_erase.mp (mem_filter.mp hj).1).1 hjσ
  have hBpair_card : ∀ w i,
      (Bpair B σ w i).card =
        1 + (((Finset.univ.erase i).erase (σ i)).filter
          (fun j ↦ w j.castSucc i < w j.castSucc (worstFirm B σ j))).card := by
    intro w i
    unfold Bpair
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
    · omega
    · intro hmem
      rcases mem_image.mp hmem with ⟨j, _, hj⟩
      exact Fin.castSucc_ne_last j hj
  have hinner : ∀ w : Fin (n + 1) → Equiv.Perm (Fin n),
      (∑ r : Fin n → Equiv.Perm (Fin (n + 1)),
          if GoodPair A B σ ⟨r, w⟩ then (1 : ℝ) else 0) /
        (((n + 1).factorial : ℝ) ^ n) =
      (if GoodW A B σ w then (1 : ℝ) else 0) *
        ∫ x in unitCube n,
          (∏ i ∈ A ∪ B, x i) * (∏ i : Fin n, (1 - x i)) *
            ∏ j : Fin n, ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1 := by
    intro w
    by_cases hw : GoodW A B σ w
    · rw [ite_eq_left hw, one_mul]
      have hfact_r :
          (∑ r : Fin n → Equiv.Perm (Fin (n + 1)),
              if GoodPair A B σ ⟨r, w⟩ then (1 : ℝ) else 0) =
            ∏ i : Fin n,
              (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
                (fun π ↦ GoodF A B σ w i π)).card : ℝ) := by
        have hterm : ∀ r : Fin n → Equiv.Perm (Fin (n + 1)),
            (if GoodPair A B σ ⟨r, w⟩ then (1 : ℝ) else 0) =
              ∏ i : Fin n, if GoodF A B σ w i (r i) then (1 : ℝ) else 0 := by
          intro r
          by_cases h : ∀ i, GoodF A B σ w i (r i)
          · rw [ite_eq_left ⟨hw, h⟩]
            exact (Finset.prod_eq_one fun i _ ↦ ite_eq_left (h i)).symm
          · rw [ite_eq_right (fun hp ↦ h hp.2)]
            push Not at h
            rcases h with ⟨i, hi⟩
            symm
            exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)
        simp_rw [hterm]
        symm
        have hci : ∀ i : Fin n,
            (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
                (fun π ↦ GoodF A B σ w i π)).card : ℝ) =
              ∑ π : Equiv.Perm (Fin (n + 1)), if GoodF A B σ w i π then (1 : ℝ) else 0 :=
          fun i ↦ by simp [Finset.sum_boole]
        simp_rw [hci]
        exact Fintype.prod_sum _
      rw [hfact_r]
      have hpow : (((n + 1).factorial : ℝ) ^ n) =
          ∏ _i : Fin n, ((n + 1).factorial : ℝ) := by simp
      rw [hpow, ← Finset.prod_div_distrib]
      have hstep :
          ∏ i : Fin n,
              (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
                (fun π ↦ GoodF A B σ w i π)).card : ℝ) / ((n + 1).factorial : ℝ) =
            ∏ i : Fin n, ∫ t in (0 : ℝ)..1,
              (if i ∈ A ∪ B then t else 1) * (1 - t) ^ (Bpair B σ w i).card := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hA : i ∈ A
        · have hiU : i ∈ A ∪ B := mem_union_left B hA
          simp only [hiU, ↓reduceIte]
          have hne : i.castSucc ≠ (σ i).castSucc :=
            fun h ↦ (hs.2.1 i hA).2 (Fin.castSucc_injective n h).symm
          have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
              (fun π ↦ GoodF A B σ w i π) =
              Finset.univ.filter (fun π ↦ π i.castSucc < π (σ i).castSucc ∧
                ∀ b ∈ Bpair B σ w i, π (σ i).castSucc < π b) := by
            ext π; simp [GoodF, hA]
          rw [hfilt, card_perm_lt_lt_finset hne (Bpair B σ w i) (hBpair_not_i w i)
            (hBpair_not_σ w i), integral_mul_one_sub_pow]
        · by_cases hB : i ∈ B
          · have hiU : i ∈ A ∪ B := mem_union_right A hB
            simp only [hiU, ↓reduceIte]
            have hne : (σ i).castSucc ≠ i.castSucc :=
              fun h ↦ (hs.2.2.1 i hB).2 (Fin.castSucc_injective n h)
            have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
                (fun π ↦ GoodF A B σ w i π) =
                Finset.univ.filter (fun π ↦ π (σ i).castSucc < π i.castSucc ∧
                  ∀ b ∈ Bpair B σ w i, π i.castSucc < π b) := by
              ext π; simp [GoodF, hA, hB]
            rw [hfilt, card_perm_lt_lt_finset hne (Bpair B σ w i) (hBpair_not_σ w i)
              (hBpair_not_i w i), integral_mul_one_sub_pow]
          · have hiU : i ∉ A ∪ B := by simp [hA, hB]
            simp only [hiU, ↓reduceIte, one_mul]
            have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
                (fun π ↦ GoodF A B σ w i π) =
                Finset.univ.filter (fun π ↦ ∀ b ∈ Bpair B σ w i, π i.castSucc < π b) := by
              ext π; simp [GoodF, hA, hB]
            rw [hfilt, card_perm_lt_finset i.castSucc (Bpair B σ w i) (hBpair_not_i w i),
              integral_one_sub_pow]
      rw [hstep, ← integral_unitCube_prod (fun i t ↦
        (if i ∈ A ∪ B then t else 1) * (1 - t) ^ (Bpair B σ w i).card)]
      congr 1; ext x
      rw [Finset.prod_mul_distrib]
      have hprod_D : (∏ i : Fin n, if i ∈ A ∪ B then x i else 1) = ∏ i ∈ A ∪ B, x i := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext i; simp
      rw [hprod_D, mul_assoc]
      congr 1
      have hpow_i : ∀ i : Fin n,
          (1 - x i) ^ (Bpair B σ w i).card =
            (1 - x i) * ∏ j ∈ (Finset.univ.erase i).erase (σ i),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1 := by
        intro i
        rw [hBpair_card w i, pow_add, pow_one, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const]
      simp_rw [hpow_i]
      rw [Finset.prod_mul_distrib]
      congr 1
      have h1 : ∀ i : Fin n,
          (∏ j ∈ (Finset.univ.erase i).erase (σ i),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) =
            ∏ j : Fin n, if j ≠ i ∧ j ≠ σ i then
              (if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1)
            else 1 := by
        intro i; symm
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext j; simp [and_comm]
      have h2 : ∀ j : Fin n,
          (∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) =
            ∏ i : Fin n, if j ≠ i ∧ j ≠ σ i then
              (if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1)
            else 1 := by
        intro j; symm
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
        constructor
        · rintro ⟨hji, hjσ⟩
          exact ⟨fun heq ↦ hjσ (by rw [heq, Equiv.apply_symm_apply]), hji.symm⟩
        · rintro ⟨hiσ, hij⟩
          exact ⟨hij.symm, fun heq ↦ hiσ (by rw [heq, Equiv.symm_apply_apply])⟩
      simp_rw [h1, h2]
      exact Finset.prod_comm
    · rw [ite_eq_right hw, zero_mul]
      have hzero : ∀ r : Fin n → Equiv.Perm (Fin (n + 1)),
          (if GoodPair A B σ ⟨r, w⟩ then (1 : ℝ) else 0) = 0 :=
        fun r ↦ ite_eq_right (fun hp ↦ hw hp.1)
      simp_rw [hzero]
      simp
  have hcast :
      (((n + 1).factorial ^ n * n.factorial ^ (n + 1) : ℕ) : ℝ) =
        (((n + 1).factorial : ℝ) ^ n) * ((n.factorial : ℝ) ^ (n + 1)) := by
    push_cast; rfl
  rw [hcast, ← div_div, Finset.sum_div]
  simp_rw [hinner]
  have hmul_int : ∀ w : Fin (n + 1) → Equiv.Perm (Fin n),
      (if GoodW A B σ w then (1 : ℝ) else 0) *
        (∫ x in unitCube n,
          (∏ i ∈ A ∪ B, x i) * (∏ i : Fin n, (1 - x i)) *
            ∏ j : Fin n, ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) =
      ∫ x in unitCube n,
        (if GoodW A B σ w then (1 : ℝ) else 0) *
          ((∏ i ∈ A ∪ B, x i) * (∏ i : Fin n, (1 - x i)) *
            ∏ j : Fin n, ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) := by
    intro w; rw [← integral_const_mul]
  simp_rw [hmul_int]
  rw [← integral_finsetSum]
  · rw [← integral_div]
    unfold Jval
    refine setIntegral_mono_on ?_ ?_ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) ?_
    · refine integrableOn_unitCube_of_continuous ?_
      refine Continuous.mul (Continuous.mul (continuous_finsetProd _ fun i _ ↦ continuous_apply i)
        (continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_const.sub (continuous_apply i) : Continuous (fun x : Fin n → ℝ ↦ 1 - x i)))) ?_
      refine continuous_finsetProd Finset.univ (f := fun (j : Fin n) (x : Fin n → ℝ) =>
        if j ∈ A ∪ B then A1 x j else A0 x j) fun j _ ↦ ?_
      split_ifs
      · exact continuous_A1 j
      · exact continuous_A0 j
    · refine Integrable.div_const ?_ _
      refine integrable_finsetSum _ fun w _ ↦ integrableOn_unitCube_of_continuous ?_
      refine continuous_const.mul (Continuous.mul
        (Continuous.mul (continuous_finsetProd _ fun i _ ↦ continuous_apply i)
          (continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_const.sub (continuous_apply i) : Continuous (fun x : Fin n → ℝ ↦ 1 - x i)))) ?_)
      refine continuous_finsetProd (Finset.univ : Finset (Fin n)) fun j _ ↦
        continuous_finsetProd ((Finset.univ.erase j).erase (σ.symm j))
          (f := fun i (x : Fin n → ℝ) =>
            if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1)
          fun i _ ↦ ?_
      split_ifs
      · exact continuous_const.sub (continuous_apply i)
      · exact continuous_const
    · intro x hx
      have hx01 : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 := fun i ↦ hx i (Set.mem_univ i)
      let g : Fin n → Equiv.Perm (Fin n) → ℝ := fun j τ ↦
        (if j ∈ A then (if τ (σ.symm j) < τ j then (1 : ℝ) else 0)
         else if j ∈ B then (if τ j < τ (σ.symm j) then (1 : ℝ) else 0)
         else 1) *
        ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
          if τ i < τ (worstFirm B σ j) then 1 - x i else 1
      have hterm_w : ∀ w : Fin (n + 1) → Equiv.Perm (Fin n),
          (if GoodW A B σ w then (1 : ℝ) else 0) *
            ((∏ i ∈ A ∪ B, x i) * (∏ i : Fin n, (1 - x i)) *
              ∏ j : Fin n, ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
                if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) =
          (∏ i ∈ A ∪ B, x i) * (∏ i : Fin n, (1 - x i)) *
            ∏ j : Fin n, g j (w j.castSucc) := by
        intro w
        have hind : (if GoodW A B σ w then (1 : ℝ) else 0) =
            ∏ j : Fin n,
              if j ∈ A then (if w j.castSucc (σ.symm j) < w j.castSucc j then (1 : ℝ) else 0)
              else if j ∈ B then
                (if w j.castSucc j < w j.castSucc (σ.symm j) then (1 : ℝ) else 0)
              else 1 := by
          by_cases hw : GoodW A B σ w
          · rw [ite_eq_left hw]
            symm
            refine Finset.prod_eq_one fun j _ ↦ ?_
            by_cases hA : j ∈ A
            · rw [ite_eq_left hA, ite_eq_left (hw.1 j hA)]
            · rw [ite_eq_right hA]
              by_cases hB : j ∈ B
              · rw [ite_eq_left hB, ite_eq_left (hw.2 j hB)]
              · rw [ite_eq_right hB]
          · rw [ite_eq_right hw]
            unfold GoodW at hw
            push Not at hw
            symm
            by_cases hA : ∃ j ∈ A, ¬ w j.castSucc (σ.symm j) < w j.castSucc j
            · rcases hA with ⟨j, hjA, hnot⟩
              exact Finset.prod_eq_zero (mem_univ j) (by rw [ite_eq_left hjA, ite_eq_right hnot])
            · push Not at hA
              rcases hw hA with ⟨j, hjB, hnot⟩
              have hjnotA : j ∉ A := Finset.disjoint_right.mp hs.1 hjB
              exact Finset.prod_eq_zero (mem_univ j)
                (by rw [ite_eq_right hjnotA, ite_eq_left hjB, ite_eq_right (not_lt.mpr hnot)])
        rw [hind]
        have hpm : (∏ j : Fin n, g j (w j.castSucc)) =
            (∏ j : Fin n,
              if j ∈ A then (if w j.castSucc (σ.symm j) < w j.castSucc j then (1 : ℝ) else 0)
              else if j ∈ B then
                (if w j.castSucc j < w j.castSucc (σ.symm j) then (1 : ℝ) else 0)
              else 1) *
            (∏ j : Fin n, ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) :=
          Finset.prod_mul_distrib
        rw [hpm]; ring
      simp_rw [hterm_w]
      rw [← Finset.mul_sum, mul_div_assoc]
      have hsplit :
          (∏ j : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
              Fin.lastCases (1 : ℝ) (fun k ↦ g k τ) j) =
            ∑ w : Fin (n + 1) → Equiv.Perm (Fin n), ∏ j : Fin n, g j (w j.castSucc) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Fin.prod_univ_castSucc]; simp
      rw [← hsplit, Fin.prod_univ_castSucc]
      have hlast : (∑ _τ : Equiv.Perm (Fin n), (1 : ℝ)) = (n.factorial : ℝ) := by
        simp [Fintype.card_perm]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hlast, pow_succ]
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [mul_div_mul_right _ _ hnf]
      have hpow_n : ((n.factorial : ℝ) ^ n) = ∏ _k : Fin n, (n.factorial : ℝ) := by simp
      rw [hpow_n, ← Finset.prod_div_distrib]
      unfold integrandJ
      refine mul_le_mul_of_nonneg_left ?_ ?_
      · refine Finset.prod_le_prod₀ ?_ ?_
        · intro j _
          split_ifs
          · refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
            refine mul_nonneg ht.1 (Finset.prod_nonneg fun i _ ↦ ?_)
            have := hx01 i; nlinarith [ht.1, ht.2]
          · refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
            refine Finset.prod_nonneg fun i _ ↦ ?_
            have := hx01 i; nlinarith [ht.1, ht.2]
        · intro j _
          by_cases hA : j ∈ A
          · rw [ite_eq_left (mem_union_left B hA)]
            have hnotB : j ∉ B := Finset.disjoint_left.mp hs.1 hA
            have hne : σ.symm j ≠ j := isSplitDerangement_symm_ne_of_A hs hA
            have hsum_eq : (∑ τ : Equiv.Perm (Fin n), g j τ) / (n.factorial : ℝ) =
                ∫ t in (0 : ℝ)..1,
                  t * ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j), (1 - x i * t) := by
              rw [← worker_expectation_moved hne x]
              congr 1
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              simp [g, hA, worstFirm, hnotB]
            rw [hsum_eq]
            unfold A1
            refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht ↦ ?_
            · apply Continuous.intervalIntegrable
              apply Continuous.mul continuous_id
              exact continuous_finsetProd (Finset.univ.erase j)
                (f := fun i (t : ℝ) => 1 - x i * t) fun i _ => by fun_prop
            · apply Continuous.intervalIntegrable
              apply Continuous.mul continuous_id
              exact continuous_finsetProd ((Finset.univ.erase j).erase (σ.symm j))
                (f := fun i (t : ℝ) => 1 - x i * t) fun i _ => by fun_prop
            · refine mul_le_mul_of_nonneg_left ?_ ht.1
              have hmem : σ.symm j ∈ Finset.univ.erase j := mem_erase.mpr ⟨hne, mem_univ _⟩
              rw [← Finset.mul_prod_erase _ _ hmem]
              have hfac : 1 - x (σ.symm j) * t ≤ 1 := by
                have := (hx01 (σ.symm j)).1; nlinarith [ht.1]
              have hprod_nn : 0 ≤ ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j), (1 - x i * t) :=
                Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
              nlinarith
          · by_cases hB : j ∈ B
            · rw [ite_eq_left (mem_union_right A hB)]
              have hne : j ≠ σ.symm j := (isSplitDerangement_symm_ne_of_B hs hB).symm
              have hsum_eq : (∑ τ : Equiv.Perm (Fin n), g j τ) / (n.factorial : ℝ) =
                  ∫ t in (0 : ℝ)..1,
                    t * ∏ i ∈ (Finset.univ.erase (σ.symm j)).erase j, (1 - x i * t) := by
                rw [← worker_expectation_moved hne x]
                congr 1
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                simp only [g, hA, ↓reduceIte, hB, worstFirm]
                split_ifs <;> simp [Finset.erase_right_comm]
              rw [hsum_eq]
              unfold A1
              refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht ↦ ?_
              · apply Continuous.intervalIntegrable
                apply Continuous.mul continuous_id
                exact continuous_finsetProd (Finset.univ.erase j)
                  (f := fun i (t : ℝ) => 1 - x i * t) fun i _ => by fun_prop
              · apply Continuous.intervalIntegrable
                apply Continuous.mul continuous_id
                exact continuous_finsetProd ((Finset.univ.erase (σ.symm j)).erase j)
                  (f := fun i (t : ℝ) => 1 - x i * t) fun i _ => by fun_prop
              · refine mul_le_mul_of_nonneg_left ?_ ht.1
                have hmem : σ.symm j ∈ Finset.univ.erase j :=
                  mem_erase.mpr ⟨hne.symm, mem_univ _⟩
                rw [← Finset.mul_prod_erase _ _ hmem, Finset.erase_right_comm]
                have hfac : 1 - x (σ.symm j) * t ≤ 1 := by
                  have := (hx01 (σ.symm j)).1; nlinarith [ht.1]
                have hprod_nn :
                    0 ≤ ∏ i ∈ (Finset.univ.erase (σ.symm j)).erase j, (1 - x i * t) :=
                  Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
                nlinarith
            · have hnotU : j ∉ A ∪ B := by simp [hA, hB]
              rw [ite_eq_right hnotU]
              have hfix : σ.symm j = j := isSplitDerangement_symm_eq hs hA hB
              have hsum_eq : (∑ τ : Equiv.Perm (Fin n), g j τ) / (n.factorial : ℝ) = A0 x j := by
                unfold A0
                rw [← worker_expectation_unmoved j x]
                congr 1
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                simp only [g, hA, hB, ↓reduceIte, one_mul, worstFirm, hfix]
                congr 1
                exact Finset.erase_idem
              rw [hsum_eq]
      · exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ le_of_lt (hx01 i).1)
          (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx01 i).2)
  · intro w _
    refine integrableOn_unitCube_of_continuous ?_
    refine continuous_const.mul (Continuous.mul
      (Continuous.mul (continuous_finsetProd _ fun i _ ↦ continuous_apply i)
        (continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_const.sub (continuous_apply i) : Continuous (fun x : Fin n → ℝ ↦ 1 - x i)))) ?_)
    refine continuous_finsetProd (Finset.univ : Finset (Fin n)) fun j _ ↦
        continuous_finsetProd ((Finset.univ.erase j).erase (σ.symm j))
          (f := fun i (x : Fin n → ℝ) =>
            if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1)
          fun i _ ↦ ?_
    split_ifs
    · exact continuous_const.sub (continuous_apply i)
    · exact continuous_const

open Classical in
lemma card_splitDerangements {n : ℕ} (A B : Finset (Fin n)) (hdisj : Disjoint A B) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ IsSplitDerangement A B σ)).card =
      numDerangements A.card * numDerangements B.card := by
  classical
  have h1 : Fintype.card (derangements {i : Fin n // i ∈ A}) = numDerangements A.card := by
    rw [card_derangements_eq_numDerangements, Fintype.card_coe]
  have h2 : Fintype.card (derangements {i : Fin n // i ∈ B}) = numDerangements B.card := by
    rw [card_derangements_eq_numDerangements, Fintype.card_coe]
  rw [← h1, ← h2, ← Fintype.card_prod]
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ IsSplitDerangement A B σ)
  change S.card = _
  rw [← Fintype.card_coe S]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨σ, hσ⟩ ↦
        have hs : IsSplitDerangement A B σ := (mem_filter.mp hσ).2
        (⟨⟨fun x ↦ ⟨σ x.1, (hs.2.1 x.1 x.2).1⟩,
           fun x ↦ ⟨σ.symm x.1, (isSplitDerangement_symm_mem_A_iff hs x.1).mpr x.2⟩,
           fun x ↦ Subtype.ext (σ.symm_apply_apply x.1),
           fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)⟩,
          fun x h ↦ (hs.2.1 x.1 x.2).2 (congrArg Subtype.val h)⟩,
         ⟨⟨fun x ↦ ⟨σ x.1, (hs.2.2.1 x.1 x.2).1⟩,
           fun x ↦ ⟨σ.symm x.1, (isSplitDerangement_symm_mem_B_iff hs x.1).mpr x.2⟩,
           fun x ↦ Subtype.ext (σ.symm_apply_apply x.1),
           fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)⟩,
          fun x h ↦ (hs.2.2.1 x.1 x.2).2 (congrArg Subtype.val h)⟩)
      invFun := fun ⟨⟨σA, hσA⟩, ⟨σB, hσB⟩⟩ ↦
        let e : Equiv.Perm (Fin n) :=
          { toFun := fun i ↦ if hA : i ∈ A then (σA ⟨i, hA⟩).1
                             else if hB : i ∈ B then (σB ⟨i, hB⟩).1 else i
            invFun := fun i ↦ if hA : i ∈ A then (σA.symm ⟨i, hA⟩).1
                              else if hB : i ∈ B then (σB.symm ⟨i, hB⟩).1 else i
            left_inv := fun i ↦ by
              by_cases hA : i ∈ A
              · simp [hA, (σA ⟨i, hA⟩).2]
              · by_cases hB : i ∈ B
                · have hnotA : (σB ⟨i, hB⟩).1 ∉ A :=
                    Finset.disjoint_right.mp hdisj (σB ⟨i, hB⟩).2
                  simp [hA, hB, hnotA, (σB ⟨i, hB⟩).2]
                · simp [hA, hB]
            right_inv := fun i ↦ by
              by_cases hA : i ∈ A
              · simp [hA, (σA.symm ⟨i, hA⟩).2]
              · by_cases hB : i ∈ B
                · have hnotA : (σB.symm ⟨i, hB⟩).1 ∉ A :=
                    Finset.disjoint_right.mp hdisj (σB.symm ⟨i, hB⟩).2
                  simp [hA, hB, hnotA, (σB.symm ⟨i, hB⟩).2]
                · simp [hA, hB] }
        ⟨e, mem_filter.mpr ⟨mem_univ e, hdisj,
          fun i hi ↦ ⟨by simp [e, hi, (σA ⟨i, hi⟩).2],
            fun heq ↦ hσA ⟨i, hi⟩ (Subtype.ext (by simpa [e, hi] using heq))⟩,
          fun i hi ↦
            have hnotA : i ∉ A := Finset.disjoint_right.mp hdisj hi
            ⟨by simp [e, hnotA, hi, (σB ⟨i, hi⟩).2],
             fun heq ↦ hσB ⟨i, hi⟩ (Subtype.ext (by simpa [e, hnotA, hi] using heq))⟩,
          fun i hA hB ↦ by simp [e, hA, hB]⟩⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        have hs : IsSplitDerangement A B σ := (mem_filter.mp hσ).2
        apply Subtype.ext; ext i
        by_cases hA : i ∈ A
        · simp [hA]
        · by_cases hB : i ∈ B
          · simp [hA, hB]
          · simp [hA, hB, hs.2.2.2 i hA hB]
      right_inv := fun ⟨⟨σA, hσA⟩, ⟨σB, hσB⟩⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext; ext ⟨i, hi⟩; simp
        · apply Subtype.ext; ext ⟨i, hi⟩
          have hnotA : i ∉ A := Finset.disjoint_right.mp hdisj hi
          simp [hnotA] }

open Classical in
lemma card_stable_pair_eq_M0 {n : ℕ}
    (μ : StableMarriage.Unbalanced.Matching n (n + 1)) (σ : Equiv.Perm (Fin n)) :
    ∀ e : Equiv.Perm (Fin (n + 1)), μ = (M0 n).trans e.toEmbedding →
      ((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p μ ∧
          StableMarriage.Unbalanced.IsStable p ((Mperm σ).trans e.toEmbedding))).card =
      ((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n) ∧
          StableMarriage.Unbalanced.IsStable p (Mperm σ))).card := by
  intro e rfl
  refine Finset.card_bij (fun p _ ↦ (relabelWorkers e).symm p) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨(isStable_relabelWorkers e ((relabelWorkers e).symm p) (M0 n)).mp (by simpa using hp.1),
      (isStable_relabelWorkers e ((relabelWorkers e).symm p) (Mperm σ)).mp (by simpa using hp.2)⟩
  · intro p₁ _ p₂ _ h; exact (relabelWorkers e).symm.injective h
  · intro p hp
    refine ⟨relabelWorkers e p, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨(isStable_relabelWorkers e p (M0 n)).mpr hp.1,
      (isStable_relabelWorkers e p (Mperm σ)).mpr hp.2⟩

open Classical in
lemma secondMomentNumStableMatchings_ge_sum (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ D : Finset (Fin n), D.card ≤ 2 * (Nat.sqrt n / 4) → f D.card ≤ Jval D) :
    ((n + 1).factorial : ℝ) *
      ∑ a ∈ Finset.Icc 2 (Nat.sqrt n / 4),
        ∑ b ∈ Finset.Icc 2 (Nat.sqrt n / 4),
          ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
            (numDerangements a : ℝ) * (numDerangements b : ℝ)) * f (a + b) ≤
      StableMarriage.Unbalanced.secondMomentNumStableMatchings n (n + 1) := by
  classical
  rw [StableMarriage.Unbalanced.secondMomentNumStableMatchings, integral_uniformProfile]
  have hsum2 :
      ∑ p : StableMarriage.Unbalanced.Profile n (n + 1),
          (StableMarriage.Unbalanced.numStableMatchings p : ℝ) ^ 2 =
        ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
          ∑ ν : StableMarriage.Unbalanced.Matching n (n + 1),
            (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
              (fun p ↦ StableMarriage.Unbalanced.IsStable p μ ∧
                StableMarriage.Unbalanced.IsStable p ν)).card : ℝ) := by
    have hsq : ∀ p : StableMarriage.Unbalanced.Profile n (n + 1),
        (StableMarriage.Unbalanced.numStableMatchings p : ℝ) ^ 2 =
          ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
            ∑ ν : StableMarriage.Unbalanced.Matching n (n + 1),
              if StableMarriage.Unbalanced.IsStable p μ ∧
                StableMarriage.Unbalanced.IsStable p ν then (1 : ℝ) else 0 := by
      intro p
      have hnum : (StableMarriage.Unbalanced.numStableMatchings p : ℝ) =
          ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
            if StableMarriage.Unbalanced.IsStable p μ then (1 : ℝ) else 0 := by
        simp only [StableMarriage.Unbalanced.numStableMatchings, Fintype.card_subtype,
          Finset.sum_boole]
      rw [sq, hnum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      split_ifs <;> simp_all
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp [Finset.sum_boole]
  rw [hsum2, Finset.sum_div]
  have hper_μ : ∀ μ : StableMarriage.Unbalanced.Matching n (n + 1),
      ∑ σ : Equiv.Perm (Fin n),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n) ∧
              StableMarriage.Unbalanced.IsStable p (Mperm σ))).card : ℝ) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) ≤
        (∑ ν : StableMarriage.Unbalanced.Matching n (n + 1),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ StableMarriage.Unbalanced.IsStable p μ ∧
              StableMarriage.Unbalanced.IsStable p ν)).card : ℝ)) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
    intro μ
    obtain ⟨e, he⟩ := exists_perm_comp_M0 μ
    rw [Finset.sum_div]
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s :=
      Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ (Mperm σ).trans e.toEmbedding))
      (fun ν ↦ by positivity))
    rw [Finset.sum_image]
    · refine le_of_eq (Finset.sum_congr rfl fun σ _ ↦ ?_)
      rw [card_stable_pair_eq_M0 μ σ e he.symm]
    · intro σ₁ _ σ₂ _ h
      apply Equiv.ext; intro i
      have hi := congrFun (congrArg DFunLike.coe h) i
      exact Fin.castSucc_injective n (e.injective hi)
  have hstep1 :
      ((n + 1).factorial : ℝ) *
        ∑ σ : Equiv.Perm (Fin n),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n) ∧
              StableMarriage.Unbalanced.IsStable p (Mperm σ))).card : ℝ) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) ≤
      ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
        (∑ ν : StableMarriage.Unbalanced.Matching n (n + 1),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ StableMarriage.Unbalanced.IsStable p μ ∧
              StableMarriage.Unbalanced.IsStable p ν)).card : ℝ)) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
    calc ((n + 1).factorial : ℝ) * _
        = ∑ _μ : StableMarriage.Unbalanced.Matching n (n + 1),
            ∑ σ : Equiv.Perm (Fin n),
              (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
                (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n) ∧
                  StableMarriage.Unbalanced.IsStable p (Mperm σ))).card : ℝ) /
                (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_matching_succ]
      _ ≤ _ := Finset.sum_le_sum fun μ _ ↦ hper_μ μ
  refine le_trans ?_ hstep1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.Icc 2 (Nat.sqrt n / 4)).biUnion fun a ↦
      (Finset.Icc 2 (Nat.sqrt n / 4)).biUnion fun b ↦
        (Finset.univ.powersetCard a).biUnion fun A ↦
          ((Finset.univ \ A).powersetCard b).image fun B ↦ (A, B)
  have hσ_lb : ∀ σ : Equiv.Perm (Fin n),
      ∑ ab ∈ pairs.filter (fun ab ↦ IsSplitDerangement ab.1 ab.2 σ),
        (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ GoodPair ab.1 ab.2 σ p)).card : ℝ) /
          (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) ≤
      (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n) ∧
          StableMarriage.Unbalanced.IsStable p (Mperm σ))).card : ℝ) /
        (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
    intro σ
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_cast
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun p hp ↦ ?_
      rcases Finset.mem_biUnion.mp hp with ⟨ab, hab, hpab⟩
      rw [mem_filter] at hab hpab ⊢
      exact ⟨mem_univ p, goodPair_imp_isStable hab.2 hpab.2⟩
    · intro ab₁ hab₁ ab₂ hab₂ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact goodPair_disjoint (mem_filter.mp hab₁).2 (mem_filter.mp hab₂).2 hne p
        ⟨(mem_filter.mp hp1).2, (mem_filter.mp hp2).2⟩
  refine le_trans ?_ (Finset.sum_le_sum fun σ _ ↦ hσ_lb σ)
  have hswap_ab :
      (∑ σ : Equiv.Perm (Fin n),
        ∑ ab ∈ pairs.filter (fun ab ↦ IsSplitDerangement ab.1 ab.2 σ),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ GoodPair ab.1 ab.2 σ p)).card : ℝ) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ)) =
      ∑ ab ∈ pairs,
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ IsSplitDerangement ab.1 ab.2 σ),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ GoodPair ab.1 ab.2 σ p)).card : ℝ) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap_ab]
  have hpairs_lb :
      ∑ ab ∈ pairs,
        (numDerangements ab.1.card : ℝ) * (numDerangements ab.2.card : ℝ) *
          f (ab.1.card + ab.2.card) ≤
      ∑ ab ∈ pairs,
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ IsSplitDerangement ab.1 ab.2 σ),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ GoodPair ab.1 ab.2 σ p)).card : ℝ) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
    refine Finset.sum_le_sum fun ab hab ↦ ?_
    have hab_props : Disjoint ab.1 ab.2 ∧ ab.1.card + ab.2.card ≤ 2 * (Nat.sqrt n / 4) := by
      rcases Finset.mem_biUnion.mp hab with ⟨a, ha, hab⟩
      rcases Finset.mem_biUnion.mp hab with ⟨b, hb, hab⟩
      rcases Finset.mem_biUnion.mp hab with ⟨A, hA, hab⟩
      rcases mem_image.mp hab with ⟨B, hB, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [Finset.mem_powersetCard] at hA hB
      rw [Finset.mem_Icc] at ha hb
      refine ⟨Finset.disjoint_left.mpr fun x hxA hxB ↦ (mem_sdiff.mp (hB.1 hxB)).2 hxA, by omega⟩
    have hcard_u : (ab.1 ∪ ab.2).card = ab.1.card + ab.2.card :=
      Finset.card_union_of_disjoint hab_props.1
    have hJ : f (ab.1.card + ab.2.card) ≤ Jval (ab.1 ∪ ab.2) :=
      hcard_u ▸ hf (ab.1 ∪ ab.2) (hcard_u.symm ▸ hab_props.2)
    calc (numDerangements ab.1.card : ℝ) * (numDerangements ab.2.card : ℝ) *
            f (ab.1.card + ab.2.card)
        = (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ ↦ IsSplitDerangement ab.1 ab.2 σ)).card : ℝ) * f (ab.1.card + ab.2.card) := by
          rw [card_splitDerangements ab.1 ab.2 hab_props.1]; push_cast; rfl
      _ = ∑ _σ ∈ Finset.univ.filter (fun σ ↦ IsSplitDerangement ab.1 ab.2 σ),
            f (ab.1.card + ab.2.card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun σ hσ ↦
          le_trans hJ (prob_goodPair_ge_Jval (mem_filter.mp hσ).2)
  refine le_trans ?_ hpairs_lb
  refine le_of_eq ?_
  symm
  dsimp only [pairs]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.sum_biUnion]
      · have hconstA : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            ∑ ab ∈ ((Finset.univ \ A).powersetCard b).image (fun B ↦ (A, B)),
              (numDerangements ab.1.card : ℝ) * (numDerangements ab.2.card : ℝ) *
                f (ab.1.card + ab.2.card) =
            ((n - a).choose b : ℝ) *
              ((numDerangements a : ℝ) * (numDerangements b : ℝ) * f (a + b)) := by
          intro A hA
          rw [Finset.sum_image (fun B₁ _ B₂ _ h ↦ (Prod.mk.inj h).2)]
          have hAc : A.card = a := (Finset.mem_powersetCard.mp hA).2
          have hterm : ∀ B ∈ (Finset.univ \ A).powersetCard b,
              (numDerangements A.card : ℝ) * (numDerangements B.card : ℝ) *
                f (A.card + B.card) =
              (numDerangements a : ℝ) * (numDerangements b : ℝ) * f (a + b) := by
            intro B hB
            rw [hAc, (Finset.mem_powersetCard.mp hB).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
            Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
            Finset.card_univ, Fintype.card_fin, hAc]
        rw [Finset.sum_congr rfl hconstA, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        ring
      · intro A₁ _ A₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro ab h1 h2
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    · intro b₁ _ b₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro ab h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨A₁, _, h1⟩
      rcases mem_image.mp h1 with ⟨B₁, hB1, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨A₂, _, h2⟩
      rcases mem_image.mp h2 with ⟨B₂, hB2, heq⟩
      have hBeq : B₂ = B₁ := (Prod.mk.inj heq).2
      have hb1 : B₁.card = b₁ := (Finset.mem_powersetCard.mp hB1).2
      have hb2 : B₂.card = b₂ := (Finset.mem_powersetCard.mp hB2).2
      exact hne (by rw [← hb1, ← hBeq, hb2])
  · intro a₁ _ a₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro ab h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1⟩
    rcases Finset.mem_biUnion.mp h1 with ⟨A₁, hA1, h1⟩
    rcases mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨A₂, hA2, h2⟩
    rcases mem_image.mp h2 with ⟨_, _, heq⟩
    have hAeq : A₂ = A₁ := (Prod.mk.inj heq).1
    have ha1 : A₁.card = a₁ := (Finset.mem_powersetCard.mp hA1).2
    have ha2 : A₂.card = a₂ := (Finset.mem_powersetCard.mp hA2).2
    exact hne (by rw [← ha1, ← hAeq, ha2])

end StableMarketCounterexample
