import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common

open Finset BigOperators

namespace BettinChandee

noncomputable def phaseBC (b m n a : ℕ) (ϑ : ℤ) (lam : ℝ) : ℝ :=
  (((ϑ * (a : ℤ) * (invVal m (b * n) : ℤ) : ℤ) : ℝ) / ((b * n : ℕ) : ℝ)) +
    lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n : ℕ) : ℝ))

noncomputable def phaseDiff (b m n₁ n₂ a₁ a₂ : ℕ) (ϑ : ℤ) (lam : ℝ) : ℝ :=
  phaseBC b m n₁ a₁ ϑ lam - phaseBC b m n₂ a₂ ϑ lam

lemma eC_phaseBC_mul_conj (b m n₁ n₂ a₁ a₂ : ℕ) (ϑ : ℤ) (lam : ℝ) :
    eC (phaseBC b m n₁ a₁ ϑ lam) * starRingEnd ℂ (eC (phaseBC b m n₂ a₂ ϑ lam)) =
      eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam) := by
  rw [star_eC, ← eC_add, ← sub_eq_add_neg]
  rfl

def primeDyadic (L : ℕ) : Finset ℕ :=
  (Finset.Ioo L (2 * L)).filter Nat.Prime

def IsAmpSet (L : ℕ) (Lset : Finset ℕ) : Prop :=
  1 ≤ L ∧ (∀ ℓ ∈ Lset, L ≤ ℓ ∧ ℓ ≤ 2 * L ∧ (ℓ = 1 ∨ ℓ.Prime))

lemma isAmpSet_primeDyadic {L : ℕ} (hL : 1 ≤ L) : IsAmpSet L (primeDyadic L) := by
  refine ⟨hL, fun ℓ hℓ => ?_⟩
  obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hℓ
  obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hI
  exact ⟨by omega, by omega, Or.inr hp⟩

lemma isAmpSet_singleton_one : IsAmpSet 1 ({1} : Finset ℕ) := by
  refine ⟨le_rfl, fun ℓ hℓ => ?_⟩
  have h1 : ℓ = 1 := Finset.mem_singleton.mp hℓ
  subst h1
  exact ⟨le_rfl, by omega, Or.inl rfl⟩

lemma isAmpSet_pos {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset) {ℓ : ℕ} (hℓ : ℓ ∈ Lset) :
    1 ≤ ℓ := by
  have := hA.1
  have := (hA.2 ℓ hℓ).1
  omega

lemma isAmpSet_eq_or_coprime {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {ℓ₁ ℓ₂ : ℕ} (h1 : ℓ₁ ∈ Lset) (h2 : ℓ₂ ∈ Lset) :
    ℓ₁ = ℓ₂ ∨ Nat.Coprime ℓ₁ ℓ₂ := by
  rcases (hA.2 ℓ₁ h1).2.2 with rfl | hp1
  · exact Or.inr (Nat.coprime_one_left _)
  · rcases (hA.2 ℓ₂ h2).2.2 with rfl | hp2
    · exact Or.inr (Nat.coprime_one_right _)
    · by_cases heq : ℓ₁ = ℓ₂
      · exact Or.inl heq
      · exact Or.inr ((Nat.coprime_primes hp1 hp2).mpr heq)

lemma isAmpSet_card_le {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset) :
    Lset.card ≤ 2 * L := by
  have hsub : Lset ⊆ Finset.Icc 1 (2 * L) := fun ℓ hℓ =>
    Finset.mem_Icc.mpr ⟨isAmpSet_pos hA hℓ, (hA.2 ℓ hℓ).2.1⟩
  exact (Finset.card_le_card hsub).trans (by simp)

def IsSquarefreeSupport (b : ℕ) (ϑ : ℤ) (β : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, β n ≠ 0 → Squarefree n ∧ Nat.Coprime n b ∧ Nat.Coprime n ϑ.natAbs

noncomputable def sumAmpD (b : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) : ℂ :=
  ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b),
    ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
    ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
    ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
    ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
      ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m]),
    ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)

noncomputable def sumDb (b : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) : ℂ :=
  ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b),
    ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
    ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
    ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
    ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
      ℓ₁ * n₁ = ℓ₂ * n₂),
    ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)

noncomputable def sumOb (b : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) : ℂ :=
  ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b),
    ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
    ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
    ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
    ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
      ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m] ∧ ℓ₁ * n₁ ≠ ℓ₂ * n₂),
    ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)

lemma sumAmpD_eq_add (b : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) :
    sumAmpD b M N A Lset ϑ lam β ν =
      sumDb b M N A Lset ϑ lam β ν + sumOb b M N A Lset ϑ lam β ν := by
  unfold sumAmpD sumDb sumOb
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ℓ₁ _ =>
    Finset.sum_congr rfl fun ℓ₂ _ => Finset.sum_congr rfl fun n₁ _ => ?_
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n₂
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hn, hcop, hmod⟩
      by_cases heq : ℓ₁ * n₁ = ℓ₂ * n₂
      · exact Or.inl ⟨hn, hcop, heq⟩
      · exact Or.inr ⟨hn, hcop, hmod, heq⟩
    · rintro (⟨hn, hcop, heq⟩ | ⟨hn, hcop, hmod, _⟩)
      · exact ⟨hn, hcop, heq ▸ Nat.ModEq.rfl⟩
      · exact ⟨hn, hcop, hmod⟩
  · rw [Finset.disjoint_left]
    intro n₂ h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2

noncomputable def sumEb (b η : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) : ℂ :=
  ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b ∧ η ∣ m),
    ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
    ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ),
    ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
    ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
      ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m] ∧ ℓ₁ * n₁ ≠ ℓ₂ * n₂),
    ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)

noncomputable def sumEStar (b : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) : ℂ :=
  ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b),
    ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
    ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs) ∧ ¬ Nat.Coprime ℓ₁ ℓ),
    ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
    ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
      ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m] ∧ ℓ₁ * n₁ ≠ ℓ₂ * n₂),
    ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)

lemma sumOb_eq_sumEb_add_sumEStar (b : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) :
    sumOb b M N A Lset ϑ lam β ν =
      sumEb b 1 M N A Lset ϑ lam β ν + sumEStar b M N A Lset ϑ lam β ν := by
  unfold sumOb sumEb sumEStar
  have hm1 : (dyadic M).filter (fun m => Nat.Coprime m b ∧ 1 ∣ m) =
      (dyadic M).filter (fun m => Nat.Coprime m b) := by
    ext m; simp
  rw [hm1]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ℓ₁ _ => ?_
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ℓ₂
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro ℓ₂ h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2

lemma sumEStar_eq_sum_sub (b : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) (hprime : ∀ ℓ ∈ Lset, ℓ.Prime) :
    sumEStar b M N A Lset ϑ lam β ν =
      ∑ ℓ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs)),
        (sumEb b 1 M N A {1} ϑ lam β ν - sumEb b ℓ M N A {1} ϑ lam β ν) := by
  unfold sumEStar sumEb
  have h1 : ∀ m : ℕ,
      ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
      ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs) ∧ ¬ Nat.Coprime ℓ₁ ℓ),
      ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
      ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
        ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m] ∧ ℓ₁ * n₁ ≠ ℓ₂ * n₂),
      ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
        β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam) =
      ∑ ℓ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs)),
        if Nat.Coprime ℓ m then
          ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
          ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
            n₁ ≡ n₂ [MOD m] ∧ n₁ ≠ n₂),
          ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
            β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)
        else 0 := by
    intro m
    rw [← Finset.sum_filter]
    have hfilt : (Lset.filter (fun ℓ => Nat.Coprime ℓ (b * ϑ.natAbs))).filter (fun ℓ => Nat.Coprime ℓ m) =
        Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)) := by
      ext ℓ
      simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
      tauto
    rw [hfilt]
    refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ => ?_
    have hp1 : ℓ₁.Prime := hprime ℓ₁ (Finset.mem_filter.mp hℓ₁).1
    have hcop1 : Nat.Coprime ℓ₁ m :=
      ((Finset.mem_filter.mp hℓ₁).2.coprime_mul_right_right).coprime_mul_right_right
    have hsing : Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs) ∧ ¬ Nat.Coprime ℓ₁ ℓ) = {ℓ₁} := by
      ext ℓ₂
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hℓ₂, _, hnc⟩
        have hp2 := hprime ℓ₂ hℓ₂
        by_contra hne
        exact hnc ((Nat.coprime_primes hp1 hp2).mpr (Ne.symm hne))
      · rintro rfl
        refine ⟨(Finset.mem_filter.mp hℓ₁).1, (Finset.mem_filter.mp hℓ₁).2, ?_⟩
        rw [Nat.coprime_self]
        exact hp1.ne_one
    rw [hsing, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n₂
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hmod, hne⟩
      exact ⟨Nat.ModEq.cancel_left_of_coprime hcop1.symm hmod, fun heq => hne (by rw [heq])⟩
    · rintro ⟨hmod, hne⟩
      exact ⟨hmod.mul_left ℓ₁, fun heq => hne (Nat.eq_of_mul_eq_mul_left hp1.pos heq)⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hp : ℓ.Prime := hprime ℓ (Finset.mem_filter.mp hℓ).1
  have hsing1 : ∀ m : ℕ, ({1} : Finset ℕ).filter (fun x => Nat.Coprime x (m * b * ϑ.natAbs)) = {1} := by
    intro m; ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.left, fun h => ⟨h, by rw [h]; exact Nat.coprime_one_left _⟩⟩
  have hsing2 : ∀ m : ℕ, ({1} : Finset ℕ).filter (fun x => Nat.Coprime x (m * b * ϑ.natAbs) ∧ Nat.Coprime 1 x) = {1} := by
    intro m; ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.left, fun h => ⟨h, by rw [h]; exact Nat.coprime_one_left _, by rw [h]; exact Nat.coprime_one_left _⟩⟩
  simp_rw [hsing1, Finset.sum_singleton, hsing2, Finset.sum_singleton, one_mul]
  have hm1 : (dyadic M).filter (fun m => Nat.Coprime m b ∧ 1 ∣ m) =
      (dyadic M).filter (fun m => Nat.Coprime m b) := by
    ext m; simp
  rw [hm1]
  set G : ℕ → ℂ := fun m =>
    ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
    ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
      n₁ ≡ n₂ [MOD m] ∧ n₁ ≠ n₂),
    ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)
  have hsplit : ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b), G m =
      (∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b), if Nat.Coprime ℓ m then G m else 0) +
      ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b ∧ ℓ ∣ m), G m := by
    rw [← Finset.sum_filter, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hm, hcb⟩
        by_cases hd : ℓ ∣ m
        · exact Or.inr ⟨hm, hcb, hd⟩
        · exact Or.inl ⟨⟨hm, hcb⟩, (hp.coprime_iff_not_dvd).mpr hd⟩
      · rintro (⟨⟨hm, hcb⟩, _⟩ | ⟨hm, hcb, _⟩) <;> exact ⟨hm, hcb⟩
    · rw [Finset.disjoint_left]
      intro m h1 h2
      have hcop := (Finset.mem_filter.mp h1).2
      have hd := (Finset.mem_filter.mp h2).2.2
      exact (hp.coprime_iff_not_dvd).mp hcop hd
  exact eq_sub_of_add_eq hsplit.symm

noncomputable def sumSb (b η : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) : ℂ :=
  ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b ∧ η ∣ m),
    ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
    ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ),
    ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
    ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
      ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m] ∧ ℓ₁ * n₁ ≠ ℓ₂ * n₂ ∧
      Nat.Coprime (n₁ / Nat.gcd (ℓ₁ * ℓ₂) n₁) (n₂ / Nat.gcd (ℓ₁ * ℓ₂) n₂)),
    ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)

noncomputable def sumSStar (b η : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) : ℂ :=
  ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b ∧ η ∣ m),
    ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
    ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ),
    ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
    ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
      ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m] ∧ ℓ₁ * n₁ ≠ ℓ₂ * n₂ ∧
      ¬ Nat.Coprime (n₁ / Nat.gcd (ℓ₁ * ℓ₂) n₁) (n₂ / Nat.gcd (ℓ₁ * ℓ₂) n₂)),
    ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b m n₁ n₂ a₁ a₂ ϑ lam)

lemma sumEb_eq_sumSb_add_sumSStar (b η : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) :
    sumEb b η M N A Lset ϑ lam β ν =
      sumSb b η M N A Lset ϑ lam β ν + sumSStar b η M N A Lset ϑ lam β ν := by
  unfold sumEb sumSb sumSStar
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ℓ₁ _ =>
    Finset.sum_congr rfl fun ℓ₂ _ => Finset.sum_congr rfl fun n₁ _ => ?_
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n₂; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  · rw [Finset.disjoint_left]
    intro n₂ h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2.2 (Finset.mem_filter.mp h1).2.2.2.2

lemma mem_dyadic_iff {X : ℝ} (hX : 0 ≤ X) {n : ℕ} :
    n ∈ dyadic X ↔ X / 2 < (n : ℝ) ∧ (n : ℝ) ≤ X := by
  unfold dyadic
  rw [Finset.mem_Ioc, Nat.le_floor_iff hX]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have hlt : X / 2 < (⌊X / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (X / 2)
    have hge : ((⌊X / 2⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    push_cast at hge
    linarith
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.floor_lt (by positivity)).mpr h1, h2⟩

lemma mul_mem_dyadic_iff {N : ℝ} (hN : 0 ≤ N) {μ h : ℕ} (hμ : 1 ≤ μ) :
    μ * h ∈ dyadic N ↔ h ∈ dyadic (N / (μ : ℝ)) := by
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ
  rw [mem_dyadic_iff hN, mem_dyadic_iff (div_nonneg hN hμ_pos.le)]
  push_cast
  rw [div_div, mul_comm (μ : ℝ) 2, ← div_div, div_lt_iff₀ hμ_pos, le_div_iff₀ hμ_pos]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

lemma squarefree_coprime_of_mul {a b : ℕ} (h : Squarefree (a * b)) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := hpg.trans (Nat.gcd_dvd_right a b)
  exact hp.ne_one (Nat.isUnit_iff.mp (h p (mul_dvd_mul hpa hpb)))

lemma squarefree_div_gcd_coprime {k n : ℕ} (hsq : Squarefree n) :
    Nat.Coprime k (n / Nat.gcd k n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpk : p ∣ k := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpq : p ∣ n / Nat.gcd k n := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpn : p ∣ n := hpq.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n))
  have hpgcd : p ∣ Nat.gcd k n := Nat.dvd_gcd hpk hpn
  have hmul : p * p ∣ Nat.gcd k n * (n / Nat.gcd k n) := mul_dvd_mul hpgcd hpq
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right k n)] at hmul
  exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hmul))

private lemma coprime_mul_div_gcd {k μ h : ℕ} (hcop : Nat.Coprime k μ) :
    (μ * h) / Nat.gcd k (μ * h) = μ * (h / Nat.gcd k h) := by
  rw [Nat.gcd_comm k (μ * h), Nat.Coprime.gcd_mul_left_cancel h hcop.symm, Nat.gcd_comm]
  exact Nat.mul_div_assoc μ (Nat.gcd_dvd_right k h)

lemma sumSStar_eq_sum_sumSb (b η : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) (hN : 0 ≤ N) (hsupp : IsSquarefreeSupport b ϑ β) :
    sumSStar b η M N A Lset ϑ lam β ν =
      ∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
        sumSb (b * μ) η M (N / (μ : ℝ)) A Lset ϑ lam (fun h => β (μ * h)) ν := by
  classical
  unfold sumSStar sumSb
  let F : ℕ → ℕ → ℕ → ℕ → ℂ := fun b' m n₁ n₂ =>
    ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
      β n₁ * ν a₁ * starRingEnd ℂ (β n₂ * ν a₂) * eC (phaseDiff b' m n₁ n₂ a₁ a₂ ϑ lam)
  have hF_assoc : ∀ μ m h₁ h₂,
      ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
        β (μ * h₁) * ν a₁ * starRingEnd ℂ (β (μ * h₂) * ν a₂) *
          eC (phaseDiff (b * μ) m h₁ h₂ a₁ a₂ ϑ lam) =
      F b m (μ * h₁) (μ * h₂) := by
    intro μ m h₁ h₂
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    have hp : phaseDiff (b * μ) m h₁ h₂ a₁ a₂ ϑ lam = phaseDiff b m (μ * h₁) (μ * h₂) a₁ a₂ ϑ lam := by
      unfold phaseDiff phaseBC; simp only [mul_assoc]
    rw [hp]
  have hrew_rhs : ∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
        ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (b * μ) ∧ η ∣ m),
        ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * (b * μ) * ϑ.natAbs)),
        ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * (b * μ) * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ),
        ∑ h₁ ∈ (dyadic (N / (μ : ℝ))).filter (fun h => Nat.Coprime h (m * (b * μ) * ϑ.natAbs)),
        ∑ h₂ ∈ (dyadic (N / (μ : ℝ))).filter (fun h₂ => Nat.Coprime h₂ (m * (b * μ) * ϑ.natAbs) ∧
          ℓ₁ * h₁ ≡ ℓ₂ * h₂ [MOD m] ∧ ℓ₁ * h₁ ≠ ℓ₂ * h₂ ∧
          Nat.Coprime (h₁ / Nat.gcd (ℓ₁ * ℓ₂) h₁) (h₂ / Nat.gcd (ℓ₁ * ℓ₂) h₂)),
        ∑ a₁ ∈ dyadic A, ∑ a₂ ∈ dyadic A,
          β (μ * h₁) * ν a₁ * starRingEnd ℂ (β (μ * h₂) * ν a₂) *
            eC (phaseDiff (b * μ) m h₁ h₂ a₁ a₂ ϑ lam) =
      ∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
        ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (b * μ) ∧ η ∣ m),
        ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * (b * μ) * ϑ.natAbs)),
        ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * (b * μ) * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ),
        ∑ h₁ ∈ (dyadic (N / (μ : ℝ))).filter (fun h => Nat.Coprime h (m * (b * μ) * ϑ.natAbs)),
        ∑ h₂ ∈ (dyadic (N / (μ : ℝ))).filter (fun h₂ => Nat.Coprime h₂ (m * (b * μ) * ϑ.natAbs) ∧
          ℓ₁ * h₁ ≡ ℓ₂ * h₂ [MOD m] ∧ ℓ₁ * h₁ ≠ ℓ₂ * h₂ ∧
          Nat.Coprime (h₁ / Nat.gcd (ℓ₁ * ℓ₂) h₁) (h₂ / Nat.gcd (ℓ₁ * ℓ₂) h₂)),
        F b m (μ * h₁) (μ * h₂) :=
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun ℓ₁ _ => Finset.sum_congr rfl fun ℓ₂ _ =>
      Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => hF_assoc μ m h₁ h₂
  rw [hrew_rhs]
  have hrhs_swap :
      ∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (b * ϑ.natAbs)),
        ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (b * μ) ∧ η ∣ m),
        ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * (b * μ) * ϑ.natAbs)),
        ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * (b * μ) * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ),
        ∑ h₁ ∈ (dyadic (N / (μ : ℝ))).filter (fun h => Nat.Coprime h (m * (b * μ) * ϑ.natAbs)),
        ∑ h₂ ∈ (dyadic (N / (μ : ℝ))).filter (fun h₂ => Nat.Coprime h₂ (m * (b * μ) * ϑ.natAbs) ∧
          ℓ₁ * h₁ ≡ ℓ₂ * h₂ [MOD m] ∧ ℓ₁ * h₁ ≠ ℓ₂ * h₂ ∧
          Nat.Coprime (h₁ / Nat.gcd (ℓ₁ * ℓ₂) h₁) (h₂ / Nat.gcd (ℓ₁ * ℓ₂) h₂)),
        F b m (μ * h₁) (μ * h₂) =
      ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b ∧ η ∣ m),
        ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
        ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ),
        ∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (m * b * ϑ.natAbs * ℓ₁ * ℓ₂)),
        ∑ h₁ ∈ (dyadic (N / (μ : ℝ))).filter (fun h => Nat.Coprime h (m * (b * μ) * ϑ.natAbs)),
        ∑ h₂ ∈ (dyadic (N / (μ : ℝ))).filter (fun h₂ => Nat.Coprime h₂ (m * (b * μ) * ϑ.natAbs) ∧
          ℓ₁ * h₁ ≡ ℓ₂ * h₂ [MOD m] ∧ ℓ₁ * h₁ ≠ ℓ₂ * h₂ ∧
          Nat.Coprime (h₁ / Nat.gcd (ℓ₁ * ℓ₂) h₁) (h₂ / Nat.gcd (ℓ₁ * ℓ₂) h₂)),
        F b m (μ * h₁) (μ * h₂) := by
    have hpull_m : ∀ μ : ℕ,
        ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (b * μ) ∧ η ∣ m),
          ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * (b * μ) * ϑ.natAbs)),
          ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * (b * μ) * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ),
          ∑ h₁ ∈ (dyadic (N / (μ : ℝ))).filter (fun h => Nat.Coprime h (m * (b * μ) * ϑ.natAbs)),
          ∑ h₂ ∈ (dyadic (N / (μ : ℝ))).filter (fun h₂ => Nat.Coprime h₂ (m * (b * μ) * ϑ.natAbs) ∧
            ℓ₁ * h₁ ≡ ℓ₂ * h₂ [MOD m] ∧ ℓ₁ * h₁ ≠ ℓ₂ * h₂ ∧
            Nat.Coprime (h₁ / Nat.gcd (ℓ₁ * ℓ₂) h₁) (h₂ / Nat.gcd (ℓ₁ * ℓ₂) h₂)),
          F b m (μ * h₁) (μ * h₂) =
        ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b ∧ η ∣ m),
          ∑ ℓ₁ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs)),
          ∑ ℓ₂ ∈ Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ),
          if Nat.Coprime μ (m * ℓ₁ * ℓ₂) then
            ∑ h₁ ∈ (dyadic (N / (μ : ℝ))).filter (fun h => Nat.Coprime h (m * (b * μ) * ϑ.natAbs)),
            ∑ h₂ ∈ (dyadic (N / (μ : ℝ))).filter (fun h₂ => Nat.Coprime h₂ (m * (b * μ) * ϑ.natAbs) ∧
              ℓ₁ * h₁ ≡ ℓ₂ * h₂ [MOD m] ∧ ℓ₁ * h₁ ≠ ℓ₂ * h₂ ∧
              Nat.Coprime (h₁ / Nat.gcd (ℓ₁ * ℓ₂) h₁) (h₂ / Nat.gcd (ℓ₁ * ℓ₂) h₂)),
            F b m (μ * h₁) (μ * h₂)
          else 0 := by
      intro μ
      have hm1 : (dyadic M).filter (fun m => Nat.Coprime m (b * μ) ∧ η ∣ m) =
          ((dyadic M).filter (fun m => Nat.Coprime m b ∧ η ∣ m)).filter (fun m => Nat.Coprime μ m) := by
        ext m; simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
        exact ⟨fun ⟨hm, ⟨h1, h2⟩, hη⟩ => ⟨⟨hm, h1, hη⟩, h2.symm⟩,
               fun ⟨⟨hm, h1, hη⟩, h2⟩ => ⟨hm, ⟨h1, h2.symm⟩, hη⟩⟩
      rw [hm1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hμm : Nat.Coprime μ m
      · rw [ite_eq_left_iff.mpr (fun h => absurd hμm h)]
        have hl1 : Lset.filter (fun ℓ => Nat.Coprime ℓ (m * (b * μ) * ϑ.natAbs)) =
            (Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs))).filter (fun ℓ => Nat.Coprime μ ℓ) := by
          ext ℓ; simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
          constructor
          · rintro ⟨hℓ, ⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨hℓ, ⟨h1, h2⟩, h4⟩, h3.symm⟩
          · rintro ⟨⟨hℓ, ⟨h1, h2⟩, h4⟩, h3⟩; exact ⟨hℓ, ⟨h1, h2, h3.symm⟩, h4⟩
        rw [hl1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
        by_cases hμ1 : Nat.Coprime μ ℓ₁
        · rw [ite_eq_left_iff.mpr (fun h => absurd hμ1 h)]
          have hl2 : Lset.filter (fun ℓ => Nat.Coprime ℓ (m * (b * μ) * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ) =
              (Lset.filter (fun ℓ => Nat.Coprime ℓ (m * b * ϑ.natAbs) ∧ Nat.Coprime ℓ₁ ℓ)).filter
                (fun ℓ => Nat.Coprime μ ℓ) := by
            ext ℓ; simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
            constructor
            · rintro ⟨hℓ, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩; exact ⟨⟨hℓ, ⟨⟨h1, h2⟩, h4⟩, h5⟩, h3.symm⟩
            · rintro ⟨⟨hℓ, ⟨⟨h1, h2⟩, h4⟩, h5⟩, h3⟩; exact ⟨hℓ, ⟨⟨h1, h2, h3.symm⟩, h4⟩, h5⟩
          rw [hl2, Finset.sum_filter]
          refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
          by_cases hμ2 : Nat.Coprime μ ℓ₂
          · have hall : Nat.Coprime μ (m * ℓ₁ * ℓ₂) := (hμm.mul_right hμ1).mul_right hμ2
            rw [ite_eq_left_iff.mpr (fun h => absurd hμ2 h),
              ite_eq_left_iff.mpr (fun h => absurd hall h)]
          · have hnot : ¬ Nat.Coprime μ (m * ℓ₁ * ℓ₂) := fun h => hμ2 h.coprime_mul_left_right
            rw [ite_eq_right_iff.mpr (fun h => absurd h hμ2),
              ite_eq_right_iff.mpr (fun h => absurd h hnot)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hμ1)]
          exact (Finset.sum_eq_zero fun ℓ₂ _ =>
            ite_eq_right_iff.mpr (fun h => absurd h.coprime_mul_right_right.coprime_mul_left_right hμ1)).symm
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hμm)]
        exact (Finset.sum_eq_zero fun ℓ₁ _ => Finset.sum_eq_zero fun ℓ₂ _ =>
          ite_eq_right_iff.mpr (fun h => absurd h.coprime_mul_right_right.coprime_mul_right_right hμm)).symm
    simp_rw [hpull_m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext μ
    simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
    tauto
  rw [hrhs_swap]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun ℓ₁ hℓ₁ =>
    Finset.sum_congr rfl fun ℓ₂ hℓ₂ => ?_
  have hm_pos : 1 ≤ m := dyadic_pos (Finset.mem_filter.mp hm).1
  -- Bijection between (n₁, n₂) and (μ, h₁, h₂) for fixed (m, ℓ₁, ℓ₂).
  let L_pairs := ((dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs) ∧ Squarefree n) ×ˢ
      (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs) ∧ Squarefree n)).filter
      (fun p => ℓ₁ * p.1 ≡ ℓ₂ * p.2 [MOD m] ∧ ℓ₁ * p.1 ≠ ℓ₂ * p.2 ∧
        ¬ Nat.Coprime (p.1 / Nat.gcd (ℓ₁ * ℓ₂) p.1) (p.2 / Nat.gcd (ℓ₁ * ℓ₂) p.2))
  let R_triples := ((Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (m * b * ϑ.natAbs * ℓ₁ * ℓ₂))).sigma
      (fun μ =>
        ((dyadic (N / (μ : ℝ))).filter (fun h => Nat.Coprime h (m * (b * μ) * ϑ.natAbs) ∧ Squarefree (μ * h)) ×ˢ
          (dyadic (N / (μ : ℝ))).filter (fun h => Nat.Coprime h (m * (b * μ) * ϑ.natAbs) ∧ Squarefree (μ * h))).filter
          (fun p => ℓ₁ * p.1 ≡ ℓ₂ * p.2 [MOD m] ∧ ℓ₁ * p.1 ≠ ℓ₂ * p.2 ∧
            Nat.Coprime (p.1 / Nat.gcd (ℓ₁ * ℓ₂) p.1) (p.2 / Nat.gcd (ℓ₁ * ℓ₂) p.2)))
  have hF_zero_nsq : ∀ n₁ n₂, (¬ Squarefree n₁ ∨ ¬ Squarefree n₂) → F b m n₁ n₂ = 0 := by
    intro n₁ n₂ hnsq
    dsimp only [F]
    refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
    rcases hnsq with h1 | h2
    · have : β n₁ = 0 := by by_contra hne; exact h1 (hsupp n₁ hne).1
      simp [this]
    · have : β n₂ = 0 := by by_contra hne; exact h2 (hsupp n₂ hne).1
      simp [this]
  have hL :
      ∑ n₁ ∈ (dyadic N).filter (fun n => Nat.Coprime n (m * b * ϑ.natAbs)),
        ∑ n₂ ∈ (dyadic N).filter (fun n₂ => Nat.Coprime n₂ (m * b * ϑ.natAbs) ∧
          ℓ₁ * n₁ ≡ ℓ₂ * n₂ [MOD m] ∧ ℓ₁ * n₁ ≠ ℓ₂ * n₂ ∧
          ¬ Nat.Coprime (n₁ / Nat.gcd (ℓ₁ * ℓ₂) n₁) (n₂ / Nat.gcd (ℓ₁ * ℓ₂) n₂)),
        F b m n₁ n₂ = ∑ p ∈ L_pairs, F b m p.1 p.2 := by
    dsimp only [L_pairs]
    symm
    rw [Finset.sum_filter, Finset.sum_product]
    symm
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    split_ifs with hc1 hcs1 hcs1
    · rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      split_ifs with h1 h2 h3 h4 h5
      all_goals first | rfl | exact hF_zero_nsq n₁ n₂ (by tauto) | exact (hF_zero_nsq n₁ n₂ (by tauto)).symm
    · rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun n₂ _ => ?_
      split_ifs
      · exact hF_zero_nsq n₁ n₂ (Or.inl (fun hsq => hcs1 ⟨hc1, hsq⟩))
      · rfl
    · exfalso; exact hc1 hcs1.1
    · rfl
  have hR :
      ∑ μ ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun μ => Nat.Coprime μ (m * b * ϑ.natAbs * ℓ₁ * ℓ₂)),
        ∑ h₁ ∈ (dyadic (N / (μ : ℝ))).filter (fun h => Nat.Coprime h (m * (b * μ) * ϑ.natAbs)),
        ∑ h₂ ∈ (dyadic (N / (μ : ℝ))).filter (fun h₂ => Nat.Coprime h₂ (m * (b * μ) * ϑ.natAbs) ∧
          ℓ₁ * h₁ ≡ ℓ₂ * h₂ [MOD m] ∧ ℓ₁ * h₁ ≠ ℓ₂ * h₂ ∧
          Nat.Coprime (h₁ / Nat.gcd (ℓ₁ * ℓ₂) h₁) (h₂ / Nat.gcd (ℓ₁ * ℓ₂) h₂)),
        F b m (μ * h₁) (μ * h₂) = ∑ x ∈ R_triples, F b m (x.1 * x.2.1) (x.1 * x.2.2) := by
    dsimp only [R_triples]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun μ _ => ?_
    symm
    rw [Finset.sum_filter, Finset.sum_product]
    symm
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    split_ifs with hc1 hcs1 hcs1
    · rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      split_ifs with h1 h2 h3 h4 h5
      all_goals first | rfl | exact hF_zero_nsq (μ * h₁) (μ * h₂) (by tauto) | exact (hF_zero_nsq (μ * h₁) (μ * h₂) (by tauto)).symm
    · rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun h₂ _ => ?_
      split_ifs
      · exact hF_zero_nsq (μ * h₁) (μ * h₂) (Or.inl (fun hsq => hcs1 ⟨hc1, hsq⟩))
      · rfl
    · exfalso; exact hc1 hcs1.1
    · rfl
  rw [hL, hR]
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ =>
      let μ := Nat.gcd (p.1 / Nat.gcd (ℓ₁ * ℓ₂) p.1) (p.2 / Nat.gcd (ℓ₁ * ℓ₂) p.2)
      (⟨μ, (p.1 / μ, p.2 / μ)⟩ : Σ _ : ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp12, hmod, hne, hncop⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
    obtain ⟨hd1, hc1, hsq1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hd2, hc2, hsq2⟩ := Finset.mem_filter.mp hp2
    set μ := Nat.gcd (p.1 / Nat.gcd (ℓ₁ * ℓ₂) p.1) (p.2 / Nat.gcd (ℓ₁ * ℓ₂) p.2)
    have hμ_dvd_q1 : μ ∣ p.1 / Nat.gcd (ℓ₁ * ℓ₂) p.1 := Nat.gcd_dvd_left _ _
    have hμ_dvd_q2 : μ ∣ p.2 / Nat.gcd (ℓ₁ * ℓ₂) p.2 := Nat.gcd_dvd_right _ _
    have hμ_dvd1 : μ ∣ p.1 := hμ_dvd_q1.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    have hμ_dvd2 : μ ∣ p.2 := hμ_dvd_q2.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    have hp1_pos : 1 ≤ p.1 := dyadic_pos hd1
    have hμ_pos : 1 ≤ μ := Nat.pos_of_dvd_of_pos hμ_dvd1 hp1_pos
    have hμ_ge2 : 2 ≤ μ := by
      have : μ ≠ 1 := fun h1 => hncop h1
      omega
    have hμ_leN : μ ≤ ⌊N⌋₊ := (Nat.le_of_dvd hp1_pos hμ_dvd1).trans (Finset.mem_Ioc.mp hd1).2
    have hμ_cop_mb : Nat.Coprime μ (m * b * ϑ.natAbs) := hc1.coprime_dvd_left hμ_dvd1
    have hμ_cop_ll : Nat.Coprime μ (ℓ₁ * ℓ₂) :=
      (squarefree_div_gcd_coprime (k := ℓ₁ * ℓ₂) hsq1).symm.coprime_dvd_left hμ_dvd_q1
    have hμ_all : Nat.Coprime μ (m * b * ϑ.natAbs * ℓ₁ * ℓ₂) := by
      rw [mul_assoc (m * b * ϑ.natAbs) ℓ₁ ℓ₂]
      exact hμ_cop_mb.mul_right hμ_cop_ll
    have hmul1 : μ * (p.1 / μ) = p.1 := Nat.mul_div_cancel' hμ_dvd1
    have hmul2 : μ * (p.2 / μ) = p.2 := Nat.mul_div_cancel' hμ_dvd2
    have hh1_dy : p.1 / μ ∈ dyadic (N / (μ : ℝ)) := (mul_mem_dyadic_iff hN hμ_pos).mp (by rwa [hmul1])
    have hh2_dy : p.2 / μ ∈ dyadic (N / (μ : ℝ)) := (mul_mem_dyadic_iff hN hμ_pos).mp (by rwa [hmul2])
    have hcop_h1_μ : Nat.Coprime (p.1 / μ) μ :=
      (squarefree_coprime_of_mul (hmul1.symm ▸ hsq1)).symm
    have hcop_h2_μ : Nat.Coprime (p.2 / μ) μ :=
      (squarefree_coprime_of_mul (hmul2.symm ▸ hsq2)).symm
    have hc1' : Nat.Coprime (p.1 / μ) (m * (b * μ) * ϑ.natAbs) := by
      have h1 := hc1.coprime_dvd_left (Nat.div_dvd_of_dvd hμ_dvd1)
      have hm_c : Nat.Coprime (p.1 / μ) m := h1.coprime_mul_right_right.coprime_mul_right_right
      have hb_c : Nat.Coprime (p.1 / μ) b := h1.coprime_mul_right_right.coprime_mul_left_right
      have hϑ_c : Nat.Coprime (p.1 / μ) ϑ.natAbs := h1.coprime_mul_left_right
      exact (hm_c.mul_right (hb_c.mul_right hcop_h1_μ)).mul_right hϑ_c
    have hc2' : Nat.Coprime (p.2 / μ) (m * (b * μ) * ϑ.natAbs) := by
      have h1 := hc2.coprime_dvd_left (Nat.div_dvd_of_dvd hμ_dvd2)
      have hm_c : Nat.Coprime (p.2 / μ) m := h1.coprime_mul_right_right.coprime_mul_right_right
      have hb_c : Nat.Coprime (p.2 / μ) b := h1.coprime_mul_right_right.coprime_mul_left_right
      have hϑ_c : Nat.Coprime (p.2 / μ) ϑ.natAbs := h1.coprime_mul_left_right
      exact (hm_c.mul_right (hb_c.mul_right hcop_h2_μ)).mul_right hϑ_c
    have hmod' : ℓ₁ * (p.1 / μ) ≡ ℓ₂ * (p.2 / μ) [MOD m] := by
      have h1 : μ * (ℓ₁ * (p.1 / μ)) ≡ μ * (ℓ₂ * (p.2 / μ)) [MOD m] := by
        have e1 : μ * (ℓ₁ * (p.1 / μ)) = ℓ₁ * p.1 := by rw [mul_left_comm, hmul1]
        have e2 : μ * (ℓ₂ * (p.2 / μ)) = ℓ₂ * p.2 := by rw [mul_left_comm, hmul2]
        rw [e1, e2]; exact hmod
      exact Nat.ModEq.cancel_left_of_coprime
        (hμ_cop_mb.coprime_mul_right_right.coprime_mul_right_right).symm h1
    have hne' : ℓ₁ * (p.1 / μ) ≠ ℓ₂ * (p.2 / μ) := by
      intro heq
      apply hne
      calc ℓ₁ * p.1 = μ * (ℓ₁ * (p.1 / μ)) := by rw [mul_left_comm, hmul1]
        _ = μ * (ℓ₂ * (p.2 / μ)) := by rw [heq]
        _ = ℓ₂ * p.2 := by rw [mul_left_comm, hmul2]
    have hcop_quot : Nat.Coprime ((p.1 / μ) / Nat.gcd (ℓ₁ * ℓ₂) (p.1 / μ))
        ((p.2 / μ) / Nat.gcd (ℓ₁ * ℓ₂) (p.2 / μ)) := by
      have e1 : p.1 / Nat.gcd (ℓ₁ * ℓ₂) p.1 = μ * ((p.1 / μ) / Nat.gcd (ℓ₁ * ℓ₂) (p.1 / μ)) := by
        conv_lhs => rw [← hmul1]
        exact coprime_mul_div_gcd hμ_cop_ll.symm
      have e2 : p.2 / Nat.gcd (ℓ₁ * ℓ₂) p.2 = μ * ((p.2 / μ) / Nat.gcd (ℓ₁ * ℓ₂) (p.2 / μ)) := by
        conv_lhs => rw [← hmul2]
        exact coprime_mul_div_gcd hμ_cop_ll.symm
      have hg : μ = μ * Nat.gcd ((p.1 / μ) / Nat.gcd (ℓ₁ * ℓ₂) (p.1 / μ))
          ((p.2 / μ) / Nat.gcd (ℓ₁ * ℓ₂) (p.2 / μ)) := by
        calc μ = Nat.gcd (p.1 / Nat.gcd (ℓ₁ * ℓ₂) p.1) (p.2 / Nat.gcd (ℓ₁ * ℓ₂) p.2) := rfl
          _ = Nat.gcd (μ * ((p.1 / μ) / Nat.gcd (ℓ₁ * ℓ₂) (p.1 / μ)))
                (μ * ((p.2 / μ) / Nat.gcd (ℓ₁ * ℓ₂) (p.2 / μ))) := by rw [e1, e2]
          _ = μ * Nat.gcd ((p.1 / μ) / Nat.gcd (ℓ₁ * ℓ₂) (p.1 / μ))
                ((p.2 / μ) / Nat.gcd (ℓ₁ * ℓ₂) (p.2 / μ)) := Nat.gcd_mul_left _ _ _
      exact Nat.eq_of_mul_eq_mul_left hμ_pos (by rw [mul_one]; exact hg.symm)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hμ_ge2, hμ_leN⟩, hμ_all⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨hh1_dy, hc1', hmul1.symm ▸ hsq1⟩,
        Finset.mem_filter.mpr ⟨hh2_dy, hc2', hmul2.symm ▸ hsq2⟩⟩, hmod', hne', hcop_quot⟩⟩
  · intro p1 hp1 p2 hp2 heq
    have hμ1 : Nat.gcd (p1.1 / Nat.gcd (ℓ₁ * ℓ₂) p1.1) (p1.2 / Nat.gcd (ℓ₁ * ℓ₂) p1.2) =
        Nat.gcd (p2.1 / Nat.gcd (ℓ₁ * ℓ₂) p2.1) (p2.2 / Nat.gcd (ℓ₁ * ℓ₂) p2.2) :=
      congrArg Sigma.fst heq
    have hpair : (p1.1 / Nat.gcd (p1.1 / Nat.gcd (ℓ₁ * ℓ₂) p1.1) (p1.2 / Nat.gcd (ℓ₁ * ℓ₂) p1.2),
        p1.2 / Nat.gcd (p1.1 / Nat.gcd (ℓ₁ * ℓ₂) p1.1) (p1.2 / Nat.gcd (ℓ₁ * ℓ₂) p1.2)) =
        (p2.1 / Nat.gcd (p2.1 / Nat.gcd (ℓ₁ * ℓ₂) p2.1) (p2.2 / Nat.gcd (ℓ₁ * ℓ₂) p2.2),
        p2.2 / Nat.gcd (p2.1 / Nat.gcd (ℓ₁ * ℓ₂) p2.1) (p2.2 / Nat.gcd (ℓ₁ * ℓ₂) p2.2)) := by
      have := (Sigma.ext_iff.mp heq).2
      simpa using this
    set μ1 := Nat.gcd (p1.1 / Nat.gcd (ℓ₁ * ℓ₂) p1.1) (p1.2 / Nat.gcd (ℓ₁ * ℓ₂) p1.2)
    set μ2 := Nat.gcd (p2.1 / Nat.gcd (ℓ₁ * ℓ₂) p2.1) (p2.2 / Nat.gcd (ℓ₁ * ℓ₂) p2.2)
    have hd11 : μ1 ∣ p1.1 := (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    have hd12 : μ1 ∣ p1.2 := (Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    have hd21 : μ2 ∣ p2.1 := (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    have hd22 : μ2 ∣ p2.2 := (Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    have h1 : p1.1 / μ1 = p2.1 / μ2 := congrArg Prod.fst hpair
    have h2 : p1.2 / μ1 = p2.2 / μ2 := congrArg Prod.snd hpair
    ext
    · calc p1.1 = μ1 * (p1.1 / μ1) := (Nat.mul_div_cancel' hd11).symm
        _ = μ2 * (p2.1 / μ2) := by rw [h1, hμ1]
        _ = p2.1 := Nat.mul_div_cancel' hd21
    · calc p1.2 = μ1 * (p1.2 / μ1) := (Nat.mul_div_cancel' hd12).symm
        _ = μ2 * (p2.2 / μ2) := by rw [h2, hμ1]
        _ = p2.2 := Nat.mul_div_cancel' hd22
  · intro x hx
    obtain ⟨hμ_mem, hp_mem⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hμI, hμ_all⟩ := Finset.mem_filter.mp hμ_mem
    obtain ⟨hp12, hmod, hne, hcop_quot⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
    obtain ⟨hd1, hc1, hsq1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hd2, hc2, hsq2⟩ := Finset.mem_filter.mp hp2
    have hμ2 : 2 ≤ x.1 := (Finset.mem_Icc.mp hμI).1
    have hμ1 : 1 ≤ x.1 := by omega
    have hμ_cop_ll : Nat.Coprime (ℓ₁ * ℓ₂) x.1 := by
      have h1 : Nat.Coprime x.1 ℓ₁ := hμ_all.coprime_mul_right_right.coprime_mul_left_right
      have h2 : Nat.Coprime x.1 ℓ₂ := hμ_all.coprime_mul_left_right
      exact (h1.mul_right h2).symm
    have hμ_cop_mb : Nat.Coprime x.1 (m * b * ϑ.natAbs) :=
      hμ_all.coprime_mul_right_right.coprime_mul_right_right
    have hgcd_eq : Nat.gcd ((x.1 * x.2.1) / Nat.gcd (ℓ₁ * ℓ₂) (x.1 * x.2.1))
        ((x.1 * x.2.2) / Nat.gcd (ℓ₁ * ℓ₂) (x.1 * x.2.2)) = x.1 := by
      rw [coprime_mul_div_gcd hμ_cop_ll, coprime_mul_div_gcd hμ_cop_ll,
        Nat.gcd_mul_left, hcop_quot, mul_one]
    refine ⟨(x.1 * x.2.1, x.1 * x.2.2), ?_, ?_⟩
    · have hc1_mb : Nat.Coprime (x.1 * x.2.1) (m * b * ϑ.natAbs) := by
        have hm_c : Nat.Coprime x.2.1 m := hc1.coprime_mul_right_right.coprime_mul_right_right
        have hb_c : Nat.Coprime x.2.1 b := hc1.coprime_mul_right_right.coprime_mul_left_right.coprime_mul_right_right
        have hϑ_c : Nat.Coprime x.2.1 ϑ.natAbs := hc1.coprime_mul_left_right
        exact hμ_cop_mb.mul_left ((hm_c.mul_right hb_c).mul_right hϑ_c)
      have hc2_mb : Nat.Coprime (x.1 * x.2.2) (m * b * ϑ.natAbs) := by
        have hm_c : Nat.Coprime x.2.2 m := hc2.coprime_mul_right_right.coprime_mul_right_right
        have hb_c : Nat.Coprime x.2.2 b := hc2.coprime_mul_right_right.coprime_mul_left_right.coprime_mul_right_right
        have hϑ_c : Nat.Coprime x.2.2 ϑ.natAbs := hc2.coprime_mul_left_right
        exact hμ_cop_mb.mul_left ((hm_c.mul_right hb_c).mul_right hϑ_c)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨(mul_mem_dyadic_iff hN hμ1).mpr hd1, hc1_mb, hsq1⟩,
        Finset.mem_filter.mpr ⟨(mul_mem_dyadic_iff hN hμ1).mpr hd2, hc2_mb, hsq2⟩⟩, ?_, ?_, ?_⟩
      · have e1 : ℓ₁ * (x.1 * x.2.1) = x.1 * (ℓ₁ * x.2.1) := by ring
        have e2 : ℓ₂ * (x.1 * x.2.2) = x.1 * (ℓ₂ * x.2.2) := by ring
        rw [e1, e2]; exact hmod.mul_left x.1
      · intro heq
        apply hne
        have e1 : x.1 * (ℓ₁ * x.2.1) = x.1 * (ℓ₂ * x.2.2) := by linarith only [heq]
        exact Nat.eq_of_mul_eq_mul_left hμ1 e1
      · intro hcop
        rw [Nat.coprime_iff_gcd_eq_one, hgcd_eq] at hcop
        omega
    · refine Sigma.ext hgcd_eq ?_
      simp only [hgcd_eq, Nat.mul_div_cancel_left _ hμ1, heq_eq_eq]
  · intro p _
    set μ := Nat.gcd (p.1 / Nat.gcd (ℓ₁ * ℓ₂) p.1) (p.2 / Nat.gcd (ℓ₁ * ℓ₂) p.2)
    have hd1 : μ ∣ p.1 := (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    have hd2 : μ ∣ p.2 := (Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    simp only [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]

-- Section 4.1: Complementary divisor, Cauchy-Schwarz, and V^*, V^{Delta=0}, V^{Delta!=0}, U^*

noncomputable def dMax (L : ℕ) (M N : ℝ) : ℕ :=
  ⌊3 * (L : ℝ) * N / M⌋₊

def dRange (D : ℕ) : Finset ℤ :=
  (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (· ≠ 0)

def quadSet (b : ℕ) (Lset : Finset ℕ) (ϑ : ℤ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Lset ∪ {1}) ×ˢ (Lset ∪ {1}) ×ˢ (Lset ∪ {1}) ×ˢ (Lset ∪ {1})).filter (fun pq =>
    let p₁ := pq.1; let p₂ := pq.2.1; let q₁ := pq.2.2.1; let q₂ := pq.2.2.2
    Nat.Coprime (p₁ * q₁) (p₂ * q₂) ∧
    Nat.Coprime (b * ϑ.natAbs) (p₁ * p₂ * q₁ * q₂) ∧
    (p₁ ≠ q₁ → p₁ = 1 ∨ q₁ = 1) ∧
    (p₂ ≠ q₂ → p₂ = 1 ∨ q₂ = 1))

lemma quadSet_pos {b L : ℕ} {Lset : Finset ℕ} {ϑ : ℤ} (hA : IsAmpSet L Lset)
    {pq : ℕ × ℕ × ℕ × ℕ} (hpq : pq ∈ quadSet b Lset ϑ) :
    1 ≤ pq.1 ∧ 1 ≤ pq.2.1 ∧ 1 ≤ pq.2.2.1 ∧ 1 ≤ pq.2.2.2 := by
  have hmem := (Finset.mem_filter.mp hpq).1
  obtain ⟨h1, h234⟩ := Finset.mem_product.mp hmem
  obtain ⟨h2, h34⟩ := Finset.mem_product.mp h234
  obtain ⟨h3, h4⟩ := Finset.mem_product.mp h34
  have hpos : ∀ x ∈ Lset ∪ {1}, 1 ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hL | h1'
    · exact isAmpSet_pos hA hL
    · rw [Finset.mem_singleton.mp h1']
  exact ⟨hpos _ h1, hpos _ h2, hpos _ h3, hpos _ h4⟩

lemma sum_quadSet_inv_le (b L : ℕ) (Lset : Finset ℕ) (ϑ : ℤ) (hA : IsAmpSet L Lset) :
    ∑ pq ∈ quadSet b Lset ϑ,
      (1 : ℝ) / (((pq.1 + pq.2.2.1 : ℕ) : ℝ) * ((pq.2.1 + pq.2.2.2 : ℕ) : ℝ)) ≤ 36 := by
  let P := ((Lset ∪ {1}) ×ˢ (Lset ∪ {1})).filter (fun r => r.1 ≠ r.2 → r.1 = 1 ∨ r.2 = 1)
  have hP_sum : ∑ r ∈ P, (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ) ≤ 6 := by
    have hsub : P ⊆ {(1, 1)} ∪ Lset.image (fun p => (p, 1)) ∪
        Lset.image (fun q => (1, q)) ∪ Lset.image (fun p => (p, p)) := by
      intro r hr
      obtain ⟨hprod, hcond⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      by_cases heq : r.1 = r.2
      · rcases Finset.mem_union.mp h1 with hL | h1'
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r.1, hL, ?_⟩)
          ext <;> simp [heq]
        · have hr1 : r.1 = 1 := Finset.mem_singleton.mp h1'
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          rw [Finset.mem_singleton]; ext <;> simp [hr1, ← heq]
      · rcases hcond heq with hr1 | hr2
        · rcases Finset.mem_union.mp h2 with hL | h2'
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r.2, hL, ?_⟩))
            ext <;> simp [hr1]
          · exfalso; exact heq (by rw [hr1, Finset.mem_singleton.mp h2'])
        · rcases Finset.mem_union.mp h1 with hL | h1'
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨r.1, hL, ?_⟩)))
            ext <;> simp [hr2]
          · exfalso; exact heq (by rw [hr2, Finset.mem_singleton.mp h1'])
    have hcard : (Lset.card : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast isAmpSet_card_le hA
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hA.1
    have h1 : ∑ r ∈ ({(1, 1)} : Finset (ℕ × ℕ)), (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ) ≤ 1 := by
      simp; norm_num
    have h2 : ∑ r ∈ Lset.image (fun p => (p, 1)), (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ) ≤ 2 := by
      calc ∑ r ∈ Lset.image (fun p => (p, 1)), (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)
          ≤ ∑ p ∈ Lset, (1 : ℝ) / ((p + 1 : ℕ) : ℝ) :=
            Finset.sum_image_le_of_nonneg (f := fun r : ℕ × ℕ => (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)) (fun _ _ => by positivity)
        _ ≤ ∑ _p ∈ Lset, (1 : ℝ) / (L : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpL : (L : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by
              have := (hA.2 p hp).1; exact_mod_cast (by omega : L ≤ p + 1)
            exact one_div_le_one_div_of_le hLpos hpL
        _ = (Lset.card : ℝ) / (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 2 := (div_le_iff₀ hLpos).mpr hcard
    have h3 : ∑ r ∈ Lset.image (fun q => (1, q)), (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ) ≤ 2 := by
      calc ∑ r ∈ Lset.image (fun q => (1, q)), (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)
          ≤ ∑ q ∈ Lset, (1 : ℝ) / ((1 + q : ℕ) : ℝ) :=
            Finset.sum_image_le_of_nonneg (f := fun r : ℕ × ℕ => (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)) (fun _ _ => by positivity)
        _ ≤ ∑ _q ∈ Lset, (1 : ℝ) / (L : ℝ) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqL : (L : ℝ) ≤ ((1 + q : ℕ) : ℝ) := by
              have := (hA.2 q hq).1; exact_mod_cast (by omega : L ≤ 1 + q)
            exact one_div_le_one_div_of_le hLpos hqL
        _ = (Lset.card : ℝ) / (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 2 := (div_le_iff₀ hLpos).mpr hcard
    have h4 : ∑ r ∈ Lset.image (fun p => (p, p)), (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ) ≤ 1 := by
      calc ∑ r ∈ Lset.image (fun p => (p, p)), (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)
          ≤ ∑ p ∈ Lset, (1 : ℝ) / ((p + p : ℕ) : ℝ) :=
            Finset.sum_image_le_of_nonneg (f := fun r : ℕ × ℕ => (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)) (fun _ _ => by positivity)
        _ ≤ ∑ _p ∈ Lset, (1 : ℝ) / (2 * (L : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpL : 2 * (L : ℝ) ≤ ((p + p : ℕ) : ℝ) := by
              have := (hA.2 p hp).1; exact_mod_cast (by omega : 2 * L ≤ p + p)
            exact one_div_le_one_div_of_le (by positivity) hpL
        _ = (Lset.card : ℝ) / (2 * (L : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hu : ∀ s₁ s₂ : Finset (ℕ × ℕ),
        ∑ r ∈ s₁ ∪ s₂, (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ) ≤
          (∑ r ∈ s₁, (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)) + ∑ r ∈ s₂, (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ) := by
      intro s₁ s₂
      have := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun r : ℕ × ℕ => (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ))
      have hnn : (0 : ℝ) ≤ ∑ r ∈ s₁ ∩ s₂, (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have htot := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ × ℕ => (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)) hsub (fun _ _ _ => by positivity)
    have hu1 := hu ({(1, 1)} ∪ Lset.image (fun p => (p, 1)) ∪ Lset.image (fun q => (1, q)))
      (Lset.image (fun p => (p, p)))
    have hu2 := hu ({(1, 1)} ∪ Lset.image (fun p => (p, 1))) (Lset.image (fun q => (1, q)))
    have hu3 := hu {(1, 1)} (Lset.image (fun p => (p, 1)))
    linarith only [htot, hu1, hu2, hu3, h1, h2, h3, h4]
  have hinj : ∑ pq ∈ quadSet b Lset ϑ,
        (1 : ℝ) / (((pq.1 + pq.2.2.1 : ℕ) : ℝ) * ((pq.2.1 + pq.2.2.2 : ℕ) : ℝ)) ≤
      ∑ r ∈ P ×ˢ P, (1 : ℝ) / (((r.1.1 + r.1.2 : ℕ) : ℝ) * ((r.2.1 + r.2.2 : ℕ) : ℝ)) := by
    let f : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun pq => ((pq.1, pq.2.2.1), (pq.2.1, pq.2.2.2))
    have hsub : (quadSet b Lset ϑ).image f ⊆ P ×ˢ P := by
      intro x hx
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hprod, _, _, hc1, hc2⟩ := Finset.mem_filter.mp hpq
      obtain ⟨h1, h234⟩ := Finset.mem_product.mp hprod
      obtain ⟨h2, h34⟩ := Finset.mem_product.mp h234
      obtain ⟨h3, h4⟩ := Finset.mem_product.mp h34
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h3⟩, hc1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h4⟩, hc2⟩⟩
    have hf_inj : Set.InjOn f (quadSet b Lset ϑ) := by
      intro a _ b _ h
      have h1 := congrArg (fun x => x.1.1) h
      have h2 := congrArg (fun x => x.2.1) h
      have h3 := congrArg (fun x => x.1.2) h
      have h4 := congrArg (fun x => x.2.2) h
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    have heq : ∑ pq ∈ quadSet b Lset ϑ,
          (1 : ℝ) / (((pq.1 + pq.2.2.1 : ℕ) : ℝ) * ((pq.2.1 + pq.2.2.2 : ℕ) : ℝ)) =
        ∑ r ∈ (quadSet b Lset ϑ).image f,
          (1 : ℝ) / (((r.1.1 + r.1.2 : ℕ) : ℝ) * ((r.2.1 + r.2.2 : ℕ) : ℝ)) :=
      (Finset.sum_image (f := fun r : (ℕ × ℕ) × (ℕ × ℕ) => (1 : ℝ) / (((r.1.1 + r.1.2 : ℕ) : ℝ) * ((r.2.1 + r.2.2 : ℕ) : ℝ))) (fun a ha b hb h => hf_inj ha hb h)).symm
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hprod_eq : ∑ r ∈ P ×ˢ P, (1 : ℝ) / (((r.1.1 + r.1.2 : ℕ) : ℝ) * ((r.2.1 + r.2.2 : ℕ) : ℝ)) =
      (∑ r ∈ P, (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)) * (∑ r ∈ P, (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r2 _ => by ring
  have hP_nn : 0 ≤ ∑ r ∈ P, (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  calc _ ≤ (∑ r ∈ P, (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)) * (∑ r ∈ P, (1 : ℝ) / ((r.1 + r.2 : ℕ) : ℝ)) :=
        hinj.trans (le_of_eq hprod_eq)
    _ ≤ 6 * 6 := mul_le_mul hP_sum hP_sum hP_nn (by norm_num)
    _ = 36 := by norm_num

def mNum (p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ : ℕ) : ℤ :=
  (((ℓ₁ / q₁) * p₁ * n₁' : ℕ) : ℤ) - (((ℓ₂ / p₂) * q₂ * n₂' : ℕ) : ℤ)

def mNat (p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ : ℕ) (d : ℤ) : ℕ :=
  (mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ / d).toNat

noncomputable def validM (b η : ℕ) (M : ℝ) (p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ) (d : ℤ) : Prop :=
  let num := mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂
  d ≠ 0 ∧ d ∣ num ∧ 0 < num / d ∧ (num / d).toNat ∈ dyadic M ∧
  η ∣ (num / d).toNat ∧ (num / d).toNat ≡ c [MOD b * q₁ * p₂]

lemma validM_mul_eq {b η : ℕ} {M : ℝ} {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hv : validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d) :
    ((mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d : ℕ) : ℤ) * d = mNum p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ := by
  unfold mNat
  rw [Int.toNat_of_nonneg hv.2.2.1.le, Int.ediv_mul_cancel hv.2.1]

noncomputable def n1Set (b : ℕ) (N : ℝ) (ϑ : ℤ) (p₁ p₂ : ℕ) : Finset ℕ :=
  (dyadic (N / ((p₁ * p₂ : ℕ) : ℝ))).filter (fun n₁' =>
    Squarefree n₁' ∧ Nat.Coprime n₁' (b * ϑ.natAbs * p₁ * p₂))

noncomputable def n2Set (b : ℕ) (N : ℝ) (q₁ q₂ n₁' : ℕ) : Finset ℕ :=
  (dyadic (N / ((q₁ * q₂ : ℕ) : ℝ))).filter (fun n₂' =>
    Nat.Coprime n₂' (b * q₁ * q₂ * n₁'))

def cSet (b q₁ p₂ : ℕ) : Finset ℕ :=
  (Finset.range (b * q₁ * p₂)).filter (fun c => Nat.Coprime c (b * q₁ * p₂))

noncomputable def innerSet (b η L : ℕ) (M N : ℝ) (Lset : Finset ℕ) (ϑ : ℤ)
    (p₁ p₂ q₁ q₂ n₁' n₂' c : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  by
    classical
    exact (Lset ×ˢ Lset ×ˢ dRange (dMax L M N / (q₁ * p₂))).filter (fun u =>
      let ℓ₁ := u.1; let ℓ₂ := u.2.1; let d := u.2.2
      p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁ ∧ p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂ ∧
      Nat.Coprime (ℓ₁ * ℓ₂) (b * ϑ.natAbs * n₁' * n₂') ∧
      Nat.Coprime ℓ₁ ℓ₂ ∧
      validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d)

noncomputable def innerSum (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ n₁' n₂' c a₂ : ℕ) : ℂ :=
  ∑ u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
    ∑ a₁ ∈ dyadic A,
      ν a₁ * eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2)
        (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam)

noncomputable def tbTerm (b : ℕ) (p₁ p₂ q₁ q₂ n₁' n₂' : ℕ)
    (u u' : ℕ × ℕ × ℤ) (a₁ a₁' a₂ : ℕ) (ϑ : ℤ) (lam : ℝ) (ν : ℕ → ℂ) : ℂ :=
  let m := mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2
  let m' := mNat p₁ p₂ q₁ q₂ n₁' n₂' u'.1 u'.2.1 u'.2.2
  ν a₁ * starRingEnd ℂ (ν a₁') *
    eC (phaseDiff b m (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam -
        phaseDiff b m' (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam)

def deltaVal (p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ) (d d' : ℤ) (a₁ a₁' a₂ : ℕ) : ℤ :=
  let lt1 : ℤ := ((ℓ₁ / q₁ : ℕ) : ℤ)
  let lt1' : ℤ := ((ℓ₁' / q₁ : ℕ) : ℤ)
  let lt2 : ℤ := ((ℓ₂ / p₂ : ℕ) : ℤ)
  let lt2' : ℤ := ((ℓ₂' / p₂ : ℕ) : ℤ)
  (a₂ : ℤ) * (d * lt1' - d' * lt1) * lt2 * lt2' * (p₂ : ℤ) -
    (d * (a₁ : ℤ) * lt2' - d' * (a₁' : ℤ) * lt2) * lt1 * lt1' * (q₁ : ℤ)

noncomputable def sumTbPred (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ)
    (P : (ℕ × ℕ × ℤ) → (ℕ × ℕ × ℤ) → ℕ → ℕ → ℕ → Prop) : ℂ :=
  by
    classical
    exact ∑ n₁' ∈ n1Set b N ϑ p₁ p₂,
      ∑ n₂' ∈ n2Set b N q₁ q₂ n₁',
      ∑ c ∈ cSet b q₁ p₂,
      ∑ a₂ ∈ dyadic A,
      ∑ u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
      ∑ u' ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c,
      ∑ a₁ ∈ dyadic A, ∑ a₁' ∈ dyadic A,
        if P u u' a₁ a₁' a₂ then tbTerm b p₁ p₂ q₁ q₂ n₁' n₂' u u' a₁ a₁' a₂ ϑ lam ν else 0

noncomputable def sumTb (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ) : ℂ :=
  sumTbPred b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ (fun _ _ _ _ _ => True)

noncomputable def sumUStar (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ) : ℂ :=
  sumTbPred b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂
    (fun u u' _ _ _ => ¬ Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1))

noncomputable def sumVStar (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ) : ℂ :=
  sumTbPred b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂
    (fun u u' a₁ a₁' _ => Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧ u = u' ∧ a₁ ≠ a₁')

noncomputable def sumVZero (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ) : ℂ :=
  sumTbPred b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂
    (fun u u' a₁ a₁' a₂ =>
      Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧ ¬ (u = u' ∧ a₁ ≠ a₁') ∧
      deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0)

noncomputable def sumVNonzero (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ) : ℂ :=
  sumTbPred b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂
    (fun u u' a₁ a₁' a₂ =>
      Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1) ∧ ¬ (u = u' ∧ a₁ ≠ a₁') ∧
      deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0)

lemma sumTb_eq_split (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ) :
    sumTb b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ =
      sumVStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
      sumVZero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
      sumVNonzero b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ +
      sumUStar b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ := by
  classical
  unfold sumTb sumVStar sumVZero sumVNonzero sumUStar sumTbPred
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n₁' _ => Finset.sum_congr rfl fun n₂' _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
    Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₁' _ => ?_
  by_cases hc : Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1)
  · by_cases hs : u = u' ∧ a₁ ≠ a₁'
    · rcases hs with ⟨rfl, hne⟩; simp [hc, hne]
    · by_cases hd : deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ = 0
      · simp [hc, hs, hd]
      · simp [hc, hs, hd]
  · simp [hc]

lemma sum_norm_innerSum_sq_eq_sumTb (b η L : ℕ) (M N A : ℝ) (Lset : Finset ℕ) (ϑ : ℤ) (lam : ℝ)
    (ν : ℕ → ℂ) (p₁ p₂ q₁ q₂ : ℕ) :
    ((∑ n₁' ∈ n1Set b N ϑ p₁ p₂, ∑ n₂' ∈ n2Set b N q₁ q₂ n₁',
      ∑ c ∈ cSet b q₁ p₂, ∑ a₂ ∈ dyadic A,
        ‖innerSum b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ n₁' n₂' c a₂‖ ^ 2 : ℝ) : ℂ) =
      sumTb b η L M N A Lset ϑ lam ν p₁ p₂ q₁ q₂ := by
  unfold sumTb sumTbPred
  push_cast
  refine Finset.sum_congr rfl fun n₁' _ => Finset.sum_congr rfl fun n₂' _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a₂ _ => ?_
  rw [← Complex.mul_conj', innerSum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₁' _ => ?_
  simp only [tbTerm, map_mul, star_eC]
  have hphase : eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2)
        (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam) *
      eC (-phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u'.1 u'.2.1 u'.2.2)
        (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam) =
      eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2)
        (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam -
        phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u'.1 u'.2.1 u'.2.2)
        (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam) := by
    rw [← eC_add, sub_eq_add_neg]
  calc
    ν a₁ * eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2)
        (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam) *
      (starRingEnd ℂ (ν a₁') * eC (-phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u'.1 u'.2.1 u'.2.2)
        (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam))
      = ν a₁ * starRingEnd ℂ (ν a₁') *
          (eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u.1 u.2.1 u.2.2)
            (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam) *
           eC (-phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' u'.1 u'.2.1 u'.2.2)
            (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam)) := by ring
    _ = _ := by rw [hphase]


end BettinChandee
