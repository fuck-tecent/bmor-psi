import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace SignedSixAndEightProof

open scoped BigOperators

lemma powersetCard_eq_filter_powerset {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) :
    s.powersetCard r = s.powerset.filter (fun J => J.card = r) := by
  ext J
  simp [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powerset]

lemma sum_powerset_eq_sum_range_powersetCard {k : ℕ} (f : Finset (Fin k) → ℝ) :
    ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, f J =
      ∑ r ∈ Finset.range (k + 1), ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard r, f J := by
  have hmaps : ∀ J ∈ (Finset.univ : Finset (Fin k)).powerset, J.card ∈ Finset.range (k + 1) := by
    intro J _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (J.card_le_univ.trans (by simp))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [powersetCard_eq_filter_powerset]

lemma card_filter_mem_powersetCard {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ)
    {a : α} (ha : a ∈ s) :
    ((s.powersetCard (r + 1)).filter (fun J => a ∈ J)).card = (s.card - 1).choose r := by
  have hbij : ((s.powersetCard (r + 1)).filter (fun J => a ∈ J)).card =
      ((s.erase a).powersetCard r).card := by
    refine Finset.card_bij (fun J _ => J.erase a) ?_ ?_ ?_
    · intro J hJ
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase a hJ.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hJ.2, hJ.1.2]
      simp
    · intro J₁ hJ₁ J₂ hJ₂ heq
      rw [Finset.mem_filter] at hJ₁ hJ₂
      have h1 := Finset.insert_erase hJ₁.2
      have h2 := Finset.insert_erase hJ₂.2
      rw [← h1, ← h2, heq]
    · intro K hK
      rw [Finset.mem_powersetCard] at hK
      have haK : a ∉ K := fun h => (Finset.mem_erase.mp (hK.1 h)).1 rfl
      refine ⟨insert a K, ?_, Finset.erase_insert haK⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self a K⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxK
        · exact ha
        · exact Finset.mem_of_mem_erase (hK.1 hxK)
      · rw [Finset.card_insert_of_notMem haK, hK.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ha]

lemma sum_powersetCard_sum {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) (x : α → ℝ) :
    ∑ J ∈ s.powersetCard (r + 1), ∑ i ∈ J, x i =
      ((s.card - 1).choose r : ℝ) * ∑ i ∈ s, x i := by
  have h1 : ∑ J ∈ s.powersetCard (r + 1), ∑ i ∈ J, x i =
      ∑ J ∈ s.powersetCard (r + 1), ∑ i ∈ s, (if i ∈ J then x i else 0) := by
    refine Finset.sum_congr rfl (fun J hJ => ?_)
    have hsub : J ⊆ s := (Finset.mem_powersetCard.mp hJ).1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_mem_powersetCard s r hi]

lemma sum_powersetCard_one_sub_two {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) (x : α → ℝ) :
    ∑ J ∈ s.powersetCard (r + 1), (1 - 2 * ∑ i ∈ J, x i) =
      (s.card.choose (r + 1) : ℝ) - 2 * ((s.card - 1).choose r : ℝ) * ∑ i ∈ s, x i := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, sum_powersetCard_sum]
  ring

lemma sum_ge_card_mul_lower {k : ℕ} {x : Fin k → ℝ} {c : ℝ} (hc : ∀ i, c ≤ x i)
    (J : Finset (Fin k)) : (J.card : ℝ) * c ≤ ∑ i ∈ J, x i := by
  have h := Finset.sum_le_sum (s := J) (fun i _ => hc i)
  simpa [Finset.sum_const, nsmul_eq_mul] using h

lemma sum_gt_card_mul_lower {k : ℕ} {x : Fin k → ℝ} {c : ℝ} (hc : ∀ i, c < x i)
    {J : Finset (Fin k)} (hne : J.Nonempty) : (J.card : ℝ) * c < ∑ i ∈ J, x i := by
  have h := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hc i)
  simpa [Finset.sum_const, nsmul_eq_mul] using h

lemma sum_compl_add {k : ℕ} (x : Fin k → ℝ) (J : Finset (Fin k)) :
    (∑ i ∈ J, x i) + (∑ i ∈ Finset.univ \ J, x i) = ∑ i, x i := by
  have hdisj : Disjoint J (Finset.univ \ J) := disjoint_sdiff_self_right
  rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset (Finset.subset_univ J)]

lemma card_sdiff_univ {k : ℕ} (J : Finset (Fin k)) :
    (Finset.univ \ J).card = k - J.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

lemma case_k8 (x : Fin 8 → ℝ) (hx : ∀ i, (2 / 17 : ℝ) < x i) (hsum : ∑ i, x i = 1) :
    -5 ≤ ∑ J ∈ (Finset.univ : Finset (Fin 8)).powerset,
      (-1 : ℝ) ^ J.card * max 0 (1 - 2 * ∑ i ∈ J, x i) := by
  rw [sum_powerset_eq_sum_range_powersetCard]
  have hfactor : ∀ r ∈ Finset.range 9,
      ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard r,
        (-1 : ℝ) ^ J.card * max 0 (1 - 2 * ∑ i ∈ J, x i) =
      (-1 : ℝ) ^ r * ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard r,
        max 0 (1 - 2 * ∑ i ∈ J, x i) := by
    intro r _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun J hJ => ?_)
    rw [(Finset.mem_powersetCard.mp hJ).2]
  rw [Finset.sum_congr rfl hfactor]
  have hsmall : ∀ r : ℕ, r ≤ 3 → ∀ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard r,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 1 - 2 * ∑ i ∈ J, x i := by
    intro r hr J hJ
    have hcard : J.card = r := (Finset.mem_powersetCard.mp hJ).2
    have hcomp_card : (Finset.univ \ J).card = 8 - r := by
      rw [card_sdiff_univ, hcard]
    have hne : (Finset.univ \ J).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have h0 : (Finset.univ \ J).card = 0 := by rw [he]; simp
      omega
    have hgt : ((Finset.univ \ J).card : ℝ) * (2 / 17 : ℝ) < ∑ i ∈ Finset.univ \ J, x i :=
      sum_gt_card_mul_lower hx hne
    have hge5 : (5 : ℝ) ≤ ((Finset.univ \ J).card : ℝ) := by
      rw [hcomp_card]
      have : 5 ≤ 8 - r := by omega
      exact_mod_cast this
    have hadd := sum_compl_add x J
    rw [hsum] at hadd
    have hpos : 0 ≤ 1 - 2 * ∑ i ∈ J, x i := by nlinarith
    exact max_eq_right hpos
  have hbig : ∀ r : ℕ, 5 ≤ r → ∀ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard r,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 0 := by
    intro r hr J hJ
    have hcard : J.card = r := (Finset.mem_powersetCard.mp hJ).2
    have hne : J.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have h0 : J.card = 0 := by rw [he]; simp
      omega
    have hgt : (J.card : ℝ) * (2 / 17 : ℝ) < ∑ i ∈ J, x i := sum_gt_card_mul_lower hx hne
    have hge5 : (5 : ℝ) ≤ (J.card : ℝ) := by
      rw [hcard]
      exact_mod_cast hr
    have hle : 1 - 2 * ∑ i ∈ J, x i ≤ 0 := by nlinarith
    exact max_eq_left hle
  have hr0 : ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard 0,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 1 := by
    simp
  have hr1 : ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard 1,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 6 := by
    rw [Finset.sum_congr rfl (hsmall 1 (by omega)), sum_powersetCard_one_sub_two]
    simp [hsum]
    norm_num
  have hr2 : ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard 2,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 14 := by
    rw [Finset.sum_congr rfl (hsmall 2 (by omega)), sum_powersetCard_one_sub_two]
    simp [hsum]
    norm_num [Nat.choose]
  have hr3 : ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard 3,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 14 := by
    rw [Finset.sum_congr rfl (hsmall 3 (by omega)), sum_powersetCard_one_sub_two]
    simp [hsum]
    norm_num [Nat.choose]
  have hr4 : 0 ≤ ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4,
      max 0 (1 - 2 * ∑ i ∈ J, x i) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hr5 : ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard 5,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 0 :=
    Finset.sum_eq_zero (hbig 5 (by omega))
  have hr6 : ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard 6,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 0 :=
    Finset.sum_eq_zero (hbig 6 (by omega))
  have hr7 : ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard 7,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 0 :=
    Finset.sum_eq_zero (hbig 7 (by omega))
  have hr8 : ∑ J ∈ (Finset.univ : Finset (Fin 8)).powersetCard 8,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 0 :=
    Finset.sum_eq_zero (hbig 8 (by omega))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [hr0, hr1, hr2, hr3, hr5, hr6, hr7, hr8]
  norm_num
  linarith

-- Part 2: k = 6
noncomputable def F6 (y : Fin 6 → ℝ) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3, max 0 (1 - 2 * ∑ i ∈ J, y i)

lemma Z6_ge_two_sub_F6 (x : Fin 6 → ℝ) (hx : ∀ i, (2 / 17 : ℝ) < x i) (hsum : ∑ i, x i = 1) :
    2 - F6 x ≤ ∑ J ∈ (Finset.univ : Finset (Fin 6)).powerset,
      (-1 : ℝ) ^ J.card * max 0 (1 - 2 * ∑ i ∈ J, x i) := by
  rw [sum_powerset_eq_sum_range_powersetCard]
  have hfactor : ∀ r ∈ Finset.range 7,
      ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard r,
        (-1 : ℝ) ^ J.card * max 0 (1 - 2 * ∑ i ∈ J, x i) =
      (-1 : ℝ) ^ r * ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard r,
        max 0 (1 - 2 * ∑ i ∈ J, x i) := by
    intro r _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun J hJ => ?_)
    rw [(Finset.mem_powersetCard.mp hJ).2]
  rw [Finset.sum_congr rfl hfactor]
  have hr0 : ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 0,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 1 := by
    simp
  have hr1 : ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 1,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 4 := by
    have hpos1 : ∀ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 1,
        max 0 (1 - 2 * ∑ i ∈ J, x i) = 1 - 2 * ∑ i ∈ J, x i := by
      intro J hJ
      have hcard : J.card = 1 := (Finset.mem_powersetCard.mp hJ).2
      have hcomp_card : (Finset.univ \ J).card = 5 := by
        rw [card_sdiff_univ, hcard]
      have hne : (Finset.univ \ J).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have h0 : (Finset.univ \ J).card = 0 := by rw [he]; simp
        omega
      have hgt : ((Finset.univ \ J).card : ℝ) * (2 / 17 : ℝ) < ∑ i ∈ Finset.univ \ J, x i :=
        sum_gt_card_mul_lower hx hne
      rw [hcomp_card] at hgt
      have hadd := sum_compl_add x J
      rw [hsum] at hadd
      exact max_eq_right (by norm_num at hgt; linarith)
    rw [Finset.sum_congr rfl hpos1, sum_powersetCard_one_sub_two]
    simp [hsum]
    norm_num
  have hr2 : 5 ≤ ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2,
      max 0 (1 - 2 * ∑ i ∈ J, x i) := by
    have hge : ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, (1 - 2 * ∑ i ∈ J, x i) ≤
        ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, max 0 (1 - 2 * ∑ i ∈ J, x i) :=
      Finset.sum_le_sum (fun _ _ => le_max_right _ _)
    have heq : ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, (1 - 2 * ∑ i ∈ J, x i) = 5 := by
      rw [sum_powersetCard_one_sub_two]
      simp [hsum]
      norm_num [Nat.choose]
    linarith
  have hr4 : 0 ≤ ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
      max 0 (1 - 2 * ∑ i ∈ J, x i) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hbig : ∀ r : ℕ, 5 ≤ r → ∀ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard r,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 0 := by
    intro r hr J hJ
    have hcard : J.card = r := (Finset.mem_powersetCard.mp hJ).2
    have hne : J.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have h0 : J.card = 0 := by rw [he]; simp
      omega
    have hgt : (J.card : ℝ) * (2 / 17 : ℝ) < ∑ i ∈ J, x i := sum_gt_card_mul_lower hx hne
    have hge5 : (5 : ℝ) ≤ (J.card : ℝ) := by
      rw [hcard]
      exact_mod_cast hr
    exact max_eq_left (by nlinarith)
  have hr5 : ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 5,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 0 :=
    Finset.sum_eq_zero (hbig 5 (by omega))
  have hr6 : ∑ J ∈ (Finset.univ : Finset (Fin 6)).powersetCard 6,
      max 0 (1 - 2 * ∑ i ∈ J, x i) = 0 :=
    Finset.sum_eq_zero (hbig 6 (by omega))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [hr0, hr1, hr5, hr6]
  unfold F6
  norm_num
  linarith

lemma max_zero_convex {θ a b : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    max 0 (θ * a + (1 - θ) * b) ≤ θ * max 0 a + (1 - θ) * max 0 b := by
  apply max_le
  · have ha : 0 ≤ θ * max 0 a := mul_nonneg h0 (le_max_left _ _)
    have hb : 0 ≤ (1 - θ) * max 0 b := mul_nonneg (by linarith) (le_max_left _ _)
    linarith
  · have ha : θ * a ≤ θ * max 0 a := mul_le_mul_of_nonneg_left (le_max_right _ _) h0
    have hb : (1 - θ) * b ≤ (1 - θ) * max 0 b :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    linarith

lemma F6_convex {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (y₁ y₂ : Fin 6 → ℝ) :
    F6 (fun i => θ * y₁ i + (1 - θ) * y₂ i) ≤ θ * F6 y₁ + (1 - θ) * F6 y₂ := by
  unfold F6
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun J _ => ?_)
  have hlin : 1 - 2 * ∑ i ∈ J, (θ * y₁ i + (1 - θ) * y₂ i) =
      θ * (1 - 2 * ∑ i ∈ J, y₁ i) + (1 - θ) * (1 - 2 * ∑ i ∈ J, y₂ i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hlin]
  exact max_zero_convex h0 h1

noncomputable def interior6 (y : Fin 6 → ℝ) : Finset (Fin 6) :=
  Finset.univ.filter (fun j => (2 / 17 : ℝ) < y j ∧ y j < 1 / 3)

lemma F6_vertex_le_two (y : Fin 6 → ℝ)
    (hlo : ∀ i, (2 / 17 : ℝ) ≤ y i) (hhi : ∀ i, y i ≤ 1 / 3) (hsum : ∑ i, y i = 1)
    (hint : (interior6 y).card ≤ 1) : F6 y ≤ 2 := by
  let A : Finset (Fin 6) := Finset.univ.filter (fun j => y j = 1 / 3)
  let B : Finset (Fin 6) := Finset.univ.filter (fun j => y j = 2 / 17)
  let C : Finset (Fin 6) := interior6 y
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    have h1 : y j = 1 / 3 := (Finset.mem_filter.mp hjA).2
    have h2 : y j = 2 / 17 := (Finset.mem_filter.mp hjB).2
    linarith
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro j hjA hjC
    have h1 : y j = 1 / 3 := (Finset.mem_filter.mp hjA).2
    have h2 : y j < 1 / 3 := (Finset.mem_filter.mp hjC).2.2
    linarith
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro j hjB hjC
    have h1 : y j = 2 / 17 := (Finset.mem_filter.mp hjB).2
    have h2 : 2 / 17 < y j := (Finset.mem_filter.mp hjC).2.1
    linarith
  have hABC_union : A ∪ B ∪ C = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, C, interior6, Finset.mem_filter,
      true_and]
    have h1 := hlo j
    have h2 := hhi j
    rcases eq_or_lt_of_le h2 with heq2 | hlt2
    · left; left; exact heq2
    · rcases eq_or_lt_of_le h1 with heq1 | hlt1
      · left; right; exact heq1.symm
      · right; exact ⟨hlt1, hlt2⟩
  have hAB_disj_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hcard_sum : A.card + B.card + C.card = 6 := by
    have h1 : (A ∪ B ∪ C).card = 6 := by rw [hABC_union]; simp
    rw [Finset.card_union_of_disjoint hAB_disj_C, Finset.card_union_of_disjoint hAB] at h1
    exact h1
  have hsum_split : (∑ j ∈ A, y j) + (∑ j ∈ B, y j) + (∑ j ∈ C, y j) = 1 := by
    rw [← Finset.sum_union hAB, ← Finset.sum_union hAB_disj_C, hABC_union, hsum]
  have hsumA : ∑ j ∈ A, y j = (A.card : ℝ) * (1 / 3) := by
    have : ∑ j ∈ A, y j = ∑ _ ∈ A, (1 / 3 : ℝ) :=
      Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have hsumB : ∑ j ∈ B, y j = (B.card : ℝ) * (2 / 17) := by
    have : ∑ j ∈ B, y j = ∑ _ ∈ B, (2 / 17 : ℝ) :=
      Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have hsumC_lo : (C.card : ℝ) * (2 / 17) ≤ ∑ j ∈ C, y j := sum_ge_card_mul_lower hlo C
  have hsumC_hi : ∑ j ∈ C, y j ≤ (C.card : ℝ) * (1 / 3) := by
    have h := Finset.sum_le_sum (s := C) (fun j _ => hhi j)
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hA_le1 : A.card ≤ 1 := by
    by_contra h
    push Not at h
    have hA2 : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h
    have hBC4 : (B.card : ℝ) + (C.card : ℝ) = 6 - (A.card : ℝ) := by
      have : (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) = 6 := by exact_mod_cast hcard_sum
      linarith
    linarith
  have hA_ge1 : 1 ≤ A.card := by
    by_contra h
    push Not at h
    have hA0 : A.card = 0 := by omega
    have hC1 : (C.card : ℝ) ≤ 1 := by exact_mod_cast hint
    have hB_eq : (B.card : ℝ) = 6 - (C.card : ℝ) := by
      have : (B.card : ℝ) + (C.card : ℝ) = 6 := by
        have : B.card + C.card = 6 := by omega
        exact_mod_cast this
      linarith
    have hA0r : (A.card : ℝ) = 0 := by exact_mod_cast hA0
    linarith
  have hA_eq1 : A.card = 1 := by omega
  have hC_ge1 : 1 ≤ C.card := by
    by_contra h
    push Not at h
    have hC0 : C.card = 0 := by omega
    have hB5 : B.card = 5 := by omega
    have hCempty : C = ∅ := Finset.card_eq_zero.mp hC0
    have hsumC0 : ∑ j ∈ C, y j = 0 := by rw [hCempty]; simp
    have hA1r : (A.card : ℝ) = 1 := by exact_mod_cast hA_eq1
    have hB5r : (B.card : ℝ) = 5 := by exact_mod_cast hB5
    linarith
  have hC_le1 : C.card ≤ 1 := hint
  have hC_eq1 : C.card = 1 := by omega
  have hB_eq4 : B.card = 4 := by omega
  rcases Finset.card_eq_one.mp hA_eq1 with ⟨a, hA_sing⟩
  rcases Finset.card_eq_one.mp hC_eq1 with ⟨c, hC_sing⟩
  have ha_mem : a ∈ A := by rw [hA_sing]; exact Finset.mem_singleton_self a
  have hc_mem : c ∈ C := by rw [hC_sing]; exact Finset.mem_singleton_self c
  have hya : y a = 1 / 3 := (Finset.mem_filter.mp ha_mem).2
  have hac : a ≠ c := by
    intro heq
    rw [heq] at ha_mem
    exact Finset.disjoint_left.mp hAC ha_mem hc_mem
  have hyc : y c = 10 / 51 := by
    have hsumC_c : ∑ j ∈ C, y j = y c := by rw [hC_sing]; simp
    have hA1r : (A.card : ℝ) = 1 := by exact_mod_cast hA_eq1
    have hB4r : (B.card : ℝ) = 4 := by exact_mod_cast hB_eq4
    linarith
  have hB_mem : ∀ j : Fin 6, j ∈ B ↔ j ≠ a ∧ j ≠ c := by
    intro j
    constructor
    · intro hj
      refine ⟨?_, ?_⟩
      · intro hja; rw [hja] at hj; exact Finset.disjoint_left.mp hAB ha_mem hj
      · intro hjc; rw [hjc] at hj; exact Finset.disjoint_left.mp hBC hj hc_mem
    · rintro ⟨hja, hjc⟩
      have hmem : j ∈ A ∪ B ∪ C := by rw [hABC_union]; exact Finset.mem_univ j
      simp only [Finset.mem_union, hA_sing, hC_sing, Finset.mem_singleton] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact absurd h1 hja
      · exact h2
      · exact absurd h3 hjc
  -- Split powersetCard 3 univ into (a ∈ J) and (a ∉ J)
  unfold F6
  let P3 : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 3
  rw [← Finset.sum_filter_add_sum_filter_not P3 (fun J => a ∈ J)]
  have hpart_a : ∑ J ∈ P3.filter (fun J => a ∈ J), max 0 (1 - 2 * ∑ i ∈ J, y i) = 0 := by
    refine Finset.sum_eq_zero (fun J hJ => ?_)
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
    have haJ : a ∈ J := hJ.2
    have hcard_er : (J.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem haJ, hJ.1.2]
    have hge_er : ((J.erase a).card : ℝ) * (2 / 17 : ℝ) ≤ ∑ i ∈ J.erase a, y i :=
      sum_ge_card_mul_lower hlo (J.erase a)
    have hsplitJ : ∑ i ∈ J, y i = y a + ∑ i ∈ J.erase a, y i := by
      rw [← Finset.add_sum_erase J y haJ]
    rw [hcard_er] at hge_er
    exact max_eq_left (by norm_num at hge_er; linarith)
  rw [hpart_a, zero_add]
  -- Now split P3.filter (a ∉ ·) into (c ∈ J) and (c ∉ J)
  let Q3 : Finset (Finset (Fin 6)) := P3.filter (fun J => a ∉ J)
  rw [← Finset.sum_filter_add_sum_filter_not Q3 (fun J => c ∈ J)]
  have hpart_c : ∑ J ∈ Q3.filter (fun J => c ∈ J), max 0 (1 - 2 * ∑ i ∈ J, y i) = 42 / 51 := by
    have hconst : ∀ J ∈ Q3.filter (fun J => c ∈ J), max 0 (1 - 2 * ∑ i ∈ J, y i) = 7 / 51 := by
      intro J hJ
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hJ
      have hcJ : c ∈ J := hJ.2
      have haJ : a ∉ J := hJ.1.2
      have hcard_er : (J.erase c).card = 2 := by
        rw [Finset.card_erase_of_mem hcJ, hJ.1.1.2]
      have hsubB : J.erase c ⊆ B := by
        intro j hj
        rw [Finset.mem_erase] at hj
        exact (hB_mem j).mpr ⟨fun hja => haJ (hja ▸ hj.2), hj.1⟩
      have hsum_er : ∑ i ∈ J.erase c, y i = 4 / 17 := by
        have h1 : ∑ i ∈ J.erase c, y i = ∑ _ ∈ J.erase c, (2 / 17 : ℝ) :=
          Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp (hsubB hj)).2)
        rw [h1, Finset.sum_const, hcard_er, nsmul_eq_mul]
        norm_num
      have hsplitJ : ∑ i ∈ J, y i = y c + ∑ i ∈ J.erase c, y i := by
        rw [← Finset.add_sum_erase J y hcJ]
      have hval : 1 - 2 * ∑ i ∈ J, y i = 7 / 51 := by linarith
      rw [hval]
      exact max_eq_right (by norm_num)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_qc : (Q3.filter (fun J => c ∈ J)).card = 6 := by
      have hbij : (Q3.filter (fun J => c ∈ J)).card = (B.powersetCard 2).card := by
        refine Finset.card_bij (fun J _ => J.erase c) ?_ ?_ ?_
        · intro J hJ
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hJ
          rw [Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro j hj
            rw [Finset.mem_erase] at hj
            exact (hB_mem j).mpr ⟨fun hja => hJ.1.2 (hja ▸ hj.2), hj.1⟩
          · rw [Finset.card_erase_of_mem hJ.2, hJ.1.1.2]
        · intro J₁ hJ₁ J₂ hJ₂ heq
          rw [Finset.mem_filter] at hJ₁ hJ₂
          rw [← Finset.insert_erase hJ₁.2, ← Finset.insert_erase hJ₂.2, heq]
        · intro K hK
          rw [Finset.mem_powersetCard] at hK
          have hcK : c ∉ K := fun h => ((hB_mem c).mp (hK.1 h)).2 rfl
          have haK : a ∉ K := fun h => ((hB_mem a).mp (hK.1 h)).1 rfl
          refine ⟨insert c K, ?_, Finset.erase_insert hcK⟩
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, Finset.mem_insert_self c K⟩
          · rw [Finset.card_insert_of_notMem hcK, hK.2]
          · intro ha_ins
            rcases Finset.mem_insert.mp ha_ins with h1 | h2
            · exact hac h1
            · exact haK h2
      rw [hbij, Finset.card_powersetCard, hB_eq4]
      norm_num [Nat.choose]
    rw [hcard_qc]
    norm_num
  have hpart_nc : ∑ J ∈ Q3.filter (fun J => c ∉ J), max 0 (1 - 2 * ∑ i ∈ J, y i) = 60 / 51 := by
    have heqB3 : Q3.filter (fun J => c ∉ J) = B.powersetCard 3 := by
      ext J
      simp only [Q3, P3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨hcard, haJ⟩, hcJ⟩
        refine ⟨?_, hcard⟩
        intro j hj
        exact (hB_mem j).mpr ⟨fun hja => haJ (hja ▸ hj), fun hjc => hcJ (hjc ▸ hj)⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨hcard, fun h => ((hB_mem a).mp (hsub h)).1 rfl⟩,
               fun h => ((hB_mem c).mp (hsub h)).2 rfl⟩
    rw [heqB3]
    have hconst : ∀ J ∈ B.powersetCard 3, max 0 (1 - 2 * ∑ i ∈ J, y i) = 15 / 51 := by
      intro J hJ
      rw [Finset.mem_powersetCard] at hJ
      have hsumJ : ∑ i ∈ J, y i = 6 / 17 := by
        have h1 : ∑ i ∈ J, y i = ∑ _ ∈ J, (2 / 17 : ℝ) :=
          Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp (hJ.1 hj)).2)
        rw [h1, Finset.sum_const, hJ.2, nsmul_eq_mul]
        norm_num
      have hval : 1 - 2 * ∑ i ∈ J, y i = 15 / 51 := by linarith
      rw [hval]
      exact max_eq_right (by norm_num)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hB_eq4, nsmul_eq_mul]
    norm_num [Nat.choose]
  linarith

lemma F6_le_two_of_box :
    ∀ n : ℕ, ∀ y : Fin 6 → ℝ,
      (∀ i, (2 / 17 : ℝ) ≤ y i) → (∀ i, y i ≤ 1 / 3) → (∑ i, y i = 1) →
      (interior6 y).card ≤ n → F6 y ≤ 2 := by
  intro n
  induction n with
  | zero =>
      intro y hlo hhi hsum hcard
      exact F6_vertex_le_two y hlo hhi hsum (by omega)
  | succ m ih =>
      intro y hlo hhi hsum hcard
      by_cases hle1 : (interior6 y).card ≤ 1
      · exact F6_vertex_le_two y hlo hhi hsum hle1
      · have hgt1 : 1 < (interior6 y).card := by omega
        rcases Finset.one_lt_card.mp hgt1 with ⟨p, hp, q, hq, hpq⟩
        have hp_int := (Finset.mem_filter.mp hp).2
        have hq_int := (Finset.mem_filter.mp hq).2
        let tp : ℝ := min (1 / 3 - y p) (y q - 2 / 17)
        let tm : ℝ := min (y p - 2 / 17) (1 / 3 - y q)
        have htp : 0 < tp := lt_min (by linarith [hp_int.2]) (by linarith [hq_int.1])
        have htm : 0 < tm := lt_min (by linarith [hp_int.1]) (by linarith [hq_int.2])
        let yp : Fin 6 → ℝ := fun i => if i = p then y p + tp else if i = q then y q - tp else y i
        let ym : Fin 6 → ℝ := fun i => if i = p then y p - tm else if i = q then y q + tm else y i
        have hsum_upd : ∀ (δ : ℝ),
            (∑ i : Fin 6, if i = p then y p + δ else if i = q then y q - δ else y i) = 1 := by
          intro δ
          have h1 : (∑ i : Fin 6, if i = p then y p + δ else if i = q then y q - δ else y i) =
              ∑ i : Fin 6, (y i + (if i = p then δ else 0) + (if i = q then -δ else 0)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases hip : i = p
            · subst hip; simp [hpq]
            · by_cases hiq : i = q
              · subst hiq; simp [Ne.symm hpq]; ring
              · simp [hip, hiq]
          rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum]
          simp
        have hsum_yp : ∑ i, yp i = 1 := hsum_upd tp
        have hsum_ym : ∑ i, ym i = 1 := by
          have h := hsum_upd (-tm)
          have heq : (fun i : Fin 6 => if i = p then y p + (-tm) else if i = q then y q - (-tm) else y i) = ym := by
            ext i; dsimp [ym]; split_ifs <;> ring
          rwa [heq] at h
        have hlo_yp : ∀ i, (2 / 17 : ℝ) ≤ yp i := by
          intro i
          dsimp [yp]
          split_ifs with hip hiq
          · linarith [hp_int.1]
          · have : tp ≤ y q - 2 / 17 := min_le_right _ _
            linarith
          · exact hlo i
        have hhi_yp : ∀ i, yp i ≤ 1 / 3 := by
          intro i
          dsimp [yp]
          split_ifs with hip hiq
          · have : tp ≤ 1 / 3 - y p := min_le_left _ _
            linarith
          · linarith [hq_int.2]
          · exact hhi i
        have hlo_ym : ∀ i, (2 / 17 : ℝ) ≤ ym i := by
          intro i
          dsimp [ym]
          split_ifs with hip hiq
          · have : tm ≤ y p - 2 / 17 := min_le_left _ _
            linarith
          · linarith [hq_int.1]
          · exact hlo i
        have hhi_ym : ∀ i, ym i ≤ 1 / 3 := by
          intro i
          dsimp [ym]
          split_ifs with hip hiq
          · linarith [hp_int.2]
          · have : tm ≤ 1 / 3 - y q := min_le_right _ _
            linarith
          · exact hhi i
        have hint_yp_sub : interior6 yp ⊆ interior6 y := by
          intro i hi
          rw [interior6, Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_cases hip : i = p
          · subst hip; exact hp_int
          · by_cases hiq : i = q
            · subst hiq; exact hq_int
            · simpa [yp, hip, hiq] using hi.2
        have hint_ym_sub : interior6 ym ⊆ interior6 y := by
          intro i hi
          rw [interior6, Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_cases hip : i = p
          · subst hip; exact hp_int
          · by_cases hiq : i = q
            · subst hiq; exact hq_int
            · simpa [ym, hip, hiq] using hi.2
        have hint_yp_lt : (interior6 yp).card < (interior6 y).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hint_yp_sub, ?_⟩)
          intro heq
          rcases min_cases (1 / 3 - y p) (y q - 2 / 17) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have hp_in : p ∈ interior6 yp := heq.symm ▸ hp
            have hlt : yp p < 1 / 3 := (Finset.mem_filter.mp hp_in).2.2
            have hval : yp p = 1 / 3 := by
              have h1 : yp p = y p + tp := by dsimp [yp]; simp
              rw [h1]; dsimp [tp]; rw [hmin]; ring
            linarith
          · have hq_in : q ∈ interior6 yp := heq.symm ▸ hq
            have hgt : 2 / 17 < yp q := (Finset.mem_filter.mp hq_in).2.1
            have hval : yp q = 2 / 17 := by
              have h1 : yp q = y q - tp := by dsimp [yp]; simp [Ne.symm hpq]
              rw [h1]; dsimp [tp]; rw [hmin]; ring
            linarith
        have hint_ym_lt : (interior6 ym).card < (interior6 y).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hint_ym_sub, ?_⟩)
          intro heq
          rcases min_cases (y p - 2 / 17) (1 / 3 - y q) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have hp_in : p ∈ interior6 ym := heq.symm ▸ hp
            have hgt : 2 / 17 < ym p := (Finset.mem_filter.mp hp_in).2.1
            have hval : ym p = 2 / 17 := by
              have h1 : ym p = y p - tm := by dsimp [ym]; simp
              rw [h1]; dsimp [tm]; rw [hmin]; ring
            linarith
          · have hq_in : q ∈ interior6 ym := heq.symm ▸ hq
            have hlt : ym q < 1 / 3 := (Finset.mem_filter.mp hq_in).2.2
            have hval : ym q = 1 / 3 := by
              have h1 : ym q = y q + tm := by dsimp [ym]; simp [Ne.symm hpq]
              rw [h1]; dsimp [tm]; rw [hmin]; ring
            linarith
        have hFyp : F6 yp ≤ 2 := ih yp hlo_yp hhi_yp hsum_yp (by omega)
        have hFym : F6 ym ≤ 2 := ih ym hlo_ym hhi_ym hsum_ym (by omega)
        let θ : ℝ := tm / (tp + tm)
        have hden : 0 < tp + tm := by linarith
        have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt htm) (le_of_lt hden)
        have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hcomb : y = fun i => θ * yp i + (1 - θ) * ym i := by
          ext i
          dsimp [yp, ym, θ]
          have hden_ne : tp + tm ≠ 0 := ne_of_gt hden
          split_ifs with hip hiq
          · subst hip; field_simp [hden_ne]; ring
          · subst hiq; field_simp [hden_ne]; ring
          · field_simp [hden_ne]; ring
        have hconv : F6 y ≤ θ * F6 yp + (1 - θ) * F6 ym := by
          conv_lhs => rw [hcomb]
          exact F6_convex hθ0 hθ1 yp ym
        nlinarith

lemma case_k6 (x : Fin 6 → ℝ) (hx : ∀ i, (2 / 17 : ℝ) < x i) (hsum : ∑ i, x i = 1)
    (i₀ : Fin 6) (hmax : ∀ j, x j ≤ x i₀) :
    max 0 (-(∑ J ∈ (Finset.univ : Finset (Fin 6)).powerset,
      (-1 : ℝ) ^ J.card * max 0 (1 - 2 * ∑ i ∈ J, x i))) ≤ 12 * max 0 (x i₀ - 1 / 3) := by
  have hZ : 2 - F6 x ≤ ∑ J ∈ (Finset.univ : Finset (Fin 6)).powerset,
      (-1 : ℝ) ^ J.card * max 0 (1 - 2 * ∑ i ∈ J, x i) := Z6_ge_two_sub_F6 x hx hsum
  by_cases hle : x i₀ ≤ 1 / 3
  · have hF : F6 x ≤ 2 :=
      F6_le_two_of_box 6 x (fun i => le_of_lt (hx i)) (fun i => (hmax i).trans hle) hsum
        ((Finset.card_le_univ _).trans (by simp))
    have hZ_nn : 0 ≤ ∑ J ∈ (Finset.univ : Finset (Fin 6)).powerset,
        (-1 : ℝ) ^ J.card * max 0 (1 - 2 * ∑ i ∈ J, x i) := by linarith
    have h1 : max 0 (-(∑ J ∈ (Finset.univ : Finset (Fin 6)).powerset,
        (-1 : ℝ) ^ J.card * max 0 (1 - 2 * ∑ i ∈ J, x i))) = 0 := max_eq_left (by linarith)
    rw [h1]
    exact mul_nonneg (by norm_num) (le_max_left _ _)
  · push Not at hle
    have hF_eq : F6 x = 12 * x i₀ - 2 := by
      unfold F6
      let P3 : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 3
      rw [← Finset.sum_filter_add_sum_filter_not P3 (fun J => i₀ ∈ J)]
      have hpart_in : ∑ J ∈ P3.filter (fun J => i₀ ∈ J), max 0 (1 - 2 * ∑ i ∈ J, x i) = 0 := by
        refine Finset.sum_eq_zero (fun J hJ => ?_)
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
        have hcard_er : (J.erase i₀).card = 2 := by
          rw [Finset.card_erase_of_mem hJ.2, hJ.1.2]
        have hge_er : ((J.erase i₀).card : ℝ) * (2 / 17 : ℝ) ≤ ∑ i ∈ J.erase i₀, x i :=
          sum_ge_card_mul_lower (fun i => le_of_lt (hx i)) (J.erase i₀)
        rw [hcard_er] at hge_er
        have hsplitJ : ∑ i ∈ J, x i = x i₀ + ∑ i ∈ J.erase i₀, x i := by
          rw [← Finset.add_sum_erase J x hJ.2]
        exact max_eq_left (by norm_num at hge_er; linarith)
      rw [hpart_in, zero_add]
      have hfilter_eq : P3.filter (fun J => i₀ ∉ J) = (Finset.univ.erase i₀).powersetCard 3 := by
        ext J
        simp only [P3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro ⟨hcard, hni⟩
          refine ⟨?_, hcard⟩
          intro j hj
          exact Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hj), Finset.mem_univ j⟩
        · rintro ⟨hsub, hcard⟩
          exact ⟨hcard, fun h => (Finset.mem_erase.mp (hsub h)).1 rfl⟩
      rw [hfilter_eq]
      have hpos_out : ∀ J ∈ (Finset.univ.erase i₀).powersetCard 3,
          max 0 (1 - 2 * ∑ i ∈ J, x i) = 1 - 2 * ∑ i ∈ J, x i := by
        intro J hJ
        rw [Finset.mem_powersetCard] at hJ
        let K : Finset (Fin 6) := (Finset.univ.erase i₀) \ J
        have hcardK : K.card = 2 := by
          dsimp [K]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJ.1,
            Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin, hJ.2]
        have hgeK : (K.card : ℝ) * (2 / 17 : ℝ) ≤ ∑ i ∈ K, x i :=
          sum_ge_card_mul_lower (fun i => le_of_lt (hx i)) K
        rw [hcardK] at hgeK
        have hsum_er : (∑ i ∈ J, x i) + (∑ i ∈ K, x i) = ∑ i ∈ Finset.univ.erase i₀, x i := by
          dsimp [K]
          rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hJ.1]
        have hsum_er_val : ∑ i ∈ Finset.univ.erase i₀, x i = 1 - x i₀ := by
          have h1 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)
          linarith
        exact max_eq_right (by norm_num at hgeK; linarith)
      rw [Finset.sum_congr rfl hpos_out, sum_powersetCard_one_sub_two]
      have hcard_er : (Finset.univ.erase i₀ : Finset (Fin 6)).card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      have hsum_er_val : ∑ i ∈ Finset.univ.erase i₀, x i = 1 - x i₀ := by
        have h1 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)
        linarith
      rw [hcard_er, hsum_er_val]
      norm_num [Nat.choose]
      ring
    have hmax_r : max 0 (x i₀ - 1 / 3) = x i₀ - 1 / 3 := max_eq_right (by linarith)
    rw [hmax_r]
    apply max_le
    · linarith
    · linarith

end SignedSixAndEightProof

theorem Conjectures.TwinPrimes.SignedSixAndEightFactorLosses : (by
  classical
  exact
    ∀ (k : ℕ) (x : Fin k → ℝ), (∀ i, 2/17 < x i) → (∑ i, x i) = 1 →
    let Z := ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
     (-1:ℝ)^J.card * max 0 (1-2*(∑ i ∈ J, x i))
    (k = 6 → ∀ i : Fin k, (∀ j, x j ≤ x i) →
     max 0 (-Z) ≤ 12 * max 0 (x i-1/3)) ∧
    (k = 8 → -5 ≤ Z)) := by
  classical
  intro k x hx hsum
  dsimp only
  constructor
  · intro hk
    subst hk
    intro i hmax
    exact SignedSixAndEightProof.case_k6 x hx hsum i hmax
  · intro hk
    subst hk
    exact SignedSixAndEightProof.case_k8 x hx hsum
