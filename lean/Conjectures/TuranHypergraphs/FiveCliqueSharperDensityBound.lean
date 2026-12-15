import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace FiveCliqueSharper

/-! ### Helper: Cauchy-Schwarz in `ℕ` -/

lemma sq_sum_le_card_mul_sum_sq_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  have hz : ((∑ x ∈ s, (f x : ℤ)) ^ 2) ≤ (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    have hexp : (∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
        2 * ((s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
      have h1 : ∀ x ∈ s, (∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
          (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) +
            ∑ y ∈ s, (f y : ℤ) ^ 2 := by
        intro x _
        have : ∀ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
            (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) + (f y : ℤ) ^ 2 := fun y _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hcross : (∑ x ∈ s, 2 * (f x : ℤ) * ∑ y ∈ s, (f y : ℤ)) =
          2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
        rw [← Finset.sum_mul]
        have : (∑ x ∈ s, 2 * (f x : ℤ)) = 2 * ∑ x ∈ s, (f x : ℤ) := by rw [Finset.mul_sum]
        rw [this]; ring
      rw [hcross]; ring
    linarith
  exact_mod_cast hz

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  have h1 := Nat.choose_two_right n
  have h2 : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  rcases h2 with ⟨m, hm⟩
  have hsq : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => simp
    | succ k => simp; ring
  omega

lemma choose_three_mul_six (N : ℕ) : 6 * N.choose 3 = N * (N - 1) * (N - 2) := by
  have h3 : Nat.descFactorial N 3 = N * (N - 1) * (N - 2) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    ring
  have hc := Nat.descFactorial_eq_factorial_mul_choose N 3
  have hf : Nat.factorial 3 = 6 := by decide
  rw [hf, h3] at hc
  exact hc.symm

lemma choose_five_mul_120 (N : ℕ) :
    120 * N.choose 5 = N * (N - 1) * (N - 2) * (N - 3) * (N - 4) := by
  have h5 : Nat.descFactorial N 5 = N * (N - 1) * (N - 2) * (N - 3) * (N - 4) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    ring
  have hc := Nat.descFactorial_eq_factorial_mul_choose N 5
  have hf : Nat.factorial 5 = 120 := by decide
  rw [hf, h5] at hc
  exact hc.symm

/-! ### Local 5-set deficit inequality for ANY 5-subset `U` -/

lemma local_five_set_ineq {N : ℕ} (F : Finset (Finset (Fin N)))
    (hF : ∀ e ∈ F, e.card = 3)
    {U : Finset (Fin N)} (hU5 : U.card = 5) (hfreeU : ¬ U.powersetCard 3 ⊆ F) :
    let H := U.powersetCard 3 ∩ F
    let QuadsU := U.powersetCard 4
    let t1U := (QuadsU.filter (fun S => (S.powersetCard 3 ∩ F).card = 1)).card
    let t2U := (QuadsU.filter (fun S => (S.powersetCard 3 ∩ F).card = 2)).card
    let t4U := (QuadsU.filter (fun S => S.powersetCard 3 ⊆ F)).card
    H.card + t4U.choose 2 ≤ 6 + 2 * t4U + t1U + t2U := by
  classical
  intro H QuadsU t1U t2U t4U
  let t0U := (QuadsU.filter (fun S => (S.powersetCard 3 ∩ F).card = 0)).card
  let t3U := (QuadsU.filter (fun S => (S.powersetCard 3 ∩ F).card = 3)).card
  have hQcard : QuadsU.card = 5 := by
    rw [Finset.card_powersetCard, hU5]; decide
  have hSH : ∀ S ∈ QuadsU, S.powersetCard 3 ∩ F = S.powersetCard 3 ∩ H := by
    intro S hS
    have hSU : S ⊆ U := (Finset.mem_powersetCard.mp hS).1
    ext e
    simp only [H, Finset.mem_inter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨heS, he3⟩, heF⟩ => ⟨⟨heS, he3⟩, ⟨⟨heS.trans hSU, he3⟩, heF⟩⟩,
      fun ⟨h1, ⟨_, heF⟩⟩ => ⟨h1, heF⟩⟩
  have hc_le : ∀ S ∈ QuadsU, (S.powersetCard 3 ∩ F).card ≤ 4 := by
    intro S hS
    have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
    calc (S.powersetCard 3 ∩ F).card
        ≤ (S.powersetCard 3).card := Finset.card_le_card Finset.inter_subset_left
      _ = S.card.choose 3 := Finset.card_powersetCard 3 S
      _ = 4 := by rw [hS4]; decide
  have ht4_eq : t4U = (QuadsU.filter (fun S => (S.powersetCard 3 ∩ F).card = 4)).card := by
    dsimp only [t4U]
    congr 1; ext S
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hSQ, hsub⟩
      have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hSQ).2
      refine ⟨hSQ, ?_⟩
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_powersetCard, hS4]; decide
    · rintro ⟨hSQ, h4⟩
      have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hSQ).2
      have hcard3 : (S.powersetCard 3).card = 4 := by rw [Finset.card_powersetCard, hS4]; decide
      have heq : S.powersetCard 3 ∩ F = S.powersetCard 3 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h4, hcard3])
      exact ⟨hSQ, heq ▸ Finset.inter_subset_right⟩
  have hpart : t0U + t1U + t2U + t3U + t4U = 5 := by
    have hsum : QuadsU.card = ∑ i ∈ Finset.range 5,
        (QuadsU.filter (fun S => (S.powersetCard 3 ∩ F).card = i)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext S
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hS => ⟨(S.powersetCard 3 ∩ F).card, Nat.lt_succ_of_le (hc_le S hS), hS, rfl⟩,
          fun ⟨_, _, hS, _⟩ => hS⟩
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hQcard] at hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    rw [ht4_eq]
    dsimp only [t0U, t1U, t2U, t3U]
    omega
  have hdouble : t1U + 2 * t2U + 3 * t3U + 4 * t4U = 2 * H.card := by
    have h1 : (∑ S ∈ QuadsU, (S.powersetCard 3 ∩ F).card) =
        t1U + 2 * t2U + 3 * t3U + 4 * t4U := by
      have hsub : ∀ S ∈ QuadsU, (S.powersetCard 3 ∩ F).card =
          ∑ i ∈ Finset.range 5, if (S.powersetCard 3 ∩ F).card = i then i else 0 := by
        intro S hS
        rw [Finset.sum_ite_eq (Finset.range 5) ((S.powersetCard 3 ∩ F).card)]
        simp [Nat.lt_succ_of_le (hc_le S hS)]
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      have hterm : ∀ i ∈ Finset.range 5,
          (∑ S ∈ QuadsU, if (S.powersetCard 3 ∩ F).card = i then i else 0) =
          i * (QuadsU.filter (fun S => (S.powersetCard 3 ∩ F).card = i)).card := by
        intro i _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [ht4_eq]
      dsimp only [t1U, t2U, t3U]
      ring
    have h2 : (∑ S ∈ QuadsU, (S.powersetCard 3 ∩ F).card) = 2 * H.card := by
      calc (∑ S ∈ QuadsU, (S.powersetCard 3 ∩ F).card)
          = ∑ S ∈ QuadsU, ∑ e ∈ H, if e ⊆ S then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [hSH S hS, Finset.card_eq_sum_ones]
              have heq : S.powersetCard 3 ∩ H = H.filter (fun e => e ⊆ S) := by
                ext e
                simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_filter]
                exact ⟨fun ⟨⟨heS, _⟩, heH⟩ => ⟨heH, heS⟩,
                  fun ⟨heH, heS⟩ => ⟨⟨heS, hF e (Finset.mem_inter.mp heH).2⟩, heH⟩⟩
              rw [heq, Finset.sum_filter]
        _ = ∑ e ∈ H, ∑ S ∈ QuadsU, if e ⊆ S then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ H, 2 := by
              apply Finset.sum_congr rfl
              intro e heH
              rcases Finset.mem_powersetCard.mp (Finset.mem_inter.mp heH).1 with ⟨heU, he3⟩
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              have hcompl : (U \ e).card = 2 := by
                rw [Finset.card_sdiff_of_subset heU, hU5, he3]
              rw [← hcompl]
              symm
              refine Finset.card_bij (fun v _ => insert v e) ?_ ?_ ?_
              · intro v hv
                rcases Finset.mem_sdiff.mp hv with ⟨hvU, hve⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨Finset.insert_subset hvU heU,
                    by rw [Finset.card_insert_of_notMem hve, he3]⟩, Finset.subset_insert _ _⟩
              · intro v1 hv1 v2 hv2 heq
                have h1 : v1 ∈ insert v2 e := heq ▸ Finset.mem_insert_self _ _
                rcases Finset.mem_insert.mp h1 with rfl | hv1e
                · rfl
                · exact absurd hv1e (Finset.mem_sdiff.mp hv1).2
              · intro S hS
                rcases Finset.mem_filter.mp hS with ⟨hS4, heS⟩
                rcases Finset.mem_powersetCard.mp hS4 with ⟨hSU, hSc⟩
                have hdiff : (S \ e).card = 1 := by
                  rw [Finset.card_sdiff_of_subset heS, hSc, he3]
                obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
                have hvm : v ∈ S \ e := hv.symm ▸ Finset.mem_singleton_self v
                rcases Finset.mem_sdiff.mp hvm with ⟨hvS, hve⟩
                refine ⟨v, Finset.mem_sdiff.mpr ⟨hSU hvS, hve⟩, ?_⟩
                exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hvS heS)
                  (by rw [hSc, Finset.card_insert_of_notMem hve, he3])
        _ = 2 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have ht4_le : t4U ≤ 3 := by
    obtain ⟨e0, he03, he0nF⟩ := Finset.not_subset.mp hfreeU
    rcases Finset.mem_powersetCard.mp he03 with ⟨he0U, he0c⟩
    have hcompl : (U \ e0).card = 2 := by rw [Finset.card_sdiff_of_subset he0U, hU5, he0c]
    obtain ⟨u, v, huv, hcompl_eq⟩ := Finset.card_eq_two.mp hcompl
    have hum := Finset.mem_sdiff.mp (hcompl_eq.symm ▸ Finset.mem_insert_self _ _)
    have hvm := Finset.mem_sdiff.mp
      (hcompl_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let S1 := insert u e0
    let S2 := insert v e0
    have hS1neS2 : S1 ≠ S2 := by
      intro heq
      dsimp only [S1, S2] at heq
      have : u ∈ insert v e0 := heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp this with rfl | hue
      · exact huv rfl
      · exact hum.2 hue
    have hS1Q : S1 ∈ QuadsU := Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hum.1 he0U, by rw [Finset.card_insert_of_notMem hum.2, he0c]⟩
    have hS2Q : S2 ∈ QuadsU := Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hvm.1 he0U, by rw [Finset.card_insert_of_notMem hvm.2, he0c]⟩
    have hsub : QuadsU.filter (fun S => S.powersetCard 3 ⊆ F) ⊆ QuadsU \ {S1, S2} := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSQ, hSF⟩
      refine Finset.mem_sdiff.mpr ⟨hSQ, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => he0nF (hSF (Finset.mem_powersetCard.mpr ⟨h ▸ Finset.subset_insert _ _, he0c⟩)),
        fun h => he0nF (hSF (Finset.mem_powersetCard.mpr ⟨h ▸ Finset.subset_insert _ _, he0c⟩))⟩
    have h12sub : ({S1, S2} : Finset (Finset (Fin N))) ⊆ QuadsU := by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl <;> assumption
    calc t4U ≤ (QuadsU \ {S1, S2}).card := Finset.card_le_card hsub
      _ = QuadsU.card - ({S1, S2} : Finset (Finset (Fin N))).card :=
          Finset.card_sdiff_of_subset h12sub
      _ = 5 - 2 := by rw [hQcard, Finset.card_pair hS1neS2]
      _ = 3 := rfl
  have hcases : t4U = 0 ∨ t4U = 1 ∨ t4U = 2 ∨ t4U = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0]; simp only [Nat.choose]
    have hHle7 : H.card ≤ 7 := by omega
    have hH7 : H.card = 7 → t0U = 0 ∧ t1U = 0 ∧ t2U = 1 := by omega
    by_cases h7 : H.card = 7
    · have := hH7 h7; omega
    · omega
  · rw [h1]; simp only [Nat.choose]; omega
  · rw [h2]; simp only [Nat.choose]; omega
  · rw [h3]; simp only [Nat.choose]; omega

/-! ### Global 4-set identity: `t1 + t2 + ∑ p, (d p).choose 2 = (N - 3) * F.card + 2 * k4` -/

lemma global_four_set_identity {N : ℕ} (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3) :
    let Pairs := (Finset.univ : Finset (Fin N)).powersetCard 2
    let Quads := (Finset.univ : Finset (Fin N)).powersetCard 4
    let d : Finset (Fin N) → ℕ := fun p =>
      ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)).card
    let t1 := (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 1)).card
    let t2 := (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 2)).card
    let k4 := (Quads.filter (fun S => S.powersetCard 3 ⊆ F)).card
    t1 + t2 + (∑ p ∈ Pairs, (d p).choose 2) = (N - 3) * F.card + 2 * k4 := by
  classical
  intro Pairs Quads d t1 t2 k4
  let t3 := (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 3)).card
  have hc_le : ∀ S ∈ Quads, (S.powersetCard 3 ∩ F).card ≤ 4 := by
    intro S hS
    have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
    calc (S.powersetCard 3 ∩ F).card
        ≤ (S.powersetCard 3).card := Finset.card_le_card Finset.inter_subset_left
      _ = S.card.choose 3 := Finset.card_powersetCard 3 S
      _ = 4 := by rw [hS4]; decide
  have hk4_eq : k4 = (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 4)).card := by
    dsimp only [k4]; congr 1; ext S
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hSQ, hsub⟩
      have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hSQ).2
      refine ⟨hSQ, ?_⟩
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_powersetCard, hS4]; decide
    · rintro ⟨hSQ, h4⟩
      have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hSQ).2
      have hcard3 : (S.powersetCard 3).card = 4 := by rw [Finset.card_powersetCard, hS4]; decide
      have heq : S.powersetCard 3 ∩ F = S.powersetCard 3 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h4, hcard3])
      exact ⟨hSQ, heq ▸ Finset.inter_subset_right⟩
  have hid1 : (N - 3) * F.card = t1 + 2 * t2 + 3 * t3 + 4 * k4 := by
    have h1 : (∑ S ∈ Quads, (S.powersetCard 3 ∩ F).card) = t1 + 2 * t2 + 3 * t3 + 4 * k4 := by
      have hsub : ∀ S ∈ Quads, (S.powersetCard 3 ∩ F).card =
          ∑ i ∈ Finset.range 5, if (S.powersetCard 3 ∩ F).card = i then i else 0 := by
        intro S hS
        rw [Finset.sum_ite_eq (Finset.range 5) ((S.powersetCard 3 ∩ F).card)]
        simp [Nat.lt_succ_of_le (hc_le S hS)]
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      have hterm : ∀ i ∈ Finset.range 5,
          (∑ S ∈ Quads, if (S.powersetCard 3 ∩ F).card = i then i else 0) =
          i * (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = i)).card := by
        intro i _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [← hk4_eq]; dsimp only [t1, t2, t3]; ring
    have h2 : (∑ S ∈ Quads, (S.powersetCard 3 ∩ F).card) = (N - 3) * F.card := by
      calc (∑ S ∈ Quads, (S.powersetCard 3 ∩ F).card)
          = ∑ S ∈ Quads, ∑ e ∈ F, if e ⊆ S then 1 else 0 := by
              apply Finset.sum_congr rfl; intro S _
              rw [Finset.card_eq_sum_ones]
              have heq : S.powersetCard 3 ∩ F = F.filter (fun e => e ⊆ S) := by
                ext e; simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_filter]
                exact ⟨fun ⟨⟨heS, _⟩, heF⟩ => ⟨heF, heS⟩, fun ⟨heF, heS⟩ => ⟨⟨heS, hF e heF⟩, heF⟩⟩
              rw [heq, Finset.sum_filter]
        _ = ∑ e ∈ F, ∑ S ∈ Quads, if e ⊆ S then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ F, (N - 3) := by
              apply Finset.sum_congr rfl; intro e heF
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              have hcompl : (Finset.univ \ e).card = N - 3 := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Fintype.card_fin, hF e heF]
              rw [← hcompl]; symm
              refine Finset.card_bij (fun v _ => insert v e) ?_ ?_ ?_
              · intro v hv
                have hve : v ∉ e := (Finset.mem_sdiff.mp hv).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                  by rw [Finset.card_insert_of_notMem hve, hF e heF]⟩, Finset.subset_insert _ _⟩
              · intro v1 hv1 v2 hv2 heq
                have h1 : v1 ∈ insert v2 e := heq ▸ Finset.mem_insert_self _ _
                rcases Finset.mem_insert.mp h1 with rfl | hv1e
                · rfl
                · exact absurd hv1e (Finset.mem_sdiff.mp hv1).2
              · intro S hS
                rcases Finset.mem_filter.mp hS with ⟨hS4, heS⟩
                have hdiff : (S \ e).card = 1 := by
                  rw [Finset.card_sdiff_of_subset heS, (Finset.mem_powersetCard.mp hS4).2, hF e heF]
                obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
                rcases Finset.mem_sdiff.mp (hv.symm ▸ Finset.mem_singleton_self v) with ⟨hvS, hve⟩
                refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hve⟩, ?_⟩
                exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hvS heS)
                  (by rw [(Finset.mem_powersetCard.mp hS4).2, Finset.card_insert_of_notMem hve, hF e heF])
        _ = (N - 3) * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hid2 : (∑ p ∈ Pairs, (d p).choose 2) = t2 + 3 * t3 + 6 * k4 := by
    have hbij : (∑ p ∈ Pairs, (d p).choose 2) =
        ∑ S ∈ Quads, ((S.powersetCard 3 ∩ F).card).choose 2 := by
      let K : Finset (Fin N) → Finset (Fin N) :=
        fun p => (Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)
      have hL : (∑ p ∈ Pairs, (d p).choose 2) =
          (Pairs.sigma (fun p => (K p).powersetCard 2)).card := by
        rw [Finset.card_sigma]; apply Finset.sum_congr rfl; intro p _; rw [Finset.card_powersetCard]
      have hR : (∑ S ∈ Quads, ((S.powersetCard 3 ∩ F).card).choose 2) =
          (Quads.sigma (fun S => (S.powersetCard 3 ∩ F).powersetCard 2)).card := by
        rw [Finset.card_sigma]; apply Finset.sum_congr rfl; intro S _; rw [Finset.card_powersetCard]
      rw [hL, hR]
      refine Finset.card_bij
        (fun (pq : Σ _ : Finset (Fin N), Finset (Fin N)) _ =>
          (⟨pq.1 ∪ pq.2, pq.2.image (fun k => insert k pq.1)⟩ :
            Σ _ : Finset (Fin N), Finset (Finset (Fin N)))) ?_ ?_ ?_
      · rintro ⟨p, q⟩ hmem
        simp only [Finset.mem_sigma] at hmem; rcases hmem with ⟨hp, hq⟩
        rcases Finset.mem_powersetCard.mp hq with ⟨hqK, hq2⟩
        have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
        have hdisj : Disjoint p q := Finset.disjoint_left.mpr fun x hxp hxq =>
          (Finset.mem_filter.mp (hqK hxq)).2.1 hxp
        have hScard : (p ∪ q).card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj, hp2, hq2]
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
          Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · intro e he
          rcases Finset.mem_image.mp he with ⟨k, hkq, rfl⟩
          have hkK := Finset.mem_filter.mp (hqK hkq)
          refine Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hkK.2.2⟩
          · exact Finset.insert_subset (Finset.mem_union_right p hkq) Finset.subset_union_left
          · rw [Finset.card_insert_of_notMem hkK.2.1, hp2]
        · rw [Finset.card_image_of_injOn]
          · exact hq2
          · intro k1 hk1 k2 hk2 heq
            dsimp only at heq
            have h1 : k1 ∈ insert k2 p := heq ▸ Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp h1 with rfl | hk1p
            · rfl
            · exact absurd hk1p (Finset.mem_filter.mp (hqK hk1)).2.1
      · rintro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 heq
        simp only [Finset.mem_sigma] at h1 h2
        rcases h1 with ⟨hp1, hq1⟩; rcases h2 with ⟨hp2, hq2⟩
        rcases Finset.mem_powersetCard.mp hq1 with ⟨hq1K, hq12⟩
        rcases Finset.mem_powersetCard.mp hq2 with ⟨hq2K, hq22⟩
        have hdisj1 : Disjoint p1 q1 := Finset.disjoint_left.mpr fun x hxp hxq =>
          (Finset.mem_filter.mp (hq1K hxq)).2.1 hxp
        have hdisj2 : Disjoint p2 q2 := Finset.disjoint_left.mpr fun x hxp hxq =>
          (Finset.mem_filter.mp (hq2K hxq)).2.1 hxp
        have hSeq : p1 ∪ q1 = p2 ∪ q2 := congrArg Sigma.fst heq
        have hEeq : q1.image (fun k => insert k p1) = q2.image (fun k => insert k p2) := by
          simpa using congrArg Sigma.snd heq
        obtain ⟨a1, b1, hab1, hq1eq⟩ := Finset.card_eq_two.mp hq12
        obtain ⟨a2, b2, hab2, hq2eq⟩ := Finset.card_eq_two.mp hq22
        have hE1 : q1.image (fun k => insert k p1) = {insert a1 p1, insert b1 p1} := by rw [hq1eq]; simp
        have hE2 : q2.image (fun k => insert k p2) = {insert a2 p2, insert b2 p2} := by rw [hq2eq]; simp
        have ha1p1 : a1 ∉ p1 := (Finset.mem_filter.mp (hq1K (hq1eq.symm ▸ Finset.mem_insert_self _ _))).2.1
        have hp_eq : p1 = p2 := by
          have hint1 : insert a1 p1 ∩ insert b1 p1 = p1 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, h2⟩
              · rcases h2 with h | hx
                · exact absurd h hab1
                · exact hx
              · exact hx
            · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
          have hint2 : insert a2 p2 ∩ insert b2 p2 = p2 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, h2⟩
              · rcases h2 with h | hx
                · exact absurd h hab2
                · exact hx
              · exact hx
            · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
          have hne1 : insert a1 p1 ≠ insert b1 p1 := by
            intro h
            have : a1 ∈ insert b1 p1 := h ▸ Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp this with rfl | h'
            · exact hab1 rfl
            · exact ha1p1 h'
          rw [hE1, hE2] at hEeq
          have hm1 : insert a1 p1 ∈ ({insert a2 p2, insert b2 p2} : Finset (Finset (Fin N))) :=
            hEeq ▸ Finset.mem_insert_self _ _
          have hm2 : insert b1 p1 ∈ ({insert a2 p2, insert b2 p2} : Finset (Finset (Fin N))) :=
            hEeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h1a | h1b <;> rcases hm2 with h2a | h2b
          · exact absurd (h1a.trans h2a.symm) hne1
          · rw [← hint1, h1a, h2b, hint2]
          · rw [← hint1, h1b, h2a, Finset.inter_comm, hint2]
          · exact absurd (h1b.trans h2b.symm) hne1
        subst hp_eq
        have hq_eq : q1 = q2 := by
          calc q1 = (p1 ∪ q1) \ p1 := (Finset.union_sdiff_cancel_left hdisj1).symm
            _ = (p1 ∪ q2) \ p1 := by rw [hSeq]
            _ = q2 := Finset.union_sdiff_cancel_left hdisj2
        subst hq_eq; rfl
      · rintro ⟨S, E⟩ hmem
        simp only [Finset.mem_sigma] at hmem; rcases hmem with ⟨hSQ, hE⟩
        rcases Finset.mem_powersetCard.mp hE with ⟨hEsub, hE2⟩
        have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hSQ).2
        obtain ⟨e1, e2, he12, hEeq⟩ := Finset.card_eq_two.mp hE2
        have he1m := Finset.mem_inter.mp (hEsub (hEeq.symm ▸ Finset.mem_insert_self _ _))
        have he2m := Finset.mem_inter.mp
          (hEsub (hEeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        rcases Finset.mem_powersetCard.mp he1m.1 with ⟨he1S, he13⟩
        rcases Finset.mem_powersetCard.mp he2m.1 with ⟨he2S, he23⟩
        have hunion : e1 ∪ e2 = S := by
          apply Finset.eq_of_subset_of_card_le (Finset.union_subset he1S he2S)
          have hgt : e1.card < (e1 ∪ e2).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_union_left, fun heq => he12 ?_⟩
            have h2sub1 : e2 ⊆ e1 := heq ▸ Finset.subset_union_right
            exact (Finset.eq_of_subset_of_card_le h2sub1 (by rw [he13, he23])).symm
          omega
        let p := e1 ∩ e2
        have hp2 : p.card = 2 := by
          dsimp only [p]
          have h := Finset.card_union_add_card_inter e1 e2
          rw [hunion, hS4, he13, he23] at h; omega
        have hpS : p ⊆ S := Finset.inter_subset_left.trans he1S
        let q := S \ p
        have hq2 : q.card = 2 := by rw [Finset.card_sdiff_of_subset hpS, hS4, hp2]
        have hdiff1 : (e1 \ p).card = 1 := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, he13, hp2]
        have hdiff2 : (e2 \ p).card = 1 := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, he23, hp2]
        obtain ⟨k1, hk1⟩ := Finset.card_eq_one.mp hdiff1
        obtain ⟨k2, hk2⟩ := Finset.card_eq_one.mp hdiff2
        have hk1m := Finset.mem_sdiff.mp (hk1.symm ▸ Finset.mem_singleton_self k1)
        have hk2m := Finset.mem_sdiff.mp (hk2.symm ▸ Finset.mem_singleton_self k2)
        have he1_eq : insert k1 p = e1 := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hk1m.1 Finset.inter_subset_left)
          (by rw [he13, Finset.card_insert_of_notMem hk1m.2, hp2])
        have he2_eq : insert k2 p = e2 := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hk2m.1 Finset.inter_subset_right)
          (by rw [he23, Finset.card_insert_of_notMem hk2m.2, hp2])
        have hk12 : k1 ≠ k2 := fun h => he12 (by rw [← he1_eq, ← he2_eq, h])
        have hq_eq : q = {k1, k2} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxp⟩
            rw [← hunion] at hxS
            rcases Finset.mem_union.mp hxS with hx1 | hx2
            · have : x ∈ e1 \ p := Finset.mem_sdiff.mpr ⟨hx1, hxp⟩
              rw [hk1, Finset.mem_singleton] at this
              exact this ▸ Finset.mem_insert_self _ _
            · have : x ∈ e2 \ p := Finset.mem_sdiff.mpr ⟨hx2, hxp⟩
              rw [hk2, Finset.mem_singleton] at this
              exact this ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · rw [Finset.card_pair hk12, hq2]
        refine ⟨⟨p, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hp2⟩,
          Finset.mem_powersetCard.mpr ⟨?_, hq2⟩⟩, ?_⟩
        · intro k hk
          rw [hq_eq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1m.2, he1_eq.symm ▸ he1m.2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2m.2, he2_eq.symm ▸ he2m.2⟩
        · have h1 : p ∪ q = S := Finset.union_sdiff_of_subset hpS
          have h2 : q.image (fun k => insert k p) = E := by
            rw [hq_eq, hEeq]; simp [he1_eq, he2_eq]
          exact Sigma.ext h1 (heq_of_eq h2)
    rw [hbij]
    have hsub : ∀ S ∈ Quads, ((S.powersetCard 3 ∩ F).card).choose 2 =
        ∑ i ∈ Finset.range 5, if (S.powersetCard 3 ∩ F).card = i then i.choose 2 else 0 := by
      intro S hS
      rw [Finset.sum_ite_eq (Finset.range 5) ((S.powersetCard 3 ∩ F).card)]
      simp [Nat.lt_succ_of_le (hc_le S hS)]
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    have hterm : ∀ i ∈ Finset.range 5,
        (∑ S ∈ Quads, if (S.powersetCard 3 ∩ F).card = i then i.choose 2 else 0) =
        i.choose 2 * (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = i)).card := by
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    rw [← hk4_eq]; dsimp only [t2, t3]; ring
  omega

/-! ### Double-counting helpers: `∑ d(p) = 3|F|`, `∑ κ(e) = 4 k4`, `8 k4 ≤ (N-2)|F|`, and `∑_U C(t4(U),2) = ∑_e C(κ(e),2)` -/

lemma sum_codegree {N : ℕ} (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3) :
    let Pairs := (Finset.univ : Finset (Fin N)).powersetCard 2
    let d : Finset (Fin N) → ℕ := fun p =>
      ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)).card
    (∑ p ∈ Pairs, d p) = 3 * F.card := by
  classical
  intro Pairs d
  have hfib : ∀ p ∈ Pairs, d p = (F.filter (fun e => p ⊆ e)).card := by
    intro p hp
    have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
    refine Finset.card_bij (fun k _ => insert k p) ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, _, hkF⟩
      exact Finset.mem_filter.mpr ⟨hkF, Finset.subset_insert _ _⟩
    · intro k1 hk1 k2 hk2 heq
      have h1 : k1 ∈ insert k2 p := heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp h1 with rfl | hkp
      · rfl
      · exact absurd hkp (Finset.mem_filter.mp hk1).2.1
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heF, hpe⟩
      have hdiff : (e \ p).card = 1 := by
        rw [Finset.card_sdiff_of_subset hpe, hF e heF, hp2]
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hdiff
      rcases Finset.mem_sdiff.mp (hk.symm ▸ Finset.mem_singleton_self k) with ⟨hke, hkp⟩
      have hins : insert k p = e := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hke hpe) (by rw [hF e heF, Finset.card_insert_of_notMem hkp, hp2])
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkp, hins ▸ heF⟩, hins⟩
  calc (∑ p ∈ Pairs, d p)
      = ∑ p ∈ Pairs, ∑ e ∈ F, if p ⊆ e then 1 else 0 := by
          apply Finset.sum_congr rfl; intro p hp
          rw [hfib p hp, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ F, ∑ p ∈ Pairs, if p ⊆ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ F, 3 := by
          apply Finset.sum_congr rfl; intro e heF
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hf : Pairs.filter (fun p => p ⊆ e) = e.powersetCard 2 := by
            ext p; simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard,
              Finset.subset_univ, true_and]; tauto
          rw [hf, Finset.card_powersetCard, hF e heF]; decide
    _ = 3 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma four_clique_cap {N : ℕ} (F : Finset (Finset (Fin N)))
    (hF : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) :
    let K4 := ((Finset.univ : Finset (Fin N)).powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F)
    8 * K4.card ≤ (N - 2) * F.card := by
  classical
  intro K4
  let κ : Finset (Fin N) → ℕ := fun e => (K4.filter (fun Q => e ⊆ Q)).card
  have H1 : (∑ e ∈ F, κ e) = 4 * K4.card := by
    calc (∑ e ∈ F, κ e)
        = ∑ e ∈ F, ∑ Q ∈ K4, if e ⊆ Q then 1 else 0 := by
            apply Finset.sum_congr rfl; intro e _
            dsimp only [κ]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ Q ∈ K4, ∑ e ∈ F, if e ⊆ Q then 1 else 0 := Finset.sum_comm
      _ = ∑ Q ∈ K4, 4 := by
            apply Finset.sum_congr rfl; intro Q hQ
            rcases Finset.mem_filter.mp hQ with ⟨hQ4, hQF⟩
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            have hf : F.filter (fun e => e ⊆ Q) = Q.powersetCard 3 := by
              ext e; simp only [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨fun ⟨heF, heQ⟩ => ⟨heQ, hF e heF⟩,
                fun ⟨heQ, he3⟩ => ⟨hQF (Finset.mem_powersetCard.mpr ⟨heQ, he3⟩), heQ⟩⟩
            rw [hf, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hQ4).2]; decide
      _ = 4 * K4.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have H2 : (∑ e ∈ F, (κ e) ^ 2) = ∑ Q ∈ K4, ∑ e ∈ Q.powersetCard 3, κ e := by
    have h0 : ∀ e ∈ F, (κ e) ^ 2 = ∑ Q ∈ K4, if e ⊆ Q then κ e else 0 := by
      intro e _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
    rw [Finset.sum_congr rfl h0, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro Q hQ
    rcases Finset.mem_filter.mp hQ with ⟨_, hQF⟩
    rw [← Finset.sum_filter]
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨heF, heQ⟩ => ⟨heQ, hF e heF⟩,
      fun ⟨heQ, he3⟩ => ⟨hQF (Finset.mem_powersetCard.mpr ⟨heQ, he3⟩), heQ⟩⟩
  rcases Nat.eq_zero_or_pos K4.card with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨Q0, hQ0⟩ := Finset.card_pos.mp hpos
  have hN4 : 4 ≤ N := by
    have h := Finset.card_le_univ Q0
    rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ0).1).2, Fintype.card_fin] at h
    exact h
  have H3 : ∀ Q ∈ K4, (∑ e ∈ Q.powersetCard 3, κ e) ≤ 2 * N - 4 := by
    intro Q hQ
    rcases Finset.mem_filter.mp hQ with ⟨hQ4, hQF⟩
    have hQcard : Q.card = 4 := (Finset.mem_powersetCard.mp hQ4).2
    -- For each e ∈ Q.powersetCard 3, κ e = 1 + |{x ∉ Q : insert x e ∈ K4}|
    have hsplit : ∀ e ∈ Q.powersetCard 3,
        κ e = 1 + ((Finset.univ \ Q).filter (fun x => insert x e ∈ K4)).card := by
      intro e he
      rcases Finset.mem_powersetCard.mp he with ⟨heQ, he3⟩
      have hQmem : Q ∈ K4.filter (fun Q' => e ⊆ Q') := Finset.mem_filter.mpr ⟨hQ, heQ⟩
      have herase : ((K4.filter (fun Q' => e ⊆ Q')).erase Q).card + 1 = κ e :=
        Finset.card_erase_add_one hQmem
      have hbij : ((K4.filter (fun Q' => e ⊆ Q')).erase Q).card =
          ((Finset.univ \ Q).filter (fun x => insert x e ∈ K4)).card := by
        symm
        refine Finset.card_bij (fun x _ => insert x e) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxQ, hins⟩
          have hxnQ : x ∉ Q := (Finset.mem_sdiff.mp hxQ).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hins, Finset.subset_insert _ _⟩⟩
          intro heq; exact hxnQ (heq ▸ Finset.mem_insert_self _ _)
        · intro x1 hx1 x2 hx2 heq
          have h1 : x1 ∈ insert x2 e := heq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp h1 with rfl | hx1e
          · rfl
          · exact absurd (heQ hx1e) (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2
        · intro Q' hQ'
          rcases Finset.mem_erase.mp hQ' with ⟨hQ'ne, hQ'f⟩
          rcases Finset.mem_filter.mp hQ'f with ⟨hQ'K, heQ'⟩
          have hQ'4 : Q'.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ'K).1).2
          have hdiff : (Q' \ e).card = 1 := by rw [Finset.card_sdiff_of_subset heQ', hQ'4, he3]
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
          rcases Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x) with ⟨hxQ', hxe⟩
          have hins : insert x e = Q' := Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hxQ' heQ') (by rw [hQ'4, Finset.card_insert_of_notMem hxe, he3])
          have hxnQ : x ∉ Q := by
            intro hxQ
            apply hQ'ne
            rw [← hins]
            exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hxQ heQ)
              (by rw [hQcard, Finset.card_insert_of_notMem hxe, he3])
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnQ⟩,
            hins.symm ▸ hQ'K⟩, hins⟩
      omega
    calc (∑ e ∈ Q.powersetCard 3, κ e)
        = ∑ e ∈ Q.powersetCard 3, (1 + ((Finset.univ \ Q).filter (fun x => insert x e ∈ K4)).card) :=
            Finset.sum_congr rfl hsplit
      _ = (Q.powersetCard 3).card +
            ∑ e ∈ Q.powersetCard 3, ∑ x ∈ Finset.univ \ Q, if insert x e ∈ K4 then 1 else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; apply Finset.sum_congr rfl; intro e _
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = 4 + ∑ x ∈ Finset.univ \ Q, ∑ e ∈ Q.powersetCard 3, if insert x e ∈ K4 then 1 else 0 := by
            rw [Finset.card_powersetCard, hQcard, Finset.sum_comm]; rfl
      _ ≤ 4 + ∑ _x ∈ Finset.univ \ Q, 2 := by
            apply Nat.add_le_add_left
            apply Finset.sum_le_sum
            intro x hx
            have hxnQ : x ∉ Q := (Finset.mem_sdiff.mp hx).2
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            have hU5 : (insert x Q).card = 5 := by rw [Finset.card_insert_of_notMem hxnQ, hQcard]
            obtain ⟨f, hfU3, hfnF⟩ := Finset.not_subset.mp (hfree (insert x Q) hU5)
            rcases Finset.mem_powersetCard.mp hfU3 with ⟨hfU, hf3⟩
            have hxf : x ∈ f := by
              by_contra hxn
              apply hfnF; apply hQF
              refine Finset.mem_powersetCard.mpr ⟨?_, hf3⟩
              intro y hy
              rcases Finset.mem_insert.mp (hfU hy) with rfl | hyQ
              · exact absurd hy hxn
              · exact hyQ
            have h2 : (f.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxf, hf3]
            obtain ⟨a, b, hab, hfab⟩ := Finset.card_eq_two.mp h2
            have ha : a ∈ f.erase x := hfab.symm ▸ Finset.mem_insert_self _ _
            have hb : b ∈ f.erase x := hfab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have haQ : a ∈ Q := (Finset.mem_insert.mp (hfU (Finset.mem_erase.mp ha).2)).resolve_left
              (Finset.mem_erase.mp ha).1
            have hbQ : b ∈ Q := (Finset.mem_insert.mp (hfU (Finset.mem_erase.mp hb).2)).resolve_left
              (Finset.mem_erase.mp hb).1
            have hsub : (Q.powersetCard 3).filter (fun e => insert x e ∈ K4) ⊆
                {Q.erase a, Q.erase b} := by
              intro e he
              rcases Finset.mem_filter.mp he with ⟨heQ3, hinsK⟩
              rcases Finset.mem_powersetCard.mp heQ3 with ⟨heQ, he3⟩
              have hinsF := (Finset.mem_filter.mp hinsK).2
              have hnotab : ¬ (a ∈ e ∧ b ∈ e) := by
                rintro ⟨hae, hbe⟩
                apply hfnF; apply hinsF
                refine Finset.mem_powersetCard.mpr ⟨?_, hf3⟩
                intro y hy
                by_cases hyx : y = x
                · exact hyx ▸ Finset.mem_insert_self _ _
                · have hyab : y ∈ f.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
                  rw [hfab] at hyab
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hyab
                  rcases hyab with rfl | rfl
                  · exact Finset.mem_insert_of_mem hae
                  · exact Finset.mem_insert_of_mem hbe
              by_cases hae : a ∈ e
              · have hbe : b ∉ e := fun h => hnotab ⟨hae, h⟩
                have heq : e = Q.erase b := Finset.eq_of_subset_of_card_le
                  (fun z hz => Finset.mem_erase.mpr ⟨fun h => hbe (h ▸ hz), heQ hz⟩)
                  (by rw [Finset.card_erase_of_mem hbQ, hQcard, he3])
                rw [heq]; simp
              · have heq : e = Q.erase a := Finset.eq_of_subset_of_card_le
                  (fun z hz => Finset.mem_erase.mpr ⟨fun h => hae (h ▸ hz), heQ hz⟩)
                  (by rw [Finset.card_erase_of_mem haQ, hQcard, he3])
                rw [heq]; simp
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
      _ = 4 + 2 * (N - 4) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm,
              Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, hQcard]
      _ = 2 * N - 4 := by omega
  have Hcs := sq_sum_le_card_mul_sum_sq_nat F κ
  rw [H1, H2] at Hcs
  have H3sum : (∑ Q ∈ K4, ∑ e ∈ Q.powersetCard 3, κ e) ≤ K4.card * (2 * N - 4) := by
    calc (∑ Q ∈ K4, ∑ e ∈ Q.powersetCard 3, κ e)
        ≤ ∑ _Q ∈ K4, (2 * N - 4) := Finset.sum_le_sum H3
      _ = K4.card * (2 * N - 4) := by rw [Finset.sum_const, smul_eq_mul]
  have h5 : K4.card * (16 * K4.card) ≤ K4.card * (F.card * (2 * N - 4)) := by
    calc K4.card * (16 * K4.card) = (4 * K4.card) ^ 2 := by ring
      _ ≤ F.card * (K4.card * (2 * N - 4)) := Hcs.trans (Nat.mul_le_mul_left _ H3sum)
      _ = K4.card * (F.card * (2 * N - 4)) := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 hpos
  have heq : F.card * (2 * N - 4) = 2 * ((N - 2) * F.card) := by
    rw [show 2 * N - 4 = 2 * (N - 2) by omega]; ring
  omega

lemma sum_choose_t4_eq_sum_choose_kappa {N : ℕ} (F : Finset (Finset (Fin N)))
    (hF : ∀ e ∈ F, e.card = 3) :
    let Fives := (Finset.univ : Finset (Fin N)).powersetCard 5
    let K4 := ((Finset.univ : Finset (Fin N)).powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F)
    let t4U : Finset (Fin N) → ℕ := fun U =>
      ((U.powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F)).card
    let κ : Finset (Fin N) → ℕ := fun e => (K4.filter (fun Q => e ⊆ Q)).card
    (∑ U ∈ Fives, (t4U U).choose 2) = ∑ e ∈ F, (κ e).choose 2 := by
  classical
  intro Fives K4 t4U κ
  have hL : (∑ U ∈ Fives, (t4U U).choose 2) =
      (Fives.sigma (fun U => ((U.powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F)).powersetCard 2)).card := by
    rw [Finset.card_sigma]; apply Finset.sum_congr rfl; intro U _; rw [Finset.card_powersetCard]
  have hR : (∑ e ∈ F, (κ e).choose 2) =
      (F.sigma (fun e => (K4.filter (fun Q => e ⊆ Q)).powersetCard 2)).card := by
    rw [Finset.card_sigma]; apply Finset.sum_congr rfl; intro e _; rw [Finset.card_powersetCard]
  rw [hL, hR]
  symm
  refine Finset.card_bij
    (fun (eP : Σ _ : Finset (Fin N), Finset (Finset (Fin N))) _ =>
      (⟨eP.2.biUnion id, eP.2⟩ : Σ _ : Finset (Fin N), Finset (Finset (Fin N)))) ?_ ?_ ?_
  · rintro ⟨e, P⟩ hmem
    simp only [Finset.mem_sigma] at hmem; rcases hmem with ⟨heF, hP⟩
    rcases Finset.mem_powersetCard.mp hP with ⟨hPK, hP2⟩
    obtain ⟨Q1, Q2, hQ12, hPeq⟩ := Finset.card_eq_two.mp hP2
    have hQ1m := Finset.mem_filter.mp (hPK (hPeq.symm ▸ Finset.mem_insert_self _ _))
    have hQ2m := Finset.mem_filter.mp
      (hPK (hPeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hQ1c : Q1.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ1m.1).1).2
    have hQ2c : Q2.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ2m.1).1).2
    have hUeq : P.biUnion id = Q1 ∪ Q2 := by rw [hPeq]; ext x; simp
    have hinter : Q1 ∩ Q2 = e := by
      apply Finset.eq_of_subset_of_card_le
      · have hle : (Q1 ∩ Q2).card < 4 := by
          rw [← hQ1c]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.inter_subset_left, fun heq => hQ12 ?_⟩
          have h12 : Q1 ⊆ Q2 := heq ▸ Finset.inter_subset_right
          exact Finset.eq_of_subset_of_card_le h12 (by rw [hQ1c, hQ2c])
        -- Actually e ⊆ Q1 ∩ Q2 and (Q1 ∩ Q2).card ≤ 3 = e.card
        exact Finset.subset_of_eq (Finset.eq_of_subset_of_card_le
          (Finset.subset_inter hQ1m.2 hQ2m.2) (by rw [hF e heF]; omega)).symm
      · exact Finset.card_le_card (Finset.subset_inter hQ1m.2 hQ2m.2)
    have hU5 : (P.biUnion id).card = 5 := by
      rw [hUeq]
      have h := Finset.card_union_add_card_inter Q1 Q2
      rw [hinter, hQ1c, hQ2c, hF e heF] at h; omega
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU5⟩,
      Finset.mem_powersetCard.mpr ⟨?_, hP2⟩⟩
    intro Q hQ
    rw [hPeq] at hQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hUeq.symm ▸ Finset.subset_union_left, hQ1c⟩, (Finset.mem_filter.mp hQ1m.1).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hUeq.symm ▸ Finset.subset_union_right, hQ2c⟩, (Finset.mem_filter.mp hQ2m.1).2⟩
  · rintro ⟨e1, P1⟩ h1 ⟨e2, P2⟩ h2 heq
    simp only [Finset.mem_sigma] at h1 h2
    rcases h1 with ⟨he1F, hP1⟩; rcases h2 with ⟨he2F, hP2⟩
    have hPeq : P1 = P2 := by simpa using congrArg Sigma.snd heq
    subst hPeq
    rcases Finset.mem_powersetCard.mp hP1 with ⟨hP1K, hP12⟩
    rcases Finset.mem_powersetCard.mp hP2 with ⟨hP2K, _⟩
    obtain ⟨Q1, Q2, hQ12, hPeq⟩ := Finset.card_eq_two.mp hP12
    have hQ1m1 := Finset.mem_filter.mp (hP1K (hPeq.symm ▸ Finset.mem_insert_self _ _))
    have hQ2m1 := Finset.mem_filter.mp
      (hP1K (hPeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hQ1m2 := Finset.mem_filter.mp (hP2K (hPeq.symm ▸ Finset.mem_insert_self _ _))
    have hQ2m2 := Finset.mem_filter.mp
      (hP2K (hPeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hQ1c : Q1.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ1m1.1).1).2
    have hQ2c : Q2.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ2m1.1).1).2
    have hlt : (Q1 ∩ Q2).card < 4 := by
      rw [← hQ1c]; apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.inter_subset_left, fun h => hQ12
        (Finset.eq_of_subset_of_card_le (h ▸ Finset.inter_subset_right) (by rw [hQ1c, hQ2c]))⟩
    have h1eq : e1 = Q1 ∩ Q2 := Finset.eq_of_subset_of_card_le
      (Finset.subset_inter hQ1m1.2 hQ2m1.2) (by rw [hF e1 he1F]; omega)
    have h2eq : e2 = Q1 ∩ Q2 := Finset.eq_of_subset_of_card_le
      (Finset.subset_inter hQ1m2.2 hQ2m2.2) (by rw [hF e2 he2F]; omega)
    have he12 : e1 = e2 := h1eq.trans h2eq.symm
    subst he12; rfl
  · rintro ⟨U, P⟩ hmem
    simp only [Finset.mem_sigma] at hmem; rcases hmem with ⟨hU5m, hP⟩
    rcases Finset.mem_powersetCard.mp hP with ⟨hPU, hP2⟩
    have hU5 : U.card = 5 := (Finset.mem_powersetCard.mp hU5m).2
    obtain ⟨Q1, Q2, hQ12, hPeq⟩ := Finset.card_eq_two.mp hP2
    have hQ1m := Finset.mem_filter.mp (hPU (hPeq.symm ▸ Finset.mem_insert_self _ _))
    have hQ2m := Finset.mem_filter.mp
      (hPU (hPeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rcases Finset.mem_powersetCard.mp hQ1m.1 with ⟨hQ1U, hQ1c⟩
    rcases Finset.mem_powersetCard.mp hQ2m.1 with ⟨hQ2U, hQ2c⟩
    have hunion : Q1 ∪ Q2 = U := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset hQ1U hQ2U)
      have hgt : Q1.card < (Q1 ∪ Q2).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_union_left, fun h => hQ12 ?_⟩
        exact (Finset.eq_of_subset_of_card_le (h ▸ Finset.subset_union_right)
          (by rw [hQ1c, hQ2c])).symm
      omega
    let e := Q1 ∩ Q2
    have he3 : e.card = 3 := by
      dsimp only [e]
      have h := Finset.card_union_add_card_inter Q1 Q2
      rw [hunion, hU5, hQ1c, hQ2c] at h; omega
    have heF : e ∈ F := hQ1m.2 (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, he3⟩)
    refine ⟨⟨e, P⟩, Finset.mem_sigma.mpr ⟨heF, Finset.mem_powersetCard.mpr ⟨?_, hP2⟩⟩, ?_⟩
    · intro Q hQ
      rw [hPeq] at hQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ1c⟩, hQ1m.2⟩,
          Finset.inter_subset_left⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ2c⟩, hQ2m.2⟩,
          Finset.inter_subset_right⟩
    · have hbiU : P.biUnion id = U := by rw [← hunion, hPeq]; ext x; simp
      exact Sigma.ext hbiU HEq.rfl

/-! ### Pure `ℤ` algebraic elimination for the main quadratic bound -/

lemma quad_algebra (n f k sK sD c5 : ℤ)
    (hn : 5 ≤ n) (hf : 0 < f)
    (hcomb : (n - 3) * (n - 4) * f + sK + (n - 4) * sD ≤
      12 * c5 + 4 * k + 8 * ((n - 4) * k) + (n - 4) * (2 * ((n - 3) * f) + 3 * f))
    (hc5z : 120 * c5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4))
    (hcsK : 16 * k ^ 2 ≤ f * sK)
    (hcsD : 18 * f ^ 2 ≤ n * (n - 1) * sD)
    (hcapz : 8 * k ≤ (n - 2) * f) :
    360 * f ^ 2 ≤ 2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) +
      5 * n * (n - 1) * (7 * n - 6) * f := by
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n - 1 := by omega
  have hn4 : 0 < n - 4 := by omega
  have h3n : n - 2 ≤ 3 * (n - 4) := by omega
  have h1b : (n - 2) * f ≤ 3 * (n - 4) * f := mul_le_mul_of_nonneg_right h3n (le_of_lt hf)
  have h1 : 0 ≤ ((n - 2) * f - 8 * k) * (3 * (n - 4) * f - 8 * k) :=
    mul_nonneg (by linarith) (by linarith)
  have hnn1 : 0 ≤ n * (n - 1) := mul_nonneg (le_of_lt hn0) (le_of_lt hn1)
  have hfac : 0 ≤ 5 * (n * (n - 1)) * (((n - 2) * f - 8 * k) * (3 * (n - 4) * f - 8 * k)) :=
    mul_nonneg (by linarith) h1
  have h20nn1 : 0 ≤ 20 * (n * (n - 1)) := by linarith
  have hM1 : 0 ≤ 20 * (n * (n - 1)) * f := mul_nonneg h20nn1 (le_of_lt hf)
  have hcombM := mul_le_mul_of_nonneg_left hcomb hM1
  have hcsKM := mul_le_mul_of_nonneg_left hcsK h20nn1
  have hcsDM := mul_le_mul_of_nonneg_left hcsD
    (mul_nonneg (show 0 ≤ 20 * (n - 4) by linarith) (le_of_lt hf))
  have h12c : 20 * (n * (n - 1)) * f * (12 * c5) =
      2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) * (n - 4) * f := by
    calc 20 * (n * (n - 1)) * f * (12 * c5) = 2 * n * (n - 1) * f * (120 * c5) := by ring
      _ = 2 * n * (n - 1) * f * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4)) := by rw [hc5z]
      _ = _ := by ring
  have hident :
      (n - 4) * f * (2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) +
        5 * n * (n - 1) * (7 * n - 6) * f - 360 * f ^ 2) =
      5 * (n * (n - 1)) * (((n - 2) * f - 8 * k) * (3 * (n - 4) * f - 8 * k)) +
      (20 * (n * (n - 1)) * f * (12 * c5 + 4 * k + 8 * ((n - 4) * k) +
          (n - 4) * (2 * ((n - 3) * f) + 3 * f)) -
        20 * (n * (n - 1)) * f * ((n - 3) * (n - 4) * f + sK + (n - 4) * sD)) +
      (20 * (n * (n - 1)) * (f * sK) - 20 * (n * (n - 1)) * (16 * k ^ 2)) +
      (20 * (n - 4) * f * (n * (n - 1) * sD) - 20 * (n - 4) * f * (18 * f ^ 2)) +
      (2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) * (n - 4) * f -
        20 * (n * (n - 1)) * f * (12 * c5)) := by ring
  have hdiff_nn : 0 ≤ (n - 4) * f * (2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) +
      5 * n * (n - 1) * (7 * n - 6) * f - 360 * f ^ 2) := by
    linarith [hident, hfac, hcombM, hcsKM, hcsDM, h12c]
  have hpos : 0 < (n - 4) * f := mul_pos hn4 hf
  have hnonneg : 0 ≤ 2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) +
      5 * n * (n - 1) * (7 * n - 6) * f - 360 * f ^ 2 :=
    nonneg_of_mul_nonneg_right hdiff_nn hpos
  linarith

/-! ### Main quadratic bound -/

lemma quad_bound (N : ℕ) (F : Finset (Finset (Fin N)))
    (hN5 : 5 ≤ N) (hF : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) :
    360 * F.card ^ 2 ≤
      2 * N ^ 2 * (N - 1) ^ 2 * (N - 2) * (N - 3) + 5 * N * (N - 1) * (7 * N - 6) * F.card := by
  classical
  rcases Nat.eq_zero_or_pos F.card with hF0 | hFpos
  · rw [hF0]; simp
  let Pairs := (Finset.univ : Finset (Fin N)).powersetCard 2
  let Quads := (Finset.univ : Finset (Fin N)).powersetCard 4
  let Fives := (Finset.univ : Finset (Fin N)).powersetCard 5
  let K4 := Quads.filter (fun S => S.powersetCard 3 ⊆ F)
  let d : Finset (Fin N) → ℕ := fun p =>
    ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)).card
  let κ : Finset (Fin N) → ℕ := fun e => (K4.filter (fun Q => e ⊆ Q)).card
  let t1 := (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 1)).card
  let t2 := (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 2)).card
  let k4 := K4.card
  let eU : Finset (Fin N) → ℕ := fun U => (U.powersetCard 3 ∩ F).card
  let t1U : Finset (Fin N) → ℕ := fun U =>
    ((U.powersetCard 4).filter (fun S => (S.powersetCard 3 ∩ F).card = 1)).card
  let t2U : Finset (Fin N) → ℕ := fun U =>
    ((U.powersetCard 4).filter (fun S => (S.powersetCard 3 ∩ F).card = 2)).card
  let t4U : Finset (Fin N) → ℕ := fun U =>
    ((U.powersetCard 4).filter (fun S => S.powersetCard 3 ⊆ F)).card
  -- 1. Sum local 5-set inequality over Fives
  have hsum5 : (∑ U ∈ Fives, eU U) + (∑ U ∈ Fives, (t4U U).choose 2) ≤
      6 * Fives.card + 2 * (∑ U ∈ Fives, t4U U) + (∑ U ∈ Fives, t1U U) + (∑ U ∈ Fives, t2U U) := by
    have hpt : ∀ U ∈ Fives, eU U + (t4U U).choose 2 ≤ 6 + 2 * t4U U + t1U U + t2U U := by
      intro U hU
      have hU5 : U.card = 5 := (Finset.mem_powersetCard.mp hU).2
      exact local_five_set_ineq F hF hU5 (hfree U hU5)
    have h := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h
    linarith
  -- Double counting over Fives
  have hsum_eU : (∑ U ∈ Fives, eU U) = (N - 3).choose 2 * F.card := by
    calc (∑ U ∈ Fives, eU U)
        = ∑ U ∈ Fives, ∑ e ∈ F, if e ⊆ U then 1 else 0 := by
            apply Finset.sum_congr rfl; intro U _
            dsimp only [eU]; rw [Finset.card_eq_sum_ones]
            have heq : U.powersetCard 3 ∩ F = F.filter (fun e => e ⊆ U) := by
              ext e; simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_filter]
              exact ⟨fun ⟨⟨heU, _⟩, heF⟩ => ⟨heF, heU⟩, fun ⟨heF, heU⟩ => ⟨⟨heU, hF e heF⟩, heF⟩⟩
            rw [heq, Finset.sum_filter]
      _ = ∑ e ∈ F, ∑ U ∈ Fives, if e ⊆ U then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ F, (N - 3).choose 2 := by
            apply Finset.sum_congr rfl; intro e heF
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            have hcompl : ((Finset.univ \ e).powersetCard 2).card = (N - 3).choose 2 := by
              rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                Finset.card_univ, Fintype.card_fin, hF e heF]
            rw [← hcompl]; symm
            refine Finset.card_bij (fun q _ => e ∪ q) ?_ ?_ ?_
            · intro q hq
              rcases Finset.mem_powersetCard.mp hq with ⟨hqsub, hq2⟩
              have hdisj : Disjoint e q := Finset.disjoint_left.mpr fun x hxe hxq =>
                (Finset.mem_sdiff.mp (hqsub hxq)).2 hxe
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                by rw [Finset.card_union_of_disjoint hdisj, hF e heF, hq2]⟩, Finset.subset_union_left⟩
            · intro q1 hq1 q2 hq2 heq
              have hd1 : Disjoint e q1 := Finset.disjoint_left.mpr fun x hxe hxq =>
                (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hq1).1 hxq)).2 hxe
              have hd2 : Disjoint e q2 := Finset.disjoint_left.mpr fun x hxe hxq =>
                (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hq2).1 hxq)).2 hxe
              calc q1 = (e ∪ q1) \ e := (Finset.union_sdiff_cancel_left hd1).symm
                _ = (e ∪ q2) \ e := by rw [heq]
                _ = q2 := Finset.union_sdiff_cancel_left hd2
            · intro U hU
              rcases Finset.mem_filter.mp hU with ⟨hU5, heU⟩
              refine ⟨U \ e, Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩,
                by rw [Finset.card_sdiff_of_subset heU, (Finset.mem_powersetCard.mp hU5).2, hF e heF]⟩,
                Finset.union_sdiff_of_subset heU⟩
      _ = (N - 3).choose 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_quad_pred : ∀ (P : Finset (Fin N) → Prop) [DecidablePred P],
      (∑ U ∈ Fives, ((U.powersetCard 4).filter P).card) =
        (N - 4) * (Quads.filter P).card := by
    intro P _
    calc (∑ U ∈ Fives, ((U.powersetCard 4).filter P).card)
        = ∑ U ∈ Fives, ∑ S ∈ Quads.filter P, if S ⊆ U then 1 else 0 := by
            apply Finset.sum_congr rfl; intro U _
            rw [Finset.card_eq_sum_ones]
            have heq : (U.powersetCard 4).filter P = (Quads.filter P).filter (fun S => S ⊆ U) := by
              ext S; simp only [Quads, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.subset_univ, true_and]; tauto
            rw [heq, Finset.sum_filter]
      _ = ∑ S ∈ Quads.filter P, ∑ U ∈ Fives, if S ⊆ U then 1 else 0 := Finset.sum_comm
      _ = ∑ S ∈ Quads.filter P, (N - 4) := by
            apply Finset.sum_congr rfl; intro S hS
            have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            have hcompl : (Finset.univ \ S).card = N - 4 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hS4]
            rw [← hcompl]; symm
            refine Finset.card_bij (fun v _ => insert v S) ?_ ?_ ?_
            · intro v hv
              have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                by rw [Finset.card_insert_of_notMem hvS, hS4]⟩, Finset.subset_insert _ _⟩
            · intro v1 hv1 v2 hv2 heq
              have h1 : v1 ∈ insert v2 S := heq ▸ Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp h1 with rfl | hv1S
              · rfl
              · exact absurd hv1S (Finset.mem_sdiff.mp hv1).2
            · intro U hU
              rcases Finset.mem_filter.mp hU with ⟨hU5, hSU⟩
              have hdiff : (U \ S).card = 1 := by
                rw [Finset.card_sdiff_of_subset hSU, (Finset.mem_powersetCard.mp hU5).2, hS4]
              obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
              rcases Finset.mem_sdiff.mp (hv.symm ▸ Finset.mem_singleton_self v) with ⟨hvU, hvS⟩
              refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩, ?_⟩
              exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hvU hSU)
                (by rw [(Finset.mem_powersetCard.mp hU5).2, Finset.card_insert_of_notMem hvS, hS4])
      _ = (N - 4) * (Quads.filter P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_t1U : (∑ U ∈ Fives, t1U U) = (N - 4) * t1 := hsum_quad_pred _
  have hsum_t2U : (∑ U ∈ Fives, t2U U) = (N - 4) * t2 := hsum_quad_pred _
  have hsum_t4U : (∑ U ∈ Fives, t4U U) = (N - 4) * k4 := hsum_quad_pred _
  have hsum_choose_t4 : (∑ U ∈ Fives, (t4U U).choose 2) = ∑ e ∈ F, (κ e).choose 2 :=
    sum_choose_t4_eq_sum_choose_kappa F hF
  have hFives_card : Fives.card = N.choose 5 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hPairs_card : Pairs.card = N.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- 2. Global 4-set identity + sum of degrees + sum of κ
  have hglob := global_four_set_identity F hF
  dsimp only [] at hglob
  have hsum_d : (∑ p ∈ Pairs, d p) = 3 * F.card := sum_codegree F hF
  have hsum_κ : (∑ e ∈ F, κ e) = 4 * k4 := by
    calc (∑ e ∈ F, κ e)
        = ∑ e ∈ F, ∑ Q ∈ K4, if e ⊆ Q then 1 else 0 := by
            apply Finset.sum_congr rfl; intro e _
            dsimp only [κ]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ Q ∈ K4, ∑ e ∈ F, if e ⊆ Q then 1 else 0 := Finset.sum_comm
      _ = ∑ Q ∈ K4, 4 := by
            apply Finset.sum_congr rfl; intro Q hQ
            rcases Finset.mem_filter.mp hQ with ⟨hQ4, hQF⟩
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            have hf : F.filter (fun e => e ⊆ Q) = Q.powersetCard 3 := by
              ext e; simp only [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨fun ⟨heF, heQ⟩ => ⟨heQ, hF e heF⟩,
                fun ⟨heQ, he3⟩ => ⟨hQF (Finset.mem_powersetCard.mpr ⟨heQ, he3⟩), heQ⟩⟩
            rw [hf, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hQ4).2]; decide
      _ = 4 * k4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2d : 2 * (∑ p ∈ Pairs, (d p).choose 2) + 3 * F.card = ∑ p ∈ Pairs, (d p) ^ 2 := by
    rw [Finset.mul_sum, ← hsum_d, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => two_mul_choose_two (d p)
  have h2κ : 2 * (∑ e ∈ F, (κ e).choose 2) + 4 * k4 = ∑ e ∈ F, (κ e) ^ 2 := by
    rw [Finset.mul_sum, ← hsum_κ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => two_mul_choose_two (κ e)
  -- 3. Cauchy-Schwarz twice
  have hcs_κ : 16 * k4 ^ 2 ≤ F.card * (∑ e ∈ F, (κ e) ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq_nat F κ
    rw [hsum_κ] at h; linarith
  have hcs_d : 18 * F.card ^ 2 ≤ N * (N - 1) * (∑ p ∈ Pairs, (d p) ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq_nat Pairs d
    rw [hsum_d, hPairs_card] at h
    have h2c : 2 * N.choose 2 = N * (N - 1) := by
      have h1 := two_mul_choose_two N
      have hsq : N * (N - 1) + N = N ^ 2 := by
        cases N with
        | zero => simp
        | succ m => simp; ring
      omega
    calc 18 * F.card ^ 2 = 2 * (3 * F.card) ^ 2 := by ring
      _ ≤ 2 * (N.choose 2 * ∑ p ∈ Pairs, (d p) ^ 2) := Nat.mul_le_mul_left 2 h
      _ = (2 * N.choose 2) * ∑ p ∈ Pairs, (d p) ^ 2 := by ring
      _ = N * (N - 1) * ∑ p ∈ Pairs, (d p) ^ 2 := by rw [h2c]
  -- 4. Four-clique cap: 8 * k4 ≤ (N - 2) * F.card
  have hcap : 8 * k4 ≤ (N - 2) * F.card := four_clique_cap F hF hfree
  -- 5. Combine everything in ℤ and cancel (N - 4) * F.card > 0!
  rw [hsum_eU, hsum_choose_t4, hFives_card, hsum_t4U, hsum_t1U, hsum_t2U] at hsum5
  have h2cN3 : 2 * (N - 3).choose 2 = (N - 3) * (N - 4) := by
    have h1 := two_mul_choose_two (N - 3)
    have hsq : (N - 3) * (N - 4) + (N - 3) = (N - 3) ^ 2 := by
      have : N - 4 = (N - 3) - 1 := by omega
      rw [this]
      cases h : N - 3 with
      | zero => simp
      | succ m => simp; ring
    omega
  have hc5 := choose_five_mul_120 N
  have hglob' : t1 + t2 + (∑ p ∈ Pairs, (d p).choose 2) = (N - 3) * F.card + 2 * k4 := hglob
  have hcomb_nat : (N - 3) * (N - 4) * F.card + (∑ e ∈ F, (κ e) ^ 2) +
      (N - 4) * (∑ p ∈ Pairs, (d p) ^ 2) ≤
      12 * N.choose 5 + 4 * k4 + 8 * ((N - 4) * k4) +
        (N - 4) * (2 * ((N - 3) * F.card) + 3 * F.card) := by
    have hA : 2 * ((N - 3).choose 2 * F.card) = (N - 3) * (N - 4) * F.card := by
      calc 2 * ((N - 3).choose 2 * F.card) = (2 * (N - 3).choose 2) * F.card := by ring
        _ = (N - 3) * (N - 4) * F.card := by rw [h2cN3]
    have hB : 2 * (t1 + t2) + (∑ p ∈ Pairs, (d p) ^ 2) =
        2 * ((N - 3) * F.card) + 3 * F.card + 4 * k4 := by omega
    have hBmul : (N - 4) * (2 * (t1 + t2)) + (N - 4) * (∑ p ∈ Pairs, (d p) ^ 2) =
        (N - 4) * (2 * ((N - 3) * F.card) + 3 * F.card) + 4 * ((N - 4) * k4) := by
      calc (N - 4) * (2 * (t1 + t2)) + (N - 4) * (∑ p ∈ Pairs, (d p) ^ 2)
          = (N - 4) * (2 * (t1 + t2) + ∑ p ∈ Pairs, (d p) ^ 2) := by ring
        _ = (N - 4) * (2 * ((N - 3) * F.card) + 3 * F.card + 4 * k4) := by rw [hB]
        _ = (N - 4) * (2 * ((N - 3) * F.card) + 3 * F.card) + 4 * ((N - 4) * k4) := by ring
    have h2s5 : 2 * ((N - 3).choose 2 * F.card) + 2 * (∑ e ∈ F, (κ e).choose 2) ≤
        12 * N.choose 5 + 4 * ((N - 4) * k4) + (N - 4) * (2 * (t1 + t2)) := by
      have := Nat.mul_le_mul_left 2 hsum5
      linarith
    omega
  have h1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  have h2 : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by omega
  have h3 : ((N - 3 : ℕ) : ℤ) = (N : ℤ) - 3 := by omega
  have h4 : ((N - 4 : ℕ) : ℤ) = (N : ℤ) - 4 := by omega
  have h76 : ((7 * N - 6 : ℕ) : ℤ) = 7 * (N : ℤ) - 6 := by omega
  have hfinalZ := quad_algebra (N : ℤ) (F.card : ℤ) (k4 : ℤ)
    ((∑ e ∈ F, (κ e) ^ 2 : ℕ) : ℤ) ((∑ p ∈ Pairs, (d p) ^ 2 : ℕ) : ℤ) (N.choose 5 : ℤ)
    (by exact_mod_cast hN5) (by exact_mod_cast hFpos)
    (by
      have hz : (((N - 3) * (N - 4) * F.card + ∑ e ∈ F, (κ e) ^ 2 +
            (N - 4) * ∑ p ∈ Pairs, (d p) ^ 2 : ℕ) : ℤ) ≤
          ((12 * N.choose 5 + 4 * k4 + 8 * ((N - 4) * k4) +
            (N - 4) * (2 * ((N - 3) * F.card) + 3 * F.card) : ℕ) : ℤ) := by
        exact_mod_cast hcomb_nat
      push_cast at hz ⊢; rw [h3, h4] at hz; exact hz)
    (by
      have hz : ((120 * N.choose 5 : ℕ) : ℤ) =
          ((N * (N - 1) * (N - 2) * (N - 3) * (N - 4) : ℕ) : ℤ) := by exact_mod_cast hc5
      push_cast at hz; rw [h1, h2, h3, h4] at hz; exact hz)
    (by exact_mod_cast hcs_κ)
    (by
      have hz : ((18 * F.card ^ 2 : ℕ) : ℤ) ≤
          ((N * (N - 1) * ∑ p ∈ Pairs, (d p) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hcs_d
      push_cast at hz ⊢; rw [h1] at hz; exact hz)
    (by
      have hz : ((8 * k4 : ℕ) : ℤ) ≤ (((N - 2) * F.card : ℕ) : ℤ) := by exact_mod_cast hcap
      push_cast at hz; rw [h2] at hz; exact hz)
  have hz_nat : ((360 * F.card ^ 2 : ℕ) : ℤ) ≤
      ((2 * N ^ 2 * (N - 1) ^ 2 * (N - 2) * (N - 3) +
        5 * N * (N - 1) * (7 * N - 6) * F.card : ℕ) : ℤ) := by
    push_cast; rw [h1, h2, h3, h76]; exact hfinalZ
  exact_mod_cast hz_nat

/-! ### General rational threshold extraction -/

lemma ratio_algebra (n f p q : ℤ) (hn : 5 ≤ n) (hq : 0 < q) (hp0 : 0 ≤ p)
    (hthr : 5 * p * q * (7 * n - 6) + 12 * q ^ 2 * (n - 3) < 60 * p ^ 2 * (n - 2))
    (hqb : 360 * f ^ 2 ≤ 2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) +
      5 * n * (n - 1) * (7 * n - 6) * f) :
    6 * q * f ≤ p * n * (n - 1) * (n - 2) := by
  by_contra hlt
  push Not at hlt
  have hppos : 0 < p := by
    by_contra hpz
    have : p = 0 := by omega
    rw [this] at hthr
    nlinarith
  let u : ℤ := 6 * q * f
  let v : ℤ := p * n * (n - 1) * (n - 2)
  let C : ℤ := 5 * q * n * (n - 1) * (7 * n - 6)
  have huv : v < u := hlt
  have hqb_u : 60 * u ^ 2 - C * u ≤
      12 * q ^ 2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) := by
    have hmul := mul_le_mul_of_nonneg_left hqb (show 0 ≤ 6 * q ^ 2 by positivity)
    have hL : 60 * u ^ 2 - C * u = 6 * q ^ 2 * (360 * f ^ 2) -
        6 * q ^ 2 * (5 * n * (n - 1) * (7 * n - 6) * f) := by dsimp only [u, C]; ring
    have hR : 12 * q ^ 2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) =
        6 * q ^ 2 * (2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3)) := by ring
    linarith
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n - 1 := by omega
  have hn2 : 0 < n - 2 := by omega
  have hn3 : 0 < n - 3 := by omega
  have hval_v : 12 * q ^ 2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) <
      60 * v ^ 2 - C * v := by
    have hpos : 0 < n ^ 2 * (n - 1) ^ 2 * (n - 2) := by positivity
    have hm := mul_lt_mul_of_pos_left hthr hpos
    have hdiff : (60 * v ^ 2 - C * v) -
        12 * q ^ 2 * n ^ 2 * (n - 1) ^ 2 * (n - 2) * (n - 3) =
        n ^ 2 * (n - 1) ^ 2 * (n - 2) *
          (60 * p ^ 2 * (n - 2) - (5 * p * q * (7 * n - 6) + 12 * q ^ 2 * (n - 3))) := by
      dsimp only [v, C]; ring
    linarith
  have hslope : 0 < 60 * v - C := by
    have h1 : 5 * p * q * (7 * n - 6) < 60 * p ^ 2 * (n - 2) := by
      have : 0 < 12 * q ^ 2 * (n - 3) := by positivity
      linarith
    have h2 : 0 < p * (60 * p * (n - 2) - 5 * q * (7 * n - 6)) := by linarith
    have h3 : 0 < 60 * p * (n - 2) - 5 * q * (7 * n - 6) :=
      pos_of_mul_pos_right h2 (le_of_lt hppos)
    have hpos : 0 < n * (n - 1) := mul_pos hn0 hn1
    have h4 : 60 * v - C = n * (n - 1) * (60 * p * (n - 2) - 5 * q * (7 * n - 6)) := by
      dsimp only [v, C]; ring
    rw [h4]; exact mul_pos hpos h3
  have hvpos : 0 < v := by
    dsimp only [v]
    positivity
  have hdiff : (60 * u ^ 2 - C * u) - (60 * v ^ 2 - C * v) =
      (u - v) * (60 * u + (60 * v - C)) := by ring
  have hmono : 0 < (u - v) * (60 * u + (60 * v - C)) := mul_pos (by linarith) (by linarith)
  linarith

lemma ratio_of_quad_bound {N p q : ℕ} {F : Finset (Finset (Fin N))}
    (hN5 : 5 ≤ N) (hq : 0 < q)
    (hF : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F)
    (hthr : 5 * (p : ℤ) * (q : ℤ) * (7 * (N : ℤ) - 6) +
        12 * (q : ℤ) ^ 2 * ((N : ℤ) - 3) <
      60 * (p : ℤ) ^ 2 * ((N : ℤ) - 2)) :
    q * F.card ≤ p * N.choose 3 := by
  have hqb := quad_bound N F hN5 hF hfree
  have h1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  have h2 : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by omega
  have h3 : ((N - 3 : ℕ) : ℤ) = (N : ℤ) - 3 := by omega
  have h76 : ((7 * N - 6 : ℕ) : ℤ) = 7 * (N : ℤ) - 6 := by omega
  have hqbZ : 360 * (F.card : ℤ) ^ 2 ≤
      2 * (N : ℤ) ^ 2 * ((N : ℤ) - 1) ^ 2 * ((N : ℤ) - 2) * ((N : ℤ) - 3) +
        5 * (N : ℤ) * ((N : ℤ) - 1) * (7 * (N : ℤ) - 6) * (F.card : ℤ) := by
    have hz : ((360 * F.card ^ 2 : ℕ) : ℤ) ≤
        ((2 * N ^ 2 * (N - 1) ^ 2 * (N - 2) * (N - 3) +
          5 * N * (N - 1) * (7 * N - 6) * F.card : ℕ) : ℤ) := by exact_mod_cast hqb
    push_cast at hz; rw [h1, h2, h3, h76] at hz; exact hz
  have hres := ratio_algebra (N : ℤ) (F.card : ℤ) (p : ℤ) (q : ℤ)
    (by exact_mod_cast hN5) (by exact_mod_cast hq) (by positivity) hthr hqbZ
  have hc3 : 6 * (N.choose 3 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
    have hz : ((6 * N.choose 3 : ℕ) : ℤ) = ((N * (N - 1) * (N - 2) : ℕ) : ℤ) := by
      exact_mod_cast choose_three_mul_six N
    push_cast at hz; rw [h1, h2] at hz; exact hz
  have h6 : 6 * ((q * F.card : ℕ) : ℤ) ≤ 6 * ((p * N.choose 3 : ℕ) : ℤ) := by
    push_cast
    calc 6 * ((q : ℤ) * (F.card : ℤ)) = 6 * (q : ℤ) * (F.card : ℤ) := by ring
      _ ≤ (p : ℤ) * (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := hres
      _ = (p : ℤ) * ((N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2)) := by ring
      _ = (p : ℤ) * (6 * (N.choose 3 : ℤ)) := by rw [← hc3]
      _ = 6 * ((p : ℤ) * (N.choose 3 : ℤ)) := by ring
  have hleZ : ((q * F.card : ℕ) : ℤ) ≤ ((p * N.choose 3 : ℕ) : ℤ) := by linarith
  exact_mod_cast hleZ

lemma bound_45 (N : ℕ) (F : Finset (Finset (Fin N)))
    (hN : 45 ≤ N) (hF : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) :
    6 * F.card ≤ 5 * N.choose 3 :=
  ratio_of_quad_bound (by omega) (by decide) hF hfree (by omega)

lemma bound_77 (N : ℕ) (F : Finset (Finset (Fin N)))
    (hN : 77 ≤ N) (hF : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) :
    100 * F.card ≤ 83 * N.choose 3 :=
  ratio_of_quad_bound (by omega) (by decide) hF hfree (by omega)

lemma bound_asymp (p q : ℕ) (hq : 0 < q) (hpq : 35 * p * q + 12 * q ^ 2 < 60 * p ^ 2) :
    ∃ N0 : ℕ, ∀ (N : ℕ), N0 ≤ N →
      ∀ F : Finset (Finset (Fin N)),
        (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
        q * F.card ≤ p * N.choose 3 := by
  refine ⟨5 + 120 * p ^ 2, fun N hN F hF hfree => ?_⟩
  apply ratio_of_quad_bound (by omega) hq hF hfree
  have h1 : 1 ≤ 60 * (p : ℤ) ^ 2 - 35 * (p : ℤ) * (q : ℤ) - 12 * (q : ℤ) ^ 2 := by
    have : 35 * (p : ℤ) * (q : ℤ) + 12 * (q : ℤ) ^ 2 < 60 * (p : ℤ) ^ 2 := by exact_mod_cast hpq
    omega
  have hN' : 5 + 120 * (p : ℤ) ^ 2 ≤ (N : ℤ) := by exact_mod_cast hN
  have hmul : 1 * (5 + 120 * (p : ℤ) ^ 2) ≤
      (60 * (p : ℤ) ^ 2 - 35 * (p : ℤ) * (q : ℤ) - 12 * (q : ℤ) ^ 2) * (N : ℤ) :=
    mul_le_mul h1 hN' (by positivity) (by omega)
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := by positivity
  have hnonneg : (0 : ℤ) ≤ 30 * (p : ℤ) * (q : ℤ) + 36 * (q : ℤ) ^ 2 := by positivity
  linarith

end FiveCliqueSharper

theorem Conjectures.TuranHypergraphs.FiveCliqueSharperDensityBound : by
  classical
  exact
    (∀ (N : ℕ) (F : Finset (Finset (Fin N))),
      5 ≤ N →
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
      360 * F.card ^ 2 ≤
        2 * N ^ 2 * (N - 1) ^ 2 * (N - 2) * (N - 3) + 5 * N * (N - 1) * (7 * N - 6) * F.card) ∧
    (∀ (N : ℕ) (F : Finset (Finset (Fin N))),
      45 ≤ N →
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
      6 * F.card ≤ 5 * N.choose 3) ∧
    (∀ (N : ℕ) (F : Finset (Finset (Fin N))),
      77 ≤ N →
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
      100 * F.card ≤ 83 * N.choose 3) ∧
    (∀ (p q : ℕ), 0 < q → 35 * p * q + 12 * q ^ 2 < 60 * p ^ 2 →
      ∃ N0 : ℕ, ∀ (N : ℕ), N0 ≤ N →
        ∀ F : Finset (Finset (Fin N)),
          (∀ e ∈ F, e.card = 3) →
          (∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
          q * F.card ≤ p * N.choose 3)
  := ⟨FiveCliqueSharper.quad_bound, FiveCliqueSharper.bound_45,
      FiveCliqueSharper.bound_77, FiveCliqueSharper.bound_asymp⟩
