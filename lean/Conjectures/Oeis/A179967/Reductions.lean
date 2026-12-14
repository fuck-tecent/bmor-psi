import Conjectures.Oeis.A179967.Core
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Rat.Defs

noncomputable section

namespace OMA.S_oeis_a179967

open PowerSeries

noncomputable def TargetProp : Prop :=
  (∀ n : ℕ, 5 < n →
    (a n : ℚ) = (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
      - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n - 105 / 8192 * 8 ^ n) ∧
  PowerSeries.mk (fun n => (a n : ℚ)) *
      ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2) =
    (362880 - 23733610 * X + 574782136 * X ^ 2 - 6066574082 * X ^ 3
      + 23063767496 * X ^ 4 + 1306804904 * X ^ 5 + 19195078240 * X ^ 6
      + 99691196928 * X ^ 7 + 5798373293056 * X ^ 8 + 140546260769280 * X ^ 9
      - 1838864889858048 * X ^ 10 : PowerSeries ℚ)

end OMA.S_oeis_a179967


-- Reduction oeis-a179967.R1 of A179967: Number of permutations p of [2*n+9] such that |p(i)-p(i-1)| > n for i>1.
-- Credit: @kingsznhone

namespace OMA.R_oeis_a179967_R1

open PowerSeries

noncomputable def H1 : Prop :=
  OMA.S_oeis_a179967.a 0 = 362880 ∧
  OMA.S_oeis_a179967.a 1 = 5296790 ∧
  OMA.S_oeis_a179967.a 2 = 88422296 ∧
  OMA.S_oeis_a179967.a 3 = 1634227958

noncomputable def H2 : Prop :=
  OMA.S_oeis_a179967.a 4 = 32096768008

noncomputable def H3 : Prop :=
  OMA.S_oeis_a179967.a 5 = 649347224736

noncomputable def H4 : Prop :=
  (OMA.S_oeis_a179967.a 6 = 13291588850304 ∧
   OMA.S_oeis_a179967.a 7 = 272770133833728 ∧
   OMA.S_oeis_a179967.a 8 = 5592974244848640 ∧
   OMA.S_oeis_a179967.a 9 = 114589457811509760 ∧
   OMA.S_oeis_a179967.a 10 = 2346003227357153280) ∧
  ∀ n : ℕ, 6 ≤ n →
    OMA.S_oeis_a179967.a (n + 5) + 2508 * OMA.S_oeis_a179967.a (n + 3) +
      283840 * OMA.S_oeis_a179967.a (n + 1) =
    80 * OMA.S_oeis_a179967.a (n + 4) + 38336 * OMA.S_oeis_a179967.a (n + 2) +
      806400 * OMA.S_oeis_a179967.a n

theorem main : H1 → H2 → H3 → H4 → OMA.S_oeis_a179967.TargetProp := by
  intro h1 h2 h3 h4
  let formula : ℕ → ℚ := fun n =>
    (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
      - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n
      - 105 / 8192 * 8 ^ n
  let initial : ℕ → ℚ := fun n =>
    match n with
    | 0 => 362880
    | 1 => 5296790
    | 2 => 88422296
    | 3 => 1634227958
    | 4 => 32096768008
    | 5 => 649347224736
    | 6 => 13291588850304
    | 7 => 272770133833728
    | 8 => 5592974244848640
    | 9 => 114589457811509760
    | 10 => 2346003227357153280
    | _ => 0
  let b : ℕ → ℚ := fun n => (OMA.S_oeis_a179967.a n : ℚ)
  have hinit : ∀ n, n ≤ 10 → b n = initial n := by
    intro n hn
    interval_cases n
    · simp only [b, initial, h1.1]; norm_num
    · simp only [b, initial, h1.2.1]; norm_num
    · simp only [b, initial, h1.2.2.1]; norm_num
    · simp only [b, initial, h1.2.2.2]; norm_num
    · simp only [b, initial, show OMA.S_oeis_a179967.a 4 = 32096768008 from h2]; norm_num
    · simp only [b, initial, show OMA.S_oeis_a179967.a 5 = 649347224736 from h3]; norm_num
    · simp only [b, initial, h4.1.1]; norm_num
    · simp only [b, initial, h4.1.2.1]; norm_num
    · simp only [b, initial, h4.1.2.2.1]; norm_num
    · simp only [b, initial, h4.1.2.2.2.1]; norm_num
    · simp only [b, initial, h4.1.2.2.2.2]; norm_num
  have hrec : ∀ n, 6 ≤ n →
      b (n + 5) = 80 * b (n + 4) - 2508 * b (n + 3) + 38336 * b (n + 2)
        - 283840 * b (n + 1) + 806400 * b n := by
    intro n hn
    have hc := congrArg (fun k : ℕ => (k : ℚ)) (h4.2 n hn)
    push_cast at hc
    dsimp only [b]
    linarith
  have hform_rec : ∀ n,
      formula (n + 5) = 80 * formula (n + 4) - 2508 * formula (n + 3)
        + 38336 * formula (n + 2) - 283840 * formula (n + 1) + 806400 * formula n := by
    intro n
    simp only [formula, Nat.cast_add, pow_add]
    norm_num
    ring
  have hinit_form : ∀ n, 6 ≤ n → n ≤ 10 → initial n = formula n := by
    intro n hlo hhi
    interval_cases n <;> norm_num [initial, formula]
  have hclosed : ∀ n : ℕ, 5 < n → b n = formula n := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hsmall : n ≤ 10
      · exact (hinit n hsmall).trans (hinit_form n (by omega) hsmall)
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
        rw [hrec k (by omega), hform_rec k]
        rw [ih (k + 4) (by omega) (by omega), ih (k + 3) (by omega) (by omega),
          ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega),
          ih k (by omega) (by omega)]
  have hgf :
      PowerSeries.mk b *
          ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2) =
        (362880 - 23733610 * X + 574782136 * X ^ 2 - 6066574082 * X ^ 3
          + 23063767496 * X ^ 4 + 1306804904 * X ^ 5 + 19195078240 * X ^ 6
          + 99691196928 * X ^ 7 + 5798373293056 * X ^ 8 + 140546260769280 * X ^ 9
          - 1838864889858048 * X ^ 10 : PowerSeries ℚ) := by
    have hdenom :
        ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2 : PowerSeries ℚ) =
          1 - 80 * X + 2508 * X ^ 2 - 38336 * X ^ 3 + 283840 * X ^ 4 - 806400 * X ^ 5 := by
      ring
    have hpoly :
        PowerSeries.mk b *
            ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2) =
          PowerSeries.mk b - C 80 * (PowerSeries.mk b * X ^ 1)
            + C 2508 * (PowerSeries.mk b * X ^ 2) - C 38336 * (PowerSeries.mk b * X ^ 3)
            + C 283840 * (PowerSeries.mk b * X ^ 4) - C 806400 * (PowerSeries.mk b * X ^ 5) := by
      rw [hdenom]
      simp only [map_ofNat]
      ring
    have hnum_eq :
        (362880 - 23733610 * X + 574782136 * X ^ 2 - 6066574082 * X ^ 3
          + 23063767496 * X ^ 4 + 1306804904 * X ^ 5 + 19195078240 * X ^ 6
          + 99691196928 * X ^ 7 + 5798373293056 * X ^ 8 + 140546260769280 * X ^ 9
          - 1838864889858048 * X ^ 10 : PowerSeries ℚ) =
        C 362880 - C 23733610 * X ^ 1 + C 574782136 * X ^ 2 - C 6066574082 * X ^ 3
          + C 23063767496 * X ^ 4 + C 1306804904 * X ^ 5 + C 19195078240 * X ^ 6
          + C 99691196928 * X ^ 7 + C 5798373293056 * X ^ 8 + C 140546260769280 * X ^ 9
          - C 1838864889858048 * X ^ 10 := by
      simp only [map_ofNat, pow_one]
    rw [hpoly, hnum_eq]
    apply PowerSeries.ext
    intro n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
    by_cases hsmall : n ≤ 10
    · interval_cases n <;>
        norm_num [hinit, initial, coeff_C_mul, coeff_C, coeff_X_pow]
    · simp only [ite_eq_left (show 1 ≤ n by omega), ite_eq_left (show 2 ≤ n by omega),
        ite_eq_left (show 3 ≤ n by omega), ite_eq_left (show 4 ≤ n by omega),
        ite_eq_left (show 5 ≤ n by omega), ite_eq_left (show 6 ≤ n by omega),
        ite_eq_left (show 7 ≤ n by omega), ite_eq_left (show 8 ≤ n by omega),
        ite_eq_left (show 9 ≤ n by omega), ite_eq_left (show 10 ≤ n by omega),
        coeff_C,
        show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega,
        show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 5 ≠ 0 by omega,
        show n - 6 ≠ 0 by omega, show n - 7 ≠ 0 by omega, show n - 8 ≠ 0 by omega,
        show n - 9 ≠ 0 by omega, show n - 10 ≠ 0 by omega,
        ↓reduceIte, add_zero, sub_zero]
      have hr := hrec (n - 5) (by omega)
      have h5 : n - 5 + 5 = n := by omega
      have h4 : n - 5 + 4 = n - 1 := by omega
      have h3 : n - 5 + 3 = n - 2 := by omega
      have h2 : n - 5 + 2 = n - 3 := by omega
      have h1 : n - 5 + 1 = n - 4 := by omega
      rw [h5, h4, h3, h2, h1] at hr
      linarith
  exact ⟨hclosed, hgf⟩

end OMA.R_oeis_a179967_R1

-- Reduction oeis-a179967.R1.H3.R1: splits a(5) = 649347224736 into four disjoint
-- permutation counts via reversal and reversal+value-reflection symmetries on Fin 19:
--   a(5) = A + 2 * (B1 + 2 * B2 + B3)
--        = 428683184544 + 2 * (90873209856 + 2 * 9055789968 + 1347230304).
-- Credit: @kingsznhone

namespace OMA.R_oeis_a179967_R1_H3_R1

noncomputable def H1 : Prop :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
    (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
    ¬ (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
    ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (6 : Fin 19)))).card =
    428683184544

noncomputable def H2 : Prop :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
    (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
    (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
    ¬ (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
    ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)))).card =
    90873209856

noncomputable def H3 : Prop :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
    (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
    (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
    (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
    ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)))).card =
    9055789968

noncomputable def H4 : Prop :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
    (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
    (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
    (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
    (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)))).card =
    1347230304

private lemma rev_castSucc_eq_succ_rev (j : Fin 18) :
    Fin.rev (j.castSucc : Fin 19) = (Fin.rev j).succ := by
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  omega

private lemma rev_succ_eq_castSucc_rev (j : Fin 18) :
    Fin.rev (j.succ : Fin 19) = (Fin.rev j).castSucc := by
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a179967_R1.H3 := by
  intro h1 h2 h3 h4
  classical
  let P : Equiv.Perm (Fin 19) → Prop := fun p =>
    ∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|
  let E : Fin 19 → Fin 19 → Equiv.Perm (Fin 19) → Prop := fun a b p =>
    ∃ j : Fin 18, p j.castSucc = a ∧ p j.succ = b
  let S : Finset (Equiv.Perm (Fin 19)) := Finset.univ.filter P
  let SA : Finset (Equiv.Perm (Fin 19)) := S.filter (fun p => ¬ E 6 12 p ∧ ¬ E 12 6 p)
  let S612 : Finset (Equiv.Perm (Fin 19)) := S.filter (fun p => E 6 12 p)
  let S126 : Finset (Equiv.Perm (Fin 19)) := S.filter (fun p => E 12 6 p)
  have hS_eq : OMA.S_oeis_a179967.a 5 = S.card := by
    unfold OMA.S_oeis_a179967.a
    apply congrArg Finset.card
    ext p
    simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hdisj_dir : ∀ p : Equiv.Perm (Fin 19), E 6 12 p → ¬ E 12 6 p := by
    rintro p ⟨j, hj1, hj2⟩ ⟨k, hk1, hk2⟩
    have h1' : j.castSucc = k.succ := p.injective (hj1.trans hk2.symm)
    have h2' : j.succ = k.castSucc := p.injective (hj2.trans hk1.symm)
    have hv1 : j.val = k.val + 1 := congrArg Fin.val h1'
    have hv2 : j.val + 1 = k.val := congrArg Fin.val h2'
    omega
  have hSA_union : S = SA ∪ (S612 ∪ S126) := by
    ext p
    simp only [SA, S612, S126, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h612 : E 6 12 p
      · exact Or.inr (Or.inl ⟨hp, h612⟩)
      · by_cases h126 : E 12 6 p
        · exact Or.inr (Or.inr ⟨hp, h126⟩)
        · exact Or.inl ⟨hp, h612, h126⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hS_card : S.card = SA.card + S612.card + S126.card := by
    rw [hSA_union, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · omega
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S612, S126, Finset.mem_filter] at hp1 hp2
      exact hdisj_dir p hp1.2 hp2.2
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [SA, S612, S126, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩
      · exact hp1.2.1 h
      · exact hp1.2.2 h
  have hrev_P : ∀ p : Equiv.Perm (Fin 19), P p → P (Fin.revPerm.trans p) := by
    intro p hp i j hij
    have hrev_ij : (Fin.rev i).val + 1 = (Fin.rev j).val := by
      simp only [Fin.val_rev]
      have hi := i.isLt
      have hj := j.isLt
      omega
    have h := hp (Fin.rev j) (Fin.rev i) hrev_ij
    simpa [Equiv.trans_apply, Fin.revPerm_apply, abs_sub_comm] using h
  have hrev_E : ∀ (a b : Fin 19) (p : Equiv.Perm (Fin 19)),
      E a b (Fin.revPerm.trans p) ↔ E b a p := by
    intro a b p
    constructor
    · rintro ⟨j, hj1, hj2⟩
      refine ⟨Fin.rev j, ?_, ?_⟩
      · simpa [Equiv.trans_apply, Fin.revPerm_apply, rev_succ_eq_castSucc_rev] using hj2
      · simpa [Equiv.trans_apply, Fin.revPerm_apply, rev_castSucc_eq_succ_rev] using hj1
    · rintro ⟨j, hj1, hj2⟩
      refine ⟨Fin.rev j, ?_, ?_⟩
      · simp only [Equiv.trans_apply, Fin.revPerm_apply, rev_castSucc_eq_succ_rev, Fin.rev_rev]
        exact hj2
      · simp only [Equiv.trans_apply, Fin.revPerm_apply, rev_succ_eq_castSucc_rev, Fin.rev_rev]
        exact hj1
  have hS126_eq : S126.card = S612.card := by
    refine Finset.card_bij (fun p _ => Fin.revPerm.trans p) ?_ ?_ ?_
    · intro p hp
      simp only [S126, S612, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hrev_P p hp.1, (hrev_E 6 12 p).mpr hp.2⟩
    · intro p₁ _ p₂ _ heq
      apply Equiv.ext
      intro x
      have hx := Equiv.congr_fun heq (Fin.rev x)
      simpa [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using hx
    · intro p hp
      refine ⟨Fin.revPerm.trans p, ?_, ?_⟩
      · simp only [S126, S612, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hrev_P p hp.1, (hrev_E 12 6 p).mpr hp.2⟩
      · apply Equiv.ext
        intro x
        simp [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
  let SB1 : Finset (Equiv.Perm (Fin 19)) := S612.filter (fun p => ¬ E 0 6 p ∧ ¬ E 12 18 p)
  let SB2 : Finset (Equiv.Perm (Fin 19)) := S612.filter (fun p => E 0 6 p ∧ ¬ E 12 18 p)
  let SB2' : Finset (Equiv.Perm (Fin 19)) := S612.filter (fun p => ¬ E 0 6 p ∧ E 12 18 p)
  let SB3 : Finset (Equiv.Perm (Fin 19)) := S612.filter (fun p => E 0 6 p ∧ E 12 18 p)
  have hS612_union : S612 = (SB1 ∪ SB2) ∪ (SB2' ∪ SB3) := by
    ext p
    simp only [SB1, SB2, SB2', SB3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h18 : E 12 18 p
      · by_cases h06 : E 0 6 p
        · exact Or.inr (Or.inr ⟨hp, h06, h18⟩)
        · exact Or.inr (Or.inl ⟨hp, h06, h18⟩)
      · by_cases h06 : E 0 6 p
        · exact Or.inl (Or.inr ⟨hp, h06, h18⟩)
        · exact Or.inl (Or.inl ⟨hp, h06, h18⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp
  have hS612_card : S612.card = SB1.card + SB2.card + SB2'.card + SB3.card := by
    rw [hS612_union, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · omega
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [SB2', SB3, Finset.mem_filter] at hp1 hp2
      exact hp1.2.1 hp2.2.1
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [SB1, SB2, Finset.mem_filter] at hp1 hp2
      exact hp1.2.1 hp2.2.1
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [SB1, SB2, SB2', SB3, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      rcases hp1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rcases hp2 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> exact h h'
  have hrefl_P : ∀ p : Equiv.Perm (Fin 19), P p → P ((Fin.revPerm.trans p).trans Fin.revPerm) := by
    intro p hp i j hij
    have hp' := hrev_P p hp i j hij
    have hval : ∀ x : Fin 19, ((Fin.rev x).val : ℤ) = 18 - (x.val : ℤ) := by
      intro x
      simp only [Fin.val_rev]
      have hx := x.isLt
      omega
    have heq :
        |(((Fin.revPerm.trans p).trans Fin.revPerm i).val : ℤ) -
          (((Fin.revPerm.trans p).trans Fin.revPerm j).val : ℤ)| =
        |((Fin.revPerm.trans p i).val : ℤ) - ((Fin.revPerm.trans p j).val : ℤ)| := by
      simp only [Equiv.trans_apply, Fin.revPerm_apply, hval]
      rw [show (18 : ℤ) - ((p (Fin.rev i)).val : ℤ) - (18 - ((p (Fin.rev j)).val : ℤ)) =
        -(((p (Fin.rev i)).val : ℤ) - ((p (Fin.rev j)).val : ℤ)) by ring, abs_neg]
    rw [heq]
    exact hp'
  have hrefl_E : ∀ (a b : Fin 19) (p : Equiv.Perm (Fin 19)),
      E a b ((Fin.revPerm.trans p).trans Fin.revPerm) ↔ E (Fin.rev b) (Fin.rev a) p := by
    intro a b p
    rw [← hrev_E (Fin.rev a) (Fin.rev b) p]
    constructor
    · rintro ⟨j, hj1, hj2⟩
      refine ⟨j, ?_, ?_⟩
      · have h := congrArg Fin.rev hj1
        simpa [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using h
      · have h := congrArg Fin.rev hj2
        simpa [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using h
    · rintro ⟨j, hj1, hj2⟩
      refine ⟨j, ?_, ?_⟩
      · simp only [Equiv.trans_apply, Fin.revPerm_apply]
        rw [show p (Fin.rev j.castSucc) = Fin.rev a from hj1, Fin.rev_rev]
      · simp only [Equiv.trans_apply, Fin.revPerm_apply]
        rw [show p (Fin.rev j.succ) = Fin.rev b from hj2, Fin.rev_rev]
  have hrev6 : Fin.rev (6 : Fin 19) = (12 : Fin 19) := by decide
  have hrev12 : Fin.rev (12 : Fin 19) = (6 : Fin 19) := by decide
  have hrev0 : Fin.rev (0 : Fin 19) = (18 : Fin 19) := by decide
  have hrev18 : Fin.rev (18 : Fin 19) = (0 : Fin 19) := by decide
  have hSB2'_eq : SB2'.card = SB2.card := by
    refine Finset.card_bij (fun p _ => (Fin.revPerm.trans p).trans Fin.revPerm) ?_ ?_ ?_
    · intro p hp
      simp only [SB2', SB2, S612, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨⟨hrefl_P p hp.1.1, ?_⟩, ?_, ?_⟩
      · rw [hrefl_E, hrev12, hrev6]; exact hp.1.2
      · rw [hrefl_E, hrev6, hrev0]; exact hp.2.2
      · rw [hrefl_E, hrev18, hrev12]; exact hp.2.1
    · intro p₁ _ p₂ _ heq
      apply Equiv.ext
      intro x
      have hx := congrArg Fin.rev (Equiv.congr_fun heq (Fin.rev x))
      simpa [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using hx
    · intro p hp
      refine ⟨(Fin.revPerm.trans p).trans Fin.revPerm, ?_, ?_⟩
      · simp only [SB2', SB2, S612, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨⟨hrefl_P p hp.1.1, ?_⟩, ?_, ?_⟩
        · rw [hrefl_E, hrev12, hrev6]; exact hp.1.2
        · rw [hrefl_E, hrev6, hrev0]; exact hp.2.2
        · rw [hrefl_E, hrev18, hrev12]; exact hp.2.1
      · apply Equiv.ext
        intro x
        simp [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
  have hSA_val : SA.card = 428683184544 := by
    rw [← h1]
    apply congrArg Finset.card
    ext p
    simp only [SA, S, P, E, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSB1_val : SB1.card = 90873209856 := by
    rw [← h2]
    apply congrArg Finset.card
    ext p
    simp only [SB1, S612, S, P, E, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hSB2_val : SB2.card = 9055789968 := by
    rw [← h3]
    apply congrArg Finset.card
    ext p
    simp only [SB2, S612, S, P, E, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hSB3_val : SB3.card = 1347230304 := by
    rw [← h4]
    apply congrArg Finset.card
    ext p
    simp only [SB3, S612, S, P, E, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  change OMA.S_oeis_a179967.a 5 = 649347224736
  omega

end OMA.R_oeis_a179967_R1_H3_R1

-- Reduction oeis-a179967.R1.H3.R1.H1.R1: splits Case A of n=5 (428683184544) into
--   H1: permutation-to-DP bijection and Euler closure bridge
--   H2: kernel-verified RO-BST evaluation of the 19-step 3-signature DP

namespace OMA.R_oeis_a179967_R1_H3_R1_H1_R1

open Finset

noncomputable def H1 : Prop :=
  let S := Multiset (Fin 3 × Fin 3)
  let st (t w : Fin 3) (g : S → ℕ) (M : S) : ℕ := let E:=M.erase; (if (w,w)∈M then g (E (w,w)) else 0) + ∑ a : Fin 3, ((if (a,w)∈M then (M.count (a,t)+1)*g (E (a,w)+{(a,t)}) else 0) + (if (w,a)∈M then (M.count (t,a)+1)*g (E (w,a)+{(t,a)}) else 0) + ∑ d : Fin 3, if (a,d)∈M then let Q:=E (a,d)+{(a,t)}+{(t,d)}; Q.count (a,t)*(Q.count (t,d)-(if a=t ∧ d=t then 1 else 0))*g Q else 0)
  let ok (f : ℕ → S → ℕ) : Prop := (∀ M, f 0 M = if M=0 then 1 else 0) ∧ ∀ s<19, ∀ M, f (s+1) M = let l:=1+([4,7,10,13,16,18].countP (Nat.blt s)); if M.countP (·.1=2)≤l ∧ M.countP (·.2=2)≤l ∧ (s=18 → (2,2)∉M) then (if s∈[0,2,5,8,11,14] then (if (0,0)∈M then f s (M.erase (0,0)) else 0) else if s∈[1,3,6,9,12,15,17] then st 0 2 (f s) M else st 2 1 (f s) M) else 0
  let K (k : ℕ) : S := ∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k/8^(3*a.1+b.1)) % 8) (a,b)
  let rf (m r : ℕ) := ∏ i ∈ range r, (m+i)
  let core (a b c d x y : ℕ) := if a+y=d+x then a.factorial*d.factorial*rf (a+1-x) c*rf (a+y) b else 0
  let cws (a b c d x u v : ℕ) := if u+v=0 then (if a+b+c+d=0 then 1 else a*core (a-1) b c d x 1+b*core a (b-1) c d x 1+c*core a b (c-1) d x 0+d*core a b c (d-1) x 0) else core a b c d x u
  let cls (M : S) := let a:=M.count (0,0); let b:=M.count (0,1); let c:=M.count (1,0); let d:=M.count (1,1); let su:=M.count (2,0); let ut:=M.count (0,2); let sv:=M.count (2,1); let vt:=M.count (1,2); if a+b+c+d+su+ut+sv+vt=0 then 0 else if su+sv=0 then (if a+b+c+d+ut+vt=1 then 1 else a*cws (a-1) b c d 0 ut vt+b*cws a (b-1) c d 1 ut vt+c*cws a b (c-1) d 0 ut vt+d*cws a b c (d-1) 1 ut vt) else cws a b c d sv ut vt
  ∀ f, ok f → (univ.filter fun p : Equiv.Perm (Fin 19) => (∀ i j : Fin 19, j.1+1=i.1 → (5:ℤ) < |((p i).1:ℤ)-((p j).1:ℤ)|) ∧ ¬(∃ j : Fin 18, p j.castSucc=6 ∧ p j.succ=12) ∧ ¬(∃ j : Fin 18, p j.castSucc=12 ∧ p j.succ=6)).card = ∑ k ∈ range 134217728, f 19 (K k) * cls (K k)

noncomputable def H2 : Prop :=
  let S := Multiset (Fin 3 × Fin 3)
  let st (t w : Fin 3) (g : S → ℕ) (M : S) : ℕ := let E:=M.erase; (if (w,w)∈M then g (E (w,w)) else 0) + ∑ a : Fin 3, ((if (a,w)∈M then (M.count (a,t)+1)*g (E (a,w)+{(a,t)}) else 0) + (if (w,a)∈M then (M.count (t,a)+1)*g (E (w,a)+{(t,a)}) else 0) + ∑ d : Fin 3, if (a,d)∈M then let Q:=E (a,d)+{(a,t)}+{(t,d)}; Q.count (a,t)*(Q.count (t,d)-(if a=t ∧ d=t then 1 else 0))*g Q else 0)
  let ok (f : ℕ → S → ℕ) : Prop := (∀ M, f 0 M = if M=0 then 1 else 0) ∧ ∀ s<19, ∀ M, f (s+1) M = let l:=1+([4,7,10,13,16,18].countP (Nat.blt s)); if M.countP (·.1=2)≤l ∧ M.countP (·.2=2)≤l ∧ (s=18 → (2,2)∉M) then (if s∈[0,2,5,8,11,14] then (if (0,0)∈M then f s (M.erase (0,0)) else 0) else if s∈[1,3,6,9,12,15,17] then st 0 2 (f s) M else st 2 1 (f s) M) else 0
  let K (k : ℕ) : S := ∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k/8^(3*a.1+b.1)) % 8) (a,b)
  let rf (m r : ℕ) := ∏ i ∈ range r, (m+i)
  let core (a b c d x y : ℕ) := if a+y=d+x then a.factorial*d.factorial*rf (a+1-x) c*rf (a+y) b else 0
  let cws (a b c d x u v : ℕ) := if u+v=0 then (if a+b+c+d=0 then 1 else a*core (a-1) b c d x 1+b*core a (b-1) c d x 1+c*core a b (c-1) d x 0+d*core a b c (d-1) x 0) else core a b c d x u
  let cls (M : S) := let a:=M.count (0,0); let b:=M.count (0,1); let c:=M.count (1,0); let d:=M.count (1,1); let su:=M.count (2,0); let ut:=M.count (0,2); let sv:=M.count (2,1); let vt:=M.count (1,2); if a+b+c+d+su+ut+sv+vt=0 then 0 else if su+sv=0 then (if a+b+c+d+ut+vt=1 then 1 else a*cws (a-1) b c d 0 ut vt+b*cws a (b-1) c d 1 ut vt+c*cws a b (c-1) d 0 ut vt+d*cws a b c (d-1) 1 ut vt) else cws a b c d sv ut vt
  ∃ f, ok f ∧ ∑ k ∈ range 134217728, f 19 (K k) * cls (K k) = 428683184544

theorem main : H1 → H2 → OMA.R_oeis_a179967_R1_H3_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rcases h2 with ⟨f, hf, hsum⟩
  exact (h1 f hf).trans hsum

end OMA.R_oeis_a179967_R1_H3_R1_H1_R1

-- Reduction oeis-a179967.R1.H3.R1.H3.R1: splits Case B2 of n=5 (9055789968) into
--   H1: permutation-to-DP bijection and Euler closure bridge (19 -> 17 contracted vertices)
--   H2: kernel-verified RO-BST evaluation of the 17-step 3-signature DP

namespace OMA.R_oeis_a179967_R1_H3_R1_H3_R1

open Finset

noncomputable def H1 : Prop :=
  let S := Multiset (Fin 3 × Fin 3)
  let st (t w : Fin 3) (g : S → ℕ) (M : S) : ℕ := let E:=M.erase; (if (w,w)∈M then g (E (w,w)) else 0) + ∑ a : Fin 3, ((if (a,w)∈M then (M.count (a,t)+1)*g (E (a,w)+{(a,t)}) else 0) + (if (w,a)∈M then (M.count (t,a)+1)*g (E (w,a)+{(t,a)}) else 0) + ∑ d : Fin 3, if (a,d)∈M then let Q:=E (a,d)+{(a,t)}+{(t,d)}; Q.count (a,t)*(Q.count (t,d)-(if a=t ∧ d=t then 1 else 0))*g Q else 0)
  let ok (f : ℕ → S → ℕ) : Prop := (∀ M, f 0 M = if M=0 then 1 else 0) ∧ ∀ s<17, ∀ M, f (s+1) M = let l:=1+([3,6,9,12,15,16].countP (Nat.blt s)); if M.countP (·.1=2)≤l ∧ M.countP (·.2=2)≤l ∧ (s=16 → (2,2)∉M) then (if s=0 then (if (0,1)∈M then f 0 (M.erase (0,1)) else 0) else if s∈[1,4,7,10,13] then (if (0,0)∈M then f s (M.erase (0,0)) else 0) else if s∈[2,5,8,11,14] then st 0 2 (f s) M else st 2 1 (f s) M) else 0
  let K (k : ℕ) : S := ∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k/8^(3*a.1+b.1)) % 8) (a,b)
  let rf (m r : ℕ) := ∏ i ∈ range r, (m+i)
  let core (a b c d x y : ℕ) := if a+y=d+x then a.factorial*d.factorial*rf (a+1-x) c*rf (a+y) b else 0
  let cws (a b c d x u v : ℕ) := if u+v=0 then (if a+b+c+d=0 then 1 else a*core (a-1) b c d x 1+b*core a (b-1) c d x 1+c*core a b (c-1) d x 0+d*core a b c (d-1) x 0) else core a b c d x u
  let cls (M : S) := let a:=M.count (0,0); let b:=M.count (0,1); let c:=M.count (1,0); let d:=M.count (1,1); let su:=M.count (2,0); let ut:=M.count (0,2); let sv:=M.count (2,1); let vt:=M.count (1,2); if a+b+c+d+su+ut+sv+vt=0 then 0 else if su+sv=0 then (if a+b+c+d+ut+vt=1 then 1 else a*cws (a-1) b c d 0 ut vt+b*cws a (b-1) c d 1 ut vt+c*cws a b (c-1) d 0 ut vt+d*cws a b c (d-1) 1 ut vt) else cws a b c d sv ut vt
  ∀ f, ok f → (univ.filter fun p : Equiv.Perm (Fin 19) => (∀ i j : Fin 19, j.1+1=i.1 → (5:ℤ) < |((p i).1:ℤ)-((p j).1:ℤ)|) ∧ (∃ j : Fin 18, p j.castSucc=6 ∧ p j.succ=12) ∧ (∃ j : Fin 18, p j.castSucc=0 ∧ p j.succ=6) ∧ ¬(∃ j : Fin 18, p j.castSucc=12 ∧ p j.succ=18)).card = ∑ k ∈ range 134217728, f 17 (K k) * cls (K k)

noncomputable def H2 : Prop :=
  let S := Multiset (Fin 3 × Fin 3)
  let st (t w : Fin 3) (g : S → ℕ) (M : S) : ℕ := let E:=M.erase; (if (w,w)∈M then g (E (w,w)) else 0) + ∑ a : Fin 3, ((if (a,w)∈M then (M.count (a,t)+1)*g (E (a,w)+{(a,t)}) else 0) + (if (w,a)∈M then (M.count (t,a)+1)*g (E (w,a)+{(t,a)}) else 0) + ∑ d : Fin 3, if (a,d)∈M then let Q:=E (a,d)+{(a,t)}+{(t,d)}; Q.count (a,t)*(Q.count (t,d)-(if a=t ∧ d=t then 1 else 0))*g Q else 0)
  let ok (f : ℕ → S → ℕ) : Prop := (∀ M, f 0 M = if M=0 then 1 else 0) ∧ ∀ s<17, ∀ M, f (s+1) M = let l:=1+([3,6,9,12,15,16].countP (Nat.blt s)); if M.countP (·.1=2)≤l ∧ M.countP (·.2=2)≤l ∧ (s=16 → (2,2)∉M) then (if s=0 then (if (0,1)∈M then f 0 (M.erase (0,1)) else 0) else if s∈[1,4,7,10,13] then (if (0,0)∈M then f s (M.erase (0,0)) else 0) else if s∈[2,5,8,11,14] then st 0 2 (f s) M else st 2 1 (f s) M) else 0
  let K (k : ℕ) : S := ∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k/8^(3*a.1+b.1)) % 8) (a,b)
  let rf (m r : ℕ) := ∏ i ∈ range r, (m+i)
  let core (a b c d x y : ℕ) := if a+y=d+x then a.factorial*d.factorial*rf (a+1-x) c*rf (a+y) b else 0
  let cws (a b c d x u v : ℕ) := if u+v=0 then (if a+b+c+d=0 then 1 else a*core (a-1) b c d x 1+b*core a (b-1) c d x 1+c*core a b (c-1) d x 0+d*core a b c (d-1) x 0) else core a b c d x u
  let cls (M : S) := let a:=M.count (0,0); let b:=M.count (0,1); let c:=M.count (1,0); let d:=M.count (1,1); let su:=M.count (2,0); let ut:=M.count (0,2); let sv:=M.count (2,1); let vt:=M.count (1,2); if a+b+c+d+su+ut+sv+vt=0 then 0 else if su+sv=0 then (if a+b+c+d+ut+vt=1 then 1 else a*cws (a-1) b c d 0 ut vt+b*cws a (b-1) c d 1 ut vt+c*cws a b (c-1) d 0 ut vt+d*cws a b c (d-1) 1 ut vt) else cws a b c d sv ut vt
  ∃ f, ok f ∧ ∑ k ∈ range 134217728, f 17 (K k) * cls (K k) = 9055789968

theorem main : H1 → H2 → OMA.R_oeis_a179967_R1_H3_R1.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rcases h2 with ⟨f, hf, hsum⟩
  exact (h1 f hf).trans hsum

end OMA.R_oeis_a179967_R1_H3_R1_H3_R1

-- Reduction oeis-a179967.R1.H4.R1: splits H4 into the infinite 5-term recurrence (H1)
-- and the five initial bulk values a(6)..a(10) (H2).
-- Credit: @kingsznhone

namespace OMA.R_oeis_a179967_R1_H4_R1

noncomputable def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    OMA.S_oeis_a179967.a (n + 5) + 2508 * OMA.S_oeis_a179967.a (n + 3) +
      283840 * OMA.S_oeis_a179967.a (n + 1) =
    80 * OMA.S_oeis_a179967.a (n + 4) + 38336 * OMA.S_oeis_a179967.a (n + 2) +
      806400 * OMA.S_oeis_a179967.a n

noncomputable def H2 : Prop :=
  OMA.S_oeis_a179967.a 6 = 13291588850304 ∧
  OMA.S_oeis_a179967.a 7 = 272770133833728 ∧
  OMA.S_oeis_a179967.a 8 = 5592974244848640 ∧
  OMA.S_oeis_a179967.a 9 = 114589457811509760 ∧
  OMA.S_oeis_a179967.a 10 = 2346003227357153280

theorem main : H1 → H2 → OMA.R_oeis_a179967_R1.H4 := by
  intro h1 h2
  exact ⟨h2, h1⟩

end OMA.R_oeis_a179967_R1_H4_R1

-- Reduction oeis-a179967.R1.H4.R1.H2.R1: splits a(6)..a(10) into
--   H1: bulk transfer + Euler closure + 5-step matrix evaluation from the 66 Klein-4 canonical H_0 counts
--   H2: initial-pair DP theorem equating H_0 forest counts to the 21-step 3-signature recurrence
--   H3: kernel evaluation of the 21-step 3-signature recurrence on the 66 canonical states

namespace OMA.R_oeis_a179967_R1_H4_R1_H2_R1

open List

noncomputable def H1 : Prop :=
  let tag (x : Fin 21) : ℕ := if x.1 < 7 then 0 else if x.1 < 14 then 2 else 1
  let adj (a b : Fin 21) : Prop := (a.1/7+1 = b.1/7 ∧ a.1 % 7 ≤ b.1 % 7) ∨ (b.1/7+1 = a.1/7 ∧ b.1 % 7 ≤ a.1 % 7)
  let h0Count (k : ℕ) : ℕ := Nat.card { P : Finset (List (Fin 21)) // (∀ p ∈ P, p ≠ [] ∧ p.Nodup ∧ p.IsChain adj) ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → List.Disjoint p q) ∧ (∀ v : Fin 21, ∃ p ∈ P, v ∈ p) ∧ (∑ p ∈ P, 8^(3*tag (p.headD 0)+tag (p.getLastD 0))) = k }
  let q (a b c d e f g h : ℕ) := a+8*(b+8*(f+8*(c+8*(d+8*(h+8*(e+8*g))))))
  let r := range
  let cs := (r 8).flatMap fun a => (r (8-a)).flatMap fun b => (r (8-a-b)).flatMap fun c => let d:=7-a-b-c; (r 3).flatMap fun x => (r 3).flatMap fun y => let e:=x % 2; let g:=x/2; let f:=y % 2; let h:=y/2; let k:=q a b c d e f g h; if e+f≤d ∧ g+h≤a ∧ a+e+f≤d+1 ∧ d+g+h≤a+1 ∧ k≤q a c b d f e h g ∧ k≤q d c b a g h e f ∧ k≤q d b c a h g f e then [k] else []
  let B := 3155000000
  (cs.foldl (fun a k => a*B+h0Count k) 0 = 34575013192525133110760998591855155419816662186879511903108868748509697088697948502284711800301988790098648093071771601322456301247396854936453979515091117231660160569368724149627300161522180516017671440767732000885829985390003642032617921689086477748038621710160493914761164873460891721043488994043481675875104126781308945537286684588215326858381878197899899522885004082494348504223459062835164188488166487744957518291509246891541863691414155719652931465546179438483114452303270547382302096355721853880434575407957612978203911537811188519176118605236333077709989929421541288235709266103859072883110975401903523331105036 ∧ ∀ k ∈ cs, h0Count k < B) →
  OMA.S_oeis_a179967.a 6 = 13291588850304 ∧ OMA.S_oeis_a179967.a 7 = 272770133833728 ∧ OMA.S_oeis_a179967.a 8 = 5592974244848640 ∧ OMA.S_oeis_a179967.a 9 = 114589457811509760 ∧ OMA.S_oeis_a179967.a 10 = 2346003227357153280

noncomputable def H2 : Prop :=
  let tag (x : Fin 21) : ℕ := if x.1 < 7 then 0 else if x.1 < 14 then 2 else 1
  let adj (a b : Fin 21) : Prop := (a.1/7+1 = b.1/7 ∧ a.1 % 7 ≤ b.1 % 7) ∨ (b.1/7+1 = a.1/7 ∧ b.1 % 7 ≤ a.1 % 7)
  let h0Count (k : ℕ) : ℕ := Nat.card { P : Finset (List (Fin 21)) // (∀ p ∈ P, p ≠ [] ∧ p.Nodup ∧ p.IsChain adj) ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → List.Disjoint p q) ∧ (∀ v : Fin 21, ∃ p ∈ P, v ∈ p) ∧ (∑ p ∈ P, 8^(3*tag (p.headD 0)+tag (p.getLastD 0))) = k }
  let S := Multiset (Fin 3 × Fin 3)
  let st (t w : Fin 3) (g : S → ℕ) (M : S) : ℕ := let E:=M.erase; (if (w,w)∈M then g (E (w,w)) else 0) + ∑ a : Fin 3, ((if (a,w)∈M then (M.count (a,t)+1)*g (E (a,w)+{(a,t)}) else 0) + (if (w,a)∈M then (M.count (t,a)+1)*g (E (w,a)+{(t,a)}) else 0) + ∑ d : Fin 3, if (a,d)∈M then let Q:=E (a,d)+{(a,t)}+{(t,d)}; Q.count (a,t)*(Q.count (t,d)-(if a=t ∧ d=t then 1 else 0))*g Q else 0)
  let ok (f : ℕ → S → ℕ) : Prop := (∀ M, f 0 M = if M=0 then 1 else 0) ∧ ∀ s<21, ∀ M, f (s+1) M = let l:=1+(22-s)/3; if M.countP (·.1=2)≤l ∧ M.countP (·.2=2)≤l ∧ (s=20 → (2,2)∉M) then (if s % 3=0 then (if (0,0)∈M then f s (M.erase (0,0)) else 0) else if s % 3=1 then st 0 2 (f s) M else st 2 1 (f s) M) else 0
  let K (k : ℕ) : S := ∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k/8^(3*a.1+b.1)) % 8) (a,b)
  ∀ f, ok f → ∀ k : ℕ, k < 8^8 → (k/262144) % 8+(k/2097152) % 8 ≤ 1 → (k/64) % 8+(k/32768) % 8 ≤ 1 → h0Count k = f 21 (K k)

noncomputable def H3 : Prop :=
  let S := Multiset (Fin 3 × Fin 3)
  let st (t w : Fin 3) (g : S → ℕ) (M : S) : ℕ := let E:=M.erase; (if (w,w)∈M then g (E (w,w)) else 0) + ∑ a : Fin 3, ((if (a,w)∈M then (M.count (a,t)+1)*g (E (a,w)+{(a,t)}) else 0) + (if (w,a)∈M then (M.count (t,a)+1)*g (E (w,a)+{(t,a)}) else 0) + ∑ d : Fin 3, if (a,d)∈M then let Q:=E (a,d)+{(a,t)}+{(t,d)}; Q.count (a,t)*(Q.count (t,d)-(if a=t ∧ d=t then 1 else 0))*g Q else 0)
  let ok (f : ℕ → S → ℕ) : Prop := (∀ M, f 0 M = if M=0 then 1 else 0) ∧ ∀ s<21, ∀ M, f (s+1) M = let l:=1+(22-s)/3; if M.countP (·.1=2)≤l ∧ M.countP (·.2=2)≤l ∧ (s=20 → (2,2)∉M) then (if s % 3=0 then (if (0,0)∈M then f s (M.erase (0,0)) else 0) else if s % 3=1 then st 0 2 (f s) M else st 2 1 (f s) M) else 0
  let K (k : ℕ) : S := ∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k/8^(3*a.1+b.1)) % 8) (a,b)
  let q (a b c d e f g h : ℕ) := a+8*(b+8*(f+8*(c+8*(d+8*(h+8*(e+8*g))))))
  let r := range
  let cs := (r 8).flatMap fun a => (r (8-a)).flatMap fun b => (r (8-a-b)).flatMap fun c => let d:=7-a-b-c; (r 3).flatMap fun x => (r 3).flatMap fun y => let e:=x % 2; let g:=x/2; let f:=y % 2; let h:=y/2; let k:=q a b c d e f g h; if e+f≤d ∧ g+h≤a ∧ a+e+f≤d+1 ∧ d+g+h≤a+1 ∧ k≤q a c b d f e h g ∧ k≤q d c b a g h e f ∧ k≤q d b c a h g f e then [k] else []
  let B := 3155000000
  ∃ f, ok f ∧ cs.foldl (fun a k => a*B+f 21 (K k)) 0 = 34575013192525133110760998591855155419816662186879511903108868748509697088697948502284711800301988790098648093071771601322456301247396854936453979515091117231660160569368724149627300161522180516017671440767732000885829985390003642032617921689086477748038621710160493914761164873460891721043488994043481675875104126781308945537286684588215326858381878197899899522885004082494348504223459062835164188488166487744957518291509246891541863691414155719652931465546179438483114452303270547382302096355721853880434575407957612978203911537811188519176118605236333077709989929421541288235709266103859072883110975401903523331105036 ∧ ∀ k ∈ cs, f 21 (K k) < B

theorem main : H1 → H2 → H3 → OMA.R_oeis_a179967_R1_H4_R1.H2 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  have foldl_pack_congr :
      ∀ (B : ℕ) (f g : ℕ → ℕ) (l : List ℕ) (acc : ℕ), (∀ k ∈ l, f k = g k) →
        l.foldl (fun a k => a * B + f k) acc = l.foldl (fun a k => a * B + g k) acc := by
    intro B f g l
    induction l with
    | nil => intro acc _; rfl
    | cons x xs ih =>
      intro acc h
      simp only [List.foldl_cons]
      rw [h x (List.mem_cons_self ..)]
      exact ih (acc * B + g x) (fun k hk => h k (List.mem_cons_of_mem x hk))
  let q (a b c d e f g h : ℕ) := a+8*(b+8*(f+8*(c+8*(d+8*(h+8*(e+8*g))))))
  let r := range
  let cs := (r 8).flatMap fun a => (r (8-a)).flatMap fun b => (r (8-a-b)).flatMap fun c => let d:=7-a-b-c; (r 3).flatMap fun x => (r 3).flatMap fun y => let e:=x % 2; let g:=x/2; let f:=y % 2; let h:=y/2; let k:=q a b c d e f g h; if e+f≤d ∧ g+h≤a ∧ a+e+f≤d+1 ∧ d+g+h≤a+1 ∧ k≤q a c b d f e h g ∧ k≤q d c b a g h e f ∧ k≤q d b c a h g f e then [k] else []
  have hcs_ok :
      ∀ k ∈ cs, k < 8^8 ∧ (k/262144) % 8+(k/2097152) % 8 ≤ 1 ∧ (k/64) % 8+(k/32768) % 8 ≤ 1 := by
    intro k hk
    simp only [cs, r, List.mem_flatMap, List.mem_range] at hk
    rcases hk with ⟨a, ha, b, hb, c, hc, x, hx, y, hy, hk⟩
    split_ifs at hk with hcond
    · simp only [List.mem_singleton] at hk
      subst hk
      dsimp only [q]
      have ha8 : a < 8 := ha
      have hb8 : b < 8 := by omega
      have hc8 : c < 8 := by omega
      have hd8 : 7 - a - b - c < 8 := by omega
      have he2 : x % 2 < 2 := by omega
      have hg2 : x / 2 < 2 := by omega
      have hf2 : y % 2 < 2 := by omega
      have hh2 : y / 2 < 2 := by omega
      have heg : x % 2 + x / 2 ≤ 1 := by omega
      have hfh : y % 2 + y / 2 ≤ 1 := by omega
      set d := 7 - a - b - c
      set e := x % 2
      set g := x / 2
      set f := y % 2
      set h := y / 2
      have hdiv64 : (a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * (e + 8 * g))))))) / 64 =
          f + 8 * (c + 8 * (d + 8 * (h + 8 * (e + 8 * g)))) := by
        have hlt : a + 8 * b < 64 := by omega
        have heq : a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * (e + 8 * g)))))) =
            (a + 8 * b) + 64 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * (e + 8 * g))))) := by ring
        rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, zero_add]
      have hdiv32768 : (a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * (e + 8 * g))))))) / 32768 =
          h + 8 * (e + 8 * g) := by
        have hlt : a + 8 * (b + 8 * (f + 8 * (c + 8 * d))) < 32768 := by omega
        have heq : a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * (e + 8 * g)))))) =
            (a + 8 * (b + 8 * (f + 8 * (c + 8 * d)))) + 32768 * (h + 8 * (e + 8 * g)) := by ring
        rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, zero_add]
      have hdiv262144 : (a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * (e + 8 * g))))))) / 262144 =
          e + 8 * g := by
        have hlt : a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * h)))) < 262144 := by omega
        have heq : a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * (e + 8 * g)))))) =
            (a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * h))))) + 262144 * (e + 8 * g) := by ring
        rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, zero_add]
      have hdiv2097152 : (a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * (e + 8 * g))))))) / 2097152 =
          g := by
        have hlt : a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * e))))) < 2097152 := by omega
        have heq : a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * (e + 8 * g)))))) =
            (a + 8 * (b + 8 * (f + 8 * (c + 8 * (d + 8 * (h + 8 * e)))))) + 2097152 * g := by ring
        rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, zero_add]
      refine ⟨by omega, ?_, ?_⟩
      · rw [hdiv262144, hdiv2097152]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : e < 8), Nat.mod_eq_of_lt (by omega : g < 8)]
        exact heg
      · rw [hdiv64, hdiv32768]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : f < 8),
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : h < 8)]
        exact hfh
    · simp at hk
  rcases h3 with ⟨f, hf, hpack, hlt⟩
  apply h1
  refine ⟨?_, ?_⟩
  · exact (foldl_pack_congr 3155000000 _ _ cs 0 (fun k hk =>
      let ⟨h1', h2', h3'⟩ := hcs_ok k hk
      h2 f hf k h1' h2' h3')).trans hpack
  · intro k hk
    let ⟨h1', h2', h3'⟩ := hcs_ok k hk
    rw [h2 f hf k h1' h2' h3']
    exact hlt k hk

end OMA.R_oeis_a179967_R1_H4_R1_H2_R1
