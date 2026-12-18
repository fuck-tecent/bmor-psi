import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Upper
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Nu

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

namespace Scholz.Chain

open Finset

variable (C : Chain)

section
variable (z : ℕ)

theorem cntP_Bdirty_le (k : ℕ) : cntP (C.Bdirty z) k ≤ (2 * z + 3) * C.nB z := by
  classical
  unfold cntP nB
  have hsub : (Icc 1 k).filter (C.Bdirty z) ⊆
      (C.Bset z).biUnion (fun j => Ioc (C.h z (C.sp j)) (C.h z j) ∪ {C.h z j + 1}) := by
    intro b hb
    simp only [Finset.mem_filter] at hb
    obtain ⟨j, hj, hjb⟩ := hb.2
    rw [Finset.mem_biUnion]
    refine ⟨j, hj, ?_⟩
    rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_singleton]
    rcases hjb with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  calc ((Icc 1 k).filter (C.Bdirty z)).card
      ≤ ((C.Bset z).biUnion (fun j => Ioc (C.h z (C.sp j)) (C.h z j) ∪ {C.h z j + 1})).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ C.Bset z, (Ioc (C.h z (C.sp j)) (C.h z j) ∪ {C.h z j + 1}).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j ∈ C.Bset z, (2 * z + 3) := by
        apply Finset.sum_le_sum
        intro j hj
        have := C.B_sp_layer hj
        calc (Ioc (C.h z (C.sp j)) (C.h z j) ∪ {C.h z j + 1}).card
            ≤ (Ioc (C.h z (C.sp j)) (C.h z j)).card + ({C.h z j + 1} : Finset ℕ).card :=
              Finset.card_union_le _ _
          _ ≤ 2 * z + 3 := by rw [Nat.card_Ioc, Finset.card_singleton]; omega
    _ = (2 * z + 3) * (C.Bset z).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem Mpot_le (u : ℕ) : C.Mpot z u ≤ (2 * z + 4) * C.nB z := by
  classical
  unfold Mpot
  have h1 := C.cntP_Bdirty_le z (C.h z u)
  have h2 : ((C.Bset z).filter (· ≤ u)).card ≤ C.nB z := Finset.card_filter_le _ _
  nlinarith

lemma Fset_le_N {z j : ℕ} (hj : j ∈ C.Fset z) : j ≤ C.N := ((C.mem_Fset).mp hj).1.2

lemma adm_N (S : Finset ℕ) (hS : S ⊆ C.Fset z) : C.Adm S C.N := by
  intro j hj hNj
  have := C.Fset_le_N (hS hj); omega

theorem nu_ec_le (hz : 1 ≤ z) (S : Finset ℕ) (hS : S ⊆ C.Fset z) :
    nu (C.ec z S C.N) ≤ (2 * z + 4) * C.nB z + 1 := by
  obtain ⟨r, hr1, hr2⟩ := C.ec_upper z S hz hS C.N le_rfl (C.adm_N z S hS)
  exact nu_le_of_eq_two_pow_mul hr1
    (le_trans hr2 (Nat.pow_le_pow_right (by norm_num) (C.Mpot_le z C.N)))

lemma Φle_Fset_N : Φle (C.Fset z) C.N = C.Fset z := by
  ext x; rw [mem_Φle]; constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, C.Fset_le_N h⟩

theorem a_N_eq_sum : C.a C.N = ∑ S ∈ (C.Fset z).powerset, C.ec z S C.N := by
  rw [← C.sum_cnt (C.Fset z) (fun x hx => ((C.mem_Fset).mp hx).1.1) C.N le_rfl, Φle_Fset_N]

theorem weight_le (hz : 1 ≤ z) :
    nu (C.a C.N) ≤ ((2 * z + 4) * C.nB z + 1) *
      ((C.Fset z).powerset.filter (fun S => C.ec z S C.N ≠ 0)).card := by
  classical
  rw [C.a_N_eq_sum z]
  calc nu (∑ S ∈ (C.Fset z).powerset, C.ec z S C.N)
      ≤ ∑ S ∈ (C.Fset z).powerset, nu (C.ec z S C.N) := nu_sum_le _ _
    _ = ∑ S ∈ (C.Fset z).powerset.filter (fun S => C.ec z S C.N ≠ 0), nu (C.ec z S C.N) := by
        rw [Finset.sum_filter_of_ne]
        intro S _ hS hz0
        rw [hz0, nu_zero] at hS; exact hS rfl
    _ ≤ ∑ S ∈ (C.Fset z).powerset.filter (fun S => C.ec z S C.N ≠ 0),
          ((2 * z + 4) * C.nB z + 1) := by
        apply Finset.sum_le_sum
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        exact C.nu_ec_le z hz S hS.1
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem weight_le' (hz : 1 ≤ z) :
    nu (C.a C.N) ≤ ((2 * z + 4) * C.nB z + 1) * 2 ^ C.nF z := by
  classical
  refine le_trans (C.weight_le z hz) (Nat.mul_le_mul_left _ ?_)
  calc ((C.Fset z).powerset.filter (fun S => C.ec z S C.N ≠ 0)).card
      ≤ (C.Fset z).powerset.card := Finset.card_filter_le _ _
    _ = 2 ^ C.nF z := by rw [Finset.card_powerset]; rfl

theorem H_le_cntP (S : Finset ℕ) :
    C.H z ≤ cntP (C.CleanNoS z S) (C.H z) + ∑ j ∈ S, C.l z j + S.card +
      (2 * z + 3) * C.nB z := by
  classical
  have hsub : Icc 1 (C.H z) ⊆ ((Icc 1 (C.H z)).filter (C.CleanNoS z S) ∪
      S.biUnion (fun j => Ioc (C.h z (C.sp j)) (C.h z j))) ∪
      ((Icc 1 (C.H z)).filter (C.Bdirty z) ∪ S.image (fun j => C.h z j + 1)) := by
    intro b hb
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc,
      Finset.mem_image]
    by_cases hc : C.CleanNoS z S b
    · exact Or.inl (Or.inl ⟨hb, hc⟩)
    · unfold CleanNoS Clean at hc
      by_cases hx : C.Scross z S b
      · obtain ⟨j, hj, h1, h2⟩ := hx
        exact Or.inl (Or.inr ⟨j, hj, h1, h2⟩)
      by_cases hy : C.Bdirty z b
      · exact Or.inr (Or.inl ⟨hb, hy⟩)
      · have : C.Sbelow z S b := by
          by_contra hn; exact hc ⟨⟨hx, hy⟩, hn⟩
        obtain ⟨j, hj, hjb⟩ := this
        exact Or.inr (Or.inr ⟨j, hj, hjb⟩)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have e1 : ((Icc 1 (C.H z)).filter (C.CleanNoS z S)).card = cntP (C.CleanNoS z S) (C.H z) := rfl
  have e2 : (S.biUnion (fun j => Ioc (C.h z (C.sp j)) (C.h z j))).card ≤ ∑ j ∈ S, C.l z j := by
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun j _ => ?_))
    rw [Nat.card_Ioc]; rfl
  have e3 : ((Icc 1 (C.H z)).filter (C.Bdirty z)).card ≤ (2 * z + 3) * C.nB z :=
    C.cntP_Bdirty_le z (C.H z)
  have e4 : (S.image (fun j => C.h z j + 1)).card ≤ S.card := Finset.card_image_le
  have u1 := Finset.card_union_le ((Icc 1 (C.H z)).filter (C.CleanNoS z S))
    (S.biUnion (fun j => Ioc (C.h z (C.sp j)) (C.h z j)))
  have u2 := Finset.card_union_le ((Icc 1 (C.H z)).filter (C.Bdirty z))
    (S.image (fun j => C.h z j + 1))
  have u3 := Finset.card_union_le (((Icc 1 (C.H z)).filter (C.CleanNoS z S) ∪
      S.biUnion (fun j => Ioc (C.h z (C.sp j)) (C.h z j))))
    ((Icc 1 (C.H z)).filter (C.Bdirty z) ∪ S.image (fun j => C.h z j + 1))
  omega

theorem dvd_ec (hz : 1 ≤ z) (S : Finset ℕ) (hS : S ⊆ C.Fset z) :
    2 ^ (C.H z - (∑ j ∈ S, C.l z j + S.card + (2 * z + 3) * C.nB z)) ∣ C.ec z S C.N := by
  refine dvd_trans (Nat.pow_dvd_pow 2 ?_) (C.ec_dvd z S hz hS C.N le_rfl)
  have := C.H_le_cntP z S
  unfold H at this ⊢
  omega

theorem dvd_ec_of_subset (hz : 1 ≤ z) {I S : Finset ℕ} (hI : I ⊆ C.Fset z) (hSI : S ⊆ I) :
    2 ^ (C.H z - (∑ j ∈ I, (C.l z j + 1) + (2 * z + 3) * C.nB z)) ∣ C.ec z S C.N := by
  refine dvd_trans (Nat.pow_dvd_pow 2 ?_) (C.dvd_ec z hz S (hSI.trans hI))
  have h1 : ∑ j ∈ S, C.l z j + S.card = ∑ j ∈ S, (C.l z j + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have h2 : ∑ j ∈ S, (C.l z j + 1) ≤ ∑ j ∈ I, (C.l z j + 1) :=
    Finset.sum_le_sum_of_subset hSI
  omega

noncomputable def Ycnt (I : Finset ℕ) : ℕ := ∑ S ∈ I.powerset, C.ec z S C.N

theorem dvd_sum_ec (hz : 1 ≤ z) {I : Finset ℕ} (hI : I ⊆ C.Fset z) (T : Finset (Finset ℕ))
    (hT : ∀ S ∈ T, S ⊆ I) :
    2 ^ (C.H z - (∑ j ∈ I, (C.l z j + 1) + (2 * z + 3) * C.nB z)) ∣ ∑ S ∈ T, C.ec z S C.N :=
  Finset.dvd_sum (fun S hS => C.dvd_ec_of_subset z hz hI (hT S hS))

theorem dvd_Ycnt (hz : 1 ≤ z) {I : Finset ℕ} (hI : I ⊆ C.Fset z) :
    2 ^ (C.H z - (∑ j ∈ I, (C.l z j + 1) + (2 * z + 3) * C.nB z)) ∣ C.Ycnt z I :=
  C.dvd_sum_ec z hz hI _ (fun S hS => Finset.mem_powerset.mp hS)

end

end Scholz.Chain
