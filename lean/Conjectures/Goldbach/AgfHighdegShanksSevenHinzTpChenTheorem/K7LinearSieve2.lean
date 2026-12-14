import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Mertens
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7LinearSieve1

/-
Adapted from Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LinearSieve2
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/
open NumberField CMGold

namespace Shanks7

noncomputable section

open scoped BigOperators
open Finset Filter Topology
open Classical

/-- Unified Rosser–Iwaniec combinatorial sieve sum (`true` = upper, `false` = lower). -/
def sieveSum (f : (𝓞 K7) → ℝ) : Bool → ℝ → (𝓞 K7) → List (𝓞 K7) → ℝ
  | _, _, d0, [] => f d0
  | true, D, d0, p :: L =>
      if (CMGold.nrm p : ℝ) ^ 3 < D then
        sieveSum f true D d0 L - sieveSum f false (D / (CMGold.nrm p : ℝ)) (primary (d0 * p)) L
      else
        sieveSum f true D d0 L
  | false, D, d0, p :: L =>
      if (CMGold.nrm p : ℝ) ^ 2 < D then
        sieveSum f false D d0 L - sieveSum f true (D / (CMGold.nrm p : ℝ)) (primary (d0 * p)) L
      else
        0

/-- Upper Rosser–Iwaniec combinatorial sieve sum. -/
def sieveUpperSum (f : (𝓞 K7) → ℝ) (D : ℝ) (d0 : (𝓞 K7)) (L : List (𝓞 K7)) : ℝ :=
  sieveSum f true D d0 L

/-- Lower Rosser–Iwaniec combinatorial sieve sum. -/
def sieveLowerSum (f : (𝓞 K7) → ℝ) (D : ℝ) (d0 : (𝓞 K7)) (L : List (𝓞 K7)) : ℝ :=
  sieveSum f false D d0 L

/-- All primary products of `d0` with sublists of `L`. -/
def subProds : (𝓞 K7) → List (𝓞 K7) → Finset (𝓞 K7)
  | d0, [] => {d0}
  | d0, p :: L => subProds d0 L ∪ subProds (primary (d0 * p)) L

lemma mem_subProds_iff (d0 : (𝓞 K7)) (hd0 : IsPrimary d0) (L : List (𝓞 K7))
    (hLp : ∀ p ∈ L, IsPrimaryPrime p) :
    ∀ d ∈ subProds d0 L, IsPrimary d ∧ d0 ∣ d ∧ kPrimeFactors d ⊆ kPrimeFactors d0 ∪ L.toFinset := by
  induction L generalizing d0 with
  | nil =>
    intro d hd
    simp only [subProds, Finset.mem_singleton] at hd
    subst hd
    exact ⟨hd0, dvd_refl _, Finset.subset_union_left⟩
  | cons p L ih =>
    intro d hd
    have hpp : IsPrimaryPrime p := hLp p (by simp)
    have hL' : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => hLp q (by simp [hq])
    have hd0p : IsPrimary (primary (d0 * p)) :=
      isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
    simp only [subProds, Finset.mem_union] at hd
    rcases hd with h1 | h2
    · rcases ih d0 hd0 hL' d h1 with ⟨hdp, hdvd, hpf⟩
      refine ⟨hdp, hdvd, hpf.trans fun q hq => ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hq ⊢
      tauto
    · rcases ih (primary (d0 * p)) hd0p hL' d h2 with ⟨hdp, hdvd, hpf⟩
      have hd0_dvd : d0 ∣ d := dvd_trans ((primary_associated (d0 * p)).dvd_iff_dvd_right.2 (dvd_mul_right d0 p)) hdvd
      refine ⟨hdp, hd0_dvd, hpf.trans fun q hq => ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hq ⊢
      rcases hq with hq1 | hq2
      · rw [kPrimeFactors_primary, kPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
          kPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hq1
        rcases hq1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr hq2)

lemma subProds_disjoint (d0 : (𝓞 K7)) (hd0 : IsPrimary d0) (p : (𝓞 K7)) (L : List (𝓞 K7))
    (hpp : IsPrimaryPrime p) (hL : ∀ q ∈ L, IsPrimaryPrime q)
    (hp_d0 : p ∉ kPrimeFactors d0) (hp_L : p ∉ L) :
    Disjoint (subProds d0 L) (subProds (primary (d0 * p)) L) := by
  refine Finset.disjoint_left.2 fun d hd1 hd2 => ?_
  have hd0p : IsPrimary (primary (d0 * p)) :=
    isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
  have hpf1 := (mem_subProds_iff d0 hd0 L hL d hd1).2.2
  have hdvd2 := (mem_subProds_iff (primary (d0 * p)) hd0p L hL d hd2).2.1
  have hdp := (mem_subProds_iff d0 hd0 L hL d hd1).1
  have hp_dvd : p ∣ d := dvd_trans ((primary_associated (d0 * p)).dvd_iff_dvd_right.2 (dvd_mul_left p d0)) hdvd2
  have hp_in : p ∈ kPrimeFactors d := mem_kPrimeFactors.2 ⟨isPrimary_ne_zero hdp, hpp, hp_dvd⟩
  have hmem := hpf1 hp_in
  simp only [Finset.mem_union, List.mem_toFinset] at hmem
  rcases hmem with h | h
  · exact hp_d0 h
  · exact hp_L h

lemma sieveUpperLower_linear (X : ℝ) (ω r : (𝓞 K7) → ℝ) (D : ℝ) (d0 : (𝓞 K7)) (L : List (𝓞 K7)) :
    sieveUpperSum (fun d => X * ω d + r d) D d0 L =
      X * sieveUpperSum ω D d0 L + sieveUpperSum r D d0 L ∧
    sieveLowerSum (fun d => X * ω d + r d) D d0 L =
      X * sieveLowerSum ω D d0 L + sieveLowerSum r D d0 L := by
  induction L generalizing D d0 with
  | nil => simp [sieveUpperSum, sieveLowerSum, sieveSum]
  | cons p L ih =>
    constructor
    · simp only [sieveUpperSum, sieveSum]
      split_ifs
      · have h1 := (ih D d0).1
        have h2 := (ih (D / (CMGold.nrm p : ℝ)) (primary (d0 * p))).2
        simp only [sieveUpperSum, sieveLowerSum] at h1 h2
        linarith only [h1, h2]
      · exact (ih D d0).1
    · simp only [sieveLowerSum, sieveSum]
      split_ifs
      · have h1 := (ih D d0).2
        have h2 := (ih (D / (CMGold.nrm p : ℝ)) (primary (d0 * p))).1
        simp only [sieveUpperSum, sieveLowerSum] at h1 h2
        linarith only [h1, h2]
      · ring

/-- Combinatorial Rosser–Iwaniec sieve inequalities for a weighted finite sequence. -/
lemma sieveUpperLower_sift_bounds {α : Type*} (I : Finset α) (a : α → ℝ) (ha : ∀ x ∈ I, 0 ≤ a x)
    (elem : α → (𝓞 K7)) (D : ℝ) (d0 : (𝓞 K7)) (hd0 : IsPrimary d0)
    (L : List (𝓞 K7)) (hL : ∀ p ∈ L, IsPrimaryPrime p)
    (hnd : L.Nodup) (hdisj : ∀ p ∈ L, p ∉ kPrimeFactors d0) :
    (∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ p ∈ L, ¬ p ∣ elem x), a x) ≤
      sieveUpperSum (fun d => ∑ x ∈ I.filter (fun x => d ∣ elem x), a x) D d0 L ∧
    sieveLowerSum (fun d => ∑ x ∈ I.filter (fun x => d ∣ elem x), a x) D d0 L ≤
      (∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ p ∈ L, ¬ p ∣ elem x), a x) := by
  induction L generalizing D d0 with
  | nil =>
    simp [sieveUpperSum, sieveLowerSum, sieveSum]
  | cons p L ih =>
    have hpp : IsPrimaryPrime p := hL p (by simp)
    have hL' : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => hL q (by simp [hq])
    have hp_not_L : p ∉ L := (List.nodup_cons.1 hnd).1
    have hnd' : L.Nodup := (List.nodup_cons.1 hnd).2
    have hdisj' : ∀ q ∈ L, q ∉ kPrimeFactors d0 := fun q hq => hdisj q (by simp [hq])
    have hd0p : IsPrimary (primary (d0 * p)) :=
      isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
    have hdisj_p : ∀ q ∈ L, q ∉ kPrimeFactors (primary (d0 * p)) := by
      intro q hq hmem
      rw [kPrimeFactors_primary, kPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
        kPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hdisj' q hq h1
      · subst h2; exact hp_not_L hq
    have hcop : IsCoprime d0 p := by
      rw [← kCoprime_iff_isCoprime (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1)]
      refine ⟨isPrimary_ne_zero hd0, isPrimary_ne_zero hpp.1, Finset.disjoint_right.2 fun q hq => ?_⟩
      rw [kPrimeFactors_prime hpp, Finset.mem_singleton] at hq
      rw [hq]; exact hdisj p (by simp)
    have hbuchstab :
        (∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ p :: L, ¬ q ∣ elem x), a x) =
        (∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x), a x) -
        (∑ x ∈ I.filter (fun x => primary (d0 * p) ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x), a x) := by
      set S0 := I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x)
      set S1 := I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ p :: L, ¬ q ∣ elem x)
      set S2 := I.filter (fun x => primary (d0 * p) ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x)
      have hpart : S0 = S1 ∪ S2 := by
        ext x
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, List.mem_cons, forall_eq_or_imp]
        have hdvd_iff : primary (d0 * p) ∣ elem x ↔ d0 ∣ elem x ∧ p ∣ elem x := by
          rw [(primary_associated (d0 * p)).dvd_iff_dvd_left]
          exact ⟨fun h => ⟨dvd_trans (dvd_mul_right d0 p) h, dvd_trans (dvd_mul_left p d0) h⟩,
            fun ⟨h1, h2⟩ => hcop.mul_dvd h1 h2⟩
        rw [hdvd_iff]; tauto
      have hdisjS : Disjoint S1 S2 := by
        refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
        have hnot : ¬ p ∣ elem x := (Finset.mem_filter.1 hx1).2.2 p (by simp)
        have hdvd : p ∣ elem x := dvd_trans
          ((primary_associated (d0 * p)).dvd_iff_dvd_right.2 (dvd_mul_left p d0))
          (Finset.mem_filter.1 hx2).2.1
        exact hnot hdvd
      have hsum : ∑ x ∈ S0, a x = (∑ x ∈ S1, a x) + ∑ x ∈ S2, a x := by
        rw [hpart, Finset.sum_union hdisjS]
      linarith only [hsum]
    have hnn_p : 0 ≤ ∑ x ∈ I.filter (fun x => primary (d0 * p) ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x), a x :=
      Finset.sum_nonneg fun x hx => ha x (Finset.mem_filter.1 hx).1
    have hnn_all : 0 ≤ ∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ p :: L, ¬ q ∣ elem x), a x :=
      Finset.sum_nonneg fun x hx => ha x (Finset.mem_filter.1 hx).1
    have ih1 := ih D d0 hd0 hL' hnd' hdisj'
    have ih2 := ih (D / (CMGold.nrm p : ℝ)) (primary (d0 * p)) hd0p hL' hnd' hdisj_p
    simp only [sieveUpperSum, sieveLowerSum] at ih1 ih2 ⊢
    constructor
    · simp only [sieveSum]
      split_ifs
      · linarith only [hbuchstab, ih1.1, ih2.2]
      · linarith only [hbuchstab, ih1.1, hnn_p]
    · simp only [sieveSum]
      split_ifs
      · linarith only [hbuchstab, ih1.2, ih2.1]
      · exact hnn_all

/-- Absolute bound on Rosser–Iwaniec remainder sums over divisors of norm `< CMGold.nrm d0 * D`. -/
lemma abs_sieveUpperLower_le (r : (𝓞 K7) → ℝ) (D : ℝ) (hD : 1 < D)
    (d0 : (𝓞 K7)) (hd0 : IsPrimary d0)
    (L : List (𝓞 K7)) (hL : ∀ p ∈ L, IsPrimaryPrime p)
    (hnd : L.Nodup) (hdisj : ∀ p ∈ L, p ∉ kPrimeFactors d0) :
    |sieveUpperSum r D d0 L| ≤
      ∑ d ∈ (subProds d0 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm d0 : ℝ) * D), |r d| ∧
    |sieveLowerSum r D d0 L| ≤
      ∑ d ∈ (subProds d0 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm d0 : ℝ) * D), |r d| := by
  induction L generalizing D d0 with
  | nil =>
    have hlt : (CMGold.nrm d0 : ℝ) < (CMGold.nrm d0 : ℝ) * D := by
      have hp : (0 : ℝ) < (CMGold.nrm d0 : ℝ) := by exact_mod_cast (nrm_pos_iff d0).2 (isPrimary_ne_zero hd0)
      nlinarith only [hp, hD]
    have hfilt : (subProds d0 []).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm d0 : ℝ) * D) = {d0} := by
      ext d; simp only [subProds, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · intro h; subst h; exact ⟨rfl, hlt⟩
    rw [hfilt, Finset.sum_singleton]
    simp only [sieveUpperSum, sieveLowerSum, sieveSum]
    exact ⟨le_rfl, le_rfl⟩
  | cons p L ih =>
    have hpp : IsPrimaryPrime p := hL p (by simp)
    have hL' : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => hL q (by simp [hq])
    have hp_not_L : p ∉ L := (List.nodup_cons.1 hnd).1
    have hnd' : L.Nodup := (List.nodup_cons.1 hnd).2
    have hdisj' : ∀ q ∈ L, q ∉ kPrimeFactors d0 := fun q hq => hdisj q (by simp [hq])
    have hd0p : IsPrimary (primary (d0 * p)) :=
      isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
    have hdisj_p : ∀ q ∈ L, q ∉ kPrimeFactors (primary (d0 * p)) := by
      intro q hq hmem
      rw [kPrimeFactors_primary, kPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
        kPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hdisj' q hq h1
      · subst h2; exact hp_not_L hq
    have hp_pos : (0 : ℝ) < (CMGold.nrm p : ℝ) := by exact_mod_cast (nrm_pos_iff p).2 (isPrimary_ne_zero hpp.1)
    have hp_ge2 : (2 : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast nrm_prime_ge_two hpp.2
    have hgn_eq : (CMGold.nrm (primary (d0 * p)) : ℝ) * (D / (CMGold.nrm p : ℝ)) = (CMGold.nrm d0 : ℝ) * D := by
      rw [nrm_primary, CMGold.nrm_mul, Nat.cast_mul]; field_simp [hp_pos.ne']
    have hsub_union : (subProds d0 (p :: L)).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm d0 : ℝ) * D) =
        (subProds d0 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm d0 : ℝ) * D) ∪
        (subProds (primary (d0 * p)) L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm (primary (d0 * p)) : ℝ) * (D / (CMGold.nrm p : ℝ))) := by
      rw [hgn_eq, subProds, Finset.filter_union]
    have hdisj_f : Disjoint
        ((subProds d0 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm d0 : ℝ) * D))
        ((subProds (primary (d0 * p)) L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm (primary (d0 * p)) : ℝ) * (D / (CMGold.nrm p : ℝ)))) :=
      (subProds_disjoint d0 hd0 p L hpp hL' (hdisj p (by simp)) hp_not_L).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_split : ∑ d ∈ (subProds d0 (p :: L)).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm d0 : ℝ) * D), |r d| =
        (∑ d ∈ (subProds d0 L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm d0 : ℝ) * D), |r d|) +
        (∑ d ∈ (subProds (primary (d0 * p)) L).filter (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm (primary (d0 * p)) : ℝ) * (D / (CMGold.nrm p : ℝ))), |r d|) := by
      rw [hsub_union, Finset.sum_union hdisj_f]
    have ih1 := ih D hD d0 hd0 hL' hnd' hdisj'
    simp only [sieveUpperSum, sieveLowerSum] at ih1 ⊢
    constructor
    · simp only [sieveSum]
      split_ifs with h3
      · have hDp : 1 < D / (CMGold.nrm p : ℝ) := by
          rw [one_lt_div hp_pos]
          have hp3 : (CMGold.nrm p : ℝ) ^ 3 = (CMGold.nrm p : ℝ) * (CMGold.nrm p : ℝ) ^ 2 := by ring
          have hp2 : (4 : ℝ) ≤ (CMGold.nrm p : ℝ) ^ 2 := by nlinarith only [hp_ge2]
          nlinarith only [h3, hp3, hp2, hp_pos]
        have ih2 := ih (D / (CMGold.nrm p : ℝ)) hDp (primary (d0 * p)) hd0p hL' hnd' hdisj_p
        simp only [sieveUpperSum, sieveLowerSum] at ih2
        have htri := abs_sub (sieveSum r true D d0 L) (sieveSum r false (D / (CMGold.nrm p : ℝ)) (primary (d0 * p)) L)
        linarith only [htri, ih1.1, ih2.2, hsum_split]
      · have hnn : 0 ≤ ∑ d ∈ (subProds (primary (d0 * p)) L).filter
            (fun d => (CMGold.nrm d : ℝ) < (CMGold.nrm (primary (d0 * p)) : ℝ) * (D / (CMGold.nrm p : ℝ))), |r d| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith only [ih1.1, hnn, hsum_split]
    · simp only [sieveSum]
      split_ifs with h2
      · have hDp : 1 < D / (CMGold.nrm p : ℝ) := by
          rw [one_lt_div hp_pos]; nlinarith only [h2, hp_ge2]
        have ih2 := ih (D / (CMGold.nrm p : ℝ)) hDp (primary (d0 * p)) hd0p hL' hnd' hdisj_p
        simp only [sieveUpperSum, sieveLowerSum] at ih2
        have htri := abs_sub (sieveSum r false D d0 L) (sieveSum r true (D / (CMGold.nrm p : ℝ)) (primary (d0 * p)) L)
        linarith only [htri, ih1.2, ih2.1, hsum_split]
      · rw [abs_zero]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Unified pure multiplicative Rosser–Iwaniec main factor (`true` = `G⁺`, `false` = `G⁻`). -/
def sieveG (ω : (𝓞 K7) → ℝ) : Bool → ℝ → List (𝓞 K7) → ℝ
  | _, _, [] => 1
  | true, D, p :: L =>
      if (CMGold.nrm p : ℝ) ^ 3 < D then
        sieveG ω true D L - ω p * sieveG ω false (D / (CMGold.nrm p : ℝ)) L
      else
        sieveG ω true D L
  | false, D, p :: L =>
      if (CMGold.nrm p : ℝ) ^ 2 < D then
        sieveG ω false D L - ω p * sieveG ω true (D / (CMGold.nrm p : ℝ)) L
      else
        0

/-- Pure multiplicative Rosser–Iwaniec upper main factor `G⁺(D, L)`. -/
def sieveGPlus (ω : (𝓞 K7) → ℝ) (D : ℝ) (L : List (𝓞 K7)) : ℝ := sieveG ω true D L

/-- Pure multiplicative Rosser–Iwaniec lower main factor `G⁻(D, L)`. -/
def sieveGMinus (ω : (𝓞 K7) → ℝ) (D : ℝ) (L : List (𝓞 K7)) : ℝ := sieveG ω false D L

/-- Sifting product `V(L) = ∏_{p ∈ L} (1 - ω p)`. -/
def sieveV (ω : (𝓞 K7) → ℝ) : List (𝓞 K7) → ℝ
  | [] => 1
  | p :: L => (1 - ω p) * sieveV ω L

/-- Upper sieve excess `A⁺(D, L) = G⁺(D, L) - V(L)`. -/
def sieveAPlus (ω : (𝓞 K7) → ℝ) (D : ℝ) (L : List (𝓞 K7)) : ℝ :=
  sieveGPlus ω D L - sieveV ω L

/-- Lower sieve deficit `A⁻(D, L) = V(L) - G⁻(D, L)`. -/
def sieveAMinus (ω : (𝓞 K7) → ℝ) (D : ℝ) (L : List (𝓞 K7)) : ℝ :=
  sieveV ω L - sieveGMinus ω D L

lemma sieveV_eq_prod (ω : (𝓞 K7) → ℝ) (L : List (𝓞 K7)) :
    sieveV ω L = (L.map (fun p => 1 - ω p)).prod := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih => simp [sieveV, ih]

lemma sieveV_append (ω : (𝓞 K7) → ℝ) (L1 L2 : List (𝓞 K7)) :
    sieveV ω (L1 ++ L2) = sieveV ω L1 * sieveV ω L2 := by
  induction L1 with
  | nil => simp [sieveV]
  | cons p L1 ih => simp [sieveV, ih, mul_assoc]

lemma sieveV_pos (ω : (𝓞 K7) → ℝ) (L : List (𝓞 K7))
    (hω : ∀ p ∈ L, ω p < 1) : 0 < sieveV ω L := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih =>
    change 0 < (1 - ω p) * sieveV ω L
    exact mul_pos (by linarith only [hω p (by simp)]) (ih fun q hq => hω q (by simp [hq]))

lemma sieveV_nonneg (ω : (𝓞 K7) → ℝ) (L : List (𝓞 K7))
    (hω1 : ∀ p ∈ L, ω p ≤ 1) : 0 ≤ sieveV ω L := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih =>
    change 0 ≤ (1 - ω p) * sieveV ω L
    exact mul_nonneg (by linarith only [hω1 p (by simp)]) (ih fun q hq => hω1 q (by simp [hq]))

lemma sieveV_le_one (ω : (𝓞 K7) → ℝ) (L : List (𝓞 K7))
    (hω0 : ∀ p ∈ L, 0 ≤ ω p) (hω1 : ∀ p ∈ L, ω p ≤ 1) : sieveV ω L ≤ 1 := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih =>
    change (1 - ω p) * sieveV ω L ≤ 1
    have h1 : 1 - ω p ≤ 1 := by linarith only [hω0 p (by simp)]
    have h0 : 0 ≤ 1 - ω p := by linarith only [hω1 p (by simp)]
    have hL0 := sieveV_nonneg ω L fun q hq => hω1 q (by simp [hq])
    have hL1 := ih (fun q hq => hω0 q (by simp [hq])) (fun q hq => hω1 q (by simp [hq]))
    nlinarith only [h0, h1, hL0, hL1]

lemma sieveUpperLower_eq_mul_G (ω : (𝓞 K7) → ℝ)
    (hω_mul : ∀ d p : (𝓞 K7), IsPrimary d → IsPrimaryPrime p → p ∉ kPrimeFactors d →
      ω (primary (d * p)) = ω d * ω p)
    (D : ℝ) (d0 : (𝓞 K7)) (hd0 : IsPrimary d0)
    (L : List (𝓞 K7)) (hL : ∀ p ∈ L, IsPrimaryPrime p)
    (hnd : L.Nodup) (hdisj : ∀ p ∈ L, p ∉ kPrimeFactors d0) :
    sieveUpperSum ω D d0 L = ω d0 * sieveGPlus ω D L ∧
    sieveLowerSum ω D d0 L = ω d0 * sieveGMinus ω D L := by
  induction L generalizing D d0 with
  | nil => simp [sieveUpperSum, sieveLowerSum, sieveSum, sieveGPlus, sieveGMinus, sieveG]
  | cons p L ih =>
    have hpp := hL p (by simp)
    have hL' : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => hL q (by simp [hq])
    have hp_not_L := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    have hdisj' : ∀ q ∈ L, q ∉ kPrimeFactors d0 := fun q hq => hdisj q (by simp [hq])
    have hd0p : IsPrimary (primary (d0 * p)) :=
      isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1))
    have hdisj_p : ∀ q ∈ L, q ∉ kPrimeFactors (primary (d0 * p)) := by
      intro q hq hmem
      rw [kPrimeFactors_primary, kPrimeFactors_mul (isPrimary_ne_zero hd0) (isPrimary_ne_zero hpp.1),
        kPrimeFactors_prime hpp, Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hdisj' q hq h1
      · subst h2; exact hp_not_L hq
    have ih1 := ih D d0 hd0 hL' hnd' hdisj'
    have ih2 := ih (D / (CMGold.nrm p : ℝ)) (primary (d0 * p)) hd0p hL' hnd' hdisj_p
    have hmul := hω_mul d0 p hd0 hpp (hdisj p (by simp))
    simp only [sieveUpperSum, sieveLowerSum, sieveGPlus, sieveGMinus] at ih1 ih2 ⊢
    constructor
    · simp only [sieveSum, sieveG]
      split_ifs
      · rw [ih1.1, ih2.2, hmul]; ring
      · exact ih1.1
    · simp only [sieveSum, sieveG]
      split_ifs
      · rw [ih1.2, ih2.1, hmul]; ring
      · ring

lemma sieveAPlus_AMinus_nonneg (ω : (𝓞 K7) → ℝ) (D : ℝ) (L : List (𝓞 K7))
    (hω0 : ∀ p ∈ L, 0 ≤ ω p) (hω1 : ∀ p ∈ L, ω p ≤ 1) :
    0 ≤ sieveAPlus ω D L ∧ 0 ≤ sieveAMinus ω D L := by
  induction L generalizing D with
  | nil => simp [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus, sieveG, sieveV]
  | cons p L ih =>
    have hω0' : ∀ q ∈ L, 0 ≤ ω q := fun q hq => hω0 q (by simp [hq])
    have hω1' : ∀ q ∈ L, ω q ≤ 1 := fun q hq => hω1 q (by simp [hq])
    have hp0 := hω0 p (by simp)
    have hp1 := hω1 p (by simp)
    have ih1 := ih D hω0' hω1'
    have ih2 := ih (D / (CMGold.nrm p : ℝ)) hω0' hω1'
    have hVnn := sieveV_nonneg ω L hω1'
    constructor
    · simp only [sieveAPlus, sieveGPlus, sieveG, sieveV]
      split_ifs
      · simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus] at ih1 ih2
        nlinarith only [ih1.1, ih2.2, hp0]
      · simp only [sieveAPlus, sieveGPlus] at ih1
        nlinarith only [ih1.1, hp0, hVnn]
    · simp only [sieveAMinus, sieveGMinus, sieveG, sieveV]
      split_ifs
      · simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus] at ih1 ih2
        nlinarith only [ih1.2, ih2.1, hp0]
      · nlinarith only [hp1, hVnn]

lemma sieveAPlus_cons_of_lt (ω : (𝓞 K7) → ℝ) {D : ℝ} {p : (𝓞 K7)} {L : List (𝓞 K7)}
    (hp : (CMGold.nrm p : ℝ) ^ 3 < D) :
    sieveAPlus ω D (p :: L) = sieveAPlus ω D L + ω p * sieveAMinus ω (D / (CMGold.nrm p : ℝ)) L := by
  simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus, sieveG, sieveV, ite_eq_left hp]; ring

lemma sieveAMinus_cons_of_lt (ω : (𝓞 K7) → ℝ) {D : ℝ} {p : (𝓞 K7)} {L : List (𝓞 K7)}
    (hp : (CMGold.nrm p : ℝ) ^ 2 < D) :
    sieveAMinus ω D (p :: L) = sieveAMinus ω D L + ω p * sieveAPlus ω (D / (CMGold.nrm p : ℝ)) L := by
  simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus, sieveG, sieveV, ite_eq_left hp]; ring

lemma sieveGPlus_eq_filter_cube (ω : (𝓞 K7) → ℝ) (D : ℝ) (L : List (𝓞 K7))
    (hsort : L.Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a)) :
    sieveGPlus ω D L = sieveGPlus ω D (L.filter (fun p => decide ((CMGold.nrm p : ℝ) ^ 3 < D))) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hsort' := (List.pairwise_cons.1 hsort).2
    have hhead := (List.pairwise_cons.1 hsort).1
    by_cases hp : (CMGold.nrm p : ℝ) ^ 3 < D
    · have hall : L.filter (fun q => decide ((CMGold.nrm q : ℝ) ^ 3 < D)) = L := by
        rw [List.filter_eq_self]
        intro q hq
        rw [decide_eq_true_eq]
        have hqp : (CMGold.nrm q : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast hhead q hq
        have hqnn : (0 : ℝ) ≤ (CMGold.nrm q : ℝ) := Nat.cast_nonneg _
        calc (CMGold.nrm q : ℝ) ^ 3 ≤ (CMGold.nrm p : ℝ) ^ 3 := pow_le_pow_left₀ hqnn hqp 3
          _ < D := hp
      simp only [List.filter_cons, decide_eq_true hp, ↓reduceIte, hall]
    · rw [List.filter_cons_of_neg (by simpa [decide_eq_true_eq] using hp)]
      simp only [sieveGPlus, sieveG, ite_eq_right hp]
      exact ih hsort'

lemma sieveAPlus_append_of_lt (ω : (𝓞 K7) → ℝ) (D : ℝ) (L1 L2 : List (𝓞 K7))
    (h3 : ∀ p ∈ L1, (CMGold.nrm p : ℝ) ^ 3 < D) :
    sieveAPlus ω D (L1 ++ L2) = sieveAPlus ω D L2 +
      ∑ k ∈ Finset.range L1.length,
        ω (L1.getD k 1) * sieveAMinus ω (D / (CMGold.nrm (L1.getD k 1) : ℝ)) (L1.drop (k + 1) ++ L2) := by
  induction L1 with
  | nil => simp
  | cons p L1 ih =>
    rw [List.cons_append, sieveAPlus_cons_of_lt ω (h3 p (by simp)),
      ih (fun q hq => h3 q (by simp [hq]))]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    ring

lemma sieveAMinus_append_of_lt (ω : (𝓞 K7) → ℝ) (D : ℝ) (L1 L2 : List (𝓞 K7))
    (h2 : ∀ p ∈ L1, (CMGold.nrm p : ℝ) ^ 2 < D) :
    sieveAMinus ω D (L1 ++ L2) = sieveAMinus ω D L2 +
      ∑ k ∈ Finset.range L1.length,
        ω (L1.getD k 1) * sieveAPlus ω (D / (CMGold.nrm (L1.getD k 1) : ℝ)) (L1.drop (k + 1) ++ L2) := by
  induction L1 with
  | nil => simp
  | cons p L1 ih =>
    rw [List.cons_append, sieveAMinus_cons_of_lt ω (h2 p (by simp)),
      ih (fun q hq => h2 q (by simp [hq]))]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    ring

/-! ### Section 3: Rankin Fundamental-Lemma Bound and Stieltjes Summation -/

/-- Elementary Rankin upper bound on `A⁺(D, L)` and `A⁻(D, L)` for any exponent `α ≥ 0`. -/
lemma sieveAPlus_AMinus_rankin (ω : (𝓞 K7) → ℝ) (z α : ℝ)
    (hz : 1 ≤ z) (hα : 0 ≤ α) (L : List (𝓞 K7))
    (hω0 : ∀ p ∈ L, 0 ≤ ω p) (hω1 : ∀ p ∈ L, ω p ≤ 1)
    (hLp : ∀ p ∈ L, 1 ≤ CMGold.nrm p ∧ (CMGold.nrm p : ℝ) ≤ z) :
    ∀ D : ℝ, 0 < D →
      sieveAPlus ω D L ≤ ((z ^ 2 / D) ^ α) * (L.map (fun p => 1 + ω p * (CMGold.nrm p : ℝ) ^ α)).prod ∧
      sieveAMinus ω D L ≤ ((z ^ 2 / D) ^ α) * (L.map (fun p => 1 + ω p * (CMGold.nrm p : ℝ) ^ α)).prod := by
  induction L with
  | nil =>
    intro D hD
    simp only [sieveAPlus, sieveAMinus, sieveGPlus, sieveGMinus, sieveG, sieveV, sub_self, List.map_nil,
      List.prod_nil, mul_one]
    exact ⟨Real.rpow_nonneg (by positivity) α, Real.rpow_nonneg (by positivity) α⟩
  | cons p L ih =>
    intro D hD
    have hω0' : ∀ q ∈ L, 0 ≤ ω q := fun q hq => hω0 q (by simp [hq])
    have hω1' : ∀ q ∈ L, ω q ≤ 1 := fun q hq => hω1 q (by simp [hq])
    have hLp' : ∀ q ∈ L, 1 ≤ CMGold.nrm q ∧ (CMGold.nrm q : ℝ) ≤ z := fun q hq => hLp q (by simp [hq])
    have hp0 := hω0 p (by simp)
    have hpg := hLp p (by simp)
    have hp_pos : (0 : ℝ) < (CMGold.nrm p : ℝ) := by exact_mod_cast (by omega : 0 < CMGold.nrm p)
    have ih1 := ih hω0' hω1' hLp' D hD
    have ih2 := ih hω0' hω1' hLp' (D / (CMGold.nrm p : ℝ)) (div_pos hD hp_pos)
    set P := (L.map (fun q => 1 + ω q * (CMGold.nrm q : ℝ) ^ α)).prod
    have hP_ge1 : 1 ≤ P := by
      dsimp only [P]
      clear ih ih1 ih2 hω0 hω1 hLp
      induction L with
      | nil => simp
      | cons q L' ih' =>
        simp only [List.map_cons, List.prod_cons]
        have hq0 := hω0' q (by simp)
        have hq_nn : 0 ≤ ω q * (CMGold.nrm q : ℝ) ^ α := mul_nonneg hq0 (Real.rpow_nonneg (Nat.cast_nonneg _) α)
        have h1 : 1 ≤ 1 + ω q * (CMGold.nrm q : ℝ) ^ α := by linarith only [hq_nn]
        have h2 := ih' (fun r hr => hω0' r (by simp [hr])) (fun r hr => hω1' r (by simp [hr]))
          (fun r hr => hLp' r (by simp [hr]))
        nlinarith only [h1, h2]
    have hpow_mul : ((z ^ 2 / (D / (CMGold.nrm p : ℝ))) ^ α) =
        ((z ^ 2 / D) ^ α) * (CMGold.nrm p : ℝ) ^ α := by
      have heq : z ^ 2 / (D / (CMGold.nrm p : ℝ)) = (z ^ 2 / D) * (CMGold.nrm p : ℝ) := by field_simp [hD.ne', hp_pos.ne']
      rw [heq, Real.mul_rpow (by positivity) hp_pos.le]
    have hprod_cons : ((p :: L).map (fun q => 1 + ω q * (CMGold.nrm q : ℝ) ^ α)).prod =
        (1 + ω p * (CMGold.nrm p : ℝ) ^ α) * P := by simp [P]
    rw [hprod_cons]
    constructor
    · by_cases h3 : (CMGold.nrm p : ℝ) ^ 3 < D
      · rw [sieveAPlus_cons_of_lt ω h3]
        have hterm : ω p * sieveAMinus ω (D / (CMGold.nrm p : ℝ)) L ≤
            ω p * (((z ^ 2 / D) ^ α) * (CMGold.nrm p : ℝ) ^ α * P) := by
          rw [← hpow_mul]
          exact mul_le_mul_of_nonneg_left ih2.2 hp0
        have hrew : ((z ^ 2 / D) ^ α) * P + ω p * (((z ^ 2 / D) ^ α) * (CMGold.nrm p : ℝ) ^ α * P) =
            ((z ^ 2 / D) ^ α) * ((1 + ω p * (CMGold.nrm p : ℝ) ^ α) * P) := by ring
        linarith only [ih1.1, hterm, hrew]
      · have hge : D ≤ (CMGold.nrm p : ℝ) ^ 3 := le_of_not_gt h3
        have hge_z : 1 ≤ (z ^ 2 / D) * (CMGold.nrm p : ℝ) := by
          rw [mul_comm, ← mul_div_assoc, one_le_div hD]
          have hsq : (CMGold.nrm p : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hp_pos.le hpg.2 2
          nlinarith only [hge, hsq, hp_pos]
        have hrpow1 : 1 ≤ ((z ^ 2 / D) ^ α) * (CMGold.nrm p : ℝ) ^ α := by
          rw [← Real.mul_rpow (by positivity) hp_pos.le]
          exact Real.one_le_rpow hge_z hα
        have hV1 : sieveV ω L ≤ 1 := sieveV_le_one ω L hω0' hω1'
        have hA_eq : sieveAPlus ω D (p :: L) = sieveAPlus ω D L + ω p * sieveV ω L := by
          simp only [sieveAPlus, sieveGPlus, sieveG, sieveV, ite_eq_right h3]; ring
        have hterm : ω p * sieveV ω L ≤ ω p * (((z ^ 2 / D) ^ α) * (CMGold.nrm p : ℝ) ^ α * P) := by
          refine mul_le_mul_of_nonneg_left ?_ hp0
          nlinarith only [hV1, hrpow1, hP_ge1]
        have hrew : ((z ^ 2 / D) ^ α) * P + ω p * (((z ^ 2 / D) ^ α) * (CMGold.nrm p : ℝ) ^ α * P) =
            ((z ^ 2 / D) ^ α) * ((1 + ω p * (CMGold.nrm p : ℝ) ^ α) * P) := by ring
        linarith only [hA_eq, ih1.1, hterm, hrew]
    · by_cases h2 : (CMGold.nrm p : ℝ) ^ 2 < D
      · rw [sieveAMinus_cons_of_lt ω h2]
        have hterm : ω p * sieveAPlus ω (D / (CMGold.nrm p : ℝ)) L ≤
            ω p * (((z ^ 2 / D) ^ α) * (CMGold.nrm p : ℝ) ^ α * P) := by
          rw [← hpow_mul]
          exact mul_le_mul_of_nonneg_left ih2.1 hp0
        have hrew : ((z ^ 2 / D) ^ α) * P + ω p * (((z ^ 2 / D) ^ α) * (CMGold.nrm p : ℝ) ^ α * P) =
            ((z ^ 2 / D) ^ α) * ((1 + ω p * (CMGold.nrm p : ℝ) ^ α) * P) := by ring
        linarith only [ih1.2, hterm, hrew]
      · have hge : D ≤ (CMGold.nrm p : ℝ) ^ 2 := le_of_not_gt h2
        have hge_z : 1 ≤ z ^ 2 / D := by
          rw [one_le_div hD]
          have hsq : (CMGold.nrm p : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hp_pos.le hpg.2 2
          linarith only [hge, hsq]
        have hrpow1 : 1 ≤ (z ^ 2 / D) ^ α := Real.one_le_rpow hge_z hα
        have hA_eq : sieveAMinus ω D (p :: L) = sieveV ω (p :: L) := by
          simp only [sieveAMinus, sieveGMinus, sieveG, ite_eq_right h2, sub_zero]
        have hV1 : sieveV ω (p :: L) ≤ 1 := sieveV_le_one ω (p :: L) hω0 hω1
        have h1fac : 1 ≤ 1 + ω p * (CMGold.nrm p : ℝ) ^ α := by
          have : 0 ≤ ω p * (CMGold.nrm p : ℝ) ^ α := mul_nonneg hp0 (Real.rpow_nonneg hp_pos.le α)
          linarith only [this]
        have h12 : 1 ≤ (1 + ω p * (CMGold.nrm p : ℝ) ^ α) * P := by nlinarith only [h1fac, hP_ge1]
        nlinarith only [hA_eq, hV1, hrpow1, h12]

/-- Elementary Abel/Stieltjes summation bound for Rosser–Iwaniec prime sums. -/
lemma stieltjes_sieve_sum_bound {m : ℕ} (hm : 0 < m) (V t : ℕ → ℝ) (H : ℝ → ℝ)
    (s ε : ℝ) (hs : 0 < s) (hε : 0 ≤ ε) (hV0 : 0 < V 0)
    (ht0 : s ≤ t 0) (ht_mono : ∀ k, k + 1 < m → t k ≤ t (k + 1))
    (hH_nn : ∀ u, s ≤ u → 0 ≤ H u)
    (hH_anti : AntitoneOn H (Set.Ici s))
    (hH_cont : ContinuousOn H (Set.Ici s))
    (hV_bd : ∀ k, k < m → V (k + 1) ≤ V 0 * ((t k / s) * (1 + ε))) :
    ∑ k ∈ Finset.range m, (V (k + 1) - V k) * H (t k) ≤
      V 0 * (((1 + ε) / s) * (∫ u in s..(t (m - 1)), H u) + ε * H s) := by
  have ht_ge_s : ∀ k, k < m → s ≤ t k := by
    intro k hk
    induction k with
    | zero => exact ht0
    | succ k ih => exact le_trans (ih (by omega)) (ht_mono k hk)
  have habel : ∀ n : ℕ, 0 < n →
      ∑ k ∈ Finset.range n, (V (k + 1) - V k) * H (t k) =
        V n * H (t (n - 1)) - V 0 * H (t 0) +
        ∑ k ∈ Finset.range (n - 1), V (k + 1) * (H (t k) - H (t (k + 1))) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; ring
    | succ n hn ih =>
      rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
      have hn1 : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hn1, Finset.sum_range_succ, ← hn1]
      ring
  have habel_t : ∀ n : ℕ, 0 < n →
      (t (n - 1) * H (t (n - 1)) - s * H (t 0) +
        ∑ k ∈ Finset.range (n - 1), t k * (H (t k) - H (t (k + 1)))) =
        (t 0 - s) * H (t 0) +
        ∑ k ∈ Finset.range (n - 1), (t (k + 1) - t k) * H (t (k + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; ring
    | succ n hn ih =>
      rw [Nat.add_sub_cancel]
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, Finset.sum_range_succ, ← hn1]
      conv_rhs => rw [hn1, Finset.sum_range_succ, ← hn1]
      linarith only [ih]
  have hriem : (t 0 - s) * H (t 0) +
      ∑ k ∈ Finset.range (m - 1), (t (k + 1) - t k) * H (t (k + 1)) ≤
      ∫ u in s..(t (m - 1)), H u := by
    have hstep_int : ∀ a b : ℝ, s ≤ a → a ≤ b → (b - a) * H b ≤ ∫ u in a..b, H u := by
      intro a b hsa hab
      have h1 : (b - a) * H b = ∫ _u in a..b, H b := by rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [h1]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (intervalIntegrable_of_Ici hsa hab hH_cont) fun u hu => ?_
      exact hH_anti (le_trans hsa hu.1) (le_trans hsa hab) hu.2
    have htel : ∀ n : ℕ, 0 < n → n ≤ m →
        (t 0 - s) * H (t 0) + ∑ k ∈ Finset.range (n - 1), (t (k + 1) - t k) * H (t (k + 1)) ≤
          ∫ u in s..(t (n - 1)), H u := by
      intro n hn hnm
      induction n, hn using Nat.le_induction with
      | base =>
        simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
        exact hstep_int s (t 0) le_rfl ht0
      | succ n hn ih =>
        rw [Nat.add_sub_cancel]
        have hn1 : n = (n - 1) + 1 := by omega
        have hmono_n : t (n - 1) ≤ t n := by
          have := ht_mono (n - 1) (by omega); rwa [← hn1] at this
        have hih := ih (by omega)
        have hstep := hstep_int (t (n - 1)) (t n) (ht_ge_s (n - 1) (by omega)) hmono_n
        have hi1 := intervalIntegrable_of_Ici le_rfl (ht_ge_s (n - 1) (by omega)) hH_cont
        have hi2 := intervalIntegrable_of_Ici (ht_ge_s (n - 1) (by omega)) hmono_n hH_cont
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        conv_lhs => rw [hn1, Finset.sum_range_succ, ← hn1]
        linarith only [hih, hstep, hadd]
    exact htel m hm le_rfl
  rw [habel m hm]
  have hterm_last : V m * H (t (m - 1)) ≤ V 0 * ((t (m - 1) / s) * (1 + ε)) * H (t (m - 1)) := by
    have hm1 : (m - 1) + 1 = m := by omega
    have hb := hV_bd (m - 1) (by omega)
    rw [hm1] at hb
    exact mul_le_mul_of_nonneg_right hb (hH_nn _ (ht_ge_s (m - 1) (by omega)))
  have hterm_mid : ∑ k ∈ Finset.range (m - 1), V (k + 1) * (H (t k) - H (t (k + 1))) ≤
      ∑ k ∈ Finset.range (m - 1), V 0 * ((t k / s) * (1 + ε)) * (H (t k) - H (t (k + 1))) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkm : k + 1 < m := by have := Finset.mem_range.1 hk; omega
    have hdiff_nn : 0 ≤ H (t k) - H (t (k + 1)) := by
      have := hH_anti (ht_ge_s k (by omega)) (ht_ge_s (k + 1) hkm) (ht_mono k hkm)
      linarith only [this]
    exact mul_le_mul_of_nonneg_right (hV_bd k (by omega)) hdiff_nn
  have hfactor : V 0 * ((t (m - 1) / s) * (1 + ε)) * H (t (m - 1)) - V 0 * H (t 0) +
      ∑ k ∈ Finset.range (m - 1), V 0 * ((t k / s) * (1 + ε)) * (H (t k) - H (t (k + 1))) =
      V 0 * (((1 + ε) / s) * (t (m - 1) * H (t (m - 1)) - s * H (t 0) +
        ∑ k ∈ Finset.range (m - 1), t k * (H (t k) - H (t (k + 1)))) + ε * H (t 0)) := by
    have hsum_f : ∑ k ∈ Finset.range (m - 1), V 0 * ((t k / s) * (1 + ε)) * (H (t k) - H (t (k + 1))) =
        V 0 * ((1 + ε) / s) * ∑ k ∈ Finset.range (m - 1), t k * (H (t k) - H (t (k + 1))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_f]
    field_simp [hs.ne']; ring
  have hHt0 : H (t 0) ≤ H s := hH_anti Set.self_mem_Ici ht0 ht0
  have hmain : V 0 * (((1 + ε) / s) * ((t 0 - s) * H (t 0) +
      ∑ k ∈ Finset.range (m - 1), (t (k + 1) - t k) * H (t (k + 1))) + ε * H (t 0)) ≤
      V 0 * (((1 + ε) / s) * (∫ u in s..(t (m - 1)), H u) + ε * H s) := by
    refine mul_le_mul_of_nonneg_left ?_ hV0.le
    have h1 := mul_le_mul_of_nonneg_left hriem (by positivity : 0 ≤ (1 + ε) / s)
    have h2 := mul_le_mul_of_nonneg_left hHt0 hε
    linarith only [h1, h2]
  rw [habel_t m hm] at hfactor
  linarith only [hterm_last, hterm_mid, hfactor, hmain]

/-! ### Section 4: Main Rosser–Iwaniec Linear Sieve Induction -/

/-- Upper error-envelope weight `h⁺(s) = (3/s) e⁻³` on `[1, 3]` and `e⁻ˢ` on `[3, ∞)`. -/
def sieveHPlus (s : ℝ) : ℝ :=
  if s ≤ 3 then (3 / s) * Real.exp (-3) else Real.exp (-s)

/-- Lower error-envelope weight `h⁻(s) = e⁻ˢ`. -/
def sieveHMinus (s : ℝ) : ℝ := Real.exp (-s)

lemma sieveHPlus_pos {s : ℝ} (hs : 1 ≤ s) : 0 < sieveHPlus s := by
  unfold sieveHPlus; split_ifs <;> positivity

lemma sieveHMinus_pos (s : ℝ) : 0 < sieveHMinus s := Real.exp_pos (-s)

lemma sieveHPlus_continuousOn : ContinuousOn sieveHPlus (Set.Ici (1 : ℝ)) := by
  have hEq : Set.Ici (1 : ℝ) = Set.Icc (1 : ℝ) 3 ∪ Set.Ici (3 : ℝ) := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro hx; by_cases h : x ≤ 3
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (le_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith only [hx]
  rw [hEq]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
  · refine (((continuousOn_const (c := (3 : ℝ))).div continuousOn_id fun x hx => by
      have : (1 : ℝ) ≤ x := hx.1; simp only [id_eq]; linarith only [this]).mul
      (continuousOn_const (c := Real.exp (-3)))).congr fun x hx => ?_
    unfold sieveHPlus; exact ite_eq_left hx.2
  · refine (Real.continuous_exp.comp continuous_neg).continuousOn.congr fun x hx => ?_
    unfold sieveHPlus
    by_cases h : x ≤ 3
    · have heq : x = 3 := le_antisymm h hx
      rw [ite_eq_left h, heq]; norm_num
    · rw [ite_eq_right h]; rfl

lemma sieveHPlus_antitone : AntitoneOn sieveHPlus (Set.Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  unfold sieveHPlus
  by_cases hy3 : y ≤ 3
  · rw [ite_eq_left (le_trans hxy hy3), ite_eq_left hy3]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by linarith only [show (1 : ℝ) ≤ x from hx]) hxy)
      (Real.exp_pos _).le
  · have h3y : 3 ≤ y := le_of_not_ge hy3
    rw [ite_eq_right hy3]
    by_cases hx3 : x ≤ 3
    · rw [ite_eq_left hx3]
      have h1 : Real.exp (-y) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith only [h3y])
      have h2 : 1 ≤ 3 / x := (one_le_div (by linarith only [show (1 : ℝ) ≤ x from hx])).2 hx3
      nlinarith only [h1, h2, Real.exp_pos (-3 : ℝ)]
    · rw [ite_eq_right hx3]; exact Real.exp_le_exp.2 (by linarith only [hxy])

lemma sieveHMinus_continuousOn : ContinuousOn sieveHMinus (Set.Ici (1 : ℝ)) :=
  (Real.continuous_exp.comp continuous_neg).continuousOn

lemma sieveHMinus_antitone : AntitoneOn sieveHMinus (Set.Ici (1 : ℝ)) := fun _ _ _ _ hxy =>
  Real.exp_le_exp.2 (by linarith only [hxy])

/-- Numerical contraction helper 1: `(3/2)^(1/10) ≤ 1045/1000`. -/
lemma rpow_three_halves_le : (3 / 2 : ℝ) ^ (1 / 10 : ℝ) ≤ 1045 / 1000 := by
  have h10 : (3 / 2 : ℝ) ≤ (1045 / 1000 : ℝ) ^ (10 : ℕ) := by norm_num
  have hr := Real.rpow_le_rpow (by norm_num) h10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr
  norm_num at hr
  linarith only [hr]

/-- Numerical contraction helper 2: `2^(1/10) ≤ 108/100`. -/
lemma rpow_two_le : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 108 / 100 := by
  have h10 : (2 : ℝ) ≤ (108 / 100 : ℝ) ^ (10 : ℕ) := by norm_num
  have hr := Real.rpow_le_rpow (by norm_num) h10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr
  norm_num at hr
  linarith only [hr]

/-- Numerical contraction helper 3: `3 * log (3/2) ≤ 5/4`. -/
private lemma three_mul_log_three_halves_le : 3 * Real.log (3 / 2 : ℝ) ≤ 5 / 4 := by
  have hexp : (3 / 2 : ℝ) ≤ Real.exp (5 / 12 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (5 / 12 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith only [h]
  have hlog := Real.log_le_log (by norm_num) hexp
  rw [Real.log_exp] at hlog
  linarith only [hlog]

/-- Numerical contraction helper 4: `log 3 ≤ 11/10`. -/
private lemma log_three_le : Real.log (3 : ℝ) ≤ 11 / 10 := by
  have hexp : (3 : ℝ) ≤ Real.exp (11 / 10 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith only [h]
  have hlog := Real.log_le_log (by norm_num) hexp
  rwa [Real.log_exp] at hlog

/-- Key contraction integral for `sieveHMinus`: for `s ≥ 3` and `s ≤ M`,
`(1/s) * ∫_s^M h⁻(t - 1) dt ≤ (e / 3) * h⁺(s)`. -/
lemma integral_sieveHMinus_le {s M : ℝ} (hs : 3 ≤ s) (_hM : s ≤ M) :
    (1 / s) * (∫ t in s..M, sieveHMinus (t - 1)) ≤ (Real.exp 1 / 3) * sieveHPlus s := by
  have hint : (∫ t in s..M, sieveHMinus (t - 1)) = Real.exp (1 - s) - Real.exp (1 - M) := by
    have hderiv : ∀ t ∈ Set.uIcc s M, HasDerivAt (fun x => -Real.exp (1 - x)) (sieveHMinus (t - 1)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -Real.exp (1 - x)) (-(Real.exp (1 - t) * (0 - 1))) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).exp.neg
      convert h1 using 1
      unfold sieveHMinus; ring_nf
    have hcont : ContinuousOn (fun t => sieveHMinus (t - 1)) (Set.uIcc s M) :=
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const))).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    ring
  rw [hint]
  have hle : Real.exp (1 - s) - Real.exp (1 - M) ≤ Real.exp 1 * Real.exp (-s) := by
    have hpos : 0 < Real.exp (1 - M) := Real.exp_pos _
    have hadd : Real.exp (1 - s) = Real.exp 1 * Real.exp (-s) := by rw [← Real.exp_add]; ring_nf
    linarith only [hpos, hadd]
  have hsH : sieveHPlus s = Real.exp (-s) := by
    unfold sieveHPlus
    by_cases h : s ≤ 3
    · have heq : s = 3 := le_antisymm h hs
      rw [ite_eq_left h, heq]; norm_num
    · rw [ite_eq_right h]
  rw [hsH]
  calc (1 / s) * (Real.exp (1 - s) - Real.exp (1 - M))
      ≤ (1 / s) * (Real.exp 1 * Real.exp (-s)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ (1 / 3) * (Real.exp 1 * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hs) (by positivity)
    _ = (Real.exp 1 / 3) * Real.exp (-s) := by ring

/-- Key contraction integral for `sieveHPlus`: for `s ≥ 2` and `s ≤ M`,
`(1/s) * ∫_s^M h⁺(t - 1) dt ≤ (81 / 100) * h⁻(s)`. -/
lemma integral_sieveHPlus_le {s M : ℝ} (hs : 2 ≤ s) (hM : s ≤ M) :
    (1 / s) * (∫ t in s..M, sieveHPlus (t - 1)) ≤ (81 / 100 : ℝ) * sieveHMinus s := by
  have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hint_exp : ∀ a b : ℝ, a ≤ b → ∫ t in a..b, Real.exp (-(t - 1)) ≤ Real.exp (1 - a) := by
    intro a b _
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => -Real.exp (1 - x)) (Real.exp (-(t - 1))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -Real.exp (1 - x)) (-(Real.exp (1 - t) * (0 - 1))) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).exp.neg
      convert h1 using 1; ring_nf
    have hcont : ContinuousOn (fun t => Real.exp (-(t - 1))) (Set.uIcc a b) :=
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const))).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    linarith only [Real.exp_pos (1 - b)]
  by_cases hs4 : 4 ≤ s
  · have hcongr : (∫ t in s..M, sieveHPlus (t - 1)) = ∫ t in s..M, Real.exp (-(t - 1)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hM] at ht
      unfold sieveHPlus
      by_cases h3 : t - 1 ≤ 3
      · have heq : t - 1 = 3 := le_antisymm h3 (by linarith only [ht.1, hs4])
        rw [ite_eq_left h3, heq]; norm_num
      · rw [ite_eq_right h3]
    rw [hcongr]
    have h1 := hint_exp s M hM
    have hadd : Real.exp (1 - s) = Real.exp 1 * Real.exp (-s) := by rw [← Real.exp_add]; ring_nf
    unfold sieveHMinus
    calc (1 / s) * (∫ t in s..M, Real.exp (-(t - 1)))
        ≤ (1 / s) * (Real.exp 1 * Real.exp (-s)) := mul_le_mul_of_nonneg_left (hadd ▸ h1) (by positivity)
      _ ≤ (1 / 4) * (Real.exp 1 * Real.exp (-s)) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hs4) (by positivity)
      _ ≤ (81 / 100 : ℝ) * Real.exp (-s) := by nlinarith only [he_lt, Real.exp_pos (-s)]
  · have hs_le4 : s ≤ 4 := le_of_not_ge hs4
    -- First bound ∫_s^M h⁺(t - 1) dt ≤ e⁻³ * (3 * log(3/(s-1)) + 1)
    have hint_bd : ∫ t in s..M, sieveHPlus (t - 1) ≤
        Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1) := by
      have hcontH : ContinuousOn (fun t => sieveHPlus (t - 1)) (Set.Ici (2 : ℝ)) :=
        sieveHPlus_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun t ht =>
          show 1 ≤ t - 1 by linarith only [show (2 : ℝ) ≤ t from ht]
      have hpart1 : ∀ b : ℝ, s ≤ b → b ≤ 4 →
          ∫ t in s..b, sieveHPlus (t - 1) ≤ Real.exp (-3) * (3 * Real.log (3 / (s - 1))) := by
        intro b hsb hb4
        have hcongr : (∫ t in s..b, sieveHPlus (t - 1)) = ∫ t in s..b, (3 * Real.exp (-3)) * (t - 1)⁻¹ := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hsb] at ht
          unfold sieveHPlus
          rw [ite_eq_left (by linarith only [ht.2, hb4])]; ring
        rw [hcongr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ => u⁻¹) (1 : ℝ),
          integral_inv_of_pos (by linarith only [hs]) (by linarith only [hs, hsb])]
        have hlog_le : Real.log ((b - 1) / (s - 1)) ≤ Real.log (3 / (s - 1)) :=
          Real.log_le_log (div_pos (by linarith only [hs, hsb]) (by linarith only [hs]))
            (div_le_div_of_nonneg_right (by linarith only [hb4]) (by linarith only [hs]))
        have hrew : 3 * Real.exp (-3) * Real.log ((b - 1) / (s - 1)) =
            Real.exp (-3) * (3 * Real.log ((b - 1) / (s - 1))) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (by linarith only [hlog_le]) (Real.exp_pos _).le
      by_cases hM4 : M ≤ 4
      · have h1 := hpart1 M hM hM4
        linarith only [h1, Real.exp_pos (-3 : ℝ)]
      · have h4M : 4 ≤ M := le_of_not_ge hM4
        have hi1 := intervalIntegrable_of_Ici hs hs_le4 hcontH
        have hi2 := intervalIntegrable_of_Ici (le_trans hs hs_le4) h4M hcontH
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have h1 := hpart1 4 hs_le4 le_rfl
        have h2 : ∫ t in (4 : ℝ)..M, sieveHPlus (t - 1) ≤ Real.exp (-3) := by
          have hcongr : (∫ t in (4 : ℝ)..M, sieveHPlus (t - 1)) = ∫ t in (4 : ℝ)..M, Real.exp (-(t - 1)) := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le h4M] at ht
            unfold sieveHPlus
            by_cases h3 : t - 1 ≤ 3
            · have heq : t - 1 = 3 := le_antisymm h3 (by linarith only [ht.1])
              rw [ite_eq_left h3, heq]; norm_num
            · rw [ite_eq_right h3]
          rw [hcongr]
          have h4 := hint_exp 4 M h4M
          exact h4.trans (le_of_eq (by norm_num))
        linarith only [h1, h2]
    -- Show g(x) := e^{x - 3} * (3 * log(3/(x - 1)) + 1) / x is antitone on [2, 4], hence ≤ g(2) ≤ 81/100
    let g : ℝ → ℝ := fun x => Real.exp (x - 3) * (3 * Real.log (3 / (x - 1)) + 1) / x
    have hg_anti : AntitoneOn g (Set.Icc (2 : ℝ) 4) := by
      have hderiv : ∀ x ∈ Set.Icc (2 : ℝ) 4,
          HasDerivAt g
            (Real.exp (x - 3) * ((x - 1) * (3 * Real.log (3 / (x - 1)) + 1) - 3 * x / (x - 1)) / x ^ 2) x := by
        intro x hx
        have hx1 : 0 < x - 1 := by linarith only [hx.1]
        have hx0 : x ≠ 0 := by linarith only [hx.1]
        have hlog_d : HasDerivAt (fun t => 3 * Real.log (3 / (t - 1)) + 1) (-3 / (x - 1)) x := by
          have hdiv_d : HasDerivAt (fun t : ℝ => (3 : ℝ) / (t - 1)) (-3 / (x - 1) ^ 2) x := by
            have hd : HasDerivAt (fun t : ℝ => (3 : ℝ) / (t - 1))
                ((0 * (x - 1) - 3 * (1 - 0)) / (x - 1) ^ 2) x :=
              (hasDerivAt_const x (3 : ℝ)).div ((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))) hx1.ne'
            convert hd using 1; ring
          have hl : HasDerivAt (fun t : ℝ => 3 * Real.log (3 / (t - 1)) + 1)
              (3 * ((-3 / (x - 1) ^ 2) / (3 / (x - 1))) + 0) x :=
            ((hdiv_d.log (div_pos (by norm_num) hx1).ne').const_mul 3).add (hasDerivAt_const x (1 : ℝ))
          convert hl using 1; field_simp [hx1.ne']; ring
        have hexp_d : HasDerivAt (fun t => Real.exp (t - 3)) (Real.exp (x - 3)) x := by
          have h := ((hasDerivAt_id x).sub (hasDerivAt_const x (3 : ℝ))).exp
          simpa using h
        have hq : HasDerivAt g
            (((Real.exp (x - 3) * (3 * Real.log (3 / (x - 1)) + 1) +
                Real.exp (x - 3) * (-3 / (x - 1))) * x -
              Real.exp (x - 3) * (3 * Real.log (3 / (x - 1)) + 1) * 1) / x ^ 2) x :=
          (hexp_d.mul hlog_d).div (hasDerivAt_id x) hx0
        convert hq using 1
        field_simp [hx1.ne', hx0]; ring
      refine antitoneOn_of_deriv_nonpos (convex_Icc 2 4)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      have hx' : x ∈ Set.Icc (2 : ℝ) 4 := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx1 : 0 < x - 1 := by linarith only [hx'.1]
      set u : ℝ := 3 / (x - 1)
      have hu_pos : 0 < u := div_pos (by norm_num) hx1
      have hlog_tan : Real.log u ≤ (2 / 3) * u - 1 + Real.log (3 / 2) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos (by norm_num : (0 : ℝ) < 3 / 2))
        rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
        linarith only [h1]
      have h3log := three_mul_log_three_halves_le
      have hquad : 3 * Real.log u + 1 ≤ u + u ^ 2 / 3 := by
        have hsq : 0 ≤ (u - 3 / 2) ^ 2 := sq_nonneg _
        nlinarith only [hlog_tan, h3log, hsq]
      have hkey : (x - 1) * (3 * Real.log (3 / (x - 1)) + 1) - 3 * x / (x - 1) ≤ 0 := by
        have hrhs : (x - 1) * (u + u ^ 2 / 3) = 3 * x / (x - 1) := by
          dsimp only [u]; field_simp [hx1.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left hquad hx1.le
        linarith only [hmul, hrhs]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hkey) (sq_nonneg x)
    have hgs_le : g s ≤ 81 / 100 := by
      have h1 := hg_anti ⟨le_rfl, by norm_num⟩ ⟨hs, hs_le4⟩ hs
      have hg2 : g 2 ≤ 81 / 100 := by
        dsimp only [g]
        have h21 : (2 : ℝ) - 1 = 1 := by norm_num
        have h23 : (2 : ℝ) - 3 = -1 := by norm_num
        rw [h21, div_one, h23, Real.exp_neg]
        have hlog3 := log_three_le
        have hnum : 3 * Real.log 3 + 1 ≤ 43 / 10 := by linarith only [hlog3]
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos 1)]
        nlinarith only [hnum, he_gt]
      exact h1.trans hg2
    unfold sieveHMinus
    have hrew : (1 / s) * (Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1)) = g s * Real.exp (-s) := by
      dsimp only [g]
      have hexp : Real.exp (s - 3) * Real.exp (-s) = Real.exp (-3) := by rw [← Real.exp_add]; ring_nf
      calc (1 / s) * (Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1))
          = (1 / s) * ((Real.exp (s - 3) * Real.exp (-s)) * (3 * Real.log (3 / (s - 1)) + 1)) := by rw [hexp]
        _ = Real.exp (s - 3) * (3 * Real.log (3 / (s - 1)) + 1) / s * Real.exp (-s) := by ring
    calc (1 / s) * (∫ t in s..M, sieveHPlus (t - 1))
        ≤ (1 / s) * (Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = g s * Real.exp (-s) := hrew
      _ ≤ (81 / 100 : ℝ) * Real.exp (-s) := mul_le_mul_of_nonneg_right hgs_le (Real.exp_pos _).le

/-- Sublist product monotonicity for factors `≥ 1`. -/
lemma list_prod_le_of_sublist {α : Type*} {f : α → ℝ} {l₁ l₂ : List α}
    (hsub : l₁.Sublist l₂) (hf : ∀ x ∈ l₂, 1 ≤ f x) :
    (l₁.map f).prod ≤ (l₂.map f).prod := by
  induction hsub with
  | slnil => simp
  | cons a hsub' ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := hf a (by simp)
    have hnn : 0 ≤ (List.map f _).prod := List.prod_nonneg fun y hy => by
      rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
      linarith only [hf x (List.mem_cons_of_mem a (hsub'.subset hx))]
    have hih := ih fun x hx => hf x (by simp [hx])
    nlinarith only [ha, hnn, hih]
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := hf a (by simp)
    exact mul_le_mul_of_nonneg_left (ih fun x hx => hf x (by simp [hx])) (by linarith only [ha])

/-- Splitting a descending list at threshold `z₁`: `L = (L.filter (z₁ ≤ ·)) ++ (L.filter (· < z₁))`. -/
lemma list_eq_filter_append_of_pairwise (L : List (𝓞 K7)) (z₁ : ℝ)
    (hsort : L.Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a)) :
    L = L.filter (fun p => decide (z₁ ≤ (CMGold.nrm p : ℝ))) ++
        L.filter (fun p => decide ((CMGold.nrm p : ℝ) < z₁)) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hhead := (List.pairwise_cons.1 hsort).1
    have htail := (List.pairwise_cons.1 hsort).2
    by_cases hp : z₁ ≤ (CMGold.nrm p : ℝ)
    · have hp_neg : ¬ (CMGold.nrm p : ℝ) < z₁ := not_lt_of_ge hp
      simp only [List.filter_cons, decide_eq_true hp, decide_eq_false hp_neg, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      congr 1; exact ih htail
    · have hp_lt : (CMGold.nrm p : ℝ) < z₁ := lt_of_not_ge hp
      have hall_hi : L.filter (fun q => decide (z₁ ≤ (CMGold.nrm q : ℝ))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        rw [decide_eq_true_eq]
        have hqp : (CMGold.nrm q : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast hhead q hq
        linarith only [hqp, hp_lt]
      have hall_lo : L.filter (fun q => decide ((CMGold.nrm q : ℝ) < z₁)) = L := by
        rw [List.filter_eq_self]
        intro q hq
        rw [decide_eq_true_eq]
        have hqp : (CMGold.nrm q : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast hhead q hq
        linarith only [hqp, hp_lt]
      simp only [List.filter_cons, decide_eq_false hp, decide_eq_true hp_lt, ↓reduceIte,
        Bool.false_eq_true, hall_hi, hall_lo, List.nil_append]

/-- Rankin ratio helper: `(1 + 8 x) / (1 - x) ≤ (1 - x)⁻¹ ^ 9` for `0 ≤ x < 1`. -/
private lemma one_add_eight_div_le {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 + 8 * x) / (1 - x) ≤ (1 - x)⁻¹ ^ 9 := by
  have h1mx : 0 < 1 - x := by linarith only [hx1]
  have h1 : 1 + 8 * x ≤ Real.exp (8 * x) := by linarith only [Real.add_one_le_exp (8 * x)]
  have h2 : (1 - x) ^ 8 ≤ Real.exp (-8 * x) := by
    have ha : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
    calc (1 - x) ^ 8 ≤ (Real.exp (-x)) ^ 8 := pow_le_pow_left₀ h1mx.le ha 8
      _ = Real.exp (-8 * x) := by rw [← Real.exp_nat_mul]; ring_nf
  have hprod : (1 + 8 * x) * (1 - x) ^ 8 ≤ 1 := by
    calc (1 + 8 * x) * (1 - x) ^ 8 ≤ Real.exp (8 * x) * Real.exp (-8 * x) :=
          mul_le_mul h1 h2 (pow_nonneg h1mx.le 8) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [inv_pow, ← one_div, div_le_div_iff₀ h1mx (pow_pos h1mx 9)]
  have h9 : (1 - x) ^ 9 = (1 - x) * (1 - x) ^ 8 := by ring
  nlinarith only [hprod, h9, h1mx]

/-- List product of `(1 + 8 * ω p)` divided by `sieveV ω L` is at most `(∏ (1 - ω p)⁻¹)^9`. -/
private lemma rankin_prod_div_sieveV_le (ω : (𝓞 K7) → ℝ) (L : List (𝓞 K7))
    (hω0 : ∀ p ∈ L, 0 ≤ ω p) (hω1 : ∀ p ∈ L, ω p < 1) :
    (L.map (fun p => 1 + 8 * ω p)).prod / sieveV ω L ≤
      ((L.map (fun p => (1 - ω p)⁻¹)).prod) ^ 9 := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih =>
    have hp0 := hω0 p (by simp)
    have hp1 := hω1 p (by simp)
    have hih := ih (fun q hq => hω0 q (by simp [hq])) (fun q hq => hω1 q (by simp [hq]))
    have hV_pos : 0 < sieveV ω L := sieveV_pos ω L fun q hq => hω1 q (by simp [hq])
    have hstep := one_add_eight_div_le hp0 hp1
    simp only [List.map_cons, List.prod_cons, sieveV]
    rw [mul_div_mul_comm, mul_pow]
    exact mul_le_mul hstep hih (div_nonneg (List.prod_nonneg fun y hy => by
      rcases List.mem_map.1 hy with ⟨q, hq, rfl⟩; linarith only [hω0 q (by simp [hq])]) hV_pos.le)
      (pow_nonneg (inv_nonneg.2 (by linarith only [hp1])) 9)

/-- List product of `(1 + ω p)` divided by `sieveV ω L` is at most `(∏ (1 - ω p)⁻¹)^2`. -/
lemma rankin_prod_zero_div_sieveV_le (ω : (𝓞 K7) → ℝ) (L : List (𝓞 K7))
    (hω0 : ∀ p ∈ L, 0 ≤ ω p) (hω1 : ∀ p ∈ L, ω p < 1) :
    (L.map (fun p => 1 + ω p)).prod / sieveV ω L ≤
      ((L.map (fun p => (1 - ω p)⁻¹)).prod) ^ 2 := by
  induction L with
  | nil => simp [sieveV]
  | cons p L ih =>
    have hp0 := hω0 p (by simp)
    have hp1 := hω1 p (by simp)
    have h1mx : 0 < 1 - ω p := by linarith only [hp1]
    have hih := ih (fun q hq => hω0 q (by simp [hq])) (fun q hq => hω1 q (by simp [hq]))
    have hV_pos : 0 < sieveV ω L := sieveV_pos ω L fun q hq => hω1 q (by simp [hq])
    have hstep : (1 + ω p) / (1 - ω p) ≤ (1 - ω p)⁻¹ ^ 2 := by
      rw [inv_pow, ← one_div, div_le_div_iff₀ h1mx (sq_pos_of_pos h1mx)]
      nlinarith only [sq_nonneg (ω p), h1mx]
    simp only [List.map_cons, List.prod_cons, sieveV]
    rw [mul_div_mul_comm, mul_pow]
    exact mul_le_mul hstep hih (div_nonneg (List.prod_nonneg fun y hy => by
      rcases List.mem_map.1 hy with ⟨q, hq, rfl⟩; linarith only [hω0 q (by simp [hq])]) hV_pos.le)
      (sq_nonneg _)

/-- Common Stieltjes prime-sum step on `L_hi ++ L_tail` with `z₁ ≤ CMGold.nrm p ≤ z'` for `p ∈ L_hi`. -/
lemma sieve_stieltjes_step (ω : (𝓞 K7) → ℝ) (L_hi L_tail : List (𝓞 K7))
    (L_M D z₁ z' : ℝ) (hLM : 0 ≤ L_M) (hz₁ : 2 ≤ z₁) (hz₁z' : z₁ ≤ z') (hz'D : z' ≤ D)
    (hω0 : ∀ p ∈ L_hi ++ L_tail, 0 ≤ ω p) (hω1 : ∀ p ∈ L_hi ++ L_tail, ω p < 1)
    (hsort_hi : L_hi.Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a))
    (hhi_bd : ∀ p ∈ L_hi, z₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z')
    (hMert_hi : ∀ w₁ : ℝ, z₁ ≤ w₁ → w₁ ≤ z' →
      ((L_hi.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z'))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z' / Real.log w₁) * (1 + L_M / Real.log w₁))
    (H : ℝ → ℝ)
    (hH_nn : ∀ t, Real.log D / Real.log z' ≤ t → 0 ≤ H t)
    (hH_anti : AntitoneOn H (Set.Ici (Real.log D / Real.log z')))
    (hH_cont : ContinuousOn H (Set.Ici (Real.log D / Real.log z')))
    (B_int : ℝ)
    (hB_int : ∀ M : ℝ, Real.log D / Real.log z' ≤ M →
      (1 / (Real.log D / Real.log z')) * (∫ t in (Real.log D / Real.log z')..M, H t) ≤ B_int) :
    ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) *
          H (Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ)) ≤
      sieveV ω (L_hi ++ L_tail) *
        ((1 + L_M / Real.log z₁) * B_int + (L_M / Real.log z₁) * H (Real.log D / Real.log z')) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogz₁ : 0 < Real.log z₁ := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz₁)
  have hlogz' : 0 < Real.log z' := lt_of_lt_of_le hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hz₁z')
  have hlogD : 0 < Real.log D := lt_of_lt_of_le hlogz' (Real.log_le_log (by linarith only [hz₁, hz₁z']) hz'D)
  set s' : ℝ := Real.log D / Real.log z'
  have hs'_pos : 0 < s' := div_pos hlogD hlogz'
  have hV_pos : 0 < sieveV ω (L_hi ++ L_tail) := sieveV_pos ω (L_hi ++ L_tail) hω1
  by_cases hm0 : L_hi.length = 0
  · rw [hm0, Finset.range_zero, Finset.sum_empty]
    have hB_nn : 0 ≤ B_int := by
      have := hB_int s' le_rfl; rw [intervalIntegral.integral_same, mul_zero] at this; exact this
    have hε_nn : 0 ≤ L_M / Real.log z₁ := div_nonneg hLM hlogz₁.le
    exact mul_nonneg hV_pos.le (by
      have h1 : 0 ≤ (1 + L_M / Real.log z₁) * B_int := mul_nonneg (by linarith only [hε_nn]) hB_nn
      have h2 : 0 ≤ (L_M / Real.log z₁) * H s' := mul_nonneg hε_nn (hH_nn s' le_rfl)
      linarith only [h1, h2])
  have hm : 0 < L_hi.length := Nat.pos_of_ne_zero hm0
  let V : ℕ → ℝ := fun k => sieveV ω (L_hi.drop k ++ L_tail)
  let t : ℕ → ℝ := fun k => Real.log D / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ)
  have hgetD_mem : ∀ k, k < L_hi.length → L_hi.getD k 1 ∈ L_hi := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have hdrop_cons : ∀ k, k < L_hi.length → L_hi.drop k = L_hi.getD k 1 :: L_hi.drop (k + 1) := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk, ← List.cons_getElem_drop_succ (h := hk)]
  have hsum_eq : ∑ k ∈ Finset.range L_hi.length,
        ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) * H (t k) =
      ∑ k ∈ Finset.range L_hi.length, (V (k + 1) - V k) * H (t k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    dsimp only [V]
    rw [hdrop_cons k hk', List.cons_append]
    change ω (L_hi.getD k 1) * sieveV ω (L_hi.drop (k + 1) ++ L_tail) * H (t k) =
      (sieveV ω (L_hi.drop (k + 1) ++ L_tail) - (1 - ω (L_hi.getD k 1)) * sieveV ω (L_hi.drop (k + 1) ++ L_tail)) * H (t k)
    ring
  rw [hsum_eq]
  have hV0_eq : V 0 = sieveV ω (L_hi ++ L_tail) := by simp [V]
  have ht0 : s' ≤ t 0 := by
    have hbd := hhi_bd (L_hi.getD 0 1) (hgetD_mem 0 hm)
    have hlogp : 0 < Real.log (CMGold.nrm (L_hi.getD 0 1) : ℝ) :=
      lt_of_lt_of_le hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hbd.1)
    exact div_le_div_of_nonneg_left hlogD.le hlogp (Real.log_le_log (by linarith only [hz₁, hbd.1]) hbd.2)
  have ht_mono : ∀ k, k + 1 < L_hi.length → t k ≤ t (k + 1) := by
    intro k hk
    have hbd1 := hhi_bd (L_hi.getD (k + 1) 1) (hgetD_mem (k + 1) hk)
    have hge : CMGold.nrm (L_hi.getD (k + 1) 1) ≤ CMGold.nrm (L_hi.getD k 1) := by
      rw [List.getD_eq_getElem L_hi 1 hk, List.getD_eq_getElem L_hi 1 (by omega)]
      exact (List.pairwise_iff_getElem.1 hsort_hi) k (k + 1) (by omega) hk (by omega)
    have hlog1 : 0 < Real.log (CMGold.nrm (L_hi.getD (k + 1) 1) : ℝ) :=
      lt_of_lt_of_le hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hbd1.1)
    exact div_le_div_of_nonneg_left hlogD.le hlog1
      (Real.log_le_log (by linarith only [hz₁, hbd1.1]) (by exact_mod_cast hge))
  have hV_bd : ∀ k, k < L_hi.length → V (k + 1) ≤ V 0 * ((t k / s') * (1 + L_M / Real.log z₁)) := by
    intro k hk
    have htake : L_hi = L_hi.take (k + 1) ++ L_hi.drop (k + 1) := (List.take_append_drop (k + 1) L_hi).symm
    have hVsplit : V 0 = sieveV ω (L_hi.take (k + 1)) * V (k + 1) := by
      dsimp only [V]; rw [List.drop_zero]; conv_lhs => rw [htake, List.append_assoc, sieveV_append]
    have htake_sub : (L_hi.take (k + 1)).Sublist L_hi := List.take_sublist _ _
    have hVtake_pos : 0 < sieveV ω (L_hi.take (k + 1)) :=
      sieveV_pos ω _ fun p hp => hω1 p (List.mem_append_left _ (htake_sub.subset hp))
    have hinv_eq : (sieveV ω (L_hi.take (k + 1)))⁻¹ =
        ((L_hi.take (k + 1)).map (fun p => (1 - ω p)⁻¹)).prod := by
      rw [sieveV_eq_prod]
      generalize L_hi.take (k + 1) = Ltmp
      induction Ltmp with
      | nil => simp
      | cons p l ihl => rw [List.map_cons, List.prod_cons, mul_inv, ihl, List.map_cons, List.prod_cons, mul_comm]
    have hbd_k := hhi_bd (L_hi.getD k 1) (hgetD_mem k hk)
    have hlog_pk : 0 < Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) :=
      lt_of_lt_of_le hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hbd_k.1)
    have htake_filt : (L_hi.take (k + 1)).Sublist
        (L_hi.filter (fun p => decide ((CMGold.nrm (L_hi.getD k 1) : ℝ) ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z'))) := by
      have hsub_all := htake_sub.filter (fun p => decide ((CMGold.nrm (L_hi.getD k 1) : ℝ) ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z'))
      have heq_self : (L_hi.take (k + 1)).filter
          (fun p => decide ((CMGold.nrm (L_hi.getD k 1) : ℝ) ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z')) = L_hi.take (k + 1) := by
        rw [List.filter_eq_self]
        intro p hp
        rw [decide_eq_true_eq]
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        have hj_lt : j < k + 1 := by simp only [List.length_take] at hj; omega
        have hj_hi : j < L_hi.length := by omega
        have hget : (L_hi.take (k + 1))[j]'hj = L_hi[j]'hj_hi := List.getElem_take
        rw [hget]
        refine ⟨?_, (hhi_bd L_hi[j] (List.getElem_mem hj_hi)).2⟩
        rw [List.getD_eq_getElem _ _ hk]
        by_cases hjk : j = k
        · subst hjk; exact le_rfl
        · exact_mod_cast (List.pairwise_iff_getElem.1 hsort_hi) j k hj_hi hk (by omega)
      rwa [heq_self] at hsub_all
    have hge1 : ∀ p ∈ L_hi.filter (fun p => decide ((CMGold.nrm (L_hi.getD k 1) : ℝ) ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z')),
        1 ≤ (1 - ω p)⁻¹ := fun p hp => by
      have hpL := List.mem_append_left L_tail (List.mem_filter.1 hp).1
      exact (one_le_inv₀ (by linarith only [hω1 p hpL])).2 (by linarith only [hω0 p hpL])
    have hm1 := (list_prod_le_of_sublist htake_filt hge1).trans (hMert_hi (CMGold.nrm (L_hi.getD k 1) : ℝ) hbd_k.1 hbd_k.2)
    have htk_s : Real.log z' / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) = t k / s' := by
      dsimp only [t, s']; field_simp [hlogD.ne', hlogz'.ne', hlog_pk.ne']
    have hLM_le : L_M / Real.log (CMGold.nrm (L_hi.getD k 1) : ℝ) ≤ L_M / Real.log z₁ :=
      div_le_div_of_nonneg_left hLM hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hbd_k.1)
    have hinv_bd : (sieveV ω (L_hi.take (k + 1)))⁻¹ ≤ (t k / s') * (1 + L_M / Real.log z₁) := by
      rw [hinv_eq]
      refine hm1.trans ?_
      rw [htk_s]
      exact mul_le_mul_of_nonneg_left (by linarith only [hLM_le]) (by positivity)
    have hV_eq : V (k + 1) = V 0 * (sieveV ω (L_hi.take (k + 1)))⁻¹ := by
      rw [hVsplit, mul_comm (sieveV ω _), mul_assoc, mul_inv_cancel₀ hVtake_pos.ne', mul_one]
    rw [hV_eq]
    exact mul_le_mul_of_nonneg_left hinv_bd (hV0_eq ▸ hV_pos.le)
  have hst := stieltjes_sieve_sum_bound hm V t H s' (L_M / Real.log z₁) hs'_pos (div_nonneg hLM hlogz₁.le)
    (hV0_eq ▸ hV_pos) ht0 ht_mono hH_nn hH_anti hH_cont hV_bd
  rw [hV0_eq] at hst
  refine hst.trans (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
  have ht_last_ge : s' ≤ t (L_hi.length - 1) := by
    have hbd := hhi_bd (L_hi.getD (L_hi.length - 1) 1) (hgetD_mem (L_hi.length - 1) (by omega))
    have hlogp : 0 < Real.log (CMGold.nrm (L_hi.getD (L_hi.length - 1) 1) : ℝ) :=
      lt_of_lt_of_le hlogz₁ (Real.log_le_log (by linarith only [hz₁]) hbd.1)
    exact div_le_div_of_nonneg_left hlogD.le hlogp (Real.log_le_log (by linarith only [hz₁, hbd.1]) hbd.2)
  have hint_bd := hB_int (t (L_hi.length - 1)) ht_last_ge
  have hrew : ((1 + L_M / Real.log z₁) / s') * (∫ u in s'..(t (L_hi.length - 1)), H u) =
      (1 + L_M / Real.log z₁) * ((1 / s') * (∫ u in s'..(t (L_hi.length - 1)), H u)) := by ring
  rw [hrew]
  have h1 := mul_le_mul_of_nonneg_left hint_bd (by positivity : 0 ≤ 1 + L_M / Real.log z₁)
  linarith only [h1]

lemma inv_sieveV_eq_prod (ω : (𝓞 K7) → ℝ) (L : List (𝓞 K7)) :
    (sieveV ω L)⁻¹ = (L.map (fun p => (1 - ω p)⁻¹)).prod := by
  rw [sieveV_eq_prod]
  induction L with
  | nil => simp
  | cons p l ihl =>
    rw [List.map_cons, List.prod_cons, mul_inv, ihl, List.map_cons, List.prod_cons, mul_comm]

/-- Helper: Rankin exponential bound on any list `L'` with all primes `≤ z'` when `z' ≤ exp(√(log D))`. -/
lemma linear_sieve_rankin_tail (_L_M CM u D z' : ℝ) (ω : (𝓞 K7) → ℝ)
    (L' : List (𝓞 K7))
    (hu_ge100 : 100 ≤ u) (hu_sq : u ^ 2 = Real.log D)
    (hCM_nn : 0 ≤ CM)
    (hu_exp : 2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u)
    (hz' : 2 ≤ z') (hz'1 : z' ≤ Real.exp u) (hD_pos : 0 < D)
    (hLg : ∀ p ∈ L', 2 ≤ CMGold.nrm p)
    (hω : ∀ p ∈ L', 0 ≤ ω p ∧ ω p < 1)
    (hL'z : ∀ p ∈ L', (CMGold.nrm p : ℝ) ≤ z')
    (htot : (L'.map (fun p => (1 - ω p)⁻¹)).prod ≤ CM * Real.log z') :
    sieveAPlus ω D L' ≤ sieveV ω L' * ((1 / (2000 * u ^ 3)) * Real.exp (-Real.log D / Real.log z')) ∧
    sieveAMinus ω D L' ≤ sieveV ω L' * ((1 / (2000 * u ^ 3)) * Real.exp (-Real.log D / Real.log z')) := by
  have hu_pos : 0 < u := by linarith only [hu_ge100]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogz' : 0 < Real.log z' := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz')
  have hlogz'_le : Real.log z' ≤ u := by
    rw [← Real.log_exp u]; exact Real.log_le_log (by linarith only [hz']) hz'1
  have hs'_ge : u ≤ Real.log D / Real.log z' := by
    rw [le_div_iff₀ hlogz', ← hu_sq]; nlinarith only [hlogz'_le, hu_pos]
  set αR : ℝ := 2 / Real.log z'
  have hαR_nn : 0 ≤ αR := by positivity
  have hrk := sieveAPlus_AMinus_rankin ω z' αR (by linarith only [hz']) hαR_nn L'
    (fun p hp => (hω p hp).1) (fun p hp => (hω p hp).2.le)
    (fun p hp => ⟨by have := hLg p hp; omega, hL'z p hp⟩) D hD_pos
  have hV'_pos : 0 < sieveV ω L' := sieveV_pos ω L' fun p hp => (hω p hp).2
  have hpow_p : ∀ p ∈ L', (CMGold.nrm p : ℝ) ^ αR ≤ 8 := by
    intro p hp
    have hgp_pos : (0 : ℝ) < (CMGold.nrm p : ℝ) := by
      exact_mod_cast (by have := hLg p hp; omega : 0 < CMGold.nrm p)
    have h1 : (CMGold.nrm p : ℝ) ^ αR ≤ z' ^ αR := Real.rpow_le_rpow hgp_pos.le (hL'z p hp) hαR_nn
    have h2 : z' ^ αR = Real.exp 2 := by
      rw [Real.rpow_def_of_pos (by linarith only [hz'])]
      dsimp only [αR]; field_simp [hlogz'.ne']
    have h3 : Real.exp 2 ≤ 8 := by
      have he := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]; nlinarith only [he, Real.exp_pos 1]
    linarith only [h1, h2, h3]
  have hprod_8 : (L'.map (fun p => 1 + ω p * (CMGold.nrm p : ℝ) ^ αR)).prod ≤
      (L'.map (fun p => 1 + 8 * ω p)).prod := by
    clear hrk htot
    induction L' with
    | nil => simp
    | cons p L'' ih' =>
      simp only [List.map_cons, List.prod_cons]
      have hp0 := (hω p (by simp)).1
      have h1 : 1 + ω p * (CMGold.nrm p : ℝ) ^ αR ≤ 1 + 8 * ω p := by
        have := mul_le_mul_of_nonneg_left (hpow_p p (by simp)) hp0; linarith only [this]
      have h2 := ih' (fun q hq => hLg q (by simp [hq])) (fun q hq => hω q (by simp [hq]))
        (fun q hq => hL'z q (by simp [hq]))
        (sieveV_pos ω L'' fun q hq => (hω q (by simp [hq])).2)
        (fun q hq => hpow_p q (by simp [hq]))
      have hnn : 0 ≤ (L''.map (fun q => 1 + ω q * (CMGold.nrm q : ℝ) ^ αR)).prod :=
        List.prod_nonneg fun y hy => by
          rcases List.mem_map.1 hy with ⟨q, hq, rfl⟩
          have := mul_nonneg (hω q (by simp [hq])).1 (Real.rpow_nonneg (Nat.cast_nonneg (CMGold.nrm q)) αR)
          linarith only [this]
      exact mul_le_mul h1 h2 hnn (by linarith only [hp0])
  have hrat := rankin_prod_div_sieveV_le ω L' (fun p hp => (hω p hp).1) (fun p hp => (hω p hp).2)
  have hmert9 : ((L'.map (fun p => (1 - ω p)⁻¹)).prod) ^ 9 ≤ (CM * u ^ 2) ^ 9 := by
    have h2 : CM * Real.log z' ≤ CM * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hlogz'_le, hu_ge100]) hCM_nn
    have hnn : 0 ≤ (L'.map (fun p => (1 - ω p)⁻¹)).prod := List.prod_nonneg fun y hy => by
      rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩; exact inv_nonneg.2 (by linarith only [(hω p hp).2])
    exact pow_le_pow_left₀ hnn (htot.trans h2) 9
  have hfac_z : (z' ^ 2 / D) ^ αR = Real.exp 4 * Real.exp (-2 * (Real.log D / Real.log z')) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) hD_pos.ne',
      Real.log_pow, ← Real.exp_add]
    congr 1; dsimp only [αR]; push_cast; field_simp [hlogz'.ne']; ring
  have hexp_u : Real.exp 4 * (CM * u ^ 2) ^ 9 * Real.exp (-u) ≤ 1 / (2000 * u ^ 3) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
    have hpow_eq : Real.exp 4 * (CM * u ^ 2) ^ 9 * (2000 * u ^ 3) = 2000 * Real.exp 4 * CM ^ 9 * u ^ 21 := by ring
    rw [hpow_eq]; linarith only [hu_exp]
  have htot_bd : (z' ^ 2 / D) ^ αR * (L'.map (fun p => 1 + ω p * (CMGold.nrm p : ℝ) ^ αR)).prod ≤
      sieveV ω L' * ((1 / (2000 * u ^ 3)) * Real.exp (-Real.log D / Real.log z')) := by
    have hprod_le_v : (L'.map (fun p => 1 + ω p * (CMGold.nrm p : ℝ) ^ αR)).prod ≤ sieveV ω L' * (CM * u ^ 2) ^ 9 := by
      have := (div_le_iff₀ hV'_pos).1 (hrat.trans hmert9)
      exact hprod_8.trans (by linarith only [this])
    have hexp_split : Real.exp (-2 * (Real.log D / Real.log z')) =
        Real.exp (-(Real.log D / Real.log z')) * Real.exp (-Real.log D / Real.log z') := by
      rw [← Real.exp_add]; ring_nf
    have hexp_s : Real.exp (-(Real.log D / Real.log z')) ≤ Real.exp (-u) :=
      Real.exp_le_exp.2 (by linarith only [hs'_ge])
    calc (z' ^ 2 / D) ^ αR * (L'.map (fun p => 1 + ω p * (CMGold.nrm p : ℝ) ^ αR)).prod
        ≤ (Real.exp 4 * Real.exp (-2 * (Real.log D / Real.log z'))) * (sieveV ω L' * (CM * u ^ 2) ^ 9) := by
          rw [hfac_z]; exact mul_le_mul_of_nonneg_left hprod_le_v (by positivity)
      _ = sieveV ω L' * ((Real.exp 4 * (CM * u ^ 2) ^ 9 * Real.exp (-(Real.log D / Real.log z'))) *
            Real.exp (-Real.log D / Real.log z')) := by rw [hexp_split]; ring
      _ ≤ sieveV ω L' * ((Real.exp 4 * (CM * u ^ 2) ^ 9 * Real.exp (-u)) *
            Real.exp (-Real.log D / Real.log z')) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hV'_pos.le
          exact mul_le_mul_of_nonneg_left hexp_s (by positivity)
      _ ≤ sieveV ω L' * ((1 / (2000 * u ^ 3)) * Real.exp (-Real.log D / Real.log z')) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_u (Real.exp_pos _).le) hV'_pos.le
  exact ⟨hrk.1.trans htot_bd, hrk.2.trans htot_bd⟩

/-- Helper: tail bound for `L_tail = L'.filter (CMGold.nrm < exp u)` relative to `sieveV ω L'`. -/
lemma linear_sieve_tail_helper (L_M CM C u D z' : ℝ) (ω : (𝓞 K7) → ℝ)
    (L' : List (𝓞 K7))
    (hLM : 1 ≤ L_M) (hC1 : 1 ≤ C) (hu_ge100 : 100 ≤ u) (hu_sq : u ^ 2 = Real.log D)
    (hCM_nn : 0 ≤ CM) (hε₁_le : L_M / u ≤ 1 / 20000)
    (hu_exp : 2000 * Real.exp 4 * CM ^ 9 * u ^ (21 : ℕ) ≤ Real.exp u)
    (hinv_u_le : 1 / u ≤ (Real.log D) ^ (-(1 / 10 : ℝ)))
    (hz₁' : Real.exp u < z') (hz'D : z' ≤ D)
    (hLg : ∀ p ∈ L', 2 ≤ CMGold.nrm p) (hω : ∀ p ∈ L', 0 ≤ ω p ∧ ω p < 1)
    (hsort' : L'.Pairwise (fun a b => CMGold.nrm b ≤ CMGold.nrm a))
    (hL'z : ∀ p ∈ L', (CMGold.nrm p : ℝ) ≤ z')
    (hMert' : ∀ L'' : List (𝓞 K7), L''.Sublist L' → ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L''.filter (fun p => decide (w₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁))
    (htot' : ∀ L'' : List (𝓞 K7), L''.Sublist L' → ∀ z₁ : ℝ, 2 ≤ z₁ → (∀ p ∈ L'', (CMGold.nrm p : ℝ) ≤ z₁) →
      (L''.map (fun p => (1 - ω p)⁻¹)).prod ≤ CM * Real.log z₁) :
    let L_tail := L'.filter (fun p => decide ((CMGold.nrm p : ℝ) < Real.exp u))
    sieveAPlus ω D L_tail ≤ sieveV ω L' * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) *
        Real.exp (-(Real.log D / Real.log z'))) ∧
    sieveAMinus ω D L_tail ≤ sieveV ω L' * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) *
        Real.exp (-(Real.log D / Real.log z'))) := by
  have hu_pos : 0 < u := by linarith only [hu_ge100]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set z₁ : ℝ := Real.exp u
  have hlogz₁ : Real.log z₁ = u := Real.log_exp u
  have hz₁_ge2 : 2 ≤ z₁ := by
    have := Real.add_one_le_exp u; dsimp only [z₁]; linarith only [this, hu_ge100]
  have hz'2 : 2 ≤ z' := le_trans hz₁_ge2 hz₁'.le
  have hD_pos : 0 < D := by linarith only [hz'2, hz'D]
  have hlogD : 0 < Real.log D := by rw [← hu_sq]; positivity
  have hlogz' : 0 < Real.log z' := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz'2)
  set s' : ℝ := Real.log D / Real.log z'
  have hs'_lt_u : s' < u := by
    dsimp only [s']; rw [div_lt_iff₀ hlogz', ← hu_sq]
    have hlt : u < Real.log z' := by rw [← hlogz₁]; exact Real.log_lt_log (by positivity) hz₁'
    nlinarith only [hlt, hu_pos]
  set L_hi := L'.filter (fun p => decide (z₁ ≤ (CMGold.nrm p : ℝ)))
  set L_tail := L'.filter (fun p => decide ((CMGold.nrm p : ℝ) < z₁))
  have hsplit : L' = L_hi ++ L_tail := list_eq_filter_append_of_pairwise L' z₁ hsort'
  have hV'_pos : 0 < sieveV ω L' := sieveV_pos ω L' fun p hp => (hω p hp).2
  have htail_sub : L_tail.Sublist L' := List.filter_sublist
  have hhi_sub : L_hi.Sublist L' := List.filter_sublist
  have htail_le : ∀ p ∈ L_tail, (CMGold.nrm p : ℝ) ≤ z₁ := fun p hp =>
    (of_decide_eq_true (List.mem_filter.1 hp).2).le
  have hrk := linear_sieve_rankin_tail L_M CM u D z₁ ω L_tail hu_ge100 hu_sq hCM_nn hu_exp
    hz₁_ge2 le_rfl hD_pos (fun p hp => hLg p (htail_sub.subset hp))
    (fun p hp => hω p (htail_sub.subset hp)) htail_le (htot' L_tail htail_sub z₁ hz₁_ge2 htail_le)
  have hVratio : sieveV ω L_tail / sieveV ω L' ≤ 2 * u := by
    have hVeq : sieveV ω L' = sieveV ω L_hi * sieveV ω L_tail := by rw [hsplit, sieveV_append]
    have hVtail_pos : 0 < sieveV ω L_tail := sieveV_pos ω L_tail fun p hp => (hω p (htail_sub.subset hp)).2
    rw [hVeq, mul_comm (sieveV ω L_hi), div_mul_eq_div_div, div_self hVtail_pos.ne', one_div,
      inv_sieveV_eq_prod]
    have hfilt : L_hi.filter (fun p => decide (z₁ ≤ (CMGold.nrm p : ℝ) ∧ (CMGold.nrm p : ℝ) ≤ z')) = L_hi := by
      rw [List.filter_eq_self]
      intro p hp; rw [decide_eq_true_eq]
      exact ⟨of_decide_eq_true (List.mem_filter.1 hp).2, hL'z p (List.mem_filter.1 hp).1⟩
    have hm := hMert' L_hi hhi_sub z₁ z' hz₁_ge2 hz₁'.le
    rw [hfilt, hlogz₁] at hm
    have hlogz'_le : Real.log z' ≤ u ^ 2 := by rw [hu_sq]; exact Real.log_le_log (by linarith only [hz'2]) hz'D
    have hdiv_le : Real.log z' / u ≤ u := by rw [div_le_iff₀ hu_pos]; nlinarith only [hlogz'_le]
    calc (L_hi.map (fun p => (1 - ω p)⁻¹)).prod
        ≤ (Real.log z' / u) * (1 + L_M / u) := hm
      _ ≤ u * 2 := mul_le_mul hdiv_le (by linarith only [hε₁_le]) (by positivity) hu_pos.le
      _ = 2 * u := by ring
  have hVtail_le : sieveV ω L_tail ≤ sieveV ω L' * (2 * u) := by linarith only [(div_le_iff₀ hV'_pos).1 hVratio]
  have hneg_u : -Real.log D / Real.log z₁ = -u := by rw [hlogz₁, ← hu_sq]; field_simp [hu_pos.ne']
  rw [hneg_u] at hrk
  have hbd_step : sieveV ω L_tail * ((1 / (2000 * u ^ 3)) * Real.exp (-u)) ≤
      sieveV ω L' * ((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) * Real.exp (-s')) := by
    have hexp_le : Real.exp (-u) ≤ Real.exp (-s') := Real.exp_le_exp.2 (by linarith only [hs'_lt_u])
    have hfac : (2 * u) * (1 / (2000 * u ^ 3)) ≤ (1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ)) := by
      have heq : (2 * u) * (1 / (2000 * u ^ 3)) = (1 / 1000 : ℝ) * (1 / u ^ 2) := by
        field_simp [hu_pos.ne']; ring
      rw [heq]
      have h1 : 1 / u ^ 2 ≤ 1 / u := one_div_le_one_div_of_le hu_pos (by nlinarith only [hu_ge100])
      have h2 : 1 / u ^ 2 ≤ C * (Real.log D) ^ (-(1 / 10 : ℝ)) :=
        (h1.trans hinv_u_le).trans (by
          have := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hlogD.le (-(1 / 10 : ℝ)))
          linarith only [this])
      nlinarith only [h2]
    calc sieveV ω L_tail * ((1 / (2000 * u ^ 3)) * Real.exp (-u))
        ≤ (sieveV ω L' * (2 * u)) * ((1 / (2000 * u ^ 3)) * Real.exp (-s')) :=
          mul_le_mul hVtail_le (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity) (by positivity)
      _ = sieveV ω L' * (((2 * u) * (1 / (2000 * u ^ 3))) * Real.exp (-s')) := by ring
      _ ≤ sieveV ω L' * (((1 / 1000 : ℝ) * C * (Real.log D) ^ (-(1 / 10 : ℝ))) * Real.exp (-s')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le) hV'_pos.le
  exact ⟨hrk.1.trans hbd_step, hrk.2.trans hbd_step⟩

end

end Shanks7
