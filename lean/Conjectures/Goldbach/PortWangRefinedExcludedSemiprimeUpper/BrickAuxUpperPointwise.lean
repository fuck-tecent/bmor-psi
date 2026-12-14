import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxUpperDefs

/- BrickAuxUpperPointwise -/
section

/-!
Parity cancellation at the least prime after pruning initial segments.
Adapted from Goldbach-Proofs, WeakChenLi2026S2SieveLower.CutPointwise
(Apache-2.0), in turn adapted from PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean,
Goldbach-Proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0,
following logtrusoul's Dyadic2kLitRiNarrowStripSieve, the excerpt in
FouvryIwaniec1983GoldbachUpperBound34over9/SieveLayers.lean at
1ae6af015bac9668a93db12a399c1744c0722838 and Task99e80d58f6e0903252cdff36.
-/

open Finset Dyadic2k.RI
open scoped Classical
open private Dyadic2k.RI.upperRosserSetWeight_pair_nonneg
    Dyadic2k.RI.divisorSum_eq_gcd_of_support
    Dyadic2k.RI.sum_divisors_eq_sum_primeFactors_powerset
    Dyadic2k.RI.upperRosserWeight_prod_eq_setWeight
  from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers
noncomputable section
namespace EXBrick.Cut

variable {allow : Finset ℕ → Prop} {D q : ℕ} {s : Finset ℕ}

theorem pass_insert (hqs : q ∉ s) (hq : ∀ p ∈ s, q ≤ p) :
    Pass allow (insert q s) ↔ Pass allow s ∧ (Odd (insert q s).card → allow (insert q s)) := by
  have hf (p : ℕ) (hp : p ∈ s) :
      (insert q s).filter (p ≤ ·) = s.filter (p ≤ ·) := by
    have hpq : ¬p ≤ q := not_le.mpr <| lt_of_le_of_ne (hq p hp) fun h => hqs (h ▸ hp)
    simp [filter_insert, hpq]
  have hg : (insert q s).filter (q ≤ ·) = insert q s := by
    apply filter_eq_self.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact le_rfl
    · exact hq p h
  constructor
  · intro hi
    refine ⟨fun p hp => ?_, ?_⟩
    · simpa only [hf p hp] using hi p (mem_insert_of_mem hp)
    · simpa only [hg] using hi q (mem_insert_self _ _)
  · rintro ⟨hs,hi⟩ p hp
    rcases mem_insert.mp hp with rfl | h
    · rwa [hg]
    · rw [hf _ h]
      exact hs p h

private theorem pair_nonneg (allow : Finset ℕ → Prop) (hqs : q ∉ s) (hpr : q.Prime)
    (hqD : q < D) (hq : ∀ p ∈ s, q ≤ p) :
    0 ≤ setWeight allow D s + setWeight allow D (insert q s) := by
  unfold setWeight
  rw [pass_insert hqs hq]
  by_cases hs : Pass allow s
  · rw [ite_eq_left hs]
    by_cases hi : Odd (insert q s).card → allow (insert q s)
    · rw [ite_eq_left ⟨hs,hi⟩]
      exact Dyadic2k.RI.upperRosserSetWeight_pair_nonneg hqs hpr hqD hq
    rw [ite_eq_right (fun h => hi h.2), add_zero]
    have ho : Even s.card := by
      by_contra he
      apply hi
      rw [card_insert_of_notMem hqs, ← Nat.not_even_iff_odd, Nat.even_add_one]
      exact fun h => (he (not_not.mp h)).elim
    unfold upperRosserSetWeight
    split <;> norm_num [ho]
  · simp [hs]

private theorem sum_nonneg (allow : Finset ℕ → Prop) {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    0 ≤ ∑ s ∈ S.powerset, setWeight allow D s := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := insert_erase hqS
  rw [← hST, sum_powerset_insert hqT, ← sum_add_distrib]
  apply Finset.sum_nonneg
  intro s hs
  have hsub : s ⊆ T := mem_powerset.mp hs
  apply pair_nonneg allow (fun h => hqT (hsub h)) (hprime q hqS) (hD q hqS)
  intro p hp
  exact min'_le S p (erase_subset q S (hsub hp))

theorem rosser_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hsub : s ⊆ P) (D : ℕ) :
    rosserArithmeticWeight P D true (s.prod id) = upperRosserSetWeight D s := by
  have hpf := Nat.primeFactors_prod hP
  have hsq : Squarefree (∏ p ∈ P, p) := by
    have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rwa [hpf] at h
  exact Dyadic2k.RI.upperRosserWeight_prod_eq_setWeight hsq (by rwa [hpf] : s ⊆ (∏ p ∈ P, p).primeFactors)

theorem weight_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hsub : s ⊆ P)
    (allow : Finset ℕ → Prop) (D : ℕ) :
    weight allow P D (s.prod id) = setWeight allow D s := by
  have hpf : (s.prod id).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => hP p (hsub hp)
  rw [weight_apply, hpf, rosser_prod hP hsub, setWeight]

theorem divisor_sum (allow : Finset ℕ → Prop) (P : Finset ℕ) (D : ℕ)
    {m : ℕ} (hm : m ≠ 0) (hPr : ∀ p ∈ P, p.Prime) (hD : ∀ p ∈ P, p < D) (hD1 : 1 < D) :
    sieveSetIndicator P m ≤ divisorSum (weight allow P D) m := by
  let W := ∏ p ∈ P, p
  have hW : 0 < W := prod_pos (fun p hp => (hPr p hp).pos)
  have hPf : W.primeFactors = P := Nat.primeFactors_prod hPr
  have hsq : Squarefree W := by
    have hs := Nat.squarefree_prod_primeFactors W
    rwa [hPf] at hs
  have hsupp (d : ℕ) (hd : d ∉ W.divisors) : weight allow P D d = 0 := by
    by_contra hh
    apply (weight_ne hh).2
    change upperRosserWeight W D d = 0
    simp [upperRosserWeight, hd]
  rw [Dyadic2k.RI.divisorSum_eq_gcd_of_support _ hm hW.ne' hsupp]
  let n := m.gcd W
  have hnW : n ∣ W := Nat.gcd_dvd_right _ _
  have hsub : n.primeFactors ⊆ P := by
    rw [← hPf]
    exact Nat.primeFactors_mono hnW hW.ne'
  have hnsq := hsq.squarefree_of_dvd hnW
  change _ ≤ ∑ d ∈ n.divisors, weight allow P D d
  rw [Dyadic2k.RI.sum_divisors_eq_sum_primeFactors_powerset hnsq]
  have hsum : (∑ s ∈ n.primeFactors.powerset, weight allow P D (s.prod id)) =
      ∑ s ∈ n.primeFactors.powerset, setWeight allow D s :=
    sum_congr rfl fun s hs => weight_prod hPr ((mem_powerset.mp hs).trans hsub) _ _
  rw [hsum]
  by_cases hn : n = 1
  · have hav : ∀ p ∈ P, ¬p ∣ m := by
      intro p hp hpm
      have hpW : p ∣ W := dvd_prod_of_mem _ hp
      exact (hPr p hp).not_dvd_one (hn ▸ (show p ∣ n from Nat.dvd_gcd hpm hpW))
    rw [hn, sieveSetIndicator, ite_eq_left hav]
    simp [setWeight, Pass, upperRosserSetWeight, UpperRosserAdmissibleSet, hD1]
  have hne : n.primeFactors.Nonempty := by
    rw [nonempty_iff_ne_empty]
    exact fun h => (Nat.primeFactors_eq_empty.mp h).elim hnsq.ne_zero hn
  obtain ⟨p,hp⟩ := hne
  have hpm : p ∣ m := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)
  rw [sieveSetIndicator, ite_eq_right (fun h => h p (hsub hp) hpm)]
  exact sum_nonneg allow ⟨p,hp⟩ (fun p h => hPr _ (hsub h)) (fun p h => hD _ (hsub h))

theorem weight_one (allow : Finset ℕ → Prop) (P : Finset ℕ) (D : ℕ)
    (hPr : ∀ p ∈ P, p.Prime) (hD1 : 1 < D) : weight allow P D 1 = 1 := by
  simpa [setWeight, Pass, upperRosserSetWeight, UpperRosserAdmissibleSet, hD1] using
    weight_prod hPr (empty_subset P) allow D

theorem divisor_sum_nonneg (allow : Finset ℕ → Prop) (P : Finset ℕ) (D : ℕ)
    {m : ℕ} (hm : m ≠ 0) (hPr : ∀ p ∈ P, p.Prime) (hD : ∀ p ∈ P, p < D) :
    0 ≤ divisorSum (weight allow P D) m := by
  by_cases hD1 : 1 < D
  · exact le_trans (by unfold sieveSetIndicator; split <;> norm_num)
      (divisor_sum allow P D hm hPr hD hD1)
  unfold divisorSum
  refine Finset.sum_nonneg fun d hd => ?_
  have hn : ¬ d < D := not_lt_of_ge ((not_lt.mp hD1).trans (Nat.pos_of_mem_divisors hd))
  rw [weight_apply]
  simp [rosserArithmeticWeight, mainRosser, upperRosserWeight, hn]

end EXBrick.Cut
end

end
