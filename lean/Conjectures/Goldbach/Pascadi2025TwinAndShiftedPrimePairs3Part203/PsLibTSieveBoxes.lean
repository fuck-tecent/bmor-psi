import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWSieveBridge
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveBlocks
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNumbers

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveBoxes
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartSieveSupport

open scoped BigOperators

namespace TwinSwitch.Sieve

abbrev mass (P : Finset ℝ) : ℝ := ∑ x ∈ P, x

noncomputable def below (P : Finset ℝ) (x : ℝ) : Finset ℝ := P.filter fun y => y < x
noncomputable def above (P : Finset ℝ) (x : ℝ) : Finset ℝ := P.filter fun y => x ≤ y

def GapBound (P : Finset ℝ) (d : ℝ) : Prop := ∀ x ∈ P, x ≤ mass (below P x) + d

def RosserSupport (P : Finset ℝ) (D : ℝ) : Prop :=
  ∀ x ∈ P, Odd (above P x).card → mass (above P x) + 2 * x ≤ D

/-- The third largest entry of a surviving tuple lies below the pruning threshold. -/
def ThirdBelow (P : Finset ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ P, 3 ≤ (above P x).card → x < L

private theorem mass_nonneg {P : Finset ℝ} (hP : ∀ x ∈ P, 0 ≤ x) : 0 ≤ mass P :=
  Finset.sum_nonneg hP

private theorem split_at (P : Finset ℝ) (x : ℝ) :
    mass (below P x) + mass (above P x) = mass P := by
  classical
  simpa only [below, above, not_lt] using
    Finset.sum_filter_add_sum_filter_not P (fun y => y < x) (fun y => y)

private theorem gap_below {P : Finset ℝ} {c d : ℝ} (h : GapBound P d) :
    GapBound (P.filter (fun x => x ≤ c)) d := by
  intro x hx
  have hm := Finset.mem_filter.mp hx
  have heq : below (P.filter (fun x => x ≤ c)) x = below P x := by
    ext y
    simp only [below, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy, _⟩, hlt⟩
      exact ⟨hy, hlt⟩
    · rintro ⟨hy, hlt⟩
      exact ⟨⟨hy, hlt.le.trans hm.2⟩, hlt⟩
  simpa only [heq] using h x hm.1

/-- A collection with small successive gaps has a subset just above any target. -/
theorem exists_mass_in_Icc {P : Finset ℝ} {d t : ℝ}
    (hd : 0 ≤ d) (hP : ∀ x ∈ P, 0 ≤ x) (hgap : GapBound P d)
    (ht : 0 ≤ t) (htot : t ≤ mass P) :
    ∃ S ⊆ P, t ≤ mass S ∧ mass S ≤ t + d := by
  classical
  induction P using Finset.induction_on_max generalizing t with
  | empty =>
      refine ⟨∅, Finset.Subset.rfl, htot, ?_⟩
      simpa using add_nonneg ht hd
  | insert x P hmax ih =>
      have hnot : x ∉ P := fun hx => (lt_irrefl x) (hmax x hx)
      have hsub : P ⊆ insert x P := Finset.subset_insert _ _
      have hx : 0 ≤ x := hP x (Finset.mem_insert_self _ _)
      have hsm : mass (insert x P) = x + mass P := Finset.sum_insert hnot
      have hgap' : GapBound P d := by
        intro y hy
        have hlt := hmax y hy
        simpa only [below, Finset.filter_insert, ite_eq_right hlt.not_gt] using hgap y (hsub hy)
      have hlast : x ≤ mass P + d := by
        have heq : below (insert x P) x = P := by
          ext y
          simp only [below, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hy | hy, hy'⟩
            · subst y; exact (lt_irrefl x hy').elim
            · exact hy
          · exact fun hy => ⟨Or.inr hy, hmax _ hy⟩
        simpa only [heq] using hgap x (Finset.mem_insert_self _ _)
      by_cases ht' : t ≤ mass P
      · obtain ⟨S, hSP, hs, hs'⟩ := ih (fun y hy => hP y (hsub hy)) hgap' ht ht'
        exact ⟨S, hSP.trans hsub, hs, hs'⟩
      by_cases htx : t ≤ x
      · refine ⟨{x}, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), ?_, ?_⟩
        · simpa using htx
        · simpa using (show x ≤ t + d by linarith)
      have htarget : t - x ≤ mass P := by linarith
      obtain ⟨S, hSP, hs, hs'⟩ :=
        ih (fun y hy => hP y (hsub hy)) hgap' (by linarith) htarget
      refine ⟨insert x S, Finset.insert_subset (Finset.mem_insert_self _ _) (hSP.trans hsub), ?_⟩
      rw [mass, Finset.sum_insert (fun hxs => hnot (hSP hxs))]
      exact ⟨by linarith, by linarith⟩

theorem mass_subset {P : Finset ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x ≤ c) (hm : c / 2 ≤ mass P) :
    ∃ S ⊆ P, c / 2 ≤ mass S ∧ mass S ≤ c := by
  classical
  by_cases hex : ∃ x ∈ P, c / 2 ≤ x
  · obtain ⟨x, hx, hxc⟩ := hex
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, ?_, ?_⟩
    · simpa using hxc
    · simpa using (hP x hx).2
  have hgap : GapBound P (c / 2) := by
    intro x hx
    have hx' : x ≤ c / 2 := by
      by_contra! h
      exact hex ⟨x, hx, h.le⟩
    have hbelow := mass_nonneg (P := below P x) fun y hy => (hP y (Finset.mem_filter.mp hy).1).1
    linarith
  obtain ⟨S, hS, h₁, h₂⟩ := exists_mass_in_Icc (by linarith : 0 ≤ c / 2)
    (fun x hx => (hP x hx).1) hgap (by linarith : 0 ≤ c / 2) hm
  exact ⟨S, hS, h₁, by linarith⟩

private theorem above_min_erase {P : Finset ℝ} {x y : ℝ}
    (hp : ∀ z ∈ above P x, z ≠ x → y ≤ z) (hxy : x < y) :
    above P y = (above P x).erase x := by
  ext z
  simp only [above, Finset.mem_filter, Finset.mem_erase]
  constructor
  · intro hz
    exact ⟨ne_of_gt (hxy.trans_le hz.2), hz.1, hxy.le.trans hz.2⟩
  · intro hz
    exact ⟨hz.2.1, hp z (Finset.mem_filter.mpr hz.2) hz.1⟩

private theorem above_succ {P : Finset ℝ} {x : ℝ}
    (hx : x ∈ P) (he : Even (above P x).card) :
    ∃ y ∈ P, x < y ∧ above P y = (above P x).erase x ∧ Odd (above P y).card := by
  classical
  have hxx : x ∈ above P x := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
  have hnon : ((above P x).erase x).Nonempty := by
    by_contra! h
    have hone : (above P x).card = 1 := by
      simpa [h] using
        (Finset.card_erase_add_one hxx).symm
    rw [hone] at he
    exact (by decide : ¬ Even (1 : ℕ)) he
  let y := ((above P x).erase x).min' hnon
  have hymem := Finset.mem_erase.mp (Finset.min'_mem _ hnon)
  have hy := Finset.mem_filter.mp hymem.2
  have hxy : x < y := lt_of_le_of_ne hy.2 hymem.1.symm
  have heq := above_min_erase
    (fun z hz hzx => Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hzx, hz⟩)) hxy
  have hcard : (above P y).card + 1 = (above P x).card := by
    rw [heq, Finset.card_erase_add_one hxx]
  obtain ⟨k, hk⟩ := he
  exact ⟨y, hy.1, hxy, heq, ⟨k-1, by omega⟩⟩

theorem RosserSupport.gapBound {P : Finset ℝ} {D : ℝ}
    (hP : ∀ x ∈ P, 0 ≤ x) (h : RosserSupport P D) : GapBound P (D - mass P) := by
  intro x hx
  have hsplit := split_at P x
  have hcard := Nat.even_or_odd (above P x).card
  rcases hcard with he | ho
  · obtain ⟨y, hy, hxy, heq, hodd⟩ := above_succ hx he
    have hbound := h y hy hodd
    have hxx : x ∈ above P x := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
    have hs : mass (above P y) + x = mass (above P x) := by
      rw [heq]
      exact Finset.sum_erase_add _ _ hxx
    linarith
  · have hbound := h x hx ho
    linarith [hP x hx]

private theorem rosser_single {P : Finset ℝ} {D x : ℝ} (h : RosserSupport P D)
    (hx : x ∈ P) (hmax : ∀ y ∈ P, y ≤ x) : x ≤ D / 3 := by
  have heq : above P x = {x} := by
    ext y
    simp only [above, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hy => (hmax y hy.1).antisymm hy.2, fun hy => by subst y; exact ⟨hx, le_rfl⟩⟩
  have hb := h x hx (by rw [heq, Finset.card_singleton]; decide)
  simp only [heq, mass, Finset.sum_singleton] at hb
  linarith

private theorem sum_split_le (P : Finset ℝ) (c : ℝ) :
    mass (P.filter fun x => x ≤ c) + mass (P.filter fun x => c < x) = mass P := by
  classical
  simpa only [mass, not_le] using Finset.sum_filter_add_sum_filter_not P (fun x => x ≤ c) (fun x => x)

private theorem filter_lt_eq_of_not_mem {P : Finset ℝ} {x c : ℝ}
    (hxc : c < x) (hsmall : ∀ y ∈ P, y < x → y ≤ c) :
    below P x = P.filter (fun y => y ≤ c) := by
  ext y
  simp only [below, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, hsmall y h.1 h.2⟩, fun h => ⟨h.1, h.2.trans_lt hxc⟩⟩

private theorem analytic_shape_from_split {t q r s e δ : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : q = t - e) (hshort : δ ≤ e) (hcap : s + δ ≤ 1 - 2 * t)
    (hfirst : 4 * (q + r + s) - 3 * t + 7 * e / 2 - s / 2 + δ ≤ 1)
    (hsecond : 10 * ((q + r + s) - (2 / 5 + 2 / 5 * t)) + 8 * e + 4 * δ ≤ s) :
    AnalyticShape δ t q r s := by
  refine ⟨hq, hr, hs, ?_, hcap, ?_, ?_⟩ <;> linarith


private theorem finite_split_of_subset {P V S : Finset ℝ} {d t : ℝ}
    (_hP : ∀ x ∈ P, 0 ≤ x) (hV : V ⊆ P) (hS : S ⊆ V)
    (hs : AnalyticShape d t (mass P - mass V) (mass V - mass S) (mass S)) :
    ∃ A B C : Finset ℝ, A ∪ (B ∪ C) = P ∧ Disjoint A (B ∪ C) ∧ Disjoint B C ∧
      AnalyticShape d t (mass A) (mass B) (mass C) := by
  classical
  refine ⟨P \ V, V \ S, S, ?_, ?_, Finset.sdiff_disjoint, ?_⟩
  · rw [Finset.sdiff_union_of_subset hS, Finset.sdiff_union_of_subset hV]
  · rw [Finset.sdiff_union_of_subset hS]
    exact Finset.sdiff_disjoint
  have h₁ : mass (P \ V) + mass V = mass P := Finset.sum_sdiff hV
  have h₂ : mass (V \ S) + mass S = mass V := Finset.sum_sdiff hS
  have h₁' : mass (P \ V) = mass P - mass V := by linarith
  have h₂' : mass (V \ S) = mass V - mass S := by linarith
  simpa only [h₁', h₂'] using hs

private theorem small_mass_partition {P : Finset ℝ} {i : Fin 160} {t : ℝ}
    (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ x ∈ P, 0 ≤ x) (hR : RosserSupport P (theta i))
    (hm : mass P ≤ theta i)
    (hcase : mass P ≤ binNear i) (hi : i.val < 80) :
    ∃ A B C : Finset ℝ, A ∪ (B ∪ C) = P ∧ Disjoint A (B ∪ C) ∧ Disjoint B C ∧
      AnalyticShape binSlack t (mass A) (mass B) (mass C) := by
  classical
  have geo := bin_geometry i
  have hδ : 0 < binSlack := by norm_num [binSlack]
  have ht_hi := ht₂.trans geo.hi_le
  have ht_lo := geo.lo_ge.trans ht₁
  have htC : binSlack ≤ 1 - 2 * t := by norm_num [binSlack] at hδ ⊢; linarith
  have hbase : base i ≤ 2 / 5 + 2 / 5 * t := by unfold base; linarith
  have hδsmall : 7 * binSlack + binSlack < (1 / 1000 : ℝ) := by norm_num [binSlack]
  by_cases hinit : mass P ≤ t - 2 * binSlack
  · refine ⟨P, ∅, ∅, by simp, by simp, by simp, ?_⟩
    simp only [mass, Finset.sum_empty]
    change AnalyticShape binSlack t (mass P) 0 0
    refine ⟨mass_nonneg hP, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩ <;> linarith
  let v₀ := mass P - t + 2 * binSlack
  let Δ := theta i - mass P
  have hv₀ : 0 ≤ v₀ := by dsimp [v₀]; linarith
  have hv₀' : v₀ ≤ mass P := by dsimp [v₀]; norm_num [binSlack] at *; linarith
  obtain ⟨V, hV, hv, hv'⟩ := exists_mass_in_Icc (d := Δ) (by dsimp [Δ]; linarith)
    hP (hR.gapBound hP) hv₀ hv₀'
  have hVnn := mass_nonneg (P := V) fun x hx => hP x (hV hx)
  have hVm : mass V ≤ mass P := Finset.sum_le_sum_of_subset_of_nonneg hV fun x hx _ => hP x hx
  have hr₁ : 4 * theta i - 3 * binLo i + 8 * binSlack ≤ 1 := by
    have h := geo.upgrade_budget hi
    have hu := geo.lo_ge
    simp only [theta, base, binMinCap, binHi] at *
    norm_num [binSlack] at *
    linarith
  apply finite_split_of_subset hP hV (Finset.empty_subset V)
  simp only [mass, Finset.sum_empty, sub_zero]
  change AnalyticShape binSlack t (mass P - mass V) (mass V) 0
  apply analytic_shape_from_split (e := t - (mass P - mass V)) (by linarith) hVnn le_rfl
    (by ring) (by dsimp [v₀] at hv; linarith) (by linarith)
  · dsimp [v₀, Δ] at hv'
    linarith
  · unfold binNear at hcase
    dsimp [v₀, Δ] at hv'
    unfold theta at hm hv'
    have hδbudget : 20 * binSlack < (3 / 100000 : ℝ) := by norm_num [binSlack]
    linarith


private theorem large_mass_partition {P : Finset ℝ} {i : Fin 160} {t : ℝ}
    (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ x ∈ P, 0 ≤ x) (hR : RosserSupport P (theta i))
    (hm : mass P ≤ theta i) (hstop : ThirdBelow P (stop i))
    (hcase : binNear i < mass P) (hi : i.val < 80) :
    ∃ A B C : Finset ℝ, A ∪ (B ∪ C) = P ∧ Disjoint A (B ∪ C) ∧ Disjoint B C ∧
      AnalyticShape binSlack t (mass A) (mass B) (mass C) := by
  classical
  let c := 1 - 2 * t - 1 / 10^6
  let Δ := theta i - mass P
  let v₀ := mass P - t + 2 * binSlack
  let W := P.filter fun x => x ≤ c
  have geo := bin_geometry i
  have hδ : 0 < binSlack := by norm_num [binSlack]
  have hbandLo := geo.lo_ge.trans ht₁
  have hbandHi := ht₂.trans geo.hi_le
  have hc₀ : binMinCap i ≤ c := by dsimp [binMinCap, c]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hcHalf : c / 2 < 11 / 100 := by dsimp [c]; linarith
  have hcap : c + binSlack ≤ 1 - 2 * t := by norm_num [c, binSlack]; linarith
  have hvpos : 11 / 100 < v₀ := by dsimp [v₀]; linarith [geo.near_above_hi hi]
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; linarith
  have hmarg : v₀ + Δ < 2 * c := by
    have h := geo.max_v_lt_twice_min_cap hi
    dsimp [v₀, Δ]
    unfold binMaxV at h
    linarith
  have hshape₁ : 4 * theta i - 3 * t + 8 * binSlack ≤ 1 := by
    have h := geo.upgrade_budget hi
    have hu := geo.lo_ge
    simp only [theta, base, binMinCap, binHi] at *
    norm_num [binSlack] at *
    linarith
  have hW : W ⊆ P := Finset.filter_subset _ _
  have hWP : ∀ x ∈ W, 0 ≤ x ∧ x ≤ c := fun x hx =>
    ⟨hP x (hW hx), (Finset.mem_filter.mp hx).2⟩
  have hWgap : GapBound W Δ := gap_below (hR.gapBound hP)
  by_cases hsmall : v₀ ≤ mass W
  · obtain ⟨V, hV, hv, hv'⟩ := exists_mass_in_Icc hΔ (fun x hx => (hWP x hx).1)
      hWgap (by linarith) hsmall
    obtain ⟨S, hS, hs, hs'⟩ := mass_subset hc.le (fun x hx => hWP x (hV hx)) (by linarith)
    have hSP := hS.trans (hV.trans hW)
    have hsNonneg := mass_nonneg (P := S) fun x hx => hP x (hSP hx)
    have hVmass : mass V ≤ mass P :=
      Finset.sum_le_sum_of_subset_of_nonneg (hV.trans hW) fun x hx _ => hP x hx
    have hSmass : mass S ≤ mass V :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun x hx _ => hP x (hV.trans hW hx)
    apply finite_split_of_subset hP (hV.trans hW) hS
    apply analytic_shape_from_split (e := t - (mass P - mass V)) (by linarith) (by linarith)
      hsNonneg (by ring) (by dsimp [v₀] at hv; linarith) (by linarith)
    · dsimp [v₀, Δ] at hv'
      linarith
    · dsimp [v₀, Δ] at hv'
      have h := geo.upgrade_budget hi
      have hpad : (20 : ℝ) * binSlack < 1 / 10^5 := by norm_num [binSlack]
      unfold theta base at hm hv'
      have hn : 0 ≤ (2 / 5 : ℝ) * (t - binLo i) := by linarith
      linarith
  let B := P.filter fun x => c < x
  have hB : B ⊆ P := Finset.filter_subset _ _
  have hsplit : mass W + mass B = mass P := sum_split_le P c
  have hBne : B.Nonempty := by
    by_contra! he
    have hBe : B = ∅ := he
    rw [hBe, show mass ∅ = 0 by simp, add_zero] at hsplit
    dsimp [v₀] at hsmall
    linarith
  let l := B.min' hBne
  have hLB : l ∈ B := Finset.min'_mem _ _
  have hLP : l ∈ P := hB hLB
  have hlc : c < l := (Finset.mem_filter.mp hLB).2
  have habove : above P l = B := by
    ext x
    simp only [above, B, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, hlc.trans_le h.2⟩, fun h => ⟨h.1, Finset.min'_le B x (Finset.mem_filter.mpr h)⟩⟩
  have hbelow : below P l = W := filter_lt_eq_of_not_mem hlc fun x hx hxl => by
    by_contra! hn
    have hb : x ∈ B := Finset.mem_filter.mpr ⟨hx, hn⟩
    exact hxl.not_ge (Finset.min'_le B x hb)
  have hEven : Even B.card := by
    rcases Nat.even_or_odd B.card with h | h
    · exact h
    have hh := hR l hLP (by simpa [habove] using h)
    rw [habove] at hh
    dsimp [Δ] at hmarg
    linarith
  obtain ⟨y, hyP, hly, hyEq, hyOdd⟩ := above_succ hLP (by simpa [habove] using hEven)
  have hmB : mass (above P y) + l = mass B := by
    rw [hyEq, habove]
    exact Finset.sum_erase_add _ _ hLB
  have hPre := hR y hyP hyOdd
  have htarget : v₀ - l < mass W := by
    dsimp [v₀]
    linarith [geo.theta_sub_twice_min_cap hi]
  have hlsmall : l ≤ mass W + Δ := by
    simpa only [hbelow] using hR.gapBound hP l hLP
  have hBmany : 3 ≤ B.card := by
    by_contra! hfew
    have hBpos := Finset.card_pos.mpr hBne
    have htwo : B.card = 2 := by obtain ⟨k, hk⟩ := hEven; omega
    have hyone : (above P y).card = 1 := by
      rw [hyEq, habove, Finset.card_erase_of_mem hLB, htwo]
    have hymem : y ∈ above P y := Finset.mem_filter.mpr ⟨hyP, le_rfl⟩
    have hyeq : above P y = {y} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hymem, fun x hx => by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hyone
        rw [hz, Finset.mem_singleton] at hx hymem
        exact hx.trans hymem.symm⟩
    have hymax : ∀ x ∈ P, x ≤ y := fun x hx => by
      by_contra! hn
      have hmem : x ∈ above P y := Finset.mem_filter.mpr ⟨hx, hn.le⟩
      rw [hyeq, Finset.mem_singleton] at hmem
      exact hn.ne hmem.symm
    have hybound := rosser_single hR hyP hymax
    rw [hyeq, show mass {y} = y by simp] at hmB
    have hu := geo.near_below hi
    have hnl := geo.hiBand_lt_near hi
    unfold binMaxV at hu
    dsimp [v₀, Δ] at hsmall hlsmall
    linarith
  have hlstop := hstop l hLP (by simpa [habove] using hBmany)
  have htarget0 : 0 ≤ v₀ - l := by
    unfold stop at hlstop
    have hh := geo.upgrade_pos hi
    unfold binNear at hcase
    dsimp [v₀]
    linarith
  obtain ⟨S, hS, hs, hs'⟩ :=
    exists_mass_in_Icc hΔ (fun x hx => (hWP x hx).1) hWgap htarget0 htarget.le
  have hlen : l ∉ S := fun hsₗ => hlc.not_ge (hWP l (hS hsₗ)).2
  have hV : insert l S ⊆ P := Finset.insert_subset hLP (hS.trans hW)
  apply finite_split_of_subset hP hV (Finset.subset_insert l S)
  have hsplitₗ : mass (insert l S) = l + mass S := Finset.sum_insert hlen
  rw [hsplitₗ]
  have hSP := hS.trans hW
  have hSpos := mass_nonneg (P := S) fun x hx => hP x (hSP hx)
  have hVm : mass (insert l S) ≤ mass P :=
    Finset.sum_le_sum_of_subset_of_nonneg hV fun x hx _ => hP x hx
  rw [hsplitₗ] at hVm
  have hSlt : mass S < c := by linarith
  have hbase : base i ≤ 2 / 5 + 2 / 5 * t := by unfold base; linarith
  apply analytic_shape_from_split (e := t - (mass P - (l + mass S))) (by linarith)
    (by linarith [hP l hLP]) hSpos (by ring) (by dsimp [v₀] at hs; linarith) (by linarith)
  · dsimp [v₀, Δ] at hs'
    linarith
  · dsimp [v₀, Δ] at hs hs'
    unfold stop at hlstop
    unfold theta at hm hs'
    have hδbudget : 18 * binSlack < (25 / 10^6 : ℝ) := by norm_num [binSlack]
    linarith

/-- A surviving lower-half tuple splits into three analytic columns. -/
theorem split_pruned {P : Finset ℝ} {i : Fin 160} {t : ℝ}
    (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ x ∈ P, 0 ≤ x) (hR : RosserSupport P (theta i))
    (hm : mass P ≤ theta i) (hstop : ThirdBelow P (stop i)) (hi : i.val < 80) :
    ∃ A B C : Finset ℝ, A ∪ (B ∪ C) = P ∧ Disjoint A (B ∪ C) ∧ Disjoint B C ∧
      AnalyticShape binSlack t (mass A) (mass B) (mass C) := by
  rcases le_or_gt (mass P) (binNear i) with h | h
  · exact small_mass_partition ht₁ ht₂ hP hR hm h hi
  · exact large_mass_partition ht₁ ht₂ hP hR hm hstop h hi


/-- The upper half needs only the two original analytic factors. -/
theorem split_unpruned {P : Finset ℝ} {i : Fin 160} {t : ℝ}
    (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ x ∈ P, 0 ≤ x) (hR : RosserSupport P (theta i))
    (hm : mass P ≤ theta i) (hi : 80 ≤ i.val) :
    ∃ A B C : Finset ℝ, A ∪ (B ∪ C) = P ∧ Disjoint A (B ∪ C) ∧ Disjoint B C ∧
      AnalyticShape binSlack t (mass A) (mass B) (mass C) := by
  classical
  have geo := bin_geometry i
  have hup := geo.upgrade_eq_zero hi
  have ht_lo := geo.lo_ge.trans ht₁
  have ht_hi := ht₂.trans geo.hi_le
  have hδ : 0 < binSlack := by norm_num [binSlack]
  have hcap : binSlack ≤ 1 - 2 * t := by norm_num [binSlack]; linarith
  by_cases hinit : mass P ≤ t - 2 * binSlack
  · refine ⟨P, ∅, ∅, by simp, by simp, by simp, ?_⟩
    change AnalyticShape binSlack t (mass P) 0 0
    refine ⟨mass_nonneg hP, le_rfl, le_rfl, ?_, by simpa using hcap, ?_, ?_⟩ <;> linarith
  let v₀ := mass P - t + 2 * binSlack
  let Δ := theta i - mass P
  have hv₀ : 0 ≤ v₀ := by dsimp [v₀]; linarith
  have hv₀' : v₀ ≤ mass P := by dsimp [v₀]; norm_num [binSlack]; linarith
  obtain ⟨V, hV, hv, hv'⟩ := exists_mass_in_Icc (d := Δ) (by dsimp [Δ]; linarith)
    hP (hR.gapBound hP) hv₀ hv₀'
  have hVnn := mass_nonneg (P := V) fun x hx => hP x (hV hx)
  have hVm : mass V ≤ mass P := Finset.sum_le_sum_of_subset_of_nonneg hV fun x hx _ => hP x hx
  apply finite_split_of_subset hP hV (Finset.empty_subset V)
  change AnalyticShape binSlack t (mass P - mass V) (mass V - 0) 0
  simp only [sub_zero]
  apply analytic_shape_from_split (e := t - (mass P - mass V)) (by linarith) hVnn le_rfl
    (by ring) (by dsimp [v₀] at hv; linarith) (by linarith)
  · dsimp [v₀, Δ] at hv'
    simp only [theta, hup, add_zero, base] at hm hv'
    norm_num [binSlack] at *
    linarith
  · dsimp [v₀, Δ] at hv'
    simp only [theta, hup, add_zero, base] at hm hv'
    norm_num [binSlack] at *
    linarith


end TwinSwitch.Sieve

end PartSieveSupport

section PartSievePrimes

open Finset
open scoped BigOperators

namespace TwinSwitch.Sieve

noncomputable def primeExp (X : ℝ) (p : ℕ) : ℝ := Real.log (p : ℝ) / Real.log X

theorem primeExp_strict {X : ℝ} (hX : 1 < X) :
    StrictMonoOn (primeExp X) (Set.Ioi (0 : ℕ)) := by
  intro p hp q _ hpq
  apply div_lt_div_of_pos_right _ (Real.log_pos hX)
  exact Real.log_lt_log (by exact_mod_cast hp) (by exact_mod_cast hpq)

private theorem primeExp_nonneg {X : ℝ} {p : ℕ} (hX : 1 < X) (hp : 0 < p) :
    0 ≤ primeExp X p := by
  apply div_nonneg (Real.log_nonneg _) (Real.log_pos hX).le
  exact_mod_cast hp

private theorem primeExp_sum {X : ℝ} (hX : 1 < X) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p) :
    mass (P.image (primeExp X)) = primeExp X (P.prod id) := by
  classical
  have hinj := (primeExp_strict hX).injOn.mono (show (P : Set ℕ) ⊆ Set.Ioi 0 from hP)
  unfold mass
  rw [Finset.sum_image hinj]
  simp only [primeExp, ← Finset.sum_div, Nat.cast_prod, id_eq]
  congr 1
  exact (Real.log_prod fun p hp => by exact_mod_cast (hP p hp).ne').symm

private theorem above_primeExp {X : ℝ} (hX : 1 < X) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) {p : ℕ} (hp : p ∈ P) :
    above (P.image (primeExp X)) (primeExp X p) =
      (P.filter fun q => p ≤ q).image (primeExp X) := by
  classical
  ext v
  simp only [above, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hv⟩
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    by_contra! h
    exact hv.not_gt (primeExp_strict hX (hP q hq) (hP p hp) h)
  · rintro ⟨q, ⟨hq, hpq⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, (primeExp_strict hX).monotoneOn (hP p hp) (hP q hq) hpq⟩

private theorem primeExp_le_iff {X a : ℝ} {n : ℕ} (hX : 1 < X) (hn : 0 < n) :
    primeExp X n ≤ a ↔ (n : ℝ) ≤ X ^ a := by
  unfold primeExp
  rw [div_le_iff₀ (Real.log_pos hX), ← Real.log_rpow (by linarith : 0 < X)]
  exact Real.log_le_log_iff (by exact_mod_cast hn) (by positivity)

theorem primeExp_lt_of_lt {X a : ℝ} {n : ℕ} (hX : 1 < X) (hn : 0 < n)
    (h : (n : ℝ) < X ^ a) : primeExp X n < a := by
  unfold primeExp
  rw [div_lt_iff₀ (Real.log_pos hX), ← Real.log_rpow (by linarith : 0 < X)]
  exact Real.log_lt_log (by exact_mod_cast hn) h

/-- Transfer the actual upper Rosser support to its logarithmic exponent set. -/
theorem prime_rosser_support {X : ℝ} {D : ℕ} {a : ℝ} {P : Finset ℕ}
    (hX : 1 < X) (hD : 2 ≤ D) (hDa : (D : ℝ) ≤ X ^ a)
    (hP : ∀ p ∈ P, 0 < p) (hR : BuchstabSwitching.DPlus (D : ℝ) P) :
    (∀ x ∈ P.image (primeExp X), 0 ≤ x) ∧
      mass (P.image (primeExp X)) ≤ a ∧ RosserSupport (P.image (primeExp X)) a := by
  classical
  obtain ⟨hprod, hs⟩ := (WeakChen17693.DPlus_iff_upperRosser D hD P).mp hR
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact primeExp_nonneg hX (hP p hp)
  · rw [primeExp_sum hX P hP]
    exact (primeExp_le_iff hX (Finset.prod_pos hP)).mpr (le_trans (by exact_mod_cast hprod.le) hDa)
  · intro x hx ho
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [above_primeExp hX hP hp] at ho ⊢
    let Q := P.filter fun q => p ≤ q
    have hQ : ∀ q ∈ Q, 0 < q := fun q hq => hP q (Finset.mem_filter.mp hq).1
    have hinj := (primeExp_strict hX).injOn.mono (show (Q : Set ℕ) ⊆ Set.Ioi 0 from hQ)
    rw [Finset.card_image_of_injOn hinj] at ho
    have htt := hs p hp (by
      change ¬Even Q.card
      obtain ⟨k, hk⟩ := ho
      rintro ⟨j, hj⟩
      omega)
    rw [primeExp_sum hX Q hQ]
    have hp₀ := hP p hp
    have hQprod : 0 < Q.prod id := Finset.prod_pos hQ
    have hhlog := (primeExp_le_iff hX (Nat.mul_pos hQprod (pow_pos hp₀ 2))).mpr
      (le_trans (by exact_mod_cast htt.le) hDa)
    unfold primeExp at hhlog ⊢
    rw [Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by exact_mod_cast hQprod.ne') (pow_ne_zero _ (by exact_mod_cast hp₀.ne')),
      Real.log_pow, add_div] at hhlog
    norm_num at hhlog
    rw [mul_div_assoc] at hhlog
    simpa only [Nat.cast_prod, id_eq] using hhlog

private theorem finset_log_column {X : ℝ} (hX : 1 < X) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) (A : Finset ℝ) (hA : A ⊆ P.image (primeExp X)) :
    let Q := P.filter (fun p => primeExp X p ∈ A)
    Q.image (primeExp X) = A ∧
    ((Q.prod id : ℕ) : ℝ) ≤ X ^ (mass A) := by
  classical
  intro Q
  have hQ : ∀ p ∈ Q, 0 < p := fun p hp => hP p (Finset.mem_filter.mp hp).1
  have he : Q.image (primeExp X) = A := by
    ext y
    constructor
    · intro hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hp).2
    · intro hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hA hy)
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hy⟩, rfl⟩
  refine ⟨he, ?_⟩
  have hh := primeExp_sum hX Q hQ
  rw [he] at hh
  exact (primeExp_le_iff hX (Finset.prod_pos hQ)).mp hh.symm.le

private theorem filter_eq_above_desc {P : Finset ℕ} {p : ℕ} :
    (P.filter (fun q => p ≤ q)).card ≥ 3 → (BuchstabSwitching.descPrimes P).getD 2 0 ≥ p := by
  classical
  let L := BuchstabSwitching.descPrimes P
  have hsort : L.SortedGT := Finset.sortedGT_sort P
  have hnd : L.Nodup := Finset.sort_nodup _ _
  intro hc
  have hcard : 3 ≤ P.card := hc.trans (Finset.card_filter_le _ _)
  have hlen : 2 < L.length := by simpa [L, BuchstabSwitching.descPrimes, Finset.length_sort] using (show 2 < P.card by omega)
  have hf : L.filter (fun q => decide (p ≤ q)) =
      BuchstabSwitching.descPrimes (P.filter (fun q => p ≤ q)) := by
    have hs := hsort.pairwise.filter (fun q => decide (p ≤ q))
    have ht : (L.filter (fun q => decide (p ≤ q))).toFinset = P.filter (fun q => p ≤ q) := by
      ext q
      simp [L, BuchstabSwitching.descPrimes]
    rw [← ht, BuchstabSwitching.descPrimes]
    exact ((List.toFinset_sort (r := (· ≥ ·)) (hnd.filter _)).mpr (hs.imp fun hab => hab.le)).symm
  rw [show (BuchstabSwitching.descPrimes P).getD 2 0 = L[2] from
    BuchstabSwitching.getD_eq_getElem hlen]
  by_contra! hh
  have hin : ∀ q ∈ L.filter (fun q => decide (p ≤ q)), q ∈ L.take 2 := by
    intro q hq
    have hqp := List.mem_filter.mp hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqp.1
    have hj2 : j < 2 := by
      by_contra! hj2
      have hget : L[j] ≤ L[2] := by
        rcases hj2.eq_or_lt with heq | hlt
        · subst j; exact le_rfl
        · exact (hsort.pairwise.rel_get_of_lt hlt).le
      exact hh.not_ge (hget.trans' (of_decide_eq_true hqp.2))
    exact List.mem_take_iff_getElem.mpr ⟨j, lt_min hj2 hj, rfl⟩
  have hl : (L.filter fun q => decide (p ≤ q)).length ≤ (L.take 2).length :=
    List.Nodup.length_le_of_subset (hnd.filter _) hin
  rw [hf, BuchstabSwitching.descPrimes, Finset.length_sort, List.length_take] at hl
  omega

theorem third_exp_below {X : ℝ} {P : Finset ℕ} {L : ℝ}
    (hX : 1 < X) (hP : ∀ p ∈ P, 0 < p) 
    (hs : ((BuchstabSwitching.descPrimes P).getD 2 0 : ℝ) < X ^ L) :
    ThirdBelow (P.image (primeExp X)) L := by
  classical
  intro x hx hc
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  rw [above_primeExp hX hP hp] at hc
  have hinj := (primeExp_strict hX).injOn.mono
    (show ((P.filter (fun q => p ≤ q)) : Set ℕ) ⊆ Set.Ioi 0 from
      fun y hy => hP y (Finset.mem_filter.mp hy).1)
  rw [Finset.card_image_of_injOn hinj] at hc
  have hh := filter_eq_above_desc hc
  exact primeExp_lt_of_lt hX (hP p hp) (lt_of_le_of_lt (by exact_mod_cast hh) hs)


/-- Actual admissible prime factors can be split into the three analytic columns. -/
theorem prime_partition {X t : ℝ} {D : ℕ} {i : Fin 160} {P : Finset ℕ}
    (hX : 1 < X) (hD : 2 ≤ D) (hDa : (D : ℝ) ≤ X ^ theta i)
    (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ p ∈ P, 0 < p) (hR : BuchstabSwitching.DPlus (D : ℝ) P)
    (hcut : i.val < 80 → ((BuchstabSwitching.descPrimes P).getD 2 0 : ℝ) < X ^ stop i) :
    ∃ (A B C : Finset ℕ) (q r s : ℝ), A ∪ (B ∪ C) = P ∧
      Disjoint A (B ∪ C) ∧ Disjoint B C ∧ AnalyticShape binSlack t q r s ∧
      ((A.prod id : ℕ) : ℝ) ≤ X ^ q ∧ ((B.prod id : ℕ) : ℝ) ≤ X ^ r ∧
      ((C.prod id : ℕ) : ℝ) ≤ X ^ s := by
  classical
  let M := P.image (primeExp X)
  obtain ⟨hpos, hm, hr⟩ := prime_rosser_support hX hD hDa hP hR
  have hsplit : ∃ A B C : Finset ℝ,
      A ∪ (B ∪ C) = M ∧ Disjoint A (B ∪ C) ∧ Disjoint B C ∧
        AnalyticShape binSlack t (mass A) (mass B) (mass C) := by
    rcases lt_or_ge i.val 80 with hi | hi
    · exact split_pruned ht₁ ht₂ hpos hr hm (third_exp_below hX hP (hcut hi)) hi
    · exact split_unpruned ht₁ ht₂ hpos hr hm hi
  obtain ⟨A, B, C, hU, hAB, hBC, hg⟩ := hsplit
  have hmA : A ⊆ M := fun x hx => hU ▸ Finset.mem_union_left _ hx
  have hmB : B ⊆ M := fun x hx => hU ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hx)
  have hmC : C ⊆ M := fun x hx => hU ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have ha := (finset_log_column hX hP A hmA).2
  have hb := (finset_log_column hX hP B hmB).2
  have hc := (finset_log_column hX hP C hmC).2
  refine ⟨P.filter (fun p => primeExp X p ∈ A), P.filter (fun p => primeExp X p ∈ B),
    P.filter (fun p => primeExp X p ∈ C), mass A, mass B, mass C,
    ?_, ?_, ?_, hg, ha, hb, hc⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hx | hx | hx) <;> exact hx.1
    · intro hx
      have hx' : primeExp X x ∈ A ∪ (B ∪ C) := by rw [hU]; exact Finset.mem_image_of_mem _ hx
      rcases Finset.mem_union.mp hx' with hA | hBC'
      · exact Or.inl ⟨hx, hA⟩
      rcases Finset.mem_union.mp hBC' with hB | hC
      · exact Or.inr (Or.inl ⟨hx, hB⟩)
      · exact Or.inr (Or.inr ⟨hx, hC⟩)
  · rw [Finset.disjoint_left] at hAB ⊢
    intro x hx hy
    have hx' := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hAB hx' (Finset.mem_union_left _ (Finset.mem_filter.mp hy).2)
    · exact hAB hx' (Finset.mem_union_right _ (Finset.mem_filter.mp hy).2)
  · rw [Finset.disjoint_left] at hBC ⊢
    exact fun x hx hy => hBC (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2


end TwinSwitch.Sieve

end PartSievePrimes

section PartSieveBoxes

open Finset Dyadic2k.RI
open scoped BigOperators

namespace TwinSwitch.Sieve
noncomputable section

/- The finite prime-coordinate convolution is adapted from the public
   WeakChen17693SmallFactorTail.RI.ComplexPrimeBox module. -/
open scoped Classical in
noncomputable def factorAtom (d : ℕ) (c : ℂ) : ArithmeticFunction ℂ where
  toFun n := if n=d ∧ n≠0 then c else 0
  map_zero' := by simp
theorem factor_atom_one : factorAtom 1 1=1 := by
  ext n; by_cases h : n=1
  · simp [h,factorAtom]
  · simp [factorAtom,h,ArithmeticFunction.one_apply_ne h]
open Finset in
theorem factor_atom_mul {d e : ℕ} (hd : 0<d) (he : 0<e) (c b : ℂ) :
    factorAtom d c*factorAtom e b=factorAtom (d*e) (c*b) := by
  classical
  ext n; rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a v => factorAtom d c a*factorAtom e b v)]
  by_cases h : n=d*e
  · subst n
    have hde := Nat.mul_pos hd he
    have hmem := Nat.mem_divisors.mpr ⟨dvd_mul_right d e,hde.ne'⟩
    rw [sum_eq_single_of_mem d hmem (fun a _ ha => by simp [factorAtom,ha])]
    simp [factorAtom,hd.ne',he.ne',hde.ne',Nat.mul_div_cancel_left _ hd]
  · apply Eq.trans _ (show (0:ℂ)=factorAtom (d*e) (c*b) n by simp [factorAtom,h])
    apply sum_eq_zero; intro a ha; by_cases had : a=d
    · subst a
      have hne : n/d≠e := by
        intro hh; apply h; rw [←hh,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      simp [factorAtom,hne]
    · simp [factorAtom,had]
open Finset in
theorem factor_atom_product {ι : Type*} (I : Finset ι) (p : ι → ℕ) (c : ι → ℂ)
    (hp : ∀ i∈I,0<p i) :
    (∏ i∈I,factorAtom (p i) (c i))=factorAtom (∏ i∈I,p i) (∏ i∈I,c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [factor_atom_one]
  | @insert i S h ih =>
    rw [prod_insert h,prod_insert h,prod_insert h,ih (fun j hj => hp j (mem_insert_of_mem hj))]
    exact factor_atom_mul (hp i (mem_insert_self ..)) (prod_pos (fun j hj => hp j (mem_insert_of_mem hj))) _ _
open Finset in
noncomputable def primeBoxFactor (S : Finset ℕ) (v : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ∑ p∈S,factorAtom p (v p)
theorem prime_box_value (S : Finset ℕ) (v : ℕ → ℂ) (n : ℕ) :
    primeBoxFactor S v n=if n∈S ∧ n≠0 then v n else 0 := by
  classical
  have hsum (T : Finset ℕ) : (∑ p∈T,factorAtom p (v p)) n=∑ p∈T,factorAtom p (v p) n := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, add_apply, ih]
  unfold primeBoxFactor; rw [hsum]; by_cases h : n∈S
  · rw [Finset.sum_eq_single_of_mem n h (fun a _ ha => by simp [factorAtom,Ne.symm ha])]
    simp [factorAtom,h]
  · rw [Finset.sum_eq_zero (fun a ha => by have hh : n≠a := fun e => h (e ▸ ha); simp [factorAtom,hh])]
    simp [h]
open Finset in
theorem prime_box_tensor {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset ℕ)
    (v : ι → ℕ → ℂ) (hp : ∀ i,∀ p∈S i,0<p) :
    (∏ i,primeBoxFactor (S i) (v i)) =
      ∑ x∈Fintype.piFinset S,factorAtom (∏ i,x i) (∏ i,v i (x i)) := by
  classical
  unfold primeBoxFactor; rw [prod_univ_sum]; apply sum_congr rfl; intro x hx
  exact factor_atom_product univ x (fun i => v i (x i)) (fun i _ => hp i (x i) (Fintype.mem_piFinset.mp hx i))

theorem box_factor_evaluation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (c : ι → ℕ → ℂ) (hp : ∀ i,∀ p∈S i,0 < p) (d : ℕ) :
    (∏ i,primeBoxFactor (S i) (c i)) d =
      ∑ x∈Fintype.piFinset S,(∏ i,c i (x i))*(if d=∏ i,x i then (1:ℂ) else 0) := by
  classical
  rw [prime_box_tensor S c hp]
  let A := fun x : ι → ℕ => factorAtom (∏ i,x i) (∏ i,c i (x i))
  have he (T : Finset (ι → ℕ)) : (∑ x∈T,A x) d=∑ x∈T,A x d := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih => rw [sum_insert hx, sum_insert hx, add_apply, ih]
  rw [show (∑ x∈Fintype.piFinset S,factorAtom (∏ i,x i) (∏ i,c i (x i))) d=∑ x∈Fintype.piFinset S,A x d from he _]
  apply sum_congr rfl; intro x hx
  have hprod : 0<∏ i,x i := prod_pos fun i _ => hp i (x i) (Fintype.mem_piFinset.mp hx i)
  by_cases h : d=∏ i,x i
  · simp [A,factorAtom,h,hprod.ne']
  · simp [A,factorAtom,h]


def coord (im : Bool) (z : ℂ) : ℝ := if im then z.im else z.re

private def scalar (ij : Bool × Bool) (z : ℂ) : ℝ :=
  match ij.1, ij.2 with
  | false, false => z.re
  | true, true => -z.re
  | _, _ => -z.im

private theorem real_part_product (w a b : ℂ) :
    (w * (a * b)).re = ∑ ij : Bool × Bool, scalar ij w * (coord ij.1 a * coord ij.2 b) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, scalar, coord,
    Bool.false_eq_true, ite_false, ite_true, Complex.mul_re, Complex.mul_im]
  ring

theorem coord_bound (im : Bool) (z : ℂ) : |coord im z| ≤ ‖z‖ := by
  cases im
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private theorem scalar_bound (ij : Bool × Bool) (z : ℂ) : |scalar ij z| ≤ ‖z‖ := by
  rcases ij with ⟨i,j⟩
  cases i <;> cases j <;> simp only [scalar, abs_neg]
  all_goals first | exact Complex.abs_re_le_norm z | exact Complex.abs_im_le_norm z

/-- Arbitrary analytic partitions of the prime box give genuinely independent modulus columns. -/
theorem three_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (factor : ι → ArithmeticFunction ℂ) (seed : ArithmeticFunction ℂ)
    (L R S : Finset ι) (hU : L ∪ (R ∪ S) = univ)
    (hLR : Disjoint L (R ∪ S)) (hRS : Disjoint R S) :
    seed * (∏ i, factor i) =
      (seed * ∏ i ∈ L, factor i) * (∏ i ∈ R, factor i) * (∏ i ∈ S, factor i) := by
  rw [← hU, prod_union hLR, prod_union hRS]
  ac_rfl

private theorem finset_convolution_support {ι : Type*} [DecidableEq ι]
    (factor : ι → ArithmeticFunction ℂ) (size : ι → ℕ) (L : Finset ι)
    (h : ∀ i n, size i < n → factor i n = 0) :
    ∀ n, (∏ i ∈ L, size i) < n → (∏ i ∈ L, factor i) n = 0 := by
  classical
  intro n hn
  have haux := convolution_mass_support L.toList size factor h n
  have hl : L.toList.Nodup := Finset.nodup_toList _
  simpa only [← List.prod_toFinset _ hl, Finset.toList_toFinset] using
    haux (by simpa only [← List.prod_toFinset _ hl, Finset.toList_toFinset] using hn)

private theorem finset_convolution_bound {ι : Type*} [DecidableEq ι]
    (factor : ι → ArithmeticFunction ℂ) (L : Finset ι)
    (h : ∀ i n, ‖factor i n‖ ≤ 1) (n : ℕ) :
    ‖(∏ i ∈ L, factor i) n‖ ≤ (n.divisors.card : ℝ) ^ L.card := by
  classical
  have hl : L.toList.Nodup := Finset.nodup_toList _
  simpa only [← List.prod_toFinset _ hl, Finset.toList_toFinset, Finset.length_toList] using
    convolution_box_norm_le_divisors_pow L.toList factor h n

private theorem convolution_prime_support {P : ℕ → Prop} {f g : ArithmeticFunction ℂ}
    (hf : ∀ n p, f n ≠ 0 → p.Prime → p ∣ n → P p)
    (hg : ∀ n p, g n ≠ 0 → p.Prime → p ∣ n → P p) :
    ∀ n p, (f*g) n ≠ 0 → p.Prime → p ∣ n → P p := by
  classical
  intro n p hn hp hpd
  by_contra hbad
  apply hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  have he := (Nat.mem_divisorsAntidiagonal.mp hab).1
  rw [← he] at hpd
  rcases hp.dvd_mul.mp hpd with ha | hb
  · have h0 : f ab.1 = 0 := by by_contra hh; exact hbad (hf _ _ hh hp ha)
    rw [h0, zero_mul]
  · have h0 : g ab.2 = 0 := by by_contra hh; exact hbad (hg _ _ hh hp hb)
    rw [h0, mul_zero]

private theorem finset_convolution_prime_support {ι : Type*} [DecidableEq ι]
    {P : ℕ → Prop} (factor : ι → ArithmeticFunction ℂ) (L : Finset ι)
    (h : ∀ i n p, factor i n ≠ 0 → p.Prime → p ∣ n → P p) :
    ∀ n p, (∏ i ∈ L, factor i) n ≠ 0 → p.Prime → p ∣ n → P p := by
  classical
  induction L using Finset.induction_on with
  | empty =>
      intro n p h0 hp hpd
      by_cases hn : n = 1
      · subst n; exact (hp.not_dvd_one hpd).elim
      · simp only [prod_empty, ArithmeticFunction.one_apply_ne hn, ne_eq, not_true_eq_false] at h0
  | insert i L hi ih =>
      rw [prod_insert hi]
      exact convolution_prime_support (h i) ih

/-- One Fourier-masked prime box, split into three fixed coordinate groups. -/
theorem masked_prime_box_trilinear {r k A B C u J : ℕ} [NeZero k]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Fin r → Finset ℕ) (T : κ → ℕ) (v : κ → Fin r → ℕ → ℕ) (size : Fin r → ℕ)
    (seed : ArithmeticFunction ℂ) (L R S : Finset (Fin r))
    (hU : L ∪ (R ∪ S) = univ) (hLR : Disjoint L (R ∪ S)) (hRS : Disjoint R S)
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ p ≤ size i)
    (hseed : ∀ n, u < n → seed n = 0) (hseedBound : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ) ^ J)
    (hl : u * (∏ i ∈ L, size i) ≤ A) (hr : (∏ i ∈ R, size i) ≤ B)
    (hs : (∏ i ∈ S, size i) ≤ C)
    (hT : ∀ j, T j + 1 < k)
    (hv : ∀ x ∈ Fintype.piFinset P, ∀ j, (∑ i, v j i (x i)) + 1 < k) :
    ∃ (W : (κ → ZMod k) → ℂ) (α β γ : (κ → ZMod k) → ArithmeticFunction ℂ),
      (∑ j, ‖W j‖) ≤ (3 + 2 * Real.log k) ^ Fintype.card κ ∧
      (∀ j n, ‖α j n‖ ≤ (n.divisors.card : ℝ) ^ (J + r + 1) ∧
        ‖β j n‖ ≤ (n.divisors.card : ℝ) ^ (J + r + 1) ∧
        ‖γ j n‖ ≤ (n.divisors.card : ℝ) ^ (J + r + 1)) ∧
      (∀ j n, (A < n → α j n = 0) ∧ (B < n → β j n = 0) ∧ (C < n → γ j n = 0)) ∧
      (∀ j n p, p.Prime → p ∣ n → (β j n ≠ 0 ∨ γ j n ≠ 0) → ∃ i, p ∈ P i) ∧
      ∀ n, (∑ d ∈ n.divisors, seed d * maskedPrimeBox P T v (n / d)) =
        ∑ j, W j * (α j * β j * γ j) n := by
  classical
  obtain ⟨W, hW, hmask⟩ := multiple_box_cuts (ι := Fin r) T hT
  let V (a : κ → ZMod k) (i : Fin r) (p : ℕ) := ∏ j, boxPhase (a j) (v j i p)
  let factor (a : κ → ZMod k) (i : Fin r) := primeBoxFactor (P i) (V a i)
  let G (a : κ → ZMod k) := ∏ i, factor a i
  have hnorm (a : κ → ZMod k) (i : Fin r) (n : ℕ) : ‖factor a i n‖ ≤ 1 := by
    unfold factor
    rw [prime_box_value]
    split <;> simp [V, norm_prod, boxPhase, ZMod.stdAddChar_apply]
  have hsupport (a : κ → ZMod k) (i : Fin r) (n : ℕ) (h : size i < n) : factor a i n = 0 := by
    unfold factor
    rw [prime_box_value, ite_eq_right (fun hn => h.not_ge (hP i n hn.1).2)]
  have hG (a : κ → ZMod k) (n : ℕ) :
      G a n = ∑ x ∈ Fintype.piFinset P,
        (∏ i, V a i (x i)) * (if n = ∏ i, x i then (1 : ℂ) else 0) :=
    box_factor_evaluation P (V a) (fun i p hp => (hP i p hp).1.pos) n
  have hbox (n : ℕ) : maskedPrimeBox P T v n = ∑ a, W a * G a n := by
    unfold maskedPrimeBox
    calc
      _ = ∑ x ∈ Fintype.piFinset P, (∑ a, W a * ∏ i, V a i (x i)) *
          (if n = ∏ i, x i then (1 : ℂ) else 0) := by
        apply sum_congr rfl
        intro x hx
        rw [hmask (fun j i => v j i (x i)) (hv x hx)]
      _ = _ := by
        simp_rw [hG]
        simp only [sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
  let α (a : κ → ZMod k) := seed * ∏ i ∈ L, factor a i
  let β (a : κ → ZMod k) := ∏ i ∈ R, factor a i
  let γ (a : κ → ZMod k) := ∏ i ∈ S, factor a i
  have hprod (a : κ → ZMod k) : seed * G a = α a * β a * γ a :=
    three_columns (factor a) seed L R S hU hLR hRS
  refine ⟨W, α, β, γ, hW, ?_, ?_, ?_, ?_⟩
  · intro a n
    by_cases hn : n = 0
    · subst n; simp
    have hcard : (1 : ℝ) ≤ n.divisors.card := by
      exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
    have hL := finset_convolution_bound (factor a) L (hnorm a)
    have hR := finset_convolution_bound (factor a) R (hnorm a) n
    have hS := finset_convolution_bound (factor a) S (hnorm a) n
    have hα := convolution_norm_le_divisors_pow hseedBound hL n
    have hCL : L.card ≤ r := Finset.card_le_univ L |>.trans_eq (Fintype.card_fin r)
    have hCR : R.card ≤ r := Finset.card_le_univ R |>.trans_eq (Fintype.card_fin r)
    have hCS : S.card ≤ r := Finset.card_le_univ S |>.trans_eq (Fintype.card_fin r)
    exact ⟨hα.trans (pow_le_pow_right₀ hcard (by omega)),
      hR.trans (pow_le_pow_right₀ hcard (by omega)), hS.trans (pow_le_pow_right₀ hcard (by omega))⟩
  · intro a n
    exact ⟨fun h => convolution_support_mul hseed
      (finset_convolution_support (factor a) size L (hsupport a)) (hl.trans_lt h),
      fun h => finset_convolution_support (factor a) size R (hsupport a) _ (hr.trans_lt h),
      fun h => finset_convolution_support (factor a) size S (hsupport a) _ (hs.trans_lt h)⟩
  · intro a n p hp hpd hneq
    have hp' (i : Fin r) (m k : ℕ) (hn : factor a i m ≠ 0) (hk : k.Prime) (hkd : k ∣ m) :
        ∃ j, k ∈ P j := by
      have hm : m ∈ P i := by
        by_contra h
        exact hn (by simp [factor, prime_box_value, h])
      have hkm := (hP i m hm).1.dvd_iff_eq hk.ne_one |>.mp hkd
      exact ⟨i, hkm ▸ hm⟩
    rcases hneq with hn | hn
    · exact finset_convolution_prime_support (factor a) R hp' n p hn hp hpd
    · exact finset_convolution_prime_support (factor a) S hp' n p hn hp hpd
  · intro n
    simp_rw [hbox, mul_sum, ← hprod, convolution_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    ring


theorem tensor_sum_swap {τ : Type*} [Fintype τ] (U V Z : Finset ℕ)
    (F : τ → ℕ → ℕ → ℕ → ℝ) :
    (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ Z, ∑ a, F a u v w) =
      ∑ a, ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ Z, F a u v w := by
  simp_rw [sum_comm (s := Z) (t := univ), sum_comm (s := V) (t := univ),
    sum_comm (s := U) (t := univ)]

/-- The signed real error of a complex tensor splits into four real tensors. -/
theorem real_tensor_error {ι : Type*} [Fintype ι]
    (W : ι → ℂ) (α : ι → ℕ → ℂ) (β : ι → ℕ → ℕ → ℂ) (E : ℕ → ℝ)
    (U V Z : Finset ℕ) (cost err : ℝ) (herr : 0 ≤ err)
    (hW : (∑ j, ‖W j‖) ≤ cost)
    (hE : ∀ (j : ι) (b c : Bool),
      |∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ Z, coord b (α j u) * coord c (β j v w) * E (u * v * w)| ≤ err) :
    |∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ Z,
      ((∑ j, W j * (α j u * β j v w)).re) * E (u * v * w)| ≤ 4 * cost * err := by
  classical
  have heq : (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ Z,
      ((∑ j, W j * (α j u * β j v w)).re) * E (u * v * w)) =
      ∑ j, ∑ ij : Bool × Bool, scalar ij (W j) *
        (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ Z,
          coord ij.1 (α j u) * coord ij.2 (β j v w) * E (u * v * w)) := by
    simp only [Complex.re_sum, real_part_product, sum_mul, mul_sum, mul_assoc]
    simpa only using (show
      (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ Z, ∑ j, ∑ ij : Bool × Bool,
        scalar ij (W j) * (coord ij.1 (α j u) * (coord ij.2 (β j v w) * E (u * (v * w))))) =
      (∑ j, ∑ ij : Bool × Bool, ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ Z,
        scalar ij (W j) * (coord ij.1 (α j u) * (coord ij.2 (β j v w) * E (u * (v * w))))) from by
      rw [tensor_sum_swap U V Z (fun j u v w => ∑ ij : Bool × Bool,
        scalar ij (W j) * (coord ij.1 (α j u) * (coord ij.2 (β j v w) * E (u * (v * w)))))]
      apply sum_congr rfl
      intro j _
      exact tensor_sum_swap U V Z (fun ij : Bool × Bool => fun u v w =>
        scalar ij (W j) * (coord ij.1 (α j u) * (coord ij.2 (β j v w) * E (u * (v * w))))))
  rw [heq]
  calc
    _ ≤ ∑ j, ∑ ij : Bool × Bool, |scalar ij (W j)| *
        |∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ Z,
          coord ij.1 (α j u) * coord ij.2 (β j v w) * E (u * v * w)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      simp_rw [← abs_mul]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ∑ _ij : Bool × Bool, ‖W j‖ * err := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro ij _
      exact mul_le_mul (scalar_bound ij (W j)) (hE j ij.1 ij.2) (abs_nonneg _) (norm_nonneg _)
    _ ≤ 4 * cost * err := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right hW herr]


/-- Apply the third-coordinate cutoff directly to the prime box. -/
def cutPrimeBox {r : ℕ} (P : Finset ℕ) (j : Fin r → ℕ) (cut : ℝ) (i : Fin r) : Finset ℕ :=
  (Dyadic2k.RI.primeBin P (j i)).filter fun p => i.val ≠ 2 ∨ (p : ℝ) < cut

private theorem cutBox_product_bound {r : ℕ} {P : Finset ℕ} {j : Fin r → ℕ} {cut : ℝ}
    {x : Fin r → ℕ} (hx : x ∈ Fintype.piFinset (cutPrimeBox P j cut))
    (hpos : ∀ p ∈ P, 0 < p) (S : Finset (Fin r)) :
    (∏ i ∈ S, binEnd (j i)) ≤ 2 ^ S.card * ∏ i ∈ S, x i := by
  have hx' (i : Fin r) := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx i)
  calc
    _ ≤ ∏ i ∈ S, 2 * x i := by
      apply Finset.prod_le_prod
      intro i _
      have hb := Finset.mem_filter.mp (hx' i).1
      have hxp := hpos _ hb.1
      have hj : Nat.log 2 (x i) = j i := hb.2
      unfold binEnd
      rw [← hj, pow_succ, mul_comm (2 ^ Nat.log 2 (x i))]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ hxp.ne')
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem legal_scale_shift {t q r s : ℝ}
    (h : AnalyticShape binSlack t q r s) :
    AnalyticShape (binSlack / 2) t (q + binSlack/100) (r + binSlack/100) (s + binSlack/100) := by
  have hδ : 0 < binSlack := by norm_num [binSlack]
  obtain ⟨hq, hr, hs, h₁, h₂, h₃, h₄⟩ := h
  constructor <;> linarith

private theorem column_cushion {X a : ℝ} {p B : ℕ}
    (hX : 1 < X) (hp : (p : ℝ) ≤ X ^ a) (hB : (B : ℝ) ≤ X ^ (binSlack / 100)) :
    B * p ≤ ⌊X ^ (a + binSlack / 100)⌋₊ := by
  apply Nat.le_floor
  push_cast
  rw [Real.rpow_add (by positivity : 0 < X)]
  simpa only [mul_comm] using mul_le_mul hB hp (Nat.cast_nonneg _) (by positivity)

private theorem desc_tuple_getD {r : ℕ} {x : Fin r → ℕ}
    (hx : StrictAnti x) (j : ℕ) :
    (BuchstabSwitching.descPrimes (tuplePrimes x)).getD j 0 =
      if hj : j < r then x ⟨j,hj⟩ else 0 := by
  classical
  have hlist : (List.ofFn x).toFinset = tuplePrimes x := by
    ext p
    simp [tuplePrimes, List.mem_ofFn]
  have hnd : (List.ofFn x).Nodup := List.nodup_ofFn.mpr hx.injective
  have hs : (List.ofFn x).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa only [List.getElem_ofFn] using (hx (show (⟨i, by simpa using hi⟩ : Fin r) <
      (⟨j, by simpa using hj⟩ : Fin r) from hij)).le
  have hdesc := (List.toFinset_sort (r := (· ≥ ·)) hnd).mpr hs
  rw [hlist] at hdesc
  unfold BuchstabSwitching.descPrimes
  rw [hdesc]
  by_cases hj : j < r
  · rw [dite_eq_left hj, BuchstabSwitching.getD_eq_getElem (by simpa using hj), List.getElem_ofFn]
  · rw [dite_eq_right hj]
    simp [List.getD, hj]

/-- A nonvanishing pruned box fits the analytic ranges with the seed and box-rounding slack. -/
theorem cut_box_ranges {r D seedSize : ℕ} {X t cut : ℝ} {i : Fin 160}
    {P : Finset ℕ} {j : Fin r → ℕ} {x : Fin r → ℕ}
    (hX : 1 < X) (hD : 2 ≤ D) (hDa : (D : ℝ) ≤ X ^ theta i)
    (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ p ∈ P, p.Prime) (hx : x ∈ Fintype.piFinset (cutPrimeBox P j cut))
    (hxlegal : tupleRosserCut D true x)
    (hcut : i.val < 80 → cut ≤ X ^ stop i)
    (hseed : ((seedSize * 2^r : ℕ) : ℝ) ≤ X ^ (binSlack/100)) (hseedpos : 1 ≤ seedSize) :
    ∃ (L R S : Finset (Fin r)) (q a b : ℝ),
      L ∪ (R ∪ S) = univ ∧ Disjoint L (R ∪ S) ∧ Disjoint R S ∧
      AnalyticShape (binSlack/2) t q a b ∧
      seedSize * (∏ v ∈ L, binEnd (j v)) ≤ ⌊X^q⌋₊ ∧
      (∏ v ∈ R, binEnd (j v)) ≤ ⌊X^a⌋₊ ∧
      (∏ v ∈ S, binEnd (j v)) ≤ ⌊X^b⌋₊ := by
  classical
  have hm (k : Fin r) : x k ∈ P :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx k)).1).1
  have hp (k : Fin r) : (x k).Prime := hP _ (hm k)
  have hPP : ∀ p ∈ tuplePrimes x, 0 < p := by
    intro p h
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    exact (hp k).pos
  have hDP : BuchstabSwitching.DPlus (D : ℝ) (tuplePrimes x) := by
    apply (WeakChen17693.DPlus_iff_upperRosser D hD _).mpr
    have hh := (tuple_rosser_admissibility true hxlegal.1 hp).mp hxlegal
    simpa only [tuplePrimes, Finset.prod_image hxlegal.1.injective.injOn, id_eq, ite_true] using hh
  have hct (hi : i.val < 80) :
      ((BuchstabSwitching.descPrimes (tuplePrimes x)).getD 2 0 : ℝ) < X ^ stop i := by
    rw [desc_tuple_getD hxlegal.1]
    split
    · rename_i hj
      have hw := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx ⟨2,hj⟩)).2
      exact (hw.resolve_left (by simp)).trans_le (hcut hi)
    · push_cast
      positivity
  obtain ⟨A, B, C, q, a, b, hU, hLR, hRS, hshape, hA, hB, hC⟩ :=
    prime_partition hX hD hDa ht₁ ht₂ hPP hDP hct
  let L := univ.filter fun k => x k ∈ A
  let R := univ.filter fun k => x k ∈ B
  let S := univ.filter fun k => x k ∈ C
  have hL : L.image x = A := by
    ext p
    simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hp'
      have hh : p ∈ tuplePrimes x := hU ▸ Finset.mem_union_left _ hp'
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨k, hp', rfl⟩
  have hR : R.image x = B := by
    ext p
    simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hp'
      have hh : p ∈ tuplePrimes x := hU ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hp')
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨k, hp', rfl⟩
  have hS : S.image x = C := by
    ext p
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hp'
      have hh : p ∈ tuplePrimes x := hU ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hp')
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨k, hp', rfl⟩
  have hPprod (D₀ : Finset (Fin r)) : ((∏ v ∈ D₀, x v : ℕ) : ℝ) =
      (((D₀.image x).prod id : ℕ) : ℝ) := by
    rw [Finset.prod_image hxlegal.1.injective.injOn]
    rfl
  have hbound (I : Finset (Fin r)) :
      (∏ v ∈ I, binEnd (j v)) ≤ 2^r * ∏ v ∈ I, x v := by
    refine (cutBox_product_bound hx (fun _ h => (hP _ h).pos) I).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by
      simpa using Finset.card_le_univ I))
  have hseed' : (((2^r : ℕ)) : ℝ) ≤ X ^ (binSlack / 100) := by
    exact le_trans (by exact_mod_cast Nat.le_mul_of_pos_left (2^r) (by omega : 0 < seedSize)) hseed
  refine ⟨L,R,S,q+binSlack/100,a+binSlack/100,b+binSlack/100, ?_, ?_, ?_,
    legal_scale_shift hshape, ?_, ?_, ?_⟩
  · ext k
    have hk : x k ∈ A ∪ (B ∪ C) := hU.symm ▸ Finset.mem_image_of_mem x (mem_univ k)
    simpa [L, R, S] using hk
  · rw [Finset.disjoint_left] at hLR ⊢
    intro k hk hh
    rcases Finset.mem_union.mp hh with hk' | hk'
    · exact hLR (Finset.mem_filter.mp hk).2 (Finset.mem_union_left _ (Finset.mem_filter.mp hk').2)
    · exact hLR (Finset.mem_filter.mp hk).2 (Finset.mem_union_right _ (Finset.mem_filter.mp hk').2)
  · rw [Finset.disjoint_left] at hRS ⊢
    exact fun k hk hk' => hRS (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hk').2
  · refine (Nat.mul_le_mul_left seedSize (hbound L)).trans ?_
    rw [← mul_assoc]
    exact column_cushion hX (by rw [hPprod, hL]; exact hA) hseed
  · exact (hbound R).trans (column_cushion hX (by rw [hPprod, hR]; exact hB) hseed')
  · exact (hbound S).trans (column_cushion hX (by rw [hPprod, hS]; exact hC) hseed')


open scoped Classical in
/-- The exact truncated Rosser coefficient on a prime box before sign. -/
def prunedBoxCount {r : ℕ} (P : Finset ℕ) (j : Fin r → ℕ) (D : ℕ) (cut : ℝ) (n : ℕ) : ℂ :=
  ∑ x ∈ Fintype.piFinset (cutPrimeBox P j cut),
    if tupleRosserCut D true x ∧ (∏ i, x i) = n then 1 else 0

private theorem prunedBox_exact {r X D : ℕ} {P : Finset ℕ} (j : Fin r → ℕ) (cut : ℝ)
    (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X) (hP : ∀ p ∈ P, 0 < p ∧ p ≤ X) (n : ℕ) :
    prunedBoxCount P j D cut n = maskedPrimeBox (cutPrimeBox P j cut)
      (rowCutoff X D (rosserGridScale X r)) (rowCoordinate X (rosserGridScale X r) true) n := by
  classical
  unfold prunedBoxCount maskedPrimeBox
  apply Finset.sum_congr rfl
  intro x hx
  have hxm (i : Fin r) : x i ∈ P :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).1
  have hgrid : (r + 4) * D ≤ rosserGridScale X r := by unfold rosserGridScale; gcongr; omega
  have he := rosser_rows_iff (by omega : 0 < X) hD hgrid true x (fun k => hP _ (hxm k))
  by_cases hcut : tupleRosserCut D true x
  · rw [prod_eq_one (fun k _ => ite_eq_left (he.mp hcut k)), one_mul]
    by_cases hn : n = ∏ i, x i <;> simp [hcut, hn, eq_comm]
  · obtain ⟨k, hk⟩ := not_forall.mp (fun hs => hcut (he.mpr hs))
    rw [prod_eq_zero (mem_univ k) (ite_eq_right hk), zero_mul]
    simp [hcut]

/-- Supported boxes have independent factorization before taking the analytic remainder. -/
theorem pruned_box_complex {r X D seedSize K : ℕ} {P : Finset ℕ} (j : Fin r → ℕ)
    {t cut : ℝ} {i : Fin 160} (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X)
    (hDa : (D : ℝ) ≤ (X : ℝ)^theta i) (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X)
    (hcut : i.val < 80 → cut ≤ (X : ℝ)^stop i)
    (hseedSize : ((seedSize * 2^r : ℕ) : ℝ) ≤ (X : ℝ)^(binSlack/100)) (hseedpos : 1 ≤ seedSize)
    (hbox : ∃ x ∈ Fintype.piFinset (cutPrimeBox P j cut), tupleRosserCut D true x)
    (seed : ArithmeticFunction ℂ) (hseed : ∀ n, seedSize < n → seed n = 0)
    (hseedBound : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ)^K) :
    let Ω := RosserRow r → ZMod (rosserGridModulus X r)
    ∃ (q a b : ℝ) (W : Ω → ℂ) (α β γ : Ω → ArithmeticFunction ℂ),
      AnalyticShape (binSlack/2) t q a b ∧
      (∑ j, ‖W j‖) ≤ (3 + 2 * Real.log (rosserGridModulus X r)) ^ Fintype.card (RosserRow r) ∧
      (∀ j n, ‖α j n‖ ≤ (n.divisors.card : ℝ) ^ (K + r + 1) ∧
        ‖β j n‖ ≤ (n.divisors.card : ℝ) ^ (K + r + 1) ∧
        ‖γ j n‖ ≤ (n.divisors.card : ℝ) ^ (K + r + 1)) ∧
      (∀ j n, (⌊(X : ℝ)^q⌋₊ < n → α j n = 0) ∧
        (⌊(X : ℝ)^a⌋₊ < n → β j n = 0) ∧ (⌊(X : ℝ)^b⌋₊ < n → γ j n = 0)) ∧
      (∀ j n p, p.Prime → p ∣ n → (β j n ≠ 0 ∨ γ j n ≠ 0) → p ∈ P) ∧
      ∀ n, (∑ d ∈ n.divisors, seed d * prunedBoxCount P j D cut (n / d)) =
        ∑ j, W j * (α j * β j * γ j) n := by
  classical
  intro Ω
  obtain ⟨x, hx, hxlegal⟩ := hbox
  obtain ⟨L, R, S, q, a, b, hU, hLR, hRS, hshape, hl, hr, hs⟩ :=
    cut_box_ranges (by exact_mod_cast hX) hD hDa ht₁ ht₂ (fun p hp => (hP p hp).1)
      hx hxlegal hcut hseedSize hseedpos
  let U := rosserGridScale X r
  have hgrid := rosser_grid_size (r := r) hX hD hDX true
  have hP₀ (i : Fin r) (p : ℕ) (hp : p ∈ cutPrimeBox P j cut i) : p.Prime ∧ p ≤ X :=
    hP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hB (i : Fin r) (p : ℕ) (hp : p ∈ cutPrimeBox P j cut i) : p.Prime ∧ p ≤ binEnd (j i) := by
    refine ⟨(hP₀ i p hp).1, ?_⟩
    have hb : Nat.log 2 p = j i := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    unfold binEnd
    rw [← hb]
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p).le
  obtain ⟨W, α, β, γ, hw, hbound, hsupport, hrough, heq⟩ :=
    masked_prime_box_trilinear (cutPrimeBox P j cut) (rowCutoff X D U) (rowCoordinate X U true)
      (fun i => binEnd (j i)) seed L R S hU hLR hRS hB hseed hseedBound hl hr hs hgrid.1
      (fun y hy => hgrid.2 y (fun v =>
        let h := hP₀ v (y v) (Fintype.mem_piFinset.mp hy v)
        ⟨h.1.pos, h.2⟩))
  refine ⟨q, a, b, W, α, β, γ, hshape, hw, hbound, hsupport, ?_, ?_⟩
  · intro k n p hp hpd hn
    obtain ⟨i, hi⟩ := hrough k n p hp hpd hn
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  · intro n
    simp only [prunedBox_exact j cut hX hD hDX (fun p hp => ⟨(hP p hp).1.pos, (hP p hp).2⟩)]
    exact heq n


/-- The sieve support within one degree, before collecting its dyadic boxes. -/
def degreePrimeSets {r : ℕ} (P : Finset ℕ) (cut : ℝ) (i : Fin r) : Finset ℕ :=
  P.filter fun p => i.val ≠ 2 ∨ (p : ℝ) < cut

open scoped Classical in
def prunedDegreeCount (P : Finset ℕ) (r D : ℕ) (cut : ℝ) (n : ℕ) : ℂ :=
  ∑ x ∈ Fintype.piFinset (degreePrimeSets (r := r) P cut),
    if tupleRosserCut D true x ∧ (∏ i, x i) = n then 1 else 0

open scoped Classical in
def cutBoxProfiles (P : Finset ℕ) (X r D : ℕ) (cut : ℝ) :=
  (Fintype.piFinset (fun _ : Fin r => range (Nat.log 2 X+1))).filter
    (fun j => ∃ x ∈ Fintype.piFinset (cutPrimeBox P j cut), tupleRosserCut D true x)

theorem cutBox_card (P : Finset ℕ) (X r D : ℕ) (cut : ℝ) :
    (cutBoxProfiles P X r D cut).card ≤ (Nat.log 2 X + 1)^r := by
  classical
  unfold cutBoxProfiles
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_piFinset, prod_const])

theorem pruned_group_by_boxes (P : Finset ℕ) (X r D n : ℕ) (cut : ℝ)
    (hp : ∀ p ∈ P, p ≤ X) :
    prunedDegreeCount P r D cut n = ∑ j ∈ cutBoxProfiles P X r D cut, prunedBoxCount P j D cut n := by
  classical
  let S := Fintype.piFinset (degreePrimeSets (r := r) P cut)
  let J := Fintype.piFinset (fun _ : Fin r => range (Nat.log 2 X+1))
  let tag := fun (x : Fin r → ℕ) i => Nat.log 2 (x i)
  let A := fun (x : Fin r → ℕ) => if tupleRosserCut D true x ∧ (∏ i,x i)=n then (1:ℂ) else 0
  have hm (x : Fin r → ℕ) (hx : x ∈ S) : tag x ∈ J := Fintype.mem_piFinset.mpr fun i =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hp _ (Finset.mem_filter.mp
      (Fintype.mem_piFinset.mp hx i)).1)))
  have hf (j : Fin r → ℕ) : S.filter (fun x => tag x=j)=Fintype.piFinset (cutPrimeBox P j cut) := by
    ext x
    simp only [Finset.mem_filter, S, Fintype.mem_piFinset, cutPrimeBox, degreePrimeSets, Dyadic2k.RI.primeBin]
    constructor
    · rintro ⟨h, he⟩ i
      exact ⟨⟨(h i).1, congrFun he i⟩, (h i).2⟩
    · intro h
      exact ⟨fun i => ⟨(h i).1.1, (h i).2⟩, funext fun i => (h i).1.2⟩
  change (∑ x ∈ S, A x) = _
  rw [← sum_fiberwise_of_maps_to hm A]
  calc
    _ = ∑ j ∈ J, prunedBoxCount P j D cut n := by
      apply sum_congr rfl
      intro j _
      rw [hf]
      rfl
    _ = _ := by
      symm
      apply sum_subset (filter_subset ..)
      intro j hj hnot
      unfold prunedBoxCount
      apply sum_eq_zero
      intro x hx
      exact ite_eq_right (fun h => hnot (mem_filter.mpr ⟨hj,x,hx,h.1⟩))


open scoped Classical in
def prunedArithmetic (P : Finset ℕ) (D : ℕ) (cut : ℝ) : ArithmeticFunction ℝ where
  toFun n := if ((BuchstabSwitching.descPrimes n.primeFactors).getD 2 0 : ℝ) < cut then
    mainRosser P D true n else 0
  map_zero' := by simp [mainRosser, upperRosserWeight]

private theorem cutPrimeSet_iff {P : Finset ℕ} {r : ℕ} {x : Fin r → ℕ} {cut : ℝ}
    (hx : StrictAnti x) (hcut : 0 < cut) (hmem : ∀ k, x k ∈ P) :
    x ∈ Fintype.piFinset (degreePrimeSets P cut) ↔
      ((BuchstabSwitching.descPrimes (tuplePrimes x)).getD 2 0 : ℝ) < cut := by
  classical
  rw [desc_tuple_getD hx]
  by_cases hr : 2 < r
  · rw [dite_eq_left hr]
    constructor
    · intro h
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h ⟨2,hr⟩)).2.resolve_left (by simp)
    · intro h
      apply Fintype.mem_piFinset.mpr
      intro k
      refine Finset.mem_filter.mpr ⟨hmem k, ?_⟩
      by_cases he : k.val = 2
      · right
        have hk : k = ⟨2,hr⟩ := Fin.ext he
        simpa only [hk] using h
      · exact Or.inl he
  · rw [dite_eq_right hr, Nat.cast_zero]
    exact ⟨fun _ => hcut, fun _ => Fintype.mem_piFinset.mpr fun k =>
      Finset.mem_filter.mpr ⟨hmem k, Or.inl (fun he => hr (he ▸ k.isLt))⟩⟩

theorem pruned_degree_exact (r D n : ℕ) (P : Finset ℕ) (cut : ℝ)
    (hp : ∀ p ∈ P, p.Prime) (hcut : 0 < cut) :
    (if n.primeFactors.card = r then prunedArithmetic P D cut n else 0) =
      (-1 : ℝ)^r * (prunedDegreeCount P r D cut n).re := by
  classical
  let S := Fintype.piFinset (degreePrimeSets (r := r) P cut)
  have hX (x : Fin r → ℕ) (hx : x ∈ S) (he : tupleRosserCut D true x ∧ (∏ i, x i) = n) :
      rosserPermitted P D true n ∧ n.primeFactors.card = r ∧
        ((BuchstabSwitching.descPrimes n.primeFactors).getD 2 0 : ℝ) < cut ∧
        ∀ i, x i ∈ n.primeFactors := by
    have hm (i : Fin r) : x i ∈ P := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
    have h := he.2 ▸ legal_tuple_properties hp hm he.1
    have heq := (tuple_primes_facts he.1.1 (fun i => hp _ (hm i))).1
    rw [he.2] at heq
    exact ⟨h.1, h.2.1, heq ▸ (cutPrimeSet_iff he.1.1 hcut hm).mp hx, h.2.2⟩
  by_cases h : rosserPermitted P D true n ∧ n.primeFactors.card = r ∧
      ((BuchstabSwitching.descPrimes n.primeFactors).getD 2 0 : ℝ) < cut
  · obtain ⟨x, hx, hleg, he⟩ := permitted_tuple_exists hp h.1 h.2.1
    have heq := (tuple_primes_facts hleg.1 (fun i => hp _ (hx i))).1
    rw [he] at heq
    have hxm : x ∈ S := (cutPrimeSet_iff hleg.1 hcut hx).mpr (heq ▸ h.2.2)
    have hu (y : Fin r → ℕ) (hy : y ∈ S) (hh : tupleRosserCut D true y ∧ (∏ i, y i) = n) : y = x := by
      rw [descending_tuple_unique hh.1.1 h.2.1 (hX y hy hh).2.2.2,
        descending_tuple_unique hleg.1 h.2.1 (hX x hxm ⟨hleg, he⟩).2.2.2]
    unfold prunedDegreeCount
    change _ = (-1 : ℝ)^r * Complex.re (∑ y ∈ S, if tupleRosserCut D true y ∧ (∏ j, y j) = n then 1 else 0)
    rw [sum_eq_single_of_mem x hxm (fun y hy hne => ite_eq_right (fun hh => hne (hu y hy hh)))]
    simp only [h.2.1, prunedArithmetic,
      ArithmeticFunction.coe_mk, ite_eq_left h.2.2, hleg, he, and_true, ite_true, Complex.one_re, mul_one]
    rw [rosser_signed_indicator, ite_eq_left h.1, h.2.1]
  · have hz (x : Fin r → ℕ) (hx : x ∈ S) : ¬(tupleRosserCut D true x ∧ (∏ i, x i) = n) := by
      intro hh
      have hh' := hX x hx hh
      exact h ⟨hh'.1, hh'.2.1, hh'.2.2.1⟩
    unfold prunedDegreeCount
    change _ = (-1 : ℝ)^r * Complex.re (∑ y ∈ S, if tupleRosserCut D true y ∧ (∏ j, y j) = n then 1 else 0)
    rw [sum_eq_zero (fun x hx => ite_eq_right (hz x hx)), Complex.zero_re, mul_zero]
    by_cases he : n.primeFactors.card = r
    · by_cases hc : ((BuchstabSwitching.descPrimes n.primeFactors).getD 2 0 : ℝ) < cut
      · simp only [he, prunedArithmetic, ArithmeticFunction.coe_mk, hc, ite_eq_left, rosser_signed_indicator]
        rw [ite_eq_right (fun hh => h ⟨hh,he,hc⟩)]
      · rw [ite_eq_left he]
        change (if ((BuchstabSwitching.descPrimes n.primeFactors).getD 2 0 : ℝ) < cut then
          mainRosser P D true n else 0) = 0
        rw [ite_eq_right hc]
    · simp [he]


theorem pruned_rank_sum {X D R : ℕ} {u : ℝ} (hu : 0 < u)
    (hX : 1 < X) (hD : D ≤ X) (hR : ⌈1 / u⌉₊ ≤ R)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (X : ℝ)^u ≤ (p : ℝ))
    (cut : ℝ) (hcut : 0 < cut) (n : ℕ) :
    prunedArithmetic P D cut n =
      ∑ r : Fin (R+1), (-1 : ℝ)^r.val * (prunedDegreeCount P r.val D cut n).re := by
  classical
  let f (r : ℕ) := (-1 : ℝ)^r * (prunedDegreeCount P r D cut n).re
  change _ = ∑ r : Fin (R+1), f r.val
  rw [Fin.sum_univ_eq_sum_range f]
  simp_rw [f, ← pruned_degree_exact _ _ _ _ _ (fun p hp => (hP p hp).1) hcut]
  by_cases hn : prunedArithmetic P D cut n = 0
  · simp only [hn, ite_self, sum_const_zero]
  have hn' : rosserPermitted P D true n := by
    change (if ((BuchstabSwitching.descPrimes n.primeFactors).getD 2 0 : ℝ) < cut
      then mainRosser P D true n else 0) ≠ 0 at hn
    rw [rosser_signed_indicator] at hn
    by_contra h
    simp only [h, ite_false, ite_self, ne_eq, not_true_eq_false] at hn
  obtain ⟨x, hx, htx, _⟩ := permitted_tuple_exists (fun p hp => (hP p hp).1) hn' rfl
  have hcard := (rosser_tuple_rank_le hu hX hD (fun i => (hP _ (hx i)).2) htx).trans hR
  rw [sum_eq_single_of_mem n.primeFactors.card (mem_range.mpr (by omega))]
  · simp
  · exact fun r _ hr => ite_eq_right (fun he => hr he.symm)

theorem prunedBox_eq_zero {D r : ℕ} {P : Finset ℕ} {j : Fin r → ℕ} {cut : ℝ}
    {n : ℕ} (hn : D ≤ n) : prunedBoxCount P j D cut n = 0 := by
  classical
  unfold prunedBoxCount
  apply Finset.sum_eq_zero
  intro x _
  apply ite_eq_right
  rintro ⟨hlegal, rfl⟩
  exact hn.not_gt hlegal.2.1

end
end TwinSwitch.Sieve

end PartSieveBoxes
