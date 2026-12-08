import Mathlib
import Conjectures.Erdos.P731.Final

/-
Task L-erdos-p731 (Erdos Problem 731) - Proof.
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, adapted to compiler 4.36.0,
and proved the target theorem Conjectures.Erdos.P731 from
Erdos731.global_density_tight_unconditional.
-/

namespace Erdos731.P731Target

open Filter Topology Classical Erdos731
open scoped BigOperators

lemma tendsto_ncard_Icc_of_upperDensity_eq_zero {E : Set ℕ}
    (hE : upperDensity E = 0) :
    Tendsto (fun N : ℕ => ((E ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (nhds 0) := by
  classical
  unfold upperDensity at hE
  set u : ℕ → ℝ := fun N => ((E ∩ Set.Icc 1 N).ncard : ℝ) / N
  have hle : Filter.limsup u atTop ≤ 0 := hE.le
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_le atTop (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop u := by
    refine isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall (fun N => ?_))
    have h1 : (E ∩ Set.Icc 1 N).ncard ≤ N := by
      calc (E ∩ Set.Icc 1 N).ncard ≤ (Set.Icc 1 N).ncard :=
            Set.ncard_le_ncard Set.inter_subset_right
        _ = N := by simp
    by_cases hN : N = 0
    · subst hN; simp [u]
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN)]
      exact_mod_cast h1
  rw [Filter.limsup_le_iff hcob hbdd] at hle
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with N
    exact lt_of_lt_of_le ha (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro b hb
    exact hle b hb

lemma ncard_inter_Icc_eq_card_filter (E : Set ℕ) (x : ℕ) :
    (E ∩ Set.Icc 1 x).ncard = ((Finset.Icc 1 x).filter (fun n => n ∈ E)).card := by
  classical
  have hfin : (E ∩ Set.Icc 1 x).Finite := (Set.finite_Icc 1 x).inter_of_right E
  rw [Set.ncard_eq_toFinset_card _ hfin]
  congr 1
  ext n
  simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_Icc,
    Set.mem_inter_iff, Set.mem_Icc]
  tauto

lemma card_filter_range_le (E : Set ℕ) (x : ℕ) :
    ((Finset.range x).filter (fun n => n ∈ E)).card ≤
      ((Finset.Icc 1 x).filter (fun n => n ∈ E)).card + 1 := by
  classical
  have hsub : (Finset.range x).filter (fun n => n ∈ E) ⊆
      insert 0 ((Finset.Icc 1 x).filter (fun n => n ∈ E)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
  calc ((Finset.range x).filter (fun n => n ∈ E)).card
      ≤ (insert 0 ((Finset.Icc 1 x).filter (fun n => n ∈ E))).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 x).filter (fun n => n ∈ E)).card + 1 :=
        Finset.card_insert_le _ _

lemma tendsto_range_card_of_upperDensity_eq_zero {E : Set ℕ}
    (hE : upperDensity E = 0) :
    Tendsto (fun x : ℕ => (((Finset.range x).filter (fun n => n ∈ E)).card : ℝ) / x)
      atTop (nhds 0) := by
  classical
  have hIcc := tendsto_ncard_Icc_of_upperDensity_eq_zero hE
  have hbound : Tendsto
      (fun x : ℕ => ((E ∩ Set.Icc 1 x).ncard : ℝ) / x + 1 / x) atTop (nhds 0) := by
    simpa using hIcc.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine squeeze_zero (fun x => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun x => ?_) hbound
  have hle := card_filter_range_le E x
  have hncard := ncard_inter_Icc_eq_card_filter E x
  have hcast : (((Finset.range x).filter (fun n => n ∈ E)).card : ℝ) ≤
      ((E ∩ Set.Icc 1 x).ncard : ℝ) + 1 := by
    rw [hncard]
    exact_mod_cast hle
  calc (((Finset.range x).filter (fun n => n ∈ E)).card : ℝ) / x
      ≤ (((E ∩ Set.Icc 1 x).ncard : ℝ) + 1) / x := by
        exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg x)
    _ = ((E ∩ Set.Icc 1 x).ncard : ℝ) / x + 1 / x := by ring

lemma tendsto_range_card_compl_of_upperDensity_eq_zero {E : Set ℕ}
    (hE : upperDensity E = 0) :
    Tendsto (fun x : ℕ => (((Finset.range x).filter (fun n => n ∉ E)).card : ℝ) / x)
      atTop (nhds 1) := by
  classical
  have hu := tendsto_range_card_of_upperDensity_eq_zero hE
  have hmain : Tendsto (fun x : ℕ => 1 - (((Finset.range x).filter (fun n => n ∈ E)).card : ℝ) / x)
      atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hu
  rw [sub_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with x hx
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range x) (p := fun n => n ∈ E)
  rw [Finset.card_range] at hsplit
  have hC : ((Finset.range x).filter (fun n => n ∉ E)).card
      = x - ((Finset.range x).filter (fun n => n ∈ E)).card := by omega
  rw [hC]
  have hAx : ((Finset.range x).filter (fun n => n ∈ E)).card ≤ x := by
    simpa using Finset.card_filter_le (Finset.range x) (fun n => n ∈ E)
  have hx' : (x : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hAx]
  rw [sub_div, div_self hx']

lemma density_remainder_tendsto (C : ℝ) :
    Tendsto (fun n : ℕ => ((1 / 4 : ℝ) * Real.log (Real.log n) + C) /
      Real.sqrt (Real.log n)) atTop (nhds 0) := by
  have hx : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
    (Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hₓ
      exact fun heq => (Real.rpow_pos_of_pos (by linarith) _).ne' heq |>.elim)).mp
      (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ)))
  have hs : Tendsto Real.sqrt atTop atTop := by
    convert tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 1
    funext x
    exact Real.sqrt_eq_rpow x
  have h₁ := (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hl
  have h₂ := (tendsto_const_nhds (x := C)).div_atTop hs
  simpa only [Real.sqrt_eq_rpow, add_div, mul_div_assoc, mul_zero, zero_add, Function.comp_def] using
    (h₁.add h₂).comp hx

set_option maxHeartbeats 1200000 in
lemma density_limit_of_tight
    (ht : Odens (fun n => Real.log (A n) - Real.sqrt (cval * Real.log n)
      - (1 / 4) * Real.log (Real.log n))) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun x : ℕ => (((Finset.range x).filter
        (fun n => |Real.log (A n : ℝ) / Real.sqrt (Real.log n) - Real.sqrt cval| < ε)).card : ℝ) / x)
        atTop (nhds 1) := by
  intro ε hε
  let R : ℕ → ℝ := fun n => Real.log (A n) - Real.sqrt (cval * Real.log n)
      - (1 / 4) * Real.log (Real.log n)
  let E : Set ℕ := {n | ε ≤ |Real.log (A n : ℝ) / Real.sqrt (Real.log n) - Real.sqrt cval|}
  have hc : 0 < cval := Real.log_pos (by norm_num)
  have hE : upperDensity E = 0 := by
    apply le_antisymm _ (upperDensity_nonneg E)
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hSmall : ∀ᶠ C : ℝ in atTop, upperDensity {n | C < |R n|} < η :=
      ht.eventually (gt_mem_nhds hη)
    obtain ⟨C, hC, _⟩ := (hSmall.and (eventually_ge_atTop (0 : ℝ))).exists
    have hRem := (density_remainder_tendsto C).eventually (gt_mem_nhds hε)
    have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hRem.and (hLog.eventually_ge_atTop 1))
    have hSub : E ⊆ {n | C < |R n|} ∪ Set.Iio N := by
      intro n hn
      by_cases hcut : n < N
      · exact Or.inr hcut
      · left
        by_contra hnot
        have hR : |R n| ≤ C := le_of_not_gt hnot
        obtain ⟨hrem, hlog⟩ := hN n (le_of_not_gt hcut)
        have hpos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.2 (by linarith)
        have hcorr : 0 ≤ (1 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) :=
          mul_nonneg (by norm_num) (Real.log_nonneg hlog)
        have hidentity : Real.log (A n : ℝ) / Real.sqrt (Real.log n) - Real.sqrt cval =
            (R n + (1 / 4) * Real.log (Real.log n)) / Real.sqrt (Real.log n) := by
          dsimp only [R]
          rw [Real.sqrt_mul hc.le]
          field_simp [hpos.ne']; ring
        change ε ≤ |Real.log (A n : ℝ) / Real.sqrt (Real.log n) - Real.sqrt cval| at hn
        rw [hidentity, abs_div, abs_of_pos hpos] at hn
        have hnum : |R n + (1 / 4 : ℝ) * Real.log (Real.log n)| ≤
            (1 / 4 : ℝ) * Real.log (Real.log n) + C := by
          have hadd := abs_add_le (R n) ((1 / 4 : ℝ) * Real.log (Real.log n))
          rw [abs_of_nonneg hcorr] at hadd
          linarith
        exact (not_lt_of_ge hn) ((div_le_div_of_nonneg_right hnum hpos.le).trans_lt hrem)
    have hfinite : upperDensity (Set.Iio N) = 0 :=
      upperDensity_finite_zero (Set.finite_Iio N)
    have hle := (upperDensity_mono hSub).trans (upperDensity_union_le _ _)
    rw [hfinite, add_zero] at hle
    simpa only [zero_add] using hle.trans hC.le
  simpa only [E, Set.mem_ofPred_eq, not_le] using tendsto_range_card_compl_of_upperDensity_eq_zero hE

end Erdos731.P731Target

theorem Conjectures.Erdos.P731 : ((
letI := Classical.propDecidable;
let HasDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun x : ℕ => (((Finset.range x).filter (· ∈ A)).card : ℝ) / x) Filter.atTop (nhds d);
let m (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ ¬ k ∣ n.centralBinom};
∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → HasDensity
  {n : ℕ | |Real.log (m n : ℝ) / Real.sqrt (Real.log n) - c| < ε} 1
)) := by
  classical
  have hm (n : ℕ) : Erdos731.A n = sInf {k : ℕ | 0 < k ∧ ¬ k ∣ n.centralBinom} := by
    unfold Erdos731.A Erdos731.nonDivisors Erdos731.B
    congr 1
  refine ⟨Real.sqrt Erdos731.cval, Real.sqrt_pos.2 (Real.log_pos (by norm_num)), ?_⟩
  intro ε hε
  simpa only [hm, Set.mem_ofPred_eq] using Erdos731.P731Target.density_limit_of_tight
    Erdos731.global_density_tight_unconditional ε hε
