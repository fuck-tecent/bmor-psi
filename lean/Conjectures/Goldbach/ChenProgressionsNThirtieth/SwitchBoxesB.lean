import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ConvBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SwitchBoxesAux

open Finset Filter MeasureTheory intervalIntegral
open scoped BigOperators Classical

namespace SwitchBoxes

/-! ### 1. Coprime mass replacement and combined AP approximation -/

private lemma primeFactors_card_le_log_div {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hpow : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by
    calc (2 : ℝ) ^ q.primeFactors.card
        = ∏ _p ∈ q.primeFactors, (2 : ℝ) := by simp
      _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num)
            (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
      _ = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ q.primeFactors.card) hpow
  rwa [Real.log_pow] at hlog

private lemma list_sum_eraseIdx {l : List ℕ} {a : ℕ} (ha : a < l.length) :
    (l.eraseIdx a).sum + l[a]'ha = l.sum := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    cases a with
    | zero => simp [add_comm]
    | succ a' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at ha
      simp only [List.eraseIdx_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have h := ih ha
      omega

private lemma map_eraseIdx_eq {α β : Type*} (f : α → β) (l : List α) (a : ℕ) :
    (l.map f).eraseIdx a = (l.eraseIdx a).map f := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a' => simp [List.eraseIdx_cons_succ, ih]

/-- Removing the `Nat.Coprime m q` restriction from box masses incurs an error bounded by
`C * N ^ (1 - t0 / 2) * (log N) ^ (15 * (gridB + 1) + 1) / φ(q)`. -/
theorem switch_coprime_mass_replace :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ v ∈ ChenCore.allSwitchOccs, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) →
        |switchBoxTotalMass N v - switchBoxCoprimeMass N v q| / (q.totient : ℝ) ≤
          C * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ) := by
  let C : ℝ := (2000 : ℝ) ^ 15 * (15 / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 2))] with N hNe
  intro v hv q hq1 hqN
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  have hNeR : Real.exp 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (1 : ℝ) ≤ Real.exp 2).trans hNeR
  have hN1_nat : 1 ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 2) hNeR
    rwa [Real.log_exp] at h
  have hstep_le : gridStep N ≤ ChenCore.t0 / 30 := by
    unfold gridStep gridDiv ChenCore.t0
    have hM : (1 : ℝ) ≤ (gridScale N : ℝ) := by exact_mod_cast gridScale_pos N
    push_cast
    rw [one_div_le (by positivity) (by norm_num)]
    linarith
  have hdiff_eq : switchBoxTotalMass N v - switchBoxCoprimeMass N v q =
      (∑ r ∈ switchBoxes N v,
        ∑ m ∈ Finset.Icc 1 (2 * N),
          if ¬ Nat.Coprime m q then boxWeight N r m else 0) / (ChenCore.occFact v : ℝ) := by
    unfold switchBoxTotalMass switchBoxCoprimeMass switchWeight
    rw [← Finset.sum_sub_distrib]
    have h1 : (∑ m ∈ Finset.Icc 1 (2 * N),
        ((∑ r ∈ switchBoxes N v, boxWeight N r m) / (ChenCore.occFact v : ℝ) -
          if Nat.Coprime m q then (∑ r ∈ switchBoxes N v, boxWeight N r m) / (ChenCore.occFact v : ℝ) else 0)) =
        ∑ m ∈ Finset.Icc 1 (2 * N),
          (if ¬ Nat.Coprime m q then ∑ r ∈ switchBoxes N v, boxWeight N r m else 0) /
            (ChenCore.occFact v : ℝ) := by
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [h1, ← Finset.sum_div]
    congr 1
    have h2 : (∑ r ∈ switchBoxes N v, ∑ m ∈ Finset.Icc 1 (2 * N),
        if ¬ Nat.Coprime m q then boxWeight N r m else 0) =
        ∑ m ∈ Finset.Icc 1 (2 * N), ∑ r ∈ switchBoxes N v,
          if ¬ Nat.Coprime m q then boxWeight N r m else 0 := Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  have hsum_nn : 0 ≤ ∑ r ∈ switchBoxes N v, ∑ m ∈ Finset.Icc 1 (2 * N),
      if ¬ Nat.Coprime m q then boxWeight N r m else 0 :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun m _ => by
      split_ifs
      · exact le_rfl
      · exact boxWeight_nonneg N r m
  have hdiff_nn : 0 ≤ switchBoxTotalMass N v - switchBoxCoprimeMass N v q := by
    rw [hdiff_eq]
    exact div_nonneg hsum_nn (Nat.cast_nonneg _)
  rw [abs_of_nonneg hdiff_nn]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hfact_ge1 : (1 : ℝ) ≤ (ChenCore.occFact v : ℝ) := by exact_mod_cast ChenCore.occFact_pos v
  have hqpf : (q.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
    (primeFactors_card_le_log_div hq1).trans
      (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hqN) hlog2_pos.le)
  have hper_box : ∀ r ∈ switchBoxes N v,
      (∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then boxWeight N r m else 0) ≤
      (15 / Real.log 2) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * Real.log (N : ℝ) := by
    intro r hr
    have hrraw : r ∈ rawBoxGrid (gridScale N) v := (Finset.mem_filter.mp hr).1
    have hrsum : r.sum ≤ gridDiv N - 1 := (Finset.mem_filter.mp hr).2
    have hrlen : r.length = v.length := rawBoxGrid_length hrraw
    have hU : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u)
        (r.map (cellInterval N)) (r.map (cellM2 N)) := by
      clear hr hrraw hrsum hrlen hv hmem
      induction r with
      | nil => exact List.Forall₂.nil
      | cons j tl ih => exact List.Forall₂.cons (fun p hp => (Finset.mem_Ioc.mp hp).2) ih
    have hUcard : List.Forall₂ (fun I u => (I.filter Nat.Prime).card ≤ u)
        (r.map (cellInterval N)) (r.map (cellM2 N)) := by
      clear hr hrraw hrsum hrlen hv hmem hU
      induction r with
      | nil => exact List.Forall₂.nil
      | cons j tl ih =>
        refine List.Forall₂.cons ?_ ih
        calc ((cellInterval N j).filter Nat.Prime).card
            ≤ (cellInterval N j).card := Finset.card_filter_le _ _
          _ = cellM2 N j - cellM1 N j := by unfold cellInterval; simp
          _ ≤ cellM2 N j := Nat.sub_le _ _
    have hrestrict :
        (∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then boxWeight N r m else 0) =
        ∑ m ∈ Finset.Icc 1 (r.map (cellM2 N)).prod,
          if ¬ Nat.Coprime m q then (countPrimeTuples (r.map (cellInterval N)) m : ℝ) else 0 := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (box_prod_cellM2_le_two_mul N hv hr))
        fun m hm hnot => ?_
      have hgt : (r.map (cellM2 N)).prod < m := by
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        exact hnot (Finset.mem_Icc.mp hm).1
      rw [countPrimeTuples_eq_zero_of_gt hU hgt]
      simp
    rw [hrestrict]
    have hnc := sum_countPrimeTuples_not_coprime_le _ _ hU hUcard hq1
    have hslot_bound : ∀ a ∈ Finset.range (r.map (cellM2 N)).length,
        (((r.map (cellM2 N)).eraseIdx a).prod : ℝ) ≤ (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
      intro a ha
      have ha' : a < r.length := by simpa using Finset.mem_range.mp ha
      rw [map_eraseIdx_eq]
      have hj_t0 : ChenCore.t0 ≤ ((r[a]'ha' : ℕ) : ℝ) * gridStep N :=
        box_coord_ge_t0 hv hr (List.getElem_mem ha')
      have hsum_er := list_sum_eraseIdx ha'
      have hlen_er : (r.eraseIdx a).length = r.length - 1 := List.length_eraseIdx_of_lt ha'
      have hsum_r_le1 : (r.sum : ℝ) * gridStep N ≤ 1 := by
        have h1 : (r.sum : ℝ) ≤ (gridDiv N : ℝ) := by
          have := gridDiv_pos N; exact_mod_cast (by omega : r.sum ≤ gridDiv N)
        calc (r.sum : ℝ) * gridStep N
            ≤ (gridDiv N : ℝ) * gridStep N := mul_le_mul_of_nonneg_right h1 (gridStep_pos N).le
          _ = 1 := gridDiv_mul_step N
      have hexp : ((((r.eraseIdx a).sum + (r.eraseIdx a).length : ℕ) : ℝ) * gridStep N) ≤
          1 - ChenCore.t0 / 2 := by
        have hsum_eqR : ((r.eraseIdx a).sum : ℝ) + ((r[a]'ha' : ℕ) : ℝ) = (r.sum : ℝ) := by
          exact_mod_cast hsum_er
        have hlen14 : ((r.eraseIdx a).length : ℝ) ≤ 14 := by
          exact_mod_cast (by omega : (r.eraseIdx a).length ≤ 14)
        have hstep_pos := gridStep_pos N
        rw [Nat.cast_add, add_mul]
        nlinarith
      exact (list_prod_cellM2_le hN1_nat (r.eraseIdx a)).trans (Real.rpow_le_rpow_of_exponent_le hN1 hexp)
    have hsum_slots :
        ∑ a ∈ Finset.range (r.map (cellM2 N)).length, (((r.map (cellM2 N)).eraseIdx a).prod : ℝ) ≤
        15 * (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
      calc ∑ a ∈ Finset.range (r.map (cellM2 N)).length, (((r.map (cellM2 N)).eraseIdx a).prod : ℝ)
          ≤ ∑ _a ∈ Finset.range (r.map (cellM2 N)).length, (N : ℝ) ^ (1 - ChenCore.t0 / 2) :=
            Finset.sum_le_sum hslot_bound
        _ = ((r.map (cellM2 N)).length : ℝ) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 15 * (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
            rw [List.length_map, hrlen]; exact_mod_cast hmem.2.1
    calc ∑ m ∈ Finset.Icc 1 (r.map (cellM2 N)).prod,
            (if ¬ Nat.Coprime m q then (countPrimeTuples (r.map (cellInterval N)) m : ℝ) else 0)
        ≤ (q.primeFactors.card : ℝ) *
            ∑ a ∈ Finset.range (r.map (cellM2 N)).length, (((r.map (cellM2 N)).eraseIdx a).prod : ℝ) := hnc
      _ ≤ (Real.log (N : ℝ) / Real.log 2) * (15 * (N : ℝ) ^ (1 - ChenCore.t0 / 2)) :=
          mul_le_mul hqpf hsum_slots (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (15 / Real.log 2) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * Real.log (N : ℝ) := by ring
  have hcard_box := switchBoxes_card_le_of_log_ge_one hv (by linarith : 1 ≤ Real.log (N : ℝ))
  rw [hdiff_eq]
  calc (∑ r ∈ switchBoxes N v,
          ∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then boxWeight N r m else 0) /
          (ChenCore.occFact v : ℝ)
      ≤ ∑ r ∈ switchBoxes N v,
          ∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then boxWeight N r m else 0 :=
        div_le_self hsum_nn hfact_ge1
    _ ≤ ∑ _r ∈ switchBoxes N v,
          ((15 / Real.log 2) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * Real.log (N : ℝ)) :=
        Finset.sum_le_sum hper_box
    _ = ((switchBoxes N v).card : ℝ) *
          ((15 / Real.log 2) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * Real.log (N : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2000 : ℝ) ^ 15 * (Real.log (N : ℝ)) ^ (15 * (gridB + 1))) *
          ((15 / Real.log 2) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_box (by positivity)
    _ = C * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) := by
        dsimp [C]; rw [pow_succ]; ring

/-- Combined AP approximation for `totalSwitchWeight`, directly usable in `SieveEval.lean`. -/
theorem totalSwitchWeight_ap_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ q c : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) → c < q → Nat.Coprime c q →
        |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight N m else 0)
          - totalSwitchMass N / (q.totient : ℝ)| ≤
          switchBoxErrorSum N q +
            C * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
              (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ) := by
  obtain ⟨C₀, hC₀, hev⟩ := switch_coprime_mass_replace
  let Wsum : ℝ := (posSwitchOccs.map ChenCore.weightW).sum
  have hWsum_nn : 0 ≤ Wsum := by
    refine List.sum_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    exact (posSwitchOccs_weightW_pos hv).le
  refine ⟨C₀ * (Wsum + 1), by positivity, ?_⟩
  filter_upwards [hev] with N hrep
  intro q c hq1 hqN hc hcop
  have h1 := abs_totalSwitchWeight_ap_sub_coprime_le (N := N) hc hcop
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hcop_diff :
      |totalSwitchMass N - totalSwitchCoprimeMass N q| / (q.totient : ℝ) ≤
      (C₀ * Wsum) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ) := by
    have hrew : totalSwitchMass N - totalSwitchCoprimeMass N q =
        (posSwitchOccs.map (fun v => ChenCore.weightW v *
          (switchBoxTotalMass N v - switchBoxCoprimeMass N v q))).sum := by
      unfold totalSwitchMass totalSwitchCoprimeMass totalSwitchWeight
      have hswap : ∀ L : List (List ℕ),
          (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
            (L.map (fun v => ChenCore.weightW v * switchWeight N v m)).sum else 0) =
          (L.map (fun v => ChenCore.weightW v * switchBoxCoprimeMass N v q)).sum := by
        intro L
        unfold switchBoxCoprimeMass
        induction L with
        | nil => simp
        | cons v vs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hsplit : (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
              ChenCore.weightW v * switchWeight N v m +
                (vs.map (fun u => ChenCore.weightW u * switchWeight N u m)).sum else 0) =
              (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then ChenCore.weightW v * switchWeight N v m else 0) +
              (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
                (vs.map (fun u => ChenCore.weightW u * switchWeight N u m)).sum else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
          rw [hsplit, ih]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      rw [hswap posSwitchOccs]
      have hsub_list : ∀ L : List (List ℕ),
          (L.map (fun v => ChenCore.weightW v * switchBoxTotalMass N v)).sum -
          (L.map (fun v => ChenCore.weightW v * switchBoxCoprimeMass N v q)).sum =
          (L.map (fun v => ChenCore.weightW v *
            (switchBoxTotalMass N v - switchBoxCoprimeMass N v q))).sum := by
        intro L
        induction L with
        | nil => simp
        | cons v vs ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [← ih]; ring
      exact hsub_list posSwitchOccs
    rw [hrew]
    have hlist : ∀ l : List (List ℕ), (∀ v ∈ l, v ∈ posSwitchOccs) →
        |(l.map (fun v => ChenCore.weightW v * (switchBoxTotalMass N v - switchBoxCoprimeMass N v q))).sum| /
          (q.totient : ℝ) ≤
        (l.map ChenCore.weightW).sum *
          (C₀ * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ)) := by
      intro l hl
      induction l with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hv := hl v List.mem_cons_self
        have hW := posSwitchOccs_weightW_pos hv
        have hv_rep := hrep v (posSwitchOccs_mem_allSwitchOccs hv) q hq1 hqN
        have hih := ih fun u hu => hl u (List.mem_cons_of_mem v hu)
        have htri := abs_add_le
          (ChenCore.weightW v * (switchBoxTotalMass N v - switchBoxCoprimeMass N v q))
          ((vs.map (fun u => ChenCore.weightW u * (switchBoxTotalMass N u - switchBoxCoprimeMass N u q))).sum)
        rw [abs_mul, abs_of_pos hW] at htri
        have hdiv_le := div_le_div_of_nonneg_right htri hphi_pos.le
        rw [add_div, mul_div_assoc] at hdiv_le
        have hmul_v := mul_le_mul_of_nonneg_left hv_rep hW.le
        rw [add_mul]
        linarith only [hdiv_le, hmul_v, hih]
    exact (hlist posSwitchOccs fun _ h => h).trans_eq (by dsimp [Wsum]; ring)
  have htri :
      |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight N m else 0)
        - totalSwitchMass N / (q.totient : ℝ)| ≤
      |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight N m else 0)
        - totalSwitchCoprimeMass N q / (q.totient : ℝ)| +
      |totalSwitchMass N - totalSwitchCoprimeMass N q| / (q.totient : ℝ) := by
    have hEq :
        (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight N m else 0)
          - totalSwitchMass N / (q.totient : ℝ) =
        ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight N m else 0)
          - totalSwitchCoprimeMass N q / (q.totient : ℝ)) -
        ((totalSwitchMass N - totalSwitchCoprimeMass N q) / (q.totient : ℝ)) := by ring
    rw [hEq]
    have hsub := abs_sub
      ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight N m else 0)
        - totalSwitchCoprimeMass N q / (q.totient : ℝ))
      ((totalSwitchMass N - totalSwitchCoprimeMass N q) / (q.totient : ℝ))
    rw [abs_div, abs_of_pos hphi_pos] at hsub
    exact hsub
  have hmono :
      (C₀ * Wsum) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ) ≤
      (C₀ * (Wsum + 1)) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      linarith)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    linarith only [hC₀]
  linarith only [htri, h1, hcop_diff, hmono]

/-! ### 2. PNT log-integral replacement and product perturbation -/

lemma li2_sub_eq_integral_rpow {N : ℕ} {a b : ℝ} (hN : 2 ≤ N)
    (ha : 0 < a) (hab : a ≤ b) (hNa : 2 ≤ (N : ℝ) ^ a) :
    ChenCore.li2 ((N : ℝ) ^ b) - ChenCore.li2 ((N : ℝ) ^ a) =
      ∫ x in a..b, (N : ℝ) ^ x / x := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hNb : 2 ≤ (N : ℝ) ^ b := hNa.trans (Real.rpow_le_rpow_of_exponent_le hN1.le hab)
  rw [PrimeBV.li2_eq_integral hNb, PrimeBV.li2_eq_integral hNa]
  have hi1 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 ((N : ℝ) ^ a) :=
    (PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc hNa
  have hi2 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume ((N : ℝ) ^ a) ((N : ℝ) ^ b) :=
    (PrimeBV.continuousOn_inv_log (by linarith)).intervalIntegrable_of_Icc
      (Real.rpow_le_rpow_of_exponent_le hN1.le hab)
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hdiff : (∫ u in (2 : ℝ)..((N : ℝ) ^ b), (Real.log u)⁻¹) -
      (∫ u in (2 : ℝ)..((N : ℝ) ^ a), (Real.log u)⁻¹) =
      ∫ u in ((N : ℝ) ^ a)..((N : ℝ) ^ b), (Real.log u)⁻¹ := by linarith
  rw [hdiff]
  let g : ℝ → ℝ := fun x => Real.exp (Real.log (N : ℝ) * x)
  let g' : ℝ → ℝ := fun x => Real.log (N : ℝ) * Real.exp (Real.log (N : ℝ) * x)
  let f : ℝ → ℝ := fun u => (Real.log (max 2 u))⁻¹
  have hg_eq : ∀ x : ℝ, g x = (N : ℝ) ^ x := fun x => by
    dsimp [g]; rw [Real.rpow_def_of_pos hNpos]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x := by
    intro x _
    have hmul : HasDerivAt (fun t : ℝ => Real.log (N : ℝ) * t) (Real.log (N : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.log (N : ℝ))
    refine hmul.exp.congr_deriv ?_
    dsimp [g']; ring
  have hg'_cont : ContinuousOn g' (Set.uIcc a b) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ ?_ ?_
    · refine Real.continuousOn_log.comp_continuous (continuous_const.max continuous_id) fun u => ?_
      show max (2 : ℝ) u ≠ 0
      linarith [le_max_left (2 : ℝ) u]
    · intro u
      have h2 : (1 : ℝ) < max 2 u := lt_of_lt_of_le (by norm_num) (le_max_left 2 u)
      exact (Real.log_pos h2).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hg'_cont hf_cont
  rw [hg_eq a, hg_eq b] at hsub
  have hf_eq : ∫ u in ((N : ℝ) ^ a)..((N : ℝ) ^ b), (Real.log u)⁻¹ =
      ∫ u in ((N : ℝ) ^ a)..((N : ℝ) ^ b), f u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (Real.rpow_le_rpow_of_exponent_le hN1.le hab)] at hu
    dsimp [f]
    rw [max_eq_right (hNa.trans hu.1)]
  rw [hf_eq, ← hsub]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hab] at hx
  have hx0 : x ≠ 0 := (lt_of_lt_of_le ha hx.1).ne'
  have hgx2 : 2 ≤ g x := by
    rw [hg_eq x]; exact hNa.trans (Real.rpow_le_rpow_of_exponent_le hN1.le hx.1)
  dsimp [f, g, g']
  rw [max_eq_right hgx2, Real.log_exp, ← hg_eq x]
  dsimp [g]
  field_simp [hlogN.ne', hx0]

lemma li2_sub_le_div_log_two {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ChenCore.li2 y - ChenCore.li2 x ≤ (y - x) / Real.log 2 := by
  have hy : 2 ≤ y := hx.trans hxy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [PrimeBV.li2_eq_integral hy, PrimeBV.li2_eq_integral hx]
  have hi1 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 x :=
    (PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc hx
  have hi2 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume x y :=
    (PrimeBV.continuousOn_inv_log (by linarith)).intervalIntegrable_of_Icc hxy
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hdiff : (∫ u in (2 : ℝ)..y, (Real.log u)⁻¹) - (∫ u in (2 : ℝ)..x, (Real.log u)⁻¹) =
      ∫ u in x..y, (Real.log u)⁻¹ := by linarith
  rw [hdiff]
  have hle : ∫ u in x..y, (Real.log u)⁻¹ ≤ ∫ _u in x..y, (Real.log 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on hxy hi2 intervalIntegrable_const fun u hu => ?_
    exact inv_anti₀ hlog2 (Real.log_le_log (by norm_num) (hx.trans hu.1))
  rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hle
  exact hle

private lemma list_prod_le_prod {α : Type*} (g h : α → ℝ) (l : List α)
    (hg0 : ∀ x ∈ l, 0 ≤ g x) (hgh : ∀ x ∈ l, g x ≤ h x) :
    (l.map g).prod ≤ (l.map h).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have hga := hg0 a List.mem_cons_self
    have hgha := hgh a List.mem_cons_self
    exact mul_le_mul hgha
      (ih (fun x hx => hg0 x (List.mem_cons_of_mem a hx))
          (fun x hx => hgh x (List.mem_cons_of_mem a hx)))
      (List.prod_nonneg fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hg0 x (List.mem_cons_of_mem a hx))
      (hga.trans hgha)

lemma list_prod_perturbation_le {α : Type*} (f g h : α → ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (l : List α)
    (hf0 : ∀ x ∈ l, 0 ≤ f x) (hg0 : ∀ x ∈ l, 0 ≤ g x)
    (hfg : ∀ x ∈ l, f x ≤ g x + ε * h x) (hgh : ∀ x ∈ l, g x ≤ h x) :
    (l.map f).prod ≤ (l.map g).prod + ((2 : ℝ) ^ l.length - 1) * ε * (l.map h).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hfa := hf0 a List.mem_cons_self
    have hga := hg0 a List.mem_cons_self
    have hfga := hfg a List.mem_cons_self
    have hgha := hgh a List.mem_cons_self
    have hha : 0 ≤ h a := hga.trans hgha
    have hih := ih
      (fun x hx => hf0 x (List.mem_cons_of_mem a hx))
      (fun x hx => hg0 x (List.mem_cons_of_mem a hx))
      (fun x hx => hfg x (List.mem_cons_of_mem a hx))
      (fun x hx => hgh x (List.mem_cons_of_mem a hx))
    have hprod_g_nn : 0 ≤ (tl.map g).prod :=
      List.prod_nonneg fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hg0 x (List.mem_cons_of_mem a hx)
    have hprod_g_le_h : (tl.map g).prod ≤ (tl.map h).prod :=
      list_prod_le_prod g h tl (fun x hx => hg0 x (List.mem_cons_of_mem a hx))
        (fun x hx => hgh x (List.mem_cons_of_mem a hx))
    have hfa_le2h : f a ≤ 2 * h a := by nlinarith
    have hpow_nn : 0 ≤ ((2 : ℝ) ^ tl.length - 1) * ε * (tl.map h).prod := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ tl.length := one_le_pow₀ (by norm_num)
      have hh_nn : 0 ≤ (tl.map h).prod := hprod_g_nn.trans hprod_g_le_h
      positivity
    calc f a * (tl.map f).prod
        ≤ f a * ((tl.map g).prod + ((2 : ℝ) ^ tl.length - 1) * ε * (tl.map h).prod) :=
          mul_le_mul_of_nonneg_left hih hfa
      _ = f a * (tl.map g).prod + f a * (((2 : ℝ) ^ tl.length - 1) * ε * (tl.map h).prod) := by ring
      _ ≤ (g a + ε * h a) * (tl.map g).prod +
            (2 * h a) * (((2 : ℝ) ^ tl.length - 1) * ε * (tl.map h).prod) :=
          (add_le_add (mul_le_mul_of_nonneg_right hfga hprod_g_nn)
            (mul_le_mul_of_nonneg_right hfa_le2h hpow_nn))
      _ ≤ g a * (tl.map g).prod + ε * h a * (tl.map h).prod +
            (2 * h a) * (((2 : ℝ) ^ tl.length - 1) * ε * (tl.map h).prod) := by
          have h1 : (g a + ε * h a) * (tl.map g).prod =
              g a * (tl.map g).prod + (ε * h a) * (tl.map g).prod := by ring
          have h2 := mul_le_mul_of_nonneg_left hprod_g_le_h (mul_nonneg hε0 hha)
          linarith
      _ = g a * (tl.map g).prod + ((2 : ℝ) ^ (tl.length + 1) - 1) * ε * (h a * (tl.map h).prod) := by
          rw [pow_succ]; ring

/-! ### 3. Global Lipschitz continuity of `BjsBridge.switchSliceIntegral` and clipped 1D Fubini -/

lemma switchSliceIntegral_basic :
    ∀ v : List ℕ, v ≠ [] → (∀ i ∈ v, i < 9) →
      ∀ z : ℝ,
        0 ≤ BjsBridge.switchSliceIntegral v z ∧
        BjsBridge.switchSliceIntegral v z ≤ (1 / ChenCore.t0) ^ v.length ∧
        (z ≤ 0 → BjsBridge.switchSliceIntegral v z = 0) := by
  intro v
  induction v with
  | nil => intro hne; exact absurd rfl hne
  | cons i rest ih =>
    intro _ hv z
    have hi9 : i < 9 := hv i List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 9 := fun x hx => hv x (List.mem_cons_of_mem i hx)
    have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
    have hi_lo : ChenCore.t0 ≤ ChenCore.cutR i := ChenCore.cutR_ge_t0 i
    have hi_lt : ChenCore.cutR i < ChenCore.cutR (i + 1) := ChenCore.cutR_lt_succ hi9
    have hi_hi : ChenCore.cutR (i + 1) ≤ 1 := ChenCore.cutR_le_one (i + 1)
    cases rest with
    | nil =>
      simp only [BjsBridge.switchSliceIntegral, List.length_singleton, pow_one]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs with h
        · have hz_pos : 0 < z := lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) h.1
          positivity
        · exact le_rfl
      · split_ifs with h
        · exact one_div_le_one_div_of_le ht0_pos (hi_lo.trans h.1)
        · positivity
      · intro hz0
        have hnot : ¬ (ChenCore.cutR i ≤ z ∧ z ≤ ChenCore.cutR (i + 1)) := fun h => by linarith
        simp [hnot]
    | cons j tl =>
      have hne' : j :: tl ≠ [] := List.cons_ne_nil j tl
      simp only [BjsBridge.switchSliceIntegral, List.length_cons, pow_succ']
      have hbd := fun x => ih hne' hrest (z - x)
      refine ⟨?_, ?_, ?_⟩
      · refine intervalIntegral.integral_nonneg hi_lt.le fun x hx => ?_
        have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) hx.1
        exact mul_nonneg (by positivity) (hbd x).1
      · have hconst : ∫ _x in ChenCore.cutR i..ChenCore.cutR (i + 1),
            (1 / ChenCore.t0) * (1 / ChenCore.t0) ^ (j :: tl).length ≤
            (1 / ChenCore.t0) * (1 / ChenCore.t0) ^ (j :: tl).length := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (by positivity) (by linarith)
        by_cases hint : IntervalIntegrable
            (fun x => (1 / x) * BjsBridge.switchSliceIntegral (j :: tl) (z - x)) volume
            (ChenCore.cutR i) (ChenCore.cutR (i + 1))
        · refine (intervalIntegral.integral_mono_on hi_lt.le hint intervalIntegrable_const
            fun x hx => ?_).trans (hconst.trans_eq (by simp only [List.length_cons, pow_succ']))
          exact mul_le_mul (one_div_le_one_div_of_le ht0_pos (hi_lo.trans hx.1))
            (hbd x).2.1 (hbd x).1 (by positivity)
        · rw [intervalIntegral.integral_undef hint]; positivity
      · intro hz0
        have heq0 : Set.EqOn (fun x => (1 / x) * BjsBridge.switchSliceIntegral (j :: tl) (z - x))
            (fun _ => 0) (Set.uIcc (ChenCore.cutR i) (ChenCore.cutR (i + 1))) := by
          intro x hx
          rw [Set.uIcc_of_le hi_lt.le] at hx
          dsimp only
          rw [(hbd x).2.2 (by linarith [hx.1]), mul_zero]
        rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]

private lemma integrableOn_indicator_const_Icc {a b u v C : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    (hC : 0 ≤ C) :
    IntervalIntegrable ((Set.Icc u v).indicator (fun _ => C)) volume a b ∧
    ∫ x in a..b, (Set.Icc u v).indicator (fun _ => C) x ≤ C * (v - u) := by
  have hint_full : IntegrableOn ((Set.Icc u v).indicator (fun _ => C)) (Set.Ioc a b) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint_full, ?_⟩
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_const, smul_eq_mul]
  have hmeas_le : volume.real (Set.Ioc a b ∩ Set.Icc u v) ≤ v - u := by
    have hm1 : volume (Set.Ioc a b ∩ Set.Icc u v) ≤ volume (Set.Icc u v) :=
      measure_mono Set.inter_subset_right
    have hm2 : volume (Set.Icc u v) = ENNReal.ofReal (v - u) := Real.volume_Icc
    have hfin : volume (Set.Icc u v) ≠ ⊤ := by rw [hm2]; exact ENNReal.ofReal_ne_top
    rw [Measure.real, ← ENNReal.toReal_ofReal (sub_nonneg.mpr huv), ← hm2]
    exact ENNReal.toReal_mono hfin hm1
  have hcomm : volume.real (Set.Ioc a b ∩ Set.Icc u v) * C ≤ C * (v - u) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmeas_le hC
  simpa [Measure.restrict_restrict measurableSet_Icc, Set.inter_comm] using hcomm

private lemma switchSliceIntegral_pair_lipschitz {i j : ℕ} (hi : i < 9) (_hj : j < 9) :
    ∀ z w : ℝ, |BjsBridge.switchSliceIntegral [i, j] z - BjsBridge.switchSliceIntegral [i, j] w| ≤
      (1 / ChenCore.t0 ^ 3 + 2 / ChenCore.t0 ^ 2) * |z - w| := by
  have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
  have a_lo : ChenCore.t0 ≤ ChenCore.cutR i := ChenCore.cutR_ge_t0 i
  have a_lt : ChenCore.cutR i < ChenCore.cutR (i + 1) := ChenCore.cutR_lt_succ hi
  have a_hi : ChenCore.cutR (i + 1) ≤ 1 := ChenCore.cutR_le_one (i + 1)
  have c_lo : ChenCore.t0 ≤ ChenCore.cutR j := ChenCore.cutR_ge_t0 j
  let a := ChenCore.cutR i
  let b := ChenCore.cutR (i + 1)
  let c := ChenCore.cutR j
  let d := ChenCore.cutR (j + 1)
  let F : ℝ → ℝ → ℝ := fun z x => (1 / x) * (if c ≤ z - x ∧ z - x ≤ d then 1 / (z - x) else 0)
  have hF_int : ∀ z : ℝ, IntervalIntegrable (F z) volume a b := by
    intro z
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le a_lt.le]
    have hmeas : Measurable (F z) := by
      refine (measurable_const.div measurable_id).mul ?_
      have hs : MeasurableSet {x : ℝ | c ≤ z - x ∧ z - x ≤ d} :=
        (measurableSet_le measurable_const (measurable_const.sub measurable_id)).inter
          (measurableSet_le (measurable_const.sub measurable_id) measurable_const)
      exact (measurable_const.div (measurable_const.sub measurable_id)).ite hs measurable_const
    have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable (1 / ChenCore.t0 ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]; dsimp [F]
    have hx_ge : ChenCore.t0 ≤ x := a_lo.trans hx.1.le
    have hx_pos : 0 < x := lt_of_lt_of_le ht0_pos hx_ge
    split_ifs with h
    · have hzx_ge : ChenCore.t0 ≤ z - x := c_lo.trans h.1
      have hzx_pos : 0 < z - x := lt_of_lt_of_le ht0_pos hzx_ge
      rw [abs_of_nonneg (by positivity)]
      calc (1 / x) * (1 / (z - x)) ≤ (1 / ChenCore.t0) * (1 / ChenCore.t0) :=
            mul_le_mul (one_div_le_one_div_of_le ht0_pos hx_ge)
              (one_div_le_one_div_of_le ht0_pos hzx_ge) (by positivity) (by positivity)
        _ = 1 / ChenCore.t0 ^ 2 := by ring
    · rw [mul_zero, abs_zero]; positivity
  have hw_le_z : ∀ w z : ℝ, w ≤ z →
      |BjsBridge.switchSliceIntegral [i, j] z - BjsBridge.switchSliceIntegral [i, j] w| ≤
        (1 / ChenCore.t0 ^ 3 + 2 / ChenCore.t0 ^ 2) * (z - w) := by
    intro w z hwz
    have heq : BjsBridge.switchSliceIntegral [i, j] z - BjsBridge.switchSliceIntegral [i, j] w =
        ∫ x in a..b, (F z x - F w x) := by
      simp only [BjsBridge.switchSliceIntegral]
      exact (intervalIntegral.integral_sub (hF_int z) (hF_int w)).symm
    rw [heq]
    let g1 : ℝ → ℝ := fun _ => (z - w) / ChenCore.t0 ^ 3
    let g2 : ℝ → ℝ := (Set.Icc (w - d) (z - d)).indicator (fun _ => 1 / ChenCore.t0 ^ 2)
    let g3 : ℝ → ℝ := (Set.Icc (w - c) (z - c)).indicator (fun _ => 1 / ChenCore.t0 ^ 2)
    have hpt : ∀ x ∈ Set.Icc a b, |F z x - F w x| ≤ g1 x + g2 x + g3 x := by
      intro x hx
      have hx_ge : ChenCore.t0 ≤ x := a_lo.trans hx.1
      have hx_pos : 0 < x := lt_of_lt_of_le ht0_pos hx_ge
      have hg1_nn : 0 ≤ g1 x := div_nonneg (by linarith) (by positivity)
      have hg2_nn : 0 ≤ g2 x := Set.indicator_nonneg (fun _ _ => by positivity) x
      have hg3_nn : 0 ≤ g3 x := Set.indicator_nonneg (fun _ _ => by positivity) x
      dsimp [F]
      by_cases hz : c ≤ z - x ∧ z - x ≤ d <;> by_cases hw : c ≤ w - x ∧ w - x ≤ d
      · simp only [hz, hw, and_self, ↓reduceIte]
        have hzx_ge : ChenCore.t0 ≤ z - x := c_lo.trans hz.1
        have hwx_ge : ChenCore.t0 ≤ w - x := c_lo.trans hw.1
        have hzx_pos : 0 < z - x := lt_of_lt_of_le ht0_pos hzx_ge
        have hwx_pos : 0 < w - x := lt_of_lt_of_le ht0_pos hwx_ge
        have hdiff : (1 / x) * (1 / (z - x)) - (1 / x) * (1 / (w - x)) =
            -((z - w) / (x * (z - x) * (w - x))) := by
          field_simp [hx_pos.ne', hzx_pos.ne', hwx_pos.ne']; ring
        rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
        have hden : ChenCore.t0 ^ 3 ≤ x * (z - x) * (w - x) := by
          have h1 := mul_le_mul hx_ge hzx_ge ht0_pos.le hx_pos.le
          have h2 := mul_le_mul h1 hwx_ge ht0_pos.le (by positivity)
          linarith [show ChenCore.t0 ^ 3 = ChenCore.t0 * ChenCore.t0 * ChenCore.t0 by ring]
        have hle1 : (z - w) / (x * (z - x) * (w - x)) ≤ g1 x :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hden
        linarith
      · simp only [hz, hw, and_self, ↓reduceIte, mul_zero, sub_zero]
        have hzx_ge : ChenCore.t0 ≤ z - x := c_lo.trans hz.1
        have hzx_pos : 0 < z - x := lt_of_lt_of_le ht0_pos hzx_ge
        have hwx_lt : w - x < c := by by_contra hge; push Not at hge; exact hw ⟨hge, by linarith [hz.2]⟩
        have hg3_eq : g3 x = 1 / ChenCore.t0 ^ 2 :=
          Set.indicator_of_mem (show x ∈ Set.Icc (w - c) (z - c) from ⟨by linarith, by linarith [hz.1]⟩) _
        have hle3 : |(1 / x) * (1 / (z - x))| ≤ 1 / ChenCore.t0 ^ 2 := by
          rw [abs_of_nonneg (by positivity)]
          calc (1 / x) * (1 / (z - x)) ≤ (1 / ChenCore.t0) * (1 / ChenCore.t0) :=
                mul_le_mul (one_div_le_one_div_of_le ht0_pos hx_ge)
                  (one_div_le_one_div_of_le ht0_pos hzx_ge) (by positivity) (by positivity)
            _ = 1 / ChenCore.t0 ^ 2 := by ring
        linarith
      · simp only [hz, hw, and_self, ↓reduceIte, mul_zero, zero_sub, abs_neg]
        have hwx_ge : ChenCore.t0 ≤ w - x := c_lo.trans hw.1
        have hwx_pos : 0 < w - x := lt_of_lt_of_le ht0_pos hwx_ge
        have hzx_gt : d < z - x := by by_contra hle; push Not at hle; exact hz ⟨by linarith [hw.1], hle⟩
        have hg2_eq : g2 x = 1 / ChenCore.t0 ^ 2 :=
          Set.indicator_of_mem (show x ∈ Set.Icc (w - d) (z - d) from ⟨by linarith [hw.2], by linarith⟩) _
        have hle2 : |(1 / x) * (1 / (w - x))| ≤ 1 / ChenCore.t0 ^ 2 := by
          rw [abs_of_nonneg (by positivity)]
          calc (1 / x) * (1 / (w - x)) ≤ (1 / ChenCore.t0) * (1 / ChenCore.t0) :=
                mul_le_mul (one_div_le_one_div_of_le ht0_pos hx_ge)
                  (one_div_le_one_div_of_le ht0_pos hwx_ge) (by positivity) (by positivity)
            _ = 1 / ChenCore.t0 ^ 2 := by ring
        linarith
      · simp only [hz, hw, ↓reduceIte, mul_zero, sub_zero, abs_zero]; linarith
    have hi2 := integrableOn_indicator_const_Icc a_lt.le (by linarith : w - d ≤ z - d)
      (by positivity : 0 ≤ 1 / ChenCore.t0 ^ 2)
    have hi3 := integrableOn_indicator_const_Icc a_lt.le (by linarith : w - c ≤ z - c)
      (by positivity : 0 ≤ 1 / ChenCore.t0 ^ 2)
    have hstep3 : ∫ x in a..b, (g1 x + g2 x + g3 x) =
        (∫ x in a..b, g1 x) + (∫ x in a..b, g2 x) + (∫ x in a..b, g3 x) := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi2.1) hi3.1,
        intervalIntegral.integral_add intervalIntegrable_const hi2.1]
    have hg1_int : ∫ x in a..b, g1 x ≤ (z - w) / ChenCore.t0 ^ 3 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (div_nonneg (by linarith) (by positivity)) (by dsimp [a, b]; linarith)
    have hg2_int : ∫ x in a..b, g2 x ≤ (1 / ChenCore.t0 ^ 2) * (z - w) := by
      dsimp only [a, b, g2]
      have h := hi2.2
      rwa [show z - d - (w - d) = z - w by ring] at h
    have hg3_int : ∫ x in a..b, g3 x ≤ (1 / ChenCore.t0 ^ 2) * (z - w) := by
      dsimp only [a, b, g3]
      have h := hi3.2
      rwa [show z - c - (w - c) = z - w by ring] at h
    calc |∫ x in a..b, (F z x - F w x)|
        ≤ ∫ x in a..b, |F z x - F w x| :=
          intervalIntegral.abs_integral_le_integral_abs (μ := volume) a_lt.le
      _ ≤ ∫ x in a..b, (g1 x + g2 x + g3 x) :=
          intervalIntegral.integral_mono_on a_lt.le ((hF_int z).sub (hF_int w)).abs
            ((intervalIntegrable_const.add hi2.1).add hi3.1) hpt
      _ = (∫ x in a..b, g1 x) + (∫ x in a..b, g2 x) + (∫ x in a..b, g3 x) := hstep3
      _ ≤ (z - w) / ChenCore.t0 ^ 3 + (1 / ChenCore.t0 ^ 2) * (z - w) +
          (1 / ChenCore.t0 ^ 2) * (z - w) := add_le_add (add_le_add hg1_int hg2_int) hg3_int
      _ = (1 / ChenCore.t0 ^ 3 + 2 / ChenCore.t0 ^ 2) * (z - w) := by ring
  intro z w
  rcases le_total w z with hwz | hzw
  · rw [abs_of_nonneg (sub_nonneg.mpr hwz)]; exact hw_le_z w z hwz
  · rw [abs_sub_comm (BjsBridge.switchSliceIntegral [i, j] z), abs_sub_comm z w,
      abs_of_nonneg (sub_nonneg.mpr hzw)]
    exact hw_le_z z w hzw

/-- Global Lipschitz continuity of `BjsBridge.switchSliceIntegral v` for every occupancy `v`
of length `≥ 2`. -/
theorem switchSliceIntegral_lipschitz :
    ∀ v : List ℕ, 2 ≤ v.length → (∀ i ∈ v, i < 9) →
      ∃ K : ℝ, 0 < K ∧ ∀ z w : ℝ,
        |BjsBridge.switchSliceIntegral v z - BjsBridge.switchSliceIntegral v w| ≤ K * |z - w| := by
  intro v
  induction v with
  | nil => intro h; simp at h
  | cons i rest ih =>
    intro hlen hv
    have hi9 : i < 9 := hv i List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 9 := fun x hx => hv x (List.mem_cons_of_mem i hx)
    have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
    cases rest with
    | nil => simp at hlen
    | cons j rest' =>
      cases rest' with
      | nil =>
        refine ⟨1 / ChenCore.t0 ^ 3 + 2 / ChenCore.t0 ^ 2, by positivity,
          switchSliceIntegral_pair_lipschitz hi9 (hrest j List.mem_cons_self)⟩
      | cons k tl =>
        obtain ⟨K', hK', hLip⟩ := ih (by simp) hrest
        have hcont' : Continuous (BjsBridge.switchSliceIntegral (j :: k :: tl)) := by
          rw [Metric.continuous_iff]
          intro z ε hε
          refine ⟨ε / K', div_pos hε hK', fun w hw => ?_⟩
          rw [Real.dist_eq] at hw ⊢
          have h2 : K' * |w - z| < K' * (ε / K') := mul_lt_mul_of_pos_left hw hK'
          rw [mul_div_cancel₀ _ hK'.ne'] at h2
          exact lt_of_le_of_lt (hLip w z) h2
        have hi_lo : ChenCore.t0 ≤ ChenCore.cutR i := ChenCore.cutR_ge_t0 i
        have hi_lt : ChenCore.cutR i < ChenCore.cutR (i + 1) := ChenCore.cutR_lt_succ hi9
        have hi_hi : ChenCore.cutR (i + 1) ≤ 1 := ChenCore.cutR_le_one (i + 1)
        have hint_fn : ∀ z : ℝ, IntervalIntegrable
            (fun x => (1 / x) * BjsBridge.switchSliceIntegral (j :: k :: tl) (z - x)) volume
            (ChenCore.cutR i) (ChenCore.cutR (i + 1)) := by
          intro z
          refine ContinuousOn.intervalIntegrable_of_Icc hi_lt.le ?_
          refine ContinuousOn.mul ?_ (hcont'.comp (continuous_const.sub continuous_id)).continuousOn
          intro x hx
          have hx0 : x ≠ 0 := (lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) hx.1).ne'
          exact (continuousAt_const.div continuousAt_id hx0).continuousWithinAt
        refine ⟨K' / ChenCore.t0, div_pos hK' ht0_pos, fun z w => ?_⟩
        have heq : BjsBridge.switchSliceIntegral (i :: j :: k :: tl) z -
            BjsBridge.switchSliceIntegral (i :: j :: k :: tl) w =
            ∫ x in ChenCore.cutR i..ChenCore.cutR (i + 1),
              ((1 / x) * BjsBridge.switchSliceIntegral (j :: k :: tl) (z - x) -
               (1 / x) * BjsBridge.switchSliceIntegral (j :: k :: tl) (w - x)) := by
          simp only [BjsBridge.switchSliceIntegral]
          exact (intervalIntegral.integral_sub (hint_fn z) (hint_fn w)).symm
        rw [heq]
        calc |∫ x in ChenCore.cutR i..ChenCore.cutR (i + 1),
                ((1 / x) * BjsBridge.switchSliceIntegral (j :: k :: tl) (z - x) -
                 (1 / x) * BjsBridge.switchSliceIntegral (j :: k :: tl) (w - x))|
            ≤ ∫ x in ChenCore.cutR i..ChenCore.cutR (i + 1),
                |(1 / x) * BjsBridge.switchSliceIntegral (j :: k :: tl) (z - x) -
                 (1 / x) * BjsBridge.switchSliceIntegral (j :: k :: tl) (w - x)| :=
              intervalIntegral.abs_integral_le_integral_abs hi_lt.le
          _ ≤ ∫ _x in ChenCore.cutR i..ChenCore.cutR (i + 1), (K' / ChenCore.t0) * |z - w| := by
              refine intervalIntegral.integral_mono_on hi_lt.le
                ((hint_fn z).sub (hint_fn w)).abs intervalIntegrable_const fun x hx => ?_
              have hx_ge : ChenCore.t0 ≤ x := hi_lo.trans hx.1
              have hx_pos : 0 < x := lt_of_lt_of_le ht0_pos hx_ge
              rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / x)]
              have h2 := hLip (z - x) (w - x)
              rw [show (z - x) - (w - x) = z - w by ring] at h2
              calc (1 / x) * |BjsBridge.switchSliceIntegral (j :: k :: tl) (z - x) -
                      BjsBridge.switchSliceIntegral (j :: k :: tl) (w - x)|
                  ≤ (1 / ChenCore.t0) * (K' * |z - w|) :=
                    mul_le_mul (one_div_le_one_div_of_le ht0_pos hx_ge) h2 (abs_nonneg _) (by positivity)
                _ = (K' / ChenCore.t0) * |z - w| := by ring
          _ ≤ (K' / ChenCore.t0) * |z - w| := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              exact mul_le_of_le_one_left (by positivity) (by linarith)


end SwitchBoxes
