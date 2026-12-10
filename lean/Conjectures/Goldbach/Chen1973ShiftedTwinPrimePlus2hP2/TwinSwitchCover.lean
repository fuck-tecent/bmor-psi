import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SwitchBoxesAux
import Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2.TwinCore

open scoped BigOperators Classical
open Finset ChenCore SwitchBoxes

namespace ChenTwin2h

private lemma binOf_spec_of_bounds_tw {N p : ℕ}
    (hlo : (N : ℝ) ^ ChenCore.t0 ≤ (p : ℝ)) (hhi : (p : ℝ) < (N : ℝ)) :
    ChenCore.binOf N p < 9 ∧
      (N : ℝ) ^ ChenCore.cutR (ChenCore.binOf N p) ≤ (p : ℝ) ∧
      (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (ChenCore.binOf N p + 1) := by
  let pred : ℕ → Bool := fun i =>
    decide ((N : ℝ) ^ ChenCore.cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (i + 1))
  have hex : ∃ i ∈ List.range 9, pred i = true := by
    have h9 : (p : ℝ) < (N : ℝ) ^ ChenCore.cutR 9 := by
      rw [ChenCore.cutR_nine, Real.rpow_one]; exact hhi
    have hex_lt : ∃ k : ℕ, k < 9 ∧ (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (k + 1) := ⟨8, by omega, h9⟩
    let i := Nat.find hex_lt
    have hi_spec := Nat.find_spec hex_lt
    have hi_lo : (N : ℝ) ^ ChenCore.cutR i ≤ (p : ℝ) := by
      by_cases hi0 : i = 0
      · rw [hi0, ChenCore.cutR_zero]; exact hlo
      · have hprev : ¬ (i - 1 < 9 ∧ (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (i - 1 + 1)) :=
          Nat.find_min hex_lt (by omega)
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub] at hprev
        push Not at hprev
        exact hprev (by omega)
    exact ⟨i, List.mem_range.mpr hi_spec.1, decide_eq_true ⟨hi_lo, hi_spec.2⟩⟩
  have hne : (List.range 9).find? pred ≠ none := by
    intro hnone
    rcases hex with ⟨i, hi, hpi⟩
    have := List.find?_eq_none.mp hnone i hi
    simp [hpi] at this
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
  have hmem : i ∈ List.range 9 := List.mem_of_find?_eq_some hi
  have hpi : pred i = true := List.find?_some hi
  have hbd : (N : ℝ) ^ ChenCore.cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (i + 1) :=
    of_decide_eq_true hpi
  have hbin : ChenCore.binOf N p = i := by
    unfold ChenCore.binOf
    change ((List.range 9).find? pred).getD 9 = i
    rw [hi]; rfl
  rw [hbin]
  exact ⟨List.mem_range.mp hmem, hbd.1, hbd.2⟩

private lemma prod_primeFactors_eq_self_of_sqfree_tw {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) :
    ∏ q ∈ m.primeFactors, q = m := by
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hpow1 : ∀ q ∈ m.primeFactors, q ^ (m.factorization q) = q := fun q hq => by
    have hle1 : m.factorization q ≤ 1 := (Nat.squarefree_iff_factorization_le_one hm0).mp hsq q
    have hge1 : 1 ≤ m.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((Nat.support_factorization m).symm ▸ hq))
    rw [le_antisymm hle1 hge1, pow_one]
  calc ∏ q ∈ m.primeFactors, q
      = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) :=
        Finset.prod_congr rfl fun q hq => (hpow1 q hq).symm
    _ = m := hfac

theorem twin_occVec_mem_allSwitchOccs_or_lt {N h m : ℕ} (hN : 2 * h + 4 ≤ N)
    (hm : m ∈ twinRoughSqfreeGe3Cand N h) :
    ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∨ (m : ℝ) < (N : ℝ) ^ (999 / 1000 : ℝ) := by
  rcases Finset.mem_filter.mp hm with ⟨hmR, hsq, hcard3⟩
  rcases Finset.mem_filter.mp hmR with ⟨hmsh, hrough⟩
  have hbd := twinShiftedCand_mem_bounds hN hmsh
  have hm0 : m ≠ 0 := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  set v := ChenCore.occVec N m
  have hlen3 : 3 ≤ v.length := by rw [ChenCore.occVec_length]; exact hcard3
  have hlen15 : v.length ≤ 15 := by
    rw [ChenCore.occVec_length]
    exact primeFactors_card_le_15_of_bounds (by omega) (by omega) hbd.2 hrough
  have hperm : List.Perm v (m.primeFactors.toList.map (ChenCore.binOf N)) :=
    List.mergeSort_perm _ _
  have hv9 : ∀ x ∈ v, x < 9 := fun x hx => by
    rcases List.mem_map.mp (hperm.subset hx) with ⟨q, hq, rfl⟩
    have hqm : q ∈ m.primeFactors := Finset.mem_toList.mp hq
    have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqm)
    exact (binOf_spec_of_bounds_tw (hrough q hqm) (by exact_mod_cast lt_of_le_of_lt hqle hbd.2)).1
  have hpw : v.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (trans := by intro a b c h1 h2; simp at h1 h2 ⊢; omega)
      (total := by intro a b; simp; omega)
      (m.primeFactors.toList.map (ChenCore.binOf N))
    exact h.imp fun {a b} hab => of_decide_eq_true hab
  have hlo : (v.map (fun i => ChenCore.cutsNat.getD i 1000)).sum < 1000 := by
    have hsum_eq : (v.map (fun i => ChenCore.cutsNat.getD i 1000)).sum =
        ∑ q ∈ m.primeFactors, ChenCore.cutsNat.getD (ChenCore.binOf N q) 1000 := by
      rw [(hperm.map _).sum_eq, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe,
        Finset.coe_toList]; rfl
    have hcast_sum : ((v.map (fun i => ChenCore.cutsNat.getD i 1000)).sum : ℝ) / 1000 =
        ∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q) := by
      rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by unfold ChenCore.cutR ChenCore.cutRat; push_cast; rfl
    have hprod_lt : (N : ℝ) ^ (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q)) < (N : ℝ) := by
      have hle : (N : ℝ) ^ (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q)) ≤
          ∏ q ∈ m.primeFactors, (q : ℝ) := by
        rw [Real.rpow_sum_of_pos hNpos]
        refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hNpos.le _) fun q hq => ?_
        have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
        exact (binOf_spec_of_bounds_tw (hrough q hq)
          (by exact_mod_cast lt_of_le_of_lt hqle hbd.2)).2.1
      have hprod_m : ∏ q ∈ m.primeFactors, (q : ℝ) = (m : ℝ) := by
        rw [← Nat.cast_prod, prod_primeFactors_eq_self_of_sqfree_tw hm0 hsq]
      have hmN : (m : ℝ) < (N : ℝ) := by exact_mod_cast hbd.2
      linarith
    have hexp_lt : (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q)) < 1 := by
      by_contra hge; push Not at hge
      have : (N : ℝ) ≤ (N : ℝ) ^ (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q)) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hN1.le hge
      linarith
    rw [← hcast_sum] at hexp_lt
    have hR : ((v.map (fun i => ChenCore.cutsNat.getD i 1000)).sum : ℝ) < 1000 := by linarith
    exact_mod_cast hR
  by_cases hhi : 1000 < (v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum
  · exact Or.inl ((ChenCore.mem_allSwitchOccs_iff v).mpr ⟨hlen3, hlen15, hv9, hpw, hlo, hhi⟩)
  · right
    have hhi999 : (v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum ≤ 999 := by
      have hnot8 : 8 ∉ v := by
        intro h8
        have hsum_ge : 1000 + 81 ≤ (v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum := by
          obtain ⟨l₁, l₂, hv_eq⟩ := List.append_of_mem h8
          have hlen_other : 2 ≤ l₁.length + l₂.length := by
            have := congrArg List.length hv_eq; simp at this; omega
          have hge81 : ∀ l : List ℕ, 81 * l.length ≤ (l.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum := by
            intro l; induction l with
            | nil => simp
            | cons x xs ihl =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have hx81 : 81 ≤ ChenCore.cutsNat.getD (x + 1) 1000 := by
                match x with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
                | x + 9 => simp [ChenCore.cutsNat, List.getD]
              omega
          rw [hv_eq]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          have h8val : ChenCore.cutsNat.getD (8 + 1) 1000 = 1000 := by decide
          have h1 := hge81 l₁; have h2 := hge81 l₂; omega
        omega
      have hdvd9 : 9 ∣ (v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum := by
        have hgen : ∀ l : List ℕ, (∀ x ∈ l, x < 8) →
            9 ∣ (l.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons x xs ihl =>
            intro hxs; simp only [List.map_cons, List.sum_cons]
            have hx8 : x < 8 := hxs x List.mem_cons_self
            have h9x : 9 ∣ ChenCore.cutsNat.getD (x + 1) 1000 := by interval_cases x <;> decide
            exact dvd_add h9x (ihl fun y hy => hxs y (List.mem_cons_of_mem x hy))
        exact hgen v fun x hx => by have := hv9 x hx; have hne : x ≠ 8 := fun h => hnot8 (h ▸ hx); omega
      rcases hdvd9 with ⟨k, hk⟩; omega
    have hsum_hi_eq : ((v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum : ℝ) / 1000 =
        ∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q + 1) := by
      have hnat : (v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum =
          ∑ q ∈ m.primeFactors, ChenCore.cutsNat.getD (ChenCore.binOf N q + 1) 1000 := by
        rw [(hperm.map _).sum_eq, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe,
          Finset.coe_toList]; rfl
      rw [hnat, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by unfold ChenCore.cutR ChenCore.cutRat; push_cast; rfl
    have hm_lt : (m : ℝ) < (N : ℝ) ^ (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q + 1)) := by
      have hprod_m : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) := by
        rw [← Nat.cast_prod, prod_primeFactors_eq_self_of_sqfree_tw hm0 hsq]
      rw [hprod_m, Real.rpow_sum_of_pos hNpos]
      have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      have hlt_each : ∀ q ∈ m.primeFactors, (q : ℝ) < (N : ℝ) ^ ChenCore.cutR (ChenCore.binOf N q + 1) := by
        intro q hq
        have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
        exact (binOf_spec_of_bounds_tw (hrough q hq)
          (by exact_mod_cast lt_of_le_of_lt hqle hbd.2)).2.2
      have hprod_strict : ∀ s : Finset ℕ, s.Nonempty → (∀ q ∈ s, (0 : ℝ) < (q : ℝ)) →
          (∀ q ∈ s, (q : ℝ) < (N : ℝ) ^ ChenCore.cutR (ChenCore.binOf N q + 1)) →
          ∏ q ∈ s, (q : ℝ) < ∏ q ∈ s, (N : ℝ) ^ ChenCore.cutR (ChenCore.binOf N q + 1) := by
        intro s hs hpos hlt
        induction s using Finset.induction_on with
        | empty => simp at hs
        | insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.prod_insert hat]
          have ha_pos := hpos a (Finset.mem_insert_self a t)
          have ha_lt := hlt a (Finset.mem_insert_self a t)
          by_cases ht : t = ∅
          · subst ht; simpa using ha_lt
          · have hih := ih (Finset.nonempty_iff_ne_empty.mpr ht)
              (fun q hq => hpos q (Finset.mem_insert_of_mem hq))
              (fun q hq => hlt q (Finset.mem_insert_of_mem hq))
            have ht_pos : 0 < ∏ q ∈ t, (q : ℝ) :=
              Finset.prod_pos fun q hq => hpos q (Finset.mem_insert_of_mem hq)
            exact mul_lt_mul'' ha_lt hih ha_pos.le ht_pos.le
      exact hprod_strict m.primeFactors hne
        (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos) hlt_each
    have hexp_le : (∑ q ∈ m.primeFactors, ChenCore.cutR (ChenCore.binOf N q + 1)) ≤ 999 / 1000 := by
      rw [← hsum_hi_eq]
      have hR : ((v.map (fun i => ChenCore.cutsNat.getD (i + 1) 1000)).sum : ℝ) ≤ 999 := by exact_mod_cast hhi999
      linarith
    exact lt_of_lt_of_le hm_lt (Real.rpow_le_rpow_of_exponent_le hN1.le hexp_le)

theorem twin_sum_not_mem_allSwitchOccs_le {N h : ℕ} (hN : 2 * h + 4 ≤ N) :
    ∑ m ∈ (twinRoughSqfreeGe3Cand N h).filter (fun m => ChenCore.occVec N m ∉ ChenCore.allSwitchOccs),
        max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤
      576 * ((N : ℝ) ^ (999 / 1000 : ℝ) + 1) := by
  let S := (twinRoughSqfreeGe3Cand N h).filter (fun m => ChenCore.occVec N m ∉ ChenCore.allSwitchOccs)
  have hterm : ∀ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤ 576 := fun m hm => by
    have hmR : m ∈ twinRoughCand N h := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hbd := twinShiftedCand_mem_bounds hN (Finset.mem_filter.mp hmR).1
    have hlen : (ChenCore.occVec N m).length ≤ 15 := by
      rw [ChenCore.occVec_length]
      exact primeFactors_card_le_15_of_bounds (by omega) (by omega) hbd.2 (Finset.mem_filter.mp hmR).2
    exact max_le ((le_abs_self _).trans (ChenCore.abs_weightW_le_576 hlen)) (by norm_num)
  have hsum_le : ∑ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤ 576 * (S.card : ℝ) := by
    calc ∑ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0
        ≤ ∑ _m ∈ S, (576 : ℝ) := Finset.sum_le_sum hterm
      _ = 576 * (S.card : ℝ) := by simp [mul_comm]
  let B := ⌊(N : ℝ) ^ (999 / 1000 : ℝ)⌋₊
  have hsub : S ⊆ Finset.range (B + 1) := fun m hm => by
    have hlt := (twin_occVec_mem_allSwitchOccs_or_lt hN (Finset.mem_filter.mp hm).1).resolve_left
      (Finset.mem_filter.mp hm).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hlt.le))
  have hcardR : (S.card : ℝ) ≤ (N : ℝ) ^ (999 / 1000 : ℝ) + 1 := by
    have h1 : (S.card : ℝ) ≤ (B : ℝ) + 1 := by
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_range (B + 1))
      exact_mod_cast this
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (999 / 1000 : ℝ))]
  linarith

private def primeTupleSetTw : List (Finset ℕ) → ℕ → Finset (List ℕ)
  | [], m => if m = 1 then {[]} else ∅
  | I :: rest, m =>
      (I.filter (fun p => p.Prime ∧ p ∣ m)).biUnion fun p =>
        (primeTupleSetTw rest (m / p)).image (fun tl => p :: tl)

private lemma card_primeTupleSetTw (L : List (Finset ℕ)) (m : ℕ) :
    (primeTupleSetTw L m).card = countPrimeTuples L m := by
  induction L generalizing m with
  | nil => simp only [primeTupleSetTw, countPrimeTuples]; split_ifs <;> simp
  | cons I rest ih =>
    simp only [primeTupleSetTw, countPrimeTuples]
    rw [Finset.card_biUnion]
    · have hfilt : I.filter (fun p => p.Prime ∧ p ∣ m) = (I.filter Nat.Prime).filter (fun p => p ∣ m) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [hfilt, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      rcases Finset.mem_image.mp hl₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private lemma mem_primeTupleSetTw_of_forall₂ {L : List (Finset ℕ)} {ps : List ℕ}
    (h : List.Forall₂ (fun p I => p ∈ I ∧ p.Prime) ps L) :
    ps ∈ primeTupleSetTw L ps.prod := by
  induction h with
  | nil => simp [primeTupleSetTw]
  | @cons p I tl rest hpI hrest ih =>
    simp only [primeTupleSetTw, List.prod_cons, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨p, Finset.mem_filter.mpr ⟨hpI.1, hpI.2, dvd_mul_right p tl.prod⟩, tl, ?_, rfl⟩
    simpa [Nat.mul_div_cancel_left tl.prod hpI.2.pos] using ih

private noncomputable def validOrderingsTw (N : ℕ) : List ℕ → Finset ℕ → Finset (List ℕ)
  | [], S => if S = ∅ then {[]} else ∅
  | i :: rest, S =>
      (S.filter (fun p => ChenCore.binOf N p = i)).biUnion fun p =>
        (validOrderingsTw N rest (S.erase p)).image (fun tl => p :: tl)

private lemma foldl_mul_range_tw (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc j => acc * f j) 1 = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.prod_range_succ, ih]

private lemma occFact_cons_tw {i : ℕ} (hi : i < 9) (rest : List ℕ) :
    ChenCore.occFact (i :: rest) = (rest.count i + 1) * ChenCore.occFact rest := by
  have heq : ∀ v : List ℕ, ChenCore.occFact v = ∏ j ∈ Finset.range 9, Nat.factorial (v.count j) :=
    fun v => foldl_mul_range_tw (fun j => Nat.factorial (v.count j)) 9
  rw [heq, heq]
  have hmem : i ∈ Finset.range 9 := Finset.mem_range.mpr hi
  rw [← Finset.mul_prod_erase (Finset.range 9) _ hmem,
    ← Finset.mul_prod_erase (Finset.range 9) _ hmem]
  have hother : ∏ j ∈ (Finset.range 9).erase i, Nat.factorial ((i :: rest).count j) =
      ∏ j ∈ (Finset.range 9).erase i, Nat.factorial (rest.count j) :=
    Finset.prod_congr rfl fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)]
  rw [hother, List.count_cons_self, Nat.factorial_succ, mul_assoc]

private lemma card_validOrderingsTw (N : ℕ) :
    ∀ (v : List ℕ) (S : Finset ℕ),
      (∀ x ∈ v, x < 9) → S.card = v.length →
      (∀ j, (S.filter (fun p => ChenCore.binOf N p = j)).card = v.count j) →
      (validOrderingsTw N v S).card = ChenCore.occFact v := by
  intro v; induction v with
  | nil =>
    intro S _ hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    subst hS; simp [validOrderingsTw, ChenCore.occFact]
  | cons i rest ih =>
    intro S hv hcard hcnt
    have hi : i < 9 := hv i List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 9 := fun x hx => hv x (List.mem_cons_of_mem i hx)
    simp only [validOrderingsTw]
    rw [Finset.card_biUnion]
    · have hinner : ∀ p ∈ S.filter (fun p => ChenCore.binOf N p = i),
          ((validOrderingsTw N rest (S.erase p)).image (fun tl => p :: tl)).card =
            ChenCore.occFact rest := fun p hp => by
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hpbin : ChenCore.binOf N p = i := (Finset.mem_filter.mp hp).2
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        refine ih (S.erase p) hrest (by rw [Finset.card_erase_of_mem hpS, hcard]; simp) fun j => ?_
        by_cases hji : j = i
        · subst hji
          have hf : (S.erase p).filter (fun q => ChenCore.binOf N q = j) =
              (S.filter (fun q => ChenCore.binOf N q = j)).erase p := by
            ext q; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hf, Finset.card_erase_of_mem hp, hcnt j, List.count_cons_self]; omega
        · have hf : (S.erase p).filter (fun q => ChenCore.binOf N q = j) =
              S.filter (fun q => ChenCore.binOf N q = j) := by
            ext q; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hqS⟩, hqb⟩ => ⟨hqS, hqb⟩,
              fun ⟨hqS, hqb⟩ => ⟨⟨fun hqp => hji (by rw [← hqb, hqp, hpbin]), hqS⟩, hqb⟩⟩
          rw [hf, hcnt j, List.count_cons, beq_false_of_ne (Ne.symm hji)]; simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcnt i,
        List.count_cons_self, occFact_cons_tw hi rest]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      rcases Finset.mem_image.mp hl₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private lemma validOrderingsTw_spec (N : ℕ) :
    ∀ (v : List ℕ) (S : Finset ℕ) (ps : List ℕ),
      ps ∈ validOrderingsTw N v S →
      ps.prod = ∏ q ∈ S, q ∧ List.Forall₂ (fun p i => p ∈ S ∧ ChenCore.binOf N p = i) ps v := by
  intro v; induction v with
  | nil =>
    intro S ps hps; simp only [validOrderingsTw] at hps
    split_ifs at hps with hS
    · subst hS; have hnil := Finset.mem_singleton.mp hps; subst hnil; simp
    · simp at hps
  | cons i rest ih =>
    intro S ps hps
    simp only [validOrderingsTw, Finset.mem_biUnion, Finset.mem_image] at hps
    rcases hps with ⟨p, hp, tl, htl, rfl⟩
    have hpS := (Finset.mem_filter.mp hp).1
    have hpbin := (Finset.mem_filter.mp hp).2
    obtain ⟨hprod, hfa⟩ := ih (S.erase p) tl htl
    refine ⟨by rw [List.prod_cons, hprod, Finset.mul_prod_erase S (fun q => q) hpS],
      List.Forall₂.cons ⟨hpS, hpbin⟩ (hfa.imp fun q j hqj => ⟨Finset.mem_of_mem_erase hqj.1, hqj.2⟩)⟩

private noncomputable def cellOfTw (N p : ℕ) : ℕ :=
  Nat.floor ((Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ))

private lemma cellOfTw_spec {N p i : ℕ} (hN : 2 ≤ N)
    (hlo : (N : ℝ) ^ ChenCore.cutR i ≤ (p : ℝ)) (hhi : (p : ℝ) < (N : ℝ) ^ ChenCore.cutR (i + 1)) :
    cellOfTw N p ∈ binCellRange (gridScale N) i ∧
      cellLoR N (cellOfTw N p) ≤ (p : ℝ) ∧
      (p : ℝ) < cellHiR N (cellOfTw N p) ∧
      p ∈ cellInterval N (cellOfTw N p) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hlo
  have hdiv_pos : (0 : ℝ) < (gridDiv N : ℝ) := by have := gridDiv_pos N; positivity
  have hx_lo : ChenCore.cutR i ≤ Real.log (p : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN]; have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hlo
    rwa [Real.log_rpow hNpos] at h
  have hx_hi : Real.log (p : ℝ) / Real.log (N : ℝ) < ChenCore.cutR (i + 1) := by
    rw [div_lt_iff₀ hlogN]; have h := Real.log_lt_log hp_pos hhi
    rwa [Real.log_rpow hNpos] at h
  have hcut_mul : ∀ k : ℕ, ChenCore.cutR k * (gridDiv N : ℝ) =
      ((ChenCore.cutsNat.getD k 1000 * gridScale N : ℕ) : ℝ) := fun k => by
    unfold ChenCore.cutR ChenCore.cutRat gridDiv; push_cast; ring
  have hscale_lo : ((ChenCore.cutsNat.getD i 1000 * gridScale N : ℕ) : ℝ) ≤
      (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) := by
    rw [← hcut_mul i]; exact mul_le_mul_of_nonneg_right hx_lo hdiv_pos.le
  have hscale_hi : (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) <
      ((ChenCore.cutsNat.getD (i + 1) 1000 * gridScale N : ℕ) : ℝ) := by
    rw [← hcut_mul (i + 1)]; exact mul_lt_mul_of_pos_right hx_hi hdiv_pos
  have hmem_bin : cellOfTw N p ∈ binCellRange (gridScale N) i := by
    unfold cellOfTw binCellRange
    exact Finset.mem_Ico.mpr ⟨Nat.le_floor hscale_lo,
      (Nat.floor_lt (le_trans (Nat.cast_nonneg _) hscale_lo)).mpr hscale_hi⟩
  have hfl_le : (cellOfTw N p : ℝ) ≤ (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) :=
    Nat.floor_le (le_trans (Nat.cast_nonneg _) hscale_lo)
  have hlt_fl : (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) < ((cellOfTw N p + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have he_lo : (cellOfTw N p : ℝ) * gridStep N ≤ Real.log (p : ℝ) / Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hfl_le (gridStep_pos N).le
    rwa [mul_assoc, gridDiv_mul_step N, mul_one] at h
  have he_hi : Real.log (p : ℝ) / Real.log (N : ℝ) < ((cellOfTw N p + 1 : ℕ) : ℝ) * gridStep N := by
    have h := mul_lt_mul_of_pos_right hlt_fl (gridStep_pos N)
    rwa [mul_assoc, gridDiv_mul_step N, mul_one] at h
  have hN_logp : (N : ℝ) ^ (Real.log (p : ℝ) / Real.log (N : ℝ)) = (p : ℝ) := by
    rw [Real.rpow_def_of_pos hNpos, mul_div_cancel₀ _ hlogN.ne', Real.exp_log hp_pos]
  have hp_lo : cellLoR N (cellOfTw N p) ≤ (p : ℝ) := by
    unfold cellLoR; rw [← hN_logp]; exact Real.rpow_le_rpow_of_exponent_le hN1.le he_lo
  have hp_hi : (p : ℝ) < cellHiR N (cellOfTw N p) := by
    unfold cellHiR; rw [← hN_logp]; exact Real.rpow_lt_rpow_of_exponent_lt hN1 he_hi
  have hmem_I : p ∈ cellInterval N (cellOfTw N p) := by
    unfold cellInterval cellM1 cellM2
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hp_hi.le⟩
    have hceil_pos : 1 ≤ Nat.ceil (cellLoR N (cellOfTw N p)) :=
      Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have hle0 : cellLoR N (cellOfTw N p) ≤ 0 := Nat.ceil_eq_zero.mp h0
        have hpos0 : 0 < cellLoR N (cellOfTw N p) := Real.rpow_pos_of_pos hNpos _
        linarith
    have hceil_le : Nat.ceil (cellLoR N (cellOfTw N p)) ≤ p := Nat.ceil_le.mpr hp_lo
    omega
  exact ⟨hmem_bin, hp_lo, hp_hi, hmem_I⟩

theorem twin_max_weightW_le_totalSwitchWeight {N h m : ℕ} (hN : 2 * h + 4 ≤ N)
    (hm : m ∈ twinRoughSqfreeGe3Cand N h)
    (hv : ChenCore.occVec N m ∈ ChenCore.allSwitchOccs) :
    max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤ totalSwitchWeight N m := by
  set v := ChenCore.occVec N m
  by_cases hpos : 0 < ChenCore.weightMilli v
  · have hWpos : 0 < ChenCore.weightW v := by
      unfold ChenCore.weightW
      have : (0 : ℝ) < (ChenCore.weightMilli v : ℝ) := by exact_mod_cast hpos
      positivity
    rw [max_eq_left hWpos.le]
    have hv_pos : v ∈ posSwitchOccs := List.mem_filter.mpr ⟨hv, decide_eq_true hpos⟩
    have hsw : 1 ≤ switchWeight N v m := by
      have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
      rcases Finset.mem_filter.mp hm with ⟨hmR, hsq, _⟩
      rcases Finset.mem_filter.mp hmR with ⟨hmsh, hrough⟩
      have hbd := twinShiftedCand_mem_bounds hN hmsh
      have hm0 : m ≠ 0 := by omega
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hperm : List.Perm v (m.primeFactors.toList.map (ChenCore.binOf N)) := List.mergeSort_perm _ _
      have hcnt : ∀ j, (m.primeFactors.filter (fun p => ChenCore.binOf N p = j)).card = v.count j := fun j => by
        rw [hperm.count_eq j]
        have h1 : (m.primeFactors.toList.map (ChenCore.binOf N)).count j =
            (m.primeFactors.toList.filter (fun p => ChenCore.binOf N p == j)).length := by
          clear hperm hv hmem hm hmR hmsh hrough hbd hsq hv_pos hpos hWpos
          induction m.primeFactors.toList with
          | nil => simp
          | cons p ps ih =>
            simp only [List.map_cons, List.count_cons, List.filter_cons]
            by_cases h0 : ChenCore.binOf N p = j
            · simp [h0, ih]
            · simp [beq_false_of_ne h0, ih]
        rw [h1]
        have hnodup := (Finset.nodup_toList m.primeFactors).filter (fun p => ChenCore.binOf N p == j)
        have hto : (m.primeFactors.toList.filter (fun p => ChenCore.binOf N p == j)).toFinset =
            m.primeFactors.filter (fun p => ChenCore.binOf N p = j) := by ext p; simp
        rw [← hto, List.toFinset_card_of_nodup hnodup]
      have hcard_ord := card_validOrderingsTw N v m.primeFactors hmem.2.2.1 (ChenCore.occVec_length N m).symm hcnt
      let target := (switchBoxes N v).sigma fun r => primeTupleSetTw (r.map (cellInterval N)) m
      have hcard_le : (validOrderingsTw N v m.primeFactors).card ≤ target.card := by
        refine Finset.card_le_card_of_injOn (fun ps => ⟨ps.map (cellOfTw N), ps⟩) ?_
          (fun _ _ _ _ heq => congrArg Sigma.snd heq)
        intro ps hps
        obtain ⟨hprod_ps, hfa⟩ := validOrderingsTw_spec N v m.primeFactors ps hps
        have hprod_m : ps.prod = m := hprod_ps.trans (prod_primeFactors_eq_self_of_sqfree_tw hm0 hsq)
        have hfa_cell : List.Forall₂ (fun p i =>
            cellOfTw N p ∈ binCellRange (gridScale N) i ∧ cellLoR N (cellOfTw N p) ≤ (p : ℝ) ∧
            p ∈ cellInterval N (cellOfTw N p) ∧ p.Prime) ps v := by
          refine hfa.imp fun p i hpi => ?_
          have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpi.1
          have hple : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpi.1)
          have hbin := binOf_spec_of_bounds_tw (hrough p hpi.1) (by exact_mod_cast lt_of_le_of_lt hple hbd.2)
          rw [hpi.2] at hbin
          have hc := cellOfTw_spec (by omega) hbin.2.1 hbin.2.2
          exact ⟨hc.1, hc.2.1, hc.2.2.2, hpP⟩
        have hraw : ps.map (cellOfTw N) ∈ rawBoxGrid (gridScale N) v := by
          rw [rawBoxGrid_forall₂_binCellRange, List.forall₂_map_left_iff]
          exact hfa_cell.imp fun _ _ h => h.1
        have hsum_budget : (ps.map (cellOfTw N)).sum ≤ gridDiv N - 1 := by
          have hlo_prod : (N : ℝ) ^ (((ps.map (cellOfTw N)).sum : ℝ) * gridStep N) ≤ (ps.prod : ℝ) := by
            have h1 : ∀ l : List ℕ, (∀ p ∈ l, cellLoR N (cellOfTw N p) ≤ (p : ℝ)) →
                (N : ℝ) ^ (((l.map (cellOfTw N)).sum : ℝ) * gridStep N) ≤ (l.prod : ℝ) := by
              intro l hl; induction l with
              | nil => simp
              | cons p tl ihl =>
                simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_add, Nat.cast_mul, add_mul]
                rw [Real.rpow_add hNpos]
                exact mul_le_mul (hl p List.mem_cons_self) (ihl fun q hq => hl q (List.mem_cons_of_mem p hq))
                  (Real.rpow_nonneg hNpos.le _) (by positivity)
            exact h1 ps fun p hp => (forall₂_exists_right hfa_cell hp).choose_spec.2.2.1
          rw [hprod_m] at hlo_prod
          have hmN : (m : ℝ) < (N : ℝ) := by exact_mod_cast hbd.2
          have hexp_lt : ((ps.map (cellOfTw N)).sum : ℝ) * gridStep N < 1 := by
            by_contra hge; push Not at hge
            have : (N : ℝ) ≤ (N : ℝ) ^ (((ps.map (cellOfTw N)).sum : ℝ) * gridStep N) := by
              conv_lhs => rw [← Real.rpow_one (N : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le hN1.le hge
            linarith
          have hlt_div : ((ps.map (cellOfTw N)).sum : ℝ) < (gridDiv N : ℝ) := by
            unfold gridStep at hexp_lt
            have hdp : (0 : ℝ) < (gridDiv N : ℝ) := by have := gridDiv_pos N; positivity
            rwa [mul_one_div, div_lt_one hdp] at hexp_lt
          have hlt_nat : (ps.map (cellOfTw N)).sum < gridDiv N := by exact_mod_cast hlt_div
          omega
        have hmem_box : ps.map (cellOfTw N) ∈ switchBoxes N v := Finset.mem_filter.mpr ⟨hraw, hsum_budget⟩
        have hmem_tup : ps ∈ primeTupleSetTw ((ps.map (cellOfTw N)).map (cellInterval N)) m := by
          rw [← hprod_m]
          refine mem_primeTupleSetTw_of_forall₂ ?_
          rw [List.map_map, List.forall₂_map_right_iff]
          have hself : ∀ l : List ℕ, (∀ p ∈ l, p ∈ cellInterval N (cellOfTw N p) ∧ p.Prime) →
              List.Forall₂ (fun p q => p ∈ cellInterval N (cellOfTw N q) ∧ p.Prime) l l := by
            intro l hl; induction l with
            | nil => exact List.Forall₂.nil
            | cons p tl ihl =>
              exact List.Forall₂.cons (hl p List.mem_cons_self)
                (ihl fun q hq => hl q (List.mem_cons_of_mem p hq))
          exact hself ps fun p hp => (forall₂_exists_right hfa_cell hp).choose_spec.2.2.2
        exact Finset.mem_sigma.mpr ⟨hmem_box, hmem_tup⟩
      have htarget_card : target.card = ∑ r ∈ switchBoxes N v, countPrimeTuples (r.map (cellInterval N)) m := by
        dsimp [target]; rw [Finset.card_sigma]
        exact Finset.sum_congr rfl fun r _ => card_primeTupleSetTw _ m
      have hnat : ChenCore.occFact v ≤ ∑ r ∈ switchBoxes N v, countPrimeTuples (r.map (cellInterval N)) m := by
        linarith [hcard_ord, hcard_le, htarget_card]
      have hfact_pos : (0 : ℝ) < (ChenCore.occFact v : ℝ) := by exact_mod_cast ChenCore.occFact_pos v
      unfold switchWeight boxWeight
      rw [one_le_div hfact_pos]
      exact_mod_cast hnat
    have h1 : ChenCore.weightW v ≤ ChenCore.weightW v * switchWeight N v m := by nlinarith
    have hmem_map : ChenCore.weightW v * switchWeight N v m ∈
        posSwitchOccs.map (fun u => ChenCore.weightW u * switchWeight N u m) :=
      List.mem_map.mpr ⟨v, hv_pos, rfl⟩
    have hnn : ∀ x ∈ posSwitchOccs.map (fun u => ChenCore.weightW u * switchWeight N u m), 0 ≤ x := by
      intro x hx; rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact mul_nonneg (posSwitchOccs_weightW_pos hu).le (switchWeight_nonneg N u m)
    exact h1.trans (List.single_le_sum hnn _ hmem_map)
  · have hWle : ChenCore.weightW v ≤ 0 := by
      unfold ChenCore.weightW
      have hle : ChenCore.weightMilli v ≤ 0 := not_lt.mp hpos
      have hR : (ChenCore.weightMilli v : ℝ) ≤ 0 := by exact_mod_cast hle
      linarith
    rw [max_eq_right hWle]
    exact totalSwitchWeight_nonneg N m

end ChenTwin2h
