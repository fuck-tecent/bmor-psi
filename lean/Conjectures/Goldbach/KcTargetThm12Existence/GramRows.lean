import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.RawOverlap
import Conjectures.Goldbach.KcTargetThm12Existence.StoreProductCount
import Conjectures.Goldbach.KcTargetThm12Existence.StoreDivisorBudget
import Conjectures.Goldbach.KcTargetThm12Existence.OverlapBudget
import Conjectures.Goldbach.KcTargetThm12Existence.StrongStateFrame
import Conjectures.Goldbach.KcTargetThm12Existence.StoreSameTop

open scoped BigOperators
open ChowlaRUON ChowlaRMC Classical

noncomputable section


namespace KcThm26.CM.MomentParams

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 5000000 in
def overlapPairs (m : ℕ) (n : P.Memory) (r : P.StoreRow) :
    Finset (P.states × P.StoreRow) :=
  Finset.univ.filter (fun v => P.storeBlockOn P.strongGood m n r v.1 ≠ 0 ∧
    P.storeBlockOn P.strongGood m n v.2 v.1 ≠ 0)

set_option maxHeartbeats 5000000 in
def rightDeparture (v : P.states × P.StoreRow) : ℕ :=
  departing v.2.1.1.val v.1.val

set_option maxHeartbeats 5000000 in
def padQuotient (r : P.StoreRow) (v : P.states × P.StoreRow) : ℕ :=
  r.2.val / r.2.val.gcd v.2.2.val

set_option maxHeartbeats 5000000 in
private theorem subset_liveColumns {m : ℕ} {n : P.Memory} {r : P.StoreRow}
    {v : P.states × P.StoreRow} (h : v ∈ P.overlapPairs m n r) :
    v.1 ∈ P.liveColumns m n r := by
  have h₁ := P.storeBlockOn_nonzero (Finset.mem_filter.mp h).2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁.2.2⟩

set_option maxHeartbeats 5000000 in
private theorem commonPad_of_quotient_one {D d d' : ℕ} (_hD : 1 ≤ D) (hd : D ≤ d)
    (hd' : D ≤ d') (hdhi : d' < 2 * D) (he : d / d.gcd d' = 1) : d' = d := by
  have hgdd : d.gcd d' ∣ d := Nat.gcd_dvd_left _ _
  have hEq : d.gcd d' = d := by simpa only [he, mul_one] using Nat.mul_div_cancel' hgdd
  obtain ⟨q, hq⟩ : d ∣ d' := hEq ▸ Nat.gcd_dvd_right d d'
  have hq1 : q = 1 := by
    by_contra hne
    have hqp : q ≠ 0 := fun hx => by simp [hx] at hq; omega
    have hq2 : 2 ≤ q := by omega
    have hh := Nat.mul_le_mul hd hq2
    omega
  simpa [hq1] using hq

set_option maxHeartbeats 5000000 in
private theorem incoming_rev_eq_departure (v : P.states × P.StoreRow) :
    incoming v.1.val v.2.1.1.val = P.rightDeparture v := by
  simp [incoming, departing, divisor, rightDeparture, Nat.gcd_comm]

set_option maxHeartbeats 5000000 in
theorem overlapPairs_count_eq (m : ℕ) (n : P.Memory) (r : P.StoreRow) :
    ∑ r' : P.StoreRow, ∑ v : P.states,
      P.storeBlockOn P.strongGood m n r v * P.storeBlockOn P.strongGood m n r' v =
    ((P.overlapPairs m n r).card : ℝ) := by
  classical
  have he : ∀ a : P.StoreRow, ∀ v : P.states, P.storeBlockOn P.strongGood m n a v =
      if P.storeBlockOn P.strongGood m n a v ≠ 0 then 1 else 0 := by
    intro a v
    unfold storeBlockOn storeBlock
    split <;> simp
  rw [Finset.sum_comm]
  let f : P.states × P.StoreRow → ℝ := fun v =>
    P.storeBlockOn P.strongGood m n r v.1 * P.storeBlockOn P.strongGood m n v.2 v.1
  change (∑ x, ∑ y, f (x, y)) = _
  rw [← Fintype.sum_prod_type f]
  dsimp only [f]
  unfold overlapPairs
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  push_cast
  conv_lhs =>
    rw [he r v.1, he v.2 v.1]
  by_cases h1 : P.storeBlockOn P.strongGood m n r v.1 ≠ 0 <;>
    by_cases h2 : P.storeBlockOn P.strongGood m n v.2 v.1 ≠ 0 <;> simp [h1, h2]

set_option maxHeartbeats 5000000 in
/-- Upper bound for a Gram row, given the changed-pad estimates. -/
theorem gram_row_of_changed_count {m : ℕ} (n : P.Memory) (r : P.StoreRow)
    (hH : 4 ≤ P.H) (hYH : 4 * P.Y ≤ P.H) (hY : 1 ≤ P.Y) (hD : 1 ≤ P.D)
    (hs : 0 < P.s) (hJ : P.Jp = Finset.range P.k) (hJn : P.Jp.Nonempty)
    (hmark : 16 ≤ Real.exp (P.logScale (P.Jp.max' hJn)))
    (hsmall : (P.Jn : ℝ) * Real.exp (-P.firstScale) ≤ 1)
    (hBudget : (m : ℝ) ^ P.k *
      ((P.Y : ℝ) ^ (-(1 : ℝ) / 5) + (P.slotNumber : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
        (2 : ℝ) ^ P.k * ((P.Jn : ℝ) * Real.exp (-P.firstScale))) ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hChange : ∀ (b' e : ℕ), e ≠ 1 →
      b' ≠ r.1.1.val.2 / r.2.val →
      factors P.lam P.H P.Jp b' (P.Jp.max' hJn) ≠
        factors P.lam P.H P.Jp (r.1.1.val.2 / r.2.val) (P.Jp.max' hJn) →
      (((P.overlapPairs m n r).filter (fun v =>
        P.rightDeparture v = b' ∧ P.padQuotient r v = e)).card : ℝ) ≤
        C * ((P.Y : ℝ) ^ (199 / 200 : ℝ) + (P.Y : ℝ) / e)) :
    ∑ r' : P.StoreRow, ∑ v : P.states,
      P.storeBlockOn P.strongGood m n r v * P.storeBlockOn P.strongGood m n r' v ≤
        (132 + (1 + 8192 * 96) * (2 * 10 ^ 12 + 1) + C) * (P.Y : ℝ) := by
  classical
  rw [P.overlapPairs_count_eq]
  let S := P.overlapPairs m n r
  obtain hEmpty | ⟨v₀, hv₀⟩ := S.eq_empty_or_nonempty
  · change (S.card : ℝ) ≤ _
    rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    positivity
  let d := r.2.val
  let b := r.1.1.val.2 / d
  let top := P.Jp.max' hJn
  let p₀ := factors P.lam P.H P.Jp b top
  let sameLarge := fun v : P.states × P.StoreRow =>
    factors P.lam P.H P.Jp (P.rightDeparture v) top = p₀
  have hl (v) (hv : v ∈ S) : P.liveInBlock m n r v.1 :=
    (P.storeBlockOn_nonzero (Finset.mem_filter.mp hv).2.1).2.2
  have hr (v) (hv : v ∈ S) : P.liveInBlock m n v.2 v.1 :=
    (P.storeBlockOn_nonzero (Finset.mem_filter.mp hv).2.2).2.2
  have hDd : P.D ≤ d := by
    rw [show d = divisor r.1.1.val v₀.1.val from (hl v₀ hv₀).1]
    exact (hl v₀ hv₀).2.1.2.2.1
  have hdpos : 0 < d := (zero_lt_one.trans_le hD).trans_le hDd
  have hbA := (Finset.mem_filter.mp (hl v₀ hv₀).2.1.1).2
  have hbEq : departing r.1.1.val v₀.1.val = b := by
    dsimp [departing, b, d]
    rw [(hl v₀ hv₀).1]
  change IsActiveProd P.lam P.H P.Jp (departing r.1.1.val v₀.1.val) at hbA
  rw [hbEq] at hbA
  have hpMark := (factors_spec hbA).1 top (Finset.max'_mem _ _)
  have pp : p₀.Prime := hpMark.1
  letI : Fact p₀.Prime := ⟨pp⟩
  have hp16 : 16 ≤ p₀ := by exact_mod_cast hmark.trans hpMark.2.2.1.le
  have hSame : ((S.filter sameLarge).card : ℝ) ≤ 132 * (P.Y : ℝ) := by
    have hi : Set.InjOn Prod.fst (↑(S.filter sameLarge) : Set (P.states × P.StoreRow)) := by
      intro v hv w hw he
      have hvS := (Finset.mem_filter.mp hv).1
      have hwS := (Finset.mem_filter.mp hw).1
      have hvSame := (Finset.mem_filter.mp hv).2
      have hwSame := (Finset.mem_filter.mp hw).2
      let A : Finset P.StoreRow := Finset.univ.filter (fun r' => P.liveInBlock m n r' v.1 ∧
        P.incomingFactor v.1.val r'.1.1.val top = p₀)
      have hvA : v.2 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr v hvS, by
        unfold incomingFactor
        rw [P.incoming_rev_eq_departure v]
        exact hvSame⟩
      have hwA : w.2 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hr w hwS, by
        rw [he]
        unfold incomingFactor
        rw [P.incoming_rev_eq_departure w]
        exact hwSame⟩
      exact Prod.ext he ((Finset.card_le_one.mp
        (P.sameLargest_card n v.1 hH hYH hJn hs hmark p₀ hp16)) _ hvA _ hwA)
    have h := Finset.card_le_card_of_injOn Prod.fst (t := P.liveColumns m n r)
      (fun _ hv => P.subset_liveColumns (Finset.mem_filter.mp hv).1) hi
    exact_mod_cast h.trans (P.liveColumns_card m n r hs hY)
  have hm : (P.support n).card ≤ m := (hl v₀ hv₀).2.2.2.2.1
  have hJcard : P.Jp.card = P.k := by rw [hJ, Finset.card_range]
  have hdProd : IsProdCard P.lam P.H P.Jp (P.Jn) d := by
    rw [show d = divisor r.1.1.val v₀.1.val from (hl v₀ hv₀).1]
    exact (P.allowed_arithmetic hH r.1.1.property v₀.1.property (hl v₀ hv₀).2.1).2.1
  apply KCSevenOverlap.overlap_card_le S sameLarge P.rightDeparture (P.padQuotient r)
    (P.storedProducts n) (P.storeOverlapDivisors d)
    (Y := (P.Y : ℝ)) (A := 132) (D := (1 + 8192 * 96) * (2 * 10 ^ 12 + 1)) (C := C)
    (M := (m : ℝ) ^ P.k) (R := (P.slotNumber : ℝ))
    (Jδ := (P.Jn : ℝ) * Real.exp (-P.firstScale)) (K := (2 : ℝ) ^ P.k)
  · exact_mod_cast (zero_lt_one.trans_le hY)
  · norm_num
  · norm_num
  · exact hC
  · positivity
  · positivity
  · positivity
  · positivity
  · exact_mod_cast P.storedProducts_card n m hJcard hm
  · exact_mod_cast P.storeOverlapDivisors_card d hH hJ hdProd
  · simpa only [mul_assoc] using P.storeOverlapDivisors_reciprocal d hH hJ hdProd hsmall
  · exact hSame
  · intro v hv _
    exact P.departing_mem_storedProducts hH (hr v hv)
  · intro v hv _ he
    have hdne : r.2.val ≠ v.2.2.val := by
      intro h
      have hDd : d / d = 1 := Nat.div_self hdpos
      exact he (by simpa [padQuotient, ← h, d] using hDd)
    have hL : P.storeBlock m n r v.1 ≠ 0 := by
      simp [storeBlock, (hl v hv).1, (hl v hv).2]
    have hR : P.storeBlock m n v.2 v.1 ≠ 0 := by
      simp [storeBlock, (hr v hv).1, (hr v hv).2]
    have hh := P.storePairLabels_split hH hdne hL hR
    exact hh.mem_storeOverlapDivisors P hJ
  · intro b' hb'
    by_cases hb : b' = b
    · have he : S.filter (fun v => ¬sameLarge v ∧ P.rightDeparture v = b' ∧ P.padQuotient r v = 1) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have h := (Finset.mem_filter.mp hv).2
        exact h.1 (by simp [sameLarge, h.2.1, hb, p₀])
      rw [he, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hCount := P.same_pad_card r
        (S.filter (fun v => ¬sameLarge v ∧ P.rightDeparture v = b' ∧ P.padQuotient r v = 1))
        hY hH hs hdpos b' hb (fun v hv => by
          obtain ⟨hv', _, hbp, he⟩ := Finset.mem_filter.mp hv
          have hL := hl v hv'
          have hR := hr v hv'
          refine ⟨hL, hR, ?_, hbp⟩
          exact commonPad_of_quotient_one hD (hL.1.symm ▸ hL.2.1.2.2.1)
            (hR.1.symm ▸ hR.2.1.2.2.1) (hR.1.symm ▸ hR.2.1.2.2.2.1) he)
      simpa only [mul_assoc] using hCount
  · intro b' hb' e he
    let T := S.filter (fun v => ¬sameLarge v ∧ P.rightDeparture v = b' ∧
          P.padQuotient r v ≠ 1 ∧ P.padQuotient r v = e)
    change (T.card : ℝ) ≤ _
    obtain hz | ⟨v, hv⟩ := T.eq_empty_or_nonempty
    · rw [hz, Finset.card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨_, hne, hb, hn, hv'⟩ := Finset.mem_filter.mp hv
      have hn' : e ≠ 1 := hv' ▸ hn
      have hp' : factors P.lam P.H P.Jp b' top ≠ p₀ := by
        simpa [sameLarge, hb] using hne
      have hbn : b' ≠ b := fun h => hp' (h ▸ rfl)
      have hsub : T ⊆ (P.overlapPairs m n r).filter
            (fun v => P.rightDeparture v = b' ∧ P.padQuotient r v = e) := by
        intro w hw
        obtain ⟨hw', _, hb, _, he⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hw', hb, he⟩
      exact (show (T.card : ℝ) ≤ _ from by exact_mod_cast Finset.card_le_card hsub).trans
        (hChange b' e hn' hbn hp')
  · exact hBudget

set_option maxHeartbeats 5000000 in
/-- The uniform Gram row estimate for the full store/store block. -/
theorem exists_strong_gram_row :
    ∃ Y₀ Q : ℝ, 1 ≤ Y₀ ∧ 0 < Q ∧
    ∀ (P : MomentParams) (m : ℕ) (n : P.Memory) (r : P.StoreRow),
      Y₀ ≤ (P.Y : ℝ) → 4 ≤ P.H → 4 * P.Y ≤ P.H → 1 ≤ P.D → 0 < P.s →
      P.Jp = Finset.range P.k → ∀ hJn : P.Jp.Nonempty,
      16 ≤ Real.exp (P.logScale (P.Jp.max' hJn)) → 0 ≤ P.lam 1 →
      (∀ i < P.Jp.max' hJn, 7 * P.lam (i + 1) ≤ P.lam (i + 2)) →
      (P.Jn : ℝ) * Real.exp (-P.firstScale) ≤ 1 →
      (m : ℝ) ^ P.k *
        ((P.Y : ℝ) ^ (-(1 : ℝ) / 5) + (P.slotNumber : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
          (2 : ℝ) ^ P.k * ((P.Jn : ℝ) * Real.exp (-P.firstScale))) ≤ 1 →
      ∑ r' : P.StoreRow, ∑ v : P.states,
        P.storeBlockOn P.strongGood m n r v * P.storeBlockOn P.strongGood m n r' v ≤
        Q * (P.Y : ℝ) := by
  classical
  obtain ⟨Y₀, C₁, hy₀, hC₁, hTop⟩ := exists_store_changed_top_bound_strong
  let C₂ : ℝ := 33 * 20000 * (8192 + 2)
  let C := C₁ + C₂
  have hC : 0 ≤ C := by dsimp [C, C₂]; positivity
  refine ⟨Y₀, 132 + (1 + 8192 * 96) * (2 * 10 ^ 12 + 1) + C, hy₀, by positivity, ?_⟩
  intro P m n r hY hH hYH hD hs hJ hJn hmark hLam hStep hsmall hBudget
  have hY' : 1 ≤ P.Y := by exact_mod_cast hy₀.trans hY
  apply P.gram_row_of_changed_count n r hH hYH hY' hD hs hJ hJn hmark hsmall hBudget C hC
  intro b e hene _ hDifferent
  let S := (P.overlapPairs m n r).filter
    (fun v => P.rightDeparture v = b ∧ P.padQuotient r v = e)
  have hRHS : 0 ≤ (P.Y : ℝ) ^ (199 / 200 : ℝ) + (P.Y : ℝ) / e := by positivity
  obtain hEmpty | ⟨v₀, hv₀⟩ := S.eq_empty_or_nonempty
  · change (S.card : ℝ) ≤ _
    rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hC hRHS
  let t := P.Jp.max' hJn
  have ht : t ∈ P.Jp := Finset.max'_mem _ _
  have hLower : P.Jp.erase t ⊆ Finset.range t := by
    intro i hi
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_range.mpr (lt_of_le_of_ne (Finset.le_max' P.Jp i hin) hne)
  have hS : ∀ a ∈ S, P.liveInBlock m n r a.1 ∧ P.liveInBlock m n a.2 a.1 ∧
      (P.storePairLabels r a.2 a.1).b' = b ∧ (P.storePairLabels r a.2 a.1).e = e := by
    intro a ha
    obtain ⟨haS, hab, hae⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hL, hR⟩ := Finset.mem_filter.mp haS
    exact ⟨(P.storeBlockOn_nonzero hL).2.2, (P.storeBlockOn_nonzero hR).2.2, hab, hae⟩
  have hvS := (Finset.mem_filter.mp hv₀).1
  have hStrong : P.strongGood r.1.1 :=
    (P.storeBlockOn_nonzero (Finset.mem_filter.mp hvS).2.1).1
  have hL := (hS v₀ hv₀).1
  have hR := (hS v₀ hv₀).2.1
  have hdpos : 0 < r.2.val := by
    rw [hL.1]
    exact (zero_lt_one.trans_le hD).trans_le hL.2.1.2.2.1
  have hne : r.2.val ≠ v₀.2.2.val := by
    intro he
    exact hene (by simpa [StorePairLabels.e, StorePairLabels.g, storePairLabels, ← he,
      (Nat.div_self hdpos)] using (hS v₀ hv₀).2.2.2.symm)
  have hL' : P.storeBlock m n r v₀.1 ≠ 0 := by simp [storeBlock, hL.1, hL.2]
  have hR' : P.storeBlock m n v₀.2 v₀.1 ≠ 0 := by simp [storeBlock, hR.1, hR.2]
  have he : 1 < e := by
    rw [← (hS v₀ hv₀).2.2.2]
    exact (P.storePairLabels_split hH hne hL' hR').e_one_lt
  change (S.card : ℝ) ≤ _
  by_cases hc : t ∈ P.storeChangedIndices e
  · have hbound := hTop P m n r S b e t hY hH hs he hLower hLam hStep hc hStrong hS
    exact hbound.trans (mul_le_mul (le_add_of_nonneg_right (by dsimp [C₂]; norm_num))
      (le_add_of_nonneg_right (by positivity)) (by positivity) hC)
  · have hbound := P.store_same_top_bound m n r S b e t hY' hH hs he ht hLower hLam hStep hc
      (Ne.symm hDifferent) hStrong hS
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) hRHS)


end KcThm26.CM.MomentParams
