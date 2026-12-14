import Conjectures.Erdos.P1017.Part012

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- MultipartiteDensitySelection
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteDust
theorem value_le_one {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) : value p s ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max s 0)
  have hn0 : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right s 0) hn)
  have hsn : s ≤ n := (le_max_left _ _).trans hn.le
  have herror := (DustPaddedCells.finite_cell_value_error p hp s hs n hn0 hsn).1
  have hbound := Selector.value_le_one _ (DustPaddedCells.target_cube p hp s hs n hn0 hsn)
  linarith
end Erdos1017.MultipartiteDust
namespace Erdos1017.MultipartiteCountableDual
theorem value_le_one (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) : value p s ≤ 1 := by
  obtain ⟨D, hD, heq⟩ := exists_value_eq p hp hsum s
  rw [heq]
  apply le_of_tendsto (objective_restrict_tendsto p hp hsum s hD.1)
  apply Filter.Eventually.of_forall
  intro n
  exact (MultipartiteDust.objective_le_value (fun i : Fin n => p i.val) s
    (restrict n D) (restrict_mem_feasible hD n)).trans
      (MultipartiteDust.value_le_one _ (fun i => ⟨hp i.val, hp1 i.val⟩) s hs)
end Erdos1017.MultipartiteCountableDual
namespace Erdos1017.MultipartiteProfiles
theorem limitValue_le_one {L : ℝ} {x : Profile} (hx : x ∈ space L) : limitValue x ≤ 1 := by
  apply le_of_tendsto ((finiteValue_tendstoUniformlyOn L).tendsto_at hx)
  exact Filter.Eventually.of_forall fun n => MultipartiteDust.value_le_one
    (fun i : Fin n => x.2 i.val) (fun i => ⟨hx.1.1.2 i.val, hx.1.2.2 i.val⟩)
    (residual n x) (residual_nonneg hx n)
def normalizedValue (x : Profile) : ℝ := limitValue x / (1 + x.1) ^ 2
def densityFiber (L ε : ℝ) : Set Profile :=
  space L ∩ {x | 1 + (∑' i, (x.2 i) ^ 2) = 2 * ε * (1 + x.1) ^ 2}
theorem normalizedValue_continuousOn (L : ℝ) : ContinuousOn normalizedValue (space L) := by
  apply (limitValue_continuousOn L).div (by fun_prop)
  intro x hx
  have hx0 : 0 ≤ x.1 := hx.1.1.1
  positivity
theorem densityFiber_isCompact (L ε : ℝ) : IsCompact (densityFiber L ε) := by
  have hc : ContinuousOn (fun x : Profile =>
      1 + (∑' i, (x.2 i) ^ 2) - 2 * ε * (1 + x.1) ^ 2) (space L) :=
    (continuousOn_const.add (squareMoment_continuousOn L)).sub (by fun_prop)
  have hclosed := hc.preimage_isClosed_of_isClosed (space_isCompact L).isClosed
    (isClosed_singleton (x := (0 : ℝ)))
  apply (space_isCompact L).of_isClosed_subset
  · simpa only [densityFiber, Set.preimage, Set.mem_singleton_iff, sub_eq_zero] using hclosed
  · exact Set.inter_subset_left
theorem exists_density_maximum (L ε : ℝ) (hne : (densityFiber L ε).Nonempty) :
    ∃ x ∈ densityFiber L ε, ∀ y ∈ densityFiber L ε, normalizedValue y ≤ normalizedValue x := by
  exact (densityFiber_isCompact L ε).exists_isMaxOn hne
    ((normalizedValue_continuousOn L).mono Set.inter_subset_left)
theorem exists_density_representative_of_above_missing
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hsum : Summable p)
    (s : ℝ) (hs : 0 ≤ s) (ε : ℝ) (hε : 0 < ε)
    (hmoment : 1 + (∑' i, (p i) ^ 2) = 2 * ε * (1 + (s + ∑' i, p i)) ^ 2)
    (hvalue : ε < MultipartiteCountableDual.value p s / (1 + (s + ∑' i, p i)) ^ 2) :
    ∃ x ∈ densityFiber (1 / Real.sqrt ε - 1) ε,
      x.1 = s + (∑' i, p i) ∧ dust x = s ∧
      (∑' i, (x.2 i) ^ 2) = (∑' i, (p i) ^ 2) ∧
      MultipartiteCountableDual.value p s / (1 + (s + ∑' i, p i)) ^ 2 = normalizedValue x := by
  have hT : 0 ≤ s + ∑' i, p i := add_nonneg hs (tsum_nonneg hp)
  have hden : 0 < 1 + (s + ∑' i, p i) := by linarith
  have hden2 : 0 < (1 + (s + ∑' i, p i)) ^ 2 := sq_pos_of_pos hden
  have hv := (lt_div_iff₀ hden2).mp hvalue
  have hbound := MultipartiteCountableDual.value_le_one p hp hp1 hsum s hs
  have hQ : (∑' i, (p i) ^ 2) ≤ 1 := by nlinarith
  have hsqrt : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hprod : Real.sqrt ε * (1 + (s + ∑' i, p i)) < 1 := by
    have heq : (Real.sqrt ε * (1 + (s + ∑' i, p i))) ^ 2 =
        ε * (1 + (s + ∑' i, p i)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hε.le]
    nlinarith [mul_pos hsqrt hden]
  have hL : s + (∑' i, p i) ≤ 1 / Real.sqrt ε - 1 := by
    have h := (lt_div_iff₀ hsqrt).mpr (show (1 + (s + ∑' i, p i)) * Real.sqrt ε < 1 by
      nlinarith [hprod])
    linarith
  obtain ⟨x, hx, hxT, hxs, hxQ, hxvalue⟩ := exists_sorted_representative
    p hp hp1 hsum s hs (1 / Real.sqrt ε - 1) hL hQ
  refine ⟨x, ⟨hx, ?_⟩, hxT, hxs, hxQ, ?_⟩
  · change 1 + (∑' i, (x.2 i) ^ 2) = 2 * ε * (1 + x.1) ^ 2
    rw [hxT, hxQ]
    exact hmoment
  · simp only [normalizedValue, hxT, hxvalue]
theorem normalized_value_le_density_maximum {ε : ℝ} (hε : 0 < ε) {x : Profile}
    (hmax : ∀ y ∈ densityFiber (1 / Real.sqrt ε - 1) ε, normalizedValue y ≤ normalizedValue x)
    (hxvalue : ε ≤ normalizedValue x)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hsum : Summable p)
    (s : ℝ) (hs : 0 ≤ s)
    (hmoment : 1 + (∑' i, (p i) ^ 2) = 2 * ε * (1 + (s + ∑' i, p i)) ^ 2) :
    MultipartiteCountableDual.value p s / (1 + (s + ∑' i, p i)) ^ 2 ≤ normalizedValue x := by
  by_cases hsmall : MultipartiteCountableDual.value p s / (1 + (s + ∑' i, p i)) ^ 2 ≤ ε
  · exact hsmall.trans hxvalue
  · obtain ⟨y, hy, _, _, _, hyvalue⟩ := exists_density_representative_of_above_missing
      p hp hp1 hsum s hs ε hε hmoment (lt_of_not_ge hsmall)
    rw [hyvalue]
    exact hmax y hy
theorem normalized_objective_le_density_maximum {ε : ℝ} (hε : 0 < ε) {x : Profile}
    (hmax : ∀ y ∈ densityFiber (1 / Real.sqrt ε - 1) ε, normalizedValue y ≤ normalizedValue x)
    (hxvalue : ε ≤ normalizedValue x)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hsum : Summable p)
    (s : ℝ) (hs : 0 ≤ s)
    (hmoment : 1 + (∑' i, (p i) ^ 2) = 2 * ε * (1 + (s + ∑' i, p i)) ^ 2)
    {D : MultipartiteCountableDual.Coefficients} (hD : D ∈ MultipartiteCountableDual.feasible) :
    MultipartiteCountableDual.objective p s D / (1 + (s + ∑' i, p i)) ^ 2 ≤ normalizedValue x := by
  have hden : 0 < (1 + (s + ∑' i, p i)) ^ 2 := by
    have hT : 0 ≤ s + ∑' i, p i := add_nonneg hs (tsum_nonneg hp)
    positivity
  exact ((div_le_div_iff_of_pos_right hden).mpr
    (MultipartiteCountableDual.objective_le_value p hp hsum s hD)).trans
      (normalized_value_le_density_maximum hε hmax hxvalue p hp hp1 hsum s hs hmoment)
theorem exists_density_strict_optimum (L ε : ℝ) (hne : (densityFiber L ε).Nonempty) :
    ∃ x ∈ densityFiber L ε,
      (∀ y ∈ densityFiber L ε, normalizedValue y ≤ normalizedValue x) ∧
      (∀ y ∈ momentFiber L x.1 (∑' k, (x.2 k) ^ 2),
        limitValue y = limitValue x → dust y ≤ dust x) ∧
      ∃ D ∈ MultipartiteCountableDual.feasible,
        MultipartiteCountableDual.objective x.2 (dust x) D = limitValue x ∧
        ∀ i j, i ≠ j → 0 < x.2 i → 0 < x.2 j →
          -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) <
            min (MultipartiteCountableDual.repeatPenalty D i)
              (MultipartiteCountableDual.repeatPenalty D j) ∧ MultipartiteCountableDual.head D i < 1 := by
  obtain ⟨z, hz, hzmax⟩ := exists_density_maximum L ε hne
  obtain ⟨x, hx, hxmax, hxdust, D, hD, hopt, hstrict⟩ :=
    MultipartiteCountableDual.exists_greatest_dust_strict_optimum L z.1
      (∑' k, (z.2 k) ^ 2) ⟨z, hz.1, rfl, rfl⟩
  have hxdensity : x ∈ densityFiber L ε := by
    refine ⟨hx.1, ?_⟩
    change 1 + (∑' k, (x.2 k) ^ 2) = 2 * ε * (1 + x.1) ^ 2
    rw [hx.2.1, hx.2.2]
    exact hz.2
  have hden : 0 < (1 + z.1) ^ 2 := by
    have hz0 : 0 ≤ z.1 := hz.1.1.1.1
    positivity
  have hzle : normalizedValue z ≤ normalizedValue x := by
    unfold normalizedValue
    rw [hx.2.1]
    exact (div_le_div_iff_of_pos_right hden).mpr (hxmax z ⟨hz.1, rfl, rfl⟩)
  refine ⟨x, hxdensity, fun y hy => (hzmax y hy).trans hzle, ?_, D, hD, hopt, hstrict⟩
  simpa only [hx.2.1, hx.2.2] using hxdust
theorem above_missing_density_bounds {L ε : ℝ} {x : Profile}
    (hx : x ∈ densityFiber L ε) (hε : 0 < ε) (hvalue : ε < normalizedValue x) :
    (∑' i, (x.2 i) ^ 2) < 1 ∧ Real.sqrt ε < 1 / (1 + x.1) := by
  have hden : 0 < 1 + x.1 := by linarith [hx.1.1.1.1]
  have hden2 : 0 < (1 + x.1) ^ 2 := sq_pos_of_pos hden
  have hv : ε * (1 + x.1) ^ 2 < limitValue x := (lt_div_iff₀ hden2).mp hvalue
  have hbound := limitValue_le_one hx.1
  have hmoment : 1 + (∑' i, (x.2 i) ^ 2) = 2 * ε * (1 + x.1) ^ 2 := hx.2
  constructor
  · nlinarith [hmoment]
  · apply (Real.sqrt_lt hε.le (by positivity : (0 : ℝ) ≤ 1 / (1 + x.1))).mpr
    have hanchor : ε < 1 / (1 + x.1) ^ 2 :=
      (lt_div_iff₀ hden2).mpr (hv.trans_le hbound)
    simpa only [div_pow, one_pow] using hanchor
end Erdos1017.MultipartiteProfiles
end
end
-- DustUnboundedDual
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteDust
theorem insertHead_tests {m : ℕ} (i : Fin (m + 1)) (C : Coefficients m)
    (hC : ∀ X k, charge C X k ≤ 1) : ∀ X k, charge (insertHead i C) X k ≤ 1 := by
  intro X k
  rw [DustCellBridge.charge_eq_objective, insertHead_objective]
  have h := hC (i.removeNth X) k
  rw [DustCellBridge.charge_eq_objective] at h
  exact h
theorem restrictedDual_feasible_of_tests {m : ℕ} (C : Coefficients m)
    (hC : ∀ X k, charge C X k ≤ 1) (S : Finset (Fin m)) :
    Selector.DualFeasible (DustCellRestriction.restrictedDual C S) := by
  intro X
  let Y : Selector.Selection m := fun i => if i ∈ S then false else X i
  let k : ℕ := ∑ i, if i ∈ S then if X i then 1 else 0 else 0
  have hY : (fun i => Selector.bit (Y i)) =
      DustCellBridge.maskedMass S (fun i => Selector.bit (X i)) := by
    funext i
    by_cases hi : i ∈ S <;> simp [Y, DustCellBridge.maskedMass, Selector.bit, hi]
  have hk : (k : ℝ) = DustCellRestriction.cellMass S (fun i => Selector.bit (X i)) := by
    unfold k DustCellRestriction.cellMass
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> cases hX : X i <;>
      simp [DustCellRestriction.cell, Selector.bit, hi]
  have hdiag : (∑ i, DustCellRestriction.cell S i * Selector.bit (X i) ^ 2) =
      DustCellRestriction.cellMass S (fun i => Selector.bit (X i)) := by
    apply Finset.sum_congr rfl
    intro i _
    cases hX : X i <;> simp [Selector.bit, hX]
  have heq : Selector.quadratic (DustCellRestriction.restrictedDual C S) X = charge C Y k := by
    rw [Selector.quadratic, DustCellRestriction.restrictedDual_objective,
      DustCellBridge.charge_eq_objective, hY, hk, hdiag]
  rw [heq]
  exact hC Y k
end Erdos1017.MultipartiteDust
namespace Erdos1017.MultipartiteCountableDual
theorem restrict_extendZero_tests_of_le {m : ℕ} (C : MultipartiteDust.Coefficients m)
    (hC : ∀ X k, MultipartiteDust.charge C X k ≤ 1) (N : ℕ) (hmN : m ≤ N) :
    ∀ X k, MultipartiteDust.charge (restrict N (extendZero C)) X k ≤ 1 := by
  induction N, hmN using Nat.le_induction with
  | base => simpa only [restrict_extendZero] using hC
  | @succ N hmN ih =>
    rw [restrict_extendZero_succ C N hmN]
    exact MultipartiteDust.insertHead_tests (Fin.last N) _ ih
end Erdos1017.MultipartiteCountableDual
namespace Erdos1017.MultipartiteDust
theorem objective_le_value_of_tests {m : ℕ} (C : Coefficients m)
    (hC : ∀ X k, charge C X k ≤ 1) (hpen : 0 ≤ penalty C)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    objective p s C ≤ value p s := by
  have hcell (n : ℕ) (hn : 0 < n) (hsn : s ≤ n) :
      objective p s C ≤ Selector.value (DustPaddedCells.target p s n) := by
    let F := MultipartiteCountableDual.restrict (m + n) (MultipartiteCountableDual.extendZero C)
    let S := DustPaddedCells.cells m n
    have hF : ∀ X k, charge F X k ≤ 1 :=
      MultipartiteCountableDual.restrict_extendZero_tests_of_le C hC (m + n) (Nat.le_add_right _ _)
    have hdual := Selector.objective_le_value (DustPaddedCells.target p s n)
      (DustCellRestriction.restrictedDual F S) (DustPaddedCells.target_cube p hp s hs n hn hsn)
      (restrictedDual_feasible_of_tests F hF S)
    obtain ⟨hmask, hmass, hsquare⟩ := DustCellRestriction.uniform_cell_moments S
      (DustPaddedCells.cells_nonempty m n hn) (Fin.append p (fun _ : Fin n => 0)) s
      (DustPaddedCells.padded_zero p)
    change Selector.objective (fun i => Fin.append p (fun _ : Fin n => 0) i +
      s * Selector.uniformCellWeights S i) (DustCellRestriction.restrictedDual F S) ≤ _ at hdual
    rw [DustCellRestriction.restrictedDual_objective, hmask, hmass, hsquare] at hdual
    let q : ℕ → ℝ := fun k => if hk : k < m then p ⟨k, hk⟩ else 0
    have hqapp : (fun i : Fin (m + n) => q i.val) = Fin.append p (fun _ : Fin n => 0) := by
      funext i
      induction i using Fin.addCases with
      | left i => simp [q]
      | right i => simp [q, show ¬m + i.val < m by omega]
    have hqhead : (fun i : Fin m => q i.val) = p := by funext i; simp [q]
    have hobj := MultipartiteCountableDual.objective_restrict_extendZero_of_le C q s (m + n)
      (Nat.le_add_right _ _)
    rw [hqapp, hqhead] at hobj
    have hpenF : penalty F = penalty C := rfl
    change objective (Fin.append p (fun _ : Fin n => 0)) s F = objective p s C at hobj
    rw [hobj, hpenF] at hdual
    have hcorrection : 0 ≤ penalty C * (s ^ 2 / (S.card : ℝ)) / 2 := by positivity
    linarith
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (max s (s ^ 2 / (2 * δ)) + 1)
  have hn0 : 0 < n := by
    have hnonneg : 0 ≤ max s (s ^ 2 / (2 * δ)) := (div_nonneg (sq_nonneg _) (by positivity)).trans
      (le_max_right _ _)
    exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hsn : s ≤ n := by linarith [le_max_left s (s ^ 2 / (2 * δ))]
  have hsmall : s ^ 2 / (2 * (n : ℝ)) ≤ δ := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr
    have hdiv : s ^ 2 / (2 * δ) < n := by linarith [le_max_right s (s ^ 2 / (2 * δ))]
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hdiv
    nlinarith
  have herror := (DustPaddedCells.finite_cell_value_error p hp s hs n hn0 hsn).2
  linarith [hcell n hn0 hsn]
end Erdos1017.MultipartiteDust
end
end
-- DustRowSurgery
section
noncomputable section
namespace Erdos1017.MultipartiteDust
open scoped BigOperators
def addDustRow {m : ℕ} (C : Coefficients m) (i : Fin m) : Coefficients m
  | .inl j => if j = i then head C j + linear C - incident C i else head C j
  | .inr (.inl (j, k)) => pair C j k + if j = i then incident C k else if k = i then incident C j else 0
  | .inr (.inr (.inl j)) => if j = i then incident C j + penalty C else incident C j
  | .inr (.inr (.inr b)) => C (.inr (.inr (.inr b)))
theorem headDual_addDustRow_beta {m : ℕ} (C : Coefficients m) (i j k : Fin m) :
    (DustCellRestriction.headDual (addDustRow C i)).beta j k =
      (DustCellRestriction.headDual C).beta j k - (if j = i then incident C k else 0) -
        (if k = i then incident C j else 0) + (if j = i ∧ k = i then 2 * incident C i else 0) := by
  rcases lt_trichotomy j k with h | rfl | h
  · by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp_all [DustCellRestriction.headDual, pair, addDustRow] <;> ring
  · by_cases hj : j = i
    · subst j
      simp [DustCellRestriction.headDual]
      ring
    · simp [DustCellRestriction.headDual, hj]
  · by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp_all [DustCellRestriction.headDual, pair, addDustRow] <;> (try split_ifs) <;> ring
theorem addDustRow_objective {m : ℕ} (C : Coefficients m) (i : Fin m)
    (p : Fin m → ℝ) (s : ℝ) :
    objective p s (addDustRow C i) = objective p s C + p i *
      (linear C - (∑ j, incident C j * p j) - penalty C * s - incident C i * (1 - p i)) := by
  have hh : (∑ j, head (addDustRow C i) j * p j) =
      (∑ j, head C j * p j) + (linear C - incident C i) * p i := by
    have ht (j : Fin m) : head (addDustRow C i) j * p j = head C j * p j +
        if j = i then (linear C - incident C i) * p i else 0 := by
      by_cases hj : j = i
      · subst j
        simp only [head, addDustRow, ↓reduceIte]
        ring
      · simp [head, addDustRow, hj]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp
  have hi : (∑ j, incident (addDustRow C i) j * p j) =
      (∑ j, incident C j * p j) + penalty C * p i := by
    have ht (j : Fin m) : incident (addDustRow C i) j * p j = incident C j * p j +
        if j = i then penalty C * p i else 0 := by
      by_cases hj : j = i
      · subst j
        simp only [incident, addDustRow, ↓reduceIte]
        ring
      · simp [incident, addDustRow, hj]
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp
  have hpair : (∑ j, ∑ k, (DustCellRestriction.headDual (addDustRow C i)).beta j k * (p j * p k)) =
      (∑ j, ∑ k, (DustCellRestriction.headDual C).beta j k * (p j * p k)) -
        2 * p i * (∑ j, incident C j * p j) + 2 * incident C i * (p i) ^ 2 := by
    have ht (j k : Fin m) : (DustCellRestriction.headDual (addDustRow C i)).beta j k * (p j * p k) =
        (DustCellRestriction.headDual C).beta j k * (p j * p k) -
          (if j = i then p i * (incident C k * p k) else 0) -
          (if k = i then p i * (incident C j * p j) else 0) +
          (if j = i then if k = i then 2 * incident C i * (p i) ^ 2 else 0 else 0) := by
      rw [headDual_addDustRow_beta]
      by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk] <;> ring
    simp_rw [ht]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
    rw [← Finset.mul_sum]
    ring
  simp only [objective_headDual, Selector.objective, ← Finset.sum_mul,
    show (DustCellRestriction.headDual (addDustRow C i)).alpha = head (addDustRow C i) from rfl,
    show (DustCellRestriction.headDual C).alpha = head C from rfl]
  rw [hh, hpair, hi]
  simp only [linear, penalty, addDustRow]
  ring
theorem addDustRow_charge {m : ℕ} (C : Coefficients m) (i : Fin m)
    (X : Selector.Selection m) (k : ℕ) :
    charge (addDustRow C i) X k = charge C X (k + if X i then 1 else 0) := by
  rw [DustCellBridge.charge_eq_objective, addDustRow_objective, DustCellBridge.charge_eq_objective]
  simp only [penalty, addDustRow]
  cases hXi : X i
  · simp [Selector.bit]
  · simp only [↓reduceIte, Selector.bit]
    rw [objective_dust_split, objective_dust_split]
    push_cast
    unfold penalty
    ring
theorem addDustRow_tests {m : ℕ} (C : Coefficients m)
    (hC : ∀ X k, charge C X k ≤ 1) (i : Fin m) : ∀ X k, charge (addDustRow C i) X k ≤ 1 := by
  intro X k
  rw [addDustRow_charge]
  exact hC _ _
end Erdos1017.MultipartiteDust
end
end
-- DustObjectiveVariation
section
noncomputable section
namespace Erdos1017.MultipartiteDust
open scoped BigOperators
theorem objective_update {m : ℕ} (C : Coefficients m) (p : Fin m → ℝ) (s : ℝ)
    (i : Fin m) (y : ℝ) :
    objective (Function.update p i y) s C = objective p s C +
      (y - p i) * (head C i + ∑ j, (DustCellRestriction.headDual C).beta i j * p j - s * incident C i) := by
  have hinc : (∑ j, incident C j * Function.update p i y j) =
      (∑ j, incident C j * p j) + incident C i * (y - p i) := by
    simp_rw [Selector.update_expansion, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    simp
  simp only [objective_dust_split]
  rw [Selector.objective_update, hinc]
  change _ = _ + (y - p i) *
    ((DustCellRestriction.headDual C).alpha i + _ - s * incident C i)
  ring
end Erdos1017.MultipartiteDust
end
end
-- CountableMassVariation
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
def anchorRow (p : ℕ → ℝ) (s : ℝ) (D : Coefficients) : ℝ :=
  (∑' i, head D i * p i) + linear D * s
def headRow (p : ℕ → ℝ) (s : ℝ) (D : Coefficients) (i : ℕ) : ℝ :=
  head D i + (∑' j, MultipartiteCountableMeasure.kernel D
    (.inl (some i)) (.inl (some j)) * p j) - s * incident D i
theorem headRow_summable {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (i : ℕ) :
    Summable (fun j => MultipartiteCountableMeasure.kernel D
      (.inl (some i)) (.inl (some j)) * p j) := by
  apply hsum.of_norm_bounded
  intro j
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp j)]
  apply mul_le_of_le_one_left (hp j)
  simpa only [Real.norm_eq_abs] using MultipartiteCountableMeasure.norm_kernel_le_one hD
    (.inl (some i)) (.inl (some j))
theorem objective_update {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (s : ℝ)
    (i : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    objective (Function.update p i y) s D = objective p s D + (y - p i) * headRow p s D i := by
  have hp' : ∀ j, 0 ≤ Function.update p i y j := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hy
    · simpa [Function.update_of_ne, hj] using hp j
  have hleft := objective_restrict_tendsto (Function.update p i y) hp' (hsum.update i y) s hD.1
  have hrow : Filter.Tendsto (fun n => head D i +
      (∑ j ∈ Finset.range n, MultipartiteCountableMeasure.kernel D
        (.inl (some i)) (.inl (some j)) * p j) - s * incident D i)
      Filter.atTop (nhds (headRow p s D i)) :=
    (tendsto_const_nhds.add (headRow_summable hD p hp hsum i).hasSum.tendsto_sum_nat).sub_const
      (s * incident D i)
  have hright := (objective_restrict_tendsto p hp hsum s hD.1).add
    (hrow.const_mul (y - p i))
  apply tendsto_nhds_unique hleft
  apply Filter.Tendsto.congr' _ hright
  filter_upwards [Filter.eventually_gt_atTop i] with n hn
  have hup : (fun j : Fin n => Function.update p i y j.val) =
      Function.update (fun j : Fin n => p j.val) ⟨i, hn⟩ y := by
    funext j
    by_cases hj : j.val = i
    · have hji : j = ⟨i, hn⟩ := Fin.ext hj
      subst j
      simp
    · have hji : j ≠ ⟨i, hn⟩ := fun h => hj (congrArg Fin.val h)
      simp [Function.update_of_ne, hj, hji]
  have hk (j : Fin n) : (DustCellRestriction.headDual (restrict n D)).beta ⟨i, hn⟩ j =
      MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j.val)) :=
    (MultipartiteCountableMeasure.kernel_embed D n
      (.inl (some ⟨i, hn⟩)) (.inl (some j))).symm
  rw [hup, MultipartiteDust.objective_update]
  simp only [hk, MultipartiteDust.head, MultipartiteDust.incident, restrict]
  congr 4
  exact (Fin.sum_univ_eq_sum_range (fun j => MultipartiteCountableMeasure.kernel D
    (.inl (some i)) (.inl (some j)) * p j) n).symm
theorem headKernel_symm (D : Coefficients) (i j : ℕ) :
    MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) =
      MultipartiteCountableMeasure.kernel D (.inl (some j)) (.inl (some i)) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [MultipartiteCountableMeasure.kernel, h, not_lt_of_gt h]
  · rfl
  · simp [MultipartiteCountableMeasure.kernel, h, not_lt_of_gt h]
theorem headRow_update {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable p) (s : ℝ) (i j : ℕ) (y : ℝ) :
    headRow (Function.update p j y) s D i = headRow p s D i +
      MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) * (y - p j) := by
  have heq : (fun k => MultipartiteCountableMeasure.kernel D
      (.inl (some i)) (.inl (some k)) * Function.update p j y k) =
      Function.update (fun k => MultipartiteCountableMeasure.kernel D
        (.inl (some i)) (.inl (some k)) * p k) j
        (MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) * y) := by
    funext k
    by_cases hk : k = j <;> simp [Function.update_of_ne, hk]
  have h := ((headRow_summable hD p hp hsum i).hasSum.update j
    (MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) * y)).tsum_eq
  unfold headRow
  rw [heq, h]
  ring
theorem anchorRow_update {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable p) (s : ℝ) (i : ℕ) (y : ℝ) :
    anchorRow (Function.update p i y) s D = anchorRow p s D + head D i * (y - p i) := by
  have heq : (fun k => head D k * Function.update p i y k) =
      Function.update (fun k => head D k * p k) i (head D i * y) := by
    funext k
    by_cases hk : k = i <;> simp [Function.update_of_ne, hk]
  have h := ((head_summable p hp hsum hD.1).hasSum.update i (head D i * y)).tsum_eq
  unfold anchorRow
  rw [heq, h]
  ring
theorem objective_two_updates {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable p) (s : ℝ)
    (i j : ℕ) (hij : i ≠ j) (t r : ℝ) (ht : 0 ≤ p i + t) (hr : 0 ≤ p j + r) :
    objective (replaceTwo p i j (p i + t) (p j + r)) s D = objective p s D +
      t * headRow p s D i + r * headRow p s D j +
        MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) * t * r := by
  have hpI : ∀ k, 0 ≤ Function.update p i (p i + t) k := by
    intro k
    by_cases hk : k = i
    · subst k
      simpa using ht
    · simpa [Function.update_of_ne, hk] using hp k
  rw [replaceTwo, objective_update hD _ hpI (hsum.update i _) s j _ hr,
    headRow_update hD p hp hsum s j i, objective_update hD p hp hsum s i _ ht,
    Function.update_of_ne (Ne.symm hij), headKernel_symm D j i]
  ring
def physicalObjective (a : ℝ) (p : ℕ → ℝ) (s : ℝ) (D : Coefficients) : ℝ :=
  a * anchorRow p s D -
    (∑' z : ℕ × ℕ, if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0) -
    (∑' i, incident D i * p i * s) - penalty D * s ^ 2 / 2
theorem physicalObjective_one (p : ℕ → ℝ) (s : ℝ) (D : Coefficients) :
    physicalObjective 1 p s D = objective p s D := by
  simp only [physicalObjective, anchorRow, objective, one_mul]
theorem physicalObjective_eq_objective (a : ℝ) (p : ℕ → ℝ) (s : ℝ) (D : Coefficients) :
    physicalObjective a p s D = objective p s D + (a - 1) * anchorRow p s D := by
  unfold physicalObjective objective anchorRow
  ring
theorem physicalObjective_two_transfers {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable p) (s : ℝ)
    (i j : ℕ) (hij : i ≠ j) (t r : ℝ) (ht : 0 ≤ p i + t) (hr : 0 ≤ p j + r) :
    physicalObjective (1 - t - r) (replaceTwo p i j (p i + t) (p j + r)) s D =
      objective p s D + t * (headRow p s D i - anchorRow p s D) +
        r * (headRow p s D j - anchorRow p s D) - head D i * t ^ 2 - head D j * r ^ 2 +
        (MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) -
          head D i - head D j) * t * r := by
  have hpI : ∀ k, 0 ≤ Function.update p i (p i + t) k := by
    intro k
    by_cases hk : k = i
    · subst k
      simpa using ht
    · simpa [Function.update_of_ne, hk] using hp k
  have hrow : anchorRow (replaceTwo p i j (p i + t) (p j + r)) s D =
      anchorRow p s D + head D i * t + head D j * r := by
    rw [replaceTwo, anchorRow_update hD _ hpI (hsum.update i _) s j,
      anchorRow_update hD p hp hsum s i, Function.update_of_ne (Ne.symm hij)]
    ring
  rw [physicalObjective_eq_objective, objective_two_updates hD p hp hsum s i j hij t r ht hr,
    hrow]
  ring
theorem physicalObjective_scale (a : ℝ) (p : ℕ → ℝ) (s : ℝ) (D : Coefficients) :
    physicalObjective a (fun i => a * p i) (a * s) D = a ^ 2 * objective p s D := by
  have hh : (∑' i, head D i * (a * p i)) = a * ∑' i, head D i * p i := by
    simp_rw [show ∀ i, head D i * (a * p i) = a * (head D i * p i) from fun i => by ring]
    exact tsum_mul_left
  have hp : (∑' z : ℕ × ℕ,
      if z.1 < z.2 then pair D z.1 z.2 * (a * p z.1) * (a * p z.2) else 0) =
      a ^ 2 * ∑' z : ℕ × ℕ, if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0 := by
    have ht (z : ℕ × ℕ) :
        (if z.1 < z.2 then pair D z.1 z.2 * (a * p z.1) * (a * p z.2) else 0) =
        a ^ 2 * (if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0) := by
      split_ifs <;> ring
    simp_rw [ht]
    exact tsum_mul_left
  have hi : (∑' i, incident D i * (a * p i) * (a * s)) =
      a ^ 2 * ∑' i, incident D i * p i * s := by
    simp_rw [show ∀ i, incident D i * (a * p i) * (a * s) =
      a ^ 2 * (incident D i * p i * s) from fun i => by ring]
    exact tsum_mul_left
  rw [physicalObjective, anchorRow, hh, hp, hi, objective]
  ring
theorem normalized_physicalObjective (a : ℝ) (ha : 0 < a) (p : ℕ → ℝ) (s : ℝ)
    (hM : 0 < a + s + ∑' i, p i) (D : Coefficients) :
    objective (fun i => p i / a) (s / a) D /
      (1 + (s / a + ∑' i, p i / a)) ^ 2 =
        physicalObjective a p s D / (a + s + ∑' i, p i) ^ 2 := by
  have hscaled := physicalObjective_scale a (fun i => p i / a) (s / a) D
  have hback : (fun i => a * (p i / a)) = p := by
    funext i
    field_simp
  rw [hback, mul_div_cancel₀ _ ha.ne'] at hscaled
  have hden : 1 + (s / a + ∑' i, p i / a) = (a + s + ∑' i, p i) / a := by
    rw [tsum_div_const]
    field_simp
    ring
  rw [hden, div_pow]
  field_simp [ha.ne', hM.ne']
  nlinarith [hscaled]
theorem physicalObjective_le_density_maximum {ε : ℝ} (hε : 0 < ε)
    {x : MultipartiteProfiles.Profile}
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε ≤ MultipartiteProfiles.normalizedValue x)
    (a : ℝ) (ha : 0 < a) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ a)
    (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s)
    (hmoment : a ^ 2 + (∑' i, (p i) ^ 2) = 2 * ε * (a + s + ∑' i, p i) ^ 2)
    {D : Coefficients} (hD : D ∈ feasible) :
    physicalObjective a p s D / (a + s + ∑' i, p i) ^ 2 ≤
      MultipartiteProfiles.normalizedValue x := by
  have hM : 0 < a + s + ∑' i, p i := by
    have hpSum : 0 ≤ ∑' i, p i := tsum_nonneg hp
    linarith
  have hp' : ∀ i, 0 ≤ p i / a := fun i => div_nonneg (hp i) ha.le
  have hp1' : ∀ i, p i / a ≤ 1 := fun i => (div_le_one ha).mpr (hp1 i)
  have hmoment' : 1 + (∑' i, (p i / a) ^ 2) =
      2 * ε * (1 + (s / a + ∑' i, p i / a)) ^ 2 := by
    simp_rw [div_pow, tsum_div_const]
    field_simp
    nlinarith [hmoment]
  rw [← normalized_physicalObjective a ha p s hM D]
  exact MultipartiteProfiles.normalized_objective_le_density_maximum hε hmax hxvalue
    (fun i => p i / a) hp' hp1' (hsum.div_const a) (s / a) (div_nonneg hs ha.le) hmoment' hD
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableUnboundedDual
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
open Filter
theorem objective_restrict_tendsto_of_bound (D : Coefficients) (B : ℝ) (hB : 0 ≤ B)
    (hD : ∀ c, ‖D c‖ ≤ B) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : Summable p) (s : ℝ) :
    Tendsto (fun n => MultipartiteDust.objective (fun i : Fin n => p i.val) s (restrict n D))
      atTop (nhds (objective p s D)) := by
  have hh : Summable (fun i => head D i * p i) := by
    apply (hsum.mul_left B).of_norm_bounded
    intro i
    simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp i), head] using
      mul_le_mul_of_nonneg_right (hD (.inl i)) (hp i)
  have hi : Summable (fun i => incident D i * p i) := by
    apply (hsum.mul_left B).of_norm_bounded
    intro i
    simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp i), incident] using
      mul_le_mul_of_nonneg_right (hD (.inr (.inr (.inl i)))) (hp i)
  have hpair : Summable (fun z : ℕ × ℕ =>
      if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0) := by
    apply ((hsum.mul_of_nonneg hsum hp hp).mul_left B).of_norm_bounded
    intro z
    split_ifs
    · simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp _), pair, mul_assoc] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hD (.inr (.inl (z.1, z.2)))) (hp z.1)) (hp z.2)
    · simp only [norm_zero]
      exact mul_nonneg hB (mul_nonneg (hp _) (hp _))
  have hrect : Tendsto (fun n : ℕ => (Finset.range n) ×ˢ (Finset.range n)) atTop atTop :=
    tendsto_finsetProd_atTop.comp (tendsto_atTop_diagonal.comp tendsto_finset_range)
  have hpairs := hpair.hasSum.comp hrect
  have h := (((hh.hasSum.tendsto_sum_nat.add_const (linear D * s)).sub hpairs).sub
    (hi.mul_right s).hasSum.tendsto_sum_nat).sub_const (penalty D * s ^ 2 / 2)
  convert h using 1
  · funext n
    simp only [MultipartiteDust.objective, MultipartiteDust.head, MultipartiteDust.linear,
      MultipartiteDust.pair, MultipartiteDust.incident, MultipartiteDust.penalty, restrict,
      head, pair, incident, linear, penalty, Function.comp_def, Finset.sum_product,
      ← Fin.sum_univ_eq_sum_range]
    congr 3
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.lt_def]
    split_ifs <;> simp
  · rfl
theorem objective_le_value_of_bounded_tests (D : Coefficients) (B : ℝ) (hB : 0 ≤ B)
    (hD : ∀ c, ‖D c‖ ≤ B) (htest : ∀ n X k, MultipartiteDust.charge (restrict n D) X k ≤ 1)
    (hpen : 0 ≤ penalty D) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) : objective p s D ≤ value p s := by
  apply le_of_tendsto (objective_restrict_tendsto_of_bound D B hB hD p hp hsum s)
  apply Eventually.of_forall
  intro n
  exact (MultipartiteDust.objective_le_value_of_tests (restrict n D) (htest n) hpen
    (fun i : Fin n => p i.val) (fun i => ⟨hp i.val, hp1 i.val⟩) s hs).trans
      (finite_value_le_value p hp hsum s n)
theorem physicalObjective_le_density_maximum_of_bounded_tests {ε : ℝ} (hε : 0 < ε)
    {x : MultipartiteProfiles.Profile}
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε ≤ MultipartiteProfiles.normalizedValue x)
    (D : Coefficients) (B : ℝ) (hB : 0 ≤ B) (hD : ∀ c, ‖D c‖ ≤ B)
    (htest : ∀ n X k, MultipartiteDust.charge (restrict n D) X k ≤ 1) (hpen : 0 ≤ penalty D)
    (a : ℝ) (ha : 0 < a) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ a)
    (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s)
    (hmoment : a ^ 2 + (∑' i, (p i) ^ 2) = 2 * ε * (a + s + ∑' i, p i) ^ 2) :
    physicalObjective a p s D / (a + s + ∑' i, p i) ^ 2 ≤
      MultipartiteProfiles.normalizedValue x := by
  have hM : 0 < a + s + ∑' i, p i := by
    have hpSum : 0 ≤ ∑' i, p i := tsum_nonneg hp
    linarith
  have hp' : ∀ i, 0 ≤ p i / a := fun i => div_nonneg (hp i) ha.le
  have hp1' : ∀ i, p i / a ≤ 1 := fun i => (div_le_one ha).mpr (hp1 i)
  have hmoment' : 1 + (∑' i, (p i / a) ^ 2) =
      2 * ε * (1 + (s / a + ∑' i, p i / a)) ^ 2 := by
    simp_rw [div_pow, tsum_div_const]
    field_simp
    nlinarith [hmoment]
  have hobj := objective_le_value_of_bounded_tests D B hB hD htest hpen
    (fun i => p i / a) hp' hp1' (hsum.div_const a) (s / a) (div_nonneg hs ha.le)
  have hden : 0 < (1 + (s / a + ∑' i, p i / a)) ^ 2 := by
    have hsum0 : 0 ≤ ∑' i, p i / a := tsum_nonneg hp'
    have hs0 : 0 ≤ s / a := div_nonneg hs ha.le
    positivity
  rw [← normalized_physicalObjective a ha p s hM D]
  exact ((div_le_div_iff_of_pos_right hden).mpr hobj).trans
    (MultipartiteProfiles.normalized_value_le_density_maximum hε hmax hxvalue
      (fun i => p i / a) hp' hp1' (hsum.div_const a) (s / a) (div_nonneg hs ha.le) hmoment')
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableMassSwap
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
theorem value_replaceTwo_swap (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (s : ℝ) (i j : ℕ) (hij : i ≠ j) :
    value (replaceTwo p i j (p j) (p i)) s = value p s := by
  let q := replaceTwo p i j (p j) (p i)
  have hq : ∀ k, 0 ≤ q k := replaceTwo_nonneg p hp i j _ _ (hp j) (hp i)
  have hqsum : Summable q := (hsum.update i _).update j _
  have hqcomp : q = fun k => p (Equiv.swap i j k) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [q, replaceTwo, hij]
    · by_cases hkj : k = j
      · subst k
        simp [q, replaceTwo]
      · simp [q, replaceTwo, Function.update_of_ne, hki, hkj, Equiv.swap_apply_of_ne_of_ne]
  let e : {k // 0 < p k} ≃ {k // 0 < q k} :=
    { toFun := fun k => ⟨Equiv.swap i j k.val, by simpa [hqcomp] using k.property⟩
      invFun := fun k => ⟨Equiv.swap i j k.val, by simpa [hqcomp] using k.property⟩
      left_inv := by intro k; apply Subtype.ext; simp
      right_inv := by intro k; apply Subtype.ext; simp }
  exact (value_eq_of_positive_equiv p q hp hsum hq hqsum s e
    (fun k => by simp [e, hqcomp])).symm
theorem objective_swap_le_self {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i j : ℕ) (hij : i ≠ j) :
    objective (replaceTwo x.2 i j (x.2 j) (x.2 i)) (MultipartiteProfiles.dust x) D ≤
      objective x.2 (MultipartiteProfiles.dust x) D := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.2
  have hsum := MultipartiteProfiles.atoms_summable hx
  have h := objective_le_value (replaceTwo x.2 i j (x.2 j) (x.2 i))
    (replaceTwo_nonneg x.2 hp i j _ _ (hp j) (hp i)) ((hsum.update i _).update j _)
    (MultipartiteProfiles.dust x) hD
  rw [value_replaceTwo_swap x.2 hp hsum _ i j hij, value_eq_profile_limit hx, ← hopt] at h
  exact h
theorem pair_le_multiplier_of_ne_mass {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (hrows : ∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1))
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j) (hmass : x.2 i ≠ x.2 j) :
    -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) ≤ ℓ := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.2
  have hsum := MultipartiteProfiles.atoms_summable hx
  have hexp := objective_two_updates hD x.2 hp hsum (MultipartiteProfiles.dust x)
    i j hij (x.2 j - x.2 i) (x.2 i - x.2 j) (by linarith) (by linarith)
  have hswap := objective_swap_le_self hx hD hopt i j hij
  rw [show x.2 i + (x.2 j - x.2 i) = x.2 j by ring,
    show x.2 j + (x.2 i - x.2 j) = x.2 i by ring] at hexp
  have hrowi := hrows i hi
  have hrowj := hrows j hj
  have hgain : (-MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) - ℓ) *
      (x.2 i - x.2 j) ^ 2 ≤ 0 := by
    nlinarith [hexp]
  have hnegative := nonpos_of_mul_nonpos_left hgain (sq_pos_of_ne_zero (sub_ne_zero.mpr hmass))
  linarith
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartitePartVariation
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem two_transfer_local_max {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j) :
    ∃ η : ℝ, 0 < η ∧ ∀ t r : ℝ, |t| < η → |r| < η →
      2 * (x.2 i - 1) * t + 2 * (x.2 j - 1) * r + 2 * t ^ 2 + 2 * t * r + 2 * r ^ 2 = 0 →
      t * (headRow x.2 (MultipartiteProfiles.dust x) D i -
          anchorRow x.2 (MultipartiteProfiles.dust x) D) +
        r * (headRow x.2 (MultipartiteProfiles.dust x) D j -
          anchorRow x.2 (MultipartiteProfiles.dust x) D) - head D i * t ^ 2 - head D j * r ^ 2 +
        (MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) -
          head D i - head D j) * t * r ≤ 0 := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.1.2
  have hsum := MultipartiteProfiles.atoms_summable hx.1
  have hsqsum := MultipartiteProfiles.squares_summable hx.1
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hx hε hxvalue).1
  let b := Real.sqrt (∑' k, (x.2 k) ^ 2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = ∑' k, (x.2 k) ^ 2 := Real.sq_sqrt (tsum_nonneg fun k => sq_nonneg _)
  have hb1 : b < 1 := by nlinarith
  have hpb (k : ℕ) : x.2 k ≤ b := by
    have hk := hsqsum.le_tsum k (fun _ _ => sq_nonneg _)
    nlinarith [hp k]
  let η := min (x.2 i / 2) (min (x.2 j / 2) ((1 - b) / 4))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηi : η ≤ x.2 i / 2 := min_le_left _ _
  have hηj : η ≤ x.2 j / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηb : η ≤ (1 - b) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, ?_⟩
  intro t r ht hr hconstraint
  have ht' := abs_lt.mp ht
  have hr' := abs_lt.mp hr
  have hti : 0 ≤ x.2 i + t := by linarith
  have hrj : 0 ≤ x.2 j + r := by linarith
  have ha : 0 < 1 - t - r := by linarith
  let p := replaceTwo x.2 i j (x.2 i + t) (x.2 j + r)
  have hp' : ∀ k, 0 ≤ p k := replaceTwo_nonneg x.2 hp i j _ _ hti hrj
  have hp1' (k : ℕ) : p k ≤ 1 - t - r := by
    by_cases hkj : k = j
    · subst k
      simp only [p, replaceTwo, Function.update_self]
      linarith [hpb j]
    · by_cases hki : k = i
      · subst k
        simp only [p, replaceTwo, Function.update_of_ne hij, Function.update_self]
        linarith [hpb i]
      · simp only [p, replaceTwo, Function.update_of_ne hkj, Function.update_of_ne hki]
        linarith [hpb k]
  have hs := MultipartiteProfiles.dust_nonneg hx.1
  have htotal : 1 - t - r + MultipartiteProfiles.dust x + (∑' k, p k) = 1 + x.1 := by
    rw [show p = replaceTwo x.2 i j (x.2 i + t) (x.2 j + r) from rfl,
      replaceTwo_tsum _ hsum i j hij, MultipartiteProfiles.dust_eq_sub_tsum hx.1]
    ring
  have hmoment : (1 - t - r) ^ 2 + (∑' k, (p k) ^ 2) =
      2 * ε * (1 - t - r + MultipartiteProfiles.dust x + ∑' k, p k) ^ 2 := by
    rw [htotal, show p = replaceTwo x.2 i j (x.2 i + t) (x.2 j + r) from rfl,
      replaceTwo_square_tsum _ hsqsum i j hij]
    have hold : 1 + (∑' k, (x.2 k) ^ 2) = 2 * ε * (1 + x.1) ^ 2 := hx.2
    nlinarith
  have hraw := physicalObjective_le_density_maximum hε hmax hxvalue.le (1 - t - r) ha
    p hp' hp1' ((hsum.update i _).update j _) (MultipartiteProfiles.dust x) hs hmoment hD
  rw [htotal] at hraw
  have hden : 0 < (1 + x.1) ^ 2 := by
    have hx0 : 0 ≤ x.1 := hx.1.1.1.1
    positivity
  have hbound := (div_le_div_iff_of_pos_right hden).mp hraw
  rw [show p = replaceTwo x.2 i j (x.2 i + t) (x.2 j + r) from rfl,
    physicalObjective_two_transfers hD x.2 hp hsum (MultipartiteProfiles.dust x) i j hij t r hti hrj,
    hopt] at hbound
  linarith
theorem pair_transfer_conditions {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i j : ℕ) (hij : i ≠ j) (hi : 0 < x.2 i) (hj : 0 < x.2 j) :
    (headRow x.2 (MultipartiteProfiles.dust x) D j - anchorRow x.2 (MultipartiteProfiles.dust x) D) *
        (x.2 i - 1) =
      (headRow x.2 (MultipartiteProfiles.dust x) D i - anchorRow x.2 (MultipartiteProfiles.dust x) D) *
        (x.2 j - 1) ∧
      (x.2 i = x.2 j →
        -MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j)) ≤
          (headRow x.2 (MultipartiteProfiles.dust x) D i - anchorRow x.2 (MultipartiteProfiles.dust x) D) /
            (x.2 i - 1)) := by
  let ci := headRow x.2 (MultipartiteProfiles.dust x) D i - anchorRow x.2 (MultipartiteProfiles.dust x) D
  let cj := headRow x.2 (MultipartiteProfiles.dust x) D j - anchorRow x.2 (MultipartiteProfiles.dust x) D
  let b := MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j))
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hx hε hxvalue).1
  have hsqsum := MultipartiteProfiles.squares_summable hx.1
  have hpi : x.2 i < 1 := by
    have hiQ := hsqsum.le_tsum i (fun _ _ => sq_nonneg _)
    nlinarith
  have hpi0 : x.2 i - 1 ≠ 0 := by linarith
  let ρ := (x.2 j - 1) / (x.2 i - 1)
  have hρ : ρ * (x.2 i - 1) = x.2 j - 1 := div_mul_cancel₀ _ hpi0
  obtain ⟨η, hη, hlocal⟩ := two_transfer_local_max hε hx hmax hxvalue hD hopt i j hij hi hj
  let η' := η / (|ρ| + 2)
  have hη' : 0 < η' := div_pos hη (by positivity)
  have hηeq : η' * (|ρ| + 2) = η :=
    div_mul_cancel₀ _ (ne_of_gt (by positivity : (0 : ℝ) < |ρ| + 2))
  have hηle : η' ≤ η := (div_le_self hη.le (by linarith [abs_nonneg ρ] : (1 : ℝ) ≤ |ρ| + 2))
  have hconditions := Variation.lagrange_tangent_conditions_of_local_max
    (2 * (ρ ^ 2 - ρ + 1)) (2 * (1 - x.2 i)) (2 * ρ - 1) 2
    (cj - ρ * ci) (-ci)
    (-head D i * ρ ^ 2 - head D j - ρ * (b - head D i - head D j))
    ((-2 * ρ * head D i - (b - head D i - head D j)) / 2) (-head D i)
    (by linarith) η' hη' (by
      intro t r ht hr hroot
      have hut : |-(ρ * t) - r| < η := by
        have htri := abs_sub (-(ρ * t)) r
        rw [abs_neg, abs_mul] at htri
        have hprod := mul_le_mul_of_nonneg_left ht.le (abs_nonneg ρ)
        nlinarith
      have hvt : |t| < η := ht.trans_le hηle
      have hconstraint : 2 * (x.2 i - 1) * (-(ρ * t) - r) +
          2 * (x.2 j - 1) * t + 2 * (-(ρ * t) - r) ^ 2 +
          2 * (-(ρ * t) - r) * t + 2 * t ^ 2 = 0 := by
        have hρt := congrArg (fun z : ℝ => z * t) hρ
        nlinarith [hroot]
      have h := hlocal (-(ρ * t) - r) t hut hvt hconstraint
      change (-(ρ * t) - r) * ci + t * cj - head D i * (-(ρ * t) - r) ^ 2 -
        head D j * t ^ 2 + (b - head D i - head D j) * (-(ρ * t) - r) * t ≤ 0 at h
      convert h using 1
      ring)
  constructor
  · change cj * (x.2 i - 1) = ci * (x.2 j - 1)
    have h := hconditions.1
    dsimp [ρ] at h
    field_simp [hpi0] at h
    nlinarith
  · intro hijmass
    have hρ1 : ρ = 1 := by
      dsimp [ρ]
      rw [← hijmass]
      exact div_self hpi0
    have h := hconditions.2
    rw [hρ1] at h
    have hfrac : (-ci) * (2 * ((1 : ℝ) ^ 2 - 1 + 1)) / (2 * (1 - x.2 i)) =
        ci / (x.2 i - 1) := by
      have hden : 1 - x.2 i ≠ 0 := by linarith
      field_simp [hpi0, hden]
      ring
    rw [hfrac] at h
    change -b ≤ ci / (x.2 i - 1)
    nlinarith
theorem exists_unique_head_multiplier {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i : ℕ) (hi : 0 < x.2 i) :
    ∃ ℓ : ℝ,
      (∀ j, 0 < x.2 j → headRow x.2 (MultipartiteProfiles.dust x) D j -
          anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 j - 1)) ∧
      (∀ j k, j ≠ k → 0 < x.2 j → 0 < x.2 k →
        -MultipartiteCountableMeasure.kernel D (.inl (some j)) (.inl (some k)) ≤ ℓ) ∧
      ∀ m : ℝ, (∀ j, 0 < x.2 j → headRow x.2 (MultipartiteProfiles.dust x) D j -
          anchorRow x.2 (MultipartiteProfiles.dust x) D = m * (x.2 j - 1)) → m = ℓ := by
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hx hε hxvalue).1
  have hsqsum := MultipartiteProfiles.squares_summable hx.1
  have hhead (j : ℕ) : x.2 j < 1 := by
    have hjQ := hsqsum.le_tsum j (fun _ _ => sq_nonneg _)
    nlinarith
  have hi0 : x.2 i - 1 ≠ 0 := by linarith [hhead i]
  let ℓ := (headRow x.2 (MultipartiteProfiles.dust x) D i -
    anchorRow x.2 (MultipartiteProfiles.dust x) D) / (x.2 i - 1)
  have hrows (j : ℕ) (hj : 0 < x.2 j) : headRow x.2 (MultipartiteProfiles.dust x) D j -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 j - 1) := by
    by_cases hij : i = j
    · subst j
      dsimp [ℓ]
      rw [div_mul_cancel₀ _ hi0]
    · have h := (pair_transfer_conditions hε hx hmax hxvalue hD hopt i j hij hi hj).1
      dsimp [ℓ]
      field_simp [hi0]
      nlinarith [h]
  refine ⟨ℓ, hrows, ?_, ?_⟩
  · intro j k hjk hj hk
    by_cases heq : x.2 j = x.2 k
    · have h := (pair_transfer_conditions hε hx hmax hxvalue hD hopt j k hjk hj hk).2 heq
      rw [hrows j hj] at h
      have hj0 : x.2 j - 1 ≠ 0 := by linarith [hhead j]
      simpa only [mul_div_cancel_right₀ _ hj0] using h
    · exact pair_le_multiplier_of_ne_mass hx.1 hD hopt ℓ hrows j k hjk hj hk heq
  · intro m hm
    have h := hm i hi
    have h' := hrows i hi
    exact mul_right_cancel₀ hi0 (h.symm.trans h')
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableDustVariation
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
def dustRow (p : ℕ → ℝ) (s : ℝ) (D : Coefficients) : ℝ :=
  linear D - (∑' i, incident D i * p i) - penalty D * s
theorem objective_dust_update (p : ℕ → ℝ) (s y : ℝ) (D : Coefficients) :
    objective p y D = objective p s D + (y - s) * dustRow p s D - penalty D * (y - s) ^ 2 / 2 := by
  unfold objective dustRow
  simp only [tsum_mul_right]
  ring
theorem dustRow_head_update {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable p) (s : ℝ) (i : ℕ) (y : ℝ) :
    dustRow (Function.update p i y) s D = dustRow p s D - incident D i * (y - p i) := by
  have heq : (fun k => incident D k * Function.update p i y k) =
      Function.update (fun k => incident D k * p k) i (incident D i * y) := by
    funext k
    by_cases hk : k = i <;> simp [Function.update_of_ne, hk]
  have h := ((incident_summable p hp hsum hD.1).hasSum.update i (incident D i * y)).tsum_eq
  unfold dustRow
  rw [heq, h]
  ring
theorem anchorRow_dust_update (p : ℕ → ℝ) (s y : ℝ) (D : Coefficients) :
    anchorRow p y D = anchorRow p s D + linear D * (y - s) := by
  unfold anchorRow
  ring
theorem physicalObjective_head_dust_transfers {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : Summable p) (s : ℝ)
    (i : ℕ) (t r : ℝ) (ht : 0 ≤ p i + t) :
    physicalObjective (1 - t - r) (Function.update p i (p i + t)) (s + r) D =
      objective p s D + t * (headRow p s D i - anchorRow p s D) +
        r * (dustRow p s D - anchorRow p s D) - head D i * t ^ 2 -
        (linear D + penalty D / 2) * r ^ 2 -
        (incident D i + head D i + linear D) * t * r := by
  rw [physicalObjective_eq_objective,
    objective_dust_update _ s (s + r), dustRow_head_update hD p hp hsum s i,
    objective_update hD p hp hsum s i _ ht, anchorRow_dust_update _ s (s + r),
    anchorRow_update hD p hp hsum s i]
  ring
theorem square_tsum_update (p : ℕ → ℝ) (hsum : Summable (fun k => (p k) ^ 2)) (i : ℕ) (t : ℝ) :
    (∑' k, (Function.update p i (p i + t) k) ^ 2) =
      (∑' k, (p k) ^ 2) + 2 * p i * t + t ^ 2 := by
  have heq : (fun k => (Function.update p i (p i + t) k) ^ 2) =
      Function.update (fun k => (p k) ^ 2) i ((p i + t) ^ 2) := by
    funext k
    by_cases hk : k = i <;> simp [Function.update_of_ne, hk]
  rw [heq, (hsum.hasSum.update i ((p i + t) ^ 2)).tsum_eq]
  ring
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableDustRowSurgery
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
def addDustRow (D : Coefficients) (i : ℕ) : Coefficients
  | .inl j => if j = i then head D j + linear D - incident D i else head D j
  | .inr (.inl (j, k)) => pair D j k + if j = i then incident D k else if k = i then incident D j else 0
  | .inr (.inr (.inl j)) => if j = i then incident D j + penalty D else incident D j
  | .inr (.inr (.inr b)) => D (.inr (.inr (.inr b)))
theorem restrict_addDustRow (D : Coefficients) (i n : ℕ) (hi : i < n) :
    restrict n (addDustRow D i) = MultipartiteDust.addDustRow (restrict n D) ⟨i, hi⟩ := by
  funext c
  rcases c with j | (⟨j, k⟩ | (j | b))
  · simp [restrict, head, linear, incident, addDustRow, MultipartiteDust.addDustRow,
      MultipartiteDust.head, MultipartiteDust.linear, MultipartiteDust.incident, Fin.ext_iff]
  · simp [restrict, pair, addDustRow, MultipartiteDust.addDustRow,
      MultipartiteDust.pair, MultipartiteDust.incident, Fin.ext_iff]
  · simp [restrict, incident, penalty, addDustRow, MultipartiteDust.addDustRow,
      MultipartiteDust.incident, MultipartiteDust.penalty, Fin.ext_iff]
  · cases b <;> rfl
theorem addDustRow_tests {D : Coefficients} (hD : D ∈ feasible) (i : ℕ) :
    ∀ n X k, MultipartiteDust.charge (restrict n (addDustRow D i)) X k ≤ 1 := by
  intro n X k
  by_cases hi : i < n
  · rw [restrict_addDustRow D i n hi]
    exact MultipartiteDust.addDustRow_tests _ (hD.2 n) _ X k
  · have hne (j : Fin n) : j.val ≠ i := by omega
    have heq : restrict n (addDustRow D i) = restrict n D := by
      funext c
      rcases c with j | (⟨j, l⟩ | (j | b)) <;>
        simp [restrict, addDustRow, head, pair, incident, hne]
    rw [heq]
    exact hD.2 n X k
theorem addDustRow_bound {D : Coefficients} (hD : D ∈ feasible) (i : ℕ) :
    ∀ c, ‖addDustRow D i c‖ ≤ 3 := by
  have hc (c : Coordinate) : 0 ≤ D c ∧ D c ≤ 1 := ⟨hD.1.1 c, hD.1.2 c⟩
  intro c
  rw [Real.norm_eq_abs, abs_le]
  rcases c with j | (⟨j, k⟩ | (j | b))
  · dsimp only [addDustRow, head, linear, incident]
    split_ifs <;> constructor <;>
      linarith [hc (.inl j), hc (.inr (.inr (.inr false))), hc (.inr (.inr (.inl i)))]
  · dsimp only [addDustRow, pair, incident]
    split_ifs <;> constructor <;>
      linarith [hc (.inr (.inl (j, k))), hc (.inr (.inr (.inl j))), hc (.inr (.inr (.inl k)))]
  · dsimp only [addDustRow, incident, penalty]
    split_ifs <;> constructor <;>
      linarith [hc (.inr (.inr (.inl j))), hc (.inr (.inr (.inr true)))]
  · dsimp only [addDustRow]
    constructor <;> linarith [hc (.inr (.inr (.inr b)))]
theorem addDustRow_objective {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (s : ℝ) (i : ℕ) :
    objective p s (addDustRow D i) = objective p s D +
      p i * (dustRow p s D - incident D i * (1 - p i)) := by
  have hleft := objective_restrict_tendsto_of_bound (addDustRow D i) 3 (by norm_num)
    (addDustRow_bound hD i) p hp hsum s
  have hrow : Filter.Tendsto (fun n => linear D -
      (∑ j ∈ Finset.range n, incident D j * p j) - penalty D * s)
      Filter.atTop (nhds (dustRow p s D)) :=
    (tendsto_const_nhds.sub (incident_summable p hp hsum hD.1).hasSum.tendsto_sum_nat).sub_const
      (penalty D * s)
  have hright := (objective_restrict_tendsto p hp hsum s hD.1).add
    ((hrow.sub_const (incident D i * (1 - p i))).const_mul (p i))
  apply tendsto_nhds_unique hleft
  apply Filter.Tendsto.congr' _ hright
  filter_upwards [Filter.eventually_gt_atTop i] with n hn
  rw [restrict_addDustRow D i n hn, MultipartiteDust.addDustRow_objective]
  have hsumFin := Fin.sum_univ_eq_sum_range (fun j => incident D j * p j) n
  simp only [MultipartiteDust.linear, MultipartiteDust.penalty, MultipartiteDust.incident, restrict]
  rw [← hsumFin]
  rfl
theorem incident_floor_at_optimum {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i : ℕ) (hi : 0 < x.2 i) :
    dustRow x.2 (MultipartiteProfiles.dust x) D ≤ incident D i * (1 - x.2 i) := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.2
  have hsum := MultipartiteProfiles.atoms_summable hx
  have hpen : 0 ≤ penalty (addDustRow D i) := hD.1.1 _
  have h := objective_le_value_of_bounded_tests (addDustRow D i) 3 (by norm_num)
    (addDustRow_bound hD i) (addDustRow_tests hD i) hpen x.2 hp hx.1.2.2 hsum
    (MultipartiteProfiles.dust x) (MultipartiteProfiles.dust_nonneg hx)
  rw [addDustRow_objective hD x.2 hp hsum _ i, value_eq_profile_limit hx, ← hopt] at h
  have hprod : x.2 i * (dustRow x.2 (MultipartiteProfiles.dust x) D - incident D i * (1 - x.2 i)) ≤ 0 := by
    linarith
  have hnonpos := nonpos_of_mul_nonpos_right hprod hi
  exact sub_nonpos.mp hnonpos
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteDustStationarity
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem head_dust_transfer_local_max {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i : ℕ) (hi : 0 < x.2 i) (hs : 0 < MultipartiteProfiles.dust x) :
    ∃ η : ℝ, 0 < η ∧ ∀ t r : ℝ, |t| < η → |r| < η →
      2 * (x.2 i - 1) * t - 2 * r + 2 * t ^ 2 + 2 * t * r + r ^ 2 = 0 →
      t * (headRow x.2 (MultipartiteProfiles.dust x) D i -
          anchorRow x.2 (MultipartiteProfiles.dust x) D) +
        r * (dustRow x.2 (MultipartiteProfiles.dust x) D -
          anchorRow x.2 (MultipartiteProfiles.dust x) D) - head D i * t ^ 2 -
        (linear D + penalty D / 2) * r ^ 2 - (incident D i + head D i + linear D) * t * r ≤ 0 := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.1.2
  have hsum := MultipartiteProfiles.atoms_summable hx.1
  have hsqsum := MultipartiteProfiles.squares_summable hx.1
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hx hε hxvalue).1
  let b := Real.sqrt (∑' k, (x.2 k) ^ 2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = ∑' k, (x.2 k) ^ 2 := Real.sq_sqrt (tsum_nonneg fun k => sq_nonneg _)
  have hb1 : b < 1 := by nlinarith
  have hpb (k : ℕ) : x.2 k ≤ b := by
    have hk := hsqsum.le_tsum k (fun _ _ => sq_nonneg _)
    nlinarith [hp k]
  let η := min (x.2 i / 2) (min (MultipartiteProfiles.dust x / 2) ((1 - b) / 4))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηi : η ≤ x.2 i / 2 := min_le_left _ _
  have hηs : η ≤ MultipartiteProfiles.dust x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηb : η ≤ (1 - b) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, ?_⟩
  intro t r ht hr hconstraint
  have ht' := abs_lt.mp ht
  have hr' := abs_lt.mp hr
  have hti : 0 ≤ x.2 i + t := by linarith
  have hsr : 0 ≤ MultipartiteProfiles.dust x + r := by linarith
  have ha : 0 < 1 - t - r := by linarith
  let p := Function.update x.2 i (x.2 i + t)
  have hp' (k : ℕ) : 0 ≤ p k := by
    by_cases hk : k = i
    · subst k
      simpa [p] using hti
    · simpa [p, Function.update_of_ne, hk] using hp k
  have hp1' (k : ℕ) : p k ≤ 1 - t - r := by
    by_cases hk : k = i
    · subst k
      simp only [p, Function.update_self]
      linarith [hpb i]
    · simp only [p, Function.update_of_ne hk]
      linarith [hpb k]
  have hpsum : (∑' k, p k) = (∑' k, x.2 k) + t := by
    rw [show p = Function.update x.2 i (x.2 i + t) from rfl,
      (hsum.hasSum.update i (x.2 i + t)).tsum_eq]
    ring
  have htotal : 1 - t - r + (MultipartiteProfiles.dust x + r) + (∑' k, p k) = 1 + x.1 := by
    rw [hpsum, MultipartiteProfiles.dust_eq_sub_tsum hx.1]
    ring
  have hmoment : (1 - t - r) ^ 2 + (∑' k, (p k) ^ 2) =
      2 * ε * (1 - t - r + (MultipartiteProfiles.dust x + r) + ∑' k, p k) ^ 2 := by
    rw [htotal, show p = Function.update x.2 i (x.2 i + t) from rfl,
      square_tsum_update x.2 hsqsum i t]
    have hold : 1 + (∑' k, (x.2 k) ^ 2) = 2 * ε * (1 + x.1) ^ 2 := hx.2
    nlinarith
  have hraw := physicalObjective_le_density_maximum hε hmax hxvalue.le (1 - t - r) ha
    p hp' hp1' (hsum.update i _) (MultipartiteProfiles.dust x + r) hsr hmoment hD
  rw [htotal] at hraw
  have hden : 0 < (1 + x.1) ^ 2 := by
    have hx0 : 0 ≤ x.1 := hx.1.1.1.1
    positivity
  have hbound := (div_le_div_iff_of_pos_right hden).mp hraw
  rw [show p = Function.update x.2 i (x.2 i + t) from rfl,
    physicalObjective_head_dust_transfers hD x.2 hp hsum (MultipartiteProfiles.dust x) i t r hti,
    hopt] at hbound
  linarith
theorem dust_transfer_condition {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i : ℕ) (hi : 0 < x.2 i) (hs : 0 < MultipartiteProfiles.dust x) :
    (dustRow x.2 (MultipartiteProfiles.dust x) D - anchorRow x.2 (MultipartiteProfiles.dust x) D) *
        (x.2 i - 1) =
      -(headRow x.2 (MultipartiteProfiles.dust x) D i - anchorRow x.2 (MultipartiteProfiles.dust x) D) := by
  let ci := headRow x.2 (MultipartiteProfiles.dust x) D i - anchorRow x.2 (MultipartiteProfiles.dust x) D
  let cd := dustRow x.2 (MultipartiteProfiles.dust x) D - anchorRow x.2 (MultipartiteProfiles.dust x) D
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hx hε hxvalue).1
  have hsqsum := MultipartiteProfiles.squares_summable hx.1
  have hpi : x.2 i < 1 := by
    have hiQ := hsqsum.le_tsum i (fun _ _ => sq_nonneg _)
    nlinarith
  have hpi0 : x.2 i - 1 ≠ 0 := by linarith
  let ρ := (-1) / (x.2 i - 1)
  have hρ : ρ * (x.2 i - 1) = -1 := div_mul_cancel₀ _ hpi0
  obtain ⟨η, hη, hlocal⟩ := head_dust_transfer_local_max hε hx hmax hxvalue hD hopt i hi hs
  let η' := η / (|ρ| + 2)
  have hη' : 0 < η' := div_pos hη (by positivity)
  have hηeq : η' * (|ρ| + 2) = η :=
    div_mul_cancel₀ _ (ne_of_gt (by positivity : (0 : ℝ) < |ρ| + 2))
  have hηle : η' ≤ η := div_le_self hη.le (by linarith [abs_nonneg ρ])
  have hconditions := Variation.lagrange_tangent_conditions_of_local_max
    (2 * ρ ^ 2 - 2 * ρ + 1) (2 * (1 - x.2 i)) (2 * ρ - 1) 2
    (cd - ρ * ci) (-ci)
    (-head D i * ρ ^ 2 - (linear D + penalty D / 2) + ρ * (incident D i + head D i + linear D))
    ((-2 * ρ * head D i + (incident D i + head D i + linear D)) / 2) (-head D i)
    (by linarith) η' hη' (by
      intro t r ht hr hroot
      have hut : |-(ρ * t) - r| < η := by
        have htri := abs_sub (-(ρ * t)) r
        rw [abs_neg, abs_mul] at htri
        have hprod := mul_le_mul_of_nonneg_left ht.le (abs_nonneg ρ)
        nlinarith
      have hvt : |t| < η := ht.trans_le hηle
      have hconstraint : 2 * (x.2 i - 1) * (-(ρ * t) - r) - 2 * t +
          2 * (-(ρ * t) - r) ^ 2 + 2 * (-(ρ * t) - r) * t + t ^ 2 = 0 := by
        have hρt := congrArg (fun z : ℝ => z * t) hρ
        nlinarith [hroot]
      have h := hlocal (-(ρ * t) - r) t hut hvt hconstraint
      change (-(ρ * t) - r) * ci + t * cd - head D i * (-(ρ * t) - r) ^ 2 -
        (linear D + penalty D / 2) * t ^ 2 -
        (incident D i + head D i + linear D) * (-(ρ * t) - r) * t ≤ 0 at h
      convert h using 1
      ring)
  change cd * (x.2 i - 1) = -ci
  have h := hconditions.1
  dsimp [ρ] at h
  field_simp [hpi0] at h
  nlinarith
theorem dust_row_of_head_multiplier {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (hrows : ∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1))
    (i : ℕ) (hi : 0 < x.2 i) (hs : 0 < MultipartiteProfiles.dust x) :
    dustRow x.2 (MultipartiteProfiles.dust x) D = anchorRow x.2 (MultipartiteProfiles.dust x) D - ℓ := by
  have hcondition := dust_transfer_condition hε hx hmax hxvalue hD hopt i hi hs
  have hrow := hrows i hi
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hx hε hxvalue).1
  have hiQ := (MultipartiteProfiles.squares_summable hx.1).le_tsum i (fun _ _ => sq_nonneg _)
  have hi0 : x.2 i - 1 ≠ 0 := by nlinarith
  have heq : (dustRow x.2 (MultipartiteProfiles.dust x) D - anchorRow x.2 (MultipartiteProfiles.dust x) D) *
      (x.2 i - 1) = (-ℓ) * (x.2 i - 1) := by nlinarith
  have h := mul_right_cancel₀ hi0 heq
  linarith
end Erdos1017.MultipartiteCountableDual
end
end
-- CountablePhysicalCompletion
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem anchorRow_completeType {D : Coefficients} (hD : D ∈ feasible) (i : ℕ)
    (q : Fin 2 → ℝ) (hq₀ : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (x s : ℝ) :
    anchorRow (Function.update p i (x + s * q 0)) (s * q 1) D =
      anchorRow (Function.update p i x) s (completeType D i (repeatPenalty D i) q) := by
  have hE := completeType_feasible hD i q hq₀ hq
  rw [anchorRow_update hD p hp hsum _ i, anchorRow_update hE p hp hsum _ i]
  simp only [anchorRow, head, linear, completeType]
  ring
theorem physicalObjective_completeType_loss {D : Coefficients} (hD : D ∈ feasible) (i : ℕ)
    (q : Fin 2 → ℝ) (hq₀ : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (hpi : p i = 0)
    (a x s : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    physicalObjective a (Function.update p i (x + s * q 0)) (s * q 1) D -
      physicalObjective a (Function.update p i x) s (completeType D i (repeatPenalty D i) q) =
        repeatPenalty D i * (x * (s * q 0) + (s * q 0) ^ 2 / 2) := by
  have hrow := anchorRow_completeType hD i q hq₀ hq p hp hsum x s
  have hloss := completeType_loss hD i q hq₀ hq p hp hsum hpi x s hx hs
  rw [physicalObjective_eq_objective, physicalObjective_eq_objective, hrow]
  linarith
theorem exists_completed_head_objective {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s)
    (i : ℕ) (a r z : ℝ) (hz : 0 < z) (hret : 0 ≤ p i - r - z) :
    ∃ E ∈ feasible,
      physicalObjective a (Function.update p i (p i - r - z)) (s + z) E =
        physicalObjective a (Function.update p i (p i - r)) s D -
          repeatPenalty D i * ((p i - r) * z - z ^ 2 / 2) := by
  let S := s + z
  have hS : 0 < S := add_pos_of_nonneg_of_pos hs hz
  let q : Fin 2 → ℝ := fun j => if j = 0 then z / S else s / S
  have hq₀ (j : Fin 2) : 0 ≤ q j := by
    dsimp only [q]
    split_ifs <;> positivity
  have hq : ∑ j, q j = 1 := by
    rw [Fin.sum_univ_two]
    change z / S + s / S = 1
    rw [← add_div, show z + s = S by dsimp [S]; ring, div_self hS.ne']
  have hq0 : S * q 0 = z := by
    simp only [q, ↓reduceIte]
    field_simp
  have hq1 : S * q 1 = s := by
    norm_num [q]
    field_simp
  let E := completeType D i (repeatPenalty D i) q
  have hE : E ∈ feasible := completeType_feasible hD i q hq₀ hq
  have hp0 (j : ℕ) : 0 ≤ Function.update p i 0 j := by
    by_cases hj : j = i
    · subst j
      simp
    · simpa [Function.update_of_ne, hj] using hp j
  have hloss := physicalObjective_completeType_loss hD i q hq₀ hq
    (Function.update p i 0) hp0 (hsum.update i 0) (by simp) a (p i - r - z) S hret hS.le
  rw [hq0, hq1, Function.update_idem, Function.update_idem,
    show p i - r - z + z = p i - r by ring] at hloss
  refine ⟨E, hE, ?_⟩
  nlinarith [hloss]
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableRepeatHalf
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
theorem repeatPenalty_le_max_twoRepeat_half {D : Coefficients} (hD : D ∈ feasible) {i : ℕ}
    (hi : head D i < 1) : repeatPenalty D i ≤ max (twoRepeatPenalty D i) (1 / 2) := by
  let K := max (twoRepeatPenalty D i) (1 / 2)
  have hKhalf : (1 / 2 : ℝ) ≤ K := le_max_right _ _
  have hKtwo : twoRepeatPenalty D i ≤ K := le_max_left _ _
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hKhalf
  apply repeatPenalty_le_of_tests D i K hK
  intro S r
  have htwo : 2 * S.row D + S.charge D - K ≤ 1 := by
    have h := twoRepeatPenalty_test hD S
    linarith
  by_cases hr : r ≤ 2
  · have hsmall : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hsmall with rfl | rfl | rfl
    · simpa using S.zero_test hD
    · simpa using S.one_test hD
    · norm_num
      linarith
  · have hr' : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
    have hrow : S.row D < 1 := (S.row_le_head hD).trans_lt hi
    have hprod := mul_nonneg hK (show 0 ≤ (r : ℝ) - 3 by linarith)
    have hnegative : S.row D - K * ((r : ℝ) + 1) / 2 ≤ 0 := by nlinarith
    have hinc := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (r : ℝ) - 2 by linarith) hnegative
    nlinarith
theorem repeatPenalty_eq_two_of_half_lt_repeat {D : Coefficients} (hD : D ∈ feasible) {i : ℕ}
    (hi : head D i < 1) (hhalf : 1 / 2 < repeatPenalty D i) :
    repeatPenalty D i = twoRepeatPenalty D i := by
  have hmax := repeatPenalty_le_max_twoRepeat_half hD hi
  have htwo : 1 / 2 < twoRepeatPenalty D i := by
    by_contra h
    rw [max_eq_right (le_of_not_gt h)] at hmax
    linarith
  exact repeatPenalty_eq_twoRepeatPenalty hD hi htwo
end Erdos1017.MultipartiteCountableDual
end
end
-- RightQuadraticConstraint
section
noncomputable section
open Filter
open scoped Topology
namespace Erdos1017.Variation
theorem tangent_linear_nonpos_of_right_local_max
    (a b c d L M A C D : ℝ) (hb : 0 < b)
    (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ t s : ℝ, 0 < t → t < ε → |s| < ε →
      a * t ^ 2 + (b + 2 * c * t) * s + d * s ^ 2 = 0 →
      L * t + M * s + A * t ^ 2 + 2 * C * t * s + D * s ^ 2 ≤ 0) : L ≤ 0 := by
  let q := correctionFactor a b c d
  have hq : ContinuousAt q 0 := correctionFactor_continuousAt_zero a b c d hb
  have hs : ContinuousAt (fun t : ℝ => t ^ 2 * q t) 0 := by fun_prop
  have hsmallt : ∀ᶠ t in 𝓝 (0 : ℝ), t < ε := gt_mem_nhds hε
  have hsmalls : ∀ᶠ t in 𝓝 (0 : ℝ), |t ^ 2 * q t| < ε :=
    hs.abs.eventually (gt_mem_nhds (by simpa using hε))
  have hcost : ContinuousAt
      (fun t : ℝ => L + M * t * q t + A * t + 2 * C * t ^ 2 * q t + D * t ^ 3 * (q t) ^ 2) 0 := by
    fun_prop
  have hlim : Tendsto
      (fun t : ℝ => L + M * t * q t + A * t + 2 * C * t ^ 2 * q t + D * t ^ 3 * (q t) ^ 2)
      (𝓝[>] 0) (𝓝 L) := by
    simpa using hcost.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply le_of_tendsto hlim
  filter_upwards [hpos, hsmallt.filter_mono nhdsWithin_le_nhds,
    hsmalls.filter_mono nhdsWithin_le_nhds,
    (correctionFactor_solves_eventually a b c d hb).filter_mono nhdsWithin_le_nhds]
    with t ht hsmallt hsmalls hroot
  have h := hmax t (t ^ 2 * q t) ht hsmallt hsmalls hroot
  have hm : t * (L + M * t * q t + A * t + 2 * C * t ^ 2 * q t + D * t ^ 3 * (q t) ^ 2) ≤ 0 := by
    convert h using 1
    ring
  exact nonpos_of_mul_nonpos_right hm ht
end Erdos1017.Variation
end
end
-- MultipartiteCompletionVariation
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem completion_local_max {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i : ℕ) (hi : 0 < x.2 i) :
    ∃ η : ℝ, 0 < η ∧ ∀ z r : ℝ, 0 < z → z < η → |r| < η →
      2 * (1 - x.2 i) * r - 2 * x.2 i * z + 2 * r ^ 2 + 2 * r * z + z ^ 2 = 0 →
      -(headRow x.2 (MultipartiteProfiles.dust x) D i -
          anchorRow x.2 (MultipartiteProfiles.dust x) D) * r - head D i * r ^ 2 -
        repeatPenalty D i * x.2 i * z + repeatPenalty D i * r * z + repeatPenalty D i * z ^ 2 / 2 ≤ 0 := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.1.2
  have hsum := MultipartiteProfiles.atoms_summable hx.1
  have hsqsum := MultipartiteProfiles.squares_summable hx.1
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hx hε hxvalue).1
  let b := Real.sqrt (∑' k, (x.2 k) ^ 2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = ∑' k, (x.2 k) ^ 2 := Real.sq_sqrt (tsum_nonneg fun k => sq_nonneg _)
  have hb1 : b < 1 := by nlinarith
  have hpb (k : ℕ) : x.2 k ≤ b := by
    have hk := hsqsum.le_tsum k (fun _ _ => sq_nonneg _)
    nlinarith [hp k]
  let η := min (x.2 i / 4) ((1 - b) / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηi : η ≤ x.2 i / 4 := min_le_left _ _
  have hηb : η ≤ (1 - b) / 4 := min_le_right _ _
  refine ⟨η, hη, ?_⟩
  intro z r hz hzη hr hconstraint
  have hr' := abs_lt.mp hr
  have hret : 0 ≤ x.2 i - r - z := by linarith
  have hcorr : 0 ≤ x.2 i - r := by linarith
  have ha : 0 < 1 + r := by linarith
  let p := Function.update x.2 i (x.2 i - r - z)
  have hp' (k : ℕ) : 0 ≤ p k := by
    by_cases hk : k = i
    · subst k
      simpa [p] using hret
    · simpa [p, Function.update_of_ne, hk] using hp k
  have hp1' (k : ℕ) : p k ≤ 1 + r := by
    by_cases hk : k = i
    · subst k
      simp only [p, Function.update_self]
      linarith [hpb i]
    · simp only [p, Function.update_of_ne hk]
      linarith [hpb k]
  have hs := MultipartiteProfiles.dust_nonneg hx.1
  have htotal : 1 + r + (MultipartiteProfiles.dust x + z) + (∑' k, p k) = 1 + x.1 := by
    rw [show p = Function.update x.2 i (x.2 i - r - z) from rfl,
      (hsum.hasSum.update i (x.2 i - r - z)).tsum_eq,
      MultipartiteProfiles.dust_eq_sub_tsum hx.1]
    ring
  have hmoment : (1 + r) ^ 2 + (∑' k, (p k) ^ 2) =
      2 * ε * (1 + r + (MultipartiteProfiles.dust x + z) + ∑' k, p k) ^ 2 := by
    have hpdef : p = Function.update x.2 i (x.2 i + (-r - z)) := by
      dsimp only [p]
      congr 1
      ring
    rw [htotal, hpdef, square_tsum_update x.2 hsqsum i (-r - z)]
    have hold : 1 + (∑' k, (x.2 k) ^ 2) = 2 * ε * (1 + x.1) ^ 2 := hx.2
    nlinarith
  obtain ⟨E, hE, hEobj⟩ := exists_completed_head_objective hD x.2 hp hsum
    (MultipartiteProfiles.dust x) hs i (1 + r) r z hz hret
  have hraw := physicalObjective_le_density_maximum hε hmax hxvalue.le (1 + r) ha
    p hp' hp1' (hsum.update i _) (MultipartiteProfiles.dust x + z) (by positivity) hmoment hE
  rw [htotal] at hraw
  have hden : 0 < (1 + x.1) ^ 2 := by
    have hx0 : 0 ≤ x.1 := hx.1.1.1.1
    positivity
  have hbound := (div_le_div_iff_of_pos_right hden).mp hraw
  have hcorrObj : physicalObjective (1 + r) (Function.update x.2 i (x.2 i - r))
      (MultipartiteProfiles.dust x) D = objective x.2 (MultipartiteProfiles.dust x) D -
        (headRow x.2 (MultipartiteProfiles.dust x) D i -
          anchorRow x.2 (MultipartiteProfiles.dust x) D) * r - head D i * r ^ 2 := by
    rw [physicalObjective_eq_objective,
      objective_update hD x.2 hp hsum (MultipartiteProfiles.dust x) i _ hcorr,
      anchorRow_update hD x.2 hp hsum (MultipartiteProfiles.dust x) i]
    ring
  rw [show p = Function.update x.2 i (x.2 i - r - z) from rfl, hEobj, hcorrObj, hopt] at hbound
  nlinarith
theorem multiplier_le_repeatPenalty {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (i : ℕ) (hi : 0 < x.2 i)
    (hrow : headRow x.2 (MultipartiteProfiles.dust x) D i -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 i - 1)) :
    ℓ ≤ repeatPenalty D i := by
  let ci := headRow x.2 (MultipartiteProfiles.dust x) D i - anchorRow x.2 (MultipartiteProfiles.dust x) D
  let K := repeatPenalty D i
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hx hε hxvalue).1
  have hiQ := (MultipartiteProfiles.squares_summable hx.1).le_tsum i (fun _ _ => sq_nonneg _)
  have hpi : x.2 i < 1 := by nlinarith
  have hden : 0 < 1 - x.2 i := by linarith
  let κ := x.2 i / (1 - x.2 i)
  have hκ : κ * (1 - x.2 i) = x.2 i := div_mul_cancel₀ _ hden.ne'
  obtain ⟨η, hη, hlocal⟩ := completion_local_max hε hx hmax hxvalue hD hopt i hi
  let η' := η / (|κ| + 2)
  have hη' : 0 < η' := div_pos hη (by positivity)
  have hηeq : η' * (|κ| + 2) = η :=
    div_mul_cancel₀ _ (ne_of_gt (by positivity : (0 : ℝ) < |κ| + 2))
  have hηle : η' ≤ η := div_le_self hη.le (by linarith [abs_nonneg κ])
  have hlinear := Variation.tangent_linear_nonpos_of_right_local_max
    (2 * κ ^ 2 + 2 * κ + 1) (2 * (1 - x.2 i)) (2 * κ + 1) 2
    (-ci * κ - K * x.2 i) (-ci) (-head D i * κ ^ 2 + K * κ + K / 2)
    ((-2 * head D i * κ + K) / 2) (-head D i)
    (by linarith) η' hη' (by
      intro t r ht htη hr hroot
      have hrt : |κ * t + r| < η := by
        have htri := abs_add_le (κ * t) r
        rw [abs_mul, abs_of_pos ht] at htri
        have hprod := mul_le_mul_of_nonneg_left htη.le (abs_nonneg κ)
        nlinarith
      have htη' : t < η := htη.trans_le hηle
      have hconstraint : 2 * (1 - x.2 i) * (κ * t + r) - 2 * x.2 i * t +
          2 * (κ * t + r) ^ 2 + 2 * (κ * t + r) * t + t ^ 2 = 0 := by
        have hκt := congrArg (fun z : ℝ => z * t) hκ
        nlinarith [hroot]
      have h := hlocal t (κ * t + r) ht htη' hrt hconstraint
      change -ci * (κ * t + r) - head D i * (κ * t + r) ^ 2 -
        K * x.2 i * t + K * (κ * t + r) * t + K * t ^ 2 / 2 ≤ 0 at h
      convert h using 1
      ring)
  have hlin : -ci * κ = ℓ * x.2 i := by
    have hrow' : ci = ℓ * (x.2 i - 1) := hrow
    have hrowκ := congrArg (fun z : ℝ => z * κ) hrow'
    have hκℓ := congrArg (fun z : ℝ => ℓ * z) hκ
    nlinarith
  rw [hlin] at hlinear
  have hprod : (ℓ - K) * x.2 i ≤ 0 := by nlinarith
  have hnonpos := nonpos_of_mul_nonpos_left hprod hi
  exact sub_nonpos.mp hnonpos
theorem twoRepeat_bounds_of_half_lt_multiplier {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (hℓ : 1 / 2 < ℓ) (i : ℕ) (hi : 0 < x.2 i) (hti : head D i < 1)
    (hrow : headRow x.2 (MultipartiteProfiles.dust x) D i -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 i - 1)) :
    ℓ ≤ twoRepeatPenalty D i ∧ repeatPenalty D i = twoRepeatPenalty D i ∧ ℓ < 1 := by
  have hfull := multiplier_le_repeatPenalty hε hx hmax hxvalue hD hopt ℓ i hi hrow
  have heq := repeatPenalty_eq_two_of_half_lt_repeat hD hti (hℓ.trans_le hfull)
  exact ⟨by rwa [← heq], heq, hfull.trans_lt ((repeatPenalty_le_head hD i).trans_lt hti)⟩
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableEuler
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteCountableDual
theorem weighted_headRow_sum {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (s : ℝ) :
    Summable (fun i => p i * headRow p s D i) ∧
      (∑' i, p i * headRow p s D i) =
        (∑' i, head D i * p i) -
          2 * (∑' z : ℕ × ℕ, if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0) -
          s * (∑' i, incident D i * p i) := by
  let a : ℕ × ℕ → ℝ := fun z =>
    if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0
  let k : ℕ × ℕ → ℝ := fun z =>
    MultipartiteCountableMeasure.kernel D (.inl (some z.1)) (.inl (some z.2)) * p z.1 * p z.2
  have ha : Summable a := pair_summable p hp hsum hD.1
  have hk : Summable k := by
    apply (hsum.mul_of_nonneg hsum hp hp).of_norm_bounded
    intro z
    dsimp [k]
    rw [abs_mul, abs_mul, abs_of_nonneg (hp _), abs_of_nonneg (hp _)]
    have hb := MultipartiteCountableMeasure.norm_kernel_le_one hD
      (.inl (some z.1)) (.inl (some z.2))
    rw [Real.norm_eq_abs] at hb
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (hp z.1)) (hp z.2)).trans_eq (by ring)
  have hka (z : ℕ × ℕ) : k z = -(a z + a z.swap) := by
    rcases lt_trichotomy z.1 z.2 with h | h | h
    · simp [k, a, MultipartiteCountableMeasure.kernel, h, not_lt_of_gt h]
    · simp [k, a, MultipartiteCountableMeasure.kernel, h]
    · simp [k, a, MultipartiteCountableMeasure.kernel, h, not_lt_of_gt h]
      ring
  have hksum : (∑' z, k z) = -2 * ∑' z, a z := by
    have hswap : (∑' z : ℕ × ℕ, a z.swap) = ∑' z, a z :=
      (Equiv.prodComm ℕ ℕ).tsum_eq a
    rw [tsum_congr hka, tsum_neg, ha.tsum_add ha.prod_symm, hswap]
    ring
  have hh := head_summable p hp hsum hD.1
  have hi := incident_summable p hp hsum hD.1
  have hrow (i : ℕ) : p i * headRow p s D i =
      head D i * p i + (∑' j, k (i, j)) - s * (incident D i * p i) := by
    have hinner : p i * (∑' j, MultipartiteCountableMeasure.kernel D
        (.inl (some i)) (.inl (some j)) * p j) = ∑' j, k (i, j) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      dsimp [k]
      ring
    unfold headRow
    rw [mul_sub, mul_add, hinner]
    ring
  have hs := (hh.add hk.prod).sub (hi.mul_left s)
  refine ⟨hs.congr (fun i => (hrow i).symm), ?_⟩
  rw [tsum_congr hrow, (hh.add hk.prod).tsum_sub (hi.mul_left s),
    hh.tsum_add hk.prod, ← hk.tsum_prod, hksum, tsum_mul_left]
  dsimp only [a]
  ring
theorem row_euler {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (s : ℝ) :
    anchorRow p s D + (∑' i, p i * headRow p s D i) + s * dustRow p s D =
      2 * objective p s D := by
  rw [(weighted_headRow_sum hD p hp hsum s).2]
  unfold anchorRow dustRow objective
  rw [tsum_mul_right]
  ring
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteGamma
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem gamma_identity_of_head_multiplier {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (hrows : ∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1))
    (i : ℕ) (hi : 0 < x.2 i) :
    (anchorRow x.2 (MultipartiteProfiles.dust x) D - ℓ) / (1 + x.1) =
      2 * (MultipartiteProfiles.normalizedValue x - ℓ * ε) := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.1.2
  have hsum := MultipartiteProfiles.atoms_summable hx.1
  have hsqsum := MultipartiteProfiles.squares_summable hx.1
  let R := anchorRow x.2 (MultipartiteProfiles.dust x) D
  have hterm (k : ℕ) : x.2 k * headRow x.2 (MultipartiteProfiles.dust x) D k =
      (R - ℓ) * x.2 k + ℓ * (x.2 k) ^ 2 := by
    by_cases hk : 0 < x.2 k
    · have h := hrows k hk
      change headRow x.2 (MultipartiteProfiles.dust x) D k - R = ℓ * (x.2 k - 1) at h
      nlinarith
    · have hk0 : x.2 k = 0 := le_antisymm (le_of_not_gt hk) (hp k)
      simp [hk0]
  have hhead : (∑' k, x.2 k * headRow x.2 (MultipartiteProfiles.dust x) D k) =
      (R - ℓ) * (∑' k, x.2 k) + ℓ * (∑' k, (x.2 k) ^ 2) := by
    rw [tsum_congr hterm, (hsum.mul_left (R - ℓ)).tsum_add (hsqsum.mul_left ℓ),
      tsum_mul_left, tsum_mul_left]
  have hdust : MultipartiteProfiles.dust x * dustRow x.2 (MultipartiteProfiles.dust x) D =
      MultipartiteProfiles.dust x * (R - ℓ) := by
    by_cases hs0 : MultipartiteProfiles.dust x = 0
    · simp [hs0]
    · have hs : 0 < MultipartiteProfiles.dust x :=
        lt_of_le_of_ne (MultipartiteProfiles.dust_nonneg hx.1) (Ne.symm hs0)
      rw [dust_row_of_head_multiplier hε hx hmax hxvalue hD hopt ℓ hrows i hi hs]
  have heuler := row_euler hD x.2 hp hsum (MultipartiteProfiles.dust x)
  rw [hhead, hdust, hopt] at heuler
  have hT : MultipartiteProfiles.dust x + (∑' k, x.2 k) = x.1 := by
    rw [MultipartiteProfiles.dust_eq_sub_tsum hx.1]
    ring
  have hTweighted := congrArg (fun z : ℝ => (R - ℓ) * z) hT
  have heuler' : R + (R - ℓ) * x.1 + ℓ * (∑' k, (x.2 k) ^ 2) =
      2 * MultipartiteProfiles.limitValue x := by
    change R + ((R - ℓ) * (∑' k, x.2 k) + ℓ * (∑' k, (x.2 k) ^ 2)) +
      MultipartiteProfiles.dust x * (R - ℓ) = _ at heuler
    nlinarith [hTweighted]
  have hmoment : 1 + (∑' k, (x.2 k) ^ 2) = 2 * ε * (1 + x.1) ^ 2 := hx.2
  have hmomentℓ := congrArg (fun z : ℝ => ℓ * z) hmoment
  have hden : 0 < 1 + x.1 := by linarith [hx.1.1.1.1]
  change (R - ℓ) / (1 + x.1) = _
  unfold MultipartiteProfiles.normalizedValue
  field_simp [hden.ne']
  nlinarith [hmomentℓ, heuler']
theorem positive_gamma_of_half_lt_multiplier {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (hℓ : 1 / 2 < ℓ)
    (hrows : ∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1))
    (i : ℕ) (hi : 0 < x.2 i) (hti : head D i < 1) :
    ℓ < 1 ∧ 0 < 2 * (MultipartiteProfiles.normalizedValue x - ℓ * ε) ∧
      (anchorRow x.2 (MultipartiteProfiles.dust x) D - ℓ) / (1 + x.1) =
        2 * (MultipartiteProfiles.normalizedValue x - ℓ * ε) := by
  have hbound := twoRepeat_bounds_of_half_lt_multiplier hε hx hmax hxvalue hD hopt ℓ hℓ i hi hti (hrows i hi)
  refine ⟨hbound.2.2, ?_, gamma_identity_of_head_multiplier hε hx hmax hxvalue hD hopt ℓ hrows i hi⟩
  nlinarith [mul_pos hε (sub_pos.mpr hbound.2.2)]
end Erdos1017.MultipartiteCountableDual
end
end
-- DustCellSurgery
section
noncomputable section
namespace Erdos1017.MultipartiteDust
open scoped BigOperators
def prependDustHead {m : ℕ} (C : Coefficients m) : Coefficients (m + 1)
  | .inl j => Fin.cases (2 * linear C - penalty C) (head C) j
  | .inr (.inl (j, k)) => Fin.cases (Fin.cases 0 (fun k => 2 * incident C k) k)
      (fun j => Fin.cases (2 * incident C j) (fun k => pair C j k) k) j
  | .inr (.inr (.inl j)) => Fin.cases (2 * penalty C) (incident C) j
  | .inr (.inr (.inr b)) => C (.inr (.inr (.inr b)))
theorem prependDustHead_objective {m : ℕ} (C : Coefficients m) (p : Fin m → ℝ) (z s : ℝ) :
    objective (Fin.cons z p) s (prependDustHead C) = objective p s C +
      z * (2 * linear C - penalty C - 2 * (∑ j, incident C j * p j) - 2 * penalty C * s) := by
  simp only [objective, head, pair, incident, linear, penalty, prependDustHead,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ,
    Fin.succ_pos, Fin.succ_lt_succ_iff, Fin.not_lt_zero, ↓reduceIte,
    zero_mul, mul_zero, zero_add, mul_one]
  have hrow : (∑ j, 2 * C (.inr (.inr (.inl j))) * z * p j) =
      2 * z * ∑ j, C (.inr (.inr (.inl j))) * p j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hrow]
  ring
theorem prependDustHead_gain {m : ℕ} (C : Coefficients m) (p : Fin m → ℝ) (z s : ℝ) :
    objective (Fin.cons z p) (s - z) (prependDustHead C) = objective p s C +
      z * (linear C - (∑ j, incident C j * p j) - penalty C * s - penalty C) +
        3 * penalty C * z ^ 2 / 2 := by
  rw [prependDustHead_objective, objective_dust_split, objective_dust_split]
  ring
theorem prependDustHead_charge {m : ℕ} (C : Coefficients m)
    (X : Selector.Selection (m + 1)) (k : ℕ) :
    charge (prependDustHead C) X k = charge C (fun j => X j.succ) (k + if X 0 then 2 else 0) := by
  have hbits : (fun j => Selector.bit (X j)) =
      Fin.cons (Selector.bit (X 0)) (fun j => Selector.bit (X j.succ)) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  rw [DustCellBridge.charge_eq_objective, hbits, prependDustHead_objective,
    DustCellBridge.charge_eq_objective]
  simp only [penalty, prependDustHead]
  cases hX : X 0
  · simp [Selector.bit]
  · simp only [↓reduceIte, Selector.bit]
    rw [objective_dust_split, objective_dust_split]
    push_cast
    unfold penalty
    ring
theorem prependDustHead_tests {m : ℕ} (C : Coefficients m)
    (hC : ∀ X k, charge C X k ≤ 1) : ∀ X k, charge (prependDustHead C) X k ≤ 1 := by
  intro X k
  rw [prependDustHead_charge]
  exact hC _ _
end Erdos1017.MultipartiteDust
end
end
-- CountableDustCellSurgery
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
def prependDustHead (D : Coefficients) : Coefficients
  | .inl 0 => 2 * linear D - penalty D
  | .inl (j + 1) => head D j
  | .inr (.inl (0, 0)) => 0
  | .inr (.inl (0, k + 1)) => 2 * incident D k
  | .inr (.inl (j + 1, 0)) => 2 * incident D j
  | .inr (.inl (j + 1, k + 1)) => pair D j k
  | .inr (.inr (.inl 0)) => 2 * penalty D
  | .inr (.inr (.inl (j + 1))) => incident D j
  | .inr (.inr (.inr b)) => D (.inr (.inr (.inr b)))
def prependMass (z : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => z
  | j + 1 => p j
theorem prependMass_nonneg (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (z : ℝ) (hz : 0 ≤ z) :
    ∀ j, 0 ≤ prependMass z p j := by
  intro j
  cases j with
  | zero => exact hz
  | succ j => exact hp j
theorem prependMass_summable (p : ℕ → ℝ) (hsum : Summable p) (z : ℝ) :
    Summable (prependMass z p) := by
  apply (summable_nat_add_iff 1).mp
  exact hsum
theorem prependMass_tsum (p : ℕ → ℝ) (hsum : Summable p) (z : ℝ) :
    (∑' j, prependMass z p j) = z + ∑' j, p j :=
  (prependMass_summable p hsum z).tsum_eq_zero_add
theorem prependMass_square_tsum (p : ℕ → ℝ) (hsum : Summable (fun j => (p j) ^ 2)) (z : ℝ) :
    (∑' j, (prependMass z p j) ^ 2) = z ^ 2 + ∑' j, (p j) ^ 2 := by
  have heq : (fun j => (prependMass z p j) ^ 2) = prependMass (z ^ 2) (fun j => (p j) ^ 2) := by
    funext j
    cases j <;> rfl
  rw [heq, prependMass_tsum _ hsum]
theorem restrict_prependDustHead (D : Coefficients) (n : ℕ) :
    restrict (n + 1) (prependDustHead D) = MultipartiteDust.prependDustHead (restrict n D) := by
  funext c
  rcases c with j | (⟨j, k⟩ | (j | b))
  · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun k => ?_) k <;> rfl
    · refine Fin.cases ?_ (fun k => ?_) k <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  · rfl
theorem prependDustHead_tests {D : Coefficients} (hD : D ∈ feasible) :
    ∀ n X k, MultipartiteDust.charge (restrict n (prependDustHead D)) X k ≤ 1 := by
  intro n X k
  cases n with
  | zero =>
    have heq : restrict 0 (prependDustHead D) = restrict 0 D := by
      funext c
      rcases c with j | (⟨j, l⟩ | (j | b))
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · rfl
    rw [heq]
    exact hD.2 0 X k
  | succ n =>
    rw [restrict_prependDustHead]
    exact MultipartiteDust.prependDustHead_tests _ (hD.2 n) X k
theorem prependDustHead_bound {D : Coefficients} (hD : D ∈ feasible) :
    ∀ c, ‖prependDustHead D c‖ ≤ 3 := by
  have hc (c : Coordinate) : 0 ≤ D c ∧ D c ≤ 1 := ⟨hD.1.1 c, hD.1.2 c⟩
  intro c
  rw [Real.norm_eq_abs, abs_le]
  rcases c with j | (⟨j, k⟩ | (j | b))
  · cases j with
    | zero =>
      dsimp only [prependDustHead, linear, penalty]
      constructor <;> linarith [hc (.inr (.inr (.inr false))), hc (.inr (.inr (.inr true)))]
    | succ j =>
      dsimp only [prependDustHead, head]
      constructor <;> linarith [hc (.inl j)]
  · cases j with
    | zero =>
      cases k with
      | zero => simp [prependDustHead]
      | succ k =>
        dsimp only [prependDustHead, incident]
        constructor <;> linarith [hc (.inr (.inr (.inl k)))]
    | succ j =>
      cases k with
      | zero =>
        dsimp only [prependDustHead, incident]
        constructor <;> linarith [hc (.inr (.inr (.inl j)))]
      | succ k =>
        dsimp only [prependDustHead, pair]
        constructor <;> linarith [hc (.inr (.inl (j, k)))]
  · cases j with
    | zero =>
      dsimp only [prependDustHead, penalty]
      constructor <;> linarith [hc (.inr (.inr (.inr true)))]
    | succ j =>
      dsimp only [prependDustHead, incident]
      constructor <;> linarith [hc (.inr (.inr (.inl j)))]
  · dsimp only [prependDustHead]
    constructor <;> linarith [hc (.inr (.inr (.inr b)))]
theorem prependDustHead_gain {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (z s : ℝ) (hz : 0 ≤ z) :
    objective (prependMass z p) (s - z) (prependDustHead D) = objective p s D +
      z * (dustRow p s D - penalty D) + 3 * penalty D * z ^ 2 / 2 := by
  have hleft := (objective_restrict_tendsto_of_bound (prependDustHead D) 3 (by norm_num)
    (prependDustHead_bound hD) (prependMass z p) (prependMass_nonneg p hp z hz)
    (prependMass_summable p hsum z) (s - z)).comp (Filter.tendsto_add_atTop_nat 1)
  have hrow : Filter.Tendsto (fun n => linear D -
      (∑ j ∈ Finset.range n, incident D j * p j) - penalty D * s)
      Filter.atTop (nhds (dustRow p s D)) :=
    (tendsto_const_nhds.sub (incident_summable p hp hsum hD.1).hasSum.tendsto_sum_nat).sub_const
      (penalty D * s)
  have hright := ((objective_restrict_tendsto p hp hsum s hD.1).add
    ((hrow.sub_const (penalty D)).const_mul z)).add_const (3 * penalty D * z ^ 2 / 2)
  apply tendsto_nhds_unique hleft
  apply Filter.Tendsto.congr' _ hright
  apply Filter.Eventually.of_forall
  intro n
  have hmass : (fun j : Fin (n + 1) => prependMass z p j.val) =
      Fin.cons z (fun j : Fin n => p j.val) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  dsimp only [Function.comp_def]
  rw [restrict_prependDustHead, hmass, MultipartiteDust.prependDustHead_gain]
  have hsumFin := Fin.sum_univ_eq_sum_range (fun j => incident D j * p j) n
  simp only [MultipartiteDust.linear, MultipartiteDust.penalty, MultipartiteDust.incident, restrict]
  rw [← hsumFin]
  rfl
theorem anchorRow_prependDustHead {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (z s : ℝ) :
    anchorRow (prependMass z p) (s - z) (prependDustHead D) =
      anchorRow p s D + z * (linear D - penalty D) := by
  have hseries : Summable (fun j => head (prependDustHead D) j * prependMass z p j) := by
    apply (summable_nat_add_iff 1).mp
    exact head_summable p hp hsum hD.1
  have hh := hseries.tsum_eq_zero_add
  unfold anchorRow
  rw [hh]
  simp only [head, linear, penalty, prependDustHead, prependMass]
  ring
theorem physicalObjective_prependDustHead_gain {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : Summable p) (a z s : ℝ) (hz : 0 ≤ z) :
    physicalObjective a (prependMass z p) (s - z) (prependDustHead D) = physicalObjective a p s D +
      z * (dustRow p s D - penalty D + (a - 1) * (linear D - penalty D)) +
        3 * penalty D * z ^ 2 / 2 := by
  simp only [physicalObjective_eq_objective]
  rw [prependDustHead_gain hD p hp hsum z s hz, anchorRow_prependDustHead hD p hp hsum z s]
  ring
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteDustCellVariation
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem dust_cell_local_max {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i : ℕ) (hi : 0 < x.2 i) (hs : 0 < MultipartiteProfiles.dust x) :
    ∃ η : ℝ, 0 < η ∧ ∀ z r : ℝ, 0 < z → z < η → |r| < η →
      2 * (1 - x.2 i) * r + 2 * r ^ 2 + z ^ 2 = 0 →
      z * (dustRow x.2 (MultipartiteProfiles.dust x) D - penalty D) -
        (headRow x.2 (MultipartiteProfiles.dust x) D i -
          anchorRow x.2 (MultipartiteProfiles.dust x) D) * r - head D i * r ^ 2 +
        (incident D i + linear D - penalty D) * z * r + 3 * penalty D * z ^ 2 / 2 ≤ 0 := by
  have hp : ∀ k, 0 ≤ x.2 k := hx.1.1.1.2
  have hsum := MultipartiteProfiles.atoms_summable hx.1
  have hsqsum := MultipartiteProfiles.squares_summable hx.1
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hx hε hxvalue).1
  let b := Real.sqrt (∑' k, (x.2 k) ^ 2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = ∑' k, (x.2 k) ^ 2 := Real.sq_sqrt (tsum_nonneg fun k => sq_nonneg _)
  have hb1 : b < 1 := by nlinarith
  have hpb (k : ℕ) : x.2 k ≤ b := by
    have hk := hsqsum.le_tsum k (fun _ _ => sq_nonneg _)
    nlinarith [hp k]
  let η := min (x.2 i / 4) (min (MultipartiteProfiles.dust x / 2) ((1 - b) / 4))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηi : η ≤ x.2 i / 4 := min_le_left _ _
  have hηs : η ≤ MultipartiteProfiles.dust x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηb : η ≤ (1 - b) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, ?_⟩
  intro z r hz hzη hr hconstraint
  have hr' := abs_lt.mp hr
  have hcorr : 0 ≤ x.2 i - r := by linarith
  have hsd : 0 ≤ MultipartiteProfiles.dust x - z := by linarith
  have ha : 0 < 1 + r := by linarith
  let q := Function.update x.2 i (x.2 i - r)
  have hq (k : ℕ) : 0 ≤ q k := by
    by_cases hk : k = i
    · subst k
      simpa [q] using hcorr
    · simpa [q, Function.update_of_ne, hk] using hp k
  have hqsum : Summable q := hsum.update i _
  have hqsq : Summable (fun k => (q k) ^ 2) := by
    have heq : (fun k => (q k) ^ 2) = Function.update (fun k => (x.2 k) ^ 2) i ((x.2 i - r) ^ 2) := by
      funext k
      by_cases hk : k = i <;> simp [q, Function.update_of_ne, hk]
    rw [heq]
    exact hsqsum.update i _
  let p := prependMass z q
  have hp' : ∀ k, 0 ≤ p k := prependMass_nonneg q hq z hz.le
  have hp1' (k : ℕ) : p k ≤ 1 + r := by
    cases k with
    | zero => change z ≤ 1 + r; linarith
    | succ k =>
      change q k ≤ 1 + r
      by_cases hk : k = i
      · subst k
        simp only [q, Function.update_self]
        linarith [hpb i]
      · simp only [q, Function.update_of_ne hk]
        linarith [hpb k]
  have htotal : 1 + r + (MultipartiteProfiles.dust x - z) + (∑' k, p k) = 1 + x.1 := by
    rw [show p = prependMass z q from rfl, prependMass_tsum q hqsum z,
      show q = Function.update x.2 i (x.2 i - r) from rfl,
      (hsum.hasSum.update i (x.2 i - r)).tsum_eq,
      MultipartiteProfiles.dust_eq_sub_tsum hx.1]
    ring
  have hqmoment : (∑' k, (q k) ^ 2) = (∑' k, (x.2 k) ^ 2) - 2 * x.2 i * r + r ^ 2 := by
    have hqdef : q = Function.update x.2 i (x.2 i + (-r)) := by
      dsimp only [q]
      congr 1
    rw [hqdef, square_tsum_update x.2 hsqsum i (-r)]
    ring
  have hmoment : (1 + r) ^ 2 + (∑' k, (p k) ^ 2) =
      2 * ε * (1 + r + (MultipartiteProfiles.dust x - z) + ∑' k, p k) ^ 2 := by
    rw [htotal, show p = prependMass z q from rfl, prependMass_square_tsum q hqsq z, hqmoment]
    have hold : 1 + (∑' k, (x.2 k) ^ 2) = 2 * ε * (1 + x.1) ^ 2 := hx.2
    nlinarith
  have hpen : 0 ≤ penalty (prependDustHead D) := hD.1.1 _
  have hraw := physicalObjective_le_density_maximum_of_bounded_tests hε hmax hxvalue.le
    (prependDustHead D) 3 (by norm_num) (prependDustHead_bound hD) (prependDustHead_tests hD) hpen
    (1 + r) ha p hp' hp1' (prependMass_summable q hqsum z)
    (MultipartiteProfiles.dust x - z) hsd hmoment
  rw [htotal] at hraw
  have hden : 0 < (1 + x.1) ^ 2 := by
    have hx0 : 0 ≤ x.1 := hx.1.1.1.1
    positivity
  have hbound := (div_le_div_iff_of_pos_right hden).mp hraw
  have hcorrObj : physicalObjective (1 + r) q (MultipartiteProfiles.dust x) D =
      objective x.2 (MultipartiteProfiles.dust x) D -
        (headRow x.2 (MultipartiteProfiles.dust x) D i - anchorRow x.2 (MultipartiteProfiles.dust x) D) * r -
        head D i * r ^ 2 := by
    rw [physicalObjective_eq_objective, show q = Function.update x.2 i (x.2 i - r) from rfl,
      objective_update hD x.2 hp hsum (MultipartiteProfiles.dust x) i _ hcorr,
      anchorRow_update hD x.2 hp hsum (MultipartiteProfiles.dust x) i]
    ring
  have hnewObj := physicalObjective_prependDustHead_gain hD q hq hqsum (1 + r) z
    (MultipartiteProfiles.dust x) hz.le
  rw [hcorrObj, show q = Function.update x.2 i (x.2 i - r) from rfl,
    dustRow_head_update hD x.2 hp hsum (MultipartiteProfiles.dust x) i] at hnewObj
  rw [show p = prependMass z q from rfl, hnewObj, hopt] at hbound
  nlinarith
theorem dust_penalty_floor {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (i : ℕ) (hi : 0 < x.2 i) (hs : 0 < MultipartiteProfiles.dust x) :
    dustRow x.2 (MultipartiteProfiles.dust x) D ≤ penalty D := by
  have hQ := (MultipartiteProfiles.above_missing_density_bounds hx hε hxvalue).1
  have hiQ := (MultipartiteProfiles.squares_summable hx.1).le_tsum i (fun _ _ => sq_nonneg _)
  have hpi : x.2 i < 1 := by nlinarith
  obtain ⟨η, hη, hlocal⟩ := dust_cell_local_max hε hx hmax hxvalue hD hopt i hi hs
  have hlinear := Variation.tangent_linear_nonpos_of_right_local_max
    1 (2 * (1 - x.2 i)) 0 2
    (dustRow x.2 (MultipartiteProfiles.dust x) D - penalty D)
    (-(headRow x.2 (MultipartiteProfiles.dust x) D i - anchorRow x.2 (MultipartiteProfiles.dust x) D))
    (3 * penalty D / 2) ((incident D i + linear D - penalty D) / 2) (-head D i)
    (by linarith) η hη (by
      intro z r hz hzη hr hroot
      have hconstraint : 2 * (1 - x.2 i) * r + 2 * r ^ 2 + z ^ 2 = 0 := by nlinarith
      have h := hlocal z r hz hzη hr hconstraint
      convert h using 1
      ring)
  exact sub_nonpos.mp hlinear
end Erdos1017.MultipartiteCountableDual
end
end
-- MultipartiteDustFloors
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
theorem incident_floor_of_head_multiplier {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (hrows : ∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1))
    (i : ℕ) (hi : 0 < x.2 i) (hs : 0 < MultipartiteProfiles.dust x) :
    anchorRow x.2 (MultipartiteProfiles.dust x) D - ℓ ≤ incident D i * (1 - x.2 i) ∧
      anchorRow x.2 (MultipartiteProfiles.dust x) D - ℓ ≤ incident D i := by
  have hfloor := incident_floor_at_optimum hx.1 hD hopt i hi
  rw [dust_row_of_head_multiplier hε hx hmax hxvalue hD hopt ℓ hrows i hi hs] at hfloor
  refine ⟨hfloor, hfloor.trans ?_⟩
  have hci : 0 ≤ incident D i := hD.1.1 _
  nlinarith [mul_nonneg hci hi.le]
theorem penalty_floor_of_head_multiplier {ε : ℝ} (hε : 0 < ε) {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε)
    (hmax : ∀ y ∈ MultipartiteProfiles.densityFiber (1 / Real.sqrt ε - 1) ε,
      MultipartiteProfiles.normalizedValue y ≤ MultipartiteProfiles.normalizedValue x)
    (hxvalue : ε < MultipartiteProfiles.normalizedValue x)
    {D : Coefficients} (hD : D ∈ feasible)
    (hopt : objective x.2 (MultipartiteProfiles.dust x) D = MultipartiteProfiles.limitValue x)
    (ℓ : ℝ) (hrows : ∀ k, 0 < x.2 k → headRow x.2 (MultipartiteProfiles.dust x) D k -
      anchorRow x.2 (MultipartiteProfiles.dust x) D = ℓ * (x.2 k - 1))
    (i : ℕ) (hi : 0 < x.2 i) (hs : 0 < MultipartiteProfiles.dust x) :
    anchorRow x.2 (MultipartiteProfiles.dust x) D - ℓ ≤ penalty D := by
  have h := dust_penalty_floor hε hx hmax hxvalue hD hopt i hi hs
  rwa [dust_row_of_head_multiplier hε hx hmax hxvalue hD hopt ℓ hrows i hi hs] at h
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableDualMask
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.MultipartiteDust
def maskHeads {m : ℕ} (C : Coefficients m) (keep : Fin m → Bool) : Coefficients m
  | .inl i => if keep i then head C i else 0
  | .inr (.inl (i, j)) => if keep i && keep j then pair C i j else 0
  | .inr (.inr (.inl i)) => if keep i then incident C i else 0
  | .inr (.inr (.inr b)) => C (.inr (.inr (.inr b)))
theorem maskHeads_charge {m : ℕ} (C : Coefficients m) (keep X : Fin m → Bool) (k : ℕ) :
    charge (maskHeads C keep) X k = charge C (fun i => X i && keep i) k := by
  have hh (i : Fin m) : head (maskHeads C keep) i * Selector.bit (X i) =
      head C i * Selector.bit (X i && keep i) := by
    cases hi : keep i <;> simp [head, maskHeads, Selector.bit, hi]
  have hp (i j : Fin m) : pair (maskHeads C keep) i j * (if i < j then 1 else 0) *
      Selector.bit (X i) * Selector.bit (X j) =
      pair C i j * (if i < j then 1 else 0) *
        Selector.bit (X i && keep i) * Selector.bit (X j && keep j) := by
    cases hi : keep i <;> cases hj : keep j <;> simp [pair, maskHeads, Selector.bit, hi, hj]
  have hi (i : Fin m) : incident (maskHeads C keep) i * Selector.bit (X i) =
      incident C i * Selector.bit (X i && keep i) := by
    cases hi : keep i <;> simp [incident, maskHeads, Selector.bit, hi]
  simp only [charge, hh, hp, hi, linear, penalty, maskHeads]
theorem maskHeads_feasible {m : ℕ} {C : Coefficients m} (hC : C ∈ feasible m)
    (keep : Fin m → Bool) : maskHeads C keep ∈ feasible m := by
  have hb (c : Coordinate m) : 0 ≤ maskHeads C keep c ∧ maskHeads C keep c ≤ 1 := by
    rcases c with i | (⟨i, j⟩ | (i | b)) <;> dsimp only [maskHeads]
    all_goals (try split_ifs) <;> first
      | exact ⟨hC.1.1 _, hC.1.2 _⟩
      | exact ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨fun c => (hb c).1, fun c => (hb c).2⟩, ?_⟩
  intro X k
  rw [maskHeads_charge]
  exact hC.2 _ _
end Erdos1017.MultipartiteDust
namespace Erdos1017.MultipartiteCountableDual
def maskHeads (D : Coefficients) (keep : ℕ → Bool) : Coefficients
  | .inl i => if keep i then head D i else 0
  | .inr (.inl (i, j)) => if keep i && keep j then pair D i j else 0
  | .inr (.inr (.inl i)) => if keep i then incident D i else 0
  | .inr (.inr (.inr b)) => D (.inr (.inr (.inr b)))
theorem restrict_maskHeads (D : Coefficients) (keep : ℕ → Bool) (n : ℕ) :
    restrict n (maskHeads D keep) = MultipartiteDust.maskHeads (restrict n D)
      (fun i : Fin n => keep i.val) := by
  funext c
  rcases c with i | (⟨i, j⟩ | (i | b)) <;> rfl
theorem maskHeads_feasible {D : Coefficients} (hD : D ∈ feasible) (keep : ℕ → Bool) :
    maskHeads D keep ∈ feasible := by
  have hb (c : Coordinate) : 0 ≤ maskHeads D keep c ∧ maskHeads D keep c ≤ 1 := by
    rcases c with i | (⟨i, j⟩ | (i | b)) <;> dsimp only [maskHeads]
    all_goals (try split_ifs) <;> first
      | exact ⟨hD.1.1 _, hD.1.2 _⟩
      | exact ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨fun c => (hb c).1, fun c => (hb c).2⟩, ?_⟩
  intro n X k
  rw [restrict_maskHeads]
  exact (MultipartiteDust.maskHeads_feasible (restrict_mem_feasible hD n) _).2 X k
theorem objective_maskHeads (D : Coefficients) (keep : ℕ → Bool) (p : ℕ → ℝ) (s : ℝ)
    (hp : ∀ i, keep i = false → p i = 0) : objective p s (maskHeads D keep) = objective p s D := by
  have hh (i : ℕ) : head (maskHeads D keep) i * p i = head D i * p i := by
    cases hi : keep i
    · simp [head, maskHeads, hi, hp i hi]
    · simp [head, maskHeads, hi]
  have hi (i : ℕ) : incident (maskHeads D keep) i * p i * s = incident D i * p i * s := by
    cases hi : keep i
    · simp [incident, maskHeads, hi, hp i hi]
    · simp [incident, maskHeads, hi]
  have hpair (z : ℕ × ℕ) :
      (if z.1 < z.2 then pair (maskHeads D keep) z.1 z.2 * p z.1 * p z.2 else 0) =
      (if z.1 < z.2 then pair D z.1 z.2 * p z.1 * p z.2 else 0) := by
    by_cases hij : z.1 < z.2
    · cases hi : keep z.1
      · simp [hij, pair, maskHeads, hi, hp z.1 hi]
      · cases hj : keep z.2
        · simp [hij, pair, maskHeads, hi, hj, hp z.2 hj]
        · simp [hij, pair, maskHeads, hi, hj]
    · simp [hij]
  simp only [objective, hh, hi, hpair, linear, penalty, maskHeads]
theorem exists_supported_profile_optimal {L : ℝ} {x : MultipartiteProfiles.Profile}
    (hx : x ∈ MultipartiteProfiles.space L) :
    ∃ D ∈ feasible,
      MultipartiteProfiles.limitValue x = objective x.2 (MultipartiteProfiles.dust x) D ∧
      ∀ i, x.2 i = 0 → head D i = 0 ∧ incident D i = 0 ∧
        ∀ j, pair D i j = 0 ∧ pair D j i = 0 := by
  classical
  obtain ⟨D, hD, heq⟩ := exists_profile_optimal hx
  let keep : ℕ → Bool := fun i => decide (x.2 i ≠ 0)
  refine ⟨maskHeads D keep, maskHeads_feasible hD keep, ?_, ?_⟩
  · rw [objective_maskHeads D keep x.2 (MultipartiteProfiles.dust x)]
    · exact heq
    · intro i hi
      simpa [keep] using hi
  · intro i hi
    simp [head, incident, pair, maskHeads, keep, hi]
end Erdos1017.MultipartiteCountableDual
end
end
-- CountableRepeatWitnesses
section
noncomputable section
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
def dustThreshold (D : Coefficients) (i k : ℕ) : ℝ :=
  2 * (head D i - (k : ℝ) * incident D i) + (k : ℝ) * linear D -
    penalty D * k * ((k : ℝ) - 1) / 2 - 1
def dustContext (i k : ℕ) : RepeatContext i := ⟨i + 1, by omega, fun _ => false, rfl, k⟩
theorem dustThreshold_le_twoRepeatPenalty {D : Coefficients} (hD : D ∈ feasible) (i k : ℕ) :
    dustThreshold D i k ≤ twoRepeatPenalty D i := by
  have h := twoRepeatPenalty_test hD (dustContext i k)
  simp only [RepeatContext.row, RepeatContext.charge, dustContext, MultipartiteDust.charge,
    Selector.bit, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
    sub_zero, MultipartiteDust.head, MultipartiteDust.incident, MultipartiteDust.linear,
    MultipartiteDust.penalty, restrict] at h
  unfold dustThreshold head incident linear penalty
  simp only [head, incident] at h
  nlinarith
theorem RepeatContext.row_le_one_sub_head {D : Coefficients} (hD : D ∈ feasible)
    {i : ℕ} (S : RepeatContext i) (j : Fin S.size) (hj : S.selection j = true) :
    S.row D ≤ 1 - head D j.val := by
  have hij : i ≠ j.val := by
    intro hij
    have hfin : (⟨i, S.head_lt⟩ : Fin S.size) = j := Fin.ext hij
    have h := S.head_absent
    rw [hfin, hj] at h
    contradiction
  have hC := restrict_mem_feasible hD S.size
  have hsum : (∑ k, (DustCellRestriction.headDual (restrict S.size D)).beta ⟨i, S.head_lt⟩ k *
      Selector.bit (S.selection k)) ≤
        (DustCellRestriction.headDual (restrict S.size D)).beta ⟨i, S.head_lt⟩ j := by
    calc
      _ ≤ ∑ k, if k = j then
          (DustCellRestriction.headDual (restrict S.size D)).beta ⟨i, S.head_lt⟩ j else 0 := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k = j
        · subst k
          simp [Selector.bit, hj]
        · simp only [hk, ↓reduceIte]
          apply mul_nonpos_of_nonpos_of_nonneg (MultipartiteDust.head_pair_nonpos _ hC _ _)
          cases S.selection k <;> norm_num [Selector.bit]
      _ = _ := by simp
  have hk : (DustCellRestriction.headDual (restrict S.size D)).beta ⟨i, S.head_lt⟩ j =
      MultipartiteCountableMeasure.kernel D (.inl (some i)) (.inl (some j.val)) :=
    (MultipartiteCountableMeasure.kernel_embed D S.size
      (.inl (some ⟨i, S.head_lt⟩)) (.inl (some j))).symm
  have hdust : 0 ≤ (S.dustCount : ℝ) * incident D i :=
    mul_nonneg (Nat.cast_nonneg _) (hD.1.1 _)
  have htriangle := anchored_head_pair_test hD i j.val hij
  unfold RepeatContext.row
  change head D i + _ - (S.dustCount : ℝ) * incident D i ≤ _
  rw [hk] at hsum
  linarith
theorem RepeatContext.threshold_eq_dust_of_zero_selected {D : Coefficients} {p : ℕ → ℝ}
    (hzero : ∀ j, p j = 0 → head D j = 0 ∧ incident D j = 0 ∧
      ∀ k, pair D j k = 0 ∧ pair D k j = 0)
    {i : ℕ} (S : RepeatContext i)
    (hselected : ∀ j : Fin S.size, S.selection j = true → p j.val = 0) :
    2 * S.row D + S.charge D - 1 = dustThreshold D i S.dustCount := by
  have hh : (∑ j, MultipartiteDust.head (restrict S.size D) j * Selector.bit (S.selection j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    cases hX : S.selection j
    · simp [Selector.bit]
    · change head D j.val * Selector.bit true = 0
      rw [(hzero j.val (hselected j hX)).1]
      simp
  have hinc : (∑ j, MultipartiteDust.incident (restrict S.size D) j * Selector.bit (S.selection j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    cases hX : S.selection j
    · simp [Selector.bit]
    · change incident D j.val * Selector.bit true = 0
      rw [(hzero j.val (hselected j hX)).2.1]
      simp
  have hpair : (∑ j, ∑ k, MultipartiteDust.pair (restrict S.size D) j k *
      (if j < k then 1 else 0) * Selector.bit (S.selection j) * Selector.bit (S.selection k)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    cases hX : S.selection j
    · simp [Selector.bit]
    · change pair D j.val k.val * _ * _ * _ = 0
      rw [((hzero j.val (hselected j hX)).2.2 k.val).1]
      simp
  have hrow : (∑ j, (DustCellRestriction.headDual (restrict S.size D)).beta ⟨i, S.head_lt⟩ j *
      Selector.bit (S.selection j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    cases hX : S.selection j
    · simp [Selector.bit]
    · have hz := (hzero j.val (hselected j hX)).2.2 i
      have hk : (DustCellRestriction.headDual (restrict S.size D)).beta ⟨i, S.head_lt⟩ j = 0 := by
        dsimp only [DustCellRestriction.headDual]
        split_ifs
        · change -pair D i j.val = 0
          rw [hz.2]
          simp
        · change -pair D j.val i = 0
          rw [hz.1]
          simp
        · norm_num
      rw [hk]
      simp
  simp only [RepeatContext.row, RepeatContext.charge]
  rw [hrow]
  unfold MultipartiteDust.charge
  rw [hh, hpair, hinc]
  unfold dustThreshold
  change 2 * (head D i + 0 - (S.dustCount : ℝ) * incident D i) +
    (0 - 0 + (S.dustCount : ℝ) * (linear D - 0) -
      penalty D * S.dustCount * ((S.dustCount : ℝ) - 1) / 2) - 1 = _
  ring
theorem RepeatContext.threshold_caseSplit {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hzero : ∀ j, p j = 0 → head D j = 0 ∧ incident D j = 0 ∧
      ∀ k, pair D j k = 0 ∧ pair D k j = 0)
    (ℓ : ℝ) (hhead : ∀ j, 0 < p j → ℓ ≤ head D j) {i : ℕ} (S : RepeatContext i) :
    2 * S.row D + S.charge D - 1 ≤ 1 - ℓ ∨
      2 * S.row D + S.charge D - 1 = dustThreshold D i S.dustCount := by
  by_cases hex : ∃ j : Fin S.size, S.selection j = true ∧ 0 < p j.val
  · obtain ⟨j, hj, hpj⟩ := hex
    have hrow := S.row_le_one_sub_head hD j hj
    have hsingle := S.one_test hD
    have hheadj := hhead j.val hpj
    left
    linarith
  · right
    apply S.threshold_eq_dust_of_zero_selected hzero
    intro j hj
    have hnot : ¬ 0 < p j.val := fun hpos => hex ⟨j, hj, hpos⟩
    exact le_antisymm (le_of_not_gt hnot) (hp j.val)
theorem exists_dustThreshold_cutoff {D : Coefficients} (hD : D ∈ feasible)
    (hpen : 0 < penalty D) (i : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, N ≤ k → dustThreshold D i k ≤ 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / penalty D + 3)
  have hN3 : (3 : ℝ) < N := by
    have hdiv : 0 ≤ 4 / penalty D := by positivity
    linarith
  have hN0 : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
  refine ⟨N, hN0, ?_⟩
  intro k hk
  have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (3 : ℝ) < k := hN3.trans_le hkN
  have hdiv : 4 / penalty D < (k : ℝ) - 1 := by linarith
  have hpk := (div_lt_iff₀ hpen).mp hdiv
  have hprod := mul_le_mul_of_nonneg_right hpk.le (Nat.cast_nonneg k)
  have ht : head D i ≤ 1 := hD.1.2 _
  have hv : linear D ≤ 1 := hD.1.2 _
  have hci : 0 ≤ incident D i := hD.1.1 _
  have hlinear := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k)
  have hinc := mul_nonneg (Nat.cast_nonneg k) hci
  unfold dustThreshold
  nlinarith
theorem exists_dust_witness {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hzero : ∀ j, p j = 0 → head D j = 0 ∧ incident D j = 0 ∧
      ∀ k, pair D j k = 0 ∧ pair D k j = 0)
    (ℓ : ℝ) (hℓ : 1 / 2 < ℓ) (hhead : ∀ j, 0 < p j → ℓ ≤ head D j)
    (hpen : 0 < penalty D) (i : ℕ) (hti : head D i < 1) (hK : ℓ ≤ twoRepeatPenalty D i) :
    ∃ k : ℕ, twoRepeatPenalty D i = dustThreshold D i k ∧ ℓ ≤ dustThreshold D i k := by
  have hℓ1 : ℓ < 1 := hK.trans_lt ((twoRepeatPenalty_le_head hD i).trans_lt hti)
  obtain ⟨N, hN, hcut⟩ := exists_dustThreshold_cutoff hD hpen i
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range N) (dustThreshold D i)
    ⟨0, by simpa using hN⟩
  have hupper : twoRepeatPenalty D i ≤ max (dustThreshold D i k) (1 - ℓ) := by
    apply csSup_le ⟨0, Set.mem_insert 0 _⟩
    intro a ha
    rcases ha with rfl | ⟨S, rfl⟩
    · exact (show (0 : ℝ) ≤ 1 - ℓ by linarith).trans (le_max_right _ _)
    · change 2 * S.row D + S.charge D - 1 ≤ max (dustThreshold D i k) (1 - ℓ)
      rcases S.threshold_caseSplit hD p hp hzero ℓ hhead with hsmall | hdust
      · exact hsmall.trans (le_max_right _ _)
      · rw [hdust]
        by_cases hcount : S.dustCount < N
        · exact (hmax S.dustCount (Finset.mem_range.mpr hcount)).trans (le_max_left _ _)
        · exact (hcut S.dustCount (by omega)).trans
            ((show (0 : ℝ) ≤ 1 - ℓ by linarith).trans (le_max_right _ _))
  have hthreshold : ℓ ≤ dustThreshold D i k := by
    by_contra h
    have hmaxlt : max (dustThreshold D i k) (1 - ℓ) < ℓ :=
      max_lt (lt_of_not_ge h) (by linarith)
    exact (not_lt_of_ge (hK.trans hupper)) hmaxlt
  have hKupper : twoRepeatPenalty D i ≤ dustThreshold D i k := by
    rwa [max_eq_left (by linarith)] at hupper
  exact ⟨k, le_antisymm hKupper (dustThreshold_le_twoRepeatPenalty hD i k), hthreshold⟩
theorem twoRepeatPenalty_eq_zero_dust_threshold {D : Coefficients} (hD : D ∈ feasible)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hzero : ∀ j, p j = 0 → head D j = 0 ∧ incident D j = 0 ∧
      ∀ k, pair D j k = 0 ∧ pair D k j = 0)
    (ℓ : ℝ) (hℓ : 1 / 2 < ℓ) (hhead : ∀ j, 0 < p j → ℓ ≤ head D j)
    (hv : linear D = 0) (hc : ∀ j, incident D j = 0) (hpD : penalty D = 0)
    (i : ℕ) (hti : head D i < 1) (hK : ℓ ≤ twoRepeatPenalty D i) :
    twoRepeatPenalty D i = dustThreshold D i 0 := by
  have hℓ1 : ℓ < 1 := hK.trans_lt ((twoRepeatPenalty_le_head hD i).trans_lt hti)
  have hconstant (k : ℕ) : dustThreshold D i k = dustThreshold D i 0 := by
    simp [dustThreshold, hv, hc, hpD]
  have hupper : twoRepeatPenalty D i ≤ max (dustThreshold D i 0) (1 - ℓ) := by
    apply csSup_le ⟨0, Set.mem_insert 0 _⟩
    intro a ha
    rcases ha with rfl | ⟨S, rfl⟩
    · exact (show (0 : ℝ) ≤ 1 - ℓ by linarith).trans (le_max_right _ _)
    · change 2 * S.row D + S.charge D - 1 ≤ max (dustThreshold D i 0) (1 - ℓ)
      rcases S.threshold_caseSplit hD p hp hzero ℓ hhead with hsmall | hdust
      · exact hsmall.trans (le_max_right _ _)
      · rw [hdust, hconstant]
        exact le_max_left _ _
  have hthreshold : ℓ ≤ dustThreshold D i 0 := by
    by_contra h
    have hmaxlt : max (dustThreshold D i 0) (1 - ℓ) < ℓ :=
      max_lt (lt_of_not_ge h) (by linarith)
    exact (not_lt_of_ge (hK.trans hupper)) hmaxlt
  rw [max_eq_left (by linarith)] at hupper
  exact le_antisymm hupper (dustThreshold_le_twoRepeatPenalty hD i 0)
end Erdos1017.MultipartiteCountableDual
end
end
