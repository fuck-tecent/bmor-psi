import Conjectures.Erdos.P1017.Final01

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedEmptySatCornerLedger
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
private def privateRestRegion (S : SelectedHighLowStructure W m) (r p : S.I) : Set Ω :=
  (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) ∪
    S.reverseCompulsorySource {p})ᶜ
private theorem measurableSet_privateRestRegion
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] (r p : S.I) :
    MeasurableSet (privateRestRegion S r p) :=
  (((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).union
    (S.measurableSet_reverseCompulsorySource {p})).compl
private theorem integrable_bounded_parent_sum {n : ℕ}
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (f : Ω → ℝ)
    (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun v => ∑ i, f (v i)) ρ := by
  apply integrable_finsetSum
  intro i _
  exact Integrable.of_bound (hf.comp (measurable_pi_apply i)).aestronglyMeasurable B
    (Eventually.of_forall (fun v => hb (v i)))
private theorem integrable_bounded_parent_charge {n : ℕ}
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (K : Ω × Ω → ℝ)
    (hK : Measurable K) (B : ℝ) (hb : ∀ z, ‖K z‖ ≤ B) :
    Integrable (PhysicalPrimal.charge K) ρ := by
  unfold PhysicalPrimal.charge
  apply Integrable.div_const
  apply integrable_finsetSum
  intro ij _
  exact Integrable.of_bound
    (hK.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).aestronglyMeasurable B
    (Eventually.of_forall (fun v => hb (v ij.val.1, v ij.val.2)))
omit [MeasurableSpace Ω] in
private theorem indicator_norm_le (E : Set Ω) (f : Ω → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B) (x : Ω) : ‖E.indicator f x‖ ≤ B := by
  by_cases hx : x ∈ E
  · simpa only [indicator_of_mem hx] using hb x
  · simp only [indicator_of_notMem hx, norm_zero]
    exact hB
omit [IsProbabilityMeasure μ] in
private theorem physical_charge_integrable (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (PhysicalRepresentative.charge W m)) ν := by
  apply Integrable.of_bound (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
  exact Eventually.of_forall (fun z => by
    change ‖PhysicalRepresentative.charge W m z.1 z.2‖ ≤ 3
    simpa only [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m z.1 z.2)
private theorem measurable_privateStar (p : S.I) : Measurable (S.emptySatPrivateStar p) :=
  (PhysicalRepresentative.measurable_charge W m).stronglyMeasurable.integral_prod_left'.measurable
private theorem privateStar_norm_le (p : S.I) (x : Ω) : ‖S.emptySatPrivateStar p x‖ ≤ 3 := by
  let J := S.reverseCompulsorySource {p}
  have hY : Integrable (fun z => PhysicalRepresentative.charge W m z x) (μ.restrict J) := by
    apply Integrable.of_bound
      ((PhysicalRepresentative.measurable_charge W m).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable 3
    exact Eventually.of_forall (fun z => by
      change ‖PhysicalRepresentative.charge W m z x‖ ≤ 3
      simpa only [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m z x)
  calc
    _ ≤ ∫ z in J, ‖PhysicalRepresentative.charge W m z x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in J, (3 : ℝ) ∂μ := integral_mono_ae hY.norm (integrable_const 3)
      (Eventually.of_forall (fun z => by
        simpa only [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m z x))
    _ ≤ 3 := by
      simp only [setIntegral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (by norm_num) measureReal_le_one
private theorem root_row_norm_le (r : S.I) (x : Ω) : ‖S.rootChargeRow r x‖ ≤ 3 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(S.rootChargeRow_mem_Icc r x).1,
    (S.rootChargeRow_mem_Icc r x).2.trans (by norm_num)⟩
omit [MeasurableSpace Ω] in
private theorem charge_add (K L : Ω × Ω → ℝ) {n : ℕ} (v : Fin n → Ω) :
    PhysicalPrimal.charge (K + L) v =
      PhysicalPrimal.charge K v + PhysicalPrimal.charge L v := by
  simp only [PhysicalPrimal.charge, Pi.add_apply, Finset.sum_add_distrib]
  ring
omit [MeasurableSpace Ω] in
private theorem charge_congr_parent (K L : Ω × Ω → ℝ) {n : ℕ} (v : Fin n → Ω)
    (h : ∀ i j, i ≠ j → K (v i, v j) = L (v i, v j)) :
    PhysicalPrimal.charge K v = PhysicalPrimal.charge L v := by
  unfold PhysicalPrimal.charge
  congr 1
  exact Finset.sum_congr rfl (fun ij _ => h ij.val.1 ij.val.2 ij.property)
omit [MeasurableSpace Ω] in
private theorem charge_flip (K : Ω × Ω → ℝ) {n : ℕ} (v : Fin n → Ω) :
    PhysicalPrimal.charge (K ∘ Prod.swap) v = PhysicalPrimal.charge K v := by
  unfold PhysicalPrimal.charge
  congr 1
  let e : PhysicalPrimal.PairIndex n ≃ PhysicalPrimal.PairIndex n :=
    { toFun := fun ij => ⟨(ij.val.2, ij.val.1), ij.property.symm⟩
      invFun := fun ij => ⟨(ij.val.2, ij.val.1), ij.property.symm⟩
      left_inv := fun ij => by cases ij; rfl
      right_inv := fun ij => by cases ij; rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)
omit [MeasurableSpace Ω] in
private theorem one_root_charge (I : Set Ω) (Y : Ω × Ω → ℝ) (f : Ω → ℝ)
    {n : ℕ} (v : Fin n → Ω) (hroot : ∃! i, v i ∈ I)
    (hsym : ∀ x y, Y (x, y) = Y (y, x))
    (hrow : ∀ i j, i ≠ j → v i ∈ I → Y (v i, v j) = f (v j))
    (hzero : ∀ i, v i ∈ I → f (v i) = 0) :
    PhysicalPrimal.charge Y v =
      PhysicalPrimal.charge ((Iᶜ ×ˢ Iᶜ).indicator Y) v + ∑ i, f (v i) := by
  classical
  let K : Ω × Ω → ℝ := fun z => if z.1 ∈ I then f z.2 else 0
  have hpoint : ∀ i j, i ≠ j → Y (v i, v j) =
      (((Iᶜ ×ˢ Iᶜ).indicator Y + K) + K ∘ Prod.swap) (v i, v j) := by
    intro i j hij
    by_cases hi : v i ∈ I
    · have hj : v j ∉ I := by
        intro hj
        obtain ⟨k, _, hk⟩ := hroot
        exact hij ((hk i hi).trans (hk j hj).symm)
      simp [K, hi, hj, hrow i j hij hi]
    · by_cases hj : v j ∈ I
      · simp [K, hi, hj, hsym (v i) (v j), hrow j i hij.symm hj]
      · simp [K, hi, hj]
  have hcharge := charge_congr_parent Y _ v hpoint
  rw [charge_add, charge_add, charge_flip] at hcharge
  have hw := PhysicalPrimal.charge_weighted_root I f v
  have hc : PhysicalPrimal.tupleCount I v = 1 :=
    PhysicalPrimal.tupleCount_eq_one_of_unique I v hroot
  have hd : (∑ i, if v i ∈ I then f (v i) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : v i ∈ I <;> simp [hi, hzero i]
  rw [hc, Nat.cast_one, one_mul] at hw
  have hd' : (∑ i, @ite ℝ (v i ∈ I) (Classical.propDecidable _) (f (v i)) 0) = 0 := hd
  rw [hd', sub_zero] at hw
  change 2 * PhysicalPrimal.charge K v = _ at hw
  linarith only [hcharge, hw]
private def privateSourceKernel (S : SelectedHighLowStructure W m) (r p : S.I) :
    Ω × Ω → ℝ :=
  let J := S.reverseCompulsorySource {p}
  let Q := privateRestRegion S r p
  ((J ×ˢ J) ∪ (J ×ˢ Q) ∪ (Q ×ˢ J)).indicator
    (Function.uncurry (PhysicalRepresentative.charge W m))
private theorem measurable_privateSourceKernel
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] (r p : S.I) :
    Measurable (privateSourceKernel S r p) := by
  have hJ := S.measurableSet_reverseCompulsorySource {p}
  have hQ := measurableSet_privateRestRegion (S := S) r p
  exact (PhysicalRepresentative.measurable_charge W m).indicator
    (((hJ.prod hJ).union (hJ.prod hQ)).union (hQ.prod hJ))
private theorem privateSourceKernel_norm_le (r p : S.I) (z : Ω × Ω) :
    ‖privateSourceKernel S r p z‖ ≤ 3 :=
  indicator_norm_le _ _ _ (by norm_num)
    (fun z => by
      simpa only [Real.norm_eq_abs, Function.uncurry] using
        PhysicalRepresentative.charge_bound W m z.1 z.2) z
private theorem outside_charge_decomposition (r p : S.I) {n : ℕ} (v : Fin n → Ω)
    (hheads : ∀ i, S.ρ (v i) ≠ r.val ∧ S.ρ (v i) ≠ p.val) :
    PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m)) v =
      PhysicalPrimal.charge (privateSourceKernel S r p) v +
        S.emptySatPrivateContextCharge r p n v := by
  have hpoint : ∀ i j, i ≠ j → PhysicalRepresentative.charge W m (v i) (v j) =
      (privateSourceKernel S r p +
        ((privateRestRegion S r p) ×ˢ (privateRestRegion S r p)).indicator
          (Function.uncurry (PhysicalRepresentative.charge W m))) (v i, v j) := by
    intro i j _
    by_cases hi : v i ∈ S.reverseCompulsorySource {p} <;>
      by_cases hj : v j ∈ S.reverseCompulsorySource {p} <;>
      simp [privateSourceKernel, privateRestRegion, Set.indicator, hi, hj,
        (hheads i).1, (hheads i).2, (hheads j).1, (hheads j).2]
  have h := charge_congr_parent (Function.uncurry (PhysicalRepresentative.charge W m)) _ v hpoint
  simpa only [charge_add, emptySatPrivateContextCharge, privateRestRegion] using h
omit [MeasurableSpace Ω] in
private theorem outside_kernel_partition (I J Q : Set Ω) (Y : Ω × Ω → ℝ) (x y : Ω)
    (hxJ : x ∈ J → x ∉ I) (hyJ : y ∈ J → y ∉ I)
    (hxQ : x ∈ Q ↔ x ∉ I ∧ x ∉ J) (hyQ : y ∈ Q ↔ y ∉ I ∧ y ∉ J) :
    ((Iᶜ ×ˢ Iᶜ).indicator Y) (x, y) =
      (((J ×ˢ J) ∪ (J ×ˢ Q) ∪ (Q ×ˢ J)).indicator Y) (x, y) +
        ((Q ×ˢ Q).indicator Y) (x, y) := by
  by_cases hi : x ∈ I <;> by_cases hj : y ∈ I <;>
    by_cases hk : x ∈ J <;> by_cases hl : y ∈ J <;>
    simp_all [Set.indicator]
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
private theorem ae_head_rows (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ,
      (S.ρ x = r.val → S.rootChargeRow r x = 0 ∧ S.rootChargeRow p x = 1) ∧
      (S.ρ x = p.val → S.rootChargeRow r x = 1 ∧ S.rootChargeRow p x = 0) := by
  have hI := (S.hfibers r.val r.property).1
  have hP := (S.hfibers p.val p.property).1
  have hrp := (ae_restrict_iff' hP).mp
    (S.ae_rootChargeRow_on_constant_block r p hW hd hgap 1 hpair.2)
  have hpr := (ae_restrict_iff' hI).mp
    (S.ae_rootChargeRow_on_constant_block p r hW hd hgap 1 hpair.symm.2)
  filter_upwards [hrp, hpr, S.rootChargeRow_zero_off_neighborhood r hW hd hgap,
    S.rootChargeRow_zero_off_neighborhood p hW hd hgap] with x hrp hpr hr hp
  exact ⟨fun hx => ⟨hr (fun hy => hy.1 hx), hpr hx⟩,
    fun hx => ⟨hrp hx, hp (fun hy => hy.1 hx)⟩⟩
namespace UniversalPhysicalPrimal
variable {r : S.I} {c : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem integrable_context_functions (r p : S.I) (n : ℕ)
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] :
    Integrable (S.emptySatPrivateContextCharge r p n) ρ ∧
      Integrable (S.emptySatPrivateContextStar r p n) ρ ∧
        Integrable (S.emptySatPrivateRootStar r p n) ρ := by
  let Q := privateRestRegion S r p
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  have hQ : MeasurableSet Q := measurableSet_privateRestRegion r p
  have hcharge : Integrable (PhysicalPrimal.charge ((Q ×ˢ Q).indicator Y)) ρ :=
    integrable_bounded_parent_charge ρ _
      ((PhysicalRepresentative.measurable_charge W m).indicator (hQ.prod hQ)) 3
      (indicator_norm_le _ _ _ (by norm_num) (fun z => by
        simpa only [Real.norm_eq_abs, Y, Function.uncurry] using
          PhysicalRepresentative.charge_bound W m z.1 z.2))
  have hstar := integrable_bounded_parent_sum ρ (Q.indicator (S.emptySatPrivateStar p))
    ((measurable_privateStar p).indicator hQ) 3
    (indicator_norm_le _ _ _ (by norm_num) (privateStar_norm_le p))
  have hroot := integrable_bounded_parent_sum ρ (Q.indicator (S.rootChargeRow r))
    ((S.measurable_rootChargeRow r).indicator hQ) 3
    (indicator_norm_le _ _ _ (by norm_num) (root_row_norm_le r))
  exact ⟨hcharge, hstar, hroot⟩
private theorem integrated_selector (R : S.ReverseRecovery) (P : S.UniversalPhysicalPrimal r c)
    (p : S.I) (hr : R.plateau = {r}) (hpair : S.IsSaturatedAtomPair r p)
    {d : ℝ} (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0)
    (η : PhysicalPrimal.Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (hη : ∀ n, η n ≤ P.laws n) (hcap : ∀ n, P.orderCap < n → η n = 0) :
    S.emptySatPrivateSelectorCharge r p * PhysicalPrimal.cost η +
      S.originalAtomMass r * (∑ n ∈ Finset.range (P.orderCap + 1),
        ∫ v, S.emptySatPrivateContextStar r p n v ∂η n) ≤
      S.emptySatPrivateSelectorRefund r p * (∑ n ∈ Finset.range (P.orderCap + 1),
        ∫ v, 1 - S.emptySatPrivateContextCharge r p n v -
          S.emptySatPrivateRootStar r p n v ∂η n) := by
  have hcost : PhysicalPrimal.cost η =
      ∑ n ∈ Finset.range (P.orderCap + 1), (η n).real univ := by
    rw [PhysicalPrimal.cost, tsum_eq_sum (s := Finset.range (P.orderCap + 1))]
    intro n hn
    have hn' : P.orderCap < n := by simp only [Finset.mem_range] at hn; omega
    simp [hcap n hn']
  have hpoint (n : ℕ) :
      S.emptySatPrivateSelectorCharge r p * (η n).real univ + S.originalAtomMass r *
        (∫ v, S.emptySatPrivateContextStar r p n v ∂η n) ≤
      S.emptySatPrivateSelectorRefund r p * (∫ v,
        1 - S.emptySatPrivateContextCharge r p n v - S.emptySatPrivateRootStar r p n v ∂η n) := by
    obtain ⟨hcharge, hstar, hroot⟩ := integrable_context_functions r p n (η n)
    have hbracket := ((integrable_const (1 : ℝ)).sub hcharge).sub hroot
    have h := integral_mono_ae ((integrable_const (S.emptySatPrivateSelectorCharge r p)).add
      (hstar.const_mul (S.originalAtomMass r)))
      (hbracket.const_mul (S.emptySatPrivateSelectorRefund r p))
      (ae_mono (hη n) (R.ae_emptySat_context_selector_sum r p hr hpair P hW hd hgap hell hnull n))
    change (∫ v, S.emptySatPrivateSelectorCharge r p +
      S.originalAtomMass r * S.emptySatPrivateContextStar r p n v ∂η n) ≤
      ∫ v, S.emptySatPrivateSelectorRefund r p *
        (1 - S.emptySatPrivateContextCharge r p n v - S.emptySatPrivateRootStar r p n v) ∂η n at h
    rw [integral_add (integrable_const _) (hstar.const_mul _), integral_const,
      integral_const_mul, integral_const_mul, smul_eq_mul] at h
    nlinarith only [h]
  have h := Finset.sum_le_sum (s := Finset.range (P.orderCap + 1)) (fun n _ => hpoint n)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hcost] at h
  exact h
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem parent_integral_partition (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (F : ∀ n, (Fin n → Ω) → ℝ) (hF : ∀ n, Integrable (F n) (P.laws n)) :
    (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v, F n v ∂P.laws n) =
      (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v, F n v ∂P.emptySatRootPartnerLaws p n) +
      (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v, F n v ∂P.emptySatRootNoPartnerLaws p n) +
      (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v, F n v ∂P.emptySatPartnerLaws p n) +
      (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v, F n v ∂P.emptySatHoleLaws p n) +
      (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v, F n v ∂P.emptySatCommonLaws p n) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have hIP : Integrable (F n) (P.emptySatRootPartnerLaws p n) :=
    (hF n).mono_measure Measure.restrict_le_self
  have hI : Integrable (F n) (P.emptySatRootNoPartnerLaws p n) :=
    (hF n).mono_measure Measure.restrict_le_self
  have hP : Integrable (F n) (P.emptySatPartnerLaws p n) :=
    (hF n).mono_measure Measure.restrict_le_self
  have hH : Integrable (F n) (P.emptySatHoleLaws p n) :=
    (hF n).mono_measure Measure.restrict_le_self
  have hU : Integrable (F n) (P.emptySatCommonLaws p n) :=
    (hF n).mono_measure Measure.restrict_le_self
  have h := congrArg (fun ν : Measure (Fin n → Ω) => ∫ v, F n v ∂ν)
    (P.emptySat_laws_partition p n)
  rw [integral_add_measure (((hIP.add_measure hI).add_measure hP).add_measure hH) hU,
    integral_add_measure ((hIP.add_measure hI).add_measure hP) hH,
    integral_add_measure (hIP.add_measure hI) hP, integral_add_measure hIP hI] at h
  exact h.symm
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem source_kernel_zero {n : ℕ} (r p : S.I) (v : Fin n → Ω)
    (h : ∀ i, v i ∉ S.reverseCompulsorySource {p}) :
    PhysicalPrimal.charge (privateSourceKernel S r p) v = 0 := by
  simp [PhysicalPrimal.charge, privateSourceKernel, h]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem source_kernel_global_inventory (P : S.UniversalPhysicalPrimal r c)
    (p : S.I) :
    (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      PhysicalPrimal.charge (privateSourceKernel S r p) v ∂P.laws n) =
        S.emptySatPrivateCharge p + S.emptySatPrivateRestCharge r p := by
  let J := S.reverseCompulsorySource {p}
  let Q := privateRestRegion S r p
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  let E : Set (Ω × Ω) := {z | PhysicalRepresentative.adjacency W m z.1 z.2 = true}
  have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
  have hQ : MeasurableSet Q := measurableSet_privateRestRegion r p
  have hE : MeasurableSet E :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hK : Integrable (privateSourceKernel S r p) (μ.prod μ) :=
    Integrable.of_bound (measurable_privateSourceKernel r p).aestronglyMeasurable 3
      (Eventually.of_forall (privateSourceKernel_norm_le r p))
  rw [P.emptySat_sum_integral_charge _ hK]
  have hsupport : (∫ z, privateSourceKernel S r p z ∂PhysicalPrimal.graphDemand μ E) =
      ∫ z, privateSourceKernel S r p z ∂μ.prod μ := by
    rw [PhysicalPrimal.graphDemand, ← integral_indicator hE]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      by_cases he : PhysicalRepresentative.adjacency W m z.1 z.2 = true
      · simp [E, he]
      · have hz := PhysicalRepresentative.charge_zero_of_nonedge W m z.1 z.2
          (Bool.eq_false_iff.mpr he)
        simp [E, he, privateSourceKernel, Set.indicator, Function.uncurry, hz])
  rw [hsupport]
  have hdis : Disjoint J Q := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hy (Or.inr hx)
  have hfun : privateSourceKernel S r p =
      ((J ×ˢ J).indicator Y + (J ×ˢ Q).indicator Y) + (Q ×ˢ J).indicator Y := by
    funext z
    have hnotx : z.1 ∈ J → z.1 ∉ Q := fun h => disjoint_left.mp hdis h
    have hnoty : z.2 ∈ J → z.2 ∉ Q := fun h => disjoint_left.mp hdis h
    by_cases hx : z.1 ∈ J <;> by_cases hy : z.2 ∈ J <;>
      by_cases hxQ : z.1 ∈ Q <;> by_cases hyQ : z.2 ∈ Q <;>
      simp_all [privateSourceKernel, J, Q, Y, Set.indicator]
  have hY : Integrable Y (μ.prod μ) := physical_charge_integrable (μ.prod μ)
  have hJJ := hY.indicator (hJ.prod hJ)
  have hJQ := hY.indicator (hJ.prod hQ)
  have hQJ := hY.indicator (hQ.prod hJ)
  have hiJJ : (∫ z, (J ×ˢ J).indicator Y z ∂μ.prod μ) = 2 * S.emptySatPrivateCharge p := by
    rw [integral_indicator (hJ.prod hJ), ← Measure.prod_restrict]
    change (∫ z, Y z ∂(μ.restrict J).prod (μ.restrict J)) =
      2 * ((∫ z, Y z ∂(μ.restrict J).prod (μ.restrict J)) / 2)
    ring
  have hiJQ : (∫ z, (J ×ˢ Q).indicator Y z ∂μ.prod μ) = S.emptySatPrivateRestCharge r p := by
    rw [integral_indicator (hJ.prod hQ), ← Measure.prod_restrict,
      integral_prod_symm Y (physical_charge_integrable _)]
    rfl
  have hiQJ : (∫ z, (Q ×ˢ J).indicator Y z ∂μ.prod μ) = S.emptySatPrivateRestCharge r p := by
    rw [integral_indicator (hQ.prod hJ), ← Measure.prod_restrict]
    calc
      _ = ∫ z, Y z.swap ∂(μ.restrict Q).prod (μ.restrict J) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => PhysicalRepresentative.charge_symm W m z.1 z.2)
      _ = ∫ z, Y z ∂(μ.restrict J).prod (μ.restrict Q) := integral_prod_swap Y
      _ = _ := by rw [integral_prod_symm Y (physical_charge_integrable _)]; rfl
  rw [hfun]
  simp only [Pi.add_apply]
  have hadd := integral_add (hJJ.add hJQ) hQJ
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_add hJJ hJQ, hiJJ, hiJQ, hiQJ]
  ring
private theorem source_deletion_identity (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    P.emptySatPrivateDeletionSlack p =
      S.emptySatPrivateCharge p + S.emptySatPrivateRestCharge r p -
        ∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
          PhysicalPrimal.charge (privateSourceKernel S r p) v ∂P.emptySatRootNoPartnerLaws p n := by
  have hglobal := P.source_kernel_global_inventory p
  have hpart := P.parent_integral_partition p
    (fun _ => PhysicalPrimal.charge (privateSourceKernel S r p)) (fun n => by
      have := P.finite n
      exact integrable_bounded_parent_charge _ _ (measurable_privateSourceKernel r p) 3
        (privateSourceKernel_norm_le r p))
  have hIP : (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      PhysicalPrimal.charge (privateSourceKernel S r p) v ∂P.emptySatRootPartnerLaws p n) = 0 := by
    apply Finset.sum_eq_zero
    intro n _
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (P.emptySat_source_parent_facts p hpair hW hd hgap hell n),
      ae_restrict_mem (S.measurableSet_emptySatRootPartnerEvent r p n)] with v hs hv
    exact source_kernel_zero r p v (hs.2.2 hv.2)
  have hP : (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      PhysicalPrimal.charge (privateSourceKernel S r p) v ∂P.emptySatPartnerLaws p n) = 0 := by
    apply Finset.sum_eq_zero
    intro n _
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (P.emptySat_source_parent_facts p hpair hW hd hgap hell n),
      ae_restrict_mem (S.measurableSet_emptySatPartnerEvent r p n)] with v hs hv
    exact source_kernel_zero r p v (hs.2.2 hv.2)
  have hU : (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      PhysicalPrimal.charge (privateSourceKernel S r p) v ∂P.emptySatCommonLaws p n) = 0 := by
    apply Finset.sum_eq_zero
    intro n _
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (P.emptySat_source_parent_facts p hpair hW hd hgap hell n),
      ae_restrict_mem (S.measurableSet_emptySatCommonEvent r p n)] with v hs hv
    apply source_kernel_zero r p v
    intro i hi
    exact disjoint_left.mp (S.universalPartner_regions_disjoint r p) (hs.1 i hi) (hv i)
  have hH : (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      PhysicalPrimal.charge (privateSourceKernel S r p) v ∂P.emptySatHoleLaws p n) =
      P.emptySatPrivateDeletionSlack p := by
    apply Finset.sum_congr rfl
    intro n _
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (P.tight_physical n),
      ae_restrict_mem (S.measurableSet_emptySatHoleEvent r p n)] with v ht hv
    have h := outside_charge_decomposition r p v hv.1
    rw [ht] at h
    linarith only [h]
  rw [hIP, hP, hU, hH, hglobal] at hpart
  linarith only [hpart]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem rooted_weighted_stock (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (f : Ω → ℝ) (hf : Measurable f) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B)
    (hzero : ∀ᵐ x ∂μ, S.ρ x = r.val → f x = 0) :
    (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v, (∑ i, f (v i))
        ∂P.emptySatRootNoPartnerLaws p n) +
      (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v, (∑ i, f (v i))
        ∂P.emptySatRootPartnerLaws p n) = S.originalAtomMass r * ∫ x, f x ∂μ := by
  classical
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let I := {x | S.ρ x = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hK : Integrable (fun z : Ω × Ω => if z.1 ∈ I then f z.2 else 0)
      (PhysicalPrimal.occupation P.laws) := by
    rw [P.feasible.2.2.2]
    apply Integrable.of_bound
      (Measurable.ite (hI.preimage measurable_fst) (hf.comp measurable_snd)
        measurable_const).aestronglyMeasurable B
    exact Eventually.of_forall (fun z => by
      split_ifs
      · exact hb z.2
      · simpa only [norm_zero] using hB)
  have hw := PhysicalPrimal.integral_rootLeaves_eq_sum_of_cap P.orderCap P.laws
    (fun n hn => P.capped n (Or.inr hn)) I hI f hf (by
      convert hK using 1
      funext z
      split_ifs <;> rfl)
  have hfull : (∫ x, f x ∂μ.restrict Iᶜ) = ∫ x, f x ∂μ := by
    rw [← integral_indicator hI.compl]
    apply integral_congr_ae
    filter_upwards [hzero] with x hx
    by_cases hi : x ∈ I
    · simpa [hi] using (hx hi).symm
    · simp [hi]
  have hleft : (∫ x, f x ∂PhysicalPrimal.rootLeaves P.laws I) =
      S.originalAtomMass r * ∫ x, f x ∂μ := by
    rw [P.leaves, integral_smul_measure]
    change μ.real I * (∫ x, f x ∂μ.restrict Iᶜ) = _
    rw [hfull]
    rfl
  rw [hleft] at hw
  rw [← Finset.sum_add_distrib, hw]
  apply Finset.sum_congr rfl
  intro n _
  have hint := integrable_bounded_parent_sum (P.laws n) f hf B hb
  rw [emptySatRootNoPartnerLaws, emptySatRootPartnerLaws,
    ← integral_indicator (S.measurableSet_emptySatRootNoPartnerEvent r p n),
    ← integral_indicator (S.measurableSet_emptySatRootPartnerEvent r p n),
    ← integral_add (hint.indicator (S.measurableSet_emptySatRootNoPartnerEvent r p n))
      (hint.indicator (S.measurableSet_emptySatRootPartnerEvent r p n))]
  apply integral_congr_ae
  filter_upwards [P.unique_root n, P.ae_original_vertices _ hzero n] with v huni hz
  have hd : (∑ i, @ite ℝ (v i ∈ I) (Classical.propDecidable _) (f (v i)) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : v i ∈ I
    · simp only [hi, ite_true]
      exact hz i hi
    · simp [hi]
  rw [hd, sub_zero]
  by_cases hr : ∃ i, S.ρ (v i) = r.val
  · have hc : PhysicalPrimal.tupleCount I v = 1 :=
      PhysicalPrimal.tupleCount_eq_one_of_unique I v (by
        obtain ⟨i, hi⟩ := hr
        exact ⟨i, hi, fun j hj => huni j i hj hi⟩)
    by_cases hp : ∃ i, S.ρ (v i) = p.val <;>
      simp [hc, emptySatRootNoPartnerEvent, emptySatRootPartnerEvent, hr, hp]
  · have hc : PhysicalPrimal.tupleCount I v = 0 := by
      simp only [PhysicalPrimal.tupleCount]
      apply Finset.sum_eq_zero
      intro i _
      have hi : v i ∉ I := fun hi => hr ⟨i, hi⟩
      simp [hi]
    simp [hc, emptySatRootNoPartnerEvent, emptySatRootPartnerEvent, hr]
private theorem ae_rootNoPartner_decomposition (P : S.UniversalPhysicalPrimal r c)
    (p : S.I) (hpair : S.IsSaturatedAtomPair r p) {d : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1) (n : ℕ) :
    ∀ᵐ v ∂P.emptySatRootNoPartnerLaws p n,
      1 - S.emptySatPrivateContextCharge r p n v - S.emptySatPrivateRootStar r p n v =
        PhysicalPrimal.charge (privateSourceKernel S r p) v +
          ∑ i, (S.reverseCompulsorySource {p}).indicator (S.rootChargeRow r) (v i) := by
  classical
  let I := {x | S.ρ x = r.val}
  let J := S.reverseCompulsorySource {p}
  let Q := privateRestRegion S r p
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  filter_upwards [ae_restrict_of_ae (P.emptySat_source_parent_facts p hpair hW hd hgap hell n),
    ae_restrict_of_ae (P.ae_original_vertices _ (ae_head_rows r p hpair hW hd hgap) n),
    ae_restrict_of_ae (P.ae_original_pairs _ (S.ae_root_charge r hW hd hgap) n),
    ae_restrict_of_ae (P.unique_root n), ae_restrict_of_ae (P.tight_physical n),
    ae_restrict_mem (S.measurableSet_emptySatRootNoPartnerEvent r p n)]
    with v hsource hheads hrow huni ht hv
  have hroot : ∃! i, v i ∈ I := by
    obtain ⟨i, hi⟩ := hv.1
    exact ⟨i, hi, fun j hj => huni j i hj hi⟩
  have hcharge := one_root_charge I Y (S.rootChargeRow r) v hroot
    (PhysicalRepresentative.charge_symm W m) hrow (fun i hi => ((hheads i).1 hi).1)
  have hQ (i : Fin n) : v i ∈ Q ↔ v i ∉ I ∧ v i ∉ J := by
    change (¬((S.ρ (v i) = r.val ∨ S.ρ (v i) = p.val) ∨ v i ∈ J)) ↔ _
    have hp := hv.2 i
    change _ ↔ S.ρ (v i) ≠ r.val ∧ v i ∉ J
    tauto
  have houtside : PhysicalPrimal.charge ((Iᶜ ×ˢ Iᶜ).indicator Y) v =
      PhysicalPrimal.charge (privateSourceKernel S r p) v +
        S.emptySatPrivateContextCharge r p n v := by
    have hpoint : ∀ i j, i ≠ j → ((Iᶜ ×ˢ Iᶜ).indicator Y) (v i, v j) =
        (privateSourceKernel S r p + (Q ×ˢ Q).indicator Y) (v i, v j) := by
      intro i j _
      exact outside_kernel_partition I J Q Y (v i) (v j)
        (fun h => (hsource.2.1 i h).1) (fun h => (hsource.2.1 j h).1) (hQ i) (hQ j)
    exact (charge_congr_parent _ _ v hpoint).trans (charge_add _ _ v)
  have hsum : (∑ i, S.rootChargeRow r (v i)) = S.emptySatPrivateRootStar r p n v +
      ∑ i, J.indicator (S.rootChargeRow r) (v i) := by
    change _ = (∑ i, Q.indicator (S.rootChargeRow r) (v i)) + _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : v i ∈ I
    · have hn : v i ∉ J := fun hj => (hsource.2.1 i hj).1 hi
      simp [Set.indicator, hQ i, hi, hn, ((hheads i).1 hi).1]
    · by_cases hj : v i ∈ J <;> simp [Set.indicator, hQ i, hi, hj]
  rw [houtside, hsum, ht] at hcharge
  linarith only [hcharge]
private theorem ae_rootPartner_decomposition (P : S.UniversalPhysicalPrimal r c)
    (p : S.I) (hpair : S.IsSaturatedAtomPair r p) {d : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1) (n : ℕ) :
    ∀ᵐ v ∂P.emptySatRootPartnerLaws p n,
      1 - S.emptySatPrivateContextCharge r p n v - S.emptySatPrivateRootStar r p n v =
        ∑ i, S.rootChargeRow p (v i) := by
  classical
  let I := {x | S.ρ x = r.val}
  let B := {x | S.ρ x = p.val}
  let Q := privateRestRegion S r p
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  let L := (Iᶜ ×ˢ Iᶜ).indicator Y
  let g := Iᶜ.indicator (S.rootChargeRow p)
  filter_upwards [ae_restrict_of_ae (P.emptySat_source_parent_facts p hpair hW hd hgap hell n),
    ae_restrict_of_ae (P.ae_original_vertices _ (ae_head_rows r p hpair hW hd hgap) n),
    ae_restrict_of_ae (P.ae_original_pairs _ (S.ae_root_charge r hW hd hgap) n),
    ae_restrict_of_ae (P.ae_original_pairs _ (S.ae_root_charge p hW hd hgap) n),
    ae_restrict_of_ae (P.unique_root n),
    ae_restrict_of_ae (P.partner_unique_root p hW hd hgap n),
    ae_restrict_of_ae (P.tight_physical n),
    ae_restrict_mem (S.measurableSet_emptySatRootPartnerEvent r p n)]
    with v hsource hheads hrowI hrowP huniI huniP ht hv
  have hrootI : ∃! i, v i ∈ I := by
    obtain ⟨i, hi⟩ := hv.1
    exact ⟨i, hi, fun j hj => huniI j i hj hi⟩
  have hrootP : ∃! i, v i ∈ B := by
    obtain ⟨i, hi⟩ := hv.2
    exact ⟨i, hi, fun j hj => huniP j i hj hi⟩
  have hnone := hsource.2.2 hv.2
  have hPi (i : Fin n) (hi : v i ∈ B) : v i ∉ I := by
    intro hj
    exact hpair.1 (Subtype.ext (hj.symm.trans hi))
  have hsymL (x y : Ω) : L (x, y) = L (y, x) := by
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;>
      simp [L, hx, hy, Y, PhysicalRepresentative.charge_symm W m x y]
  have hrowL (i j : Fin n) (hij : i ≠ j) (hi : v i ∈ B) : L (v i, v j) = g (v j) := by
    by_cases hj : v j ∈ I <;>
      simp [L, g, Y, Function.uncurry, hj, hPi i hi, hrowP i j hij hi]
  have hzeroL (i : Fin n) (hi : v i ∈ B) : g (v i) = 0 := by
    simp [g, hPi i hi, ((hheads i).2 hi).2]
  have hchargeI := one_root_charge I Y (S.rootChargeRow r) v hrootI
    (PhysicalRepresentative.charge_symm W m) hrowI (fun i hi => ((hheads i).1 hi).1)
  have hchargeP := one_root_charge B L g v hrootP hsymL hrowL hzeroL
  have hctx : PhysicalPrimal.charge ((Bᶜ ×ˢ Bᶜ).indicator L) v =
      S.emptySatPrivateContextCharge r p n v := by
    apply charge_congr_parent
    intro i j _
    by_cases hi : v i ∈ I <;> by_cases hj : v j ∈ I <;>
      by_cases hk : v i ∈ B <;> by_cases hl : v j ∈ B <;>
      simp [L, I, B, Y, Function.uncurry,
        Set.indicator, hi, hj, hk, hl, hnone i, hnone j]
  have hsumI : (∑ i, S.rootChargeRow r (v i)) = S.emptySatPrivateRootStar r p n v + 1 := by
    have hpoint (i : Fin n) : S.rootChargeRow r (v i) =
        Q.indicator (S.rootChargeRow r) (v i) + if v i ∈ B then 1 else 0 := by
      by_cases hi : v i ∈ I <;> by_cases hp : v i ∈ B
      · exact (hPi i hp hi).elim
      · simp [privateRestRegion, Q, I, B, Set.indicator, hi, hp, hnone i,
          ((hheads i).1 hi).1]
      · simp [privateRestRegion, Q, I, B, Set.indicator, hi, hp, hnone i,
          ((hheads i).2 hp).1]
      · simp [privateRestRegion, Q, I, B, Set.indicator, hi, hp, hnone i]
    simp_rw [hpoint, Finset.sum_add_distrib]
    have hc := PhysicalPrimal.tupleCount_eq_one_of_unique B v hrootP
    have he : (∑ i, if v i ∈ B then (1 : ℝ) else 0) = 1 := by
      simpa only [PhysicalPrimal.tupleCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero] using congrArg (fun n : ℕ => (n : ℝ)) hc
    rw [he]
    rfl
  have hsumP : (∑ i, g (v i)) = (∑ i, S.rootChargeRow p (v i)) - 1 := by
    have hpoint (i : Fin n) : g (v i) = S.rootChargeRow p (v i) -
        if v i ∈ I then 1 else 0 := by
      by_cases hi : v i ∈ I
      · simp [g, hi, ((hheads i).1 hi).2]
      · simp [g, hi]
    simp_rw [hpoint, Finset.sum_sub_distrib]
    have hc := PhysicalPrimal.tupleCount_eq_one_of_unique I v hrootI
    have he : (∑ i, if v i ∈ I then (1 : ℝ) else 0) = 1 := by
      simpa only [PhysicalPrimal.tupleCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero] using congrArg (fun n : ℕ => (n : ℝ)) hc
    rw [he]
  rw [hctx, hsumP] at hchargeP
  rw [hchargeP, hsumI, ht] at hchargeI
  linarith only [hchargeI]
private theorem partner_weighted_stock (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    {d : ℝ} (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v, (∑ i, S.rootChargeRow p (v i))
        ∂P.emptySatRootPartnerLaws p n) +
      (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v, (∑ i, S.rootChargeRow p (v i))
        ∂P.emptySatPartnerLaws p n) = S.originalAtomMass p * ∫ x, S.rootChargeRow p x ∂μ := by
  classical
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let B := {x | S.ρ x = p.val}
  let q := S.rootChargeRow p
  have hB : MeasurableSet B := (S.hfibers p.val p.property).1
  have hq : Measurable q := S.measurable_rootChargeRow p
  have hzero : ∀ᵐ x ∂μ, x ∈ B → q x = 0 := by
    filter_upwards [S.rootChargeRow_zero_off_neighborhood p hW hd hgap] with x hx hp
    exact hx (fun hn => hn.1 hp)
  have hK : Integrable (fun z : Ω × Ω => if z.1 ∈ B then q z.2 else 0)
      (PhysicalPrimal.occupation P.laws) := by
    rw [P.feasible.2.2.2]
    apply Integrable.of_bound
      (Measurable.ite (hB.preimage measurable_fst) (hq.comp measurable_snd)
        measurable_const).aestronglyMeasurable 3
    exact Eventually.of_forall (fun z => by
      split_ifs
      · exact root_row_norm_le p z.2
      · simp)
  have hw := PhysicalPrimal.integral_rootLeaves_eq_sum_of_cap P.orderCap P.laws
    (fun n hn => P.capped n (Or.inr hn)) B hB q hq (by
      convert hK using 1
      funext z
      split_ifs <;> rfl)
  have hfull : (∫ x, q x ∂μ.restrict (S.rootNeighborhood p)) = ∫ x, q x ∂μ := by
    rw [← integral_indicator (S.measurableSet_rootNeighborhood p)]
    apply integral_congr_ae
    filter_upwards [S.rootChargeRow_zero_off_neighborhood p hW hd hgap] with x hx
    by_cases hi : x ∈ S.rootNeighborhood p <;> simp [hi, q, hx]
  have hleft : (∫ x, q x ∂PhysicalPrimal.rootLeaves P.laws B) =
      S.originalAtomMass p * ∫ x, q x ∂μ := by
    rw [P.partner_rootLeaves p hW hd hgap, integral_smul_measure, hfull]
    rfl
  rw [hleft] at hw
  change _ = S.originalAtomMass p * ∫ x, q x ∂μ
  rw [← Finset.sum_add_distrib, hw]
  apply Finset.sum_congr rfl
  intro n _
  have hint := integrable_bounded_parent_sum (P.laws n) q hq 3 (root_row_norm_le p)
  rw [emptySatRootPartnerLaws, emptySatPartnerLaws,
    ← integral_indicator (S.measurableSet_emptySatRootPartnerEvent r p n),
    ← integral_indicator (S.measurableSet_emptySatPartnerEvent r p n),
    ← integral_add (hint.indicator (S.measurableSet_emptySatRootPartnerEvent r p n))
      (hint.indicator (S.measurableSet_emptySatPartnerEvent r p n))]
  apply integral_congr_ae
  filter_upwards [P.partner_unique_root p hW hd hgap n, P.ae_original_vertices _ hzero n]
    with v huni hz
  have hd : (∑ i, @ite ℝ (v i ∈ B) (Classical.propDecidable _) (q (v i)) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : v i ∈ B <;> simp [hi, hz i]
  rw [hd, sub_zero]
  by_cases hp : ∃ i, S.ρ (v i) = p.val
  · have hc : PhysicalPrimal.tupleCount B v = 1 :=
      PhysicalPrimal.tupleCount_eq_one_of_unique B v (by
        obtain ⟨i, hi⟩ := hp
        exact ⟨i, hi, fun j hj => huni j i hj hi⟩)
    by_cases hr : ∃ i, S.ρ (v i) = r.val <;>
      simp [hc, emptySatRootPartnerEvent, emptySatPartnerEvent, hr, hp]
  · have hc : PhysicalPrimal.tupleCount B v = 0 := by
      simp only [PhysicalPrimal.tupleCount]
      apply Finset.sum_eq_zero
      intro i _
      have hi : v i ∉ B := fun hi => hp ⟨i, hi⟩
      simp [hi]
    simp [hc, emptySatRootPartnerEvent, emptySatPartnerEvent, hp]
private theorem partner_load_lower (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    P.emptySatPartnerCost p - P.emptySatPartnerSigmaLoad p ≤
      ∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
        (∑ i, S.rootChargeRow p (v i)) ∂P.emptySatPartnerLaws p n := by
  let U := S.universalPartnerCommonRegion r p
  let σ := U.indicator (fun x => -(S.rootChargeRow r x + S.rootChargeRow p x))
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hσ : Measurable σ :=
    ((S.measurable_rootChargeRow r).add (S.measurable_rootChargeRow p)).neg.indicator hU
  have hbound (x : Ω) : ‖σ x‖ ≤ 6 := by
    apply indicator_norm_le _ _ _ (by norm_num) _ x
    intro y
    rw [norm_neg]
    exact (norm_add_le _ _).trans (by linarith only [root_row_norm_le r y, root_row_norm_le p y])
  have hcost : P.emptySatPartnerCost p =
      ∑ n ∈ Finset.range (P.orderCap + 1), (P.emptySatPartnerLaws p n).real univ := by
    rw [emptySatPartnerCost, PhysicalPrimal.cost, tsum_eq_sum (s := Finset.range (P.orderCap + 1))]
    intro n hn
    have hn' : P.orderCap < n := by simp only [Finset.mem_range] at hn; omega
    simp [emptySatPartnerLaws, P.capped n (Or.inr hn')]
  have hpoint (n : ℕ) : (P.emptySatPartnerLaws p n).real univ -
      (∫ v, S.emptySatSigmaLoad r p n v ∂P.emptySatPartnerLaws p n) ≤
      ∫ v, (∑ i, S.rootChargeRow p (v i)) ∂P.emptySatPartnerLaws p n := by
    have hSigma : Integrable (S.emptySatSigmaLoad r p n) (P.emptySatPartnerLaws p n) :=
      integrable_bounded_parent_sum _ σ hσ 6 hbound
    have hq := integrable_bounded_parent_sum (P.emptySatPartnerLaws p n)
      (S.rootChargeRow p) (S.measurable_rootChargeRow p) 3 (root_row_norm_le p)
    have h := integral_mono_ae ((integrable_const (1 : ℝ)).sub hSigma) hq
      ((P.ae_emptySat_partner_charge_load p hpair hW hd hgap hN n).mono (fun _ hv => hv.2))
    change (∫ v, 1 - S.emptySatSigmaLoad r p n v ∂P.emptySatPartnerLaws p n) ≤ _ at h
    rwa [integral_sub (integrable_const _) hSigma, integral_const, smul_eq_mul, mul_one] at h
  have h := Finset.sum_le_sum (s := Finset.range (P.orderCap + 1)) (fun n _ => hpoint n)
  rw [Finset.sum_sub_distrib, ← hcost] at h
  exact h
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem rooted_context_stock (P : S.UniversalPhysicalPrimal r c) (p : S.I) :
    (∑ n ∈ Finset.range (P.orderCap + 1),
      ∫ v, S.emptySatPrivateContextStar r p n v ∂P.emptySatRootNoPartnerLaws p n) +
      (∑ n ∈ Finset.range (P.orderCap + 1),
        ∫ v, S.emptySatPrivateContextStar r p n v ∂P.emptySatRootPartnerLaws p n) =
      S.originalAtomMass r * S.emptySatPrivateRestCharge r p := by
  let Q := privateRestRegion S r p
  have hQ : MeasurableSet Q := measurableSet_privateRestRegion r p
  have h := P.rooted_weighted_stock p (Q.indicator (S.emptySatPrivateStar p))
    ((measurable_privateStar p).indicator hQ) 3 (by norm_num)
    (indicator_norm_le _ _ _ (by norm_num) (privateStar_norm_le p))
    (Eventually.of_forall (fun x hx => by simp [Q, privateRestRegion, hx]))
  rw [integral_indicator hQ] at h
  exact h
private theorem rooted_source_stock (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      (∑ i, (S.reverseCompulsorySource {p}).indicator (S.rootChargeRow r) (v i))
        ∂P.emptySatRootNoPartnerLaws p n) =
      S.emptySatPrivateSelectorCharge r p - S.emptySatPrivateCharge p := by
  let J := S.reverseCompulsorySource {p}
  have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
  have hzero : ∀ᵐ x ∂μ, S.ρ x = r.val → J.indicator (S.rootChargeRow r) x = 0 := by
    filter_upwards [ae_head_rows r p hpair hW hd hgap] with x hx hr
    by_cases hj : x ∈ J <;> simp [hj, (hx.1 hr).1]
  have h := P.rooted_weighted_stock p (J.indicator (S.rootChargeRow r))
    ((S.measurable_rootChargeRow r).indicator hJ) 3 (by norm_num)
    (indicator_norm_le _ _ _ (by norm_num) (root_row_norm_le r)) hzero
  have hIP : (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      (∑ i, J.indicator (S.rootChargeRow r) (v i)) ∂P.emptySatRootPartnerLaws p n) = 0 := by
    apply Finset.sum_eq_zero
    intro n _
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (P.emptySat_source_parent_facts p hpair hW hd hgap hell n),
      ae_restrict_mem (S.measurableSet_emptySatRootPartnerEvent r p n)] with v hs hv
    apply Finset.sum_eq_zero
    intro i _
    exact indicator_of_notMem (hs.2.2 hv.2 i) _
  rw [hIP, add_zero, integral_indicator hJ] at h
  change _ = S.emptySatPrivateCharge p +
    S.originalAtomMass r * (∫ x in J, S.rootChargeRow r x ∂μ) - S.emptySatPrivateCharge p
  linarith only [h]
end UniversalPhysicalPrimal
namespace ReverseRecovery
omit [MeasurableSpace Ω] [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem whole_context_cancellation
    {A b K C0 CJ RJ gap DJ T JC IPJ IPq cP SigmaP ZP : ℝ}
    (hK : 0 ≤ K)
    (hroot : (K + gap) * C0 + A * JC ≤ K * (C0 - CJ + T))
    (hrest : JC = A * RJ - IPJ) (hdeletion : DJ = CJ + RJ - T)
    (hpartner : A * b * C0 + A * IPJ ≤ K * IPq)
    (hstock : IPq ≤ b * ZP - cP + SigmaP) :
    gap * C0 + K * (DJ + cP - SigmaP) ≤
      K * b * ZP - A * b * C0 - (A ^ 2 - K) * RJ := by
  have hpaid := mul_le_mul_of_nonneg_left hstock hK
  rw [hrest] at hroot
  rw [hdeletion]
  nlinarith only [hroot, hpartner, hpaid]
private theorem selector_refund_nonneg (R : S.ReverseRecovery) (r p : S.I)
    (hr : R.plateau = {r}) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    0 ≤ S.emptySatPrivateSelectorRefund r p := by
  let J := S.reverseCompulsorySource {p}
  let j := μ.real J
  let A := S.originalAtomMass r
  let G := PhysicalCliqueRepresentative.edgeIndicator
    (Function.uncurry (PhysicalRepresentative.adjacency W m))
  have hj : 0 ≤ j := measureReal_nonneg
  have hjA : j ≤ A := by
    have h := (R.saturated_empty_source_private_mass r p hpair hr hW hd hgap hell hnull).2
    have hb : 0 ≤ S.originalAtomMass p := measureReal_nonneg
    linarith only [h, hb]
  have hG : Integrable G ((μ.restrict J).prod (μ.restrict J)) := by
    apply Integrable.of_bound
      (PhysicalCliqueRepresentative.measurable_edgeIndicator
        (PhysicalRepresentative.measurable_adjacency W m)).aestronglyMeasurable 1
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (PhysicalCliqueRepresentative.edgeIndicator_bounds _ z).1]
      exact (PhysicalCliqueRepresentative.edgeIndicator_bounds _ z).2)
  have he := integral_mono_ae hG (integrable_const (1 : ℝ))
    (Eventually.of_forall (fun z => (PhysicalCliqueRepresentative.edgeIndicator_bounds _ z).2))
  have hmass : ((μ.restrict J).prod (μ.restrict J)).real univ = j ^ 2 := by
    rw [← univ_prod_univ, measureReal_prod_prod]
    simp [j, pow_two]
  rw [integral_const, smul_eq_mul, mul_one, hmass] at he
  change 0 ≤ A * j - (∫ z, G z ∂(μ.restrict J).prod (μ.restrict J)) / 2
  nlinarith only [he, mul_nonneg hj (sub_nonneg.mpr hjA), sq_nonneg j]
theorem empty_sat_corner_context_ledger (R : S.ReverseRecovery) (r p : S.I)
    (hr : R.plateau = {r}) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (P : S.UniversalPhysicalPrimal r c) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let K := S.emptySatPrivateSelectorRefund r p
    let C0 := S.emptySatPrivateSelectorCharge r p
    let RJ := S.emptySatPrivateRestCharge r p
    let gap := P.emptySatRootNoPartnerCost p - K
    let DJ := P.emptySatPrivateDeletionSlack p
    let ZP := ∫ x, S.rootChargeRow p x ∂μ
    0 ≤ gap ∧ 0 ≤ DJ ∧
      gap * C0 + K * (DJ + P.emptySatPartnerCost p - P.emptySatPartnerSigmaLoad p) ≤
        K * b * ZP - A * b * C0 - (A ^ 2 - K) * RJ := by
  dsimp only
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let K := S.emptySatPrivateSelectorRefund r p
  let C0 := S.emptySatPrivateSelectorCharge r p
  let CJ := S.emptySatPrivateCharge p
  let RJ := S.emptySatPrivateRestCharge r p
  let gap := P.emptySatRootNoPartnerCost p - K
  let DJ := P.emptySatPrivateDeletionSlack p
  let ZP := ∫ x, S.rootChargeRow p x ∂μ
  let T := ∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
    PhysicalPrimal.charge (privateSourceKernel S r p) v ∂P.emptySatRootNoPartnerLaws p n
  let JC := ∑ n ∈ Finset.range (P.orderCap + 1),
    ∫ v, S.emptySatPrivateContextStar r p n v ∂P.emptySatRootNoPartnerLaws p n
  let IPJ := ∑ n ∈ Finset.range (P.orderCap + 1),
    ∫ v, S.emptySatPrivateContextStar r p n v ∂P.emptySatRootPartnerLaws p n
  let IPq := ∑ n ∈ Finset.range (P.orderCap + 1),
    ∫ v, (∑ i, S.rootChargeRow p (v i)) ∂P.emptySatRootPartnerLaws p n
  have hgap0 : 0 ≤ gap := by
    exact sub_nonneg.mpr (P.emptySatRootNoPartnerCost_ge p hpair hW hd hgap hell)
  have hDJ : 0 ≤ DJ := P.emptySatPrivateDeletionSlack_nonneg p hW hd hgap
  refine ⟨hgap0, hDJ, ?_⟩
  have hK : 0 ≤ K := R.selector_refund_nonneg r p hr hpair hW hd hgap hell hnull
  have hsource := P.rooted_source_stock p hpair hW hd hgap hell
  have hbracketI : (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      1 - S.emptySatPrivateContextCharge r p n v - S.emptySatPrivateRootStar r p n v
        ∂P.emptySatRootNoPartnerLaws p n) = T + (C0 - CJ) := by
    have he (n : ℕ) : (∫ v, 1 - S.emptySatPrivateContextCharge r p n v -
        S.emptySatPrivateRootStar r p n v ∂P.emptySatRootNoPartnerLaws p n) =
        (∫ v, PhysicalPrimal.charge (privateSourceKernel S r p) v
          ∂P.emptySatRootNoPartnerLaws p n) +
        ∫ v, (∑ i, (S.reverseCompulsorySource {p}).indicator (S.rootChargeRow r) (v i))
          ∂P.emptySatRootNoPartnerLaws p n := by
      rw [integral_congr_ae (P.ae_rootNoPartner_decomposition p hpair hW hd hgap hell n)]
      apply integral_add
      · exact integrable_bounded_parent_charge _ _ (measurable_privateSourceKernel r p) 3
          (privateSourceKernel_norm_le r p)
      · exact integrable_bounded_parent_sum _ _
          ((S.measurable_rootChargeRow r).indicator (S.measurableSet_reverseCompulsorySource {p})) 3
          (indicator_norm_le _ _ _ (by norm_num) (root_row_norm_le r))
    simp_rw [he]
    rw [Finset.sum_add_distrib, hsource]
  have hselectorI := UniversalPhysicalPrimal.integrated_selector R P p hr hpair hW hd hgap
    hell hnull (P.emptySatRootNoPartnerLaws p) (fun _ => Measure.restrict_le_self)
    (fun n hn => P.emptySatRootNoPartnerLaws_capped p n (Or.inr hn))
  rw [hbracketI] at hselectorI
  change C0 * P.emptySatRootNoPartnerCost p + A * JC ≤ K * (T + (C0 - CJ)) at hselectorI
  have hroot : (K + gap) * C0 + A * JC ≤ K * (C0 - CJ + T) := by
    dsimp only [gap]
    nlinarith only [hselectorI]
  have hbracketP : (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      1 - S.emptySatPrivateContextCharge r p n v - S.emptySatPrivateRootStar r p n v
        ∂P.emptySatRootPartnerLaws p n) = IPq := by
    apply Finset.sum_congr rfl
    intro n _
    exact integral_congr_ae (P.ae_rootPartner_decomposition p hpair hW hd hgap hell n)
  have hselectorP := UniversalPhysicalPrimal.integrated_selector R P p hr hpair hW hd hgap
    hell hnull (P.emptySatRootPartnerLaws p) (fun _ => Measure.restrict_le_self)
    (fun n hn => P.emptySatRootPartnerLaws_capped p n (Or.inr hn))
  rw [hbracketP] at hselectorP
  change C0 * P.emptySatRootPartnerCost p + A * IPJ ≤ K * IPq at hselectorP
  rw [P.emptySatRootPartnerCost_eq p hpair.1.symm hW hd hgap] at hselectorP
  have hpartner : A * b * C0 + A * IPJ ≤ K * IPq := by nlinarith only [hselectorP]
  have hrest := P.rooted_context_stock p
  change JC + IPJ = A * RJ at hrest
  have hdeletion := P.source_deletion_identity p hpair hW hd hgap hell
  change DJ = CJ + RJ - T at hdeletion
  have hstock := P.partner_weighted_stock p hW hd hgap
  change IPq + _ = b * ZP at hstock
  have hload := P.partner_load_lower p hpair hW hd hgap
    (R.empty_source_head_neutral r hr hW hd hgap hnull)
  have hstock' : IPq ≤ b * ZP - P.emptySatPartnerCost p + P.emptySatPartnerSigmaLoad p := by
    linarith only [hstock, hload]
  exact whole_context_cancellation hK hroot (by linarith only [hrest]) hdeletion hpartner hstock'
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedEmptySatCornerContextPrice
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
private theorem partner_charge_row_integral (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    (∫ x, S.rootChargeRow p x ∂μ) =
      2 * (c - m * d) + m * (1 - S.originalAtomMass p -
        μ.real (S.universalPartnerHoleRegion r p)) := by
  let Np := S.rootNeighborhood p
  have hNp : MeasurableSet Np := S.measurableSet_rootNeighborhood p
  have hp : Integrable (p.val : Ω → ℝ) μ := (Lp.memLp p.val).integrable (by norm_num)
  have hind : Integrable (Np.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hNp
  have heq : (S.rootChargeRow p) =ᵐ[μ]
      fun x => p.val x + m * Np.indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [S.ae_universalRootDeficit_eq_shifted_row p hW hd hgap,
      S.ae_rootNeighborhood_iff p] with x hx hn
    change 1 - S.rootChargeRow p x = _ at hx
    have hi : (if 0 < p.val x then (1 : ℝ) else 0) = Np.indicator (fun _ => 1) x := by
      by_cases hN : x ∈ Np
      · have hpos : 0 < p.val x := hn.mp hN
        simp only [hpos, ite_true, indicator_of_mem hN]
      · have hnpos : ¬0 < p.val x := fun h => hN (hn.mpr h)
        simp only [hnpos, ite_false, indicator_of_notMem hN]
    rw [hi] at hx
    linarith only [hx]
  rw [integral_congr_ae heq, integral_add hp (hind.const_mul m),
    integral_const_mul, integral_indicator hNp, setIntegral_const, smul_eq_mul, mul_one,
    S.row_integral_of_stationary p hW, S.universal_partner_neighborhood_mass r p hpair hW hd hgap]
private theorem private_charge_shifted_identity (p : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    S.emptySatPrivateCharge p =
      (∫ z, shiftedKernel W m z.1 z.2
        ∂(μ.restrict (S.reverseCompulsorySource {p})).prod
          (μ.restrict (S.reverseCompulsorySource {p}))) / 2 +
        m * S.emptySatPrivateEdgeMass p := by
  let nu := μ.restrict (S.reverseCompulsorySource {p})
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  let G := PhysicalCliqueRepresentative.edgeIndicator
    (Function.uncurry (PhysicalRepresentative.adjacency W m))
  let M := Function.uncurry (shiftedKernel W m)
  have hY : Integrable Y (nu.prod nu) := Integrable.of_bound
    (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
    (Eventually.of_forall (fun z => by
      change ‖PhysicalRepresentative.charge W m z.1 z.2‖ ≤ 3
      simpa only [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m z.1 z.2))
  have hG : Integrable G (nu.prod nu) := by
    apply Integrable.of_bound
      (PhysicalCliqueRepresentative.measurable_edgeIndicator
        (PhysicalRepresentative.measurable_adjacency W m)).aestronglyMeasurable 1
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (PhysicalCliqueRepresentative.edgeIndicator_bounds _ _).1]
      exact (PhysicalCliqueRepresentative.edgeIndicator_bounds _ _).2)
  have hae : (fun z => Y z - m * G z) =ᵐ[nu.prod nu] M := by
    have hdom : nu.prod nu ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [ae_mono hdom (PhysicalRepresentative.charge_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support),
      ae_mono hdom (PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support)] with z hy hg
    have hm := shiftedMoment_eq W m z
    change shiftedKernel W m z.1 z.2 = chargeKernel W z.1 z.2 -
      m * adjacencyKernel W z.1 z.2 at hm
    change adjacencyKernel W z.1 z.2 = G z at hg
    rw [← hy, hg] at hm
    exact hm.symm
  have hint := integral_congr_ae hae
  rw [integral_sub hY (hG.const_mul m), integral_const_mul] at hint
  change (∫ z, Y z ∂nu.prod nu) / 2 = (∫ z, M z ∂nu.prod nu) / 2 +
    m * ((∫ z, G z ∂nu.prod nu) / 2)
  linarith only [hint]
private theorem cost_of_joint_context_quota
    {c A b K C0 gap DJ cP cH cU WP sigmaP t eta Uload Rctx : ℝ}
    (hK : 0 < K) (hC0 : 0 < C0) (heta : 0 < eta)
    (hC0K : C0 ≤ K) (ht : 0 ≤ t) (hDJ : 0 ≤ DJ)
    (hcP : 0 ≤ cP) (hcU : 0 ≤ cU) (hWP : 0 ≤ WP)
    (hprice : 2 * K * t ≤ 3 * C0)
    (hcount : c ≤ A * b + K + gap + cP + cH + cU)
    (hcontext : gap * C0 + K * (DJ + cP - sigmaP) ≤ Rctx)
    (hsigma : eta * sigmaP ≤ t * (WP - cP))
    (hquota : 3 * WP + 2 * eta * cH + 12 * eta * cU ≤ Uload) :
    c ≤ A * b + K + Rctx / C0 + Uload / (2 * eta) := by
  have hscale : 0 < 2 * eta * C0 := by positivity
  have hcount' := mul_le_mul_of_nonneg_left hcount hscale.le
  have hcontext' := mul_le_mul_of_nonneg_left hcontext (show 0 ≤ 2 * eta by positivity)
  have hsigma' := mul_le_mul_of_nonneg_left hsigma (show 0 ≤ 2 * K by positivity)
  have hquota' := mul_le_mul_of_nonneg_left hquota hC0.le
  have hcoeff : 0 ≤ K * (eta + t) - eta * C0 := by
    nlinarith only [mul_nonneg hK.le ht, mul_nonneg heta.le (sub_nonneg.mpr hC0K)]
  have hp := mul_nonneg hcoeff hcP
  have hq := mul_nonneg (sub_nonneg.mpr hprice) hWP
  have hr := mul_nonneg (show 0 ≤ eta * C0 by positivity) hcU
  have hs := mul_nonneg (show 0 ≤ eta * K by positivity) hDJ
  have hbound : 2 * eta * C0 * (c - A * b - K) ≤ 2 * eta * Rctx + C0 * Uload := by
    nlinarith only [hcount', hcontext', hsigma', hquota', hp, hq, hr, hs]
  have hid : (Rctx / C0 + Uload / (2 * eta)) * (2 * eta * C0) =
      2 * eta * Rctx + C0 * Uload := by
    field_simp
  apply (mul_le_mul_iff_right₀ hscale).mp
  nlinarith only [hbound, hid]
private theorem private_source_region_integral (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    let I := {x | S.ρ x = r.val}
    let Pset := {x | S.ρ x = p.val}
    let J := S.reverseCompulsorySource {p}
    let Q := ((I ∪ Pset) ∪ J)ᶜ
    (∫ x, f x ∂μ) = (∫ x in I, f x ∂μ) + (∫ x in Pset, f x ∂μ) +
      (∫ x in J, f x ∂μ) + ∫ x in Q, f x ∂μ := by
  dsimp only
  let I := {x | S.ρ x = r.val}
  let Pset := {x | S.ρ x = p.val}
  let J := S.reverseCompulsorySource {p}
  let Q := ((I ∪ Pset) ∪ J)ᶜ
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet Pset := (S.hfibers p.val p.property).1
  have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
  have hQ : MeasurableSet Q := ((hI.union hP).union hJ).compl
  have hpart : f =ᵐ[μ] fun x => I.indicator f x + Pset.indicator f x +
      J.indicator f x + Q.indicator f x := by
    filter_upwards [S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell]
      with x hx
    by_cases hxI : x ∈ I
    · have hxP : x ∉ Pset := fun hp => hpair.1 (Subtype.ext (hxI.symm.trans hp))
      have hxJ : x ∉ J := fun hj => hx hj (Or.inl (Or.inl hxI))
      have hxQ : x ∉ Q := fun hq => hq (Or.inl (Or.inl hxI))
      simp only [indicator_of_mem hxI, indicator_of_notMem hxP,
        indicator_of_notMem hxJ, indicator_of_notMem hxQ, add_zero]
    · by_cases hxP : x ∈ Pset
      · have hxJ : x ∉ J := fun hj => hx hj (Or.inl (Or.inr hxP))
        have hxQ : x ∉ Q := fun hq => hq (Or.inl (Or.inr hxP))
        simp only [indicator_of_notMem hxI, indicator_of_mem hxP,
          indicator_of_notMem hxJ, indicator_of_notMem hxQ, zero_add, add_zero]
      · by_cases hxJ : x ∈ J
        · have hxQ : x ∉ Q := fun hq => hq (Or.inr hxJ)
          simp only [indicator_of_notMem hxI, indicator_of_notMem hxP,
            indicator_of_mem hxJ, indicator_of_notMem hxQ, zero_add, add_zero]
        · have hxQ : x ∈ Q := by
            rintro ((hi | hp) | hj)
            · exact hxI hi
            · exact hxP hp
            · exact hxJ hj
          simp only [indicator_of_notMem hxI, indicator_of_notMem hxP,
            indicator_of_notMem hxJ, indicator_of_mem hxQ, zero_add]
  have hsum1 := integral_add (((hf.indicator hI).add (hf.indicator hP)).add
    (hf.indicator hJ)) (hf.indicator hQ)
  have hsum2 := integral_add ((hf.indicator hI).add (hf.indicator hP)) (hf.indicator hJ)
  have hsum3 := integral_add (hf.indicator hI) (hf.indicator hP)
  simp only [Pi.add_apply] at hsum1 hsum2 hsum3
  rw [integral_congr_ae hpart, hsum1, hsum2, hsum3,
    integral_indicator hI, integral_indicator hP, integral_indicator hJ, integral_indicator hQ]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integrable_source_star (J : Set Ω) (K : Ω × Ω → ℝ) (hK : Measurable K)
    (B : ℝ) (hB : ∀ z, ‖K z‖ ≤ B) :
    Integrable (fun x => ∫ z in J, K (z, x) ∂μ) μ := by
  apply Integrable.of_bound
    hK.stronglyMeasurable.integral_prod_left'.measurable.aestronglyMeasurable
    (B * μ.real J)
  apply Eventually.of_forall
  intro x
  have hi := norm_integral_le_of_norm_le_const (μ := μ.restrict J)
    (Eventually.of_forall (fun z => hB (z, x)))
  simpa only [measureReal_restrict_apply_univ] using hi
private theorem private_source_rest_mass (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    μ.real (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) ∪
      S.reverseCompulsorySource {p})ᶜ =
        1 - S.originalAtomMass r - S.originalAtomMass p -
          μ.real (S.reverseCompulsorySource {p}) := by
  have hm := private_source_region_integral r p hpair hW hd hgap hell
    (fun _ => (1 : ℝ)) (integrable_const 1)
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ,
    measureReal_restrict_apply_univ] at hm
  change _ = 1 - μ.real {x | S.ρ x = r.val} - μ.real {x | S.ρ x = p.val} - _
  linarith only [hm]
omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem context_sigma_payment_price {A j K C0 ell delta eta : ℝ}
    (hAj : 0 ≤ A * j) (hKcap : K ≤ A * j) (hC0 : ell * A * j / 2 < C0)
    (hell : 0 < ell) (hdelta : 1 / 5 < delta) (hsum : ell + delta = 1)
    (heta : delta < eta) :
    2 * K * max (ell - eta) 0 ≤ 3 * C0 := by
  have ht : 0 ≤ max (ell - eta) 0 := le_max_right _ _
  have hrate : 2 * max (ell - eta) 0 ≤ 3 * ell / 2 := by
    by_cases ha : 0 ≤ ell - eta
    · rw [max_eq_left ha]
      linarith only [heta, hdelta, hsum]
    · rw [max_eq_right (le_of_not_ge ha)]
      linarith only [hell]
  have hfirst := mul_le_mul_of_nonneg_right hKcap ht
  have hsecond := mul_le_mul_of_nonneg_right hrate hAj
  nlinarith only [hC0, hfirst, hsecond]
private theorem ae_source_join_context (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ S.reverseCompulsorySource {p} →
      q.2 ∉ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) ∪
        S.reverseCompulsorySource {p} →
      PhysicalRepresentative.adjacency W m q.1 q.2 = true := by
  filter_upwards [S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell
      |> Measure.quasiMeasurePreserving_fst.ae,
    ReverseRecovery.ae_private_source_sameAtom p hW,
    S.ae_universalPartnerHole_missing_iff_sameAtom r p hpair hW hd hgap hell,
    S.ae_partner_compulsorySource_joined_common r p hpair hW hd hgap hell,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support]
    with q hsource hwhole hmissing hcommon hphys hx hq
  by_contra hn
  have hf : PhysicalRepresentative.adjacency W m q.1 q.2 = false :=
    Bool.eq_false_iff.mpr hn
  have hzero : adjacencyKernel W q.1 q.2 = 0 := by
    change adjacencyKernel W q.1 q.2 = _ at hphys
    rw [hphys, hf]
    norm_num
  by_cases hyH : q.2 ∈ S.universalPartnerHoleRegion r p
  · have hs := (hmissing (hsource hx) hyH).mp hzero
    exact hq (Or.inr ((hwhole hs).mp hx))
  · have hyU : q.2 ∈ S.universalPartnerCommonRegion r p := by
      intro hy
      rcases hy with (hr | hp) | hH
      · exact hq (Or.inl (Or.inl hr))
      · exact hq (Or.inl (Or.inr hp))
      · exact hyH hH
    have hone := hcommon hx hyU
    linarith only [hone, hzero]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem constant_source_block (J C : Set Ω) (K : Ω × Ω → ℝ) (k : ℝ)
    (heq : K =ᵐ[(μ.restrict J).prod (μ.restrict C)] fun _ => k) :
    (∫ z, K z ∂(μ.restrict J).prod (μ.restrict C)) = k * μ.real J * μ.real C := by
  rw [integral_congr_ae heq, integral_const, smul_eq_mul, ← univ_prod_univ,
    measureReal_prod_prod, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
  ring
private theorem source_star_root_integral (r p : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    (∫ x in {x | S.ρ x = r.val}, S.emptySatPrivateStar p x ∂μ) =
      S.originalAtomMass r * ∫ x in S.reverseCompulsorySource {p}, S.rootChargeRow r x ∂μ := by
  let I := {x | S.ρ x = r.val}
  let J := S.reverseCompulsorySource {p}
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  have hY : Integrable Y ((μ.restrict J).prod (μ.restrict I)) := Integrable.of_bound
    (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
    (Eventually.of_forall (fun z => by
      change ‖PhysicalRepresentative.charge W m z.1 z.2‖ ≤ 3
      simpa only [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m z.1 z.2))
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hrow : Y =ᵐ[(μ.restrict J).prod (μ.restrict I)]
      fun z => S.rootChargeRow r z.1 := by
    filter_upwards [ae_mono
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        (hswap.ae (S.ae_root_charge r hW hd hgap)),
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (S.hfibers r.val r.property).1)] with z hz hx
    have he := hz hx
    rw [PhysicalRepresentative.charge_symm] at he
    exact he
  calc
    _ = ∫ z, Y z ∂(μ.restrict J).prod (μ.restrict I) :=
      (integral_prod_symm Y hY).symm
    _ = ∫ z, S.rootChargeRow r z.1 ∂(μ.restrict J).prod (μ.restrict I) :=
      integral_congr_ae hrow
    _ = _ := by
      have hm := integral_prod_mul (μ := μ.restrict J) (ν := μ.restrict I)
        (S.rootChargeRow r) (fun _ => (1 : ℝ))
      simp only [mul_one, integral_const, smul_eq_mul,
        measureReal_restrict_apply_univ] at hm
      exact hm.trans (mul_comm _ _)
private theorem source_star_partner_integral_zero (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    (∫ x in {x | S.ρ x = p.val}, S.emptySatPrivateStar p x ∂μ) = 0 := by
  have hzero : ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {p}),
      S.rootChargeRow p x = 0 := by
    filter_upwards [ae_restrict_of_ae
        (S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell),
      ae_restrict_of_ae (S.rootChargeRow_zero_off_neighborhood p hW hd hgap),
      ae_restrict_mem (S.measurableSet_reverseCompulsorySource {p})] with x hx hz hxJ
    exact hz (fun hn => hx hxJ (Or.inr hn))
  rw [source_star_root_integral p p hW hd hgap, integral_eq_zero_of_ae hzero, mul_zero]
private theorem source_graph_blocks (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    let I := {x | S.ρ x = r.val}
    let Pset := {x | S.ρ x = p.val}
    let J := S.reverseCompulsorySource {p}
    let Q := ((I ∪ Pset) ∪ J)ᶜ
    let G := PhysicalCliqueRepresentative.edgeIndicator
      (Function.uncurry (PhysicalRepresentative.adjacency W m))
    (∫ z, G z ∂(μ.restrict J).prod (μ.restrict I)) = μ.real J * S.originalAtomMass r ∧
      (∫ z, G z ∂(μ.restrict J).prod (μ.restrict Pset)) = 0 ∧
      (∫ z, G z ∂(μ.restrict J).prod (μ.restrict Q)) = μ.real J * μ.real Q := by
  dsimp only
  let I := {x | S.ρ x = r.val}
  let Pset := {x | S.ρ x = p.val}
  let J := S.reverseCompulsorySource {p}
  let Q := ((I ∪ Pset) ∪ J)ᶜ
  let G := PhysicalCliqueRepresentative.edgeIndicator
    (Function.uncurry (PhysicalRepresentative.adjacency W m))
  have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet Pset := (S.hfibers p.val p.property).1
  have hQ : MeasurableSet Q := ((hI.union hP).union hJ).compl
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hsource := S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell
  have hroot : G =ᵐ[(μ.restrict J).prod (μ.restrict I)] fun _ => 1 := by
    filter_upwards [ae_mono
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        (hswap.ae (S.neutral_atom_physical_adjacency r hW hd hgap hN)),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hsource),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hJ),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hI)] with z hz hs hx hy
    have hxr : S.ρ z.1 ≠ r.val := fun hh => hs hx (Or.inl (Or.inl hh))
    have ha := (hz hy).mpr hxr
    rw [PhysicalRepresentative.adjacency_symm] at ha
    exact ite_eq_left ha
  have hpartner : G =ᵐ[(μ.restrict J).prod (μ.restrict Pset)] fun _ => 0 := by
    filter_upwards [ae_mono
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        (hswap.ae (S.ae_root_adjacency p hW hd hgap)),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hsource),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hJ),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP)] with z hz hs hx hy
    have hn : z.1 ∉ S.rootNeighborhood p := fun hh => hs hx (Or.inr hh)
    have ha : ¬PhysicalRepresentative.adjacency W m z.1 z.2 = true := by
      intro hh
      rw [PhysicalRepresentative.adjacency_symm] at hh
      exact hn ((hz hy).mp hh)
    exact ite_eq_right ha
  have hrest : G =ᵐ[(μ.restrict J).prod (μ.restrict Q)] fun _ => 1 := by
    filter_upwards [ae_mono
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        (ae_source_join_context r p hpair hW hd hgap hell),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hJ),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hQ)] with z hz hx hy
    exact ite_eq_left (hz hx hy)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [I, J, G, originalAtomMass, one_mul] using
      constant_source_block J I G 1 hroot
  · simpa only [zero_mul] using constant_source_block J Pset G 0 hpartner
  · simpa only [one_mul] using constant_source_block J Q G 1 hrest
private theorem private_source_rest_charge_identity (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    S.emptySatPrivateRestCharge r p =
      μ.real (S.reverseCompulsorySource {p}) *
        (2 * (c - m * d) + m - m * (S.originalAtomMass p +
          μ.real (S.reverseCompulsorySource {p})) - S.originalAtomMass r) +
        S.originalAtomMass r *
          (∫ x in S.reverseCompulsorySource {p}, S.universalRootDeficit r x ∂μ) -
        ∫ z, shiftedKernel W m z.1 z.2
          ∂(μ.restrict (S.reverseCompulsorySource {p})).prod
            (μ.restrict (S.reverseCompulsorySource {p})) := by
  let I := {x | S.ρ x = r.val}
  let Pset := {x | S.ρ x = p.val}
  let J := S.reverseCompulsorySource {p}
  let Q := ((I ∪ Pset) ∪ J)ᶜ
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  let G := PhysicalCliqueRepresentative.edgeIndicator
    (Function.uncurry (PhysicalRepresentative.adjacency W m))
  let starG := fun x => ∫ z in J, G (z, x) ∂μ
  have hYm : Measurable Y := PhysicalRepresentative.measurable_charge W m
  have hGm : Measurable G := PhysicalCliqueRepresentative.measurable_edgeIndicator
    (PhysicalRepresentative.measurable_adjacency W m)
  have hYbound : ∀ z, ‖Y z‖ ≤ 3 := fun z => by
    change ‖PhysicalRepresentative.charge W m z.1 z.2‖ ≤ 3
    simpa only [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m z.1 z.2
  have hGbound : ∀ z, ‖G z‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (PhysicalCliqueRepresentative.edgeIndicator_bounds _ _).1]
    exact (PhysicalCliqueRepresentative.edgeIndicator_bounds _ _).2
  have hYi (rho : Measure (Ω × Ω)) [IsFiniteMeasure rho] : Integrable Y rho :=
    Integrable.of_bound hYm.aestronglyMeasurable 3 (Eventually.of_forall hYbound)
  have hGi (rho : Measure (Ω × Ω)) [IsFiniteMeasure rho] : Integrable G rho :=
    Integrable.of_bound hGm.aestronglyMeasurable 1 (Eventually.of_forall hGbound)
  have hYs : Integrable (S.emptySatPrivateStar p) μ :=
    integrable_source_star J Y hYm 3 hYbound
  have hGs : Integrable starG μ := integrable_source_star J G hGm 1 hGbound
  have hYfull : (∫ x, S.emptySatPrivateStar p x ∂μ) =
      ∫ z, Y z ∂(μ.restrict J).prod μ := (integral_prod_symm Y (hYi _)).symm
  have hYblock (C : Set Ω) : (∫ x in C, S.emptySatPrivateStar p x ∂μ) =
      ∫ z, Y z ∂(μ.restrict J).prod (μ.restrict C) :=
    (integral_prod_symm Y (hYi _)).symm
  have hGfull : (∫ x, starG x ∂μ) =
      ∫ z, G z ∂(μ.restrict J).prod μ := (integral_prod_symm G (hGi _)).symm
  have hGblock (C : Set Ω) : (∫ x in C, starG x ∂μ) =
      ∫ z, G z ∂(μ.restrict J).prod (μ.restrict C) :=
    (integral_prod_symm G (hGi _)).symm
  have hYpart := private_source_region_integral r p hpair hW hd hgap hell
    (S.emptySatPrivateStar p) hYs
  have hGpart := private_source_region_integral r p hpair hW hd hgap hell starG hGs
  have hCJ : (∫ z, Y z ∂(μ.restrict J).prod (μ.restrict J)) =
      2 * S.emptySatPrivateCharge p := by
    dsimp only [emptySatPrivateCharge, J, Y, Function.uncurry]
    ring
  have he : (∫ z, G z ∂(μ.restrict J).prod (μ.restrict J)) =
      2 * S.emptySatPrivateEdgeMass p := by
    dsimp only [emptySatPrivateEdgeMass, J, G]
    ring
  obtain ⟨hGI, hGP, hGQ⟩ := source_graph_blocks r p hpair hW hd hgap hell hN
  dsimp only at hYpart hGpart hGI hGP hGQ
  rw [hYfull, source_star_root_integral r p hW hd hgap,
    source_star_partner_integral_zero r p hpair hW hd hgap hell, hYblock J, hCJ] at hYpart
  rw [hGfull, hGblock I, hGblock Pset, hGblock J, hGblock Q, hGI, hGP, he, hGQ] at hGpart
  have hQmass := private_source_rest_mass r p hpair hW hd hgap hell
  have hrow := S.physical_restricted_row_mean hW hd hgap J
  change (∫ z, Y z ∂(μ.restrict J).prod μ) = μ.real J * (2 * (c - m * d)) +
    m * (∫ z, G z ∂(μ.restrict J).prod μ) at hrow
  have hbeta : Integrable (S.rootChargeRow r) (μ.restrict J) := by
    apply Integrable.of_bound (S.measurable_rootChargeRow r).aestronglyMeasurable 3
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(S.rootChargeRow_mem_Icc r x).1,
        (S.rootChargeRow_mem_Icc r x).2.trans (by norm_num)⟩)
  have hbetaeq : (∫ x in J, S.rootChargeRow r x ∂μ) =
      μ.real J - ∫ x in J, S.universalRootDeficit r x ∂μ := by
    have hi := integral_sub (integrable_const (μ := μ.restrict J) (1 : ℝ)) hbeta
    change (∫ x in J, S.universalRootDeficit r x ∂μ) = _ at hi
    rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at hi
    linarith only [hi]
  have hshifted := private_charge_shifted_identity p hW hd hgap
  rw [hYpart, hGpart, hbetaeq, hshifted] at hrow
  change μ.real Q = _ at hQmass
  change S.emptySatPrivateRestCharge r p = _
  change S.originalAtomMass r *
      (μ.real J - ∫ x in J, S.universalRootDeficit r x ∂μ) + 0 +
      2 * ((∫ z, shiftedKernel W m z.1 z.2 ∂(μ.restrict J).prod (μ.restrict J)) / 2 +
        m * S.emptySatPrivateEdgeMass p) + S.emptySatPrivateRestCharge r p =
    μ.real J * (2 * (c - m * d)) + m *
      (μ.real J * S.originalAtomMass r + 0 + 2 * S.emptySatPrivateEdgeMass p +
        μ.real J * μ.real Q) at hrow
  rw [hQmass] at hrow
  nlinarith only [hrow]
private theorem private_selector_charge_identity (r p : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    S.emptySatPrivateSelectorCharge r p =
      (∫ z, shiftedKernel W m z.1 z.2
        ∂(μ.restrict (S.reverseCompulsorySource {p})).prod
          (μ.restrict (S.reverseCompulsorySource {p}))) / 2 +
        m * S.emptySatPrivateEdgeMass p + S.originalAtomMass r *
          (μ.real (S.reverseCompulsorySource {p}) -
            ∫ x in S.reverseCompulsorySource {p}, S.universalRootDeficit r x ∂μ) := by
  let J := S.reverseCompulsorySource {p}
  have hbeta : Integrable (S.rootChargeRow r) (μ.restrict J) := by
    apply Integrable.of_bound (S.measurable_rootChargeRow r).aestronglyMeasurable 3
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(S.rootChargeRow_mem_Icc r x).1,
        (S.rootChargeRow_mem_Icc r x).2.trans (by norm_num)⟩)
  have hbetaeq : (∫ x in J, S.rootChargeRow r x ∂μ) =
      μ.real J - ∫ x in J, S.universalRootDeficit r x ∂μ := by
    have hi := integral_sub (integrable_const (μ := μ.restrict J) (1 : ℝ)) hbeta
    change (∫ x in J, S.universalRootDeficit r x ∂μ) = _ at hi
    rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at hi
    linarith only [hi]
  unfold emptySatPrivateSelectorCharge
  rw [private_charge_shifted_identity p hW hd hgap, hbetaeq]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
namespace ReverseRecovery
theorem empty_sat_corner_context_price (R : S.ReverseRecovery) (r p : S.I)
    (hr : R.plateau = {r}) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (P : S.UniversalPhysicalPrimal r c) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (nu : Measure Ω) [IsProbabilityMeasure nu] (V : Model Ω nu),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) (hstrip : 21 / 100 < 1 + m) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let H := S.universalPartnerHoleRegion r p
    let U := S.universalPartnerCommonRegion r p
    let J := S.reverseCompulsorySource {p}
    let j := μ.real J
    let e := S.emptySatPrivateEdgeMass p
    let F := ∫ z, shiftedKernel W m z.1 z.2 ∂(μ.restrict J).prod (μ.restrict J)
    let dJ := ∫ x in J, S.universalRootDeficit r x ∂μ
    let gamma := 2 * (c - m * d) + m
    let eta := 3 * gamma / A - (1 + m)
    let D := (1 - m - 4 * (c - m * d)) / (1 + m)
    let L := μ.real H + μ.real U - D
    let E := D - A
    let K := A * j - e
    let C0 := F / 2 + m * e + A * (j - dJ)
    let RJ := j * (gamma - m * (b + j) - A) + A * dJ - F
    let ZP := gamma - m * (b + μ.real H)
    let Bc := 1 - 3 * A + b
    let Nmax := (2 * (c - m * d) - (1 - m) * A) / 2
    let Uload := S.emptySatNegativeDegreeLoad r p
    0 < L → E < L →
      (∀ᵐ x ∂μ.restrict H, S.universalPartnerHoleMissingMass r p x < L) →
      0 < K ∧ 0 < C0 ∧ 0 ≤ Bc ∧ Uload ≤ Bc * Nmax ∧
        c ≤ A * b + K +
          (K * b * ZP - A * b * C0 - (A ^ 2 - K) * RJ) / C0 + Uload / (2 * eta) := by
  dsimp only
  intro hL hEL hsmall
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let H := S.universalPartnerHoleRegion r p
  let J := S.reverseCompulsorySource {p}
  let j := μ.real J
  let e := S.emptySatPrivateEdgeMass p
  let F := ∫ z, shiftedKernel W m z.1 z.2 ∂(μ.restrict J).prod (μ.restrict J)
  let dJ := ∫ x in J, S.universalRootDeficit r x ∂μ
  let gamma := 2 * (c - m * d) + m
  let eta := 3 * gamma / A - (1 + m)
  let K := A * j - e
  let C0 := F / 2 + m * e + A * (j - dJ)
  let RJ := j * (gamma - m * (b + j) - A) + A * dJ - F
  let ZP := gamma - m * (b + μ.real H)
  let gap := P.emptySatRootNoPartnerCost p - K
  let DJ := P.emptySatPrivateDeletionSlack p
  let cP := P.emptySatPartnerCost p
  let cH := P.emptySatHoleCost p
  let cU := P.emptySatCommonCost p
  let WP := P.emptySatPartnerNegativeLoad p
  let sigmaP := P.emptySatPartnerSigmaLoad p
  let Uload := S.emptySatNegativeDegreeLoad r p
  obtain ⟨hell, _, _, _⟩ := hW.corner_contact_parameters hd hgap he heq hglobal
  have helllt : -m < 1 := by linarith only [hell.2]
  have hellpos : 0 < -m := by linarith only [hell.1]
  have hN := R.empty_source_head_neutral r hr hW hd hgap hnull
  have hKscalar : S.emptySatPrivateSelectorRefund r p = K := rfl
  have hC0scalar : S.emptySatPrivateSelectorCharge r p = C0 :=
    private_selector_charge_identity r p hW hd hgap
  have hRJscalar : S.emptySatPrivateRestCharge r p = RJ :=
    private_source_rest_charge_identity r p hpair hW hd hgap helllt hN
  have hZPscalar : (∫ x, S.rootChargeRow p x ∂μ) = ZP := by
    rw [partner_charge_row_integral r p hpair hW hd hgap]
    dsimp only [ZP, gamma]
    ring
  obtain ⟨hK, hKcap, hC0K, hC0lower⟩ :=
    R.empty_source_selector_bounds r p hr hpair hW hd hgap helllt hnull hL hEL hsmall
  simp only [hKscalar, hC0scalar] at hK hKcap hC0K hC0lower
  have hAj : 0 < A * j := hK.trans_le hKcap
  have hC0 : 0 < C0 := by
    have hp := mul_pos hellpos hAj
    nlinarith only [hp, hC0lower]
  obtain ⟨hAlo, _, hmargin, _, _⟩ :=
    R.empty_sat_corner_bad_region r p hr hpair P hW hd hgap he heq hglobal hnull hstrip
  have hA : 0 < A := by linarith only [hAlo]
  have hratio : 2 * (1 + m) < 3 * gamma / A := (lt_div_iff₀ hA).mpr (by
    nlinarith only [hmargin])
  have hetadelta : 1 + m < eta := by dsimp only [eta]; linarith only [hratio]
  have heta : 0 < eta := by linarith only [hstrip, hetadelta]
  have hprice : 2 * K * max (-m - eta) 0 ≤ 3 * C0 :=
    context_sigma_payment_price hAj.le hKcap hC0lower hellpos
      (show 1 / 5 < 1 + m by linarith only [hstrip]) (by ring) hetadelta
  obtain ⟨_, hBc, _, hUmax, hquota, hsigma⟩ :=
    R.empty_sat_corner_rootless_quota r p hr hpair P hW hd hgap he heq hglobal hnull hstrip
  obtain ⟨_, hDJ, hledger⟩ :=
    R.empty_sat_corner_context_ledger r p hr hpair P hW hd hgap helllt hnull
  simp only [hKscalar, hC0scalar, hRJscalar, hZPscalar] at hledger
  have hcP : 0 ≤ cP := tsum_nonneg (fun _ => measureReal_nonneg)
  have hcU : 0 ≤ cU := tsum_nonneg (fun _ => measureReal_nonneg)
  have hWP : 0 ≤ WP := by
    apply Finset.sum_nonneg
    intro n _
    apply integral_nonneg
    intro v
    exact Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have hcounts := P.emptySat_cost_partition p
  rw [P.emptySatRootPartnerCost_eq p hpair.1.symm hW hd hgap] at hcounts
  have hcount : c ≤ A * b + K + gap + cP + cH + cU := by
    dsimp only [gap, A, b, cP, cH, cU]
    linarith only [hcounts]
  have hcost := cost_of_joint_context_quota hK hC0 heta hC0K (le_max_right _ _)
    hDJ hcP hcU hWP hprice hcount hledger hsigma hquota
  exact ⟨hK, hC0, hBc, hUmax, hcost⟩
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
