import Conjectures.Erdos.P1017.Part061

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedMiddlePrivateUnsaturatedAtom
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  {i p : S.I} {c d : ℝ}
namespace PrivatePhysicalPrimal
set_option maxHeartbeats 1050000 in
theorem atom_stock_le (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (f : S.I)
    (hFrow : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = f.val →
      (PhysicalRepresentative.adjacency W m z.1 z.2 = true ↔
        ¬(S.ρ z.2 = f.val ∨ S.ρ z.2 = p.val))) :
    (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
        ((firstRootEvent S f n).indicator (fun _ => (1 : ℝ)) v *
          ∑ j, (∫ x in {x | S.ρ x = f.val}, PhysicalRepresentative.charge W m x (v j) ∂μ))
          ∂P.laws n) ≤
      μ.real {x | S.ρ x = f.val} *
        ∫ y, (∫ x in {x | S.ρ x = f.val}, PhysicalRepresentative.charge W m x y ∂μ) ∂μ := by
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let F := {x | S.ρ x = f.val}
  let Pset := {x | S.ρ x = p.val}
  have hFm : MeasurableSet F := (S.hfibers f.val f.property).1
  have hPm : MeasurableSet Pset := (S.hfibers p.val p.property).1
  have hFpos : 0 < μ F := (S.hfibers f.val f.property).2.1
  let a := μ.real F
  let φ : Ω → ℝ := fun y => ∫ x in F, PhysicalRepresentative.charge W m x y ∂μ
  have hφm : Measurable φ :=
    (PhysicalRepresentative.measurable_charge W m).stronglyMeasurable.integral_prod_left'.measurable
  have hφB (y : Ω) : |φ y| ≤ 3 := by
    have h := norm_integral_le_of_norm_le_const (μ := μ.restrict F)
      (f := fun x => PhysicalRepresentative.charge W m x y) (C := 3)
      (Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m x y))
    rw [Real.norm_eq_abs] at h
    have hX1 : (μ.restrict F).real univ ≤ 1 := by
      rw [measureReal_restrict_apply_univ]
      exact measureReal_le_one
    nlinarith
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hφzero : ∀ᵐ y ∂μ, (S.ρ y = f.val ∨ S.ρ y = p.val) → φ y = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hswap.ae hFrow)] with y hy hyFP
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hy, ae_restrict_mem hFm] with x hx hxF
    apply PhysicalRepresentative.charge_zero_of_nonedge
    cases hb : PhysicalRepresentative.adjacency W m x y
    · rfl
    · exact False.elim (((hx hxF).mp hb) hyFP)
  have hE : MeasurableSet {z : Ω × Ω | PhysicalRepresentative.adjacency W m z.1 z.2 = true} :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hleaves : PhysicalPrimal.rootLeaves P.laws F = μ F • μ.restrict (F ∪ Pset)ᶜ := by
    apply PhysicalPrimal.rootLeaves_graphDemand_homogeneous P.laws μ _ hE P.feasible.2.2.2
      F _ hFm
    have hle : (μ.restrict F).prod μ ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    filter_upwards [ae_mono hle hFrow,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hFm)] with z hz hzF
    simpa only [mem_ofPred_eq, mem_compl_iff, mem_union, F, Pset] using hz hzF
  have hK : Integrable (fun z : Ω × Ω => if z.1 ∈ F then φ z.2 else 0)
      (PhysicalPrimal.occupation P.laws) := by
    have hKm : Measurable (fun z : Ω × Ω => if z.1 ∈ F then φ z.2 else 0) :=
      Measurable.ite (hFm.preimage measurable_fst) (hφm.comp measurable_snd) measurable_const
    have hKi : Integrable (fun z : Ω × Ω => if z.1 ∈ F then φ z.2 else 0) (μ.prod μ) :=
      Integrable.of_bound hKm.aestronglyMeasurable 3 (Eventually.of_forall (fun z => by
        split_ifs
        · simpa [Real.norm_eq_abs] using hφB z.2
        · simp))
    rw [P.feasible.2.2.2]
    exact hKi.mono_measure Measure.restrict_le_self
  have hstock := PhysicalPrimal.integral_rootLeaves_eq_sum_of_cap P.orderCap P.laws
    (fun n hn => P.capped n (Or.inr hn)) F hFm φ hφm (by convert hK)
  rw [hleaves, integral_smul_measure] at hstock
  have hφi : Integrable φ μ := Integrable.of_bound hφm.aestronglyMeasurable 3
    (Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hφB y))
  have hFP : (∫ y in (F ∪ Pset)ᶜ, φ y ∂μ) = ∫ y, φ y ∂μ := by
    rw [← integral_add_compl (hFm.union hPm) hφi]
    have h0 : (∫ y in F ∪ Pset, φ y ∂μ) = 0 := by
      apply setIntegral_eq_zero_of_ae_eq_zero
      filter_upwards [hφzero] with y hy hyFP
      exact hy hyFP
    rw [h0, zero_add]
  rw [hFP] at hstock
  have hcoordZ := ae_coordinates P
  have hrootF := S.ae_root_charge f hW hd hgap
  have hφrow (y : Ω) : φ y = a * S.rootChargeRow f y := by
    simp only [φ, rootChargeRow, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, a, measureReal_def]
    rw [← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos hFpos.ne' (measure_ne_top μ _)).ne',
      one_mul]
  let G : Ω × Ω → Bool := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y : Ω × Ω → ℝ := Function.uncurry (PhysicalRepresentative.charge W m)
  have hG : Measurable G := PhysicalRepresentative.measurable_adjacency W m
  have hY : Measurable Y := PhysicalRepresentative.measurable_charge W m
  have hYb : ∀ z, |Y z| ≤ 3 := fun z => PhysicalRepresentative.charge_bound W m z.1 z.2
  have htest : ∀ k, 2 ≤ k → ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro k _
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic k] with v hv hc
    change PhysicalPrimal.charge (Function.uncurry
      (PhysicalRepresentative.charge W m)) v ≤ 1
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hc
  have hpairgood : ∀ᵐ z ∂μ.prod μ, PhysicalCliqueRepresentative.PairRegular μ G Y z ∧
      (S.ρ z.1 = f.val → φ z.2 = a * PhysicalRepresentative.charge W m z.1 z.2) ∧
      (S.ρ z.1 = f.val → S.ρ z.2 = f.val → G z = false) := by
    filter_upwards [PhysicalCliqueRepresentative.ae_pairRegular μ hG hY 3 hYb, hrootF,
      hFrow] with z hreg hr hrow
    refine ⟨hreg, fun hz => by rw [hφrow, hr hz], fun hz1 hz2 => ?_⟩
    cases hb : G z
    · rfl
    · exact False.elim ((hrow hz1).mp hb (Or.inl hz2))
  have horder (n : ℕ) : (∫ v, (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
      ((firstRootEvent S f n).indicator (fun _ => (1 : ℝ)) v * ∑ j, φ (v j)) ∂P.laws n) ≤
      ∫ v, (PhysicalPrimal.tupleCount F v : ℝ) * (∑ j, φ (v j)) -
        (∑ j, if v j ∈ F then φ (v j) else 0) ∂P.laws n := by
    by_cases hn : 2 ≤ n
    swap
    · have hz : P.laws n = 0 := by
        interval_cases n
        · exact P.feasible.1
        · exact P.feasible.2.1
      simp [hz]
    have hdemand : PhysicalPrimal.graphDemand μ
        {q | PhysicalRepresentative.adjacency W m q.1 q.2 = true} ≪ μ.prod μ :=
      Measure.absolutelyContinuous_restrict
    have hpairs : ∀ a b : Fin n, a ≠ b →
        (P.laws n).map (fun v => (v a, v b)) ≪ μ.prod μ := fun a b hab =>
      (PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
        P.feasible.2.2.2 n ⟨(a, b), hab⟩).trans hdemand
    have hpr : ∀ᵐ v ∂P.laws n, ∀ x y : Fin n, x ≠ y →
        PhysicalCliqueRepresentative.PairRegular μ G Y (v x, v y) ∧
        (S.ρ (v x) = f.val → φ (v y) = a * PhysicalRepresentative.charge W m (v x) (v y)) ∧
        (S.ρ (v x) = f.val → S.ρ (v y) = f.val → G (v x, v y) = false) := by
      apply ae_all_iff.mpr
      intro x
      apply ae_all_iff.mpr
      intro y
      by_cases hxy : x = y
      · exact Eventually.of_forall (fun _ h => (h hxy).elim)
      · exact (ae_of_ae_map ((measurable_pi_apply x).prodMk
          (measurable_pi_apply y)).aemeasurable ((hpairs x y hxy).ae_le hpairgood)).mono
            (fun _ h _ => h)
    have hcz := hcoordZ n _ (hφzero.mono (fun y hy hyF => hy (Or.inl hyF)))
    have hmono : ∀ᵐ v ∂P.laws n,
        (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
          ((firstRootEvent S f n).indicator (fun _ => (1 : ℝ)) v * ∑ j, φ (v j)) ≤
        (PhysicalPrimal.tupleCount F v : ℝ) * (∑ j, φ (v j)) -
          (∑ j, if v j ∈ F then φ (v j) else 0) := by
      filter_upwards [hpr, hcz, P.feasible.2.2.1 n, P.tight_physical n] with v hv hz hcl ht
      have hdiag : (∑ j, if v j ∈ F then φ (v j) else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by split_ifs with hj; exacts [hz j hj, rfl])
      rw [hdiag, sub_zero]
      by_cases hEF : v ∈ firstRootEvent S f n
      · obtain ⟨j0, hj0⟩ := hEF
        have hcount : PhysicalPrimal.tupleCount F v = 1 := by
          apply PhysicalPrimal.tupleCount_eq_one_of_unique
          refine ⟨j0, hj0, fun k hk => ?_⟩
          by_contra hkj
          have hfalse := (hv k j0 hkj).2.2 hk hj0
          have htrue : G (v k, v j0) = true := hcl k j0 hkj
          rw [hfalse] at htrue
          contradiction
        have hstar : 0 ≤ ∑ j, φ (v j) := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          let σ := Equiv.swap (0 : Fin (k + 1)) j0
          let w : Fin k → Ω := fun l => v (σ l.succ)
          have hsum : (∑ j, φ (v j)) = φ (v j0) + ∑ l, φ (w l) := by
            rw [← Equiv.sum_comp σ, Fin.sum_univ_succ]
            simp [σ, w]
          have hw (l : Fin k) : φ (w l) = a * PhysicalRepresentative.charge W m (v j0) (w l) := by
            have hne : j0 ≠ σ l.succ := by
              intro h
              have : σ l.succ = σ 0 := by simp [σ, ← h]
              exact Fin.succ_ne_zero l (σ.injective this)
            exact (hv j0 (σ l.succ) hne).2.1 hj0
          have hcons : (fun j => v (σ j)) = (Fin.cons (v j0) w : Fin (k + 1) → Ω) := by
            funext j
            cases j using Fin.cases with
            | zero => simp [σ]
            | succ l => rfl
          have hcharge := PhysicalTriangleExposure.charge_comp_equiv Y v σ
          rw [hcons, PhysicalTriangleExposure.charge_cons Y
            (PhysicalRepresentative.charge_symm W m) w (v j0), ht] at hcharge
          have hσne (x y : Fin k) (hxy : x ≠ y) : σ x.succ ≠ σ y.succ := fun h =>
            hxy (Fin.succ_injective _ (σ.injective h))
          have hwcl : PhysicalCliqueRepresentative.Clique G w := fun x y hxy =>
            hcl (σ x.succ) (σ y.succ) (hσne x y hxy)
          have hwreg : ∀ x y, x ≠ y → PhysicalCliqueRepresentative.PairRegular μ G Y (w x, w y) :=
            fun x y hxy => (hv (σ x.succ) (σ y.succ) (hσne x y hxy)).1
          have hwle := PhysicalCliqueRepresentative.charge_le_of_pairRegular μ hG hY 3
            (by norm_num) hYb htest k w hwcl hwreg
          rw [hsum, hz j0 hj0, zero_add]
          simp_rw [hw]
          rw [← Finset.mul_sum]
          have ha0 : 0 ≤ a := measureReal_nonneg
          change 0 ≤ a * ∑ l, Y (v j0, w l)
          exact mul_nonneg ha0 (by linarith)
        rw [indicator_of_mem (show v ∈ firstRootEvent S f n from ⟨j0, hj0⟩), one_mul,
          hcount, Nat.cast_one, one_mul]
        by_cases hEI : v ∈ firstRootEvent S i n
        · rw [indicator_of_mem hEI, one_mul]
        · rw [indicator_of_notMem hEI, zero_mul]
          exact hstar
      · rw [indicator_of_notMem hEF, zero_mul, mul_zero]
        have hcount : PhysicalPrimal.tupleCount F v = 0 := by
          simp only [firstRootEvent, mem_ofPred_eq, not_exists] at hEF
          simp [PhysicalPrimal.tupleCount, F, hEF]
        simp [hcount]
    have hint1 : Integrable (fun v => (firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
        ((firstRootEvent S f n).indicator (fun _ => (1 : ℝ)) v * ∑ j, φ (v j))) (P.laws n) :=
      Integrable.of_bound (Measurable.aestronglyMeasurable
        ((measurable_const.indicator (measurableSet_firstRootEvent S i n)).mul
          ((measurable_const.indicator (measurableSet_firstRootEvent S f n)).mul
            (Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun j _ => hφm.comp (measurable_pi_apply j))))))
        (n * 3) (Eventually.of_forall (fun v => by
          have hs : |∑ j, φ (v j)| ≤ n * 3 := by
            calc
              _ ≤ ∑ j, |φ (v j)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin n, (3 : ℝ) := Finset.sum_le_sum (fun j _ => hφB (v j))
              _ = n * 3 := by simp
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |(firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v| ≤ 1 := by
            by_cases h : v ∈ firstRootEvent S i n <;> simp [h]
          have h2 : |(firstRootEvent S f n).indicator (fun _ => (1 : ℝ)) v| ≤ 1 := by
            by_cases h : v ∈ firstRootEvent S f n <;> simp [h]
          have h3 := mul_le_mul h2 hs (abs_nonneg _) zero_le_one
          have h4 := mul_le_mul h1 h3 (by positivity) zero_le_one
          linarith))
    have hint2 : Integrable (fun v => (PhysicalPrimal.tupleCount F v : ℝ) * (∑ j, φ (v j)) -
        (∑ j, if v j ∈ F then φ (v j) else 0)) (P.laws n) := by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) (n * (n * 3) + n * 3)
        (Eventually.of_forall (fun v => ?_))
      · exact ((measurable_from_nat.comp (PhysicalPrimal.measurable_tupleCount F hFm)).mul
          (Finset.measurable_sum _ (fun j _ => hφm.comp (measurable_pi_apply j)))).sub
          (Finset.measurable_sum _ (fun j _ => Measurable.ite
            (hFm.preimage (measurable_pi_apply j)) (hφm.comp (measurable_pi_apply j))
            measurable_const))
      · have hs : |∑ j, φ (v j)| ≤ n * 3 := by
          calc
            _ ≤ ∑ j, |φ (v j)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin n, (3 : ℝ) := Finset.sum_le_sum (fun j _ => hφB (v j))
            _ = n * 3 := by simp
        have hs' : |∑ j, if v j ∈ F then φ (v j) else 0| ≤ n * 3 := by
          calc
            _ ≤ ∑ j, |if v j ∈ F then φ (v j) else 0| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin n, (3 : ℝ) := Finset.sum_le_sum (fun j _ => by
                split_ifs
                · exact hφB (v j)
                · simp)
            _ = n * 3 := by simp
        have hc : |(PhysicalPrimal.tupleCount F v : ℝ)| ≤ n := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast PhysicalPrimal.tupleCount_le F v
        rw [Real.norm_eq_abs]
        calc
          _ ≤ |(PhysicalPrimal.tupleCount F v : ℝ) * (∑ j, φ (v j))| +
              |∑ j, if v j ∈ F then φ (v j) else 0| := abs_sub _ _
          _ ≤ n * (n * 3) + n * 3 := by
            rw [abs_mul]
            gcongr
    exact integral_mono_ae hint1 hint2 hmono
  have hstock' : (μ F).toReal • (∫ y, φ y ∂μ) =
      ∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
        (PhysicalPrimal.tupleCount F v : ℝ) * (∑ j, φ (v j)) -
          (∑ j, if v j ∈ F then φ (v j) else 0) ∂P.laws n := by
    rw [hstock]
    exact Finset.sum_congr rfl (fun n _ => integral_congr_ae (Eventually.of_forall
      (fun v => by
        dsimp only
        congr 1
        exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> rfl))))
  calc
    _ ≤ _ := Finset.sum_le_sum (fun n _ => horder n)
    _ = _ := hstock'.symm
    _ = _ := by
      rw [smul_eq_mul, measureReal_def]
end PrivatePhysicalPrimal
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddlePrivateUnsaturatedTail
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {c d : ℝ}
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem no_middle_private_source_atom (S : SelectedHighLowStructure W m)
    (R : S.ReverseRecovery) (i p f : S.I) (hip : i ≠ p) (hfi : f ≠ i)
    (hp : R.plateau = {p}) {q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hsrc : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.reverseCompulsorySource {p})
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (hatom : 0 < μ (S.reverseCompulsorySource {p} ∩ {x | S.ρ x = f.val})) : False := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, hell, hγ⟩ := hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hqgt := hW.middle_unsaturated_q_gt hq hdq hvalue hgap hnull
  have hq2 : q ∈ Icc (187 / 1000 : ℝ) (1 / 5) := ⟨hqgt.le, hq.2.le⟩
  have hA := S.middle_unsaturated_peak_gt_three_tenths hW hq2 hdq hvalue hderiv hgap
    hglobal i hpeak
  have hsector := S.private_peak_large_sector i p hip hW hq hdq hvalue hderiv hgap hglobal
    hpeak hprivate
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨P⟩ := S.exists_private_physical_primal i p hip hW hd hgap hprivate
  have : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let C := S.reverseCompulsorySource {p}
  let F := {x | S.ρ x = f.val}
  let I := {x | S.ρ x = i.val}
  let Pset := {x | S.ρ x = p.val}
  have hFm : MeasurableSet F := (S.hfibers f.val f.property).1
  have hPm : MeasurableSet Pset := (S.hfibers p.val p.property).1
  have hadj := PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hFC : ∀ᵐ x ∂μ, x ∈ F → x ∈ C := by
    have hiff := S.ae_compulsorySource_iff_fiberPredicate f {p} hW
    by_cases hpred : S.fiberCompulsoryPredicate f {p}
    · exact (ae_restrict_iff' hFm).mp (hiff.mono (fun _ h => h.mpr hpred))
    · have hnot : ∀ᵐ x ∂μ.restrict F, x ∉ C := hiff.mono (fun _ h hx => hpred (h.mp hx))
      have hz : μ (C ∩ F) = 0 := by
        rw [← Measure.restrict_apply (R.singleton_measurableSet_source p hp)]
        exact measure_eq_zero_iff_ae_notMem.mpr hnot
      exact absurd hz hatom.ne'
  have hfp : f ≠ p := by
    rintro rfl
    apply hatom.ne'
    apply measure_mono_null (t := (∅ : Set Ω)) _ measure_empty
    intro x hx
    exact (S.mem_singleton_compulsorySource_missing f hx.1).1 hx.2
  have hFrow : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = f.val →
      (PhysicalRepresentative.adjacency W m z.1 z.2 = true ↔
        ¬(S.ρ z.2 = f.val ∨ S.ρ z.2 = p.val)) := by
    filter_upwards [R.ae_source_join p hW hp, ReverseRecovery.singleton_zero_II (S := S) f,
      hswap.ae (ReverseRecovery.singleton_zero_IC (S := S) p hW hd hgap),
      adjacencyKernel_symm W, hadj, Measure.quasiMeasurePreserving_fst.ae hFC]
      with z hj h0 h1 hsym ha hzC hzf
    change adjacencyKernel W z.1 z.2 = if _ then 1 else 0 at ha
    constructor
    · intro htrue hor
      rw [htrue] at ha
      simp only [↓reduceIte] at ha
      rcases hor with h | h
      · rw [h0 hzf h] at ha
        norm_num at ha
      · have hk : adjacencyKernel W z.1 z.2 = 0 := hsym.trans (h1 h (hzC hzf))
        rw [hk] at ha
        norm_num at ha
    · intro hnot
      have hk := hj (hzC hzf) (fun h => hnot (Or.inl (h.trans hzf))) (fun h => hnot (Or.inr h))
      cases hb : PhysicalRepresentative.adjacency W m z.1 z.2
      · rw [hb, hk] at ha
        norm_num at ha
      · rfl
  have hFpos : 0 < μ F := (S.hfibers f.val f.property).2.1
  let a := μ.real F
  have ha0 : 0 < a := ENNReal.toReal_pos hFpos.ne' (measure_ne_top μ _)
  let φ : Ω → ℝ := fun y => ∫ x in F, PhysicalRepresentative.charge W m x y ∂μ
  have hφm : Measurable φ :=
    (PhysicalRepresentative.measurable_charge W m).stronglyMeasurable.integral_prod_left'.measurable
  have hφB (y : Ω) : |φ y| ≤ 3 := by
    have h := norm_integral_le_of_norm_le_const (μ := μ.restrict F)
      (f := fun x => PhysicalRepresentative.charge W m x y) (C := 3)
      (Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m x y))
    rw [Real.norm_eq_abs] at h
    have hX1 : (μ.restrict F).real univ ≤ 1 := by
      rw [measureReal_restrict_apply_univ]
      exact measureReal_le_one
    nlinarith
  let cI := ∫ x in F, S.rootChargeRow i x ∂μ
  have hφI : ∀ᵐ y ∂μ, S.ρ y = i.val → φ y = cI := by
    filter_upwards [Measure.ae_ae_of_ae_prod (S.ae_root_charge i hW hd hgap)] with y hy hyi
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hy] with x hx
    rw [PhysicalRepresentative.charge_symm]
    exact hx hyi
  have hφP : ∀ᵐ y ∂μ, S.ρ y = p.val → φ y = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hswap.ae hFrow)] with y hy hyp
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hy, ae_restrict_mem hFm] with x hx hxF
    apply PhysicalRepresentative.charge_zero_of_nonedge
    cases hb : PhysicalRepresentative.adjacency W m x y
    · rfl
    · exact False.elim (((hx hxF).mp hb) (Or.inr hyp))
  have hjoin : ∀ᵐ z ∂μ.prod μ, z.1 ∈ F → z.2 ∉ F → S.ρ z.2 ≠ p.val →
      PhysicalRepresentative.adjacency W m z.1 z.2 = true := by
    filter_upwards [hFrow] with z hz hz1 hz2 hz3
    exact (hz hz1).mpr (fun h => h.elim hz2 hz3)
  have hins (n : ℕ) : (∫ v, (PrivatePhysicalPrimal.firstRootEvent S i n).indicator
      (fun _ => (1 : ℝ)) v * ∑ j, φ (v j) ∂P.laws n) ≤
      ∫ v, (PrivatePhysicalPrimal.firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
        ((PrivatePhysicalPrimal.firstRootEvent S f n).indicator (fun _ => (1 : ℝ)) v *
          ∑ j, φ (v j)) ∂P.laws n := by
    have hbd (g : (Fin n → Ω) → ℝ) (hg : Measurable g) (hgb : ∀ v, |g v| ≤ n * 3) :
        Integrable g (P.laws n) := Integrable.of_bound hg.aestronglyMeasurable (n * 3)
          (Eventually.of_forall (fun v => by simpa [Real.norm_eq_abs] using hgb v))
    have hsumB (v : Fin n → Ω) : |∑ j, φ (v j)| ≤ n * 3 := by
      calc
        _ ≤ ∑ j, |φ (v j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, (3 : ℝ) := Finset.sum_le_sum (fun j _ => hφB (v j))
        _ = n * 3 := by simp
    have hsm : Measurable (fun v : Fin n → Ω => ∑ j, φ (v j)) :=
      Finset.measurable_sum _ (fun j _ => hφm.comp (measurable_pi_apply j))
    have hind (E : Set (Fin n → Ω)) (v : Fin n → Ω) :
        |E.indicator (fun _ => (1 : ℝ)) v| ≤ 1 := by
      by_cases h : v ∈ E <;> simp [h]
    apply integral_mono_ae
    · refine hbd _ ((measurable_const.indicator
        (PrivatePhysicalPrimal.measurableSet_firstRootEvent S i n)).mul hsm) (fun v => ?_)
      rw [abs_mul]
      nlinarith [hind (PrivatePhysicalPrimal.firstRootEvent S i n) v, hsumB v, abs_nonneg
        ((PrivatePhysicalPrimal.firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v),
        abs_nonneg (∑ j, φ (v j))]
    · refine hbd _ ((measurable_const.indicator
        (PrivatePhysicalPrimal.measurableSet_firstRootEvent S i n)).mul
        ((measurable_const.indicator
          (PrivatePhysicalPrimal.measurableSet_firstRootEvent S f n)).mul hsm)) (fun v => ?_)
      rw [abs_mul, abs_mul]
      have h1 := hind (PrivatePhysicalPrimal.firstRootEvent S i n) v
      have h2 := hind (PrivatePhysicalPrimal.firstRootEvent S f n) v
      have h3 := mul_le_mul h2 (hsumB v) (abs_nonneg _) zero_le_one
      have h4 := mul_le_mul h1 h3 (by positivity) zero_le_one
      linarith
    · filter_upwards [P.ae_averaged_insertion hW hd hgap F F hFm hjoin n] with v hv
      by_cases hEF : v ∈ PrivatePhysicalPrimal.firstRootEvent S f n
      · rw [indicator_of_mem hEF, one_mul]
      · rw [indicator_of_notMem hEF, zero_mul, mul_zero]
        by_cases hEI : v ∈ PrivatePhysicalPrimal.firstRootEvent S i n
        · rw [indicator_of_mem hEI, one_mul]
          exact hv hEI (fun j hj => hEF ⟨j, hj⟩)
        · simp [indicator_of_notMem hEI]
  have hatomstock := P.atom_stock_le hW hd hgap f hFrow
  have hstock := P.first_root_stock φ hφm 3 hφB cI hφI hφP
  have hsum : (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      (PrivatePhysicalPrimal.firstRootEvent S i n).indicator (fun _ => (1 : ℝ)) v *
        ∑ j, φ (v j) ∂P.laws n) ≤ a * ∫ y, φ y ∂μ :=
    (Finset.sum_le_sum (fun n _ => hins n)).trans hatomstock
  have hcount := P.first_root_count
  have hexcess := P.rootExcess_le hW hd hgap hnull
  rw [P.rootExcess_eq_sum] at hexcess
  let M := ∑ n ∈ Finset.range (P.orderCap + 1),
    (P.laws n).real (PrivatePhysicalPrimal.firstRootEvent S i n)
  let L := ∑ n ∈ Finset.range (P.orderCap + 1),
    ((n : ℝ) - 3) * (P.laws n).real (PrivatePhysicalPrimal.firstRootEvent S i n)
  have hML : (∑ n ∈ Finset.range (P.orderCap + 1),
      ((n : ℝ) - 1) * (P.laws n).real (PrivatePhysicalPrimal.firstRootEvent S i n)) =
      L + 2 * M := by
    simp only [L, M, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hmle : m ≤ 0 := by linarith [hell.1]
  have hrcI : Integrable (S.rootChargeRow i) μ :=
    Integrable.of_bound (S.measurable_rootChargeRow i).aestronglyMeasurable 3
      (Eventually.of_forall (fun y => by
        have := S.rootChargeRow_mem_Icc i y
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [this.1, this.2]))
  have hcIup : cI ≤ a := by
    have h := setIntegral_mono_on hrcI.integrableOn (integrable_const (1 : ℝ)).integrableOn hFm
      (fun y _ => (S.rootChargeRow_mem_Icc i y).2)
    simpa [setIntegral_const, a] using h
  have hcIlo : m * a ≤ cI := by
    have h := setIntegral_mono_ae (μ := μ) (s := F) (f := fun _ => m)
      (integrable_const _).integrableOn hrcI.integrableOn
      (ae_rootChargeRow_ge S i hW hd hgap hmle)
    simpa [setIntegral_const, a, mul_comm] using h
  have hZ : a * (2 * (c - m * d) + m * (1 - a - μ.real Pset)) ≤ ∫ y, φ y ∂μ := by
    have hcol := S.ae_physical_shifted_column_stationary hW hd hgap
    have hrow : ∀ᵐ x ∂μ, S.ρ x = f.val →
        2 * (c - m * d) + m * (1 - a - μ.real Pset) ≤
          ∫ y, PhysicalRepresentative.charge W m x y ∂μ := by
      filter_upwards [hcol, Measure.ae_ae_of_ae_prod hFrow] with x hx hxz hxf
      let g : Ω → ℝ := fun z => if PhysicalRepresentative.adjacency W m z x = true then 1 else 0
      have hgm : Measurable g := Measurable.ite ((PhysicalRepresentative.measurable_adjacency
        W m).comp (measurable_id.prodMk measurable_const) (measurableSet_singleton true))
        measurable_const measurable_const
      have hgi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable 1
        (Eventually.of_forall (fun z => by simp only [g]; split_ifs <;> simp))
      have hYi : Integrable (fun z => PhysicalRepresentative.charge W m z x) μ :=
        Integrable.of_bound ((PhysicalRepresentative.measurable_charge W m).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable 3
          (Eventually.of_forall (fun z => by
            simpa [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m z x))
      have hsplit := integral_sub hYi (hgi.const_mul m)
      simp only [g] at hsplit
      rw [hsplit, integral_const_mul] at hx
      have hgle : (∫ z, g z ∂μ) ≤ 1 - a - μ.real Pset := by
        have hle : g ≤ᵐ[μ] (F ∪ Pset)ᶜ.indicator (fun _ => (1 : ℝ)) := by
          filter_upwards [hxz] with z hz
          show (if PhysicalRepresentative.adjacency W m z x = true then (1 : ℝ) else 0) ≤ _
          rw [PhysicalRepresentative.adjacency_symm]
          by_cases hzFP : z ∈ F ∪ Pset
          · have hf : PhysicalRepresentative.adjacency W m x z = false := by
              cases hb : PhysicalRepresentative.adjacency W m x z
              · rfl
              · exact False.elim (((hz hxf).mp hb) hzFP)
            rw [hf]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact indicator_nonneg (fun _ _ => zero_le_one) z
          · rw [indicator_of_mem (show z ∈ (F ∪ Pset)ᶜ from hzFP)]
            split_ifs <;> norm_num
        have h := integral_mono_ae hgi ((integrable_const 1).indicator (hFm.union hPm).compl) hle
        have hdis : Disjoint F Pset := disjoint_left.mpr (fun _ hx hy =>
          hfp (Subtype.ext (hx.symm.trans hy)))
        rwa [integral_indicator (hFm.union hPm).compl, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_compl (hFm.union hPm), probReal_univ, measureReal_union hdis hPm,
          show (1 : ℝ) - (a + μ.real Pset) = 1 - a - μ.real Pset by ring] at h
      have hYsym : (∫ y, PhysicalRepresentative.charge W m x y ∂μ) =
          ∫ z, PhysicalRepresentative.charge W m z x ∂μ := by
        congr 1
        funext z
        exact PhysicalRepresentative.charge_symm W m x z
      rw [hYsym]
      nlinarith
    have hprod : Integrable (Function.uncurry (PhysicalRepresentative.charge W m))
        ((μ.restrict F).prod μ) :=
      Integrable.of_bound (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
        (Eventually.of_forall (fun z => by
          rcases z with ⟨x, y⟩
          simpa [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m x y))
    have hswapint : (∫ y, φ y ∂μ) =
        ∫ x in F, ∫ y, PhysicalRepresentative.charge W m x y ∂μ ∂μ :=
      (integral_integral_swap hprod).symm
    rw [hswapint]
    have h := setIntegral_mono_ae_restrict (μ := μ) (s := F)
      (f := fun _ => 2 * (c - m * d) + m * (1 - a - μ.real Pset))
      (g := fun x => ∫ y, PhysicalRepresentative.charge W m x y ∂μ)
      (integrable_const _).integrableOn
      (Integrable.of_bound ((PhysicalRepresentative.measurable_charge W m).stronglyMeasurable
        |>.integral_prod_right').aestronglyMeasurable 3
        (Eventually.of_forall (fun x => by
          have hb := norm_integral_le_of_norm_le_const (μ := μ)
            (f := fun y => PhysicalRepresentative.charge W m x y) (C := 3)
            (Eventually.of_forall (fun y => by
              simpa [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m x y))
          simpa using hb))).integrableOn
      (by
        filter_upwards [ae_restrict_of_ae hrow, ae_restrict_mem hFm] with x hx hxF
        exact hx hxF)
    rw [setIntegral_const, smul_eq_mul] at h
    linarith
  have hl := MiddleE2Parameter.multiplier_mem hq
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hnonlow : ∀ᵐ x ∂μ.restrict I, x ∉ S.L :=
    hsrc.mono (fun _ hx hL => disjoint_left.mp S.hpartition.2.2.2.2.1 hx.1 hL)
  have hhighF : ∀ᵐ x ∂μ.restrict F, x ∈ S.H :=
    (ae_restrict_iff' hFm).mpr (hFC.mono (fun _ h hxF => (h hxF).1))
  have hb0 : 0 ≤ μ.real Pset := measureReal_nonneg
  have hA' : 3 / 10 < μ.real I := hA
  have hbud := S.middle_high_atom_closed_missing_sq_bound i f hfi hW hd hgap hpeak hnonlow
    hhighF ⟨by change (1 / 4 : ℝ) ≤ μ.real I; linarith,
      by change μ.real I ≤ 1 / 3; linarith⟩ (by rw [hneg]; linarith [hl.1])
  simp only [hneg] at hbud
  have hcap := MiddleE2UniversalSmallHead.closed_missing_lt_four_twentyfifths
    ⟨by linarith [hq2.1], hq2.2⟩ hγ hbud
  have hmiss : 0 ≤ μ.real (KernelOperator.wholeFiberMissingSet S.ρ f.val) := measureReal_nonneg
  have ha4 : a < 4 / 25 := by
    change S.originalAtomMass f + _ < _ at hcap
    change μ.real F < 4 / 25
    change μ.real F + _ < _ at hcap
    linarith
  have hphase : (μ.real I - a) * ((∫ y, φ y ∂μ) / a) ≤
      (μ.real I ^ 2 - M) * (cI / a) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right ha0]
    rw [hstock] at hsum
    nlinarith only [hsum]
  have hR : 2 * (μ.real I ^ 2 - M) =
      μ.real I * (3 * μ.real I + μ.real Pset - 1) + L := by
    rw [hML] at hcount
    nlinarith only [hcount]
  have hE : d - 3 * c < 1 / 100 := by
    have h := MiddlePrivateUnsaturatedScalar.surplus_lt hq2
    rw [← hdq, ← hvalue] at h
    linarith
  have hl83 := MiddlePrivateUnsaturatedScalar.multiplier_lt hq2
  have hg := MiddlePrivateUnsaturatedScalar.gapFloor_gt hq2
  apply MiddlePrivateUnsaturatedScalar.phase_false (A := μ.real I) (b := μ.real Pset)
    (a := a) (γ := 2 * (c - m * d) + m) (ℓ := -m) (R := μ.real I ^ 2 - M) (L := L)
    (E := d - 3 * c) (β := cI / a) (Z := (∫ y, φ y ∂μ) / a) hA hsector hb0
    ha0.le ha4 hR hexcess.1 hexcess.2 hE (by linarith) (by linarith)
    (by rw [hneg]; linarith) ((div_le_one ha0).mpr hcIup)
    (by rw [le_div_iff₀ ha0]; linarith) (by rw [le_div_iff₀ ha0]; nlinarith) hphase
theorem no_middle_private_positive_secondary_source (S : SelectedHighLowStructure W m)
    (R : S.ReverseRecovery) (i p : S.I) (hip : i ≠ p)
    (hp : R.plateau = {p}) {q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hsrc : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.reverseCompulsorySource {p})
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (hpos : 0 < μ (S.reverseCompulsorySource {p} \ {x | S.ρ x = i.val})) : False := by
  let : Countable S.I := S.hI.to_subtype
  let C := S.reverseCompulsorySource {p}
  let I := {x | S.ρ x = i.val}
  by_cases hdust : 0 < μ (C ∩ S.D)
  · exact S.no_middle_private_source_dust R i p hip hp hW hq hdq hvalue hderiv hgap hglobal
      hnull hpeak hprivate hdust
  have hdust0 : μ (C ∩ S.D) = 0 := le_antisymm (le_of_not_gt hdust) zero_le
  by_cases hatom : ∃ f : S.I, 0 < μ ((C \ I) ∩ {x | S.ρ x = f.val})
  · obtain ⟨f, hf⟩ := hatom
    have hfi : f ≠ i := by
      rintro rfl
      apply hf.ne'
      apply measure_mono_null (t := (∅ : Set Ω)) _ measure_empty
      intro x hx
      exact hx.1.2 hx.2
    exact S.no_middle_private_source_atom R i p f hip hfi hp hW hq hdq hvalue hderiv hgap
      hglobal hnull hpeak hsrc hprivate
      (hf.trans_le (measure_mono (fun x hx => ⟨hx.1.1, hx.2⟩)))
  · simp only [not_exists, not_lt, nonpos_iff_eq_zero] at hatom
    apply hpos.ne'
    apply measure_mono_null (t := (C ∩ S.D) ∪ ⋃ f : S.I, ((C \ I) ∩ {x | S.ρ x = f.val}))
    · intro x hx
      by_cases hxD : x ∈ S.D
      · exact Or.inl ⟨hx.1, hxD⟩
      · right
        have hx' : x ∈ ⋃ r ∈ S.I, {y | S.ρ y = r} := by
          simpa only [S.hDeq, mem_compl_iff, not_not] using hxD
        obtain ⟨r, hr⟩ := mem_iUnion.mp hx'
        obtain ⟨hrI, hxr⟩ := mem_iUnion.mp hr
        exact mem_iUnion.mpr ⟨⟨r, hrI⟩, hx, hxr⟩
    · exact measure_union_null hdust0 (measure_iUnion_null hatom)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddlePrivateSoleSource
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem whole_row_le (S : SelectedHighLowStructure W m) (r : S.I)
    (hm : m ≤ 1) : ∀ᵐ x ∂μ, r.val x ≤ 1 - m := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → r.val p.2 ≤ 1 - m := by
    filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property] with p hp hIr
    exact (hp hIr) ▸ shiftedKernel_le_one_sub hm p
  obtain ⟨x, hx, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair))
  exact hsection.mono (fun _ hy => hy hx)
theorem stationary_row_le_neighborhood (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) :
    2 * (c - m * d) ≤ (1 - m) * μ.real (S.rootNeighborhood r) := by
  let N := S.rootNeighborhood r
  have hN := S.measurableSet_rootNeighborhood r
  have hf : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hoff : (r.val : Ω → ℝ) =ᵐ[μ.restrict Nᶜ] fun _ => 0 := by
    filter_upwards [ae_restrict_mem hN.compl, ae_restrict_of_ae (S.ae_rootNeighborhood_iff r),
      ae_restrict_of_ae (S.ae_whole_row_nonneg r hW)] with x hx hiff hnonneg
    exact le_antisymm (le_of_not_gt (fun h => hx (hiff.mpr h))) hnonneg
  have hoffint : (∫ x in Nᶜ, (r.val : Ω → ℝ) x ∂μ) = 0 := integral_eq_zero_of_ae hoff
  have hNint : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) = 2 * (c - m * d) := by
    have hpart := integral_add_compl hN hf
    rw [hoffint, add_zero, S.row_integral_of_stationary r hW] at hpart
    exact hpart
  have hm : m ≤ 1 := le_of_lt (lt_trans
    (hW.strict_gap_structure hd hgap).multiplier_neg (by norm_num))
  have hbound : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) ≤ (∫ x in N, (1 - m : ℝ) ∂μ) :=
    integral_mono_ae hf.integrableOn (integrable_const (1 - m)).integrableOn
      (ae_restrict_of_ae (whole_row_le S r hm))
  rw [hNint, setIntegral_const, smul_eq_mul] at hbound
  simpa only [N, mul_comm] using hbound
theorem ReverseRecovery.middle_private_sole_source_cost {S : SelectedHighLowStructure W m}
    (R : S.ReverseRecovery)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (i p : S.I) (hp : R.plateau = {p})
    (hsrc : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.reverseCompulsorySource {p})
    (hsole : μ (S.reverseCompulsorySource {p} \ {x | S.ρ x = i.val}) = 0) :
    c ≤ (S.originalAtomMass i + S.originalAtomMass p) ^ 2 := by
  let C := S.reverseCompulsorySource {p}
  let I : Set Ω := {x | S.ρ x = i.val}
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hCI : μ.real C ≤ μ.real I := by
    have hsub : C ⊆ I ∪ (C \ I) := fun x hx => by
      by_cases h : x ∈ I
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    calc μ.real C ≤ μ.real (I ∪ (C \ I)) := measureReal_mono hsub
      _ ≤ μ.real I + μ.real (C \ I) := measureReal_union_le _ _
      _ = μ.real I := by
        rw [show μ.real (C \ I) = 0 from by
          change (μ (C \ I)).toReal = 0
          rw [show μ (C \ I) = 0 from hsole, ENNReal.toReal_zero], add_zero]
  have hIC : μ.real I ≤ μ.real C :=
    ENNReal.toReal_mono (measure_ne_top μ C)
      (measure_mono_ae ((ae_restrict_iff' hI).mp hsrc))
  have hheight := R.singleton_height_eq_mass_add_source p hp
  have hbudget := R.singleton_source_credit hW hd hgap p hp
  have hG : 0 ≤ ∫ z in C ×ˢ C, adjacencyKernel W z.1 z.2 ∂μ.prod μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae
      (Eventually.of_forall (fun z => (adjacency_moment_mem W z).1)))
  have hM : 0 ≤ ∫ z in C ×ˢ C, shiftedKernel W m z.1 z.2 ∂μ.prod μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hW.moment_mem.mono (fun _ hz => hz.1)))
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hCeq : μ.real C = S.originalAtomMass i := le_antisymm hCI hIC
  change c + (-m) * ((∫ z in C ×ˢ C, adjacencyKernel W z.1 z.2 ∂μ.prod μ) / 2) +
    (∫ z in C ×ˢ C, shiftedKernel W m z.1 z.2 ∂μ.prod μ) / 2 ≤
      (S.originalAtomMass p + μ.real C) ^ 2 at hbudget
  rw [hCeq] at hbudget
  nlinarith [mul_nonneg (show 0 ≤ -m by linarith) hG]
private theorem private_peak_nonlow (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L := by
  obtain ⟨hΔ, j, _, hside, hj, _, _, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst hji
  rcases hside with hH | hN
  · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
  · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem middle_private_peak_bounds (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0)
    (i p : S.I) (hip : i ≠ p) (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    187 / 1000 < q ∧ 61 / 200 < S.originalAtomMass i ∧ S.originalAtomMass i < 1 / 3 ∧
      2 * (c - m * d) + m ≤
        (-1 + 8 * S.originalAtomMass i -
          (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, _, hγ⟩ := hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hqgt := hW.middle_unsaturated_q_gt hq hdq hvalue hgap hnull
  have hq2 : q ∈ Icc (187 / 1000 : ℝ) (1 / 5) := ⟨hqgt.le, hq.2.le⟩
  have hA310 := S.middle_unsaturated_peak_gt_three_tenths hW hq2 hdq hvalue hderiv hgap
    hglobal i hpeak
  have hsector := S.private_peak_large_sector i p hip hW hq hdq hvalue hderiv hgap hglobal
    hpeak hprivate
  have hb : 0 < μ.real {x | S.ρ x = p.val} :=
    ENNReal.toReal_pos (S.hfibers p.val p.property).2.1.ne' (measure_ne_top μ _)
  have hthird : S.originalAtomMass i < 1 / 3 := by
    change μ.real {x | S.ρ x = i.val} < 1 / 3
    linarith
  have hell : 2 / 3 ≤ -m := by
    rw [hneg]
    linarith [MiddlePrivateSoleSourceScalar.multiplier_ge hq2]
  have hgapD := S.middle_common_peak_sharp_gap_bound i hW hd hgap hpeak
    (private_peak_nonlow S i hW hd hgap hpeak) ⟨by linarith, hthird.le⟩ hell
  refine ⟨hqgt, ?_, hthird, hgapD⟩
  by_contra hn
  have hcert := MiddlePrivateSoleSourceScalar.selectorValue_lt_gapFloor_of_le hq2
    ⟨by linarith, le_of_not_gt hn⟩
  rw [← hneg] at hcert
  linarith
set_option maxHeartbeats 860000 in
theorem no_middle_private_sole_source_of_exposure (S : SelectedHighLowStructure W m)
    (R : S.ReverseRecovery) (i p : S.I) (hip : i ≠ p)
    (hp : R.plateau = {p}) (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hsrc : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.reverseCompulsorySource {p})
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (hsole : μ (S.reverseCompulsorySource {p} \ {x | S.ρ x = i.val}) = 0)
    (hexposure : (-m) * μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p) <
      ∫ z in (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p),
        (i.val : Ω → ℝ) z ∂μ) : False := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hq5 : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨by linarith [hq.1], hq.2.le⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, _, hγ⟩ := hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  obtain ⟨hqgt, hA61, hthird, hgapD⟩ := S.middle_private_peak_bounds hW hq hdq hvalue hderiv
    hgap hglobal hnull i p hip hpeak hprivate
  have hq2 : q ∈ Icc (187 / 1000 : ℝ) (1 / 5) := ⟨hqgt.le, hq.2.le⟩
  have hell9 : 9 / 11 ≤ -m := by rw [hneg]; exact MiddlePrivateSoleSourceScalar.multiplier_ge hq2
  have hell83 : -m < 83 / 100 := by
    rw [hneg]
    exact MiddlePrivateUnsaturatedScalar.multiplier_lt hq2
  have hg27 := MiddlePrivateUnsaturatedScalar.gapFloor_gt hq2
  have hcurv := (hW.e2_contact_curvature hq5 hdq hgap hglobal).2
  have hCq := E2PrivateCurvature.curvature_pos_lt_six ⟨hq5.1.le, hq5.2⟩
  have hk := S.private_hole_measure_pos i p hip hW hd hgap hprivate
  have hschur := S.private_curvature_covariance_scaled i p hip hW hd hgap hprivate hCq.1
    (by linarith) hcurv hk hexposure
  have hdeg := (S.private_wholeRowDegrees_sector i p hip hW hd hgap hprivate).2
  have hrow := S.stationary_row_le_neighborhood hW hd hgap p
  have hcost := R.middle_private_sole_source_cost hW hd hgap i p hp hsrc hsole
  have hc8 : 1 / 8 < c := by
    have h := MiddleE2Parameter.twoHeadValue_gt_eighth hq
    rw [← hvalue] at h
    linarith
  have hh : 1 - 2 * d < 1 / 4 := by
    have h := MiddlePrivateSoleSourceScalar.missingMass_lt_quarter hq2
    linarith [hdq]
  set A := μ.real {x | S.ρ x = i.val} with hAdef
  set b := μ.real {x | S.ρ x = p.val} with hbdef
  set k := μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p)
    with hkdef
  set n := μ.real (S.rootNeighborhood p) with hndef
  set ν := 2 * (c - m * d) with hνdef
  have hk0 : 0 < k := ENNReal.toReal_pos hk.ne' (measure_ne_top μ _)
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hA0 : 0 < A := by change 0 < S.originalAtomMass i; linarith
  change c ≤ (A + b) ^ 2 at hcost
  change 2 * (c - m * d) + m ≤ (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 at hgapD
  change A < 1 / 3 at hthird
  have hDthird : (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 ≤ (4 - 3 * (-m)) / 27 := by
    have hbr : 0 ≤ 8 - (7 + 6 * (-m)) * (1 / 3 + A) := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ 1 / 3 - A by linarith) hbr]
  have hν1 : ν < 1 := by linarith
  have hν0 : 0 < ν := (hW.strict_gap_structure hd hgap).stationary_pos
  have hα : 7 / 20 < A + b := by
    by_contra hn
    have hle : A + b ≤ 7 / 20 := le_of_not_gt hn
    have hsq : (A + b) ^ 2 ≤ (7 / 20) ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
    nlinarith
  have hz : A + b + k < 21 / 40 := by
    have hn : 19 / 40 < n := by
      by_contra hn
      have hle : n ≤ 19 / 40 := le_of_not_gt hn
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 - m by linarith)
      linarith
    linarith
  exact MiddlePrivateSoleSourceScalar.sole_source_false hell9 hCq.1 hCq.2 hν0 hν1 hh hA0 hb0
    hk0 hα hz hschur
theorem exists_middle_unsaturated_sole_source_residual (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {z | chargeKernel W z.1 z.2 = 1} = 0) :
    m = -LowerE2Scalar.multiplier q ∧ 187 / 1000 < q ∧
      ∃ (R : S.ReverseRecovery) (p i : S.I), R.plateau = {p} ∧ i ≠ p ∧
        S.IsCommonForwardPeak d c i ∧
        61 / 200 < S.originalAtomMass i ∧ S.originalAtomMass i < 1 / 3 ∧
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.reverseCompulsorySource {p}) ∧
        (∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
          adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) ∧
        μ (S.reverseCompulsorySource {p} \ {x | S.ρ x = i.val}) = 0 ∧
        (∫ z in (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p),
            (i.val : Ω → ℝ) z ∂μ) ≤
          (-m) * μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
            S.rootNeighborhood p) := by
  obtain ⟨hm, hqgt, _, R, p, i, hp, _, hip, hpeak, _, _, _, hsrc, hprivate⟩ :=
    S.exists_middle_unsaturated_source_peak_actual hW hq hdq hvalue hderiv hgap hglobal hnull
  obtain ⟨_, hA61, hthird, _⟩ := S.middle_private_peak_bounds hW hq hdq hvalue hderiv hgap
    hglobal hnull i p hip hpeak hprivate
  have hsole : μ (S.reverseCompulsorySource {p} \ {x | S.ρ x = i.val}) = 0 := by
    by_contra hne
    exact S.no_middle_private_positive_secondary_source R i p hip hp hW hq hdq hvalue hderiv
      hgap hglobal hnull hpeak hsrc hprivate (pos_iff_ne_zero.mpr hne)
  refine ⟨hm, hqgt, R, p, i, hp, hip, hpeak, hA61, hthird, hsrc, hprivate, hsole, ?_⟩
  by_contra hexp
  exact S.no_middle_private_sole_source_of_exposure R i p hip hp hW hq hdq hvalue hderiv hgap
    hglobal hnull hpeak hsrc hprivate hsole (lt_of_not_ge hexp)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleSaturatedPrivateCount
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
theorem excess_le_with_order_two (η : Laws V) [∀ n, IsFiniteMeasure (η n)]
    (Λ : Measure (V × V)) [IsFiniteMeasure Λ]
    (hzero : η 0 = 0) (hone : η 1 = 0) (hbalance : occupation η = Λ)
    (F : ∀ n, Set (Fin n → V)) (hFtwo : (η 2).real (F 2) = 0) :
    Summable (fun n : ℕ => ((n : ℝ) - 3) * (η n).real (F n)) ∧
      0 ≤ ∑' n : ℕ, ((n : ℝ) - 3) * (η n).real (F n) ∧
      3 * ∑' n : ℕ, ((n : ℝ) - 3) * (η n).real (F n) ≤
        Λ.real univ / 2 - 3 * cost η + 2 * (η 2).real univ := by
  have hi : Integrable (fun _ : V × V => (1 : ℝ))
      (Measure.sum (fun n => orderOccupation n (η n))) := by
    change Integrable _ (occupation η)
    rw [hbalance]
    exact integrable_const 1
  have hs : Summable (fun n => (orderOccupation n (η n)).real univ) := by
    simpa using hi.summable_integral
  have hc := summable_mass_of_balance η Λ hzero hone hbalance
  have hm : Λ.real univ = ∑' n, (orderOccupation n (η n)).real univ := by
    simpa only [integral_const, smul_eq_mul, mul_one, ← hbalance, occupation] using
      integral_sum_measure hi
  have hle (n : ℕ) :
      0 ≤ ((n : ℝ) - 3) * (η n).real (F n) ∧
        3 * (((n : ℝ) - 3) * (η n).real (F n)) ≤
          (orderOccupation n (η n)).real univ / 2 -
            3 * (η n).real univ +
            (if n = 2 then 2 * (η 2).real univ else 0) := by
    have hsmall (h : η n = 0) (hn : n ≠ 2) :
        0 ≤ ((n : ℝ) - 3) * (η n).real (F n) ∧
          3 * (((n : ℝ) - 3) * (η n).real (F n)) ≤
            (orderOccupation n (η n)).real univ / 2 -
              3 * (η n).real univ +
              (if n = 2 then 2 * (η 2).real univ else 0) := by
      rw [orderOccupation_mass, h]
      simp [hn]
    by_cases hn0 : n = 0
    · subst n
      exact hsmall hzero (by decide)
    by_cases hn1 : n = 1
    · subst n
      exact hsmall hone (by decide)
    by_cases hn2 : n = 2
    · subst n
      rw [hFtwo, orderOccupation_mass]
      norm_num [show Fintype.card (PairIndex 2) = 2 by decide]
      linarith
    have hn : 3 ≤ n := by omega
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hcard : (Fintype.card (PairIndex n) : ℝ) = (n : ℝ) * n - n := by
      rw [card_pairIndex, Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]
    have hquad : 0 ≤ ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
      by_cases h3 : n = 3
      · subst n
        norm_num
      · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
        exact mul_nonneg (by linarith) (by linarith)
    have hF : (η n).real (F n) ≤ (η n).real univ := measureReal_mono (subset_univ _)
    have hF0 : 0 ≤ (η n).real (F n) := measureReal_nonneg
    have ha0 : 0 ≤ (η n).real univ := measureReal_nonneg
    rw [orderOccupation_mass, hcard]
    constructor
    · exact mul_nonneg (by linarith) hF0
    · have h1 := mul_le_mul_of_nonneg_left hF (show 0 ≤ (n : ℝ) - 3 by linarith)
      have h2 := mul_nonneg hquad ha0
      simp only [ite_eq_right hn2]
      nlinarith [h1, h2]
  have htwo : Summable (fun n : ℕ =>
      if n = 2 then 2 * (η 2).real univ else 0) :=
    summable_of_ne_finset_zero (s := {2}) (by intro n hn; simp_all)
  have hR : Summable (fun n => ((orderOccupation n (η n)).real univ / 2 -
      3 * (η n).real univ +
        (if n = 2 then 2 * (η 2).real univ else 0)) / 3) := by
    apply Summable.div_const
    exact ((hs.div_const 2).sub (hc.mul_left 3)).add htwo
  have hsum : Summable (fun n : ℕ => ((n : ℝ) - 3) * (η n).real (F n)) :=
    hR.of_nonneg_of_le (fun n => (hle n).1) (fun n => by linarith [(hle n).2])
  refine ⟨hsum, tsum_nonneg (fun n => (hle n).1), ?_⟩
  have hbound := (hsum.mul_left 3).tsum_le_tsum (fun n => (hle n).2)
    (((hs.div_const 2).sub (hc.mul_left 3)).add htwo)
  rw [((hs.div_const 2).sub (hc.mul_left 3)).tsum_add htwo,
    (hs.div_const 2).tsum_sub (hc.mul_left 3), tsum_div_const,
    tsum_mul_left, tsum_ite_eq] at hbound
  rw [← hm] at hbound
  rw [tsum_mul_left] at hbound
  have hcost : (∑' n, (η n).real univ) = cost η := by
    simp only [cost, measureReal_def]
  rw [hcost] at hbound
  exact hbound
theorem order_two_root_event_null (ρ : Measure (Fin 2 → V))
    (I : Set V) (hI : MeasurableSet I)
    (hzero : orderRootLeaves 2 ρ I = 0) :
    ρ {v | ∃ j : Fin 2, v j ∈ I} = 0 := by
  have hfirst : orderFirstOccupation 2 ρ I = 0 := by
    have h := congrArg (fun σ : Measure V => σ univ) hzero
    rw [orderRootLeaves_mass 2 ρ I hI] at h
    simpa using h
  have hbound : ρ {v | ∃ j : Fin 2, v j ∈ I} ≤
      orderFirstOccupation 2 ρ I := by
    have hcover : {v : Fin 2 → V | ∃ j, v j ∈ I} =
        ⋃ j : Fin 2, {v | v j ∈ I} := by
      ext v
      simp
    rw [hcover]
    have hle := measure_iUnion_le (μ := ρ) (fun j : Fin 2 => {v | v j ∈ I})
    have heq : orderFirstOccupation 2 ρ I =
        ∑ j : Fin 2, ρ {v | v j ∈ I} := by
      rw [orderFirstOccupation, Measure.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro j _
      exact Measure.map_apply (measurable_pi_apply j) hI
    rw [heq]
    simpa only [tsum_fintype] using hle
  rw [hfirst] at hbound
  exact le_antisymm hbound bot_le
end Erdos1017.PhysicalPrimal
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  {i p : S.I} {c d : ℝ}
theorem PrivatePhysicalPrimal.two_mass_le_saturated_stock
    (P : S.PrivatePhysicalPrimal i p c) (q : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hsat : S.IsSaturatedAtomPair p q) :
    (P.laws 2).real univ ≤
      μ.real {x | S.ρ x = p.val} * μ.real {x | S.ρ x = q.val} := by
  have : IsFiniteMeasure (P.laws 2) := P.finite 2
  let Y : Ω × Ω → ℝ := W.moment CappedColor.charge
  let T : Set (Ω × Ω) := {z | Y z = 1}
  let ρ := PhysicalPrimal.orderOccupation 2 (P.laws 2)
  have hρdom : ρ ≤ μ.prod μ := by
    calc
      ρ ≤ PhysicalPrimal.occupation P.laws :=
        Measure.le_sum (fun n => PhysicalPrimal.orderOccupation n (P.laws n)) 2
      _ = PhysicalPrimal.graphDemand μ
          {z | PhysicalRepresentative.adjacency W m z.1 z.2 = true} :=
        P.feasible.2.2.2
      _ ≤ μ.prod μ := Measure.restrict_le_self
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le (μ.prod μ) hρdom
  have hρmass : ρ.real univ = 2 * (P.laws 2).real univ := by
    rw [show ρ = PhysicalPrimal.orderOccupation 2 (P.laws 2) from rfl,
      PhysicalPrimal.orderOccupation_mass]
    norm_num [show Fintype.card (PhysicalPrimal.PairIndex 2) = 2 by decide]
  have hYi : Integrable Y (μ.prod μ) :=
    Integrable.of_bound (chargeKernel_measurable W) 3 (chargeKernel_bound W)
  have hYρ : Integrable Y ρ := hYi.mono_measure hρdom
  have hcharge := (PhysicalPrimal.integral_charge 2 (P.laws 2) Y hYρ).2
  have ht : (∫ v, PhysicalPrimal.charge Y v ∂P.laws 2) =
      (P.laws 2).real univ := by
    have hYeq : Function.uncurry (chargeKernel W) = Y := rfl
    have htight : ∀ᵐ v ∂P.laws 2, PhysicalPrimal.charge Y v = 1 := by
      simpa only [hYeq] using P.tight_original 2
    rw [integral_congr_ae htight]
    simp only [integral_const, smul_eq_mul, mul_one]
  have hslack : (∫ z, 1 - Y z ∂ρ) = 0 := by
    rw [integral_sub (integrable_const 1) hYρ, integral_const, smul_eq_mul,
      mul_one, hρmass]
    change (∫ v, PhysicalPrimal.charge Y v ∂P.laws 2) =
      (∫ z, Y z ∂ρ) / 2 at hcharge
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun z => sub_nonneg.mpr
      ((charge_moment_le_adjacency W z).trans (adjacency_moment_mem W z).2)))
    ((integrable_const 1).sub hYρ)).mp hslack
  have hconull : T =ᵐ[ρ] univ := by
    filter_upwards [hzero] with z hz
    change 1 - Y z = 0 at hz
    exact ⟨fun _ => mem_univ z, fun _ => by
      change Y z = 1
      linarith⟩
  have hρsat : ρ.real univ ≤ (μ.prod μ).real T := by
    rw [measureReal_def, ← measure_congr hconull, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hρdom T)
  have hsatmass := hsat.saturated_mass_eq hW hd hgap hell
  change (μ.prod μ).real T =
    2 * μ.real {x | S.ρ x = p.val} * μ.real {x | S.ρ x = q.val} at hsatmass
  rw [hρmass, hsatmass] at hρsat
  linarith
theorem PrivatePhysicalPrimal.rootExcess_le_with_order_two
    (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H) :
    0 ≤ P.rootExcess ∧
      3 * P.rootExcess ≤ d - 3 * c + 2 * (P.laws 2).real univ := by
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let E : Set (Ω × Ω) :=
    {z | PhysicalRepresentative.adjacency W m z.1 z.2 = true}
  let Λ := PhysicalPrimal.graphDemand μ E
  have hE : MeasurableSet E :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  let : IsFiniteMeasure Λ := by
    change IsFiniteMeasure ((μ.prod μ).restrict E)
    infer_instance
  have hzero : P.laws 0 = 0 := P.feasible.1
  have hone : P.laws 1 = 0 := P.feasible.2.1
  have htwo := P.orderRootLeaves_two_first_eq_zero hW hd hgap hell hhigh
  have hFtwo : (P.laws 2).real
      {v | ∃ j, S.ρ (v j) = i.val} = 0 := by
    have hnull := PhysicalPrimal.order_two_root_event_null (P.laws 2)
      {x | S.ρ x = i.val} (S.hfibers i.val i.property).1 htwo
    have heq : {v : Fin 2 → Ω | ∃ j, S.ρ (v j) = i.val} =
        {v | ∃ j, v j ∈ {x | S.ρ x = i.val}} := by
      ext v
      simp
    rw [measureReal_def, heq, hnull, ENNReal.toReal_zero]
  obtain ⟨_, hnonneg, hbound⟩ :=
    PhysicalPrimal.excess_le_with_order_two P.laws Λ hzero hone
      P.feasible.2.2.2 (fun _ => {v | ∃ j, S.ρ (v j) = i.val}) hFtwo
  have hΛ : Λ.real univ = 2 * d := by
    have hs := (hW.strict_gap_structure hd hgap).strict_support
    have hind : (fun z : Ω × Ω => W.moment CappedColor.adjacency z) =ᵐ[μ.prod μ]
        E.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m hs] with z hz
      rw [hz]
      by_cases hz' : PhysicalRepresentative.adjacency W m z.1 z.2 = true
      · rw [indicator_of_mem (show z ∈ E from hz')]
        simp [hz']
      · rw [indicator_of_notMem (show z ∉ E from hz')]
        simp [hz']
    have hdens := hW.density_eq
    unfold density at hdens
    rw [integral_congr_ae hind, integral_indicator hE, setIntegral_const, smul_eq_mul,
      mul_one] at hdens
    change ((μ.prod μ).restrict E).real univ = 2 * d
    rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [measureReal_def] at hdens
    linarith
  rw [hΛ, P.cost] at hbound
  exact ⟨hnonneg, by
    unfold PrivatePhysicalPrimal.rootExcess
    linarith⟩
theorem PrivatePhysicalPrimal.rootExcess_le_saturated_stock
    (P : S.PrivatePhysicalPrimal i p c) (q : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hsat : S.IsSaturatedAtomPair p q) :
    0 ≤ P.rootExcess ∧
      3 * P.rootExcess ≤ d - 3 * c +
        2 * μ.real {x | S.ρ x = p.val} *
          μ.real {x | S.ρ x = q.val} := by
  have hcount := P.rootExcess_le_with_order_two hW hd hgap hell hhigh
  have hstock := P.two_mass_le_saturated_stock q hW hd hgap hell hsat
  constructor
  · exact hcount.1
  · linarith [hcount.2]
theorem PrivatePhysicalPrimal.rootExcess_lt_pair_floor_reserve
    (P : S.PrivatePhysicalPrimal i p c) (u : S.I) {q : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hsat : S.IsSaturatedAtomPair p u)
    (hq : 0 ≤ q)
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3)) :
    let b := μ.real {x | S.ρ x = p.val}
    let v := μ.real {x | S.ρ x = u.val}
    0 ≤ P.rootExcess ∧
      LowerE2Scalar.pairFloor q < b * v ∧
      3 * P.rootExcess < 2 * (b * v - LowerE2Scalar.pairFloor q) := by
  have hcount := P.rootExcess_le_saturated_stock u hW hd hgap hell hhigh hsat
  have hfloor := LowerE2Scalar.pairFloor_eq_twoHeadValue hq
  rw [← hvalue, ← hdq] at hfloor
  dsimp only
  constructor
  · exact hcount.1
  constructor
  · linarith [hcount.2]
  · linarith [hcount.2]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MiddleE2OffPairScalar
section
noncomputable section
open scoped BigOperators unitInterval
namespace Erdos1017.MiddleE2OffPair
open LowerE2Scalar
def headCap (q : ℝ) : ℝ := (q + 2) * (2 + 13 * q) / (8 * denominator q)
def ratioCap (q : ℝ) : ℝ := 9 * q / (2 * denominator q)
private theorem bernstein_sum_pos (n : ℕ) (c : Fin (n + 1) → ℝ)
    (hc : ∀ i, (1 / 1000000000 : ℝ) ≤ c i) (x : I) :
    0 < ∑ i, c i * bernstein n i x := by
  have hsum : (∑ i : Fin (n + 1), (1 / 1000000000 : ℝ) * bernstein n i x) ≤
      ∑ i : Fin (n + 1), c i * bernstein n i x :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i) bernstein_nonneg)
  rw [← Finset.mul_sum, bernstein.probability, mul_one] at hsum
  exact (by norm_num : (0 : ℝ) < 1 / 1000000000).trans_le hsum
private theorem small_pair_polynomial {q : ℝ} (hq : q ∈ Set.Icc (1 / 10 : ℝ) (4 / 25)) :
    0 < 1000 * pairNumerator q - 144 * denominator q ^ 2 := by
  let x : I := ⟨(50 / 3) * q + (-5 / 3), by constructor <;> nlinarith [hq.1, hq.2]⟩
  have hpos := bernstein_sum_pos 4
    (fun i => ![2055537 / 1250,
      3934818 / 3125,
      13368429 / 15625,
      34105212 / 78125,
      1867536 / 390625] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [pairNumerator, denominator, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
private theorem small_head_polynomial {q : ℝ} (hq : q ∈ Set.Icc (1 / 10 : ℝ) (4 / 25)) :
    0 < 2056 * denominator q - 500 * (q + 2) * (2 + 13 * q) := by
  let x : I := ⟨(50 / 3) * q + (-5 / 3), by constructor <;> nlinarith [hq.1, hq.2]⟩
  have hpos := bernstein_sum_pos 2
    (fun i => ![1269 / 25,
      4482 / 125,
      3096 / 625] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [pairNumerator, denominator, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
private theorem head_polynomial {q : ℝ} (hq : q ∈ Set.Icc (1 / 10 : ℝ) (1 / 5)) :
    0 < 104 * denominator q - 25 * (q + 2) * (2 + 13 * q) := by
  let x : I := ⟨(10) * q + (-1), by constructor <;> nlinarith [hq.1, hq.2]⟩
  have hpos := bernstein_sum_pos 2
    (fun i => ![459 / 100,
      189 / 50,
      19 / 25] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [pairNumerator, denominator, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
private theorem selector_polynomial {q : ℝ} (hq : q ∈ Set.Icc (4 / 25 : ℝ) (1 / 5)) :
    0 < 7500 * q * (1 + 2 * q) * (q + 2) - 2028 * denominator q * (q + 2) +
      1525 * (2 - q) * denominator q := by
  let x : I := ⟨(25) * q + (-4), by constructor <;> nlinarith [hq.1, hq.2]⟩
  have hpos := bernstein_sum_pos 3
    (fun i => ![675558 / 15625,
      510257 / 3125,
      548359 / 1875,
      53937 / 125] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [pairNumerator, denominator, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
private theorem pair_polynomial {q : ℝ} (hq : q ∈ Set.Icc (1 / 10 : ℝ) (19 / 160)) :
    0 < pairNumerator q := by
  let x : I := ⟨(160 / 3) * q + (-16 / 3), by constructor <;> nlinarith [hq.1, hq.2]⟩
  have hpos := bernstein_sum_pos 4
    (fun i => ![4131 / 2000,
      2511 / 1280,
      950589 / 512000,
      14338377 / 8192000,
      215327727 / 131072000] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [pairNumerator, denominator, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
private theorem square_polynomial {q : ℝ} (hq : q ∈ Set.Icc (1 / 10 : ℝ) (19 / 160)) :
    0 < 4 * (q + 2 * q ^ 2) * denominator q * (q + 2) + (2 - q) * pairNumerator q -
      162 * (2 + 3 * q) * q ^ 2 := by
  let x : I := ⟨(160 / 3) * q + (-16 / 3), by constructor <;> nlinarith [hq.1, hq.2]⟩
  have hpos := bernstein_sum_pos 5
    (fun i => ![192213 / 100000,
      2503467 / 1600000,
      30577743 / 25600000,
      332326557 / 409600000,
      2721421233 / 6553600000,
      635941287 / 104857600000] i)
    (by intro i; fin_cases i <;> norm_num) x
  convert hpos using 1
  norm_num [pairNumerator, denominator, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
theorem pair_floor_gt_nine_thousandths {q : ℝ}
    (hq : q ∈ Set.Icc (1 / 10 : ℝ) (4 / 25)) :
    9 / 1000 < pairFloor q := by
  have hR := denominator_pos (show 0 ≤ q by linarith [hq.1])
  have hp := small_pair_polynomial hq
  unfold pairFloor
  apply (lt_div_iff₀ (by positivity)).mpr
  nlinarith
theorem head_cap_lt_small {q : ℝ}
    (hq : q ∈ Set.Icc (1 / 10 : ℝ) (4 / 25)) :
    headCap q < 257 / 500 := by
  have hR := denominator_pos (show 0 ≤ q by linarith [hq.1])
  have hp := small_head_polynomial hq
  unfold headCap
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith
theorem head_cap_lt_thirteen_twenty_fifths {q : ℝ}
    (hq : q ∈ Set.Icc (1 / 10 : ℝ) (1 / 5)) :
    headCap q < 13 / 25 := by
  have hR := denominator_pos (show 0 ≤ q by linarith [hq.1])
  have hp := head_polynomial hq
  unfold headCap
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith
theorem gap_floor_gt_selector_thirteen_fiftieths {q : ℝ}
    (hq : q ∈ Set.Icc (4 / 25 : ℝ) (1 / 5)) :
    169 / 1250 - 61 / 600 * multiplier q < gapFloor q := by
  have hR := denominator_pos (show 0 ≤ q by linarith [hq.1])
  have hq2 : 0 < 2 + q := by linarith [hq.1]
  have hq2' : 0 < q + 2 := by linarith
  have hid : 15000 * denominator q * (q + 2) *
      (gapFloor q - (169 / 1250 - 61 / 600 * multiplier q)) =
      7500 * q * (1 + 2 * q) * (q + 2) - 2028 * denominator q * (q + 2) +
        1525 * (2 - q) * denominator q := by
    unfold gapFloor multiplier
    field_simp
    ring
  have hp := selector_polynomial hq
  rw [← hid] at hp
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity)).mp hp)
theorem pair_floor_pos_cutoff {q : ℝ}
    (hq : q ∈ Set.Icc (1 / 10 : ℝ) (19 / 160)) : 0 < pairFloor q := by
  have hR := denominator_pos (show 0 ≤ q by linarith [hq.1])
  exact div_pos (pair_polynomial hq) (by positivity)
theorem off_pair_square_margin_pos {q : ℝ}
    (hq : q ∈ Set.Icc (1 / 10 : ℝ) (19 / 160)) :
    (2 - multiplier q) * ratioCap q ^ 2 <
      gapFloor q + 2 * multiplier q * pairFloor q := by
  have hR := denominator_pos (show 0 ≤ q by linarith [hq.1])
  have hq2 : 0 < 2 + q := by linarith [hq.1]
  have hq2' : 0 < q + 2 := by linarith
  have hid : 8 * denominator q ^ 2 * (q + 2) *
      (gapFloor q + 2 * multiplier q * pairFloor q -
        (2 - multiplier q) * ratioCap q ^ 2) =
      4 * (q + 2 * q ^ 2) * denominator q * (q + 2) +
        (2 - q) * pairNumerator q - 162 * (2 + 3 * q) * q ^ 2 := by
    unfold gapFloor multiplier pairFloor ratioCap
    field_simp
    ring
  have hp := square_polynomial hq
  rw [← hid] at hp
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity)).mp hp)
theorem selectorEnvelope_le_thirteen_fiftieths {ell A : ℝ}
    (hell : ell ∈ Set.Icc (0 : ℝ) 1)
    (hA : A ∈ Set.Icc (1 / 4 : ℝ) (13 / 50)) :
    ForwardPeak.selectorEnvelope ell A ≤ 169 / 1250 - 61 / 600 * ell := by
  have hcell : A ∈ Set.Icc (1 / ((2 : ℝ) + 2)) (1 / ((2 : ℝ) + 1)) := by
    constructor <;> norm_num <;> linarith [hA.1, hA.2]
  rw [ForwardPeak.selectorEnvelope, Benchmark.splitValue_on_cell 2 hcell]
  norm_num [Benchmark.splitPolynomial]
  have hcoef : 0 ≤ 2 * (A + 13 / 50) + ell * (4 / 3 - 25 / 6 * (A + 13 / 50)) := by
    have hneg : 4 / 3 - 25 / 6 * (A + 13 / 50) ≤ 0 := by linarith [hA.1]
    have hmul := mul_le_mul_of_nonpos_right hell.2 hneg
    nlinarith [hA.2]
  have hprod := mul_nonneg (show 0 ≤ 13 / 50 - A by linarith [hA.2]) hcoef
  nlinarith
theorem private_source_mass_lt_twice_peak {q A u v a gamma : ℝ}
    (hq : q ∈ Set.Icc (1 / 10 : ℝ) (1 / 5))
    (hquarter : 1 / 4 < A) (hhalf : A < 1 / 2)
    (hu : 0 < u) (hv : v < A) (hproduct : pairFloor q < u * v)
    (hhead : u + a < headCap q) (hgamma : gapFloor q < gamma)
    (hselector : gamma ≤ ForwardPeak.selectorEnvelope (multiplier q) A) : a < 2 * A := by
  by_cases hsmall : q ≤ 4 / 25
  · have hqsmall : q ∈ Set.Icc (1 / 10 : ℝ) (4 / 25) := ⟨hq.1, hsmall⟩
    have hp := pair_floor_gt_nine_thousandths hqsmall
    have hh := head_cap_lt_small hqsmall
    have huv := mul_lt_mul_of_pos_left (show v < 1 / 2 by linarith) hu
    nlinarith
  · have hlarge : q ∈ Set.Icc (4 / 25 : ℝ) (1 / 5) := ⟨(lt_of_not_ge hsmall).le, hq.2⟩
    have hfloor := gap_floor_gt_selector_thirteen_fiftieths hlarge
    have hA : 13 / 50 < A := by
      by_contra hn
      have hq2 : 0 < 2 + q := by linarith [hq.1]
      have hell : multiplier q ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith [hq.2]) hq2.le
        · exact (div_le_iff₀ hq2).mpr (by linarith [hq.1])
      have hbound := selectorEnvelope_le_thirteen_fiftieths hell
        ⟨hquarter.le, le_of_not_gt hn⟩
      linarith
    have hh := head_cap_lt_thirteen_twenty_fifths hq
    linarith
end Erdos1017.MiddleE2OffPair
end
end
-- SelectedMiddleOffPairSourceGeometry
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem ae_no_diffuse_pair_to_compulsory_source
    (S : SelectedHighLowStructure W m) (P : Finset S.I) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.reverseCompulsorySource P →
      p ∉ S.reverseAssignmentRelation := by
  let Z := (S.D ×ˢ S.reverseCompulsorySource P) ∩ S.reverseAssignmentRelation
  have hZ : MeasurableSet Z :=
    (S.hD.prod (S.measurableSet_reverseCompulsorySource P)).inter S.measurable_oriented_relations.2
  have hsec := (ae_restrict_iff' S.hpartition.1).mp
    S.ae_reverseRawDiffuse_eq_reverseDiffuseSupply
  have hzero : ∀ᵐ x ∂μ, μ {y | (y, x) ∈ Z} = 0 := by
    filter_upwards [hsec] with x hx
    by_cases hc : x ∈ S.reverseCompulsorySource P
    · have hm : μ.real {y | y ∈ S.D ∧ (y, x) ∈ S.reverseAssignmentRelation} = 0 :=
        (hx hc.1).trans hc.2.1
      have hz : μ {y | y ∈ S.D ∧ (y, x) ∈ S.reverseAssignmentRelation} = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hm |>.resolve_right (measure_ne_top _ _)
      have he : {y | (y, x) ∈ Z} =
          {y | y ∈ S.D ∧ (y, x) ∈ S.reverseAssignmentRelation} := by
        ext y
        simp only [Z, mem_inter_iff, mem_prod, hc, and_true, mem_ofPred_eq]
      rw [he, hz]
    · have he : {y | (y, x) ∈ Z} = ∅ := by
        ext y
        simp only [Z, mem_inter_iff, mem_prod, hc, and_false, false_and,
          mem_ofPred_eq, mem_empty_iff_false]
      rw [he, measure_empty]
  have hswap : (μ.prod μ) (Prod.swap ⁻¹' Z) = 0 :=
    (Measure.measure_prod_null (measurable_swap hZ)).mpr hzero
  have hz : (μ.prod μ) Z = 0 := by
    simpa only [Measure.measurePreserving_swap.measure_preimage hZ.nullMeasurableSet] using hswap
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p hp hD hC hR
  exact hp ⟨⟨hD, hC⟩, hR⟩
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem ae_reverse_pair_to_compulsory_source (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∀ᵐ p ∂μ.prod μ, p.2 ∈ S.reverseCompulsorySource {r} →
      p ∈ S.reverseAssignmentRelation → S.ρ p.1 = r.val := by
  let : Countable S.I := S.hI.to_subtype
  have hrows : ∀ᵐ p ∂μ.prod μ, ∀ u : S.I,
      S.ρ p.1 = u.val → p.2 ∈ S.H →
        (p ∈ S.reverseAssignmentRelation ↔
          p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val) :=
    ae_all_iff.mpr (fun u => S.ae_reverse_fiber_relation_iff_missing u.val u.property
      (hW.moment_mem.mono (fun _ hp => hp.1)))
  have heligible : ∀ᵐ x ∂μ, ∀ u : S.I,
      u ∉ S.eligibleReverseAtom → S.ρ x = u.val → x ∈ S.H :=
    ae_all_iff.mpr (fun u => by
      by_cases hu : u ∈ S.eligibleReverseAtom
      · exact Eventually.of_forall (fun _ h => False.elim (h hu))
      · filter_upwards [(ae_restrict_iff' (S.hfibers u.val u.property).1).mp
          (S.ae_high_of_not_eligibleReverseAtom u hu)] with x hx _ hxu
        exact hx hxu)
  filter_upwards [hrows, Measure.quasiMeasurePreserving_fst.ae heligible,
    S.ae_no_diffuse_pair_to_compulsory_source {r}, S.hrelation] with p hp he hd hz hc hR
  have hnD : p.1 ∉ S.D := fun h => hd h hc hR
  have hU : p.1 ∈ ⋃ u ∈ S.I, {x | S.ρ x = u} := by
    by_contra h
    exact hnD (by rw [S.hDeq]; exact h)
  obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.mp hU
  let v : S.I := ⟨u, hu⟩
  have hv : v ∈ S.eligibleReverseAtom := by
    by_contra hnot
    have hH := he v hnot hpu
    rcases hz hR.1 with h | h
    · exact (not_lt_of_ge h.2.2.le) hR.2
    · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hH h.2.1
  have hmissing := (hp v hpu hc.1).mp hR
  have hvr : v = r := Finset.mem_singleton.mp (hc.2.2.2 v hv hmissing)
  exact hpu.trans (congrArg Subtype.val hvr)
theorem ae_compulsory_fiber_private_row (S : SelectedHighLowStructure W m) (k p : S.I)
    {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∈ S.reverseCompulsorySource {p}) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val then 0 else 1 := by
  have hsrc := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hsource
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsrc,
    ReverseRecovery.singleton_zero_II (S := S) k,
    hswap.ae (ReverseRecovery.singleton_zero_IC (S := S) p hW hd hgap),
    adjacencyKernel_symm W, hW.moment_mem, hW.complementary, S.hcoverage, S.hrelation,
    hswap.ae (S.ae_reverse_pair_to_compulsory_source p hW),
    actualZeroRelation_symm W m S.ρ] with z hC hself hhead hsym hm hc hcover hrel hraw hZsym hk
  have hxC := hC hk
  by_cases hy : S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val
  · rw [ite_eq_left hy]
    rcases hy with hy | hy
    · exact hself hk hy
    · exact hsym.trans (hhead hy hxC)
  · rw [ite_eq_right hy]
    have hpos : 0 < shiftedKernel W m z.1 z.2 := by
      apply lt_of_le_of_ne hm.1
      intro he
      rcases hcover he.symm with ⟨q, _, hxq, hyq⟩ | hZ
      · exact hy (Or.inl (hyq.trans (hxq.symm.trans hk)))
      · rcases hrel hZ with h | h
        · have hR : (z.2, z.1) ∈ S.reverseAssignmentRelation := ⟨hZsym.mp hZ, h.2.2⟩
          exact hy (Or.inr (hraw hxC hR))
        · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hxC.1 h.2.1
    have hz := (mul_eq_zero.mp hc).resolve_right (ne_of_gt hpos)
    change 1 - adjacencyKernel W z.1 z.2 = 0 at hz
    linarith only [hz]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem offpair_whole_row_le {S : SelectedHighLowStructure W m} (r : S.I) (hm : m ≤ 1) :
    ∀ᵐ x ∂μ, r.val x ≤ 1 - m := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → r.val p.2 ≤ 1 - m := by
    filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property] with p hp hIr
    exact (hp hIr) ▸ shiftedKernel_le_one_sub hm p
  obtain ⟨x, hx, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair))
  exact hsection.mono (fun _ hy => hy hx)
private theorem offpair_stationary_row_le_neighborhood
    {S : SelectedHighLowStructure W m} {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) :
    2 * (c - m * d) ≤ (1 - m) * μ.real (S.rootNeighborhood r) := by
  let N := S.rootNeighborhood r
  have hN := S.measurableSet_rootNeighborhood r
  have hf : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hoff : (r.val : Ω → ℝ) =ᵐ[μ.restrict Nᶜ] fun _ => 0 := by
    filter_upwards [ae_restrict_mem hN.compl, ae_restrict_of_ae (S.ae_rootNeighborhood_iff r),
      ae_restrict_of_ae (S.ae_whole_row_nonneg r hW)] with x hx hiff hnonneg
    exact le_antisymm (le_of_not_gt (fun h => hx (hiff.mpr h))) hnonneg
  have hoffint : (∫ x in Nᶜ, (r.val : Ω → ℝ) x ∂μ) = 0 := integral_eq_zero_of_ae hoff
  have hNint : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) = 2 * (c - m * d) := by
    have hpart := integral_add_compl hN hf
    rw [hoffint, add_zero, S.row_integral_of_stationary r hW] at hpart
    exact hpart
  have hm : m ≤ 1 := le_of_lt (lt_trans
    (hW.strict_gap_structure hd hgap).multiplier_neg (by norm_num))
  have hbound : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) ≤
      (∫ x in N, (1 - m : ℝ) ∂μ) :=
    integral_mono_ae hf.integrableOn (integrable_const (1 - m)).integrableOn
      (ae_restrict_of_ae (offpair_whole_row_le (S := S) r hm))
  rw [hNint, setIntegral_const, smul_eq_mul] at hbound
  simpa only [N, mul_comm] using hbound
theorem compulsory_source_head_mass_bound (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    (1 - m) * (S.originalAtomMass r + μ.real (S.reverseCompulsorySource {r})) ≤
      1 - m - 2 * (c - m * d) := by
  let I := {x | S.ρ x = r.val}
  let C := S.reverseCompulsorySource {r}
  let N := S.rootNeighborhood r
  have hC := S.measurableSet_reverseCompulsorySource {r}
  have hN := S.measurableSet_rootNeighborhood r
  have hCN : Disjoint C N := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_le_of_gt hy.2) (S.mem_singleton_compulsorySource_missing r hx).2
  have hdis : Disjoint (I ∪ C) N :=
    disjoint_union_left.mpr ⟨S.rootNeighborhood_disjoint r, hCN⟩
  have hmass : S.originalAtomMass r + μ.real C + μ.real N ≤ 1 := by
    have hb := measureReal_mono (μ := μ) (subset_univ (I ∪ C ∪ N))
    rw [measureReal_union hdis hN,
      measureReal_union (S.disjoint_singleton_fiber_source r) hC, probReal_univ] at hb
    exact hb
  have hrow := offpair_stationary_row_le_neighborhood (S := S) hW hd hgap r
  have hmneg := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hmul := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 1 - m by linarith)
  dsimp only [C, N] at hmul
  nlinarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem offpair_wholeRowDegree_eq_rootNeighborhood
    (S : SelectedHighLowStructure W m) (r : S.I) :
    wholeRowDegree r.val = μ.real (S.rootNeighborhood r) := by
  have hN := S.measurableSet_rootNeighborhood r
  have heq : (fun x => if 0 < (r.val : Ω → ℝ) x then (1 : ℝ) else 0) =ᵐ[μ]
      (S.rootNeighborhood r).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [S.ae_rootNeighborhood_iff r] with x hx
    by_cases hr : 0 < (r.val : Ω → ℝ) x
    · simp [hr, (hx.mpr hr)]
    · simp [hr, (not_iff_not.mpr hx).mpr hr]
  rw [wholeRowDegree, integral_congr_ae heq]
  exact integral_indicator_one hN
theorem compulsory_source_atom_lt_half (S : SelectedHighLowStructure W m) (i r u : S.I)
    (hir : i ≠ r) (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.reverseCompulsorySource {r}) : S.originalAtomMass i < 1 / 2 := by
  have hhigh := hsource.mono (fun _ hx => hx.1)
  have hprivate := S.ae_compulsory_fiber_private_row i r hW hd hgap hsource
  have hdegree := S.private_saturated_other_degree_le i r u hir hW hd hgap
    hell hpair hhigh hprivate
  have hcap : wholeRowDegree u.val ≤ 1 := by
    rw [S.offpair_wholeRowDegree_eq_rootNeighborhood u]
    simpa only [probReal_univ] using measureReal_mono (μ := μ)
      (subset_univ (S.rootNeighborhood u))
  have hrpos : 0 < S.originalAtomMass r :=
    ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top μ _)
  change 2 * S.originalAtomMass i + S.originalAtomMass r ≤ _ at hdegree
  linarith
private theorem offpair_tupleCharge_three {Ω : Type*} (Y : Ω → Ω → ℝ)
    (x y z : Ω) (hsym : ∀ a b, Y a b = Y b a) :
    FiniteArity.tupleCharge Y ![x, y, z] = Y x y + Y x z + Y y z := by
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
    FiniteArity.crossSum, Fin.sum_univ_succ, hsym y x, hsym z x, hsym z y]
  ring
private theorem offpair_ae_any_root_triangle (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.rootNeighborhood r → p.2 ∈ S.rootNeighborhood r →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      S.rootChargeRow r p.1 + S.rootChargeRow r p.2 +
        PhysicalRepresentative.charge W m p.1 p.2 ≤ 1 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hs := hW.strict_gap_structure hd hgap
  have htest := PhysicalRepresentative.full_feasible W hW.full m hs.strict_support
    hW.deterministic 3
  have hroot : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      (A p.1 p.2 = true ↔ p.2 ∈ S.rootNeighborhood r) ∧ Y p.1 p.2 = S.rootChargeRow r p.2 := by
    filter_upwards [S.ae_root_adjacency r hW hd hgap,
      S.ae_root_charge r hW hd hgap] with p ha hy hx
    exact ⟨ha hx, hy hx⟩
  have hsections := FiniteArity.ae_root_sections μ 2 _ htest
  obtain ⟨x, hx, hrow, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hroot)).and
      (ae_restrict_of_ae hsections))
  have hpairTest : ∀ᵐ p ∂μ.prod μ, FiniteArity.TupleClique A ![x, p.1, p.2] →
      FiniteArity.tupleCharge Y ![x, p.1, p.2] ≤ 1 := by
    have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
      (measurePreserving_finTwoArrow μ)
    have hvec (p : Ω × Ω) :
        Fin.cons x ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) = ![x, p.1, p.2] := by
      ext i
      fin_cases i <;> rfl
    filter_upwards [hmp.quasiMeasurePreserving.ae hsection] with p hp
    simpa only [hvec] using hp
  filter_upwards [hpairTest, Measure.quasiMeasurePreserving_fst.ae hrow,
    Measure.quasiMeasurePreserving_snd.ae hrow] with p ht hy hz hp1 hp2 hpA
  have hxy := (hy hx).1.mpr hp1
  have hxz := (hz hx).1.mpr hp2
  have hyx : A p.1 x = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hxy
  have hzx : A p.2 x = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hxz
  have hzy : A p.2 p.1 = true := by simpa [A, PhysicalRepresentative.adjacency_symm] using hpA
  have hclique : FiniteArity.TupleClique A ![x, p.1, p.2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at * <;>
      first | exact hxy | exact hxz | exact hyx | exact hpA | exact hzx | exact hzy
  have hbound := ht hclique
  rw [offpair_tupleCharge_three Y x p.1 p.2 (PhysicalRepresentative.charge_symm W m),
    (hy hx).2, (hz hx).2] at hbound
  exact hbound
private theorem offpair_ae_rootChargeRow_eq_shifted_row_plus
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ, S.rootChargeRow r y = r.val y + m * (if 0 < r.val y then 1 else 0) := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hrows : ∀ᵐ x ∂μ.restrict Ir,
      chargeKernel W x =ᵐ[μ]
        fun y => r.val y + m * (if 0 < r.val y then 1 else 0) :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hs := hW.strict_gap_structure hd hgap
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir →
      PhysicalRepresentative.charge W m p.1 p.2 = S.rootChargeRow r p.2 ∧
      PhysicalRepresentative.charge W m p.1 p.2 = chargeKernel W p.1 p.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hroot hp hIr
    exact ⟨hroot hIr, hp⟩
  have hsections := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x, hxIr, hxrows, hxsection⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIrpos.ne'
      (hrows.and (ae_restrict_of_ae hsections))
  filter_upwards [hxrows, hxsection] with y hy hp
  exact (hp hxIr).1.symm.trans ((hp hxIr).2.trans hy)
private theorem offpair_ae_IQK_triangle_bound
    (S : SelectedHighLowStructure W m) (i p q : S.I) (hiq : i ≠ q)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpq : S.IsSaturatedAtomPair p q)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ z ∂μ.restrict
      ((({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p) ∩ S.rootNeighborhood q),
      (q.val : Ω → ℝ) z ≤ (1 - m - S.headPairing i q) - 2 * m - (i.val : Ω → ℝ) z := by
  let I := {x | S.ρ x = i.val}
  let Q := {x | S.ρ x = q.val}
  let K := ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p
  let Z := K ∩ S.rootNeighborhood q
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hQ : MeasurableSet Q := (S.hfibers q.val q.property).1
  have hZ : MeasurableSet Z :=
    (((S.hfibers i.val i.property).1.union (S.hfibers p.val p.property).1).compl.diff
      (S.measurableSet_rootNeighborhood p)).inter (S.measurableSet_rootNeighborhood q)
  have hNiQ : ∀ᵐ y ∂μ.restrict Q, y ∈ S.rootNeighborhood i := by
    filter_upwards [ae_restrict_of_ae (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate),
      ae_restrict_mem hQ] with y hy hqy
    apply hy.mpr
    exact ⟨(fun he => hiq (Subtype.ext (he.symm.trans hqy))),
      fun he => hpq.1 (Subtype.ext (he.symm.trans hqy))⟩
  have hiQ : (i.val : Ω → ℝ) =ᵐ[μ.restrict Q] (fun _ => S.headPairing i q) := by
    obtain ⟨a, _, hia, _, _⟩ := KernelOperator.exists_whole_row_cross_block
      (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ i.val q.val
      (S.hfibers i.val i.property).2.1 (S.hfibers q.val q.property).2.1
      (S.hfibers i.val i.property).2.2.2 (S.hfibers q.val q.property).2.2.2
      (shiftedKernel_measurable W m) (adjacencyKernel_measurable W) (chargeKernel_measurable W)
      ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) hW.moment_mem
    have hhead : S.headPairing i q = a := by
      change ⟪shiftedOperator W m (S.normalizedHead i), S.normalizedHead q⟫ = a
      rw [S.operator_normalizedHead i, real_inner_comm]
      exact KernelOperator.normalizedSetL2_inner_of_constant Q hQ
        (S.hfibers q.val q.property).2.1 i.val a hia
    exact hia.mono (fun _ h => h.trans hhead.symm)
  have hYiQ : ∀ᵐ y ∂μ.restrict Q, S.rootChargeRow i y = S.headPairing i q + m := by
    filter_upwards [hNiQ, hiQ, ae_restrict_of_ae
      (S.offpair_ae_rootChargeRow_eq_shifted_row_plus i hW hd hgap)] with y hn hM hY
    rw [hY, ite_eq_left hn.2, hM]
    ring
  have htest := S.offpair_ae_any_root_triangle i hW hd hgap
  obtain ⟨y, hyQ, hytest, hyadj, hycharge, hyNi, hyvalue⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (S.hfibers q.val q.property).2.1.ne'
      ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod htest)).and
        ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (S.ae_root_adjacency q hW hd hgap))).and
          ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (S.ae_root_charge q hW hd hgap))).and
            (hNiQ.and hYiQ))))
  filter_upwards [ae_restrict_of_ae hytest, ae_restrict_of_ae hyadj,
    ae_restrict_of_ae hycharge,
    ae_restrict_of_ae (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate),
    ae_restrict_of_ae (S.offpair_ae_rootChargeRow_eq_shifted_row_plus i hW hd hgap),
    ae_restrict_of_ae (S.offpair_ae_rootChargeRow_eq_shifted_row_plus q hW hd hgap),
    ae_restrict_mem hZ] with z ht ha hY hn hYi hYq hz
  have hzNi : z ∈ S.rootNeighborhood i := hn.mpr (by
    have hzV := hz.1.1
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hzV
    exact hzV)
  have hadj := (ha hyQ).mpr hz.2
  have hbound := ht hyNi hzNi hadj
  rw [hyvalue, hY hyQ, hYi, hYq, ite_eq_left hzNi.2, ite_eq_left hz.2.2] at hbound
  linarith only [hbound]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem offpair_q_row_on_I
    (S : SelectedHighLowStructure W m) (i q : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    (q.val : Ω → ℝ) =ᵐ[μ.restrict {x | S.ρ x = i.val}]
      (fun _ => S.headPairing i q) := by
  let I := {x | S.ρ x = i.val}
  let Q := {x | S.ρ x = q.val}
  have hQ : MeasurableSet Q := (S.hfibers q.val q.property).1
  obtain ⟨a, _, hia, hqa, _⟩ := KernelOperator.exists_whole_row_cross_block
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ i.val q.val
    (S.hfibers i.val i.property).2.1 (S.hfibers q.val q.property).2.1
    (S.hfibers i.val i.property).2.2.2 (S.hfibers q.val q.property).2.2.2
    (shiftedKernel_measurable W m) (adjacencyKernel_measurable W) (chargeKernel_measurable W)
    ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) hW.moment_mem
  have hhead : S.headPairing i q = a := by
    change ⟪shiftedOperator W m (S.normalizedHead i), S.normalizedHead q⟫ = a
    rw [S.operator_normalizedHead i, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant Q hQ
      (S.hfibers q.val q.property).2.1 i.val a hia
  exact hqa.mono (fun _ h => h.trans hhead.symm)
private theorem ae_compulsory_source_in_other_neighborhood
    {S : SelectedHighLowStructure W m} {r u : S.I} (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {r}), x ∈ S.rootNeighborhood u := by
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
    (hpair.symm.high_head_null hW hd hgap hell)),
    ae_restrict_mem (S.measurableSet_reverseCompulsorySource {r})] with x hx hC
  have hne : S.ρ x ≠ u.val := fun hu => hx ⟨hu, hC.1⟩
  refine ⟨hne, lt_of_not_ge ?_⟩
  intro hle
  have hu := hC.2.2.2 u (hpair.symm.head_eligibleReverseAtom hW hd hgap hell) ⟨hne, hle⟩
  exact hpair.1 (Finset.mem_singleton.mp hu).symm
theorem compulsory_source_deficit_bounds (S : SelectedHighLowStructure W m) (i r u : S.I)
    (hir : i ≠ r) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.reverseCompulsorySource {r}) :
    let e := 1 - m - S.headPairing i u
    0 < e ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, 1 - S.rootChargeRow u x = e) ∧
      (∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {r} \ {x | S.ρ x = i.val}),
        max (1 + m - e) 0 ≤ 1 - S.rootChargeRow u x) := by
  let I := {x | S.ρ x = i.val}
  let C := S.reverseCompulsorySource {r}
  let K := ((I ∪ {x | S.ρ x = r.val})ᶜ \ S.rootNeighborhood r)
  let Z := K ∩ S.rootNeighborhood u
  let e := 1 - m - S.headPairing i u
  have hI := (S.hfibers i.val i.property).1
  have hC := S.measurableSet_reverseCompulsorySource {r}
  have hZ : MeasurableSet Z :=
    ((hI.union (S.hfibers r.val r.property).1).compl.diff
      (S.measurableSet_rootNeighborhood r)).inter (S.measurableSet_rootNeighborhood u)
  have hhigh := hsource.mono (fun _ hx => hx.1)
  have hprivate := S.ae_compulsory_fiber_private_row i r hW hd hgap hsource
  have hgeom := S.private_saturated_bill_geometry i r u hir hW hd hgap hell
    hpair hhigh hprivate
  have hNu := ae_compulsory_source_in_other_neighborhood hpair hW hd hgap hell
  have hNu' := (ae_restrict_iff' hC).mp hNu
  have hrow := S.offpair_ae_rootChargeRow_eq_shifted_row_plus u hW hd hgap
  refine ⟨hgeom.1, ?_, ?_⟩
  · filter_upwards [hsource, ae_restrict_of_ae hNu',
      S.offpair_q_row_on_I i u hW, ae_restrict_of_ae hrow] with x hx hn hv hY
    rw [hY, ite_eq_left (hn hx).2, hv]
    ring
  · have htri := (ae_restrict_iff' hZ).mp
      (S.offpair_ae_IQK_triangle_bound i r u hiu hW hd hgap hpair hprivate)
    filter_upwards [ae_restrict_of_ae htri, ae_restrict_of_ae hNu',
      ae_restrict_of_ae hrow, ae_restrict_of_ae (S.ae_whole_row_nonneg i hW),
      ae_restrict_mem (hC.diff hI)] with x ht hn hY hi hx
    have hxr := S.mem_singleton_compulsorySource_missing r hx.1
    have hxZ : x ∈ Z := ⟨⟨by
        intro h
        exact h.elim hx.2 hxr.1,
      fun h => not_le_of_gt h.2 hxr.2⟩, hn hx.1⟩
    have hb := ht hxZ
    have hYbound := (S.rootChargeRow_mem_Icc u x).2
    rw [hY, ite_eq_left (hn hx.1).2] at hYbound ⊢
    apply max_le
    · linarith
    · linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem source_integral_strict (I C : Set Ω) (hI : MeasurableSet I)
    (hC : MeasurableSet C) (hIC : ∀ᵐ x ∂μ, x ∈ I → x ∈ C)
    (f : Ω → ℝ) (hf : Integrable f μ) (delta e : ℝ)
    (hdelta : 0 < delta) (he : 0 < e) (hmass : μ.real C < 2 * μ.real I)
    (hfi : ∀ᵐ x ∂μ.restrict I, f x = e)
    (hfj : ∀ᵐ x ∂μ.restrict (C \ I), max (delta - e) 0 ≤ f x) :
    delta * (μ.real C - μ.real I) < ∫ x in C, f x ∂μ := by
  have hsubset : I ∩ C =ᵐ[μ] I := by
    filter_upwards [hIC] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, hx h⟩⟩
  have hunion : C ∪ I =ᵐ[μ] C := by
    filter_upwards [hIC] with x hx
    exact ⟨fun h => h.elim id hx, Or.inl⟩
  have hJmass : μ.real (C \ I) = μ.real C - μ.real I := by
    rw [measureReal_sdiff' hI, measureReal_congr hunion]
  have hIint : (∫ x in I, f x ∂μ) = e * μ.real I := by
    rw [integral_congr_ae hfi, setIntegral_const, smul_eq_mul]
    ring
  have hJint : max (delta - e) 0 * μ.real (C \ I) ≤ ∫ x in C \ I, f x ∂μ := by
    have hb := integral_mono_ae (integrable_const (max (delta - e) 0)).integrableOn
      hf.integrableOn hfj
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hb
  have hpart : (∫ x in C, f x ∂μ) = (∫ x in I, f x ∂μ) + ∫ x in C \ I, f x ∂μ := by
    have heq : (I ∩ C) ∪ (C \ I) = C := by ext x; simp; tauto
    rw [← heq, setIntegral_union (show Disjoint (I ∩ C) (C \ I) from disjoint_left.mpr (fun x hx hy => hy.2 hx.1))
      (hC.diff hI) hf.integrableOn hf.integrableOn,
      Measure.restrict_congr_set hsubset]
    congr 1
    rw [heq]
  rw [hJmass] at hJint
  rw [hIint] at hpart
  have hj : 0 ≤ μ.real C - μ.real I := by rw [← hJmass]; positivity
  by_cases hed : e ≤ delta
  · rw [max_eq_left (sub_nonneg.mpr hed)] at hJint
    have hpos := mul_pos (show 0 < 2 * μ.real I - μ.real C by linarith) he
    nlinarith
  · rw [max_eq_right (by linarith : delta - e ≤ 0), zero_mul] at hJint
    have hpos := mul_pos hdelta (show 0 < 2 * μ.real I - μ.real C by linarith)
    have hmul := mul_le_mul_of_nonneg_right (le_of_not_ge hed)
      (show 0 ≤ μ.real I from measureReal_nonneg)
    nlinarith
theorem compulsory_source_deficit_strict (S : SelectedHighLowStructure W m) (i r u : S.I)
    (hir : i ≠ r) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.reverseCompulsorySource {r})
    (hmass : μ.real (S.reverseCompulsorySource {r}) < 2 * S.originalAtomMass i) :
    (1 + m) * (μ.real (S.reverseCompulsorySource {r}) - S.originalAtomMass i) <
      ∫ x in S.reverseCompulsorySource {r}, 1 - S.rootChargeRow u x ∂μ := by
  obtain ⟨he, hfi, hfj⟩ :=
    S.compulsory_source_deficit_bounds i r u hir hiu hpair hW hd hgap hell hsource
  have hf : Integrable (S.rootChargeRow u) μ := by
    apply Integrable.of_bound (S.measurable_rootChargeRow u).aestronglyMeasurable 3
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(S.rootChargeRow_mem_Icc u x).1,
      (S.rootChargeRow_mem_Icc u x).2.trans (by norm_num)⟩
  exact source_integral_strict _ _ (S.hfibers i.val i.property).1
    (S.measurableSet_reverseCompulsorySource {r})
    ((ae_restrict_iff' (S.hfibers i.val i.property).1).mp hsource)
    _ ((integrable_const 1).sub hf) (1 + m) _ (by linarith) he hmass hfi hfj
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem source_head_degree_mass_le_one (S : SelectedHighLowStructure W m) (r : S.I) :
    S.originalAtomMass r + μ.real (S.reverseCompulsorySource {r}) +
      wholeRowDegree r.val ≤ 1 := by
  let I := {x | S.ρ x = r.val}
  let C := S.reverseCompulsorySource {r}
  let N := S.rootNeighborhood r
  have hC := S.measurableSet_reverseCompulsorySource {r}
  have hN := S.measurableSet_rootNeighborhood r
  have hCN : Disjoint C N := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_le_of_gt hy.2) (S.mem_singleton_compulsorySource_missing r hx).2
  have hdis : Disjoint (I ∪ C) N :=
    disjoint_union_left.mpr ⟨S.rootNeighborhood_disjoint r, hCN⟩
  have hb := measureReal_mono (μ := μ) (subset_univ (I ∪ C ∪ N))
  rw [measureReal_union hdis hN,
    measureReal_union (S.disjoint_singleton_fiber_source r) hC, probReal_univ] at hb
  rw [S.offpair_wholeRowDegree_eq_rootNeighborhood r]
  exact hb
theorem compulsory_source_atom_lt_score_ratio (S : SelectedHighLowStructure W m) (i r u : S.I)
    (hir : i ≠ r) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.reverseCompulsorySource {r})
    (hmass : μ.real (S.reverseCompulsorySource {r}) < 2 * S.originalAtomMass i) :
    S.originalAtomMass i < (1 - m - 2 * (2 * (c - m * d))) / (1 + m) := by
  let Ir := {x | S.ρ x = r.val}
  let Iu := {x | S.ρ x = u.val}
  let C := S.reverseCompulsorySource {r}
  let D := S.reverseCompulsorySource {u}
  let O := (Ir ∪ Iu ∪ C ∪ D)ᶜ
  have hIr := (S.hfibers r.val r.property).1
  have hIu := (S.hfibers u.val u.property).1
  have hC := S.measurableSet_reverseCompulsorySource {r}
  have hD := S.measurableSet_reverseCompulsorySource {u}
  have hmassO : 1 - S.originalAtomMass r - S.originalAtomMass u - μ.real C - μ.real D ≤
      μ.real O := by
    have h1 := measureReal_union_le (μ := μ) Ir Iu
    have h2 := measureReal_union_le (μ := μ) (Ir ∪ Iu) C
    have h3 := measureReal_union_le (μ := μ) (Ir ∪ Iu ∪ C) D
    have he : μ.real O = 1 - μ.real (Ir ∪ Iu ∪ C ∪ D) := by
      rw [measureReal_compl (((hIr.union hIu).union hC).union hD), probReal_univ]
    change 1 - μ.real Ir - μ.real Iu - μ.real C - μ.real D ≤ μ.real O
    linarith
  have hbudget := hpair.entire_source_score_budget hW hd hgap hell
  have hstrict := S.compulsory_source_deficit_strict i r u hir hiu hpair hW hd hgap
    hell hsource hmass
  have hnonneg : 0 ≤ ∫ x in D, 1 - S.rootChargeRow r x ∂μ :=
    integral_nonneg (fun x => sub_nonneg.mpr (S.rootChargeRow_mem_Icc r x).2)
  have hscaled := mul_le_mul_of_nonneg_left hmassO (show 0 ≤ 1 + m by linarith)
  have hdegree := S.private_saturated_other_degree_le i r u hir hW hd hgap hell hpair
    (hsource.mono (fun _ hx => hx.1)) (S.ae_compulsory_fiber_private_row i r hW hd hgap hsource)
  have hcap := S.source_head_degree_mass_le_one u
  change 2 * S.originalAtomMass i + S.originalAtomMass r ≤ _ at hdegree
  have hmass : S.originalAtomMass i ≤
      1 - S.originalAtomMass r - S.originalAtomMass u - S.originalAtomMass i - μ.real D := by
    dsimp only [D]
    linarith
  have hscaled' := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 1 + m by linarith)
  apply (lt_div_iff₀ (by linarith)).mpr
  dsimp only [Ir, Iu, C, D, O] at hscaled hscaled' hnonneg
  nlinarith only [hscaled, hscaled', hnonneg, hstrict, hbudget]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleOffPairDominance
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical BigOperators
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem integral_saturated_score_deficit (S : SelectedHighLowStructure W m) (r u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    (∫ x, 1 - m - r.val x - u.val x ∂μ) =
      1 - m - 2 * (2 * (c - m * d)) := by
  have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
  have hfirst := integral_sub ((integrable_const (1 - m)).sub hr) hu
  have hsecond := integral_sub (integrable_const (1 - m)) hr
  simp only [Pi.sub_apply] at hfirst hsecond
  rw [hfirst, hsecond, S.row_integral_of_stationary r hW,
    S.row_integral_of_stationary u hW]
  simp
  ring
theorem IsSaturatedAtomPair.off_source_atom_mass_le_score_ratio
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) (i : S.I) (hir : i ≠ r) (hiu : i ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hr : ¬S.fiberCompulsoryPredicate i {r})
    (hu : ¬S.fiberCompulsoryPredicate i {u}) :
    S.originalAtomMass i ≤ (1 - m - 2 * (2 * (c - m * d))) / (1 + m) := by
  let I := {x | S.ρ x = i.val}
  let O := ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val} ∪
    S.reverseCompulsorySource {r} ∪ S.reverseCompulsorySource {u})ᶜ
  let f : Ω → ℝ := fun x => 1 - m - r.val x - u.val x
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hO : MeasurableSet O := (((S.hfibers r.val r.property).1.union
    (S.hfibers u.val u.property).1).union
      (S.measurableSet_reverseCompulsorySource {r}) |>.union
        (S.measurableSet_reverseCompulsorySource {u})).compl
  have hIO : ∀ᵐ x ∂μ.restrict I, x ∈ O := by
    filter_upwards [S.ae_compulsorySource_iff_fiberPredicate i {r} hW,
      S.ae_compulsorySource_iff_fiberPredicate i {u} hW, ae_restrict_mem hI]
      with x hxr hxu hxi
    have hnr : S.ρ x ≠ r.val := fun h => hir (Subtype.ext (hxi.symm.trans h))
    have hnu : S.ρ x ≠ u.val := fun h => hiu (Subtype.ext (hxi.symm.trans h))
    exact fun h => h.elim (fun h => h.elim (fun h => h.elim hnr hnu)
      (fun h => hr (hxr.mp h))) (fun h => hu (hxu.mp h))
  have hfloor := (ae_restrict_iff' hO).mp
    (hpair.ae_entire_source_score_floor hW hd hgap hell)
  have hIraw := (ae_restrict_iff' hI).mp hIO
  have hnonneg := S.ae_saturated_head_score_le hW hd hgap hell r u hpair.1 hpair.2
  have hpoint : ∀ᵐ x ∂μ, I.indicator (fun _ => 1 + m) x ≤ f x := by
    filter_upwards [hIraw, hfloor, hnonneg] with x hx hf hn
    by_cases hi : x ∈ I
    · simpa only [indicator_of_mem hi] using hf (hx hi)
    · simp only [indicator_of_notMem hi]
      dsimp only [f]
      linarith
  have hrint : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have huint : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
  have hfint : Integrable f μ := ((integrable_const (1 - m)).sub hrint).sub huint
  have hb := integral_mono_ae ((integrable_const (1 + m)).indicator hI) hfint hpoint
  rw [integral_indicator hI, setIntegral_const, smul_eq_mul] at hb
  change S.originalAtomMass i * (1 + m) ≤ ∫ x, 1 - m - r.val x - u.val x ∂μ at hb
  rw [S.integral_saturated_score_deficit r u hW] at hb
  exact (le_div_iff₀ (by linarith)).mpr hb
theorem IsSaturatedAtomPair.middle_e2_score_ratio_bounds
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    0 < (1 - m - 2 * (2 * (c - m * d))) / (1 + m) ∧
      (1 - m - 2 * (2 * (c - m * d))) / (1 + m) < MiddleE2OffPair.ratioCap q ∧
      MiddleE2OffPair.ratioCap q < 1 / 2 := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_general_contact_parameters
    hq' hdq hvalue hderiv hgap hglobal
  have hdelta : 0 < 1 + m := by linarith [hell.2]
  have hR := LowerE2Scalar.denominator_pos hq'.1.le
  have hq2 : 0 < 2 + q := by linarith [hq.1]
  have hid : (1 - LowerE2Scalar.multiplier q) * MiddleE2OffPair.ratioCap q =
      1 - LowerE2Scalar.multiplier q - 2 * LowerE2Scalar.gapFloor q := by
    unfold MiddleE2OffPair.ratioCap LowerE2Scalar.multiplier LowerE2Scalar.gapFloor
    field_simp
    unfold LowerE2Scalar.denominator
    ring
  have hratio : (1 - m - 2 * (2 * (c - m * d))) / (1 + m) <
      MiddleE2OffPair.ratioCap q := by
    apply (div_lt_iff₀ hdelta).mpr
    rw [← neg_eq_iff_eq_neg.mpr hm] at hid
    nlinarith only [hid, hgamma]
  refine ⟨div_pos (hpair.gap_pos hW hd hgap hell.2) hdelta, hratio, ?_⟩
  unfold MiddleE2OffPair.ratioCap
  apply (div_lt_iff₀ (by positivity)).mpr
  unfold LowerE2Scalar.denominator
  have hsq : 0 < (1 - q) ^ 2 := sq_pos_of_pos (by linarith [hq.2])
  nlinarith
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem middle_e2_high_common_peak_quarter (S : SelectedHighLowStructure W m) (i : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H) :
    1 / 4 < S.originalAtomMass i := by
  by_cases hlow : q < 2 / 15
  · obtain ⟨hDelta, j, _, _, hj, _, _, _, halt⟩ :=
      S.exists_original_e2_peak_quarter_or_universal hW ⟨by linarith [hq.1], hlow⟩
        hdq hgap hglobal
    have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
    subst j
    rcases halt with huniv | hquarter
    · exfalso
      have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) :=
        ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
      have hmoment : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
          adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1 := by
        filter_upwards [huniv, PhysicalRepresentative.adjacency_moment_ae_eq W m
          (hW.strict_gap_structure hd hgap).strict_support] with p hu hp hi
        change adjacencyKernel W p.1 p.2 = _ at hp
        rw [hp]
        by_cases he : S.ρ p.2 = i.val
        · simp [he, not_iff_not.mpr (hu hi)]
        · simp [he, (hu hi).mpr he]
      have hN := S.universal_atom_neutral i hW hd hgap hmoment
      obtain ⟨x, _, hxH, hxN⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        (S.hfibers i.val i.property).2.1.ne' (hhigh.and hN)
      exact disjoint_left.mp S.hpartition.2.2.2.2.2.1 hxH hxN
    · exact hquarter
  · obtain ⟨hDelta, j, hquarter, _, hj, _, _, _, _⟩ :=
      S.exists_original_forward_quarter_peak hW ⟨le_of_not_gt hlow, hq.2⟩ hdq hgap hglobal
    have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
    simpa only [hji] using hquarter
theorem middle_e2_compulsory_source_mass_lt_twice_peak
    (S : SelectedHighLowStructure W m) (i r u : S.I) (hir : i ≠ r) (hiu : i ≠ u)
    (hpair : S.IsSaturatedAtomPair r u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.reverseCompulsorySource {r}) :
    μ.real (S.reverseCompulsorySource {r}) < 2 * S.originalAtomMass i := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_general_contact_parameters
    hq' hdq hvalue hderiv hgap hglobal
  obtain ⟨hDelta, j, _, _, hj, hlargest, _, _, hselector⟩ :=
    S.exists_original_forward_selector_envelope hW hd hgap hell.2
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  have hquarter := S.middle_e2_high_common_peak_quarter i hW hq hdq hgap hglobal hpeak
    (hsource.mono (fun _ hx => hx.1))
  have hhalf := S.compulsory_source_atom_lt_half i r u hir hpair hW hd hgap hell.2 hsource
  have hrpos : 0 < S.originalAtomMass r :=
    ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top μ _)
  have hprod := hpair.capacity_lower_bound hW hd hgap hell.2
  have hpairEq := LowerE2Scalar.pairFloor_eq_twoHeadValue hq'.1.le
  rw [← hvalue, ← hdq] at hpairEq
  have hproduct : LowerE2Scalar.pairFloor q < S.originalAtomMass r * S.originalAtomMass u := by
    change (3 * c - d) / 2 ≤ S.originalAtomMass r * S.originalAtomMass u at hprod
    linarith
  have hhead := S.compulsory_source_head_mass_bound r hW hd hgap
  have hR := LowerE2Scalar.denominator_pos hq'.1.le
  have hq2 : 0 < 2 + q := by linarith [hq.1]
  have hid : (1 + LowerE2Scalar.multiplier q) * MiddleE2OffPair.headCap q =
      1 - LowerE2Scalar.gapFloor q := by
    unfold MiddleE2OffPair.headCap LowerE2Scalar.multiplier LowerE2Scalar.gapFloor
    field_simp
    unfold LowerE2Scalar.denominator
    ring
  have hhead' : S.originalAtomMass r + μ.real (S.reverseCompulsorySource {r}) <
      MiddleE2OffPair.headCap q := by
    rw [← neg_eq_iff_eq_neg.mpr hm] at hid
    have hpos : 0 < 1 - m := by linarith [hell.1]
    apply (mul_lt_mul_iff_right₀ hpos).mp
    nlinarith only [hhead, hid, hgamma]
  have hme : -m = LowerE2Scalar.multiplier q := by linarith
  rw [hme] at hselector
  exact MiddleE2OffPair.private_source_mass_lt_twice_peak hq hquarter hhalf hrpos
    (hlargest u hiu.symm) hproduct hhead' hgamma hselector
theorem middle_e2_compulsory_peak_lt_score_ratio
    (S : SelectedHighLowStructure W m) (i r u : S.I) (hir : i ≠ r) (hiu : i ≠ u)
    (hpair : S.IsSaturatedAtomPair r u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.reverseCompulsorySource {r}) :
    S.originalAtomMass i < (1 - m - 2 * (2 * (c - m * d))) / (1 + m) := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  have hell := (hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal).2.1.2
  exact S.compulsory_source_atom_lt_score_ratio i r u hir hiu hpair hW hd hgap hell hsource
    (S.middle_e2_compulsory_source_mass_lt_twice_peak i r u hir hiu hpair
      hW hq hdq hvalue hderiv hgap hglobal hpeak hsource)
theorem middle_e2_off_pair_peak_bounds (S : SelectedHighLowStructure W m)
    (i r u : S.I) (hir : i ≠ r) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair r u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i) :
    S.originalAtomMass i ≤ (1 - m - 2 * (2 * (c - m * d))) / (1 + m) ∧
      (1 - m - 2 * (2 * (c - m * d))) / (1 + m) < MiddleE2OffPair.ratioCap q := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  have hell := (hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal).2.1.2
  refine ⟨?_, (hpair.middle_e2_score_ratio_bounds hW hq hdq hvalue hderiv hgap hglobal).2.1⟩
  by_cases hr : S.fiberCompulsoryPredicate i {r}
  · have hsource := (S.ae_compulsorySource_iff_fiberPredicate i {r} hW).mono
      (fun _ hx => hx.mpr hr)
    have hmass := S.middle_e2_compulsory_source_mass_lt_twice_peak i r u hir hiu hpair
      hW hq hdq hvalue hderiv hgap hglobal hpeak hsource
    exact (S.compulsory_source_atom_lt_score_ratio i r u hir hiu hpair hW hd hgap
      hell hsource hmass).le
  · by_cases hu : S.fiberCompulsoryPredicate i {u}
    · have hsource := (S.ae_compulsorySource_iff_fiberPredicate i {u} hW).mono
        (fun _ hx => hx.mpr hu)
      have hmass := S.middle_e2_compulsory_source_mass_lt_twice_peak i u r hiu hir hpair.symm
        hW hq hdq hvalue hderiv hgap hglobal hpeak hsource
      exact (S.compulsory_source_atom_lt_score_ratio i u r hiu hir hpair.symm hW hd hgap
        hell hsource hmass).le
    · exact hpair.off_source_atom_mass_le_score_ratio i hir hiu hW hd hgap hell hr hu
theorem middle_e2_common_peak_mem_saturated_pair (S : SelectedHighLowStructure W m)
    (i r u : S.I) (hpair : S.IsSaturatedAtomPair r u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 10 : ℝ) (19 / 160))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i) : i = r ∨ i = u := by
  by_contra hn
  push Not at hn
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hqmid : q ∈ Icc (1 / 10 : ℝ) (1 / 5) := ⟨hq.1, by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_general_contact_parameters
    hq' hdq hvalue hderiv hgap hglobal
  obtain ⟨hDelta, j, _, _, hj, _, hreserve, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  have hcap := S.middle_e2_off_pair_peak_bounds i r u hn.1 hn.2 hpair
    hW hqmid hdq hvalue hderiv hgap hglobal hpeak
  have hAcap := lt_of_le_of_lt hcap.1 hcap.2
  let _ : Countable S.I := S.hI.to_subtype
  have hfinite := Summable.sum_le_tsum (s := {i, r, u})
    (fun k _ => sq_nonneg (S.originalAtomMass k)) S.originalAtomMass_sq_summable
  have hnot : i ∉ ({r, u} : Finset S.I) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hn
  have hQ : (S.originalAtomMass i) ^ 2 + (S.originalAtomMass r) ^ 2 +
      (S.originalAtomMass u) ^ 2 ≤ ∑' k, (S.originalAtomMass k) ^ 2 := by
    simpa only [Finset.sum_insert hnot, Finset.sum_pair hpair.1, add_assoc] using hfinite
  have hQscaled := mul_le_mul_of_nonneg_left hQ (show 0 ≤ -m by linarith [hell.1])
  have hcapacity := hpair.capacity_lower_bound hW hd hgap hell.2
  change (3 * c - d) / 2 ≤ S.originalAtomMass r * S.originalAtomMass u at hcapacity
  have hpairEq := LowerE2Scalar.pairFloor_eq_twoHeadValue hq'.1.le
  rw [← hvalue, ← hdq] at hpairEq
  have hp : LowerE2Scalar.pairFloor q < S.originalAtomMass r * S.originalAtomMass u := by
    linarith
  have hpscaled := mul_lt_mul_of_pos_left hp (show 0 < 2 * (-m) by linarith [hell.1])
  have hsq := sq_nonneg (S.originalAtomMass r - S.originalAtomMass u)
  have hsqscaled := mul_nonneg (show 0 ≤ -m by linarith [hell.1]) hsq
  have hA0 : 0 ≤ S.originalAtomMass i := measureReal_nonneg
  have hAcap2 : (S.originalAtomMass i) ^ 2 < (MiddleE2OffPair.ratioCap q) ^ 2 := by
    nlinarith
  have hscaled := mul_lt_mul_of_pos_left hAcap2 (show 0 < 2 + m by linarith [hell.2])
  have hmargin := MiddleE2OffPair.off_pair_square_margin_pos hq
  rw [← neg_eq_iff_eq_neg.mpr hm] at hmargin
  nlinarith only [hreserve, hQscaled, hpscaled, hsqscaled, hscaled, hmargin, hgamma]
theorem middle_e2_common_peak_universal_cutoff (S : SelectedHighLowStructure W m)
    (i : S.I) {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 10 : ℝ) (19 / 160))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i) :
    (∃ r : S.I, S.IsSaturatedAtomPair i r) ∧
      ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
        (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔ S.ρ p.2 ≠ i.val) := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  have hell := (hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal).2.1.2
  have hpairEq := LowerE2Scalar.pairFloor_eq_twoHeadValue hq'.1.le
  rw [← hvalue, ← hdq] at hpairEq
  have hp := MiddleE2OffPair.pair_floor_pos_cutoff hq
  obtain ⟨r, u, hpair, _⟩ := S.exists_saturated_atom_pair_with_capacity hW hd hgap hell
    (by linarith)
  have hhead : ∃ j : S.I, S.IsSaturatedAtomPair i j := by
    rcases S.middle_e2_common_peak_mem_saturated_pair i r u hpair hW hq hdq hvalue hderiv
      hgap hglobal hpeak with hir | hiu
    · exact ⟨u, hir ▸ hpair⟩
    · exact ⟨r, hiu ▸ hpair.symm⟩
  obtain ⟨j, hij⟩ := hhead
  refine ⟨⟨j, hij⟩, ?_⟩
  obtain ⟨hDelta, k, _, hside, hk, _, _, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
  have hki : k = i := (hk S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst k
  rcases hside with hH | hN
  · have hnotH : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.H := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
        (hij.high_head_null hW hd hgap hell)),
        ae_restrict_mem (S.hfibers i.val i.property).1] with x hx hi hHx
      exact hx ⟨hi, hHx⟩
    obtain ⟨x, _, hxH, hxnot⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers i.val i.property).2.1.ne' (hH.and hnotH)
    exact False.elim (hxnot hxH)
  · filter_upwards [S.neutral_atom_adjacency i hW hd hgap hN,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support] with p hn hp hi
    have he := hn hi
    change adjacencyKernel W p.1 p.2 = _ at hp
    rw [hp] at he
    by_cases hsame : S.ρ p.2 = i.val <;>
      cases hphys : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
      simp_all
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
