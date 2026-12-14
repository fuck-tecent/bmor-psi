import Conjectures.Erdos.P1017.Part079
import Conjectures.Erdos.P1017.Hard25

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedEmptySatCornerContext
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
private theorem singleton_labels (p : S.I) (hp : p ∈ S.eligibleReverseAtom) :
    R.data.plateauLabels {R.data.code p} = {p} := by
  ext q
  rw [R.data.mem_plateauLabels, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, hlabel⟩
    have hi' : i = R.data.code p := Finset.mem_singleton.mp hi
    subst i
    exact Option.some.inj (hlabel.symm.trans (R.data.label_at_code p hp))
  · intro hq
    subst q
    exact ⟨R.data.code p, by simp, R.data.label_at_code p hp⟩
omit [MeasurableSpace Ω] in
private theorem compulsory_singleton_eq_pattern
    (allowed : ℕ → Set Ω) (delta : Ω → ℝ) (i : ℕ) :
    ReverseAssignment.compulsorySource allowed delta {i} =
      ReverseAssignment.finitePattern allowed delta {i} := by
  ext x
  constructor
  · rintro ⟨hd, ⟨j, hj⟩, hall⟩
    have hji : j = i := Finset.mem_singleton.mp (hall j hj)
    refine ⟨hd, fun k => ?_⟩
    constructor
    · intro hk
      have hki : k = i := Finset.mem_singleton.mp hk
      simpa only [hki, hji] using hj
    · exact hall k
  · rintro ⟨hd, hall⟩
    exact ⟨hd, ⟨i, (hall i).mp (by simp)⟩, fun k hk => (hall k).mpr hk⟩
include R in
theorem measurableSet_private_compulsorySource (p : S.I)
    (hp : p ∈ S.eligibleReverseAtom) :
    MeasurableSet (S.reverseCompulsorySource {p}) := by
  have h := R.data.measurableSet_compulsorySource {R.data.code p}
  rwa [R.singleton_labels p hp] at h
theorem private_compulsorySource_mass_le_receipt (p : S.I)
    (hp : p ∈ S.eligibleReverseAtom) :
    μ.real (S.reverseCompulsorySource {p}) ≤
      ∫ x, R.fractions (R.data.code p) x ∂μ.restrict S.H := by
  let J := S.reverseCompulsorySource {p}
  have hJ : MeasurableSet J := R.measurableSet_private_compulsorySource p hp
  have hsubset : J ⊆ S.H := fun _ hx => hx.1
  have hsource : S.H ∩ ReverseAssignment.compulsorySource R.data.allowed
      R.data.δ {R.data.code p} = J := by
    rw [R.data.compulsorySource_eq_original, R.singleton_labels p hp]
  have hpattern := (ae_restrict_iff' (ReverseAssignment.measurableSet_finitePattern
    R.data.hmeasurableAllowed R.data.hmeasurableδ {R.data.code p})).mp
      (R.feasible.full_pattern {R.data.code p})
  have hle : ∀ᵐ x ∂μ.restrict S.H,
      J.indicator (fun _ => (1 : ℝ)) x ≤ R.fractions (R.data.code p) x := by
    filter_upwards [hpattern, R.feasible.box (R.data.code p)] with x hx hbox
    by_cases hxJ : x ∈ J
    · have hxsource : x ∈ S.H ∩ ReverseAssignment.compulsorySource
          R.data.allowed R.data.δ {R.data.code p} := by rwa [hsource]
      have hxpattern : x ∈ ReverseAssignment.finitePattern R.data.allowed
          R.data.δ {R.data.code p} := by
        rw [← compulsory_singleton_eq_pattern]
        exact hxsource.2
      simpa only [indicator_of_mem hxJ, Finset.sum_singleton] using (hx hxpattern).ge
    · simpa only [indicator_of_notMem hxJ] using hbox.1
  have hint := integral_mono_ae ((integrable_const (1 : ℝ)).indicator hJ)
    (ReverseAssignment.coordinate_integrable R.fractions (R.data.code p)) hle
  rw [integral_indicator hJ, setIntegral_const, smul_eq_mul, mul_one] at hint
  have hmass : (μ.restrict S.H).real J = μ.real J := by
    simp only [measureReal_def, Measure.restrict_apply hJ,
      inter_eq_left.mpr hsubset]
  rwa [hmass] at hint
private theorem two_point_selector_bound (J : Set Ω) (A T : ℝ)
    (G Y : Ω × Ω → ℝ) (f : Ω → ℝ)
    (hf : Integrable f (μ.restrict J))
    (hG : Integrable G ((μ.restrict J).prod (μ.restrict J)))
    (hGY : Integrable (fun z => G z * Y z) ((μ.restrict J).prod (μ.restrict J)))
    (hGbox : ∀ᵐ z ∂(μ.restrict J).prod (μ.restrict J), G z ∈ Icc (0 : ℝ) 1)
    (hsingle : ∀ᵐ x ∂μ.restrict J, f x ≤ T)
    (hpair : ∀ᵐ z ∂(μ.restrict J).prod (μ.restrict J),
      0 < G z → Y z + f z.1 + f z.2 ≤ T)
    (hA : μ.real J ≤ A) :
    (∫ z, G z * Y z ∂(μ.restrict J).prod (μ.restrict J)) / 2 +
        A * (∫ x in J, f x ∂μ) ≤
      (A * μ.real J - (∫ z, G z ∂(μ.restrict J).prod (μ.restrict J)) / 2) * T := by
  let nu := μ.restrict J
  have hf1 : Integrable (fun z : Ω × Ω => f z.1) (nu.prod nu) := by
    simpa only [mul_one] using hf.mul_prod (integrable_const (1 : ℝ))
  have hf2 : Integrable (fun z : Ω × Ω => f z.2) (nu.prod nu) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hf
  have hpoint : ∀ᵐ z ∂nu.prod nu,
      G z * Y z + f z.1 + f z.2 ≤ (2 - G z) * T := by
    filter_upwards [hGbox, hpair, Measure.quasiMeasurePreserving_fst.ae hsingle,
      Measure.quasiMeasurePreserving_snd.ae hsingle] with z hz hp hx hy
    by_cases hg : 0 < G z
    · have hfirst := mul_le_mul_of_nonneg_left (hp hg) hz.1
      have hsecond := mul_le_mul_of_nonneg_left (add_le_add hx hy)
        (sub_nonneg.mpr hz.2)
      nlinarith only [hfirst, hsecond]
    · have he : G z = 0 := le_antisymm (le_of_not_gt hg) hz.1
      rw [he]
      nlinarith only [hx, hy]
  have hmain := integral_mono_ae ((hGY.add hf1).add hf2)
    (((integrable_const (2 : ℝ)).sub hG).mul_const T) hpoint
  have hmass : nu.real univ = μ.real J := by simp [nu, measureReal_def]
  have hprod : (nu.prod nu).real univ = (μ.real J) ^ 2 := by
    rw [← univ_prod_univ, measureReal_prod_prod, hmass, pow_two]
  have hfirst : (∫ z : Ω × Ω, f z.1 ∂nu.prod nu) =
      μ.real J * (∫ x in J, f x ∂μ) := by
    simpa only [mul_one, integral_const, smul_eq_mul, hmass, mul_comm, one_mul]
      using (integral_prod_mul (μ := nu) (ν := nu) f (fun _ => (1 : ℝ)))
  have hsecond : (∫ z : Ω × Ω, f z.2 ∂nu.prod nu) =
      μ.real J * (∫ x in J, f x ∂μ) := by
    simpa only [one_mul, integral_const, smul_eq_mul, mul_one, hmass]
      using (integral_prod_mul (μ := nu) (ν := nu) (fun _ => (1 : ℝ)) f)
  have hleft1 := integral_add (hGY.add hf1) hf2
  have hleft2 := integral_add hGY hf1
  have hright := integral_sub (integrable_const (2 : ℝ)) hG
  dsimp only [Pi.add_apply, Pi.sub_apply] at hmain hleft1 hleft2 hright
  rw [hleft1, hleft2, hfirst, hsecond, integral_mul_const, hright,
    integral_const, smul_eq_mul, hprod] at hmain
  have hsingleint := integral_mono_ae hf (integrable_const T) hsingle
  rw [setIntegral_const, smul_eq_mul] at hsingleint
  have hremaining := mul_le_mul_of_nonneg_left hsingleint (sub_nonneg.mpr hA)
  nlinarith only [hmain, hremaining]
omit [MeasurableSpace Ω] in
private theorem context_clique_cons (G : Ω × Ω → Bool)
    (hsym : ∀ x y, G (x, y) = G (y, x)) {n : ℕ} (v : Fin n → Ω)
    (hv : PhysicalCliqueRepresentative.Clique G v) (z : Ω)
    (hz : ∀ i, G (z, v i) = true) :
    PhysicalCliqueRepresentative.Clique G (Fin.cons z v) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => exact hz j
  | succ i =>
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_succ, Fin.cons_zero, hsym] using hz i
    | succ j => exact hv i j (fun h => hij (congrArg Fin.succ h))
private theorem context_source_tests (I J : Set Ω) (hI : μ I ≠ 0)
    (hJ : MeasurableSet J) (G : Ω × Ω → Bool) (Y : Ω × Ω → ℝ) (beta : Ω → ℝ)
    (hGsym : ∀ x y, G (x, y) = G (y, x))
    (hYsym : ∀ x y, Y (x, y) = Y (y, x))
    (htest : ∀ n (v : Fin n → Ω), PhysicalCliqueRepresentative.Clique G v →
      PhysicalPrimal.charge Y v ≤ 1)
    (hroot : ∀ᵐ x ∂μ, x ∈ J → ∀ᵐ z ∂μ,
      z ∈ I → G (z, x) = true ∧ Y (z, x) = beta x)
    {n : ℕ} (v : Fin n → Ω) (hv : PhysicalCliqueRepresentative.Clique G v)
    (hrootold : ∀ᵐ z ∂μ, z ∈ I → ∀ i,
      G (z, v i) = true ∧ Y (z, v i) = beta (v i))
    (hjoinold : ∀ᵐ x ∂μ, x ∈ J → ∀ i, G (x, v i) = true) :
    let f := fun x => beta x + ∑ i, Y (x, v i)
    let T := 1 - PhysicalPrimal.charge Y v - ∑ i, beta (v i)
    (∀ᵐ x ∂μ.restrict J, f x ≤ T) ∧
      ∀ᵐ q ∂(μ.restrict J).prod (μ.restrict J),
        0 < PhysicalCliqueRepresentative.edgeIndicator G q →
          Y q + f q.1 + f q.2 ≤ T := by
  dsimp only
  have hsingle : ∀ᵐ x ∂μ.restrict J,
      beta x + ∑ i, Y (x, v i) ≤
        1 - PhysicalPrimal.charge Y v - ∑ i, beta (v i) := by
    filter_upwards [ae_restrict_of_ae hroot, ae_restrict_of_ae hjoinold,
      ae_restrict_mem hJ] with x hx hj hxJ
    have hjoin := hj hxJ
    obtain ⟨z, hzI, hzold, hzx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hI
      ((ae_restrict_of_ae hrootold).and (ae_restrict_of_ae (hx hxJ)))
    have hfirst := context_clique_cons G hGsym v hv x hjoin
    have hsecond := context_clique_cons G hGsym (Fin.cons x v) hfirst z (by
      intro i
      cases i using Fin.cases with
      | zero => exact (hzx hzI).1
      | succ i => exact (hzold hzI i).1)
    have hb := htest _ _ hsecond
    rw [PhysicalTriangleExposure.charge_cons Y hYsym,
      PhysicalTriangleExposure.charge_cons Y hYsym, Fin.sum_univ_succ] at hb
    have hsum : (∑ i, Y (z, v i)) = ∑ i, beta (v i) :=
      Finset.sum_congr rfl (fun i _ => (hzold hzI i).2)
    simp only [Fin.cons_zero, Fin.cons_succ] at hb
    rw [hsum, (hzx hzI).2] at hb
    linarith only [hb]
  refine ⟨hsingle, ?_⟩
  have hnew : ∀ᵐ x ∂μ.restrict J,
      (∀ᵐ z ∂μ, z ∈ I → G (z, x) = true ∧ Y (z, x) = beta x) ∧
        ∀ i, G (x, v i) = true := by
    filter_upwards [ae_restrict_of_ae hroot, ae_restrict_of_ae hjoinold,
      ae_restrict_mem hJ] with x hx hj hxJ
    exact ⟨hx hxJ, hj hxJ⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hnew,
    Measure.quasiMeasurePreserving_snd.ae hnew] with q hx hy hpos
  have hedge : G q = true := by
    by_contra hh
    have hf : G q = false := Bool.eq_false_iff.mpr hh
    simp only [PhysicalCliqueRepresentative.edgeIndicator, hf,
      Bool.false_eq_true, ite_false, lt_self_iff_false] at hpos
  obtain ⟨z, hzI, hzold, hzx, hzy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hI
    ((ae_restrict_of_ae hrootold).and ((ae_restrict_of_ae hx.1).and
      (ae_restrict_of_ae hy.1)))
  have hyclique := context_clique_cons G hGsym v hv q.2 hy.2
  have hxclique := context_clique_cons G hGsym (Fin.cons q.2 v) hyclique q.1 (by
    intro i
    cases i using Fin.cases with
    | zero => exact hedge
    | succ i => exact hx.2 i)
  have hzclique := context_clique_cons G hGsym (Fin.cons q.1 (Fin.cons q.2 v))
    hxclique z (by
      intro i
      cases i using Fin.cases with
      | zero => exact (hzx hzI).1
      | succ i =>
        cases i using Fin.cases with
        | zero => exact (hzy hzI).1
        | succ i => exact (hzold hzI i).1)
  have hb := htest _ _ hzclique
  rw [PhysicalTriangleExposure.charge_cons Y hYsym,
    PhysicalTriangleExposure.charge_cons Y hYsym,
    PhysicalTriangleExposure.charge_cons Y hYsym] at hb
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hb
  have hsum : (∑ i, Y (z, v i)) = ∑ i, beta (v i) :=
    Finset.sum_congr rfl (fun i _ => (hzold hzI i).2)
  rw [hsum, (hzx hzI).2, (hzy hzI).2] at hb
  change Y q + (beta q.1 + ∑ i, Y (q.1, v i)) +
    (beta q.2 + ∑ i, Y (q.2, v i)) ≤ _
  linarith only [hb]
private theorem context_selector_integral (I J : Set Ω) (hI : μ I ≠ 0)
    (hJ : MeasurableSet J) (A : ℝ) (hA : μ.real J ≤ A)
    (G : Ω × Ω → Bool) (Y : Ω × Ω → ℝ) (beta : Ω → ℝ)
    (hG : Measurable G) (hY : Measurable Y) (B : ℝ) (hB : ∀ z, |Y z| ≤ B)
    (hbeta : Integrable beta (μ.restrict J))
    (hGsym : ∀ x y, G (x, y) = G (y, x))
    (hYsym : ∀ x y, Y (x, y) = Y (y, x))
    (hzero : ∀ z, G z = false → Y z = 0)
    (htest : ∀ n (v : Fin n → Ω), PhysicalCliqueRepresentative.Clique G v →
      PhysicalPrimal.charge Y v ≤ 1)
    (hroot : ∀ᵐ x ∂μ, x ∈ J → ∀ᵐ z ∂μ,
      z ∈ I → G (z, x) = true ∧ Y (z, x) = beta x)
    {n : ℕ} (v : Fin n → Ω) (hv : PhysicalCliqueRepresentative.Clique G v)
    (hrootold : ∀ᵐ z ∂μ, z ∈ I → ∀ i,
      G (z, v i) = true ∧ Y (z, v i) = beta (v i))
    (hjoinold : ∀ᵐ x ∂μ, x ∈ J → ∀ i, G (x, v i) = true) :
    (∫ z, Y z ∂(μ.restrict J).prod (μ.restrict J)) / 2 +
        A * (∫ x in J, beta x ∂μ) + A * (∑ i, ∫ x in J, Y (x, v i) ∂μ) ≤
      (A * μ.real J - (∫ z, PhysicalCliqueRepresentative.edgeIndicator G z
        ∂(μ.restrict J).prod (μ.restrict J)) / 2) *
        (1 - PhysicalPrimal.charge Y v - ∑ i, beta (v i)) := by
  let G0 := PhysicalCliqueRepresentative.edgeIndicator G
  let f := fun x => beta x + ∑ i, Y (x, v i)
  let T := 1 - PhysicalPrimal.charge Y v - ∑ i, beta (v i)
  have hYi (nu : Measure (Ω × Ω)) [IsFiniteMeasure nu] : Integrable Y nu :=
    Integrable.of_bound hY.aestronglyMeasurable B
      (Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hB z))
  have hYsection (i : Fin n) : Integrable (fun x => Y (x, v i)) (μ.restrict J) := by
    apply Integrable.of_bound
      (hY.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
    exact Eventually.of_forall (fun x => by
      change ‖Y (x, v i)‖ ≤ B
      simpa only [Real.norm_eq_abs] using hB (x, v i))
  have hsum : Integrable (fun x => ∑ i, Y (x, v i)) (μ.restrict J) :=
    integrable_finsetSum _ (fun i _ => hYsection i)
  have hf : Integrable f (μ.restrict J) := hbeta.add hsum
  have hG0 : Integrable G0 ((μ.restrict J).prod (μ.restrict J)) := by
    apply Integrable.of_bound
      (PhysicalCliqueRepresentative.measurable_edgeIndicator hG).aestronglyMeasurable 1
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (PhysicalCliqueRepresentative.edgeIndicator_bounds G z).1]
      exact (PhysicalCliqueRepresentative.edgeIndicator_bounds G z).2)
  have hGY : (fun z => G0 z * Y z) = Y := by
    funext z
    by_cases he : G z = true
    · simp only [G0, PhysicalCliqueRepresentative.edgeIndicator, he, ite_true, one_mul]
    · have he' : G z = false := Bool.eq_false_iff.mpr he
      have hz : G0 z = 0 := ite_eq_right he
      rw [hz, zero_mul]
      exact (hzero z he').symm
  obtain ⟨hsingle, hpair⟩ := context_source_tests I J hI hJ G Y beta hGsym hYsym
    htest hroot v hv hrootold hjoinold
  have hb := two_point_selector_bound J A T G0 Y f hf hG0
    (by rw [hGY]; exact hYi _)
    (Eventually.of_forall (PhysicalCliqueRepresentative.edgeIndicator_bounds G))
    hsingle hpair hA
  rw [hGY] at hb
  have hfint : (∫ x in J, f x ∂μ) = (∫ x in J, beta x ∂μ) +
      ∑ i, ∫ x in J, Y (x, v i) ∂μ := by
    rw [show f = fun x => beta x + ∑ i, Y (x, v i) from rfl,
      integral_add hbeta hsum, integral_finsetSum _ (fun i _ => hYsection i)]
  rw [hfint] at hb
  dsimp only [T, G0] at hb
  linarith only [hb]
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem empty_source_private_head_mass_lt (r p : S.I) (hpr : p ≠ r)
    (hp : p ∈ S.eligibleReverseAtom) (hr : R.plateau = {r})
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    S.originalAtomMass p + μ.real (S.reverseCompulsorySource {p}) <
      S.originalAtomMass r := by
  have hreceipt := R.private_compulsorySource_mass_le_receipt p hp
  have hbase : R.data.a (R.data.code p) = S.originalAtomMass p := by
    rw [R.data.ha, reverseAtomMass, R.data.label_at_code p hp]
    rfl
  have hmass : S.reverseClassMass R.flow p = ReverseAssignment.mass R.data.a
      R.fractions (R.data.code p) := R.data.completedFlow_classMass hW R.fractions
    R.feasible R.full_atomic R.zero_diffuse p
  have hnot : p ∉ R.plateau := by simpa only [hr, Finset.mem_singleton] using hpr
  have hstrict : S.reverseClassMass R.flow p < R.height :=
    lt_of_le_of_ne (R.classMass_le hW p) (fun he => hnot ((R.classMass_eq_iff hW p).mp he))
  rw [R.empty_source_height_eq_original_mass r hr hnull] at hstrict
  rw [hmass, ReverseAssignment.mass, hbase] at hstrict
  change S.originalAtomMass p +
    (∫ x, R.fractions (R.data.code p) x ∂μ.restrict S.H) < S.originalAtomMass r at hstrict
  linarith only [hreceipt, hstrict]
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
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem saturated_empty_source_private_mass (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (hr : R.plateau = {r})
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    MeasurableSet (S.reverseCompulsorySource {p}) ∧
      S.originalAtomMass p + μ.real (S.reverseCompulsorySource {p}) <
        S.originalAtomMass r := by
  have hp : p ∈ S.eligibleReverseAtom := by
    have hzero := hpair.symm.high_head_null hW hd hgap hell
    change ∀ᵐ x ∂μ.restrict {x | S.ρ x = p.val}, x ∉ S.H
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq]
    rw [Measure.restrict_apply S.hpartition.1, inter_comm]
    exact hzero
  exact ⟨R.measurableSet_private_compulsorySource p hp,
    R.empty_source_private_head_mass_lt r p hpair.1.symm hp hr hW hnull⟩
theorem empty_source_private_selector_bound (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (hr : R.plateau = {r})
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    let A := S.originalAtomMass r
    let J := S.reverseCompulsorySource {p}
    let G := PhysicalCliqueRepresentative.edgeIndicator
      (Function.uncurry (PhysicalRepresentative.adjacency W m))
    (∫ z, PhysicalRepresentative.charge W m z.1 z.2
        ∂(μ.restrict J).prod (μ.restrict J)) / 2 +
        A * (∫ x in J, S.rootChargeRow r x ∂μ) ≤
      A * μ.real J - (∫ z, G z ∂(μ.restrict J).prod (μ.restrict J)) / 2 := by
  let A := S.originalAtomMass r
  let J := S.reverseCompulsorySource {p}
  let g := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let G := PhysicalCliqueRepresentative.edgeIndicator g
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  let beta := S.rootChargeRow r
  let nu := μ.restrict J
  obtain ⟨hJ, hmass⟩ := R.saturated_empty_source_private_mass r p hpair hr hW hd hgap hell hnull
  have hN := R.empty_source_head_neutral r hr hW hd hgap hnull
  have hA : μ.real J ≤ A := by
    have hb : 0 ≤ S.originalAtomMass p := measureReal_nonneg
    dsimp only [J, A]
    linarith only [hmass, hb]
  have hf : Integrable beta nu := by
    apply Integrable.of_bound (S.measurable_rootChargeRow r).aestronglyMeasurable 3
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(S.rootChargeRow_mem_Icc r x).1,
        (S.rootChargeRow_mem_Icc r x).2.trans (by norm_num)⟩)
  have hG : Integrable G (nu.prod nu) := by
    apply Integrable.of_bound
      (PhysicalCliqueRepresentative.measurable_edgeIndicator
        (PhysicalRepresentative.measurable_adjacency W m)).aestronglyMeasurable 1
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (PhysicalCliqueRepresentative.edgeIndicator_bounds g z).1]
      exact (PhysicalCliqueRepresentative.edgeIndicator_bounds g z).2)
  have hY : Integrable Y (nu.prod nu) := by
    apply Integrable.of_bound (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
    exact Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs, Function.uncurry] using
        PhysicalRepresentative.charge_bound W m z.1 z.2)
  have hGY : (fun z => G z * Y z) = Y := by
    funext z
    cases he : g z with
    | false =>
      have hy := PhysicalRepresentative.charge_zero_of_nonedge W m z.1 z.2 he
      simp only [G, PhysicalCliqueRepresentative.edgeIndicator, he, Bool.false_eq_true,
        ite_false, zero_mul]
      exact hy.symm
    | true => simp only [G, PhysicalCliqueRepresentative.edgeIndicator, he, ite_true, one_mul]
  have hGYint : Integrable (fun z => G z * Y z) (nu.prod nu) := by rwa [hGY]
  have houtside : ∀ᵐ x ∂nu, S.ρ x ≠ r.val := by
    filter_upwards [ae_restrict_of_ae
      (S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell),
      ae_restrict_mem hJ] with x hx hxJ hxr
    exact hx hxJ (Or.inl (Or.inl hxr))
  have hpairtest : ∀ᵐ z ∂nu.prod nu,
      0 < G z → Y z + beta z.1 + beta z.2 ≤ 1 := by
    filter_upwards [ae_mono
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        (S.ae_universal_root_triangle r hW hd hgap hN),
      Measure.quasiMeasurePreserving_fst.ae houtside,
      Measure.quasiMeasurePreserving_snd.ae houtside] with z hz hx hy hpos
    have hedge : g z = true := by
      cases he : g z
      · simp only [G, PhysicalCliqueRepresentative.edgeIndicator, he,
          Bool.false_eq_true, ite_false, lt_self_iff_false] at hpos
      · rfl
    have ht := hz hx hy hedge
    change beta z.1 + beta z.2 + Y z ≤ 1 at ht
    linarith only [ht]
  have hbound := two_point_selector_bound J A 1 G Y beta hf hG hGYint
    (Eventually.of_forall (fun z => PhysicalCliqueRepresentative.edgeIndicator_bounds g z))
    (Eventually.of_forall (fun x => (S.rootChargeRow_mem_Icc r x).2)) hpairtest hA
  rw [hGY, mul_one] at hbound
  exact hbound
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
theorem ae_private_source_sameAtom (p : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ z ∂μ.prod μ, z ∈ S.sameAtomRelation →
      (z.1 ∈ S.reverseCompulsorySource {p} ↔
        z.2 ∈ S.reverseCompulsorySource {p}) := by
  let : Countable S.I := S.hI.to_subtype
  have hall : ∀ᵐ x ∂μ, ∀ k : S.I, S.ρ x = k.val →
      (x ∈ S.reverseCompulsorySource {p} ↔ S.fiberCompulsoryPredicate k {p}) := by
    apply ae_all_iff.mpr
    intro k
    exact (ae_restrict_iff' (S.hfibers k.val k.property).1).mp
      (S.ae_compulsorySource_iff_fiberPredicate k {p} hW)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall,
    Measure.quasiMeasurePreserving_snd.ae hall] with z hx hy hz
  let k : S.I := ⟨S.ρ z.1, hz.2⟩
  exact (hx k rfl).trans (hy k hz.1.symm).symm
theorem ae_private_source_graph_marginal (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {p}),
      (∫ y in S.reverseCompulsorySource {p},
        PhysicalCliqueRepresentative.edgeIndicator
          (Function.uncurry (PhysicalRepresentative.adjacency W m)) (x, y) ∂μ) =
        μ.real (S.reverseCompulsorySource {p}) - S.ownIndependentMass x := by
  let J := S.reverseCompulsorySource {p}
  let G := PhysicalCliqueRepresentative.edgeIndicator
    (Function.uncurry (PhysicalRepresentative.adjacency W m))
  have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
  have hsource := S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell
  have hraw := PhysicalRepresentative.adjacency_moment_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support
  have hpoint : ∀ᵐ z ∂μ.prod μ, z.1 ∈ J →
      J.indicator (fun y => 1 - G (z.1, y)) z.2 =
        {y | (y, z.1) ∈ S.sameAtomRelation}.indicator (fun _ => (1 : ℝ)) z.2 := by
    filter_upwards [ae_private_source_sameAtom p hW,
      S.ae_universalPartnerHole_missing_iff_sameAtom r p hpair hW hd hgap hell,
      Measure.quasiMeasurePreserving_fst.ae hsource,
      Measure.quasiMeasurePreserving_snd.ae hsource, hraw]
      with z hwhole hmissing hx hy hphys hxJ
    have hphys' : adjacencyKernel W z.1 z.2 = G z := hphys
    have hswap : (z.2, z.1) ∈ S.sameAtomRelation ↔ z ∈ S.sameAtomRelation := by
      constructor
      · rintro ⟨he, hi⟩
        exact ⟨he.symm, he ▸ hi⟩
      · rintro ⟨he, hi⟩
        exact ⟨he.symm, he ▸ hi⟩
    by_cases hyJ : z.2 ∈ J
    · rw [indicator_of_mem hyJ]
      have hm := hmissing (hx hxJ) (hy hyJ)
      by_cases hs : z ∈ S.sameAtomRelation
      · rw [indicator_of_mem (show z.2 ∈ {y | (y, z.1) ∈ S.sameAtomRelation} from
          hswap.mpr hs)]
        have hz : adjacencyKernel W z.1 z.2 = 0 := hm.mpr hs
        have hg : G z = 0 := hphys'.symm.trans hz
        rw [hg]
        norm_num
      · rw [indicator_of_notMem (show z.2 ∉ {y | (y, z.1) ∈ S.sameAtomRelation} from
          fun hh => hs (hswap.mp hh))]
        have hn : adjacencyKernel W z.1 z.2 ≠ 0 := fun hh => hs (hm.mp hh)
        have hg : G z = 1 := by
          have hcases : G z = 0 ∨ G z = 1 := by
            by_cases he : Function.uncurry (PhysicalRepresentative.adjacency W m) z = true
            · exact Or.inr (ite_eq_left he)
            · exact Or.inl (ite_eq_right he)
          exact hcases.resolve_left (fun hh => hn (hphys'.trans hh))
        rw [hg]
        norm_num
    · rw [indicator_of_notMem hyJ,
        indicator_of_notMem (show z.2 ∉ {y | (y, z.1) ∈ S.sameAtomRelation} from by
          intro hs
          exact hyJ ((hwhole (hswap.mp hs)).mp hxJ))]
  apply (ae_restrict_iff' hJ).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod hpoint] with x hx hxJ
  have hrow := hx.mono (fun _ hy => hy hxJ)
  have hsame : MeasurableSet {y | (y, x) ∈ S.sameAtomRelation} :=
    measurable_prodMk_right S.measurableSet_sameAtomRelation
  have hmass : (∫ y in J, 1 - G (x, y) ∂μ) = S.ownIndependentMass x := by
    have hi := integral_congr_ae hrow
    rw [integral_indicator hJ, integral_indicator hsame, setIntegral_const,
      smul_eq_mul, mul_one] at hi
    exact hi
  have hG : Integrable (fun y => G (x, y)) (μ.restrict J) := by
    apply Integrable.of_bound
      ((PhysicalCliqueRepresentative.measurable_edgeIndicator
        (PhysicalRepresentative.measurable_adjacency W m)).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    exact Eventually.of_forall (fun y => by
      change ‖G (x, y)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg
        (PhysicalCliqueRepresentative.edgeIndicator_bounds _ _).1]
      exact (PhysicalCliqueRepresentative.edgeIndicator_bounds _ _).2)
  rw [integral_sub (integrable_const (1 : ℝ)) hG, setIntegral_const,
    smul_eq_mul, mul_one] at hmass
  linarith only [hmass]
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
    ae_private_source_sameAtom p hW,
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
theorem empty_source_context_selector (R : S.ReverseRecovery) (r p : S.I)
    (hr : R.plateau = {r}) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (P : S.UniversalPhysicalPrimal r c) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) (n : ℕ) :
    let A := S.originalAtomMass r
    let J := S.reverseCompulsorySource {p}
    let G := PhysicalCliqueRepresentative.edgeIndicator
      (Function.uncurry (PhysicalRepresentative.adjacency W m))
    let Y := Function.uncurry (PhysicalRepresentative.charge W m)
    ∀ᵐ v ∂P.laws n, ∀ k (e : Fin k ↪ Fin n),
      (∀ i, v (e i) ∉ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) ∪ J) →
      (∫ z, Y z ∂(μ.restrict J).prod (μ.restrict J)) / 2 +
          A * (∫ x in J, S.rootChargeRow r x ∂μ) +
          A * (∑ i, ∫ x in J, Y (x, v (e i)) ∂μ) ≤
        (A * μ.real J - (∫ z, G z ∂(μ.restrict J).prod (μ.restrict J)) / 2) *
          (1 - PhysicalPrimal.charge Y (fun i => v (e i)) -
            ∑ i, S.rootChargeRow r (v (e i))) := by
  dsimp only
  by_cases hn : 2 ≤ n
  · let I := {x | S.ρ x = r.val}
    let J := S.reverseCompulsorySource {p}
    let Q := ((I ∪ {x | S.ρ x = p.val}) ∪ J)ᶜ
    let G0 := Function.uncurry (PhysicalRepresentative.adjacency W m)
    let Y0 := Function.uncurry (PhysicalRepresentative.charge W m)
    let beta := S.rootChargeRow r
    have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
    have hI : μ I ≠ 0 := (S.hfibers r.val r.property).2.1.ne'
    have hN := R.empty_source_head_neutral r hr hW hd hgap hnull
    have htest : ∀ k, 2 ≤ k → ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
        PhysicalCliqueRepresentative.Clique G0 v → PhysicalPrimal.charge Y0 v ≤ 1 := by
      intro k _
      filter_upwards [PhysicalRepresentative.full_feasible W hW.full m
        (hW.strict_gap_structure hd hgap).strict_support hW.deterministic k]
        with v hv hclique
      rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
      exact hv hclique
    obtain ⟨G, Y, hG, hY, hGae, hYae, hGsym, hYsym, _, hzero, hB, htest⟩ :=
      PhysicalCliqueRepresentative.exists_everywhere_representative μ
        (PhysicalRepresentative.measurable_adjacency W m)
        (PhysicalRepresentative.measurable_charge W m)
        (fun z => PhysicalRepresentative.adjacency_symm W m z.2 z.1)
        (fun z => PhysicalRepresentative.charge_symm W m z.2 z.1)
        (fun z => PhysicalRepresentative.charge_zero_of_nonedge W m z.1 z.2)
        3 (by norm_num) (fun z => PhysicalRepresentative.charge_bound W m z.1 z.2) htest
    have hroot : ∀ᵐ q ∂μ.prod μ, q.1 ∈ I → q.2 ∉ I →
        G q = true ∧ Y q = beta q.2 := by
      filter_upwards [S.neutral_atom_physical_adjacency r hW hd hgap hN,
        S.ae_root_charge r hW hd hgap, hGae, hYae]
        with q ha hy hg he hx hn
      exact ⟨hg.trans ((ha hx).mpr hn), he.trans (hy hx)⟩
    have hjoin : ∀ᵐ q ∂μ.prod μ, q.1 ∈ J → q.2 ∈ Q → G q = true := by
      filter_upwards [ae_source_join_context r p hpair hW hd hgap hell, hGae]
        with q hj hg hx hy
      exact hg.trans (hj hx hy)
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
    have hrootsec := Measure.ae_ae_of_ae_prod (hswap.ae hroot)
    have hjoinsec := Measure.ae_ae_of_ae_prod (hswap.ae hjoin)
    have hYsec := Measure.ae_ae_of_ae_prod (hswap.ae hYae)
    let Good := fun x =>
      (∀ᵐ z ∂μ, z ∈ I → x ∉ I → G (z, x) = true ∧ Y (z, x) = beta x) ∧
      (∀ᵐ z ∂μ, z ∈ J → x ∈ Q → G (z, x) = true) ∧
      ∀ᵐ z ∂μ, Y (z, x) = Y0 (z, x)
    have hgood : ∀ᵐ x ∂μ, Good x := by
      filter_upwards [hrootsec, hjoinsec, hYsec] with x hx hy hz
      exact ⟨hx, hy, hz⟩
    have hpairs : ∀ i j : Fin n, i ≠ j →
        (P.laws n).map (fun v => (v i, v j)) ≪ μ.prod μ := by
      intro i j hij
      exact (PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
        P.feasible.2.2.2 n ⟨(i, j), hij⟩).trans Measure.absolutelyContinuous_restrict
    have hcoordinates : ∀ᵐ v ∂P.laws n, ∀ i, Good (v i) := by
      apply ae_all_iff.mpr
      intro i
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((PhysicalCliqueRepresentative.coordinate_absolutelyContinuous_of_pairs
          μ hn (P.laws n) hpairs i).ae_le hgood)
    have hpairdata : ∀ᵐ v ∂P.laws n, ∀ i j, i ≠ j →
        G (v i, v j) = G0 (v i, v j) ∧ Y (v i, v j) = Y0 (v i, v j) :=
      PhysicalPrimal.ae_all_pairs_of_balance P.laws _ P.feasible.2.2.2 _
        (ae_restrict_of_ae (hGae.and hYae)) n
    have hrootJ : ∀ᵐ x ∂μ, x ∈ J → ∀ᵐ z ∂μ,
        z ∈ I → G (z, x) = true ∧ Y (z, x) = beta x := by
      filter_upwards [hrootsec,
        S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell]
        with x hx hsrc hxJ
      have hxI : x ∉ I := fun h => hsrc hxJ (Or.inl (Or.inl h))
      exact hx.mono (fun _ hz hzI => hz hzI hxI)
    have hbeta : Integrable beta (μ.restrict J) := by
      apply Integrable.of_bound (S.measurable_rootChargeRow r).aestronglyMeasurable 3
      exact Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(S.rootChargeRow_mem_Icc r x).1,
          (S.rootChargeRow_mem_Icc r x).2.trans (by norm_num)⟩)
    have hAj : μ.real J ≤ S.originalAtomMass r := by
      have hm := (R.saturated_empty_source_private_mass r p hpair hr hW hd hgap hell hnull).2
      have hb : 0 ≤ S.originalAtomMass p := measureReal_nonneg
      linarith only [hm, hb]
    filter_upwards [hcoordinates, hpairdata, P.feasible.2.2.1 n] with v hv hp hc k e hQ
    let w := fun i : Fin k => v (e i)
    have hw : PhysicalCliqueRepresentative.Clique G w := by
      intro i j hij
      exact (hp (e i) (e j) (fun h => hij (e.injective h))).1.trans
        (hc (e i) (e j) (fun h => hij (e.injective h)))
    have hrootold : ∀ᵐ z ∂μ, z ∈ I → ∀ i,
        G (z, w i) = true ∧ Y (z, w i) = beta (w i) := by
      have hh := ae_all_iff.mpr (fun i : Fin k => (hv (e i)).1)
      filter_upwards [hh] with z hz hzI i
      exact hz i hzI (fun hi => hQ i (Or.inl (Or.inl hi)))
    have hjoinold : ∀ᵐ x ∂μ, x ∈ J → ∀ i, G (x, w i) = true := by
      have hh := ae_all_iff.mpr (fun i : Fin k => (hv (e i)).2.1)
      filter_upwards [hh] with x hx hxJ i
      exact hx i hxJ (hQ i)
    have hb := context_selector_integral I J hI hJ (S.originalAtomMass r) hAj
      G Y beta hG hY 3 hB hbeta (fun x y => hGsym (y, x))
      (fun x y => hYsym (y, x)) hzero htest hrootJ w hw hrootold hjoinold
    have hYJJ : (∫ z, Y z ∂(μ.restrict J).prod (μ.restrict J)) =
        ∫ z, Y0 z ∂(μ.restrict J).prod (μ.restrict J) :=
      integral_congr_ae (ae_mono
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) hYae)
    have hGJJ : (∫ z, PhysicalCliqueRepresentative.edgeIndicator G z
        ∂(μ.restrict J).prod (μ.restrict J)) =
        ∫ z, PhysicalCliqueRepresentative.edgeIndicator G0 z
          ∂(μ.restrict J).prod (μ.restrict J) :=
      integral_congr_ae (ae_mono
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        (hGae.mono (fun _ h => congrArg (fun b : Bool => if b then (1 : ℝ) else 0) h)))
    have hstars : (∑ i, ∫ x in J, Y (x, w i) ∂μ) =
        ∑ i, ∫ x in J, Y0 (x, w i) ∂μ := by
      exact Finset.sum_congr rfl (fun i _ => integral_congr_ae
        (ae_restrict_of_ae (hv (e i)).2.2))
    have hcharge : PhysicalPrimal.charge Y w = PhysicalPrimal.charge Y0 w := by
      unfold PhysicalPrimal.charge
      congr 1
      exact Finset.sum_congr rfl (fun ij _ =>
        (hp (e ij.val.1) (e ij.val.2) (fun h => ij.property (e.injective h))).2)
    rw [hYJJ, hGJJ, hstars, hcharge] at hb
    exact hb
  · have hz := P.capped n (Or.inl (by omega))
    simp only [hz, ae_zero, eventually_bot]
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedEmptySatCornerSourceGeometry
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem integrable_source_marks (S : SelectedHighLowStructure W m) (r : S.I) :
    Integrable S.ownIndependentMass μ ∧
      Integrable (fun x => S.ownIndependentMass x * S.universalRootDeficit r x) μ := by
  have ha : Integrable S.ownIndependentMass μ := Integrable.of_bound
    S.measurable_ownIndependentMass.aestronglyMeasurable 1
    (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (show 0 ≤ S.ownIndependentMass x from measureReal_nonneg)]
      exact measureReal_le_one))
  refine ⟨ha, Integrable.of_bound
    (S.measurable_ownIndependentMass.mul
      (S.measurable_universalRootDeficit r)).aestronglyMeasurable 4 ?_⟩
  exact Eventually.of_forall (fun x => by
    have hax : 0 ≤ S.ownIndependentMass x := measureReal_nonneg
    have hax1 : S.ownIndependentMass x ≤ 1 := measureReal_le_one
    have hdx := S.universalRootDeficit_mem_Icc r x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hax hdx.1)]
    exact (mul_le_mul_of_nonneg_left hdx.2 hax).trans (by linarith only [hax1]))
private theorem private_source_deficit_budget
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    let H := S.universalPartnerHoleRegion r p
    let U := S.universalPartnerCommonRegion r p
    let J := S.reverseCompulsorySource {p}
    let D := (1 - m - 4 * (c - m * d)) / (1 + m)
    let L := μ.real H + μ.real U - D
    let Sigma := ∫ x in U, -(S.rootChargeRow r x + S.rootChargeRow p x) ∂μ
    0 ≤ Sigma ∧ (∫ x in J, S.universalRootDeficit r x ∂μ) ≤
      (1 + m) * (μ.real J - L) - Sigma := by
  dsimp only
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let J := S.reverseCompulsorySource {p}
  let D := (1 - m - 4 * (c - m * d)) / (1 + m)
  let L := μ.real H + μ.real U - D
  let Sigma := ∫ x in U, -(S.rootChargeRow r x + S.rootChargeRow p x) ∂μ
  have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hsubset := S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell
  have hinter : H ∩ J =ᵐ[μ] J := hsubset.mono (fun _ hx =>
    ⟨And.right, fun h => ⟨hx h, h⟩⟩)
  have hSigma : 0 ≤ Sigma := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae
      (S.ae_universal_saturated_common_score_nonpos r p hpair hW hd hgap hN)]
      with x hx hs
    have hxr : S.ρ x ≠ r.val := fun h => hx (Or.inl (Or.inl h))
    exact neg_nonneg.mpr (hs hxr (S.common_region_mem_rootNeighborhood r p hx))
  have hparts := integral_inter_add_sdiff (s := H) hJ
    (S.integrable_universalRootDeficit r).integrableOn
  rw [setIntegral_congr_set hinter] at hparts
  have hmass := measureReal_inter_add_sdiff (μ := μ) (s := H) hJ
  rw [measureReal_congr hinter] at hmass
  have hmass' := congrArg (fun z : ℝ => (1 + m) * z) hmass
  have hfloor := integral_mono_ae (integrable_const (μ := μ.restrict (H \ J)) (1 + m))
    (S.integrable_universalRootDeficit r).integrableOn
    ((S.ae_universalRootDeficit_gt_floor_on_hole_compl_source r p hpair hW hd hgap hell hN).mono
      (fun _ hx => hx.le))
  rw [setIntegral_const, smul_eq_mul] at hfloor
  have hshared := S.empty_sat_corner_shared_budget r p hpair hW hd hgap hN
  have hdelta : 0 < 1 + m := by linarith only [hell]
  have hratio : (1 + m) * D = 1 - m - 4 * (c - m * d) := by
    dsimp only [D]
    exact mul_div_cancel₀ _ hdelta.ne'
  change (∫ x in H, S.universalRootDeficit r x ∂μ) + Sigma =
    1 - m - 4 * (c - m * d) - (1 + m) * μ.real U at hshared
  change 0 ≤ Sigma ∧ (∫ x in J, S.universalRootDeficit r x ∂μ) ≤
    (1 + m) * (μ.real J - L) - Sigma
  refine ⟨hSigma, ?_⟩
  dsimp only [L]
  nlinarith only [hparts, hmass', hfloor, hshared, hratio]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integrable_original_missing_row (x : Ω) :
    Integrable (fun y => 1 - adjacencyKernel W x y) μ := by
  have hmeas : StronglyMeasurable (adjacencyKernel W x) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound (stronglyMeasurable_const.sub hmeas).aestronglyMeasurable 1
  exact Eventually.of_forall (fun y => by
    have hy := adjacency_moment_mem W (x, y)
    change adjacencyKernel W x y ∈ Icc (0 : ℝ) 1 at hy
    change ‖(1 : ℝ) - adjacencyKernel W x y‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.2)]
    linarith only [hy.1])
private theorem private_source_own_mass_le_hole_missing
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {p}),
      S.ownIndependentMass x ≤ S.universalPartnerHoleMissingMass r p x := by
  let J := S.reverseCompulsorySource {p}
  let H := S.universalPartnerHoleRegion r p
  let G := PhysicalCliqueRepresentative.edgeIndicator
    (Function.uncurry (PhysicalRepresentative.adjacency W m))
  have hsubset := S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell
  have hraw := Measure.ae_ae_of_ae_prod
    (PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support)
  filter_upwards [ReverseRecovery.ae_private_source_graph_marginal r p hpair hW hd hgap hell,
    ae_restrict_of_ae hraw] with x hx hrow
  have hgeq : (∫ y in J, G (x, y) ∂μ) = ∫ y in J, adjacencyKernel W x y ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hrow] with y hy
    exact hy.symm
  have hmissing : (∫ y in J, 1 - adjacencyKernel W x y ∂μ) = S.ownIndependentMass x := by
    have ha : Integrable (adjacencyKernel W x) μ := by
      have heq : adjacencyKernel W x = fun y => 1 - (1 - adjacencyKernel W x y) := by
        funext y
        ring
      rw [heq]
      exact (integrable_const 1).sub (integrable_original_missing_row x)
    rw [integral_sub (integrable_const (1 : ℝ)) ha.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, ← hgeq, hx]
    ring
  have hbound := setIntegral_mono_set
    (integrable_original_missing_row (W := W) x).integrableOn
    (Eventually.of_forall (fun y => sub_nonneg.mpr (adjacency_moment_mem W (x, y)).2))
    hsubset
  rw [hmissing] at hbound
  exact hbound
private theorem private_source_row_data
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    let H := S.universalPartnerHoleRegion r p
    let U := S.universalPartnerCommonRegion r p
    let D := (1 - m - 4 * (c - m * d)) / (1 + m)
    let L := μ.real H + μ.real U - D
    let E := D - S.originalAtomMass r
    0 < L → E < L →
      (∀ᵐ x ∂μ.restrict H, S.universalPartnerHoleMissingMass r p x < L) →
      ∀ᵐ x ∂μ.restrict (S.reverseCompulsorySource {p}),
        0 ≤ S.ownIndependentMass x ∧ 2 * S.ownIndependentMass x < L + E ∧
          (1 + m) * (L - S.ownIndependentMass x) ≤
            (L + E - 2 * S.ownIndependentMass x) * S.universalRootDeficit r x := by
  dsimp only
  intro hL hEL hsmall
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let J := S.reverseCompulsorySource {p}
  let D := (1 - m - 4 * (c - m * d)) / (1 + m)
  let L := μ.real H + μ.real U - D
  let E := D - S.originalAtomMass r
  have hdelta : 0 < 1 + m := by linarith only [hell]
  have hratio : (1 + m) * D = 1 - m - 4 * (c - m * d) := by
    dsimp only [D]
    exact mul_div_cancel₀ _ hdelta.ne'
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hrow := (ae_restrict_iff' hH).mp
    (S.ae_universalPartnerHole_deficit_row r p hpair hW hd hgap hell hN)
  have hsmall' := (ae_restrict_iff' hH).mp hsmall
  have hsubset := S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell
  filter_upwards [private_source_own_mass_le_hole_missing S r p hpair hW hd hgap hell,
    ae_restrict_of_ae hrow, ae_restrict_of_ae hsmall', ae_restrict_of_ae hsubset,
    ae_restrict_mem (S.measurableSet_reverseCompulsorySource {p})]
    with x hown hxrow hxsmall hxH hxJ
  have hx := hxrow (hxH hxJ)
  have hax : S.universalPartnerHoleMissingMass r p x < L := hxsmall (hxH hxJ)
  have hk := S.universalPartnerCommonMissingMass_nonneg r p x
  have hd0 := (S.universalRootDeficit_mem_Icc r x).1
  have hBx := S.universalPartnerCommonMissingDeficit_ge_floor r p hpair hW hd hgap hell hN x
  have hbase : (1 + m) * (L - S.universalPartnerHoleMissingMass r p x) ≤
      (L + E - 2 * S.universalPartnerHoleMissingMass r p x -
        S.universalPartnerCommonMissingMass r p x) * S.universalRootDeficit r x := by
    dsimp only [L, E, H, U]
    nlinarith only [hx, hBx, hratio]
  have hpositive : 0 < (1 + m) * (L - S.universalPartnerHoleMissingMass r p x) :=
    mul_pos hdelta (sub_pos.mpr hax)
  have hcoef : 0 < L + E - 2 * S.universalPartnerHoleMissingMass r p x -
      S.universalPartnerCommonMissingMass r p x := by
    by_contra hn
    have hp := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hd0
    linarith only [hpositive, hbase, hp]
  have hcoef' : 0 < L + E - 2 * S.universalPartnerHoleMissingMass r p x := by
    linarith only [hcoef, hk]
  have hkd := mul_nonneg hk hd0
  have htwod : 1 + m < 2 * S.universalRootDeficit r x := by
    by_contra hn
    have hp := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hcoef'.le
    have hgap := mul_pos hdelta (sub_pos.mpr hEL)
    nlinarith only [hbase, hp, hgap, hkd]
  have hlift := mul_nonneg (sub_nonneg.mpr hown) (sub_nonneg.mpr htwod.le)
  refine ⟨measureReal_nonneg, ?_, ?_⟩
  · linarith only [hown, hcoef']
  · change (1 + m) * (L - S.ownIndependentMass x) ≤
      (L + E - 2 * S.ownIndependentMass x) * S.universalRootDeficit r x
    nlinarith only [hbase, hlift, hkd]
private theorem private_source_triangle
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    let J := S.reverseCompulsorySource {p}
    let G := PhysicalCliqueRepresentative.edgeIndicator
      (Function.uncurry (PhysicalRepresentative.adjacency W m))
    ∀ᵐ q ∂(μ.restrict J).prod (μ.restrict J),
      shiftedKernel W m q.1 q.2 + (1 + m) * G q ≤
        (S.universalRootDeficit r q.1 + S.universalRootDeficit r q.2) * G q := by
  dsimp only
  let J := S.reverseCompulsorySource {p}
  let G := PhysicalCliqueRepresentative.edgeIndicator
    (Function.uncurry (PhysicalRepresentative.adjacency W m))
  have hle : (μ.restrict J).prod (μ.restrict J) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hout : ∀ᵐ x ∂μ.restrict J, S.ρ x ≠ r.val := by
    filter_upwards [ae_restrict_of_ae
      (S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell),
      ae_restrict_mem (S.measurableSet_reverseCompulsorySource {p})] with x hx hxJ hxr
    exact hx hxJ (Or.inl (Or.inl hxr))
  filter_upwards [ae_mono hle (S.ae_universal_root_triangle r hW hd hgap hN),
    ae_mono hle (PhysicalRepresentative.charge_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support),
    ae_mono hle (PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support),
    Measure.quasiMeasurePreserving_fst.ae hout,
    Measure.quasiMeasurePreserving_snd.ae hout] with q ht hY hA hx hy
  change shiftedKernel W m q.1 q.2 + (1 + m) * G q ≤
    (S.universalRootDeficit r q.1 + S.universalRootDeficit r q.2) * G q
  have hM := shiftedMoment_eq W m q
  change shiftedKernel W m q.1 q.2 = chargeKernel W q.1 q.2 -
    m * adjacencyKernel W q.1 q.2 at hM
  change adjacencyKernel W q.1 q.2 = G q at hA
  rw [← hY, hA] at hM
  cases he : PhysicalRepresentative.adjacency W m q.1 q.2 with
  | false =>
    have hG : G q = 0 := by
      simp [G, PhysicalCliqueRepresentative.edgeIndicator, Function.uncurry, he]
    have hzero := PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2 he
    rw [hzero, hG] at hM
    simp [hM, hG]
  | true =>
    have hG : G q = 1 := by
      simp [G, PhysicalCliqueRepresentative.edgeIndicator, Function.uncurry, he]
    have htriangle := ht hx hy he
    rw [hG] at hM ⊢
    dsimp only [universalRootDeficit]
    linarith only [htriangle, hM]
namespace ReverseRecovery
variable {S : SelectedHighLowStructure W m} (R : S.ReverseRecovery)
theorem empty_sat_corner_source_geometry (r p : S.I) (hr : R.plateau = {r})
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    let H := S.universalPartnerHoleRegion r p
    let U := S.universalPartnerCommonRegion r p
    let J := S.reverseCompulsorySource {p}
    let D := (1 - m - 4 * (c - m * d)) / (1 + m)
    let L := μ.real H + μ.real U - D
    let E := D - S.originalAtomMass r
    let a := S.ownIndependentMass
    let deficit := S.universalRootDeficit r
    let Sigma := ∫ x in U, -(S.rootChargeRow r x + S.rootChargeRow p x) ∂μ
    let G := PhysicalCliqueRepresentative.edgeIndicator
      (Function.uncurry (PhysicalRepresentative.adjacency W m))
    0 < L → E < L →
      (∀ᵐ x ∂μ.restrict H, S.universalPartnerHoleMissingMass r p x < L) →
      MeasurableSet J ∧ 0 < μ.real J ∧ S.originalAtomMass p + μ.real J < S.originalAtomMass r ∧
        0 ≤ Sigma ∧ Measurable a ∧ Integrable a (μ.restrict J) ∧
        Integrable deficit (μ.restrict J) ∧
        Integrable (fun x => a x * deficit x) (μ.restrict J) ∧
        (∀ᵐ x ∂μ.restrict J, 0 ≤ a x ∧ 2 * a x < L + E ∧
          (1 + m) * (L - a x) ≤ (L + E - 2 * a x) * deficit x) ∧
        (∫ x in J, deficit x ∂μ) ≤ (1 + m) * (μ.real J - L) - Sigma ∧
        (∀ᵐ x ∂μ.restrict J, (∫ y in J, G (x, y) ∂μ) = μ.real J - a x) ∧
        (∀ᵐ q ∂(μ.restrict J).prod (μ.restrict J),
          shiftedKernel W m q.1 q.2 + (1 + m) * G q ≤
            (deficit q.1 + deficit q.2) * G q) := by
  dsimp only
  intro hL hEL hsmall
  let J := S.reverseCompulsorySource {p}
  let U := S.universalPartnerCommonRegion r p
  let D := (1 - m - 4 * (c - m * d)) / (1 + m)
  let L := μ.real (S.universalPartnerHoleRegion r p) + μ.real U - D
  let Sigma := ∫ x in U, -(S.rootChargeRow r x + S.rootChargeRow p x) ∂μ
  have hN := R.empty_source_head_neutral r hr hW hd hgap hnull
  obtain ⟨hJ, hmass⟩ := R.saturated_empty_source_private_mass r p hpair hr hW hd hgap hell hnull
  obtain ⟨hSigma, hbudget⟩ := private_source_deficit_budget S r p hpair hW hd hgap hell hN
  change 0 < L at hL
  change (∫ x in J, S.universalRootDeficit r x ∂μ) ≤
    (1 + m) * (μ.real J - L) - Sigma at hbudget
  have hnonnegative : 0 ≤ ∫ x in J, S.universalRootDeficit r x ∂μ :=
    integral_nonneg (fun x => (S.universalRootDeficit_mem_Icc r x).1)
  have hdelta : 0 < 1 + m := by linarith only [hell]
  have hj : 0 < μ.real J := by
    have hge : L ≤ μ.real J := by
      by_contra hn
      have hp := mul_neg_of_pos_of_neg hdelta (sub_neg.mpr (lt_of_not_ge hn))
      linarith only [hbudget, hSigma, hnonnegative, hp]
    exact hL.trans_le hge
  obtain ⟨ha, had⟩ := integrable_source_marks S r
  refine ⟨hJ, hj, hmass, hSigma, S.measurable_ownIndependentMass, ha.integrableOn,
    (S.integrable_universalRootDeficit r).integrableOn, had.integrableOn, ?_, hbudget,
    ae_private_source_graph_marginal r p hpair hW hd hgap hell,
    private_source_triangle S r p hpair hW hd hgap hell hN⟩
  exact private_source_row_data S r p hpair hW hd hgap hell hN hL hEL hsmall
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedEmptySatCornerCancellation
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def emptySatPrivateEdgeMass (S : SelectedHighLowStructure W m) (p : S.I) : ℝ :=
  (∫ z, PhysicalCliqueRepresentative.edgeIndicator
    (Function.uncurry (PhysicalRepresentative.adjacency W m)) z
      ∂(μ.restrict (S.reverseCompulsorySource {p})).prod
        (μ.restrict (S.reverseCompulsorySource {p}))) / 2
def emptySatPrivateCharge (S : SelectedHighLowStructure W m) (p : S.I) : ℝ :=
  (∫ z, PhysicalRepresentative.charge W m z.1 z.2
    ∂(μ.restrict (S.reverseCompulsorySource {p})).prod
      (μ.restrict (S.reverseCompulsorySource {p}))) / 2
def emptySatPrivateSelectorRefund (S : SelectedHighLowStructure W m) (r p : S.I) : ℝ :=
  S.originalAtomMass r * μ.real (S.reverseCompulsorySource {p}) -
    S.emptySatPrivateEdgeMass p
def emptySatPrivateSelectorCharge (S : SelectedHighLowStructure W m) (r p : S.I) : ℝ :=
  S.emptySatPrivateCharge p + S.originalAtomMass r *
    ∫ x in S.reverseCompulsorySource {p}, S.rootChargeRow r x ∂μ
def emptySatPrivateStar (S : SelectedHighLowStructure W m) (p : S.I) (x : Ω) : ℝ :=
  ∫ z in S.reverseCompulsorySource {p}, PhysicalRepresentative.charge W m z x ∂μ
def emptySatPrivateRestCharge (S : SelectedHighLowStructure W m) (r p : S.I) : ℝ :=
  ∫ x in (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) ∪
    S.reverseCompulsorySource {p})ᶜ, S.emptySatPrivateStar p x ∂μ
def emptySatPrivateContextCharge (S : SelectedHighLowStructure W m) (r p : S.I)
    (n : ℕ) (v : Fin n → Ω) : ℝ :=
  let Q := (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) ∪
    S.reverseCompulsorySource {p})ᶜ
  PhysicalPrimal.charge ((Q ×ˢ Q).indicator
    (Function.uncurry (PhysicalRepresentative.charge W m))) v
def emptySatPrivateContextStar (S : SelectedHighLowStructure W m) (r p : S.I)
    (n : ℕ) (v : Fin n → Ω) : ℝ :=
  let Q := (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) ∪
    S.reverseCompulsorySource {p})ᶜ
  ∑ i, Q.indicator (S.emptySatPrivateStar p) (v i)
def emptySatPrivateRootStar (S : SelectedHighLowStructure W m) (r p : S.I)
    (n : ℕ) (v : Fin n → Ω) : ℝ :=
  let Q := (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) ∪
    S.reverseCompulsorySource {p})ᶜ
  ∑ i, Q.indicator (S.rootChargeRow r) (v i)
omit [MeasurableSpace Ω] in
private def context_indices {n : ℕ} (Q : Set Ω) (v : Fin n → Ω) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => v i ∈ Q)
omit [MeasurableSpace Ω] in
private theorem mem_context_indices {n : ℕ} (Q : Set Ω) (v : Fin n → Ω) (i : Fin n) :
    i ∈ context_indices Q v ↔ v i ∈ Q := by
  classical
  simp only [context_indices, Finset.mem_filter, Finset.mem_univ, true_and]
omit [MeasurableSpace Ω] in
private theorem sum_context_enumeration {n : ℕ} {M : Type*} [AddCommMonoid M]
    (E : Finset (Fin n)) (f : Fin n → M) :
    (∑ i : Fin E.card, f (E.orderEmbOfFin rfl i)) = ∑ i ∈ E, f i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ E rfl]
  rw [Finset.sum_map]
  rfl
omit [MeasurableSpace Ω] in
private theorem charge_context_tuple (Y : Ω × Ω → ℝ) {n : ℕ} (v : Fin n → Ω) :
    PhysicalPrimal.charge Y v = FiniteArity.tupleCharge (fun x y => Y (x, y)) v := by
  exact MultipartiteHeadPrice.physicalCharge_eq_tupleCharge (fun x y => Y (x, y)) v
omit [MeasurableSpace Ω] in
private theorem charge_context_filter (Q : Set Ω) (Y : Ω × Ω → ℝ)
    {n : ℕ} (v : Fin n → Ω) :
    let E := context_indices Q v
    PhysicalPrimal.charge Y (fun i => v (E.orderEmbOfFin rfl i)) =
      PhysicalPrimal.charge ((Q ×ˢ Q).indicator Y) v := by
  classical
  dsimp only
  let E := context_indices Q v
  rw [charge_context_tuple, charge_context_tuple]
  unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  congr 1
  have hinner (i : Fin E.card) :
      (∑ j : Fin E.card, if i = j then 0 else
        Y (v (E.orderEmbOfFin rfl i), v (E.orderEmbOfFin rfl j))) =
      ∑ j ∈ E, if E.orderEmbOfFin rfl i = j then 0 else
        Y (v (E.orderEmbOfFin rfl i), v j) := by
    convert sum_context_enumeration E (fun j =>
      if E.orderEmbOfFin rfl i = j then 0 else Y (v (E.orderEmbOfFin rfl i), v j)) using 1
    simp only [(E.orderEmbOfFin rfl).injective.eq_iff]
  rw [show (∑ i : Fin E.card, ∑ j : Fin E.card, if i = j then 0 else
      Y (v (E.orderEmbOfFin rfl i), v (E.orderEmbOfFin rfl j))) =
        ∑ i : Fin E.card, ∑ j ∈ E,
          if E.orderEmbOfFin rfl i = j then 0 else
            Y (v (E.orderEmbOfFin rfl i), v j) from
      Finset.sum_congr rfl (fun i _ => hinner i),
    sum_context_enumeration E (fun i => ∑ j ∈ E, if i = j then 0 else Y (v i, v j))]
  change (∑ i ∈ Finset.univ.filter (fun i => v i ∈ Q),
    ∑ j ∈ Finset.univ.filter (fun j => v j ∈ Q), if i = j then 0 else Y (v i, v j)) = _
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : v i ∈ Q
  · simp only [hi, ite_true]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : v j ∈ Q <;> by_cases hij : i = j <;>
      simp [Set.indicator, mem_prod, hi, hj, hij]
  · simp [hi, Set.indicator, mem_prod]
omit [MeasurableSpace Ω] in
private theorem sum_context_filter (Q : Set Ω) (f : Ω → ℝ)
    {n : ℕ} (v : Fin n → Ω) :
    let E := context_indices Q v
    (∑ i, f (v (E.orderEmbOfFin rfl i))) = ∑ i, Q.indicator f (v i) := by
  classical
  dsimp only
  rw [sum_context_enumeration (context_indices Q v)
    (fun i => f (v i))]
  unfold context_indices
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl (fun i _ => by rfl)
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
namespace UniversalPhysicalPrimal
theorem ae_emptySat_subtuple_charge_le_one {S : SelectedHighLowStructure W m}
    {r : S.I} {d c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ k (e : Fin k ↪ Fin n),
      PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m))
        (fun i => v (e i)) ≤ 1 := by
  let G := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  have htest : ∀ k, 2 ≤ k → ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro k _
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic k]
      with v hv hclique
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hclique
  obtain ⟨Z, _, hZ0, _, _, hlicense⟩ :=
    PhysicalCliqueRepresentative.exists_common_pair_null μ
      (PhysicalRepresentative.measurable_adjacency W m)
      (PhysicalRepresentative.measurable_charge W m) 3 (by norm_num)
      (fun q => PhysicalRepresentative.charge_bound W m q.1 q.2) htest
  have havoid : ∀ᵐ v ∂P.laws n, ∀ i j, i ≠ j → (v i, v j) ∉ Z :=
    PhysicalPrimal.ae_all_pairs_of_balance P.laws _ P.feasible.2.2.2 _
      (ae_restrict_of_ae (compl_mem_ae_iff.mpr hZ0)) n
  filter_upwards [havoid, P.feasible.2.2.1 n] with v hv hc k e
  apply hlicense k (fun i => v (e i))
  · intro i j hij
    exact hc (e i) (e j) (fun h => hij (e.injective h))
  · intro i j hij
    exact hv (e i) (e j) (fun h => hij (e.injective h))
end UniversalPhysicalPrimal
namespace ReverseRecovery
theorem empty_source_selector_bounds {S : SelectedHighLowStructure W m}
    (R : S.ReverseRecovery) (r p : S.I) (hr : R.plateau = {r})
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) :
    let H := S.universalPartnerHoleRegion r p
    let U := S.universalPartnerCommonRegion r p
    let D := (1 - m - 4 * (c - m * d)) / (1 + m)
    let L := μ.real H + μ.real U - D
    let E := D - S.originalAtomMass r
    0 < L → E < L →
      (∀ᵐ x ∂μ.restrict H, S.universalPartnerHoleMissingMass r p x < L) →
      0 < S.emptySatPrivateSelectorRefund r p ∧
        S.emptySatPrivateSelectorRefund r p ≤
          S.originalAtomMass r * μ.real (S.reverseCompulsorySource {p}) ∧
        S.emptySatPrivateSelectorCharge r p ≤ S.emptySatPrivateSelectorRefund r p ∧
        (-m) * S.originalAtomMass r * μ.real (S.reverseCompulsorySource {p}) / 2 <
          S.emptySatPrivateSelectorCharge r p := by
  dsimp only
  intro hL hEL hsmall
  let A := S.originalAtomMass r
  let J := S.reverseCompulsorySource {p}
  let j := μ.real J
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let L := μ.real H + μ.real U - (1 - m - 4 * (c - m * d)) / (1 + m)
  let Sigma := ∫ x in U, -(S.rootChargeRow r x + S.rootChargeRow p x) ∂μ
  let G := PhysicalCliqueRepresentative.edgeIndicator
    (Function.uncurry (PhysicalRepresentative.adjacency W m))
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  let e := S.emptySatPrivateEdgeMass p
  let CJ := S.emptySatPrivateCharge p
  let K := S.emptySatPrivateSelectorRefund r p
  let C0 := S.emptySatPrivateSelectorCharge r p
  let nu := μ.restrict J
  obtain ⟨hJ, hj, hmass, hSigma, _, _, hdint, _, _, hbudget, _, _⟩ :=
    R.empty_sat_corner_source_geometry r p hr hpair hW hd hgap hell hnull hL hEL hsmall
  change 0 < j at hj
  have hb : 0 ≤ S.originalAtomMass p := measureReal_nonneg
  have hjA : j < A := by change S.originalAtomMass p + j < A at hmass; linarith
  have hA : 0 < A := hj.trans hjA
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hellpos : 0 < -m := neg_pos.mpr hm
  have hG : Integrable G (nu.prod nu) := by
    apply Integrable.of_bound
      (PhysicalCliqueRepresentative.measurable_edgeIndicator
        (PhysicalRepresentative.measurable_adjacency W m)).aestronglyMeasurable 1
    exact Eventually.of_forall (fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (PhysicalCliqueRepresentative.edgeIndicator_bounds _ _).1]
      exact (PhysicalCliqueRepresentative.edgeIndicator_bounds _ _).2)
  have hY : Integrable Y (nu.prod nu) := Integrable.of_bound
    (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
    (Eventually.of_forall (fun q => by
      change ‖PhysicalRepresentative.charge W m q.1 q.2‖ ≤ 3
      simpa only [Real.norm_eq_abs] using
        PhysicalRepresentative.charge_bound W m q.1 q.2))
  have he0 : 0 ≤ e := by
    apply div_nonneg _ (by norm_num)
    exact integral_nonneg (fun q =>
      (PhysicalCliqueRepresentative.edgeIndicator_bounds _ q).1)
  have heupper : 2 * e ≤ j ^ 2 := by
    have hi := integral_mono_ae hG (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun q =>
        (PhysicalCliqueRepresentative.edgeIndicator_bounds _ q).2))
    have hmassprod : (nu.prod nu).real univ = j ^ 2 := by
      rw [← univ_prod_univ, measureReal_prod_prod]
      simp only [nu, measureReal_restrict_apply_univ, j, pow_two]
    rw [integral_const, smul_eq_mul, mul_one, hmassprod] at hi
    change (∫ q, G q ∂nu.prod nu) ≤ j ^ 2 at hi
    change 2 * ((∫ q, G q ∂nu.prod nu) / 2) ≤ j ^ 2
    linarith only [hi]
  have hCJ : m * e ≤ CJ := by
    have hle : ∀ᵐ q ∂nu.prod nu, m * G q ≤ Y q := by
      have hdom : nu.prod nu ≤ μ.prod μ :=
        Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
      filter_upwards [ae_mono hdom hW.moment_mem,
        ae_mono hdom (PhysicalRepresentative.charge_ae_eq W m
          (hW.strict_gap_structure hd hgap).strict_support),
        ae_mono hdom (PhysicalRepresentative.adjacency_moment_ae_eq W m
          (hW.strict_gap_structure hd hgap).strict_support)] with q hM hYq hGq
      have heq := shiftedMoment_eq W m q
      change shiftedKernel W m q.1 q.2 = chargeKernel W q.1 q.2 -
        m * adjacencyKernel W q.1 q.2 at heq
      change adjacencyKernel W q.1 q.2 = G q at hGq
      rw [← hYq, hGq] at heq
      change shiftedKernel W m q.1 q.2 = Y q - m * G q at heq
      change m * G q ≤ Y q
      have hn : 0 ≤ shiftedKernel W m q.1 q.2 := hM.1
      linarith only [hn, heq]
    have hi := integral_mono_ae (hG.const_mul m) hY hle
    rw [integral_const_mul] at hi
    change m * ((∫ q, G q ∂nu.prod nu) / 2) ≤
      (∫ q, Y q ∂nu.prod nu) / 2
    linarith only [hi]
  have hbeta : Integrable (S.rootChargeRow r) nu := by
    apply Integrable.of_bound (S.measurable_rootChargeRow r).aestronglyMeasurable 3
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(S.rootChargeRow_mem_Icc r x).1,
        (S.rootChargeRow_mem_Icc r x).2.trans (by norm_num)⟩)
  have hbetaeq : (∫ x in J, S.rootChargeRow r x ∂μ) =
      j - ∫ x in J, S.universalRootDeficit r x ∂μ := by
    have hi := integral_sub (integrable_const (μ := nu) (1 : ℝ)) hbeta
    change (∫ x in J, S.universalRootDeficit r x ∂μ) = _ at hi
    rw [integral_const, smul_eq_mul, mul_one] at hi
    rw [show nu.real univ = j by simp only [nu, measureReal_restrict_apply_univ, j]] at hi
    change (∫ x in J, S.universalRootDeficit r x ∂μ) =
      j - ∫ x in J, S.rootChargeRow r x ∂μ at hi
    linarith only [hi]
  have hC0 : C0 = CJ + A * (j - ∫ x in J, S.universalRootDeficit r x ∂μ) := by
    exact congrArg (fun x => CJ + A * x) hbetaeq
  have hK : K = A * j - e := rfl
  have hKpos : 0 < K := by
    have hprod := mul_pos hj (sub_pos.mpr hjA)
    rw [hK]
    nlinarith only [heupper, hprod, sq_nonneg j]
  have hKcap : K ≤ A * j := by rw [hK]; linarith only [he0]
  have hC0K : C0 ≤ K := R.empty_source_private_selector_bound r p hpair hr
    hW hd hgap hell hnull
  have hpaid := mul_le_mul_of_nonneg_left hbudget hA.le
  have hepaid := mul_le_mul_of_nonpos_left heupper hm.le
  have hsigpaid := mul_nonneg hA.le hSigma
  have hcross := mul_pos hellpos (mul_pos hj (sub_pos.mpr hjA))
  have hLP := mul_pos hA (mul_pos (show 0 < 1 + m by linarith only [hell]) hL)
  have hC0pos : (-m) * A * j / 2 < C0 := by
    change (∫ x in J, S.universalRootDeficit r x ∂μ) ≤
      (1 + m) * (j - L) - Sigma at hbudget
    change A * (∫ x in J, S.universalRootDeficit r x ∂μ) ≤
      A * ((1 + m) * (j - L) - Sigma) at hpaid
    rw [hC0]
    nlinarith only [hCJ, hepaid, hpaid, hsigpaid, hcross, hLP]
  exact ⟨hKpos, hKcap, hC0K, hC0pos⟩
end ReverseRecovery
namespace UniversalPhysicalPrimal
def emptySatPrivateDeletionSlack {S : SelectedHighLowStructure W m} {r : S.I} {c : ℝ}
    (P : S.UniversalPhysicalPrimal r c) (p : S.I) : ℝ :=
  ∑ n ∈ Finset.range (P.orderCap + 1),
    ∫ v, 1 - S.emptySatPrivateContextCharge r p n v ∂P.emptySatHoleLaws p n
theorem ae_emptySat_private_context_charge_le_one {S : SelectedHighLowStructure W m}
    {r : S.I} {d c : ℝ} (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, S.emptySatPrivateContextCharge r p n v ≤ 1 := by
  classical
  let Q := (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) ∪
    S.reverseCompulsorySource {p})ᶜ
  filter_upwards [P.ae_emptySat_subtuple_charge_le_one hW hd hgap n] with v hv
  let E := context_indices Q v
  have hb := hv E.card (E.orderEmbOfFin rfl).toEmbedding
  have he := charge_context_filter Q
    (Function.uncurry (PhysicalRepresentative.charge W m)) v
  dsimp only at he
  dsimp only [E] at hb
  exact he.symm.le.trans hb
theorem emptySatPrivateDeletionSlack_nonneg {S : SelectedHighLowStructure W m}
    {r : S.I} {d c : ℝ} (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 ≤ P.emptySatPrivateDeletionSlack p := by
  apply Finset.sum_nonneg
  intro n _
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae
    (P.ae_emptySat_private_context_charge_le_one p hW hd hgap n)] with v hv
  exact sub_nonneg.mpr hv
end UniversalPhysicalPrimal
namespace ReverseRecovery
theorem ae_emptySat_context_selector_sum {S : SelectedHighLowStructure W m}
    (R : S.ReverseRecovery) (r p : S.I) (hr : R.plateau = {r})
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (P : S.UniversalPhysicalPrimal r c) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hnull : μ (S.reverseCompulsorySource R.plateau) = 0) (n : ℕ) :
    ∀ᵐ v ∂P.laws n,
      S.emptySatPrivateSelectorCharge r p +
        S.originalAtomMass r * S.emptySatPrivateContextStar r p n v ≤
      S.emptySatPrivateSelectorRefund r p *
        (1 - S.emptySatPrivateContextCharge r p n v - S.emptySatPrivateRootStar r p n v) := by
  classical
  let Q := (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}) ∪
    S.reverseCompulsorySource {p})ᶜ
  filter_upwards [R.empty_source_context_selector r p hr hpair P hW hd hgap hell hnull n]
    with v hv
  let E := context_indices Q v
  have hQ : ∀ i : Fin E.card, v (E.orderEmbOfFin rfl i) ∈ Q := by
    intro i
    have he := E.orderEmbOfFin_mem rfl i
    exact (mem_context_indices Q v _).mp he
  have hb := hv E.card (E.orderEmbOfFin rfl).toEmbedding hQ
  have hcharge := charge_context_filter Q
    (Function.uncurry (PhysicalRepresentative.charge W m)) v
  have hroot := sum_context_filter Q (S.rootChargeRow r) v
  have hstar := sum_context_filter Q (S.emptySatPrivateStar p) v
  dsimp only at hcharge hroot hstar
  conv_lhs at hstar => simp only [emptySatPrivateStar]
  change S.emptySatPrivateCharge p + S.originalAtomMass r *
      (∫ x in S.reverseCompulsorySource {p}, S.rootChargeRow r x ∂μ) +
      S.originalAtomMass r * (∑ i, ∫ x in S.reverseCompulsorySource {p},
        PhysicalRepresentative.charge W m x (v (E.orderEmbOfFin rfl i)) ∂μ) ≤
    S.emptySatPrivateSelectorRefund r p *
      (1 - PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m))
        (fun i => v (E.orderEmbOfFin rfl i)) -
          ∑ i, S.rootChargeRow r (v (E.orderEmbOfFin rfl i))) at hb
  dsimp only [E] at hb
  have hleft : S.emptySatPrivateSelectorCharge r p +
      S.originalAtomMass r * S.emptySatPrivateContextStar r p n v =
      S.emptySatPrivateCharge p + S.originalAtomMass r *
        (∫ x in S.reverseCompulsorySource {p}, S.rootChargeRow r x ∂μ) +
        S.originalAtomMass r * (∑ i, ∫ x in S.reverseCompulsorySource {p},
          PhysicalRepresentative.charge W m x (v (E.orderEmbOfFin rfl i)) ∂μ) :=
    congrArg (fun t => S.emptySatPrivateCharge p + S.originalAtomMass r *
      (∫ x in S.reverseCompulsorySource {p}, S.rootChargeRow r x ∂μ) +
        S.originalAtomMass r * t) hstar.symm
  have hright : S.emptySatPrivateSelectorRefund r p *
      (1 - PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m))
        (fun i => v (E.orderEmbOfFin rfl i)) -
          ∑ i, S.rootChargeRow r (v (E.orderEmbOfFin rfl i))) =
      S.emptySatPrivateSelectorRefund r p *
        (1 - S.emptySatPrivateContextCharge r p n v -
          S.emptySatPrivateRootStar r p n v) :=
    congrArg (fun t => S.emptySatPrivateSelectorRefund r p * t)
      (congrArg₂ (fun a b : ℝ => a - b) (congrArg (fun a : ℝ => 1 - a) hcharge) hroot)
  exact hleft.le.trans (hb.trans_eq hright)
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedEmptySatCornerCounts
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def emptySatRootPartnerEvent (S : SelectedHighLowStructure W m) (r p : S.I) (n : ℕ) :
    Set (Fin n → Ω) :=
  {v | (∃ i, S.ρ (v i) = r.val) ∧ ∃ i, S.ρ (v i) = p.val}
def emptySatRootNoPartnerEvent (S : SelectedHighLowStructure W m) (r p : S.I) (n : ℕ) :
    Set (Fin n → Ω) :=
  {v | (∃ i, S.ρ (v i) = r.val) ∧ ∀ i, S.ρ (v i) ≠ p.val}
theorem measurableSet_emptySatRootPartnerEvent (S : SelectedHighLowStructure W m)
    (r p : S.I) (n : ℕ) : MeasurableSet (S.emptySatRootPartnerEvent r p n) := by
  have hr := MeasurableSet.iUnion (fun i : Fin n =>
    (S.hfibers r.val r.property).1.preimage (measurable_pi_apply i))
  have hp := MeasurableSet.iUnion (fun i : Fin n =>
    (S.hfibers p.val p.property).1.preimage (measurable_pi_apply i))
  convert hr.inter hp using 1
  ext v
  simp [emptySatRootPartnerEvent]
theorem measurableSet_emptySatRootNoPartnerEvent (S : SelectedHighLowStructure W m)
    (r p : S.I) (n : ℕ) : MeasurableSet (S.emptySatRootNoPartnerEvent r p n) := by
  have hr := MeasurableSet.iUnion (fun i : Fin n =>
    (S.hfibers r.val r.property).1.preimage (measurable_pi_apply i))
  have hp := MeasurableSet.iInter (fun i : Fin n =>
    ((S.hfibers p.val p.property).1.preimage (measurable_pi_apply i)).compl)
  convert hr.inter hp using 1
  ext v
  simp [emptySatRootNoPartnerEvent]
namespace UniversalPhysicalPrimal
variable {S : SelectedHighLowStructure W m} {r : S.I} {c : ℝ}
def emptySatRootPartnerLaws (P : S.UniversalPhysicalPrimal r c) (p : S.I) :
    PhysicalPrimal.Laws Ω :=
  fun n => (P.laws n).restrict (S.emptySatRootPartnerEvent r p n)
def emptySatRootNoPartnerLaws (P : S.UniversalPhysicalPrimal r c) (p : S.I) :
    PhysicalPrimal.Laws Ω :=
  fun n => (P.laws n).restrict (S.emptySatRootNoPartnerEvent r p n)
instance (P : S.UniversalPhysicalPrimal r c) (p : S.I) (n : ℕ) :
    IsFiniteMeasure (P.emptySatRootPartnerLaws p n) := by
  have := P.finite n
  dsimp [emptySatRootPartnerLaws]
  infer_instance
instance (P : S.UniversalPhysicalPrimal r c) (p : S.I) (n : ℕ) :
    IsFiniteMeasure (P.emptySatRootNoPartnerLaws p n) := by
  have := P.finite n
  dsimp [emptySatRootNoPartnerLaws]
  infer_instance
def emptySatRootPartnerCost (P : S.UniversalPhysicalPrimal r c) (p : S.I) : ℝ :=
  PhysicalPrimal.cost (P.emptySatRootPartnerLaws p)
def emptySatRootNoPartnerCost (P : S.UniversalPhysicalPrimal r c) (p : S.I) : ℝ :=
  PhysicalPrimal.cost (P.emptySatRootNoPartnerLaws p)
def emptySatRootPartnerCommonOccupation (P : S.UniversalPhysicalPrimal r c) (p : S.I) :
    Measure Ω :=
  (PhysicalPrimal.firstOccupation (P.emptySatRootPartnerLaws p)).restrict
    (S.universalPartnerCommonRegion r p)
theorem emptySatRootPartnerLaws_capped (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (n : ℕ) (hn : n < 2 ∨ P.orderCap < n) : P.emptySatRootPartnerLaws p n = 0 := by
  simp [emptySatRootPartnerLaws, P.capped n hn]
theorem emptySatRootNoPartnerLaws_capped (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (n : ℕ) (hn : n < 2 ∨ P.orderCap < n) : P.emptySatRootNoPartnerLaws p n = 0 := by
  simp [emptySatRootNoPartnerLaws, P.capped n hn]
private theorem firstOccupation_mono (η ν : PhysicalPrimal.Laws Ω)
    (h : ∀ n, η n ≤ ν n) : PhysicalPrimal.firstOccupation η ≤
      PhysicalPrimal.firstOccupation ν := by
  intro B
  simp only [PhysicalPrimal.firstOccupation, Measure.sum_apply_of_countable]
  apply ENNReal.tsum_le_tsum
  intro n
  simp only [PhysicalPrimal.orderFirstOccupation, Measure.finsetSum_apply]
  apply Finset.sum_le_sum
  intro i _
  exact Measure.map_mono (h n) (measurable_pi_apply i) B
theorem emptySatRootPartnerCommonOccupation_le (P : S.UniversalPhysicalPrimal r c)
    (p : S.I) : P.emptySatRootPartnerCommonOccupation p ≤ μ := by
  apply le_trans Measure.restrict_le_self
  apply le_trans (firstOccupation_mono _ P.laws (fun _ => Measure.restrict_le_self))
  exact (PhysicalPrimal.firstOccupation_le_fst_of_balance P.laws _ P.feasible.1
    P.feasible.2.1 P.feasible.2.2.2).trans (PhysicalPrimal.graphDemand_fst_le μ _)
instance (P : S.UniversalPhysicalPrimal r c) (p : S.I) :
    IsFiniteMeasure (P.emptySatRootPartnerCommonOccupation p) :=
  isFiniteMeasure_of_le μ (P.emptySatRootPartnerCommonOccupation_le p)
private theorem cost_eq_sum_of_cap (N : ℕ) (η : PhysicalPrimal.Laws Ω)
    (hcap : ∀ n, N < n → η n = 0) :
    PhysicalPrimal.cost η = ∑ n ∈ Finset.range (N + 1), (η n).real univ := by
  rw [PhysicalPrimal.cost, tsum_eq_sum (s := Finset.range (N + 1))]
  intro n hn
  have hn' : N < n := by simp only [Finset.mem_range] at hn; omega
  simp [hcap n hn']
omit [MeasurableSpace Ω] in
private theorem tupleCount_zero {n : ℕ} (I : Set Ω) (v : Fin n → Ω)
    (h : ∀ i, v i ∉ I) : PhysicalPrimal.tupleCount I v = 0 := by
  simp [PhysicalPrimal.tupleCount, h]
omit [MeasurableSpace Ω] in
private theorem root_counts_indicator {n : ℕ} (I B : Set Ω) (v : Fin n → Ω)
    (hI : ∀ i j, v i ∈ I → v j ∈ I → i = j)
    (hB : ∀ i j, v i ∈ B → v j ∈ B → i = j) :
    (PhysicalPrimal.tupleCount I v : ℝ) * PhysicalPrimal.tupleCount B v =
      {v : Fin n → Ω | (∃ i, v i ∈ I) ∧ ∃ i, v i ∈ B}.indicator
        (fun _ => (1 : ℝ)) v := by
  by_cases hi : ∃ i, v i ∈ I
  · have hi1 : PhysicalPrimal.tupleCount I v = 1 :=
      PhysicalPrimal.tupleCount_eq_one_of_unique I v
        (by obtain ⟨i, hi⟩ := hi; exact ⟨i, hi, fun j hj => hI j i hj hi⟩)
    by_cases hb : ∃ i, v i ∈ B
    · have hb1 : PhysicalPrimal.tupleCount B v = 1 :=
        PhysicalPrimal.tupleCount_eq_one_of_unique B v
          (by obtain ⟨i, hi⟩ := hb; exact ⟨i, hi, fun j hj => hB j i hj hi⟩)
      simp [hi1, hb1, hi, hb]
    · have hb0 := tupleCount_zero B v (by simpa only [not_exists] using hb)
      simp [hb0, hb]
  · have hi0 := tupleCount_zero I v (by simpa only [not_exists] using hi)
    simp [hi0, hi]
end UniversalPhysicalPrimal
end Erdos1017.CappedModel.SelectedHighLowStructure
namespace Erdos1017.CappedModel.SelectedHighLowStructure.UniversalPhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {r : S.I} {c : ℝ}
theorem emptySatRootPartnerCost_eq (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpr : p ≠ r) {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    P.emptySatRootPartnerCost p = S.originalAtomMass r * S.originalAtomMass p := by
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let I := {x | S.ρ x = r.val}
  let B := {x | S.ρ x = p.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hB : MeasurableSet B := (S.hfibers p.val p.property).1
  have hdis : Disjoint I B := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hpr (Subtype.ext (hy.symm.trans hx))
  have hcap : ∀ n, P.orderCap < n → P.laws n = 0 := fun n hn => P.capped n (Or.inr hn)
  have hcross := PhysicalPrimal.countMeasure_cross_moment P.orderCap P.laws I B hI hB
    hdis hcap _ P.feasible.2.2.2
  have hdemand : (PhysicalPrimal.graphDemand μ
      {q | PhysicalRepresentative.adjacency W m q.1 q.2 = true}).real (I ×ˢ B) =
      S.originalAtomMass r * S.originalAtomMass p := by
    have h := congrArg (fun ν : Measure Ω => ν B) P.leaves
    rw [PhysicalPrimal.rootLeaves_apply_of_balance P.laws _ P.feasible.2.2.2 I B hI hB,
      Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul] at h
    have hsub : B ⊆ {x | S.ρ x ≠ r.val} := by
      intro x hx hr
      exact hpr (Subtype.ext (hx.symm.trans hr))
    simpa only [measureReal_def, originalAtomMass, B,
      inter_eq_left.mpr hsub, ENNReal.toReal_mul] using congrArg ENNReal.toReal h
  rw [PhysicalPrimal.integral_countMeasure P.orderCap P.laws I B hI hB] at hcross
  rw [← hdemand, ← hcross, emptySatRootPartnerCost, cost_eq_sum_of_cap P.orderCap _
    (fun n hn => P.emptySatRootPartnerLaws_capped p n (Or.inr hn))]
  apply Finset.sum_congr rfl
  intro n _
  have heq : ∀ᵐ v ∂P.laws n,
      (PhysicalPrimal.tupleCount I v : ℝ) * PhysicalPrimal.tupleCount B v =
        (S.emptySatRootPartnerEvent r p n).indicator (fun _ => (1 : ℝ)) v := by
    filter_upwards [P.unique_root n, P.partner_unique_root p hW hd hgap n] with v hr hp
    exact root_counts_indicator I B v hr hp
  rw [integral_congr_ae heq, integral_indicator (S.measurableSet_emptySatRootPartnerEvent r p n)]
  simp [emptySatRootPartnerLaws]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem restrict_split {V : Type*} [MeasurableSpace V]
    (ρ : Measure V) (A B : Set V) (hB : MeasurableSet B) :
    ρ.restrict A = ρ.restrict (A ∩ B) + ρ.restrict (A ∩ Bᶜ) := by
  simpa only [Measure.restrict_restrict hB, Measure.restrict_restrict hB.compl,
    inter_comm] using (Measure.restrict_add_restrict_compl (μ := ρ.restrict A) hB).symm
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem emptySat_laws_partition (P : S.UniversalPhysicalPrimal r c) (p : S.I) (n : ℕ) :
    P.emptySatRootPartnerLaws p n + P.emptySatRootNoPartnerLaws p n +
      P.emptySatPartnerLaws p n + P.emptySatHoleLaws p n + P.emptySatCommonLaws p n =
        P.laws n := by
  let A : Set (Fin n → Ω) := {v | ∃ i, S.ρ (v i) = r.val}
  let B : Set (Fin n → Ω) := {v | ∃ i, S.ρ (v i) = p.val}
  let C : Set (Fin n → Ω) := {v | ∃ i, v i ∈ S.universalPartnerHoleRegion r p}
  have hA : MeasurableSet A := by
    convert MeasurableSet.iUnion (fun i : Fin n =>
      (S.hfibers r.val r.property).1.preimage (measurable_pi_apply i)) using 1
    ext v
    simp [A]
  have hB : MeasurableSet B := by
    convert MeasurableSet.iUnion (fun i : Fin n =>
      (S.hfibers p.val p.property).1.preimage (measurable_pi_apply i)) using 1
    ext v
    simp [B]
  have hC : MeasurableSet C := by
    convert MeasurableSet.iUnion (fun i : Fin n =>
      (S.measurableSet_universalPartnerHoleRegion r p).preimage (measurable_pi_apply i)) using 1
    ext v
    simp [C]
  have hIP : S.emptySatRootPartnerEvent r p n = A ∩ B := rfl
  have hI : S.emptySatRootNoPartnerEvent r p n = A ∩ Bᶜ := by
    ext v
    simp [A, B, emptySatRootNoPartnerEvent]
  have hP : S.emptySatPartnerEvent r p n = Aᶜ ∩ B := by
    ext v
    simp [A, B, emptySatPartnerEvent]
  have hH : S.emptySatHoleEvent r p n = (Aᶜ ∩ Bᶜ) ∩ C := by
    ext v
    simp only [A, B, C, emptySatHoleEvent, mem_ofPred_eq, mem_inter_iff,
      mem_compl_iff, not_exists]
    aesop
  have hU : S.emptySatCommonEvent r p n = (Aᶜ ∩ Bᶜ) ∩ Cᶜ := by
    ext v
    simp only [A, B, C, emptySatCommonEvent, universalPartnerCommonRegion,
      mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_union, not_exists]
    aesop
  simp only [emptySatRootPartnerLaws, emptySatRootNoPartnerLaws, emptySatPartnerLaws,
    emptySatHoleLaws, emptySatCommonLaws, hIP, hI, hP, hH, hU]
  have h1 := restrict_split (P.laws n) A B hB
  have h2 := restrict_split (P.laws n) Aᶜ B hB
  have h3 := restrict_split (P.laws n) (Aᶜ ∩ Bᶜ) C hC
  calc
    _ = ((P.laws n).restrict (A ∩ B) + (P.laws n).restrict (A ∩ Bᶜ)) +
        ((P.laws n).restrict (Aᶜ ∩ B) +
          ((P.laws n).restrict ((Aᶜ ∩ Bᶜ) ∩ C) +
            (P.laws n).restrict ((Aᶜ ∩ Bᶜ) ∩ Cᶜ))) := by ac_rfl
    _ = (P.laws n).restrict A + (P.laws n).restrict Aᶜ := by rw [← h1, ← h3, ← h2]
    _ = P.laws n := Measure.restrict_add_restrict_compl hA
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem emptySat_cost_partition (P : S.UniversalPhysicalPrimal r c) (p : S.I) :
    c = P.emptySatRootPartnerCost p + P.emptySatRootNoPartnerCost p +
      P.emptySatPartnerCost p + P.emptySatHoleCost p + P.emptySatCommonCost p := by
  have hcap (η : PhysicalPrimal.Laws Ω) (hη : ∀ n, P.orderCap < n → η n = 0) :=
    cost_eq_sum_of_cap P.orderCap η hη
  calc
    c = PhysicalPrimal.cost P.laws := P.cost.symm
    _ = _ := by
      rw [emptySatRootPartnerCost, emptySatRootNoPartnerCost, emptySatPartnerCost,
        emptySatHoleCost, emptySatCommonCost,
        hcap P.laws (fun n hn => P.capped n (Or.inr hn)),
        hcap (P.emptySatRootPartnerLaws p)
          (fun n hn => P.emptySatRootPartnerLaws_capped p n (Or.inr hn)),
        hcap (P.emptySatRootNoPartnerLaws p)
          (fun n hn => P.emptySatRootNoPartnerLaws_capped p n (Or.inr hn)),
        hcap (P.emptySatPartnerLaws p)
          (fun n hn => by simp [emptySatPartnerLaws, P.capped n (Or.inr hn)]),
        hcap (P.emptySatHoleLaws p)
          (fun n hn => by simp [emptySatHoleLaws, P.capped n (Or.inr hn)]),
        hcap (P.emptySatCommonLaws p)
          (fun n hn => by simp [emptySatCommonLaws, P.capped n (Or.inr hn)]),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      have := P.finite n
      have h := congrArg (fun ν : Measure (Fin n → Ω) => ν.real univ)
        (P.emptySat_laws_partition p n)
      simpa only [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)] using h.symm
theorem emptySat_source_parent_facts (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (n : ℕ) :
    ∀ᵐ v ∂P.laws n,
      (∀ i, v i ∈ S.reverseCompulsorySource {p} →
        v i ∈ S.universalPartnerHoleRegion r p) ∧
      (∀ i, v i ∈ S.reverseCompulsorySource {p} →
        S.ρ (v i) ≠ r.val ∧ S.ρ (v i) ≠ p.val) ∧
      ((∃ i, S.ρ (v i) = p.val) → ∀ j, v j ∉ S.reverseCompulsorySource {p}) := by
  have hsource := S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell
  filter_upwards [P.ae_original_vertices _ hsource n,
    P.ae_original_pairs _ (S.ae_root_adjacency p hW hd hgap) n,
    P.feasible.2.2.1 n] with v hv hrow hcl
  have hheads (i : Fin n) (hi : v i ∈ S.reverseCompulsorySource {p}) :
      S.ρ (v i) ≠ r.val ∧ S.ρ (v i) ≠ p.val := by
    have h := hv i hi
    exact ⟨fun he => h (Or.inl (Or.inl he)), fun he => h (Or.inl (Or.inr he))⟩
  refine ⟨hv, hheads, ?_⟩
  rintro ⟨i, hi⟩ j hj
  have hij : i ≠ j := fun he => (hheads j hj).2 (he ▸ hi)
  exact (hv j hj) (Or.inr ((hrow i j hij hi).mp (hcl i j hij)))
theorem emptySatRootNoPartner_source_first_moment (P : S.UniversalPhysicalPrimal r c)
    (p : S.I) (hpair : S.IsSaturatedAtomPair r p) {d : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1) :
    (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      (PhysicalPrimal.tupleCount (S.reverseCompulsorySource {p}) v : ℝ)
        ∂P.emptySatRootNoPartnerLaws p n) =
      S.originalAtomMass r * μ.real (S.reverseCompulsorySource {p}) := by
  classical
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let I := {x | S.ρ x = r.val}
  let J := S.reverseCompulsorySource {p}
  let f := J.indicator (fun _ => (1 : ℝ))
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
  have hf : Measurable f := measurable_const.indicator hJ
  have hK : Integrable (fun z : Ω × Ω => if z.1 ∈ I then f z.2 else 0)
      (PhysicalPrimal.occupation P.laws) := by
    rw [P.feasible.2.2.2]
    have hi : Integrable ((I ×ˢ J).indicator (fun _ => (1 : ℝ)))
        (PhysicalPrimal.graphDemand μ
          {q | PhysicalRepresentative.adjacency W m q.1 q.2 = true}) :=
      (integrable_const (1 : ℝ)).indicator (hI.prod hJ)
    convert hi using 1
    funext z
    by_cases hx : z.1 ∈ I <;> by_cases hy : z.2 ∈ J <;> simp [f, hx, hy]
  have hweighted := PhysicalPrimal.integral_rootLeaves_eq_sum_of_cap P.orderCap P.laws
    (fun n hn => P.capped n (Or.inr hn)) I hI f hf (by
      convert hK using 1
      funext z
      split_ifs <;> rfl)
  have hmass : (μ.restrict {x | S.ρ x ≠ r.val}).real J = μ.real J := by
    have hsets : J ∩ {x | S.ρ x ≠ r.val} =ᵐ[μ] J := by
      filter_upwards [S.ae_partner_compulsorySource_subset_hole r p hpair hW hd hgap hell]
        with x hx
      exact ⟨fun h => h.1, fun h =>
        ⟨h, fun he => hx h (Or.inl (Or.inl he))⟩⟩
    simp only [measureReal_def, Measure.restrict_apply hJ, measure_congr hsets]
  have hleft : (∫ x, f x ∂PhysicalPrimal.rootLeaves P.laws I) =
      S.originalAtomMass r * μ.real J := by
    rw [P.leaves, integral_smul_measure, show (∫ x, f x
      ∂μ.restrict {x | S.ρ x ≠ r.val}) = (μ.restrict {x | S.ρ x ≠ r.val}).real J by
        simp [f, integral_indicator hJ], hmass]
    rfl
  rw [hleft] at hweighted
  change _ = S.originalAtomMass r * μ.real J
  rw [hweighted]
  apply Finset.sum_congr rfl
  intro n _
  rw [emptySatRootNoPartnerLaws, ← integral_indicator
    (S.measurableSet_emptySatRootNoPartnerEvent r p n)]
  apply integral_congr_ae
  filter_upwards [P.emptySat_source_parent_facts p hpair hW hd hgap hell n, P.unique_root n]
    with v hv hroot
  have hsum : ∑ i, f (v i) = (PhysicalPrimal.tupleCount J v : ℝ) := by
    simp [f, Set.indicator, PhysicalPrimal.tupleCount]
  have hdiag : (∑ i, @ite ℝ (v i ∈ I) (Classical.propDecidable _) (f (v i)) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : v i ∈ I
    · have hn : v i ∉ J := fun hj => (hv.2.1 i hj).1 hi
      simp [hi, f, hn]
    · simp [hi]
  rw [hsum, hdiag, sub_zero]
  by_cases hr : ∃ i, S.ρ (v i) = r.val
  · have hcount : PhysicalPrimal.tupleCount I v = 1 :=
      PhysicalPrimal.tupleCount_eq_one_of_unique I v (by
        obtain ⟨i, hi⟩ := hr
        exact ⟨i, hi, fun j hj => hroot j i hj hi⟩)
    by_cases hp : ∃ i, S.ρ (v i) = p.val
    · have hz := tupleCount_zero J v (hv.2.2 hp)
      simp [hz, emptySatRootNoPartnerEvent, hp]
    · simp [hcount, emptySatRootNoPartnerEvent, hr, not_exists.mp hp, J]
  · have hz := tupleCount_zero I v (by simpa only [I, mem_ofPred_eq, not_exists] using hr)
    simp [hz, emptySatRootNoPartnerEvent, hr]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem graphDemand_source_square (p : S.I) :
    (PhysicalPrimal.graphDemand μ
      {q | PhysicalRepresentative.adjacency W m q.1 q.2 = true}).real
        (S.reverseCompulsorySource {p} ×ˢ S.reverseCompulsorySource {p}) =
      ∫ q, PhysicalCliqueRepresentative.edgeIndicator
        (Function.uncurry (PhysicalRepresentative.adjacency W m)) q
          ∂(μ.restrict (S.reverseCompulsorySource {p})).prod
            (μ.restrict (S.reverseCompulsorySource {p})) := by
  let J := S.reverseCompulsorySource {p}
  let E : Set (Ω × Ω) := {q | PhysicalRepresentative.adjacency W m q.1 q.2 = true}
  have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
  have hE : MeasurableSet E :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  change (PhysicalPrimal.graphDemand μ E).real (J ×ˢ J) = _
  have heq : PhysicalCliqueRepresentative.edgeIndicator
      (Function.uncurry (PhysicalRepresentative.adjacency W m)) =
        E.indicator (fun _ => (1 : ℝ)) := by
    funext q
    by_cases h : PhysicalRepresentative.adjacency W m q.1 q.2 = true <;>
      simp [PhysicalCliqueRepresentative.edgeIndicator, E, Set.indicator, Function.uncurry, h]
  rw [heq, integral_indicator hE]
  simp only [PhysicalPrimal.graphDemand, measureReal_def, Measure.restrict_apply (hJ.prod hJ),
    setIntegral_const, smul_eq_mul, mul_one, Measure.prod_restrict,
    Measure.restrict_apply hE]
  simp only [J, inter_comm]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem emptySatRootNoPartner_source_factorial_bound (P : S.UniversalPhysicalPrimal r c)
    (p : S.I) :
    (∑ n ∈ Finset.range (P.orderCap + 1), ∫ v,
      (PhysicalPrimal.tupleCount (S.reverseCompulsorySource {p}) v : ℝ) *
        ((PhysicalPrimal.tupleCount (S.reverseCompulsorySource {p}) v : ℝ) - 1)
          ∂P.emptySatRootNoPartnerLaws p n) ≤
      ∫ q, PhysicalCliqueRepresentative.edgeIndicator
        (Function.uncurry (PhysicalRepresentative.adjacency W m)) q
          ∂(μ.restrict (S.reverseCompulsorySource {p})).prod
            (μ.restrict (S.reverseCompulsorySource {p})) := by
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let J := S.reverseCompulsorySource {p}
  have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
  have hfull := PhysicalPrimal.countMeasure_factorial_moment P.orderCap P.laws J J hJ hJ
    (fun n hn => P.capped n (Or.inr hn)) _ P.feasible.2.2.2
  rw [PhysicalPrimal.integral_countMeasure P.orderCap P.laws J J hJ hJ] at hfull
  rw [← graphDemand_source_square p, ← hfull]
  apply Finset.sum_le_sum
  intro n _
  apply integral_mono_measure Measure.restrict_le_self
  · exact Eventually.of_forall (fun v => by
      change 0 ≤ (PhysicalPrimal.tupleCount J v : ℝ) *
        ((PhysicalPrimal.tupleCount J v : ℝ) - 1)
      by_cases hz : PhysicalPrimal.tupleCount J v = 0
      · simp [hz]
      · apply mul_nonneg (Nat.cast_nonneg _)
        exact sub_nonneg.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)))
  · exact PhysicalPrimal.integrable_count_function (P.laws n) J J hJ hJ
      (fun z => (z.1 : ℝ) * ((z.1 : ℝ) - 1))
omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [MeasurableEq Ω]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem count_minus_pairs_le_one (n : ℕ) :
    (n : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ 1 := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> norm_num
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith)
      (show 0 ≤ (n : ℝ) - 2 by linarith)]
theorem emptySatRootNoPartnerCost_ge (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    S.originalAtomMass r * μ.real (S.reverseCompulsorySource {p}) -
      (∫ q, PhysicalCliqueRepresentative.edgeIndicator
        (Function.uncurry (PhysicalRepresentative.adjacency W m)) q
          ∂(μ.restrict (S.reverseCompulsorySource {p})).prod
            (μ.restrict (S.reverseCompulsorySource {p}))) / 2 ≤
      P.emptySatRootNoPartnerCost p := by
  let J := S.reverseCompulsorySource {p}
  have hJ : MeasurableSet J := S.measurableSet_reverseCompulsorySource {p}
  let ν := PhysicalPrimal.countMeasure P.orderCap (P.emptySatRootNoPartnerLaws p) J J
  have hcount : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ)) ν :=
    PhysicalPrimal.integrable_countMeasure _ _ J J hJ hJ _
  have hpairs : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ) * ((z.1 : ℝ) - 1)) ν :=
    PhysicalPrimal.integrable_countMeasure _ _ J J hJ hJ _
  have hbound := integral_mono_ae (hcount.sub (hpairs.div_const 2))
    (integrable_const (1 : ℝ)) (Eventually.of_forall (fun z : ℕ × ℕ =>
      count_minus_pairs_le_one z.1))
  change (∫ z : ℕ × ℕ, (z.1 : ℝ) - (z.1 : ℝ) * ((z.1 : ℝ) - 1) / 2 ∂ν) ≤
    ∫ _ : ℕ × ℕ, (1 : ℝ) ∂ν at hbound
  rw [integral_sub hcount (hpairs.div_const 2), integral_div, integral_const,
    smul_eq_mul, mul_one, PhysicalPrimal.countMeasure_mass P.orderCap _ J J hJ hJ
      (fun n hn => P.emptySatRootNoPartnerLaws_capped p n (Or.inr hn)),
    PhysicalPrimal.integral_countMeasure P.orderCap _ J J hJ hJ,
    PhysicalPrimal.integral_countMeasure P.orderCap _ J J hJ hJ,
    P.emptySatRootNoPartner_source_first_moment p hpair hW hd hgap hell] at hbound
  have hfactor := P.emptySatRootNoPartner_source_factorial_bound p
  dsimp only [J, Prod.fst] at hbound
  change _ ≤ PhysicalPrimal.cost (P.emptySatRootNoPartnerLaws p)
  linarith only [hbound, hfactor]
end UniversalPhysicalPrimal
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
