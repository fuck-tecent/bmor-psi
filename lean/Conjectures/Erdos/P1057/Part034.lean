import Conjectures.Erdos.P1057.Part033

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
namespace Bounty
open Finset Filter Real MeasureTheory
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_prime_weighted_reciprocal_uniform_error
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (F : ℝ × ℝ → ℝ)
    (hF : ContinuousOn F ((Set.Icc c d) ×ˢ (Set.Icc a b)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ w ∈ Set.Icc c d, ∀ u v : ℝ,
      a ≤ u → u ≤ v → v ≤ b →
        |(∑ p ∈ primeBand (exp (u*L)) (exp (v*L)),
          F (w,log (p : ℝ)/L)/(p : ℝ)) -
          (∫ t in u..v, F (w,t)/t)| < ε := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  let C : ℝ := |C₀|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : ∀ w ∈ Set.Icc c d, ∀ t ∈ Set.Icc a b, |F (w,t)| ≤ C := by
    intro w hw t ht
    have h := hC₀ (w,t) ⟨hw,ht⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (by dsimp [C]; linarith [le_abs_self C₀])
  let B : ℝ := (|log (b/a)|+1)+(b-a)/a+1
  have hB : 0 < B := by dsimp [B]; positivity
  let η : ℝ := ε/(4*B)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N, hN, hosc⟩ := exists_uniform_reciprocal_grid_oscillation hab F hF hη
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let δ : ℝ := ε/(4*(N : ℝ)*C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsample_budget : (N : ℝ)*C*δ = ε/4 := by dsimp [δ]; field_simp
  have happrox_budget : η*(|log (b/a)|+1)+(η/a)*(b-a) ≤ ε/4 := by
    have heq : η*B = ε/4 := by dsimp [η]; field_simp
    calc
      _ = η*(B-1) := by dsimp [B]; ring
      _ ≤ η*B := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = ε/4 := heq
  have hmass := (exponential_prime_band_harmonic_tendsto ha hab.le).eventually_lt_const
    (show log (b/a) < |log (b/a)|+1 by linarith [le_abs_self (log (b/a))])
  filter_upwards [eventually_gt_atTop (0 : ℝ), hmass,
    exponential_prime_band_harmonic_uniform_error ha hδ] with L hL hm herr
  intro w hw u v hau huv hvb
  have hu := ha.trans_le hau
  let f : ℝ → ℝ := fun t => F (w,t)
  have hf : ContinuousOn f (Set.Icc u v) := by
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) (by
      intro t ht
      exact ⟨hw, hau.trans ht.1, ht.2.trans hvb⟩)
  have hoscu := hosc w hw u v hau huv hvb
  let A : ℝ := ∑ i ∈ range N, f (reciprocalGrid u v N i) *
    primeBandHarmonic (exp (reciprocalGrid u v N i*L))
      (exp (reciprocalGrid u v N (i+1)*L))
  let J : ℝ := ∑ i ∈ range N, f (reciprocalGrid u v N i) *
    log (reciprocalGrid u v N (i+1)/reciprocalGrid u v N i)
  have hp : |(∑ p ∈ primeBand (exp (u*L)) (exp (v*L)),
      f (log (p : ℝ)/L)/(p : ℝ))-A| ≤ η*(|log (b/a)|+1) := by
    exact (reciprocal_grid_prime_approximation f huv hL hN hoscu).trans
      (mul_le_mul_of_nonneg_left
        ((exponential_prime_band_harmonic_mono hL.le hau hvb).trans hm.le) hη.le)
  have hs : |A-J| ≤ ε/4 := by
    rw [← hsample_budget]
    exact reciprocal_grid_sample_uniform_error f hau huv hC.le hN
      (fun t ht => hbound w hw t ⟨hau.trans ht.1, ht.2.trans hvb⟩)
      (fun x y hax hxy => (herr x y hax hxy).le)
  have hint : |(∫ t in u..v, f t/t)-J| ≤ (η/a)*(b-a) := by
    exact (reciprocal_grid_integral_approximation f hu huv hη.le hf hN hoscu).trans
      (mul_le_mul (div_le_div_of_nonneg_left hη.le ha hau)
        (by linarith) (sub_nonneg.mpr huv) (div_nonneg hη.le ha.le))
  have hi : |J-(∫ t in u..v, f t/t)| ≤ (η/a)*(b-a) := by
    simpa only [abs_sub_comm] using hint
  have htri := abs_sub_le (∑ p ∈ primeBand (exp (u*L)) (exp (v*L)),
    f (log (p : ℝ)/L)/(p : ℝ)) A (∫ t in u..v, f t/t)
  have htri' := abs_sub_le A J (∫ t in u..v, f t/t)
  change |(∑ p ∈ primeBand (exp (u*L)) (exp (v*L)),
    f (log (p : ℝ)/L)/(p : ℝ))-(∫ t in u..v, f t/t)| < ε
  linarith
end Bounty
end
section
open Filter MeasureTheory
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_depth_density_ge_prime_term (n : ℕ) {γ w : ℝ}
    (hγ : 0 < γ) (hw : 0 < w) : 1 / w ≤ buchstabDepthDensity n γ w := by
  induction n generalizing γ w with
  | zero => exact le_refl _
  | succ n ih =>
    change 1 / w ≤ 1 / w + ∫ α in γ..max γ (w / 2), buchstabDepthDensity n α (w - α) / α
    apply le_add_of_nonneg_right
    by_cases hhalf : w / 2 ≤ γ
    · simp only [max_eq_left hhalf, intervalIntegral.integral_same, le_refl]
    · have hγhalf : γ ≤ w / 2 := (lt_of_not_ge hhalf).le
      rw [max_eq_right hγhalf]
      apply intervalIntegral.integral_nonneg hγhalf
      intro α hα
      have hα0 : 0 < α := hγ.trans_le hα.1
      have hwα : 0 < w - α := by linarith [hα.2]
      exact div_nonneg ((one_div_pos.mpr hwα).le.trans (ih hα0 hwα)) hα0.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_depth_density_pos (n : ℕ) {γ w : ℝ}
    (hγ : 0 < γ) (hw : 0 < w) : 0 < buchstabDepthDensity n γ w :=
  (one_div_pos.mpr hw).trans_le (buchstab_depth_density_ge_prime_term n hγ hw)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_density_pos {γ w : ℝ}
    (hγ : 0 < γ) (hw : 0 < w) : 0 < buchstabDensity γ w :=
  buchstab_depth_density_pos ⌊w / γ⌋₊ hγ hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_density_nonneg {γ w : ℝ}
    (hγ : 0 < γ) (hw : 0 < w) : 0 ≤ buchstabDensity γ w :=
  (buchstab_density_pos hγ hw).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_density_kernel_continuous :
    ContinuousOn (fun p : ℝ × ℝ => buchstabDensity p.2 (p.1 - p.2) / p.2)
      {p | 0 < p.2 ∧ p.2 < p.1} := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => (p.2, p.1 - p.2))
      {p | 0 < p.2 ∧ p.2 < p.1} := by fun_prop
  have hnum := buchstab_density_continuous.comp hc (fun p hp => ⟨hp.1, sub_pos.mpr hp.2⟩)
  exact hnum.div (by fun_prop) (fun p hp => hp.1.ne')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_density_kernel_continuousOn_interval {γ w : ℝ}
    (hγ : 0 < γ) (hγhalf : γ ≤ w / 2) :
    ContinuousOn (fun α : ℝ => buchstabDensity α (w - α) / α) (Set.Icc γ (w / 2)) := by
  have hw : 0 < w := by linarith
  apply buchstab_density_kernel_continuous.comp
    (show ContinuousOn (fun α : ℝ => (w, α)) (Set.Icc γ (w / 2)) by fun_prop)
  intro α hα
  exact ⟨hγ.trans_le hα.1, by linarith [hα.2]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_density_kernel_intervalIntegrable {γ w : ℝ}
    (hγ : 0 < γ) (hγhalf : γ ≤ w / 2) :
    IntervalIntegrable (fun α : ℝ => buchstabDensity α (w - α) / α) volume γ (w / 2) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hγhalf]
  exact buchstab_density_kernel_continuousOn_interval hγ hγhalf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_density_compact_bound {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKpos : ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, 0 ≤ buchstabDensity p.1 p.2 ∧ buchstabDensity p.1 p.2 ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (buchstab_density_continuous.mono hKpos)
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro p hp
  refine ⟨buchstab_density_nonneg (hKpos p hp).1 (hKpos p hp).2, ?_⟩
  have hh := hC (Set.mem_image_of_mem (fun p : ℝ × ℝ => buchstabDensity p.1 p.2) hp)
  exact hh.trans ((le_abs_self C).trans (le_add_of_nonneg_right (by norm_num)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_density_rectangle_bound {γ₀ γ₁ w₀ w₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hw₀ : 0 < w₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ w : ℝ, γ₀ ≤ γ → γ ≤ γ₁ → w₀ ≤ w → w ≤ w₁ →
      0 ≤ buchstabDensity γ w ∧ buchstabDensity γ w ≤ C := by
  obtain ⟨C, hC, hbound⟩ := buchstab_density_compact_bound
    (K := Set.Icc γ₀ γ₁ ×ˢ Set.Icc w₀ w₁) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => ⟨hγ₀.trans_le hp.1.1, hw₀.trans_le hp.2.1⟩)
  exact ⟨C, hC, fun γ w hγlo hγhi hwlo hwhi => hbound (γ, w) ⟨⟨hγlo, hγhi⟩, ⟨hwlo, hwhi⟩⟩⟩
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_conditioned_energy_le {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (C : (X → ℂ) → Y → ℂ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : ∀ u, finiteWeightedEnergy ν (C u) ≤ A * finiteWeightedEnergy μ u)
    (f output : X → ℂ) (v : Y → ℂ)
    (hv : finiteWeightedEnergy ν v ≤ B * finiteWeightedEnergy μ f)
    (hpair : ∀ u, (∑ x, (μ x : ℂ) * (starRingEnd ℂ) (u x) * output x) =
      ∑ y, (ν y : ℂ) * (starRingEnd ℂ) (C u y) * v y) :
    finiteWeightedEnergy μ output ≤ A * B * finiteWeightedEnergy μ f := by
  have hf0 : 0 ≤ finiteWeightedEnergy μ f :=
    sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
  have ho0 : 0 ≤ finiteWeightedEnergy μ output :=
    sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
  have hn : cleanActiveNorm μ output ≤
      (Real.sqrt A * Real.sqrt B) * Real.sqrt (finiteWeightedEnergy μ f) := by
    apply clean_active_norm_le_of_self_pairing μ hμ output
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    rw [hpair output]
    have hc := finite_weighted_bilinear_cauchy ν hν
      (fun y => (starRingEnd ℂ) (C output y)) v
    simp only [finiteWeightedEnergy, Complex.norm_conj] at hc
    have hc' := Real.sqrt_le_sqrt (hC output)
    have hv' := Real.sqrt_le_sqrt hv
    rw [Real.sqrt_mul hA] at hc'
    rw [Real.sqrt_mul hB] at hv'
    calc
      _ ≤ Real.sqrt (finiteWeightedEnergy ν (C output)) * Real.sqrt (finiteWeightedEnergy ν v) := hc
      _ ≤ (Real.sqrt A * Real.sqrt (finiteWeightedEnergy μ output)) *
          (Real.sqrt B * Real.sqrt (finiteWeightedEnergy μ f)) :=
        mul_le_mul hc' hv' (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by change _ = (Real.sqrt A * Real.sqrt B) * Real.sqrt (finiteWeightedEnergy μ f) *
          Real.sqrt (finiteWeightedEnergy μ output); ring
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg (finiteWeightedEnergy μ output))
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)) (Real.sqrt_nonneg _))).mpr hn
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sq_sqrt hf0,
    Real.sq_sqrt ho0] at hs
  exact hs
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigEnergy {S X : Type*} [Fintype S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (W : X → ℝ) (f : PhysicalSmallBigState P J ell X → ℂ) : ℝ :=
  ∑ x, W x * ∑ r : PhysicalResidues P, ∑ L : PhysicalResidueMarksAt P J ell r,
    physicalStateMass V J ell * ‖f ((r, L.val), x)‖ ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigCondition {S X : Type*} [Fintype S] [DecidableEq S]
    {P : S → Finset ℕ} {J ell : ℕ} (V : S → ℝ) (q : ℝ)
    (f : PhysicalSmallBigState P J ell X → ℂ)
    (d : PhysicalSharedLists P J) (x : X) (r : PhysicalResidues P) : ℂ :=
  physicalSmallCondition V q r d (fun L => f ((r, L), x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigConditionEnergy {S X : Type*} [Fintype S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J : ℕ}
    (W : X → ℝ) (F : PhysicalSharedLists P J → X → PhysicalResidues P → ℂ) : ℝ :=
  ∑ d, ∑ r, finiteWeightedEnergy W (fun x => F d x r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_condition_energy_reindex
    {S X : Type*} [Fintype S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J : ℕ}
    (W : X → ℝ) (F : PhysicalSharedLists P J → X → PhysicalResidues P → ℂ) :
    physicalSmallBigConditionEnergy W F =
      ∑ x, W x * ∑ r, ∑ d, ‖F d x r‖ ^ 2 := by
  unfold physicalSmallBigConditionEnergy finiteWeightedEnergy
  simp only [mul_sum]
  rw [sum_comm]
  calc
    (∑ r, ∑ d, ∑ x, W x * ‖F d x r‖ ^ 2) =
        ∑ r, ∑ x, ∑ d, W x * ‖F d x r‖ ^ 2 := by
      apply sum_congr rfl
      intro r _
      exact sum_comm
    _ = _ := sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_condition_energy_bound
    {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S X : Type) [Fintype S] [DecidableEq S] [Fintype X]
      (P : S → Finset ℕ) [∀ p : PhysicalPrime P, NeZero p.2.val]
      (J : ℕ) (V : S → ℝ), (∀ s, v ≤ V s) →
      ∀ (W : X → ℝ), (∀ x, 0 ≤ W x) →
      ∀ f : PhysicalSmallBigState P J ell X → ℂ,
      physicalSmallBigConditionEnergy W (physicalSmallBigCondition V q f) ≤
        A ^ Fintype.card S * physicalSmallBigEnergy V W f := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_conditioning_energy_bound hq0 hq1 hv ell
  refine ⟨A, hA, ?_⟩
  intro S X _ dS _
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  intro P _ J V hV W hW f
  rw [physical_small_big_condition_energy_reindex]
  calc
    _ ≤ ∑ x, W x * ∑ r : PhysicalResidues P,
        A ^ Fintype.card S * ∑ L : PhysicalResidueMarksAt P J ell r,
          physicalStateMass V J ell * ‖f ((r, L.val), x)‖ ^ 2 := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hW x)
      apply sum_le_sum
      intro r _
      exact hbound S P J V hV r (fun L => f ((r, L), x))
    _ = _ := by
      simp only [← mul_sum, physicalSmallBigEnergy]
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigMeasure {S X : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ}
    (V : S → ℝ) (W : X → ℝ) (s : PhysicalSmallBigState P J ell X) : ℝ :=
  if physicalResidueMarksValid s.1.1 s.1.2 then physicalStateMass V J ell * W s.2 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_measure_nonneg {S X : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ}
    (V : S → ℝ) (hV : ∀ s, 0 < V s) (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (s : PhysicalSmallBigState P J ell X) : 0 ≤ physicalSmallBigMeasure V W s := by
  unfold physicalSmallBigMeasure
  split_ifs
  · exact mul_nonneg (physical_state_mass_pos V hV J ell).le (hW s.2)
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_energy_eq {S X : Type*} [Fintype S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (W : X → ℝ) (f : PhysicalSmallBigState P J ell X → ℂ) :
    finiteWeightedEnergy (physicalSmallBigMeasure V W) f = physicalSmallBigEnergy V W f := by
  unfold finiteWeightedEnergy physicalSmallBigEnergy
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro r _
  have hs := Finset.sum_subtype (p := physicalResidueMarksValid r) (F := inferInstance) (univ.filter (physicalResidueMarksValid r))
    (by intro L; simp only [mem_filter, mem_univ, true_and])
    (fun L => physicalStateMass V J ell * ‖f ((r, L), x)‖ ^ 2)
  rw [← hs, sum_filter, mul_sum]
  apply sum_congr rfl
  intro L _
  unfold physicalSmallBigMeasure
  split_ifs <;> ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigPositiveWeight {S X : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ} (V : S → ℝ) (q : ℝ)
    (E : PhysicalSharedLists P J → X → Type*)
    (a : PhysicalResidues P → ∀ d x, E d x → ℝ) (k : X → ℤ)
    (s : PhysicalSmallBigState P J ell X) (e : PhysicalSmallBigEvent E s) : ℝ :=
  if physicalSharedPrefix s.1.2 = physicalSharedPrefix e.1 then
    physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell *
      (physicalResidueVertexWeight s.1.2 (Real.sqrt q) s.1.1 *
        physicalResidueVertexWeight e.1 (Real.sqrt q)
          (physicalTranslateResidues s.1.1
            (k s.2 * (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ)))) *
      a s.1.1 (physicalSharedPrefix s.1.2) s.2 e.2
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigPhasedAction {S X : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ} (V : S → ℝ) (q : ℝ)
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℝ) (k : X → ℤ)
    (Φ : ∀ s : PhysicalSmallBigState P J ell X, PhysicalSmallBigEvent E s → ℂ)
    (F : PhysicalSmallBigState P J ell X → ℂ) (s : PhysicalSmallBigState P J ell X) : ℂ :=
  ∑ e : PhysicalSmallBigEvent E s,
    (physicalSmallBigPositiveWeight V q E a k s e : ℂ) * Φ s e *
      F (physicalSmallBigTarget E target k s e)
section
variable
  {S X : Type*}
  [sharedInstance1 : Fintype S]
  {P : S → Finset ℕ}
  {J ell : ℕ}
  (V : S → ℝ)
include S X sharedInstance1 P J ell V
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_positive_weight_nonneg  (hV : ∀ s, 0 < V s) (q : ℝ)
    (E : PhysicalSharedLists P J → X → Type*)
    (a : PhysicalResidues P → ∀ d x, E d x → ℝ)
    (ha : ∀ r d x e, 0 ≤ a r d x e) (k : X → ℤ)
    (s : PhysicalSmallBigState P J ell X) (e : PhysicalSmallBigEvent E s) :
    0 ≤ physicalSmallBigPositiveWeight V q E a k s e := by
  unfold physicalSmallBigPositiveWeight
  split_ifs
  · exact mul_nonneg (mul_nonneg (physical_completion_mass_pos V _ ell hV).le
      (mul_nonneg (physical_residue_vertex_weight_nonneg _ (Real.sqrt_nonneg q) _)
        (physical_residue_vertex_weight_nonneg _ (Real.sqrt_nonneg q) _))) (ha _ _ _ _)
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_event_weight_phase  (q ζ : ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (E : PhysicalSharedLists P J → X → Type*)
    (a : PhysicalResidues P → ∀ d x, E d x → ℝ)
    (Ψ : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (s : PhysicalSmallBigState P J ell X) (e : PhysicalSmallBigEvent E s) :
    physicalSmallBigEventWeight V q ζ aux κ E
      (fun r d x e => (a r d x e : ℂ) * Ψ r d x e) k s e =
    (physicalSmallBigPositiveWeight V q E a k s e : ℂ) *
      (κ (physicalSharedPrefix s.1.2) *
        physicalPhase ζ (physicalSharedProduct (physicalSharedPrefix s.1.2)) *
        Ψ s.1.1 (physicalSharedPrefix s.1.2) s.2 e.2) := by
  unfold physicalSmallBigEventWeight physicalSmallBigPositiveWeight
  rw [physical_bare_empty_prefix]
  split_ifs <;> push_cast <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_action_eq_phased  (q ζ : ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℝ)
    (Ψ : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (F : PhysicalSmallBigState P J ell X → ℂ) :
    physicalSmallBigAction V q ζ aux κ E target
      (fun r d x e => (a r d x e : ℂ) * Ψ r d x e) k F =
    physicalSmallBigPhasedAction V q E target a k
      (fun s e => κ (physicalSharedPrefix s.1.2) *
        physicalPhase ζ (physicalSharedProduct (physicalSharedPrefix s.1.2)) *
        Ψ s.1.1 (physicalSharedPrefix s.1.2) s.2 e.2) F := by
  funext s
  simp only [physicalSmallBigAction, physicalSmallBigPhasedAction,
    physical_small_big_event_weight_phase]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_phase_norm_le  (hV : ∀ s, 0 < V s) (q : ℝ)
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℝ)
    (ha : ∀ r d x e, 0 ≤ a r d x e) (k : X → ℤ)
    (Φ : ∀ s : PhysicalSmallBigState P J ell X, PhysicalSmallBigEvent E s → ℂ)
    (H : ℝ) (hΦ : ∀ s e, ‖Φ s e‖ ≤ H)
    (F : PhysicalSmallBigState P J ell X → ℂ) (s : PhysicalSmallBigState P J ell X) :
    ‖physicalSmallBigPhasedAction V q E target a k Φ F s‖ ≤
      H * (∑ e : PhysicalSmallBigEvent E s, physicalSmallBigPositiveWeight V q E a k s e *
        ‖F (physicalSmallBigTarget E target k s e)‖) := by
  unfold physicalSmallBigPhasedAction
  calc
    _ ≤ ∑ e : PhysicalSmallBigEvent E s,
        ‖(physicalSmallBigPositiveWeight V q E a k s e : ℂ) * Φ s e *
          F (physicalSmallBigTarget E target k s e)‖ := norm_sum_le _ _
    _ ≤ ∑ e : PhysicalSmallBigEvent E s, H *
        (physicalSmallBigPositiveWeight V q E a k s e * ‖F (physicalSmallBigTarget E target k s e)‖) := by
      apply sum_le_sum
      intro e _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (physical_small_big_positive_weight_nonneg V hV q E a ha k s e)]
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hΦ s e)
          (physical_small_big_positive_weight_nonneg V hV q E a ha k s e))
        (norm_nonneg (F (physicalSmallBigTarget E target k s e)))]
    _ = _ := (mul_sum ..).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_positive_norm  (hV : ∀ s, 0 < V s) (q : ℝ)
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℝ)
    (ha : ∀ r d x e, 0 ≤ a r d x e) (k : X → ℤ)
    (F : PhysicalSmallBigState P J ell X → ℂ) (s : PhysicalSmallBigState P J ell X) :
    ‖physicalSmallBigPhasedAction V q E target a k (fun _ _ => 1)
      (fun y => (‖F y‖ : ℂ)) s‖ =
    ∑ e : PhysicalSmallBigEvent E s, physicalSmallBigPositiveWeight V q E a k s e *
      ‖F (physicalSmallBigTarget E target k s e)‖ := by
  simp only [physicalSmallBigPhasedAction, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg fun e _ => mul_nonneg
    (physical_small_big_positive_weight_nonneg V hV q E a ha k s e) (norm_nonneg _))
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section Rows
variable {K : Type u} {X : Type v} {H : Type z} (E : K → X → Type w)
    [∀ k x, Fintype (E k x)] (target : ∀ k x, E k x → X)
    (weight : ∀ k x, E k x → ℝ)
    (update : ∀ (_t : ℕ) k x, E k x → H → H)
    (gain : ∀ (_t : ℕ) k x, E k x → H → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventHistoryFactor : ∀ (_t : ℕ) (steps : List K) (x : X),
    FiniteEventPath E target steps x → H → ℝ
  | _, [], _, _, _ => 1
  | t, k :: ks, x, ⟨e, p⟩, h => gain t k x e h *
      finiteEventHistoryFactor (t + 1) ks (target k x e) p (update t k x e h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ k x, Fintype (E k x)] in
theorem finite_event_history_factor_eq_prod (t : ℕ) (steps : List K) (x : X)
    (p : FiniteEventPath E target steps x) (history : H) :
    finiteEventHistoryFactor E target update gain t steps x p history =
      ∏ i : Fin steps.length,
        let e := finiteEventPathOccurrence E target steps x p i
        gain (t + i.val) (steps.get i) e.1 e.2
          (finiteEventPathHistoryAt E target update t steps x p history i.val) := by
  induction steps generalizing t x history with
  | nil => simp only [finiteEventHistoryFactor, List.length_nil, Finset.univ_eq_empty, prod_empty]
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    erw [Fin.prod_univ_succ]
    change gain t k x e history *
        finiteEventHistoryFactor E target update gain (t + 1) ks (target k x e) p
          (update t k x e history) =
      gain t k x e history * ∏ i : Fin ks.length,
        gain (t + (i.val + 1)) (ks.get i)
          (finiteEventPathOccurrence E target ks (target k x e) p i).1
          (finiteEventPathOccurrence E target ks (target k x e) p i).2
          (finiteEventPathHistoryAt E target update (t + 1) ks (target k x e) p
            (update t k x e history) i.val)
    rw [ih]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [show t + 1 + i.val = t + (i.val + 1) by omega]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventIndexedProduct (C : ℕ → K → ℝ) : ℕ → List K → ℝ
  | _, [] => 1
  | t, k :: ks => C t k * finiteEventIndexedProduct C (t + 1) ks
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_indexed_product_eq_prod (C : ℕ → K → ℝ) (t : ℕ) (steps : List K) :
    finiteEventIndexedProduct C t steps =
      ∏ i : Fin steps.length, C (t + i.val) (steps.get i) := by
  induction steps generalizing t with
  | nil => simp only [finiteEventIndexedProduct, List.length_nil, univ_eq_empty, prod_empty]
  | cons k ks ih =>
    erw [Fin.prod_univ_succ]
    change C t k * finiteEventIndexedProduct C (t + 1) ks =
      C t k * ∏ i : Fin ks.length, C (t + (i.val + 1)) (ks.get i)
    rw [ih]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [show t + 1 + i.val = t + (i.val + 1) by omega]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_indexed_product_nonneg (C : ℕ → K → ℝ)
    (hC : ∀ t k, 0 ≤ C t k) (t : ℕ) (steps : List K) :
    0 ≤ finiteEventIndexedProduct C t steps := by
  induction steps generalizing t with
  | nil => exact zero_le_one
  | cons k ks ih => exact mul_nonneg (hC t k) (ih (t + 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_integral_const_mul (steps : List K) (x : X)
    (F : FiniteEventPath E target steps x → ℝ) (c : ℝ) :
    finiteEventPathIntegral E target weight steps x (fun p => c * F p) =
      c * finiteEventPathIntegral E target weight steps x F := by
  unfold finiteEventPathIntegral
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_history_integral_le_rows
    (hw : ∀ k x e, 0 ≤ weight k x e)
    (hgain : ∀ t k x e h, 0 ≤ gain t k x e h)
    (potential : X → ℝ) (C : ℕ → K → ℝ) (hC : ∀ t k, 0 ≤ C t k)
    (hrow : ∀ t k x h, (∑ e : E k x,
      weight k x e * gain t k x e h * potential (target k x e)) ≤ C t k * potential x)
    (t : ℕ) (steps : List K) (x : X) (history : H)
    (F : FiniteEventPath E target steps x → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ p, F p ≤ L * potential (finiteEventPathTerminal E target steps x p)) :
    finiteEventPathIntegral E target weight steps x
      (fun p => finiteEventHistoryFactor E target update gain t steps x p history * F p) ≤
      finiteEventIndexedProduct C t steps * (L * potential x) := by
  induction steps generalizing t x history with
  | nil =>
    simpa only [finite_event_path_integral_nil, finiteEventHistoryFactor,
      finiteEventIndexedProduct, one_mul, finiteEventPathTerminal] using hF PUnit.unit
  | cons k ks ih =>
    rw [finite_event_path_integral_cons]
    have hp := finite_event_indexed_product_nonneg C hC (t + 1) ks
    calc
      _ = ∑ e : E k x, weight k x e * gain t k x e history *
          finiteEventPathIntegral E target weight ks (target k x e)
            (fun p => finiteEventHistoryFactor E target update gain (t + 1) ks
              (target k x e) p (update t k x e history) * F ⟨e, p⟩) := by
        apply sum_congr rfl
        intro e _
        simp only [finiteEventHistoryFactor, mul_assoc,
          finite_event_path_integral_const_mul]
      _ ≤ ∑ e : E k x, weight k x e * gain t k x e history *
          (finiteEventIndexedProduct C (t + 1) ks * (L * potential (target k x e))) := by
        apply sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_left
          (ih (t + 1) (target k x e) (update t k x e history) (fun p => F ⟨e, p⟩)
            (fun p => hF ⟨e, p⟩))
          (mul_nonneg (hw k x e) (hgain t k x e history))
      _ = (finiteEventIndexedProduct C (t + 1) ks * L) *
          ∑ e : E k x, weight k x e * gain t k x e history * potential (target k x e) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro e _
        ring
      _ ≤ (finiteEventIndexedProduct C (t + 1) ks * L) * (C t k * potential x) :=
        mul_le_mul_of_nonneg_left (hrow t k x history) (mul_nonneg hp hL)
      _ = finiteEventIndexedProduct C t (k :: ks) * (L * potential x) := by
        simp only [finiteEventIndexedProduct]
        ring
end Rows
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeGridPairBin (b q : ℝ) (N : ℕ) (L : ℝ)
    (F : Finset (ℕ × ℕ)) (i : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact F.filter (fun v => v.1 ∈ primeBand (exp (reciprocalGrid b q N i*L))
    (exp (reciprocalGrid b q N (i+1)*L)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_prime_grid_pair_bin {b q L : ℝ} {N i : ℕ}
    {F : Finset (ℕ × ℕ)} {v : ℕ × ℕ} :
    v ∈ primeGridPairBin b q N L F i ↔ v ∈ F ∧
      v.1 ∈ primeBand (exp (reciprocalGrid b q N i*L))
        (exp (reciprocalGrid b q N (i+1)*L)) := by
  classical
  exact mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_pairs_eq_sum_prime_grid_bins_range {M : Type*} [AddCommMonoid M]
    {b q L : ℝ} (hbq : b ≤ q) (hL : 0 ≤ L) {N : ℕ} (hN : 0 < N)
    (F : Finset (ℕ × ℕ)) (f : ℕ × ℕ → M)
    (hF : ∀ v ∈ F, v.1 ∈ primeBand (exp (b*L)) (exp (q*L))) :
    (∑ v ∈ F, f v) = ∑ i ∈ range N, ∑ v ∈ primeGridPairBin b q N L F i, f v := by
  classical
  have ht : Monotone (fun i => exp (reciprocalGrid b q N i*L)) := by
    intro i j hij
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (reciprocal_grid_monotone hbq N hij) hL)
  have hadj := sum_prime_bands_adjacent (fun p => ∑ v ∈ F.filter (fun v => v.1 = p), f v)
    (fun i => exp (reciprocalGrid b q N i*L)) ht N
  simp only [reciprocal_grid_zero, reciprocal_grid_end b q hN] at hadj
  calc
    _ = ∑ p ∈ primeBand (exp (b*L)) (exp (q*L)),
        ∑ v ∈ F.filter (fun v => v.1 = p), f v :=
      (sum_fiberwise_of_maps_to hF f).symm
    _ = ∑ i ∈ range N, ∑ p ∈ primeBand (exp (reciprocalGrid b q N i*L))
        (exp (reciprocalGrid b q N (i+1)*L)), ∑ v ∈ F.filter (fun v => v.1 = p), f v := hadj.symm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      exact sum_fiberwise_eq_sum_filter F _ Prod.fst f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_pairs_eq_sum_prime_grid_bins {M : Type*} [AddCommMonoid M]
    {b q L : ℝ} (hbq : b ≤ q) (hL : 0 ≤ L) {N : ℕ} (hN : 0 < N)
    (F : Finset (ℕ × ℕ)) (f : ℕ × ℕ → M)
    (hF : ∀ v ∈ F, v.1 ∈ primeBand (exp (b*L)) (exp (q*L))) :
    (∑ v ∈ F, f v) = ∑ i : Fin N, ∑ v ∈ primeGridPairBin b q N L F i, f v := by
  exact (sum_pairs_eq_sum_prime_grid_bins_range hbq hL hN F f hF).trans
    (Finset.sum_range (fun i : ℕ => ∑ v ∈ primeGridPairBin b q N L F i, f v))
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedBuchstabPair (u : ℕ) : ℕ × ℕ :=
  ((2*u+1).minFac, (2*u+1)/(2*u+1).minFac)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shiftedPairIndex (v : ℕ × ℕ) : ℕ := (v.1*v.2-1)/2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedBuchstabPairs (T : Finset ℕ) (z : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((shiftedRoughSet T z).filter (fun u => ¬(2*u+1).Prime)).image shiftedBuchstabPair
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_pair_product (u : ℕ) :
    (shiftedBuchstabPair u).1*(shiftedBuchstabPair u).2=2*u+1 :=
  Nat.mul_div_cancel' (Nat.minFac_dvd (2*u+1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_pair_index (u : ℕ) : shiftedPairIndex (shiftedBuchstabPair u)=u := by
  unfold shiftedPairIndex
  rw [shifted_buchstab_pair_product]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_pair_injective : Function.Injective shiftedBuchstabPair := by
  intro u v huv
  have := congrArg shiftedPairIndex huv
  simpa only [shifted_buchstab_pair_index] using this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_shifted_buchstab_pair_identity {M : Type*} [AddCommMonoid M]
    (T : Finset ℕ) (z : ℝ) (μ : ℕ → M) :
    (∑ u ∈ shiftedRoughSet T z, μ u) =
      (∑ u ∈ (shiftedRoughSet T z).filter (fun u => (2*u+1).Prime), μ u)+
      ∑ v ∈ shiftedBuchstabPairs T z, μ (shiftedPairIndex v) := by
  classical
  unfold shiftedBuchstabPairs
  rw [sum_image (fun u _ v _ huv => shifted_buchstab_pair_injective huv)]
  simp only [shifted_buchstab_pair_index]
  exact (sum_filter_add_sum_filter_not (shiftedRoughSet T z) (fun u => (2*u+1).Prime) μ).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_pair_properties (T : Finset ℕ) (z : ℝ)
    (hT : ∀ u ∈ T, 0 < u) {v : ℕ × ℕ} (hv : v ∈ shiftedBuchstabPairs T z) :
    v.1.Prime ∧ v.1 ≤ v.2 ∧ shiftedPairIndex v ∈ T ∧
      v.1*v.2=2*shiftedPairIndex v+1 ∧ z < (v.1 : ℝ) ∧
      ∀ p ∈ v.2.primeFactors, v.1 ≤ p := by
  classical
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
  obtain ⟨huR, huNP⟩ := mem_filter.mp hu
  obtain ⟨huT, huRough⟩ := (mem_shifted_rough_set_iff T z u).mp huR
  have hu0 := hT u huT
  have hn0 : 0 < 2*u+1 := by omega
  have hn1 : 2*u+1 ≠ 1 := by omega
  have hp := Nat.minFac_prime hn1
  rw [shifted_buchstab_pair_index]
  refine ⟨hp, Nat.minFac_le_div hn0 huNP, huT, shifted_buchstab_pair_product u, ?_, ?_⟩
  · exact huRough _ (Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd _,hn0.ne'⟩)
  · exact buchstab_cofactor_prime_factors (2*u+1)
end Bounty
end
section
open scoped BigOperators InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_damping_square_vertex {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (x : PhysicalState P J ell)
    {q : ℝ} (hq : 0 ≤ q) :
    physicalDamping P J ell q x.1 ^ 2 = physicalVertexWeight x.2.val q x.1 := by
  rw [physicalVertexWeight, if_pos x.2.property, physical_damping_square P J ell hq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_damped_edge_pairing {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    {q : ℝ} (hq : 0 ≤ q) (ζ : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (x y : PhysicalState P J ell) (f g : ℤ → ℂ) :
    (starRingEnd ℂ) (f x.1 * (physicalDamping P J ell q x.1 : ℂ)) *
      physicalEdgeCoeff V C q ζ k K aux x y *
        (g y.1 * (physicalDamping P J ell q y.1 : ℂ)) =
      if y.1 = x.1 + k * (physicalD C x.2.val aux : ℕ) then
        (starRingEnd ℂ) (f x.1) * physicalBarePatternScalar V C ζ K aux x.2.val y.2.val *
          g y.1 * ((physicalVertexWeight x.2.val q x.1 *
            physicalVertexWeight y.2.val q y.1 : ℝ) : ℂ)
      else 0 := by
  classical
  rw [physical_edge_scalar_factor]
  split_ifs
  · rw [map_mul, Complex.conj_ofReal, ← physical_damping_square_vertex x hq,
      ← physical_damping_square_vertex y hq]
    push_cast
    ring
  · simp only [mul_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_pairing_eq_bare {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J))
    {q : ℝ} (hq : 0 ≤ q) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (positions : Finset ℤ) (f g : ℤ → ℂ) :
    inner ℂ (physicalEndpointVector P V J ell q positions f)
      (physicalHilbertOperator V patterns C q ζ k K positions
        (physicalEndpointVector P V J ell q positions g)) =
      (physicalStateMass V J ell : ℂ) *
        ∑ x ∈ physicalCutoff P J ell positions, ∑ y ∈ physicalCutoff P J ell positions,
          ∑ i ∈ patterns, ∑ aux : PhysicalAuxLabels P (C i),
            if y.1 = x.1 + k i * (physicalD (C i) x.2.val aux : ℕ) then
              (starRingEnd ℂ) (f x.1) *
                physicalBarePatternScalar V (C i) (ζ i) (K i) aux x.2.val y.2.val *
                g y.1 * ((physicalVertexWeight x.2.val q x.1 *
                  physicalVertexWeight y.2.val q y.1 : ℝ) : ℂ)
            else 0 := by
  classical
  rw [physicalEndpointVector, physicalEndpointVector, physicalHilbertOperator,
    physical_position_kernel_pairing P V hV J ell positions]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [physicalPatternKernel, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro aux _
  exact physical_damped_edge_pairing V (C i) hq (ζ i) (k i) (K i) aux x y f g
end Bounty
end
section
open scoped BigOperators InnerProductSpace
namespace Bounty
end Bounty
end
section
open scoped BigOperators
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_energy_of_list_bounds {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (J ell : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (positions : Finset ℤ) (f : ℤ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hlist : ∀ L : PhysicalMarkLists P J ell,
      (∑ n ∈ positions, if ∀ g s, ((L g s).val : ℤ) ∣ n then ‖f n‖ ^ 2 else 0) ≤
        A * ∏ g, ∏ s, 1 / ((L g s).val : ℝ)) :
    ‖physicalEndpointVector P V J ell q positions f‖ ^ 2 ≤ A := by
  classical
  have hm := (physical_state_mass_pos V hV J ell).le
  rw [physicalEndpointVector, finite_position_vector_norm_sq _ hm]
  calc
    _ ≤ physicalStateMass V J ell *
        ∑ x : physicalCutoff P J ell positions, ‖f x.val.1‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hm
      apply Finset.sum_le_sum
      intro x _
      have hd := physical_damping_unit P J ell hq0 hq1 x.val.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.1, mul_pow]
      have hsq : physicalDamping P J ell q x.val.1 ^ 2 ≤ 1 := by nlinarith [hd.1, hd.2]
      simpa using mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖f x.val.1‖)
    _ = physicalStateMass V J ell *
        ∑ n ∈ positions, ∑ L : PhysicalMarksAt P J ell n, ‖f n‖ ^ 2 := by
      rw [Finset.sum_coe_sort (physicalCutoff P J ell positions)
        (fun x : PhysicalState P J ell => ‖f x.1‖ ^ 2), physical_cutoff_sum]
    _ = physicalStateMass V J ell * ∑ L : PhysicalMarkLists P J ell,
        ∑ n ∈ positions, if ∀ g s, ((L g s).val : ℤ) ∣ n then ‖f n‖ ^ 2 else 0 := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      have h := physical_marks_sum_all P J ell n
        (fun L => if ∀ g s, ((L g s).val : ℤ) ∣ n then ‖f n‖ ^ 2 else 0)
        (fun L hL => if_neg hL)
      calc
        _ = ∑ L : PhysicalMarksAt P J ell n,
            if ∀ g s, ((L.val g s).val : ℤ) ∣ n then ‖f n‖ ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro L _
          exact (if_pos L.property).symm
        _ = _ := h
    _ ≤ physicalStateMass V J ell *
        ∑ L : PhysicalMarkLists P J ell, A * ∏ g, ∏ s, 1 / ((L g s).val : ℝ) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun L _ => hlist L)) hm
    _ = A * ∑ L : PhysicalMarkLists P J ell, physicalMarkPriorMass V L := by
      simp only [physical_mark_prior_factor, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro L _
      ring
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left (physical_mark_prior_total_mass V hV hMass) hA
    _ = A := mul_one A
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_determinant_unique_nat {m m' n e h h' : ℕ}
    (ha : m * n = 2 * e * h + 1) (hb : m' * n = 2 * e * h' + 1)
    (hne : m ≠ m') :
    ∃! k : ℤ, k ≠ 0 ∧ (m' : ℤ) - m = 2 * e * k ∧
      (h' : ℤ) - h = k * n ∧ (m : ℤ) * h' - m' * h = k := by
  apply typeII_determinant_unique
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast hne
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_fourth_moment_Ioc (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ) ^ 4) ≤
      (N : ℝ) * (1 + Real.log N) ^ 15 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.zeta ^ 16) n : ℝ) := by
      apply sum_le_sum
      intro n _
      exact_mod_cast divisor_fourth_power_le_zeta_sixteen n
    _ ≤ (N : ℝ) * divisorHarmonic N ^ 15 := by
      simpa only [Nat.reduceAdd] using divisor_zeta_summatory_bound 15 N
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (divisor_harmonic_nonneg N) (divisor_harmonic_log_bound N) 15)
      (Nat.cast_nonneg N)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_fourth_moment (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 4) ≤
      (N : ℝ) * (1 + Real.log N) ^ 15 := by
  have hs : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [hs]
  exact divisor_fourth_moment_Ioc N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_fourth_moment_Iic (N : ℕ) :
    (∑ n ∈ Iic N, (n.divisors.card : ℝ) ^ 4) ≤
      (N : ℝ) * (1 + Real.log N) ^ 15 := by
  have hs : Iic N = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_Iic, mem_insert, mem_Ioc]
    omega
  rw [hs, sum_insert (by simp)]
  simpa using divisor_fourth_moment_Ioc N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_fourth_moment_injective {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) (N : ℕ) (hf : Set.InjOn f S)
    (hN : ∀ x ∈ S, f x ≤ N) :
    (∑ x ∈ S, ((f x).divisors.card : ℝ) ^ 4) ≤
      (N : ℝ) * (1 + Real.log N) ^ 15 := by
  classical
  have hs : S.image f ⊆ Iic N := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    exact mem_Iic.mpr (hN x hx)
  calc
    _ = ∑ n ∈ S.image f, (n.divisors.card : ℝ) ^ 4 := by
      rw [sum_image]
      intro x hx y hy hxy
      exact hf hx hy hxy
    _ ≤ ∑ n ∈ Iic N, (n.divisors.card : ℝ) ^ 4 :=
      sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => by positivity)
    _ ≤ _ := divisor_fourth_moment_Iic N
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_Ioc_eq (m n k : ℕ) :
    dyadicNatBucket (Ioc m n) k =
      Ioc (max m (2 ^ k - 1)) (min n (2 ^ (k + 1) - 1)) := by
  ext i
  rw [mem_dyadicNatBucket]
  simp only [mem_Ioc, max_lt_iff, le_min_iff]
  have hpow : 0 < (2 : ℕ) ^ k := by positivity
  constructor
  · rintro ⟨⟨hmi, hin⟩, hik⟩
    have hi : i ≠ 0 := by omega
    obtain ⟨hlo, hhi⟩ := (Nat.log2_eq_iff hi).mp hik
    omega
  · rintro ⟨⟨hmi, hlo⟩, hin, hhi⟩
    refine ⟨⟨hmi, hin⟩, (Nat.log2_eq_iff (by omega : i ≠ 0)).mpr ?_⟩
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_Ioc_sum_le_dyadic_card (g : ℕ → ℂ) (m n : ℕ)
    {A U E : ℝ} (hA : 0 < A) (hE : 0 ≤ E)
    (hm : A ≤ ((m + 1 : ℕ) : ℝ)) (hn : (n : ℝ) ≤ U)
    (hlocal : ∀ Y : ℝ, A / 2 ≤ Y → Y ≤ U →
      ∀ lo hi : ℕ, lo ≤ hi → Y ≤ ((lo + 1 : ℕ) : ℝ) →
        (hi : ℝ) ≤ 2 * Y → ‖∑ i ∈ Ioc lo hi, g i‖ ≤ E) :
    ‖∑ i ∈ Ioc m n, g i‖ ≤ ((dyadicNatIndices (Ioc m n)).card : ℝ) * E := by
  have hbucket : ∀ k ∈ dyadicNatIndices (Ioc m n),
      ‖∑ i ∈ dyadicNatBucket (Ioc m n) k, g i‖ ≤ E := by
    intro k hk
    obtain ⟨i, hi, hik⟩ := mem_image.mp hk
    have hmi : m < i := (mem_Ioc.mp hi).1
    have hin : i ≤ n := (mem_Ioc.mp hi).2
    obtain ⟨hlo, hhi⟩ := (Nat.log2_eq_iff (by omega : i ≠ 0)).mp hik
    have hpow : 0 < (2 : ℕ) ^ k := by positivity
    have hpow' : 0 < (2 : ℕ) ^ (k + 1) := by positivity
    have hloR : (2 : ℝ) ^ k ≤ (i : ℝ) := by exact_mod_cast hlo
    have hhiR : (i : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hhi
    have hmiR : ((m + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hmi
    have hinR : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
    have hYA : A / 2 ≤ (2 : ℝ) ^ k := by
      rw [pow_succ] at hhiR
      linarith
    have hYU : (2 : ℝ) ^ k ≤ U := hloR.trans (hinR.trans hn)
    have hends : max m (2 ^ k - 1) ≤ min n (2 ^ (k + 1) - 1) := by omega
    have hleft : (2 : ℝ) ^ k ≤
        ((max m (2 ^ k - 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (2 : ℕ) ^ k ≤ max m (2 ^ k - 1) + 1 by omega)
    have hright : ((min n (2 ^ (k + 1) - 1) : ℕ) : ℝ) ≤
        2 * (2 : ℝ) ^ k := by
      have hnat : min n (2 ^ (k + 1) - 1) ≤ (2 : ℕ) ^ (k + 1) := by omega
      have hreal : ((min n (2 ^ (k + 1) - 1) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnat
      simpa only [pow_succ, mul_comm] using hreal
    rw [dyadicNatBucket_Ioc_eq]
    exact hlocal ((2 : ℝ) ^ k) hYA hYU _ _ hends hleft hright
  calc
    ‖∑ i ∈ Ioc m n, g i‖ =
        ‖∑ k ∈ dyadicNatIndices (Ioc m n),
          ∑ i ∈ dyadicNatBucket (Ioc m n) k, g i‖ := by
      rw [sum_dyadicNatBuckets]
    _ ≤ ∑ k ∈ dyadicNatIndices (Ioc m n),
        ‖∑ i ∈ dyadicNatBucket (Ioc m n) k, g i‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ dyadicNatIndices (Ioc m n), E := sum_le_sum hbucket
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatIndices_Ioc_card_le_exp_window {L : ℝ} (hL : 0 ≤ L)
    (m n : ℕ) (hn : (n : ℝ) ≤ Real.exp (2 * L)) :
    ((dyadicNatIndices (Ioc m n)).card : ℝ) ≤ 2 * L / Real.log 2 + 2 := by
  have h := dyadic_indices_card_window (Ioc m n) (a := 0) (b := 2 * L)
    (by linarith) (by
      intro i hi
      obtain ⟨hmi, hin⟩ := mem_Ioc.mp hi
      have hi0 : 0 < i := by omega
      refine ⟨hi0, ?_, ?_⟩
      · simpa only [Real.exp_zero] using
          (show (1 : ℝ) ≤ (i : ℝ) by exact_mod_cast hi0)
      · exact (Nat.cast_le.mpr hin).trans hn)
  simpa only [sub_zero] using h
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def smoothAllocationFuture (n : ℕ) (v : Fin n → ℝ)
    (active : Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ j, if i < j ∧ active j = true then v j else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_allocation_future_zero (n : ℕ) (v : Fin (n+1) → ℝ)
    (active : Fin (n+1) → Bool) :
    smoothAllocationFuture (n+1) v active 0 =
      smoothAllocationInventory n (Fin.tail v) (Fin.tail active) := by
  rw [Fin.tail_def, Fin.tail_def]
  unfold smoothAllocationFuture smoothAllocationInventory
  rw [Fin.sum_univ_succ]
  simp only [lt_self_iff_false, false_and, if_false, Fin.succ_pos, true_and, zero_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_allocation_future_succ (n : ℕ) (v : Fin (n+1) → ℝ)
    (active : Fin (n+1) → Bool) (i : Fin n) :
    smoothAllocationFuture (n+1) v active i.succ =
      smoothAllocationFuture n (Fin.tail v) (Fin.tail active) i := by
  rw [Fin.tail_def, Fin.tail_def]
  unfold smoothAllocationFuture
  rw [Fin.sum_univ_succ]
  simp only [Fin.not_lt_zero, false_and, if_false, Fin.succ_lt_succ_iff, zero_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_allocation_room_of_future_bound (n : ℕ) (v s : Fin n → ℝ)
    (active : Fin n → Bool) (A : ℝ)
    (h : ∀ i, active i = true → v i+s i ≤ smoothAllocationFuture n v active i+A) :
    SmoothAllocationRoom n v s active A := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro ha
      simpa only [smooth_allocation_future_zero] using h 0 ha
    · apply ih (Fin.tail v) (Fin.tail s) (Fin.tail active)
      intro i ha
      have hh := h i.succ ha
      rw [smooth_allocation_future_succ] at hh
      simpa only [Fin.tail_def] using hh
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_band_strict {c L : ℝ} {r : ℕ}
    {i j : Fin ((candidateQIndices c L).card*r)}
    (h : (candidateAllocationOrder c L r i).1.val <
      (candidateAllocationOrder c L r j).1.val) : i < j := by
  have hh : i.divNat < j.divNat := by
    apply ((candidateQIndices c L).orderIsoOfFin rfl).lt_iff_lt.mp
    exact h
  change i.val / r < j.val / r at hh
  change i.val < j.val
  by_contra hn
  exact (not_lt_of_ge (Nat.div_le_div_right (Nat.le_of_not_gt hn))) hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_last_band_scale_lt {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hlog : 0 < log L) :
    c*L/2^⌊log (c*L/(20*log L))/log 2⌋₊ < 40*log L := by
  let J := ⌊log (c*L/(20*log L))/log 2⌋₊
  have hd : 0 < (20*log L) := by positivity
  have hz : 0 < c*L/(20*log L) := by positivity
  have hl2 : 0 < log (2 : ℝ) := by positivity
  have hf : log (c*L/(20*log L))/log 2 < (J : ℝ)+1 := Nat.lt_floor_add_one _
  have hp : c*L/(20*log L) < (2 : ℝ)^(J+1) := by
    apply (log_lt_log_iff hz (by positivity)).mp
    rw [log_pow]
    norm_cast
    have hh := (div_lt_iff₀ hl2).mp hf
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hm := (div_lt_iff₀ hd).mp hp
  rw [pow_succ] at hm
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^J)).mpr
  nlinarith
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_active_iff (c L : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (i : Fin ((candidateQIndices c L).card*r)) :
    candidateAllocationActive c L r jStar i = true ↔
      candidateAllocationOrder c L r i ≠ candidateRoughSlot c L r jStar hr hj := by
  have he : ((candidateAllocationOrder c L r i).1.val = jStar ∧
      (candidateAllocationOrder c L r i).2.val = 0) ↔
      candidateAllocationOrder c L r i = candidateRoughSlot c L r jStar hr hj := by
    constructor
    · intro h
      exact Prod.ext (Subtype.ext h.1) (Fin.ext h.2)
    · intro h
      rw [h]
      exact ⟨rfl,rfl⟩
  simp only [candidateAllocationActive, he, decide_eq_true_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_initially_retained_factor (c L : ℝ) (r jStar P : ℕ)
    (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) :
    candidateRetainedFactor c L r jStar P x (candidateAllocationActive c L r jStar) =
      P*(x (candidateRoughSlot c L r jStar hr hj)).val := by
  classical
  let i := (candidateAllocationOrder c L r).symm (candidateRoughSlot c L r jStar hr hj)
  have he : candidateAllocationOrder c L r i = candidateRoughSlot c L r jStar hr hj :=
    Equiv.apply_symm_apply _ _
  have ha : candidateAllocationActive c L r jStar i = false := by
    simp only [candidateAllocationActive, he, candidateRoughSlot, and_self,
      not_true_eq_false, decide_false]
  unfold candidateRetainedFactor
  congr 1
  rw [prod_eq_single i]
  · rw [ha]
    simp only [Bool.false_eq_true, if_false, candidateAllocationValue]
    exact congrArg (fun slot => (x slot).val) he
  · intro j hj' hji
    have hjact : candidateAllocationActive c L r jStar j = true := by
      apply (candidate_allocation_active_iff c L r jStar hr hj j).mpr
      intro hh
      have heq : j = i := (candidateAllocationOrder c L r).injective (hh.trans he.symm)
      exact hji heq
    rw [hjact]
    rfl
  · intro hn
    exact (hn (mem_univ i)).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_inventory_exp (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) :
    exp (smoothAllocationInventory _
      (fun i => log (candidateAllocationValue c L r jStar x i))
      (candidateAllocationActive c L r jStar)) =
      (candidateAllocatedFactor c L r jStar x (candidateAllocationActive c L r jStar) : ℝ) :=
  allocation_natural_product_exp_log _ (candidate_allocation_value_pos c L r jStar x) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_inventory_of_product_bounds (c L : ℝ) (r jStar P : ℕ)
    (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (B H : ℝ)
    (htotal : exp B ≤ (P*orderedSlotProduct (candidateQSlotChoices c L r jStar) x : ℕ))
    (hretained : (P*(x (candidateRoughSlot c L r jStar hr hj)).val : ℕ) ≤ exp H) :
    B-H ≤ smoothAllocationInventory _
      (fun i => log (candidateAllocationValue c L r jStar x i))
      (candidateAllocationActive c L r jStar) := by
  have hfac := candidate_allocation_factorization c L r jStar P x
    (candidateAllocationActive c L r jStar)
  rw [candidate_initially_retained_factor c L r jStar P hr hj x] at hfac
  have hreal := congrArg (fun n : ℕ => (n : ℝ)) hfac
  push_cast at hreal
  rw [← candidate_allocation_inventory_exp] at hreal
  have hh : exp B ≤ exp (smoothAllocationInventory _
      (fun i => log (candidateAllocationValue c L r jStar x i))
      (candidateAllocationActive c L r jStar)+H) := by
    rw [exp_add]
    have ht : exp B ≤ exp (smoothAllocationInventory _
        (fun i => log (candidateAllocationValue c L r jStar x i))
        (candidateAllocationActive c L r jStar)) *
        (P*(x (candidateRoughSlot c L r jStar hr hj)).val : ℕ) := by
      simpa only [Nat.cast_mul, hreal] using htotal
    exact ht.trans (mul_le_mul_of_nonneg_left hretained (exp_pos _).le)
  have he := exp_le_exp.mp hh
  linarith
end Bounty
end
section
open scoped BigOperators InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem position_block_kernel_localization {X : Type*} [Fintype X]
    (position : X → ℤ) {mass : ℝ} (hmass : 0 ≤ mass)
    (K : X → X → ℂ) {H : ℤ} (hH : 0 < H) (j : ℤ) (f g : ℤ → ℂ)
    (hK : ∀ x y, H < |position x - position y| → K x y = 0) :
    inner ℂ (finitePositionVector position mass (integerBlockMask id H j f))
      (finiteKernelOperator K (finitePositionVector position mass g)) =
    inner ℂ (finitePositionVector position mass (integerBlockMask id H j f))
      (finiteKernelOperator K
        (finitePositionVector position mass (integerBlockNearMask id H j g))) := by
  classical
  rw [finite_position_vector_kernel_pairing position hmass,
    finite_position_vector_kernel_pairing position hmass]
  congr 1
  have h := integerBlock_kernel_localization Finset.univ position hH j K
    (fun x => f (position x)) (fun x => g (position x)) (fun x _ y _ => hK x y)
  simpa only [starRingEnd_apply, Finset.mul_sum, mul_assoc, integerBlockMask, integerBlockNearMask, id_eq] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem position_block_kernel_pairing {X : Type*} [Fintype X]
    (position : X → ℤ) {mass : ℝ} (hmass : 0 ≤ mass)
    (K : X → X → ℂ) (S : Finset ℤ) {H : ℤ} (hH : 0 < H) (f g : ℤ → ℂ)
    (hf : ∀ x, position x ∉ S → f (position x) = 0)
    (hK : ∀ x y, H < |position x - position y| → K x y = 0) :
    inner ℂ (finitePositionVector position mass f)
      (finiteKernelOperator K (finitePositionVector position mass g)) =
    ∑ j ∈ S.image (fun n => n / H),
      inner ℂ (finitePositionVector position mass (integerBlockMask id H j f))
        (finiteKernelOperator K
          (finitePositionVector position mass (integerBlockNearMask id H j g))) := by
  rw [← position_block_vector_sum position mass S H f hf, sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  exact position_block_kernel_localization position hmass K hH j f g hK
end Bounty
end
section
open scoped BigOperators InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def positionBlockFiber {X : Type*} (position : X → ℤ) (mass : ℝ)
    (H j n : ℤ) : EuclideanSpace ℂ X :=
  if n / H = j then finiteFiberVector position mass n else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem position_block_coefficients_bound (S : Finset ℤ) {H : ℤ} (hH : 0 < H)
    (j : ℤ) (f : ℤ → ℂ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ n ∈ S, ‖f n‖ ≤ M) :
    (∑ n : S, ‖integerBlockMask id H j f n.val‖ ^ 2) ≤ (H.toNat : ℝ) * M ^ 2 := by
  classical
  rw [Finset.sum_coe_sort S (fun n : ℤ => ‖integerBlockMask id H j f n‖ ^ 2)]
  have h := integerBlock_sq_norm_le_card_mul S hH j f hM hf
  have ht (n : ℤ) : ‖integerBlockMask id H j f n‖ ^ 2 =
      if n / H = j then ‖f n‖ ^ 2 else 0 := by
    by_cases hn : n / H = j <;> simp [integerBlockMask, hn]
  simpa only [ht, Finset.sum_filter] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem position_block_fiber_sum {X : Type*} [Fintype X]
    (position : X → ℤ) (mass : ℝ) (S : Finset ℤ) (H j : ℤ) (f : ℤ → ℂ)
    (hf : ∀ x, position x ∉ S → f (position x) = 0) :
    finitePositionVector position mass (integerBlockMask id H j f) =
      ∑ n : S, integerBlockMask id H j f n.val • positionBlockFiber position mass H j n.val := by
  classical
  rw [finite_position_vector_fiber_sum position mass (integerBlockMask id H j f) S
    (by intro x hx; simp [integerBlockMask, hf x hx]),
    Finset.sum_coe_sort S (fun n : ℤ => integerBlockMask id H j f n • positionBlockFiber position mass H j n)]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n / H = j <;> simp [positionBlockFiber, integerBlockMask, hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem position_block_fiber_trace {X : Type*} [Fintype X]
    (position : X → ℤ) (mass : ℝ) (S : Finset ℤ) (H : ℤ)
    (T : EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X) :
    (∑ j : S.image (fun n => n / H), ∑ n : S,
      (inner ℂ (positionBlockFiber position mass H j.val n.val)
        (T (positionBlockFiber position mass H j.val n.val))).re) =
      ∑ n ∈ S, (inner ℂ (finiteFiberVector position mass n)
        (T (finiteFiberVector position mass n))).re := by
  classical
  have ht (j n : ℤ) : (inner ℂ (positionBlockFiber position mass H j n)
      (T (positionBlockFiber position mass H j n))).re =
      if n / H = j then (inner ℂ (finiteFiberVector position mass n)
        (T (finiteFiberVector position mass n))).re else 0 := by
    by_cases hn : n / H = j <;> simp [positionBlockFiber, hn]
  simp_rw [ht]
  rw [Finset.sum_comm, Finset.sum_coe_sort S (fun n : ℤ =>
    ∑ j : S.image (fun n => n / H), if n / H = j.val then
      (inner ℂ (finiteFiberVector position mass n) (T (finiteFiberVector position mass n))).re else 0)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_coe_sort (S.image (fun n => n / H)) (fun j : ℤ =>
    if n / H = j then (inner ℂ (finiteFiberVector position mass n)
      (T (finiteFiberVector position mass n))).re else 0), Finset.sum_eq_single (n / H)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact (h (Finset.mem_image_of_mem (fun n => n / H) hn)).elim
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_forest_rank_split_parameters {a c ε C E : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) (hC : 0 ≤ C) (hE : 0 ≤ E) :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℕ, L ^ a ≤ (N : ℝ) →
      ∀ b A z : ℝ, L ^ c ≤ b → A ≤ L ^ (C * ((N : ℝ) + 1)) →
        0 ≤ z → z ≤ Real.exp (-b) →
        let r := Nat.ceil (((2 * C + E + 1) * N * Real.log L) / b)
        A * z ^ r / (1 - z) ≤ L ^ (-(E * N)) ∧ (r : ℝ) / N ≤ ε := by
  have hK : 0 ≤ 2 * C + E + 1 := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hc).eventually_ge_atTop (Real.log 2),
    eventually_forest_rank_cutoff_small ha hc hε hK] with L hL hb hsmall
  intro N hN b A z hbc hA hz hzb
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hNpos : (0 : ℝ) < N := (Real.rpow_pos_of_pos hL0 a).trans_le hN
  have hN1 : 1 ≤ N := by
    have hp : 0 < N := by exact_mod_cast hNpos
    omega
  exact ⟨forest_rank_cutoff_tail N hL hC (hb.trans hbc) hN1 hA hz hzb,
    hsmall N hN b hbc⟩
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSharedIndex {G : Type*} {J : ℕ} (C : G → Finset (Fin J)) :=
  Σ g, ↥(univ \ C g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSharedFactor {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) : ℕ :=
  ∏ a : PhysicalSharedIndex C, (L a.1 (Sum.inl a.2.val)).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFreeFactor {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J))
    (aux : PhysicalAuxLabels P C) : ℕ := ∏ g, ∏ j : C g, (aux g j).val
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (L : PhysicalMarkLists P J ell)
include G sharedInstance1 P J ell C L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_D_shared_free  (aux : PhysicalAuxLabels P C) :
    physicalD C L aux = physicalSharedFactor C L * physicalFreeFactor C aux := by
  classical
  simp only [physicalD, physicalGroupD, prod_mul_distrib, physicalSharedFactor,
    physicalFreeFactor, Fintype.prod_sigma]
  congr 1
  apply prod_congr rfl
  intro g _
  exact (prod_coe_sort (univ \ C g) (fun j => (L g (Sum.inl j)).val)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_factor_pos  (hprime : ∀ g p, p ∈ P g → p.Prime) :
    0 < physicalSharedFactor C L := by
  classical
  exact prod_pos (fun a _ => (hprime a.1 _ (L a.1 (Sum.inl a.2.val)).property).pos)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_factor_dvd  (n : ℤ)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hmarks : ∀ g s, ((L g s).val : ℤ) ∣ n) :
    (physicalSharedFactor C L : ℤ) ∣ n := by
  classical
  unfold physicalSharedFactor
  rw [Nat.cast_prod]
  apply prod_dvd_of_coprime _ (fun a _ => hmarks a.1 (Sum.inl a.2.val))
  intro a _ b _ hab
  change IsCoprime (((L a.1 (Sum.inl a.2.val)).val : ℕ) : ℤ)
    (((L b.1 (Sum.inl b.2.val)).val : ℕ) : ℤ)
  apply (physical_prime_pool_coprime hdis hprime
    (i := ⟨a.1, L a.1 (Sum.inl a.2.val)⟩)
    (j := ⟨b.1, L b.1 (Sum.inl b.2.val)⟩) ?_).isCoprime
  intro he
  have hg : a.1 = b.1 := congrArg (fun p : PhysicalPrime P => p.1) he
  rcases a with ⟨g, a⟩
  rcases b with ⟨h, b⟩
  dsimp only at hg
  subst h
  have hp := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hj : a.val = b.val := Sum.inl.inj ((L g).injective hp)
  exact hab (by congr; exact Subtype.ext hj)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_factor_supported {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (hprime : ∀ g p, p ∈ P g → p.Prime) :
    physicalSharedFactor C L ∈ Nat.factoredNumbers (univ.biUnion P) := by
  classical
  have hp : ∀ a : PhysicalSharedIndex C,
      (L a.1 (Sum.inl a.2.val)).val ∈ Nat.factoredNumbers (univ.biUnion P) := by
    intro a
    apply Nat.mem_factoredNumbers_of_primeFactors_subset
      (hprime a.1 _ (L a.1 (Sum.inl a.2.val)).property).ne_zero
    rw [(hprime a.1 _ (L a.1 (Sum.inl a.2.val)).property).primeFactors]
    exact singleton_subset_iff.mpr (mem_biUnion.mpr
      ⟨a.1, mem_univ _, (L a.1 (Sum.inl a.2.val)).property⟩)
  unfold physicalSharedFactor
  induction (univ : Finset (PhysicalSharedIndex C)) using Finset.induction_on with
  | empty =>
      rw [prod_empty]
      exact Nat.mem_factoredNumbers_of_primeFactors_subset (by decide) (by simp)
  | @insert a s ha ih =>
      rw [prod_insert ha]
      exact Nat.mul_mem_factoredNumbers (hp a) ih
end Bounty
end
section
open MeasureTheory Finset
namespace Bounty
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateLargePWindowMass (c L q : ℝ) (r jStar : ℕ) (X : ℝ) : ℝ :=
  ∑ u ∈ (arithmeticProductWindow 1 (exp L)).filter
    (fun u => X < (primePoolPart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u : ℝ)),
      candidateCoefficient c L q r jStar u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_coefficient_real_test_of_free (c L q : ℝ) (r jStar : ℕ) (F : ℕ → ℝ)
    (hfree : ∀ n, candidateQWeight c L r jStar n ≠ 0 →
      n ≠ 0 ∧ Disjoint n.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) :
    (∑ u ∈ arithmeticProductWindow 1 (exp L), candidateCoefficient c L q r jStar u*F u) =
      ∑ p ∈ candidateSmallPSet c L (16*exp L+1), candidatePWeight c L q p *
        ∑ n ∈ arithmeticProductWindow p (exp L), candidateQWeight c L r jStar n*F (p*n) := by
  have h := candidate_coefficient_complex_test_of_free c L q r jStar (fun n => (F n : ℂ)) hfree
  have hh := congrArg Complex.re h
  simpa using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_large_P_window_convolution (c L q : ℝ) (r jStar : ℕ) (X : ℝ)
    (hfree : ∀ n, candidateQWeight c L r jStar n ≠ 0 →
      n ≠ 0 ∧ Disjoint n.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) :
    candidateLargePWindowMass c L q r jStar X =
      ∑ p ∈ (candidateSmallPSet c L (16*exp L+1)).filter (fun p : ℕ => X < (p : ℝ)),
        candidatePWeight c L q p *
          ∑ n ∈ arithmeticProductWindow p (exp L), candidateQWeight c L r jStar n := by
  classical
  have hh := candidate_coefficient_real_test_of_free c L q r jStar
    (fun u => if X < (primePoolPart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u : ℝ)
      then 1 else 0) hfree
  unfold candidateLargePWindowMass
  rw [sum_filter]
  simp only [mul_ite, mul_one, mul_zero] at hh
  rw [hh, sum_filter]
  apply sum_congr rfl
  intro p hp
  have hsupport := ((mem_candidateSmallPSet_iff c L _ p).mp hp).2
  have hin : (∑ n ∈ arithmeticProductWindow p (exp L),
      if X < (primePoolPart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) (p*n) : ℝ)
      then candidateQWeight c L r jStar n else 0) =
      ∑ n ∈ arithmeticProductWindow p (exp L),
        if X < (p : ℝ) then candidateQWeight c L r jStar n else 0 := by
    apply sum_congr rfl
    intro n hn
    by_cases hz : candidateQWeight c L r jStar n = 0
    · simp only [hz, ite_self]
    · rw [primePoolPart_mul_of_free hsupport (hfree n hz).1 (hfree n hz).2]
  rw [hin]
  by_cases hX : X < (p : ℝ) <;> simp only [hX, if_true, if_false, sum_const_zero, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_large_P_window_le_tail {c L q : ℝ} (hcL : 0 ≤ c*L) (hq : 0 ≤ q)
    (r jStar : ℕ) (X : ℝ)
    (hfree : ∀ n, candidateQWeight c L r jStar n ≠ 0 →
      n ≠ 0 ∧ Disjoint n.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) :
    candidateLargePWindowMass c L q r jStar X ≤
      16*exp L*candidateMarkedSmoothTail c L q 1 X*candidateQHarmonicMass c L r jStar := by
  classical
  rw [candidate_large_P_window_convolution c L q r jStar X hfree]
  let S := (candidateSmallPSet c L (16*exp L+1)).filter (fun p : ℕ => X < (p : ℝ))
  have hQ : 0 ≤ candidateQHarmonicMass c L r jStar :=
    tsum_nonneg (fun n => div_nonneg (candidate_Q_weight_nonneg c L r jStar n) (Nat.cast_nonneg n))
  calc
    _ ≤ ∑ p ∈ S, candidatePWeight c L q p *
        ((16*exp L/(p : ℝ))*candidateQHarmonicMass c L r jStar) := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (candidate_Q_window_le_harmonic c L r jStar
        (candidate_small_P_set_nonzero (mem_filter.mp hp).1)) (candidate_P_weight_nonneg c L hq p)
    _ = 16*exp L*(∑ p ∈ S, candidatePWeight c L q p/(p : ℝ))*
        candidateQHarmonicMass c L r jStar := by
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (candidate_finite_P_tail_le hcL hq X S
        (fun p hp => ((mem_candidateSmallPSet_iff c L _ p).mp (mem_filter.mp hp).1).2)
        (fun p hp => (mem_filter.mp hp).2.le)) (by positivity)) hQ
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CandidateTakenSlot (c L : ℝ) (r : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) :=
  {slot : (candidateQIndices c L) × Fin r // take ((candidateAllocationOrder c L r).symm slot) = true}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CandidateRemainingSlot (c L : ℝ) (r : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) :=
  {slot : (candidateQIndices c L) × Fin r // ¬take ((candidateAllocationOrder c L r).symm slot) = true}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateTakenComplexCoefficient (c L : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (e : ℕ) : ℂ :=
  orderedSlotComplexWeight
    (fun slot : CandidateTakenSlot c L r take => candidateQSlotChoices c L r jStar slot.val)
    (fun slot => twist slot.val) e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRemainingComplexCoefficient (c L : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (h : ℕ) : ℂ :=
  orderedSlotComplexWeight
    (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val)
    (fun slot => twist slot.val) h /
      (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRemainingRoughSlot (c L : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm (candidateRoughSlot c L r jStar hr hj)) = false) :
    CandidateRemainingSlot c L r take :=
  ⟨candidateRoughSlot c L r jStar hr hj, by simp only [hkeep, Bool.false_eq_true, not_false_eq_true]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateResidualPrimeCoefficient (c L : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm (candidateRoughSlot c L r jStar hr hj)) = false)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (q : ℕ) : ℂ :=
  orderedSlotComplexWeight
    (fun slot : {slot : CandidateRemainingSlot c L r take //
        slot ≠ candidateRemainingRoughSlot c L r jStar hr hj take hkeep} =>
      candidateQSlotChoices c L r jStar slot.val.val)
    (fun slot => twist slot.val.val) q /
      (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_remaining_rough_convolution (c L : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm (candidateRoughSlot c L r jStar hr hj)) = false)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (h : ℕ) :
    candidateRemainingComplexCoefficient c L r jStar take twist h =
      ∑ p : candidateRoughBand c L jStar,
      ∑ q ∈ orderedSlotProductSupport
        (fun slot : {slot : CandidateRemainingSlot c L r take //
          slot ≠ candidateRemainingRoughSlot c L r jStar hr hj take hkeep} =>
          candidateQSlotChoices c L r jStar slot.val.val),
        if p.val*q=h then twist (candidateRoughSlot c L r jStar hr hj) p.val *
          candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep twist q else 0 := by
  unfold candidateRemainingComplexCoefficient
  rw [ordered_slot_complex_single_convolution _ _
    (candidateRemainingRoughSlot c L r jStar hr hj take hkeep)]
  have hchoice : candidateQSlotChoices c L r jStar
      (candidateRemainingRoughSlot c L r jStar hr hj take hkeep).val = candidateRoughBand c L jStar := by
    simp only [candidateRemainingRoughSlot, candidateQSlotChoices, candidateRoughSlot,
      and_self, if_true]
  simp only [sum_div, ite_div, zero_div, candidateResidualPrimeCoefficient, mul_div_assoc]
  rw [hchoice]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocated_factor_eq_taken_product (c L : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) :
    candidateAllocatedFactor c L r jStar x take =
      orderedSlotProduct
        (fun slot : CandidateTakenSlot c L r take => candidateQSlotChoices c L r jStar slot.val)
        (fun slot => x slot.val) := by
  classical
  unfold candidateAllocatedFactor orderedSlotProduct
  calc
    _ = ∏ slot : (candidateQIndices c L) × Fin r,
        if take ((candidateAllocationOrder c L r).symm slot) = true then (x slot).val else 1 := by
      apply Fintype.prod_equiv (candidateAllocationOrder c L r)
      intro i
      simp only [Equiv.symm_apply_apply, candidateAllocationValue]
    _ = ∏ slot ∈ univ.filter
        (fun slot => take ((candidateAllocationOrder c L r).symm slot) = true), (x slot).val := by
      rw [prod_filter]
    _ = _ := prod_subtype _ (by simp) (fun slot => (x slot).val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_retained_factor_eq_remaining_product (c L : ℝ) (r jStar P : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) :
    candidateRetainedFactor c L r jStar P x take =
      P * orderedSlotProduct
        (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val)
        (fun slot => x slot.val) := by
  classical
  unfold candidateRetainedFactor orderedSlotProduct
  congr 1
  calc
    _ = ∏ slot : (candidateQIndices c L) × Fin r,
        if ¬take ((candidateAllocationOrder c L r).symm slot) = true then (x slot).val else 1 := by
      apply Fintype.prod_equiv (candidateAllocationOrder c L r)
      intro i
      simp only [Equiv.symm_apply_apply, candidateAllocationValue]
      cases take i <;> rfl
    _ = ∏ slot ∈ univ.filter
        (fun slot => ¬take ((candidateAllocationOrder c L r).symm slot) = true), (x slot).val := by
      rw [prod_filter]
    _ = _ := prod_subtype _ (by simp) (fun slot => (x slot).val)
end Bounty
end
section
open Finset MeasureTheory
open scoped FourierTransform
namespace Bounty
end Bounty
end
section
open MeasureTheory Finset
open scoped ContDiff FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIEMajorant (q t : ℝ) : ℝ :=
  Real.smoothTransition (2 * q * t - 1) * Real.smoothTransition (2 - t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIINMajorant (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1) * Real.smoothTransition (3 - t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIThreeLocalizer (A : ℝ) (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∏ i, typeIISmoothRho A (t i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIPulledE (a : ℝ) (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a * (Real.exp (t 1) - Real.exp (t 0))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIPulledN (b c : ℝ) (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  b * (Real.exp (t 2 - t 0) - Real.exp (t 2 - t 1)) + c * Real.exp (-t 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIPulledCutoff (A q a b c : ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  typeIIThreeLocalizer A t * typeIIEMajorant q (typeIIPulledE a t) *
    typeIINMajorant (typeIIPulledN b c t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_transition_product_bounds (u v : ℝ) :
    0 ≤ Real.smoothTransition u * Real.smoothTransition v ∧
      Real.smoothTransition u * Real.smoothTransition v ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _)).trans (by simpa using Real.smoothTransition.le_one v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_e_majorant_bounds (q t : ℝ) :
    0 ≤ typeIIEMajorant q t ∧ typeIIEMajorant q t ≤ 1 :=
  typeII_transition_product_bounds _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_n_majorant_bounds (t : ℝ) :
    0 ≤ typeIINMajorant t ∧ typeIINMajorant t ≤ 1 :=
  typeII_transition_product_bounds _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_e_majorant_eq_one {q t : ℝ} (hq : 1 ≤ q * t) (ht : t ≤ 1) :
    typeIIEMajorant q t = 1 := by
  unfold typeIIEMajorant
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_n_majorant_eq_one {t : ℝ} (ht : t ∈ Set.Icc 1 2) :
    typeIINMajorant t = 1 := by
  unfold typeIINMajorant
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_e_majorant_eq_zero {q t : ℝ} (ht : 2 * q * t ≤ 1 ∨ 2 ≤ t) :
    typeIIEMajorant q t = 0 := by
  rcases ht with ht | ht
  · simp only [typeIIEMajorant, Real.smoothTransition.zero_of_nonpos (by linarith : 2*q*t-1≤0), zero_mul]
  · simp only [typeIIEMajorant, Real.smoothTransition.zero_of_nonpos (by linarith : 2-t≤0), mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_n_majorant_eq_zero {t : ℝ} (ht : 2 * t ≤ 1 ∨ 3 ≤ t) :
    typeIINMajorant t = 0 := by
  rcases ht with ht | ht
  · simp only [typeIINMajorant, Real.smoothTransition.zero_of_nonpos (by linarith : 2*t-1≤0), zero_mul]
  · simp only [typeIINMajorant, Real.smoothTransition.zero_of_nonpos (by linarith : 3-t≤0), mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_three_localizer_eq_one {A : ℝ} {t : EuclideanSpace ℝ (Fin 3)}
    (ht : ∀ i, t i ∈ Set.Icc (-A) A) : typeIIThreeLocalizer A t = 1 := by
  apply prod_eq_one
  intro i hi
  exact typeII_smooth_rho_eq_one (ht i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_three_localizer_hasCompactSupport (A : ℝ) :
    HasCompactSupport (typeIIThreeLocalizer A) := by
  let K : Set (Fin 3 → ℝ) := {t | ∀ i, t i ∈ Set.Icc (-A-1) (A+1)}
  have hK : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_Icc)
  apply HasCompactSupport.intro ((PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isCompact_preimage.mpr hK)
  intro t ht
  have hn : ¬ ∀ i, t i ∈ Set.Icc (-A-1) (A+1) := ht
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  exact prod_eq_zero (mem_univ i) (typeII_smooth_rho_eq_zero hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_three_localizer_contDiff (A : ℝ) :
    ContDiff ℝ ∞ (typeIIThreeLocalizer A) := by
  apply contDiff_prod
  intro i hi
  exact (typeII_smooth_rho_contDiff A).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_cutoff_contDiff (A q a b c : ℝ) :
    ContDiff ℝ ∞ (typeIIPulledCutoff A q a b c) := by
  have hp (i : Fin 3) : ContDiff ℝ ∞ (fun t : EuclideanSpace ℝ (Fin 3) => t i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
  unfold typeIIPulledCutoff typeIIEMajorant typeIINMajorant typeIIPulledE typeIIPulledN
  apply ContDiff.mul
  · exact (typeII_three_localizer_contDiff A).mul (by fun_prop)
  · fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_cutoff_hasCompactSupport (A q a b c : ℝ) :
    HasCompactSupport (typeIIPulledCutoff A q a b c) :=
  (typeII_three_localizer_hasCompactSupport A).mul_right.mul_right
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIPulledSchwartz (A q a b c : ℝ) :
    SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ :=
  ((typeII_pulled_cutoff_hasCompactSupport A q a b c).comp_left
    (g := fun x : ℝ => (x : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (typeII_pulled_cutoff_contDiff A q a b c))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIPulledFourier (A q a b c : ℝ) :
    SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := 𝓕 (typeIIPulledSchwartz A q a b c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_integrable (A q a b c : ℝ) :
    Integrable (typeIIPulledFourier A q a b c) := (typeIIPulledFourier A q a b c).integrable
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_inversion (A q a b c : ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    (typeIIPulledCutoff A q a b c t : ℂ) =
      ∫ ξ : EuclideanSpace ℝ (Fin 3),
        Complex.exp (((2 * Real.pi * inner ℝ ξ t : ℝ) : ℂ) * Complex.I) *
          typeIIPulledFourier A q a b c ξ := by
  have hi := congrArg (fun f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ => f t)
    (FourierPair.fourierInv_fourier_eq (E := SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
      (F := SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) (typeIIPulledSchwartz A q a b c))
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  change (∫ ξ : EuclideanSpace ℝ (Fin 3),
    Complex.exp (((2 * Real.pi * inner ℝ ξ t : ℝ) : ℂ) * Complex.I) •
      typeIIPulledFourier A q a b c ξ) = (typeIIPulledCutoff A q a b c t : ℂ) at hi
  simpa only [smul_eq_mul] using hi.symm
end Bounty
end
section
open Filter
open scoped ContDiff Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smoothTransition_fderiv_hasCompactSupport :
    HasCompactSupport (fderiv ℝ Real.smoothTransition) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))
  intro x hx
  by_cases hlo : x < 0
  · have heq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_lt_nhds hlo] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [heq.fderiv_eq]
    simp
  · have hhi : 1 < x := lt_of_not_ge (fun h => hx ⟨le_of_not_gt hlo, h⟩)
    have heq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [eventually_gt_nhds hhi] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [heq.fderiv_eq]
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smoothTransition_hasTemperateGrowth :
    Function.HasTemperateGrowth Real.smoothTransition := by
  have hcd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  apply Function.HasTemperateGrowth.of_fderiv
    (smoothTransition_fderiv_hasCompactSupport.hasTemperateGrowth ?_)
    (hcd.differentiable (by simp)) (k := 0) (C := 1)
  · intro x
    simpa only [pow_zero, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg x)] using Real.smoothTransition.le_one x
  · exact hcd.fderiv_right (by simp)
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIISeparatedH (W : ℕ → ℝ) (H : ℕ → ℂ) (ρ : ℝ) (h : ℕ) : ℂ :=
  typeIIPhase ρ h * (W h : ℂ) * H h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIDirectEndpoint (M H : Finset ℕ) (A B : ℕ → ℂ)
    (t : ℝ) (v : ℕ) : ℂ :=
  ∑ m ∈ M, ∑ h ∈ H, if m*h=v then A m * typeIIPhase t m * conj (B h) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIICrossPairCoefficient (M H : Finset ℕ) (A : ℕ → ℂ)
    (W : ℕ → ℝ) (B : ℕ → ℂ) (ρ ξ₁ ξ₂ ξ₃ : ℝ) (z w : ℕ) : ℂ :=
  ∑ m ∈ M, ∑ h' ∈ H, ∑ m' ∈ M, ∑ h ∈ H,
    if m'*h=z ∧ m*h'=w then
      A m * conj (A m') * typeIISeparatedH W B ρ h * conj (typeIISeparatedH W B ρ h') *
        typeIIPhase ξ₁ m * typeIIPhase ξ₂ m' * typeIIPhase ξ₃ z else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cross_pair_coefficient_factorization
    (M H : Finset ℕ) (A : ℕ → ℂ) (W : ℕ → ℝ) (B : ℕ → ℂ)
    (ρ ξ₁ ξ₂ ξ₃ : ℝ) (z w : ℕ)
    (hM : ∀ m ∈ M, 0 < m) (hH : ∀ h ∈ H, 0 < h)
    (hW : ∀ m ∈ M, ∀ h ∈ H, W (m*h)=W h) :
    typeIICrossPairCoefficient M H A W B ρ ξ₁ ξ₂ ξ₃ z w =
      typeIIPhase (ρ+ξ₃) z * typeIIPhase (-ρ) w *
        conj (typeIIDirectEndpoint M H A B (ρ-ξ₂) z) *
        typeIIDirectEndpoint M H A B (ξ₁+ρ) w * (W z : ℂ) * (W w : ℂ) := by
  classical
  have hconj (b : Prop) [Decidable b] (x y : ℂ) :
      conj (if b then x else y) = if b then conj x else conj y := by
    split_ifs <;> rfl
  unfold typeIICrossPairCoefficient typeIIDirectEndpoint typeIISeparatedH
  simp only [map_sum, hconj, map_mul, map_zero, Complex.conj_ofReal, starRingEnd_self_apply,
    mul_sum, sum_mul]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro h' hh'
  apply sum_congr rfl
  intro m' hm'
  apply sum_congr rfl
  intro h hh
  by_cases hz : m'*h=z
  · by_cases hw : m*h'=w
    · simp only [hz, hw, and_self, if_true]
      have hWz : W h=W z := by rw [← hz, hW m' hm' h hh]
      have hWw : W h'=W w := by rw [← hw, hW m hm h' hh']
      rw [hWz, hWw]
      have hp := typeIIPhase_endpoint_factorization_of_eq ξ₁ ξ₂ ξ₃ ρ
        (hM m hm) (hM m' hm') (hH h hh) (hH h' hh') hz.symm hw.symm
      linear_combination (A m * conj (A m') * B h * conj (B h') * (W z : ℂ) * (W w : ℂ)) * hp
    · simp only [hz, hw, and_false, if_false, if_true, mul_zero, zero_mul]
  · simp only [hz, false_and, if_false, mul_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_pool_part_mul_free_left {P : Finset ℕ} {m h : ℕ}
    (hm : m ≠ 0) (hh : h ≠ 0) (hfree : Disjoint m.primeFactors P) :
    primePoolPart P (m*h) = primePoolPart P h := by
  rw [primePoolPart_mul P hm hh,
    primePoolPart_eq_one_of_disjoint hfree.symm
      (Nat.mem_factoredNumbers_of_primeFactors_subset hm (subset_refl _)), one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_pool_free_part_mul_free_left {P : Finset ℕ} {m h : ℕ}
    (hm : m ≠ 0) (hh : h ≠ 0) (hfree : Disjoint m.primeFactors P) :
    primePoolFreePart P (m*h) = m*primePoolFreePart P h := by
  unfold primePoolFreePart
  rw [prime_pool_part_mul_free_left hm hh hfree, Nat.mul_div_assoc m (primePoolPart_dvd P h)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_factors_disjoint_of_rough {P : Finset ℕ} {m : ℕ} {W : ℝ}
    (hP : ∀ p ∈ P, (p : ℝ) ≤ W)
    (hm : ∀ p ∈ m.primeFactors, W < (p : ℝ)) : Disjoint m.primeFactors P := by
  apply disjoint_left.mpr
  intro p hp hpP
  exact (hm p hp).not_ge (hP p hpP)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIBoundaryWindow (x δ : ℝ) : Finset ℕ :=
  Icc ⌈(1 - δ) * x⌉₊ ⌊(1 + δ) * x⌋₊ ∪
    Icc ⌈(16 - δ) * x⌉₊ ⌊(16 + δ) * x⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_typeII_boundary_window_iff {x δ : ℝ} {u : ℕ}
    (hx : 0 ≤ x) (hδ0 : 0 ≤ δ) :
    u ∈ typeIIBoundaryWindow x δ ↔
      ((1 - δ) * x ≤ (u : ℝ) ∧ (u : ℝ) ≤ (1 + δ) * x) ∨
        ((16 - δ) * x ≤ (u : ℝ) ∧ (u : ℝ) ≤ (16 + δ) * x) := by
  have hupper1 : 0 ≤ (1 + δ) * x := mul_nonneg (by linarith) hx
  have hupper16 : 0 ≤ (16 + δ) * x := mul_nonneg (by linarith) hx
  simp only [typeIIBoundaryWindow, mem_union, mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff hupper1, Nat.le_floor_iff hupper16]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundary_interval_card_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
  apply nat_finset_card_le_real_span _ hab
  intro n hn
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
  exact ⟨(Nat.le_ceil a).trans (Nat.cast_le.mpr hlo),
    (Nat.cast_le.mpr hhi).trans (Nat.floor_le (ha.trans hab))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_boundary_window_card_le {x δ : ℝ}
    (hx : 1 ≤ x) (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) :
    ((typeIIBoundaryWindow x δ).card : ℝ) ≤ 4 * δ * x + 2 := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hspan1 : (1 - δ) * x ≤ (1 + δ) * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx0
  have hspan16 : (16 - δ) * x ≤ (16 + δ) * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx0
  have h1 := boundary_interval_card_le
    (mul_nonneg (by linarith : 0 ≤ 1 - δ) hx0) hspan1
  have h16 := boundary_interval_card_le
    (mul_nonneg (by linarith : 0 ≤ 16 - δ) hx0) hspan16
  have hcard := Nat.cast_le (α := ℝ).mpr
    (card_union_le (Icc ⌈(1 - δ) * x⌉₊ ⌊(1 + δ) * x⌋₊)
      (Icc ⌈(16 - δ) * x⌉₊ ⌊(16 + δ) * x⌋₊))
  rw [Nat.cast_add] at hcard
  change ((typeIIBoundaryWindow x δ).card : ℝ) ≤ _ at hcard
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_typeII_boundary_window_bounds {x δ : ℝ} {u : ℕ}
    (hx : 1 ≤ x) (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hu : u ∈ typeIIBoundaryWindow x δ) :
    0 < u ∧ (u : ℝ) ≤ 17 * x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hlower1 : 0 < (1 - δ) * x := mul_pos (by linarith) hxpos
  have hlower16 : 0 < (16 - δ) * x := mul_pos (by linarith) hxpos
  have hupper1 : (1 + δ) * x ≤ 17 * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx0
  have hupper16 : (16 + δ) * x ≤ 17 * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx0
  rcases (mem_typeII_boundary_window_iff hx0 hδ0).mp hu with hu1 | hu16
  · exact ⟨Nat.cast_pos.mp (hlower1.trans_le hu1.1), hu1.2.trans hupper1⟩
  · exact ⟨Nat.cast_pos.mp (hlower16.trans_le hu16.1), hu16.2.trans hupper16⟩
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Full
variable {G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*)
  (Δ D D' : ∀ c, A c → G → ℤ)
  (hD : ∀ c a g p, ((n g p : ℤ) ∣ D c a g ↔ (n g p : ℤ) ∣ D' c a g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveDilationEventEquiv
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FullActiveEdgeEvent n S B A Δ D x ≃ FullActiveEdgeEvent n S B A Δ D' x :=
  Equiv.sigmaCongrRight (fun a => unrestrictedJointDilationEventEquiv n
    (Δ (productActiveMemorySplit S B x).1 a)
    (D (productActiveMemorySplit S B x).1 a)
    (D' (productActiveMemorySplit S B x).1 a)
    (hD (productActiveMemorySplit S B x).1 a)
    (fun g => (S g)ᶜ.card) B (productActiveMemorySplit S B x).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_dilation_target
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullActiveEdgeEvent n S B A Δ D x) :
    fullActiveEdgeEventTarget n S B A Δ D' x (fullActiveDilationEventEquiv n S B A Δ D D' hD x e) =
      fullActiveEdgeEventTarget n S B A Δ D x e := by
  exact congrArg
    (fun y => (productActiveMemorySplit S B).symm ((productActiveMemorySplit S B x).1, y))
    (unrestricted_joint_dilation_target n
      (Δ (productActiveMemorySplit S B x).1 e.1)
      (D (productActiveMemorySplit S B x).1 e.1)
      (D' (productActiveMemorySplit S B x).1 e.1)
      (hD (productActiveMemorySplit S B x).1 e.1)
      (fun g => (S g)ᶜ.card) B (productActiveMemorySplit S B x).2 e.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_dilation_weight [Fintype G]
    (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullActiveEdgeEvent n S B A Δ D x) :
    fullActiveEdgeEventWeight n S B A Δ D' ω μ ρ V x (fullActiveDilationEventEquiv n S B A Δ D D' hD x e) =
      fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e := by
  unfold fullActiveEdgeEventWeight
  apply congrArg (ω (productActiveMemorySplit S B x).1 e.1 * ·)
  exact unrestricted_joint_dilation_weight n _ _ _ (hD _ e.1) _ B μ ρ V _ e.2
end Full
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_weight_remove_prime {G : Type*} [DecidableEq G]
    (groups : Finset G) (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ)
    (hprime : ∀ g ∈ groups, ∀ p ∈ P g, p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g : G) (hg : g ∈ groups) (k : ℕ) (ht : t g = k + 1) (n : ℕ)
    (hsq : ∀ p ∈ P g, ¬ p ^ 2 ∣ n) :
    markedDivisorWeight groups P q V t (n : ℤ) =
      (1 / V g) * ∑ p ∈ P g, if p ∣ n then
        markedDivisorWeight groups P q V (Function.update t g k) ((n / p : ℕ) : ℤ) else 0 := by
  classical
  let R := fun m : ℕ => ∏ h ∈ groups.erase g,
    markedDivisorFactor q (V h) (physicalOmega P h (m : ℤ)) (t h)
  have hR (p : ℕ) (hp : p ∈ P g) (hpn : p ∣ n) : R (n / p) = R n := by
    apply prod_congr rfl
    intro h hh
    have hne : h ≠ g := (mem_erase.mp hh).1
    have hpout : p ∉ P h := by
      intro hph
      exact disjoint_left.mp (hdis hne.symm) hp hph
    have he := physical_divisor_pool_div_other_prime P h
      (hprime h (mem_of_mem_erase hh)) (hprime g hg p hp) hpout hpn
    rw [show physicalOmega P h ((n / p : ℕ) : ℤ) = physicalOmega P h (n : ℤ) from
      congrArg Finset.card he]
  have hsplit (m : ℕ) :
      markedDivisorWeight groups P q V (Function.update t g k) (m : ℤ) =
        markedDivisorFactor q (V g) (physicalOmega P g (m : ℤ)) k * R m := by
    unfold markedDivisorWeight
    rw [← mul_prod_erase groups _ hg, Function.update_self]
    congr 1
    apply prod_congr rfl
    intro h hh
    rw [Function.update_of_ne (mem_erase.mp hh).1]
  calc
    _ = markedDivisorFactor q (V g) (physicalOmega P g (n : ℤ)) (k + 1) * R n := by
      unfold markedDivisorWeight
      rw [← mul_prod_erase groups _ hg, ht]
    _ = ((1 / V g) * ∑ p ∈ P g, if p ∣ n then
        markedDivisorFactor q (V g) (physicalOmega P g ((n / p : ℕ) : ℤ)) k else 0) * R n := by
      rw [marked_divisor_factor_remove_prime P g (hprime g hg) q (V g) n k hsq]
    _ = (1 / V g) * ∑ p ∈ P g, if p ∣ n then
        markedDivisorFactor q (V g) (physicalOmega P g ((n / p : ℕ) : ℤ)) k * R (n / p) else 0 := by
      rw [mul_assoc, sum_mul]
      congr 1
      apply sum_congr rfl
      intro p hp
      by_cases hpn : p ∣ n
      · simp only [if_pos hpn, hR p hp hpn]
      · simp only [if_neg hpn, zero_mul]
    _ = _ := by simp_rw [← hsplit]
end Bounty
end
section
open Finset Classical
namespace Bounty
section Embedding
variable {J K : Type*} {N : ℕ} {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonSlotEmbedding : (tag : Option (J ⊕ K)) → (g : Fin N) →
    Fin (fullMixedBirthCapacity S B tag g) ↪ Fin (fullMixedCommonCapacity M B tag g)
  | none, _ => Function.Embedding.refl _
  | some (.inl _), _ => Function.Embedding.refl _
  | some (.inr k), g => ((S k g)ᶜ.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonLocalEmbedding (tag : Option (J ⊕ K)) :
    FullMixedLocalBirthAddress S B tag ↪ FullMixedCommonLocalAddress M B tag :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _) (fullMixedCommonSlotEmbedding S B tag)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonStepEmbedding (steps : List (Option (J ⊕ K))) :
    FullMixedBirthAddress S B steps ↪ FullMixedCommonStepAddress M B steps :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _)
    (fun i => fullMixedCommonLocalEmbedding S B (steps.get i))
end Embedding
end Bounty
end
section
open Finset Classical
namespace Bounty
section Initial
variable {N : ℕ} {P Z : Fin N → Type*} {M : Fin N → ℕ} {B : ℕ}
  (x : ProductBoundedOrderedState P Z M B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedCommonInitialPrime (a : FullMixedCommonInitialAddress M) : (g : Fin N) × P g :=
  ⟨a.1, (x a.1).1 a.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_initial_injective (hx : FullActiveInjective x) :
    Function.Injective (fullMixedCommonInitialPrime x) :=
  (Function.Embedding.sigmaMap (Function.Embedding.refl (Fin N))
    (fun g => ⟨(x g).1, hx g⟩)).injective
variable [∀ g, DecidableEq (P g)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_initial_range (z : (g : Fin N) × P g) :
    z.2 ∈ fullActiveInitialLedger x z.1 ↔ ∃ a, fullMixedCommonInitialPrime x a = z := by
  constructor
  · intro hz
    obtain ⟨i, _, hi⟩ := mem_image.mp hz
    refine ⟨⟨z.1, i⟩, ?_⟩
    exact congrArg (Sigma.mk z.1) hi
  · rintro ⟨a, rfl⟩
    exact mem_image.mpr ⟨a.2, mem_univ _, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_initial_avoids_iff {A : Type*}
    (birth : A → Option ((g : Fin N) × P g)) :
    (∀ i a, birth a ≠ some (fullMixedCommonInitialPrime x i)) ↔
      (∀ a z, birth a = some z → z.2 ∉ fullActiveInitialLedger x z.1) := by
  constructor
  · intro h a z hz hmem
    obtain ⟨i, hi⟩ := (full_mixed_common_initial_range x z).mp hmem
    exact h i a (hz.trans (congrArg some hi.symm))
  · intro h i a ha
    exact h a (fullMixedCommonInitialPrime x i) ha
      ((full_mixed_common_initial_range x _).mpr ⟨i, rfl⟩)
end Initial
end Bounty
end
section
namespace Bounty
variable {J K : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullMixedCommonLexAddress :=
  Lex ((Lex ((g : Fin N) × Fin (M g))) ⊕
    (Lex ((i : Fin steps.length) ×
      Lex ((g : Fin N) × Fin (fullMixedCommonCapacity M B (steps.get i) g)))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedCommonLexEquiv : FullMixedCommonLexAddress M B steps ≃
    FullMixedCommonBirthAddress M B steps where
  toFun a := match ofLex a with
    | .inl b => .inl (ofLex b)
    | .inr b => .inr ⟨(ofLex b).1, ofLex (ofLex b).2⟩
  invFun a := toLex (match a with
    | .inl b => .inl (toLex b)
    | .inr b => .inr (toLex ⟨b.1, toLex b.2⟩))
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonBirthOrder :
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ≃
      FullMixedCommonBirthAddress M B steps :=
  (Fintype.orderIsoFinOfCardEq (FullMixedCommonLexAddress M B steps)
    (Fintype.card_congr (fullMixedCommonLexEquiv M B steps))).toEquiv.trans
      (fullMixedCommonLexEquiv M B steps)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedCommonBirthStage : FullMixedCommonBirthAddress M B steps → ℕ
  | .inl _ => 0
  | .inr a => a.1.val + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_lex_stage_monotone :
    Monotone (fun a => fullMixedCommonBirthStage M B steps
      (fullMixedCommonLexEquiv M B steps a)) := by
  intro a b h
  cases h with
  | inl h => exact le_rfl
  | sep a b => exact Nat.zero_le _
  | inr h =>
    rcases Sigma.Lex.le_def.mp h with hlt | ⟨heq, _⟩
    · exact Nat.add_le_add_right (Fin.le_iff_val_le_val.mp hlt.le) 1
    · exact Nat.add_le_add_right (Fin.le_iff_val_le_val.mp heq.le) 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_order_stage_monotone :
    Monotone (fun i => fullMixedCommonBirthStage M B steps
      (fullMixedCommonBirthOrder M B steps i)) :=
  (full_mixed_common_lex_stage_monotone M B steps).comp
    (Fintype.orderIsoFinOfCardEq (FullMixedCommonLexAddress M B steps)
      (Fintype.card_congr (fullMixedCommonLexEquiv M B steps))).monotone
end Bounty
end
section
open MeasureTheory
open scoped FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_kernel_fourier_formula (ξ : ℝ) :
    𝓕 localMellinKernelSchwartz ξ =
      ∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) *
        (localMellinKernel x : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]
  congr 2
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_kernel_fourier_deviation (ξ : ℝ) :
    ‖𝓕 localMellinKernelSchwartz ξ - 1‖ ≤
      (4 * Real.pi / (16 * Real.pi + 1)) * |ξ| := by
  let phase : ℝ → ℂ := fun x => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I)
  have hiR : Integrable localMellinKernel :=
    local_mellin_kernel_contDiff.continuous.integrable_of_hasCompactSupport local_mellin_kernel_compact
  have hi : Integrable (fun x => (localMellinKernel x : ℂ)) := hiR.ofReal
  have hphase : ∀ x, ‖phase x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have hfi : Integrable (fun x => phase x * (localMellinKernel x : ℂ)) := by
    apply hi.norm.mono'
    · have hc : Continuous (fun x => phase x * (localMellinKernel x : ℂ)) := by
        dsimp only [phase]
        apply Continuous.mul
        · fun_prop
        · exact Complex.continuous_ofReal.comp local_mellin_kernel_contDiff.continuous
      exact hc.aestronglyMeasurable
    · filter_upwards [] with x
      rw [norm_mul, hphase, one_mul]
  have hone : (∫ x : ℝ, (localMellinKernel x : ℂ)) = 1 := by
    rw [integral_complex_ofReal, local_mellin_kernel_integral]
    norm_num
  have hp (x : ℝ) : ‖phase x - 1‖ ≤ 2 * Real.pi * |x| * |ξ| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -2 * Real.pi * x * ξ)
    rw [mul_comm Complex.I] at h
    dsimp only [phase]
    calc
      _ ≤ ‖-2 * Real.pi * x * ξ‖ := h
      _ = _ := by simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hbound (x : ℝ) : ‖phase x * (localMellinKernel x : ℂ) - (localMellinKernel x : ℂ)‖ ≤
      ((4 * Real.pi / (16 * Real.pi + 1)) * |ξ|) * localMellinKernel x := by
    by_cases hz : localMellinKernel x = 0
    · simp [hz]
    · have hx : |x| ≤ 2 / (16 * Real.pi + 1) :=
        le_of_not_gt (fun h => hz (local_mellin_kernel_support h))
      rw [← sub_one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (local_mellin_kernel_nonneg x)]
      apply mul_le_mul_of_nonneg_right _ (local_mellin_kernel_nonneg x)
      apply (hp x).trans
      have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * Real.pi * |ξ| by positivity)
      convert hh using 1 <;> ring
  rw [local_mellin_kernel_fourier_formula]
  change ‖(∫ x, phase x * (localMellinKernel x : ℂ)) - 1‖ ≤ _
  rw [← hone, ← integral_sub hfi hi]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ x, ((4 * Real.pi / (16 * Real.pi + 1)) * |ξ|) * localMellinKernel x := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => norm_nonneg _))
        (hiR.const_mul _)
      exact Filter.Eventually.of_forall hbound
    _ = _ := by rw [integral_const_mul, local_mellin_kernel_integral, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_kernel_fourier_lower {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    1 / 2 ≤ ‖𝓕 localMellinKernelSchwartz ξ‖ := by
  have hd := local_mellin_kernel_fourier_deviation ξ
  have hc : 0 ≤ 4 * Real.pi / (16 * Real.pi + 1) := by positivity
  have hcoef : 4 * Real.pi / (16 * Real.pi + 1) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * Real.pi + 1)).mpr
    linarith [Real.pi_pos]
  have hh := mul_le_mul_of_nonneg_left hξ hc
  have hn := norm_sub_norm_le (1 : ℂ) (𝓕 localMellinKernelSchwartz ξ)
  rw [norm_one, norm_sub_rev] at hn
  nlinarith
end Bounty
end
section
open Finset
open scoped NNReal
namespace Bounty
section
variable
  {K : ℝ → ℂ}
  (hK : ∀ t, 1 < |t| → K t = 0)
  {w v H : ℝ}
  (hw : 0 < w)
  (hv : 0 < v)
  (hH : 0 < H)
  (hHv : H ≤ v)
include K hK w v H hw hv hH hHv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_kernel_support_close
    (hnz : K (v * Real.log (w/v) / H) ≠ 0) : |w-v| ≤ 2*H := by
  have hb : |v * Real.log (w/v) / H| ≤ 1 :=
    le_of_not_gt (fun h => hnz (hK _ h))
  rw [abs_div, abs_mul, abs_of_pos hv, abs_of_pos hH] at hb
  have hmul : v * |Real.log (w/v)| ≤ H := (div_le_one hH).mp hb
  have hlog : |Real.log (w/v)| ≤ 1 := by nlinarith
  have he := Real.abs_exp_sub_one_le hlog
  rw [Real.exp_log (div_pos hw hv)] at he
  have heq : |w-v| = v * |w/v-1| := by
    calc
      _ = |v * (w/v-1)| := by congr 1; field_simp
      _ = _ := by rw [abs_mul, abs_of_pos hv]
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left he hv.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem additive_log_kernel_difference_support
    (hnz : K ((w-v)/H) - K (v*Real.log (w/v)/H) ≠ 0) : |w-v| ≤ 2*H := by
  by_cases ha : K ((w-v)/H) = 0
  · have hb : K (v*Real.log (w/v)/H) ≠ 0 := by intro h; simp [ha,h] at hnz
    exact logarithmic_kernel_support_close hK hw hv hH hHv hb
  · have hb : |(w-v)/H| ≤ 1 := le_of_not_gt (fun h => ha (hK _ h))
    rw [abs_div, abs_of_pos hH] at hb
    have hc : |w-v| ≤ H := (div_le_one hH).mp hb
    linarith
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_nat_interval_card (S : Finset ℕ) {v H : ℝ} (hH : 0 ≤ H) :
    ((S.filter (fun (n : ℕ) => |(n:ℝ)-v| ≤ 2*H)).card : ℝ) ≤ 4*H+1 := by
  have hc := nat_finset_card_le_real_span (S.filter (fun (n : ℕ) => |(n:ℝ)-v| ≤ 2*H))
    (a := v-2*H) (b := v+2*H) (by linarith) (fun n hn => by
      have hb := abs_le.mp (mem_filter.mp hn).2
      constructor <;> linarith)
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_complex_kernel_error_bound {ι : Type*} (S : Finset ι) (a b : ι → ℂ)
    {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ n ∈ S, ‖b n‖ ≤ C) :
    ‖∑ n ∈ S, a n*b n‖^2 ≤ (S.card : ℝ)*C^2*(∑ n ∈ S, ‖a n‖^2) := by
  have ht : ‖∑ n ∈ S, a n*b n‖ ≤ C * ∑ n ∈ S, ‖a n‖ := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb n hn) (norm_nonneg _)
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => ‖a n‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [mul_pow] at hs
  nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg C)]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_sum_eq_indicator {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ) (b : GroupMarkedLists P t → ℂ) :
    (∑ L : GroupMarkedListsAt P t n, b L.val) =
      ∑ L : GroupMarkedLists P t, if ∀ g s, ((L g s).val : ℤ) ∣ n then b L else 0 := by
  classical
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) b).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_group_marked_indicator_eq_average {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (n : ℤ)
    (b : GroupMarkedLists P t → ℂ) :
    ((∏ g, q ^ (physicalOmega P g n - t g) / V g ^ t g : ℝ) : ℂ) *
        (∑ L : GroupMarkedLists P t, if ∀ g s, ((L g s).val : ℤ) ∣ n then b L else 0) =
      (markedDivisorWeight univ P q V t n : ℂ) * groupMarkedAverage P t n b := by
  rw [← group_marked_sum_eq_indicator]
  exact weighted_group_marked_sum_eq_average P q V t n b
end Bounty
end
section
open MeasureTheory
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem oscillatory_cauchy_kernel_integrable (C : ℝ) :
    Integrable (fun x : ℝ => C / (1+(x/(2*Real.pi))^2)) := by
  have hi := integrable_inv_one_add_sq.comp_mul_left'
    (inv_ne_zero (ne_of_gt (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)))
  simpa only [div_eq_mul_inv, mul_comm] using hi.const_mul C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem oscillatory_cauchy_kernel_integral (C : ℝ) :
    (∫ x : ℝ, C / (1+(x/(2*Real.pi))^2)) = C * (2*Real.pi^2) := by
  simp_rw [div_eq_mul_inv C]
  rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1+x^2)⁻¹) (2*Real.pi)]
  rw [abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos), smul_eq_mul,
    integral_univ_inv_one_add_sq]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem oscillatory_gram_phase (a : ℝ → ℝ → ℂ) (h t r u : ℝ) :
    (Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) * a (h*t) u) *
      conj (Complex.exp (((-r*u:ℝ):ℂ)*Complex.I) * a (h*r) u) =
    Complex.exp (((-2*Real.pi*((t-r)/(2*Real.pi))*u:ℝ):ℂ)*Complex.I) *
      a (h*t) u * conj (a (h*r) u) := by
  have hpi : (2:ℝ)*Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  calc
    _ = (Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) *
        Complex.exp (((-r*u:ℝ):ℂ)*(-Complex.I))) * (a (h*t) u * conj (a (h*r) u)) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      have he : (((-t*u:ℝ):ℂ)*Complex.I) + (((-r*u:ℝ):ℂ)*(-Complex.I)) =
          (((-2*Real.pi*((t-r)/(2*Real.pi))*u:ℝ):ℂ)*Complex.I) := by
        have hr : -t*u - (-r*u) = -2*Real.pi*((t-r)/(2*Real.pi))*u := by field_simp; ring
        rw [← hr]
        push_cast
        ring
      rw [he]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem oscillatory_schur_energy_integrable
    {a : ℝ → ℝ → ℂ} {f : ℝ → ℂ} {M : ℝ}
    (ha : Continuous (Function.uncurry a)) (hM : 0 ≤ M)
    (hab : ∀ v u, ‖a v u‖ ≤ M)
    (has : ∀ v u, u ∉ Set.Icc (-3:ℝ) 3 → a v u = 0)
    (hf : Continuous f) (hfi : Integrable f) (h : ℝ) :
    Integrable (fun u : ℝ => ‖∫ t : ℝ, Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) *
      a (h*t) u * f t‖^2) := by
  classical
  let A : ℝ → ℝ → ℂ := fun u t => Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) * a (h*t) u
  have hAc : Continuous (Function.uncurry A) := by dsimp [A]; fun_prop
  have hAb (u t : ℝ) : ‖A u t‖ ≤ M := by
    dsimp [A]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hab (h*t) u
  have hi := bounded_amplitude_energy_integrable
    (volume.restrict (Set.Icc (-3:ℝ) 3)) hAc hf hfi hM hAb
  have he : (Set.Icc (-3:ℝ) 3).indicator (fun u : ℝ => ‖∫ t : ℝ, A u t * f t‖^2) =
      (fun u : ℝ => ‖∫ t : ℝ, A u t * f t‖^2) := by
    funext u
    by_cases hu : u ∈ Set.Icc (-3:ℝ) 3
    · exact Set.indicator_of_mem hu _
    · rw [Set.indicator_of_notMem hu]
      have hz : (fun t => A u t * f t) = fun _ => (0:ℂ) := by
        funext t
        dsimp [A]
        rw [has (h*t) u hu, mul_zero, zero_mul]
      rw [hz, integral_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hii := IntegrableOn.integrable_indicator hi measurableSet_Icc
  rw [he] at hii
  exact hii
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem oscillatory_schur_energy_bound
    {a : ℝ → ℝ → ℂ} {f : ℝ → ℂ} {M C : ℝ}
    (ha : Continuous (Function.uncurry a)) (hM : 0 ≤ M)
    (hab : ∀ v u, ‖a v u‖ ≤ M)
    (has : ∀ v u, u ∉ Set.Icc (-3:ℝ) 3 → a v u = 0)
    (hC : 0 ≤ C)
    (hFourier : ∀ v w ξ : ℝ,
      ‖∫ u : ℝ, Complex.exp (((-2*Real.pi*ξ*u:ℝ):ℂ)*Complex.I) *
        a v u * conj (a w u)‖ ≤ C/(1+ξ^2))
    (hf : Continuous f) (hfi : Integrable f)
    (hf2 : Integrable (fun t => ‖f t‖^2)) (h : ℝ) :
    (∫ u : ℝ, ‖∫ t : ℝ, Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) *
      a (h*t) u * f t‖^2) ≤ C*(2*Real.pi^2) * ∫ t : ℝ, ‖f t‖^2 := by
  let A : ℝ → ℝ → ℂ := fun u t => Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) * a (h*t) u
  let K : ℝ → ℝ := fun x => C/(1+(x/(2*Real.pi))^2)
  have hAc : Continuous (Function.uncurry A) := by dsimp [A]; fun_prop
  have hAb (u t : ℝ) : ‖A u t‖ ≤ M := by
    dsimp [A]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hab (h*t) u
  have hKc : Continuous K := by
    change Continuous (fun x : ℝ => C / (1 + (x / (2 * Real.pi)) ^ 2))
    have hd : Continuous (fun x : ℝ => (1 : ℝ) + (x / (2 * Real.pi)) ^ 2) := by fun_prop
    apply (continuous_const : Continuous (fun _ : ℝ => C)).div hd
    intro x
    exact ne_of_gt (by nlinarith [sq_nonneg (x / (2 * Real.pi))])
  have hK0 (x : ℝ) : 0 ≤ K x := div_nonneg hC (by positivity)
  have hKe (x : ℝ) : K (-x) = K x := by dsimp [K]; congr 2; ring
  have hGram (t r : ℝ) :
      ‖∫ u in Set.Icc (-3:ℝ) 3, A u t * conj (A u r)‖ ≤ K (t-r) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => ?_)]
    · have heq : (fun u => A u t * conj (A u r)) =
          (fun u => Complex.exp (((-2*Real.pi*((t-r)/(2*Real.pi))*u:ℝ):ℂ)*Complex.I) *
            a (h*t) u * conj (a (h*r) u)) := funext (oscillatory_gram_phase a h t r)
      rw [heq]
      exact hFourier (h*t) (h*r) ((t-r)/(2*Real.pi))
    · dsimp [A]
      rw [has (h*t) u hu, mul_zero, zero_mul]
  have hb := bounded_amplitude_energy_le_of_gram
    (volume.restrict (Set.Icc (-3:ℝ) 3)) hAc hf hfi hf2 hM hAb
    hKc (oscillatory_cauchy_kernel_integrable C) hK0 hKe hGram
  rw [oscillatory_cauchy_kernel_integral C] at hb
  have he : (∫ u in Set.Icc (-3:ℝ) 3, ‖∫ t : ℝ, A u t * f t‖^2) =
      ∫ u : ℝ, ‖∫ t : ℝ, A u t * f t‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have hz : (fun t => A u t * f t) = fun _ => (0:ℂ) := by
      funext t
      dsimp [A]
      rw [has (h*t) u hu, mul_zero, zero_mul]
    rw [hz, integral_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [he] at hb
  exact hb
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_forest_compatible_iff_event_stages {m L : ℕ} {α : Type*}
    (owner : Fin m → Fin (L + 1)) (code : BirthForestCode m)
    (hcode : ∀ i, owner i = 0 → code i = none) (values : Fin m → Option α) :
    birthForestCompatible (fun i => (values i).isSome = true) values code ↔
      ∀ u : Fin L, birthForestStageCondition owner u.succ values code := by
  rw [birth_forest_compatible_iff_stages owner]
  constructor
  · intro h u
    exact h u.succ
  · intro h u
    exact Fin.cases (birth_forest_initial_stage_trivial owner code hcode values) h u
end Bounty
end
section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_gram_row (s : Finset ℕ) (N n : ℕ) (a b : ℝ)
    (hab : a ≤ b) (hn : n ∈ s) (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ N) :
    (∑ m ∈ s, ‖∫ t in a..b,
      Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I) *
      conj (Complex.exp ((Real.log (m : ℝ) * t : ℝ) * Complex.I))‖) ≤
      (b - a) + 4 * (N : ℝ) * (1 + Real.log N) := by
  have hn0 : 0 < n := (hs n hn).1
  have hnN : n ≤ N := (hs n hn).2
  have hp (m : ℕ) (hm : m ∈ s) :
      ‖∫ t in a..b, Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I) *
        conj (Complex.exp ((Real.log (m : ℝ) * t : ℝ) * Complex.I))‖ ≤
      (if m = n then b - a else 0) +
        2 * (N : ℝ) * (if m = n then 0 else |(n : ℝ) - m|⁻¹) := by
    rcases lt_trichotomy m n with h | rfl | h
    · have hc : (m : ℝ) ≤ n := by exact_mod_cast h.le
      rw [if_neg h.ne, if_neg h.ne, zero_add, interval_gram_norm_symm]
      simpa only [Nat.cast_sub h.le, abs_of_nonneg (sub_nonneg.mpr hc)] using
        logarithmic_gram_off_diagonal (hs m hm).1 h hnN a b
    · simp only [exponential_phase_gram, sub_self, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, if_true, mul_zero, add_zero, intervalIntegral.integral_const,
        norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), le_refl]
    · have hc : (n : ℝ) ≤ m := by exact_mod_cast h.le
      rw [if_neg h.ne', if_neg h.ne', zero_add]
      simpa only [Nat.cast_sub h.le, abs_of_nonpos (sub_nonpos.mpr hc), neg_sub] using
        logarithmic_gram_off_diagonal hn0 h (hs m hm).2 a b
  calc
    _ ≤ ∑ m ∈ s, ((if m = n then b - a else 0) +
        2 * (N : ℝ) * (if m = n then 0 else |(n : ℝ) - m|⁻¹)) :=
      Finset.sum_le_sum hp
    _ = (b - a) + 2 * (N : ℝ) * ∑ m ∈ s, (if m = n then 0 else |(n : ℝ) - m|⁻¹) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [hn]
    _ ≤ (b - a) + 2 * (N : ℝ) * (2 * (1 + Real.log N)) := by
      gcongr
      exact sum_inverse_abs_distances_le s n N hnN (fun m hm => (hs m hm).2)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichlet_polynomial_mean_square (s : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) (a b : ℝ) (hab : a ≤ b) (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N) :
    (∫ t in a..b, ‖∑ n ∈ s, c n *
      Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)‖ ^ 2) ≤
      ((b - a) + 4 * (N : ℝ) * (1 + Real.log N)) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  apply interval_finite_gram_row_bound
  · intro n _
    fun_prop
  · intro n hn
    exact logarithmic_gram_row s N n a b hab hn hs
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
end
