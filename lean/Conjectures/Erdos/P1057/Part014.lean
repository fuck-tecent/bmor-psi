import Conjectures.Erdos.P1057.Part013

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_delta_expansion {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (f : (∀ i, X i) → ℂ) (x : ∀ i, X i) :
    f x = ∑ y : (∀ i, X i), f y * ∏ i, (if x i = y i then (1 : ℂ) else 0) := by
  have hdelta (y : ∀ i, X i) :
      (∏ i, (if x i = y i then (1 : ℂ) else 0)) = if x = y then 1 else 0 := by
    rw [Fintype.prod_ite_zero]
    simp only [prod_const_one]
    congr 1
    exact propext ⟨fun h => funext h, fun h i => congrFun h i⟩
  simp only [hdelta]
  simp
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  {X : I → Type*}
  (E : ∀ i, X i → Type*)
  [sharedInstance4 : ∀ i x, Fintype (E i x)]
  (weight : ∀ i x, E i x → ℝ)
  (target : ∀ i x, E i x → X i)
include I sharedInstance1 X E sharedInstance4 weight target
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_event_sum
    (phase : ∀ x : (∀ i, X i), (∀ i, E i (x i)) → ℂ)
    {K : Type*} (s : Finset K) (f : K → (∀ i, X i) → ℂ) (x : ∀ i, X i) :
    finiteProductEventAction E weight target phase (fun y => ∑ k ∈ s, f k y) x =
      ∑ k ∈ s, finiteProductEventAction E weight target phase (f k) x := by
  simp only [finiteProductEventAction, mul_sum]
  exact sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_event_const_mul
    (phase : ∀ x : (∀ i, X i), (∀ i, E i (x i)) → ℂ)
    (c : ℂ) (f : (∀ i, X i) → ℂ) (x : ∀ i, X i) :
    finiteProductEventAction E weight target phase (fun y => c * f y) x =
      c * finiteProductEventAction E weight target phase f x := by
  simp only [finiteProductEventAction, mul_sum]
  apply sum_congr rfl
  intro e _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_event_tensor
    (f : ∀ i, X i → ℂ) (x : ∀ i, X i) :
    finiteProductEventAction E weight target (fun _ _ => 1) (fun y => ∏ i, f i (y i)) x =
      ∏ i, finiteLocalEventAction E weight target i (f i) (x i) := by
  simp only [finiteProductEventAction, finiteLocalEventAction,
    mul_one, Complex.ofReal_prod, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (e : E i (x i)) =>
    (weight i (x i) e : ℂ) * f i (target i (x i) e))).symm
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_event_eq_coordinate_action {I : Type*} [Fintype I]
    [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]
    (E : ∀ i, X i → Type*) [∀ i x, Fintype (E i x)]
    (weight : ∀ i x, E i x → ℝ) (target : ∀ i x, E i x → X i)
    (f : (∀ i, X i) → ℂ) :
    finiteProductEventAction E weight target (fun _ _ => 1) f =
      finiteCoordinateFinsetAction (finiteLocalEventAction E weight target) univ f := by
  have hf : f = fun z => ∑ y : (∀ i, X i),
      f y * ∏ i, (if z i = y i then (1 : ℂ) else 0) :=
    funext (finite_product_delta_expansion f)
  rw [hf]
  funext x
  simp only [finite_product_event_sum, finite_product_event_const_mul,
    finite_local_event_finset_sum, finite_local_event_finset_const_mul]
  apply sum_congr rfl
  intro y _
  rw [finite_product_event_tensor E weight target
      (fun i a => if a = y i then (1 : ℂ) else 0) x,
    finite_local_event_univ_prod E weight target
      (fun i a => if a = y i then (1 : ℂ) else 0) x]
end
section
section
variable {E G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : E → G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ) (groups : Finset G)
end
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def geometricChordBound (N : ℕ) (z : ℂ) : ℝ :=
  if z = 1 then N else min (N : ℝ) (2 / ‖z - 1‖)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_geometric_interval_bound (z : ℂ) (hz : ‖z‖ = 1) (a N : ℕ) :
    ‖∑ n ∈ Finset.range N, z ^ (a + n)‖ ≤ geometricChordBound N z := by
  by_cases he : z = 1
  · subst z
    simp [geometricChordBound]
  · simpa only [geometricChordBound, if_neg he] using
      unit_geometric_interval_norm_le_min z hz he a N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_geometric_column_gram_bound (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (a N : ℕ) :
    ‖∑ n : Fin N, (starRingEnd ℂ) (z ^ (a + n.val)) * w ^ (a + n.val)‖ ≤
      geometricChordBound N ((starRingEnd ℂ) z * w) := by
  have hr : ‖(starRingEnd ℂ) z * w‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, hz, hw, one_mul]
  simp only [map_pow, ← mul_pow]
  rw [Fin.sum_univ_eq_sum_range (fun n => ((starRingEnd ℂ) z * w) ^ (a + n)) N]
  exact unit_geometric_interval_bound _ hr a N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_geometric_bilinear_norm_sq_le {Y : Type*} [Fintype Y]
    (z : Y → ℂ) (hz : ∀ y, ‖z y‖ = 1) (a N : ℕ)
    (c : Fin N → ℂ) (b : Y → ℂ) {B : ℝ}
    (hrow : ∀ y, (∑ w, geometricChordBound N ((starRingEnd ℂ) (z y) * z w)) ≤ B) :
    ‖∑ n : Fin N, ∑ y, c n * b y * (z y) ^ (a + n.val)‖ ^ 2 ≤
      B * (∑ n : Fin N, ‖c n‖ ^ 2) * ∑ y, ‖b y‖ ^ 2 := by
  apply finite_bilinear_gram_norm_sq_le
  intro y
  exact (Finset.sum_le_sum (fun w _ =>
    unit_geometric_column_gram_bound _ _ (hz y) (hz w) a N)).trans (hrow y)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_rational_norm_ge {a : ℤ} {r : ℕ} (hr : 0 < r)
    (hdiv : ¬(r : ℤ) ∣ a) :
    1 / (r : ℝ) ≤ ‖(((a : ℝ) / (r : ℝ) : ℝ) : UnitAddCircle)‖ := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let k : ℤ := round ((a : ℝ) / r)
  have hn : a - k * r ≠ 0 := by
    intro h
    apply hdiv
    refine ⟨k, ?_⟩
    linarith
  have hnR : (1 : ℝ) ≤ |((a - k * r : ℤ) : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |a - k * r| by
      have hp : (0 : ℤ) < |a - k * r| := abs_pos.mpr hn
      omega)
  rw [UnitAddCircle.norm_eq]
  change 1 / (r : ℝ) ≤ |(a : ℝ) / r - k|
  have he : ((a - k * r : ℤ) : ℝ) = ((a : ℝ) / r - k) * r := by
    push_cast
    field_simp
  rw [he, abs_mul, abs_of_pos hrR] at hnR
  exact (div_le_iff₀ hrR).mpr hnR
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_perturbation_lower (x e : ℝ) :
    ‖(x : UnitAddCircle)‖ - |e| ≤ ‖((x + e : ℝ) : UnitAddCircle)‖ := by
  have ht := norm_sub_le (x + e : UnitAddCircle) (e : UnitAddCircle)
  have he : ‖(e : UnitAddCircle)‖ ≤ |e| := by
    simpa only [Real.norm_eq_abs] using
      (QuotientAddGroup.norm_mk_le_norm (m := e) (S := AddSubgroup.zmultiples (1 : ℝ)))
  have heq : (x + e : UnitAddCircle) - (e : UnitAddCircle) = (x : UnitAddCircle) := by
    abel
  rw [heq] at ht
  rw [AddCircle.coe_add]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_perturbed_phase_separation {u h : ℤ} {r : ℕ}
    (hr : 0 < r) (hdiv : ¬(r : ℤ) ∣ u * h)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
    (hh : |(h : ℝ)| ≤ (r : ℝ) / 2) :
    1 / (2 * (r : ℝ)) ≤
      ‖((((u : ℝ) / r + β) * h : ℝ) : UnitAddCircle)‖ := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have he : |β * (h : ℝ)| ≤ 1 / (2 * (r : ℝ)) := by
    rw [abs_mul]
    calc
      _ ≤ (1 / (r : ℝ) ^ 2) * ((r : ℝ) / 2) :=
        mul_le_mul hβ hh (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hrat := circle_rational_norm_ge hr hdiv
  have hp := circle_perturbation_lower (((u * h : ℤ) : ℝ) / r) (β * h)
  have ha : ((u : ℝ) / r + β) * h = ((u * h : ℤ) : ℝ) / r + β * h := by
    push_cast
    ring
  rw [ha]
  have hc : 1 / (r : ℝ) - 1 / (2 * (r : ℝ)) = 1 / (2 * (r : ℝ)) := by
    field_simp
    ring
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coprime_rational_phase_separation {u h : ℤ} {r : ℕ}
    (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1) (hh0 : h ≠ 0)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
    (hh : |(h : ℝ)| ≤ (r : ℝ) / 2) :
    1 / (2 * (r : ℝ)) ≤
      ‖((((u : ℝ) / r + β) * h : ℝ) : UnitAddCircle)‖ := by
  apply rational_perturbed_phase_separation hr _ hβ hh
  intro hdiv
  have hd : (r : ℤ) ∣ h := Int.dvd_of_dvd_mul_right_of_gcd_one hdiv hcop
  have ha : (r : ℤ) ≤ |h| := Int.le_of_dvd (abs_pos.mpr hh0) ((dvd_abs _ _).mpr hd)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have haR : (r : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast ha
  linarith
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateCoefficientWindowMass (c L q : ℝ) (r jStar : ℕ) : ℝ :=
  ∑ u ∈ arithmeticProductWindow 1 (Real.exp L), candidateCoefficient c L q r jStar u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_ordinary_le_coefficient_mass {c q : ℝ} (hc : 0 < c)
    (hq : 0 ≤ q) (r : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ,
      candidateOrdinaryWindowMass c L q r jStar ≤ candidateCoefficientWindowMass c L q r jStar := by
  filter_upwards [eventually_candidate_Q_weight_free_support hc r] with L hfree
  intro jStar
  apply supported_free_window_convolution_le
    ((candidatePIndices c L).biUnion (candidatePBand (c * L)))
    (candidateSmallPSet c L (Real.exp ((c / 100) * L)))
    (candidatePWeight c L q) (candidateQWeight c L r jStar)
    (candidateCoefficient c L q r jStar) (Real.exp L)
  · intro p hp
    exact ((mem_candidateSmallPSet_iff c L _ p).mp hp).2
  · exact hfree jStar
  · exact fun u _ => candidate_coefficient_nonneg c L hq r jStar u
  · intro p hp n hn
    exact candidate_coefficient_mul_of_free c L q r jStar
      ((mem_candidateSmallPSet_iff c L _ p).mp hp).2 (hfree jStar n hn).1 (hfree jStar n hn).2
section
variable
  {c q : ℝ}
  {r : ℕ}
  (hc : 0 < c)
  (hr : 0 < r)
  (hq0 : 0 ≤ q)
  (hq1 : q < 1)
  (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1)
include c q r hc hr hq0 hq1 hcenter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_coefficient_window_mass_lower  :
    ∃ K : ℝ, 0 < K ∧ ∃ J : ℕ,
      ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
        K * (Real.exp L / L) * candidateOneMarkedHarmonicMass c L q *
          candidateQHarmonicMass c L r jStar ≤
        candidateCoefficientWindowMass c L q r jStar := by
  obtain ⟨K, hK, J, hmass⟩ := exists_candidate_ordinary_window_mass_lower hc hr hq0 hq1 hcenter
  refine ⟨K, hK, J, ?_⟩
  filter_upwards [hmass, eventually_candidate_ordinary_le_coefficient_mass hc hq0 r] with L hm hcMass
  intro jStar hj
  exact (hm jStar hj).trans (hcMass jStar)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_coefficient_mass_polynomial_lower  :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ᶠ L : ℝ in atTop,
        Real.exp L * L^(-C) ≤ candidateCoefficientWindowMass c L q r jStar := by
  obtain ⟨C, hC, J, hmass⟩ := exists_candidate_ordinary_mass_polynomial_lower hc hr hq0 hq1 hcenter
  refine ⟨C, hC, J, ?_⟩
  intro jStar hj
  filter_upwards [hmass jStar hj, eventually_candidate_ordinary_le_coefficient_mass hc hq0 r] with L hm hcMass
  exact hm.trans (hcMass jStar)
end
end
section
open Finset Classical
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_coupled_positive_eq_product
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ) :
    unrestrictedCoupledProductOperator n Δ D μ ρ V t B (fun _ _ => 1) f =
      unrestrictedProductOperator n Δ D μ ρ V t B (fun _ _ _ _ _ _ => 1) univ f := by
  let E := fun g => UnrestrictedBoundedEvent (n g) (Δ g) (D g) (t g) B
  let w := fun g => unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B
  let target := fun g => unrestrictedBoundedEventTarget (n g) (Δ g) (D g) (t g) B
  have hlocal : finiteLocalEventAction E w target =
      fun g => unrestrictedBoundedOperator (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B
        (fun _ _ _ _ _ => 1) := by
    funext g F s
    simpa only [finiteLocalEventAction, mul_one] using
      (unrestricted_bounded_operator_eq_event_sum (n g) (Δ g) (D g) (μ g) ρ (V g)
        (t g) B (fun _ _ _ _ _ => 1) F s).symm
  have h := finite_product_event_eq_coordinate_action E w target f
  rw [hlocal] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_coupled_product_energy_le
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, t g ≤ T)
    (phase : UnrestrictedProductPhase n Δ D t B)
    (hphase : ∀ s e, ‖phase s e‖ ≤ 1)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (unrestrictedCoupledProductOperator n Δ D μ ρ V t B phase f) ≤
    unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
      finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
  apply finiteWeightedEnergy_le_of_envelope_domination
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
    (productMemoryWeight_nonneg μ (fun g => unrestrictedResidueWeight (μ g))
      hμ (fun g z => hμ g z.1)) f _
    (unrestrictedProductOperator n Δ D μ ρ V t B (fun _ _ _ _ _ _ => 1) univ)
  · intro s
    rw [← unrestricted_coupled_positive_eq_product n Δ D μ ρ V t B]
    exact unrestricted_coupled_product_norm_le_positive n Δ D μ V hρ0.le
      (fun g => (hvmin.trans_le (hVlo g)).le) hμ t B phase hphase f s
  · simpa only [card_univ] using unrestricted_product_energy_le n Δ D μ ρ V t B
      hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht (fun _ _ _ _ _ _ => 1)
      (by intros; simp) univ (complexNormEnvelope f) (complexNormEnvelope_memory_symmetric f hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_coupled_cutoff_product_energy_le
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, t g ≤ T)
    (phase : UnrestrictedProductPhase n Δ D t B)
    (hphase : ∀ s e, ‖phase s e‖ ≤ 1)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (unrestrictedCoupledCutoffProductOperator n Δ D μ ρ V t B phase f) ≤
    unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
      finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
  calc
    _ ≤ finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (unrestrictedCoupledProductOperator n Δ D μ ρ V t B phase (productMemoryCutoff f)) :=
      productMemoryCutoff_energy_le μ (fun g => unrestrictedResidueWeight (μ g))
        hμ (fun g z => hμ g z.1) _
    _ ≤ unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
        finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
          (productMemoryCutoff f) :=
      unrestricted_coupled_product_energy_le n Δ D μ ρ V t B hρ0 hρ1 hv hvmin hVlo hVhi
        hμ hmass T ht phase hphase _ (productMemoryCutoff_symmetric f hf)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (productMemoryCutoff_energy_le μ (fun g => unrestrictedResidueWeight (μ g))
        hμ (fun g z => hμ g z.1) f)
      (pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _)
end
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def circleGeometricBound (N : ℕ) (x : ℝ) : ℝ :=
  if (x : UnitAddCircle) = 0 then N else
    min (N : ℝ) (1 / (2 * ‖(x : UnitAddCircle)‖))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem geometric_chord_le_circle_bound (N : ℕ) (x : ℝ) :
    geometricChordBound N (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) ≤
      circleGeometricBound N x := by
  by_cases hx : (x : UnitAddCircle) = 0
  · simp only [circleGeometricBound, if_pos hx, geometricChordBound]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  · have hd := norm_circle_phase_sub_one_pos x hx
    have hz : Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) ≠ 1 := by
      simpa only [norm_pos_iff, sub_ne_zero] using hd
    simp only [geometricChordBound, if_neg hz, circleGeometricBound, if_neg hx]
    apply min_le_min_left
    apply (div_le_div_iff₀ hd (mul_pos (by norm_num) (norm_pos_iff.mpr hx))).mpr
    have h := norm_circle_phase_sub_one_ge x
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_exponential_conj_mul (x y : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) *
      Complex.exp (Complex.I * (2 * Real.pi * y : ℝ)) =
      Complex.exp (Complex.I * (2 * Real.pi * (y - x) : ℝ)) := by
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_bilinear_norm_sq_le {Y : Type*} [Fintype Y]
    (θ : Y → ℝ) (a N : ℕ) (c : Fin N → ℂ) (b : Y → ℂ) {B : ℝ}
    (hrow : ∀ y, (∑ w, circleGeometricBound N (θ w - θ y)) ≤ B) :
    ‖∑ n : Fin N, ∑ y, c n * b y *
      (Complex.exp (Complex.I * (2 * Real.pi * θ y : ℝ))) ^ (a + n.val)‖ ^ 2 ≤
      B * (∑ n : Fin N, ‖c n‖ ^ 2) * ∑ y, ‖b y‖ ^ 2 := by
  apply unit_geometric_bilinear_norm_sq_le
    (fun y => Complex.exp (Complex.I * (2 * Real.pi * θ y : ℝ)))
    (fun y => by simpa only [mul_comm Complex.I] using
      Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ y)) a N c b
  intro y
  calc
    _ = ∑ w, geometricChordBound N
        (Complex.exp (Complex.I * (2 * Real.pi * (θ w - θ y) : ℝ))) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [circle_exponential_conj_mul]
    _ ≤ ∑ w, circleGeometricBound N (θ w - θ y) :=
      Finset.sum_le_sum (fun w _ => geometric_chord_le_circle_bound N _)
    _ ≤ B := hrow y
end
section
open Finset Classical
end
section
open Finset Classical
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalGroupPhaseActivity {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (L : PhysicalMarkLists P J ell) (g : G) (p : ↥(P g)) : Bool :=
  decide (p.val ∈ physicalGroupMarks L g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalGroupPhaseDelta {G : Type*} {P : G → Finset ℕ}
    (n m : ℤ) (g : G) (p : ↥(P g)) : ZMod p.val :=
  ((n - m : ℤ) : ZMod p.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_activity_iff {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (L : PhysicalMarkLists P J ell) (g : G) (p : ↥(P g)) :
    physicalGroupPhaseActivity L g p = true ↔ p.val ∈ physicalGroupMarks L g := by
  simp [physicalGroupPhaseActivity]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_activity_support_mem {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (L : PhysicalMarkLists P J ell) (g : G) (p : ↥(P g)) :
    p ∈ ghostPhaseActivitySupport (physicalGroupPhaseActivity L g) ↔
      p.val ∈ physicalGroupMarks L g := by
  simp [ghostPhaseActivitySupport, physicalGroupPhaseActivity]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_activity_support_eq_image {G : Type*}
    {P : G → Finset ℕ} {J ell : ℕ} (L : PhysicalMarkLists P J ell) (g : G) :
    ghostPhaseActivitySupport (physicalGroupPhaseActivity L g) = univ.image (L g) := by
  ext p
  rw [physical_group_phase_activity_support_mem, mem_physical_group_marks]
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, Subtype.ext hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, congrArg Subtype.val hs⟩
section
variable
  {G : Type*}
  {P : G → Finset ℕ}
include G P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_delta_eq_neg_step
    (n m : ℤ) (g : G) (p : ↥(P g)) :
    physicalGroupPhaseDelta n m g p = -((m - n : ℤ) : ZMod p.val) := by
  simp [physicalGroupPhaseDelta]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_delta_eq_hit_difference  (n m : ℤ) (g : G) (p : ↥(P g)) :
    physicalGroupPhaseDelta n m g p = -(m : ZMod p.val) - (-(n : ZMod p.val)) := by
  simp [physicalGroupPhaseDelta, sub_eq_add_neg, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_delta_zero_of_dvd
    (n m : ℤ) (g : G) (p : ↥(P g)) (hd : (p.val : ℤ) ∣ m - n) :
    physicalGroupPhaseDelta n m g p = 0 := by
  rw [physical_group_phase_delta_eq_neg_step,
    (ZMod.intCast_zmod_eq_zero_iff_dvd (m - n) p.val).mpr hd, neg_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_shared_delta_zero_of_common_marks  {J ell : ℕ} (L R : PhysicalMarkLists P J ell)
    (n m : ℤ) (g : G)
    (hcommon : ∀ s t, (L g s).val = (R g t).val →
      ((L g s).val : ℤ) ∣ m - n)
    (p : ↥(P g))
    (hp : physicalGroupPhaseActivity R g p = true ∧
      physicalGroupPhaseActivity L g p = true) :
    physicalGroupPhaseDelta n m g p = 0 := by
  obtain ⟨s, hs⟩ := (mem_physical_group_marks L g p.val).mp
    ((physical_group_phase_activity_iff L g p).mp hp.2)
  obtain ⟨t, ht⟩ := (mem_physical_group_marks R g p.val).mp
    ((physical_group_phase_activity_iff R g p).mp hp.1)
  apply physical_group_phase_delta_zero_of_dvd
  simpa only [hs] using hcommon s t (hs.trans ht.symm)
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthReindexStep {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, AddGroup (R p)] {a b a' b' : P → Bool}
    (ha : a = a') (hb : b = b') (step : GlobalBirthRawStep (R := R) a b) :
    GlobalBirthRawStep (R := R) a' b' := by
  subst a'
  subst b'
  exact step
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_reindex_step_row {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, AddGroup (R p)] [∀ p, DecidableEq (R p)]
    {a b a' b' : P → Bool} (ha : a = a') (hb : b = b')
    (step : GlobalBirthRawStep (R := R) a b)
    (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ)
    (H : Finset P) (q : FiniteOrderedTuple (Σ p, R p)) :
    globalBirthRawStepRow (globalBirthReindexStep ha hb step) G H q =
      globalBirthRawStepRow step G H q := by
  subst a'
  subst b'
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_reindex_step_kernel {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, AddGroup (R p)] [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
    {a b a' b' : P → Bool} (ha : a = a') (hb : b = b')
    (step : GlobalBirthRawStep (R := R) a b) (z w : (p : P) → GhostPhaseState (R p)) :
    globalBirthRawStepKernel (globalBirthReindexStep ha hb step) z w =
      globalBirthRawStepKernel step z w := by
  subst a'
  subst b'
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthAlternatingStep {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, AddGroup (R p)]
    (a : ℕ → P → Bool)
    (visit : ∀ i, GlobalBirthRawStep (R := R) (a i) (a i))
    (edge : ∀ i, GlobalBirthRawStep (R := R) (a i) (a (i + 1)))
    (i : ℕ) : GlobalBirthRawStep (R := R) (a (i / 2)) (a ((i + 1) / 2)) := by
  by_cases hi : i % 2 = 0
  · have he : (i + 1) / 2 = i / 2 := by omega
    exact globalBirthReindexStep rfl (congrArg a he.symm) (visit (i / 2))
  · have he : (i + 1) / 2 = i / 2 + 1 := by omega
    exact globalBirthReindexStep rfl (congrArg a he.symm) (edge (i / 2))
section
variable
  {P : Type*}
  [sharedInstance1 : Fintype P]
  [sharedInstance2 : DecidableEq P]
  {R : P → Type*}
  [sharedInstance4 : ∀ p, AddGroup (R p)]
  [sharedInstance5 : ∀ p, DecidableEq (R p)]
  (a : ℕ → P → Bool)
  (visit : ∀ i, GlobalBirthRawStep (R := R) (a i) (a i))
  (edge : ∀ i, GlobalBirthRawStep (R := R) (a i) (a (i + 1)))
  (i : ℕ)
  (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ)
  (H : Finset P)
  (q : FiniteOrderedTuple (Σ p, R p))
include P sharedInstance1 sharedInstance2 R sharedInstance4 sharedInstance5 a visit edge i G H q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_alternating_step_row_even  :
    globalBirthRawStepRow (globalBirthAlternatingStep a visit edge (2 * i)) G H q =
      globalBirthRawStepRow (visit i) G H q := by
  simp [globalBirthAlternatingStep, global_birth_reindex_step_row]
  exact congrArg (fun j => globalBirthRawStepRow (visit j) G H q) (show 2 * i / 2 = i by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_alternating_step_row_odd  :
    globalBirthRawStepRow (globalBirthAlternatingStep a visit edge (2 * i + 1)) G H q =
      globalBirthRawStepRow (edge i) G H q := by
  simp [globalBirthAlternatingStep, global_birth_reindex_step_row]
  exact congrArg (fun j => globalBirthRawStepRow (edge j) G H q) (show (2 * i + 1) / 2 = i by omega)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_alternating_step_kernel_even {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, AddGroup (R p)] [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
    (a : ℕ → P → Bool)
    (visit : ∀ i, GlobalBirthRawStep (R := R) (a i) (a i))
    (edge : ∀ i, GlobalBirthRawStep (R := R) (a i) (a (i + 1))) (i : ℕ)
    (z w : (p : P) → GhostPhaseState (R p)) :
    globalBirthRawStepKernel (globalBirthAlternatingStep a visit edge (2 * i)) z w =
      globalBirthRawStepKernel (visit i) z w := by
  simp [globalBirthAlternatingStep, global_birth_reindex_step_kernel]
  exact congrArg (fun j => globalBirthRawStepKernel (visit j) z w) (show 2 * i / 2 = i by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_alternating_step_kernel_odd {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, AddGroup (R p)] [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
    (a : ℕ → P → Bool)
    (visit : ∀ i, GlobalBirthRawStep (R := R) (a i) (a i))
    (edge : ∀ i, GlobalBirthRawStep (R := R) (a i) (a (i + 1))) (i : ℕ)
    (z w : (p : P) → GhostPhaseState (R p)) :
    globalBirthRawStepKernel (globalBirthAlternatingStep a visit edge (2 * i + 1)) z w =
      globalBirthRawStepKernel (edge i) z w := by
  simp [globalBirthAlternatingStep, global_birth_reindex_step_kernel]
  exact congrArg (fun j => globalBirthRawStepKernel (edge j) z w) (show (2 * i + 1) / 2 = i by omega)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMemoryLabeledScalar {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell) : ℂ := by
  classical
  exact (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
    (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
    if physicalListAdmissible (C a.2.2.1.val) a.2.2.2
      (physicalPermuteLabels a.1 L) (physicalPermuteLabels a.2.1 R) then
      (physicalAuxMass V (C a.2.2.1.val) a.2.2.2 : ℂ) *
        K a.2.2.1.val (physicalPermuteLabels a.1 L) (physicalPermuteLabels a.2.1 R) a.2.2.2 *
        physicalPhase (ζ a.2.2.1.val) (physicalD (C a.2.2.1.val) (physicalPermuteLabels a.1 L) a.2.2.2)
    else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_labeled_scalar_factor {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell) :
    physicalBareLabeledScalar V patterns C ζ K a L R =
      (physicalCompletionMass V (C a.2.2.1.val) ell : ℂ) *
        physicalMemoryLabeledScalar V patterns C ζ K a L R := by
  classical
  unfold physicalBareLabeledScalar physicalBarePatternScalar physicalMemoryLabeledScalar
  split_ifs <;> push_cast <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMemoryWalkScalar {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) : ℂ :=
  ∏ j ∈ range edges, physicalMemoryLabeledScalar V patterns C (ζ (edges - 1 - j))
    (K (edges - 1 - j)) (a j) (L j) (L (j + 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_walk_scalar_factor {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) :
    physicalBareWalkScalar V patterns C ζ K a L edges =
      ((∏ j ∈ range edges, physicalCompletionMass V (C (a j).2.2.1.val) ell : ℝ) : ℂ) *
        physicalMemoryWalkScalar V patterns C ζ K a L edges := by
  simp only [physicalBareWalkScalar, physical_memory_labeled_scalar_factor,
    prod_mul_distrib, Complex.ofReal_prod, physicalMemoryWalkScalar]
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigPermutationEquiv {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (σ : PhysicalPermutations G J ell) : RepeatedBigLists P J ell ≃ RepeatedBigLists P J ell where
  toFun L g s := L g (σ g s)
  invFun L g s := L g ((σ g).symm s)
  left_inv L := by funext g s; exact congrArg (L g) ((σ g).apply_symm_apply s)
  right_inv L := by funext g s; exact congrArg (L g) ((σ g).symm_apply_apply s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_permutation_mul {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (σ τ : PhysicalPermutations G J ell) (L : RepeatedBigLists P J ell) :
    repeatedBigPermutationEquiv σ (repeatedBigPermutationEquiv τ L) =
      repeatedBigPermutationEquiv (τ * σ) L := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigSymmetricSubspace {G : Type*} {P : G → Finset ℕ} {J ell : ℕ} :
    Submodule ℂ (RepeatedBigLists P J ell → ℂ) :=
  { carrier := {f | ∀ σ : PhysicalPermutations G J ell, ∀ L, f (repeatedBigPermutationEquiv σ L) = f L}
    zero_mem' := fun _ _ => rfl, add_mem' := by
      intro f g hf hg σ L
      exact congrArg₂ (· + ·) (hf σ L) (hg σ L)
    smul_mem' := by intro a f hf σ L; exact congrArg (a * ·) (hf σ L) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigSymmetrize {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (f : RepeatedBigLists P J ell → ℂ)
    (L : RepeatedBigLists P J ell) : ℂ :=
  (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
    ∑ σ : PhysicalPermutations G J ell, f (repeatedBigPermutationEquiv σ L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigSymmetrizeLinear {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} :
    (RepeatedBigLists P J ell → ℂ) →ₗ[ℂ] (RepeatedBigLists P J ell → ℂ) where
  toFun := repeatedBigSymmetrize
  map_add' f g := by ext L; simp [repeatedBigSymmetrize, sum_add_distrib, mul_add]
  map_smul' a f := by
    ext L
    simp only [repeatedBigSymmetrize, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_sum]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_symmetrize_invariant {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (f : RepeatedBigLists P J ell → ℂ)
    (τ : PhysicalPermutations G J ell) (L : RepeatedBigLists P J ell) :
    repeatedBigSymmetrize f (repeatedBigPermutationEquiv τ L) = repeatedBigSymmetrize f L := by
  unfold repeatedBigSymmetrize
  simp only [repeated_big_permutation_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (repeatedBigPermutationEquiv σ L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_symmetrize_mem {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (f : RepeatedBigLists P J ell → ℂ) :
    repeatedBigSymmetrizeLinear f ∈ repeatedBigSymmetricSubspace :=
  repeated_big_symmetrize_invariant f
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
include G sharedInstance1 sharedInstance2 P J ell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_symmetrize_norm_sq_le  (f : RepeatedBigLists P J ell → ℂ)
    (L : RepeatedBigLists P J ell) :
    ‖repeatedBigSymmetrize f L‖ ^ 2 ≤
      (Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹ *
        ∑ σ : PhysicalPermutations G J ell, ‖f (repeatedBigPermutationEquiv σ L)‖ ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card (PhysicalPermutations G J ell) := by
    exact_mod_cast Fintype.card_pos
  have hsum := complex_row_weighted_cauchy (univ : Finset (PhysicalPermutations G J ell))
    (fun _ => 1) (fun σ => f (repeatedBigPermutationEquiv σ L)) (fun _ => 1)
    (by intros; norm_num)
  have hsum' : ‖∑ σ : PhysicalPermutations G J ell, f (repeatedBigPermutationEquiv σ L)‖ ^ 2 ≤
      (Fintype.card (PhysicalPermutations G J ell) : ℝ) *
        ∑ σ : PhysicalPermutations G J ell, ‖f (repeatedBigPermutationEquiv σ L)‖ ^ 2 := by
    simpa using hsum
  unfold repeatedBigSymmetrize
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  calc
    _ ≤ ((Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹) ^ 2 *
        ((Fintype.card (PhysicalPermutations G J ell) : ℝ) *
          ∑ σ : PhysicalPermutations G J ell, ‖f (repeatedBigPermutationEquiv σ L)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum' (sq_nonneg _)
    _ = _ := by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_permutation_energy_eq  (w : RepeatedBigLists P J ell → ℝ)
    (f : RepeatedBigLists P J ell → ℂ)
    (hw : ∀ (σ : PhysicalPermutations G J ell) L, w (repeatedBigPermutationEquiv σ L) = w L)
    (σ : PhysicalPermutations G J ell) :
    (∑ L, w L * ‖f (repeatedBigPermutationEquiv σ L)‖ ^ 2) =
      ∑ L, w L * ‖f L‖ ^ 2 := by
  have h := (repeatedBigPermutationEquiv (P := P) σ).sum_comp (fun L => w L * ‖f L‖ ^ 2)
  simpa only [hw] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_symmetrize_energy_le  (w : RepeatedBigLists P J ell → ℝ)
    (hw0 : ∀ L, 0 ≤ w L)
    (hw : ∀ (σ : PhysicalPermutations G J ell) L, w (repeatedBigPermutationEquiv σ L) = w L)
    (f : RepeatedBigLists P J ell → ℂ) :
    (∑ L, w L * ‖repeatedBigSymmetrizeLinear f L‖ ^ 2) ≤ ∑ L, w L * ‖f L‖ ^ 2 := by
  have hc : (Fintype.card (PhysicalPermutations G J ell) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ ∑ L, w L * ((Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹ *
        ∑ σ : PhysicalPermutations G J ell, ‖f (repeatedBigPermutationEquiv σ L)‖ ^ 2) :=
      sum_le_sum fun L _ => mul_le_mul_of_nonneg_left (repeated_big_symmetrize_norm_sq_le f L) (hw0 L)
    _ = (Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹ *
        ∑ σ : PhysicalPermutations G J ell, ∑ L, w L * ‖f (repeatedBigPermutationEquiv σ L)‖ ^ 2 := by
      rw [sum_comm]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro L _
      apply sum_congr rfl
      intro σ _
      ring
    _ = (Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹ *
        ∑ _σ : PhysicalPermutations G J ell, ∑ L, w L * ‖f L‖ ^ 2 := by
      simp_rw [repeated_big_permutation_energy_eq w f hw]
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_symmetrize_norm_le  (w : RepeatedBigLists P J ell → ℝ)
    (hw0 : ∀ L, 0 ≤ w L)
    (hw : ∀ (σ : PhysicalPermutations G J ell) L, w (repeatedBigPermutationEquiv σ L) = w L)
    (f : RepeatedBigLists P J ell → ℂ) :
    cleanActiveNorm w (repeatedBigSymmetrizeLinear f) ≤ cleanActiveNorm w f :=
  Real.sqrt_le_sqrt (repeated_big_symmetrize_energy_le w hw0 hw f)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_active_mass_permutation {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (σ : PhysicalPermutations G J ell) (L : RepeatedBigLists P J ell) :
    repeatedBigActiveMass V b (repeatedBigPermutationEquiv σ L) = repeatedBigActiveMass V b L := by
  unfold repeatedBigActiveMass
  apply prod_congr rfl
  intro g _
  exact Equiv.prod_comp (σ g) (fun s => tiltedPhysicalBirthLaw V g (b g) (L g s))
end
section
open Finset
open scoped ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanActiveMap {X R : Type*}
    (P : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (f : X → R → ℂ) (x : X) (r : R) : ℂ :=
  P (fun y => f y r) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanProjectedTranslatedSum {A X R : Type*} [Fintype A] [Fintype X]
    [AddCommGroup R] (P : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (K : A → X → X → ℂ) (δ : A → X → X → R) (f : X → R → ℂ) : X → R → ℂ :=
  cleanActiveMap P (cleanTranslatedSumOperator K δ (cleanActiveMap P f))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_map_synthesis {X R : Type*} [AddCommGroup R] [Fintype R]
    (P : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (c : AddChar R ℂ → X → ℂ) (x : X) (r : R) :
    cleanActiveMap P (fun y => cleanFourierSynthesis (fun χ => c χ y)) x r =
      cleanFourierSynthesis (fun χ => P (c χ) x) r := by
  have hf : (fun y => cleanFourierSynthesis (fun χ => c χ y) r) =
      ∑ χ, χ r • c χ := by
    funext y
    simp only [cleanFourierSynthesis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  unfold cleanActiveMap
  rw [hf, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cleanFourierSynthesis, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_projected_translated_synthesis {A X R : Type*}
    [Fintype A] [Fintype X] [AddCommGroup R] [Fintype R]
    (P : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (K : A → X → X → ℂ) (δ : A → X → X → R)
    (c : AddChar R ℂ → X → ℂ) (x : X) (r : R) :
    cleanProjectedTranslatedSum P K δ (fun y => cleanFourierSynthesis (fun χ => c χ y)) x r =
      cleanFourierSynthesis (fun χ => P (cleanFourierSumBlock K δ χ (P (c χ))) x) r := by
  have hin : cleanActiveMap P (fun y => cleanFourierSynthesis (fun χ => c χ y)) =
      fun y => cleanFourierSynthesis (fun χ => P (c χ) y) := by
    funext y s
    exact clean_active_map_synthesis P c y s
  have hmid : cleanTranslatedSumOperator K δ
      (fun y => cleanFourierSynthesis (fun χ => P (c χ) y)) =
      fun y => cleanFourierSynthesis (fun χ => cleanFourierSumBlock K δ χ (P (c χ)) y) := by
    funext y s
    exact clean_fourier_sum_translated_synthesis K δ _ y s
  unfold cleanProjectedTranslatedSum
  rw [hin, hmid]
  exact clean_active_map_synthesis P _ x r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_projected_translated_energy_le {A X R : Type*}
    [Fintype A] [Fintype X] [AddCommGroup R] [Fintype R]
    (P : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (w : X → ℝ)
    (K : A → X → X → ℂ) (δ : A → X → X → R) (C : ℝ)
    (hblock : ∀ (χ : AddChar R ℂ) (v : X → ℂ),
      (∑ x, w x * ‖P (cleanFourierSumBlock K δ χ (P v)) x‖ ^ 2) ≤
        C ^ 2 * ∑ x, w x * ‖v x‖ ^ 2)
    (f : X → R → ℂ) :
    (∑ x, w x * ∑ r, ‖cleanProjectedTranslatedSum P K δ f x r‖ ^ 2) ≤
      C ^ 2 * ∑ x, w x * ∑ r, ‖f x r‖ ^ 2 := by
  let c (χ : AddChar R ℂ) (x : X) := cleanFourierCoefficients (f x) χ
  have hf : f = fun x => cleanFourierSynthesis (fun χ => c χ x) := by
    funext x r
    exact (clean_fourier_synthesis_coefficients (f x) r).symm
  rw [hf]
  simp_rw [clean_projected_translated_synthesis]
  rw [clean_fourier_weighted_energy, clean_fourier_weighted_energy]
  calc
    _ ≤ (Fintype.card R : ℝ) * ∑ χ, C ^ 2 * ∑ x, w x * ‖c χ x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun χ _ => hblock χ (c χ))) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_sum]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_projected_translated_norm_le {A X R : Type*}
    [Fintype A] [Fintype X] [AddCommGroup R] [Fintype R]
    (P : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (U : Submodule ℂ (X → ℂ)) (hPU : ∀ v, P v ∈ U)
    (hP : ∀ v, cleanActiveNorm w (P v) ≤ cleanActiveNorm w v)
    (K : A → X → X → ℂ) (δ : A → X → X → R) (C : ℝ) (hC : 0 ≤ C)
    (hblock : ∀ (χ : AddChar R ℂ) (v : X → ℂ), v ∈ U →
      cleanActiveNorm w (P (cleanFourierSumBlock K δ χ v)) ≤ C * cleanActiveNorm w v)
    (f : X → R → ℂ) :
    cleanWeightedNorm w (cleanProjectedTranslatedSum P K δ f) ≤ C * cleanWeightedNorm w f := by
  have he : ∀ (χ : AddChar R ℂ) (v : X → ℂ),
      (∑ x, w x * ‖P (cleanFourierSumBlock K δ χ (P v)) x‖ ^ 2) ≤
        C ^ 2 * ∑ x, w x * ‖v x‖ ^ 2 := by
    intro χ v
    have hn := (hblock χ (P v) (hPU v)).trans (mul_le_mul_of_nonneg_left (hP v) hC)
    calc
      _ = cleanActiveNorm w (P (cleanFourierSumBlock K δ χ (P v))) ^ 2 :=
        (clean_active_norm_sq w hw _).symm
      _ ≤ (C * cleanActiveNorm w v) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
      _ = _ := by rw [mul_pow, clean_active_norm_sq w hw]
  have h := Real.sqrt_le_sqrt (clean_projected_translated_energy_le P w K δ C he f)
  simpa only [cleanWeightedNorm, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] using h
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def signedDistanceBin (R x : ℝ) : Bool × ℕ :=
  (decide (0 ≤ x), ⌊R * |x|⌋₊)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signed_distance_bin_abs_sub_lt {R x y : ℝ} (hR : 0 < R)
    (he : signedDistanceBin R x = signedDistanceBin R y) : |x - y| < 1 / R := by
  have he0 : decide (0 ≤ x) = decide (0 ≤ y) := congrArg Prod.fst he
  have he1 : ⌊R * |x|⌋₊ = ⌊R * |y|⌋₊ := congrArg Prod.snd he
  have hxL := Nat.floor_le (show 0 ≤ R * |x| by positivity)
  have hyL := Nat.floor_le (show 0 ≤ R * |y| by positivity)
  have hxU := Nat.lt_floor_add_one (R * |x|)
  have hyU := Nat.lt_floor_add_one (R * |y|)
  rw [← he1] at hyL hyU
  have hdiff : |R * (|x|) - R * (|y|)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have habs : |R * (|x|) - R * (|y|)| = R * |x - y| := by
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := by simpa [hx] using he0
      rw [abs_of_nonneg hx, abs_of_nonneg hy, ← mul_sub, abs_mul, abs_of_pos hR]
    · have hy : ¬ 0 ≤ y := by simpa [hx] using he0
      rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy)]
      rw [← mul_sub, abs_mul, abs_of_pos hR]
      congr 1
      rw [neg_sub_neg, abs_sub_comm]
  rw [habs] at hdiff
  exact (lt_div_iff₀ hR).mpr (by nlinarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signed_distance_bin_injOn {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / R ≤ |t i - t j|) :
    Set.InjOn (fun i => signedDistanceBin R (t i)) S := by
  intro i hi j hj he
  by_contra hne
  exact (not_lt_of_ge (hsep i hi j hj hne)) (signed_distance_bin_abs_sub_lt hR he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_norm_sub_le_centered_difference (x y : ℝ) :
    ‖((x - y : ℝ) : UnitAddCircle)‖ ≤
      |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by
  rw [UnitAddCircle.norm_eq]
  have h := round_le (x - y) (round x - round y)
  rw [Int.cast_sub] at h
  have he : (x - y) - ((round x : ℝ) - (round y : ℝ)) =
      (x - (round x : ℝ)) - (y - (round y : ℝ)) := by ring
  rwa [he] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_circle_distance_bin_injOn {ι : Type*} (S : Finset ι) (θ : ι → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      1 / R ≤ ‖((θ i - θ j : ℝ) : UnitAddCircle)‖) :
    Set.InjOn (fun i => signedDistanceBin R (θ i - (round (θ i) : ℝ))) S :=
  signed_distance_bin_injOn S (fun i => θ i - (round (θ i) : ℝ)) hR
    (fun i hi j hj hne => (hsep i hi j hj hne).trans
      (circle_norm_sub_le_centered_difference (θ i) (θ j)))
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem same_positive_ediv_abs_sub_lt {x y H : ℤ} (hH : 0 < H)
    (he : x / H = y / H) : |x - y| < H := by
  have hx := (Int.ediv_eq_iff_of_pos hH).mp (rfl : x / H = x / H)
  have hy := (Int.ediv_eq_iff_of_pos hH).mp he.symm
  rw [abs_lt]
  constructor <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_integer_block_image_card_le {ι : Type*} (S : Finset ι)
    (t : ι → ℤ) (A : ℤ) (V : ℕ) {H : ℕ} (hH : 0 < H)
    (ht : ∀ i ∈ S, A ≤ t i ∧ t i ≤ A + (V : ℤ)) :
    (S.image (fun i => (t i - A) / (H : ℤ))).card ≤ V / H + 1 := by
  classical
  have hHZ : (0 : ℤ) < H := by exact_mod_cast hH
  have hsub : S.image (fun i => (t i - A) / (H : ℤ)) ⊆
      Finset.Icc (0 : ℤ) ((V / H : ℕ) : ℤ) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hl, hu⟩ := ht i hi
    apply Finset.mem_Icc.mpr
    constructor
    · exact Int.ediv_nonneg (by omega) hHZ.le
    · have hh := Int.ediv_le_ediv hHZ (show t i - A ≤ (V : ℤ) by omega)
      simpa only [Int.natCast_ediv] using hh
  calc
    _ ≤ (Finset.Icc (0 : ℤ) ((V / H : ℕ) : ℤ)).card := Finset.card_le_card hsub
    _ = V / H + 1 := by
      generalize V / H = k
      rw [Int.card_Icc]
      omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_integer_block_pos {r : ℕ} (hr : 2 ≤ r) : 0 < r / 2 := by omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_integer_block_comparison {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) ≤ 3 * (r / 2 : ℕ) ∧ (r / 2 : ℕ) ≤ (r : ℝ) / 2 := by
  have hlow : r ≤ 3 * (r / 2) := by omega
  have hhigh : 2 * (r / 2) ≤ r := by omega
  constructor
  · exact_mod_cast hlow
  · have hh : (2 : ℝ) * (r / 2 : ℕ) ≤ r := by exact_mod_cast hhigh
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_integer_block_count_le {r : ℕ} (hr : 2 ≤ r) (V : ℕ) :
    ((V / (r / 2) + 1 : ℕ) : ℝ) ≤ 1 + 3 * (V : ℝ) / r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hh := (half_integer_block_comparison hr).1
  have hmul : (V / (r / 2) : ℕ) * (r / 2 : ℕ) ≤ (V : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self V (r / 2)
  have hquot : (0 : ℝ) ≤ (V / (r / 2) : ℕ) := by positivity
  push_cast
  have hgoal : (V / (r / 2) : ℕ) ≤ 3 * (V : ℝ) / r := by
    apply (le_div_iff₀ hr0).mpr
    nlinarith
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_interval_injOn_card_le {ι : Type*} (S : Finset ι)
    (t : ι → ℤ) (hinj : Set.InjOn t S) (A : ℤ) (V : ℕ)
    (ht : ∀ i ∈ S, A ≤ t i ∧ t i ≤ A + (V : ℤ)) :
    S.card ≤ V + 1 := by
  classical
  have hs : S.image t ⊆ Finset.Icc A (A + (V : ℤ)) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_Icc.mpr (ht i hi)
  calc
    S.card = (S.image t).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc A (A + (V : ℤ))).card := Finset.card_le_card hs
    _ = V + 1 := by
      rw [Int.card_Icc]
      have he : A + (V : ℤ) + 1 - A = ((V + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [he, Int.toNat_natCast]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_prime_slot_weight_le_one {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (r : ℕ)
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdisj : Pairwise (fun g h => Disjoint (P g) (P h))) (n : ℕ) :
    orderedSlotWeight (fun s : G × Fin r => P s.1)
      ((r.factorial : ℝ)^(Fintype.card G)) n ≤ 1 := by
  classical
  let x : (∀ s : G × Fin r, P s.1) → ∀ _g : G, Fin r → ℕ :=
    fun a g i => (a (g, i)).val
  have hxinj : Function.Injective x := by
    intro a b h
    funext s
    rcases s with ⟨g, i⟩
    exact Subtype.ext (congrFun (congrFun h g) i)
  have hx : ∀ a g i, x a g i ∈ P g := fun a g i => (a (g, i)).property
  have heq (a : ∀ s : G × Fin r, P s.1) :
      orderedSlotProduct (fun s : G × Fin r => P s.1) a = ∏ g, ∏ i, x a g i :=
    Fintype.prod_prod_type (fun s : G × Fin r => (a s).val)
  have hcard := card_prime_group_product_fiber P (fun _ => r) hprime hdisj x hxinj hx n
  have hcard' : Nat.card {a : ∀ s : G × Fin r, P s.1 //
      orderedSlotProduct (fun s : G × Fin r => P s.1) a = n} ≤ r.factorial^(Fintype.card G) := by
    simpa only [heq, prod_const, card_univ] using hcard
  rw [ordered_slot_weight_eq_count]
  apply (div_le_one (by positivity : 0 < (r.factorial : ℝ)^(Fintype.card G))).mpr
  exact_mod_cast hcard'
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem roughBand_divisor_filter_subset {A B W : ℝ} {n : ℕ} (hn : n ≠ 0) :
    (roughBand A B W).filter (fun d => d ∣ n) ⊆ roughDivisors W n := by
  intro d hd
  obtain ⟨hdR, hdvd⟩ := mem_filter.mp hd
  apply mem_filter.mpr
  exact ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩, fun p hp => ((mem_filter.mp hdR).2 p hp).le⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem roughBand_divisor_filter_card_le {A B W : ℝ} {n : ℕ} (hn : n ≠ 0) :
    ((roughBand A B W).filter (fun d => d ∣ n)).card ≤ (roughDivisors W n).card :=
  card_le_card (roughBand_divisor_filter_subset hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_mem_roughDivisors (W : ℝ) {n : ℕ} (hn : n ≠ 0) :
    1 ∈ roughDivisors W n := by
  simp [roughDivisors, Nat.mem_divisors, hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_roughDivisors_card (W : ℝ) {n : ℕ} (hn : n ≠ 0) :
    1 ≤ (roughDivisors W n).card :=
  card_pos.mpr ⟨1, one_mem_roughDivisors W hn⟩
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_replace_eq_mul_div {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℕ) (e : I) (q : ℕ) (he : x e ≠ 0) :
    (∏ i, if i = e then q else x i) = q * ((∏ i, x i) / x e) := by
  have hrest : (∏ i ∈ univ.erase e, if i = e then q else x i) =
      ∏ i ∈ univ.erase e, x i := by
    apply prod_congr rfl
    intro i hi
    exact if_neg (mem_erase.mp hi).1
  rw [← mul_prod_erase univ (fun i => if i = e then q else x i) (mem_univ e),
    if_pos rfl, hrest, ← mul_prod_erase univ x (mem_univ e),
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero he)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_one_exception_prime_product_fiber {G Ω : Type*} [Fintype G] [Fintype Ω]
    (P : G → Finset ℕ) (R : Finset ℕ) (r : ℕ) (e : G × Fin r)
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdisj : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hR0 : ∀ d ∈ R, d ≠ 0) (q0 : ℕ) (hq0 : q0 ∈ P e.1)
    (x : Ω → G × Fin r → ℕ) (hxinj : Function.Injective x)
    (hxR : ∀ a, x a e ∈ R)
    (hxP : ∀ a s, s ≠ e → x a s ∈ P s.1) (n : ℕ) :
    Nat.card {a : Ω // (∏ s, x a s) = n} ≤
      (R.filter (fun d => d ∣ n)).card * ∏ _g : G, r.factorial := by
  classical
  let F := {a : Ω // (∏ s, x a s) = n}
  let D := R.filter (fun d => d ∣ n)
  let B (d : D) := {y : ∀ g : G, Fin r → P g //
    (∏ g, ∏ i, (y g i).val) = q0 * (n / d.val)}
  let y (a : Ω) (g : G) (i : Fin r) : P g :=
    ⟨if (g, i) = e then q0 else x a (g, i), by
      split_ifs with hs
      · have hg : g = e.1 := congrArg Prod.fst hs
        simpa only [hg] using hq0
      · exact hxP a (g, i) hs⟩
  let f : F → Σ d : D, B d := fun a =>
    ⟨⟨x a.val e, by
        refine mem_filter.mpr ⟨hxR a.val, ?_⟩
        simpa only [a.property] using dvd_prod_of_mem (x a.val) (mem_univ e)⟩,
      ⟨y a.val, by
        change (∏ g, ∏ i, if (g, i) = e then q0 else x a.val (g, i)) = q0 * (n / x a.val e)
        rw [← Fintype.prod_prod_type (fun s : G × Fin r => if s = e then q0 else x a.val s),
          prod_replace_eq_mul_div (x a.val) e q0 (hR0 _ (hxR a.val)),
          a.property]⟩⟩
  let recover (b : Σ d : D, B d) (s : G × Fin r) : ℕ :=
    if s = e then b.1.val else (b.2.val s.1 s.2).val
  have hrecovery (a : F) : recover (f a) = x a.val := by
    funext s
    by_cases hs : s = e
    · simp [recover, f, hs]
    · simp [recover, f, y, hs]
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply hxinj
    rw [← hrecovery a, ← hrecovery b, hab]
  change Nat.card F ≤ D.card * _
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card F ≤ Fintype.card (Σ d : D, B d) := Fintype.card_le_of_injective f hfinj
    _ = ∑ d : D, Fintype.card (B d) := Fintype.card_sigma
    _ ≤ ∑ _d : D, ∏ _g : G, r.factorial := by
      apply sum_le_sum
      intro d _
      simpa only [B, Nat.card_eq_fintype_card] using
        card_ordered_prime_group_product_fiber P (fun _ => r) hprime hdisj (q0 * (n / d.val))
    _ = D.card * ∏ _g : G, r.factorial := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def oneExceptionPrimeChoices {G : Type*} [DecidableEq G]
    (P : G → Finset ℕ) (R : Finset ℕ) {r : ℕ} (e : G × Fin r)
    (s : G × Fin r) : Finset ℕ :=
  if s = e then R else P s.1
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  (P : G → Finset ℕ)
  (R : Finset ℕ)
  (r : ℕ)
  (e : G × Fin r)
  (hprime : ∀ g p, p ∈ P g → p.Prime)
  (hdisj : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hR0 : ∀ d ∈ R, d ≠ 0)
  (q0 : ℕ)
  (hq0 : q0 ∈ P e.1)
  (n : ℕ)
include G sharedInstance1 sharedInstance2 P R r e hprime hdisj hR0 q0 hq0 n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_one_exception_ordered_slot_fiber  :
    Nat.card {x : ∀ s, oneExceptionPrimeChoices P R e s //
      orderedSlotProduct (oneExceptionPrimeChoices P R e) x = n} ≤
        (R.filter (fun d => d ∣ n)).card * r.factorial ^ Fintype.card G := by
  classical
  have hinj : Function.Injective (fun x : ∀ s, oneExceptionPrimeChoices P R e s =>
      fun s => (x s).val) := by
    intro x y h
    funext s
    exact Subtype.ext (congrFun h s)
  have h := card_one_exception_prime_product_fiber P R r e hprime hdisj hR0 q0 hq0
    (fun x : ∀ s, oneExceptionPrimeChoices P R e s => fun s => (x s).val) hinj
    (fun x => by simpa [oneExceptionPrimeChoices] using (x e).property)
    (fun x s hs => by simpa only [oneExceptionPrimeChoices, if_neg hs] using (x s).property) n
  simpa only [orderedSlotProduct, prod_const, card_univ] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_exception_ordered_slot_weight_le  :
    orderedSlotWeight (oneExceptionPrimeChoices P R e)
      ((r.factorial : ℝ)^Fintype.card G) n ≤ (R.filter (fun d => d ∣ n)).card := by
  rw [ordered_slot_weight_eq_count]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (r.factorial : ℝ)^Fintype.card G)).mpr
  exact_mod_cast card_one_exception_ordered_slot_fiber P R r e hprime hdisj hR0 q0 hq0 n
end
end
section
open Finset Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_marked_weight_rpow_bound {c q : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ u : ℤ,
      0 ≤ markedDivisorWeight (candidatePIndices c L) (candidatePBand (c * L)) q
        (fun j => ∑ p ∈ candidatePBand (c * L) j, 1 / (p : ℝ)) (fun _ => 1) u ∧
      markedDivisorWeight (candidatePIndices c L) (candidatePBand (c * L)) q
        (fun j => ∑ p ∈ candidatePBand (c * L) j, 1 / (p : ℝ)) (fun _ => 1) u ≤ L^C := by
  obtain ⟨v, V, hv, hV, hpool⟩ := exists_candidate_P_pool_bounds hc
  refine ⟨(2 / (5 * Real.log 2)) * Real.log (markedDivisorBound q v 1),
    mul_nonneg (by positivity) (Real.log_nonneg (one_le_markedDivisorBound q v 1)), ?_⟩
  filter_upwards [hpool] with L hp
  rcases hp with ⟨hL, _, _, hcard, _, hdata⟩
  intro u
  constructor
  · exact marked_divisor_weight_nonneg _ _ hq0 _ _
      (fun _ _ => sum_nonneg (fun _ _ => by positivity)) u
  · exact marked_divisor_weight_le_rpow _ _ hq0 hq1 hv (zero_lt_one.trans_le hL)
      _ _ 1 (fun j hj => (hdata j hj).1) (fun _ _ => le_rfl) hcard u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rpow_mul_exp_sqrt_le (C K : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      L^C * Real.exp (K * Real.sqrt L) ≤ Real.exp ((K + 1) * Real.sqrt L) := by
  filter_upwards [eventually_mul_rpow_log_add_le_rpow
    (a := (0 : ℝ)) (b := (1/2 : ℝ)) (c := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) C 0,
    eventually_gt_atTop (0 : ℝ)] with L h hL
  simp only [Real.rpow_zero, mul_one, add_zero, one_mul] at h
  rw [Real.rpow_def_of_pos hL, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_eq_rpow]
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_marked_multiplier_bound {c q : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (u : ℤ) (a : ℝ), 0 ≤ a →
      a ≤ Real.exp (K * Real.sqrt L) →
      a * markedDivisorWeight (candidatePIndices c L) (candidatePBand (c * L)) q
        (fun j => ∑ p ∈ candidatePBand (c * L) j, 1 / (p : ℝ)) (fun _ => 1) u ≤
          Real.exp ((K + 1) * Real.sqrt L) := by
  obtain ⟨C, hC, hweight⟩ := exists_candidate_marked_weight_rpow_bound hc hq0 hq1
  filter_upwards [hweight, eventually_rpow_mul_exp_sqrt_le C K] with L hw habsorb
  intro u a ha habound
  calc
    _ ≤ Real.exp (K * Real.sqrt L) * L^C :=
      mul_le_mul habound (hw u).2 (hw u).1 (Real.exp_pos _).le
    _ = L^C * Real.exp (K * Real.sqrt L) := mul_comm _ _
    _ ≤ _ := habsorb
end
section
open Finset Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_log_sqrt_loss_le_linear (C K : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ L : ℝ in atTop, C * Real.log L + K * Real.sqrt L ≤ eps * L := by
  have heps2 : 0 < eps / 2 := by positivity
  filter_upwards [eventually_mul_rpow_log_add_le_rpow
      (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num) heps2 C 0,
    eventually_mul_rpow_log_add_le_rpow
      (a := (1/2 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num) heps2 (max K 0) 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with L hpoly hsqrt hlog hL
  simp only [Real.rpow_zero, Real.rpow_one, mul_one, add_zero] at hpoly hsqrt
  have hroot : K * Real.sqrt L ≤ (max K 0) * L^(1/2 : ℝ) * Real.log L := by
    calc
      _ ≤ max K 0 * Real.sqrt L :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg L)
      _ = max K 0 * L^(1/2 : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ ≤ _ := le_mul_of_one_le_right
        (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hL.le _)) hlog
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_weighted_mass_card_lower (C K : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ L : ℝ in atTop, ∀ (α : Type*) (S : Finset α) (w : α → ℝ),
      Real.exp L * L^(-C) ≤ (∑ u ∈ S, w u) →
      (∀ u ∈ S, w u ≤ Real.exp (K * Real.sqrt L)) →
      Real.exp ((1 - eps) * L) ≤ (S.card : ℝ) := by
  filter_upwards [eventually_log_sqrt_loss_le_linear C K heps,
    eventually_gt_atTop (0 : ℝ)] with L hloss hL
  intro α S w hmass hw
  have hsum : (∑ u ∈ S, w u) ≤ (S.card : ℝ) * Real.exp (K * Real.sqrt L) := by
    calc
      _ ≤ ∑ _u ∈ S, Real.exp (K * Real.sqrt L) := sum_le_sum hw
      _ = _ := by simp
  have hexp : Real.exp ((1 - eps) * L) * Real.exp (K * Real.sqrt L) ≤
      Real.exp L * L^(-C) := by
    rw [Real.rpow_def_of_pos hL, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hbound := hexp.trans (hmass.trans hsum)
  have hpos := Real.exp_pos (K * Real.sqrt L)
  nlinarith
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem support_eventually_pow_twenty_le_exp_rpow {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, L^20 ≤ Real.exp (L^a) := by
  filter_upwards [eventually_mul_rpow_log_add_le_rpow (a := 0) ha ha
    (show (0 : ℝ) < 1 by norm_num) 20 0,
    eventually_gt_atTop (0 : ℝ)] with L hbound hL
  have hpow : L^20 = Real.exp (20 * Real.log L) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hL]
    norm_num
  rw [hpow]
  apply Real.exp_le_exp.mpr
  simpa only [Real.rpow_zero, mul_one, add_zero, one_mul] using hbound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_product_primeFactors_inherit {I : Type*} [Fintype I]
    (choices : I → Finset ℕ) (hzero : ∀ i, ∀ n ∈ choices i, n ≠ 0)
    (property : ℕ → Prop)
    (hproperty : ∀ i, ∀ n ∈ choices i, ∀ p ∈ n.primeFactors, property p)
    (x : ∀ i, choices i) :
    ∀ p ∈ (orderedSlotProduct choices x).primeFactors, property p := by
  classical
  intro p hp
  obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨i, _, hpi⟩ :=
    ((Nat.prime_iff.mp hpp).dvd_finsetProd_iff (fun i => (x i).val)).mp hpdvd
  exact hproperty i (x i).val (x i).property p
    (Nat.mem_primeFactors.mpr ⟨hpp, hpi, hzero i (x i).val (x i).property⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_slot_primeFactors_range {c L A B : ℝ} {r jStar : ℕ}
    (hcL : 0 ≤ c * L)
    (hrough : A ≤ Real.exp (Real.sqrt L))
    (hupper : (6/5 : ℝ) * c * L ≤ B)
    (hregular : ∀ j ∈ candidateQIndices c L, A ≤ Real.exp (c * L / 2^j))
    (slot : (candidateQIndices c L) × Fin r) {n : ℕ}
    (hn : n ∈ candidateQSlotChoices c L r jStar slot) :
    ∀ p ∈ n.primeFactors, A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp B := by
  classical
  have hscale (j : ℕ) : (6/5 : ℝ) * c * L / 2^j ≤ B := by
    apply le_trans _ hupper
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^j)).mpr
    have hnonneg : 0 ≤ (6/5 : ℝ) * c * L := by nlinarith
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2^j) hnonneg
  intro p hp
  simp only [candidateQSlotChoices] at hn
  split_ifs at hn with hs
  · refine ⟨hrough.trans_lt ((mem_filter.mp hn).2 p hp), ?_⟩
    have hpn : p ≤ n := Nat.le_of_dvd (roughBand_pos hn) (Nat.dvd_of_mem_primeFactors hp)
    have hnUpper : (n : ℝ) ≤ Real.exp ((6/5 : ℝ) * c * L / 2^jStar) := by
      have hh := (mem_Ioc.mp (mem_filter.mp hn).1).2
      exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (Real.exp_pos _).le)
    exact (Nat.cast_le.mpr hpn).trans (hnUpper.trans (Real.exp_le_exp.mpr (hscale jStar)))
  · obtain ⟨hnp, hnlo, hnhi⟩ := (mem_dyadicPrimeBand_iff (c * L) 1 (6/5) slot.1.val n).mp hn
    obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpn : p = n := ((Nat.dvd_prime hnp).mp hpdvd).resolve_left hpp.ne_one
    subst p
    refine ⟨(hregular slot.1.val slot.1.property).trans_lt ?_, ?_⟩
    · simpa only [one_mul] using hnlo
    · apply hnhi.trans (Real.exp_le_exp.mpr ?_)
      simpa only [mul_assoc] using hscale slot.1.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_weight_primeFactors_range {c L A B : ℝ} {r jStar n : ℕ}
    (hcL : 0 ≤ c * L)
    (hrough : A ≤ Real.exp (Real.sqrt L))
    (hupper : (6/5 : ℝ) * c * L ≤ B)
    (hregular : ∀ j ∈ candidateQIndices c L, A ≤ Real.exp (c * L / 2^j))
    (hn : candidateQWeight c L r jStar n ≠ 0) :
    ∀ p ∈ n.primeFactors, A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp B := by
  obtain ⟨x, hx⟩ := ordered_slot_weight_ne_zero_support _ _ hn
  rw [← hx]
  apply ordered_slot_product_primeFactors_inherit _
    (fun i n hn => candidate_Q_slot_nonzero c L r jStar i hn)
  exact fun i n hn => candidate_Q_slot_primeFactors_range hcL hrough hupper hregular i hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_Q_weight_primeFactors_range {c δ : ℝ}
    (hc : 0 < c) (hsmall : (6/5 : ℝ) * c ≤ δ) :
    ∀ᶠ L : ℝ in atTop, ∀ r jStar n : ℕ, candidateQWeight c L r jStar n ≠ 0 →
      ∀ p ∈ n.primeFactors, L^20 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (δ * L) := by
  filter_upwards [eventually_candidateQIndices_geometry hc,
    support_eventually_pow_twenty_le_exp_rpow (show (0 : ℝ) < 1/2 by norm_num),
    eventually_gt_atTop (0 : ℝ)] with L hQ hrough hL
  intro r jStar n hn
  apply candidate_Q_weight_primeFactors_range (mul_nonneg hc.le hL.le) _
    (mul_le_mul_of_nonneg_right hsmall hL.le) _ hn
  · simpa only [Real.sqrt_eq_rpow] using hrough
  · intro j hj
    have hpow : L^20 = Real.exp (20 * Real.log L) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hL]
      norm_num
    rw [hpow]
    exact Real.exp_le_exp.mpr (hQ.2 j hj).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_P_pool_prime_range {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ p ∈ (candidatePIndices c L).biUnion (candidatePBand (c * L)),
      L^20 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (δ * L) := by
  obtain ⟨v, V, _, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool,
    support_eventually_pow_twenty_le_exp_rpow (show (0 : ℝ) < 1/10 by norm_num),
    eventually_mul_rpow_log_add_le_rpow (a := (2/5 : ℝ)) (b := 1)
      (by norm_num) (by norm_num) hδ 1 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with L hpool hlower hupper hlog
  intro p hp
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
  obtain ⟨_, hlo, hhi⟩ := (hpool.2.2.2.2.2 j hj).2.2 p hpj
  refine ⟨?_, hhi.trans (Real.exp_le_exp.mpr ?_)⟩
  · exact hlower.trans_lt hlo
  · calc
      L^(2/5 : ℝ) ≤ L^(2/5 : ℝ) * Real.log L := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog
          (Real.rpow_nonneg (by linarith [hpool.1]) (2/5 : ℝ))
      _ ≤ δ * L := by simpa only [one_mul, add_zero, Real.rpow_one] using hupper
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_coefficient_primeFactors_range {c δ : ℝ}
    (hc : 0 < c) (hsmall : (6/5 : ℝ) * c ≤ δ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar u : ℕ),
      candidateCoefficient c L q r jStar u ≠ 0 →
      ∀ p ∈ u.primeFactors, L^20 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (δ * L) := by
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hsmall
  filter_upwards [eventually_candidate_Q_weight_primeFactors_range hc hsmall,
    eventually_candidate_P_pool_prime_range hc hδ] with L hQ hP
  intro q r jStar u hu p hp
  obtain ⟨hpp, hpdiv, hu0⟩ := Nat.mem_primeFactors.mp hp
  let P := (candidatePIndices c L).biUnion (candidatePBand (c * L))
  have hprod : p ∣ primePoolPart P u * primePoolFreePart P u := by
    rwa [primePoolPart_mul_primePoolFreePart]
  rcases hpp.dvd_mul.mp hprod with hpart | hfree
  · exact hP p ((Nat.mem_factoredNumbers'.mp (primePoolPart_mem_factoredNumbers P u)) p hpp hpart)
  · apply hQ r jStar (primePoolFreePart P u)
      (left_ne_zero_of_mul hu) p
    exact Nat.mem_primeFactors.mpr ⟨hpp, hfree, primePoolFreePart_ne_zero P hu0⟩
end
section
end
section
open Finset Classical
universe u v w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FiniteEventPath {K : Type u} {X : Type v} (E : K → X → Type w)
    (target : ∀ k x, E k x → X) : List K → X → Type w
  | [], _ => PUnit.{w + 1}
  | k :: ks, x => Σ e : E k x, FiniteEventPath E target ks (target k x e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev finiteEventPathFintype {K : Type u} {X : Type v} (E : K → X → Type w)
    [∀ k x, Fintype (E k x)] (target : ∀ k x, E k x → X) :
    ∀ ks x, Fintype (FiniteEventPath E target ks x)
  | [], _ => inferInstanceAs (Fintype PUnit.{w + 1})
  | k :: ks, x =>
    let _ : ∀ e : E k x, Fintype (FiniteEventPath E target ks (target k x e)) :=
      fun e => finiteEventPathFintype E target ks (target k x e)
    inferInstanceAs (Fintype (Σ e : E k x, FiniteEventPath E target ks (target k x e)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventPathTerminal {K : Type u} {X : Type v} (E : K → X → Type w)
    (target : ∀ k x, E k x → X) : ∀ ks x, FiniteEventPath E target ks x → X
  | [], x, _ => x
  | _ :: ks, _, ⟨_e, p⟩ => finiteEventPathTerminal E target ks _ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventPathWeight {K : Type u} {X : Type v} (E : K → X → Type w)
    (target : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ) :
    ∀ ks x, FiniteEventPath E target ks x → ℝ
  | [], _, _ => 1
  | k :: ks, x, ⟨e, p⟩ => w k x e * finiteEventPathWeight E target w ks _ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteEventPathPositive {K : Type u} {X : Type v} (E : K → X → Type w)
    [∀ k x, Fintype (E k x)] (target : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ)
    (ks : List K) (f : X → ℂ) (x : X) : ℂ :=
  let _ := finiteEventPathFintype E target ks x
  ∑ p : FiniteEventPath E target ks x,
    (finiteEventPathWeight E target w ks x p : ℂ) * f (finiteEventPathTerminal E target ks x p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteEventPathAction {K : Type u} {X : Type v} (E : K → X → Type w)
    [∀ k x, Fintype (E k x)] (target : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ)
    (ks : List K) (phase : ∀ x, FiniteEventPath E target ks x → ℂ) (f : X → ℂ) (x : X) : ℂ :=
  let _ := finiteEventPathFintype E target ks x
  ∑ p : FiniteEventPath E target ks x,
    (finiteEventPathWeight E target w ks x p : ℂ) * phase x p *
      f (finiteEventPathTerminal E target ks x p)
section
variable
  {K : Type u}
  {X : Type v}
  (E : K → X → Type w)
  [sharedInstance3 : ∀ k x, Fintype (E k x)]
  (target : ∀ k x, E k x → X)
  (w : ∀ k x, E k x → ℝ)
include K X E sharedInstance3 target w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_positive_nil
    (f : X → ℂ) (x : X) : finiteEventPathPositive E target w [] f x = f x := by
  change (∑ _p : PUnit.{w + 1}, (1 : ℂ) * f x) = f x
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_positive_cons
    (k : K) (ks : List K) (f : X → ℂ) (x : X) :
    finiteEventPathPositive E target w (k :: ks) f x =
      ∑ e : E k x, (w k x e : ℂ) * finiteEventPathPositive E target w ks f (target k x e) := by
  let _ : ∀ e : E k x, Fintype (FiniteEventPath E target ks (target k x e)) :=
    fun e => finiteEventPathFintype E target ks (target k x e)
  change (∑ p : (Σ e : E k x, FiniteEventPath E target ks (target k x e)),
    ((w k x p.1 * finiteEventPathWeight E target w ks _ p.2 : ℝ) : ℂ) *
      f (finiteEventPathTerminal E target ks _ p.2)) = _
  rw [Fintype.sum_sigma]
  simp only [finiteEventPathPositive, Complex.ofReal_mul, mul_sum, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_positive_eq_list
    (ks : List K) (f : X → ℂ) :
    finiteEventPathPositive E target w ks f =
      finiteOperatorListAction (finiteLocalEventAction E w target) ks f := by
  induction ks with
  | nil => funext x; exact finite_event_path_positive_nil E target w f x
  | cons k ks ih =>
    funext x
    rw [finite_event_path_positive_cons]
    simp only [ih, finiteOperatorListAction, finiteLocalEventAction]
end
end
section
open Finset Classical
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_coupled_positive_cutoff_eq_product
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ) :
    unrestrictedCoupledCutoffProductOperator n Δ D μ ρ V t B (fun _ _ => 1) f =
      unrestrictedCutoffProductOperator n Δ D μ ρ V t B
        (fun _ _ _ _ _ _ => 1) univ f := by
  unfold unrestrictedCoupledCutoffProductOperator unrestrictedCutoffProductOperator
  rw [unrestricted_coupled_positive_eq_product]
end
section
variable {E G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : E → G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ)
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev UnrestrictedJointEvent {G : Type*} {P : G → Type*}
    (n : ∀ g, P g → ℕ) (Δ D : G → ℤ) (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B) :=
  ∀ g, UnrestrictedBoundedEvent (n g) (Δ g) (D g) (t g) B (s g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedJointEventTarget {G : Type*} {P : G → Type*}
    (n : ∀ g, P g → ℕ) (Δ D : G → ℤ) (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B)
    (e : UnrestrictedJointEvent n Δ D t B s) :
    ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B :=
  fun g => unrestrictedBoundedEventTarget (n g) (Δ g) (D g) (t g) B (s g) (e g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedJointCutoffEventWeight {G : Type*} [Fintype G]
    {P : G → Type*} (n : ∀ g, P g → ℕ) (Δ D : G → ℤ)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ) (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B)
    (e : UnrestrictedJointEvent n Δ D t B s) : ℝ :=
  if productTotalMemory s ≤ B ∧ productTotalMemory (unrestrictedJointEventTarget n Δ D t B s e) ≤ B
  then ∏ g, unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B (s g) (e g)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedJointCutoffEventWeight_nonneg {G : Type*} [Fintype G]
    {P : G → Type*} (n : ∀ g, P g → ℕ) (Δ D : G → ℤ)
    (μ : ∀ g, P g → ℝ) {ρ : ℝ} (V : G → ℝ)
    (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ V g) (hμ : ∀ g p, 0 ≤ μ g p)
    (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B)
    (e : UnrestrictedJointEvent n Δ D t B s) :
    0 ≤ unrestrictedJointCutoffEventWeight n Δ D μ ρ V t B s e := by
  unfold unrestrictedJointCutoffEventWeight
  split_ifs
  · exact prod_nonneg fun g _ => unrestrictedBoundedEventWeight_nonneg (n g) (Δ g) (D g)
      (μ g) hρ (hV g) (hμ g) (t g) B (s g) (e g)
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_coupled_cutoff_eq_joint_event_sum
    {G : Type*} [Fintype G] {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) (Δ D : G → ℤ) (μ : ∀ g, P g → ℝ)
    (ρ : ℝ) (V : G → ℝ) (t : G → ℕ) (B : ℕ)
    (phase : UnrestrictedProductPhase n Δ D t B)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B) :
    unrestrictedCoupledCutoffProductOperator n Δ D μ ρ V t B phase f s =
      ∑ e : UnrestrictedJointEvent n Δ D t B s,
        (unrestrictedJointCutoffEventWeight n Δ D μ ρ V t B s e : ℂ) * phase s e *
          f (unrestrictedJointEventTarget n Δ D t B s e) := by
  unfold unrestrictedCoupledCutoffProductOperator unrestrictedCoupledProductOperator
    finiteProductEventAction productMemoryCutoff
  by_cases hs : productTotalMemory s ≤ B
  · rw [if_pos hs]
    apply sum_congr rfl
    intro e _
    by_cases ht : productTotalMemory (unrestrictedJointEventTarget n Δ D t B s e) ≤ B
    · simp [unrestrictedJointCutoffEventWeight, hs, ht,
        show productTotalMemory (fun g => unrestrictedBoundedEventTarget (n g) (Δ g) (D g)
          (t g) B (s g) (e g)) ≤ B from ht]
      exact Or.inl rfl
    · simp [unrestrictedJointCutoffEventWeight, hs, ht,
        show ¬productTotalMemory (fun g => unrestrictedBoundedEventTarget (n g) (Δ g) (D g)
          (t g) B (s g) (e g)) ≤ B from ht]
  · simp [hs, unrestrictedJointCutoffEventWeight]
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_character_profile_antitone {a x Q : ℝ}
    (ha : 2 ≤ a) (hax : a ≤ x) (hQ : 1 ≤ Q) :
    x ^ (-(1 : ℝ) / 32) * (1 + Real.log Q / Real.log x) ≤
      a ^ (-(1 : ℝ) / 32) * (1 + Real.log Q / Real.log a) := by
  have ha0 : 0 < a := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlog : Real.log a ≤ Real.log x := Real.log_le_log ha0 hax
  have hlx : 0 < Real.log x := hla.trans_le hlog
  have hQlog : 0 ≤ Real.log Q := Real.log_nonneg hQ
  apply mul_le_mul
  · exact Real.rpow_le_rpow_of_nonpos ha0 hax (by norm_num)
  · have h := div_le_div_of_nonneg_left hQlog hla hlog
    linarith
  · positivity
  · positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBand_eq_empty_of_upper_le {a b : ℝ} (hba : b ≤ a) :
    primeBand a b = ∅ := by
  unfold primeBand
  rw [Finset.Ioc_eq_empty_of_le (Nat.floor_le_floor hba), Finset.filter_empty]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBand_product_interval {a b c U V : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (_hU : 0 ≤ U) (hV : 0 ≤ V) :
    (primeBand a b).filter (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V) =
      primeBand (max a (U / c)) (min b (V / c)) := by
  classical
  ext p
  have hmax : 0 ≤ max a (U / c) := ha.trans (le_max_left _ _)
  have hmin : 0 ≤ min b (V / c) := le_min hb (div_nonneg hV hc.le)
  rw [Finset.mem_filter, mem_primeBand_iff ha hb, mem_primeBand_iff hmax hmin]
  simp only [max_lt_iff, le_min_iff, div_lt_iff₀ hc, le_div_iff₀ hc]
  constructor
  · rintro ⟨⟨hp, hap, hpb⟩, hUp, hpV⟩
    exact ⟨hp, ⟨hap, by simpa only [mul_comm] using hUp⟩,
      ⟨hpb, by simpa only [mul_comm] using hpV⟩⟩
  · rintro ⟨hp, ⟨hap, hUp⟩, hpb, hpV⟩
    exact ⟨⟨hp, hap, hpb⟩, by simpa only [mul_comm] using hUp,
      by simpa only [mul_comm] using hpV⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_band_product_interval_bound
    (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ a b c U V : ℝ, 2 ≤ a → 0 ≤ b → 0 < c → 0 ≤ U → 0 ≤ V →
        ‖∑ p ∈ (primeBand a b).filter
            (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V),
          (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤
            C * a ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_prime_interval_bound_of_zero_free hZ
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ a b c U V ha hb hc hU hV
  rw [primeBand_product_interval (by linarith : 0 ≤ a) hb hc hU hV]
  let x := max a (U / c)
  let y := min b (V / c)
  have hax : a ≤ x := le_max_left _ _
  have hx : 2 ≤ x := ha.trans hax
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases hxy : x ≤ y
  · have h := hbound q hq χ hχ x y hx hxy
    change ‖∑ p ∈ primeBand x y, (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤ _ at h
    apply h.trans
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (reciprocal_character_profile_antitone ha hax hqR) hC.le
  · change ‖∑ p ∈ primeBand x y, (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤ _
    rw [primeBand_eq_empty_of_upper_le (le_of_not_ge hxy), Finset.sum_empty, norm_zero]
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
    have hla : 0 < Real.log a := Real.log_pos (by linarith)
    positivity
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupUnsharedIndex {J ell : ℕ} (C : Finset (Fin J)) :
    Fin (ell + C.card) ≃ ↥(physicalUnsharedSlots (ell := ell) C) :=
  (Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_coe] using physical_unshared_slots_card (ell := ell) C)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupUnsharedEmbedding {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (C : G → Finset (Fin J)) (L : PhysicalMarkLists P J ell) (g : G) :
    Fin (ell + (C g).card) ↪ ↥(P g) where
  toFun j := L g (physicalGroupUnsharedIndex (ell := ell) (C g) j).val
  inj' := by
    intro j k h
    apply (physicalGroupUnsharedIndex (ell := ell) (C g)).injective
    exact Subtype.ext ((L g).injective h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_unshared_embedding_mem {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (C : G → Finset (Fin J)) (L : PhysicalMarkLists P J ell)
    (g : G) (p : P g) :
    p ∈ univ.image (physicalGroupUnsharedEmbedding C L g) ↔
      p.val ∈ physicalGroupMarks L g ∧ p.val ∉ physicalGroupSharedPrimes C L g := by
  constructor
  · intro hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    let s := physicalGroupUnsharedIndex (ell := ell) (C g) j
    refine ⟨(mem_physical_group_marks L g _).mpr ⟨s.val, rfl⟩, ?_⟩
    intro hs
    obtain ⟨t, ht, he⟩ := (mem_physical_group_shared_primes C L g _).mp hs
    have hts : t = s.val := (L g).injective (Subtype.ext he)
    have hns : s.val ∉ physicalSharedSlots (C g) := by
      simpa only [physicalUnsharedSlots, mem_compl] using s.property
    exact hns (hts ▸ ht)
  · rintro ⟨hp, hn⟩
    obtain ⟨s, hs⟩ := (mem_physical_group_marks L g _).mp hp
    have hns : s ∈ physicalUnsharedSlots (ell := ell) (C g) := by
      rw [physicalUnsharedSlots, mem_compl]
      intro h
      exact hn ((mem_physical_group_shared_primes C L g _).mpr ⟨s, h, hs⟩)
    refine mem_image.mpr ⟨(physicalGroupUnsharedIndex (ell := ell) (C g)).symm
      ⟨s, hns⟩, mem_univ _, ?_⟩
    change L g ((physicalGroupUnsharedIndex (ell := ell) (C g))
      ((physicalGroupUnsharedIndex (ell := ell) (C g)).symm ⟨s, hns⟩)).val = p
    simpa only [Equiv.apply_symm_apply] using (Subtype.ext hs : L g s = p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_shared_primes_of_compatible {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (C : G → Finset (Fin J)) (L R : PhysicalMarkLists P J ell)
    (hshared : physicalSharedCompatible C L R) (g : G) :
    physicalGroupSharedPrimes C L g = physicalGroupSharedPrimes C R g := by
  ext p
  simp only [mem_physical_group_shared_primes]
  constructor
  · rintro ⟨s, hs, hp⟩
    obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff (C g) s).mp hs
    exact ⟨Sum.inl j, (physical_mem_shared_slots_iff (C g) _).mpr ⟨j, hj, rfl⟩,
      (congrArg Subtype.val (hshared g j hj)).symm.trans hp⟩
  · rintro ⟨s, hs, hp⟩
    obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff (C g) s).mp hs
    exact ⟨Sum.inl j, (physical_mem_shared_slots_iff (C g) _).mpr ⟨j, hj, rfl⟩,
      (congrArg Subtype.val (hshared g j hj)).trans hp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_source_image {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (C : G → Finset (Fin J)) (L R : PhysicalMarkLists P J ell) (g : G)
    (hinter : physicalGroupMarks L g ∩ physicalGroupMarks R g =
      physicalGroupSharedPrimes C L g) :
    univ.image (physicalGroupUnsharedEmbedding C L g) =
      ghostPhaseActivitySupport (physicalGroupPhaseActivity L g) \
        ghostPhaseActivitySupport (physicalGroupPhaseActivity R g) := by
  ext p
  rw [physical_group_unshared_embedding_mem, mem_sdiff,
    physical_group_phase_activity_support_mem, physical_group_phase_activity_support_mem,
    ← hinter, mem_inter]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_target_image {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (C : G → Finset (Fin J)) (L R : PhysicalMarkLists P J ell)
    (hshared : physicalSharedCompatible C L R) (g : G)
    (hinter : physicalGroupMarks L g ∩ physicalGroupMarks R g =
      physicalGroupSharedPrimes C L g) :
    univ.image (physicalGroupUnsharedEmbedding C R g) =
      ghostPhaseNewRunSet (physicalGroupPhaseActivity R g) (physicalGroupPhaseActivity L g) := by
  have hi : physicalGroupMarks R g ∩ physicalGroupMarks L g =
      physicalGroupSharedPrimes C R g := by
    rw [inter_comm, hinter, physical_group_shared_primes_of_compatible C L R hshared g]
  rw [physical_group_phase_source_image C R L g hi]
  ext p
  simp only [ghostPhaseActivitySupport, ghostPhaseNewRunSet, mem_sdiff, mem_filter,
    mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true']
  cases physicalGroupPhaseActivity L g p <;> simp
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (aux : PhysicalAuxLabels P C)
  (k : ℤ)
include G sharedInstance1 P J ell C aux k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_images_of_bare  (L R : PhysicalMarkLists P J ell)
    (hlist : physicalListAdmissible C aux L R)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hcompat : ∀ g s t, (L g s).val = (R g t).val →
      ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ))
    (g : G) (hk : ∀ s, ¬ ((L g s).val : ℤ) ∣ k) :
    univ.image (physicalGroupUnsharedEmbedding C L g) =
      ghostPhaseActivitySupport (physicalGroupPhaseActivity L g) \
        ghostPhaseActivitySupport (physicalGroupPhaseActivity R g) ∧
    univ.image (physicalGroupUnsharedEmbedding C R g) =
      ghostPhaseNewRunSet (physicalGroupPhaseActivity R g) (physicalGroupPhaseActivity L g) := by
  have hi := physical_bare_group_marks_inter_eq_shared C aux k L R hlist hP hdis hcompat g hk
  exact ⟨physical_group_phase_source_image C L R g hi,
    physical_group_phase_target_image C L R hlist.1 g hi⟩
end
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthFiniteIndex (n i : ℕ) : Fin (n + 1) :=
  ⟨min i n, lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_index_at {n : ℕ} (j : Fin (n + 1)) :
    globalBirthFiniteIndex n j.val = j := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ j.isLt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_index_tail (n i : ℕ) (hi : n ≤ i) :
    globalBirthFiniteIndex n i = Fin.last n := by
  apply Fin.ext
  exact min_eq_right hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthFiniteActivity {P : Type*} {n : ℕ}
    (a : Fin (n + 1) → P → Bool) (i : ℕ) : P → Bool :=
  a (globalBirthFiniteIndex n i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_activity_at {P : Type*} {n : ℕ}
    (a : Fin (n + 1) → P → Bool) (j : Fin (n + 1)) :
    globalBirthFiniteActivity a j.val = a j := by
  rw [globalBirthFiniteActivity, global_birth_finite_index_at]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_activity_tail {P : Type*} {n : ℕ}
    (a : Fin (n + 1) → P → Bool) (i : ℕ) (hi : n ≤ i) :
    globalBirthFiniteActivity a i = a (Fin.last n) := by
  rw [globalBirthFiniteActivity, global_birth_finite_index_tail n i hi]
section Steps
variable {P : Type*} [Fintype P] [DecidableEq P]
  {R : P → Type*} [∀ p, AddGroup (R p)] {n : ℕ}
  (a : Fin (n + 1) → P → Bool)
  (visit : ∀ j, GlobalBirthRawStep (R := R) (a j) (a j))
  (edge : ∀ j : Fin n, GlobalBirthRawStep (R := R) (a j.castSucc) (a j.succ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthFiniteVisit (i : ℕ) :
    GlobalBirthRawStep (R := R) (globalBirthFiniteActivity a i)
      (globalBirthFiniteActivity a i) :=
  visit (globalBirthFiniteIndex n i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthFiniteEdge (i : ℕ) :
    GlobalBirthRawStep (R := R) (globalBirthFiniteActivity a i)
      (globalBirthFiniteActivity a (i + 1)) := by
  by_cases hi : i < n
  · exact globalBirthReindexStep
      (global_birth_finite_activity_at a (Fin.castSucc ⟨i, hi⟩)).symm
      (global_birth_finite_activity_at a (Fin.succ ⟨i, hi⟩)).symm (edge ⟨i, hi⟩)
  · exact globalBirthReindexStep
      (global_birth_finite_activity_tail a i (by omega)).symm
      (global_birth_finite_activity_tail a (i + 1) (by omega)).symm
      (visit (Fin.last n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthFiniteAlternatingStep (i : ℕ) :
    GlobalBirthRawStep (R := R) (globalBirthFiniteActivity a (i / 2))
      (globalBirthFiniteActivity a ((i + 1) / 2)) :=
  globalBirthAlternatingStep (globalBirthFiniteActivity a)
    (globalBirthFiniteVisit a visit) (globalBirthFiniteEdge a visit edge) i
variable [∀ p, DecidableEq (R p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_visit_row (j : Fin (n + 1))
    (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ)
    (H : Finset P) (q : FiniteOrderedTuple (Σ p, R p)) :
    globalBirthRawStepRow (globalBirthFiniteVisit a visit j.val) G H q =
      globalBirthRawStepRow (visit j) G H q := by
  unfold globalBirthFiniteVisit
  exact congrArg (fun k => globalBirthRawStepRow (visit k) G H q)
    (global_birth_finite_index_at j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_edge_row (j : Fin n)
    (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ)
    (H : Finset P) (q : FiniteOrderedTuple (Σ p, R p)) :
    globalBirthRawStepRow (globalBirthFiniteEdge a visit edge j.val) G H q =
      globalBirthRawStepRow (edge j) G H q := by
  simp only [globalBirthFiniteEdge, dif_pos j.isLt, global_birth_reindex_step_row]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_alternating_row_even (j : Fin (n + 1))
    (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ)
    (H : Finset P) (q : FiniteOrderedTuple (Σ p, R p)) :
    globalBirthRawStepRow (globalBirthFiniteAlternatingStep a visit edge (2 * j.val)) G H q =
      globalBirthRawStepRow (visit j) G H q := by
  rw [globalBirthFiniteAlternatingStep, global_birth_alternating_step_row_even,
    global_birth_finite_visit_row]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_alternating_row_odd (j : Fin n)
    (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ)
    (H : Finset P) (q : FiniteOrderedTuple (Σ p, R p)) :
    globalBirthRawStepRow (globalBirthFiniteAlternatingStep a visit edge (2 * j.val + 1)) G H q =
      globalBirthRawStepRow (edge j) G H q := by
  rw [globalBirthFiniteAlternatingStep, global_birth_alternating_step_row_odd,
    global_birth_finite_edge_row]
variable [∀ p, Fintype (R p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_visit_kernel (j : Fin (n + 1))
    (z w : (p : P) → GhostPhaseState (R p)) :
    globalBirthRawStepKernel (globalBirthFiniteVisit a visit j.val) z w =
      globalBirthRawStepKernel (visit j) z w := by
  unfold globalBirthFiniteVisit
  exact congrArg (fun k => globalBirthRawStepKernel (visit k) z w)
    (global_birth_finite_index_at j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_edge_kernel (j : Fin n)
    (z w : (p : P) → GhostPhaseState (R p)) :
    globalBirthRawStepKernel (globalBirthFiniteEdge a visit edge j.val) z w =
      globalBirthRawStepKernel (edge j) z w := by
  simp only [globalBirthFiniteEdge, dif_pos j.isLt, global_birth_reindex_step_kernel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_alternating_kernel_even (j : Fin (n + 1))
    (z w : (p : P) → GhostPhaseState (R p)) :
    globalBirthRawStepKernel (globalBirthFiniteAlternatingStep a visit edge (2 * j.val)) z w =
      globalBirthRawStepKernel (visit j) z w := by
  rw [globalBirthFiniteAlternatingStep, global_birth_alternating_step_kernel_even,
    global_birth_finite_visit_kernel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_finite_alternating_kernel_odd (j : Fin n)
    (z w : (p : P) → GhostPhaseState (R p)) :
    globalBirthRawStepKernel (globalBirthFiniteAlternatingStep a visit edge (2 * j.val + 1)) z w =
      globalBirthRawStepKernel (edge j) z w := by
  rw [globalBirthFiniteAlternatingStep, global_birth_alternating_step_kernel_odd,
    global_birth_finite_edge_kernel]
end Steps
end
section
open Finset
section
variable
  {G : Type*}
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (L : PhysicalMarkLists P J ell)
  (g : G)
  (β : ↥(P g) → ℝ)
include G P J ell L g β
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_slot_product_eq_active  :
    (∏ s : PhysicalSlots J ell, β (L g s)) =
      ∏ p : ↥(P g), if physicalGroupPhaseActivity L g p then β p else 1 := by
  calc
    _ = ∏ p ∈ ghostPhaseActivitySupport (physicalGroupPhaseActivity L g), β p := by
      rw [physical_group_phase_activity_support_eq_image, prod_image (L g).injective.injOn]
    _ = _ := prod_filter (fun p => physicalGroupPhaseActivity L g p = true) β
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_initial_tilt_eq_active  (V : ℝ) :
    (∏ s : PhysicalSlots J ell, β (L g s) / V) =
      ∏ p : ↥(P g), if physicalGroupPhaseActivity L g p then β p / V else 1 :=
  physical_group_slot_product_eq_active L g (fun p => β p / V)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_run_initial_eq_tilted {R : Type*} (a : Bool)
    (β V : ℝ) (z : GhostPhaseState R) :
    ghostPhaseRunInitial a β V z = ghostPhaseInitial a (β / V) z := by
  cases a <;> cases z <;>
    simp [ghostPhaseRunInitial, ghostPhaseInitial, div_eq_mul_inv, mul_comm]
end
section
open Finset
open scoped Classical
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def distanceBinCap (N r j : ℕ) : ℝ :=
  if j = 0 then N else (r : ℝ) / j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distance_bin_cap_nonneg (N r j : ℕ) : 0 ≤ distanceBinCap N r j := by
  unfold distanceBinCap
  split_ifs <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distance_bin_cap_sum (N r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), distanceBinCap N r j) =
      N + (r : ℝ) * (harmonic r : ℝ) := by
  rw [Finset.sum_range_succ']
  simp only [distanceBinCap, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hh : (∑ j ∈ Finset.range r, (r : ℝ) / (j + 1)) =
      (r : ℝ) * (harmonic r : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Finset.mul_sum, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  rw [hh, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_circle_bin_le (r : ℕ) (x : ℝ) :
    (signedDistanceBin (2 * (r : ℝ)) (x - (round x : ℝ))).2 ≤ r := by
  change ⌊2 * (r : ℝ) * |x - (round x : ℝ)|⌋₊ ≤ r
  have hb : 2 * (r : ℝ) * |x - (round x : ℝ)| ≤ r := by
    have h := abs_sub_round x
    nlinarith
  exact (Nat.floor_le_floor hb).trans_eq (Nat.floor_natCast r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_geometric_le_distance_bin_cap (N : ℕ) {r : ℕ} (hr : 0 < r) (x : ℝ) :
    circleGeometricBound N x ≤
      distanceBinCap N r (signedDistanceBin (2 * (r : ℝ)) (x - (round x : ℝ))).2 := by
  let j := (signedDistanceBin (2 * (r : ℝ)) (x - (round x : ℝ))).2
  change circleGeometricBound N x ≤ distanceBinCap N r j
  by_cases hj : j = 0
  · rw [distanceBinCap, if_pos hj]
    unfold circleGeometricBound
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  · have hj0 : (0 : ℝ) < j := by exact_mod_cast (Nat.pos_of_ne_zero hj)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hfloor : (j : ℝ) ≤ 2 * (r : ℝ) * ‖(x : UnitAddCircle)‖ := by
      rw [UnitAddCircle.norm_eq]
      exact Nat.floor_le (by positivity)
    have hd : 0 < ‖(x : UnitAddCircle)‖ := by nlinarith
    rw [distanceBinCap, if_neg hj, circleGeometricBound, if_neg (norm_pos_iff.mp hd)]
    apply (min_le_right _ _).trans
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * ‖(x : UnitAddCircle)‖) hj0).mpr
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_geometric_finite_sum_le {ι : Type*} (S : Finset ι) (θ : ι → ℝ)
    (N : ℕ) {r : ℕ} (hr : 0 < r)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      1 / (2 * (r : ℝ)) ≤ ‖((θ i - θ j : ℝ) : UnitAddCircle)‖) :
    (∑ i ∈ S, circleGeometricBound N (θ i)) ≤
      2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r) := by
  classical
  let key := fun i => signedDistanceBin (2 * (r : ℝ)) (θ i - (round (θ i) : ℝ))
  let W : Bool × ℕ → ℝ := fun b => distanceBinCap N r b.2
  have hi : Set.InjOn key S := centered_circle_distance_bin_injOn S θ (by positivity) hsep
  have hs : S.image key ⊆ Finset.univ ×ˢ Finset.range (r + 1) := by
    intro b hb
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hb
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact Nat.lt_succ_of_le (centered_circle_bin_le r (θ i))
  calc
    _ ≤ ∑ i ∈ S, W (key i) :=
      Finset.sum_le_sum (fun i hiS => circle_geometric_le_distance_bin_cap N hr (θ i))
    _ = ∑ b ∈ S.image key, W b := (Finset.sum_image hi).symm
    _ ≤ ∑ b ∈ Finset.univ ×ˢ Finset.range (r + 1), W b :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun b hb hn => distance_bin_cap_nonneg N r b.2)
    _ = 2 * ((N : ℝ) + (r : ℝ) * (harmonic r : ℝ)) := by
      rw [Finset.sum_product]
      simp only [W, distance_bin_cap_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ _ := by
      have hh := harmonic_le_one_add_log r
      have hr0 : (0 : ℝ) ≤ r := by positivity
      nlinarith
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRoughSlot (c L : ℝ) (r jStar : ℕ) (hr : 0 < r)
    (hj : jStar ∈ candidateQIndices c L) : (candidateQIndices c L) × Fin r :=
  (⟨jStar, hj⟩, ⟨0, hr⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_choices_eq_single_rough (c L : ℝ) (r jStar : ℕ) (hr : 0 < r)
    (hj : jStar ∈ candidateQIndices c L) :
    candidateQSlotChoices c L r jStar =
      fun slot => if slot = candidateRoughSlot c L r jStar hr hj then candidateRoughBand c L jStar
        else candidateQBand (c * L) slot.1.val := by
  funext slot
  have hiff : (slot.1.val = jStar ∧ slot.2.val = 0) ↔
      slot = candidateRoughSlot c L r jStar hr hj := by
    constructor
    · intro h
      exact Prod.ext (Subtype.ext h.1) (Fin.ext h.2)
    · intro h
      subst slot
      exact ⟨rfl, rfl⟩
  simp only [candidateQSlotChoices, hiff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_choices_eq_pure {c L : ℝ} {r jStar : ℕ}
    (hj : jStar ∉ candidateQIndices c L) :
    candidateQSlotChoices c L r jStar =
      fun slot => candidateQBand (c * L) slot.1.val := by
  funext slot
  have hnot : ¬(slot.1.val = jStar ∧ slot.2.val = 0) := by
    intro h
    exact hj (h.1 ▸ slot.1.property)
  exact if_neg hnot
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_group_disjoint {c L : ℝ} (hcL : 0 ≤ c * L) :
    Pairwise (fun i j : candidateQIndices c L =>
      Disjoint (candidateQBand (c * L) i.val) (candidateQBand (c * L) j.val)) := by
  have hpair : Pairwise (fun i j : ℕ =>
      Disjoint (candidateQBand (c * L) i) (candidateQBand (c * L) j)) :=
    pairwise_disjoint_dyadicPrimeBand hcL (by norm_num) (by norm_num)
  intro i j hij
  exact hpair (fun h => hij (Subtype.ext h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_weight_le_one_of_rough_absent {c L : ℝ} {r jStar : ℕ}
    (hcL : 0 ≤ c * L) (hj : jStar ∉ candidateQIndices c L) (n : ℕ) :
    candidateQWeight c L r jStar n ≤ 1 := by
  rw [candidateQWeight, candidate_Q_choices_eq_pure hj]
  simpa only [Fintype.card_coe] using
    grouped_prime_slot_weight_le_one
      (fun j : candidateQIndices c L => candidateQBand (c * L) j.val) r
      (fun _ _ hp => (mem_filter.mp hp).2) (candidate_Q_group_disjoint hcL) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidateQBand_nonempty {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ j ∈ candidateQIndices c L, (candidateQBand (c * L) j).Nonempty := by
  obtain ⟨v, V, hv, _, hband⟩ := exists_candidateQBands_bounds hc
  filter_upwards [hband] with L hL
  intro j hj
  by_contra hempty
  have hm := (hL.2.2 j hj).2.2.1
  rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hm
  linarith
end
section
open Finset Classical
section
variable {K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : K → G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ)
end
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_product_character_factor {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (c : ℕ) (v : ℝ) :
    (∑ p ∈ S, (1 / (v * (p : ℝ))) • χ ((c * p : ℕ) : ZMod q)) =
      (1 / v : ℝ) • (χ (c : ZMod q) * ∑ p ∈ S, (1 / (p : ℝ)) • χ (p : ZMod q)) := by
  rw [Finset.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Nat.cast_mul, map_mul, Complex.real_smul,
    Complex.ofReal_mul, one_div, mul_inv_rev]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_product_mixture_bound {X : Type*} [Fintype X] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (S : X → Finset ℕ) (c : X → ℕ)
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x ≤ 1)
    {v B : ℝ} (hv : 0 < v) (hB : 0 ≤ B)
    (hinner : ∀ x, ‖∑ p ∈ S x, (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤ B) :
    ‖∑ x, (μ x : ℂ) * ∑ p ∈ S x,
      (1 / (v * (p : ℝ))) • χ ((c x * p : ℕ) : ZMod q)‖ ≤ B / v := by
  have hlocal (x : X) : ‖∑ p ∈ S x,
      (1 / (v * (p : ℝ))) • χ ((c x * p : ℕ) : ZMod q)‖ ≤ B / v := by
    rw [prime_band_product_character_factor, norm_smul, norm_mul,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hv)]
    calc
      _ ≤ (1 / v) * (1 * B) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (χ.norm_le_one _) (hinner x) (norm_nonneg _) (by norm_num))
          (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ x, ‖(μ x : ℂ) * ∑ p ∈ S x,
        (1 / (v * (p : ℝ))) • χ ((c x * p : ℕ) : ZMod q)‖ := norm_sum_le _ _
    _ = ∑ x, μ x * ‖∑ p ∈ S x,
        (1 / (v * (p : ℝ))) • χ ((c x * p : ℕ) : ZMod q)‖ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ x)]
    _ ≤ ∑ x, μ x * (B / v) := Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left (hlocal x) (hμ x))
    _ = (∑ x, μ x) * (B / v) := (Finset.sum_mul _ _ _).symm
    _ ≤ B / v := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hmass (div_nonneg hB hv.le)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupRawVisit {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (L : PhysicalMarkLists P J ell) (g : G) (β : ↥(P g) → ℝ)
    (η V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ) :
    GlobalBirthRawStep (R := fun p : ↥(P g) => ZMod p.val)
      (physicalGroupPhaseActivity L g) (physicalGroupPhaseActivity L g) :=
  .visit (fun _ => 0) β η V ρ hV cap
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupBareRawEdge {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (aux : PhysicalAuxLabels P C) (k : ℤ) (L R : PhysicalMarkLists P J ell) (n : ℤ)
    (hlist : physicalListAdmissible C aux L R)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hcompat : ∀ g s t, (L g s).val = (R g t).val →
      ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ))
    (g : G) (hk : ∀ s, ¬ ((L g s).val : ℤ) ∣ k)
    (β : ↥(P g) → ℝ) (ρ V : ℝ) (cap : ℕ) :
    GlobalBirthRawStep (R := fun p : ↥(P g) => ZMod p.val)
      (physicalGroupPhaseActivity L g) (physicalGroupPhaseActivity R g) :=
  .edge (physicalGroupPhaseDelta n (n + k * (physicalD C L aux : ℤ)) g)
    (physical_group_phase_shared_delta_zero_of_common_marks L R n
      (n + k * (physicalD C L aux : ℤ)) g (by
        intro s t he
        simpa only [add_sub_cancel_left] using hcompat g s t he))
    (physicalGroupUnsharedEmbedding C L g)
    (physicalGroupUnsharedEmbedding C R g)
    (physical_group_phase_images_of_bare C aux k L R hlist hP hdis hcompat g hk).1
    (physical_group_phase_images_of_bare C aux k L R hlist hP hdis hcompat g hk).2
    β ρ V cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_bare_raw_edge_row {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (aux : PhysicalAuxLabels P C) (k : ℤ) (L R : PhysicalMarkLists P J ell) (n : ℤ)
    (hlist : physicalListAdmissible C aux L R)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hcompat : ∀ g s t, (L g s).val = (R g t).val →
      ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ))
    (g : G) (hk : ∀ s, ¬ ((L g s).val : ℤ) ∣ k)
    (β : ↥(P g) → ℝ) (ρ V : ℝ) (cap : ℕ)
    (F : Finset ↥(P g) → FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val) → ℂ)
    (H : Finset ↥(P g)) (q : FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val)) :
    globalBirthRawStepRow
      (physicalGroupBareRawEdge C aux k L R n hlist hP hdis hcompat g hk β ρ V cap) F H q =
      globalBirthEdgeRawRow (physicalGroupUnsharedEmbedding C L g)
        (physicalGroupUnsharedEmbedding C R g)
        (physicalGroupPhaseDelta n (n + k * (physicalD C L aux : ℤ)) g)
        H q.2
        (globalBirthRawHitIndices
          (physicalGroupPhaseDelta n (n + k * (physicalD C L aux : ℤ)) g) q)
        β ρ V cap F := rfl
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanHybridPatternCoreAction {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell : ℕ} {N : G → ℕ}
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (C : I → G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ)
    (p : FixedOrderedMemoryLabels Pb N)
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : RepeatedBigLists Pb J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ)
    (source : RepeatedBigLists Pb J ell) (r : PhysicalResidues Ps × FixedOrderedResidues p) : ℂ :=
  ∑ i, cleanHybridCoreAction Vb b (C i) ζ θ k p (K i) d f source r
section
variable
  {I S G : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : Fintype S]
  [sharedInstance3 : Fintype G]
  {Ps : S → Finset ℕ}
  {Pb : G → Finset ℕ}
  {J ell : ℕ}
  {N : G → ℕ}
  (Vb : G → ℝ)
  (b : ∀ g, Pb g → ℝ)
  (C : I → G → Finset (Fin J))
  (ζ θ : ℝ)
  (k : ℤ)
  (p : FixedOrderedMemoryLabels Pb N)
include I S G sharedInstance1 sharedInstance2 sharedInstance3 Ps Pb J ell N Vb b C ζ θ k p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_hybrid_pattern_core_translated
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : RepeatedBigLists Pb J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ) :
    cleanHybridPatternCoreAction Vb b C ζ θ k p K d f =
      cleanTranslatedSumOperator
        (fun a : (i : I) × PhysicalAuxLabels Pb (C i) =>
          cleanHybridCoreCoefficient Vb b (C a.1) ζ θ k (K a.1) d a.2)
        (fun a source _ => cleanHybridResidueDirection p (cleanHybridStep k (C a.1) source a.2 d)) f := by
  funext source r
  simp only [cleanHybridPatternCoreAction, cleanHybridCoreAction, cleanTranslatedSumOperator,
    cleanTranslatedOperator, Fintype.sum_sigma, clean_hybrid_residue_translation]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_hybrid_pattern_block_real_frequency
    [∀ q : PhysicalPrime Ps, NeZero q.2.val] [∀ g j, NeZero (p g j).val]
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (χ : AddChar (PhysicalResidues Ps × FixedOrderedResidues p) ℂ) :
    ∃ Θ : ℝ, ∀ (v : RepeatedBigLists Pb J ell → ℂ) source,
      cleanFourierSumBlock
        (fun a : (i : I) × PhysicalAuxLabels Pb (C i) =>
          cleanHybridCoreCoefficient Vb b (C a.1) ζ θ k (K a.1) d a.2)
        (fun a source _ => cleanHybridResidueDirection p (cleanHybridStep k (C a.1) source a.2 d))
        χ v source = physicalPhase ζ (physicalSharedProduct d) *
          ∑ target, (∑ i, ∑ aux, repeatedBigKernel Vb b (C i) ζ (K i) aux source target *
            physicalReturnPhase Θ (repeatedBigD (C i) source aux)) * v target := by
  obtain ⟨Θ, hΘ⟩ := exists_physical_character_return_frequency χ
    (cleanHybridResidueDirection (Ps := Ps) p) θ (k * (physicalSharedProduct d : ℤ))
  refine ⟨Θ, ?_⟩
  intro v source
  rw [clean_fourier_sum_block_matrix, mul_sum]
  apply sum_congr rfl
  intro target ht
  rw [← mul_assoc]
  congr 1
  rw [Fintype.sum_sigma, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro aux ha
  have hstep : cleanHybridStep k (C i) source aux d =
      (k * (physicalSharedProduct d : ℤ)) * (repeatedBigD (C i) source aux : ℤ) := by
    unfold cleanHybridStep
    ring
  unfold cleanHybridCoreCoefficient
  rw [hstep]
  have h := hΘ (repeatedBigD (C i) source aux : ℤ)
  calc
    _ = physicalPhase ζ (physicalSharedProduct d) *
        (repeatedBigKernel Vb b (C i) ζ (K i) aux source target *
          (χ (cleanHybridResidueDirection p
            ((k * (physicalSharedProduct d : ℤ)) * (repeatedBigD (C i) source aux : ℤ))) *
            physicalReturnPhase θ
              ((k * (physicalSharedProduct d : ℤ)) * (repeatedBigD (C i) source aux : ℤ)))) := by ring
    _ = _ := by rw [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_hybrid_pattern_projected_norm_le
    [∀ q : PhysicalPrime Ps, NeZero q.2.val] [∀ g j, NeZero (p g j).val]
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J) (w : RepeatedBigLists Pb J ell → ℝ) (hw : ∀ x, 0 ≤ w x)
    (Proj : (RepeatedBigLists Pb J ell → ℂ) →ₗ[ℂ] (RepeatedBigLists Pb J ell → ℂ))
    (U : Submodule ℂ (RepeatedBigLists Pb J ell → ℂ)) (hProjU : ∀ v, Proj v ∈ U)
    (hProj : ∀ v, cleanActiveNorm w (Proj v) ≤ cleanActiveNorm w v)
    (M : ℝ) (hM : 0 ≤ M)
    (hblock : ∀ (Θ : ℝ) (v : RepeatedBigLists Pb J ell → ℂ), v ∈ U →
      cleanActiveNorm w (Proj (fun source => ∑ target,
        (∑ i, ∑ aux, repeatedBigKernel Vb b (C i) ζ (K i) aux source target *
          physicalReturnPhase Θ (repeatedBigD (C i) source aux)) * v target)) ≤
        M * cleanActiveNorm w v)
    (f : RepeatedBigLists Pb J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ) :
    cleanWeightedNorm w (cleanActiveMap Proj
        (cleanHybridPatternCoreAction Vb b C ζ θ k p K d (cleanActiveMap Proj f))) ≤
      M * cleanWeightedNorm w f := by
  rw [clean_hybrid_pattern_core_translated]
  change cleanWeightedNorm w (cleanProjectedTranslatedSum Proj _ _ f) ≤ _
  apply clean_projected_translated_norm_le Proj w hw U hProjU hProj _ _ M hM _ f
  intro χ v hv
  obtain ⟨Θ, hΘ⟩ := clean_hybrid_pattern_block_real_frequency Vb b C ζ θ k p K d χ
  have he : cleanFourierSumBlock
      (fun a : (i : I) × PhysicalAuxLabels Pb (C i) =>
        cleanHybridCoreCoefficient Vb b (C a.1) ζ θ k (K a.1) d a.2)
      (fun a source _ => cleanHybridResidueDirection p (cleanHybridStep k (C a.1) source a.2 d)) χ v =
      physicalPhase ζ (physicalSharedProduct d) • (fun source => ∑ target,
        (∑ i, ∑ aux, repeatedBigKernel Vb b (C i) ζ (K i) aux source target *
          physicalReturnPhase Θ (repeatedBigD (C i) source aux)) * v target) := by
    funext source
    exact hΘ v source
  rw [he, map_smul]
  simpa only [cleanActiveNorm, Pi.smul_apply, smul_eq_mul, norm_mul, physical_phase_norm, one_mul]
    using hblock Θ v hv
end
end
section
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_phase_interval_row_sum_le {ι : Type*} (S : Finset ι)
    (t : ι → ℤ) (hinj : Set.InjOn t S) (A : ℤ) (V N : ℕ)
    (ht : ∀ i ∈ S, A ≤ t i ∧ t i ≤ A + (V : ℤ))
    {u : ℤ} {r : ℕ} (hr : 2 ≤ r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) (base : ℝ) :
    (∑ i ∈ S, circleGeometricBound N (((u : ℝ) / r + β) * t i - base)) ≤
      (1 + 3 * (V : ℝ) / r) *
        (2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r)) := by
  classical
  let H : ℕ := r / 2
  let B : ℝ := 2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r)
  have hH : 0 < H := half_integer_block_pos hr
  have hHZ : (0 : ℤ) < H := by exact_mod_cast hH
  have hr0 : 0 < r := by omega
  have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hfiber : ∀ j : ℤ,
      (∑ i ∈ S with (t i - A) / (H : ℤ) = j,
        circleGeometricBound N (((u : ℝ) / r + β) * t i - base)) ≤ B := by
    intro j
    apply circle_geometric_finite_sum_le _ _ N hr0
    intro i hi k hk hik
    obtain ⟨hiS, hiB⟩ := Finset.mem_filter.mp hi
    obtain ⟨hkS, hkB⟩ := Finset.mem_filter.mp hk
    have hsmall := same_positive_ediv_abs_sub_lt hHZ (hiB.trans hkB.symm)
    have heZ : (t i - A) - (t k - A) = t i - t k := by ring
    rw [heZ] at hsmall
    have hsmallR : |((t i - t k : ℤ) : ℝ)| < (H : ℝ) := by exact_mod_cast hsmall
    have hsize : |((t i - t k : ℤ) : ℝ)| ≤ (r : ℝ) / 2 :=
      hsmallR.le.trans (half_integer_block_comparison hr).2
    have hne : t i - t k ≠ 0 := by
      intro he
      exact hik (hinj hiS hkS (sub_eq_zero.mp he))
    have hs := coprime_rational_phase_separation hr0 hcop hne hβ hsize
    have he : (((u : ℝ) / r + β) * t i - base) -
        (((u : ℝ) / r + β) * t k - base) =
          ((u : ℝ) / r + β) * ((t i - t k : ℤ) : ℝ) := by
      push_cast
      ring
    rw [he]
    exact hs
  have hcard : ((S.image (fun i => (t i - A) / (H : ℤ))).card : ℝ) ≤
      1 + 3 * (V : ℝ) / r := by
    have hh : ((S.image (fun i => (t i - A) / (H : ℤ))).card : ℝ) ≤
        ((V / H + 1 : ℕ) : ℝ) := by
      exact_mod_cast shifted_integer_block_image_card_le S t A V hH ht
    exact hh.trans (half_integer_block_count_le hr V)
  rw [← sum_integerBlock_fibers S (fun i => t i - A) (H : ℤ)
    (fun i => circleGeometricBound N (((u : ℝ) / r + β) * t i - base))]
  calc
    _ ≤ ∑ _j ∈ S.image (fun i => (t i - A) / (H : ℤ)), B :=
      Finset.sum_le_sum (fun j hj => hfiber j)
    _ = ((S.image (fun i => (t i - A) / (H : ℤ))).card : ℝ) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem circle_geometric_bound_le_length (N : ℕ) (x : ℝ) :
    circleGeometricBound N x ≤ (N : ℝ) := by
  unfold circleGeometricBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
section
variable
  {ι : Type*}
  (S : Finset ι)
  (t : ι → ℤ)
  (hinj : Set.InjOn t S)
  (A : ℤ)
  (V N : ℕ)
  (ht : ∀ i ∈ S, A ≤ t i ∧ t i ≤ A + (V : ℤ))
include ι S t hinj A V N ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_interval_trivial_circle_row  (θ : ι → ℝ) :
    (∑ i ∈ S, circleGeometricBound N (θ i)) ≤ ((V : ℝ) + 1) * N := by
  calc
    _ ≤ ∑ _i ∈ S, (N : ℝ) :=
      Finset.sum_le_sum (fun i hi => circle_geometric_bound_le_length N (θ i))
    _ = (S.card : ℝ) * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast integer_interval_injOn_card_le S t hinj A V ht) (by positivity)
end
end
end Bounty
end
