import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part020


namespace Port322
section Source192
section
noncomputable section
open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors
namespace OAI.NumberTheory.Transcendence.Arith
universe uK uL uM
variable {K : Type uK} [Field K] [NumberField K] {ι : Type*}
namespace Place
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma completionProperSpace (v : Place K) : letI := @Place.completionNormedField.{uK}; ProperSpace v.Completion := by
  cases v with
  | inf w => exact Infinity.proper w
  | fin w =>
    have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
    exact PPlace.proper (⟨w,rfl⟩ : PPlace K w.resPrime.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  have h := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i) := (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i : Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i : DenseRange (f i) := by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma denseRange_algebraMap_pi {v : ι → Place K} (hv : Injective v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩ := isOpen_pi_iff.mp hs y hy
  have ho : IsOpen (Set.univ.pi fun i : I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩ := (denseRange_finite (v := fun i : I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i, fun i _ => (h i i.property).2⟩
  exact ⟨_, hle (fun i hi => hx (i := ⟨i,hi⟩) trivial), x, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma denseRange_diagonal (K : Type uK) [Field K] [NumberField K] :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    DenseRange (algebraMap K ((v : Place K) → v.Completion)) :=
  denseRange_algebraMap_pi injective_id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma weak_approx {v : ι → Place K} (hv : Injective v) {s : Set ι} (hs : s.Finite)
    (a : (i : ι) → (v i).Completion) {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    ∃ x : K, ∀ i ∈ s, ‖algebraMap K _ x - a i‖ < ε i := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  have ho : IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩ := (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a, fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x, fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi
end Place
namespace FinPlace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integral_cutoff {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ b : 𝓞 K, (∀ v ∈ s, v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s, v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [e, hv] using hb v (Or.inl hv)
  · by_cases h : 1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e, hv] using (hb v (Or.inr h)).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma strong_approx (a : (v : FinPlace K) → v.place.Completion)
    (ha : letI := @Place.completionNormedField.{uK}; ∀ᶠ v in cofinite, ‖a v‖ ≤ 1)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    ∃ x : K, ∀ v, ‖algebraMap K _ x - a v‖ ≤ R v := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _jK := @Place.completionUltraFin.{uK}
  let s := {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs : s.Finite := eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩ := Place.weak_approx (v := fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε := R) (fun v _ => hR v)
  let d v := R v / max 1 (v.abv x)
  have hd (v) : 0 < d v := div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd' : ∀ᶠ v in cofinite, 1 ≤ d v := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x), hR'] with v hv hv'
    simpa [d, max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩ := integral_cutoff hs (ε := d) (fun v _ => hd v) hd hd'
  refine ⟨b * x, fun v => ?_⟩
  have h {y} (hy : v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v := by
    rw [Place.norm_algebraMap, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv : v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring, map_add, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s, Set.mem_ofPred_eq, not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma approx_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    ∃ x : K, (∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v) ∧
      ∀ v ∉ s, v.abv x ≤ 1 := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let R v := if v ∈ s then ε v / 2 else 1
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · simpa [R,hv] using hε v hv
    · simp [R,hv]
  obtain ⟨x,hx⟩ := strong_approx (fun v => if v ∈ s then a v else 0)
    (by filter_upwards [hs'] with v hv; simp [hv])
    hR (by filter_upwards [hs'] with v hv; simp [R,hv])
  refine ⟨x, fun v hv => ?_, fun v hv => ?_⟩
  · exact lt_of_le_of_lt (by simpa [R,hv] using hx v) (half_lt_self (hε v hv))
  · simpa [R,hv,Place.norm_algebraMap,place_eq,Place.abv_fin] using hx v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma approx_integer_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion) (ha : letI := @Place.completionNormedField.{uK}; ∀ v ∈ s, ‖a v‖ ≤ 1)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    ∃ x : 𝓞 K, ∀ v ∈ s, ‖algebraMap K _ (x:K) - a v‖ < ε v := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _jK := @Place.completionUltraFin.{uK}
  obtain ⟨x,hx,hx'⟩ := approx_set hs a (ε := fun v => min 1 (ε v))
    (fun v hv => lt_min zero_lt_one (hε v hv))
  have hi : IsIntegral ℤ x := by
    rw [isIntegral_iff]
    intro v
    by_cases hv : v ∈ s
    · have h := IsUltrametricDist.norm_add_le_max
        (algebraMap K v.place.Completion x - a v) (a v)
      rw [sub_add_cancel, Place.norm_algebraMap] at h
      exact h.trans (max_le ((hx v hv).le.trans (min_le_left _ _)) (ha v hv))
    · exact hx' v hv
  exact ⟨⟨x,hi⟩, fun v hv => (hx v hv).trans_le (min_le_right _ _)⟩
variable (v : FinPlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma approx_integer (a : v.place.Completion) (ha : letI := @Place.completionNormedField.{uK}; ‖a‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    ∃ x : 𝓞 K, ‖algebraMap K _ (x:K) - a‖ < ε := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  obtain ⟨x,hx⟩ := approx_integer_set (Set.finite_singleton v) (Pi.single v a)
    (by simpa) (ε := fun _ => ε) (fun _ _ => hε)
  exact ⟨x, by simpa using hx v rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_abv_eq_norm (a : v.place.Completion) : letI := @Place.completionNormedField.{uK}; ∃ x, v.abv x = ‖a‖ := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _jK := @Place.completionUltraFin.{uK}
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨x,hx⟩ := v.place.denseRange_algebraMap.exists_dist_lt a (norm_pos_iff.mpr ha)
  rw [dist_comm, dist_eq_norm] at hx
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne
  rw [sub_add_cancel, Place.norm_algebraMap, max_eq_right hx.le] at e
  exact ⟨x,e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_eq_step {a : v.place.Completion} (ha : letI := @Place.completionNormedField.{uK}; a ≠ 0) :
    letI := @Place.completionNormedField.{uK}
    ∃ n : ℤ, ‖a‖ = v.step ^ n := by
  let _nK := @Place.completionNormedField.{uK}
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  have hx0 : x ≠ 0 := v.abv.pos_iff.mp (by rw [hx]; exact norm_pos_iff.mpr ha)
  exact ⟨_, hx.symm.trans (v.abv_eq_step hx0)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_lt_step_iff (a : v.place.Completion) : letI := @Place.completionNormedField.{uK}; ‖a‖ < v.step ↔ ‖a‖ ≤ 1 := by
  let _nK := @Place.completionNormedField.{uK}
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  rw [← hx, abv_lt_step_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_norm_eq_step_zpow (n : ℤ) : letI := @Place.completionNormedField.{uK}; ∃ a : v.place.Completion, ‖a‖ = v.step ^ n := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  obtain ⟨x,hx⟩ := v.exists_abv_eq_step_zpow n
  exact ⟨algebraMap K _ x, by simpa [Place.norm_algebraMap,place_eq,Place.abv_fin] using hx⟩
end FinPlace
open FractionalIdeal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FracIdeal (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K
variable {I J : FracIdeal K}
namespace FinPlace
variable (v : FinPlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def radius : FracIdeal K →*₀ ℝ where
  toFun I := if I = 0 then 0 else v.step ^ (- count K v I)
  map_zero' := ite_eq_left rfl
  map_one' := by rw [ite_eq_right one_ne_zero, count_one, neg_zero, zpow_zero]
  map_mul' I J := by
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    rcases eq_or_ne J 0 with rfl | hJ
    · simp
    rw [ite_eq_right (mul_ne_zero hI hJ), ite_eq_right hI, ite_eq_right hJ, count_mul K v hI hJ,
      neg_add, zpow_add₀ v.step_pos.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_radius (hI : I ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, v.radius I = 1 := by
  filter_upwards [finite_factors I] with v hv
  rw [radius_eq _ hI, hv, neg_zero, zpow_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_le_radius {x : K} (hx : x ∈ I) : v.abv x ≤ v.radius I := by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_iff_radius_le : I ≤ J ↔ ∀ v : FinPlace K, v.radius I ≤ v.radius J := by
  refine ⟨fun h v => v.radius_mono h, fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ : J ≠ 0 := by
    rintro rfl
    let _nonempty := @PPlace.hasPlace.{uK}
    let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle : I * J⁻¹ ≤ 1 by
    simpa [mul_assoc, inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi : IsIntegral ℤ x := (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_iff_le_radius {x : K} : x ∈ I ↔ ∀ v : FinPlace K, v.abv x ≤ v.radius I := by
  rw [← spanSingleton_le_iff_mem, le_iff_radius_le]
  simp [radius_span]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma approx_fracIdeal (hI : I ≠ 0) (a : (v : FinPlace K) → v.place.Completion)
    (ha : letI := @Place.completionNormedField.{uK}; ∀ v, ‖a v‖ ≤ v.radius I) {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    ∃ x ∈ I, ∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _jK := @Place.completionUltraFin.{uK}
  let R v := if v ∈ s then min (ε v / 2) (v.radius I) else v.radius I
  have ha' : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1 :=
    (eventually_radius hI).mono fun v hv => (ha v).trans hv.le
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · exact (lt_min (half_pos (hε v hv)) (v.radius_pos hI)).trans_le (ite_eq_left hv).symm.le
    · exact (v.radius_pos hI).trans_le (ite_eq_right hv).symm.le
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  obtain ⟨x,hx⟩ := strong_approx a ha' hR (by
    filter_upwards [hs', eventually_radius hI] with v hv e; simp [R,hv,e])
  refine ⟨x, mem_iff_le_radius.mpr fun v => ?_, fun v hv => ?_⟩
  · have h := IsUltrametricDist.norm_add_le_max (algebraMap K _ x - a v) (a v)
    rw [sub_add_cancel, Place.norm_algebraMap] at h
    exact h.trans (max_le ((hx v).trans (by unfold R; split <;> simp)) (ha v))
  · have h := hx v
    simp [R,hv] at h
    exact h.1.trans_lt (half_lt_self (hε v hv))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_abv_eq_radius (I : FracIdeal K) : ∃ x ∈ I, v.abv x = v.radius I := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _jK := @Place.completionUltraFin.{uK}
  rcases eq_or_ne I 0 with rfl | hI
  · exact ⟨0, by simp, by simp⟩
  choose a ha using (fun w : FinPlace K =>
    show ∃ y : w.place.Completion, ‖y‖ = w.radius I by
      rw [radius_eq _ hI]
      exact w.exists_norm_eq_step_zpow _)
  obtain ⟨x,hx,h⟩ := approx_fracIdeal hI a (fun w => (ha w).le) (Set.finite_singleton v)
    (ε := fun w => w.radius I) (fun w _ => w.radius_pos hI)
  have hlt : ‖algebraMap K _ x - a v‖ < ‖a v‖ := (h v rfl).trans_le (ha v).ge
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, ha, Place.norm_algebraMap] at e
  exact ⟨x,hx,e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def floorLog (r : ℝ) : ℤ := ⌊r / Real.log v.step⌋
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma floorLog_zero : v.floorLog 0 = 0 := by simp [floorLog]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_floorLog_iff (r : ℝ) (n : ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r := by
  rw [floorLog, Int.le_floor, le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _), Real.log_zpow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_floorLog_le (r : ℝ) : v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exp_lt_step_floorLog_mul (r : ℝ) :
    Real.exp r < v.step ^ (v.floorLog r) * v.step := by
  rw [← zpow_add_one₀ v.step_pos.ne', ← not_le, ← le_floorLog_iff]
  exact not_le_of_gt (lt_add_one _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_step_floorLog_iff (r : ℝ) (x : K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg, (zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx, zpow_le_zpow_iff_right₀ v.one_lt_step, le_floorLog_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_floorLog_eq {r : ℝ} (h : ∃ x, v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r := by
  obtain ⟨x,hx⟩ := h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def idealOfBox (R : FinPlace K → ℝ) : FracIdeal K :=
  ∏ᶠ w : FinPlace K, (w.asIdeal : FracIdeal K) ^ (- w.floorLog (R w))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma idealOfBox_ne_zero (R : FinPlace K → ℝ) : idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))
variable {R : FinPlace K → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma count_idealOfBox (hR : HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v) := by
  refine count_finprod K v (fun w : FinPlace K => - w.floorLog (R w)) ?_
  have h : ∀ᶠ w in cofinite, R w = 0 := eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw, floorLog_zero, neg_zero])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma radius_idealOfBox (hR : HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v) := by
  rw [radius_eq v (idealOfBox_ne_zero R), count_idealOfBox v hR, neg_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_idealOfBox (hR : HasFiniteSupport R) (x : K) :
    x ∈ idealOfBox R ↔ ∀ v : FinPlace K, v.abv x ≤ Real.exp (R v) := by
  simp_rw [mem_iff_le_radius, radius_idealOfBox _ hR, le_step_floorLog_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_fracIdeal (hR : HasFiniteSupport R)
    (hex : ∀ w : FinPlace K, ∃ x, w.abv x = Real.exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w : FinPlace K, w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R), fun x => (mem_idealOfBox hR x).mp, ?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR, w.step_floorLog_eq (hex w), Real.log_exp]
end FinPlace
variable {L : Type uL} {M : Type uM} [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
variable {u : Place M} {v : Place K} {w : Place L}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w := by
  subst v
  exact ext (by simp [abv_comap])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_ringHom_ext {E : Type*} [Semiring E] [TopologicalSpace E] [T2Space E]
    {f g : letI := @Place.completionNormedField.{uK}; v.Completion →+* E} (hf : letI := @Place.completionNormedField.{uK}; Continuous f) (hg : letI := @Place.completionNormedField.{uK}; Continuous g)
    (h : letI := @Place.completionNormedField.{uK}; letI := @Place.completionAlgebra.{uK}; ∀ x : K, f (algebraMap K _ x) = g (algebraMap K _ x)) : f = g :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  DFunLike.coe_injective (v.denseRange_algebraMap.equalizer hf hg (funext h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (i : K →+* L) (h : w.comap i = v) : letI := @Place.completionNormedField.{uK}; letI := @Place.completionNormedField.{uL}; v.Completion →+* w.Completion :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionAlgebra.{uL}
  letI := @Place.completionCompleteSpace.{uL}
  v.extend ((algebraMap L _).comp i) (by subst v; simp [norm_algebraMap, abv_comap])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := @Place.completionAlgebra.{uL}
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionAlgebra.{uL}
  letI := @Place.completionCompleteSpace.{uL}
  v.extend_apply _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_isometry (i : K →+* L) (h : w.comap i = v) : letI := @Place.completionNormedField.{uK}; letI := @Place.completionNormedField.{uL}; Isometry (map i h) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionAlgebra.{uL}
  letI := @Place.completionCompleteSpace.{uL}
  v.extend_isometry _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    ‖map i h x‖ = ‖x‖ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionAlgebra.{uL}
  letI := @Place.completionCompleteSpace.{uL}
  v.norm_extend ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_map (i : K →+* L) (h : w.comap i = v) : letI := @Place.completionNormedField.{uK}; letI := @Place.completionNormedField.{uL}; Continuous (map i h) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  (map_isometry i h).continuous
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_id (v : Place K) :
    letI := @Place.completionNormedField.{uK}
    map (RingHom.id K) v.comap_id = RingHom.id _ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  continuous_ringHom_ext (continuous_map _ _) continuous_id (by simp [map_algebraMap])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := @Place.completionNormedField.{uM}
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionAlgebra.{uL}
  letI := @Place.completionNormedField.{uM}
  letI := @Place.completionAlgebra.{uM}
  continuous_ringHom_ext (continuous_map _ _)
    ((continuous_map j h').comp (continuous_map i h)) (by simp [map_algebraMap])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_comp_apply (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) (x) :
    map (j.comp i) (comap_comp_eq h h') x = map j h' (map i h x) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionNormedField.{uM}
  RingHom.congr_fun (map_comp i j h h') _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_symm_apply_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    map e.symm.toRingHom (comap_symm_eq e h) (map e.toRingHom h x) = x := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let _aL := @Place.completionAlgebra.{uL}
  refine v.denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_map _ _).comp (continuous_map _ _)) continuous_id
  · simp [map_algebraMap]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    v.Completion ≃+* w.Completion :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  { __ := map e.toRingHom h
    invFun := map e.symm.toRingHom (comap_symm_eq e h)
    left_inv := map_symm_apply_apply e h
    right_inv := map_symm_apply_apply e.symm (comap_symm_eq e h) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapEquiv_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mapAlgebra (i : K →+* L) (h : w.comap i = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    NormedAlgebra v.Completion w.Completion :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  { toAlgebra := (map i h).toAlgebra
    norm_smul_le x y := by
      change ‖map i h x * y‖ ≤ _
      rw [norm_mul, norm_map] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapAlgebra_finite (i : K →+* L) (h : w.comap i = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := mapAlgebra i h
    FiniteDimensional v.Completion w.Completion := by
  let _nK := @Place.completionNormedField.{uK}
  let _tK := @Place.completionNontriviallyNormedField.{uK}
  let _cK := @Place.completionCompleteSpace.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let _mL := @Place.completionProperSpace.{uL}
  let := mapAlgebra i h
  exact FiniteDimensional.of_locallyCompactSpace _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_commutes_of_dense {F : Type*} [NormedField F] [CharZero F]
    [hv : letI := @Place.completionNormedField.{uK}; NormedAlgebra F v.Completion] [hw : letI := @Place.completionNormedField.{uL}; NormedAlgebra F w.Completion]
    (hd : DenseRange ((↑) : ℚ → F))
    (i : K →+* L) (h : w.comap i = v) (y : F) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    map i h (algebraMap F _ y) = algebraMap F _ y := by
  let _nK := @Place.completionNormedField.{uK}
  let _zK := @Place.completionCharZero.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let _zL := @Place.completionCharZero.{uL}
  refine hd.induction_on y (isClosed_eq
    ((continuous_map _ _).comp (continuous_algebraMap ..)) (continuous_algebraMap ..)) ?_
  intro q
  rw [map_ratCast, map_ratCast, map_ratCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_commutes_real (i : K →+* L) {z : InfinitePlace K} {z' : InfinitePlace L}
    (h : (inf z').comap i = inf z) (y : ℝ) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.Infinity.completionNormedAlgebra.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := @Place.Infinity.completionNormedAlgebra.{uL}
    map i h (algebraMap ℝ _ y) = algebraMap ℝ _ y :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.Infinity.completionNormedAlgebra.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.Infinity.completionNormedAlgebra.{uL}
  map_commutes_of_dense Rat.denseRange_cast _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg_eq_mul_finrank (i : K →+* L) (h : w.comap i = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := mapAlgebra i h
    w.deg = v.deg * Module.finrank v.Completion w.Completion := by
  let _nK := @Place.completionNormedField.{uK}
  let _rK := @Place.Infinity.completionNormedAlgebra.{uK}
  let _pK := @PPlace.completionNormedAlgebra.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let _rL := @Place.Infinity.completionNormedAlgebra.{uL}
  let _pL := @PPlace.completionNormedAlgebra.{uL}
  subst v
  cases w with
  | inf z =>
    let v := inf (z.comap i)
    let := mapAlgebra (v := v) (w := inf z) i rfl
    have : IsScalarTower ℝ v.Completion (inf z).Completion :=
      IsScalarTower.of_algebraMap_eq (fun y =>
        (map_commutes_real (z' := z) (z := z.comap i) i rfl y).symm)
    change z.mult = (z.comap i).mult * Module.finrank v.Completion (inf z).Completion
    simpa only [v, Infinity.finrank] using
      (Module.finrank_mul_finrank ℝ v.Completion (inf z).Completion).symm
  | fin z =>
    let p := z.resPrime.val
    have : Fact p.Prime := ⟨z.resPrime.property⟩
    let y : PPlace L p := ⟨z,rfl⟩
    let x := y.comap i
    let := mapAlgebra (v := x.place) (w := y.place) i rfl
    have : IsScalarTower ℚ_[p] x.place.Completion y.place.Completion :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (map_commutes_of_dense (v := x.place) (w := y.place)
          (Padic.denseRange_ratCast p) i rfl a).symm)
    change y.val.deg = x.val.deg * Module.finrank x.place.Completion y.place.Completion
    simpa only [PPlace.finrank] using
      (Module.finrank_mul_finrank ℚ_[p] x.place.Completion y.place.Completion).symm
section
variable (K) [Algebra K L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev subAlgebra (w : Place L) : letI := @Place.completionNormedField.{uL}; Algebra K w.Completion :=
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionAlgebra.{uL}
  Algebra.compHom _ (algebraMap K L)
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma subAlgebra_tower (w : Place L) :
    letI := @Place.completionNormedField.{uL}
    letI := @Place.completionAlgebra.{uL}
    letI := w.subAlgebra K
    IsScalarTower K L w.Completion := by
  let _nL := @Place.completionNormedField.{uL}
  let _aL := @Place.completionAlgebra.{uL}
  let := w.subAlgebra K
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapAlgebra_tower [Algebra K L] [hkw : letI := @Place.completionNormedField.{uL}; Algebra K w.Completion]
    [ht : letI := @Place.completionNormedField.{uL}; letI := @Place.completionAlgebra.{uL}; IsScalarTower K L w.Completion] (h : w.comap (algebraMap K L) = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := @Place.completionAlgebra.{uL}
    letI := mapAlgebra _ h
    IsScalarTower K v.Completion w.Completion := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let _aL := @Place.completionAlgebra.{uL}
  let := mapAlgebra _ h
  exact IsScalarTower.of_algebraMap_eq (fun x =>
    (IsScalarTower.algebraMap_apply K L w.Completion x).trans (map_algebraMap _ h x).symm)
end Place
namespace PPlace
variable {p : ℕ}
variable {u : PPlace M p} {v : PPlace K p} {w : PPlace L p}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma place_injective : Injective (place (K := K) (p := p)) :=
  fun _ _ h => Subtype.ext (Place.fin.inj h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma place_comap (i : K →+* L) (w : PPlace L p) :
    (w.comap i).place = w.place.comap i := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_eq_iff (i : K →+* L) :
    w.comap i = v ↔ w.place.comap i = v.place :=
  place_injective.eq_iff.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_id (v : PPlace K p) : v.comap (RingHom.id K) = v :=
  (comap_eq_iff _).mpr v.place.comap_id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_comp (j : L →+* M) (i : K →+* L) (u : PPlace M p) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  place_injective (u.place.comap_comp j i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w :=
  (comap_eq_iff _).mpr (Place.comap_symm_eq e ((comap_eq_iff _).mp h))
variable [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (i : K →+* L) (h : w.comap i = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := @PPlace.completionNormedAlgebra.{uL}
    v.place.Completion →ₐ[ℚ_[p]] w.place.Completion :=
  letI := @Place.completionNormedField.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @PPlace.completionNormedAlgebra.{uL}
  { __ := Place.map i ((comap_eq_iff i).mp h)
    commutes' := Place.map_commutes_of_dense (Padic.denseRange_ratCast p) _ _ }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_apply (i : K →+* L) (h : w.comap i = v) (x) :
    map i h x = Place.map i ((comap_eq_iff i).mp h) x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := @Place.completionAlgebra.{uL}
    letI := @PPlace.completionNormedAlgebra.{uL}
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionAlgebra.{uL}
  letI := @PPlace.completionNormedAlgebra.{uL}
  Place.map_algebraMap i ((comap_eq_iff i).mp h) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) : letI := @Place.completionNormedField.{uK}; letI := @Place.completionNormedField.{uL}; ‖map i h x‖ = ‖x‖ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  Place.norm_map i ((comap_eq_iff i).mp h) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_id (v : PPlace K p) :
    letI := @Place.completionNormedField.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    map (RingHom.id K) v.comap_id = AlgHom.id _ _ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  letI := @Place.completionUltraP.{uK}
  v.algHom_ext (by simp [map_algebraMap])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    letI := @Place.completionNormedField.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := @PPlace.completionNormedAlgebra.{uL}
    letI := @Place.completionNormedField.{uM}
    letI := @PPlace.completionNormedAlgebra.{uM}
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  letI := @Place.completionUltraP.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionAlgebra.{uL}
  letI := @PPlace.completionNormedAlgebra.{uL}
  letI := @Place.completionUltraP.{uL}
  letI := @Place.completionNormedField.{uM}
  letI := @Place.completionAlgebra.{uM}
  letI := @PPlace.completionNormedAlgebra.{uM}
  letI := @Place.completionUltraP.{uM}
  v.algHom_ext (by simp [map_algebraMap])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := @PPlace.completionNormedAlgebra.{uL}
    v.place.Completion ≃ₐ[ℚ_[p]] w.place.Completion :=
  letI := @Place.completionNormedField.{uK}
  letI := @PPlace.completionNormedAlgebra.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @PPlace.completionNormedAlgebra.{uL}
  { __ := Place.mapEquiv e ((comap_eq_iff _).mp h)
    commutes' := (map e.toRingHom h).commutes }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapEquiv_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @PPlace.completionNormedAlgebra.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := @PPlace.completionNormedAlgebra.{uL}
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl
end PPlace
namespace RootI
open Place
variable (i : RootI K) (j : K →+* L) (w : InfinitePlace L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma equiv_map (x : (inf (w.comap j)).Completion) :
    (i.map j).equiv w (Place.map j (w := inf w) (v := inf (w.comap j)) rfl x) =
      i.equiv (w.comap j) x := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let _aL := @Place.completionAlgebra.{uL}
  refine (inf (w.comap j)).denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq (((i.map j).isometry_equiv w).continuous.comp (continuous_map _ _))
      (i.isometry_equiv (w.comap j)).continuous
  · intro a
    erw [Place.map_algebraMap j (v := inf (w.comap j)) (w := inf w) rfl a]
    exact i.embedding_map_apply j w a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_equiv_symm (z : ℂ) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    Place.map j (w := inf w) (v := inf (w.comap j)) rfl ((i.equiv (w.comap j)).symm z) =
      ((i.map j).equiv w).symm z :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  ((i.map j).equiv w).injective (by rw [equiv_map]; simp)
end RootI
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source192
section Source194
section
noncomputable section
open NumberField Function Filter
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
namespace Place
variable (v : Place K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abvMax_nonneg (x : ι → K) : 0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]
variable {x : ι → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0, abvMax_zero]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0, abvMax_zero]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring
end Place
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)
namespace FinPlace
variable (w : FinPlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one (map_zero_le w.abv 1) (map_one w.abv))
end FinPlace
namespace Place
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (hR _)))
variable (v : Place K) {x : ι → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa [abvMax_zero] using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)
omit [Field K] [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)
end Place
variable {x : ι → K}
namespace Emb
variable {E : Type*} [Field E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
end Emb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source194
end Port322
namespace Port322
section Source228
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y : Type} [Field K]
open Filter Topology
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ShortEntry (c : ℝ) (x : K) : Prop :=
  NumberField K → IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 2 ^ c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Tests (A : Set (Obj K S)) (c b : ℝ)
    [Fintype X] (L : Layout S X) (t : X → K) : Prop :=
  ∃ W : Finset (X → K), (W.card : ℝ) ≤ 2 ^ b ∧
    (∀ w ∈ W, (Raw.of L w).obj ∈ A) ∧
    ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def DualBound (A : Set (Obj K S)) (c b : ℝ) (x : Obj K S) : Prop :=
  ∀ (X) [Fintype X] (L : Layout S X) (t : X → K),
    (Raw.of L t).obj = x → Tests A c b L t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Alpha (K S : Type) [Field K] := Set (ℕ × Obj K S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Words (A : Alpha K S) (n : ℕ) : Set (Obj K S) :=
  let _dw := @Obj.monoidZeroData
  {x | ∃ (I : Type) (_ : Fintype I) (l : I → ℕ) (w : I → Obj K S),
    (∀ i, 0 < l i) ∧ (∀ i, (l i, w i) ∈ A) ∧ ∑ i, l i = n ∧ ∏ i, w i = x}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Packets (U : Set (Obj K S)) : Alpha K S :=
  let _dw := @Obj.monoidZeroData
  {p | ∃ y ∈ U ^ p.1, y.Res p.2}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def AsymptoticSpan (x : Obj K S) (U : Set (Obj K S)) : Prop :=
  let _dw := @Obj.monoidZeroData
  ∀ c : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ A : Alpha K S, A.Finite ∧ A ⊆ Packets U ∧
      ∀ᶠ n in atTop, DualBound (Words A n) (c*n) (ε*n) (x^n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def AsymptoticOrder (U V : Set (Obj K S)) : Prop :=
  let _dw := @Obj.monoidZeroData
  ∀ (T) [Finite T] [Nonempty T] (f : S → T) (m : ℕ) x,
    x ∈ (Obj.map f '' U)^m → ∀ s z : Obj K T, (s * x).Res z →
    AsymptoticSpan z ({s} * (Obj.map f '' V)^m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Live (U : Set (Obj K S)) := letI := @Obj.monoidZeroData; ∃ x ∈ U, x ≠ 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure IsPrice (p : Obj K S → ℝ) : Prop where
  zero : letI := @Obj.monoidZeroData; p 0 = 0
  nonneg (x) : 0 ≤ p x
  mul {x y} : letI := @Obj.monoidZeroData; x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  res {x y} : x.Res y → p y ≤ p x
  tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Price (K S : Type) [Field K] := {p : Obj K S → ℝ // IsPrice p}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Price.funData : CoeFun (Price K S) fun _ => Obj K S → ℝ := ⟨Subtype.val⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Price.topologyData : TopologicalSpace (Price K S) := by unfold Price; infer_instance
namespace Price
variable (p : Price K S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ext {p q : Price K S} (h : letI := @Price.funData; ∀ x, p x = q x) : p = q := Subtype.ext (funext h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma spec : letI := @Price.funData; IsPrice (p : Obj K S → ℝ) := p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zero : letI := @Price.funData; letI := @Obj.monoidZeroData; p 0 = 0 := p.spec.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nonneg (x) : letI := @Price.funData; 0 ≤ p x := p.spec.nonneg x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul {x y} : letI := @Price.funData; letI := @Obj.monoidZeroData; x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y := p.spec.mul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma res {x y} : letI := @Price.funData; x.Res y → p y ≤ p x := p.spec.res
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tx {x V} : letI := @Price.funData; V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y := p.spec.tx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one : letI := @Price.funData; letI := @Obj.monoidZeroData; p 1 = 0 := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  let _dt := @Obj.nontrivialData
  have := p.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rwa [one_mul, eq_comm, add_eq_left] at this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul_le (x y) : letI := @Price.funData; letI := @Obj.monoidZeroData; p (x*y) ≤ p x + p y := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  by_cases hx : x = 0
  · simpa [hx,p.zero] using p.nonneg y
  by_cases hy : y = 0
  · simpa [hy,p.zero] using p.nonneg x
  exact (p.mul hx hy).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow (x) (n : ℕ) : letI := @Price.funData; letI := @Obj.monoidZeroData; p (x^n) = n * p x := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  let _dn := @Obj.noZeroDivisorsData
  let _dt := @Obj.nontrivialData
  induction n with
  | zero => simp [p.one]
  | succ n ih =>
    by_cases h : x = 0
    · simp [h,p.zero]
    rw [pow_succ, p.mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prod {J : Type*} (s : Finset J) (f : J → Obj K S) (h : letI := @Obj.monoidZeroData; ∀ i ∈ s, f i ≠ 0) :
    letI := @Price.funData; letI := @Obj.monoidZeroData; p (∏ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  let _dn := @Obj.noZeroDivisorsData
  let _dt := @Obj.nontrivialData
  induction s using Finset.induction_on with
  | empty => simp [p.one]
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      p.mul h.1 (Finset.prod_ne_zero_iff.mpr h.2), ih h.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prod_le {J : Type*} (s : Finset J) (f : J → Obj K S) :
    letI := @Price.funData; letI := @Obj.monoidZeroData; p (∏ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  let _dn := @Obj.noZeroDivisorsData
  let _dt := @Obj.nontrivialData
  by_cases h : ∏ i ∈ s, f i = 0
  · rw [h,p.zero]
    exact Finset.sum_nonneg fun _ _ => p.nonneg _
  exact (p.prod _ _ (Finset.prod_ne_zero_iff.mp h)).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def d (a b : S) := letI := @Price.funData; p (Raw.edge K a b (Fin 2)).obj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def width [Finite I] (g : I → S) := letI := @Price.funData; p (Raw.label K g (Fin 2)).obj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ρ (x : Obj K S) : ℝ := letI := @Price.funData; letI := @Obj.monoidZeroData; if x = 0 then 0 else 2 ^ p x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nonneg_ρ (x) : 0 ≤ p.ρ x := by unfold ρ; split <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ρ_zero : letI := @Obj.monoidZeroData; p.ρ 0 = 0 := by simp [ρ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ρ_of {x} (h : letI := @Obj.monoidZeroData; x ≠ 0) : letI := @Price.funData; p.ρ x = 2 ^ p x := ite_eq_right h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pos_ρ {x} (h : letI := @Obj.monoidZeroData; x ≠ 0) : 0 < p.ρ x := by rw [p.ρ_of h]; positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ρ_mul (x y) : letI := @Obj.monoidZeroData; p.ρ (x*y) = p.ρ x * p.ρ y := by
  let _dw := @Obj.monoidZeroData
  let _dn := @Obj.noZeroDivisorsData
  by_cases hx : x = 0
  · simp [hx,p.ρ_zero]
  by_cases hy : y = 0
  · simp [hy,p.ρ_zero]
  rw [p.ρ_of (mul_ne_zero hx hy), p.ρ_of hx, p.ρ_of hy, p.mul hx hy,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ρ_res {x y} (h : x.Res y) : p.ρ y ≤ p.ρ x := by
  let _dw := @Obj.monoidZeroData
  by_cases hy : y = 0
  · simpa [hy,p.ρ_zero] using p.nonneg_ρ x
  rw [p.ρ_of hy, p.ρ_of (h.ne hy)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (p.res h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ρ_one : letI := @Obj.monoidZeroData; p.ρ 1 = 1 := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  let _dt := @Obj.nontrivialData
  simp [ρ, p.one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ρ_prod {J : Type*} (s : Finset J) (f : J → Obj K S) :
    letI := @Obj.monoidZeroData; p.ρ (∏ i ∈ s, f i) = ∏ i ∈ s, p.ρ (f i) :=
  let _dw := @Obj.monoidZeroData
  map_prod (⟨⟨p.ρ,p.ρ_one⟩,p.ρ_mul⟩ : Obj K S →* ℝ) _ _
end Price
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma AsymptoticOrder.map {U V : Set (Obj K S)} (h : AsymptoticOrder U V) (f : S → S') :
    AsymptoticOrder (Obj.map f '' U) (Obj.map f '' V) := by
  let _dw := @Obj.monoidZeroData
  intro T _ _ g m
  rw [Set.image_image, Set.image_image]
  have eq : _ := funext (Obj.map_map (K := K) f g)
  simp_rw [eq]
  exact h T _ m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Live.map {U : Set (Obj K S)} (h : Live U) (f : S → S') : Live (Obj.map f '' U) :=
  let _dw := @Obj.monoidZeroData
  let ⟨x,hx,z⟩ := h
  ⟨Obj.map f x, ⟨_,hx,rfl⟩, by simpa only [Ne,Obj.map_eq_zero] using z⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Price.pull (p : Price K S') (f : S → S') : Price K S :=
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  ⟨fun x => p (Obj.map f x), {
    zero := by simp [p.zero]
    nonneg := fun _ => p.nonneg _
    mul := by
      intro x y hx hy
      rw [map_mul]
      exact p.mul (by simpa only [Ne, Obj.map_eq_zero] using hx) (by simpa only [Ne, Obj.map_eq_zero] using hy)
    res := fun h => p.res (h.map _)
    tx := by
      intro x V hf hl h
      obtain ⟨_, ⟨y,hy,rfl⟩,g⟩ := p.tx (hf.image _) (hl.map f)
        (x := Obj.map f x) (by simpa using h.map f)
      exact ⟨_,hy,g⟩
  }⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Price.pull_apply (p : Price K S') (f : S → S') (x) :
    letI := @Price.funData; p.pull f x = p (Obj.map f x) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Price.pull_comp (p : Price K S'') (f : S → S') (g : S' → S'') :
    p.pull (g ∘ f) = (p.pull g).pull f := by
  let _df := @Price.funData
  apply Price.ext
  intro x
  simp [Price.pull_apply,Obj.map_map]
namespace Price
variable (p : Price K S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma d_pull (f : S' → S) (a b) : (p.pull f).d a b = p.d (f a) (f b) := by
  let _df := @Price.funData
  simp only [d,pull_apply]
  rw [← Raw.map_obj,Raw.map_edge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width_pull [Finite I] (f : S' → S) (g : I → S') :
    (p.pull f).width g = p.width (f ∘ g) := by
  let _df := @Price.funData
  simp only [width,pull_apply]
  rw [← Raw.map_obj,Raw.map_label]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def scale (c : ℝ) (h : 0 ≤ c) : Price K S :=
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  ⟨fun x => c * p x, {
    zero := by simp [p.zero]
    nonneg := fun _ => mul_nonneg h (p.nonneg _)
    mul := by intro x y hx hy; rw [p.mul hx hy, mul_add]
    res := fun g => mul_le_mul_of_nonneg_left (p.res g) h
    tx := by
      intro x V hf hl t
      obtain ⟨y,hy,g⟩ := p.tx hf hl t
      exact ⟨_,hy,mul_le_mul_of_nonneg_left g h⟩
  }⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scale_apply (c h x) : letI := @Price.funData; p.scale c h x = c * p x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma d_scale (c h a b) : (p.scale c h).d a b = c * p.d a b := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width_scale [Finite I] (c h) (g : I → S) :
    (p.scale c h).width g = c * p.width g := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev zeroData : Zero (Price K S) := ⟨⟨fun _ => 0, {
  zero := rfl
  nonneg := fun _ => le_rfl
  mul := by intros; simp
  res := fun _ => le_rfl
  tx := by
    rintro x V _ ⟨y,h,_⟩ _
    exact ⟨y,h,le_rfl⟩
}⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zero_apply (x) : letI := @Price.funData; letI := @Price.zeroData; (0 : Price K S) x = 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonemptyData : Nonempty (Price K S) := letI := @Price.zeroData; ⟨0⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_val : letI := @Price.funData; letI := @Price.topologyData; Continuous (fun p : Price K S => (p : Obj K S → ℝ)) :=
  let _df := @Price.funData
  let _dp := @Price.topologyData
  continuous_subtype_val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_eval (x) : letI := @Price.funData; letI := @Price.topologyData; Continuous (fun p : Price K S => p x) :=
  let _df := @Price.funData
  let _dp := @Price.topologyData
  (continuous_apply x).comp continuous_val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_of {A : Type*} [TopologicalSpace A] {f : A → Price K S}
    (h : ∀ x, letI := @Price.funData; letI := @Price.topologyData; Continuous (fun a => f a x)) : letI := @Price.topologyData; Continuous f :=
  let _df := @Price.funData
  let _dp := @Price.topologyData
  (IsInducing.subtypeVal (t := {p : Obj K S → ℝ | IsPrice p})).continuous_iff.mpr
    (continuous_pi h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_pull (f : S → S') : letI := @Price.topologyData; Continuous (fun p : Price K S' => p.pull f) :=
  let _df := @Price.funData
  let _dp := @Price.topologyData
  continuous_of (fun _ => continuous_eval _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_d (a b : S) : letI := @Price.topologyData; Continuous (fun p : Price K S => p.d a b) :=
  let _df := @Price.funData
  let _dp := @Price.topologyData
  continuous_eval _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem t2Data : letI := @Price.topologyData; T2Space (Price K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPrice p})
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma closed : IsClosed {p : Obj K S → ℝ | IsPrice p} := by
  let _dw := @Obj.monoidZeroData
  rw [← closure_subset_iff_isClosed]
  intro q h
  let D := {p : Obj K S → ℝ | IsPrice p}
  have aux (E : Set _) (hc : IsClosed E) (hs : D ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (continuous_apply _) continuous_const)
      (fun _ g => g.zero)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (continuous_apply _))
        (fun _ g => g.nonneg _)
    mul := fun {x y} hx hy =>
      aux {p | p (x*y) = p x + p y}
        (isClosed_eq (continuous_apply _) ((e x).add (e y)))
        (fun _ g => g.mul hx hy)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x}
        (isClosed_le (continuous_apply _) (continuous_apply _)) (fun _ g => g.res hxy)
    tx := fun {x V} hf hl t =>
      aux {p | ∃ y ∈ V, p x ≤ p y} (by
        have eq : {p : Obj K S → ℝ | ∃ y ∈ V, p x ≤ p y} =
            ⋃ y ∈ V, {p | p x ≤ p y} := by ext; simp
        rw [eq]
        exact hf.isClosed_biUnion fun y _ => isClosed_le (e x) (e y))
        (fun _ g => g.tx hf hl t)
  }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma compact_of (E : Set (Price K S)) (he : letI := @Price.topologyData; IsClosed E)
    (hb : letI := @Price.funData; ∀ x, ∃ M, ∀ p ∈ E, p x ≤ M) : letI := @Price.topologyData; IsCompact E := by
  let _df := @Price.funData
  let _dp := @Price.topologyData
  choose M h using hb
  have emb : IsClosedEmbedding (fun p : Price K S => (p : Obj K S → ℝ)) :=
    closed.isClosedEmbedding_subtypeVal
  rw [emb.isEmbedding.isCompact_iff]
  refine (isCompact_univ_pi (fun x => isCompact_Icc (a := 0) (b := M x))).of_isClosed_subset
    (emb.isClosedMap _ he) ?_
  rintro _ ⟨p,hp,rfl⟩ x _
  exact ⟨p.nonneg _, h x _ hp⟩
end Price
class Laws : Prop where
  splice {K S : Type} [Field K] (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : letI := @Obj.monoidZeroData; ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V
  compare {K S : Type} [Field K] [Finite S] [Nonempty S]
    (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : letI := @Price.funData; ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V
  wirelaws {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d
  stretch {K S T : Type} [Field K]
    [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    letI := @Price.funData; ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)
  plane (K : Type) [Field K] [NumberField K] : ∃ p : Price K Plane, p.d = dist
  compact {K S : Type} [Field K] (D : S → S → ℝ) :
    letI := @Price.topologyData; IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}
  lift {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    letI := @Price.funData; ∃ q : Price ℂ S, ∀ x, q (Obj.base σ x) = p x
  profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj
  summation {K S : Type} [Field K] (p : Price K S)
    {X I J : Type} [Finite X] [Finite I] [Fintype J] [Nonempty J]
    (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    letI := @Price.funData; ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J
  wire {K S : Type} [Field K] (p : Price K S)
    (a b : S) (X : Type) [Finite X] [Nonempty X] :
    letI := @Price.funData; p (Raw.edge K a b X).obj = p.d a b * bits X
  label {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S)
    (X : Type) [Finite X] [Nonempty X] :
    letI := @Price.funData; p (Raw.label K g X).obj = p.width g * bits X
  width_mono {K S : Type} [Field K] (p : Price K S)
    {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g
  d_width {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S) (i j : I) :
    p.d (g i) (g j) ≤ p.width g
  width_star {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i)
  cost {K S : Type} [Field K] (p : Price K S)
    (r : Raw K S) {I : Type} [Finite I] (g : I → S) (h : r.lay.supp ⊆ Set.range g) :
    letI := @Price.funData; p r.obj ≤ p.width g * bits r.X
  colocate {K S T : Type} [Field K] (p : Price K T)
    (x : Obj K S) (a : T) : letI := @Price.funData; p (Obj.map (fun _ => a) x) = 0
  move {K S T : Type} [Field K] (p : Price K T)
    (r : Raw K S) (s : Finset S) (hs : r.lay.supp ⊆ s) (f g : S → T) :
    letI := @Price.funData; p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X
variable [Laws]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma compare_one [Finite S] [Nonempty S]
    (x y : Obj K S) (hne : letI := @Obj.monoidZeroData; x ≠ 0) (hne' : letI := @Obj.monoidZeroData; y ≠ 0)
    (h : letI := @Price.funData; ∀ p : Price K S, p x ≤ p y) :
    AsymptoticOrder {x} {y} :=
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  Laws.compare _ _ (Set.finite_singleton _) ⟨_,rfl,hne⟩ (Set.finite_singleton _) ⟨_,rfl,hne'⟩
    (by rintro p _ rfl; exact ⟨_,rfl,h p⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma buy_of_prices [Finite S] [Nonempty S] (x : Obj K S)
    (V : Set (Obj K S)) (hV : V.Finite) (hl : Live V)
    (h : letI := @Price.funData; ∀ p : Price K S, ∃ y ∈ V, p x ≤ p y) :
    AsymptoticSpan x V := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  let _dt := @Obj.nontrivialData
  have t := Laws.compare ({x,1} : Set (Obj K S)) V
    ((Set.finite_singleton _).insert _) ⟨1,by simp,one_ne_zero⟩ hV hl
    (by
      rintro p _ (rfl | rfl)
      · exact h p
      · obtain ⟨y,hy,_⟩ := hl
        exact ⟨y,hy,p.one.le.trans (p.nonneg y)⟩)
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  specialize t S id 1 x
  rw [e, Set.image_id, pow_one] at t
  specialize t (by simp) 1 x (by rw [one_mul]; exact Obj.Res.refl _)
  simpa using t
omit [Laws] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Price.mono_context (p : Price K S)
    (x y : Obj K S) (hy : letI := @Obj.monoidZeroData; y ≠ 0)
    (h : letI := @Obj.monoidZeroData; ∀ {T} [Finite T] [Nonempty T] (f : S → T) (m : ℕ) (s z : Obj K T),
      (s * Obj.map f x ^ m).Res z → AsymptoticSpan z {s * Obj.map f y ^ m}) :
    letI := @Price.funData; p x ≤ p y := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  have t : AsymptoticOrder {x} {y} := by
    intro T _ _ f m
    rw [Set.image_singleton, Set.image_singleton, Set.singleton_pow, Set.singleton_pow]
    rintro _ rfl s z g
    rw [Set.singleton_mul_singleton]
    exact h _ _ _ _ g
  obtain ⟨_,rfl,b⟩ := p.tx (Set.finite_singleton _) ⟨_,rfl,hy⟩ t
  exact b
namespace Price
variable (p : Price K S)
omit [Laws] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma d_nonneg (a b) : 0 ≤ p.d a b := p.nonneg _
omit [Laws] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width_nonneg [Finite I] (g : I → S) : 0 ≤ p.width g := p.nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma add_le [Finite X] (L : Layout S X) (t u : X → K)
    {I} [Finite I] (g : I → S) (h : L.supp ⊆ Set.range g) :
    letI := @Price.funData; p (Raw.of L (t + u)).obj ≤ max (p (Raw.of L t).obj) (p (Raw.of L u).obj) + p.width g := by
  let _df := @Price.funData
  obtain ⟨j,b⟩ := Laws.summation p L (fun b : Bool => if b then t else u) g h
  have e : bits Bool = 1 := by norm_num [bits]
  rw [e,mul_one] at b
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at b
  apply b.trans
  split
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _
end Price
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma obj_motion [Fintype S] (x : Obj K S) :
    letI := @Price.funData; ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p (Obj.map f x) ≤ p (Obj.map g x) + (∑ i, p.d (f i) (g i)) * C := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨bits r.X, bits_nonneg _, fun p => Laws.move _ r _ (by simp)⟩
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end Source228
section Source229
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
section ShortEntry
variable {x y : K} {a b : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ShortEntry.mono (h : ShortEntry a x) (g : a ≤ b) : ShortEntry b x :=
  fun k => ⟨(h k).1, fun σ => ((h k).2 σ).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) g)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ShortEntry.mul (h : ShortEntry a x) (g : ShortEntry b y) : ShortEntry (a+b) (x*y) :=
  fun k => ⟨(h k).1.mul (g k).1, fun σ => by
    rw [map_mul,norm_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul ((h k).2 σ) ((g k).2 σ) (norm_nonneg _) (by positivity)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ShortEntry.one : ShortEntry 0 (1 : K) := fun _ => ⟨isIntegral_one,by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ShortEntry.zero (a) : ShortEntry a (0 : K) :=
  fun _ => ⟨isIntegral_zero,fun _ => by simp only [map_zero,norm_zero]; positivity⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ShortEntry.int (n : ℤ) (h : |(n:ℝ)| ≤ 2^a) : ShortEntry a (n : K) :=
  fun _ => ⟨isIntegral_intCast _,fun _ => by simpa using h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ShortEntry.sum [Fintype I] (f : I → K) (h : ∀ i, ShortEntry a (f i)) :
    ShortEntry (bits I + a) (∑ i, f i) := by
  intro k
  refine ⟨IsIntegral.sum _ (fun i _ => (h i k).1), fun σ => ?_⟩
  rw [map_sum,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ∑ _ : I, (2:ℝ)^a :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i k).2 σ)
    _ = _ * _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits I) (by positivity)
end ShortEntry
section DualBound
variable {A B : Set (Obj K S)} {c b c' b' : ℝ}
variable {x : Obj K S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DualBound.tests (h : DualBound A c b x) (r : Raw K S) [Fintype r.X]
    (he : r.obj = x) : Tests A c b r.lay r.val :=
  h _ _ _ he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tests.zero (A : Set (Obj K S)) (c b : ℝ) [Fintype X] (L : Layout S X) :
    Tests A c b L (0 : X → K) :=
  ⟨∅,by simpa using Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) b,by simp,by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DualBound.zero (A : Set (Obj K S)) (c b : ℝ) : letI := @Obj.monoidZeroData; DualBound A c b 0 := by
  intro X _ L t e
  have : t = 0 := Raw.obj_zero.mp e
  rw [this]
  exact Tests.zero ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tests.of_family {J : Type*} [Fintype X] {L : Layout S X} {t : X → K}
    (u : Finset J) (w : J → X → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (hw : ∀ i ∈ u, (Raw.of L (w i)).obj ∈ A)
    (h : ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ i ∈ u, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    Tests A c b L t := by
  refine ⟨u.image w,(Nat.cast_le.mpr Finset.card_image_le).trans hb,
    ?_,fun f ht g => h f ht fun _ hi => g _ (Finset.mem_image_of_mem _ hi)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact hw _ hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tests.ticket [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) : DualBound A c b (Raw.of L t).obj := by
  let _dw := @Obj.monoidZeroData
  intro Y fy M s he
  by_cases z : (Raw.of M s).obj = 0
  · exact DualBound.zero A c b _ M s z
  obtain ⟨e,hl,hv⟩ := Raw.iso_of he z
  change Y ≃ X at e
  change M.Local L e at hl
  change ∀ y, s y = t (e y) at hv
  obtain ⟨W,hb,hw,h⟩ := h
  refine Tests.of_family W (fun w y => w (e y)) hb ?_ ?_
  · intro w hwi
    have eq : (Raw.of M (fun y => w (e y))).obj = (Raw.of L w).obj :=
      Raw.obj_eq.mpr (.inl ⟨e,hl,fun _ => rfl⟩)
    rw [eq]
    exact hw _ hwi
  · intro f ht g
    simp_rw [hv]
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    refine h _ (fun _ => ht _) ?_
    intro w hwi
    rw [← e.sum_comp]
    simpa using g _ hwi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ticket_obj [Fintype X] (L : Layout S X) (t : X → K) :
    DualBound A c b (Raw.of L t).obj ↔ Tests A c b L t :=
  ⟨fun h => h _ _ _ rfl, Tests.ticket⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DualBound.refl (h : x ∈ A) (c : ℝ) : DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t},by simp,by simpa [e],fun _ _ g => g _ (by simp)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DualBound.mono (h : DualBound A c b x)
    (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    DualBound B c' b' x := by
  intro X _ L t e
  obtain ⟨W,hw,hA,g⟩ := h _ _ _ e
  exact ⟨W,hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb),
    fun _ hw => hab (hA _ hw), fun f ht => g f (fun x => (ht x).mono hc)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DualBound.prune (h : DualBound A c b x)
    (g : letI := @Obj.monoidZeroData; ∀ y ∈ A, y ≠ 0 → y.supp ⊆ x.supp → y ∈ B) :
    DualBound B c b x := by
  let _dw := @Obj.monoidZeroData
  by_cases z : x = 0
  · exact z.symm ▸ DualBound.zero B c b
  intro X _ L t e
  obtain ⟨W,hw,hA,h⟩ := h _ _ _ e
  refine ⟨W.filter (· ≠ 0),
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hw,
    ?_,fun f ht r => h f ht ?_⟩
  · intro w hwi
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hwi
    refine g _ (hA _ hm) (Raw.obj_ne.mpr hz) ?_
    subst x
    rw [Obj.supp_obj z]
    exact Obj.supp_obj_le _
  · intro w hm
    by_cases hz : w = 0
    · simp [hz]
    · exact r w (Finset.mem_filter.mpr ⟨hm,hz⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tests.mono [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    Tests B c' b' L t :=
  (h.ticket.mono hab hc hb) _ _ _ rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tests.trans [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t)
    (g : ∀ w, (Raw.of L w).obj ∈ A → Tests B c b' L w) :
    Tests B c (b+b') L t := by
  obtain ⟨W,hw,hA,h⟩ := h
  choose W' hw' hB hg using fun w : W => g w (hA w w.prop)
  refine ⟨Finset.univ.biUnion W',?_, ?_,fun f ht r => h f ht ?_⟩
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun w _ => hw' w)).trans ?_
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) b')
  · intro z hz
    obtain ⟨w,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hB w _ h
  · intro w hm
    exact hg ⟨w,hm⟩ f ht fun z hz => r z (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hz⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DualBound.trans (h : DualBound A c b x)
    (g : ∀ y ∈ A, DualBound B c b' y) :
    DualBound B c (b+b') x := by
  intro X _ L t e
  exact (h _ _ _ e).trans fun _ hw => g _ hw _ _ _ rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tests.of_sum {I : Type*} [Fintype X] (L : Layout S X) (t : X → K)
    (u : Finset I) (w : I → X → K) (d : I → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (e : ∀ i, t i = ∑ j ∈ u, d j * w j i)
    (h : ∀ j ∈ u, (Raw.of L (w j)).obj ∈ A) :
    Tests A c b L t := by
  refine Tests.of_family u w hb h ?_
  intro f _ g
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp_rw [mul_left_comm (f _) (d j)]
  rw [← Finset.mul_sum,g _ hj,mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DualBound.map (h : DualBound A c b x) (f : S → S') :
    DualBound (Obj.map f '' A) c b (Obj.map f x) := by
  let _dr := @Raw.finite
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  change DualBound _ _ _ (Raw.of (r.lay.map f) r.val).obj
  refine Tests.ticket ?_
  obtain ⟨W,hw,hA,hg⟩ := h.tests r rfl
  exact ⟨W,hw,fun w hm => ⟨_,hA w hm,rfl⟩,hg⟩
end DualBound
section
variable {A B : Alpha K S} {x y : Obj K S} {m n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_single (h : (m,x) ∈ A) (hm : 0 < m) : x ∈ Words A m :=
  let _dw := @Obj.monoidZeroData
  ⟨Unit, inferInstance, fun _ => m, fun _ => x, fun _ => hm, fun _ => h, by simp, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_mul (h : x ∈ Words A m) (g : y ∈ Words A n) :
    letI := @Obj.monoidZeroData; x*y ∈ Words A (m+n) := by
  let _dw := @Obj.monoidZeroData
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  obtain ⟨J,_,l',w',hl',hw',rfl,rfl⟩ := g
  exact ⟨I ⊕ J,inferInstance,Sum.elim l l',Sum.elim w w',
    Sum.rec hl hl',Sum.rec hw hw',by simp,by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_one : letI := @Obj.monoidZeroData; (1 : Obj K S) ∈ Words A 0 :=
  let _dw := @Obj.monoidZeroData
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,by simp,by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_pow (h : x ∈ Words A m) (n : ℕ) : letI := @Obj.monoidZeroData; x^n ∈ Words A (m*n) := by
  let _dw := @Obj.monoidZeroData
  induction n with
  | zero => rw [pow_zero,mul_zero]; exact word_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact word_mul ih h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma words_mul (A : Alpha K S) (m n : ℕ) :
    letI := @Obj.monoidZeroData; Words A m * Words A n ⊆ Words A (m+n) := by
  let _dw := @Obj.monoidZeroData
  rintro _ ⟨_,h,_,g,rfl⟩; exact word_mul h g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma words_mono (h : A ⊆ B) : Words A n ⊆ Words B n :=
  fun _ ⟨I,_,l,w,hl,hw,h1,h2⟩ =>
    ⟨I,inferInstance,l,w,hl,fun i => h (hw i),h1,h2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_induction {p : ℕ → Obj K S → Prop} (h : x ∈ Words A n)
    (one : letI := @Obj.monoidZeroData; p 0 1)
    (atom : ∀ m x, 0 < m → (m,x) ∈ A → p m x)
    (mul : letI := @Obj.monoidZeroData; ∀ m x n y, p m x → p n y → p (m+n) (x*y)) : p n x := by
  let _dw := @Obj.monoidZeroData
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact mul _ _ _ _ (atom _ _ (hl i) (hw i)) ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_prod {J : Type*} (s : Finset J) (l : J → ℕ) (w : J → Obj K S)
    (h : ∀ i ∈ s, w i ∈ Words A (l i)) :
    letI := @Obj.monoidZeroData; (∏ i ∈ s, w i) ∈ Words A (∑ i ∈ s, l i) := by
  let _dw := @Obj.monoidZeroData
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact word_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact word_mul h.1 (ih h.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Alpha.generators (A : Alpha K S) : Set (Multiplicative ℕ × Obj K S) :=
  (fun p => (Multiplicative.ofAdd p.1,p.2)) '' (A ∩ {p | 0 < p.1})
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Alpha.generators_finite (h : A.Finite) : A.generators.Finite :=
  (h.inter_of_left _).image _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma words_iff :
    letI := @Obj.monoidZeroData; x ∈ Words A m ↔ (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators := by
  let _dw := @Obj.monoidZeroData
  constructor
  · intro h
    refine word_induction (p := fun n x => (Multiplicative.ofAdd n,x) ∈ Submonoid.closure A.generators) h ?_ ?_ ?_
    · exact Submonoid.one_mem _
    · exact fun i x hi hx => Submonoid.subset_closure ⟨(i,x),⟨hx,hi⟩,rfl⟩
    · exact fun _ _ _ _ h g => Submonoid.mul_mem _ h g
  · intro h
    refine Submonoid.closure_induction (motive := fun i _ => i.2 ∈ Words A i.1.toAdd) ?_ ?_ ?_ h
    · rintro _ ⟨⟨i,x⟩,⟨hx,hi⟩,rfl⟩
      exact word_single hx hi
    · exact word_one
    · exact fun _ _ _ _ h g => word_mul h g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma words_zero (A : Alpha K S) : letI := @Obj.monoidZeroData; Words A 0 = {1} := by
  let _dw := @Obj.monoidZeroData
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr word_one)
  rintro x ⟨I,_,l,w,hl,_,h,rfl⟩
  have : IsEmpty I :=
    ⟨fun i => (hl i).ne' (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)|>.mp h i (Finset.mem_univ _))⟩
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma words_empty (hm : 0 < m) : Words (∅ : Alpha K S) m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨I,_,l,w,_,hw,rfl,rfl⟩
  have : IsEmpty I := ⟨hw⟩
  simp at hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_union (h : x ∈ Words (A ∪ B) m) :
    letI := @Obj.monoidZeroData; ∃ i j, i+j=m ∧ x ∈ Words A i * Words B j := by
  let _dw := @Obj.monoidZeroData
  refine word_induction (p := fun m x => ∃ i j, i+j=m ∧ x ∈ Words A i * Words B j) h ?_ ?_ ?_
  · exact ⟨_,_,zero_add _,_,word_one,_,word_one,one_mul _⟩
  · rintro n x hn (g|g)
    · exact ⟨_,_,add_zero _,_,word_single g hn,_,word_one,mul_one _⟩
    · exact ⟨_,_,zero_add _,_,word_one,_,word_single g hn,one_mul _⟩
  · rintro _ _ _ _ ⟨i,j,rfl,a,ha,b,hb,rfl⟩ ⟨k,l,rfl,c,hc,d,hd,rfl⟩
    exact ⟨i+k,j+l,add_add_add_comm ..,_,word_mul ha hc,_,word_mul hb hd,mul_mul_mul_comm ..⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_singleton (h : x ∈ Words {(n,y)} m) :
    letI := @Obj.monoidZeroData; ∃ k ≤ m, m = n*k ∧ x = y^k := by
  let _dw := @Obj.monoidZeroData
  refine word_induction (p := fun m x => ∃ k ≤ m, m = n*k ∧ x = y^k) h ?_ ?_ ?_
  · exact ⟨0,le_rfl,(mul_zero _).symm,(pow_zero _).symm⟩
  · intro m x hm hx
    have e := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
    rw [e.1,e.2]
    exact ⟨1,e.1 ▸ hm,(mul_one _).symm,(pow_one _).symm⟩
  · rintro _ _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩
    exact ⟨i+j, Nat.add_le_add hi hj,(mul_add ..).symm,(pow_add ..).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma goods_of_word {U : Set (Obj K S)} (h : x ∈ Words (Packets U) m) : (m,x) ∈ Packets U := by
  let _dw := @Obj.monoidZeroData
  refine word_induction (p := fun m x => (m,x) ∈ Packets U) h ?_ (fun _ _ _ h => h) ?_
  · exact ⟨1,by simp,.refl _⟩
  · rintro m x n y ⟨a,ha,g⟩ ⟨b,hb,j⟩
    exact ⟨_,pow_add U m n ▸ Set.mul_mem_mul ha hb,g.mul j⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Packets.mono {U V : Set (Obj K S)} (h : U ⊆ V) : Packets U ⊆ Packets V :=
  let _dw := @Obj.monoidZeroData
  fun _ ⟨x,hx,g⟩ => ⟨x, Set.pow_subset_pow_left h hx,g⟩
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Raw.Light (r : Raw K S) (c : ℝ) : Prop :=
  ∃ d : K, d ≠ 0 ∧ ∀ i, ShortEntry (c - bits r.X) (d * r.val i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Obj.Light (x : Obj K S) (c : ℝ) : Prop :=
  ∃ r : Raw K S, r.obj = x ∧ r.Light c
variable {x y : Obj K S} {a b c : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.light_obj {r : Raw K S} : r.obj.Light c ↔ r.Light c := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,d,hd,h⟩
  refine ⟨d,hd,fun i => ?_⟩
  rcases Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
  · rw [bits_congr f,hv]
    exact h _
  · rw [z,Pi.zero_apply,mul_zero]
    exact ShortEntry.zero _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.Light.mono (h : x.Light a) (hab : a ≤ b) : x.Light b :=
  let ⟨r,e,d,hd,g⟩ := h
  ⟨r,e,d,hd,fun i => (g i).mono (by gcongr)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.Light.zero (a : ℝ) : letI := @Obj.monoidZeroData; (0 : Obj K S).Light a :=
  ⟨Raw.zero K S,rfl,1,one_ne_zero,fun i => by rw [one_mul]; exact ShortEntry.zero _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.Light.one : letI := @Obj.monoidZeroData; (1 : Obj K S).Light 0 :=
  ⟨Raw.one K S,rfl,1,one_ne_zero,fun _ => by
    change ShortEntry (0 - bits Unit) (1 * (1 : K))
    rw [bits_subsingleton,sub_zero,one_mul]
    exact ShortEntry.one⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.Light.mul (h : x.Light a) (g : y.Light b) : letI := @Obj.monoidZeroData; (x*y).Light (a+b) := by
  let _dw := @Obj.monoidZeroData
  let _dr := @Raw.finite
  obtain ⟨r,rfl,d,hd,u⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  refine ⟨r.prod s,rfl,d*e,mul_ne_zero hd he,?_⟩
  rintro ⟨i,j⟩
  have : Nonempty r.X := ⟨i⟩
  have : Nonempty s.X := ⟨j⟩
  change ShortEntry (a+b - bits (r.X × s.X)) ((d*e)*(r.val i * s.val j))
  rw [bits_prod, add_sub_add_comm, mul_mul_mul_comm]
  exact (u i).mul (v j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.Light.pow (h : x.Light a) (n : ℕ) : letI := @Obj.monoidZeroData; (x^n).Light (a*n) := by
  let _dw := @Obj.monoidZeroData
  induction n with
  | zero => simpa using (Obj.Light.one (K:=K) (S:=S))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h
open NumberField in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.exists_light (x : Obj K S) : ∃ a : ℝ, 0 ≤ a ∧ x.Light a := by
  let _dr := @Raw.finite
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases k : NumberField K
  swap
  · exact ⟨0,le_rfl,r,rfl,1,one_ne_zero,fun _ h => (k h).elim⟩
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) r.val
  let D := algebraMap (𝓞 K) K d.val
  have hd : D ≠ 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).not.mpr (nonZeroDivisors.ne_zero d.prop)
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun j : r.X × (K →+* ℂ) => ‖j.2 (D * r.val j.1)‖)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  refine ⟨n + bits r.X, add_nonneg (by positivity) (bits_nonneg _), r, rfl, D, hd, ?_⟩
  intro i
  rw [add_sub_cancel_right]
  refine fun _ => ⟨?_,fun σ => ?_⟩
  · obtain ⟨z,hz⟩ := h i
    rw [Algebra.smul_def] at hz
    exact hz ▸ z.prop
  · rw [Real.rpow_natCast]
    exact (hC (Set.mem_range_self (i,σ))).trans hn.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pierce [Fintype X] (t : X → K) (W : Finset (X → K))
    (h : ∀ f : X → K, (∀ x, ShortEntry (c+a) (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0)
    (r : Raw K S) [Fintype r.X] (hr : r.obj.Light a)
    (f : X → r.X → K) (hf : ∀ i j, ShortEntry c (f i j))
    (hw : ∀ w ∈ W, ∑ i, ∑ j, f i j * (w i * r.val j) = 0) :
    ∑ i, ∑ j, f i j * (t i * r.val j) = 0 := by
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp hr
  let F i := ∑ j, f i j * (d * r.val j)
  have eq (w : X → K) : ∑ i, F i * w i =
      d * ∑ i, ∑ j, f i j * (w i * r.val j) := by
    simp only [F,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
  rw [← eq]
  refine h F (fun i => ?_) (fun w hm => by rw [eq,hw _ hm,mul_zero])
  exact (ShortEntry.sum _ (fun j => (hf i j).mul (g j))).mono (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DualBound.mul {A B : Set (Obj K S)} {p q : ℝ}
    (h : DualBound A (c+a) p x) (g : DualBound B (c+b) q y)
    (ha : y.Light a) (hb : ∀ z ∈ A, z.Light b) :
    letI := @Obj.monoidZeroData; DualBound (A*B) c (p+q) (x*y) := by
  let _dw := @Obj.monoidZeroData
  let _dr := @Raw.finite
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hm,H⟩ := h.tests r rfl
  obtain ⟨V,hv,hn,G⟩ := g.tests s rfl
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ V) (fun w => tmul w.1 w.2) ?_ ?_ ?_)
  · rw [Finset.card_product,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  · rintro ⟨u,v⟩ e
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp e
    exact Set.mul_mem_mul (hm _ hu) (hn _ hv)
  · intro f hf hw
    rw [Fintype.sum_prod_type]
    refine pierce _ _ H s ha (fun i j => f (i,j)) (fun _ _ => hf _) ?_
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [mul_comm (u _) (s.val _)]
    refine pierce _ _ G (Raw.of r.lay u) (hb _ (hm _ hu))
      (fun j i => f (i,j)) (fun _ _ => hf _) ?_
    intro v hv
    have eq := hw (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    rw [Fintype.sum_prod_type] at eq
    rw [Finset.sum_comm]
    simp_rw [mul_comm (v _) _]
    exact eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma words_light {A : Alpha K S} (h : A.Finite) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ∀ x ∈ Words A n, x.Light (R*n) := by
  choose a _ ha using Obj.exists_light (K:=K) (S:=S)
  obtain ⟨C,hC⟩ := (h.image (fun p => a p.2)).bddAbove
  let R := max 0 C
  have hR : 0 ≤ R := le_max_left ..
  refine ⟨R,hR,fun n x g => ?_⟩
  let _dw := @Obj.monoidZeroData
  refine word_induction (p := fun n x => x.Light (R*n)) g ?_ ?_ ?_
  · simpa using (Obj.Light.one (K:=K) (S:=S))
  · intro m x hm hx
    exact (ha x).mono (((hC ⟨(m,x),hx,rfl⟩).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hR (by exact_mod_cast hm)))
  · intro _ _ _ _ a b
    rw [Nat.cast_add,mul_add]
    exact a.mul b
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Single (A : Alpha K S) (m : ℕ) (x : Obj K S) (p : ℝ) : Prop :=
  ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧ ∀ c, DualBound (Words D m) c p x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Complete (A : Alpha K S) : Prop :=
  ∀ m, 0 < m → ∀ x, ∃ p, 0 ≤ p ∧ Single A m x p
namespace Single
variable {A B : Alpha K S} {m n : ℕ} {x y : Obj K S} {p q : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mono (h : Single A m x p) (g : A ⊆ B) (l : p ≤ q) : Single B m x q :=
  let ⟨D,f,s,t⟩ := h
  ⟨D,f,s.trans g,fun c => (t c).mono (by rfl) le_rfl l⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one (A : Alpha K S) : letI := @Obj.monoidZeroData; Single A 0 1 0 :=
  ⟨∅,Set.finite_empty,Set.empty_subset _,DualBound.refl word_one⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zero (A : Alpha K S) (m : ℕ) (p : ℝ) : letI := @Obj.monoidZeroData; Single A m 0 p :=
  ⟨∅,Set.finite_empty,Set.empty_subset _, fun _ => DualBound.zero _ _ _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma atom (h : (m,x) ∈ A) (hm : 0 < m) : Single A m x 0 :=
  ⟨{(m,x)},Set.finite_singleton _,Set.singleton_subset_iff.mpr h,
    DualBound.refl (word_single rfl hm)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul (h : Single A m x p) (g : Single A n y q) :
    letI := @Obj.monoidZeroData; Single A (m+n) (x*y) (p+q) := by
  let _dw := @Obj.monoidZeroData
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨E,f',s',t'⟩ := g
  obtain ⟨_,_,ha⟩ := y.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D ∪ E,f.union f',Set.union_subset s s',fun c =>
    ((t _).mul (c := c) (t' _) ha (hb m)).mono ?_ le_rfl le_rfl⟩
  rintro _ ⟨_,a,_,b,rfl⟩
  exact word_mul (words_mono Set.subset_union_left a)
    (words_mono Set.subset_union_right b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word (h : x ∈ Words A m) : Single A m x 0 := by
  let _dw := @Obj.monoidZeroData
  refine word_induction (p := fun m x => Single A m x 0) h (one _) (fun _ _ hm h => atom h hm)
    (fun _ _ _ _ h g => ?_)
  simpa using h.mul g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow (h : Single A m x p) (n : ℕ) : letI := @Obj.monoidZeroData; Single A (m*n) (x^n) (p*n) := by
  let _dw := @Obj.monoidZeroData
  induction n with
  | zero => simpa using one A
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma powers (h : Single A m x p) :
    letI := @Obj.monoidZeroData; ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ n c, DualBound (Words D (m*n)) c (p*n) (x^n) := by
  let _dw := @Obj.monoidZeroData
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨_,_,ha⟩ := x.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D,f,s,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,mul_zero,Nat.cast_zero,mul_zero]
    exact DualBound.refl word_one
  | succ n ih =>
    intro c
    rw [pow_succ,Nat.mul_succ,Nat.cast_succ,mul_add,mul_one]
    exact ((ih _).mul (t _) ha (hb _)).mono (words_mul ..) le_rfl le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_finite {U : Set (Obj K S)}
    (hf : U.Finite) (h : ∀ c, DualBound U c p x)
    (g : ∀ z ∈ U, Single A m z q) :
    Single A m x (p+q) := by
  choose D f s t using fun i : U => g i i.prop
  let : Finite U := hf
  refine ⟨⋃ i, D i, Set.finite_iUnion f, Set.iUnion_subset s,fun c =>
    (h c).trans fun z hz =>
      (t ⟨z,hz⟩ c).mono (words_mono (Set.subset_iUnion _ _)) le_rfl le_rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_sum [Finite X] (L : Layout S X) (t : X → K)
    [Fintype I] (w : I → X → K) (d : I → K)
    (e : ∀ i, t i = ∑ j, d j * w j i)
    (h : ∀ j, Single A m (Raw.of L (w j)).obj q) :
    Single A m (Raw.of L t).obj (bits I + q) := by
  let := Fintype.ofFinite X
  exact of_finite (Set.finite_range (fun j => (Raw.of L (w j)).obj)) (fun c =>
    Tests.ticket (Tests.of_sum L t Finset.univ w d (by simpa using card_le_rpow_bits I)
      e (fun j _ => Set.mem_range_self j))) (by rintro _ ⟨j,rfl⟩; exact h j)
end Single
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma complete_of_basis {A : Alpha K S}
    (h : ∀ m, 0 < m → ∀ {X} [Finite X] (L : Layout S X) i,
      ∃ d : K, d ≠ 0 ∧ (m, (Raw.of L (fun j => if j = i then d else 0)).obj) ∈ A) :
    Complete A := by
  intro m hm x
  let _dr := @Raw.finite
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  choose d hd hmem using h m hm r.lay
  refine ⟨bits r.X + 0,add_nonneg (bits_nonneg _) le_rfl,
    Single.of_sum r.lay r.val _ (fun i => r.val i / d i) ?_
      (fun i => Single.atom (hmem i) hm)⟩
  intro i
  simp [hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Live.complete {V : Set (Obj K S)} (h : Live V) :
    Complete (Packets V) := by
  let _dw := @Obj.monoidZeroData
  let _dt := @Obj.nontrivialData
  let _dn := @Obj.noZeroDivisorsData
  obtain ⟨x,hx,z⟩ := h
  refine complete_of_basis ?_
  intro m _ X _ L i
  exact ⟨1,one_ne_zero,x^m,Set.pow_mem_pow hx,
    Obj.Res.pure (pow_ne_zero _ z)
      (Layout.pure_eq (M := L) L.local_id (fun _ _ _ _ => L.refl _ _))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.leftInverse_map {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (Obj.map (K:=K) g) (Obj.map f) :=
  fun x => by rw [Obj.map_map, h.id, Obj.map_id]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Alpha.pre (A : Alpha K S') (f : S → S') : Alpha K S :=
  {p | (p.1,Obj.map f p.2) ∈ A}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Alpha.finite_pre {A : Alpha K S'} {f : S → S'} {g : S' → S}
    (ha : A.Finite) (h : Function.LeftInverse g f) : (A.pre f).Finite := by
  refine (ha.image (fun p => (p.1,Obj.map g p.2))).subset ?_
  rintro ⟨n,x⟩ hx
  exact ⟨(n,Obj.map f x),hx, Prod.ext rfl (Obj.leftInverse_map h _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} (hx : letI := @Obj.monoidZeroData; x ≠ 0) {A : Alpha K S'} {m : ℕ}
    (w : Obj.map f x ∈ Words A m) : x ∈ Words (A.pre f) m := by
  let _dw := @Obj.monoidZeroData
  obtain ⟨I,_,l,o,hl,ho,len,e⟩ := w
  refine ⟨I,inferInstance,l,fun i => Obj.map g (o i),hl,?_,len,
    by rw [← map_prod,e]; exact Obj.leftInverse_map h _⟩
  intro i
  have sup : (o i).supp ⊆ (Obj.map f x).supp :=
    Obj.supp_of_dvd (by simpa only [Ne, Obj.map_eq_zero] using hx)
      (by rw [← e]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  rw [Obj.supp_map] at sup
  have fi : Set.EqOn (f ∘ g) id (o i).supp := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := sup ha
    exact congrArg f (h _)
  change (l i,Obj.map f (Obj.map g (o i))) ∈ A
  rw [Obj.map_map,Obj.map_congr fi,Obj.map_id]
  exact ho _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DualBound.unmap {A : Set (Obj K S')} {B : Set (Obj K S)}
    {x : Obj K S} {f : S → S'} {c b : ℝ}
    (t : DualBound A c b (Obj.map f x))
    (g : letI := @Obj.monoidZeroData; ∀ y : Obj K S, y ≠ 0 → Obj.map f y ∈ A → y ∈ B) :
    DualBound B c b x := by
  let D := {y | Obj.map f y ∈ A}
  have u : DualBound D c b x :=
    fun _ _ L w e => t _ (L.map f) w (congrArg (Obj.map f) e)
  exact u.prune fun y h z _ => g y z h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DualBound.word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} {A : Alpha K S'} {m : ℕ} {c b : ℝ}
    (t : DualBound (Words A m) c b (Obj.map f x)) :
    DualBound (Words (A.pre f) m) c b x :=
  t.unmap (fun _ z => TensorPrice.word_unmap h z)
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end Source229

end Port322
