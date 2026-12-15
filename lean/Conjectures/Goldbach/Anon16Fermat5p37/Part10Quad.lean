import Conjectures.Goldbach.Anon16Fermat5p37.Part10Units

/- A quadratic unit descent. For a unit u of square norm r²,
u times (tr u + 2r) is a square. Away from 2 use the product with
tr u - 2r. At 2 use a splitting of the quadratic algebra. -/
noncomputable section
namespace F537Curve.UnitDescent
open NumberField NumberField.Units IsDedekindDomain QuadraticAlgebra
open scoped NumberField WithZero

variable {K : Type*} [Field K] [NumberField K]

theorem val_unit (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    v.valuation K (u:K) = 1 := by
  apply v.valuation_eq_one_iff_notMem.mpr
  exact fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)

theorem val_integral (v : HeightOneSpectrum (𝓞 K)) {z : K} (h : IsIntegral ℤ z) :
    v.valuation K z ≤ 1 := v.valuation_le_one ⟨z,h⟩

theorem quadratic_unit {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)
    {x c d : F} (hc : v c ≤ 1) (hd : v d = 1)
    (he : x^2 = c*x-d) : v x = 1 := by
  have h := congrArg v he
  rw [map_pow] at h
  rcases lt_trichotomy (v x) 1 with h'|h'|h'
  · rw [v.map_sub_eq_of_lt_right, hd] at h
    · exact ((pow_lt_one₀ zero_le h' (by decide : 2 ≠ 0)).ne h).elim
    rw [map_mul, hd]
    exact (mul_le_of_le_one_left zero_le hc).trans_lt h'
  · exact h'
  · have hh : v (c*x-d) ≤ v x := v.map_sub_le
      (by rw [map_mul]; exact mul_le_of_le_one_left zero_le hc) (hd.trans_le h'.le)
    rw [← h, sq] at hh
    exact (hh.not_gt (lt_mul_of_one_lt_right (zero_lt_one.trans h') h')).elim

abbrev Q (a : K) := QuadraticAlgebra K a 0

variable {a : K} [Fact (¬ IsSquare a)]

local instance quadNumberField : NumberField (Q a) := NumberField.of_module_finite K (Q a)

omit [NumberField K] in
theorem norm_int (z : Q a) (hz : IsIntegral ℤ z) : IsIntegral ℤ z.norm := by
  apply IsIntegral.tower_bot (algebraMap_injective (a := a) (b := 0))
  rw [algebraMap_norm_eq_mul_star]
  exact hz.mul (isIntegral_star_iff.mpr hz)

omit [NumberField K] in
theorem trace_int (z : Q a) (hz : IsIntegral ℤ z) : IsIntegral ℤ (trace z) := by
  apply IsIntegral.tower_bot (algebraMap_injective (a := a) (b := 0))
  rw [algebraMap_trace_eq_add_star]
  exact hz.add (isIntegral_star_iff.mpr hz)

theorem sq_identity (z : Q a) (r : K) (h : z.norm = r^2) :
    (z+algebraMap K (Q a) r)^2 = algebraMap K (Q a) (trace z + 2*r)*z := by
  have eq := sq_eq_trace_smul_sub_norm z
  rw [h, map_pow, Algebra.smul_def] at eq
  rw [map_add, map_mul, map_ofNat]
  linear_combination eq

theorem split_parity (z : Q a) (hz : IsIntegral ℤ z) (r : (𝓞 K)ˣ)
    (h : z.norm = (r:K)^2) (v : HeightOneSpectrum (𝓞 K))
    (hd : IsSquare (algebraMap K (v.adicCompletion K) a)) :
    IsSquare (v.valuation K (trace z + 2*(r:K))) := by
  let F := v.adicCompletion K
  let w : Valuation F ℤᵐ⁰ := Valued.v
  let i := algebraMap K F
  have wi (x : K) : w (i x) = v.valuation K x := v.valuedAdicCompletion_eq_valuation' x
  obtain ⟨t,ht⟩ := hd
  let e : Q a →ₐ[K] F := QuadraticAlgebra.lift ⟨t, by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one]; exact ht.symm⟩
  have hw : w (e z) = 1 := by
    apply quadratic_unit w (c := i (trace z)) (d := i (z.norm))
    · rw [wi]; exact val_integral v (trace_int z hz)
    · rw [wi, h, map_pow, val_unit, one_pow]
    rw [← map_pow, sq_eq_trace_smul_sub_norm, Algebra.smul_def, map_sub, map_mul,
      AlgHom.commutes, AlgHom.commutes]
  have hh := congrArg (fun x => w (e x)) (sq_identity z _ h)
  rw [map_mul, AlgHom.commutes, w.map_mul, hw, mul_one, map_pow, w.map_pow] at hh
  rw [← wi]
  exact ⟨_,hh.symm.trans (sq _)⟩

theorem trace_parity (z : Q a) (hz : IsIntegral ℤ z) (r : (𝓞 K)ˣ)
    (h : z.norm = (r:K)^2) (v : HeightOneSpectrum (𝓞 K))
    (hv : IsSquare (v.valuation K a))
    (hd : (2:𝓞 K) ∈ v.asIdeal → IsSquare (algebraMap K (v.adicCompletion K) a)) :
    IsSquare (v.valuation K (trace z + 2*(r:K))) := by
  by_cases h2 : (2:𝓞 K) ∈ v.asIdeal
  · exact split_parity z hz r h v (hd h2)
  have hu : v.valuation K (2:K) = 1 := by
    simpa only [map_ofNat] using (v.valuation_eq_one_iff_notMem (K := K)).mpr h2
  have hl := val_integral v (trace_int z hz)
  have ht : v.valuation K (2*(r:K)) = 1 := by rw [map_mul, hu, val_unit, mul_one]
  have hle := (v.valuation K).map_add_le hl ht.le
  rcases hle.eq_or_lt with he|he
  · rw [he]; exact ⟨1,(one_mul _).symm⟩
  have hw : v.valuation K (trace z - 2*(r:K)) = 1 := by
    rw [show trace z - 2*(r:K) = trace z + 2*(r:K) - 2*(2*(r:K)) by ring]
    have hh : v.valuation K (2*(2*(r:K))) = 1 := by rw [map_mul, hu, ht, mul_one]
    rw [(v.valuation K).map_sub_eq_of_lt_right (he.trans_eq hh.symm),hh]
  have hp : (trace z + 2*(r:K))*(trace z - 2*(r:K)) = a*(2*z.im)^2 := by
    rw [norm_def] at h
    rw [trace_def]
    linear_combination 4*h
  rw [← mul_one (v.valuation K (trace z + 2*(r:K))), ← hw, ← map_mul, hp, map_mul, map_pow]
  exact hv.mul (IsSquare.sq _)

def incl (a : K) [Fact (¬ IsSquare a)] : (𝓞 K)ˣ →* (𝓞 (Q a))ˣ :=
  onUnits (algebraMap K (Q a)).toMonoidHom (fun _ h => isIntegral_algebraMap_iff.mpr h)

def down (a : K) [Fact (¬ IsSquare a)] : (𝓞 (Q a))ˣ →* (𝓞 K)ˣ :=
  onUnits QuadraticAlgebra.norm norm_int

omit [NumberField K] in
theorem incl_apply (u : (𝓞 K)ˣ) :
    (incl a u : Q a) = algebraMap K (Q a) (u:K) := onUnits_apply _ _ _

omit [NumberField K] in
theorem down_apply (u : (𝓞 (Q a))ˣ) :
    (down a u : K) = (u : Q a).norm := onUnits_apply _ _ _

theorem cap (hc : Odd (classNumber K)) (ha : a ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K a)) :
    ∃ u, onClasses (incl a) u = 1 ∧ u ≠ 1 := by
  obtain ⟨u,t,ht⟩ := split_unit hc ha hv
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; simp [ht] at ha
  refine ⟨(u : UC K), ?_, ?_⟩
  · rw [onClasses_mk, square_one, incl_apply]
    let i := algebraMap K (Q a)
    have hti := (map_ne_zero_iff i i.injective).mpr ht0
    refine ⟨ω / i t, ?_⟩
    rw [div_mul_div_comm, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
    change i (u:K) = i a / (i t * i t)
    rw [eq_div_iff (mul_ne_zero hti hti), ← sq, ← map_pow, ← map_mul, ← ht]
  · intro h
    apply Fact.out (p := ¬ IsSquare a)
    rw [ht]
    exact ((square_one u).mp h).mul (IsSquare.sq t)

omit [NumberField K] in
theorem lift_square (u : (𝓞 (Q a))ˣ) (v : (𝓞 K)ˣ)
    (h : IsSquare ((u : Q a)*algebraMap K (Q a) (v:K))) :
    (u : UC (Q a)) ∈ (onClasses (incl a)).range := by
  refine ⟨((v⁻¹ : (𝓞 K)ˣ) : UC K), ?_⟩
  rw [onClasses_mk, map_inv, QuotientGroup.mk_inv, inv_eq_iff_mul_eq_one,
    ← QuotientGroup.mk_mul, square_one, coe_mul, incl_apply]
  simpa only [mul_comm] using h

set_option maxHeartbeats 800000 in
theorem kernel (hc : Odd (classNumber K))
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K a))
    (hd : ∀ v : HeightOneSpectrum (𝓞 K), (2:𝓞 K) ∈ v.asIdeal →
      IsSquare (algebraMap K (v.adicCompletion K) a)) :
    (onClasses (down a)).ker ≤ (onClasses (incl a)).range := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H u =>
    rw [MonoidHom.mem_ker, onClasses_mk, QuotientGroup.eq_one_iff]
    rintro ⟨r,hr⟩
    change r^2 = down a u at hr
    have h : (u:Q a).norm = (r:K)^2 := by rw [← down_apply, ← hr, coe_pow]
    let c := trace (u:Q a) + 2*(r:K)
    let i := algebraMap K (Q a)
    have eq : ((u:Q a)+i (r:K))^2 = i c * (u:Q a) := sq_identity _ _ h
    by_cases h0 : c = 0
    · rw [h0, map_zero, zero_mul] at eq
      have hu := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp eq)
      apply lift_square u ((-1)*r)
      rw [coe_mul, coe_neg_one, neg_one_mul, map_neg, hu]
      exact ⟨_,rfl⟩
    obtain ⟨w,t,ht⟩ := split_unit hc h0 (fun v => trace_parity _ (integral u) r h v (hv v) (hd v))
    have ht0 : t ≠ 0 := by intro hz; rw [hz] at ht; simp [ht] at h0
    have hi := (map_ne_zero_iff i i.injective).mpr ht0
    apply lift_square u w
    refine ⟨((u:Q a)+i (r:K))/i t, ?_⟩
    rw [← sq, div_pow, eq, ht, map_mul, map_pow, eq_div_iff (pow_ne_zero 2 hi)]
    change (u:Q a) * i (w:K) * _ = _
    ring

open InfinitePlace

theorem uc_card (K : Type*) [Field K] [NumberField K] :
    Nat.card (UC K) = 2 ^ Fintype.card (InfinitePlace K) := by
  rw [card_of_integer_units, NumberField.Units.finrank_eq, NumberField.Units.rank,
    Nat.sub_add_cancel Fintype.card_pos]

theorem real_of_neg_norm (φ : K →+* ℝ) (z : Q a) (hz : z.norm = -1) :
    0 < nrRealPlaces (Q a) := by
  classical
  let : Algebra K ℝ := φ.toAlgebra
  have ha : 0 < φ a := by
    have he := congrArg φ hz
    rw [norm_def, map_sub, map_add, map_mul, map_mul, map_mul, map_zero, zero_mul,
      zero_mul, add_zero, map_mul, map_mul, map_neg, map_one] at he
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (φ z.im))
    nlinarith
  let e : Q a →ₐ[K] ℝ := QuadraticAlgebra.lift ⟨Real.sqrt (φ a), by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one, ← sq, Real.sq_sqrt ha.le]
    rfl⟩
  let f : Q a →+* ℂ := Complex.ofRealHom.comp e.toRingHom
  refine Fintype.card_pos_iff.mpr ⟨⟨InfinitePlace.mk f, isReal_mk_iff.mpr ?_⟩⟩
  rw [ComplexEmbedding.isReal_iff]
  apply RingHom.ext
  intro x
  change starRingEnd ℂ ((e x:ℝ):ℂ) = _
  simp [f]

omit [NumberField K] in
theorem neg_norm (hs : Function.Surjective (onClasses (down a))) :
    ∃ z : Q a, z.norm = -1 := by
  obtain ⟨x,hx⟩ := hs ((-1 : (𝓞 K)ˣ) : UC K)
  induction x using QuotientGroup.induction_on with
  | H u =>
    rw [onClasses_mk] at hx
    have he : ((down a u * (-1) : (𝓞 K)ˣ) : UC K) = 1 := by
      rw [QuotientGroup.mk_mul, hx, ← QuotientGroup.mk_mul, neg_mul_neg, one_mul,
        QuotientGroup.mk_one]
    obtain ⟨r,hr⟩ := (square_one _).mp he
    have hne := coe_ne_zero (down a u * (-1))
    have hr0 : r ≠ 0 := fun h => hne (by rw [hr, h, zero_mul])
    rw [coe_mul, down_apply, coe_neg_one] at hr
    refine ⟨(u:Q a) / algebraMap K (Q a) r, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 2 hr0)
    have hi := (map_ne_zero_iff (algebraMap K (Q a)) (algebraMap K (Q a)).injective).mpr hr0
    rw [← QuadraticAlgebra.norm_algebraMap (a := a) (b := 0) r, ← map_mul,
      div_mul_cancel₀ _ hi, QuadraticAlgebra.norm_algebraMap]
    linear_combination -hr

theorem card_base (h : Module.finrank ℚ K = 37) (hr : nrRealPlaces K = 1) :
    Nat.card (UC K) = 2^19 := by
  have hh := card_add_two_mul_card_eq_rank K
  have h' : nrRealPlaces K + nrComplexPlaces K = 19 := by omega
  rw [uc_card, card_eq_nrRealPlaces_add_nrComplexPlaces, h']

theorem count_real (h : Module.finrank ℚ K = 74) :
    2^37 ≤ Nat.card (UC K) ∧ (Nat.card (UC K) = 2^37 → ¬ 0 < nrRealPlaces K) := by
  have hh := card_add_two_mul_card_eq_rank K
  have h' : 37 ≤ nrRealPlaces K + nrComplexPlaces K := by omega
  have h'' : 0 < nrRealPlaces K → 37 < nrRealPlaces K + nrComplexPlaces K := by omega
  rw [uc_card, card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact ⟨Nat.pow_le_pow_right (by decide : 0 < 2) h',
    fun he hp => (Nat.pow_lt_pow_right (by decide : 1 < 2) (h'' hp)).ne he.symm⟩

omit [Fact (¬ IsSquare a)] in
theorem degree_double (h : Module.finrank ℚ K = 37) :
    Module.finrank ℚ (Q a) = 74 := by
  rw [← Module.finrank_mul_finrank ℚ K (Q a), h, finrank_eq_two]

theorem real_impossible (hr : nrRealPlaces K = 1)
    (hs : Function.Surjective (onClasses (down a))) (hk : Module.finrank ℚ K = 37)
    (he : Nat.card (UC (Q a)) = 2^37) : False := by
  classical
  obtain ⟨z,hz⟩ := neg_norm hs
  have hr' : 0 < nrRealPlaces K := Nat.zero_lt_one.trans_eq hr.symm
  obtain ⟨v,hv'⟩ := Fintype.card_pos_iff.mp hr'
  exact (count_real (K := Q a) (degree_double (a := a) hk)).2 he
    (real_of_neg_norm (embedding_of_isReal hv') z hz)

theorem unit_bound (a : K) [Fact (¬ IsSquare a)]
    (hcap : ∃ u, onClasses (incl a) u = 1 ∧ u ≠ 1)
    (hker : (onClasses (down a)).ker ≤ (onClasses (incl a)).range)
    (hA : Nat.card (UC K) = 2^19)
    (hL : 2^37 ≤ Nat.card (UC (Q a))) :
    Function.Surjective (onClasses (down a)) ∧ Nat.card (UC (Q a)) = 2^37 :=
  @count_bound (UC K) (UC (Q a)) (inferInstance) (inferInstance)
    (finite_uc K) (finite_uc (Q a)) (onClasses (incl a)) (onClasses (down a)) hcap hker hA hL

theorem descent (hc : Odd (classNumber K)) (ha : a ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K a))
    (hd : ∀ v : HeightOneSpectrum (𝓞 K), (2:𝓞 K) ∈ v.asIdeal →
      IsSquare (algebraMap K (v.adicCompletion K) a))
    (hk : Module.finrank ℚ K = 37) (hr : nrRealPlaces K = 1) : False := by
  have hA := card_base hk hr
  have hL := (count_real (K := Q a) (degree_double (a := a) hk)).1
  have aux := unit_bound a (cap hc ha hv) (kernel (a := a) hc hv hd) hA hL
  exact real_impossible (a := a) hr aux.1 hk aux.2

end F537Curve.UnitDescent

