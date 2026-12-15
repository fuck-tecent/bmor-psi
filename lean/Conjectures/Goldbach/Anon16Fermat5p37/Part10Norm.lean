import Conjectures.Goldbach.Anon16Fermat5p37.Part10Quad

noncomputable section
namespace F537Curve.UnitDescent
open NumberField NumberField.Units IsDedekindDomain QuadraticAlgebra InfinitePlace
open scoped NumberField WithZero

theorem class_sq {K : Type*} [Field K] (x : UC K) : x*x = 1 := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, square_one, coe_mul]
    exact ⟨_,rfl⟩

theorem bound_kernel {A B : Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B]
    (i : A →* B) (n : B →* A) (hi : ∃ u, i u = 1 ∧ u ≠ 1)
    (hn : ∀ x ∈ n.ker, x ∉ i.range → ∀ y ∈ n.ker, y ∉ i.range → x*y ∈ i.range)
    (hA : Nat.card A = 2^19) (hB : 2^38 ≤ Nat.card B) :
    Function.Surjective n := by
  classical
  obtain ⟨u,hu,hne⟩ := hi
  let : Nontrivial i.ker := ⟨⟨⟨u,hu⟩,1, fun e => hne (congrArg Subtype.val e)⟩⟩
  have h2 : 2 ≤ Nat.card i.ker := by
    let := Fintype.ofFinite i.ker
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hi' := Nat.mul_le_mul_right (Nat.card i.range) h2
  rw [cardinality, hA] at hi'
  have hk : Nat.card n.ker ≤ 2 * Nat.card i.range := by
    by_cases h : n.ker ≤ i.range
    · have := Nat.card_le_card_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
      omega
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp h
    let f (x : n.ker) : Bool × i.range :=
      if hx : (x:B) ∈ i.range then (true, ⟨x,hx⟩) else
        (false,⟨z*(x:B),hn z hz hz' x x.property hx⟩)
    have hf : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      split_ifs at hxy <;> simp_all only [Prod.mk.injEq, Subtype.mk.injEq,
        mul_right_inj, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and,
        Subtype.val_inj]
    simpa only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool] using
      Nat.card_le_card_of_injective f hf
  have hk' : Nat.card n.ker ≤ 2^19 := by omega
  have hk'' := Nat.mul_le_mul_right (Nat.card n.range) hk'
  rw [cardinality] at hk''
  intro x
  obtain ⟨y,hy⟩ := (Function.Injective.bijective_of_nat_card_le
    (f := fun a : n.range => (a:A)) Subtype.val_injective (by rw [hA]; omega)).2 x
  exact hy ▸ y.property

open WithZero in
theorem odd_mul_odd {x y : ℤᵐ⁰} (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) :
    IsSquare (x*y) := by
  have h (z : ℤᵐ⁰) (hz : ¬ IsSquare z) : ∃ k : ℤ, z = exp (2*k+1) := by
    have h0 : z ≠ 0 := by rintro rfl; exact hz ⟨0,(zero_mul _).symm⟩
    rw [← exp_log h0] at hz ⊢
    refine ⟨log z / 2, congrArg exp ?_⟩
    by_contra he
    apply hz
    refine ⟨exp (log z / 2), ?_⟩
    rw [← exp_add, exp_inj]
    omega
  obtain ⟨m,rfl⟩ := h x hx
  obtain ⟨n,rfl⟩ := h y hy
  refine ⟨exp (m+n+1), ?_⟩
  rw [← exp_add, ← exp_add, exp_inj]
  ring

variable {K : Type*} [Field K] [NumberField K] {a : K} [Fact (¬ IsSquare a)]
local instance quadNumberFieldN : NumberField (Q a) := NumberField.of_module_finite K (Q a)

theorem lift_even (hc : Odd (classNumber K)) (u : (𝓞 (Q a))ˣ)
    (c : K) (h0 : c ≠ 0) (hs : IsSquare ((u : Q a)*algebraMap K (Q a) c))
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K c)) :
    (u : UC (Q a)) ∈ (onClasses (incl a)).range := by
  obtain ⟨w,t,ht⟩ := split_unit hc h0 hv
  have ht0 : t ≠ 0 := by intro hz; rw [hz] at ht; simp [ht] at h0
  have hi := (map_ne_zero_iff (algebraMap K (Q a)) (algebraMap K (Q a)).injective).mpr ht0
  apply lift_square u w
  rw [ht, map_mul, map_pow, ← mul_assoc] at hs
  have hh := hs.div (IsSquare.sq (algebraMap K (Q a) t))
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero 2 hi)] at hh

theorem outside (hc : Odd (classNumber K))
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K a))
    (x : UC (Q a)) (hx : x ∈ (onClasses (down a)).ker)
    (hx' : x ∉ (onClasses (incl a)).range) :
    ∃ (u : (𝓞 (Q a))ˣ) (c : K), x = (u : UC (Q a)) ∧ c ≠ 0 ∧
      IsSquare ((u:Q a)*algebraMap K (Q a) c) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), (2:𝓞 K) ∉ v.asIdeal → IsSquare (v.valuation K c)) ∧
      ¬ ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K c) := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    rw [MonoidHom.mem_ker, onClasses_mk, QuotientGroup.eq_one_iff] at hx
    obtain ⟨r,hr⟩ := hx
    change r^2 = down a u at hr
    have h : (u:Q a).norm = (r:K)^2 := by rw [← down_apply, ← hr, coe_pow]
    let c := trace (u:Q a) + 2*(r:K)
    let i := algebraMap K (Q a)
    have eq : ((u:Q a)+i (r:K))^2 = i c * (u:Q a) := sq_identity _ _ h
    have h0 : c ≠ 0 := by
      intro he
      rw [he, map_zero, zero_mul] at eq
      have hu := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp eq)
      apply hx'
      apply lift_square u ((-1)*r)
      rw [coe_mul, coe_neg_one, neg_one_mul, map_neg, hu]
      exact ⟨_,rfl⟩
    have hs : IsSquare ((u:Q a)*i c) := by
      rw [mul_comm, ← eq]
      exact IsSquare.sq _
    exact ⟨u,c,rfl,h0,hs,
      fun v h2 => trace_parity _ (integral u) r h v (hv v) (fun h' => (h2 h').elim),
      fun hh => hx' (lift_even hc u c h0 hs hh)⟩

theorem two_cosets (hc : Odd (classNumber K))
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K a))
    (hd : ∀ v w : HeightOneSpectrum (𝓞 K), (2:𝓞 K) ∈ v.asIdeal →
      (2:𝓞 K) ∈ w.asIdeal → v = w)
    (x : UC (Q a)) (hx : x ∈ (onClasses (down a)).ker)
    (hx' : x ∉ (onClasses (incl a)).range)
    (y : UC (Q a)) (hy : y ∈ (onClasses (down a)).ker)
    (hy' : y ∉ (onClasses (incl a)).range) :
    x*y ∈ (onClasses (incl a)).range := by
  obtain ⟨u,c,rfl,hc0,hu,hout,hbad⟩ := outside hc hv x hx hx'
  obtain ⟨w,d,rfl,hd0,hw,hout',hbad'⟩ := outside hc hv y hy hy'
  rw [← QuotientGroup.mk_mul]
  apply lift_even hc (u*w) (c*d) (mul_ne_zero hc0 hd0)
  · rw [coe_mul, map_mul, mul_mul_mul_comm]
    exact hu.mul hw
  intro v
  rw [map_mul]
  by_cases h2 : (2:𝓞 K) ∈ v.asIdeal
  · obtain ⟨p,hp⟩ := not_forall.mp hbad
    obtain ⟨q,hq⟩ := not_forall.mp hbad'
    have ep := hd p v (by by_contra hi; exact hp (hout _ hi)) h2
    have eq := hd q v (by by_contra hi; exact hq (hout' _ hi)) h2
    rw [ep] at hp
    rw [eq] at hq
    exact odd_mul_odd hp hq
  exact (hout _ h2).mul (hout' _ h2)

theorem real_of_pos (φ : K →+* ℝ) (ha : 0 < φ a) :
    0 < nrRealPlaces (Q a) := by
  classical
  let : Algebra K ℝ := φ.toAlgebra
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


theorem lower (h : Module.finrank ℚ K = 74) (hr : 0 < nrRealPlaces K) :
    2^38 ≤ Nat.card (UC K) := by
  have hh := card_add_two_mul_card_eq_rank K
  have h' : 38 ≤ nrRealPlaces K + nrComplexPlaces K := by omega
  rw [uc_card, card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h'

theorem full_norm (hc : Odd (classNumber K)) (ha : a ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K a))
    (hd : ∀ v w : HeightOneSpectrum (𝓞 K), (2:𝓞 K) ∈ v.asIdeal →
      (2:𝓞 K) ∈ w.asIdeal → v = w)
    (hk : Module.finrank ℚ K = 37) (hr : nrRealPlaces K = 1)
    (φ : K →+* ℝ) (hp : 0 < φ a) :
    Function.Surjective (onClasses (down a)) := by
  have hA := card_base hk hr
  have hL := lower (K := Q a) (degree_double (a := a) hk) (real_of_pos φ hp)
  exact @bound_kernel (UC K) (UC (Q a)) (inferInstance) (inferInstance)
    (finite_uc K) (finite_uc (Q a)) (onClasses (incl a)) (onClasses (down a))
    (cap hc ha hv) (two_cosets hc hv hd) hA hL

omit [NumberField K] in
theorem norm_rep (hs : Function.Surjective (onClasses (down a)))
    (u : (𝓞 K)ˣ) : ∃ x y : K, x^2 - a*y^2 = (u:K) := by
  obtain ⟨x,hx⟩ := hs ((u⁻¹ : (𝓞 K)ˣ) : UC K)
  induction x using QuotientGroup.induction_on with
  | H w =>
    rw [onClasses_mk] at hx
    have he : ((down a w * u : (𝓞 K)ˣ) : UC K) = 1 := by
      rw [QuotientGroup.mk_mul, hx, ← QuotientGroup.mk_mul, inv_mul_cancel,
        QuotientGroup.mk_one]
    obtain ⟨r,hr⟩ := (square_one _).mp he
    have hne := coe_ne_zero (down a w * u)
    have hr0 : r ≠ 0 := fun h => hne (by rw [hr, h, zero_mul])
    rw [coe_mul, down_apply, norm_def] at hr
    let z : Q a := w
    change (z.re * z.re + 0 * z.re * z.im - a * z.im * z.im) * (u:K) = _ at hr
    refine ⟨z.re*(u:K)/r,z.im*(u:K)/r,?_⟩
    rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div, div_eq_iff (pow_ne_zero 2 hr0)]
    linear_combination (u:K)*hr

theorem represent_units (hc : Odd (classNumber K)) {t : K} (ht : t ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K t))
    (hd : ∀ v w : HeightOneSpectrum (𝓞 K), (2:𝓞 K) ∈ v.asIdeal →
      (2:𝓞 K) ∈ w.asIdeal → v = w)
    (hk : Module.finrank ℚ K = 37) (hr : nrRealPlaces K = 1)
    (φ : K →+* ℝ) (hp : 0 < φ t)
    (u : (𝓞 K)ˣ) : ∃ x y : K, x^2 - t*y^2 = (u:K) := by
  by_cases h : IsSquare t
  · obtain ⟨r,hr⟩ := h
    have hr0 : r ≠ 0 := fun he => ht (by rw [hr, he, zero_mul])
    refine ⟨((u:K)+1)/2, ((u:K)-1)/(2*r), ?_⟩
    rw [hr]
    field_simp
    ring
  let : Fact (¬ IsSquare t) := ⟨h⟩
  exact norm_rep (full_norm hc ht hv hd hk hr φ hp) u

end F537Curve.UnitDescent

