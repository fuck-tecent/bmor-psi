import Conjectures.Goldbach.Anon16Fermat5p37.Part10Local
import Conjectures.Goldbach.Anon16Fermat5p37.Part10Elements
import Conjectures.Goldbach.Anon16Fermat5p37.Part10Class
import Conjectures.Goldbach.Anon16Fermat5p37.Part10Tables

/-!
The class number argument uses the verified least-obstruction theorem
from Anon16Fermat5p29.Part2Detect. Part10Basis and Part10Class specialize
the discriminant and residue-degree arguments to this field. Part10Proof
establishes the soundness of the certificates in Part10Tables and Part10HighRows.
The tables are independent of any class group computation used to find their
entries. Their only proof steps are kernel reduction and interval concatenation.

For the local norm tests, Part10Quad and Part10Norm count unit square
classes in quadratic extensions. This yields the required norm representations
for elements of even valuation. Part10Five isolates the remaining twist
and Part10Local checks it and the three curve classes at the dyadic place.
-/
noncomputable section
namespace F537Curve
open NumberField IsDedekindDomain
open scoped NumberField
local instance : Fact (Irreducible f) := ⟨irr⟩

/-- The three norm exclusions at the unique dyadic place. -/
theorem local_tests :
    (zInf ≠ 0 ∧ ¬ Represents V zInf) ∧
    (zOne ≠ 0 ∧ ¬ Represents V zOne) ∧
    (zTwo ≠ 0 ∧ ¬ Represents W zTwo) := by
  exact ⟨LocalTests.excludeInf, LocalTests.excludeV, LocalTests.excludeW⟩

open InfinitePlace in
theorem one_real : nrRealPlaces T = 1 := by
  classical
  have h : 0 < nrRealPlaces T :=
    nrRealPlaces_pos_of_odd_finrank (by rw [dim]; exact ⟨18,rfl⟩)
  apply le_antisymm _ h
  apply Fintype.card_le_one_iff_subsingleton.mpr
  constructor
  rintro ⟨v,hv⟩ ⟨w,hw⟩
  have he : embedding_of_isReal hv = embedding_of_isReal hw := by
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    apply (show Odd (37:ℕ) from ⟨18,rfl⟩).strictMono_pow.injective
    change embedding_of_isReal hv θ ^ 37 = embedding_of_isReal hw θ ^ 37
    rw [← map_pow, ← map_pow, theta_pow]
    simp only [map_neg, map_div₀, map_pow, map_ofNat]
  apply Subtype.ext
  apply embedding_injective
  apply RingHom.ext
  intro x
  exact (embedding_of_isReal_apply hv x).symm.trans
    ((congrArg (fun g : T →+* ℝ => (g x : ℂ)) he).trans (embedding_of_isReal_apply hw x))

theorem only_dyadic (p : HeightOneSpectrum (𝓞 T)) (hp : (2:𝓞 T) ∈ p.asIdeal) :
    dyadic = p := by
  apply HeightOneSpectrum.ext
  apply dyadic.isMaximal.eq_of_le p.isPrime.ne_top
  change Ideal.span {betaInt} ≤ p.asIdeal
  rw [Ideal.span_singleton_le_iff_mem]
  exact p.isPrime.mem_of_pow_mem 37 (by rw [betaInt_pow]; exact hp)

/-- A norm class can be divided by another nonzero norm class. -/
theorem Represents.div {t x y : T} (hx : Represents t x) (hy : Represents t y) (hy0 : y ≠ 0) :
    Represents t (x/y) := by
  obtain ⟨u,v,hu⟩ := hx
  obtain ⟨w,z,hw⟩ := hy
  have hn := (map_ne_zero_iff loc loc.injective).mpr hy0
  refine ⟨(u*w+loc t*v*z)/loc y, (u*z+v*w)/loc y, ?_⟩
  rw [map_div₀, div_pow, div_pow, ← mul_div_assoc, ← sub_div, div_eq_div_iff
    (pow_ne_zero 2 hn) hn, ← hw, ← hu]
  ring

theorem val_factor (t : 𝓞 T) (h : ∃ u v s : 𝓞 T, t = u*s^2 ∧ u*v = 1)
    (p : HeightOneSpectrum (𝓞 T)) : IsSquare (p.valuation T (t:T)) := by
  obtain ⟨u,v,s,rfl,hu⟩ := h
  let w : (𝓞 T)ˣ := ⟨u,v,hu,(mul_comm _ _).trans hu⟩
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_mul, map_pow,
    show p.valuation T (algebraMap (𝓞 T) T u) = 1 from UnitDescent.val_unit p w, one_mul]
  exact IsSquare.sq _

def Test (t : T) : Prop := ∀ a : T, a ≠ 0 →
    (∀ p : HeightOneSpectrum (𝓞 T), IsSquare (p.valuation T a)) → Represents t a

theorem test_of_factor (hc : Odd (classNumber T)) (t : 𝓞 T)
    (h : ∃ u v s : 𝓞 T, t = u*s^2 ∧ u*v = 1)
    (hp : ∀ φ : T →+* ℝ, 0 < φ (t:T)) : Test (t:T) := by
  classical
  obtain ⟨v,hv⟩ := Fintype.card_pos_iff.mp (show 0 < InfinitePlace.nrRealPlaces T by rw [one_real]; decide)
  let φ := InfinitePlace.embedding_of_isReal hv
  have ht : (t:T) ≠ 0 := fun he => (hp φ).ne' (by rw [he, map_zero])
  intro a ha he
  obtain ⟨u,x,hx⟩ := UnitDescent.split_unit hc ha he
  obtain ⟨y,z,hy⟩ := UnitDescent.represent_units hc ht (val_factor t h)
    (fun p q h₁ h₂ => (only_dyadic p h₁).symm.trans (only_dyadic q h₂)) dim one_real φ (hp φ) u
  refine ⟨loc (y*x),loc (z*x), ?_⟩
  rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hx, ← hy]
  congr 1
  ring

theorem test_three (hc : Odd (classNumber T)) : Test U ∧ Test V ∧ Test W := by
  have hb (φ : T →+* ℝ) : 0 < φ β := by
    have hp : (φ β)^37 = 2 := by rw [← map_pow, beta_pow, map_ofNat]
    apply (show Odd (37:ℕ) from ⟨18,rfl⟩).strictMono_pow.lt_iff_lt.mp
    norm_num [hp]
  have hU := test_of_factor hc _ (Factors.factorU betaInt betaInt_pow) (by
    intro φ
    have := hb φ
    simp only [map_add, map_pow, map_one,
      show algebraMap (𝓞 T) T betaInt = β from rfl]
    positivity)
  have hV := test_of_factor hc _ (Factors.factorV betaInt betaInt_pow) (by
    intro φ
    have := hb φ
    simp only [map_add, map_pow, map_one,
      show algebraMap (𝓞 T) T betaInt = β from rfl]
    positivity)
  have hW := test_of_factor hc _ (Factors.factorW betaInt betaInt_pow) (by
    intro φ
    have := hb φ
    simp only [map_add, map_pow, map_one,
      show algebraMap (𝓞 T) T betaInt = β from rfl]
    positivity)
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_add, map_pow, map_one,
    show algebraMap (𝓞 T) T betaInt = β from rfl, U, V, W] using And.intro hU (And.intro hV hW)

theorem reciprocity_of_odd (hc : Odd (classNumber T))
    (a : T) (ha : a ≠ 0) (he : EvenOutside a)
    (hn : IsSquare (Algebra.norm ℚ a)) :
    Represents V a ∧ Represents W a ∧
    (Represents U a → ∀ p : HeightOneSpectrum (𝓞 T), IsSquare (p.valuation T a)) := by
  obtain ⟨hU,hV,hW⟩ := test_three hc
  rcases Five.classify hc ha he hn with h|h
  · exact ⟨hV a ha h, hW a ha h, fun _ => h⟩
  have hd : Five.delta ≠ 0 := by rw [Five.delta_eq]; exact mul_ne_zero Five.qn (pow_ne_zero 2 Five.pn)
  have hn' := mul_ne_zero ha hd
  refine ⟨?_,?_,fun hu => ?_⟩
  · simpa only [mul_div_cancel_right₀ _ hd] using (hV _ hn' h).div LocalTests.deltaV hd
  · simpa only [mul_div_cancel_right₀ _ hd] using (hW _ hn' h).div LocalTests.deltaW hd
  exact (LocalTests.deltaU (by
    simpa only [mul_div_cancel_left₀ _ ha] using (hU _ hn' h).div hu ha)).elim

/-- Only oddness is needed. The conditional computation reported in
Stoll Corollary 7.7 cannot be used as an assumption. -/
theorem odd_class : Odd (NumberField.classNumber T) := by
  exact odd_from_rows Fermat537.CPack.allRows

/-- The even-degree prime above 5 contributes the only possible twist.
Its class passes the tests for V and W and fails the test for U. -/
theorem reciprocity (a : T) (ha : a ≠ 0) (he : EvenOutside a)
    (hn : IsSquare (Algebra.norm ℚ a)) :
    Represents V a ∧ Represents W a ∧
    (Represents U a → ∀ p : HeightOneSpectrum (𝓞 T), IsSquare (p.valuation T a)) := by
  exact reciprocity_of_odd odd_class a ha he hn

/-- Unit square classes and splitting at the unique dyadic prime suffice here. -/
theorem unramified_square (hc : Odd (NumberField.classNumber T))
    (a : T) (ha : a ≠ 0) (hn : IsSquare (Algebra.norm ℚ a))
    (hv : ∀ p : HeightOneSpectrum (𝓞 T), IsSquare (p.valuation T a))
    (hd : IsSquare (loc a)) : IsSquare a := by
  have _ := hn
  by_contra h
  let : Fact (¬ IsSquare a) := ⟨h⟩
  apply UnitDescent.descent hc ha hv _ dim one_real
  intro p hp
  rw [← only_dyadic p hp]
  exact hd

end F537Curve


