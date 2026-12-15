import Mathlib

/- Unit coordinates and the fractional ideal count calculation are adapted
from the verified FctCube10.CleanSquareCard and FctCube10.CleanSquareVal.
The class group here need only have odd order. -/
noncomputable section
namespace F537Curve.UnitDescent
open NumberField NumberField.Units IsDedekindDomain Module
open scoped NumberField nonZeroDivisors WithZero

variable (K : Type*) [Field K] [NumberField K]

abbrev UC := (𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 2).range

private def assembleUnits :
    torsion K × Multiplicative (Fin (NumberField.Units.rank K) → ℤ) →* (𝓞 K)ˣ where
  toFun u := u.1 * ∏ i, fundSystem K i ^ (u.2.toAdd i)
  map_one' := by
    change (1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (0 : ℤ) = 1
    simp
  map_mul' a b := by
    change ((a.1 : (𝓞 K)ˣ) * b.1) * ∏ i, fundSystem K i ^ (a.2.toAdd i + b.2.toAdd i) =
      ((a.1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (a.2.toAdd i)) *
      ((b.1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (b.2.toAdd i))
    simp only [zpow_add, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

private def unitCoordinates :
    torsion K × Multiplicative (Fin (NumberField.Units.rank K) → ℤ) ≃* (𝓞 K)ˣ :=
  MulEquiv.ofBijective (assembleUnits K) (by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro x
    obtain ⟨u, hu, hun⟩ := exist_unique_eq_mul_prod K x
    refine ⟨(u.1, Multiplicative.ofAdd u.2), hu.symm, ?_⟩
    intro v hv
    exact hun (v.1, v.2.toAdd) hv.symm)

private theorem squareIndexProduct (A B : Type*) [CommGroup A] [CommGroup B] :
    (powMonoidHom (α := A × B) 2).range.index =
      (powMonoidHom (α := A) 2).range.index * (powMonoidHom (α := B) 2).range.index := by
  rw [← Subgroup.index_prod]
  congr 1
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.1, rfl⟩, ⟨a.2, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a,b), Prod.ext ha hb⟩

private theorem squareIndexFree (r : ℕ) :
    (powMonoidHom (α := Multiplicative (Fin r → ℤ)) 2).range.index = 2 ^ r := by
  rw [← Subgroup.index_toAddSubgroup]
  change (nsmulAddMonoidHom (α := Fin r → ℤ) 2).range.index = 2 ^ r
  rw [AddSubgroup.index_range_nsmul]
  simp

theorem card_of_integer_units :
    Nat.card (UC K) = 2 ^ (finrank ℤ (Additive (𝓞 K)ˣ) + 1) := by
  change Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 2).range) = _
  rw [← Subgroup.index_eq_card, ← (unitCoordinates K).map_range_powMonoidHom 2,
    Subgroup.index_map_equiv, squareIndexProduct, squareIndexFree, finrank_eq,
    IsCyclic.index_powMonoidHom_range, ← torsionOrder, Nat.gcd_eq_right
      (even_iff_two_dvd.mp (even_torsionOrder K)), pow_succ, mul_comm]


section
omit [NumberField K]
open HeightOneSpectrum
open FractionalIdeal hiding div_one
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  [Algebra R K] [IsFractionRing R K]

theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (u : Kˣ) :
    (v.valuationOfNeZero u).toAdd = -count K v (spanSingleton R⁰ (u : K)) := by
  let p := IsLocalization.sec R⁰ (u : K)
  have hc : spanSingleton R⁰ (u : K) =
      spanSingleton R⁰ (algebraMap R K (p.2 : R))⁻¹ * ↑(Ideal.span {p.1}) := by
    rw [coeIdeal_span_singleton, ← map_mul, mul_comm, ← div_eq_mul_inv]
    exact congrArg _ ((div_eq_iff (IsLocalization.map_units K p.2).ne_zero).mpr
      (IsLocalization.sec_spec R⁰ (u : K)).symm).symm
  rw [count_well_defined K v (spanSingleton_ne_zero_iff.mpr u.ne_zero) hc, neg_sub]
  unfold valuationOfNeZero
  change (-((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {p.1})).factors : ℤ) -
    -((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(p.2 : R)})).factors : ℤ)) = _
  exact neg_sub_neg _ _

theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-count K v (spanSingleton R⁰ x)) := by
  let u := Units.mk0 x hx
  change v.valuation K u = WithZero.exp (-count K v (spanSingleton R⁰ (u : K)))
  rw [← toAdd_valuationOfNeZero K, ← valuationOfNeZero_eq]
  rfl


end

variable {K}

theorem unit_of_val {x : K} (hx : x ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x = 1) :
    ∃ u : (𝓞 K)ˣ, (u : K) = x := by
  obtain ⟨a,ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    (fun v => (hv v).le)
  obtain ⟨b,hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x⁻¹
    (fun v => by rw [map_inv₀, hv, inv_one])
  have hab : a*b = 1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx]
  exact ⟨⟨a,b,hab,(mul_comm _ _).trans hab⟩,ha⟩

open FractionalIdeal hiding div_one in
theorem split_unit (hc : Odd (classNumber K)) {x : K} (hx : x ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K x)) :
    ∃ (u : (𝓞 K)ˣ) (t : K), x = (u:K)*t^2 := by
  let J := spanSingleton (𝓞 K)⁰ x
  let e := fun v : HeightOneSpectrum (𝓞 K) => count K v J / 2
  have hs : ∀ᶠ v in Filter.cofinite, e v = 0 :=
    (finite_factors J).mono (fun v h => by simp only [e, h, Int.zero_ediv])
  let I := ∏ᶠ v : HeightOneSpectrum (𝓞 K), (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ e v
  have hI : I ≠ 0 :=
    finprod_ne_zero fun v => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
  have hJ : J ≠ 0 := spanSingleton_ne_zero_iff.mpr hx
  have he (v : HeightOneSpectrum (𝓞 K)) : count K v (I^2) = count K v J := by
    obtain ⟨z,hz⟩ := hv v
    have hz0 : z ≠ 0 := fun h => (v.valuation K).ne_zero_iff.mpr hx (by rw [hz,h,zero_mul])
    rw [valuation_eq_exp_neg_count K v hx, ← WithZero.exp_log hz0, ← WithZero.exp_add,
      WithZero.exp_inj] at hz
    rw [count_pow, show count K v I = e v from count_finprod K v e hs, Nat.cast_ofNat]
    change -count K v J = _ at hz
    dsimp only [e]
    omega
  have hIJ : I^2 = J := by
    have H := finprod_heightOneSpectrum_factorization' K (pow_ne_zero 2 hI)
    simp only [he] at H
    exact H.symm.trans (finprod_heightOneSpectrum_factorization' K hJ)
  let i := Units.mk0 I hI
  have hc2 : ClassGroup.mk K i ^ 2 = 1 := by
    rw [← map_pow, ClassGroup.mk_eq_one_iff]
    change ((I^2 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).IsPrincipal
    rw [hIJ]
    exact (FractionalIdeal.isPrincipal_iff J).mpr ⟨x,rfl⟩
  have hc1 : ClassGroup.mk K i = 1 := by
    have h : ClassGroup.mk K i ^ classNumber K = 1 := pow_card_eq_one
    obtain ⟨k,hk⟩ := hc
    rwa [hk, pow_succ, pow_mul, hc2, one_pow, one_mul] at h
  obtain ⟨t,ht⟩ := (FractionalIdeal.isPrincipal_iff I).mp (ClassGroup.mk_eq_one_iff.mp hc1)
  have ht0 : t ≠ 0 := spanSingleton_ne_zero_iff.mp (ht ▸ hI)
  obtain ⟨u,hu⟩ := unit_of_val (div_ne_zero hx (pow_ne_zero 2 ht0)) (by
    intro v
    rw [(v.valuation K).map_div, div_eq_iff ((v.valuation K).ne_zero_iff.mpr (pow_ne_zero 2 ht0)), one_mul, valuation_eq_exp_neg_count K v hx,
      valuation_eq_exp_neg_count K v (pow_ne_zero 2 ht0), map_pow, ← ht, hIJ])
  exact ⟨u,t,(eq_div_iff (pow_ne_zero 2 ht0)).mp hu |>.symm⟩

omit [NumberField K] in
theorem integral (u : (𝓞 K)ˣ) : IsIntegral ℤ (u:K) := u.val.isIntegral_coe

omit [NumberField K] in
theorem as_unit {x y : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (he : x*y = 1) :
    ∃ u : (𝓞 K)ˣ, (u:K) = x := by
  exact ⟨⟨⟨x,hx⟩, ⟨y,hy⟩, RingOfIntegers.ext he,
    RingOfIntegers.ext ((mul_comm y x).trans he)⟩,rfl⟩

omit [NumberField K] in
theorem square_one (u : (𝓞 K)ˣ) : (u : UC K) = 1 ↔ IsSquare (u:K) := by
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(t:K), by rw [powMonoidHom_apply, coe_pow, sq]⟩
  rintro ⟨x,hx⟩
  let a : 𝓞 K := ⟨x, IsIntegral.of_pow (n := 2) (by decide)
    (by rw [sq, ← hx]; exact integral u)⟩
  have h : a^2 = u.val := by
    apply RingOfIntegers.ext
    rw [sq]
    exact hx.symm
  have hu : IsUnit a := (isUnit_pow_iff (by decide : 2 ≠ (0 : ℕ))).mp (h.symm ▸ u.isUnit)
  refine ⟨hu.unit, Units.ext ?_⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, hu.unit_spec, h]

variable {L : Type*} [Field L] [NumberField L]

def onUnits (φ : K →* L) (h : ∀ x, IsIntegral ℤ x → IsIntegral ℤ (φ x)) :
    (𝓞 K)ˣ →* (𝓞 L)ˣ :=
  let f (u : (𝓞 K)ˣ) := as_unit (h _ (integral u)) (h _ (integral u⁻¹))
    (by rw [← map_mul, ← coe_mul, mul_inv_cancel, coe_one, map_one])
  { toFun := fun u => (f u).choose
    map_one' := coe_injective L (by dsimp only; rw [(f 1).choose_spec, coe_one, coe_one, map_one])
    map_mul' := fun a b => coe_injective L (by dsimp only; rw [(f (a*b)).choose_spec, coe_mul, map_mul, coe_mul, (f a).choose_spec, (f b).choose_spec]) }

omit [NumberField K] [NumberField L] in
theorem onUnits_apply (φ : K →* L) (h : ∀ x, IsIntegral ℤ x → IsIntegral ℤ (φ x))
    (u : (𝓞 K)ˣ) : (onUnits φ h u : L) = φ (u:K) :=
  (as_unit (h _ (integral u)) (h _ (integral u⁻¹))
    (by rw [← map_mul, ← coe_mul, mul_inv_cancel, coe_one, map_one])).choose_spec

def onClasses (φ : (𝓞 K)ˣ →* (𝓞 L)ˣ) : UC K →* UC L :=
  QuotientGroup.map _ _ φ (by
    rintro _ ⟨x,rfl⟩
    exact ⟨φ x, (map_pow φ x 2).symm⟩)

omit [NumberField K] [NumberField L] in
theorem onClasses_mk (φ : (𝓞 K)ˣ →* (𝓞 L)ˣ) (u : (𝓞 K)ˣ) :
    onClasses φ (u : UC K) = (φ u : UC L) := rfl

theorem finite_uc (K : Type*) [Field K] [NumberField K] : Finite (UC K) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_of_integer_units]
  positivity

theorem cardinality {A B : Type*} [CommGroup A] [CommGroup B] (f : A →* B) :
    Nat.card f.ker * Nat.card f.range = Nat.card A := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,
    ← Subgroup.index_eq_card, Subgroup.card_mul_index]

theorem count_bound {A B : Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B]
    (i : A →* B) (n : B →* A) (hi : ∃ u, i u = 1 ∧ u ≠ 1)
    (hn : n.ker ≤ i.range) (hA : Nat.card A = 2^19) (hB : 2^37 ≤ Nat.card B) :
    Function.Surjective n ∧ Nat.card B = 2^37 := by
  obtain ⟨u,hu,hne⟩ := hi
  let : Nontrivial i.ker := ⟨⟨⟨u,hu⟩,1, fun e => hne (congrArg Subtype.val e)⟩⟩
  have h2 : 2 ≤ Nat.card i.ker := by
    let := Fintype.ofFinite i.ker
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hi' := Nat.mul_le_mul_right (Nat.card i.range) h2
  rw [cardinality, hA] at hi'
  have hk : Nat.card n.ker ≤ Nat.card i.range :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hn) (Subgroup.inclusion_injective hn)
  have hk' : Nat.card n.ker ≤ 2^18 := by omega
  have hk'' := Nat.mul_le_mul_right (Nat.card n.range) hk'
  rw [cardinality] at hk''
  have hr := Nat.card_le_card_of_injective (fun x : n.range => (x:A)) Subtype.val_injective
  rw [hA] at hr
  refine ⟨?_,by omega⟩
  intro x
  obtain ⟨y,hy⟩ := (Function.Injective.bijective_of_nat_card_le
    (f := fun a : n.range => (a:A)) Subtype.val_injective (by rw [hA]; omega)).2 x
  exact hy ▸ y.property

end F537Curve.UnitDescent

