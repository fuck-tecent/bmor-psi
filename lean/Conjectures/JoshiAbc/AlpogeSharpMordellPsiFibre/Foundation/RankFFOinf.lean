import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFDefs
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdGen
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFPlaces

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFOinf at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

section OinfDVR

variable {k : Type} [Field k]

lemma mem_Oinf_iff_deg (c : RatFunc k) : c ∈ Oinf k ↔ c = 0 ∨ c.intDegree ≤ 0 := by
  classical
  unfold Oinf
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation_apply]
  by_cases hc : c = 0
  · simp [hc, RatFunc.InftyValuation.map_zero']
  · rw [RatFunc.inftyValuation_of_ne_zero k hc]
    simp [hc]

lemma intDegree_X_pow' (n : ℕ) : (RatFunc.X ^ n : RatFunc k).intDegree = n := by
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]

lemma Oinf_X_inv_mem : (RatFunc.X⁻¹ : RatFunc k) ∈ Oinf k := by
  rw [mem_Oinf_iff_deg, RatFunc.intDegree_inv, RatFunc.intDegree_X]; right; norm_num

lemma Oinf_isUnit_iff {u : Oinf k} : IsUnit u ↔ (u : RatFunc k) ≠ 0 ∧ (u : RatFunc k).intDegree = 0 := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hv' : (u : RatFunc k) * (v : RatFunc k) = 1 := by
      have := congrArg (fun z : Oinf k => (z : RatFunc k)) hv; simpa using this
    have hu0 : (u : RatFunc k) ≠ 0 := by intro h; rw [h, zero_mul] at hv'; exact zero_ne_one hv'
    have hv0 : (v : RatFunc k) ≠ 0 := by intro h; rw [h, mul_zero] at hv'; exact zero_ne_one hv'
    have h1 := RatFunc.intDegree_mul hu0 hv0
    rw [hv', RatFunc.intDegree_one] at h1
    have hu1 := (mem_Oinf_iff_deg _).1 u.2
    have hv1 := (mem_Oinf_iff_deg _).1 v.2
    refine ⟨hu0, ?_⟩
    rcases hu1 with h | h
    · exact absurd h hu0
    rcases hv1 with h' | h'
    · exact absurd h' hv0
    omega
  · rintro ⟨hu0, hd⟩
    have hinv : (u : RatFunc k)⁻¹ ∈ Oinf k := by
      rw [mem_Oinf_iff_deg, RatFunc.intDegree_inv, hd]; right; norm_num
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, ?_⟩
    ext; simp [hu0]

/-- the uniformizer 1/X of Oinf -/
def piInf : Oinf k := ⟨RatFunc.X⁻¹, Oinf_X_inv_mem⟩

lemma piInf_ne_zero : (piInf : Oinf k) ≠ 0 := by
  intro h
  have := congrArg (fun z : Oinf k => (z : RatFunc k)) h
  simp [piInf, RatFunc.X_ne_zero] at this

lemma coe_piInf_pow (n : ℕ) : ((piInf ^ n : Oinf k) : RatFunc k) = (RatFunc.X ^ n)⁻¹ := by
  simp [piInf, inv_pow]

lemma Oinf_hasFact : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization (Oinf k) := by
  refine ⟨piInf, ?_, ?_⟩
  · constructor
    · rw [Oinf_isUnit_iff]
      simp [piInf, RatFunc.intDegree_inv, RatFunc.intDegree_X]
    · intro a b hab
      have hab' : (a : RatFunc k) * (b : RatFunc k) = RatFunc.X⁻¹ := by
        have := congrArg (fun z : Oinf k => (z : RatFunc k)) hab; simpa [piInf] using this.symm
      have ha0 : (a : RatFunc k) ≠ 0 := by
        intro h; rw [h, zero_mul] at hab'; exact inv_ne_zero RatFunc.X_ne_zero hab'.symm
      have hb0 : (b : RatFunc k) ≠ 0 := by
        intro h; rw [h, mul_zero] at hab'; exact inv_ne_zero RatFunc.X_ne_zero hab'.symm
      have hd := RatFunc.intDegree_mul ha0 hb0
      rw [hab', RatFunc.intDegree_inv, RatFunc.intDegree_X] at hd
      have ha1 := ((mem_Oinf_iff_deg _).1 a.2).resolve_left ha0
      have hb1 := ((mem_Oinf_iff_deg _).1 b.2).resolve_left hb0
      by_cases h : (a : RatFunc k).intDegree = 0
      · left; exact Oinf_isUnit_iff.2 ⟨ha0, h⟩
      · right; exact Oinf_isUnit_iff.2 ⟨hb0, by omega⟩
  · intro x hx
    have hx0 : (x : RatFunc k) ≠ 0 := by
      intro h; apply hx; ext; simpa using h
    have hx1 := ((mem_Oinf_iff_deg _).1 x.2).resolve_left hx0
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (x : RatFunc k).intDegree = -n := ⟨(-(x : RatFunc k).intDegree).toNat, by omega⟩
    refine ⟨n, ?_⟩
    have hXn : (RatFunc.X ^ n : RatFunc k) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    have hmem : (x : RatFunc k) * RatFunc.X ^ n ∈ Oinf k := by
      rw [mem_Oinf_iff_deg, RatFunc.intDegree_mul hx0 hXn, intDegree_X_pow']; right; omega
    have hu : IsUnit (⟨_, hmem⟩ : Oinf k) := by
      rw [Oinf_isUnit_iff]
      refine ⟨mul_ne_zero hx0 hXn, ?_⟩
      show ((x : RatFunc k) * RatFunc.X ^ n).intDegree = 0
      rw [RatFunc.intDegree_mul hx0 hXn, intDegree_X_pow']; omega
    refine ⟨hu.unit, ?_⟩
    ext
    simp only [IsUnit.unit_spec, MulMemClass.coe_mul, coe_piInf_pow]
    field_simp

instance Oinf_isDVR : IsDiscreteValuationRing (Oinf k) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization Oinf_hasFact

instance Oinf_isDedekind : IsDedekindDomain (Oinf k) := inferInstance

end OinfDVR

section Inst

variable (k K : Type) [Field k] [Field K] [Algebra (RatFunc k) K]

/-- k[X] acts on K through k(t) -/
instance (priority := 10) algPolyK : Algebra k[X] K :=
  ((algebraMap (RatFunc k) K).comp (algebraMap k[X] (RatFunc k))).toAlgebra

instance towerPolyK : IsScalarTower k[X] (RatFunc k) K := by
  constructor
  intro p f x
  rw [Algebra.smul_def p f, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
  rfl

/-- Oinf acts on K through k(t) -/
instance (priority := 10) algOinfK : Algebra (Oinf k) K :=
  ((algebraMap (RatFunc k) K).comp (algebraMap (Oinf k) (RatFunc k))).toAlgebra

/-- a cheap path to the scalar action of Oinf on k(t) -/
instance smulOinfRat : SMul (Oinf k) (RatFunc k) := Algebra.toSMul

instance towerOinfK : IsScalarTower (Oinf k) (RatFunc k) K := by
  constructor
  intro p f x
  rw [Algebra.smul_def p f, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
  rfl

variable [FiniteDimensional (RatFunc k) K] [Algebra.IsSeparable (RatFunc k) K]

instance Sfin_dedekind : IsDedekindDomain (integralClosure k[X] K) :=
  integralClosure.isDedekindDomain k[X] (RatFunc k) K

instance Sinf_dedekind : IsDedekindDomain (integralClosure (Oinf k) K) :=
  integralClosure.isDedekindDomain (Oinf k) (RatFunc k) K

instance Sfin_frac : IsFractionRing (integralClosure k[X] K) K :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc k) K

instance Sinf_frac : IsFractionRing (integralClosure (Oinf k) K) K :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc k) K

end Inst

section Places

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

lemma algebraMap_C_eq (a : k) : algebraMap k[X] K (Polynomial.C a) = algebraMap k K a := by
  show algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) (Polynomial.C a)) = _
  rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]

omit [Algebra k K] [IsScalarTower k (RatFunc k) K] in
lemma algebraMap_X_eq : algebraMap k[X] K Polynomial.X = tt k K := by
  show algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) Polynomial.X) = _
  rw [RatFunc.algebraMap_X]; rfl

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
lemma aeval_mem_of {R : ValuationSubring K} (hk : ∀ a : k, algebraMap k K a ∈ R) {x : K}
    (hx : x ∈ R) (p : k[X]) : aeval x p ∈ R := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (hk a) (pow_mem hx n)

theorem plA_poly_iff (R : ValuationSubring K) : PlA k[X] R ↔ IsPlace k K R ∧ tt k K ∈ R := by
  constructor
  · rintro ⟨hR, hA⟩
    refine ⟨⟨fun a => ?_, hR⟩, ?_⟩
    · rw [← algebraMap_C_eq]; exact hA _
    · rw [← algebraMap_X_eq]; exact hA _
  · rintro ⟨⟨hk, hR⟩, ht⟩
    refine ⟨hR, fun p => ?_⟩
    show algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) p) ∈ R
    rw [algebraMap_poly_eq_aeval]
    exact aeval_mem_of hk ht p

lemma vs_inv_mem_of_unit_add {R : ValuationSubring K} {a b : K} (ha0 : a ≠ 0) (ha : a ∈ R)
    (ha' : a⁻¹ ∈ R) (hb : b ∈ R.nonunits) : (a + b)⁻¹ ∈ R := by
  have hva : R.valuation a = 1 := by
    have h1 := (R.valuation_le_one_iff a).2 ha
    have h2 := (R.valuation_le_one_iff a⁻¹).2 ha'
    refine le_antisymm h1 ?_
    calc (1 : _) = R.valuation (a * a⁻¹) := by rw [mul_inv_cancel₀ ha0, map_one]
      _ = R.valuation a * R.valuation a⁻¹ := map_mul _ _ _
      _ ≤ R.valuation a * 1 := by gcongr
      _ = R.valuation a := mul_one _
  rw [ValuationSubring.mem_nonunits_iff] at hb
  have hv : R.valuation (a + b) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hva]; exact hb), hva]
  rw [← R.valuation_le_one_iff, map_inv₀, hv, inv_one]

lemma oinf_image_mem {R : ValuationSubring K} (hk : ∀ a : k, algebraMap k K a ∈ R)
    (ht : tt k K ∉ R) (c : RatFunc k) (hc : c ∈ Oinf k) : algebraMap (RatFunc k) K c ∈ R := by
  have ht0 : tt k K ≠ 0 := by intro h; rw [h] at ht; exact ht R.zero_mem
  let : Invertible (tt k K) := invertibleOfNonzero ht0
  have hsn : (tt k K)⁻¹ ∈ R.nonunits := vs_inv_mem_nonunits ht
  have hs : (tt k K)⁻¹ ∈ R := vs_nonunits_mem hsn
  set N := c.denom.natDegree
  have hnN : c.num.natDegree ≤ N := by
    rcases (mem_Oinf_iff_deg c).1 hc with h | h
    · simp [h]
    · unfold RatFunc.intDegree at h; omega
  have key : ∀ p : k[X], p.natDegree ≤ N →
      algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) p) =
        aeval (tt k K)⁻¹ (reflect N p) * tt k K ^ N := by
    intro p hp
    rw [algebraMap_poly_eq_aeval, aeval_def, aeval_def, ← invOf_eq_inv,
      eval₂_reflect_mul_pow _ _ _ _ hp]
  have hA := key _ hnN
  have hB := key _ le_rfl
  rw [← RatFunc.num_div_denom c, map_div₀, hA, hB, mul_div_mul_right _ _ (pow_ne_zero _ ht0),
    div_eq_mul_inv]
  refine mul_mem (aeval_mem_of hk hs _) ?_
  set q := reflect N c.denom
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.2 (RatFunc.denom_ne_zero c)
  have hsplit : aeval (tt k K)⁻¹ q =
      algebraMap k K (q.coeff 0) + aeval (tt k K)⁻¹ q.divX * (tt k K)⁻¹ := by
    conv_lhs => rw [← divX_mul_X_add q]
    rw [map_add, map_mul, aeval_X, aeval_C, add_comm]
  rw [hsplit]
  refine vs_inv_mem_of_unit_add ?_ (hk _) ?_ ?_
  · exact (map_ne_zero_iff _ (algebraMap k K).injective).2 hq0
  · rw [← map_inv₀]; exact hk _
  · exact vs_mul_mem_nonunits (aeval_mem_of hk hs _) hsn

theorem plA_Oinf_iff [FiniteDimensional (RatFunc k) K] (R : ValuationSubring K) :
    PlA (Oinf k) R ↔ IsPlace k K R ∧ tt k K ∉ R := by
  have hkO : ∀ a : k, algebraMap k K a =
      algebraMap (Oinf k) K ⟨algebraMap k (RatFunc k) a, algebraMap_mem_Oinf a⟩ := by
    intro a
    show _ = algebraMap (RatFunc k) K (algebraMap k (RatFunc k) a)
    rw [← IsScalarTower.algebraMap_apply]
  constructor
  · rintro ⟨hR, hA⟩
    have hk : ∀ a : k, algebraMap k K a ∈ R := fun a => by rw [hkO]; exact hA _
    refine ⟨⟨hk, hR⟩, fun ht => hR ?_⟩
    have hs : (tt k K)⁻¹ ∈ R := by
      have := hA ⟨_, Oinf_X_inv_mem⟩
      change algebraMap (RatFunc k) K RatFunc.X⁻¹ ∈ R at this
      rwa [map_inv₀] at this
    have hall : ∀ f : RatFunc k, algebraMap (RatFunc k) K f ∈ R := by
      intro f
      by_cases hf : f = 0
      · rw [hf, map_zero]; exact R.zero_mem
      obtain ⟨m, hm⟩ : ∃ m : ℕ, f.intDegree ≤ m := ⟨f.intDegree.toNat, Int.self_le_toNat _⟩
      have hXm : (RatFunc.X ^ m : RatFunc k) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
      have hg : f * (RatFunc.X ^ m)⁻¹ ∈ Oinf k := by
        rw [mem_Oinf_iff_deg, RatFunc.intDegree_mul hf (inv_ne_zero hXm), RatFunc.intDegree_inv,
          intDegree_X_pow']
        right; omega
      have hfe : f = f * (RatFunc.X ^ m)⁻¹ * RatFunc.X ^ m := by field_simp
      rw [hfe, map_mul]
      refine mul_mem (hA ⟨_, hg⟩) ?_
      rw [map_pow]; exact pow_mem ht m
    rw [eq_top_iff]
    intro x _
    exact mem_of_isIntegral_of_le (A := RatFunc k) hall x (Algebra.IsIntegral.isIntegral x)
  · rintro ⟨⟨hk, hR⟩, ht⟩
    exact ⟨hR, fun c => oinf_image_mem hk ht c c.2⟩

end Places

end

end PsiFibrePluriRank
