import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFPlaces
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdGen
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFOinf
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFInt

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFUnit at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

namespace FFUnitAux

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

/-- z lies in R and its differential lies in R dt -/
def Good (R : ValuationSubring K) (z : K) : Prop :=
  z ∈ R ∧ ∃ r ∈ R, KaehlerDifferential.D k K z = r • KaehlerDifferential.D k K (tt k K)

omit [IsScalarTower k (RatFunc k) K] in
lemma good_add {R : ValuationSubring K} {a b : K} (ha : Good (k := k) R a) (hb : Good (k := k) R b) :
    Good (k := k) R (a + b) := by
  obtain ⟨ha, r, hr, hra⟩ := ha
  obtain ⟨hb, s, hs, hsb⟩ := hb
  exact ⟨add_mem ha hb, r + s, add_mem hr hs, by rw [map_add, hra, hsb, add_smul]⟩

omit [IsScalarTower k (RatFunc k) K] in
lemma good_mul {R : ValuationSubring K} {a b : K} (ha : Good (k := k) R a) (hb : Good (k := k) R b) :
    Good (k := k) R (a * b) := by
  obtain ⟨ha, r, hr, hra⟩ := ha
  obtain ⟨hb, s, hs, hsb⟩ := hb
  refine ⟨mul_mem ha hb, a * s + b * r, add_mem (mul_mem ha hs) (mul_mem hb hr), ?_⟩
  rw [Derivation.leibniz, hra, hsb, smul_smul, smul_smul, add_smul]

omit [IsScalarTower k (RatFunc k) K] in
lemma good_inv {R : ValuationSubring K} {a : K} (ha : Good (k := k) R a) (hinv : a⁻¹ ∈ R) :
    Good (k := k) R a⁻¹ := by
  obtain ⟨ha, r, hr, hra⟩ := ha
  refine ⟨hinv, -(a⁻¹ ^ 2 * r), neg_mem (mul_mem (pow_mem hinv 2) hr), ?_⟩
  rw [Derivation.leibniz_inv, hra, smul_smul, neg_mul, neg_smul]

lemma good_poly {R : ValuationSubring K} (hk : ∀ a : k, algebraMap k K a ∈ R) (ht : tt k K ∈ R)
    (p : k[X]) : Good (k := k) R (algebraMap k[X] K p) := by
  have he : algebraMap k[X] K p = aeval (tt k K) p := algebraMap_poly_eq_aeval p
  rw [he]
  refine ⟨aeval_mem_of hk ht p, aeval (tt k K) (derivative p), aeval_mem_of hk ht _, ?_⟩
  rw [Derivation.map_aeval]

/-- the key local statement: if all of S is good at R then w_R is a unit -/
lemma unit_of_good (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsPlace k K R) (ht : tt k K ∈ R)
    (hall : ∀ u ∈ R, Good (k := k) R u) : wR k K R ∈ R ∧ (wR k K R)⁻¹ ∈ R := by
  obtain ⟨hpi, hgen, hdw, hw0⟩ := FFP_piR hS R hR
  obtain ⟨-, r, hr, hrd⟩ := hall _ hpi
  obtain ⟨r', hr', hrd'⟩ := hgen _ ht
  have hdt := hS.dt_ne
  have h1 : wR k K R = r := by
    have : (wR k K R - r) • KaehlerDifferential.D k K (tt k K) = 0 := by
      rw [sub_smul, ← hdw, hrd, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hdt)
  have h2 : r' * wR k K R = 1 := by
    have : (r' * wR k K R - 1) • KaehlerDifferential.D k K (tt k K) = 0 := by
      rw [sub_smul, one_smul, ← smul_smul, ← hdw, ← hrd', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hdt)
  refine ⟨h1 ▸ hr, ?_⟩
  rw [inv_eq_of_mul_eq_one_left h2]
  exact hr'

omit [IsScalarTower k (RatFunc k) K] in
lemma good_zero (R : ValuationSubring K) : Good (k := k) R 0 :=
  ⟨R.zero_mem, 0, R.zero_mem, by rw [map_zero, zero_smul]⟩

theorem wR_unit_core (hS : FFSetting k K)
    (hfinP : ∀ a : k[X], algebraMap k[X] K a ≠ 0 →
      {R : ValuationSubring K | PlA k[X] R ∧ algebraMap k[X] K a ∈ R.nonunits}.Finite)
    (hfinO : ∀ a : Oinf k, algebraMap (Oinf k) K a ≠ 0 →
      {R : ValuationSubring K | PlA (Oinf k) R ∧ algebraMap (Oinf k) K a ∈ R.nonunits}.Finite) :
    {R : ValuationSubring K | IsPlace k K R ∧ ¬ (wR k K R ∈ R ∧ (wR k K R)⁻¹ ∈ R)}.Finite := by
  classical
  have := hS.charZero
  have := hS.fin
  have : CharZero (RatFunc k) := RatFunc.instCharZero
  have : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  have : Module.Finite k[X] (integralClosure k[X] K) :=
    IsIntegralClosure.finite k[X] (RatFunc k) K (integralClosure k[X] K)
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := k[X]) (M := integralClosure k[X] K)
  choose a ha using fun g : integralClosure k[X] K => FFP_span_dt hS (KaehlerDifferential.D k K (g : K))
  obtain ⟨b, hb0, hbint⟩ := exists_integral_multiples k[X] (RatFunc k) (L := K) (G.image fun g => a g)
  have hbK : algebraMap k[X] K b ≠ 0 := by
    intro h
    apply hb0
    have hinj : Function.Injective (algebraMap k[X] K) :=
      (algebraMap (RatFunc k) K).injective.comp (IsFractionRing.injective k[X] (RatFunc k))
    exact hinj (h.trans (map_zero _).symm)
  have hpiK : algebraMap (Oinf k) K piInf = (tt k K)⁻¹ := by
    change algebraMap (RatFunc k) K RatFunc.X⁻¹ = _
    rw [map_inv₀]; rfl
  have htt0 : tt k K ≠ 0 := by
    intro h
    have : (RatFunc.X : RatFunc k) = 0 := (algebraMap (RatFunc k) K).injective (h.trans (map_zero _).symm)
    exact RatFunc.X_ne_zero this
  refine ((hfinP b hbK).union (hfinO piInf (by rw [hpiK]; exact inv_ne_zero htt0))).subset ?_
  rintro R ⟨hP, hbad⟩
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hnot
  obtain ⟨hn1, hn2⟩ := hnot
  by_cases ht : tt k K ∈ R
  swap
  · have hO : PlA (Oinf k) R := (plA_Oinf_iff R).mpr ⟨hP, ht⟩
    apply hn2 hO
    rw [hpiK]
    exact vs_inv_mem_nonunits ht
  have hA : PlA k[X] R := (plA_poly_iff R).mpr ⟨hP, ht⟩
  have hbinv : (algebraMap k[X] K b)⁻¹ ∈ R := vs_unit_of_not_nonunits hbK (hn1 hA)
  apply hbad
  apply unit_of_good hS R hP ht
  -- every element of S is good
  have hSgood : ∀ s : integralClosure k[X] K, Good (k := k) R (s : K) := by
    intro s
    have hs : s ∈ Submodule.span k[X] (G : Set (integralClosure k[X] K)) := by rw [hG]; trivial
    induction hs using Submodule.span_induction with
    | mem g hg =>
      refine ⟨S_mem_of_PlA (S := integralClosure k[X] K) hA g, a g, ?_, ha g⟩
      have hint := hbint (a g) (Finset.mem_image_of_mem _ hg)
      have h1 : b • a g ∈ R := mem_of_isIntegral_of_le hA.2 _ hint
      rw [Algebra.smul_def] at h1
      have : a g = (algebraMap k[X] K b)⁻¹ * (algebraMap k[X] K b * a g) := by
        rw [← mul_assoc, inv_mul_cancel₀ hbK, one_mul]
      rw [this]
      exact mul_mem hbinv h1
    | zero => exact good_zero R
    | add x y _ _ hx hy => exact good_add hx hy
    | smul c x _ hx =>
      have : ((c • x : integralClosure k[X] K) : K) = algebraMap k[X] K c * (x : K) := by
        rw [← Algebra.smul_def]; rfl
      rw [this]
      exact good_mul (good_poly hP.1 ht c) hx
  intro u hu
  obtain ⟨x, v, hv, rfl⟩ := (mem_iff_exists_frac (S := integralClosure k[X] K) hA u).mp hu
  have hv0 : algebraMap (integralClosure k[X] K) K v ≠ 0 := by
    intro h0
    apply hv
    rw [mem_primeOf, h0, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one
  exact good_mul (hSgood x) (good_inv (hSgood v) (vs_unit_of_not_nonunits hv0 hv))

end FFUnitAux

open FFUnitAux in
theorem FFP_wR_unit {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] (hS : FFSetting k K) :
    {R : ValuationSubring K | IsPlace k K R ∧ ¬ (wR k K R ∈ R ∧ (wR k K R)⁻¹ ∈ R)}.Finite := by
  have := hS.charZero
  have := hS.fin
  have : CharZero (RatFunc k) := RatFunc.instCharZero
  have : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  exact wR_unit_core hS (fun a ha => finite_PlA_mem (integralClosure k[X] K) a ha)
    (fun a ha => finite_PlA_mem (integralClosure (Oinf k) K) a ha)

end

end PsiFibrePluriRank
