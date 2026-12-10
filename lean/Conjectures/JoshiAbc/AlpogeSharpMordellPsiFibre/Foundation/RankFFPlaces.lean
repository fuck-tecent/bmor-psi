import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFDefs

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFPlaces at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

lemma algebraMap_poly_eq_aeval (p : k[X]) :
    algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) p) = aeval (tt k K) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp only [tt, aeval_monomial]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [map_mul, map_pow, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.smul_def, mul_one]

lemma D_ratFunc_mem (c : RatFunc k) :
    KaehlerDifferential.D k K (algebraMap (RatFunc k) K c) ∈
      Submodule.span K {KaehlerDifferential.D k K (tt k K)} := by
  set T := Submodule.span K {KaehlerDifferential.D k K (tt k K)}
  have hpoly : ∀ p : k[X], KaehlerDifferential.D k K (algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) p)) ∈ T := by
    intro p
    rw [algebraMap_poly_eq_aeval, Derivation.map_aeval]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) c
  have hq0 : algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) q) ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap (RatFunc k) K).injective]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  set a := algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) p)
  set b := algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) q)
  rw [map_div₀]
  have key : KaehlerDifferential.D k K (a / b) =
      b⁻¹ • (KaehlerDifferential.D k K a - (a / b) • KaehlerDifferential.D k K b) := by
    have h1 : KaehlerDifferential.D k K a = KaehlerDifferential.D k K (b * (a / b)) := by
      rw [mul_div_cancel₀ _ hq0]
    rw [Derivation.leibniz] at h1
    rw [h1, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  rw [key]
  exact Submodule.smul_mem _ _ (sub_mem (hpoly p) (Submodule.smul_mem _ _ (hpoly q)))

theorem FFP_span_dt (hS : FFSetting k K) (ω : KaehlerDifferential k K) :
    ∃ w : K, ω = w • KaehlerDifferential.D k K (tt k K) := by
  have := hS.charZero
  have := hS.fin
  have : CharZero (RatFunc k) := RatFunc.instCharZero
  have hsep : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  set T := Submodule.span K {KaehlerDifferential.D k K (tt k K)}
  let mk : Derivation k K (KaehlerDifferential k K ⧸ T) :=
    T.mkQ.compDer (KaehlerDifferential.D k K)
  have hmk : ∀ y, mk y = T.mkQ (KaehlerDifferential.D k K y) := fun _ => rfl
  have hconst : ∀ c : RatFunc k, mk (algebraMap (RatFunc k) K c) = 0 := by
    intro c
    rw [hmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact D_ratFunc_mem c
  have hpol : ∀ x : K, ∀ f : (RatFunc k)[X], mk (aeval x f) = aeval x (derivative f) • mk x := by
    intro x f
    induction f using Polynomial.induction_on with
    | C a => simp [hconst]
    | add p q hp hq => simp [hp, hq, add_smul]
    | monomial n a _ =>
      rw [show aeval x (C a * X ^ (n + 1)) = algebraMap (RatFunc k) K a * x ^ (n + 1) by simp]
      rw [Derivation.leibniz, hconst, smul_zero, add_zero, Derivation.leibniz_pow]
      simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, map_mul, aeval_C,
        map_natCast, map_pow, aeval_X]
      push_cast
      module
  have hall : ∀ x : K, mk x = 0 := by
    intro x
    have hf := hpol x (minpoly (RatFunc k) x)
    rw [minpoly.aeval, map_zero] at hf
    have hne : aeval x (derivative (minpoly (RatFunc k) x)) ≠ 0 :=
      (Algebra.IsSeparable.isSeparable (RatFunc k) x).aeval_derivative_ne_zero (minpoly.aeval _ _)
    exact (smul_eq_zero.mp hf.symm).resolve_left hne
  have htop : T = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have := hall x
    rw [hmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  have hω : ω ∈ T := htop ▸ Submodule.mem_top
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp hω
  exact ⟨w, hw.symm⟩

theorem FFP_piR (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsPlace k K R) :
    piR k K R ∈ R ∧
      (∀ u ∈ R, ∃ r ∈ R, KaehlerDifferential.D k K u = r • KaehlerDifferential.D k K (piR k K R)) ∧
      KaehlerDifferential.D k K (piR k K R) = wR k K R • KaehlerDifferential.D k K (tt k K) ∧
      wR k K R ≠ 0 := by
  classical
  have hex := hS.local_gen R hR
  have hpi : piR k K R = hex.choose := by unfold piR; rw [dite_eq_left hex]
  obtain ⟨hmem, hgen⟩ := hex.choose_spec
  rw [← hpi] at hmem hgen
  have hexw : ∃ w : K, KaehlerDifferential.D k K (piR k K R) = w • KaehlerDifferential.D k K (tt k K) :=
    FFP_span_dt hS _
  have hw : wR k K R = hexw.choose := by unfold wR; rw [dite_eq_left hexw]
  have hwspec := hexw.choose_spec
  rw [← hw] at hwspec
  refine ⟨hmem, hgen, hwspec, fun h0 => ?_⟩
  rw [h0, zero_smul] at hwspec
  -- then D vanishes on R, hence on K, contradicting D t ≠ 0
  have hR0 : ∀ u ∈ R, KaehlerDifferential.D k K u = 0 := by
    intro u hu
    obtain ⟨r, _, hr⟩ := hgen u hu
    rw [hr, hwspec, smul_zero]
  apply hS.dt_ne
  rcases R.mem_or_inv_mem (tt k K) with h | h
  · exact hR0 _ h
  · have h1 := hR0 _ h
    by_cases ht : tt k K = 0
    · rw [ht, map_zero]
    · have key : KaehlerDifferential.D k K (tt k K * (tt k K)⁻¹) = 0 := by
        rw [mul_inv_cancel₀ ht, Derivation.map_one_eq_zero]
      rw [Derivation.leibniz, h1, smul_zero, zero_add] at key
      exact (smul_eq_zero.mp key).resolve_left (inv_ne_zero ht)

end

end PsiFibrePluriRank
