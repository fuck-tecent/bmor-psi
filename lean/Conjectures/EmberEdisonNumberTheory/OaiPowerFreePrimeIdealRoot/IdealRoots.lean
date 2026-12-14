import Mathlib

/-
Adapted from OpenAI/math under Apache License 2.0.
Revision 0a7d702ba75db81ba09de7600adeefcd637588c1
Upstream source https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PowerFree/NormBoxes.lean
-/

namespace OAI
namespace QuarticPowerFree

open Polynomial NumberField

theorem simple_root_ideal_power {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] (hP : P ≠ ⊥) (f : Polynomial R)
    (a θ : R) (k : ℕ) (hθ : f.eval θ = 0) (haθ : a - θ ∈ P)
    (hd : f.derivative.eval a ∉ P) (hf : f.eval a ∈ P ^ k) : a - θ ∈ P ^ k := by
  let g := f /ₘ (X - C θ)
  have hfac : f.eval a = (a - θ) * g.eval a := by
    have h := congrArg (Polynomial.eval a)
      (Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic f θ)
    simpa only [eval_mul, eval_sub, eval_X, eval_C, modByMonic_X_sub_C_eq_C_eval,
      hθ, sub_zero] using h.symm
  have hdiag : g.eval θ = f.derivative.eval θ := by
    have h := congrArg (Polynomial.eval θ)
      (Polynomial.divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f θ)
    simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C,
      sub_self, zero_mul, add_zero] using h
  have hsub (q : Polynomial R) : q.eval a - q.eval θ ∈ P := by
    obtain ⟨t, ht⟩ := Polynomial.sub_dvd_eval_sub a θ q
    rw [ht]
    exact P.mul_mem_right t haθ
  have hg : g.eval a ∉ P := by
    intro hga
    have hgθ := P.sub_mem hga (hsub g)
    have hh : f.derivative.eval θ ∈ P := by simpa [hdiag] using hgθ
    apply hd
    convert P.add_mem (hsub f.derivative) hh using 1
    ring
  cases k with
  | zero => simp
  | succ k =>
    by_contra hx
    apply hg
    exact Ideal.mem_prime_of_mul_mem_pow hP hx (by rwa [← hfac])

theorem root_prime_ideal {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (a : ℤ) (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hc : ¬ p ∣ RingOfIntegers.exponent θ)
    (hd : ¬ (p : ℤ) ∣ (minpoly ℤ θ).derivative.eval a)
    (hf : (p : ℤ) ^ k ∣ (minpoly ℤ θ).eval a) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ P.absNorm = p ∧
      (a : 𝓞 K) - θ ∈ P ^ k := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let Q : Polynomial ℤ := X - C a
  have hf1 : (p : ℤ) ∣ (minpoly ℤ θ).eval a :=
    dvd_trans (dvd_pow_self (p : ℤ) hk.ne') hf
  have hQ : Q.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p := by
    change Q.map _ ∈ (UniqueFactorizationMonoid.normalizedFactors _).toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff
      (Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral))]
    simp only [Q, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine ⟨irreducible_X_sub_C _, monic_X_sub_C _, ?_⟩
    rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_map, eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hf1
  let P' := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hc).symm ⟨_, hQ⟩
  let P : Ideal (𝓞 K) := P'
  let : P.IsPrime := P'.property.1
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := P'.property.2
  let : P.IsMaximal := Ideal.primesOver.isMaximal P'
  have hspan : P = Ideal.span {(p : 𝓞 K), θ - (a : 𝓞 K)} := by
    dsimp [P, P']
    rw [NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hc hQ]
    simp [Q]
  have hpP : (p : 𝓞 K) ∈ P := by rw [hspan]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hP0 : P ≠ ⊥ := by
    intro h
    have : (p : 𝓞 K) = 0 := by simpa [h] using hpP
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) this
  have hab : (a : 𝓞 K) - θ ∈ P := by
    have h : θ - (a : 𝓞 K) ∈ P := by rw [hspan]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simpa only [neg_sub] using P.neg_mem h
  have hn : P.absNorm = p := by
    have hdeg := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hc hQ
    have hdeg' : P.inertiaDeg ℤ = 1 := by
      simpa only [P, P', Q, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, natDegree_X_sub_C] using hdeg
    simpa only [hdeg', pow_one, Int.natAbs_natCast] using
      (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P).symm
  refine ⟨P, inferInstance, hP0, hn, ?_⟩
  let f := (minpoly ℤ θ).map (Int.castRingHom (𝓞 K))
  apply simple_root_ideal_power P hP0 f (a : 𝓞 K) θ k
  · rw [show f = (minpoly ℤ θ).map (algebraMap ℤ (𝓞 K)) from rfl, eval_map]
    exact minpoly.aeval ℤ θ
  · exact hab
  · intro h
    have h' : (minpoly ℤ θ).derivative.eval a ∈ Ideal.span {(p : ℤ)} := by
      apply (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) _).mpr
      simpa [f, derivative_map, eval_map, eval₂_at_apply] using h
    exact hd (Ideal.mem_span_singleton.mp h')
  · obtain ⟨t, ht⟩ := hf
    have he : f.eval (a : 𝓞 K) = (p : 𝓞 K) ^ k * (t : 𝓞 K) := by
      dsimp [f]
      rw [eval_map]
      change (minpoly ℤ θ).eval₂ (Int.castRingHom (𝓞 K)) ((Int.castRingHom (𝓞 K)) a) = _
      rw [eval₂_at_apply]
      change (((minpoly ℤ θ).eval a : ℤ) : 𝓞 K) = _
      rw [ht, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [he]
    exact (P ^ k).mul_mem_right _ (Ideal.pow_mem_pow hpP k)

end QuarticPowerFree

end OAI
