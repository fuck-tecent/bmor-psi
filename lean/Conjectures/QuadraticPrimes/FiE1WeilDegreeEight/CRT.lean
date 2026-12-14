import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Vanish
import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Norm
namespace FiWeil
noncomputable section
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open Polynomial Finset
open scoped Classical IntermediateField

lemma res_surj {F : Type} [Field F] [Finite F] {f : F[X]} (hm : f.Monic)
    (hs : Squarefree f) (hd : 0 < f.natDegree) (a : F) : ∃ h : F[X], f.resultant h = a := by
  obtain ⟨P,hP,hi,Q,hf⟩ := exists_monic_irreducible_factor f (not_isUnit_of_natDegree_pos _ hd)
  have hQ : Q.Monic := hP.of_mul_monic_left (hf ▸ hm)
  have hc : IsCoprime P Q := hi.coprime_iff_not_dvd.mpr fun h =>
    hi.not_isUnit (hs P (hf.symm ▸ mul_dvd_mul_left P h))
  letI : Fact (Irreducible P) := ⟨hi⟩
  letI : FiniteDimensional F (AdjoinRoot P) := hP.finite_adjoinRoot
  letI : Finite (AdjoinRoot P) := Module.finite_of_finite F
  obtain ⟨y,hy⟩ := FiniteField.norm_surjective F (AdjoinRoot P) a
  obtain ⟨g,hg⟩ := AdjoinRoot.mk_surjective y
  have he : P.resultant g = a := by
    have hn := norm_pb (AdjoinRoot.powerBasis hi.ne_zero) g
    rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hP, AdjoinRoot.powerBasis_gen,
      AdjoinRoot.aeval_eq, hg, hy] at hn
    exact hn.symm
  obtain ⟨u,v,hu⟩ := hc
  let h := u*P + v*Q*g
  have hp : P ∣ h-g := by
    refine ⟨u*(1-g), ?_⟩
    dsimp only [h]
    linear_combination g * hu
  have hq : Q ∣ h-1 := by
    refine ⟨v*(g-1), ?_⟩
    dsimp only [h]
    linear_combination hu
  refine ⟨h, ?_⟩
  rw [hf, hP.natDegree_mul hQ, resultant_mul_left _ _ _ _ le_rfl,
    res_congr hP hp, res_congr hQ hq, he]
  simp

lemma vanish_all {q : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    {f : (ZMod q)[X]} (hm : f.Monic) (hs : Squarefree f) (hd : 0 < f.natDegree)
    (ha : ∃ a, a ≠ 0 ∧ χ a ≠ 1) :
    ∀ n, f.natDegree ≤ n → qLcoeff χ f n = 0 := by
  obtain ⟨a,ha,hχ⟩ := ha
  obtain ⟨h,he⟩ := res_surj hm hs hd a
  have hc : IsCoprime f h := by
    by_contra hc
    exact ha (he.symm.trans (resultant_eq_zero_iff.mpr ⟨Or.inl hm.ne_zero,hc⟩))
  have hh : h ≠ 0 := by
    intro hz
    subst h
    exact ha (he.symm.trans (by simp [resultant_zero_right,hd.ne']))
  exact vanish χ hm hc hh (he.symm ▸ hχ)
end
end FiWeil
