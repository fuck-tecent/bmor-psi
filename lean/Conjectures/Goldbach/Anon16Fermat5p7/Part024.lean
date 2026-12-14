import Conjectures.Goldbach.Anon16Fermat5p7.Part019
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

noncomputable section
namespace Fermat57.DSeptic
open NumberField Polynomial Module Algebra Fermat57.Descent
open scoped NumberField
local instance dprimeDir : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

private theorem real_hom_unique (φ ψ : D7Field →+* ℝ) : φ = ψ := by
  apply AdjoinRoot.ringHom_ext (Subsingleton.elim _ _)
  change φ u = ψ u
  apply (by decide : Odd 7).pow_injective
  change φ u ^ 7 = ψ u ^ 7
  rw [← map_pow, ← map_pow, u_eq]
  simp only [map_neg, map_div₀, map_pow, map_ofNat]

theorem unitRank : NumberField.Units.rank D7Field = 3 := by
  classical
  have hsub : Subsingleton {w : InfinitePlace D7Field // InfinitePlace.IsReal w} := by
    constructor
    rintro ⟨v,hv⟩ ⟨w,hw⟩
    apply Subtype.ext
    have he := real_hom_unique (InfinitePlace.embedding_of_isReal hv)
      (InfinitePlace.embedding_of_isReal hw)
    have hE : InfinitePlace.embedding v = InfinitePlace.embedding w := by
      apply RingHom.ext
      intro x
      rw [← InfinitePlace.embedding_of_isReal_apply hv,
          ← InfinitePlace.embedding_of_isReal_apply hw,he]
    exact (InfinitePlace.mk_embedding v).symm.trans
      ((congrArg InfinitePlace.mk hE).trans (InfinitePlace.mk_embedding w))
  have hr : InfinitePlace.nrRealPlaces D7Field ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hd := InfinitePlace.card_add_two_mul_card_eq_rank D7Field
  rw [Fermat57.DSeptic.degree] at hd
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

abbrev U := (𝓞 D7Field)ˣ
abbrev Ex := Fin (NumberField.Units.rank D7Field)

theorem unit_square_iff (x : U) :
    IsSquare ((x : 𝓞 D7Field) : D7Field) ↔ IsSquare x := by
  constructor
  · rintro ⟨y,he⟩
    have hi : IsIntegral (𝓞 D7Field) (y^2) := by
      rw [sq,← he,RingOfIntegers.coe_eq_algebraMap]
      exact isIntegral_algebraMap
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (R := 𝓞 D7Field) (by decide : 0 < 2) hi
    have hx : (x : 𝓞 D7Field) = z*z := by
      apply Subtype.ext
      change ((x : 𝓞 D7Field):D7Field) = (z:D7Field)*(z:D7Field)
      rw [← hz] at he
      exact he
    have hu : IsUnit z := by
      apply (isUnit_pow_iff (by decide : (2:ℕ)≠0)).mp
      rw [sq,←hx]
      exact x.isUnit
    exact ⟨hu.unit, Units.ext (by simpa using hx)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨((z:𝓞 D7Field):D7Field), rfl⟩

private def decomp (x : U) :=
  Classical.choose (NumberField.Units.exist_unique_eq_mul_prod D7Field x).exists

private theorem decomp_eq (x : U) :
    x = (decomp x).1 * ∏ i, NumberField.Units.fundSystem D7Field i ^ ((decomp x).2 i) :=
  Classical.choose_spec (NumberField.Units.exist_unique_eq_mul_prod D7Field x).exists

def color (x : U) : Ex → Bool :=
  fun i => ((decomp x).2 i % 2 == 1)

private theorem same_color' {x y : U} (he : color x = color y) :
    ∃ z : U, x = y*z^2 ∨ x = -(y*z^2) := by
  let A : Ex → U := NumberField.Units.fundSystem D7Field
  let dx := (decomp x).2
  let dy := (decomp y).2
  let d : Ex → ℤ := fun i => (dx i - dy i)/2
  have hd (i : Ex) : dx i = dy i + d i * 2 := by
    have h := congrFun he i
    change (dx i % 2 == 1) = (dy i % 2 == 1) at h
    have h' : dx i % 2 = 1 ↔ dy i % 2 = 1 := by
      simpa only [beq_iff_eq] using congrArg (· = true) h |>.to_iff
    dsimp only [d]
    omega
  have hc : ∏ i, A i ^ (dx i) = (∏ i, A i ^ (dy i))*(∏ i, A i ^ (d i))^2 := by
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hd,zpow_add,zpow_mul]
    norm_num
  have hodd : Odd (finrank ℚ D7Field) := by rw [Fermat57.DSeptic.degree]; decide
  have h1 := NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd (decomp x).1
  have h2 := NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd (decomp y).1
  have hx : x = (decomp x).1 * ∏ i, A i ^ (dx i) := decomp_eq x
  have hy : y = (decomp y).1 * ∏ i, A i ^ (dy i) := decomp_eq y
  refine ⟨∏ i,A i ^ (d i),?_⟩
  rw [hc] at hx
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
    rw [h1] at hx <;> rw [h2] at hy <;> rw [hx,hy] <;> simp

theorem same_color {x y : U} (he : color x = color y)
    (hx : Algebra.norm ℤ (x:𝓞 D7Field) = 1) (hy : Algebra.norm ℤ (y:𝓞 D7Field) = 1) :
    ∃ z : U, x = y*z^2 := by
  obtain ⟨z,hz|hz⟩ := same_color' he
  · exact ⟨z,hz⟩
  · have hx' : (x:𝓞 D7Field) = -((y:𝓞 D7Field)*(z:𝓞 D7Field)^2) := by
      rw [hz]; simp
    have hneg : Algebra.norm ℤ (-1:𝓞 D7Field) = -1 := by
      have h := Algebra.norm_algebraMap (R:=ℤ) (S:=𝓞 D7Field) (-1)
      rw [map_neg,map_one,RingOfIntegers.rank,Fermat57.DSeptic.degree] at h
      norm_num at h
      exact h
    rw [hx',← neg_one_mul,map_mul,hneg,map_mul,map_pow,hy] at hx
    nlinarith [sq_nonneg (Algebra.norm ℤ (z:𝓞 D7Field))]

end Fermat57.DSeptic
