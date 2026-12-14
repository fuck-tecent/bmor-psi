import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMQCharBasic
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMUnits
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArchLattice

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K]

lemma isCoprime_spanI_iff (x d : 𝓞 K) : IsCoprime (spanI x) (spanI d) ↔ IsCoprime x d :=
  Ideal.isCoprime_span_singleton_iff x d

variable [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

theorem exists_charIdeal {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (ψ : Arch K → ℂ)
    (hnorm : ∀ x : Arch K, (∀ v, x v ≠ 0) → ‖ψ x‖ = 1)
    (hmul : ∀ {x y : Arch K}, (∀ v, x v ≠ 0) → (∀ v, y v ≠ 0) → ψ (x*y) = ψ x * ψ y)
    (hu : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1) :
    ∃ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) ∧
      ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x) := by
  let f : 𝓞 K → ℂ := fun x => qCharEval χ x * ψ (emb x)
  have hfmul {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) : f (x*y) = f x * f y := by
    dsimp only [f]
    rw [qCharEval_mul, emb_mul, hmul (emb_ne_zero hx) (emb_ne_zero hy), mul_mul_mul_comm]
  let g : Ideal (𝓞 K) → ℂ := fun I => if I = 0 then 0 else f (gen I)
  have hdesc (x : 𝓞 K) (hx : x ≠ 0) : g (spanI x) = f x := by
    have hs := mt spanI_eq_zero.mp hx
    have hgen := gen_ne_zero hs
    obtain ⟨u, hu'⟩ := gen_span x
    have hfu : f (u : 𝓞 K) = 1 := hu u
    have h := hfmul hgen u.ne_zero
    rw [hu', hfu, mul_one] at h
    exact (ite_eq_right hs).trans h.symm
  have hg0 : g 0 = 0 := ite_eq_left rfl
  have hg1 : g 1 = 1 := by
    have hs : spanI (1 : 𝓞 K) = 1 := by simp [spanI]
    rw [← hs, hdesc 1 one_ne_zero]
    exact hu 1
  have hgmul (I J : Ideal (𝓞 K)) : g (I * J) = g I * g J := by
    by_cases hi : I = 0
    · rw [hi, zero_mul, hg0, zero_mul]
    by_cases hj : J = 0
    · rw [hj, mul_zero, hg0, mul_zero]
    have hx := gen_ne_zero hi
    have hy := gen_ne_zero hj
    rw [← spanI_gen I, ← spanI_gen J, ← spanI_mul, hdesc _ (mul_ne_zero hx hy),
      hfmul hx hy, hdesc _ hx, hdesc _ hy]
  let ξ : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := g, map_zero' := hg0, map_one' := hg1, map_mul' := hgmul }
  refine ⟨ξ, ?_, hdesc⟩
  intro I
  change ‖g I‖ ≤ 1
  by_cases hi : I = 0
  · rw [hi, hg0, norm_zero]
    exact zero_le_one
  have hx := gen_ne_zero hi
  rw [← spanI_gen I, hdesc _ hx]
  dsimp only [f]
  rw [norm_mul, hnorm _ (emb_ne_zero hx), mul_one]
  exact norm_qCharEval_le_one hd χ _

end CMGold
end
