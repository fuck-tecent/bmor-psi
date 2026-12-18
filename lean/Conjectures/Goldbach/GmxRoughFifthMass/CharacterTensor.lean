import Conjectures.Goldbach.GmxRoughFifthMass.LocalSpectrum
import Conjectures.Goldbach.GmxRoughFifthMass.SquarefreeRows

/-!
Tensoring character expansions

At coprime levels the two lifted character groups meet only at the
principal character. Their product has the right cardinality by the
multiplicativity of the totient. Reindexing by this bijection preserves
the principal coefficient and factors the sum of norms exactly.
-/

noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Fourier
open Finset DirichletCharacter

/-- Lift both characters to the common product level and multiply them. -/
def tensorChar (m k : ℕ) :
    DirichletCharacter ℂ m × DirichletCharacter ℂ k →* DirichletCharacter ℂ (m * k) :=
  (changeLevel (m.dvd_mul_right k)).coprod (changeLevel (k.dvd_mul_left m))

section Tensor

variable {m k : ℕ}

lemma tensorChar_apply (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ k)
    {b : ℕ} (hb : b.Coprime (m * k)) :
    tensorChar m k (χ, ψ) (b : ZMod (m * k)) = χ (b : ZMod m) * ψ (b : ZMod k) := by
  have hb' := Nat.isCoprime_iff_coprime.mpr hb
  have hχ := changeLevel_eq_cast_of_dvd' χ (m.dvd_mul_right k) hb'
  have hψ := changeLevel_eq_cast_of_dvd' ψ (k.dvd_mul_left m) hb'
  simp only [Int.cast_natCast] at hχ hψ
  exact (MulChar.mul_apply _ _ _).trans (congrArg₂ (· * ·) hχ hψ)

variable [NeZero m] [NeZero k]

/-- No pair involving a nonprincipal character contributes to the main term. -/
theorem tensorChar_eq_one (h : m.Coprime k) (χ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ k) :
    tensorChar m k (χ, ψ) = 1 ↔ χ = 1 ∧ ψ = 1 := by
  change changeLevel (m.dvd_mul_right k) χ * changeLevel (k.dvd_mul_left m) ψ = 1 ↔ _
  constructor
  · intro hmul
    have he : changeLevel (m.dvd_mul_right k) χ = changeLevel (k.dvd_mul_left m) ψ⁻¹ := by
      rw [map_inv]
      exact eq_inv_of_mul_eq_one_left hmul
    have hχ := factorsThrough_gcd χ ψ⁻¹ he
    rw [h.gcd_eq_one, factorsThrough_one_iff] at hχ
    rw [hχ, map_one, one_mul, changeLevel_eq_one_iff] at hmul
    exact ⟨hχ, hmul⟩
  · rintro ⟨rfl, rfl⟩
    rw [map_one, map_one, one_mul]

theorem tensorChar_bijective (h : m.Coprime k) : Function.Bijective (tensorChar m k) := by
  rw [Fintype.bijective_iff_injective_and_card, injective_iff_map_eq_one]
  constructor
  · rintro ⟨χ, ψ⟩ hχψ
    obtain ⟨hχ, hψ⟩ := (tensorChar_eq_one h χ ψ).mp hχψ
    exact Prod.ext hχ hψ
  · rw [Fintype.card_prod]
    simp only [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_mul h]

/-- Tensor two expansions without a loss in the coefficient budget. -/
theorem tensor_expansion (h : m.Coprime k) {f g : ℕ → ℝ} {a b L M : ℝ}
    (hf : Spectrum m f a L) (hg : Spectrum k g b M) :
    Spectrum (m * k) (fun x => f x * g x) (a * b) (L * M) := by
  have hL := hf.budget_nonneg
  obtain ⟨A, hA, hAL, hf⟩ := hf
  obtain ⟨B, hB, hBM, hg⟩ := hg
  let e := Equiv.ofBijective (tensorChar m k) (tensorChar_bijective h)
  let C := fun ξ : DirichletCharacter ℂ (m * k) => A (e.symm ξ).1 * B (e.symm ξ).2
  have hC (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ k) :
      C (e (χ, ψ)) = A χ * B ψ := by simp [C]
  refine ⟨C, ?_, ?_, ?_⟩
  · have hone : e (1, 1) = 1 := map_one (tensorChar m k)
    rw [← hone, hC, hA, hB, Complex.ofReal_mul]
  · rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [hC, norm_mul, ← mul_sum, ← sum_mul]
    exact mul_le_mul hAL hBM (sum_nonneg fun _ _ => norm_nonneg _) hL
  intro x hx
  obtain ⟨hm, hk⟩ := Nat.coprime_mul_iff_right.mp hx
  rw [Complex.ofReal_mul, hf x hm, hg x hk, ← e.sum_comp, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro χ _
  rw [mul_sum]
  apply sum_congr rfl
  intro ψ _
  have he : e (χ, ψ) (x : ZMod (m * k)) = χ (x : ZMod m) * ψ (x : ZMod k) :=
    tensorChar_apply χ ψ hx
  rw [hC, he]
  ring

end Tensor

lemma unit_spectrum : Spectrum 1 (fun _ => 1) 1 1 := by
  refine ⟨fun _ => 1, by simp, by simp, ?_⟩
  intro b hb
  have hu : IsUnit (b : ZMod 1) := (ZMod.isUnit_iff_coprime _ _).mpr hb
  rw [Fintype.sum_unique, level_one (default : DirichletCharacter ℂ 1),
    MulChar.one_apply hu, one_mul, Complex.ofReal_one]

/-- Iterate over distinct primes, starting with the empty support at level one. -/
theorem product_expansion (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    (f : ℕ → ℕ → ℝ) (a L : ℕ → ℝ)
    (hf : ∀ p ∈ s, Spectrum p (f p) (a p) (L p)) :
    Spectrum (Rows.d s) (fun b => ∏ p ∈ s, f p b) (∏ p ∈ s, a p) (∏ p ∈ s, L p) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Rows.d_empty, prod_empty] using unit_spectrum
  | @insert p s hp ih =>
    have hp' := hprime p (mem_insert_self _ _)
    have hs : ∀ r ∈ s, Nat.Prime r := fun r hr => hprime r (mem_insert_of_mem hr)
    have hpos : 0 < Rows.d s := prod_pos fun r hr => (hs r hr).pos
    let : NeZero p := ⟨hp'.ne_zero⟩
    let : NeZero (Rows.d s) := ⟨hpos.ne'⟩
    have hcop : p.Coprime (Rows.d s) := by
      refine Nat.coprime_prod_right_iff.mpr fun r hr => (Nat.coprime_primes hp' (hs r hr)).mpr ?_
      exact fun h => hp (h.symm ▸ hr)
    simp only [Rows.d_insert hp, prod_insert hp]
    exact tensor_expansion hcop (hf p (mem_insert_self _ _))
      (ih hs fun r hr => hf r (mem_insert_of_mem hr))

end Conjectures.Goldbach.GmxRoughFifthMass.Fourier
