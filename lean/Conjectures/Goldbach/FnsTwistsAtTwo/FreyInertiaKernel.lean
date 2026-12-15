import Conjectures.Goldbach.FnsTwistsAtTwo.FreyProjective
import Conjectures.Goldbach.FnsTwistsAtTwo.InertiaComparison

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Admissible good model with special fiber `y²+y=x³` at the specified place. -/
def HasSupersingularModel (v : Valuation L Γ₀) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ (C : VariableChange L) (s : L), C • E.baseChange L = ⟨s, 0, 1, 0, 0⟩ ∧ v s < 1

theorem frey_supersingular_of_disc_bound (v : Valuation L Γ₀) (h2 : v 2 < 1)
    {a b d : ℤ} (hd : d ≠ 0) (hδ : v (2 : L) ^ 3 ≤ v ((a : L) ^ 2 + (b : L) ^ 3)) :
    HasSupersingularModel v (freyCurve a b d) ∧ ((freyCurve a b d).baseChange L).Δ ≠ 0 := by
  let W := (freyCurve a b d).baseChange L
  have hW := frey_baseChange_short (K := L) a b d
  have hD : W.Δ = -(12 : L) ^ 3 * (d : L) ^ 6 * ((a : L) ^ 2 + (b : L) ^ 3) := by
    simp only [W, WeierstrassCurve.baseChange, map_Δ, frey_discriminant, map_mul, map_pow,
      map_neg, map_add, map_ofNat, map_intCast]
  have h4 : W.c₄ = -(12 : L) ^ 2 * (d : L) ^ 2 * (b : L) := by
    simp only [W, WeierstrassCurve.baseChange, map_c₄, frey_c4, map_mul, map_pow, map_neg,
      map_ofNat, map_intCast]
  have hdL : (d : L) ≠ 0 := by exact_mod_cast hd
  have hp2 : 0 < v (2 : L) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have hδ₀ : (a : L) ^ 2 + (b : L) ^ 3 ≠ 0 :=
    (map_ne_zero v).mp (zero_lt_iff.mp ((pow_pos hp2 3).trans_le hδ))
  have hΔ : W.Δ ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hdL)) hδ₀
  have h3 : v (3 : L) = 1 := by rw [show (3 : L) = 1 + 2 by ring, v.map_one_add_of_lt h2]
  have h12 : v (12 : L) = v (2 : L) ^ 2 := by
    rw [show (12 : L) = 3 * 2 ^ 2 by ring, map_mul, h3, one_mul, map_pow]
  have hsmall : v (W.c₄ ^ 3) < v W.Δ := by
    rw [h4, hD]
    simp only [map_pow, map_mul, v.map_neg, mul_pow, h12, ← pow_mul]
    have hb₃ : v (b : L) ^ 3 ≤ 1 := by
      rw [← one_pow (n := 3)]
      gcongr
      exact intCast_valuation_le_one v b
    have hlt : v (2 : L) ^ 6 < v ((a : L) ^ 2 + (b : L) ^ 3) :=
      (pow_lt_pow_right_of_lt_one₀ hp2 h2 (by decide : 3 < 6)).trans_le hδ
    have hbase : v (2 : L) ^ 6 * v (d : L) ^ 6 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp2.ne') (pow_ne_zero _ ((map_ne_zero v).mpr hdL))
    change v (2 : L) ^ 12 * v (d : L) ^ 6 * v (b : L) ^ 3 <
      v (2 : L) ^ 6 * v (d : L) ^ 6 * v ((a : L) ^ 2 + (b : L) ^ 3)
    rw [show v (2 : L) ^ 12 * v (d : L) ^ 6 * v (b : L) ^ 3 =
      (v (2 : L) ^ 6 * v (d : L) ^ 6) * (v (2 : L) ^ 6 * v (b : L) ^ 3) by
        rw [show (12 : ℕ) = 6 + 6 by decide, pow_add]
        ac_rfl]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr hbase)
    exact (mul_le_of_le_one_right (pow_nonneg zero_le _) hb₃).trans_lt hlt
  have hD' : (shortModel (3 * (d : L) ^ 2 * (b : L)) (-2 * (d : L) ^ 3 * (a : L))).Δ ≠ 0 :=
    hW ▸ hΔ
  rw [show W = _ from hW] at hsmall
  obtain ⟨C, s, hC, hs, -⟩ := exists_supersingular_model v h2 _ _ hD' hsmall
  exact ⟨⟨C, s, hW ▸ hC, hs⟩, hΔ⟩

private theorem frey_nonzero_prime_point {p : ℕ} (hp : p.Prime) {a b d : ℤ}
    (hΔ : ((freyCurve a b d).baseChange L).Δ ≠ 0) :
    ∃ P : GeometricPoint (freyCurve a b d), P ≠ 0 ∧ p • P = 0 := by
  let W := (freyCurve a b d).baseChange L
  have : W.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hΔ)
  have hW := frey_baseChange_short (K := L) a b d
  have h1 : W.toAffine.a₁ = 0 := by change W.a₁ = 0; dsimp only [W]; rw [hW]; rfl
  have h3 : W.toAffine.a₃ = 0 := by change W.a₃ = 0; dsimp only [W]; rw [hW]; rfl
  exact exists_nonzero_prime_torsion (W := W.toAffine) h1 h3 hp

/-- On a potentially supersingular Frey curve prime torsion above three and
three-torsion detect the same inertia kernel. -/
theorem frey_inertia_fixes_three_iff (v : Valuation L Γ₀) (h2 : v 2 < 1) {p : ℕ}
    (hp : p.Prime) (hp₃ : 3 < p) {a b d : ℤ}
    (hpot : HasSupersingularModel v (freyCurve a b d))
    (hΔ : ((freyCurve a b d).baseChange L).Δ ≠ 0)
    (g : L ≃ₐ[ℚ] L) (hres : ∀ z, v z ≤ 1 → v (g z - z) < 1) :
    (∀ P : torsion p (freyCurve a b d), torsionAction p (freyCurve a b d) g P = P) ↔
      ∀ P : GeometricPoint (freyCurve a b d), (3 : ℕ) • P = 0 →
        Point.map (W' := (freyCurve a b d).toAffine) g.toAlgHom P = P := by
  obtain ⟨C, s, hC, hs⟩ := hpot
  constructor
  · intro hfix P hP
    obtain ⟨Q, hQ₀, hQ⟩ := frey_nonzero_prime_point hp hΔ
    have hQfix := congrArg Subtype.val (hfix (ofTorsionPoint Q hQ))
    exact supersingular_fixed_of_one_prime_point v h2 (freyCurve a b d) C hC hs g hres
      hp hp₃ hQ₀ hQ hQfix (by decide : Odd (3 : ℕ)) hP
  · intro hfix P
    apply Subtype.ext
    have hW := frey_baseChange_short (K := L) a b d
    exact supersingular_fixed_of_three_torsion v h2 (freyCurve a b d) C hW (hW ▸ hΔ)
      hC hs g hres hfix (hp.odd_of_ne_two (by omega)) (nsmul_zero_of_mem_torsion P)

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux
