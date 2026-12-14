import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.FourMajor
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RectApprox
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Collision
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.CollisionEuler

/- Every retained prime sees four distinct roots. Rectangular CRT and the
mixed Selberg collision estimate therefore apply with the *same* local
densities for every admissible step and every starting point. -/
namespace GBDiag.Four
noncomputable section
open GreenTao Finset
open scoped BigOperators

private def primes (D Z : ℕ) : Finset ℕ :=
  (range (Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ D)

private theorem prime {D Z p : ℕ} (hp : p ∈ primes D Z) : p.Prime ∧ ¬ p ∣ D :=
  (mem_filter.mp hp).2

private theorem cover (S : Finset (Fin 4)) (D Z : ℕ) :
    ∀ _i : S, ∀ d ∈ selbergSupp D Z, ∀ p, p.Prime → p ∣ d → p ∈ primes D Z :=
  primeCover (fun _ : S => D) Z (primes D Z) (fun _ _ hp hl hd =>
    mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hd⟩)

private def mean (D Z : ℕ) (S : Finset (Fin 4)) : ℝ :=
  rectMain (fun _ : S => D) Z (primes D Z) density

def center (D Z : ℕ) : ℝ :=
  ∑ S ∈ univ.powerset, mean D Z S

theorem center_bounds {w D Z : ℕ} (hw : 4 * 36 ^ 4 ≤ w) (hW : gtW w ∣ D)
    (hZ : 1 ≤ Z) : 0 ≤ center D Z ∧ center D Z ≤ 32 := by
  apply total_density
  intro S
  have hpr : ∀ p ∈ primes D Z, p.Prime ∧ w < p := by
    intro p hp
    refine ⟨(prime hp).1, lt_of_not_ge fun h => (prime hp).2 ?_⟩
    exact ((TZPS.prime_dvd_primorial_iff (prime hp).1).mpr h).trans hW
  have hc := mixedCollision (fun _ : S => D) Z hZ (primes D Z)
    (fun _ hp => (prime hp).1) (cover S D Z) density (fun _ => 2) (fun _ _ => le_rfl)
    (fun _ _ => by simp [density]) (fun _ _ _ _ h => by simp [density, h])
    (by
      intro p _ A _ hA
      have h₀ : A.card ≠ 0 := by omega
      have h₁ : A.card ≠ 1 := by omega
      simp [density, h₀, h₁])
  have hw' : (4:ℝ) * 36 ^ Fintype.card S ≤ w := by
    have hS : Fintype.card S ≤ 4 := by simpa using card_le_univ S
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 36 by norm_num) hS) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    exact_mod_cast hw
  refine hc.trans ((collision_good w (by omega) _ (by positivity) (by linarith)
    _ hpr).trans ?_)
  exact (div_le_one (by exact_mod_cast (show 0 < w by omega) : 0 < (w : ℝ))).mpr hw'

private theorem progress_piece {W D Z a : ℕ} {u v : ℤ}
    (hZ : 1 ≤ Z) (hW : W ∣ D) (ha : a ∣ D)
    (hdisc : (u * v * (u - v) * (u + v)).natAbs ∣ D)
    (b : ℕ) (z : ℤ) (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin 4)) :
    |∑ r ∈ range n, ((∏ i ∈ S,
      nu D Z (W * (z + (r : ℤ) * a + shift u v i) + b)) - mean D Z S)| ≤
        2 * (Z : ℝ) ^ 20 := by
  let g := fun r : ℤ => ∏ i ∈ S, nu D Z (W * (z + r * a + shift u v i) + b)
  refine axis_error hn g _ _ ?_
  have he := rectApprox (fun _ : S => D) Z n hZ hn (axis n)
    (fun _ => ⟨0, (n : ℤ) - 1, rfl⟩) (fun i => (axis_card n i).ge)
    (primes D Z) (fun _ hp => (prime hp).1) (cover S D Z)
    (fun i => form W b a u v z i.val) (fun p i => residue W b a u v z p i.val)
    (fun _ _ _ _ => form_cast ..) density
    (by
      intro p hp _ A _
      convert density_eq b z Subtype.val Subtype.val_injective hW ha hdisc
        (prime hp).1 (prime hp).2 A using 1
      congr!)
  have heq (y : Unit → ℤ) :
      (∏ i : S, nu D Z (form W b a u v z i.val y)) = g (y ()) :=
    prod_coe_sort S (fun i => nu D Z (W * (z + y () * a + shift u v i) + b))
  simp only [heq, Fintype.card_unit, pow_one] at he
  refine he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  have hS : Fintype.card S ≤ 4 := by simpa using card_le_univ S
  exact pow_le_pow_right₀ (by exact_mod_cast hZ : (1:ℝ) ≤ Z) (by omega)

theorem progress {W D Z a : ℕ} {u v : ℤ}
    (hZ : 1 ≤ Z) (hW : W ∣ D) (ha : a ∣ D)
    (hdisc : (u * v * (u - v) * (u + v)).natAbs ∣ D)
    (b : ℕ) (z : ℤ) (n : ℕ) :
    |∑ r ∈ range n, (weight W b D Z u v (z + (r : ℤ) * a) - center D Z)| ≤
      32 * (Z : ℝ) ^ 20 := by
  rcases n with _ | n
  · rw [range_zero, sum_empty, abs_zero]
    positivity
  · exact assemble (n + 1)
      (fun i r => nu D Z (W * (z + (r : ℤ) * a + shift u v i) + b))
      (mean D Z) ((Z : ℝ) ^ 20)
      (progress_piece hZ hW ha hdisc b z (n+1) (by omega))

end
end GBDiag.Four
