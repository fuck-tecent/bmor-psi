import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.FourProgress
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.PrimeLifts
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.SelbergExtra

/- Sieve majorant for the four-fold correlations used in Bessel's inequality. -/
namespace GBDiag
open GreenTao Finset Filter
open scoped BigOperators

theorem four_sieve {ι : Type*} :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ b ∈ unitsOf (gtW w), ∀ (u v : ℤ) (I : Finset ι) (k : ι → ℤ),
      u * v * (u - v) * (u + v) * (∏ i ∈ I, k i) ≠ 0 →
      ∃ (V : ℤ → ℝ) (μ : ℝ), (∀ x, 0 < V x) ∧ 0 ≤ μ ∧ μ ≤ 32 ∧
        (∀ i ∈ I, ∀ j ∈ I, ∀ (z : ℤ) (n : ℕ),
          |∑ r ∈ range n, (V (z + (r:ℤ) * ↑(Nat.lcm (k i).natAbs (k j).natAbs)) - μ)| ≤
            (m : ℝ) ^ (1 / 2 : ℝ)) ∧
        (𝔼 x ∈ seg (H w m), quad (bal w b m) x u v ^ 2 / V x) ≤
          C * ell w 2 (u * v * (u - v) * (u + v) * (∏ i ∈ I, k i)) ^ 8 := by
  obtain ⟨C, hC, hb⟩ := gt_bal_le_selberg
  refine ⟨33 * C ^ 8, one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC), ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4 * 36 ^ 4)] with w hbw hw
  filter_upwards [hbw, Four.scale w] with m hbm hm
  obtain ⟨hZ, hZm, hH, hE, hEH⟩ := hm
  intro b hb' u v I k hJ
  let J := u * v * (u - v) * (u + v) * (∏ i ∈ I, k i)
  let D := gtW w * J.natAbs
  let V := Four.weight (gtW w) b D (level m) u v
  let μ := Four.center D (level m)
  have hW : gtW w ∣ D := dvd_mul_right _ _
  have hdisc : (u * v * (u - v) * (u + v)).natAbs ∣ D :=
    dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _)) _
  have hV : ∀ x, 0 < V x := fun x => Four.weight_pos _ _ _ _ _ _ x
  have hμ : 0 ≤ μ ∧ μ ≤ 32 := Four.center_bounds hw hW hZ
  have hAP : ∀ a : ℕ, a ∣ D → ∀ (z : ℤ) (n : ℕ),
      |∑ r ∈ range n, (V (z + (r : ℤ) * a) - μ)| ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
    fun _ ha z n => (Four.progress hZ hW ha hdisc b z n).trans hE
  refine ⟨V, μ, hV, hμ.1, hμ.2,
    fun i hi j hj => hAP _ (Four.lcm_dvd_modulus _ _ I k hi hj), ?_⟩
  have hG : selbergG (gtW w) (level m) ≤ ell w 2 J * selbergG D (level m) := by
    rw [← Four.bad_eq]
    exact selbergG_mul_bad_le (TZPS.primorial_pos w) (Int.natAbs_pos.mpr hJ)
  have hmass := Four.mass_bound hH hμ.2 ((hAP 1 (one_dvd _) 1 (H w m)).trans hEH)
  exact Four.norm_bound _ V _ C _ hV hmass
    (Four.major hC (ell_ge_one w (by norm_num) J) hZm hG (hbm b hb') u v)

end GBDiag
