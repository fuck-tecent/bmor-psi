import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctTrunc
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctEncode
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctCube
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctRelative

/-!
Global U³ estimate. First normalize by an absolute constant; the resulting
function is bounded in modulus by the mean of one and the level-ten sieve
weight. The relative octahedron estimate upgrades initial segment cut uniformity to
the desired cube bound.
-/

namespace GBDiag
open GreenTao Filter Finset MrtTt2018

private theorem count_scaled {P : ℕ} [NeZero P] (c : ℝ) (f : ZMod P → ℝ) :
    Oct.count (P := P) (fun _ v => c * f (∑ i, v i)) = c ^ 8 * u3Pow8Real f := by
  rw [← Oct.cube_eq, Oct.count, Oct.count, mul_expect]
  refine expect_congr rfl fun Y _ => ?_
  rw [prod_mul_distrib, prod_const]
  have hc : (univ : Finset Oct.Edge).card = 8 := by simp [Oct.Edge]
  rw [hc]

theorem global_u3 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ (P : ℕ) [NeZero P], P.Prime → 10 * H w m < P → P ≤ 20 * H w m →
    ∀ b ∈ unitsOf (gtW w), MrtTt2018.u3Pow8Real (fun x : ZMod P => bal w b m (x.val : ℤ)) ≤ ε := by
  let c : ℝ := (1310720 : ℝ)⁻¹
  have hc : 0 < c := by norm_num [c]
  have hc' : c ≤ 1 := by norm_num [c]
  obtain ⟨δ, η, hδ, hη, hrel⟩ := Oct.relative (c ^ 8 * ε) (by positivity)
  obtain ⟨w₀, hw₀⟩ := gtNu_linear_forms 10 (by decide) η hη
  filter_upwards [eventually_ge_atTop w₀, Oct.cut_bal δ hδ] with w hw hcut
  obtain ⟨N₀, hN₀⟩ := hw₀ w hw
  filter_upwards [hcut, Oct.dominate w, (Oct.eventually_H w).eventually_ge_atTop N₀,
    (Oct.eventually_H w).eventually_ge_atTop 1] with m hcutm hdom hN hH
  intro P _ hp hlo hhi b hb
  let f : ZMod P → ℝ := fun x => bal w b m (x.val : ℤ)
  let ρ : ZMod P → ℝ := fun x => (gtNu 10 w P b x + 1) / 2
  obtain ⟨hbW, hcop⟩ := mem_filter.mp hb
  have hlf := hN₀ P hp (by omega) b (mem_range.mp hbW) hcop
  have hgrid : Oct.Grid ρ η := Oct.grid_of_lf hp (by omega) hlf
  have hmaj : ∀ x, |c * f x| ≤ ρ x := by
    intro x
    rw [abs_mul, abs_of_pos hc]
    exact (inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 1310720)).mpr (hdom P hlo hhi b hb x)
  have htest : CutSmall3 P (fun x => c * f x) δ := by
    refine cutSmall3_mono (cutSmall3_smul c (hcutm P hp hlo hhi b hb)) ?_
    rw [abs_of_pos hc]
    exact mul_le_of_le_one_left hδ.le hc'
  have havg := hrel P ρ (fun x => c * f x) hgrid hmaj htest
  rw [count_scaled] at havg
  exact (mul_le_mul_iff_right₀ (pow_pos hc 8)).mp ((le_abs_self _).trans havg)

end GBDiag
