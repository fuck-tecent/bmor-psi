import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowConv

namespace GBDiag.Row

noncomputable section
open Finset
open scoped BigOperators

private theorem cs_expect {S : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ r ∈ S, 0 ≤ f r) (hg : ∀ r ∈ S, 0 ≤ g r)
    {U V : ℝ} (hU : 0 ≤ U) (hu : (𝔼 r ∈ S, f r) ≤ U)
    (hv : (𝔼 r ∈ S, g r) ≤ V) :
    (𝔼 r ∈ S, Real.sqrt (f r) * Real.sqrt (g r)) ≤ Real.sqrt (U * V) := by
  have h1 : (𝔼 r ∈ S, Real.sqrt (f r)^2) ≤ U := by
    exact (expect_le_expect fun r hr => (Real.sq_sqrt (hf r hr)).le).trans hu
  have h2 : (𝔼 r ∈ S, Real.sqrt (g r)^2) ≤ V := by
    exact (expect_le_expect fun r hr => (Real.sq_sqrt (hg r hr)).le).trans hv
  apply Real.le_sqrt_of_sq_le
  exact (expect_mul_sq_le_sq_mul_sq S (fun r => Real.sqrt (f r))
    (fun r => Real.sqrt (g r))).trans
    (mul_le_mul h1 h2 (expect_nonneg fun _ _ => sq_nonneg _) hU)

theorem param_le {w m : ℕ} (hR : 2 ≤ R m) (hH : R m ≤ H w m) :
    H w m ≤ R m * Y w m ∧ R m * Y w m ≤ 4 * H w m := by
  have hmod := Nat.mod_add_div (H w m) (R m)
  have hm := Nat.mod_lt (H w m) (show 0 < R m by omega)
  unfold Y
  rw [mul_left_comm (R m), mul_add, mul_one]
  omega

theorem mean_sq {W N M m : ℕ} {u v : ℤ → ℝ}
    (hR : 2 ≤ R m) (hW : 0 < W) (hWR : W ≤ R m)
    (hpar : N ≤ R m * M ∧ R m * M ≤ 4 * N)
    (hu : ∀ x, x ∉ seg N → u x = 0) (hv : ∀ x, x ∉ seg N → v x = 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (heu : (𝔼 r ∈ primeMods m, energy N M r u) ≤ A^2 * (N : ℝ) * (M : ℝ)^2)
    (hev : (𝔼 r ∈ primeMods m, energy N M r v) ≤ B^2 * (N : ℝ) * (M : ℝ)^2)
    (b c : ℕ) (S : Finset ℤ) :
    (𝔼 r ∈ primeMods m, ∑ t ∈ S, rowDelta W r b c N u v t ^ 2) ≤
      256 * (N : ℝ)^3 * (A * B) := by
  have hNN (r : ℕ) (hr : r ∈ primeMods m) : N ≤ r * M := by
    have h := (mem_Ioc.mp (mem_filter.mp hr).1).1
    exact hpar.1.trans (Nat.mul_le_mul_right _ h.le)
  have hnon (f : ℤ → ℝ) (hf : ∀ x, x ∉ seg N → f x = 0) (r : ℕ) (hr : r ∈ primeMods m) :
      0 ≤ energy N M r f := by
    have : Fact r.Prime := ⟨(mem_filter.mp hr).2⟩
    exact energy_nonneg (hNN r hr) hf
  have hcs := cs_expect (hnon u hu) (hnon v hv) (by positivity) heu hev
  have hprod : Real.sqrt (A^2 * (N : ℝ) * (M : ℝ)^2 * (B^2 * N * (M : ℝ)^2)) =
      A * B * N * (M : ℝ)^2 := by
    rw [← Real.sqrt_sq (show 0 ≤ A * B * N * (M : ℝ)^2 by positivity)]
    congr 1
    ring
  have hp : (R m : ℝ) * M ≤ 4 * (N : ℝ) := by exact_mod_cast hpar.2
  calc
    _ ≤ 16 * (R m : ℝ)^2 * (𝔼 r ∈ primeMods m,
        Real.sqrt (energy N M r u) * Real.sqrt (energy N M r v)) := by
      rw [mul_expect]
      refine expect_le_expect fun r hr => ?_
      have : Fact r.Prime := ⟨(mem_filter.mp hr).2⟩
      obtain ⟨hr₁,hr₂⟩ := mem_Ioc.mp (mem_filter.mp hr).1
      refine (rowDelta_sq (lt_of_le_of_lt hR hr₁) (hNN r hr) hW
        (lt_of_le_of_lt hWR hr₁) hu hv b c S).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hb : (r : ℝ) ≤ 2 * R m := by exact_mod_cast hr₂
      nlinarith only [sq_le_sq₀ (Nat.cast_nonneg (α := ℝ) r) (by positivity) |>.mpr hb]
    _ ≤ 16 * (R m : ℝ)^2 * (A * B * N * (M : ℝ)^2) := by
      rw [hprod] at hcs
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 16 * (N : ℝ) * (A * B) * ((R m : ℝ) * M)^2 := by ring
    _ ≤ 16 * (N : ℝ) * (A * B) * (4 * (N : ℝ))^2 := by gcongr
    _ = _ := by ring

end

end GBDiag.Row
