import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PowerGram
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.BetaFourier
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PrefixToIntervals

noncomputable section
open Finset KcNpc
open scoped Classical
namespace KcNpcShift.Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

private def band (y : ℝ) : Finset ℕ :=
  (Icc 1 (Nat.floor (2*y) - Nat.floor y)).image (fun n => Nat.floor y + n)

private theorem band_contains {y : ℝ} (hy : 0 ≤ y) : Endpoints.primes y ⊆ band y := by
  intro r hr
  obtain ⟨hr0,hr1⟩ := mem_filter.mp hr
  have hu : (Nat.floor y : ℝ) < (r : ℝ) := (Nat.floor_le hy).trans_lt hr1.1
  have hru : Nat.floor y < r := by exact_mod_cast hu
  have htop := (mem_Icc.mp hr0).2
  exact mem_image.mpr ⟨r - Nat.floor y, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private theorem band_transform (R y : ℝ) (d : ℕ) (α : ℝ) :
    transform (band y) (fun r => (betaWeight m R (r : ℤ) : ℂ))
      (fun r => (r : ℝ) ^ d) α =
        betaPowerSum m R d α (Nat.floor y) (Nat.floor (2*y) - Nat.floor y) := by
  have hi : Set.InjOn (fun n : ℕ => Nat.floor y + n)
      (↑(Icc 1 (Nat.floor (2*y) - Nat.floor y)) : Set ℕ) := by
    intro n _ k _ he
    exact Nat.add_left_cancel he
  unfold transform band betaPowerSum
  rw [sum_image hi]
  apply sum_congr rfl
  intro n _
  rw [unitExp_eq_eK]

private theorem prime_transform (d J j : ℕ) (y : ℝ) (c : ℕ → ℝ) :
    transform (Endpoints.primes y) (fun r => (c r : ℂ))
      (fun r => (r : ℝ) ^ d) (tone J (1 * (j : ℤ))) =
      ∑ r ∈ Endpoints.primes y, (c r : ℂ) *
        eK (((2 * r ^ d : ℕ) : ℝ) * (j : ℝ) / (J : ℝ)) := by
  unfold transform
  apply sum_congr rfl
  intro r _
  rw [unitExp_eq_eK]
  have he : tone J (1 * (j : ℤ)) * (r : ℝ) ^ d =
      ((2 * r ^ d : ℕ) : ℝ) * (j : ℝ) / (J : ℝ) := by
    unfold tone
    push_cast
    ring
  rw [he]

/-- From signed rows on the full integer interval to the prime term in the
finite Fourier pairing. No division of a frequency by two is used. -/
theorem prime_grid {R y H M w : ℝ} {d J : ℕ}
    (hJ : 1 ≤ J) (hy : 0 ≤ y) (hR : R ≤ y)
    (hH : 0 < H) (hM : 0 ≤ M)
    (hnn : ∀ n : ℤ, 0 ≤ betaWeight m R n)
    (hon : ∀ r : ℕ, r.Prime → R < (r : ℝ) → betaWeight m R (r : ℤ) = H)
    (hr : ∀ D : Finset ℤ, D ⊆ Icc (-(J : ℤ)) (J : ℤ) → D.Nonempty → D.card ≤ J →
      (∑ q ∈ D, ‖betaPowerSum m R d (tone J q)
        (Nat.floor y) (Nat.floor (2*y) - Nat.floor y)‖) ≤
        M * (D.card : ℝ) ^ (1 - 2*w))
    (c : ℕ → ℝ) (hc : ∀ r ∈ Endpoints.primes y, ‖(c r : ℂ)‖ ≤ 1) :
    GridWeak (range J) (fun j : ℕ =>
      ‖∑ r ∈ Endpoints.primes y, (c r : ℂ) *
        eK (((2 * r ^ d : ℕ) : ℝ) * (j : ℝ) / (J : ℝ))‖) (M / H) w := by
  have hrows : Rows J (band y) (fun r => betaWeight m R (r : ℤ))
      (fun r => (r : ℝ) ^ d) M w := by
    intro D hD hn hd
    simp_rw [band_transform m R y d]
    exact hr D hD hn hd
  have heq : ∀ r ∈ Endpoints.primes y, betaWeight m R (r : ℤ) = H := by
    intro r hr'
    have hx := (mem_filter.mp hr').2
    exact hon r hx.2.2 (hR.trans_lt hx.1)
  have h := gridWeak hJ (band_contains hy) (fun r _ => hnn (r : ℤ)) hH hM heq
    hrows (s := 1) (Or.inl rfl) (fun r => (c r : ℂ)) hc
  simp_rw [prime_transform] at h
  exact h

theorem grid_rescale {J : ℕ} {f : ℕ → ℝ} {N y A H C w : ℝ}
    (hy : 1 < y) (h1 : y ≤ N) (h2 : N ≤ 2 * y)
    (hA : 0 ≤ A) (hC : 0 < C) (hH : C * Real.log N ≤ H)
    (hg : GridWeak (range J) f (A * N / H) w) :
    GridWeak (range J) f ((2 * A / C) * (y / Real.log y)) w := by
  have hy0 : 0 < y := by linarith
  have hlog := Real.log_pos hy
  have hl : C * Real.log y ≤ H :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hy0 h1) hC.le).trans hH
  have hpos := mul_pos hC hlog
  intro E hE hn
  obtain ⟨j,hj,hb⟩ := hg E hE hn
  refine ⟨j,hj,hb.trans ?_⟩
  calc
    _ ≤ A * N / (C * Real.log y) :=
      div_le_div_of_nonneg_left (mul_nonneg hA (hy0.le.trans h1)) hpos hl
    _ ≤ A * (2*y) / (C * Real.log y) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA) hpos.le
    _ = _ := by rw [div_mul_div_comm]; ring

end KcNpcShift.Gram
end
