import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowSquare

namespace GBDiag.Refine

noncomputable section
open Finset
open scoped BigOperators

private theorem fiber_card (r d : ℕ) [NeZero r] [NeZero d]
    (π : ZMod (r*d) →+* ZMod r) (a : ZMod r) :
    (univ.filter fun j : ZMod (r*d) => π j = a).card ≤ d := by
  refine le_trans (b := (range d).card) ?_ (card_range d).le
  apply card_le_card_of_injOn (fun j => j.val / r)
  · intro j _
    rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul (NeZero.pos r), mul_comm d r]
    exact j.val_lt
  · intro j hj k hk he
    have h : π j = π k := (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm
    have hm : (j.val : ZMod r) = (k.val : ZMod r) := by
      rw [← map_natCast π, ← map_natCast π k.val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, h]
    rw [ZMod.natCast_eq_natCast_iff'] at hm
    change j.val / r = k.val / r at he
    apply ZMod.val_injective
    have ha := Nat.mod_add_div j.val r
    rw [hm, he, Nat.mod_add_div] at ha
    exact ha.symm

private theorem row_le (r d : ℕ) [NeZero r] [NeZero d] (N : ℕ) (F : ℤ → ℝ) :
    (∑ a : ZMod r, (∑ x ∈ seg N, if (x : ZMod r) = a then F x else 0)^2) ≤
    (d : ℝ) * ∑ j : ZMod (r*d), (∑ x ∈ seg N, if (x : ZMod (r*d)) = j then F x else 0)^2 := by
  let π : ZMod (r*d) →+* ZMod r := ZMod.castHom (dvd_mul_right _ _) _
  let col (j : ZMod (r*d)) := ∑ x ∈ seg N, if (x : ZMod (r*d)) = j then F x else 0
  rw [← sum_fiberwise univ π (fun j => col j ^ 2), Finset.mul_sum]
  apply sum_le_sum
  intro a _
  have h : (∑ x ∈ seg N, if (x : ZMod r) = a then F x else 0) =
      ∑ j ∈ univ.filter (fun j => π j = a), col j := by
    unfold col
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp
  rw [h]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_card r d π a)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem seg_size (N : ℕ) : (seg N).card = N := by
  rw [seg, Int.card_Icc]; omega

theorem rad_size (N : ℕ) : (rad N).card = 2*N+1 := by
  rw [rad, Int.card_Icc]; omega

def stepMean (N M D d : ℕ) (f : ℤ → ℝ) (r : ℤ) : ℝ :=
  𝔼 h₀ ∈ rad (M / D), 𝔼 g ∈ rad M, 𝔼 x ∈ seg N,
    quad f x (r * ((d:ℤ) * h₀)) (r * g)

private theorem quad_row {N M r : ℕ} [NeZero r] (hr : N ≤ r * (M+1))
    {f : ℤ → ℝ} (hf : ∀ x, x ∉ seg N → f x = 0) (v : ℤ) :
    (∑ h ∈ rad M, ∑ x ∈ seg N, quad f x ((r:ℤ)*h) v) =
    ∑ a : ZMod r, (∑ x ∈ seg N, if (x : ZMod r) = a then f x * f (x+v) else 0)^2 := by
  rw [← row_square hr (F := fun x => f x * f (x+v)) (fun x hx => by rw [hf x hx, zero_mul]),
    Finset.sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold quad
  ring

private theorem step_sum {N M D d r : ℕ} [NeZero r] [NeZero d]
    (hr : N ≤ r*M) (hD : 0 < D) (hd : D ≤ d)
    {f : ℤ → ℝ} (hf : ∀ x, x ∉ seg N → f x = 0) :
    stepMean N M D d f r =
    (∑ g ∈ rad M, ∑ a : ZMod (r*d),
      (∑ x ∈ seg N, if (x : ZMod (r*d)) = a then f x * f (x+(r:ℤ)*g) else 0)^2)
      / (N:ℝ) / ((rad M).card:ℝ) / ((rad (M/D)).card:ℝ) := by
  have hh : N ≤ r*d*(M/D+1) := by
    rw [mul_assoc, mul_comm d]
    refine hr.trans (Nat.mul_le_mul_left r ?_)
    exact le_trans ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)).le
      (Nat.mul_le_mul_left _ hd)
  unfold stepMean
  simp_rw [expect_eq_sum_div_card, ← Finset.sum_div, seg_size]
  congr 3
  rw [Finset.sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← quad_row hh hf]
  simp only [Nat.cast_mul, mul_assoc]

theorem step_nonneg {N M D d r : ℕ} (hr₀ : 0 < r) (hr : N ≤ r*M)
    (hD : 0 < D) (hd : D ≤ d) {f : ℤ → ℝ} (hf : ∀ x, x ∉ seg N → f x = 0) :
    0 ≤ stepMean N M D d f r := by
  let : NeZero r := ⟨hr₀.ne'⟩
  let : NeZero d := ⟨(hD.trans_le hd).ne'⟩
  rw [step_sum hr hD hd hf]
  positivity

private theorem step_cost {M D d : ℕ} (_hm : D ≤ M) (hd : d < 2*D) :
    (d:ℝ) * ((rad M).card:ℝ) * ((rad (M/D)).card:ℝ) ≤ 18 * (M:ℝ)^2 := by
  rw [rad_size, rad_size]
  have h : d * (2*M+1) * (2*(M/D)+1) ≤ 18 * M^2 := by
    have hq : D * (2*(M/D)+1) ≤ 3*M := by
      rw [Nat.mul_add, mul_one, mul_left_comm]
      have := Nat.mul_div_le M D
      omega
    rw [mul_right_comm]
    calc
      _ ≤ (2*D) * (2*(M/D)+1) * (3*M) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hd.le) (by omega)
      _ = 2 * (D * (2*(M/D)+1)) * (3*M) := by ring
      _ ≤ 2 * (3*M) * (3*M) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq)
      _ = _ := by ring
  exact_mod_cast h

theorem energy_le_step {N M D d r : ℕ} (hN : 0 < N) (hr₀ : 0 < r) (hr : N ≤ r*M)
    (hD : 0 < D) (hM : D ≤ M) (hd : d ∈ band D)
    {f : ℤ → ℝ} (hf : ∀ x, x ∉ seg N → f x = 0) :
    energy N M r f ≤ 18 * stepMean N M D d f r * (N:ℝ) * (M:ℝ)^2 := by
  obtain ⟨hd₀, hd₁⟩ := mem_Ico.mp hd
  let : NeZero r := ⟨hr₀.ne'⟩
  let : NeZero d := ⟨(hD.trans_le hd₀).ne'⟩
  have hfull := step_nonneg hr₀ hr hD hd₀ hf
  have hrow := hr.trans (Nat.mul_le_mul_left r (Nat.le_succ M))
  unfold energy
  calc
    _ = ∑ g ∈ rad M, ∑ h ∈ rad M, ∑ x ∈ seg N, quad f x ((r:ℤ)*h) ((r:ℤ)*g) := by
      rw [Finset.sum_comm, Finset.sum_comm (s := rad M) (t := rad M)]
      exact sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ g ∈ rad M, (d:ℝ) * ∑ a : ZMod (r*d),
        (∑ x ∈ seg N, if (x : ZMod (r*d)) = a then f x * f (x+(r:ℤ)*g) else 0)^2 := by
      refine sum_le_sum fun g _ => ?_
      rw [quad_row hrow hf]
      exact row_le r d N (fun x => f x * f (x+(r:ℤ)*g))
    _ = ((d:ℝ) * ((rad M).card:ℝ) * ((rad (M/D)).card:ℝ)) *
        stepMean N M D d f r * (N:ℝ) := by
      rw [← Finset.mul_sum, step_sum hr hD hd₀ hf, rad_size, rad_size]
      field_simp
    _ ≤ (18*(M:ℝ)^2) * stepMean N M D d f r * (N:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (step_cost hM hd₁) hfull)
        (Nat.cast_nonneg _)
    _ = _ := by ring

end
end GBDiag.Refine
