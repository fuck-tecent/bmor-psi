import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowDefs

namespace GBDiag.Row

noncomputable section
open Finset

variable {r : ℕ} [Fact r.Prime] {N M : ℕ} {u v : ℤ → ℝ}

def pick (N : ℕ) (u v : ℤ → ℝ) (a : ZMod r) (t : ℤ) : ℝ :=
  ∑ x ∈ seg N, if (x : ZMod r) - ((t - x : ℤ) : ZMod r) = a then u x * v (t - x) else 0

def corr (N r : ℕ) (u : ℤ → ℝ) (h : ℤ) (a : ZMod r) : ℝ :=
  ∑ x ∈ seg N, if (x : ZMod r) = a then u x * u (x + (r : ℤ)*h) else 0

private def source (N : ℕ) (a : ZMod r) : Finset (ℤ × ℤ × ℤ) :=
  ((seg (2 * N)) ×ˢ ((seg N) ×ˢ (seg N))).filter fun ⟨t,x,z⟩ =>
    (t - x ∈ seg N ∧ (x : ZMod r) - ((t - x : ℤ) : ZMod r) = a) ∧
    (t - z ∈ seg N ∧ (z : ZMod r) - ((t - z : ℤ) : ZMod r) = a)

private def target (N M : ℕ) (a : ZMod r) : Finset (ℤ × ℤ × ℤ) :=
  (rad M ×ˢ ((seg N) ×ˢ (seg N))).filter fun ⟨h,x,y⟩ =>
    x + (r : ℤ)*h ∈ seg N ∧ y + (r : ℤ)*h ∈ seg N ∧ (x : ZMod r) - y = a

private theorem src_eq (a : ZMod r) (u : ℤ → ℝ)
    (hv : ∀ y, y ∉ seg N → v y = 0) :
    (∑ t ∈ seg (2*N), pick N u v a t ^ 2) =
      ∑ z ∈ source N a, (u z.2.1 * v (z.1-z.2.1)) * (u z.2.2 * v (z.1-z.2.2)) := by
  simp only [source, sum_filter, sum_product, pick, sq, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  by_cases hx : t - x ∈ seg N
  · by_cases hz : t - z ∈ seg N
    · simp only [hx, hz, true_and]
      split_ifs <;> simp_all
    · simp [hz, hv _ hz]
  · simp [hx, hv _ hx]

private theorem dst_eq (a : ZMod r)
    (hu : ∀ x, x ∉ seg N → u x = 0) (hv : ∀ y, y ∉ seg N → v y = 0) :
    (∑ z ∈ target N M a,
      (u z.2.1 * u (z.2.1 + (r : ℤ)*z.1)) * (v z.2.2 * v (z.2.2 + (r : ℤ)*z.1))) =
      ∑ h ∈ rad M, ∑ b : ZMod r, corr N r u h b * corr N r v h (b - a) := by
  simp only [target, sum_filter, sum_product, corr, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm (s := (univ : Finset (ZMod r)))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := (univ : Finset (ZMod r)))]
  refine sum_congr rfl fun y _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases hx : x + (r : ℤ)*h ∈ seg N
  · by_cases hy : y + (r : ℤ)*h ∈ seg N
    · have he : ((x : ZMod r) - y = a) ↔ ((y : ZMod r) = x - a) := by
        rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm (y : ZMod r), eq_comm]
      simp [hx, hy, he]
    · simp [hy, hv _ hy]
  · simp [hx, hu _ hx]

private theorem eq_cast {x z t : ℤ} {a : ZMod r} (hr : 2 < r)
    (hx : (x : ZMod r) - ((t-x : ℤ) : ZMod r) = a)
    (hz : (z : ZMod r) - ((t-z : ℤ) : ZMod r) = a) :
    (z : ZMod r) = x := by
  have h2 : (2 : ZMod r) ≠ 0 := by
    simpa using (show ((2 : ℕ) : ZMod r) ≠ 0 from
      mt (ZMod.natCast_eq_zero_iff 2 r).mp (Nat.not_dvd_of_pos_of_lt (by decide) hr))
  simp only [Int.cast_sub] at hx hz
  apply mul_left_cancel₀ h2
  linear_combination hz - hx

omit [Fact r.Prime] in
private theorem small_shift {x z : ℤ} (hx : x ∈ seg N) (hz : z ∈ seg N)
    (h : N ≤ r * M) (hr : 2 < r) (hdiv : (r : ℤ) ∣ z-x) :
    (z-x) / (r : ℤ) ∈ rad M := by
  have hr' : (0 : ℤ) < r := by omega
  have h' : (N : ℤ) ≤ (r : ℤ) * M := by exact_mod_cast h
  simp only [seg, mem_Icc] at hx hz
  rw [rad, mem_Icc]
  have he := Int.mul_ediv_cancel' hdiv
  constructor
  · apply (mul_le_mul_iff_right₀ hr').mp
    rw [he, mul_neg]
    omega
  · apply (mul_le_mul_iff_right₀ hr').mp
    rw [he]
    omega

private def forward (r : ℕ) (z : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (z.2.1 + (r : ℤ) * z.1 + z.2.2, z.2.1, z.2.1 + (r : ℤ) * z.1)

private def backward (r : ℕ) (z : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  ((z.2.2 - z.2.1) / (r : ℤ), z.2.1, z.1 - z.2.2)

private theorem shift_spec {z : ℤ × ℤ × ℤ} {a : ZMod r}
    (h : z ∈ source N a) (hr : 2 < r) :
    (r : ℤ) ∣ z.2.2 - z.2.1 := by
  obtain ⟨t,x,y⟩ := z
  simp only [source, mem_filter, mem_product] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact eq_cast hr h.2.1.2 h.2.2.2

private theorem forward_mem {z : ℤ × ℤ × ℤ} {a : ZMod r}
    (hz : z ∈ target N M a) : forward r z ∈ source N a := by
  obtain ⟨h,x,y⟩ := z
  simp only [forward, target, source, mem_filter, mem_product] at *
  obtain ⟨⟨_, hx, hy⟩, hx', hy', ha⟩ := hz
  refine ⟨⟨?_, hx, hx'⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [seg, mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at hx' hy ⊢
    omega
  · rwa [show x + (r : ℤ) * h + y - x = y + (r : ℤ) * h by ring]
  · simpa using ha
  · rwa [add_sub_cancel_left]
  · simpa using ha

private theorem backward_mem {z : ℤ × ℤ × ℤ} {a : ZMod r}
    (h : z ∈ source N a) (hr : 2 < r) (hN : N ≤ r * M) :
    backward r z ∈ target N M a := by
  have hd := shift_spec h hr
  obtain ⟨t,x,y⟩ := z
  simp only [backward, target, source, mem_filter, mem_product] at *
  obtain ⟨⟨_, hx, hy⟩, ⟨hx', ex⟩, ⟨hy', ey⟩⟩ := h
  rw [Int.mul_ediv_cancel' hd, add_sub_cancel, show t - y + (y - x) = t - x by ring]
  exact ⟨⟨small_shift hx hy hN hr hd, hx, hy'⟩, hy, hx', (eq_cast hr ex ey) ▸ ey⟩

/-- The two representations with the same sum and the same difference modulo r
have first coordinates separated by r times an integer. -/
theorem pick_sq (hr : 2 < r) (hN : N ≤ r * M)
    (hu : ∀ x, x ∉ seg N → u x = 0) (hv : ∀ y, y ∉ seg N → v y = 0)
    (a : ZMod r) :
    (∑ t ∈ seg (2*N), pick N u v a t ^ 2) =
      ∑ h ∈ rad M, ∑ b : ZMod r, corr N r u h b * corr N r v h (b - a) := by
  rw [src_eq a u hv, ← dst_eq a hu hv]
  symm
  refine sum_bij' (fun z _ => forward r z) (fun z _ => backward r z)
    (fun _ hz => forward_mem hz) (fun _ hz => backward_mem hz hr hN) ?_ ?_ ?_
  · rintro ⟨h,x,y⟩ _
    simp only [forward, backward, add_sub_cancel_left, Int.mul_ediv_cancel_left _
      (show (r : ℤ) ≠ 0 by omega)]
  · rintro ⟨t,x,y⟩ hz
    have hd : (r : ℤ) ∣ y-x := shift_spec hz hr
    simp [forward, backward, Int.mul_ediv_cancel' hd]
  · rintro ⟨h,x,y⟩ _
    simp only [forward, add_sub_cancel_left, show x + (r : ℤ) * h + y - x = y + (r : ℤ) * h by ring]
    ring

end

end GBDiag.Row
