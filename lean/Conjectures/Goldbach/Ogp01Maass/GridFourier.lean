import Conjectures.Goldbach.Ogp01Maass.CuspGradient

noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift
open scoped ComplexConjugate

lemma grid_residue {q i j : ℕ} (hi : i ∈ range q) (hj : j ∈ range q) :
    (q:ℤ) ∣ (i:ℤ)-j ↔ i = j := by
  obtain hi' := mem_range.mp hi
  obtain hj' := mem_range.mp hj
  refine ⟨fun h => ?_,fun e => by rw [e,sub_self]; exact dvd_zero _⟩
  by_contra hne
  have hdv := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
  have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hdv
  omega

-- Parseval for a complete set of residues, adapting DeltaShift.energy_identity
-- from Conjectures.Goldbach.Anon01Shift.Fourier by lovelytoady.
theorem grid_energy {q : ℕ} (hq : 0 < q) (c : ℕ → ℂ) :
    (∑ m ∈ range q, ‖∑ n ∈ range q, c n * phase q (n*(m:ℤ))‖^2) =
      (q:ℝ) * ∑ n ∈ range q, ‖c n‖^2 := by
  apply Complex.ofReal_injective
  have he (z : ℂ) : ((‖z‖^2 : ℝ):ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, mul_sum]
  simp only [he, map_sum, map_mul, ← phase_neg, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, sum_eq_single_of_mem i hi]
  · simp_rw [show ∀ m : ℕ, c i * phase q (i*(m:ℤ)) * (conj (c i) * phase q (-(i*(m:ℤ)))) =
        c i * conj (c i) from fun m => by
      rw [mul_mul_mul_comm, ← phase_add, add_neg_cancel, phase_zero, mul_one]]
    rw [sum_const, card_range, nsmul_eq_mul]
  · intro j hj hne
    have hv (m : ℕ) : c i * phase q (i*(m:ℤ)) * (conj (c j) * phase q (-(j*(m:ℤ)))) =
        c i * conj (c j) * phase q (((i:ℤ)-j)*m) := by
      rw [mul_mul_mul_comm, ← phase_add, sub_mul, sub_eq_add_neg]
    simp_rw [hv]
    rw [← mul_sum, orthogonality hq, ite_eq_right (mt (grid_residue hi hj).mp (Ne.symm hne)), mul_zero]

lemma grid_energy_le {q : ℕ} (hq : 0 < q) (c : ℕ → ℂ) {A : ℝ}
    (h : ∀ j : ℤ, ‖∑ n ∈ range q, c n * phase q (n*j)‖ ≤ A) :
    (∑ n ∈ range q, ‖c n‖^2) ≤ A^2 := by
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hq : 0 < (q:ℝ)), ← grid_energy hq]
  refine (sum_le_card_nsmul (range q) _ (A^2) (fun m _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h (m:ℤ)) 2)).trans_eq ?_
  rw [card_range,nsmul_eq_mul]

def grid_coeff (q : ℕ) (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  (∑ k ∈ range q, g (k/(q:ℝ)) * phase q (-(k:ℤ)*n)) / (q:ℂ)

lemma grid_inverse_nat {q : ℕ} (hq : 0 < q) (g : ℝ → ℂ) {j : ℕ} (hj : j ∈ range q) :
    g (j/(q:ℝ)) = ∑ n ∈ range q, grid_coeff q g n * phase q (n*(j:ℤ)) := by
  simp only [grid_coeff,div_mul_eq_mul_div,sum_mul]
  rw [← sum_div,sum_comm,sum_eq_single_of_mem j hj]
  · have he (n : ℕ) : g (j/(q:ℝ)) * phase q (-(j:ℤ)*n) * phase q (n*(j:ℤ)) =
        g (j/(q:ℝ)) := by
      rw [mul_assoc,← phase_add,neg_mul,mul_comm (n:ℤ),neg_add_cancel,phase_zero,mul_one]
    simp_rw [he]
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _
      (by exact_mod_cast hq.ne' : (q:ℂ) ≠ 0)]
  intro k hk hne
  have he (n : ℕ) : g (k/(q:ℝ)) * phase q (-(k:ℤ)*n) * phase q (n*(j:ℤ)) =
      g (k/(q:ℝ)) * phase q (((j:ℤ)-k)*n) := by
    rw [mul_assoc, ← phase_add,show -(k:ℤ)*n + n*(j:ℤ) = ((j:ℤ)-k)*n by ring]
  simp_rw [he]
  rw [← mul_sum,orthogonality hq,ite_eq_right (mt (grid_residue hj hk).mp hne.symm),mul_zero]

theorem grid_inverse {q : ℕ} (hq : 0 < q) {g : ℝ → ℂ} (hp : Function.Periodic g 1)
    (j : ℤ) : g ((j:ℝ)/q) = ∑ n ∈ range q, grid_coeff q g n * phase q (n*j) := by
  let : NeZero q := ⟨hq.ne'⟩
  let u := (j:ZMod q).val
  have hu : ((u:ℤ):ZMod q) = (j:ZMod q) := by rw [Int.cast_natCast,ZMod.natCast_val,ZMod.cast_id]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hu
  have hk' : (j:ℝ)-u = (q:ℝ)*k := by exact_mod_cast hk
  have he : (j:ℝ)/q = (u:ℝ)/q + (k:ℝ)*1 := by
    have hq' : (q:ℝ) ≠ 0 := by positivity
    rw [sub_eq_iff_eq_add.mp hk',add_div,mul_div_cancel_left₀ _ hq',mul_one,add_comm]
  rw [he,hp.int_mul k,grid_inverse_nat hq g (mem_range.mpr (ZMod.val_lt (j:ZMod q)))]
  refine sum_congr rfl fun n _ => congrArg (grid_coeff q g n * ·) (phase_congr hq ?_)
  rw [Int.cast_mul,Int.cast_mul,hu]

theorem grid_fourier_of_scalar (h : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q.Prime → ∀ M y : ℝ,
    0 < M → 0 < y → ∀ c : ℕ → ℂ, (∑ n ∈ range q, ‖c n‖^2) ≤ M^2 →
    (∑ n ∈ range q, ‖c n * (phase q n - 1)‖^2) ≤ (M/((q:ℝ)*y))^2 →
    (∑ n ∈ range q, ‖c n‖) ≤ C*M*(1+Real.sqrt (1/y))) : GridFourier := by
  obtain ⟨C,hC,hs⟩ := h
  refine ⟨C,hC,?_⟩
  intro q hq M y hM hy g hp hb hd
  have hi := grid_inverse hq.pos hp
  refine ⟨grid_coeff q g,hs q hq M y hM hy _ ?_ ?_,hi⟩
  · apply grid_energy_le hq.pos
    intro j
    rw [← hi]
    exact hb _
  apply grid_energy_le hq.pos
  intro j
  have hl := hd ((j:ℝ)/q)
  rw [← add_div,← Int.cast_one (R := ℝ),← Int.cast_add,hi,hi,← sum_sub_distrib] at hl
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl fun n _ => ?_))) hl
  rw [mul_add,mul_one,phase_add]
  ring

end MaassReduction.Harcos
end
