import Mathlib

noncomputable section
namespace F537Curve.DyadicLift
open Filter WithZero
open scoped Topology WithZero

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰]

def iter (a : F) : ℕ → F
  | 0 => 0
  | n+1 => a - iter a n ^ 2

open Valued

theorem iter_le {a : F} (ha : v a < 1) (n : ℕ) : v (iter a n) ≤ v a := by
  induction n with
  | zero => rw [iter, map_zero]; exact zero_le
  | succ n ih =>
    rw [iter]
    apply v.map_sub_le le_rfl
    rw [map_pow, sq]
    exact (mul_le_of_le_one_right zero_le (ih.trans ha.le)).trans ih

theorem diff {a : F} (ha : v a < 1) (n k : ℕ) :
    v (iter a (n+k) - iter a n) ≤ v a ^ n := by
  induction n with
  | zero => simpa [iter] using (iter_le ha k).trans ha.le
  | succ n ih =>
    rw [Nat.succ_add, iter, iter, sub_sub_sub_cancel_left, v.map_sub_swap,
      sq_sub_sq, map_mul, mul_comm, pow_succ]
    exact mul_le_mul' ih (v.map_add_le (iter_le ha _) (iter_le ha _))

theorem iter_cauchy {a : F} (ha : v a < 1) : CauchySeq (iter a) := by
  unfold CauchySeq
  apply Valued.cauchy_iff.mpr
  refine ⟨inferInstance, fun γ => ?_⟩
  let w : Valuation F ℤᵐ⁰ := v
  obtain ⟨n,hn⟩ := Valued.exists_pow_lt_of_le_exp_neg_one
    (x := a) (by
      by_cases h : v a = 0
      · rw [h]; exact zero_le
      rw [← exp_log h, exp_le_exp]
      rw [← exp_log h, ← exp_zero, exp_lt_exp] at ha
      omega) (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding (f := (w : F →*₀ ℤᵐ⁰))) γ)
  refine ⟨iter a '' Set.Ici n, Filter.image_mem_map (eventually_ge_atTop n), ?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  rw [Valuation.restrict_lt_iff_lt_embedding]
  apply lt_of_le_of_lt _ hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  simpa only [sub_sub_sub_cancel_right] using v.map_sub_le (diff ha n l) (diff ha n k)

theorem square [CompleteSpace F] {a : F} (ha : v a < 1) : IsSquare (1+4*a) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (iter_cauchy ha)
  have hx' : Tendsto (fun n => iter a (n+1)) atTop (𝓝 x) :=
    hx.comp (tendsto_add_atTop_nat 1)
  have he : x = a - x^2 := tendsto_nhds_unique hx' (tendsto_const_nhds.sub (hx.pow 2))
  refine ⟨1+2*x, ?_⟩
  linear_combination -4*he

end F537Curve.DyadicLift

