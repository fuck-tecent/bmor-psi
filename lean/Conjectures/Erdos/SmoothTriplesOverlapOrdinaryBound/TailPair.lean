import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailGap

namespace OrdinaryTailInput
open Filter Topology Finset

private theorem shifted (N : ℕ) (b : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, b (n+1)) = (∑ n ∈ Icc 1 N, b n) + b (N+1) - b 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega) b, ih]
    ring

private theorem cut (N : ℕ) (h : 3 ≤ N) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 2 (N-1-1), f n) =
      (∑ n ∈ Icc 1 N, f n) - f 1 - f (N-1) - f N := by
  have he : Icc 1 (N-1-1) = insert 1 (Icc 2 (N-1-1)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have h1 := sum_Icc_succ_top (a:=1) (b:=N-1) (by omega) f
  have h2 := sum_Icc_succ_top (a:=1) (b:=N-1-1) (by omega) f
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N-1)] at h2
  rw [h1, h2, he, sum_insert (by simp)]
  ring

private theorem edgeZero (f : ℝ → ℝ) (h : ∀ x, f x = 0 ∨ f x = 1) :
    Tendsto (fun x => f x / x) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero (𝕜 := ℝ))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_nonneg (by rcases h x with h|h <;> simp [h]) hx.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by rcases h x with h|h <;> simp [h]) hx.le

private theorem tail01 (X a : ℝ) (n : ℕ) : tail X a n = 0 ∨ tail X a n = 1 := by
  unfold tail
  split <;> simp

theorem pair (decay : ∀ a b : ℝ, 25/28 ≤ a → a < 1 → 25/28 ≤ b → b < 1 →
    Tendsto (fun X : ℝ => (∑ n ∈ Icc 1 ⌊X⌋₊, dev X a n * (tail X b (n+1) : ℂ)) /
      (X:ℂ)) atTop (nhds 0) ∧
    Tendsto (fun X : ℝ => (∑ n ∈ Icc 1 ⌊X⌋₊, dev X b n) / (X:ℂ)) atTop (nhds 0)) :
    pairLaw := by
  intro u v hu hu' hv hv'
  let a := 1-u
  let b := 1-v
  obtain ⟨h₁,h₂⟩ := decay a b (by unfold a; linarith) (by unfold a; linarith)
    (by unfold b; linarith) (by unfold b; linarith)
  have hA : Tendsto (fun X : ℝ => (∑ n ∈ Icc 1 ⌊X⌋₊,
      (tail X a n + Real.log a)*tail X b (n+1))/X) atTop (𝓝 0) := by
    apply Filter.tendsto_ofReal_iff.mp
    simpa only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_zero, dev] using h₁
  have hB : Tendsto (fun X : ℝ => (∑ n ∈ Icc 1 ⌊X⌋₊,
      (tail X b n + Real.log b))/X) atTop (𝓝 0) := by
    apply Filter.tendsto_ofReal_iff.mp
    simpa only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_zero, dev] using h₂
  let f := fun (X : ℝ) (n : ℕ) => tail X a n * tail X b (n+1)
  have hf (n : ℝ → ℕ) := edgeZero (fun X => f X (n X)) (by
    intro X
    unfold f
    rcases tail01 X a (n X) with h|h
    · simp [h]
    · rw [h, one_mul]; exact tail01 _ _ _)
  have hb := edgeZero (fun X : ℝ => tail X b (⌊X⌋₊+1)) (fun X => tail01 X b _)
  have hc := edgeZero (fun X => tail X b 1) (fun X => tail01 X b _)
  have hshift := ((hB.sub ((tendsto_nat_floor_div_atTop (R:=ℝ)).mul_const
    (Real.log b))).add hb).sub hc
  have hmain := hA.sub (hshift.const_mul (Real.log a))
  have ht := ((hmain.sub (hf (fun _ => 1))).sub (hf (fun X => ⌊X⌋₊-1))).sub
    (hf (fun X => ⌊X⌋₊))
  have lim : 0 - Real.log a * (0 - 1 * Real.log b + 0 - 0) - 0 - 0 - 0 =
      Real.log (1-u)*Real.log (1-v) := by change _ = Real.log a * Real.log b; ring
  rw [lim] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (3:ℝ)] with X hx
  have he : hits X u v = (∑ n ∈ Icc 2 (⌊X⌋₊-1-1), f X n) / X := by
    unfold hits
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have hn' := (mem_Icc.mp hn).1
    unfold f a b
    rw [tail_gap X u (by linarith) hu hu' n (by omega),
        tail_gap X v (by linarith) hv hv' (n+1) (by omega)]
    by_cases h : gap X n < u <;> simp [h]
  rw [he, cut _ (Nat.le_floor (by exact_mod_cast hx)) (f X)]
  simp only [add_mul, sum_add_distrib, ← mul_sum, shifted, sum_const, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel, f]
  ring

end OrdinaryTailInput
