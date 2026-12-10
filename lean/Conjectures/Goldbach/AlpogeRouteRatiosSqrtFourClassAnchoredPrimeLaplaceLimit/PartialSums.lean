import Mathlib

open Filter Finset Real
open scoped Topology
namespace FourClassLaplace
noncomputable section

def primeTerm (r : (ZMod 4)ˣ) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod 4) = (r : ZMod 4) then Real.log n else 0

def loss (r : (ZMod 4)ˣ) (n : ℕ) : ℝ := primeTerm r n * (n:ℝ)^(-79/32:ℝ)

theorem prime_nonneg (r : (ZMod 4)ˣ) (n : ℕ) : 0 ≤ primeTerm r n := by
  unfold primeTerm
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  · exact le_rfl

theorem loss_nonneg (r : (ZMod 4)ˣ) (n : ℕ) : 0 ≤ loss r n :=
  mul_nonneg (prime_nonneg r n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem loss_summable (r : (ZMod 4)ˣ) : Summable (loss r) := by
  apply Summable.of_nonneg_of_le (loss_nonneg r) _ (Real.summable_nat_rpow.mpr (show (-47/32:ℝ) < -1 by norm_num))
  intro n
  unfold loss primeTerm
  split_ifs with h
  · have hn : 0 < (n:ℝ) := by exact_mod_cast h.1.pos
    calc
      _ ≤ (n:ℝ)*(n:ℝ)^(-79/32:ℝ) := by
        gcongr
        linarith [Real.log_le_sub_one_of_pos hn]
      _ = _ := by rw [show (-47/32:ℝ) = 1 + (-79/32) by norm_num, Real.rpow_add hn, Real.rpow_one]
  · simp [Real.rpow_nonneg]

lemma prime_limit (r : (ZMod 4)ˣ)
    (hAP : Tendsto (fun t : ℝ => (∑ n ∈ (range (⌊t⌋₊+1)).filter
      (fun n : ℕ => (n : ZMod 4) = (r : ZMod 4)), ArithmeticFunction.vonMangoldt n)/t) atTop (𝓝 (1/2))) :
    Tendsto (fun t : ℝ => (∑ n ∈ range (⌊t⌋₊+1), primeTerm r n)/t) atTop (𝓝 (1/2)) := by
  let P := fun n : ℕ => (n : ZMod 4) = (r : ZMod 4)
  have he := Chebyshev.isLittleO_sum_vonMangoldt_with_sum_prime_log_with P
  have hz := (Asymptotics.isLittleO_id_iff_tendsto (by simp)).mp he
  have hi (m : ℕ) : range (m+1) = insert 0 (Ioc 0 m) := by
    ext i
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  have h := hAP.sub hz
  rw [sub_zero] at h
  apply h.congr
  intro t
  simp only [id_eq, Pi.sub_apply, hi, sum_filter, sum_insert (by simp : 0 ∉ Ioc 0 ⌊t⌋₊),
    (show ArithmeticFunction.vonMangoldt 0 = 0 by simp), ite_self, zero_add, primeTerm, Nat.not_prime_zero,
    false_and, ite_false, P]
  ring

lemma anchored_limit (r : (ZMod 4)ˣ)
    (h : Tendsto (fun t : ℝ => (∑ n ∈ range (⌊t⌋₊+1), primeTerm r n)/t) atTop (𝓝 (1/2))) :
    Tendsto (fun t : ℝ => (∑ n ∈ range (⌊t⌋₊+1), (primeTerm r n-loss r n))/t)
      atTop (𝓝 (1/2)) := by
  have z : Tendsto (fun t : ℝ => (∑ n ∈ range (⌊t⌋₊+1), loss r n)/t) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_const_nhds (x := ∑' n, loss r n)).div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact div_nonneg (sum_nonneg (fun n _ => loss_nonneg r n)) ht.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact div_le_div_of_nonneg_right ((loss_summable r).sum_le_tsum _ (fun n _ => loss_nonneg r n)) ht.le
  simpa only [sum_sub_distrib,sub_div,sub_zero] using h.sub z
end
end FourClassLaplace
