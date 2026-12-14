import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.IntervalCharacters

/- Adapted from BilinearCutoff by tbbnozomi, revision 2969976cb. -/

open Finset
open Fkm2014.Interval

namespace Fkm2014.Cutoff

private theorem sum_residues {E : Type*} [AddCommMonoid E] {q : ℕ} [NeZero q]
    (f : ZMod q → E) : ∑ x, f x = ∑ k ∈ range q, f (k : ZMod q) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm

noncomputable def kernelCap (q k : ℕ) : ℝ :=
  if k = 0 then q else (q : ℝ) * ((k : ℝ)⁻¹ + ((q-k : ℕ) : ℝ)⁻¹)

theorem kernelCap_pos {q k : ℕ} (hq : 0 < q) (_hk : k < q) : 0 < kernelCap q k := by
  by_cases hk0 : k = 0
  · simpa only [kernelCap, hk0, ite_true] using (Nat.cast_pos.mpr hq : (0 : ℝ) < q)
  · rw [kernelCap, ite_eq_right hk0]
    have : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    positivity

theorem cap_majorizes {q T : ℕ} [NeZero q] (hT : T ≤ q) (k : ZMod q) :
    ‖intervalFourier q 0 T k‖ ≤ kernelCap q k.val := by
  by_cases hk : k.val = 0
  · rw [kernelCap, ite_eq_left hk]
    exact (intervalFourier_norm_le_length _ _ _).trans (by exact_mod_cast hT)
  · rw [kernelCap, ite_eq_right hk]
    simpa only [ZMod.natCast_zmod_val] using
      (intervalFourier_norm_le_reciprocals (q:=q) 0 T k.val (Nat.pos_of_ne_zero hk) k.val_lt)

theorem cap_total {q : ℕ} [NeZero q] :
    (∑ k : ZMod q, kernelCap q k.val) ≤ (q : ℝ)*(3+2*Real.log q) := by
  have hq : 0 < q := NeZero.pos q
  rw [sum_residues]
  calc
    _ = ∑ k ∈ range q, kernelCap q k := by
      apply sum_congr rfl
      intro k hk
      rw [ZMod.val_natCast_of_lt (mem_range.mp hk)]
    _ = (q : ℝ) + ∑ k ∈ Ico 1 q, (q : ℝ)*((k : ℝ)⁻¹+((q-k : ℕ) : ℝ)⁻¹) := by
      rw [sum_range_eq_add_Ico _ hq]
      simp only [kernelCap, ite_true]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [ite_eq_right (Nat.ne_of_gt (mem_Ico.mp hk).1)]
    _ ≤ (q : ℝ) + (q : ℝ)*(2*(harmonic q : ℝ)) := by
      rw [← Finset.mul_sum, sum_add_distrib, sum_Ico_reflect (fun n : ℕ => (n : ℝ)⁻¹)
        1 (m:=q) (n:=q) (by omega)]
      simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
      have H : (∑ k ∈ Ico 1 q, (k : ℝ)⁻¹) ≤ (harmonic q : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast]
        exact sum_le_sum_of_subset_of_nonneg
          (fun k hk => mem_Icc.mpr ⟨(mem_Ico.mp hk).1,(mem_Ico.mp hk).2.le⟩) (by intros; positivity)
      gcongr
      linarith
    _ ≤ _ := by
      have h := harmonic_le_one_add_log q
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q (α:=ℝ))]

theorem column_completion {q : ℕ} [NeZero q] {n T : ℕ} (hn : n < q) (hT : T ≤ q) :
    (if n < T then (1:ℂ) else 0) =
      (q : ℂ)⁻¹ * ∑ k : ZMod q, intervalFourier q 0 T k *
        ZMod.stdAddChar (-k * (n : ZMod q)) := by
  classical
  let F : ZMod q → ℂ := fun j => if j.val < T then 1 else 0
  have hf (k : ZMod q) : ZMod.dft F (-k) = intervalFourier q 0 T k := by
    rw [ZMod.dft_apply, sum_residues]
    calc
      _ = ∑ j ∈ (range q).filter (fun j => j < T), ZMod.stdAddChar (k * (j : ZMod q)) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j hj
        simp only [F, ZMod.val_natCast_of_lt (mem_range.mp hj), mul_neg, neg_neg, smul_eq_mul]
        by_cases hp : j < T <;> simp only [hp, ite_true, ite_false, mul_comm, one_mul, zero_mul]
      _ = _ := by
        have hset : (range q).filter (fun j => j < T) = range T := by
          ext j; simp only [mem_filter,mem_range]; omega
        simp only [hset,intervalFourier,Int.cast_zero,zero_add]
  have h := congrFun (ZMod.dft.symm_apply_apply F) (n : ZMod q)
  rw [ZMod.invDFT_apply] at h
  simp only [smul_eq_mul] at h
  have hsum : (∑ k : ZMod q, ZMod.stdAddChar (k*(n:ZMod q)) * ZMod.dft F k) =
      ∑ k : ZMod q, intervalFourier q 0 T k * ZMod.stdAddChar (-k*(n : ZMod q)) := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod q)) (fun k => ZMod.stdAddChar (k*(n:ZMod q)) * ZMod.dft F k)]
    simp only [Equiv.neg_apply,hf]
    apply sum_congr rfl
    intro k _
    exact mul_comm _ _
  simpa only [hsum,F,ZMod.val_natCast_of_lt hn] using h.symm

theorem cutoff_le_rectangles {ι : Type*} (I : Finset ι) (J : Finset ℕ) {q : ℕ}
    [NeZero q] (hJ : ∀ n ∈ J, n < q) (T : ι → ℕ) (hT : ∀ m ∈ I, T m ≤ q)
    (Z : ι → ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hrect : ∀ (a : ι → ℂ) (b : ℕ → ℂ), (∀ m ∈ I, ‖a m‖ ≤ 1) →
      (∀ n ∈ J, ‖b n‖ ≤ 1) → ‖∑ m ∈ I, a m * ∑ n ∈ J, b n * Z m n‖ ≤ B) :
    ‖∑ m ∈ I, ∑ n ∈ J, (if n < T m then Z m n else 0)‖ ≤
      (3+2*Real.log q)*B := by
  classical
  let A := fun (k : ZMod q) (m : ι) => intervalFourier q 0 (T m) k
  let D := fun (k : ZMod q) (n : ℕ) => ZMod.stdAddChar (-k*(n : ZMod q))
  let H := fun (k : ZMod q) => ∑ m ∈ I, A k m * ∑ n ∈ J, D k n * Z m n
  have hSum : (∑ m ∈ I, ∑ n ∈ J, if n < T m then Z m n else 0) =
      (q : ℂ)⁻¹ * ∑ k, H k := by
    calc
      _ = ∑ m ∈ I, ∑ n ∈ J, (q : ℂ)⁻¹ * ∑ k, A k m * (D k n * Z m n) := by
        apply sum_congr rfl
        intro m hm
        apply sum_congr rfl
        intro n hn
        have hp := congrArg (fun v : ℂ => v * Z m n) (column_completion (hJ n hn) (hT m hm))
        rw [ite_mul, one_mul, zero_mul, mul_assoc, Finset.sum_mul] at hp
        simpa only [A,D,mul_assoc] using hp
      _ = _ := by
        simp only [H, Finset.mul_sum]
        rw [Finset.sum_comm (s:=univ) (t:=I)]
        apply sum_congr rfl
        intro m _
        rw [Finset.sum_comm (s:=J) (t:=univ)]
  have hEach (k : ZMod q) : ‖H k‖ ≤ kernelCap q k.val * B := by
    let c := kernelCap q k.val
    have hc : 0 < c := kernelCap_pos (NeZero.pos q) k.val_lt
    have hrect' := hrect (fun m => A k m / (c : ℂ)) (D k) (by
      intro m hm
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      exact (div_le_one hc).2 (cap_majorizes (hT m hm) k))
      (fun n _ => (stdAddChar_norm _).le)
    have heq : (c : ℂ)*(∑ m ∈ I, A k m / (c : ℂ) * ∑ n ∈ J, D k n * Z m n) = H k := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro m _
      have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      field_simp
    rw [← heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hrect' hc.le
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [hSum,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ k, kernelCap q k.val * B :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun k _ => hEach k))
        (inv_nonneg.mpr hq0.le)
    _ ≤ (q : ℝ)⁻¹ * (((q : ℝ)*(3+2*Real.log q))*B) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap_total hB)
        (inv_nonneg.mpr hq0.le)
    _ = _ := by field_simp

end Fkm2014.Cutoff
