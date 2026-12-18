import Mathlib

open Finset Real

private lemma decaySum {ι : Type} (s : Finset ι) (f : ι → ℕ) (hi : Set.InjOn f s)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∑ i ∈ s, r^(f i) ≤ (1-r)⁻¹ := by
  rw [← sum_image (f := fun n => r^n) hi,← tsum_geometric_of_lt_one hr hr']
  exact (summable_geometric_of_lt_one hr hr').sum_le_tsum _ (fun i _ => pow_nonneg hr i)

private lemma dyadic (j : ℤ) (s : Finset ℤ) :
    (∑ z ∈ s, if j ≤ z then (2:ℝ)^(-((z-j:ℤ):ℝ)) else
      (2:ℝ)^(-(((j-z:ℤ):ℝ)/2))) ≤ 5 := by
  rw [← sum_filter_add_sum_filter_not s (fun z => j ≤ z)]
  apply le_trans _ (show (2:ℝ)+3 ≤ 5 by norm_num)
  apply add_le_add
  · let f := fun z => (z-j).toNat
    have hi : Set.InjOn f ↑(s.filter (fun z => j ≤ z)) := by
      intro x hx y hy he
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      unfold f at he
      omega
    apply le_trans _ ((decaySum _ _ hi (1/2) (by norm_num) (by norm_num)).trans (by norm_num : (1-1/2:ℝ)⁻¹ ≤ 2))
    refine sum_le_sum (fun z hz => ?_)
    have h := (mem_filter.mp hz).2
    rw [ite_eq_left h,show ((z-j:ℤ):ℝ) = (f z:ℝ) by unfold f; exact_mod_cast
      (Int.toNat_of_nonneg (by omega : 0 ≤ z-j)).symm, rpow_neg (by norm_num),rpow_natCast]
    simp
  · let f := fun z => (j-z-1).toNat
    have hi : Set.InjOn f ↑(s.filter (fun z => ¬ j ≤ z)) := by
      intro x hx y hy he
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      unfold f at he
      omega
    have ht := mul_le_mul_of_nonneg_left (decaySum _ _ hi (3/4) (by norm_num) (by norm_num))
      (by norm_num : (0:ℝ) ≤ 3/4)
    apply le_trans _ (ht.trans (by norm_num : (3:ℝ)/4 * (1-3/4)⁻¹ ≤ 3))
    rw [mul_sum]
    refine sum_le_sum (fun z hz => ?_)
    have h := (mem_filter.mp hz).2
    have hh : ((f z + 1 : ℕ):ℝ) = ((j-z:ℤ):ℝ) := by
      unfold f
      have hh' : (((j-z-1).toNat + 1:ℕ):ℤ) = j-z := by omega
      exact_mod_cast hh'
    rw [ite_eq_right h, show -(((j-z:ℤ):ℝ)/2) = (-1/2 : ℝ) * ((f z + 1:ℕ):ℝ) by rw [hh]; ring,
      rpow_mul_natCast (by norm_num), ← pow_succ']
    apply pow_le_pow_left₀ (by positivity)
    rw [show (-1/2 : ℝ) = -(1/2) by ring,rpow_neg (by norm_num),← sqrt_eq_rpow,
      inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

private lemma repeated (M M0 : ℕ) (v : Fin (M+1) → ℤ) (j : ℤ)
    (h : ∀ z, (univ.filter (fun m => v m = z)).card ≤ M0) :
    (∑ m, if j ≤ v m then (2:ℝ)^(-((v m-j:ℤ):ℝ)) else
      (2:ℝ)^(-(((j-v m:ℤ):ℝ)/2))) ≤ (M0:ℝ)*5 := by
  let f := fun z => if j ≤ z then (2:ℝ)^(-((z-j:ℤ):ℝ)) else (2:ℝ)^(-(((j-z:ℤ):ℝ)/2))
  let s := univ.image v
  have hs : ∀ m ∈ univ, v m ∈ s := fun m hm => mem_image_of_mem _ hm
  change (∑ m, f (v m)) ≤ _
  rw [← sum_fiberwise_of_maps_to hs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (dyadic j s) (Nat.cast_nonneg M0))
  rw [mul_sum]
  refine sum_le_sum (fun z hz => ?_)
  have he : (∑ m ∈ univ.filter (fun m => v m = z), f (v m)) =
      ∑ _m ∈ univ.filter (fun m => v m = z), f z :=
    sum_congr rfl (fun m hm => congrArg f (mem_filter.mp hm).2)
  rw [he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h z)) (by unfold f; split <;> positivity)

private lemma halfSeries (n : ℕ) :
    (∑ k : Fin n, (1/2:ℝ)^k.val) ≤ 2 := by
  have h := decaySum (univ : Finset (Fin n)) Fin.val Fin.val_injective.injOn (1/2)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem Conjectures.TriangleLogSaving.T012 : (∀ (N : ℝ) (R K M J M0 : ℕ) (C : ℝ)
  (a : Fin (R + 1) → Fin (J + 1) → ℝ)
  (v : Fin (R + 1) → Fin (K + 2) → Fin (M + 1) → ℤ),
  2 ≤ N → 0 ≤ C →
  (∀ r : Fin (R + 1), ∀ j : Fin (J + 1), 0 ≤ a r j) →
  (∀ r : Fin (R + 1),
    (∑ j : Fin (J + 1), a r j) ≤ C * Real.log (2 * (N / (2 : ℝ) ^ r.1))) →
  (∀ (r : Fin (R + 1)) (k : Fin (K + 2)) (v0 : ℤ),
    (Finset.univ.filter (fun m : Fin (M + 1) => v r k m = v0)).card ≤ M0) →
  (2 : ℝ) * (∑ r : Fin (R + 1),
    (let Xr : ℝ := N / (2 : ℝ) ^ r.1;
     Xr * Real.log (2 * Xr) *
      (∑ k : Fin (K + 2),
        Real.rpow (2 : ℝ) (-(((k.1 : ℤ) - 1 : ℤ) : ℝ)) *
          (∑ j : Fin (J + 1), a r j *
            (∑ m : Fin (M + 1),
              (if (j.1 : ℤ) ≤ v r k m
               then Real.rpow (2 : ℝ) (-((v r k m - (j.1 : ℤ) : ℤ) : ℝ))
               else Real.rpow (2 : ℝ) (-((((j.1 : ℤ) - v r k m : ℤ) : ℝ) / 2))))))))
    ≤ 80 * (M0 : ℝ) * C * N * (Real.log (2 * N)) ^ 2) := by

  intro N R K M J B C a v hn hc ha hu hv
  let L := log (2*N)
  have hp : 0 < N := by linarith
  have hl : 0 < L := log_pos (by linarith)
  let X := fun r : Fin (R+1) => N / (2:ℝ)^r.val
  have hx (r) : 0 < X r := by unfold X; positivity
  have hh (r) : log (2*X r) ≤ L := log_le_log (by have := hx r; positivity)
    (mul_le_mul_of_nonneg_left (div_le_self hp.le (one_le_pow₀ (by norm_num))) (by norm_num))
  let G := fun (r : Fin (R+1)) (k : Fin (K+2)) (j : Fin (J+1)) =>
    ∑ m, if (j.val:ℤ) ≤ v r k m then (2:ℝ)^(-((v r k m-j.val:ℤ):ℝ)) else
      (2:ℝ)^(-((((j.val:ℤ)-v r k m:ℤ):ℝ)/2))
  let A := fun r k => ∑ j, a r j * G r k j
  have hA (r k) : A r k ≤ C*L*((B:ℝ)*5) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ((hu r).trans (mul_le_mul_of_nonneg_left
      (hh r) hc)) (by positivity : 0 ≤ (B:ℝ)*5))
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (repeated M B _ j.val (hv r k)) (ha _ _)
  let W := fun k : Fin (K+2) => (2:ℝ)^(-(((k.val:ℤ)-1:ℤ):ℝ))
  have hw (k) : W k = 2*(1/2:ℝ)^k.val := by
    unfold W
    push_cast
    rw [neg_sub, Real.rpow_sub (by norm_num),Real.rpow_one,Real.rpow_natCast,div_pow,one_pow]
    ring
  let S := fun r => ∑ k, W k * A r k
  have hs (r) : S r ≤ 4*(C*L*((B:ℝ)*5)) := by
    have hsum : (∑ k, W k) ≤ 4 := by
      simp_rw [hw]
      rw [← mul_sum]
      linarith [halfSeries (K+2)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ C*L*((B:ℝ)*5)))
    rw [sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hA r k) (by rw [hw]; positivity)
  have hpos (r) : 0 ≤ S r := by
    refine sum_nonneg fun k _ => mul_nonneg (by rw [hw]; positivity) ?_
    refine sum_nonneg fun j _ => mul_nonneg (ha _ _) ?_
    exact sum_nonneg fun m _ => by split <;> positivity
  change 2*(∑ r, X r * log (2*X r) * S r) ≤ 80*(B:ℝ)*C*N*L^2
  have ht : ∑ r, X r ≤ N*2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (halfSeries (R+1)) hp.le)
    rw [mul_sum]
    exact sum_le_sum fun r _ => by unfold X; rw [div_pow,one_pow]; exact le_of_eq (by ring)
  calc
    _ ≤ 2 * ∑ r, X r * L * (4*(C*L*((B:ℝ)*5))) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hh r) (hx r).le) (hs r) (hpos r)
        (mul_nonneg (hx r).le hl.le)
    _ ≤ 2*(N*2*L*(4*(C*L*((B:ℝ)*5)))) := by
      rw [← sum_mul, ← sum_mul]
      gcongr
    _ = _ := by ring