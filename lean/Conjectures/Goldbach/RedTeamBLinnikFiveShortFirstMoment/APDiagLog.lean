import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SieveMoment

/-! Restrict the logarithmic trick of the #2753 authors (GBLin.ShiftDisp,
BlueLinnikSubpowerTripleVariance.SieveMoment, part ShiftDispLogTrick) to a reduced
residue class. A fixed finite initial segment of the Mangoldt sum costs a bounded
amount in the logarithm. This lets the AP prime number theorem have a cutoff
depending on the modulus, while the final multiplier stays absolute.
The hyperbola reindexing below adapts Mathlib's
ArithmeticFunction.sum_Ioc_mul_eq_sum_sum to coupled weights. -/

namespace Five.AP
open Finset Filter GBLin.ShiftDisp
open scoped ArithmeticFunction
noncomputable section

private def tail (K d : ℕ) : ℝ := if K ≤ d then Λ d else 0

private lemma pnt (M : ℕ) (hM : 1 ≤ M) :
    ∃ K : ℕ, ∀ x : ℕ, ∀ s : ZMod M, IsUnit s → ∀ m : ZMod M,
      (∑ d ∈ Icc 1 x, if m * (d : ZMod M) = s then tail K d else 0) ≤
        2 * x / (M.totient : ℝ) := by
  have : NeZero M := ⟨by omega⟩
  have hp : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hev : ∀ᶠ x : ℕ in atTop, ∀ z : ZMod M, IsUnit z →
      (∑ d ∈ Icc 0 x, ArithmeticFunction.vonMangoldt.residueClass z d) ≤
        2 * x / (M.totient : ℝ) := by
    apply eventually_all.mpr
    intro z
    by_cases hz : IsUnit z
    · have ht := (ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop hz).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      have hlt : (M.totient : ℝ)⁻¹ < 2 / (M.totient : ℝ) := by
        rw [← one_div]
        exact div_lt_div_of_pos_right (by norm_num) hp
      filter_upwards [ht.eventually (gt_mem_nhds hlt), eventually_gt_atTop 0] with x hx hx0 _
      simp only [Function.comp_apply, Nat.floor_natCast] at hx
      exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < x)).mp hx).le.trans_eq (by ring)
    · exact Eventually.of_forall fun _ h => (hz h).elim
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine ⟨K, ?_⟩
  intro x s hs m
  by_cases hKx : K ≤ x
  · by_cases h : ∃ z : ZMod M, m * z = s
    · obtain ⟨z, rfl⟩ := h
      obtain ⟨hm, hz⟩ := IsUnit.mul_iff.mp hs
      refine le_trans ?_ (hK x hKx z hz)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show Icc 1 x ⊆ Icc 0 x from Icc_subset_Icc (by omega) le_rfl)
        (fun d _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg z d))
      refine sum_le_sum fun d _ => ?_
      have hd := ArithmeticFunction.vonMangoldt_nonneg (n := d)
      simp only [hm.mul_right_inj, ArithmeticFunction.vonMangoldt.residueClass,
        Set.indicator_apply, Set.mem_ofPred_eq, tail]
      split_ifs <;> first | exact le_rfl | exact hd
    · rw [sum_eq_zero (fun (d : ℕ) _ => ite_eq_right (show m * (d : ZMod M) ≠ s from
        fun he => h ⟨_, he⟩))]
      positivity
  · rw [sum_eq_zero (fun d hd => by
      have : ¬ K ≤ d := not_le.mpr (lt_of_le_of_lt (mem_Icc.mp hd).2 (not_le.mp hKx))
      simp [tail, this])]
    positivity

private lemma conv (H : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, H (n / d) d) =
      ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), H m d := by
  have eq (k : ℕ) : Icc 1 k = Ioc 0 k := by
    ext
    simp [Nat.succ_le_iff]
  simp_rw [eq, ← Nat.sum_divisorsAntidiagonal' H]
  trans ∑ n ∈ Ioc 0 N, ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 = n, H x.1 x.2
  · refine sum_congr rfl fun n hn => ?_
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (mem_Ioc.mp hn).1.ne' (mem_Ioc.mp hn).2]
  simp_rw [sum_filter]
  rw [sum_comm, sum_product]
  refine sum_congr rfl fun m hm => ?_
  have hm0 := (mem_Ioc.mp hm).1
  trans ∑ d ∈ Ioc 0 N with d ≤ N / m, H m d
  · rw [sum_filter]
    refine sum_congr rfl fun d hd => ?_
    have hd0 := (mem_Ioc.mp hd).1
    simp [mem_Ioc, Nat.le_div_iff_mul_le hm0, mul_comm d m, mul_pos hm0 hd0]
  congr 1
  ext d
  simp only [mem_filter, mem_Ioc]
  have := Nat.div_le_self N m
  omega


private lemma logtail (K n : ℕ) :
    Real.log n ≤ (∑ d ∈ Icc 1 K, Λ d) + ∑ d ∈ n.divisors, tail K d := by
  rw [← ArithmeticFunction.vonMangoldt_sum]
  have hsub : n.divisors.filter (fun d => ¬ K ≤ d) ⊆ Icc 1 K := by
    intro d hd
    obtain ⟨hd, hk⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (not_le.mp hk).le⟩
  have hsmall := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun d => Λ d) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  rw [sum_filter] at hsmall
  refine le_trans (le_of_eq ?_) (add_le_add_left hsmall _)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [tail]
  split_ifs <;> simp

private lemma log_weight {N M K n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (hN : 2 ≤ N)
    (hlarge : Real.log (M.totient : ℝ) + (∑ d ∈ Icc 1 K, Λ d) ≤ Real.log N / 2)
    (h : ℕ → ℝ) (h0 : ∀ p, 0 ≤ h p) (h16 : ∀ p, h p ≤ 16) :
    (∏ p ∈ n.primeFactors, h p) * (Real.log N / 2) ≤
      (N : ℝ) / M.totient * ((∏ p ∈ n.primeFactors, h p) / n) +
      16 * ∑ d ∈ n.divisors, (∏ p ∈ (n / d).primeFactors, h p) * tail K d := by
  have hp : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlg := Real.log_le_sub_one_of_pos
    (show 0 < (N : ℝ) / M.totient / n by positivity)
  rw [Real.log_div (by positivity) hn'.ne', Real.log_div hN'.ne' hp.ne'] at hlg
  have hle : Real.log N / 2 ≤ (N : ℝ) / M.totient / n + ∑ d ∈ n.divisors, tail K d := by
    linarith [logtail K n]
  refine le_trans (mul_le_mul_of_nonneg_left hle (shiftDispLogTrick_F_nonneg h h0 n)) ?_
  rw [mul_add, mul_sum, mul_sum]
  refine add_le_add (le_of_eq (by ring)) (sum_le_sum fun d hd => ?_)
  by_cases hx : tail K d = 0
  · simp [hx]
  have hd' : 0 < tail K d := lt_of_le_of_ne
    (by unfold tail; split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl) (Ne.symm hx)
  have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp
    (show Λ d ≠ 0 from fun hΛ => hx (by simp [tail, hΛ]))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (shiftDispLogTrick_F_le h h0 h16 (by omega) (Nat.dvd_of_mem_divisors hd) hpp) hd'.le


private lemma sum_tail {N M K : ℕ} (s : ℕ)
    (hk : ∀ x : ℕ, ∀ m : ZMod M,
      (∑ d ∈ Icc 1 x, if m * (d : ZMod M) = (s : ZMod M) then tail K d else 0) ≤
        2 * x / (M.totient : ℝ)) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Icc 1 N with ((n : ℕ) : ZMod M) = s, ∑ d ∈ n.divisors, f (n / d) * tail K d) ≤
      2 * ((N : ℝ) / M.totient) * ∑ m ∈ Icc 1 N, f m / m := by
  let H (m d : ℕ) : ℝ := f m * (if (m : ZMod M) * d = s then tail K d else 0)
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, H (n / d) d := by
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      rw [show (0 : ℝ) = ∑ _d ∈ n.divisors, (0 : ℝ) by simp, ← sum_ite_irrel]
      refine sum_congr rfl fun d hd => ?_
      simp only [H, ← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), mul_ite,
        mul_zero]
    _ = ∑ m ∈ Icc 1 N, f m * ∑ d ∈ Icc 1 (N / m),
        (if (m : ZMod M) * d = s then tail K d else 0) := by
      rw [conv]
      simp only [H, mul_sum]
    _ ≤ 2 * ((N : ℝ) / M.totient) * ∑ m ∈ Icc 1 N, f m / m := by
      rw [mul_sum]
      refine sum_le_sum fun m _ => ?_
      calc
        _ ≤ f m * (2 * ((N / m : ℕ) : ℝ) / (M.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left (hk _ m) (hf m)
        _ ≤ f m * (2 * ((N : ℝ) / m) / (M.totient : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)) (by positivity)) (hf m)
        _ = _ := by ring

/-- Uniform AP analogue of the #2753 logarithmic trick. -/
theorem ap_log (M : ℕ) (hM : 1 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, s.Coprime M →
      ∀ h : ℕ → ℝ, (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 16) →
        (∑ n ∈ Icc 1 N with ((n : ℕ) : ZMod M) = s, ∏ p ∈ n.primeFactors, h p) ≤
          (66 / (M.totient : ℝ)) * N / Real.log N *
            ∑ m ∈ Icc 1 N, (∏ p ∈ m.primeFactors, h p) / m := by
  obtain ⟨K, hK⟩ := pnt M hM
  have hbig := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (2 * (Real.log (M.totient : ℝ) + (∑ d ∈ Icc 1 K, Λ d))))
  filter_upwards [hbig, eventually_ge_atTop 2] with N hlarge hN s hs h h0 h16
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hl : Real.log (M.totient : ℝ) + (∑ d ∈ Icc 1 K, Λ d) ≤ Real.log N / 2 := by
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((mul_comm _ 2).le.trans hlarge)
  let f (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, h p
  have hf : ∀ n, 0 ≤ f n := shiftDispLogTrick_F_nonneg h h0
  let S := (Icc 1 N).filter fun n => ((n : ℕ) : ZMod M) = s
  have hc := sum_tail (N := N) s
    (fun x => hK x _ ((ZMod.isUnit_iff_coprime _ _).mpr hs)) f hf
  have hsub : ∑ n ∈ S, f n / n ≤ ∑ n ∈ Icc 1 N, f n / n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun n _ _ =>
      div_nonneg (hf n) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogN]
  calc
    _ = 2 * ∑ n ∈ S, f n * (Real.log N / 2) := by
      rw [← sum_mul]
      change
        (∑ n ∈ S, f n) * Real.log N = _
      ring
    _ ≤ 2 * ∑ n ∈ S, ((N : ℝ) / M.totient * (f n / n) +
        16 * ∑ d ∈ n.divisors, f (n / d) * tail K d) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun n hn => log_weight hM (mem_Icc.mp (mem_filter.mp hn).1).1 hN hl h h0 h16)
        (by norm_num)
    _ ≤ 2 * ((N : ℝ) / M.totient * (∑ n ∈ Icc 1 N, f n / n) +
        16 * (2 * ((N : ℝ) / M.totient) * ∑ m ∈ Icc 1 N, f m / m)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hsub (by positivity))
          (mul_le_mul_of_nonneg_left hc (by norm_num))) (by norm_num)
    _ = _ := by dsimp only [f]; ring

end
end Five.AP
