import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop118

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! ## The number of multipliers dividing a given `w` -/

lemma card_filter_dvd_le (ζ : ℝ) (N : ℕ) (Aset : Finset ℕ) (hA : AdmA ζ N Aset)
    (w : ℕ) (hw : w ≠ 0) (hwN : w ≤ N) (hL : 256 ≤ Real.log (N:ℝ)) :
    ((Aset.filter (fun a => a ∣ w)).card : ℝ) ≤ (N:ℝ) ^ ((1:ℝ) / 8) := by
  set S : Finset ℕ := w.primeFactors.filter (fun p : ℕ => Real.log (N:ℝ) < (p:ℝ)) with hS
  have hcard : (Aset.filter (fun a => a ∣ w)).card ≤ S.powerset.card := by
    apply Finset.card_le_card_of_injOn (fun a => a.primeFactors)
    · intro a ha
      obtain ⟨haA, haw⟩ := Finset.mem_filter.mp ha
      simp only [Finset.mem_coe, Finset.mem_powerset]
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hpa := Nat.dvd_of_mem_primeFactors hp
      refine Finset.mem_filter.mpr ⟨?_, ((hA.1 a haA).2.2.2 p hp).1⟩
      exact Nat.mem_primeFactors.mpr ⟨hpP, hpa.trans haw, hw⟩
    · intro a ha b hb hab
      have ha' := (hA.1 a (Finset.mem_filter.mp ha).1).2.1
      have hb' := (hA.1 b (Finset.mem_filter.mp hb).1).2.1
      simp only at hab
      rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb',
        hab]
  rw [Finset.card_powerset] at hcard
  have hN0 : (0:ℝ) < N := by
    by_contra h
    push_neg at h
    have : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [this, Real.log_zero] at hL
    linarith
  -- 256^|S| ≤ N
  have hprod : (256:ℝ) ^ S.card ≤ (N:ℝ) := by
    have h1 : (256:ℝ) ^ S.card ≤ ∏ p ∈ S, (p:ℝ) := by
      calc (256:ℝ) ^ S.card = ∏ _p ∈ S, (256:ℝ) := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ S, (p:ℝ) := Finset.prod_le_prod₀ (fun _ _ => by norm_num)
            (fun p hp => hL.trans (Finset.mem_filter.mp hp).2.le)
    have h2 : (∏ p ∈ S, p) ∣ w :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd w)
    have h3 : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (w:ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hw) h2
    have h4 : (w:ℝ) ≤ (N:ℝ) := by exact_mod_cast hwN
    push_cast at h3
    linarith
  have hx : ((2:ℝ) ^ S.card) ^ (8:ℕ) ≤ (N:ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact hprod
  have hc : ((Aset.filter (fun a => a ∣ w)).card : ℝ) ≤ (2:ℝ) ^ S.card := by
    exact_mod_cast hcard
  refine hc.trans ?_
  have h8 : (((2:ℝ) ^ S.card) ^ (8:ℕ)) ^ ((8:ℕ)⁻¹ : ℝ) = (2:ℝ) ^ S.card :=
    Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  rw [← h8]
  have he : ((1:ℝ) / 8) = ((8:ℕ)⁻¹ : ℝ) := by norm_num
  rw [he]
  exact Real.rpow_le_rpow (by positivity) hx (by positivity)

/-! ## Pointwise bounds -/

lemma abs_cLam_le (lam : ℝ) (N : ℕ) (cs : ℕ → ℝ) (hcs : ∀ d, |cs d| ≤ 1) (n : ℕ) :
    |cLam lam N cs n| ≤ 1 := by
  unfold cLam
  split_ifs
  · exact hcs _
  · simp

lemma norm_Fv_le (ζ lam η : ℝ) (N : ℕ) (Aset : Finset ℕ) (hA : AdmA ζ N Aset)
    (cs : ℕ → ℝ) (hcs : ∀ d, |cs d| ≤ 1) (hη : 0 < η) (hL : 256 ≤ Real.log (N:ℝ)) (v : ℕ) :
    ‖Fv lam η N Aset cs v‖ ≤ (N:ℝ) ^ ((1:ℝ) / 8) := by
  unfold Fv
  split_ifs with hI
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have hN0 : (0:ℝ) < N := by
      by_contra h
      push_neg at h
      have : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
      rw [this, Real.log_zero] at hL
      linarith
    have hvN : v < N := by
      have : (v:ℝ) < N := by nlinarith [hI.2]
      exact_mod_cast this
    have h1 : |∑ a ∈ Aset.filter (fun a => a ∣ N - v), cLam lam N cs ((N - v) / a)| ≤
        ((Aset.filter (fun a => a ∣ N - v)).card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a ∈ Aset.filter (fun a => a ∣ N - v), |cLam lam N cs ((N - v) / a)|
          ≤ ∑ a ∈ Aset.filter (fun a => a ∣ N - v), (1:ℝ) :=
            Finset.sum_le_sum (fun a _ => abs_cLam_le lam N cs hcs _)
        _ = _ := by simp
    exact h1.trans (card_filter_dvd_le ζ N Aset hA (N - v) (by omega) (Nat.sub_le N v) hL)
  · simp; positivity

lemma norm_Rzf_le (z : ℝ) (n : ℕ) : ‖Rzf z n‖ ≤ 1 := by
  unfold Rzf
  split_ifs <;> simp

/-! ## Thresholds -/

lemma eventually_large (η ζ : ℝ) (hη : 0 < η) (hζ1 : ζ < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      256 ≤ Real.log (N:ℝ) ∧ zcut ζ N < η * (N:ℝ) := by
  have hev : ∀ᶠ x : ℝ in atTop, 256 ≤ x ∧ x ^ (-(1 - ζ)) ≤ 1/2 ∧
      2 * (Real.log (1/η) + 1) ≤ x := by
    filter_upwards [eventually_ge_atTop (256:ℝ),
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ζ)).eventually
        (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)),
      eventually_ge_atTop (2 * (Real.log (1/η) + 1))] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have htend : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (htend.eventually hev)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN₀ N hN
  refine ⟨h1, ?_⟩
  set x := Real.log (N:ℝ) with hx
  have hx0 : 0 < x := by linarith
  have hN0 : (0:ℝ) < N := by
    by_contra h
    push_neg at h
    have : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [hx, this, Real.log_zero] at hx0
    linarith
  have hpow : x ^ ζ ≤ x / 2 := by
    have : x ^ ζ = x * x ^ (-(1 - ζ)) := by
      have h := Real.rpow_add hx0 1 (-(1 - ζ))
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1; ring
    rw [this]
    nlinarith
  unfold zcut
  have hlog : Real.log (η * (N:ℝ)) = Real.log η + x := by
    rw [Real.log_mul hη.ne' hN0.ne']
  have hlη : Real.log (1/η) = - Real.log η := by
    rw [one_div, Real.log_inv]
  calc Real.exp (x ^ ζ) < Real.exp (Real.log (η * (N:ℝ))) := by
        apply Real.exp_lt_exp.mpr
        rw [hlog]
        linarith
    _ = η * (N:ℝ) := Real.exp_log (by positivity)

/-! ## The sub-block -/

theorem blk118Prime_proof : Blk118Prime := by
  intro η hη _ ζ _ hζ1 lam _ _
  obtain ⟨N₀, hN₀⟩ := eventually_large η ζ hη hζ1
  refine ⟨16, by norm_num, N₀, ?_⟩
  intro N hN Aset hA cs hcs _
  obtain ⟨hL, hz⟩ := hN₀ N hN
  have hN0 : (0:ℝ) < N := by
    by_contra h
    push_neg at h
    have : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [this, Real.log_zero] at hL
    linarith
  set z := zcut ζ N
  set t : ℕ → ℂ := fun v => ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rzf z v *
    Fv lam η N Aset cs v with ht
  have hsub : primesI η N ⊆ Icc 1 N := by
    intro p hp
    obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨h2.one_lt.le, (Finset.mem_range.mp h1).le⟩
  have hsplit : (∑ v ∈ Icc 1 N, t v) = (∑ v ∈ primesI η N, t v) +
      ∑ v ∈ (Icc 1 N).filter (fun v => ¬ v ∈ primesI η N), t v := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun v => v ∈ primesI η N)]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  -- the prime part is exactly lhs118
  have hprime : (∑ v ∈ primesI η N, t v) = ((lhs118 lam η N Aset cs : ℝ) : ℂ) := by
    unfold lhs118
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨_, hpP, hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hΛ : ArithmeticFunction.vonMangoldt p = Real.log (p:ℝ) :=
      ArithmeticFunction.vonMangoldt_apply_prime hpP
    have hR : Rzf z p = 1 := by
      unfold Rzf
      rw [if_pos]
      intro q hq
      rw [hpP.primeFactors, Finset.mem_singleton] at hq
      rw [hq]
      linarith
    have hF : Fv lam η N Aset cs p = ((∑ a ∈ Aset.filter (fun a => a ∣ N - p),
        cLam lam N cs ((N - p) / a) : ℝ) : ℂ) := by
      unfold Fv
      rw [if_pos ⟨hp1, hp2⟩]
    rw [ht]
    simp only []
    rw [hΛ, hR, hF, mul_one, Complex.ofReal_mul]
  -- the rest is bounded by (ψ - θ)(N) N^(1/8)
  have hrest : ‖∑ v ∈ (Icc 1 N).filter (fun v => ¬ v ∈ primesI η N), t v‖ ≤
      (N:ℝ) ^ ((1:ℝ) / 8) * (2 * Real.sqrt (N:ℝ) * Real.log (N:ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ v ∈ (Icc 1 N).filter (fun v => ¬ v ∈ primesI η N),
        ‖t v‖ ≤ (N:ℝ) ^ ((1:ℝ) / 8) *
          (if v.Prime then 0 else ArithmeticFunction.vonMangoldt v) := by
      intro v hv
      obtain ⟨hvI, hvn⟩ := Finset.mem_filter.mp hv
      have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
      by_cases hvP : v.Prime
      · rw [if_pos hvP, mul_zero]
        have hF : Fv lam η N Aset cs v = 0 := by
          unfold Fv
          rw [if_neg]
          rintro ⟨h1, h2⟩
          apply hvn
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hvP, h1, h2⟩
          have : (v:ℝ) < N := by nlinarith
          exact_mod_cast this
        rw [ht]
        simp [hF]
      · rw [if_neg hvP]
        rw [ht]
        simp only []
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
        have h1 := norm_Rzf_le z v
        have h2 := norm_Fv_le ζ lam η N Aset hA cs hcs hη hL v
        have h3 : 0 ≤ (N:ℝ) ^ ((1:ℝ) / 8) := by positivity
        calc ArithmeticFunction.vonMangoldt v * ‖Rzf z v‖ * ‖Fv lam η N Aset cs v‖
            ≤ ArithmeticFunction.vonMangoldt v * 1 * (N:ℝ) ^ ((1:ℝ) / 8) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hΛ0) h2 (norm_nonneg _)
              positivity
          _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsub2 : (Icc 1 N).filter (fun v => ¬ v ∈ primesI η N) ⊆ Icc 1 N :=
      Finset.filter_subset _ _
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun v _ _ => by
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    have hIcc : Icc 1 N = Ioc 0 N := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hpsi := Chebyshev.psi_sub_theta_eq_sum_not_prime (N:ℝ)
    have habs := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (N:ℝ))
      (by exact_mod_cast (show 1 ≤ N by
        by_contra h; push_neg at h; interval_cases N; simp at hN0))
    rw [Nat.floor_natCast] at hpsi
    have heq : (∑ v ∈ Icc 1 N, if v.Prime then 0 else ArithmeticFunction.vonMangoldt v) =
        ∑ n ∈ Ioc 0 N with ¬ n.Prime, ArithmeticFunction.vonMangoldt n := by
      rw [hIcc, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> rfl
    rw [heq, ← hpsi]
    exact (le_abs_self _).trans habs
  rw [hsplit, hprime, add_sub_cancel_left]
  refine hrest.trans ?_
  -- N^(1/8) * 2 √N log N ≤ 16 N^(3/4)
  have hlog : Real.log (N:ℝ) ≤ (N:ℝ) ^ ((1:ℝ) / 8) / (1 / 8) :=
    Real.log_le_rpow_div hN0.le (by norm_num)
  have hsq : Real.sqrt (N:ℝ) = (N:ℝ) ^ ((1:ℝ) / 2) := Real.sqrt_eq_rpow _
  have h18 : 0 ≤ (N:ℝ) ^ ((1:ℝ) / 8) := by positivity
  have hcomb : (N:ℝ) ^ ((1:ℝ) / 8) * (N:ℝ) ^ ((1:ℝ) / 2) * (N:ℝ) ^ ((1:ℝ) / 8) =
      (N:ℝ) ^ ((3:ℝ) / 4) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    norm_num
  rw [hsq]
  calc (N:ℝ) ^ ((1:ℝ) / 8) * (2 * (N:ℝ) ^ ((1:ℝ) / 2) * Real.log (N:ℝ))
      ≤ (N:ℝ) ^ ((1:ℝ) / 8) * (2 * (N:ℝ) ^ ((1:ℝ) / 2) * ((N:ℝ) ^ ((1:ℝ) / 8) / (1 / 8))) := by
        apply mul_le_mul_of_nonneg_left _ h18
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 16 * ((N:ℝ) ^ ((1:ℝ) / 8) * (N:ℝ) ^ ((1:ℝ) / 2) * (N:ℝ) ^ ((1:ℝ) / 8)) := by ring
    _ = 16 * (N:ℝ) ^ ((3:ℝ) / 4) := by rw [hcomb]

end

end KcSatheTarget
