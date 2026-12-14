import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Weights

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Phase.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
open Q27MaxCore Finset Filter Joint
open scoped Classical
noncomputable section

def PC (P : Params) (q a i j : ℕ) (T : ℕ) (β : ℝ) : ℂ :=
  Q27MaxCore.e ((a:ℝ)/q * ((P.g j:ℝ) - (i:ℝ))) *
    (∑ n ∈ (Ioc (P.lo T) (P.hi T)).filter (fun n : ℕ => (n:ZMod q) = i),
      ((θ (P.pn n):ℂ) * e (-β*(n:ℝ))) *
        (∑ t ∈ (Icc 1 (H T)).filter (fun t : ℕ => (t:ZMod q) = j), (θ (P.pt n t):ℂ)))

private lemma phase_sum_fiber (s : Finset ℕ) {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ) :
    (∑ x ∈ s, f x) =
      ∑ i ∈ range q, ∑ x ∈ s.filter (fun n : ℕ => (n : ZMod q) = i), f x := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (x % q) (mem_range.mpr (Nat.mod_lt _ hq))]
  · rw [ite_eq_left ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _).symm)]
  · intro i hi hne
    apply ite_eq_right
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.mp hi)]
    exact Ne.symm hne

private lemma phase_eq (P : Params) {q a n t i j : ℕ} (hq : 0 < q)
    (hn : (n : ZMod q) = i) (ht : (t : ZMod q) = j) :
    e ((a:ℝ)/q * ((P.g t:ℝ) - (n:ℝ))) =
    e ((a:ℝ)/q * ((P.g j:ℝ) - (i:ℝ))) := by
  have hmod : (((P.g t - n) - (P.g j - i) : ℤ) : ZMod q) = 0 := by
    simp only [Params.g, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, hn, ht, sub_self]
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have heq : (P.g t:ℝ) - (n:ℝ) = ((P.g j:ℝ) - (i:ℝ)) + (q:ℝ) * (r:ℝ) := by
    have hr' := congrArg (fun z : ℤ => (z : ℝ)) hr
    push_cast at hr'
    linarith
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [heq, mul_add, show (a:ℝ) / q * ((q:ℝ) * (r:ℝ)) = (((a:ℤ) * r : ℤ) : ℝ) by
    push_cast
    field_simp]
  exact h4_e_add_int _ _

private def phaseMain (P : Params) (q a : ℕ) (β : ℝ) (n t : ℕ) : ℂ :=
  P.mass n t * e ((a:ℝ)/q * ((P.g t:ℝ) - (n:ℝ)) + -β*(n:ℝ))

lemma partition_phase_main (P : Params) (T q a : ℕ) (β : ℝ) (hq : 0 < q) :
    (∑ n ∈ P.Ns T, ∑ t ∈ Ts T, phaseMain P q a β n t) =
      ∑ i ∈ range q, ∑ j ∈ range q, PC P q a i j T β := by
  rw [phase_sum_fiber (P.Ns T) hq]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ n ∈ (P.Ns T).filter (fun n : ℕ => (n : ZMod q) = i),
        ∑ j ∈ range q, ∑ t ∈ (Ts T).filter (fun t : ℕ => (t : ZMod q) = j),
          phaseMain P q a β n t :=
      sum_congr rfl (fun n _ => phase_sum_fiber (Ts T) hq (phaseMain P q a β n))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp only [PC, mul_sum, Params.Ns, Ts]
      refine sum_congr rfl fun n hn => sum_congr rfl fun t ht => ?_
      rw [phaseMain, h4_e_add, phase_eq P hq (mem_filter.mp hn).2 (mem_filter.mp ht).2,
        Params.mass]
      ring

private lemma phase_budget (P : Params) (T : ℕ) (h : Ready P T) :
    L T ^ 3 * (2 * Real.pi * (Δ T * (T:ℝ))) ≤ 1 / L T ^ 200 := by
  have hT : (0:ℝ) < T := by exact_mod_cast (show 0 < T by have := h.ht; omega)
  have hl := h.logpos
  have hh : 2 * Real.pi * (L T)^223 ≤ (T:ℝ) := by
    calc
      _ ≤ L T * (L T)^223 :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four, h.hL]) (by positivity)
      _ = L T ^ 224 := by rw [← pow_succ']
      _ ≤ L T ^ 2001 := pow_le_pow_right₀ (by linarith [h.hL]) (by decide)
      _ ≤ _ := h.hpow
  unfold Δ
  field_simp
  linarith only [hh]

private lemma phase_point (P : Params) (T q a : ℕ) (β : ℝ)
    (h : Ready P T) (hβ : |β| ≤ Δ T)
    (n : ℕ) (hn : n ∈ P.Ns T) (t : ℕ) (ht : t ∈ Ts T) :
    ‖P.mass n t * e (-(P.freq n t:ℝ) * ((a:ℝ)/q+β)) - phaseMain P q a β n t‖ ≤
      1 / L T ^ 200 := by
  have hg : |(P.g t:ℝ)| ≤ T := by exact_mod_cast (h.shift_le t ht).2
  have hr : -(P.freq n t:ℝ) * ((a:ℝ)/q+β) -
      ((a:ℝ)/q * ((P.g t:ℝ) - (n:ℝ)) + -β*(n:ℝ)) = β * (P.g t:ℝ) := by
    simp only [Params.freq, Int.cast_sub, Int.cast_natCast]
    ring
  rw [phaseMain, ← mul_sub, norm_mul]
  refine le_trans ?_ (phase_budget P T h)
  refine mul_le_mul (h.mass_le n hn t ht) ?_ (norm_nonneg _) (by have := h.logpos; positivity)
  refine (h4_norm_e_sub_e _ _).trans ?_
  rw [hr, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hβ hg (abs_nonneg _) ((abs_nonneg _).trans hβ)) (by positivity)

theorem partition_phase (P : Params) (T q a : ℕ) (β : ℝ)
    (h : Ready P T) (hq : 0 < q) (hβ : |β| ≤ Δ T) :
    ‖(∑ n ∈ P.Ns T, ∑ t ∈ Ts T, P.mass n t * e (-(P.freq n t:ℝ) * ((a:ℝ)/q+β))) -
      (∑ i ∈ range q, ∑ j ∈ range q, PC P q a i j T β)‖ ≤
      (5*(P.W:ℝ)) * H T * (T:ℝ)^2 / L T ^ 200 := by
  rw [← partition_phase_main P T q a β hq, ← sum_sub_distrib]
  have hs : ((P.Ns T).card : ℝ) ≤ 5 * (P.W:ℝ) * (T:ℝ)^2 := by
    have hs' : (P.Ns T).card ≤ 5 * P.W * T^2 := by
      rw [Params.Ns, Nat.card_Ioc, Params.hi]
      exact Nat.sub_le _ _
    exact_mod_cast hs'
  have hh : (Ts T).card = H T := by simp [Ts]
  calc
    _ ≤ ∑ n ∈ P.Ns T, ∑ _t ∈ Ts T, (1:ℝ) / L T ^ 200 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum (phase_point P T q a β h hβ n hn))
    _ = ((P.Ns T).card:ℝ) * ((H T:ℝ) * (1 / L T ^ 200)) := by
      rw [sum_const, sum_const, hh, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ (5 * (P.W:ℝ) * (T:ℝ)^2) * ((H T:ℝ) * (1 / L T ^ 200)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

end
end Q27
