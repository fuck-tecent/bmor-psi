import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ParityAux4

/-!
Helpers for `kernel_mix`: holomorphy of the Euler product `Aq` in its first two arguments, the
Euler product identity `zetaQ (s+t) * Aq (1-t) (1-s) s t = Gq (s+t-1)`, and `gq 0 ^ 2 = qfac`.
-/

namespace GouB2

lemma differentiableAt_aqTerm (q : ℕ) {A B : ℂ → ℂ} (c d z : ℂ)
    (hA : DifferentiableAt ℂ A z) (hB : DifferentiableAt ℂ B z)
    (hX : 0 < (A z + d).re) (hY : 0 < (B z + c).re) (n : ℕ) :
    DifferentiableAt ℂ (fun v => aqTerm q (A v) (B v) c d n) z := by
  by_cases h : Nat.Prime n ∧ ¬ n ∣ q
  · have e : (fun v => aqTerm q (A v) (B v) c d n) = fun v =>
        ((1 - (n : ℂ) ^ (-c - d)) * (1 - (n : ℂ) ^ (-(A v) - d) - (n : ℂ) ^ (-(B v) - c) +
          (n : ℂ) ^ (-c - d))) /
          ((1 - (n : ℂ) ^ (-(A v) - d)) * (1 - (n : ℂ) ^ (-(B v) - c))) - 1 := by
      funext v
      simp only [aqTerm, if_pos h]
    rw [e]
    have hp := h.1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have dX : DifferentiableAt ℂ (fun _ : ℂ => (n : ℂ) ^ (-c - d)) z := differentiableAt_const _
    have dA : DifferentiableAt ℂ (fun v => (n : ℂ) ^ (-(A v) - d)) z :=
      ((hA.neg).sub (differentiableAt_const _)).const_cpow (Or.inl hn0)
    have dB : DifferentiableAt ℂ (fun v => (n : ℂ) ^ (-(B v) - c)) z :=
      ((hB.neg).sub (differentiableAt_const _)).const_cpow (Or.inl hn0)
    have nA : 1 - (n : ℂ) ^ (-(A z) - d) ≠ 0 := by
      have := local_ne_zero n hp (A z + d) hX
      rwa [show -(A z + d) = -(A z) - d by ring] at this
    have nB : 1 - (n : ℂ) ^ (-(B z) - c) ≠ 0 := by
      have := local_ne_zero n hp (B z + c) hY
      rwa [show -(B z + c) = -(B z) - c by ring] at this
    have d1 : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) z := differentiableAt_const _
    exact (((d1.sub dX).mul (((d1.sub dA).sub dB).add dX)).div
      ((d1.sub dA).mul (d1.sub dB)) (mul_ne_zero nA nB)).sub d1
  · have e : (fun v => aqTerm q (A v) (B v) c d n) = fun _ => (0 : ℂ) := by
      funext v
      simp only [aqTerm, if_neg h]
    rw [e]
    exact differentiableAt_const _

/-- `Aq` is holomorphic in its first two arguments along differentiable curves. -/
lemma differentiableAt_Aq (q : ℕ) {A B : ℂ → ℂ} (c d : ℂ) (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) (hC : 3 / 4 ≤ (c + d).re) (z : ℂ)
    (hX : 3 / 4 < (A z + d).re) (hY : 3 / 4 < (B z + c).re) :
    DifferentiableAt ℂ (fun v => Aq q (A v) (B v) c d) z := by
  have hU : IsOpen ({v | 3 / 4 < (A v + d).re} ∩ {v | 3 / 4 < (B v + c).re} : Set ℂ) :=
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp (hA.continuous.add continuous_const))).inter
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp (hB.continuous.add continuous_const)))
  have hz : z ∈ ({v | 3 / 4 < (A v + d).re} ∩ {v | 3 / 4 < (B v + c).re} : Set ℂ) := ⟨hX, hY⟩
  have hd (p : ℕ) : DifferentiableOn ℂ (fun v => aqTerm q (A v) (B v) c d p)
      ({v | 3 / 4 < (A v + d).re} ∩ {v | 3 / 4 < (B v + c).re} : Set ℂ) := by
    intro v hv
    have h1 : 3 / 4 < (A v + d).re := hv.1
    have h2 : 3 / 4 < (B v + c).re := hv.2
    exact (differentiableAt_aqTerm q c d v (hA v) (hB v) (by linarith) (by linarith)
      p).differentiableWithinAt
  have hprod : HasProdLocallyUniformlyOn (fun p v => 1 + aqTerm q (A v) (B v) c d p)
      (fun v => ∏' p : ℕ, (1 + aqTerm q (A v) (B v) c d p))
      ({v | 3 / 4 < (A v + d).re} ∩ {v | 3 / 4 < (B v + c).re} : Set ℂ) :=
    summable_aq_majorant.hasProdLocallyUniformlyOn_nat_one_add hU
      (.of_forall fun p v hv =>
        norm_aqTerm_le q (A v) (B v) c d hC (le_of_lt hv.1) (le_of_lt hv.2) p)
      (fun p => (hd p).continuousOn)
  have hhol : DifferentiableOn ℂ (fun v => ∏' p : ℕ, (1 + aqTerm q (A v) (B v) c d p))
      ({v | 3 / 4 < (A v + d).re} ∩ {v | 3 / 4 < (B v + c).re} : Set ℂ) :=
    (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hprod).differentiableOn
      (.of_forall fun S => DifferentiableOn.fun_finsetProd
        (fun p _ => (differentiableOn_const (1 : ℂ)).add (hd p))) hU
  have he : (fun v => ∏' p : ℕ, (1 + aqTerm q (A v) (B v) c d p)) =
      fun v => Aq q (A v) (B v) c d := by
    funext v
    exact (Aq_eq_tprod q (A v) (B v) c d).symm
  rw [← he]
  exact (hhol z hz).differentiableAt (hU.mem_nhds hz)

/-- `(1 - n^(-w))⁻¹ - 1`. -/
noncomputable def eTerm (w : ℂ) (n : ℕ) : ℂ := (1 - (n : ℂ) ^ (-w))⁻¹ - 1

lemma norm_eTerm_le (w : ℂ) (hw : 1 < w.re) (n : ℕ) (hn : n.Prime) :
    ‖eTerm w n‖ ≤ 2 * (n : ℝ) ^ (-w.re) := by
  have hx : ‖(n : ℂ) ^ (-w)‖ = (n : ℝ) ^ (-w.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hn.pos, Complex.neg_re]
  have hhalf : (n : ℝ) ^ (-w.re) ≤ 1 / 2 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_le
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
    calc (n : ℝ) ^ (-w.re) ≤ (n : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = (n : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hn2
      _ = 1 / 2 := by norm_num
  have hne := local_ne_zero n hn w (by linarith)
  have hlow : 1 / 2 ≤ ‖1 - (n : ℂ) ^ (-w)‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((n : ℂ) ^ (-w))
    rw [norm_one, hx] at this
    linarith
  have e : eTerm w n = (n : ℂ) ^ (-w) * (1 - (n : ℂ) ^ (-w))⁻¹ := by
    have h1 := inv_mul_cancel₀ hne
    unfold eTerm
    linear_combination h1
  rw [e, norm_mul, norm_inv, hx]
  have hinv : ‖1 - (n : ℂ) ^ (-w)‖⁻¹ ≤ 2 := by
    calc ‖1 - (n : ℂ) ^ (-w)‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
      _ = 2 := by norm_num
  calc (n : ℝ) ^ (-w.re) * ‖1 - (n : ℂ) ^ (-w)‖⁻¹ ≤ (n : ℝ) ^ (-w.re) * 2 :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

lemma zeta_eq_tprod_nat (w : ℂ) (hw : 1 < w.re) :
    riemannZeta w = ∏' n : ℕ, (1 + (if n.Prime then eTerm w n else 0)) := by
  rw [← riemannZeta_eulerProduct_tprod hw]
  have h := tprod_subtype {n : ℕ | n.Prime} (fun n => (1 - (n : ℂ) ^ (-w))⁻¹)
  refine h.trans (tprod_congr (fun n => ?_))
  simp only [Set.mulIndicator_apply, Set.mem_setOf_eq, eTerm]
  split_ifs <;> ring

/-- The local coefficient of `zetaQ` to the right of 1. -/
noncomputable def zTerm (q : ℕ) (w : ℂ) (n : ℕ) : ℂ :=
  if Nat.Prime n ∧ ¬ n ∣ q then eTerm w n else 0

lemma summable_two_rpow (w : ℂ) (hw : 1 < w.re) :
    Summable (fun n : ℕ => 2 * (n : ℝ) ^ (-w.re)) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left 2

lemma summable_norm_zTerm (q : ℕ) (w : ℂ) (hw : 1 < w.re) :
    Summable (fun n => ‖zTerm q w n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_two_rpow w hw)
  unfold zTerm
  split_ifs with h
  · exact norm_eTerm_le w hw n h.1
  · rw [norm_zero]
    positivity

lemma zetaQ_eq_tprod (q : ℕ) (hq : q ≠ 0) (w : ℂ) (hw : 1 < w.re) :
    zetaQ q w = ∏' n : ℕ, (1 + zTerm q w n) := by
  have hsumA : Summable (fun n : ℕ => ‖(if n.Prime then eTerm w n else 0 : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_two_rpow w hw)
    split_ifs with h
    · exact norm_eTerm_le w hw n h
    · rw [norm_zero]
      positivity
  have hmA : Multipliable (fun n : ℕ => (1 + (if n.Prime then eTerm w n else 0) : ℂ)) :=
    multipliable_one_add_of_summable hsumA
  have hD1 : ∀ n ∉ q.primeFactors,
      (if n ∈ q.primeFactors then (1 - (n : ℂ) ^ (-w)) else 1) = 1 := fun n hn => if_neg hn
  have hmD : Multipliable
      (fun n : ℕ => if n ∈ q.primeFactors then (1 - (n : ℂ) ^ (-w)) else 1) :=
    multipliable_of_ne_finset_one hD1
  have hD : ∏' n : ℕ, (if n ∈ q.primeFactors then (1 - (n : ℂ) ^ (-w)) else 1) =
      ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w)) := by
    rw [tprod_eq_prod hD1]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  unfold zetaQ
  rw [zeta_eq_tprod_nat w hw, ← hD, ← Multipliable.tprod_mul hmA hmD]
  refine tprod_congr (fun n => ?_)
  unfold zTerm
  by_cases hn : n ∈ q.primeFactors
  · have hp := Nat.prime_of_mem_primeFactors hn
    have hdv := Nat.dvd_of_mem_primeFactors hn
    have hne := local_ne_zero n hp w (by linarith)
    have hnot : ¬ (Nat.Prime n ∧ ¬ n ∣ q) := fun h => h.2 hdv
    simp only [if_pos hn, if_pos hp, if_neg hnot]
    have h1 := inv_mul_cancel₀ hne
    unfold eTerm
    linear_combination h1
  · by_cases hp : n.Prime
    · have hnd : ¬ n ∣ q := fun hd => hn (Nat.mem_primeFactors.mpr ⟨hp, hd, hq⟩)
      simp only [if_neg hn, if_pos hp, if_pos (And.intro hp hnd), mul_one]
    · have hnot : ¬ (Nat.Prime n ∧ ¬ n ∣ q) := fun h => hp h.1
      simp only [if_neg hn, if_neg hp, if_neg hnot, mul_one]

lemma euler_local (q n : ℕ) (s t : ℂ) (hw : 1 < (s + t).re) :
    (1 + zTerm q (s + t) n) * (1 + aqTerm q (1 - t) (1 - s) s t n) =
      1 + gqTerm q (s + t - 1) n := by
  by_cases h : Nat.Prime n ∧ ¬ n ∣ q
  · have hne := local_ne_zero n h.1 (s + t) (by linarith)
    have h1 := inv_mul_cancel₀ hne
    simp only [zTerm, aqTerm, gqTerm, Fp, eTerm, if_pos h]
    have e1 : -s - t = -(s + t) := by ring
    have e2 : -(1 - t) - t = -1 := by ring
    have e3 : -(1 - s) - s = -1 := by ring
    have e4 : -1 - (s + t - 1) = -(s + t) := by ring
    rw [e1, e2, e3, e4, Complex.cpow_neg_one]
    linear_combination ((1 - (n : ℂ)⁻¹ - (n : ℂ)⁻¹ + (n : ℂ) ^ (-(s + t))) /
      ((1 - (n : ℂ)⁻¹) * (1 - (n : ℂ)⁻¹))) * h1
  · simp only [zTerm, aqTerm, gqTerm, if_neg h, add_zero, mul_one]

/-- The Euler product identity behind `kernel_mix`. -/
lemma euler_identity (q : ℕ) (hq : q ≠ 0) (s t : ℂ) (hw : 1 < (s + t).re) :
    zetaQ q (s + t) * Aq q (1 - t) (1 - s) s t = Gq q (s + t - 1) := by
  have hm1 : Multipliable (fun n => 1 + zTerm q (s + t) n) :=
    multipliable_one_add_of_summable (summable_norm_zTerm q (s + t) hw)
  have h1 : (3 / 4 : ℝ) ≤ (1 - t + t).re := by
    rw [show (1 : ℂ) - t + t = 1 by ring, Complex.one_re]
    norm_num
  have h2 : (3 / 4 : ℝ) ≤ (1 - s + s).re := by
    rw [show (1 : ℂ) - s + s = 1 by ring, Complex.one_re]
    norm_num
  have hle := norm_aqTerm_le q (1 - t) (1 - s) s t (by linarith) h1 h2
  have hm2 : Multipliable (fun n => 1 + aqTerm q (1 - t) (1 - s) s t n) :=
    multipliable_one_add_of_summable
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle summable_aq_majorant)
  rw [zetaQ_eq_tprod q hq (s + t) hw, Aq_eq_tprod, Gq_eq_tprod, ← Multipliable.tprod_mul hm1 hm2]
  exact tprod_congr (fun n => euler_local q n s t hw)

lemma gq_zero_sq (q : ℕ) (hq : q ≠ 0) : gq q 0 * gq q 0 = qfac q := by
  have h := congrArg (fun x : ℚ => (x : ℂ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hP : ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹) = (Nat.totient q : ℂ) / (q : ℂ) := by
    rw [eq_div_iff hq0, mul_comm]
    exact h.symm
  unfold gq qfac
  simp only [sub_zero, zOne_one, inv_one, Complex.cpow_neg_one]
  rw [hP, inv_div]
  ring

end GouB2
