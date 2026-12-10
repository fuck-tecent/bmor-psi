import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.SqCount
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.VmPart2
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.NpsB

/-!
Near-point two-sided bounds along the sparse family M - 2 r^d (frozen statement
KcDeviationNearPointBoundsShift).

Route.  For delta at most 21/40 the hypotheses on h are contradictory.  Otherwise every
admissible interval contains the integers of ((1-delta) h, delta h) and lies in [1, h], so it
suffices that for all but few primes r both initial-segment sums R^-(n, X), R^+(n, X) with
n = M - 2 r^d are within theta h of X S(n) for three values of X (CoreK).

CoreK is proved by a circle method on the thin set: P = prime sum of length X (sign s),
W = prime sum over the window [M - 2H, M + 2H], with major-arc models Pmod, Qmod at
Q0 = floor(M^(1/200)) and width tau0 = M^(1/200)/h.  D = P W - Pmod Qmod has
sup norm at most h^2 M^(-1/300) and L1 norm at most C h (log M)^2; the model coefficient is
X S(n) up to h M^(-1/1000).  Dualising against K = sum over bad r of e(-n_r alpha), a
pointwise Young inequality and the 2j-th moment bound for d-th powers give a power saving.
-/

namespace KcNPS
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase primeSum kernel unitMean coefficient)

-- @@ assembly
theorem assembly_phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem assembly_ii_bdd (f : ℝ → ℂ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C)
    (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b := by
  constructor
  · exact (MeasureTheory.integrable_const C).mono' hf.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ hC)
  · exact (MeasureTheory.integrable_const C).mono' hf.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ hC)

theorem assembly_arcSum_bdd (Q : ℕ) (τ : ℝ) (f : ℝ → ℂ) (Bf : ℝ) (hf : ∀ x, ‖f x‖ ≤ Bf) :
    ∃ C : ℝ, ∀ α, ‖arcSum Q τ α f‖ ≤ C := by
  refine ⟨∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    ‖unitMean q a‖ * Bf, fun α => ?_⟩
  unfold arcSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_))
  split_ifs
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
  · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (le_trans (norm_nonneg _) (hf 0))

theorem assembly_kernel_bdd (X : ℕ) (β : ℝ) : ‖kernel X β‖ ≤ (X : ℝ) + 1 := by
  unfold kernel
  calc ‖∑ k ∈ Finset.range (X + 1), phase ((k : ℝ) * β)‖
      ≤ ∑ k ∈ Finset.range (X + 1), ‖phase ((k : ℝ) * β)‖ := norm_sum_le _ _
    _ = (X : ℝ) + 1 := by simp [assembly_phase_norm]

theorem assembly_vW_bdd (A B : ℕ) (β : ℝ) : ‖vW A B β‖ ≤ ((Finset.Icc A B).card : ℝ) := by
  unfold vW
  calc _ ≤ ∑ m ∈ Finset.Icc A B, ‖phase ((m : ℝ) * β)‖ := norm_sum_le _ _
    _ = _ := by simp [assembly_phase_norm]

theorem assembly_PW_cont (s : Bool) (X A B : ℕ) :
    Continuous (fun α => Psum s X α * Wsum A B α) := by
  unfold Psum Wsum primeSum phase
  fun_prop

theorem assembly_K_cont (M d : ℕ) (B : Finset ℕ) : Continuous (Kfun M d B) := by
  unfold Kfun phase
  fun_prop

theorem assembly_phi_cont (c : ℝ) : Continuous (fun α : ℝ => phase (-(c * α))) := by
  unfold phase
  fun_prop

theorem assembly_model_ii (s : Bool) (X M : ℕ) (h : ℝ) :
    IntervalIntegrable (fun α => Pmod s X (Q0 M) (τ0 M h) α *
      Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α) MeasureTheory.volume 0 1 := by
  have he : (fun α => Pmod s X (Q0 M) (τ0 M h) α *
      Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α) =
      fun α => Psum s X α * Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α - Dfun s X M h α := by
    funext α; unfold Dfun; ring
  have hm : Measurable (fun α => Pmod s X (Q0 M) (τ0 M h) α *
      Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α) := by
    rw [he]
    exact (assembly_PW_cont s X _ _).measurable.sub (Dfun_measurable s X M h)
  obtain ⟨C1, hC1⟩ := assembly_arcSum_bdd (Q0 M) (τ0 M h) (kernel X) _ (assembly_kernel_bdd X)
  obtain ⟨C2, hC2⟩ := assembly_arcSum_bdd (Q0 M) (τ0 M h)
    (vW (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊)) _ (assembly_vW_bdd _ _)
  refine assembly_ii_bdd _ hm (C1 * C2) (fun α => ?_) 0 1
  rw [norm_mul]
  exact mul_le_mul (hC1 _) (hC2 _) (norm_nonneg _) ((norm_nonneg _).trans (hC1 0))

theorem assembly_young_pt (n : ℕ) (hn : n ≠ 0) (y l : ℝ) (hy : 0 ≤ y) (hl : 0 < l) :
    y * l ^ (n - 1) ≤ l ^ n + y ^ n := by
  rcases le_or_gt y l with hyl | hyl
  · have : y * l ^ (n - 1) ≤ l * l ^ (n - 1) :=
      mul_le_mul_of_nonneg_right hyl (pow_nonneg hl.le _)
    rw [mul_pow_sub_one hn] at this
    linarith [pow_nonneg hy n]
  · have : y * l ^ (n - 1) ≤ y * y ^ (n - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hyl.le _) hy
    rw [mul_pow_sub_one hn] at this
    linarith [pow_nonneg hl.le n]

theorem assembly_Ypow (d : ℕ) (hd : 1 ≤ d) (h : ℝ) (hh : 0 ≤ h) :
    Yof d h ^ d * 2 ^ (d + 3) = h ∧ 0 ≤ Yof d h := by
  unfold Yof
  have hc : (2 : ℝ) ^ (-(d : ℝ) - 3) * 2 ^ (d + 3) = 1 := by
    have : (-(d : ℝ) - 3) = -((d + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  have hc0 : 0 ≤ (2 : ℝ) ^ (-(d : ℝ) - 3) * h := by positivity
  refine ⟨?_, Real.rpow_nonneg hc0 _⟩
  rw [one_div, Real.rpow_inv_natCast_pow hc0 (by omega)]
  calc (2 : ℝ) ^ (-(d : ℝ) - 3) * h * 2 ^ (d + 3)
      = ((2 : ℝ) ^ (-(d : ℝ) - 3) * 2 ^ (d + 3)) * h := by ring
    _ = h := by rw [hc, one_mul]

/-- Absorption form of the pointwise Young inequality. -/
theorem young_absorb (j : ℕ) (hj : 1 ≤ j) (b a E : ℝ) (hb : 0 ≤ b) (ha : 0 < a) (hE : 0 ≤ E)
    (H : ∀ l : ℝ, 0 < l → b * l ^ (2 * j - 1) ≤ l ^ (2 * j) * a + E) :
    b ^ (2 * j) ≤ 2 * (2 * a) ^ (2 * j - 1) * E := by
  rcases hb.eq_or_lt with hb0 | hbpos
  · rw [← hb0, zero_pow (by omega)]
    have : 0 ≤ (2 * a) ^ (2 * j - 1) := by positivity
    positivity
  · obtain ⟨l, hl_def⟩ : ∃ l : ℝ, l = b / (2 * a) := ⟨_, rfl⟩
    have hl : 0 < l := by rw [hl_def]; positivity
    have H1 := H l hl
    have hbl : b = 2 * a * l := by rw [hl_def]; field_simp
    obtain ⟨p, hp⟩ : ∃ p, p = 2 * j - 1 := ⟨_, rfl⟩
    have hp2 : 2 * j = p + 1 := by omega
    rw [← hp, hp2] at H1
    rw [← hp, hp2]
    have h3 : b * l ^ p = 2 * a * l ^ (p + 1) := by rw [hbl, pow_succ]; ring
    have h2 : a * l ^ (p + 1) ≤ E := by linarith
    calc b ^ (p + 1) = 2 * (2 * a) ^ p * (a * l ^ (p + 1)) := by
          rw [hbl, mul_pow, pow_succ (2 * a)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Duality: deviations from the model coefficient summed over B. -/
theorem sum_dev_eq_integral (s : Bool) (X M d : ℕ) (h : ℝ) (B : Finset ℕ)
    (hB : ∀ r ∈ B, (M - 2 * ⌊h⌋₊) + X ≤ M - 2 * r ^ d ∧ (M - 2 * r ^ d) + X ≤ M + 2 * ⌊h⌋₊) :
    (∫ α in (0:ℝ)..1, Dfun s X M h α * Kfun M d B α) =
      ∑ r ∈ B, (((Rs s (M - 2 * r ^ d) X : ℝ) : ℂ) -
        ∫ α in (0:ℝ)..1, Pmod s X (Q0 M) (τ0 M h) α *
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α *
            phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))) := by
  classical
  have expand : ∀ α, Dfun s X M h α * Kfun M d B α =
      ∑ r ∈ B, (Psum s X α * Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α *
          phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α)) -
        Pmod s X (Q0 M) (τ0 M h) α *
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α *
            phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))) := by
    intro α
    unfold Kfun
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    unfold Dfun
    ring
  have i1 : ∀ r : ℕ, IntervalIntegrable (fun α => Psum s X α *
      Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α * phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α)))
      MeasureTheory.volume 0 1 := fun r =>
    ((assembly_PW_cont s X _ _).mul (assembly_phi_cont _)).intervalIntegrable 0 1
  have i2 : ∀ r : ℕ, IntervalIntegrable (fun α => Pmod s X (Q0 M) (τ0 M h) α *
          Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α *
            phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))) MeasureTheory.volume 0 1 := fun r =>
    (assembly_model_ii s X M h).mul_continuousOn (assembly_phi_cont _).continuousOn
  rw [intervalIntegral.integral_congr (fun α _ => expand α)]
  rw [intervalIntegral.integral_finsetSum (fun r _ => (i1 r).sub (i2 r))]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [intervalIntegral.integral_sub (i1 r) (i2 r), coef_R s X _ _ _ (hB r hr).1 (hB r hr).2]


-- @@ reduce
theorem reduce_vacuous (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 21/40) (M : ℕ) (h : ℝ)
    (hM : (1 : ℝ) ≤ (M : ℝ))
    (h1 : (2 * (M : ℝ)) ^ ((21/40 : ℝ) / δ) ≤ h) (h2 : h ≤ (M : ℝ) / 10) : False := by
  have hexp : (1 : ℝ) ≤ (21/40 : ℝ) / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hbase : (1 : ℝ) ≤ 2 * (M : ℝ) := by linarith
  have hpow : 2 * (M : ℝ) ≤ (2 * (M : ℝ)) ^ ((21/40 : ℝ) / δ) := by
    have := Real.rpow_le_rpow_of_exponent_le hbase hexp
    rwa [Real.rpow_one] at this
  linarith

theorem reduce_sandwich (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (δ h lo hi : ℝ) (lc rc : Bool)
    (h0 : 0 ≤ lo) (h2 : hi ≤ h) (h3 : δ * h ≤ hi - lo) :
    (∑ t ∈ Finset.Icc 1 (⌊δ * h⌋₊ - 1), f t) - (∑ t ∈ Finset.Icc 1 ⌊(1 - δ) * h⌋₊, f t) ≤
        ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ∧
      ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ≤
        ∑ t ∈ Finset.Icc 1 ⌊h⌋₊, f t := by
  have hlo : lo ≤ (1 - δ) * h := by linarith
  have hhi : δ * h ≤ hi := by linarith
  have hnn : 0 ≤ (1 - δ) * h := le_trans h0 hlo
  refine ⟨?_, Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => hf _)⟩
  set TS := (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))) with hTS
  have hsub : Finset.Icc 1 (⌊δ * h⌋₊ - 1) ⊆ Finset.Icc 1 ⌊(1 - δ) * h⌋₊ ∪ TS := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_union]
    by_cases hb : t ≤ ⌊(1 - δ) * h⌋₊
    · left
      exact Finset.mem_Icc.2 ⟨ht.1, hb⟩
    · right
      replace hb := not_le.mp hb
      have hl : (1 - δ) * h < (t : ℝ) := (Nat.floor_lt hnn).1 hb
      have hpos : 0 < ⌊δ * h⌋₊ := by omega
      have hδh : 1 ≤ δ * h := Nat.floor_pos.mp hpos
      have ht1 : t + 1 ≤ ⌊δ * h⌋₊ := by omega
      have ht1' : ((t + 1 : ℕ) : ℝ) ≤ (⌊δ * h⌋₊ : ℝ) := by exact_mod_cast ht1
      have hfl : (⌊δ * h⌋₊ : ℝ) ≤ δ * h := Nat.floor_le (by linarith)
      push_cast at ht1'
      have hr : (t : ℝ) < hi := by linarith
      have hl' : lo < (t : ℝ) := by linarith
      rw [hTS, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨ht.1, Nat.le_floor (by linarith)⟩, ?_, ?_⟩
      · split_ifs <;> linarith
      · split_ifs <;> linarith
  have h1 : ∑ t ∈ Finset.Icc 1 (⌊δ * h⌋₊ - 1), f t ≤
      ∑ t ∈ Finset.Icc 1 ⌊(1 - δ) * h⌋₊ ∪ TS, f t :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)
  have h2 := Finset.sum_union_inter (s₁ := Finset.Icc 1 ⌊(1 - δ) * h⌋₊) (s₂ := TS) (f := f)
  have h3 : 0 ≤ ∑ t ∈ Finset.Icc 1 ⌊(1 - δ) * h⌋₊ ∩ TS, f t :=
    Finset.sum_nonneg (fun _ _ => hf _)
  linarith

theorem reduce_bounds (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (δ h lo hi Sn C2' ϑ : ℝ) (lc rc : Bool)
    (hδ : 21/40 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h) (h4 : 4 ≤ (2 * δ - 1) * h)
    (hC : 0 < C2') (hSn : 2 * C2' ≤ Sn) (hϑ : ϑ = (2 * δ - 1) * C2' / 4)
    (h0 : 0 ≤ lo) (h2 : hi ≤ h) (h3 : δ * h ≤ hi - lo)
    (e1 : |∑ t ∈ Finset.Icc 1 (⌊δ * h⌋₊ - 1), f t - ((⌊δ * h⌋₊ - 1 : ℕ) : ℝ) * Sn| ≤ ϑ * h)
    (e2 : |∑ t ∈ Finset.Icc 1 ⌊(1 - δ) * h⌋₊, f t - (⌊(1 - δ) * h⌋₊ : ℝ) * Sn| ≤ ϑ * h)
    (e3 : |∑ t ∈ Finset.Icc 1 ⌊h⌋₊, f t - (⌊h⌋₊ : ℝ) * Sn| ≤ ϑ * h) :
    (2 * δ - 1) / 4 * (hi - lo) * Sn ≤ ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ∧
    ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ≤
      30 * (hi - lo) * Sn := by
  obtain ⟨s1, s2⟩ := reduce_sandwich f hf δ h lo hi lc rc h0 h2 h3
  rw [abs_le] at e1 e2 e3
  have hSn0 : 0 ≤ Sn := by linarith
  have hX1 : δ * h - 2 ≤ ((⌊δ * h⌋₊ - 1 : ℕ) : ℝ) := by
    have a := Nat.lt_floor_add_one (δ * h)
    have b : ⌊δ * h⌋₊ ≤ (⌊δ * h⌋₊ - 1) + 1 := by omega
    have b' : (⌊δ * h⌋₊ : ℝ) ≤ ((⌊δ * h⌋₊ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast b
    linarith
  have hX2 : (⌊(1 - δ) * h⌋₊ : ℝ) ≤ (1 - δ) * h := Nat.floor_le (by nlinarith)
  have hX3 : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le hh.le
  have k1 : ((2 * δ - 1) * h - 2) * Sn ≤
      (((⌊δ * h⌋₊ - 1 : ℕ) : ℝ) - (⌊(1 - δ) * h⌋₊ : ℝ)) * Sn :=
    mul_le_mul_of_nonneg_right (by linarith) hSn0
  have k2 : (2 * δ - 1) * h / 2 * Sn ≤ ((2 * δ - 1) * h - 2) * Sn :=
    mul_le_mul_of_nonneg_right (by linarith) hSn0
  have k3 : (2 * δ - 1) * h * C2' ≤ (2 * δ - 1) * h * (Sn / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
  have k4 : (hi - lo) * Sn ≤ h * Sn := mul_le_mul_of_nonneg_right (by linarith) hSn0
  have k4' : (2 * δ - 1) / 4 * ((hi - lo) * Sn) ≤ (2 * δ - 1) / 4 * (h * Sn) :=
    mul_le_mul_of_nonneg_left k4 (by linarith)
  have k5 : (⌊h⌋₊ : ℝ) * Sn ≤ h * Sn := mul_le_mul_of_nonneg_right hX3 hSn0
  have k6 : ϑ * h ≤ Sn / 8 * h := by
    apply mul_le_mul_of_nonneg_right _ hh.le
    rw [hϑ]
    nlinarith
  have k7 : δ * h * Sn ≤ (hi - lo) * Sn := mul_le_mul_of_nonneg_right h3 hSn0
  have k8 : (21/40 : ℝ) * (h * Sn) ≤ δ * (h * Sn) :=
    mul_le_mul_of_nonneg_right hδ.le (by positivity)
  subst hϑ
  constructor
  · nlinarith
  · nlinarith

theorem reduce_log_le (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ A : ℝ, ∀ x : ℝ, A ≤ x → 6 * Real.log x ≤ δ * x ^ κ := by
  have h := (isLittleO_log_rpow_atTop hκ).bound (show 0 < δ / 6 by positivity)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 h
  refine ⟨max A 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have := hA x (le_trans (le_max_left _ _) hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at this
  linarith

theorem reduce_final (c Y M κ δ : ℝ) (hc : c ≤ 6 * (Y * M ^ (-κ))) (hY : 1 < Y) (hYM : Y ≤ M)
    (hlog : 6 * Real.log M ≤ δ * M ^ κ) : c ≤ δ * Y / Real.log Y := by
  have hM : 0 < M := by linarith
  have hlY := Real.log_pos hY
  have hlYM := Real.log_le_log (by linarith) hYM
  rw [le_div_iff₀ hlY]
  rw [Real.rpow_neg hM.le] at hc
  have hMk : 0 < M ^ κ := Real.rpow_pos_of_pos hM κ
  have hYp : 0 < Y := by linarith
  calc c * Real.log Y ≤ 6 * (Y * (M ^ κ)⁻¹) * Real.log Y :=
        mul_le_mul_of_nonneg_right hc hlY.le
    _ ≤ 6 * (Y * (M ^ κ)⁻¹) * Real.log M :=
        mul_le_mul_of_nonneg_left hlYM (by positivity)
    _ = Y * (M ^ κ)⁻¹ * (6 * Real.log M) := by ring
    _ ≤ Y * (M ^ κ)⁻¹ * (δ * M ^ κ) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = δ * Y := by field_simp

theorem reduce_Y (d : ℕ) (hd : 2 ≤ d) (h M : ℝ) (hh : (2 : ℝ) ^ (d + 3) < h) (hhM : h ≤ M) :
    1 < Yof d h ∧ Yof d h ≤ M := by
  have e : (2 : ℝ) ^ (-(d : ℝ) - 3) = 1 / (2 : ℝ) ^ (d + 3) := by
    rw [show -(d : ℝ) - 3 = -((d + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, one_div]
  have hp : (0 : ℝ) < 2 ^ (d + 3) := by positivity
  have hp1 : (1 : ℝ) ≤ 2 ^ (d + 3) := one_le_pow₀ (by norm_num)
  have hb : 1 < (2 : ℝ) ^ (-(d : ℝ) - 3) * h := by
    rw [e, one_div, inv_mul_eq_div, one_lt_div hp]; exact hh
  have hb2 : (2 : ℝ) ^ (-(d : ℝ) - 3) * h ≤ h := by
    rw [e, one_div, inv_mul_eq_div, div_le_iff₀ hp]; nlinarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : 1 / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd0]; exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨Real.one_lt_rpow hb (by positivity), ?_⟩
  unfold Yof
  have := Real.rpow_le_rpow_of_exponent_le hb.le hd1
  rw [Real.rpow_one] at this
  linarith

theorem reduce_h_large (M h K0 δ : ℝ) (hM : 1 ≤ M) (_hK0 : 0 ≤ K0) (hMK : K0 ^ 2 ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : (2 * M) ^ ((21/40 : ℝ) / δ) ≤ h) :
    (2 * M) ^ (21/40 : ℝ) ≤ h ∧ K0 ≤ h := by
  have e : (21/40 : ℝ) ≤ (21/40) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have h2M : (1 : ℝ) ≤ 2 * M := by linarith
  have a := Real.rpow_le_rpow_of_exponent_le h2M e
  have b := Real.rpow_le_rpow_of_exponent_le h2M (show (1/2 : ℝ) ≤ 21/40 by norm_num)
  have c : K0 ≤ (2 * M) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by linarith))
  exact ⟨by linarith, by linarith⟩

theorem reduce_card6 (a b c d e f : Finset ℕ) :
    ((a ∪ b ∪ c ∪ (d ∪ e ∪ f)).card : ℝ) ≤
      (a.card : ℝ) + b.card + c.card + d.card + e.card + f.card := by
  have h1 := Finset.card_union_le (a ∪ b ∪ c) (d ∪ e ∪ f)
  have h2 := Finset.card_union_le (a ∪ b) c
  have h3 := Finset.card_union_le a b
  have h4 := Finset.card_union_le (d ∪ e) f
  have h5 := Finset.card_union_le d e
  have : (a ∪ b ∪ c ∪ (d ∪ e ∪ f)).card ≤ a.card + b.card + c.card + d.card + e.card + f.card := by
    omega
  exact_mod_cast this

theorem reduce_w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w
  split_ifs
  · exact Real.log_natCast_nonneg p
  · exact le_rfl

/-- Every admissible interval contains the integers of ((1-delta) h, delta h) and lies in [1, h]. -/
theorem ts_sandwich (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (δ h lo hi : ℝ) (lc rc : Bool)
    (h0 : 0 ≤ lo) (h2 : hi ≤ h) (h3 : δ * h ≤ hi - lo) :
    (∑ t ∈ Finset.Icc 1 (⌊δ * h⌋₊ - 1), f t) - (∑ t ∈ Finset.Icc 1 ⌊(1 - δ) * h⌋₊, f t) ≤
        ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ∧
      ∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))), f t ≤
        ∑ t ∈ Finset.Icc 1 ⌊h⌋₊, f t := by
  exact reduce_sandwich f hf δ h lo hi lc rc h0 h2 h3

end KcNPS

