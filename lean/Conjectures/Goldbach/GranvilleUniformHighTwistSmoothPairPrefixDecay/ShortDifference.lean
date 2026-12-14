import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortScale
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortMask
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk6cGlue

/-! A second use of the Mellin estimate at a rotated coefficient sequence
controls the low frequencies. The two analytic inputs are the public
Mr2016.engine_mellin and Mr2016.parseval_shortLong. The finite-sum
continuity and the cutoff argument follow Blk5Parseval and Blk6cGlue in
MatomakiRadziwill2016ShortIntervalsAndMrtChowla (Apache-2.0, revision
e4d2f4d50e949d0054c5dc30eca2ed18ab1e05ce). -/

noncomputable section
namespace GranTwist

open Mr2016 Finset Filter MeasureTheory

private lemma good_rotated {Q : ℝ} (hQ : 0 < Q) {f : ℕ → ℂ} (hf : good f) :
    good (rot Q f) := by
  constructor
  · intro n
    unfold rot
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hw : ((2 * Q : ℝ) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
      rw [Nat.cast_zero, Complex.zero_cpow hw, mul_zero, norm_zero]
      exact zero_le_one
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn]
    simpa using hf.1 n
  · intro m n
    unfold rot
    rw [hf.2, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

private lemma rotate_dpoly (a : ℕ → ℂ) (Z : ℕ) (Q t : ℝ) :
    dpoly (rot Q a) Z t = dpoly a Z (t - 2 * Q) := by
  unfold dpoly
  refine sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1).ne'
  unfold rot
  rw [mul_assoc, ← Complex.cpow_add _ _ hn0]
  push_cast
  ring_nf

private lemma dpoly_continuous (a : ℕ → ℂ) (Z : ℕ) : Continuous (dpoly a Z) := by
  unfold dpoly
  refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1).ne'
  exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)

/-- Fill the central interval by translating it to the positive band [Q,3Q]. -/
private lemma lower_mellin_cut (a : ℕ → ℂ) (Z : ℕ) {S T Q : ℝ}
    (hQ : 0 ≤ Q) (hS : 0 ≤ S) (hT : S ≤ T) :
    mellinSq a Z S T ≤
      mellinSq a Z Q (T + Q) + mellinSq (rot Q a) Z Q (3 * Q) := by
  let F := fun t : ℝ => ‖dpoly a Z t‖ ^ 2
  have hi (b c : ℝ) : IntervalIntegrable F volume b c :=
    ((dpoly_continuous a Z).norm.pow 2).intervalIntegrable b c
  have h0 (t : ℝ) : 0 ≤ F t := sq_nonneg _
  have hc : (∫ t in Q..3 * Q, ‖dpoly (rot Q a) Z t‖ ^ 2) = ∫ t in -Q..Q, F t := by
    simp_rw [rotate_dpoly]
    change (∫ t in Q..3 * Q, F (t - 2 * Q)) = _
    rw [intervalIntegral.integral_comp_sub_right, show Q - 2 * Q = -Q by ring,
      show 3 * Q - 2 * Q = Q by ring]
  have hc' : (∫ t in -Q..Q, F t) ≤ mellinSq (rot Q a) Z Q (3 * Q) := by
    rw [mellinSq, hc]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg_of_forall (by linarith) (fun t => sq_nonneg _))
  have hs := intervalIntegral.integral_nonneg_of_forall (μ := volume)
    (show -S ≤ S by linarith) h0
  have hu : (∫ t in -T..T, F t) ≤ ∫ t in -(T + Q)..(T + Q), F t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall h0) (hi _ _)
  change (∫ t in S..T, F t) + (∫ t in -T..-S, F t) ≤
    (∫ t in Q..(T + Q), F t) + (∫ t in -(T + Q)..-Q, F t) + _
  linarith only [hc', hs, hu,
    intervalIntegral.integral_add_adjacent_intervals (hi (-T) (-S)) (hi _ S),
    intervalIntegral.integral_add_adjacent_intervals (hi (-T) S) (hi _ T),
    intervalIntegral.integral_add_adjacent_intervals (hi (-(T + Q)) (-Q)) (hi _ Q),
    intervalIntegral.integral_add_adjacent_intervals (hi (-(T + Q)) Q) (hi _ (T + Q))]

/-- The interval in the Dirichlet polynomial already contains both windows. -/
private lemma window_parseval :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z h k : ℕ) (S B : ℝ) (a : ℕ → ℂ),
      1 ≤ h → h ≤ k → k ≤ Z → 1 ≤ S → (k : ℝ) * S ^ 3 ≤ Z → 0 ≤ B →
      (∀ n, ‖a n‖ ≤ 1) →
      (∀ T : ℝ, S ≤ T → mellinSq a Z S T ≤ B * (T * h / Z + 1)) →
      (1 / (Z : ℝ)) * ∑ x ∈ Icc Z (2 * Z), ‖shortLong a x h k‖ ^ 2 ≤
        C * (B + 1 / S) := by
  obtain ⟨C, hC, hp⟩ := parseval_shortLong
  refine ⟨C, hC, ?_⟩
  intro Z h k S B a hh hhk hk hS hsk hB ha hm
  let b := fun n => if n ∈ Ioc Z (3 * Z) then a n else 0
  have hb (n : ℕ) : ‖b n‖ ≤ 1 := by
    dsimp only [b]
    split
    · exact ha n
    · simp
  have hs (n : ℕ) (hn : n ≤ Z ∨ 3 * Z < n) : b n = 0 := by
    have : n ∉ Ioc Z (3 * Z) := by rw [mem_Ioc]; omega
    exact ite_eq_right this
  have hd : dpoly b Z = dpoly a Z := by
    funext t
    exact sum_congr rfl fun n hn => by simp only [b, ite_eq_left hn]
  have hp' := hp Z h k S B b hh hhk hk hS hsk hB hb hs (by
    intro T hT
    simpa only [mellinSq, hd] using hm T hT)
  refine le_trans (le_of_eq ?_) hp'
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have hw (l : ℕ) (hl : l ≤ k) : winSum b x l = winSum a x l := by
    refine sum_congr rfl fun n hn => ?_
    have : n ∈ Ioc Z (3 * Z) := by
      rw [mem_Icc] at hx
      rw [mem_Ioc] at hn ⊢
      omega
    exact ite_eq_left this
  rw [shortLong, shortLong, hw h hhk, hw k le_rfl]

private lemma savings {X : ℝ} (hX : 1 ≤ Real.log X) :
    (smallP X) ^ (-(1 / 50 : ℝ)) ≤ 1 / smallT X := by
  have hl : 0 < Real.log X := zero_lt_one.trans_le hX
  have he : (smallP X) ^ (1 / 50 : ℝ) = Real.log X ^ 120 := by
    rw [smallP, ← Real.rpow_mul hl.le]
    norm_num
  have hp : 0 ≤ smallP X := by unfold smallP; positivity
  rw [Real.rpow_neg hp, he, inv_eq_one_div, smallT]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hX (by norm_num))

private lemma factor_bound {T Q Z h : ℝ} (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hZ : 0 < Z)
    (hv : 3 * Q ^ 2 ≤ Z) (hh : Q ≤ h) :
    ((T + Q) * Q / Z + 1) + (3 * Q * Q / Z + 1) ≤ 4 * (T * h / Z + 1) := by
  have hc : 3 * Q ^ 2 / Z ≤ 1 := (div_le_one hZ).mpr hv
  have hq : T * Q / Z ≤ T * h / Z := by gcongr
  have hp : 0 ≤ T * Q / Z := by positivity
  simp only [div_eq_mul_inv] at hc hq hp ⊢
  linarith only [hc, hq, hp]

private lemma both_regions {a : ℕ → ℂ} {Z ℓ : ℕ} {Q S C B : ℝ}
    (hZ : 0 < (Z : ℝ)) (hQ : 0 ≤ Q) (hS : 0 < S) (hC : 0 < C)
    (hv : 3 * Q ^ 2 ≤ Z) (hh : Q ≤ ℓ) (hB : B ≤ 1 / S)
    (hm : ∀ U : ℝ, Q ≤ U → mellinSq a Z Q U ≤ C * (U * Q / Z + 1) * B)
    (hr : ∀ U : ℝ, Q ≤ U →
      mellinSq (rot Q a) Z Q U ≤ C * (U * Q / Z + 1) * B) (T : ℝ) (hT : S ≤ T) :
    mellinSq a Z S T ≤ 4 * C / S * (T * ℓ / Z + 1) := by
  have ht : 0 < T := hS.trans_le hT
  refine (lower_mellin_cut a Z hQ hS.le hT).trans ?_
  refine (add_le_add (hm (T + Q) (by linarith)) (hr (3 * Q) (by linarith))).trans ?_
  rw [← add_mul, ← mul_add]
  calc
    _ ≤ C * (((T + Q) * Q / Z + 1) + (3 * Q * Q / Z + 1)) * (1 / S) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ ≤ C * (4 * (T * ℓ / Z + 1)) * (1 / S) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (factor_bound ht.le hQ hZ hv hh) hC.le) (by positivity)
    _ = _ := by ring

private lemma bounded_mask {f : ℕ → ℂ} (X H : ℝ) (hf : good f) (n : ℕ) :
    ‖masked X H f n‖ ≤ 1 := by
  unfold masked mrInd
  split
  · simpa using hf.1 n
  · simp

/-- A short interval versus a much longer one, uniformly over the Archimedean
twist and over the smooth cutoff. The second prime estimate fills in the
frequencies between the small logarithmic cutoff and the top prime scale. -/
theorem short_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, shortRange X H →
      ∀ f : ℕ → ℂ, good f →
        G3Hyp f (smallP X) (smallQ H) X →
        G3Hyp (rot (smallQ H) f) (smallP X) (smallQ H) X →
        ∀ Z ℓ : ℕ, X ^ (1/2:ℝ) ≤ Z → (Z:ℝ) ≤ 3*X →
          smallQ H ≤ ℓ → (ℓ:ℝ) ≤ 2*H →
          (∑ x ∈ Icc Z (2*Z), ‖shortLong (masked X H f) x ℓ
            ⌊(Z:ℝ) / smallT X ^ 3⌋₊‖ ^ 2) ≤ C * Z / smallT X := by
  obtain ⟨Cp, hCp, hp⟩ := window_parseval
  obtain ⟨P₀, X₀, Ce, hP₀, hCe, he⟩ := engine_mellin
  refine ⟨Cp * (4 * Ce + 1), by positivity, ?_⟩
  filter_upwards [scale, eventually_ge_atTop X₀, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop P₀)] with X hsc hX hl
  intro H hH f hf hg hr Z ℓ hZ hZu hℓ hu
  have hs := hsc H hH
  have hS1 : 1 ≤ smallT X := one_le_pow₀ hs.lx
  have hwin := hs.HZ
  have hdec := savings hs.lx
  generalize smallT X = S at hS1 hwin hdec ⊢
  have hS : 0 < S := zero_lt_one.trans_le hS1
  have hP : P₀ ≤ smallP X := by
    rw [smallP_eq]
    exact le_trans hl (le_self_pow₀ hs.lx (by norm_num : (6000 : ℕ) ≠ 0))
  have hQ1 : 1 ≤ smallQ H := (show (1:ℝ) ≤ P₀ by linarith).trans (hP.trans hs.PQ)
  have hQ : 0 < smallQ H := zero_lt_one.trans_le hQ1
  have hℓ1 : 1 ≤ ℓ := by exact_mod_cast hQ1.trans hℓ
  have hℓk : ℓ ≤ ⌊(Z : ℝ) / S ^ 3⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans (hwin.trans hZ)
  have hk : (⌊(Z : ℝ) / S ^ 3⌋₊ : ℝ) * S ^ 3 ≤ (Z : ℝ) := by
    rw [← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hkZ : ⌊(Z : ℝ) / S ^ 3⌋₊ ≤ Z := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hS1)).trans hk
  have hZ0 : 0 < (Z : ℝ) := Nat.cast_pos.mpr (hℓ1.trans (hℓk.trans hkZ))
  have h20 : Real.log X ^ 20 ≤ smallP X := by
    rw [smallP_eq]
    exact pow_le_pow_right₀ hs.lx (by decide : 20 ≤ 6000)
  have he' (b : ℕ → ℂ) (hb : good b) (hb' : G3Hyp b (smallP X) (smallQ H) X) :
      ∀ U : ℝ, smallQ H ≤ U → mellinSq (masked X H b) Z (smallQ H) U ≤
        Ce * (U * smallQ H / Z + 1) * smallP X ^ (-(1/50:ℝ)) := by
    have hbnd := he X (smallP X) (smallQ H) hX hP hs.PQ hs.logP
      (Or.inl ⟨h20, hs.QX⟩) b hb.1 (fun m n _ => hb.2 m n) hb' Z hZ hZu
    rw [hs.tZero] at hbnd
    exact hbnd
  have hrot : masked X H (rot (smallQ H) f) = rot (smallQ H) (masked X H f) := by
    funext n
    unfold masked rot
    rw [mul_assoc]
  have hhigh := he' _ (good_rotated hQ hf) hr
  rw [hrot] at hhigh
  have hm := both_regions hZ0 hQ.le hS hCe (hs.QZ.trans hZ) hℓ hdec
    (he' f hf hg) hhigh
  have hab := hp Z ℓ _ S (4 * Ce / S) (masked X H f)
    hℓ1 hℓk hkZ hS1 hk (by positivity) (bounded_mask X H hf) hm
  rw [one_div, inv_mul_le_iff₀ hZ0] at hab
  exact hab.trans_eq (by ring)

end GranTwist
