import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SelbergUnweighted
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcMellinBase
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SteppedParseval

/- ArcWindows -/
section

/-! Adapted from LinnikK3GrhOutsideL2Mass.CharacterWindows by kronos-00,
commit 09cbd2520500f71cdb405e82a8133da1037483d6. Use the shared GRH
declarations of DeepThreeQuartersExceptionalZeroCriterion. -/

open GoldbachProgression GoldbachSmoothing Finset MeasureTheory
open scoped Interval

namespace LinnikK3Outside.SteppedVariance

noncomputable section

-- The sharp initial-sum estimate is adapted from the shard two probe.

set_option maxHeartbeats 1000000 in
theorem twistedPrefix (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ),
      2 ≤ X → ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  classical
  obtain ⟨D, hD, hEstimate⟩ := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring

def logScale (N : ℕ) : ℝ := 1 + Real.log (2 * (N : ℝ) ^ 2)

lemma logScale_le {N : ℕ} (hN : 0 < N) :
    logScale N ≤ 2 * (1 + Real.log (N : ℝ)) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  unfold logScale
  rw [Real.log_mul two_ne_zero (pow_ne_zero _ hp.ne'), Real.log_pow]
  norm_num
  linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

lemma one_le_logScale {N : ℕ} (hN : 0 < N) : 1 ≤ logScale N := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h' := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (N : ℝ) ^ 2 by nlinarith)
  dsimp [logScale]
  linarith

lemma log_le_logScale {X N : ℕ} (hX : 0 < X) (hXN : X ≤ N) :
    Real.log (X : ℝ) ≤ logScale N := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hX.trans_le hXN
  have h' : (X : ℝ) ≤ N := by exact_mod_cast hXN
  have hh := Real.log_le_log (show (0 : ℝ) < X by exact_mod_cast hX)
    (show (X : ℝ) ≤ 2 * (N : ℝ) ^ 2 by nlinarith)
  dsimp [logScale]
  linarith

lemma count_dyadic_le {N : ℕ} (hN : 0 < N) :
    (Nat.log 2 N : ℝ) + 1 ≤ 2 * logScale N := by
  have hpow := Nat.pow_log_le_self 2 hN.ne'
  have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))
  have hN1 := one_le_logScale hN
  have h := log_le_logScale hN le_rfl
  have h' : Real.log (N : ℝ) + 1 ≤ logScale N := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [logScale]
    linarith [Real.log_le_log (show (0 : ℝ) < N by positivity)
      (show (N : ℝ) ≤ 2 * (N : ℝ) ^ 2 by nlinarith)]
  nlinarith only [hlog, hc, h']

open scoped Classical in
def centered {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then 1 else 0)

def charWindow {d : ℕ} (χ : DirichletCharacter ℂ d) (N h s : ℕ) : ℂ :=
  ∑ n ∈ Ioc (s - h) (min s N), centered χ n

private lemma norm_prefix_bound {D : ℝ} (hD : 0 < D)
    (hprefix : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (x : ℕ), 2 ≤ x →
      ‖twistedVonMangoldt χ x - principalMainTerm χ x‖ ≤
        D * Real.sqrt (x : ℝ) * Real.log (2 * (d : ℝ) * (x : ℝ)) ^ 2)
    {N d x : ℕ} [NeZero d] (hx : x ≤ N) (hd : d ≤ N) (χ : DirichletCharacter ℂ d) :
    ‖∑ n ∈ Ioc 0 x, centered χ n‖ ≤ (D + 1) * Real.sqrt (x : ℝ) * logScale N ^ 2 := by
  classical
  have hN := (NeZero.pos d).trans_le hd
  obtain rfl | rfl | n := x
  · simp
  · have h := one_le_logScale hN
    have hh : (D + 1) * logScale N ^ 2 ≥ 1 := by
      have hs : 1 ≤ logScale N ^ 2 := by nlinarith
      nlinarith only [hD, hs, mul_nonneg hD.le (sq_nonneg (logScale N))]
    have hI : Ioc 0 1 = ({1} : Finset ℕ) := by ext n; simp only [mem_Ioc, mem_singleton]; omega
    rw [hI, sum_singleton]
    by_cases hc : χ = 1
    · simpa [centered, hc] using hh
    · simp [centered, hc]
      positivity
  · let x := n + 2
    change ‖∑ k ∈ Ioc 0 x, centered χ k‖ ≤ (D + 1) * Real.sqrt (x : ℝ) * logScale N ^ 2
    have hx' : 2 ≤ x := by dsimp [x]; omega
    have heq : (∑ k ∈ Ioc 0 x, centered χ k) =
        twistedVonMangoldt χ x - principalMainTerm χ x := by
      simp only [centered, sum_sub_distrib, twistedVonMangoldt, principalMainTerm]
      have hR : range (x + 1) = insert 0 (Ioc 0 x) := by
        ext k
        simp only [mem_range, mem_insert, mem_Ioc]
        omega
      rw [hR, sum_insert (by simp)]
      by_cases hc : χ = 1 <;> simp [hc, nsmul_eq_mul]
    rw [heq]
    have hlog : 0 ≤ Real.log (2 * (d : ℝ) * (x : ℝ)) := by
      apply Real.log_nonneg
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
      have hxR : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
      nlinarith only [mul_le_mul hdR hxR (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ d)]
    have hlog' : Real.log (2 * (d : ℝ) * (x : ℝ)) ≤ logScale N := by
      have hdR : (d : ℝ) ≤ N := by exact_mod_cast hd
      have hxR : (x : ℝ) ≤ N := by exact_mod_cast hx
      have hb : 2 * (d : ℝ) * (x : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
        nlinarith only [mul_le_mul hdR hxR (by positivity : (0 : ℝ) ≤ x) (by positivity : (0 : ℝ) ≤ N)]
      have ht := Real.log_le_log (show (0 : ℝ) < 2 * (d : ℝ) * (x : ℝ) by have := NeZero.pos d; positivity) hb
      dsimp [logScale]
      linarith
    exact (hprefix d χ x hx').trans <| mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      (pow_le_pow_left₀ hlog hlog' 2) (sq_nonneg _) (by positivity)

private lemma charWindow_point {A : ℝ} (hA : 0 ≤ A)
    {N d V h s : ℕ} (χ : DirichletCharacter ℂ d)
    (hp : ∀ x ≤ N, ‖∑ n ∈ Ioc 0 x, centered χ n‖ ≤ A * Real.sqrt (x : ℝ) * logScale N ^ 2)
    (hs : s < N + h) (hV : min s N ≤ V) :
    ‖charWindow χ N h s‖ ^ 2 ≤ 4 * A ^ 2 * (V : ℝ) * logScale N ^ 4 := by
  have hlo : s - h ≤ min s N := le_min (Nat.sub_le _ _) (by omega)
  have heq : charWindow χ N h s =
      (∑ n ∈ Ioc 0 (min s N), centered χ n) - (∑ n ∈ Ioc 0 (s - h), centered χ n) := by
    unfold charWindow
    have hh := sum_Ioc_consecutive (centered χ) (Nat.zero_le (s - h)) hlo
    exact eq_sub_of_add_eq (by rwa [add_comm])
  have hup : ∀ x : ℕ, x ≤ min s N →
      ‖∑ n ∈ Ioc 0 x, centered χ n‖ ≤ A * Real.sqrt (V : ℝ) * logScale N ^ 2 := by
    intro x hx
    exact (hp x (hx.trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast hx.trans hV)) hA) (sq_nonneg _))
  have hb : ‖charWindow χ N h s‖ ≤ 2 * A * Real.sqrt (V : ℝ) * logScale N ^ 2 := by
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith only [hup _ le_rfl, hup _ hlo])
  have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ V)] at hb'
  nlinarith only [hb']

private def selbergWindow {d : ℕ} (χ : DirichletCharacter ℂ d) (X h : ℕ) (z : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + (h : ℝ) then centered χ n else 0

private lemma selbergWindow_int {d : ℕ} (χ : DirichletCharacter ℂ d) (X h : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun z => ‖selbergWindow χ X h z‖ ^ 2) volume a b := by
  have hm : Measurable (selbergWindow χ X h) := by
    unfold selbergWindow
    exact Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const)))
        measurable_const measurable_const
  refine (intervalIntegrable_const (c := (∑ n ∈ Icc 1 (4 * X), ‖centered χ n‖) ^ 2)).mono_fun'
    (hm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => by split_ifs <;> simp)

private lemma selbergWindow_cell {d : ℕ} (χ : DirichletCharacter ℂ d) {N X h s : ℕ}
    (hhs : h ≤ s) (hsN : s ≤ N) (hsX : s ≤ 4 * X)
    {z : ℝ} (hz : z ∈ Set.Ico ((s : ℝ) - h) ((s : ℝ) - h + 1)) :
    selbergWindow χ X h z = charWindow χ N h s := by
  unfold selbergWindow charWindow
  rw [min_eq_left hsN, ← sum_filter]
  congr 1
  ext n
  have hcast : ((s - h : ℕ) : ℝ) = (s : ℝ) - h := Nat.cast_sub hhs
  have hlow : z < (n : ℝ) ↔ s - h < n := by
    constructor
    · intro hn
      have hr : ((s - h : ℕ) : ℝ) < n := by rw [hcast]; linarith [hz.1]
      exact_mod_cast hr
    · intro hn
      have hs : s - h + 1 ≤ n := by omega
      have hr : (s : ℝ) - h + 1 ≤ n := by
        rw [← hcast, ← Nat.cast_add_one]
        exact_mod_cast hs
      linarith [hz.2]
  have hhi : (n : ℝ) ≤ z + h ↔ n ≤ s := by
    constructor
    · intro hn
      have ht : (n : ℝ) < ((s + 1 : ℕ) : ℝ) := by push_cast; linarith [hz.2]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast ht)
    · intro hn
      have ht : (n : ℝ) ≤ s := by exact_mod_cast hn
      linarith [hz.1]
  simp only [mem_filter, mem_Icc, mem_Ioc, hlow, hhi]
  omega

private lemma discrete_block {C : ℝ} (hC : 0 < C) {N X h U d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hXN : X ≤ N) (hXU : X ≤ U)
    (hUN : U ≤ N + 1) (hUX : U ≤ 2 * X) (hh : 0 < h) (hhX : 100 * h ≤ X)
    (hSel : (∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖selbergWindow χ X h z‖ ^ 2) ≤
      C * (h : ℝ) * (X : ℝ) * Real.log (X : ℝ) ^ 2) :
    ∑ s ∈ Ico X U, ‖charWindow χ N h s‖ ^ 2 ≤
      C * (h : ℝ) * (N : ℝ) * logScale N ^ 2 := by
  have hXpos : 0 < X := by omega
  let a (s : ℕ) : ℝ := (s : ℝ) - h
  let f (z : ℝ) : ℝ := ‖selbergWindow χ X h z‖ ^ 2
  have hcell : ∀ s ∈ Ico X U, (∫ z in a s..a (s + 1), f z) = ‖charWindow χ N h s‖ ^ 2 := by
    intro s hs
    have ⟨h1, h2⟩ := mem_Ico.mp hs
    have ha : a s ≤ a (s + 1) := by dsimp [a]; push_cast; linarith
    rw [intervalIntegral.integral_of_le ha, ← integral_Ico_eq_integral_Ioc]
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => ‖charWindow χ N h s‖ ^ 2) (fun z hz => ?_)]
    · rw [setIntegral_const, Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr ha), smul_eq_mul]
      have he : a (s + 1) - a s = 1 := by dsimp [a]; push_cast; ring
      rw [he, one_mul]
    · change ‖selbergWindow χ X h z‖ ^ 2 = _
      apply congrArg (fun w : ℂ => ‖w‖ ^ 2)
      refine selbergWindow_cell χ (by omega) (by omega) (by omega) ?_
      simpa only [a, Nat.cast_add, Nat.cast_one, add_sub_right_comm] using hz
  calc
    _ = ∑ s ∈ Ico X U, ∫ z in a s..a (s + 1), f z := sum_congr rfl fun s hs => (hcell s hs).symm
    _ = ∫ z in a X..a U, f z :=
      intervalIntegral.sum_integral_adjacent_intervals_Ico hXU (fun _ _ => selbergWindow_int χ X h _ _)
    _ ≤ ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), f z := by
      have h1 : (X : ℝ) / 8 ≤ a X := by
        have ht : 100 * (h : ℝ) ≤ X := by exact_mod_cast hhX
        dsimp [a]
        linarith
      have h2 : a U ≤ 2 * (X : ℝ) := by
        have ht : (U : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hUX
        dsimp [a]
        linarith [Nat.cast_nonneg (α := ℝ) h]
      have ha : a X ≤ a U := by dsimp [a]; exact sub_le_sub_right (by exact_mod_cast hXU) _
      rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le
        (by linarith only [Nat.cast_nonneg (α := ℝ) X] : (X : ℝ) / 8 ≤ 2 * (X : ℝ))]
      exact setIntegral_mono_set (selbergWindow_int χ X h _ _).1
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ ht => ⟨h1.trans_lt ht.1, ht.2.trans h2⟩)
    _ ≤ _ := hSel.trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hXN) (by positivity))
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hXpos)) (log_le_logScale hXpos hXN) 2)
      (sq_nonneg _) (by positivity)

private lemma localSelberg (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d h : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      1000 ≤ X → d ≤ X → 0 < h → 100 * h ≤ X →
      (∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖selbergWindow χ X h z‖ ^ 2) ≤
        C * (h : ℝ) * (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := selberg_imprimitive_unweighted_L2 hGRH
  refine ⟨C, hC, ?_⟩
  intro X d H _ χ hX hd hH hHX
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHX' : (H : ℝ) ≤ (X : ℝ) / 100 := by
    have hh' : 100 * (H : ℝ) ≤ X := by exact_mod_cast hHX
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have he := h X d χ (H : ℝ) (H : ℝ) hX hd hH' hHX' (Nat.cast_nonneg _) le_rfl
  by_cases hc : χ = 1
  · simpa only [selbergWindow, centered, ite_eq_left hc] using he
  · simpa only [selbergWindow, centered, ite_eq_right hc] using he

set_option maxHeartbeats 800000 in
/-- A sharp, clipped moving window obeys a uniform per-character mean square. -/
theorem charWindow_mean_square (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d h : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      d ≤ h → h ≤ N →
      ∑ s ∈ range (N + h), ‖charWindow χ N h s‖ ^ 2 ≤
        C * (N : ℝ) * (h : ℝ) * logScale N ^ 5 := by
  classical
  obtain ⟨D, hD, hp⟩ := twistedPrefix hGRH
  obtain ⟨A, hA, hsel⟩ := localSelberg hGRH
  let F := 4 * (D + 1) ^ 2
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨1000001 * F + 2 * A, by positivity, ?_⟩
  intro N d h _ χ hdh hhN
  have hh : 0 < h := (NeZero.pos d).trans_le hdh
  have hN : 0 < N := hh.trans_le hhN
  let L := logScale N
  have hL : 1 ≤ L := one_le_logScale hN
  have hLR : 0 < L := by linarith
  let R := range (N + h)
  let E := R.filter (fun s => s < 1000 * h)
  let T := R.filter (fun s => N < s)
  let K := range (Nat.log 2 N + 1)
  let X (k : ℕ) := (1000 * h) * 2 ^ k
  let J (k : ℕ) := Ico (X k) (min (N + 1) (2 * X k))
  let V (s : ℕ) := ‖charWindow χ N h s‖ ^ 2
  have hpoint (s : ℕ) (hs : s ∈ R) (u : ℕ) (hu : min s N ≤ u) :
      V s ≤ F * (u : ℝ) * L ^ 4 :=
    charWindow_point (by linarith) χ (fun x hx => norm_prefix_bound hD hp hx (hdh.trans hhN) χ)
      (mem_range.mp hs) hu
  have hcover (s : ℕ) (hs : s ∈ R) :
      s ∈ E ∨ s ∈ T ∨ ∃ k ∈ K, s ∈ J k := by
    by_cases hE : s < 1000 * h
    · exact Or.inl (mem_filter.mpr ⟨hs, hE⟩)
    by_cases hT : N < s
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hs, hT⟩))
    let a := 1000 * h
    have ha : 0 < a := by dsimp [a]; positivity
    let k := Nat.log 2 (s / a)
    have hq : 0 < s / a := Nat.div_pos (le_of_not_gt hE) ha
    have hpow := Nat.pow_log_le_self 2 hq.ne'
    have hlox : X k ≤ s := (Nat.mul_le_mul_left a hpow).trans (Nat.mul_div_le _ _)
    have hqhi := Nat.lt_pow_succ_log_self (b := 2) (by decide) (s / a)
    have hhix := (Nat.div_lt_iff_lt_mul ha).mp hqhi
    rw [pow_succ] at hhix
    have hsX : s < 2 * X k := by
      convert hhix using 1
      dsimp only [X, a, k]
      ring
    have hkN : k ≤ Nat.log 2 N := by
      apply Nat.le_log_of_pow_le (by decide)
      exact hpow.trans ((Nat.div_le_self _ _).trans (le_of_not_gt hT))
    exact Or.inr (Or.inr ⟨k, mem_range.mpr (Nat.lt_succ_of_le hkN),
      mem_Ico.mpr ⟨hlox, lt_min (Nat.lt_succ_of_le (le_of_not_gt hT)) hsX⟩⟩)
  have hE : ∑ s ∈ E, V s ≤ (1000000 * F) * (N : ℝ) * (h : ℝ) * L ^ 4 := by
    have hEc : E.card ≤ 1000 * h := by
      have hsub : E ⊆ range (1000 * h) := fun s hs => mem_range.mpr (mem_filter.mp hs).2
      exact (card_le_card hsub).trans_eq (card_range _)
    have hcard : (E.card : ℝ) ≤ 1000 * (h : ℝ) := by exact_mod_cast hEc
    have hhr : (h : ℝ) ≤ N := by exact_mod_cast hhN
    calc
      _ ≤ ∑ _s ∈ E, F * (1000 * (h : ℝ)) * L ^ 4 := by
        refine sum_le_sum fun s hs => ?_
        have hf := mem_filter.mp hs
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          hpoint s hf.1 (1000 * h) ((min_le_left _ _).trans hf.2.le)
      _ ≤ (1000 * (h : ℝ)) * (F * (1000 * (h : ℝ)) * L ^ 4) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ _ := by
        have hmul := mul_le_mul_of_nonneg_right hhr
          (show 0 ≤ (1000000 * F) * (h : ℝ) * L ^ 4 by positivity)
        nlinarith only [hmul]
  have hT : ∑ s ∈ T, V s ≤ F * (N : ℝ) * (h : ℝ) * L ^ 4 := by
    have hTc : T.card ≤ h := by
      have hsub : T ⊆ Ico N (N + h) := by
        intro s hs
        have he := mem_filter.mp hs
        exact mem_Ico.mpr ⟨he.2.le, mem_range.mp he.1⟩
      simpa using card_le_card hsub
    calc
      _ ≤ ∑ _s ∈ T, F * (N : ℝ) * L ^ 4 :=
        sum_le_sum fun s hs => hpoint s (mem_filter.mp hs).1 N (min_le_right _ _)
      _ ≤ (h : ℝ) * (F * (N : ℝ) * L ^ 4) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTc) (by positivity)
      _ = _ := by ring
  have hJ (k : ℕ) : ∑ s ∈ J k, V s ≤ A * (h : ℝ) * (N : ℝ) * L ^ 2 := by
    by_cases hx : X k ≤ N
    · have hk0 : (1000 * h) ≤ X k := by
        dsimp [X]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      have hhX : 100 * h ≤ X k := by omega
      have hx1000 : 1000 ≤ X k := (Nat.le_mul_of_pos_right 1000 hh).trans hk0
      have hdX : d ≤ X k := hdh.trans ((Nat.le_mul_of_pos_left h (by decide : 0 < 1000)).trans hk0)
      have hsel'' := hsel (X k) d h χ hx1000 hdX hh hhX
      have hu : X k ≤ min (N + 1) (2 * X k) :=
        le_min (hx.trans (Nat.le_succ _)) (Nat.le_mul_of_pos_left _ (by decide))
      exact discrete_block hA χ hx hu (min_le_left _ _) (min_le_right _ _) hh hhX hsel''
    · have hem : J k = ∅ := by
        apply Ico_eq_empty_of_le
        exact (min_le_left _ _).trans (by omega)
      rw [hem, sum_empty]
      positivity
  have hsum : ∑ s ∈ R, V s ≤ (∑ s ∈ E, V s) + (∑ s ∈ T, V s) +
      ∑ k ∈ K, ∑ s ∈ J k, V s := by
    have ht : ∀ s ∈ R, V s ≤ (if s ∈ E then V s else 0) + (if s ∈ T then V s else 0) +
        ∑ k ∈ K, if s ∈ J k then V s else 0 := by
      intro s hs
      have he : 0 ≤ if s ∈ E then V s else 0 := by split_ifs <;> positivity
      have hl : 0 ≤ if s ∈ T then V s else 0 := by split_ifs <;> positivity
      have hj : ∀ k ∈ K, 0 ≤ if s ∈ J k then V s else 0 := by intro k _; split_ifs <;> positivity
      rcases hcover s hs with hm | hm | ⟨k, hk, hm⟩
      · rw [ite_eq_left hm]
        linarith only [hl, sum_nonneg hj]
      · rw [ite_eq_left hm]
        linarith only [he, sum_nonneg hj]
      · have hsingle := single_le_sum (f := fun k => if s ∈ J k then V s else 0) hj hk
        rw [ite_eq_left hm] at hsingle
        linarith only [he, hl, hsingle]
    refine (sum_le_sum ht).trans ?_
    simp only [sum_add_distrib]
    rw [sum_comm (s := R) (t := K)]
    simp only [← sum_filter]
    have hf (U : Finset ℕ) : R.filter (fun s => s ∈ U) ⊆ U := fun s hs => (mem_filter.mp hs).2
    exact add_le_add
      (add_le_add (sum_le_sum_of_subset_of_nonneg (hf E) (fun _ _ _ => sq_nonneg _))
        (sum_le_sum_of_subset_of_nonneg (hf T) (fun _ _ _ => sq_nonneg _)))
      (sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg (hf (J k)) (fun _ _ _ => sq_nonneg _))
  have hK : (K.card : ℝ) ≤ 2 * L := by
    simpa only [K, card_range, Nat.cast_add, Nat.cast_one] using count_dyadic_le hN
  have hmain : ∑ k ∈ K, ∑ s ∈ J k, V s ≤ 2 * A * (N : ℝ) * (h : ℝ) * L ^ 5 := by
    have hsq : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by decide)
    calc
      _ ≤ ∑ _k ∈ K, A * (h : ℝ) * (N : ℝ) * L ^ 2 := sum_le_sum fun k _ => hJ k
      _ ≤ (2 * L) * (A * (h : ℝ) * (N : ℝ) * L ^ 2) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ _ := by
        have hh' := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (2 * L) * (A * (h : ℝ) * (N : ℝ)) by positivity)
        nlinarith only [hh']
  have hLp : L ^ 4 ≤ L ^ 5 := pow_le_pow_right₀ hL (by decide)
  have h0 := mul_le_mul_of_nonneg_left hLp
    (show 0 ≤ 1000001 * F * (N : ℝ) * (h : ℝ) by positivity)
  nlinarith only [hsum, hE, hT, hmain, h0]

end

end LinnikK3Outside.SteppedVariance

end

/- ArcProject -/
section

/-! Adapted from LinnikK3GrhOutsideL2Mass.CharacterProjection by kronos-00,
commit 09cbd2520500f71cdb405e82a8133da1037483d6. Use the shared GRH
declarations of DeepThreeQuartersExceptionalZeroCriterion. -/

open Finset MeasureTheory
open scoped BigOperators

namespace LinnikK3Outside.SteppedVariance

noncomputable section

-- Finite character Parseval from SingleNGallagherMajorArcGrh.
private lemma A_normsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj']
  push_cast
  rfl

/-- Parseval on the character group, for functions supported on the units. -/
private lemma A_char_parseval (q : ℕ) [NeZero q] (f : ZMod q → ℂ)
    (hf : ∀ x : ZMod q, ¬ IsUnit x → f x = 0) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, χ x * f x‖ ^ 2 =
      (Nat.totient q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, A_normsq]
  calc ∑ χ : DirichletCharacter ℂ q, (∑ x : ZMod q, χ x * f x) *
        (starRingEnd ℂ) (∑ y : ZMod q, χ y * f y)
      = ∑ χ : DirichletCharacter ℂ q, ∑ x : ZMod q, ∑ y : ZMod q,
          (χ x * f x) * (starRingEnd ℂ) (χ y * f y) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [map_sum, Finset.sum_mul_sum]
    _ = ∑ x : ZMod q, ∑ y : ZMod q, ∑ χ : DirichletCharacter ℂ q,
          (χ x * f x) * (starRingEnd ℂ) (χ y * f y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ x : ZMod q, ∑ y : ZMod q,
          if y = x then (Nat.totient q : ℂ) * (f x * (starRingEnd ℂ) (f x)) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        by_cases hy : IsUnit y
        · have hterm : ∀ χ : DirichletCharacter ℂ q,
              (χ x * f x) * (starRingEnd ℂ) (χ y * f y) =
                (f x * (starRingEnd ℂ) (f y)) * (χ y⁻¹ * χ x) := by
            intro χ
            have hnorm : ‖χ y‖ = 1 := by
              have := χ.unit_norm_eq_one hy.unit
              simpa using this
            have hinv : χ y⁻¹ = (starRingEnd ℂ) (χ y) := by
              have h1 : χ y⁻¹ * χ y = 1 := by
                rw [← map_mul, ZMod.inv_mul_of_unit y hy, map_one]
              have h2 : (starRingEnd ℂ) (χ y) * χ y = 1 := by
                rw [mul_comm, Complex.mul_conj', hnorm]
                simp
              have hne : χ y ≠ 0 := by
                intro h0
                rw [h0] at hnorm
                simp at hnorm
              exact mul_right_cancel₀ hne (h1.trans h2.symm)
            rw [map_mul, hinv]
            ring
          simp only [hterm]
          rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x]
          by_cases hxy : y = x
          · subst hxy
            simp
            ring
          · simp [hxy]
        · have hy0 : f y = 0 := hf y hy
          by_cases hxy : y = x
          · subst hxy
            simp [hy0]
          · simp [hxy, hy0]
    _ = (Nat.totient q : ℂ) * ∑ x : ZMod q, f x * (starRingEnd ℂ) (f x) := by
        simp [Finset.mul_sum]

-- Elementary totient ratio from DeepThreeQuartersFromFareyError.
private lemma prod_ratio_le_card_add_one :
    ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) →
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S IH =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨m, hmS, hmax⟩ : ∃ m, m ∈ S ∧ ∀ p ∈ S, p ≤ m :=
        ⟨S.max' hne, Finset.max'_mem S hne, fun p hp => Finset.le_max' S p hp⟩
      have h2m : 2 ≤ m := hS m hmS
      have hmcast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2m
      have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hcard : S.card ≤ m - 1 := by
        have hsub : S ⊆ Finset.Icc 2 m := fun p hp =>
          Finset.mem_Icc.mpr ⟨hS p hp, hmax p hp⟩
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1
        omega
      have hkey : ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ) ≤ (S.card : ℝ) + 1 := by
        have hr : (S.card : ℝ) ≤ (m : ℝ) - 1 := by
          have h2 : (S.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
          have h3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        have hsplit : ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ)
            = (S.card : ℝ) + (S.card : ℝ) / ((m : ℝ) - 1) := by
          field_simp [hm1.ne']
          ring
        have h4 : (S.card : ℝ) / ((m : ℝ) - 1) ≤ 1 := (div_le_one hm1).mpr hr
        rw [hsplit]
        linarith
      have hIH : ∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1))
          ≤ ((S.erase m).card : ℝ) + 1 :=
        IH (S.erase m) (Finset.erase_ssubset hmS)
          (fun p hp => hS p (Finset.mem_of_mem_erase hp))
      calc ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
          = (∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1))) * ((m : ℝ) / ((m : ℝ) - 1)) :=
            (Finset.prod_erase_mul S (fun p => (p : ℝ) / ((p : ℝ) - 1)) hmS).symm
        _ = ((m : ℝ) / ((m : ℝ) - 1)) * ∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1)) := by
            ring
        _ ≤ ((m : ℝ) / ((m : ℝ) - 1)) * (((S.erase m).card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hIH (div_pos hm0 hm1).le
        _ = ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ) := by
            have h1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨m, hmS⟩
            rw [Finset.card_erase_of_mem hmS, Nat.cast_sub h1]
            ring
        _ ≤ (S.card : ℝ) + 1 := hkey

private lemma one_le_prod_pred :
    ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) → (1 : ℝ) ≤ ∏ p ∈ S, ((p : ℝ) - 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hS
    rw [Finset.prod_insert ha]
    have h2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hS a (Finset.mem_insert_self a s)
    nlinarith [ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))]

theorem totient_ratio_le (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 1 + Real.log q / Real.log 2 := by
  have hqpos : 0 < q := by omega
  have hmem : ∀ p ∈ q.primeFactors, 2 ≤ p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hphi : (Nat.totient q : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
    exact h1.ne'
  have hB1 : (1 : ℝ) ≤ ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) :=
    one_le_prod_pred q.primeFactors hmem
  have hB : (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hB1))
  have hpred : ∀ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 :=
    fun p hp => by rw [Nat.cast_sub (by have := hmem p hp; omega), Nat.cast_one]
  have heq : (∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ))
      = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := Finset.prod_congr rfl hpred
  have hcast : (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ)
      = (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    calc (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ)
        = ((Nat.totient q * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ = ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by
          rw [Nat.totient_mul_prod_primeFactors]
      _ = (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_prod, heq]
  have hmain : (q : ℝ) / (Nat.totient q : ℝ)
      = (∏ p ∈ q.primeFactors, (p : ℝ)) / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := by
    refine (div_eq_div_iff hphi hB).mpr ?_
    calc (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1)
        = (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) := hcast.symm
      _ = (∏ p ∈ q.primeFactors, (p : ℝ)) * (Nat.totient q : ℝ) := by ring
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card = ∏ _ ∈ q.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod (fun p hp => hmem p hp)
      _ ≤ q := Nat.le_of_dvd hqpos (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
    have h1 : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by
      have h1' : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpow
      simpa using h1'
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    exact h2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog
  calc (q : ℝ) / (Nat.totient q : ℝ)
      = (∏ p ∈ q.primeFactors, (p : ℝ)) / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := hmain
    _ = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
        rw [Finset.prod_div_distrib]
    _ ≤ (q.primeFactors.card : ℝ) + 1 := prod_ratio_le_card_add_one q.primeFactors hmem
    _ ≤ 1 + Real.log q / Real.log 2 := by linarith

open scoped Classical in
def model (d n : ℕ) : ℝ := if Nat.Coprime n d then (d : ℝ) / (d.totient : ℝ) else 0

def errorCoeff (d n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - model d n

private lemma sum_over_classes {R : Type*} [Semiring R] (d : ℕ) [NeZero d] (I : Finset ℕ)
    (g : ZMod d → R) (f : ℕ → R) :
    (∑ r : ZMod d, g r * ∑ n ∈ I, if (n : ZMod d) = r then f n else 0) =
      ∑ n ∈ I, g (n : ZMod d) * f n := by
  classical
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_eq_single (n : ZMod d)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private lemma class_count {d lo hi : ℕ} [NeZero d] (r : ZMod d) (hlo : lo ≤ hi) :
    |(d : ℝ) * (((Ioc lo hi).filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) -
        ((hi - lo : ℕ) : ℝ)| ≤ d := by
  classical
  let S := (Ioc lo hi).filter (fun n : ℕ => (n : ZMod d) = r)
  let L := hi - lo
  let q := L / d
  have hd := NeZero.pos d
  have hdiv := Nat.mod_add_div L d
  have hrem := Nat.mod_lt L hd
  have hmul : d * q ≤ L := by dsimp [q]; omega
  have hgap : L < d * q + d := by dsimp [q]; omega
  have htop : S.card ≤ q + 1 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun n => (n - lo - 1) / d)
      (s := S) (t := range (q + 1)) ?_ ?_) (by simp)
    · intro n hn
      have hn' := mem_Ioc.mp (mem_filter.mp hn).1
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      dsimp [L] at hgap
      rw [Nat.add_mul, one_mul, mul_comm q]
      omega
    · intro x hx y hy he
      obtain ⟨hx', hxr⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨hy', hyr⟩ := mem_filter.mp (mem_coe.mp hy)
      have hxl := (mem_Ioc.mp hx').1
      have hyl := (mem_Ioc.mp hy').1
      have hxd := Nat.mod_add_div (x - lo - 1) d
      have hyd := Nat.mod_add_div (y - lo - 1) d
      have hmod : Nat.ModEq d (x - lo - 1) (y - lo - 1) := by
        have heq := hxr.trans hyr.symm
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        rw [Nat.cast_sub (by omega : 1 ≤ x - lo), Nat.cast_sub (by omega : 1 ≤ y - lo),
          Nat.cast_sub hxl.le, Nat.cast_sub hyl.le, heq]
      change Nat.mod (x - lo - 1) d = Nat.mod (y - lo - 1) d at hmod
      change (x - lo - 1) / d = (y - lo - 1) / d at he
      change Nat.mod (x - lo - 1) d + d * ((x - lo - 1) / d) = x - lo - 1 at hxd
      change Nat.mod (y - lo - 1) d + d * ((y - lo - 1) / d) = y - lo - 1 at hyd
      rw [he, hmod, hyd] at hxd
      omega
  have hbot : q ≤ S.card := by
    let b := (r - ((lo + 1 : ℕ) : ZMod d)).val
    have hb : b < d := ZMod.val_lt _
    have hc : (((lo + 1 + b : ℕ) : ZMod d)) = r := by
      rw [Nat.cast_add]
      change (((lo + 1 : ℕ) : ZMod d)) + ((r - ((lo + 1 : ℕ) : ZMod d)).val : ZMod d) = r
      rw [ZMod.natCast_val, ZMod.cast_id]
      abel
    have hh := Finset.card_le_card_of_injOn (fun j => lo + 1 + b + d * j)
      (s := range q) (t := S)
      (fun j hj => by
        have hj' : j + 1 ≤ q := mem_range.mp hj
        have h1 := Nat.mul_le_mul_left d hj'
        rw [Nat.mul_succ] at h1
        apply mem_filter.mpr
        refine ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
        · change lo < lo + 1 + b + d * j
          omega
        · change lo + 1 + b + d * j ≤ hi
          dsimp [L] at hmul
          omega
        · change (((lo + 1 + b + d * j : ℕ) : ZMod d)) = r
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, hc])
      (fun j _ k _ he => by
        change lo + 1 + b + d * j = lo + 1 + b + d * k at he
        exact Nat.eq_of_mul_eq_mul_left hd (by omega))
    simpa using hh
  have hbotR : (q : ℝ) ≤ S.card := by exact_mod_cast hbot
  have htopR : (S.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast htop
  have hmulR : (d : ℝ) * (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmul
  have hgapR : (L : ℝ) ≤ (d : ℝ) * (q : ℝ) + (d : ℝ) := by exact_mod_cast hgap.le
  change |(d : ℝ) * (S.card : ℝ) - (L : ℝ)| ≤ (d : ℝ)
  apply abs_le.mpr
  constructor <;> nlinarith only [hmulR, hgapR,
    mul_le_mul_of_nonneg_left hbotR (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left htopR (Nat.cast_nonneg (α := ℝ) d)]

private lemma sum_character (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) :
    (∑ r : ZMod d, χ r) = if χ = 1 then (d.totient : ℂ) else 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    rw [ite_eq_left rfl, ← ZMod.card_units_eq_totient d]
    exact MulChar.sum_one_eq_card_units
  · rw [ite_eq_right hχ]
    exact MulChar.sum_eq_zero_of_ne_one hχ

set_option maxHeartbeats 800000 in
/-- At one endpoint the unit-residue energy is a character average plus the count discrepancy. -/
theorem window_energy (N d H s : ℕ) [NeZero d] (hN : 100 ≤ N)
    (hh : d * H ≤ N) (hH : 0 < H) (hs : s < N + d * H) :
    ∑ r : ZMod d, (window N d H (errorCoeff d) s r) ^ 2 ≤
      3 / (d.totient : ℝ) * (∑ χ : DirichletCharacter ℂ d, ‖charWindow χ N (d * H) s‖ ^ 2) +
        3 * (d : ℝ) * ((d : ℝ) / (d.totient : ℝ)) ^ 2 + 48 * Real.log (N : ℝ) ^ 4 := by
  classical
  let lo := s - d * H
  let hi := min s N
  let I := Ioc lo hi
  let L : ℕ := hi - lo
  let v := fun n : ℕ => ArithmeticFunction.vonMangoldt n
  let P (r : ZMod d) : ℝ := ∑ n ∈ I, if (n : ZMod d) = r then v n else 0
  let c (r : ZMod d) := (I.filter (fun n : ℕ => (n : ZMod d) = r)).card
  let φ : ℝ := d.totient
  have hd := NeZero.pos d
  have hdN : d ≤ N := (Nat.le_mul_of_pos_right d hH).trans hh
  have hφ : 0 < φ := by dsimp [φ]; exact_mod_cast (Nat.totient_pos.mpr hd)
  let A (r : ZMod d) := if IsUnit r then P r - (L : ℝ) / φ else 0
  let D (r : ZMod d) := if IsUnit r then 0 else P r
  let T (r : ZMod d) := if IsUnit r then ((L : ℝ) - (d : ℝ) * (c r : ℝ)) / φ else 0
  have hlo : lo ≤ hi := le_min (Nat.sub_le _ _) (by dsimp [lo]; omega)
  have hf (r : ZMod d) : window N d H (errorCoeff d) s r = A r + D r + T r := by
    unfold window
    have hI : ((Icc 1 N).filter (fun n => n ≤ s ∧ s < n + d * H ∧ (n : ZMod d) = r)) =
        I.filter (fun n : ℕ => (n : ZMod d) = r) := by
      ext n
      simp only [I, hi, lo, mem_filter, mem_Icc, mem_Ioc, le_min_iff]
      constructor
      · rintro ⟨⟨hn, hnN⟩, hns, hsn, hr⟩
        exact ⟨⟨by omega, hns, hnN⟩, hr⟩
      · rintro ⟨⟨hlo', hns, hnN⟩, hr⟩
        exact ⟨⟨by omega, hnN⟩, hns, by omega, hr⟩
    rw [← sum_filter, hI]
    simp only [errorCoeff, sum_sub_distrib]
    have hm : ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod d) = r), model d n =
        if IsUnit r then (c r : ℝ) * ((d : ℝ) / φ) else 0 := by
      calc
        _ = ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod d) = r), (if IsUnit r then (d : ℝ) / φ else 0) := by
          refine sum_congr rfl fun n hn => ?_
          have he := (mem_filter.mp hn).2
          simp only [model, ← ZMod.isUnit_iff_coprime, he, φ]
        _ = _ := by split_ifs <;> simp [c, nsmul_eq_mul]
    rw [hm]
    have hv : ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod d) = r), v n = P r := sum_filter _ _
    change (∑ n ∈ I.filter (fun n : ℕ => (n : ZMod d) = r), v n) - _ = _
    rw [hv]
    simp only [A,D,T]
    split_ifs <;> ring
  have hA_nu : ∀ r, ¬ IsUnit r → ((A r : ℝ) : ℂ) = 0 := fun r hr => by simp [A,hr]
  have htw (χ : DirichletCharacter ℂ d) :
      (∑ r : ZMod d, χ r * ((A r : ℝ) : ℂ)) = charWindow χ N (d * H) s := by
    have hid (r : ZMod d) : χ r * ((A r : ℝ) : ℂ) =
        χ r * ((P r : ℝ) : ℂ) - χ r * (((L : ℝ) / φ : ℝ) : ℂ) := by
      by_cases h : IsUnit r
      · simp [A, h, mul_sub]
      · simp [A, h, MulChar.map_nonunit χ h]
    simp_rw [hid, sum_sub_distrib, ← sum_mul]
    have hsP (r : ZMod d) : ((P r : ℝ) : ℂ) =
        ∑ n ∈ I, if (n : ZMod d) = r then (v n : ℂ) else 0 := by
      unfold P
      push_cast
      exact sum_congr rfl fun n _ => by split_ifs <;> simp
    simp_rw [hsP]
    rw [sum_over_classes]
    rw [sum_character]
    change _ = ∑ n ∈ I, centered χ n
    rw [show (∑ n ∈ I, centered χ n) =
        (∑ n ∈ I, χ (n : ZMod d) * (v n : ℂ)) - (if χ = 1 then (L : ℂ) else 0) by
      simp only [centered, sum_sub_distrib]
      by_cases hχ : χ = 1 <;> simp [hχ, v, I, L, nsmul_eq_mul]]
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true, Complex.ofReal_div, Complex.ofReal_natCast]
      have hφC : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
      dsimp only [φ]
      push_cast
      congr 1
      field_simp
    · simp [hχ]
  have hsumA : ∑ r : ZMod d, (A r) ^ 2 =
      (∑ χ : DirichletCharacter ℂ d, ‖charWindow χ N (d * H) s‖ ^ 2) / φ := by
    apply (eq_div_iff hφ.ne').mpr
    have h := A_char_parseval d (fun r => ((A r : ℝ) : ℂ)) hA_nu
    simp only [htw, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact (mul_comm _ _).trans h.symm
  have hsumT : ∑ r : ZMod d, (T r) ^ 2 ≤ (d : ℝ) * ((d : ℝ) / φ) ^ 2 := by
    calc
      _ ≤ ∑ _r : ZMod d, ((d : ℝ) / φ) ^ 2 := by
        refine sum_le_sum fun r _ => ?_
        dsimp only [T]
        split_ifs
        · rw [← sq_abs (_ / _), abs_div, abs_of_pos hφ]
          apply pow_le_pow_left₀ (by positivity)
          apply div_le_div_of_nonneg_right _ hφ.le
          rw [abs_sub_comm]
          exact class_count (lo := lo) (hi := hi) r hlo
        · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg ((d : ℝ) / φ)
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  let W := ∑ n ∈ (Icc 1 (4 * N)).filter (fun n => ¬ Nat.Coprime n d), v n
  have hD (r : ZMod d) : 0 ≤ D r := by
    dsimp only [D, P]
    split_ifs
    · rfl
    · exact sum_nonneg fun n _ => by split_ifs <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | exact le_rfl
  have hsumD0 : ∑ r : ZMod d, D r ≤ W := by
    have hD' (r : ZMod d) : D r = ∑ n ∈ I,
        if (n : ZMod d) = r then (if IsUnit (n : ZMod d) then 0 else v n) else 0 := by
      simp only [D,P]
      split_ifs with hr
      · symm
        exact sum_eq_zero fun n _ => by
          by_cases hu : (n : ZMod d) = r
          · simp [hu, hr]
          · simp [hu]
      · refine sum_congr rfl fun n _ => ?_
        by_cases hu : (n : ZMod d) = r <;> simp [hu, hr]
    simp_rw [hD']
    have hid := sum_over_classes d I (fun _ => (1 : ℝ)) (fun n => if IsUnit (n : ZMod d) then 0 else v n)
    simp only [one_mul] at hid
    rw [hid]
    have hid' (n : ℕ) : (if IsUnit (n : ZMod d) then 0 else v n) =
        if ¬ Nat.Coprime n d then v n else 0 := by
      by_cases h : Nat.Coprime n d
      · simp [h, (ZMod.isUnit_iff_coprime n d).mpr h]
      · have hu : ¬IsUnit (n : ZMod d) := fun hu => h ((ZMod.isUnit_iff_coprime n d).mp hu)
        simp [h, hu]
    simp_rw [hid', ← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    obtain ⟨hnI, hnpr⟩ := mem_filter.mp hn
    have ⟨hl, hu⟩ := mem_Ioc.mp hnI
    have huN := hu.trans (min_le_right s N)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hnpr⟩
  have hW := euler_loss_sum_le hN hd hdN
  have hDsum : ∑ r : ZMod d, (D r) ^ 2 ≤ 16 * Real.log (N : ℝ) ^ 4 := by
    have hDn : 0 ≤ ∑ r : ZMod d, D r := sum_nonneg fun r _ => hD r
    calc
      _ ≤ (∑ r : ZMod d, D r) ^ 2 := by
        rw [pow_two, sum_mul]
        refine sum_le_sum fun r _ => ?_
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (single_le_sum (fun x _ => hD x) (mem_univ r)) (hD r)
      _ ≤ (4 * Real.log (N : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ hDn (hsumD0.trans hW) 2
      _ = _ := by ring
  have hsq (r : ZMod d) : (window N d H (errorCoeff d) s r) ^ 2 ≤
      3 * (A r) ^ 2 + 3 * (D r) ^ 2 + 3 * (T r) ^ 2 := by
    rw [hf r]
    nlinarith only [sq_nonneg (A r - D r), sq_nonneg (A r - T r), sq_nonneg (D r - T r)]
  have hh' := sum_le_sum (s := (univ : Finset (ZMod d))) fun r _ => hsq r
  simp only [sum_add_distrib, ← mul_sum] at hh'
  rw [hsumA] at hh'
  dsimp only [φ] at hh' hsumT
  refine hh'.trans ?_
  calc
    _ ≤ 3 * ((∑ χ : DirichletCharacter ℂ d, ‖charWindow χ N (d * H) s‖ ^ 2) /
          (d.totient : ℝ)) + 3 * (16 * Real.log (N : ℝ) ^ 4) +
          3 * ((d : ℝ) * ((d : ℝ) / (d.totient : ℝ)) ^ 2) :=
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDsum (by norm_num)))
        (mul_le_mul_of_nonneg_left hsumT (by norm_num)))
    _ = _ := by ring

end

end LinnikK3Outside.SteppedVariance

end

/- ArcStepped -/
section

/-! Adapted from LinnikK3GrhOutsideL2Mass.SteppedVariance by kronos-00,
commit 09cbd2520500f71cdb405e82a8133da1037483d6. Use the shared GRH
declarations of DeepThreeQuartersExceptionalZeroCriterion. -/

open MeasureTheory Finset
open scoped Interval

namespace LinnikK3Outside.SteppedVariance

noncomputable section

def SΛ (N : ℕ) : ℝ → ℂ := sharpSum N ArithmeticFunction.vonMangoldt

def E (N d : ℕ) : ℝ → ℂ := sharpSum N (errorCoeff d)

private lemma log_add_one_le {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    1 + Real.log (d : ℝ) ≤ logScale N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hd.trans_le hdN
  have hdl : (d : ℝ) ≤ N := by exact_mod_cast hdN
  exact add_le_add_right
    (Real.log_le_log (Nat.cast_pos.mpr hd) (by nlinarith only [hN, hdl, sq_nonneg ((N : ℝ) - 1)])) 1

private lemma ratio_bound {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    (d : ℝ) / (d.totient : ℝ) ≤ 2 * logScale N := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog := Real.log_nonneg hd1
  have hlog' : Real.log (d : ℝ) / Real.log 2 ≤ 2 * Real.log (d : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right h2 hlog]
  exact (totient_ratio_le d hd).trans (by linarith only [hlog', log_add_one_le hd hdN])

set_option maxHeartbeats 800000 in
/-- Stepped square energy for all positive lengths with total span at most N. -/
private lemma stepped_variance_large (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d H : ℕ, 100 ≤ N → 0 < d → 0 < H → d * H ≤ N →
      (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
        C * (N : ℝ) * (H : ℝ) * logScale N ^ 5 := by
  classical
  obtain ⟨C, hC, hchar⟩ := charWindow_mean_square hGRH
  refine ⟨3 * C + 120, by positivity, ?_⟩
  intro N d H hN hd hH hh
  have : NeZero d := ⟨hd.ne'⟩
  let h := d * H
  let L := logScale N
  let φ : ℝ := d.totient
  have hL : 1 ≤ L := one_le_logScale (by omega)
  have hLp : 0 ≤ L := by linarith
  have hφ : 0 < φ := by dsimp [φ]; exact_mod_cast Nat.totient_pos.mpr hd
  have hdN : d ≤ N := (Nat.le_mul_of_pos_right _ hH).trans hh
  have hdh : d ≤ h := Nat.le_mul_of_pos_right _ hH
  have hsum : ∑ s ∈ range (N + h), ∑ r : ZMod d, (window N d H (errorCoeff d) s r) ^ 2 ≤
      (3 / φ) * (∑ χ : DirichletCharacter ℂ d, ∑ s ∈ range (N + h), ‖charWindow χ N h s‖ ^ 2) +
        ((N + h : ℕ) : ℝ) * (3 * (d : ℝ) * ((d : ℝ) / φ) ^ 2 + 48 * Real.log (N : ℝ) ^ 4) := by
    have ht := sum_le_sum (s := range (N + h))
      (fun s hs => window_energy N d H s hN hh hH (mem_range.mp hs))
    change _ ≤ ∑ s ∈ range (N + h),
      ((3 / φ) * (∑ χ : DirichletCharacter ℂ d, ‖charWindow χ N h s‖ ^ 2) +
        3 * (d : ℝ) * ((d : ℝ) / φ) ^ 2 + 48 * Real.log (N : ℝ) ^ 4) at ht
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at ht
    rw [sum_comm (s := range (N + h)) (t := (univ : Finset (DirichletCharacter ℂ d)))] at ht
    exact ht.trans_eq (by ring)
  have hχsum : (3 / φ) * (∑ χ : DirichletCharacter ℂ d, ∑ s ∈ range (N + h),
      ‖charWindow χ N h s‖ ^ 2) ≤ 3 * C * (N : ℝ) * (h : ℝ) * L ^ 5 := by
    calc
      _ ≤ (3 / φ) * ∑ _χ : DirichletCharacter ℂ d, C * (N : ℝ) * (h : ℝ) * L ^ 5 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => hchar N d h χ hdh hh) (by positivity)
      _ = _ := by
        have hc : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
          rw [← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
        rw [sum_const, card_univ, nsmul_eq_mul, hc]
        change (3 / φ) * (φ * _) = _
        field_simp [hφ.ne']
  have hm : 3 * (d : ℝ) * ((d : ℝ) / φ) ^ 2 ≤ 12 * (d : ℝ) * L ^ 5 := by
    have hb := ratio_bound hd hdN
    have ht := pow_le_pow_left₀ (show 0 ≤ (d : ℝ) / φ by positivity) hb 2
    have hp : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL (by decide)
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 3 * (d : ℝ) by positivity),
      mul_le_mul_of_nonneg_left hp (show 0 ≤ 12 * (d : ℝ) by positivity)]
  have hn : 48 * Real.log (N : ℝ) ^ 4 ≤ 48 * (d : ℝ) * L ^ 5 := by
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlog' : Real.log (N : ℝ) ≤ L := log_le_logScale (by omega) le_rfl
    have ht := (pow_le_pow_left₀ hlog hlog' 4).trans (pow_le_pow_right₀ hL (by decide : 4 ≤ 5))
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [ht, mul_le_mul_of_nonneg_right hd1 (show 0 ≤ L ^ 5 by positivity)]
  have hbnd : ((N + h : ℕ) : ℝ) *
        (3 * (d : ℝ) * ((d : ℝ) / φ) ^ 2 + 48 * Real.log (N : ℝ) ^ 4) ≤
      120 * (N : ℝ) * (h : ℝ) * L ^ 5 := by
    have hN2 : ((N + h : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show N + h ≤ 2 * N by omega)
    have hs : 3 * (d : ℝ) * ((d : ℝ) / φ) ^ 2 + 48 * Real.log (N : ℝ) ^ 4 ≤
        60 * (h : ℝ) * L ^ 5 := by
      have hdr : (d : ℝ) ≤ h := by exact_mod_cast hdh
      nlinarith only [hm, hn, mul_le_mul_of_nonneg_right hdr (show 0 ≤ 60 * L ^ 5 by positivity)]
    have hmult := mul_le_mul hN2 hs (by positivity) (by positivity)
    nlinarith only [hmult]
  have hL2 := (stepped_parseval_le N d H (errorCoeff d) hH).trans hsum
  have hfinal := hL2.trans (add_le_add hχsum hbnd)
  change (d : ℝ) * (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤ _ at hfinal
  have hgoal : (d : ℝ) * (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
      (d : ℝ) * ((3 * C + 120) * (N : ℝ) * (H : ℝ) * L ^ 5) := by
    refine hfinal.trans_eq ?_
    dsimp only [h]
    push_cast
    ring
  exact le_of_mul_le_mul_left hgoal (Nat.cast_pos.mpr hd)

private lemma stepped_variance_small (N d H : ℕ) (hN : N < 100) (hd : 0 < d)
    (hH : 0 < H) (hh : d * H ≤ N) :
    (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
      4000000000000 * (N : ℝ) * (H : ℝ) * logScale N ^ 5 := by
  have hdN : d ≤ N := (Nat.le_mul_of_pos_right _ hH).trans hh
  have hHN : H ≤ N := (Nat.le_mul_of_pos_left _ hd).trans hh
  have hφ : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hN' : (N : ℝ) ≤ 100 := by exact_mod_cast hN.le
  have htrans (n : ℕ) (hn : n ∈ Icc 1 N) : ‖(errorCoeff d n : ℂ)‖ ≤ 2 * (N : ℝ) := by
    have ⟨hn1, hnN⟩ := mem_Icc.mp hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have hlog := Real.log_le_sub_one_of_pos hnpos
    have hm : 0 ≤ model d n ∧ model d n ≤ (d : ℝ) := by
      unfold model
      split_ifs
      · exact ⟨by positivity, div_le_self (by positivity) hφ⟩
      · exact ⟨le_rfl, by positivity⟩
    rw [Complex.norm_real, Real.norm_eq_abs, errorCoeff]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg hm.1]
    linarith only [hm.2, hΛ, hlog, show (n : ℝ) ≤ N by exact_mod_cast hnN,
      show (d : ℝ) ≤ N by exact_mod_cast hdN]
  have hE (t : ℝ) : ‖E N d t‖ ≤ 2 * (N : ℝ) ^ 2 := by
    unfold E sharpSum
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Icc 1 N, 2 * (N : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        rw [norm_mul, norm_phase, mul_one]
        exact htrans n hn
      _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hp (t : ℝ) : ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2 ≤ (4000000000000 : ℝ) := by
    have hbound : ‖E N d t * B H (-(d : ℝ) * t)‖ ≤ (2000000 : ℝ) := by
      rw [norm_mul]
      have hB := norm_B_le H (-(d : ℝ) * t)
      calc
        _ ≤ (2 * (N : ℝ) ^ 2) * (N : ℝ) :=
          mul_le_mul (hE t) (hB.trans (by exact_mod_cast hHN)) (norm_nonneg _) (by positivity)
        _ = 2 * (N : ℝ) ^ 3 := by ring
        _ ≤ 2 * (100 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hN' 3) (by norm_num)
        _ = _ := by norm_num
    exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (by norm_num)
  have hc : Continuous (fun t => ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) :=
    (((continuous_sharpSum _ _).mul ((continuous_B _).comp (by fun_prop))).norm.pow 2)
  calc
    _ ≤ ∫ _t in (0 : ℝ)..1, (4000000000000 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable 0 1)
        intervalIntegrable_const (fun t _ => hp t)
    _ = (4000000000000 : ℝ) := by simp
    _ ≤ _ := by
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hd.trans_le hdN
      have h2 : (1 : ℝ) ≤ H := by exact_mod_cast hH
      have hl := one_le_logScale (hd.trans_le hdN)
      have h3 : (1 : ℝ) ≤ logScale N ^ 5 := one_le_pow₀ hl
      have h4 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
      nlinarith only [mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 4000000000000)]

/-- The uniform stepped square bound, including spans of length one and small N. -/
theorem stepped_variance (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d H : ℕ, 0 < d → 0 < H → d * H ≤ N →
      (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
        C * (N : ℝ) * (H : ℝ) * logScale N ^ 5 := by
  obtain ⟨C, hC, h⟩ := stepped_variance_large hGRH
  refine ⟨C + 4000000000000, by positivity, ?_⟩
  intro N d H hd hH hh
  have hN : 0 < N := (Nat.mul_pos hd hH).trans_le hh
  have hl := one_le_logScale hN
  have widen (A : ℝ) (hA : A ≤ C + 4000000000000) :
      A * (N : ℝ) * (H : ℝ) * logScale N ^ 5 ≤
        (C + 4000000000000) * (N : ℝ) * (H : ℝ) * logScale N ^ 5 := by
    gcongr
  by_cases hN' : 100 ≤ N
  · exact (h N d H hN' hd hH hh).trans (widen _ (by linarith))
  · exact (stepped_variance_small N d H (by omega) hd hH hh).trans (widen _ (by linarith))

theorem bad_set_weighted_variance (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d Z : ℕ, 0 < d → 0 < Z → d * Z ≤ N →
      ∀ G : Set ℝ, MeasurableSet G → (∀ t ∈ G, ‖SΛ N t‖ ≤ 2 * ‖E N d t‖) →
      (∫ t in (0 : ℝ)..1, G.indicator (fun t => ‖SΛ N t‖ ^ 2 * ‖B Z ((d : ℝ) * t)‖) t) ≤
        C * (N : ℝ) * logScale N ^ 6 := by
  obtain ⟨C, hC, hvar⟩ := stepped_variance hGRH
  refine ⟨256 * C, by positivity, ?_⟩
  intro N d Z hd hZ hdZ G hG hdom
  have hn0 : 0 < N := (Nat.mul_pos hd hZ).trans_le hdZ
  have hv (H : ℕ) (hH : 0 < H) (hHZ : H ≤ Z) :
      (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
        (C * (N : ℝ) * logScale N ^ 5) * (H : ℝ) :=
    (hvar N d H hd hH ((Nat.mul_le_mul_left d hHZ).trans hdZ)).trans_eq (by ring)
  have hh := dyadic_transfer Z hZ d (SΛ N) (E N d) (continuous_sharpSum _ _)
    (continuous_sharpSum _ _) G hG hdom _ hv
  have hZN : Z ≤ N := (Nat.le_mul_of_pos_left Z hd).trans hdZ
  have hlog : (Nat.log 2 Z : ℝ) + 1 ≤ 2 * logScale N := by
    have hx : (Nat.log 2 Z : ℝ) ≤ Nat.log 2 N := by exact_mod_cast Nat.log_mono_right hZN
    linarith only [hx, count_dyadic_le hn0]
  refine hh.trans ?_
  have hLn := one_le_logScale hn0
  calc
    _ ≤ 128 * (C * (N : ℝ) * logScale N ^ 5) * (2 * logScale N) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

end

end LinnikK3Outside.SteppedVariance

end

/- ArcLocal -/
section

/-! Local comparison of the reduced-residue model with its central Fourier mode.
The proof uses Möbius inversion and subtraction of two complete periods. -/

namespace GBLin.Arc
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

private lemma cop_filter (n q : ℕ) (hq : 0 < q) :
    (if Nat.Coprime n q then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  have hg := Nat.gcd_pos_of_pos_right n hq
  have hs : q.divisors.filter (· ∣ n) = (n.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq.ne', hg.ne', Nat.dvd_gcd_iff, and_comm]
  rw [← sum_filter, hs]
  have hm := congrArg (fun f : ArithmeticFunction ℤ => f (n.gcd q))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
  rw [← Int.cast_sum, hm]
  simp [Nat.coprime_iff_gcd_eq_one, apply_ite]

private lemma primitive_sum (q d : ℕ) (hq : 0 < q) (hd : d ∣ q) (z : ℂ)
    (hz : IsPrimitiveRoot z q) :
    (∑ n ∈ (range q).filter (d ∣ ·), z ^ n) = if d = q then 1 else 0 := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hq
  have he : ∑ n ∈ (range q).filter (d ∣ ·), z ^ n =
      ∑ i ∈ range (q / d), (z ^ d) ^ i := by
    symm
    refine sum_nbij' (fun i => d * i) (fun n => n / d) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
      exact (Nat.mul_lt_mul_left hd0).mpr (mem_range.mp hi) |>.trans_eq (Nat.mul_div_cancel' hd)
    · intro n hn
      obtain ⟨hn, hdn⟩ := mem_filter.mp hn
      rw [mem_range, ← Nat.mul_lt_mul_left hd0, Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hdn]
      exact mem_range.mp hn
    · exact fun i _ => Nat.mul_div_cancel_left i hd0
    · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
    · exact fun i _ => (pow_mul _ _ _).symm
  rw [he]
  split_ifs with h
  · subst d
    simp [Nat.div_self hq]
  · have hn : z ^ d - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, hz.pow_eq_one_iff_dvd]
      exact fun h' => h (Nat.dvd_antisymm hd h')
    apply mul_right_cancel₀ hn
    rw [geom_sum_mul, ← pow_mul, Nat.mul_div_cancel' hd, hz.pow_eq_one, sub_self, zero_mul]

theorem ram_coprime (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : a.natAbs.Coprime q) :
    ∑ n ∈ (range q).filter (fun n => n.Coprime q), phase ((n:ℝ) * ((a:ℝ)/q)) =
      (ArithmeticFunction.moebius q : ℂ) := by
  let z := phase ((a:ℝ)/q)
  have hz : IsPrimitiveRoot z q := by
    have hh := (Complex.isPrimitiveRoot_exp q hq.ne').zpow_of_gcd_eq_one a
      (by simpa [Int.gcd, Nat.coprime_iff_gcd_eq_one] using ha)
    rw [← Complex.exp_int_mul] at hh
    convert hh using 1
    unfold z phase
    congr 1
    push_cast
    ring
  have hp (n : ℕ) : phase ((n:ℝ) * ((a:ℝ)/q)) = z ^ n := by
    unfold z phase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hp]
  calc
    _ = ∑ n ∈ range q, (if Nat.Coprime n q then (1:ℂ) else 0) * z ^ n := by
      simp only [sum_filter, ite_mul, one_mul, zero_mul]
    _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ n ∈ (range q).filter (d ∣ ·), z ^ n := by
      simp_rw [cop_filter _ _ hq, sum_mul]
      rw [sum_comm]
      simp only [sum_filter, mul_sum, ite_mul, mul_ite, mul_zero, zero_mul]
    _ = _ := by
      refine (sum_congr rfl fun d hd => congrArg (fun w => (ArithmeticFunction.moebius d : ℂ) * w)
        (primitive_sum q d hq (Nat.mem_divisors.mp hd).1 z hz)).trans ?_
      simp [Nat.mem_divisors, hq.ne']

private lemma range_per {α : Type} [AddCommGroup α] (q : ℕ) (f : ℕ → α)
    (hp : ∀ n, f (n + q) = f n) (s : ℕ) :
    ∑ i ∈ range q, f (s+i) = ∑ i ∈ range q, f i := by
  have h := sum_range_add f s q
  rw [Nat.add_comm s q, sum_range_add, add_comm] at h
  have ht (i : ℕ) : f (q+i) = f i := by rw [Nat.add_comm, hp]
  simp only [ht] at h
  exact (add_left_cancel h).symm

private lemma phase_dist {t : ℝ} (ht : |t| ≤ 1/2) :
    ‖phase t - 1‖ = 2 * Real.sin (Real.pi * |t|) := by
  have he : Real.pi * |t| < Real.pi :=
    (mul_lt_mul_of_pos_left (ht.trans_lt (by norm_num : (1:ℝ)/2 < 1)) Real.pi_pos).trans_eq
      (mul_one _)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) he.le
  unfold phase
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at hs ⊢
    rw [abs_of_nonneg (by positivity)]
  · rw [abs_of_nonpos h, mul_neg, Real.sin_neg] at hs ⊢
    rw [abs_of_nonpos (by linarith), mul_neg]

private lemma phase_dist_mono (u : ℝ) (q i : ℕ) (hi : i ≤ q)
    (hu : (q:ℝ) * |u| ≤ 1/2) :
    ‖phase ((i:ℝ) * u) - 1‖ ≤ ‖phase ((q:ℝ) * u) - 1‖ := by
  have hq : |(q:ℝ)*u| ≤ 1/2 := by simpa [abs_mul] using hu
  have hl : |(i:ℝ)*u| ≤ |(q:ℝ)*u| := by simp only [abs_mul, Nat.abs_cast]; gcongr
  rw [phase_dist (hl.trans hq), phase_dist hq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left hq Real.pi_pos.le]
  · gcongr

private lemma block_bound {q : ℕ} {f : ℕ → ℂ}
    (hp : ∀ n, f (n + q) = f n)
    (hz : ∑ i ∈ range q, f i = 0) (hn : ∑ i ∈ range q, ‖f i‖ ≤ 2 * (q:ℝ))
    (u : ℝ) (hu : (q:ℝ) * |u| ≤ 1/2) (s : ℕ) :
    ‖∑ i ∈ range q, f (s+i) * phase (((s+i : ℕ) : ℝ) * u)‖ ≤
      2 * (q:ℝ) * ‖phase ((q:ℝ) * u) - 1‖ := by
  have hz' := (range_per q f hp s).trans hz
  have hn' := (range_per q (fun n => ‖f n‖) (fun n => by rw [hp]) s).trans_le hn
  calc
    _ = ‖∑ i ∈ range q, f (s+i) * phase ((s:ℝ) * u) *
            (phase ((i:ℝ) * u) - 1)‖ := by
      simp only [mul_sub, mul_one, sum_sub_distrib]
      rw [← sum_mul, hz', zero_mul, sub_zero]
      simp only [Nat.cast_add, add_mul, phase_add, mul_assoc]
    _ ≤ ∑ i ∈ range q, ‖f (s+i)‖ * ‖phase ((q:ℝ) * u) - 1‖ := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_mul, norm_phase, mul_one]
      exact mul_le_mul_of_nonneg_left (phase_dist_mono u q i (mem_range.mp hi).le hu)
        (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hn' (norm_nonneg _)

private lemma short_sum {q : ℕ} {f : ℕ → ℂ} (hq : 0 < q)
    (hp : ∀ n, f (n + q) = f n)
    (hz : ∑ i ∈ range q, f i = 0) (hn : ∑ i ∈ range q, ‖f i‖ ≤ 2 * (q:ℝ)) (N : ℕ) :
    ‖∑ i ∈ range N, f i‖ ≤ 2 * (q:ℝ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hl : N < q
    · exact (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg
        (range_mono hl.le) (fun _ _ _ => norm_nonneg _)).trans hn)
    · have h := ih (N-q) (by omega)
      conv_lhs => rw [← Nat.sub_add_cancel (show q ≤ N by omega), sum_range_add,
        range_per q f hp, hz, add_zero]
      exact h

private lemma periodic_bound {q : ℕ} {f : ℕ → ℂ} (hq : 0 < q)
    (hp : ∀ n, f (n + q) = f n)
    (hz : ∑ i ∈ range q, f i = 0) (hn : ∑ i ∈ range q, ‖f i‖ ≤ 2 * (q:ℝ))
    (u : ℝ) (hu : (q:ℝ) * |u| ≤ 1/2) (N : ℕ) :
    ‖∑ i ∈ range N, f i * phase ((i:ℝ)*u)‖ ≤ 4 * (q:ℝ) := by
  by_cases h : u = 0
  · subst u
    simp only [mul_zero, phase, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    exact (short_sum hq hp hz hn N).trans (by linarith)
  have hpq : 0 < ‖phase ((q:ℝ)*u) - 1‖ := by
    rw [phase_dist (by simpa [abs_mul] using hu), abs_mul, Nat.abs_cast]
    have he := mul_le_mul_of_nonneg_left hu Real.pi_pos.le
    exact mul_pos (by norm_num)
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  let g (n : ℕ) := f n * phase ((n:ℝ)*u)
  have hblock (s : ℕ) : ‖∑ i ∈ range q, g (s+i)‖ ≤
      2 * (q:ℝ) * ‖phase ((q:ℝ) * u) - 1‖ := block_bound hp hz hn u hu s
  have hsum : (∑ i ∈ range N, g i) * (phase ((q:ℝ)*u) - 1) =
      (∑ i ∈ range q, g (N+i)) - ∑ i ∈ range q, g (0+i) := by
    have hc := sum_range_add g q N
    rw [Nat.add_comm q N, sum_range_add] at hc
    have hd (i : ℕ) : g (q+i) = g i * phase ((q:ℝ)*u) := by
      unfold g
      rw [Nat.add_comm q i, hp, Nat.cast_add, add_mul, phase_add, mul_assoc]
    simp only [hd, ← sum_mul] at hc
    simp only [Nat.zero_add, mul_sub, mul_one]
    linear_combination -hc
  apply le_of_mul_le_mul_right _ hpq
  change ‖∑ i ∈ range N, g i‖ * _ ≤ _
  rw [← norm_mul, hsum]
  refine (norm_sub_le _ _).trans ((add_le_add (hblock N) (hblock 0)).trans_eq ?_)
  ring

private lemma periodic_bound_Icc {q : ℕ} {f : ℕ → ℂ} (hq : 0 < q)
    (hp : ∀ n, f (n + q) = f n)
    (hz : ∑ i ∈ range q, f i = 0) (hn : ∑ i ∈ range q, ‖f i‖ ≤ 2 * (q:ℝ))
    (u : ℝ) (hu : (q:ℝ) * |u| ≤ 1/2) (N : ℕ) :
    ‖∑ i ∈ Icc 1 N, f i * phase ((i:ℝ)*u)‖ ≤ 4 * (q:ℝ) := by
  have hp' (n : ℕ) : f (1+(n+q)) = f (1+n) := by rw [← Nat.add_assoc, hp]
  have hz' := (range_per q f hp 1).trans hz
  have hn' := (range_per q (fun n => ‖f n‖) (fun n => by rw [hp]) 1).trans_le hn
  have hI : Icc 1 N = Ico 1 (N+1) := by ext i; simp
  rw [hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have he (i : ℕ) : f (1+i) * phase (((1+i : ℕ) : ℝ) * u) =
      phase u * (f (1+i) * phase ((i:ℝ)*u)) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, phase_add, mul_left_comm]
  simp_rw [he]
  rw [← mul_sum, norm_mul, norm_phase, one_mul]
  exact periodic_bound (f := fun i => f (1+i)) hq hp' hz' hn' u hu N

private lemma model_mass (q : ℕ) (h : 0 < q) :
    ∑ n ∈ range q, ‖(model q n : ℂ)‖ = (q:ℝ) := by
  have hs : ∑ n ∈ range q, ‖(model q n : ℂ)‖ =
      ∑ n ∈ (range q).filter (fun n => q.Coprime n), (q:ℝ)/(q.totient:ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, model]
    by_cases hn : n.Coprime q
    · rw [ite_eq_left hn, ite_eq_left hn.symm, abs_of_nonneg (by positivity)]
    · rw [ite_eq_right hn, ite_eq_right (mt Nat.Coprime.symm hn), abs_zero]
  rw [hs, sum_const, ← Nat.totient_eq_card_coprime, nsmul_eq_mul]
  have ht : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h).ne'
  exact mul_div_cancel₀ _ ht

theorem model_period_sum (q : ℕ) (h : 0 < q) (a : ℤ) (ha : a.natAbs.Coprime q) :
    ∑ n ∈ range q, (model q n : ℂ) * phase ((n:ℝ) * ((a:ℝ)/q)) =
      (q:ℂ) * ((ArithmeticFunction.moebius q : ℂ)/(q.totient:ℂ)) := by
  have he : (q:ℂ) * ((ArithmeticFunction.moebius q : ℂ)/(q.totient:ℂ)) =
      ((q:ℂ)/(q.totient:ℂ)) * (ArithmeticFunction.moebius q : ℂ) := by ring
  rw [he, ← ram_coprime q h a ha, mul_sum, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [model]
  split <;> simp

private lemma model_per (q : ℕ) (h : 0 < q) (a : ℤ) (n : ℕ) :
    (model q (n+q) : ℂ) * phase (((n+q : ℕ):ℝ) * ((a:ℝ)/q)) =
      (model q n : ℂ) * phase ((n:ℝ) * ((a:ℝ)/q)) := by
  have hp : phase (a:ℝ) = 1 := by
    unfold phase
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I a using 2
    ring
  have hq : (q:ℝ) ≠ 0 := by positivity
  have he : model q (n+q) = model q n := by simp [model, Nat.coprime_add_self_left]
  rw [he, Nat.cast_add, add_mul, mul_div_cancel₀ _ hq, phase_add, hp, mul_one]

theorem model_close (N q : ℕ) (a : ℤ) (h : 0 < q) (ha : a.natAbs.Coprime q)
    (u : ℝ) (hu : |u| ≤ 1 / (2 * (q:ℝ))) :
    ‖sharpSum N (model q) ((a:ℝ)/q + u) -
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
        sharpSum N (fun _ => 1) u‖ ≤ 8 * (q:ℝ) := by
  let z : ℂ := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)
  let f (n : ℕ) := (model q n : ℂ) * phase ((n:ℝ) * ((a:ℝ)/q)) - z
  have hp (n : ℕ) : f (n+q) = f n := by unfold f; rw [model_per q h]
  have hz : ∑ n ∈ range q, f n = 0 := by
    simp only [f, sum_sub_distrib, model_period_sum q h a ha, sum_const, card_range,
      nsmul_eq_mul, z, sub_self]
  have hw : (q:ℝ) * ‖z‖ ≤ q := by
    rw [← Complex.norm_natCast (n := q), ← norm_mul, ← model_period_sum q h a ha]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_phase, mul_one, model_mass q h, Complex.norm_natCast]
    exact le_rfl
  have hn : ∑ n ∈ range q, ‖f n‖ ≤ 2 * (q:ℝ) := by
    refine (sum_le_sum (s := range q) (fun n _ => norm_sub_le
      ((model q n : ℂ) * phase ((n:ℝ) * ((a:ℝ)/q))) z)).trans ?_
    simp only [norm_mul, norm_phase, mul_one, sum_add_distrib, model_mass q h, sum_const,
      card_range, nsmul_eq_mul]
    linarith
  have hU : (q:ℝ) * |u| ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at hu
    linarith
  have hs : sharpSum N (model q) ((a:ℝ)/q + u) - z * sharpSum N (fun _ => 1) u =
      ∑ i ∈ Icc 1 N, f i * phase ((i:ℝ)*u) := by
    rw [sharpSum, sharpSum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_add, phase_add, Complex.ofReal_one, one_mul]
    unfold f
    ring
  rw [hs]
  exact (periodic_bound_Icc h hp hz hn u hU N).trans (by linarith)

end
end GBLin.Arc

end
