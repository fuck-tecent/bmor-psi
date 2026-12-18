import Conjectures.TriangleLogSaving.SF9.Assembly
import Conjectures.TriangleLogSaving.Fr4
import Conjectures.TriangleLogSaving.Fa2
import Conjectures.TriangleLogSaving.Fa3
import Main

/-!
AM71: Variance of coprime-weighted squarefree numbers in the 6/11 range.

We combine:
1. The sharp-window covariance under integer dilations (FA1, proved here from
   Conjectures.TriangleLogSaving.Fr4, parameterized SquareWindow spectral bounds from
   Conjectures.TriangleLogSaving.SF9 and Main.riemannHypothesis, and J-kernel tail bounds).
2. The positive limit constant A > 0 from Conjectures.TriangleLogSaving.Fa2.
3. The L^2 convolution truncation bound from Conjectures.TriangleLogSaving.Fa3.
-/

noncomputable section
namespace Am71Fa1

open MeasureTheory Finset Filter SquareWindow
open scoped Topology

/-! ### Section 1: Parameterized-exponent spectral bound -/

private def growthE (η R : ℝ) : ℝ := R ^ (2 * η)

private def ZetaBoundE (η C : ℝ) : Prop :=
  ∀ t : ℝ, ‖riemannZeta (line t)‖ ≤ C * (1 + |t|) ^ η

private lemma zeta_inputE (rh : RiemannHypothesis) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ZetaBoundE η C := by
  obtain ⟨C, hc⟩ := Conjectures.EmberEdisonNumberTheory.OeisLindelofFromRh rh η hη
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro t
  exact (hc t).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity))

private lemma growthE_pos {η R : ℝ} (hr : 0 < R) : 0 < growthE η R := by
  unfold growthE; positivity

private lemma growthE_mul {η X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    growthE η (X * Y) = growthE η X * growthE η Y := Real.mul_rpow hx hy

private lemma zeta_localE {η C R : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hz : ZetaBoundE η C) (hr : 1 ≤ R) {t : ℝ} (ht : |t| ≤ 2 * R) :
    ‖riemannZeta (line t)‖ ^ 2 ≤ C ^ 2 * (3 * growthE η R) := by
  have hr' : 0 < R := by linarith
  apply (pow_le_pow_left₀ (norm_nonneg _) (hz t) 2).trans
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + |t|),
    show η * (2 : ℕ) = 2 * η by push_cast; ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  calc
    (1 + |t|) ^ (2 * η)
      ≤ growthE η (3 * R) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    _ = growthE η 3 * growthE η R := growthE_mul (by norm_num) hr'.le
    _ ≤ 3 * growthE η R :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) (by linarith))
          (growthE_pos hr').le

private lemma spec_pointwiseE {η v R C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hv : 0 ≤ v) (hv' : v ≤ 2) (hr : 1 ≤ R) (hz : ZetaBoundE η C)
    (D N : ℕ) {t : ℝ} (ht : |t| ≤ 2 * R) (h : v ≤ 2 / R ∨ R ≤ |t|) :
    SquareWindow.spectrum D N v t ≤
      (27 * C ^ 2 * (growthE η R / R ^ 2)) * ‖poly D N (2 * t)‖ ^ 2 := by
  have hr0 : 0 < R := by linarith
  have hk : ‖kernel v t‖ ≤ 3 / R := by
    rcases h with hl | hl
    · exact (kernel_small hv t).trans (hl.trans
        (div_le_div_of_nonneg_right (by norm_num) hr0.le))
    · exact kernel_large hv hv' hr0 hl
  unfold SquareWindow.spectrum
  rw [spec_stretch hv, norm_mul, mul_pow, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hl := growthE_pos (η := η) hr0
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hk 2) (zeta_localE hη hη1 hz hr ht)
    (sq_nonneg _) (sq_nonneg _)).trans_eq
  ring

private def scaleE (η : ℝ) (D N : ℕ) (R : ℝ) : ℝ :=
  growthE η R / R ^ 2 * mvScale D N R

private lemma scaleE_ge (η : ℝ) (D N : ℕ) {R : ℝ} (hr : 0 < R) : 0 ≤ scaleE η D N R := by
  have h := Real.log_natCast_nonneg N
  unfold scaleE growthE mvScale
  positivity

private lemma scaleE_step {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (D N : ℕ) {R : ℝ} (hr : 0 < R) :
    4 * scaleE η D N (2 * R) ≤ 3 * scaleE η D N R := by
  have hb : growthE η 2 ≤ 3 / 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 2 * η ≤ 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    exact h.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hl := Real.log_natCast_nonneg N
  have hg := growthE_pos (η := η) hr
  have hm : mvScale D N (2 * R) ≤ 2 * mvScale D N R := by
    unfold mvScale
    rw [mul_div_assoc]
    linarith
  have hm' : 0 ≤ mvScale D N (2 * R) := by unfold mvScale; positivity
  unfold scaleE
  rw [growthE_mul (by norm_num) hr.le]
  calc
    4 * (growthE η 2 * growthE η R / (2 * R) ^ 2 * mvScale D N (2 * R))
      ≤ 4 * ((3 / 2 * growthE η R) / (2 * R) ^ 2 * (2 * mvScale D N R)) := by gcongr
    _ = 3 * (growthE η R / R ^ 2 * mvScale D N R) := by ring

private lemma bandE {η v R C B : ℝ} {D N : ℕ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hv : 0 ≤ v) (hv' : v ≤ 2) (hr : 1 ≤ R) (hz : ZetaBoundE η C)
    (hm : MvBound B) (hn : 1 ≤ N)
    {S : Set ℝ} (hs : MeasurableSet S) (hs' : S ⊆ Set.Icc (-(2 * R)) (2 * R))
    (h : ∀ t ∈ S, v ≤ 2 / R ∨ R ≤ |t|) :
    (∫ t in S, SquareWindow.spectrum D N v t) ≤ (27 * C ^ 2 * B) * scaleE η D N R := by
  have hr0 : 0 < R := by linarith
  let g (t : ℝ) := ‖poly D N (2 * t)‖ ^ 2
  let K := 27 * C ^ 2 * (growthE η R / R ^ 2)
  have hk : 0 ≤ K := by unfold K growthE; positivity
  have hi : IntegrableOn g (Set.Icc (-(2 * R)) (2 * R)) :=
    (((poly_cont D N).comp (continuous_const.mul continuous_id)).norm.pow 2).integrableOn_Icc
  calc
    (∫ t in S, SquareWindow.spectrum D N v t)
      ≤ ∫ t in S, K * g t := by
        apply setIntegral_mono_on (spec_int D N hv).integrableOn
          ((hi.mono_set hs').const_mul _) hs
        intro t ht
        exact spec_pointwiseE hη hη1 hv hv' hr hz D N (abs_le.mpr (hs' ht)) (h t ht)
    _ ≤ K * (B * mvScale D N R) := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ hk
        apply le_trans _ (hm D N hn R hr0)
        exact setIntegral_mono_set hi (Eventually.of_forall (fun _ => sq_nonneg _))
          (Eventually.of_forall hs')
    _ = (27 * C ^ 2 * B) * scaleE η D N R := by unfold K scaleE; ring

private lemma spectral_boundE {η v T C B : ℝ} {D N : ℕ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hv : 0 ≤ v) (hv' : v ≤ 2 / T) (ht : 1 ≤ T) (hz : ZetaBoundE η C)
    (hb : 0 < B) (hm : MvBound B) (hn : 1 ≤ N) :
    (∫ t, SquareWindow.spectrum D N v t) ≤ 5 * ((27 * C ^ 2 * B) * scaleE η D N T) := by
  have htwo : v ≤ 2 := hv'.trans (div_le_self (by norm_num) ht)
  apply shells (a := fun R => (27 * C ^ 2 * B) * scaleE η D N R) (spec_int D N hv) ht
  · intro R hr
    have h := mul_le_mul_of_nonneg_left (scaleE_step hη hη1 D N (by linarith : 0 < R))
      (by positivity : 0 ≤ 27 * C ^ 2 * B)
    linarith
  · apply bandE hη hη1 hv htwo ht hz hm hn measurableSet_Icc
    · exact Set.Icc_subset_Icc (by linarith) (by linarith)
    · exact fun _ _ => Or.inl hv'
  · intro R hr
    apply bandE hη hη1 hv htwo hr hz hm hn (measurableSet_Icc.diff measurableSet_Icc)
      Set.sdiff_subset
    intro t ht'
    exact Or.inr (le_of_not_ge (fun h => ht'.2 (abs_le.mp h)))
  · intro R hr
    exact mul_nonneg (by positivity) (scaleE_ge η D N (by linarith))

private lemma big_window_boundE {η C B : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hc : 0 < C) (hz : ZetaBoundE η C) (hb : 0 < B) (hm : MvBound B)
    {Y u : ℝ} {D : ℕ} (hY : 2 ≤ Y) (hu : 1 ≤ u) (huY : u ≤ Y) :
    (∫ y in Set.Icc Y (2 * Y), ‖big D (cap Y) (y + u) - big D (cap Y) y‖ ^ 2) ≤
      (10 * (9 * 5 * (27 * C ^ 2 * B))) * (Y ^ 2 * scaleE η D (cap Y) (Y / u)) := by
  have hy0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hscale_nn : 0 ≤ Y ^ 2 * scaleE η D (cap Y) (Y / u) :=
    mul_nonneg (sq_nonneg _) (scaleE_ge η D (cap Y) (div_pos hy0 hu0))
  rw [mul_assoc]
  apply Conjectures.Goldbach.AlpogeWangPrimeBoxSaffariVaughanWindowTransfer
    (big D (cap Y)) Y u ((9 * 5 * (27 * C ^ 2 * B)) * (Y ^ 2 * scaleE η D (cap Y) (Y / u)))
    (cap Y) (big_meas _ _) hy0 hu0 huY (by positivity) (by positivity) (big_norm _ _)
  intro v hv
  have hv' : v ≤ 2 / (Y / u) := by
    rw [div_div_eq_mul_div]
    exact hv.2
  have ht : 1 ≤ Y / u := (one_le_div hu0).mpr huY
  have hs := spectral_boundE (D := D) hη hη1 hv.1 hv' ht hz hb hm (cap_pos hY)
  apply (profile_window (stretch_reg D (cap Y) hv.1) hy0).trans
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
  exact le_of_eq (by ring)

/-! ### Section 2: Real-window exact decomposition and L^2 remainder bound -/

private def saw1 (D : ℕ) (u y : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 D,
    muR r * ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)

def E_fn (d : ℕ) (H x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊x / d⌋₊ ⌊(x + H) / d⌋₊, (ArithmeticFunction.moebius n : ℝ) ^ 2) -
    6 * H / (Real.pi ^ 2 * d)

private def S_fn (d : ℕ) (H x : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊,
    let A : ℝ := (d : ℝ) * r ^ 2
    (ArithmeticFunction.moebius r : ℝ) * ((⌊(x + H) / A⌋ : ℝ) - (⌊x / A⌋ : ℝ) - H / A)

private lemma real_count_div {q : ℕ} (hq : 0 < q) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + u⌋₊, if q ∣ n then (1 : ℝ) else 0) =
      ((⌊(y + u) / (q : ℝ)⌋ : ℤ) : ℝ) - ((⌊y / (q : ℝ)⌋ : ℤ) : ℝ) := by
  have hab : ⌊y⌋₊ ≤ ⌊y + u⌋₊ := Nat.floor_mono (by linarith)
  have heq : Finset.Ioc ⌊y⌋₊ ⌊y + u⌋₊ = Finset.Ioc ⌊y⌋₊ (⌊y⌋₊ + (⌊y + u⌋₊ - ⌊y⌋₊)) := by
    rw [Nat.add_sub_cancel' hab]
  have h1 : (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + u⌋₊, if q ∣ n then (1 : ℝ) else 0) =
      multiples q (⌊y + u⌋₊ - ⌊y⌋₊) ⌊y⌋₊ := by
    unfold multiples; rw [heq]
  rw [h1, multiples_count hq, Nat.add_sub_cancel' hab]
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hf1 : (⌊y + u⌋₊ / q : ℕ) = ⌊(y + u) / (q : ℝ)⌋₊ := (Nat.floor_div_natCast (y + u) q).symm
  have hf2 : (⌊y⌋₊ / q : ℕ) = ⌊y / (q : ℝ)⌋₊ := (Nat.floor_div_natCast y q).symm
  rw [hf1, hf2]
  have hi1 : ((⌊(y + u) / (q : ℝ)⌋₊ : ℕ) : ℝ) = ((⌊(y + u) / (q : ℝ)⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor (div_nonneg (by linarith) hq0)
  have hi2 : ((⌊y / (q : ℝ)⌋₊ : ℕ) : ℝ) = ((⌊y / (q : ℝ)⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor (div_nonneg hy hq0)
  rw [hi1, hi2]

private lemma real_split_err {D N : ℕ} {u y : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hN : y + u ≤ (N : ℝ) ^ 2) (hDN : D ≤ N) :
    ((err u y - saw1 D u y - u * ((∑ r ∈ Finset.Icc 1 N, den r) - 6 / Real.pi ^ 2) : ℝ) : ℂ) =
      big D N (y + u) - big D N y := by
  have hmass : Sf9C2.mass u y =
      ∑ r ∈ Finset.Icc 1 N,
        muR r * ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ)) := by
    unfold Sf9C2.mass
    calc
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + u⌋₊, (ArithmeticFunction.moebius n : ℝ) ^ 2
        = ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + u⌋₊,
            ∑ r ∈ Finset.Icc 1 N, muR r * (if r ^ 2 ∣ n then (1 : ℝ) else 0) := by
          apply sum_congr rfl
          intro n hn
          obtain ⟨hn0, hn1⟩ := mem_Ioc.mp hn
          apply mu_square_sum (Nat.zero_le _ |>.trans_lt hn0)
          have hle := (Nat.le_floor_iff (by linarith : 0 ≤ y + u)).mp hn1
          exact_mod_cast hle.trans hN
      _ = ∑ r ∈ Finset.Icc 1 N,
            ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + u⌋₊, muR r * (if r ^ 2 ∣ n then (1 : ℝ) else 0) :=
          sum_comm
      _ = ∑ r ∈ Finset.Icc 1 N,
            muR r * ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ)) := by
          apply sum_congr rfl
          intro r hr
          rw [← mul_sum]
          have hrpos : 0 < r ^ 2 := pow_pos (mem_Icc.mp hr).1 2
          have hc := real_count_div hrpos hy hu
          simpa only [Nat.cast_pow] using congrArg (fun z => muR r * z) hc
  have hdiff_real : err u y - saw1 D u y - u * ((∑ r ∈ Finset.Icc 1 N, den r) - 6 / Real.pi ^ 2) =
      ∑ r ∈ Finset.Ioc D N,
        muR r * ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2) := by
    let term (r : ℕ) : ℝ :=
      muR r * ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)
    have hEq (k : ℕ) : Finset.Icc 1 k = Finset.Ioc 0 k := by
      ext; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have htot : (∑ r ∈ Finset.Icc 1 N, term r) =
        Sf9C2.mass u y - u * ∑ r ∈ Finset.Icc 1 N, den r := by
      rw [hmass, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro r _
      unfold term den
      ring
    have hsp : (∑ r ∈ Finset.Icc 1 N, term r) =
        saw1 D u y + ∑ r ∈ Finset.Ioc D N, term r := by
      rw [hEq N, ← sum_Ioc_consecutive term (Nat.zero_le D) hDN, ← hEq D]
      rfl
    have hpi : 6 * u / Real.pi ^ 2 = u * (6 / Real.pi ^ 2) := by ring
    change err u y - saw1 D u y - u * ((∑ r ∈ Finset.Icc 1 N, den r) - 6 / Real.pi ^ 2) =
      ∑ r ∈ Finset.Ioc D N, term r
    unfold err
    linarith
  rw [hdiff_real, Complex.ofReal_sum]
  unfold big
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by
    have : 0 < r := (Nat.zero_le D).trans_lt (mem_Ioc.mp hr).1
    positivity
  rw [saw_eq (div_nonneg (by linarith) hrpos.le), saw_eq (div_nonneg hy hrpos.le)]
  have hi1 : ((⌊(y + u) / (r : ℝ) ^ 2⌋₊ : ℕ) : ℝ) = ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor (div_nonneg (by linarith) hrpos.le)
  have hi2 : ((⌊y / (r : ℝ) ^ 2⌋₊ : ℕ) : ℝ) = ((⌊y / (r : ℝ) ^ 2⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor (div_nonneg hy hrpos.le)
  rw [hi1, hi2]
  push_cast
  ring

private lemma saw1_measurable (D : ℕ) (u : ℝ) : Measurable (saw1 D u) := by
  unfold saw1
  apply Finset.measurable_fun_sum
  intro r _
  have hm1 : Measurable (fun y : ℝ => (⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))
  have hm2 : Measurable (fun y : ℝ => (⌊y / (r : ℝ) ^ 2⌋ : ℝ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const _))
  exact measurable_const.mul ((hm1.sub hm2).sub measurable_const)

private lemma saw1_bound (D : ℕ) {u : ℝ} (hu : 0 ≤ u) (y : ℝ) :
    |saw1 D u y| ≤ (D : ℝ) * (2 * u + 2) := by
  unfold saw1
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    ∑ r ∈ Finset.Icc 1 D,
        |muR r * ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)|
      ≤ ∑ _r ∈ Finset.Icc 1 D, (2 * u + 2) := by
        apply sum_le_sum
        intro r hr
        have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
          nlinarith
        have hdiv : u / (r : ℝ) ^ 2 ≤ u := div_le_self hu hr1
        have h1 := Int.floor_le ((y + u) / (r : ℝ) ^ 2)
        have h2 := Int.lt_floor_add_one ((y + u) / (r : ℝ) ^ 2)
        have h3 := Int.floor_le (y / (r : ℝ) ^ 2)
        have h4 := Int.lt_floor_add_one (y / (r : ℝ) ^ 2)
        have hsub : |(⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2| ≤
            2 * u + 2 := by
          have ha : (y + u) / (r : ℝ) ^ 2 - y / (r : ℝ) ^ 2 = u / (r : ℝ) ^ 2 := by ring
          rw [abs_le]
          constructor <;> linarith
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (muAbs r)).trans hsub
    _ = (D : ℝ) * (2 * u + 2) := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

private lemma err_sub_saw1_sq_int {Y u : ℝ} (hY : 2 ≤ Y) (hu : 0 < u) (D : ℕ) :
    IntegrableOn (fun y => (err u y - saw1 D u y) ^ 2) (Set.Icc Y (2 * Y)) := by
  have he : IntegrableOn (fun y => err u y ^ 2) (Set.Icc Y (2 * Y)) := errInt hY hu
  have hs_meas : Measurable (saw1 D u) := saw1_measurable D u
  have hs_sq : IntegrableOn (fun y => saw1 D u y ^ 2) (Set.Icc Y (2 * Y)) := by
    apply IntegrableOn.of_bound (by simp) (hs_meas.pow_const 2).aestronglyMeasurable
      (((D : ℝ) * (2 * u + 2)) ^ 2)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (saw1_bound D hu.le y) 2
  have hmeas_err : Measurable (err u) := by
    have heq : err u = Sf9C2.error u 1 := by
      funext y; unfold err Sf9C2.error; simp
    rw [heq]
    exact Sf9C2.error_measurable u 1
  apply Integrable.mono' ((he.const_mul 2).add (hs_sq.const_mul 2))
    ((hmeas_err.sub hs_meas).pow_const 2).aestronglyMeasurable
  filter_upwards with y
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (err u y + saw1 D u y)]

private lemma cap_log_tight {Y : ℝ} (hY : 2 ≤ Y) :
    1 + Real.log (cap Y) ≤ 13 * Y ^ (10 / 100 : ℝ) := by
  have hy0 : 0 < Y := by linarith
  have hcap := cap_pos hY
  have h1 := Real.log_le_log (by positivity) (cap_hi hY)
  rw [Real.log_mul (by norm_num) hy0.ne'] at h1
  have h2 := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 10 / 100)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have h4 := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ Y) (by norm_num : (0 : ℝ) ≤ 10 / 100)
  linarith

private lemma rpow_neg_le_of_ge {x a p : ℝ} (hx : 0 < x) (ha : 0 < a) (hp : 0 < p)
    (h : (1 / a) ^ (1 / p) ≤ x) : x ^ (-p) ≤ a := by
  have hpow : 1 / a ≤ x ^ p := by
    calc 1 / a = ((1 / a) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ x ^ p := Real.rpow_le_rpow (by positivity) h hp.le
  rw [Real.rpow_neg hx.le, ← one_div]
  calc 1 / x ^ p ≤ 1 / (1 / a) := div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
    _ = a := one_div_one_div a

private lemma scaleE_term1_le {η δ X H Y u : ℝ} {R₀ : ℕ} (hη : 0 < η)
    (hη_eq : 2 * η = δ / 200) (hX : 0 < X) (hH : 0 < H) (hY : 0 < Y) (hu : 1 ≤ u)
    (hYX : Y ≤ X) (huH : u ≤ H) (hHlo : X ^ δ ≤ H)
    (hRlt : H ^ (51 / 100 : ℝ) < (R₀ : ℝ) + 1) :
    Y ^ 2 * (growthE η (Y / u) / (Y / u) ^ 2) * ((Y / u) / ((R₀ : ℝ) + 1)) ≤
      Y * Real.sqrt H * X ^ (-(δ / 200)) := by
  have hu0 : 0 < u := by linarith
  have hYu_le_X : Y / u ≤ X := (div_le_self hY.le hu).trans hYX
  have hgr : growthE η (Y / u) ≤ X ^ (2 * η) :=
    Real.rpow_le_rpow (by positivity) hYu_le_X (by positivity)
  have hHfrac : H / H ^ (51 / 100 : ℝ) = Real.sqrt H * H ^ (-(1 / 100 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hH,
      show (1 / 2 : ℝ) + -(1 / 100 : ℝ) = 1 - 51 / 100 by norm_num,
      Real.rpow_sub hH, Real.rpow_one]
  have hHdec : H ^ (-(1 / 100 : ℝ)) ≤ X ^ (-(δ / 100)) := by
    calc H ^ (-(1 / 100 : ℝ)) ≤ (X ^ δ) ^ (-(1 / 100 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX δ) hHlo (by norm_num)
      _ = X ^ (-(δ / 100)) := by rw [← Real.rpow_mul hX.le]; congr 1; ring
  have hXcomb : X ^ (2 * η) * X ^ (-(δ / 100)) = X ^ (-(δ / 200)) := by
    rw [← Real.rpow_add hX]
    congr 1
    linarith
  have hrew : Y ^ 2 * (growthE η (Y / u) / (Y / u) ^ 2) * ((Y / u) / ((R₀ : ℝ) + 1)) =
      Y * (growthE η (Y / u) * (u / ((R₀ : ℝ) + 1))) := by
    have hYne : Y ≠ 0 := hY.ne'
    have hune : u ≠ 0 := hu0.ne'
    have hRne : (R₀ : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hrew]
  calc
    Y * (growthE η (Y / u) * (u / ((R₀ : ℝ) + 1)))
      ≤ Y * (X ^ (2 * η) * (H / H ^ (51 / 100 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hY.le
        apply mul_le_mul hgr _ (by positivity) (by positivity)
        exact div_le_div₀ hH.le huH (by positivity) hRlt.le
    _ = Y * Real.sqrt H * (X ^ (2 * η) * H ^ (-(1 / 100 : ℝ))) := by rw [hHfrac]; ring
    _ ≤ Y * Real.sqrt H * (X ^ (2 * η) * X ^ (-(δ / 100))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hHdec (by positivity)
    _ = Y * Real.sqrt H * X ^ (-(δ / 200)) := by rw [hXcomb]

private lemma scaleE_term2_le {η Y u H : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 100)
    (hY2 : 2 ≤ Y) (hu1 : 1 ≤ u) (huY6 : u ≤ Y ^ (6 / 11 : ℝ)) (huH : u ≤ H) :
    Y ^ 2 * (growthE η (Y / u) / (Y / u) ^ 2) * (1 + Real.log (cap Y)) ≤
      13 * (Y * Real.sqrt H * Y ^ (-(17 / 275 : ℝ))) := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hu0 : 0 < u := by linarith
  have hgr : growthE η (Y / u) ≤ Y ^ (2 / 100 : ℝ) := by
    unfold growthE
    exact (Real.rpow_le_rpow (by positivity) (div_le_self hY0.le hu1) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  have hu2 : u ^ 2 = u ^ (3 / 2 : ℝ) * Real.sqrt u := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu0,
      show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hu32 : u ^ (3 / 2 : ℝ) ≤ Y ^ (9 / 11 : ℝ) := by
    calc u ^ (3 / 2 : ℝ) ≤ (Y ^ (6 / 11 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hu0.le huY6 (by norm_num)
      _ = Y ^ ((6 / 11 : ℝ) * (3 / 2 : ℝ)) := (Real.rpow_mul hY0.le _ _).symm
      _ = Y ^ (9 / 11 : ℝ) := by norm_num
  have hYexp : Y ^ (9 / 11 : ℝ) * Y ^ (12 / 100 : ℝ) = Y * Y ^ (-(17 / 275 : ℝ)) := by
    rw [← Real.rpow_add hY0, show (9 / 11 : ℝ) + 12 / 100 = 1 + -(17 / 275 : ℝ) by norm_num,
      Real.rpow_add hY0, Real.rpow_one]
  have hsq_u : Real.sqrt u ≤ Real.sqrt H := Real.sqrt_le_sqrt huH
  have hrew : Y ^ 2 * (growthE η (Y / u) / (Y / u) ^ 2) * (1 + Real.log (cap Y)) =
      u ^ 2 * growthE η (Y / u) * (1 + Real.log (cap Y)) := by
    have hYne : Y ≠ 0 := hY0.ne'
    have hune : u ≠ 0 := hu0.ne'
    field_simp
  rw [hrew]
  calc
    u ^ 2 * growthE η (Y / u) * (1 + Real.log (cap Y))
      ≤ u ^ 2 * Y ^ (2 / 100 : ℝ) * (13 * Y ^ (10 / 100 : ℝ)) := by
        have hlog := Real.log_natCast_nonneg (cap Y)
        have hgr0 : 0 ≤ growthE η (Y / u) := (growthE_pos (div_pos hY0 hu0)).le
        gcongr
        exact cap_log_tight hY2
    _ = 13 * (u ^ (3 / 2 : ℝ) * Y ^ (12 / 100 : ℝ) * Real.sqrt u) := by
        rw [hu2, show (12 / 100 : ℝ) = 2 / 100 + 10 / 100 by norm_num, Real.rpow_add hY0]
        ring
    _ ≤ 13 * (Y ^ (9 / 11 : ℝ) * Y ^ (12 / 100 : ℝ) * Real.sqrt H) := by
        gcongr
    _ = 13 * (Y * Real.sqrt H * Y ^ (-(17 / 275 : ℝ))) := by
        rw [hYexp]; ring

private lemma real_rem_Y_int {Y u : ℝ} {R₀ : ℕ} (hY2 : 2 ≤ Y) (hu0 : 0 < u) (huY : u ≤ Y)
    (hR₀ : R₀ ≤ cap Y) :
    (∫ y in Set.Icc Y (2 * Y), (err u y - saw1 R₀ u y) ^ 2) ≤
      2 * (∫ y in Set.Icc Y (2 * Y), ‖big R₀ (cap Y) (y + u) - big R₀ (cap Y) y‖ ^ 2) + 2 * Y := by
  have hY0 : 0 < Y := by linarith
  have hpt : ∀ y ∈ Set.Icc Y (2 * Y),
      (err u y - saw1 R₀ u y) ^ 2 ≤
        2 * ‖big R₀ (cap Y) (y + u) - big R₀ (cap Y) y‖ ^ 2 + 2 := by
    intro y hy
    have hy_nn : 0 ≤ y := by linarith [hy.1]
    have hNsq : y + u ≤ (cap Y : ℝ) ^ 2 := by linarith [cap_sq hY2, hy.2]
    have hsp := real_split_err hy_nn hu0.le hNsq hR₀
    have hden : |u * ((∑ r ∈ Finset.Icc 1 (cap Y), den r) - 6 / Real.pi ^ 2)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hu0.le]
      apply (mul_le_mul_of_nonneg_left (den_tail (cap Y)) hu0.le).trans
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith [cap_lo hY2]
    set a := err u y - saw1 R₀ u y - u * ((∑ r ∈ Finset.Icc 1 (cap Y), den r) - 6 / Real.pi ^ 2)
    set b := u * ((∑ r ∈ Finset.Icc 1 (cap Y), den r) - 6 / Real.pi ^ 2)
    have ha2 : a ^ 2 = ‖big R₀ (cap Y) (y + u) - big R₀ (cap Y) y‖ ^ 2 := by
      rw [← hsp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hb2 : b ^ 2 ≤ 1 := by have := abs_le.mp hden; nlinarith
    have hab : err u y - saw1 R₀ u y = a + b := by unfold a b; ring
    rw [hab, ← ha2]
    nlinarith [sq_nonneg (a - b)]
  have hint_l := err_sub_saw1_sq_int hY2 hu0 R₀
  have hint_b : IntegrableOn (fun y => ‖big R₀ (cap Y) (y + u) - big R₀ (cap Y) y‖ ^ 2)
      (Set.Icc Y (2 * Y)) := big_int R₀ (cap Y) Y u
  have hint_c : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Set.Icc Y (2 * Y)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint_rhs : IntegrableOn (fun y =>
      2 * ‖big R₀ (cap Y) (y + u) - big R₀ (cap Y) y‖ ^ 2 + 2) (Set.Icc Y (2 * Y)) :=
    (hint_b.const_mul 2).add hint_c
  apply (setIntegral_mono_on hint_l hint_rhs measurableSet_Icc hpt).trans
  rw [integral_add (hint_b.const_mul 2) hint_c, integral_const_mul, setIntegral_const,
    Real.volume_real_Icc, max_eq_left (by linarith only [hY0]), smul_eq_mul,
    show 2 * Y - Y = Y by ring]
  linarith only []

private lemma real_rem_rescale {d : ℕ} {X H : ℝ} (hd : 1 ≤ d) (hX : 0 < X) :
    (∫ x in Set.Icc X (2 * X), (E_fn d H x - S_fn d H x) ^ 2) =
      (d : ℝ) * (∫ y in Set.Icc (X / (d : ℝ)) (2 * (X / (d : ℝ))),
        (err (H / (d : ℝ)) y - saw1 ⌊H ^ (51 / 100 : ℝ)⌋₊ (H / (d : ℝ)) y) ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let g (y : ℝ) := (err (H / (d : ℝ)) y - saw1 ⌊H ^ (51 / 100 : ℝ)⌋₊ (H / (d : ℝ)) y) ^ 2
  have heq_fun : ∀ x, (E_fn d H x - S_fn d H x) ^ 2 = g (x / (d : ℝ)) := by
    intro x
    unfold g E_fn S_fn err Sf9C2.mass saw1 muR
    congr 1
    have h1 : (x + H) / (d : ℝ) = x / (d : ℝ) + H / (d : ℝ) := add_div x H (d : ℝ)
    have h2 : 6 * H / (Real.pi ^ 2 * (d : ℝ)) = 6 * (H / (d : ℝ)) / Real.pi ^ 2 := by ring
    rw [h1, h2]
    congr 1
    apply sum_congr rfl
    intro r _
    dsimp only
    have h3 : (x + H) / ((d : ℝ) * (r : ℝ) ^ 2) = (x / (d : ℝ) + H / (d : ℝ)) / (r : ℝ) ^ 2 := by
      rw [← add_div, div_div]
    have h4 : x / ((d : ℝ) * (r : ℝ) ^ 2) = (x / (d : ℝ)) / (r : ℝ) ^ 2 := by rw [div_div]
    have h5 : H / ((d : ℝ) * (r : ℝ) ^ 2) = (H / (d : ℝ)) / (r : ℝ) ^ 2 := by rw [div_div]
    rw [h3, h4, h5]
  simp_rw [heq_fun]
  have hY0 : 0 < X / (d : ℝ) := div_pos hX hd_pos
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show X ≤ 2 * X by linarith),
    ← intervalIntegral.integral_of_le (show X / (d : ℝ) ≤ 2 * (X / (d : ℝ)) by linarith),
    intervalIntegral.integral_comp_div g hd_pos.ne', smul_eq_mul,
    show 2 * (X / (d : ℝ)) = 2 * X / (d : ℝ) by ring]

private lemma real_rem_L2_bound (rh : RiemannHypothesis) {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ < 3 / 11) {η1 : ℝ} (hη1 : 0 < η1) :
    ∃ U : ℝ, 2 ≤ U ∧ ∀ X H : ℝ, U ≤ X → X ^ δ ≤ H → H ≤ X ^ (6 / 11 - δ) →
      (∫ x in Set.Icc X (2 * X), (E_fn d H x - S_fn d H x) ^ 2) ≤ η1 * X * Real.sqrt H := by
  let η : ℝ := δ / 400
  have hη : 0 < η := by unfold η; positivity
  have hη_le : η ≤ 1 / 100 := by unfold η; linarith
  obtain ⟨C, hc, hz⟩ := zeta_inputE rh hη
  obtain ⟨B, hb, hm⟩ := mv_input
  let K : ℝ := 2 * (10 * (9 * 5 * (27 * C ^ 2 * B))) + 2
  have hK : 0 < K := by unfold K; positivity
  let M : ℝ := 15 * K
  have hM : 0 < M := by unfold M; positivity
  let α : ℝ := η1 / (3 * M)
  have hα : 0 < α := by unfold α; positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let U1 : ℝ := max (2 * (d : ℝ)) ((d : ℝ) ^ 2)
  let U2 : ℝ := max ((d : ℝ) ^ (1 / δ)) ((1 / α) ^ (1 / (δ / 200)))
  let U3 : ℝ := max ((d : ℝ) * (1 / α) ^ (1 / (17 / 275 : ℝ))) ((1 / α) ^ (1 / (δ / 2)))
  let U : ℝ := max 2 (max U1 (max U2 U3))
  refine ⟨U, le_max_left _ _, ?_⟩
  intro X H hX hHlo hHhi
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hXU1 : U1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXU2 : U2 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXU3 : U3 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  let Y : ℝ := X / (d : ℝ)
  let u : ℝ := H / (d : ℝ)
  let R₀ : ℕ := ⌊H ^ (51 / 100 : ℝ)⌋₊
  have hY2 : 2 ≤ Y := by
    unfold Y; rw [le_div_iff₀ hd_pos]; exact (le_max_left _ _).trans hXU1
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hu1 : 1 ≤ u := by
    unfold u; rw [le_div_iff₀ hd_pos, one_mul]
    have hdX : (d : ℝ) ^ (1 / δ) ≤ X := (le_max_left _ _).trans hXU2
    have hpow : (d : ℝ) ≤ X ^ δ := by
      calc (d : ℝ) = ((d : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul hd_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ X ^ δ := Real.rpow_le_rpow (by positivity) hdX hδ.le
    exact hpow.trans hHlo
  have hu0 : 0 < u := by linarith
  have hH1 : 1 ≤ H := by
    have : (d : ℝ) ≤ H := by have := (le_div_iff₀ hd_pos).mp hu1; linarith
    linarith
  have hH0 : 0 < H := by linarith
  have hH6 : H ≤ X ^ (6 / 11 : ℝ) :=
    hHhi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have huY6 : u ≤ Y ^ (6 / 11 : ℝ) := by
    unfold u Y; rw [Real.div_rpow hX0.le hd_pos.le]
    exact div_le_div₀ (by positivity) hH6 (by positivity)
      (Real.rpow_le_self_of_one_le hd_ge1 (by norm_num))
  have huY : u ≤ Y :=
    huY6.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans_eq (Real.rpow_one Y))
  have hR₀_le_cap : R₀ ≤ cap Y := by
    apply Nat.cast_le (α := ℝ) |>.mp
    have h1 : (R₀ : ℝ) ≤ H ^ (51 / 100 : ℝ) := Nat.floor_le (by positivity)
    have h2 : H ^ (51 / 100 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
      calc H ^ (51 / 100 : ℝ) ≤ (X ^ (6 / 11 : ℝ)) ^ (51 / 100 : ℝ) :=
            Real.rpow_le_rpow hH0.le hH6 (by norm_num)
        _ = X ^ ((6 / 11 : ℝ) * (51 / 100 : ℝ)) := (Real.rpow_mul hX0.le _ _).symm
        _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h3 : X ^ (1 / 2 : ℝ) ≤ Y := by
      unfold Y; rw [le_div_iff₀ hd_pos]
      have hd2 : (d : ℝ) ^ 2 ≤ X := (le_max_right _ _).trans hXU1
      have hdsq : (d : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        calc (d : ℝ) = ((d : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
          _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hd2 (by norm_num)
      calc X ^ (1 / 2 : ℝ) * (d : ℝ) ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hdsq (by positivity)
        _ = X := by rw [← Real.rpow_add hX0]; norm_num
    exact h1.trans (h2.trans (h3.trans (by linarith [cap_lo hY2])))
  rw [real_rem_rescale hd hX0]
  have hint_le : (∫ y in Set.Icc Y (2 * Y), (err u y - saw1 R₀ u y) ^ 2) ≤
      2 * (∫ y in Set.Icc Y (2 * Y), ‖big R₀ (cap Y) (y + u) - big R₀ (cap Y) y‖ ^ 2) + 2 * Y :=
    real_rem_Y_int hY2 hu0 huY hR₀_le_cap
  have hbig := big_window_boundE hη hη_le hc hz hb hm (D := R₀) hY2 hu1 huY
  have hterm1 := scaleE_term1_le hη (by unfold η; ring) hX0 hH0 hY0 hu1
    (div_le_self hX0.le hd_ge1) (div_le_self hH0.le hd_ge1) hHlo (Nat.lt_floor_add_one _)
  have hterm2 := scaleE_term2_le hη hη_le hY2 hu1 huY6 (div_le_self hH0.le hd_ge1)
  have hscale_tot : Y ^ 2 * scaleE η R₀ (cap Y) (Y / u) ≤
      Y * Real.sqrt H * X ^ (-(δ / 200)) + 13 * (Y * Real.sqrt H * Y ^ (-(17 / 275 : ℝ))) := by
    unfold scaleE mvScale
    rw [← mul_assoc, mul_add]
    exact add_le_add hterm1 hterm2
  have hconst_dec : Y ≤ Y * Real.sqrt H * X ^ (-(δ / 2)) := by
    have hHsq : X ^ (δ / 2) ≤ Real.sqrt H := by
      rw [Real.sqrt_eq_rpow]
      calc X ^ (δ / 2) = (X ^ δ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ H ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hHlo (by norm_num)
    have h1 : 1 ≤ Real.sqrt H * X ^ (-(δ / 2)) := by
      rw [Real.rpow_neg hX0.le]
      have hpos : 0 < X ^ (δ / 2) := Real.rpow_pos_of_pos hX0 _
      calc (1 : ℝ) = X ^ (δ / 2) * (X ^ (δ / 2))⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
        _ ≤ Real.sqrt H * (X ^ (δ / 2))⁻¹ := mul_le_mul_of_nonneg_right hHsq (by positivity)
    calc Y = Y * 1 := (mul_one Y).symm
      _ ≤ Y * (Real.sqrt H * X ^ (-(δ / 2))) := mul_le_mul_of_nonneg_left h1 hY0.le
      _ = Y * Real.sqrt H * X ^ (-(δ / 2)) := by ring
  have hdec1 : X ^ (-(δ / 200)) ≤ α :=
    rpow_neg_le_of_ge hX0 hα (by positivity) ((le_max_right _ _).trans hXU2)
  have hdec2 : Y ^ (-(17 / 275 : ℝ)) ≤ α := by
    apply rpow_neg_le_of_ge hY0 hα (by norm_num)
    unfold Y; rw [le_div_iff₀ hd_pos]
    have := (le_max_left _ _).trans hXU3
    linarith
  have hdec3 : X ^ (-(δ / 2)) ≤ α :=
    rpow_neg_le_of_ge hX0 hα (by positivity) ((le_max_right _ _).trans hXU3)
  have hY_tot : (∫ y in Set.Icc Y (2 * Y), (err u y - saw1 R₀ u y) ^ 2) ≤
      η1 * Y * Real.sqrt H := by
    have h1 : (∫ y in Set.Icc Y (2 * Y), (err u y - saw1 R₀ u y) ^ 2) ≤
        K * (Y * Real.sqrt H * X ^ (-(δ / 200)) +
          13 * (Y * Real.sqrt H * Y ^ (-(17 / 275 : ℝ))) +
          Y * Real.sqrt H * X ^ (-(δ / 2))) := by
      have hK_big : 2 * (10 * (9 * 5 * (27 * C ^ 2 * B))) ≤ K := by unfold K; linarith
      have hK2 : (2 : ℝ) ≤ K := by
        unfold K
        linarith only [show (0 : ℝ) ≤ 2 * (10 * (9 * 5 * (27 * C ^ 2 * B))) by positivity]
      have hsc_nn : 0 ≤ Y ^ 2 * scaleE η R₀ (cap Y) (Y / u) :=
        mul_nonneg (sq_nonneg _) (scaleE_ge η R₀ (cap Y) (div_pos hY0 hu0))
      have hb2 := mul_le_mul_of_nonneg_left hbig (by norm_num : (0 : ℝ) ≤ 2)
      have hb3 : 2 * (10 * (9 * 5 * (27 * C ^ 2 * B)) * (Y ^ 2 * scaleE η R₀ (cap Y) (Y / u))) ≤
          K * (Y * Real.sqrt H * X ^ (-(δ / 200)) +
            13 * (Y * Real.sqrt H * Y ^ (-(17 / 275 : ℝ)))) := by
        rw [← mul_assoc]
        exact mul_le_mul hK_big hscale_tot hsc_nn hK.le
      have hc2 : 2 * Y ≤ K * (Y * Real.sqrt H * X ^ (-(δ / 2))) :=
        mul_le_mul hK2 hconst_dec hY0.le hK.le
      linarith
    have hYsq_nn : 0 ≤ Y * Real.sqrt H := by positivity
    have hbracket : X ^ (-(δ / 200)) + 13 * Y ^ (-(17 / 275 : ℝ)) + X ^ (-(δ / 2)) ≤ 15 * α := by
      linarith
    have hcoef : K * (15 * α) ≤ η1 := by
      have heq : K * (15 * α) = η1 / 3 := by
        unfold α M
        have hKne : K ≠ 0 := hK.ne'
        field_simp
      linarith
    calc
      (∫ y in Set.Icc Y (2 * Y), (err u y - saw1 R₀ u y) ^ 2)
        ≤ K * (X ^ (-(δ / 200)) + 13 * Y ^ (-(17 / 275 : ℝ)) + X ^ (-(δ / 2))) *
            (Y * Real.sqrt H) := by linarith
      _ ≤ K * (15 * α) * (Y * Real.sqrt H) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbracket hK.le) hYsq_nn
      _ ≤ η1 * (Y * Real.sqrt H) := mul_le_mul_of_nonneg_right hcoef hYsq_nn
      _ = η1 * Y * Real.sqrt H := by ring
  calc
    (d : ℝ) * (∫ y in Set.Icc Y (2 * Y), (err u y - saw1 R₀ u y) ^ 2)
      ≤ (d : ℝ) * (η1 * Y * Real.sqrt H) := mul_le_mul_of_nonneg_left hY_tot hd_pos.le
    _ = η1 * X * Real.sqrt H := by
        unfold Y
        have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
        field_simp

/-! ### Section 3: Elementary J-kernel sum upper bound and tail bound -/

def J_fn (A B : ℕ) (H : ℝ) : ℝ :=
  let g : ℝ := Nat.gcd A B
  let t := Int.fract (H / g)
  g ^ 2 / ((A : ℝ) * B) * t * (1 - t)

private lemma J_nonneg (A B : ℕ) (H : ℝ) : 0 ≤ J_fn A B H := by
  unfold J_fn
  dsimp only
  have h1 : 0 ≤ Int.fract (H / (Nat.gcd A B : ℝ)) := Int.fract_nonneg _
  have h2 : 0 ≤ 1 - Int.fract (H / (Nat.gcd A B : ℝ)) := by
    linarith [Int.fract_lt_one (H / (Nat.gcd A B : ℝ))]
  positivity

private lemma triple_prod_sum (A B C : Finset ℕ) (f g h : ℕ → ℝ) :
    (∑ t ∈ (A ×ˢ B) ×ˢ C, f t.1.1 * g t.1.2 * h t.2) =
      (∑ a ∈ A, f a) * (∑ b ∈ B, g b) * (∑ c ∈ C, h c) := by
  rw [Finset.sum_product, Finset.sum_product]
  dsimp only
  calc
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a * g b * h c
      = ∑ a ∈ A, ∑ b ∈ B, (f a * g b) * ∑ c ∈ C, h c := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ a ∈ A, (∑ b ∈ B, f a * g b) * ∑ c ∈ C, h c := by
        refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ a ∈ A, (f a * ∑ b ∈ B, g b) * ∑ c ∈ C, h c := by
        refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
    _ = (∑ a ∈ A, f a * ∑ b ∈ B, g b) * ∑ c ∈ C, h c := (Finset.sum_mul _ _ _).symm
    _ = (∑ a ∈ A, f a) * (∑ b ∈ B, g b) * ∑ c ∈ C, h c := by rw [← Finset.sum_mul]

private lemma sum_union_le_nonneg {α : Type} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg hf
  linarith

private lemma gcd_mul_sq_le {d e r' s' : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hco : Nat.Coprime r' s') :
    Nat.gcd (d * r' ^ 2) (e * s' ^ 2) ≤ d * e := by
  set g0 := Nat.gcd (d * r' ^ 2) (e * s' ^ 2)
  set a := Nat.gcd g0 (s' ^ 2)
  have hco2 : Nat.Coprime (r' ^ 2) (s' ^ 2) := hco.pow 2 2
  have ha_dvd_g0 : a ∣ g0 := Nat.gcd_dvd_left _ _
  have ha_dvd_s2 : a ∣ s' ^ 2 := Nat.gcd_dvd_right _ _
  have ha_dvd_d : a ∣ d := by
    have ha_dr : a ∣ d * r' ^ 2 := ha_dvd_g0.trans (Nat.gcd_dvd_left _ _)
    have ha_co_r : Nat.Coprime a (r' ^ 2) := hco2.symm.coprime_dvd_left ha_dvd_s2
    exact ha_co_r.dvd_of_dvd_mul_right ha_dr
  by_cases ha0 : a = 0
  · have hg0 : g0 = 0 := Nat.eq_zero_of_gcd_eq_zero_left ha0
    rw [hg0]
    exact Nat.zero_le _
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  have hga_dvd_e : g0 / a ∣ e := by
    have hco_div : Nat.Coprime (g0 / a) (s' ^ 2 / a) := Nat.coprime_div_gcd_div_gcd ha_pos
    have hdvd_mul : g0 / a ∣ e * (s' ^ 2 / a) := by
      have hg_es : g0 ∣ e * s' ^ 2 := Nat.gcd_dvd_right _ _
      obtain ⟨k, hk⟩ := hg_es
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left ha_pos
      calc
        a * (e * (s' ^ 2 / a)) = e * (a * (s' ^ 2 / a)) := by ring
        _ = e * s' ^ 2 := by rw [Nat.mul_div_cancel' ha_dvd_s2]
        _ = g0 * k := hk
        _ = a * (g0 / a) * k := by rw [Nat.mul_div_cancel' ha_dvd_g0]
        _ = a * (g0 / a * k) := by ring
    exact hco_div.dvd_of_dvd_mul_right hdvd_mul
  have hg0_dvd : g0 ∣ d * e := by
    rw [← Nat.mul_div_cancel' ha_dvd_g0]
    exact mul_dvd_mul ha_dvd_d hga_dvd_e
  exact Nat.le_of_dvd (Nat.mul_pos hd he) hg0_dvd

private lemma J_le_min {d e r s : ℕ} {H : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hH : 0 < H) :
    let u := Nat.gcd r s
    let r' := r / u
    let s' := s / u
    J_fn (d * r ^ 2) (e * s ^ 2) H ≤
      ((d : ℝ) * e * min 1 (H / (u : ℝ) ^ 2)) * (1 / (r' : ℝ) ^ 2) * (1 / (s' : ℝ) ^ 2) := by
  intro u r' s'
  have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left s hr
  have hr_eq : r = u * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)).symm
  have hs_eq : s = u * s' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)).symm
  have hco : Nat.Coprime r' s' := Nat.coprime_div_gcd_div_gcd hu_pos
  have hr'_pos : 0 < r' := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_left r s)) hu_pos
  have hs'_pos : 0 < s' := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right r s)) hu_pos
  have hg_le : (Nat.gcd (d * r ^ 2) (e * s ^ 2) : ℝ) ≤ (d : ℝ) * e * (u : ℝ) ^ 2 := by
    have hnat : Nat.gcd (d * r ^ 2) (e * s ^ 2) ≤ d * e * u ^ 2 := by
      have h1 : d * r ^ 2 = u ^ 2 * (d * r' ^ 2) := by rw [hr_eq]; ring
      have h2 : e * s ^ 2 = u ^ 2 * (e * s' ^ 2) := by rw [hs_eq]; ring
      rw [h1, h2, Nat.gcd_mul_left, mul_comm (u ^ 2)]
      exact Nat.mul_le_mul_right _ (gcd_mul_sq_le hd he hco)
    exact_mod_cast hnat
  have hg_pos : (0 : ℝ) < (Nat.gcd (d * r ^ 2) (e * s ^ 2) : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left (e * s ^ 2) (Nat.mul_pos hd (pow_pos hr 2))
  have hAB : (((d * r ^ 2 : ℕ) : ℝ) * ((e * s ^ 2 : ℕ) : ℝ)) =
      (d : ℝ) * e * (u : ℝ) ^ 4 * (r' : ℝ) ^ 2 * (s' : ℝ) ^ 2 := by
    have h1 : r = u * r' := hr_eq
    have h2 : s = u * s' := hs_eq
    rw [h1, h2]; push_cast; ring
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have he_ge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hde_ge1 : (1 : ℝ) ≤ (d : ℝ) * e := by nlinarith
  set g : ℝ := (Nat.gcd (d * r ^ 2) (e * s ^ 2) : ℝ)
  set t : ℝ := Int.fract (H / g)
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t ≤ 1 := (Int.fract_lt_one _).le
  have ht_le_Hg : t ≤ H / g := by
    unfold t Int.fract
    have hfl : (0 : ℝ) ≤ (⌊H / g⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hH.le hg_pos.le)
    linarith
  have hprod_le1 : t * (1 - t) ≤ 1 := by nlinarith
  have hprod_le_Hg : t * (1 - t) ≤ H / g := by nlinarith
  have hrhs : ((d : ℝ) * e * min 1 (H / (u : ℝ) ^ 2)) * (1 / (r' : ℝ) ^ 2) * (1 / (s' : ℝ) ^ 2) =
      min (((d : ℝ) * e * 1) * (1 / (r' : ℝ) ^ 2) * (1 / (s' : ℝ) ^ 2))
        (((d : ℝ) * e * (H / (u : ℝ) ^ 2)) * (1 / (r' : ℝ) ^ 2) * (1 / (s' : ℝ) ^ 2)) := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (d : ℝ) * e),
      min_mul_of_nonneg _ _ (by positivity : 0 ≤ (1 : ℝ) / (r' : ℝ) ^ 2),
      min_mul_of_nonneg _ _ (by positivity : 0 ≤ (1 : ℝ) / (s' : ℝ) ^ 2)]
  rw [hrhs]
  unfold J_fn
  dsimp only
  change g ^ 2 / (((d * r ^ 2 : ℕ) : ℝ) * ((e * s ^ 2 : ℕ) : ℝ)) * t * (1 - t) ≤ _
  rw [mul_assoc, hAB]
  apply le_min
  · calc
      g ^ 2 / ((d : ℝ) * e * (u : ℝ) ^ 4 * (r' : ℝ) ^ 2 * (s' : ℝ) ^ 2) * (t * (1 - t))
        ≤ ((d : ℝ) * e * (u : ℝ) ^ 2) ^ 2 /
            ((d : ℝ) * e * (u : ℝ) ^ 4 * (r' : ℝ) ^ 2 * (s' : ℝ) ^ 2) * 1 := by
          apply mul_le_mul _ hprod_le1 (by nlinarith) (by positivity)
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hg_pos.le hg_le 2) (by positivity)
      _ = ((d : ℝ) * e * 1) * (1 / (r' : ℝ) ^ 2) * (1 / (s' : ℝ) ^ 2) := by
          have : (d : ℝ) ≠ 0 := by positivity
          have : (e : ℝ) ≠ 0 := by positivity
          have : (u : ℝ) ≠ 0 := by positivity
          have : (r' : ℝ) ≠ 0 := by positivity
          have : (s' : ℝ) ≠ 0 := by positivity
          field_simp
  · calc
      g ^ 2 / ((d : ℝ) * e * (u : ℝ) ^ 4 * (r' : ℝ) ^ 2 * (s' : ℝ) ^ 2) * (t * (1 - t))
        ≤ g ^ 2 / ((d : ℝ) * e * (u : ℝ) ^ 4 * (r' : ℝ) ^ 2 * (s' : ℝ) ^ 2) * (H / g) :=
          mul_le_mul_of_nonneg_left hprod_le_Hg (by positivity)
      _ = g * H / ((d : ℝ) * e * (u : ℝ) ^ 4 * (r' : ℝ) ^ 2 * (s' : ℝ) ^ 2) := by
          field_simp
      _ ≤ ((d : ℝ) * e * (u : ℝ) ^ 2) * H /
            ((d : ℝ) * e * (u : ℝ) ^ 4 * (r' : ℝ) ^ 2 * (s' : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg_le hH.le) (by positivity)
      _ = H / ((u : ℝ) ^ 2 * (r' : ℝ) ^ 2 * (s' : ℝ) ^ 2) := by
          have : (d : ℝ) ≠ 0 := by positivity
          have : (e : ℝ) ≠ 0 := by positivity
          have : (u : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ ((d : ℝ) * e * (H / (u : ℝ) ^ 2)) * (1 / (r' : ℝ) ^ 2) * (1 / (s' : ℝ) ^ 2) := by
          have hrew : ((d : ℝ) * e * (H / (u : ℝ) ^ 2)) * (1 / (r' : ℝ) ^ 2) * (1 / (s' : ℝ) ^ 2) =
              ((d : ℝ) * e) * (H / ((u : ℝ) ^ 2 * (r' : ℝ) ^ 2 * (s' : ℝ) ^ 2)) := by ring
          rw [hrew]
          exact le_mul_of_one_le_left (by positivity) hde_ge1

private lemma sum_min_one_div_sq (N : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    (∑ u ∈ Finset.Icc 1 N, min (1 : ℝ) (H / (u : ℝ) ^ 2)) ≤ 3 * Real.sqrt H := by
  let M := ⌊Real.sqrt H⌋₊
  have hM_le : (M : ℝ) ≤ Real.sqrt H := Nat.floor_le (Real.sqrt_nonneg H)
  have hM_gt : Real.sqrt H < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt H)
  have hsplit : Finset.Icc 1 N =
      (Finset.Icc 1 N).filter (fun u => u ≤ M) ∪ (Finset.Icc 1 N).filter (fun u => ¬u ≤ M) := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hsplit, sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  have hpart1 : (∑ u ∈ (Finset.Icc 1 N).filter (fun u => u ≤ M), min (1 : ℝ) (H / (u : ℝ) ^ 2)) ≤
      Real.sqrt H := by
    calc
      _ ≤ ∑ _u ∈ (Finset.Icc 1 N).filter (fun u => u ≤ M), (1 : ℝ) :=
          sum_le_sum fun _ _ => min_le_left _ _
      _ ≤ ∑ _u ∈ Finset.Icc 1 M, (1 : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro u hu
            obtain ⟨hu1, huM⟩ := mem_filter.mp hu
            exact mem_Icc.mpr ⟨(mem_Icc.mp hu1).1, huM⟩
          · intro _ _ _; norm_num
      _ = (M : ℝ) := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ ≤ Real.sqrt H := hM_le
  have hpart2 : (∑ u ∈ (Finset.Icc 1 N).filter (fun u => ¬u ≤ M), min (1 : ℝ) (H / (u : ℝ) ^ 2)) ≤
      2 * Real.sqrt H := by
    calc
      _ ≤ ∑ u ∈ (Finset.Icc 1 N).filter (fun u => ¬u ≤ M), H / (u : ℝ) ^ 2 :=
          sum_le_sum fun _ _ => min_le_right _ _
      _ ≤ ∑ u ∈ Finset.Ioc M N, H / (u : ℝ) ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro u hu
            obtain ⟨hu1, huM⟩ := mem_filter.mp hu
            exact mem_Ioc.mpr ⟨not_le.mp huM, (mem_Icc.mp hu1).2⟩
          · intro _ _ _; positivity
      _ = H * ∑ u ∈ Finset.Ioc M N, (1 / (u : ℝ) ^ 2) := by
          rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
      _ ≤ H * (2 / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (recip_sq_tail M N) (by linarith)
      _ ≤ H * (2 / Real.sqrt H) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) hM_gt.le)
            (by linarith)
      _ = 2 * Real.sqrt H := by
          have hsq := Real.mul_self_sqrt (show 0 ≤ H by linarith)
          have hs0 : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
          field_simp; nlinarith
  linarith

private lemma J_sum_total_bound {d e N : ℕ} {H : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e) (hH : 1 ≤ H) :
    (∑ r ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N, J_fn (d * r ^ 2) (e * s ^ 2) H) ≤
      12 * (d : ℝ) * e * Real.sqrt H := by
  let S := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let T := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N
  let w (t : (ℕ × ℕ) × ℕ) : ℝ :=
    ((d : ℝ) * e * min 1 (H / (t.1.1 : ℝ) ^ 2)) * (1 / (t.1.2 : ℝ) ^ 2) * (1 / (t.2 : ℝ) ^ 2)
  let phi (p : ℕ × ℕ) : (ℕ × ℕ) × ℕ :=
    ((Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2), p.2 / Nat.gcd p.1 p.2)
  have hphi_inj : Set.InjOn phi S := by
    intro p1 _ p2 _ heq
    have h1 := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.1) heq
    have h2 := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.2) heq
    have h3 := congrArg (fun z : (ℕ × ℕ) × ℕ => z.2) heq
    dsimp only [phi] at h1 h2 h3
    ext
    · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p1.1 p1.2),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left p2.1 p2.2), h2, h1]
    · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p1.1 p1.2),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_right p2.1 p2.2), h3, h1]
  have hphi_mem : ∀ p ∈ S, phi p ∈ T := by
    intro p hp
    obtain ⟨hr, hs⟩ := mem_product.mp hp
    obtain ⟨hr1, hrN⟩ := mem_Icc.mp hr
    obtain ⟨hs1, hsN⟩ := mem_Icc.mp hs
    have hu : 1 ≤ Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hr1
    have huN : Nat.gcd p.1 p.2 ≤ N := (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left _ _)).trans hrN
    have hr'1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
      Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left _ _)) hu
    have hr'N : p.1 / Nat.gcd p.1 p.2 ≤ N := (Nat.div_le_self _ _).trans hrN
    have hs'1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
      Nat.div_pos (Nat.le_of_dvd hs1 (Nat.gcd_dvd_right _ _)) hu
    have hs'N : p.2 / Nat.gcd p.1 p.2 ≤ N := (Nat.div_le_self _ _).trans hsN
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu, huN⟩, mem_Icc.mpr ⟨hr'1, hr'N⟩⟩,
      mem_Icc.mpr ⟨hs'1, hs'N⟩⟩
  rw [← Finset.sum_product']
  calc
    ∑ p ∈ S, J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H
      ≤ ∑ p ∈ S, w (phi p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hr, hs⟩ := mem_product.mp hp
        exact J_le_min hd he (mem_Icc.mp hr).1 (mem_Icc.mp hs).1 (by linarith)
    _ = ∑ t ∈ S.image phi, w t := (sum_image hphi_inj).symm
    _ ≤ ∑ t ∈ T, w t :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hphi_mem)
          (fun _ _ _ => by unfold w; positivity)
    _ = ((d : ℝ) * e * ∑ u ∈ Finset.Icc 1 N, min (1 : ℝ) (H / (u : ℝ) ^ 2)) *
          (∑ r' ∈ Finset.Icc 1 N, (1 / (r' : ℝ) ^ 2)) *
          (∑ s' ∈ Finset.Icc 1 N, (1 / (s' : ℝ) ^ 2)) := by
        unfold T w
        exact (triple_prod_sum (Finset.Icc 1 N) (Finset.Icc 1 N) (Finset.Icc 1 N)
          (fun u => (d : ℝ) * e * min 1 (H / (u : ℝ) ^ 2))
          (fun r' => 1 / (r' : ℝ) ^ 2) (fun s' => 1 / (s' : ℝ) ^ 2)).trans
          (by rw [← Finset.mul_sum])
    _ ≤ ((d : ℝ) * e * (3 * Real.sqrt H)) * 2 * 2 := by
        have h1 := sum_min_one_div_sq N hH
        have h2 := recip_sq_one N
        have hnn1 : 0 ≤ ∑ u ∈ Finset.Icc 1 N, min (1 : ℝ) (H / (u : ℝ) ^ 2) :=
          sum_nonneg fun _ _ => by positivity
        have hnn2 : 0 ≤ ∑ r' ∈ Finset.Icc 1 N, (1 / (r' : ℝ) ^ 2) :=
          sum_nonneg fun _ _ => by positivity
        gcongr
    _ = 12 * (d : ℝ) * e * Real.sqrt H := by ring

private lemma J_sum_row_tail {d e R₀ R₁ : ℕ} {H : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hH1 : 1 ≤ H) (hR₀ : R₀ = ⌊H ^ (51 / 100 : ℝ)⌋₊) :
    (∑ p ∈ (Finset.Icc 1 R₁ ×ˢ Finset.Icc 1 R₁).filter (fun p => R₀ < p.1),
        J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H) ≤
      20 * (d : ℝ) * e * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) := by
  have hH0 : 0 < H := by linarith
  let U₀ := ⌊H ^ (505 / 1000 : ℝ)⌋₊
  let V₀ := ⌊H ^ (4 / 1000 : ℝ)⌋₊
  have hUV_le_R₀ : U₀ * V₀ ≤ R₀ := by
    rw [hR₀]
    apply Nat.le_floor
    have hU : (U₀ : ℝ) ≤ H ^ (505 / 1000 : ℝ) := Nat.floor_le (by positivity)
    have hV : (V₀ : ℝ) ≤ H ^ (4 / 1000 : ℝ) := Nat.floor_le (by positivity)
    calc
      ((U₀ * V₀ : ℕ) : ℝ) = (U₀ : ℝ) * (V₀ : ℝ) := Nat.cast_mul _ _
      _ ≤ H ^ (505 / 1000 : ℝ) * H ^ (4 / 1000 : ℝ) :=
          mul_le_mul hU hV (Nat.cast_nonneg _) (by positivity)
      _ = H ^ (509 / 1000 : ℝ) := by rw [← Real.rpow_add hH0]; norm_num
      _ ≤ H ^ (51 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
  let S := (Finset.Icc 1 R₁ ×ˢ Finset.Icc 1 R₁).filter (fun p => R₀ < p.1)
  let T1 := (Finset.Ioc U₀ R₁ ×ˢ Finset.Icc 1 R₁) ×ˢ Finset.Icc 1 R₁
  let T2 := (Finset.Icc 1 R₁ ×ˢ Finset.Ioc V₀ R₁) ×ˢ Finset.Icc 1 R₁
  let w (t : (ℕ × ℕ) × ℕ) : ℝ :=
    ((d : ℝ) * e * min 1 (H / (t.1.1 : ℝ) ^ 2)) * (1 / (t.1.2 : ℝ) ^ 2) * (1 / (t.2 : ℝ) ^ 2)
  let phi (p : ℕ × ℕ) : (ℕ × ℕ) × ℕ :=
    ((Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2), p.2 / Nat.gcd p.1 p.2)
  have hphi_inj : Set.InjOn phi S := by
    intro p1 _ p2 _ heq
    have h1 := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.1) heq
    have h2 := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.2) heq
    have h3 := congrArg (fun z : (ℕ × ℕ) × ℕ => z.2) heq
    dsimp only [phi] at h1 h2 h3
    ext
    · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p1.1 p1.2),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left p2.1 p2.2), h2, h1]
    · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p1.1 p1.2),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_right p2.1 p2.2), h3, h1]
  have hphi_mem : ∀ p ∈ S, phi p ∈ T1 ∪ T2 := by
    intro p hp
    obtain ⟨hp_box, hp_big⟩ := mem_filter.mp hp
    obtain ⟨hr, hs⟩ := mem_product.mp hp_box
    obtain ⟨hr1, hrN⟩ := mem_Icc.mp hr
    obtain ⟨hs1, hsN⟩ := mem_Icc.mp hs
    set u := Nat.gcd p.1 p.2
    set r' := p.1 / u
    set s' := p.2 / u
    have hu : 1 ≤ u := Nat.gcd_pos_of_pos_left p.2 hr1
    have huN : u ≤ R₁ := (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left _ _)).trans hrN
    have hr'1 : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left _ _)) hu
    have hr'N : r' ≤ R₁ := (Nat.div_le_self _ _).trans hrN
    have hs'1 : 1 ≤ s' := Nat.div_pos (Nat.le_of_dvd hs1 (Nat.gcd_dvd_right _ _)) hu
    have hs'N : s' ≤ R₁ := (Nat.div_le_self _ _).trans hsN
    have hmul : u * r' = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
    have hcases : U₀ < u ∨ V₀ < r' := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul h.1 h.2
      omega
    rw [Finset.mem_union]
    rcases hcases with hU | hV
    · left
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hU, huN⟩, mem_Icc.mpr ⟨hr'1, hr'N⟩⟩,
        mem_Icc.mpr ⟨hs'1, hs'N⟩⟩
    · right
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu, huN⟩, mem_Ioc.mpr ⟨hV, hr'N⟩⟩,
        mem_Icc.mpr ⟨hs'1, hs'N⟩⟩
  have hT1 : (∑ t ∈ T1, w t) ≤ 8 * (d : ℝ) * e * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) := by
    have hUgt : H ^ (505 / 1000 : ℝ) < (U₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hu_sum : (∑ u ∈ Finset.Ioc U₀ R₁, min (1 : ℝ) (H / (u : ℝ) ^ 2)) ≤
        2 * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) := by
      calc
        ∑ u ∈ Finset.Ioc U₀ R₁, min (1 : ℝ) (H / (u : ℝ) ^ 2)
          ≤ ∑ u ∈ Finset.Ioc U₀ R₁, H * (1 / (u : ℝ) ^ 2) := by
            apply sum_le_sum; intro u _; exact (min_le_right _ _).trans_eq (by ring)
        _ = H * ∑ u ∈ Finset.Ioc U₀ R₁, (1 / (u : ℝ) ^ 2) := by rw [← mul_sum]
        _ ≤ H * (2 / ((U₀ : ℝ) + 1)) := mul_le_mul_of_nonneg_left (recip_sq_tail U₀ R₁) hH0.le
        _ ≤ H * (2 / H ^ (505 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hUgt.le) hH0.le
        _ = 2 * Real.sqrt H * H ^ (-(5 / 1000 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hH0,
              show (1 / 2 : ℝ) + -(5 / 1000 : ℝ) = 1 - 505 / 1000 by norm_num,
              Real.rpow_sub hH0, Real.rpow_one]
            ring
        _ ≤ 2 * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)) (by positivity)
    calc
      ∑ t ∈ T1, w t
        = ((d : ℝ) * e * ∑ u ∈ Finset.Ioc U₀ R₁, min (1 : ℝ) (H / (u : ℝ) ^ 2)) *
            (∑ r' ∈ Finset.Icc 1 R₁, (1 / (r' : ℝ) ^ 2)) *
            (∑ s' ∈ Finset.Icc 1 R₁, (1 / (s' : ℝ) ^ 2)) := by
          unfold T1 w
          exact (triple_prod_sum (Finset.Ioc U₀ R₁) (Finset.Icc 1 R₁) (Finset.Icc 1 R₁)
            (fun u => (d : ℝ) * e * min 1 (H / (u : ℝ) ^ 2))
            (fun r' => 1 / (r' : ℝ) ^ 2) (fun s' => 1 / (s' : ℝ) ^ 2)).trans
            (by rw [← Finset.mul_sum])
      _ ≤ ((d : ℝ) * e * (2 * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)))) * 2 * 2 := by
          have h1 := recip_sq_one R₁
          have hnn1 : 0 ≤ ∑ u ∈ Finset.Ioc U₀ R₁, min (1 : ℝ) (H / (u : ℝ) ^ 2) :=
            sum_nonneg fun _ _ => by positivity
          have hnn2 : 0 ≤ ∑ r' ∈ Finset.Icc 1 R₁, (1 / (r' : ℝ) ^ 2) :=
            sum_nonneg fun _ _ => by positivity
          gcongr
      _ = 8 * (d : ℝ) * e * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) := by ring
  have hT2 : (∑ t ∈ T2, w t) ≤ 12 * (d : ℝ) * e * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) := by
    have hVgt : H ^ (4 / 1000 : ℝ) < (V₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr_sum : (∑ r' ∈ Finset.Ioc V₀ R₁, (1 / (r' : ℝ) ^ 2)) ≤ 2 * H ^ (-(4 / 1000 : ℝ)) := by
      calc
        ∑ r' ∈ Finset.Ioc V₀ R₁, (1 / (r' : ℝ) ^ 2)
          ≤ 2 / ((V₀ : ℝ) + 1) := recip_sq_tail V₀ R₁
        _ ≤ 2 / H ^ (4 / 1000 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hVgt.le
        _ = 2 * H ^ (-(4 / 1000 : ℝ)) := by rw [Real.rpow_neg hH0.le, div_eq_mul_inv]
    calc
      ∑ t ∈ T2, w t
        = ((d : ℝ) * e * ∑ u ∈ Finset.Icc 1 R₁, min (1 : ℝ) (H / (u : ℝ) ^ 2)) *
            (∑ r' ∈ Finset.Ioc V₀ R₁, (1 / (r' : ℝ) ^ 2)) *
            (∑ s' ∈ Finset.Icc 1 R₁, (1 / (s' : ℝ) ^ 2)) := by
          unfold T2 w
          exact (triple_prod_sum (Finset.Icc 1 R₁) (Finset.Ioc V₀ R₁) (Finset.Icc 1 R₁)
            (fun u => (d : ℝ) * e * min 1 (H / (u : ℝ) ^ 2))
            (fun r' => 1 / (r' : ℝ) ^ 2) (fun s' => 1 / (s' : ℝ) ^ 2)).trans
            (by rw [← Finset.mul_sum])
      _ ≤ ((d : ℝ) * e * (3 * Real.sqrt H)) * (2 * H ^ (-(4 / 1000 : ℝ))) * 2 := by
          have h1 := sum_min_one_div_sq R₁ hH1
          have h2 := recip_sq_one R₁
          have hnn1 : 0 ≤ ∑ u ∈ Finset.Icc 1 R₁, min (1 : ℝ) (H / (u : ℝ) ^ 2) :=
            sum_nonneg fun _ _ => by positivity
          have hnn2 : 0 ≤ ∑ r' ∈ Finset.Ioc V₀ R₁, (1 / (r' : ℝ) ^ 2) :=
            sum_nonneg fun _ _ => by positivity
          have hnn3 : 0 ≤ ∑ s' ∈ Finset.Icc 1 R₁, (1 / (s' : ℝ) ^ 2) :=
            sum_nonneg fun _ _ => by positivity
          gcongr
      _ = 12 * (d : ℝ) * e * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) := by ring
  calc
    ∑ p ∈ S, J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H
      ≤ ∑ p ∈ S, w (phi p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hr, hs⟩ := mem_product.mp (mem_filter.mp hp).1
        exact J_le_min hd he (mem_Icc.mp hr).1 (mem_Icc.mp hs).1 hH0
    _ = ∑ t ∈ S.image phi, w t := (sum_image hphi_inj).symm
    _ ≤ ∑ t ∈ T1 ∪ T2, w t :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hphi_mem)
          (fun _ _ _ => by unfold w; positivity)
    _ ≤ (∑ t ∈ T1, w t) + (∑ t ∈ T2, w t) :=
        sum_union_le_nonneg (fun _ _ => by unfold w; positivity)
    _ ≤ 20 * (d : ℝ) * e * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) := by linarith

private lemma K_tail_bound {d e : ℕ} {H : ℝ} (hd : 1 ≤ d) (he : 1 ≤ e) (hH1 : 1 ≤ H) :
    let R₀ := Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊
    let R₁ := Finset.Icc 1 ⌊H ^ 2⌋₊
    |(∑ r ∈ R₁, ∑ s ∈ R₁, muR r * muR s * J_fn (d * r ^ 2) (e * s ^ 2) H) -
      (∑ r ∈ R₀, ∑ s ∈ R₀, muR r * muR s * J_fn (d * r ^ 2) (e * s ^ 2) H)| ≤
      40 * (d : ℝ) * e * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) := by
  intro R₀ R₁
  have hRle : ⌊H ^ (51 / 100 : ℝ)⌋₊ ≤ ⌊H ^ 2⌋₊ := by
    apply Nat.floor_mono
    calc H ^ (51 / 100 : ℝ) ≤ H ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
      _ = H ^ 2 := Real.rpow_two H
  have hsub : R₀ ×ˢ R₀ ⊆ R₁ ×ˢ R₁ :=
    product_subset_product (Icc_subset_Icc le_rfl hRle) (Icc_subset_Icc le_rfl hRle)
  let f (p : ℕ × ℕ) : ℝ := muR p.1 * muR p.2 * J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H
  rw [← Finset.sum_product', ← Finset.sum_product', ← sum_sdiff hsub, add_sub_cancel_right]
  have hf_le (p : ℕ × ℕ) : |f p| ≤ J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H := by
    unfold f
    rw [abs_mul, abs_mul, abs_of_nonneg (J_nonneg _ _ _)]
    have hm : |muR p.1| * |muR p.2| ≤ 1 := by
      unfold muR
      have h1 := muAbs p.1
      have h2 := muAbs p.2
      nlinarith [abs_nonneg (ArithmeticFunction.moebius p.1 : ℝ),
        abs_nonneg (ArithmeticFunction.moebius p.2 : ℝ)]
    exact mul_le_of_le_one_left (J_nonneg _ _ _) hm
  let A1 := (R₁ ×ˢ R₁).filter (fun p => ⌊H ^ (51 / 100 : ℝ)⌋₊ < p.1)
  let A2 := (R₁ ×ˢ R₁).filter (fun p => ⌊H ^ (51 / 100 : ℝ)⌋₊ < p.2)
  have hcov : (R₁ ×ˢ R₁) \ (R₀ ×ˢ R₀) ⊆ A1 ∪ A2 := by
    intro p hp
    obtain ⟨hp1, hp0⟩ := mem_sdiff.mp hp
    obtain ⟨hr, hs⟩ := mem_product.mp hp1
    obtain ⟨hr1, _⟩ := mem_Icc.mp hr
    obtain ⟨hs1, _⟩ := mem_Icc.mp hs
    rw [Finset.mem_union]
    by_cases h1 : ⌊H ^ (51 / 100 : ℝ)⌋₊ < p.1
    · left; exact mem_filter.mpr ⟨hp1, h1⟩
    · right
      have h2 : ⌊H ^ (51 / 100 : ℝ)⌋₊ < p.2 := by
        by_contra h2
        exact hp0 (mem_product.mpr ⟨mem_Icc.mpr ⟨hr1, not_lt.mp h1⟩,
          mem_Icc.mpr ⟨hs1, not_lt.mp h2⟩⟩)
      exact mem_filter.mpr ⟨hp1, h2⟩
  have hA1 := J_sum_row_tail (R₁ := ⌊H ^ 2⌋₊) hd he hH1 rfl
  have hA2 : (∑ p ∈ A2, J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H) ≤
      20 * (d : ℝ) * e * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) := by
    have hswap : (∑ p ∈ A2, J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H) =
        ∑ p ∈ (R₁ ×ˢ R₁).filter (fun p => ⌊H ^ (51 / 100 : ℝ)⌋₊ < p.1),
          J_fn (e * p.1 ^ 2) (d * p.2 ^ 2) H := by
      apply sum_bij (fun p _ => (p.2, p.1))
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
        obtain ⟨hr, hs⟩ := mem_product.mp hp1
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hs, hr⟩, hp2⟩
      · intro p1 _ p2 _ heq
        ext
        · exact congrArg Prod.snd heq
        · exact congrArg Prod.fst heq
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
        obtain ⟨hr, hs⟩ := mem_product.mp hp1
        exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨hs, hr⟩, hp2⟩, rfl⟩
      · intro p _
        unfold J_fn
        dsimp only
        rw [Nat.gcd_comm, mul_comm ((d * p.1 ^ 2 : ℕ) : ℝ)]
    rw [hswap]
    have hb := J_sum_row_tail (R₁ := ⌊H ^ 2⌋₊) he hd hH1 rfl
    linarith
  calc
    |∑ p ∈ (R₁ ×ˢ R₁) \ (R₀ ×ˢ R₀), f p|
      ≤ ∑ p ∈ (R₁ ×ˢ R₁) \ (R₀ ×ˢ R₀), |f p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ (R₁ ×ˢ R₁) \ (R₀ ×ˢ R₀), J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H :=
        sum_le_sum fun p _ => hf_le p
    _ ≤ ∑ p ∈ A1 ∪ A2, J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H :=
        sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => J_nonneg _ _ _)
    _ ≤ (∑ p ∈ A1, J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H) +
        (∑ p ∈ A2, J_fn (d * p.1 ^ 2) (e * p.2 ^ 2) H) :=
        sum_union_le_nonneg (fun _ _ => J_nonneg _ _ _)
    _ ≤ 40 * (d : ℝ) * e * Real.sqrt H * H ^ (-(4 / 1000 : ℝ)) := by linarith

/-! ### Section 4: Integrability and elementary Cauchy-Schwarz -/

lemma E_fn_int_bdd {d : ℕ} (hd : 1 ≤ d) {X H : ℝ} (hH : 0 < H) :
    Measurable (E_fn d H) ∧ ∃ M : ℝ, ∀ x ∈ Set.Icc X (2 * X), |E_fn d H x| ≤ M := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm : Measurable (E_fn d H) := by
    have h := Sf9C2.error_measurable H (d : ℝ)
    have heq : E_fn d H = Sf9C2.error H (d : ℝ) := by
      funext x; unfold E_fn Sf9C2.error Sf9C2.mass; rw [add_div]; congr 1; ring
    rw [heq]; exact h
  refine ⟨hm, (⌊(2 * X + H) / (d : ℝ)⌋₊ : ℝ) + 6 * H / (Real.pi ^ 2 * (d : ℝ)), ?_⟩
  intro x hx
  unfold E_fn
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + H) / (d : ℝ)⌋₊,
      (ArithmeticFunction.moebius n : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsum_le : (∑ n ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + H) / (d : ℝ)⌋₊,
      (ArithmeticFunction.moebius n : ℝ) ^ 2) ≤ (⌊(2 * X + H) / (d : ℝ)⌋₊ : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + H) / (d : ℝ)⌋₊, (1 : ℝ) :=
          sum_le_sum fun n _ => muSq n
      _ = ((⌊(x + H) / (d : ℝ)⌋₊ - ⌊x / (d : ℝ)⌋₊ : ℕ) : ℝ) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      _ ≤ (⌊(x + H) / (d : ℝ)⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
      _ ≤ (⌊(2 * X + H) / (d : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hx.2]) hd0.le)
  have hmean_nn : 0 ≤ 6 * H / (Real.pi ^ 2 * (d : ℝ)) := by positivity
  rw [abs_le]
  constructor <;> linarith

private lemma S_fn_int_bdd {d : ℕ} (hd : 1 ≤ d) {X H : ℝ} (hH : 0 < H) :
    Measurable (S_fn d H) ∧ ∃ M : ℝ, ∀ x ∈ Set.Icc X (2 * X), |S_fn d H x| ≤ M := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have heq : S_fn d H = fun x => saw1 ⌊H ^ (51 / 100 : ℝ)⌋₊ (H / (d : ℝ)) (x / (d : ℝ)) := by
    funext x
    unfold S_fn saw1 muR
    apply sum_congr rfl
    intro r _
    dsimp only
    have h1 : (x + H) / ((d : ℝ) * (r : ℝ) ^ 2) = (x / (d : ℝ) + H / (d : ℝ)) / (r : ℝ) ^ 2 := by
      rw [← add_div, div_div]
    have h2 : x / ((d : ℝ) * (r : ℝ) ^ 2) = (x / (d : ℝ)) / (r : ℝ) ^ 2 := by rw [div_div]
    have h3 : H / ((d : ℝ) * (r : ℝ) ^ 2) = (H / (d : ℝ)) / (r : ℝ) ^ 2 := by rw [div_div]
    rw [h1, h2, h3]
  rw [heq]
  refine ⟨(saw1_measurable _ _).comp (measurable_id.div_const _),
    (⌊H ^ (51 / 100 : ℝ)⌋₊ : ℝ) * (2 * (H / (d : ℝ)) + 2), ?_⟩
  intro x _
  exact saw1_bound _ (div_nonneg hH.le hd0.le) _

lemma integrable_of_meas_bdd {f : ℝ → ℝ} {a b M : ℝ}
    (hm : Measurable f) (hb : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    IntegrableOn f (Set.Icc a b) := by
  apply IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs]
  exact hb x hx

lemma cauchy_schwarz_Icc {f g : ℝ → ℝ} {a b A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hf : IntegrableOn (fun x => f x ^ 2) (Set.Icc a b))
    (hg : IntegrableOn (fun x => g x ^ 2) (Set.Icc a b))
    (hfg : IntegrableOn (fun x => f x * g x) (Set.Icc a b))
    (hf_bd : (∫ x in Set.Icc a b, f x ^ 2) ≤ A)
    (hg_bd : (∫ x in Set.Icc a b, g x ^ 2) ≤ B) :
    |∫ x in Set.Icc a b, f x * g x| ≤ Real.sqrt A * Real.sqrt B := by
  let t : ℝ := Real.sqrt B / Real.sqrt A
  have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hB) (Real.sqrt_pos.mpr hA)
  have hdom : IntegrableOn (fun x => (t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2) (Set.Icc a b) :=
    (hf.const_mul _).add (hg.const_mul _)
  have hpt : ∀ x ∈ Set.Icc a b, |f x * g x| ≤ (t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2 := by
    intro x _
    have hsq := sq_nonneg (Real.sqrt t * |f x| - |g x| / Real.sqrt t)
    have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
    have hst0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have h1 : (Real.sqrt t * |f x| - |g x| / Real.sqrt t) ^ 2 =
        t * f x ^ 2 + (1 / t) * g x ^ 2 - 2 * |f x * g x| := by
      rw [abs_mul]
      have h2 : (Real.sqrt t * |f x|) ^ 2 = t * f x ^ 2 := by rw [mul_pow, hst, sq_abs]
      have h3 : (|g x| / Real.sqrt t) ^ 2 = (1 / t) * g x ^ 2 := by
        rw [div_pow, hst, sq_abs]; ring
      have h4 : 2 * (Real.sqrt t * |f x|) * (|g x| / Real.sqrt t) = 2 * (|f x| * |g x|) := by
        field_simp
      linear_combination h2 + h3 - h4
    have hhalf : (1 / (2 * t)) * g x ^ 2 = ((1 / t) * g x ^ 2) / 2 := by ring
    linarith
  have hnorm := (norm_integral_le_integral_norm (fun x => f x * g x)
    (μ := volume.restrict (Set.Icc a b))).trans
    (setIntegral_mono_on hfg.norm hdom measurableSet_Icc fun x hx => by
      simpa only [Real.norm_eq_abs] using hpt x hx)
  rw [Real.norm_eq_abs, integral_add (hf.const_mul _) (hg.const_mul _),
    integral_const_mul, integral_const_mul] at hnorm
  have hbound : (t / 2) * (∫ x in Set.Icc a b, f x ^ 2) +
      (1 / (2 * t)) * (∫ x in Set.Icc a b, g x ^ 2) ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    exact add_le_add (mul_le_mul_of_nonneg_left hf_bd (by positivity))
      (mul_le_mul_of_nonneg_left hg_bd (by positivity))
  have heval : (t / 2) * A + (1 / (2 * t)) * B = Real.sqrt A * Real.sqrt B := by
    unfold t
    have hA_sq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
    have hB_sq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB.le
    have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    field_simp
    nlinarith
  linarith

lemma fa1_main (rh : RiemannHypothesis) :
    ∀ d e : ℕ, 1 ≤ d → 1 ≤ e →
    ∀ δ ε : ℝ, 0 < δ → δ < 3 / 11 → 0 < ε →
    ∃ U : ℝ, 2 ≤ U ∧ ∀ X H : ℝ, U ≤ X → X ^ δ ≤ H → H ≤ X ^ (6 / 11 - δ) →
    |(∫ x in Set.Icc X (2 * X), E_fn d H x * E_fn e H x) / X -
      (∑ r ∈ Finset.Icc 1 ⌊H ^ 2⌋₊, ∑ s ∈ Finset.Icc 1 ⌊H ^ 2⌋₊,
        muR r * muR s * J_fn (d * r ^ 2) (e * s ^ 2) H)| ≤ ε * Real.sqrt H := by
  intro d e hd he δ ε hδ hδ3 hε
  have hfr4 := Conjectures.TriangleLogSaving.Fr4
  dsimp only at hfr4
  obtain ⟨U_fr4, _, hfr4_de⟩ := hfr4 d e hd he δ (ε / 3) hδ hδ3 (by positivity)
  obtain ⟨U_dd, _, hfr4_dd⟩ := hfr4 d d hd hd δ 1 hδ hδ3 zero_lt_one
  obtain ⟨U_ee, _, hfr4_ee⟩ := hfr4 e e he he δ 1 hδ hδ3 zero_lt_one
  let Md : ℝ := 12 * (d : ℝ) * d + 1
  let Me : ℝ := 12 * (e : ℝ) * e + 1
  have hMd : 0 < Md := by unfold Md; positivity
  have hMe : 0 < Me := by unfold Me; positivity
  let Mmax : ℝ := max (Real.sqrt Md) (Real.sqrt Me) + 1
  have hMmax : 0 < Mmax := by unfold Mmax; positivity
  let η1 : ℝ := min 1 ((ε / (9 * Mmax)) ^ 2)
  have hη1 : 0 < η1 := by unfold η1; positivity
  obtain ⟨U_rd, _, h_rd⟩ := real_rem_L2_bound rh hd hδ hδ3 hη1
  obtain ⟨U_re, _, h_re⟩ := real_rem_L2_bound rh he hδ hδ3 hη1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  let β : ℝ := ε / (120 * (d : ℝ) * e)
  have hβ : 0 < β := by unfold β; positivity
  let Hmin : ℝ := max 1 ((1 / β) ^ (1 / (4 / 1000 : ℝ)))
  have hHmin_pos : 0 < Hmin := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let U_H : ℝ := Hmin ^ (1 / δ)
  let U : ℝ := max 2 (max (max U_fr4 (max U_dd U_ee)) (max (max U_rd U_re) U_H))
  refine ⟨U, le_max_left _ _, ?_⟩
  intro X H hX hHlo hHhi
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX_fr4 : U_fr4 ≤ X :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hX_dd : U_dd ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hX)))
  have hX_ee : U_ee ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hX)))
  have hX_rd : U_rd ≤ X :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX)))
  have hX_re : U_re ≤ X :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX)))
  have hX_UH : U_H ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hH_ge_min : Hmin ≤ H := by
    calc Hmin = (Hmin ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul hHmin_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ X ^ δ := Real.rpow_le_rpow (by positivity) hX_UH hδ.le
      _ ≤ H := hHlo
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH_ge_min
  have hH0 : 0 < H := by linarith
  set K0 := ∑ r ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊, ∑ s ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊,
    muR r * muR s * J_fn (d * r ^ 2) (e * s ^ 2) H
  set K1 := ∑ r ∈ Finset.Icc 1 ⌊H ^ 2⌋₊, ∑ s ∈ Finset.Icc 1 ⌊H ^ 2⌋₊,
    muR r * muR s * J_fn (d * r ^ 2) (e * s ^ 2) H
  have hK_diff : |K1 - K0| ≤ (ε / 3) * Real.sqrt H := by
    apply (K_tail_bound hd he hH1).trans
    have hdec : H ^ (-(4 / 1000 : ℝ)) ≤ β :=
      rpow_neg_le_of_ge hH0 hβ (by norm_num) ((le_max_right _ _).trans hH_ge_min)
    calc
      40 * (d : ℝ) * e * Real.sqrt H * H ^ (-(4 / 1000 : ℝ))
        ≤ 40 * (d : ℝ) * e * Real.sqrt H * β :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = (ε / 3) * Real.sqrt H := by
          unfold β
          have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
          have hene : (e : ℝ) ≠ 0 := he_pos.ne'
          field_simp; ring
  have hFr4_cov : |(∫ x in Set.Icc X (2 * X), S_fn d H x * S_fn e H x) / X - K0| ≤
      (ε / 3) * Real.sqrt H := hfr4_de X H hX_fr4 hHlo hHhi
  have hSd_L2 : (∫ x in Set.Icc X (2 * X), S_fn d H x ^ 2) ≤ Md * X * Real.sqrt H := by
    have h1 : (∫ x in Set.Icc X (2 * X), S_fn d H x * S_fn d H x) / X -
        (∑ r ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊, ∑ s ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊,
          muR r * muR s * J_fn (d * r ^ 2) (d * s ^ 2) H) ≤ 1 * Real.sqrt H :=
      (abs_le.mp (hfr4_dd X H hX_dd hHlo hHhi)).2
    have hKdd : (∑ r ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊, ∑ s ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊,
        muR r * muR s * J_fn (d * r ^ 2) (d * s ^ 2) H) ≤ 12 * (d : ℝ) * d * Real.sqrt H := by
      refine (sum_le_sum fun r _ => sum_le_sum fun s _ => ?_).trans (J_sum_total_bound hd hd hH1)
      have hm : muR r * muR s ≤ 1 := by
        unfold muR
        have h1 := abs_le.mp (muAbs r)
        have h2 := abs_le.mp (muAbs s)
        nlinarith
      exact mul_le_of_le_one_left (J_nonneg _ _ _) hm
    have hdiv : (∫ x in Set.Icc X (2 * X), S_fn d H x * S_fn d H x) / X ≤ Md * Real.sqrt H := by
      unfold Md; linarith only [h1, hKdd]
    have hmul := (div_le_iff₀ hX0).mp hdiv
    have hsq_eq : (fun x => S_fn d H x ^ 2) = fun x => S_fn d H x * S_fn d H x := by
      funext x; ring
    rw [hsq_eq]; linarith only [hmul]
  have hSe_L2 : (∫ x in Set.Icc X (2 * X), S_fn e H x ^ 2) ≤ Me * X * Real.sqrt H := by
    have h1 : (∫ x in Set.Icc X (2 * X), S_fn e H x * S_fn e H x) / X -
        (∑ r ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊, ∑ s ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊,
          muR r * muR s * J_fn (e * r ^ 2) (e * s ^ 2) H) ≤ 1 * Real.sqrt H :=
      (abs_le.mp (hfr4_ee X H hX_ee hHlo hHhi)).2
    have hKee : (∑ r ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊, ∑ s ∈ Finset.Icc 1 ⌊H ^ (51 / 100 : ℝ)⌋₊,
        muR r * muR s * J_fn (e * r ^ 2) (e * s ^ 2) H) ≤ 12 * (e : ℝ) * e * Real.sqrt H := by
      refine (sum_le_sum fun r _ => sum_le_sum fun s _ => ?_).trans (J_sum_total_bound he he hH1)
      have hm : muR r * muR s ≤ 1 := by
        unfold muR
        have h1 := abs_le.mp (muAbs r)
        have h2 := abs_le.mp (muAbs s)
        nlinarith
      exact mul_le_of_le_one_left (J_nonneg _ _ _) hm
    have hdiv : (∫ x in Set.Icc X (2 * X), S_fn e H x * S_fn e H x) / X ≤ Me * Real.sqrt H := by
      unfold Me; linarith only [h1, hKee]
    have hmul := (div_le_iff₀ hX0).mp hdiv
    have hsq_eq : (fun x => S_fn e H x ^ 2) = fun x => S_fn e H x * S_fn e H x := by
      funext x; ring
    rw [hsq_eq]; linarith only [hmul]
  have hrd_L2 := h_rd X H hX_rd hHlo hHhi
  have hre_L2 := h_re X H hX_re hHlo hHhi
  clear hfr4 hfr4_de hfr4_dd hfr4_ee h_rd h_re
  obtain ⟨hm_Ed, M_Ed, hb_Ed⟩ := E_fn_int_bdd hd (X := X) hH0
  obtain ⟨hm_Ee, M_Ee, hb_Ee⟩ := E_fn_int_bdd he (X := X) hH0
  obtain ⟨hm_Sd, M_Sd, hb_Sd⟩ := S_fn_int_bdd hd (X := X) hH0
  obtain ⟨hm_Se, M_Se, hb_Se⟩ := S_fn_int_bdd he (X := X) hH0
  let rd (x : ℝ) := E_fn d H x - S_fn d H x
  let re (x : ℝ) := E_fn e H x - S_fn e H x
  have hm_rd : Measurable rd := hm_Ed.sub hm_Sd
  have hm_re : Measurable re := hm_Ee.sub hm_Se
  have hb_rd : ∀ x ∈ Set.Icc X (2 * X), |rd x| ≤ M_Ed + M_Sd := fun x hx =>
    (abs_sub _ _).trans (add_le_add (hb_Ed x hx) (hb_Sd x hx))
  have hb_re : ∀ x ∈ Set.Icc X (2 * X), |re x| ≤ M_Ee + M_Se := fun x hx =>
    (abs_sub _ _).trans (add_le_add (hb_Ee x hx) (hb_Se x hx))
  have hM_Ed_nn : 0 ≤ M_Ed := (abs_nonneg _).trans (hb_Ed X ⟨le_rfl, by linarith⟩)
  have hM_Ee_nn : 0 ≤ M_Ee := (abs_nonneg _).trans (hb_Ee X ⟨le_rfl, by linarith⟩)
  have hM_Sd_nn : 0 ≤ M_Sd := (abs_nonneg _).trans (hb_Sd X ⟨le_rfl, by linarith⟩)
  have hM_Se_nn : 0 ≤ M_Se := (abs_nonneg _).trans (hb_Se X ⟨le_rfl, by linarith⟩)
  have int_prod {f g : ℝ → ℝ} {Mf Mg : ℝ} (hmf : Measurable f) (hmg : Measurable g)
      (hMf : 0 ≤ Mf) (hbf : ∀ x ∈ Set.Icc X (2 * X), |f x| ≤ Mf)
      (hbg : ∀ x ∈ Set.Icc X (2 * X), |g x| ≤ Mg) :
      IntegrableOn (fun x => f x * g x) (Set.Icc X (2 * X)) :=
    integrable_of_meas_bdd (hmf.mul hmg) fun x hx => by
      rw [abs_mul]; exact mul_le_mul (hbf x hx) (hbg x hx) (abs_nonneg _) hMf
  have int_sq {f : ℝ → ℝ} {Mf : ℝ} (hmf : Measurable f) (hMf : 0 ≤ Mf)
      (hbf : ∀ x ∈ Set.Icc X (2 * X), |f x| ≤ Mf) :
      IntegrableOn (fun x => f x ^ 2) (Set.Icc X (2 * X)) :=
    integrable_of_meas_bdd (hmf.pow_const 2) fun x hx => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbf x hx) 2
  have hi_EE := int_prod hm_Ed hm_Ee hM_Ed_nn hb_Ed hb_Ee
  have hi_SS := int_prod hm_Sd hm_Se hM_Sd_nn hb_Sd hb_Se
  have hi_rS := int_prod hm_rd hm_Se (add_nonneg hM_Ed_nn hM_Sd_nn) hb_rd hb_Se
  have hi_Sr := int_prod hm_Sd hm_re hM_Sd_nn hb_Sd hb_re
  have hi_rr := int_prod hm_rd hm_re (add_nonneg hM_Ed_nn hM_Sd_nn) hb_rd hb_re
  have hi_rd2 := int_sq hm_rd (add_nonneg hM_Ed_nn hM_Sd_nn) hb_rd
  have hi_re2 := int_sq hm_re (add_nonneg hM_Ee_nn hM_Se_nn) hb_re
  have hi_Sd2 := int_sq hm_Sd hM_Sd_nn hb_Sd
  have hi_Se2 := int_sq hm_Se hM_Se_nn hb_Se
  have hint_diff : (∫ x in Set.Icc X (2 * X), E_fn d H x * E_fn e H x) -
      (∫ x in Set.Icc X (2 * X), S_fn d H x * S_fn e H x) =
      (∫ x in Set.Icc X (2 * X), rd x * S_fn e H x) +
      (∫ x in Set.Icc X (2 * X), S_fn d H x * re x) +
      (∫ x in Set.Icc X (2 * X), rd x * re x) := by
    have hi_rS_Sr : IntegrableOn (fun x => rd x * S_fn e H x + S_fn d H x * re x)
        (Set.Icc X (2 * X)) := hi_rS.add hi_Sr
    rw [← integral_sub hi_EE hi_SS, ← integral_add hi_rS hi_Sr, ← integral_add hi_rS_Sr hi_rr]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    unfold rd re; ring
  have hCS1 := cauchy_schwarz_Icc (by positivity : 0 < η1 * X * Real.sqrt H)
    (by positivity : 0 < Me * X * Real.sqrt H) hi_rd2 hi_Se2 hi_rS hrd_L2 hSe_L2
  have hCS2 := cauchy_schwarz_Icc (by positivity : 0 < Md * X * Real.sqrt H)
    (by positivity : 0 < η1 * X * Real.sqrt H) hi_Sd2 hi_re2 hi_Sr hSd_L2 hre_L2
  have hCS3 := cauchy_schwarz_Icc (by positivity : 0 < η1 * X * Real.sqrt H)
    (by positivity : 0 < η1 * X * Real.sqrt H) hi_rd2 hi_re2 hi_rr hrd_L2 hre_L2
  have hsq_factor (C1 C2 : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
      Real.sqrt (C1 * X * Real.sqrt H) * Real.sqrt (C2 * X * Real.sqrt H) =
        Real.sqrt C1 * Real.sqrt C2 * (X * Real.sqrt H) := by
    rw [mul_assoc C1, mul_assoc C2, Real.sqrt_mul hC1, Real.sqrt_mul hC2]
    have hsq := Real.mul_self_sqrt (show 0 ≤ X * Real.sqrt H by positivity)
    linear_combination Real.sqrt C1 * Real.sqrt C2 * hsq
  rw [hsq_factor η1 Me hη1.le hMe.le] at hCS1
  rw [hsq_factor Md η1 hMd.le hη1.le] at hCS2
  rw [hsq_factor η1 η1 hη1.le hη1.le, Real.mul_self_sqrt hη1.le] at hCS3
  have hsq_η1 : Real.sqrt η1 ≤ ε / (9 * Mmax) := by
    have hle : η1 ≤ (ε / (9 * Mmax)) ^ 2 := min_le_right _ _
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  have hη1_le_sq : η1 ≤ Real.sqrt η1 := by
    have hle : η1 ≤ 1 := min_le_left _ _
    rw [Real.le_sqrt hη1.le hη1.le]
    nlinarith only [hle, hη1]
  have hcoef_tot : Real.sqrt η1 * Real.sqrt Me + Real.sqrt Md * Real.sqrt η1 + η1 ≤ ε / 3 := by
    have h1 : Real.sqrt Me ≤ Mmax := le_trans (le_max_right _ _) (by unfold Mmax; linarith only [])
    have h2 : Real.sqrt Md ≤ Mmax := le_trans (le_max_left _ _) (by unfold Mmax; linarith only [])
    have h3 : (1 : ℝ) ≤ Mmax := by
      unfold Mmax
      have hnn : 0 ≤ max (Real.sqrt Md) (Real.sqrt Me) :=
        le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
      linarith only [hnn]
    have hsum : Real.sqrt η1 * Real.sqrt Me + Real.sqrt Md * Real.sqrt η1 + η1 ≤
        3 * Mmax * Real.sqrt η1 := by
      nlinarith only [h1, h2, h3, hη1_le_sq, Real.sqrt_nonneg η1]
    calc
      Real.sqrt η1 * Real.sqrt Me + Real.sqrt Md * Real.sqrt η1 + η1
        ≤ 3 * Mmax * Real.sqrt η1 := hsum
      _ ≤ 3 * Mmax * (ε / (9 * Mmax)) := mul_le_mul_of_nonneg_left hsq_η1 (by positivity)
      _ = ε / 3 := by
          have hMne : Mmax ≠ 0 := hMmax.ne'
          field_simp; ring
  have hES_diff : |(∫ x in Set.Icc X (2 * X), E_fn d H x * E_fn e H x) / X -
      (∫ x in Set.Icc X (2 * X), S_fn d H x * S_fn e H x) / X| ≤ (ε / 3) * Real.sqrt H := by
    rw [← sub_div, abs_div, abs_of_pos hX0, div_le_iff₀ hX0, hint_diff]
    have htri : |(∫ x in Set.Icc X (2 * X), rd x * S_fn e H x) +
        (∫ x in Set.Icc X (2 * X), S_fn d H x * re x) +
        (∫ x in Set.Icc X (2 * X), rd x * re x)| ≤
        |∫ x in Set.Icc X (2 * X), rd x * S_fn e H x| +
        |∫ x in Set.Icc X (2 * X), S_fn d H x * re x| +
        |∫ x in Set.Icc X (2 * X), rd x * re x| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc
      _ ≤ (Real.sqrt η1 * Real.sqrt Me + Real.sqrt Md * Real.sqrt η1 + η1) * (X * Real.sqrt H) := by
          linarith only [htri, hCS1, hCS2, hCS3]
      _ ≤ (ε / 3) * (X * Real.sqrt H) := mul_le_mul_of_nonneg_right hcoef_tot (by positivity)
      _ = (ε / 3) * Real.sqrt H * X := by ring
  have hfinal : |(∫ x in Set.Icc X (2 * X), E_fn d H x * E_fn e H x) / X - K1| ≤
      |(∫ x in Set.Icc X (2 * X), E_fn d H x * E_fn e H x) / X -
        (∫ x in Set.Icc X (2 * X), S_fn d H x * S_fn e H x) / X| +
      |(∫ x in Set.Icc X (2 * X), S_fn d H x * S_fn e H x) / X - K0| +
      |K1 - K0| := by
    have h1 := abs_add_le
      ((∫ x in Set.Icc X (2 * X), E_fn d H x * E_fn e H x) / X -
        (∫ x in Set.Icc X (2 * X), S_fn d H x * S_fn e H x) / X)
      ((∫ x in Set.Icc X (2 * X), S_fn d H x * S_fn e H x) / X - K0)
    have h2 := abs_add_le
      ((∫ x in Set.Icc X (2 * X), E_fn d H x * E_fn e H x) / X - K0)
      (K0 - K1)
    rw [sub_add_sub_cancel] at h1 h2
    rw [abs_sub_comm K0 K1] at h2
    linarith only [h1, h2]
  linarith only [hfinal, hES_diff, hFr4_cov, hK_diff]

end Am71Fa1
end

noncomputable section
namespace Am71Proof

open MeasureTheory Finset Filter
open scoped Classical

def v_fn (a q : ℕ) : ℝ :=
  if Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0

def c_fn (a n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p - 1) *
      ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)

def m_fn (a : ℕ) : ℝ := 6 / Real.pi ^ 2 * ∑' d : ℕ, c_fn a d / (d : ℝ)

def K_fn (d e : ℕ) (H : ℝ) : ℝ :=
  let R := Finset.Icc 1 ⌊H ^ 2⌋₊
  ∑ r ∈ R, ∑ s ∈ R, (ArithmeticFunction.moebius r : ℝ) *
    (ArithmeticFunction.moebius s : ℝ) * Am71Fa1.J_fn (d * r ^ 2) (e * s ^ 2) H

private lemma F_fn_int_bdd (a : ℕ) {X H : ℝ} :
    Measurable (fun x : ℝ => (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, v_fn a n) - H * m_fn a) ∧
    ∃ M : ℝ, ∀ x ∈ Set.Icc X (2 * X),
      |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, v_fn a n) - H * m_fn a| ≤ M := by
  let g : ℕ × ℕ → ℝ := fun p => ∑ n ∈ Finset.Ioc p.1 p.2, v_fn a n
  have hm_sum : Measurable (fun x : ℝ => ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, v_fn a n) := by
    have hpair : Measurable (fun x : ℝ => (⌊x⌋₊, ⌊x + H⌋₊)) :=
      Nat.measurable_floor.prodMk (Nat.measurable_floor.comp (measurable_id.add_const H))
    exact (measurable_of_countable g).comp hpair
  refine ⟨hm_sum.sub measurable_const,
    (∑ n ∈ Finset.Icc 0 ⌊2 * X + H⌋₊, |v_fn a n|) + |H * m_fn a|, ?_⟩
  intro x hx
  apply (abs_sub _ _).trans
  apply add_le_add _ le_rfl
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨_, hn2⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨Nat.zero_le n, hn2.trans (Nat.floor_mono (by linarith [hx.2]))⟩
  · intro _ _ _; exact abs_nonneg _

def Fa1Prop : Prop :=
  ∀ d e : ℕ, 1 ≤ d → 1 ≤ e →
  ∀ δ ε : ℝ, 0 < δ → δ < 3 / 11 → 0 < ε →
  ∃ U : ℝ, 2 ≤ U ∧ ∀ X H : ℝ, U ≤ X → X ^ δ ≤ H → H ≤ X ^ (6 / 11 - δ) →
  |(∫ x in Set.Icc X (2 * X), Am71Fa1.E_fn d H x * Am71Fa1.E_fn e H x) / X - K_fn d e H| ≤
    ε * Real.sqrt H

def Fa2Prop : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ A : ℝ, 0 < A ∧
  ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
  ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
  let I := Finset.Icc 1 D
  |(∑ d ∈ I, ∑ e ∈ I, c_fn a d * c_fn a e * K_fn d e H) / Real.sqrt H - A| ≤ ε

def Fa3Prop : Prop :=
  ∀ a : ℕ, 1 ≤ a → Summable (fun d : ℕ => c_fn a d / (d : ℝ)) ∧
  ∀ δ ε : ℝ, 0 < δ → δ < 3 / 11 → 0 < ε →
  ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
  ∃ U : ℝ, 2 ≤ U ∧ ∀ X H : ℝ, U ≤ X → X ^ δ ≤ H → H ≤ X ^ (6 / 11 - δ) →
  let T := fun x : ℝ =>
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, v_fn a n) - H * m_fn a -
    (∑ d ∈ Finset.Icc 1 D, c_fn a d * Am71Fa1.E_fn d H x)
  (∫ x in Set.Icc X (2 * X), (T x) ^ 2) ≤ ε * X * Real.sqrt H

lemma fa1_to_prop (rh : RiemannHypothesis) : Fa1Prop :=
  Am71Fa1.fa1_main rh

lemma fa2_to_prop : Fa2Prop := by
  intro a ha
  have h := Conjectures.TriangleLogSaving.Fa2 a ha
  dsimp only at h
  obtain ⟨A, hA, hlim⟩ := h
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨D₀, hD₀, hD⟩ := hlim ε hε
  refine ⟨D₀, hD₀, fun D hDD => ?_⟩
  obtain ⟨H₀, hH₀, hH⟩ := hD D hDD
  refine ⟨H₀, hH₀, fun H hHH => ?_⟩
  have hmain := hH H hHH
  have hceq (n : ℕ) : c_fn a n = (if n = 0 then 0 else
      ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p - 1) *
        ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)) := by
    unfold c_fn
    split_ifs with h0
    · rfl
    · refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hp : p ∣ a <;> simp [hp]
  simpa only [hceq, K_fn, Am71Fa1.J_fn] using hmain

lemma am71_core (hFa1 : Fa1Prop) (hFa2 : Fa2Prop) (hFa3 : Fa3Prop) :
    ∀ a : ℕ, 1 ≤ a → Summable (fun d : ℕ => c_fn a d / (d : ℝ)) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ δ ε : ℝ, 0 < δ → δ < 3 / 11 → 0 < ε →
    ∃ U : ℝ, 2 ≤ U ∧ ∀ X H : ℝ, U ≤ X → X ^ δ ≤ H → H ≤ X ^ (6 / 11 - δ) →
    let V := fun x : ℝ => ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, v_fn a n) - H * m_fn a) ^ 2
    |(∫ x in Set.Icc X (2 * X), V x) / (X * Real.sqrt H) - A| ≤ ε := by
  intro a ha
  obtain ⟨hsumm, hFa3_tail⟩ := hFa3 a ha
  obtain ⟨A, hA_pos, hFa2_lim⟩ := hFa2 a ha
  refine ⟨hsumm, A, hA_pos, ?_⟩
  intro δ ε hδ hδ3 hε
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := by unfold ε'; positivity
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_1 : ε' ≤ 1 := min_le_right _ _
  let BM : ℝ := A + 1
  have hBM : 0 < BM := by unfold BM; linarith
  let η3 : ℝ := min 1 ((ε' / (6 * (2 * Real.sqrt BM + 1))) ^ 2)
  have hη3 : 0 < η3 := by unfold η3; positivity
  obtain ⟨D2, hD2_ge, hD2⟩ := hFa2_lim (ε' / 3) (by positivity)
  obtain ⟨D3, hD3_ge, hD3⟩ := hFa3_tail δ η3 hδ hδ3 hη3
  set D : ℕ := max D2 D3
  have hD1 : 1 ≤ D := hD2_ge.trans (le_max_left _ _)
  obtain ⟨H0, hH0_ge, hH0⟩ := hD2 D (le_max_left _ _)
  obtain ⟨U3, hU3_ge, hU3⟩ := hD3 D (le_max_right _ _)
  set I : Finset ℕ := Finset.Icc 1 D
  set Fbox : Finset (ℕ × ℕ) := I ×ˢ I
  set W : ℝ := 1 + ∑ d ∈ I, ∑ e ∈ I, |c_fn a d * c_fn a e|
  have hW_pos : 0 < W := by
    have hnn : 0 ≤ ∑ d ∈ I, ∑ e ∈ I, |c_fn a d * c_fn a e| :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    unfold W; linarith
  let ε1 : ℝ := ε' / (3 * W)
  have hε1 : 0 < ε1 := div_pos hε' (by linarith)
  have hex_U : ∀ p : ℕ × ℕ, ∃ Up : ℝ, 2 ≤ Up ∧
      (p ∈ Fbox → ∀ X H : ℝ, Up ≤ X → X ^ δ ≤ H → H ≤ X ^ (6 / 11 - δ) →
        |(∫ x in Set.Icc X (2 * X), Am71Fa1.E_fn p.1 H x * Am71Fa1.E_fn p.2 H x) / X - K_fn p.1 p.2 H| ≤
          ε1 * Real.sqrt H) := by
    intro p
    by_cases hp : p ∈ Fbox
    · obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      obtain ⟨Up, hUp_ge, hUp⟩ :=
        hFa1 p.1 p.2 (mem_Icc.mp hp1).1 (mem_Icc.mp hp2).1 δ ε1 hδ hδ3 hε1
      exact ⟨Up, hUp_ge, fun _ => hUp⟩
    · exact ⟨2, le_rfl, fun h => absurd h hp⟩
  choose Ufn hUfn_ge hUfn using hex_U
  set U1 : ℝ := 2 + ∑ p ∈ Fbox, Ufn p
  set U_H : ℝ := H0 ^ (1 / δ)
  set U : ℝ := max 2 (max U3 (max U1 U_H))
  refine ⟨U, le_max_left _ _, ?_⟩
  intro X H hX hHlo hHhi
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX_U3 : U3 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX_U1 : U1 ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hX_UH : U_H ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hH_ge_H0 : H0 ≤ H := by
    have hH0_pos : 0 < H0 := by linarith
    calc H0 = (H0 ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul hH0_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ X ^ δ := Real.rpow_le_rpow (by positivity) hX_UH hδ.le
      _ ≤ H := hHlo
  have hH0_pos : 0 < H := by linarith
  have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0_pos
  have hXsqH_pos : 0 < X * Real.sqrt H := mul_pos hX0 hsqH_pos
  have hX_each : ∀ p ∈ Fbox, Ufn p ≤ X := by
    intro p hp
    have hle : Ufn p ≤ ∑ q ∈ Fbox, Ufn q :=
      Finset.single_le_sum (fun q _ => by linarith [hUfn_ge q]) hp
    linarith
  let F (x : ℝ) : ℝ := (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, v_fn a n) - H * m_fn a
  let MD (x : ℝ) : ℝ := ∑ d ∈ I, c_fn a d * Am71Fa1.E_fn d H x
  let TD (x : ℝ) : ℝ := F x - MD x
  have hK_close : |(∑ d ∈ I, ∑ e ∈ I, c_fn a d * c_fn a e * K_fn d e H) / Real.sqrt H - A| ≤
      ε' / 3 := hH0 H hH_ge_H0
  have hTD_L2 : (∫ x in Set.Icc X (2 * X), TD x ^ 2) ≤ η3 * X * Real.sqrt H :=
    hU3 X H hX_U3 hHlo hHhi
  have hE_meas_bdd : ∀ d ∈ I, Measurable (Am71Fa1.E_fn d H) ∧
      ∃ Md : ℝ, 0 ≤ Md ∧ ∀ x ∈ Set.Icc X (2 * X), |Am71Fa1.E_fn d H x| ≤ Md := by
    intro d hd
    obtain ⟨hm, Md, hb⟩ := Am71Fa1.E_fn_int_bdd (mem_Icc.mp hd).1 (X := X) hH0_pos
    exact ⟨hm, Md, (abs_nonneg _).trans (hb X ⟨le_rfl, by linarith⟩), hb⟩
  have int_prod {f g : ℝ → ℝ} {Mf Mg : ℝ} (hmf : Measurable f) (hmg : Measurable g)
      (hMf : 0 ≤ Mf) (hbf : ∀ x ∈ Set.Icc X (2 * X), |f x| ≤ Mf)
      (hbg : ∀ x ∈ Set.Icc X (2 * X), |g x| ≤ Mg) :
      IntegrableOn (fun x => f x * g x) (Set.Icc X (2 * X)) :=
    Am71Fa1.integrable_of_meas_bdd (hmf.mul hmg) fun x hx => by
      rw [abs_mul]; exact mul_le_mul (hbf x hx) (hbg x hx) (abs_nonneg _) hMf
  have int_sq {f : ℝ → ℝ} {Mf : ℝ} (hmf : Measurable f) (hMf : 0 ≤ Mf)
      (hbf : ∀ x ∈ Set.Icc X (2 * X), |f x| ≤ Mf) :
      IntegrableOn (fun x => f x ^ 2) (Set.Icc X (2 * X)) :=
    Am71Fa1.integrable_of_meas_bdd (hmf.pow_const 2) fun x hx => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbf x hx) 2
  have hi_EE : ∀ d ∈ I, ∀ e ∈ I,
      IntegrableOn (fun x => c_fn a d * c_fn a e * (Am71Fa1.E_fn d H x * Am71Fa1.E_fn e H x))
        (Set.Icc X (2 * X)) := by
    intro d hd e he
    obtain ⟨hmd, Md, hMd0, hbd⟩ := hE_meas_bdd d hd
    obtain ⟨hme, Me, _, hbe⟩ := hE_meas_bdd e he
    exact (int_prod hmd hme hMd0 hbd hbe).const_mul _
  have hm_MD : Measurable MD := by
    unfold MD
    exact Finset.measurable_fun_sum I fun d hd => measurable_const.mul (hE_meas_bdd d hd).1
  have hb_MD_ex : ∃ M_MD : ℝ, 0 ≤ M_MD ∧ ∀ x ∈ Set.Icc X (2 * X), |MD x| ≤ M_MD := by
    have hch : ∀ d : ℕ, ∃ Md : ℝ, 0 ≤ Md ∧
        (d ∈ I → ∀ x ∈ Set.Icc X (2 * X), |Am71Fa1.E_fn d H x| ≤ Md) := by
      intro d
      by_cases hd : d ∈ I
      · obtain ⟨_, Md, hMd0, hbd⟩ := hE_meas_bdd d hd
        exact ⟨Md, hMd0, fun _ => hbd⟩
      · exact ⟨0, le_rfl, fun h => absurd h hd⟩
    choose Mfn hMfn0 hMfn using hch
    refine ⟨∑ d ∈ I, |c_fn a d| * Mfn d,
      sum_nonneg fun d _ => mul_nonneg (abs_nonneg _) (hMfn0 d), ?_⟩
    intro x hx
    unfold MD
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro d hd
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hMfn d hd x hx) (abs_nonneg _)
  obtain ⟨M_MD, hM_MD0, hb_MD⟩ := hb_MD_ex
  obtain ⟨hm_F, M_F, hb_F⟩ := F_fn_int_bdd a (X := X) (H := H)
  have hM_F0 : 0 ≤ M_F := (abs_nonneg _).trans (hb_F X ⟨le_rfl, by linarith⟩)
  have hm_TD : Measurable TD := hm_F.sub hm_MD
  have hb_TD : ∀ x ∈ Set.Icc X (2 * X), |TD x| ≤ M_F + M_MD := fun x hx =>
    (abs_sub _ _).trans (add_le_add (hb_F x hx) (hb_MD x hx))
  have hi_F2 := int_sq hm_F hM_F0 hb_F
  have hi_MD2 := int_sq hm_MD hM_MD0 hb_MD
  have hi_TD2 := int_sq hm_TD (add_nonneg hM_F0 hM_MD0) hb_TD
  have hi_MT := int_prod hm_MD hm_TD hM_MD0 hb_MD hb_TD
  have hMD_expand : (∫ x in Set.Icc X (2 * X), MD x ^ 2) =
      ∑ d ∈ I, ∑ e ∈ I, c_fn a d * c_fn a e *
        (∫ x in Set.Icc X (2 * X), Am71Fa1.E_fn d H x * Am71Fa1.E_fn e H x) := by
    have hpt : ∀ x, MD x ^ 2 = ∑ d ∈ I, ∑ e ∈ I,
        c_fn a d * c_fn a e * (Am71Fa1.E_fn d H x * Am71Fa1.E_fn e H x) := by
      intro x
      unfold MD
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    simp_rw [hpt]
    rw [integral_finsetSum I fun d hd => integrable_finsetSum I fun e he => hi_EE d hd e he]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [integral_finsetSum I fun e he => hi_EE d hd e he]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact integral_const_mul _ _
  have hMD_close_K : |(∫ x in Set.Icc X (2 * X), MD x ^ 2) / (X * Real.sqrt H) -
      (∑ d ∈ I, ∑ e ∈ I, c_fn a d * c_fn a e * K_fn d e H) / Real.sqrt H| ≤ ε' / 3 := by
    rw [hMD_expand]
    have hrew : (∑ d ∈ I, ∑ e ∈ I, c_fn a d * c_fn a e *
          (∫ x in Set.Icc X (2 * X), Am71Fa1.E_fn d H x * Am71Fa1.E_fn e H x)) / (X * Real.sqrt H) -
        (∑ d ∈ I, ∑ e ∈ I, c_fn a d * c_fn a e * K_fn d e H) / Real.sqrt H =
        ∑ d ∈ I, ∑ e ∈ I, c_fn a d * c_fn a e *
          (((∫ x in Set.Icc X (2 * X), Am71Fa1.E_fn d H x * Am71Fa1.E_fn e H x) / X - K_fn d e H) /
            Real.sqrt H) := by
      rw [Finset.sum_div, Finset.sum_div]
      simp_rw [Finset.sum_div]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hXne : X ≠ 0 := hX0.ne'
      have hsqne : Real.sqrt H ≠ 0 := hsqH_pos.ne'
      field_simp
    rw [hrew]
    calc
      |∑ d ∈ I, ∑ e ∈ I, c_fn a d * c_fn a e *
          (((∫ x in Set.Icc X (2 * X), Am71Fa1.E_fn d H x * Am71Fa1.E_fn e H x) / X - K_fn d e H) /
            Real.sqrt H)|
        ≤ ∑ d ∈ I, |∑ e ∈ I, c_fn a d * c_fn a e *
            (((∫ x in Set.Icc X (2 * X), Am71Fa1.E_fn d H x * Am71Fa1.E_fn e H x) / X - K_fn d e H) /
              Real.sqrt H)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ I, ∑ e ∈ I, |c_fn a d * c_fn a e *
            (((∫ x in Set.Icc X (2 * X), Am71Fa1.E_fn d H x * Am71Fa1.E_fn e H x) / X - K_fn d e H) /
              Real.sqrt H)| :=
          sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ I, ∑ e ∈ I, |c_fn a d * c_fn a e| * ε1 := by
          refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
          rw [abs_mul, abs_div, abs_of_pos hsqH_pos]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [div_le_iff₀ hsqH_pos]
          have hp : (d, e) ∈ Fbox := mem_product.mpr ⟨hd, he⟩
          exact hUfn (d, e) hp X H (hX_each (d, e) hp) hHlo hHhi
      _ = (∑ d ∈ I, ∑ e ∈ I, |c_fn a d * c_fn a e|) * ε1 := by simp_rw [← Finset.sum_mul]
      _ ≤ W * ε1 := mul_le_mul_of_nonneg_right (by unfold W; linarith) hε1.le
      _ = ε' / 3 := by unfold ε1; field_simp [hW_pos.ne']
  have hMD_close_A : |(∫ x in Set.Icc X (2 * X), MD x ^ 2) / (X * Real.sqrt H) - A| ≤
      2 * (ε' / 3) := by
    have htri := abs_add_le
      ((∫ x in Set.Icc X (2 * X), MD x ^ 2) / (X * Real.sqrt H) -
        (∑ d ∈ I, ∑ e ∈ I, c_fn a d * c_fn a e * K_fn d e H) / Real.sqrt H)
      ((∑ d ∈ I, ∑ e ∈ I, c_fn a d * c_fn a e * K_fn d e H) / Real.sqrt H - A)
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hMD_close_K, hK_close]
  have hMD_L2 : (∫ x in Set.Icc X (2 * X), MD x ^ 2) ≤ BM * X * Real.sqrt H := by
    have h1 := (abs_le.mp hMD_close_A).2
    have h2 : (∫ x in Set.Icc X (2 * X), MD x ^ 2) / (X * Real.sqrt H) ≤ BM := by
      unfold BM; linarith only [h1, hε'_le_1]
    have h3 := (div_le_iff₀ hXsqH_pos).mp h2
    linarith only [h3]
  have hF_sub_MD : (∫ x in Set.Icc X (2 * X), F x ^ 2) -
      (∫ x in Set.Icc X (2 * X), MD x ^ 2) =
      2 * (∫ x in Set.Icc X (2 * X), MD x * TD x) +
      (∫ x in Set.Icc X (2 * X), TD x ^ 2) := by
    rw [← integral_sub hi_F2 hi_MD2, ← integral_const_mul, ← integral_add (hi_MT.const_mul 2) hi_TD2]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    dsimp only
    unfold TD F
    ring
  have hCS := Am71Fa1.cauchy_schwarz_Icc (by positivity : 0 < BM * X * Real.sqrt H)
    (by positivity : 0 < η3 * X * Real.sqrt H) hi_MD2 hi_TD2 hi_MT hMD_L2 hTD_L2
  have hsq_fac : Real.sqrt (BM * X * Real.sqrt H) * Real.sqrt (η3 * X * Real.sqrt H) =
      Real.sqrt BM * Real.sqrt η3 * (X * Real.sqrt H) := by
    rw [mul_assoc BM, mul_assoc η3, Real.sqrt_mul hBM.le, Real.sqrt_mul hη3.le]
    have hsq := Real.mul_self_sqrt hXsqH_pos.le
    linear_combination Real.sqrt BM * Real.sqrt η3 * hsq
  rw [hsq_fac] at hCS
  have hTD_nn : 0 ≤ ∫ x in Set.Icc X (2 * X), TD x ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hF_close_MD : |(∫ x in Set.Icc X (2 * X), F x ^ 2) / (X * Real.sqrt H) -
      (∫ x in Set.Icc X (2 * X), MD x ^ 2) / (X * Real.sqrt H)| ≤ ε' / 3 := by
    rw [← sub_div, abs_div, abs_of_pos hXsqH_pos, div_le_iff₀ hXsqH_pos, hF_sub_MD]
    have htri := abs_add_le (2 * ∫ x in Set.Icc X (2 * X), MD x * TD x)
      (∫ x in Set.Icc X (2 * X), TD x ^ 2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hTD_nn] at htri
    have hsq_η3 : Real.sqrt η3 ≤ ε' / (6 * (2 * Real.sqrt BM + 1)) := by
      have hle : η3 ≤ (ε' / (6 * (2 * Real.sqrt BM + 1))) ^ 2 := min_le_right _ _
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    have hη3_le_sq : η3 ≤ Real.sqrt η3 := by
      have hle : η3 ≤ 1 := min_le_left _ _
      rw [Real.le_sqrt hη3.le hη3.le]
      nlinarith only [hle, hη3]
    have hcoef : 2 * Real.sqrt BM * Real.sqrt η3 + η3 ≤ ε' / 3 := by
      have h1 : 2 * Real.sqrt BM * Real.sqrt η3 + η3 ≤
          (2 * Real.sqrt BM + 1) * Real.sqrt η3 := by
        nlinarith only [hη3_le_sq, Real.sqrt_nonneg BM]
      calc
        2 * Real.sqrt BM * Real.sqrt η3 + η3
          ≤ (2 * Real.sqrt BM + 1) * Real.sqrt η3 := h1
        _ ≤ (2 * Real.sqrt BM + 1) * (ε' / (6 * (2 * Real.sqrt BM + 1))) :=
            mul_le_mul_of_nonneg_left hsq_η3 (by positivity)
        _ = ε' / 6 := by
            have hne : 2 * Real.sqrt BM + 1 ≠ 0 := by positivity
            field_simp
        _ ≤ ε' / 3 := by linarith only [hε']
    calc
      |2 * (∫ x in Set.Icc X (2 * X), MD x * TD x) + ∫ x in Set.Icc X (2 * X), TD x ^ 2|
        ≤ (2 * Real.sqrt BM * Real.sqrt η3 + η3) * (X * Real.sqrt H) := by
          linarith only [htri, hCS, hTD_L2]
      _ ≤ (ε' / 3) * (X * Real.sqrt H) := mul_le_mul_of_nonneg_right hcoef hXsqH_pos.le
  have hfin := abs_add_le
    ((∫ x in Set.Icc X (2 * X), F x ^ 2) / (X * Real.sqrt H) -
      (∫ x in Set.Icc X (2 * X), MD x ^ 2) / (X * Real.sqrt H))
    ((∫ x in Set.Icc X (2 * X), MD x ^ 2) / (X * Real.sqrt H) - A)
  rw [sub_add_sub_cancel] at hfin
  change |(∫ x in Set.Icc X (2 * X), F x ^ 2) / (X * Real.sqrt H) - A| ≤ ε
  linarith only [hfin, hF_close_MD, hMD_close_A, hε'_le_ε]

end Am71Proof
end

noncomputable section
namespace Am71Bridge

open MeasureTheory Finset

lemma fa3_to_prop (hFa3 : (
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)

let μ : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n:ℝ)
let E := fun (d : ℕ) (H x : ℝ) =>
  (∑ n ∈ Finset.Ioc ⌊x/d⌋₊ ⌊(x+H)/d⌋₊, (μ n)^2) - 6*H/(Real.pi^2*d)
∀ a : ℕ, 1 ≤ a → Summable (fun d : ℕ => c a d/(d:ℝ)) ∧
∀ δ ε : ℝ, 0 < δ → δ < 3/11 → 0 < ε →
∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
∃ U : ℝ, 2 ≤ U ∧ ∀ X H : ℝ, U ≤ X → X^δ ≤ H → H ≤ X^(6/11-δ) →
let T := fun x : ℝ =>
  (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+H⌋₊, v a n) - H*m a -
  (∑ d ∈ Finset.Icc 1 D, c a d * E d H x)
(∫ x in Set.Icc X (2*X), (T x)^2) ≤ ε*X*Real.sqrt H)) : Am71Proof.Fa3Prop := by
  dsimp only at hFa3
  intro a ha
  obtain ⟨hsumm, htail⟩ := hFa3 a ha
  have hveq (q : ℕ) : Am71Proof.v_fn a q =
      (if Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0) := by
    unfold Am71Proof.v_fn
    by_cases h : Squarefree q ∧ Nat.Coprime q a <;> simp [h]
  have hceq (n : ℕ) : Am71Proof.c_fn a n = (if n = 0 then 0 else
      ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p - 1) *
        ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)) := by
    unfold Am71Proof.c_fn
    split_ifs with h0
    · rfl
    · refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hp : p ∣ a <;> simp [hp]
  have hmeq : Am71Proof.m_fn a = 6 / Real.pi ^ 2 * ∑' d : ℕ,
      (if d = 0 then 0 else
        ∏ p ∈ d.primeFactors, (-1 : ℝ) ^ (d.factorization p - 1) *
          ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)) / (d : ℝ) := by
    unfold Am71Proof.m_fn
    simp_rw [hceq]
  refine ⟨by simpa only [hceq] using hsumm, ?_⟩
  intro δ ε hδ hδ3 hε
  obtain ⟨D₀, hD₀, hD⟩ := htail δ ε hδ hδ3 hε
  refine ⟨D₀, hD₀, fun D hDD => ?_⟩
  obtain ⟨U, hU, hXH⟩ := hD D hDD
  refine ⟨U, hU, fun X H hX hHlo hHhi => ?_⟩
  have hmain := hXH X H hX hHlo hHhi
  simpa only [hveq, hceq, hmeq, Am71Fa1.E_fn] using hmain

end Am71Bridge
end

theorem Conjectures.TriangleLogSaving.Am71 : (open MeasureTheory in
open scoped Classical in
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)

∀ a : ℕ, 1 ≤ a → Summable (fun d : ℕ => c a d/(d:ℝ)) ∧
 ∃ A : ℝ, 0 < A ∧ ∀ δ ε : ℝ, 0 < δ → δ < 3/11 → 0 < ε →
 ∃ U : ℝ, 2 ≤ U ∧ ∀ X H : ℝ, U ≤ X → X^δ ≤ H → H ≤ X^(6/11-δ) →
 let V := fun x : ℝ => ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+H⌋₊, v a n) - H*m a)^2
 |(∫ x in Set.Icc X (2*X), V x)/(X*Real.sqrt H)-A| ≤ ε) :=
  Am71Proof.am71_core (Am71Proof.fa1_to_prop riemannHypothesis)
    Am71Proof.fa2_to_prop (Am71Bridge.fa3_to_prop Conjectures.TriangleLogSaving.Fa3)
