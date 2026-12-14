import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleExpand
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleCoeff
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicModels

/- TwoPoleLocal -/
section

/-! Control the difference of the two squared moduli before integrating.
Using the first moment of the Dirichlet kernel square avoids an additional
cutoff on the central part of each arc. -/

namespace Lin2.Pole
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

private theorem norm_step (x y : ℂ) :
    |‖x‖^2 - ‖y‖^2| ≤ ‖x-y‖ * (‖x‖+‖y‖) := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity) |>.trans_eq
    (mul_comm _ _)

private theorem norm_step_weighted (x y : ℂ) {T : ℝ} (ht : 0 < T) :
    |‖x‖^2 - ‖y‖^2| ≤ (1+T) * ‖x-y‖^2 + 1/T * ‖y‖^2 := by
  refine (norm_step x y).trans ?_
  have htri : ‖x‖+‖y‖ ≤ ‖x-y‖+2*‖y‖ := by linarith only [norm_sub_norm_le x y]
  refine (mul_le_mul_of_nonneg_left htri (norm_nonneg _)).trans ?_
  field_simp
  nlinarith only [sq_nonneg (T*‖x-y‖ - ‖y‖)]

def weight (H : ℕ) (W : ℕ → ℝ) (d : ℕ) : ℝ := budget H W * (2 * (1 / (d.totient:ℝ)))

private theorem square_gap {H d a : ℕ} (hH : 0 < H) (hd : 0 < d) (ha : a ∈ nums H d)
    (L : ℕ) (W : ℕ → ℝ) (b : Bool) (u : ℝ) :
    ‖ampli H L W b d (center H d a)‖^2 ≤ weight H W d ^ 2 ∧
    |‖moved H L W b d (center H d a) u‖^2 - ‖ampli H L W b d (center H d a)‖^2| ≤
      weight H W d ^ 2 * (64 * (2:ℝ)^L) * |u| := by
  have hzero := moved_le hH hd ha L W b 0
  rw [moved_zero] at hzero
  refine ⟨pow_le_pow_left₀ (norm_nonneg _) hzero 2, ?_⟩
  refine (norm_step _ _).trans ?_
  refine (mul_le_mul (moved_gap hH hd ha L W b u) (add_le_add (moved_le hH hd ha L W b u)
    hzero) (by positivity) (mul_nonneg (budget_nonneg H W) (by positivity))).trans_eq ?_
  unfold weight
  ring

private theorem local_gap {H d a : ℕ} (hH : 0 < H) (hd : 0 < d) (ha : a ∈ nums H d)
    {W : ℕ → ℝ} (hw : Function.Periodic W H) (N : ℕ) (b : Bool) (u : ℝ)
    {T : ℝ} (ht : 0 < T) :
    |‖twice N W b (center H d a+u)‖^2 -
      ‖ampli H (len N) W b d (center H d a)‖^2 * ‖kernel N u‖^2| ≤
      (1+T) * (4 * H * budget H W ^ 2) *
        (∑ j ∈ range H, ‖res H N d (center H d a) j u‖^2) +
      1/T * weight H W d ^ 2 * ‖kernel N u‖^2 +
      weight H W d ^ 2 * (64 * (2:ℝ)^(len N)) * (|u| * ‖kernel N u‖^2) := by
  let m := moved H (len N) W b d (center H d a) u
  refine (abs_sub_le _ (‖m * kernel N u‖^2) _).trans (add_le_add ?_ ?_)
  · refine (norm_step_weighted _ _ ht).trans (add_le_add ?_ ?_)
    · rw [mul_assoc (1+T)]
      exact mul_le_mul_of_nonneg_left (res_bound hH hw _ _ _ _ _) (by positivity)
    · rw [norm_mul, mul_pow, mul_assoc (1/T)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (moved_le hH hd ha _ _ _ _) 2)
        (sq_nonneg _)) (by positivity)
  · rw [norm_mul, mul_pow, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖kernel N u‖),
      ← mul_assoc _ |u|]
    exact mul_le_mul_of_nonneg_right (square_gap hH hd ha _ _ _ _).2 (sq_nonneg _)

private lemma integrate_gap {r A B C M : ℝ} {f g e : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hb : ∀ u : ℝ, |f u - M * g u| ≤ A * e u + B * g u + C * (|u| * g u)) :
    |(∫ u in Set.Icc (-r) r, f u) - M * (∫ u in Set.Icc (-r) r, g u)| ≤
      A * (∫ u in Set.Icc (-r) r, e u) + B * (∫ u in Set.Icc (-r) r, g u)
        + C * (∫ u in Set.Icc (-r) r, |u| * g u) := by
  let S := Set.Icc (-r) r
  have hA : IntegrableOn (fun u => A * e u) S := (he.integrableOn_Icc.const_mul A)
  have hB : IntegrableOn (fun u => B * g u) S := (hg.integrableOn_Icc.const_mul B)
  have hC : IntegrableOn (fun u => C * (|u| * g u)) S :=
    (continuous_id'.abs.mul hg).integrableOn_Icc.const_mul C
  have hAB : IntegrableOn (fun u => A * e u + B * g u) S := hA.add hB
  simp only [← integral_const_mul]
  rw [← integral_sub hf.integrableOn_Icc (hg.integrableOn_Icc.const_mul M),
    ← integral_add hA hB, ← integral_add hAB hC]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono (hf.sub (continuous_const.mul hg)).abs.integrableOn_Icc
    ((hA.add hB).add hC) hb

private lemma integrated {H d a : ℕ} (hH : 0 < H) (hd : 0 < d) (ha : a ∈ nums H d)
    {W : ℕ → ℝ} (hw : Function.Periodic W H) (N : ℕ) (b : Bool)
    {T : ℝ} (ht : 0 < T) :
    |(∫ u in window N d, ‖twice N W b (center H d a+u)‖^2) -
      ‖ampli H (len N) W b d (center H d a)‖^2 * (∫ u in window N d, ‖kernel N u‖^2)| ≤
      (1+T) * (4 * H * budget H W ^ 2) *
        (∑ j ∈ range H, ∫ u in window N d, ‖res H N d (center H d a) j u‖^2) +
      1/T * weight H W d ^ 2 * (∫ u in window N d, ‖kernel N u‖^2) +
      weight H W d ^ 2 * (64 * (2:ℝ)^(len N)) *
        (∫ u in window N d, |u| * ‖kernel N u‖^2) := by
  have her (j : ℕ) : Continuous (fun u => ‖res H N d (center H d a) j u‖^2) :=
    (res_cont H N d _ j).norm.pow 2
  have hfi (j : ℕ) (_ : j ∈ range H) :
      IntegrableOn (fun u => ‖res H N d (center H d a) j u‖^2) (window N d) :=
    (her j).integrableOn_Icc
  rw [← integral_finsetSum _ hfi]
  exact integrate_gap (((twice_cont N W b).comp (continuous_const.add continuous_id')).norm.pow 2)
    ((kernel_cont N).norm.pow 2) (continuous_finsetSum _ fun j _ => her j)
    (fun u => local_gap hH hd ha hw N b u ht)

private lemma price {X E G F T M C R n y z : ℝ}
    (ht : 0 < T) (hm : 0 ≤ M) (hm' : M ≤ C^2)
    (h₁ : |X - M * F| ≤ E + 1/T * C^2 * F + C^2 * (64*y) * G)
    (h₂ : n - n/T ≤ F) (h₃ : F ≤ n) (h₄ : G ≤ 256 * z)
    (hy : 0 ≤ y) (hz : y*z ≤ n/T) (hR : n/T = R) :
    |X - M*n| ≤ E + 16386 * C^2 * R := by
  have hD : |M*F-M*n| ≤ C^2 * R := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hm, abs_of_nonpos (sub_nonpos.mpr h₃)]
    exact mul_le_mul hm' (by linarith only [h₂,hR]) (by linarith only [h₃]) (sq_nonneg _)
  refine (abs_sub_le X (M*F) (M*n)).trans ((add_le_add h₁ hD).trans ?_)
  have hA : 1/T * C^2 * F ≤ C^2 * R := by
    rw [← hR, show 1/T * C^2 * F = C^2 * (F/T) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₃ ht.le) (sq_nonneg _)
  have hB : C^2 * (64*y) * G ≤ 16384 * C^2 * R := by
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ C^2 * (64*y))).trans ?_
    rw [show C^2 * (64*y) * (256*z) = 16384 * C^2 * (y*z) by ring]
    exact mul_le_mul_of_nonneg_left (hz.trans_eq hR) (by positivity)
  linarith only [hA,hB]

def err (H N d a j : ℕ) : ℝ :=
  ∫ u in window N d, ‖res H N d (center H d a) j u‖^2

def charge (H N : ℕ) (W : ℕ → ℝ) (b : Bool) (d a : ℕ) : ℝ :=
  (∫ u in window N d, ‖twice N W b (center H d a+u)‖^2) -
    ‖ampli H (len N) W b d (center H d a)‖^2 * (N:ℝ)

theorem charge_bound {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ} (hw : Function.Periodic W H)
    (b : Bool) : ∀ᶠ N : ℕ in atTop, ∀ d ∈ Icc 1 (cutoff N), ∀ a ∈ nums H d,
      |charge H N W b d a| ≤
        (1+Real.log N ^ 5) * (4 * H * budget H W ^ 2) * (∑ j ∈ range H, err H N d a j) +
        16386 * weight H W d ^ 2 * ((N:ℝ) / Real.log N ^ 5) := by
  filter_upwards [window_mass] with N hN d hd a ha
  obtain ⟨_,hl,hy,hf⟩ := hN
  have hp : 0 < Real.log N := zero_lt_one.trans_le hl
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  obtain ⟨h₂,h₃,h₄⟩ := hf d hd
  exact price (by positivity) (sq_nonneg _) (square_gap hH hd0 ha (len N) W b 0).1
    (integrated hH hd0 ha hw N b (T := Real.log N ^ 5) (by positivity)) h₂ h₃ h₄
    (by positivity) hy rfl

end
end Lin2.Pole

end

/- TwoPoleRawLocal -/
section

/-!
The comparison follows the #2753 team's ArcLocal in
BlueLinnikSubpowerTripleVariance.ArcSteps. For a center that is not
in lowest terms we retain the complete periodic Fourier coefficient.
-/

open private GBLin.Arc.model_mass GBLin.Arc.periodic_bound_Icc GBLin.Arc.model_per
  from Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcSteps

namespace Lin2.Pole
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance GBLin.Arc
noncomputable section

theorem coeff_close (N q : ℕ) (a : ℤ) (h : 0 < q)
    (u : ℝ) (hu : |u| ≤ 1 / (2 * (q:ℝ))) :
    ‖sharpSum N (model q) ((a:ℝ)/q + u) -
      coeff q ((a:ℝ)/q) * kernel N u‖ ≤ 8 * (q:ℝ) := by
  let z := coeff q ((a:ℝ)/q)
  let f (n : ℕ) := (model q n : ℂ) * phase ((n:ℝ) * ((a:ℝ)/q)) - z
  have hp (n : ℕ) : f (n+q) = f n := by unfold f; rw [GBLin.Arc.model_per q h]
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have hsum : (q:ℂ) * z =
      ∑ n ∈ range q, (model q n:ℂ) * phase ((n:ℝ) * ((a:ℝ)/q)) :=
    mul_inv_cancel_left₀ hq _
  have hz : ∑ n ∈ range q, f n = 0 := by
    simp only [f, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hsum, sub_self]
  have hw : (q:ℝ) * ‖z‖ ≤ q := by
    rw [← Complex.norm_natCast (n := q), ← norm_mul, hsum]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_phase, mul_one, GBLin.Arc.model_mass q h, Complex.norm_natCast]
    exact le_rfl
  have hn : ∑ n ∈ range q, ‖f n‖ ≤ 2 * (q:ℝ) := by
    refine (sum_le_sum (s := range q) (fun n _ => norm_sub_le
      ((model q n : ℂ) * phase ((n:ℝ) * ((a:ℝ)/q))) z)).trans ?_
    simp only [norm_mul, norm_phase, mul_one, sum_add_distrib, GBLin.Arc.model_mass q h, sum_const,
      card_range, nsmul_eq_mul]
    linarith
  have hU : (q:ℝ) * |u| ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at hu
    linarith
  have hs : sharpSum N (model q) ((a:ℝ)/q + u) - z * kernel N u =
      ∑ i ∈ Icc 1 N, f i * phase ((i:ℝ)*u) := by
    rw [kernel, sharpSum, sharpSum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_add, phase_add, Complex.ofReal_one, one_mul]
    unfold f
    ring
  change ‖sharpSum N (model q) ((a:ℝ)/q + u) - z * kernel N u‖ ≤ _
  rw [hs]
  exact (GBLin.Arc.periodic_bound_Icc h hp hz hn u hU N).trans (by linarith)

theorem coeff_close_shifted {N H d : ℕ} (hh : 0 < H) (hd : 0 < d)
    (hn : 2 * (H:ℝ) ≤ Real.sqrt N) (a j : ℕ) {u : ℝ} (hu : u ∈ window N d) :
    ‖sharpSum N (model (H*d)) (center H d a + (j:ℝ)/H + u) -
      coeff (H*d) (center H d a + (j:ℝ)/H) * kernel N u‖ ≤ 8 * ((H*d:ℕ):ℝ) := by
  have eq : center H d a + (j:ℝ)/H = (((a+d*j:ℕ) : ℤ) : ℝ) / ((H*d:ℕ):ℝ) := by
    unfold center
    push_cast
    field_simp
  rw [eq]
  apply coeff_close _ _ _ (Nat.mul_pos hh hd)
  refine (abs_le.mpr hu).trans ?_
  unfold radius
  exact one_div_le_one_div_of_le (by positivity) (by
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg d)])

theorem split_error {N H d : ℕ} (hh : 0 < H) (hd : 0 < d)
    (hn : 2 * (H:ℝ) ≤ Real.sqrt N) (a j : ℕ) {u : ℝ} (hu : u ∈ window N d) :
    ‖SΛ N (center H d a + (j:ℝ)/H + u) -
      coeff (H*d) (center H d a + (j:ℝ)/H) * kernel N u‖ ^ 2 ≤
    2 * ‖E N (H*d) (center H d a + (j:ℝ)/H + u)‖^2 +
      128 * ((H*d:ℕ):ℝ)^2 := by
  have aux (x y z : ℂ) (t : ℝ) (hy : ‖y-z‖ ≤ 8*t) :
      ‖x-z‖^2 ≤ 2*‖x-y‖^2 + 128*t^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le_norm_sub_add_norm_sub x y z).trans
      (add_le_add_right hy _)) 2).trans ?_
    nlinarith [sq_nonneg (‖x-y‖ - 8*t)]
  have err (q : ℕ) (x : ℝ) : E N q x = SΛ N x - sharpSum N (model q) x := by
    simp only [E, SΛ, sharpSum, errorCoeff, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  rw [err]
  exact aux _ _ _ _ (coeff_close_shifted hh hd hn a j hu)

end
end Lin2.Pole

end

/- TwoPoleRawStep -/
section

/-!
Indicator translation as in Lin2.minor_shift. The step construction is adapted
from the #2753 team's LongModelStep in BlueLinnikSubpowerTripleVariance.DyadicModels.
Here the common width in the multiplied variable is H / sqrt N.
-/

namespace Lin2.Pole
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

private def near (H d N : ℕ) : Set ℝ :=
  {x | distZ (((H*d:ℕ):ℝ)*x) ≤ H/Real.sqrt N}

private theorem measurable_near (H d N : ℕ) : MeasurableSet (near H d N) := by
  have hc : Continuous fun x : ℝ => ((H*d:ℕ):ℝ)*x := continuous_const.mul continuous_id
  exact measurableSet_le (((AddCircle.continuous_mk' (1:ℝ)).comp hc).norm.measurable)
    measurable_const

private theorem near_shift {H d N : ℕ} (hH : 0 < H) (j : ℕ) (x : ℝ) :
    x + (j:ℝ)/H ∈ near H d N ↔ x ∈ near H d N := by
  have h : ((H*d:ℕ):ℝ) * (x+(j:ℝ)/H) = ((H*d:ℕ):ℝ)*x + (d*j) • (1:ℝ) := by
    rw [nsmul_eq_mul]
    push_cast
    field_simp
  simp only [near, Set.mem_ofPred_eq, h, distZ, AddCircle.coe_add, AddCircle.coe_nsmul,
    AddCircle.coe_period, smul_zero, add_zero]

private theorem integral_shift {H : ℕ} (hH : 0 < H) (d N j : ℕ)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    (∫ x in line ∩ near H d N, f (x + (j : ℝ) / H)) =
      ∫ x in line ∩ near H d N, f x := by
  classical
  let A := near H d N
  let c : ℝ := (j : ℝ) / H
  have ha : MeasurableSet A := measurable_near H d N
  have hp : Function.Periodic (A.indicator f) 1 := by
    intro x
    have hx : x + 1 ∈ A ↔ x ∈ A := by
      have h0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
      simpa only [div_self h0] using near_shift (d:=d) (N:=N) hH H x
    exact if_congr hx (hf x) rfl
  have hs : A.indicator (fun x => f (x + c)) = fun x => A.indicator f (x + c) := by
    funext x
    exact if_congr (near_shift (d:=d) (N:=N) hH j x).symm rfl rfl
  change (∫ x in Set.Ioc (0:ℝ) 1 ∩ A, f (x + c)) = ∫ x in Set.Ioc (0:ℝ) 1 ∩ A, f x
  rw [← setIntegral_indicator ha, ← setIntegral_indicator ha, hs,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm 1 c] using hp.intervalIntegral_add_eq c 0

private theorem step_length {N H d : ℕ} (hH : 0 < H)
    (hn : 32 * (H:ℝ) ≤ Real.sqrt N) (hd : (d:ℝ) ≤ Real.sqrt N) :
    ∃ J : ℕ, 0 < J ∧ H*d*J ≤ N ∧
      (H:ℝ)/Real.sqrt N ≤ 1/(16*(J:ℝ)) ∧
      1/(J:ℝ) ≤ 32 * (H:ℝ)/Real.sqrt N := by
  let y := Real.sqrt N / (16 * (H:ℝ))
  let J := ⌊y⌋₊
  have hp : (0:ℝ) < H := by positivity
  have hs : 0 < Real.sqrt N := by linarith
  have hy : 1 ≤ y := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hJ : 1 ≤ J := Nat.le_floor (by simpa only [Nat.cast_one] using hy)
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hJp : (0:ℝ) < J := by positivity
  have hJ' : (J:ℝ) ≤ y := Nat.floor_le (zero_le_one.trans hy)
  have hJ'' : y ≤ 2 * (J:ℝ) := by linarith only [hj, Nat.lt_floor_add_one y]
  have hy' := (le_div_iff₀ (by positivity)).mp hJ'
  refine ⟨J,hJ,?_,?_,?_⟩
  · have hle : (H:ℝ) * J ≤ Real.sqrt N := by linarith
    have hq := mul_le_mul hle hd (Nat.cast_nonneg _) hs.le
    rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _), mul_right_comm] at hq
    exact_mod_cast hq
  · rw [div_le_div_iff₀ hs (by positivity)]
    linarith only [hy']
  · rw [div_le_div_iff₀ hJp hs]
    linarith only [(div_le_iff₀ (by positivity)).mp hJ'']

theorem step_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ N H d j : ℕ, 0 < H → 0 < d → 0 < N →
      32 * (H:ℝ) ≤ Real.sqrt N → (d:ℝ) ≤ Real.sqrt N →
      (∫ x in {x | x ∈ line ∧ distZ (((H*d:ℕ):ℝ)*x) ≤ H/Real.sqrt N},
        ‖E N (H*d) (x+(j:ℝ)/H)‖^2) ≤ C * H * Real.sqrt N * logScale N ^ 5 := by
  obtain ⟨C,hC,hstep⟩ := GBLin.LongArc.step_bound
  refine ⟨32*C,by positivity,?_⟩
  intro N H d j hH hd hN hn hd'
  obtain ⟨J,hJ,hqJ,hJr,hJs⟩ := step_length hH hn hd'
  have hl : 0 ≤ logScale N := zero_le_one.trans (one_le_logScale hN)
  have hs : 0 < Real.sqrt N := by positivity
  have hp : Function.Periodic (fun t => ‖E N (H*d) t‖ ^ 2) 1 := by
    intro t
    simp only [E, GBLin.LongArc.sharp_periodic N (errorCoeff (H*d)) t]
  refine (integral_shift hH d N j hp).trans_le ?_
  refine (hstep N (H*d) J (Nat.mul_pos hH hd) hJ hqJ (line ∩ near H d N)
    (measurableSet_Ioc.inter (measurable_near _ _ _)) Set.inter_subset_left
    fun _ hx => le_trans hx.2 hJr).trans ?_
  rw [div_eq_mul_one_div]
  refine (mul_le_mul_of_nonneg_left hJs (by positivity : 0 ≤ C * (N:ℝ) * logScale N ^ 5)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]

end
end Lin2.Pole

end

/- TwoPoleRawScale -/
section

/-! Integral and scale estimates for the error of the periodic model.
The constant-error integration follows the #2753 team's LongModel in
BlueLinnikSubpowerTripleVariance.DyadicModels. -/

namespace Lin2.Pole
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped Topology

private theorem window_error {H d N : ℕ} (hH : 0 < H) (hd : 0 < d)
    (hn : 2 * (H:ℝ) ≤ Real.sqrt N) (a j : ℕ) :
    (∫ u in window N d,
      ‖SΛ N (center H d a + (j:ℝ)/H + u) -
        coeff (H*d) (center H d a + (j:ℝ)/H) * kernel N u‖^2) ≤
      2 * (∫ u in window N d, ‖E N (H*d) (center H d a + u + (j:ℝ)/H)‖^2)
        + 2 * radius N d * (128 * ((H*d:ℕ):ℝ)^2) := by
  have hi : Continuous fun u : ℝ => ‖SΛ N (center H d a + (j:ℝ)/H + u) -
      coeff (H*d) (center H d a + (j:ℝ)/H) * kernel N u‖^2 :=
    (((continuous_sharpSum N ArithmeticFunction.vonMangoldt).comp
      (continuous_const.add continuous_id)).sub (continuous_const.mul
        (continuous_sharpSum N (fun _ => 1)))).norm.pow 2
  have hc : Continuous fun u : ℝ => 2 * ‖E N (H*d) (center H d a + u + (j:ℝ)/H)‖^2 :=
    continuous_const.mul (((continuous_sharpSum N (errorCoeff (H*d))).comp
      ((continuous_const.add continuous_id).add continuous_const)).norm.pow 2)
  have hr : 0 ≤ radius N d := by unfold radius; positivity
  calc
    _ ≤ ∫ u in window N d, 2 * ‖E N (H*d) (center H d a + u + (j:ℝ)/H)‖^2 +
        128 * ((H*d:ℕ):ℝ)^2 := by
      apply setIntegral_mono_on hi.integrableOn_Icc
        (hc.add continuous_const).integrableOn_Icc measurableSet_Icc
      intro u hu
      simp only [Pi.add_apply]
      rw [add_right_comm (center H d a) u]
      exact split_error hH hd hn a j hu
    _ = _ := by
      rw [window, integral_add hc.integrableOn_Icc continuous_const.integrableOn_Icc,
        integral_const_mul, setIntegral_const, Real.volume_real_Icc, sub_neg_eq_add,
        ← two_mul, max_eq_left (by positivity), smul_eq_mul]

theorem denominator_error {H d N : ℕ} (hH : 0 < H) (hd : 0 < d)
    (hN : 0 < N) (hn : 2 * (H:ℝ) ≤ Real.sqrt N) (hd' : (d:ℝ) ≤ Real.sqrt N) (j : ℕ)
    {C : ℝ} (he : (∑ a ∈ nums H d,
      ∫ u in window N d, ‖E N (H*d) (center H d a + u + (j:ℝ)/H)‖^2) ≤
        C * H * Real.sqrt N * logScale N ^ 5) :
    (∑ a ∈ nums H d, ∫ u in window N d,
      ‖SΛ N (center H d a + (j:ℝ)/H + u) -
        coeff (H*d) (center H d a + (j:ℝ)/H) * kernel N u‖^2) ≤
      (2 * C * H + 256 * (H:ℝ)^3) * Real.sqrt N * logScale N ^ 5 := by
  have hc : ((nums H d).card:ℝ) ≤ ((H*d:ℕ):ℝ) := by
    exact_mod_cast ((card_filter_le _ _).trans_eq (card_range (H*d)) :
      (nums H d).card ≤ H*d)
  have hr : 0 ≤ radius N d := by unfold radius; positivity
  have hs : 0 < Real.sqrt N := by positivity
  refine (sum_le_sum (s:=nums H d) (fun a _ => window_error hH hd hn a j)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, add_mul, add_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_logScale hN)))
  rw [Nat.cast_mul, radius]
  field_simp
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg d) hd' 2]

theorem raw_scale {B : ℝ} (hB : 0 < B) : ∀ᶠ N : ℕ in atTop,
    (cutoff N:ℝ) * (B * Real.sqrt N * logScale N ^ 5) ≤ (N:ℝ) / Real.log N ^ 10 := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have he : 0 < 1/2 - expo := by unfold expo; norm_num
  have hlim : Tendsto (fun N : ℕ =>
      B * 4 ^ 5 * ((Real.log N)^15 / (N:ℝ)^(1/2-expo))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using
      (((isLittleO_log_rpow_rpow_atTop ((15:ℕ):ℝ) he).tendsto_div_nhds_zero).comp
        ht).const_mul (B * 4 ^ 5)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    hlim.eventually_lt_const (by norm_num : (0:ℝ)<1)] with N hN hlog hsmall
  change 1 ≤ Real.log N at hlog
  have hnr : 0 < (N:ℝ) := by positivity
  have hl : 0 < Real.log N := by linarith
  have hL : 0 ≤ logScale N := zero_le_one.trans (one_le_logScale hN)
  have hL' : logScale N ≤ 4 * Real.log N := by linarith only [logScale_le hN, hlog]
  have hc : (cutoff N:ℝ) ≤ (N:ℝ)^expo := Nat.floor_le (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (N:ℝ)^expo * (B * Real.sqrt N * (4*Real.log N)^5) * Real.log N^10 := by
      gcongr
    _ = (B * 4^5 * (Real.log N ^ 15 / (N:ℝ)^(1/2-expo))) * (N:ℝ) := by
      rw [Real.rpow_sub hnr, ← Real.sqrt_eq_rpow]
      field_simp
      rw [Real.sq_sqrt hnr.le]
    _ ≤ N := mul_le_of_le_one_left hnr.le hsmall.le

end Lin2.Pole

end
