import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBounds
import Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier.PrincipalSmoothShortMeanPositivePart

/- Adapted from SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier.PrincipalSmoothShortMeanPositivePart
   and SmoothTriplesTrianglePrimeTail.Principal.  Here the long mean comes from a separate
   hypothesis and the multiplicative function is the coprime restriction of F. -/

open Finset Real Filter MeasureTheory Principal
noncomputable section
namespace OrdinaryPairInput

private lemma powerTransfer {d : ℝ} (hden : |d| ≤ 1) {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {q : ℕ} (hq : 0 < q) {Z H R A B t : ℝ} (hz : 0 < Z) (hh : 1 ≤ H) (hr : 0 < R)
    (hqr : (q:ℝ) ≤ 4*H*R) (hhz : H ≤ Z*R)
    (hm : |win f Z (2*Z) - d*dens q * Z| ≤ A*Z*R)
    (hv : (∫ x in Z..2*Z, err f Z H t x ^ 2) ≤ B*Z*R^2) :
    (∫ x in Z..2*Z, |win f x (x+H) - d*win (mask q) x (x+H)|) ≤
      (2*B + A + 22)*Z*H*R := by
  have hh0 : 0 < H := by linarith
  let m := win f Z (2*Z)/Z
  have hm' : |m - d*dens q| ≤ A*R := by
    dsimp [m]
    rw [show win f Z (2*Z)/Z - d*dens q =
      (win f Z (2*Z) - d*dens q * Z)/Z by field_simp,
      abs_div, abs_of_pos hz, div_le_iff₀ hz]
    exact hm.trans (le_of_eq (by ring))
  have he := err_int hf hz hh0 t
  have hw := win_int (Z := Z) hf hh0
  have hc := (win_int (Z := Z) (mask01 q) hh0).const_mul d
  have hi : IntervalIntegrable
      (fun x => |win f x (x+H) - d*win (mask q) x (x+H)|) volume Z (2*Z) := by
    simpa only [Real.norm_eq_abs] using (hw.sub hc).norm
  have hA := he.const_mul (2*H/R)
  have hB : IntervalIntegrable (fun _ => H*m + (A+16+4)*H*R) volume Z (2*Z) :=
    intervalIntegrable_const
  apply (intervalIntegral.integral_mono_on (by linarith : Z ≤ 2*Z) hi
    ((hA.add hB).sub hw) ?_).trans
  · rw [intervalIntegral.integral_sub (hA.add hB) hw, intervalIntegral.integral_add hA hB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hv' : (2*H/R) * (∫ x in Z..2*Z, err f Z H t x ^ 2) ≤ 2*B*Z*H*R := by
      apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*H/R)).trans
      exact le_of_eq (by field_simp)
    have hmZ : m * Z = win f Z (2*Z) := div_mul_cancel₀ _ hz.ne'
    have hl := conservation hf hz hh
    rw [← hmZ] at hl
    linarith only [hv',hl,mul_le_mul_of_nonneg_left hhz hh0.le]
  · intro x hx
    apply pointwise (e := err f Z H t x) (m := m) (A := A+16) hh0 hr
    · apply (short_le hf hz hh0 t x).trans
      have h1 : 1/Z ≤ R := (div_le_iff₀ hz).mpr (by linarith)
      dsimp [m]
      rw [add_div, mul_add H]
      linarith only [mul_le_mul_of_nonneg_left h1 hh0.le]
    · have h0 := mask_win hq (hz.le.trans hx.1) (show x ≤ x+H by linarith)
      rw [show x+H-x = H by ring] at h0
      have hs := hden
      rw [show H*m - d*win (mask q) x (x+H) =
        H*(m - d*dens q) - d*(win (mask q) x (x+H) - dens q * H) by ring]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos hh0]
      have hl := mul_le_mul_of_nonneg_left hm' hh0.le
      have hu := mul_le_mul hs h0 (abs_nonneg _) (by norm_num)
      linarith only [hl,hu,hqr]

theorem principal_aux (t : ℝ) (ht : 0 ≤ t)
    (hlong : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (Z : ℝ) (q : ℕ), 0 < Z → |log (Z/X)| ≤ (log X)^(1/3:ℝ) →
      0 < q → (q : ℝ) ≤ (log X)^(1/1000:ℝ) →
      |win (fun n => if Nat.Coprime n q then F X t n else 0) Z (2*Z) -
        center X t * dens q * Z| ≤ A*Z/(log X)^(1/3:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Z H : ℝ, 0 < Z → |log (Z/X)| ≤ (log X) ^ (1/3 : ℝ) →
      100 ≤ H → log H ≤ (log X) ^ (1/1000 : ℝ) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ log H →
      let s : ℝ := center X t
      let f : ℕ → ℝ := F X t
      let a : ℕ → ℝ := fun n => if Nat.Coprime n q then f n - s else 0
      (∫ x in Z..2*Z, |∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+H⌋₊, a n|) ≤
        C * Z * H * (log H) ^ (-4/5 : ℝ) := by
  have varBound := Conjectures.Erdos.EpsMrtL2ShortVariance
  obtain ⟨B,hB,hv⟩ := varBound
  obtain ⟨A,hA,hlong⟩ := hlong
  have hwlim : Tendsto (fun X : ℝ => (log X)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_log_atTop
  refine ⟨2*(B*26) + A + 22, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hwlim.eventually (eventually_ge_atTop 10), hlong] with X hx hl hw hlongX
  intro Z H hz hlog hh htH q hq hqt
  let W := (log X)^(1/3:ℝ)
  let R := (log H)^(-4/5:ℝ)
  change 10 ≤ W at hw
  change 1 ≤ log X at hl
  have hw0 : 0 < W := by linarith only [hw]
  have hw3 : W^3 = log X := by
    unfold W
    rw [← rpow_mul_natCast (by linarith : 0 ≤ log X),
      show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num, rpow_one]
  have htw : log H ≤ W := htH.trans (rpow_le_rpow_of_exponent_le hl (by norm_num))
  have hh0 : 0 < H := by linarith only [hh]
  obtain ⟨hlz,_,hhw,_⟩ := geometry hx hz hw hw3 hlog hh0 htw
  obtain ⟨hr,hrw,htr,hrate⟩ := rate hh hl htH hlz
  have hhz : H ≤ Z*R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hrw hz.le)
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hw0).mpr hhw
  have hhz' : H ≤ Z := by nlinarith only [hw,hh0,hhw]
  let v : ℕ → ℝ := fun n => if Nat.Coprime n q then F X t n else 0
  have hlong' : |win v Z (2*Z) - center X t * dens q * Z| ≤ A*Z*R := by
    apply (hlongX Z q hz hlog hq (hqt.trans htH)).trans
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hrw (by positivity)
  have hv01 (n : ℕ) : v n ∈ Set.Icc (0:ℝ) 1 := by
    dsimp only [v]
    split
    · exact F_range X t ht n
    · exact ⟨le_rfl, zero_le_one⟩
  have hv1 : (v 1 : ℂ) = 1 := by simp [v, F_one X t]
  have hvn (n : ℕ) : ‖(v n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv01 n).1]
    exact (hv01 n).2
  have hvm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) :
      (v (a*b) : ℂ) = (v a : ℂ) * (v b : ℂ) := by
    simp only [v, Nat.coprime_mul_iff_left, F_mul X t a b hc ha hb]
    by_cases h1 : a.Coprime q
    · rw [ite_eq_left h1]
      by_cases h2 : b.Coprime q
      · rw [ite_eq_left h2, ite_eq_left ⟨h1,h2⟩, Complex.ofReal_mul]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2), Complex.ofReal_zero, mul_zero]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), Complex.ofReal_zero, zero_mul]
  obtain ⟨τ,_,hv'⟩ := hv Z H (by linarith only [hh]) hhz' (fun n => (v n : ℂ))
    hv1 (fun n _ => hvn n) hvm
  have hv'' : (∫ x in Z..2*Z, err v Z H τ x ^ 2) ≤ (B*26)*Z*R^2 := by
    simp only [err, closed, approxMean, twist, wave, Complex.ofReal_sum]
    apply hv'.trans
    exact (mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ B*Z)).trans
      (le_of_eq (by unfold R; ring))
  have hden : |center X t| ≤ 1 := by
    have h := center_range X t ht hx
    rw [abs_of_nonneg h.1]
    exact h.2
  have bound := powerTransfer hden hv01 hq hz (by linarith only [hh] : 1 ≤ H) hr
    (hqt.trans htr) hhz hlong' hv''
  intro s f g
  have hs (n : ℕ) : g n = v n - center X t * mask q n := by
    dsimp only [g,f,s,v,mask]
    split_ifs <;> ring
  simp_rw [hs, sum_sub_distrib, ← mul_sum]
  exact bound

end OrdinaryPairInput
