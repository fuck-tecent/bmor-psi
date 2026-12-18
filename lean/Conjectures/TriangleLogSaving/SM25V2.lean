import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval


open MeasureTheory FourierTransform Filter Set
open scoped SchwartzMap FourierTransform Real

namespace Oversample25

noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

noncomputable def cut : 𝓢(ℝ, ℂ) :=
  (bump.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

noncomputable def K : 𝓢(ℝ, ℂ) := 𝓕 cut

noncomputable def E (v : ℝ) := Complex.exp (Complex.I * (v : ℂ))

theorem norm_E (v : ℝ) : ‖E v‖ = 1 := by
  simp [E, Complex.norm_exp]

set_option maxHeartbeats 1200000 in
theorem kernel_identity (c z : ℝ) (hc : |c| ≤ 1/4) :
    (∑' j : ℤ, K ((j:ℝ)-z) * E (2*π*c*((j:ℝ)-z))) = 1 := by
  let ψ : ℝ → ℂ := fun t => cut (t+c) * E (2*π*t*z)
  have hψc : HasCompactSupport ψ := by
    have hcut : HasCompactSupport (⇑cut) :=
      bump.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    exact (hcut.comp_homeomorph (Homeomorph.addRight c)).mul_right
  have hψd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := by
    have h1 := cut.smooth ⊤
    have h2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ => 2*π*t*z) :=
      (contDiff_const.mul contDiff_id).mul contDiff_const
    exact (h1.comp (contDiff_id.add contDiff_const)).mul
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2)).cexp
  let f := hψc.toSchwartzMap hψd
  have hs : (∑' j : ℤ, f (j:ℝ)) = 1 := by
    rw [tsum_eq_single 0]
    · have hc' : bump c = 1 := bump.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact hc)
      change (bump ((↑(0:ℤ):ℝ) + c) : ℂ) * E (2*π*(↑(0:ℤ):ℝ)*z) = 1
      simp [hc', E]
    · intro j hj
      have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
        exact_mod_cast (Int.one_le_abs hj)
      have hzero : bump ((j:ℝ)+c) = 0 := by
        apply bump.zero_of_le_dist
        rw [Real.dist_eq, sub_zero]
        change (1:ℝ)/2 ≤ _
        have ht := abs_sub ((j:ℝ)+c) c
        rw [add_sub_cancel_right] at ht
        linarith
      change (bump ((j:ℝ)+c) : ℂ) * E (2*π*(j:ℝ)*z) = 0
      rw [hzero, Complex.ofReal_zero, zero_mul]
  have ha (j : ℤ) : 𝓕 f (j:ℝ) = K ((j:ℝ)-z) * E (2*π*c*((j:ℝ)-z)) := by
    unfold K
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_mul_const]
    rw [← integral_add_right_eq_self (fun v : ℝ =>
      (Complex.exp (((-2*π*v*((j:ℝ)-z):ℝ):ℂ) * Complex.I) • cut v) *
        E (2*π*c*((j:ℝ)-z))) c]
    apply integral_congr_ae
    filter_upwards with t
    change Complex.exp _ • (cut (t+c) * E (2*π*t*z)) = _
    rw [smul_eq_mul, smul_eq_mul, E, E]
    rw [mul_left_comm, ← Complex.exp_add, mul_assoc _ (cut (t+c)) _, mul_left_comm _ (cut (t+c)),
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have he := f.tsum_eq_tsum_fourier 0
  simpa only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, ha, hs] using he.symm



set_option maxHeartbeats 600000 in
theorem moments (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℝ,
      Summable (fun j : ℤ => |(j:ℝ)-z|^d * ‖K ((j:ℝ)-z)‖) ∧
      (∑' j : ℤ, |(j:ℝ)-z|^d * ‖K ((j:ℝ)-z)‖) ≤ M := by
  let a := SchwartzMap.seminorm ℝ d 0 K
  let b := SchwartzMap.seminorm ℝ (d+2) 0 K
  have ha : 0 ≤ a := le_trans (by positivity) (K.norm_pow_mul_le_seminorm ℝ d 0)
  have hb : 0 ≤ b := le_trans (by positivity) (K.norm_pow_mul_le_seminorm ℝ (d+2) 0)
  let g : ℤ → ℝ := fun j => (if j = 0 then a else 0) +
    (2*a+2*b)*|(j:ℝ)|^(-(2:ℝ))
  have hg : Summable g := by
    have hsingle : Summable (fun j : ℤ => if j = 0 then a else 0) := by
      apply summable_of_ne_finset_zero (s := {0})
      intro j hj
      simpa using (ite_eq_right (by simpa using hj : j ≠ 0) : (if j = 0 then a else 0) = 0)
    exact hsingle.add ((Real.summable_abs_int_rpow (show (1:ℝ)<2 by norm_num)).mul_left _)
  refine ⟨1 + |∑' j, g j|, by positivity, ?_⟩
  intro z
  let e := Equiv.subRight ⌊z⌋
  have he : Summable (g ∘ e) := e.summable_iff.mpr hg
  have hle (j : ℤ) : |(j:ℝ)-z|^d * ‖K ((j:ℝ)-z)‖ ≤ (g ∘ e) j := by
    let t := (j:ℝ) - z
    let w := |t|^d * ‖K t‖
    have hw : 0 ≤ w := by unfold w; positivity
    have hw1 : w ≤ a := by
      simpa only [Real.norm_eq_abs] using K.norm_pow_mul_le_seminorm ℝ d t
    have hw2 : w*t^2 ≤ b := by
      calc
        _ = ‖t‖^(d+2) * ‖K t‖ := by
          unfold w
          rw [Real.norm_eq_abs, pow_add, sq_abs]; ring
        _ ≤ b := K.norm_pow_mul_le_seminorm ℝ (d+2) t
    have hw3 : w * |((e j):ℝ)|^2 ≤ 2*a+2*b := by
      have hr : |((e j):ℝ)|^2 ≤ 2 + 2*t^2 := by
        rw [sq_abs]
        have hr0 := Int.floor_le z
        have hr1 := Int.lt_floor_add_one z
        have heq : ((e j):ℝ) = t + (z - (⌊z⌋:ℝ)) := by
          change (((j-⌊z⌋:ℤ)):ℝ) = _
          rw [Int.cast_sub]
          unfold t
          ring
        rw [heq]
        nlinarith [sq_nonneg (t - (z-(⌊z⌋:ℝ)))]
      nlinarith [mul_le_mul_of_nonneg_left hr hw]
    change w ≤ (if e j = 0 then a else 0) + (2*a+2*b)*|((e j):ℝ)|^(-(2:ℝ))
    by_cases hj : e j = 0
    · rw [ite_eq_left hj]
      exact hw1.trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hj, zero_add, Real.rpow_neg (abs_nonneg _), Real.rpow_two, ← div_eq_mul_inv]
      have hj' : ((e j):ℝ) ≠ 0 := by exact_mod_cast hj
      exact (le_div_iff₀ (by positivity)).mpr hw3
  have hsum := Summable.of_nonneg_of_le (fun j => by positivity) hle he
  refine ⟨hsum, (hsum.tsum_le_tsum hle he).trans ?_⟩
  change (∑' j, g (e j)) ≤ _
  rw [e.tsum_eq g]
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)


theorem interpolate (n : ℕ) (b : Fin n → ℂ) (ξ : Fin n → ℝ)
    (l s u : ℝ) (hl : 0 < l) (hξ : ∀ i, |ξ i| ≤ l/2) :
    let W := fun u : ℝ => ∑ i, b i * E (ξ i * u)
    let x := fun j : ℤ => s + (j:ℝ)*π/l
    let z := (l/π)*(u-s)
    (∑' j : ℤ, K ((j:ℝ)-z) * W (x j)) = W u := by
  intro W x z
  obtain ⟨_, _, h0⟩ := moments 0
  have hK : Summable (fun j : ℤ => ‖K ((j:ℝ)-z)‖) := by
    simpa using (h0 z).1
  let g := fun (i : Fin n) (j : ℤ) => K ((j:ℝ)-z) * (b i * E (ξ i * x j))
  have hg : ∀ i ∈ Finset.univ, Summable (g i) := by
    intro i _
    apply Summable.of_norm_bounded (hK.mul_right ‖b i‖)
    intro j
    simp [g, norm_E]
  have hgj (j : ℤ) : K ((j:ℝ)-z) * W (x j) = ∑ i, g i j := by
    simp [W, g, Finset.mul_sum]
  simp_rw [hgj]
  rw [Summable.tsum_finsetSum hg]
  apply Finset.sum_congr rfl
  intro i _
  let c := ξ i / (2*l)
  have hc : |c| ≤ 1/4 := by
    unfold c
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*l)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [hξ i])
  have hid := kernel_identity c z hc
  calc
    (∑' j : ℤ, g i j) =
        ∑' j : ℤ, (K ((j:ℝ)-z) * E (2*π*c*((j:ℝ)-z))) * (b i * E (ξ i*u)) := by
      apply tsum_congr
      intro j
      have hphase : E (ξ i*x j) = E (2*π*c*((j:ℝ)-z)) * E (ξ i*u) := by
        unfold E
        rw [← Complex.exp_add]
        have hr : ξ i*x j = 2*π*c*((j:ℝ)-z) + ξ i*u := by
          unfold c x z
          field_simp [Real.pi_ne_zero]
          ring
        rw [hr, Complex.ofReal_add, mul_add]
      unfold g
      rw [hphase]
      ring
    _ = b i * E (ξ i * u) := by rw [tsum_mul_right, hid, one_mul]


theorem far_scale {l A B t : ℝ} (hl : 2 ≤ l) {d : ℕ}
    (hd : 2*(A+B) ≤ (d:ℝ)) (ht : Real.sqrt l ≤ π*|t|) :
    l^A ≤ (π^d*l^(-B)) * |t|^d := by
  have hl0 : 0 < l := by linarith
  have h₁ : l^(A+B) ≤ (π*|t|)^d := by
    calc
      _ ≤ l^((1/2:ℝ) * (d:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (Real.sqrt l)^d := by rw [Real.sqrt_eq_rpow, Real.rpow_mul_natCast hl0.le]
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht d
  calc
    _ = l^(A+B) * l^(-B) := by rw [← Real.rpow_add hl0]; ring_nf
    _ ≤ (π*|t|)^d * l^(-B) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem weighted_cs (S : Finset ℤ) (w y : ℤ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j ∈ S, w j*y j)^2 ≤ (∑ j ∈ S, w j) * ∑ j ∈ S, w j*(y j)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => Real.sqrt (w j))
    (fun j => Real.sqrt (w j)*y j)
  simp only [← mul_assoc, ← sq, Real.sq_sqrt (hw _), mul_pow] at h
  exact h

set_option maxHeartbeats 800000 in
theorem pointwise (l A B z M H : ℝ) (hl : 2 ≤ l) (hB : 0 < B)
    (d : ℕ) (hd : 2*(A+B) ≤ (d:ℝ))
    (S : Finset ℤ) (v : ℤ → ℂ) (hv : ∀ j, ‖v j‖ ≤ l^A)
    (hfar : ∀ j ∉ S, Real.sqrt l ≤ π*|(j:ℝ)-z|)
    (hM : Summable (fun j : ℤ => ‖K ((j:ℝ)-z)‖) ∧
           (∑' j : ℤ, ‖K ((j:ℝ)-z)‖) ≤ M)
    (hH : Summable (fun j : ℤ => |(j:ℝ)-z|^d * ‖K ((j:ℝ)-z)‖) ∧
           (∑' j : ℤ, |(j:ℝ)-z|^d * ‖K ((j:ℝ)-z)‖) ≤ H) :
    ‖∑' j : ℤ, K ((j:ℝ)-z) * v j‖^2 ≤
      2*M*(∑ j ∈ S, ‖K ((j:ℝ)-z)‖*‖v j‖^2) + 2*(π^d*H)^2*l^(-B) := by
  let w (j : ℤ) := ‖K ((j:ℝ)-z)‖
  let h (j : ℤ) := |(j:ℝ)-z|^d * w j
  let y (j : ℤ) := ‖v j‖
  let T := π^d*l^(-B)
  let g (j : ℤ) := if j ∈ S then w j*y j else 0
  have hl0 : 0 < l := by linarith
  have hT : 0 ≤ T := by unfold T; positivity
  have hw (j : ℤ) : 0 ≤ w j := norm_nonneg _
  have hp (j : ℤ) : 0 ≤ h j := mul_nonneg (by positivity) (hw j)
  have hg0 (j : ℤ) (hj : j ∉ S) : g j = 0 := by simp [g, hj]
  have hg : Summable g := summable_of_ne_finset_zero hg0
  have hts : Summable (fun j => T * h j) := hH.1.mul_left T
  have hwv (j : ℤ) : ‖K ((j:ℝ)-z) * v j‖ ≤ g j + T*h j := by
    rw [norm_mul]
    by_cases hj : j ∈ S
    · exact le_add_of_le_of_nonneg (by simp [g, hj, y, w]) (mul_nonneg hT (hp j))
    · rw [hg0 j hj, zero_add]
      calc
        _ ≤ w j * (T * |(j:ℝ)-z|^d) := mul_le_mul_of_nonneg_left
          ((hv j).trans (far_scale hl hd (hfar j hj))) (hw j)
        _ = T*h j := by unfold h; ring
  have hsum : Summable (fun j : ℤ => ‖K ((j:ℝ)-z) * v j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hwv (hg.add hts)
  let P := ∑ j ∈ S, w j * y j
  have hu : ‖∑' j : ℤ, K ((j:ℝ)-z) * v j‖ ≤ P + T*H := by
    refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hwv (hg.add hts)).trans ?_)
    rw [hg.tsum_add hts, tsum_eq_sum hg0, tsum_mul_left]
    apply add_le_add
    · exact le_of_eq (Finset.sum_congr rfl (fun j hj => by simp [g, hj]))
    · exact mul_le_mul_of_nonneg_left hH.2 hT
  have hc : P^2 ≤ M * ∑ j ∈ S, w j * y j ^ 2 := by
    apply (weighted_cs S w y hw).trans
    apply mul_le_mul_of_nonneg_right ((hM.1.sum_le_tsum S (fun j _ => hw j)).trans hM.2)
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hr : (T*H)^2 ≤ (π^d*H)^2*l^(-B) := by
    have hl1 : l^(-B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc
      _ = (π^d*H)^2 * (l^(-B))^2 := by unfold T; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [show 0 < l^(-B) by positivity]) (sq_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
  change (P + T*H)^2 ≤ 2*M*(∑ j ∈ S, w j*y j^2) + 2*(π^d*H)^2*l^(-B)
  nlinarith [sq_nonneg (P-T*H)]

end Oversample25


namespace Oversample25

theorem sample_set (k : ℝ → ℝ) (hk : HasCompactSupport k) (l s : ℝ) (hl : 2 ≤ l) :
    let x := fun j : ℤ => s + (j:ℝ)*Real.pi/l
    let P := fun j : ℤ => ∃ y ∈ tsupport k, |x j-y| ≤ 1/Real.sqrt l
    ∃ S : Finset ℤ, (∀ j, j ∈ S ↔ P j) ∧
      (∀ u ∈ tsupport k, ∀ j ∉ S, Real.sqrt l ≤ Real.pi*|(j:ℝ)-(l/Real.pi)*(u-s)|) := by
  classical
  intro x P
  have hL : 0 < l := by linarith
  have hs := Real.sqrt_pos.mpr hL
  have hp := Real.pi_pos
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport k) from hk).exists_bound_of_continuousOn
    (f := fun y : ℝ => y) continuousOn_id
  obtain ⟨N,hN⟩ := exists_nat_gt ((B+1/Real.sqrt l+|s|)*l/Real.pi)
  let S := (Finset.Icc (-(N:ℤ)) (N:ℤ)).filter P
  have iffS : ∀ j, j ∈ S ↔ P j := by
    intro j
    dsimp only [S]
    rw [Finset.mem_filter]
    refine ⟨And.right, fun hj => ⟨?_,hj⟩⟩
    obtain ⟨y,hy,hxy⟩ := hj
    have hy' : |y| ≤ B := by simpa only [Real.norm_eq_abs] using hB y hy
    have hu : |(j:ℝ)*Real.pi/l| ≤ B+1/Real.sqrt l+|s| := by
      dsimp [x] at hxy
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hxy).1, (abs_le.mp hxy).2,
        (abs_le.mp hy').1, (abs_le.mp hy').2, le_abs_self s, neg_le_abs s]
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos hL] at hu
    have hu' : |(j:ℝ)| ≤ N := ((le_div_iff₀ hp).2 ((div_le_iff₀ hL).1 hu)).trans hN.le
    have huZ : |j| ≤ (N:ℤ) := by exact_mod_cast hu'
    exact Finset.mem_Icc.mpr (abs_le.mp huZ)
  refine ⟨S, iffS, ?_⟩
  intro u hu j hj
  have hdist : 1 / Real.sqrt l < |x j - u| :=
    lt_of_not_ge (fun h => hj ((iffS j).2 ⟨u, hu, h⟩))
  have he : Real.pi * ((j:ℝ) - (l/Real.pi)*(u-s)) = l * (x j - u) := by
    dsimp [x]
    field_simp
    ring
  have ha := congrArg (fun r : ℝ => |r|) he
  rw [abs_mul,abs_of_pos hp,abs_mul,abs_of_pos hL] at ha
  rw [ha]
  have hb := mul_le_mul_of_nonneg_left hdist.le hL.le
  have hsq : l * (1/Real.sqrt l) = Real.sqrt l := by
    rw [←mul_div_assoc,mul_one,div_eq_iff hs.ne']
    nlinarith [Real.sq_sqrt hL.le]
  exact hsq.symm.le.trans hb

end Oversample25


open scoped SchwartzMap
open MeasureTheory

namespace Oversample25

theorem int_bound (K : 𝓢(ℝ, ℂ)) (k : ℝ → ℝ) (hk : Continuous k) (hkc : HasCompactSupport k)
    (hk0 : ∀ u, 0 ≤ k u) (Q : ℝ) (hQ : 0 ≤ Q) (hq : ∀ u, k u ≤ Q)
    (l s M T : ℝ) (hl : 2 ≤ l) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (S : Finset ℤ) (v : ℤ → ℂ) (W : ℝ → ℂ) (hW : Continuous W)
    (hbound : ∀ u ∈ tsupport k, ‖W u‖^2 ≤
      2*M*(∑ j ∈ S, ‖K ((j:ℝ)-(l/Real.pi)*(u-s))‖*‖v j‖^2) + T) :
    (∫ u : ℝ, k u*‖W u‖^2) ≤
      (2*M*Q*Real.pi*(∫ r : ℝ, ‖K r‖))/l*(∑ j ∈ S, ‖v j‖^2) + T*(∫ u : ℝ, k u) := by
  have hl' : 0 < l := by linarith
  let L := l / Real.pi
  have hL : 0 < L := div_pos hl' Real.pi_pos
  let f := fun (j : ℤ) (u : ℝ) => ‖K ((j:ℝ) - L * (u-s))‖ * ‖v j‖^2
  have hK : Integrable (fun u => ‖K u‖) := K.integrable.norm
  have hfi : ∀ j ∈ S, Integrable (f j) := by
    intro j _
    exact ((((hK.comp_sub_left (j:ℝ)).comp_mul_left' hL.ne').comp_sub_right s).mul_const _)
  have heval : ∀ j : ℤ, (∫ u : ℝ, f j u) =
      (Real.pi/l * (∫ r : ℝ, ‖K r‖)) * ‖v j‖^2 := by
    intro j
    dsimp only [f]
    rw [integral_mul_const,
      integral_sub_right_eq_self (fun x : ℝ => ‖K ((j:ℝ) - L * x)‖) s,
      Measure.integral_comp_mul_left (fun x : ℝ => ‖K ((j:ℝ) - x)‖) L,
      integral_sub_left_eq_self (fun x : ℝ => ‖K x‖) volume (j:ℝ),
      abs_of_pos (inv_pos.mpr hL), smul_eq_mul, show L⁻¹ = Real.pi/l from inv_div _ _]
  have hmain : Integrable (fun u => k u * ‖W u‖^2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · simp_rw [sq]
      exact hk.mul (hW.norm.mul hW.norm)
    · apply HasCompactSupport.intro (K := tsupport k) hkc
      intro u hu
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hu) _
  have hsum := (integrable_finsetSum S hfi).const_mul (2*M*Q)
  have herr : Integrable (fun u => T * k u) :=
    (hk.integrable_of_hasCompactSupport hkc).const_mul T
  calc
    _ ≤ ∫ u : ℝ, 2*M*Q*(∑ j ∈ S, f j u) + T * k u := by
      apply integral_mono hmain (hsum.add herr)
      intro u
      have hpos : 0 ≤ ∑ j ∈ S, f j u := by
        apply Finset.sum_nonneg
        intro j _
        exact mul_nonneg (norm_nonneg _) (sq_nonneg _)
      by_cases hu : u ∈ tsupport k
      · calc
          k u * ‖W u‖^2 ≤ k u * (2*M*(∑ j ∈ S, f j u) + T) :=
            mul_le_mul_of_nonneg_left (hbound u hu) (hk0 u)
          _ = 2*M*k u*(∑ j ∈ S, f j u) + T * k u := by ring
          _ ≤ 2*M*Q*(∑ j ∈ S, f j u) + T * k u :=
            by exact add_le_add (mul_le_mul_of_nonneg_right
                               (mul_le_mul_of_nonneg_left (hq u) (by positivity)) hpos) le_rfl
      · change k u * ‖W u‖^2 ≤ 2*M*Q*(∑ j ∈ S, f j u) + T * k u
        rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
        exact add_nonneg (mul_nonneg (by positivity) hpos) (mul_nonneg hT le_rfl)
    _ = _ := by
      rw [integral_add hsum herr, integral_const_mul, integral_const_mul,
        integral_finsetSum S hfi]
      simp_rw [heval]
      rw [← Finset.mul_sum]
      ring

end Oversample25



open Oversample25

set_option maxHeartbeats 1000000 in
theorem Conjectures.TriangleLogSaving.SM25V2 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (k : ℝ → ℝ) (A B : ℝ), 0 < A → 0 < B → (∀ order : ℕ, ContDiff ℝ order k) →
 HasCompactSupport k → (∀ u, 0 ≤ k u) → ∃ C : ℝ, 0 < C ∧
 ∀ (n : ℕ) (b : Fin n → ℂ) (ξ : Fin n → ℝ) (l s : ℝ), 2 ≤ l → (∀ i, |ξ i| ≤ l/2) →
 let W : ℝ → ℂ := fun u => ∑ i, b i*e (ξ i*u)
 let x : ℤ → ℝ := fun j => s+(j:ℝ)*Real.pi/l
 let P : ℤ → Prop := fun j => ∃ y ∈ tsupport k, |x j-y| ≤ 1/Real.sqrt l
 letI : DecidablePred P := Classical.decPred _
 (∀ u, ‖W u‖ ≤ l^A) →
 (∫ u : ℝ, k u*‖W u‖^2) ≤ C/l*(∑ᶠ j : ℤ, if P j then ‖W (x j)‖^2 else 0)+C*l^(-B)) := by
  intro e k A B _ hB hks hkc hk0
  have hk : Continuous k := (hks 0).continuous
  obtain ⟨Q, hQ⟩ := hkc.exists_bound_of_continuous hk
  have hq (u : ℝ) : k u ≤ Q := by
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hQ u))
  have hQ0 := (hk0 0).trans (hq 0)
  obtain ⟨d, hd⟩ := exists_nat_gt (2*(A+B))
  obtain ⟨M, hM, hM'⟩ := moments 0
  obtain ⟨H, _, hH'⟩ := moments d
  let C₁ := 2*M*Q*π*(∫ r : ℝ, ‖K r‖)
  let C₂ := 2*(π^d*H)^2*(∫ u : ℝ, k u)
  let C := 1+|C₁|+|C₂|
  have hc1 : C₁ ≤ C := by unfold C; linarith [le_abs_self C₁, abs_nonneg C₂]
  have hc2 : C₂ ≤ C := by unfold C; linarith [le_abs_self C₂, abs_nonneg C₁]
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro n b ξ l s hl hξ W x P hw
  classical
  have hl' : 0 < l := by linarith
  have hwc : Continuous W := by
    unfold W e
    fun_prop
  obtain ⟨S, hS, hfar⟩ := sample_set k hkc l s hl
  let v := fun j : ℤ => W (x j)
  have heq : (∑ᶠ j : ℤ, if P j then ‖W (x j)‖^2 else 0) =
      ∑ j ∈ S, ‖v j‖^2 := by
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · apply Finset.sum_congr rfl
      intro j hj
      exact ite_eq_left ((hS j).mp hj)
    · intro j hj
      apply (hS j).mpr
      by_contra hn
      exact hj (ite_eq_right hn)
  rw [heq]
  have hM0 (z : ℝ) : Summable (fun j : ℤ => ‖K ((j:ℝ)-z)‖) ∧
      (∑' j : ℤ, ‖K ((j:ℝ)-z)‖) ≤ M := by
    simpa using hM' z
  let T := 2*(π^d*H)^2*l^(-B)
  have hpt (u : ℝ) (hu : u ∈ tsupport k) :
      ‖W u‖^2 ≤ 2*M*(∑ j ∈ S, ‖K ((j:ℝ)-(l/π)*(u-s))‖*‖v j‖^2) + T := by
    have hh := pointwise l A B ((l/π)*(u-s)) M H hl hB d hd.le S v
      (fun j => hw (x j)) (hfar u hu) (hM0 _) (hH' _)
    have hid : (∑' j : ℤ, K ((j:ℝ)-(l/π)*(u-s)) * v j) = W u :=
      interpolate n b ξ l s u hl' hξ
    rw [hid] at hh
    exact hh
  apply (int_bound K k hk hkc hk0 Q hQ0 hq l s M T hl hM.le
    (by unfold T; positivity) S v W hwc hpt).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc1 hl'.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · calc
      T * (∫ u : ℝ, k u) = C₂*l^(-B) := by unfold T C₂; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc2 (by positivity)

