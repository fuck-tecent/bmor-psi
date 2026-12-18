import Mathlib
import Conjectures.TriangleLogSaving.SD3

/- Apply the damped explicit formula of SD3 with an independent
   smoothing scale tending to infinity.  A compact Fourier window
   bounds the discarded spectrum by the square sum of its unit cells.
   A telescoping logarithmic weight then saves the full cutoff height.
   Dominated convergence with a moving majorant transfers the bound
   across the jumps of the exact von Mangoldt sum. -/

section
noncomputable section
open Finset
namespace StripGrid

def score (n : ℕ) := (Real.log ((n:ℝ)+2) / ((n:ℝ)+1))^2
def credit (n : ℕ) := (8 + Real.log ((n:ℝ)+2))^2 / ((n:ℝ)+1)

lemma credit_step (n : ℕ) : score n ≤ 4 * (credit n - credit (n+1)) := by
  let d : ℝ := (n:ℝ)+1
  let a := 8 + Real.log ((n:ℝ)+2)
  let b := 8 + Real.log ((n:ℝ)+3)
  have hd : 1 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hd0 : 0 < d := by linarith
  have ha : 8 ≤ a := by
    unfold a
    linarith [Real.log_nonneg (show 1 ≤ (n:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) n])]
  have hb : a ≤ b := by
    unfold a b
    exact add_le_add_right (Real.log_le_log (by positivity) (by linarith)) _
  have hc : (b-a)*(d+1) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+3)/((n:ℝ)+2) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have h' : Real.log ((n:ℝ)+3) - Real.log ((n:ℝ)+2) ≤ 1/((n:ℝ)+2) :=
      h.trans_eq (by field_simp; ring)
    rw [le_div_iff₀ (by positivity)] at h'
    unfold b a d
    linarith
  have h1 : d*(b-a) ≤ 1 := by nlinarith
  have h2 : d*b^2 ≤ d*a^2 + (b+a) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ b+a)]
  have h3 : d*b^2 ≤ d*a^2 + a^2/2 := by
    have hh : b-a ≤ 1 := by nlinarith
    nlinarith
  have h4 : (a-8)^2 / d^2 ≤ 4 * (a^2/d - b^2/(d+1)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h3 hd0.le, mul_nonneg
      (show 0 ≤ d-1 by linarith) (sq_nonneg a), mul_nonneg hd0.le (show 0 ≤ a-8 by linarith)]
  unfold score credit
  rw [div_pow]
  push_cast
  simpa only [d,a,b,add_sub_cancel_left,add_assoc,show (1:ℝ)+2 = 3 by norm_num] using h4

lemma score_sum {X : ℝ} (hX : 2 ≤ X) (T : Finset ℕ)
    (hT : ∀ n ∈ T, ⌊X^2⌋₊ ≤ n) :
    ∑ n ∈ T, score n ≤ 400 * Real.log (2*X)^2 / X^2 := by
  let L := ⌊X^2⌋₊
  let J := max L (T.sup id + 1)
  have hj : L ≤ J := le_max_left _ _
  have hsub : T ⊆ Ico L J := fun n hn => mem_Ico.mpr
    ⟨hT n hn, lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := id) hn)) (le_max_right _ _)⟩
  have hx : (1:ℝ) ≤ Real.log (2*X) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlow : 0 ≤ Real.log ((L:ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) L])
  have hlog : 8 + Real.log ((L:ℝ)+2) ≤ 10*Real.log (2*X) := by
    have h1 : (L:ℝ)+2 ≤ (2*X)^2 := by
      have : (L:ℝ) ≤ X^2 := Nat.floor_le (sq_nonneg X)
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    norm_num at h2
    linarith
  have hs : (∑ n ∈ Ico L J, (credit n-credit (n+1))) = credit L-credit J := by
    rw [sum_Ico_eq_sub _ hj,sum_range_sub' credit,sum_range_sub' credit];ring
  calc
    _ ≤ ∑ n ∈ Ico L J, score n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)
    _ ≤ ∑ n ∈ Ico L J, 4 * (credit n-credit (n+1)) :=
      sum_le_sum (fun n _ => credit_step n)
    _ = 4*(credit L-credit J) := by rw [←mul_sum,hs]
    _ ≤ 4 * credit L := by
      have : 0 ≤ credit J := by unfold credit; positivity
      linarith
    _ ≤ 4 * ((10 * Real.log (2*X))^2 / X^2) := by
      unfold credit
      have hX' : 0 < X := by linarith
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hlog 2)
        (by positivity : 0 ≤ (L:ℝ)+1))
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.lt_floor_add_one (X^2)).le
    _ = _ := by ring

end StripGrid
end
end

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace StripGrid

theorem log_shift : ∃ χ : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n χ) ∧ HasCompactSupport χ ∧
    ∀ X : ℝ, 2 ≤ X → ∀ F : ℝ → ℂ, Continuous F →
    IntegrableOn (fun u => u * ‖F (Real.log u)‖^2) (Icc X (3*X)) ∧
    (∫ u in Icc X (3*X), u * ‖F (Real.log u)‖^2) ≤
      9*X^2 * (∫ t : ℝ, χ t * ‖F (Real.log X+t)‖^2) := by
  let χ : ContDiffBump (0:ℝ) := ⟨3,4, by norm_num, by norm_num⟩
  refine ⟨χ, fun _ => χ.contDiff, χ.hasCompactSupport, ?_⟩
  intro X hX F hF
  let b := Real.log 3
  have hx0 : 0 < X := by linarith
  have hb : 0 ≤ b := Real.log_nonneg (by norm_num)
  have hb3 : b ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)).trans (by norm_num)
  have hxB : X ≤ 3*X := by linarith
  let G := fun u : ℝ => u * ‖F (Real.log u)‖^2
  have hG : ContinuousOn G (Ioi 0) := by
    have h0 : ∀ x ∈ Ioi (0:ℝ), x ≠ 0 := fun _ hx => ne_of_gt hx
    exact continuousOn_id.mul ((hF.comp_continuousOn (continuousOn_id.log h0)).norm.pow 2)
  have hGc : ContinuousOn G (Icc X (3*X)) := hG.mono (fun _ hu => hx0.trans_le hu.1)
  refine ⟨hGc.integrableOn_compact isCompact_Icc, ?_⟩
  let f := fun t : ℝ => X * Real.exp t
  have hder : ∀ t ∈ [[(0:ℝ),b]], HasDerivAt f (f t) t := by
    intro t _
    exact (Real.hasDerivAt_exp t).const_mul X
  have hcont : Continuous f := by unfold f; fun_prop
  have hg : ContinuousOn G (f '' [[(0:ℝ),b]]) := by
    apply hG.mono
    rintro _ ⟨t,_,rfl⟩
    exact mul_pos hx0 (Real.exp_pos _)
  have ht0 : f 0 = X := by simp [f]
  have htb : f b = 3*X := by unfold f b; rw [Real.exp_log (by norm_num : (0:ℝ)<3),mul_comm]
  have hsub := intervalIntegral.integral_comp_mul_deriv' hder hcont.continuousOn hg
  rw [ht0, htb, intervalIntegral.integral_of_le hxB, intervalIntegral.integral_of_le hb] at hsub
  let J := fun t : ℝ => χ t * ‖F (Real.log X+t)‖^2
  have hc : Continuous J := χ.continuous.mul (by fun_prop)
  have hi : Integrable J := hc.integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right
  have hn : 0 ≤ᵐ[volume] J := by
    filter_upwards with t
    exact mul_nonneg χ.nonneg (sq_nonneg _)
  change (∫ u in Icc X (3*X), G u) ≤ 9*X^2 * ∫ t : ℝ, J t
  rw [integral_Icc_eq_integral_Ioc, ← hsub]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := Ioc 0 b) hi hn) (by positivity : 0 ≤ 9*X^2))
  rw [← integral_const_mul]
  have hl : ContinuousOn (fun t => G (f t) * f t) (Icc 0 b) := by
    apply ContinuousOn.mul _ hcont.continuousOn
    exact hG.comp hcont.continuousOn (fun t _ => mul_pos hx0 (Real.exp_pos _))
  apply setIntegral_mono_on (hl.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    ((hi.const_mul _).integrableOn) measurableSet_Ioc
  intro t ht
  have htχ : χ t = 1 := by
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans hb3
  have h1 : f t ≤ 3*X := htb ▸ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hx0.le
  have h2 : 0 < f t := mul_pos hx0 (Real.exp_pos _)
  have hlog : Real.log (f t) = Real.log X + t := by
    unfold f
    rw [Real.log_mul hx0.ne' (Real.exp_pos t).ne',Real.log_exp]
  unfold G J
  rw [htχ,one_mul,hlog,mul_right_comm,←sq]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h2.le h1 2).trans_eq (by ring)) (sq_nonneg _)

end StripGrid
end
end

section
open MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform Real ComplexConjugate
namespace StripTones

theorem chi_decay (χ : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℝ,
      ‖∫ x : ℝ, (χ x : ℂ) * Complex.exp (Complex.I * ((d*x : ℝ) : ℂ))‖
        ≤ B / (1 + |d|)^4 := by
  have hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (χ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hs)
  let f : 𝓢(ℝ, ℂ) :=
    (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap hχ
  let F := 𝓕 f
  have hbound : ∃ C : ℝ, ∀ w : ℝ, (1+‖w‖)^4 * ‖F w‖ ≤ C := by
    refine ⟨2 ^ (4:ℕ) * ((Finset.Iic ((4,0):ℕ × ℕ)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) F, fun w => ?_⟩
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4,0))
      (k := 4) (n := 0) le_rfl le_rfl F w
    simpa only [norm_iteratedFDeriv_zero] using h
  obtain ⟨C,hC⟩ := hbound
  have hp := Real.pi_pos
  refine ⟨(2*Real.pi)^4 * (1+|C|), by positivity, ?_⟩
  intro d
  let w := -d/(2*Real.pi)
  have heq : (∫ x : ℝ, (χ x : ℂ) * Complex.exp (Complex.I * ((d*x : ℝ) : ℂ))) = F w := by
    dsimp only [F]
    rw [SchwartzMap.fourier_coe,Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hi : inner ℝ x w = w*x := by simp [inner]
    rw [smul_eq_mul,hi, mul_comm (χ x:ℂ), mul_comm Complex.I]
    have h : -2 * Real.pi * (w*x) = d*x := by dsimp [w]; field_simp
    rw [h]
    rfl
  rw [heq, le_div_iff₀ (by positivity), mul_comm]
  have hx : 1 + |d| ≤ 2 * Real.pi * (1 + ‖w‖) := by
    rw [Real.norm_eq_abs]
    dsimp [w]
    rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    field_simp
    nlinarith [Real.pi_gt_three]
  calc
    _ ≤ (2 * Real.pi * (1 + ‖w‖))^4 * ‖F w‖ := by gcongr
    _ = (2*Real.pi)^4 * ((1 + ‖w‖)^4 * ‖F w‖) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((hC w).trans (by linarith [le_abs_self C]))
      (by positivity)

noncomputable def tone (v L x : ℝ) := Complex.exp (Complex.I * ((v*(L+x) : ℝ) : ℂ))

theorem single_packet {χ : ℝ → ℝ} {B : ℝ}
    (hB : ∀ d : ℝ, ‖∫ x : ℝ, (χ x : ℂ) * Complex.exp (Complex.I * ((d*x : ℝ) : ℂ))‖
        ≤ B / (1 + |d|)^4) (a b : ℂ) (u v L : ℝ) :
    ‖∫ x : ℝ, (χ x:ℂ) * (a * tone u L x) * star (b * tone v L x)‖
      ≤ ‖a‖ * ‖b‖ * (B/(1+|u-v|)^4) := by
  have heq (x : ℝ) : (χ x:ℂ) * (a * tone u L x) * star (b * tone v L x) =
      (a * star b * Complex.exp (Complex.I * (((u-v)*L : ℝ) : ℂ))) *
        ((χ x : ℂ) * Complex.exp (Complex.I * (((u-v)*x : ℝ) : ℂ))) := by
    rw [tone,tone,star_mul,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,
      Complex.conj_ofReal]
    have he : Complex.exp (Complex.I * ((u*(L+x):ℝ):ℂ)) *
        Complex.exp (-Complex.I * ((v*(L+x):ℝ):ℂ)) =
        Complex.exp (Complex.I * (((u-v)*L:ℝ):ℂ)) * Complex.exp (Complex.I * (((u-v)*x:ℝ):ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (χ x:ℂ)*a*conj b*he
  simp_rw [heq]
  rw [integral_const_mul,norm_mul,norm_mul,norm_mul,norm_star,
    Complex.norm_exp_I_mul_ofReal,mul_one]
  exact mul_le_mul_of_nonneg_left (hB _) (by positivity)

theorem packet (χ : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : ℝ → ℂ) (v : ℝ → ℝ) (L : ℝ)
      (S T : Finset (ℝ)),
      ‖∫ x : ℝ, (χ x:ℂ) * (∑ p ∈ S, c p * tone (v p) L x) *
        star (∑ q ∈ T, c q * tone (v q) L x)‖
      ≤ ∑ p ∈ S, ∑ q ∈ T, ‖c p‖ * ‖c q‖ * (B / (1 + |v p-v q|)^4) := by
  obtain ⟨B,hB,hdec⟩ := chi_decay χ hs hc
  refine ⟨B,hB,?_⟩
  intro c v L S T
  let term (p q : ℝ) (x : ℝ) :=
    (χ x:ℂ) * (c p * tone (v p) L x) * star (c q * tone (v q) L x)
  have hi (p q : ℝ) : Integrable (term p q) := by
    have hx := (hs 0).continuous
    have hcomp : HasCompactSupport (fun x => (χ x:ℂ)) :=
      hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    apply Continuous.integrable_of_hasCompactSupport
    · unfold term tone
      fun_prop
    · exact (hcomp.mul_right (f' := fun x => c p * tone (v p) L x)).mul_right
        (f' := fun x => star (c q * tone (v q) L x))
  have heq (x : ℝ) : (χ x:ℂ) * (∑ p ∈ S, c p * tone (v p) L x) *
        star (∑ q ∈ T, c q * tone (v q) L x) = ∑ p ∈ S, ∑ q ∈ T, term p q x := by
    rw [Finset.mul_sum S, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
  simp_rw [heq]
  rw [integral_finsetSum S (fun p _ => integrable_finsetSum T (fun q _ => hi p q))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro p _
  rw [integral_finsetSum T (fun q _ => hi p q)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => single_packet hdec _ _ _ _ _)

theorem diag (χ : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : ℝ → ℂ) (v : ℝ → ℝ) (L : ℝ)
      (S : Finset (ℝ)),
      (∫ x : ℝ, χ x * ‖∑ p ∈ S, c p * tone (v p) L x‖^2)
      ≤ ∑ p ∈ S, ∑ q ∈ S, ‖c p‖ * ‖c q‖ * (B / (1 + |v p-v q|)^4) := by
  obtain ⟨B,hB,h⟩ := packet χ hs hc
  refine ⟨B,hB,?_⟩
  intro c v L S
  have he (x : ℝ) : (χ x:ℂ) * (∑ p ∈ S, c p * tone (v p) L x) *
      star (∑ p ∈ S, c p * tone (v p) L x) =
      ((χ x * ‖∑ p ∈ S, c p * tone (v p) L x‖^2:ℝ):ℂ) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]
  have h' := h c v L S S
  simp_rw [he] at h'
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at h'
  exact (le_abs_self _).trans h'
end StripTones

open Finset

namespace StripGrid

noncomputable def Z (j : ℤ) : ℝ := (if j = 0 then 1 else 0) + |(j:ℝ)|^(-(2:ℝ))

theorem Z_nonneg (j : ℤ) : 0 ≤ Z j := by
  unfold Z
  split <;> positivity

theorem Z_sum : Summable Z := by
  have h : Summable (fun j : ℤ => if j = 0 then (1:ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    exact ite_eq_right (by simpa using hj : j ≠ 0)
  exact h.add (Real.summable_abs_int_rpow (show (1:ℝ) < 2 by norm_num))

theorem Z_le (x y : ℝ) : 1 / (1 + |x-y|)^4 ≤ Z (⌊x⌋ - ⌊y⌋) := by
  have h1 : 1 ≤ 1 + |x-y| := le_add_of_nonneg_right (abs_nonneg _)
  have h : |((⌊x⌋-⌊y⌋:ℤ):ℝ)| ≤ 1 + |x-y| := by
    rw [Int.cast_sub, abs_le]
    have hx := Int.floor_le x
    have hx' := Int.lt_floor_add_one x
    have hy := Int.floor_le y
    have hy' := Int.lt_floor_add_one y
    constructor <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]
  by_cases hz : ⌊x⌋ - ⌊y⌋ = 0
  · unfold Z
    rw [ite_eq_left hz]
    exact (div_le_self zero_le_one (one_le_pow₀ h1)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hz' : ((⌊x⌋ - ⌊y⌋ : ℤ):ℝ) ≠ 0 := by exact_mod_cast hz
    unfold Z
    rw [ite_eq_right hz, zero_add, Real.rpow_neg (abs_nonneg _), Real.rpow_two, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      ((pow_le_pow_left₀ (abs_nonneg _) h 2).trans (pow_le_pow_right₀ h1 (by norm_num)))

theorem rebin (S : Finset (ℝ)) (w : ℝ → ℝ) (r : ℝ → ℤ)
    (G : ℤ → ℤ → ℝ) :
    let T := S.image r
    let B := fun i => ∑ p ∈ S with r p = i, w p
    (∑ p ∈ S, ∑ q ∈ S, w p * w q * G (r p) (r q)) =
      ∑ i ∈ T, ∑ j ∈ T, B i * B j * G i j := by
  intro T B
  have hm : ∀ p ∈ S, r p ∈ T := fun p hp => mem_image_of_mem _ hp
  have inner (p : ℝ) :
      (∑ q ∈ S, w p * w q * G (r p) (r q)) = ∑ j ∈ T, w p * B j * G (r p) j := by
    rw [← sum_fiberwise_of_maps_to hm (fun q => w p * w q * G (r p) (r q))]
    apply sum_congr rfl
    intro j _
    unfold B
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro q hq
    rw [(mem_filter.mp hq).2]
  simp_rw [inner]
  rw [← sum_fiberwise_of_maps_to hm (fun p => ∑ j ∈ T, w p * B j * G (r p) j)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  change _ = (∑ p ∈ S with r p = i, w p) * B j * G i j
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

theorem convolution (T : Finset ℤ) (B : ℤ → ℝ) :
    (∑ i ∈ T, ∑ j ∈ T, B i * B j * Z (i-j)) ≤
      (∑' j : ℤ, Z j) * (∑ i ∈ T, B i ^ 2) := by
  let C := ∑' j : ℤ, Z j
  have hm (e : ℤ ≃ ℤ) : (∑ j ∈ T, Z (e j)) ≤ C := by
    have hs : Summable (Z ∘ e) := e.summable_iff.mpr Z_sum
    unfold C
    rw [← e.tsum_eq Z]
    exact hs.sum_le_tsum T (fun j _ => Z_nonneg _)
  have ha : (∑ i ∈ T, ∑ j ∈ T, B i ^ 2 * Z (i-j)) ≤ C * ∑ i ∈ T, B i ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hm (Equiv.subLeft i)) (sq_nonneg _)
  have hb : (∑ i ∈ T, ∑ j ∈ T, B j ^ 2 * Z (i-j)) ≤ C * ∑ i ∈ T, B i ^ 2 := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro j _
    rw [← mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hm (Equiv.subRight j)) (sq_nonneg _)
  have hc : 2 * (∑ i ∈ T, ∑ j ∈ T, B i * B j * Z (i-j)) ≤
      (∑ i ∈ T, ∑ j ∈ T, B i ^ 2 * Z (i-j)) + (∑ i ∈ T, ∑ j ∈ T, B j ^ 2 * Z (i-j)) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    nlinarith [mul_nonneg (sq_nonneg (B i-B j)) (Z_nonneg (i-j))]
  change _ ≤ C * _
  linarith only [ha,hb,hc]
end StripGrid

open MeasureTheory Filter Set
open scoped Topology
namespace StripGrid

theorem packet_limit (χ : ℝ → ℝ) (hc : HasCompactSupport χ) (hχ : Continuous χ)
    (w : ℝ → ℂ) (v : ℝ → ℝ) (C : ℝ) (hs : Summable (fun p => ‖w p‖))
    (hb : ∀ S : Finset (ℝ), (∫ t : ℝ, χ t * ‖∑ p ∈ S, w p *
      Complex.exp (Complex.I * ((v p * t:ℝ):ℂ))‖^2) ≤ C) :
    Continuous (fun t : ℝ => ∑' p, w p * Complex.exp (Complex.I * ((v p * t:ℝ):ℂ))) ∧
    (∫ t : ℝ, χ t * ‖∑' p, w p * Complex.exp (Complex.I * ((v p * t:ℝ):ℂ))‖^2) ≤ C := by
  classical
  let f := fun (p : ℝ) (t : ℝ) => w p * Complex.exp (Complex.I * ((v p * t:ℝ):ℂ))
  let F := fun t => ∑' p, f p t
  have hfc (p : ℝ) : Continuous (f p) := by unfold f; fun_prop
  have hnorm (p : ℝ) (t : ℝ) : ‖f p t‖ ≤ ‖w p‖ := by
    simp [f, Complex.norm_exp]
  refine ⟨continuous_tsum hfc hs hnorm, ?_⟩
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum hs hnorm)
  have hex (n : ℕ) : ∃ s : Finset (ℝ), ∀ t, dist (F t) (∑ p ∈ s, f p t) < 1/((n:ℝ)+1) :=
    (hu _ (by positivity)).exists
  choose S hS using hex
  let P := fun (n : ℕ) (t : ℝ) => ∑ p ∈ S n, f p t
  have hconv (t : ℝ) : Tendsto (fun n => P n t) atTop (𝓝 (F t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    rw [dist_comm]
    exact (hS n t).le
  let M := ∑' p, ‖w p‖
  have hP (n : ℕ) (t : ℝ) : ‖P n t‖ ≤ M :=
    (norm_sum_le (S n) (fun p => f p t)).trans
      ((Finset.sum_le_sum (fun p _ => hnorm p t)).trans
        (hs.sum_le_tsum (S n) (fun p _ => norm_nonneg _)))
  let G := fun (n : ℕ) (t : ℝ) => χ t * ‖P n t‖^2
  have hGc (n : ℕ) : Continuous (G n) := by
    have hPc : Continuous (P n) := continuous_finsetSum _ fun p _ => hfc p
    exact hχ.mul (hPc.norm.pow 2)
  have hi : Integrable (fun t => ‖χ t‖ * M^2) := (hχ.integrable_of_hasCompactSupport hc).norm.mul_const _
  have hlim : Tendsto (fun n => ∫ t : ℝ, G n t) atTop
      (𝓝 (∫ t : ℝ, χ t * ‖F t‖^2)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · filter_upwards with n
      exact (hGc n).aestronglyMeasurable
    · filter_upwards with n
      filter_upwards with t
      unfold G
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hP n t) 2) (norm_nonneg _)
    · filter_upwards with t
      exact tendsto_const_nhds.mul ((hconv t).norm.pow 2)
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hb (S n))

end StripGrid
end

section
noncomputable section
open Finset TriSD3Local
namespace StripGrid

lemma plus_mass (T : Finset ℝ) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ y ∈ T, (n:ℝ) ≤ y ∧ y < (n:ℝ)+1) :
    ∑ y ∈ T, wt y ≤ 1300 * Real.log ((n:ℝ)+2) := by
  let T' := T.filter (fun y => 0 < analyticOrderNatAt riemannZeta (rho y))
  have he : ∑ y ∈ T', wt y = ∑ y ∈ T, wt y := by
    apply sum_subset (filter_subset _ T)
    intro y hy hny
    have hm := Nat.eq_zero_of_not_pos
      (show ¬0 < analyticOrderNatAt riemannZeta (rho y) from
        fun hm => hny (mem_filter.mpr ⟨hy,hm⟩))
    simp [wt,hm]
  have hz : zeros T' := by
    intro y hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    exact ⟨lt_of_lt_of_le (by exact_mod_cast (show 0 < n by omega)) (h _ h1).1,
      zero_of_mult h2⟩
  rw [←he]
  exact interval_count hz n (fun y hy => (h _ (mem_filter.mp hy).1).2) n
    fun y hy => ⟨(h _ (mem_filter.mp hy).1).1,(h _ (mem_filter.mp hy).1).2.le⟩

lemma bin_mass (T : Finset ℝ) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ y ∈ T, (n:ℝ) ≤ |y| ∧ |y| < (n:ℝ)+1) :
    ∑ y ∈ T, wt y ≤ 2600 * Real.log ((n:ℝ)+2) := by
  have hp := plus_mass (T.filter (fun y => 0 ≤ y)) hn (by
    intro y hy
    obtain ⟨ht,hy'⟩ := mem_filter.mp hy
    simpa only [abs_of_nonneg hy'] using h y ht)
  have hm := plus_mass ((T.filter (fun y => ¬0 ≤ y)).image (fun y => -y)) hn (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨ht,hz'⟩ := mem_filter.mp hz
    simpa only [abs_of_neg (not_le.mp hz')] using h z ht)
  rw [sum_image (by intro x _ y _ he;exact neg_injective he)] at hm
  simp_rw [TriSD3Proof.wt_neg] at hm
  rw [←sum_filter_add_sum_filter_not T (fun y => 0 ≤ y)]
  linarith

def cell (y : ℝ) := ⌊|y|⌋₊
def block (S : Finset ℝ) (w : ℝ → ℂ) (n : ℕ) :=
  ∑ y ∈ S with cell y = n, ‖w y‖

lemma bin_score {S : Finset ℝ} {w : ℝ → ℂ} (n : ℕ) (hn : 1 ≤ n)
    (hw : ∀ y, ‖w y‖ ≤ wt y / |y|) :
    (block S w n)^2 ≤ 5200^2 * score n := by
  let T := S.filter (fun y => cell y = n)
  have hv (y : ℝ) (hy : y ∈ T) : (n:ℝ) ≤ |y| ∧ |y| < (n:ℝ)+1 :=
    (Nat.floor_eq_iff (abs_nonneg y)).mp (mem_filter.mp hy).2
  have hsum : block S w n ≤ 5200 * (Real.log ((n:ℝ)+2) / ((n:ℝ)+1)) := by
    calc
      _ ≤ ∑ y ∈ T, 2*wt y/((n:ℝ)+1) := by
        apply sum_le_sum
        intro y hy
        apply (hw y).trans
        have hv' := (hv y hy).1
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+1 ≤ 2*|y|) (wt_nonneg y)]
      _ = 2*(∑ y ∈ T, wt y)/((n:ℝ)+1) := by rw [←sum_div,←mul_sum]
      _ ≤ 2*(2600 * Real.log ((n:ℝ)+2))/((n:ℝ)+1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bin_mass T hn hv) (by norm_num))
          (by positivity)
      _ = _ := by ring
  rw [score,←mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hsum 2

lemma power_bound {X : ℝ} (hX : 2 ≤ X) (S : Finset ℝ) (w : ℝ → ℂ)
    (hw : ∀ y, ‖w y‖ ≤ wt y / |y|)
    (hz : ∀ y, |y| ≤ X^2 → w y = 0) :
    ∑ n ∈ S.image cell, (block S w n)^2 ≤
      5200^2 * (400 * Real.log (2*X)^2 / X^2) := by
  let L := ⌊X^2⌋₊
  let T := (S.image cell).filter (fun n => L ≤ n)
  have hT : ∀ n ∈ T, L ≤ n := fun _ h => (mem_filter.mp h).2
  have hL : 1 ≤ L := Nat.le_floor (by push_cast; nlinarith)
  have he : ∑ n ∈ T, (block S w n)^2 = ∑ n ∈ S.image cell, (block S w n)^2 := by
    apply sum_subset (filter_subset _ _)
    intro n hn hnt
    have hh : n < L := lt_of_not_ge fun hn' => hnt (mem_filter.mpr ⟨hn,hn'⟩)
    have hb : block S w n = 0 := by
      apply sum_eq_zero
      intro y hy
      have he : cell y = n := (mem_filter.mp hy).2
      have hle : |y| ≤ X^2 := le_of_not_ge fun hh' =>
        hh.not_ge (he ▸ (Nat.floor_mono hh' : L ≤ cell y))
      simp [hz y hle]
    simp [hb]
  rw [←he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (score_sum hX T hT) (by positivity : (0:ℝ) ≤ 5200^2))
  rw [mul_sum]
  exact sum_le_sum fun n hn => bin_score n (hL.trans (hT n hn)) hw

lemma energy : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (S : Finset ℝ) (w : ℝ → ℂ),
    2 ≤ X → (∀ y, ‖w y‖ ≤ wt y / |y|) → (∀ y, |y| ≤ X^2 → w y = 0) →
    (∑ y ∈ S, ∑ z ∈ S, ‖w y‖ * ‖w z‖ / (1 + |y-z|)^4) ≤
      C * Real.log (2*X)^2 / X^2 := by
  let C := ∑' j : ℤ, Z j
  have hC : 0 < C := by
    have h0 : 0 < Z 0 := by unfold Z; rw [ite_eq_left rfl]; positivity
    exact h0.trans_le (Z_sum.le_tsum 0 fun j _ => Z_nonneg _)
  refine ⟨C * 5200^2 * 400, by positivity, ?_⟩
  intro X S w hX hw hz
  let r := fun y : ℝ => (cell y : ℤ)
  let T := S.image r
  let B := fun i : ℤ => ∑ y ∈ S with r y = i, ‖w y‖
  have he : ∑ i ∈ T, B i^2 = ∑ n ∈ S.image cell, (block S w n)^2 := by
    have ht : T = (S.image cell).image (fun i : ℕ => (i:ℤ)) := by
      rw [image_image]; rfl
    rw [ht,sum_image (by intro x _ y _ he; exact Int.ofNat_injective he)]
    simp [B,r,block]
  calc
    _ ≤ ∑ y ∈ S, ∑ z ∈ S, ‖w y‖ * ‖w z‖ * Z (r y-r z) := by
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro z _
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he' (a : ℝ) : r a = ⌊|a|⌋ := Int.natCast_floor_eq_floor (abs_nonneg a)
      rw [he',he']
      apply le_trans _ (Z_le |y| |z|)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (abs_abs_sub_abs_le y z) _) 4)
    _ = ∑ i ∈ T, ∑ j ∈ T, B i * B j * Z (i-j) :=
      rebin S (fun y => ‖w y‖) r (fun i j => Z (i-j))
    _ ≤ C * (∑ i ∈ T, B i^2) := convolution T B
    _ ≤ _ := by
      rw [he]
      exact (mul_le_mul_of_nonneg_left (power_bound hX S w hw hz) hC.le).trans_eq (by ring)

end StripGrid
end
end

section
noncomputable section
open Finset TriSD3Local MeasureTheory TriSD3Proof
namespace StripGrid

def phase (y t : ℝ) := Complex.exp (Complex.I * ((y*t:ℝ):ℂ))
def comb (w : ℝ → ℂ) (t : ℝ) := ∑' y, w y * phase y t
def liftWave (w : ℝ → ℂ) (u : ℝ) := ∑' y, w y * (u:ℂ)^(rho y)

lemma phase_norm (y t : ℝ) : ‖phase y t‖ = 1 := by simp [phase,Complex.norm_exp]

lemma phase_add (y t b : ℝ) : phase y (t+b) = phase y t * phase y b := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma pow_eq_phase {u : ℝ} (hu : 0 < u) (y : ℝ) :
    (u:ℂ)^(rho y) = (Real.sqrt u:ℂ) * phase y (Real.log u) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hu.le]
  unfold phase
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
      ← Complex.exp_add,← Complex.ofReal_log hu.le]
  congr 1
  unfold rho
  push_cast
  ring

lemma lift_eq {u : ℝ} (hu : 0 < u) (w : ℝ → ℂ) :
    liftWave w u = (Real.sqrt u:ℂ) * comb w (Real.log u) := by
  unfold comb liftWave
  rw [←tsum_mul_left]
  exact tsum_congr fun y => by rw [pow_eq_phase hu];ring

lemma comb_cont {w : ℝ → ℂ} (hs : Summable (fun y => ‖w y‖)) :
    Continuous (comb w) := by
  apply continuous_tsum (f := fun y (t : ℝ) => w y * phase y t) _ hs
  · intro y t
    simp [phase_norm]
  · intro y
    unfold phase
    fun_prop

lemma lift_cont {w : ℝ → ℂ} (hs : Summable (fun y => ‖w y‖)) :
    ContinuousOn (liftWave w) (Set.Ioi 0) := by
  apply ContinuousOn.congr (f := fun u => (Real.sqrt u:ℂ) * comb w (Real.log u))
  · apply ContinuousOn.mul (by fun_prop)
    exact (comb_cont hs).comp_continuousOn
      (continuousOn_id.log fun _ hx => ne_of_gt hx)
  · exact fun _ hx => lift_eq hx w

lemma lift_energy : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (w : ℝ → ℂ),
    2 ≤ X → Summable (fun y => ‖w y‖) →
    (∀ y, ‖w y‖ ≤ wt y / |y|) → (∀ y, |y| ≤ X^2 → w y = 0) →
    (∫ u in Set.Icc X (3*X), ‖liftWave w u‖^2) ≤ C * Real.log (2*X)^2 := by
  obtain ⟨χ,hχ,hc,hlog⟩ := log_shift
  obtain ⟨B,hB,hdiag⟩ := StripTones.diag χ hχ hc
  obtain ⟨A,hA,ha⟩ := energy
  refine ⟨9*B*A, by positivity, ?_⟩
  intro X w hX hs hw hz
  let w' := fun y : ℝ => w y * phase y (Real.log X)
  have hw' (y : ℝ) : ‖w' y‖ = ‖w y‖ := by simp [w',phase_norm]
  have hs' : Summable (fun y => ‖w' y‖) := hs.congr fun y => (hw' y).symm
  have hS (S : Finset ℝ) :
      (∫ t : ℝ, χ t * ‖∑ y ∈ S, w' y * phase y t‖^2) ≤ B * (A * Real.log (2*X)^2 / X^2) := by
    have hd := hdiag w' id 0 S
    simp only [StripTones.tone,zero_add,id_eq,hw'] at hd
    apply hd.trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha X S w hX hw hz) hB.le)
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  have hlim := (packet_limit χ hc (hχ 0).continuous w' id _ hs' hS).2
  have he (t : ℝ) : comb w (Real.log X+t) = ∑' y, w' y * phase y t := by
    unfold comb w'
    exact tsum_congr fun y => by rw [phase_add,mul_assoc]
  have he' : (∫ u in Set.Icc X (3*X), ‖liftWave w u‖^2) =
      ∫ u in Set.Icc X (3*X), u * ‖comb w (Real.log u)‖^2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    have hu' : 0 < u := lt_of_lt_of_le (by linarith) hu.1
    dsimp only
    rw [lift_eq hu',norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt hu'.le]
  rw [he']
  apply (hlog X hX _ (comb_cont hs)).2.trans
  simp_rw [he]
  apply (mul_le_mul_of_nonneg_left hlim (by positivity : 0 ≤ 9*X^2)).trans
  have hx0 : 0 < X := by linarith
  exact le_of_eq (by field_simp)

end StripGrid
end
end

section
open MeasureTheory Set TriSD3Local TriSD3Proof
noncomputable section
namespace StripGrid

def high (U : ℝ) (T : Finset ℝ) (y : ℝ) : ℂ :=
  if y ∈ T then 0 else alpha U y / rho y

def low (U : ℝ) (T : Finset ℝ) (x H : ℝ) :=
  ∑ y ∈ T, alpha U y * (((x+H:ℝ):ℂ)^(rho y) - (x:ℂ)^(rho y)) / rho y

def sharp (T : Finset ℝ) (x H : ℝ) :=
  ∑ y ∈ T, (TriSD3Proof.mult y:ℂ) * (((x+H:ℝ):ℂ)^(rho y) - (x:ℂ)^(rho y)) / rho y

def table (Z₀ : ℝ) (T : Finset ℝ) :=
  ∀ y : ℝ, y ∈ T ↔ y ∈ Icc (-Z₀) Z₀ ∧ 0 < TriSD3Proof.mult y

lemma denom_half (y : ℝ) : 1/2 ≤ ‖rho y‖ := by
  simpa only [rho_re,abs_of_pos (by norm_num : (0:ℝ)<1/2)] using Complex.abs_re_le_norm (rho y)

lemma high_sum {U : ℝ} (hu : 1 ≤ U) (T : Finset ℝ) :
    Summable (fun y => ‖high U T y‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((alpha_summable hu).mul_right 2)
  intro y
  unfold high
  split
  · rw [norm_zero]; positivity
  · rw [norm_div,div_le_iff₀ (by linarith [denom_half y])]
    nlinarith [mul_le_mul_of_nonneg_left (denom_half y) (norm_nonneg (alpha U y))]

lemma high_zero {X Z₀ : ℝ} {T : Finset ℝ} (hz : X^2 ≤ Z₀) (ht : table Z₀ T)
    (U y : ℝ) (hy : |y| ≤ X^2) : high U T y = 0 := by
  unfold high
  split
  · rfl
  · rename_i hn
    have hf : TriSD3Proof.mult y = 0 := Nat.eq_zero_of_not_pos fun h =>
      hn ((ht y).mpr ⟨abs_le.mp (hy.trans hz),h⟩)
    simp [alpha,wt,show analyticOrderNatAt riemannZeta (rho y) = 0 from hf]

lemma high_bound {X Z₀ U : ℝ} {T : Finset ℝ}
    (hu : 1 ≤ U) (hz : X^2 ≤ Z₀) (ht : table Z₀ T) (y : ℝ) :
    ‖high U T y‖ ≤ wt y / |y| := by
  by_cases hy : |y| ≤ X^2
  · rw [high_zero hz ht U y hy,norm_zero]
    exact div_nonneg (wt_nonneg _) (abs_nonneg _)
  have ha : 0 < |y| := (sq_nonneg X).trans_lt (not_le.mp hy)
  have h1 : ‖alpha U y‖ ≤ wt y := by
    rw [alpha_norm]
    exact mul_le_of_le_one_right (wt_nonneg _) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by linarith)))
  unfold high
  split
  · rw [norm_zero]
    exact div_nonneg (wt_nonneg _) (abs_nonneg _)
  rw [norm_div]
  apply (div_le_div_of_nonneg_right h1 (norm_nonneg _)).trans
  apply div_le_div_of_nonneg_left (wt_nonneg _) ha
  simpa only [rho_im] using Complex.abs_im_le_norm (rho y)

lemma high_eval_sum {U x : ℝ} (hU : 1 ≤ U) (hx : 0 < x) (T : Finset ℝ) :
    Summable (fun y => high U T y * (x:ℂ)^(rho y)) := by
  apply Summable.of_norm
  simp_rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, rho_re]
  exact (high_sum hU T).mul_right _

lemma primitive_eq {U t : ℝ} (hU : 1 ≤ U) (ht : 0 < t) :
    (∫ x in Ioc (0:ℝ) t, TriSD3Proof.Z U x) = ∑' y, alpha U y * (t:ℂ)^(rho y) / rho y := by
  let P := fun y x : ℝ => alpha U y * (x:ℂ)^(rho y - 1)
  let K := fun x : ℝ => x ^ (-(1/2:ℝ))
  have hp (y : ℝ) : -1 < (rho y - 1).re := by rw [Complex.sub_re,Complex.one_re,rho_re];norm_num
  have hP (y : ℝ) : Integrable (P y) (volume.restrict (Ioc 0 t)) :=
    ((intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := t) (hp y)).const_mul (alpha U y)).1
  have hK : Integrable K (volume.restrict (Ioc 0 t)) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (show -1 < -(1/2:ℝ) by norm_num)).1
  have hm (y x : ℝ) (hx : 0 < x) : ‖P y x‖ = ‖alpha U y‖ * K x := by
    unfold P K
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.one_re,rho_re,
      show (1:ℝ)/2-1 = -(1/2) by ring]
  have h0 (y : ℝ) (hy : ‖alpha U y‖ = 0) (x : ℝ) : P y x = 0 :=
    by simp [P,norm_eq_zero.mp hy]
  have hi := integrate_summable (alpha_summable hU) P hK (fun y => (hP y).aestronglyMeasurable)
    (fun y => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hm y x hx.1).le) h0
  change (∫ x in Ioc (0:ℝ) t, ∑' y, P y x) = _
  rw [hi.2]
  apply tsum_congr
  intro y
  have hr : 0 < ‖rho y‖ := by linarith [denom_half y]
  unfold P
  rw [integral_const_mul, ←intervalIntegral.integral_of_le ht.le, integral_cpow (.inl (hp y)),
    sub_add_cancel,Complex.ofReal_zero,Complex.zero_cpow (norm_pos_iff.mp hr),sub_zero,mul_div_assoc]

lemma prim_split {U t : ℝ} (hU : 1 ≤ U) (ht : 0 < t) (T : Finset ℝ) :
    (∫ x in Ioc (0:ℝ) t, TriSD3Proof.Z U x) =
      (∑ y ∈ T, alpha U y * (t:ℂ)^(rho y) / rho y) + liftWave (high U T) t := by
  let a := fun y => alpha U y * (t:ℂ)^(rho y) / rho y
  let v := fun y : ℝ => if y ∈ T then a y else 0
  have hv : ∀ y ∉ T, v y = 0 := fun y hy => ite_eq_right hy
  have hs : Summable v := summable_of_ne_finset_zero hv
  have he : ∑' y, v y = ∑ y ∈ T, a y := by
    rw [tsum_eq_sum hv]
    exact Finset.sum_congr rfl (fun _ hy => ite_eq_left hy)
  rw [primitive_eq hU ht]
  change ∑' y, a y = (∑ y ∈ T, a y) + _
  rw [←he, liftWave,←hs.tsum_add (high_eval_sum hU ht T)]
  apply tsum_congr
  intro y
  by_cases hy : y ∈ T
  · simp [v,high,hy]
  · simp only [v,high,ite_eq_right hy,zero_add,a]
    ring

lemma cut_exact {U x H : ℝ} (hU : 1 ≤ U) (hx : 0 < x) (hH : 0 < H) (T : Finset ℝ) :
    (∫ t in Ioc x (x+H), TriSD3Proof.Z U t) =
      low U T x H + liftWave (high U T) (x+H) - liftWave (high U T) x := by
  have hh : x ≤ x+H := by linarith
  have hi := (primitive_general U (alpha_summable hU) (x+H) (by linarith)).1
  have h1 : IntegrableOn (TriSD3Proof.Z U) (Ioc 0 x) := hi.mono_set (Ioc_subset_Ioc_right hh)
  have h2 : IntegrableOn (TriSD3Proof.Z U) (Ioc x (x+H)) := hi.mono_set (Ioc_subset_Ioc_left hx.le)
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mpr h2)
  rw [intervalIntegral.integral_of_le hx.le,intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_of_le (hx.le.trans hh),prim_split hU hx T,
    prim_split hU (add_pos hx hH) T] at he
  unfold low
  simp_rw [mul_sub,sub_div,Finset.sum_sub_distrib]
  linear_combination he

end StripGrid
end
end

section
noncomputable section
open MeasureTheory Filter Set
namespace StripGrid

lemma transfer {μ : Measure ℝ} (r : ℝ → ℂ) (g : ℕ → ℝ → ℝ) (C : ℝ)
    (hr : Integrable (fun x => ‖r x‖^2) μ)
    (hg : ∀ m x, 0 ≤ g m x)
    (hi : ∀ᶠ m in atTop, Integrable (g m) μ ∧ (∫ x, g m x ∂μ) ≤ C)
    (hp : ∀ᵐ x ∂μ, ∃ q : ℕ → ℂ, Tendsto q atTop (nhds (r x)) ∧
      ∀ᶠ m in atTop, ‖q m‖^2 ≤ g m x) :
    (∫ x, ‖r x‖^2 ∂μ) ≤ C := by
  let G := fun m x => min (‖r x‖^2) (g m x)
  have hG (m : ℕ) (x : ℝ) : 0 ≤ G m x := le_min (sq_nonneg _) (hg _ _)
  have hj : ∀ᶠ m in atTop, Integrable (G m) μ := by
    filter_upwards [hi] with m hm
    apply hr.mono_nonneg (hr.aemeasurable.min hm.1.aemeasurable).aestronglyMeasurable
    · exact Eventually.of_forall (hG m)
    · exact Eventually.of_forall fun _ => min_le_left _ _
  have ht : Tendsto (fun m => ∫ x, G m x ∂μ) atTop (nhds (∫ x, ‖r x‖^2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hr ?_
    · filter_upwards [hj] with m hm
      exact hm.aestronglyMeasurable
    · filter_upwards with m
      filter_upwards with x
      rw [Real.norm_of_nonneg (hG m x)]
      exact min_le_left _ _
    · filter_upwards [hp] with x hx
      obtain ⟨q,hq,hb⟩ := hx
      have hq' := (tendsto_const_nhds (x:=‖r x‖^2)).min (hq.norm.pow 2)
      rw [min_self] at hq'
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hq' tendsto_const_nhds
      · filter_upwards [hb] with m hm
        exact min_le_min le_rfl hm
      · exact Eventually.of_forall fun _ => min_le_left _ _
  apply le_of_tendsto ht
  filter_upwards [hi,hj] with m hm hjm
  exact (integral_mono hjm hm.1 (fun _ => min_le_right _ _)).trans hm.2

lemma avoid (H : ℝ) : ∀ᵐ x : ℝ, ∀ n : ℕ, x + H ≠ n := by
  apply ae_all_iff.mpr
  intro n
  have h : ∀ᵐ x : ℝ, x ≠ (n:ℝ)-H := by
    rw [ae_iff]
    simpa only [not_ne_iff,Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) ((n:ℝ)-H))
  filter_upwards [h] with x hx
  exact fun he => hx (by linarith)

def psi (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

lemma psi_meas : Measurable psi :=
  (measurable_of_countable (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n)).comp
    measurable_id.nat_floor

lemma psi_bound (x t : ℝ) (hx : x ≤ t) : ‖psi x‖ ≤ psi t := by
  have h0 : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n := fun _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [Real.norm_of_nonneg (show 0 ≤ psi x from Finset.sum_nonneg fun _ _ => h0 _)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hx)) (fun _ _ _ => h0 _)

lemma residual_int {X H : ℝ} (hX : 2 ≤ X) (hH : H ≤ X) (F : ℝ → ℂ) (hF : Continuous F) :
    IntegrableOn (fun x => ‖((psi (x+H)-psi x-H:ℝ):ℂ)+F x‖^2) (Icc X (2*X)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.continuousOn (s:=Icc X (2*X)))
  have hs : Measurable (fun x => ((psi (x+H)-psi x-H:ℝ):ℂ)+F x) :=
    (Complex.continuous_ofReal.measurable.comp (((psi_meas.comp
      (measurable_id.add_const H)).sub psi_meas).sub_const H)).add hF.measurable
  apply IntegrableOn.of_bound measure_Icc_lt_top (hs.norm.pow_const 2).aestronglyMeasurable
    ((psi (3*X)+psi (3*X)+‖H‖+M)^2)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ (hM x hx))
  rw [Complex.norm_real]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (psi_bound _ _ (by linarith [hx.2]))
      (psi_bound _ _ (by linarith [hx.2])))) le_rfl)

end StripGrid
end
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace TriSD3Proof
namespace Uns

lemma kern_int : Integrable (P 1) ∧ (∫ w : ℝ, P 1 w) = 1 := by
  have h : P 1 = fun w : ℝ => (Real.pi)⁻¹*(1+w^2)⁻¹ := by
    funext w
    simp [P,mul_comm]
  rw [h]
  refine ⟨integrable_inv_one_add_sq.const_mul _, ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

lemma scale_eq (f : ℝ → ℝ) {U : ℝ} (hu : 0 < U) :
    (∫ w : ℝ, P 1 w * f (w/U)) = ∫ v : ℝ, P U v * f v := by
  let g := fun v => P U v * f v
  have he : (fun w => P 1 w*f (w/U)) = fun w => U⁻¹*g (w/U) := by
    funext w
    have hp : U^2*(w/U)^2 = w^2 := by field_simp
    unfold g P
    rw [hp,one_pow,one_mul]
    field_simp
  rw [he, integral_const_mul, Measure.integral_comp_div g U,abs_of_pos hu,smul_eq_mul,
    inv_mul_cancel_left₀ hu.ne']

lemma kernel_limit (f : ℝ → ℝ) (hfm : Measurable f) (hfc : ContinuousAt f 0)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ v ∈ Icc (-1:ℝ) 1, ‖f v‖ ≤ C) :
    Tendsto (fun M : ℕ => ∫ v in Icc (-1:ℝ) 1, P ((M:ℝ)^4) v * f v) atTop (𝓝 (f 0)) := by
  let F := (Icc (-1:ℝ) 1).indicator f
  have hF : Measurable F := hfm.indicator measurableSet_Icc
  have hd : F =ᶠ[𝓝 0] f := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with v hv
    exact indicator_of_mem hv _
  have ht : Tendsto F (𝓝 0) (𝓝 (f 0)) := hfc.congr' hd.symm
  have hb (v : ℝ) : ‖F v‖ ≤ C := by
    by_cases hv : v ∈ Icc (-1:ℝ) 1
    · exact (show ‖F v‖ = ‖f v‖ by rw [show F v = f v from indicator_of_mem hv _]).trans_le
        (hbound v hv)
    rw [show F v = 0 from indicator_of_notMem hv _,norm_zero]
    exact hC
  let U := fun M : ℕ => (M:ℝ)^4
  let G := fun M w => P 1 w*F (w/U M)
  have hu : Tendsto U atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁:=fun M : ℕ => (M:ℝ)) ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact le_self_pow₀ (by exact_mod_cast hM) (by norm_num : (4:ℕ) ≠ 0)
  have hm (M : ℕ) : AEStronglyMeasurable (G M) volume := by
    have hp : Measurable (P 1) := by unfold P;fun_prop
    exact (hp.mul (hF.comp (measurable_id.div_const _))).aestronglyMeasurable
  have hdc : Tendsto (fun M => ∫ w : ℝ, G M w) atTop (𝓝 (∫ w : ℝ, P 1 w*f 0)) := by
    apply tendsto_integral_of_dominated_convergence (fun w => ‖P 1 w‖*C) hm
      (kern_int.1.norm.mul_const C)
    · intro M
      filter_upwards with w
      unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    · filter_upwards with w
      exact tendsto_const_nhds.mul (ht.comp (hu.const_div_atTop w))
  rw [integral_mul_const,kern_int.2,one_mul] at hdc
  apply hdc.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  unfold G
  rw [scale_eq F (show 0 < U M by unfold U;positivity), ← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (ae_of_all _ (fun _ => (indicator_mul_right _ _ _).symm))

end Uns
end TriSD3Proof
end

open MeasureTheory Set Filter Topology
noncomputable section
namespace TriSD3Proof
namespace Uns
open Chg

def front (N : ℕ) (a v : ℝ) :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * step a (A n v)

def smooth (N : ℕ) (x H v : ℝ) :=
  Real.exp (-v/2) * (front N (x+H) v - front N x v) - Real.exp (v/2) * H

lemma front_meas (N : ℕ) (a : ℝ) : Measurable (front N a) := by
  have hm : Measurable (step a) :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
  apply Finset.measurable_fun_sum
  intro n _
  exact measurable_const.mul (hm.comp (show Measurable (A n) by unfold A; fun_prop))

lemma front_cont (N : ℕ) {a : ℝ} (ha : ∀ n : ℕ, a ≠ n) : ContinuousAt (front N a) 0 := by
  have localc (n : ℕ) : ContinuousAt (fun v => step a (A n v)) 0 := by
    have he : A n 0 = n := by simp [A]
    have ht : Tendsto (A n) (𝓝 0) (𝓝 (n:ℝ)) := by
      rw [← he]
      exact (show Continuous (A n) by unfold A;fun_prop).continuousAt
    rcases lt_or_gt_of_ne (ha n) with h|h
    · have hd : (fun v => step a (A n v)) =ᶠ[𝓝 0] (fun _ => 0) := by
        filter_upwards [ht.eventually (lt_mem_nhds h)] with v hv
        exact ite_eq_right (not_le.mpr hv)
      exact continuousAt_const.congr hd.symm
    · have hd : (fun v => step a (A n v)) =ᶠ[𝓝 0] (fun _ => 1) := by
        filter_upwards [ht.eventually (gt_mem_nhds h)] with v hv
        exact ite_eq_left (le_of_lt hv)
      exact continuousAt_const.congr hd.symm
  exact tendsto_finsetSum (f:=fun n v => ArithmeticFunction.vonMangoldt n * step a (A n v))
    (a:=fun n => ArithmeticFunction.vonMangoldt n * step a (A n 0)) _ (fun n _ =>
      tendsto_const_nhds.mul (localc n))

lemma front_bound (N : ℕ) (a v : ℝ) :
    ‖front N a v‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖ArithmeticFunction.vonMangoldt n‖ := by
  unfold front
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  unfold step
  split_ifs <;> simp

lemma front_zero (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (hN : a ≤ N) :
    front N a 0 = ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, ArithmeticFunction.vonMangoldt n := by
  have h : ⌊a⌋₊ ≤ N := by exact_mod_cast (Nat.floor_le ha).trans hN
  have he : (Finset.Icc 1 N).filter (fun n : ℕ => (n:ℝ) ≤ a) = Finset.Icc 1 ⌊a⌋₊ := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, ← Nat.le_floor_iff ha]
    omega
  rw [← he,Finset.sum_filter,front]
  apply Finset.sum_congr rfl
  intro n _
  simp [step,A, mul_ite]

lemma smooth_meas (N : ℕ) (x H : ℝ) : Measurable (smooth N x H) := by
  have h := front_meas N
  unfold smooth
  fun_prop

lemma smooth_cont (N : ℕ) (x H : ℝ) (hx : ∀ n : ℕ, x ≠ n) (hx' : ∀ n : ℕ, x+H ≠ n) :
    ContinuousAt (smooth N x H) 0 := by
  have h₁ := front_cont N hx
  have h₂ := front_cont N hx'
  unfold smooth
  fun_prop

lemma smooth_bound (N : ℕ) (x H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Icc (-1:ℝ) 1, ‖smooth N x H v‖ ≤ C := by
  let B := ∑ n ∈ Finset.Icc 1 N, ‖ArithmeticFunction.vonMangoldt n‖
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨Real.exp 1*(B+B) + Real.exp 1*‖H‖,by positivity,?_⟩
  intro v hv
  have hr (t : ℝ) (ht : t ≤ 1) : ‖Real.exp t‖ ≤ Real.exp 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ht
  unfold smooth
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  apply add_le_add
  · exact mul_le_mul (hr _ (by linarith [hv.1]))
      ((norm_sub_le _ _).trans (add_le_add (front_bound N (x+H) v) (front_bound N x v)))
      (norm_nonneg _) (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (hr _ (by linarith [hv.2])) (norm_nonneg _)

end Uns
end TriSD3Proof
end

open MeasureTheory Set Filter Topology
noncomputable section
namespace TriSD3Proof
namespace Uns
open Chg

lemma front_orb {x H : ℝ} (hx : 2 ≤ x) (hh : 0 < H) (U : ℝ) (N : ℕ) (v : ℝ) :
    orb U N (step (x+H)) v - orb U N (step x) v =
      t U v * (front N (x+H) v-front N x v) := by
  unfold orb front
  rw [← mul_sub,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : 2 ≤ A n v
  · simp [B,h]
  have h1 : A n v ≤ x := by linarith
  have h2 : A n v ≤ x+H := by linarith
  simp [B,h,step,h1,h2]

lemma smooth_integral {x H : ℝ} (hx : 2 ≤ x) (hh : 0 < H) (U : ℝ) (N : ℕ) :
    (∫ v in Icc (-1:ℝ) 1, P U v * smooth N x H v) =
      (∫ t in Ioc x (x+H), dens U N t) := by
  obtain ⟨hi,he⟩ := step_result U N (x+H)
  obtain ⟨hi',he'⟩ := step_result U N x
  have h : (fun v => P U v*smooth N x H v) = fun v =>
      (orb U N (step (x+H)) v - b U v * max 0 (x+H-2)) -
      (orb U N (step x) v - b U v * max 0 (x-2)) := by
    funext v
    rw [max_eq_right (by linarith : 0 ≤ x+H-2),max_eq_right (by linarith : 0 ≤ x-2),
      sub_eq_iff_eq_add.mp (front_orb hx hh U N v)]
    unfold t b smooth
    ring
  rw [h, integral_sub hi hi', he, he',cum,cum]
  have h1 : IntervalIntegrable (dens U N) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (dens_int U N x)
  have h2 : IntervalIntegrable (dens U N) volume 2 (x+H) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (dens_int U N (x+H))
  rw [← intervalIntegral.integral_of_le (show 2 ≤ x+H by linarith),
    ← intervalIntegral.integral_of_le hx,← intervalIntegral.integral_of_le (show x ≤ x+H by linarith)]
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 (h1.symm.trans h2)]

end Uns
open Uns

theorem unsmooth {x H : ℝ} {N : ℕ} (hx : 2 ≤ x) (hH : 0 < H) (hN : x+H ≤ N)
    (hx₀ : ∀ n : ℕ, x ≠ n) (hx₁ : ∀ n : ℕ, x+H ≠ n) :
    let ψ := fun u : ℝ => ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ArithmeticFunction.vonMangoldt n
    Tendsto (fun M : ℕ => ∫ t in Set.Ioc x (x+H), dens ((M:ℝ)^4) N t)
      atTop (nhds (ψ (x+H)-ψ x-H)) := by
  intro ψ
  obtain ⟨C,hC,hb⟩ := smooth_bound N x H
  have he : smooth N x H 0 = ψ (x+H)-ψ x-H := by
    unfold smooth ψ
    rw [front_zero N (by linarith : 0 ≤ x+H) hN, front_zero N (by linarith : 0 ≤ x) (by linarith)]
    simp
  rw [← he]
  apply (kernel_limit _ (smooth_meas N x H) (smooth_cont N x H hx₀ hx₁) C hC hb).congr'
  exact Filter.Eventually.of_forall (fun _ => smooth_integral hx hH _ N)

end TriSD3Proof
end
end

section
open MeasureTheory Set Filter TriSD3Local TriSD3Proof
noncomputable section
namespace StripGrid

lemma has_table (Z₀ : ℝ) : ∃ T : Finset ℝ, table Z₀ T := by
  have hs := alpha_summable (le_refl (1:ℝ))
  have hm := hs.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (Real.exp_pos (-Z₀)))
  have hf : {y : ℝ | ¬ ‖alpha 1 y‖ < Real.exp (-Z₀)}.Finite := hm
  have hset : {y : ℝ | y ∈ Icc (-Z₀) Z₀ ∧ 0 < TriSD3Proof.mult y}.Finite := by
    apply hf.subset
    intro y hy
    change ¬ ‖alpha 1 y‖ < Real.exp (-Z₀)
    rw [alpha_norm,div_one,not_lt]
    have h1 : 1 ≤ wt y := by unfold wt;exact_mod_cast (show 1 ≤ analyticOrderNatAt riemannZeta (rho y) from hy.2)
    have h2 : |y| ≤ Z₀ := abs_le.mpr hy.1
    exact (Real.exp_le_exp.mpr (neg_le_neg h2)).trans (le_mul_of_one_le_left
      (Real.exp_pos _).le h1)
  exact ⟨hset.toFinset, fun _ => hset.mem_toFinset⟩

lemma sharp_cont (T : Finset ℝ) (H : ℝ) : Continuous (fun x => sharp T x H) := by
  apply continuous_finsetSum
  intro y _
  have hc : Continuous (fun x : ℝ => (x:ℂ)^rho y) :=
    Complex.continuous_ofReal_cpow_const (by rw [rho_re];norm_num)
  exact (((hc.comp (continuous_id.add_const H)).sub hc).const_mul _).div_const _

lemma low_limit (T : Finset ℝ) (x H : ℝ) :
    Tendsto (fun M : ℕ => low ((M:ℝ)^4) T x H) atTop (nhds (sharp T x H)) := by
  unfold low sharp
  apply tendsto_finsetSum
  intro y _
  have h1 : Tendsto (fun M : ℕ => (M:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun M : ℕ => Real.exp (-|y|/(M:ℝ)^4)) atTop (nhds 1) := by
    simpa only [Real.exp_zero,Function.comp_def] using
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := -|y|)).div_atTop h1))
  have h3 : Tendsto (fun M : ℕ => alpha ((M:ℝ)^4) y) atTop (nhds (TriSD3Proof.mult y:ℂ)) := by
    simpa only [Function.comp_apply,alpha,wt,TriSD3Proof.mult,Complex.ofReal_one,mul_one,
      Complex.ofReal_natCast] using
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp h2).const_mul (wt y:ℂ))
  exact (h3.mul_const _).div_const _

def trial (T : Finset ℝ) (N : ℕ) (x H : ℝ) (M : ℕ) : ℂ :=
  ((∫ t in Ioc x (x+H), dens ((M:ℝ)^4) N t:ℝ):ℂ) + low ((M:ℝ)^4) T x H

lemma trial_limit (T : Finset ℝ) {x H : ℝ} {N : ℕ} (hx : 2 ≤ x) (hH : 0 < H)
    (hN : x+H ≤ N) (hx₀ : ∀ n : ℕ, x ≠ n) (hx₁ : ∀ n : ℕ, x+H ≠ n) :
    Tendsto (trial T N x H) atTop (nhds (((psi (x+H)-psi x-H:ℝ):ℂ)+sharp T x H)) := by
  have hu := unsmooth hx hH hN hx₀ hx₁
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hu).add (low_limit _ _ _)

theorem window (hRH : RiemannHypothesis) : ∃ A : ℝ, 0 < A ∧
    ∀ (X H : ℝ) (M N : ℕ) (T : Finset ℝ) (x : ℝ),
    2 ≤ X → 0 < H → H ≤ X → 3 ≤ M → X ≤ M → 6*X ≤ N → x ∈ Icc X (2*X) →
    let F := liftWave (high ((M:ℝ)^4) T)
    ‖trial T N x H M + F (x+H) - F x‖ ≤ A / X := by
  obtain ⟨A,hA,ha⟩ := point_approx hRH
  refine ⟨4*A,by positivity,?_⟩
  intro X H M N T x hX hH hh hM hmx hN hx F
  let U := (M:ℝ)^4
  have hU : 1 ≤ U := one_le_pow₀ (by linarith)
  have hu : 0 < U := by linarith
  have hu' : X^4 ≤ U := pow_le_pow_left₀ (by linarith) hmx 4
  have hx0 : 0 < X := by linarith
  have hx2 : 2 ≤ x := hX.trans hx.1
  have hx' : 0 < x := by linarith
  have hi : IntegrableOn (dens U N) (Ioc x (x+H)) :=
    (Chg.dens_int _ _ _).mono_set (Ioc_subset_Ioc_left hx2)
  have hj : IntegrableOn (TriSD3Proof.Z U) (Ioc x (x+H)) :=
    (primitive_general U (alpha_summable hU) (x+H) (by linarith)).1.mono_set
      (Ioc_subset_Ioc_left hx'.le)
  have he : trial T N x H M + F (x+H) - F x =
      ∫ t in Ioc x (x+H), (dens U N t:ℂ) + TriSD3Proof.Z U t := by
    have hi' : Integrable (fun t => (dens U N t:ℂ)) (volume.restrict (Ioc x (x+H))) := hi.ofReal
    rw [integral_add hi' hj,integral_complex_ofReal,cut_exact hU hx' hH T]
    unfold trial F U
    ring
  rw [he]
  have hpt (t : ℝ) (ht : t ∈ Ioc x (x+H)) :
      ‖(dens U N t:ℂ) + TriSD3Proof.Z U t‖ ≤ A * (4 / X^2) := by
    have ht1 := hx.1.trans ht.1.le
    have ht2 : t ≤ 3*X := by linarith [ht.2,hx.2]
    apply (ha M N t hM (hX.trans ht1) (by linarith)).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    have h1 : t / U ≤ 3 / X^2 := by
      rw [div_le_div_iff₀ hu (by positivity)]
      have hxl : X^3 ≤ X^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg X)]
    have h2 : 1 / t^2 ≤ 1 / X^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hx0.le ht1 2)
    exact (add_le_add h1 h2).trans_eq (by ring)
  apply (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hpt).trans
  rw [Real.volume_real_Ioc, add_sub_cancel_left,max_eq_left hH.le]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A*(4/X^2))).trans_eq (by field_simp)

end StripGrid
end
end

section
open MeasureTheory Set Filter TriSD3Local
noncomputable section
namespace StripGrid

def major (X H A : ℝ) (F : ℝ → ℂ) (x : ℝ) : ℝ :=
  3 * ((A/X)^2 + ‖F (x+H)‖^2 + ‖F x‖^2)

lemma major_nn (X H A : ℝ) (F : ℝ → ℂ) (x : ℝ) : 0 ≤ major X H A F x := by
  unfold major
  positivity

lemma major_bound {X H A x : ℝ} {F : ℝ → ℂ} {q : ℂ}
    (h : ‖q + F (x+H) - F x‖ ≤ A/X) : ‖q‖^2 ≤ major X H A F x := by
  have hh : ‖q‖ ≤ A/X + ‖F (x+H)‖ + ‖F x‖ := by
    calc
      _ = ‖q + F (x+H) - F x - F (x+H) + F x‖ := by congr 1;ring
      _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left h _)) _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  unfold major
  nlinarith only [sq_nonneg (A/X - ‖F (x+H)‖),sq_nonneg (A/X - ‖F x‖),
    sq_nonneg (‖F (x+H)‖ - ‖F x‖)]

lemma major_int {X H A C : ℝ} {F : ℝ → ℂ}
    (hX : 2 ≤ X) (hH : 0 < H) (hh : H ≤ X) (hc : ContinuousOn F (Ioi 0))
    (hf : (∫ u in Icc X (3*X), ‖F u‖^2) ≤ C * Real.log (2*X)^2) :
    IntegrableOn (major X H A F) (Icc X (2*X)) ∧
      (∫ x in Icc X (2*X), major X H A F x) ≤
        (3 * (A^2 + C + C)) * Real.log (2*X)^2 := by
  let g := fun x : ℝ => ‖F x‖^2
  have hx0 : 0 < X := by linarith
  have hgc : ContinuousOn g (Ioi 0) := hc.norm.pow 2
  have hi : IntegrableOn g (Icc X (3*X)) :=
    (hgc.mono (show Icc X (3*X) ⊆ Ioi 0 from fun _ hx => hx0.trans_le hx.1)).integrableOn_compact isCompact_Icc
  have hi' : IntegrableOn g (Icc X (2*X)) := hi.mono_set (Icc_subset_Icc_right (by linarith))
  have hj : IntegrableOn (fun x => g (x+H)) (Icc X (2*X)) :=
    (hgc.comp (continuous_id.add_const H).continuousOn
      (fun x hx => show 0 < x+H by linarith [hx.1])).integrableOn_compact isCompact_Icc
  have hcst : IntegrableOn (fun _ => (A/X)^2) (Icc X (2*X)) := integrableOn_const measure_Icc_lt_top.ne
  have hnn : 0 ≤ᵐ[volume.restrict (Icc X (3*X))] g := Eventually.of_forall fun _ => sq_nonneg _
  have hu : (∫ u in Icc X (2*X), g u) ≤ C * Real.log (2*X)^2 := by
    apply le_trans _ hf
    apply setIntegral_mono_set hi hnn
    exact Eventually.of_forall (Icc_subset_Icc_right (by linarith))
  have hv : (∫ u in Icc X (2*X), g (u+H)) ≤ C * Real.log (2*X)^2 := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : X ≤ 2*X),
      intervalIntegral.integral_comp_add_right,intervalIntegral.integral_of_le (by linarith),
      ←integral_Icc_eq_integral_Ioc]
    apply le_trans _ hf
    apply setIntegral_mono_set hi hnn
    exact Eventually.of_forall (Icc_subset_Icc (by linarith) (by linarith))
  have hw : (∫ _u in Icc X (2*X), (A/X)^2) ≤ A^2 * Real.log (2*X)^2 := by
    rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
    have hlog : 1 ≤ Real.log (2*X) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    calc
      _ = A^2 / X := by field_simp;ring
      _ ≤ A^2 := div_le_self (sq_nonneg _) (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hlog)
  constructor
  · exact ((hcst.add hj).add hi').const_mul _
  · unfold major
    have hk : IntegrableOn (fun x => (A/X)^2 + g (x+H)) (Icc X (2*X)) := hcst.add hj
    change (∫ x in Icc X (2*X), 3 * ((A/X)^2 + g (x+H) + g x)) ≤ _
    rw [integral_const_mul, integral_add hk hi', integral_add hcst hj]
    change 3 * ((∫ _u in Icc X (2*X), (A/X)^2) + (∫ u in Icc X (2*X), g (u+H)) +
      (∫ u in Icc X (2*X), g u)) ≤ _
    linarith only [hu,hv,hw]

end StripGrid
end
end

open StripGrid MeasureTheory Set Filter

theorem Conjectures.TriangleLogSaving.Z01bV2 :
RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let ψ : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
∃ C : ℝ, 0 < C ∧ ∀ X H Z : ℝ, 2 ≤ X → 1 ≤ H → H ≤ X →
 X^2 ≤ Z → Z < 2*X^2 →
 ∃ Γ : Finset ℝ, full (Set.Icc (-Z) Z) Γ ∧
 let r : ℝ → ℂ := fun x => ((ψ (x+H)-ψ x-H:ℝ):ℂ) +
  ∑ y ∈ Γ, (mult y:ℂ)*(((x+H:ℝ):ℂ)^(ρ y)-(x:ℂ)^(ρ y))/ρ y
 MeasureTheory.IntegrableOn (fun x => ‖r x‖^2) (Set.Icc X (2*X)) ∧
 (∫ x in Set.Icc X (2*X), ‖r x‖^2) ≤ C*Real.log (2*X)^2 := by
  intro hRH ρ mult₀ full ψ
  obtain ⟨A,hA,ha⟩ := window hRH
  obtain ⟨B,hB,hb⟩ := lift_energy
  refine ⟨3*(A^2+B+B),by positivity,?_⟩
  intro X H Z₀ hX hH hh hz _
  obtain ⟨T,ht⟩ := has_table Z₀
  refine ⟨T,ht,?_⟩
  intro r
  have hr : IntegrableOn (fun x => ‖r x‖^2) (Icc X (2*X)) :=
    residual_int hX hh _ (sharp_cont T H)
  refine ⟨hr,?_⟩
  let N := ⌈6*X⌉₊
  have hN : 6*X ≤ N := Nat.le_ceil _
  let G := fun M : ℕ => major X H A (liftWave (high ((M:ℝ)^4) T))
  have hm : ∀ᶠ M : ℕ in atTop, 3 ≤ M ∧ X ≤ M := by
    filter_upwards [eventually_ge_atTop 3, (tendsto_natCast_atTop_atTop
      (R := ℝ)).eventually (eventually_ge_atTop X)] with M hM hmx
    exact ⟨hM,hmx⟩
  apply transfer r G _ hr (fun _ _ => major_nn _ _ _ _ _)
  · filter_upwards [hm] with M hM
    have hu : (1:ℝ) ≤ (M:ℝ)^4 := one_le_pow₀ (by linarith [hM.2])
    have hs := high_sum hu T
    exact major_int hX (by linarith) hh (lift_cont hs)
      (hb X _ hX hs (high_bound hu hz ht) (high_zero hz ht _))
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (avoid 0),
      ae_restrict_of_ae (avoid H)] with x hx hx₀ hx₁
    have hx' : 2 ≤ x := hX.trans hx.1
    have hx₀' : ∀ n : ℕ, x ≠ n := by simpa using hx₀
    refine ⟨trial T N x H, trial_limit T hx' (by linarith) (by linarith [hx.2]) hx₀' hx₁, ?_⟩
    filter_upwards [hm] with M hM
    exact major_bound (ha X H M N T x hX (by linarith) hh hM.1 hM.2 hN hx)
