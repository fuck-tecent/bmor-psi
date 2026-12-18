import Mathlib

section
open MeasureTheory
noncomputable section
namespace CP3

def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
def g (x : ℝ) : ℝ := if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0
def G (s : ℝ) : ℂ := ∫ x : ℝ, (g x : ℂ) * e (-s * x)
def b (d : ℝ) : ℂ := ∫ x : ℝ, ((g (x + d) * g (x - d) : ℝ) : ℂ)

end CP3
end
end

section
-- Fourier decay calculation from our Sr45Cut2.
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace SC2

def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
def g (x : ℝ) : ℝ := if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0
def G (s : ℝ) : ℂ := ∫ x : ℝ, (g x : ℂ) * e (-s * x)
def b (r : ℤ) (d : ℝ) : ℂ :=
  ∫ x : ℝ, ((g (x + d) * g (x - d) : ℝ) : ℂ) * e (-2 * Real.pi * (r : ℝ) * x)

lemma helix (x : ℝ) : e x + e (-x) = 2 * (Real.cos x:ℂ) := by
  rw [e,e,mul_comm Complex.I,mul_comm Complex.I,
    Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

lemma erule (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma interp (s x : ℝ) :
    ((Real.cos (Real.pi*x/2))^2:ℝ) * e (-s*x) =
      e (-s*x)/2 + e ((Real.pi-s)*x)/4 + e ((-Real.pi-s)*x)/4 := by
  have ht : 2 * (Real.cos (Real.pi*x/2))^2 = 1+Real.cos (Real.pi*x) := by
    linarith [show Real.cos (Real.pi*x) =
      2 * Real.cos (Real.pi*x/2)^2 - 1 by
      rw [← Real.cos_two_mul]; congr 1; ring]
  rw [show (Real.pi-s)*x = Real.pi*x + -s*x by ring,
    show (-Real.pi-s)*x = -(Real.pi*x)+ -s*x by ring, erule,erule]
  rw [show Real.cos (Real.pi*x/2)^2 = (1+Real.cos (Real.pi*x))/2 by linarith]
  rw [Complex.ofReal_div, Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show (Real.cos (Real.pi*x):ℂ) = (e (Real.pi*x) + e (-(Real.pi*x)))/2 by
    rw [helix]; ring]
  ring

lemma intfreq (w : ℝ) :
    (∫ x in Set.Icc (-1:ℝ) 1, e (w*x)) = 2 * (Real.sinc w:ℂ) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by norm_num : (-1:ℝ) ≤ 1)]
  by_cases hw : w = 0
  · subst w
    norm_num [e]
  have hex : e = (fun t : ℝ => Complex.exp ((t:ℂ) * Complex.I)) := by
    ext x
    rw [e,mul_comm]
  rw [intervalIntegral.integral_comp_mul_left e hw,hex, mul_neg_one, mul_one,
      integral_exp_mul_I_eq_sinc]
  simp only [Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hw]

lemma sum_form (s : ℝ) :
    G s = (Real.sinc s : ℂ) + (Real.sinc (Real.pi - s):ℂ)/2 +
      (Real.sinc (Real.pi+s):ℂ)/2 := by
  let S := Set.Icc (-1:ℝ) 1
  let H := fun x : ℝ => e (-s*x)/2 + e ((Real.pi-s)*x)/4 + e ((-Real.pi-s)*x)/4
  have he : (fun x : ℝ => (g x:ℂ)*e (-s*x)) = S.indicator H := by
    funext x
    by_cases hx : |x| ≤ 1
    · rw [Set.indicator_of_mem (show x ∈ S from abs_le.mp hx),g,ite_eq_left hx]
      exact interp s x
    · rw [Set.indicator_of_notMem (show x ∉ S from fun h => hx (abs_le.mpr h)),g,
        ite_eq_right hx,Complex.ofReal_zero,zero_mul]
  have hf' (w : ℝ) (a : ℂ) : Integrable (fun x : ℝ => e (w*x)/a) (volume.restrict (Set.Icc (-1:ℝ) 1)) := by
    unfold e
    exact Continuous.integrableOn_Icc (by fun_prop)
  rw [G,he,integral_indicator measurableSet_Icc]
  unfold H
  have hi : Integrable (fun x : ℝ => e (-s*x)/2 + e ((Real.pi-s)*x)/4)
      (volume.restrict (Set.Icc (-1:ℝ) 1)) := (hf' (-s) 2).add (hf' (Real.pi-s) 4)
  rw [integral_add hi (hf' (-Real.pi-s) 4),integral_add (hf' (-s) 2) (hf' (Real.pi-s) 4),
    integral_div,integral_div,integral_div]
  rw [intfreq,intfreq,intfreq,Real.sinc_neg,
    show -Real.pi-s = -(Real.pi+s) by ring,Real.sinc_neg]
  ring

lemma boundG (h : G 0 = 1) (s : ℝ) : ‖G s‖ ≤ 1 := by
  have h₀ : (∫ x : ℝ, g x) = 1 := by
    apply Complex.ofReal_injective
    simp only [G,e,neg_zero,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,
      integral_complex_ofReal] at h
    simpa only [Complex.ofReal_one] using h
  unfold G
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← h₀]
  apply integral_congr_ae
  filter_upwards with x
  have hx : 0 ≤ g x := by unfold g;split <;> positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,e,
    mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma side : G 0 = 1 ∧ G Real.pi = (1 / 2 : ℂ) ∧ G (-Real.pi) = (1 / 2 : ℂ) := by
  have hp : Real.sinc Real.pi = 0 := by
    rw [Real.sinc_of_ne_zero Real.pi_ne_zero,Real.sin_pi,zero_div]
  have hp2 : Real.sinc (Real.pi+Real.pi) = 0 := by
    rw [Real.sinc_of_ne_zero (by positivity),Real.sin_add, Real.sin_pi]
    simp
  rw [sum_form,sum_form,sum_form]
  simp [hp,hp2,sub_neg_eq_add]

lemma explicitG (s : ℝ) (h0 : s ≠ 0) (hp : s ≠ Real.pi) (hn : s ≠ -Real.pi) :
    G s = ((Real.pi ^ 2 * Real.sin s / (s * (Real.pi ^ 2 - s ^ 2)) : ℝ) : ℂ) := by
  have hp' : Real.pi-s ≠ 0 := sub_ne_zero.mpr hp.symm
  have hn' : Real.pi+s ≠ 0 := by intro h; exact hn (by linarith)
  have h₂ : Real.pi^2-s^2 ≠ 0 := by
    rw [sq_sub_sq];exact mul_ne_zero hn' hp'
  have hid : Real.sinc s+Real.sinc (Real.pi-s)/2+Real.sinc (Real.pi+s)/2 =
      Real.pi^2 * Real.sin s / (s*(Real.pi^2-s^2)) := by
    rw [Real.sinc_of_ne_zero h0,Real.sinc_of_ne_zero hp',Real.sinc_of_ne_zero hn',
      Real.sin_pi_sub,Real.sin_add,Real.sin_pi,Real.cos_pi]
    field_simp
    ring
  rw [sum_form,← hid]
  push_cast
  rfl

end SC2
end

open MeasureTheory
namespace SC2

theorem decayG (hsmall : ∀ s : ℝ, ‖G s‖ ≤ 1)
    (he : ∀ s : ℝ, s ≠ 0 → s ≠ Real.pi → s ≠ -Real.pi →
       G s = ((Real.pi ^ 2 * Real.sin s / (s * (Real.pi ^ 2 - s ^ 2)) : ℝ) : ℂ)) :
    ∀ s : ℝ, ‖G s‖ ≤ 100 / (1 + |s|) ^ 3 := by
  intro s
  by_cases hs : |s| ≤ 18 / 5
  · refine (hsmall s).trans ((le_div_iff₀ (by positivity : 0 < (1 + |s|) ^ 3)).mpr ?_)
    have h := pow_le_pow_left₀ (show 0 ≤ 1 + |s| by positivity)
      (show 1 + |s| ≤ 1 + (18:ℝ) / 5 by linarith) 3
    linarith
  have hpi : Real.pi ^ 2 < 10 := by
    nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have hsq : 0 < s^2 - Real.pi^2 := by
    nlinarith [sq_abs s]
  have hns : s ≠ 0 := abs_pos.mp (by linarith)
  rw [he s hns (by intro h; rw [h] at hsq; linarith)
      (by intro h; rw [h] at hsq; nlinarith), Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Real.pi),
      abs_of_neg (show Real.pi ^ 2 - s ^ 2 < 0 by linarith)]
  have h1 : |s|^2 * (22/100) ≤ -(Real.pi^2 - s^2) := by nlinarith [sq_abs s]
  have h2 : (1 + |s|)^3 ≤ (23/18*|s|)^3 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : Real.pi^2 * |Real.sin s| ≤ 10 := by
    nlinarith [Real.abs_sin_le_one s, sq_nonneg Real.pi]
  have hu : 0 < |s| := by linarith
  have hv : 0 < -(Real.pi^2 - s^2) := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 10 * (23/18*|s|)^3 := mul_le_mul h3 h2 (by positivity) (by norm_num)
    _ ≤ 100 * (|s| * (|s|^2 * (22/100))) := by
      nlinarith [show 0 ≤ |s|^3 by positivity]
    _ ≤ _ := by gcongr
end SC2
end

section

namespace CP3
open MeasureTheory

theorem g_data : Continuous (fun x => (g x:ℂ)) ∧ Integrable (fun x => (g x:ℂ)) ∧
    ∀ d : ℝ, (∫ x : ℝ, (g x:ℂ)*(g (x+d):ℂ)) = if |d| ≤ 2 then b (d/2) else 0 := by
  have hc : Continuous g := by
    unfold g
    refine continuous_if_le continuous_id.abs continuous_const (by fun_prop)
      continuousOn_const ?_
    intro x hx
    change |x| = 1 at hx
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with rfl|rfl
    · simp
    · simp [neg_div]
  have hc' : Continuous (fun x => (g x:ℂ)) := Complex.continuous_ofReal.comp hc
  refine ⟨hc', hc'.integrable_of_hasCompactSupport ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_
    intro x hx
    by_contra h
    have h' : ¬ |x| ≤ 1 := fun he => h (abs_le.mp he)
    exact hx (by simp [g,h'])
  · intro d
    split
    · unfold b
      rw [← integral_add_right_eq_self (μ := volume)
        (fun x : ℝ => ((g (x+d/2) * g (x-d/2):ℝ):ℂ)) (d/2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [show x+d/2+d/2=x+d by ring,add_sub_cancel_right,Complex.ofReal_mul]
      exact mul_comm _ _
    · rename_i hd
      have hz (x : ℝ) : (g x:ℂ)*(g (x+d):ℂ) = 0 := by
        by_cases h : |x| ≤ 1
        · have h' : ¬ |x+d| ≤ 1 := by
            intro h'
            exact hd (by
              rw [abs_le]
              have h1 := abs_le.mp h
              have h2 := abs_le.mp h'
              constructor <;> linarith)
          simp [g,h']
        · simp [g,h]
      simp_rw [hz]
      exact integral_zero _ _

theorem G_int (hd : ∀ s : ℝ, ‖G s‖ ≤ 100/(1+|s|)^3) (hc : Continuous G) :
    Integrable G := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := (3:ℕ)) (by norm_num)
  refine (h.const_mul 100).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv]
  exact hd s

end CP3
end

section

open MeasureTheory
namespace CP3

theorem finish
    (h : ∀ d : ℝ, Integrable (fun s => e (s*d)*G s*G (-s)/(2*(Real.pi:ℂ))) ∧
      (∫ s : ℝ, e (s*d)*G s*G (-s)/(2*(Real.pi:ℂ))) = if |d| ≤ 2 then b (d/2) else 0) :
    ∀ (n : ℕ) (γ : Fin n → ℝ) (L : ℝ),
      let U : ℝ → ℂ := fun x => ∑ i : Fin n, e (x * γ i)
      let F : ℝ → ℂ := fun s => U (L + s) * U (L - s) * G s * G (-s) / (2 * (Real.pi : ℂ))
      MeasureTheory.Integrable F ∧
      (∫ s : ℝ, F s) =
        ∑ i : Fin n, ∑ j : Fin n,
          if |γ i - γ j| ≤ 2 then b ((γ i - γ j) / 2) * e (L * (γ i + γ j)) else 0 := by
  intro n γ L U F
  let q (i j : Fin n) (s : ℝ) := (e (s*(γ i-γ j))*G s*G (-s)/(2*(Real.pi:ℂ))) *
    e (L*(γ i+γ j))
  have hint (i j : Fin n) : Integrable (q i j) := (h (γ i-γ j)).1.mul_const _
  have hi (i : Fin n) : Integrable (fun s => ∑ j : Fin n, q i j s) :=
    integrable_finsetSum _ (fun j _ => hint i j)
  have hp (s : ℝ) (i j : Fin n) :
      e ((L+s)*γ i) * e ((L-s)*γ j) = e (s*(γ i-γ j)) * e (L*(γ i+γ j)) := by
    unfold e
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have heq : F = fun s => ∑ i : Fin n, ∑ j : Fin n, q i j s := by
    funext s
    unfold F U
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold q
    rw [hp]
    ring
  rw [heq]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold q
  rw [integral_mul_const, (h _).2]
  split <;> simp

end CP3
end

section
open MeasureTheory FourierTransform
namespace CP3

lemma normalized : 𝓕 (fun x => (g x : ℂ)) = fun w : ℝ => G (2*Real.pi*w) := by
  funext w
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold G
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [smul_eq_mul,mul_comm]
  unfold e
  congr 2
  rw [show -2*Real.pi*v*w = -(2*Real.pi*w)*v by ring]
  exact mul_comm _ _

lemma G_cont : Continuous G := by
  have h : Continuous (𝓕 (fun x => (g x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ g_data.2.1
  rw [normalized] at h
  have hc := h.comp (show Continuous (fun s : ℝ => s/(2*Real.pi)) by fun_prop)
  convert hc using 1
  funext s
  simp only [Function.comp_apply]
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*Real.pi ≠ 0)]

lemma invert (hi : Integrable G) (z : ℝ) :
    (∫ s : ℝ, e (s*z)*G s)/(2*(Real.pi:ℂ)) = (g z:ℂ) := by
  have hf : Integrable (𝓕 (fun x => (g x : ℂ))) := by
    rw [normalized]
    exact (integrable_comp_mul_left_iff G (by positivity : (2:ℝ)*Real.pi ≠ 0)).mpr hi
  have h := congrFun (g_data.1.fourierInv_fourier_eq g_data.2.1 hf) z
  rw [normalized, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  have hchange := Measure.integral_comp_mul_left (fun s : ℝ => e (s*z)*G s) (2*Real.pi)
  rw [abs_of_pos (by positivity : 0 < ((2:ℝ)*Real.pi)⁻¹),Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm ((2*(Real.pi:ℂ))⁻¹), ← div_eq_mul_inv] at hchange
  rw [← hchange, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [smul_eq_mul, e, show -2*Real.pi*v* -z = 2*Real.pi*v*z by ring,
    mul_comm Complex.I]
end CP3
end

section
open MeasureTheory
namespace CP3

theorem pair (d : ℝ) :
    Integrable (fun s => e (s*d)*G s*G (-s)/(2*(Real.pi:ℂ))) ∧
    (∫ s : ℝ, e (s*d)*G s*G (-s)/(2*(Real.pi:ℂ))) = if |d| ≤ 2 then b (d/2) else 0 := by
  have hi := G_int (SC2.decayG (SC2.boundG SC2.side.1) SC2.explicitG) G_cont
  let F := fun s x : ℝ => (e (s*(x+d))*G s/(2*Real.pi:ℂ)) * (g x:ℂ)
  have hc := G_cont
  have hg := g_data.1
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hc' : Continuous (Function.uncurry F) := by
      change Continuous (fun z : ℝ × ℝ => (Complex.exp (Complex.I * ((z.1 * (z.2 + d) : ℝ):ℂ))*G z.1/(2*Real.pi:ℂ)) * (g z.2:ℂ))
      exact (((by fun_prop : Continuous (fun z : ℝ × ℝ => Complex.exp
        (Complex.I * ((z.1 * (z.2 + d) : ℝ):ℂ)))).mul
          (hc.comp continuous_fst)).div_const _).mul (hg.comp continuous_snd)
    refine ((hi.norm.mul_prod g_data.2.1.norm).div_const ‖(2*Real.pi:ℂ)‖).mono'
      hc'.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    simp only [F, Function.uncurry, e, norm_mul, norm_div,
      Complex.norm_exp_I_mul_ofReal, one_mul]
    exact le_of_eq (div_mul_eq_mul_div _ _ _)
  have hs (s : ℝ) : (∫ x : ℝ, F s x) = e (s*d)*G s*G (-s)/(2*(Real.pi:ℂ)) := by
    rw [show e (s*d)*G s*G (-s)/(2*(Real.pi:ℂ)) =
        (e (s*d)*G s/(2*(Real.pi:ℂ))) * G (-s) by ring]
    conv_rhs => arg 2; unfold G
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h : e (s*(x+d)) = e (s*d)*e (- -s*x) := by
      unfold e
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp only [F]
    rw [h]
    ring
  have hx (x : ℝ) : (∫ s : ℝ, F s x) = (g x:ℂ)*(g (x+d):ℂ) := by
    unfold F
    rw [integral_mul_const, integral_div, invert hi, mul_comm]
  refine ⟨hF.integral_prod_left.congr (Filter.Eventually.of_forall hs), ?_⟩
  simp_rw [← hs]
  rw [integral_integral_swap hF]
  simp_rw [hx]
  exact g_data.2.2 d

end CP3
end

theorem Conjectures.TriangleLogSaving.Sr45Cut3 : (
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0
let G : ℝ → ℂ := fun s => ∫ x : ℝ, (g x : ℂ) * e (-s * x)
let b : ℝ → ℂ := fun d => ∫ x : ℝ, ((g (x + d) * g (x - d) : ℝ) : ℂ)
∀ (n : ℕ) (γ : Fin n → ℝ) (L : ℝ),
  let U : ℝ → ℂ := fun x => ∑ i : Fin n, e (x * γ i)
  let F : ℝ → ℂ := fun s => U (L + s) * U (L - s) * G s * G (-s) / (2 * (Real.pi : ℂ))
  MeasureTheory.Integrable F ∧
  (∫ s : ℝ, F s) =
    ∑ i : Fin n, ∑ j : Fin n,
      if |γ i - γ j| ≤ 2 then b ((γ i - γ j) / 2) * e (L * (γ i + γ j)) else 0
) := by
  exact CP3.finish CP3.pair
