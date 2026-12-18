import Conjectures.Erdos.P82.Part000

section SourceFourierLeading
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {Ω F I H J : Type*} [Fintype I] [Fintype H] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def leading (I H : Type*) [Fintype I] [Fintype H] (T : Finset J) :
    Finset (Pattern I H J) := univ.filter (Leading T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowChoices (H : Type*) [Fintype H] (T : Finset J) (j : J) : Finset (Finset H) :=
  if j ∈ T then univ else {∅}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def byRows (I : Type*) (g : J → Finset H) : Pattern I H J :=
  Sum.elim (fun _ => ∅) (fun i => univ.filter fun j => i ∈ g j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mult_byRows (g : J → Finset H) (j : J) :
    mult (byRows I g) j = (g j).card := by
  rw [mult, card_filter, Fintype.sum_sum_type]
  simp [byRows]
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem byRows_mem (T : Finset J) (g : J → Finset H)
    (hg : g ∈ Fintype.piFinset (rowChoices H T)) :
    Leading T (byRows I g) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro i j hj
  by_contra hn
  have h := Fintype.mem_piFinset.mp hg j
  simp [rowChoices, hn] at h
  simp [byRows, h] at hj
omit [Fintype I] [Fintype H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem byRows_injective : Function.Injective (byRows (J := J) (H := H) I) := by
  intro f g he
  funext j
  ext i
  have h : j ∈ byRows I f (.inr i) ↔ j ∈ byRows I g (.inr i) := by rw [he]
  simpa [byRows] using h
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem byRows_surj (T : Finset J) (A : Pattern I H J) (h : Leading T A) :
    ∃ g ∈ Fintype.piFinset (rowChoices H T), byRows I g = A := by
  let g (j : J) := univ.filter fun i : H => j ∈ A (.inr i)
  refine ⟨g, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro j
    by_cases ht : j ∈ T
    · simp [rowChoices, ht]
    have hnot (i : H) : j ∉ A (.inr i) := fun hj => ht (h.2 i hj)
    simp [g, rowChoices, ht, hnot]
  · funext i
    cases i with
    | inl i => exact (h.1 i).symm
    | inr i => ext j; simp [byRows, g]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def signProd (e : I ⊕ H → J → ℝ) (A : Pattern I H J) : ℝ :=
  ∏ i, ∏ j ∈ A i, e i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_byRows (e : I ⊕ H → J → ℝ) (g : J → Finset H) :
    signProd e (byRows I g) = ∏ j, ∏ i ∈ g j, e (.inr i) j := by
  rw [signProd, Fintype.prod_sum_type]
  simp only [byRows, Sum.elim_inl, Sum.elim_inr, prod_empty, prod_const_one, one_mul, prod_filter]
  rw [prod_comm]
  exact prod_congr rfl fun j _ => prod_ite_mem_eq _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowValue (M : J → ℕ → ℂ) (T : Finset J) (e : H → J → ℝ) (j : J) : ℂ :=
  ∑ U ∈ rowChoices H T j, M j U.card * ∏ i ∈ U, (e i j : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leading_sum (M : J → ℕ → ℂ) (T : Finset J) (e : I ⊕ H → J → ℝ) :
    ∑ A ∈ leading I H T, (signProd e A : ℂ) * kernel M A =
      ∏ j, rowValue M T (fun i => e (.inr i)) j := by
  unfold rowValue
  rw [prod_univ_sum]
  symm
  refine sum_bij (fun g _ => byRows I g) ?_ ?_ ?_ ?_
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _, byRows_mem T g hg⟩
  · exact fun _ _ _ _ h => byRows_injective h
  · intro A h
    obtain ⟨g,hg,he⟩ := byRows_surj T A (mem_filter.mp h).2
    exact ⟨g,hg,he⟩
  · intro g _
    rw [sign_byRows, kernel, prod_mul_distrib, mul_comm]
    simp only [mult_byRows, Complex.ofReal_prod]
variable [Fintype Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def prior (w : Ω → ℝ) (S : Ω → F) (s : F) (x : Ω) : ℝ :=
  (if S x = s then w x else 0) / mass w S s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cond_prior (w : Ω → ℝ) (S : Ω → F) (s : F) (f : Ω → ℝ) :
    cond w S s f = ∑ x, prior w S s x * f x := by
  rw [cond, slice, sum_div]
  refine sum_congr rfl ?_
  intro x _
  unfold prior
  split <;> simp [div_mul_eq_mul_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leading_cond (w : Ω → ℝ) (S : Ω → F) (s : F)
    (M : J → ℕ → ℂ) (T : Finset J) (f : Ω → ℝ) (e : Ω → I ⊕ H → J → ℝ) :
    ∑ A ∈ leading I H T, (cond w S s (fun x => f x * signProd (e x) A) : ℂ) * kernel M A =
      ∑ x, ((prior w S s x * f x : ℝ) : ℂ) *
        ∏ j, rowValue M T (fun i => e x (.inr i)) j := by
  simp only [cond_prior, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [← leading_sum M T (e x), mul_sum]
  refine sum_congr rfl ?_
  intro A _
  simp only [Complex.ofReal_mul, mul_assoc]
end
end Bounty.Regular82.Fourier
end SourceFourierLeading
section SourceAngleBasic
namespace Bounty.Regular82.Angle
noncomputable section
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wave (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def b (p θ : ℝ) : ℂ := (1 - ↑p) + ↑p * wave θ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def c (p θ : ℝ) : ℂ := ↑p * wave θ - (1 - ↑p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def B (p : ℝ) (t h : ℕ) : ℝ := ↑(t.choose h) * p ^ h * (1 - p) ^ (t - h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by simp [wave]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_re (x : ℝ) : (wave x).re = cos x := by simp [wave, Complex.exp_re]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_im (x : ℝ) : (wave x).im = sin x := by simp [wave, Complex.exp_im]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_pow (x : ℝ) (n : ℕ) : wave x ^ n = wave (n * x) := by
  simp [wave, Complex.exp_nat_mul, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_cont : Continuous wave := by unfold wave; fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem b_cont (p : ℝ) : Continuous (b p) := by
  exact continuous_const.add (continuous_const.mul wave_cont)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem c_cont (p : ℝ) : Continuous (c p) := by
  exact (continuous_const.mul wave_cont).sub continuous_const
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem b_add_c (p θ : ℝ) : b p θ + c p θ = 2 * ↑p * wave θ := by
  unfold b c
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem b_sub_c (p θ : ℝ) : b p θ - c p θ = 2 * (1 - ↑p) := by
  unfold b c
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_b_sq (p θ : ℝ) :
    ‖b p θ‖ ^ 2 = 1 - 2 * p * (1 - p) * (1 - cos θ) := by
  simp [b, Complex.sq_norm, Complex.normSq_apply, wave_re, wave_im]
  linear_combination p^2 * sin_sq_add_cos_sq θ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_c_sq (p θ : ℝ) :
    ‖c p θ‖ ^ 2 = 1 - 2 * p * (1 - p) * (1 + cos θ) := by
  simp [c, Complex.sq_norm, Complex.normSq_apply, wave_re, wave_im]
  linear_combination p^2 * sin_sq_add_cos_sq θ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_sq (p θ : ℝ) :
    ‖b p θ‖^2 + ‖c p θ‖^2 = 1 + (2*p - 1)^2 := by
  rw [norm_b_sq, norm_c_sq]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_c_le_b (p θ : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (hθ : |θ| ≤ π / 2) :
    ‖c p θ‖ ≤ ‖b p θ‖ := by
  have hc := cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(π/2)) (π/2) from abs_le.mp hθ)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_b_sq, norm_c_sq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by
    have := sub_nonneg.mpr hq
    positivity)) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_b_le_one (p θ : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ‖b p θ‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [norm_b_sq, one_pow]
  have := sub_nonneg.mpr hq
  have := sub_nonneg.mpr (cos_le_one θ)
  exact sub_le_self _ (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_c_le (p θ : ℝ) (hp : |2*p - 1| ≤ 1/2) (hθ : |θ| ≤ π / 2) :
    ‖c p θ‖ ≤ 4/5 := by
  have hc := cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(π/2)) (π/2) from abs_le.mp hθ)
  have hv : 3/16 ≤ p * (1 - p) := by nlinarith [sq_le_sq' (abs_le.mp hp).1 (abs_le.mp hp).2]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_c_sq]
  nlinarith [mul_nonneg (show 0 ≤ p*(1-p) by linarith) hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem theta_bound (p θ : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (hθ : |θ| ≤ π / 2) :
    θ^2 ≤ (2*π^2) * ‖c p θ‖^2 / (‖b p θ‖^2 + ‖c p θ‖^2) := by
  have hc := cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(π/2)) (π/2) from abs_le.mp hθ)
  have hh : 1 - cos θ ≤ 2 * ‖c p θ‖^2 := by
    rw [norm_c_sq]
    nlinarith [mul_nonneg (sq_nonneg (2*p-1)) (show 0 ≤ 1 + cos θ by linarith)]
  have hcos := cos_le_one_sub_mul_cos_sq (hθ.trans (half_le_self pi_pos.le))
  have h : θ^2 ≤ π^2 * ‖c p θ‖^2 := by
    field_simp at hcos
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg π)]
  rw [sum_sq]
  apply (le_div_iff₀ (by positivity)).mpr
  have hx : 1+(2*p-1)^2 ≤ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg θ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_c_small (p θ : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ‖c p θ‖ ≤ |2*p-1| + |θ| := by
  have hv : 2*p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (2*p-1)]
  have hh := mul_le_mul_of_nonneg_left (show 1 - cos θ ≤ θ^2 / 2 by
    linarith [one_sub_sq_div_two_le_cos (x := θ)]) (show 0 ≤ 2*p*(1-p) by
      have := sub_nonneg.mpr hq
      positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_c_sq]
  nlinarith [sq_abs θ, sq_abs (2*p-1), mul_nonneg (abs_nonneg (2*p-1)) (abs_nonneg θ),
    mul_le_mul_of_nonneg_right hv (sq_nonneg θ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_b_decay (p θ : ℝ) (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (hθ : |θ| ≤ π) :
    ‖b p θ‖ ≤ Real.exp (-(1/64) * θ^2) := by
  have hv : 1/4 ≤ 2*p*(1-p) := by nlinarith
  have hpi : 1/8 ≤ 2 / π^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [pi_lt_four, pi_pos]
  have hc : 1/8 * θ^2 ≤ 1 - cos θ := by
    linarith [cos_le_one_sub_mul_cos_sq hθ, mul_le_mul_of_nonneg_right hpi (sq_nonneg θ)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_b_sq, sq, ← Real.exp_add]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith [mul_le_mul hv hc (by positivity) (by linarith)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_b_lower_sq (p θ : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    1 - θ^2 / 4 ≤ ‖b p θ‖^2 := by
  rw [norm_b_sq]
  have hv : 2*p*(1-p) ≤ 1/2 := by nlinarith [sq_nonneg (2*p-1)]
  have hc : 1 - cos θ ≤ θ^2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := θ)]
  have hv' : 0 ≤ 2*p*(1-p) := by have := sub_nonneg.mpr hq; positivity
  nlinarith [mul_le_mul hv hc (sub_nonneg.mpr (cos_le_one θ)) (by norm_num)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_b_lower (p θ : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (hθ : |θ| ≤ π/2) :
    Real.exp (-(1/4) * θ^2) ≤ ‖b p θ‖ := by
  have h : 1/2 ≤ ‖b p θ‖^2 := by
    nlinarith [sum_sq p θ, pow_le_pow_left₀ (norm_nonneg _) (norm_c_le_b p θ hp hq hθ) 2,
      sq_nonneg (2*p-1)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq, ← Real.exp_add, show -(1 / 4 : ℝ) * θ ^ 2 + -(1 / 4) * θ ^ 2 = -(θ^2/2) by ring,
    Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [norm_b_lower_sq p θ hp hq, mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (θ^2/2)) (sq_nonneg ‖b p θ‖),
    mul_le_mul_of_nonneg_right h (sq_nonneg θ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_b_outer (p θ : ℝ) (hp : 1/4 ≤ p) (hq : p ≤ 3/4)
    (hθ : π/2 ≤ |θ|) (hθ' : |θ| ≤ π) : ‖b p θ‖ ≤ 4/5 := by
  have hc : cos θ ≤ 0 := by
    rw [← cos_abs]
    exact cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_pos])
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_b_sq]
  have hv : 3/16 ≤ p*(1-p) := by nlinarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p*(1-p) by linarith) hc]
end
end Bounty.Regular82.Angle
end SourceAngleBasic
section SourceMomentPrior
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {Ω F : Type} [Fintype Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def priorLaw (w : Ω → ℝ) (S : Ω → F) (s : F) (hw : ∀ x, 0 ≤ w x)
    (hm : 0 < Fourier.mass w S s) : Law Ω where
  wt := Fourier.prior w S s
  nonneg x := div_nonneg (by split; exact hw _; exact le_rfl) hm.le
  total := by
    unfold Fourier.prior
    rw [← sum_div, div_eq_iff hm.ne', one_mul]
    simp only [Fourier.mass, Fourier.slice, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_eq_prob (μ : Law Ω) (S : Ω → F) (s : F) :
    Fourier.mass μ.wt S s = μ.prob (fun x => S x = s) := by
  simp [Fourier.mass, Fourier.slice, Law.prob, Law.mean, mul_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem priorLaw_eq_given (μ : Law Ω) (S : Ω → F) (s : F)
    (h : 0 < μ.prob (fun x => S x = s)) :
    priorLaw μ.wt S s μ.nonneg (by rwa [mass_eq_prob]) =
      μ.given (fun x => S x = s) h := by
  have he : Fourier.prior μ.wt S s = (μ.given (fun x => S x = s) h).wt := by
    funext x
    simp [Fourier.prior, mass_eq_prob, Law.given]
  exact law_eq_of_wt_eq _ _ he
where
  law_eq_of_wt_eq (ν φ : Law Ω) (h : ν.wt = φ.wt) : ν = φ := by
    cases ν
    cases φ
    congr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_half (n k : ℕ) : Angle.B (1/2) n k = fairMass n k := by
  by_cases h : k ≤ n
  · rw [Angle.B, show (1:ℝ)-1/2 = 1/2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le h,
      one_div, inv_pow, fairMass, div_eq_mul_inv]
  · simp [Angle.B, fairMass, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_of_card_one {H : Type} [Fintype H] (bits : Finset H)
    (hH : Fintype.card H = 1) {t h : ℕ} (hh : 0 < h) :
    Angle.B (1/2) (t - Fintype.card H) (h - bits.card) / Angle.B (1/2) t h =
      ratio t h (bits.card : ℝ) := by
  have hu := card_le_univ bits
  rw [B_half, B_half, hH]
  rcases show bits.card = 0 ∨ bits.card = 1 by omega with h0 | h1
  · simp [ratio,h0]
  · simp [ratio,h1,hh.ne']
end
end Moment
end Bounty.Regular82
end SourceMomentPrior
section SourceExperiment
namespace Bounty.Regular82.Assembly
open Bank Finset Filter Selection
open scoped Classical
noncomputable section
variable {V S X Y Ω J : Type} [Fintype V] [Fintype S] [Fintype X] [Fintype Y]
  [Fintype Ω] [Fintype J] {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def yAdj (G : SimpleGraph V) (y : Ω → Y → V) (ω : Ω) (i j : Y) : ℝ :=
  (edge G (y ω i) (y ω j) : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def demand (G : SimpleGraph V) (x : X → V) (d : ℕ) (j : X) : ℝ :=
  ↑(d - degIn G (Set.range x) (x j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Sample (G : SimpleGraph V) (D : Design q S)
    (x : X → V) (y : Ω → Y → V) (a : Vertex S → V) (o : X → Bool) (w : Y → Word q)
    (μ ν : Law Ω) (B : Ω → Y → X → ℝ) (E : J → Ω → Prop) (F : X → Y → Ω → Prop)
    (d m : ℕ) (U : ℤ) (R p ε α β H δ : ℝ) : Prop where
  xi : Function.Injective x
  te : 0 < Fintype.card Y
  de : d = Moment.evenDegree (Fintype.card X) (Fintype.card Y)
  xeven : ∀ j, Even (degIn G (Set.range x) (x j))
  xclose : ∀ j, |(degIn G (Set.range x) (x j) : ℝ) - Fintype.card X / (2 : ℝ)| ≤ δ
  window : 1 + δ ≤ Fintype.card Y / (2 : ℝ)
  rowbound : (Fintype.card X : ℝ) * (1 + δ) ≤ (Fintype.card Y : ℝ)^2
  equi : |2 * Bank.count o true - Fintype.card X| ≤ 2 * ((m * q : ℕ) : ℤ)
  round : Rounded w m R
  bal : Balanced w U
  small : 32 * (U+1) ≤ ((m * q : ℕ) : ℤ)
  radius : 4 * (Fintype.card Y : ℝ) ≤ R^2
  pos : 0 < R
  density : p ∈ Set.Icc 0 1
  err : 0 ≤ ε
  bits : ∀ ω i j, B ω i j ∈ Set.Icc 0 1
  correct : ∀ ω, 0 < ν.wt ω → ∀ j, ∑ i, B ω i j = demand G x d j
  install : ∀ ω, 0 < ν.wt ω → (∀ u, ¬ E u ω) → Installed G D x (y ω) a o w
  actual : ∀ ω j i, ¬ F j i ω → B ω i j = (edge G (y ω i) (x j) : ℝ)
  rare : ∑ u, μ.prob (E u) ≤ α
  edits : ∀ j, ∑ i, μ.prob (F j i) ≤ β
  init : μ.mean (fun ω => Moment.intErr (yAdj G y ω) p) ≤ H
  compare : Moment.Comparison μ ν (yAdj G y) B E F (demand G x d) ε
  cost : Moment.cost (Fintype.card Y) (Fintype.card X) (Fintype.card J) α β H ε (R/2) < 1
omit [Fintype V] [Fintype Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deficit_real (G : SimpleGraph V) (x : X → V) (y : Ω → Y → V)
    (B : Ω → Y → X → ℝ) (d : ℕ) (ω : Ω)
    (he : ∀ i j, B ω i j = (edge G (y ω i) (x j) : ℝ)) :
    Moment.deficit d (yAdj G y ω) (B ω) = fun i => (deficit G x (y ω) d i : ℝ) := by
  funext i
  have h : ∑ j ∈ univ.erase i, yAdj G y ω i j = ∑ j, yAdj G y ω i j := by
    have hu := sum_erase_add univ (yAdj G y ω i) (mem_univ i)
    have hz : yAdj G y ω i i = 0 := by simp [yAdj, edge]
    rwa [hz, add_zero] at hu
  unfold Moment.deficit Moment.internal deficit
  rw [h, total_join]
  simp only [he, total, yAdj]
  push_cast <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem to_ready {G : SimpleGraph V} {D : Design q S}
    {x : X → V} {y : Ω → Y → V} {a : Vertex S → V} {o : X → Bool} {w : Y → Word q}
    {μ ν : Law Ω} {B : Ω → Y → X → ℝ} {E : J → Ω → Prop} {F : X → Y → Ω → Prop}
    {d m : ℕ} {U : ℤ} {R p ε α β H δ : ℝ}
    (s : Sample G D x y a o w μ ν B E F d m U R p ε α β H δ) :
    ∃ ω, Ready G D x (y ω) a o w d m U R := by
  have spec (j : X) := Moment.demand_spec (Fintype.card X) (Fintype.card Y) _
    (s.xeven j) (s.xclose j) s.window
  have dw (j : X) : |demand G x d j - Fintype.card Y / (2:ℝ)| ≤ 1 + δ := by
    unfold demand
    rw [s.de]
    exact (spec j).2.2.2
  have dh (j : X) : demand G x d j / Fintype.card Y ∈ Set.Icc (0:ℝ) 1 := by
    have hy : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast s.te
    unfold demand
    rw [s.de]
    refine ⟨by positivity, (div_le_iff₀ hy).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (spec j).2.2.1
  have da : Even d ∧ |(d : ℝ) - ((Fintype.card X : ℝ) + Fintype.card Y)/2| ≤ 1 := by
    rw [s.de]
    exact Moment.evenDegree_spec _ _
  have y01 (ω : Ω) (i j : Y) : yAdj G y ω i j ∈ Set.Icc (0:ℝ) 1 := by
    unfold yAdj edge
    split <;> simp
  obtain ⟨ω,hω,clean,ed,hc,hm,hv⟩ := Moment.choose μ ν (yAdj G y) B E F (demand G x d)
    s.te s.density s.err (half_pos s.pos) y01 s.bits dh da.2 dw s.rowbound s.correct
    s.rare s.edits s.init s.compare s.cost
  have actual (i : Y) (j : X) := s.actual ω j i (ed j i)
  rw [deficit_real G x y B d ω actual] at hm hv
  refine ⟨ω, s.install ω hω clean, da.1, ?_, s.equi, ?_, s.round, s.bal, s.small,
    ⟨hm, hv⟩, s.radius⟩
  · intro j
    have eq : (total G (y ω) (x j) : ℝ) = demand G x d j := by
      rw [← hc j]
      unfold total
      push_cast
      apply sum_congr rfl
      intro i _
      rw [actual, edge_symm G (x j)]
    have hh : total G (y ω) (x j) = ((d - degIn G (Set.range x) (x j) : ℕ) : ℤ) := by
      unfold demand at eq
      exact_mod_cast eq
    rw [total_join, hh, show total G x (x j) = degIn G (Set.range x) (x j) from
      (degree_range G _ _ s.xi).symm, ← Nat.cast_add, s.de]
    exact congrArg (Nat.cast : ℕ → ℤ) (spec j).2.1
  · rw [s.de]
    unfold Moment.evenDegree
    rw [abs_le]
    constructor <;> omega
end
end Bounty.Regular82.Assembly
end SourceExperiment
section SourceMomentFinish
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def demand (t : ℕ) (a : J → ℕ) (j : J) : ℕ := evenDegree (Fintype.card J) t - a j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def countEvent (B : Ω → I → J → ℝ) (h : J → ℕ) (x : Ω) : Prop :=
  ∀ j, ∑ i, B x i j = (h j : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def scale (t : ℕ) (h : J → ℕ) : ℝ := ∏ j, 2 * Angle.B (1/2) t (h j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_pos (t : ℕ) (h : J → ℕ) (hh : ∀ j, h j ≤ t) : 0 < scale t h := by
  apply prod_pos
  intro j _
  rw [B_half]
  exact mul_pos (by norm_num) (fairMass_pos (hh j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem demand_window (t : ℕ) (a : J → ℕ) {δ : ℝ}
    (hev : ∀ j, Even (a j)) (ha : ∀ j, |(a j : ℝ) - (Fintype.card J : ℝ)/2| ≤ δ)
    (hd : 1 + δ < (t:ℝ)/2) (j : J) :
    Even (demand t a j) ∧ 0 < demand t a j ∧ demand t a j ≤ t ∧
      a j + demand t a j = evenDegree (Fintype.card J) t ∧
      |(demand t a j:ℝ) - (t:ℝ)/2| ≤ 1 + δ := by
  obtain ⟨he,hj,ht,hb⟩ := demand_spec (Fintype.card J) t (a j) (hev j) (ha j) hd.le
  refine ⟨he, ?_, ht, hj, hb⟩
  have hpos : (0 : ℝ) < (demand t a j:ℝ) := by
    unfold demand
    linarith only [hd,(abs_le.mp hb).1]
  exact_mod_cast hpos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish {V U : Type} [Fintype V]
    (G : SimpleGraph V) (x : J → V) (y : Ω → I → V)
    (μ : Law Ω) (B : Ω → I → J → ℝ) (E : U → Ω → Prop) (F : J → I → Ω → Prop)
    {d : ℕ} {ε η σ δ : ℝ} (hI : 0 < Fintype.card I)
    (hd : d = evenDegree (Fintype.card J) (Fintype.card I))
    (hε : 0 ≤ ε) (hη : η < 1) (hσ : 0 ≤ σ)
    (hB : ∀ ω i j, B ω i j = 0 ∨ B ω i j = 1)
    (hev : ∀ j, Even (degIn G (Set.range x) (x j)))
    (ha : ∀ j, |(degIn G (Set.range x) (x j) : ℝ) - (Fintype.card J : ℝ)/2| ≤ δ)
    (hw : 1 + δ ≤ (Fintype.card I : ℝ)/2)
    (hs : Signs μ B σ)
    (hm : let h := fun j => d - degIn G (Set.range x) (x j)
          |Fourier.eventMass μ.wt (countEvent B h) / scale (Fintype.card I) h - 1| ≤ η)
    (hn : let h := fun j => d - degIn G (Set.range x) (x j)
          Inversion μ (countEvent B h) (scale (Fintype.card I) h) ε
            (Assembly.yAdj G y) B E F h) :
    ∃ ν : Law Ω, (∀ ω, 0 < ν.wt ω → 0 < μ.wt ω) ∧ 0 ≤ η + ε + 3 * σ ∧
      (∀ ω i j, B ω i j ∈ Set.Icc 0 1) ∧
      (∀ ω, 0 < ν.wt ω → ∀ j, ∑ i, B ω i j = Assembly.demand G x d j) ∧
      Comparison μ ν (Assembly.yAdj G y) B E F (Assembly.demand G x d) (η + ε + 3 * σ) := by
  let h := fun j => d - degIn G (Set.range x) (x j)
  have hh (j) : h j ≤ Fintype.card I := by
    unfold h
    rw [hd]
    exact (demand_spec _ _ _ (hev j) (ha j) hw).2.2.1
  have hb := scale_pos _ h hh
  let C := countEvent B h
  have hpos := Fourier.positive_mass μ.wt C hb hη hm
  have hη' : 0 ≤ η := (abs_nonneg _).trans hm
  refine ⟨post μ C hpos, fun ω hω => (post_support μ C hpos ω hω).1, by positivity,
    fun ω i j => bit_mem (hB ω i j), fun ω hω => (post_support μ C hpos ω hω).2, ?_⟩
  have hA (ω i l) : Assembly.yAdj G y ω i l ∈ Set.Icc 0 1 := by
    unfold Assembly.yAdj Assembly.edge
    split <;> simp
  exact compare_after_count μ C (Assembly.yAdj G y) B E F h hI hb hη hσ hA hB hh hm hs hn
end
end Moment
end Bounty.Regular82
end SourceMomentFinish
section SourceMomentRisk
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {I X P M : Type} [Fintype I] [Fintype X] [Fintype P] [Fintype M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fault (bank : X → Prop) (u : (I × I) ⊕ I) (y : I → X) : Prop :=
  Sum.elim (fun a : I × I => a.1 ≠ a.2 ∧ y a.1 = y a.2) (fun i => bank (y i)) u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bare (bank : X → Prop) (y : I → X) : ℝ :=
  ∑ u, if fault bank u y then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sideRisk (ν : Law P) (edit : X → P → Prop) (y : I → X) : ℝ :=
  ∑ i, ν.prob (edit (y i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def risk (ξ : Law P) (ψ : Law M) (bank : X → Prop)
    (plus : X → P → Prop) (minus : X → M → Prop) (y : I → X) : ℝ :=
  bare bank y + sideRisk ξ plus y + sideRisk ψ minus y
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bare_nonneg (bank : X → Prop) (y : I → X) : 0 ≤ bare bank y :=
  sum_nonneg fun _ _ => by split <;> norm_num
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sideRisk_nonneg (ν : Law P) (edit : X → P → Prop) (y : I → X) :
    0 ≤ sideRisk ν edit y := sum_nonneg fun _ _ => ν.prob_nonneg _
section Edits
variable (ξ : Law P) (ψ : Law M) (bank : X → Prop)
    (plus : X → P → Prop) (minus : X → M → Prop) (y : I → X)
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bare_le : bare bank y ≤ risk ξ ψ bank plus minus y :=
  (le_add_of_nonneg_right (sideRisk_nonneg ξ plus y)).trans
    (le_add_of_nonneg_right (sideRisk_nonneg ψ minus y))
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plus_le : sideRisk ξ plus y ≤ risk ξ ψ bank plus minus y :=
  (le_add_of_nonneg_left (bare_nonneg bank y)).trans
    (le_add_of_nonneg_right (sideRisk_nonneg ψ minus y))
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem minus_le : sideRisk ψ minus y ≤ risk ξ ψ bank plus minus y :=
  le_add_of_nonneg_left (add_nonneg (bare_nonneg bank y) (sideRisk_nonneg ξ plus y))
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem risk_nonneg : 0 ≤ risk ξ ψ bank plus minus y :=
  (bare_nonneg bank y).trans (bare_le ξ ψ bank plus minus y)
end Edits
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bare_mean (ν : Law (I → X)) (bank : X → Prop) :
    ν.mean (bare bank) = ∑ u, ν.prob (fault bank u) := by
  unfold bare Law.prob
  rw [Law.mean_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem collision_le (μ : Law X) {a : ℝ} (ha : 0 ≤ a) (hatom : ∀ x, μ.wt x ≤ a)
    (bank : X → Prop) (i j : I) :
    (Law.product (A := fun _ : I => X) (fun _ => μ)).prob
      (fault bank (.inl (i,j))) ≤ a := by
  by_cases he : i = j
  · simp [Law.prob, fault, he, Law.mean_const, ha]
  rw [Law.prob, Law.resample_one _ i]
  apply Law.mean_le
  intro y
  simpa [fault, he, Ne.symm he, Law.mean, mul_ite] using hatom (y j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bare_iid_le (I : Type) [Fintype I] (μ : Law X) (bank : X → Prop)
    {a : ℝ} (ha : 0 ≤ a) (hatom : ∀ x, μ.wt x ≤ a) :
    (Law.product (A := fun _ : I => X) (fun _ => μ)).mean (bare bank) ≤
      (Fintype.card I : ℝ)^2 * a + Fintype.card I * μ.prob bank := by
  rw [bare_mean, Fintype.sum_sum_type]
  apply add_le_add
  · refine (sum_le_sum (s := univ) (fun u _ => collision_le μ ha hatom bank u.1 u.2)).trans ?_
    simp [sq]
  · rw [← card_univ (α := I), ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i _
    exact (Law.marginal (A := fun _ : I => X) (fun _ => μ) i
      (fun x => if bank x then 1 else 0)).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sideRisk_iid_mean (I : Type) [Fintype I] (μ : Law X) (ν : Law P)
    (edit : X → P → Prop) :
    (Law.product (A := fun _ : I => X) (fun _ => μ)).mean (sideRisk ν edit) =
      Fintype.card I * μ.mean (fun x => ν.prob (edit x)) := by
  unfold sideRisk
  rw [Law.mean_sum, ← card_univ (α := I), ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i _ => Law.marginal (A := fun _ : I => X) (fun _ => μ) i
    (fun x => ν.prob (edit x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem risk_iid_le (I : Type) [Fintype I] (μ : Law X) (ξ : Law P) (ψ : Law M)
    (bank : X → Prop) (plus : X → P → Prop) (minus : X → M → Prop)
    {a ε : ℝ} (ha : 0 ≤ a) (hatom : ∀ x, μ.wt x ≤ a)
    (hb : μ.prob bank ≤ ε)
    (hp : μ.mean (fun x => ξ.prob (plus x)) ≤ ε)
    (hm : μ.mean (fun x => ψ.prob (minus x)) ≤ ε) :
    (Law.product (A := fun _ : I => X) (fun _ => μ)).mean (risk ξ ψ bank plus minus) ≤
      (Fintype.card I : ℝ)^2 * a + 3 * Fintype.card I * ε := by
  unfold risk
  rw [Law.mean_add, Law.mean_add, sideRisk_iid_mean, sideRisk_iid_mean]
  have hc : 0 ≤ (Fintype.card I : ℝ) := by positivity
  linarith only [bare_iid_le I μ bank ha hatom,
    mul_le_mul_of_nonneg_left hb hc, mul_le_mul_of_nonneg_left hp hc,
    mul_le_mul_of_nonneg_left hm hc]
omit [Fintype X] [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem no_fault (bank : X → Prop) (y : I → X) (h : ∀ u, ¬fault bank u y) :
    Function.Injective y ∧ ∀ i, ¬bank (y i) := by
  refine ⟨?_, fun i => h (.inr i)⟩
  intro i j hij
  exact by_contra fun hne => h (.inl (i,j)) ⟨hne,hij⟩
end
end Moment
end Bounty.Regular82
end SourceMomentRisk
section SourceRichChoice
namespace Bounty.Regular82.Rich
open scoped Classical
open Finset
variable {V W : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Accept (P : V → W → Prop) (T : Finset V) (y : W) : Prop := ∀ x ∈ T, P x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidence (A : Finset V) (B : Finset W) (P : V → W → Prop) :
    ∑ y ∈ B, ((A.filter (fun x => P x y)).card : ℝ) =
    ∑ x ∈ A, ((B.filter (P x)).card : ℝ) := by
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem average_step {A : Finset V} {B : Finset W} {D : Finset (Finset V)}
    {P : V → W → Prop} {r q u c d : ℝ}
    (hb : 0 < B.card) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : ∀ x ∈ A, r * B.card ≤ ((B.filter (P x)).card : ℝ))
    (hD : ∀ T ∈ D, ((B.filter (Accept P T)).card : ℝ) ≤ q * B.card)
    (h : u + d * (q * D.card) < c * (r * A.card)) :
    ∃ y ∈ B, u + d * ((D.filter fun T => Accept P T y).card : ℝ) <
      c * ((A.filter fun x => P x y).card : ℝ) := by
  have h1 : ∑ y ∈ B, ((D.filter fun T => Accept P T y).card : ℝ) ≤ B.card * (q * D.card) := by
    rw [incidence D B (Accept P)]
    apply le_trans (sum_le_sum hD)
    rw [sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have h2 : (B.card : ℝ) * (r * A.card) ≤
      ∑ y ∈ B, ((A.filter fun x => P x y).card : ℝ) := by
    rw [incidence A B P]
    apply le_trans _ (sum_le_sum ha)
    rw [sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  by_contra! hh
  have hs := sum_le_sum hh
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hs' := mul_lt_mul_of_pos_left h (show (0 : ℝ) < B.card by exact_mod_cast hb)
  have h1' := mul_le_mul_of_nonneg_left h1 hd
  have h2' := mul_le_mul_of_nonneg_left h2 hc
  linarith only [hs', hs, h1', h2']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avoid_defects {A : Finset V} {B : Finset W} {D : Finset (Finset V)}
    {P : V → W → Prop} {r q u n : ℝ} {t : ℕ}
    (hb : 0 < B.card) (hr : 0 ≤ r) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (han : (A.card : ℝ) ≤ n)
    (ha : ∀ x ∈ A, r * B.card ≤ ((B.filter (P x)).card : ℝ))
    (hD : ∀ T ∈ D, ((B.filter (Accept P T)).card : ℝ) ≤ q * B.card)
    (h : u + (q ^ t * n) * D.card < r ^ t * A.card) :
    ∃ X ⊆ A, u < (X.card : ℝ) ∧ ∀ T ∈ D, ¬ T ⊆ X := by
  have hn := le_trans (Nat.cast_nonneg _) han
  induction t generalizing A D with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, one_mul] at h
    refine ⟨A, Subset.rfl, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h
    · intro T hT _
      have hp : (1 : ℝ) ≤ D.card := by exact_mod_cast card_pos.mpr ⟨T, hT⟩
      linarith only [h, hu, han, mul_le_mul_of_nonneg_left hp hn]
  | succ t ih =>
    obtain ⟨y, _, hy⟩ := average_step (D := D) (u := u) (c := r ^ t) (d := q ^ t * n)
      hb (by positivity) (by positivity) ha hD (by
        rw [pow_succ, pow_succ] at h
        convert h using 1 <;> ring)
    let X := A.filter fun x => P x y
    let F := D.filter fun T => Accept P T y
    have hX : X ⊆ A := filter_subset _ _
    obtain ⟨Y, hY, hs, he⟩ := ih (A := X) (D := F)
      ((Nat.cast_le.mpr (card_le_card hX)).trans han)
      (fun x hx => ha x (hX hx)) (fun T ht => hD T (mem_filter.mp ht).1) hy
    refine ⟨Y, hY.trans hX, hs, fun T ht htY => he T ?_ htY⟩
    exact mem_filter.mpr ⟨ht, fun x hx => (mem_filter.mp (hY (htY hx))).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dependent_choice {A : Finset V} {B : Finset W}
    {P : V → W → Prop} {r q u : ℝ} {n t k : ℕ}
    (hb : 0 < B.card) (hr : 0 ≤ r) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (han : A.card ≤ n)
    (ha : ∀ x ∈ A, r * B.card ≤ ((B.filter (P x)).card : ℝ))
    (h : u + (q ^ t * n) * (n : ℝ) ^ k < r ^ t * A.card) :
    ∃ X ⊆ A, u < (X.card : ℝ) ∧ ∀ T ⊆ X, T.card = k →
      q * B.card ≤ ((B.filter (Accept P T)).card : ℝ) := by
  let D := (A.powersetCard k).filter
    fun T => ((B.filter (Accept P T)).card : ℝ) < q * B.card
  have hD : ∀ T ∈ D, ((B.filter (Accept P T)).card : ℝ) ≤ q * B.card :=
    fun T hT => (mem_filter.mp hT).2.le
  have hN : (D.card : ℝ) ≤ (n : ℝ) ^ k := by
    have hc : D.card ≤ (A.powersetCard k).card := card_filter_le _ _
    rw [card_powersetCard] at hc
    exact_mod_cast hc.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left han k))
  obtain ⟨X, hx, hs, he⟩ := avoid_defects (n := (n : ℝ)) (t := t)
    hb hr hq hu (by exact_mod_cast han) ha hD
    (lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left hN (by positivity)) _) h)
  refine ⟨X, hx, hs, fun T hT hk => le_of_not_gt fun ht => he T ?_ hT⟩
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hT.trans hx, hk⟩, ht⟩
end Bounty.Regular82.Rich
end SourceRichChoice
section SourceRichRamsey
namespace Bounty.Regular82.Rich
open scoped Classical
open Finset Real
variable {V : Type*} (G : SimpleGraph V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Link (b : Bool) (x y : V) : Prop :=
  x ≠ y ∧ (G.Adj x y ↔ b = true)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Solid (b : Bool) (T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Link G b x y
variable {G} {b : Bool} {A B : Finset V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Link.symm {x y : V} (h : Link G b x y) : Link G b y x :=
  ⟨h.1.symm, (G.adj_comm y x).trans h.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Solid.regular [Fintype V] (h : Solid G b A) : Regular G (A : Set V) := by
  cases b
  · refine ⟨0, fun v hv => ?_⟩
    have he : {y | y ∈ (A : Set V) ∧ G.Adj v y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
      exact fun ⟨hy, hadj⟩ => Bool.false_ne_true ((h v hv y hy hadj.ne).2.mp hadj)
    rw [degIn, he, Set.ncard_empty]
  · refine ⟨A.card - 1, fun v hv => ?_⟩
    have he : {y | y ∈ (A : Set V) ∧ G.Adj v y} = (A.erase v : Set V) := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_coe, mem_erase]
      exact ⟨fun ⟨hy, hadj⟩ => ⟨hadj.ne.symm, hy⟩,
        fun ⟨hn, hy⟩ => ⟨hy, (h v hv y hy hn.symm).2.mpr rfl⟩⟩
    rw [degIn, he, Set.ncard_coe_finset, card_erase_of_mem hv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Solid.join (hA : Solid G b A) (hB : Solid G b B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, Link G b x y) :
    Solid G b (A ∪ B) ∧ (A ∪ B).card = A.card + B.card := by
  refine ⟨?_, card_union_of_disjoint (disjoint_left.mpr fun {x} hx hy =>
    (hAB x hx x hy).1 rfl)⟩
  intro x hx y hy hne
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hA x hx y hy hne
  · exact hAB x hx y hy
  · exact (hAB y hy x hx).symm
  · exact hB x hx y hy hne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Solid.one (G : SimpleGraph V) (b : Bool) (x : V) : Solid G b {x} := by
  simp [Solid]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Avoids (G : SimpleGraph V) (b : Bool) (k : ℕ) (A : Finset V) : Prop :=
  ∀ T ⊆ A, Solid G b T → T.card ≠ k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Avoids.zero (h : Avoids G b 1 A) : A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact h {x} (singleton_subset_iff.mpr hx) (Solid.one G b x) (card_singleton x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Avoids.mono {k : ℕ} (h : Avoids G b k A) (hs : B ⊆ A) : Avoids G b k B :=
  fun T hT => h T (hT.trans hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Avoids.link {k : ℕ} (h : Avoids G b (k + 1) A) {x : V} (hx : x ∈ A)
    (hs : B ⊆ A) (hl : ∀ y ∈ B, Link G b x y) : Avoids G b k B := by
  intro T hT ht hk
  obtain ⟨hu, he⟩ := (Solid.one G b x).join ht (by
    intro z hz y hy
    rw [mem_singleton.mp hz]
    exact hl y (hT hy))
  exact h _ (union_subset (singleton_subset_iff.mpr hx) (hT.trans hs)) hu
    (by rw [he, hk, card_singleton, Nat.add_comm])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem budget {a d : ℝ}
    (h : exp (-a) + exp (-d) ≤ 1) (k l : ℕ) :
    exp (a * k + d * (l + 1 : ℕ)) + exp (a * (k + 1 : ℕ) + d * l) ≤
      exp (a * (k + 1 : ℕ) + d * (l + 1 : ℕ)) := by
  let c := a * (k + 1 : ℕ) + d * (l + 1 : ℕ)
  calc
    _ = (exp (-a) + exp (-d)) * exp c := by
      rw [add_mul, ← exp_add, ← exp_add]
      dsimp [c]
      push_cast
      ring_nf
    _ ≤ 1 * exp c := mul_le_mul_of_nonneg_right h (exp_pos c).le
    _ = _ := one_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ramsey {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : exp (-a) + exp (-d) ≤ 1) {k l : ℕ}
    (hx : Avoids G b (k + 1) A) (hy : Avoids G (!b) (l + 1) A) :
    (A.card : ℝ) + 1 ≤ exp (a * k + d * l) := by
  induction k generalizing A l with
  | zero =>
    rw [hx.zero, card_empty]
    simpa only [Nat.cast_zero, zero_add] using Real.one_le_exp (by positivity :
      0 ≤ a * (↑(0 : ℕ) : ℝ) + d * l)
  | succ k ih =>
    induction l generalizing A with
    | zero =>
      rw [hy.zero, card_empty]
      simpa only [Nat.cast_zero, zero_add] using Real.one_le_exp (by positivity :
        0 ≤ a * (k + 1 : ℕ) + d * (↑(0 : ℕ) : ℝ))
    | succ l jh =>
      rcases A.eq_empty_or_nonempty with hA | ⟨x, hxA⟩
      · rw [hA, card_empty, Nat.cast_zero, zero_add]
        exact Real.one_le_exp (by positivity)
      let M := A.erase x
      let X := M.filter (Link G b x)
      let Y := M.filter fun y => ¬ Link G b x y
      have xsub : X ⊆ A := (filter_subset _ _).trans (erase_subset _ _)
      have ysub : Y ⊆ A := (filter_subset _ _).trans (erase_subset _ _)
      have hX := ih (hx.link hxA xsub (fun y hy => (mem_filter.mp hy).2)) (hy.mono xsub)
      have hY := jh (hx.mono ysub) (hy.link hxA ysub (by
        intro y hy
        obtain ⟨hy, hno⟩ := mem_filter.mp hy
        have hn := (mem_erase.mp hy).1.symm
        cases b <;> simp [Link] at hno ⊢ <;> exact ⟨hn, hno hn⟩))
      have hc : X.card + Y.card + 1 = A.card := by
        rw [show X.card + Y.card = M.card from card_filter_add_card_filter_not _]
        exact card_erase_add_one hxA
      have hcr : (X.card : ℝ) + Y.card + 1 = A.card := by exact_mod_cast hc
      apply le_trans _ (budget h k l)
      linarith only [hX, hY, hcr]
end Bounty.Regular82.Rich
end SourceRichRamsey
section SourceRichRows
namespace Bounty.Regular82.Rich
open scoped Classical
open Finset
variable {V : Type*} {G : SimpleGraph V} {ρ σ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem link_counts (G : SimpleGraph V) (B : Finset V) (x : V) :
    (B.filter (Link G true x)).card = degIn G B x ∧
    B.card ≤ (B.filter (Link G false x)).card + degIn G B x + 1 := by
  have he : degIn G B x = (B.filter (G.Adj x)).card := by
    rw [degIn, ← Set.ncard_coe_finset]
    congr 1
    ext y
    simp
  rw [he]
  constructor
  · congr 1
    ext y
    simp only [mem_filter, Link, iff_true]
    exact and_congr_right fun _ => ⟨And.right, fun h => ⟨h.ne, h⟩⟩
  · have hsub : (B.filter fun y => ¬ G.Adj x y) ⊆ B.filter (Link G false x) ∪ {x} := by
      intro y hy
      obtain ⟨hyB, hna⟩ := mem_filter.mp hy
      by_cases h : x = y
      · exact mem_union_right _ (mem_singleton.mpr h.symm)
      · exact mem_union_left _ (mem_filter.mpr ⟨hyB, h, by simpa using hna⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at hc
    have he' := card_filter_add_card_filter_not (s := B) (G.Adj x)
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rows [Fintype V] {R : Finset V} (hr : 0 ≤ ρ)
    (hl : 1 ≤ ρ * ((R.card : ℝ) ^ (1 - σ)))
    (h : ¬ IsRich G R ρ σ) :
    ∃ (b : Bool) (A B : Finset V), A ⊆ R ∧ B ⊆ R ∧
      (R.card : ℝ) ^ (1 - σ) ≤ B.card ∧
      (R.card : ℝ) ^ (1 / 8 : ℝ) ≤ 2 * A.card ∧
      ∀ x ∈ A, (1 - 2 * ρ) * B.card ≤ ((B.filter (Link G b x)).card : ℝ) := by
  unfold IsRich at h
  rw [Set.ncard_coe_finset] at h
  push Not at h
  obtain ⟨S, hs, hs', hfail⟩ := h
  let B := S.toFinset
  have he : (B : Set V) = S := Set.coe_toFinset S
  rw [← he] at hs hs' hfail
  rw [Set.ncard_coe_finset] at hs' hfail
  have hb : B ⊆ R := fun _ hx => hs hx
  let X := R.filter fun x => (degIn G B x : ℝ) < ρ * B.card
  let Y := R.filter fun x => (B.card : ℝ) - degIn G B x < ρ * B.card
  have hxy : {x | x ∈ (R : Set V) ∧ ((degIn G B x : ℝ) < ρ * B.card ∨
      (B.card : ℝ) - degIn G B x < ρ * B.card)} = ((X ∪ Y : Finset V) : Set V) := by
    ext x
    simp [X, Y, and_or_left]
  rw [hxy, Set.ncard_coe_finset] at hfail
  have hsum : (R.card : ℝ) ^ (1 / 8 : ℝ) ≤ (X.card : ℝ) + Y.card :=
    hfail.le.trans (by exact_mod_cast card_union_le X Y)
  have h1 := hl.trans (mul_le_mul_of_nonneg_left hs' hr)
  by_cases h : (R.card : ℝ) ^ (1 / 8 : ℝ) ≤ 2 * X.card
  · refine ⟨false, X, B, filter_subset _ _, hb, hs', h, ?_⟩
    intro x hx
    have hc : (B.card : ℝ) ≤ ((B.filter (Link G false x)).card : ℝ) +
        degIn G B x + 1 := by exact_mod_cast (link_counts G B x).2
    linarith only [hc, h1, (mem_filter.mp hx).2]
  · refine ⟨true, Y, B, filter_subset _ _, hb, hs', by linarith only [hsum, h], ?_⟩
    intro x hx
    rw [(link_counts G B x).1]
    linarith only [h1, (mem_filter.mp hx).2]
end Bounty.Regular82.Rich
end SourceRichRows
section SourceRichScale
namespace Bounty.Regular82.Rich
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Scale (C ρ σ : ℝ) (N : ℕ) where
  K : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  a : ℝ
  d : ℝ
  u : ℝ
  q : ℝ
  r : ℝ
  ha : 0 ≤ a
  hd : 0 ≤ d
  hu : 0 ≤ u
  hq : 0 ≤ q
  hq' : q ≤ 1
  hr : 0 ≤ r
  hr' : r ≤ 1 - 2 * ρ
  hρ : 0 < ρ
  hweight : exp (-a) + exp (-d) ≤ 1
  hramsey : exp (a * k + d * l) ≤ u
  hlarge : C * log N < (l : ℝ) + 1
  hgain : C * log N < (K : ℝ) * ((k : ℝ) + 1)
  hstart : Real.sqrt N ≤ (N : ℝ) * (q * q) ^ (2 * K)
  hrows : ∀ m : ℝ, Real.sqrt N ≤ m → m ≤ N →
    1 ≤ ρ * m ^ (1 - σ) ∧ q * m ≤ m ^ (1 - σ)
  hchoice : ∀ m z : ℝ, Real.sqrt N ≤ m → m ^ (1 / 8 : ℝ) ≤ 2 * z →
    u + (q ^ t * N) * (N : ℝ) ^ (k + 1) < r ^ t * z
end Bounty.Regular82.Rich
end SourceRichScale
section SourceRichExtract
namespace Bounty.Regular82.Rich
open scoped Classical
open Finset Real
variable {C ρ σ : ℝ} {N : ℕ} {G : SimpleGraph (Fin N)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem solid_bound (h : Bad C G) {b : Bool} {A : Finset (Fin N)}
    (hs : Solid G b A) : (A.card : ℝ) ≤ C * log N := by
  simpa only [Set.ncard_coe_finset] using h _ hs.regular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Scale.solid (s : Scale C ρ σ N) (h : Bad C G) (b : Bool)
    {X : Finset (Fin N)} (hx : s.u < (X.card : ℝ)) :
    ∃ T ⊆ X, Solid G b T ∧ T.card = s.k + 1 := by
  by_contra! hno
  have hy : Avoids G (!b) (s.l + 1) X := by
    intro T _ hs he
    have hb := solid_bound h hs
    rw [he, Nat.cast_add, Nat.cast_one] at hb
    exact s.hlarge.not_ge hb
  have h' := (ramsey s.ha s.hd s.hweight (show Avoids G b (s.k + 1) X from hno)
    hy).trans s.hramsey
  linarith only [hx, h']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Scale.step (s : Scale C ρ σ N) (h : Bad C G)
    {R : Finset (Fin N)} (hR : Real.sqrt N ≤ R.card)
    (hfail : ¬ IsRich G R ρ σ) :
    ∃ (b : Bool) (T U : Finset (Fin N)), Solid G b T ∧ T.card = s.k + 1 ∧
      T ⊆ R ∧ U ⊆ R ∧ (R.card : ℝ) * (s.q * s.q) ≤ U.card ∧
      ∀ x ∈ T, ∀ y ∈ U, Link G b x y := by
  have hn : ∀ A : Finset (Fin N), A.card ≤ N := fun A => by
    simpa only [Fintype.card_fin] using card_le_univ A
  obtain ⟨hl, hq⟩ := s.hrows _ hR (by exact_mod_cast hn R)
  obtain ⟨b, A, B, hA, hB, hbs, has, hrow⟩ := rows s.hρ.le hl hfail
  have hb : 0 < B.card := by
    have h' := hl.trans (mul_le_mul_of_nonneg_left hbs s.hρ.le)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at h'
    exact zero_lt_one.not_ge h'
  have ha : ∀ x ∈ A, s.r * B.card ≤ ((B.filter (Link G b x)).card : ℝ) :=
    fun x hx => (mul_le_mul_of_nonneg_right s.hr' (Nat.cast_nonneg _)).trans (hrow x hx)
  obtain ⟨X, hx, hx', hgood⟩ := dependent_choice hb s.hr s.hq s.hu (hn A) ha
    (s.hchoice _ _ hR has)
  obtain ⟨T, ht, ht', he⟩ := s.solid h b hx'
  let U := B.filter (Accept (Link G b) T)
  refine ⟨b, T, U, ht', he, (ht.trans hx).trans hA, (filter_subset _ _).trans hB,
    ?_, ?_⟩
  · calc
      _ = s.q * (s.q * R.card) := by ring
      _ ≤ s.q * B.card := mul_le_mul_of_nonneg_left (hq.trans hbs) s.hq
      _ ≤ _ := hgood T ht he
  · intro x hx y hy
    exact (mem_filter.mp hy).2 x hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem merge {V : Type} {G : SimpleGraph V} {R T U X Y : Finset V} {b : Bool} {k j : ℕ}
    (ht : Solid G b T) (he : T.card = k)
    (hT : T ⊆ R) (hU : U ⊆ R)
    (hlink : ∀ x ∈ T, ∀ y ∈ U, Link G b x y)
    (hx : X ⊆ U) (hy : Y ⊆ U) (hX : Solid G true X) (hY : Solid G false Y)
    (hs : X.card + Y.card = j * k) :
    ∃ X ⊆ R, ∃ Y ⊆ R, Solid G true X ∧ Solid G false Y ∧
      X.card + Y.card = (j + 1) * k := by
  cases b
  · obtain ⟨hy', hc⟩ := ht.join hY (fun x hx y h => hlink x hx y (hy h))
    refine ⟨X, hx.trans hU, T ∪ Y, union_subset hT (hy.trans hU), hX, hy', ?_⟩
    rw [hc, he, add_mul, one_mul]
    omega
  · obtain ⟨hx', hc⟩ := ht.join hX (fun x htx y h => hlink x htx y (hx h))
    refine ⟨T ∪ X, union_subset hT (hx.trans hU), Y, hy.trans hU, hx', hY, ?_⟩
    rw [hc, he, add_mul, one_mul]
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Scale.iterate (s : Scale C ρ σ N) (h : Bad C G)
    (hf : ∀ R : Finset (Fin N), Real.sqrt N ≤ R.card → ¬ IsRich G R ρ σ)
    (j : ℕ) {R : Finset (Fin N)} (hR : Real.sqrt N ≤ (R.card : ℝ) * (s.q * s.q) ^ j) :
    ∃ X ⊆ R, ∃ Y ⊆ R, Solid G true X ∧ Solid G false Y ∧
      X.card + Y.card = j * (s.k + 1) := by
  induction j generalizing R with
  | zero => exact ⟨∅, empty_subset _, ∅, empty_subset _, by simp [Solid]⟩
  | succ j ih =>
    have hq := mul_nonneg s.hq s.hq
    have hq' := (mul_le_of_le_one_left s.hq s.hq').trans s.hq'
    have hs := hR.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ hq hq'))
    obtain ⟨b, T, U, ht, he, hT, hU, hu, hlink⟩ := s.step h hs (hf R hs)
    rw [pow_succ', ← mul_assoc] at hR
    obtain ⟨X, hx, Y, hy, hX, hY, hsum⟩ := ih (R := U)
      (hR.trans (mul_le_mul_of_nonneg_right hu (pow_nonneg hq j)))
    exact merge ht he hT hU hlink hx hy hX hY hsum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Scale.rich (s : Scale C ρ σ N) (h : Bad C G) :
    ∃ R : Set (Fin N), Real.sqrt N ≤ R.ncard ∧ IsRich G R ρ σ := by
  by_contra! hh
  have hf : ∀ R : Finset (Fin N), Real.sqrt N ≤ R.card → ¬ IsRich G R ρ σ :=
    fun R hr => hh _ (by rw [Set.ncard_coe_finset]; exact hr)
  obtain ⟨X, _, Y, _, hX, hY, he⟩ := s.iterate h hf (2 * s.K) (R := univ)
    (by simpa only [card_univ, Fintype.card_fin] using s.hstart)
  have hr : (X.card : ℝ) + Y.card = 2 * s.K * ((s.k : ℝ) + 1) := by exact_mod_cast he
  linarith only [hr, s.hgain, solid_bound h hX, solid_bound h hY]
end Bounty.Regular82.Rich
end SourceRichExtract
section SourceRichBounds
namespace Bounty.Regular82.Rich
open Real
variable {n m ρ σ β : ℝ} {k t K : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem initial_size (hn : 0 < n) (hk : σ * (K : ℝ) = 1 / 8) :
    Real.sqrt n ≤ n * (exp (-σ * log n) * exp (-σ * log n)) ^ (2 * K) := by
  rw [sqrt_eq_rpow, rpow_def_of_pos hn, ← exp_add, ← exp_nat_mul]
  nth_rw 2 [← exp_log hn]
  rw [← exp_add]
  apply le_of_eq
  congr 1
  push_cast
  linear_combination 4 * log n * hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_size (hn : 0 < n) (hs : 0 < σ) (hs' : σ < 1 / 4)
    (hr : 0 < ρ) (hl : 64 / ρ ≤ log n) (hm : Real.sqrt n ≤ m) (hm' : m ≤ n) :
    1 ≤ ρ * m ^ (1 - σ) ∧ exp (-σ * log n) * m ≤ m ^ (1 - σ) := by
  have hp := lt_of_lt_of_le (Real.sqrt_pos.2 hn) hm
  have hlog := Real.log_le_log (Real.sqrt_pos.2 hn) hm
  rw [Real.log_sqrt hn.le] at hlog
  have hnlog : 0 < log n := lt_of_lt_of_le (by positivity) hl
  rw [rpow_def_of_pos hp]
  constructor
  · have hm0 : 0 ≤ log m := by linarith only [hlog, hnlog]
    have hml : log n / 64 ≤ log m * (1 - σ) := by
      linarith only [hlog, hnlog, mul_le_mul_of_nonneg_left hs'.le hm0]
    have h1 : 1 ≤ ρ * (log m * (1 - σ) + 1) := by
      linarith only [(div_le_iff₀ hr).mp hl, hr, mul_le_mul_of_nonneg_left hml hr.le]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hr.le)
  · nth_rw 1 [← exp_log hp]
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_log hp hm') hs.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem defect_cost (hn : 0 < n) (h : (t : ℝ) * σ = k + 2) :
    (exp (-σ * log n) ^ t * n) * n ^ (k + 1) = 1 := by
  rw [← exp_nat_mul]
  nth_rw 2 3 [← exp_log hn]
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_eq_one_iff]
  push_cast
  linear_combination -(log n) * h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choice_margin (x : ℝ) (hx : 4 ≤ x) :
    2 * (exp x + 1) < exp (3 * x) := by
  have h1 := one_le_exp (show 0 ≤ x by linarith)
  have h2 : 4 < exp (2 * x) := by linarith only [add_one_le_exp (2 * x), hx]
  rw [show 3 * x = x + 2 * x by ring, exp_add]
  linarith only [h1, mul_lt_mul_of_pos_left h2 (exp_pos x)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choice_size (hn : 0 < n) (hl : 256 ≤ log n)
    (hβ : (t : ℝ) * β ≤ log n / 64) (h : (t : ℝ) * σ = k + 2) {z : ℝ}
    (hm : Real.sqrt n ≤ m) (hz : m ^ (1 / 8 : ℝ) ≤ 2 * z) :
    exp (log n / 64) + (exp (-σ * log n) ^ t * n) * n ^ (k + 1) <
      exp (-β) ^ t * z := by
  rw [defect_cost hn h, ← exp_nat_mul]
  have hp := lt_of_lt_of_le (Real.sqrt_pos.2 hn) hm
  have hlog := Real.log_le_log (Real.sqrt_pos.2 hn) hm
  rw [Real.log_sqrt hn.le] at hlog
  rw [rpow_def_of_pos hp] at hz
  have hm' : exp (log n / 16) ≤ 2 * z :=
    (exp_le_exp.mpr (by linarith only [hlog] : log n / 16 ≤ log m * (1 / 8))).trans hz
  have hr : exp (-(log n / 64)) ≤ exp ((t : ℝ) * -β) :=
    exp_le_exp.mpr (by linarith only [hβ])
  have hprod := mul_le_mul hr hm' (exp_pos _).le (exp_pos _).le
  rw [← exp_add, show -(log n / 64) + log n / 16 = 3 * (log n / 64) by ring] at hprod
  linarith only [hprod, choice_margin (log n / 64) (by linarith only [hl])]
end Bounty.Regular82.Rich
end SourceRichBounds
section SourceRichTuning
namespace Bounty.Regular82.Rich
open Real Filter
variable {C ρ σ β a d : ℝ} {N K : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weights (hC : 0 < C) :
    ∃ (a d : ℝ) (K : ℕ), 0 ≤ a ∧ 0 ≤ d ∧ exp (-a) + exp (-d) ≤ 1 ∧
      128 * d * C ≤ 1 ∧ 1 ≤ (K : ℝ) ∧ 128 * a * C ≤ K := by
  let d := 1 / (128 * C)
  have hdp : 0 < d := by unfold d; positivity
  have hp : 0 < 1 - exp (-d) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hdp))
  let a := -log (1 - exp (-d))
  have ha : 0 ≤ a := neg_nonneg.mpr (log_nonpos hp.le (sub_le_self _ (exp_pos _).le))
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (128 * a * C))
  refine ⟨a, d, K, ha, hdp.le, ?_, ?_, (le_max_left _ _).trans hK.le,
    (le_max_right _ _).trans hK.le⟩
  · dsimp [a]
    rw [neg_neg, exp_log hp, sub_add_cancel]
  · apply le_of_eq
    dsimp [d]
    field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem floor_budget {L : ℝ} (hC : 0 < C) (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdC : 128 * d * C ≤ 1)
    (hK : 1 ≤ (K : ℝ)) (hK' : 128 * a * C ≤ K) :
    a * (⌊C * L / K⌋₊ : ℝ) + d * (⌊C * L⌋₊ : ℝ) ≤ L / 64 := by
  have hp := lt_of_lt_of_le zero_lt_one hK
  have h1 : a * (⌊C * L / K⌋₊ : ℝ) ≤ L / 128 := by
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) ha)
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hK' hL]
  have h2 : d * (⌊C * L⌋₊ : ℝ) ≤ L / 128 := by
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hd)
    linarith only [mul_le_mul_of_nonneg_right hdC hL]
  linarith only [h1, h2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample_budget {L : ℝ} {k t : ℕ} (hC : 0 < C)
    (hL : 256 ≤ L) (hK : 1 ≤ (K : ℝ)) (hk : k = ⌊C * L / K⌋₊)
    (ht : (t : ℝ) * σ = k + 2) (hβ : β = σ / (64 * (C + 2))) :
    (t : ℝ) * β ≤ L / 64 := by
  have hp := lt_of_lt_of_le zero_lt_one hK
  have hl : 0 ≤ L := by linarith only [hL]
  have hk' : (k : ℝ) ≤ C * L := by
    rw [hk]
    exact (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) hK)
  rw [hβ, ← mul_div_assoc, ht, div_le_iff₀ (by positivity)]
  linarith only [hk', hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem at_order (hC : 0 < C) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hw : exp (-a) + exp (-d) ≤ 1) (hdC : 128 * d * C ≤ 1)
    (hK : 1 ≤ (K : ℝ)) (hK' : 128 * a * C ≤ K)
    (hs : 0 < σ) (hs' : σ < 1 / 4) (hsK : σ * K = 1 / 8)
    (hβ : β = σ / (64 * (C + 2))) (hr : 0 < ρ) (he : exp (-β) ≤ 1 - 2 * ρ)
    (hn : 0 < (N : ℝ)) (hl : 256 ≤ log N) (hl' : 64 / ρ ≤ log N) :
    Nonempty (Scale C ρ σ N) := by
  let k := ⌊C * log N / K⌋₊
  let t := 8 * K * (k + 2)
  have ht : (t : ℝ) * σ = k + 2 := by
    dsimp [t]
    push_cast
    linear_combination (8 * ((k : ℝ) + 2)) * hsK
  have hb := sample_budget hC hl hK (show k = _ from rfl) ht hβ
  have h0 : 0 ≤ log N := by linarith only [hl]
  refine ⟨⟨K, k, ⌊C * log N⌋₊, t, a, d, exp (log N / 64), exp (-σ * log N), exp (-β),
    ha, hd, (exp_pos _).le, (exp_pos _).le, exp_le_one_iff.mpr ?_, (exp_pos _).le, he,
    hr, hw, exp_le_exp.mpr (floor_budget hC h0 ha hd hdC hK hK'), Nat.lt_floor_add_one _,
    ?_, initial_size hn hsK, fun _ hm hm' => row_size hn hs hs' hr hl' hm hm',
    fun _ _ hm hz => choice_size hn hl hb ht hm hz⟩⟩
  · rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hs.le h0)
  · rw [mul_comm (K : ℝ)]
    exact (div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hK)).mp (Nat.lt_floor_add_one _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scales (C : ℝ) (hC : 0 < C) :
    ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ 0 < σ ∧ σ < 1 / 4 ∧
      ∀ᶠ N : ℕ in atTop, Nonempty (Scale C ρ σ N) := by
  obtain ⟨a, d, K, ha, hd, hw, hdC, hK, hK'⟩ := weights hC
  have hKp := lt_of_lt_of_le zero_lt_one hK
  let σ := 1 / (8 * (K : ℝ))
  have hs : 0 < σ := by unfold σ; positivity
  have hs' : σ < 1 / 4 := by
    unfold σ
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hK]
  have hsK : σ * K = 1 / 8 := by
    unfold σ
    field_simp
  let β := σ / (64 * (C + 2))
  have hp : 0 < β := by unfold β; positivity
  have he := exp_lt_one_iff.mpr (neg_neg_of_pos hp)
  let ρ := (1 - exp (-β)) / 4
  have hr : 0 < ρ := by unfold ρ; linarith only [he]
  have hr' : ρ < 1 / 4 := by unfold ρ; linarith only [exp_pos (-β)]
  have he' : exp (-β) ≤ 1 - 2 * ρ := by unfold ρ; linarith only [he]
  refine ⟨ρ, σ, hr, hr', hs, hs', ?_⟩
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (eventually_ge_atTop 256),
    ht.eventually (eventually_ge_atTop (64 / ρ))] with N hn hl hl'
  exact at_order hC ha hd hw hdC hK hK' hs hs' hsK rfl hr he'
    (by exact_mod_cast hn) hl hl'
end Bounty.Regular82.Rich
end SourceRichTuning
section SourceRich
namespace Bounty.Regular82.Rich
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reservoir (C : ℝ) (hC : 0 < C) :
    ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ 0 < σ ∧ σ < 1 / 4 ∧
      ∀ᶠ N : ℕ in atTop, ∀ G : SimpleGraph (Fin N), Bad C G →
        ∃ R : Set (Fin N), Real.sqrt N ≤ R.ncard ∧ IsRich G R ρ σ ∧
          ∀ S ⊆ R, Regular G S → (S.ncard : ℝ) ≤ 2 * C * Real.log R.ncard := by
  obtain ⟨ρ, σ, hr, hr', hs, hs', h⟩ := scales C hC
  refine ⟨ρ, σ, hr, hr', hs, hs', ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), h] with N hN hscale
  intro G hG
  obtain ⟨s⟩ := hscale
  obtain ⟨R, hm, hrich⟩ := s.rich hG
  refine ⟨R, hm, hrich, ?_⟩
  intro S _ hS
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hl := Real.log_le_log (Real.sqrt_pos.2 hn) hm
  rw [Real.log_sqrt hn.le] at hl
  apply (hG S hS).trans
  linarith only [mul_le_mul_of_nonneg_left hl hC.le]
end Bounty.Regular82.Rich
end SourceRich
section SourceLimit
namespace Bounty.Regular82
open Real Filter Bank Selection Assembly
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasSample {V : Type} [Fintype V] (G : SimpleGraph V) (b : ℝ) : Prop :=
  ∃ (S X Y Ω J : Type) (_ : Fintype S) (_ : Fintype X) (_ : Fintype Y)
    (_ : Fintype Ω) (_ : Fintype J) (q : ℕ) (D : Design q S)
    (x : X → V) (y : Ω → Y → V) (a : Vertex S → V) (o : X → Bool) (w : Y → Word q)
    (μ ν : Law Ω) (B : Ω → Y → X → ℝ) (E : J → Ω → Prop) (F : X → Y → Ω → Prop)
    (d m : ℕ) (U : ℤ) (R p ε α β H δ : ℝ),
    b < (Fintype.card X : ℝ) ∧ CanCorrect D m (Fintype.card Y) ∧
    Sample G D x y a o w μ ν B E F d m U R p ε α β H δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem HasSample.extract {V : Type} [Fintype V] {G : SimpleGraph V} {b : ℝ}
    (hs : HasSample G b) : ∃ T, Regular G T ∧ b < (T.ncard : ℝ) := by
  obtain ⟨S,X,Y,Ω,J,_,_,_,_,_,q,D,x,y,a,o,w,μ,ν,B,E,F,d,m,U,R,p,ε,α,β,H,δ,hb,hc,h⟩ := hs
  obtain ⟨ω,hω⟩ := to_ready h
  obtain ⟨T,ht,he⟩ := Assembly.finish G D x (y ω) a o w d m U R hω hc
  refine ⟨T,ht,lt_of_lt_of_le hb ?_⟩
  exact_mod_cast (show Fintype.card X ≤ T.ncard by rw [he]; omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SampleConstruction : Prop :=
  ∀ A ρ σ D ξ : ℝ, 1 ≤ A → 0 < ρ → ρ < 1/4 → 0 < σ → σ < 1/4 → 0 < D → 0 < ξ →
  ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V), R.ncard = n →
      Rich.IsRich G R ρ σ →
      Pool.Conclusion G R σ D ξ 1100 83 (exp (-(log n / log (log n)))) →
      HasSample G (A / 2 * log n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclude (hp : Pool.PoolLemma) (hs : SampleConstruction) : Exclusion := by
  intro C hC
  obtain ⟨ρ,σ,hρ,hρ',hσ,hσ',hr⟩ := Rich.reservoir C hC
  obtain ⟨D,ξ,hD,hξ,hm⟩ := hp (2*C) ρ σ 1100 83 (by positivity) hρ hρ' hσ hσ'
    (by norm_num) (by norm_num)
  let A := 4 * (C+1)
  have hA : 1 ≤ A := by unfold A; linarith
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp
    (hm.and (hs A ρ σ D ξ hA hρ hρ' hσ hσ' hD hξ))
  filter_upwards [hr, eventually_ge_atTop (n₀ ^ 2), eventually_gt_atTop (1:ℕ)]
    with N hN hmin h1
  rintro ⟨G,hG⟩
  obtain ⟨R,hsize,hrich,hbound⟩ := hN G hG
  have hroot : (n₀:ℝ) ≤ Real.sqrt N := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    exact_mod_cast hmin
  have hlo : n₀ ≤ R.ncard := by exact_mod_cast hroot.trans hsize
  obtain ⟨hpool,hselect⟩ := h₀ R.ncard hlo
  have he := hselect G R rfl hrich (hpool G R rfl hrich hbound)
  obtain ⟨T,ht,hl⟩ := he.extract
  have hn : (1:ℝ) < N := by exact_mod_cast h1
  have hx := Real.log_le_log (Real.sqrt_pos.mpr (by linarith : (0:ℝ) < N)) hsize
  rw [Real.log_sqrt (by positivity : (0:ℝ) ≤ N)] at hx
  have hm' := mul_le_mul_of_nonneg_left hx (show 0 ≤ A / 2 by linarith)
  have hc := (hG T ht)
  unfold A at *
  linarith only [hm', hl, hc, Real.log_pos hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditional_limit (hp : Pool.PoolLemma) (hs : SampleConstruction) :
    (Filter.Tendsto (fun n : ℕ => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop) :=
  from_exclusion (exclude hp hs)
end
end Bounty.Regular82
end SourceLimit
section SourcePost
namespace Bounty.Regular82.Post
open Bank Assembly Selection
open scoped Classical
noncomputable section
variable {V S X Y : Type} [Fintype V] [Fintype S] [Fintype X] [Fintype Y]
  {q : ℕ} {G : SimpleGraph V} {D : Design q S}
  {Q : Bool → Finset V} {P W : Finset V} {a : Vertex S → V} {word : V → Word q}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
  {x : X → V} {o : X → Bool} {w : Y → Word q}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bit (A : Bool → V → V → ZMod 2) (o : X → Bool) (x : X → V) (y : Y → V)
    (i : Y) (j : X) : ℝ := if A (o j) (x j) (y i) = 0 then 0 else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def edit (G : SimpleGraph V) (A : Bool → V → V → ZMod 2) (o : X → Bool) (x : X → V)
    (j : X) (i : Y) (y : Y → V) := Pool.adj G (x j) (y i) ≠ A (o j) (x j) (y i)
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree (G : SimpleGraph V) (hx : Function.Injective x) (j : X) :
    degIn G (Set.range x) (x j) = Parity.deg G x j := by
  have hh := degree_range G (x j) x hx
  unfold edge at hh
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  unfold Parity.deg
  exact_mod_cast hh
omit [Fintype V] [Fintype X] [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem recover (G : SimpleGraph V) (A : Bool → V → V → ZMod 2) (o : X → Bool)
    (x : X → V) (y : Y → V) (j : X) (i : Y) (h : ¬edit G A o x j i y) :
    bit A o x y i j = (edge G (y i) (x j) : ℝ) := by
  have e : Pool.adj G (x j) (y i) = A (o j) (x j) (y i) := not_ne_iff.mp h
  unfold bit
  rw [← e, edge_symm G]
  unfold Pool.adj edge
  by_cases hxy : G.Adj (x j) (y i) <;> simp [hxy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def req (G : SimpleGraph V) (x : X → V) (t : ℕ) (j : X) :=
  Moment.evenDegree (Fintype.card X) t - degIn G (Set.range x) (x j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Estimates (G : SimpleGraph V) (A : Bool → V → V → ZMod 2) (o : X → Bool)
    (x : X → V) (μ : Law (Y → V)) (sendEdit : V → Prop) (η ε σ : ℝ) : Prop where
  signs : Moment.Signs μ (bit A o x) σ
  denominator : let h := req G x (Fintype.card Y)
    |Fourier.eventMass μ.wt (Moment.countEvent (bit A o x) h) /
      Moment.scale (Fintype.card Y) h - 1| ≤ η
  tests : let h := req G x (Fintype.card Y)
    Moment.Inversion μ (Moment.countEvent (bit A o x) h) (Moment.scale (Fintype.card Y) h) ε
      (yAdj G id) (bit A o x) (Moment.fault sendEdit) (edit G A o x) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realize {A : Bool → V → V → ZMod 2} {μ : Law (Y → V)} {m : ℕ} {U : ℤ}
    {b R p α β H δ η ε σ : ℝ}
    (ht : Trace.Sites G D Q P W a word ordEdit sendEdit)
    (hQP : ∀ u, Disjoint (Q u) P) (hQW : ∀ u, Disjoint (Q u) W) (hPW : Disjoint P W)
    (hx : ∀ j, x j ∈ Q (o j)) (hxi : Function.Injective x)
    (hclean : ∀ j, ¬ordEdit (o j) (x j)) (hxe : Parity.ok G x)
    (hnear : ∀ j, |(Parity.deg G x j : ℝ) - (Fintype.card X : ℝ)/2| ≤ δ)
    (hequi : |2 * Bank.count o true - Fintype.card X| ≤ 2 * ((m * q : ℕ) : ℤ))
    (hsupp : ∀ y, 0 < μ.wt y → ∀ i, y i ∈ P ∧ word (y i) = w i)
    (hrare : ∑ u, μ.prob (Moment.fault (I := Y) sendEdit u) ≤ α)
    (hedit : ∀ j, ∑ i, μ.prob (edit G A o x j i) ≤ β)
    (hinit : μ.mean (fun y => Moment.intErr (yAdj G id y) p) ≤ H)
    (hp : p ∈ Set.Icc 0 1) (hround : Rounded w m R) (hbal : Balanced w U)
    (hsmall : 32 * (U+1) ≤ ((m * q : ℕ) : ℤ))
    (hc : CanCorrect D m (Fintype.card Y)) (han : Estimates G A o x μ sendEdit η ε σ)
    (hb : b < Fintype.card X) (hy : 0 < Fintype.card Y)
    (hδ : 1 + δ ≤ (Fintype.card Y : ℝ)/2)
    (hrow : (Fintype.card X : ℝ) * (1 + δ) ≤ (Fintype.card Y : ℝ)^2)
    (hR : 4 * (Fintype.card Y : ℝ) ≤ R^2) (hr : 0 < R)
    (he : 0 ≤ ε) (hh : η < 1) (hs : 0 ≤ σ)
    (hcost : Moment.cost (Fintype.card Y) (Fintype.card X)
      (Fintype.card Y * Fintype.card Y + Fintype.card Y : ℕ) α β H
        (η + ε + 3 * σ) (R/2) < 1) : HasSample G b := by
  have hev : ∀ j, Even (degIn G (Set.range x) (x j)) :=
    fun j => by rw [degree G hxi]; exact hxe j
  have hd : ∀ j, |(degIn G (Set.range x) (x j) : ℝ) - (Fintype.card X : ℝ)/2| ≤ δ :=
    fun j => by rw [degree G hxi]; exact hnear j
  have bits (y : Y → V) (i : Y) (j : X) : bit A o x y i j = 0 ∨ bit A o x y i j = 1 := by
    unfold bit
    split <;> simp
  obtain ⟨ν,hsup,herr,hbits,hcorrect,hcomp⟩ := Moment.finish G x id μ (bit A o x)
    (Moment.fault sendEdit) (edit G A o x) hy rfl he hh hs bits hev hd hδ
    han.signs han.denominator han.tests
  refine ⟨S,X,Y,Y → V,(Y × Y) ⊕ Y,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,q,D,x,id,a,o,w,μ,ν,bit A o x,Moment.fault sendEdit,
    edit G A o x, Moment.evenDegree (Fintype.card X) (Fintype.card Y),m,U,R,p,
    η + ε + 3 * σ,α,β,H,δ,hb,hc,?_⟩
  refine ⟨hxi,hy,rfl,hev,hd,hδ,hrow,hequi,hround,hbal,hsmall,hR,hr,hp,herr,hbits,
    hcorrect,?_,recover G A o x,hrare,hedit,hinit,hcomp,?_⟩
  · intro y hν hclear
    have hw := hsupp y (hsup y hν)
    obtain ⟨hi,hy'⟩ := Moment.no_fault sendEdit y hclear
    exact ht.installed hQP hQW hPW hxi hi hx (fun i => (hw i).1) hclean hy' (fun i => (hw i).2)
  · simpa only [Fintype.card_sum, Fintype.card_prod] using hcost
end
end Bounty.Regular82.Post
end SourcePost
section SourceRoundParams
namespace Bounty.Regular82.Round82
open Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def beta (q n : ℕ) : ℝ := 14 * n * π^2 * (16 * ((q:ℝ) / 20000))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Scale (t q m n : ℕ) (B r : ℝ) : Prop where
  tpos : 0 < t
  qpos : 0 < q
  large : 41 ≤ n
  size : 8*n ≤ m
  rpos : 0 < r
  rle : r ≤ 1/2
  cube : (t:ℝ) * (1/(q:ℝ))^2 < r^2
  central : exp ((q:ℝ) * ((n+1:ℝ) * (1/2:ℝ)^(n+1))) ≤ 17/16
  tail : (q:ℝ)*2*exp (-beta q n * (1/32)^2 / (4*t)) ≤ 1/8
  outer : exp (-4*n*((q:ℝ)/20000)*r^2) ≤
    (2/(q:ℝ))^t * exp (-(49*n*π^2*B*t/q)) / 4
end
end Bounty.Regular82.Round82
end SourceRoundParams
section SourceMatrix82Scale
namespace Bounty.Regular82.Matrix82
open Filter Real
open scoped Topology
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem central_threshold : ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 0 < q →
    2 * log q ≤ (n:ℝ) → exp ((q:ℝ) * ((n:ℝ) * (1/2:ℝ)^n)) ≤ 17/16 := by
  have hr : exp (1/2)*(1/2) < 1 := by
    have he : exp (1/2) < 2 := (lt_log_iff_exp_lt (by norm_num)).mp
      (by linarith [log_two_gt_d9])
    linarith
  have ht := tendsto_self_mul_const_pow_of_lt_one (by positivity) hr
  have hp : 0 < log (17/16) := log_pos (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hp))
  refine ⟨N, ?_⟩
  intro n hn q hq hl
  have hqe : (q:ℝ) ≤ exp (1/2)^n := by
    rw [← exp_nat_mul, ← log_le_iff_le_exp (by positivity)]
    linarith
  rw [← le_log_iff_exp_le (by norm_num)]
  refine le_trans ?_ (le_of_lt (hN n hn))
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqe (by positivity))
    (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_tail {t q n : ℕ} (ht : 0 < t) (hq : 16 ≤ (q:ℝ))
    (hqt : 1000000*(t:ℝ) ≤ q) (hn : 2 * log q ≤ (n:ℝ)) :
    (q:ℝ)*2*exp (-Round82.beta q n * (1/32)^2 / (4*t)) ≤ 1/8 := by
  have hq' : 0 < (q:ℝ) := by linarith
  have hpi : (1:ℝ) ≤ π^2 := by nlinarith [pi_gt_three]
  have he : -Round82.beta q n * (1/32)^2 / (4*t) ≤ -(2 * log q) := by
    rw [div_le_iff₀ (by positivity : 0 < (4:ℝ)*t)]
    unfold Round82.beta
    have h₁ := mul_le_mul_of_nonneg_right hpi (show 0 ≤ (n:ℝ)*q by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hqt (Nat.cast_nonneg (α := ℝ) n)
    have h₃ := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) t)
    linarith [show 0 ≤ (n:ℝ)*t by positivity]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity :
    0 ≤ (q:ℝ)*2)).trans ?_
  rw [exp_neg, two_mul, exp_add, exp_log hq']
  field_simp
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_outer {t q n : ℕ} {B r : ℝ} (ht : 0 < t) (hq : 0 < q)
    (hn : 1 ≤ (n:ℝ)) (hlog : log q ≤ (n:ℝ))
    (htq : 20000 * (t:ℝ) ≤ (q:ℝ)*r^2) (hb : 49*π^2*B ≤ (q:ℝ)) :
    exp (-4*n*((q:ℝ)/20000)*r^2) ≤
      (2/(q:ℝ))^t * exp (-(49*n*π^2*B*t/q)) / 4 := by
  have ha : (1:ℝ) ≤ n*t := one_le_mul_of_one_le_of_one_le hn (by exact_mod_cast ht)
  have he : 49*n*π^2*B*t/q ≤ (n:ℝ)*t := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < q)]
    linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ (n:ℝ)*t by positivity)]
  have h₄ : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [add_one_le_exp 1]
  have hc : exp (t * (-log q)) ≤ (2/(q:ℝ))^t := by
    rw [exp_nat_mul, exp_neg, exp_log (by positivity), inv_eq_one_div]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  refine le_trans (mul_le_mul_of_nonneg_left h₄ (exp_pos _).le)
    (le_trans ?_ (mul_le_mul_of_nonneg_right hc (exp_pos _).le))
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_left htq (Nat.cast_nonneg (α := ℝ) n)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_scale (B r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∀ᶠ q : ℕ in atTop, ∀ t m : ℕ, 0 < t → (t:ℝ) ≤ q / (log q)^3 →
      20 * log q ≤ (m:ℝ) → Round82.Scale t q m (m/8) B r := by
  obtain ⟨N,hN⟩ := central_threshold
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hcast.eventually (eventually_ge_atTop 16),
    hcast.eventually (eventually_ge_atTop (49*π^2*B)),
    hcast.eventually (eventually_gt_atTop (1/r^2)),
    hlog.eventually (eventually_ge_atTop 1000000),
    hlog.eventually (eventually_ge_atTop (20000/r^2)),
    hlog.eventually (eventually_ge_atTop (N:ℝ))] with q hq hb hqr hl hrr hL
  intro t m ht htq hm
  change 1000000 ≤ log q at hl
  change 20000/r^2 ≤ log q at hrr
  change (N:ℝ) ≤ log q at hL
  have hq' : 0 < (q:ℝ) := by linarith
  have hq₀ : 0 < q := by exact_mod_cast hq'
  have hlow : 2 * log q ≤ ((m/8:ℕ):ℝ) := by
    have hdiv : (m:ℝ) < 8*(((m/8:ℕ):ℝ)+1) := by
      exact_mod_cast (show m < 8*(m/8+1) by omega)
    linarith
  have hlarge : 41 ≤ m/8 := by
    exact_mod_cast (show (41:ℝ) ≤ ((m/8:ℕ):ℝ) by linarith)
  have hN' : N ≤ m/8+1 := by
    have hh : (N:ℝ) ≤ ((m/8:ℕ):ℝ) := by linarith
    exact Nat.le_succ_of_le (by exact_mod_cast hh)
  have hl₁ : 1 ≤ log q := by linarith
  have hl₃ : log q ≤ (log q)^3 := le_self_pow₀ hl₁ (by decide)
  have hpos : 0 < log q := by linarith
  have htq' := (le_div_iff₀ (by positivity : 0 < (log q)^3)).mp htq
  have htq'' := (mul_le_mul_of_nonneg_left hl₃ (Nat.cast_nonneg (α := ℝ) t)).trans htq'
  have ht' : 1000000*(t:ℝ) ≤ q := by
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) t)]
  refine ⟨ht,hq₀,hlarge,by omega,hr,hr',?_,?_,scale_tail ht hq ht' hlow,
    scale_outer ht hq₀ (by linarith) (by linarith) ?_ hb⟩
  · have hu : (t:ℝ) ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hv := (div_lt_iff₀ (by positivity : 0 < r^2)).mp hqr
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hv hq']
  · have ha := hN _ hN' q hq₀ (by push_cast; linarith)
    simpa using ha
  · have ha := (div_le_iff₀ (by positivity : 0 < r^2)).mp hrr
    linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_right htq'' (sq_nonneg r)]
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Scale
section SourceMatrix82Torus
namespace Bounty.Regular82.Matrix82
open Finset
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def td (x : ℝ) : ℝ := |x - round x|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem td_nonneg (x : ℝ) : 0 ≤ td x := abs_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem td_half (x : ℝ) : td x ≤ 1 / 2 := abs_sub_round x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem td_abs (x : ℝ) : td x ≤ |x| := by
  simpa [td] using round_le x 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem td_mul_nat (x : ℝ) (n : ℕ) : td (n * x) ≤ n * td x := by
  refine (round_le _ ((n:ℤ) * round x)).trans_eq ?_
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem td_shift (x y : ℝ) : td y ≤ td x + |y - x| := by
  refine (round_le y (round x)).trans ?_
  rw [show y - (round x:ℝ) = (x - round x) + (y - x) by ring]
  exact abs_add_le _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem td_square_shift (x y : ℝ) : (td y)^2 ≤ (td x)^2 + |y - x| := by
  have h' := mul_le_mul_of_nonneg_right
    (sub_le_iff_le_add'.mpr (td_shift x y))
    (add_nonneg (td_nonneg x) (td_nonneg y))
  have h'' := mul_le_mul_of_nonneg_left (show td x + td y ≤ 1 by
    linarith [td_half x, td_half y]) (abs_nonneg (y-x))
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def form (Z : ι → κ → ℤ) (x : ι → ℝ) (j : κ) := ∑ i, (Z i j : ℝ) * x i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_scale (Z : ι → κ → ℤ) (x : ι → ℝ) (a : ℝ) (j : κ) :
    form Z (fun i => a * x i) j = a * form Z x j := by
  simp [form, mul_sum, mul_left_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coord_sq (x : ι → ℝ) (i : ι) : (x i)^2 ≤ ∑ k, (x k)^2 :=
  single_le_sum (f := fun k => (x k)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_sq (x : ι → ℝ) (a : ℝ) :
    ∑ i, (a * x i)^2 = a^2 * ∑ i, (x i)^2 := by
  simp only [mul_pow, mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem torus_scale (Z : ι → κ → ℤ) {A : ℝ} (hA : 0 ≤ A)
    (hann : ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1/2) → 1/64 ≤ ∑ i, (x i)^2 →
      A ≤ ∑ j, (td (form Z x j))^2)
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1/2) :
    A * min 1 (∑ i, (x i)^2) ≤ ∑ j, (td (form Z x j))^2 := by
  by_cases h : 1/64 ≤ ∑ i, (x i)^2
  · exact (mul_le_of_le_one_right hA (min_le_left _ _)).trans (hann x hx h)
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hA)
  let s := Real.sqrt (∑ i, (x i)^2)
  have hss : s^2 = ∑ i, (x i)^2 := Real.sq_sqrt (by positivity)
  by_cases hs : 0 < s
  · let n := ⌈(1/8 : ℝ) / s⌉₊
    have hlo : 1/8 ≤ (n:ℝ) * s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
    have hhi : (n:ℝ) * s ≤ 1/4 := by
      have hn : (n:ℝ) < 1/8 / s + 1 := Nat.ceil_lt_add_one (by positivity)
      have h₁ := (lt_div_iff₀ hs).mp (show (n:ℝ) - 1 < 1/8 / s by linarith)
      have h₂ : s < 1/8 := by nlinarith
      linarith
    have hn : 0 < (n:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (n:ℝ)*s) hs.le
    have hi (i : ι) : |(n:ℝ) * x i| ≤ 1/2 := by
      rw [abs_mul, abs_of_pos hn]
      have hxi : |x i| ≤ s := by nlinarith [coord_sq x i, sq_abs (x i)]
      exact (mul_le_mul_of_nonneg_left hxi hn.le).trans (by linarith)
    have hscl : 1/64 ≤ ∑ i, ((n:ℝ) * x i)^2 := by
      rw [scale_sq, ← hss, ← mul_pow]
      nlinarith
    have ha := hann (fun i => (n:ℝ) * x i) hi hscl
    have hb : A ≤ (n:ℝ)^2 * ∑ j, (td (form Z x j))^2 := by
      refine ha.trans ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [form_scale, ← mul_pow]
      exact pow_le_pow_left₀ (td_nonneg _) (td_mul_nat _ _) _
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
    rw [← hss, mul_left_comm, ← mul_pow]
    exact (mul_le_of_le_one_right hA (by nlinarith : ((n:ℝ) * s)^2 ≤ 1)).trans hb
  · have : s = 0 := le_antisymm (le_of_not_gt hs) (Real.sqrt_nonneg _)
    rw [← hss, this, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem torus_support (Z : ι → κ → ℤ) {A : ℝ}
    (hann : ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1/2) → 1/64 ≤ ∑ i, (x i)^2 →
      A ≤ ∑ j, (td (form Z x j))^2)
    (u : ι → ℝ) (hu : ∑ i, (u i)^2 = 1) :
    4 * A ≤ ∑ j, |form Z u j| := by
  have h (i : ι) : |1/4 * u i| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
    nlinarith [coord_sq u i, sq_abs (u i)]
  have hh := hann (fun i => 1/4 * u i) h (by rw [scale_sq, hu]; norm_num)
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [form_scale]
  let v := (1:ℝ)/4 * form Z u j
  have hv : (td v)^2 ≤ |v| := by
    nlinarith [td_nonneg v, td_half v, td_abs v]
  refine (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  dsimp [v]
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  ring
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Torus
section SourceMatrix82Column
namespace Bounty.Regular82.Matrix82
open Finset Real
open scoped Classical
noncomputable section
variable {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Fintype Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def av {K : Type} [Field K] (f : Ω → K) : K := (∑ a, f a) / Fintype.card Ω
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_const [Nonempty Ω] (c : ℝ) : av (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [av, nsmul_eq_mul, mul_div_cancel_left₀, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_le {f g : Ω → ℝ} (h : ∀ a, f a ≤ g a) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_add (f g : Ω → ℝ) : av (fun a => f a + g a) = av f + av g := by
  simp [av, sum_add_distrib, add_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_mul (f : Ω → ℝ) (c : ℝ) : av (fun a => c * f a) = c * av f := by
  simp [av, ← mul_sum, mul_div_assoc]
omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_sum (s : Finset κ) (f : κ → Ω → ℝ) :
    av (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, av (f j) := by
  simp only [av, ← sum_div]
  rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_prod {K : Type} [Field K] (f : ι → Ω → K) :
    av (fun z : ι → Ω => ∏ i, f i (z i)) = ∏ i, av (f i) := by
  simp [av, prod_div_distrib, Fintype.prod_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Coin := Bool × Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Col (ι : Type) := ι → Coin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def diff (b : Coin) : ℤ := (b.1.toNat:ℤ) - b.2.toNat
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diff_abs (b : Coin) : |diff b| ≤ 1 := by
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [diff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def entry (Y : κ → Col ι) (i : ι) (j : κ) := diff (Y j i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def value (x : ι → ℝ) (a : Col ι) := ∑ i, (diff (a i) : ℝ) * x i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def phase (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_re (x : ℝ) : (phase x).re = cos (2 * π * x) := by
  exact Complex.exp_ofReal_mul_I_re _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_avg (x : ℝ) :
    av (fun b : Coin => phase ((diff b : ℝ) * x)) = ((cos (π * x) ^ 2 : ℝ) : ℂ) := by
  have h : 2 * (π : ℂ) * x = 2 * ((π : ℂ) * x) := mul_assoc _ _ _
  simp [av, Fintype.sum_prod_type, diff, phase, Complex.exp_mul_I,
    h, Complex.cos_two_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_prod (x : ι → ℝ) (a : Col ι) :
    phase (value x a) = ∏ i, phase ((diff (a i) : ℝ) * x i) := by
  simp only [phase, value, mul_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cos_avg (x : ι → ℝ) :
    av (fun a : Col ι => cos (2 * π * value x a)) = ∏ i, cos (π * x i)^2 := by
  have h : av (fun a : Col ι => phase (value x a)) =
      ((∏ i, cos (π * x i)^2 : ℝ) : ℂ) := by
    simp_rw [phase_prod]
    rw [av_prod (fun i b => phase ((diff b : ℝ) * x i))]
    simp [phase_avg]
  have hh := congrArg Complex.re h
  unfold av at hh ⊢
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum, Complex.ofReal_re] at hh
  simpa only [phase_re] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cos_decay (x : ℝ) (h : |x| ≤ 1/2) : cos (π*x)^2 ≤ exp (-4*x^2) := by
  have h₁ : |π*x| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [pi_pos]
  have h₂ := Real.mul_abs_le_abs_sin h₁
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at h₂
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow, sq_abs, sq_abs] at h₃
  linarith [sin_sq_add_cos_sq (π*x), add_one_le_exp (-4*x^2)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cos_avg_le (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1/2) (hl : 1/256 ≤ ∑ i, (x i)^2) :
    av (fun a : Col ι => cos (2 * π * value x a)) ≤ 64/65 := by
  rw [cos_avg]
  calc
    _ ≤ ∏ i, exp (-4*(x i)^2) :=
      prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => cos_decay _ (hx i))
    _ ≤ exp (-(1/64)) := by rw [← exp_sum, ← mul_sum, exp_le_exp]; linarith
    _ ≤ 64/65 := by
      rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (1/64)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_td (u : ℝ) : exp (-(td u)^2) ≤ 63/64 + (1/64)*cos (2*π*u) := by
  let v := u - round u
  have hsmall : (td u)^2 ≤ 1 := by nlinarith [td_half u, td_nonneg u]
  have he : exp (-(td u)^2) ≤ 1 - (td u)^2/2 := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left (add_one_le_exp ((td u)^2))
      (by linarith : 0 ≤ 1 - (td u)^2/2)
    nlinarith [sq_nonneg (td u)]
  have hc : cos (2 * π * u) = 1 - 2 * sin (π*v)^2 := by
    rw [← Real.cos_sub_int_mul_two_pi _ (round u),
      show 2*π*u - (round u:ℝ)*(2*π) = 2*(π*v) by dsimp [v]; ring,
      Real.cos_two_mul_eq_one_sub]
  have hs : sin (π*v)^2 ≤ 16 * (td u)^2 := by
    refine Real.sin_sq_le_sq.trans ?_
    change (π*v)^2 ≤ 16 * |v|^2
    rw [mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pi_lt_four, pi_pos]) (sq_nonneg _)
  rw [hc]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_ball (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1/2) (hl : 1/256 ≤ ∑ i, (x i)^2) :
    av (fun a : Col ι => exp (-(td (value x a))^2)) ≤ exp (-(1/5000)) := by
  refine (av_le (fun a : Col ι => exp_td (value x a))).trans ?_
  rw [av_add, av_const, av_mul]
  linarith [cos_avg_le x hx hl, add_one_le_exp (-(1/5000))]
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Column
section SourceMatrix82Grid
namespace Bounty.Regular82.Matrix82
open Finset
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mesh (ι : Type) [Fintype ι] : ℕ := 100000 * Fintype.card ι + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Grid (ι : Type) [Fintype ι] := ι → Bool × Fin (mesh ι + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def point (y : Grid ι) (i : ι) : ℝ :=
  if (y i).1 then (y i).2.val / (mesh ι : ℝ) else - ((y i).2.val / (mesh ι : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_card (ι : Type) [Fintype ι] :
    Fintype.card (Grid ι) = (2 * (mesh ι + 1)) ^ Fintype.card ι := by
  simp [Grid, Fintype.card_fun]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_approx (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∃ y : Grid ι, (∀ i, |point y i| ≤ |x i|) ∧
      ∑ i, |point y i - x i| ≤ 1/100000 := by
  have hn : 0 < (mesh ι : ℝ) := by unfold mesh; positivity
  let k := fun i => ⌊(mesh ι : ℝ) * |x i|⌋₊
  have hk (i) : (k i : ℝ) ≤ (mesh ι : ℝ) * |x i| := Nat.floor_le (by positivity)
  have hk' (i) : k i < mesh ι + 1 := by
    apply Nat.lt_succ_of_le
    exact_mod_cast (hk i).trans (mul_le_of_le_one_right hn.le (hx i))
  let y : Grid ι := fun i => (decide (0 ≤ x i), ⟨k i, hk' i⟩)
  have low (i) : (k i : ℝ) / mesh ι ≤ |x i| := by
    rw [div_le_iff₀ hn, mul_comm]; exact hk i
  have high (i) : |x i| - (k i : ℝ) / mesh ι ≤ 1 / mesh ι := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn, mul_comm, add_comm]
    exact (Nat.lt_floor_add_one _).le
  refine ⟨y, ?_, ?_⟩
  · intro i
    have h : 0 ≤ (k i : ℝ) / mesh ι := by positivity
    simp [point, y, apply_ite abs, abs_of_nonneg h, low]
  · have hi (i) : |point y i - x i| ≤ 1 / (mesh ι:ℝ) := by
      have h := high i
      have l := low i
      by_cases hx' : 0 ≤ x i
      · rw [abs_of_nonneg hx'] at h l
        simp only [point, y, decide_eq_true_eq, if_pos hx']
        rw [abs_of_nonpos (sub_nonpos.mpr l)]
        linarith
      · rw [abs_of_neg (lt_of_not_ge hx')] at h l
        simp only [point, y, decide_eq_true_eq, if_neg hx']
        rw [abs_of_nonneg (by linarith : 0 ≤ -((k i : ℝ) / mesh ι) - x i)]
        exact by linarith
    refine (sum_le_sum (fun i _ => hi i)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hn]
    unfold mesh
    push_cast
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grid_annulus (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1/2) (hl : 1/64 ≤ ∑ i, (x i)^2) :
    ∃ y : Grid ι, (∀ i, |point y i| ≤ 1/2) ∧ 1/256 ≤ ∑ i, (point y i)^2 ∧
      ∑ i, |point y i - x i| ≤ 1/100000 := by
  obtain ⟨y,h₁,h₂⟩ := grid_approx x (fun i => by linarith [hx i])
  refine ⟨y,fun i => (h₁ i).trans (hx i), ?_, h₂⟩
  have h : ∑ i, (x i)^2 ≤ ∑ i, ((point y i)^2 + |point y i - x i|) := by
    apply sum_le_sum
    intro i _
    have h₃ : |x i + point y i| ≤ 1 :=
      (abs_add_le _ _).trans (by linarith [h₁ i, hx i])
    have h₄ := mul_le_of_le_one_right (abs_nonneg (point y i - x i)) h₃
    rw [← abs_mul] at h₄
    nlinarith [neg_le_abs ((point y i - x i) * (x i + point y i))]
  rw [sum_add_distrib] at h
  linarith
omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_change (Z : ι → κ → ℤ) (hz : ∀ i j, |Z i j| ≤ 1)
    (x y : ι → ℝ) (j : κ) :
    |form Z y j - form Z x j| ≤ ∑ i, |y i - x i| := by
  rw [form, form, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast hz i j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem annulus_of_grid (Z : ι → κ → ℤ) (hz : ∀ i j, |Z i j| ≤ 1)
    (h : ∀ y : Grid ι, (∀ i, |point y i| ≤ 1/2) → 1/256 ≤ ∑ i, (point y i)^2 →
      (Fintype.card κ : ℝ)/10000 ≤ ∑ j, (td (form Z (point y) j))^2)
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1/2) (hl : 1/64 ≤ ∑ i, (x i)^2) :
    (Fintype.card κ : ℝ)/20000 ≤ ∑ j, (td (form Z x j))^2 := by
  obtain ⟨y,hy,hy',hd⟩ := grid_annulus x hx hl
  have hh : (Fintype.card κ : ℝ)/10000 ≤ ∑ j, ((td (form Z x j))^2 + 1/100000) := by
    refine (h y hy hy').trans (sum_le_sum fun j _ => ?_)
    exact (td_square_shift _ _).trans
      (add_le_add le_rfl ((form_change Z hz x (point y) j).trans hd))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hh
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_of_grid (Z : ι → κ → ℤ) (hz : ∀ i j, |Z i j| ≤ 1)
    (S : Finset κ) {A : ℝ}
    (h : ∀ y : Grid ι, ∑ i, (point y i)^2 ≤ 1 → ∑ j ∈ S, (form Z (point y) j)^2 ≤ A)
    (x : ι → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    ∑ j ∈ S, (form Z x j)^2 ≤ 2*A + 2*S.card := by
  have hl (i) : |x i| ≤ 1 := by nlinarith [sq_abs (x i), coord_sq x i]
  obtain ⟨y,hy,hd⟩ := grid_approx x hl
  have hsum : ∑ i, (point y i)^2 ≤ 1 := by
    refine le_trans (sum_le_sum (g := fun i => (x i)^2) ?_) hx.le
    intro i _
    exact sq_le_sq.mpr (hy i)
  have hone (j) : (form Z x j)^2 ≤ 2*(form Z (point y) j)^2 + 2 := by
    have hu := (form_change Z hz x (point y) j).trans hd
    have he := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at he
    nlinarith [sq_nonneg (form Z x j - 2 * form Z (point y) j)]
  refine (sum_le_sum fun j _ => hone j).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith [h y hsum]
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Grid
section SourceMatrix82Cube
namespace Bounty.Regular82.Matrix82
open Finset
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repr_linear (f : StrongDual ℝ (ι → ℝ)) (y : ι → ℝ) :
    f y = ∑ i, y i * f (Pi.single i 1) := by
  have eq : y = ∑ i, y i • (Pi.single i (1:ℝ) : ι → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [eq]
  simp [map_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cube (Z : ι → κ → ℤ) (d : ι → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hd : ∑ i, (d i)^2 ≤ R^2)
    (hu : ∀ u : ι → ℝ, (∑ i, (u i)^2) = 1 → R ≤ ∑ j, |∑ i, (Z i j : ℝ) * u i|) :
    ∃ x : κ → ℝ, (∀ j, |x j| ≤ 1) ∧ ∀ i, ∑ j, (Z i j : ℝ) * x j = d i := by
  let col : κ → ι → ℝ := fun j i => Z i j
  let A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x => ∑ j, x j • col j
      map_add' := by intro x y; simp [add_smul, sum_add_distrib]
      map_smul' := by intro c x; simp [smul_sum, mul_smul] }
  let B : Set (κ → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)
  have memB (x : κ → ℝ) : x ∈ B ↔ ∀ j, |x j| ≤ 1 := by
    change ((∀ j, -1 ≤ x j) ∧ (∀ j, x j ≤ 1)) ↔ _
    simp only [abs_le, forall_and]
  suffices d ∈ A '' B by
    obtain ⟨x,hx,rfl⟩ := this
    refine ⟨x, (memB x).1 hx, fun i => ?_⟩
    change _ = (∑ j, x j • col j) i
    simp [Finset.sum_apply, col, mul_comm]
  by_contra he
  obtain ⟨f,r,hr,hrd⟩ := geometric_hahn_banach_closed_point
    ((convex_Icc _ _).linear_image A)
    (isCompact_Icc.image A.continuous_of_finiteDimensional).isClosed he
  let u := fun i : ι => f (Pi.single i (1:ℝ))
  have hfd : f d = ∑ i, d i * u i := repr_linear f d
  have hfc (j : κ) : f (col j) = ∑ i, (Z i j : ℝ) * u i := repr_linear f (col j)
  let x := fun j : κ => if 0 ≤ f (col j) then (1:ℝ) else -1
  have hx : x ∈ B := (memB x).2 (by intro j; simp [x]; split <;> norm_num)
  have hfx : f (A x) = ∑ j, |f (col j)| := by
    change f (∑ j, x j • col j) = _
    rw [map_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hj' : 0 ≤ f (col j)
    · simp [x, hj', abs_of_nonneg hj']
    · simp [x, hj', abs_of_neg (lt_of_not_ge hj')]
  have hlt := (hr (A x) ⟨x,hx,rfl⟩).trans hrd
  rw [hfx, hfd] at hlt
  let s := Real.sqrt (∑ i, (u i)^2)
  have hss : s^2 = ∑ i, (u i)^2 := Real.sq_sqrt (by positivity)
  have hbound : ∑ i, d i * u i ≤ R * s := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hR,hd⟩) (Real.sqrt_nonneg _)
  have hs : 0 < s := by
    have hpos : 0 < R * s := (lt_of_le_of_lt (by positivity) hlt).trans_le hbound
    exact pos_of_mul_pos_right hpos hR
  have hnorm : ∑ i, (u i / s)^2 = 1 := by
    simp_rw [div_pow, ← sum_div]
    rw [← hss, div_self (by positivity)]
  have hsupport := hu (fun i => u i / s) hnorm
  simp_rw [← mul_div_assoc, ← sum_div, ← hfc, abs_div, abs_of_pos hs, ← sum_div] at hsupport
  exact (not_lt_of_ge ((le_div_iff₀ hs).mp hsupport)) (hlt.trans_le hbound)
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Cube
section SourceMatrix82Norm
namespace Bounty.Regular82.Matrix82
open Finset
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radial [Nonempty ι] (x : ι → ℝ) :
    ∃ r : ℝ, ∃ u : ι → ℝ, (∑ i, (u i)^2) = 1 ∧ x = fun i => r * u i := by
  classical
  let r := Real.sqrt (∑ i, (x i)^2)
  have h : r^2 = ∑ i, (x i)^2 := Real.sq_sqrt (by positivity)
  by_cases hr : r = 0
  · let i₀ : ι := Classical.arbitrary ι
    refine ⟨0, fun i => if i = i₀ then 1 else 0, ?_, ?_⟩
    · simp
    ext i
    have hz := coord_sq x i
    dsimp
    nlinarith
  · refine ⟨r, fun i => r⁻¹ * x i, ?_, ?_⟩
    · rw [scale_sq, ← h, inv_pow, inv_mul_cancel₀ (by positivity)]
    · ext i
      exact (mul_inv_cancel_left₀ hr _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem form_sq_scale (Z : ι → κ → ℤ) (S : Finset κ)
    (r : ℝ) (u : ι → ℝ) :
    ∑ j ∈ S, (form Z (fun i => r * u i) j)^2 = r^2 * ∑ j ∈ S, (form Z u j)^2 := by
  simp only [form_scale, mul_pow, mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_homogeneous (Z : ι → κ → ℤ) (S : Finset κ) {A : ℝ}
    (hu : ∀ u : ι → ℝ, ∑ i, (u i)^2 = 1 → ∑ j ∈ S, (form Z u j)^2 ≤ A)
    (x : ι → ℝ) : ∑ j ∈ S, (form Z x j)^2 ≤ A * ∑ i, (x i)^2 := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [form]
  | inr h =>
    obtain ⟨r,u,hn,rfl⟩ := radial x
    rw [form_sq_scale, scale_sq, hn, mul_one, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hu u hn) (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lower_homogeneous (Z : ι → κ → ℤ) {A : ℝ}
    (hann : ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1/2) → 1/64 ≤ ∑ i, (x i)^2 →
      A ≤ ∑ j, (td (form Z x j))^2)
    (x : ι → ℝ) : 16*A * ∑ i, (x i)^2 ≤ ∑ j, (form Z x j)^2 := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [form]
  | inr h =>
    obtain ⟨r,u,hn,rfl⟩ := radial x
    rw [form_sq_scale, scale_sq, hn, mul_one, mul_comm (16*A)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h (i : ι) : |1/4 * u i| ≤ 1/2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
      nlinarith [coord_sq u i, sq_abs (u i)]
    have h₁ := hann (fun i => 1/4 * u i) h (by rw [scale_sq, hn]; norm_num)
    have h₂ : A ≤ ∑ j, (form Z (fun i => 1/4*u i) j)^2 := by
      refine h₁.trans (sum_le_sum fun j _ => ?_)
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (td_nonneg _)]; exact td_abs _)
    rw [form_sq_scale] at h₂
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_annulus (Z : ι → κ → ℤ) {A : ℝ} (hA : 0 ≤ A)
    (hann : ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1/2) → 1/64 ≤ ∑ i, (x i)^2 →
      A ≤ ∑ j, (td (form Z x j))^2)
    (d : ι → ℝ) (hd : ∑ i, (d i)^2 ≤ (4*A)^2) :
    ∃ x : κ → ℝ, (∀ j, |x j| ≤ 1) ∧ ∀ i, ∑ j, (Z i j : ℝ) * x j = d i :=
  cube Z d (by positivity) hd (torus_support Z hann)
end
end Bounty.Regular82.Matrix82
end SourceMatrix82Norm
