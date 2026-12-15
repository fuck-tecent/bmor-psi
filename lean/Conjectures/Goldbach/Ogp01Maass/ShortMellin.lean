import Conjectures.Goldbach.Ogp01Maass.Part5Rankin

noncomputable section
namespace MaassReduction.Rankin
open scoped ContDiff Topology
open MeasureTheory Filter Finset

def zoom (M b : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (M*x-b)

lemma zoom_smooth {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiff ℝ n f) (M b : ℝ) (n : ℕ) :
    ContDiff ℝ n (zoom M b f) :=
  (hf n).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma zoom_support {M b : ℝ} (hm : 2 ≤ M) (hb : 0 ≤ b) (hu : b ≤ M) :
    Function.support (zoom M b cut) ⊆ Set.Icc (-1) 2 := by
  intro x hx
  obtain ⟨hl,hr⟩ := cut_support (show M*x-b ∈ Function.support cut from hx)
  constructor <;> nlinarith

lemma iter_linear (j : ℕ) {f g : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hg : ∀ n : ℕ, ContDiff ℝ n g) (b : ℝ) :
    mellinD^[j] (fun x => f x - b*g x) =
    fun x => mellinD^[j] f x - b*mellinD^[j] g x := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    have he : mellinD (fun x => f x - b*g x) = fun x => mellinD f x - b*mellinD g x := by
      funext x
      have h := (((hf 1).differentiable (by simp) x).hasDerivAt.sub
        (((hg 1).differentiable (by simp) x).hasDerivAt.const_mul b)).deriv
      unfold mellinD
      change deriv (fun y => f y - b*g y) x = _ at h
      rw [h]
      ring
    simp only [Function.iterate_succ_apply,he]
    exact ih (fun n => mellinD_contDiff_finite n (by simpa using hf (n+1)))
      (fun n => mellinD_contDiff_finite n (by simpa using hg (n+1)))

lemma iter_bound (j : ℕ) {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hs : Function.support f ⊆ Set.Icc (-1) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ M b : ℝ, 2 ≤ M → 0 ≤ b → b ≤ M → ∀ x : ℝ,
      ‖mellinD^[j] (zoom M b f) x‖ ≤ C * M^j := by
  induction j generalizing f with
  | zero =>
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-1:ℝ) 2) ((hf 0).continuous.continuousOn)
    refine ⟨|C|+1,by positivity,fun M b _ _ _ x => ?_⟩
    rw [pow_zero,mul_one,Function.iterate_zero_apply,zoom]
    by_cases h : f (M*x-b) = 0
    · rw [h,norm_zero]; positivity
    exact (hC _ (hs h)).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  | succ j ih =>
    have hd : ∀ n : ℕ, ContDiff ℝ n (deriv f) :=
      fun n => ContDiff.deriv' (by simpa using hf (n+1))
    have hm : ∀ n : ℕ, ContDiff ℝ n (mellinD f) :=
      fun n => mellinD_contDiff_finite n (by simpa using hf (n+1))
    obtain ⟨C,hC,h₁⟩ := ih hm (mellinD_support_Icc hs)
    obtain ⟨D,hD,h₂⟩ := ih hd (support_deriv_subset.trans (closure_minimal hs isClosed_Icc))
    refine ⟨C+D,by positivity,fun M b hM hb hu x => ?_⟩
    have he : mellinD (zoom M b f) =
        fun y => zoom M b (mellinD f) y - b * zoom M b (deriv f) y := by
      funext y
      have h : HasDerivAt (fun z : ℝ => M*z-b) M y := by
        simpa using (((hasDerivAt_id' y).const_mul M).sub_const b)
      have h' : HasDerivAt (zoom M b f) (deriv f (M*y-b) * M) y :=
        (((hf 1).differentiable (by simp) _).hasDerivAt.comp y h)
      rw [mellinD,h'.deriv]
      unfold zoom mellinD
      ring
    rw [Function.iterate_succ_apply,he,iter_linear j (zoom_smooth hm M b) (zoom_smooth hd M b)]
    have hM0 : 0 < M := by linarith
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Real.norm_of_nonneg hb,pow_succ]
    have hh := mul_le_mul hu (h₂ M b hM hb hu x) (norm_nonneg _) hM0.le
    have h' := (h₁ M b hM hb hu x).trans
      (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ M))
    linarith only [h',hh]


open Set in
lemma uniform_transform :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → ℝ, Continuous f →
      Function.support f ⊆ Set.Icc (-1) 2 → ∀ T : ℝ, 0 < T → (∀ x, ‖f x‖ ≤ T) →
      ∀ s : ℂ, s.re ∈ Set.Icc (3/4:ℝ) 2 →
      ‖mellin (fun u => (f u : ℂ)) s‖ ≤ K * T := by
  let g := fun u : ℝ => cut (u/2)
  have hc : Continuous g := (cut_smooth 0).continuous.comp (continuous_id.div_const 2)
  have hgs : Function.support g ⊆ Set.Icc (-2) 4 := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := cut_support (show x/2 ∈ Function.support cut from hx)
    constructor <;> linarith
  let L : ℝ → ℝ := fun u => ‖(u : ℂ) ^ (((3/4:ℝ) : ℂ) - 1) * (g u : ℂ)‖
  let H : ℝ → ℝ := fun u => ‖(u : ℂ) ^ (((2:ℝ) : ℂ) - 1) * (g u : ℂ)‖
  have hL : IntegrableOn L (Ioi 0) := (compact_mellin_regular g hc _ _ hgs ((3/4:ℝ):ℂ) (by norm_num)).1.norm
  have hH : IntegrableOn H (Ioi 0) := (compact_mellin_regular g hc _ _ hgs ((2:ℝ):ℂ) (by norm_num)).1.norm
  let C := ∫ u in Ioi (0 : ℝ), L u + H u
  have hC : 0 ≤ C := integral_nonneg (fun u => add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨C+1,by positivity,fun f hf hs T hT h s hsl => ?_⟩
  have hr : 0 < s.re := by linarith [hsl.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith) hT.le)
  unfold C mellin
  simp only [smul_eq_mul]
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (compact_mellin_regular f hf _ _ hs s hr).1.norm ((hL.add hH).mul_const T) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hp : 0 < u := hu
  by_cases he : f u = 0
  · simp only [he,Complex.ofReal_zero,mul_zero,norm_zero]
    exact mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hT.le
  have hg : g u = 1 := cut_one (by positivity) (by linarith [(hs he).2])
  simp only [L,H,hg,norm_one,mul_one,norm_mul,Complex.norm_real,
    Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.sub_re,Complex.ofReal_re,Complex.one_re]
  refine mul_le_mul ?_ (h u) (norm_nonneg _) (by positivity)
  rcases le_total u 1 with h1|h1
  · exact (Real.rpow_le_rpow_of_exponent_ge hp h1 (sub_le_sub_right hsl.1 1)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le h1 (sub_le_sub_right hsl.2 1)).trans
      (le_add_of_nonneg_left (by positivity))

lemma zoom_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M b : ℝ, 2 ≤ M → 0 ≤ b → b ≤ M →
    ∀ s : ℂ, s.re ∈ Set.Icc (3/4:ℝ) 2 →
      ‖mellin (fun u => (zoom M b cut u : ℂ)) s‖ ≤ C * M^k * (1 + |s.im|)⁻¹ ^ k := by
  obtain ⟨K,hK,h⟩ := uniform_transform
  obtain ⟨A,hA,ha⟩ := iter_bound 0 cut_smooth cut_support
  obtain ⟨B,hB,hb⟩ := iter_bound k cut_smooth cut_support
  refine ⟨2^k * (K*A+K*B),by positivity,fun M b hm hl hu s hsl => ?_⟩
  let f := zoom M b cut
  have hf := zoom_smooth cut_smooth M b k
  have hs := zoom_support hm hl hu
  have hm' : 1 ≤ M := by linarith
  have hm0 : 0 < M := by linarith
  have h0 := h f hf.continuous hs A hA (by simpa using ha M b hm hl hu) s hsl
  obtain ⟨hd,ht⟩ := mellinD_iterate_regular_finite 0 k f (by simpa using hf) _ _ hs
  have hnorm := h _ hd.continuous ht (B*M^k) (by positivity) (hb M b hm hl hu) s hsl
  rw [mellinD_iterate_transform_finite k f hf _ _ hs s (by linarith [hsl.1]),norm_mul,norm_pow] at hnorm
  have him : |s.im| ≤ ‖1 + s‖ := by simpa using Complex.abs_im_le_norm (1+s)
  have hpower : |s.im|^k * ‖mellin (fun u => (f u : ℂ)) s‖ ≤ K*(B*M^k) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) him k) (norm_nonneg _)).trans hnorm
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hsmall : |s.im| ≤ 1
  · have h1 := mul_le_mul h0 (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |s.im| ≤ 2) k)
      (by positivity) (by positivity)
    refine h1.trans ?_
    rw [mul_comm (K*A)]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ K*B))
      (by positivity)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm'))
  · refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |s.im| ≤ 2*|s.im|) k)
      (norm_nonneg _)).trans ?_
    rw [mul_pow]
    change ‖mellin (fun u => (f u : ℂ)) s‖ * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hpower (by positivity : (0:ℝ) ≤ 2^k),
      show 0 ≤ (2:ℝ)^k * (K*A) * M^k by positivity]

lemma inversion_window (cut : ℝ → ℝ) (hc : ContDiff ℝ 2 cut)
    (hsupp : Function.support cut ⊆ Set.Icc (-1) 2) (hz : ∀ x, 2 ≤ x → cut x = 0)
    (b : ℕ → ℂ) (hs : LSeriesSummable b 2) {X : ℝ} (hX : 0 < X) :
    ∑ n ∈ Icc 1 ⌊2*X⌋₊, b n * (cut (n/X) : ℂ) =
      verticalMellin 2 (fun s => mellin (fun y => (cut y:ℂ)) s * (X:ℂ)^s * LSeries b s) := by
  let u := fun n : ℕ => ((n+1:ℕ):ℝ) / X
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  have hn : Summable (fun n => ‖b (n+1)‖ * Real.rpow (u n) (-2)) := by
    have h : Summable (LSeries.term b 2) := hs
    refine (((summable_nat_add_iff 1).mpr h.norm).mul_right (X^(2:ℝ))).congr fun n => ?_
    simp only [u,LSeries.norm_term_eq, Nat.succ_ne_zero, ↓reduceIte, Complex.re_ofNat,
      Real.rpow_eq_pow, Real.rpow_neg (by positivity : 0 ≤ ((n+1:ℕ):ℝ) / X),
      Real.div_rpow (by positivity : 0 ≤ ((n+1:ℕ):ℝ)) hX.le,inv_div]
    ring
  have hv := finite_mellin_inversion_hasSum cut hc (-1) 2 hsupp 2
    (by norm_num) u (fun n => b (n+1)) hu hn
  rw [icc_sum, ← tsum_eq_sum (L := SummationFilter.unconditional ℕ) (f := fun n => b (n+1) * (cut (u n) : ℂ))
    (s := range ⌊2*X⌋₊) (by
      intro n hn
      have hh : 2 ≤ u n := by
        rw [show u n = _ from rfl, le_div_iff₀ hX, Nat.cast_add,Nat.cast_one]
        exact (Nat.lt_floor_add_one (2*X)).le.trans (by gcongr; simpa using hn)
      simp [hz _ hh]), hv.tsum_eq]
  unfold verticalMellin
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  let s := line 2 t
  have hs' : Summable (LSeries.term b s) := by
    apply Summable.of_norm
    have h : Summable (LSeries.term b 2) := hs
    exact h.norm.congr (fun n => by simp [LSeries.norm_term_eq,s,line])
  change (∑' n, b (n+1) * mellin (fun y => (cut y:ℂ)) s * (u n : ℂ)^(-s)) = mellin (fun y => (cut y:ℂ)) s * (X:ℂ)^s * ∑' n, LSeries.term b s n
  rw [hs'.tsum_eq_zero_add,LSeries.term_zero,zero_add,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  dsimp only [u]
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) hX.le,
    Complex.ofReal_natCast,Complex.cpow_neg,Complex.cpow_neg,div_inv_eq_mul]
  ring

set_option maxHeartbeats 800000 in
lemma window_shift (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ M v : ℝ, 2 ≤ M → 0 ≤ v → v ≤ M →
    ∀ (b : ℕ → ℂ) (C : ℝ), 0 < C → LSeriesSummable b 2 →
      Regular b C k → ∀ X : ℝ, 1 ≤ X →
      ‖∑ n ∈ Icc 1 ⌊2*X⌋₊, b n * (zoom M v cut (n/X) : ℂ)‖ ≤ K * M^(k+2) * C * X^(3/4:ℝ) := by
  obtain ⟨A,hA,ha⟩ := zoom_decay (k+2)
  let c := (2 * (Real.pi : ℂ))⁻¹
  let T := ∫ t, decay t
  have hT : 0 ≤ T := integral_nonneg (fun t => sq_nonneg _)
  refine ⟨‖c‖ * A * T + 1,by positivity,?_⟩
  intro m v hM hv hvm
  have hm0 : 0 < m := by linarith
  let M := A*m^(k+2)
  have hM0 : 0 < M := by unfold M; positivity
  have hm := ha m v hM hv hvm
  let w := zoom m v cut
  have hw := zoom_smooth cut_smooth m v
  have hsupp := zoom_support hM hv hvm
  let tr := mellin (fun y => (w y:ℂ))
  rintro b C hC hb ⟨F,hF,hd,hbnd⟩ X hX
  have hX' : 0 < X := zero_lt_one.trans_le hX
  let G := fun s : ℂ => tr s * (X:ℂ)^s * F s
  have hg (s : ℂ) (hs : s.re ∈ Set.Icc (3/4:ℝ) 2) : DifferentiableAt ℂ G s := by
    have h := (compact_mellin_regular w (hw 0).continuous (-1) 2
      hsupp s (by linarith [hs.1])).2
    exact (h.mul (differentiableAt_id.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hX'.ne')))).mul (hd s hs.1 hs.2)
  have bound (x : ℝ) (hx : x ∈ Set.Icc (3/4:ℝ) 2) (t : ℝ) :
      ‖G (line x t)‖ ≤ M * C * X^x * decay t := by
    have ha := hm (line x t) (by simpa [line] using hx)
    have hf := hbnd (line x t) (by simpa [line] using hx.1) (by simpa [line] using hx.2)
    have ht : (line x t).im = t := by simp [line]
    rw [ht] at ha hf
    unfold G tr w
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX',
      show (line x t).re = x by simp [line]]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) hf
      (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold decay M
    rw [pow_add (1 + |t|)⁻¹,inv_pow]
    have ht0 : 0 < 1 + |t| := by positivity
    field_simp
  have hi (x : ℝ) (hx : x ∈ Set.Icc (3/4:ℝ) 2) : Integrable (fun t => G (line x t)) := by
    apply integrable_of_uniform_vertical_decay G x (M*C*X^x) _ (bound x hx)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hg _ (by simpa [line] using hx : (line x t).re ∈ Set.Icc (3/4:ℝ) 2)).continuousAt.comp
      (by unfold line; fun_prop : ContinuousAt (line x) t)
  have hl : (3/4:ℝ) ∈ Set.Icc (3/4:ℝ) 2 := by constructor <;> norm_num
  have hr : (2:ℝ) ∈ Set.Icc (3/4:ℝ) 2 := by constructor <;> norm_num
  have he := verticalMellin_eq_of_uniform_decay G (3/4) 2 (M*C*X^(2:ℝ)) (by norm_num)
    hg (hi _ hl) (hi _ hr) (fun x hx t => (bound x hx t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX hx.2) (by positivity)) (sq_nonneg _)))
  have hv : (∑ n ∈ Icc 1 ⌊2*X⌋₊, b n * (w (n/X) : ℂ)) = verticalMellin 2 G := by
    have hw0 (x : ℝ) (hx : 2 ≤ x) : w x = 0 := cut_zero (by nlinarith : 2 ≤ m*x-v)
    rw [inversion_window w (hw 2) hsupp hw0 b hb hX']
    unfold verticalMellin
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => by
      simp only [G,tr,hF (line 2 t) (by norm_num [line])])
  rw [hv,← he,verticalMellin,norm_mul]
  have hint := (norm_integral_le_integral_norm (fun t => G (line (3/4) t))).trans
    (integral_mono (hi _ hl).norm (int_decay.const_mul (M*C*X^(3/4:ℝ))) (bound _ hl))
  rw [integral_const_mul] at hint
  refine (mul_le_mul_of_nonneg_left hint (norm_nonneg c)).trans ?_
  change ‖c‖ * (M*C*X^(3/4:ℝ)*T) ≤ _
  unfold M
  nlinarith only [show 0 ≤ m^(k+2) * C * X^(3/4:ℝ) by positivity]


end MaassReduction.Rankin
end
