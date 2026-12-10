import Mathlib

namespace AlpogeWangSingletonReflectionAux

open scoped BigOperators
noncomputable section

section ElementaryAnalytic

lemma cosh_le_exp_sq_div_two (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    have hsinh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sinh t := by
      intro t ht
      rw [Real.sinh_eq]
      have h1 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hk_mono : MonotoneOn (fun t : ℝ => t * Real.cosh t - Real.sinh t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh |>.continuousOn
      · exact ((differentiable_id.mul Real.differentiable_cosh).sub
          Real.differentiable_sinh).differentiableOn
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        have hd : HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y) (t * Real.sinh t) t := by
          have h1 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)
          have h2 := h1.sub (Real.hasDerivAt_sinh t)
          convert h2 using 1
          ring
        rw [hd.deriv]
        exact mul_nonneg ht0 (hsinh_nonneg t ht0)
    have hh_anti : AntitoneOn (fun t : ℝ => Real.exp (-(t ^ 2 / 2)) * Real.cosh t) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact ((Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).mul
          Real.continuous_cosh).continuousOn
      · exact (((Real.differentiable_exp.comp ((differentiable_pow 2).div_const 2).neg).mul
          Real.differentiable_cosh)).differentiableOn
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        have hpow : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-t) t := by
          have h1 := ((hasDerivAt_pow 2 t).div_const 2).neg
          convert h1 using 1
          ring
        have hd : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)) * Real.cosh y)
            (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
          have h2 := hpow.exp.mul (Real.hasDerivAt_cosh t)
          convert h2 using 1
          ring
        rw [hd.deriv]
        have h0mem : (0 : ℝ) ∈ Set.Ici 0 := Set.self_mem_Ici
        have hk0 : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 ≤ t * Real.cosh t - Real.sinh t :=
          hk_mono h0mem ht0 ht0
        simp only [zero_mul, Real.sinh_zero, sub_zero] at hk0
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
    have h0mem : (0 : ℝ) ∈ Set.Ici 0 := Set.self_mem_Ici
    have hle : Real.exp (-(x ^ 2 / 2)) * Real.cosh x ≤ 1 := by
      have h := hh_anti h0mem hx hx
      simpa using h
    have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
    calc Real.cosh x = Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (x ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
      _ = Real.exp (x ^ 2 / 2) := mul_one _
  rw [← Real.cosh_eq]
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have h := hnonneg (-u) (by linarith)
    rwa [Real.cosh_neg, neg_sq] at h

lemma avg_two_exp_le {x y B : ℝ} (hxy : |x - y| ≤ B) (t : ℝ) :
    (Real.exp (t * x) + Real.exp (t * y)) / 2 ≤
      Real.exp (t * ((x + y) / 2) + t ^ 2 * B ^ 2 / 8) := by
  let m := (x + y) / 2
  let d := (x - y) / 2
  have hx : t * x = t * m + t * d := by dsimp [m, d]; ring
  have hy : t * y = t * m + -(t * d) := by dsimp [m, d]; ring
  rw [hx, hy, Real.exp_add, Real.exp_add]
  have hfac : (Real.exp (t * m) * Real.exp (t * d) +
      Real.exp (t * m) * Real.exp (-(t * d))) / 2 =
      Real.exp (t * m) * ((Real.exp (t * d) + Real.exp (-(t * d))) / 2) := by ring
  rw [hfac, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  refine le_trans (cosh_le_exp_sq_div_two (t * d)) ?_
  apply Real.exp_le_exp.mpr
  have hd_sq : d ^ 2 ≤ B ^ 2 / 4 := by
    have h1 : |x - y| ^ 2 ≤ B ^ 2 := by
      have hB : 0 ≤ B := le_trans (abs_nonneg _) hxy
      nlinarith [abs_nonneg (x - y)]
    rw [sq_abs] at h1
    dsimp [d]
    linarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

lemma norm_exp_mul_I_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  have hsplit : Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I) =
      Complex.exp ((θ₂ : ℂ) * Complex.I) * (Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hsplit, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let φ := θ₁ - θ₂
  have hnorm_sq : ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |φ| ^ 2 := by
    rw [Complex.exp_mul_I, Complex.norm_eq_sqrt_sq_add_sq]
    have hre : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).re = Real.cos φ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).im = Real.sin φ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [hre, him, Real.sq_sqrt (by positivity)]
    have htrig : (Real.cos φ - 1) ^ 2 + Real.sin φ ^ 2 = (2 * Real.sin (φ / 2)) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq φ
      have h2 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have hc := Real.cos_two_mul (φ / 2)
        have hsc := Real.sin_sq_add_cos_sq (φ / 2)
        have h2p : 2 * (φ / 2) = φ := by ring
        rw [h2p] at hc
        linarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (φ / 2)| ≤ |φ / 2| := Real.abs_sin_le_abs
    have hsin2 : |2 * Real.sin (φ / 2)| ≤ |φ| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
      linarith
    rw [← sq_abs (2 * Real.sin (φ / 2))]
    nlinarith [abs_nonneg (2 * Real.sin (φ / 2)), abs_nonneg φ]
  nlinarith [norm_nonneg (Complex.exp ((φ : ℂ) * Complex.I) - 1), abs_nonneg φ]

lemma exp_neg_16_bound (N : ℕ) (hN : 4 ≤ N) :
    Real.exp (-16 * (1 + Real.log (N : ℝ))) ≤ (1 / 2 : ℝ) ^ 16 * ((N : ℝ)⁻¹) ^ 16 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hexp_eq : Real.exp (-16 * (1 + Real.log (N : ℝ))) =
      (Real.exp (-1)) ^ 16 * ((N : ℝ)⁻¹) ^ 16 := by
    have h1 : Real.exp (-16 * (1 + Real.log (N : ℝ))) =
        Real.exp ((16 : ℕ) * (-1 : ℝ)) * Real.exp ((16 : ℕ) * (-Real.log (N : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_neg (Real.log (N : ℝ)), Real.exp_log hNpos]
  rw [hexp_eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (Real.exp_nonneg _)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h2

end ElementaryAnalytic

section FiniteHypercube

def avg {M : ℕ} (f : (Fin M → Bool) → ℝ) : ℝ :=
  (∑ ω : Fin M → Bool, f ω) / (2 : ℝ) ^ M

lemma card_fin_bool (M : ℕ) : (Fintype.card (Fin M → Bool) : ℝ) = (2 : ℝ) ^ M := by
  simp

lemma avg_const {M : ℕ} (c : ℝ) : avg (M := M) (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fin_bool]
  have hpos : (2 : ℝ) ^ M ≠ 0 := by positivity
  field_simp

lemma avg_add {M : ℕ} (f g : (Fin M → Bool) → ℝ) :
    avg (fun ω => f ω + g ω) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

lemma avg_sub {M : ℕ} (f g : (Fin M → Bool) → ℝ) :
    avg (fun ω => f ω - g ω) = avg f - avg g := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

lemma avg_neg {M : ℕ} (f : (Fin M → Bool) → ℝ) :
    avg (fun ω => -f ω) = -avg f := by
  unfold avg
  rw [Finset.sum_neg_distrib, neg_div]

lemma avg_const_mul {M : ℕ} (c : ℝ) (f : (Fin M → Bool) → ℝ) :
    avg (fun ω => c * f ω) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_mul_const {M : ℕ} (f : (Fin M → Bool) → ℝ) (c : ℝ) :
    avg (fun ω => f ω * c) = avg f * c := by
  unfold avg
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

lemma avg_finset_sum {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin M → Bool) → ℝ) :
    avg (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

lemma avg_mono {M : ℕ} {f g : (Fin M → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ω _ => h ω)) (by positivity)

lemma abs_avg_le {M : ℕ} (f : (Fin M → Bool) → ℝ) :
    |avg f| ≤ avg (fun ω => |f ω|) := by
  unfold avg
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma avg_succ {M : ℕ} (f : (Fin (M + 1) → Bool) → ℝ) :
    avg f = (avg (fun ω => f (Fin.cons false ω)) + avg (fun ω => f (Fin.cons true ω))) / 2 := by
  unfold avg
  have heq : ∑ ω : Fin (M + 1) → Bool, f ω =
      ∑ p : Bool × (Fin M → Bool), f (Fin.cons p.1 p.2) := by
    symm
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (M + 1) => Bool))
      (fun p => f (Fin.cons p.1 p.2)) f (fun p => rfl)
  rw [heq, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  ring

lemma avg_coord {M : ℕ} (i : Fin M) (g : Bool → ℝ) :
    avg (fun ω : Fin M → Bool => g (ω i)) = (g false + g true) / 2 := by
  induction M with
  | zero => exact Fin.elim0 i
  | succ M ih =>
    rw [avg_succ]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero, avg_const]
    · intro j
      simp only [Fin.cons_succ]
      rw [ih j]
      ring

lemma avg_coord_mul_coord {M : ℕ} {i j : Fin M} (hij : i ≠ j) (g₁ g₂ : Bool → ℝ) :
    avg (fun ω : Fin M → Bool => g₁ (ω i) * g₂ (ω j)) =
      avg (fun ω : Fin M → Bool => g₁ (ω i)) * avg (fun ω : Fin M → Bool => g₂ (ω j)) := by
  induction M with
  | zero => exact Fin.elim0 i
  | succ M ih =>
    rw [avg_coord, avg_coord, avg_succ]
    revert hij
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro j' _
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [avg_const_mul, avg_const_mul, avg_coord]
        ring
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [avg_mul_const, avg_mul_const, avg_coord]
        ring
      · intro j' hij
        have hij' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
        simp only [Fin.cons_succ]
        rw [ih hij', avg_coord, avg_coord]
        ring

def HasBoundedDiff {M : ℕ} (f : (Fin M → Bool) → ℝ) (B : ℝ) : Prop :=
  ∀ (ω : Fin M → Bool) (i : Fin M), |f ω - f (Function.update ω i (!ω i))| ≤ B

lemma fin_cons_update_succ {M : ℕ} (b : Bool) (ω : Fin M → Bool) (i : Fin M) (v : Bool) :
    (Fin.cons b (Function.update ω i v) : Fin (M + 1) → Bool) =
      Function.update (Fin.cons b ω : Fin (M + 1) → Bool) i.succ v := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [Function.update, (Fin.succ_ne_zero i).symm]
  · intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update, hj]

lemma fin_cons_update_zero {M : ℕ} (b : Bool) (ω : Fin M → Bool) (v : Bool) :
    (Fin.cons v ω : Fin (M + 1) → Bool) =
      Function.update (Fin.cons b ω : Fin (M + 1) → Bool) 0 v := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro j
    simp [Function.update]

lemma avg_exp_sub_avg_le {M : ℕ} {f : (Fin M → Bool) → ℝ} {B : ℝ}
    (hf : HasBoundedDiff f B) (t : ℝ) :
    avg (fun ω => Real.exp (t * (f ω - avg f))) ≤ Real.exp ((M : ℝ) * t ^ 2 * B ^ 2 / 8) := by
  induction M with
  | zero =>
    have hconst : ∀ ω : Fin 0 → Bool, f ω = avg f := by
      intro ω
      have huniq : ∀ ω' : Fin 0 → Bool, ω' = ω := fun ω' => Subsingleton.elim _ _
      have hfeq : f = fun _ => f ω := funext (fun ω' => congrArg f (huniq ω'))
      conv_rhs => rw [hfeq, avg_const]
    have h1 : (fun ω : Fin 0 → Bool => Real.exp (t * (f ω - avg f))) = fun _ => 1 := by
      ext ω
      rw [hconst ω, sub_self, mul_zero, Real.exp_zero]
    rw [h1, avg_const]
    simp
  | succ M ih =>
    let f₀ : (Fin M → Bool) → ℝ := fun ω => f (Fin.cons false ω)
    let f₁ : (Fin M → Bool) → ℝ := fun ω => f (Fin.cons true ω)
    have hf₀ : HasBoundedDiff f₀ B := by
      intro ω i
      dsimp [f₀]
      have hupd := fin_cons_update_succ false ω i (!ω i)
      have h0 := hf (Fin.cons false ω) i.succ
      simpa [Fin.cons_succ, hupd] using h0
    have hf₁ : HasBoundedDiff f₁ B := by
      intro ω i
      dsimp [f₁]
      have hupd := fin_cons_update_succ true ω i (!ω i)
      have h1 := hf (Fin.cons true ω) i.succ
      simpa [Fin.cons_succ, hupd] using h1
    have havg : avg f = (avg f₀ + avg f₁) / 2 := avg_succ f
    have hdiff_μ : |avg f₀ - avg f₁| ≤ B := by
      rw [← avg_sub]
      refine le_trans (abs_avg_le _) ?_
      refine le_trans (avg_mono (g := fun _ => B) ?_) (by rw [avg_const])
      intro ω
      dsimp [f₀, f₁]
      have hupd : (Fin.cons true ω : Fin (M + 1) → Bool) =
          Function.update (Fin.cons false ω : Fin (M + 1) → Bool) 0
            (!(Fin.cons false ω : Fin (M + 1) → Bool) 0) := by
        rw [Fin.cons_zero]
        exact fin_cons_update_zero false ω true
      rw [hupd]
      exact hf (Fin.cons false ω : Fin (M + 1) → Bool) 0
    have hstep0 : avg (fun ω => Real.exp (t * (f₀ ω - avg f))) ≤
        Real.exp (t * (avg f₀ - avg f)) * Real.exp ((M : ℝ) * t ^ 2 * B ^ 2 / 8) := by
      have hrew : (fun ω => Real.exp (t * (f₀ ω - avg f))) =
          fun ω => Real.exp (t * (avg f₀ - avg f)) * Real.exp (t * (f₀ ω - avg f₀)) := by
        ext ω
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrew, avg_const_mul]
      exact mul_le_mul_of_nonneg_left (ih hf₀) (Real.exp_nonneg _)
    have hstep1 : avg (fun ω => Real.exp (t * (f₁ ω - avg f))) ≤
        Real.exp (t * (avg f₁ - avg f)) * Real.exp ((M : ℝ) * t ^ 2 * B ^ 2 / 8) := by
      have hrew : (fun ω => Real.exp (t * (f₁ ω - avg f))) =
          fun ω => Real.exp (t * (avg f₁ - avg f)) * Real.exp (t * (f₁ ω - avg f₁)) := by
        ext ω
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrew, avg_const_mul]
      exact mul_le_mul_of_nonneg_left (ih hf₁) (Real.exp_nonneg _)
    rw [avg_succ]
    calc (avg (fun ω => Real.exp (t * (f₀ ω - avg f))) +
            avg (fun ω => Real.exp (t * (f₁ ω - avg f)))) / 2
        ≤ ((Real.exp (t * (avg f₀ - avg f)) + Real.exp (t * (avg f₁ - avg f))) / 2) *
            Real.exp ((M : ℝ) * t ^ 2 * B ^ 2 / 8) := by
          linarith
      _ ≤ Real.exp (t * (((avg f₀ - avg f) + (avg f₁ - avg f)) / 2) + t ^ 2 * B ^ 2 / 8) *
            Real.exp ((M : ℝ) * t ^ 2 * B ^ 2 / 8) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          apply avg_two_exp_le
          have hsub : (avg f₀ - avg f) - (avg f₁ - avg f) = avg f₀ - avg f₁ := by ring
          rw [hsub]
          exact hdiff_μ
      _ = Real.exp (((M + 1 : ℕ) : ℝ) * t ^ 2 * B ^ 2 / 8) := by
          rw [← Real.exp_add]
          congr 1
          rw [havg]
          push_cast
          ring

lemma card_filter_sub_avg_ge_le {M : ℕ} {f : (Fin M → Bool) → ℝ} {B lam : ℝ}
    (hM : 1 ≤ M) (hB : 0 < B) (hlam : 0 ≤ lam) (hf : HasBoundedDiff f B) :
    ((Finset.univ.filter (fun ω : Fin M → Bool => lam ≤ f ω - avg f)).card : ℝ) / (2 : ℝ) ^ M ≤
      Real.exp (-2 * lam ^ 2 / ((M : ℝ) * B ^ 2)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let t : ℝ := 4 * lam / ((M : ℝ) * B ^ 2)
  have ht : 0 ≤ t := by positivity
  have hmarkov : ((Finset.univ.filter (fun ω => lam ≤ f ω - avg f)).card : ℝ) / (2 : ℝ) ^ M *
      Real.exp (t * lam) ≤ avg (fun ω => Real.exp (t * (f ω - avg f))) := by
    have h1 : ((Finset.univ.filter (fun ω => lam ≤ f ω - avg f)).card : ℝ) * Real.exp (t * lam) =
        ∑ ω : Fin M → Bool, if lam ≤ f ω - avg f then Real.exp (t * lam) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [div_mul_eq_mul_div, h1]
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro ω _
    split_ifs with h
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
    · exact Real.exp_nonneg _
  have hcomb := le_trans hmarkov (avg_exp_sub_avg_le hf t)
  have hexp_pos : 0 < Real.exp (t * lam) := Real.exp_pos _
  have hdiv : ((Finset.univ.filter (fun ω => lam ≤ f ω - avg f)).card : ℝ) / (2 : ℝ) ^ M ≤
      Real.exp ((M : ℝ) * t ^ 2 * B ^ 2 / 8) / Real.exp (t * lam) :=
    (le_div_iff₀ hexp_pos).mpr hcomb
  refine le_trans hdiv ?_
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  dsimp [t]
  have hMB : (M : ℝ) * B ^ 2 ≠ 0 := by positivity
  field_simp [hMB]
  linarith

lemma card_filter_abs_sub_avg_ge_le {M : ℕ} {f : (Fin M → Bool) → ℝ} {B lam : ℝ}
    (hM : 1 ≤ M) (hB : 0 < B) (hlam : 0 ≤ lam) (hf : HasBoundedDiff f B) :
    ((Finset.univ.filter (fun ω : Fin M → Bool => lam ≤ |f ω - avg f|)).card : ℝ) / (2 : ℝ) ^ M ≤
      2 * Real.exp (-2 * lam ^ 2 / ((M : ℝ) * B ^ 2)) := by
  have hneg_bd : HasBoundedDiff (fun ω => -f ω) B := by
    intro ω i
    have h := hf ω i
    have heq : -f ω - -f (Function.update ω i (!ω i)) = -(f ω - f (Function.update ω i (!ω i))) := by
      ring
    rw [heq, abs_neg]
    exact h
  have hsub : Finset.univ.filter (fun ω : Fin M → Bool => lam ≤ |f ω - avg f|) ⊆
      Finset.univ.filter (fun ω => lam ≤ f ω - avg f) ∪
      Finset.univ.filter (fun ω => lam ≤ (-f ω) - avg (fun ω' => -f ω')) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    rw [avg_neg]
    rcases le_abs.mp hω with h1 | h2
    · left; exact h1
    · right; linarith
  have hcard : ((Finset.univ.filter (fun ω : Fin M → Bool => lam ≤ |f ω - avg f|)).card : ℝ) ≤
      ((Finset.univ.filter (fun ω => lam ≤ f ω - avg f)).card : ℝ) +
      ((Finset.univ.filter (fun ω => lam ≤ (-f ω) - avg (fun ω' => -f ω'))).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  calc ((Finset.univ.filter (fun ω => lam ≤ |f ω - avg f|)).card : ℝ) / (2 : ℝ) ^ M
      ≤ ((Finset.univ.filter (fun ω => lam ≤ f ω - avg f)).card : ℝ) / (2 : ℝ) ^ M +
        ((Finset.univ.filter (fun ω => lam ≤ (-f ω) - avg (fun ω' => -f ω'))).card : ℝ) / (2 : ℝ) ^ M := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hcard (le_of_lt hpos)
    _ ≤ Real.exp (-2 * lam ^ 2 / ((M : ℝ) * B ^ 2)) +
        Real.exp (-2 * lam ^ 2 / ((M : ℝ) * B ^ 2)) := by
        exact add_le_add (card_filter_sub_avg_ge_le hM hB hlam hf)
          (card_filter_sub_avg_ge_le hM hB hlam hneg_bd)
    _ = 2 * Real.exp (-2 * lam ^ 2 / ((M : ℝ) * B ^ 2)) := by ring

end FiniteHypercube

section ReflectedWeights

def weight (H : ℕ) (a : ℕ → ℝ) (ω : Fin (H - 1) → Bool) (n : ℕ) : ℝ :=
  if h1 : 1 ≤ n ∧ n < H then
    if ω ⟨n - 1, by omega⟩ then 2 * a n else 0
  else if h2 : H < n ∧ n < 2 * H then
    if ω ⟨2 * H - n - 1, by omega⟩ then 0 else 2 * a n
  else 0

lemma weight_zero_or_double (H : ℕ) (a : ℕ → ℝ) (ω : Fin (H - 1) → Bool) (n : ℕ) :
    weight H a ω n = 0 ∨ weight H a ω n = 2 * a n := by
  unfold weight
  split_ifs <;> simp

lemma weight_left {H : ℕ} {a : ℕ → ℝ} {ω : Fin (H - 1) → Bool} {n : ℕ}
    (h1 : 1 ≤ n ∧ n < H) :
    weight H a ω n = if ω ⟨n - 1, by omega⟩ then 2 * a n else 0 := by
  unfold weight
  simp only [h1, and_self, ↓reduceDIte]

lemma weight_right {H : ℕ} {a : ℕ → ℝ} {ω : Fin (H - 1) → Bool} {n : ℕ}
    (h2 : H < n ∧ n < 2 * H) :
    weight H a ω n = if ω ⟨2 * H - n - 1, by omega⟩ then 0 else 2 * a n := by
  unfold weight
  have h1 : ¬ (1 ≤ n ∧ n < H) := by omega
  simp only [h1, h2, and_self, ↓reduceDIte]

lemma weight_other {H : ℕ} {a : ℕ → ℝ} {ω : Fin (H - 1) → Bool} {n : ℕ}
    (h1 : ¬ (1 ≤ n ∧ n < H)) (h2 : ¬ (H < n ∧ n < 2 * H)) :
    weight H a ω n = 0 := by
  unfold weight
  simp only [h1, h2, ↓reduceDIte]

lemma weight_mul_refl_eq_zero (H : ℕ) (a : ℕ → ℝ) (ω : Fin (H - 1) → Bool) (n : ℕ) :
    weight H a ω n * weight H a ω (2 * H - n) = 0 := by
  by_cases h1 : 1 ≤ n ∧ n < H
  · have h3 : H < 2 * H - n ∧ 2 * H - n < 2 * H := by omega
    rw [weight_left h1, weight_right h3]
    have hidx : (⟨2 * H - (2 * H - n) - 1, by omega⟩ : Fin (H - 1)) = ⟨n - 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx]
    cases ω ⟨n - 1, by omega⟩ <;> simp
  · by_cases h2 : H < n ∧ n < 2 * H
    · have h3 : 1 ≤ 2 * H - n ∧ 2 * H - n < H := by omega
      rw [weight_right h2, weight_left h3]
      cases ω ⟨2 * H - n - 1, by omega⟩ <;> simp
    · rw [weight_other h1 h2, zero_mul]

lemma weight_bounds {H : ℕ} {a : ℕ → ℝ} (ha : ∀ n ∈ Finset.Icc 1 (2 * H - 1), 0 ≤ a n ∧ a n ≤ 1)
    (ω : Fin (H - 1) → Bool) {n : ℕ} (hn : n ∈ Finset.Icc 1 (2 * H - 1)) :
    0 ≤ weight H a ω n ∧ weight H a ω n ≤ 2 ∧ |weight H a ω n - a n| ≤ 1 := by
  have han := ha n hn
  rcases weight_zero_or_double H a ω n with h0 | h2
  · rw [h0]
    refine ⟨le_refl 0, by norm_num, ?_⟩
    rw [zero_sub, abs_neg, abs_of_nonneg han.1]
    exact han.2
  · rw [h2]
    refine ⟨by linarith, by linarith, ?_⟩
    have hsub : 2 * a n - a n = a n := by ring
    rw [hsub, abs_of_nonneg han.1]
    exact han.2

lemma avg_weight (H : ℕ) (a : ℕ → ℝ) (n : ℕ) (hn : n ∈ Finset.Icc 1 (2 * H - 1)) :
    avg (fun ω : Fin (H - 1) → Bool => weight H a ω n) = if n = H then 0 else a n := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn2 : n ≤ 2 * H - 1 := (Finset.mem_Icc.mp hn).2
  by_cases hH : n = H
  · subst hH
    have h0 : (fun ω : Fin (n - 1) → Bool => weight n a ω n) = fun _ => 0 := by
      ext ω; exact weight_other (by omega) (by omega)
    rw [h0, avg_const]
    simp
  · simp only [hH, ↓reduceIte]
    rcases lt_or_gt_of_ne hH with hlt | hgt
    · have h1 : 1 ≤ n ∧ n < H := ⟨hn1, hlt⟩
      have hfun : (fun ω : Fin (H - 1) → Bool => weight H a ω n) =
          fun ω => (fun b : Bool => if b then 2 * a n else 0) (ω ⟨n - 1, by omega⟩) := by
        ext ω; exact weight_left h1
      rw [hfun, avg_coord ⟨n - 1, by omega⟩ (fun b => if b then 2 * a n else 0)]
      simp
    · have h2 : H < n ∧ n < 2 * H := by omega
      have hfun : (fun ω : Fin (H - 1) → Bool => weight H a ω n) =
          fun ω => (fun b : Bool => if b then 0 else 2 * a n) (ω ⟨2 * H - n - 1, by omega⟩) := by
        ext ω; exact weight_right h2
      rw [hfun, avg_coord ⟨2 * H - n - 1, by omega⟩ (fun b => if b then 0 else 2 * a n)]
      simp

lemma weight_update_eq_of_ne (H : ℕ) (a : ℕ → ℝ) (ω : Fin (H - 1) → Bool) (i : Fin (H - 1))
    {n : ℕ} (hn1 : n ≠ i.1 + 1) (hn2 : n ≠ 2 * H - (i.1 + 1)) :
    weight H a ω n = weight H a (Function.update ω i (!ω i)) n := by
  by_cases h1 : 1 ≤ n ∧ n < H
  · rw [weight_left h1, weight_left h1]
    have hne : (⟨n - 1, by omega⟩ : Fin (H - 1)) ≠ i := by
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    rw [Function.update_of_ne hne]
  · by_cases h2 : H < n ∧ n < 2 * H
    · rw [weight_right h2, weight_right h2]
      have hne : (⟨2 * H - n - 1, by omega⟩ : Fin (H - 1)) ≠ i := by
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      rw [Function.update_of_ne hne]
    · rw [weight_other h1 h2, weight_other h1 h2]

def orb (H n : ℕ) : ℕ :=
  if n < H then n - 1 else 2 * H - n - 1

lemma orb_lt (H n : ℕ) (hn : n ∈ Finset.Icc 1 (2 * H - 1)) (hH : n ≠ H) :
    orb H n < H - 1 := by
  have := Finset.mem_Icc.mp hn
  unfold orb
  split_ifs <;> omega

lemma weight_as_coord (H : ℕ) (a : ℕ → ℝ) (n : ℕ)
    (hn : n ∈ Finset.Icc 1 (2 * H - 1)) (hH : n ≠ H) :
    ∃ g : Bool → ℝ, ∀ ω : Fin (H - 1) → Bool,
      weight H a ω n = g (ω ⟨orb H n, orb_lt H n hn hH⟩) := by
  have := Finset.mem_Icc.mp hn
  rcases lt_or_gt_of_ne hH with hlt | hgt
  · refine ⟨fun b => if b then 2 * a n else 0, fun ω => ?_⟩
    have h1 : 1 ≤ n ∧ n < H := ⟨this.1, hlt⟩
    rw [weight_left h1]
    have hidx : (⟨n - 1, by omega⟩ : Fin (H - 1)) = ⟨orb H n, orb_lt H n hn hH⟩ := by
      ext; dsimp [orb]; simp only [hlt, ↓reduceIte]
    rw [hidx]
  · refine ⟨fun b => if b then 0 else 2 * a n, fun ω => ?_⟩
    have h2 : H < n ∧ n < 2 * H := by omega
    rw [weight_right h2]
    have hnotlt : ¬ n < H := by omega
    have hidx : (⟨2 * H - n - 1, by omega⟩ : Fin (H - 1)) = ⟨orb H n, orb_lt H n hn hH⟩ := by
      ext; dsimp [orb]; simp only [hnotlt, ↓reduceIte]
    rw [hidx]

lemma avg_weight_mul_weight (H : ℕ) (a : ℕ → ℝ) {u v : ℕ}
    (hu : u ∈ Finset.Icc 1 (2 * H - 1)) (hv : v ∈ Finset.Icc 1 (2 * H - 1))
    (huH : u ≠ H) (hvH : v ≠ H) (huv : u ≠ v) (hsum : u + v ≠ 2 * H) :
    avg (fun ω : Fin (H - 1) → Bool => weight H a ω u * weight H a ω v) = a u * a v := by
  have horb_ne : (⟨orb H u, orb_lt H u hu huH⟩ : Fin (H - 1)) ≠
      ⟨orb H v, orb_lt H v hv hvH⟩ := by
    intro heq
    have hv' := congrArg Fin.val heq
    dsimp [orb] at hv'
    have hu_b := Finset.mem_Icc.mp hu
    have hv_b := Finset.mem_Icc.mp hv
    split_ifs at hv' <;> omega
  obtain ⟨gu, hgu⟩ := weight_as_coord H a u hu huH
  obtain ⟨gv, hgv⟩ := weight_as_coord H a v hv hvH
  have hfun : (fun ω : Fin (H - 1) → Bool => weight H a ω u * weight H a ω v) =
      fun ω => gu (ω ⟨orb H u, orb_lt H u hu huH⟩) * gv (ω ⟨orb H v, orb_lt H v hv hvH⟩) := by
    ext ω; rw [hgu ω, hgv ω]
  rw [hfun, avg_coord_mul_coord horb_ne]
  have h1 : avg (fun ω : Fin (H - 1) → Bool => gu (ω ⟨orb H u, orb_lt H u hu huH⟩)) = a u := by
    have : (fun ω : Fin (H - 1) → Bool => gu (ω ⟨orb H u, orb_lt H u hu huH⟩)) =
        fun ω => weight H a ω u := funext (fun ω => (hgu ω).symm)
    rw [this, avg_weight H a u hu]
    simp only [huH, ↓reduceIte]
  have h2 : avg (fun ω : Fin (H - 1) → Bool => gv (ω ⟨orb H v, orb_lt H v hv hvH⟩)) = a v := by
    have : (fun ω : Fin (H - 1) → Bool => gv (ω ⟨orb H v, orb_lt H v hv hvH⟩)) =
        fun ω => weight H a ω v := funext (fun ω => (hgv ω).symm)
    rw [this, avg_weight H a v hv]
    simp only [hvH, ↓reduceIte]
  rw [h1, h2]

end ReflectedWeights

section OneBody

def linSum (H : ℕ) (a w : ℕ → ℝ) (ω : Fin (H - 1) → Bool) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (2 * H - 1), (weight H a ω n - a n) * w n

lemma abs_avg_linSum_le {H : ℕ} (hH : 2 ≤ H) {a w : ℕ → ℝ}
    (ha : ∀ n ∈ Finset.Icc 1 (2 * H - 1), 0 ≤ a n ∧ a n ≤ 1)
    (hw : ∀ n, |w n| ≤ 1) :
    |avg (linSum H a w)| ≤ 1 := by
  unfold linSum
  rw [avg_finset_sum]
  have hHmem : H ∈ Finset.Icc 1 (2 * H - 1) := by
    rw [Finset.mem_Icc]; omega
  have hsum_eq : ∑ n ∈ Finset.Icc 1 (2 * H - 1),
      avg (fun ω : Fin (H - 1) → Bool => (weight H a ω n - a n) * w n) =
      (-a H) * w H := by
    rw [Finset.sum_eq_single H]
    · rw [avg_mul_const, avg_sub, avg_weight H a H hHmem]
      simp only [↓reduceIte, avg_const, zero_sub]
    · intro n hn hnH
      rw [avg_mul_const, avg_sub, avg_weight H a n hn]
      simp only [hnH, ↓reduceIte, avg_const, sub_self, zero_mul]
    · intro hnot; exact absurd hHmem hnot
  rw [hsum_eq, abs_mul, abs_neg]
  have haH := ha H hHmem
  rw [abs_of_nonneg haH.1]
  have hwH := hw H
  nlinarith [abs_nonneg (w H)]

lemma hasBoundedDiff_linSum {H : ℕ} (hH : 2 ≤ H) {a w : ℕ → ℝ}
    (ha : ∀ n ∈ Finset.Icc 1 (2 * H - 1), 0 ≤ a n ∧ a n ≤ 1)
    (hw : ∀ n, |w n| ≤ 1) :
    HasBoundedDiff (linSum H a w) 4 := by
  intro ω i
  let ω' := Function.update ω i (!ω i)
  let u₁ := i.1 + 1
  let u₂ := 2 * H - (i.1 + 1)
  have hu₁ : u₁ ∈ Finset.Icc 1 (2 * H - 1) := by
    rw [Finset.mem_Icc]; omega
  have hu₂ : u₂ ∈ Finset.Icc 1 (2 * H - 1) := by
    rw [Finset.mem_Icc]; omega
  have hsub : linSum H a w ω - linSum H a w ω' =
      ∑ n ∈ Finset.Icc 1 (2 * H - 1), (weight H a ω n - weight H a ω' n) * w n := by
    unfold linSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsub]
  have hpair : ∑ n ∈ Finset.Icc 1 (2 * H - 1), (weight H a ω n - weight H a ω' n) * w n =
      ∑ n ∈ ({u₁, u₂} : Finset ℕ), (weight H a ω n - weight H a ω' n) * w n := by
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> assumption
    · intro n _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have heq := weight_update_eq_of_ne H a ω i hnot.1 hnot.2
      simp [ω', heq]
  rw [hpair]
  have hterm : ∀ n ∈ ({u₁, u₂} : Finset ℕ),
      |(weight H a ω n - weight H a ω' n) * w n| ≤ 2 := by
    intro n hn
    have hmem : n ∈ Finset.Icc 1 (2 * H - 1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> assumption
    have hb1 := weight_bounds ha ω hmem
    have hb2 := weight_bounds ha ω' hmem
    rw [abs_mul]
    have hdiff : |weight H a ω n - weight H a ω' n| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hw_n := hw n
    nlinarith [abs_nonneg (weight H a ω n - weight H a ω' n), abs_nonneg (w n)]
  calc |∑ n ∈ ({u₁, u₂} : Finset ℕ), (weight H a ω n - weight H a ω' n) * w n|
      ≤ ∑ n ∈ ({u₁, u₂} : Finset ℕ), |(weight H a ω n - weight H a ω' n) * w n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ ({u₁, u₂} : Finset ℕ), (2 : ℝ) := Finset.sum_le_sum hterm
    _ = (({u₁, u₂} : Finset ℕ).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * 2 := by
        have hcard : ({u₁, u₂} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        have hcardR : (({u₁, u₂} : Finset ℕ).card : ℝ) ≤ 2 := by exact_mod_cast hcard
        linarith
    _ = 4 := by norm_num

def eFun (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma eFun_fract (n : ℕ) (α : ℝ) :
    eFun ((n : ℝ) * α) = eFun ((n : ℝ) * Int.fract α) := by
  unfold eFun
  have h1 : 2 * Real.pi * ((n : ℝ) * α) =
      2 * Real.pi * ((n : ℝ) * Int.fract α) + ((n : ℤ) * ⌊α⌋ : ℤ) * (2 * Real.pi) := by
    have hf : Int.fract α = α - (⌊α⌋ : ℝ) := rfl
    rw [hf]
    push_cast
    ring
  rw [h1]
  have h2 : (((2 * Real.pi * ((n : ℝ) * Int.fract α) +
      ((n : ℤ) * ⌊α⌋ : ℤ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * ((n : ℝ) * Int.fract α) : ℝ) : ℂ) * Complex.I +
      (((n : ℤ) * ⌊α⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma oneBody_grid_approx {N : ℕ} (hN : 4 ≤ N) {a b : ℕ → ℝ}
    (hba : ∀ n ∈ Finset.Icc 1 (N - 1), |b n - a n| ≤ 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (N - 1)) (α : ℝ) :
    ∃ j ∈ Finset.range (8 * N ^ 3),
      ‖(∑ n ∈ S, ((b n - a n : ℝ) : ℂ) * eFun ((n : ℝ) * α)) -
        (∑ n ∈ S, ((b n - a n : ℝ) : ℂ) * eFun ((n : ℝ) * ((j : ℝ) / ((8 * N ^ 3 : ℕ) : ℝ))))‖ ≤ 1 := by
  let G : ℕ := 8 * N ^ 3
  have hGpos : (0 : ℝ) < (G : ℝ) := by positivity
  let α' := Int.fract α
  have hα0 : 0 ≤ α' := Int.fract_nonneg α
  have hα1 : α' < 1 := Int.fract_lt_one α
  let j : ℕ := ⌊α' * (G : ℝ)⌋₊
  have hj_lt : j < G := by
    exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)
  refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
  have hdist : |α' - (j : ℝ) / (G : ℝ)| ≤ 1 / (G : ℝ) := by
    have hfl1 : (j : ℝ) ≤ α' * (G : ℝ) := Nat.floor_le (by positivity)
    have hfl2 : α' * (G : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (j : ℝ) / (G : ℝ) ≤ α' := (div_le_iff₀ hGpos).mpr hfl1
    have h2 : α' - (j : ℝ) / (G : ℝ) ≤ 1 / (G : ℝ) := by
      rw [le_div_iff₀ hGpos, sub_mul, div_mul_cancel₀ _ (ne_of_gt hGpos)]
      linarith
    rw [abs_of_nonneg (by linarith)]
    exact h2
  have hrew : (∑ n ∈ S, ((b n - a n : ℝ) : ℂ) * eFun ((n : ℝ) * α)) -
      (∑ n ∈ S, ((b n - a n : ℝ) : ℂ) * eFun ((n : ℝ) * ((j : ℝ) / (G : ℝ)))) =
      ∑ n ∈ S, ((b n - a n : ℝ) : ℂ) *
        (eFun ((n : ℝ) * α') - eFun ((n : ℝ) * ((j : ℝ) / (G : ℝ)))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [eFun_fract, mul_sub]
  rw [hrew]
  have hterm : ∀ n ∈ S,
      ‖((b n - a n : ℝ) : ℂ) *
        (eFun ((n : ℝ) * α') - eFun ((n : ℝ) * ((j : ℝ) / (G : ℝ))))‖ ≤ 1 / (N : ℝ) := by
    intro n hn
    have hmem := hS hn
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by
      have := (Finset.mem_Icc.mp hmem).2
      exact_mod_cast (by omega : n ≤ N)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hba n hmem
    have h2 : ‖eFun ((n : ℝ) * α') - eFun ((n : ℝ) * ((j : ℝ) / (G : ℝ)))‖ ≤
        |2 * Real.pi * ((n : ℝ) * α') - 2 * Real.pi * ((n : ℝ) * ((j : ℝ) / (G : ℝ)))| :=
      norm_exp_mul_I_sub_le _ _
    have h3 : |2 * Real.pi * ((n : ℝ) * α') - 2 * Real.pi * ((n : ℝ) * ((j : ℝ) / (G : ℝ)))| ≤
        1 / (N : ℝ) := by
      have hfac : 2 * Real.pi * ((n : ℝ) * α') - 2 * Real.pi * ((n : ℝ) * ((j : ℝ) / (G : ℝ))) =
          (2 * Real.pi * (n : ℝ)) * (α' - (j : ℝ) / (G : ℝ)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ))]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      calc 2 * Real.pi * (n : ℝ) * |α' - (j : ℝ) / (G : ℝ)|
          ≤ (8 * (N : ℝ)) * (1 / (G : ℝ)) := by
            apply mul_le_mul _ hdist (abs_nonneg _) (by positivity)
            nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
        _ = 1 / ((N : ℝ) ^ 2) := by
            dsimp [G]
            push_cast
            field_simp [ne_of_gt hNpos]
        _ ≤ 1 / (N : ℝ) := by
            apply one_div_le_one_div_of_le hNpos
            nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
    have h23 := le_trans h2 h3
    calc |b n - a n| * ‖eFun ((n : ℝ) * α') - eFun ((n : ℝ) * ((j : ℝ) / (G : ℝ)))‖
        ≤ 1 * (1 / (N : ℝ)) := mul_le_mul h1 h23 (norm_nonneg _) (by norm_num)
      _ = 1 / (N : ℝ) := one_mul _
  calc ‖∑ n ∈ S, ((b n - a n : ℝ) : ℂ) *
          (eFun ((n : ℝ) * α') - eFun ((n : ℝ) * ((j : ℝ) / (G : ℝ))))‖
      ≤ ∑ n ∈ S, ‖((b n - a n : ℝ) : ℂ) *
          (eFun ((n : ℝ) * α') - eFun ((n : ℝ) * ((j : ℝ) / (G : ℝ))))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, (1 / (N : ℝ)) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (1 / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (1 / (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hc : S.card ≤ (Finset.Icc 1 (N - 1)).card := Finset.card_le_card hS
        rw [Nat.card_Icc] at hc
        exact_mod_cast (by omega : S.card ≤ N)
    _ = 1 := by
        have hNpos : (N : ℝ) ≠ 0 := by positivity
        field_simp [hNpos]

end OneBody

section TwoBody

def corrDef (N : ℕ) (f : ℕ → ℝ) (plus : Bool) (s : ℤ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 (N - 1), ∑ v ∈ Finset.Icc 1 (N - 1),
    if (if plus then (u : ℤ) + (v : ℤ) else (v : ℤ) - (u : ℤ)) = s
    then f u * f v else 0

def pairSet (N : ℕ) (plus : Bool) (s : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (N - 1) ×ˢ Finset.Icc 1 (N - 1)).filter
    (fun p => (if plus then (p.1 : ℤ) + (p.2 : ℤ) else (p.2 : ℤ) - (p.1 : ℤ)) = s)

lemma corrDef_eq_sum_pairSet (N : ℕ) (f : ℕ → ℝ) (plus : Bool) (s : ℤ) :
    corrDef N f plus s = ∑ p ∈ pairSet N plus s, f p.1 * f p.2 := by
  unfold corrDef pairSet
  rw [Finset.sum_filter, Finset.sum_product]

lemma corrDef_eq_zero_of_not_mem (N : ℕ) (f : ℕ → ℝ) (plus : Bool) (s : ℤ)
    (hs : s ∉ Finset.Icc (-(N : ℤ)) (2 * (N : ℤ))) :
    corrDef N f plus s = 0 := by
  rw [corrDef_eq_sum_pairSet]
  have hempty : pairSet N plus s = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    unfold pairSet at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    apply hs
    rw [Finset.mem_Icc]
    cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp <;> omega
  rw [hempty, Finset.sum_empty]

lemma card_pairSet_filter_fst_le_one (N : ℕ) (plus : Bool) (s : ℤ) (c : ℕ) :
    ((pairSet N plus s).filter (fun p => p.1 = c)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  simp only [Finset.mem_filter, pairSet, Finset.mem_product, Finset.mem_Icc] at hp hq
  ext
  · omega
  · cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp hq <;> omega

lemma card_pairSet_filter_snd_le_one (N : ℕ) (plus : Bool) (s : ℤ) (c : ℕ) :
    ((pairSet N plus s).filter (fun p => p.2 = c)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  simp only [Finset.mem_filter, pairSet, Finset.mem_product, Finset.mem_Icc] at hp hq
  ext
  · cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp hq <;> omega
  · omega

lemma card_pairSet_filter_diag_le_one (N : ℕ) (plus : Bool) (s : ℤ)
    (hs : s ≠ if plus then (N : ℤ) else 0) :
    ((pairSet N plus s).filter (fun p => p.1 = p.2)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  simp only [Finset.mem_filter, pairSet, Finset.mem_product, Finset.mem_Icc] at hp hq
  cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp hq hs
  · omega
  · ext <;> omega

lemma card_pairSet_filter_sum_le_one (N : ℕ) (plus : Bool) (s : ℤ)
    (hs : s ≠ if plus then (N : ℤ) else 0) :
    ((pairSet N plus s).filter (fun p => p.1 + p.2 = N)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  simp only [Finset.mem_filter, pairSet, Finset.mem_product, Finset.mem_Icc] at hp hq
  cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp hq hs
  · ext <;> omega
  · omega

lemma abs_avg_corrDef_sub_le {H : ℕ} {a : ℕ → ℝ}
    (ha : ∀ n ∈ Finset.Icc 1 (2 * H - 1), 0 ≤ a n ∧ a n ≤ 1)
    (plus : Bool) (s : ℤ) (hs : s ≠ if plus then ((2 * H : ℕ) : ℤ) else 0) :
    |avg (fun ω : Fin (H - 1) → Bool => corrDef (2 * H) (weight H a ω) plus s) -
      corrDef (2 * H) a plus s| ≤ 16 := by
  have h1 : avg (fun ω : Fin (H - 1) → Bool => corrDef (2 * H) (weight H a ω) plus s) -
      corrDef (2 * H) a plus s =
      ∑ p ∈ pairSet (2 * H) plus s,
        (avg (fun ω : Fin (H - 1) → Bool => weight H a ω p.1 * weight H a ω p.2) - a p.1 * a p.2) := by
    simp_rw [corrDef_eq_sum_pairSet]
    rw [avg_finset_sum, ← Finset.sum_sub_distrib]
  rw [h1]
  let A₁ := (pairSet (2 * H) plus s).filter (fun p => p.1 = H)
  let A₂ := (pairSet (2 * H) plus s).filter (fun p => p.2 = H)
  let A₃ := (pairSet (2 * H) plus s).filter (fun p => p.1 = p.2)
  let A₄ := (pairSet (2 * H) plus s).filter (fun p => p.1 + p.2 = 2 * H)
  let bad := A₁ ∪ A₂ ∪ A₃ ∪ A₄
  have hbad_sub : bad ⊆ pairSet (2 * H) plus s := by
    intro p hp
    simp only [bad, A₁, A₂, A₃, A₄, Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with (((h | h) | h) | h) <;> exact h.1
  have hsum_bad : ∑ p ∈ pairSet (2 * H) plus s,
      (avg (fun ω : Fin (H - 1) → Bool => weight H a ω p.1 * weight H a ω p.2) - a p.1 * a p.2) =
      ∑ p ∈ bad,
      (avg (fun ω : Fin (H - 1) → Bool => weight H a ω p.1 * weight H a ω p.2) - a p.1 * a p.2) := by
    symm
    apply Finset.sum_subset hbad_sub
    intro p hp hnot
    simp only [bad, A₁, A₂, A₃, A₄, Finset.mem_union, Finset.mem_filter, not_or] at hnot
    have hp_mem : p.1 ∈ Finset.Icc 1 (2 * H - 1) ∧ p.2 ∈ Finset.Icc 1 (2 * H - 1) := by
      unfold pairSet at hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1
    have h1' : p.1 ≠ H := fun h => hnot.1.1.1 ⟨hp, h⟩
    have h2' : p.2 ≠ H := fun h => hnot.1.1.2 ⟨hp, h⟩
    have h3' : p.1 ≠ p.2 := fun h => hnot.1.2 ⟨hp, h⟩
    have h4' : p.1 + p.2 ≠ 2 * H := fun h => hnot.2 ⟨hp, h⟩
    rw [avg_weight_mul_weight H a hp_mem.1 hp_mem.2 h1' h2' h3' h4', sub_self]
  rw [hsum_bad]
  have hterm : ∀ p ∈ bad,
      |avg (fun ω : Fin (H - 1) → Bool => weight H a ω p.1 * weight H a ω p.2) - a p.1 * a p.2| ≤ 4 := by
    intro p hp
    have hp' := hbad_sub hp
    unfold pairSet at hp'
    simp only [Finset.mem_filter, Finset.mem_product] at hp'
    have ha1 := ha p.1 hp'.1.1
    have ha2 := ha p.2 hp'.1.2
    have havg_lo : 0 ≤ avg (fun ω : Fin (H - 1) → Bool => weight H a ω p.1 * weight H a ω p.2) := by
      rw [← avg_const (M := H - 1) 0]
      apply avg_mono
      intro ω
      have hb1 := weight_bounds ha ω hp'.1.1
      have hb2 := weight_bounds ha ω hp'.1.2
      exact mul_nonneg hb1.1 hb2.1
    have havg_hi : avg (fun ω : Fin (H - 1) → Bool => weight H a ω p.1 * weight H a ω p.2) ≤ 4 := by
      rw [← avg_const (M := H - 1) 4]
      apply avg_mono
      intro ω
      have hb1 := weight_bounds ha ω hp'.1.1
      have hb2 := weight_bounds ha ω hp'.1.2
      nlinarith
    have ha_lo : 0 ≤ a p.1 * a p.2 := mul_nonneg ha1.1 ha2.1
    have ha_hi : a p.1 * a p.2 ≤ 1 := by nlinarith
    rw [abs_le]; constructor <;> linarith
  have hcard : bad.card ≤ 4 := by
    have c1 : A₁.card ≤ 1 := card_pairSet_filter_fst_le_one (2 * H) plus s H
    have c2 : A₂.card ≤ 1 := card_pairSet_filter_snd_le_one (2 * H) plus s H
    have c3 : A₃.card ≤ 1 := card_pairSet_filter_diag_le_one (2 * H) plus s hs
    have c4 : A₄.card ≤ 1 := card_pairSet_filter_sum_le_one (2 * H) plus s hs
    calc bad.card ≤ (A₁ ∪ A₂ ∪ A₃).card + A₄.card := Finset.card_union_le _ _
      _ ≤ (A₁ ∪ A₂).card + A₃.card + A₄.card := by
          have := Finset.card_union_le (A₁ ∪ A₂) A₃; omega
      _ ≤ A₁.card + A₂.card + A₃.card + A₄.card := by
          have := Finset.card_union_le A₁ A₂; omega
      _ ≤ 4 := by omega
  calc |∑ p ∈ bad, (avg (fun ω : Fin (H - 1) → Bool => weight H a ω p.1 * weight H a ω p.2) - a p.1 * a p.2)|
      ≤ ∑ p ∈ bad, |avg (fun ω : Fin (H - 1) → Bool => weight H a ω p.1 * weight H a ω p.2) - a p.1 * a p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ bad, (4 : ℝ) := Finset.sum_le_sum hterm
    _ = (bad.card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * 4 := by
        have hcardR : (bad.card : ℝ) ≤ 4 := by exact_mod_cast hcard
        linarith
    _ = 16 := by norm_num

lemma hasBoundedDiff_corrDef {H : ℕ} {a : ℕ → ℝ}
    (ha : ∀ n ∈ Finset.Icc 1 (2 * H - 1), 0 ≤ a n ∧ a n ≤ 1)
    (plus : Bool) (s : ℤ) :
    HasBoundedDiff (fun ω : Fin (H - 1) → Bool => corrDef (2 * H) (weight H a ω) plus s) 16 := by
  intro ω i
  let ω' := Function.update ω i (!ω i)
  let u₁ := i.1 + 1
  let u₂ := 2 * H - (i.1 + 1)
  have hsub : corrDef (2 * H) (weight H a ω) plus s - corrDef (2 * H) (weight H a ω') plus s =
      ∑ p ∈ pairSet (2 * H) plus s,
        (weight H a ω p.1 * weight H a ω p.2 - weight H a ω' p.1 * weight H a ω' p.2) := by
    rw [corrDef_eq_sum_pairSet, corrDef_eq_sum_pairSet, ← Finset.sum_sub_distrib]
  rw [hsub]
  let B₁ := (pairSet (2 * H) plus s).filter (fun p => p.1 = u₁)
  let B₂ := (pairSet (2 * H) plus s).filter (fun p => p.1 = u₂)
  let B₃ := (pairSet (2 * H) plus s).filter (fun p => p.2 = u₁)
  let B₄ := (pairSet (2 * H) plus s).filter (fun p => p.2 = u₂)
  let chg := B₁ ∪ B₂ ∪ B₃ ∪ B₄
  have hchg_sub : chg ⊆ pairSet (2 * H) plus s := by
    intro p hp
    simp only [chg, B₁, B₂, B₃, B₄, Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with (((h | h) | h) | h) <;> exact h.1
  have hsum_chg : ∑ p ∈ pairSet (2 * H) plus s,
      (weight H a ω p.1 * weight H a ω p.2 - weight H a ω' p.1 * weight H a ω' p.2) =
      ∑ p ∈ chg,
      (weight H a ω p.1 * weight H a ω p.2 - weight H a ω' p.1 * weight H a ω' p.2) := by
    symm
    apply Finset.sum_subset hchg_sub
    intro p hp hnot
    simp only [chg, B₁, B₂, B₃, B₄, Finset.mem_union, Finset.mem_filter, not_or] at hnot
    have h1' : p.1 ≠ u₁ := fun h => hnot.1.1.1 ⟨hp, h⟩
    have h2' : p.1 ≠ u₂ := fun h => hnot.1.1.2 ⟨hp, h⟩
    have h3' : p.2 ≠ u₁ := fun h => hnot.1.2 ⟨hp, h⟩
    have h4' : p.2 ≠ u₂ := fun h => hnot.2 ⟨hp, h⟩
    have ew1 := weight_update_eq_of_ne H a ω i h1' h2'
    have ew2 := weight_update_eq_of_ne H a ω i h3' h4'
    simp [ω', ew1, ew2]
  rw [hsum_chg]
  have hterm : ∀ p ∈ chg,
      |weight H a ω p.1 * weight H a ω p.2 - weight H a ω' p.1 * weight H a ω' p.2| ≤ 4 := by
    intro p hp
    have hp' := hchg_sub hp
    unfold pairSet at hp'
    simp only [Finset.mem_filter, Finset.mem_product] at hp'
    have hb1 := weight_bounds ha ω hp'.1.1
    have hb2 := weight_bounds ha ω hp'.1.2
    have hb1' := weight_bounds ha ω' hp'.1.1
    have hb2' := weight_bounds ha ω' hp'.1.2
    have hm1 : 0 ≤ weight H a ω p.1 * weight H a ω p.2 := mul_nonneg hb1.1 hb2.1
    have hm2 : weight H a ω p.1 * weight H a ω p.2 ≤ 4 := by nlinarith
    have hm1' : 0 ≤ weight H a ω' p.1 * weight H a ω' p.2 := mul_nonneg hb1'.1 hb2'.1
    have hm2' : weight H a ω' p.1 * weight H a ω' p.2 ≤ 4 := by nlinarith
    rw [abs_le]; constructor <;> linarith
  have hcard : chg.card ≤ 4 := by
    have c1 : B₁.card ≤ 1 := card_pairSet_filter_fst_le_one (2 * H) plus s u₁
    have c2 : B₂.card ≤ 1 := card_pairSet_filter_fst_le_one (2 * H) plus s u₂
    have c3 : B₃.card ≤ 1 := card_pairSet_filter_snd_le_one (2 * H) plus s u₁
    have c4 : B₄.card ≤ 1 := card_pairSet_filter_snd_le_one (2 * H) plus s u₂
    calc chg.card ≤ (B₁ ∪ B₂ ∪ B₃).card + B₄.card := Finset.card_union_le _ _
      _ ≤ (B₁ ∪ B₂).card + B₃.card + B₄.card := by
          have := Finset.card_union_le (B₁ ∪ B₂) B₃; omega
      _ ≤ B₁.card + B₂.card + B₃.card + B₄.card := by
          have := Finset.card_union_le B₁ B₂; omega
      _ ≤ 4 := by omega
  calc |∑ p ∈ chg, (weight H a ω p.1 * weight H a ω p.2 - weight H a ω' p.1 * weight H a ω' p.2)|
      ≤ ∑ p ∈ chg, |weight H a ω p.1 * weight H a ω p.2 - weight H a ω' p.1 * weight H a ω' p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ chg, (4 : ℝ) := Finset.sum_le_sum hterm
    _ = (chg.card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * 4 := by
        have hcardR : (chg.card : ℝ) ≤ 4 := by exact_mod_cast hcard
        linarith
    _ = 16 := by norm_num

end TwoBody

section MainExistence

def trigWeight (N l u q r j : ℕ) (isIm : Bool) (n : ℕ) : ℝ :=
  if n ∈ (Finset.Icc l u).filter (fun m => Nat.mod m q = r) then
    let θ := 2 * Real.pi * (n : ℝ) * ((j : ℝ) / ((8 * N ^ 3 : ℕ) : ℝ))
    if isIm then Real.sin θ else Real.cos θ
  else 0

lemma abs_trigWeight_le_one (N l u q r j : ℕ) (isIm : Bool) (n : ℕ) :
    |trigWeight N l u q r j isIm n| ≤ 1 := by
  unfold trigWeight
  split_ifs
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _
  · norm_num

lemma exists_good_omega {H : ℕ} (hH : 2 ≤ H) {a : ℕ → ℝ}
    (ha : ∀ n ∈ Finset.Icc 1 (2 * H - 1), 0 ≤ a n ∧ a n ≤ 1) :
    ∃ ω : Fin (H - 1) → Bool,
      (∀ (l u q r j : ℕ) (isIm : Bool),
        l < 2 * H → u < 2 * H → 1 ≤ q → q ≤ 2 * H → r < 2 * H → j < 8 * (2 * H) ^ 3 →
        |linSum H a (trigWeight (2 * H) l u q r j isIm) ω -
          avg (linSum H a (trigWeight (2 * H) l u q r j isIm))| <
          8 * Real.sqrt (((2 * H : ℕ) : ℝ) * (1 + Real.log ((2 * H : ℕ) : ℝ)))) ∧
      (∀ (plus : Bool) (s : ℤ),
        s ∈ Finset.Icc (-((2 * H : ℕ) : ℤ)) (2 * ((2 * H : ℕ) : ℤ)) →
        |corrDef (2 * H) (weight H a ω) plus s -
          avg (fun ω' : Fin (H - 1) → Bool => corrDef (2 * H) (weight H a ω') plus s)| <
          32 * Real.sqrt (((2 * H : ℕ) : ℝ) * (1 + Real.log ((2 * H : ℕ) : ℝ)))) := by
  classical
  let N : ℕ := 2 * H
  let M : ℕ := H - 1
  have hN : 4 ≤ N := by omega
  have hM : 1 ≤ M := by omega
  have hMN : (M : ℝ) ≤ (N : ℝ) / 2 := by
    have : 2 * M ≤ N := by omega
    have hR : (2 : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrad_nonneg : 0 ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := by positivity
  let R : ℝ := Real.sqrt ((N : ℝ) * (1 + Real.log (N : ℝ)))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (N : ℝ) * (1 + Real.log (N : ℝ)) := Real.sq_sqrt hrad_nonneg
  let I₁ := (Finset.range N) ×ˢ (Finset.range N) ×ˢ (Finset.Icc 1 N) ×ˢ
    (Finset.range N) ×ˢ (Finset.range (8 * N ^ 3)) ×ˢ (Finset.univ : Finset Bool)
  let badOne := fun idx : ℕ × ℕ × ℕ × ℕ × ℕ × Bool =>
    Finset.univ.filter (fun ω : Fin M → Bool =>
      8 * R ≤ |linSum H a (trigWeight N idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2) ω -
        avg (linSum H a (trigWeight N idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2))|)
  let B₁ : Finset (Fin M → Bool) := I₁.biUnion badOne
  let I₂ := (Finset.univ : Finset Bool) ×ˢ Finset.Icc (-(N : ℤ)) (2 * (N : ℤ))
  let badTwo := fun idx : Bool × ℤ =>
    Finset.univ.filter (fun ω : Fin M → Bool =>
      32 * R ≤ |corrDef N (weight H a ω) idx.1 idx.2 -
        avg (fun ω' : Fin M → Bool => corrDef N (weight H a ω') idx.1 idx.2)|)
  let B₂ : Finset (Fin M → Bool) := I₂.biUnion badTwo
  have htail1 : ∀ idx ∈ I₁, ((badOne idx).card : ℝ) / (2 : ℝ) ^ M ≤
      2 * ((1 / 2 : ℝ) ^ 16 * ((N : ℝ)⁻¹) ^ 16) := by
    intro idx _
    have hbd := hasBoundedDiff_linSum hH ha
      (abs_trigWeight_le_one N idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2)
    have hmc := card_filter_abs_sub_avg_ge_le (M := M) hM (by norm_num : (0 : ℝ) < 4)
      (by positivity : 0 ≤ 8 * R) hbd
    refine le_trans hmc ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ (exp_neg_16_bound N hN)
    apply Real.exp_le_exp.mpr
    have hnum : 2 * (8 * R) ^ 2 = 128 * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by
      calc 2 * (8 * R) ^ 2 = 128 * R ^ 2 := by ring
        _ = 128 * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by rw [hR_sq]
    have hden_le : (M : ℝ) * (4 : ℝ) ^ 2 ≤ (N : ℝ) * 8 := by linarith
    have hden_pos : 0 < (M : ℝ) * (4 : ℝ) ^ 2 := by positivity
    have hfrac : 16 * (1 + Real.log (N : ℝ)) ≤ 2 * (8 * R) ^ 2 / ((M : ℝ) * (4 : ℝ) ^ 2) := by
      rw [le_div_iff₀ hden_pos, hnum]
      nlinarith
    have hneg_eq : -2 * (8 * R) ^ 2 / ((M : ℝ) * (4 : ℝ) ^ 2) =
        -(2 * (8 * R) ^ 2 / ((M : ℝ) * (4 : ℝ) ^ 2)) := by ring
    rw [hneg_eq]
    linarith
  have htail2 : ∀ idx ∈ I₂, ((badTwo idx).card : ℝ) / (2 : ℝ) ^ M ≤
      2 * ((1 / 2 : ℝ) ^ 16 * ((N : ℝ)⁻¹) ^ 16) := by
    intro idx _
    have hbd := hasBoundedDiff_corrDef ha idx.1 idx.2
    have hmc := card_filter_abs_sub_avg_ge_le (M := M) hM (by norm_num : (0 : ℝ) < 16)
      (by positivity : 0 ≤ 32 * R) hbd
    refine le_trans hmc ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ (exp_neg_16_bound N hN)
    apply Real.exp_le_exp.mpr
    have hnum : 2 * (32 * R) ^ 2 = 2048 * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by
      calc 2 * (32 * R) ^ 2 = 2048 * R ^ 2 := by ring
        _ = 2048 * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by rw [hR_sq]
    have hden_le : (M : ℝ) * (16 : ℝ) ^ 2 ≤ (N : ℝ) * 128 := by linarith
    have hden_pos : 0 < (M : ℝ) * (16 : ℝ) ^ 2 := by positivity
    have hfrac : 16 * (1 + Real.log (N : ℝ)) ≤ 2 * (32 * R) ^ 2 / ((M : ℝ) * (16 : ℝ) ^ 2) := by
      rw [le_div_iff₀ hden_pos, hnum]
      nlinarith
    have hneg_eq : -2 * (32 * R) ^ 2 / ((M : ℝ) * (16 : ℝ) ^ 2) =
        -(2 * (32 * R) ^ 2 / ((M : ℝ) * (16 : ℝ) ^ 2)) := by ring
    rw [hneg_eq]
    linarith
  have hB₁_prob : (B₁.card : ℝ) / (2 : ℝ) ^ M < 1 / 4 := by
    have h1 : (B₁.card : ℝ) / (2 : ℝ) ^ M ≤ ∑ idx ∈ I₁, ((badOne idx).card : ℝ) / (2 : ℝ) ^ M := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_biUnion_le
    have h2 := le_trans h1 (Finset.sum_le_sum htail1)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hcardI₁ : (I₁.card : ℝ) = 16 * (N : ℝ) ^ 7 := by
      have hc : I₁.card = N * (N * (N * (N * (8 * N ^ 3 * 2)))) := by
        simp [I₁, Nat.card_Icc]
      rw [hc]
      push_cast
      ring
    rw [hcardI₁] at h2
    have hpow_le : (N : ℝ) ^ 7 * ((N : ℝ)⁻¹) ^ 16 ≤ 1 := by
      have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
      have hsplit : ((N : ℝ)⁻¹) ^ 16 = ((N : ℝ)⁻¹) ^ 7 * ((N : ℝ)⁻¹) ^ 9 := by
        rw [← pow_add]
      rw [hsplit, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hNpos), one_pow, one_mul]
      exact pow_le_one₀ (by positivity) hinv
    have hbound : 16 * (N : ℝ) ^ 7 * (2 * ((1 / 2 : ℝ) ^ 16 * ((N : ℝ)⁻¹) ^ 16)) < 1 / 4 := by
      calc 16 * (N : ℝ) ^ 7 * (2 * ((1 / 2 : ℝ) ^ 16 * ((N : ℝ)⁻¹) ^ 16))
          = (32 * (1 / 2 : ℝ) ^ 16) * ((N : ℝ) ^ 7 * ((N : ℝ)⁻¹) ^ 16) := by ring
        _ ≤ (32 * (1 / 2 : ℝ) ^ 16) * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ < 1 / 4 := by norm_num
    exact lt_of_le_of_lt h2 hbound
  have hB₂_prob : (B₂.card : ℝ) / (2 : ℝ) ^ M < 1 / 4 := by
    have h1 : (B₂.card : ℝ) / (2 : ℝ) ^ M ≤ ∑ idx ∈ I₂, ((badTwo idx).card : ℝ) / (2 : ℝ) ^ M := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_biUnion_le
    have h2 := le_trans h1 (Finset.sum_le_sum htail2)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hcardI₂ : (I₂.card : ℝ) ≤ 8 * (N : ℝ) := by
      have hc : I₂.card = 2 * (Finset.Icc (-(N : ℤ)) (2 * (N : ℤ))).card := by
        simp [I₂]
      rw [hc, Int.card_Icc]
      have hle : (2 * (2 * (N : ℤ) + 1 - -(N : ℤ)).toNat : ℕ) ≤ 8 * N := by omega
      exact_mod_cast hle
    have hpow_le : (N : ℝ) * ((N : ℝ)⁻¹) ^ 16 ≤ 1 := by
      have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
      have hsplit : ((N : ℝ)⁻¹) ^ 16 = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ 15 := by
        rw [← pow_succ']
      rw [hsplit, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hNpos), one_mul]
      exact pow_le_one₀ (by positivity) hinv
    have hbound : (I₂.card : ℝ) * (2 * ((1 / 2 : ℝ) ^ 16 * ((N : ℝ)⁻¹) ^ 16)) < 1 / 4 := by
      calc (I₂.card : ℝ) * (2 * ((1 / 2 : ℝ) ^ 16 * ((N : ℝ)⁻¹) ^ 16))
          ≤ (8 * (N : ℝ)) * (2 * ((1 / 2 : ℝ) ^ 16 * ((N : ℝ)⁻¹) ^ 16)) :=
            mul_le_mul_of_nonneg_right hcardI₂ (by positivity)
        _ = (16 * (1 / 2 : ℝ) ^ 16) * ((N : ℝ) * ((N : ℝ)⁻¹) ^ 16) := by ring
        _ ≤ (16 * (1 / 2 : ℝ) ^ 16) * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ < 1 / 4 := by norm_num
    exact lt_of_le_of_lt h2 hbound
  have hcard_lt : (B₁ ∪ B₂).card < (Finset.univ : Finset (Fin M → Bool)).card := by
    have hprob : ((B₁ ∪ B₂).card : ℝ) / (2 : ℝ) ^ M < 1 := by
      have hu : ((B₁ ∪ B₂).card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by
        exact_mod_cast Finset.card_union_le B₁ B₂
      have hdiv : ((B₁ ∪ B₂).card : ℝ) / (2 : ℝ) ^ M ≤
          (B₁.card : ℝ) / (2 : ℝ) ^ M + (B₂.card : ℝ) / (2 : ℝ) ^ M := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hu (by positivity)
      linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hltR : ((B₁ ∪ B₂).card : ℝ) < (2 : ℝ) ^ M := (div_lt_one hpow_pos).mp hprob
    rw [Finset.card_univ]
    have hcardR : ((B₁ ∪ B₂).card : ℝ) < (Fintype.card (Fin M → Bool) : ℝ) := by
      rwa [card_fin_bool]
    exact_mod_cast hcardR
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [Finset.mem_union, not_or] at hω
  refine ⟨ω, ?_, ?_⟩
  · intro l u q r j isIm hl hu hq1 hq2 hr hj
    have hmem : (l, u, q, r, j, isIm) ∈ I₁ := by
      simp only [I₁, N, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, Finset.mem_univ,
        and_true]
      exact ⟨hl, hu, ⟨hq1, hq2⟩, hr, hj⟩
    have hnot : ω ∉ badOne (l, u, q, r, j, isIm) := fun h =>
      hω.1 (Finset.mem_biUnion.mpr ⟨(l, u, q, r, j, isIm), hmem, h⟩)
    simp only [badOne, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact hnot
  · intro plus s hs
    have hmem : (plus, s) ∈ I₂ := by
      simp only [I₂, N, Finset.mem_product, Finset.mem_univ, true_and]
      exact hs
    have hnot : ω ∉ badTwo (plus, s) := fun h =>
      hω.2 (Finset.mem_biUnion.mpr ⟨(plus, s), hmem, h⟩)
    simp only [badTwo, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact hnot

end MainExistence

end

end AlpogeWangSingletonReflectionAux

theorem Conjectures.Goldbach.AlpogeWangSingletonReflectionPseudorandomObstruction : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let domain := fun N : ℕ => Finset.Icc 1 (N-1)
    let corr := fun (N : ℕ) (a : ℕ → ℝ) (plus : Bool) (s : ℤ) =>
      ∑ u ∈ domain N, ∑ v ∈ domain N,
        if (if plus then (u : ℤ)+(v : ℤ) else (v : ℤ)-(u : ℤ)) = s
        then a u*a v else 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (a : ℕ → ℝ),
        4 ≤ N → Even N → (∀ n ∈ domain N, 0 ≤ a n ∧ a n ≤ 1) →
        ∃ b : ℕ → ℝ,
          (∀ n ∈ domain N, b n=0 ∨ b n=2*a n) ∧
          (∀ n ∈ domain N, b n*b (N-n)=0) ∧
          (∀ (l u q r : ℕ) (α : ℝ),
            1 ≤ l → l ≤ u → u < N → 1 ≤ q → q ≤ N → r < q →
            ‖∑ n ∈ (Finset.Icc l u).filter (fun n => n % q = r),
              ((b n-a n : ℝ) : ℂ)*e ((n : ℝ)*α)‖ ≤
                C*Real.sqrt ((N : ℝ)*(1+Real.log (N : ℝ)))) ∧
          (∀ (plus : Bool) (s : ℤ),
            s ≠ (if plus then (N : ℤ) else 0) →
            |corr N b plus s-corr N a plus s| ≤
              C*Real.sqrt ((N : ℝ)*(1+Real.log (N : ℝ))))) := by
  classical
  refine ⟨100, by norm_num, ?_⟩
  intro N a hN hEven ha
  obtain ⟨H, hNH⟩ := hEven
  have h2H : N = 2 * H := by omega
  have hH : 2 ≤ H := by omega
  subst h2H
  have ha' : ∀ n ∈ Finset.Icc 1 (2 * H - 1), 0 ≤ a n ∧ a n ≤ 1 := ha
  obtain ⟨ω, hone, htwo⟩ := AlpogeWangSingletonReflectionAux.exists_good_omega hH ha'
  let b := AlpogeWangSingletonReflectionAux.weight H a ω
  have hR_ge_one : 1 ≤ Real.sqrt (((2 * H : ℕ) : ℝ) * (1 + Real.log ((2 * H : ℕ) : ℝ))) := by
    have hlog : 0 ≤ Real.log ((2 * H : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * H))
    have h4 : (1 : ℝ) ≤ ((2 * H : ℕ) : ℝ) * (1 + Real.log ((2 * H : ℕ) : ℝ)) := by
      have hN1 : (1 : ℝ) ≤ ((2 * H : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * H)
      nlinarith
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt h4
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro n _
    exact AlpogeWangSingletonReflectionAux.weight_zero_or_double H a ω n
  · intro n _
    exact AlpogeWangSingletonReflectionAux.weight_mul_refl_eq_zero H a ω n
  · intro l u q r α hl1 hlu huN hq1 hqN hrq
    let S := (Finset.Icc l u).filter (fun n => Nat.mod n q = r)
    have hS_sub : S ⊆ Finset.Icc 1 (2 * H - 1) := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      omega
    have hba : ∀ n ∈ Finset.Icc 1 (2 * H - 1), |b n - a n| ≤ 1 :=
      fun n hn => (AlpogeWangSingletonReflectionAux.weight_bounds ha' ω hn).2.2
    obtain ⟨j, hj_mem, happrox⟩ :=
      AlpogeWangSingletonReflectionAux.oneBody_grid_approx hN hba hS_sub α
    have hj_lt : j < 8 * (2 * H) ^ 3 := Finset.mem_range.mp hj_mem
    let αj : ℝ := (j : ℝ) / ((8 * (2 * H) ^ 3 : ℕ) : ℝ)
    let Z : ℂ := ∑ n ∈ S, ((b n - a n : ℝ) : ℂ) *
      AlpogeWangSingletonReflectionAux.eFun ((n : ℝ) * αj)
    have hZ_re : Z.re = AlpogeWangSingletonReflectionAux.linSum H a
        (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j false) ω := by
      dsimp [Z, AlpogeWangSingletonReflectionAux.linSum,
        AlpogeWangSingletonReflectionAux.trigWeight, AlpogeWangSingletonReflectionAux.eFun]
      rw [Complex.re_sum]
      symm
      calc ∑ n ∈ Finset.Icc 1 (2 * H - 1),
            (b n - a n) * (if n ∈ S then Real.cos (2 * Real.pi * (n : ℝ) * αj) else 0)
          = ∑ n ∈ S, (b n - a n) * Real.cos (2 * Real.pi * (n : ℝ) * αj) := by
            rw [← Finset.sum_subset hS_sub]
            · apply Finset.sum_congr rfl; intro n hn; simp [hn]
            · intro n _ hnot; simp [hnot]
        _ = ∑ n ∈ S, (((b n - a n : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((n : ℝ) * αj) : ℝ) : ℂ) * Complex.I)).re := by
            apply Finset.sum_congr rfl
            intro n _
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.exp_ofReal_mul_I_re]
            congr 2
            ring
    have hZ_im : Z.im = AlpogeWangSingletonReflectionAux.linSum H a
        (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j true) ω := by
      dsimp [Z, AlpogeWangSingletonReflectionAux.linSum,
        AlpogeWangSingletonReflectionAux.trigWeight, AlpogeWangSingletonReflectionAux.eFun]
      rw [Complex.im_sum]
      symm
      calc ∑ n ∈ Finset.Icc 1 (2 * H - 1),
            (b n - a n) * (if n ∈ S then Real.sin (2 * Real.pi * (n : ℝ) * αj) else 0)
          = ∑ n ∈ S, (b n - a n) * Real.sin (2 * Real.pi * (n : ℝ) * αj) := by
            rw [← Finset.sum_subset hS_sub]
            · apply Finset.sum_congr rfl; intro n hn; simp [hn]
            · intro n _ hnot; simp [hnot]
        _ = ∑ n ∈ S, (((b n - a n : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((n : ℝ) * αj) : ℝ) : ℂ) * Complex.I)).im := by
            apply Finset.sum_congr rfl
            intro n _
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.exp_ofReal_mul_I_im]
            congr 2
            ring
    have hre_bd : |Z.re| ≤
        8 * Real.sqrt (((2 * H : ℕ) : ℝ) * (1 + Real.log ((2 * H : ℕ) : ℝ))) + 1 := by
      rw [hZ_re]
      have hdev := hone l u q r j false (by omega) huN hq1 hqN (by omega) hj_lt
      have havg := AlpogeWangSingletonReflectionAux.abs_avg_linSum_le hH ha'
        (AlpogeWangSingletonReflectionAux.abs_trigWeight_le_one (2 * H) l u q r j false)
      have htri : |AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j false) ω| ≤
          |AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j false) ω -
            AlpogeWangSingletonReflectionAux.avg (AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j false))| +
          |AlpogeWangSingletonReflectionAux.avg (AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j false))| := by
        simpa using abs_add_le
          (AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j false) ω -
            AlpogeWangSingletonReflectionAux.avg (AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j false)))
          (AlpogeWangSingletonReflectionAux.avg (AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j false)))
      linarith
    have him_bd : |Z.im| ≤
        8 * Real.sqrt (((2 * H : ℕ) : ℝ) * (1 + Real.log ((2 * H : ℕ) : ℝ))) + 1 := by
      rw [hZ_im]
      have hdev := hone l u q r j true (by omega) huN hq1 hqN (by omega) hj_lt
      have havg := AlpogeWangSingletonReflectionAux.abs_avg_linSum_le hH ha'
        (AlpogeWangSingletonReflectionAux.abs_trigWeight_le_one (2 * H) l u q r j true)
      have htri : |AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j true) ω| ≤
          |AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j true) ω -
            AlpogeWangSingletonReflectionAux.avg (AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j true))| +
          |AlpogeWangSingletonReflectionAux.avg (AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j true))| := by
        simpa using abs_add_le
          (AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j true) ω -
            AlpogeWangSingletonReflectionAux.avg (AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j true)))
          (AlpogeWangSingletonReflectionAux.avg (AlpogeWangSingletonReflectionAux.linSum H a
            (AlpogeWangSingletonReflectionAux.trigWeight (2 * H) l u q r j true)))
      linarith
    have hZ_norm : ‖Z‖ ≤ |Z.re| + |Z.im| := Complex.norm_le_abs_re_add_abs_im Z
    have horig : ‖∑ n ∈ S, ((b n - a n : ℝ) : ℂ) *
          AlpogeWangSingletonReflectionAux.eFun ((n : ℝ) * α)‖ ≤ ‖Z‖ + 1 := by
      have htr := norm_add_le
        ((∑ n ∈ S, ((b n - a n : ℝ) : ℂ) *
          AlpogeWangSingletonReflectionAux.eFun ((n : ℝ) * α)) - Z) Z
      simp only [sub_add_cancel] at htr
      linarith
    change ‖∑ n ∈ S, ((b n - a n : ℝ) : ℂ) *
        AlpogeWangSingletonReflectionAux.eFun ((n : ℝ) * α)‖ ≤
      100 * Real.sqrt (((2 * H : ℕ) : ℝ) * (1 + Real.log ((2 * H : ℕ) : ℝ)))
    linarith
  · intro plus s hs
    change |AlpogeWangSingletonReflectionAux.corrDef (2 * H) b plus s -
        AlpogeWangSingletonReflectionAux.corrDef (2 * H) a plus s| ≤
      100 * Real.sqrt (((2 * H : ℕ) : ℝ) * (1 + Real.log ((2 * H : ℕ) : ℝ)))
    by_cases hmem : s ∈ Finset.Icc (-((2 * H : ℕ) : ℤ)) (2 * ((2 * H : ℕ) : ℤ))
    · have hdev := htwo plus s hmem
      have havg := AlpogeWangSingletonReflectionAux.abs_avg_corrDef_sub_le ha' plus s hs
      have htri : |AlpogeWangSingletonReflectionAux.corrDef (2 * H) b plus s -
            AlpogeWangSingletonReflectionAux.corrDef (2 * H) a plus s| ≤
          |AlpogeWangSingletonReflectionAux.corrDef (2 * H) b plus s -
            AlpogeWangSingletonReflectionAux.avg (fun ω' : Fin (H - 1) → Bool =>
              AlpogeWangSingletonReflectionAux.corrDef (2 * H)
                (AlpogeWangSingletonReflectionAux.weight H a ω') plus s)| +
          |AlpogeWangSingletonReflectionAux.avg (fun ω' : Fin (H - 1) → Bool =>
              AlpogeWangSingletonReflectionAux.corrDef (2 * H)
                (AlpogeWangSingletonReflectionAux.weight H a ω') plus s) -
            AlpogeWangSingletonReflectionAux.corrDef (2 * H) a plus s| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le
          (AlpogeWangSingletonReflectionAux.corrDef (2 * H) b plus s -
            AlpogeWangSingletonReflectionAux.avg (fun ω' : Fin (H - 1) → Bool =>
              AlpogeWangSingletonReflectionAux.corrDef (2 * H)
                (AlpogeWangSingletonReflectionAux.weight H a ω') plus s))
          (AlpogeWangSingletonReflectionAux.avg (fun ω' : Fin (H - 1) → Bool =>
              AlpogeWangSingletonReflectionAux.corrDef (2 * H)
                (AlpogeWangSingletonReflectionAux.weight H a ω') plus s) -
            AlpogeWangSingletonReflectionAux.corrDef (2 * H) a plus s)
      linarith
    · rw [AlpogeWangSingletonReflectionAux.corrDef_eq_zero_of_not_mem (2 * H) b plus s hmem,
          AlpogeWangSingletonReflectionAux.corrDef_eq_zero_of_not_mem (2 * H) a plus s hmem,
          sub_self, abs_zero]
      linarith
