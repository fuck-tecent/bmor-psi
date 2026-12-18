import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic

open MeasureTheory Set Real
open scoped ComplexConjugate

noncomputable section
namespace Shift18

private theorem fw_int {μ : ℝ → ℝ} (_hμ : Continuous μ) (c : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) (hs : ∀ x : ℝ, g (x-c) = 0 → f x = 0) :
    Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c - 6) (b := c + 6))
  intro x hx
  by_contra h
  have h₁ : 6 ≤ |x-c| := by
    by_contra! ht
    exact h ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
  exact hx (hs x (g_zero (a_bounds.2.trans h₁)))

private theorem fw_weight_int {μ : ℝ → ℝ} (hμ : Continuous μ) (c : ℝ) :
    Integrable (fun x => g (x-c) * μ x) :=
  fw_int hμ c (by have hg := g_cont; fun_prop) (by
    intro x hx
    simp [hx])

private theorem fw_re (u : ℝ) : (e u).re = Real.cos u := by
  rw [e, mul_comm, Complex.exp_ofReal_mul_I_re]

private theorem fw_add (u v : ℝ) : e u * e v = e (u+v) := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem fw_neg (u : ℝ) : conj (e u) = e (-u) := by
  simp [e, ← Complex.exp_conj]

private theorem fw_real_int {μ : ℝ → ℝ} (hμ : Continuous μ) (c ω : ℝ) (z : ℂ) :
    Integrable (fun x => g (x-c) * μ x * (z * e (ω*(x-c))).re) := by
  have := g_cont
  have := e_cont
  apply fw_int hμ c
  · fun_prop
  · intro x hx
    simp [hx]

private theorem fw_real {μ : ℝ → ℝ} (hμ : Continuous μ) (c ω : ℝ) (z : ℂ) :
    (∫ x, g (x-c) * μ x * (z * e (ω*(x-c))).re) = (z * wave μ c ω).re := by
  rw [wave, ← integral_const_mul]
  let f := fun x => z * (((g (x-c) * μ x : ℝ) : ℂ) * e (ω*(x-c)))
  have hi : Integrable f := by
    apply fw_int hμ c
    · unfold f
      have he := e_cont
      have hg := g_cont
      fun_prop
    · intro x hx
      simp [f, hx]
  refine Eq.trans ?_ (integral_re hi)
  apply integral_congr_ae
  filter_upwards with x
  change _ = (z * (((g (x-c) * μ x : ℝ) : ℂ) * e (ω*(x-c)))).re
  rw [mul_left_comm]
  simp [Complex.mul_re]
  
private theorem fw_cos {μ : ℝ → ℝ} (hμ : Continuous μ) (c ω θ : ℝ) :
    (∫ x, g (x-c) * μ x * Real.cos (θ+ω*(x-c))) = (e θ * wave μ c ω).re := by
  simpa only [fw_add,fw_re] using fw_real hμ c ω (e θ)

private theorem fw_cos_int {μ : ℝ → ℝ} (hμ : Continuous μ) (c ω θ : ℝ) :
    Integrable (fun x => g (x-c) * μ x * Real.cos (θ+ω*(x-c))) := by
  simpa only [fw_add,fw_re] using fw_real_int hμ c ω (e θ)

private theorem fw_major (u : ℝ) :
    4917 * Real.cos u ≤ 4325 + 1408 * Real.cos (4*u) - 816 * Real.cos (5*u) := by
  have h₅ : Real.cos (5*u) =
      2 * Real.cos (4*u) * Real.cos u - Real.cos (3*u) := by
    have h := Real.cos_add_cos (5*u) (3*u)
    rw [show (5*u+3*u)/2 = 4*u by ring, show (5*u-3*u)/2 = u by ring] at h
    exact eq_sub_of_add_eq h
  let x := Real.cos u
  have h₄ : Real.cos (4*u) = 2 * (2*x^2-1)^2 - 1 := by
    rw [show 4*u = 2*(2*u) by ring, Real.cos_two_mul, Real.cos_two_mul]
  rw [h₅, h₄, Real.cos_three_mul]
  change 4917*x ≤ 4325+1408*(2*(2*x^2-1)^2-1) -
    816*(2*(2*(2*x^2-1)^2-1)*x - (4*x^3-3*x))
  have hp : 0 ≤ 816*x^2 + 1336*x + 637 := by
    nlinarith only [sq_nonneg (204*x+167)]
  have ht := mul_nonneg (mul_nonneg (sub_nonneg.mpr (show x ≤ 1 from Real.cos_le_one _))
    (sq_nonneg (4*x-3))) hp
  linarith only [ht]

theorem harmonic (μ : ℝ → ℝ) (c ω : ℝ) (hμ : Continuous μ) (hp : ∀ x, 0 ≤ μ x)
    (hm : 0 < M μ c) (hw : 89/100*M μ c ≤ ‖wave μ c ω‖) :
    ∃ k ∈ Finset.Icc (4:ℕ) 30, 1/1000*M μ c ≤ ‖wave μ c (k*ω)‖ := by
  by_contra! hn
  have h4 := hn 4 (by decide)
  have h5 := hn 5 (by decide)
  norm_num at h4 h5
  let θ := -(wave μ c ω).arg
  have hθ : e θ * wave μ c ω = (‖wave μ c ω‖:ℂ) := by
    have h1 : (‖wave μ c ω‖:ℂ) * e (-θ) = wave μ c ω := by
      rw [e, mul_comm Complex.I]
      simp [θ]
    calc
      _ = e θ * ((‖wave μ c ω‖:ℂ) * e (-θ)) := congrArg (e θ * ·) h1.symm
      _ = _ := by rw [mul_left_comm, fw_add, add_neg_cancel]; simp [e]
  have h₀ := fw_weight_int hμ c
  have H := integral_mono ((fw_cos_int hμ c ω θ).const_mul 4917)
    (((h₀.const_mul 4325).add ((fw_cos_int hμ c (4*ω) (4*θ)).const_mul 1408)).sub
      ((fw_cos_int hμ c (5*ω) (5*θ)).const_mul 816)) (by
        intro x
        simp only [Pi.sub_apply, Pi.add_apply]
        have h := mul_le_mul_of_nonneg_left (fw_major (θ + ω*(x-c)))
          (mul_nonneg (g_range (x-c)).1 (hp x))
        rw [show 4*(θ + ω*(x-c)) = 4*θ+4*ω*(x-c) by ring,
            show 5*(θ + ω*(x-c)) = 5*θ+5*ω*(x-c) by ring] at h
        linarith only [h])
  erw [integral_sub ((h₀.const_mul 4325).add ((fw_cos_int hμ c (4*ω) (4*θ)).const_mul 1408))
       ((fw_cos_int hμ c (5*ω) (5*θ)).const_mul 816),
      integral_add (h₀.const_mul 4325) ((fw_cos_int hμ c (4*ω) (4*θ)).const_mul 1408)] at H
  simp only [integral_const_mul, fw_cos hμ, hθ, Complex.ofReal_re] at H
  have h₄ := (Complex.abs_re_le_norm (e (4*θ) * wave μ c (4*ω)))
  have h₅ := (Complex.abs_re_le_norm (e (5*θ) * wave μ c (5*ω)))
  rw [norm_mul,e_norm,one_mul] at h₄ h₅
  unfold M at *
  linarith only [h4,h5,H,hm,hw,(abs_le.mp h₄).2,(abs_le.mp h₅).1]

private theorem fw_pow (u : ℝ) (k : ℕ) : e (↑k * u) = e u ^ k := by
  rw [e, e, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem fw_sum_cos (u : ℝ) (m n : ℕ) {b : ℝ} (hb : 0 < b)
    (h : b ≤ 1 - Real.cos u) :
    ∑ k ∈ Finset.range m, Real.cos (↑(k+(n+1) : ℕ) * u) ≤ 2 / b := by
  have h₀ : b ≤ ‖e u - 1‖ := by
    have H := (neg_le_abs (e u - 1).re).trans (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.one_re,fw_re] at H
    linarith
  have H : ‖(∑ k ∈ Finset.range m, e u ^ k)‖ ≤ 2 / b := by
    apply (le_div_iff₀ hb).mpr
    refine (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)).trans ?_
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by simp [norm_pow,e_norm]; norm_num)
  have h₁ := (le_abs_self ((∑ k ∈ Finset.range m, e u ^ k) * e u ^ (n+1)).re).trans
    (Complex.abs_re_le_norm _)
  rw [norm_mul,norm_pow,e_norm,one_pow, mul_one,Finset.sum_mul,Complex.re_sum] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans H)
  apply Finset.sum_congr rfl
  intro k _
  rw [← pow_add, ← fw_pow,fw_re]

private theorem fw_sum_upper {r d b : ℝ} {m n : ℕ} (hd : 0 < d)
    (hd' : d ≤ 1/100) (hb : 0 < b) (hbr : b = 1-Real.cos (d*min r 1))
    (hr : 0 < r) (hm : 2 / b ≤ (m:ℝ)/100)
    {x y c : ℝ} (hx : |x-c| ≤ 6) (hy : |y-c| ≤ 6) (hxy : x ∉ Icc (y-r) (y+r)) :
    ∑ k ∈ Finset.range m, Real.cos (↑(k+(n+1) : ℕ) * (d*(x-y))) ≤ (m:ℝ)/100 := by
  have hu : d * min r 1 ≤ |d*(x-y)| := by
    rw [abs_mul, abs_of_pos hd]
    refine mul_le_mul_of_nonneg_left ((min_le_left r 1).trans ?_) hd.le
    by_contra! h
    exact hxy ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  have hv : |d*(x-y)| ≤ π := by
    rw [abs_mul, abs_of_pos hd]
    have ht : |x-y| ≤ 12 := by
      obtain ⟨x₁,x₂⟩ := abs_le.mp hx
      obtain ⟨y₁,y₂⟩ := abs_le.mp hy
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (mul_le_mul hd' ht (abs_nonneg _) (by norm_num)).trans (by linarith [Real.pi_gt_three])
  apply le_trans _ hm
  apply fw_sum_cos _ _ _ hb
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hv hu
  rw [Real.cos_abs] at h
  linarith

private theorem fw_pair {r d b : ℝ} {m : ℕ} (n : ℕ) (hd : 0 < d)
    (hd' : d ≤ 1/100) (hb : 0 < b) (hbr : b = 1-Real.cos (d*min r 1))
    (hr : 0 < r) (hm : 2 / b ≤ (m:ℝ)/100)
    {μ : ℝ → ℝ} {c y : ℝ} (hμ : Continuous μ) (hp : ∀ x, 0 ≤ μ x)
    (hy : |y-c| ≤ 6)
    (hc : (∫ x in Icc (y-r) (y+r), g (x-c)*μ x) ≤ 78/100*M μ c) :
    ∑ k ∈ Finset.range m, (conj (wave μ c (↑(k+(n+1):ℕ)*d)) *
      e ((↑(k+(n+1):ℕ)*d)*(y-c))).re ≤ 79/100*m*M μ c := by
  let W := fun x => g (x-c) * μ x
  let ω : ℕ → ℝ := fun k => ↑(k+(n+1):ℕ)*d
  let I := Icc (y-r) (y+r)
  let F := fun (k : ℕ) (x : ℝ) =>
    W x * Real.cos (-(ω k*(y-c)) + ω k*(x-c))
  have hi : ∀ k ∈ Finset.range m, Integrable (F k) :=
    fun k _ => fw_cos_int hμ c (ω k) (-(ω k*(y-c)))
  have hI : MeasurableSet I := measurableSet_Icc
  have hw : Integrable W := fw_weight_int hμ c
  have hf : ∀ x : ℝ, ∑ k ∈ Finset.range m, F k x =
        W x * ∑ k ∈ Finset.range m, Real.cos (↑(k+(n+1) : ℕ) * (d*(x-y))) := by
    intro x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold F ω
    congr 2
    ring
  have H := integral_mono (integrable_finsetSum _ hi)
    ((hw.const_mul (m/100:ℝ)).add ((hw.indicator hI).const_mul (m:ℝ))) (by
      intro x
      simp only [Pi.add_apply,hf]
      have h₁ : 0 ≤ W x := mul_nonneg (g_range _).1 (hp x)
      by_cases h : x ∈ I
      · rw [indicator_of_mem h]
        have hs : ∑ k ∈ Finset.range m, Real.cos (↑(k+(n+1) : ℕ) * (d*(x-y))) ≤ m := by
          apply (Finset.sum_le_sum (fun _ _ => Real.cos_le_one _)).trans
          simp
        nlinarith only [mul_le_mul_of_nonneg_left hs h₁, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h₁]
      rw [indicator_of_notMem h, mul_zero, add_zero, mul_comm (m/100:ℝ)]
      by_cases hx : |x-c| ≤ 6
      · exact mul_le_mul_of_nonneg_left (fw_sum_upper hd hd' hb hbr hr hm hx hy h) h₁
      · simp [W, g_zero (a_bounds.2.trans (not_le.mp hx).le)])
  erw [integral_finsetSum _ hi, integral_add (hw.const_mul (m/100:ℝ))
    ((hw.indicator hI).const_mul (m:ℝ)), integral_const_mul, integral_const_mul,
      integral_indicator hI] at H
  change (∫ x in I, W x) ≤ _ at hc
  refine le_trans (le_of_eq ?_) (H.trans ?_)
  · apply Finset.sum_congr rfl
    intro k _
    unfold F W
    rw [fw_cos hμ, ← Complex.conj_re (e _ * wave _ _ _), map_mul, fw_neg, neg_neg, mul_comm]
  · change _ + _ ≤ 79/100*m*(∫ x, W x)
    change _ ≤ 78/100*(∫ x, W x) at hc
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m)]

theorem detune_step (r d : ℝ) (n : ℕ) (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ 1/100) :
    ∃ m : ℕ, n ≤ m ∧ ∀ (μ : ℝ → ℝ) (c : ℝ), Continuous μ → (∀ x, 0 ≤ μ x) →
      0 < M μ c → (∀ y : ℝ, (∫ x in Icc (y-r) (y+r), g (x-c)*μ x) ≤ 78/100*M μ c) →
      ∃ k ∈ Finset.Icc (n+1) m, ‖wave μ c ((k:ℝ)*d)‖ ≤ 89/100*M μ c := by
  let b := 1 - Real.cos (d*min r 1)
  have hb : 0 < b := by
    have ht : d*min r 1 ≤ π := by
      exact (mul_le_mul hd' (min_le_right r 1) (by positivity) (by norm_num)).trans
        (by linarith [Real.pi_gt_three])
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) ht (by positivity)
    rw [Real.cos_zero] at h
    exact sub_pos.mpr h
  obtain ⟨m,hm⟩ := exists_nat_gt (100*(2/b))
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hmb : 2/b ≤ (m:ℝ)/100 := by linarith
  refine ⟨m+n, by omega, ?_⟩
  intro μ c hμ hp hM hc
  let ω : ℕ → ℝ := fun k => ↑(k+(n+1):ℕ)*d
  let W := fun x => g (x-c) * μ x
  let F := fun (k : ℕ) (y : ℝ) =>
    W y * (conj (wave μ c (ω k)) * e (ω k*(y-c))).re
  have hi : ∀ k ∈ Finset.range m, Integrable (F k) :=
    fun k _ => fw_real_int hμ c (ω k) (conj (wave μ c (ω k)))
  have hw : Integrable W := fw_weight_int hμ c
  have H := integral_mono (integrable_finsetSum _ hi)
    (hw.const_mul (79/100*m*M μ c)) (by
      intro y
      change (∑ k ∈ Finset.range m, F k y) ≤ 79/100*m*M μ c * W y
      unfold F
      rw [← Finset.mul_sum, mul_comm (79/100*m*M μ c)]
      by_cases hy : |y-c| ≤ 6
      · exact mul_le_mul_of_nonneg_left (fw_pair n hd hd' hb rfl hr hmb hμ hp hy (hc y))
          (mul_nonneg (g_range _).1 (hp y))
      · simp [W, g_zero (a_bounds.2.trans (not_le.mp hy).le)])
  rw [integral_finsetSum _ hi, integral_const_mul] at H
  change (∑ k ∈ Finset.range m, ∫ y, F k y) ≤ 79/100*m*M μ c * M μ c at H
  by_contra! hn
  have hl : ∀ k ∈ Finset.range m, (89/100*M μ c)^2 ≤ (∫ y, F k y) := by
    intro k hk
    have hkm := Finset.mem_range.mp hk
    have h := hn (k+(n+1)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    unfold F W
    rw [fw_real hμ, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact pow_le_pow_left₀ (by positivity) h.le _
  have H' := (Finset.sum_le_sum hl).trans H
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H'
  linarith only [H', mul_pos hm' (sq_pos_of_pos hM)]

end Shift18
