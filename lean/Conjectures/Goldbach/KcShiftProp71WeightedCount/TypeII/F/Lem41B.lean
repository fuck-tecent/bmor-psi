import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41A

/-! Lemma 4.1, part B: the function `k(s, d) = K_λ(e^(s+d/2), e^(s-d/2))` (paper p. 24 to 25),
its support (`-1 ≤ s ≤ 4`, `|d| ≤ 10/|Ξ|`) and the bounds for the eighth derivatives of its
slices: `≪ Λ^8` in `s` and `≪ (Λ |Ξ|)^8` in `d`. -/

namespace KcShiftTII.L41

open Complex MeasureTheory

theorem ee_eq (lamv g : ℝ) :
    ee (lamv * g) = Complex.exp (I * ((2 * Real.pi * lamv * g : ℝ) : ℂ)) := by
  unfold ee; congr 1; push_cast; ring

/-- A slice of the archimedean factor. -/
noncomputable def slice (ψ ρ : ℝ → ℝ) (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((ψ (G t) * ρ (H₁ t) * ρ (H₂ t) : ℝ) : ℂ) * ee (lamv * G t)

theorem slice_eq (ψ ρ : ℝ → ℝ) (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ) :
    slice ψ ρ lamv G H₁ H₂ = fun t =>
      ((fun v : ℝ => ((ψ v : ℝ) : ℂ)) ∘ G) t * ((fun v : ℝ => ((ρ v : ℝ) : ℂ)) ∘ H₁) t *
        ((fun v : ℝ => ((ρ v : ℝ) : ℂ)) ∘ H₂) t *
        ((fun u : ℝ => Complex.exp (I * (u : ℂ))) ∘ (fun t => 2 * Real.pi * lamv * G t)) t := by
  funext t
  simp only [slice, Function.comp, ee_eq]
  push_cast
  ring

theorem contDiff_ofReal_comp (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => ((f v : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

/-- The eighth derivative of a slice at a point with bounds for the inner derivatives. -/
theorem slice_bd (ψ ρ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (Mψ Mρ : ℝ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ)
    (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁)
    (hH₂ : ContDiff ℝ (⊤ : ℕ∞) H₂) (t D₁ D₂ D₃ : ℝ) (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) (h3 : 0 ≤ D₃)
    (hGd : ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i G t‖ ≤ D₁ ^ i)
    (hG2 : ∀ i, 1 ≤ i → i ≤ 8 →
      ‖iteratedFDeriv ℝ i (fun u => 2 * Real.pi * lamv * G u) t‖ ≤ D₂ ^ i)
    (hH₁d : ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i H₁ t‖ ≤ D₃ ^ i)
    (hH₂d : ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i H₂ t‖ ≤ D₃ ^ i) :
    ‖iteratedDeriv 8 (slice ψ ρ lamv G H₁ H₂) t‖ ≤
      ((Nat.factorial 8 : ℝ) * Mψ) * ((Nat.factorial 8 : ℝ) * Mρ) *
        ((Nat.factorial 8 : ℝ) * Mρ) * ((Nat.factorial 8 : ℝ) * 1) * (D₁ + D₃ + D₃ + D₂) ^ 8 := by
  rw [slice_eq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have cg₁ := contDiff_ofReal_comp ψ hψ
  have cg₂ := contDiff_ofReal_comp ρ hρ
  have cL : ContDiff ℝ (⊤ : ℕ∞) (fun t => 2 * Real.pi * lamv * G t) := contDiff_const.mul hG
  have b1 : Bd ((fun v : ℝ => ((ψ v : ℝ) : ℂ)) ∘ G) 8 ((Nat.factorial 8 : ℝ) * Mψ) D₁ t :=
    Bd.comp cg₁ hG le_rfl (fun i hi => by rw [norm_iteratedFDeriv_ofReal ψ hψ]; exact hψb i hi _)
      hGd hMψ h1
  have b2 : Bd ((fun v : ℝ => ((ρ v : ℝ) : ℂ)) ∘ H₁) 8 ((Nat.factorial 8 : ℝ) * Mρ) D₃ t :=
    Bd.comp cg₂ hH₁ le_rfl (fun i hi => by rw [norm_iteratedFDeriv_ofReal ρ hρ]; exact hρb i hi _)
      hH₁d hMρ h3
  have b3 : Bd ((fun v : ℝ => ((ρ v : ℝ) : ℂ)) ∘ H₂) 8 ((Nat.factorial 8 : ℝ) * Mρ) D₃ t :=
    Bd.comp cg₂ hH₂ le_rfl (fun i hi => by rw [norm_iteratedFDeriv_ofReal ρ hρ]; exact hρb i hi _)
      hH₂d hMρ h3
  have b4 : Bd ((fun u : ℝ => Complex.exp (I * (u : ℂ))) ∘ (fun t => 2 * Real.pi * lamv * G t)) 8
      ((Nat.factorial 8 : ℝ) * 1) D₂ t :=
    Bd.comp contDiff_expI cL le_rfl (fun i _ => by rw [norm_iteratedFDeriv_expI]) hG2
      zero_le_one h2
  have hf8 : (0 : ℝ) ≤ (Nat.factorial 8 : ℝ) := by positivity
  have c1 := cg₁.comp hG
  have c2 := cg₂.comp hH₁
  have c3 := cg₂.comp hH₂
  have c4 := contDiff_expI.comp cL
  have b12 := Bd.mul c1 c2 b1 b2 h1 h3 (by positivity) (by positivity)
  have b123 := Bd.mul (c1.mul c2) c3 b12 b3 (by positivity) h3 (by positivity) (by positivity)
  have b1234 := Bd.mul ((c1.mul c2).mul c3) c4 b123 b4 (by positivity) h2 (by positivity)
    (by positivity)
  exact b1234 8 le_rfl

theorem slice_supp (ψ ρ : ℝ → ℝ) (hψ : IsCutoff ψ) (hρ : IsRho ρ) (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ)
    (t : ℝ) (h : slice ψ ρ lamv G H₁ H₂ t ≠ 0) :
    |G t| < 5 ∧ 1 / 2 < H₁ t ∧ H₁ t < 32 ∧ 1 / 2 < H₂ t ∧ H₂ t < 32 := by
  have hne : ψ (G t) * ρ (H₁ t) * ρ (H₂ t) ≠ 0 := by
    intro h0; apply h; simp only [slice, h0, Complex.ofReal_zero, zero_mul]
  have a1 : ψ (G t) ≠ 0 := fun h0 => hne (by rw [h0]; ring)
  have a2 : ρ (H₁ t) ≠ 0 := fun h0 => hne (by rw [h0]; ring)
  have a3 : ρ (H₂ t) ≠ 0 := fun h0 => hne (by rw [h0]; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hc; push Not at hc; exact a1 (hψ.2.2.1 _ hc)
  · by_contra hc; push Not at hc; exact a2 (hρ.2.2.2 _ (Or.inl hc))
  · by_contra hc; push Not at hc; exact a2 (hρ.2.2.2 _ (Or.inr hc))
  · by_contra hc; push Not at hc; exact a3 (hρ.2.2.2 _ (Or.inl hc))
  · by_contra hc; push Not at hc; exact a3 (hρ.2.2.2 _ (Or.inr hc))

theorem slice_tsupp (ψ ρ : ℝ → ℝ) (hψ : IsCutoff ψ) (hρ : IsRho ρ) (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ)
    (hG : Continuous G) (hH₁ : Continuous H₁) (hH₂ : Continuous H₂) (t : ℝ)
    (ht : t ∈ tsupport (slice ψ ρ lamv G H₁ H₂)) :
    |G t| ≤ 5 ∧ H₁ t ≤ 32 ∧ H₂ t ≤ 32 := by
  have hcl : IsClosed {t : ℝ | |G t| ≤ 5 ∧ H₁ t ≤ 32 ∧ H₂ t ≤ 32} := by
    show IsClosed ({t : ℝ | |G t| ≤ 5} ∩ ({t : ℝ | H₁ t ≤ 32} ∩ {t : ℝ | H₂ t ≤ 32}))
    exact IsClosed.inter (isClosed_le (continuous_abs.comp hG) continuous_const)
      (IsClosed.inter (isClosed_le hH₁ continuous_const) (isClosed_le hH₂ continuous_const))
  have hsub : tsupport (slice ψ ρ lamv G H₁ H₂) ⊆
      {t : ℝ | |G t| ≤ 5 ∧ H₁ t ≤ 32 ∧ H₂ t ≤ 32} := by
    apply closure_minimal _ hcl
    intro y hy
    obtain ⟨a1, -, a3, -, a5⟩ := slice_supp ψ ρ hψ hρ lamv G H₁ H₂ y hy
    exact ⟨a1.le, a3.le, a5.le⟩
  exact hsub ht

/-- The eighth derivative of a slice everywhere, given the inner bounds on the region. -/
theorem slice8 (ψ ρ : ℝ → ℝ) (hψ : IsCutoff ψ) (hρ : IsRho ρ) (Mψ Mρ : ℝ) (hMψ : 0 ≤ Mψ)
    (hMρ : 0 ≤ Mρ) (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ)
    (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁)
    (hH₂ : ContDiff ℝ (⊤ : ℕ∞) H₂) (D₁ D₂ D₃ : ℝ) (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) (h3 : 0 ≤ D₃)
    (hreg : ∀ t, |G t| ≤ 5 → H₁ t ≤ 32 → H₂ t ≤ 32 →
      (∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i G t‖ ≤ D₁ ^ i) ∧
      (∀ i, 1 ≤ i → i ≤ 8 →
        ‖iteratedFDeriv ℝ i (fun u => 2 * Real.pi * lamv * G u) t‖ ≤ D₂ ^ i) ∧
      (∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i H₁ t‖ ≤ D₃ ^ i) ∧
      (∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i H₂ t‖ ≤ D₃ ^ i)) (t : ℝ) :
    ‖iteratedDeriv 8 (slice ψ ρ lamv G H₁ H₂) t‖ ≤
      ((Nat.factorial 8 : ℝ) * Mψ) * ((Nat.factorial 8 : ℝ) * Mρ) *
        ((Nat.factorial 8 : ℝ) * Mρ) * ((Nat.factorial 8 : ℝ) * 1) * (D₁ + D₃ + D₃ + D₂) ^ 8 := by
  by_cases ht : t ∈ tsupport (slice ψ ρ lamv G H₁ H₂)
  · obtain ⟨r1, r2, r3⟩ := slice_tsupp ψ ρ hψ hρ lamv G H₁ H₂ hG.continuous hH₁.continuous
      hH₂.continuous t ht
    obtain ⟨d1, d2, d3, d4⟩ := hreg t r1 r2 r3
    exact slice_bd ψ ρ hψ.1 hρ.1 Mψ Mρ hMψ hMρ hψb hρb lamv G H₁ H₂ hG hH₁ hH₂ t D₁ D₂ D₃
      h1 h2 h3 d1 d2 d3 d4
  · have h0 : iteratedFDeriv ℝ 8 (slice ψ ρ lamv G H₁ H₂) t = 0 := by
      by_contra hc
      exact ht (support_iteratedFDeriv_subset (𝕜 := ℝ) 8 hc)
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h0, norm_zero]
    positivity

/-- `exp` with slope one: all derivatives equal the function. -/
theorem iteratedDeriv_exp2_one (c₁ b₁ c₂ b₂ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => c₁ * Real.exp (1 * t + b₁) + c₂ * Real.exp (1 * t + b₂)) =
      fun t => c₁ * Real.exp (1 * t + b₁) + c₂ * Real.exp (1 * t + b₂) := by
  rw [iteratedDeriv_exp2]
  simp

theorem norm_iter_exp2_one (c₁ b₁ c₂ b₂ : ℝ) (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun t => c₁ * Real.exp (1 * t + b₁) + c₂ * Real.exp (1 * t + b₂)) t‖ =
      |c₁ * Real.exp (1 * t + b₁) + c₂ * Real.exp (1 * t + b₂)| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp2_one, Real.norm_eq_abs]

theorem le_pow_of_le {c D : ℝ} (hc : c ≤ D) (hD : 1 ≤ D) (i : ℕ) (hi : 1 ≤ i) : c ≤ D ^ i :=
  le_trans hc (le_self_pow₀ hD (by omega))

/-- The function `k`. -/
noncomputable def kk (ψ ρ : ℝ → ℝ) (Ξ lamv : ℝ) (q : ℝ × ℝ) : ℂ :=
  slice ψ ρ lamv (fun s => Ξ * (Real.exp (s + q.2 / 2) - Real.exp (s - q.2 / 2)))
    (fun s => Real.exp (s + q.2 / 2)) (fun s => Real.exp (s - q.2 / 2)) q.1

theorem norm_kk_le (ψ ρ : ℝ → ℝ) (hψ : IsCutoff ψ) (hρ : IsRho ρ) (Ξ lamv : ℝ) (q : ℝ × ℝ) :
    ‖kk ψ ρ Ξ lamv q‖ ≤ 1 := by
  simp only [kk, slice, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have he : ‖ee (lamv * (Ξ * (Real.exp (q.1 + q.2 / 2) - Real.exp (q.1 - q.2 / 2))))‖ = 1 := by
    rw [ee_eq, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [he, mul_one]
  have a1 := hψ.2.2.2.2 (Ξ * (Real.exp (q.1 + q.2 / 2) - Real.exp (q.1 - q.2 / 2)))
  have a2 := hρ.2.1 (Real.exp (q.1 + q.2 / 2))
  have a3 := hρ.2.1 (Real.exp (q.1 - q.2 / 2))
  rw [abs_of_nonneg a1.1, abs_of_nonneg a2.1, abs_of_nonneg a3.1]
  have := mul_le_mul a1.2 a2.2 a2.1 zero_le_one
  have := mul_le_mul this a3.2 a3.1 (by norm_num)
  linarith

theorem two_abs_le_exp_sub (x : ℝ) : 2 * |x| ≤ |Real.exp x - Real.exp (-x)| := by
  have key : ∀ y : ℝ, 0 ≤ y → 2 * y ≤ Real.exp y - Real.exp (-y) := by
    intro y hy
    have h1 := (Real.self_le_sinh_iff (x := y)).mpr hy
    rw [Real.sinh_eq] at h1
    linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have := key x hx
    exact le_trans this (le_abs_self _)
  · rw [abs_of_nonpos hx]
    have := key (-x) (by linarith)
    rw [neg_neg] at this
    rw [abs_sub_comm]
    exact le_trans this (le_abs_self _)

/-- The support of `k`: `-1 ≤ s ≤ 4` and `|d| ≤ 10/|Ξ|`. -/
theorem kk_supp (ψ ρ : ℝ → ℝ) (hψ : IsCutoff ψ) (hρ : IsRho ρ) (Ξ lamv : ℝ) (hΞ : 10 ≤ |Ξ|)
    (q : ℝ × ℝ) (h : kk ψ ρ Ξ lamv q ≠ 0) :
    -1 ≤ q.1 ∧ q.1 ≤ 4 ∧ |q.2| ≤ 10 / |Ξ| := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := slice_supp ψ ρ hψ hρ lamv _ _ _ q.1 h
  set s := q.1
  set d := q.2
  have e1 : Real.exp (s + d / 2) = Real.exp s * Real.exp (d / 2) := Real.exp_add _ _
  have e2 : Real.exp (s - d / 2) = Real.exp s * Real.exp (-(d / 2)) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hes : Real.exp s * Real.exp s = Real.exp (s + d / 2) * Real.exp (s - d / 2) := by
    rw [e1, e2]
    have : Real.exp (d / 2) * Real.exp (-(d / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [this]
  have hs0 : 0 < Real.exp s := Real.exp_pos s
  have hs1 : 1 / 2 < Real.exp s := by nlinarith
  have hs2 : Real.exp s < 32 := by nlinarith
  have he1 := Real.exp_one_gt_d9
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : Real.exp s < Real.exp (-1) := Real.exp_lt_exp.mpr hc
    have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  · by_contra hc
    push Not at hc
    have h1 : Real.exp 4 < Real.exp s := Real.exp_lt_exp.mpr hc
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    nlinarith
  · have hdiff : Real.exp (s + d / 2) - Real.exp (s - d / 2) =
        Real.exp s * (Real.exp (d / 2) - Real.exp (-(d / 2))) := by rw [e1, e2]; ring
    have hk := two_abs_le_exp_sub (d / 2)
    rw [abs_div, abs_two] at hk
    have hG : |Ξ| * (Real.exp s * |Real.exp (d / 2) - Real.exp (-(d / 2))|) < 5 := by
      rw [abs_mul, hdiff, abs_mul, abs_of_pos hs0] at a1; exact a1
    have hΞ0 : 0 < |Ξ| := by linarith
    rw [le_div_iff₀ hΞ0]
    have h4 : |d| / 2 * |Ξ| ≤ Real.exp s * |Real.exp (d / 2) - Real.exp (-(d / 2))| * |Ξ| := by
      apply mul_le_mul_of_nonneg_right _ hΞ0.le
      have h5 : |d| / 2 ≤ |Real.exp (d / 2) - Real.exp (-(d / 2))| / 2 := by linarith
      have h6 : 0 ≤ |Real.exp (d / 2) - Real.exp (-(d / 2))| := abs_nonneg _
      nlinarith
    nlinarith

end KcShiftTII.L41
