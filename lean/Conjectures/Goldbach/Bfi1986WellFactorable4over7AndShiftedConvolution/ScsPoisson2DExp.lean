import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsMasterBilin

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Exact `8/9` linear-exponent polytope closure and real-product evaluators (`ScsPoisson2DExp`).

Proves:
1. `scs_low_osc_exp_closure`: in low-oscillation (`F₀ ≤ x^(5 δ₀)`), `B_pa` alone closes `≤ 8/9 + 12 s`
   uniformly over all 4 regions of `P_need` without splitting `K_d ≤ L_d`.
2. `scs_high_osc_exp_closure`: in high-oscillation (`ε = -1`, `A*B*C > Z₀/32`, `F₀ ≤ P * x^(5 δ₀)`),
   `min(B_np, B_pa)` closes `≤ 8/9 + 12 s` uniformly (using `λ ∈ {0, 1/2, 1}` via `linarith`!).
3. `scs_exists_x0_X_le_exp_neg8`: universal `X ≤ Real.exp (-8)` threshold for `X ≤ C_X * x ^ (-α)`.
4. `scs_low_osc_bilin_eval_le` & `scs_high_osc_bilin_eval_le`: real-product lifts directly bounding
   `(√(A * j) / Q₀ * B * C) * min B_np B_pa` (and `/ F₀^(3/2)` in high-osc) by `C_ev * x^(8/9 + 20 * δ + 60 * δ₀)`!
-/

noncomputable section

namespace Bfi47Scs

open Real

/-! ### 1. Pure Linear Polytope Closure (`linarith`-Certified!) -/

/-- Low-oscillation exact `8/9` exponent closure (`B_pa` alone beats `8/9` in ALL 4 regions of `P`!). -/
theorem scs_low_osc_exp_closure
    {a b c q₀ g j h₁ d fm mm s : ℝ}
    (hs : 0 ≤ s)
    (_ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hg : 0 ≤ g) (hj : 0 ≤ j) (hj2g : j ≤ 2 * g) (_hgj : g + j ≤ 1 / 9)
    (habc_lo : 8 / 9 - s ≤ a + b + c) (habc_hi : a + b + c + g + j ≤ 1 + s)
    (_hq₀ : 0 ≤ q₀) (hq₀_hi : g + q₀ ≤ 1 / 2 + s) (_habq : 8 / 9 - s ≤ a + b + q₀)
    (_hh₁ : 0 ≤ h₁) (hh₁_hi : g + h₁ ≤ 2 / 3)
    (hd : 0 ≤ d) (_hfm : 0 ≤ fm) (_hfmm : fm ≤ mm)
    (hfc : d + fm + c ≤ q₀ + s) (hmb : d + mm + b ≤ q₀ + s)
    (_hfmbc : 2 * d + fm + mm + b + c ≤ 2 * q₀ + 2 * s) :
    let Qr := a + j
    let N := fm + mm
    let X_exp := (N + 2 * d + h₁ - Qr) / 2 - q₀
    let Y_exp := max 0 (-2 * X_exp)
    let pre := Qr / 2 - q₀ + b + c
    let P := max 0 (max (fm - Qr) (max (N - Qr) ((3 * fm + mm) / 2 - Qr)))
    let Qw := Qr + P
    let YL := max 0 (Y_exp + fm - Qw)
    let hol_pa := P / 2 + X_exp + a + max 0 (h₁ - Qr) / 2 + N / 2
    let reg_pa := P / 2 + max a ((h₁ + P) / 2) / 2 + (a + N) / 2
    let exc_pa := max a ((YL + h₁ + P) / 2) / 2 + (Qw + N) / 2
    X_exp ≤ -1 / 9 + 2 * s ∧
    pre + max hol_pa (max reg_pa exc_pa) ≤ 8 / 9 + 12 * s := by
  intro Qr N X_exp Y_exp pre P Qw YL hol_pa reg_pa exc_pa
  have hX_le : X_exp ≤ -1 / 9 + 2 * s := by
    dsimp only [X_exp, N, Qr]; linarith
  have hY_le : Y_exp ≤ -2 * X_exp + 4 * s := max_le (by linarith) (by linarith)
  refine ⟨hX_le, ?_⟩
  have hcore : ∀ P_val : ℝ, P = P_val →
      (P_val = 0 ∨ P_val = fm - Qr ∨ P_val = N - Qr ∨ P_val = (3 * fm + mm) / 2 - Qr) →
      pre + max hol_pa (max reg_pa exc_pa) ≤ 8 / 9 + 12 * s := fun P_val hPeq hPcase => by
    have hP0 : 0 ≤ P_val := hPeq ▸ le_max_left _ _
    have hPF : fm - Qr ≤ P_val := hPeq ▸ (le_max_left _ _).trans (le_max_right _ _)
    have hPN : N - Qr ≤ P_val := hPeq ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hP3 : (3 * fm + mm) / 2 - Qr ≤ P_val :=
      hPeq ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hYL_le : YL ≤ max 0 (-2 * X_exp + 4 * s + fm - (Qr + P_val)) := by
      dsimp only [YL, Qw]; rw [hPeq]; exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
    have hbound : pre + hol_pa ≤ 8 / 9 + 12 * s ∧ pre + reg_pa ≤ 8 / 9 + 12 * s ∧ pre + exc_pa ≤ 8 / 9 + 12 * s := by
      dsimp only [hol_pa, reg_pa, exc_pa, Qw]
      rw [hPeq]
      rcases hPcase with rfl | rfl | rfl | rfl
      · refine ⟨?_, ?_, ?_⟩
        · rcases le_total 0 (h₁ - Qr) with h | h <;>
            [rw [max_eq_right h]; rw [max_eq_left h]] <;>
            dsimp only [pre, X_exp, N, Qr] at * <;> linarith
        · rcases le_total a ((h₁ + 0) / 2) with h | h <;>
            [rw [max_eq_right h]; rw [max_eq_left h]] <;>
            dsimp only [pre, N, Qr] at * <;> linarith
        · have h1 : pre + max a ((YL + h₁ + 0) / 2) / 2 + (Qr + 0 + N) / 2 ≤
              max (pre + a / 2 + (Qr + N) / 2)
                (max (pre + h₁ / 4 + (Qr + N) / 2) (pre + (-2 * X_exp + 4 * s + fm - Qr + h₁) / 4 + (Qr + N) / 2)) := by
            have hYL' : YL ≤ max 0 (-2 * X_exp + 4 * s + fm - Qr) := by simpa only [add_zero] using hYL_le
            rcases le_total 0 (-2 * X_exp + 4 * s + fm - Qr) with hy | hy
            · rw [max_eq_right hy] at hYL'
              rcases le_total a ((YL + h₁ + 0) / 2) with h | h
              · rw [max_eq_right h]; exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
              · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
            · rw [max_eq_left hy] at hYL'
              rcases le_total a ((YL + h₁ + 0) / 2) with h | h
              · rw [max_eq_right h]; exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
              · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
          rw [← add_assoc]; refine h1.trans (max_le ?_ (max_le ?_ ?_)) <;> dsimp only [pre, X_exp, N, Qr] at * <;> linarith
      · refine ⟨?_, ?_, ?_⟩
        · rcases le_total 0 (h₁ - Qr) with h | h <;>
            [rw [max_eq_right h]; rw [max_eq_left h]] <;>
            dsimp only [pre, X_exp, N, Qr] at * <;> linarith
        · rcases le_total a ((h₁ + (fm - Qr)) / 2) with h | h <;>
            [rw [max_eq_right h]; rw [max_eq_left h]] <;>
            dsimp only [pre, N, Qr] at * <;> linarith
        · have h1 : pre + max a ((YL + h₁ + (fm - Qr)) / 2) / 2 + (Qr + (fm - Qr) + N) / 2 ≤
              max (pre + a / 2 + (fm + N) / 2)
                (max (pre + (h₁ + fm - Qr) / 4 + (fm + N) / 2)
                     (pre + (-2 * X_exp + 4 * s + fm - Qr + h₁) / 4 + (fm + N) / 2)) := by
            rcases le_total 0 (-2 * X_exp + 4 * s + fm - (Qr + (fm - Qr))) with hy | hy
            · rw [max_eq_right hy] at hYL_le
              rcases le_total a ((YL + h₁ + (fm - Qr)) / 2) with h | h
              · rw [max_eq_right h]; exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
              · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
            · rw [max_eq_left hy] at hYL_le
              rcases le_total a ((YL + h₁ + (fm - Qr)) / 2) with h | h
              · rw [max_eq_right h]; exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
              · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
          rw [← add_assoc]; refine h1.trans (max_le ?_ (max_le ?_ ?_)) <;> dsimp only [pre, X_exp, N, Qr] at * <;> linarith
      · refine ⟨?_, ?_, ?_⟩
        · rcases le_total 0 (h₁ - Qr) with h | h <;>
            [rw [max_eq_right h]; rw [max_eq_left h]] <;>
            dsimp only [pre, X_exp, N, Qr] at * <;> linarith
        · rcases le_total a ((h₁ + (N - Qr)) / 2) with h | h <;>
            [rw [max_eq_right h]; rw [max_eq_left h]] <;>
            dsimp only [pre, N, Qr] at * <;> linarith
        · have h1 : pre + max a ((YL + h₁ + (N - Qr)) / 2) / 2 + (Qr + (N - Qr) + N) / 2 ≤
              max (pre + a / 2 + N)
                (max (pre + (h₁ + N - Qr) / 4 + N)
                     (pre + (-2 * X_exp + 4 * s + fm - Qr + h₁) / 4 + N)) := by
            rcases le_total 0 (-2 * X_exp + 4 * s + fm - (Qr + (N - Qr))) with hy | hy
            · rw [max_eq_right hy] at hYL_le
              rcases le_total a ((YL + h₁ + (N - Qr)) / 2) with h | h
              · rw [max_eq_right h]; exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
              · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
            · rw [max_eq_left hy] at hYL_le
              rcases le_total a ((YL + h₁ + (N - Qr)) / 2) with h | h
              · rw [max_eq_right h]; exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
              · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
          rw [← add_assoc]; refine h1.trans (max_le ?_ (max_le ?_ ?_)) <;> dsimp only [pre, X_exp, N, Qr] at * <;> linarith
      · refine ⟨?_, ?_, ?_⟩
        · rcases le_total 0 (h₁ - Qr) with h | h <;>
            [rw [max_eq_right h]; rw [max_eq_left h]] <;>
            dsimp only [pre, X_exp, N, Qr] at * <;> linarith
        · rcases le_total a ((h₁ + ((3 * fm + mm) / 2 - Qr)) / 2) with h | h <;>
            [rw [max_eq_right h]; rw [max_eq_left h]] <;>
            dsimp only [pre, N, Qr] at * <;> linarith
        · have h1 : pre + max a ((YL + h₁ + ((3 * fm + mm) / 2 - Qr)) / 2) / 2 +
                (Qr + ((3 * fm + mm) / 2 - Qr) + N) / 2 ≤
              max (pre + a / 2 + ((3 * fm + mm) / 2 + N) / 2)
                (max (pre + (h₁ + (3 * fm + mm) / 2 - Qr) / 4 + ((3 * fm + mm) / 2 + N) / 2)
                     (pre + (-2 * X_exp + 4 * s + fm - Qr + h₁) / 4 + ((3 * fm + mm) / 2 + N) / 2)) := by
            rcases le_total 0 (-2 * X_exp + 4 * s + fm - (Qr + ((3 * fm + mm) / 2 - Qr))) with hy | hy
            · rw [max_eq_right hy] at hYL_le
              rcases le_total a ((YL + h₁ + ((3 * fm + mm) / 2 - Qr)) / 2) with h | h
              · rw [max_eq_right h]; exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
              · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
            · rw [max_eq_left hy] at hYL_le
              rcases le_total a ((YL + h₁ + ((3 * fm + mm) / 2 - Qr)) / 2) with h | h
              · rw [max_eq_right h]; exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
              · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
          rw [← add_assoc]; refine h1.trans (max_le ?_ (max_le ?_ ?_)) <;> dsimp only [pre, X_exp, N, Qr] at * <;> linarith
    rw [add_max, add_max]
    exact max_le hbound.1 (max_le hbound.2.1 hbound.2.2)
  rcases max_choice 0 (max (fm - Qr) (max (N - Qr) ((3 * fm + mm) / 2 - Qr))) with h1 | h1
  · exact hcore 0 h1 (Or.inl rfl)
  · rcases max_choice (fm - Qr) (max (N - Qr) ((3 * fm + mm) / 2 - Qr)) with h2 | h2
    · exact hcore (fm - Qr) (h1.trans h2) (Or.inr (Or.inl rfl))
    · rcases max_choice (N - Qr) ((3 * fm + mm) / 2 - Qr) with h3 | h3
      · exact hcore (N - Qr) (h1.trans (h2.trans h3)) (Or.inr (Or.inr (Or.inl rfl)))
      · exact hcore ((3 * fm + mm) / 2 - Qr) (h1.trans (h2.trans h3)) (Or.inr (Or.inr (Or.inr rfl)))

set_option maxHeartbeats 1200000 in
/-- High-oscillation exact `8/9` exponent closure (`min(B_np, B_pa) ≤ 8/9 + 12 s` via `λ ∈ {0, 1/2, 1}`!). -/
theorem scs_high_osc_exp_closure
    {a b c q₀ g j h₁ d f₀ fm mm s : ℝ}
    (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hg : 0 ≤ g) (hj : 0 ≤ j) (hj2g : j ≤ 2 * g) (hgj : g + j ≤ 1 / 9)
    (habc_lo : 1 - s ≤ a + b + c + g + j) (habc_hi : a + b + c + g + j ≤ 1 + s)
    (hq₀ : 0 ≤ q₀) (hq₀_hi : g + q₀ ≤ 1 / 2 + s) (habq : 8 / 9 - s ≤ a + b + q₀)
    (hh₁ : 0 ≤ h₁) (hh₁_hi : g + h₁ ≤ 2 / 3)
    (hd : 0 ≤ d) (hf₀ : 0 ≤ f₀) (hf₀_hi : f₀ ≤ 1 / 9 + s)
    (hfm : 0 ≤ fm) (hfmm : fm ≤ mm)
    (hfc : d + fm + c ≤ q₀ + f₀ + s) (hmb : d + mm + b ≤ q₀ + f₀ + s)
    (hsum_lo : 2 * q₀ - b - c + 2 * f₀ - 2 * s ≤ 2 * d + fm + mm) :
    let Qr := a + j
    let N := fm + mm
    let X_exp := (N + 2 * d + h₁ - Qr) / 2 - q₀
    let Y_exp := max 0 (-2 * X_exp)
    let pre := Qr / 2 - q₀ + b + c - 3 / 2 * f₀
    let P := max 0 (max (fm - Qr) (max (N - Qr) ((3 * fm + mm) / 2 - Qr)))
    let Qw := Qr + P
    let YL := max 0 (Y_exp + fm - Qw)
    let reg_np := max a (h₁ / 2) / 2 + (a + N) / 2 + max f₀ (max 0 (N - Qr) / 2)
    let exc_np := -4 * f₀ + max a ((Y_exp + h₁) / 2) / 2 + (a + max 0 (N - Qr) + N) / 2
    let reg_pa := P / 2 + max a ((h₁ + P) / 2) / 2 + (a + N) / 2 + f₀
    let exc_pa := -4 * f₀ + max a ((YL + h₁ + P) / 2) / 2 + (Qw + N) / 2
    X_exp ≤ -1 / 18 + 3 * s ∧
    pre + min (max reg_np exc_np) (max reg_pa exc_pa) ≤ 8 / 9 + 12 * s := by
  intro Qr N X_exp Y_exp pre P Qw YL reg_np exc_np reg_pa exc_pa
  have hX_le : X_exp ≤ -1 / 18 + 3 * s := by
    dsimp only [X_exp, N, Qr]; linarith
  have hY_le : Y_exp ≤ -2 * X_exp + 6 * s := max_le (by linarith) (by linarith)
  refine ⟨hX_le, ?_⟩
  have hreg_np_le : pre + reg_np ≤ 8 / 9 + 12 * s := by
    dsimp only [reg_np]
    have h0f : (0 : ℝ) / 2 ≤ f₀ := by linarith
    rcases le_total a (h₁ / 2) with h1 | h1 <;>
    rcases le_total 0 (N - Qr) with h2 | h2 <;>
    rcases le_total f₀ ((N - Qr) / 2) with h3 | h3 <;>
    (try rw [max_eq_right h1]
     try rw [max_eq_left h1]
     try rw [max_eq_right h2]
     try rw [max_eq_left h2]
     try rw [max_eq_right h3]
     try rw [max_eq_left h3]
     try rw [max_eq_left h0f]
     dsimp only [pre, N, Qr] at *; linarith)
  rw [add_min, add_max, add_max]
  by_cases hre : pre + exc_np ≤ pre + reg_np
  · exact (min_le_left _ _).trans ((max_le le_rfl hre).trans hreg_np_le)
  · have hmax_np : max (pre + reg_np) (pre + exc_np) = pre + exc_np := max_eq_right (le_of_not_ge hre)
    rw [hmax_np]
    by_cases haY : (Y_exp + h₁) / 2 ≤ a
    · refine (min_le_left _ _).trans ?_
      dsimp only [exc_np]; rw [max_eq_left haY]
      rcases le_total 0 (N - Qr) with h2 | h2 <;> [rw [max_eq_right h2]; rw [max_eq_left h2]] <;>
        dsimp only [pre, N, Qr] at * <;> linarith
    · have hexc_np_eq : pre + exc_np ≤ pre - 4 * f₀ + (-2 * X_exp + 6 * s + h₁) / 4 + (a + max 0 (N - Qr) + N) / 2 := by
        dsimp only [exc_np]; rw [max_eq_right (le_of_not_ge haY)]; linarith
      have hcore : ∀ P_val : ℝ, P = P_val →
          (P_val = 0 ∨ P_val = fm - Qr ∨ P_val = N - Qr ∨ P_val = (3 * fm + mm) / 2 - Qr) →
          min (pre + exc_np) (max (pre + reg_pa) (pre + exc_pa)) ≤ 8 / 9 + 12 * s := fun P_val hPeq hPcase => by
        have hP0 : 0 ≤ P_val := hPeq ▸ le_max_left _ _
        have hPF : fm - Qr ≤ P_val := hPeq ▸ (le_max_left _ _).trans (le_max_right _ _)
        have hPN : N - Qr ≤ P_val := hPeq ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        have hP3 : (3 * fm + mm) / 2 - Qr ≤ P_val :=
          hPeq ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        have hYL_le : YL ≤ max 0 (-2 * X_exp + 6 * s + fm - (Qr + P_val)) := by
          dsimp only [YL, Qw]; rw [hPeq]; exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
        have hmin_max : ∀ {A B C T : ℝ}, min A B ≤ T → min A C ≤ T → min A (max B C) ≤ T := fun {A B C T} hAB hAC => by
          rcases le_total B C with h | h
          · rw [max_eq_right h]; exact hAC
          · rw [max_eq_left h]; exact hAB
        have hhalf : ∀ {A B : ℝ}, min A B ≤ (A + B) / 2 := fun {A B} => by
          have h1 := min_le_left A B; have h2 := min_le_right A B; linarith
        refine hmin_max ?_ ?_
        · dsimp only [reg_pa]; rw [hPeq]
          rcases hPcase with rfl | rfl | rfl | rfl
          · refine (min_le_right _ _).trans ?_
            rcases le_total a ((h₁ + 0) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
              dsimp only [pre, N, Qr] at * <;> linarith
          · refine (min_le_right _ _).trans ?_
            rcases le_total a ((h₁ + (fm - Qr)) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
              dsimp only [pre, N, Qr] at * <;> linarith
          · refine hhalf.trans ?_
            have h1 : (pre + exc_np + (pre + ((N - Qr) / 2 + max a ((h₁ + (N - Qr)) / 2) / 2 + (a + N) / 2 + f₀))) / 2 ≤
                ((pre - 4 * f₀ + (-2 * X_exp + 6 * s + h₁) / 4 + (a + max 0 (N - Qr) + N) / 2) +
                 (pre + ((N - Qr) / 2 + max a ((h₁ + (N - Qr)) / 2) / 2 + (a + N) / 2 + f₀))) / 2 := by linarith
            refine h1.trans ?_
            rw [max_eq_right hP0]
            rcases le_total a ((h₁ + (N - Qr)) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
              dsimp only [pre, X_exp, N, Qr] at * <;> linarith
          · refine hhalf.trans ?_
            have h1 : (pre + exc_np + (pre + (((3 * fm + mm) / 2 - Qr) / 2 +
                  max a ((h₁ + ((3 * fm + mm) / 2 - Qr)) / 2) / 2 + (a + N) / 2 + f₀))) / 2 ≤
                ((pre - 4 * f₀ + (-2 * X_exp + 6 * s + h₁) / 4 + (a + max 0 (N - Qr) + N) / 2) +
                 (pre + (((3 * fm + mm) / 2 - Qr) / 2 +
                  max a ((h₁ + ((3 * fm + mm) / 2 - Qr)) / 2) / 2 + (a + N) / 2 + f₀))) / 2 := by linarith
            refine h1.trans ?_
            rcases le_total 0 (N - Qr) with h2 | h2 <;>
            rcases le_total a ((h₁ + ((3 * fm + mm) / 2 - Qr)) / 2) with h | h <;>
            (try rw [max_eq_right h2]
             try rw [max_eq_left h2]
             try rw [max_eq_right h]
             try rw [max_eq_left h]
             dsimp only [pre, X_exp, N, Qr] at *; linarith)
        · refine (min_le_right _ _).trans ?_
          dsimp only [exc_pa, Qw]; rw [hPeq]
          rcases hPcase with rfl | rfl | rfl | rfl
          · rcases le_total 0 (-2 * X_exp + 6 * s + fm - (Qr + 0)) with hy | hy
            · rw [max_eq_right hy] at hYL_le
              rcases le_total a ((YL + h₁ + 0) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
                dsimp only [pre, X_exp, N, Qr] at * <;> linarith
            · rw [max_eq_left hy] at hYL_le
              rcases le_total a ((YL + h₁ + 0) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
                dsimp only [pre, X_exp, N, Qr] at * <;> linarith
          · rcases le_total 0 (-2 * X_exp + 6 * s + fm - (Qr + (fm - Qr))) with hy | hy
            · rw [max_eq_right hy] at hYL_le
              rcases le_total a ((YL + h₁ + (fm - Qr)) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
                dsimp only [pre, X_exp, N, Qr] at * <;> linarith
            · rw [max_eq_left hy] at hYL_le
              rcases le_total a ((YL + h₁ + (fm - Qr)) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
                dsimp only [pre, X_exp, N, Qr] at * <;> linarith
          · rcases le_total 0 (-2 * X_exp + 6 * s + fm - (Qr + (N - Qr))) with hy | hy
            · rw [max_eq_right hy] at hYL_le
              rcases le_total a ((YL + h₁ + (N - Qr)) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
                dsimp only [pre, X_exp, N, Qr] at * <;> linarith
            · rw [max_eq_left hy] at hYL_le
              rcases le_total a ((YL + h₁ + (N - Qr)) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
                dsimp only [pre, X_exp, N, Qr] at * <;> linarith
          · rcases le_total 0 (-2 * X_exp + 6 * s + fm - (Qr + ((3 * fm + mm) / 2 - Qr))) with hy | hy
            · rw [max_eq_right hy] at hYL_le
              rcases le_total a ((YL + h₁ + ((3 * fm + mm) / 2 - Qr)) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
                dsimp only [pre, X_exp, N, Qr] at * <;> linarith
            · rw [max_eq_left hy] at hYL_le
              rcases le_total a ((YL + h₁ + ((3 * fm + mm) / 2 - Qr)) / 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
                dsimp only [pre, X_exp, N, Qr] at * <;> linarith
      rcases max_choice 0 (max (fm - Qr) (max (N - Qr) ((3 * fm + mm) / 2 - Qr))) with h1 | h1
      · exact hcore 0 h1 (Or.inl rfl)
      · rcases max_choice (fm - Qr) (max (N - Qr) ((3 * fm + mm) / 2 - Qr)) with h2 | h2
        · exact hcore (fm - Qr) (h1.trans h2) (Or.inr (Or.inl rfl))
        · rcases max_choice (N - Qr) ((3 * fm + mm) / 2 - Qr) with h3 | h3
          · exact hcore (N - Qr) (h1.trans (h2.trans h3)) (Or.inr (Or.inr (Or.inl rfl)))
          · exact hcore ((3 * fm + mm) / 2 - Qr) (h1.trans (h2.trans h3)) (Or.inr (Or.inr (Or.inr rfl)))

/-! ### 2. Log-Exponent Helpers & Universal `X ≤ Real.exp (-8)` -/

/-- Universal `X ≤ Real.exp (-8)` threshold for `X ≤ C_X * x ^ (-α)` with `α > 0`. -/
theorem scs_exists_x0_X_le_exp_neg8 {C_X α : ℝ} (hCX : 0 < C_X) (hα : 0 < α) :
    ∃ x₀ : ℝ, 2 ^ 18 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → C_X * x ^ (-α) ≤ Real.exp (-8) := by
  let x₀ : ℝ := max (2 ^ 18) ((C_X * Real.exp 8) ^ (1 / α))
  refine ⟨x₀, le_max_left _ _, fun x hx => ?_⟩
  have hx_pos : 0 < x := by have : (2 ^ 18 : ℝ) ≤ x₀ := le_max_left _ _; linarith
  have hbase : (C_X * Real.exp 8) ^ (1 / α) ≤ x := (le_max_right _ _).trans hx
  have hpow : C_X * Real.exp 8 ≤ x ^ α := by
    calc C_X * Real.exp 8 = ((C_X * Real.exp 8) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
      _ ≤ x ^ α := Real.rpow_le_rpow (by positivity) hbase hα.le
  rw [Real.rpow_neg hx_pos.le, Real.exp_neg]
  calc C_X * (x ^ α)⁻¹ ≤ C_X * (C_X * Real.exp 8)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) hCX.le
    _ = (Real.exp 8)⁻¹ := by field_simp [hCX.ne', (Real.exp_pos 8).ne']

private def scsLog (x u : ℝ) : ℝ := Real.log u / Real.log x

private theorem scs_rpow_log_div {x u : ℝ} (hx : 1 < x) (hu : 0 < u) :
    x ^ scsLog x u = u := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  dsimp only [scsLog]
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlogx.ne', Real.exp_log hu]

private theorem scs_log_div_le {x u v : ℝ} (hx : 1 < x) (hu : 0 < u) (huv : u ≤ v) :
    scsLog x u ≤ scsLog x v :=
  div_le_div_of_nonneg_right (Real.log_le_log hu huv) (Real.log_pos hx).le

private theorem scs_le_rpow_of_log_div_le {x u α : ℝ} (hx : 1 < x) (hu : 0 < u)
    (hle : scsLog x u ≤ α) : u ≤ x ^ α := by
  rw [← scs_rpow_log_div hx hu]
  exact Real.rpow_le_rpow_of_exponent_le hx.le hle

private theorem scs_log_div_mul {x u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    scsLog x (u * v) = scsLog x u + scsLog x v := by
  dsimp only [scsLog]; rw [Real.log_mul hu.ne' hv.ne', add_div]

private theorem scs_log_div_div {x u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    scsLog x (u / v) = scsLog x u - scsLog x v := by
  dsimp only [scsLog]; rw [Real.log_div hu.ne' hv.ne', sub_div]

private theorem scs_log_div_rpow {x u r : ℝ} (hu : 0 < u) :
    scsLog x (u ^ r) = r * scsLog x u := by
  dsimp only [scsLog]; rw [Real.log_rpow hu, mul_div_assoc]

private theorem scs_log_div_sqrt {x u : ℝ} (hu : 0 < u) :
    scsLog x (Real.sqrt u) = scsLog x u / 2 := by
  rw [Real.sqrt_eq_rpow, scs_log_div_rpow hu]; ring

private theorem scs_log_div_max {x u v : ℝ} (hx : 1 < x) (hu : 0 < u) (hv : 0 < v) :
    scsLog x (max u v) = max (scsLog x u) (scsLog x v) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right (scs_log_div_le hx hu h)]
  · rw [max_eq_left h, max_eq_left (scs_log_div_le hx hv h)]

private theorem scs_log_div_min {x u v : ℝ} (hx : 1 < x) (hu : 0 < u) (hv : 0 < v) :
    scsLog x (min u v) = min (scsLog x u) (scsLog x v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (scs_log_div_le hx hu h)]
  · rw [min_eq_right h, min_eq_right (scs_log_div_le hx hv h)]

private theorem scs_rpow_inv_two_sub_le {u δ x : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hu1 : 1 ≤ u) (hux : u ≤ x ^ (8 : ℕ)) (hx : 1 ≤ x) :
    u ^ ((1 : ℝ) / (2 - δ)) ≤ x ^ (8 * δ) * Real.sqrt u := by
  have hu_pos : 0 < u := by linarith
  have hexp_le : (1 : ℝ) / (2 - δ) ≤ 1 / 2 + δ := by
    have h2d : 0 < 2 - δ := by linarith
    rw [div_le_iff₀ h2d]; nlinarith only [hδ, hδ10]
  have h1 : u ^ ((1 : ℝ) / (2 - δ)) ≤ u ^ (1 / 2 + δ) := Real.rpow_le_rpow_of_exponent_le hu1 hexp_le
  rw [Real.rpow_add hu_pos, ← Real.sqrt_eq_rpow] at h1
  have h2 : u ^ δ ≤ x ^ (8 * δ) := by
    calc u ^ δ ≤ (x ^ (8 : ℕ)) ^ δ := Real.rpow_le_rpow hu_pos.le hux hδ.le
      _ = x ^ (8 * δ) := by rw [← Real.rpow_natCast x 8, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
  calc u ^ ((1 : ℝ) / (2 - δ)) ≤ Real.sqrt u * u ^ δ := h1
    _ ≤ Real.sqrt u * x ^ (8 * δ) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = x ^ (8 * δ) * Real.sqrt u := by ring

private theorem scs_rpow_half_add_le {u x M_exp δ : ℝ} (hδ : 0 < δ) (_hM : 0 ≤ M_exp)
    (hu_nn : 0 ≤ u) (hux : u ≤ x ^ M_exp) (hx : 1 ≤ x) :
    u ^ (1 / 2 + δ) ≤ x ^ (M_exp * δ) * Real.sqrt u := by
  by_cases hu0 : u = 0
  · subst hu0; rw [Real.zero_rpow (by linarith), Real.sqrt_zero, mul_zero]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
    rw [Real.rpow_add hu_pos, ← Real.sqrt_eq_rpow]
    have h1 : u ^ δ ≤ x ^ (M_exp * δ) := by
      calc u ^ δ ≤ (x ^ M_exp) ^ δ := Real.rpow_le_rpow hu_nn hux hδ.le
        _ = x ^ (M_exp * δ) := by rw [← Real.rpow_mul (by linarith)]
    calc Real.sqrt u * u ^ δ ≤ Real.sqrt u * x ^ (M_exp * δ) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = x ^ (M_exp * δ) * Real.sqrt u := by ring

/-! ### 3. Real-Product Lifts (`ScsMasterBilin` → `x ^ (8 / 9 + O(δ + δ₀))`) -/

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 1600000 in
/-- **Real-product lift for Low-Oscillation** (`F₀ ≤ x^(5 δ₀)`): bounds `X` and
`(√(A * j) / Q₀ * B * C) * B_pa` directly by `C_ev * x ^ (8/9 + 20 * δ + 60 * δ₀)`! -/
theorem scs_low_osc_bilin_eval_le :
    ∃ C_ev : ℝ, 0 < C_ev ∧
      ∀ {x δ δ₀ A B C Q₀ g j h₁ d F M A_c Q_r X : ℝ},
        2 ^ 18 ≤ x → 0 < δ → δ ≤ 1 / 10 → 0 ≤ δ₀ → δ₀ ≤ 1 / 100 →
        1 ≤ A → A ≤ B → B ≤ C →
        1 ≤ g → 1 ≤ j → j ≤ g ^ 2 → g * j ≤ x ^ ((1 : ℝ) / 9) →
        x ^ ((8 : ℝ) / 9) ≤ A * B * C → A * B * C ≤ 16 * (x / (g * j)) →
        1 ≤ Q₀ → g * Q₀ ≤ 8 * Real.sqrt x → x ^ ((8 : ℝ) / 9) ≤ A * B * Q₀ →
        1 ≤ h₁ → g * h₁ ≤ x ^ ((2 : ℝ) / 3) →
        1 ≤ d → 1 ≤ F → 1 ≤ M →
        d * F * B ≤ 64 * Q₀ * x ^ (5 * δ₀) →
        d * M * C ≤ 64 * Q₀ * x ^ (5 * δ₀) →
        0 ≤ A_c → A_c ≤ 4 * A →
        A * j / 4 ≤ Q_r → Q_r ≤ 4 * A * j →
        Real.sqrt (F * M * h₁ / (A * j)) / (Q₀ / d) ≤ X →
        X ≤ 64 * Real.sqrt (F * M * h₁ / (A * j)) / (Q₀ / d) →
        let F_min := min F M
        let M_max := max F M
        let Y_tot := max 1 ((4 * Real.pi / X) ^ 2)
        let P_need := max 1 (max (4 * F_min / Q_r) (max (F * M / Q_r) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q_r)))
        let Q_w := Q_r * P_need
        let Y_L_w := max 1 (Y_tot * F_min / Q_w)
        let B_pa :=
          Real.sqrt P_need * X * A_c * Real.sqrt (1 + h₁ / Q_r) * Real.sqrt (F * M) +
          Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) +
          Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)
        X ≤ 64 ^ 3 * x ^ (-1 / 9 + 10 * δ₀) ∧
        (Real.sqrt (A * j) / Q₀ * B * C) * B_pa ≤ C_ev * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀) := by
  refine ⟨10 ^ 8 * (64 : ℝ) ^ 12, by positivity, ?_⟩
  intro x δ δ₀ A B C Q₀ g j h₁ d F M A_c Q_r X
    hx hδ hδ10 hδ₀ hδ₀_le hA hAB hBC hg hj hj2g hgj hABC_lo hABC_hi hQ₀ hQ₀_hi hABQ
    hh₁ hh₁_hi hd hF hM hK_hi hL_hi hAc_nn hAc_le hQr_lo hQr_hi hX_lo hX_hi
    F_min M_max Y_tot P_need Q_w Y_L_w B_pa
  have hx1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hC_pos : 0 < C := by linarith
  have hg_pos : 0 < g := by linarith
  have hj_pos : 0 < j := by linarith
  have hQ0_pos : 0 < Q₀ := by linarith
  have hh1_pos : 0 < h₁ := by linarith
  have hd_pos : 0 < d := by linarith
  have hF_pos : 0 < F := by linarith
  have hM_pos : 0 < M := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hFmin1 : 1 ≤ F_min := le_min hF hM
  have hFmin_pos : 0 < F_min := by linarith
  have hMmax1 : 1 ≤ M_max := hF.trans (le_max_left _ _)
  have hMmax_pos : 0 < M_max := by linarith
  have hFmin_le : F_min ≤ M_max := min_le_max
  have hFM_eq : F_min * M_max = F * M := min_mul_max F M
  have hLx : ∀ r : ℝ, scsLog x (x ^ r) = r := fun r => by
    unfold scsLog; rw [Real.log_rpow hx_pos, mul_div_cancel_right₀ _ hlogx_pos.ne']
  set s : ℝ := scsLog x 64 + 5 * δ₀
  have hs_nn : 0 ≤ s := add_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hlogx_pos.le) (by linarith)
  have hL_64s : ∀ k : ℕ, x ^ ((k : ℝ) * s) = (64 : ℝ) ^ k * x ^ ((5 * (k : ℝ)) * δ₀) := fun k => by
    dsimp only [s]
    rw [mul_add, Real.rpow_add hx_pos, show (k : ℝ) * (5 * δ₀) = 5 * (k : ℝ) * δ₀ by ring]
    congr 1
    rw [show (k : ℝ) * scsLog x 64 = scsLog x ((64 : ℝ) ^ k) from by unfold scsLog; rw [Real.log_pow]; ring]
    exact scs_rpow_log_div hx1 (by positivity)
  -- Polytope hypotheses in log coordinates
  have ha_nn : 0 ≤ scsLog x A := div_nonneg (Real.log_nonneg hA) hlogx_pos.le
  have hab : scsLog x A ≤ scsLog x B := scs_log_div_le hx1 (by linarith) hAB
  have hbc : scsLog x B ≤ scsLog x C := scs_log_div_le hx1 (by linarith) hBC
  have hg_nn : 0 ≤ scsLog x g := div_nonneg (Real.log_nonneg hg) hlogx_pos.le
  have hj_nn : 0 ≤ scsLog x j := div_nonneg (Real.log_nonneg hj) hlogx_pos.le
  have hj2g_L : scsLog x j ≤ 2 * scsLog x g := by
    have h1 := scs_log_div_le hx1 (by linarith) hj2g
    have h2 : scsLog x (g ^ 2) = 2 * scsLog x g := by unfold scsLog; rw [Real.log_pow]; push_cast; ring
    linarith
  have hgj_L : scsLog x g + scsLog x j ≤ 1 / 9 := by
    have h1 := scs_log_div_le hx1 (by positivity) hgj
    rw [scs_log_div_mul (by linarith) (by linarith), hLx] at h1; exact h1
  have habc_lo_L : 8 / 9 - s ≤ scsLog x A + scsLog x B + scsLog x C := by
    have h1 := scs_log_div_le hx1 (by positivity) hABC_lo
    rw [hLx, scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith)] at h1; linarith
  have habc_hi_L : scsLog x A + scsLog x B + scsLog x C + scsLog x g + scsLog x j ≤ 1 + s := by
    have h1 := scs_log_div_le hx1 (by positivity) hABC_hi
    rw [scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith),
      scs_log_div_mul (by norm_num) (by positivity), scs_log_div_div hx_pos (by positivity),
      scs_log_div_mul (by linarith) (by linarith), show scsLog x x = 1 from by simpa using hLx 1] at h1
    have h16 : scsLog x 16 ≤ scsLog x 64 := scs_log_div_le hx1 (by norm_num) (by norm_num)
    dsimp only [s]; linarith
  have hq0_nn : 0 ≤ scsLog x Q₀ := div_nonneg (Real.log_nonneg hQ₀) hlogx_pos.le
  have hq0_hi_L : scsLog x g + scsLog x Q₀ ≤ 1 / 2 + s := by
    have h1 := scs_log_div_le hx1 (by positivity) hQ₀_hi
    rw [scs_log_div_mul (by linarith) (by linarith), scs_log_div_mul (by norm_num) (by positivity),
      scs_log_div_sqrt hx_pos, show scsLog x x = 1 from by simpa using hLx 1] at h1
    have h8 : scsLog x 8 ≤ scsLog x 64 := scs_log_div_le hx1 (by norm_num) (by norm_num)
    dsimp only [s]; linarith
  have habq_L : 8 / 9 - s ≤ scsLog x A + scsLog x B + scsLog x Q₀ := by
    have h1 := scs_log_div_le hx1 (by positivity) hABQ
    rw [hLx, scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith)] at h1; linarith
  have hh1_nn : 0 ≤ scsLog x h₁ := div_nonneg (Real.log_nonneg hh₁) hlogx_pos.le
  have hh1_hi_L : scsLog x g + scsLog x h₁ ≤ 2 / 3 := by
    have h1 := scs_log_div_le hx1 (by positivity) hh₁_hi
    rw [scs_log_div_mul (by linarith) (by linarith), hLx] at h1; exact h1
  have hd_nn : 0 ≤ scsLog x d := div_nonneg (Real.log_nonneg hd) hlogx_pos.le
  have hfm_nn : 0 ≤ scsLog x F_min := div_nonneg (Real.log_nonneg hFmin1) hlogx_pos.le
  have hfmm_L : scsLog x F_min ≤ scsLog x M_max := scs_log_div_le hx1 (by linarith) hFmin_le
  have hK_L : scsLog x d + scsLog x F + scsLog x B ≤ scsLog x Q₀ + s := by
    have h1 := scs_log_div_le hx1 (by positivity) hK_hi
    rw [scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith),
      scs_log_div_mul (by positivity) (by positivity), scs_log_div_mul (by norm_num) (by linarith), hLx] at h1
    dsimp only [s]; linarith
  have hL_L : scsLog x d + scsLog x M + scsLog x C ≤ scsLog x Q₀ + s := by
    have h1 := scs_log_div_le hx1 (by positivity) hL_hi
    rw [scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith),
      scs_log_div_mul (by positivity) (by positivity), scs_log_div_mul (by norm_num) (by linarith), hLx] at h1
    dsimp only [s]; linarith
  have hfc_L : scsLog x d + scsLog x F_min + scsLog x C ≤ scsLog x Q₀ + s := by
    have hle : scsLog x F_min ≤ scsLog x M := scs_log_div_le hx1 (by linarith) (min_le_right _ _)
    linarith
  have hmb_L : scsLog x d + scsLog x M_max + scsLog x B ≤ scsLog x Q₀ + s := by
    rcases le_total F M with h | h
    · rw [show M_max = M from max_eq_right h]; linarith
    · rw [show M_max = F from max_eq_left h]; linarith
  have hfmbc_L : 2 * scsLog x d + scsLog x F_min + scsLog x M_max + scsLog x B + scsLog x C ≤ 2 * scsLog x Q₀ + 2 * s := by
    have hsum : scsLog x F_min + scsLog x M_max = scsLog x F + scsLog x M := by
      rw [← scs_log_div_mul (by linarith) (by linarith), hFM_eq, scs_log_div_mul (by linarith) (by linarith)]
    linarith
  obtain ⟨hX_exp, hpoly⟩ := scs_low_osc_exp_closure hs_nn ha_nn hab hbc hg_nn hj_nn hj2g_L hgj_L
    habc_lo_L habc_hi_L hq0_nn hq0_hi_L habq_L hh1_nn hh1_hi_L hd_nn hfm_nn hfmm_L hfc_L hmb_L hfmbc_L
  -- Clean `δ = 0` reference quantities
  set Q_r0 : ℝ := A * j
  set X_0 : ℝ := Real.sqrt (F * M * h₁ / Q_r0) / (Q₀ / d)
  set Y_0 : ℝ := max 1 (1 / X_0 ^ 2)
  set P_0 : ℝ := max 1 (max (F_min / Q_r0) (max (F * M / Q_r0) (Real.sqrt (F_min ^ 3 * M_max) / Q_r0)))
  set Q_w0 : ℝ := Q_r0 * P_0
  set Y_L0 : ℝ := max 1 (Y_0 * F_min / Q_w0)
  have hQr0_pos : 0 < Q_r0 := by dsimp only [Q_r0]; positivity
  have hQr_pos : 0 < Q_r := by linarith
  have hX0_pos : 0 < X_0 := by dsimp only [X_0]; positivity
  have hX_pos : 0 < X := lt_of_lt_of_le hX0_pos hX_lo
  have hX_hi' : X ≤ 64 * X_0 := by
    dsimp only [X_0, Q_r0]
    exact hX_hi.trans_eq (by ring)
  have hP0_ge1 : 1 ≤ P_0 := le_max_left _ _
  have hP0_pos : 0 < P_0 := by linarith
  have hY0_pos : 0 < Y_0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hYL0_pos : 0 < Y_L0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hPneed_pos : 0 < P_need := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQw_pos : 0 < Q_w := mul_pos hQr_pos hPneed_pos
  have hYLw_pos : 0 < Y_L_w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hYtot_pos : 0 < Y_tot := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQw0_pos : 0 < Q_w0 := by dsimp only [Q_w0]; positivity
  have hLX0 : scsLog x X_0 = (scsLog x F_min + scsLog x M_max + 2 * scsLog x d + scsLog x h₁ - (scsLog x A + scsLog x j)) / 2 - scsLog x Q₀ := by
    dsimp only [X_0, Q_r0]
    rw [← hFM_eq, scs_log_div_div (by positivity) (by positivity), scs_log_div_div hQ0_pos hd_pos,
      scs_log_div_sqrt (by positivity), scs_log_div_div (by positivity) (by positivity),
      scs_log_div_mul (by positivity) hh1_pos, scs_log_div_mul hFmin_pos hMmax_pos,
      scs_log_div_mul hA_pos hj_pos]
    ring
  -- Part 1: `X ≤ 64^3 * x ^ (-1/9 + 10 * δ₀)`
  have hX0_le : X_0 ≤ 64 ^ 2 * x ^ (-1 / 9 + 10 * δ₀) := by
    have h1 : X_0 ≤ x ^ (-1 / 9 + 2 * s) := scs_le_rpow_of_log_div_le hx1 hX0_pos (by rw [hLX0]; exact hX_exp)
    refine h1.trans_eq ?_
    rw [Real.rpow_add hx_pos, show (2 : ℝ) * s = ((2 : ℕ) : ℝ) * s by norm_num, hL_64s 2,
      show 5 * ((2 : ℕ) : ℝ) * δ₀ = 10 * δ₀ by norm_num, ← mul_assoc, mul_comm (x ^ (-1 / 9 : ℝ)),
      mul_assoc, ← Real.rpow_add hx_pos]
  have hX_final : X ≤ 64 ^ 3 * x ^ (-1 / 9 + 10 * δ₀) :=
    hX_hi'.trans (by
      have : 64 * X_0 ≤ 64 * (64 ^ 2 * x ^ (-1 / 9 + 10 * δ₀)) := mul_le_mul_of_nonneg_left hX0_le (by norm_num)
      linarith only [this, show 64 * (64 ^ 2 * x ^ (-1 / 9 + 10 * δ₀)) = 64 ^ 3 * x ^ (-1 / 9 + 10 * δ₀) by ring])
  refine ⟨hX_final, ?_⟩
  -- Crude polynomial caps on `F, M, h₁, Y_tot, P_need` (to pull `^ δ` out as `x ^ (20 * δ)`!)
  have hQ0_x : Q₀ ≤ 8 * Real.sqrt x :=
    (le_mul_of_one_le_left (by linarith) hg).trans hQ₀_hi
  have hF_x2 : F ≤ x ^ (2 : ℕ) := by
    have h1 : F ≤ 64 * Q₀ * x ^ (5 * δ₀) :=
      (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hd (hA.trans hAB))).trans
        (by linarith only [hK_hi, show F * (d * B) = d * F * B by ring])
    have h2 : x ^ (5 * δ₀) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    calc F ≤ 64 * Q₀ * x ^ (5 * δ₀) := h1
      _ ≤ 64 * (8 * Real.sqrt x) * Real.sqrt x := by gcongr
      _ = 512 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 512 * x := by rw [Real.mul_self_sqrt hx_pos.le]
      _ ≤ x * x := by nlinarith only [hx]
      _ = x ^ (2 : ℕ) := by ring
  have hM_x2 : M ≤ x ^ (2 : ℕ) := by
    have h1 : M ≤ 64 * Q₀ * x ^ (5 * δ₀) :=
      (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hd (hA.trans (hAB.trans hBC)))).trans
        (by linarith only [hL_hi, show M * (d * C) = d * M * C by ring])
    have h2 : x ^ (5 * δ₀) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    calc M ≤ 64 * Q₀ * x ^ (5 * δ₀) := h1
      _ ≤ 64 * (8 * Real.sqrt x) * Real.sqrt x := by gcongr
      _ = 512 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 512 * x := by rw [Real.mul_self_sqrt hx_pos.le]
      _ ≤ x * x := by nlinarith only [hx]
      _ = x ^ (2 : ℕ) := by ring
  have hFM_x4 : F * M ≤ x ^ (4 : ℕ) := by
    calc F * M ≤ x ^ (2 : ℕ) * x ^ (2 : ℕ) := mul_le_mul hF_x2 hM_x2 (by linarith) (by positivity)
      _ = x ^ (4 : ℕ) := by ring
  have hF3M_x8 : F_min ^ 3 * M_max ≤ x ^ (8 : ℕ) := by
    have h1 : F_min ^ 3 * M_max ≤ (F_min * M_max) ^ 2 := by nlinarith only [hFmin1, hFmin_le]
    calc F_min ^ 3 * M_max ≤ (F * M) ^ 2 := by rwa [hFM_eq] at h1
      _ ≤ (x ^ (4 : ℕ)) ^ 2 := pow_le_pow_left₀ (by positivity) hFM_x4 2
      _ = x ^ (8 : ℕ) := by ring
  have hh1_x : h₁ ≤ x := by
    calc h₁ ≤ g * h₁ := le_mul_of_one_le_left (by linarith) hg
      _ ≤ x ^ ((2 : ℝ) / 3) := hh₁_hi
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
      _ = x := Real.rpow_one x
  have hQr0_x : Q_r0 ≤ 16 * x := by
    have h1 : A * j ≤ A * B * C * (g * j) := by
      have hBCg : 1 ≤ B * C * g := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hA.trans hAB) (hA.trans (hAB.trans hBC))) hg
      exact (le_mul_of_one_le_right (by positivity) hBCg).trans_eq (by ring)
    have h2 : A * B * C * (g * j) ≤ 16 * x := by
      have := mul_le_mul_of_nonneg_right hABC_hi (show 0 ≤ g * j by positivity)
      rw [show 16 * (x / (g * j)) * (g * j) = 16 * x by field_simp [(show (0 : ℝ) < g * j by positivity).ne']] at this
      exact this
    exact h1.trans h2
  have hY0_x3 : Y_0 ≤ x ^ (3 : ℕ) := by
    have h1 : 1 / X_0 ^ 2 = (Q₀ / d) ^ 2 * Q_r0 / (F * M * h₁) := by
      dsimp only [X_0]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hQr0_pos.ne']
    have hinv_le : 1 / X_0 ^ 2 ≤ x ^ (3 : ℕ) := by
      rw [h1]
      have hFMh : 1 ≤ F * M * h₁ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hF hM) hh₁
      have hQ0d : Q₀ / d ≤ 8 * Real.sqrt x := (div_le_self (by linarith) hd).trans hQ0_x
      calc (Q₀ / d) ^ 2 * Q_r0 / (F * M * h₁) ≤ (Q₀ / d) ^ 2 * Q_r0 := div_le_self (by positivity) hFMh
        _ ≤ (8 * Real.sqrt x) ^ 2 * (16 * x) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hQ0d 2) hQr0_x hQr0_pos.le (by positivity)
        _ = 1024 * (Real.sqrt x * Real.sqrt x) * x := by ring
        _ = 1024 * x * x := by rw [Real.mul_self_sqrt hx_pos.le]
        _ ≤ (x * x) * x := mul_le_mul_of_nonneg_right (by nlinarith only [hx]) hx_pos.le
        _ = x ^ (3 : ℕ) := by ring
    exact max_le (one_le_pow₀ hx1.le) hinv_le
  have hYtot_le : Y_tot ≤ 169 * Y_0 := by
    have hpi : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
    refine max_le (by linarith [le_max_left (1 : ℝ) (1 / X_0 ^ 2)]) ?_
    have h1 : (4 * Real.pi / X) ^ 2 ≤ 169 * (1 / X_0 ^ 2) := by
      have hdiv : 4 * Real.pi / X ≤ 13 / X_0 := div_le_div₀ (by norm_num) hpi hX0_pos hX_lo
      calc (4 * Real.pi / X) ^ 2 ≤ (13 / X_0) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
        _ = 169 * (1 / X_0 ^ 2) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  -- Compare `P_need`, `Q_w`, `Y_L_w` against `P_0`, `Q_w0`, `Y_L0`
  have hF3M_pow := scs_rpow_inv_two_sub_le hδ hδ10 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hFmin1) hMmax1) hF3M_x8 hx1.le
  have hx8d_ge1 : 1 ≤ x ^ (8 * δ) := Real.one_le_rpow hx1.le (by positivity)
  have hPneed_le : P_need ≤ 16 * x ^ (8 * δ) * P_0 := by
    have hinv : 1 / Q_r ≤ 4 / Q_r0 := by rw [div_le_div_iff₀ hQr_pos hQr0_pos]; linarith
    have hp1 : 4 * F_min / Q_r ≤ 16 * x ^ (8 * δ) * P_0 := by
      calc 4 * F_min / Q_r = 4 * F_min * (1 / Q_r) := by ring
        _ ≤ 4 * F_min * (4 / Q_r0) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 16 * (F_min / Q_r0) := by ring
        _ ≤ 16 * x ^ (8 * δ) * P_0 := by
            have h1 : F_min / Q_r0 ≤ P_0 := (le_max_left _ _).trans (le_max_right _ _)
            nlinarith only [hx8d_ge1, h1, show (0 : ℝ) ≤ F_min / Q_r0 by positivity]
    have hp2 : F * M / Q_r ≤ 16 * x ^ (8 * δ) * P_0 := by
      calc F * M / Q_r = F * M * (1 / Q_r) := by ring
        _ ≤ F * M * (4 / Q_r0) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 4 * (F * M / Q_r0) := by ring
        _ ≤ 16 * x ^ (8 * δ) * P_0 := by
            have h1 : F * M / Q_r0 ≤ P_0 := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
            nlinarith only [hx8d_ge1, h1, show (0 : ℝ) ≤ F * M / Q_r0 by positivity]
    have hp3 : (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q_r ≤ 16 * x ^ (8 * δ) * P_0 := by
      calc (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q_r
          = (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) * (1 / Q_r) := by ring
        _ ≤ (x ^ (8 * δ) * Real.sqrt (F_min ^ 3 * M_max)) * (4 / Q_r0) :=
            mul_le_mul hF3M_pow hinv (by positivity) (by positivity)
        _ = 4 * x ^ (8 * δ) * (Real.sqrt (F_min ^ 3 * M_max) / Q_r0) := by ring
        _ ≤ 16 * x ^ (8 * δ) * P_0 := by
            have h1 : Real.sqrt (F_min ^ 3 * M_max) / Q_r0 ≤ P_0 :=
              ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
            nlinarith only [hx8d_ge1, h1, show (0 : ℝ) ≤ Real.sqrt (F_min ^ 3 * M_max) / Q_r0 by positivity]
    exact max_le (by nlinarith only [hx8d_ge1, hP0_ge1]) (max_le hp1 (max_le hp2 hp3))
  have hQw_ge : Q_w0 / 4 ≤ Q_w := by
    have hQw_eq : Q_w = max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) := by
      dsimp only [Q_w, P_need]
      rw [mul_max_of_nonneg _ _ hQr_pos.le, mul_max_of_nonneg _ _ hQr_pos.le, mul_max_of_nonneg _ _ hQr_pos.le,
        mul_one, mul_div_cancel₀ _ hQr_pos.ne', mul_div_cancel₀ _ hQr_pos.ne', mul_div_cancel₀ _ hQr_pos.ne']
    have hQw0_eq : Q_w0 = max Q_r0 (max F_min (max (F * M) (Real.sqrt (F_min ^ 3 * M_max)))) := by
      dsimp only [Q_w0, P_0]
      rw [mul_max_of_nonneg _ _ hQr0_pos.le, mul_max_of_nonneg _ _ hQr0_pos.le, mul_max_of_nonneg _ _ hQr0_pos.le,
        mul_one, mul_div_cancel₀ _ hQr0_pos.ne', mul_div_cancel₀ _ hQr0_pos.ne', mul_div_cancel₀ _ hQr0_pos.ne']
    rw [hQw_eq, hQw0_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hhalf_le : (1 : ℝ) / 2 ≤ 1 / (2 - δ) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hsq_le : Real.sqrt (F_min ^ 3 * M_max) ≤ (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hFmin1) hMmax1) hhalf_le
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have h0 : Q_r ≤ max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) := le_max_left _ _
      linarith
    · have h0 : 4 * F_min ≤ max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith
    · have h0 : F * M ≤ max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith
    · have h0 : (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) ≤ max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith
  have hQw_le : Q_w ≤ 4 * x ^ (8 * δ) * Q_w0 := by
    have hQw_eq : Q_w = max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) := by
      dsimp only [Q_w, P_need]
      rw [mul_max_of_nonneg _ _ hQr_pos.le, mul_max_of_nonneg _ _ hQr_pos.le, mul_max_of_nonneg _ _ hQr_pos.le,
        mul_one, mul_div_cancel₀ _ hQr_pos.ne', mul_div_cancel₀ _ hQr_pos.ne', mul_div_cancel₀ _ hQr_pos.ne']
    have hQw0_eq : Q_w0 = max Q_r0 (max F_min (max (F * M) (Real.sqrt (F_min ^ 3 * M_max)))) := by
      dsimp only [Q_w0, P_0]
      rw [mul_max_of_nonneg _ _ hQr0_pos.le, mul_max_of_nonneg _ _ hQr0_pos.le, mul_max_of_nonneg _ _ hQr0_pos.le,
        mul_one, mul_div_cancel₀ _ hQr0_pos.ne', mul_div_cancel₀ _ hQr0_pos.ne', mul_div_cancel₀ _ hQr0_pos.ne']
    rw [hQw_eq]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have h1 : Q_r0 ≤ Q_w0 := hQw0_eq ▸ le_max_left _ _
      nlinarith only [hQr_hi, h1, hx8d_ge1, hQr0_pos]
    · have h1 : F_min ≤ Q_w0 := hQw0_eq ▸ (le_max_left _ _).trans (le_max_right _ _)
      nlinarith only [h1, hx8d_ge1, hFmin1]
    · have h1 : F * M ≤ Q_w0 := hQw0_eq ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      nlinarith only [h1, hx8d_ge1, show (0 : ℝ) ≤ F * M by positivity]
    · have h1 : Real.sqrt (F_min ^ 3 * M_max) ≤ Q_w0 := hQw0_eq ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      calc (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) ≤ x ^ (8 * δ) * Real.sqrt (F_min ^ 3 * M_max) := hF3M_pow
        _ ≤ 4 * x ^ (8 * δ) * Q_w0 := by nlinarith only [h1, hx8d_ge1, Real.sqrt_nonneg (F_min ^ 3 * M_max)]
  have hYLw_le : Y_L_w ≤ 676 * Y_L0 := by
    refine max_le (by linarith [le_max_left (1 : ℝ) (Y_0 * F_min / Q_w0)]) ?_
    calc Y_tot * F_min / Q_w ≤ (169 * Y_0 * F_min) / (Q_w0 / 4) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hYtot_le (by linarith)) (by positivity) hQw_ge
      _ = 676 * (Y_0 * F_min / Q_w0) := by ring
      _ ≤ 676 * Y_L0 := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  -- Crude polynomial caps on `P_need * h₁` and `Y_L_w * P_need * h₁`
  have hP0_x4 : P_0 ≤ x ^ (4 : ℕ) := by
    have hQr0_ge1 : 1 ≤ Q_r0 := one_le_mul_of_one_le_of_one_le hA hj
    refine max_le (one_le_pow₀ hx1.le) (max_le ?_ (max_le ?_ ?_))
    · calc F_min / Q_r0 ≤ F_min := div_le_self (by linarith) hQr0_ge1
        _ ≤ F * M := (min_le_left _ _).trans (le_mul_of_one_le_right (by linarith) hM)
        _ ≤ x ^ (4 : ℕ) := hFM_x4
    · exact (div_le_self (by positivity) hQr0_ge1).trans hFM_x4
    · calc Real.sqrt (F_min ^ 3 * M_max) / Q_r0 ≤ Real.sqrt (F_min ^ 3 * M_max) := div_le_self (Real.sqrt_nonneg _) hQr0_ge1
        _ ≤ Real.sqrt (x ^ (8 : ℕ)) := Real.sqrt_le_sqrt hF3M_x8
        _ = x ^ (4 : ℕ) := by rw [show x ^ (8 : ℕ) = (x ^ (4 : ℕ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hPneed_x6 : P_need ≤ x ^ (6 : ℕ) := by
    have hx8d_x : x ^ (8 * δ) ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)).trans_eq (Real.rpow_one x)
    calc P_need ≤ 16 * x ^ (8 * δ) * P_0 := hPneed_le
      _ ≤ 16 * x * x ^ (4 : ℕ) := by gcongr
      _ ≤ (x * x) * x ^ (4 : ℕ) := mul_le_mul_of_nonneg_right (by nlinarith only [hx]) (by positivity)
      _ = x ^ (6 : ℕ) := by ring
  have hYLw_x4 : Y_L_w ≤ x ^ (4 : ℕ) := by
    have hYL_le_Y : Y_L_w ≤ Y_tot := by
      refine max_le (le_max_left _ _) ?_
      have hFM_Qw : F_min ≤ Q_w := by
        have h1 : 4 * F_min / Q_r ≤ P_need := (le_max_left _ _).trans (le_max_right _ _)
        have h2 : 4 * F_min ≤ Q_w := (div_le_iff₀ hQr_pos).mp h1 |>.trans_eq (by dsimp only [Q_w]; ring)
        linarith
      exact (div_le_iff₀ (by dsimp only [Q_w]; positivity)).mpr (mul_le_mul_of_nonneg_left hFM_Qw (by dsimp only [Y_tot]; positivity))
    calc Y_L_w ≤ Y_tot := hYL_le_Y
      _ ≤ 169 * Y_0 := hYtot_le
      _ ≤ 169 * x ^ (3 : ℕ) := mul_le_mul_of_nonneg_left hY0_x3 (by norm_num)
      _ ≤ x * x ^ (3 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hx]) (by positivity)
      _ = x ^ (4 : ℕ) := by ring
  -- Bound the 3 terms of `B_pa` by `C_i * x ^ (20 * δ)` times clean `δ = 0` `max`-terms!
  set hol0 : ℝ := Real.sqrt P_0 * X_0 * A * Real.sqrt (max 1 (h₁ / Q_r0)) * Real.sqrt (F * M)
  set reg0 : ℝ := Real.sqrt P_0 * Real.sqrt (max A (Real.sqrt (P_0 * h₁))) * Real.sqrt (A * (F * M))
  set exc0 : ℝ := Real.sqrt (max A (Real.sqrt (Y_L0 * P_0 * h₁))) * Real.sqrt (Q_w0 * F * M)
  have hhol0_pos : 0 < hol0 := by dsimp only [hol0]; positivity
  have hreg0_pos : 0 < reg0 := by dsimp only [reg0]; positivity
  have hexc0_pos : 0 < exc0 := by dsimp only [exc0]; positivity
  have ht1 : Real.sqrt P_need * X * A_c * Real.sqrt (1 + h₁ / Q_r) * Real.sqrt (F * M) ≤
      10 ^ 5 * x ^ (20 * δ) * hol0 := by
    have hsqP : Real.sqrt P_need ≤ 4 * x ^ (4 * δ) * Real.sqrt P_0 := by
      calc Real.sqrt P_need ≤ Real.sqrt (16 * x ^ (8 * δ) * P_0) := Real.sqrt_le_sqrt hPneed_le
        _ = 4 * x ^ (4 * δ) * Real.sqrt P_0 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 8 * δ * (1 / 2 : ℝ) = 4 * δ by ring]
    have h1h : 1 + h₁ / Q_r ≤ 8 * max 1 (h₁ / Q_r0) := by
      have h1 : h₁ / Q_r ≤ 4 * (h₁ / Q_r0) := by
        rw [show 4 * (h₁ / Q_r0) = h₁ / (Q_r0 / 4) by ring]
        exact div_le_div_of_nonneg_left (by linarith) (by positivity) hQr_lo
      have hm1 : 1 ≤ max 1 (h₁ / Q_r0) := le_max_left _ _
      have hm2 : h₁ / Q_r0 ≤ max 1 (h₁ / Q_r0) := le_max_right _ _
      linarith
    have hsqh : Real.sqrt (1 + h₁ / Q_r) ≤ 3 * Real.sqrt (max 1 (h₁ / Q_r0)) := by
      calc Real.sqrt (1 + h₁ / Q_r) ≤ Real.sqrt (9 * max 1 (h₁ / Q_r0)) :=
            Real.sqrt_le_sqrt (by linarith [le_max_left (1 : ℝ) (h₁ / Q_r0)])
        _ = 3 * Real.sqrt (max 1 (h₁ / Q_r0)) := by
            rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hx4_20 : x ^ (4 * δ) ≤ x ^ (20 * δ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    calc Real.sqrt P_need * X * A_c * Real.sqrt (1 + h₁ / Q_r) * Real.sqrt (F * M)
        ≤ (4 * x ^ (4 * δ) * Real.sqrt P_0) * (64 * X_0) * (4 * A) * (3 * Real.sqrt (max 1 (h₁ / Q_r0))) * Real.sqrt (F * M) := by gcongr
      _ = 3072 * x ^ (4 * δ) * hol0 := by dsimp only [hol0]; ring
      _ ≤ 10 ^ 5 * x ^ (20 * δ) * hol0 := by gcongr; norm_num
  have ht2 : Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) ≤
      10 ^ 5 * x ^ (20 * δ) * reg0 := by
    have hsqP : Real.sqrt P_need ≤ 4 * x ^ (4 * δ) * Real.sqrt P_0 := by
      calc Real.sqrt P_need ≤ Real.sqrt (16 * x ^ (8 * δ) * P_0) := Real.sqrt_le_sqrt hPneed_le
        _ = 4 * x ^ (4 * δ) * Real.sqrt P_0 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 8 * δ * (1 / 2 : ℝ) = 4 * δ by ring]
    have hPh_x7 : P_need * h₁ ≤ x ^ (7 : ℝ) := by
      calc P_need * h₁ ≤ x ^ (6 : ℕ) * x := mul_le_mul hPneed_x6 hh1_x (by linarith) (by positivity)
        _ = x ^ (7 : ℕ) := by ring
        _ = x ^ (7 : ℝ) := (Real.rpow_natCast x 7).symm
    have hPh_pow : (P_need * h₁) ^ (1 / 2 + δ) ≤ 4 * x ^ (11 * δ) * Real.sqrt (P_0 * h₁) := by
      have h1 := scs_rpow_half_add_le hδ (by norm_num : (0 : ℝ) ≤ 7) (by positivity) hPh_x7 hx1.le
      have h2 : Real.sqrt (P_need * h₁) ≤ 4 * x ^ (4 * δ) * Real.sqrt (P_0 * h₁) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        exact (mul_le_mul_of_nonneg_right hsqP (Real.sqrt_nonneg _)).trans_eq (by ring)
      calc (P_need * h₁) ^ (1 / 2 + δ) ≤ x ^ (7 * δ) * (4 * x ^ (4 * δ) * Real.sqrt (P_0 * h₁)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = 4 * (x ^ (7 * δ) * x ^ (4 * δ)) * Real.sqrt (P_0 * h₁) := by ring
        _ = 4 * x ^ (11 * δ) * Real.sqrt (P_0 * h₁) := by rw [← Real.rpow_add hx_pos]; ring_nf
    have hx11_ge1 : 1 ≤ x ^ (11 * δ) := Real.one_le_rpow hx1.le (by positivity)
    have hsqL : Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) ≤
        3 * x ^ (6 * δ) * Real.sqrt (max A (Real.sqrt (P_0 * h₁))) := by
      have hsum : A_c + (P_need * h₁) ^ (1 / 2 + δ) ≤ 8 * x ^ (11 * δ) * max A (Real.sqrt (P_0 * h₁)) := by
        have hm1 : A ≤ max A (Real.sqrt (P_0 * h₁)) := le_max_left _ _
        have hm2 : Real.sqrt (P_0 * h₁) ≤ max A (Real.sqrt (P_0 * h₁)) := le_max_right _ _
        nlinarith only [hAc_le, hPh_pow, hm1, hm2, hx11_ge1, hA]
      have hx11_12 : x ^ (11 * δ) ≤ x ^ (12 * δ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      calc Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ))
          ≤ Real.sqrt (9 * x ^ (12 * δ) * max A (Real.sqrt (P_0 * h₁))) :=
            Real.sqrt_le_sqrt (hsum.trans (by
              have hnn : 0 ≤ max A (Real.sqrt (P_0 * h₁)) := by positivity
              nlinarith only [hx11_12, hnn, hx11_ge1]))
        _ = 3 * x ^ (6 * δ) * Real.sqrt (max A (Real.sqrt (P_0 * h₁))) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 12 * δ * (1 / 2 : ℝ) = 6 * δ by ring]
    have hsqA : Real.sqrt (A_c * (F * M)) ≤ 2 * Real.sqrt (A * (F * M)) := by
      calc Real.sqrt (A_c * (F * M)) ≤ Real.sqrt (4 * (A * (F * M))) :=
            Real.sqrt_le_sqrt (by nlinarith only [hAc_le, show (0 : ℝ) ≤ F * M by positivity])
        _ = 2 * Real.sqrt (A * (F * M)) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hx10_20 : x ^ (4 * δ) * x ^ (6 * δ) ≤ x ^ (20 * δ) := by
      rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    calc Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M))
        ≤ (4 * x ^ (4 * δ) * Real.sqrt P_0) * (3 * x ^ (6 * δ) * Real.sqrt (max A (Real.sqrt (P_0 * h₁)))) *
            (2 * Real.sqrt (A * (F * M))) := by gcongr
      _ = 24 * (x ^ (4 * δ) * x ^ (6 * δ)) * reg0 := by dsimp only [reg0]; ring
      _ ≤ 10 ^ 5 * x ^ (20 * δ) * reg0 := by gcongr; norm_num
  have ht3 : Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M) ≤
      10 ^ 5 * x ^ (20 * δ) * exc0 := by
    have hYPh_x11 : Y_L_w * P_need * h₁ ≤ x ^ (11 : ℝ) := by
      calc Y_L_w * P_need * h₁ ≤ x ^ (4 : ℕ) * x ^ (6 : ℕ) * x :=
            mul_le_mul (mul_le_mul hYLw_x4 hPneed_x6 (by positivity) (by positivity)) hh1_x (by linarith) (by positivity)
        _ = x ^ (11 : ℕ) := by ring
        _ = x ^ (11 : ℝ) := (Real.rpow_natCast x 11).symm
    have hsq_YPh : Real.sqrt (Y_L_w * P_need * h₁) ≤ 104 * x ^ (4 * δ) * Real.sqrt (Y_L0 * P_0 * h₁) := by
      have h1 : Y_L_w * P_need * h₁ ≤ (676 * 16 * x ^ (8 * δ)) * (Y_L0 * P_0 * h₁) := by
        calc Y_L_w * P_need * h₁ ≤ (676 * Y_L0) * (16 * x ^ (8 * δ) * P_0) * h₁ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hYLw_le hPneed_le (by positivity) (by positivity)) (by linarith)
          _ = (676 * 16 * x ^ (8 * δ)) * (Y_L0 * P_0 * h₁) := by ring
      calc Real.sqrt (Y_L_w * P_need * h₁) ≤ Real.sqrt (104 ^ 2 * x ^ (8 * δ) * (Y_L0 * P_0 * h₁)) :=
            Real.sqrt_le_sqrt (h1.trans (by
              have hnn : 0 ≤ x ^ (8 * δ) * (Y_L0 * P_0 * h₁) := by positivity
              nlinarith only [hnn]))
        _ = 104 * x ^ (4 * δ) * Real.sqrt (Y_L0 * P_0 * h₁) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 8 * δ * (1 / 2 : ℝ) = 4 * δ by ring]
    have hYPh_pow : (Y_L_w * P_need * h₁) ^ (1 / 2 + δ) ≤ 104 * x ^ (15 * δ) * Real.sqrt (Y_L0 * P_0 * h₁) := by
      have h1 := scs_rpow_half_add_le hδ (by norm_num : (0 : ℝ) ≤ 11) (by positivity) hYPh_x11 hx1.le
      calc (Y_L_w * P_need * h₁) ^ (1 / 2 + δ) ≤ x ^ (11 * δ) * (104 * x ^ (4 * δ) * Real.sqrt (Y_L0 * P_0 * h₁)) :=
            h1.trans (mul_le_mul_of_nonneg_left hsq_YPh (by positivity))
        _ = 104 * (x ^ (11 * δ) * x ^ (4 * δ)) * Real.sqrt (Y_L0 * P_0 * h₁) := by ring
        _ = 104 * x ^ (15 * δ) * Real.sqrt (Y_L0 * P_0 * h₁) := by rw [← Real.rpow_add hx_pos]; ring_nf
    have hx15_ge1 : 1 ≤ x ^ (15 * δ) := Real.one_le_rpow hx1.le (by positivity)
    have hsqL : Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) ≤
        11 * x ^ (8 * δ) * Real.sqrt (max A (Real.sqrt (Y_L0 * P_0 * h₁))) := by
      have hsum : A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ) ≤ 108 * x ^ (15 * δ) * max A (Real.sqrt (Y_L0 * P_0 * h₁)) := by
        have hm1 : A ≤ max A (Real.sqrt (Y_L0 * P_0 * h₁)) := le_max_left _ _
        have hm2 : Real.sqrt (Y_L0 * P_0 * h₁) ≤ max A (Real.sqrt (Y_L0 * P_0 * h₁)) := le_max_right _ _
        nlinarith only [hAc_le, hYPh_pow, hm1, hm2, hx15_ge1, hA]
      have hx15_16 : x ^ (15 * δ) ≤ x ^ (16 * δ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      calc Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ))
          ≤ Real.sqrt (121 * x ^ (16 * δ) * max A (Real.sqrt (Y_L0 * P_0 * h₁))) :=
            Real.sqrt_le_sqrt (hsum.trans (by
              have hnn : 0 ≤ max A (Real.sqrt (Y_L0 * P_0 * h₁)) := by positivity
              nlinarith only [hx15_16, hnn, hx15_ge1]))
        _ = 11 * x ^ (8 * δ) * Real.sqrt (max A (Real.sqrt (Y_L0 * P_0 * h₁))) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 16 * δ * (1 / 2 : ℝ) = 8 * δ by ring]
    have hsqQ : Real.sqrt (Q_w * F * M) ≤ 2 * x ^ (4 * δ) * Real.sqrt (Q_w0 * F * M) := by
      calc Real.sqrt (Q_w * F * M) ≤ Real.sqrt (4 * x ^ (8 * δ) * (Q_w0 * F * M)) :=
            Real.sqrt_le_sqrt (by
              have := mul_le_mul_of_nonneg_right hQw_le (show (0 : ℝ) ≤ F * M by positivity)
              linarith only [this, show 4 * x ^ (8 * δ) * Q_w0 * (F * M) = 4 * x ^ (8 * δ) * (Q_w0 * F * M) by ring,
                show Q_w * (F * M) = Q_w * F * M by ring])
        _ = 2 * x ^ (4 * δ) * Real.sqrt (Q_w0 * F * M) := by
            have hx4 : Real.sqrt (x ^ (8 * δ)) = x ^ (4 * δ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; congr 1; ring
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hx4]
    have hx12_20 : x ^ (8 * δ) * x ^ (4 * δ) ≤ x ^ (20 * δ) := by
      rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    calc Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)
        ≤ (11 * x ^ (8 * δ) * Real.sqrt (max A (Real.sqrt (Y_L0 * P_0 * h₁)))) * (2 * x ^ (4 * δ) * Real.sqrt (Q_w0 * F * M)) := by gcongr
      _ = 22 * (x ^ (8 * δ) * x ^ (4 * δ)) * exc0 := by dsimp only [exc0]; ring
      _ ≤ 10 ^ 5 * x ^ (20 * δ) * exc0 := by gcongr; norm_num
  -- Now evaluate `(√(A*j) / Q₀ * B * C) * max hol0 (max reg0 exc0)` directly via `hpoly`!
  have hmain0 : (Real.sqrt (A * j) / Q₀ * B * C) * max hol0 (max reg0 exc0) ≤ (64 : ℝ) ^ 12 * x ^ ((8 : ℝ) / 9 + 60 * δ₀) := by
    have hle : (Real.sqrt (A * j) / Q₀ * B * C) * max hol0 (max reg0 exc0) ≤ x ^ ((8 : ℝ) / 9 + 12 * s) := by
      refine scs_le_rpow_of_log_div_le hx1 (by positivity) ?_
      have hL_P0 : scsLog x P_0 = max 0 (max (scsLog x F_min - (scsLog x A + scsLog x j))
          (max (scsLog x F_min + scsLog x M_max - (scsLog x A + scsLog x j)) ((3 * scsLog x F_min + scsLog x M_max) / 2 - (scsLog x A + scsLog x j)))) := by
        dsimp only [P_0, Q_r0]
        rw [scs_log_div_max hx1 zero_lt_one (by positivity),
          scs_log_div_max hx1 (by positivity) (by positivity),
          scs_log_div_max hx1 (by positivity) (by positivity),
          show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
          scs_log_div_div (by linarith) (by positivity),
          scs_log_div_div (by positivity) (by positivity),
          scs_log_div_div (by positivity) (by positivity),
          scs_log_div_mul (by linarith) (by linarith),
          ← hFM_eq, scs_log_div_mul (by linarith) (by linarith),
          scs_log_div_sqrt (by positivity), scs_log_div_mul (by positivity) (by linarith),
          show scsLog x (F_min ^ 3) = 3 * scsLog x F_min from by unfold scsLog; rw [Real.log_pow]; push_cast; ring]
      have hL_Y0 : scsLog x Y_0 = max 0 (-2 * scsLog x X_0) := by
        dsimp only [Y_0]
        rw [scs_log_div_max hx1 zero_lt_one (by positivity),
          show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
          scs_log_div_div zero_lt_one (by positivity),
          show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
          show scsLog x (X_0 ^ 2) = 2 * scsLog x X_0 from by unfold scsLog; rw [Real.log_pow]; push_cast; ring]
        ring_nf
      have hL_Qw0 : scsLog x Q_w0 = (scsLog x A + scsLog x j) + scsLog x P_0 := by
        dsimp only [Q_w0, Q_r0]
        rw [scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith)]
      have hL_YL0 : scsLog x Y_L0 = max 0 (scsLog x Y_0 + scsLog x F_min - scsLog x Q_w0) := by
        dsimp only [Y_L0]
        rw [scs_log_div_max hx1 zero_lt_one (by positivity),
          show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
          scs_log_div_div (by positivity) hQw0_pos, scs_log_div_mul (by positivity) (by linarith)]
      have hL_pre : scsLog x (Real.sqrt (A * j) / Q₀ * B * C) = (scsLog x A + scsLog x j) / 2 - scsLog x Q₀ + scsLog x B + scsLog x C := by
        rw [scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by positivity) (by linarith),
          scs_log_div_div (by positivity) (by linarith), scs_log_div_sqrt (by positivity),
          scs_log_div_mul (by linarith) (by linarith)]
      have hL_hol0 : scsLog x hol0 = scsLog x P_0 / 2 + scsLog x X_0 + scsLog x A + max 0 (scsLog x h₁ - (scsLog x A + scsLog x j)) / 2 + (scsLog x F_min + scsLog x M_max) / 2 := by
        have hmax1 : scsLog x (max 1 (h₁ / (A * j))) = max 0 (scsLog x h₁ - (scsLog x A + scsLog x j)) := by
          rw [scs_log_div_max hx1 zero_lt_one (by positivity),
            show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
            scs_log_div_div hh1_pos (by positivity), scs_log_div_mul hA_pos hj_pos]
        dsimp only [hol0, Q_r0]
        rw [← hFM_eq, scs_log_div_mul (by positivity) (by positivity), scs_log_div_mul (by positivity) (by positivity),
          scs_log_div_mul (by positivity) hA_pos, scs_log_div_mul (by positivity) hX0_pos,
          scs_log_div_sqrt hP0_pos, scs_log_div_sqrt (by positivity), scs_log_div_sqrt (by positivity),
          hmax1, scs_log_div_mul hFmin_pos hMmax_pos]
      have hL_reg0 : scsLog x reg0 = scsLog x P_0 / 2 + max (scsLog x A) ((scsLog x h₁ + scsLog x P_0) / 2) / 2 + (scsLog x A + (scsLog x F_min + scsLog x M_max)) / 2 := by
        have hmaxA : scsLog x (max A (Real.sqrt (P_0 * h₁))) = max (scsLog x A) ((scsLog x h₁ + scsLog x P_0) / 2) := by
          rw [scs_log_div_max hx1 hA_pos (by positivity), scs_log_div_sqrt (by positivity),
            scs_log_div_mul hP0_pos hh1_pos, add_comm (scsLog x P_0) (scsLog x h₁)]
        dsimp only [reg0]
        rw [← hFM_eq, scs_log_div_mul (by positivity) (by positivity), scs_log_div_mul (by positivity) (by positivity),
          scs_log_div_sqrt hP0_pos, scs_log_div_sqrt (by positivity), scs_log_div_sqrt (by positivity),
          hmaxA, scs_log_div_mul hA_pos (by positivity), scs_log_div_mul hFmin_pos hMmax_pos]
      have hL_exc0 : scsLog x exc0 = max (scsLog x A) ((scsLog x Y_L0 + scsLog x h₁ + scsLog x P_0) / 2) / 2 + (scsLog x Q_w0 + (scsLog x F_min + scsLog x M_max)) / 2 := by
        dsimp only [exc0]
        rw [mul_assoc Q_w0 F M, ← hFM_eq, scs_log_div_mul (by positivity) (by positivity),
          scs_log_div_sqrt (by positivity), scs_log_div_sqrt (by positivity),
          scs_log_div_max hx1 hA_pos (by positivity), scs_log_div_sqrt (by positivity),
          scs_log_div_mul (by positivity) hh1_pos, scs_log_div_mul hYL0_pos hP0_pos,
          scs_log_div_mul hQw0_pos (by positivity), scs_log_div_mul hFmin_pos hMmax_pos]
        congr 2; congr 1; congr 1; ring
      rw [scs_log_div_mul (by positivity) (by positivity), scs_log_div_max hx1 hhol0_pos (by positivity),
        scs_log_div_max hx1 hreg0_pos hexc0_pos, hL_pre, hL_hol0, hL_reg0, hL_exc0,
        hL_YL0, hL_Qw0, hL_Y0, hL_P0, hLX0]
      exact hpoly
    refine hle.trans_eq ?_
    rw [Real.rpow_add hx_pos, show (12 : ℝ) * s = ((12 : ℕ) : ℝ) * s by norm_num, hL_64s 12,
      show 5 * ((12 : ℕ) : ℝ) * δ₀ = 60 * δ₀ by norm_num, ← mul_assoc, mul_comm (x ^ ((8 : ℝ) / 9)),
      mul_assoc, ← Real.rpow_add hx_pos]
  calc (Real.sqrt (A * j) / Q₀ * B * C) * B_pa
      ≤ (Real.sqrt (A * j) / Q₀ * B * C) * (3 * 10 ^ 5 * x ^ (20 * δ) * max hol0 (max reg0 exc0)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : hol0 ≤ max hol0 (max reg0 exc0) := le_max_left _ _
        have h2 : reg0 ≤ max hol0 (max reg0 exc0) := (le_max_left _ _).trans (le_max_right _ _)
        have h3 : exc0 ≤ max hol0 (max reg0 exc0) := (le_max_right _ _).trans (le_max_right _ _)
        have hx20 : 0 ≤ x ^ (20 * δ) := by positivity
        dsimp only [B_pa]; nlinarith only [ht1, ht2, ht3, h1, h2, h3, hx20]
    _ = 3 * 10 ^ 5 * x ^ (20 * δ) * ((Real.sqrt (A * j) / Q₀ * B * C) * max hol0 (max reg0 exc0)) := by ring
    _ ≤ 3 * 10 ^ 5 * x ^ (20 * δ) * ((64 : ℝ) ^ 12 * x ^ ((8 : ℝ) / 9 + 60 * δ₀)) :=
        mul_le_mul_of_nonneg_left hmain0 (by positivity)
    _ = 3 * 10 ^ 5 * (64 : ℝ) ^ 12 * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀) := by
        rw [show 3 * 10 ^ 5 * x ^ (20 * δ) * ((64 : ℝ) ^ 12 * x ^ ((8 : ℝ) / 9 + 60 * δ₀)) =
          3 * 10 ^ 5 * (64 : ℝ) ^ 12 * (x ^ (20 * δ) * x ^ ((8 : ℝ) / 9 + 60 * δ₀)) by ring,
          ← Real.rpow_add hx_pos]; congr 2; ring
    _ ≤ 10 ^ 8 * (64 : ℝ) ^ 12 * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀) := by gcongr; norm_num

set_option maxHeartbeats 3200000 in
/-- **Real-product lift for High-Oscillation** (`ε = -1`, `A*B*C ≥ Z₀/64`, `1 ≤ F₀ ≤ P * x^(5 δ₀)`):
bounds `X` and `(√(A * j) / Q₀ * B * C / F₀^(3/2)) * min B_np B_pa` directly by
`C_ev * x ^ (8/9 + 20 * δ + 60 * δ₀)`! -/
theorem scs_high_osc_bilin_eval_le :
    ∃ C_ev : ℝ, 0 < C_ev ∧
      ∀ {x δ δ₀ A B C Q₀ g j h₁ d F M F₀ A_c Q_r X lam : ℝ},
        2 ^ 18 ≤ x → 0 < δ → δ ≤ 1 / 10 → 0 ≤ δ₀ → δ₀ ≤ 1 / 100 →
        1 ≤ A → A ≤ B → B ≤ C →
        1 ≤ g → 1 ≤ j → j ≤ g ^ 2 → g * j ≤ x ^ ((1 : ℝ) / 9) →
        x / (64 * g * j) ≤ A * B * C → A * B * C ≤ 16 * (x / (g * j)) →
        1 ≤ Q₀ → g * Q₀ ≤ 8 * Real.sqrt x → x ^ ((8 : ℝ) / 9) ≤ A * B * Q₀ →
        1 ≤ h₁ → g * h₁ ≤ x ^ ((2 : ℝ) / 3) →
        1 ≤ d → 1 ≤ F → 1 ≤ M → 1 ≤ F₀ → F₀ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) →
        Q₀ * F₀ / 64 ≤ d * F * B → d * F * B ≤ 64 * Q₀ * F₀ →
        Q₀ * F₀ / 64 ≤ d * M * C → d * M * C ≤ 64 * Q₀ * F₀ →
        F₀ / 64 ≤ |lam| → |lam| ≤ 64 * F₀ →
        0 ≤ A_c → A_c ≤ 4 * A →
        A * j / 4 ≤ Q_r → Q_r ≤ 4 * A * j →
        Real.sqrt (F * M * h₁ / (A * j)) / (Q₀ / d) ≤ X →
        X ≤ 64 * Real.sqrt (F * M * h₁ / (A * j)) / (Q₀ / d) →
        let F_min := min F M
        let M_max := max F M
        let Y_tot := max 1 ((4 * Real.pi / X) ^ 2)
        let P_need := max 1 (max (4 * F_min / Q_r) (max (F * M / Q_r) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q_r)))
        let Q_w := Q_r * P_need
        let Y_L_w := max 1 (Y_tot * F_min / Q_w)
        let B_np :=
          Real.sqrt (A_c + h₁ ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) *
            (|lam| + Real.sqrt (1 + F * M / Q_r)) +
          (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * h₁) ^ (1 / 2 + δ)) *
            Real.sqrt (A_c * (1 + F * M / Q_r) * (F * M))
        let B_pa :=
          Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) *
            Real.sqrt (A_c * (F * M)) * |lam| +
          (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) *
            Real.sqrt (Q_w * F * M)
        X ≤ 64 ^ 4 * x ^ (-1 / 18 + 15 * δ₀) ∧
        (Real.sqrt (A * j) / Q₀ * B * C / F₀ ^ ((3 : ℝ) / 2)) * min B_np B_pa ≤
          C_ev * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀) := by
  refine ⟨10 ^ 16 * (64 : ℝ) ^ 12, by positivity, ?_⟩
  intro x δ δ₀ A B C Q₀ g j h₁ d F M F₀ A_c Q_r X lam
    hx hδ hδ10 hδ₀ hδ₀_le hA hAB hBC hg hj hj2g hgj hABC_lo hABC_hi hQ₀ hQ₀_hi hABQ
    hh₁ hh₁_hi hd hF hM hF₀ hF₀_hi hK_lo hK_hi hL_lo hL_hi hlam_lo hlam_hi
    hAc_nn hAc_le hQr_lo hQr_hi hX_lo hX_hi
    F_min M_max Y_tot P_need Q_w Y_L_w B_np B_pa
  have hx1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hC_pos : 0 < C := by linarith
  have hg_pos : 0 < g := by linarith
  have hj_pos : 0 < j := by linarith
  have hQ0_pos : 0 < Q₀ := by linarith
  have hh1_pos : 0 < h₁ := by linarith
  have hd_pos : 0 < d := by linarith
  have hF_pos : 0 < F := by linarith
  have hM_pos : 0 < M := by linarith
  have hF0_pos : 0 < F₀ := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hFmin1 : 1 ≤ F_min := le_min hF hM
  have hFmin_pos : 0 < F_min := by linarith
  have hMmax1 : 1 ≤ M_max := hF.trans (le_max_left _ _)
  have hMmax_pos : 0 < M_max := by linarith
  have hFmin_le : F_min ≤ M_max := min_le_max
  have hFM_eq : F_min * M_max = F * M := min_mul_max F M
  have hlam_pos : 0 < |lam| := lt_of_lt_of_le (by positivity) hlam_lo
  have hLx : ∀ r : ℝ, scsLog x (x ^ r) = r := fun r => by
    unfold scsLog; rw [Real.log_rpow hx_pos, mul_div_cancel_right₀ _ hlogx_pos.ne']
  set s : ℝ := scsLog x 64 + 5 * δ₀
  have hs_nn : 0 ≤ s := add_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hlogx_pos.le) (by linarith)
  have hL_64s : ∀ k : ℕ, x ^ ((k : ℝ) * s) = (64 : ℝ) ^ k * x ^ ((5 * (k : ℝ)) * δ₀) := fun k => by
    dsimp only [s]
    rw [mul_add, Real.rpow_add hx_pos, show (k : ℝ) * (5 * δ₀) = 5 * (k : ℝ) * δ₀ by ring]
    congr 1
    rw [show (k : ℝ) * scsLog x 64 = scsLog x ((64 : ℝ) ^ k) from by unfold scsLog; rw [Real.log_pow]; ring]
    exact scs_rpow_log_div hx1 (by positivity)
  -- Polytope hypotheses in log coordinates
  have ha_nn : 0 ≤ scsLog x A := div_nonneg (Real.log_nonneg hA) hlogx_pos.le
  have hab : scsLog x A ≤ scsLog x B := scs_log_div_le hx1 (by linarith) hAB
  have hbc : scsLog x B ≤ scsLog x C := scs_log_div_le hx1 (by linarith) hBC
  have hg_nn : 0 ≤ scsLog x g := div_nonneg (Real.log_nonneg hg) hlogx_pos.le
  have hj_nn : 0 ≤ scsLog x j := div_nonneg (Real.log_nonneg hj) hlogx_pos.le
  have hj2g_L : scsLog x j ≤ 2 * scsLog x g := by
    have h1 := scs_log_div_le hx1 (by linarith) hj2g
    have h2 : scsLog x (g ^ 2) = 2 * scsLog x g := by unfold scsLog; rw [Real.log_pow]; push_cast; ring
    linarith
  have hgj_L : scsLog x g + scsLog x j ≤ 1 / 9 := by
    have h1 := scs_log_div_le hx1 (by positivity) hgj
    rw [scs_log_div_mul (by linarith) (by linarith), hLx] at h1; exact h1
  have habc_lo_L : 1 - s ≤ scsLog x A + scsLog x B + scsLog x C + scsLog x g + scsLog x j := by
    have h1 := scs_log_div_le hx1 (by positivity) hABC_lo
    rw [scs_log_div_div hx_pos (by positivity), scs_log_div_mul (by positivity) (by linarith),
      scs_log_div_mul (by norm_num) (by linarith), scs_log_div_mul (by positivity) (by linarith),
      scs_log_div_mul (by linarith) (by linarith), show scsLog x x = 1 from by simpa using hLx 1] at h1
    dsimp only [s]; linarith
  have habc_hi_L : scsLog x A + scsLog x B + scsLog x C + scsLog x g + scsLog x j ≤ 1 + s := by
    have h1 := scs_log_div_le hx1 (by positivity) hABC_hi
    rw [scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith),
      scs_log_div_mul (by norm_num) (by positivity), scs_log_div_div hx_pos (by positivity),
      scs_log_div_mul (by linarith) (by linarith), show scsLog x x = 1 from by simpa using hLx 1] at h1
    have h16 : scsLog x 16 ≤ scsLog x 64 := scs_log_div_le hx1 (by norm_num) (by norm_num)
    dsimp only [s]; linarith
  have hq0_nn : 0 ≤ scsLog x Q₀ := div_nonneg (Real.log_nonneg hQ₀) hlogx_pos.le
  have hq0_hi_L : scsLog x g + scsLog x Q₀ ≤ 1 / 2 + s := by
    have h1 := scs_log_div_le hx1 (by positivity) hQ₀_hi
    rw [scs_log_div_mul (by linarith) (by linarith), scs_log_div_mul (by norm_num) (by positivity),
      scs_log_div_sqrt hx_pos, show scsLog x x = 1 from by simpa using hLx 1] at h1
    have h8 : scsLog x 8 ≤ scsLog x 64 := scs_log_div_le hx1 (by norm_num) (by norm_num)
    dsimp only [s]; linarith
  have habq_L : 8 / 9 - s ≤ scsLog x A + scsLog x B + scsLog x Q₀ := by
    have h1 := scs_log_div_le hx1 (by positivity) hABQ
    rw [hLx, scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith)] at h1; linarith
  have hh1_nn : 0 ≤ scsLog x h₁ := div_nonneg (Real.log_nonneg hh₁) hlogx_pos.le
  have hh1_hi_L : scsLog x g + scsLog x h₁ ≤ 2 / 3 := by
    have h1 := scs_log_div_le hx1 (by positivity) hh₁_hi
    rw [scs_log_div_mul (by linarith) (by linarith), hLx] at h1; exact h1
  have hd_nn : 0 ≤ scsLog x d := div_nonneg (Real.log_nonneg hd) hlogx_pos.le
  have hf0_nn : 0 ≤ scsLog x F₀ := div_nonneg (Real.log_nonneg hF₀) hlogx_pos.le
  have hf0_hi_L : scsLog x F₀ ≤ 1 / 9 + s := by
    have h1 := scs_log_div_le hx1 (by linarith) hF₀_hi
    have h64_nn : 0 ≤ scsLog x 64 := div_nonneg (Real.log_nonneg (by norm_num)) hlogx_pos.le
    rw [hLx] at h1; dsimp only [s]; linarith
  have hfm_nn : 0 ≤ scsLog x F_min := div_nonneg (Real.log_nonneg hFmin1) hlogx_pos.le
  have hfmm_L : scsLog x F_min ≤ scsLog x M_max := scs_log_div_le hx1 (by linarith) hFmin_le
  have hK_hi_L : scsLog x d + scsLog x F + scsLog x B ≤ scsLog x Q₀ + scsLog x F₀ + s := by
    have h1 := scs_log_div_le hx1 (by positivity) hK_hi
    rw [scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith),
      scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by norm_num) (by linarith)] at h1
    dsimp only [s]; linarith
  have hL_hi_L : scsLog x d + scsLog x M + scsLog x C ≤ scsLog x Q₀ + scsLog x F₀ + s := by
    have h1 := scs_log_div_le hx1 (by positivity) hL_hi
    rw [scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith),
      scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by norm_num) (by linarith)] at h1
    dsimp only [s]; linarith
  have hK_lo_L : scsLog x Q₀ + scsLog x F₀ - s ≤ scsLog x d + scsLog x F + scsLog x B := by
    have h1 := scs_log_div_le hx1 (by positivity) hK_lo
    rw [scs_log_div_div (by positivity) (by norm_num), scs_log_div_mul (by linarith) (by linarith),
      scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith)] at h1
    dsimp only [s]; linarith
  have hL_lo_L : scsLog x Q₀ + scsLog x F₀ - s ≤ scsLog x d + scsLog x M + scsLog x C := by
    have h1 := scs_log_div_le hx1 (by positivity) hL_lo
    rw [scs_log_div_div (by positivity) (by norm_num), scs_log_div_mul (by linarith) (by linarith),
      scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith)] at h1
    dsimp only [s]; linarith
  have hfc_L : scsLog x d + scsLog x F_min + scsLog x C ≤ scsLog x Q₀ + scsLog x F₀ + s := by
    have hle : scsLog x F_min ≤ scsLog x M := scs_log_div_le hx1 (by linarith) (min_le_right _ _)
    linarith
  have hmb_L : scsLog x d + scsLog x M_max + scsLog x B ≤ scsLog x Q₀ + scsLog x F₀ + s := by
    rcases le_total F M with h | h
    · rw [show M_max = M from max_eq_right h]; linarith
    · rw [show M_max = F from max_eq_left h]; linarith
  have hsum_lo_L : 2 * scsLog x Q₀ - scsLog x B - scsLog x C + 2 * scsLog x F₀ - 2 * s ≤ 2 * scsLog x d + scsLog x F_min + scsLog x M_max := by
    have hsum : scsLog x F_min + scsLog x M_max = scsLog x F + scsLog x M := by
      rw [← scs_log_div_mul (by linarith) (by linarith), hFM_eq, scs_log_div_mul (by linarith) (by linarith)]
    linarith
  obtain ⟨hX_exp, hpoly⟩ := scs_high_osc_exp_closure hs_nn ha_nn hab hbc hg_nn hj_nn hj2g_L hgj_L
    habc_lo_L habc_hi_L hq0_nn hq0_hi_L habq_L hh1_nn hh1_hi_L hd_nn hf0_nn hf0_hi_L hfm_nn hfmm_L
    hfc_L hmb_L hsum_lo_L
  -- Clean `δ = 0` reference quantities
  set Q_r0 : ℝ := A * j
  set X_0 : ℝ := Real.sqrt (F * M * h₁ / Q_r0) / (Q₀ / d)
  set Y_0 : ℝ := max 1 (1 / X_0 ^ 2)
  set P_0 : ℝ := max 1 (max (F_min / Q_r0) (max (F * M / Q_r0) (Real.sqrt (F_min ^ 3 * M_max) / Q_r0)))
  set Q_w0 : ℝ := Q_r0 * P_0
  set Y_L0 : ℝ := max 1 (Y_0 * F_min / Q_w0)
  have hQr0_pos : 0 < Q_r0 := by dsimp only [Q_r0]; positivity
  have hQr_pos : 0 < Q_r := by linarith
  have hX0_pos : 0 < X_0 := by dsimp only [X_0]; positivity
  have hX_pos : 0 < X := lt_of_lt_of_le hX0_pos hX_lo
  have hX_hi' : X ≤ 64 * X_0 := by
    dsimp only [X_0, Q_r0]
    exact hX_hi.trans_eq (by ring)
  have hP0_ge1 : 1 ≤ P_0 := le_max_left _ _
  have hP0_pos : 0 < P_0 := by linarith
  have hY0_pos : 0 < Y_0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hYL0_pos : 0 < Y_L0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hPneed_pos : 0 < P_need := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQw_pos : 0 < Q_w := mul_pos hQr_pos hPneed_pos
  have hYLw_pos : 0 < Y_L_w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hYtot_pos : 0 < Y_tot := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQw0_pos : 0 < Q_w0 := by dsimp only [Q_w0]; positivity
  have hLX0 : scsLog x X_0 = (scsLog x F_min + scsLog x M_max + 2 * scsLog x d + scsLog x h₁ - (scsLog x A + scsLog x j)) / 2 - scsLog x Q₀ := by
    dsimp only [X_0, Q_r0]
    rw [← hFM_eq, scs_log_div_div (by positivity) (by positivity), scs_log_div_div hQ0_pos hd_pos,
      scs_log_div_sqrt (by positivity), scs_log_div_div (by positivity) (by positivity),
      scs_log_div_mul (by positivity) hh1_pos, scs_log_div_mul hFmin_pos hMmax_pos,
      scs_log_div_mul hA_pos hj_pos]
    ring
  -- Part 1: `X ≤ 64^4 * x ^ (-1/18 + 15 * δ₀)`
  have hX0_le : X_0 ≤ 64 ^ 3 * x ^ (-1 / 18 + 15 * δ₀) := by
    have h1 : X_0 ≤ x ^ (-1 / 18 + 3 * s) := scs_le_rpow_of_log_div_le hx1 hX0_pos (by rw [hLX0]; exact hX_exp)
    refine h1.trans_eq ?_
    rw [Real.rpow_add hx_pos, show (3 : ℝ) * s = ((3 : ℕ) : ℝ) * s by norm_num, hL_64s 3,
      show 5 * ((3 : ℕ) : ℝ) * δ₀ = 15 * δ₀ by norm_num, ← mul_assoc, mul_comm (x ^ (-1 / 18 : ℝ)),
      mul_assoc, ← Real.rpow_add hx_pos]
  have hX_final : X ≤ 64 ^ 4 * x ^ (-1 / 18 + 15 * δ₀) :=
    hX_hi'.trans (by
      have := mul_le_mul_of_nonneg_left hX0_le (by norm_num : (0 : ℝ) ≤ 64)
      linarith only [this, show 64 * (64 ^ 3 * x ^ (-1 / 18 + 15 * δ₀)) = 64 ^ 4 * x ^ (-1 / 18 + 15 * δ₀) by ring])
  refine ⟨hX_final, ?_⟩
  -- Crude polynomial caps on `F, M, h₁, Y_tot, P_need`
  have hQ0_x : Q₀ ≤ 8 * Real.sqrt x := (le_mul_of_one_le_left (by linarith) hg).trans hQ₀_hi
  have hF0_sqx : F₀ ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact hF₀_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
  have hF_x2 : F ≤ x ^ (2 : ℕ) := by
    have h1 : F ≤ 64 * Q₀ * F₀ :=
      (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hd (hA.trans hAB))).trans
        (by linarith only [hK_hi, show F * (d * B) = d * F * B by ring])
    calc F ≤ 64 * Q₀ * F₀ := h1
      _ ≤ 64 * (8 * Real.sqrt x) * Real.sqrt x := by gcongr
      _ = 512 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 512 * x := by rw [Real.mul_self_sqrt hx_pos.le]
      _ ≤ x ^ (2 : ℕ) := by nlinarith only [hx]
  have hM_x2 : M ≤ x ^ (2 : ℕ) := by
    have h1 : M ≤ 64 * Q₀ * F₀ :=
      (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hd (hA.trans (hAB.trans hBC)))).trans
        (by linarith only [hL_hi, show M * (d * C) = d * M * C by ring])
    calc M ≤ 64 * Q₀ * F₀ := h1
      _ ≤ 64 * (8 * Real.sqrt x) * Real.sqrt x := by gcongr
      _ = 512 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 512 * x := by rw [Real.mul_self_sqrt hx_pos.le]
      _ ≤ x ^ (2 : ℕ) := by nlinarith only [hx]
  have hFM_x4 : F * M ≤ x ^ (4 : ℕ) := by
    calc F * M ≤ x ^ (2 : ℕ) * x ^ (2 : ℕ) := mul_le_mul hF_x2 hM_x2 (by linarith) (by positivity)
      _ = x ^ (4 : ℕ) := by ring
  have hF3M_x8 : F_min ^ 3 * M_max ≤ x ^ (8 : ℕ) := by
    have h1 : F_min ^ 3 * M_max ≤ (F_min * M_max) ^ 2 := by nlinarith only [hFmin1, hFmin_le]
    calc F_min ^ 3 * M_max ≤ (F * M) ^ 2 := by rwa [hFM_eq] at h1
      _ ≤ (x ^ (4 : ℕ)) ^ 2 := pow_le_pow_left₀ (by positivity) hFM_x4 2
      _ = x ^ (8 : ℕ) := by ring
  have hh1_x : h₁ ≤ x := by
    calc h₁ ≤ g * h₁ := le_mul_of_one_le_left (by linarith) hg
      _ ≤ x ^ ((2 : ℝ) / 3) := hh₁_hi
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
      _ = x := Real.rpow_one x
  have hQr0_x : Q_r0 ≤ 16 * x := by
    have h1 : A * j ≤ A * B * C * (g * j) := by
      have hBCg : 1 ≤ B * C * g := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hA.trans hAB) (hA.trans (hAB.trans hBC))) hg
      exact (le_mul_of_one_le_right (by positivity) hBCg).trans_eq (by ring)
    have h2 : A * B * C * (g * j) ≤ 16 * x := by
      have := mul_le_mul_of_nonneg_right hABC_hi (show 0 ≤ g * j by positivity)
      rw [show 16 * (x / (g * j)) * (g * j) = 16 * x by field_simp [(show (0 : ℝ) < g * j by positivity).ne']] at this
      exact this
    exact h1.trans h2
  have hY0_x3 : Y_0 ≤ x ^ (3 : ℕ) := by
    have h1 : 1 / X_0 ^ 2 = (Q₀ / d) ^ 2 * Q_r0 / (F * M * h₁) := by
      dsimp only [X_0]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hQr0_pos.ne']
    have hinv_le : 1 / X_0 ^ 2 ≤ x ^ (3 : ℕ) := by
      rw [h1]
      have hFMh : 1 ≤ F * M * h₁ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hF hM) hh₁
      have hQ0d : Q₀ / d ≤ 8 * Real.sqrt x := (div_le_self (by linarith) hd).trans hQ0_x
      calc (Q₀ / d) ^ 2 * Q_r0 / (F * M * h₁) ≤ (Q₀ / d) ^ 2 * Q_r0 := div_le_self (by positivity) hFMh
        _ ≤ (8 * Real.sqrt x) ^ 2 * (16 * x) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hQ0d 2) hQr0_x hQr0_pos.le (by positivity)
        _ = 1024 * (Real.sqrt x * Real.sqrt x) * x := by ring
        _ = 1024 * x * x := by rw [Real.mul_self_sqrt hx_pos.le]
        _ ≤ (x * x) * x := mul_le_mul_of_nonneg_right (by nlinarith only [hx]) hx_pos.le
        _ = x ^ (3 : ℕ) := by ring
    exact max_le (one_le_pow₀ hx1.le) hinv_le
  have hYtot_le : Y_tot ≤ 169 * Y_0 := by
    have hpi : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
    refine max_le (by linarith [le_max_left (1 : ℝ) (1 / X_0 ^ 2)]) ?_
    have h1 : (4 * Real.pi / X) ^ 2 ≤ 169 * (1 / X_0 ^ 2) := by
      have hdiv : 4 * Real.pi / X ≤ 13 / X_0 := div_le_div₀ (by norm_num) hpi hX0_pos hX_lo
      calc (4 * Real.pi / X) ^ 2 ≤ (13 / X_0) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
        _ = 169 * (1 / X_0 ^ 2) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have hF3M_pow := scs_rpow_inv_two_sub_le hδ hδ10 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hFmin1) hMmax1) hF3M_x8 hx1.le
  have hx8d_ge1 : 1 ≤ x ^ (8 * δ) := Real.one_le_rpow hx1.le (by positivity)
  have hPneed_le : P_need ≤ 16 * x ^ (8 * δ) * P_0 := by
    have hinv : 1 / Q_r ≤ 4 / Q_r0 := by rw [div_le_div_iff₀ hQr_pos hQr0_pos]; linarith
    have hp1 : 4 * F_min / Q_r ≤ 16 * x ^ (8 * δ) * P_0 := by
      calc 4 * F_min / Q_r = 4 * F_min * (1 / Q_r) := by ring
        _ ≤ 4 * F_min * (4 / Q_r0) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 16 * (F_min / Q_r0) := by ring
        _ ≤ 16 * x ^ (8 * δ) * P_0 := by
            have h1 : F_min / Q_r0 ≤ P_0 := (le_max_left _ _).trans (le_max_right _ _)
            nlinarith only [hx8d_ge1, h1, show (0 : ℝ) ≤ F_min / Q_r0 by positivity]
    have hp2 : F * M / Q_r ≤ 16 * x ^ (8 * δ) * P_0 := by
      calc F * M / Q_r = F * M * (1 / Q_r) := by ring
        _ ≤ F * M * (4 / Q_r0) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 4 * (F * M / Q_r0) := by ring
        _ ≤ 16 * x ^ (8 * δ) * P_0 := by
            have h1 : F * M / Q_r0 ≤ P_0 := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
            nlinarith only [hx8d_ge1, h1, show (0 : ℝ) ≤ F * M / Q_r0 by positivity]
    have hp3 : (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q_r ≤ 16 * x ^ (8 * δ) * P_0 := by
      calc (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q_r
          = (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) * (1 / Q_r) := by ring
        _ ≤ (x ^ (8 * δ) * Real.sqrt (F_min ^ 3 * M_max)) * (4 / Q_r0) :=
            mul_le_mul hF3M_pow hinv (by positivity) (by positivity)
        _ = 4 * x ^ (8 * δ) * (Real.sqrt (F_min ^ 3 * M_max) / Q_r0) := by ring
        _ ≤ 16 * x ^ (8 * δ) * P_0 := by
            have h1 : Real.sqrt (F_min ^ 3 * M_max) / Q_r0 ≤ P_0 :=
              ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
            nlinarith only [hx8d_ge1, h1, show (0 : ℝ) ≤ Real.sqrt (F_min ^ 3 * M_max) / Q_r0 by positivity]
    exact max_le (by nlinarith only [hx8d_ge1, hP0_ge1]) (max_le hp1 (max_le hp2 hp3))
  have hQw_ge : Q_w0 / 4 ≤ Q_w := by
    have hQw_eq : Q_w = max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) := by
      dsimp only [Q_w, P_need]
      rw [mul_max_of_nonneg _ _ hQr_pos.le, mul_max_of_nonneg _ _ hQr_pos.le, mul_max_of_nonneg _ _ hQr_pos.le,
        mul_one, mul_div_cancel₀ _ hQr_pos.ne', mul_div_cancel₀ _ hQr_pos.ne', mul_div_cancel₀ _ hQr_pos.ne']
    have hQw0_eq : Q_w0 = max Q_r0 (max F_min (max (F * M) (Real.sqrt (F_min ^ 3 * M_max)))) := by
      dsimp only [Q_w0, P_0]
      rw [mul_max_of_nonneg _ _ hQr0_pos.le, mul_max_of_nonneg _ _ hQr0_pos.le, mul_max_of_nonneg _ _ hQr0_pos.le,
        mul_one, mul_div_cancel₀ _ hQr0_pos.ne', mul_div_cancel₀ _ hQr0_pos.ne', mul_div_cancel₀ _ hQr0_pos.ne']
    rw [hQw_eq, hQw0_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hhalf_le : (1 : ℝ) / 2 ≤ 1 / (2 - δ) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hsq_le : Real.sqrt (F_min ^ 3 * M_max) ≤ (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hFmin1) hMmax1) hhalf_le
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have h0 : Q_r ≤ max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) := le_max_left _ _
      linarith
    · have h0 : 4 * F_min ≤ max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith
    · have h0 : F * M ≤ max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith
    · have h0 : (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) ≤ max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith
  have hQw_le : Q_w ≤ 4 * x ^ (8 * δ) * Q_w0 := by
    have hQw_eq : Q_w = max Q_r (max (4 * F_min) (max (F * M) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ))))) := by
      dsimp only [Q_w, P_need]
      rw [mul_max_of_nonneg _ _ hQr_pos.le, mul_max_of_nonneg _ _ hQr_pos.le, mul_max_of_nonneg _ _ hQr_pos.le,
        mul_one, mul_div_cancel₀ _ hQr_pos.ne', mul_div_cancel₀ _ hQr_pos.ne', mul_div_cancel₀ _ hQr_pos.ne']
    have hQw0_eq : Q_w0 = max Q_r0 (max F_min (max (F * M) (Real.sqrt (F_min ^ 3 * M_max)))) := by
      dsimp only [Q_w0, P_0]
      rw [mul_max_of_nonneg _ _ hQr0_pos.le, mul_max_of_nonneg _ _ hQr0_pos.le, mul_max_of_nonneg _ _ hQr0_pos.le,
        mul_one, mul_div_cancel₀ _ hQr0_pos.ne', mul_div_cancel₀ _ hQr0_pos.ne', mul_div_cancel₀ _ hQr0_pos.ne']
    rw [hQw_eq]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have h1 : Q_r0 ≤ Q_w0 := hQw0_eq ▸ le_max_left _ _
      nlinarith only [hQr_hi, h1, hx8d_ge1, hQr0_pos]
    · have h1 : F_min ≤ Q_w0 := hQw0_eq ▸ (le_max_left _ _).trans (le_max_right _ _)
      nlinarith only [h1, hx8d_ge1, hFmin1]
    · have h1 : F * M ≤ Q_w0 := hQw0_eq ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      nlinarith only [h1, hx8d_ge1, show (0 : ℝ) ≤ F * M by positivity]
    · have h1 : Real.sqrt (F_min ^ 3 * M_max) ≤ Q_w0 := hQw0_eq ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      calc (F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) ≤ x ^ (8 * δ) * Real.sqrt (F_min ^ 3 * M_max) := hF3M_pow
        _ ≤ 4 * x ^ (8 * δ) * Q_w0 := by nlinarith only [h1, hx8d_ge1, Real.sqrt_nonneg (F_min ^ 3 * M_max)]
  have hYLw_le : Y_L_w ≤ 676 * Y_L0 := by
    refine max_le (by linarith [le_max_left (1 : ℝ) (Y_0 * F_min / Q_w0)]) ?_
    calc Y_tot * F_min / Q_w ≤ (169 * Y_0 * F_min) / (Q_w0 / 4) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hYtot_le (by linarith)) (by positivity) hQw_ge
      _ = 676 * (Y_0 * F_min / Q_w0) := by ring
      _ ≤ 676 * Y_L0 := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hP0_x4 : P_0 ≤ x ^ (4 : ℕ) := by
    have hQr0_ge1 : 1 ≤ Q_r0 := one_le_mul_of_one_le_of_one_le hA hj
    refine max_le (one_le_pow₀ hx1.le) (max_le ?_ (max_le ?_ ?_))
    · calc F_min / Q_r0 ≤ F_min := div_le_self (by linarith) hQr0_ge1
        _ ≤ F * M := (min_le_left _ _).trans (le_mul_of_one_le_right (by linarith) hM)
        _ ≤ x ^ (4 : ℕ) := hFM_x4
    · exact (div_le_self (by positivity) hQr0_ge1).trans hFM_x4
    · calc Real.sqrt (F_min ^ 3 * M_max) / Q_r0 ≤ Real.sqrt (F_min ^ 3 * M_max) := div_le_self (Real.sqrt_nonneg _) hQr0_ge1
        _ ≤ Real.sqrt (x ^ (8 : ℕ)) := Real.sqrt_le_sqrt hF3M_x8
        _ = x ^ (4 : ℕ) := by rw [show x ^ (8 : ℕ) = (x ^ (4 : ℕ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hPneed_x6 : P_need ≤ x ^ (6 : ℕ) := by
    have hx8d_x : x ^ (8 * δ) ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)).trans_eq (Real.rpow_one x)
    calc P_need ≤ 16 * x ^ (8 * δ) * P_0 := hPneed_le
      _ ≤ 16 * x * x ^ (4 : ℕ) := by gcongr
      _ ≤ (x * x) * x ^ (4 : ℕ) := mul_le_mul_of_nonneg_right (by nlinarith only [hx]) (by positivity)
      _ = x ^ (6 : ℕ) := by ring
  have hYtot_x4 : Y_tot ≤ x ^ (4 : ℕ) := by
    calc Y_tot ≤ 169 * Y_0 := hYtot_le
      _ ≤ 169 * x ^ (3 : ℕ) := mul_le_mul_of_nonneg_left hY0_x3 (by norm_num)
      _ ≤ x * x ^ (3 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hx]) (by positivity)
      _ = x ^ (4 : ℕ) := by ring
  have hYLw_x4 : Y_L_w ≤ x ^ (4 : ℕ) := by
    refine (max_le (le_max_left _ _) ?_).trans hYtot_x4
    have hFM_Qw : F_min ≤ Q_w := by
      have h1 : 4 * F_min / Q_r ≤ P_need := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : 4 * F_min ≤ Q_w := (div_le_iff₀ hQr_pos).mp h1 |>.trans_eq (by dsimp only [Q_w]; ring)
      linarith
    exact (div_le_iff₀ (by dsimp only [Q_w]; positivity)).mpr (mul_le_mul_of_nonneg_left hFM_Qw (by dsimp only [Y_tot]; positivity))
  -- Clean `δ = 0` `B_np` and `B_pa` models matching `scs_high_osc_exp_closure`!
  set reg_np0 : ℝ := Real.sqrt (max A (Real.sqrt h₁)) * Real.sqrt (A * (F * M)) * max F₀ (Real.sqrt (max 1 (F * M / Q_r0)))
  set exc_np0 : ℝ := (1 / F₀ ^ (4 : ℕ)) * Real.sqrt (max A (Real.sqrt (Y_0 * h₁))) * Real.sqrt (A * max 1 (F * M / Q_r0) * (F * M))
  set reg_pa0 : ℝ := Real.sqrt P_0 * Real.sqrt (max A (Real.sqrt (P_0 * h₁))) * Real.sqrt (A * (F * M)) * F₀
  set exc_pa0 : ℝ := (1 / F₀ ^ (4 : ℕ)) * Real.sqrt (max A (Real.sqrt (Y_L0 * P_0 * h₁))) * Real.sqrt (Q_w0 * F * M)
  have hreg_np0_pos : 0 < reg_np0 := by dsimp only [reg_np0]; positivity
  have hexc_np0_pos : 0 < exc_np0 := by dsimp only [exc_np0]; positivity
  have hreg_pa0_pos : 0 < reg_pa0 := by dsimp only [reg_pa0]; positivity
  have hexc_pa0_pos : 0 < exc_pa0 := by dsimp only [exc_pa0]; positivity
  have hlam4_inv : 1 / |lam| ^ 4 ≤ 64 ^ 4 * (1 / F₀ ^ (4 : ℕ)) := by
    have h1 : (F₀ / 64) ^ 4 ≤ |lam| ^ 4 := pow_le_pow_left₀ (by positivity) hlam_lo 4
    have h2 : 1 / |lam| ^ 4 ≤ 1 / (F₀ / 64) ^ 4 := div_le_div_of_nonneg_left zero_le_one (by positivity) h1
    exact h2.trans_eq (by ring)
  have h1FM_Qr : 1 + F * M / Q_r ≤ 8 * max 1 (F * M / Q_r0) := by
    have h1 : F * M / Q_r ≤ 4 * (F * M / Q_r0) := by
      rw [show 4 * (F * M / Q_r0) = F * M / (Q_r0 / 4) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hQr_lo
    linarith [le_max_left (1 : ℝ) (F * M / Q_r0), le_max_right (1 : ℝ) (F * M / Q_r0)]
  -- Bound `B_np ≤ 10^15 * x ^ (20 * δ) * max reg_np0 exc_np0`
  have hBnp_le : B_np ≤ 10 ^ 15 * x ^ (20 * δ) * max reg_np0 exc_np0 := by
    have h1 : Real.sqrt (A_c + h₁ ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (|lam| + Real.sqrt (1 + F * M / Q_r)) ≤
        10 ^ 6 * x ^ (20 * δ) * reg_np0 := by
      have hh_pow : h₁ ^ (1 / 2 + δ) ≤ x ^ δ * Real.sqrt h₁ := by
        have h1 := scs_rpow_half_add_le hδ zero_le_one hh1_pos.le (by rw [Real.rpow_one]; exact hh1_x) hx1.le
        simpa only [one_mul] using h1
      have hx1_ge1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1.le hδ.le
      have hsqL : Real.sqrt (A_c + h₁ ^ (1 / 2 + δ)) ≤ 3 * x ^ δ * Real.sqrt (max A (Real.sqrt h₁)) := by
        have hsum : A_c + h₁ ^ (1 / 2 + δ) ≤ 9 * x ^ (2 * δ) * max A (Real.sqrt h₁) := by
          have hx12 : x ^ δ ≤ x ^ (2 * δ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
          have hm1 : A ≤ max A (Real.sqrt h₁) := le_max_left _ _
          have hm2 : Real.sqrt h₁ ≤ max A (Real.sqrt h₁) := le_max_right _ _
          nlinarith only [hAc_le, hh_pow, hm1, hm2, hx1_ge1, hx12, hA]
        calc Real.sqrt (A_c + h₁ ^ (1 / 2 + δ)) ≤ Real.sqrt (9 * x ^ (2 * δ) * max A (Real.sqrt h₁)) := Real.sqrt_le_sqrt hsum
          _ = 3 * x ^ δ * Real.sqrt (max A (Real.sqrt h₁)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
                show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
                Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 2 * δ * (1 / 2 : ℝ) = δ by ring]
      have hsqA : Real.sqrt (A_c * (F * M)) ≤ 2 * Real.sqrt (A * (F * M)) := by
        calc Real.sqrt (A_c * (F * M)) ≤ Real.sqrt (4 * (A * (F * M))) :=
              Real.sqrt_le_sqrt (by nlinarith only [hAc_le, show (0 : ℝ) ≤ F * M by positivity])
          _ = 2 * Real.sqrt (A * (F * M)) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlam_add : |lam| + Real.sqrt (1 + F * M / Q_r) ≤ 67 * max F₀ (Real.sqrt (max 1 (F * M / Q_r0))) := by
        have hsq8 : Real.sqrt (1 + F * M / Q_r) ≤ 3 * Real.sqrt (max 1 (F * M / Q_r0)) := by
          calc Real.sqrt (1 + F * M / Q_r) ≤ Real.sqrt (9 * max 1 (F * M / Q_r0)) :=
                Real.sqrt_le_sqrt (by linarith [le_max_left (1 : ℝ) (F * M / Q_r0)])
            _ = 3 * Real.sqrt (max 1 (F * M / Q_r0)) := by
                rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith [le_max_left F₀ (Real.sqrt (max 1 (F * M / Q_r0))),
          le_max_right F₀ (Real.sqrt (max 1 (F * M / Q_r0)))]
      have hxd_20 : x ^ δ ≤ x ^ (20 * δ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      calc Real.sqrt (A_c + h₁ ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (|lam| + Real.sqrt (1 + F * M / Q_r))
          ≤ (3 * x ^ δ * Real.sqrt (max A (Real.sqrt h₁))) * (2 * Real.sqrt (A * (F * M))) *
              (67 * max F₀ (Real.sqrt (max 1 (F * M / Q_r0)))) := by gcongr
        _ = 402 * x ^ δ * reg_np0 := by dsimp only [reg_np0]; ring
        _ ≤ 10 ^ 6 * x ^ (20 * δ) * reg_np0 := by gcongr; norm_num
    have h2 : (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q_r) * (F * M)) ≤
        10 ^ 14 * x ^ (20 * δ) * exc_np0 := by
      have hYh_x5 : Y_tot * h₁ ≤ x ^ (5 : ℝ) := by
        calc Y_tot * h₁ ≤ x ^ (4 : ℕ) * x := mul_le_mul hYtot_x4 hh1_x (by linarith) (by positivity)
          _ = x ^ (5 : ℕ) := by ring
          _ = x ^ (5 : ℝ) := (Real.rpow_natCast x 5).symm
      have hYh_pow : (Y_tot * h₁) ^ (1 / 2 + δ) ≤ 13 * x ^ (5 * δ) * Real.sqrt (Y_0 * h₁) := by
        have ha := scs_rpow_half_add_le hδ (by norm_num : (0 : ℝ) ≤ 5) (by positivity) hYh_x5 hx1.le
        have hb : Real.sqrt (Y_tot * h₁) ≤ 13 * Real.sqrt (Y_0 * h₁) := by
          calc Real.sqrt (Y_tot * h₁) ≤ Real.sqrt (169 * (Y_0 * h₁)) :=
                Real.sqrt_le_sqrt (by nlinarith only [hYtot_le, show (0 : ℝ) ≤ h₁ by linarith])
            _ = 13 * Real.sqrt (Y_0 * h₁) := by
                rw [Real.sqrt_mul (by norm_num), show (169 : ℝ) = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc (Y_tot * h₁) ^ (1 / 2 + δ) ≤ x ^ (5 * δ) * (13 * Real.sqrt (Y_0 * h₁)) :=
              ha.trans (mul_le_mul_of_nonneg_left hb (by positivity))
          _ = 13 * x ^ (5 * δ) * Real.sqrt (Y_0 * h₁) := by ring
      have hx5_ge1 : 1 ≤ x ^ (5 * δ) := Real.one_le_rpow hx1.le (by positivity)
      have hsqL : Real.sqrt (A_c + (Y_tot * h₁) ^ (1 / 2 + δ)) ≤ 5 * x ^ (3 * δ) * Real.sqrt (max A (Real.sqrt (Y_0 * h₁))) := by
        have hsum : A_c + (Y_tot * h₁) ^ (1 / 2 + δ) ≤ 25 * x ^ (6 * δ) * max A (Real.sqrt (Y_0 * h₁)) := by
          have hx56 : x ^ (5 * δ) ≤ x ^ (6 * δ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
          have hm1 : A ≤ max A (Real.sqrt (Y_0 * h₁)) := le_max_left _ _
          have hm2 : Real.sqrt (Y_0 * h₁) ≤ max A (Real.sqrt (Y_0 * h₁)) := le_max_right _ _
          nlinarith only [hAc_le, hYh_pow, hm1, hm2, hx5_ge1, hx56, hA]
        calc Real.sqrt (A_c + (Y_tot * h₁) ^ (1 / 2 + δ)) ≤ Real.sqrt (25 * x ^ (6 * δ) * max A (Real.sqrt (Y_0 * h₁))) :=
              Real.sqrt_le_sqrt hsum
          _ = 5 * x ^ (3 * δ) * Real.sqrt (max A (Real.sqrt (Y_0 * h₁))) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
                show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
                Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 6 * δ * (1 / 2 : ℝ) = 3 * δ by ring]
      have hsqR : Real.sqrt (A_c * (1 + F * M / Q_r) * (F * M)) ≤ 6 * Real.sqrt (A * max 1 (F * M / Q_r0) * (F * M)) := by
        calc Real.sqrt (A_c * (1 + F * M / Q_r) * (F * M))
            ≤ Real.sqrt (36 * (A * max 1 (F * M / Q_r0) * (F * M))) :=
              Real.sqrt_le_sqrt (by
                have ha : A_c * (1 + F * M / Q_r) ≤ (4 * A) * (8 * max 1 (F * M / Q_r0)) :=
                  mul_le_mul hAc_le h1FM_Qr (by positivity) (by linarith)
                have hb : (4 * A) * (8 * max 1 (F * M / Q_r0)) ≤ 36 * (A * max 1 (F * M / Q_r0)) := by
                  have hnn : 0 ≤ A * max 1 (F * M / Q_r0) := by positivity
                  nlinarith only [hnn]
                calc A_c * (1 + F * M / Q_r) * (F * M) ≤ (36 * (A * max 1 (F * M / Q_r0))) * (F * M) :=
                      mul_le_mul_of_nonneg_right (ha.trans hb) (by positivity)
                  _ = 36 * (A * max 1 (F * M / Q_r0) * (F * M)) := by ring)
          _ = 6 * Real.sqrt (A * max 1 (F * M / Q_r0) * (F * M)) := by
              rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hx3_20 : x ^ (3 * δ) ≤ x ^ (20 * δ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      calc (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q_r) * (F * M))
          ≤ (64 ^ 4 * (1 / F₀ ^ (4 : ℕ))) * (5 * x ^ (3 * δ) * Real.sqrt (max A (Real.sqrt (Y_0 * h₁)))) *
              (6 * Real.sqrt (A * max 1 (F * M / Q_r0) * (F * M))) := by gcongr
        _ = 30 * 64 ^ 4 * x ^ (3 * δ) * exc_np0 := by dsimp only [exc_np0]; ring
        _ ≤ 10 ^ 14 * x ^ (20 * δ) * exc_np0 := by gcongr; norm_num
    have hm1 : reg_np0 ≤ max reg_np0 exc_np0 := le_max_left _ _
    have hm2 : exc_np0 ≤ max reg_np0 exc_np0 := le_max_right _ _
    have h1' : Real.sqrt (A_c + h₁ ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * (|lam| + Real.sqrt (1 + F * M / Q_r)) ≤
        10 ^ 6 * x ^ (20 * δ) * max reg_np0 exc_np0 :=
      h1.trans (mul_le_mul_of_nonneg_left hm1 (by positivity))
    have h2' : (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (1 + F * M / Q_r) * (F * M)) ≤
        10 ^ 14 * x ^ (20 * δ) * max reg_np0 exc_np0 :=
      h2.trans (mul_le_mul_of_nonneg_left hm2 (by positivity))
    have hnn : 0 ≤ x ^ (20 * δ) * max reg_np0 exc_np0 := by positivity
    dsimp only [B_np]; linarith only [h1', h2', hnn]
  -- Bound `B_pa ≤ 10^15 * x ^ (20 * δ) * max reg_pa0 exc_pa0`
  have hBpa_le : B_pa ≤ 10 ^ 15 * x ^ (20 * δ) * max reg_pa0 exc_pa0 := by
    have hsqP : Real.sqrt P_need ≤ 4 * x ^ (4 * δ) * Real.sqrt P_0 := by
      calc Real.sqrt P_need ≤ Real.sqrt (16 * x ^ (8 * δ) * P_0) := Real.sqrt_le_sqrt hPneed_le
        _ = 4 * x ^ (4 * δ) * Real.sqrt P_0 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 8 * δ * (1 / 2 : ℝ) = 4 * δ by ring]
    have h1 : Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * |lam| ≤
        10 ^ 7 * x ^ (20 * δ) * reg_pa0 := by
      have hPh_x7 : P_need * h₁ ≤ x ^ (7 : ℝ) := by
        calc P_need * h₁ ≤ x ^ (6 : ℕ) * x := mul_le_mul hPneed_x6 hh1_x (by linarith) (by positivity)
          _ = x ^ (7 : ℕ) := by ring
          _ = x ^ (7 : ℝ) := (Real.rpow_natCast x 7).symm
      have hPh_pow : (P_need * h₁) ^ (1 / 2 + δ) ≤ 4 * x ^ (11 * δ) * Real.sqrt (P_0 * h₁) := by
        have ha := scs_rpow_half_add_le hδ (by norm_num : (0 : ℝ) ≤ 7) (by positivity) hPh_x7 hx1.le
        have hb : Real.sqrt (P_need * h₁) ≤ 4 * x ^ (4 * δ) * Real.sqrt (P_0 * h₁) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
          exact (mul_le_mul_of_nonneg_right hsqP (Real.sqrt_nonneg _)).trans_eq (by ring)
        calc (P_need * h₁) ^ (1 / 2 + δ) ≤ x ^ (7 * δ) * (4 * x ^ (4 * δ) * Real.sqrt (P_0 * h₁)) :=
              ha.trans (mul_le_mul_of_nonneg_left hb (by positivity))
          _ = 4 * (x ^ (7 * δ) * x ^ (4 * δ)) * Real.sqrt (P_0 * h₁) := by ring
          _ = 4 * x ^ (11 * δ) * Real.sqrt (P_0 * h₁) := by rw [← Real.rpow_add hx_pos]; ring_nf
      have hx11_ge1 : 1 ≤ x ^ (11 * δ) := Real.one_le_rpow hx1.le (by positivity)
      have hsqL : Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) ≤
          3 * x ^ (6 * δ) * Real.sqrt (max A (Real.sqrt (P_0 * h₁))) := by
        have hsum : A_c + (P_need * h₁) ^ (1 / 2 + δ) ≤ 9 * x ^ (12 * δ) * max A (Real.sqrt (P_0 * h₁)) := by
          have hx11_12 : x ^ (11 * δ) ≤ x ^ (12 * δ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
          have hm1 : A ≤ max A (Real.sqrt (P_0 * h₁)) := le_max_left _ _
          have hm2 : Real.sqrt (P_0 * h₁) ≤ max A (Real.sqrt (P_0 * h₁)) := le_max_right _ _
          nlinarith only [hAc_le, hPh_pow, hm1, hm2, hx11_ge1, hx11_12, hA]
        calc Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) ≤ Real.sqrt (9 * x ^ (12 * δ) * max A (Real.sqrt (P_0 * h₁))) :=
              Real.sqrt_le_sqrt hsum
          _ = 3 * x ^ (6 * δ) * Real.sqrt (max A (Real.sqrt (P_0 * h₁))) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
                show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
                Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 12 * δ * (1 / 2 : ℝ) = 6 * δ by ring]
      have hsqA : Real.sqrt (A_c * (F * M)) ≤ 2 * Real.sqrt (A * (F * M)) := by
        calc Real.sqrt (A_c * (F * M)) ≤ Real.sqrt (4 * (A * (F * M))) :=
              Real.sqrt_le_sqrt (by nlinarith only [hAc_le, show (0 : ℝ) ≤ F * M by positivity])
          _ = 2 * Real.sqrt (A * (F * M)) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hx10_20 : x ^ (4 * δ) * x ^ (6 * δ) ≤ x ^ (20 * δ) := by
        rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      calc Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * |lam|
          ≤ (4 * x ^ (4 * δ) * Real.sqrt P_0) * (3 * x ^ (6 * δ) * Real.sqrt (max A (Real.sqrt (P_0 * h₁)))) *
              (2 * Real.sqrt (A * (F * M))) * (64 * F₀) := by gcongr
        _ = 1536 * (x ^ (4 * δ) * x ^ (6 * δ)) * reg_pa0 := by dsimp only [reg_pa0]; ring
        _ ≤ 10 ^ 7 * x ^ (20 * δ) * reg_pa0 := by gcongr; norm_num
    have h2 : (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M) ≤
        10 ^ 14 * x ^ (20 * δ) * exc_pa0 := by
      have hYPh_x11 : Y_L_w * P_need * h₁ ≤ x ^ (11 : ℝ) := by
        calc Y_L_w * P_need * h₁ ≤ x ^ (4 : ℕ) * x ^ (6 : ℕ) * x :=
              mul_le_mul (mul_le_mul hYLw_x4 hPneed_x6 (by positivity) (by positivity)) hh1_x (by linarith) (by positivity)
          _ = x ^ (11 : ℕ) := by ring
          _ = x ^ (11 : ℝ) := (Real.rpow_natCast x 11).symm
      have hsq_YPh : Real.sqrt (Y_L_w * P_need * h₁) ≤ 104 * x ^ (4 * δ) * Real.sqrt (Y_L0 * P_0 * h₁) := by
        have ha : Y_L_w * P_need * h₁ ≤ (676 * 16 * x ^ (8 * δ)) * (Y_L0 * P_0 * h₁) := by
          calc Y_L_w * P_need * h₁ ≤ (676 * Y_L0) * (16 * x ^ (8 * δ) * P_0) * h₁ :=
                mul_le_mul_of_nonneg_right (mul_le_mul hYLw_le hPneed_le (by positivity) (by positivity)) (by linarith)
            _ = (676 * 16 * x ^ (8 * δ)) * (Y_L0 * P_0 * h₁) := by ring
        calc Real.sqrt (Y_L_w * P_need * h₁) ≤ Real.sqrt (104 ^ 2 * x ^ (8 * δ) * (Y_L0 * P_0 * h₁)) :=
              Real.sqrt_le_sqrt (ha.trans (by
                have hnn : 0 ≤ x ^ (8 * δ) * (Y_L0 * P_0 * h₁) := by positivity
                nlinarith only [hnn]))
          _ = 104 * x ^ (4 * δ) * Real.sqrt (Y_L0 * P_0 * h₁) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
                Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 8 * δ * (1 / 2 : ℝ) = 4 * δ by ring]
      have hYPh_pow : (Y_L_w * P_need * h₁) ^ (1 / 2 + δ) ≤ 104 * x ^ (15 * δ) * Real.sqrt (Y_L0 * P_0 * h₁) := by
        have ha := scs_rpow_half_add_le hδ (by norm_num : (0 : ℝ) ≤ 11) (by positivity) hYPh_x11 hx1.le
        calc (Y_L_w * P_need * h₁) ^ (1 / 2 + δ) ≤ x ^ (11 * δ) * (104 * x ^ (4 * δ) * Real.sqrt (Y_L0 * P_0 * h₁)) :=
              ha.trans (mul_le_mul_of_nonneg_left hsq_YPh (by positivity))
          _ = 104 * (x ^ (11 * δ) * x ^ (4 * δ)) * Real.sqrt (Y_L0 * P_0 * h₁) := by ring
          _ = 104 * x ^ (15 * δ) * Real.sqrt (Y_L0 * P_0 * h₁) := by rw [← Real.rpow_add hx_pos]; ring_nf
      have hx15_ge1 : 1 ≤ x ^ (15 * δ) := Real.one_le_rpow hx1.le (by positivity)
      have hsqL : Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) ≤
          11 * x ^ (8 * δ) * Real.sqrt (max A (Real.sqrt (Y_L0 * P_0 * h₁))) := by
        have hsum : A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ) ≤ 121 * x ^ (16 * δ) * max A (Real.sqrt (Y_L0 * P_0 * h₁)) := by
          have hx15_16 : x ^ (15 * δ) ≤ x ^ (16 * δ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
          have hm1 : A ≤ max A (Real.sqrt (Y_L0 * P_0 * h₁)) := le_max_left _ _
          have hm2 : Real.sqrt (Y_L0 * P_0 * h₁) ≤ max A (Real.sqrt (Y_L0 * P_0 * h₁)) := le_max_right _ _
          nlinarith only [hAc_le, hYPh_pow, hm1, hm2, hx15_ge1, hx15_16, hA]
        calc Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ))
            ≤ Real.sqrt (121 * x ^ (16 * δ) * max A (Real.sqrt (Y_L0 * P_0 * h₁))) := Real.sqrt_le_sqrt hsum
          _ = 11 * x ^ (8 * δ) * Real.sqrt (max A (Real.sqrt (Y_L0 * P_0 * h₁))) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
                show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
                Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show 16 * δ * (1 / 2 : ℝ) = 8 * δ by ring]
      have hsqQ : Real.sqrt (Q_w * F * M) ≤ 2 * x ^ (4 * δ) * Real.sqrt (Q_w0 * F * M) := by
        calc Real.sqrt (Q_w * F * M) ≤ Real.sqrt (4 * x ^ (8 * δ) * (Q_w0 * F * M)) :=
              Real.sqrt_le_sqrt (by
                have := mul_le_mul_of_nonneg_right hQw_le (show (0 : ℝ) ≤ F * M by positivity)
                linarith only [this, show 4 * x ^ (8 * δ) * Q_w0 * (F * M) = 4 * x ^ (8 * δ) * (Q_w0 * F * M) by ring,
                  show Q_w * (F * M) = Q_w * F * M by ring])
          _ = 2 * x ^ (4 * δ) * Real.sqrt (Q_w0 * F * M) := by
              have hx4 : Real.sqrt (x ^ (8 * δ)) = x ^ (4 * δ) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; congr 1; ring
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hx4]
      have hx12_20 : x ^ (8 * δ) * x ^ (4 * δ) ≤ x ^ (20 * δ) := by
        rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      calc (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)
          ≤ (64 ^ 4 * (1 / F₀ ^ (4 : ℕ))) * (11 * x ^ (8 * δ) * Real.sqrt (max A (Real.sqrt (Y_L0 * P_0 * h₁)))) *
              (2 * x ^ (4 * δ) * Real.sqrt (Q_w0 * F * M)) := by gcongr
        _ = 22 * 64 ^ 4 * (x ^ (8 * δ) * x ^ (4 * δ)) * exc_pa0 := by dsimp only [exc_pa0]; ring
        _ ≤ 10 ^ 14 * x ^ (20 * δ) * exc_pa0 := by gcongr; norm_num
    have hm1 : reg_pa0 ≤ max reg_pa0 exc_pa0 := le_max_left _ _
    have hm2 : exc_pa0 ≤ max reg_pa0 exc_pa0 := le_max_right _ _
    have h1' : Real.sqrt P_need * Real.sqrt (A_c + (P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * |lam| ≤
        10 ^ 7 * x ^ (20 * δ) * max reg_pa0 exc_pa0 :=
      h1.trans (mul_le_mul_of_nonneg_left hm1 (by positivity))
    have h2' : (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * h₁) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M) ≤
        10 ^ 14 * x ^ (20 * δ) * max reg_pa0 exc_pa0 :=
      h2.trans (mul_le_mul_of_nonneg_left hm2 (by positivity))
    have hnn : 0 ≤ x ^ (20 * δ) * max reg_pa0 exc_pa0 := by positivity
    dsimp only [B_pa]; linarith only [h1', h2', hnn]
  -- Evaluate the pure `δ = 0` product directly via `hpoly`!
  have hmain0 : (Real.sqrt (A * j) / Q₀ * B * C / F₀ ^ ((3 : ℝ) / 2)) *
      min (max reg_np0 exc_np0) (max reg_pa0 exc_pa0) ≤ (64 : ℝ) ^ 12 * x ^ ((8 : ℝ) / 9 + 60 * δ₀) := by
    have hle : (Real.sqrt (A * j) / Q₀ * B * C / F₀ ^ ((3 : ℝ) / 2)) *
        min (max reg_np0 exc_np0) (max reg_pa0 exc_pa0) ≤ x ^ ((8 : ℝ) / 9 + 12 * s) := by
      refine scs_le_rpow_of_log_div_le hx1 (by positivity) ?_
      have hL_P0 : scsLog x P_0 = max 0 (max (scsLog x F_min - (scsLog x A + scsLog x j))
          (max (scsLog x F_min + scsLog x M_max - (scsLog x A + scsLog x j)) ((3 * scsLog x F_min + scsLog x M_max) / 2 - (scsLog x A + scsLog x j)))) := by
        dsimp only [P_0, Q_r0]
        rw [scs_log_div_max hx1 zero_lt_one (by positivity),
          scs_log_div_max hx1 (by positivity) (by positivity),
          scs_log_div_max hx1 (by positivity) (by positivity),
          show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
          scs_log_div_div (by linarith) (by positivity),
          scs_log_div_div (by positivity) (by positivity),
          scs_log_div_div (by positivity) (by positivity),
          scs_log_div_mul (by linarith) (by linarith),
          ← hFM_eq, scs_log_div_mul (by linarith) (by linarith),
          scs_log_div_sqrt (by positivity), scs_log_div_mul (by positivity) (by linarith),
          show scsLog x (F_min ^ 3) = 3 * scsLog x F_min from by unfold scsLog; rw [Real.log_pow]; push_cast; ring]
      have hL_Y0 : scsLog x Y_0 = max 0 (-2 * scsLog x X_0) := by
        dsimp only [Y_0]
        rw [scs_log_div_max hx1 zero_lt_one (by positivity),
          show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
          scs_log_div_div zero_lt_one (by positivity),
          show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
          show scsLog x (X_0 ^ 2) = 2 * scsLog x X_0 from by unfold scsLog; rw [Real.log_pow]; push_cast; ring]
        ring_nf
      have hL_Qw0 : scsLog x Q_w0 = (scsLog x A + scsLog x j) + scsLog x P_0 := by
        dsimp only [Q_w0, Q_r0]
        rw [scs_log_div_mul (by positivity) (by linarith), scs_log_div_mul (by linarith) (by linarith)]
      have hL_YL0 : scsLog x Y_L0 = max 0 (scsLog x Y_0 + scsLog x F_min - scsLog x Q_w0) := by
        dsimp only [Y_L0]
        rw [scs_log_div_max hx1 zero_lt_one (by positivity),
          show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
          scs_log_div_div (by positivity) hQw0_pos, scs_log_div_mul (by positivity) (by linarith)]
      have hL_pre : scsLog x (Real.sqrt (A * j) / Q₀ * B * C / F₀ ^ ((3 : ℝ) / 2)) =
          (scsLog x A + scsLog x j) / 2 - scsLog x Q₀ + scsLog x B + scsLog x C - 3 / 2 * scsLog x F₀ := by
        rw [scs_log_div_div (by positivity) (by positivity), scs_log_div_mul (by positivity) (by linarith),
          scs_log_div_mul (by positivity) (by linarith), scs_log_div_div (by positivity) (by linarith),
          scs_log_div_sqrt (by positivity), scs_log_div_mul (by linarith) (by linarith),
          scs_log_div_rpow (by linarith)]
      have hL_maxFM : scsLog x (max 1 (F * M / Q_r0)) = max 0 (scsLog x F_min + scsLog x M_max - (scsLog x A + scsLog x j)) := by
        dsimp only [Q_r0]
        rw [scs_log_div_max hx1 zero_lt_one (by positivity),
          show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
          scs_log_div_div (by positivity) (by positivity), ← hFM_eq,
          scs_log_div_mul (by linarith) (by linarith), scs_log_div_mul (by linarith) (by linarith)]
      have hL_F04 : scsLog x (1 / F₀ ^ (4 : ℕ)) = -4 * scsLog x F₀ := by
        rw [scs_log_div_div zero_lt_one (by positivity),
          show scsLog x 1 = 0 from by unfold scsLog; rw [Real.log_one, zero_div],
          show scsLog x (F₀ ^ (4 : ℕ)) = 4 * scsLog x F₀ from by unfold scsLog; rw [Real.log_pow]; push_cast; ring]
        ring
      have hL_rnp : scsLog x reg_np0 = max (scsLog x A) (scsLog x h₁ / 2) / 2 + (scsLog x A + (scsLog x F_min + scsLog x M_max)) / 2 +
          max (scsLog x F₀) (max 0 (scsLog x F_min + scsLog x M_max - (scsLog x A + scsLog x j)) / 2) := by
        dsimp only [reg_np0]
        rw [scs_log_div_mul (by positivity) (by positivity), scs_log_div_mul (by positivity) (by positivity),
          scs_log_div_sqrt (by positivity), scs_log_div_sqrt (by positivity),
          scs_log_div_max hx1 hA_pos (by positivity), scs_log_div_sqrt hh1_pos,
          scs_log_div_max hx1 hF0_pos (by positivity), scs_log_div_sqrt (by positivity), hL_maxFM,
          scs_log_div_mul hA_pos (by positivity), ← hFM_eq, scs_log_div_mul hFmin_pos hMmax_pos]
      have hL_enp : scsLog x exc_np0 = -4 * scsLog x F₀ + max (scsLog x A) ((scsLog x Y_0 + scsLog x h₁) / 2) / 2 +
          (scsLog x A + max 0 (scsLog x F_min + scsLog x M_max - (scsLog x A + scsLog x j)) + (scsLog x F_min + scsLog x M_max)) / 2 := by
        dsimp only [exc_np0]
        rw [scs_log_div_mul (by positivity) (by positivity), scs_log_div_mul (by positivity) (by positivity),
          hL_F04, scs_log_div_sqrt (by positivity), scs_log_div_sqrt (by positivity),
          scs_log_div_max hx1 hA_pos (by positivity), scs_log_div_sqrt (by positivity),
          scs_log_div_mul hY0_pos hh1_pos,
          scs_log_div_mul (by positivity) (by positivity), scs_log_div_mul hA_pos (by positivity),
          hL_maxFM, ← hFM_eq, scs_log_div_mul hFmin_pos hMmax_pos]
      have hL_rpa : scsLog x reg_pa0 = scsLog x P_0 / 2 + max (scsLog x A) ((scsLog x h₁ + scsLog x P_0) / 2) / 2 + (scsLog x A + (scsLog x F_min + scsLog x M_max)) / 2 + scsLog x F₀ := by
        have hmaxA : scsLog x (max A (Real.sqrt (P_0 * h₁))) = max (scsLog x A) ((scsLog x h₁ + scsLog x P_0) / 2) := by
          rw [scs_log_div_max hx1 hA_pos (by positivity), scs_log_div_sqrt (by positivity),
            scs_log_div_mul hP0_pos hh1_pos, add_comm (scsLog x P_0) (scsLog x h₁)]
        dsimp only [reg_pa0]
        rw [← hFM_eq, scs_log_div_mul (by positivity) hF0_pos, scs_log_div_mul (by positivity) (by positivity),
          scs_log_div_mul (by positivity) (by positivity),
          scs_log_div_sqrt hP0_pos, scs_log_div_sqrt (by positivity), scs_log_div_sqrt (by positivity),
          hmaxA, scs_log_div_mul hA_pos (by positivity), scs_log_div_mul hFmin_pos hMmax_pos]
      have hL_epa : scsLog x exc_pa0 = -4 * scsLog x F₀ + max (scsLog x A) ((scsLog x Y_L0 + scsLog x h₁ + scsLog x P_0) / 2) / 2 + (scsLog x Q_w0 + (scsLog x F_min + scsLog x M_max)) / 2 := by
        dsimp only [exc_pa0]
        rw [mul_assoc Q_w0 F M, ← hFM_eq, scs_log_div_mul (by positivity) (by positivity), scs_log_div_mul (by positivity) (by positivity),
          hL_F04, scs_log_div_sqrt (by positivity), scs_log_div_sqrt (by positivity),
          scs_log_div_max hx1 hA_pos (by positivity), scs_log_div_sqrt (by positivity),
          scs_log_div_mul (by positivity) hh1_pos, scs_log_div_mul hYL0_pos hP0_pos,
          scs_log_div_mul hQw0_pos (by positivity), scs_log_div_mul hFmin_pos hMmax_pos]
        congr 2; congr 1; congr 1; congr 1; ring
      rw [scs_log_div_mul (by positivity) (by positivity),
        scs_log_div_min hx1 (by positivity) (by positivity),
        scs_log_div_max hx1 hreg_np0_pos hexc_np0_pos,
        scs_log_div_max hx1 hreg_pa0_pos hexc_pa0_pos,
        hL_pre, hL_rnp, hL_enp, hL_rpa, hL_epa, hL_YL0, hL_Qw0, hL_Y0, hL_P0, hLX0]
      exact hpoly
    refine hle.trans_eq ?_
    rw [Real.rpow_add hx_pos, show (12 : ℝ) * s = ((12 : ℕ) : ℝ) * s by norm_num, hL_64s 12,
      show 5 * ((12 : ℕ) : ℝ) * δ₀ = 60 * δ₀ by norm_num, ← mul_assoc, mul_comm (x ^ ((8 : ℝ) / 9)),
      mul_assoc, ← Real.rpow_add hx_pos]
  have hmin_le : min B_np B_pa ≤ 10 ^ 15 * x ^ (20 * δ) * min (max reg_np0 exc_np0) (max reg_pa0 exc_pa0) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact min_le_min hBnp_le hBpa_le
  calc (Real.sqrt (A * j) / Q₀ * B * C / F₀ ^ ((3 : ℝ) / 2)) * min B_np B_pa
      ≤ (Real.sqrt (A * j) / Q₀ * B * C / F₀ ^ ((3 : ℝ) / 2)) *
          (10 ^ 15 * x ^ (20 * δ) * min (max reg_np0 exc_np0) (max reg_pa0 exc_pa0)) :=
        mul_le_mul_of_nonneg_left hmin_le (by positivity)
    _ = 10 ^ 15 * x ^ (20 * δ) * ((Real.sqrt (A * j) / Q₀ * B * C / F₀ ^ ((3 : ℝ) / 2)) *
          min (max reg_np0 exc_np0) (max reg_pa0 exc_pa0)) := by ring
    _ ≤ 10 ^ 15 * x ^ (20 * δ) * ((64 : ℝ) ^ 12 * x ^ ((8 : ℝ) / 9 + 60 * δ₀)) :=
        mul_le_mul_of_nonneg_left hmain0 (by positivity)
    _ = 10 ^ 15 * (64 : ℝ) ^ 12 * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀) := by
        rw [show 10 ^ 15 * x ^ (20 * δ) * ((64 : ℝ) ^ 12 * x ^ ((8 : ℝ) / 9 + 60 * δ₀)) =
          10 ^ 15 * (64 : ℝ) ^ 12 * (x ^ (20 * δ) * x ^ ((8 : ℝ) / 9 + 60 * δ₀)) by ring,
          ← Real.rpow_add hx_pos]; congr 2; ring
    _ ≤ 10 ^ 16 * (64 : ℝ) ^ 12 * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀) := by gcongr <;> norm_num

end Bfi47Scs
