import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input1211Part2

namespace FgkmtInput1211
noncomputable section
open Complex MeasureTheory Set Filter Topology DirichletCharacter Metric
open scoped ArithmeticFunction.vonMangoldt BigOperators FourierTransform Real
namespace M
variable (t : ℝ)
lemma Ϭ {d : ℕ} [ἅ d] (χ : ğ d) (὘ : χ ≠ 1)
    {X L Y : ℝ} (ὃ : 1 ≤ X) (ὑ : 4 ≤ Real.log X)
    (ἵ : 0 < L) (Ἰ : L ≤ 2 * (√Ä / 4) * √(Real.log X))
    (Ὑ : 1 / 2 ≤ 1 - Ä / L) (ὒ : 2 ≤ rexp ((√Ä / 4) * √(Real.log X)))
    (ὄ : max 4 (8 * ï * (√Ä / 4) ^ 2) * (√(Real.log X)) ^ 2 ≤ rexp (1 / 12 * (√Ä / 4) * √(Real.log X)))
    (ὅ : √X ≤ Y) (ὓ : Y ≤ 2 * X)
    (὚ : ∀ s : ℂ, 1 - Ä / L ≤ s.re → s.re ≤ 1 + 1 / Real.log X → |s.im| ≤ rexp ((√Ä / 4) * √(Real.log X)) →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ï * L ^ 2) :
    ‖ϫ χ Y‖ ≤ 208 * (X ^ 2 * rexp (-(7 / 12 * (√Ä / 4)) * √(Real.log X))) := by
  set ἰ := √Ä / 4; set u := √(Real.log X); set a := 1 - Ä / L; set c := 1 + 1 / Real.log X
  set T := rexp (ἰ * u); set M := ï * L ^ 2; set Ἱ := X ^ 2 * rexp (-(7 / 12 * ἰ) * u)
  set ὆ := max 4 (8 * ï * ἰ ^ 2); set B := ï * ἰ ^ 2 * u ^ 2
  have ἱ : 0 < X := ĥ ὃ; have ἲ : 0 < u := Ĵ (by linarith)
  have Ἲ : u ^ 2 = Real.log X := Real.sq_sqrt (by linarith)
  have ἳ : 0 < ἰ := by dsimp [ἰ]; have := Ù; positivity
  have Ἳ : Ä = 16 * ἰ ^ 2 := by dsimp [ἰ]; rw [div_pow, Real.sq_sqrt Ù.le]; ring
  have Ἴ : 1 ≤ Y := (by simpa using Real.sqrt_le_sqrt ὃ : (1 : ℝ) ≤ √X).trans ὅ
  have ἴ : 0 < Y := ĥ Ἴ
  have ὇ : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr (by linarith : 0 < Real.log X)]
  have Ὀ : c ≤ 2 := by dsimp [c]; linarith [(div_le_one (by linarith : 0 < Real.log X)).mpr (by linarith : 1 ≤ Real.log X)]
  have ὔ := ἤ χ ὘ Ἴ Ὑ (by dsimp [a, c]; linarith [ἂ Ù ἵ, one_div_pos.mpr (by linarith : 0 < Real.log X)]) ὇ Ὀ (by linarith) (by dsimp [M]; have := Ϯ; positivity) ὚
  have Ἵ : Y ^ (c + 1) ≤ 24 * X ^ 2 := by
    have ὕ : Y ^ (c + 1) ≤ (2 : ℝ) ^ (c + 1) * X ^ (c + 1) := by rw [← Real.mul_rpow (by norm_num) ἱ.le]; exact Real.rpow_le_rpow ἴ.le ὓ (by linarith)
    have ἷ : (2 : ℝ) ^ (c + 1) ≤ 8 := (ą (by norm_num) (by linarith : c + 1 ≤ (3 : ℝ))).trans_eq (by norm_num)
    have ὖ : X ^ (c + 1) ≤ 3 * X ^ 2 := by
      rw [show c + 1 = 2 + 1 / Real.log X by dsimp [c]; ring, Real.rpow_add ἱ, Œ, ġ ἱ, mul_one_div_cancel (by linarith : Real.log X ≠ 0)]
      nlinarith [Ğ, Ų X]
    exact ὕ.trans ((Ū ἷ ὖ (by positivity) (by norm_num)).trans_eq (by ring))
  have Ὁ : Y ^ (a + 1) ≤ 4 * X ^ 2 * rexp (-4 * ἰ * u) := by
    rw [show Y ^ (a + 1) = Y ^ 2 * Y ^ (a - 1) by rw [← Œ Y, ← Real.rpow_add ἴ]; congr 1; ring]
    refine Ū (by nlinarith) ((Real.rpow_le_rpow_of_nonpos (Ĵ ἱ) ὅ (by dsimp [a]; linarith [ἂ Ù ἵ])).trans ?_) (ķ ἴ.le _) (by positivity)
    rw [ġ (Ĵ ἱ), Real.log_sqrt ἱ.le, ← Ἲ, show a - 1 = -(Ä / L) by dsimp [a]; ring]
    apply Ĩ
    have Ἶ : 8 * ἰ / u ≤ Ä / L := by rw [Ἳ, Ł ἲ ἵ]; nlinarith
    nlinarith [đ Ἶ (by positivity : 0 ≤ u ^ 2 / 2), show 8 * ἰ / u * (u ^ 2 / 2) = 4 * ἰ * u by field_simp [ἲ.ne']; ring]
  have Ὂ : (4 : ℝ) ≤ ὆ := Ŧ _ _; have Ὃ : 8 * ï * ἰ ^ 2 ≤ ὆ := Š _ _
  have Ἷ : 0 ≤ B := by dsimp [B]; have := Ϯ; positivity
  have ὀ : 4 * M ≤ 16 * B := by
    have ὗ := ē (Ĺ ἵ.le Ἰ 2) Ϯ.le
    dsimp [M, B]; linarith [show ï * (2 * ἰ * u) ^ 2 = 4 * (ï * ἰ ^ 2 * u ^ 2) by ring]
  have ἶ : 8 * B ≤ rexp (1 / 12 * ἰ * u) := (show 8 * B ≤ ὆ * u ^ 2 by dsimp [B]; rw [show 8 * (ï * ἰ ^ 2 * u ^ 2) = (8 * ï * ἰ ^ 2) * u ^ 2 by ring]; exact đ Ὃ (Ų u)).trans ὄ
  have Ὄ : (4 / (c - 1)) * Y ^ (c + 1) / T ≤ 96 * Ἱ := by
    rw [show c - 1 = 1 / u ^ 2 by dsimp [c]; rw [Ἲ]; ring, ἁ, div_inv_eq_mul, ň, show T⁻¹ = rexp (-ἰ * u) by dsimp [T]; rw [← Ś]; congr 1; ring, Ŵ]
    have ὁ : u ^ 2 ≤ rexp (5 / 12 * ἰ * u) :=
      ((show u ^ 2 ≤ ὆ * u ^ 2 by nlinarith only [Ὂ, Ų u]).trans ὄ).trans (Ĩ (by nlinarith only [ἳ, ἲ]))
    have ἷ : u ^ 2 * rexp (-ἰ * u) ≤ rexp (-(7 / 12 * ἰ) * u) :=
      (đ ὁ (Ř _).le).trans_eq (by rw [← ř]; congr 1; ring)
    exact (ē (đ Ἵ (Ř _).le) (by positivity : 0 ≤ 4 * u ^ 2)).trans
      ((show 4 * u ^ 2 * (24 * X ^ 2 * rexp (-ἰ * u)) = 96 * X ^ 2 * (u ^ 2 * rexp (-ἰ * u)) by ring).le.trans
        ((ē ἷ (by positivity)).trans_eq (by dsimp [Ἱ]; ring)))
  have Ὅ : 4 * M * Y ^ (a + 1) * T ≤ 64 * Ἱ := by
    have ὎ : B ≤ rexp (29 / 12 * ἰ * u) := (show B ≤ 8 * B by linarith only [Ἷ]).trans (ἶ.trans (Ĩ (by nlinarith only [ἳ, ἲ])))
    have ἷ : B * rexp (-4 * ἰ * u) * T ≤ rexp (-(7 / 12 * ἰ) * u) := by
      dsimp [T]; exact (đ (đ ὎ (Ř _).le) (Ř _).le).trans_eq (by rw [← ř, ← ř]; congr 1; ring)
    exact (đ (Ū ὀ Ὁ (ķ ἴ.le _) (by positivity)) (by linarith only [ὒ] : 0 ≤ T)).trans
      ((show 16 * B * (4 * X ^ 2 * rexp (-4 * ἰ * u)) * T = 64 * X ^ 2 * (B * rexp (-4 * ἰ * u) * T) by ring).le.trans
        ((ē ἷ (by positivity)).trans_eq (by dsimp [Ἱ]; ring)))
  have ὏ : 4 * M * Y ^ (c + 1) / T ^ 2 ≤ 48 * Ἱ := by
    have ὂ : (T ^ 2)⁻¹ = rexp (-2 * ἰ * u) := by dsimp [T]; rw [← Real.exp_nat_mul, ← Ś]; congr 1; push_cast; ring
    have ὐ : 8 * B ≤ rexp (17 / 12 * ἰ * u) := ἶ.trans (Ĩ (by nlinarith only [ἳ, ἲ]))
    have ἷ : 8 * B * rexp (-2 * ἰ * u) ≤ rexp (-(7 / 12 * ἰ) * u) :=
      (đ ὐ (Ř _).le).trans_eq (by rw [← ř]; congr 1; ring)
    exact (Ē (Ū ὀ Ἵ (ķ ἴ.le _) (by positivity)) (Ų T)).trans
      ((show 16 * B * (24 * X ^ 2) / T ^ 2 = 48 * X ^ 2 * (8 * B * rexp (-2 * ἰ * u)) by rw [ň, ὂ]; ring).le.trans
        ((ē ἷ (by positivity)).trans_eq (by dsimp [Ἱ]; ring)))
  linarith only [ὔ, Ὄ, Ὅ, ὏]
lemma ἢ :
    ∃ Ἱ Ἰ C : ℝ, 0 < Ἱ ∧ Ἱ < Ἰ ∧ 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ rexp (Ἱ * √(Real.log x)) ∧
        ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ rexp (Ἱ * √(Real.log x)) → Nat.Coprime d B →
          ∀ χ : ğ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
            ‖∑ n ∈ ŧ 1 y, (Ĉ n : ℂ) * χ (n : ZMod d)‖ ≤
              C * (x : ℝ) * rexp (-Ἰ * √(Real.log x)) := by
  set ἰ : ℝ := √Ä / 4; set Ἱ : ℝ := ἰ / 8; set Ἰ : ℝ := ἰ / 4
  have ἴ : 0 < ἰ := by dsimp [ἰ]; have := Ù; positivity
  refine ⟨Ἱ, Ἰ, 500, by positivity, by dsimp [Ἱ, Ἰ]; linarith, by norm_num, ?_⟩
  have ἵ : Tendsto (λ x : ℕ ↦ Real.log (x : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ἱ : Tendsto (λ x : ℕ ↦ √(Real.log (x : ℝ))) atTop atTop := Real.tendsto_sqrt_atTop.comp ἵ
  set Ἲ : ℝ := 1 / 12 * ἰ; set ὒ : ℝ := max 4 (8 * ï * ἰ ^ 2)
  have ὄ : ∀ᶠ x : ℕ in atTop, ὒ * (√(Real.log (x : ℝ))) ^ 2 ≤ rexp (Ἲ * √(Real.log (x : ℝ))) := by
    have ὓ : Tendsto (λ u : ℝ ↦ (ὒ / Ἲ ^ 2) * ((Ἲ * u) ^ 2 * rexp (-(Ἲ * u)))) atTop (nhds 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop (by positivity : 0 < Ἲ))).const_mul (ὒ / Ἲ ^ 2)
    filter_upwards [ἱ.eventually (ὓ.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)))] with x έ
    rwa [show (ὒ / Ἲ ^ 2) * ((Ἲ * √(Real.log (x : ℝ))) ^ 2 * rexp (-(Ἲ * √(Real.log (x : ℝ))))) =
        ὒ * (√(Real.log (x : ℝ))) ^ 2 / rexp (Ἲ * √(Real.log (x : ℝ))) by rw [mul_pow, Ś]; field_simp [(by positivity : Ἲ ≠ 0), (Ř _).ne']; ring,
      div_le_one (Ř _)] at έ
  filter_upwards [Ī 100, ἵ.eventually (Ī (4 : ℝ)),
    ἱ.eventually (Ī (max (4 * Ä / ἰ + 1) (max (4 / ἰ) (max (4 * Ἰ) (ἰ / 3))))),
    (Real.tendsto_exp_atTop.comp (ἱ.const_mul_atTop (show 0 < Ἱ by positivity))).eventually (Ī (4 : ℝ)),
    (Real.tendsto_exp_atTop.comp (ἱ.const_mul_atTop ἴ)).eventually (Ī (4 : ℝ)),
    ὄ] with x ὐ ἷ ἳ ὁ ὂ ὑ
  simp only [Function.comp_apply] at ὁ ὂ
  set X : ℝ := (x : ℝ); set u : ℝ := √(Real.log X)
  have Ἴ : 0 < X := Ļ (by omega); have Ὁ : 1 ≤ X := by dsimp [X]; exact_mod_cast (show 1 ≤ x by omega)
  have ὅ : 0 < u := Ĵ (by linarith); have Ἶ : u ^ 2 = Real.log X := Real.sq_sqrt (by linarith)
  set Q : ℕ := ⌊rexp (Ἱ * u)⌋₊; set T : ℝ := rexp (ἰ * u); set L : ℝ := Real.log ((Q : ℝ) * (T + 4))
  have Ἷ : (Q : ℝ) ≤ rexp (Ἱ * u) := ş (Ř _).le
  have Ἳ : 2 ≤ Q := by
    have : (2 : ℝ) ≤ Q := by linarith [Nat.lt_floor_add_one (rexp (Ἱ * u))]
    exact_mod_cast this
  have ἲ : 2 ≤ T := by dsimp [T]; linarith
  have Ὂ : ἰ * u ≤ L := by
    have ὰ : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
    have ὓ := ŀ (Ř _) (show T ≤ (Q : ℝ) * (T + 4) by nlinarith); rwa [Ŗ] at ὓ
  have ἶ : 0 < L := lt_of_lt_of_le (by positivity) Ὂ
  have ὀ : L ≤ 2 * ἰ * u := by
    have Ἵ := ē ((Ŧ _ _).trans ((Š _ _).trans ἳ)) ἴ.le; rw [mul_div_cancel₀ _ ἴ.ne'] at Ἵ
    have Ὃ : (Q : ℝ) * (T + 4) ≤ rexp (2 * ἰ * u) :=
      (Ū Ἷ (show T + 4 ≤ 2 * T by dsimp [T]; linarith) (by linarith) (Ř _).le).trans
        ((show rexp (Ἱ * u) * (2 * T) = 2 * rexp ((Ἱ + ἰ) * u) by dsimp [T]; rw [add_mul, ř]; ring).le.trans
          ((đ ((by linarith : (2 : ℝ) ≤ (7 / 8 : ℝ) * ἰ * u + 1).trans (Real.add_one_le_exp _)) (Ř _).le).trans_eq (by rw [← ř]; congr 1; dsimp [Ἱ]; ring)))
    have ὔ := ŀ (mul_pos (by exact_mod_cast (by omega : 0 < Q)) (by linarith)) Ὃ; rwa [Ŗ] at ὔ
  obtain ⟨B, Ὡ, Ὢ, Ὣ⟩ := Ϫ Ἳ ἲ
  refine ⟨B, Ὡ, (Nat.cast_le.mpr Ὢ).trans Ἷ, λ d Ὤ ὇ ὜ χ ὴ Ὗ y Ὕ ↦ ?_⟩
  let _ : ἅ d := ⟨by omega⟩; have ὕ : d ≤ Q := Nat.le_floor ὇
  set ὃ : ℝ := X * rexp (-Ἰ * u); have ὖ : 0 ≤ ὃ := by positivity
  have Ὀ : u ^ 2 ≤ rexp (Ἲ * u) := (show u ^ 2 ≤ ὒ * u ^ 2 by nlinarith only [Ŧ (4 : ℝ) (8 * ï * ἰ ^ 2), Ų u]).trans ὑ
  by_cases Ὄ : (y : ℝ) ≤ √X
  · have Ὅ : ‖∑ n ∈ ŧ 1 y, (Ĉ n : ℂ) * χ (n : ZMod d)‖ ≤ √X * Real.log X :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := λ _ ↦ Real.log X) λ n Ὧ ↦ by
        rw [ŷ, Ů, ħ ă]
        have ά := (ń.mp Ὧ).1
        exact (Ę ă (χ.norm_le_one _)).trans
          (Ą.trans (ŀ (Ļ (by omega)) (by dsimp [X]; exact_mod_cast (ń.mp Ὧ).2.trans Ὕ)))).trans
        (by simpa using đ Ὄ (Ŀ Ὁ)))
    have ὠ : √X = X * rexp (-(1 / 2 : ℝ) * u ^ 2) := by
      rw [Real.sqrt_eq_rpow, ġ Ἴ]; conv_rhs => rw [← Real.exp_log Ἴ]
      rw [← ř, Ἶ]; congr 1; ring
    have ὗ : 4 * Ἰ ≤ u := (Ŧ _ _).trans ((Š _ _).trans ((Š _ _).trans ἳ))
    have ὘ : rexp (-(1 / 2 : ℝ) * u ^ 2) * Real.log X ≤ rexp (-Ἰ * u) := by
      have ὡ : rexp (-(1 / 2 : ℝ) * u ^ 2) ≤ rexp (-(2 * Ἰ * u)) := Ĩ (by nlinarith only [ὗ, ὅ])
      have ὢ : Real.log X ≤ rexp (Ἰ * u) := by rw [← Ἶ]; exact Ὀ.trans (Ĩ (by dsimp [Ἲ, Ἰ]; nlinarith only [ἴ, ὅ]))
      exact (Ū ὡ ὢ (by linarith only [ἷ]) (Ř _).le).trans_eq (by rw [← ř]; congr 1; ring)
    have Ἵ := Ὅ.trans ((show √X * Real.log X = X * (rexp (-(1 / 2 : ℝ) * u ^ 2) * Real.log X) by rw [ὠ]; ring).le.trans (ē ὘ Ἴ.le))
    linarith only [Ἵ, ὖ, show 500 * X * rexp (-Ἰ * u) = 500 * ὃ by dsimp [ὃ]; ring]
  · push Not at Ὄ
    have Ὑ : 1 ≤ y := by
      have : (10 : ℝ) ≤ √X := (show (10 : ℝ) = √100 by norm_num).le.trans (Real.sqrt_le_sqrt (by dsimp [X]; exact_mod_cast ὐ))
      exact_mod_cast (show (1 : ℝ) ≤ (y : ℝ) by linarith)
    have ὣ : (y : ℝ) ≤ X := by dsimp [X]; exact_mod_cast Ὕ
    set h : ℝ := X * rexp (-(ἰ / 3) * u); have ὆ : 0 < h := by positivity
    have Ὥ : 1 / 2 ≤ 1 - Ä / L := by
      have Ἵ := ē (show 4 * Ä / ἰ ≤ u by linarith [(Ŧ _ _).trans ἳ]) ἴ.le
      rw [mul_div_cancel₀ _ ἴ.ne'] at Ἵ
      linarith [show Ä / L ≤ 1 / 2 from (Ł ἶ (by norm_num)).mpr (by linarith)]
    have ὎ : h ≤ X := Ę Ἴ.le (Real.exp_le_one_iff.mpr (by nlinarith only [ἴ, ὅ]))
    have ὤ : 1 ≤ h := by
      have ὥ : ἰ / 3 ≤ u := (Š _ _).trans ((Š _ _).trans ((Š _ _).trans ἳ))
      have ὲ : rexp (ἰ / 3 * u) ≤ X := by rw [← Real.exp_log Ἴ, ← Ἶ]; exact Ĩ (by nlinarith only [ὥ, ὅ])
      dsimp [h]; rw [show -(ἰ / 3) * u = -(ἰ / 3 * u) by ring, Ś]
      have := đ ὲ (inv_nonneg.mpr (Ř (ἰ / 3 * u)).le); rwa [mul_inv_cancel₀ (Ř _).ne'] at this
    have ὦ : X ^ 2 * rexp (-(7 / 12 * ἰ) * u) = h * ὃ := by
      dsimp [h, ὃ, Ἰ]; rw [show X * rexp (-(ἰ / 3) * u) * (X * rexp (-(ἰ / 4) * u)) = X ^ 2 * (rexp (-(ἰ / 3) * u) * rexp (-(ἰ / 4) * u)) by ring, ← ř]; congr 2; ring
    have Ὦ : ∀ s : ℂ, 1 - Ä / L ≤ s.re → s.re ≤ 1 + 1 / Real.log X → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ï * L ^ 2 :=
      λ s Ἵ _ ὞ ↦ Ϟ Ἳ ὕ χ Ὗ ἲ (Ὣ d Ὤ ὕ ὜ χ ὴ Ὗ) Ἵ ὞
    have ὓ := Ϭ χ Ὗ Ὁ ἷ ἶ ὀ Ὥ ἲ ὑ (show √X ≤ (y : ℝ) + h by linarith) (show (y : ℝ) + h ≤ 2 * X by linarith) Ὦ
    have ὞ := Ϭ χ Ὗ Ὁ ἷ ἶ ὀ Ὥ ἲ ὑ Ὄ.le (show (y : ℝ) ≤ 2 * X by linarith) Ὦ
    rw [ὦ] at ὓ ὞
    have ὏ : Real.log ((y : ℝ) + h) ≤ 2 * u ^ 2 := by
      have Ἵ := ŀ (by positivity) (show (y : ℝ) + h ≤ 2 * X by linarith only [ὣ, ὎])
      rw [ŕ (by norm_num) Ἴ.ne', ← Ἶ] at Ἵ
      linarith only [Ἵ, ἷ, Ἶ, Đ (by norm_num : (0 : ℝ) < 2)]
    have ὧ : (h + 1) * Real.log ((y : ℝ) + h) ≤ 4 * ὃ := by
      have ὚ : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast Ὑ
      have Ἵ := Ū (show h + 1 ≤ 2 * h by linarith only [ὤ]) ὏ (Ŀ (by linarith only [὚, ὆])) (by positivity)
      have Ὠ : u ^ 2 * rexp (-(ἰ / 3) * u) ≤ rexp (-Ἰ * u) :=
        (đ Ὀ (Ř _).le).trans_eq (by rw [← ř]; congr 1; dsimp [Ἲ, Ἰ]; ring)
      exact Ἵ.trans ((show (2 * h) * (2 * u ^ 2) = 4 * X * (u ^ 2 * rexp (-(ἰ / 3) * u)) by dsimp [h]; ring).le.trans ((ē Ὠ (by positivity)).trans_eq (by dsimp [ὃ]; ring)))
    have Ὓ := le_of_mul_le_mul_left (show h * ‖∑ n ∈ ŧ 1 y, (Ĉ n : ℂ) * χ (n : ZMod d)‖ ≤ h * (420 * ὃ) by linarith only [Ϻ χ Ὑ ὆, ὓ, ὞, ē ὧ ὆.le]) ὆
    linarith only [Ὓ, ὖ, show 500 * X * rexp (-Ἰ * u) = 500 * ὃ by dsimp [ὃ]; ring]
end M
end
theorem OMA_FGKMT_H1.sol :
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) → Nat.Coprime d B →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
          ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
            C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x)) :=
  M.ἢ

theorem erdos687LandauPageProof : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA_FGKMT_H1.sol

end FgkmtInput1211
