import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Square

/-! Block H-A: the assembly of Theorem 2.3 with weights from the square and the two
propositions on the arcs (owner KSA). Lemmas 3.2, 3.5, 3.6 enter through Prop34h. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

/-- The cutoff `ψ₁(u) = smoothTransition ((25 - u²)/9)`. -/
noncomputable def cutoff0 (u : ℝ) : ℝ := Real.smoothTransition ((25 - u ^ 2) / 9)

theorem isCutoff_cutoff0 : IsCutoff cutoff0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub (contDiff_id.pow 2))).div_const 9)
  · intro u hu
    have h2 : u ^ 2 ≤ 16 := by
      have := sq_abs u
      nlinarith [abs_nonneg u]
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  · intro u hu
    have h2 : 25 ≤ u ^ 2 := by
      have := sq_abs u
      nlinarith [abs_nonneg u]
    exact Real.smoothTransition.zero_of_nonpos (by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
  · intro u
    simp only [cutoff0, neg_sq]
  · intro u
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma B0par_ge_two {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ} (hP : ParamHyp θ₂ ζ ι ϱ δ C E ζβ k) :
    2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
  obtain ⟨_, _, _, _, _, hι, _, _, _, _, hC, hE, _, hF, hk, hιk⟩ := hP
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by linarith)
  have hA0 : 0 < A0par C E ζ ζβ ι ϱ k := by
    unfold A0par tpar; linarith
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have h1 : 2 ≤ 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) := by
    nlinarith
  unfold B0par
  exact le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))

theorem thm23h_assemble (hsq : SquareStmt) (hmaj : Prop33hStmt) (hmin : Prop34hStmt) :
    Thm23hStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, _, hδ, hδ2, hC, hE, _, _, hk, _⟩ := hP'
  have hB₀ := B0par_ge_two hP
  obtain ⟨x₁, hx₁, hS⟩ := hsq θ₂ ζ δ C ζβ (B0par δ C E ζ ζβ ι ϱ k) k hθ hθ2 hθζ hζ1 hδ hδ2 hC
    hB₀ hk N hN
  obtain ⟨C3, hC3, x₃, _, h3⟩ := hmaj θ₂ ζ ι ϱ δ C E ζβ k hP bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0 N hN
  obtain ⟨C4, hC4, x₄, _, h4⟩ := hmin θ₂ ζ ι ϱ δ C E ζβ k hP bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0 N hN
  refine ⟨Real.sqrt 5 * Real.sqrt (C3 + C4), by positivity, max x₁ (max x₃ x₄),
    le_trans hx₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  intro lam M₁ M₂ a b c₂ d₂ α β hD hM h hh c hc
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  set L := Real.log x with hLdef
  set K : ℝ := (C3 + C4) * L ^ (-E) with hK
  have hK0 : 0 ≤ K := by positivity
  have hQ : ∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j := by
    intro j hne
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e3 := h3 x hx3 lam M₁ M₂ a b c₂ d₂ α β hD hM h hh (2 ^ j) hY1 hne
    have e4 := h4 x hx4 lam M₁ M₂ a b c₂ d₂ α β hD h hh (2 ^ j) hY1 hne
    set Q := QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    set Qm := QmajY x N k lam bump0 cutoff0 (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b)
      (Finset.Ioc c₂ d₂) α β (2 ^ j)
    have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
    have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
      have := norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
      simpa using this
    push_cast at e3 e4
    have : K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j =
        C4 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) +
        C3 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) := by
      rw [hK]; ring
    rw [this]; linarith
  have hmain := hS x hx1 lam M₁ M₂ a b c₂ d₂ α β hD h hh c hc K hK0 hQ
  refine le_trans hmain (le_of_eq ?_)
  have hsK : Real.sqrt K = Real.sqrt (C3 + C4) * L ^ (-(E / 2)) := by
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L ^ (-E)),
      ← Real.rpow_mul hLpos.le]
    congr 2; ring
  rw [hsK]; ring

end KcShiftTII.HA
