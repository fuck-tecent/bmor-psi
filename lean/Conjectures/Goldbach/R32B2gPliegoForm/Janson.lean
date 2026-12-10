import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Cond

/-!
Janson's inequality for the lower tail of subset counts in a finite product space (P3).
-/

namespace PliegoProb

open Finset Real

variable {p : ℕ → ℝ}

/-- Number of members of `F` contained in `S`. -/
noncomputable def cnt (F : Finset (Finset ℕ)) (S : Finset ℕ) : ℝ := by
  classical exact ∑ T ∈ F, if T ⊆ S then (1 : ℝ) else 0

/-- `T'` is related to `T` if it equals `T` or meets it. -/
def rel (T T' : Finset ℕ) : Prop := T' = T ∨ ¬ Disjoint T T'

/-- The expected count. -/
noncomputable def mu (p : ℕ → ℝ) (F : Finset (Finset ℕ)) : ℝ := ∑ T ∈ F, ∏ x ∈ T, p x

/-- Janson's `Δ̄` (ordered pairs of related members, including the diagonal). -/
noncomputable def dbar (p : ℕ → ℝ) (F : Finset (Finset ℕ)) : ℝ := by
  classical exact ∑ T ∈ F, ∑ T' ∈ F.filter (rel T), ∏ x ∈ T ∪ T', p x

lemma cnt_mono (F : Finset (Finset ℕ)) {S S' : Finset ℕ} (h : S ⊆ S') : cnt F S ≤ cnt F S' := by
  classical
  unfold cnt
  apply Finset.sum_le_sum
  intro T _
  by_cases hT : T ⊆ S
  · rw [if_pos hT, if_pos (hT.trans h)]
  · rw [if_neg hT]; split_ifs <;> norm_num

lemma cnt_nonneg (F : Finset (Finset ℕ)) (S : Finset ℕ) : 0 ≤ cnt F S := by
  classical
  unfold cnt
  exact Finset.sum_nonneg (fun T _ => by split_ifs <;> norm_num)

lemma expect_nonneg (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (U : Finset ℕ) {f : Finset ℕ → ℝ}
    (hf : ∀ S, 0 ≤ f S) : 0 ≤ expect U p f := by
  unfold expect
  exact Finset.sum_nonneg (fun S _ => mul_nonneg (wt_nonneg hp S) (hf S))

/-- The key differential inequality: `E[X e^{-sX}] ≥ (μ - s Δ̄) E[e^{-sX}]` for `s ≥ 0`. -/
theorem key_ineq (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (U : Finset ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ T ∈ F, T ⊆ U) (s : ℝ) (hs : 0 ≤ s) :
    (mu p F - s * dbar p F) * expect U p (fun S => exp (-s * cnt F S)) ≤
      expect U p (fun S => cnt F S * exp (-s * cnt F S)) := by
  classical
  set Ψ := expect U p (fun S => exp (-s * cnt F S)) with hΨ
  have hΨ0 : 0 ≤ Ψ := expect_nonneg hp U (fun S => (exp_pos _).le)
  -- decompose the left side by members of F
  have hsplit : expect U p (fun S => cnt F S * exp (-s * cnt F S)) =
      ∑ T ∈ F, expect U p (fun S => (if T ⊆ S then (1 : ℝ) else 0) * exp (-s * cnt F S)) := by
    rw [← expect_sum]
    apply expect_congr
    intro S _
    unfold cnt
    rw [Finset.sum_mul]
  rw [hsplit]
  unfold mu dbar
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro T hTF
  have hTU := hF T hTF
  -- abbreviations
  let Y : Finset ℕ → ℝ := fun S => ∑ T' ∈ F.filter (rel T), if T' ⊆ S then (1 : ℝ) else 0
  let Z : Finset ℕ → ℝ := fun S => ∑ T' ∈ F.filter (fun T' => ¬ rel T T'), if T' ⊆ S then (1 : ℝ) else 0
  have hXYZ : ∀ S, cnt F S = Y S + Z S := by
    intro S
    unfold cnt
    exact (Finset.sum_filter_add_sum_filter_not F (rel T) _).symm
  have hZ : ∀ B, B ⊆ U \ T → Z (T ∪ B) = Z B := by
    intro B _
    apply Finset.sum_congr rfl
    intro T' hT'
    rw [Finset.mem_filter] at hT'
    have hdis : Disjoint T T' := by
      by_contra h; exact hT'.2 (Or.inr h)
    congr 1
    apply propext
    constructor
    · intro h x hx
      rcases Finset.mem_union.mp (h hx) with h' | h'
      · exact absurd hx (Finset.disjoint_left.mp hdis h')
      · exact h'
    · intro h; exact h.trans Finset.subset_union_right
  have hYmono : ∀ S S', S ⊆ S' → Y S ≤ Y S' := by
    intro S S' h
    apply Finset.sum_le_sum
    intro T' _
    by_cases hT : T' ⊆ S
    · rw [if_pos hT, if_pos (hT.trans h)]
    · rw [if_neg hT]; split_ifs <;> norm_num
  have hZmono : ∀ S S', S ⊆ S' → Z S ≤ Z S' := by
    intro S S' h
    apply Finset.sum_le_sum
    intro T' _
    by_cases hT : T' ⊆ S
    · rw [if_pos hT, if_pos (hT.trans h)]
    · rw [if_neg hT]; split_ifs <;> norm_num
  have hY0 : ∀ S, 0 ≤ Y S := fun S => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hZ0 : ∀ S, 0 ≤ Z S := fun S => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  -- conditional expectation
  rw [expect_indicator U T hTU]
  set a := ∏ x ∈ T, p x with ha
  have ha0 : 0 ≤ a := Finset.prod_nonneg (fun x _ => (hp x).1)
  set V := U \ T
  have hfac : expect V p (fun B => exp (-s * cnt F (T ∪ B))) =
      expect V p (fun B => exp (-s * Y (T ∪ B)) * exp (-s * Z B)) := by
    apply expect_congr
    intro B hB
    rw [hXYZ, hZ B hB, ← Real.exp_add]; ring_nf
  rw [hfac]
  -- Harris for the two decreasing factors
  have hH := harris hp V (fun B => -exp (-s * Y (T ∪ B))) (fun B => -exp (-s * Z B))
    (by
      intro S S' h
      have := hYmono (T ∪ S) (T ∪ S') (Finset.union_subset_union (Finset.Subset.refl T) h)
      have : exp (-s * Y (T ∪ S')) ≤ exp (-s * Y (T ∪ S)) := exp_le_exp.mpr (by nlinarith)
      linarith)
    (by
      intro S S' h
      have := hZmono S S' h
      have : exp (-s * Z S') ≤ exp (-s * Z S) := exp_le_exp.mpr (by nlinarith)
      linarith)
  have hneg : ∀ (f : Finset ℕ → ℝ), expect V p (fun B => -f B) = -expect V p f := by
    intro f
    have := expect_smul (p := p) V (-1) f
    simp only [neg_one_mul] at this
    exact this
  rw [hneg, hneg] at hH
  have hprod : expect V p (fun B => -exp (-s * Y (T ∪ B)) * -exp (-s * Z B)) =
      expect V p (fun B => exp (-s * Y (T ∪ B)) * exp (-s * Z B)) := by
    apply expect_congr; intro B _; ring
  rw [hprod] at hH
  set e1 := expect V p (fun B => exp (-s * Y (T ∪ B)))
  set ez := expect V p (fun B => exp (-s * Z B))
  have hH' : e1 * ez ≤ expect V p (fun B => exp (-s * Y (T ∪ B)) * exp (-s * Z B)) := by
    linarith
  -- lower bound for e1 via exp(-x) ≥ 1 - x
  have he1 : 1 - s * expect V p (fun B => Y (T ∪ B)) ≤ e1 := by
    have : expect V p (fun B => 1 - s * Y (T ∪ B)) ≤ e1 :=
      expect_mono hp (fun B _ => by linarith [Real.add_one_le_exp (-s * Y (T ∪ B))])
    have e : expect V p (fun B => 1 - s * Y (T ∪ B)) = 1 - s * expect V p (fun B => Y (T ∪ B)) := by
      have h1 := expect_add (p := p) V (fun _ => (1 : ℝ)) (fun B => -s * Y (T ∪ B))
      rw [expect_const, expect_smul (p := p) V (-s) (fun B => Y (T ∪ B))] at h1
      rw [show (fun B => 1 - s * Y (T ∪ B)) = (fun B => 1 + -s * Y (T ∪ B)) by funext B; ring, h1]
      ring
    linarith
  have he1nn : 0 ≤ e1 := expect_nonneg hp V (fun B => (exp_pos _).le)
  -- lower bound for ez by Ψ
  have hez : Ψ ≤ ez := by
    have hU : U = T ∪ V := (Finset.union_sdiff_of_subset hTU).symm
    rw [hΨ, hU, expect_union T V Finset.disjoint_sdiff]
    calc expect T p (fun A => expect V p (fun B => exp (-s * cnt F (A ∪ B))))
        ≤ expect T p (fun A => ez) := by
          apply expect_mono hp
          intro A _
          apply expect_mono hp
          intro B _
          apply exp_le_exp.mpr
          have h1 : Z B ≤ cnt F (A ∪ B) := by
            rw [hXYZ]
            have := hZmono B (A ∪ B) Finset.subset_union_right
            linarith [hY0 (A ∪ B)]
          nlinarith
      _ = ez := expect_const T ez
  -- the correction term
  have hcorr : a * expect V p (fun B => Y (T ∪ B)) =
      ∑ T' ∈ F.filter (rel T), ∏ x ∈ T ∪ T', p x := by
    have h1 := expect_indicator (p := p) U T hTU Y
    rw [← h1]
    rw [show (fun S => (if T ⊆ S then (1 : ℝ) else 0) * Y S) =
        (fun S => ∑ T' ∈ F.filter (rel T), if T ∪ T' ⊆ S then (1 : ℝ) else 0) by
      funext S
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T' _
      by_cases h1 : T ⊆ S <;> by_cases h2 : T' ⊆ S <;> simp [h1, h2, Finset.union_subset_iff]]
    rw [expect_sum]
    apply Finset.sum_congr rfl
    intro T' hT'
    have hT'U : T' ⊆ U := hF T' (Finset.mem_filter.mp hT').1
    exact expect_indicator_one U (T ∪ T') (Finset.union_subset hTU hT'U)
  rw [← hcorr]
  -- combine
  have hy0 : 0 ≤ expect V p (fun B => Y (T ∪ B)) := expect_nonneg hp V (fun B => hY0 _)
  have hgoal : (1 - s * expect V p (fun B => Y (T ∪ B))) * Ψ ≤ e1 * ez := by
    by_cases hc : 0 ≤ 1 - s * expect V p (fun B => Y (T ∪ B))
    · exact mul_le_mul he1 hez hΨ0 he1nn
    · push_neg at hc
      have : (1 - s * expect V p (fun B => Y (T ∪ B))) * Ψ ≤ 0 := by nlinarith
      have : 0 ≤ e1 * ez := mul_nonneg he1nn (hΨ0.trans hez)
      linarith
  have := mul_le_mul_of_nonneg_left (hgoal.trans hH') ha0
  nlinarith

lemma hasDerivAt_psi (U : Finset ℕ) (F : Finset (Finset ℕ)) (s : ℝ) :
    HasDerivAt (fun s => expect U p (fun S => exp (-s * cnt F S)))
      (-(expect U p (fun S => cnt F S * exp (-s * cnt F S)))) s := by
  unfold expect
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro S _
  have h1 : HasDerivAt (fun s : ℝ => -s * cnt F S) (-1 * cnt F S) s :=
    ((hasDerivAt_id s).neg).mul_const (cnt F S)
  have h2 := (h1.exp).const_mul (wt U p S)
  convert h2 using 1
  ring

/-- Exponential moment bound behind Janson's inequality. -/
theorem psi_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (U : Finset ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ T ∈ F, T ⊆ U) (s : ℝ) (hs : 0 ≤ s) :
    expect U p (fun S => exp (-s * cnt F S)) ≤
      exp (-(s * mu p F) + s ^ 2 * dbar p F / 2) := by
  set D := dbar p F
  set m := mu p F
  let Ψ : ℝ → ℝ := fun s => expect U p (fun S => exp (-s * cnt F S))
  let g : ℝ → ℝ := fun s => Ψ s * exp (s * m - s ^ 2 * D / 2)
  have hg : ∀ s, HasDerivAt g
      ((-(expect U p (fun S => cnt F S * exp (-s * cnt F S)))) * exp (s * m - s ^ 2 * D / 2) +
        Ψ s * (exp (s * m - s ^ 2 * D / 2) * (m - s * D))) s := by
    intro s
    have h1 := hasDerivAt_psi (p := p) U F s
    have h2 : HasDerivAt (fun s : ℝ => s * m - s ^ 2 * D / 2) (m - s * D) s := by
      have := ((hasDerivAt_id s).mul_const m).sub (((hasDerivAt_pow 2 s).mul_const D).div_const 2)
      convert this using 1
      · funext y; simp only [Pi.sub_apply, id]
      · norm_num; ring
    exact h1.mul h2.exp
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (fun s => (hg s).differentiableAt.continuousAt) |> fun h =>
        continuousOn_of_forall_continuousAt (fun s _ => h s)
    · exact fun s _ => (hg s).differentiableAt.differentiableWithinAt
    · intro s hs'
      rw [interior_Ici] at hs'
      rw [(hg s).deriv]
      have hk := key_ineq hp U F hF s (le_of_lt hs')
      have he : 0 < exp (s * m - s ^ 2 * D / 2) := exp_pos _
      have : -(expect U p (fun S => cnt F S * exp (-s * cnt F S))) + Ψ s * (m - s * D) ≤ 0 := by
        have : (m - s * D) * Ψ s ≤ expect U p (fun S => cnt F S * exp (-s * cnt F S)) := hk
        linarith
      nlinarith
  have h0 : g 0 = 1 := by
    simp only [g, Ψ, neg_zero, zero_mul, Real.exp_zero]
    rw [expect_const]; simp
  have hgs : g s ≤ 1 := by
    rw [← h0]; exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  have he : 0 < exp (s * m - s ^ 2 * D / 2) := exp_pos _
  have : Ψ s ≤ 1 / exp (s * m - s ^ 2 * D / 2) := by
    rw [le_div_iff₀ he]; exact hgs
  calc Ψ s ≤ 1 / exp (s * m - s ^ 2 * D / 2) := this
    _ = exp (-(s * m) + s ^ 2 * D / 2) := by
      rw [one_div, ← Real.exp_neg]; ring_nf

/-- Janson's inequality (lower tail). -/
theorem janson (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (U : Finset ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ T ∈ F, T ⊆ U) (hD : 0 < dbar p F) (t : ℝ) (ht : 0 ≤ t) :
    prob U p (fun S => cnt F S ≤ mu p F - t) ≤ exp (-(t ^ 2 / (2 * dbar p F))) := by
  classical
  set D := dbar p F
  set m := mu p F
  set s := t / D
  have hs : 0 ≤ s := div_nonneg ht hD.le
  have hmark : prob U p (fun S => cnt F S ≤ m - t) ≤
      exp (s * (m - t)) * expect U p (fun S => exp (-s * cnt F S)) := by
    unfold prob expect
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro S _
    split_ifs with h
    · have : 1 ≤ exp (s * (m - t)) * exp (-s * cnt F S) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        nlinarith
      have hw := wt_nonneg hp (U := U) S
      nlinarith
    · have hw := wt_nonneg hp (U := U) S
      have := exp_pos (s * (m - t))
      have := exp_pos (-s * cnt F S)
      positivity
  have hpsi := psi_le hp U F hF s hs
  calc prob U p (fun S => cnt F S ≤ m - t)
      ≤ exp (s * (m - t)) * expect U p (fun S => exp (-s * cnt F S)) := hmark
    _ ≤ exp (s * (m - t)) * exp (-(s * m) + s ^ 2 * D / 2) :=
        mul_le_mul_of_nonneg_left hpsi (exp_pos _).le
    _ = exp (-(t ^ 2 / (2 * D))) := by
        rw [← Real.exp_add]
        congr 1
        simp only [s]
        field_simp
        ring

end PliegoProb
