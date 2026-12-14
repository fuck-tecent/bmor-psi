import Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser.Step

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/tree/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay
Adapted for Goldbach Proofs.
-/

namespace Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser

def straddle (c : ℕ) (g₁ g₂ : ℝ) : Item := ⟨[(c, g₁), (c + 1, g₂ * (1 - g₁))]⟩

def det (c : ℕ) (g : ℝ) : Item := ⟨[(c, g)]⟩

@[simp] lemma det_g (c : ℕ) (g : ℝ) : (det c g).g = g := by simp [det, Item.g]

lemma straddle_g (c : ℕ) (g₁ g₂ : ℝ) : (straddle c g₁ g₂).g = g₁ + g₂ * (1 - g₁) := by
  simp [straddle, Item.g]

lemma det_valid {c : ℕ} {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) : (det c g).Valid :=
  ⟨by simp [det]; exact h0, by simpa using h1⟩

lemma straddle_valid {c : ℕ} {g₁ g₂ : ℝ} (h1 : 0 ≤ g₁) (h1' : g₁ < 1) (h2 : 0 ≤ g₂)
    (h2' : g₂ < 1) : (straddle c g₁ g₂).Valid := by
  refine ⟨?_, ?_⟩
  · simp only [straddle, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h1, mul_nonneg h2 (by linarith)⟩
  · rw [straddle_g]; nlinarith

theorem step_le_of_le_self {x : Item} {T : Tab} (hx : x.Valid) (hg : x.g < 1)
    (h : ∀ ε k, 0 ≤ T ε k) : TLe T (Step x T) := by
  have h1g : 0 < 1 - x.g := by linarith
  have hg0 : 0 ≤ x.g := psum_nonneg fun p hp => hx.nonneg p hp
  intro ε k
  cases ε
  · simp only [Step]
    rw [le_div_iff₀ h1g]
    have := psum_nonneg (l := x.parts) (f := fun p => p.2 * T true (k - p.1))
      fun p hp => mul_nonneg (hx.nonneg p hp) (h true _)
    nlinarith [h false k]
  · simp only [Step]
    rw [le_div_iff₀ h1g]
    have := psum_nonneg (l := x.parts)
      (f := fun p => p.2 * (if 3 * p.1 < k then T false (k - p.1) else 1))
      fun p hp => mul_nonneg (hx.nonneg p hp) (by split_ifs; exacts [h false _, zero_le_one])
    nlinarith [h true k]

lemma split_alg {X a b b' g₁ g₂ : ℝ} (hb : b ≤ b') (h2 : 0 ≤ g₂) (h1' : g₁ < 1) (h2' : g₂ < 1) :
    (X + (g₁ * a + (g₂ * (1 - g₁) * b + 0))) / (1 - (g₁ + (g₂ * (1 - g₁) + 0))) ≤
      ((X + (g₁ * a + 0)) / (1 - (g₁ + 0)) + (g₂ * b' + 0)) / (1 - (g₂ + 0)) := by
  have hA : 0 < 1 - g₁ := by linarith
  have hB : 0 < 1 - g₂ := by linarith
  simp only [add_zero]
  have e : (X + (g₁ * a + g₂ * (1 - g₁) * b)) / (1 - (g₁ + g₂ * (1 - g₁))) =
      ((X + g₁ * a) / (1 - g₁) + g₂ * b) / (1 - g₂) := by
    rw [show 1 - (g₁ + g₂ * (1 - g₁)) = (1 - g₁) * (1 - g₂) by ring]
    field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ hB.le
  nlinarith

theorem straddle_le {c : ℕ} {g₁ g₂ : ℝ} {T : Tab} (h1 : 0 ≤ g₁) (h1' : g₁ < 1) (h2 : 0 ≤ g₂)
    (h2' : g₂ < 1) (hT : ∀ ε k, 0 ≤ T ε k) :
    TLe (Step (straddle c g₁ g₂) T) (Step (det (c + 1) g₂) (Step (det c g₁) T)) := by
  have hle := step_le_of_le_self (det_valid (c := c) h1 h1'.le) (by simpa using h1') hT
  intro ε k
  cases ε
  · have hm : T true (k - (c + 1)) ≤ Step (det c g₁) T true (k - (c + 1)) := hle true _
    simp only [Step, straddle, det, Item.g, psum_cons, psum_nil]
    exact split_alg hm h2 h1' h2'
  · have hm : (if 3 * (c + 1) < k then T false (k - (c + 1)) else 1) ≤
        (if 3 * (c + 1) < k then Step (det c g₁) T false (k - (c + 1)) else 1) := by
      split_ifs
      · exact hle false _
      · exact le_rfl
    simp only [Step, straddle, det, Item.g, psum_cons, psum_nil]
    exact split_alg hm h2 h1' h2'

end Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser
