import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.TestRates

/- Normalize the second sieve by its value on primes.
   The underlying finite Fourier analysis follows @zhengjieji,
   conductor seven (108bb05fa), Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0 -/

open Finset Filter CMGold Seven
open scoped Classical BigOperators
namespace Twenty.WedgeGrid
noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
    {m k N D : ℕ} [NeZero k] [NeZero D] {γ C : ℝ} (G : WedgeGrid m k N γ C)
    {π : O →+ H} {z : O} {g : ℤ × ℤ} {f : Fin D → H → ℂ}
    {P w U : H → ℝ} {u : H → G.V → Fin D → ℝ} {S : Finset H}
    {M p V L ρ t : ℝ}

lemma normalized_square (U : H → ℝ) (f : H → ℂ) (hL : 1 ≤ L) :
    (∑ x, U x / L * (f x).re)^2 ≤ (∑ x, U x * (f x).re)^2 := by
  simp only [div_mul_eq_mul_div,← sum_div,div_pow]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ hL)

lemma normalized_fourth (U : H → ℝ) (hL : 1 ≤ L) :
    (∑ x, (U x / L)^4) ≤ ∑ x, U x ^ 4 := by
  simp only [div_pow,← sum_div]
  exact div_le_self (sum_nonneg fun _ _ => by positivity) (one_le_pow₀ hL)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem escape_increment (r : Margin) (cut : Cut) (hr : r.u = cut.d/10^12)
    (ht : 2 ≤ t) (hd₁ : 100*(D:ℝ)^2 ≤ t) (hd₂ : (100*(D:ℝ))^2 ≤ t)
    (hd₃ : (D:ℝ)^2*(100*D)^4 ≤ t)
    (hp : 0 < p) (hM : 0 ≤ M) (hv : 0 ≤ V)
    (hpv : p*V ≤ M) (hp' : 1 ≤ p*t^101) (hV : V ≤ M*t^101)
    (hsize : t^102 ≤ ((G.V.card:ℝ)^γ)^2 ∧ t^(2^90:ℕ)*t^607 ≤ ((G.V.card:ℝ)^γ)^2)
    (hw : ∀ x, 0 ≤ w x) (hP : ∀ x, P x = 0 ∨ P x = 1)
    (hf : ∀ i, ∑ x, ‖f i x‖^2 ≤ M)
    (hL : 1 ≤ L) (hg : cut.d/100000 * ρ ≤ p*L)
    (h₁ : ∀ y, P y ≠ 0 → U y = L)
    (h₂ : ∀ y, U y ≠ 0 → w y = 1)
    (h₃ : ∀ x ∉ S, ∀ v : G.V, U (x+G.axis π z g v) = 0)
    (h₄ : (∑ x, U x^2) ≤ 2*V*ρ*L)
    (h₅ : ∀ i, ∃ (W : H → ℝ) (θ : ℝ),
      (∀ x v, W (x + G.axis π z g v) = U (x + G.axis π z g v) * u x v i) ∧
      (∀ ξ, fiberFourier (f i) ξ ≠ 0 →
        θ < cost6 (edgeSymbol π z (positions realPeriod) (unitPool m (scaleT t)) ξ)) ∧
      (𝔼 ξ, globalProjection π z m (scaleT t) W θ ξ)*t^102 ≤ p*M ∧
      (∑ x, W x ^ 4) ≤ V*t^(2^90:ℕ)) :
    G.Escape π z g f P w u S ((4+66*r.u)*p) (V*(G.V.card:ℝ)^(-2*γ))
      (((4+66*r.u)*p) * (200*r.u*p*((∑ x, P x^2)-M/8))) := by
  have ht₀ : 0 < t := by linarith
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hn : 0 < (G.V.card:ℝ) := Nat.cast_pos.mpr G.rows_pos
  have hL' := zero_lt_one.trans_le hL
  have hh := cut.drop
  refine G.escape_of_witness r (U := fun x => U x/L) (K:=1000000/cut.d)
    (ν:=p*M/(100*D)) ?_ hw hP hM (by positivity) hf hp
    (test_card hM hV ht₀ hd₁ hn hsize.1) ?_ ?_
  · refine ⟨fun y hy => by dsimp only; rw [h₁ y hy,div_self hL'.ne'],
      fun y hy => h₂ y (fun he => hy (by dsimp only; rw [he,zero_div])),
      fun x hx v => by dsimp only; rw [h₃ x hx v,zero_div],?_,?_⟩
    · simp only [div_pow,← sum_div]
      exact test_norm cut.drop hp hL hv hpv hg h₄
    intro i
    obtain ⟨W,θ,he,hθ,hc,hW⟩ := h₅ i
    refine ⟨fun x => W x/L,fun x v => ?_,?_,?_⟩
    · dsimp only; rw [he,div_mul_eq_mul_div]
    · refine (normalized_square _ _ hL).trans (test_corr hp hM hd ht₀ hd₂ hp' hc ?_)
      refine (projected_inner π z _ _ W θ _ hθ).trans (mul_le_mul_of_nonneg_left (hf i) ?_)
      apply expect_nonneg
      intro ξ _
      unfold globalProjection
      split <;> positivity
    exact test_remove hp hM hd ht₀ hv hV (sum_nonneg fun _ _ => by positivity)
      ((normalized_fourth W hL).trans hW) hd₃ hp' hn hsize.2
  · apply le_of_eq
    field_simp
    <;> ring
  · rw [hr]
    field_simp
    <;> linarith

end
end Twenty.WedgeGrid
