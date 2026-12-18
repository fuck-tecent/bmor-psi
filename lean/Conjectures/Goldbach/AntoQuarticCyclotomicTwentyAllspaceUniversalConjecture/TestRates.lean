import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.CutSupport

/- Numerical estimates for the auxiliary sieve. Adapted from the moment
   scheduling method of @zhengjieji, conductor seven (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

open Finset Filter Real CMGold Seven
open scoped Classical BigOperators
namespace Twenty.WedgeGrid
noncomputable section
open Twenty.ConeSelection

variable {M p d V t n γ L a b : ℝ} {D R : ℕ}

lemma test_norm (hd : 0 < d) (hp : 0 < p) (hL : 1 ≤ L)
    (hv : 0 ≤ V) (hm : p*V ≤ M) (hg : d/100000*a ≤ p*L)
    (hs : b ≤ 2*V*a*L) :
    b/L^2 ≤ (1000000/d)*M := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hM : 0 ≤ M := (mul_nonneg hp.le hv).trans hm
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right hs hd.le,
    mul_le_mul_of_nonneg_left hg (mul_nonneg hv hl.le),
    mul_le_mul_of_nonneg_right hm (sq_nonneg L),mul_nonneg hM (sq_nonneg L)]

lemma test_corr (hp : 0 < p) (hm : 0 ≤ M) (hd : 0 < d) (ht : 0 < t)
    (h₁ : (100*d)^2 ≤ t) (h₂ : 1 ≤ p*t^101)
    (h₃ : a*t^102 ≤ p*M) (h₄ : b ≤ a*M) :
    b ≤ (p*M/(100*d))^2 := by
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < t^102)
  calc
    _ ≤ a*M*(100*d)^2*t^102 := by gcongr
    _ = a*t^102*(M*(100*d)^2) := by ring
    _ ≤ p*M*(M*t) := by gcongr
    _ ≤ p*M*(M*t)*(p*t^101) := le_mul_of_one_le_right (by positivity) h₂
    _ = _ := by ring

lemma test_card (hm : 0 ≤ M) (hv : V ≤ M*t^101) (ht : 0 < t)
    (h₁ : 100*d^2 ≤ t) (hn : 0 < n) (h₂ : t^102 ≤ (n^γ)^2) :
    d^2 * (V*n^(-2*γ)) ≤ M/100 := by
  rw [neg_mul,rpow_neg hn.le,mul_comm (2:ℝ),rpow_mul hn.le,Real.rpow_two,← mul_assoc,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (100*d^2)*V := by ring
    _ ≤ (100*d^2)*(M*t^101) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ t*(M*t^101) := by gcongr
    _ = M*t^102 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hm

lemma test_remove (hp : 0 < p) (hm : 0 ≤ M) (hd : 0 < d) (ht : 0 < t)
    (hv : 0 ≤ V) (hV : V ≤ M*t^101) (ha : 0 ≤ a) (h₀ : a ≤ V*t^R)
    (h₁ : d^2*(100*d)^4 ≤ t) (h₂ : 1 ≤ p*t^101)
    (hn : 0 < n) (h₃ : t^R*t^607 ≤ (n^γ)^2) :
    d^2*(V*n^(-2*γ))*a*M^2 ≤ (p*M/(100*d))^4 := by
  have he : n^(-2*γ) = ((n^γ)^2)⁻¹ := by
    rw [neg_mul,rpow_neg hn.le,mul_comm (2:ℝ),rpow_mul hn.le]
    norm_num
  rw [he,div_pow,le_div_iff₀ (by positivity)]
  have hnp : 0 < (n^γ)^2 := by positivity
  apply le_of_mul_le_mul_right _ hnp
  calc
    _ = (d^2*(100*d)^4)*V*a*M^2 := by field_simp
    _ ≤ t*(M*t^101)*(M*t^101*t^R)*M^2 := by
        have h' := h₀.trans (mul_le_mul_of_nonneg_right hV (by positivity))
        gcongr
    _ ≤ t*(M*t^101)*(M*t^101*t^R)*M^2*(p*t^101)^4 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₂)
    _ = (p*M)^4*(t^R*t^607) := by ring
    _ ≤ _ := by gcongr

lemma test_power [NeZero D] {m : ℕ} (p : Plan m D selWalkPower)
    (ht : 2 ≤ t) (hn : t^p.A ≤ n) :
    t^102 ≤ (n^p.γ)^2 ∧ t^(2^90:ℕ)*t^607 ≤ (n^p.γ)^2 := by
  have ht' : 1 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hd : 4 ≤ 4*D := Nat.le_mul_of_pos_right _ (NeZero.pos D)
  have h := p.long.moment_le p.order.pos ht hn ht₀.le (le_self_pow₀ ht' (by decide)) hd
  have h' : t^((2^90:ℕ)+607) ≤ n^p.γ := by
    rw [← pow_succ] at h
    exact (pow_le_pow_right₀ ht' (show (2^90:ℕ)+607 ≤ selWalkPower 4 + 1 by decide)).trans h
  have h'' := (one_le_pow₀ ht').trans h'
  have hs := h'.trans (le_self_pow₀ h'' (by decide : 2 ≠ 0))
  exact ⟨(pow_le_pow_right₀ ht' (by decide : 102 ≤ (2^90:ℕ)+607)).trans hs,by rwa [← pow_add]⟩

variable {H : Type} [AddCommGroup H] [Fintype H]

lemma test_layer (F : Fin 4 → H → ℝ) (hF : ∀ j x, F j x = 0 ∨ F j x = 1)
    (j : Fin 4) {φ : AddChar H ℂ → Fin D → ℝ}
    (h₀ : ∀ ξ i, 0 ≤ φ ξ i) (h₁ : ∀ ξ, ∑ i, φ ξ i ≤ 1) (i : Fin D) :
    ∑ x, ‖layerTest (F j) (gateLevel D) φ i x‖^2 ≤ totalMass F := by
  refine (single_le_sum (f := fun l => ∑ x, ‖layerTest (F j) (gateLevel D) φ l x‖^2)
    (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ _)).trans ?_
  refine (layerTest_sq _ (fun i => (gateLevel_pos i).le) gateLevel_le h₀ h₁).trans ?_
  refine le_trans (b := 𝔼 ξ, ‖realTransform (F j) ξ‖^2) ?_ ?_
  · refine expect_le_expect fun ξ _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    exact (sum_le_sum fun l _ => mul_le_of_le_one_left (h₀ ξ l) (gateLevel_le l)).trans (h₁ ξ)
  simpa only [realTransform,fiber_fourier_parseval,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    using binary_mass F hF j

end
end Twenty.WedgeGrid
