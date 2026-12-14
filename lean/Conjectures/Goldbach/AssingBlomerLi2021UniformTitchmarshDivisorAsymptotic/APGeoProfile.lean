import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoProfileRecover
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APLeftSelf

/-! Removing the orbital profile. Each smooth test is represented in the
four coordinates of the pair of seeds, so the cost of disentangling the
test is independent of the modulus and of the number of frequencies. -/

noncomputable section
open Finset Dwork.Tau.Mean.Geom
open scoped Classical
namespace TDAP.Geo

private theorem price_le {D G T V Y J H Cs E Λ W : ℝ} (hD : 0 < D) (hG : 1 ≤ G)
    (hT : 0 < T) (hV : 0 ≤ V) (hY : 0 < Y) (hCs : 0 < Cs) (hE : 0 ≤ E)
    (hW : Real.sqrt T * Real.sqrt Y = W) :
    H^2 * Real.sqrt (D * G * T * (1 + V)) * Real.sqrt (128000 * Y * J) *
      (Cs * E * Λ^4 * 21^4) ≤
    W * Grid.width * ((Real.sqrt D * Real.sqrt 128000 * Cs * 21^4 / Grid.width) *
      G * H^2 * E * Λ^4 * Real.sqrt J * (1 + Real.sqrt V)) := by
  have hwb := Grid.width_pos
  have hg : Real.sqrt G ≤ G := Real.sqrt_le_self_iff.mpr (.inr hG)
  have hv : Real.sqrt (1+V) ≤ 1+Real.sqrt V := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hV, Real.sqrt_nonneg V]⟩
  rw [Real.sqrt_mul (show 0 ≤ D*G*T by positivity),Real.sqrt_mul (show 0 ≤ D*G by positivity),
    Real.sqrt_mul hD.le,Real.sqrt_mul (show 0 ≤ 128000 * Y by positivity),
    Real.sqrt_mul (show 0 ≤ (128000:ℝ) by norm_num)]
  calc
    _ ≤ H^2 * (Real.sqrt D * G * Real.sqrt T * (1+Real.sqrt V)) *
        (Real.sqrt 128000 * Real.sqrt Y * Real.sqrt J) * (Cs * E * Λ^4 * 21^4) := by
      gcongr
    _ = _ := by
      rw [← hW]
      field_simp

theorem geo_profile (ε : ℝ) (he : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {R s H l : ℕ}, 2 ≤ R → 0 < s → 0 < H → 0 < l →
      ∀ A : ZMod H → Prop, ∀ {T Y C E Λ : ℝ}, 0 < T → 0 < Y → 0 < C →
      Real.sqrt T * Real.sqrt Y = Real.sqrt R * C →
      Y ≤ 100 * ((R*s:ℕ):ℝ) → 0 ≤ E → 1 ≤ Λ → (l:ℝ)/T ≤ Λ →
      ∀ σ : ℤ, |σ| = 1 → ∀ (S : Finset ℕ) (B : ℕ → ℝ → ℂ),
      (∀ n ∈ S, (n:ℝ)/Y ≤ Λ) →
      (∀ n ∈ S, Function.support (B n) ⊆ Set.Icc (1/2:ℝ) 3) →
      (∀ n ∈ S, ContDiff ℝ 4 (B n)) →
      (∀ n ∈ S, ∀ z : ℝ, ∀ i : ℕ, i ≤ 4 → ‖iteratedDeriv i (B n) z‖ ≤ E * Λ^i) →
      ‖∑ t ∈ (Icc 1 ⌊3*C⌋₊).filter (fun t : ℕ => s ∣ t ∧ R.Coprime t ∧ A (t:ZMod H)),
        ∑ n ∈ S, K R l (σ*n) t * B n ((t:ℝ)/C) / ((t:ℝ) * Real.sqrt R : ℝ)‖ ≤
        C₀ * ((1+T)*l)^ε * (H:ℝ)^2 * E * Λ^4 * Real.sqrt S.card *
          (1 + Real.sqrt (Real.sqrt T * Real.sqrt (l.gcd (R*s)) / ((R*s:ℕ):ℝ))) := by
  obtain ⟨D, hD, hleft⟩ := left_self ε he
  obtain ⟨Cs, hCs, hsmooth⟩ := Grid.target_smooth
  have hwb := Grid.width_pos
  refine ⟨Real.sqrt D * Real.sqrt 128000 * Cs * 21^4 / Grid.width, by positivity, ?_⟩
  intro R s H l hR hs hH hl A T Y C E Λ hT hY hC hTY hsmall hE hΛ hl' σ hσ S B hn hb hc hd
  have hr : 0 < R := by omega
  have hσ' : σ ≠ 0 := by intro hh; simp [hh] at hσ
  let G := ((1+T)*(l:ℝ))^ε
  let V := Real.sqrt T * Real.sqrt (l.gcd (R*s)) / ((R*s:ℕ):ℝ)
  have hG : 1 ≤ G := Real.one_le_rpow
    (one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hl)) he.le
  have hV : 0 ≤ V := by unfold V; positivity
  have hβ : ∀ {β : Beta}, GoodBeta β →
      (left (R*s) H (seed T (fun x => expo (-((l:ℤ):ℝ)*x)) β)).re ≤ D*G*T*(1+V) := by
    intro β hβ
    rw [Int.cast_natCast]
    exact hleft hT (Nat.mul_pos hr hs) hH hl hβ
  have hbase := Grid.basic_bound hR hs hH A hT hY hC hTY hsmall l σ hσ' S hβ
  have hs₀ := hsmooth hT hY hE hΛ hl' hσ S B hn hb hc hd
  have hp := Grid.smooth_eval hbase _ _ Grid.win_inside Grid.win_chart
    (show 0 ≤ Cs * E * Λ^4 by positivity) hs₀
  have hfactor : 0 < C * Real.sqrt R * Grid.width := by positivity
  rw [Grid.recover hR A hC _ _ _ _ hb,norm_mul,Complex.norm_real,Real.norm_of_nonneg hfactor.le] at hp
  apply le_of_mul_le_mul_left _ hfactor
  exact hp.trans (price_le hD hG hT hV hY hCs hE (hTY.trans (mul_comm _ _)))

end TDAP.Geo
end
