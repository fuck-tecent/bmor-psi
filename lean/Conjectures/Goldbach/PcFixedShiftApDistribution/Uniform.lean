import Conjectures.Goldbach.PcFixedShiftApDistribution.Box
import Conjectures.Goldbach.PcFixedShiftApDistribution.Rates

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem totalC_pos {b : ℕ} {C V : ℝ} (hc : 0 < C) (hv : 1 ≤ V) : 0 < totalC b C V := by
  have := zero_le_one.trans hv
  unfold totalC
  positivity

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem uniform (grh : SingleN2sSelberg.GRHProp) {b : ℕ} (hb : 100 ≤ b) :
    ∃ C c : ℝ, ∃ h₀ : ℕ, 0 < C ∧ 0 < c ∧ 2 ≤ h₀ ∧
      ∀ (H : ℕ) (lo hi : Fin (H+1) → ℕ) (u : ℕ) (a : ℤ),
      h₀ ≤ H+1 → (∀ i, hi i < b) → u ≤ hi 0 → u.Coprime b →
      (∀ i, Allowed b (Icc (lo i) (hi i)).card) →
      let B := box u lo hi
      let X := b^(H+1)
      ∑ d ∈ moduli (PCDist.level X) b a, |discrepancy B (value b) b a d| ≤
        C * B.card * Real.exp (-c * Real.sqrt (Real.log X)) := by
  obtain ⟨C,hc,h⟩ := ap_estimate grh
  obtain ⟨V,hv,hV⟩ := tau_pow
  obtain ⟨L,hl,hL⟩ := contraction hb
  have hb' : 0 < b := by omega
  have hp : 0 < 5*L := by omega
  have hr := rate_pos hp
  have ht := totalC_pos (b := b) hc hv
  have hf := loss_pos hp
  refine ⟨b * totalC b C V * loss (5*L),rate (5*L),max 250 (5*L*35^2 + 1),
    by positivity,hr,by omega,?_⟩
  intro H lo hi u a hH hhi hu huc ha B X
  have he : X = b*b^H := pow_succ' _ _
  obtain ⟨U,s⟩ := scale_exists hb (by omega) he
  obtain ⟨k,hk,hk1,hk2,hk3⟩ := choose_k hl (show 5*L*35^2 ≤ H by omega)
  have hm : Valid b (lengths lo hi) H := by
    intro i hi'
    have h1 := length_succ lo hi (⟨i,hi'⟩ : Fin H)
    exact h1.symm ▸ ha (Fin.succ ⟨i,hi'⟩)
  have hx (x : Fin (H+1) → ℕ) (hxb : x ∈ B) :
      value b x < X ∧ Nat.ModEq b (value b x) u := by
    rw [he]
    exact box_spec lo hi hhi hu x hxb
  obtain ⟨P,hP⟩ := extract B (value b) hb' huc (PCDist.level X) a (fun x hx' => (hx x hx').2)
  rw [hP]
  refine (P.box_norm s hc h he hm hL hk hk1 hk2 hv hV hx
    (fun j => (box_signal lo hi u hb' he j).le)).trans ?_
  exact (mul_le_mul_of_nonneg_left (final_rate hb hp he hk3)
    (show 0 ≤ (b:ℝ)*totalC b C V*B.card by positivity)).trans_eq (by ring)

end PCDist
