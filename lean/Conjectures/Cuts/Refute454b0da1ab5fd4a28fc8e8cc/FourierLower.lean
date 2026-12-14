import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.LowerBudget
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.ArcFirst
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.ArcSecond
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.ArcCauchy
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.ArcOrbit
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Stability
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.FourierShift

/-!
Every sample is counted once for each shift. Concentration on either
side of the finite Fourier transform would obstruct the sampled first
moment unless the energy of the residual is large.
-/

noncomputable section
namespace TFI
open Filter Finset Real
open scoped BigOperators

variable {K q J : ℕ} [Fact q.Prime] [NeZero J]

private theorem sample_identity (K : ℕ) (hd : q ∣ J) :
    (q:ℝ) * arcD K q J =
      𝔼 α : ZMod J, ∑ j ∈ arcOrbit K q α, ‖FT (Fa K α) j‖ := by
  let g (α : ZMod J) : ℝ := if α ∈ arcSet K J then ‖F K q α‖ else 0
  have h (j : ZMod q) : ∑ α : ZMod J, g (shift α j) = ∑ α : ZMod J, g α :=
    Equiv.sum_comp (Equiv.addRight (((J/q:ℕ):ZMod J) * j.val)) g
  rw [arcD,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← mul_div_assoc]
  simp only [arcOrbit,sum_filter,← F_shift K hd]
  rw [sum_comm]
  change _ = (∑ j : ZMod q, ∑ α : ZMod J, g (shift α j)) / _
  simp only [h,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rfl

private theorem residual_nonneg (v h : ZMod q → ℂ) : 0 ≤ V v h := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split <;> positivity

private theorem sample_lower (K : ℕ) (hd : q ∣ J) (hq : 11 ≤ q)
    (h : ZMod J → ZMod q → ℂ) :
    let S := 𝔼 α : ZMod J, A (Fa (q:=q) K α)
    let U := 𝔼 α : ZMod J, cOrb K q α ^ 2
    let E := 𝔼 α : ZMod J, V (Fa K α) (h α)
    ((q:ℝ) * arcD K q J)^2 ≤ 3 * (q * S + U * S +
      q * √U * (3 * √E + 100 * S / √(q:ℝ))) := by
  have hD : 0 ≤ arcD K q J := by
    refine expect_nonneg fun _ _ => ?_
    split <;> positivity
  refine orbit_average (a := fun α : ZMod J => A (Fa (q:=q) K α))
    (c := fun α => cOrb K q α) (v := fun α => V (Fa K α) (h α))
    (Nat.cast_nonneg q) hD (fun _ => Stability.A_nonneg _)
    (fun _ => Nat.cast_nonneg _) (fun _ => residual_nonneg _ _) ?_
  rw [sample_identity K hd]
  refine expect_le_expect fun α _ => ?_
  apply orbit_weight
  have hh := stability hq (Fa K α) (h α) (Fa_zero K (Fact.out : q.Prime) α)
  simpa only [add_assoc] using hh

theorem fourier_lower : ∀ᶠ K : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime],
    K^20 ≤ q → q ≤ 2*K^20 →
    ∃ (J : ℕ) (_ : NeZero J), 2*K^80 < J ∧ ∀ h : ZMod J → ZMod q → ℂ,
    (K:ℝ)^150 ≤ 𝔼 α : ZMod J, V (Fa K α) (h α) := by
  filter_upwards [arc_first,lower_budget,eventually_ge_atTop 100] with K hfirst hb hK
  intro q hq hl hu
  let J := arcJ K q
  have hJ : 2*K^80 < J := arcJ_large (by omega) hq.out.pos
  let h0 : NeZero J := ⟨by omega⟩
  refine ⟨J,h0,hJ,fun h => ?_⟩
  have h11 : 11 ≤ q := by
    have : K^1 ≤ K^20 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at this
    omega
  exact hb q (arcD K q J) _ _ _ (by exact_mod_cast hl) (by exact_mod_cast hu)
    (hfirst q J hl hu rfl)
    (expect_nonneg fun _ _ => Stability.A_nonneg _)
    (avg_A_le (q:=q) (J:=J) K (by omega))
    (expect_nonneg fun _ _ => sq_nonneg _) (arc_second K q J hK hl hu rfl)
    (expect_nonneg fun _ _ => residual_nonneg _ _)
    (sample_lower K (arcJ_q K q) h11 h)

end TFI
