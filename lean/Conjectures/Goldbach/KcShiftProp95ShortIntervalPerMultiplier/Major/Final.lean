import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Major.Arith
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41
noncomputable section
open Finset
namespace KcShift95.Major
open KcShiftTII KcSec10.Cells
set_option maxHeartbeats 3000000 in
/-- Full cell-major estimate at an independent fixed signed shift. All analytic major
inputs are proved; only the stated coefficient cancellation condition remains an input. -/
theorem major_cells (θ ζ δ C E E₀ ζβ A₀ A₁ A₂ B₀ : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hθ2 : θ < 1/2) (hθζ : θ < ζ) (hζ1 : ζ < 1)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hC : 0 < C) (hE : 0 < E) (hEE : E+2 ≤ E₀)
    (hk : 1 ≤ k) (hA0 : 1 < A₀) (hA2 : 0 < A₂)
    (hA1e : 2*A₁ = E₀+10*A₀+1+2*C+2)
    (hA2e : 2*A₂ = E₀+10*A₀+1+A₀+4*C+4)
    (hB2 : 2 ≤ B₀) (hBA : A₀+1 ≤ B₀)
    (hB3 : 600*(4*A₂+2*(k : ℝ)+3)/δ^3 ≤ B₀)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (hψ : IsCutoff ψ) (N : ℤ) (hN : N ≠ 0) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c d : ℕ) (α β : ℕ → ℂ),
      TIIData x N k lam B₀ θ δ C ζ ζβ M₁ M₂ a b c d α β →
      (∀ t : ℝ, |t| ≤ x^((5:ℝ)/2) → CondMStar x N A₀ A₁ M₁ (tw α t)) →
    ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ∀ (U : Finset ℕ) (T : ℕ → ℝ × ℝ),
      (∀ a, 0 ≤ (T a).1 ∧ (T a).1 ≤ (T a).2 ∧ (T a).2 ≤ x) →
      ‖KcShift95.Reduction.QmajYw x N k lam η ψ A₀ (KcSec10.W.cellTW U T)
        (Ioc a b) (Ioc c d) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ)*(M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  obtain ⟨C0,hC0,xm,hxm,hd⟩ := KcShift95.Reduction.major_diag KcShiftTII.L41.lem41
    θ ζ δ C E₀ ζβ A₀ A₁ A₂ B₀ k hθ hθ2 hθζ hδ hδ2 hC (by linarith) hk hA0 hA2
    hA1e hA2e hB2 hBA hB3 η ψ hη hψ N hN
  obtain ⟨Ca,hCa,xa,hxa,ha⟩ := abs_major θ ζ δ C ζβ B₀ A₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC
    hB2 (by linarith) hk η ψ hη hψ N hN
  obtain ⟨xp,hxp,hp⟩ := HB.polylog_le (4*C+3+3*A₀+E+1) (56*Ca) (by linarith) (by positivity)
  refine ⟨2304*C0+1,by positivity,max (max xm xa) (max xp (Real.exp 2)),
    hxm.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro x hx lam M₁ M₂ a b c d α β hD hTw Y hY hne U T hT
  obtain ⟨⟨hxm',hxa'⟩,hxp',hxe⟩ := (by simpa only [max_le_iff] using hx)
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hx3 : 3 ≤ x := hxm.trans hxm'
  have hL : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  let mass := Vmass x N k lam^2*((M₁ : ℝ)*(M₂ : ℝ))*(Y : ℝ)
  let R := C0*mass*Real.log x^(-E₀)
  let Ba := Ca*mass*Real.log x^(4*C+3+3*A₀)
  have habs : (∑ z ∈ sIdx x N k lam (Ioc a b) (Ioc c d) Y, ‖Gt x N η ψ A₀ α β Y U z‖) ≤ Ba := by
    convert ha x hxa' lam M₁ M₂ a b c d α β hD Y hY U using 1 <;> dsimp [Ba,mass] <;> ring
  have hdiag : ∀ (h α' β' : ℕ → ℂ), (∀ n, ‖h n‖ ≤ 1) →
      Coeffs x N C ζ ζβ a b c d α' β' → CondMStar x N A₀ A₁ M₁ α' →
      ‖QmajY x N k lam η ψ A₀ h (Ioc a b) (Ioc c d) α' β' Y‖ ≤ R := by
    intro h α' β' hh hCo hM
    convert hd x hxm' lam M₁ M₂ a b c d α' β' ⟨hD.1,hD.2.1,hCo⟩ hM h hh Y hY hne using 1
      <;> dsimp [R,mass] <;> ring
  have hprod : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c d, ((m*n : ℕ) : ℝ) ≤ 4*x := by
    intro m hm n hn
    have hm2 : (m : ℝ) ≤ 2*M₁ := by exact_mod_cast (mem_Ioc.mp hm).2.trans hD.2.1.2.2.2.2.2.1
    have hn2 : (n : ℝ) ≤ 2*M₂ := by exact_mod_cast (mem_Ioc.mp hn).2.trans hD.2.1.2.2.2.2.2.2.2
    have he := mul_le_mul hm2 hn2 (Nat.cast_nonneg n) (by positivity : (0:ℝ)≤2*M₁)
    have hMN := hD.2.1.2.2.2.1
    push_cast
    nlinarith
  have hb := cell_major_of_diag x (by linarith) N k lam η ψ A₀ A₁ C ζ ζβ M₁ a b c d Y α β U T
    (x^((5:ℝ)/2)) R Ba (Real.rpow_pos_of_pos hx0 _) hprod hT habs hD.2.2 hTw hdiag
  have hh : x^2 ≤ x^((5:ℝ)/2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hg := perron_arith (L := Real.log x) (H := x^((5:ℝ)/2))
    (P := 1+Real.log (max 1 (x^((5:ℝ)/2)*Real.log (2*x+1)))) (M := mass)
    (C₀ := C0) (Ca := Ca) (D := 4*C+3+3*A₀) (E := E) (E₀ := E₀)
    (by linarith) (by linarith) hh (by have := Real.log_nonneg (le_max_left 1 (x^((5:ℝ)/2)*Real.log (2*x+1))); linarith)
    (perron_factor x (by linarith) (by linarith)) (by dsimp [mass]; positivity) hC0.le hCa.le hEE
    (hp x hxp')
  refine hb.trans (hg.trans (le_of_eq ?_))
  dsimp [mass]
  ring
end KcShift95.Major
