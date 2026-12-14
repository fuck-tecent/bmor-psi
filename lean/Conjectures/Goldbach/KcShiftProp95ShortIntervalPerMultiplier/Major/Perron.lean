import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Major.Cells
noncomputable section
open Complex Finset
namespace KcShift95.Major
open KcSec10.Cells
set_option maxHeartbeats 2000000 in
/-- Finite two-cell Perron estimate at any height. The physical shift is independent of x.
Using the absolute major sum, rather than counting six-tuples, permits height x^(5/2). -/
lemma cells_perron (x : ℝ) (hx : 1 ≤ x) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (η ψ : ℝ → ℝ) (A₀ : ℝ) (I J : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ)
    (U : Finset ℕ) (T : ℕ → ℝ × ℝ) (H Bm Ba : ℝ) (hH : 0 < H)
    (hI : ∀ m ∈ I, 1 ≤ m) (hJ : ∀ n ∈ J, 1 ≤ n)
    (hprod : ∀ m ∈ I, ∀ n ∈ J, (m*n : ℕ) ≤ 4*x)
    (hT : ∀ a, 0 ≤ (T a).1 ∧ (T a).1 ≤ (T a).2 ∧ (T a).2 ≤ x)
    (habs : (∑ z ∈ sIdx x N k lam I J Y, ‖Gt x N η ψ A₀ α β Y U z‖) ≤ Ba)
    (hmaj : ∀ t t' : ℝ, |t| ≤ H → |t'| ≤ H → ∀ h h' : ℕ → ℂ,
      (∀ a, ‖h a‖ ≤ 1) → (∀ a, ‖h' a‖ ≤ 1) →
      ‖Qcross x N k lam η ψ A₀
        (fun a => h a*(KcSec10.W.setInd U a : ℂ))
        (fun a => star (h' a*(KcSec10.W.setInd U a : ℂ))) I J
        (tw α t) (tw α (-t')) (tw β t) (tw β (-t')) Y‖ ≤ Bm) :
    let P := 1+Real.log (max 1 (H*Real.log (2*x+1)))
    ‖KcShift95.Reduction.QmajYw x N k lam η ψ A₀ (KcSec10.W.cellTW U T) I J α β Y‖ ≤
      P*(P*Bm+Ba*(8*x/H))+Ba*(8*x/H) := by
  intro P
  let S := sIdx x N k lam I J Y
  let G := Gt x N η ψ A₀ α β Y U
  let ℓ := Real.log (2*x+1)
  have hl : 0 < ℓ := Real.log_pos (by linarith)
  have hm : ∀ z ∈ S, (1 ≤ z.2.2.1 ∧ 1 ≤ z.2.2.2.1) ∧
      (1 ≤ z.2.2.2.2.1 ∧ 1 ≤ z.2.2.2.2.2) ∧
      ((z.2.2.1*z.2.2.2.2.1 : ℕ) : ℝ) ≤ 4*x ∧
      ((z.2.2.2.1*z.2.2.2.2.2 : ℕ) : ℝ) ≤ 4*x := by
    intro z hz
    simp only [S,sIdx,mem_product] at hz
    exact ⟨⟨hI _ hz.2.2.1,hI _ hz.2.2.2.1⟩,
      ⟨hJ _ hz.2.2.2.2.1,hJ _ hz.2.2.2.2.2⟩,
      hprod _ hz.2.2.1 _ hz.2.2.2.2.1,hprod _ hz.2.2.2.1 _ hz.2.2.2.2.2⟩
  have he : ∀ v : ℕ, 1 ≤ v → (v : ℝ) ≤ 4*x → ∀ a,
      perrErr (cLo T a) (cHi T a) ℓ H v ≤ 8*x/H := by
    intro v hv hvx a
    have hc := cHi_le T x a (hT a).2.1 (hT a).2.2 (hT a).1
    convert perrErr_le (cLo T a) (cHi T a) ℓ H (4*x) v hH hv hvx (cLo_pos T a)
      (by linarith [hc.2]) (lt_of_lt_of_le (cLo_pos T a) (cLo_le_cHi T a))
      (by linarith [hc.1]) (dist_cLo T a v) (dist_cHi T a v) using 1 <;> ring
  have herr : ∀ (a v : Six → ℕ), (∀ z ∈ S, 1 ≤ v z ∧ (v z : ℝ) ≤ 4*x) →
      ∑ z ∈ S, ‖G z‖*perrErr (cLo T (a z)) (cHi T (a z)) ℓ H (v z) ≤ Ba*(8*x/H) := by
    intro a v hv
    calc _ ≤ ∑ z ∈ S, ‖G z‖*(8*x/H) := sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left (he _ (hv z hz).1 (hv z hz).2 _) (norm_nonneg _)
      _ = (∑ z ∈ S, ‖G z‖)*(8*x/H) := (Finset.sum_mul ..).symm
      _ ≤ Ba*(8*x/H) := mul_le_mul_of_nonneg_right habs (by positivity)
  have hp := perron_two_cells S (fun z => z.1) (fun z => z.2.1)
    (fun z => z.2.2.1*z.2.2.2.2.1) (fun z => z.2.2.2.1*z.2.2.2.2.2) G
    (cLo T) (cHi T) (cLo_pos T) (cLo_le_cHi T) ℓ hl (log_cHi_sub_le T x hT)
    (fun z hz => Nat.mul_pos (by have := (hm z hz).1.1; omega) (by have := (hm z hz).2.1.1; omega))
    (fun z hz => Nat.mul_pos (by have := (hm z hz).1.2; omega) (by have := (hm z hz).2.1.2; omega))
    (fun z _ => ne_of_dist (dist_cLo T _ _)) (fun z _ => ne_of_dist (dist_cHi T _ _))
    (fun z _ => ne_of_dist (dist_cLo T _ _)) (fun z _ => ne_of_dist (dist_cHi T _ _))
    H Bm hH (fun t t' ht ht' h h' hh hh' => by
      change ‖∑ z ∈ sIdx x N k lam I J Y, h' z.2.1 *
        (h z.1 * Gt x N η ψ A₀ α β Y U z * ((z.2.2.1*z.2.2.2.2.1 : ℕ) : ℂ)^(Complex.I*(t : ℂ))) *
        ((z.2.2.2.1*z.2.2.2.2.2 : ℕ) : ℂ)^(Complex.I*(t' : ℂ))‖ ≤ Bm
      rw [twisted_eq]
      exact hmaj t t' ht ht' h h' hh hh')
  rw [QmajYw_cell_eq x N k lam η ψ A₀ I J hI hJ α β Y U T]
  refine hp.trans ?_
  have hP : 0 ≤ P := by dsimp [P]; have := Real.log_nonneg (le_max_left 1 (H*ℓ)); linarith
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hP
    apply add_le_add le_rfl
    exact herr _ _ (fun z hz => ⟨Nat.mul_le_mul (hm z hz).1.2 (hm z hz).2.1.2,(hm z hz).2.2.2⟩)
  · exact herr _ _ (fun z hz => ⟨Nat.mul_le_mul (hm z hz).1.1 (hm z hz).2.1.1,(hm z hz).2.2.1⟩)
end KcShift95.Major
