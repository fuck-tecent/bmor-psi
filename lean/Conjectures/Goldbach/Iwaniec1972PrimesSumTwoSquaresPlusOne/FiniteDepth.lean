import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.RowComparison
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Comparison

open Filter Finset Real
open scoped ENNReal
namespace IwaniecShift
open ContinuousMass

private noncomputable def realOdd : ℕ → Row
  | 0 => triangle
  | j+1 => ((realOdd j).next 0).next 1

private theorem odd_embed (j : ℕ) : oddRow j = embedRow 0 (realOdd j) := by
  induction j with
  | zero => exact first_eq_triangle
  | succ j ih =>
    rw [oddRow,ih,step_eq_real (by norm_num) (by norm_num),
      step_eq_real (by norm_num) (by norm_num)]
    rfl

private theorem even_embed (j : ℕ) : evenEndpoint j = ENNReal.ofReal (((realOdd j).next 0).f 1) := by
  rw [evenEndpoint,odd_embed,step_eq_real (by norm_num) (by norm_num),embedRow,ite_eq_left le_rfl]

private theorem row_zero_flip {d : ℕ} (b : Bool) (h : ∀ y z, terminalRow d (!b) y z = 0)
    (y : ℝ) (z : ℕ) : terminalRow (d+1) b y z = 0 := by simp [terminalRow_succ,h]

private theorem even_lower_zero (j : ℕ) (y : ℝ) (z : ℕ) : terminalRow (2*j) false y z = 0 := by
  induction j generalizing y z with
  | zero => simp [terminalRow,terminalMass]
  | succ j ih =>
    rw [show 2*(j+1) = (2*j+1)+1 by omega]
    apply row_zero_flip false
    intro yy zz
    exact row_zero_flip true ih yy zz

private theorem row_approx_odd {c : ℝ} (hc : 0<c) (start : RowApprox c 0 true triangle)
    (j : ℕ) : RowApprox c (2*j) true (realOdd j) := by
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [show 2*(j+1) = (2*j+1)+1 by omega]
    exact row_comparison_step hc true _ (row_comparison_step hc false _ ih)

private theorem fixed_rows {c : ℝ} (hc : 0<c)
    (start : RowApprox c 0 true triangle) (n : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ D : ℕ in atTop, terminalMass (2*n) false D D * sqrt (1+log D) ≤
      c*(∑ j ∈ range n, evenEndpoint j).toReal+ε := by
  induction n generalizing ε with
  | zero => exact Eventually.of_forall (fun D => by simp [terminalMass,hε.le])
  | succ n ih =>
    let h := (realOdd n).next 0
    have approx : RowApprox c (2*n+1) false h :=
      row_comparison_step hc false _ (row_approx_odd hc start n)
    have HA := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (approx (ε/2) (half_pos hε))
    filter_upwards [ih (ε/2) (half_pos hε),HA,eventually_ge_atTop (2:ℕ)] with D hd hrow h2
    have hdlog := log_pos (show (1:ℝ)<D by exact_mod_cast (show 1<D by omega))
    have hx : 1 ≤ sqrt ((1+log D)/log D) := le_sqrt_of_sq_le ((le_div_iff₀ hdlog).mpr (by linarith))
    have hrow' := (hrow D h2 (fun _ => le_rfl)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (h.anti hx) hc.le) le_rfl)
    have hsum : (∑ j ∈ range n, evenEndpoint j) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun j _ => by rw [even_embed]; exact ENNReal.ofReal_ne_top)
    rw [sum_range_succ,even_embed,ENNReal.toReal_add hsum ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (h.nonneg 1)]
    have ht : terminalMass (2*(n+1)) false D D =
        terminalMass (2*n) false D D + terminalRow (2*n+1) false D D := by
      have hz := even_lower_zero n D D
      unfold terminalRow at hz ⊢
      rw [show 2*(n+1)=2*n+1+1 by omega]
      linarith
    rw [ht,add_mul,mul_add]
    change _ ≤ _ + c*h.f 1 + ε
    linarith only [hd,hrow']

theorem finiteDepth (n : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ D : ℕ in atTop, terminalMass (2*n) false D D ≤
      sieveEuler D*((∑ j ∈ range n, evenEndpoint j).toReal+ε) := by
  obtain ⟨c,hc,he⟩ := sieveEuler_limit
  let A := (∑ j ∈ range n, evenEndpoint j).toReal
  have H := fixed_rows hc (first_comparison hc he) n (ε*c/2) (by positivity)
  have he' := he.mul_const (A+ε)
  filter_upwards [H,he'.eventually_const_lt (show c*A+ε*c/2 < c*(A+ε) by nlinarith [mul_pos hε hc]),
    eventually_ge_atTop (2:ℕ)] with D hd hE h2
  have hdlog := log_pos (show (1:ℝ)<D by exact_mod_cast (show 1<D by omega))
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hdlog)
  calc
    _ ≤ terminalMass (2*n) false D D * sqrt (1+log D) := mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (by linarith)) (terminal_nonneg ..)
    _ ≤ _ := hd
    _ ≤ sieveEuler D*sqrt (log D)*(A+ε) := hE.le
    _ = _ := by ring

end IwaniecShift
