import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.StripBlock
open Finset
namespace Estermann
noncomputable section

theorem dyadic_strip {q f X K A B N : ℕ} {V : ℝ} (hq : 0 < q) (hf : 0 < f)
    (hX : 0 < X) (hK : 0 < K) (hAB : A ≤ B) (hN : N ≤ X) (hXB : X^2 ≤ B)
    (hV : 0 ≤ V) (boxes : BoxControl q f V) :
    |∑ x ∈ Ioc (X-1) (X-1+N), stripRow q f A B x| ≤
      (1+(K:ℝ)+(X:ℝ)/q)*V + (2*(X:ℝ)+3*(B:ℝ)/K)*(f/q:ℝ) := by
  let S : ℝ := V/q + (2+(X:ℝ)/K+2*(B:ℝ)/(X*K))*(f/q:ℝ)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have h := tile_rows (stripRow q f A B) (base:=X-1) (N:=N)
    (w:=X/K+1) (Nat.succ_pos _) V S hV (fun L d hL _ hd =>
      strip_block hq hf hX hK hAB (by omega) hd hV boxes)
  have hceil : N/(X/K+1) ≤ K := by
    have hx := (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self (X/K))
    apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    exact hN.trans_lt (by simpa only [Nat.mul_comm] using hx)
  have hX' : (0:ℝ)<X := by exact_mod_cast hX
  have hK' : (0:ℝ)<K := by exact_mod_cast hK
  have hsq : (X:ℝ)^2 ≤ B := by exact_mod_cast hXB
  have hmass : (2+(X:ℝ)/K+2*(B:ℝ)/(X*K))*X ≤ 2*(X:ℝ)+3*(B:ℝ)/K := by
    calc
      _ = 2*(X:ℝ)+(X:ℝ)^2/K+2*(B:ℝ)/K := by field_simp
      _ ≤ _ := by
        have hz := div_le_div_of_nonneg_right hsq hK'.le
        ring_nf at hz ⊢
        linarith only [hz]
  calc
    _ ≤ _ := h
    _ ≤ (1+(K:ℝ))*V + S*X := by
      gcongr
    _ = (1+(K:ℝ)+(X:ℝ)/q)*V + ((2+(X:ℝ)/K+2*(B:ℝ)/(X*K))*X)*(f/q:ℝ) := by
      dsimp [S]; ring
    _ ≤ _ := by gcongr
end
end Estermann
