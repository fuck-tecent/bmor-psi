import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.Difference
import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DifferencePartition

namespace RivatSargos2001

open Finset

noncomputable section

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def frequencyGap (γ : ℝ) (q : Quad) : ℝ :=
  typeIFrequency γ q.1.1 q.2.1 - typeIFrequency γ q.1.2 q.2.2

def nearDiagonal (γ W : ℝ) (H N : ℕ) : Finset Quad :=
  (((Ico H (2*H)) ×ˢ (Ico H (2*H))) ×ˢ ((Ioc N (2*N)) ×ˢ (Ioc N (2*N)))).filter
    (fun q => |frequencyGap γ q| ≤ W)

/-- The dyadic power-spacing estimate in the actual frequency variables of Section 7. -/
theorem nearDiagonal_card {γ W : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) (hW : 0 ≤ W)
    {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) :
    ((nearDiagonal γ W H N).card : ℝ) ≤
      (4096/γ) * W * H * (N : ℝ)^(2-γ) +
      32*(H : ℝ)*N*(2 + Real.log (2*(H : ℝ)) + Real.log (2*(N : ℝ))) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := PSScratch.TypeIIFull.quad_count_bound (x := (N : ℝ)) (M := 1)
    hγ hγ' hNr hW hH (by decide) hN (by push_cast; linarith) (by push_cast; linarith)
  simp only [Nat.cast_one, Real.one_rpow, one_mul, one_pow, div_one] at h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hqbox, hqgap⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hqbox, hqgap⟩

def logWidth (H N : ℕ) : ℝ := 2 + Real.log (2*(H : ℝ)) + Real.log (2*(N : ℝ))

def diagonalWidth (γ : ℝ) (H N : ℕ) : ℝ := (N : ℝ)^(γ-1) * logWidth H N

theorem thickDiagonal_card {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) :
    ((nearDiagonal γ (diagonalWidth γ H N) H N).card : ℝ) ≤
      (4096/γ + 32)*(H : ℝ)*N*logWidth H N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 ≤ logWidth H N := by
    unfold logWidth
    linarith [Real.log_nonneg (show 1 ≤ 2*(H : ℝ) by linarith),
      Real.log_nonneg (show 1 ≤ 2*(N : ℝ) by linarith)]
  have hW : 0 ≤ diagonalWidth γ H N := mul_nonneg (Real.rpow_nonneg hN0.le _) hL
  have hpow : (N : ℝ)^(γ-1) * (N : ℝ)^(2-γ) = N := by
    rw [← Real.rpow_add hN0, show γ-1+(2-γ) = 1 by ring, Real.rpow_one]
  calc
    _ ≤ _ := nearDiagonal_card hγ hγ' hW hH hN
    _ = _ := by
      unfold diagonalWidth logWidth at *
      linear_combination (4096/γ * (H : ℝ) * (2 + Real.log (2*(H : ℝ)) + Real.log (2*(N : ℝ)))) * hpow

private theorem phase_norm (t : ℝ) : ‖typeIPhase t‖ = 1 := by
  simp [typeIPhase, Complex.norm_exp, Complex.mul_re]

/-- Weighted contribution of all thick diagonal quadruples, before the B transform.
    Each complete m-sum may have its own additive shift. -/
theorem thickDiagonal_sum {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) (K : Finset ℕ)
    (shift : Quad → ℝ) (w : Quad → ℂ)
    (hw : ∀ q ∈ nearDiagonal γ (diagonalWidth γ H N) H N, ‖w q‖ ≤ 1) :
    (∑ q ∈ nearDiagonal γ (diagonalWidth γ H N) H N,
       ‖w q * ∑ m ∈ K, typeIPhase (frequencyGap γ q * (m : ℝ)^γ + shift q)‖) ≤
      (4096/γ + 32)*(H : ℝ)*N*logWidth H N*K.card := by
  let D := nearDiagonal γ (diagonalWidth γ H N) H N
  have hb (q : Quad) (hq : q ∈ D) :
      ‖w q * ∑ m ∈ K, typeIPhase (frequencyGap γ q * (m : ℝ)^γ + shift q)‖ ≤ K.card := by
    rw [norm_mul]
    have hs := norm_sum_le K (fun m : ℕ => typeIPhase (frequencyGap γ q * (m : ℝ)^γ + shift q))
    simp only [phase_norm, sum_const, nsmul_eq_mul, mul_one] at hs
    simpa only [one_mul] using mul_le_mul (hw q hq) hs (norm_nonneg _) zero_le_one
  calc
    _ ≤ ∑ _q ∈ D, (K.card : ℝ) := sum_le_sum hb
    _ = D.card * (K.card : ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (thickDiagonal_card hγ hγ' hH hN) (by positivity)

end

end RivatSargos2001

namespace RivatSargos2001

open Finset

noncomputable section

private theorem norm_gap_term (K : Finset ℕ) (γ ξ W : ℝ) (hW : 0 < W) (h k n r : ℕ) :
    ‖weightedGapTerm K γ ξ W h k n r‖ ≤ K.card := by
  let u := typeIFrequency γ h n - typeIFrequency γ k r
  change ‖((max 0 (1-|u| /W) : ℝ) : ℂ) *
    ∑ m ∈ K, typeIPhase (u * (m : ℝ)^γ + ((n : ℝ)-r)*ξ)‖ ≤ K.card
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  have hw : max 0 (1-|u| /W) ≤ 1 := max_le zero_le_one (by linarith [div_nonneg (abs_nonneg u) hW.le])
  have hs := norm_sum_le K (fun m : ℕ => typeIPhase (u * (m : ℝ)^γ + ((n : ℝ)-r)*ξ))
  have hn (t : ℝ) : ‖typeIPhase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp only [hn, sum_const, nsmul_eq_mul, mul_one] at hs
  exact (mul_le_mul hw hs (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The entire thick diagonal in the squared Type I estimate is bounded before
    estimating the two off-diagonal halves. All dyadic endpoints are literal. -/
theorem diagonal_blocks_bound {γ ξ W : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (hW : 0 < W)
    {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) (K : Finset ℕ) :
    (∑ h ∈ Ico H (2*H), ∑ k ∈ Ico H (2*H),
      ‖signedGapBlock K (Ioc N (2*N)) γ ξ W h k
        (fun u => |u| < W ∧ |u| ≤ diagonalWidth γ H N)‖) ≤
      (4096/γ+32)*(H : ℝ)*N*logWidth H N*K.card := by
  let A := Ico H (2*H)
  let B := Ioc N (2*N)
  let D := diagonalWidth γ H N
  let f := fun (q : Quad) => if |frequencyGap γ q| ≤ D then (K.card : ℝ) else 0
  have row (h k : ℕ) :
      ‖signedGapBlock K B γ ξ W h k (fun u => |u| < W ∧ |u| ≤ D)‖ ≤
        ∑ n ∈ B, ∑ r ∈ B, f ((h,k),(n,r)) := by
    unfold signedGapBlock
    refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
    refine (norm_sum_le _ _).trans (sum_le_sum (fun r _ => ?_))
    change ‖if |frequencyGap γ ((h,k),(n,r))| < W ∧ |frequencyGap γ ((h,k),(n,r))| ≤ D
      then weightedGapTerm K γ ξ W h k n r else 0‖ ≤ _
    by_cases hd : |frequencyGap γ ((h,k),(n,r))| ≤ D
    · simp only [f, hd, and_true, ite_eq_left]
      split_ifs
      · exact norm_gap_term K γ ξ W hW h k n r
      · simp
    · simp [f, hd]
  have hsum : (∑ h ∈ A, ∑ k ∈ A, ∑ n ∈ B, ∑ r ∈ B, f ((h,k),(n,r))) =
      ((nearDiagonal γ D H N).card : ℝ) * K.card := by
    have he : (∑ q ∈ (A ×ˢ A) ×ˢ (B ×ˢ B), f q) =
        ((nearDiagonal γ D H N).card : ℝ) * K.card := by
      dsimp [f]
      rw [← sum_filter]
      simp [nearDiagonal, A, B]
    simpa only [sum_product] using he
  calc
    _ ≤ ∑ h ∈ A, ∑ k ∈ A, ∑ n ∈ B, ∑ r ∈ B, f ((h,k),(n,r)) :=
        sum_le_sum (fun h _ => sum_le_sum (fun k _ => row h k))
    _ = _ := hsum
    _ ≤ _ := mul_le_mul_of_nonneg_right (thickDiagonal_card hg hg' hH hN) (by positivity)

/-- Frequency differencing with the thick contribution already evaluated.
    The only surviving multiple sums involve strictly positive frequency gaps. -/
theorem typeI_positive_gap {γ ξ δ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N)
    (K : Finset ℕ) (e : ℕ → ℂ) (he : ∀ h ∈ Ico H (2*H), ‖e h‖ ≤ 1) :
    let A := Ico H (2*H)
    let B := Ioc N (2*N)
    let W := δ*((H : ℝ)*(N : ℝ)^γ)
    (∑ m ∈ K, ‖∑ h ∈ A, ∑ n ∈ B,
      e h * typeIPhase ((h : ℝ)*((m : ℝ)*n)^γ + (n : ℝ)*ξ)‖)^2 ≤
      (8*(K.card : ℝ)/δ) * ((4096/γ+32)*(H : ℝ)*N*logWidth H N*K.card +
        2 * ∑ h ∈ A, ∑ k ∈ A,
          ‖signedGapBlock K B γ ξ W h k (fun u => diagonalWidth γ H N < u ∧ u < W)‖) := by
  intro A B W
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 < W := mul_pos hδ (mul_pos hHr (Real.rpow_pos_of_pos hNr _))
  have hD : 0 ≤ diagonalWidth γ H N := by
    unfold diagonalWidth logWidth
    have hrH : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hrN : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hL := Real.log_nonneg (show 1 ≤ 2*(H : ℝ) by linarith)
    have hL' := Real.log_nonneg (show 1 ≤ 2*(N : ℝ) by linarith)
    positivity
  have hh (h : ℕ) (hm : h ∈ A) : (h : ℝ) ≤ 2*H := by exact_mod_cast (mem_Ico.mp hm).2.le
  have hn (n : ℕ) (hm : n ∈ B) : (n : ℝ) ≤ 2*N := by exact_mod_cast (mem_Ioc.mp hm).2
  apply (typeI_difference K A B γ ξ δ H N e hg.le hg' hδ hδ' hHr hNr hh hn he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (differenceBlock_norm_partition K A B γ ξ W (diagonalWidth γ H N) hD).trans
  exact add_le_add_left (diagonal_blocks_bound hg hg' hW hH hN K) _

/-- The choice δ = x^(4κ) L H / N gives the squared-sum saving on the thick diagonal. -/
theorem diagonal_choice_saving {x κ L H N M δ K C : ℝ}
    (hx : 0 < x) (hL : 0 < L) (hH : 0 < H) (hN : 0 < N)
    (hK : 0 ≤ K) (hKM : K ≤ M) (hC : 0 ≤ C) (hMN : M*N=x)
    (hδ : δ=x^(4*κ)*L*H/N) :
    (8*K/δ)*(C*H*N*L*K) ≤ 8*C*x^(2-4*κ) := by
  have hp := Real.rpow_pos_of_pos hx (4*κ)
  have hKsq := sq_le_sq' (by linarith : -M ≤ K) hKM
  rw [Real.rpow_sub hx, Real.rpow_two, ← mul_div_assoc]
  calc
    _ = 8*C*K^2*N^2 / x^(4*κ) := by
      rw [hδ]
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hp.le
      rw [← hMN]
      nlinarith only [mul_nonneg (mul_nonneg hC (sq_nonneg N)) (sub_nonneg.mpr hKsq)]

end

end RivatSargos2001
