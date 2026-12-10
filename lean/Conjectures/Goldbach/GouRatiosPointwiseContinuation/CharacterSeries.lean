import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.AverageSeries
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.InductionIntegrated
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Orthogonality
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityCircle GouSmoothedBounds GouMellinSelector GouAveraging GouAverageSeries GouInductionIntegrated
namespace GouCharacterSeries
noncomputable section

def term {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (N:ℝ) (p:ℝ×ℝ) (n:ℕ) : ℂ :=
  χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)*Complex.exp (-(scaled N (freq p)*n))
def pairTerm (N:ℕ) [NeZero N] (p:ℝ×ℝ) (k:ℕ×ℕ) : ℂ :=
  ∑χ:DirichletCharacter ℂ N,χ (-1)*term χ N p k.1*term χ⁻¹ N p k.2

theorem term_norm {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) {N:ℝ} (hN:32 ≤ N) (p:ℝ×ℝ) (n:ℕ) :
    ‖term χ N p n‖ ≤ ‖mangoldtWeight (N/20) n‖ := by
  rw [term,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,Complex.norm_exp,damped_norm]
  have he:(-(scaled N (freq p)*(n:ℂ))).re=-(n:ℝ)/(N/20):=by
    simp only [Complex.neg_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,scaled_re (by linarith : 0<N)]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)) (Real.exp_pos _).le

theorem term_summable {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) {N:ℝ} (hN:32 ≤ N) (p:ℝ×ℝ) :
    Summable (fun n=>‖term χ N p n‖) :=
  (mangoldtWeight_summable (show 1 ≤ N/20 by linarith)).of_nonneg_of_le (fun _=>norm_nonneg _) (term_norm χ hN p)

theorem pairTerm_continuous (N:ℕ) [NeZero N] (k:ℕ×ℕ) : Continuous (fun p=>pairTerm N p k) := by
  unfold pairTerm term scaled GouLaplaceDecay.rate freq
  fun_prop

theorem pairTerm_bound (N:ℕ) [NeZero N] (hN:32 ≤ N) (p:ℝ×ℝ) (k:ℕ×ℕ) :
    ‖pairTerm N p k‖ ≤ (N.totient:ℝ)*‖mangoldtWeight ((N:ℝ)/20) k.1‖*‖mangoldtWeight ((N:ℝ)/20) k.2‖ := by
  have hNR:32 ≤ (N:ℝ):=by exact_mod_cast hN
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑χ:DirichletCharacter ℂ N,‖mangoldtWeight ((N:ℝ)/20) k.1‖*‖mangoldtWeight ((N:ℝ)/20) k.2‖ := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul,norm_mul]
      exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (term_norm χ hNR p k.1))
        (term_norm χ⁻¹ hNR p k.2) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      ring

theorem fullPairs_series (N:ℕ) [NeZero N] (hN:32 ≤ N) (p:ℝ×ℝ) :
    fullPairs N (scaled N (freq p))=∑'k:ℕ×ℕ,pairTerm N p k := by
  have hNR:32 ≤ (N:ℝ):=by exact_mod_cast hN
  have hs (χ:DirichletCharacter ℂ N):Summable (fun k:ℕ×ℕ=>χ (-1)*term χ N p k.1*term χ⁻¹ N p k.2):=by
    have hh:=((term_summable χ hNR p).mul_norm (term_summable χ⁻¹ hNR p)).of_norm.mul_left (χ (-1))
    simpa only [mul_assoc] using hh
  unfold pairTerm
  rw [Summable.tsum_finsetSum (fun χ _=>hs χ)]
  apply Finset.sum_congr rfl
  intro χ _
  rw [show (fun k:ℕ×ℕ=>χ (-1)*term χ N p k.1*term χ⁻¹ N p k.2)=
    (fun k=>χ (-1)*(term χ N p k.1*term χ⁻¹ N p k.2)) by funext k; ring,tsum_mul_left,
    ← tsum_mul_tsum_of_summable_norm (term_summable χ hNR p) (term_summable χ⁻¹ hNR p)]
  simp only [smoothedTwist,term,mul_assoc]


theorem pair_average (N:ℕ) [NeZero N] (k:ℕ×ℕ) :
    average (fun p=>pairTerm N p k)=
      (if k.2.Coprime N ∧ N∣k.1+k.2 then (N.totient:ℂ) else 0)*
        (ArithmeticFunction.vonMangoldt k.1:ℂ)*(ArithmeticFunction.vonMangoldt k.2:ℂ)*
        (GouExactSelector.select (((k.1+k.2:ℕ):ℝ)/N):ℂ) := by
  have he (p:ℝ×ℝ):pairTerm N p k=
      ((∑χ:DirichletCharacter ℂ N,χ (-1)*χ (k.1:ZMod N)*χ⁻¹ (k.2:ZMod N))*
        (ArithmeticFunction.vonMangoldt k.1:ℂ)*(ArithmeticFunction.vonMangoldt k.2:ℂ))*
      Complex.exp (-(scaled N (freq p)*((k.1+k.2:ℕ):ℂ))):=by
    rw [pairTerm,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro χ _
    unfold term
    rw [Nat.cast_add,mul_add,neg_add,Complex.exp_add]
    ring
  simp_rw [he,GouOrthogonality.parity_sum]
  have hav (c:ℂ) (f:(ℝ×ℝ)→ℂ):average (fun p=>c*f p)=c*average f:=by
    unfold GouAveraging.average
    simp_rw [mul_left_comm (phase _) c]
    rw [integral_const_mul]
    ring
  rw [hav]
  have hh:=average_exp (N:ℝ) ((k.1+k.2:ℕ):ℝ)
  simpa only [Complex.ofReal_natCast] using congrArg (fun x=>((if k.2.Coprime N ∧ N∣k.1+k.2 then (N.totient:ℂ) else 0)*
    (ArithmeticFunction.vonMangoldt k.1:ℂ)*(ArithmeticFunction.vonMangoldt k.2:ℂ))*x) hh

theorem full_average_series (N:ℕ) [NeZero N] (hN:32 ≤ N) :
    average (fun p=>fullPairs N (scaled N (freq p)))=
      ∑'k:ℕ×ℕ,(if k.2.Coprime N ∧ N∣k.1+k.2 then (N.totient:ℂ) else 0)*
        (ArithmeticFunction.vonMangoldt k.1:ℂ)*(ArithmeticFunction.vonMangoldt k.2:ℂ)*
        (GouExactSelector.select (((k.1+k.2:ℕ):ℝ)/N):ℂ) := by
  have hNR:32 ≤ (N:ℝ):=by exact_mod_cast hN
  have hs:=mangoldtWeight_summable (show 1 ≤ (N:ℝ)/20 by linarith)
  have hp:=((hs.mul_norm hs).mul_left (N.totient:ℝ))
  simp only [norm_mul,mul_assoc] at hp
  simp_rw [fullPairs_series N hN]
  rw [average_tsum (fun k p=>pairTerm N p k)
    (fun k=>(N.totient:ℝ)*‖mangoldtWeight ((N:ℝ)/20) k.1‖*‖mangoldtWeight ((N:ℝ)/20) k.2‖)
    (pairTerm_continuous N) (by simpa only [mul_assoc] using hp)
    (fun k=>Eventually.of_forall fun p=>pairTerm_bound N hN p k)]
  exact tsum_congr fun k=>pair_average N k

end
end GouCharacterSeries
