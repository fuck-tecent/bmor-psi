import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairODE
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JReduction

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairProject.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Convergence of the integration operator
The logarithmic derivative and all matrix products are taken over a fixed disk.
-/

noncomputable section
namespace Dwork.Birch.Pair
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime]

def P (a b : ℂ_[p]) (k : ℕ) : Matrix I9 I9 (TateDisk p (rc p)) :=
  (JDisk.C9 a b k).map (fp p)

theorem norm_P (hp : 64 < p) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (k : ℕ) :
    ‖P a b k‖ ≤ (re p).1 ^ k := by
  refine le_trans ?_ (JDisk.norm_C9 hp ha hb k)
  refine (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => ?_
  change ‖TateDisk.frob p (Fact.out : p.Prime).pos (JDisk.C9 a b k i j)‖ ≤ _
  exact (TateDisk.norm_frob (r := rc p) p (Fact.out : p.Prime).pos
    (JDisk.C9 a b k i j)).le.trans (Matrix.norm_apply_le_norm _)

theorem term_tends (hp : 64 < p) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {m : ℕ → Matrix I9 I9 (TateDisk p (rc p))}
    (hd : Tendsto (fun n => ‖m n‖ * (rd p).1 ^ n) atTop (𝓝 0)) :
    Tendsto (fun k => ‖P a b k‖ * ‖m (p*k)‖) atTop (𝓝 0) := by
  have h : Tendsto (fun k => p*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos) tendsto_id
  refine squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ (hd.comp h)
  intro k
  dsimp only [Function.comp_apply]
  rw [pow_mul, mul_comm ‖P a b k‖]
  exact mul_le_mul_of_nonneg_left (norm_P hp ha hb k) (norm_nonneg _)

theorem summable_term (hp : 64 < p) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {m : ℕ → Matrix I9 I9 (TateDisk p (rc p))}
    (hd : Tendsto (fun n => ‖m n‖ * (rd p).1 ^ n) atTop (𝓝 0)) (i j : I9) :
    Summable fun k => (P a b k * m (p*k)) i j := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ =>
    (Matrix.norm_apply_le_norm _).trans (JDisk.norm_mat_mul_le _ _)) (term_tends hp ha hb hd)

theorem hasSum_entry {R : Type*} [NormedCommRing R] {ι : Type*} [Fintype ι]
    {f : ℕ → Matrix ι ι R} {M : Matrix ι ι R} :
    HasSum f M ↔ ∀ i j, HasSum (fun n => f n i j) (M i j) := by
  change HasSum (fun n => (f n : ι → ι → R)) (M : ι → ι → R) ↔ _
  constructor
  · intro h i j
    exact Pi.hasSum.mp (Pi.hasSum.mp h i) j
  · intro h
    exact Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => h i j

theorem hasSum_term (hp : 64 < p) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {m : ℕ → Matrix I9 I9 (TateDisk p (rc p))}
    (hd : Tendsto (fun n => ‖m n‖ * (rd p).1 ^ n) atTop (𝓝 0)) :
    HasSum (fun k => P a b k * m (p*k))
      (Matrix.of fun i j => ∑' k, (P a b k * m (p*k)) i j) :=
  hasSum_entry.2 fun i j => (summable_term hp ha hb hd i j).hasSum

theorem D_fp (f : TateDisk p (rb p)) :
    TateDisk.D (fp p f) = (p : ℂ_[p]) • fp p (TateDisk.D f) := by
  apply TateDisk.ext
  intro n
  change (TateDisk.D (TateDisk.frob p (Fact.out : p.Prime).pos f)).coeff n =
    ((p : ℂ_[p]) • TateDisk.frob p (Fact.out : p.Prime).pos (TateDisk.D f)).coeff n
  unfold rb at f
  simp only [TateDisk.coeff_D, TateDisk.coeff_smul, TateDisk.coeff_frob]
  split_ifs with h
  · rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' h]
  · simp

theorem D_P (a b : ℂ_[p]) (k : ℕ) :
    let x := xVar (rb p) a
    let y := yVar (rb p) b
    (P a b k).map TateDisk.D + (p : TateDisk p (rc p)) •
      ((G9 x y).map (fp p) * P a b k) =
      (p : TateDisk p (rc p)) • (P a b k * (L9 - JDisk.K N9 k * (Q9 x y).map (fp p))) := by
  have hD : (P a b k).map TateDisk.D =
      (p : TateDisk p (rc p)) • (((JDisk.C9 a b k).map TateDisk.D).map (fp p)) := by
    apply Matrix.ext
    intro i j
    simp only [P, Matrix.map_apply, Matrix.smul_apply, D_fp, Nat.cast_smul_eq_nsmul]
  have h := congrArg (fun X : Matrix I9 I9 (TateDisk p (rb p)) => X.map (fp p)) (JDisk.D_C9 a b k)
  simp only [Matrix.map_add _ (map_add (fp p)), Matrix.map_mul, Matrix.map_sub _ (map_sub (fp p)),
    L9_map, JDisk.K_map, JDisk.N9_map] at h
  dsimp only
  rw [hD, ← smul_add]
  exact congrArg (fun Z => (p : TateDisk p (rc p)) • Z) h

theorem P_succ (a b : ℂ_[p]) (k : ℕ) :
    cπ p • P a b (k+1) =
      -(P a b k * JDisk.K N9 k * (J9 (xVar (rb p) a) (yVar (rb p) b)).map (fp p)) := by
  have hf : ∀ u : ℂ_[p], ∀ z : TateDisk p (rb p), fp p (u • z) = u • fp p z :=
    fun u z => map_smul (TateDisk.frob p (Fact.out : p.Prime).pos) u z
  rw [P, JDisk.C9_succ, Matrix.map_neg _ (map_neg (fp p)),
    Matrix.map_smul _ _ (hf _), Matrix.map_mul, Matrix.map_mul,
    JDisk.K_map, JDisk.N9_map, smul_neg]
  congr 1
  have smul_eq (M : Matrix I9 I9 (TateDisk p (rc p))) : cπ p • M = dworkGamma p • M := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.smul_apply, cπ, smul_eq_mul, Algebra.smul_def (dworkGamma p)]
  rw [smul_eq, smul_inv_smul₀ (JDisk.gamma_ne p)]
  rfl

section
variable {A : Type*} [Ring A]

theorem project_identity (q : ℕ) (U dU G' L K Q' M dM V T W V₀ N Q X : A)
    (hu : dU + q • (G' * U) = q • (U * (L - K * Q')))
    (hm : dM + q • (L * M + T * X) = M * L + W * (V₀ * Q))
    (hk : q • (K * M + V * X) = M * N + W * V₀) :
    dU * M + U * dM + q • (G' * (U * M)) - (U * M) * (L - N * Q) =
      q • (U * K * (M * Q - Q' * M)) - q • (U * (T * X - V * X * Q)) := by
  rw [eq_sub_of_add_eq hu, eq_sub_of_add_eq hm]
  have hw : W * V₀ = q • (K * M + V * X) - M * N := eq_sub_of_add_eq' hk.symm
  rw [← mul_assoc W V₀, hw]
  simp only [mul_sub, mul_add, sub_mul, add_mul, smul_sub, smul_add, mul_smul_comm,
    smul_mul_assoc, mul_assoc]
  abel

end

end Dwork.Birch.Pair
