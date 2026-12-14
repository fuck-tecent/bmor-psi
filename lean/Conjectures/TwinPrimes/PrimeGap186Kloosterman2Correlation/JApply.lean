import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JTrace
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JReduction
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.IterTrace
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairData
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.JApply.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Composition of projected columns. The majorant for interchanging the two
sums is a product of two geometric series, one in each block index. -/

noncomputable section
namespace Dwork.Birch.JDisk
open Filter Topology Finset
open scoped Matrix.Norms.Elementwise

section Product

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R] [CompleteSpace R]
    {N J J' : Matrix ι ι R} {T S V : ℕ → ℕ → Matrix ι ι R} {u v : ℝ}

private theorem summable_product (hu : 0 < u) (hv : 0 < v) (hvu : v < u)
    (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ < u)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j)
    (hS : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖S i j‖ * u ^ i ≤ c * v ^ j) :
    Summable (Function.uncurry (fun i k => C N J i * T i k * S k 0)) := by
  let _ : CompleteSpace (Matrix ι ι R) := mat_complete
  obtain ⟨a, ha, h₁⟩ := hT
  obtain ⟨b, hb, h₂⟩ := hS
  have hI := summable_geometric_of_lt_one (div_nonneg (norm_nonneg J) hu.le)
    ((div_lt_one hu).mpr hJ)
  have hK := summable_geometric_of_lt_one (div_nonneg hv.le hu.le) ((div_lt_one hu).mpr hvu)
  have hprod := (hI.mul_left a).mul_of_nonneg (hK.mul_left b)
    (fun i => by dsimp; positivity) (fun k => by dsimp; positivity)
  refine Summable.of_norm_bounded hprod ?_
  rintro ⟨i,k⟩
  have ht := (le_div_iff₀ (pow_pos hu i)).mpr (h₁ i k)
  have hs := (le_div_iff₀ (pow_pos hu k)).mpr (h₂ k 0)
  rw [pow_zero, mul_one] at hs
  have hx := (norm_mat_mul_le (C N J i) (T i k)).trans
    (mul_le_mul (norm_C hN le_rfl i) ht (norm_nonneg _) (by positivity))
  refine (norm_mat_mul_le _ _).trans ((mul_le_mul hx hs (norm_nonneg _) (by positivity)).trans_eq ?_)
  dsimp only
  rw [div_pow, div_pow]
  field_simp

private theorem U_compose (hu : 0 < u) (hv : 0 < v) (hvu : v < u)
    (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ < u) (hJ' : ‖J'‖ < u)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j)
    (hS : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖S i j‖ * u ^ i ≤ c * v ^ j)
    (hV : ∀ i, HasSum (fun k => T i k * S k 0) (V i 0))
    (hU : ∀ k, U N J T k = U N J T 0 * C N J' k) :
    U N J V 0 = U N J T 0 * U N J' S 0 := by
  let _ : CompleteSpace (Matrix ι ι R) := mat_complete
  calc
    _ = ∑' i, ∑' k, C N J i * T i k * S k 0 := by
      refine tsum_congr fun i => ?_
      simp_rw [mul_assoc]
      exact ((hV i).mul_left (C N J i)).tsum_eq.symm
    _ = ∑' k, ∑' i, C N J i * T i k * S k 0 :=
      (summable_product hu hv hvu hN hJ hT hS).tsum_comm.symm
    _ = _ := by
      refine Eq.trans ?_ ((summable_U hu hJ' hN le_rfl hS 0).tsum_mul_left (U N J T 0))
      refine tsum_congr fun k => ?_
      rw [(summable_U hu hJ hN le_rfl hT k).tsum_mul_right, ← mul_assoc, ← hU]
      rfl

end Product

variable {p : ℕ} [Fact p.Prime] {a b : ℂ_[p]}
    {m : ℕ → Matrix I9 I9 (TateDisk p (rc p))} {A : Matrix I9 I9 (TateDisk p (rc p))}

private def atJ (a b z : ℂ_[p]) : Matrix I9 I9 ℂ_[p] :=
  (dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * z ^ 3) (dworkGamma p ^ 2 * b * z)

private theorem atJ_left (a b z : ℂ_[p]) : atJ a b z * Iter.atD a b z = 1 := by
  rw [atJ, Iter.atD, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (gamma_ne p), one_smul, J9_mul_R9]

private theorem atJ_right (a b z : ℂ_[p]) : Iter.atD a b z * atJ a b z = 1 := by
  rw [atJ, Iter.atD, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (gamma_ne p), one_smul, R9_mul_J9]

private theorem rd_lt_re (p : ℕ) [Fact p.Prime] : (rd p).1 < (re p).1 := by
  have h := pow_lt_pow_right₀ (rd_gt p) (Fact.out : p.Prime).one_lt
  rw [pow_one] at h
  exact h

private theorem column_step (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) (r i : ℕ) :
    HasSum (fun k => Iter.T m (s ^ (p ^ r)) (Iter.norm_pow_le s hs _) 1 i k *
      Iter.T m s hs r k 0) (Iter.T m s hs (r+1) i 0) := by
  rw [Iter.T_succ]
  let f := fun k => Iter.T m (s ^ (p ^ r)) (Iter.norm_pow_le s hs _) 1 i k *
    Iter.T m s hs r k 0
  have ht : HasSum f (∑ k ∈ range (p*i+1), f k) := by
    refine hasSum_sum_of_ne_finset_zero (fun k hk => ?_)
    simp only [mem_range, Nat.lt_succ_iff] at hk
    simp [f, Iter.T_one, hk]
  have he : (∑ k ∈ range (p*i+1), f k) = ∑ k ∈ range (p*i+1),
      Iter.atS m (s ^ (p^r)) (Iter.norm_pow_le s hs _) (p*i-k) * Iter.T m s hs r k 0 := by
    refine sum_congr rfl fun k hk => ?_
    simp [f, Iter.T_one, Nat.le_of_lt_succ (mem_range.mp hk)]
  rw [he] at ht
  exact ht

private theorem U_iter (hp : 64 < p) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hm : Iter.Step m a b) (hd : Tendsto (fun n => ‖m n‖ * (rd p).1 ^ n) atTop (𝓝 0))
    (hA : ∀ (z : ℂ_[p]) (hz : ‖z‖ ≤ 1),
      A.map (TateDisk.eval z (hz.trans (rc_gt p).le)) = U N9 (atJ a b (z ^ p)) (Iter.T m z hz 1) 0)
    {r : ℕ} (hr : 1 ≤ r) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) :
    AIter9 A r s hs = U N9 (atJ a b (s ^ (p ^ r))) (Iter.T m s hs r) 0 := by
  induction r, hr using Nat.le_induction with
  | base =>
    simpa only [AIter9, mul_one, pow_zero, pow_one] using hA s hs
  | succ r hr ih =>
    let t := s ^ (p ^ r)
    have ht : ‖t‖ ≤ 1 := Iter.norm_pow_le s hs _
    have hD := Iter.T_bound hd t ht (le_refl 1)
    have hR := Iter.T_bound hd s hs hr
    have hJ : ‖atJ a b (t ^ p)‖ < (re p).1 := norm_invJ9_eval_lt hp ha hb (Iter.norm_pow_le _ ht p)
    have hJ' : ‖atJ a b t‖ < (re p).1 := norm_invJ9_eval_lt hp ha hb ht
    have he := Iter.T_step hm t ht 1
    rw [pow_one p] at he
    have hU := U_eq (re p).2 hJ (norm_N9_le _) le_rfl (atJ_left a b (t^p))
      (atJ_right a b t) hD he
    rw [AIter9, hA, ih, pow_succ p r, pow_mul]
    exact (U_compose (re p).2 (rd p).2 (rd_lt_re p) (norm_N9_le _) hJ hJ'
      hD hR (column_step s hs r) hU).symm

theorem U_iter_trace {p : ℕ} [Fact p.Prime] (hp : 64 < p) {a b : ℂ_[p]}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {m : ℕ → Matrix I9 I9 (TateDisk p (rc p))}
    (hm : Iter.Step m a b) (hd : Tendsto (fun n => ‖m n‖ * (rd p).1 ^ n) atTop (𝓝 0))
    {A : Matrix I9 I9 (TateDisk p (rc p))}
    (hA : ∀ (z : ℂ_[p]) (hz : ‖z‖ ≤ 1),
      A.map (TateDisk.eval z (hz.trans (rc_gt p).le)) =
        U N9 ((dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * (z ^ p) ^ 3)
          (dworkGamma p ^ 2 * b * (z ^ p))) (Iter.T m z hz 1) 0)
    {r : ℕ} (hr : 1 ≤ r) (s : (FqSubfield p 1 r)ˣ) :
    Matrix.trace (AIter9 A r (teichLift p (s : FqSubfield p 1 r).1) (norm_teichLift_le_one _)) =
      - ∑ j : (FqSubfield p 1 r)ˣ, Matrix.trace
        (Iter.evalH m (teichLift p (s : FqSubfield p 1 r).1) (norm_teichLift_le_one _) r
          (teichLift p (j : FqSubfield p 1 r).1)) := by
  let t := teichLift p (s : FqSubfield p 1 r).1
  have ht : ‖t‖ ≤ 1 := norm_teichLift_le_one _
  have he : t ^ (p ^ r) = t := teichLift_pow_eq_self hr (by
    simpa only [one_mul] using (mem_fqSubfield_of_pos (le_refl 1) hr).mp (s : FqSubfield p 1 r).2)
  have hD := Iter.T_step hm t ht r
  rw [he] at hD
  have hJ : ‖atJ a b t‖ < (re p).1 := norm_invJ9_eval_lt hp ha hb ht
  have hh := trace_eq (re p).2 (rd p).2 hJ (rd_lt_re p) (norm_N9_le _) le_rfl
    (atJ_left a b t) (atJ_right a b t) (Iter.T_bound hd t ht hr) hD
  have hi := U_iter hp ha hb hm hd hA hr t ht
  rw [he] at hi
  rw [hi, hh, ← Iter.trace_teich hd t ht hr,
    Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), Nat.cast_one,
    ← neg_mul, neg_sub]

end Dwork.Birch.JDisk
