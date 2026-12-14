import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JRadius
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixGrade

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.JGrade.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! The nonconstant terms in the reduction row lie in the image of the nilpotent.
At the origin they also increase the total weight strictly. -/

noncomputable section
namespace Dwork.Birch.JDisk
open Split

variable {p : ℕ} [Fact p.Prime]
    {m : ℕ → Matrix I9 I9 (TateDisk p (rc p))} {Z : Matrix I9 I9 ℂ_[p]}
    {A : Matrix I9 I9 (TateDisk p (rc p))}

private theorem continuous_zero_eval (r : PosReal) :
    Continuous (TateDisk.evalZero (p := p) (r := r)) :=
  (TateDisk.evalZero.toLinearMap.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact TateDisk.norm_eval_le 0 (by simp [r.2.le]) x)).continuous

private def jfrob (p : ℕ) [Fact p.Prime] : TateDisk p (rb p) →ₐ[ℂ_[p]] TateDisk p (rc p) :=
  TateDisk.frob (r := rc p) p (Fact.out : p.Prime).pos

private theorem jfrob_zero (x : TateDisk p (rb p)) :
    TateDisk.evalZero (jfrob p x) = TateDisk.evalZero x := by
  let y : TateDisk p (PosReal.pow (rc p) p) := x
  rw [TateDisk.evalZero_apply, TateDisk.evalZero_apply]
  change (TateDisk.frob (r := rc p) p (Fact.out : p.Prime).pos y).coeff 0 = y.coeff 0
  simp

private def term (a b : ℂ_[p]) (m : ℕ → Matrix I9 I9 (TateDisk p (rc p))) (k : ℕ) :=
  (C9 a b k).map (jfrob p) * m (p*k)

private theorem term_zero (a b : ℂ_[p]) (m : ℕ → Matrix I9 I9 (TateDisk p (rc p))) :
    term a b m 0 = m 0 := by
  rw [term, C9_zero, Matrix.map_one _ (map_zero _) (map_one _), one_mul, Nat.mul_zero]

private theorem term_grade (a b : ℂ_[p]) (hm : ∀ n, ∃ c : ℂ_[p], (m n).map TateDisk.evalZero = c • Z)
    (hz : Graded wt9 (p : ℂ_[p]) Z) (k : ℕ) {i j : I9} (hij : wt9 i ≤ wt9 j) :
    TateDisk.evalZero (term a b m (k+1) i j) = 0 := by
  obtain ⟨c, hc⟩ := hm (p*(k+1))
  rw [term, Matrix.mul_apply, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_mul, Matrix.map_apply]
  by_cases hl : wt9 i ≤ wt9 l
  · have he : TateDisk.evalZero (C9 a b (k+1) i l) = 0 := C9_succ_evalZero a b k hl
    rw [jfrob_zero, he, zero_mul]
  · have hlt := (not_le.mp hl).trans_le hij
    have he : TateDisk.evalZero (m (p*(k+1)) l j) = 0 := by
      change (m (p*(k+1))).map TateDisk.evalZero l j = 0
      rw [hc, Matrix.smul_apply, hz.zero (ne_of_apply_ne wt9 hlt.ne) hlt.le, smul_zero]
    rw [he, mul_zero]

private theorem quotient_term (a b : ℂ_[p]) (m : ℕ → Matrix I9 I9 (TateDisk p (rc p))) (k : ℕ) :
    (quotient (R := TateDisk p (rc p))) * term a b m (k+1) = 0 := by
  obtain ⟨H, hH⟩ := C9_succ_factor a b k
  let f := (jfrob p).toRingHom
  have he : (C9 a b (k+1)).map f = N9 * H.map f := by
    rw [hH, Matrix.map_mul, N9_map]
  change (quotient (R := TateDisk p (rc p))) * ((C9 a b (k+1)).map f * m _) = 0
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, quotient_N9, Matrix.zero_mul, Matrix.zero_mul]

theorem graded_and_quotient (a b : ℂ_[p])
    (hm0 : m 0 = Z.map (algebraMap ℂ_[p] (TateDisk p (rc p))))
    (hm : ∀ n, ∃ c : ℂ_[p], (m n).map TateDisk.evalZero = c • Z)
    (hz : Graded wt9 (p : ℂ_[p]) Z)
    (hA : ∀ i j, HasSum (fun k => ((C9 a b k).map
       (TateDisk.frob (r := rc p) p (Fact.out : p.Prime).pos) * m (p*k)) i j) (A i j)) :
    Graded wt9 (p : ℂ_[p]) (A.map TateDisk.evalZero) ∧
      (quotient (R := TateDisk p (rc p))) * A = (quotient (R := TateDisk p (rc p))) * Z.map (algebraMap ℂ_[p] (TateDisk p (rc p))) := by
  change ∀ i j, HasSum (fun k => term a b m k i j) (A i j) at hA
  constructor
  · intro i j hij
    have h := (hA i j).map TateDisk.evalZero (continuous_zero_eval _)
    have ht : HasSum (fun k => TateDisk.evalZero (term a b m k i j))
        (TateDisk.evalZero (term a b m 0 i j)) := by
      refine hasSum_single 0 ?_
      rintro (_ | k) hk
      · exact (hk rfl).elim
      exact term_grade a b hm hz k hij
    rw [Matrix.map_apply, h.unique ht, term_zero, hm0, Matrix.map_apply,
      AlgHom.commutes]
    exact hz i j hij
  · ext i j
    have hs : HasSum (fun k => ((quotient (R := TateDisk p (rc p))) * term a b m k) i j) (((quotient (R := TateDisk p (rc p))) * A) i j) := by
      simp only [Matrix.mul_apply]
      exact hasSum_sum (fun l _ => (hA l j).mul_left _)
    have ht : HasSum (fun k => ((quotient (R := TateDisk p (rc p))) * term a b m k) i j) (((quotient (R := TateDisk p (rc p))) * term a b m 0) i j) := by
      refine hasSum_single 0 ?_
      rintro (_ | k) hk
      · exact (hk rfl).elim
      rw [quotient_term, Matrix.zero_apply]
    rw [hs.unique ht, term_zero, hm0]

end Dwork.Birch.JDisk
