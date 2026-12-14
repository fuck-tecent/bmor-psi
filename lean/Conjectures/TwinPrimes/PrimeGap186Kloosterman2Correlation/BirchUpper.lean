import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Family
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchMoment
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchRoots
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchUpper.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Extracting the pointwise Birch bound from the moments of a rank-six family.

The power-sum argument is adapted from Google DeepMind formal-papers, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DeligneProof.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section
namespace Dwork.Birch
variable {p : ℕ} [Fact p.Prime]

/-- At the parameter 1 the iterated Frobenius traces are ordinary power traces. -/
lemma Family.power_trace {a b : (ZMod p)ˣ} (H : Family p a b) (r : ℕ) (hr : 1 ≤ r) :
    Matrix.trace ((H.M.map (TateDisk.eval (1 : ℂ_[p])
      ((norm_one (α := ℂ_[p])).le.trans (rc_gt p).le))) ^ r) =
      -CAt p r a b 1 (dworkTheta p 1) dworkTheta_one_pow_p := by
  have h0 : ‖(1 : ℂ_[p])‖ ≤ 1 := norm_one.le
  have hpow : ∀ m : ℕ, frobMatIter (rc_gt p) p H.M m 1 h0 =
      (H.M.map (TateDisk.eval (1 : ℂ_[p]) (h0.trans (rc_gt p).le))) ^ m := by
    intro m
    induction m with
    | zero => rw [frobMatIter_zero, pow_zero]
    | succ m ih =>
      rw [frobMatIter_succ, ih, pow_succ']
      simp only [one_pow]
  have htrace := H.htrace r hr 1
  change Matrix.trace (frobMatIter (rc_gt p) p H.M r (teichLift p 1) _) = _ at htrace
  have hzpow (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (h : z = 1) :
      frobMatIter (rc_gt p) p H.M r z hz =
      (H.M.map (TateDisk.eval (1 : ℂ_[p]) (h0.trans (rc_gt p).le))) ^ r := by
    subst z
    exact hpow r
  exact (congrArg Matrix.trace
    (hzpow (teichLift p 1) (norm_teichLift_le_one _) teichLift_one)).symm.trans htrace

private lemma norm_le_weight {z : ℂ} {P : ℝ} (hP : 0 < P)
    (hpow : ∀ k : ℕ, 1 ≤ k → ‖z‖ ^ (2*k) ≤ P ^ (5*k + 1)) :
    ‖z‖ ≤ P ^ (5/2 : ℝ) := by
  by_contra! hgt
  let u := ‖z‖ / P ^ (5/2 : ℝ)
  have hδ : 0 < u-1 := sub_pos.mpr ((one_lt_div (Real.rpow_pos_of_pos hP _)).mpr hgt)
  obtain ⟨k,hk⟩ := exists_nat_gt (P / (u - 1))
  have hBk : (P ^ (5/2 : ℝ)) ^ (2 * (k+1)) = P ^ (5 * (k+1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, ← Real.rpow_natCast P]
    congr 1
    push_cast
    ring
  have huk : u ^ (2 * (k+1)) ≤ P := by
    unfold u
    rw [div_pow, hBk, div_le_iff₀ (pow_pos hP _), ← pow_succ']
    exact hpow (k+1) (Nat.succ_pos k)
  have hbern : 1 + ((2 * (k+1) : ℕ) : ℝ) * (u-1) ≤ u ^ (2 * (k+1)) := by
    simpa only [add_sub_cancel] using
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ u-1) (2 * (k+1))
  have hkq : P < (k : ℝ) * (u-1) := (div_lt_iff₀ hδ).mp hk
  push_cast at hbern
  nlinarith

theorem norm_centered_of_moments (a b : (ZMod p)ˣ) (H : Family p a b)
    (hM : ∀ k : ℕ, 1 ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∀ r : ℕ, 1 ≤ r →
      (MM p a b k r : ℝ) ≤ C * ((r + 1 : ℝ) ^ (e + 1)) * ((p : ℝ) ^ (5 * k + 1)) ^ r) :
    ‖B ZMod.stdAddChar a b + 1 + (p : ℂ) + (p : ℂ) ^ 2‖ ≤
      6 * (p : ℝ) ^ (5/2 : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨α, hα⟩ := exists_complex_roots_of_padic_matrix_trace a b
    (dworkTheta_one_pow_p (p := p)) (dworkTheta_one_ne_one (p := p))
    (expTwoPiI_pow hp.ne_zero) (expTwoPiI_ne_one hp.one_lt) _ (H.power_trace)
  have hle : ∀ j : Fin 6, ‖α j‖ ≤ (p : ℝ) ^ (5/2 : ℝ) := by
    intro j
    apply norm_le_weight hp'
    intro k hk
    obtain ⟨C, hC, e, hM_bound⟩ := hM k hk
    let β : (Fin (2*k) → Fin 6) → ℂ := fun f => ∏ i, α (f i)
    have hβ : ∀ m : ℕ, 1 ≤ m → ‖∑ f, β f ^ m‖ ≤ (MM p a b k m : ℝ) := by
      intro m hm
      have heq : (∑ f, β f ^ m) = (∑ i, α i ^ m) ^ (2*k) := by
        simp only [β, ← Finset.prod_pow]
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (Fintype.prod_sum (fun (_ : Fin (2*k)) (i : Fin 6) => α i ^ m)).symm
      rw [heq, hα m hm, norm_pow, norm_neg]
      exact norm_CAt_pow_le_MM (expTwoPiI_pow hp.ne_zero) (expTwoPiI_ne_one hp.one_lt) hm 1
    have hh := norm_le_of_sum_pow_le β (pow_pos hp' (5*k+1)) hC (e+1)
      (fun m hm => (hβ m hm).trans (hM_bound m hm)) (fun _ => j)
    simpa only [β, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow] using hh
  have h := hα 1 le_rfl
  simp only [pow_one, CAt_one_eq_std] at h
  rw [← norm_neg, ← h]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hle i).trans_eq (by simp))

end Dwork.Birch
