import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailLarge
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailMedium

/- Combine all three lengths before removing the higher prime powers.
The large range is supplied by the elementary Selberg and Vaughan bounds. -/

namespace KmsFkm

theorem tail_bound {η : ℝ} (hη : 0 < η) (he : η < (1 : ℝ) / 48) :
    mangRange (fun p Y => p < Y) η := by
  obtain ⟨C, hc, h⟩ := combine_mang (Medium.mang_medium hη he) (Elementary.mang_large he)
  refine ⟨C, hc, ?_⟩
  intro p _ hp Y hY hpy a ha
  apply h p hp Y hY _ a ha
  rcases le_total (Y : ℝ) ((p : ℝ) ^ (17 / 16 : ℝ)) with hl | hr
  · exact Or.inl ⟨hpy, hl⟩
  · exact Or.inr hr

set_option maxHeartbeats 750000 in
theorem primes :
letI := Classical.propDecidable;
(∀ (η : ℝ), 0 < η → η < (1 : ℝ) / 48 →
  ∃ C_fkm : ℝ, 0 < C_fkm ∧
    ∀ (p : ℕ), p.Prime →
      ∀ (X : ℝ), 2 ≤ X →
        ∀ (n : ℤ), Nat.Coprime (Int.natAbs n) p →
          (let Kl₂ : ℤ → ℂ := fun u =>
             ((-1 : ℂ) / ((Real.sqrt (p : ℝ)) : ℂ)) *
             ∑ x ∈ Finset.Icc 1 (p - 1),
               ∑ y ∈ (Finset.Icc 1 (p - 1)).filter
                 (fun y : ℕ => ((p : ℤ) ∣ ((x : ℤ) * (y : ℤ) - u))),
                 Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                   (((x + y : ℕ) : ℂ) / (p : ℂ)));
           ‖∑ r ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun r : ℕ => r.Prime ∧ (r : ℝ) < X),
             Kl₂ (n * (r : ℤ)) * ((Real.log (r : ℝ)) : ℂ)‖ ≤
           C_fkm * X * ((1 + (p : ℝ) / X) ^ ((1 : ℝ) / 12)) * ((p : ℝ) ^ (-η)))) := by
  intro η hη he
  obtain ⟨C, hc, hs⟩ := primes_of_tail hη he (tail_bound hη he)
  refine ⟨C, hc, ?_⟩
  intro p hp X hX a ha
  have H := hs p hp X hX a ha
  unfold primeSum doubleKl at H
  dsimp only
  refine le_trans (le_of_eq ?_) H
  apply congrArg norm
  refine Finset.sum_congr ?_ (fun r _ => ?_)
  · congr 1
  · refine congrArg (fun z : ℂ => ((-1 : ℂ) / (Real.sqrt (p : ℝ) : ℂ) * z) *
        (Real.log (r : ℝ) : ℂ)) ?_
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    congr 1

end KmsFkm
