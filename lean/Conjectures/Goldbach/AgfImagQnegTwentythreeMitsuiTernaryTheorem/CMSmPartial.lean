import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMLatticeDefs

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

theorem qDirSum_idealOne (K : Type) [Field K] [NumberField K] (N : ℕ) :
    qDirSum (idealOne K) N = ((idealBall K N).card : ℂ) := by
  unfold qDirSum
  calc
    _ = ∑ _ ∈ idealBall K N, (1 : ℂ) :=
      Finset.sum_congr rfl fun _ h => idealOne_apply (mem_idealBall.mp h).1
    _ = _ := by simp

private theorem tri_mul_eq_card {n N : ℕ} (hn : n ≤ N) :
    (N : ℂ) * (tri N n : ℂ) = (((Finset.range N).filter fun k => n ≤ k).card : ℂ) := by
  have he : ((Finset.range N).filter fun k => n ≤ k) = Finset.Ico n N := by
    ext k
    simp [and_comm]
  rw [he, Nat.card_Ico, Nat.cast_sub hn, tri_of_le hn]
  by_cases hN : N = 0
  · have h := Nat.eq_zero_of_le_zero (hn.trans_eq hN)
    simp [hN, h]
  · push_cast
    field_simp

theorem sm_partial (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    (N : ℂ) * smCount ξ N = ∑ n ∈ Finset.range N, qDirSum ξ n := by
  have hf (n : ℕ) (hn : n ∈ Finset.range N) :
      qDirSum ξ n = ∑ I ∈ idealBall K N, if Ideal.absNorm I ≤ n then ξ I else 0 := by
    have hi : (idealBall K N).filter (fun I => Ideal.absNorm I ≤ n) = idealBall K n := by
      ext I
      simp only [Finset.mem_filter, mem_idealBall]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (Finset.mem_range.mp hn).le⟩, h.2⟩⟩
    rw [← Finset.sum_filter, hi, qDirSum]
  rw [Finset.sum_congr rfl hf, Finset.sum_comm, smCount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← mul_assoc, tri_mul_eq_card (mem_idealBall.mp hI).2, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

theorem smRatio_eq_partial (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    smRatio ξ N = (∑ n ∈ Finset.range N, qDirSum ξ n) / (N : ℂ) ^ 2 := by
  rw [smRatio, ← sm_partial]
  by_cases hN : N = 0
  · simp [hN]
  · field_simp

end CMGold
end
