import Conjectures.BenGreen.PyjamaDouble.Part000

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)












namespace OMA.Port25

open Complex Set Pointwise


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def InStripe (ε : ℝ) (u z : ℂ) : Prop :=
  ∃ k : ℤ, |(u * z).re - k| < ε

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma exp_neg_arg_mul_self {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.exp (((-Complex.arg u : ℝ) : ℂ) * I) * u = 1 := by
  have h := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at h
  have h0 : ((-Complex.arg u : ℝ) : ℂ) * I + Complex.arg u * I = 0 := by
    push_cast
    ring
  calc Complex.exp (((-Complex.arg u : ℝ) : ℂ) * I) * u
      = Complex.exp (((-Complex.arg u : ℝ) : ℂ) * I) * Complex.exp (Complex.arg u * I) := by
        rw [h]
    _ = 1 := by rw [← Complex.exp_add, h0, Complex.exp_zero]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem minCopies_le_of_cover {ε : ℝ} (Ω : Finset ℂ) (hunit : ∀ u ∈ Ω, ‖u‖ = 1)
    (hcov : ∀ z : ℂ, ∃ u ∈ Ω, InStripe ε u z) : minCopies ε ≤ Ω.card := by
  classical
  set Θ : Finset ℝ := Ω.image (fun u => -Complex.arg u) with hΘ
  have hmem : Θ.card ∈ coveringCopies ε := by
    refine ⟨Θ, rfl, ?_⟩
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨u, hu, k, hk⟩ := hcov z
    refine ⟨-Complex.arg u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
    rw [Set.mem_smul_set]
    refine ⟨u * z, ⟨k, hk.le⟩, ?_⟩
    rw [smul_eq_mul, ← mul_assoc, exp_neg_arg_mul_self (hunit u hu), one_mul]
  calc minCopies ε ≤ Θ.card := Nat.sInf_le hmem
    _ ≤ Ω.card := Finset.card_image_le

end OMA.Port25
