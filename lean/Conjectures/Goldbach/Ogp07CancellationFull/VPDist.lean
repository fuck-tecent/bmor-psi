import Conjectures.Goldbach.Ogp02GowersShort.Basic
open OGPWindow Finset
open scoped Classical
namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

lemma cost_log {X : ℕ} (hX : 16 ≤ X) {f : ℕ → ℂ} (hf : B f) :
    m₀ X f ≤ 2 * (1 + Real.log X) := by
  have hx : (16:ℝ) ≤ X := by exact_mod_cast hX
  apply (m_trivial hf hx (Real.log_nonneg (by linarith))).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs : primesTo ⌊(X:ℝ)/2⌋₊ ⊆ Icc 1 X :=
    (filter_subset _ _).trans (Icc_subset_Icc (by decide)
      ((Nat.floor_mono (by linarith : (X:ℝ)/2 ≤ X)).trans_eq (Nat.floor_natCast X)))
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)).trans
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    using harmonic_le_one_add_log X

lemma cost_compare {K M X : ℕ} (hM : 16 ≤ M) (hm : M ≤ X) (hx : X ≤ K*M)
    {f : ℕ → ℂ} (hf : B f) : m₀ X f ≤ m₀ M f + 4 * K := by
  have h : (16:ℝ) ≤ M := by exact_mod_cast hM
  have hm' : (M:ℝ) ≤ X := by exact_mod_cast hm
  have hx' : (X:ℝ) ≤ K*(M:ℝ) := by exact_mod_cast hx
  have hp : (0:ℝ) < M := by linarith
  rw [← sub_le_iff_le_add]
  refine le_csInf (costs_nonempty h (Real.log_nonneg (by linarith)) f) ?_
  rintro _ ⟨q,hq,hq',χ,t,ht,rfl⟩
  have h1 : (q:ℝ) ≤ Real.log (2*(X:ℝ)^2) ^ (1/125:ℝ) :=
    hq'.trans (Real.rpow_le_rpow (Real.log_nonneg (by nlinarith))
      (Real.log_le_log (by positivity) (by nlinarith)) (by norm_num))
  rw [sub_le_iff_le_add]
  apply (m_le hf hq h1 χ (ht.trans (Real.log_le_log hp hm'))).trans
  let A := primesTo ⌊(M:ℝ)/2⌋₊
  let D := primesTo ⌊(X:ℝ)/2⌋₊
  have hs : A ⊆ D := filter_subset_filter _ (Icc_subset_Icc le_rfl
    (Nat.floor_mono (by linarith)))
  have hd : (D \ A).card ≤ X := by
    apply (card_le_card sdiff_subset).trans
    have ho : ⌊(X:ℝ)/2⌋₊ ≤ X :=
      (Nat.floor_mono (by linarith : (X:ℝ)/2 ≤ X)).trans_eq (Nat.floor_natCast X)
    apply (card_le_card (filter_subset _ _)).trans
    rw [Nat.card_Icc]
    omega
  rw [← sum_sdiff hs,add_comm]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _p ∈ D \ A, 4 / (M:ℝ) := by
      refine sum_le_sum fun p hp' => ?_
      obtain ⟨hpD,hpA⟩ := mem_sdiff.mp hp'
      obtain ⟨hpI,hprime⟩ := mem_filter.mp hpD
      have hgt : (M:ℝ)/2 < p := by
        by_contra! hle
        exact hpA (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hpI).1,Nat.le_floor hle⟩,hprime⟩)
      apply (penalty_range hf χ t hprime.pos).2.trans
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by linarith) hp]
      linarith
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hp]
      have hcard : ((D \ A).card:ℝ) ≤ X := by exact_mod_cast hd
      nlinarith

end Conjectures.Goldbach.Ogp07.Peluse.Varied
