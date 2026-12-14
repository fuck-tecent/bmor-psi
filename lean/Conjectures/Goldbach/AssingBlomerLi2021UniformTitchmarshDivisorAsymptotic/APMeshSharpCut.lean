import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshCore

/-! The cutoff is supported inside the requested block. Its deviation from
one can occur only in the two closed strips next to the endpoints. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh.Sharp

def taper (S : ℝ) (Q N q : ℕ) : ℝ :=
  Complete.cut S ((N:ℝ)/Q) ((q:ℝ)/Q)

def restricted (x c y : ℕ) (a : ℤ) (q : ℕ) : ℝ :=
  ∑ t ∈ piece (cop a c) y x, ArithmeticFunction.vonMangoldt t * ker (Z x) a q t

variable {x Q N y c b : ℕ} {a : ℤ}

private theorem strip_count {s : Finset ℕ} {S : ℝ} (hs : s ⊆ Icc Q N)
    (hq : 0 < Q) (hS : 0 < S) (hqS : S ≤ Q) :
    ((s.filter (fun q => taper S Q N q ≠ 1)).card : ℝ) ≤ 4 * ((Q:ℝ) / S) := by
  let k := ⌊(Q:ℝ) / S⌋₊
  have hq' : (0 : ℝ) < Q := by exact_mod_cast hq
  have hs' : s.filter (fun q => taper S Q N q ≠ 1) ⊆ Icc Q (Q+k) ∪ Icc (N-k) N := by
    intro q hqf
    obtain ⟨hm, hn⟩ := mem_filter.mp hqf
    obtain ⟨ha, hb⟩ := mem_Icc.mp (hs hm)
    rw [mem_union, mem_Icc, mem_Icc]
    by_contra! hf
    have h1 : (Q:ℝ) + k + 1 ≤ q := by exact_mod_cast (show Q+k+1 ≤ q by omega)
    have h2 : (q:ℝ) + k + 1 ≤ N := by exact_mod_cast (show q+k+1 ≤ N by omega)
    have hk : (Q:ℝ) / S < k + 1 := Nat.lt_floor_add_one _
    apply hn
    apply Complete.cut_one hS
    · rw [le_div_iff₀ hq', add_mul, one_mul, div_mul_eq_mul_div, one_mul]
      linarith only [hk, h1]
    · rw [le_sub_iff_add_le, le_div_iff₀ hq', add_mul, div_mul_cancel₀ _ hq'.ne',
        div_mul_eq_mul_div, one_mul]
      linarith only [hk, h2]
  have hk : (k:ℝ) ≤ (Q:ℝ)/S := Nat.floor_le (by positivity)
  have h1 : 1 ≤ (Q:ℝ)/S := (one_le_div hS).mpr hqS
  have hcard : (s.filter (fun q => taper S Q N q ≠ 1)).card ≤ 2 * (k + 1) := by
    apply (card_le_card hs').trans
    apply (card_union_le _ _).trans
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  exact (Nat.cast_le.mpr hcard).trans (by push_cast; linarith only [hk,h1])

theorem cutoff_error {s : Finset ℕ} {S B : ℝ} {F : ℕ → ℝ} (hs : s ⊆ Icc Q N)
    (hq : 0 < Q) (hS : 0 < S) (hqS : S ≤ Q) (hB : 0 ≤ B)
    (hf : ∀ q ∈ s, |F q| ≤ B) :
    |(∑ q ∈ s, F q) - ∑ q ∈ s, taper S Q N q * F q| ≤ 4 * ((Q:ℝ) / S) * B := by
  let t := s.filter (fun q => taper S Q N q ≠ 1)
  have hsub : t ⊆ s := filter_subset _ _
  rw [← sum_sub_distrib]
  have he : (∑ q ∈ t, (F q - taper S Q N q * F q)) =
      ∑ q ∈ s, (F q - taper S Q N q * F q) := by
    apply sum_subset hsub
    intro q hm hn
    have : taper S Q N q = 1 := by_contra fun h => hn (mem_filter.mpr ⟨hm,h⟩)
    rw [this, one_mul, sub_self]
  rw [← he]
  calc
    _ ≤ ∑ q ∈ t, |F q - taper S Q N q * F q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ t, B := by
      apply sum_le_sum
      intro q hq'
      have ht : taper S Q N q ∈ Set.Icc 0 1 := Complete.cut_bound _ _ _
      rw [← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1)).trans (hf q (hsub hq'))
    _ = (t.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (strip_count hs hq hS hqS) hB

theorem tapered (hQ : 0 < Q) (hN : N ≤ 2*Q) (hl : 0 < L x) (hy : y ≤ x)
    (h : MangoldtPay x (cop a c) (kernel x Q c b a ((N:ℝ)/Q))) :
    |∑ q ∈ mods a c b Q N, taper (L x ^ 10000) Q N q * restricted x c y a q| ≤
      (x:ℝ) / L x ^ 250 := by
  have hs : mods a c b Q N ⊆ mods a c b Q (2*Q) := by
    intro q hq
    obtain ⟨hm,hc⟩ := mem_filter.mp hq
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂.trans hN⟩,hc⟩
  have he : (∑ q ∈ mods a c b Q N, taper (L x ^ 10000) Q N q * restricted x c y a q) =
      ∑ t ∈ piece (cop a c) y x, ArithmeticFunction.vonMangoldt t *
        kernel x Q c b a ((N:ℝ)/Q) t := by
    rw [sum_subset hs]
    · simp only [restricted, kernel, taper, Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_congr rfl fun q _ => ?_
      ring
    · intro q hm hn
      have hz : taper (L x ^ 10000) Q N q = 0 := by
        by_contra hz
        have hu := (Complete.cut_mem (S := L x ^ 10000) (r := (N:ℝ)/Q)
          (x := (q:ℝ)/Q) (by positivity) hz).2
        have hqn : q < N := Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right
          (by positivity : (0:ℝ) < Q)).mp hu)
        obtain ⟨hi,hc⟩ := mem_filter.mp hm
        exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hqn.le⟩,hc⟩)
      rw [hz, zero_mul]
  rw [he]
  exact h y hy

end TDAP.Mesh.Sharp
end
