import Conjectures.Legendre.SplitPrimeMassManySquareWindows.Sifting

noncomputable section
namespace ModFiveSieve
open Finset Real

lemma squares (u : ℕ) :
    (∑ k ∈ Icc 1 u, 1/(k:ℝ)^2) ≤ 2 - 2/((u:ℝ)+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have he : Icc 1 (u+1) = insert (u+1) (Icc 1 u) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [he,sum_insert (by simp)]
    push_cast
    have hh : 1/((u:ℝ)+1)^2 ≤ 2/(u+1:ℝ) - 2/(u+1+1:ℝ) := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) u]
    linarith

lemma harmonicBound {u : ℕ} (hu : 1 ≤ u) : log u ≤ 2 * total (sieve u) u := by
  choose k d he hs using (fun n : ℕ => exists_sq_mul_squarefree n)
  let f := fun n => (k n,d n)
  have hsub : (Icc 1 u).image f ⊆ (Icc 1 u) ×ˢ D u := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    obtain ⟨hn,hnu⟩ := mem_Icc.mp hn
    have hk : k n ∣ n := ⟨k n * d n,by rw [← mul_assoc,← sq,he]⟩
    have hd : d n ∣ n := ⟨k n ^ 2, (he n).symm.trans (mul_comm _ _)⟩
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hk hn,(Nat.le_of_dvd hn hk).trans hnu⟩,
      memD (hs n) ((Nat.le_of_dvd hn hd).trans hnu)⟩
  have hi : Set.InjOn f ↑(Icc 1 u) := by
    intro a _ b _ h
    have h1 : k a = k b := congrArg Prod.fst h
    have h2 : d a = d b := congrArg Prod.snd h
    exact (he a).symm.trans (by rw [h1,h2,he])
  let w := fun a : ℕ × ℕ => (1/(a.1:ℝ)^2) * (sieve u).selbergTerms a.2
  have hl : log u ≤ ∑ i ∈ Icc 1 u, (i:ℝ)⁻¹ := by
    have hh := log_add_one_le_harmonic u
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    exact le_trans (log_le_log (by exact_mod_cast (show 0 < u from hu)) (by linarith)) hh
  refine hl.trans ?_
  calc
    _ ≤ ∑ a ∈ (Icc 1 u) ×ˢ D u, w a := by
      refine sum_le_sum_of_injOn f hi hsub ?_ ?_
      · intro i h
        have hmem : d i ∈ D u := (mem_product.mp (hsub (mem_image_of_mem f h))).2
        change (i:ℝ)⁻¹ ≤ (1/(k i:ℝ)^2)*(sieve u).selbergTerms (d i)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (termBound hmem) (by positivity))
        conv_lhs => rw [← he i]
        rw [Nat.cast_mul,Nat.cast_pow,mul_inv,one_div]
      · intro a ha _
        exact mul_nonneg (by positivity) (wpos (mem_product.mp ha).2).le
    _ = (∑ k ∈ Icc 1 u, 1/(k:ℝ)^2)*total (sieve u) u := by
      rw [sum_product,sum_mul]
      exact sum_congr rfl fun i _ => (mul_sum (D u) (sieve u).selbergTerms (1/(i:ℝ)^2)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((squares u).trans
      (sub_le_self _ (by positivity))) (gpos _ hu).le

end ModFiveSieve
