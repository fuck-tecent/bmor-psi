import Conjectures.Goldbach.Ogp01Maass.EdgePair

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace MaassReduction.Edge

def tapered (X : ℝ) (l u : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (taper l u (width X) n : ℂ) * a n

lemma taper_support {l u n d : ℕ} (hn : n ∉ Icc l u) : taper l u d n = 0 := by
  by_cases h : l ≤ n
  · have h' : (u:ℝ) ≤ n := Nat.cast_le.mpr (le_of_not_ge fun he => hn (mem_Icc.mpr ⟨h,he⟩))
    rw [taper,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (Nat.cast_nonneg d)),mul_zero]
  · have h' : (n:ℝ) ≤ l := Nat.cast_le.mpr (le_of_not_ge h)
    rw [taper,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (Nat.cast_nonneg d)),zero_mul]

lemma taper_range (l u d n : ℕ) : taper l u d n ∈ Set.Icc (0:ℝ) 1 := by
  unfold taper
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

lemma tapered_le (X : ℝ) (l u : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    ‖tapered X l u a n‖ ≤ ‖a n‖ := by
  rw [tapered,norm_mul,Complex.norm_real,Real.norm_of_nonneg (taper_range _ _ _ _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (taper_range _ _ _ _).2

variable {l u p r : ℕ} {X : ℝ} {h : ℤ}

lemma restrict_line (hx : 0 < X) (hl : 1 ≤ l) (hu : (u:ℝ) ≤ X) (hh : |(h:ℝ)| ≤ X)
    (hp : p.Prime) (hpos : 0 < (l:ℤ)+h) (a : ℕ → ℂ) :
    ∑ uv ∈ fullLine X p r (((p:ℤ)-r)*h), factor X l u h uv * (a uv.1 * conj (a uv.2)) =
    ∑ uv ∈ linePairs (Icc l u) h p r ⌊2*X⌋₊, factor X l u h uv * (a uv.1 * conj (a uv.2)) := by
  have hsub : Icc l u ⊆ Icc 1 ⌊2*X⌋₊ := Icc_subset_Icc hl (Nat.le_floor (by linarith))
  have hpk : (u:ℤ)+h ≤ (p:ℤ)*⌊2*X⌋₊ := by
    have hn : 0 ≤ (⌊2*X⌋₊:ℤ) := by positivity
    refine le_trans ?_ (le_mul_of_one_le_left hn (by exact_mod_cast hp.one_le))
    have ht : ((u:ℤ)+h).toNat ≤ ⌊2*X⌋₊ := by
      apply Nat.le_floor
      by_cases hs : 0 ≤ (u:ℤ)+h
      · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hs,Int.cast_add,Int.cast_natCast]
        linarith [le_abs_self (h:ℝ)]
      · rw [Int.toNat_of_nonpos (le_of_not_ge hs)]
        simp; positivity
    omega
  symm
  apply sum_subset
  · intro uv huv
    obtain ⟨huv,_,_,_,he⟩ := mem_filter.mp huv
    exact mem_filter.mpr ⟨product_subset_product hsub hsub huv,he⟩
  · intro uv huv hout
    have he := (mem_filter.mp huv).2
    by_cases h₁ : uv.1 ∈ Icc l u
    · have h₂ : uv.2 ∉ Icc l u := by
        intro h₂
        apply hout
        obtain ⟨h₁',h₁''⟩ := mem_Icc.mp h₁
        have h₂' := (mem_Icc.mp h₂).1
        exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,by omega,by omega,by omega,he⟩
      simp [factor,taper_support h₂]
    · simp [factor,taper_support h₁]

set_option maxHeartbeats 800000 in
lemma corr_eq (hx : 0 < X) (hl : 1 ≤ l) (hu : (u:ℝ) ≤ X) (hh : |(h:ℝ)| ≤ X)
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hpos : 0 < (l:ℤ)+h) (a : ℕ → ℂ) :
    corr ⌊2*X⌋₊ (row (support (Icc l u) h) (shifted (tapered X l u a) h)) p r =
    ((X:ℂ)/p) * ∑ uv ∈ fullLine X p r (((p:ℤ)-r)*h),
      factor X l u h uv * (a uv.1 * conj (a uv.2)) := by
  rw [restrict_line hx hl hu hh hp hpos, mul_sum, corr]
  let k := ⌊2*X⌋₊
  let S := (Icc 1 k).filter fun m => p*m ∈ support (Icc l u) h ∧ r*m ∈ support (Icc l u) h
  have hsub : S ⊆ Icc 1 k := filter_subset _ _
  rw [← sum_subset hsub]
  · have hv := Conjectures.Goldbach.Ms01RamareMarkedReplacementAndShiftedBijection.2
      p r h
    have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
    refine sum_bij (fun m _ => (((p:ℤ)*m-h).toNat, ((r:ℤ)*m-h).toNat)) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm,hu,hv'⟩ := mem_filter.mp hm
      obtain ⟨hui,hup,hue⟩ := support_of_shift hu
      obtain ⟨hvi,hvp,hve⟩ := support_of_shift hv'
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hui,hvi⟩, ?_⟩
      dsimp only
      rw [hue,hve]
      exact ⟨hup,mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (mem_Icc.mp hm).2) hp0.le,hvp,
        (hv _ _ hp hr hne).mpr ⟨m,hue,hve⟩⟩
    · intro m hm n hn he
      have um := (support_of_shift (mem_filter.mp hm).2.1).2.2
      have un := (support_of_shift (mem_filter.mp hn).2.1).2.2
      have he' := congrArg Prod.fst he
      dsimp only at he'
      rw [he',un] at um
      exact Int.ofNat_inj.mp (mul_left_cancel₀ hp0.ne' um.symm)
    · rintro ⟨u,v⟩ hpair
      obtain ⟨hmem,hu,hk,hv',he⟩ := mem_filter.mp hpair
      obtain ⟨hui,hvi⟩ := mem_product.mp hmem
      dsimp only at *
      obtain ⟨m,hum,hvm⟩ := (hv _ _ hp hr hne).mp he
      rw [hum] at hu hk
      have hmp : 0 < m := pos_of_mul_pos_right hu hp0.le
      have hmk := (mul_le_mul_iff_right₀ hp0).mp hk
      refine ⟨m.toNat, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        mem_image.mpr ⟨u,mem_filter.mpr ⟨hui,by omega⟩,?_⟩,
        mem_image.mpr ⟨v,mem_filter.mpr ⟨hvi,hv'⟩,?_⟩⟩,?_⟩
      · rw [hum,Int.toNat_mul (Int.natCast_nonneg p) hmp.le, Int.toNat_natCast]
      · rw [hvm,Int.toNat_mul (Int.natCast_nonneg r) hmp.le, Int.toNat_natCast]
      · rw [Int.toNat_of_nonneg hmp.le, ← hum, ← hvm, add_sub_cancel_right, add_sub_cancel_right, Int.toNat_natCast, Int.toNat_natCast]
    · intro m hm
      obtain ⟨_,hu,hv'⟩ := mem_filter.mp hm
      have e := (support_of_shift hu).2.2
      have ec : (↑(((p:ℤ)*m-h).toNat):ℂ) + h = (p:ℂ)*m := by exact_mod_cast e
      have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hx' : (X:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      simp only [row,hu,hv',ite_true,shifted,Nat.cast_mul,tapered,factor,Complex.ofReal_mul,
        Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_intCast,
        map_mul,Complex.conj_ofReal,ec]
      field_simp
  · intro m hm hout
    by_cases hu : p*m ∈ support (Icc l u) h
    · have hv : r*m ∉ support (Icc l u) h := fun hr' => hout (mem_filter.mpr ⟨hm,hu,hr'⟩)
      simp [row,hv]
    · simp [row,hu]


end MaassReduction.Edge
end
