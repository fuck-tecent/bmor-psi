import Conjectures.Goldbach.Ogp01Maass.Part1Core

open Finset ComplexConjugate
namespace MaassReduction

lemma abel_linear (A : ℕ → ℂ) (M : ℕ) :
    ∑ m ∈ Icc 1 M, (m : ℂ) * A m =
    (M:ℂ) * (∑ m ∈ Icc 1 M, A m) - ∑ j ∈ range M, ∑ m ∈ Icc 1 j, A m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega), sum_range_succ]
    push_cast
    ring

lemma abel_linear_norm (A : ℕ → ℂ) (M : ℕ) (U : ℝ)
    (h : ∀ j ≤ M, ‖∑ m ∈ Icc 1 j, A m‖ ≤ U) :
    ‖∑ m ∈ Icc 1 M, (m:ℂ) * A m‖ ≤ 2 * M * U := by
  rw [abel_linear]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h M le_rfl) (Nat.cast_nonneg M))
    ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ U (fun j hj =>
      h j (mem_range.mp hj).le)))).trans_eq ?_
  rw [nsmul_eq_mul, card_range]
  ring

lemma offdiag_linear_bound (Q : Finset ℕ) (M : ℕ) (R : ℕ → ℕ → ℂ) {U : ℝ}
    (hU : 0 ≤ U)
    (h : ∀ p ∈ Q, ∀ r ∈ Q, p ≠ r → ∀ j ≤ M,
      ‖∑ m ∈ Icc 1 j, R p m * conj (R r m)‖ ≤ U) :
    offdiag Q M R ≤ (Q.card:ℝ)^2 * (2 * M * U) := by
  let V := 2 * (M:ℝ) * U
  have hv : 0 ≤ V := by unfold V; positivity
  unfold offdiag
  calc
    _ ≤ ∑ _p ∈ Q, ∑ _r ∈ Q, V := by
      refine sum_le_sum fun p hp => ?_
      refine le_trans (b := ∑ _r ∈ Q.erase p, V) (sum_le_sum ?_)
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hv))
      intro r hr
      obtain ⟨hne,hr⟩ := mem_erase.mp hr
      simpa only [corr, V, mul_assoc] using
        abel_linear_norm (fun m => R p m * conj (R r m)) M U (h p hp r hr hne.symm)
    _ = _ := by simp only [sum_const, nsmul_eq_mul,V]; ring

theorem pairs_bound {X : ℝ} {Q : Finset ℕ} {R : ℕ → ℕ → ℂ} (hx : 0 < X)
    (hq : ∀ p ∈ Q, 0 < p ∧ (p:ℝ) ≤ ceilingZ X) (hs : Sharp X Q R) :
    offdiag Q ⌊2*X⌋₊ R ≤ 2 * X^2 / (ceilingZ X)^2 := by
  have hz : 0 < ceilingZ X := Real.exp_pos _
  have hc : (Q.card:ℝ) ≤ ceilingZ X := by
    have hsub : Q ⊆ Icc 1 ⌊ceilingZ X⌋₊ :=
      fun p hp => mem_Icc.mpr ⟨(hq p hp).1,Nat.le_floor (hq p hp).2⟩
    have hd := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hd
    exact (Nat.cast_le.mpr hd).trans (Nat.floor_le hz.le)
  refine (offdiag_linear_bound Q ⌊2*X⌋₊ R
    (by positivity : 0 ≤ X / (2 * (ceilingZ X)^4))
    (fun p hp r hr hne => hs p hp r (mem_erase.mpr ⟨hne.symm,hr⟩))).trans ?_
  calc
    _ ≤ (ceilingZ X)^2 * (2 * (2 * X) * (X / (2 * (ceilingZ X)^4))) := by
      have hm := Nat.floor_le (by positivity : 0 ≤ 2 * X)
      gcongr
    _ = _ := by field_simp

noncomputable def convolution (I : Finset ℕ) (a : ℕ → ℂ) (h : ℤ) (p r k : ℕ) : ℂ :=
  ∑ uv ∈ (I ×ˢ I).filter (fun uv => 0 < (uv.1:ℤ) + h ∧ (uv.1:ℤ) + h ≤ (p:ℤ) * k ∧
    0 < (uv.2:ℤ) + h ∧ (r:ℤ) * uv.1 - (p:ℤ) * uv.2 = ((p:ℤ)-r)*h),
    a uv.1 * conj (a uv.2)

lemma support_of_shift {I : Finset ℕ} {h : ℤ} {p m : ℕ}
    (ht : p*m ∈ support I h) :
    ((p:ℤ)*m-h).toNat ∈ I ∧ 0 < (p:ℤ)*m ∧
      (((p:ℤ)*m-h).toNat:ℤ)+h = (p:ℤ)*m := by
  obtain ⟨n,hn,he⟩ := mem_image.mp ht
  obtain ⟨hi,hpos⟩ := mem_filter.mp hn
  have hc : (n:ℤ) + h = (p:ℤ)*m := by
    rw [← Nat.cast_mul, ← he, Int.toNat_of_nonneg hpos.le]
  rw [← hc,add_sub_cancel_right,Int.toNat_natCast]
  exact ⟨hi,hpos,rfl⟩

set_option maxHeartbeats 800000 in
lemma pair_eq_convolution (I : Finset ℕ) (a : ℕ → ℂ) (h : ℤ) {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (k : ℕ) :
    (∑ m ∈ Icc 1 k, row (support I h) (shifted a h) p m *
      conj (row (support I h) (shifted a h) r m)) = convolution I a h p r k := by
  let S := (Icc 1 k).filter fun m => p*m ∈ support I h ∧ r*m ∈ support I h
  have hsub : S ⊆ Icc 1 k := filter_subset _ _
  rw [← sum_subset hsub]
  · unfold convolution
    have hv := Conjectures.Goldbach.Ms01RamareMarkedReplacementAndShiftedBijection.2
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
      simp [row,hu,hv',shifted]
  · intro m hm hout
    by_cases hu : p*m ∈ support I h
    · have hv : r*m ∉ support I h := fun hr' => hout (mem_filter.mpr ⟨hm,hu,hr'⟩)
      simp [row,hv]
    · simp [row,hu]

end MaassReduction
