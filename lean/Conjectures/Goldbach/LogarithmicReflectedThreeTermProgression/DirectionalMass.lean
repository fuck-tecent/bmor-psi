import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalExpand

/-! Offset ranges and the costs of the two invariant factors. -/
noncomputable section
namespace ShortAP.Directional.Scheme
open Finset
open scoped Classical

variable {m a b : ℕ} (p : Scheme m a b)

private theorem small_shift {q c h : ℤ} (hc : |c| ≤ 2) (hh : |h| ≤ q) : |c*h| ≤ 2*q := by
  rw [abs_mul]
  exact mul_le_mul hc hh (abs_nonneg _) (by norm_num)

private theorem shift_gap {q c d h : ℤ} (hc : |c| ≤ 2) (hd : |d| ≤ 2) (hh : |h| ≤ q) :
    |(c-d)*h| ≤ 4*q := by
  rw [sub_mul]
  exact (abs_sub _ _).trans ((add_le_add (small_shift hc hh) (small_shift hd hh)).trans_eq
    (by ring))

private theorem wide_short {v : ℕ} {A : Vec m → Fin v → ℤ} {r : ℤ}
    (ha : LinearShift A r) (hr : |r| ≤ 2) (hA : ∀ l ∈ box m p.q, ∀ i, |A l i| ≤ 10*(p.q:ℤ))
    (l : Vec m) (hl : l ∈ wide m p.q) (i : Fin v) :
    |A l i| ≤ 12*(p.q:ℤ) := by
  obtain ⟨t, ht, hl'⟩ := wide_mem l hl
  have hm := hA (move t l) hl' i
  rw [ha] at hm
  obtain ⟨ht₀,ht₁⟩ := mem_Ico.mp ht
  have ht' : |t| ≤ (p.q:ℤ) := (abs_of_nonneg ht₀).trans_le ht₁.le
  have hs := (abs_sub (A l i + r*t) (r*t)).trans (add_le_add hm (small_shift hr ht'))
  rw [add_sub_cancel_right] at hs
  exact hs.trans_eq (by ring)

private theorem invariant_mass {ι : Type} [Fintype ι] [DecidableEq ι] (A : Vec m → ι → ℤ)
    (l : Vec m) (hc : Fintype.card ι ≤ 16) (hs : ∀ i, |A l i| ≤ 20*(p.q:ℤ)) :
    ∑ x ∈ p.U, weight A p.W p.ν l x ≤ p.C*p.Z := by
  by_cases hi : Function.Injective (A l)
  · have ht := p.mass hc (A l) hs
    rw [card_image_of_injective _ hi, card_univ, Nat.sub_self, pow_zero, mul_one] at ht
    refine le_trans (sum_le_sum ?_) ht
    intro x _
    simp only [weight, hi, ite_true]
    exact prod_le_prod₀ (fun i _ => (p.hf _).trans (p.hν _))
      (fun _ _ => le_add_of_nonneg_right zero_le_one)
  · simp only [weight, hi, ite_false, sum_const_zero]
    exact mul_nonneg p.hC p.hZ.le

theorem mass_A (l : Vec m) (hl : l ∈ wide m p.q) :
    ∑ x ∈ p.U, weight p.A p.W p.ν l x ≤ p.C*p.Z := by
  apply p.invariant_mass p.A l
  · rw [Fintype.card_fin]
    exact p.na.trans (by decide)
  · intro i
    exact (p.wide_short p.hA p.hr p.aShort l hl i).trans (by omega)

theorem mass_pair {h : ℤ} (hh : |h| ≤ (p.q:ℤ)) (l : Vec m) (hl : l ∈ wide m p.q) :
    ∑ x ∈ p.U, weight (p.pair h) p.W p.ν l x ≤ p.C*p.Z := by
  apply p.invariant_mass (p.pair h) l
  · rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have := p.nb
    omega
  · intro i
    have hb := p.wide_short p.hB p.hs p.bShort l hl i.2
    unfold pair dup
    split
    · exact (abs_add_le _ _).trans ((add_le_add hb (shift_gap p.hs p.hr hh)).trans (by omega))
    · exact hb.trans (by omega)

theorem short_one {h : ℤ} (hh : |h| ≤ (p.q:ℤ)) {l : Vec m} (hl : l ∈ box m p.q) :
    ∀ i, |formsS1 p.A p.B p.r p.s l h i| ≤ 20*(p.q:ℤ) := by
  rintro (i | i | i) <;> simp only [formsS1, Sum.elim_inl, Sum.elim_inr]
  · split
    · rw [neg_mul, abs_neg]
      exact (small_shift p.hr hh).trans (by omega)
    · simp
  · exact (p.aShort l hl i).trans (by omega)
  · have hb := p.bShort l hl i.2
    split
    · exact (abs_add_le _ _).trans ((add_le_add hb (shift_gap p.hs p.hr hh)).trans (by omega))
    · exact hb.trans (by omega)

theorem short_two {h k : ℤ} (hh : |h| ≤ (p.q:ℤ)) (hk : |k| ≤ (p.q:ℤ))
    {l : Vec m} (hl : l ∈ box m p.q) :
    ∀ i, |formsS2 p.A p.B p.r p.s l h k i| ≤ 20*(p.q:ℤ) := by
  rintro (i | i | i) <;> simp only [formsS2, Sum.elim_inl, Sum.elim_inr]
  · have hu : |if i.1 then -p.r*h else 0| ≤ 2*(p.q:ℤ) := by
      split
      · rw [neg_mul, abs_neg]
        exact small_shift p.hr hh
      · simp
    have hv : |if i.2 then -p.s*k else 0| ≤ 2*(p.q:ℤ) := by
      split
      · rw [neg_mul, abs_neg]
        exact small_shift p.hs hk
      · simp
    exact (abs_add_le _ _).trans ((add_le_add hu hv).trans (by omega))
  · have ha := p.aShort l hl i.2
    split
    · exact (abs_add_le _ _).trans ((add_le_add ha (shift_gap p.hr p.hs hk)).trans (by omega))
    · exact ha.trans (by omega)
  · have hb := p.bShort l hl i.2
    split
    · exact (abs_add_le _ _).trans ((add_le_add hb (shift_gap p.hs p.hr hh)).trans (by omega))
    · exact hb.trans (by omega)

end ShortAP.Directional.Scheme
