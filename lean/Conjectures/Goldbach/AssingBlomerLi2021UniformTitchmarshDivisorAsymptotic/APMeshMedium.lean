import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshGridDefs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTileWeight
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshPartition

/-! Group the coordinates other than one medium variable according to their product. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

variable {ι : Type} [Fintype ι]

private abbrev rest {α : Type} (i : ι) (f : ι → α) : {j // j ≠ i} → α :=
  fun j => f j.val

private theorem split_prod {α : Type} [CommMonoid α] (i : ι) (f : ι → α) :
    (∏ j, f j) = (∏ j, rest i f j) * f i := by
  rw [← prod_erase_mul univ f (mem_univ i)]
  exact congrArg (· * f i) (Finset.prod_subtype (p := fun j => j ≠ i)
    (univ.erase i) (fun _ => by simp) f)

private theorem split_sum (D : ℕ) (l u : ι → ℕ) (w : ι → Option Bool)
    (K : ℕ → ℝ) (i : ι) :
    total D l u w K =
      ∑ p ∈ rect D (rest i l) (rest i u), prodWt (rest i w) p *
        ∑ n ∈ piece D (l i) (u i), wt (w i) n * K ((∏ j, p j) * n) := by
  unfold total
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_equiv ((Equiv.funSplitAt i ℕ).trans (Equiv.prodComm _ _)) ?_ ?_
  · intro p
    change p ∈ rect D l u ↔ (rest i p, p i) ∈ _
    rw [mem_product]
    simp only [rect, Fintype.mem_piFinset]
    constructor
    · exact fun h => ⟨fun j => h j.val, h i⟩
    · rintro ⟨hj, hi⟩ j
      by_cases h : j = i
      · exact h.symm ▸ hi
      · exact hj ⟨j, h⟩
  · intro p _
    change prodWt w p * K (∏ j, p j) =
      prodWt (rest i w) (rest i p) * (wt (w i) (p i) * K ((∏ j, rest i p j) * p i))
    unfold prodWt
    rw [split_prod i (fun j => wt (w j) (p j)), split_prod i p, mul_assoc]

private theorem group_prod (S : Finset (ι → ℕ)) (w : ι → Option Bool) (K : ℕ → ℝ) :
    (∑ p ∈ S, prodWt w p * K (∏ j, p j)) =
      ∑ m ∈ S.image (fun p => ∏ j, p j),
        (∑ p ∈ S with (∏ j, p j) = m, prodWt w p) * K m := by
  symm
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to
    (fun _ hp => mem_image_of_mem (fun p : ι → ℕ => ∏ j, p j) hp)
    (fun p => prodWt w p * K (∏ j, p j)))
  refine sum_congr rfl ?_
  intro m _
  rw [sum_mul]
  exact sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])

private theorem support {r : ℝ} {D : ℕ} {l u : ι → ℕ} (hι : Fintype.card ι ≤ 8)
    (h : ∀ j, ∀ n ∈ Ioc (l j) (u j), (u j : ℝ) ≤ r * n)
    (hr1 : 1 ≤ r) (hr : r ^ 8 < 2) :
    (rect D l u).image (fun p => ∏ j, p j) ⊆
      Ioc ((∏ j, u j) / 2) (∏ j, u j) := by
  intro m hm
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
  have hm : ∀ j, p j ∈ Ioc (l j) (u j) :=
    fun j => (mem_filter.mp (Fintype.mem_piFinset.mp hp j)).1
  have hp0 : 0 < ∏ j, p j :=
    prod_pos fun j _ => Nat.lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (hm j)).1
  have hr' : r ^ Fintype.card ι < 2 :=
    (pow_le_pow_right₀ hr1 hι).trans_lt hr
  refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr ?_, ?_⟩
  · have hb : ((∏ j, u j : ℕ) : ℝ) < (∏ j, p j : ℕ) * (2:ℝ) := calc
      _ ≤ ∏ j, r * (p j : ℝ) := by
        rw [Nat.cast_prod]
        exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
          (fun j _ => h j (p j) (hm j))
      _ = r ^ Fintype.card ι * (∏ j, p j : ℕ) := by
        rw [prod_mul_distrib, prod_const, card_univ, Nat.cast_prod]
      _ < _ := by
        rw [mul_comm _ (2:ℝ)]
        exact mul_lt_mul_of_pos_right hr' (by exact_mod_cast hp0)
    exact_mod_cast hb
  · exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => (mem_Ioc.mp (hm j)).2)

private theorem short_support {r : ℝ} {D l u : ℕ}
    (hs : ∀ n ∈ Ioc l u, (u : ℝ) ≤ r * n) (hr1 : 1 ≤ r) (hr : r ^ 8 < 2) :
    ∀ n ∈ piece D l u, u ≤ 10*n ∧ n ≤ u ∧ n.Coprime D := by
  intro n hn
  obtain ⟨hn,hD⟩ := mem_filter.mp hn
  refine ⟨?_, (mem_Ioc.mp hn).2, hD⟩
  have hr10 : r ≤ 10 := (le_self_pow₀ hr1 (by decide : (8:ℕ) ≠ 0)).trans
    (hr.le.trans (by norm_num))
  exact_mod_cast (hs n hn).trans (mul_le_mul_of_nonneg_right hr10 (Nat.cast_nonneg n))

private theorem to_box {x : ℕ} {l u : ι → ℕ} {w : ι → Option Bool}
    (hx : 2 ≤ x) (h : Good x l u w) (i : ι) (hi : Medium x (u i)) :
    Box x (∏ j, rest i u j) (u i) where
  hx := hx
  hm := Nat.succ_le_of_lt (prod_pos (fun j _ => Nat.lt_of_succ_le (h.pos j.val)))
  hn := h.pos i
  nlo := hi.1
  nhi := hi.2
  lo := by rw [← Nat.cast_mul, ← split_prod]; exact h.lower
  hi := by rw [← split_prod]; exact h.upper

private theorem div_pow_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (m n : ℕ) (hmn : m ≤ n) : a / b ^ n ≤ a / b ^ m :=
  div_le_div_of_nonneg_left ha (zero_lt_one.trans_le (one_le_pow₀ hb))
    (pow_le_pow_right₀ hb hmn)

set_option maxRecDepth 4096 in
theorem medium :
    ∀ᶠ x : ℕ in atTop, ∀ {D : ℕ} {K : ℕ → ℝ}, BiPay x D K →
      ∀ {ι : Type} [Fintype ι] (l u : ι → ℕ) (w : ι → Option Bool),
        Good x l u w → (∃ i, Medium x (u i)) →
          |total D l u w K| ≤ (x:ℝ) / L x ^ 3800 := by
  filter_upwards [eventually_ge_atTop 2, ratio_eight_lt, wt_abs_le, prodWt_sum] with x hx hr hw hsum
  intro D K hbi ι _ l u w h hex
  obtain ⟨i, hi⟩ := hex
  have hbox := to_box hx h i hi
  have hL := one_le_L (by omega : 1 ≤ x)
  have hr1 := ratio_ge_one hL
  have hcard : Fintype.card {j // j ≠ i} ≤ 8 :=
    (Fintype.card_subtype_le (fun j => j ≠ i)).trans h.size
  have hsup := support (l := rest i l) (u := rest i u) (D := D)
    hcard (fun j => h.slim j.val) hr1 hr
  rw [split_sum D l u w K i]
  rw [group_prod _ _ (fun m =>
    ∑ n ∈ piece D (l i) (u i), wt (w i) n * K (m * n))]
  refine le_trans (hbi hbox (short_support (h.slim i) hr1 hr) ?_ hsup ?_) ?_
  · intro n hn
    have hh := mem_Ioc.mp (mem_filter.mp hn).1
    have hu := (Nat.le_mul_of_pos_left _ hbox.hm).trans hbox.hi
    exact (hw _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hh.1) (hh.2.trans hu)).trans
      (le_self_pow₀ hL (by decide))
  · intro m hm
    have hh := mem_Ioc.mp (hsup hm)
    have hu := (Nat.le_mul_of_pos_right _ hbox.hn).trans hbox.hi
    exact (hsum _ _ hcard (Nat.lt_of_le_of_lt (Nat.zero_le _) hh.1) (hh.2.trans hu)
      (fun _ hp => (mem_filter.mp hp).2)).trans (pow_le_pow_right₀ hL (by decide))
  · exact div_pow_bound (Nat.cast_nonneg x) hL 3800 3900 (by decide)

end TDAP.Mesh
end
