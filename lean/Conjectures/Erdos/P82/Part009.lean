import Conjectures.Erdos.P82.Part008

section SourceFourierRestore
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {Ω F Z I P : Type*} [Fintype Z] [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erased_bound (a : I → Z → ℝ) (ha : ∀ i z, |a i z| ≤ 1) (M : ℝ)
    (g : ℕ) (hg : 0 < g) (R : Finset I) (hR : g < R.card)
    (hm : ∀ i ∈ R, ∑ z, |a i z| ^ g ≤ M) (i : I) :
    ∑ z, ∏ j ∈ univ.erase i, |a j z| ≤ M := by
  have h : g ≤ (R.erase i).card := by
    rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨s, hs, hsg⟩ := exists_subset_card_eq h
  have hsu : s ⊆ univ.erase i := hs.trans (erase_subset_erase i (subset_univ _))
  refine le_trans ?_ (Spectrum.holder a s (by omega) (M := M) ?_)
  · exact sum_le_sum fun z _ => prod_le_prod_of_subset_of_le_one₀ hsu
      (fun _ _ => abs_nonneg _) (fun j _ _ => ha j z)
  · intro j hj
    rw [hsg]
    exact hm j ((erase_subset _ _) (hs hj))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def adm (U : Finset P) (a : P → I → Z → ℝ) (δ : ℝ) : Finset P :=
  U.filter fun p => ∃ z, kept (a p) δ z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def partialMoment (a : I → Z → ℝ) (δ : ℝ) (u : Z → ℝ) (D : ℝ) : ℝ :=
  (∑ z, u z * clipped a δ z) / D
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_patterns (U L : Finset P) (hL : L ⊆ U) (a : P → I → Z → ℝ)
    (δ : ℝ) (u : Z → ℝ) (D : ℝ) (K : P → ℂ) :
    ∑ p ∈ U, (partialMoment (a p) δ u D : ℂ) * K p =
      ∑ p ∈ adm U a δ ∪ L, (partialMoment (a p) δ u D : ℂ) * K p := by
  symm
  refine sum_subset (union_subset (filter_subset _ _) hL) ?_
  intro p hp hn
  have h : ∀ z, ¬kept (a p) δ z := by
    intro z hz
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hp, z, hz⟩))
  simp [partialMoment, clipped, h]
variable [Fintype Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restore_one (w : Ω → ℝ) (S : Ω → F) (s : F) (f : Ω → ℝ)
    (χ : Z → F → ℝ) (q : ℝ) (hq : 0 < q) (hs : 0 < mass w S s)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then q else 0)
    (hχ : ∀ z, |χ z s| ≤ 1)
    (a : I → Z → ℝ) (hfac : ∀ z, ∏ i, a i z = ∑ x, w x * f x * χ z (S x))
    (δ : ℝ) (hδ : 0 ≤ δ) (M : ℝ) (hM : ∀ i, ∑ z, ∏ j ∈ univ.erase i, |a j z| ≤ M) :
    |partialMoment a δ (fun z => χ z s) (q * mass w S s) - cond w S s f| ≤
      Fintype.card I * (δ * M) / (q * mass w S s) := by
  rw [abs_sub_comm, ← restore w S s f χ q hq.ne' horth (fun z => ∏ i, a i z) hfac,
    partialMoment, ← sub_div, abs_div, abs_of_pos (mul_pos hq hs)]
  exact div_le_div_of_nonneg_right (missing_loss a δ hδ M hM _ hχ) (mul_pos hq hs).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restore_and_sum (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (S : Ω → F) (s : F) (hs : 0 < mass w S s)
    (χ : Z → F → ℝ) (q : ℝ) (hq : 0 < q)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then q else 0)
    (hχ : ∀ z, |χ z s| ≤ 1)
    (U L : Finset P) (hL : L ⊆ U) (f : P → Ω → ℝ) (hf : ∀ p x, |f p x| ≤ 1)
    (a : P → I → Z → ℝ) (ha : ∀ p i z, |a p i z| ≤ 1)
    (hfac : ∀ p z, ∏ i, a p i z = ∑ x, w x * f p x * χ z (S x))
    (δ : ℝ) (hδ : 0 ≤ δ) (M : ℝ)
    (g : ℕ) (hg : 0 < g) (R : Finset I) (hR : g < R.card)
    (hm : ∀ p, ∀ i ∈ R, ∑ z, |a p i z| ^ g ≤ M)
    (K : P → ℂ) :
    ‖(∑ p ∈ U, (partialMoment (a p) δ (fun z => χ z s) (q * mass w S s) : ℂ) * K p) -
      ∑ p ∈ L, (cond w S s (f p) : ℂ) * K p‖ ≤
        Fintype.card I * (δ * M) / (q * mass w S s) * (∑ p ∈ adm U a δ ∪ L, ‖K p‖) +
        ∑ p ∈ adm U a δ \ L, ‖K p‖ := by
  rw [restrict_patterns U L hL]
  let W := adm U a δ ∪ L
  let H (p : P) := (cond w S s (f p) : ℂ) * K p
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (∑ p ∈ W, H p) _)
    (add_le_add ?_ ?_)
  · unfold H W
    rw [← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro p _
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (restore_one w S s (f p) χ q hq hs horth hχ (a p) (hfac p) δ hδ M
        (erased_bound (a p) (ha p) M g hg R hR (hm p))) (norm_nonneg _)
  · have hsub : L ⊆ W := subset_union_right
    change ‖(∑ p ∈ W, H p) - ∑ p ∈ L, H p‖ ≤ _
    rw [← sum_sdiff_eq_sub hsub]
    have eq : W \ L = adm U a δ \ L := by
      ext p
      simp [W]
    rw [eq]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro p _
    unfold H
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cond_le w hw S s hs (f p) (hf p))
end
end Bounty.Regular82.Fourier
end SourceFourierRestore
section SourceFourierBridge
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {I J H Z : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def combination (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ)
    (A : Pattern I H J) : Option I → Z → ℝ :=
  fun i => Option.elim i (m (fun j => A (.inr j))) (fun l => a l (A (.inl l)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combination_none (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ)
    (A : Pattern I H J) (z : Z) :
    combination a m A none z = m (fun j => A (.inr j)) z := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combination_some (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ)
    (A : Pattern I H J) (z : Z) (i : I) :
    combination a m A (some i) z = a i (A (.inl i)) z := rfl
variable [Fintype I] [Fintype J] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def regClip (b c : J → ℂ) (r : ℕ) (δ : ℝ) (a : Finset J → ℝ) : ℂ :=
  ∑ U ∈ (univ.filter fun U : Finset J => U.card ≤ r),
    ↑(if δ < |a U| then a U else 0 : ℝ) * monomial b c U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markClip (b c : J → ℂ) (r : ℕ) (δ : ℝ) (m : (H → Finset J) → ℝ) : ℂ :=
  ∑ A ∈ short H J r, ↑(if δ < |m A| then m A else 0 : ℝ) * block b c A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def clipSum (b c : J → ℂ) (r : ℕ) (δ : ℝ) (a : I → Finset J → Z → ℝ)
    (m : (H → Finset J) → Z → ℝ) (z : Z) : ℂ :=
  ∑ A ∈ short (I ⊕ H) J r, ↑(clipped (combination a m A) δ z) * block b c A
end
end Bounty.Regular82.Fourier
end SourceFourierBridge
section SourceFourierSum
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {I H J : Type*} [Fintype I] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def codes (I : Type*) [Fintype I] (D E : Finset (Finset J)) : Finset (Code I J) :=
  univ ×ˢ (Fintype.piFinset (fun _ : I => D) ×ˢ E)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (a b : ℝ) (c : Code I J) : ℝ :=
  (a ^ Fintype.card I) ^ c.1.card * ((∏ i, a ^ (c.2.1 i).card) * b ^ c.2.2.card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_cost (a b : ℝ) (D E : Finset (Finset J)) :
    ∑ c ∈ codes I D E, cost a b c =
      (1 + a ^ Fintype.card I) ^ Fintype.card J *
        ((∑ U ∈ D, a ^ U.card) ^ Fintype.card I * ∑ U ∈ E, b ^ U.card) := by
  have h₁ : (∑ U : Finset J, (a ^ Fintype.card I) ^ U.card) =
      (1 + a ^ Fintype.card I) ^ Fintype.card J := by
    simpa [add_comm] using Fintype.sum_pow_mul_eq_add_pow J (a ^ Fintype.card I) 1
  have h₂ : (∑ V ∈ Fintype.piFinset (fun _ : I => D), ∏ i, a ^ (V i).card) =
      (∑ U ∈ D, a ^ U.card) ^ Fintype.card I := by
    simpa using (prod_univ_sum (fun _ : I => D) (fun _ (U : Finset J) => a ^ U.card)).symm
  simp only [codes, sum_product, cost]
  simp_rw [← mul_sum, ← sum_mul]
  rw [h₁, h₂]
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem family_cost (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (D : Finset (Finset J))
    (hD : ∅ ∈ D) (r : ℕ) (hg : ∀ U ∈ D, U ≠ ∅ → r ≤ U.card) :
    ∑ U ∈ D, a ^ U.card ≤ 1 + D.card * a ^ r := by
  rw [← add_sum_erase _ _ hD, card_empty, pow_zero]
  apply add_le_add_right
  calc
    _ ≤ ∑ _U ∈ D.erase ∅, a ^ r := by
      refine sum_le_sum ?_
      intro U h
      obtain ⟨hne, hmem⟩ := mem_erase.mp h
      exact pow_le_pow_of_le_one ha ha' (hg U hmem hne)
    _ ≤ ∑ _U ∈ D, a ^ r := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun _ _ _ => by positivity)
    _ = _ := by simp
variable [Nonempty I] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_cost (T : Finset J) (U : Finset (Pattern I H J)) (c : Code I J)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ A ∈ U with code T A = c, cost a b (code T A) ≤
      ((2 : ℝ) ^ Fintype.card H) ^ T.card * cost a ((2 : ℝ) ^ Fintype.card H * b) c := by
  let V := U.filter fun A => code T A = c
  have hn : 0 ≤ cost a b c := by unfold cost; positivity
  calc
    _ = ∑ _A ∈ V, cost a b c := by
      exact sum_congr rfl fun A h => congrArg _ (mem_filter.mp h).2
    _ = (V.card : ℝ) * cost a b c := by simp
    _ ≤ ((2 ^ (c.2.2.card + T.card)) ^ Fintype.card H : ℝ) * cost a b c := by
      refine mul_le_mul_of_nonneg_right ?_ hn
      exact_mod_cast fiber_card T U c
    _ = _ := by
      unfold cost
      rw [← pow_mul, add_mul, pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          Nat.mul_comm (Fintype.card H) T.card, Nat.mul_comm (Fintype.card H) c.2.2.card]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def controlled (T : Finset J) (D E : Finset (Finset J)) (A : Pattern I H J) : Prop :=
  (∀ i, (code T A).2.1 i ∈ D) ∧ (code T A).2.2 ∈ E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_nonleading (T : Finset J) (U : Finset (Pattern I H J))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (D E : Finset (Finset J)) (hD : ∅ ∈ D) (hE : ∅ ∈ E)
    (hc : ∀ A ∈ U, controlled T D E A)
    (hn : ∀ A ∈ U, ¬Leading T A) :
    ∑ A ∈ U, cost a b (code T A) ≤
      ((2 : ℝ) ^ Fintype.card H) ^ T.card *
      ((1 + a ^ Fintype.card I) ^ Fintype.card J *
        ((∑ V ∈ D, a ^ V.card) ^ Fintype.card I *
          ∑ V ∈ E, ((2 : ℝ) ^ Fintype.card H * b) ^ V.card) - 1) := by
  have hnul : nullCode I J ∈ codes I D E := by
    simp [nullCode, codes, Fintype.mem_piFinset, hD,hE]
  have hm (A : Pattern I H J) (hA : A ∈ U) :
      code T A ∈ (codes I D E).erase (nullCode I J) := by
    obtain ⟨h₁,h₂⟩ := hc A hA
    refine mem_erase.mpr ⟨mt (code_eq_null T A).mp (hn A hA), ?_⟩
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨Fintype.mem_piFinset.mpr h₁,h₂⟩⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum (fun c _ => fiber_cost T U c a b ha hb)).trans ?_
  rw [← mul_sum, sum_erase_eq_sub hnul, sum_cost]
  simp [cost, nullCode]
end
end Bounty.Regular82.Fourier
end SourceFourierSum
section SourceFourierTail
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical symmDiff
noncomputable section
variable {I H J : Type*} [Fintype I] [Nonempty I] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pattern_card (T : Finset J) (U : Finset (Pattern I H J))
    (D V : Finset (Finset J)) (hs : ∀ A ∈ U, ∀ i, A i ∈ V)
    (hd : ∀ A ∈ U, ∀ i, (code T A).2.1 i ∈ D) :
    U.card ≤ V.card * (D.card ^ Fintype.card I * V.card ^ Fintype.card H) := by
  let W := V ×ˢ (Fintype.piFinset (fun _ : I => D) ×ˢ Fintype.piFinset (fun _ : H => V))
  let φ (A : Pattern I H J) := (ref A, (code T A).2.1, fun i : H => A (.inr i))
  have h : U.card ≤ W.card := by
    apply card_le_card_of_injOn φ
    · intro A hA
      exact mem_product.mpr ⟨hs A hA _, mem_product.mpr ⟨Fintype.mem_piFinset.mpr (hd A hA),
        Fintype.mem_piFinset.mpr (fun i => hs A hA _)⟩⟩
    · intro A _ B _ he
      have hr : ref A = ref B := congrArg Prod.fst he
      funext i
      cases i with
      | inl i =>
        have h : A (.inl i) ∆ ref A = B (.inl i) ∆ ref B :=
          congrArg (fun x => x.2.1 i) he
        rw [hr] at h
        exact symmDiff_left_injective _ h
      | inr i => exact congrArg (fun x => x.2.2 i) he
  simpa [W,Fintype.card_piFinset] using h
variable [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem encoded_bound (M : J → ℕ → ℂ) (T : Finset J) (A : Pattern I H J)
    {C a b : ℝ} (hC : 1 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hzero : ∀ j, ‖M j 0‖ ≤ C)
    (hpos : ∀ j l, 0 < l → l ≤ Fintype.card (I ⊕ H) → ‖M j l‖ ≤ (a ^ 3) ^ l * b) :
    ‖kernel M A‖ ≤ C ^ Fintype.card J * cost a b (code T A) := by
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine (kernel_bound M A hC hzero hpos).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [cost, prod_pow_eq_pow_sum, ← mul_assoc, ← pow_mul, ← pow_add]
  exact mul_le_mul (pow_le_pow_of_le_one ha ha' (code_size T A))
    (pow_le_pow_of_le_one hb hb' (marked_size T A)) (by positivity) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angular_tail (M : J → ℕ → ℂ) (T : Finset J) (U : Finset (Pattern I H J))
    {C a b : ℝ} (hC : 1 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hsmall : (2 : ℝ) ^ Fintype.card H * b ≤ 1)
    (hzero : ∀ j, ‖M j 0‖ ≤ C)
    (hpos : ∀ j l, 0 < l → l ≤ Fintype.card (I ⊕ H) → ‖M j l‖ ≤ (a ^ 3) ^ l * b)
    (D E : Finset (Finset J)) (hD : ∅ ∈ D) (hE : ∅ ∈ E)
    (hc : ∀ A ∈ U, controlled T D E A)
    (hn : ∀ A ∈ U, ¬Leading T A) (r : ℕ)
    (hd : ∀ V ∈ D, V ≠ ∅ → r ≤ V.card) (he : ∀ V ∈ E, V ≠ ∅ → r ≤ V.card) :
    ∑ A ∈ U, ‖kernel M A‖ ≤ C ^ Fintype.card J *
      (((2 : ℝ) ^ Fintype.card H) ^ T.card *
      ((1 + a ^ Fintype.card I) ^ Fintype.card J *
        ((1 + D.card * a ^ r) ^ Fintype.card I *
          (1 + E.card * ((2 : ℝ) ^ Fintype.card H * b) ^ r)) - 1)) := by
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine (sum_le_sum (fun A _ => encoded_bound M T A hC ha ha' hb hb' hzero hpos)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_nonleading T U a b ha hb D E hD hE hc hn).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sub_le_sub ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (family_cost a ha ha' D hD r hd) _)
    (family_cost _ (by positivity) hsmall E hE r he) (by positivity) (by positivity)
end
end Bounty.Regular82.Fourier
end SourceFourierTail
section SourceFourierReduction
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {I H J Z Ω F : Type*} [Fintype I] [Fintype H] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def smallSets (J : Type*) [Fintype J] (r : ℕ) : Finset (Finset J) :=
  univ.filter fun U : Finset J => U.card ≤ r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_short (A : I → Finset J) (r : ℕ) :
    A ∈ short I J r ↔ ∀ i, (A i).card ≤ r := by
  simp only [short, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leading_short (T : Finset J) {r : ℕ} (hT : T.card ≤ r) :
    leading I H T ⊆ short (I ⊕ H) J r := by
  intro A hA
  obtain ⟨hl,hr⟩ := (mem_filter.mp hA).2
  apply (mem_short _ _).mpr
  rintro (i|i)
  · simp [hl]
  · exact (card_le_card (hr i)).trans hT
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_norm (e : I ⊕ H → J → ℝ) (he : ∀ i j, |e i j| = 1)
    (A : Pattern I H J) : |signProd e A| = 1 := by
  simp [signProd, abs_prod, he]
variable [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def retain (r : ℕ) (δ : ℝ) (a : I → Finset J → Z → ℝ)
    (m : (H → Finset J) → Z → ℝ) :=
  adm (short (I ⊕ H) J r) (combination a m) δ
omit [Fintype I] [Fintype H] [Fintype J] [Fintype Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combination_bound (a : I → Finset J → Z → ℝ)
    (m : (H → Finset J) → Z → ℝ) (ha : ∀ i U z, |a i U z| ≤ 1)
    (hm : ∀ B z, |m B z| ≤ 1) (A : Pattern I H J) (i : Option I) (z : Z) :
    |combination a m A i z| ≤ 1 := by
  cases i
  · exact hm _ _
  · exact ha _ _ _
variable [Nonempty I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def countBound (n r s d : ℕ) : ℕ := n * (d ^ r * n ^ s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retain_count [DecidableEq (Pattern I H J)]
    (T : Finset J) {r : ℕ} (hT : T.card ≤ r) (δ : ℝ)
    (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ)
    (D E : Finset (Finset J)) (hD : ∅ ∈ D)
    (hc : ∀ A ∈ retain r δ a m, controlled T D E A) :
    (retain r δ a m ∪ leading I H T).card ≤
      countBound (smallSets J r).card (Fintype.card I) (Fintype.card H) D.card := by
  refine pattern_card T _ D (smallSets J r) ?_ ?_
  · intro A hA i
    have hsub : retain r δ a m ∪ leading I H T ⊆ short (I ⊕ H) J r :=
      union_subset (filter_subset _ _) (leading_short T hT)
    exact mem_filter.mpr ⟨mem_univ _, (mem_short A r).mp (hsub hA) i⟩
  · intro A hA i
    rcases mem_union.mp hA with h|h
    · exact (hc A h).1 i
    · rw [(code_eq_null T A).mpr (mem_filter.mp h).2]
      exact hD
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tailBound (C a b : ℝ) (k n s u d e r : ℕ) : ℝ :=
  C ^ k * (((2 : ℝ) ^ s) ^ u * ((1 + a ^ n) ^ k *
    ((1 + d * a ^ r) ^ n * (1 + e * ((2 : ℝ) ^ s * b) ^ r)) - 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def restoreBound (δ M D C : ℝ) (k n N : ℕ) : ℝ :=
  ((n:ℝ) + 1) * (δ * M) / D * ((N:ℝ) * C ^ k)
variable [Fintype Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reduction (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (S : Ω → F) (s : F) (hs : 0 < mass w S s)
    (χ : Z → F → ℝ) (q : ℝ) (hq : 0 < q)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then q else 0)
    (hχ : ∀ z, |χ z s| ≤ 1)
    (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (e : Ω → I ⊕ H → J → ℝ) (he : ∀ x i j, |e x i j| = 1)
    (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ)
    (ha : ∀ i U z, |a i U z| ≤ 1) (hm : ∀ B z, |m B z| ≤ 1)
    (hfac : ∀ A z, ∏ i, combination a m A i z =
      ∑ x, w x * (f x * signProd (e x) A) * χ z (S x))
    (δ : ℝ) (hδ : 0 ≤ δ) (M : ℝ) (hM : 0 ≤ M)
    (g : ℕ) (hg : 0 < g) (hgi : g < Fintype.card I)
    (hsp : ∀ i U, ∑ z, |a i U z| ^ g ≤ M)
    (T : Finset J) (r : ℕ) (hT : T.card ≤ r)
    (D E : Finset (Finset J)) (hD : ∅ ∈ D) (hE : ∅ ∈ E)
    (hc : ∀ A ∈ retain r δ a m, controlled T D E A)
    (l : ℕ) (hd : ∀ V ∈ D, V ≠ ∅ → l ≤ V.card) (hee : ∀ V ∈ E, V ≠ ∅ → l ≤ V.card)
    (K : J → ℕ → ℂ) {C α β : ℝ} (hC : 1 ≤ C) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hsmall : (2 : ℝ) ^ Fintype.card H * β ≤ 1)
    (hzero : ∀ j, ‖K j 0‖ ≤ C)
    (hpos : ∀ j l, 0 < l → l ≤ Fintype.card (I ⊕ H) → ‖K j l‖ ≤ (α ^ 3) ^ l * β) :
    ‖(∑ A ∈ short (I ⊕ H) J r, (partialMoment (combination a m A) δ
        (fun z => χ z s) (q * mass w S s) : ℂ) * kernel K A) -
      ∑ x, ((prior w S s x * f x : ℝ) : ℂ) *
        ∏ j, rowValue K T (fun i => e x (.inr i)) j‖ ≤
      restoreBound δ M (q * mass w S s) C (Fintype.card J) (Fintype.card I)
        (countBound (smallSets J r).card (Fintype.card I) (Fintype.card H) D.card) +
      tailBound C α β (Fintype.card J) (Fintype.card I) (Fintype.card H)
        T.card D.card E.card l := by
  have hC' := zero_le_one.trans hC
  have hall (j : J) (n : ℕ) (hn : n ≤ Fintype.card (I ⊕ H)) : ‖K j n‖ ≤ C := by
    by_cases hn' : n = 0
    · simpa [hn'] using hzero j
    · exact (hpos j n (Nat.pos_of_ne_zero hn') hn).trans
        ((mul_le_of_le_one_right (by positivity) hβ').trans
          ((pow_le_one₀ (by positivity) (pow_le_one₀ hα hα')).trans hC))
  let R := (univ : Finset I).image some
  have hR : g < R.card := by
    simpa [R, card_image_of_injective _ (Option.some_injective I)] using hgi
  letI : DecidableEq (Pattern I H J) := fun A B => Classical.propDecidable (A = B)
  rw [← leading_cond w S s K T f e]
  refine (restore_and_sum w hw S s hs χ q hq horth hχ _ _ (leading_short T hT)
    (fun A x => f x * signProd (e x) A) ?_ (combination a m)
    (combination_bound a m ha hm) hfac δ hδ M g hg R hR ?_ (kernel K)).trans ?_
  · intro A x
    rw [abs_mul, sign_norm _ (he x), mul_one]
    exact hf x
  · intro A i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hsp j _
  · refine add_le_add ?_ (angular_tail K T _ hC hα hα' hβ hβ' hsmall hzero hpos
      D E hD hE (fun A h => hc A (mem_sdiff.mp h).1)
      (fun A h hn => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _, hn⟩)) l hd hee)
    rw [restoreBound, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (sum_le_sum (fun A _ => kernel_uniform K A hall)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast retain_count T hT δ a m D E hD hc)
      (by positivity)
end
end Bounty.Regular82.Fourier
end SourceFourierReduction
section SourceAngleRows
namespace Bounty.Regular82.Angle
noncomputable section
open scoped Classical
open Bounty.Regular82.Fourier
variable {J H : Type*} [Fintype J] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def successes (e : H → J → ℝ) (j : J) : Finset H :=
  Finset.univ.filter (fun i => e i j = 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ratio (t : ℕ) (h : J → ℕ) (e : H → J → ℝ) (j : J) : ℝ :=
  B (1/2) (t-Fintype.card H) (h j - (successes e j).card) / B (1/2) t (h j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem window {t h r u : ℕ} {p : ℝ} (ht : 12 ≤ t)
    (hp : 1/4 ≤ p) (hq : p ≤ 3/4) (he : p*t = h) (hr : r ≤ 3) (hu : u ≤ r) :
    u ≤ h ∧ h-u ≤ t-r := by
  have ht' : (12:ℝ) ≤ t := by exact_mod_cast ht
  have hl : 3 ≤ h := by exact_mod_cast (show (3:ℝ) ≤ h by nlinarith)
  have hh : h + 3 ≤ t := by exact_mod_cast (show (h:ℝ) + 3 ≤ t by nlinarith)
  omega
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row (p : J → ℝ) (t : ℕ) (h : J → ℕ) (T : Finset J) (e : H → J → ℝ)
    (ht : 12 ≤ t) (hr : Fintype.card H ≤ 3) (j : J)
    (hp : 1/4 ≤ p j) (hq : p j ≤ 3/4) (he : p j*t = h j)
    (hs : ∀ i, e i j = 1 ∨ e i j = -1) :
    ‖rowValue (fun a => M (p a) t (h a)) T e j -
      (if j ∈ T then (ratio t h e j:ℂ) else 1)‖ ≤ loss t := by
  by_cases hj : j ∈ T
  · have ha (i : H) : (e i j:ℂ) = sign (successes e j) i := by
      rcases hs i with hi|hi <;> norm_num [sign, successes, hi]
    have hc := Finset.card_le_univ (successes e j)
    obtain ⟨hu,hv⟩ := window ht hp hq he hr hc
    simp only [rowValue, rowChoices, hj, ite_true, ha, ratio]
    exact (reconstruction (p j) t (h j) (successes e j) hp hq (by omega) hu hv).trans
      (loss_bound (by omega) hp hq he hr hc)
  · simpa [rowValue, rowChoices, hj] using zero_loss (by omega) hp hq he
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio_bounds (p : J → ℝ) (t : ℕ) (h : J → ℕ) (e : H → J → ℝ)
    (ht : 12 ≤ t) (hr : Fintype.card H ≤ 3) (j : J)
    (hp : 1/4 ≤ p j) (hq : p j ≤ 3/4) (he : p j*t = h j) :
    0 ≤ ratio t h e j ∧ ratio t h e j ≤ 8 := by
  have hc := Finset.card_le_univ (successes e j)
  obtain ⟨hu,hv⟩ := window ht hp hq he hr hc
  obtain ⟨h1,h2⟩ := fair_ratio hu hc hv (by omega)
  refine ⟨h1, h2.trans ?_⟩
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr).trans (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rows (p : J → ℝ) (t : ℕ) (h : J → ℕ) (T : Finset J) (e : H → J → ℝ)
    (ht : 12 ≤ t) (hr : Fintype.card H ≤ 3)
    (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4) (he : ∀ j, p j*t = h j)
    (hs : ∀ i j, e i j = 1 ∨ e i j = -1) :
    ‖(∏ j, rowValue (fun a => M (p a) t (h a)) T e j) -
      ↑(∏ j ∈ T, ratio t h e j)‖ ≤
      Fintype.card J * loss t * ((1+loss t)^(Fintype.card J) * 8^T.card) := by
  let g := fun j => if j ∈ T then (ratio t h e j:ℂ) else 1
  let a := fun j => if j ∈ T then (8:ℝ) else 1
  have hg : ∀ j, ‖g j‖ ≤ a j := by
    intro j
    obtain ⟨h1,h2⟩ := ratio_bounds p t h e ht hr j (hp j) (hq j) (he j)
    by_cases hj : j ∈ T
    · simpa [g, a, hj, abs_of_nonneg h1] using h2
    · simp [g, a, hj]
  have ha : ∀ j, 1 ≤ a j := by intro j; unfold a; split <;> norm_num
  have h1 : ∏ j, g j = ↑(∏ j ∈ T, ratio t h e j) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_ite_mem_eq _ _
  have h2 : ∏ j, a j = 8^T.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_ite_mem_eq _ _
  rw [← h1, ← h2, ← Finset.card_univ]
  exact prod_diff Finset.univ _ g a (loss_nonneg t) ha hg
    (fun j => row p t h T e ht hr j (hp j) (hq j) (he j) (fun i => hs i j))
end
end Bounty.Regular82.Angle
end SourceAngleRows
section SourceFourierNumerator
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {I H J Ω F Z : Type*} [Fintype I] [Fintype H] [Fintype J] [Fintype Ω] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fairScale (t : ℕ) (h : J → ℕ) := ∏ j, 2 * Angle.B (1/2) t (h j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fairScale_pos (t : ℕ) (h : J → ℕ) (hh : ∀ j, h j ≤ t) :
    0 < fairScale t h :=
  prod_pos (fun j _ => mul_pos (by norm_num) (Angle.B_pos (by norm_num) (by norm_num) (hh j)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def assignmentError (δ M D : ℝ) (t k n s u d e r N : ℕ) : ℝ :=
  restoreBound δ M D (1 + Angle.loss t) k n (countBound N n s d) +
    tailBound (1 + Angle.loss t) (97/100) (1/16) k n s u d e r + rowError t k u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_small (s : ℕ) (hs : s ≤ 3) : (2:ℝ)^s * (1/16) ≤ 1 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
  norm_num at h
  linarith
variable [Nonempty I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem numerator (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (S : Ω → F) (s : F) (hs : 0 < mass w S s)
    (χ : Z → F → ℝ) (N : ℝ) (hN : 0 < N)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then N else 0)
    (hχ : ∀ z, |χ z s| ≤ 1)
    (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (e : Ω → I ⊕ H → J → ℝ) (he : ∀ x i j, |e x i j| = 1)
    (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ)
    (ha : ∀ i U z, |a i U z| ≤ 1) (hm : ∀ B z, |m B z| ≤ 1)
    (hfac : ∀ A z, ∏ i, combination a m A i z =
      ∑ x, w x * (f x * signProd (e x) A) * χ z (S x))
    (δ : ℝ) (hδ : 0 ≤ δ) (M : ℝ) (hM : 0 ≤ M)
    (g : ℕ) (hg : 0 < g) (hgi : g < Fintype.card I)
    (hsp : ∀ i U, ∑ z, |a i U z| ^ g ≤ M)
    (T : Finset J) (r : ℕ) (hT : T.card ≤ r)
    (D E : Finset (Finset J)) (hD : ∅ ∈ D) (hE : ∅ ∈ E)
    (hc : ∀ A ∈ retain r δ a m, controlled T D E A)
    (l : ℕ) (hd : ∀ V ∈ D, V ≠ ∅ → l ≤ V.card) (hee : ∀ V ∈ E, V ≠ ∅ → l ≤ V.card)
    (p : J → ℝ) (t : ℕ) (h : J → ℕ) (u : Ω → J → ℕ)
    (ht : 12 ≤ t) (htot : t = Fintype.card (I ⊕ H)) (hr : Fintype.card H ≤ 3)
    (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4) (heq : ∀ j, p j*t = h j)
    (hsmall : ∀ j, 240 * (|2*p j-1| + 32/Real.sqrt t) ≤ 1/16)
    (ε : ℝ)
    (hclip : ‖↑(cond w S s (fun x => if u x = h then f x else 0) / fairScale t h) -
      ∑ A ∈ short (I ⊕ H) J r, (partialMoment (combination a m A) δ
        (fun z => χ z s) (N * mass w S s) : ℂ) *
          kernel (fun j => Angle.M (p j) t (h j)) A‖ ≤ ε) :
    |(∑ x, eventWeight (prior w S s) (fun x => u x = h) x * f x) / fairScale t h -
      ∑ x, prior w S s x * f x * ratioProd t h T e x| ≤
      ε + assignmentError δ M (N * mass w S s) t (Fintype.card J) (Fintype.card I)
        (Fintype.card H) T.card D.card E.card l (smallSets J r).card := by
  have hred := reduction w hw S s hs χ N hN horth hχ f hf e he a m ha hm hfac
    δ hδ M hM g hg hgi hsp T r hT D E hD hE hc l hd hee
    (fun j => Angle.M (p j) t (h j)) (C := 1 + Angle.loss t)
    (α := 97/100) (β := 1/16) (le_add_of_nonneg_right (Angle.loss_nonneg _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (coeff_small _ hr)
    (fun j => zero_control ht (hp j) (hq j) (heq j))
    (fun j k hk hkt => positive_control ht (hp j) (hq j) (heq j) (hsmall j) hk
      (hkt.trans_eq htot.symm))
  have hrow := ratios w hw S s hs f hf e p t h T (fun x =>
    Angle.rows p t h T (fun i => e x (.inr i)) ht hr hp hq heq
      (fun i j => (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (he x (.inr i) j)))
  have hnum : (∑ x, eventWeight (prior w S s) (fun x => u x = h) x * f x) =
      cond w S s (fun x => if u x = h then f x else 0) := by
    rw [cond_prior]
    refine sum_congr rfl ?_
    intro x _
    by_cases hx : u x = h <;> simp [eventWeight, hx]
  rw [hnum, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hclip ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hred hrow)))
end
end Bounty.Regular82.Fourier
end SourceFourierNumerator
section SourceScaleCBTotal
namespace Bounty.Regular82.ScaleCB
open Real Filter Scale CBS Bounty.Regular82.Fourier
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Total (A δ B L R : ℝ) (g v N : ℕ) : Prop :=
  ∀ (k n b j z d e w : ℕ) (P : ℝ), (k:ℝ) ≤ 2*A*L → n+b = senders L → b ≤ 3 → j ≤ 2 →
    (z:ℝ) ≤ exp (B*L) → (d:ℝ) ≤ L^v → (e:ℝ) ≤ L^v →
    (w:ℝ) ≤ exp (δ*L/1000) → exp (-√L) ≤ P →
    (radiusX n (exp (δ*L/50)) (exp (-(δ*L)/2)) (exp (δ*L/50)) (exp (-R)) R *
      exp ((k:ℝ) * Arc.loss (senders L) (b + 1 + g)) +
      radiusY n z (exp (δ*L/50)) (exp (-R)) (exp (-(log L)^27)) R *
      (5 * √(senders L:ℝ))^k) / P +
      assignmentError (exp (-(δ*L))) (exp (δ*L/100)) P
        (senders L) k n b j d e (cutoff A L) w ≤ 1 / L^N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add_errors {x y z w L : ℝ} {N : ℕ}
    (hL : 4 ≤ L) (hx : x ≤ 1 / L^(N+1)) (hy : y ≤ 1 / L^(N+1))
    (hz : z ≤ 1 / L^(N+1)) (hw : w ≤ 1 / L^(N+1)) :
    x + (y + z + w) ≤ 1 / L^N := by
  apply le_trans _ (absorb_const (by linarith only [hL]) hL N)
  linarith only [hx, hy, hz, hw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_uniform {A δ B : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hB : 0 ≤ B)
    (g v N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 64*(log L)^27 ≤ R → Total A δ B L R g v N := by
  filter_upwards [eventually_ge_atTop (4:ℝ), prior_window hδ,
    integrated_uniform hA hδ hB g (N+1), restoration_uniform hA hδ (N+1) v,
    tail_uniform hA (N+1) v, row_uniform hA (N+1)] with L hL hp hi hr ht hw
  intro R hR k n b j z d e w P hk hn hb hj hz hd he hv hP
  obtain ⟨hpos, hinv⟩ := hp _ hP
  have hn' : n ≤ senders L := by omega
  unfold assignmentError
  exact add_errors hL
    (hi k n z (b + 1 + g) R P hk hn' (by omega) hz (by omega) hR hpos hinv)
    (hr w d n b k (exp (δ*L/100)) P hv hd hn' hb hk (exp_pos _).le le_rfl hpos hinv)
    (ht k n b j d e hk hn hb hj hd he) (hw k j hk hj)
end
end Bounty.Regular82.ScaleCB
end SourceScaleCBTotal
section SourceArcRadius
namespace Bounty.Regular82.Arc
noncomputable section
open Real Angle Finset
variable {J : Type*} [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper (p θ : J → ℝ) (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4)
    (hθ : ∀ j, |θ j| ≤ π/2) :
    (∏ j, ‖b (p j) (θ j)‖) ≤ exp (-(1/64) * ∑ j, θ j ^ 2) := by
  rw [mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun j _ => norm_b_decay _ _ (hp j) (hq j) ((hθ j).trans (half_le_self pi_pos.le)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lower (p θ : J → ℝ) (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4)
    (hθ : ∀ j, |θ j| ≤ π/2) :
    exp (-(1/4) * ∑ j, θ j ^ 2) ≤ ∏ j, ‖b (p j) (θ j)‖ := by
  rw [mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun j _ => norm_b_lower _ _ (by linarith [hp j]) (by linarith [hq j]) (hθ j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem c_sum (p θ : J → ℝ) (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4) :
    ∑ j, ‖c (p j) (θ j)‖ ≤ (∑ j, |2*p j-1|) + √((Fintype.card J:ℝ) * ∑ j, θ j ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => |θ j|)
  simp only [card_univ, sq_abs] at h
  apply (sum_le_sum (fun j _ => norm_c_small (p j) (θ j) (by linarith [hp j])
    (by linarith [hq j]))).trans
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem generating_bound (p θ : J → ℝ) (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4)
    {q R : ℝ} (hq' : 0 ≤ q) (hR : ∑ j, θ j ^ 2 ≤ R) :
    (∏ j, (q * ‖c (p j) (θ j)‖ + ‖b (p j) (θ j)‖)) ≤
      exp (q * ((∑ j, |2*p j-1|) + √((Fintype.card J:ℝ) * R))) := by
  calc
    _ ≤ ∏ j, exp (q * ‖c (p j) (θ j)‖) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro j _
      exact (add_le_add le_rfl (norm_b_le_one _ _ (by linarith [hp j]) (by linarith [hq j]))).trans
        (Real.add_one_le_exp _)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left ((c_sum p θ hp hq).trans
        (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR (by positivity))))) hq'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inner (p θ : J → ℝ) (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4)
    (hθ : ∀ j, |θ j| ≤ π/2) {R ε : ℝ} (hR : ∑ j, θ j ^ 2 ≤ R) (hε : 0 ≤ ε) :
    (∏ j, ‖b (p j) (θ j)‖) + ε ≤ (1 + ε * exp (R/4)) * ∏ j, ‖b (p j) (θ j)‖ := by
  rw [add_mul, one_mul, mul_assoc]
  apply add_le_add le_rfl
  apply le_mul_of_one_le_right hε
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower p θ hp hq hθ) (exp_pos _).le)
  rw [← Real.exp_add, Real.one_le_exp_iff]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outer (p θ : J → ℝ) (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4)
    (hθ : ∀ j, |θ j| ≤ π/2) {R : ℝ} (hR : R ≤ ∑ j, θ j ^ 2) :
    (∏ j, ‖b (p j) (θ j)‖) ≤ exp (-(1/64) * R) :=
  (upper p θ hp hq hθ).trans (Real.exp_le_exp.mpr (by linarith))
end
end Bounty.Regular82.Arc
end SourceArcRadius
section SourceSpectrumMoments
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {I J X Y : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expose (μ : J → X → ℝ) (ν : Y → ℝ) (χ : Y → ℝ)
    (G : I → J → X → Y → ℂ) :
    (∑ x : J → X, (joint μ x : ℂ) *
      ∏ i, ∑ y, ((ν y : ℂ) * (χ y : ℂ)) * ∏ j, G i j (x j) y) =
    ∑ y : I → Y, (joint (fun _ => ν) y : ℂ) * (∏ i, (χ (y i) : ℂ)) *
      ∏ j, ∑ x, (μ j x : ℂ) * ∏ i, G i j x (y i) := by
  simp_rw [Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [joint, Complex.ofReal_prod, prod_mul_distrib]
  rw [prod_comm (s := (univ : Finset I)) (t := (univ : Finset J))]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Copies (r : ℕ) := Fin r ⊕ Fin r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def twist {r : ℕ} : Copies r → ℂ →+* ℂ :=
  Sum.elim (fun _ => RingHom.id ℂ) (fun _ => starRingEnd ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem twist_norm {r : ℕ} (i : Copies r) (z : ℂ) : ‖twist i z‖ = ‖z‖ := by
  cases i <;> simp [twist]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem twist_real {r : ℕ} (i : Copies r) (x : ℝ) : twist i (x : ℂ) = x := by
  cases i <;> simp [twist]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem twist_prod (r : ℕ) (z : ℂ) :
    (∏ i : Copies r, twist i z) = (↑(‖z‖ ^ (2*r)) : ℂ) := by
  rw [Fintype.prod_sum_type]
  simp only [twist, Sum.elim_inl, Sum.elim_inr, RingHom.id_apply, prod_const, card_univ,
    Fintype.card_fin, ← mul_pow, Complex.mul_conj', Complex.ofReal_pow, pow_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def characteristic (ν : Y → ℝ) (χ : Y → ℝ) (G : J → X → Y → ℂ) (x : J → X) : ℂ :=
  ∑ y, ((ν y : ℂ) * (χ y : ℂ)) * ∏ j, G j (x j) y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def row (μ : X → ℝ) (G : X → Y → ℂ) {r : ℕ} (y : Copies r → Y) : ℂ :=
  ∑ x, (μ x : ℂ) * ∏ i, twist i (G x (y i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_exposed (μ : J → X → ℝ) (ν : Y → ℝ) (χ : Y → ℝ)
    (hν : ∀ y, 0 ≤ ν y) (hc : ∀ y, |χ y| ≤ 1)
    (G : J → X → Y → ℂ) (r : ℕ) :
    (∑ x, joint μ x * ‖characteristic ν χ G x‖ ^ (2*r)) ≤
      ∑ y : Copies r → Y, joint (fun _ => ν) y * ∏ j, ‖row (μ j) (G j) y‖ := by
  let A := ∑ x, joint μ x * ‖characteristic ν χ G x‖ ^ (2*r)
  have he : (A : ℂ) =
      ∑ y : Copies r → Y, (joint (fun _ => ν) y : ℂ) * (∏ i, (χ (y i) : ℂ)) *
        ∏ j, row (μ j) (G j) y := by
    refine Eq.trans ?_ (expose μ ν χ (fun (i : Copies r) j x y => twist i (G j x y)))
    unfold A
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_mul, ← twist_prod]
    simp only [characteristic, map_sum, map_mul, map_prod, twist_real]
  calc
    A ≤ ‖(A : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ _ := by
      rw [he]
      refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
      have hy : 0 ≤ joint (fun _ : Copies r => ν) y := joint_nonneg _ (fun _ => hν) _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy, norm_prod]
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => norm_nonneg _)
      exact mul_le_of_le_one_right hy (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hc _))
end
end Bounty.Regular82.Spectrum
end SourceSpectrumMoments
section SourceSpectrumWave
namespace Bounty.Regular82.Spectrum
open Finset Angle
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bit (p θ e : ℝ) : ℂ := b p θ + c p θ * (e : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_pos (p θ : ℝ) : bit p θ 1 = 2 * ↑p * wave θ := by
  simp [bit, b_add_c]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_neg (p θ : ℝ) : bit p θ (-1) = 2 * (1 - ↑p) := by
  simp [bit, ← sub_eq_add_neg, b_sub_c]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_bound (p θ e : ℝ) (he : |e| = 1) :
    ‖bit p θ e‖ ≤ 1 + |2 * p - 1| := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp he with h|h
  · rw [h, bit_pos, norm_mul, wave_norm, mul_one]
    have heq : 2 * (p : ℂ) = ↑(2 * p : ℝ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (2*p-1)], by linarith [le_abs_self (2*p-1)]⟩
  · rw [h, bit_neg]
    have heq : 2 * (1 - (p : ℂ)) = ↑(2 * (1-p) : ℝ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [le_abs_self (2*p-1)], by linarith [neg_le_abs (2*p-1)]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_wave (p θ φ e : ℝ) (he : |e| = 1) :
    bit p θ e = bit p φ e * wave (if e = 1 then θ - φ else 0) := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp he with h|h
  · rw [h, bit_pos, bit_pos, ite_eq_left rfl, mul_assoc _ (wave φ), ← wave_add]
    rw [show φ + (θ - φ) = θ by ring]
  · rw [h, bit_neg, bit_neg, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
    simp [wave]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wave_sum {J : Type*} (s : Finset J) (θ : J → ℝ) :
    (∏ j ∈ s, wave (θ j)) = wave (∑ j ∈ s, θ j) := by
  simp [wave, Complex.exp_sum, sum_mul]
variable {J : Type*} [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def amplification (p : J → ℝ) : ℝ := ∏ j, (1 + |2 * p j - 1|)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem amplification_nonneg (p : J → ℝ) : 0 ≤ amplification p :=
  prod_nonneg fun _ _ => by positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_prod_lip (p θ φ e : J → ℝ) (he : ∀ j, |e j| = 1)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ j, |θ j - φ j| ≤ δ) :
    ‖(∏ j, bit (p j) (θ j) (e j)) - ∏ j, bit (p j) (φ j) (e j)‖ ≤
      amplification p * (Fintype.card J * δ) := by
  let v (j : J) := if e j = 1 then θ j - φ j else 0
  let V := ∑ j, v j
  have hV : |V| ≤ Fintype.card J * δ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : J, δ := by
        refine sum_le_sum fun j _ => ?_
        unfold v
        split
        · exact h j
        · simpa using hd
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hw : ‖wave V - 1‖ ≤ |V| := by
    rw [wave, mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)
  have heq : (∏ j, bit (p j) (θ j) (e j)) =
      (∏ j, bit (p j) (φ j) (e j)) * wave V := by
    unfold V
    rw [← wave_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => bit_wave _ _ _ _ (he j)
  rw [heq, ← mul_sub_one, norm_mul, norm_prod]
  have ha : (∏ j, ‖bit (p j) (φ j) (e j)‖) ≤ amplification p :=
    prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => bit_bound _ _ _ (he j))
  exact mul_le_mul ha (hw.trans hV) (norm_nonneg _) (amplification_nonneg p)
variable {X Y : Type*} [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tilt (U : X → Y → ℝ) (p θ : J → ℝ) (j : J) (x : X) (y : Y) : ℂ :=
  bit (p j) (θ j) (U x y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characteristic_lip (ν : Y → ℝ) (χ : Y → ℝ)
    (hν : ∀ y, 0 ≤ ν y) (hn : ∑ y, ν y = 1) (hc : ∀ y, |χ y| ≤ 1)
    (U : X → Y → ℝ) (hu : ∀ x y, |U x y| = 1)
    (p θ φ : J → ℝ) (x : J → X)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ j, |θ j - φ j| ≤ δ) :
    ‖characteristic ν χ (tilt U p θ) x - characteristic ν χ (tilt U p φ) x‖ ≤
      amplification p * (Fintype.card J * δ) := by
  unfold characteristic
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y, ν y * (amplification p * (Fintype.card J * δ)) := by
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hν y)]
      exact mul_le_mul (mul_le_of_le_one_right (hν y) (hc y))
        (bit_prod_lip p θ φ (fun j => U (x j) y) (fun j => hu _ _) hd h)
        (norm_nonneg _) (hν y)
    _ = _ := by rw [← sum_mul, hn, one_mul]
end
end Bounty.Regular82.Spectrum
end SourceSpectrumWave
section SourceArcTuning
namespace Bounty.Regular82.Arc
noncomputable section
open Real Finset Bounty.Regular82.Fourier
variable {J : Type*} [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def width (q : J → ℝ) (R : ℝ) : ℝ :=
  (∑ j, |2*q j-1|) + √((Fintype.card J:ℝ) * R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def countShort (J : Type*) [Fintype J] (r : ℕ) : ℕ :=
  (univ.filter fun U : Finset J => U.card ≤ r).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Parameters (q : J → ℝ) (r s g u d : ℕ)
    (Q δ K η M₀ M ε R S : ℝ) : Prop where
  weight : 1 ≤ Q
  amp : Spectrum.amplification q ^ u ≤ K
  volume : ((countShort J r : ℝ)^u) ≤ K
  regular : exp (Q * width q S) / Q^(r+1) + (countShort J r:ℝ)*δ ≤ η
  marked : exp (Q * width q S)^u / Q^(r+1) + (countShort J r:ℝ)^u*δ ≤ η
  gap : d * (4/5:ℝ)^s + η ≤ ε
  moment : M₀ * exp (width q R)^g ≤ M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_nonneg (q : J → ℝ) (R : ℝ) : 0 ≤ width q R := by
  unfold width
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem amplification_le (q : J → ℝ) (R : ℝ) : Spectrum.amplification q ≤ exp (width q R) := by
  unfold Spectrum.amplification width
  apply le_trans _ (Real.exp_le_exp.mpr (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity)
    (fun j _ => by rw [add_comm]; exact Real.add_one_le_exp _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gap_tuning {X R : ℝ} {s d : ℕ} (hX : 2*(R+1) ≤ X)
    (hs : 20*(R+1) ≤ s) (hd : (d:ℝ) ≤ exp ((s:ℝ)/10)) :
    (d:ℝ) * (4/5:ℝ)^s + exp (-X/2) ≤ exp (-R) := by
  have hc : (4/5:ℝ) ≤ exp (-1/5) := by linarith [Real.add_one_le_exp (-1/5)]
  have h1 : (d:ℝ) * (4/5:ℝ)^s ≤ exp (-R-1) := by
    apply (mul_le_mul hd (pow_le_pow_left₀ (by norm_num) hc s) (by positivity) (by positivity)).trans
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hs, Nat.cast_nonneg (α := ℝ) s]
  have h2 : exp (-X/2) ≤ exp (-R-1) := Real.exp_le_exp.mpr (by linarith)
  have h3 : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (add_le_add h1 h2).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem term_tuning {X T W V : ℝ} {r u : ℕ} (hX : 20 ≤ X) (hu : u ≤ 3)
    (hT : 2*X ≤ (r+1:ℕ)*T) (hw : exp T * W ≤ X/4)
    (hv : V ≤ exp (X/50)) :
    exp (exp T * W)^u / exp T^(r+1) + V * exp (-X) ≤ exp (-X/2) := by
  have hu' : (u:ℝ) ≤ 3 := by exact_mod_cast hu
  have h1 : exp (exp T * W)^u / exp T^(r+1) ≤ exp (-X/2-1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
    linarith only [hT, hX, mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg u),
      mul_le_mul_of_nonneg_right hu' (show 0 ≤ X by linarith)]
  have h2 : V * exp (-X) ≤ exp (-X/2-1) := by
    apply (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have h3 : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (add_le_add h1 h2).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_power {X a : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (ha' : a ≤ exp (X/1000))
    {u : ℕ} (hu : u ≤ 3) : a^u ≤ exp (X/50) := by
  have hu' : (u:ℝ) ≤ 3 := by exact_mod_cast hu
  apply (pow_le_pow_left₀ ha ha' u).trans
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith only [hX, mul_le_mul_of_nonneg_right hu' hX]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tune (q : J → ℝ) {r s g u d : ℕ} {X T R S M₀ : ℝ}
    (hX : 20 ≤ X) (hT : 0 ≤ T) (hr : 2*X ≤ (r+1:ℕ)*T)
    (hu : u ≤ 3) (hS : exp T * width q S ≤ X/4)
    (hR : (g:ℝ)*width q R ≤ X/200) (hg : 1 ≤ g)
    (hXR : 2*(R+1) ≤ X) (hs : 20*(R+1) ≤ s)
    (hd : (d:ℝ) ≤ exp ((s:ℝ)/10))
    (hv : (countShort J r:ℝ) ≤ exp (X/1000)) (hM : M₀ ≤ exp (X/100)) :
    Parameters q r s g u d (exp T) (exp (-X)) (exp (X/50)) (exp (-X/2))
      M₀ (exp (X/50)) (exp (-R)) R S := by
  have hx : 0 ≤ X := by linarith
  have hp := marked_power hx (Nat.cast_nonneg _) hv hu
  refine ⟨Real.one_le_exp_iff.mpr hT, ?_, hp, ?_, term_tuning hX hu hr hS hp,
    gap_tuning hXR hs hd, ?_⟩
  · have h1 : width q R ≤ X/200 :=
      (le_mul_of_one_le_left (width_nonneg q R) (by exact_mod_cast hg : (1:ℝ) ≤ g)).trans hR
    apply (pow_le_pow_left₀ (Spectrum.amplification_nonneg q)
      (amplification_le q R) u).trans
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hu' : (u:ℝ) ≤ 3 := by exact_mod_cast hu
    linarith only [hx, h1, mul_le_mul_of_nonneg_right hu' (width_nonneg q R)]
  · have hv' : (countShort J r:ℝ) ≤ exp (X/50) :=
      hv.trans (Real.exp_le_exp.mpr (by linarith))
    simpa only [pow_one] using term_tuning (u := 1) hX (by decide) hr hS hv'
  · apply (mul_le_mul_of_nonneg_right hM (pow_nonneg (exp_pos _).le _)).trans
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith
end
end Bounty.Regular82.Arc
end SourceArcTuning
section SourceSpectrumFamily
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pivots (A : Finset (Finset J)) (P : Finset J) : Prop :=
  ∀ i ∈ P, ∃ S ∈ A, P ∩ S = {i}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem support_count (A : Finset (Finset J)) (u : ℕ)
    (h : ∀ S ∈ A, S.card ≤ u) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (A.card : ℝ) * q ^ u ≤ (q + 1) ^ Fintype.card J := by
  calc
    _ = ∑ _S ∈ A, q ^ u := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ A, q ^ S.card :=
      sum_le_sum fun S hS => pow_le_pow_of_le_one hq hq' (h S hS)
    _ ≤ ∑ S ∈ (univ : Finset J).powerset, q ^ S.card := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun _ _ => mem_powerset.mpr (subset_univ _)
      · exact fun _ _ _ => by positivity
    _ = _ := by
      simpa using (prod_add_one (f := fun _ : J => q) univ).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivot_count (A : Finset (Finset J)) (u : ℕ)
    (h : ∀ P, P.card = u → ¬ pivots A P) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (A.card : ℝ) * q ^ u ≤ (q + 1) ^ Fintype.card J := by
  have hcard : (A.card : ℝ) ≤ A.shatterer.card := by
    exact_mod_cast card_le_card_shatterer A
  refine (mul_le_mul_of_nonneg_right hcard (pow_nonneg hq u)).trans
    (support_count A.shatterer u ?_ hq hq')
  intro S hS
  by_contra! hh
  obtain ⟨P, hp, hc⟩ := exists_subset_card_eq hh.le
  have hP : A.Shatters P := (mem_shatterer.mp hS).mono_right hp
  exact h P hc fun _ hi => hP.exists_inter_eq_singleton hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivot_poly (A : Finset (Finset J)) (u : ℕ)
    (h : ∀ P, P.card = u → ¬ pivots A P) :
    (A.card : ℝ) ≤ Real.exp 1 * (Fintype.card J + 1 : ℝ) ^ u := by
  let n := (Fintype.card J : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hp : 0 < n + 1 := by linarith
  have hh := pivot_count A u h (inv_nonneg.mpr hp.le)
    (inv_le_one_of_one_le₀ (show 1 ≤ n + 1 by linarith))
  rw [inv_pow, ← div_eq_mul_inv] at hh
  refine (div_le_iff₀ (pow_pos hp u)).mp (hh.trans ?_)
  calc
    _ ≤ (Real.exp (n + 1)⁻¹) ^ Fintype.card J :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ ≤ Real.exp 1 := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, ← div_eq_mul_inv, div_le_iff₀ hp]
      change n ≤ 1 * (n + 1)
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivot_exp (A : Finset (Finset J)) (u : ℕ)
    (h : ∀ P, P.card = u → ¬ pivots A P) {d : ℝ} (hd : 0 ≤ d) :
    (A.card : ℝ) ≤ Real.exp (Fintype.card J * Real.exp (-d) + u * d) := by
  have hh := pivot_count A u h (Real.exp_pos (-d)).le
    (Real.exp_le_one_iff.mpr (by linarith))
  rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg, ← div_eq_mul_inv] at hh
  rw [Real.exp_add, ← div_le_iff₀ (Real.exp_pos _)]
  refine hh.trans ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
end
end Bounty.Regular82.Spectrum
end SourceSpectrumFamily
section SourceSupport82Budget
namespace Bounty.Regular82.Support82
open Finset Filter Real Spectrum
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Budget (A ξ δ L : ℝ) (g u r : ℕ) : Prop where
  Apos : 0 < A
  ξpos : 0 < ξ
  δpos : 0 < δ
  δsmall : δ ≤ ξ / 100
  moment : g * δ ≤ ξ / 100
  many : 12 * A + 2 * ξ ≤ u * ξ
  large : 1 ≤ L
  cutoff : 2 ≤ r
  sparse : ∃ d : ℝ, 0 ≤ d ∧ 2 * A * L * exp (-d) + 10 * r * d ≤ δ * L / 1000
  linear : 2 * A * L + L ≤ exp (ξ * L / 100)
  poly : exp 1 * (2 * A * L + 1)^u + 1 ≤ L^(u+1)
variable {A ξ δ L : ℝ} {g u r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_delta (g : ℕ) (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ξ / 100 ∧ g * δ ≤ ξ / 100 := by
  refine ⟨ξ / 100 / (g + 1), by positivity, ?_, ?_⟩
  · exact div_le_self (by positivity) (by simp)
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hξ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_sparse (hA : 0 < A) (hδ : 0 < δ) :
    ∃ α : ℝ, 0 < α ∧ ∀ L : ℝ, 0 ≤ L →
      ∃ d : ℝ, 0 ≤ d ∧ 2 * A * L * exp (-d) + 10 * (⌊α * L⌋₊ : ℝ) * d ≤ δ * L / 1000 := by
  let d := 4000 * A / δ
  have hd : 0 < d := by unfold d; positivity
  let α := δ / (20000 * d)
  have hα : 0 < α := by unfold α; positivity
  refine ⟨α, hα, fun L hL => ⟨d, hd.le, ?_⟩⟩
  have hdec : exp (-d) ≤ 1 / d := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hd ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp d))
  calc
    _ ≤ 2 * A * L * (1 / d) + 10 * (α * L) * d := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = _ := by
      have he : α * d = δ / 20000 := by unfold α; field_simp
      have he' : A / d = δ / 4000 := by unfold d; field_simp
      linear_combination 10 * L * he + 2 * L * he'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linear_exp (hξ : 0 < ξ) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, B * L ≤ exp (ξ * L / 100) := by
  have ht : Tendsto (fun L : ℝ => ξ * L / 100) atTop atTop := by
    exact (tendsto_id.const_mul_atTop hξ).atTop_div_const (by norm_num)
  filter_upwards [(ht.eventually (eventually_gt_atTop 0)),
    ((tendsto_exp_div_pow_atTop 1).comp ht).eventually
      (eventually_ge_atTop (100 * B / ξ))] with L hL h
  simp only [Function.comp_apply, pow_one] at h
  refine le_trans ?_ ((le_div_iff₀ hL).mp h)
  exact le_of_eq (by field_simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_poly (hA : 0 < A) (u : ℕ) :
    ∀ᶠ L : ℝ in atTop, exp 1 * (2 * A * L + 1)^u + 1 ≤ L^(u+1) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (exp 1 * (2 * A + 1)^u + 1)] with L hL hb
  calc
    _ ≤ exp 1 * ((2 * A + 1) * L)^u + L^u := by
      have hx : 0 < L := lt_of_lt_of_le zero_lt_one hL
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) (by linarith only [hL]) u) (exp_pos _).le) (one_le_pow₀ hL)
    _ = (exp 1 * (2 * A + 1)^u + 1) * L^u := by rw [mul_pow]; ring
    _ ≤ L * L^u := mul_le_mul_of_nonneg_right hb (pow_nonneg (zero_le_one.trans hL) _)
    _ = _ := (pow_succ' L u).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_budget (hA : 0 < A) (hξ : 0 < ξ) (hδ : 0 < δ) (hd : δ ≤ ξ / 100)
    (hg : g * δ ≤ ξ / 100) :
    ∃ (α : ℝ) (u : ℕ), 0 < α ∧ ∀ᶠ L : ℝ in atTop, Budget A ξ δ L g u ⌊α * L⌋₊ := by
  obtain ⟨α, hα, hs⟩ := choose_sparse hA hδ
  obtain ⟨u, hu⟩ := exists_nat_ge ((12 * A + 2 * ξ) / ξ)
  refine ⟨α, u, hα, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 / α),
    linear_exp hξ (2 * A + 1), eventually_poly hA u] with L hL hαL hl hp
  refine ⟨hA, hξ, hδ, hd, hg, (div_le_iff₀ hξ).mp hu, hL,
    Nat.le_floor ?_, hs L (zero_le_one.trans hL), ?_, hp⟩
  · push_cast
    rw [mul_comm]
    exact (div_le_iff₀ hα).mp hαL
  · linarith only [hl]
end
end Bounty.Regular82.Support82
end SourceSupport82Budget
section SourceSupport82Card
namespace Bounty.Regular82.Support82
open Finset Real Spectrum
open scoped Classical
noncomputable section
variable {I J H Z : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] [Fintype Z]
  {A ξ δ L : ℝ} {g u r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spectrum_size (a : I → Z → ℝ)
    (ht : (Fintype.card I : ℝ) ≤ exp (ξ * L / 100))
    (hm : ∀ i, ∑ z, |a i z|^g ≤ exp (ξ * L / 100))
    (hg : g * δ ≤ ξ / 100) (hL : 0 ≤ L) :
    ((large a (exp (-(δ * L)))).card : ℝ) ≤ exp (3 * ξ * L / 100) := by
  refine le_of_mul_le_mul_right ((card_large a (exp_pos _).le g hm).trans ?_)
    (pow_pos (exp_pos (-(δ * L))) g)
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hg hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_supports (F : Finset (Finset J)) (hF : ∀ s ∈ F, s.card ≤ 10 * r)
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hs : ∃ d : ℝ, 0 ≤ d ∧ 2 * A * L * exp (-d) + 10 * r * d ≤ δ * L / 1000) :
    (F.card : ℝ) ≤ exp (δ * L / 1000) := by
  obtain ⟨d, hd, h⟩ := hs
  have hb := support_count F (10 * r) hF (exp_pos (-d)).le (exp_le_one_iff.mpr (by linarith))
  refine le_of_mul_le_mul_right (hb.trans ?_) (pow_pos (exp_pos _) _)
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
  push_cast
  linarith only [h, mul_le_mul_of_nonneg_right hk (exp_pos (-d)).le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_size (a : I → Z → ℝ) (τ : ℝ)
    (ha : ((large a τ).card : ℝ) ≤ exp (3 * ξ * L / 100))
    (hc : (((univ.filter fun s : Finset J => s.card ≤ 2 * r)).card : ℝ) ≤ exp (δ * L / 1000))
    (hδ : δ ≤ ξ / 100) (hξ : 0 ≤ ξ) (hL : 0 ≤ L) :
    ((large a τ ×ˢ large a τ ×ˢ (univ.filter fun s : Finset J => s.card ≤ 2 * r)).card : ℝ) ≤ exp (ξ * L / 8) := by
  simp only [card_product, Nat.cast_mul]
  refine (mul_le_mul ha (mul_le_mul ha hc (by positivity) (by positivity)) (by positivity)
    (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hδ hL, mul_nonneg hξ hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_size (a : I → Z → ℝ) (τ : ℝ)
    (ha : ((large a τ).card : ℝ) ≤ exp (3 * ξ * L / 100))
    (hc : (((univ.filter fun s : Finset J => s.card ≤ 2 * r)).card : ℝ) ≤ exp (δ * L / 1000))
    (hH : Fintype.card H ≤ 3)
    (hδ : δ ≤ ξ / 100) (hd : 0 ≤ δ) (hL : 0 ≤ L) :
    ((large a τ ×ˢ Fintype.piFinset (fun _ : H => (univ.filter fun s : Finset J => s.card ≤ 2 * r))).card : ℝ) ≤ exp (ξ * L / 8) := by
  simp only [card_product, Fintype.card_piFinset, prod_const, card_univ,
    Nat.cast_mul, Nat.cast_pow]
  have hh : 1 ≤ exp (δ * L / 1000) := one_le_exp_iff.mpr (by positivity)
  refine (mul_le_mul ha ((pow_le_pow_left₀ (by positivity) hc _).trans
    (pow_le_pow_right₀ hh hH)) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hδ hL, mul_nonneg hd hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem family_bound (F : Finset (Finset J)) (h : ℕ)
    (hp : (F.card : ℝ) ≤ exp 1 * (Fintype.card J + 1 : ℝ)^u)
    (hs : ∀ U ∈ F, U.Nonempty → h ≤ U.card)
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hb : exp 1 * (2 * A * L + 1)^u + 1 ≤ L^(u+1)) :
    ∅ ∈ insert ∅ F ∧ ((insert ∅ F).card : ℝ) ≤ L^(u+1) ∧
      ∀ U ∈ insert ∅ F, U ≠ ∅ → h ≤ U.card := by
  refine ⟨mem_insert_self _ _, ?_, ?_⟩
  · have hi : ((insert ∅ F).card : ℝ) ≤ F.card + 1 := by
      exact_mod_cast card_insert_le ∅ F
    have hf := hp
    refine hi.trans (le_trans (add_le_add_left hf _) (le_trans ?_ hb))
    gcongr
  · intro U hU hn
    exact hs U ((mem_insert.mp hU).resolve_left hn)
      (nonempty_iff_ne_empty.mpr hn)
end
end Bounty.Regular82.Support82
end SourceSupport82Card
section SourceSupport82Cost
namespace Bounty.Regular82.Support82
open Real
noncomputable section
variable {A ξ δ L R d : ℝ} {u k : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivot_cost {n : ℝ} (hn : n ≤ exp (ξ * L / 8)) (hR : 0 ≤ R)
    (hr : R ≤ exp (-(ξ * L))) (hd : δ ≤ ξ / 100) (hξ : 0 ≤ ξ) (hL : 0 ≤ L) :
    n * (R / exp (-(δ * L)) ^ 2) ≤ exp (-(ξ * L) / 2 - ξ * L / 100) := by
  refine (mul_le_mul hn (div_le_div_of_nonneg_right hr (by positivity))
    (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_sub, ← exp_add, exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hd hL, mul_nonneg hξ hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_cost {n : ℝ} (hn : n ≤ exp (ξ * L / 8)) (hR : 0 ≤ R)
    (hr : R ≤ exp (-(2 * ξ * L))) (hd : δ ≤ ξ / 100) (hξ : 0 ≤ ξ) (hL : 0 ≤ L) :
    n * (R / exp (-(δ * L)) ^ 2) ≤ exp (-(ξ * L) / 2) := by
  have h := mul_nonneg hξ hL
  have hr' := hr.trans (exp_le_exp.mpr (show -(2 * ξ * L) ≤ -(ξ * L) by linarith only [h]))
  exact (pivot_cost hn hR hr' hd hξ hL).trans (exp_le_exp.mpr (by linarith only [h]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_cost {n : ℝ} (hn0 : 0 ≤ n) (hn : n ≤ exp (ξ * L / 8))
    (hR : 0 ≤ R) (hr : R ≤ exp (-(2 * ξ * L))) (hden : d ≤ ξ * L)
    (hd : δ ≤ ξ / 100) (hξ : 0 ≤ ξ) (hL : 0 ≤ L)
    (hk : (k : ℝ) ≤ exp (ξ * L / 100)) (hu : 12 * A + 2 * ξ ≤ u * ξ) :
    (k.choose u : ℝ) * (n * ((exp d * R) / exp (-(δ * L)) ^ 2)) ^ u ≤
      exp (-6 * (A * L) - ξ * L) := by
  have hr' : exp d * R ≤ exp (-(ξ * L)) := by
    refine (mul_le_mul_of_nonneg_left hr (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith only [hden]
  have hp := pivot_cost hn (by positivity) hr' hd hξ hL
  have hc : (k.choose u : ℝ) ≤ (k : ℝ)^u := by exact_mod_cast Nat.choose_le_pow k u
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hk hp (by positivity) (exp_pos _).le) _).trans ?_
  rw [← exp_add, ← exp_nat_mul, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hu hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem all_local {n : ℝ} (hn : n ≤ exp (ξ * L / 4)) (hA : 0 < A) :
    n * exp (-(ξ * L) / 2) ≤ exp (-((ξ / (4 * A)) * (A * L))) := by
  refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  exact le_of_eq (by field_simp; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem all_global {n q : ℝ} (hn : n ≤ exp (ξ * L / 4)) (hξ : 0 ≤ ξ)
    (hL : 0 ≤ L) (hK : 1 ≤ A * L) (hq : q ≤ exp (-5 * (A * L))) :
    n * exp (-6 * (A * L) - ξ * L) + q ≤ exp (-4 * (A * L)) := by
  have he : n * exp (-6 * (A * L) - ξ * L) ≤ exp (-5 * (A * L)) := by
    refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith only [hK, mul_nonneg hξ hL]
  refine (add_le_add he hq).trans ?_
  rw [← two_mul]
  have hh : 2 ≤ exp (A * L) := by linarith only [hK, add_one_le_exp (A * L)]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith
end
end Bounty.Regular82.Support82
end SourceSupport82Cost
section SourceSpectrumPivot
namespace Bounty.Regular82.Spectrum
open Finset Function
open scoped Classical
noncomputable section
variable {I X D : Type*} [Fintype I] [DecidableEq I] [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def family (D₀ : Finset D) (S : D → Finset I)
    (E : D → (I → X) → Prop) (x : I → X) : Finset (Finset I) :=
  (D₀.filter fun d => E d x).image S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_family (D₀ : Finset D) (S : D → Finset I)
    (E : D → (I → X) → Prop) (x : I → X) (U : Finset I) :
    U ∈ family D₀ S E x ↔ ∃ d ∈ D₀, E d x ∧ S d = U := by
  simp only [family, mem_image, mem_filter, and_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivots_iff (D₀ : Finset D) (S : D → Finset I)
    (E : D → (I → X) → Prop) (x : I → X) (P : Finset I) :
    pivots (family D₀ S E x) P ↔
    ∀ i ∈ P, ∃ d ∈ D₀, P ∩ S d = {i} ∧ E d x := by
  constructor
  · intro h i hi
    obtain ⟨U, hu, hint⟩ := h i hi
    obtain ⟨d, hd, he, rfl⟩ := (mem_family _ _ _ _ _).mp hu
    exact ⟨d, hd, hint, he⟩
  · intro h i hi
    obtain ⟨d, hd, hint, he⟩ := h i hi
    exact ⟨_, (mem_family _ _ _ _ _).mpr ⟨d, hd, he, rfl⟩, hint⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivot_test (μ : I → X → ℝ) (hμ : ∀ i x, 0 ≤ μ i x)
    (hn : ∀ i, ∑ x, μ i x = 1)
    (D₀ : Finset D) (S : D → Finset I) (E : D → (I → X) → Prop)
    (T : Finset I) (hT : ∀ d ∈ D₀, Disjoint (S d) T)
    {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ d ∈ D₀, ∀ i ∈ S d, ∀ x : I → X, mass (μ i) (fun y => E d (update x i y)) ≤ b)
    (ho : ∀ d ∈ D₀, ∀ i ∉ S d, i ∉ T → ∀ (x : I → X) y, E d (update x i y) → E d x)
    (P : Finset I) :
    mass (joint μ) (fun x => pivots (family D₀ S E x) P) ≤ (D₀.card * b) ^ P.card := by
  by_cases h : Disjoint P T
  · simp_rw [pivots_iff]
    refine mass_inter μ hμ hn P (fun i x => ∃ d ∈ D₀, P ∩ S d = {i} ∧ E d x)
      (by positivity) ?_ ?_
    · intro i hiP x
      refine mass_union (μ i) (hμ i) D₀
        (fun d y => P ∩ S d = {i} ∧ E d (update x i y)) ?_
      intro d hd
      by_cases he : P ∩ S d = {i}
      · have hiS := (mem_inter.mp (show i ∈ P ∩ S d by rw [he]; simp)).2
        simpa only [he, true_and] using hi d hd i hiS x
      · simp [mass, he, hb]
    · rintro i hiP j hjP hji x y ⟨d, hd, hdP, he⟩
      have hnot : i ∉ S d := by
        intro hiS
        have hmem := mem_inter.mpr ⟨hiP, hiS⟩
        rw [hdP, mem_singleton] at hmem
        exact hji hmem.symm
      exact ⟨d, hd, hdP, ho d hd i hnot (disjoint_left.mp h hiP) x y he⟩
  · have hempty : ∀ x, ¬ pivots (family D₀ S E x) P := by
      intro x hp
      apply h
      refine disjoint_left.mpr ?_
      intro i hiP hiT
      obtain ⟨d, hd, hint, _⟩ := (pivots_iff _ _ _ _ _).mp hp i hiP
      have hiS := (mem_inter.mp (show i ∈ P ∩ S d by rw [hint]; simp)).2
      exact disjoint_left.mp (hT d hd) hiS hiT
    simp only [mass, hempty, ite_false, sum_const_zero]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivot_tail (μ : I → X → ℝ) (hμ : ∀ i x, 0 ≤ μ i x)
    (hn : ∀ i, ∑ x, μ i x = 1)
    (D₀ : Finset D) (S : D → Finset I) (E : D → (I → X) → Prop)
    (T : Finset I) (hT : ∀ d ∈ D₀, Disjoint (S d) T)
    {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ d ∈ D₀, ∀ i ∈ S d, ∀ x : I → X, mass (μ i) (fun y => E d (update x i y)) ≤ b)
    (ho : ∀ d ∈ D₀, ∀ i ∉ S d, i ∉ T → ∀ (x : I → X) y, E d (update x i y) → E d x)
    (u : ℕ) :
    mass (joint μ) (fun x => ∃ P : Finset I, P.card = u ∧ pivots (family D₀ S E x) P)
      ≤ (Fintype.card I).choose u * (D₀.card * b) ^ u := by
  have hh := mass_union (joint μ) (joint_nonneg μ hμ) (univ.powersetCard u)
    (fun P x => pivots (family D₀ S E x) P) (b := (D₀.card * b) ^ u)
    (fun P hP => by
      have hc := mem_powersetCard_univ.mp hP
      simpa only [hc] using pivot_test μ hμ hn D₀ S E T hT hb hi ho P)
  simpa using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem direct_tail (μ : I → X → ℝ) (hμ : ∀ i x, 0 ≤ μ i x)
    (hn : ∀ i, ∑ x, μ i x = 1)
    (D₀ : Finset D) (S : D → Finset I) (E : D → (I → X) → Prop)
    {b : ℝ}
    (hi : ∀ d ∈ D₀, ∀ i ∈ S d, ∀ x : I → X, mass (μ i) (fun y => E d (update x i y)) ≤ b)
    (u : ℕ) :
    mass (joint μ) (fun x => ∃ U ∈ family D₀ S E x, U.Nonempty ∧ U.card < u)
      ≤ (D₀.filter (fun d => (S d).Nonempty ∧ (S d).card < u)).card * b := by
  refine (mass_mono _ (joint_nonneg μ hμ) ?_).trans
    (mass_union _ (joint_nonneg μ hμ) _ E ?_)
  · rintro x ⟨U, hu, hn', hcard⟩
    obtain ⟨d, hd, he, rfl⟩ := (mem_family _ _ _ _ _).mp hu
    exact ⟨d, mem_filter.mpr ⟨hd, hn', hcard⟩, he⟩
  · intro d hd
    obtain ⟨hd', ⟨i, hiS⟩, _⟩ := mem_filter.mp hd
    have he : mass (joint μ) (E d) = ∑ x, joint μ x * (if E d x then 1 else 0) := by
      simp [mass]
    rw [he, resample μ i (hn i) (fun x => if E d x then 1 else 0)]
    calc
      _ ≤ ∑ x, joint μ x * b := by
        apply sum_le_sum
        intro x _
        refine mul_le_mul_of_nonneg_left ?_ (joint_nonneg μ hμ x)
        simpa [mass] using hi d hd' i hiS x
      _ = b := by rw [← sum_mul, joint_sum μ hn, one_mul]
end
end Bounty.Regular82.Spectrum
end SourceSpectrumPivot
section SourceSpectrumMarked
namespace Bounty.Regular82.Spectrum
open Finset Function
open scoped Classical
noncomputable section
variable {I J X Y D : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def score (ν : J → Y → ℝ) (U : X → Y → ℝ) (S : J → Finset I)
    (f : (I → X) → (J → Y) → ℝ) (x : I → X) : ℝ :=
  ∑ y : J → Y, joint ν y * (f x y * ∏ j, ∏ i ∈ S j, U (x i) (y j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def outside (T : Finset I) (S : J → Finset I) : Finset I := univ.biUnion S \ T
omit [Fintype I] [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem score_local (ν : J → Y → ℝ) (U : X → Y → ℝ) (T : Finset I)
    (S : J → Finset I) (f : (I → X) → (J → Y) → ℝ)
    (hf : ∀ i ∉ T, ∀ x u y, f (update x i u) y = f x y)
    (i : I) (hi : i ∉ outside T S) (hiT : i ∉ T) (x : I → X) (u : X) :
    score ν U S f (update x i u) = score ν U S f x := by
  unfold score
  refine sum_congr rfl fun y _ => ?_
  rw [hf i hiT]
  have he (j : J) (l : I) (hl : l ∈ S j) : l ≠ i := by
    rintro rfl
    exact hi (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j, mem_univ _, hl⟩, hiT⟩)
  congr 2
  exact prod_congr rfl fun j _ => prod_congr rfl fun l hl => by rw [update_of_ne (he j l hl)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem score_pivot (μ : X → ℝ) (ν : J → Y → ℝ) (U : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ j y, 0 ≤ ν j y) (hn : ∀ j, ∑ y, ν j y = 1)
    (hu : ∀ x y, |U x y| ≤ 1)
    (T : Finset I) (S : J → Finset I) (f : (I → X) → (J → Y) → ℝ)
    (hf : ∀ i ∉ T, ∀ x u y, f (update x i u) y = f x y)
    (hb : ∀ x y, |f x y| ≤ 1)
    {R : ℝ} (hr : 0 ≤ R) (hop : ∀ j, op μ (ν j) U R)
    (i : I) (hi : i ∈ outside T S) (x : I → X) :
    energy μ (fun u => score ν U S f (update x i u)) ≤ R := by
  obtain ⟨hio, hiT⟩ := mem_sdiff.mp hi
  obtain ⟨j, _, hij⟩ := mem_biUnion.mp hio
  let b : X → (J → Y) → ℝ := fun u y =>
    ∏ l ∈ univ.erase j, ∏ k ∈ S l, U (update x i u k) (y l)
  let g : (J → Y) → Y → ℝ := fun y v =>
    f x (update y j v) * ∏ k ∈ (S j).erase i, U (x k) v
  have hb' : ∀ u y, |b u y| ≤ 1 := by
    intro u y
    simp only [b, Finset.abs_prod]
    refine prod_le_one₀ (fun _ _ => prod_nonneg fun _ _ => abs_nonneg _) (fun _ _ => ?_)
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hu _ _)
  have hg : ∀ y v, |g y v| ≤ 1 := by
    intro y v
    dsimp only [g]
    rw [abs_mul, Finset.abs_prod]
    exact (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun _ _ => hu _ _))).trans (hb _ _)
  have he (u : X) : score ν U S f (update x i u) =
      ∑ y, joint ν y * (b u y * act (ν j) U (g y) u) := by
    unfold score
    rw [resample ν j (hn j)]
    refine sum_congr rfl fun y _ => ?_
    apply congrArg (joint ν y * ·)
    unfold act
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [hf i hiT, ← mul_prod_erase _ _ (mem_univ j), update_self,
      ← mul_prod_erase _ _ hij, update_self]
    have h1 : (∏ l ∈ univ.erase j, ∏ k ∈ S l, U (update x i u k) (update y j v l)) = b u y :=
      prod_congr rfl fun l hl => by rw [update_of_ne (mem_erase.mp hl).1]
    have h2 : (∏ k ∈ (S j).erase i, U (update x i u k) v) =
        ∏ k ∈ (S j).erase i, U (x k) v :=
      prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]
    rw [h1, h2]
    unfold g
    ring
  simp_rw [he]
  exact (hop j).mixture hμ (hν j) (hn j) hr (joint ν) (joint_nonneg ν hν)
    (joint_sum ν hn) b hb' g hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_bounds
    (μ : I → X → ℝ) (ν : J → Y → ℝ) (U : X → Y → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hm : ∀ i, ∑ x, μ i x = 1)
    (hν : ∀ j y, 0 ≤ ν j y) (hn : ∀ j, ∑ y, ν j y = 1)
    (hu : ∀ x y, |U x y| ≤ 1)
    (D₀ : Finset D) (T : Finset I) (S : D → J → Finset I)
    (f : D → (I → X) → (J → Y) → ℝ)
    (hf : ∀ d ∈ D₀, ∀ i ∉ T, ∀ x u y, f d (update x i u) y = f d x y)
    (hb : ∀ d ∈ D₀, ∀ x y, |f d x y| ≤ 1)
    {R τ : ℝ} (hr : 0 ≤ R) (hτ : 0 < τ) (hop : ∀ i j, op (μ i) (ν j) U R)
    (h u : ℕ) :
    let W := fun d => outside T (S d)
    let A := family D₀ W (fun d x => τ < |score ν U (S d) (f d) x|)
    mass (joint μ) (fun x => ∃ V ∈ A x, V.Nonempty ∧ V.card < h)
        ≤ (D₀.filter (fun d => (W d).Nonempty ∧ (W d).card < h)).card * (R / τ^2) ∧
    mass (joint μ) (fun x => ∃ P : Finset I, P.card = u ∧ pivots (A x) P)
        ≤ (Fintype.card I).choose u * (D₀.card * (R / τ^2)) ^ u := by
  intro W A
  let E := fun d x => τ < |score ν U (S d) (f d) x|
  have hi : ∀ d ∈ D₀, ∀ i ∈ W d, ∀ x : I → X,
      mass (μ i) (fun y => E d (update x i y)) ≤ R / τ^2 := by
    intro d hd i hi x
    exact mass_tail _ (hμ i) (fun y => score ν U (S d) (f d) (update x i y)) hτ
      (score_pivot _ ν U (hμ i) hν hn hu T (S d) (f d) (hf d hd) (hb d hd)
        hr (hop i) i hi x)
  refine ⟨direct_tail _ hμ hm D₀ W E hi h,
    pivot_tail _ hμ hm D₀ W E T ?_ (by positivity) hi ?_ u⟩
  · intro d _
    exact disjoint_left.mpr fun i h₁ h₂ => (mem_sdiff.mp h₁).2 h₂
  · intro d hd i hi hiT x y
    dsimp [E]
    rw [score_local ν U T (S d) (f d) (hf d hd) i hi hiT x y]
    exact id
end
end Bounty.Regular82.Spectrum
end SourceSpectrumMarked
section SourceSpectrumDescriptors
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical
noncomputable section
variable {I J Z H Y X F : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype Z] [Fintype H] [DecidableEq H] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def supports (J : Type*) [Fintype J] [DecidableEq J] (r : ℕ) : Finset (Finset J) :=
  univ.filter fun s => s.card ≤ 2*r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def regularChoices (J : Type*) [Fintype J] [DecidableEq J]
    (a : I → Z → ℝ) (τ : ℝ) (r : ℕ) : Finset (Z × Z × Finset J) :=
  large a τ ×ˢ large a τ ×ˢ supports J r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markedChoices (J H : Type*) [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    (a : I → Z → ℝ) (τ : ℝ) (r : ℕ) : Finset (Z × (H → Finset J)) :=
  large a τ ×ˢ Fintype.piFinset (fun _ : H => supports J r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def regularField [Add Z] (χ : Z → F → ℝ) (p : Y → F) (d : Z × Z × Finset J)
    (_x : J → X) (y : Unit → Y) : ℝ := χ (d.1 + d.2.1) (p (y ()))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markedField (χ : Z → F → ℝ) (p : Y → F) (f : (J → X) → (H → Y) → ℝ)
    (d : Z × (H → Finset J)) (x : J → X) (y : H → Y) : ℝ :=
  f x y * ∏ h, χ d.1 (p (y h))
omit [Fintype J] [DecidableEq J] [Fintype Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regularScore [Add Z] (χ : Z → F → ℝ) (p : Y → F)
    (ν : Y → ℝ) (U : X → Y → ℝ) (x : J → X) (d : Z × Z × Finset J) :
    score (fun _ => ν) U (fun _ : Unit => d.2.2) (regularField χ p d) x =
    ∑ y, ν y * (χ (d.1 + d.2.1) (p y) * ∏ j ∈ d.2.2, U (x j) y) := by
  unfold score
  refine Fintype.sum_equiv (Equiv.funUnique Unit Y) _ _ ?_
  intro y
  simp [regularField, joint]
omit [Fintype J] [DecidableEq J] [Fintype Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem markedScore (χ : Z → F → ℝ) (p : Y → F)
    (ν : H → Y → ℝ) (U : X → Y → ℝ) (f : (J → X) → (H → Y) → ℝ)
    (x : J → X) (d : Z × (H → Finset J)) :
    score ν U d.2 (markedField χ p f d) x =
      ∑ y : H → Y, joint ν y * f x y *
        ∏ h, (χ d.1 (p (y h)) * ∏ j ∈ d.2 h, U (x j) (y h)) := by
  unfold score markedField
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib]
  ring
omit [Fintype J] [DecidableEq J] [Fintype Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regularScore_full [Add Z] (χ : Z → F → ℝ) (p : Y → F)
    (hχ : ∀ z x, |χ z x| = 1)
    (ν : Y → ℝ) (hn : ∑ y, ν y = 1) (U : X → Y → ℝ)
    (x : J → X) (d : Z × Z × Finset J)
    (b : ℝ) (hb : |b| = 1)
    (he : ∀ y, ∏ j ∈ d.2.2, U (x j) y = b * χ (d.1 + d.2.1) (p y)) :
    |score (fun _ => ν) U (fun _ : Unit => d.2.2) (regularField χ p d) x| = 1 := by
  rw [regularScore]
  have hsq (z : Z) (y : Y) : χ z (p y) ^ 2 = 1 := by
    rw [← sq_abs, hχ, one_pow]
  have h (y : Y) : χ (d.1 + d.2.1) (p y) * (∏ j ∈ d.2.2, U (x j) y) = b := by
    rw [he, mul_left_comm, ← sq, hsq, mul_one]
  simp_rw [h]
  rw [← sum_mul, hn, one_mul, hb]
end
end Bounty.Regular82.Spectrum
end SourceSpectrumDescriptors
section SourceSupport82
namespace Bounty.Regular82.Support82
open Finset Real Spectrum
open scoped Classical
noncomputable section
namespace Budget
variable {I J H Z : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] [Fintype Z]
  {A ξ δ L R d : ℝ} {g u r : ℕ}
  (b : Budget A ξ δ L g u r)
include b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Lpos : 0 < L := zero_lt_one.trans_le b.large
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem threshold : exp (-(δ * L)) < 1 := exp_lt_one_iff.mpr
  (neg_lt_zero.mpr (mul_pos b.δpos b.Lpos))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_count {m : ℕ} (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hm : m ≤ 10 * r) :
    ((univ.filter fun s : Finset J => s.card ≤ m).card : ℝ) ≤ exp (δ * L / 1000) :=
  small_supports _ (fun _ hs => (mem_filter.mp hs).2.trans hm) hk b.sparse
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem support_size (hk : (Fintype.card J : ℝ) ≤ 2 * A * L) :
    ((supports J r).card : ℝ) ≤ exp (δ * L / 1000) :=
  b.short_count hk (by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_size (a : I → Z → ℝ) (ht : (Fintype.card I : ℝ) ≤ L)
    (hm : ∀ i, ∑ z, |a i z|^g ≤ exp (ξ * L / 100)) :
    ((Spectrum.large a (exp (-(δ * L)))).card : ℝ) ≤ exp (3 * ξ * L / 100) := by
  refine spectrum_size a (ht.trans (le_trans ?_ b.linear)) hm b.moment b.Lpos.le
  exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) b.Apos.le) b.Lpos.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem costs {D : Type*} (descriptors : Finset D)
    (hc : (descriptors.card : ℝ) ≤ exp (ξ * L / 8))
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hR : 0 ≤ R) (hr : R ≤ exp (-(2 * ξ * L))) (hden : d ≤ ξ * L) :
    descriptors.card * (R / exp (-(δ * L)) ^ 2) ≤ exp (-(ξ * L) / 2) ∧
    (Fintype.card J).choose u * (descriptors.card * (exp d * R / exp (-(δ * L)) ^ 2)) ^ u ≤
      exp (-6 * (A * L) - ξ * L) :=
  ⟨local_cost hc hR hr b.δsmall b.ξpos.le b.Lpos.le,
   global_cost (Nat.cast_nonneg _) hc hR hr hden b.δsmall b.ξpos.le b.Lpos.le
    (hk.trans ((le_add_of_nonneg_right b.Lpos.le).trans b.linear)) b.many⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_cost (a : I → Z → ℝ) (ht : (Fintype.card I : ℝ) ≤ L)
    (hm : ∀ i, ∑ z, |a i z|^g ≤ exp (ξ * L / 100))
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hR : 0 ≤ R) (hr : R ≤ exp (-(2 * ξ * L))) (hden : d ≤ ξ * L) :
    let τ := exp (-(δ * L))
    let D := regularChoices J a τ r
    D.card * (R / τ ^ 2) ≤ exp (-(ξ * L) / 2) ∧
    (Fintype.card J).choose u * (D.card * (exp d * R / τ ^ 2)) ^ u ≤
      exp (-6 * (A * L) - ξ * L) := by
  intro τ D
  refine b.costs D ?_ hk hR hr hden
  exact regular_size a τ (b.H_size a ht hm) (b.support_size hk) b.δsmall b.ξpos.le b.Lpos.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_cost (a : I → Z → ℝ) (ht : (Fintype.card I : ℝ) ≤ L)
    (hm : ∀ i, ∑ z, |a i z|^g ≤ exp (ξ * L / 100))
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L) (hH : Fintype.card H ≤ 3)
    (hR : 0 ≤ R) (hr : R ≤ exp (-(2 * ξ * L))) (hden : d ≤ ξ * L) :
    let τ := exp (-(δ * L))
    let D := markedChoices J H a τ r
    D.card * (R / τ ^ 2) ≤ exp (-(ξ * L) / 2) ∧
    (Fintype.card J).choose u * (D.card * (exp d * R / τ ^ 2)) ^ u ≤
      exp (-6 * (A * L) - ξ * L) := by
  intro τ D
  refine b.costs D ?_ hk hR hr hden
  exact Support82.marked_size a τ (b.H_size a ht hm) (b.support_size hk) hH b.δsmall
    b.δpos.le b.Lpos.le
end Budget
end
end Bounty.Regular82.Support82
end SourceSupport82
section SourceArcWindow
namespace Bounty.Regular82.Arc
noncomputable section
open Real Filter Scale CBS
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def innerRadius (L : ℝ) : ℝ := 64 * (log L)^27
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dominates_log {σ : ℝ} (hσ : 0 < σ) (C : ℝ) (p : ℕ) :
    ∀ᶠ L : ℝ in atTop, C * (log L)^p ≤ σ * L := by
  filter_upwards [log_power p (C/σ)] with L h
  rw [div_mul_eq_mul_div, div_le_iff₀ hσ, mul_comm L] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_cutoff {A : ℝ} (hA : 1 ≤ A) (C : ℝ) (p : ℕ) :
    ∀ᶠ L : ℝ in atTop, C * (log L)^p ≤ ((cutoff A L / 2 : ℕ):ℝ) := by
  filter_upwards [cutoff_large hA p (2*C + 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with L h he
  have h' : (cutoff A L:ℝ) ≤ 2*((cutoff A L / 2 : ℕ):ℝ) + 1 := by
    exact_mod_cast (show cutoff A L ≤ 2 * (cutoff A L / 2) + 1 by omega)
  linarith only [h,h',one_le_pow₀ (n := p) he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gap_window {A δ σ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hσ : 0 < σ) (u : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      20 ≤ δ*L ∧ 2 * (innerRadius L + 1) ≤ δ*L ∧ innerRadius L ≤ σ*L ∧
      20 * (innerRadius L + 1) ≤ ((cutoff A L / 2 : ℕ):ℝ) ∧
      L^u ≤ exp (((cutoff A L / 2 : ℕ):ℝ) / 10) := by
  filter_upwards [dominates_log hδ 130 27, dominates_log hσ 64 27,
    half_cutoff hA 1300 27, half_cutoff hA (10*u) 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)), eventually_gt_atTop (0:ℝ)]
    with L h1 h2 h3 h4 he hL
  have hv := one_le_pow₀ (n := 27) he
  unfold innerRadius
  refine ⟨by linarith only [hv,h1], by linarith only [hv,h1], h2, by linarith only [hv,h3], ?_⟩
  rw [pow_one] at h4
  apply le_trans (show L^u = exp ((u:ℝ)*log L) by rw [exp_nat_mul, exp_log hL]).le
  rw [Real.exp_le_exp]
  linarith only [h4]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_width {A δ α : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hα : 0 < α) (g : ℕ) :
    ∃ T σ η : ℝ, 0 ≤ T ∧ 0 < σ ∧ 0 < η ∧
      ∀ L k R w : ℝ, 0 ≤ L → 0 ≤ k → k ≤ 2*A*L → R ≤ σ*L → w ≤ k*η →
        2*(δ*L) ≤ ((⌊α * L⌋₊ + 1 : ℕ):ℝ)*T ∧
        exp T * (w + √(k * (σ * L))) ≤ δ*L/4 ∧
        (g:ℝ) * (w + √(k * R)) ≤ δ*L/200 := by
  let T := 2*δ/α
  let y := δ / (200 * (exp T + g))
  let σ := y^2 / (8*A)
  let η := y / (4*A)
  have hy : 0 < y := by unfold y; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have hη : 0 < η := by unfold η; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨T,σ,η,hT,hσ,hη,?_⟩
  intro L k R w hL hk hk' hr hw
  have h1 : w ≤ y*L/2 := by
    apply hw.trans
    apply (mul_le_mul_of_nonneg_right hk' hη.le).trans
    exact le_of_eq (by unfold η; field_simp; ring)
  have h2 : √(k * (σ * L)) ≤ y*L/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (mul_le_mul_of_nonneg_right hk' (mul_nonneg hσ.le hL)).trans ?_⟩
    exact le_of_eq (by unfold σ; field_simp; ring)
  have hw' : w + √(k * (σ * L)) ≤ y*L := by linarith only [h1,h2]
  have h3 : (exp T + g) * (y*L) = δ*L/200 := by unfold y; field_simp
  refine ⟨?_,?_,?_⟩
  · push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (α*L)).le hT)
    exact le_of_eq (by unfold T; field_simp)
  · apply (mul_le_mul_of_nonneg_left hw' (exp_pos _).le).trans
    linarith only [h3, mul_nonneg (Nat.cast_nonneg (α := ℝ) g) (mul_nonneg hy.le hL),
      mul_nonneg hδ.le hL]
  · have he := add_le_add (le_refl w) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr hk))
    apply (mul_le_mul_of_nonneg_left (he.trans hw') (Nat.cast_nonneg g)).trans
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (exp_pos T).le)
      (mul_nonneg hy.le hL)).trans_eq h3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parameter_window {A δ α : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hα : 0 < α)
    {g : ℕ} (hg : 1 ≤ g) (v : ℕ) :
    ∃ T σ : ℝ, 0 < σ ∧ ∀ᶠ L : ℝ in atTop, ∀ {J : Type*} [Fintype J]
      {ξ : ℝ} {m u d b : ℕ} (h : J → ℕ),
      Support82.Budget A ξ δ L m u ⌊α*L⌋₊ →
      (Fintype.card J:ℝ) ≤ 2*A*L → (d:ℝ) ≤ L^v → b ≤ 3 →
      (∀ j, |(h j:ℝ) - (senders L:ℝ)/2| ≤ 3 * tol A L) →
      innerRadius L ≤ σ*L ∧
      Parameters (fun j => h j / (senders L:ℝ)) ⌊α*L⌋₊ (cutoff A L / 2) g b d
        (exp T) (exp (-(δ*L))) (exp (δ*L/50)) (exp (-(δ*L)/2))
        (exp (δ*L/100)) (exp (δ*L/50)) (exp (-(innerRadius L))) (innerRadius L) (σ*L) := by
  obtain ⟨T,σ,η,hT,hσ,hη,hwidth⟩ := choose_width (zero_lt_one.trans_le hA) hδ hα g
  refine ⟨T,σ,hσ,?_⟩
  filter_upwards [gap_window hA hδ hσ v, tilt_window hA hη] with L hgap htilt
  intro J inst ξ m u d b h budget hk hd hb hh
  obtain ⟨hx,hxr,hrs,hs,hpoly⟩ := hgap
  have hw : ∑ j, |2 * (h j / (senders L:ℝ)) - 1| ≤ (Fintype.card J:ℝ) * η := by
    apply (Finset.sum_le_sum (fun j _ => htilt _ (hh j))).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨hr,hS,hR⟩ := hwidth L _ _ _ budget.Lpos.le (Nat.cast_nonneg _) hk hrs hw
  have hcard : (countShort J ⌊α*L⌋₊:ℝ) ≤ exp (δ * L / 1000) :=
    budget.short_count hk (show ⌊α*L⌋₊ ≤ 10*⌊α*L⌋₊ by omega)
  exact ⟨hrs, tune _ hx hT hr hb hS hR hg hxr hs (hd.trans hpoly) hcard le_rfl⟩
end
end Bounty.Regular82.Arc
end SourceArcWindow
section SourceScaleCB
namespace Bounty.Regular82.ScaleCB
open Real Filter Scale CBS
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Ready (A δ α B W η₀ L : ℝ) (g v N : ℕ) : Prop where
  gpos : 0 < g
  times : 12 ≤ senders L
  many : ∀ n b : ℕ, n+b = senders L → b ≤ 3 →
    g < n ∧ 2 * (b + 1 + g) ≤ senders L
  demand : ∀ h : ℕ, |(h:ℝ) - (senders L:ℝ)/2| ≤ 1 + tol A L →
    |(h:ℝ) - (senders L:ℝ)/2| ≤ 3 * tol A L
  rows : ∀ h : ℕ, |(h:ℝ) - (senders L:ℝ)/2| ≤ 3 * tol A L →
    1/4 ≤ h / (senders L:ℝ) ∧ h / (senders L:ℝ) ≤ 3/4 ∧
    h / (senders L:ℝ) * senders L = h ∧
    240 * (|2 * (h / (senders L:ℝ)) - 1| + 32 / √(senders L:ℝ)) ≤ 1/16
  params : ∀ {J : Type} [Fintype J] {ξ : ℝ} {m u d b : ℕ} (h : J → ℕ),
    Support82.Budget A ξ δ L m u ⌊α*L⌋₊ →
    (Fintype.card J:ℝ) ≤ 2*A*L → (d:ℝ) ≤ L^v → b ≤ 3 →
    (∀ j, |(h j:ℝ) - (senders L:ℝ)/2| ≤ 3 * tol A L) →
    Arc.innerRadius L ≤ η₀*L ∧
    Arc.Parameters (tilt L h) ⌊α*L⌋₊ (cutoff A L / 2) g b d
      (exp W) (exp (-(δ*L))) (exp (δ*L/50)) (exp (-(δ*L)/2))
      (exp (δ*L/100)) (exp (δ*L/50)) (exp (-(Arc.innerRadius L)))
      (Arc.innerRadius L) (η₀*L)
  total : Total A δ B L (Arc.innerRadius L) g v N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform {A δ α B : ℝ} {g : ℕ} (hA : 1 ≤ A) (hδ : 0 < δ)
    (hα : 0 < α) (hB : 0 ≤ B) (hg : 0 < g) (v N : ℕ) :
    ∃ W η₀ : ℝ, 0 < η₀ ∧ ∀ᶠ L : ℝ in atTop, Ready A δ α B W η₀ L g v N := by
  obtain ⟨W, η₀, houter, hp⟩ := Arc.parameter_window hA hδ hα hg v
  refine ⟨W, η₀, houter, ?_⟩
  filter_upwards [sender_range g, demand_range hA, counts hA, hp,
    total_uniform hA hδ hB g v N] with L ht hd hc hpar herr
  refine ⟨hg, ht.1, ht.2, hd, hc, ?_, herr _ le_rfl⟩
  intro J inst ξ m u d b h hb hk hD hh hw
  exact hpar h hb hk hD hh hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose {A ξ B : ℝ} (hA : 1 ≤ A) (hξ : 0 < ξ) (hB : 0 ≤ B) (m N : ℕ) :
    ∃ (δ α : ℝ) (u : ℕ), 0 < δ ∧ 0 < α ∧
      (∀ᶠ L : ℝ in atTop, Support82.Budget A ξ δ L m u ⌊α*L⌋₊) ∧
      ∀ g : ℕ, 0 < g → ∃ W η₀ : ℝ, 0 < η₀ ∧
        ∀ᶠ L : ℝ in atTop, Ready A δ α B W η₀ L g (u+1) N := by
  obtain ⟨δ, hδ, hd, hm⟩ := Support82.choose_delta m hξ
  obtain ⟨α, u, hα, hb⟩ := Support82.choose_budget (zero_lt_one.trans_le hA) hξ hδ hd hm
  exact ⟨δ, α, u, hδ, hα, hb, fun _ hg => uniform hA hδ hα hB hg (u+1) N⟩
end
end Bounty.Regular82.ScaleCB
end SourceScaleCB
section SourceFourierRelation
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical symmDiff
noncomputable section
variable {I J H Z : Type*} [Fintype I] [Fintype Z] [AddCommGroup Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diff_card (U V : Finset J) : (U ∆ V).card ≤ U.card + V.card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j hj
  rcases mem_symmDiff.mp hj with h|h
  · exact mem_union_left _ h.1
  · exact mem_union_right _ h.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Relations (a : I → Z → ℝ) (δ : ℝ) (r : ℕ) (v : Finset J → Z)
    (D : Finset (Finset J)) : Prop :=
  ∀ U : Finset J, U.card ≤ 2 * r → ∀ z ∈ Spectrum.large a δ, ∀ w ∈ Spectrum.large a δ,
    v U = z + w → U ∈ D
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem related (a : I → Z → ℝ) (δ : ℝ) (r : ℕ) (v : Finset J → Z)
    (hv : ∀ U V, v (U ∆ V) = v U + v V)
    (hbin : ∀ z : Z, z + z = 0)
    (D : Finset (Finset J)) (hd : Relations a δ r v D)
    (z : Z) (U V : Finset J) (hu : U.card ≤ r) (hw : V.card ≤ r)
    (i j : I) (hi : δ < |a i (z + v U)|) (hj : δ < |a j (z + v V)|) :
    U ∆ V ∈ D := by
  refine hd (U ∆ V) ((diff_card U V).trans (by omega)) (z + v U)
    ((Spectrum.mem_large _ _ _).mpr ⟨i,hi⟩) (z + v V)
    ((Spectrum.mem_large _ _ _).mpr ⟨j,hj⟩) ?_
  rw [hv, add_add_add_comm z (v U) z (v V), hbin, zero_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_card (U D : Finset (Finset J)) (hd : ∀ A ∈ U, ∀ B ∈ U, A ∆ B ∈ D) :
    U.card ≤ D.card := by
  rcases U.eq_empty_or_nonempty with h|⟨B,hB⟩
  · simp [h]
  · exact card_le_card_of_injOn (fun A => A ∆ B) (fun A hA => hd A hA B hB)
      (symmDiff_left_injective B).injOn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_unique (U D : Finset (Finset J)) (hd : ∀ A ∈ U, ∀ B ∈ U, A ∆ B ∈ D)
    (r : ℕ) (hgap : ∀ A ∈ D, A ≠ ∅ → 2 * r ≤ A.card)
    (A B : Finset J) (ha : A ∈ U) (hb : B ∈ U)
    (ha' : A.card < r) (hb' : B.card < r) : A = B := by
  by_contra hn
  have hne : A ∆ B ≠ ∅ := by
    intro h
    apply hn
    apply symmDiff_left_injective B
    simpa using h
  have := hgap _ (hd A ha B hb) hne
  have := diff_card A B
  omega
variable [Fintype H] [Nonempty I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def MarkedRelations (a : I → Z → ℝ) (δ : ℝ) (r : ℕ)
    (m : (H → Finset J) → Z → ℝ) (T : Finset J) (E : Finset (Finset J)) : Prop :=
  ∀ B : H → Finset J, (∀ i, (B i).card ≤ 2 * r) → ∀ z ∈ Spectrum.large a δ,
    δ < |m B z| → univ.biUnion B \ T ∈ E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem controlled_of_kept (a : I → Z → ℝ) (δ : ℝ) (r : ℕ) (v : Finset J → Z)
    (hv : ∀ U V, v (U ∆ V) = v U + v V) (hbin : ∀ z : Z, z + z = 0)
    (m : (H → Finset J) → Z → ℝ)
    (hm : ∀ B U z, |m (fun i => B i ∆ U) (z + v U)| = |m B z|)
    (T : Finset J) (D E : Finset (Finset J))
    (hd : Relations a δ r v D) (he : MarkedRelations a δ r m T E)
    (A : Pattern I H J) (hs : ∀ i, (A i).card ≤ r)
    (z : Z) (hl : ∀ i, δ < |a i (z + v (A (.inl i)))|)
    (hlm : δ < |m (fun i => A (.inr i)) z|) :
    controlled T D E A := by
  constructor
  · intro i
    exact related a δ r v hv hbin D hd z (A (.inl i)) (ref A)
      (hs (.inl i)) (hs (.inl (anchor A))) i (anchor A) (hl i) (hl (anchor A))
  · refine he (marked A) ?_ (z + v (ref A))
      ((Spectrum.mem_large _ _ _).mpr ⟨anchor A,hl _⟩) ?_
    · intro i
      exact (diff_card (A (.inr i)) (ref A)).trans (by
        have hu := hs (.inr i)
        have hv' : (ref A).card ≤ r := hs (.inl (anchor A))
        omega)
    · exact hlm.trans_eq (hm (fun i => A (.inr i)) (ref A) z).symm
end
end Bounty.Regular82.Fourier
end SourceFourierRelation
