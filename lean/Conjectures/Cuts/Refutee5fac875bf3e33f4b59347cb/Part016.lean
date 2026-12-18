import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part015

section
open Finset
open scoped Classical

section

variable {A D W : Type*} [Fintype A] [Fintype D]

noncomputable def SqPrHeavy (i : D → A) (x : A → ℝ) (a e : ℝ) (j : ℕ) : ℝ :=
  if e ≤ SqPrDya a j * (SqPrHits i (SqPrBin x a j) : ℝ)
  then SqPrHits i (SqPrBin x a j) else 0

lemma SqPrHeavy_nonneg (i : D → A) (x : A → ℝ) (a e : ℝ) (j : ℕ) :
    0 ≤ SqPrHeavy i x a e j := by
  unfold SqPrHeavy
  split <;> positivity

lemma SqPrHeavy_le (i : D → A) (x : A → ℝ) (a e : ℝ) (j : ℕ) :
    SqPrHeavy i x a e j ≤ SqPrHits i (SqPrBin x a j) := by
  unfold SqPrHeavy
  split <;> first | exact le_rfl | positivity

lemma SqPrHeavy_budget {i : W → D → A} {h k C u E a e : ℝ} (hi : SqPrInc i h k C)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (ha : 0 < a) (he : 0 < e)
    (hcut : h * u ≤ e) (hrare : k * Fintype.card D * E ≤ e * Fintype.card A * a)
    {x : A → ℝ} (hu : ∀ l, |x l| ≤ u) (hE : SqPrSq x ≤ E) (j : ℕ) (S : Finset W) :
    ∑ w ∈ S, SqPrHeavy (i w) x a e j ≤ C * (SqPrBin x a j).card := by
  let I := SqPrBin x a j
  let b := SqPrDya a j
  have hb : 0 < b := SqPrDya_pos ha j
  by_cases hn : I.Nonempty
  · obtain ⟨l,hl⟩ := hn
    have hu' : b ≤ u := (SqPrBin_mem.mp hl).1.trans (hu l)
    have h1 : h ≤ e/b := (le_div_iff₀ hb).mpr <|
      (mul_le_mul_of_nonneg_left hu' hh).trans hcut
    have h2 : k * Fintype.card D * I.card ≤ (e/b) * Fintype.card A := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]
      apply le_of_mul_le_mul_right _ hb
      calc
        _ = k * Fintype.card D * (I.card * b^2) := by ring
        _ ≤ k * Fintype.card D * E := mul_le_mul_of_nonneg_left
          ((SqPrBin_one x ha.le j).trans hE) (by positivity)
        _ ≤ e * Fintype.card A * a := hrare
        _ ≤ _ := mul_le_mul_of_nonneg_left (SqPrDya_le ha.le j) (by positivity)
    unfold SqPrHeavy
    rw [← sum_filter]
    refine SqPrInc_apply hi I h1 h2 _ ?_
    intro w hw
    exact (div_le_iff₀' hb).mpr (mem_filter.mp hw).2
  · have hI : I = ∅ := not_nonempty_iff_eq_empty.mp hn
    apply le_trans (sum_le_sum (s := S) (fun w _ => SqPrHeavy_le (i w) x a e j))
    change ∑ w ∈ S, (SqPrHits (i w) I : ℝ) ≤ C * I.card
    simp [hI, SqPrHits]

lemma SqPrHeavy_cauchy (i : D → A) (x : A → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (e : ℝ) (n : ℕ) :
    (∑ j ∈ range n, SqPrHeavy i x a e j * SqPrDya a j)^2 ≤
      Fintype.card D * ∑ j ∈ range n, SqPrHeavy i x a e j * (SqPrDya a j)^2 := by
  let f := SqPrHeavy i x a e
  have hf : ∀ j, 0 ≤ f j := SqPrHeavy_nonneg i x a e
  have hs : ∑ j ∈ range n, f j ≤ Fintype.card D :=
    (sum_le_sum fun j _ => SqPrHeavy_le i x a e j).trans (SqPrBin_hits i x ha n)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (range n) (f := f)
    (g := fun j => f j * (SqPrDya a j)^2) (fun j _ => hf j) (fun j _ => mul_nonneg (hf j) (sq_nonneg _)) ?_).trans
    (mul_le_mul_of_nonneg_right hs (sum_nonneg fun j _ => mul_nonneg (hf j) (sq_nonneg _)))
  intro j _
  change (f j * SqPrDya a j)^2 ≤ _
  apply le_of_eq
  ring

lemma SqPrHeavy_spike (i : D → A) {c : D → ℝ} (hc : ∀ z, |c z| ≤ 1) (x : A → ℝ)
    {a e δ : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) {n : ℕ} (hx : ∀ l, |x l| < SqPrDya a n)
    (hl : Fintype.card D * a + n * (2 * e) ≤ δ / 2)
    (hs : δ ≤ |SqPrEval i c x|) :
    (SqPrEval i c x)^2 ≤ 16 * Fintype.card D *
      ∑ j ∈ range n, SqPrHeavy i x a e j * (SqPrDya a j)^2 := by
  have hab : |SqPrEval i c x| ≤ Fintype.card D * a +
      ∑ j ∈ range n, (2 * e + 2 * (SqPrHeavy i x a e j * SqPrDya a j)) := by
    refine (SqPrBin_eval i hc x ha hx).trans (add_le_add le_rfl (sum_le_sum ?_))
    intro j _
    unfold SqPrHeavy
    split <;> linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum] at hab
  have h4 : |SqPrEval i c x| ≤
      4 * ∑ j ∈ range n, SqPrHeavy i x a e j * SqPrDya a j := by linarith
  refine (sq_le_sq.mpr (h4.trans (le_abs_self _))).trans ?_
  rw [mul_pow, mul_assoc]
  norm_num only [show (4:ℝ)^2 = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left (SqPrHeavy_cauchy i x ha e n) (by norm_num)



theorem SqPr_strong_of_inc {i : W → D → A} {c : W → D → ℝ}
    {h k C u E a e δ : ℝ} {n : ℕ} (hi : SqPrInc i h k C)
    (hc : ∀ w z, |c w z| ≤ 1) (hh : 0 ≤ h) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (ha : 0 < a) (he : 0 < e) (hcut : h * u ≤ e)
    (hrare : k * Fintype.card D * E ≤ e * Fintype.card A * a)
    (hbins : u < SqPrDya a n) (hl : Fintype.card D * a + n * (2 * e) ≤ δ / 2) :
    SqPrStrong i c u E δ (16 * C) := by
  intro x hu hE S hS
  have hx : ∀ l, |x l| < SqPrDya a n := fun l => (hu l).trans_lt hbins
  refine (sum_le_sum fun w hw => SqPrHeavy_spike (i w) (hc w) x ha.le he.le hx hl
    (hS w hw)).trans ?_
  rw [← mul_sum, sum_comm]
  calc
    _ ≤ 16 * Fintype.card D * (∑ j ∈ range n,
        C * ((SqPrBin x a j).card * (SqPrDya a j)^2)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
      intro j _
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (SqPrHeavy_budget hi hh hk ha he hcut hrare hu hE j S) (sq_nonneg _)
    _ = 16 * C * Fintype.card D *
        (∑ j ∈ range n, (SqPrBin x a j).card * (SqPrDya a j)^2) := by
      rw [← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SqPrBin_mass x ha.le n) (by positivity)

end
end




section
open Finset
open scoped Classical BigOperators

section

variable {V A : Type*}

noncomputable def SqPrRepeats (f : V → A) (E : Finset V) : Finset V :=
  E.filter fun x => ∃ y ∈ E, x ≠ y ∧ f x = f y

def SqPrCopies (E J : Finset V) (f : V → A) : Prop :=
  ∀ x ∈ J, ∃ y ∈ E, y ∉ J ∧ f x = f y

lemma SqPrRepeats_mem {f : V → A} {E : Finset V} {x : V} :
    x ∈ SqPrRepeats f E ↔ x ∈ E ∧ ∃ y ∈ E, x ≠ y ∧ f x = f y := mem_filter

lemma SqPrRepeats_copies (f : V → A) (E : Finset V) {k : ℕ}
    (h : 2*k ≤ (SqPrRepeats f E).card) :
    ∃ J ∈ E.powersetCard k, SqPrCopies E J f := by
  obtain ⟨G,hG,hg,he⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f := f) (↑E : Set V) (E.image f) (by rw [coe_image]; exact Set.surjOn_image _ _)
  have hsub : G ⊆ E := hG
  let B := E \ G
  have hc : SqPrRepeats f E ∩ G ⊆ G := inter_subset_right
  have hi : ((SqPrRepeats f E ∩ G).image f) ⊆ B.image f := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hx',hxG⟩ := mem_inter.mp hx
    obtain ⟨_,y,hy,hxy,heq⟩ := SqPrRepeats_mem.mp hx'
    have hny : y ∉ G := fun hgy => hxy (hg hxG hgy heq)
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,hny⟩,heq.symm⟩
  have hcard : (SqPrRepeats f E ∩ G).card ≤ B.card := by
    rw [← card_image_of_injOn (hg.mono hc)]
    exact (card_le_card hi).trans card_image_le
  have hrest : (SqPrRepeats f E \ G).card ≤ B.card :=
    card_le_card (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _))
  have hk : k ≤ B.card := by
    have := card_sdiff_add_card_inter (SqPrRepeats f E) G
    omega
  obtain ⟨J,hJ,hk'⟩ := exists_subset_card_eq hk
  refine ⟨J, mem_powersetCard.mpr ⟨hJ.trans sdiff_subset,hk'⟩,?_⟩
  intro x hx
  have hxE := (mem_sdiff.mp (hJ hx)).1
  have hxG : f x ∈ G.image f := he.symm ▸ mem_image_of_mem f hxE
  obtain ⟨y,hy,hyx⟩ := mem_image.mp hxG
  exact ⟨y,hsub hy,fun hyJ => (mem_sdiff.mp (hJ hyJ)).2 hy,hyx.symm⟩

variable [Fintype V] [DecidableEq V] [Fintype A]

lemma SqPrCopies_card (E J : Finset V) :
    (univ.filter (SqPrCopies (A := A) E J)).card ≤
      Fintype.card A ^ (Fintype.card V - J.card) * E.card ^ J.card := by
  let U := univ.filter (SqPrCopies (A := A) E J)
  have hy : ∀ f : U, ∀ x : J, ∃ y : E, y.val ∉ J ∧ f.val x = f.val y := by
    intro f x
    obtain ⟨y,hy,hny,he⟩ := (mem_filter.mp f.property).2 _ x.property
    exact ⟨⟨y,hy⟩,hny,he⟩
  choose Y hY using hy
  let g : U → ((↥(Jᶜ : Finset V) → A) × (↥J → ↥E)) :=
    fun f => (fun z => f.val z, Y f)
  have hg : Function.Injective g := by
    intro f f' he
    have ho : ∀ z ∉ J, f.val z = f'.val z := fun z hz =>
      congrFun (congrArg Prod.fst he) ⟨z,mem_compl.mpr hz⟩
    have hYeq : Y f = Y f' := congrArg Prod.snd he
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ J
    · let j : J := ⟨x,hx⟩
      change f.val j = f'.val j
      rw [(hY f j).2,(hY f' j).2,hYeq]
      exact ho _ (hY f' j).1
    · exact ho _ hx
  simpa only [U,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_compl] using
    (Fintype.card_le_of_injective g hg)

lemma SqPrCopies_prob [Nonempty A] (E J : Finset V) :
    SqPrProb (SqPrCopies (A := A) E J) ≤
      ((E.card : ℝ) / Fintype.card A)^J.card := by
  have ha : 0 < (Fintype.card A : ℝ) := by positivity
  rw [SqPrProb_card, Fintype.card_fun, Nat.cast_pow, div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (((Fintype.card A : ℝ) ^ (Fintype.card V - J.card)) * (E.card : ℝ)^J.card) *
        (Fintype.card A : ℝ)^J.card := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast SqPrCopies_card (A := A) E J)
        (by positivity)
    _ = _ := by
      rw [mul_comm _ ((E.card:ℝ)^J.card), mul_assoc, ← pow_add,
        Nat.sub_add_cancel (card_le_univ J)]

theorem SqPrRepeats_prob [Nonempty A] (E : Finset V) (k : ℕ) :
    SqPrProb (fun f : V → A => 2*k ≤ (SqPrRepeats f E).card) ≤
      ((E.card : ℝ)^2 / Fintype.card A)^k := by
  have hc : ∀ J ∈ E.powersetCard k, SqPrProb (SqPrCopies (A := A) E J) ≤
      ((E.card:ℝ) / Fintype.card A)^k := by
    intro J hJ
    exact (mem_powersetCard.mp hJ).2 ▸ SqPrCopies_prob E J
  refine (SqPrProb_union_le (E.powersetCard k) (SqPrCopies E)
    (fun f => SqPrRepeats_copies f E) hc).trans ?_
  rw [card_powersetCard, pow_two, mul_div_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow E.card k) (by positivity)

end
end





section
open Finset
open scoped Classical BigOperators

section

variable {W A D : Type*} [Fintype D] [DecidableEq W]

noncomputable def SqPrPair (i : W → D → A) (w z : W) : Finset (W × D) :=
  SqPrRepeats (Function.uncurry i) ({w,z} ×ˢ univ)

def SqPrFew (i : W → D → A) (k : ℕ) : Prop :=
  ∀ w z, (SqPrPair i w z).card < 2*k

noncomputable def SqPrTouched (i : W → D → A) (S : Finset W) (w : W) : Finset D :=
  univ.filter fun j => (w,j) ∈ SqPrRepeats (Function.uncurry i) (S ×ˢ univ)

lemma SqPrTouched_bound {i : W → D → A} {k : ℕ} (hi : SqPrFew i k)
    (S : Finset W) (w : W) : (SqPrTouched i S w).card ≤ S.card * (2*k) := by
  let U := S.biUnion fun z => SqPrPair i w z
  have hm : Set.MapsTo (Prod.mk w : D → W × D) ↑(SqPrTouched i S w) ↑U := by
    intro j hj
    obtain ⟨_,⟨z,l⟩,hz,hne,he⟩ := SqPrRepeats_mem.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨z,(mem_product.mp hz).1,SqPrRepeats_mem.mpr
      ⟨by simp, (z,l), by simp, hne, he⟩⟩
  have hinj : Function.Injective (Prod.mk w : D → W × D) := fun _ _ h => (Prod.mk.inj h).2
  exact (card_le_card_of_injOn _ hm hinj.injOn).trans
    (card_biUnion_le_card_mul S (fun z => SqPrPair i w z) _ (fun z _ => (hi w z).le))

variable [Fintype A]

lemma SqPrTouched_disjoint (i : W → D → A) (S : Finset W) (x : A → ℝ) :
    ∑ w ∈ S, ∑ j ∈ univ \ SqPrTouched i S w, x (i w j)^2 ≤ SqPrSq x := by
  let E := S ×ˢ (univ : Finset D)
  let f := Function.uncurry i
  let G := E.filter fun p => p.2 ∉ SqPrTouched i S p.1
  have hg : Set.InjOn f G := by
    intro p hp p' hp' h
    obtain ⟨he,hg⟩ := mem_filter.mp hp
    by_contra hn
    exact hg (mem_filter.mpr ⟨mem_univ _,SqPrRepeats_mem.mpr
      ⟨he,p',(mem_filter.mp hp').1,hn,h⟩⟩)
  have he : (∑ p ∈ G, x (f p)^2) = ∑ w ∈ S, ∑ j ∈ univ \ SqPrTouched i S w,
      x (i w j)^2 := by
    rw [show G = E.filter (fun p => p.2 ∉ SqPrTouched i S p.1) from rfl, sum_filter,
      show E = S ×ˢ univ from rfl, sum_product]
    refine sum_congr rfl fun w _ => ?_
    simp only [f, Function.uncurry_apply_pair, ← sum_filter, ← sdiff_eq_filter]
  rw [← he]
  calc
    _ = ∑ a ∈ G.image f, x a^2 := (sum_image hg).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma SqPr_split_bound (x y : ℝ) : (x+y)^2 ≤ 3/2*x^2 + 3*y^2 := by
  nlinarith [sq_nonneg (x-2*y)]

lemma SqPrTouched_row (i : D → A) {c : D → ℝ} (hc : ∀ j, |c j| ≤ 1) (x : A → ℝ)
    (S : Finset D) :
    SqPrEval i c x ^ 2 ≤ 3/2 * Fintype.card D * (∑ j ∈ univ \ S, x (i j)^2) +
      3 * (S.card:ℝ)^2 * SqPrSq x := by
  have hc' (j : D) : (c j * x (i j))^2 ≤ x (i j)^2 := by
    apply sq_le_sq.mpr
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc _)
  have hg : (∑ j ∈ univ \ S, c j * x (i j))^2 ≤
      Fintype.card D * (∑ j ∈ univ \ S, x (i j)^2) := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    exact mul_le_mul (Nat.cast_le.mpr (card_le_univ _))
      (sum_le_sum fun j _ => hc' j) (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hb : (∑ j ∈ S, c j * x (i j))^2 ≤ (S.card:ℝ)^2 * SqPrSq x := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (SqPr_upper fun j _ =>
      (hc' j).trans (SqPrSq_coord x _)) (Nat.cast_nonneg _)
  rw [SqPrEval, ← sum_sdiff (subset_univ S) (f := fun j => c j * x (i j))]
  exact (SqPr_split_bound _ _).trans (by linarith)

theorem SqPr_local_of_few {i : W → D → A} {c : W → D → ℝ}
    (hc : ∀ w j, |c w j| ≤ 1) {r k : ℕ} (hi : SqPrFew i k)
    (hr : 6 * (r:ℝ) * (r * (2 * (k:ℝ)))^2 ≤ Fintype.card D) :
    SqPrLocal i c r 2 := by
  intro S hS x
  have hSr : (S.card:ℝ) ≤ r := Nat.cast_le.mpr hS
  have hx := SqPrSq_nonneg x
  have hb (w : W) : 3 * ((SqPrTouched i S w).card:ℝ)^2 * SqPrSq x ≤
      3 * ((r:ℝ)*(2*k))^2 * SqPrSq x := by
    have hn : (SqPrTouched i S w).card ≤ r*(2*k) :=
      (SqPrTouched_bound hi S w).trans (Nat.mul_le_mul_right _ hS)
    have h' : ((SqPrTouched i S w).card:ℝ) ≤ r*(2*k : ℝ) := by exact_mod_cast hn
    gcongr
  refine (sum_le_sum fun w _ =>
    (SqPrTouched_row (i w) (hc w) x (SqPrTouched i S w)).trans
      (add_le_add le_rfl (hb w))).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hg := mul_le_mul_of_nonneg_left (SqPrTouched_disjoint i S x)
    (show (0:ℝ) ≤ 3/2 * Fintype.card D by positivity)
  have hb' := mul_le_mul_of_nonneg_right hSr
    (show (0:ℝ) ≤ 3 * ((r:ℝ)*(2*k))^2 * SqPrSq x by positivity)
  have hq := mul_le_mul_of_nonneg_right hr hx
  linarith

variable [Fintype W] [DecidableEq D] [Nonempty A]

theorem SqPr_few_probability (k : ℕ) :
    SqPrProb (fun i : W → D → A => ¬ SqPrFew i k) ≤
      (Fintype.card W : ℝ)^2 *
        (((2:ℝ)*Fintype.card D)^2 / Fintype.card A)^k := by
  let P (p : W × W) (i : W → D → A) := 2*k ≤ (SqPrPair i p.1 p.2).card
  have h : ∀ i : W → D → A, ¬ SqPrFew i k → ∃ p, P p i := by
    intro i hi
    unfold SqPrFew at hi
    push Not at hi
    obtain ⟨w,z,hwz⟩ := hi
    exact ⟨(w,z),hwz⟩
  rw [pow_two, ← Nat.cast_mul, ← Fintype.card_prod]
  apply SqPrProb_univ P h
  rintro ⟨w,z⟩
  let E := ({w,z} : Finset W) ×ˢ (univ : Finset D)
  have he : SqPrProb (P (w,z)) = SqPrProb (fun f : W × D → A =>
      2*k ≤ (SqPrRepeats f E).card) := by
    unfold SqPrProb
    refine Fintype.expect_equiv (Equiv.curry W D A).symm _ _ ?_
    intro i
    unfold P SqPrPair E; rfl
  rw [he]
  refine (SqPrRepeats_prob E k).trans ?_
  have h2 : (E.card:ℝ) ≤ 2 * Fintype.card D := by
    have h' : E.card ≤ 2 * Fintype.card D := by
      rw [show E = ({w,z} : Finset W) ×ˢ (univ : Finset D) from rfl, card_product, card_univ]
      exact Nat.mul_le_mul_right _ (by simpa using card_insert_le w ({z} : Finset W))
    exact_mod_cast h'
  gcongr

end
end




section
open Finset
open scoped Classical BigOperators

section

lemma SqPr_tilt {d q z v : ℝ} (hd : 0 < d) (hq : 0 < q) (hz : 0 < z) :
    ∃ r : ℝ, v ≤ r ∧ d ≤ Real.exp r * q * z ∧
      (r = v ∨ Real.exp r * q * z ≤ d) := by
  by_cases h : d ≤ Real.exp v * q * z
  · exact ⟨v,le_rfl,h,Or.inl rfl⟩
  let r := Real.log (d / (q * z))
  have hr : Real.exp r * q * z = d := by
    unfold r
    rw [Real.exp_log (by positivity)]
    field_simp
  have hv : v ≤ r := by
    by_contra! h'
    have hc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h'.le) hq.le) hz.le
    exact h (hr.ge.trans hc)
  exact ⟨r,hv,hr.ge,Or.inr hr.le⟩

lemma SqPr_tilt_choose {d z : ℕ} {q v r : ℝ} (hv : 2 ≤ v) (hr : v ≤ r)
    (hq : q ≤ Real.exp (10*v)) (hd : (d:ℝ) ≤ Real.exp r * q * z) :
    (d.choose z : ℝ) ≤ Real.exp (12 * r * z) := by
  have h : (d:ℝ) ≤ z * Real.exp (r+10*v) := by
    rw [Real.exp_add, mul_comm]
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le) (Nat.cast_nonneg _))
  refine (SqPr_choose_exp h).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_comm (z : ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

lemma SqPr_tilt_total {d z N n : ℕ} {h v r : ℝ} (hh : 1 ≤ h) (hv : 2 ≤ v)
    (hn : 1 ≤ n) (hd : (d.choose z : ℝ) ≤ Real.exp (12 * r * z))
    (hN : (N:ℝ) ≤ Real.exp (h*v/8)) :
    ((d.choose z * N.choose n : ℕ) : ℝ) *
      Real.exp (-(12 * r * z + h * v / 4 * n)) ≤ Real.exp (-(h*v/8)) := by
  have hN' : (N.choose n : ℝ) ≤ Real.exp (n*(h*v/8)) := by
    rw [Real.exp_nat_mul]
    exact (Nat.cast_le.mpr (Nat.choose_le_pow N n)).trans <|
      by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hd hN' (Nat.cast_nonneg _)
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh' : 0 ≤ h := by linarith
  have hv' : 0 ≤ v := by linarith
  linarith [le_mul_of_one_le_right (show 0 ≤ h*v by positivity) hn']

variable {A D W : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  [Fintype A] [Nonempty A] [Nonempty D]

def SqPrBadRectangle (h v : ℝ) (z n : ℕ) (i : W → D → A) : Prop :=
  ∃ (I : Finset A) (S : Finset W), I.card = z ∧ S.card = n ∧ SqPrHitBad h v I S i

lemma SqPrBadRectangle_prob {h v : ℝ} (hh : 1 ≤ h) (hv : 2 ≤ v)
    (hq : (Fintype.card D : ℝ) ≤ Real.exp (10*v))
    (hN : (Fintype.card W : ℝ) ≤ Real.exp (h*v/8))
    {z n : ℕ} (hz : 1 ≤ z) (hn : 1 ≤ n) :
    SqPrProb (SqPrBadRectangle (A := A) (D := D) (W := W) h v z n) ≤
      Real.exp (-(h*v/8)) := by
  obtain ⟨r,hr,hd,ht⟩ := SqPr_tilt (v := v)
    (show (0:ℝ) < Fintype.card A by positivity)
    (show (0:ℝ) < Fintype.card D by positivity)
    (show (0:ℝ) < z by exact_mod_cast hz)
  let s := (univ : Finset A).powersetCard z ×ˢ (univ : Finset W).powersetCard n
  let P (p : Finset A × Finset W) := SqPrHitBad (D := D) h v p.1 p.2
  have hm : ∀ i, SqPrBadRectangle (A := A) (D := D) (W := W) h v z n i →
      ∃ p ∈ s, P p i := by
    rintro i ⟨I,S,hI,hS,hb⟩
    exact ⟨(I,S),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hI⟩,
      mem_powersetCard.mpr ⟨subset_univ _,hS⟩⟩,hb⟩
  have hp : ∀ p ∈ s, SqPrProb (P p) ≤ Real.exp (-(12 * r * z + h * v / 4 * n)) := by
    rintro ⟨I,S⟩ hmem
    obtain ⟨hI,hS⟩ := mem_product.mp hmem
    have hIz : I.card = z := (mem_powersetCard.mp hI).2
    have hSn : S.card = n := (mem_powersetCard.mp hS).2
    rw [← hIz, ← hSn]
    exact SqPrHitBad_tail hh hv r hr (by rw [hIz]; exact ht)
  refine (SqPrProb_union_le s P hm hp).trans ?_
  simp only [s, card_product, card_powersetCard, card_univ]
  exact SqPr_tilt_total hh hv hn (SqPr_tilt_choose hv hr hq hd) hN

omit [DecidableEq W] [DecidableEq D] [Nonempty A] [Nonempty D] in
lemma SqPrInc_failure {h v : ℝ} {i : W → D → A}
    (hi : ¬ SqPrInc i h (Real.exp v) 64) :
    ∃ p ∈ Icc 1 (Fintype.card A) ×ˢ Icc 1 (Fintype.card W),
      SqPrBadRectangle h v p.1 p.2 i := by
  unfold SqPrInc at hi
  dsimp only at hi
  push Not at hi
  obtain ⟨I,S,h1,h2,h3⟩ := hi
  have hz : 1 ≤ I.card := by
    by_contra! hc
    have he : I = ∅ := card_eq_zero.mp (by omega)
    simp [he,SqPrHits] at h3
  have hn : 1 ≤ S.card := by
    by_contra! hc
    have he : S = ∅ := card_eq_zero.mp (by omega)
    have h0 : (0:ℝ) ≤ 64 * I.card := by positivity
    simp [he, not_lt_of_ge h0] at h3
  exact ⟨(I.card,S.card),mem_product.mpr ⟨mem_Icc.mpr ⟨hz,card_le_univ I⟩,
    mem_Icc.mpr ⟨hn,card_le_univ S⟩⟩,I,S,rfl,rfl,h1,h2,h3⟩



theorem SqPr_incidence_probability {h v : ℝ} (hh : 1 ≤ h) (hv : 2 ≤ v)
    (hq : (Fintype.card D : ℝ) ≤ Real.exp (10*v))
    (hN : (Fintype.card W : ℝ) ≤ Real.exp (h*v/8)) :
    SqPrProb (fun i : W → D → A => ¬ SqPrInc i h (Real.exp v) 64) ≤
      Fintype.card A * (Fintype.card W : ℝ) * Real.exp (-(h*v/8)) := by
  let s := Icc 1 (Fintype.card A) ×ˢ Icc 1 (Fintype.card W)
  let P (p : ℕ × ℕ) := SqPrBadRectangle (A := A) (D := D) (W := W) h v p.1 p.2
  refine (SqPrProb_union_le s P (fun _ => SqPrInc_failure)
    (r := Real.exp (-(h*v/8))) ?_).trans ?_
  · intro p hp
    obtain ⟨hz,hn⟩ := mem_product.mp hp
    exact SqPrBadRectangle_prob hh hv hq hN (mem_Icc.mp hz).1 (mem_Icc.mp hn).1
  · simp [s, Nat.card_Icc]

end
end




section
open Finset
open scoped Classical

section



structure SqPrPlan where
  s : ℝ
  r : ℝ
  K : ℝ
  H : ℝ
  t : ℝ
  B : ℝ
  M : ℝ
  η : ℝ
  n : ℕ
  L : ℕ
  R : ℕ
  N : ℕ
  h : ℝ
  k : ℝ
  z : ℝ
  y : ℝ
  u : ℝ
  ρ : ℝ
  δ : ℝ
  U : ℝ
  E : ℝ
  F : ℝ

noncomputable def SqPrPlan.P (p : SqPrPlan) : ℝ := 4*p.K+2

noncomputable def SqPrPlan.err (p : SqPrPlan) : ℝ := 4*p.P+6

noncomputable def SqPrPlan.scale (p : SqPrPlan) : ℝ := p.N * p.F * (p.s*p.ρ)

noncomputable def SqPrPlan.cross (p : SqPrPlan) : ℝ :=
  2 * 1024 * p.err / p.δ^2

noncomputable def SqPrPlan.loss (p : SqPrPlan) (d : ℕ) : ℝ :=
  64 * p.z / p.y + p.N * (1024 * d * (p.scale^2 * (p.R*p.M)) / p.δ^2)

noncomputable def SqPrPlan.step (p : SqPrPlan) (d : ℕ) : ℝ :=
  1024 * d * ((p.s*p.ρ)^2 * p.M) / p.δ^2



structure SqPrValid (p : SqPrPlan) (d q a : ℕ) : Prop where
  normal : q * p.s^2 = (d:ℝ)
  sign : SqPrSignBudget d p.s p.r p.K p.H p.t p.B
  cap : p.M ≤ p.H/2
  M0 : 0 ≤ p.M
  B0 : 0 < p.B
  eta0 : 0 < p.η
  eta : p.η^2 * p.M ≤ 1
  rank0 : 0 < p.R
  rank : a + p.L ≤ p.R
  dirs : p.P * p.R * (p.R * p.M) < p.N
  coeff0 : 0 ≤ p.F
  coeff : p.P * p.R ≤ p.F^2
  omitted : p.M ≤ p.z * p.η * p.B
  k0 : 0 ≤ p.k
  hit0 : 0 < p.y
  hit : p.h ≤ p.y
  density : p.k * q * p.z ≤ p.y * d
  spike : p.y * p.u ≤ p.δ
  sup0 : 0 ≤ p.u
  rho0 : 0 < p.ρ
  delta : 0 < p.δ
  sup : 2*p.u ≤ p.U
  dir_sup : p.scale^2 * (p.R*p.B) ≤ p.u^2
  dir_sq : p.scale^2 * (p.R*p.M) ≤ p.E
  err_sq : (p.s*p.ρ)^2 * p.err ≤ p.E
  orig_sq : (p.s*p.ρ)^2 * p.M ≤ p.E

lemma SqPrValid.s0 {p : SqPrPlan} {d q a : ℕ} (h : SqPrValid p d q a) :
    0 < p.s := h.sign.1

lemma SqPrValid.K0 {p : SqPrPlan} {d q a : ℕ} (h : SqPrValid p d q a) :
    0 < p.K := h.sign.2.2.2.1

lemma SqPrValid.P0 {p : SqPrPlan} {d q a : ℕ} (h : SqPrValid p d q a) :
    0 < p.P := by unfold SqPrPlan.P; linarith [h.K0]

lemma SqPrValid.err0 {p : SqPrPlan} {d q a : ℕ} (h : SqPrValid p d q a) :
    0 < p.err := by unfold SqPrPlan.err; linarith [h.P0]

lemma SqPrValid.N0 {p : SqPrPlan} {d q a : ℕ} (h : SqPrValid p d q a) :
    0 < (p.N:ℝ) :=
  lt_of_le_of_lt (by have := h.P0; have := h.M0; positivity) h.dirs

lemma SqPrValid.z0 {p : SqPrPlan} {d q a : ℕ} (h : SqPrValid p d q a) :
    0 ≤ p.z := by
  have hh := h.M0.trans h.omitted
  have he := h.eta0
  have hb := h.B0
  by_contra! h'
  exact hh.not_gt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h' he) hb)

lemma SqPrValid.loss0 {p : SqPrPlan} {d q a : ℕ} (h : SqPrValid p d q a) :
    0 ≤ p.loss q := by
  unfold SqPrPlan.loss
  have := h.z0
  have := h.hit0
  have := h.M0
  positivity

lemma SqPrValid.step0 {p : SqPrPlan} {d q a : ℕ} (h : SqPrValid p d q a) :
    0 ≤ p.step q := by
  unfold SqPrPlan.step
  have := h.M0
  positivity

variable {W A D Z : Type*} [Fintype D] [Fintype A] [Fintype Z]

def SqPrReady (p : SqPrPlan) (i : W → D → A) (c : W → D → ℝ) : Prop :=
  (∀ w j, |c w j| ≤ 1) ∧ SqPrInc i p.h p.k 64 ∧ SqPrStrong i c p.U p.E p.δ 1024 ∧
  SqPrU i c p.s p.r p.K p.H p.n p.L



def SqPrCross (i : W → D → A) (c : W → D → ℝ) (O : W → Z → ℝ)
    (s M u ρ₀ δ m C : ℝ) (T : Finset W) : Prop :=
  ∀ (x : A → ℝ) (b : Z → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ →
    SqPrSq x ≤ (s*ρ)^2*M → (∀ a, |x a| ≤ u) →
    (∑ w ∈ T, (SqPrEval (i w) (c w) x + SqPrOffset O b w)^2) ≤ m*ρ^2 →
    ((SqPrSpikes T (fun w => SqPrEval (i w) (c w) x) (3*δ)).card:ℝ) ≤
      C * Fintype.card A * ρ^2

end
end




section
open Finset
section
variable {I X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T S : Finset I} {f : ℕ} {a c Λ E : ℝ} {Y : X →ₗ[ℝ] (I → ℝ)}

theorem SqTgRestore (hΓ : SqTgLocal Y T f a) (hs : SqTgThin T S f)
    (hg : a ≤ c/50) (hc : 0 ≤ c) (hΛ : 0 < Λ) (he : 0 ≤ E)
    (x : X) (hx : Λ*(c*‖x‖^2) ≤ 5/2*E)
    (y : I → ℝ) (hy : Λ*SqTgEnergy S y ≤ 4*E)
    (hd : SqTgEnergy T (fun i => y i - Y x i) ≤ c*‖x‖^2/50) :
    Λ*SqTgEnergy T y ≤ 5*E := by
  classical
  have hf : (T \ S).card ≤ f := by
    rw [card_sdiff_of_subset hs.1]
    have := hs.2
    omega
  have ha := (hΓ _ sdiff_subset hf x).trans (mul_le_mul_of_nonneg_right hg (sq_nonneg _))
  have hd' := (SqTgEnergy_mono (sdiff_subset : T \ S ⊆ T) _).trans hd
  have hb : SqTgEnergy (T \ S) y ≤ c*‖x‖^2/4 := by
    have hh := SqTgEnergy_add (T \ S) (fun i => y i - Y x i) (Y x)
    simp only [sub_add_cancel] at hh
    linarith only [ha,hd',hh,mul_nonneg hc (sq_nonneg ‖x‖)]
  rw [SqTgEnergy_cut hs.1 y]
  linarith only [mul_le_mul_of_nonneg_left hb hΛ.le,hx,hy,he]
end



structure SqTgCrossBudget (s M u ρ₀ δ m C c Λ H slope : ℝ) (d : ℕ) : Prop where
  cutoff : 0 < c
  curvature : 0 < Λ
  size : 0 < m
  sup : 0 ≤ u
  range : 0 ≤ ρ₀
  coefficient : m ≤ 2*c*M
  flat : s^2*(5/2*H) ≤ Λ*c*u^2
  scale : 5*H ≤ Λ*m*ρ₀^2
  threshold : 3*δ ≤ 1/20
  price : 5*C*d/(Λ*m) ≤ slope

variable {s M u ρ₀ δ m C c Λ H slope E w : ℝ} {d : ℕ}


theorem SqTgCross_scale
    (h : SqTgCrossBudget s M u ρ₀ δ m C c Λ H slope d)
    (he : 0 < E) (hH : E ≤ H) (hw : Λ*(c*w) ≤ 5/2*E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ s^2*w ≤ (s*ρ)^2*M ∧ s^2*w ≤ u^2 ∧
      5*E = Λ*(m*ρ^2) ∧ C*d*ρ^2 ≤ slope*E := by
  have hm := h.size
  have hΛ := h.curvature
  have hc := h.cutoff
  let ρ := Real.sqrt (5*E/(Λ*m))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hs : ρ^2 = 5*E/(Λ*m) := Real.sq_sqrt (by positivity)
  have heq : 5*E = Λ*(m*ρ^2) := by
    rw [hs, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  refine ⟨ρ,hρ,?_,?_,?_,heq,?_⟩
  · rw [← sq_le_sq₀ hρ.le h.range, hs, div_le_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ) ≤ 5)).trans h.scale
  · rw [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_of_mul_le_mul_left _ (mul_pos hΛ hc)
    have hb := mul_le_mul_of_nonneg_right h.coefficient
      (by positivity : 0 ≤ Λ*ρ^2)
    linarith only [hw,heq,hb]
  · apply le_of_mul_le_mul_left _ (mul_pos hΛ hc)
    have hb := mul_le_mul_of_nonneg_left
      (hw.trans (mul_le_mul_of_nonneg_left hH (by norm_num))) (sq_nonneg s)
    linarith only [hb,h.flat]
  · rw [hs,show C*d*(5*E/(Λ*m)) = 5*C*d/(Λ*m)*E by ring]
    exact mul_le_mul_of_nonneg_right h.price he.le

variable {I D ι Z : Type*} [Fintype D] [Fintype ι] [Fintype Z]
    {T S : Finset I} {i : I → D → ι} {b : I → D → ℝ} {O : I → Z → ℝ}

theorem SqTgCross_apply
    (h : SqTgCrossBudget s M u ρ₀ δ m C c Λ H slope (Fintype.card ι))
    (hP : SqPrCross i b O s M u ρ₀ δ m C T)
    (hS : S ⊆ T) (he : 0 < E) (hH : E ≤ H) (hw : Λ*(c*w) ≤ 5/2*E)
    {x : ι → ℝ} (hx : SqPrSq x ≤ s^2*w)
    (v : Z → ℝ)
    (hy : Λ * SqTgEnergy T (fun j => SqPrEval (i j) (b j) x + SqPrOffset O v j) ≤ 5*E) :
    ((S.filter fun j => 1/20 ≤ |SqPrEval (i j) (b j) x|).card:ℝ) ≤ slope*E := by
  obtain ⟨ρ,hρ,hr,hd,hu,heq,hcost⟩ := SqTgCross_scale h he hH hw
  have hs (a : ι) : |x a| ≤ u := by
    rw [← sq_le_sq₀ (abs_nonneg _) h.sup,sq_abs]
    exact (SqPrSq_coord x a).trans (hx.trans hu)
  have hh := hP x v ρ hρ hr (hx.trans hd) hs
    (le_of_mul_le_mul_left (hy.trans_eq heq) h.curvature)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hh.trans hcost)
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact SqPrSpikes_mem.mpr ⟨hS hj,h.threshold.trans hj'⟩

end




section
open Finset
variable {I Z : Type*} [Fintype Z] {T S : Finset I} {O : I → Z → ℝ}
    {L : ℝ} {z : I → ℤ}

def SqTgOffsets (O : I → Z → ℝ) (T : Finset I) (z : I → ℤ) (L : ℝ) : Prop :=
  ∀ a b : ℝ, ∃ d : Z → ℝ, ∀ i ∈ T, SqPrOffset O d i = (z i:ℝ)/L*a+b

noncomputable def SqTgOffsetPair (y : I → ℝ) (i : I) : Fin 2 → ℝ := ![y i,1]

theorem SqTgOffsets_pair {y : I → ℝ} {k : ℝ}
    (hy : ∀ i ∈ T, (z i:ℝ)/L = k*y i) :
    SqTgOffsets (SqTgOffsetPair y) T z L := by
  intro a b
  refine ⟨![k*a,b],fun i hi => ?_⟩
  rw [SqPrOffset, Fin.sum_univ_two, hy i hi]
  change y i * (k*a)+1*b = _
  ring

theorem SqTgOffsets_trim {y : I → ℤ} {q : ℤ} (hq : q ≠ 0)
    (hy : ∀ i ∈ T, y i = q*z i) (L : ℝ) :
    SqTgOffsets (SqTgOffsetPair (fun i => (y i:ℝ))) T z L := by
  refine SqTgOffsets_pair (k := (q:ℝ)⁻¹/L) (fun i hi => ?_)
  rw [hy i hi,Int.cast_mul]
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  rw [div_mul_eq_mul_div, inv_mul_cancel_left₀ hq']

variable {ι κ D Γ : Type*} [Fintype ι] [Fintype D] [AddCommGroup Γ]
    {R : κ → ι → ℤ} {s M u ρ₀ δ m C c Λ H slope : ℝ} {B : ℕ}
    {b : ι → ℝ} {v : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {W : I → D → SqMdDraw ι B}

noncomputable def SqTgRaw (s : ℝ) (x : SqAnSpace R) (a : ι) : ℝ :=
  s*x.fst.val a

lemma SqTgRaw_bound (s : ℝ) (x : SqAnSpace R) : SqPrSq (SqTgRaw s x) ≤ s^2*‖x‖^2 := by
  unfold SqTgRaw
  rw [SqPrSq_scale]
  exact mul_le_mul_of_nonneg_left (SqTgSpace_bounds x).1 (sq_nonneg _)

lemma SqTgMain_normalized (hB : 0 < (B:ℝ))
    (W : I → D → SqMdDraw ι B) (S : Finset I) (s : ℝ) (x : SqAnSpace R) (i : S) :
    SqTgMain R (s/B) (SqAnWord ∘ W) S x i =
      SqPrEval (SqPrLetters W i) (SqPrCoeffs SqPrDifference W i) (SqTgRaw s x) := by
  rw [SqTgMain,Function.comp_apply,SqAnWord_real hB,← mul_assoc,div_mul_cancel₀ _ hB.ne']
  exact (SqPrEval_scale _ _ _ _).symm

lemma SqTgActual_error (h : SqAnModel R b v e g A (s/B) L)
    (hB : 0 < (B:ℝ)) (x : SqAnSpace R) {d : Z → ℝ}
    (hd : ∀ i ∈ T, SqPrOffset O d i = (z i:ℝ)/L*x.snd 0+x.snd 1)
    (herr : SqTgEnergy T (fun i => SqAnDot (SqAnWord (W i)) b / L) ≤ c/50) :
    SqTgEnergy T (fun i => SqPrEval (SqPrLetters W i) (SqPrCoeffs SqPrDifference W i)
      (SqTgRaw s x) + SqPrOffset O d i -
        SqTgEval A (SqAnRows v e g (SqAnWord ∘ W) z) x i) ≤ c*‖x‖^2/50 := by
  refine le_trans (le_of_eq (SqTgEnergy_congr (y := fun i =>
    -(x.snd 0) * (SqAnDot (SqAnWord (W i)) b / L)) ?_)) ?_
  · intro i hi
    have hh := SqTgModel_error h T (SqAnWord ∘ W) z x ⟨i,hi⟩
    rw [SqTgMain_normalized hB, SqTgOff] at hh
    rw [hd i hi]
    exact hh
  · rw [SqTgEnergy_scale,neg_sq]
    have h0 := (SqTgSpace_bounds x).2.1
    refine (mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg _) h0 2)
      herr (SqTgEnergy_nonneg _ _) (sq_nonneg _)).trans ?_
    exact le_of_eq (by ring)

theorem SqTgModel_cross (h : SqAnModel R b v e g A (s/B) L) (hB : 0 < (B:ℝ))
    (hnum : SqTgCrossBudget s M u ρ₀ δ m C c Λ H slope (Fintype.card ι))
    (hP : SqPrCross (SqPrLetters W) (SqPrCoeffs SqPrDifference W) O s M u ρ₀ δ m C T)
    (ho : SqTgOffsets O T z L)
    {f : ℕ} {a : ℝ} (hS : SqTgThin T S f)
    (hΓ : SqTgLocal (SqTgEval A (SqAnRows v e g (SqAnWord ∘ W) z)) T f a)
    (ha : a ≤ c/50)
    (herr : SqTgEnergy T (fun i => SqAnDot (SqAnWord (W i)) b / L) ≤ c/50) :
    SqTgCross (SqTgMain R (s/B) (SqAnWord ∘ W) S) (SqTgOff R L z S)
      (fun x => ‖x‖^2) c Λ H slope := by
  intro x E he hH hx hy
  obtain ⟨d,hd⟩ := ho (x.snd 0) (x.snd 1)
  let y (i : I) := SqPrEval (SqPrLetters W i) (SqPrCoeffs SqPrDifference W i)
    (SqTgRaw s x) + SqPrOffset O d i
  have heq : (fun i : S => SqTgMain R (s/B) (SqAnWord ∘ W) S x i +
      SqTgOff R L z S x i) = fun i : S => y i := by
    funext i
    unfold y
    rw [SqTgMain_normalized hB, SqTgOff, hd i (hS.1 i.property)]
  rw [heq,SqTgEnergy_attach] at hy
  have ht := SqTgRestore hΓ hS ha hnum.cutoff.le hnum.curvature he.le x hx y hy
    (SqTgActual_error h hB x hd herr)
  simp_rw [SqTgMain_normalized hB]
  rw [SqTgCount_attach S (fun j => 1/20 ≤
    |SqPrEval (SqPrLetters W j) (SqPrCoeffs SqPrDifference W j) (SqTgRaw s x)|)]
  exact SqTgCross_apply hnum hP hS.1 he hH hx (SqTgRaw_bound s x) d ht

end



section
open Finset
variable {I Z ι κ D Γ : Type*} [Fintype Z] [Fintype ι] [Fintype D] [AddCommGroup Γ]
    {R : κ → ι → ℤ} {s M u ρ₀ δ m C Λ H L slope w : ℝ} {B U r : ℕ}
    {b : ι → ℝ} {v : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {W : I → D → SqMdDraw ι B} {z : I → ℤ}
    {T S : Finset I} {O : I → Z → ℝ}
    {p : SqTgParams} {q : SqTgPlan} {y : Fin r → SqAnSpace R} {n : Fin r → I → ℤ}

theorem SqTgChosen_model_low (h : SqAnModel R b v e g A (s/B) L)
    (hB : 0 < (B:ℝ)) (hL : 0 < L)
    (hvalid : SqTgValid p q)
    (hi : SqTgInputs p A (SqAnRows v e g (SqAnWord ∘ W) z) T)
    (ht : SqTgChosen p q A (SqAnRows v e g (SqAnWord ∘ W) z) T S n y)
    (hl : SqTgLowBudget p q H Λ w)
    (hn : SqTgCrossBudget s M u ρ₀ δ m C p.cutoff Λ H slope (Fintype.card ι))
    (hP : SqPrCross (SqPrLetters W) (SqPrCoeffs SqPrDifference W) O s M u ρ₀ δ m C T)
    (ho : SqTgOffsets O T z L)
    (hz : ∀ i ∈ T, |(z i:ℝ)+SqAnDot (SqAnWord (W i)) b| ≤ 3*L)
    (herr : SqTgEnergy T (fun i => SqAnDot (SqAnWord (W i)) b / L) ≤ p.cutoff/50)
    (hw : 0 < w) (hU : 20*H ≤ (U:ℝ)^2) :
    SqRdLow (SqTgSpace (SqTgAdj A y)
      (SqTgRows (SqAnRows v e g (SqAnWord ∘ W) z) n) S) Λ w H slope U := by
  have hh := hl.high r ht.few
  have hg : p.localBound ≤ p.cutoff/50 := by
    unfold SqTgLocalBound at hh
    linarith only [hh, hvalid.cutoff, mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
      (hvalid.residual _ ht.few.le)]
  have he := SqTgModel_cross h hB hn hP ho (SqTgThin_mono ht.thin hvalid.total)
    hi.gram hg herr
  refine SqTgChosen_rdLow hvalid hi ht (hl.small _ ht.few) hh hl.tolerance hl.cutoff
    hn.curvature hw (hl.cut _ ht.few) (hl.point _ ht.few) (hl.tag _ ht.few) ?_ he hU
  refine SqTgModel_offset h hl.cutoff hl.main ?_ ((SqTgEnergy_mono ht.thin.1 _).trans herr)
  intro i hi'
  rw [abs_div,abs_of_pos hL,div_le_iff₀ hL]
  exact hz i (ht.thin.1 hi')



theorem SqTgLow_select
    (h : SqAnModel R b v e g A (s/B) L) (hB : 0 < (B:ℝ)) (hL : 0 < L)
    {t a d N : ℕ} (hscale : SqTgScaleInput p t a d N)
    (hi : SqTgInputs p A (SqAnRows v e g (SqAnWord ∘ W) z) T)
    (hl : SqTgLowBudget p (SqTgSchedule p t a d N) H Λ w)
    (hn : SqTgCrossBudget s M u ρ₀ δ m C p.cutoff Λ H slope (Fintype.card ι))
    (hP : SqPrCross (SqPrLetters W) (SqPrCoeffs SqPrDifference W) O s M u ρ₀ δ m C T)
    (ho : SqTgOffsets O T z L)
    (hz : ∀ i ∈ T, |(z i:ℝ)+SqAnDot (SqAnWord (W i)) b| ≤ 3*L)
    (herr : SqTgEnergy T (fun i => SqAnDot (SqAnWord (W i)) b / L) ≤ p.cutoff/50)
    (hw : 0 < w) (hU : 20*H ≤ (U:ℝ)^2)
    {step error : ℝ} (hstep : step ≤ 1/(t:ℝ)^220) (he : 1/(t:ℝ)^218 ≤ error) :
    ∃ (r : ℕ) (S : Finset I) (n : Fin r → I → ℤ) (y : Fin r → SqAnSpace R),
      SqTgChosen p (SqTgSchedule p t a d N) A (SqAnRows v e g (SqAnWord ∘ W) z) T S n y ∧
      (r:ℝ)*Real.sqrt (SqTgGrowth d ^ r*p.tolerance)*step ≤ error ∧
      SqRdLow (SqTgSpace (SqTgAdj A y)
        (SqTgRows (SqAnRows v e g (SqAnWord ∘ W) z) n) S) Λ w H slope U := by
  have hv := SqTgSchedule_valid hscale
  obtain ⟨r,S,n,y,ht⟩ := SqTgSelect hv hi
  refine ⟨r,S,n,y,ht,?_,SqTgChosen_model_low h hB hL hv hi ht hl hn hP ho hz herr hw hU⟩
  exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans
    ((SqTgScale_mesh hscale ht.few.le).trans he)

end




section
variable {α s M u ρ₀ δ m C c Λ H slope : ℝ} {a d t D N : ℕ} {p : SqTgParams}

lemma SqTgQ_fourth (hα : α ≤ 1/4) (ht : 1 ≤ t) :
    (SqTgQ α t:ℝ)^4 ≤ (t:ℝ) := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have he : α*((4:ℕ):ℝ) ≤ 1 := by norm_num; linarith
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
    (by positivity : 0 ≤ (t:ℝ)^α)) 4).trans ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht' he

lemma SqTgCross_flat {q a : ℝ} (ha : 1 ≤ a) (hq : a^4 ≤ q)
    (hu : q^(-1/4:ℝ) ≤ u) : a^2 ≤ q*u^2 := by
  have hq' := (one_le_pow₀ ha).trans hq
  have hp : 0 < q := zero_lt_one.trans_le hq'
  have hu' : 0 ≤ q^(-1/4:ℝ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu' hu 2) hp.le)
  rw [← Real.rpow_mul_natCast hp.le,mul_comm q,← Real.rpow_add_one hp.ne']
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact (Real.le_sqrt (sq_nonneg a) hp.le).mpr (by rwa [← pow_mul])

lemma SqTgCross_scaleCost {q a : ℝ} (ha : 2 ≤ a) (hq : a^4 ≤ q)
    (hm : q^4 ≤ a*m) (hρ : q^(-1:ℝ) ≤ ρ₀) (hΛ : 1 ≤ Λ) :
    2*a ≤ Λ*m*ρ₀^2 := by
  have ha0 : (0:ℝ) < a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hq1 := (one_le_pow₀ ha1).trans hq
  have hq0 : 0 < q := by linarith
  have hm0 : 0 < m := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hm) ha0.le
  have hΛ0 : 0 < Λ := by linarith
  rw [Real.rpow_neg_one] at hρ
  refine le_trans ?_ (mul_le_mul (le_mul_of_one_le_left hm0.le hΛ)
    (pow_le_pow_left₀ (inv_nonneg.mpr hq0.le) hρ 2) (sq_nonneg _) (by positivity))
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ha0
  have hh : a*(2*a) ≤ q^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hq 2)
    rw [← pow_mul]
    have h3 := pow_le_pow_right₀ ha1 (show 3 ≤ 4*2 by decide)
    linarith only [h3,mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
  refine le_trans ?_ hm
  rw [← mul_assoc,show q^4 = q^2 * q^2 by ring]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

lemma SqTgCross_flatCost {q a : ℝ} (ha : 1 ≤ a) (hq : a^4 ≤ q)
    (hc : 0 < c) (hd : q*s^2 ≤ a*c) (hu : q^(-1/4:ℝ) ≤ u)
    (hΛ : 1 ≤ Λ) (hH : 5*H ≤ 2*a) :
    s^2*(5/2*H) ≤ Λ*c*u^2 := by
  have hq0 : 0 < q := zero_lt_one.trans_le ((one_le_pow₀ ha).trans hq)
  have ha0 := zero_lt_one.trans_le ha
  have h1 := mul_le_mul_of_nonneg_left (SqTgCross_flat ha hq hu) hc.le
  have h2 := mul_le_mul_of_nonneg_right hd ha0.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc.le hΛ)
    (sq_nonneg u))
  refine (mul_le_mul_of_nonneg_left (show 5/2*H ≤ a by linarith) (sq_nonneg s)).trans ?_
  apply le_of_mul_le_mul_left _ hq0
  linarith only [h1,h2]

lemma SqTgScale_lowSize (h : SqTgScaleInput p t a d N) (htol : p.tolerance = 4*H) :
    5*H ≤ 2*a := by
  have hh := SqTgScale_residual h (Nat.zero_le d)
  rw [pow_zero, one_mul] at hh
  linarith [Nat.cast_nonneg (α := ℝ) a]

lemma SqTgQ_min (ha : 10000 ≤ SqTgScale α d t) :
    (SqTgScale α d t:ℝ)^4 ≤ (SqTgQ α t:ℝ) := by
  have hp : 0 < SqTgScale α d t := by omega
  exact_mod_cast (Nat.pow_le_pow_right hp (show 4 ≤ 10000*(d+1) by omega)).trans
    (SqTgScale_bounds ha).1

theorem SqTgScale_cross (h : SqTgScaleInput p t (SqTgScale α d t) d N)
    (hα : α ≤ 1/4) (htol : p.tolerance = 4*H) (hΛ : 1 ≤ Λ)
    (hc : (t:ℝ) ≤ SqTgScale α d t*p.cutoff) (hm : (t:ℝ) ≤ SqTgScale α d t*m)
    (hs : (SqTgQ α t:ℝ)*s^2 ≤ (t:ℝ))
    (hM : m ≤ 2*p.cutoff*M)
    (hu : (SqTgQ α t:ℝ)^(-1/4:ℝ) ≤ u)
    (hρ : (SqTgQ α t:ℝ)^(-1:ℝ) ≤ ρ₀)
    (hδ : δ ≤ 1/60)
    (hcost : 5*C*D/(Λ*m) ≤ slope) :
    SqTgCrossBudget s M u ρ₀ δ m C p.cutoff Λ H slope D := by
  have ha := h.scale
  have hat := h.order
  have ht : 1 ≤ t := by omega
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ha2 : (2:ℝ) ≤ SqTgScale α d t := by exact_mod_cast (show 2 ≤ _ by omega)
  have hc' := pos_of_mul_pos_right (ht0.trans_le hc) (Nat.cast_nonneg _)
  have hm' := pos_of_mul_pos_right (ht0.trans_le hm) (Nat.cast_nonneg _)
  have hq := SqTgQ_min ha
  have hh := SqTgScale_lowSize h htol
  exact ⟨hc',zero_lt_one.trans_le hΛ,hm',(by positivity : 0 ≤
      (SqTgQ α t:ℝ)^(-1/4:ℝ)).trans hu,
    (by positivity : 0 ≤ (SqTgQ α t:ℝ)^(-1:ℝ)).trans hρ,hM,
    SqTgCross_flatCost (by linarith) hq hc' (hs.trans hc) hu hΛ hh,
    hh.trans (SqTgCross_scaleCost ha2 hq ((SqTgQ_fourth hα ht).trans hm) hρ hΛ),
    by linarith,hcost⟩

end


section
open Finset

open scoped Classical RealInnerProductSpace

variable {ι κ D I Γ : Type*} [Fintype ι] [Fintype D] [AddCommGroup Γ]
    {R : κ → ι → ℤ} {s L C : ℝ} {Q f B : ℕ} {b : ι → ℝ}
    {v : ι → Γ} {e g : Γ} {z : I → ℤ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {W : I → D → SqMdDraw ι B} {T : Finset I}

theorem SqAnScalar_size (w : D → SqMdDraw ι B) {z : ℤ}
    (hb : ∀ i, |b i| ≤ Q) (hz : |(z:ℝ)| ≤ 2*L)
    (hL : (Fintype.card D:ℝ)*B*Q ≤ L) :
    |(z:ℝ)+SqAnDot (SqAnWord w) b| ≤ 3*L := by
  have hh (i : ι) : ‖b i‖ ≤ Q := by rw [Real.norm_eq_abs]; exact hb i
  have hd := SqAnDot_norm (SqAnWord w) b hh
  rw [Real.norm_eq_abs] at hd
  have hu := hd.trans ((mul_le_mul_of_nonneg_right (SqAnWord_length _)
    (Nat.cast_nonneg Q)).trans hL)
  exact (abs_add_le _ _).trans (by linarith)

theorem SqAnSq_three (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]

theorem SqAnLocal_sum {F : Finset I} {x a : I → ℝ} {l t X D : ℝ}
    (hx : ∑ i ∈ F, x i ^ 2 ≤ D * X)
    (ha : ∀ i ∈ F, |a i| ≤ 3)
    (hX : 0 ≤ X) (hD : 0 ≤ D) (hf : F.card ≤ f) :
    ∑ i ∈ F, (x i + a i * l + t)^2 ≤ (3*D + 27*f) * (X+l^2+t^2) := by
  have hi (i : I) (h : i ∈ F) : (x i + a i * l + t)^2 ≤
      3 * (x i^2 + 9 * (l^2+t^2)) := by
    refine (SqAnSq_three _ _ _).trans ?_
    have h' : (a i)^2 ≤ (3:ℝ)^2 := sq_le_sq.mpr ((ha i h).trans (le_abs_self _))
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg l), sq_nonneg t]
  have hb := sum_le_sum hi
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hb
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf : (F.card:ℝ) ≤ f)
    (show 0 ≤ 9 * (l^2+t^2) by positivity)
  have he : 0 ≤ D * (l^2+t^2) := by positivity
  have he' : 0 ≤ (f:ℝ)*X := by positivity
  linarith

theorem SqAnLocal_main {i : I → D → ι} {c : I → D → ℝ}
    (h : SqPrLocal i c f C) (hscale : (Fintype.card D:ℝ)*s^2 = Fintype.card ι)
    {F : Finset I} (hf : F.card ≤ f) (x : SqAnKer R) :
    ∑ w ∈ F, (SqAnMainLinear i c s R x w)^2 ≤ C * Fintype.card ι * ‖x‖^2 := by
  have hh := mul_le_mul_of_nonneg_left (h F hf (fun a => x.val a)) (sq_nonneg s)
  change ∑ w ∈ F, (s * SqPrEval (i w) (c w) (fun a => x.val a))^2 ≤ _
  simp only [mul_pow,← mul_sum]
  refine hh.trans_eq ?_
  rw [SqAnKer_norm,← hscale,SqPrSq]
  ring



theorem SqAnModel_local (h : SqAnModel R b v e g A (s/B) L)
    (hB : 0 < (B:ℝ)) (hL : 0 < L)
    (hl : SqPrLocal (SqPrLetters W) (SqPrCoeffs SqPrDifference W) f C)
    (hC : 0 ≤ C) (hscale : (Fintype.card D:ℝ)*s^2 = Fintype.card ι)
    (hz : ∀ i ∈ T, |(z i:ℝ)+SqAnDot (SqAnWord (W i)) b| ≤ 3*L) :
    SqTgLocal (SqTgEval A (SqAnRows v e g (SqAnWord ∘ W) z)) T f
      (3*(C*Fintype.card ι)+27*f) := by
  intro F hF hf p
  let a := fun i => ((z i:ℝ) + SqAnDot (SqAnWord (W i)) b)/L
  have ha (i : I) (hi : i ∈ F) : |a i| ≤ 3 := by
    unfold a
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
    exact hz _ (hF hi)
  have hh := SqAnLocal_sum (l:=p.snd 0) (t:=p.snd 1)
    (SqAnLocal_main hl hscale hf p.fst) ha (sq_nonneg _) (by positivity) hf
  unfold SqTgEnergy
  simp_rw [SqTgEval_apply, SqAnModel_normalized h hB]
  rw [SqAnSpace_norm, ← SqAnKer_norm]
  exact hh

end




section
open Finset
variable {I ι D : Type*} [Fintype ι] [Fintype D]
    {B Q t : ℕ} {L c : ℝ} {S : Finset I} {b : ι → ℝ}
    {W : I → D → SqMdDraw ι B} {z : I → ℤ}

lemma SqTgScalar_primary (w : D → SqMdDraw ι B) (hb : ∀ i, |b i| ≤ Q) :
    |SqAnDot (SqAnWord w) b| ≤ (Fintype.card D:ℝ)*B*Q := by
  have hh (i : ι) : ‖b i‖ ≤ Q := by rw [Real.norm_eq_abs]; exact hb i
  have hd := SqAnDot_norm (SqAnWord w) b hh
  rw [Real.norm_eq_abs] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (SqAnWord_length _) (Nat.cast_nonneg _))

lemma SqTgScalar_div (ht : 1 ≤ (t:ℝ)) (hL : 0 < L)
    (hq : Fintype.card D ≤ t) (hB : B ≤ t) (hQ : (Q:ℝ)*(t:ℝ)^4 ≤ L) :
    (Fintype.card D:ℝ)*B*Q/L ≤ 1/(t:ℝ)^2 := by
  have ht0 : (0:ℝ) < t := by linarith
  rw [div_le_div_iff₀ hL (by positivity),one_mul]
  have h1 : (Fintype.card D:ℝ)*B ≤ (t:ℝ)*t :=
    mul_le_mul (Nat.cast_le.mpr hq) (Nat.cast_le.mpr hB) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg Q)) (sq_nonneg _)).trans ?_
  exact le_trans (le_of_eq (by ring)) hQ

lemma SqTgScalar_cost (ht : (100:ℝ) ≤ t) (hS : S.card ≤ t^2) (hc : 1 ≤ c) :
    (S.card:ℝ)*(1/(t:ℝ)^2)^2 ≤ c/50 := by
  have h0 : (0:ℝ) < t := by linarith
  have h1 : (S.card:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast hS
  refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (t:ℝ))]

theorem SqTgScalar_bound (ht : (100:ℝ) ≤ t) (hL : 0 < L)
    (hq : Fintype.card D ≤ t) (hB : B ≤ t) (hQ : (Q:ℝ)*(t:ℝ)^4 ≤ L)
    (hS : S.card ≤ t^2) (hc : 1 ≤ c) (hb : ∀ i, |b i| ≤ Q)
    (hz : ∀ i ∈ S, |(z i:ℝ)| ≤ 2*L) :
    (∀ i ∈ S, |(z i:ℝ)+SqAnDot (SqAnWord (W i)) b| ≤ 3*L) ∧
    SqTgEnergy S (fun i => SqAnDot (SqAnWord (W i)) b / L) ≤ c/50 := by
  have h1 : (1:ℝ) ≤ t := by linarith
  have h2 := SqTgScalar_div h1 hL hq hB hQ
  have h3 : (Fintype.card D:ℝ)*B*Q ≤ L :=
    (div_le_one hL).mp (h2.trans (one_div_le_one_div_of_le one_pos (one_le_pow₀ h1) |>.trans
      (by norm_num)))
  refine ⟨fun i hi => SqAnScalar_size _ hb (hz i hi) h3,
    SqTgModel_offset_bound ?_ (SqTgScalar_cost ht hS hc)⟩
  intro i _
  rw [abs_div,abs_of_pos hL]
  exact (div_le_div_of_nonneg_right (SqTgScalar_primary (W i) hb) hL.le).trans h2

omit [Fintype ι] in
lemma SqTgScalar_multiple {r : ι → ℝ} (Q : ℕ) (hr : ∀ i, |r i| ≤ 1) :
    ∀ i, |((Q:ℝ) • r) i| ≤ Q := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hr i)

end




section
open Finset
variable {ι J I Γ : Type*} [Fintype ι] [AddCommGroup Γ]
    {R : J → ι → ℤ} {s L D X H U M : ℝ} {b : ι → ℝ} {a : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)} {S : Finset I}
    {w : I → ι → ℤ} {z : I → ℤ} {x : S → ℝ} {k : ℤ}
    {r : ℕ} {v : Fin r → SqAnSpace R} {n : Fin r → I → ℤ}



theorem SqTgModel_kernel {P : Type*} [Fintype P]
    (ha : SqAnModel R b a e g A s L)
    (w : P → ι → ℤ) (z : P → ℤ) (hz : ∀ i, (z i:ℝ)+SqAnDot (w i) b = 0)
    (hop : ∀ y : SqAnKer R,
      (∑ i, (SqAnDot (w i) (fun j => y.val j))^2) ≤ U^2*‖y‖^2)
    (hcost : s^2*U^2 ≤ M^2) (p : SqAnSpace R) :
    (∑ i, (A p (SqAnForm a e g (w i) (z i) 0))^2) ≤ M^2*‖p‖^2 := by
  simp only [ha p,SqAnBaseMap_eval,hz,zero_div,zero_mul,Int.cast_zero,add_zero,mul_pow,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hop p.fst) (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hcost (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_fst_le _ p) _)
    (sq_nonneg _) (sq_nonneg _)

lemma SqTgModel_grade (ha : SqAnModel R b a e g A s L) (k : ℤ) (p : SqAnSpace R) :
    A p (k • g) = (k:ℝ)*p.snd 1 := by
  simpa only [SqAnForm,SqAnBaseMap_eval,SqAnDot,Pi.zero_apply,zero_smul,sum_const_zero,
    Int.cast_zero,mul_zero,zero_add,zero_div,zero_mul] using ha p 0 0 k

lemma SqTgWeighted_base (ha : SqAnModel R b a e g A s L)
    (hgrade : ∑ i, x i = (k:ℝ))
    (hmain : ∀ y : SqAnKer R, ∑ i : S, x i*SqAnDot (w i) (fun j => y.val j) = 0)
    (z : I → ℤ) (p : SqAnSpace R) :
    A p (k • g) - ∑ i : S, x i*A p (SqAnRows a e g w z i) =
      -(∑ i : S, x i*(((z i:ℝ)+SqAnDot (w i) b)/L))*p.snd 0 := by
  have hh : (∑ i : S, x i * (s * SqAnDot (w i) (fun j => p.fst.val j))) = 0 := by
    simp_rw [mul_left_comm (x _) s]
    rw [← mul_sum, hmain p.fst, mul_zero]
  simp only [SqTgModel_grade ha,SqAnModel_row ha,mul_add,sum_add_distrib,hh]
  simp_rw [← mul_assoc (x _) (((z _:ℝ)+_)/L)]
  rw [← sum_mul,← sum_mul,hgrade]
  ring

lemma SqTgWeighted_scalar (hx : ∀ i, |x i| ≤ X) (hX : 0 ≤ X) {y : I → ℝ}
    (hy : ∀ i : S, x i ≠ 0 → |y i| ≤ H) (hH : 0 ≤ H) :
    |∑ i : S, x i*y i| ≤ S.card*(X*H) := by
  have hh (i : S) : |x i*y i| ≤ X*H := by
    by_cases h : x i = 0
    · simpa [h] using mul_nonneg hX hH
    rw [abs_mul]
    exact mul_le_mul (hx i) (hy i h) (abs_nonneg _) hX
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => hh i)



theorem SqTgWeighted_late {P : Type*} [Fintype P]
    {B Q t : ℕ} {W : I → P → SqMdDraw ι B} {F : ℝ} {a : ι → ℝ}
    (ht : 0 < t) (hL : 0 < L) (hx : ∀ i, |x i| ≤ X) (hX : 0 ≤ X)
    (hN : (S.card:ℝ) ≤ F*t) (hF : 2*F*X ≤ t) (hB : B ≤ Fintype.card P)
    (hQ : (Fintype.card P:ℝ)^2*Q*t^2 ≤ L) (ha : ∀ i, |a i| ≤ 1)
    (hz : ∀ i : S, x i ≠ 0 → |(z i:ℝ)| * (t:ℝ)^2 ≤ L) :
    |∑ i : S, x i*(((z i:ℝ)+SqAnDot (SqAnWord (W i)) ((Q:ℝ) • a))/L)| ≤ 1 := by
  let y (i : I) := ((z i:ℝ)+SqAnDot (SqAnWord (W i)) ((Q:ℝ) • a))/L
  have ht2 : 0 < (t:ℝ)^2 := by positivity
  have hy : ∀ i : S, x i ≠ 0 → |y i| ≤ 2/(t:ℝ)^2 := by
    intro i hi
    have hh := SqTgScalar_primary (W i) (SqTgScalar_multiple Q ha)
    have hq : (Fintype.card P:ℝ)*B ≤ (Fintype.card P:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB) (Nat.cast_nonneg _)
    have hu := (mul_le_mul_of_nonneg_right
      (hh.trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))) ht2.le).trans hQ
    unfold y
    rw [abs_div,abs_of_pos hL,div_le_div_iff₀ hL ht2]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) ht2.le).trans ?_
    rw [add_mul,two_mul]
    exact add_le_add (hz i hi) hu
  refine (SqTgWeighted_scalar hx hX hy (by positivity)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_one ht2]
  linarith only [mul_le_mul_of_nonneg_right hN hX,
    mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg (α := ℝ) t)]



theorem SqTgWeighted_grade (ha : SqAnModel R b a e g A s L)
    (hr : SqTgResidual A (SqAnRows a e g w z) S n v D)
    (hx : ∀ i, |x i| ≤ X) (hgrade : ∑ i, x i = (k:ℝ))
    (hmain : ∀ y : SqAnKer R, ∑ i : S, x i*SqAnDot (w i) (fun j => y.val j) = 0)
    (hz : |∑ i : S, x i*(((z i:ℝ)+SqAnDot (w i) b)/L)| ≤ H)
    (hM : 0 ≤ M) (hsize : H^2+(2*((r:ℝ)/4)+2*(r*((S.card:ℝ)*X^2*D))) ≤ M^2)
    (p : SqTgDual (SqAnSpace R) r) :
    |SqTgAdj A v p (SqTgRounded A v (k • g)) -
      ∑ i : S, x i*SqTgAdj A v p (SqTgRows (SqAnRows a e g w z) n i)| ≤ M*‖p‖ := by
  refine SqTgWeighted_short hr hx _ (sq_nonneg _) ?_ hM hsize p
  intro q
  rw [SqTgWeighted_base ha hgrade hmain,mul_pow,neg_sq]
  have h0 := (SqTgSpace_bounds q).2.1
  exact mul_le_mul (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2)
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2)
    (sq_nonneg _) (sq_nonneg _)

end


section
open Finset

open scoped Classical

variable {ι κ : Type*} [Fintype ι] {R : κ → ι → ℤ} {s L : ℝ} {b : ι → ℝ}



noncomputable def SqAnFreeMap (R : κ → ι → ℤ) (b : ι → ℝ) (s L : ℝ) :
    ((ι → ℤ) × ℤ × ℤ) →+ (SqAnSpace R →ₗ[ℝ] ℝ) where
  toFun p := SqAnBaseMap s L b p.1 p.2.1 p.2.2 R
  map_zero' := by
    ext x
    simp [SqAnBaseMap_eval, SqAnDot]
  map_add' p q := by
    ext x
    simp only [SqAnBaseMap_eval, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      Int.cast_add, SqAnDot_apply, Pi.add_apply, add_mul, sum_add_distrib]
    ring

noncomputable abbrev SqAnImage (R : κ → ι → ℤ) (b : ι → ℝ) (s L : ℝ) :=
  (SqAnFreeMap R b s L).range

noncomputable def SqAnPoint (R : κ → ι → ℤ) (b : ι → ℝ) (s L : ℝ) :
    ((ι → ℤ) × ℤ × ℤ) →+ SqAnImage R b s L :=
  (SqAnFreeMap R b s L).rangeRestrict

noncomputable def SqAnLetter (R : κ → ι → ℤ) (b : ι → ℝ) (s L : ℝ) (i : ι) :
    SqAnImage R b s L := SqAnPoint R b s L (Pi.single i 1,0,0)

noncomputable def SqAnUnit (R : κ → ι → ℤ) (b : ι → ℝ) (s L : ℝ) :
    SqAnImage R b s L := SqAnPoint R b s L (0,1,0)

noncomputable def SqAnGrade (R : κ → ι → ℤ) (b : ι → ℝ) (s L : ℝ) :
    SqAnImage R b s L := SqAnPoint R b s L (0,0,1)

noncomputable def SqAnAction (R : κ → ι → ℤ) (b : ι → ℝ) (s L : ℝ) :
    SqAnSpace R →ₗ[ℝ] (SqAnImage R b s L →+ ℝ) where
  toFun p := {
    toFun := fun x => x.val p
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  map_add' x y := by ext a; exact map_add a.val x y
  map_smul' t p := by ext a; exact map_smul a.val t p

theorem SqAnLetter_sum (w : ι → ℤ) :
    SqAnDot w (SqAnLetter R b s L) = SqAnPoint R b s L (w,0,0) := by
  unfold SqAnDot SqAnLetter
  simp_rw [← map_zsmul, ← map_sum]
  apply congrArg
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply, Finset.sum_apply]

theorem SqAnForm_point (w : ι → ℤ) (z k : ℤ) :
    SqAnForm (SqAnLetter R b s L) (SqAnUnit R b s L) (SqAnGrade R b s L) w z k =
      SqAnPoint R b s L (w,z,k) := by
  rw [SqAnForm, SqAnLetter_sum, SqAnUnit, SqAnGrade, ← map_zsmul, ← map_zsmul,
    ← map_add, ← map_add]
  apply congrArg
  ext <;> simp

theorem SqAnImage_generate (R : κ → ι → ℤ) (b : ι → ℝ) (s L : ℝ) :
    SqAnGenerate (SqAnLetter R b s L) (SqAnUnit R b s L) (SqAnGrade R b s L) := by
  intro y
  obtain ⟨⟨w,z,k⟩,hy⟩ := y.prop
  exact ⟨w,z,k,(SqAnForm_point _ _ _).trans (Subtype.ext hy)⟩

theorem SqAnImage_model (R : κ → ι → ℤ) (b : ι → ℝ) (s L : ℝ) :
    SqAnModel R b (SqAnLetter R b s L) (SqAnUnit R b s L) (SqAnGrade R b s L)
      (SqAnAction R b s L) s L := by
  intro p w z k
  rw [SqAnForm_point]
  rfl

theorem SqAnImage_relations {r : ι → ℝ} {n : κ → ℤ} (Q : ℕ) (s L : ℝ)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) :
    SqAnRelations R n Q (SqAnLetter R ((Q:ℝ) • r) s L)
      (SqAnUnit R ((Q:ℝ) • r) s L) := by
  intro j
  rw [SqAnLetter_sum,SqAnUnit, ← map_nsmul, ← map_zsmul]
  rw [show n j • Q • ((0,1,0) : (ι → ℤ) × ℤ × ℤ) = (0,n j * (Q:ℤ),0) by ext <;> simp]
  apply Subtype.ext
  ext p
  change SqAnBaseMap s L ((Q:ℝ) • r) (R j) 0 0 R p =
    SqAnBaseMap s L ((Q:ℝ) • r) 0 (n j * (Q:ℤ)) 0 R p
  have he (y : ι → ℝ) : SqAnDot (0 : ι → ℤ) y = 0 := by simp [SqAnDot]
  rw [SqAnBaseMap_eval,SqAnBaseMap_eval,SqAnDot_scale,hr,SqAnKer_zero,he,he]
  push_cast
  ring

end






section
open Finset

variable {ι J I Γ : Type*} [Fintype ι] [AddCommGroup Γ]
    {R : J → ι → ℤ} {s L : ℝ} {b : ι → ℝ} {a : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {M : ℕ}

noncomputable def SqTrMainEval (A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) (s : ℝ) :
    SqAnKer R →ₗ[ℝ] (Γ →+ ℝ) where
  toFun x := A (SqTgPair (s⁻¹ • x) 0)
  map_add' x y := by
    rw [smul_add,← map_add]
    simpa only [add_zero] using congrArg A
      (SqTgPair_add (s⁻¹ • x) (s⁻¹ • y) (0 : Fin 2 → ℝ) 0)
  map_smul' t x := by
    rw [smul_comm, RingHom.id_apply,← map_smul]
    have he (y : SqAnKer R) : SqTgPair (t • y) (0 : Fin 2 → ℝ) =
        t • SqTgPair y 0 := by
      change SqTgPair (t • y) (0 : Fin 2 → ℝ) = SqTgPair (t • y) (t • (0 : Fin 2 → ℝ))
      rw [smul_zero]
    rw [he]

noncomputable def SqTrScalarMap (A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) (L : ℝ) : Γ →+ ℝ :=
  A (SqTgPair 0 ![L,0])

noncomputable def SqTrGradeReal (A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) : Γ →+ ℝ :=
  A (SqTgPair 0 ![0,1])

lemma SqTrMainEval_form (ha : SqAnModel R b a e g A s L) (hs : s ≠ 0)
    (x : SqAnKer R) (w : ι → ℤ) (z k : ℤ) :
    SqTrMainEval A s x (SqAnForm a e g w z k) = SqAnDot w (fun i => x.val i) := by
  change A (SqTgPair (s⁻¹ • x) 0) _ = _
  rw [ha,SqAnBaseMap_eval]
  change s*SqAnDot w (s⁻¹ • (fun i => x.val i)) + _ * 0 + _ * 0 = _
  rw [SqAnDot_scale,mul_inv_cancel_left₀ hs,mul_zero,mul_zero,add_zero,add_zero]

lemma SqTrScalarMap_form (ha : SqAnModel R b a e g A s L) (hL : L ≠ 0)
    (w : ι → ℤ) (z k : ℤ) :
    SqTrScalarMap A L (SqAnForm a e g w z k) = (z:ℝ)+SqAnDot w b := by
  rw [SqTrScalarMap,ha,SqAnBaseMap_eval]
  change s * SqAnDot w (0 : ι → ℝ) + _ / L * L + _ * 0 = _
  rw [div_mul_cancel₀ _ hL]
  simp [SqAnDot]

lemma SqTrGradeReal_form (ha : SqAnModel R b a e g A s L) (w : ι → ℤ) (z k : ℤ) :
    SqTrGradeReal A (SqAnForm a e g w z k) = (k:ℝ) := by
  rw [SqTrGradeReal,ha,SqAnBaseMap_eval]
  change s * SqAnDot w (0 : ι → ℝ) + _ * 0 + _ * 1 = _
  simp [SqAnDot]

lemma SqTrGradeBase (ha : SqAnModel R b a e g A s L) (x : SqAnSpace R) :
    |A x g| ≤ ‖x‖ := by
  have he : A x g = x.snd 1 := by simpa using SqTgModel_grade ha 1 x
  rw [he]
  exact (SqTgSpace_bounds x).2.2

omit [Fintype ι] in
lemma SqTr_integral {f : Γ →+ ℝ} (hf : ∀ x, ∃ z : ℤ, (z:ℝ) = f x) :
    ∃ h : Γ →+ ℤ, ∀ x, (h x:ℝ) = f x := by
  choose h he using hf
  have hz : h 0 = 0 := by exact_mod_cast (he 0).trans (map_zero f)
  have ha (x y : Γ) : h (x+y) = h x + h y := by
    apply Int.cast_injective (α:=ℝ)
    rw [Int.cast_add,he,he,he,map_add]
  exact ⟨⟨⟨h,hz⟩,ha⟩,he⟩

structure SqTrLattice (R : J → ι → ℤ) (b : ι → ℝ) (a : ι → Γ) (e g : Γ)
    (A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) (s L : ℝ) (π grade : Γ →+ ℤ) (M : ℕ) : Prop where
  model : SqAnModel R b a e g A s L
  gen : SqAnGenerate a e g
  mainScale : s ≠ 0
  scalarScale : L ≠ 0
  physical : ∀ x, (π x:ℝ) = M*SqTrScalarMap A L x
  grading : ∀ x, (grade x:ℝ) = SqTrGradeReal A x

theorem SqTr_lattice (ha : SqAnModel R b a e g A s L) (hgen : SqAnGenerate a e g)
    (hs : s ≠ 0) (hL : L ≠ 0) (hb : ∀ i, ∃ z : ℤ, (z:ℝ) = M*b i) :
    ∃ π grade : Γ →+ ℤ, SqTrLattice R b a e g A s L π grade M := by
  have hg (x : Γ) : ∃ z : ℤ, (z:ℝ) = SqTrGradeReal A x := by
    obtain ⟨w,z,k,rfl⟩ := hgen x
    exact ⟨k,(SqTrGradeReal_form ha w z k).symm⟩
  have hp (x : Γ) : ∃ z : ℤ, (z:ℝ) = ((M:ℝ) • SqTrScalarMap A L) x := by
    obtain ⟨w,z,k,rfl⟩ := hgen x
    choose y hy using hb
    refine ⟨(M:ℤ)*z + ∑ i, w i*y i, ?_⟩
    rw [AddMonoidHom.smul_apply,smul_eq_mul,SqTrScalarMap_form ha hL,SqAnDot_apply,
      mul_add,mul_sum]
    push_cast
    congr 1
    exact sum_congr rfl fun i _ => by rw [hy,mul_left_comm]
  obtain ⟨π,hπ⟩ := SqTr_integral hp
  obtain ⟨grade,hgrade⟩ := SqTr_integral hg
  exact ⟨π,grade,ha,hgen,hs,hL,hπ,hgrade⟩

theorem SqTr_image (R : J → ι → ℤ) (hs : s ≠ 0) (hL : L ≠ 0)
    (hb : ∀ i, ∃ z : ℤ, (z:ℝ) = M*b i) :
    ∃ π grade, SqTrLattice R b (SqAnLetter R b s L) (SqAnUnit R b s L)
      (SqAnGrade R b s L) (SqAnAction R b s L) s L π grade M :=
  SqTr_lattice (SqAnImage_model _ _ _ _) (SqAnImage_generate _ _ _ _) hs hL hb

end





section
open Finset

variable {ι κ I Γ E : Type*} [Fintype ι] [AddCommGroup Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {R : κ → ι → ℤ} {n : κ → ℤ} {Q : ℕ} {b : ι → ℝ} {v : ι → Γ}
  {e g : Γ} {σ L : ℝ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}



theorem SqCvAn_form (hd : SqAnDual R b v e g A σ L) (hr : SqAnRelations R n Q v e)
    (f : Γ →+ ℝ) :
    ∃ p : E, ∀ w z k, f (SqAnForm v e g w z k) = A p (SqAnForm v e g w z k) := by
  obtain ⟨p,_,hp⟩ := hd 0 (f e) (f g) (fun _ => by simp [SqAnDot])
  have he : A p e = f e := by simpa [SqAnForm, SqAnEval, SqAnDot] using hp 0 1 0
  have hg : A p g = f g := by simpa [SqAnForm, SqAnEval, SqAnDot] using hp 0 0 1
  let d := f - A p
  have he' : d e = 0 := by simp [d, he]
  have hg' : d g = 0 := by simp [d, hg]
  have hx (j : κ) : SqAnDot (R j) (fun i => d (v i)) = 0 := by
    simpa only [SqAnDot, map_sum, map_zsmul, map_nsmul, he', smul_zero] using congrArg d (hr j)
  obtain ⟨q,_,hq⟩ := hd _ 0 0 hx
  refine ⟨p+q, fun w z k => ?_⟩
  have ht : d (SqAnForm v e g w z k) = A q (SqAnForm v e g w z k) := by
    rw [hq]
    simp [SqAnEval, SqAnForm, SqAnDot, map_sum, he', hg']
  rw [map_add A, AddMonoidHom.add_apply, ← ht]
  simp [d]

theorem SqCvAn_full (hd : SqAnDual R b v e g A σ L) (hr : SqAnRelations R n Q v e)
    (w : I → ι → ℤ) (z : I → ℤ) :
    SqCvFull (SqAnRows v e g w z) A := by
  intro f
  obtain ⟨p,hp⟩ := SqCvAn_form hd hr f
  exact ⟨p, fun i => hp _ _ _⟩

variable {r : ℕ} {u : I → Γ}

omit [Fintype ι] in
theorem SqCvFull.adjusted (ha : SqCvFull u A) (m : Fin r → I → ℤ) (t : Fin r → E) :
    SqCvFull (SqTgRows u m) (SqTgAdj A t) := by
  apply ha.shear (fun i j => m j i)
  intro x z
  exact ⟨SqTgPair (x + ∑ j, z j • t j) z, fun i => SqTgShear A t x z _⟩

omit [Fintype ι] in
theorem SqCvFull.attached (ha : SqCvFull u A) (S : Finset I) :
    SqTgSpace A u S = SqCvGroupSpace (fun i : S => u i) :=
  (ha.reindex (fun i : S => i.val)).space (fun _ => SqTgSpace_iff)

theorem SqCvAn_tagged_space (hd : SqAnDual R b v e g A σ L)
    (hr : SqAnRelations R n Q v e) (w : I → ι → ℤ) (z : I → ℤ)
    (m : Fin r → I → ℤ) (t : Fin r → E) (S : Finset I) :
    SqTgSpace (SqTgAdj A t) (SqTgRows (SqAnRows v e g w z) m) S =
      SqCvGroupSpace (fun i : S => SqTgRows (SqAnRows v e g w z) m i) :=
  ((SqCvAn_full hd hr w z).adjusted m t).attached S

end


section
open Finset

variable {ι J I Γ K : Type*} [Fintype ι] [AddCommGroup Γ]
    {R : J → ι → ℤ} {s L : ℝ} {b : ι → ℝ} {a : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {M : ℕ}

def SqTrWordHom (a : ι → Γ) (e g : Γ) : ((ι → ℤ) × ℤ × ℤ) →+ Γ where
  toFun p := SqAnForm a e g p.1 p.2.1 p.2.2
  map_zero' := by simp [SqAnForm,SqAnDot]
  map_add' x y := by
    simp only [SqAnForm,SqAnDot,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,
      sum_add_distrib]
    abel

theorem SqTr_finite (h : SqAnGenerate a e g) : Module.Finite ℤ Γ := by
  apply Module.Finite.of_surjective (SqTrWordHom a e g).toIntLinearMap
  intro y
  obtain ⟨w,z,k,he⟩ := h y
  exact ⟨(w,z,k),he⟩

theorem SqTr_image_torsionFree (R : J → ι → ℤ) (b : ι → ℝ) (s L : ℝ) :
    IsAddTorsionFree (SqAnImage R b s L) := by
  letI : HasUniqueDiv (SqAnSpace R →ₗ[ℝ] ℝ) :=
    HasUniqueDiv.of_isTorsionFree ℝ _
  exact Subtype.val_injective.isAddTorsionFree (SqAnImage R b s L).subtype

lemma SqTrLattice.grade_form (h : SqTrLattice R b a e g A s L π grade M)
    (w : ι → ℤ) (z k : ℤ) : grade (SqAnForm a e g w z k) = k := by
  apply Int.cast_injective (α:=ℝ)
  rw [h.grading,SqTrGradeReal_form h.model]

lemma SqTrLattice.phys_form (h : SqTrLattice R b a e g A s L π grade M)
    (w : ι → ℤ) (z k : ℤ) : (π (SqAnForm a e g w z k):ℝ) = M*((z:ℝ)+SqAnDot w b) := by
  rw [h.physical,SqTrScalarMap_form h.model h.scalarScale]

lemma SqTrLattice.scalar_unit (h : SqTrLattice R b a e g A s L π grade M) :
    SqTrScalarMap A L e = 1 := by
  simpa [SqAnForm,SqAnDot] using SqTrScalarMap_form h.model h.scalarScale 0 1 0

lemma SqTrLattice.scalar_grade (h : SqTrLattice R b a e g A s L π grade M) :
    SqTrScalarMap A L g = 0 := by
  simpa [SqAnForm,SqAnDot] using SqTrScalarMap_form h.model h.scalarScale 0 0 1

lemma SqTrLattice.main_unit (h : SqTrLattice R b a e g A s L π grade M)
    (x : SqAnKer R) : SqTrMainEval A s x e = 0 := by
  simpa [SqAnForm,SqAnDot] using SqTrMainEval_form h.model h.mainScale x 0 1 0

lemma SqTrLattice.main_grade (h : SqTrLattice R b a e g A s L π grade M)
    (x : SqAnKer R) : SqTrMainEval A s x g = 0 := by
  simpa [SqAnForm,SqAnDot] using SqTrMainEval_form h.model h.mainScale x 0 0 1

lemma SqTrLattice.grade_one (h : SqTrLattice R b a e g A s L π grade M) : grade g = 1 := by
  simpa [SqAnForm,SqAnDot] using h.grade_form 0 0 1

lemma SqTrLattice.phys_grade (h : SqTrLattice R b a e g A s L π grade M) : π g = 0 := by
  apply Int.cast_injective (α:=ℝ)
  rw [h.physical,h.scalar_grade,mul_zero,Int.cast_zero]

lemma SqTrLattice.scalar_zero (h : SqTrLattice R b a e g A s L π grade M)
    (hM : 0 < M) {y : Γ} (hy : π y = 0) : SqTrScalarMap A L y = 0 := by
  have hh := h.physical y
  rw [hy,Int.cast_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)

lemma SqTrLattice.full (h : SqTrLattice R b a e g A s L π grade M)
    {m : J → ℤ} {Q r : ℕ} (hr : SqAnRelations R m Q a e)
    (w : I → ι → ℤ) (z : I → ℤ) (n : Fin r → I → ℤ) (v : Fin r → SqAnSpace R)
    (S : Finset I) :
    SqCvFull (fun i : S => SqTgRows (SqAnRows a e g w z) n i) (SqTgAdj A v) :=
  ((SqCvAn_full (SqAnModel_dual h.model h.mainScale h.scalarScale) hr w z).adjusted n v).reindex
    (fun i : S => i.val)

def SqTrKernelRows (a : ι → Γ) (e g : Γ) (w : K → ι → ℤ) (z : K → ℤ) (i : K) :=
  SqAnForm a e g (w i) (z i) 0

theorem SqTrLattice.kernels [Fintype K] (h : SqTrLattice R b a e g A s L π grade M)
    {w : K → ι → ℤ} {z : K → ℤ} {U B V : ℝ}
    (hz : ∀ i, (z i:ℝ)+SqAnDot (w i) b = 0)
    (hop : ∀ x : SqAnKer R, ∑ i, (SqAnDot (w i) (fun j => x.val j))^2 ≤ U^2*‖x‖^2)
    (hi : ∀ x : SqAnKer R, ‖x‖^2 ≤ B^2 * ∑ i, (SqAnDot (w i) (fun j => x.val j))^2)
    (hd : Module.finrank ℝ (SqAnKer R) = Fintype.card K) (hc : s^2*U^2 ≤ V^2) :
    SqTrKernels A (SqTrMainEval A s) π grade (SqTrKernelRows a e g w z) V B := by
  refine ⟨fun i => ?_,fun i => h.grade_form _ _ _,SqTgModel_kernel h.model w z hz hop hc,
    fun x => ?_,hd⟩
  · apply Int.cast_injective (α:=ℝ)
    rw [SqTrKernelRows,h.phys_form,hz,mul_zero,Int.cast_zero]
  · simp only [SqTrKernelRows,SqTrMainEval_form h.model h.mainScale]
    exact hi x

end




section
open Finset
open scoped BigOperators
variable {J F : Type*} [Fintype J] [NormedAddCommGroup F] {R P : ℕ} {B : ℝ}

lemma SqTr_defect_rate (hR : 2 ≤ R) (hP : P = R^494)
    (hB : |B| ≤ (R:ℝ)^4) (hd : Fintype.card J ≤ R^1000) :
    B^2 * (2*(P:ℝ)^2 + 2*Fintype.card J) ≤ (P:ℝ)^4 * (1/(R:ℝ)^480)^2 := by
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (1:ℝ) ≤ R := by linarith
  have h0 : (0:ℝ) < R := by linarith
  have h2 : (P:ℝ)^2 ≤ (R:ℝ)^1000 := by
    rw [hP,Nat.cast_pow,← pow_mul]
    exact pow_le_pow_right₀ h1 (by decide)
  have he : (Fintype.card J:ℝ) ≤ (R:ℝ)^1000 := by exact_mod_cast hd
  have h4 : (4:ℝ) ≤ (R:ℝ)^8 := by
    calc
      _ = (2:ℝ)^2 := by norm_num
      _ ≤ (R:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hr _
      _ ≤ (R:ℝ)^8 := pow_le_pow_right₀ h1 (by decide)
  have hb : B^2 ≤ (R:ℝ)^8 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [sq_abs,← pow_mul] at hh
    exact hh
  calc
    _ ≤ (R:ℝ)^8 * (4*(R:ℝ)^1000) := mul_le_mul hb (by linarith only [h2,he])
      (by positivity) (by positivity)
    _ ≤ (R:ℝ)^8 * ((R:ℝ)^8*(R:ℝ)^1000) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity)
    _ = _ := by
      rw [hP,Nat.cast_pow,div_pow,one_pow,← mul_div_assoc,mul_one,eq_div_iff (by positivity)]
      simp only [← pow_mul,← pow_add]

lemma SqTrSmall.rate {φ : F} (h : SqTrSmall J P B φ) (hR : 2 ≤ R) (hP : P = R^494)
    (hB : |B| ≤ (R:ℝ)^4) (hd : Fintype.card J ≤ R^1000) :
    ‖φ‖ ≤ 1/(R:ℝ)^480 := by
  have hp : 0 < R := by omega
  exact h.bound (by rw [hP]; positivity) (by positivity) (SqTr_defect_rate hR hP hB hd)

variable {ι J₀ Γ I : Type*} [Fintype ι] [AddCommGroup Γ] {r : ℕ}
    {rel : J₀ → ι → ℤ}

noncomputable def SqTrFamily.coeff (q : SqTrFamily Γ (SqAnKer rel) I r)
    (t : q.sample.law.ι) (i : ι) : ℝ := (q.part t).phi.val i

lemma SqTrFamily.coeff_ker (q : SqTrFamily Γ (SqAnKer rel) I r)
    (t : q.sample.law.ι) (j : J₀) : SqAnDot (rel j) (q.coeff t) = 0 :=
  SqAnKer_zero _ _

lemma SqTrFamily.coeff_sq (q : SqTrFamily Γ (SqAnKer rel) I r)
    (t : q.sample.law.ι) : ∑ i, (q.coeff t i)^2 = ‖(q.part t).phi‖^2 :=
  (SqAnKer_norm _).symm

lemma SqTrFamily.coeff_expect (q : SqTrFamily Γ (SqAnKer rel) I r)
    (t : q.sample.law.ι) :
    (𝔼 i, (q.coeff t i)^2) = ‖(q.part t).phi‖^2 / Fintype.card ι := by
  rw [Fintype.expect_eq_sum_div_card,q.coeff_sq]

end






section
open Finset
open scoped BigOperators

variable {ι J I Γ K : Type*} [Fintype ι] [AddCommGroup Γ] {rel : J → ι → ℤ}
    {s L : ℝ} {β : ι → ℝ} {α : ι → Γ} {e g : Γ}
    {A : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {M R H T r : ℕ} {v : Fin r → SqAnSpace rel}

structure SqTrCorrected (q : SqTrFamily Γ (SqAnKer rel) I r)
    (f : q.sample.law.ι → Γ →+ UnitAddCircle) (err : q.sample.law.ι → ℝ)
    (κ : K → Γ) (e g : Γ) (A : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ))
    (v : Fin r → SqAnSpace rel) (π grade : Γ →+ ℤ) (M R H T : ℕ) (s L : ℝ) : Prop where
  kernel : ∀ t j, f t (κ j) = 0
  axis : ∀ t, f t g = 0
  grid : ∀ t ∈ q.sample.law.good, T • f t e = 0
  error : ∀ t ∈ q.sample.law.good, |err t| ≤ 1/(2*T)
  main : ∀ t ∈ q.sample.law.good, ‖(q.part t).phi‖ ≤ 1/(R:ℝ)^480
  tags : ∀ t ∈ q.sample.law.good, ∀ j, |(q.part t).eta j| ≤ 1/(1000*H)
  scalar : ∀ z, SqTrScalarMap A L z = (π z:ℝ)/M
  split : ∀ t ∈ q.sample.law.good, ∀ z,
    (q.part t).Y z = f t z + (↑(err t * SqTrScalarMap A L z) : UnitAddCircle)
  actual : ∀ t ∈ q.sample.law.good,
    q.gradePhase A v g t = ((q.part t).tau : UnitAddCircle) +
      (SqTrResid A v (q.part t).eta (SqTgRounded A v g) : UnitAddCircle)
  raw : ∀ t ∈ q.sample.law.good, ∀ y : SqTgGroup Γ r,
    q.sample.theta t y =
      f t y.1 + (SqTrMainEval A s (q.part t).phi y.1 : UnitAddCircle) +
      (↑(err t * SqTrScalarMap A L y.1) : UnitAddCircle) +
      grade y.1 • ((q.part t).tau : UnitAddCircle) +
      (SqTrResid A v (q.part t).eta y : UnitAddCircle)

variable {S : Finset I} {w : I → Γ} {n : Fin r → I → ℤ} {b : I → ℤ}
    {a h k N P : ℕ} {B D ε : ℝ} {Z : Finset (SqTgGroup Γ r)}

theorem SqTrFamily.Valid.corrected [Fintype K] {q : SqTrFamily Γ (SqAnKer rel) S r}
    (hq : q.Valid A w v n (SqTrMainEval A s) b π grade g κ a h k N P H B D ε Z)
    (hl : SqTrLattice rel β α e g A s L π grade M)
    (hk : ∀ j, π (κ j) = 0) (hM : 0 < M) (hT : 0 < T)
    (hR : 2 ≤ R) (hP : P = R^494) (hB : |B| ≤ (R:ℝ)^4)
    (hd : Fintype.card K ≤ R^1000) :
    ∃ (f : q.sample.law.ι → Γ →+ UnitAddCircle) (err : q.sample.law.ι → ℝ),
      SqTrCorrected q f err κ e g A v π grade M R H T s L := by
  classical
  have hex (t : q.sample.law.ι) : ∃ c : SqTrGridChar κ g,
      t ∈ q.sample.law.good → c.Valid (q.part t).Y (SqTrScalarMap A L) e T := by
    by_cases ht : t ∈ q.sample.law.good
    · obtain ⟨c,hc⟩ := SqTr_scalar_round (hq.parts t ht).vanishes (hq.parts t ht).axis
        (fun j => hl.scalar_zero hM (hk j)) hl.scalar_grade hl.scalar_unit hT
      exact ⟨c,fun _ => hc⟩
    · exact ⟨⟨0,0⟩,fun h => False.elim (ht h)⟩
  choose c hc using hex
  let f (t : q.sample.law.ι) := (c t).b.comp (SqTrWordMap κ g)
  have he (t : q.sample.law.ι) (x : Γ) (hx : x ∈ insert g (Set.range κ)) :
      f t x = 0 := by
    have hh : SqTrWordMap κ g x = 0 :=
      (QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.subset_closure hx)
    exact (congrArg (c t).b hh).trans (map_zero _)
  refine ⟨f,fun t => (c t).err,fun t j => he t _ (.inr ⟨j,rfl⟩),
    fun t => he t _ (.inl rfl),fun t ht => (hc t ht).round,fun t ht => (hc t ht).small,
    fun t ht => (hq.parts t ht).small.rate hR hP hB hd,fun t ht => (hq.parts t ht).tags,
    fun z => ?_,fun t ht => (hc t ht).eq,
    fun t ht => (hq.parts t ht).grade_eq hl.grade_one hl.main_grade,fun t ht y => ?_⟩
  · rw [hl.physical,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  · rw [(hq.parts t ht).eq,(hc t ht).eq]
    unfold f
    rw [AddMonoidHom.comp_apply]
    abel

variable {q : SqTrFamily Γ (SqAnKer rel) I r} {f : q.sample.law.ι → Γ →+ UnitAddCircle}
    {err : q.sample.law.ι → ℝ} {t : q.sample.law.ι}

lemma SqTrCorrected.coefficientEnergy (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (ht : t ∈ q.sample.law.good) :
    ∑ i, (q.coeff t i)^2 ≤ (1/(R:ℝ)^480)^2 := by
  rw [q.coeff_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc.main t ht) _

lemma SqTrCorrected.mean (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (ht : t ∈ q.sample.law.good) :
    (𝔼 i, (q.coeff t i)^2) ≤ (1/(R:ℝ)^480)^2 / Fintype.card ι := by
  rw [q.coeff_expect]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc.main t ht) _)
    (Nat.cast_nonneg _)

lemma SqTrCorrected.rounded (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (ht : t ∈ q.sample.law.good) (z : Γ) :
    q.sample.theta t (SqTgRounded A v z) =
      f t z + (SqTrMainEval A s (q.part t).phi z : UnitAddCircle) +
      (↑(err t * ((π z:ℝ)/M)) : UnitAddCircle) +
      grade z • ((q.part t).tau : UnitAddCircle) +
      (SqTrResid A v (q.part t).eta (SqTgRounded A v z) : UnitAddCircle) := by
  rw [← hc.scalar]
  exact hc.raw t ht _

lemma SqTrCorrected.actual_eq (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (ht : t ∈ q.sample.law.good) (y : SqTgGroup Γ r) :
    q.sample.theta t y =
      f t y.1 + (SqTrMainEval A s (q.part t).phi y.1 : UnitAddCircle) +
      (↑(err t * ((π y.1:ℝ)/M)) : UnitAddCircle) +
      grade y.1 • q.gradePhase A v g t +
      (↑(SqTrResid A v (q.part t).eta y -
        (grade y.1:ℝ) * SqTrResid A v (q.part t).eta (SqTgRounded A v g)) : UnitAddCircle) := by
  rw [hc.raw t ht,hc.scalar,hc.actual t ht,smul_add,AddCircle.coe_sub,
    ← zsmul_eq_mul,AddCircle.coe_zsmul]
  abel

end




section
open Matrix


theorem SqTwRadix (p n : ℕ) (hp : 0 < p) :
    ∃ y : ℕ, 1 < y ∧ p < y ^ (n + 1) ∧ y ^ (n + 1) ≤ 2 ^ (n + 1) * p := by
  have he : ∃ y : ℕ, p < y ^ (n + 1) :=
    ⟨p + 1, (Nat.lt_succ_self _).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) _)⟩
  let y := Nat.find he
  have hy : p < y ^ (n + 1) := Nat.find_spec he
  have hy1 : 1 < y := by
    by_contra! h
    have hu := Nat.pow_le_pow_left h (n + 1)
    rw [one_pow] at hu
    omega
  have hk : (y - 1) ^ (n + 1) ≤ p :=
    le_of_not_gt (Nat.find_min he (show y - 1 < y by omega))
  refine ⟨y, hy1, hy, ?_⟩
  calc
    _ ≤ (2 * (y - 1)) ^ (n + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2 ^ (n + 1) * p := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hk


theorem SqTwDigits_sum (n y p : ℕ) (hy : 0 < y) (hp : p < y ^ n) :
    ∑ i : Fin n, (p / y ^ i.val % y) * y ^ i.val = p := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero] at hp
    simp [show p = 0 by omega]
  | succ n ih =>
    have hp' : p / y < y ^ n := (Nat.div_lt_iff_lt_mul hy).mpr (by rwa [← pow_succ])
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    simp_rw [← Nat.div_div_eq_div_mul, mul_left_comm (_ % y) y, ← Finset.mul_sum]
    rw [ih _ hp', Nat.mod_add_div]

def SqTwDigit (n y p : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of (Fin.cases (fun i => ((p / y ^ i.val % y : ℕ) : ℤ))
    (fun i => Pi.single i.succ (1 : ℤ) - Pi.single i.castSucc (y : ℤ)))

def SqTwPowers (n y : ℕ) : Fin (n + 1) → ℤ :=
  fun i => (y : ℤ) ^ i.val

theorem SqTwDigit_zero (n y p : ℕ) (i : Fin (n + 1)) :
    SqTwDigit n y p 0 i = ((p / y ^ i.val % y : ℕ) : ℤ) := rfl

theorem SqTwDigit_succ (n y p : ℕ) (i : Fin n) :
    SqTwDigit n y p i.succ = Pi.single i.succ (1 : ℤ) - Pi.single i.castSucc (y : ℤ) := by
  funext j
  simp only [SqTwDigit, of_apply, Fin.cases_succ]

theorem SqTwDigit_action (n y p : ℕ) (hy : 0 < y) (hp : p < y ^ (n + 1)) :
    SqTwDigit n y p *ᵥ SqTwPowers n y = Pi.single 0 (p : ℤ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Pi.single_eq_same]
    change ∑ k : Fin (n+1), SqTwDigit n y p 0 k * SqTwPowers n y k = (p : ℤ)
    simp only [SqTwDigit_zero, SqTwPowers]
    exact_mod_cast SqTwDigits_sum (n + 1) y p hy hp
  · rw [Pi.single_eq_of_ne j.succ_ne_zero]
    change SqTwDigit n y p j.succ ⬝ᵥ SqTwPowers n y = 0
    rw [SqTwDigit_succ, sub_dotProduct, single_dotProduct, single_dotProduct]
    simp [SqTwPowers, pow_succ']

theorem SqTwDigit_minor (n y p : ℕ) :
    ((SqTwDigit n y p).submatrix Fin.succ Fin.succ).det = 1 := by
  let M := (SqTwDigit n y p).submatrix Fin.succ Fin.succ
  have hM : M.IsLowerTriangular := by
    intro i j h
    change i < j at h
    change SqTwDigit n y p i.succ j.succ = 0
    rw [SqTwDigit_succ, Pi.sub_apply, Pi.single_eq_of_ne (by simp [h.ne'] : j.succ ≠ i.succ),
      Pi.single_eq_of_ne (by
        intro e
        have he : j.val + 1 = i.val := congrArg Fin.val e
        omega : j.succ ≠ i.castSucc), sub_zero]
  have hi (i : Fin n) : M i i = 1 := by
    change SqTwDigit n y p i.succ i.succ = 1
    rw [SqTwDigit_succ, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by
        intro e
        exact Nat.succ_ne_self _ (congrArg Fin.val e) : i.succ ≠ i.castSucc), sub_zero]
  rw [det_of_isLowerTriangular M hM]
  simp [hi]



theorem SqTwDigit_det (n y p : ℕ) (hy : 0 < y) (hp : p < y ^ (n + 1)) :
    (SqTwDigit n y p).det = (p : ℤ) := by
  let A := SqTwDigit n y p
  let v := SqTwPowers n y
  have hv : v 0 = 1 := pow_zero _
  have hx : (fun k => ∑ i, v i • A k i) = Pi.single 0 (p : ℤ) := by
    rw [← SqTwDigit_action n y p hy hp]
    funext k
    simp [A, v, mulVec, dotProduct, mul_comm]
  have hd := det_updateCol_sum A 0 v
  rw [hv, one_smul, hx] at hd
  rw [← hd, det_succ_column_zero, Fin.sum_univ_succ]
  have hs : (A.updateCol 0 (Pi.single 0 (p : ℤ))).submatrix Fin.succ Fin.succ =
      A.submatrix Fin.succ Fin.succ := by
    ext i j
    rw [submatrix_apply, submatrix_apply, updateCol_ne j.succ_ne_zero]
  have hminor : (A.submatrix Fin.succ Fin.succ).det = 1 := SqTwDigit_minor _ _ _
  simp [Fin.succAbove_zero, hs, hminor, updateCol_self, Pi.single_eq_of_ne]

theorem SqTwDigit_entry (n y p : ℕ) (hy : 0 < y) (i j : Fin (n + 1)) :
    (SqTwDigit n y p i j).natAbs ≤ y := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [SqTwDigit_zero, Int.natAbs_natCast]
    exact (Nat.mod_lt _ hy).le
  · rw [SqTwDigit_succ, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> omega


theorem SqTwDigit_card (n y p : ℕ) (hy : 0 < y) (hp : p < y ^ (n + 1)) (hpos : 0 < p) :
    Nat.card (SqTwQuot (SqTwDigit n y p)) = p := by
  have hd := SqTwDigit_det n y p hy hp
  rw [SqTwQuot_card _ (by rw [hd]; exact_mod_cast hpos.ne'), hd, Int.natAbs_natCast]

end




section
open Matrix

section
variable {P : Type*} [Fintype P]

def SqTwProduct (p : P → ℕ) : ℕ := ∏ i, p i

theorem SqTwProduct_pos {p : P → ℕ} (h : ∀ i, (p i).Prime) : 0 < SqTwProduct p :=
  Finset.prod_pos fun i _ => (h i).pos

theorem SqTwProduct_dvd {p : P → ℕ} (h : ∀ i, (p i).Prime) {q l : ℕ}
    (hq : q.Prime) (hd : q ∣ SqTwProduct p ^ l) : ∃ i, q = p i := by
  obtain ⟨i, _, hi⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff p).mp
    (hq.dvd_of_dvd_pow hd)
  exact ⟨i, (Nat.prime_dvd_prime_iff_eq hq (h i)).mp hi⟩

theorem SqTwProduct_coprime {p : P → ℕ} (h : ∀ i, (p i).Prime) {r L : ℕ}
    (hl : ∀ i, p i ≤ L) (hr : SqTwRough L r) (l : ℕ) :
    Nat.Coprime (SqTwProduct p ^ l) r :=
  (Nat.Coprime.prod_left (fun i _ => hr _ (h i).pos (hl i))).pow_left l

variable [DecidableEq P]

def SqTwOther (p : P → ℕ) (i : P) : ℕ := ∏ j ∈ Finset.univ.erase i, p j

theorem SqTwOther_mul (p : P → ℕ) (i : P) : p i * SqTwOther p i = SqTwProduct p :=
  Finset.mul_prod_erase Finset.univ p (Finset.mem_univ _)

theorem SqTwOther_coprime {p : P → ℕ} (h : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (i : P) (l : ℕ) :
    Nat.Coprime (p i) (SqTwOther p i ^ l) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.prod_right
  intro j hj
  exact (Nat.coprime_primes (h i) (h j)).mpr
    (fun he => (Finset.mem_erase.mp hj).1 (hi he.symm))


theorem SqTwOther_primitive {p : P → ℕ} (h : ∀ i, (p i).Prime)
    (hi : Function.Injective p) {l : ℕ} {ι : Type*} {u : ι → ℤ}
    (hu : ∀ i, ∃ k, u k = ((SqTwOther p i ^ l : ℕ) : ℤ)) :
    SqTwPrimitive (SqTwProduct p ^ l) u := by
  intro q hq hd
  obtain ⟨i, rfl⟩ := SqTwProduct_dvd h hq hd
  obtain ⟨k, hk⟩ := hu i
  exact ⟨k, by
    rw [hk, Int.natCast_dvd_natCast]
    exact (h i).coprime_iff_not_dvd.mp (SqTwOther_coprime h hi i _)⟩

def SqTwChains (p y : P → ℕ) (n : ℕ) :
    Matrix (Fin (n+1) × P) (Fin (n+1) × P) ℤ :=
  blockDiagonal fun i => SqTwDigit n (y i) (p i)

theorem SqTwChains_det {p y : P → ℕ} {n : ℕ} (hy : ∀ i, 0 < y i)
    (hb : ∀ i, p i < y i ^ (n + 1)) :
    (SqTwChains p y n).det = (SqTwProduct p : ℤ) := by
  rw [SqTwChains, det_blockDiagonal, SqTwProduct, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ => SqTwDigit_det n _ _ (hy i) (hb i)

def SqTwChainVals (p y : P → ℕ) (n l : ℕ) : Fin (n+1) × P → ℤ :=
  fun ji => ((SqTwOther p ji.2 ^ l : ℕ) : ℤ) * SqTwPowers n (y ji.2) ji.1

theorem SqTwChainVals_first (p y : P → ℕ) (n l : ℕ) (i : P) :
    SqTwChainVals p y n l (0, i) = ((SqTwOther p i ^ l : ℕ) : ℤ) := by
  simp [SqTwChainVals, SqTwPowers]



theorem SqTwChains_eval {p y : P → ℕ} {n : ℕ} (hy : ∀ i, 0 < y i)
    (hb : ∀ i, p i < y i ^ (n + 1)) (l : ℕ) (j : Fin (n+1)) (i : P) :
    (SqTwChains p y n *ᵥ SqTwChainVals p y n (l+1)) (j, i) =
      if j = 0 then (SqTwProduct p : ℤ) * ((SqTwOther p i ^ l : ℕ) : ℤ) else 0 := by
  have he : (SqTwChains p y n *ᵥ SqTwChainVals p y n (l+1)) (j, i) =
      (SqTwDigit n (y i) (p i) *ᵥ
        (((SqTwOther p i ^ (l+1) : ℕ) : ℤ) • SqTwPowers n (y i))) j := by
    simp [SqTwChains, SqTwChainVals, mulVec, dotProduct, Fintype.sum_prod_type,
      blockDiagonal_apply', ite_mul]
  rw [he, mulVec_smul, SqTwDigit_action _ _ _ (hy i) (hb i),
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hj : j = 0
  · rw [ite_eq_left hj, ite_eq_left hj, ← SqTwOther_mul p i, pow_succ, Nat.cast_mul, Nat.cast_mul]
    ring
  · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]

end



def SqTwCarries {P ι : Type*} (n : ℕ) (K : Matrix P ι ℤ) :
    Matrix (Fin (n+1) × P) ι ℤ :=
  Matrix.of fun ji => if ji.1 = 0 then -K ji.2 else 0

theorem SqTwCarries_eval {P ι : Type*} [Fintype ι] (n : ℕ) (K : Matrix P ι ℤ)
    (u : ι → ℤ) (c : ℤ) (j : Fin (n+1)) (i : P) :
    (SqTwCarries n K *ᵥ c • u) (j, i) =
      if j = 0 then -(c * (K *ᵥ u) i) else 0 := by
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = 0 <;> simp [SqTwCarries, mulVec, hj, dotProduct, Finset.sum_neg_distrib]

section
variable {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι]

theorem SqTwAscend {p y : P → ℕ} {n l L : ℕ}
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hy : ∀ i, 0 < y i) (hb : ∀ i, p i < y i ^ (n+1))
    {A : Matrix ι ι ℤ} {u : ι → ℤ} (ha : SqTwLocal A (SqTwProduct p ^ l) L u)
    (K : Matrix P ι ℤ)
    (hk : ∀ i, ((SqTwProduct p ^ l : ℕ) : ℤ) ∣
        ((SqTwOther p i ^ l : ℕ) : ℤ) - (K *ᵥ u) i) :
    SqTwLocal (SqTwAdjoin A (SqTwCarries n K) (SqTwChains p y n))
      (SqTwProduct p ^ (l+1)) L
      (Sum.elim ((SqTwProduct p : ℤ) • u) (SqTwChainVals p y n (l+1))) := by
  have hg := SqTwProduct_pos hp
  have hd := SqTwChains_det hy hb
  refine ⟨pow_pos hg _, ?_, (SqTwKills_adjoin_iff ..).mpr ⟨?_, ?_⟩,
    SqTwOther_primitive hp hi (fun i =>
      ⟨Sum.inr (0, i), SqTwChainVals_first p y n (l+1) i⟩), ?_⟩
  · rw [SqTwAdjoin_det, hd]
    exact mul_ne_zero ha.det_ne (Int.ofNat_ne_zero.mpr hg.ne')
  · intro j
    rw [pow_succ', Nat.cast_mul, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_dvd_mul_left _ (ha.kills j)
  · rintro ⟨j, i⟩
    rw [Pi.add_apply, SqTwCarries_eval, SqTwChains_eval hy hb]
    by_cases hj : j = 0
    · rw [ite_eq_left hj, ite_eq_left hj, neg_add_eq_sub, ← mul_sub, pow_succ', Nat.cast_mul]
      exact mul_dvd_mul_left _ (hk i)
    · rw [ite_eq_right hj, ite_eq_right hj, add_zero]
      exact dvd_zero _
  · obtain ⟨r, hr, hrough⟩ := ha.order
    refine ⟨r, ?_, hrough⟩
    rw [SqTwAdjoin_det, hd, Int.natAbs_mul, hr, Int.natAbs_natCast, pow_succ]
    exact mul_right_comm _ _ _

def SqTwSelect (f : P ↪ ι) : Matrix P ι ℤ :=
  Matrix.of fun i => Pi.single (f i) 1

omit [Fintype P] [DecidableEq P] in
theorem SqTwSelect_eval (f : P ↪ ι) (u : ι → ℤ) (i : P) :
    (SqTwSelect f *ᵥ u) i = u (f i) := by
  simp [SqTwSelect, mulVec, single_dotProduct]


theorem SqTwAscend_select {p y : P → ℕ} {n l L : ℕ}
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hy : ∀ i, 0 < y i) (hb : ∀ i, p i < y i ^ (n+1))
    {A : Matrix ι ι ℤ} {u : ι → ℤ} (ha : SqTwLocal A (SqTwProduct p ^ l) L u)
    (f : P ↪ ι) (hf : ∀ i, u (f i) = ((SqTwOther p i ^ l : ℕ) : ℤ)) :
    SqTwLocal (SqTwAdjoin A (SqTwCarries n (SqTwSelect f)) (SqTwChains p y n))
      (SqTwProduct p ^ (l+1)) L
      (Sum.elim ((SqTwProduct p : ℤ) • u) (SqTwChainVals p y n (l+1))) :=
  SqTwAscend hp hi hy hb ha _ (fun i => by rw [SqTwSelect_eval, hf, sub_self]; exact dvd_zero _)


theorem SqTwBottom {p y : P → ℕ} {n : ℕ} (L : ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hy : ∀ i, 0 < y i) (hb : ∀ i, p i < y i ^ (n+1)) :
    SqTwLocal (SqTwChains p y n) (SqTwProduct p ^ 1) L (SqTwChainVals p y n 1) := by
  have hg := SqTwProduct_pos hp
  refine ⟨pow_pos hg _, ?_, ?_, SqTwOther_primitive hp hi (fun i =>
    ⟨(0, i), SqTwChainVals_first p y n 1 i⟩), 1, ?_, SqTwRough_one L⟩
  · rw [SqTwChains_det hy hb]
    exact Int.ofNat_ne_zero.mpr hg.ne'
  · rintro ⟨j, i⟩
    rw [SqTwChains_eval hy hb 0, pow_one]
    split
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  · rw [SqTwChains_det hy hb, Int.natAbs_natCast, pow_one, mul_one]

end
end
