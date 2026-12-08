import Mathlib
import Conjectures.Goldbach.PrimeLocalCompatibleColors
import Conjectures.Goldbach.SelbergSharpLargeSieve
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2

namespace RainbowPacking

open Finset

abbrev PairChoice := ℕ → ℕ × ℕ

def ends (e : ℕ × ℕ) : Finset ℕ := {e.1, e.2}

def Packing (allowed : ℕ → ℕ × ℕ → Prop) (s : Finset ℕ) (F : PairChoice) : Prop :=
  (∀ i ∈ s, allowed i (F i)) ∧
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (ends (F i)) (ends (F j))

def Escapes (allowed : ℕ → ℕ × ℕ → Prop) (s : Finset ℕ) : Prop :=
  ∀ u ⊆ s, u.Nonempty → ∀ d : Finset ℕ, d.card ≤ 4 * (u.card - 1) →
    ∃ i ∈ u, ∃ e, allowed i e ∧ Disjoint (ends e) d

private def Fresh (s : Finset ℕ) (F : PairChoice) (e : ℕ × ℕ) : Prop :=
  ∀ i ∈ s, Disjoint (ends e) (ends (F i))

private lemma extend {P : ℕ → ℕ × ℕ → Prop} {s : Finset ℕ} {F : PairChoice}
    {i : ℕ} {e : ℕ × ℕ} (hF : Packing P s F) (he : P i e) (hf : Fresh s F e) :
    Packing P (insert i s) (Function.update F i e) := by
  classical
  constructor
  · intro j hj
    by_cases h : j = i
    · simpa [h] using he
    · simpa [Function.update_of_ne h] using hF.1 j ((mem_insert.mp hj).resolve_left h)
  · intro j hj k hk hjk
    by_cases hji : j = i
    · subst j
      simpa [Function.update_of_ne hjk.symm] using hf k ((mem_insert.mp hk).resolve_left hjk.symm)
    by_cases hki : k = i
    · subst k
      simpa [Function.update_of_ne hjk] using (hf j ((mem_insert.mp hj).resolve_left hjk)).symm
    simpa [Function.update_of_ne hji, Function.update_of_ne hki] using
      hF.2 j ((mem_insert.mp hj).resolve_left hji) k ((mem_insert.mp hk).resolve_left hki) hjk

private def hits (s : Finset ℕ) (F : PairChoice) (e : ℕ × ℕ) : Finset ℕ :=
  s.filter (fun j => ¬ Disjoint (ends e) (ends (F j)))

private lemma update_hits {s : Finset ℕ} {F : PairChoice} {e f : ℕ × ℕ} {i : ℕ}
    (hf : Disjoint (ends e) (ends f)) :
    hits s (Function.update F i f) e = (hits s F e).erase i := by
  classical
  ext j
  by_cases h : j = i
  · simp [h, hits, hf]
  · simp [hits, h, Function.update_of_ne]

private lemma card_ends (e : ℕ × ℕ) : (ends e).card ≤ 2 := Finset.card_le_two

-- u 中的颜色已被发现，d 收集了这些颜色当前需要避开的端点。
private structure SearchState (P : ℕ → ℕ × ℕ → Prop) (s : Finset ℕ) (root : ℕ)
    (u d : Finset ℕ) (family : PairChoice → Prop) : Prop where
  root_mem : root ∈ u
  colors : u ⊆ insert root s
  budget : d.card ≤ 4 * (u.card - 1)
  inhabited : ∃ F, family F
  guarded : ∀ F, family F → ∀ j ∈ u, j ∈ s → ends (F j) ⊆ d
  blocked : ∀ F, family F → ∀ i ∈ u, ∀ e, P i e → Disjoint (ends e) d → ¬ Fresh s F e
  replace : ∀ F, family F → ∀ i ∈ s, i ∉ u → ∀ e, P i e →
    Disjoint (ends e) d → Fresh s F e → family (Function.update F i e)

private lemma search_step {P : ℕ → ℕ × ℕ → Prop} {s u d : Finset ℕ} {root : ℕ}
    {family : PairChoice → Prop} (h : SearchState P s root u d family)
    (hesc : Escapes P (insert root s)) :
    ∃ u' d' family', u.card < u'.card ∧ SearchState P s root u' d' family' := by
  classical
  obtain ⟨i, hi, e, he, hd⟩ := hesc u h.colors ⟨root, h.root_mem⟩ d h.budget
  have hex : ∃ k : ℕ, ∃ F, family F ∧ (hits s F e).card = k := by
    obtain ⟨F, hF⟩ := h.inhabited
    exact ⟨_, F, hF, rfl⟩
  obtain ⟨F, hF, hcount⟩ := Nat.find_spec hex
  let b := hits s F e
  have hmin (G : PairChoice) (hG : family G) : b.card ≤ (hits s G e).card :=
    hcount.trans_le (Nat.find_min' hex ⟨G, hG, rfl⟩)
  have hb : b.Nonempty := by
    by_contra! hempty
    apply h.blocked F hF i hi e he hd
    intro j hj
    by_contra hbad
    have hjb : j ∈ b := mem_filter.mpr ⟨hj, hbad⟩
    simp [hempty] at hjb
  have hdis : Disjoint u b := by
    apply Finset.disjoint_left.mpr
    intro j hju hjb
    obtain ⟨hjs, hbad⟩ := mem_filter.mp hjb
    exact hbad (hd.mono_right (h.guarded F hF j hju hjs))
  let newD := (d ∪ ends e) ∪ b.biUnion (fun j => ends (F j))
  have hold : d ⊆ newD := fun j hj => mem_union_left _ (mem_union_left _ hj)
  have hedge : ends e ⊆ newD := fun j hj => mem_union_left _ (mem_union_right _ hj)
  have hinc (j : ℕ) (hj : j ∈ b) : ends (F j) ⊆ newD :=
    fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨j, hj, hx⟩)
  let next := fun G : PairChoice => family G ∧ hits s G e = b ∧ ∀ j ∈ b, G j = F j
  have hu : 0 < u.card := card_pos.mpr ⟨root, h.root_mem⟩
  have hbpos := card_pos.mpr hb
  have hcard := card_union_of_disjoint hdis
  refine ⟨u ∪ b, newD, next, by omega, ?_⟩
  constructor
  · exact mem_union_left _ h.root_mem
  · exact union_subset h.colors (fun j hj => mem_insert_of_mem (mem_filter.mp hj).1)
  · have hbi : (b.biUnion (fun j => ends (F j))).card ≤ b.card * 2 := by
      calc _ ≤ ∑ j ∈ b, (ends (F j)).card := card_biUnion_le
           _ ≤ ∑ _j ∈ b, 2 := sum_le_sum (fun j _ => card_ends (F j))
           _ = _ := by simp
    have h₁ := card_union_le (d ∪ ends e) (b.biUnion (fun j => ends (F j)))
    have h₂ := card_union_le d (ends e)
    have h₃ := card_ends e
    have h₄ := h.budget
    dsimp only [newD]
    omega
  · exact ⟨F, hF, rfl, fun _ _ => rfl⟩
  · rintro G ⟨hG, _, hfixed⟩ j hj hjs
    rcases mem_union.mp hj with hju | hjb
    · exact (h.guarded G hG j hju hjs).trans hold
    · rw [hfixed j hjb]
      exact hinc j hjb
  · rintro G ⟨hG, hhit, _⟩ j hj f hf hfd hfresh
    rcases mem_union.mp hj with hju | hjb
    · exact h.blocked G hG j hju f hf (hfd.mono_right hold) hfresh
    · have hju : j ∉ u := fun hj => Finset.disjoint_left.mp hdis hj hjb
      have hnew := h.replace G hG j (mem_filter.mp hjb).1 hju f hf (hfd.mono_right hold) hfresh
      have hle := hmin _ hnew
      rw [update_hits (hfd.mono_right hedge).symm, hhit] at hle
      exact (card_erase_lt_of_mem hjb).not_ge hle
  · rintro G ⟨hG, hhit, hfixed⟩ j hjs hj f hf hfd hfresh
    have hju : j ∉ u := fun h' => hj (mem_union_left _ h')
    have hjb : j ∉ b := fun h' => hj (mem_union_right _ h')
    refine ⟨h.replace G hG j hjs hju f hf (hfd.mono_right hold) hfresh, ?_, ?_⟩
    · rw [update_hits (hfd.mono_right hedge).symm, hhit, erase_eq_of_notMem hjb]
    · intro k hk
      rw [Function.update_of_ne (show k ≠ j from fun h' => hjb (h' ▸ hk))]
      exact hfixed k hk

theorem packing_of_escapes {P : ℕ → ℕ × ℕ → Prop} {s : Finset ℕ}
    (hesc : Escapes P s) : ∃ F, Packing P s F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => (0, 0), by simp [Packing]⟩
  | @insert root s hr ih =>
    obtain ⟨F, hF⟩ := ih (fun u hu => hesc u (hu.trans (subset_insert _ _)))
    by_contra hno
    have initial : SearchState P s root {root} ∅ (Packing P s) := by
      constructor
      · simp
      · simp
      · simp
      · exact ⟨F, hF⟩
      · intro G hG j hj hjs
        exact (hr (mem_singleton.mp hj ▸ hjs)).elim
      · intro G hG j hj e he _ hfresh
        obtain rfl := mem_singleton.mp hj
        exact hno ⟨_, extend hG he hfresh⟩
      · intro G hG i his _ e he _ hfresh
        simpa [insert_eq_of_mem his] using extend hG he hfresh
    have impossible (k : ℕ) : ∀ u d family, SearchState P s root u d family →
        (insert root s).card - u.card = k → False := by
      induction k using Nat.strong_induction_on with
      | ind k rec =>
        intro u d family state hk
        obtain ⟨v, d', fam', hlt, hnext⟩ := search_step state hesc
        have hbound := card_le_card hnext.colors
        exact rec _ (by omega) v d' fam' hnext rfl
    exact impossible _ _ _ _ initial rfl

def good (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p < n - p)

def Allowed (n : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1.Prime ∧ e.2.Prime ∧ e.1 < e.2 ∧ e.1 + e.2 = n

def neighbors (n : ℕ) (d : Finset ℕ) : Finset ℕ :=
  d.filter (fun p => p.Prime ∧ (n - p).Prime ∧ p ≤ n)

def incidences (u d : Finset ℕ) : ℕ := ∑ n ∈ u, (neighbors n d).card

noncomputable def mean {α : Type*} [Fintype α] (f : α → ℝ) :=
  (∑ x, f x) / Fintype.card α

private lemma mean_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ mean f := div_nonneg (sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)

private lemma mean_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

private lemma mean_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (mean fun a => mean (f a)) = mean (fun b => mean fun a => f a b) := by
  unfold mean
  simp only [← sum_div, div_div, mul_comm (Fintype.card β : ℝ) (Fintype.card α : ℝ)]
  rw [sum_comm]

private lemma mean_pow {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (k : ℕ) :
    (mean f) ^ (k + 1) ≤ mean (fun a => (f a) ^ (k + 1)) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ (f := f)
    (p := ((k:ℝ)+1)) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (fun a _ => hf a)
  rw [add_sub_cancel_right] at h
  simp only [← Nat.cast_succ, Real.rpow_natCast, card_univ] at h
  have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  unfold mean
  rw [div_pow, div_le_div_iff₀ (pow_pos hp _) hp]
  calc _ ≤ ((Fintype.card α : ℝ)^k * ∑ a, f a ^ (k+1)) * Fintype.card α :=
         mul_le_mul_of_nonneg_right h hp.le
       _ = _ := by ring

private lemma mean_pow_eq {α : Type*} [Fintype α] (f : α → ℝ) (k : ℕ) :
    (mean f) ^ k = mean (fun a : Fin k → α => ∏ i, f (a i)) := by
  classical
  unfold mean
  rw [div_pow, sum_pow']
  simp

private lemma mean_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [e.sum_comp, Fintype.card_congr e]

private lemma mean_product {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    (f : ∀ i, V i → ℝ) : (mean fun x : ∀ i, V i => ∏ i, f i (x i)) = ∏ i, mean (f i) := by
  classical
  unfold mean
  rw [Finset.prod_div_distrib, Fintype.card_pi, Nat.cast_prod, Finset.prod_univ_sum]
  simp

private lemma mean_transposed {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {V : ι → Type*} [∀ i, Fintype (V i)] (f : ∀ i, (J → V i) → ℝ) :
    (mean fun a : J → ∀ i, V i => ∏ i, f i (fun j => a j i)) = ∏ i, mean (f i) := by
  let e := Equiv.piComm (fun (_ : J) i => V i)
  exact (mean_equiv e (fun a => ∏ i, f i (a i))).trans (mean_product f)

def gridWeight {α β : Type*} (w : α → β → ℝ) {t : ℕ}
    (a : Fin t → α) (b : Fin t → β) := ∏ i, ∏ j, w (a i) (b j)

noncomputable def gridMean {α β : Type*} [Fintype α] [Fintype β]
    (w : α → β → ℝ) (t : ℕ) := mean fun a : Fin t → α => mean (gridWeight w a)

theorem gridMean_product {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    (w : ∀ i, V i → V i → ℝ) (t : ℕ) :
    gridMean (fun (a b : ∀ i, V i) => ∏ i, w i (a i) (b i)) t =
      ∏ i, gridMean (w i) t := by
  classical
  have heq (a b : Fin t → ∀ i, V i) :
      gridWeight (fun (x y : ∀ i, V i) => ∏ i, w i (x i) (y i)) a b =
        ∏ i, gridWeight (w i) (fun j => a j i) (fun j => b j i) := by
    unfold gridWeight
    calc _ = ∏ j, ∏ i, ∏ k, w i (a j i) (b k i) := prod_congr rfl (fun _ _ => prod_comm)
         _ = _ := prod_comm
  let h := fun i (v : Fin t → V i) => mean (gridWeight (w i) v)
  calc _ = mean (fun a : Fin t → ∀ i, V i => ∏ i, h i (fun j => a j i)) := by
         apply congrArg mean
         funext a
         change (mean fun b => gridWeight _ a b) = _
         simp_rw [heq]
         exact mean_transposed (fun i v => gridWeight (w i) (fun j => a j i) v)
       _ = _ := mean_transposed h

private lemma mean_embed_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ↪ β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    mean (fun a => f (e a)) ≤ ((Fintype.card β : ℝ) / Fintype.card α) * mean f := by
  classical
  have hl : ∑ a, f (e a) ≤ ∑ b, f b := by
    rw [← sum_map univ e f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => hf b)
  unfold mean
  have hp : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc _ ≤ (∑ b, f b) / Fintype.card α := div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)
       _ = _ := by field_simp

-- 重复两次幂平均不等式，把矩形上的平均权重控制为完全二部图的平均权重。
theorem rectangle_moment {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (w : α → β → ℝ) (hw : ∀ a b, 0 ≤ w a b) (k : ℕ) :
    (mean fun a => mean (w a)) ^ ((k+1)*(k+1)) ≤
      mean (fun b : Fin (k+1) → β => mean (fun a : Fin (k+1) → α =>
        ∏ i, ∏ j, w (a i) (b j))) := by
  let g (b : Fin (k+1) → β) (a : α) := ∏ j, w a (b j)
  have hg (b a) : 0 ≤ g b a := prod_nonneg fun j _ => hw a (b j)
  have h₁ : (mean fun a => mean (w a)) ^ (k+1) ≤ mean (fun b => mean (g b)) := by
    calc _ ≤ mean (fun a => (mean (w a)) ^ (k+1)) :=
           mean_pow _ (fun a => mean_nonneg (hw a)) k
         _ = mean (fun a => mean (fun b => g b a)) := by simp_rw [mean_pow_eq]; rfl
         _ = _ := mean_swap _
  rw [pow_mul]
  calc _ ≤ (mean (fun b => mean (g b))) ^ (k+1) :=
         pow_le_pow_left₀ (pow_nonneg (mean_nonneg (fun a => mean_nonneg (hw a))) _) h₁ _
       _ ≤ mean (fun b => (mean (g b)) ^ (k+1)) :=
         mean_pow _ (fun b => mean_nonneg (hg b)) k
       _ = _ := by simp_rw [mean_pow_eq]; rfl

private def liftSample {α β : Type*} (e : α ↪ β) (t : ℕ) : (Fin t → α) ↪ (Fin t → β) :=
  ⟨fun a j => e (a j), fun _ _ h => funext fun j => e.injective (congrFun h j)⟩

theorem sampled_rectangle {α β Ω : Type*} [Fintype α] [Fintype β] [Fintype Ω]
    [Nonempty α] [Nonempty β] [Nonempty Ω] (e : α ↪ Ω) (f : β ↪ Ω)
    (w : Ω → Ω → ℝ) (hw : ∀ x y, 0 ≤ w x y) (t : ℕ) (ht : 1 ≤ t) :
    (mean fun a => mean (fun b => w (e a) (f b))) ^ (t*t) ≤
      (((Fintype.card Ω : ℝ)/Fintype.card α) * ((Fintype.card Ω : ℝ)/Fintype.card β))^t *
      gridMean w t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let t := k+1
  let A : ℝ := ((Fintype.card Ω : ℝ)/Fintype.card α)^t
  let B : ℝ := ((Fintype.card Ω : ℝ)/Fintype.card β)^t
  have hn (a b : Fin t → Ω) : 0 ≤ gridWeight w a b :=
    prod_nonneg fun i _ => prod_nonneg fun j _ => hw (a i) (b j)
  have ha (g : (Fin t → Ω) → ℝ) (hg : ∀ a, 0 ≤ g a) :
      mean (fun a => g (liftSample e t a)) ≤ A * mean g := by
    simpa [A, div_pow] using mean_embed_le (liftSample e t) g hg
  have hb (a : Fin t → Ω) :
      mean (fun b => gridWeight w a (liftSample f t b)) ≤ B * mean (gridWeight w a) := by
    simpa [B, div_pow] using mean_embed_le (liftSample f t) _ (hn a)
  -- 先按每一侧的整个样本嵌入，再把样本空间的比例取 t 次方。
  have h' : (mean fun a => mean (fun b => w (e a) (f b)))^(t*t) ≤
      mean (fun a => mean (fun b => gridWeight w (liftSample e t a) (liftSample f t b))) := by
    exact (rectangle_moment (fun a b => w (e a) (f b)) (fun a b => hw _ _) k).trans_eq
      (mean_swap _)
  apply h'.trans
  calc _ ≤ mean (fun a => B * mean (gridWeight w (liftSample e t a))) :=
           mean_mono fun a => hb _
       _ = B * mean (fun a => mean (gridWeight w (liftSample e t a))) := by
           unfold mean
           rw [← mul_sum, mul_div_assoc]
       _ ≤ B * (A * gridMean w t) := mul_le_mul_of_nonneg_left
           (ha (fun a => mean (gridWeight w a)) (fun a => mean_nonneg (hn a))) (by dsimp [B]; positivity)
       _ = _ := by simp [A, B, t, mul_pow, mul_assoc, mul_left_comm]

private lemma mean_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (f : β → ℝ) :
    (mean fun x : α × β => f x.2) = mean f := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [sum_const, nsmul_eq_mul, card_univ]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Fintype.card_ne_zero (α := α)))

private lemma mean_drop_bin {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (t : ℕ) (f : (Fin t → β) → ℝ) :
    (mean fun x : Fin t → α × β => f (fun j => (x j).2)) = mean f := by
  let e := Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => α) (fun _ => β)
  exact (mean_equiv e (fun x => f x.2)).trans (mean_snd f)

theorem gridMean_drop_bin {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (t : ℕ)
    (w : β → β → ℝ) :
    gridMean (fun (a b : α × β) => w a.2 b.2) t = gridMean w t := by
  unfold gridMean
  calc _ = mean (fun a : Fin t → α × β => mean (gridWeight w (fun j => (a j).2))) :=
           congrArg mean (funext fun a => mean_drop_bin t (gridWeight w (fun j => (a j).2)))
       _ = _ := mean_drop_bin t (fun a => mean (gridWeight w a))

private lemma one_sub_pow_upper (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1-x)^n ≤ 1 - n*x + (n:ℝ)^2*x^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx')).trans
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (pow_nonneg hx 3),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x), sq_nonneg x]

private noncomputable def unusedFraction {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    (a : Fin t → α) : ℝ :=
  mean fun b => if b ∈ univ.image a then 0 else 1

private lemma unusedFraction_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {t : ℕ}
    (a : Fin t → α) :
    unusedFraction a = 1 - ((univ.image a).card : ℝ) / Fintype.card α := by
  let s := univ.image a
  have hp : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (sᶜ.card : ℝ) + s.card = Fintype.card α := by exact_mod_cast card_compl_add_card s
  have hcount : (∑ b : α, if b ∈ s then (0:ℝ) else 1) = sᶜ.card := by
    calc _ = ∑ b : α, if b ∈ sᶜ then (1:ℝ) else 0 :=
           sum_congr rfl (fun b _ => by by_cases hb : b ∈ s <;> simp [hb])
         _ = _ := by
           rw [← sum_filter, show univ.filter (· ∈ sᶜ) = sᶜ from by ext; simp]
           simp
  change (∑ b : α, if b ∈ s then (0:ℝ) else 1) / _ = _
  rw [hcount]
  dsimp only [s] at hc ⊢
  field_simp
  linarith

private lemma mean_unusedFraction {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (t : ℕ) :
    mean (unusedFraction (t := t) (α := α)) = (1 - 1 / (Fintype.card α : ℝ))^t := by
  unfold unusedFraction
  rw [mean_swap]
  have h (b : α) : (mean fun a : Fin t → α =>
      if b ∈ univ.image a then (0:ℝ) else 1) = (1 - 1 / (Fintype.card α : ℝ))^t := by
    have h₁ : (mean fun x : α => if x = b then (0:ℝ) else 1) = 1 - 1 / (Fintype.card α : ℝ) := by
      have h' := unusedFraction_eq (fun _ : Fin 1 => b)
      simpa [unusedFraction] using h'
    rw [← h₁, mean_pow_eq]
    congr 1
    funext a
    by_cases hb : b ∈ univ.image a
    · obtain ⟨i, _, hi⟩ := mem_image.mp hb
      rw [ite_eq_left hb]
      symm
      exact prod_eq_zero (mem_univ i) (by simp [hi])
    · have ha (i : Fin t) : a i ≠ b := fun heq => hb (mem_image.mpr ⟨i, mem_univ i, heq⟩)
      simp [hb, ha]
  simp_rw [h]
  simp [mean, Fintype.card_ne_zero]

-- 一个模数上的完全二部图，边要求两个端点取不同的剩余类。
theorem local_rectangle_bound (p t : ℕ) [NeZero p] (ht : 1 ≤ t) :
    (mean fun a : Fin t → Fin p => (unusedFraction a)^t) ≤
      1 - (t:ℝ)^2 / p + 2 * (t:ℝ)^4 / (p:ℝ)^2 := by
  let z := fun a : Fin t → Fin p => unusedFraction a
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hpo : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have bounds (a : Fin t → Fin p) : 0 ≤ 1-z a ∧ 1-z a ≤ (t:ℝ)/p ∧ 0 ≤ z a := by
    have hle : ((univ.image a).card : ℝ) ≤ t := by exact_mod_cast (card_image_le.trans_eq (Fintype.card_fin t))
    have hn : 0 ≤ z a := mean_nonneg (fun b => by split <;> norm_num)
    refine ⟨?_, ?_, hn⟩ <;> rw [show z a = _ from unusedFraction_eq a, Fintype.card_fin]
    · have := div_nonneg (Nat.cast_nonneg (α := ℝ) (univ.image a).card) hp.le
      linarith
    · linarith [div_le_div_of_nonneg_right hle hp.le]
  let C := (t:ℝ)^2 * ((t:ℝ)/p)^2
  have hpt (a : Fin t → Fin p) : (z a)^t ≤ 1 - t*(1-z a) + C := by
    obtain ⟨h₁,h₂,h₃⟩ := bounds a
    have h := one_sub_pow_upper t h₁ (by linarith : 1-z a ≤ 1)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h₁ h₂ 2) (sq_nonneg (t:ℝ))) _)
  have hmean : (mean fun a => 1 - (t:ℝ)*(1-z a) + C) = 1 - t*(1-mean z) + C := by
    unfold mean
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    field_simp [Fintype.card_ne_zero]
  have hm := (mean_mono hpt).trans_eq hmean
  have hz : mean z = (1 - 1 / (p:ℝ))^t := by simpa [z] using (mean_unusedFraction (α := Fin p) t)
  rw [hz] at hm
  have hupper := one_sub_pow_upper t (by positivity : (0:ℝ) ≤ 1/p)
    ((div_le_one hp).mpr hpo)
  apply hm.trans
  dsimp [C]
  have hle := mul_le_mul_of_nonneg_left hupper (show 0 ≤ (t:ℝ) by positivity)
  have hpow : (t:ℝ)^3 ≤ (t:ℝ)^4 := by nlinarith [mul_nonneg (pow_nonneg (by positivity : 0 ≤ (t:ℝ)) 3) (sub_nonneg.mpr ht')]
  calc _ ≤ 1 - t + t*(1-t*(1/(p:ℝ))+(t:ℝ)^2*(1/(p:ℝ))^2) +
             (t:ℝ)^2*((t:ℝ)/p)^2 := by linarith only [hle]
       _ = 1 - (t:ℝ)^2/p + (t:ℝ)^3/(p:ℝ)^2 + (t:ℝ)^4/(p:ℝ)^2 := by ring
       _ ≤ 1 - (t:ℝ)^2/p + (t:ℝ)^4/(p:ℝ)^2 + (t:ℝ)^4/(p:ℝ)^2 := by gcongr
       _ = _ := by ring

private def unequal {α : Type*} [DecidableEq α] (a b : α) : ℝ := if a = b then 0 else 1

private lemma gridMean_unequal {α : Type*} [Fintype α] [DecidableEq α] (t : ℕ) :
    gridMean (unequal (α := α)) t = mean (fun a : Fin t → α => (unusedFraction a)^t) := by
  apply congrArg mean
  funext a
  rw [unusedFraction, mean_pow_eq]
  apply congrArg mean
  funext b
  unfold gridWeight
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  by_cases hb : b j ∈ univ.image a
  · obtain ⟨i, _, hi⟩ := mem_image.mp hb
    rw [ite_eq_left hb]
    exact prod_eq_zero (mem_univ i) (by simp [unequal, hi])
  · have hn (i : Fin t) : a i ≠ b j := fun heq => hb (mem_image.mpr ⟨i, mem_univ i, heq⟩)
    simp [unequal, hb, hn]

theorem local_sieve_factor (p t : ℕ) [NeZero p] (ht : 1 ≤ t) (hpt : 4*t^4 < p) :
    gridMean (unequal (α := Fin p)) t ≤
      (1 - 1/(p:ℝ))^(t^2) * (1 + 4*(t:ℝ)^4/(p:ℝ)^2) := by
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hpp : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have htr : (1:ℝ) ≤ t := by exact_mod_cast ht
  have htp : 4*(t:ℝ)^4 < p := by exact_mod_cast hpt
  have htp' : 2*(t:ℝ)^2 ≤ p := by nlinarith [sq_nonneg ((t:ℝ)^2-1)]
  have hb : 1-(t:ℝ)^2/p ≤ (1-1/(p:ℝ))^(t^2) := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/(p:ℝ)) by linarith [(div_le_one hp).mpr hpp]) (t^2)
    simpa [sub_eq_add_neg, div_eq_mul_inv] using hh
  have hl : 1/2 ≤ (1-1/(p:ℝ))^(t^2) := by
    have : (t:ℝ)^2/p ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  rw [gridMean_unequal]
  apply (local_rectangle_bound p t ht).trans
  have herr := mul_le_mul_of_nonneg_right hl (show 0 ≤ 4*(t:ℝ)^4/(p:ℝ)^2 by positivity)
  rw [mul_add, mul_one]
  apply add_le_add hb
  calc 2*(t:ℝ)^4/(p:ℝ)^2 = (1/2)*(4*(t:ℝ)^4/(p:ℝ)^2) := by ring
       _ ≤ _ := herr

private def squarefreePool (d R : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun q => Squarefree q ∧ q.Coprime d)

noncomputable def sieveMass (d R : ℕ) : ℝ :=
  ∑ q ∈ squarefreePool d R, (1 : ℝ) / q.totient

-- 去掉含 p 的平方自由数时，按 q ↦ q / p 将损失控制为保留质量的一个固定倍数。
theorem sieveMass_remove_prime (d R p : ℕ) (hp : p.Prime) :
    sieveMass d R ≤ (1 + (1 : ℝ) / p.totient) * sieveMass (d*p) R := by
  classical
  let s := squarefreePool d R
  let t := squarefreePool (d*p) R
  let v := s.filter (fun q => p ∣ q)
  let w (q : ℕ) : ℝ := 1 / q.totient
  have hsplit : s.filter (fun q => ¬ p ∣ q) = t := by
    ext q
    have hcp : q.Coprime p ↔ ¬ p ∣ q := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    simp only [s, t, squarefreePool, mem_filter, Nat.coprime_mul_iff_right, hcp]
    tauto
  have hdecomp (q : ℕ) (hq : q ∈ v) :
      q / p ∈ t ∧ w q = w p * w (q / p) := by
    obtain ⟨hq₁, hdvd⟩ := mem_filter.mp hq
    obtain ⟨hqr, hsf, hcop⟩ := mem_filter.mp hq₁
    have heq := Nat.mul_div_cancel' hdvd
    have hsfp : Squarefree (p * (q / p)) := heq.symm ▸ hsf
    have hpc := Nat.coprime_of_squarefree_mul hsfp
    have hqp : q / p ∣ q := ⟨p, by rw [Nat.mul_comm, heq]⟩
    have hqpos : 0 < q := (mem_Icc.mp hqr).1
    constructor
    · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hqp hqpos,
        (Nat.div_le_self q p).trans (mem_Icc.mp hqr).2⟩,
        hsf.squarefree_of_dvd hqp, Nat.coprime_mul_iff_right.mpr ⟨?_, hpc.symm⟩⟩
      exact hcop.of_dvd_left hqp
    · have ht := Nat.totient_mul hpc
      rw [heq] at ht
      simp [w, ht, Nat.cast_mul, mul_comm]
  have hinj : Set.InjOn (fun q => q/p) v := by
    intro a ha b hb hab
    have hm := congrArg (p * ·) hab
    simpa only [Nat.mul_div_cancel' (mem_filter.mp ha).2, Nat.mul_div_cancel' (mem_filter.mp hb).2] using hm
  have hsub : v.image (fun q => q/p) ⊆ t := by
    rintro _ hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    exact (hdecomp q hq).1
  have hv : ∑ q ∈ v, w q ≤ w p * ∑ q ∈ t, w q := by
    calc _ = ∑ q ∈ v, w p * w (q/p) := sum_congr rfl (fun q hq => (hdecomp q hq).2)
         _ = w p * ∑ q ∈ v, w (q/p) := (mul_sum ..).symm
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ (by dsimp [w]; positivity)
           rw [← sum_image hinj]
           exact sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by dsimp [w]; positivity)
  have hs := sum_filter_add_sum_filter_not s (fun q => p ∣ q) w
  rw [hsplit] at hs
  change (∑ q ∈ s, w q) ≤ (1 + w p) * ∑ q ∈ t, w q
  change (∑ q ∈ v, w q) + _ = _ at hs
  linarith

theorem sieveMass_avoid_primes (s : Finset ℕ) (R : ℕ) (hs : ∀ p ∈ s, p.Prime) :
    sieveMass 1 R ≤ (∏ p ∈ s, (1 + (1 : ℝ) / p.totient)) * sieveMass (∏ p ∈ s, p) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self p s)
    have h := sieveMass_remove_prime (∏ q ∈ s, q) R p hp
    rw [Nat.mul_comm] at h
    rw [prod_insert hps, prod_insert hps]
    have hpos : 0 ≤ ∏ q ∈ s, (1 + (1 : ℝ) / q.totient) :=
      prod_nonneg (fun q _ => by positivity)
    exact (ih (fun q hq => hs q (mem_insert_of_mem hq))).trans
      ((mul_le_mul_of_nonneg_left h hpos).trans_eq (by ring))

def sievePrimes (y : ℕ) : Finset ℕ := (Ioc 0 y).filter Nat.Prime

def wheel (y : ℕ) := ∏ p ∈ sievePrimes y, p

noncomputable def density (y : ℕ) := ∏ p ∈ sievePrimes y, (1 - (1:ℝ)/p)

theorem density_comparable : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℕ, 2 ≤ y →
    c / Real.log y ≤ density y ∧ density y ≤ C / Real.log y := by
  obtain ⟨K,hK⟩ := Mertens.E₃.abs_le
  let B := |K| / Real.log 2
  let a := Real.exp (-Real.eulerMascheroniConstant)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨a * Real.exp (-B), a * Real.exp B, by dsimp [a]; positivity,
    by dsimp [a]; positivity, ?_⟩
  intro y hy
  have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) hy'
  have herr : |Mertens.E₃ y| ≤ B := calc
    _ ≤ K / Real.log y := hK _ hy'
    _ ≤ |K| / Real.log y := div_le_div_of_nonneg_right (le_abs_self K) (h₂.trans_le hlog).le
    _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg K) h₂ hlog
  have heq : density y = a * Real.exp (Mertens.E₃ y) / Real.log y := by
    simpa [density, sievePrimes, a] using Mertens.prod_one_minus_div_prime_eq (by linarith : (1:ℝ) < y)
  rw [heq]
  constructor
  · gcongr
    exact (abs_le.mp herr).1
  · gcongr
    exact (abs_le.mp herr).2

theorem sieve_mass_lower {z R : ℕ} (hR : 1 ≤ R) :
    density z * (Real.log R / 2) ≤ PrimeLocalCompatibleColors.G (wheel z) R := by
  let s := sievePrimes z
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime := (mem_filter.mp hp).2
  have hpos (p : ℕ) (hp : p ∈ s) : 0 < 1-(1:ℝ)/p := by
    have h : (1:ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
  have hmass := sieveMass_avoid_primes s R hprime
  have h₁ : Real.log R / 2 ≤ sieveMass 1 R := by
    simpa [sieveMass, squarefreePool, PrimeLocalCompatibleColors.G, PrimeLocalCompatibleColors.SF,
      div_eq_mul_inv, mul_comm] using
      PrimeLocalCompatibleColors.G_lower_bound 1 R (by decide) (by simpa using hR)
  have hprod : density z * (∏ p ∈ s, (1 + (1:ℝ)/p.totient)) = 1 := by
    change (∏ p ∈ s, _) * _ = _
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    rw [Nat.totient_prime (hprime p hp), Nat.cast_sub (hprime p hp).one_le]
    have h : (1:ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
    push_cast
    have hp₀ : (p:ℝ) ≠ 0 := by linarith
    have hp₁ : (p:ℝ)-1 ≠ 0 := by linarith
    field_simp
    ring
  have hden : 0 ≤ density z := prod_nonneg (fun p hp => (hpos p hp).le)
  have h := mul_le_mul_of_nonneg_left (h₁.trans hmass) hden
  rw [← mul_assoc, hprod, one_mul] at h
  exact h

-- 仿射代换只需在筛实际检测的素数上保持整除关系。
theorem beta_eq_mass {d R : ℕ} {m : ℤ} (hR : 1 ≤ R)
    (hfree : ∀ p : ℕ, p.Prime → p ≤ R → p.Coprime d → ¬ (p:ℤ) ∣ (d:ℤ)*m+1) :
    PrimeLocalCompatibleColors.sieveBeta d 1 R m = PrimeLocalCompatibleColors.G d R := by
  open PrimeLocalCompatibleColors in
  have hα : sieveAlpha d 1 R m = (G d R : ℂ) := by
    rw [sieveAlpha_eq_real]
    congr 1
    apply sum_congr rfl
    intro q hq
    obtain ⟨hqr, hsf, hcd⟩ := mem_filter.mp hq
    rw [squarefree_totient_eq_prod hsf, Nat.cast_prod, one_div, ← prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hle := (Nat.le_of_dvd (mem_Icc.mp hqr).1 hdvd).trans (mem_Icc.mp hqr).2
    simp [hfree p hpr hle (hcd.of_dvd_left hdvd), Nat.cast_sub hpr.one_le, one_div]
  have hpos := zero_lt_one.trans_le (PrimeLocalCompatibleColors.one_le_G (d := d) hR)
  unfold PrimeLocalCompatibleColors.sieveBeta
  rw [hα, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  field_simp

open PrimeLocalCompatibleColors in
noncomputable def expSum (s : Finset ℕ) (x : ℝ) : ℂ := ∑ n ∈ s, phase ((n:ℝ)*x)

open PrimeLocalCompatibleColors in
theorem common_inverse (d R : ℕ) : ∃ v : ℤ, ∀ q ∈ SF d (R^2),
    (d : ZMod q) * (v : ZMod q) = 1 := by
  classical
  let M := ∏ q ∈ SF d (R^2), q
  have hcop : d.Coprime M := Nat.Coprime.prod_right (fun q hq => (mem_filter.mp hq).2.2.symm)
  have hbez := Nat.gcd_eq_gcd_ab d M
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨Nat.gcdA d M, fun q hq => ?_⟩
  have hqM : q ∣ M := Finset.dvd_prod_of_mem id hq
  have hzero : (M : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff M q).mpr hqM
  have h := congrArg (fun z : ℤ => (z : ZMod q)) hbez
  push_cast at h
  simpa [hzero] using h.symm

open PrimeLocalCompatibleColors in
theorem affine_beta_large_prime {d R h : ℕ} {v : ℤ} (hR : 1 ≤ R)
    (hv : ∀ q ∈ SF d (R^2), (d : ZMod q) * (v : ZMod q) = 1)
    (hp : h.Prime) (hgt : R < h) :
    sieveBeta d 1 R (v*((h:ℤ)-1)) = G d R := by
  apply beta_eq_mass hR
  intro p hpr hple hcp hbad
  have hpm : p ∈ SF d (R^2) := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hpr.one_le, hple.trans (by nlinarith)⟩, hpr.squarefree, hcp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hbad
  push_cast at hz
  rw [← mul_assoc, hv p hpm, one_mul, sub_add_cancel] at hz
  have hdvd := (ZMod.natCast_eq_zero_iff h p).mp hz
  have := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hdvd
  omega

open PrimeLocalCompatibleColors PolynomialTransfer in
theorem periodic_expansion (W : ℕ) [NeZero W] (f : ZMod W → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ a : ZMod W → ℂ, (∀ r, ‖a r‖ ≤ 1) ∧ ∀ n : ℤ, (f (n : ZMod W) : ℂ) =
      ∑ r : ZMod W, a r * phase ((n:ℝ) * (r.val:ℝ) / W) := by
  refine ⟨F f, fun r => (boundF f (fun x => (hf x).1) r).trans ?_, ?_⟩
  · exact (Emono (fun x => (hf x).2)).trans_eq (Econst 1)
  · intro n
    rw [← inversion f (n : ZMod W)]
    unfold P
    apply sum_congr rfl
    intro r _
    congr 1
    unfold ch phase GoldbachMajorArc.phase
    have heq : -(r * -(n : ZMod W)) = (((r.val : ℤ)*n : ℤ) : ZMod W) := by
      push_cast
      simp
    rw [heq, ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring

private theorem factor_modulus_dvd {q s W b : ℕ} {v A B u : ℤ}
    (hv : IsUnit (v : ZMod q)) (hc : b.Coprime q) (hw : W.Coprime q)
    (h : (A*q - v*b*W)*s - B*q = u*q) : q ∣ s := by
  have hz := congrArg (fun i : ℤ => (i : ZMod q)) h
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    zero_sub, sub_zero, neg_mul, neg_eq_zero] at hz
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  apply ((hv.mul ((ZMod.isUnit_iff_coprime _ _).mpr hc)).mul
    ((ZMod.isUnit_iff_coprime _ _).mpr hw)).mul_left_cancel
  simpa using hz

private theorem mixed_frequency_unique {q s W b c r u : ℕ} {v k : ℤ}
    (hq : 0 < q) (hs : 0 < s) (hw : 0 < W)
    (hvq : IsUnit (v : ZMod q)) (hvs : IsUnit (v : ZMod s))
    (hb : b.Coprime q) (hc : c.Coprime s) (hwq : W.Coprime q) (hws : W.Coprime s)
    (hbq : b < q) (hcs : c < s) (hr : r < W) (hu : u < W)
    (h : ((r:ℤ)*q-v*b*W)*(s*W) - ((u:ℤ)*s-v*c*W)*(q*W) = k*(q*W)*(s*W)) :
    q = s ∧ b = c ∧ r = u := by
  have hW : (W:ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  have h₁ : ((r:ℤ)*q-v*b*W)*s - ((u:ℤ)*s-v*c*W)*q = k*q*s*W := by
    apply mul_right_cancel₀ hW
    linear_combination h
  have hqs : q ∣ s := factor_modulus_dvd (A := r) (B := (u:ℤ)*s-v*c*W)
    (u := k*s*W) hvq hb hwq (by linear_combination h₁)
  have hsq : s ∣ q := factor_modulus_dvd (A := u) (B := (r:ℤ)*q-v*b*W)
    (u := -k*q*W) hvs hc hws (by linear_combination -h₁)
  have := Nat.dvd_antisymm hqs hsq
  subst s
  have h₂ : ((r:ℤ)*q-v*b*W) - ((u:ℤ)*q-v*c*W) = k*q*W := by
    apply mul_right_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne')
    linear_combination h₁
  have hz := congrArg (fun i : ℤ => (i : ZMod q)) h₂
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    zero_sub, zero_mul, sub_eq_zero, neg_inj] at hz
  have hbc := hvq.mul_left_cancel (((ZMod.isUnit_iff_coprime _ _).mpr hwq).mul_right_cancel hz)
  have heq := (ZMod.natCast_eq_natCast_iff' b c q).mp hbc
  rw [Nat.mod_eq_of_lt hbq, Nat.mod_eq_of_lt hcs] at heq
  subst c
  have hr' : (r:ℤ) - u = k*W := by
    apply mul_right_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne')
    linear_combination h₂
  have hzu := congrArg (fun i : ℤ => (i : ZMod W)) hr'
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    sub_eq_zero] at hzu
  exact ⟨rfl, rfl, by simpa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hu] using hzu⟩

private theorem fraction_separation {ι : Type*} (a : ι → ℤ) (b : ι → ℕ) (Q : ℕ)
    (hb : ∀ i, 0 < b i ∧ b i ≤ Q)
    (hinj : ∀ i j, ∀ k : ℤ,
      a i * (b j : ℤ) - a j * (b i : ℤ) = k * (b i : ℤ) * (b j : ℤ) → i = j) :
    ∀ i j, i ≠ j →
      1 / (Q:ℝ)^2 ≤ |(a i : ℝ)/b i - (a j : ℝ)/b j -
        ((round ((a i : ℝ)/b i - (a j : ℝ)/b j) : ℤ) : ℝ)| := by
  intro i j hij
  let k : ℤ := round ((a i : ℝ)/b i - (a j : ℝ)/b j)
  let m : ℤ := a i*b j - a j*b i - k*b i*b j
  have hne : m ≠ 0 := fun hm => hij (hinj i j k (sub_eq_zero.mp hm))
  have hsize : (1:ℝ) ≤ |(m:ℝ)| := by
    have hp : (0:ℤ) < |m| := abs_pos.mpr hne
    exact_mod_cast (show (1:ℤ) ≤ |m| by omega)
  have h₁ : 0 < (b i : ℝ) := by exact_mod_cast (hb i).1
  have h₂ : 0 < (b j : ℝ) := by exact_mod_cast (hb j).1
  have hmax : (b i : ℝ) * b j ≤ (Q:ℝ)^2 := by
    exact_mod_cast (show b i * b j ≤ Q^2 by simpa [sq] using Nat.mul_le_mul (hb i).2 (hb j).2)
  change _ ≤ |(a i : ℝ)/b i - (a j : ℝ)/b j - (k:ℝ)|
  have heq : (a i : ℝ)/b i - (a j : ℝ)/b j - k = (m:ℝ)/((b i:ℝ)*b j) := by
    dsimp [m]
    push_cast
    field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos h₁ h₂)]
  exact (one_div_le_one_div_of_le (mul_pos h₁ h₂) hmax).trans
    (div_le_div_of_nonneg_right hsize (mul_pos h₁ h₂).le)

open PrimeLocalCompatibleColors in
theorem spectral_rectangle {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ι → ℂ)
    (s d : Finset ℕ) {N : ℕ} (hs : s ⊆ range (N+1)) (hd : d ⊆ range (N+1))
    {δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E) (ha : ∀ i, ‖a i‖ ≤ E)
    (hsep : ∀ i j, i ≠ j → δ ≤ |x i - x j - ((round (x i - x j) : ℤ) : ℝ)|) :
    ‖∑ n ∈ s, ∑ m ∈ d, ∑ i, a i * phase (((n:ℝ)-m)*x i)‖ ≤
      E * ((N:ℝ) + max 1 (2/δ)) * Real.sqrt s.card * Real.sqrt d.card := by
  classical
  let B := (N:ℝ) + max 1 (2/δ)
  have hB : 0 ≤ B := add_nonneg (Nat.cast_nonneg _) (le_max_of_le_left zero_le_one)
  have energy (u : Finset ℕ) (hu : u ⊆ range (N+1)) :
      (∑ i, ‖expSum u (x i)‖^2) ≤ B * u.card := by
    let f : ℕ → ℂ := fun n => if n ∈ u then 1 else 0
    let e := Fintype.equivFin ι
    have he (j k : Fin (Fintype.card ι)) (hjk : j ≠ k) := hsep (e.symm j) (e.symm k)
      (fun h => hjk (e.symm.injective h))
    have h := Conjectures.Goldbach.SelbergSharpLargeSieve (Fintype.card ι) N
      (fun j => x (e.symm j)) δ f hδ he
    have hex (y : ℝ) : (∑ n ∈ range (N+1), f n * phase ((n:ℝ)*y)) = expSum u y := by
      have hh : (range (N+1)).filter (· ∈ u) = u := filter_mem_eq_inter.trans (inter_eq_right.mpr hu)
      simp only [f, ite_mul, one_mul, zero_mul, ← sum_filter, hh, expSum]
    have hnorm : (∑ n ∈ range (N+1), ‖f n‖^2) = (u.card : ℝ) := by
      have hf (n : ℕ) : ‖f n‖^2 = if n ∈ u then (1:ℝ) else 0 := by by_cases hn : n ∈ u <;> simp [f, hn]
      simp_rw [hf]
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hu]
      simp
    change (∑ j, ‖∑ n ∈ range (N+1), f n * phase ((n:ℝ)*x (e.symm j))‖^2) ≤ B * _ at h
    simp_rw [hex] at h
    rw [hnorm, ← e.sum_comp (fun j => ‖expSum u (x (e.symm j))‖^2)] at h
    simpa using h
  have heq : (∑ n ∈ s, ∑ m ∈ d, ∑ i, a i * phase (((n:ℝ)-m)*x i)) =
      ∑ i, a i * expSum s (x i) * (starRingEnd ℂ) (expSum d (x i)) := by
    simp_rw [sub_mul, phase_sub]
    unfold expSum
    simp only [map_sum, mul_sum, sum_mul]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    exact sum_congr rfl (fun n _ => by ring)
  rw [heq]
  calc _ ≤ ∑ i, ‖a i * expSum s (x i) * (starRingEnd ℂ) (expSum d (x i))‖ := norm_sum_le _ _
       _ ≤ E * ∑ i, ‖expSum s (x i)‖ * ‖expSum d (x i)‖ := by
         rw [mul_sum]
         apply sum_le_sum
         intro i _
         simp only [norm_mul, Complex.norm_conj, ← mul_assoc]
         gcongr
         exact ha i
       _ ≤ E * (Real.sqrt (∑ i, ‖expSum s (x i)‖^2) * Real.sqrt (∑ i, ‖expSum d (x i)‖^2)) :=
         mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hE
       _ ≤ E * (Real.sqrt (B*s.card) * Real.sqrt (B*d.card)) := by
         gcongr
         · exact energy s hs
         · exact energy d hd
       _ = E * (Real.sqrt B)^2 * Real.sqrt s.card * Real.sqrt d.card := by
         rw [Real.sqrt_mul hB, Real.sqrt_mul hB]
         ring
       _ = _ := by rw [Real.sq_sqrt hB]

private lemma wheel_eq (n : ℕ) : wheel n = primorial n := by
  unfold wheel primorial
  congr 1
  ext p
  simp only [sievePrimes, mem_filter, mem_Ioc, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩

open PrimeLocalCompatibleColors in
private theorem congruent_wheel {n m : ℕ} (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime)
    (h : ∀ p ∈ s, n ≡ m [MOD p]) : n ≡ m [MOD ∏ p ∈ s, p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p s hps ih =>
    rw [prod_insert hps, ← Nat.modEq_and_modEq_iff_modEq_mul]
    · exact ⟨h p (mem_insert_self p s),
        ih (fun q hq => hp q (mem_insert_of_mem hq)) (fun q hq => h q (mem_insert_of_mem hq))⟩
    · exact Nat.Coprime.prod_right (fun q hq =>
        (Nat.coprime_primes (hp p (mem_insert_self p s)) (hp q (mem_insert_of_mem hq))).mpr
          (fun heq => hps (heq ▸ hq)))

private def residues (y n : ℕ) (p : ↥(sievePrimes y)) : Fin p.val :=
  ⟨n % p.val,Nat.mod_lt _ (mem_filter.mp p.property).2.pos⟩

private def wheelEmbedding {N y : ℕ} (s : Finset ℕ) (hs : s ⊆ range (N+1)) :
    ↥s ↪ Fin (N/wheel y + 1) × ((p : ↥(sievePrimes y)) → Fin p.val) where
  toFun n := (⟨n.val/wheel y, Nat.lt_succ_of_le (Nat.div_le_div_right
    (Nat.le_of_lt_succ (mem_range.mp (hs n.property))))⟩,residues y n.val)
  inj' := by
    intro n m heq
    have hd := congrArg (fun a => a.1.val) heq
    have hr : n.val ≡ m.val [MOD wheel y] := congruent_wheel (sievePrimes y)
      (fun p hp => (mem_filter.mp hp).2) (fun p hp =>
        congrArg (fun a : Fin (N/wheel y+1) × ((p : ↥(sievePrimes y)) → Fin p.val) => (a.2 ⟨p,hp⟩).val) heq)
    apply Subtype.ext
    calc n.val = n.val % wheel y + wheel y * (n.val/wheel y) := (Nat.mod_add_div _ _).symm
         _ = _ := congrArg₂ (·+·) hr (congrArg (wheel y * ·) hd)
         _ = m.val := Nat.mod_add_div _ _

private theorem prime_dvd_wheel (y : ℕ) (p : ↥(sievePrimes y)) : p.val ∣ wheel y :=
  Finset.dvd_prod_of_mem id p.property

private noncomputable def wheelMask (y : ℕ) (u : ZMod (wheel y)) : ℝ :=
  ∏ p : ↥(sievePrimes y), if ZMod.castHom (prime_dvd_wheel y p)
    (ZMod p.val) u = 0 then 0 else 1

private theorem wheelMask_eq (y n m : ℕ) :
    wheelMask y ((n:ZMod (wheel y))-m) =
      ∏ p : ↥(sievePrimes y), unequal (residues y n p) (residues y m p) := by
  apply prod_congr rfl
  intro p _
  simp only [map_sub, map_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff', unequal, residues, Fin.ext_iff]

private theorem wheelMask_bounds (y : ℕ) (u : ZMod (wheel y)) :
    0 ≤ wheelMask y u ∧ wheelMask y u ≤ 1 := by
  classical
  unfold wheelMask
  refine ⟨prod_nonneg (fun _ _ => by split <;> norm_num), prod_le_one₀ ?_ ?_⟩ <;>
    intro _ _ <;> split <;> norm_num

private theorem mask_moment {N y t : ℕ} (ht : 1 ≤ t) (s d : Finset ℕ)
    (hs : s ⊆ range (N+1)) (hd : d ⊆ range (N+1)) (hs' : s.Nonempty) (hd' : d.Nonempty) :
    (mean fun n : ↥s => mean (fun m : ↥d => wheelMask y ((n.val:ZMod (wheel y))-m.val)))^(t*t) ≤
      ((((N/wheel y + 1)*wheel y : ℕ):ℝ)/s.card *
       ((((N/wheel y + 1)*wheel y : ℕ):ℝ)/d.card))^t *
        ∏ p : ↥(sievePrimes y), gridMean (unequal (α := Fin p.val)) t := by
  classical
  let _ : Nonempty ↥s := hs'.to_subtype
  let _ : Nonempty ↥d := hd'.to_subtype
  let _ (p : ↥(sievePrimes y)) : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
  let V := (p : ↥(sievePrimes y)) → Fin p.val
  let f := fun (a b : V) => ∏ p, unequal (a p) (b p)
  have h := sampled_rectangle (wheelEmbedding s hs) (wheelEmbedding d hd)
    (fun a b => f a.2 b.2) (fun _ _ => prod_nonneg (fun _ _ => by unfold unequal; split <;> norm_num)) t ht
  rw [gridMean_drop_bin, gridMean_product] at h
  have hcard : Fintype.card (Fin (N/wheel y+1) × V) = (N/wheel y+1)*wheel y := by
    rw [Fintype.card_prod, Fintype.card_fin]
    congr 1
    simp only [V, Fintype.card_pi, Fintype.card_fin, wheel]
    exact Finset.prod_coe_sort (s := sievePrimes y) (f := (id : ℕ → ℕ))
  simp only [wheelMask_eq]
  rw [hcard] at h
  simp only [Fintype.card_coe] at h
  convert h using 2
  rfl

open PrimeLocalCompatibleColors in
theorem weighted_mask_error :
    ∃ C : ℝ, 0 < C ∧ ∀ {R z W N : ℕ}, 1 ≤ R → 1 ≤ z → 0 < W → W ∣ wheel z →
    ∀ {v : ℤ}, (∀ q ∈ SF (wheel z) (R^2), (wheel z : ZMod q)*(v : ZMod q) = 1) →
    ∀ (f : ZMod W → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    ∀ (s d : Finset ℕ), s ⊆ range (N+1) → d ⊆ range (N+1) →
    ‖∑ n ∈ s, ∑ m ∈ d,
      ((f ((n : ZMod W)-m) : ℂ) * ((sieveBeta (wheel z) 1 R (v*((n:ℤ)-m-1)) : ℂ)-1))‖ ≤
      (C * (z:ℝ)^(-(4/5:ℝ))) * ((N:ℝ) + max 1 (2/(1/((W*R^2:ℕ):ℝ)^2))) *
      Real.sqrt s.card * Real.sqrt d.card := by
  classical
  obtain ⟨C,hC,hcoef⟩ := three_omega_div_totient_bound
  refine ⟨C,hC,?_⟩
  intro R z W N hR hz hW hWd v hv f hf s d hs hd
  let _ : NeZero W := ⟨hW.ne'⟩
  let U := (SF (wheel z) (R^2)).erase 1
  let I := (q : ↥U) × ↥(reducedRes q.val)
  let J := ZMod W × I
  let q : J → ℕ := fun i => i.2.1.val
  let b : J → ℕ := fun i => i.2.2.val
  let r : J → ℕ := fun i => i.1.val
  let a : J → ℤ := fun i => (r i : ℤ)*q i-v*b i*W
  let den : J → ℕ := fun i => q i * W
  let x : J → ℝ := fun i => (a i:ℝ)/den i
  have hq (i : J) : q i ∈ SF (wheel z) (R^2) := (mem_erase.mp i.2.1.property).2
  have hqr (i : J) := mem_Icc.mp (mem_filter.mp (hq i)).1
  have hqc (i : J) := (mem_filter.mp (hq i)).2
  have hbr (i : J) : b i < q i ∧ (b i).Coprime (q i) :=
    ⟨mem_range.mp (mem_filter.mp i.2.2.property).1,(mem_filter.mp i.2.2.property).2⟩
  have hvu (i : J) : IsUnit (v : ZMod (q i)) := isUnit_iff_exists_inv'.mpr ⟨_,hv _ (hq i)⟩
  have hwq (i : J) : W.Coprime (q i) := (hqc i).2.symm.coprime_dvd_left hWd
  have hden (i : J) : 0 < den i ∧ den i ≤ W*R^2 :=
    ⟨Nat.mul_pos (hqr i).1 hW, (Nat.mul_le_mul_right W (hqr i).2).trans_eq (Nat.mul_comm _ _)⟩
  have hx := fraction_separation a den (W*R^2) hden (by
    intro i j k e
    simp only [a, den, Nat.cast_mul] at e
    obtain ⟨hq',hb',hr'⟩ := mixed_frequency_unique (hqr i).1 (hqr j).1 hW
      (hvu i) (hvu j) (hbr i).2 (hbr j).2 (hwq i) (hwq j)
      (hbr i).1 (hbr j).1 i.1.val_lt j.1.val_lt e
    apply Prod.ext (ZMod.val_injective _ hr')
    apply Sigma.ext (Subtype.ext hq')
    refine (Subtype.heq_iff_coe_eq ?_).mpr hb'
    intro n
    change n ∈ reducedRes (q i) ↔ n ∈ reducedRes (q j)
    rw [hq'])
  obtain ⟨w,hw₁,hw,hβ⟩ := sieveBeta_fourier_expansion (d := wheel z) hR (by simp : (1:ℕ).Coprime (wheel z))
  obtain ⟨g,hg,hfexp⟩ := periodic_expansion W f hf
  let coef : J → ℂ := fun i => g i.1 * w (q i) (b i) * phase ((v:ℝ)*b i/q i)
  have hc (i : J) : ‖coef i‖ ≤ C*(z:ℝ)^(-(4/5:ℝ)) := by
    have hne : q i ≠ 1 := (mem_erase.mp i.2.1.property).1
    have hp := Nat.minFac_prime hne
    have hpq := Nat.minFac_dvd (q i)
    have hgt : z < (q i).minFac := by
      by_contra! hh
      have hmem : (q i).minFac ∈ sievePrimes z := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hh⟩,hp⟩
      have hdvd : (q i).minFac ∣ wheel z := Finset.dvd_prod_of_mem id hmem
      exact hp.not_dvd_one ((hqc i).2.gcd_eq_one ▸ Nat.dvd_gcd hpq hdvd)
    have hzq : (z:ℝ) ≤ q i := by exact_mod_cast hgt.le.trans (Nat.minFac_le (hqr i).1)
    simp only [coef, norm_mul, norm_phase, mul_one]
    calc _ ≤ 1 * ‖w (q i) (b i)‖ := by gcongr; exact hg _
         _ ≤ C * (q i:ℝ)^(-(4/5:ℝ)) := by
           rw [one_mul]
           exact (hw _ (hq i) _ i.2.2.property).trans (hcoef _ (hqr i).1 (hqc i).1)
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hz) hzq (by norm_num)) hC.le
  have he (n m : ℕ) : (f ((n : ZMod W)-m) : ℂ) * ((sieveBeta (wheel z) 1 R (v*((n:ℤ)-m-1)) : ℂ)-1) =
      ∑ i : J, coef i * phase (((n:ℝ)-m)*x i) := by
    let h : ℤ := (n:ℤ)-m
    have hm : (h : ZMod W) = (n : ZMod W)-m := by simp [h]
    rw [← hm, hfexp, hβ]
    have hone : 1 ∈ SF (wheel z) (R^2) := one_mem_SF (by nlinarith)
    rw [← add_sum_erase _ _ hone]
    have hred : reducedRes 1 = {0} := by decide
    simp only [hred, sum_singleton, hw₁, Nat.cast_zero, neg_zero, zero_mul,
      Nat.cast_one, div_one, phase_zero, mul_one, add_sub_cancel_left]
    rw [Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro r₀ _
    rw [mul_sum, Fintype.sum_sigma, ← Finset.sum_attach]
    apply sum_congr rfl
    intro q₀ _
    rw [mul_sum, ← Finset.sum_attach]
    apply sum_congr rfl
    intro b₀ _
    dsimp [coef,x,a,den,q,b,r,h]
    push_cast
    have hw' : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
    have hq' : (q₀.val:ℝ) ≠ 0 := by
      have hpos : 0 < q₀.val := (mem_Icc.mp (mem_filter.mp (mem_erase.mp q₀.property).2).1).1
      exact_mod_cast hpos.ne'
    rw [show ∀ A B C D : ℂ, A*B*(C*D) = A*C*(B*D) from fun _ _ _ _ => by ring,
      mul_assoc (g r₀ * w _ _), ← phase_add, ← phase_add]
    congr 2
    field_simp
    ring
  simp_rw [he]
  exact spectral_rectangle x coef s d hs hd (by positivity) (by positivity) hc hx

private theorem reciprocal_square_tail {Y y : ℕ} (hY : 0 < Y) (hy : Y ≤ y) :
    (∑ n ∈ Ioc Y y, 1/(n:ℝ)^2) ≤ 1/(Y:ℝ) - 1/(y:ℝ) := by
  induction y, hy using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have he : Ioc Y (y+1) = insert (y+1) (Ioc Y y) := by ext n; simp; omega
    rw [he, sum_insert (by simp)]
    have hp : (0:ℝ) < y := by exact_mod_cast hY.trans_le hy
    have hstep : 1/((y:ℝ)+1)^2 ≤ 1/(y:ℝ) - 1/((y:ℝ)+1) := by
      field_simp
      nlinarith
    push_cast
    linarith

private theorem mean_one {α : Type*} [Fintype α] [Nonempty α] :
    mean (fun _ : α => (1:ℝ)) = 1 := by simp [mean, Fintype.card_ne_zero]

private theorem local_product {y t : ℕ} (ht : 1 ≤ t) (hy : 4*t^4 ≤ y) :
    (∏ p : ↥(sievePrimes y), gridMean (unequal (α := Fin p.val)) t) ≤
      (density y / density (4*t^4))^(t^2) * Real.exp 1 := by
  classical
  let Y := 4*t^4
  let P := sievePrimes y
  let S := sievePrimes Y
  let U := P \ S
  let factor := fun p : ℕ => gridMean (unequal (α := Fin p)) t
  let ρ := fun p : ℕ => 1 - 1/(p:ℝ)
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hsub : S ⊆ P := fun p hp => mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1,((mem_Ioc.mp (mem_filter.mp hp).1).2).trans hy⟩,
    (mem_filter.mp hp).2⟩
  have hρ (p : ℕ) (hp : p ∈ P) : 0 < ρ p := by
    have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
  have hpos (p : ℕ) : 0 ≤ factor p := mean_nonneg (fun _ => mean_nonneg (fun _ =>
    prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => by unfold unequal; split <;> norm_num))))
  have hsmall (p : ℕ) (hp : p ∈ S) : factor p ≤ 1 := by
    let _ : NeZero p := ⟨(mem_filter.mp hp).2.ne_zero⟩
    rw [show factor p = _ from gridMean_unequal (α := Fin p) t]
    apply (mean_mono (g := fun _ => (1:ℝ)) _).trans_eq mean_one
    intro a
    apply pow_le_one₀ (mean_nonneg (fun _ => by split <;> norm_num))
    exact (mean_mono (fun _ => by split <;> norm_num)).trans_eq mean_one
  have hu (p : ℕ) (hp : p ∈ U) : p ∈ P ∧ Y < p := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    exact ⟨ha,lt_of_not_ge fun hle => hb (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(mem_filter.mp ha).2.pos,hle⟩,(mem_filter.mp ha).2⟩)⟩
  have hsρ : 0 < ∏ p ∈ S, ρ p := prod_pos fun p hp => hρ _ (hsub hp)
  have hden : ∏ p ∈ U, ρ p = density y / density Y :=
    (eq_div_iff hsρ.ne').mpr (prod_sdiff hsub)
  have hcor : (∏ p ∈ U, (1 + (Y:ℝ)/(p:ℝ)^2)) ≤ Real.exp 1 := by
    apply (Real.prod_one_add_le_exp_sum _ (fun p => by positivity : ∀ p : ℕ, 0 ≤ (Y:ℝ)/(p:ℝ)^2)).trans
    apply Real.exp_le_exp.mpr
    have hUY : U ⊆ Ioc Y y := fun p hp => mem_Ioc.mpr
      ⟨(hu _ hp).2,(mem_Ioc.mp (mem_filter.mp (hu _ hp).1).1).2⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hUY (fun p _ _ => by positivity : ∀ p ∈ Ioc Y y, p ∉ U → 0 ≤ (Y:ℝ)/(p:ℝ)^2)
    apply hle.trans
    simp_rw [div_eq_mul_one_div (Y:ℝ)]
    rw [← mul_sum]
    have hn : (0:ℝ) < Y := by exact_mod_cast hY
    calc _ ≤ (Y:ℝ) * (1/Y - 1/y) := mul_le_mul_of_nonneg_left (reciprocal_square_tail hY hy) hn.le
         _ ≤ (Y:ℝ) * (1/Y) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hn.le
         _ = 1 := by field_simp
  change (∏ p : ↥P, factor p.val) ≤ _
  rw [Finset.prod_coe_sort, ← prod_sdiff hsub]
  calc _ ≤ (∏ p ∈ U, factor p) * 1 := by
         apply mul_le_mul_of_nonneg_left (prod_le_one₀ (fun p _ => hpos p) hsmall)
         exact prod_nonneg (fun p _ => hpos p)
       _ ≤ ∏ p ∈ U, (ρ p)^(t^2) * (1 + (Y:ℝ)/(p:ℝ)^2) := by
         rw [mul_one]
         apply prod_le_prod₀ (fun p _ => hpos p)
         intro p hp
         let _ : NeZero p := ⟨(mem_filter.mp (hu _ hp).1).2.ne_zero⟩
         simpa [factor,ρ,Y] using local_sieve_factor p t ht (hu _ hp).2
       _ = (density y / density Y)^(t^2) * (∏ p ∈ U, (1 + (Y:ℝ)/(p:ℝ)^2)) := by
         rw [prod_mul_distrib, prod_pow, hden]
       _ ≤ _ := mul_le_mul_of_nonneg_left hcor (pow_nonneg
         (hden ▸ prod_nonneg (fun p hp => (hρ p (hu p hp).1).le)) _)

noncomputable def maskCount (y : ℕ) (s d : Finset ℕ) : ℝ :=
  ∑ n ∈ s, ∑ m ∈ d, wheelMask y ((n : ZMod (wheel y))-m)

private theorem mask_count_bound {N y t : ℕ} (ht : 1 ≤ t) (hy : 4*t^4 ≤ y)
    (s d : Finset ℕ) (hs : s ⊆ range (N+1)) (hd : d ⊆ range (N+1))
    (hs' : s.Nonempty) (hd' : d.Nonempty)
    (hb : ∀ u ∈ ({s,d} : Finset (Finset ℕ)),
      (((N/wheel y + 1)*wheel y : ℕ):ℝ)/u.card ≤ Real.exp (4*t)) :
    maskCount y s d ≤ (Real.exp 9 * (density y / density (4*t^4))) * s.card * d.card := by
  classical
  let A := mean fun n : ↥s => mean (fun m : ↥d => wheelMask y ((n.val:ZMod (wheel y))-m.val))
  let H : ℝ := ((N/wheel y + 1)*wheel y : ℕ)
  let ρ := density y / density (4*t^4)
  have rho_pos (x : ℕ) : 0 < density x := prod_pos (fun p hp => by
    have hp' : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp'))
  have hρ : 0 ≤ ρ := (div_pos (rho_pos _) (rho_pos _)).le
  have hp : A^(t*t) ≤ ((H/s.card)*(H/d.card))^t *
      ((ρ^(t^2)) * Real.exp 1) :=
    (mask_moment ht s d hs hd hs' hd').trans (mul_le_mul_of_nonneg_left (local_product ht hy) (by positivity))
  have hpre : ((H/s.card)*(H/d.card))^t ≤ (Real.exp 8)^(t*t) := by
    calc _ ≤ (Real.exp (4*t)*Real.exp (4*t))^t := by
           apply pow_le_pow_left₀ (by dsimp [H]; positivity)
           exact mul_le_mul (hb s (by simp)) (hb d (by simp)) (by dsimp [H]; positivity) (Real.exp_pos _).le
         _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hex : Real.exp 1 ≤ Real.exp 1 ^(t*t) :=
    le_self_pow₀ (Real.one_le_exp (by norm_num)) (by positivity)
  have hle : A ≤ Real.exp 9 * ρ := by
    apply le_of_pow_le_pow_left₀ (by positivity : t*t ≠ 0) (mul_nonneg (Real.exp_pos _).le hρ)
    apply hp.trans
    calc _ ≤ (Real.exp 8)^(t*t) * (ρ^(t^2)*Real.exp 1^(t*t)) := by gcongr
         _ = _ := by
           rw [sq, ← mul_pow, ← mul_pow]
           congr 1
           rw [mul_left_comm, ← Real.exp_add]
           norm_num [mul_comm]
  have hcard : A = maskCount y s d / d.card / s.card := by
    simp only [A, mean, Fintype.card_coe, maskCount, ← Finset.sum_div]
    apply congrArg (fun z : ℝ => z / d.card / s.card)
    calc _ = ∑ n ∈ s, ∑ m : ↥d, wheelMask y ((n : ZMod (wheel y))-m.val) :=
             Finset.sum_coe_sort (s := s) (f := fun n => ∑ m : ↥d, wheelMask y ((n:ZMod (wheel y))-m.val))
         _ = _ := sum_congr rfl (fun n _ => Finset.sum_coe_sort (s := d) (f := fun m => wheelMask y ((n:ZMod (wheel y))-m)))
  rw [hcard] at hle
  exact (div_le_iff₀ (by exact_mod_cast hd'.card_pos)).mp
    ((div_le_iff₀ (by exact_mod_cast hs'.card_pos)).mp hle)

private theorem wheelMask_prime {h y : ℕ} (hp : h.Prime) (hy : y < h) :
    wheelMask y (h : ZMod (wheel y)) = 1 := by
  classical
  apply prod_eq_one
  intro p _
  have hne : ¬p.val ∣ h := fun hd => (by
    have h₁ := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp p.property).2 hp).mp hd
    have h₂ := (mem_Ioc.mp (mem_filter.mp p.property).1).2
    omega)
  simp only [map_natCast, ZMod.natCast_eq_zero_iff, ite_eq_right hne]

open PrimeLocalCompatibleColors in
private theorem incidence_weight {R y z : ℕ} (hR : 1 ≤ R) (hy : y ≤ R) (v : ℤ)
    (hv : ∀ q ∈ SF (wheel z) (R^2), (wheel z : ZMod q)*(v : ZMod q) = 1)
    (s d : Finset ℕ) :
    ((incidences s d : ℕ):ℝ) * G (wheel z) R ≤
      s.card * (R:ℝ) * G (wheel z) R +
      ∑ n ∈ s, ∑ m ∈ d, wheelMask y ((n:ZMod (wheel y))-m) * sieveBeta (wheel z) 1 R (v*((n:ℤ)-m-1)) := by
  classical
  let weight := fun n m : ℕ => wheelMask y ((n:ZMod (wheel y))-m) * sieveBeta (wheel z) 1 R (v*((n:ℤ)-m-1))
  have hG := (show (0:ℝ) ≤ 1 by norm_num).trans (one_le_G (d := wheel z) hR)
  have hpos (n m : ℕ) : 0 ≤ weight n m := mul_nonneg (wheelMask_bounds _ _).1 (sieveBeta_nonneg ..)
  have hn (n : ℕ) : ((neighbors n d).card : ℝ) * G (wheel z) R ≤
      (R:ℝ) * G (wheel z) R + ∑ m ∈ d, weight n m := by
    let a := (neighbors n d).filter (fun m => n-m ≤ R)
    let b := neighbors n d \ a
    have ha : a.card ≤ R := by
      have hh : a.card ≤ (Icc 1 R).card := card_le_card_of_injOn (fun m => n-m)
        (fun m hm => mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).2.2.1.pos,(mem_filter.mp hm).2⟩)
        (fun m hm k hk heq => by
          have := (mem_filter.mp (mem_filter.mp hm).1).2.2.2
          have := (mem_filter.mp (mem_filter.mp hk).1).2.2.2
          dsimp at heq
          omega)
      simpa using hh
    have hb (m : ℕ) (hm : m ∈ b) : weight n m = G (wheel z) R := by
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hm
      have hgt : R < n-m := lt_of_not_ge (fun hh => h₂ (mem_filter.mpr ⟨h₁,hh⟩))
      have hpr := (mem_filter.mp h₁).2.2.1
      have hle := (mem_filter.mp h₁).2.2.2
      unfold weight
      rw [← Nat.cast_sub hle, ← Nat.cast_sub hle, wheelMask_prime hpr (hy.trans_lt hgt),
        one_mul, affine_beta_large_prime hR hv hpr hgt]
    have hc : b.card + a.card = (neighbors n d).card := card_sdiff_add_card_eq_card (filter_subset _ _)
    rw [← hc, Nat.cast_add, add_mul, add_comm]
    apply add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hG)
    calc (b.card:ℝ) * G (wheel z) R = ∑ _ ∈ b, G (wheel z) R := by simp
         _ = ∑ m ∈ b, weight n m := sum_congr rfl (fun m hm => (hb m hm).symm)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun m hm => (mem_filter.mp (mem_sdiff.mp hm).1).1)
           (fun m _ _ => hpos n m)
  unfold incidences
  push_cast
  rw [sum_mul]
  apply (sum_le_sum (fun n _ => hn n)).trans_eq
  simp [weight, sum_add_distrib, mul_assoc]

private structure Parameters (X : ℕ) where
  y : ℕ
  z : ℕ
  R : ℕ
  t : ℕ
  ht : 1 ≤ t
  hy : 4*t^4 ≤ y
  hyz : y ≤ z
  hyR : y ≤ R
  log_y : Real.log (Real.log X) / 2 ≤ Real.log y
  log_z : Real.log z ≤ 11 * Real.log (Real.log X)
  log_t : Real.log (4*t^4 : ℕ) ≤ 6 * Real.log (Real.log (Real.log X))
  log_R : Real.log X / 20 ≤ Real.log R
  wheel_le : wheel y ≤ X
  Q_le : ((wheel y * R^2 : ℕ):ℝ)^2 ≤ X
  R_le : (R:ℝ) ≤ X / (Real.log X)^3
  coef_le : (z:ℝ)^(-(4/5:ℝ)) ≤ 1/(Real.log X)^3
  exp_t : 3*(Real.log X)^3 ≤ Real.exp (4*t)

open Filter in
private theorem poly_exp_eventually (C : ℝ) (hC : 0 < C) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, C*x^n ≤ Real.exp (b*x) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop n hb).bound (show 0 < 1/C by positivity)
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with x hx hx₀
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx₀ _),abs_of_pos (Real.exp_pos _)] at hx
  simpa [hC.ne',mul_assoc] using mul_le_mul_of_nonneg_left hx hC.le

open Filter Real in
private theorem parameters_eventually :
    ∀ᶠ X : ℕ in atTop, Nonempty (Parameters X) ∧ 1 ≤ log (log (log (X:ℝ))) ∧ 100 ≤ log (log (X:ℝ)) ∧ 2 ≤ (X:ℝ) := by
  have hx := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := tendsto_log_atTop.comp hx
  have h₂ := tendsto_log_atTop.comp h₁
  have h₃ := tendsto_log_atTop.comp h₂
  filter_upwards [hx.eventually_ge_atTop 2,h₁.eventually_ge_atTop 200,h₂.eventually_ge_atTop 100,
    h₃.eventually_ge_atTop 1,h₂.eventually (poly_exp_eventually 6400 (by norm_num) 4 (b := 1) (by norm_num)),
    h₁.eventually (poly_exp_eventually 2 (by norm_num) 3 (b := 1/2) (by norm_num))] with X hx' hl' hb' ha' hb₄ hl₃
  let L := log (X:ℝ)
  let B := log L
  let A := log B
  change 2 ≤ (X:ℝ) at hx'
  change 200 ≤ L at hl'
  change 100 ≤ B at hb'
  change 1 ≤ A at ha'
  change 6400*B^4 ≤ exp (1*B) at hb₄
  change 2*L^3 ≤ exp ((1/2)*L) at hl₃
  have hX0 : (0:ℝ) < X := by linarith
  have hL0 : 0 < L := by linarith
  have hB0 : 0 < B := by linarith
  have heL : exp L = X := exp_log hX0
  have heB : exp B = L := exp_log hL0
  have heA : exp A = B := exp_log hB0
  rw [one_mul,heB] at hb₄
  let t := ⌈B⌉₊
  let y := ⌈L/100⌉₊
  let z := ⌈exp (10*B)⌉₊
  let R := ⌈exp (L/20)⌉₊
  have ceil_bounds (u : ℝ) (hu : 1 ≤ u) : u ≤ (⌈u⌉₊:ℝ) ∧ (⌈u⌉₊:ℝ) ≤ 2*u :=
    ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith : 0 ≤ u)).le.trans (by linarith)⟩
  obtain ⟨ht₁,ht₂⟩ := ceil_bounds B (by linarith)
  obtain ⟨hy₁,hy₂⟩ := ceil_bounds (L/100) (by linarith)
  obtain ⟨hz₁,hz₂⟩ := ceil_bounds (exp (10*B)) (one_le_exp (by linarith))
  obtain ⟨hR₁,hR₂⟩ := ceil_bounds (exp (L/20)) (one_le_exp (by linarith))
  change B ≤ (t:ℝ) at ht₁
  change (t:ℝ) ≤ 2*B at ht₂
  change L/100 ≤ (y:ℝ) at hy₁
  change (y:ℝ) ≤ 2*(L/100) at hy₂
  change exp (10*B) ≤ (z:ℝ) at hz₁
  change (z:ℝ) ≤ 2*exp (10*B) at hz₂
  change exp (L/20) ≤ (R:ℝ) at hR₁
  change (R:ℝ) ≤ 2*exp (L/20) at hR₂
  have hY (k : ℕ) : (t:ℝ)^k ≤ (2*B)^k := pow_le_pow_left₀ (by positivity) ht₂ k
  have hlog4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hW : (wheel y : ℝ) ≤ exp (L/10) := by
    have hpr : (wheel y : ℝ) ≤ 4^y := by exact_mod_cast (wheel_eq y ▸ primorial_le_four_pow y)
    apply hpr.trans
    rw [← exp_log (by norm_num : (0:ℝ)<4), ← exp_nat_mul]
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg (α := ℝ) y)]
  have hRup : (R:ℝ) ≤ exp (L/10) := by
    apply hR₂.trans
    have h2 : 2 ≤ exp (L/20) := by linarith [add_one_le_exp (L/20)]
    calc 2*exp (L/20) ≤ exp (L/20)*exp (L/20) := by gcongr
         _ = _ := by rw [← exp_add]; congr 1; ring
  refine ⟨⟨⟨y,z,R,t,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩,ha',hb',hx'⟩
  · exact_mod_cast (show (1:ℝ) ≤ t by linarith)
  · exact_mod_cast (show 4*(t:ℝ)^4 ≤ y by nlinarith [hY 4])
  · have := exp_le_exp.mpr (show B ≤ 10*B by linarith)
    rw [heB] at this
    exact_mod_cast (show (y:ℝ) ≤ z by linarith)
  · exact_mod_cast (show (y:ℝ) ≤ R by linarith [add_one_le_exp (L/20)])
  · have h100 : (100:ℝ) ≤ exp (B/2) := by
      have hh := add_one_le_exp (B/2)
      have hh' := exp_le_exp.mpr (show (5:ℝ) ≤ B/4 by linarith)
      have hten : (10:ℝ) ≤ exp (B/4) := by linarith [add_one_le_exp (B/4)]
      have he : exp (B/4)*exp (B/4) = exp (B/2) := by rw [← exp_add]; congr 1; ring
      nlinarith [sq_nonneg (exp (B/4)-10)]
    have hsq : exp (B/2)*exp (B/2) = L := by rw [← exp_add,show B/2+B/2=B by ring,heB]
    have hle := mul_le_mul_of_nonneg_right h100 (exp_pos (B/2)).le
    refine (le_log_iff_exp_le (by linarith : (0:ℝ)<y)).mpr ?_
    linarith
  · apply (log_le_iff_le_exp (lt_of_lt_of_le (exp_pos _) hz₁)).mpr
    calc (z:ℝ) ≤ 2*exp (10*B) := hz₂
         _ ≤ exp B*exp (10*B) := by rw [heB]; gcongr; linarith
         _ = exp (11*B) := by rw [← exp_add]; congr 1; ring
  · have htpos : 0 < (t:ℝ) := by linarith
    apply (log_le_iff_le_exp (by positivity : (0:ℝ) < (4*t^4:ℕ))).mpr
    rw [show 6*A = (6:ℕ)*A by norm_num,exp_nat_mul,heA]
    push_cast
    have hB₂ : 64 ≤ B^2 := by nlinarith [sq_nonneg (B-8)]
    nlinarith [mul_le_mul_of_nonneg_right hB₂ (pow_nonneg hB0.le 4), hY 4]
  · exact (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) hR₁)).mpr hR₁
  · exact_mod_cast hW.trans ((exp_le_exp.mpr (by linarith : L/10 ≤ L)).trans_eq heL)
  · push_cast
    calc _ ≤ (exp (L/10) * exp (L/10)^2)^2 := by gcongr
         _ = exp ((L/10 + 2*(L/10))*2) := by rw [sq (exp _), ← exp_add, ← exp_add, sq, ← exp_add]; congr 1; ring
         _ ≤ (X:ℝ) := (exp_le_exp.mpr (by linarith)).trans_eq heL
  · apply (le_div_iff₀ (pow_pos hL0 3)).mpr
    calc (R:ℝ)*L^3 ≤ exp (L/10)*exp ((1/2)*L) := by
           apply mul_le_mul hRup (by linarith [pow_nonneg hL0.le 3]) (by positivity) (exp_pos _).le
         _ ≤ exp L := by rw [← exp_add]; apply exp_le_exp.mpr; linarith
         _ = _ := heL
  · calc (z:ℝ)^(-(4/5:ℝ)) ≤ exp (10*B)^(-(4/5:ℝ)) :=
           rpow_le_rpow_of_nonpos (exp_pos _) hz₁ (by norm_num)
         _ = exp (-8*B) := by rw [← exp_mul]; congr 1; ring
         _ ≤ exp (-(3*B)) := exp_le_exp.mpr (by linarith)
         _ = 1/L^3 := by rw [exp_neg,show 3*B=(3:ℕ)*B by norm_num,exp_nat_mul,heB,one_div]
  · calc 3*L^3 ≤ L*L^3 := by gcongr; linarith
         _ = exp (4*B) := by rw [show 4*B=(4:ℕ)*B by norm_num,exp_nat_mul,heB]; ring
         _ ≤ exp (4*(t:ℝ)) := exp_le_exp.mpr (by linarith)

private lemma covered_card {n : ℕ} {d : Finset ℕ}
    (h : ∀ e, Allowed n e → ¬ Disjoint (ends e) d) : (good n).card ≤ (neighbors n d).card := by
  classical
  let f := fun p => if p ∈ d then p else n - p
  have facts (p : ℕ) (hp : p ∈ good n) :
      p ≤ n ∧ p.Prime ∧ (n-p).Prime ∧ p < n-p := by
    obtain ⟨hr, ha⟩ := mem_filter.mp hp
    exact ⟨by simpa [Nat.lt_succ_iff] using mem_range.mp hr, ha⟩
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    obtain ⟨hle, hp₁, hp₂, hlt⟩ := facts p hp
    by_cases hpd : p ∈ d
    · simp [f, hpd, neighbors, hp₁, hp₂, hle]
    · have hnd : n - p ∈ d := by
        by_contra hnd
        apply h (p, n-p) ⟨hp₁, hp₂, hlt, by dsimp; omega⟩
        exact disjoint_left.mpr (by simp [ends, hpd, hnd])
      have heq : n - (n - p) = p := by omega
      simp [f, hpd, neighbors, hnd, hp₁, hp₂, heq]
  · intro a ha b hb hab
    have h₁ := facts a ha
    have h₂ := facts b hb
    dsimp only [f] at hab
    split_ifs at hab <;> omega

theorem packing_of_incidence_lt {s : Finset ℕ}
    (hh : ∀ u ⊆ s, u.Nonempty → ∀ d : Finset ℕ, d.card ≤ 4 * (u.card - 1) →
      incidences u d < ∑ n ∈ u, (good n).card) : ∃ F, Packing Allowed s F := by
  apply packing_of_escapes
  intro u hu hne d hd
  by_contra! h
  exact (hh u hu hne d hd).not_ge (sum_le_sum fun i hi => covered_card (h i hi))

-- 每个已用端点在同一个偶数的候选表里最多挡住一对。
theorem packing_of_many_choices {s : Finset ℕ}
    (h : ∀ n ∈ s, 2 * (s.card - 1) < (good n).card) : ∃ F, Packing Allowed s F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => (0, 0), by simp [Packing]⟩
  | @insert i s hi ih =>
    have hc := card_insert_of_notMem hi
    obtain ⟨F, hF⟩ := ih (by
      intro n hn
      have := h n (mem_insert_of_mem hn)
      omega)
    let d := s.biUnion (fun n => ends (F n))
    have hd : d.card ≤ 2 * s.card := by
      calc _ ≤ ∑ n ∈ s, (ends (F n)).card := card_biUnion_le
           _ ≤ ∑ _n ∈ s, 2 := sum_le_sum (fun n _ => card_ends (F n))
           _ = _ := by simp [Nat.mul_comm]
    have hex : ∃ e, Allowed i e ∧ Disjoint (ends e) d := by
      by_contra! hh
      have h₁ := covered_card hh
      have h₂ : (neighbors i d).card ≤ d.card := card_filter_le _ _
      have h₃ := h i (mem_insert_self i s)
      omega
    obtain ⟨e, he, hed⟩ := hex
    exact ⟨_, extend hF he (fun n hn =>
      hed.mono_right (fun x hx => mem_biUnion.mpr ⟨n, hn, hx⟩))⟩

-- 主项随子集大小的平方增长，余项在除以子集大小后仍可由题设的表示数吸收。
def RectangularBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X ≥ N, ∀ u d : Finset ℕ,
    u ⊆ Icc X (2 * X) → d ⊆ range (2 * X + 1) → d.card ≤ 4 * u.card →
    (incidences u d : ℝ) ≤ K * (u.card : ℝ) *
      ((u.card : ℝ) * Real.log (Real.log (Real.log (X : ℝ))) / Real.log (X : ℝ) +
        (X : ℝ) / (Real.log (X : ℝ)) ^ 3)

private theorem incidence_trivial (s d : Finset ℕ) : incidences s d ≤ s.card*d.card := by
  unfold incidences
  simpa using sum_le_sum (s := s) (fun n _ => card_le_card (filter_subset _ d) :
    ∀ n ∈ s, (neighbors n d).card ≤ d.card)

open PrimeLocalCompatibleColors Filter Real in
theorem rectangular_bound : RectangularBound := by
  classical
  obtain ⟨C,hC,herr⟩ := weighted_mask_error
  obtain ⟨c,M,hc,hM,hρ⟩ := density_comparable
  let H := exp 9 * (12*M/c)
  let K₁ := 4*H*(440/c)
  let K := 5 + K₁ + 8*C
  have hH : 0 < H := by dsimp [H]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp parameters_eventually
  refine ⟨K,by dsimp [K]; positivity,N,?_⟩
  intro X hX s d hs hd hcard
  obtain ⟨⟨p⟩,hA,hBlarge,hX₂⟩ := hN X hX
  let L := log (X:ℝ)
  let B := log L
  let A := log B
  let k : ℝ := s.card
  let l : ℝ := d.card
  let G₀ := G (wheel p.z) p.R
  have hx : (0:ℝ) < X := by linarith
  have hL : 0 < L := log_pos (by linarith)
  have hB : 0 < B := by change 100 ≤ B at hBlarge; linarith
  change 1 ≤ A at hA
  have hA₀ : 0 ≤ A := by linarith
  have hk₀ : 0 ≤ k := Nat.cast_nonneg _
  have hl₀ : 0 ≤ l := Nat.cast_nonneg _
  have hlk : l ≤ 4*k := by dsimp [l,k]; exact_mod_cast hcard
  let U := (X:ℝ)/L^3
  let V := k*A/L
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  change (incidences s d:ℝ) ≤ K*k*(V+U)
  have hsmall (hh : l ≤ 4*U) : (incidences s d:ℝ) ≤ K*k*(V+U) := by
    have hi : (incidences s d:ℝ) ≤ k*l := by dsimp [l,k]; exact_mod_cast incidence_trivial s d
    calc _ ≤ k*(4*U) := hi.trans (mul_le_mul_of_nonneg_left hh hk₀)
         _ = 4*k*U := by ring
         _ ≤ K*k*(V+U) := by
           apply mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith : (4:ℝ)≤K) hk₀)
             (by linarith) hU.le (by dsimp [K]; positivity)
  by_cases hk : k ≤ U
  · exact hsmall (hlk.trans (by linarith))
  by_cases hl : l ≤ U
  · exact hsmall (by linarith)
  have hkpos : 0 < k := hU.trans (lt_of_not_ge hk)
  have hlpos : 0 < l := hU.trans (lt_of_not_ge hl)
  have ht := p.ht
  have hY : 2 ≤ 4*p.t^4 := by nlinarith [Nat.one_le_pow 4 p.t (by omega)]
  have hy₂ := hY.trans p.hy
  have hz₂ := hy₂.trans p.hyz
  have hR := (show 1 ≤ p.y by omega).trans p.hyR
  have hG := one_le_G (d := wheel p.z) hR
  have hgyz : 0 < log p.z := log_pos (by exact_mod_cast hz₂)
  have hgy : 0 < log p.y := log_pos (by exact_mod_cast hy₂)
  have hgY : 0 < log (4*p.t^4:ℕ) := log_pos (by exact_mod_cast hY)
  have hGlo : c*L/(440*B) ≤ G₀ := by
    have hz := p.log_z
    have hRlog := p.log_R
    change log (p.z:ℝ) ≤ 11*B at hz
    change L/20 ≤ log (p.R:ℝ) at hRlog
    calc _ = (c/(11*B))*(L/20/2) := by ring
         _ ≤ (c/log p.z)*(log p.R/2) := by
           apply mul_le_mul (div_le_div_of_nonneg_left hc.le hgyz hz) (by linarith)
             (by positivity) (by positivity)
         _ ≤ density p.z*(log p.R/2) := by gcongr; exact (hρ _ hz₂).1
         _ ≤ _ := sieve_mass_lower hR
  have hρY := (hρ _ hY).1
  have hρy := (hρ _ hy₂).2
  have hdpos : 0 < density (4*p.t^4) := lt_of_lt_of_le (by positivity) hρY
  have hratio : exp 9*(density p.y/density (4*p.t^4)) ≤ H*A/B := by
    have hylog : B/2 ≤ log p.y := p.log_y
    have htlog : log (4*p.t^4:ℕ) ≤ 6*A := p.log_t
    calc _ ≤ exp 9*((M/(B/2))/(c/log (4*p.t^4:ℕ))) := by
           apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
           apply div_le_div₀ _ _ _ _
           · positivity
           · exact hρy.trans (div_le_div_of_nonneg_left hM.le (by positivity) hylog)
           · positivity
           · exact hρY
         _ = (exp 9 * (2*M/c)) * log (4*p.t^4:ℕ) / B := by field_simp
         _ ≤ (exp 9 * (2*M/c)) * (6*A) / B := by gcongr
         _ = _ := by dsimp [H]; ring
  have hsr : s ⊆ range (2*X+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hs hn)).2)
  have hb (u : Finset ℕ) (hu : u ∈ ({s,d} : Finset (Finset ℕ))) :
      ((((2*X)/wheel p.y+1)*wheel p.y:ℕ):ℝ)/u.card ≤ exp (4*p.t) := by
    have hu' : U < (u.card:ℝ) := by
      rcases (by simpa using hu : u=s ∨ u=d) with he | he
      · rw [he]; exact lt_of_not_ge hk
      · rw [he]; exact lt_of_not_ge hl
    have htop : ((2*X)/wheel p.y+1)*wheel p.y ≤ 3*X := by
      rw [Nat.add_mul,one_mul]
      have h := Nat.div_mul_le_self (2*X) (wheel p.y)
      have := p.wheel_le
      omega
    apply le_trans _ p.exp_t
    apply (div_le_iff₀ (hU.trans hu')).mpr
    have hXcard := (div_lt_iff₀ (pow_pos hL 3)).mp hu'
    have top : ((((2*X)/wheel p.y+1)*wheel p.y:ℕ):ℝ) ≤ 3*(X:ℝ) := by exact_mod_cast htop
    nlinarith only [top,hXcard]
  have hmask := mask_count_bound ht p.hy s d hsr hd
    (Finset.card_pos.mp (by dsimp [k] at hkpos; exact_mod_cast hkpos))
    (Finset.card_pos.mp (by dsimp [l] at hlpos; exact_mod_cast hlpos)) hb
  have hmain : maskCount p.y s d ≤ (K₁*k*V)*G₀ := by
    calc _ ≤ (H*A/B)*k*(4*k) := hmask.trans (mul_le_mul
           (mul_le_mul_of_nonneg_right hratio hk₀) hlk hl₀ (by positivity))
         _ = (K₁*k*V)*(c*L/(440*B)) := by dsimp [K₁,V]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hGlo (by positivity)
  obtain ⟨v,hv⟩ := common_inverse (wheel p.z) p.R
  have hweight := incidence_weight hR p.hyR v hv s d
  have hw := herr hR (by omega : 1 ≤ p.z) (by rw [wheel_eq]; exact primorial_pos p.y)
    (by rw [wheel_eq,wheel_eq]; exact primorial_dvd_primorial p.hyz) hv
    (wheelMask p.y) (wheelMask_bounds _) s d hsr hd
  let Z : ℝ := ∑ n ∈ s, ∑ m ∈ d, wheelMask p.y ((n:ZMod (wheel p.y))-m) *
    sieveBeta (wheel p.z) 1 p.R (v*((n:ℤ)-m-1))
  have he : ((Z-maskCount p.y s d:ℝ):ℂ) =
      ∑ n ∈ s, ∑ m ∈ d, (wheelMask p.y ((n:ZMod (wheel p.y))-m) : ℂ) *
        ((sieveBeta (wheel p.z) 1 p.R (v*((n:ℤ)-m-1)) : ℂ)-1) := by
    dsimp [Z,maskCount]
    push_cast
    simp only [← sum_sub_distrib, mul_sub, mul_one]
  rw [← he, Complex.norm_real, Real.norm_eq_abs] at hw
  have hQ : max (1:ℝ) (2/(1/((wheel p.y*p.R^2:ℕ):ℝ)^2)) ≤ 2*(X:ℝ) := by
    simp only [one_div, div_inv_eq_mul]
    exact max_le (by linarith) (mul_le_mul_of_nonneg_left p.Q_le (by norm_num))
  have hsqrt : sqrt k * sqrt l ≤ 2*k := by
    calc _ ≤ sqrt k * sqrt (4*k) := by gcongr
         _ = _ := by rw [sqrt_mul (by norm_num : (0:ℝ)≤4),show sqrt 4 = 2 by norm_num,← mul_assoc,mul_comm (sqrt k) 2,mul_assoc,mul_self_sqrt hk₀]
  have herror : Z - maskCount p.y s d ≤ 8*C*k*U := by
    apply (le_abs_self _).trans (hw.trans _)
    push_cast at hQ ⊢
    calc _ ≤ (C*(1/L^3))*((2*(X:ℝ)) + (2*(X:ℝ))) * (2*k) := by
           rw [mul_assoc (_ * _)]
           apply mul_le_mul _ hsqrt (by positivity) (by positivity)
           exact mul_le_mul (mul_le_mul_of_nonneg_left p.coef_le hC.le) (by linarith only [hQ])
             (by positivity) (by positivity)
         _ = _ := by dsimp [U]; ring
  have hlow : (incidences s d:ℝ) ≤ k*U + K₁*k*V + 8*C*k*U := by
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one hG)
    change (incidences s d:ℝ)*G₀ ≤ k*p.R*G₀+Z at hweight
    have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.R_le hk₀) (zero_le_one.trans hG)
    have he' := mul_le_mul_of_nonneg_left hG (show 0 ≤ 8*C*k*U by positivity)
    linarith only [hweight,hr,herror,hmain,he']
  apply hlow.trans
  have h₁ : K₁ ≤ K := by dsimp [K]; linarith
  have h₂ : 1+8*C ≤ K := by dsimp [K]; linarith
  calc _ = K₁*k*V+(1+8*C)*k*U := by ring
       _ ≤ K*k*V+K*k*U := by gcongr
       _ = _ := by ring

theorem packing_at_scale {K c₀ : ℝ} {X : ℕ} {s : Finset ℕ}
    (hK : 0 < K) (hc₀ : 0 < c₀) (hX : 0 < (X : ℝ))
    (hL : 4 * K / c₀ < Real.log (X : ℝ))
    (h₃ : 0 < Real.log (Real.log (Real.log (X : ℝ))))
    (hs : s ⊆ Icc X (2 * X))
    (hreps : ∀ n ∈ s, c₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ ((good n).card : ℝ))
    (hsize : (s.card : ℝ) ≤ (c₀ / (4*K)) * (X : ℝ) /
      (Real.log (X : ℝ) * Real.log (Real.log (Real.log (X : ℝ)))))
    (hrect : ∀ u d : Finset ℕ, u ⊆ Icc X (2 * X) → d ⊆ range (2 * X + 1) →
      d.card ≤ 4 * u.card → (incidences u d : ℝ) ≤ K * (u.card : ℝ) *
        ((u.card : ℝ) * Real.log (Real.log (Real.log (X : ℝ))) / Real.log (X : ℝ) +
          (X : ℝ) / (Real.log (X : ℝ)) ^ 3)) : ∃ F, Packing Allowed s F := by
  classical
  apply packing_of_incidence_lt
  intro u hu hne d hd
  let d' := d ∩ range (2 * X + 1)
  have hcount : incidences u d = incidences u d' := by
    apply sum_congr rfl
    intro n hn
    have hnX := (mem_Icc.mp (hs (hu hn))).2
    congr 1
    ext p
    simp only [neighbors, d', mem_filter, mem_inter, mem_range]
    constructor
    · rintro ⟨hpd, hp, hq, hpn⟩
      exact ⟨⟨hpd, by omega⟩, hp, hq, hpn⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  have hd' : d'.card ≤ 4 * u.card :=
    (card_le_card (show d' ⊆ d from inter_subset_left)).trans (by omega)
  have hupper := hrect u d' (hu.trans hs) (inter_subset_right) hd'
  rw [← hcount] at hupper
  let L := Real.log (X : ℝ)
  let t := Real.log (Real.log L)
  have hLpos : 0 < L := (show 0 < 4*K/c₀ by positivity).trans hL
  have hupos : (0 : ℝ) < u.card := by exact_mod_cast card_pos.mpr hne
  have hus : (u.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hu
  have hum : (u.card : ℝ) * (L * t) ≤ c₀ / (4*K) * X :=
    (le_div_iff₀ (mul_pos hLpos h₃)).mp (hus.trans hsize)
  have h₁ : K * ((u.card : ℝ) * t / L) ≤ c₀ * X / (4 * L^2) := by
    have haux := mul_le_mul_of_nonneg_left hum (show 0 ≤ 4*K by positivity)
    field_simp [ne_of_gt hK, ne_of_gt hLpos] at haux ⊢
    nlinarith
  have h₂ : K * ((X : ℝ) / L^3) < c₀ * X / (4 * L^2) := by
    have haux := (div_lt_iff₀ hc₀).mp hL
    change 4 * K < L * c₀ at haux
    field_simp [ne_of_gt hLpos]
    nlinarith [mul_pos (by linarith : 0 < L*c₀-4*K) hX,
      mul_pos (by positivity : 0 < (X : ℝ)*L^2) (by linarith : 0 < L*c₀-4*K)]
  have hsav : K * ((u.card : ℝ) * t / L + (X : ℝ) / L^3) < c₀ * X / L^2 := by
    rw [mul_add]
    linarith [add_lt_add_of_le_of_lt h₁ h₂, show 0 < c₀ * (X : ℝ) / L^2 by positivity,
      show c₀ * (X : ℝ) / (4 * L^2) = (c₀ * X / L^2) / 4 by ring]
  have hlow : (u.card : ℝ) * (c₀ * X / L^2) ≤ ∑ n ∈ u, ((good n).card : ℝ) := by
    simpa using sum_le_sum (fun n (hn : n ∈ u) => hreps n (hu hn))
  have hlt := mul_lt_mul_of_pos_left hsav hupos
  change (incidences u d : ℝ) ≤ K * (u.card : ℝ) * _ at hupper
  rw [mul_comm K, mul_assoc] at hupper
  exact_mod_cast (hupper.trans_lt hlt).trans_le hlow

theorem packing_of_rectangularBound (hrect : RectangularBound) : (
by
  classical
  exact
    let good : ℕ → Finset ℕ := fun n =>
      (Finset.range (n + 1)).filter (fun p =>
        p.Prime ∧ (n - p).Prime ∧ p < n - p)
    ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ S : Finset ℕ,
        S ⊆ (Finset.Icc X (2 * X)).filter (fun n => Even n) →
        (∀ n ∈ S, c₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ ((good n).card : ℝ)) →
        (S.card : ℝ) ≤ c * (X : ℝ) /
          (Real.log (X : ℝ) * Real.log (Real.log (Real.log (X : ℝ)))) →
        ∃ F : ℕ → ℕ × ℕ,
          (∀ n ∈ S, (F n).1.Prime ∧ (F n).2.Prime ∧ (F n).1 < (F n).2 ∧
            (F n).1 + (F n).2 = n) ∧
          (∀ m ∈ S, ∀ n ∈ S, m ≠ n →
            Disjoint ({(F m).1, (F m).2} : Finset ℕ) ({(F n).1, (F n).2} : Finset ℕ))) := by
  classical
  dsimp only
  intro c₀ hc₀
  obtain ⟨K, hK, N, hrect⟩ := hrect
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog₃ := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hlog)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlog.eventually_gt_atTop (4*K/c₀))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlog₃.eventually_gt_atTop 0)
  refine ⟨c₀/(4*K), by positivity, max (max 16 N) (max N₁ N₂), by omega, ?_⟩
  intro X hX s hs hr hk
  exact packing_at_scale hK hc₀ (by exact_mod_cast (show 0 < X by omega))
    (hN₁ X (by omega)) (hN₂ X (by omega)) (hs.trans (filter_subset _ _))
    hr hk (hrect X (by omega))

end RainbowPacking

theorem Conjectures.Goldbach.RainbowNearPrimeCapacityPacking :
by
  classical
  exact
    let good : ℕ → Finset ℕ := fun n =>
      (Finset.range (n + 1)).filter (fun p =>
        p.Prime ∧ (n - p).Prime ∧ p < n - p)
    ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ S : Finset ℕ,
        S ⊆ (Finset.Icc X (2 * X)).filter (fun n => Even n) →
        (∀ n ∈ S, c₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ ((good n).card : ℝ)) →
        (S.card : ℝ) ≤ c * (X : ℝ) /
          (Real.log (X : ℝ) * Real.log (Real.log (Real.log (X : ℝ)))) →
        ∃ F : ℕ → ℕ × ℕ,
          (∀ n ∈ S, (F n).1.Prime ∧ (F n).2.Prime ∧ (F n).1 < (F n).2 ∧
            (F n).1 + (F n).2 = n) ∧
          (∀ m ∈ S, ∀ n ∈ S, m ≠ n →
            Disjoint ({(F m).1, (F m).2} : Finset ℕ) ({(F n).1, (F n).2} : Finset ℕ)) := RainbowPacking.packing_of_rectangularBound RainbowPacking.rectangular_bound
