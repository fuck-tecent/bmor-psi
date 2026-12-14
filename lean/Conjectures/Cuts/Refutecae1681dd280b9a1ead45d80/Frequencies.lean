import Mathlib
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Framework

/-
Weights on first visits and the second moment of the total weight of a random label.
-/

section

open Finset

namespace E611.CellCount

variable {J m : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]

def first (i : Fin m) : Finset (Fin m) :=
  univ.filter fun j => j.val ≤ i.val + 1

theorem first_mem {j i : Fin m} (h : j.val ≤ i.val + 1) : j ∈ first i :=
  mem_filter.mpr ⟨mem_univ _, h⟩

abbrev Letters (L : Fin m → Type) (i : Fin m) := ∀ j : ↥(first i), L j.val

theorem letters_card (hb : LetterBound J L) (i : Fin m) :
    Fintype.card (Letters L i) ≤ 2^(unitSize J i.val / 2) := by
  unfold Letters
  rw [Fintype.card_pi]
  have h := hb i
  change (∏ j ∈ first i, Nat.card (L j)) ≤ _ at h
  simp only [Nat.card_eq_fintype_card] at h
  rw [← prod_attach (first i) (fun j => Fintype.card (L j))] at h
  exact h

theorem ctx_card (hb : LetterBound J L) : Fintype.card (Ctx L) ≤ 2^height J m := by
  unfold Ctx
  rw [Fintype.card_pi]
  cases m with
  | zero =>
    simp only [Finset.univ_eq_empty, prod_empty]
    exact one_le_pow₀ (by omega)
  | succ k =>
    let i : Fin (k+1) := ⟨k, Nat.lt_succ_self k⟩
    have hall : first i = univ := by
      ext j
      exact iff_of_true (first_mem (by dsimp [i]; omega)) (mem_univ j)
    have h := hb i
    change (∏ j ∈ first i, Nat.card (L j)) ≤ _ at h
    rw [hall] at h
    simp only [Nat.card_eq_fintype_card] at h
    refine h.trans (Nat.pow_le_pow_right (by omega) ?_)
    have hle := (unit_mono J i.isLt.le).trans (unit_le_height J (k+1))
    omega

noncomputable def layer (L : Fin m → Type) [∀ i, Fintype (L i)] (a : Index J m) :
    Finset (Cell J L) := by
  classical
  exact univ.filter (fun z => z.ind = a)

theorem in_layer {a : Index J m} {z : Cell J L} : z ∈ layer L a ↔ z.ind = a := by
  classical
  simp [layer]

noncomputable def seed (z : Cell J L) : Path J L := z.property.choose

theorem seed_eq {a : Index J m} {z : Cell J L} (hz : z ∈ layer L a) :
    z = here a.1 a.2 (seed z) := by
  rw [← in_layer.mp hz]
  exact Subtype.ext (Prod.ext rfl z.property.choose_spec)

theorem same_eq {a : Index J m} {z w : Cell J L}
    (hz : z ∈ layer L a) (hw : w ∈ layer L a)
    (h : Same a.1 a.2 (seed z) (seed w)) : z = w := by
  refine (seed_eq hz).trans (Eq.trans ?_ (seed_eq hw).symm)
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change box a.1 a.2 (seed z) = box a.1 a.2 (seed w)
  ext p
  rw [mem_box, mem_box]
  exact ⟨fun hp => h.symm.trans hp, fun hp => h.trans hp⟩

theorem layer_size (hb : LetterBound J L) (a : Index J m) :
    (layer L a).card ≤ 2^(dep J a.1 a.2 + unitSize J a.1.val / 2) := by
  classical
  let n := dep J a.1 a.2
  have hn : n ≤ height J m := dep_le J a.1 a.2
  let code : ↥(layer L a) → Bits n × Letters L a.1 := fun z =>
    (fun i => (seed z.val).1 (Fin.castLE hn i), fun j => (seed z.val).2 j.val)
  have hinj : Function.Injective code := by
    intro z w h
    apply Subtype.ext
    apply same_eq z.property w.property
    constructor
    · intro i hi
      exact congrFun (congrArg Prod.fst h) ⟨i.val, hi⟩
    · intro j hj
      exact congrFun (congrArg Prod.snd h) ⟨j, first_mem hj⟩
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe, Fintype.card_prod, card_bits] at hc
  rw [pow_add]
  exact hc.trans (Nat.mul_le_mul_left _ (letters_card hb _))

theorem layer_mass (a : Index J m) : ∑ z ∈ layer L a, freq z ≤ 1 := by
  classical
  have hdis : Set.PairwiseDisjoint (↑(layer L a) : Set (Cell J L)) Cell.via := by
    intro z hz w hw hne
    apply disjoint_left.mpr
    intro p hp hp'
    change z ∈ layer L a at hz
    change w ∈ layer L a at hw
    have hz' := seed_eq hz
    have hw' := seed_eq hw
    rw [hz', here_via, mem_box] at hp
    rw [hw', here_via, mem_box] at hp'
    exact hne (same_eq hz hw (hp.trans hp'.symm))
  have hc : ∑ z ∈ layer L a, z.via.card ≤ Fintype.card (Path J L) := by
    rw [← card_biUnion hdis]
    exact card_le_univ _
  have hreal : (∑ z ∈ layer L a, (z.via.card : ℝ)) ≤ (Fintype.card (Path J L) : ℝ) := by
    exact_mod_cast hc
  simp only [freq, ← sum_div]
  by_cases he : Fintype.card (Path J L) = 0
  · simp [he]
  have hp : 0 < (Fintype.card (Path J L) : ℝ) := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), div_le_iff₀ hp]
  linarith

end E611.CellCount

end

section

namespace E611

open Finset

namespace CellCount

variable {J m : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]

/- The gap to the bottom controls both the ordinary and square-root sums. -/

theorem decay (d u H : ℕ) (h : d + u ≤ H) :
    (2 : ℝ)^(d + u / 2) ≤ 2^H * ((7/8 : ℝ)^(H-d))^2 := by
  let e := d + u / 2
  let k := H - e
  have he : e + k = H := by unfold k e; omega
  have ht : (H-d) * 2 ≤ 4 * k := by unfold k e; omega
  have h1 : (1 : ℝ) ≤ (2 * (7/8 : ℝ)^4)^k :=
    one_le_pow₀ (by norm_num)
  calc
    (2 : ℝ)^e ≤ 2^e * (2 * (7/8 : ℝ)^4)^k :=
      le_mul_of_one_le_right (by positivity) h1
    _ = 2^H * (7/8 : ℝ)^(4*k) := by
      rw [mul_pow, ← mul_assoc, ← pow_add, he, pow_mul]
    _ ≤ 2^H * ((7/8 : ℝ)^(H-d))^2 := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht) (by positivity)

def gap (a : Index J m) : ℕ := height J m - dep J a.1 a.2

theorem gap_injective (J m : ℕ) : Function.Injective (gap (J := J) (m := m)) := by
  intro a b h
  apply index_inj J m
  change dep J a.1 a.2 = dep J b.1 b.2
  have ha := dep_le J a.1 a.2
  have hb := dep_le J b.1 b.2
  unfold gap at h
  omega

theorem geometric (n : ℕ) : ∑ i ∈ range n, (7/8 : ℝ)^i ≤ 8 := by
  have h := geom_sum_mul (7/8 : ℝ) n
  linarith only [h, show 0 ≤ (7/8 : ℝ)^n by positivity]

theorem gaps (J m : ℕ) : ∑ a : Index J m, (7/8 : ℝ)^(gap a) ≤ 8 := by
  have hs : (univ : Finset (Index J m)).image gap ⊆ range (height J m + 1) := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    rw [mem_range]
    unfold gap
    omega
  apply le_trans _ (geometric (height J m + 1))
  rw [← sum_image (gap_injective J m).injOn]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

theorem layer_decay (hb : LetterBound J L) (a : Index J m) :
    ((layer L a).card : ℝ) ≤ 2^height J m * ((7/8 : ℝ)^(gap a))^2 := by
  apply le_trans _ (decay _ _ _ (dep_bounds J a.1 a.2).2.1)
  exact_mod_cast layer_size hb a

theorem layer_direct (hb : LetterBound J L) (a : Index J m) :
    ((layer L a).card : ℝ) ≤ 2^height J m * (7/8 : ℝ)^(gap a) := by
  apply (layer_decay hb a).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sq]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem layer_sqrt (hb : LetterBound J L) (a : Index J m) :
    ∑ z ∈ layer L a, Real.sqrt (freq z) ≤ Real.sqrt ((2 : ℝ)^height J m) * (7/8 : ℝ)^(gap a) := by
  have hn (z : Cell J L) : 0 ≤ freq z := by unfold freq; positivity
  have hs : (∑ z ∈ layer L a, Real.sqrt (freq z))^2 ≤
      ((layer L a).card : ℝ) * ∑ z ∈ layer L a, Real.sqrt (freq z)^2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [fun z => Real.sq_sqrt (hn z)] at hs
  apply (sq_le_sq₀ (sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hs.trans ((mul_le_of_le_one_right (by positivity) (layer_mass a)).trans (layer_decay hb a))

theorem total (f : Cell J L → ℝ) (R : ℝ) (hr : 0 ≤ R)
    (hf : ∀ a : Index J m, ∑ z ∈ layer L a, f z ≤ R * (7/8 : ℝ)^(gap a)) :
    ∑ z, f z ≤ 8 * R := by
  classical
  have hs : ∑ a : Index J m, ∑ z ∈ layer L a, f z = ∑ z, f z := by
    exact sum_fiberwise univ Cell.ind f
  rw [← hs]
  apply le_trans (sum_le_sum (fun a _ => hf a))
  rw [← mul_sum, mul_comm 8]
  exact mul_le_mul_of_nonneg_left (gaps J m) hr

end CellCount

open CellCount

theorem hasCellCount : HasCellCount := by
  refine ⟨8, by norm_num, ?_⟩
  intro J m L _ _ hb
  refine ⟨?_, total _ _ (by positivity) (layer_sqrt hb), ctx_card hb⟩
  have h : ∑ _ : Cell J L, (1 : ℝ) ≤ 8 * 2^height J m := by
    apply total _ _ (by positivity)
    intro a
    simpa using layer_direct hb a
  simpa using h

end E611

end

section

open Finset

namespace E611.Weights

lemma avg_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    univ.expect f = univ.expect fun x => univ.expect fun y => f (x,y) := by
  rw [← expect_product]
  simp

lemma avg_perm {X : Type} [Fintype X] (e : Equiv.Perm X) (f : X → ℝ) :
    (univ.expect fun x => f (e x)) = univ.expect f :=
  Fintype.expect_equiv e _ _ (fun _ => rfl)

lemma avg_div {X : Type} [Fintype X] (f : X → ℝ) (a : ℝ) :
    (univ.expect fun x => f x / a) = univ.expect f / a := by
  simp only [div_eq_mul_inv, expect_mul]

lemma avg_mem {X : Type} [Fintype X] [DecidableEq X] (s : Finset X) :
    (univ.expect fun x => if x ∈ s then (1 : ℝ) else 0) =
      (s.card : ℝ) / Fintype.card X := by
  rw [expect_eq_sum_div_card, card_univ, sum_boole]
  have h : (univ.filter fun x => x ∈ s) = s := by ext x; simp
  rw [h]

section Draws
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

-- Exchange one coordinate of a uniform tuple with a fresh value.
private lemma resample (i : I) (g : ((j : I) → A j) → A i → ℝ) :
    (univ.expect fun x => g x (x i)) =
      univ.expect fun x => univ.expect fun y => g (Function.update x i y) y := by
  let e (u : ((j : I) → A j) × A i) := (Function.update u.1 i u.2, u.1 i)
  have he : Function.Involutive e := by
    rintro ⟨x,y⟩
    simp [e]
  have h := avg_perm (he.toPerm e) (fun u => g u.1 (u.1 i))
  rw [avg_prod, avg_prod] at h
  simpa only [Function.Involutive.toPerm, Equiv.coe_fn_mk, e, Function.update_self,
    expect_const univ_nonempty] using h.symm

lemma avg_coord (i : I) (f : A i → ℝ) :
    (univ.expect fun x : (j : I) → A j => f (x i)) = univ.expect f := by
  rw [resample (A := A) i (fun _ y => f y), expect_const univ_nonempty]

noncomputable def drawSum (f : ∀ i, A i → ℝ) (x : (i : I) → A i) : ℝ :=
  ∑ i, f i (x i)

lemma draw_mean (f : ∀ i, A i → ℝ) :
    univ.expect (drawSum f) = ∑ i, univ.expect (f i) := by
  unfold drawSum
  rw [expect_sum_comm]
  exact sum_congr rfl fun i _ => avg_coord (A := A) i (f i)

omit [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] in
private lemma update_le (f : ∀ i, A i → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ 1)
    (i : I) (x : ∀ j, A j) (y : A i) :
    drawSum f (Function.update x i y) ≤ 1 + drawSum f x := by
  unfold drawSum
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => f j (x j)) (mem_univ i)]
  have h : (∑ j ∈ univ.erase i, f j (Function.update x i y j)) =
      ∑ j ∈ univ.erase i, f j (x j) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h, Function.update_self, ← add_assoc]
  exact add_le_add_left ((hf i y).2.trans (le_add_of_nonneg_right (hf i (x i)).1)) _

private lemma draw_term (f : ∀ i, A i → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ 1)
    (i : I) :
    (univ.expect fun x : (j : I) → A j => f i (x i) * drawSum f x) ≤
      univ.expect (f i) * (1 + univ.expect (drawSum f)) := by
  rw [resample (A := A) i (fun x y => f i y * drawSum f x)]
  calc
    _ ≤ univ.expect fun x => univ.expect fun y => f i y * (1 + drawSum f x) := by
      apply expect_le_expect
      intro x _
      apply expect_le_expect
      intro y _
      exact mul_le_mul_of_nonneg_left (update_le f hf i x y) (hf i y).1
    _ = _ := by
      simp_rw [← expect_mul, ← mul_expect, expect_add_distrib, expect_const univ_nonempty]

-- Positivity and the effect of replacing one coordinate suffice for the second moment.
lemma draw_square (f : ∀ i, A i → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ 1) :
    (univ.expect fun x => (drawSum f x)^2) ≤
      univ.expect (drawSum f) + (univ.expect (drawSum f))^2 := by
  calc
    _ = ∑ i, univ.expect fun x : (j : I) → A j => f i (x i) * drawSum f x := by
      rw [← expect_sum_comm]
      apply expect_congr rfl
      intro x _
      rw [← sum_mul, pow_two]
      rfl
    _ ≤ ∑ i, univ.expect (f i) * (1 + univ.expect (drawSum f)) :=
      sum_le_sum fun i _ => draw_term f hf i
    _ = _ := by rw [← sum_mul, ← draw_mean]; ring

end Draws

end E611.Weights

end

section

open Finset
open scoped Classical

namespace E611.Weights

variable {J m : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]

private def level (a : Index J m) : ℕ := dep J a.1 a.2

noncomputable def seen (F : Finset (Cell J L)) (q : Path J L) : Finset (Index J m) :=
  univ.filter fun a => here a.1 a.2 q ∈ F

lemma mem_seen {F : Finset (Cell J L)} {q : Path J L} {a : Index J m} :
    a ∈ seen F q ↔ here a.1 a.2 q ∈ F := by simp [seen]

-- The first hit uses the actual depth. These depths are distinct across all bands.
noncomputable def mark (F : Finset (Cell J L)) (a : Index J m) (q : Path J L) : ℝ :=
  if a ∈ seen F q ∧ ∀ b ∈ seen F q, level a ≤ level b then 1 else 0

noncomputable def marks (F : Finset (Cell J L)) (i : Fin m) (q : Path J L) : ℝ :=
  ∑ h : Pos J i, mark F ⟨i,h⟩ q

variable (F : Finset (Cell J L))

lemma mark_bounds (a : Index J m) (q : Path J L) : 0 ≤ mark F a q ∧ mark F a q ≤ 1 := by
  unfold mark
  split <;> norm_num

lemma marks_nn (i : Fin m) (q : Path J L) : 0 ≤ marks F i q :=
  sum_nonneg fun _ _ => (mark_bounds F _ q).1

lemma marks_total (q : Path J L) :
    (∑ i, marks F i q) = if q ∈ visits F then 1 else 0 := by
  have H : (∑ i, marks F i q) = ∑ a, mark F a q :=
    (Fintype.sum_sigma (fun a : Index J m => mark F a q)).symm
  rw [H]
  by_cases hq : q ∈ visits F
  · rw [ite_eq_left hq]
    obtain ⟨i,h,hi⟩ := mem_visits_iff.mp hq
    have hn : (seen F q).Nonempty := ⟨⟨i,h⟩,mem_seen.mpr hi⟩
    obtain ⟨a,ha,he⟩ := exists_min_image _ level hn
    rw [sum_eq_single_of_mem a (mem_univ a)]
    · exact ite_eq_left ⟨ha,he⟩
    intro b _ hb
    apply ite_eq_right
    rintro ⟨hb',hbmin⟩
    exact hb (index_inj J m (le_antisymm (hbmin a ha) (he b hb')))
  · rw [ite_eq_right hq]
    apply sum_eq_zero
    intro a _
    apply ite_eq_right
    exact fun ha => hq (mem_visits_iff.mpr ⟨_,_,mem_seen.mp ha.1⟩)

lemma marks_le (q : Path J L) : (∑ i, marks F i q) ≤ 1 := by
  rw [marks_total]
  split <;> norm_num

noncomputable def weight (z : Cell J L) : ℝ := z.via.expect (mark F z.ind)

lemma weight_bounds (z : Cell J L) : 0 ≤ weight F z ∧ weight F z ≤ 1 :=
  ⟨expect_nonneg fun q _ => (mark_bounds F z.ind q).1,
   expect_le z.via_nonempty fun q _ => (mark_bounds F z.ind q).2⟩

lemma weight_zero (z : Cell J L) (hz : z ∉ F) : weight F z = 0 := by
  unfold weight
  rw [expect_eq_sum_div_card, sum_eq_zero, zero_div]
  intro q hq
  apply ite_eq_right
  intro ha
  exact hz ((here_eq_of_mem hq) ▸ mem_seen.mp ha.1)

private lemma weight_later {i : Fin m} {h k : Pos J i} {q : Path J L}
    (hh : here i h q ∈ F) (hk : dep J i h < dep J i k) :
    weight F (here i k q) = 0 := by
  unfold weight
  rw [expect_eq_sum_div_card, sum_eq_zero, zero_div]
  intro p hp
  have h₀ : Same i k q p := mem_box.mp hp
  have h₁ : here i h p ∈ F := (here_eq.mpr (h₀.mono hk.le)) ▸ hh
  apply ite_eq_right
  intro ha
  exact hk.not_ge (ha.2 ⟨i,h⟩ (mem_seen.mpr h₁))

noncomputable def band (w : Cell J L → ℝ) (i : Fin m) (q : Path J L) : ℝ :=
  ∑ h : Pos J i, w (here i h q)

lemma band_nn (i : Fin m) (q : Path J L) : 0 ≤ band (weight F) i q :=
  sum_nonneg fun _ _ => (weight_bounds F _).1

lemma band_le (i : Fin m) (q : Path J L) : band (weight F) i q ≤ 1 := by
  unfold band
  by_cases H : ∃ h : Pos J i, weight F (here i h q) ≠ 0
  · obtain ⟨h,hh⟩ := H
    have hf : here i h q ∈ F := Classical.byContradiction fun hn => hh (weight_zero F _ hn)
    rw [sum_eq_single_of_mem h (mem_univ h)]
    · exact (weight_bounds F _).2
    intro k _ hk
    have hd : dep J i k ≠ dep J i h := fun e => hk (dep_inj J i e)
    rcases lt_or_gt_of_ne hd with hlt|hlt
    · by_cases hfk : here i k q ∈ F
      · exact (hh (weight_later F hfk hlt)).elim
      exact weight_zero F _ hfk
    exact weight_later F hf hlt
  · push Not at H
    rw [sum_eq_zero fun h _ => H h]
    norm_num

-- With a multiplier constant on each cell, averaging the marks preserves the sum.
private lemma sum_cell (i : Fin m) (h : Pos J i) (U : Path J L → ℝ)
    (hu : ∀ p q, Same i h p q → U p = U q) :
    (∑ p, U p * weight F (here i h p)) = ∑ p, U p * mark F ⟨i,h⟩ p := by
  rw [← sum_fiberwise univ (here i h) (fun p => U p * weight F (here i h p)),
    ← sum_fiberwise univ (here i h) (fun p => U p * mark F ⟨i,h⟩ p)]
  apply sum_congr rfl
  intro z _
  let T := univ.filter fun p => here i h p = z
  change (∑ p ∈ T, U p * weight F (here i h p)) = ∑ p ∈ T, U p * mark F ⟨i,h⟩ p
  rcases T.eq_empty_or_nonempty with ht|ht
  · rw [ht, sum_empty, sum_empty]
  obtain ⟨q,hq⟩ := ht
  have he : here i h q = z := (mem_filter.mp hq).2
  have ht : T = (here i h q).via := by
    ext p
    simp only [T, mem_filter, mem_univ, true_and, here_via, mem_box, ← he]
    exact ⟨fun e => here_eq.mp e.symm, fun a => (here_eq.mpr a).symm⟩
  have hc (p) (hp : p ∈ T) : here i h p = here i h q := (mem_filter.mp hp).2.trans he.symm
  have hv (p) (hp : p ∈ T) : U p = U q := hu p q (here_eq.mp (hc p hp))
  calc
    _ = ∑ _p ∈ T, U q * weight F (here i h q) := by
      apply sum_congr rfl
      intro p hp
      rw [hv p hp, hc p hp]
    _ = ∑ p ∈ T, U q * mark F ⟨i,h⟩ p := by
      have hn : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨q,hq⟩).ne'
      rw [← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, weight, here_ind, ← ht,
        expect_eq_sum_div_card, mul_div_cancel₀ _ hn]
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      rw [hv p hp]

lemma band_avg (i : Fin m) (U : Path J L → ℝ)
    (hu : ∀ h : Pos J i, ∀ p q, Same i h p q → U p = U q) :
    (univ.expect fun p => U p * band (weight F) i p) =
      univ.expect fun p => U p * marks F i p := by
  simp only [band, marks, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro h _
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, sum_cell F i h U (hu h)]

end E611.Weights

end

section

open Finset
open scoped Classical

namespace E611.Weights

variable {J m d : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]

private lemma six (J : ℕ) (i : Fin m) (c : ℝ) :
    (∑ _r : Exit J i, c / (Fintype.card (Pos J i) : ℝ)) = c / 6 := by
  simp only [sum_const, card_univ, nsmul_eq_mul, Exit, Pos, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat]
  have hn : (unitSize J i.val : ℝ) ≠ 0 := by exact_mod_cast (unit_pos J i.val).ne'
  field_simp

variable (D : Device J m d L) (t : Kind d)

-- Expected contribution of a band after averaging the position in each slot.
noncomputable def per (w : Cell J L → ℝ) (i : Fin m) (x : Master J L) : ℝ :=
  ∑ r : Exit J i, band w i (D.turn t i r x).1 / (Fintype.card (Pos J i) : ℝ)

noncomputable def load (w : Cell J L → ℝ) (x : Master J L) : ℝ :=
  ∑ i, per D t w i x

lemma per_nn (F : Finset (Cell J L)) (i : Fin m) (x : Master J L) :
    0 ≤ per D t (weight F) i x :=
  sum_nonneg fun _ _ => div_nonneg (band_nn _ _ _) (Nat.cast_nonneg _)

lemma per_le (F : Finset (Cell J L)) (i : Fin m) (x : Master J L) :
    per D t (weight F) i x ≤ 1 / 6 := by
  rw [← six J i 1]
  exact sum_le_sum fun r _ => div_le_div_of_nonneg_right
    (band_le F i (D.turn t i r x).1) (Nat.cast_nonneg _)

-- A multiplier invariant under each turn can be retained when reindexing.
private lemma per_swap (w : Cell J L → ℝ) (i : Fin m) (U : Master J L → ℝ)
    (hu : ∀ r x, U (D.turn t i r x) = U x) :
    (univ.expect fun x => U x * per D t w i x) =
      (univ.expect fun x : Master J L => U x * band w i x.1) / 6 := by
  simp only [per, mul_sum, expect_sum_comm, ← mul_div_assoc, avg_div]
  rw [← six J i]
  apply sum_congr rfl
  intro r _
  have e := avg_perm (D.turn t i r) (fun x => U x * band w i x.1)
  simp only [hu r] at e
  rw [e]

lemma per_avg (w : Cell J L → ℝ) (i : Fin m) :
    univ.expect (per D t w i) = univ.expect (band w i) / 6 := by
  have he := per_swap D t w i (fun _ => 1) (fun _ _ => rfl)
  simp only [one_mul] at he
  rw [he, avg_prod (fun x : Master J L => band w i x.1)]
  simp only [expect_const univ_nonempty]

lemma load_avg (w : Cell J L → ℝ) :
    univ.expect (load D t w) =
      (univ.expect fun q : Path J L => ∑ i, band w i q) / 6 := by
  unfold load
  simp only [expect_sum_comm, per_avg, sum_div]

lemma load_hit (F : Finset (Cell J L)) :
    univ.expect (load D t (weight F)) = hit F / 6 := by
  have hb (i : Fin m) : univ.expect (band (weight F) i) = univ.expect (marks F i) := by
    simpa only [one_mul] using band_avg F i (fun _ => 1) (fun _ _ _ _ => rfl)
  rw [load_avg, expect_sum_comm]
  simp_rw [hb]
  rw [← expect_sum_comm]
  simp_rw [marks_total, avg_mem]
  rfl

-- A turn only needs the earlier bits, earlier letters and its own auxiliary data.
lemma per_earlier (w : Cell J L → ℝ) (i : Fin m) {x y : Master J L}
    (a : Earlier i x y) : per D t w i x = per D t w i y := by
  apply sum_congr rfl
  intro r _
  obtain ⟨hx,hk⟩ := D.determined t i r x y a
  have he (h : Pos J i) : here i h (D.turn t i r x).1 = here i h (D.turn t i r y).1 :=
    here_eq.mpr ⟨by rw [hx]; exact Agree.refl _ _, hk⟩
  simp only [band, he]

private lemma avg_aux (f : Master J L → ℝ) :
    univ.expect f = univ.expect fun s => univ.expect fun p => f (p,s) := by
  rw [avg_prod, expect_comm]

lemma per_distant (F : Finset (Cell J L)) (i k : Fin m) (hik : i.val + 2 ≤ k.val) :
    (univ.expect fun x => per D t (weight F) i x * per D t (weight F) k x) =
      (univ.expect fun x : Master J L => per D t (weight F) i x * marks F k x.1) / 6 := by
  rw [per_swap D t (weight F) k (per D t (weight F) i)
    (fun r x => per_earlier D t _ i (D.preserve t x k r i hik))]
  rw [avg_aux, avg_aux]
  apply congrArg (fun a : ℝ => a / 6)
  apply expect_congr rfl
  intro s _
  apply band_avg
  intro h p q hq
  exact per_earlier D t _ i (hq.earlier (by omega) s)

end E611.Weights

end

section

open Finset

namespace E611.Weights

variable {m : ℕ}

private lemma pairs (P : Fin m → Fin m → ℝ) (hs : ∀ i k, P i k = P k i) :
    (∑ i, ∑ k, P i k) =
      ∑ i, (P i i + 2 * ∑ k, if i < k then P i k else 0) := by
  let U (i k : Fin m) := if i < k then P i k else 0
  have split (i k : Fin m) : P i k = (if i = k then P i i else 0) + (U i k + U k i) := by
    rcases lt_trichotomy i k with h|h|h
    · simp only [U, ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.not_gt, add_zero, zero_add]
    · subst k
      simp [U]
    · simp only [U, ite_eq_right h.ne', ite_eq_left h, ite_eq_right h.not_gt, zero_add]
      exact hs i k
  calc
    _ = ∑ i, ∑ k, ((if i = k then P i i else 0) + (U i k + U k i)) :=
      sum_congr rfl fun i _ => sum_congr rfl fun k _ => split i k
    _ = _ := by
      simp only [sum_add_distrib, Fintype.sum_ite_eq, two_mul]
      rw [sum_comm (f := fun i k => U k i)]

private lemma next_le (i : Fin m) (c : ℝ) (hc : 0 ≤ c) :
    (∑ k : Fin m, if k.val = i.val + 1 then c else 0) ≤ c := by
  by_cases h : i.val + 1 < m
  · let k : Fin m := ⟨i.val + 1,h⟩
    rw [sum_eq_single_of_mem k (mem_univ k)]
    · simp [k]
    intro j _ hj
    exact ite_eq_right (fun e => hj (Fin.ext e))
  · rw [sum_eq_zero]
    · exact hc
    intro k _
    exact ite_eq_right (by omega)

section
variable {X : Type} [Fintype X] (v a : Fin m → X → ℝ)

private lemma square_bound
    (hn : ∀ i x, 0 ≤ v i x) (hu : ∀ i x, v i x ≤ 1/6)
    (ha : ∀ k x, 0 ≤ a k x) (ht : ∀ x, (∑ k, a k x) ≤ 1)
    (he : ∀ i k : Fin m, i.val + 2 ≤ k.val →
      (univ.expect fun x => v i x * v k x) = (univ.expect fun x => v i x * a k x) / 6) :
    (univ.expect fun x => (∑ i, v i x)^2) ≤
      (5/6) * univ.expect fun x => ∑ i, v i x := by
  let P (i k : Fin m) := univ.expect fun x => v i x * v k x
  let R (i k : Fin m) := (univ.expect fun x => v i x * a k x) / 6
  let c (i : Fin m) := univ.expect (v i) / 6
  have hsym (i k : Fin m) : P i k = P k i :=
    expect_congr rfl fun x _ => mul_comm _ _
  have hc (i : Fin m) : 0 ≤ c i :=
    div_nonneg (expect_nonneg fun x _ => hn i x) (by norm_num)
  have hr (i k : Fin m) : 0 ≤ R i k :=
    div_nonneg (expect_nonneg fun x _ => mul_nonneg (hn i x) (ha k x)) (by norm_num)
  have hpk (i k : Fin m) : P i k ≤ c i := by
    unfold P c
    rw [← avg_div]
    apply expect_le_expect
    intro x _
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left (hu k x) (hn i x)
  have hr_sum (i : Fin m) : (∑ k, R i k) ≤ c i := by
    unfold R c
    rw [← sum_div, ← expect_sum_comm]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply expect_le_expect
    intro x _
    rw [← mul_sum]
    exact mul_le_of_le_one_right (hn i x) (ht x)
  have upper (i : Fin m) : (∑ k, if i < k then P i k else 0) ≤ c i + c i := by
    calc
      _ ≤ ∑ k : Fin m, ((if k.val = i.val + 1 then c i else 0) + R i k) := by
        apply sum_le_sum
        intro k _
        by_cases h : k.val = i.val + 1
        · rw [ite_eq_left h, ite_eq_left (show i < k by omega)]
          exact (hpk i k).trans (le_add_of_nonneg_right (hr i k))
        rw [ite_eq_right h, zero_add]
        split
        · exact (he i k (by omega)).le
        exact hr i k
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add (next_le i (c i) (hc i)) (hr_sum i)
  simp only [pow_two, sum_mul_sum, expect_sum_comm]
  rw [pairs P hsym, mul_sum]
  apply sum_le_sum
  intro i _
  have h₁ := hpk i i
  have h₂ := upper i
  unfold c at h₁ h₂
  linarith only [h₁,h₂]

end

variable {J d : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]

lemma load_square (D : Device J m d L) (t : Kind d) (F : Finset (Cell J L)) :
    (univ.expect fun x => (load D t (weight F) x)^2) ≤
      (5/6) * univ.expect (load D t (weight F)) :=
  square_bound (per D t (weight F)) (fun k x => marks F k x.1) (per_nn D t F)
    (per_le D t F) (fun k x => marks_nn F k x.1) (fun x => marks_le F x.1)
    (per_distant D t F)

end E611.Weights

end

section

open Finset
open scoped Classical

namespace E611

namespace Weights

variable {J m d : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]

private lemma pos_nonempty (J m : ℕ) : ∀ s : Slot J m, Nonempty (Pos J s.1) := by
  intro s
  have h := unit_pos J s.1.val
  exact ⟨⟨0, by omega⟩⟩

variable (D : Device J m d L) (t : Kind d)

noncomputable def value (w : Cell J L → ℝ) (x : Master J L)
    (s : Slot J m) (h : Pos J s.1) : ℝ :=
  w (here s.1 h (D.turn t s.1 s.2 x).1)

private lemma score_draw (w : Cell J L → ℝ) (a : Label J L) :
    score (offers D t) w a = drawSum (value D t w a.1) a.2 := by
  unfold score offers
  rw [sum_image (own_inj D t a).injOn]
  rfl

private lemma value_avg (w : Cell J L → ℝ) (x : Master J L) :
    univ.expect (drawSum (value D t w x)) = load D t w x := by
  let _ : ∀ s : Slot J m, Nonempty (Pos J s.1) := pos_nonempty J m
  rw [draw_mean, Fintype.sum_sigma]
  unfold load per
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro r _
  rw [expect_eq_sum_div_card, card_univ]
  rfl

lemma score_avg (w : Cell J L → ℝ) :
    univ.expect (score (offers D t) w) = univ.expect (load D t w) := by
  rw [avg_prod]
  apply expect_congr rfl
  intro x _
  simp only [score_draw, value_avg]

private noncomputable def delta (z b : Cell J L) : ℝ := if z = b then 1 else 0

-- Across the whole path the cell can be reached only at its own index.
private lemma delta_total (z : Cell J L) (q : Path J L) :
    (∑ i, band (delta z) i q) = if q ∈ z.via then 1 else 0 := by
  have he : (∑ i, band (delta z) i q) =
      ∑ a : Index J m, delta z (here a.1 a.2 q) :=
    (Fintype.sum_sigma (fun a : Index J m => delta z (here a.1 a.2 q))).symm
  rw [he, sum_eq_single_of_mem z.ind (mem_univ z.ind)]
  · unfold delta
    by_cases hq : q ∈ z.via
    · rw [ite_eq_left hq, ite_eq_left (here_eq_of_mem hq).symm]
    rw [ite_eq_right hq, ite_eq_right]
    intro e
    apply hq
    rw [e]
    exact mem_box.mpr (Same.refl _ _ _)
  intro b _ hb
  unfold delta
  apply ite_eq_right
  intro e
  exact hb (congrArg Cell.ind e.symm)

lemma offer_freq (z : Cell J L) : offerMean (offers D t) z = freq z := by
  have hs : offerMean (offers D t) z = univ.expect (score (offers D t) (delta z)) := by
    unfold offerMean
    apply expect_congr rfl
    intro a _
    unfold score delta
    rw [sum_ite_eq]
  rw [hs, score_avg, load_avg]
  simp_rw [delta_total, avg_mem]
  rfl

lemma score_hit (F : Finset (Cell J L)) :
    univ.expect (score (offers D t) (weight F)) = hit F / 6 := by
  rw [score_avg, load_hit]

lemma score_square (F : Finset (Cell J L)) :
    (univ.expect fun a => (score (offers D t) (weight F) a)^2) ≤ (11/6) * (hit F / 6) := by
  let _ : ∀ s : Slot J m, Nonempty (Pos J s.1) := pos_nonempty J m
  rw [avg_prod]
  calc
    _ ≤ univ.expect fun x => load D t (weight F) x + (load D t (weight F) x)^2 := by
      apply expect_le_expect
      intro x _
      have hv := draw_square (value D t (weight F) x) (fun _ _ => weight_bounds F _)
      rw [value_avg] at hv
      simpa only [score_draw] using hv
    _ ≤ _ := by
      rw [expect_add_distrib, ← load_hit D t F]
      linarith only [load_square D t F]

end Weights

theorem hasWeights : HasWeights := by
  intro J m d L _ _ D
  refine ⟨Weights.weight, fun t => ⟨Weights.offer_freq D t, Weights.weight_bounds,
    Weights.weight_zero, Weights.score_hit D t, ?_⟩⟩
  intro F
  apply (Weights.score_square D t F).trans
  exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold hit; positivity)

end E611

end
