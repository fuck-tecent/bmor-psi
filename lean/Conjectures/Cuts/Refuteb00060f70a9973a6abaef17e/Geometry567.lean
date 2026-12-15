import Conjectures.Cuts.Refuteb00060f70a9973a6abaef17e.Foundations567

section
/- Vandermonde blocks and the dyadic count for separated flat sets. -/
namespace PL567.Geo
open Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 2]

theorem diff_pow_sum (x y : K) (j : ℕ) :
    (x-y)^(2^j-1) = ∑ i : Fin (2^j), x^i.val * y^(2^j-1-i.val) := by
  have hp := Nat.two_pow_pos j
  by_cases h : x = y
  · subst y
    cases j with
    | zero => simp
    | succ j =>
      have hk : 0 < 2^(j+1)-1 := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
      rw [sub_self,zero_pow hk.ne']
      trans ∑ _ : Fin (2^(j+1)), x^(2^(j+1)-1)
      · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
            CharTwo.two_eq_zero,zero_pow (Nat.succ_ne_zero j),zero_mul]
      · apply sum_congr rfl
        intro i _
        rw [←pow_add, Nat.add_sub_of_le (show i.val ≤ 2^(j+1)-1 from by omega)]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [←pow_succ,Nat.sub_add_cancel hp,sub_pow_expChar_pow (p := 2),
      Fin.sum_univ_eq_sum_range (fun i => x^i*y^(2^j-1-i)),geom_sum₂_mul]

theorem block {j : ℕ} (a : Fin (2^j) → K) (ha : Function.Injective a)
    (u : Fin (2^j) → K)
    (h : ∀ i, ∑ l, (a i-a l)^(2^j-1)*u l = 0) : u = 0 := by
  let v : Fin (2^j) → K := fun k => ∑ l, u l * a l ^ (2^j-1-k.val)
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero ha
    intro i
    simp only [v,mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ (h i)
    apply sum_congr rfl
    intro l _
    rw [diff_pow_sum,sum_mul]
    apply sum_congr rfl
    intro k _
    ring
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha
  intro k
  have hk : 2^j-1-k.rev.val = k.val := by rw [Fin.val_rev]; omega
  simpa only [v,hk,Pi.zero_apply] using congrFun hv k.rev

variable [Fintype K]

private theorem oriented {β : K} {ι : Type} [Fintype ι] {k : Fin 4}
    (hk : k = 0 ∨ k = 1) {e j : ℕ} (card : Fintype.card K = 2^e) (le : j ≤ e)
    (a : ι → Fin (2^j) → Cell K)
    (flat : ∀ i s t, Q β (a i s - a i t) = 0)
    (inj : ∀ i, Function.Injective (fun t => a i t k))
    (sep : ∀ i l, i ≠ l → ∀ s t, Q β (a i s - a l t) ≠ 0) :
    Fintype.card ι * 2^j ≤ 2^j + 6^(e-j)*cost j := by
  have hq : 0 < 2^e - 1 := by
    rw [←card]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  let p := fun z : ι × Fin (2^j) => a z.1 z.2
  have hoff (i l : ι) (hi : i ≠ l) (s t : Fin (2^j)) :
      kernel β k e j (a i s) (a l t) = 0 := by
    unfold kernel
    rw [← card,FiniteField.pow_card_sub_one_eq_one _ (sep i l hi s t),
      CharTwo.add_self_eq_zero,mul_zero]
  have hon (i : ι) (s t : Fin (2^j)) :
      kernel β k e j (a i s) (a i t) = (a i s k - a i t k)^(2^j-1) := by
    rw [kernel,flat,zero_pow hq.ne',add_zero,mul_one]
  have hc : Fintype.card (ι × Fin (2^j)) ≤ 2^j + 6^(e-j)*cost j := by
    apply (kernel_split β hk e j le).points p
    intro u hu
    have hblock (i : ι) : (fun t => u (i,t)) = 0 := by
      apply block (fun t => a i t k) (inj i)
      intro s
      have h := hu (i,s)
      rw [Fintype.sum_prod_type,sum_eq_single i] at h
      · simpa only [p,hon] using h
      · intro l _ hli
        apply sum_eq_zero
        intro t _
        rw [show p (i,s) = a i s from rfl,show p (l,t) = a l t from rfl,
          hoff i l hli.symm,zero_mul]
      · simp
    funext z
    exact congrFun (hblock z.1) z.2
  simpa only [Fintype.card_prod,Fintype.card_fin] using hc

private theorem oneClass {β : K} {ι : Type} {k : Fin 4} (hk : k = 0 ∨ k = 1)
    (J : Finset ι) (C : ι → Finset (Cell K))
    {e j : ℕ} (card : Fintype.card K = 2^e) (le : j ≤ e)
    (flat : ∀ i ∈ J, Flat β (C i))
    (inj : ∀ i ∈ J, CoordInj k (C i))
    (size : ∀ i ∈ J, 2^j ≤ (C i).card)
    (sep : ∀ i ∈ J, ∀ l ∈ J, i ≠ l → ∀ x ∈ C i, ∀ y ∈ C l, Q β (x-y) ≠ 0) :
    J.card * 2^j ≤ 2^j + 6^(e-j)*cost j := by
  have he (i : J) : Nonempty (Fin (2^j) ↪ ↥(C i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe]
    exact size i i.property
  let a (i : J) := Classical.choice (he i)
  rw [← Fintype.card_coe J]
  apply oriented hk card le (fun i t => (a i t).val) (β := β)
  · intro i s t
    exact flat i i.property _ (a i s).property _ (a i t).property
  · intro i s t hst
    exact (a i).injective (Subtype.ext
      (inj i i.property _ (a i s).property _ (a i t).property hst))
  · intro i l hil s t
    exact sep i i.property l l.property (fun h => hil (Subtype.ext h))
      _ (a i s).property _ (a l t).property

/-- Dyadic segment estimate, corresponding to Lemma 4.1. -/
theorem segments_cost {β : K} {ι : Type} (I : Finset ι) (C : ι → Finset (Cell K))
    (hg : Good β) (e j : ℕ) (card : Fintype.card K = 2^e) (le : j ≤ e)
    (flat : ∀ i ∈ I, Flat β (C i))
    (sep : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → ∀ x ∈ C i, ∀ y ∈ C l, Q β (x-y) ≠ 0) :
    (I.filter (fun i => 2^j ≤ (C i).card)).card * 2^j ≤
      2*(2^j + 6^(e-j)*cost j) := by
  let B := I.filter (fun i => 2^j ≤ (C i).card)
  let H := fun i => CoordInj 0 (C i)
  have bound (k : Fin 4) (hk : k = 0 ∨ k = 1) (J : Finset ι) (hs : J ⊆ B)
      (hi : ∀ i ∈ J, CoordInj k (C i)) :
      J.card * 2^j ≤ 2^j + 6^(e-j)*cost j := by
    have sub : J ⊆ I := hs.trans (filter_subset _ _)
    exact oneClass hk J C card le (fun i h => flat i (sub h)) hi
      (fun _ h => (mem_filter.mp (hs h)).2)
      (fun i h l hl => sep i (sub h) l (sub hl))
  change B.card * _ ≤ _
  rw [←card_filter_add_card_filter_not H,add_mul,two_mul]
  apply Nat.add_le_add
  · exact bound 0 (.inl rfl) _ (filter_subset _ _) fun _ h => (mem_filter.mp h).2
  · apply bound 1 (.inr rfl) _ (filter_subset _ _)
    intro i h
    have hI : i ∈ I := (mem_filter.mp (mem_filter.mp h).1).1
    exact (coord_inj hg (flat i hI)).resolve_left (mem_filter.mp h).2

theorem segments {β : K} {ι : Type} (I : Finset ι) (C : ι → Finset (Cell K))
    (hg : Good β) (e j : ℕ) (card : Fintype.card K = 2^e) (le : j ≤ e)
    (flat : ∀ i ∈ I, Flat β (C i))
    (sep : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → ∀ x ∈ C i, ∀ y ∈ C l, Q β (x-y) ≠ 0) :
    (I.filter (fun i => 2^j ≤ (C i).card)).card * 2^j ≤
      2*(2^j + 6^(e-j)*(1+j)*(2^j)^3) := by
  apply le_trans (segments_cost I C hg e j card le flat sep)
  rw [mul_assoc (6^(e-j))]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (cost_le j)) _)

/-- The strengthened recurrence removes the logarithmic factor. -/
theorem segments_sharp {β : K} {ι : Type} (I : Finset ι) (C : ι → Finset (Cell K))
    (hg : Good β) (e j : ℕ) (card : Fintype.card K = 2^e) (le : j ≤ e)
    (flat : ∀ i ∈ I, Flat β (C i))
    (sep : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → ∀ x ∈ C i, ∀ y ∈ C l, Q β (x-y) ≠ 0) :
    (I.filter (fun i => 2^j ≤ (C i).card)).card ≤ 8*6^(e-j)*(2^j)^2 := by
  apply le_of_mul_le_mul_right _ (Nat.two_pow_pos j)
  apply le_trans (segments_cost I C hg e j card le flat sep)
  have h₁ : 2^j ≤ 6^(e-j)*(2^j)^3 := by
    have hp : 1 ≤ 6^(e-j) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    apply le_trans _ (Nat.le_mul_of_pos_left _ hp)
    simpa using Nat.pow_le_pow_right (Nat.two_pow_pos j) (by decide : 1 ≤ 3)
  have h₂ : cost j ≤ 3*(2^j)^3 := by have := cost_exact j; omega
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add h₁ (Nat.mul_le_mul_left (6^(e-j)) h₂)))
  exact le_of_eq (by ring)

end PL567.Geo
end

section
/- Geometric dyadic summation, with a slightly shifted threshold. -/
namespace PL567.Geo
open Finset
open scoped Classical

def cutoff (e : ℕ) := 2^(e - e/2000)

variable {K : Type} [Field K] [CharP K 2] [Fintype K]
variable {β : K} {ι : Type} (I : Finset ι) (C : ι → Finset (Cell K))
    (hg : Good β) (e : ℕ) (card : Fintype.card K = 2^e)
    (flat : ∀ i ∈ I, Flat β (C i))
    (sep : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → ∀ x ∈ C i, ∀ y ∈ C l, Q β (x-y) ≠ 0)

include hg card flat sep in
theorem short_nat (j : ℕ) (hj : j ≤ e) :
    ∑ i ∈ I with (C i).card < 2^j, (C i).card ≤ 48*6^(e-j)*(2^j)^3 := by
  induction j with
  | zero =>
    apply le_trans (b := 0) _ (Nat.zero_le _)
    exact (sum_eq_zero fun i hi => by simpa using (mem_filter.mp hi).2).le
  | succ j ih =>
    let U := I.filter fun i => (C i).card < 2^(j+1)
    have hj' : j ≤ e := by omega
    change ∑ i ∈ U, (C i).card ≤ _
    rw [← sum_filter_add_sum_filter_not U (fun i => (C i).card < 2^j)]
    have small : (U.filter fun i => (C i).card < 2^j) ⊆ I.filter fun i => (C i).card < 2^j :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    have big : (U.filter fun i => ¬(C i).card < 2^j) ⊆ I.filter fun i => 2^j ≤ (C i).card :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,le_of_not_gt (mem_filter.mp h).2⟩
    have hc := (card_le_card big).trans (segments_sharp I C hg e j card hj' flat sep)
    apply le_trans (Nat.add_le_add
      ((sum_le_sum_of_subset_of_nonneg small fun _ _ _ => Nat.zero_le _).trans (ih hj'))
      ((sum_le_card_nsmul _ _ (2^(j+1)) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.le)).trans
       (Nat.mul_le_mul_right _ hc)))
    rw [show e-j = e-(j+1)+1 by omega,pow_succ 6, pow_succ 2 j]
    exact le_of_eq (by ring)

theorem six_bound : (6:ℝ) ≤ 2^((8:ℝ)/3) := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (8:ℝ)/3 * ↑(3:ℕ) = ↑(8:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

theorem dyad_numeric (e n : ℕ) (h : 2 ≤ n) (h' : n ≤ 3) :
    (6:ℝ)^(e/2000) * (2^(e-e/2000))^n ≤
    2 * (2^e : ℝ)^((n:ℝ) + (8/3 - n)/2000) := by
  have hk : e/2000 ≤ e := by omega
  have ha : (↑(e/2000) : ℝ) * 2000 ≤ e := by exact_mod_cast (by omega : e/2000*2000 ≤ e)
  have hb : (e:ℝ) < (↑(e/2000) + 1:ℝ) * 2000 := by
    exact_mod_cast (by omega : e < (e/2000+1)*2000)
  have h₀ : (0:ℝ) < 2 := by norm_num
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) six_bound (e/2000))
    (by positivity : (0:ℝ) ≤ (2^(e-e/2000))^n))
  rw [← Real.rpow_mul_natCast h₀.le, ←pow_mul, ←Real.rpow_natCast (2:ℝ) ((e-e/2000)*n),
      ← Real.rpow_add h₀,← Real.rpow_natCast_mul h₀.le, mul_comm (2:ℝ),← Real.rpow_add_one h₀.ne',
      Nat.cast_mul,Nat.cast_sub hk]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> norm_num <;> linarith

include hg card flat sep in
theorem short {q : ℕ} (hq : q = 2^e) :
    (↑(∑ i ∈ I with (C i).card < cutoff e, (C i).card) : ℝ) ≤
      96 * (q : ℝ)^((3:ℝ) - 1/6000) := by
  have h := short_nat I C hg e card flat sep (e-e/2000) (Nat.sub_le _ _)
  rw [show e - (e-e/2000) = e/2000 by omega] at h
  unfold cutoff
  apply le_trans (Nat.cast_le.mpr h)
  simp only [hq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  have hd := dyad_numeric e 3 (by decide) le_rfl
  rw [show (↑(3:ℕ):ℝ) + (8/3 - ↑(3:ℕ))/2000 = (3:ℝ)-1/6000 by norm_num] at hd
  linarith only [hd]

include hg card flat sep in
theorem long {q : ℕ} (hq : q = 2^e) :
    (↑(I.filter fun i => cutoff e ≤ (C i).card).card : ℝ) ≤
      16 * (q : ℝ)^((2:ℝ) + 1/3000) := by
  have h := segments_sharp I C hg e (e-e/2000) card (Nat.sub_le _ _) flat sep
  rw [show e - (e-e/2000) = e/2000 by omega] at h
  unfold cutoff
  apply le_trans (Nat.cast_le.mpr h)
  simp only [hq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  have hd := dyad_numeric e 2 le_rfl (by decide)
  rw [show (↑(2:ℕ):ℝ) + (8/3 - ↑(2:ℕ))/2000 = (2:ℝ)+1/3000 by norm_num] at hd
  linarith only [hd]

include hg card flat sep in
theorem isolated {q : ℕ} (hq : q = 2^e) (hne : ∀ i ∈ I, (C i).Nonempty) :
    (I.card : ℝ) ≤ 8 * (q : ℝ)^((8:ℝ)/3) := by
  have h := segments_sharp I C hg e 0 card (Nat.zero_le _) flat sep
  have hf : (I.filter fun i => 2^0 ≤ (C i).card) = I :=
    filter_true_of_mem fun i hi => by simpa using card_pos.mpr (hne i hi)
  rw [hf] at h
  simp only [Nat.sub_zero,pow_zero,one_pow,mul_one] at h
  apply le_trans (Nat.cast_le.mpr h)
  simp only [hq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (↑e:ℝ),Real.rpow_mul_natCast (by norm_num)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) six_bound e) (by norm_num)

end PL567.Geo
end

section
/- Deterministic structure behind Section 7.1. The nonbranching cells are
   grouped by their unique full transverse line. This also covers cells
   which become isolated only after the branching cells are removed. -/
namespace PL567.Geo
open Finset
open scoped Classical

noncomputable section
variable {K : Type} [Field K] [CharP K 2]
variable {β : K} {p r : Cell K} {d f : Dir K}

theorem touch (hg : Good β) (hp : p 3 ≠ 0) (_hr : r 3 ≠ 0)
    (hpq : Q β (r - p) = 0)
    (hd : trace β d p 0 = trace β f r 0) :
    r = trace β d p (r 3) := by
  have h : Q β (r - trace β d p 0) = 0 := by
    rw [hd, Q_symm, trace_diff, Q_smul, dir_null, mul_zero]
  exact common_trace hg hp.symm hpq h

omit [CharP K 2] in
theorem diff_layer (hne : r ≠ p) (hd : r = trace β d p (r 3)) : r 3 ≠ p 3 := by
  intro he
  apply hne
  rwa [he,trace_self] at hd

abbrev Line (K : Type) [Field K] := Cell K × Dir K

def line (β : K) (p : Cell K) (d : Dir K) : Line K := (trace β d p 0, d)

omit [CharP K 2] in
theorem line_eq (h : r = trace β d p (r 3)) : line β r d = line β p d := by
  unfold line
  conv_lhs => rw [h]
  rw [trace_trace]

theorem same_line (he : line β p d = line β r f) : Q β (r-p) = 0 := by
  have h₁ : trace β d p 0 = trace β f r 0 := congrArg Prod.fst he
  have h₂ : d = f := congrArg Prod.snd he
  subst f
  have h₃ := trace_null β d (trace β d p 0) (r 3) (p 3)
  rw [trace_trace,trace_trace,trace_self] at h₃
  conv at h₃ => lhs; arg 2; lhs; rw [←trace_trace β d p 0 (r 3),h₁,trace_trace,trace_self]
  exact h₃

variable {U : Type} {T : Finset U} {h : ℕ} {c : U → Cell K}
  {act : U → Dir K → Prop}

/-- The deterministic two-step property supplied by Lemma 6.3. -/
def Meet (β : K) (h : ℕ) (T : Finset U) (c : U → Cell K) (act : U → Dir K → Prop) : Prop :=
  ∀ X ⊆ T, ∀ Y ⊆ T, h ≤ (X : Finset U).card → h ≤ (Y : Finset U).card → Disjoint X Y →
    ∃ u ∈ X, ∃ v ∈ Y, ∃ d f : Dir K, act u d ∧ act v f ∧
       trace β d (c u) 0 = trace β f (c v) 0

def large [Fintype K] (T : Finset U) (c : U → Cell K) (h : ℕ) : Finset (Cell K) :=
  univ.filter fun p => h ≤ (T.filter fun u => c u = p).card

variable [Fintype K]
def links (β : K) (S : Finset (Cell K)) (p : Cell K) : Finset (Dir K) :=
  univ.filter fun d => ∃ r ∈ S, r ≠ p ∧ r = trace β d p (r 3)

theorem layers (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    (hp : p ∈ large T c h) (hr : r ∈ large T c h) (hne : r ≠ p)
    (hz : Q β (r - p) = 0) : r 3 ≠ p 3 := by
  let X := T.filter fun u => c u = p
  let Y := T.filter fun u => c u = r
  have hdis : Disjoint X Y := disjoint_left.mpr fun _ hu hv =>
    hne ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hu).2)
  obtain ⟨u,hu,v,hv,d,f,_,_,he⟩ := m X (filter_subset _ _) Y (filter_subset _ _)
    (mem_filter.mp hp).2 (mem_filter.mp hr).2 hdis
  have ep := (mem_filter.mp hu).2
  have er := (mem_filter.mp hv).2
  have hu' := hnz u (mem_filter.mp hu).1
  have hv' := hnz v (mem_filter.mp hv).1
  rw [ep,er] at he
  rw [ep] at hu'
  rw [er] at hv'
  exact diff_layer hne (touch hg hu' hv' hz he)

theorem mass {q : ℕ} (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    (hcard : Fintype.card K = q) : (large T c h).card ≤ q^3 := by
  let g := fun p : Cell K => (p 1,p 2,p 3)
  have hi : Set.InjOn g (large T c h : Set (Cell K)) := by
    intro p hp r hr he
    have h2 : p 2 = r 2 := congrArg (fun z => z.2.1) he
    have h1 : p 1 = r 1 := congrArg Prod.fst he
    have h3 : p 3 = r 3 := congrArg (fun z => z.2.2) he
    by_contra hn
    have hz : Q β (r-p) = 0 := by simp [Q,R,h1,h2,h3]
    exact layers hg hnz m hp hr (Ne.symm hn) hz h3.symm
  have hc := card_le_card_of_injOn g (fun x _ => mem_univ (g x)) hi
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,hcard] at hc
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hc

theorem inactive (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    (hd : d ∈ links β (large T c h) p) :
    (T.filter fun u => c u = p ∧ ¬act u d).card < h := by
  obtain ⟨r,hr,hne,he⟩ := (mem_filter.mp hd).2
  let X := T.filter fun u => c u = p ∧ ¬act u d
  let Y := T.filter fun u => c u = r
  have hdis : Disjoint X Y := disjoint_left.mpr fun _ hu hv =>
    hne ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hu).2.1)
  by_contra! hX
  obtain ⟨u,hu,v,hv,d',f,hact,_,hd'⟩ := m X (filter_subset _ _) Y (filter_subset _ _)
    hX (mem_filter.mp hr).2 hdis
  have ep := (mem_filter.mp hu).2.1
  have er := (mem_filter.mp hv).2
  have hu' := hnz u (mem_filter.mp hu).1
  have hv' := hnz v (mem_filter.mp hv).1
  rw [ep,er] at hd'
  rw [ep] at hu'
  rw [er] at hv'
  have hz : Q β (r-p) = 0 := by
    conv => lhs; arg 2; lhs; rw [he]
    rw [trace_diff,Q_smul,dir_null,mul_zero]
  have he' := touch hg hu' hv' hz hd'
  have hdd : d' = d := trace_inj (diff_layer hne he) (he'.symm.trans he)
  exact (mem_filter.mp hu).2.2 (hdd ▸ hact)

variable {S : Finset (Cell K)}

theorem pair_links (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    (hp : p ∈ large T c h) (hr : r ∈ large T c h)
    (hne : r ≠ p) (hz : Q β (r-p) = 0) :
    ∃ d, d ∈ links β (large T c h) p ∧ d ∈ links β (large T c h) r ∧
      line β p d = line β r d := by
  obtain ⟨d,he,_⟩ := unique_trace hg hz (layers hg hnz m hp hr hne hz)
  have he' : p = trace β d r (p 3) := by rw [he,trace_trace,trace_self]
  exact ⟨d,mem_filter.mpr ⟨mem_univ _,r,hr,hne,he⟩,
    mem_filter.mpr ⟨mem_univ _,p,hp,hne.symm,he'⟩,(line_eq he).symm⟩

/-- No subscriptions, one line, or two distinct lines, as applicable. -/
def pick (β : K) (S : Finset (Cell K)) (p : Cell K) : Finset (Dir K) :=
  Classical.choose (exists_subset_card_eq (min_le_left (links β S p).card 2))

omit [CharP K 2] in
theorem pick_spec (β : K) (S : Finset (Cell K)) (p : Cell K) :
    pick β S p ⊆ links β S p ∧ (pick β S p).card = min (links β S p).card 2 :=
  Classical.choose_spec (exists_subset_card_eq (min_le_left (links β S p).card 2))

omit [CharP K 2] in
theorem pick_card (β : K) (S : Finset (Cell K)) (p : Cell K) : (pick β S p).card ≤ 2 :=
  (pick_spec β S p).2.le.trans (min_le_right _ _)

def slice (β : K) (S : Finset (Cell K)) (n : ℕ) :=
  S.filter fun p => (links β S p).card = n

def sole (β : K) (S : Finset (Cell K)) (p : Cell K) : Dir K :=
  if he : (links β S p).card = 1 then (card_eq_one.mp he).choose else (1,0)

def key (β : K) (S : Finset (Cell K)) (p : Cell K) := line β p (sole β S p)

omit [CharP K 2] in
theorem sole_spec (hp : p ∈ slice β S 1) :
    links β S p = {sole β S p} ∧ pick β S p = {sole β S p} := by
  have hc : (links β S p).card = 1 := (mem_filter.mp hp).2
  have he : links β S p = {sole β S p} := by
    rw [sole,dite_eq_left hc]
    exact (card_eq_one.mp hc).choose_spec
  refine ⟨he,?_⟩
  rw [←he]
  exact eq_of_subset_of_card_le (pick_spec β S p).1 (by rw [(pick_spec β S p).2,hc];decide)

def pieces (β : K) (S : Finset (Cell K)) (l : Line K) :=
  (slice β S 1).filter fun p => key β S p = l

theorem pieces_flat (β : K) (S : Finset (Cell K)) (l : Line K) : Flat β (pieces β S l) := by
  intro x hx y hy
  exact same_line ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)

theorem pieces_sep (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {l l' : Line K} (hne : l ≠ l') (hp : p ∈ pieces β (large T c h) l)
    (hr : r ∈ pieces β (large T c h) l') : Q β (p-r) ≠ 0 := by
  intro hz
  obtain ⟨hp',hpk⟩ := mem_filter.mp hp
  obtain ⟨hr',hrk⟩ := mem_filter.mp hr
  have hne' : p ≠ r := fun he => hne (hpk.symm.trans ((congrArg _ he).trans hrk))
  obtain ⟨d,hd,hd',he⟩ := pair_links hg hnz m (mem_filter.mp hr').1 (mem_filter.mp hp').1 hne' hz
  rw [(sole_spec hr').1] at hd
  rw [(sole_spec hp').1] at hd'
  apply hne
  rw [←hpk,←hrk,key,key,←eq_of_mem_singleton hd,←eq_of_mem_singleton hd']
  exact he.symm

theorem isolated_cells (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {e q : ℕ} (card : Fintype.card K = 2^e) (hq : q = 2^e) :
    ((slice β (large T c h) 0).card : ℝ) ≤ 8 * (q:ℝ)^((8:ℝ)/3) := by
  apply isolated _ (fun x => {x}) hg e card _ _ hq (fun x _ => singleton_nonempty x)
  · intro i _ x hx y hy
    rw [eq_of_mem_singleton hx,eq_of_mem_singleton hy]
    simp [Q,R]
  · intro i hi l hl hil x hx y hy
    rw [eq_of_mem_singleton hx,eq_of_mem_singleton hy]
    intro hz
    obtain ⟨d,hd,_⟩ := pair_links hg hnz m (mem_filter.mp hl).1 (mem_filter.mp hi).1 hil hz
    exact (card_pos.mpr ⟨d,hd⟩).ne' (mem_filter.mp hl).2

def longLines (β : K) (S : Finset (Cell K)) (e : ℕ) :=
  (univ : Finset (Line K)).filter fun l => cutoff e ≤ (pieces β S l).card

def shortCells (β : K) (S : Finset (Cell K)) (e : ℕ) :=
  (slice β S 1).filter fun p => key β S p ∈
    (univ : Finset (Line K)).filter (fun l => (pieces β S l).card < cutoff e)

def multi (β : K) (S : Finset (Cell K)) :=
  S.filter fun p => 2 ≤ (links β S p).card

theorem long_lines (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {e q : ℕ} (card : Fintype.card K = 2^e) (hq : q = 2^e) :
    ((longLines β (large T c h) e).card : ℝ) ≤ 16 * (q:ℝ)^((2:ℝ)+1/3000) :=
  long univ _ hg e card (fun l _ => pieces_flat _ _ l)
    (fun _ _ _ _ hne _ hp _ hr => pieces_sep hg hnz m hne hp hr) hq

theorem short_cells (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {e q : ℕ} (card : Fintype.card K = 2^e) (hq : q = 2^e) :
    ((shortCells β (large T c h) e).card : ℝ) ≤ 96 * (q:ℝ)^((3:ℝ)-1/6000) := by
  rw [shortCells,←sum_card_fiberwise_eq_card_filter]
  exact short univ (pieces β (large T c h)) hg e card (fun l _ => pieces_flat _ _ l)
    (fun _ _ _ _ hne _ hp _ hr => pieces_sep hg hnz m hne hp hr) hq

def poor (β : K) (S : Finset (Cell K)) (e : ℕ) :=
  multi β S ∪ slice β S 0 ∪ shortCells β S e

omit [CharP K 2] in
theorem rich {e : ℕ} (hp : p ∈ S) (h : p ∉ poor β S e) :
    key β S p ∈ longLines β S e ∧ sole β S p ∈ pick β S p := by
  have h0 : (links β S p).card ≠ 0 :=
    fun he => h (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)))
  have h2 : ¬ 2 ≤ (links β S p).card :=
    fun he => h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)))
  have h1 : p ∈ slice β S 1 := mem_filter.mpr ⟨hp,by omega⟩
  constructor
  · exact mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun he =>
      h (mem_union_right _ (mem_filter.mpr ⟨h1,mem_filter.mpr ⟨mem_univ _,he⟩⟩))⟩
  · rw [(sole_spec h1).2]
    exact mem_singleton_self _

omit [CharP K 2] in
theorem rich_card {e : ℕ} (hp : p ∈ S) (h : p ∉ poor β S e) : (pick β S p).card = 1 := by
  have h0 : (links β S p).card ≠ 0 :=
    fun he => h (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)))
  have h2 : ¬ 2 ≤ (links β S p).card :=
    fun he => h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)))
  rw [(pick_spec β S p).2]
  omega

theorem poor_weight (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {e q : ℕ} (card : Fintype.card K = 2^e) (hq : q = 2^e) {a : ℝ} (ha : 0 ≤ a) :
    ∑ p ∈ poor β (large T c h) e, a^(pick β (large T c h) p).card ≤
      (q:ℝ)^3 * a^2 + 8*(q:ℝ)^((8:ℝ)/3) + 96*(q:ℝ)^((3:ℝ)-1/6000)*a := by
  let S := large T c h
  let w := fun p => a^(pick β S p).card
  have hw (x y : Finset (Cell K)) : ∑ p ∈ x ∪ y, w p ≤ (∑ p ∈ x, w p) + ∑ p ∈ y, w p := by
    rw [←sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => pow_nonneg ha _)
  apply le_trans (hw (multi β S ∪ slice β S 0) (shortCells β S e))
  apply add_le_add
  · apply le_trans (hw (multi β S) (slice β S 0))
    apply add_le_add
    · have h₂ : ∑ p ∈ multi β S, w p ≤ (multi β S).card • a^2 := by
        apply sum_le_card_nsmul
        intro p hp
        exact le_of_eq (by unfold w; rw [(pick_spec β S p).2,min_eq_right (mem_filter.mp hp).2])
      rw [nsmul_eq_mul] at h₂
      apply h₂.trans
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_filter_le S _).trans (mass hg hnz m (card.trans hq.symm))
    · have h₀ : ∑ p ∈ slice β S 0, w p ≤ (slice β S 0).card • (1:ℝ) := by
        apply sum_le_card_nsmul
        intro p hp
        simp only [w,(pick_spec β S p).2,(mem_filter.mp hp).2,min_eq_left (by decide : 0 ≤ 2),
          pow_zero,le_rfl]
      rw [nsmul_eq_mul,mul_one] at h₀
      exact h₀.trans (isolated_cells hg hnz m card hq)
  · have h₁ : ∑ p ∈ shortCells β S e, w p ≤ (shortCells β S e).card • a := by
      apply sum_le_card_nsmul
      intro p hp
      simp only [w,(sole_spec (mem_filter.mp hp).1).2,card_singleton,pow_one,le_rfl]
    rw [nsmul_eq_mul] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (short_cells hg hnz m card hq) ha)

theorem full_weight (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {e q : ℕ} (card : Fintype.card K = 2^e) (hq : q = 2^e) {a : ℝ} (ha : 0 ≤ a) :
    ∑ p ∈ large T c h, a^(pick β (large T c h) p).card ≤
      (q:ℝ)^3 * a^2 + 8*(q:ℝ)^((8:ℝ)/3) + 96*(q:ℝ)^((3:ℝ)-1/6000)*a + (q:ℝ)^3*a := by
  let S := large T c h
  rw [←sum_filter_add_sum_filter_not S (fun p => p ∈ poor β S e)]
  apply add_le_add
  · apply le_trans _ (poor_weight hg hnz m card hq ha)
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
      (fun _ _ _ => pow_nonneg ha _)
  · apply le_trans (sum_le_card_nsmul _ _ a (fun p hp => by
      rw [rich_card (mem_filter.mp hp).1 (mem_filter.mp hp).2,pow_one]))
    rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ ha
    exact_mod_cast (card_filter_le S _).trans (mass hg hnz m (card.trans hq.symm))

def Pass (β : K) (S : Finset (Cell K)) (p : Cell K) (active : Dir K → Prop) : Prop :=
  p ∈ S ∧ ∀ d ∈ pick β S p, active d

theorem loss (hg : Good β) (hnz : ∀ u ∈ T, c u 3 ≠ 0) (m : Meet β h T c act)
    {q : ℕ} (hcard : Fintype.card K = q) :
    (T.filter fun u => ¬Pass β (large T c h) (c u) (act u)).card ≤ q^4 * (2*h) := by
  let S := large T c h
  let X := T.filter fun u => ¬Pass β S (c u) (act u)
  have hs (p : Cell K) : (X.filter fun u => c u = p).card ≤ 2*h := by
    by_cases hp : p ∈ S
    · let Y := fun d : Dir K => T.filter (fun u => c u = p ∧ ¬act u d)
      have hsub : (X.filter fun u => c u = p) ⊆ (pick β S p).biUnion Y := by
        intro u hu
        obtain ⟨huX,he⟩ := mem_filter.mp hu
        obtain ⟨huT,hf⟩ := mem_filter.mp huX
        rw [he] at hf
        have hh : ¬∀ d ∈ pick β S p, act u d := fun hh => hf ⟨hp,hh⟩
        push Not at hh
        obtain ⟨d,hd,hnd⟩ := hh
        exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨huT,he,hnd⟩⟩
      apply (card_le_card hsub).trans
      apply card_biUnion_le.trans
      apply le_trans (sum_le_card_nsmul _ _ h (fun _ hd =>
        (inactive hg hnz m ((pick_spec β S p).1 hd)).le))
      rw [nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ (pick_card β S p)
    · apply le_trans (card_le_card (filter_subset_filter (fun u => c u = p)
        (show X ⊆ T from filter_subset _ _)))
      have hh : ¬ h ≤ (T.filter fun u => c u = p).card :=
        fun hh => hp (mem_filter.mpr ⟨mem_univ _,hh⟩)
      omega
  have ht := sum_le_card_nsmul univ (fun p => (X.filter fun u => c u = p).card) (2*h) (fun p _ => hs p)
  rw [sum_card_fiberwise_eq_card_filter,card_univ, nsmul_eq_mul, Nat.cast_id] at ht
  simpa [Cell, hcard, Fintype.card_fun, X, S] using ht

end
end PL567.Geo
end

section
/- Cartesian-product weight estimates. -/
namespace PL567.Geo
open Finset
open scoped Classical
noncomputable section

abbrev Ax := Fin 24

def err (q : ℕ) (a : ℝ) :=
  (q:ℝ)^3 * a^2 + 8*(q:ℝ)^((8:ℝ)/3) + 96*(q:ℝ)^((3:ℝ)-1/6000)*a

def total (q : ℕ) (a : ℝ) := err q a + (q:ℝ)^3*a

def lineCap (q : ℕ) := 16 * (q:ℝ)^((2:ℝ)+1/3000)

theorem err_nonneg (q : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ err q a := by
  unfold err
  positivity

theorem total_nonneg (q : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ total q a := by
  unfold total err
  positivity

variable {K U : Type} [Field K] [CharP K 2]
variable {β : K} {T : Finset U} {x : U → Ax → Cell K} {act : U → Ax → Dir K → Prop}
variable {e q h : ℕ} {A a B : ℝ}

def TupleBound (T : Finset U) (x : U → Ax → Cell K) (act : U → Ax → Dir K → Prop)
    (A a : ℝ) : Prop :=
  ∀ (p : Ax → Cell K) (D : Ax → Finset (Dir K)), (∀ i, (D i).card ≤ 2) →
    ((T.filter fun u => x u = p ∧ ∀ i, ∀ d ∈ D i, act u i d).card : ℝ) ≤
      A*a^(∑ i, (D i).card)

def LineBound (β : K) (T : Finset U) (x : U → Ax → Cell K) (act : U → Ax → Dir K → Prop)
    (B : ℝ) : Prop :=
  ∀ (anchor : Ax → Cell K) (d : Ax → Dir K),
    ((T.filter fun u => ∀ i, trace β (d i) (x u i) 0 = anchor i ∧ act u i (d i)).card:ℝ) ≤ B

private theorem partition {ι : Type} [DecidableEq ι] (T : Finset U) (f : U → ι)
    (J : Finset ι) (g : ι → ℝ) (hf : ∀ u ∈ T, f u ∈ J)
    (hg : ∀ i ∈ J, ((T.filter (fun u => f u = i)).card : ℝ) ≤ g i) :
    (T.card:ℝ) ≤ ∑ i ∈ J, g i := by
  have h := sum_le_sum hg
  rw [←Nat.cast_sum, sum_card_fiberwise_eq_card_filter,filter_true_of_mem hf] at h
  exact h

private theorem axis_all (T : Finset U) (good : U → Ax → Prop)
    (M : ℝ) (h : ∀ i, ∀ Y ⊆ T, (∀ u ∈ Y, ¬ good u i) → (Y.card : ℝ) ≤ M) :
    ∃ Y ⊆ T, (∀ u ∈ Y, ∀ i, good u i) ∧ (T.card : ℝ) ≤ 24*M + (Y.card:ℝ) := by
  let bad := fun u i => ¬ good u i
  let Z := T.filter (fun u => ∃ i, bad u i)
  let Y := T.filter (fun u => ¬∃ i, bad u i)
  let C := fun i => T.filter fun u => ¬good u i
  have hs : Z ⊆ univ.biUnion C := by
    intro u hu
    obtain ⟨hu',i,hi⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hu',hi⟩⟩
  have hi : (Z.card : ℝ) ≤ 24*M := by
    apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le))
    rw [Nat.cast_sum]
    have ht := sum_le_card_nsmul univ (fun i => ((C i).card : ℝ)) M
      (fun i _ => h i (C i) (filter_subset _ _) (fun _ hu => (mem_filter.mp hu).2))
    simpa only [nsmul_eq_mul, card_univ, Ax,Fintype.card_fin,Nat.cast_ofNat] using ht
  refine ⟨Y,filter_subset _ _,fun u hu i =>
    Classical.byContradiction fun he => (mem_filter.mp hu).2 ⟨i,he⟩,?_⟩
  have hc : Z.card + Y.card = T.card := card_filter_add_card_filter_not _
  rw [←hc,Nat.cast_add]
  exact add_le_add_left hi _

omit [CharP K 2] in
private theorem tuple_restrict (Y : Finset U) (hy : Y ⊆ T) (D : Ax → Cell K → Finset (Dir K))
    (hs : ∀ u ∈ Y, ∀ i, ∀ d ∈ D i (x u i), act u i d)
    (ht : TupleBound T x act A a) (p : Ax → Cell K) (hd : ∀ i, (D i (p i)).card ≤ 2) :
    ((Y.filter fun u => x u = p).card : ℝ) ≤ A * ∏ i, a^(D i (p i)).card := by
  rw [prod_pow_eq_pow_sum]
  apply le_trans _ (ht p (fun i => D i (p i)) hd)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨huY,he⟩ := mem_filter.mp hu
  apply mem_filter.mpr
  refine ⟨hy huY,he,?_⟩
  rw [← he]
  exact hs u huY

private theorem product_bound {ι : Type} (S : Ax → Finset ι)
    (w : Ax → ι → ℝ) (k : Ax) (hw : ∀ i p, 0 ≤ w i p)
    {M E : ℝ}
    (hf : ∀ i, i ≠ k → ∑ p ∈ S i, w i p ≤ M)
    (he : ∑ p ∈ S k, w k p ≤ E) :
    ∑ p ∈ Fintype.piFinset S, ∏ i, w i (p i) ≤ E*M^23 := by
  rw [←prod_univ_sum S w,←mul_prod_erase _ _ (mem_univ k)]
  have he' : 0 ≤ E := le_trans (sum_nonneg fun p _ => hw k p) he
  apply mul_le_mul he _ (prod_nonneg fun i _ => sum_nonneg fun p _ => hw i p) he'
  have hp := prod_le_prod₀ (s := (univ : Finset Ax).erase k) (g := fun _ => M)
    (f := fun i => ∑ p ∈ S i, w i p)
    (fun i _ => sum_nonneg fun p _ => hw i p) (fun i hi => hf i (mem_erase.mp hi).1)
  rw [prod_const,card_erase_of_mem (mem_univ k),card_univ,Fintype.card_fin] at hp
  exact hp

variable [Fintype K]

omit [CharP K 2] in
theorem tuple_bound (S : Ax → Finset (Cell K)) (k : Ax) (Y : Finset U)
    (hy : Y ⊆ T) (hs : ∀ u ∈ Y, ∀ i, Pass β (S i) (x u i) (act u i))
    (hp : ∀ u ∈ Y, x u k ∈ poor β (S k) e)
    (ht : TupleBound T x act A a) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hf : ∀ i, ∑ p ∈ S i, a^(pick β (S i) p).card ≤ total q a)
    (he : ∑ p ∈ poor β (S k) e, a^(pick β (S k) p).card ≤ err q a) :
    (Y.card:ℝ) ≤ A*(err q a*(total q a)^23) := by
  let D := fun i => pick β (S i)
  let W := fun i p => a^(D i p).card
  let R := fun i => if i = k then poor β (S k) e else S i
  have hcell (u : U) (hu : u ∈ Y) : x u ∈ Fintype.piFinset R := by
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i = k
    · subst i
      simpa [R] using hp u hu
    · simpa [R,hi] using (hs u hu i).1
  have hterm (p : Ax → Cell K) (_ : p ∈ Fintype.piFinset R) :
      ((Y.filter fun u => x u = p).card : ℝ) ≤ A * ∏ i, W i (p i) := by
    exact tuple_restrict Y hy D (fun u hu i => (hs u hu i).2) ht p (fun _ => pick_card _ _ _)
  apply (partition Y x (Fintype.piFinset R) (fun p => A * ∏ i, W i (p i)) hcell hterm).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hA
  apply product_bound R W k (fun i p => pow_nonneg ha _)
  · intro i hi
    simpa only [R,ite_eq_right hi] using hf i
  · simpa only [R,ite_eq_left rfl] using he

omit [CharP K 2] in
theorem lines_bound (S : Ax → Finset (Cell K)) (Y : Finset U)
    (hy : Y ⊆ T) (hs : ∀ u ∈ Y, ∀ i, Pass β (S i) (x u i) (act u i))
    (hp : ∀ u ∈ Y, ∀ i, x u i ∉ poor β (S i) e)
    (ht : LineBound β T x act B) (hB : 0 ≤ B)
    (hl : ∀ i, ((longLines β (S i) e).card:ℝ) ≤ lineCap q) :
    (Y.card:ℝ) ≤ (lineCap q)^24 * B := by
  let R := fun i => longLines β (S i) e
  let f := fun u i => key β (S i) (x u i)
  have hcell (u : U) (hu : u ∈ Y) : f u ∈ Fintype.piFinset R := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact (rich (hs u hu i).1 (hp u hu i)).1
  have hterm (p : Ax → Line K) (_ : p ∈ Fintype.piFinset R) :
      ((Y.filter fun u => f u = p).card : ℝ) ≤ B := by
    apply le_trans _ (ht (fun i => (p i).1) (fun i => (p i).2))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    obtain ⟨huY,he⟩ := mem_filter.mp hu
    subst p
    exact mem_filter.mpr ⟨hy huY,fun i =>
      ⟨rfl,(hs u huY i).2 _ (rich (hs u huY i).1 (hp u huY i)).2⟩⟩
  apply (partition Y f (Fintype.piFinset R) (fun _ => B) hcell hterm).trans
  rw [sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod]
  apply mul_le_mul_of_nonneg_right _ hB
  have h := prod_le_prod₀ (s := (univ : Finset Ax)) (g := fun _ => lineCap q)
    (f := fun i => ((R i).card:ℝ)) (fun _ _ => Nat.cast_nonneg _) (fun i _ => hl i)
  rw [prod_const,card_univ,Fintype.card_fin] at h
  exact h

/-- Finite deterministic count before asymptotic simplification. -/
theorem count (hg : Good β) (card : Fintype.card K = 2^e) (hq : q = 2^e)
    (hnz : ∀ u ∈ T, ∀ i, x u i 3 ≠ 0)
    (hm : ∀ i, Meet β h T (fun u => x u i) (fun u => act u i))
    (ht : TupleBound T x act A a) (hl : LineBound β T x act B)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hB : 0 ≤ B) :
    (T.card:ℝ) ≤ 24*((q:ℝ)^4 * (2*(h:ℝ))) +
      (24 * (A * (err q a * (total q a)^23)) + (lineCap q)^24 * B) := by
  let S := fun i => large T (fun u => x u i) h

  obtain ⟨Y,hy,hs,hloss⟩ := axis_all T (fun u i => Pass β (S i) (x u i) (act u i))
    ((q:ℝ)^4 * (2*(h:ℝ))) (by
      intro i Z hz hfail
      have hsub : Z ⊆ T.filter (fun u => ¬Pass β (S i) (x u i) (act u i)) :=
        fun _ hu => mem_filter.mpr ⟨hz hu,hfail _ hu⟩
      have h₀ := loss hg (fun u hu => hnz u hu i) (hm i) (card.trans hq.symm)
      exact_mod_cast ((card_le_card hsub).trans h₀))
  apply hloss.trans
  apply add_le_add le_rfl
  obtain ⟨Z,hz,hr,hbad⟩ := axis_all Y (fun u i => x u i ∉ poor β (S i) e)
    (A * (err q a * (total q a)^23)) (by
      intro i V hv hp
      exact tuple_bound S i V (hv.trans hy) (fun u hu => hs u (hv hu))
        (fun _ hu => not_not.mp (hp _ hu)) ht hA ha
        (fun k => full_weight hg (fun u hu => hnz u hu k) (hm k) card hq ha)
        (poor_weight hg (fun u hu => hnz u hu i) (hm i) card hq ha))
  exact hbad.trans (add_le_add le_rfl (lines_bound S Z (hz.trans hy)
    (fun u hu => hs u (hz hu)) hr hl hB
    (fun k => long_lines hg (fun u hu => hnz u hu k) (hm k) card hq)))

end
end PL567.Geo
end

section
/- Final asymptotic estimates for a fixed positive density. -/
namespace PL567.Geo
open Finset Filter Scale
open scoped Classical Topology
noncomputable section

def decay : ℝ := 1/15000
def rate : ℝ := (3:ℝ) - a
def expo : ℝ := (336:ℝ) - eta
def coeff (C : ℝ) := 48 + (24*(C*(105*106^23)) + 16^24*C)

variable {q : ℕ}

theorem err_upper (hq : 1 ≤ q) :
    err q (activation q) ≤ 105*(q:ℝ)^(rate-1/6000) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₂ : (q:ℝ)^3 * activation q ^ 2 ≤ (q:ℝ)^(rate-1/6000) := by
    rw [activation,←Real.rpow_mul_natCast hp.le,mul_comm ((q:ℝ)^3),←Real.rpow_add_natCast hp.ne']
    apply Real.rpow_le_rpow_of_exponent_le h1
    norm_num [rate,a,gamma,eta]
  have h₀ : (q:ℝ)^((8:ℝ)/3) ≤ (q:ℝ)^(rate-1/6000) := by
    apply Real.rpow_le_rpow_of_exponent_le h1
    norm_num [rate,a,gamma,eta]
  have h₁ : (q:ℝ)^((3:ℝ)-1/6000)*activation q = (q:ℝ)^(rate-1/6000) := by
    rw [activation,← Real.rpow_add hp]
    unfold rate
    congr 1
    ring
  unfold err
  rw [mul_assoc 96,h₁]
  linarith only [h₂,h₀]

theorem total_upper (hq : 1 ≤ q) :
    total q (activation q) ≤ 106*(q:ℝ)^rate := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₂ : (q:ℝ)^3 * activation q = (q:ℝ)^rate := by
    rw [activation,mul_comm ((q:ℝ)^3),←Real.rpow_add_natCast hp.ne']
    simp [rate,sub_eq_add_neg,add_comm]
  have h₁ : (q:ℝ)^(rate-1/6000) ≤ (q:ℝ)^rate :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  unfold total
  rw [h₂]
  linarith only [h₁,err_upper hq]

theorem loss_upper (hq : 1 ≤ q) :
    24*((q:ℝ)^4 * (2*(h q:ℝ))) ≤ 48 * ((t q:ℝ) * (q:ℝ)^(-decay)) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₁ : (h q:ℝ) ≤ (t q:ℝ)/(q:ℝ)^5 := Nat.floor_le (by positivity)
  calc
    _ ≤ 24*((q:ℝ)^4 * (2*((t q:ℝ)/(q:ℝ)^5))) := by gcongr
    _ = 48 * ((t q:ℝ) * (q:ℝ)^(-(1:ℝ))) := by
      rw [Real.rpow_neg hp.le,Real.rpow_one]
      field_simp
      <;> ring
    _ ≤ _ := by
      gcongr
      norm_num [decay]

theorem small_upper (hq : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C) :
    24 * (C*d q / (b q : ℝ) * (err q (activation q) * total q (activation q)^23)) ≤
      24*(C*(105*106^23)) * ((t q:ℝ)*(q:ℝ)^(-decay)) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hpos : 0 ≤ activation q := Real.rpow_nonneg hp.le _
  have ht := total_nonneg q hpos
  have he := err_nonneg q hpos
  have hA : C*d q / (b q : ℝ) = C*(q:ℝ)^((2881:ℝ)/10-24) := by
    rw [d,b,Nat.cast_pow,mul_div_assoc,←Real.rpow_sub_natCast hp.ne']
    norm_num
  rw [hA]
  calc
    _ ≤ 24*(C*(q:ℝ)^((2881:ℝ)/10-24) *
        (105*(q:ℝ)^(rate-1/6000)*(106*(q:ℝ)^rate)^23)) := by
      gcongr
      · exact err_upper hq
      · exact total_upper hq
    _ = 24*(C*(105*106^23)) * ((q:ℝ)^((2881:ℝ)/10-24) * (q:ℝ)^(rate-1/6000)
        * ((q:ℝ)^rate)^23) := by ring
    _ = 24*(C*(105*106^23)) * (x q*(q:ℝ)^(-decay)) := by
      unfold x
      rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
      congr 2
      norm_num [rate,a,gamma,eta,decay]
    _ ≤ _ := by gcongr; exact x_le q

theorem long_upper (hq : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C) :
    (lineCap q)^24 * (C*(activation q)^24*d q*(q:ℝ)^((-1:ℝ)/72)) ≤
      16^24*C * ((t q:ℝ)*(q:ℝ)^(-decay)) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  let r : ℝ := (2+1/3000)*24 + -a*24 + 2881/10 + -1/72
  have hr : r ≤ (336 - eta) + -decay := by norm_num [r,a,gamma,eta,decay]
  calc
    _ = 16^24*C * (((q:ℝ)^((2:ℝ)+1/3000))^24 * ((q:ℝ)^(-a))^24 *
        (q:ℝ)^((2881:ℝ)/10) * (q:ℝ)^((-1:ℝ)/72)) := by
      unfold lineCap activation d
      ring
    _ = 16^24*C * (q:ℝ)^r := by
      rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le,
          ←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
      norm_num [r]
    _ ≤ 16^24*C * (q:ℝ)^((336 - eta) + -decay) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hr) (by positivity)
    _ ≤ _ := by
      rw [Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (x_le q) (by positivity)) (by positivity)

theorem numeric (hq : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C) :
    24*((q:ℝ)^4 * (2*(h q:ℝ))) +
      (24 * (C*d q / (b q : ℝ) * (err q (activation q) * total q (activation q)^23)) +
      (lineCap q)^24 * (C*(activation q)^24*d q*(q:ℝ)^((-1:ℝ)/72))) ≤
       coeff C * (q:ℝ)^(-decay) * (t q:ℝ) := by
  apply le_trans (add_le_add (loss_upper hq) (add_le_add (small_upper hq hC) (long_upper hq hC)))
  unfold coeff
  exact le_of_eq (by ring)

theorem sparse (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ (e : ℕ), q = 2^e →
      ∀ {K : Type} [Field K] [CharP K 2] [Fintype K], Fintype.card K = q →
      ∀ {β : K}, Good β → ∀ {U : Type} (T : Finset U) (x : U → Ax → Cell K)
      (act : U → Ax → Dir K → Prop),
      (∀ u ∈ T, ∀ i, x u i 3 ≠ 0) →
      (∀ i, Meet β (h q) T (fun u => x u i) (fun u => act u i)) →
      TupleBound T x act (C*d q/(b q:ℝ)) (activation q) →
      LineBound β T x act (C*(activation q)^24*d q*(q:ℝ)^((-1:ℝ)/72)) →
      (T.card:ℝ) < ε*(t q : ℝ) := by
  have hlim : Tendsto (fun q : ℕ => (q:ℝ)^(-decay)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num [decay] : 0 < decay)).comp tendsto_natCast_atTop_atTop
  have hlim' : Tendsto (fun q : ℕ => coeff C * (q:ℝ)^(-decay)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (coeff C)
  filter_upwards [eventually_ge_atTop 1,hlim'.eventually (gt_mem_nhds hε)] with q hq hsmall
  intro e he K _ _ _ hK β hg U T x act hnz hm ht hl
  have htq : 0 < (t q:ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast (show 0 < q from hq) : (0:ℝ) < q)
      ((x_ge_q hq).trans (x_le q))
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hsmall htq)
  apply le_trans _ (numeric hq hC)
  apply count hg (hK.trans he) he hnz hm ht hl <;> simp only [d,b,activation] <;> positivity

end
end PL567.Geo
end

section
/- Independent development following P. Liu, Erdős 567, sections 3.3,
4.2 and 6.1. Use one family of embeddings for each stage of lifting. -/
open SimpleGraph
namespace PL567
variable {V S I : Type} (A : I → S ↪ V)
  {G : SimpleGraph S} {i j k : I} {a b x y z : V} {u v : S} {P Q : I → Prop}

def Inside (i : I) (x : V) : Prop := ∃ u, A i u = x

/-- A hypergraph of girth at least four in terms of its incident points. -/
structure Clean : Prop where
  single : ∀ ⦃i j x y⦄, x ≠ y → Inside A i x → Inside A i y →
    Inside A j x → Inside A j y → i = j
  triangle : ∀ ⦃i j k x y z⦄, x ≠ y → y ≠ z → z ≠ x →
    Inside A i x → Inside A i y → Inside A j y → Inside A j z →
    Inside A k z → Inside A k x → i = j ∨ j = k ∨ k = i

def Copies (G : SimpleGraph S) (P : I → Prop) : SimpleGraph V where
  Adj x y := ∃ i, P i ∧ ∃ u v, G.Adj u v ∧ A i u = x ∧ A i v = y
  symm := by
    constructor
    rintro x y ⟨i,hi,u,v,e,rfl,rfl⟩
    exact ⟨i,hi,v,u,e.symm,rfl,rfl⟩
  loopless := ⟨by
    rintro x ⟨i,_,u,v,e,rfl,h⟩
    exact e.ne ((A i).injective h.symm)⟩

def Shadow := Copies A ⊤ (fun _ => True)

variable {A}

theorem inside (i : I) (u : S) : Inside A i (A i u) := ⟨u,rfl⟩

theorem Copies.inject (h : P i) (e : G.Adj u v) : (Copies A G P).Adj (A i u) (A i v) :=
  ⟨i,h,u,v,e,rfl,rfl⟩

theorem Copies.mono (h : ∀ i, P i → Q i) : Copies A G P ≤ Copies A G Q := by
  rintro x y ⟨i,hi,t⟩
  exact ⟨i,h _ hi,t⟩

theorem Copies.shadow : Copies A G P ≤ Shadow A := by
  rintro x y ⟨i,_,u,v,e,rfl,rfl⟩
  exact ⟨i,trivial,u,v,e.ne,rfl,rfl⟩

theorem Clean.join (c : Clean A) (ne : x ≠ y) (ix : Inside A i x) (iy : Inside A i y)
    (xz : (Copies A G P).Adj x z) (yz : (Copies A G P).Adj y z) : Inside A i z := by
  obtain ⟨j,_,v,w,e,ev,ew⟩ := Copies.shadow yz
  obtain ⟨k,_,s,t,d,es,et⟩ := Copies.shadow xz.symm
  have jy : Inside A j y := ⟨v,ev⟩
  have jz : Inside A j z := ⟨w,ew⟩
  have kz : Inside A k z := ⟨s,es⟩
  have kx : Inside A k x := ⟨t,et⟩
  rcases c.triangle ne yz.ne xz.ne.symm ix iy jy jz kz kx with rfl|rfl|rfl
  · exact jz
  · rw [c.single ne ix iy kx jy]
    exact jz
  · exact kz

theorem Clean.reflect (c : Clean A) (e : (Copies A G P).Adj (A i u) (A i v)) :
    P i ∧ G.Adj u v := by
  have ne := e.ne
  obtain ⟨j,hj,s,t,d,es,et⟩ := e
  have h := c.single ne (inside i u) (inside i v) ⟨s,es⟩ ⟨t,et⟩
  subst j
  rw [← (A i).injective es,← (A i).injective et]
  exact ⟨hj,d⟩

theorem Clean.pages (c : Clean A) (p : Pages (Copies A G P) a b x y) :
    ∃ i, P i ∧ ∃ u v s t, Pages G u v s t ∧
      A i u = a ∧ A i v = b ∧ A i s = x ∧ A i t = y := by
  obtain ⟨i,h,u,v,e,eu,ev⟩ := p.root
  obtain ⟨s,es⟩ := c.join p.root.ne ⟨u,eu⟩ ⟨v,ev⟩ p.xa.symm p.xb.symm
  obtain ⟨t,et⟩ := c.join p.root.ne ⟨u,eu⟩ ⟨v,ev⟩ p.ya.symm p.yb.symm
  refine ⟨i,h,u,v,s,t,?_,eu,ev,es,et⟩
  subst a b x y
  exact ⟨e,(c.reflect p.xa).2,(c.reflect p.xb).2,(c.reflect p.ya).2,(c.reflect p.yb).2,
    fun hst => p.ne (congrArg (A i) hst)⟩

theorem Clean.safe (c : Clean A) (s : Safe G) : Safe (Copies A G P) := by
  intro a b x y z r xa xb ya yb ne xz yz
  obtain ⟨i,_,u,v,f,g,p,rfl,rfl,rfl,rfl⟩ := c.pages ⟨r,xa,xb,ya,yb,ne⟩
  obtain ⟨w,rfl⟩ := c.join ne (inside i f) (inside i g) xz yz
  exact (s p.root p.xa p.xb p.ya p.yb p.ne (c.reflect xz).2 (c.reflect yz).2).imp
    (congrArg (A i)) (congrArg (A i))

theorem Clean.pages_in_shadow (c : Clean A) (d : D (Copies A G P) x y) :
    (Shadow A).Adj x y := by
  obtain ⟨a,b,p⟩ := d
  obtain ⟨i,_,u,v,s,t,w,_,_,rfl,rfl⟩ := c.pages p
  exact ⟨i,trivial,s,t,w.ne,rfl,rfl⟩

theorem Clean.nonadj (c : Clean A) (s : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v)
    (d : D (Copies A G P) x y) : ¬(Copies A G P).Adj x y := by
  obtain ⟨a,b,p⟩ := d
  obtain ⟨i,_,u,v,s',t,w,_,_,rfl,rfl⟩ := c.pages p
  exact fun e => s w.d (c.reflect e).2

section Project
variable {W J : Type} {B : J → S ↪ W} {π : V → W} {f : I → J}

structure Project (A : I → S ↪ V) (B : J → S ↪ W) (π : V → W) (f : I → J) : Prop where
  map : ∀ i u, π (A i u) = B (f i) u

theorem Project.inside (m : Project A B π f) (h : Inside A i x) :
    Inside B (f i) (π x) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,(m.map i u).symm⟩

theorem Project.ne (m : Project A B π f) (h : x ≠ y)
    (ix : Inside A i x) (iy : Inside A i y) : π x ≠ π y := by
  obtain ⟨u,rfl⟩ := ix
  obtain ⟨v,rfl⟩ := iy
  rw [m.map,m.map]
  exact (B _).injective.ne (fun e => h (congrArg (A i) e))

theorem Project.edge (m : Project A B π f) (e : (Copies A G P).Adj x y) :
    (Copies B G (fun _ => True)).Adj (π x) (π y) := by
  obtain ⟨i,_,u,v,e,rfl,rfl⟩ := e
  exact ⟨f i,trivial,u,v,e,(m.map i u).symm,(m.map i v).symm⟩

theorem Project.page (m : Project A B π f) (c : Clean A) (p : D (Copies A G P) x y) :
    D (Copies B G (fun _ => True)) (π x) (π y) := by
  obtain ⟨a,b,p⟩ := p
  refine ⟨π a,π b,m.edge p.root,m.edge p.xa,m.edge p.xb,m.edge p.ya,m.edge p.yb,?_⟩
  obtain ⟨i,_,u,v,s,t,w,_,_,rfl,rfl⟩ := c.pages p
  exact m.ne p.ne (PL567.inside i s) (PL567.inside i t)

theorem Project.clean (m : Project A B π f) (c : Clean B)
    (single : ∀ ⦃i j x y⦄, f i = f j → x ≠ y → Inside A i x → Inside A i y →
      Inside A j x → Inside A j y → i = j)
    (tri : ∀ ⦃i j k x y z⦄, f i = f j → f j = f k → x ≠ y → y ≠ z → z ≠ x →
      Inside A i x → Inside A i y → Inside A j y → Inside A j z →
      Inside A k z → Inside A k x → i = j ∨ j = k ∨ k = i) : Clean A := by
  constructor
  · intro i j x y ne ix iy jx jy
    exact single (c.single (m.ne ne ix iy) (m.inside ix) (m.inside iy)
      (m.inside jx) (m.inside jy)) ne ix iy jx jy
  · intro i j k x y z xy yz zx ix iy jy jz kz kx
    have a := m.ne xy ix iy
    have b := m.ne yz jy jz
    have d := m.ne zx kz kx
    have fi := m.inside ix
    have ft := m.inside iy
    have gj := m.inside jy
    have gs := m.inside jz
    have hk := m.inside kz
    have hr := m.inside kx
    have e : Inside B (f i) (π z) :=
      c.join (G:=⊤) (P:=fun _ => True) a fi ft
        (by obtain ⟨u,hu⟩ := hr; obtain ⟨v,hv⟩ := hk
            exact ⟨f k,trivial,u,v,fun he => d (hv.symm.trans ((congrArg (B _) he.symm).trans hu)),hu,hv⟩)
        (by obtain ⟨u,hu⟩ := gj; obtain ⟨v,hv⟩ := gs
            exact ⟨f j,trivial,u,v,fun he => b (hu.symm.trans ((congrArg (B _) he).trans hv)),hu,hv⟩)
    have h := c.single b ft e gj gs
    have l := c.single d e fi hk hr
    exact tri h (h.symm.trans l) xy yz zx ix iy jy jz kz kx

end Project

def Keep (A : I → S ↪ V) (O : V → V → Prop) (i : I) : Prop :=
  ∀ u v, u ≠ v → ¬ O (A i u) (A i v)

theorem Clean.retains {O : V → V → Prop} {B B' : SimpleGraph V}
    (c : Clean A) (s : Supplement (Copies A G P) B)
    (hb : B' ≤ B) (he : ∀ ⦃x y⦄, B'.Adj x y → ¬ O x y) :
    Retains (Copies A G P ⊔ B) (Copies A G (fun i => P i ∧ Keep A O i) ⊔ B') O := by
  have sub : Copies A G (fun i => P i ∧ Keep A O i) ≤ Copies A G P :=
    Copies.mono (fun _ h => h.1)
  have step : Supplement (Copies A G (fun i => P i ∧ Keep A O i)) B' :=
    ⟨fun _ _ e => ⟨fun w => (s.candidate (hb e)).1 (w.mono sub),
      fun w => (s.candidate (hb e)).2 (w.mono sub)⟩,
     fun _ _ w d => s.avoid_pair (w.imp (fun t => sub t) (fun t => t.mono sub)) (d.mono hb),
     fun _ _ e w => s.avoid_triangle (hb e) (w.mono hb)⟩
  refine ⟨sup_le_sup sub hb,?_,?_⟩
  · rintro x y (⟨i,h,u,v,e,rfl,rfl⟩|e)
    · exact h.2 u v e.ne
    · exact he e
  · intro x y d
    obtain ⟨a,b,p⟩ := d
    obtain ⟨i,h,u,v,s,t,w,_,_,rfl,rfl⟩ := c.pages (step.pages p)
    exact h.2 s t w.ne

end PL567
end

section
/- A common language for the lift and blocking arguments, P. Liu §§4–6. -/
namespace PL567
open SimpleGraph Finset
open scoped Classical

structure Frame (U V : Type) where
  label : U → V
  P : SimpleGraph V
  L : SimpleGraph V
  J : SimpleGraph U
  sub : L ≤ P
  edge : ∀ ⦃x y⦄, J.Adj x y → L.Adj (label x) (label y)
  page : ∀ ⦃x y⦄, D J x y → P.Adj (label x) (label y) ∧ ¬ L.Adj (label x) (label y)

namespace Frame
variable {U V : Type} (p : Frame U V)

def F (z : V) (x : U) : Prop := p.P.Adj z (p.label x)
def Nbr (z : V) (x : U) : Prop := p.L.Adj z (p.label x)
def Apart (x y : U) : Prop := p.label x ≠ p.label y ∧ ¬ p.P.Adj (p.label x) (p.label y)
def Link (x y : U) : Prop := p.J.Adj x y ∨ D p.J x y

def Candidate (x y : U) : Prop :=
  p.Apart x y ∧ (∃ z, p.Nbr z x ∧ p.Nbr z y) ∧ ¬ EE p.J x y ∧ ¬ ED p.J x y ∧ ¬ ED p.J y x

def Through (z : V) (x y : U) : Prop :=
  ∃ w, p.label w = z ∧ p.J.Adj x w ∧ p.J.Adj y w

def Path (B : SimpleGraph U) (x y w : U) : Prop :=
  (p.Link x w ∧ B.Adj y w) ∨ (p.Link y w ∧ B.Adj x w) ∨ (B.Adj x w ∧ B.Adj y w)

def Blocked (B : SimpleGraph U) (x y : U) : Prop :=
  ¬ p.Apart x y ∨ (∃ z, (p.Nbr z x ∧ p.F z y) ∨ (p.Nbr z y ∧ p.F z x)) ∨
    ∃ w, p.Path B x y w

structure Profile [Fintype U] [Fintype V] (q : ℕ) : Prop where
  fiber : ∀ z, (univ.filter fun x => p.label x = z).card = Scale.M q
  degree : ∀ z, ((univ.filter (p.P.Adj z)).card : ℝ) ≤ Scale.D0 q
  common : ∀ ⦃x y⦄, x ≠ y → (univ.filter fun z => p.P.Adj x z ∧ p.P.Adj y z).card ≤ q^2
  transfer : ∀ ⦃x y⦄, x ≠ y → ¬ p.P.Adj x y →
    ((univ.filter fun z => p.P.Adj x z ∧ EE p.P z y).card : ℝ) ≤ Scale.d q / (q:ℝ)^17
  per : ∀ x z, (univ.filter fun w => p.label w = z ∧ p.Link x w).card ≤ 2 * Scale.b q ^ 2

variable {p} {x y z : U} {w : V} {B : SimpleGraph U}

theorem Nbr.f (h : p.Nbr w x) : p.F w x := p.sub h

theorem Link.f (h : p.Link x y) : p.F (p.label y) x :=
  h.elim (fun e => p.sub (p.edge e.symm)) (fun d => (p.page d.symm).1)

theorem Apart.symm (h : p.Apart x y) : p.Apart y x := ⟨h.1.symm,fun e => h.2 e.symm⟩

theorem Link.symm (h : p.Link x y) : p.Link y x := h.imp Adj.symm D.symm

theorem Candidate.symm (h : p.Candidate x y) : p.Candidate y x := by
  obtain ⟨a,⟨i,hx,hy⟩,n,b,c⟩ := h
  exact ⟨a.symm,⟨i,hy,hx⟩,fun ⟨z,yz,xz⟩ => n ⟨z,xz,yz⟩,c,b⟩

theorem Path.symm (h : p.Path B x y z) : p.Path B y x z := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h.symm)

theorem Blocked.symm (h : p.Blocked B x y) : p.Blocked B y x := by
  rcases h with h|⟨w,h⟩|⟨z,h⟩
  · exact .inl (fun t => h t.symm)
  · exact .inr (.inl ⟨w,h.symm⟩)
  · exact .inr (.inr ⟨z,h.symm⟩)

theorem blocks (u : Supplement p.J B) : Blocks (p.J ⊔ B) (p.Blocked B) := by
  constructor
  · rintro x y _ ⟨z,(xz|xz),(yz|yz)⟩
    · exact .inr (.inl ⟨p.label z,.inl ⟨p.edge xz.symm,p.sub (p.edge yz.symm)⟩⟩)
    · exact .inr (.inr ⟨z,.inl ⟨.inl xz,yz⟩⟩)
    · exact .inr (.inr ⟨z,.inr (.inl ⟨.inl yz,xz⟩)⟩)
    · exact .inr (.inr ⟨z,.inr (.inr ⟨xz,yz⟩)⟩)
  · rintro x y _ ⟨z,(xz|xz),yz⟩
    · exact .inr (.inl ⟨p.label z,.inl ⟨p.edge xz.symm,(p.page (u.eqD.mp yz).symm).1⟩⟩)
    · exact .inr (.inr ⟨z,.inr (.inl ⟨.inr (u.eqD.mp yz),xz⟩)⟩)

end Frame
end PL567
end

section
/- Relative placement in P. Liu, Erdős 567 (2026-12-13), Lemma 6.1.
   We use only the relative permutation, hence do not need two copies of
   the probability space. The label-only assertions do not inspect any edges. -/
namespace PL567.Position
open Finset
open scoped Classical
noncomputable section

variable {U V : Type} [Fintype U]

def cnt (P : Equiv.Perm U → Prop) : ℝ :=
  ((univ.filter P).card : ℝ)

def fail (E : Equiv.Perm U → Prop) : ℝ :=
  cnt (fun σ => ¬ E σ) / Fintype.card (Equiv.Perm U)

theorem fail_symm (E : Equiv.Perm U → Prop) :
    fail (fun σ => E σ.symm) = fail E := by
  unfold fail cnt
  congr 2
  refine card_bij' (fun σ _ => σ.symm) (fun σ _ => σ.symm) ?_ ?_ ?_ ?_ <;> simp

omit [Fintype U] in
def Uniform (π π' : U → V) (q : ℕ) (σ : Equiv.Perm U) : Prop :=
  ∀ T : Finset U, T.card = Scale.t q →
    Scale.t q ≤ 3 * (T.image π).card ∨ Scale.t q ≤ 3 * (T.image (π' ∘ σ)).card

def Thin (π : U → V) (O : U → U → Prop) (q : ℕ) (σ : Equiv.Perm U) : Prop :=
  ∀ z v, ((univ.filter fun x => π x = z ∧ O v (σ x)).card : ℝ) ≤
    (Scale.M q : ℝ) / (q:ℝ)^9

def Meet (p p' : Frame U V) (q : ℕ) (σ : Equiv.Perm U) : Prop :=
  ∀ z w, ((univ.filter fun x => p.F z x ∧ p'.F w (σ x)).card : ℝ) ≤
    (Scale.h q : ℝ) / (q:ℝ)

def Sparse (O : U → U → Prop) (q : ℕ) : Prop :=
  ∀ v, ((univ.filter (O v)).card : ℝ) ≤ (Scale.N q : ℝ) / (q:ℝ)^13

def weight (q D : ℕ) : ℝ := Scale.activation q ^ 24 * Scale.d q / (D:ℝ)

def Stars (H : Finset (Finset (Finset U))) (C : ℝ) (q D : ℕ) : Prop :=
  H.card ≤ q ^ 800 ∧ ∀ S ∈ H, (S.card : ℝ) ≤ C * weight q D ∧
    ∃ c : U, (∀ T ∈ S, T.card ≤ q ∧ c ∈ T) ∧
      ∀ T ∈ S, ∀ T' ∈ S, T ≠ T' → ∀ x ∈ T, x ∈ T' → x = c

def Hit (O : U → U → Prop) (σ : Equiv.Perm U) (T : Finset U) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ O (σ x) (σ y)

def Clean (H : Finset (Finset (Finset U))) (O : U → U → Prop)
    (q D : ℕ) (σ : Equiv.Perm U) : Prop :=
  ∀ S ∈ H, ((S.filter (Hit O σ)).card : ℝ) ≤ weight q D / (q:ℝ)

variable {I : Type}

lemma cnt_union (s : Finset I) (P : Equiv.Perm U → Prop)
    (Q : I → Equiv.Perm U → Prop) {b : ℝ}
    (cover : ∀ σ, P σ → ∃ i ∈ s, Q i σ)
    (bound : ∀ i ∈ s, cnt (Q i) ≤ b) :
    cnt P ≤ (s.card:ℝ) * b := by
  let B := fun i => univ.filter (Q i)
  have incl : univ.filter P ⊆ s.biUnion B := by
    intro σ h
    obtain ⟨i,hi,e⟩ := cover σ (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have t := (card_le_card incl).trans card_biUnion_le
  calc
    cnt P ≤ ((∑ i ∈ s, (B i).card : ℕ):ℝ) := by unfold cnt; exact_mod_cast t
    _ = ∑ i ∈ s, cnt (Q i) := by simp [B,cnt]
    _ ≤ ∑ _ ∈ s, b := sum_le_sum bound
    _ = _ := by simp

lemma fail_le (E : Equiv.Perm U → Prop) {b : ℝ}
    (h : cnt (fun σ => ¬ E σ) ≤ (Fintype.card (Equiv.Perm U) : ℝ)*b) :
    fail E ≤ b := by
  refine (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm U)) :
    (0:ℝ) < Fintype.card (Equiv.Perm U))).mpr ?_
  rw [mul_comm]
  exact h

end
end PL567.Position
end

section
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section
variable {K S I V : Type} [Field K]
variable {β : K} {ω : Draw S K} {l g k : Path K} {a b c : S} {u : Addr K}

theorem pathThrough_eq (ha : pointAt β ω l a = u) :
    pathThrough β ω.1 a u (ω.2.1 a) (fun i => (l i).1) = l := by
  subst u
  funext i
  refine Prod.ext rfl ?_
  change foot β (l i).1 (cell ω a (pointAt β ω l a) i) = (l i).2
  rw [cell_pointAt,foot_ray]

theorem path_unique (hab : a ≠ b) (ha : pointAt β ω l a = pointAt β ω g a)
    (hb : pointAt β ω l b = pointAt β ω g b) : l = g := by
  have hdir : (fun i => (l i).1) = (fun i => (g i).1) := by
    apply pathThrough_inj β ω.1 hab.symm (pointAt β ω g a) (ω.2.1 a)
    dsimp only
    rw [pathThrough_eq ha, pathThrough_eq (l := g) rfl]
    exact sub_left_inj.mp hb
  exact (pathThrough_eq ha).symm.trans ((congrArg _ hdir).trans
    (pathThrough_eq (β := β) (ω := ω) (a := a) (l := g) rfl))

theorem same_ray (β : K) (l : Line K) (s t : K) :
    Geo.trace β l.1 (ray β l s) t = ray β l t := Geo.trace_trace _ _ _ _ _

variable [CharP K 2]
theorem triangle (hg : Geo.Good β) (hab : a ≠ b) (hbc : b ≠ c)
    (ha : pointAt β ω l a = pointAt β ω k a)
    (hb : pointAt β ω l b = pointAt β ω g b)
    (hc : pointAt β ω g c = pointAt β ω k c) : l = g := by
  apply path_unique hbc hb
  apply cell_inj ω c
  intro i
  have h₁ := congrArg (fun x => cell ω a x i) ha
  have h₂ := congrArg (fun x => cell ω b x i) hb
  have h₃ := congrArg (fun x => cell ω c x i) hc
  simp only [cell_pointAt] at h₁ h₂ h₃ ⊢
  have hp : ω.1 i b ≠ ray β (l i) (ω.1 i a) 3 := by
    rw [ray_last]; exact (ω.1 i).injective.ne hab.symm
  have hx : Geo.Q β (ray β (g i) (ω.1 i c) - ray β (l i) (ω.1 i a)) = 0 := by
    rw [h₁,h₃]
    exact Geo.trace_null _ _ _ _ _
  have hy : Geo.Q β (ray β (g i) (ω.1 i c) -
      Geo.trace β (l i).1 (ray β (l i) (ω.1 i a)) (ω.1 i b)) = 0 := by
    rw [same_ray,h₂]
    exact Geo.trace_null _ _ _ _ _
  have h₄ := Geo.common_trace hg hp hx hy
  rw [ray_last,same_ray] at h₄
  exact h₄.symm

def atlas (β : K) (A : I → S ↪ V) (η : I → Draw S K) (i : I × Path K) :
    S ↪ (V × Addr K) where
  toFun s := (A i.1 s,pointAt β (η i.1) i.2 s)
  inj' _ _ h := (A i.1).injective (congrArg Prod.fst h)

def allowed (η : I → Draw S K) (i : I × Path K) := active (η i.1) i.2

variable {A : I → S ↪ V} {η : I → Draw S K} {G : SimpleGraph S}

omit [CharP K 2] in
theorem project (β : K) (A : I → S ↪ V) (η : I → Draw S K) :
    Project (atlas β A η) A Prod.fst Prod.fst := ⟨fun _ _ => rfl⟩

omit [CharP K 2] in
theorem atlas_eq {i : I}
    (h : atlas β A η (i,l) a = atlas β A η (i,g) b) :
    a = b ∧ pointAt β (η i) l a = pointAt β (η i) g b :=
  ⟨(A i).injective (congrArg Prod.fst h),congrArg Prod.snd h⟩

theorem clean (hg : Geo.Good β) (hA : Clean A) (η : I → Draw S K) :
    Clean (atlas β A η) := by
  apply (project β A η).clean hA
  · rintro ⟨i,l⟩ ⟨j,g⟩ x y hij hxy ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨a',ha⟩ ⟨b',hb⟩
    change i = j at hij
    subst j
    obtain ⟨rfl,ha'⟩ := atlas_eq ha
    obtain ⟨rfl,hb'⟩ := atlas_eq hb
    exact Prod.ext rfl (path_unique (fun h => hxy (congrArg _ h)) ha'.symm hb'.symm)
  · rintro ⟨i,l⟩ ⟨j,g⟩ ⟨k',k⟩ x y z hij hjk hxy hyz _ ⟨a,rfl⟩ ⟨b,rfl⟩
      ⟨b',hb⟩ ⟨c,rfl⟩ ⟨c',hc⟩ ⟨a',ha⟩
    change i = j at hij
    change j = k' at hjk
    subst j k'
    have hab : a ≠ b := fun he => hxy (congrArg _ he)
    have hbc : b' ≠ c := fun he => hyz (hb.symm.trans (congrArg _ he))
    obtain ⟨rfl,ha'⟩ := atlas_eq ha
    obtain ⟨rfl,hb'⟩ := atlas_eq hb
    obtain ⟨rfl,hc'⟩ := atlas_eq hc
    exact .inl (Prod.ext rfl (triangle hg hab hbc ha'.symm hb'.symm hc'.symm))

def frame (β : K) (A : I → S ↪ V) (G : SimpleGraph S) (η : I → Draw S K)
    (hg : Geo.Good β) (hA : Clean A) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v) :
    Frame (V × Addr K) V where
  label := Prod.fst
  P := Shadow A
  L := Copies A G (fun _ => True)
  J := Copies (atlas β A η) G (allowed η)
  sub := Copies.shadow
  edge _ _ e := (project β A η).edge e
  page _ _ e := by
    have h := (project β A η).page (clean hg hA η) e
    exact ⟨hA.pages_in_shadow h,hA.nonadj hs h⟩

variable {hg : Geo.Good β} {hA : Clean A} {hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v}
variable {x y : V × Addr K}

theorem link_shadow (e : (frame β A G η hg hA hs).Link x y) :
    (Shadow (atlas β A η)).Adj x y := by
  rcases e with e|e
  · exact Copies.shadow e
  · exact (clean hg hA η).pages_in_shadow e

omit [CharP K 2] in
theorem shadow_ne {x y : V × Addr K} (e : (Shadow (atlas β A η)).Adj x y) :
    x.1 ≠ y.1 := (project β A η).edge e |>.ne

omit [CharP K 2] in
theorem shadow_same (hh : Clean A) (e : (Shadow (atlas β A η)).Adj x y)
    {i : I} (ha : A i a = x.1) (hb : A i b = y.1) :
    ∃ l : Path K, pointAt β (η i) l a = x.2 ∧ pointAt β (η i) l b = y.2 := by
  have hne := shadow_ne e
  obtain ⟨⟨j,l⟩,_,a',b',_,ea,eb⟩ := e
  have he : A j a' = x.1 := congrArg Prod.fst ea
  have hf : A j b' = y.1 := congrArg Prod.fst eb
  have hij := hh.single hne (i := i) (j := j) ⟨a,ha⟩ ⟨b,hb⟩ ⟨a',he⟩ ⟨b',hf⟩
  subst j
  have ha' := (A i).injective (he.trans ha.symm)
  have hb' := (A i).injective (hf.trans hb.symm)
  subst a' b'
  exact ⟨l,congrArg Prod.snd ea,congrArg Prod.snd eb⟩

variable [Fintype K] [Fintype V]

omit [Fintype V] [CharP K 2] [Field K] in
theorem card_addr {q : ℕ} (hc : Fintype.card K = q) : Fintype.card (Addr K) = Scale.M q := by
  simp only [Addr,Space,Fintype.card_fun,Fintype.card_fin,hc,Scale.M,Scale.b,←pow_mul]

omit [CharP K 2] in
theorem fiber {q : ℕ} (hc : Fintype.card K = q) (z : V) :
    (univ.filter fun x : V × Addr K => x.1 = z).card = Scale.M q := by
  have he : (univ.filter fun x : V × Addr K => x.1 = z) =
      (univ : Finset (Addr K)).image (fun x => (z,x)) := by
    ext x
    obtain ⟨v,u⟩ := x
    simp [eq_comm]
  rw [he,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),card_univ,card_addr hc]

theorem per {q : ℕ} (hc : Fintype.card K = q) (x : V × Addr K) (z : V) :
    (univ.filter fun w => w.1 = z ∧ (frame β A G η hg hA hs).Link x w).card ≤
      2 * Scale.b q ^ 2 := by
  let Y := univ.filter fun w => w.1 = z ∧ (frame β A G η hg hA hs).Link x w
  by_cases hy : Y.Nonempty
  · obtain ⟨y,hy⟩ := hy
    obtain ⟨hz,ey⟩ := (mem_filter.mp hy).2
    obtain ⟨⟨i,l⟩,_,a,b,_,ea,eb⟩ := link_shadow ey
    have ha : A i a = x.1 := congrArg Prod.fst ea
    have hb : A i b = z := (congrArg Prod.fst eb).trans hz
    let f := fun ρ => (z,pointAt β (η i) (pathThrough β (η i).1 a x.2 ((η i).2.1 a) ρ) b)
    have hsub : Y ⊆ univ.image f := by
      intro w hw
      obtain ⟨he,ew⟩ := (mem_filter.mp hw).2
      obtain ⟨g,hx,hw'⟩ := shadow_same hA (link_shadow ew) ha (hb.trans he.symm)
      refine mem_image.mpr ⟨fun j => (g j).1,mem_univ _,Prod.ext he.symm ?_⟩
      unfold f
      rw [pathThrough_eq hx]
      exact hw'
    apply le_trans ((card_le_card hsub).trans card_image_le)
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Geo.card_dir,hc]
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    unfold Scale.b
    rw [←pow_mul,Nat.mul_comm 24 2,pow_mul,sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left q (Nat.sub_le _ _)) 24
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hy)).le.trans (Nat.zero_le _)

end
end PL567.Lift
end

section
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section

variable {I S K V : Type} [Field K]

def cells [Fintype I] [Fintype S] (β : K) (A : I → S ↪ V) (G : SimpleGraph S)
    (η : I → Draw S K) (z : V) (p : Fin 24 → Geo.Cell K)
    (P : Fin 24 → Finset (Geo.Dir K)) : ℕ :=
  ∑ i : I, ∑ s : S with A i s = z, countCells β G (η i) s p P

def lines [Fintype I] [Fintype S] (β : K) (A : I → S ↪ V)
    (η : I → Draw S K) (z : V) (l : Path K) : ℕ :=
  ∑ i : I, ∑ s : S with A i s = z, if lineOn β (η i) s l then 1 else 0

structure Stats [Fintype I] [Fintype S] (β : K) (A : I → S ↪ V) (G : SimpleGraph S)
    (η : I → Draw S K) (q D : ℕ) : Prop where
  cellCap : ∀ z p P, (∀ i, ((P : Fin 24 → Finset (Geo.Dir K)) i).card ≤ 2) →
    (cells β A G η z p P : ℝ) ≤ (2:ℝ)^32 * Scale.d q / (Scale.b q : ℝ) *
      (Scale.activation q)^(∑ i, (P i).card)
  lineCap : ∀ z l, (lines β A η z l : ℝ) ≤ 16 * Position.weight q D

end
end PL567.Lift
end

section
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section
variable {K I S V : Type} [Field K] {β : K}
    {A : I → S ↪ V} {G : SimpleGraph S} {η : I → Draw S K}

/-- A chart records the block carrying the ordered label pair (z,x). -/
def chart (A : I → S ↪ V) (z x : V) (b : I × S × S) : Prop :=
  A b.1 b.2.1 = z ∧ A b.1 b.2.2 = x

def coord (A : I → S ↪ V) (η : I → Draw S K) (z : V) (x : V × Addr K) :
    Fin 24 → Geo.Cell K :=
  if h : ∃ b, chart A z x.1 b then
    let b := h.choose
    rel (η b.1) b.2.1 b.2.2 x.2
  else 0

def useDir (β : K) (A : I → S ↪ V) (η : I → Draw S K) (z : V) (x : V × Addr K) :
    Fin 24 → Geo.Dir K → Prop :=
  if h : ∃ b, chart A z x.1 b then
    let b := h.choose
    act β (η b.1) b.2.1 b.2.2 x.2
  else fun _ _ => False

theorem chart_unique (hA : Clean A) {z x : V} (hne : z ≠ x) {b c : I × S × S}
    (h : chart A z x b) (h' : chart A z x c) : b = c := by
  obtain ⟨i,s,a⟩ := b
  obtain ⟨j,t,v⟩ := c
  change A i s = z ∧ A i a = x at h
  change A j t = z ∧ A j v = x at h'
  have hij := hA.single hne (i := i) (j := j) ⟨s,h.1⟩ ⟨a,h.2⟩ ⟨t,h'.1⟩ ⟨v,h'.2⟩
  subst j
  exact Prod.ext rfl (Prod.ext ((A i).injective (h.1.trans h'.1.symm))
    ((A i).injective (h.2.trans h'.2.symm)))

theorem chart_spec (hA : Clean A) (β : K) (η : I → Draw S K)
    {z : V} {x : V × Addr K} {i : I} {s a : S}
    (ha : s ≠ a) (hz : A i s = z) (hx : A i a = x.1) :
    coord A η z x = rel (η i) s a x.2 ∧ useDir β A η z x = act β (η i) s a x.2 := by
  have hne : z ≠ x.1 := by rw [←hz,←hx]; exact (A i).injective.ne ha
  have hh : chart A z x.1 (i,s,a) := ⟨hz,hx⟩
  have he : ∃ b, chart A z x.1 b := ⟨_,hh⟩
  rw [coord, useDir, dite_eq_left he, dite_eq_left he, chart_unique hA hne he.choose_spec hh]
  exact ⟨rfl,rfl⟩

theorem rel_hit (β : K) (ω : Draw S K) (s a : S) (l : Path K) (i : Fin 24) :
    Geo.trace β (l i).1 (rel ω s a (pointAt β ω l a) i) 0 =
      pack (pointAt β ω l s i) 0 := by
  let r := cell ω s 0 i
  have ht : (0:K) - (-r) 3 = ω.1 i s := by simp [r]
  rw [rel,cell_pointAt,sub_eq_add_neg,trace_translate,ht,same_ray,←cell_pointAt (ω:=ω),←sub_eq_add_neg]
  funext j
  fin_cases j
  · change pointAt β ω l s i 0 + ω.2.1 s i 0 - (0 + ω.2.1 s i 0) = pointAt β ω l s i 0
    simp
  · change pointAt β ω l s i 1 + ω.2.1 s i 1 - (0 + ω.2.1 s i 1) = pointAt β ω l s i 1
    simp
  · change pointAt β ω l s i 2 + ω.2.1 s i 2 - (0 + ω.2.1 s i 2) = pointAt β ω l s i 2
    simp
  · exact sub_self _

theorem act_point {ω : Draw S K} {l : Path K} (β : K) (s a : S)
    (hl : active ω l) (i : Fin 24) : act β ω s a (pointAt β ω l a) i (l i).1 := by
  rw [act,absLine_foot,cell_pointAt,foot_ray]
  exact hl i

variable [CharP K 2]
variable {hg : Geo.Good β} {hA : Clean A} {hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v}
variable {T : Finset (V × Addr K)} {z : V} {h : ℕ}

theorem edge_act {x w : V × Addr K} (hw : w.1 = z) (he : (frame β A G η hg hA hs).J.Adj x w)
    (i : Fin 24) : ∃ d, useDir β A η z x i d ∧
      Geo.trace β d (coord A η z x i) 0 = pack (w.2 i) 0 := by
  obtain ⟨⟨j,l⟩,hl,a,s,hg',ha,hs'⟩ := he
  have hc := chart_spec hA β η hg'.ne.symm
    (i := j) ((congrArg Prod.fst hs').trans hw) (congrArg Prod.fst ha)
  have hx : pointAt β (η j) l a = x.2 := congrArg Prod.snd ha
  have hw' : pointAt β (η j) l s = w.2 := congrArg Prod.snd hs'
  rw [hc.1,hc.2,←hx,←hw']
  exact ⟨(l i).1,act_point β s a hl i,rel_hit β _ _ _ _ _⟩

theorem meet (hm : ∀ X ⊆ T, ∀ Y ⊆ T, h ≤ X.card → h ≤ Y.card → Disjoint X Y →
    ∃ u ∈ X, ∃ v ∈ Y, (frame β A G η hg hA hs).Through z u v)
    (i : Fin 24) : Geo.Meet β h T (fun u => coord A η z u i) (fun u => useDir β A η z u i) := by
  intro X hx Y hy hX hY hd
  obtain ⟨x,hx,y,hy,w,hw,he,hf⟩ := hm X hx Y hy hX hY hd
  obtain ⟨d,hd,h₁⟩ := edge_act hw he i
  obtain ⟨f,hf,h₂⟩ := edge_act hw hf i
  exact ⟨x,hx,y,hy,d,f,hd,hf,h₁.trans h₂.symm⟩

theorem nz (ht : ∀ x ∈ T, (frame β A G η hg hA hs).Nbr z x) :
    ∀ x ∈ T, ∀ i, coord A η z x i 3 ≠ 0 := by
  intro x hx i
  obtain ⟨j,_,s,a,he,hz,hx⟩ := ht x hx
  rw [(chart_spec hA β η (x:=x) he.ne hz hx).1,rel_last]
  exact sub_ne_zero.mpr (((η j).1 i).injective.ne he.ne.symm)

def decode (ω : Draw S K) (s a : S) (p : Fin 24 → Geo.Cell K) : Addr K :=
  fun i => xyz (p i + cell ω s 0 i) - ω.2.1 a i

omit [CharP K 2] in
theorem decode_rel (ω : Draw S K) (s a : S) (u : Addr K) :
    decode ω s a (rel ω s a u) = u := by
  funext i
  rw [decode,rel,sub_add_cancel,cell,xyz_pack,add_sub_cancel_right]

variable [Fintype I] [Fintype S] {q D₀ : ℕ}

theorem tuple (ht : ∀ x ∈ T, (frame β A G η hg hA hs).Nbr z x) (hh : Stats β A G η q D₀) :
    Geo.TupleBound T (coord A η z) (useDir β A η z)
      ((2:ℝ)^32 * Scale.d q / (Scale.b q:ℝ)) (Scale.activation q) := by
  intro p P hP
  apply le_trans _ (hh.cellCap z p P hP)
  apply Nat.cast_le.mpr
  let R := fun i => univ.filter (fun s => A i s = z)
  let Y := fun i s => univ.filter fun a => G.Adj s a ∧
    (∀ k, p k 3 = (η i).1 k a - (η i).1 k s) ∧ ∀ k, ∀ d ∈ P k,
      (k, absLine β (η i) s k (d,foot β d (p k))) ∈ (η i).2.2
  let H := fun i s => (Y i s).image fun a => (A i a,decode (η i) s a p)
  apply le_trans (b := (univ.biUnion fun i => (R i).biUnion (H i)).card)
  · apply card_le_card
    intro x hx
    obtain ⟨hxT,hp,hact⟩ := mem_filter.mp hx
    obtain ⟨i,_,s,a,he,hz,ha⟩ := ht x hxT
    have hc := chart_spec hA β η (x:=x) he.ne hz ha
    have hp' : p = rel (η i) s a x.2 := hp.symm.trans hc.1
    have hy : a ∈ Y i s := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,he,?_,?_⟩
      · rw [hp']
        intro k; rfl
      · rw [hp']
        rw [hc.2] at hact
        exact hact
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨s,mem_filter.mpr ⟨mem_univ _,hz⟩,mem_image.mpr
        ⟨a,hy,Prod.ext ha (by dsimp only; rw [hp',decode_rel])⟩⟩⟩
  · apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    apply card_biUnion_le.trans
    exact sum_le_sum fun s _ => card_image_le

end
end PL567.Lift
end

section
/- Mutually transverse copies over a fixed relative product line form a
   star in the sense of Position567. -/
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section
variable {K S I V : Type} [Field K]
variable {β : K} {A : I → S ↪ V} {G : SimpleGraph S} {η : I → Draw S K}
  {q D₀ : ℕ} {z : V} {l : Path K}

def center (z : V) (l : Path K) : V × Addr K := (z,fun i => (l i).2)

theorem pack_add (v w : Space K) (t : K) : pack v 0 + pack w t = pack (v+w) t := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact zero_add t

theorem absPath_at (β : K) (ω : Draw S K) (s : S) (l : Path K) :
    pointAt β ω (absPath β ω s l) s = fun i => (l i).2 := by
  let u := fun i => (l i).2
  have he : absPath β ω s l = pathThrough β ω.1 s u (ω.2.1 s) (fun i => (l i).1) := by
    funext i
    simp only [absPath,absLine,cell,Pi.zero_apply,zero_add,pack_add,pathThrough,u]
  rw [he,pathThrough_point]

theorem rel_absPath {ω : Draw S K} {s a : S} {u : Addr K} {l : Path K} (β : K)
    (hp : ∀ i, foot β (l i).1 (rel ω s a u i) = (l i).2) :
    pointAt β ω (absPath β ω s l) a = u := by
  have he : absPath β ω s l = pathThrough β ω.1 a u (ω.2.1 a) (fun i => (l i).1) := by
    funext i
    have ht := absLine_foot β ω s a u i (l i).1
    rw [hp] at ht
    exact ht
  rw [he,pathThrough_point]

variable [Fintype S] [Fintype I]

def leaf (β : K) (A : I → S ↪ V) (η : I → Draw S K) (l : Path K) (i : I) (s : S) :=
  univ.image (atlas β A η (i,absPath β (η i) s l))

def star (β : K) (A : I → S ↪ V) (η : I → Draw S K) (z : V) (l : Path K) :=
  univ.biUnion fun i => (univ.filter fun s => A i s = z).biUnion fun s =>
    if lineOn β (η i) s l then {leaf β A η l i s} else ∅

theorem mem_star {T : Finset (V × Addr K)} : T ∈ star β A η z l ↔
    ∃ i s, A i s = z ∧ lineOn β (η i) s l ∧ T = leaf β A η l i s := by
  simp only [star,mem_biUnion,mem_filter,mem_univ,true_and]
  apply exists_congr
  intro i
  apply exists_congr
  intro s
  by_cases h : lineOn β (η i) s l <;> simp [h]

theorem star_count (β : K) (A : I → S ↪ V) (η : I → Draw S K) (z : V) (l : Path K) :
    (star β A η z l).card ≤ lines β A η z l := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro s _
  by_cases h : lineOn β (η i) s l <;> simp [h]

omit [Fintype I] in
theorem leaf_center {i : I} {s : S} (hs : A i s = z) :
    center z l ∈ leaf β A η l i s := by
  refine mem_image.mpr ⟨s,mem_univ _,Prod.ext hs ?_⟩
  exact absPath_at _ _ _ _

omit [Fintype I] in
theorem leaf_fiber {i : I} {s : S} (hs : A i s = z) {x : V × Addr K}
    (hx : x ∈ leaf β A η l i s) (he : x.1 = z) : x = center z l := by
  obtain ⟨a,_,ha⟩ := mem_image.mp hx
  have he' : A i a = z := (congrArg Prod.fst ha).trans he
  have hh := (A i).injective (he'.trans hs.symm)
  subst a
  exact ha.symm.trans (Prod.ext hs (absPath_at _ _ _ _))

theorem star_inter (hA : Clean A)
    {T T' : Finset (V × Addr K)} (hT : T ∈ star β A η z l)
    (hT' : T' ∈ star β A η z l) (hne : T ≠ T') {x : V × Addr K}
    (hx : x ∈ T) (hx' : x ∈ T') : x = center z l := by
  obtain ⟨i,s,hs,_,rfl⟩ := mem_star.mp hT
  obtain ⟨i',s',hs',_,rfl⟩ := mem_star.mp hT'
  apply leaf_fiber hs hx
  by_contra he
  obtain ⟨a,_,ha⟩ := mem_image.mp hx
  obtain ⟨a',_,ha'⟩ := mem_image.mp hx'
  have hi := hA.single he (i := i) (j := i') ⟨a,congrArg Prod.fst ha⟩ ⟨s,hs⟩
      ⟨a',congrArg Prod.fst ha'⟩ ⟨s',hs'⟩
  subst i'
  have hh := (A i).injective (hs.trans hs'.symm)
  subst s'
  exact hne rfl

variable [Fintype K] [Fintype V]

def stars (β : K) (A : I → S ↪ V) (η : I → Draw S K) :=
  (univ : Finset (V × Path K)).image fun p => star β A η p.1 p.2

theorem star_mem (β : K) (A : I → S ↪ V) (η : I → Draw S K) (z : V) (l : Path K) :
    star β A η z l ∈ stars β A η := mem_image.mpr ⟨(z,l),mem_univ _,rfl⟩

theorem stars_count (β : K) (A : I → S ↪ V) (η : I → Draw S K)
    (hk : Fintype.card K = q) (hv : Fintype.card V = Scale.n q) :
    (stars β A η).card ≤ q^800 := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,hv,Scale.n]
  have hpath : Fintype.card (Path K) ≤ q^120 := by
    simp only [Path,Line,Space,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_units,hk]
    apply le_trans (b := (q*q*q^3)^24)
    · exact Nat.pow_le_pow_left
        (Nat.mul_le_mul_right (q^3) (Nat.mul_le_mul_right q (Nat.sub_le _ _))) _
    · rw [←sq,←pow_add,←pow_mul]
  have hq : 0 < q := hk ▸ Fintype.card_pos
  apply (Nat.mul_le_mul_left (q^600) hpath).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right hq (by decide)

theorem stars_spec (hA : Clean A) (stats : Stats β A G η q D₀)
    (hk : Fintype.card K = q) (hv : Fintype.card V = Scale.n q) (hs : Fintype.card S = q) :
    Position.Stars (stars β A η) 16 q D₀ := by
  refine ⟨stars_count β A η hk hv,?_⟩
  intro H hH
  obtain ⟨⟨z,l⟩,_,rfl⟩ := mem_image.mp hH
  refine ⟨le_trans (Nat.cast_le.mpr (star_count β A η z l)) (stats.lineCap z l),
    center z l,?_,?_⟩
  · intro T hT
    obtain ⟨i,s,he,_,rfl⟩ := mem_star.mp hT
    exact ⟨card_image_le.trans (by rw [card_univ,hs]), leaf_center he⟩
  · exact fun _ hT _ hT' hne _ hx hx' => star_inter hA hT hT' hne hx hx'

end
end PL567.Lift
end

section
/- Counting the vertices on one relative product line, including the
   discarded copies (P. Liu §7.3). -/
namespace PL567.Lift
open Finset
open scoped Classical
noncomputable section

variable {K S I V : Type} [Field K] [CharP K 2]
variable {β : K} {A : I → S ↪ V} {G : SimpleGraph S} {η : I → Draw S K}
  {q D₀ : ℕ} {z : V} {l : Path K}
  {hg : Geo.Good β} {hA : Clean A} {hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v}
  {O : (V × Addr K) → (V × Addr K) → Prop}
  {ρ : Equiv.Perm (V × Addr K)} {T : Finset (V × Addr K)}

def retainedPath (β : K) (A : I → S ↪ V) (η : I → Draw S K)
    (O : (V × Addr K) → (V × Addr K) → Prop) (ρ : Equiv.Perm (V × Addr K))
    (j : I × Path K) : Prop :=
  allowed η j ∧ Keep (atlas β A η) (fun u v => O (ρ u) (ρ v)) j

variable [Fintype S]

structure SeedCap (G : SimpleGraph S) (q D₀ : ℕ) : Prop where
  degree : ∀ s, (univ.filter (G.Adj s)).card ≤ 2*D₀
  indep : ∀ s (X : Finset S), (∀ u ∈ X, G.Adj s u) →
    (∀ u ∈ X, ∀ v ∈ X, ¬G.Adj u v) →
    (X.card:ℝ) ≤ 24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72)

theorem leaf_count (cap : SeedCap G q D₀)
    (ht : ∀ x ∈ T, (frame β A G η hg hA hs).Nbr z x)
    (hi : ∀ x ∈ T, ∀ y ∈ T, ¬(Copies (atlas β A η) G (retainedPath β A η O ρ)).Adj x y)
    {i : I} {s : S} (hz : A i s = z) (hl : lineOn β (η i) s l) :
    ((T ∩ leaf β A η l i s).card:ℝ) ≤
      24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72) +
      if Position.Hit O ρ (leaf β A η l i s) then 2*(D₀:ℝ) else 0 := by
  let j := (i,absPath β (η i) s l)
  let f := atlas β A η j
  let X := univ.filter fun u => f u ∈ T
  have hm : (T ∩ leaf β A η l i s).card ≤ X.card := by
    apply le_trans _ (card_image_le (f := f))
    apply card_le_card
    intro x hx
    obtain ⟨hxT,hxL⟩ := mem_inter.mp hx
    obtain ⟨u,_,hu⟩ := mem_image.mp hxL
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu.symm ▸ hxT⟩,hu⟩
  have hx (u : S) (hu : u ∈ X) : G.Adj s u := by
    have h : (Copies A G (fun _ => True)).Adj z (A i u) :=
      ht (f u) (mem_filter.mp hu).2
    rw [←hz] at h
    exact (hA.reflect h).2
  apply le_trans (Nat.cast_le.mpr hm)
  split
  next hhit =>
    have sub : X ⊆ univ.filter (G.Adj s) :=
      fun u hu => mem_filter.mpr ⟨mem_univ _,hx u hu⟩
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact_mod_cast (card_le_card sub).trans (cap.degree s)
  next hn =>
    rw [add_zero]
    apply cap.indep s X hx
    intro u hu v hv he
    have hh : retainedPath β A η O ρ j := by
      refine ⟨hl,?_⟩
      intro a b hab ho
      have hm' (w : S) : f w ∈ leaf β A η l i s :=
        mem_image.mpr ⟨w,mem_univ _,rfl⟩
      exact hn ⟨f a,hm' a,f b,hm' b,f.injective.ne hab,ho⟩
    exact hi _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2 (Copies.inject hh he)

variable [Fintype I] [Fintype K] [Fintype V]

omit [Fintype K] [Fintype V] in
theorem line_cover (ht : ∀ x ∈ T, (frame β A G η hg hA hs).Nbr z x)
    (anchor : Fin 24 → Geo.Cell K) (d : Fin 24 → Geo.Dir K) :
    (T.filter fun u => ∀ i, Geo.trace β (d i) (coord A η z u i) 0 = anchor i ∧
       useDir β A η z u i (d i)) ⊆
     (star β A η z (fun i => (d i,xyz (anchor i)))).biUnion (fun X => T ∩ X) := by
  intro x hx
  obtain ⟨hxT,hx'⟩ := mem_filter.mp hx
  obtain ⟨j,_,s,a,he,hz,ha⟩ := ht x hxT
  have hsp := chart_spec hA β η (x := x) he.ne hz ha
  let l : Path K := fun i => (d i,xyz (anchor i))
  have hf (i : Fin 24) : foot β (l i).1 (rel (η j) s a x.2 i) = (l i).2 := by
    rw [foot,←hsp.1]
    exact congrArg xyz (hx' i).1
  have hl : lineOn β (η j) s l := by
    intro i
    have hh := (hx' i).2
    rw [hsp.2,act] at hh
    change (i,absLine β (η j) s i ((l i).1,foot β (l i).1 (rel (η j) s a x.2 i))) ∈ _ at hh
    rw [hf] at hh
    exact hh
  exact mem_biUnion.mpr ⟨leaf β A η l j s,
    mem_star.mpr ⟨j,s,hz,hl,rfl⟩,
    mem_inter.mpr ⟨hxT,mem_image.mpr ⟨a,mem_univ _,Prod.ext ha (rel_absPath β hf)⟩⟩⟩

theorem cost_conv (hq : 1 ≤ q) (hD : 0 < D₀) :
    16 * Position.weight q D₀ * (24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72)) +
    Position.weight q D₀ / (q:ℝ) * (2*(D₀:ℝ)) ≤
      (2:ℝ)^32 * Scale.activation q ^ 24 * Scale.d q * (q:ℝ)^((-1:ℝ)/72) := by
  let a := Scale.activation q ^ 24 * Scale.d q
  have ha : 0 ≤ a := by unfold a Scale.d; positivity
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  have hd : (0:ℝ) < D₀ := by exact_mod_cast hD
  have hr : (q:ℝ)^(-(1:ℝ)) ≤ (q:ℝ)^((-1:ℝ)/72) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by norm_num)
  calc
    _ = 384*(a*(q:ℝ)^((-1:ℝ)/72)) + 2*(a*(q:ℝ)^(-(1:ℝ))) := by
      unfold Position.weight a
      rw [Real.rpow_neg hp.le,Real.rpow_one]
      field_simp
      <;> ring
    _ ≤ 384*(a*(q:ℝ)^((-1:ℝ)/72)) + 2*(a*(q:ℝ)^((-1:ℝ)/72)) := by
      gcongr
    _ = (384+2)*(a*(q:ℝ)^((-1:ℝ)/72)) := by rw [add_mul]
    _ ≤ (2:ℝ)^32*(a*(q:ℝ)^((-1:ℝ)/72)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by unfold a; ring

theorem lines_bound (hq : 1 ≤ q) (hD : 0 < D₀) (cap : SeedCap G q D₀)
    (stats : Stats β A G η q D₀)
    (clean : Position.Clean (stars β A η) O q D₀ ρ)
    (ht : ∀ x ∈ T, (frame β A G η hg hA hs).Nbr z x)
    (hi : ∀ x ∈ T, ∀ y ∈ T, ¬(Copies (atlas β A η) G (retainedPath β A η O ρ)).Adj x y) :
    Geo.LineBound β T (coord A η z) (useDir β A η z)
      ((2:ℝ)^32 * Scale.activation q ^ 24 * Scale.d q * (q:ℝ)^((-1:ℝ)/72)) := by
  intro anchor d
  let L := fun i => (d i,xyz (anchor i))
  let H := star β A η z L
  have hc : (H.card:ℝ) ≤ 16*Position.weight q D₀ :=
    le_trans (Nat.cast_le.mpr (star_count _ _ _ _ _)) (stats.lineCap _ _)
  have hh := clean H (star_mem β A η z L)
  apply le_trans (Nat.cast_le.mpr ((card_le_card (line_cover ht anchor d)).trans card_biUnion_le))
  rw [Nat.cast_sum]
  have hb : ∀ X ∈ H, ((T ∩ X).card:ℝ) ≤ 24*(D₀:ℝ)*(q:ℝ)^((-1:ℝ)/72) +
      if Position.Hit O ρ X then 2*(D₀:ℝ) else 0 := by
    intro X hX
    obtain ⟨i,s,hz,hl,rfl⟩ := mem_star.mp hX
    exact leaf_count cap ht hi hz hl
  refine le_trans (sum_le_sum hb) (le_trans ?_ (cost_conv hq hD))
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
    (mul_le_mul_of_nonneg_right hh (by positivity))

end
end PL567.Lift
end

section
/- Combining the chart counts with the geometric density theorem. -/
namespace PL567.Lift
open Finset Filter
open scoped Classical
noncomputable section

theorem sparse (R : ℕ) (hR : 0 < R) :
    ∀ᶠ q : ℕ in atTop, ∀ e : ℕ, q = 2^e →
    ∀ {K S I V : Type} [Field K] [CharP K 2] [Fintype K] [Fintype S] [Fintype V] [Fintype I],
    Fintype.card K = q → ∀ {β : K} {A : I → S ↪ V} {G : SimpleGraph S} {η : I → Draw S K}
      {D₀ : ℕ} {O : (V × Addr K) → (V × Addr K) → Prop} {ρ : Equiv.Perm (V × Addr K)}
      {B : SimpleGraph (V × Addr K)}
      (hg : Geo.Good β) (hA : Clean A) (hs : ∀ ⦃u v⦄, D G u v → ¬G.Adj u v),
      0 < D₀ → SeedCap G q D₀ → Stats β A G η q D₀ →
      Position.Clean (stars β A η) O q D₀ ρ →
      (∀ w (X Y : Finset (V × Addr K)), Scale.h q ≤ X.card → Scale.h q ≤ Y.card →
        (∀ x ∈ X, (frame β A G η hg hA hs).Nbr w x) →
        (∀ y ∈ Y, (frame β A G η hg hA hs).Nbr w y) → Disjoint X Y →
        (∀ x ∈ X, ∀ y ∈ Y, B.Adj x y → O (ρ x) (ρ y)) →
        ∃ x ∈ X, ∃ y ∈ Y, (frame β A G η hg hA hs).Through w x y) →
      ∀ z (T : Finset (V × Addr K)), (∀ u ∈ T, (frame β A G η hg hA hs).Nbr z u) →
        (∀ x ∈ T, ∀ y ∈ T, ¬(Copies (atlas β A η) G (retainedPath β A η O ρ)).Adj x y) →
        (∀ x ∈ T, ∀ y ∈ T, B.Adj x y → O (ρ x) (ρ y)) →
        12*R*T.card < Scale.t q := by
  have hr : 0 < (12:ℝ)*R := by positivity
  filter_upwards [eventually_ge_atTop 1,
    Geo.sparse (2^32) (1/((12:ℝ)*R)) (by norm_num) (by positivity)] with q hq h
  intro e he K S I V _ _ _ _ _ _ hk β A G η D₀ O ρ B hg hA hs hd cap stats clean pass z T ht hi hb
  have hm : ∀ X ⊆ T, ∀ Y ⊆ T, Scale.h q ≤ X.card → Scale.h q ≤ Y.card →
      Disjoint X Y → ∃ x ∈ X, ∃ y ∈ Y, (frame β A G η hg hA hs).Through z x y := by
    intro X hx Y hy hX hY hdis
    exact pass z X Y hX hY (fun u hu => ht u (hx hu)) (fun u hu => ht u (hy hu)) hdis
      (fun u hu v hv => hb u (hx hu) v (hy hv))
  have bound := h e he hk hg T (coord A η z) (useDir β A η z) (nz ht) (meet hm)
    (tuple ht stats) (lines_bound hq hd cap stats clean ht hi)
  rw [one_div,lt_inv_mul_iff₀ hr] at bound
  exact_mod_cast bound

end
end PL567.Lift
end
