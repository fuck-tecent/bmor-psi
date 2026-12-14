import Mathlib

namespace CyanBonferroni738

open Finset

def f (a : ℕ → ℝ) (D : Finset ℕ) := (-1 : ℝ)^D.card * (∏ i ∈ D, a i)

def trunc (a : ℕ → ℝ) (T : Finset ℕ) (k : ℕ) :=
  ∑ D ∈ T.powerset.filter (fun D => D.card ≤ k), f a D

def val (a : ℕ → ℝ) (T : Finset ℕ) := ∏ i ∈ T, (1-a i)

lemma trunc_sign (a : ℕ → ℝ) (T : Finset ℕ) (ha : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ 1)
    (k : ℕ) : 0 ≤ (-1 : ℝ)^k * (trunc a T k - val a T) := by
  induction T using Finset.induction_on generalizing k with
  | empty => simp [trunc, f, val, Finset.sum_filter]
  | @insert i T hi ih =>
    have hx := ha i (mem_insert_self ..)
    have ht : ∀ j ∈ T, 0 ≤ a j ∧ a j ≤ 1 := fun j hj => ha j (mem_insert_of_mem hj)
    cases k with
    | zero =>
      have hz : trunc a (insert i T) 0 = 1 := by
        have e : (insert i T).powerset.filter (fun D => D.card ≤ 0) = {∅} := by
          ext D
          simp only [mem_filter, mem_powerset, Nat.le_zero, card_eq_zero, mem_singleton]
          exact and_iff_right_of_imp (by rintro rfl; exact empty_subset _)
        rw [trunc, e]
        simp [f]
      have hv : val a (insert i T) ≤ 1 :=
        Finset.prod_le_one₀ (fun j hj => sub_nonneg.mpr (ha j hj).2)
          (fun j hj => sub_le_self _ (ha j hj).1)
      simpa [hz] using hv
    | succ k =>
      have he : trunc a (insert i T) (k+1) = trunc a T (k+1) - a i * trunc a T k := by
        simp only [trunc, sum_filter]
        rw [sum_powerset_insert hi, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
        apply congrArg (_ + ·)
        refine sum_congr rfl fun D hd => ?_
        have h : i ∉ D := fun him => hi (mem_powerset.mp hd him)
        simp only [f, card_insert_of_notMem h, Nat.succ_le_succ_iff, prod_insert h, pow_succ]
        split <;> ring
      have hval : val a (insert i T) = (1-a i)*val a T := prod_insert hi
      rw [he, hval]
      convert add_nonneg (ih ht (k+1)) (mul_nonneg hx.1 (ih ht k)) using 1
      rw [pow_succ]
      ring

lemma step (a : ℕ → ℝ) (T : Finset ℕ) (ha : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ 1)
    (m : ℕ) :
    0 ≤ trunc a T (2*m) - val a T ∧
    trunc a T (2*m) - val a T ≤ ∑ D ∈ T.powersetCard (2*m+1), ∏ i ∈ D, a i := by
  have h₀ := trunc_sign a T ha (2*m)
  have h₁ := trunc_sign a T ha (2*m+1)
  have hx : (-1 : ℝ)^(2*m) = 1 := by rw [pow_mul]; norm_num
  rw [hx, one_mul] at h₀
  rw [pow_succ, hx, one_mul, neg_one_mul] at h₁
  have hd : trunc a T (2*m) - trunc a T (2*m+1) =
      ∑ D ∈ T.powersetCard (2*m+1), ∏ i ∈ D, a i := by
    simp only [trunc, powersetCard_eq_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun D hd => ?_
    by_cases h : D.card = 2*m+1
    · simp [f,h,pow_succ,hx]
    · have he : D.card ≤ 2*m+1 ↔ D.card ≤ 2*m := by omega
      simp [h, he]
  exact ⟨h₀, by linarith⟩

lemma telescope {h : ℕ} (u v e : Fin h → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hvu : ∀ j, v j ≤ u j) (he : ∀ j, u j - v j ≤ e j)
    (T : Finset (Fin h)) :
    (∏ j ∈ T, u j) - (∏ j ∈ T, v j) ≤ ∑ j ∈ T, e j * ∏ l ∈ T.erase j, u l := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, erase_insert hi]
    have hh : (∑ j ∈ T, e j * ∏ l ∈ (insert i T).erase j, u l) =
        u i * (∑ j ∈ T, e j * ∏ l ∈ T.erase j, u l) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
      rw [erase_insert_of_ne hne, prod_insert (fun h => hi (mem_of_mem_erase h))]
      ring
    rw [hh]
    have hp : 0 ≤ ∏ j ∈ T, u j := prod_nonneg fun j _ => (hv j).trans (hvu j)
    have hm : (∏ j ∈ T, v j) ≤ ∏ j ∈ T, u j :=
      prod_le_prod₀ (fun j _ => hv j) (fun j _ => hvu j)
    nlinarith only [mul_le_mul_of_nonneg_right (he i) hp, mul_le_mul_of_nonneg_left ih
      ((hv i).trans (hvu i)), mul_nonneg (sub_nonneg.mpr (hvu i)) (sub_nonneg.mpr hm)]

lemma factor {h : ℕ} (P : Finset ℕ) (b : ℕ → Fin h) (a : ℕ → ℝ)
    (A : Fin h → ℕ → Prop) [∀ j, DecidablePred (A j)]
    [DecidablePred (fun D : Finset ℕ => ∀ j, A j (D ∩ P.filter (fun i => b i = j)).card)] :
    (∑ D ∈ P.powerset.filter (fun D => ∀ j, A j (D ∩ P.filter (fun i => b i = j)).card), f a D) =
    ∏ j, ∑ D ∈ (P.filter (fun i => b i = j)).powerset.filter (fun D => A j D.card), f a D := by
  classical
  let B := fun j => P.filter (fun i => b i = j)
  let W := fun j => (B j).powerset.filter (fun D => A j D.card)
  let X := Fintype.piFinset W
  let Y := P.powerset.filter (fun D => ∀ j, A j (D ∩ B j).card)
  let joinF := fun z : Fin h → Finset ℕ => univ.biUnion z
  let cut := fun (D : Finset ℕ) j => D ∩ B j
  have xm (z) (hz : z ∈ X) (j) : z j ⊆ B j :=
    mem_powerset.mp (mem_filter.mp (Fintype.mem_piFinset.mp hz j)).1
  have eq (z) (hz : z ∈ X) : cut (joinF z) = z := by
    funext j
    ext i
    change i ∈ joinF z ∩ B j ↔ _
    rw [mem_inter]
    constructor
    · rintro ⟨him, hb⟩
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp him
      have e : l = j := (mem_filter.mp (xm z hz l hl)).2.symm.trans (mem_filter.mp hb).2
      exact e ▸ hl
    · intro hi
      exact ⟨mem_biUnion.mpr ⟨j, mem_univ _, hi⟩, xm z hz j hi⟩
  change (∑ D ∈ Y, f a D) = ∏ j, ∑ D ∈ W j, f a D
  rw [prod_univ_sum]
  symm
  refine sum_bij' (fun z _ => joinF z) (fun D _ => cut D) ?_ ?_ eq ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_powerset.mpr (biUnion_subset_iff_forall_subset.mpr
      (fun j _ i hi => (mem_filter.mp (xm z hz j hi)).1)), fun j => ?_⟩
    change A j (cut (joinF z) j).card
    rw [eq z hz]
    exact (mem_filter.mp (Fintype.mem_piFinset.mp hz j)).2
  · intro D hd
    exact Fintype.mem_piFinset.mpr fun j => mem_filter.mpr
      ⟨mem_powerset.mpr inter_subset_right, (mem_filter.mp hd).2 j⟩
  · intro D hd
    ext i
    exact ⟨fun hmem => by
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hmem
      exact (mem_inter.mp hj).1, fun hi => mem_biUnion.mpr
        ⟨b i, mem_univ _, mem_inter.mpr ⟨hi,mem_filter.mpr
          ⟨mem_powerset.mp (mem_filter.mp hd).1 hi,rfl⟩⟩⟩⟩
  · intro z hz
    have hdis : (↑(univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint z := by
      intro j _ k _ hne
      exact disjoint_left.mpr fun i hij hik => hne
        ((mem_filter.mp (xm z hz j hij)).2.symm.trans (mem_filter.mp (xm z hz k hik)).2)
    have ff (D : Finset ℕ) : f a D = ∏ i ∈ D, -a i := by
      simp [f, prod_neg]
    simp only [ff, joinF, prod_biUnion hdis]

lemma cost {h : ℕ} (m : ℕ) (b : ℕ → Fin h) (P D : Finset ℕ) (hd : D ⊆ P)
    (η : ℝ) (hn : 0 ≤ η) (t : ℕ → ℝ)
    (hcost : ∀ i ∈ P, t i ≤ η / 2^(b i).val)
    (hcard : ∀ j : Fin h, (D ∩ P.filter (fun i => b i = j)).card ≤ 2*(m+j.val)+1) :
    ∑ i ∈ D, t i ≤ η * (4*(m : ℝ)+6) := by
  let F := fun n : ℕ => η * (4*((m : ℝ) + n)+6) / 2^n
  rw [← sum_fiberwise D b t]
  calc
    _ ≤ ∑ j : Fin h, (F j.val - F (j.val+1)) := by
      apply sum_le_sum
      intro j _
      let A := D.filter (fun i => b i = j)
      have hc : A.card ≤ 2*(m+j.val)+1 := le_trans (card_le_card
          (show A ⊆ D ∩ P.filter (fun i => b i = j) from fun i hi =>
            mem_inter.mpr ⟨(mem_filter.mp hi).1, mem_filter.mpr ⟨hd (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩⟩)) (hcard j)
      calc
        _ ≤ ∑ _i ∈ A, η / 2^j.val := sum_le_sum fun i hi => by
          obtain ⟨hi,hb⟩ := mem_filter.mp hi
          rw [← hb]
          exact hcost i (hd hi)
        _ ≤ ((2:ℝ)*(m+j.val)+1)*(η / 2^j.val) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = _ := by
          simp only [F, Nat.cast_add, Nat.cast_one, pow_succ]
          ring
    _ = F 0 - F h := by
      rw [Fin.sum_univ_eq_sum_range (fun i => F i - F (i+1)), sum_range_sub']
    _ ≤ _ := by
      have hp : 0 ≤ F h := by unfold F; positivity
      simpa [F] using sub_le_self (F 0) hp

end CyanBonferroni738

open CyanBonferroni738 Finset

set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.FixedEvenBlockBonferroniBracketsAndLevel : (by
  classical
  exact ∀ (P : Finset ℕ) (h m : ℕ) (b : ℕ → Fin h) (a t : ℕ → ℝ) (η : ℝ),
    0 < h → 0 ≤ η →
    (∀ i ∈ P, 0 ≤ a i ∧ a i ≤ 1 ∧ 0 ≤ t i ∧ t i ≤ η / (2 : ℝ)^(b i).val) →
    let B := fun j : Fin h => P.filter (fun i => b i = j)
    let k := fun j : Fin h => 2*(m+j.val)
    let ok := fun D : Finset ℕ => ∀ j : Fin h, (D ∩ B j).card ≤ k j
    let extra := fun D : Finset ℕ =>
      ∃ j : Fin h, (D ∩ B j).card = k j + 1 ∧
        (∀ l : Fin h, l ≠ j → (D ∩ B l).card ≤ k l)
    let f := fun D : Finset ℕ => (-1 : ℝ)^D.card * (∏ i ∈ D, a i)
    let U := ∑ D ∈ P.powerset.filter ok, f D
    let L := ∑ D ∈ P.powerset.filter (fun D => ok D ∨ extra D), f D
    let u := fun j : Fin h =>
      ∑ D ∈ (B j).powerset.filter (fun D => D.card ≤ k j), f D
    let e := fun j : Fin h => ∑ D ∈ (B j).powersetCard (k j+1), ∏ i ∈ D, a i
    let V := fun D : Finset ℕ => ∏ i ∈ D, (1-a i)
    (∀ j : Fin h, 0 ≤ u j - V (B j) ∧ u j - V (B j) ≤ e j) ∧
    L ≤ V P ∧ V P ≤ U ∧ U = (∏ j, u j) ∧
    U-L = (∑ j, e j * (∏ l ∈ Finset.univ.erase j, u l)) ∧
    (∀ D ∈ P.powerset, (ok D ∨ extra D) →
      (∑ i ∈ D, t i) ≤ η * (4*(m : ℝ)+6))) := by
  classical
  intro P h m b a t η _hh hn ha B k ok extra f U L u e V
  have hB (j) (i) (hi : i ∈ B j) : i ∈ P := (mem_filter.mp hi).1
  have hstep (j : Fin h) : 0 ≤ u j - V (B j) ∧ u j - V (B j) ≤ e j :=
    step a (B j) (fun i hi => ⟨(ha i (hB j i hi)).1, (ha i (hB j i hi)).2.1⟩) (m+j.val)
  have hv (j : Fin h) : 0 ≤ V (B j) := prod_nonneg fun i hi =>
    sub_nonneg.mpr (ha i (hB j i hi)).2.1
  have hu (j : Fin h) : V (B j) ≤ u j := sub_nonneg.mp (hstep j).1
  have hfac : U = ∏ j, u j := factor P b a (fun j n => n ≤ k j)
  have hvf : V P = ∏ j, V (B j) := (prod_fiberwise P b (fun i => 1-a i)).symm
  let spec := fun (j l : Fin h) (n : ℕ) => if l = j then n = k j + 1 else n ≤ k l
  let hit := fun (j : Fin h) (D : Finset ℕ) => ∀ l, spec j l (D ∩ B l).card
  have heq (j : Fin h) :
      (∑ D ∈ P.powerset.filter (hit j), f D) =
      - (e j * ∏ l ∈ univ.erase j, u l) := by
    let w := fun l : Fin h => ∑ D ∈ (B l).powerset.filter (fun D => spec j l D.card), f D
    have hw : (∑ D ∈ P.powerset.filter (hit j), f D) = ∏ l, w l :=
      factor P b a (spec j)
    rw [hw, ← mul_prod_erase univ w (mem_univ j)]
    have hj : w j = -e j := by
      have hs : (-1 : ℝ)^(k j+1) = -1 := by
        rw [pow_succ, show k j = 2*(m+j.val) from rfl, pow_mul]
        norm_num
      simp only [w,spec,if_true,e,powersetCard_eq_filter,← Finset.sum_neg_distrib]
      refine sum_congr rfl fun D hd => ?_
      dsimp only [f]
      rw [(mem_filter.mp hd).2, hs, neg_one_mul]
    rw [hj,neg_mul]
    congr 2
    exact prod_congr rfl fun l hl => by
      have hne := (mem_erase.mp hl).1
      simp only [w, spec, if_neg hne, u]
  have decomp : L = U + ∑ j : Fin h, ∑ D ∈ P.powerset.filter (hit j), f D := by
    simp only [L,U,sum_filter]
    rw [sum_comm (s := (univ : Finset (Fin h))), ← sum_add_distrib]
    refine sum_congr rfl fun D _ => ?_
    have conj (j : Fin h) : hit j D ↔ (D ∩ B j).card = k j + 1 ∧
        (∀ l, l ≠ j → (D ∩ B l).card ≤ k l) := by
      constructor
      · intro hz
        exact ⟨by simpa only [spec,if_true] using hz j,
          fun l hl => by simpa only [spec,if_neg hl] using hz l⟩
      · rintro ⟨hj,hs⟩ l
        by_cases hl : l = j
        · subst l
          simpa [spec] using hj
        · simpa [spec,hl] using hs l hl
    by_cases hE : extra D
    · obtain ⟨j,hj,hs⟩ := hE
      have hj' := (conj j).mpr ⟨hj,hs⟩
      have no : ¬ ok D := fun hok => by have := hok j; omega
      have onlyj (l : Fin h) (hl : l ≠ j) : ¬ hit l D := by
        intro hh
        have := (conj l).mp hh
        have := hs l hl
        omega
      have ex : extra D := ⟨j,hj,hs⟩
      rw [sum_eq_single j, if_pos (Or.inr ex), if_neg no, if_pos hj', zero_add]
      · intro l _ hl
        rw [if_neg (onlyj l hl)]
      · simp
    · have none (j : Fin h) : ¬ hit j D := fun hj => hE ⟨j,(conj j).mp hj⟩
      simp [hE, none]
  have gap : U-L = ∑ j, e j * (∏ l ∈ univ.erase j, u l) := by
    rw [decomp]
    simp_rw [heq]
    rw [Finset.sum_neg_distrib]
    ring
  refine ⟨hstep, ?_, ?_, hfac, gap, ?_⟩
  · have he := telescope u (fun j => V (B j)) e hv hu (fun j => (hstep j).2) univ
    rw [← hfac, ← hvf, ← gap] at he
    linarith
  · rw [hvf, hfac]
    exact prod_le_prod₀ (fun j _ => hv j) fun j _ => hu j
  · intro D hd had
    refine cost m b P D (mem_powerset.mp hd) η hn t (fun i hi => (ha i hi).2.2.2) ?_
    intro j
    change (D ∩ B j).card ≤ k j+1
    rcases had with hok|⟨l,hl,hrest⟩
    · exact Nat.le.step (hok j)
    · by_cases hj : j = l
      · subst j
        exact hl.le
      · exact Nat.le.step (hrest j hj)
