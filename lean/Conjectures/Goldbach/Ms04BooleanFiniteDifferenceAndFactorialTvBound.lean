import Mathlib

namespace BoolPatch
open Finset
variable {n : ℕ}
def diff (f : Finset (Fin n) → ℝ) (s : Finset (Fin n)) :=
  ∑ t ∈ s.powerset, (-1 : ℝ)^(s.card-t.card)*f t

lemma step (f : Finset (Fin n) → ℝ) {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    diff f (insert i s) = diff (fun t => f (insert i t)) s - diff f s := by
  unfold diff
  rw [sum_powerset_insert hi,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  have h := mem_powerset.mp ht
  have h' : i ∉ t := fun e => hi (h e)
  have := card_le_card h
  rw [card_insert_of_notMem hi,card_insert_of_notMem h',
    show s.card+1-(t.card+1)=s.card-t.card by omega,
    show s.card+1-t.card=s.card-t.card+1 by omega,pow_succ]
  ring

lemma total (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    ∑ t ∈ s.powerset, diff f t = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [diff]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi,← sum_add_distrib]
    rw [← ih (fun t => f (insert i t))]
    apply sum_congr rfl
    intro t ht
    rw [step f (show i ∉ t from fun h => hi (mem_powerset.mp ht h))]
    ring

lemma cube (s : Finset (Fin n)) : (∑ t ∈ s.powerset, (2:ℝ)^t.card) = 3^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi,card_insert_of_notMem hi,pow_succ,← ih,
      sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [card_insert_of_notMem (show i ∉ t from fun h => hi (mem_powerset.mp ht h)),pow_succ]
    ring

lemma low (d : Finset (Fin n)) {r : ℕ} (hr : r ≤ d.card) :
    1 + ∑ s ∈ d.powerset.filter (fun s => s.card < r), (2:ℝ)^s.card ≤
      3^r*(d.card.choose r:ℝ) := by
  let A := d.powerset.filter fun s => s.card < r
  let B := powersetCard r d
  let W := fun (s t : Finset (Fin n)) => if s ⊆ t then (2:ℝ)^s.card else 0
  have h : ∀ s ∈ A, (2:ℝ)^s.card ≤ ∑ t ∈ B, W s t := by
    intro s hs
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hs
    obtain ⟨t,hst,htd,ht⟩ := exists_subsuperset_card_eq (mem_powerset.mp h₁) h₂.le hr
    have htB : t ∈ B := mem_powersetCard.mpr ⟨htd,ht⟩
    have h0 : ∀ z ∈ B, 0 ≤ W s z := by intro z _;unfold W;split <;> positivity
    simpa [W,hst] using single_le_sum h0 htB
  have g : ∀ t ∈ B, 1 + ∑ s ∈ A, W s t ≤ 3^r := by
    intro t ht
    have htr := (mem_powersetCard.mp ht).2
    unfold W
    rw [← sum_filter,← htr,← cube]
    let L := A.filter fun s => s ⊆ t
    have htL : t ∉ L := by
      intro h'
      have := (mem_filter.mp (mem_filter.mp h').1).2
      omega
    have sub : insert t L ⊆ t.powerset := by
      intro s hs
      rcases mem_insert.mp hs with rfl|hs
      · exact mem_powerset.mpr (Subset.refl _)
      exact mem_powerset.mpr (mem_filter.mp hs).2
    refine le_trans (b:=∑ s ∈ insert t L, (2:ℝ)^s.card) ?_
      (sum_le_sum_of_subset_of_nonneg sub (by intros;positivity))
    rw [sum_insert htL]
    exact add_le_add_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) _
  have h1 := sum_le_sum h
  rw [sum_comm] at h1
  have h2 := sum_le_sum g
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h2
  have h3 : 1 ≤ (B.card:ℝ) := by
    exact_mod_cast (show 1 ≤ B.card by unfold B;rw [card_powersetCard];exact Nat.choose_pos hr)
  have h4 : (d.card.choose r:ℝ)=(B.card:ℝ) := by simp [B]
  rw [h4,mul_comm]
  exact (add_le_add h3 h1).trans h2

end BoolPatch
open Finset

theorem Conjectures.Goldbach.Ms04BooleanFiniteDifferenceAndFactorialTvBound : (letI := Classical.propDecidable;
∀ (n r : ℕ) (d0 x : Fin n → ℕ × ℕ) (F : (Fin n → ℕ × ℕ) → ℝ),
  1 ≤ r →
  (∀ y : Fin n → ℕ × ℕ, |F y| ≤ 1) →
  let patch : Finset (Fin n) → (Fin n → ℕ × ℕ) := fun T i =>
    if i ∈ T then x i else d0 i
  let Delta_F : Finset (Fin n) → ℝ := fun S =>
    (S.powerset).sum (fun T => (-1 : ℝ) ^ (S.card - T.card) * F (patch T))
  let dev : ℕ := ((Finset.univ : Finset (Fin n)).filter (fun i => x i ≠ d0 i)).card
  (∀ S : Finset (Fin n), (∃ i ∈ S, x i = d0 i) → Delta_F S = 0) ∧
  (∀ S : Finset (Fin n), |Delta_F S| ≤ (2 : ℝ) ^ S.card) ∧
  ((Finset.univ : Finset (Finset (Fin n))).sum Delta_F = F x) ∧
  (|F x - (((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card < r)).sum Delta_F)| ≤
    ((3 : ℝ) ^ r) * (Nat.choose dev r : ℝ))) := by
  classical
  intro n r d0 x F _ hF patch D dev
  let d := univ.filter fun i => x i ≠ d0 i
  have hz : ∀ S, (∃ i ∈ S, x i = d0 i) → D S = 0 := by
    rintro S ⟨i,hi,he⟩
    change BoolPatch.diff (fun s => F (patch s)) S = 0
    have hh : ∀ t, patch (insert i t)=patch t := by
      intro t;funext j
      by_cases h : j=i
      · subst j;simp [patch,he]
      simp [patch,h]
    rw [← insert_erase hi,BoolPatch.step _ (notMem_erase _ _)]
    simp only [hh,sub_self]
  have hs : ∀ S, S ∉ d.powerset → D S = 0 := by
    intro S h
    apply hz
    by_contra! hn
    exact h (mem_powerset.mpr fun i hi => mem_filter.mpr ⟨mem_univ _,hn i hi⟩)
  have hb : ∀ S, |D S| ≤ (2:ℝ)^S.card := by
    intro S
    unfold D
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _t ∈ S.powerset, (1:ℝ) := by
        apply sum_le_sum
        intro t _
        simpa [abs_mul] using hF (patch t)
      _ = _ := by simp
  have ht : ∑ S, D S = F x := by
    have e : patch univ=x := by funext i;simp [patch]
    have hh := BoolPatch.total univ (fun s => F (patch s))
    rw [powerset_univ,e] at hh
    exact hh
  refine ⟨hz,hb,ht,?_⟩
  have ev : dev = d.card := by
    unfold dev d;congr 1;ext;simp
  rw [ev]
  have ep : (letI := Classical.propDecidable; univ.filter (fun S : Finset (Fin n) => S.card < r)) =
      univ.filter (fun S : Finset (Fin n) => S.card < r) := by ext;simp
  rw [ep]
  by_cases hr : r ≤ d.card
  · have hsub : d.powerset.filter (fun S => S.card < r) ⊆ univ.filter (fun S => S.card < r) :=
      fun S h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    rw [← sum_subset hsub (fun S h hn => hs S (fun e => hn (mem_filter.mpr ⟨e,(mem_filter.mp h).2⟩)))]
    apply (abs_sub _ _).trans
    exact (add_le_add (hF x) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun S _ => hb S)))).trans
      (BoolPatch.low d hr)
  · have eq : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card < r), D S = F x := by
      rw [← ht]
      apply sum_subset (filter_subset _ _)
      intro S h hn
      exact hs S (fun hh => hn (mem_filter.mpr ⟨h,lt_of_le_of_lt (card_le_card (mem_powerset.mp hh)) (by omega)⟩))
    rw [eq,sub_self,abs_zero]; positivity
