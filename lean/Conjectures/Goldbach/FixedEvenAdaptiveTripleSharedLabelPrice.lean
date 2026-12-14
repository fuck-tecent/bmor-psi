import Mathlib

open Finset
noncomputable section
namespace SharedPrice

def light (S : Finset ℕ) (t : ℕ → ℝ) := S.powerset.filter fun U => (∑ i ∈ U, t i) < 1/2
def layer (S : Finset ℕ) (t : ℕ → ℝ) (k : ℕ) := (light S t).filter fun U => U.card = k

variable {S : Finset ℕ} {t : ℕ → ℝ}

theorem half (hs : (∑ i ∈ S, t i) = 1)
    (hav : ∀ U ∈ S.powerset, U ≠ S → (∑ i ∈ U, t i) ≠ 1/2) :
    (light S t).card + (light S t).card = 2^S.card := by
  let P := fun U : Finset ℕ => (∑ i ∈ U, t i) < 1/2
  have hsum (U : Finset ℕ) (hu : U ⊆ S) :
      (∑ i ∈ S \ U, t i) + (∑ i ∈ U, t i) = 1 :=
    (sum_sdiff hu).trans hs
  have hc : (S.powerset.filter (fun U => ¬P U)).card = (light S t).card := by
    apply card_bij (fun U _ => S \ U)
    · intro U hu
      obtain ⟨hu,hp⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
      have he : (∑ i ∈ U, t i) ≠ 1/2 := by
        by_cases h : U = S
        · rw [h,hs]; norm_num
        · exact hav U hu h
      unfold P at hp
      linarith [lt_of_le_of_ne (le_of_not_gt hp) he.symm,hsum U (mem_powerset.mp hu)]
    · intro U hu V hv he
      have hu' := mem_powerset.mp (mem_filter.mp hu).1
      have hv' := mem_powerset.mp (mem_filter.mp hv).1
      have hh := congrArg (fun T => S \ T) he
      simpa only [Finset.sdiff_sdiff_eq_self hu',Finset.sdiff_sdiff_eq_self hv'] using hh
    · intro U hu
      obtain ⟨hu,hp⟩ := mem_filter.mp hu
      have h := mem_powerset.mp hu
      refine ⟨S \ U,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩,Finset.sdiff_sdiff_eq_self h⟩
      unfold P
      linarith [hsum U h]
  have h := card_filter_add_card_filter_not (s:=S.powerset) P
  rw [hc,card_powerset] at h
  exact h

theorem size (ht : ∀ i ∈ S, 1/8 < t i) {U : Finset ℕ} (hu : U ∈ light S t) :
    U.card ≤ 3 := by
  obtain ⟨hh,hl⟩ := mem_filter.mp hu
  have he := sum_le_sum (s:=U) (f:=fun _ => (1:ℝ)/8) (g:=t)
    (fun i hi => (ht _ (mem_powerset.mp hh hi)).le)
  rw [sum_const,nsmul_eq_mul] at he
  by_contra! h
  have hc : (4:ℝ) ≤ U.card := by exact_mod_cast h
  linarith

theorem all_one (ht : ∀ i ∈ S, 1/8 < t i) (hs : (∑ i ∈ S, t i) = 1) (hc : 5 ≤ S.card) :
    (layer S t 1).card = S.card := by
  have h : layer S t 1 = S.powersetCard 1 := by
    ext U
    simp only [layer,light,mem_filter,mem_powerset,mem_powersetCard]
    refine ⟨fun hh => ⟨hh.1.1,hh.2⟩,?_⟩
    rintro ⟨hu,hn⟩
    refine ⟨⟨hu,?_⟩,hn⟩
    have hh := card_sdiff_of_subset hu
    have hm : 4 ≤ (S \ U).card := by omega
    have he := sum_lt_sum_of_nonempty (s:=S \ U) (f:=fun _ => (1:ℝ)/8) (g:=t)
      (card_pos.mp (by omega)) (fun i hi => ht _ (mem_sdiff.mp hi).1)
    rw [sum_const,nsmul_eq_mul] at he
    have hb : (4:ℝ) ≤ (S \ U).card := by exact_mod_cast hm
    linarith [(sum_sdiff hu (f:=t)).trans hs]
  rw [h,card_powersetCard,Nat.choose_one_right]

theorem triple (ht : ∀ i ∈ S, 1/8 < t i) (hm : (layer S t 3).Nonempty) :
    3 ≤ (layer S t 1).card := by
  obtain ⟨U,hu⟩ := hm
  obtain ⟨hu,hc⟩ := mem_filter.mp hu
  obtain ⟨hu,hl⟩ := mem_filter.mp hu
  have hs : U.powersetCard 1 ⊆ layer S t 1 := by
    intro V hv
    obtain ⟨hv,hn⟩ := mem_powersetCard.mp hv
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hv.trans (mem_powerset.mp hu)),?_⟩,hn⟩
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hv
      (fun i hi _ => le_trans (by norm_num) (ht i (mem_powerset.mp hu hi)).le)) hl
  simpa [card_powersetCard,hc] using card_le_card hs

theorem six (ht : ∀ i ∈ S, 1/8 < t i) (hc : S.card = 6)
    (hl : (light S t).card = 32) : 10 ≤ (layer S t 3).card := by
  have hh : light S t ⊆ S.powersetCard 0 ∪ S.powersetCard 1 ∪ S.powersetCard 2 ∪ layer S t 3 := by
    intro U hu
    have h := size ht hu
    have hs := mem_powerset.mp (mem_filter.mp hu).1
    simp only [mem_union,mem_powersetCard,layer,mem_filter,hs,hu,true_and]
    omega
  have h := (card_le_card hh).trans (card_union_le _ _)
  have h' := (card_union_le (S.powersetCard 0 ∪ S.powersetCard 1) (S.powersetCard 2)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_powersetCard,card_powersetCard,card_powersetCard,hc] at h'
  have h₂ : (S.powersetCard 0 ∪ S.powersetCard 1 ∪ S.powersetCard 2).card ≤ 22 := h'.trans (by decide)
  omega

def value (S : Finset ℕ) (t : ℕ → ℝ) (f : Finset ℕ → ℝ) :=
  ∑ U ∈ light S t, (-1:ℝ)^U.card * (if U.card = 3 then 2+f U else 1)

theorem expand (ht : ∀ i ∈ S, 1/8 < t i) (f : Finset ℕ → ℝ) :
    value S t f = (light S t).card - 2*(layer S t 1).card - 3*(layer S t 3).card -
      ∑ U ∈ layer S t 3, f U := by
  have h (U : Finset ℕ) (hu : U ∈ light S t) :
      (-1:ℝ)^U.card * (if U.card = 3 then 2+f U else 1) =
      1 - (if U.card = 1 then 2 else 0) - (if U.card = 3 then 3 else 0) -
      (if U.card = 3 then f U else 0) := by
    have hc := size ht hu
    interval_cases U.card <;> norm_num; ring
  unfold value
  rw [sum_congr rfl h,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,
    ← sum_filter,← sum_filter,← sum_filter,sum_const,sum_const,sum_const]
  simp only [layer,nsmul_eq_mul]
  ring

theorem local_price (ht : ∀ i ∈ S, 1/8 < t i) (hs : (∑ i ∈ S, t i) = 1)
    (hav : ∀ U ∈ S.powerset, U ≠ S → (∑ i ∈ U, t i) ≠ 1/2)
    (hk : S.card ≤ 6) (f : Finset ℕ → ℝ) (hf : ∀ U, 0 ≤ f U ∧ f U ≤ 3) :
    max (value S t 0) 0 - max (value S t f) 0 =
      if S.card = 5 ∧ (layer S t 3).card = 1 then ∑ U ∈ layer S t 3, f U else 0 := by
  rw [expand ht,expand ht]
  simp only [Pi.zero_apply,sum_const_zero,sub_zero]
  have hc := half hs hav
  let l := (light S t).card
  let n := (layer S t 1).card
  let m := (layer S t 3).card
  change l+l=2^S.card at hc
  have h0 : 0 ≤ ∑ U ∈ layer S t 3, f U := sum_nonneg fun U _ => (hf U).1
  have h3 : (∑ U ∈ layer S t 3, f U) ≤ m*3 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun U _ => (hf U).2
  change max ((l:ℝ)-2*n-3*m) 0 - max ((l:ℝ)-2*n-3*m-_) 0 = _
  split
  · rename_i he
    obtain ⟨he,h1⟩ := he
    have hn : n = 5 := (all_one ht hs he.ge).trans he
    have hm : m = 1 := h1
    rw [he] at hc
    have hl : l = 16 := by omega
    rw [hn,hm,hl]
    rw [hm] at h3
    norm_num at h3 ⊢
    rw [max_eq_left (by linarith)]
    ring
  · rename_i he
    by_cases hm : m = 0
    · have hh : (∑ U ∈ layer S t 3, f U) = 0 := by rw [hm] at h3; simp at h3; linarith
      rw [hh,sub_zero,sub_self]
    have hle : l ≤ 2*n+3*m := by
      have hn : 3 ≤ n := triple ht (card_pos.mp (show 0 < m by omega))
      rcases lt_trichotomy S.card 5 with h|h|h
      · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show S.card ≤ 4 by omega)
        omega
      · have hn' : n = 5 := (all_one ht hs h.ge).trans h
        have hm' : m ≠ 1 := fun h₁ => he ⟨h,h₁⟩
        rw [h] at hc
        omega
      · have hh : S.card = 6 := by omega
        rw [hh] at hc
        have hm' : 10 ≤ m := six ht hh (by change l = 32; omega)
        omega
    have hh : (l:ℝ) ≤ 2*n+3*m := by exact_mod_cast hle
    rw [max_eq_right (by linarith),max_eq_right (by linarith),sub_self]

end SharedPrice
end

open SharedPrice

theorem Conjectures.Goldbach.FixedEvenAdaptiveTripleSharedLabelPrice : (by
  classical
  exact ∀ (X : Finset ℕ) (A : ℕ → Finset ℕ) (t : ℕ → ℕ → ℝ)
    (w : ℕ → ℝ) (h : ℕ) (b : ℕ → Finset ℕ → Fin h) (K : ℝ),
    1 ≤ h → 1 ≤ K →
    let T := fun (r : ℕ) (U : Finset ℕ) => ∑ i ∈ U, t r i
    (∀ r ∈ X, 0 ≤ w r ∧ 2 ≤ (A r).card ∧ (A r).card ≤ 6 ∧
      (∀ i ∈ A r, 1/8 < t r i) ∧ T r (A r) = 1 ∧
      (∀ U ∈ (A r).powerset, U ≠ A r → T r U ≠ 1/2)) →
    let L := fun r : ℕ => (A r).powerset.filter (fun U => T r U < 1/2)
    let M := fun r : ℕ => (L r).filter (fun U => U.card = 3)
    let earn := fun r : ℕ => (A r).card = 5 ∧ (M r).card = 1
    let H := fun (g : Fin h → ℝ) (r : ℕ) =>
      ∑ U ∈ L r, (-1 : ℝ)^U.card * (if U.card = 3 then 2 + g (b r U) else 1)
    let C := fun z : ℝ => z - K * max z 0
    let Δ := fun g : Fin h → ℝ => ∑ r ∈ X, w r * (C (H g r) - C (H 0 r))
    let D := fun j : Fin h => ∑ r ∈ X, w r *
      (((M r).filter (fun U => b r U = j)).card : ℝ) * ((if earn r then K else 0)-1)
    let best := fun j : Fin h => if 0 < D j then (3 : ℝ) else 0
    (∀ g : Fin h → ℝ, (∀ j, 0 ≤ g j ∧ g j ≤ 3) →
      (∀ r ∈ X, max (H 0 r) 0 - max (H g r) 0 =
        (if earn r then ∑ U ∈ M r, g (b r U) else 0)) ∧
      Δ g = (∑ j, g j * D j) ∧ Δ g ≤ Δ best) ∧
    Δ best = 3 * (∑ j, max (D j) 0)) := by
  classical
  intro X A t w h b K hh hK T hw L M earn H C Δ D best
  have price (g : Fin h → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 3) (r : ℕ) (hr : r ∈ X) :
      max (H 0 r) 0 - max (H g r) 0 =
        (if earn r then ∑ U ∈ M r, g (b r U) else 0) := by
    obtain ⟨_,_,hk,ht,hs,ha⟩ := hw r hr
    exact local_price (S:=A r) (t:=t r) ht hs ha hk (fun U => g (b r U)) (fun U => hg _)
  have decrease (g : Fin h → ℝ) (r : ℕ) (hr : r ∈ X) :
      H g r - H 0 r = -(∑ U ∈ M r, g (b r U)) := by
    have ht := (hw r hr).2.2.2.1
    change value (A r) (t r) (fun U => g (b r U)) - value (A r) (t r) 0 =
      -(∑ U ∈ layer (A r) (t r) 3, g (b r U))
    rw [expand ht,expand ht]
    simp
  have total (g : Fin h → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 3) :
      Δ g = ∑ j, g j * D j := by
    unfold Δ D
    simp_rw [mul_sum]
    rw [sum_comm (s:=univ)]
    apply sum_congr rfl
    intro r hr
    have he : (∑ U ∈ M r, g (b r U)) = ∑ j,
        g j * (((M r).filter (fun U => b r U = j)).card : ℝ) := by
      rw [← sum_fiberwise_of_maps_to (g:=b r) (t:=univ) (fun _ _ => mem_univ _)]
      apply sum_congr rfl
      intro j _
      rw [mul_comm,← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun U hU => by rw [(mem_filter.mp hU).2]
    have hp := price g hg r hr
    have hd := decrease g r hr
    calc
      _ = w r * (∑ U ∈ M r, g (b r U)) * ((if earn r then K else 0)-1) := by
        unfold C
        by_cases hn : earn r
        · rw [ite_eq_left hn] at hp ⊢
          linear_combination w r * hd + (w r * K) * hp
        · rw [ite_eq_right hn] at hp ⊢
          linear_combination w r * hd + (w r * K) * hp
      _ = _ := by
        rw [he,mul_sum,sum_mul]
        apply sum_congr rfl
        intro j _
        ring
  have hb : ∀ j, 0 ≤ best j ∧ best j ≤ 3 := by
    intro j
    unfold best
    split <;> norm_num
  constructor
  · intro g hg
    refine ⟨price g hg,total g hg,?_⟩
    rw [total g hg,total best hb]
    apply sum_le_sum
    intro j _
    unfold best
    split
    · rename_i hj
      exact mul_le_mul_of_nonneg_right (hg j).2 hj.le
    · rename_i hj
      rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hg j).1 (le_of_not_gt hj)
  · rw [total best hb,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold best
    split
    · rename_i hj
      rw [max_eq_left hj.le]
    · rename_i hj
      rw [max_eq_right (le_of_not_gt hj),mul_zero,zero_mul]
