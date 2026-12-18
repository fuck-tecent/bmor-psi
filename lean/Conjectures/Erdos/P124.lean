import Mathlib
import Conjectures.Erdos.P124.Brown
import Conjectures.Erdos.P124.Part49

open Finset Filter Brown124
open scoped Pointwise

theorem Conjectures.Erdos.P124 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let represented (D : Finset ℕ) (k n : ℕ) := ∃ E : ℕ → Finset ℕ,
  (∀ d ∈ D, ∀ i ∈ E d, k ≤ i) ∧ n=∑ d ∈ D, ∑ i ∈ E d, d^i;
∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) →
  (∀ h : D.Nonempty, (D.card : ℚ) / ((D.max' h : ℚ)-1) < 1) ∧
  (1 ≤ ∑ d ∈ D, ((d : ℚ)-1)⁻¹ →
    (∀ᶠ n : ℕ in atTop, represented D 0 n) ∧
    (D.gcd id=1 → ∀ k : ℕ, 1 ≤ k → ∀ᶠ n : ℕ in atTop, represented D k n))
)) := by
  classical
  dsimp only
  intro D hd
  constructor
  · intro h
    have hm := hd _ (D.max'_mem h)
    have hc := Finset.card_le_card (show D ⊆ Icc 3 (D.max' h) from
      fun x hx => mem_Icc.mpr ⟨hd x hx, D.le_max' x hx⟩)
    rw [Nat.card_Icc] at hc
    have hc' : D.card + 1 < D.max' h := by omega
    have hq : (D.card : ℚ) + 1 < D.max' h := by exact_mod_cast hc'
    exact (div_lt_one (by linarith [Nat.cast_nonneg (α := ℚ) D.card] :
      0 < (D.max' h : ℚ) - 1)).mpr (by linarith)
  intro hs
  constructor
  · have hc : 2 ≤ D.card := by
      have hle : (1 : ℚ) ≤ ∑ _d ∈ D, (1 / 2 : ℚ) := by
        refine hs.trans (sum_le_sum ?_)
        intro d hd'
        have h3 : (3 : ℚ) ≤ d := by exact_mod_cast hd d hd'
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [sum_const, nsmul_eq_mul] at hle
      have : (2 : ℚ) ≤ D.card := by linarith
      exact_mod_cast this
    let d := D.orderEmbOfFin (k := D.card) rfl
    have hm : ∀ i, d i ∈ D := D.orderEmbOfFin_mem rfl
    have hd' : ∀ i, 2 ≤ d i := fun i => le_trans (by decide : 2 ≤ 3) (hd _ (hm i))
    have hs' : 1 ≤ ∑ i : Fin D.card, (1 : ℚ) / (d i - 1) := by
      have he : univ.image d = D := D.image_orderEmbOfFin_univ rfl
      have h := sum_image (f := fun x : ℕ => ((x : ℚ) - 1)⁻¹)
        (s := univ) (g := ⇑d) d.injective.injOn
      rw [he] at h
      simpa only [one_div] using hs.trans_eq h
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨S, _, hS⟩ := subset_sum_exists (d := ⇑d) hd' hc hs' hn
    let b : BasePower D.card → ℕ := fun p => d p.idx
    let E (x : ℕ) := (S.filter fun p => b p = x).image BasePower.exp
    refine ⟨E, fun _ _ _ _ => Nat.zero_le _, ?_⟩
    have hmap : ∀ p ∈ S, b p ∈ D := fun p _ => hm p.idx
    rw [← hS, ← sum_fiberwise_of_maps_to hmap (BasePower.val d)]
    apply sum_congr rfl
    intro x _
    have hi : Set.InjOn BasePower.exp (↑(S.filter fun p => b p = x) : Set (BasePower D.card)) := by
      intro p hp q hq he
      have hi' : p.idx = q.idx := d.injective
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      cases p
      cases q
      simp only [BasePower.mk.injEq]
      exact ⟨hi', he⟩
    unfold E
    rw [sum_image hi]
    apply sum_congr rfl
    intro p hp
    change b p ^ p.exp = x ^ p.exp
    rw [(mem_filter.mp hp).2]
  · intro hg k _
    filter_upwards [ep_all_powers k D hd hs hg] with n hn
    obtain ⟨g,hg',rfl⟩ := (Set.mem_finsetSum _ _ _).mp hn
    have hw : ∀ d ∈ D, ∃ s : Finset ℕ, (∀ i ∈ s, k ≤ i) ∧ ∑ i ∈ s, d ^ i = g d :=
      fun d h => hg' h
    choose! s hmin he using hw
    exact ⟨s, hmin, (sum_congr rfl he).symm⟩
