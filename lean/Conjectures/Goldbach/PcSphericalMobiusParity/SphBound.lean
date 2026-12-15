import Conjectures.Goldbach.PcSphericalMobiusParity.SphLift

open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β γ ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Inhabited α]
  [DecidableEq β] [DecidableEq γ]

theorem lift {t : ι → Finset α} {a b : ι → α → β} {c : ι → α → γ}
    {S : Finset ι} {q M : ℝ} {d : ℕ} {f g : (ι → α) → ℝ}
    (hq : 0 ≤ q) (hm : 0 ≤ M) (h : ∀ i ∈ S, Gap (t i) (a i) (b i) (c i) q)
    (hf : fix t b S f) (hg : fix t a S g) (hl : Low t c S d M f) :
    tst (grid t) f g ≤ q^d * en (grid t) f + 2^S.card * M := by
  induction S using Finset.induction_on generalizing d f g with
  | empty =>
    cases d with
    | zero =>
      rw [pow_zero,one_mul]
      exact (tst_le ..).trans (le_add_of_nonneg_right (by positivity))
    | succ d =>
      have h1 := hl ∅ (Subset.refl _) (by simp) g (fun i hi => (notMem_empty i hi).elim)
      have h2 : 0 ≤ en (grid t) f := sum_nonneg fun _ _ => sq_nonneg _
      simp only [card_empty,pow_zero,one_mul]
      exact h1.trans (le_add_of_nonneg_left (by positivity))
  | @insert i S hi ih =>
    cases d with
    | zero =>
      rw [pow_zero,one_mul]
      exact (tst_le ..).trans (le_add_of_nonneg_right (by positivity))
    | succ d =>
      have h' := fun j (hj : j ∈ S) => h j (mem_insert_of_mem hj)
      have hf' : fix t b S f := fun j hj => hf j (mem_insert_of_mem hj)
      have hg' : fix t a S g := fun j hj => hg j (mem_insert_of_mem hj)
      have h1 := keep_fix hf' hi c
      have h2 := keep_fix hg' hi c
      have hp := ih h' h1 h2 (low_head hi hl)
      have hr := ih h' (keep_fix (sub_fix hf' h1) hi a) (sub_fix hg' h2) (low_tail hi hl a)
      have H := h i (mem_insert_self ..)
      have he := cut_gap H (hf i (mem_insert_self ..))
      have hq' := mul_le_mul_of_nonneg_left he (pow_nonneg hq d)
      have ht : stable (grid t) (axis a i) (fun x => g x - pr (grid t) (axis c i) g x) := by
        intro x hx y hy e
        dsimp only
        rw [hg i (mem_insert_self ..) x hx y hy e,
          gap_st H (pr_st _ _ _) x hx y hy e]
      rw [tst_move _ ht] at hr
      rw [← tst_split _ (axis c i),card_insert_of_notMem hi,
        ← pyth _ (axis c i) f,pow_succ,pow_succ]
      rw [pow_succ] at hp
      exact (add_le_add hp hr).trans (by linarith only [hq'])

theorem lift_scaled {t : ι → Finset α} {a b : ι → α → β} {c : ι → α → γ}
    {S : Finset ι} {q M D : ℝ} {d : ℕ} {f g : (ι → α) → ℝ}
    (hq : 0 ≤ q) (hm : 0 ≤ M) (hd : 0 < D)
    (h : ∀ i ∈ S, Gap (t i) (a i) (b i) (c i) q)
    (hf : fix t b S f) (hg : fix t a S g) (hl : Low t c S d M f)
    (h1 : en (grid t) f ≤ (grid t).card) (h2 : en (grid t) g ≤ (grid t).card)
    (h3 : q^d * (grid t).card + 2^S.card * M ≤ D^2 * (grid t).card) :
    ∑ x ∈ grid t, f x * g x ≤ D * (grid t).card := by
  have hg' : fix t a S (fun x => D * g x) := by
    intro i hi x hx y hy e
    exact congrArg (D*·) (hg i hi x hx y hy e)
  have hp := (lift hq hm h hf hg' hl).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left h1 (pow_nonneg hq d)) _).trans h3)
  rw [tst_eq] at hp
  simp only [en,mul_pow,mul_left_comm _ D,← mul_sum] at hp
  apply le_of_mul_le_mul_left _ hd
  unfold en at h2
  linarith only [hp,mul_le_mul_of_nonneg_left h2 (sq_nonneg D)]

end CheckDD
