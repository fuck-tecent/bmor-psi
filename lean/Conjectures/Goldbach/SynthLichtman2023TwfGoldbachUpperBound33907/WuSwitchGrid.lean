import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchBox

/-!
SPDX-License-Identifier: Apache-2.0

Products of pairwise separated prime intervals. Modified from the
one-interval support argument in Goldbach-Proofs,
WeakChenUnrestrictedComplementMass/ChenHighPhysical.lean.
-/
noncomputable section
namespace WuChen.Switch
open Finset Dyadic2k.P3star
open scoped Classical

variable {k n D X d x : ℕ} {E : Finset ℕ}

theorem mulSet_inj (sep : ∀ e ∈ E, ∀ p ∈ primeInterval d x, ¬ p ∣ e) :
    Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) (↑(E ×ˢ primeInterval d x)) := by
  rintro ⟨e,p⟩ h ⟨f,q⟩ h' he
  obtain ⟨_,hp⟩ := mem_product.mp h
  obtain ⟨hf,hq⟩ := mem_product.mp h'
  have hp' : p.Prime := (mem_filter.mp hp).2
  have hq' : q.Prime := (mem_filter.mp hq).2
  change e*p = f*q at he
  have hd : p ∣ f*q := he ▸ dvd_mul_left p e
  have ep := (Nat.prime_dvd_prime_iff_eq hp' hq').mp
    ((hp'.dvd_mul.mp hd).resolve_left (sep f hf p hp))
  subst q
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp'.pos he) rfl

theorem sum_mulSet {α : Type} [AddCommMonoid α]
    (sep : ∀ e ∈ E, ∀ p ∈ primeInterval d x, ¬ p ∣ e) (f : ℕ → α) :
    ∑ q ∈ mulSet E (primeInterval d x), f q =
      ∑ e ∈ E, ∑ p ∈ primeInterval d x, f (e*p) := by
  rw [mulSet, sum_image (mulSet_inj sep), sum_product]

theorem card_mulSet (sep : ∀ e ∈ E, ∀ p ∈ primeInterval d x, ¬ p ∣ e) :
    (mulSet E (primeInterval d x)).card = E.card * (primeInterval d x).card := by
  rw [mulSet, card_image_of_injOn (mulSet_inj sep), card_product]

theorem Grid.mem (h : Grid k n E D X) {q : ℕ} (hq : q ∈ E) :
    0 < q ∧ D ≤ q ∧ q ≤ X ∧ Odd q := by
  induction h generalizing q with
  | nil => rw [mem_singleton.mp hq]; exact ⟨by decide, le_rfl, le_rfl, odd_one⟩
  | @cons n E D X d x _ lo _ _ _ _ ih =>
    obtain ⟨⟨e,p⟩,hep,rfl⟩ := mem_image.mp hq
    obtain ⟨he,hp⟩ := mem_product.mp hep
    obtain ⟨he₀,he₁,he₂,he₃⟩ := ih he
    obtain ⟨hpi,hp'⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp hpi
    exact ⟨Nat.mul_pos he₀ hp'.pos, Nat.mul_le_mul he₁ hp₁.le,
      Nat.mul_le_mul he₂ hp₂, he₃.mul (hp'.odd_of_ne_two (by omega))⟩

theorem Grid.card_le (h : Grid k n E D X) : E.card ≤ X := by
  have hs : E ⊆ Ioc 0 X := fun _ hq => mem_Ioc.mpr ⟨(h.mem hq).1,(h.mem hq).2.2.1⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hs

theorem Grid.rough (h : Grid k n E D X) {q p : ℕ} (hq : q ∈ E) (hp : p.Prime)
    (hd : p ∣ q) : ((2^k:ℕ):ℝ)^(15/100:ℝ) < p := by
  induction h generalizing q with
  | nil =>
    rw [mem_singleton.mp hq] at hd
    exact False.elim (hp.not_dvd_one hd)
  | @cons n E D X d x _ _ _ _ size _ ih =>
    obtain ⟨⟨e,r⟩,her,rfl⟩ := mem_image.mp hq
    obtain ⟨he,hr⟩ := mem_product.mp her
    rcases hp.dvd_mul.mp hd with h|h
    · exact ih he h
    · obtain ⟨hri,hr'⟩ := mem_filter.mp hr
      have h₁ : d < r := (mem_Ioc.mp hri).1
      exact size.trans_lt (Nat.cast_lt.mpr (h₁.trans_eq ((Nat.prime_dvd_prime_iff_eq hp hr').mp h).symm))

theorem Shape.mem (h : Shape k E D X) {q : ℕ} (hq : q ∈ E) :
    D < q ∧ q ≤ X ∧ Odd q := by
  obtain ⟨n,hn,_,hg⟩ := h
  refine ⟨?_,(hg.mem hq).2.2⟩
  cases hg with
  | nil => omega
  | @cons n E D X d x prev _ _ _ _ _ =>
    obtain ⟨⟨e,p⟩,hep,rfl⟩ := mem_image.mp hq
    obtain ⟨he,hp⟩ := mem_product.mp hep
    have h₁ := prev.mem he
    have h₂ : d < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact (Nat.mul_le_mul_right d h₁.2.1).trans_lt (Nat.mul_lt_mul_of_pos_left h₂ h₁.1)

theorem Shape.rough (h : Shape k E D X) {q p : ℕ} (hq : q ∈ E) (hp : p.Prime)
    (hd : p ∣ q) : ((2^k:ℕ):ℝ)^(15/100:ℝ) < p := by
  obtain ⟨_,_,_,hg⟩ := h
  exact hg.rough hq hp hd

theorem Shape.card_le (h : Shape k E D X) : E.card ≤ X := by
  obtain ⟨_,_,_,hg⟩ := h
  exact hg.card_le

end WuChen.Switch
end
