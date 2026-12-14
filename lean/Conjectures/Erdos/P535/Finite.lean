import Conjectures.Erdos.P535.ClassicalBound
import Conjectures.Erdos.P535.Layers

/-! A finite estimate for the extremal size in Erdős problem 535.
Partition by the small-prime signature and the number of large-prime
layers. In each class use the uniform sunflower threshold. -/

namespace GcdSunflower

open Finset
open scoped Classical

def Avoids (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, S.card = r →
    ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)

variable {r N Y C : ℕ} {A : Finset ℕ}

private theorem constant_inter_gcd (hA : A ⊆ Icc 1 N)
    (sig : ∀ a ∈ A, ∀ b ∈ A, signature Y N a = signature Y N b)
    {K : Finset Letter}
    (hi : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → layers Y a ∩ layers Y b = K) :
    ∃ d, (A : Set ℕ).Pairwise fun a b => Nat.gcd a b = d := by
  by_cases h : ∃ c ∈ A, ∃ d ∈ A, c ≠ d
  · obtain ⟨c, hc, d, hd, hcd⟩ := h
    refine ⟨Nat.gcd c d, ?_⟩
    intro a ha b hb hab
    have hmem (x : ℕ) (hx : x ∈ A) : 0 < x ∧ x ≤ N := mem_Icc.mp (hA hx)
    exact gcd_eq_of_inter (hmem a ha).1 (hmem a ha).2 (hmem b hb).1 (hmem b hb).2
      (hmem c hc).1 (hmem c hc).2 (hmem d hd).1 (hmem d hd).2
      (sig a ha c hc) (sig b hb d hd) ((hi a ha b hb hab).trans (hi c hc d hd hcd).symm)
  · exact ⟨0, fun a ha b hb hab => (h ⟨a, ha, b, hb, hab⟩).elim⟩

private theorem layer_injective (hA : A ⊆ Icc 1 N)
    (sig : ∀ a ∈ A, ∀ b ∈ A, signature Y N a = signature Y N b) :
    Set.InjOn (layers Y) (A : Set ℕ) := by
  intro a ha b hb he
  obtain ⟨ha₀, haN⟩ := mem_Icc.mp (hA ha)
  obtain ⟨hb₀, hbN⟩ := mem_Icc.mp (hA hb)
  exact layers_inj ha₀ haN hb₀ hbN (sig a ha b hb) he

private theorem no_flower (hA : A ⊆ Icc 1 N) (avoid : Avoids r A)
    (sig : ∀ a ∈ A, ∀ b ∈ A, signature Y N a = signature Y N b) :
    ¬ Threshold.flower r (A.image (layers Y)) := by
  rintro ⟨B, hB, hb, K, hk⟩
  let S := A.filter fun a => layers Y a ∈ B
  have hSA : S ⊆ A := filter_subset _ _
  have hij := layer_injective hA sig
  have him : S.image (layers Y) = B := by
    ext t
    constructor
    · intro ht
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp ha).2
    · intro ht
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (hB ht)
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, ht⟩, rfl⟩
  have hsc : S.card = r := by
    have hs : Set.InjOn (layers Y) (S : Set ℕ) :=
      fun _ ha _ hb h => hij (hSA ha) (hSA hb) h
    rw [← card_image_of_injOn hs, him, hb]
  apply avoid S hSA hsc
  refine constant_inter_gcd (Y := Y) (K := K) (hSA.trans hA)
    (fun a ha b hb => sig a (hSA ha) b (hSA hb)) ?_
  intro a ha b hb hab
  exact hk _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2
    (fun h => hab (hij (hSA ha) (hSA hb) h))

def Exponential (r C : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → sInf (Threshold.valid n r) < C ^ n

private theorem class_bound (hexp : Exponential r C)
    (hA : A ⊆ Icc 1 N) (avoid : Avoids r A)
    (sig : ∀ a ∈ A, ∀ b ∈ A, signature Y N a = signature Y N b)
    {n : ℕ} (uni : ∀ a ∈ A, (layers Y a).card = n) :
    A.card ≤ C ^ n := by
  let F := A.image (layers Y)
  have hu : ∀ S ∈ F, S.card = n := by
    intro S hS
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hS
    exact uni a ha
  have heq : F.card = A.card := card_image_of_injOn (layer_injective hA sig)
  rw [← heq]
  by_cases hn : n = 0
  · subst n
    rw [pow_zero]
    exact card_le_one.mpr (fun a ha b hb =>
      (card_eq_zero.mp (hu a ha)).trans (card_eq_zero.mp (hu b hb)).symm)
  · by_contra! h
    have hlarge := (hexp n (Nat.pos_of_ne_zero hn)).le.trans h.le
    have hs := Threshold.minimum_works n r Letter F hu hlarge
    have hfree := no_flower hA avoid sig
    apply hfree
    convert hs using 1

theorem finite_bound (hC : 0 < C) (hexp : Exponential r C)
    (hA : A ⊆ Icc 1 N) (avoid : Avoids r A) (hY : 1 < Y) :
    A.card ≤ (Nat.log 2 N + 1) ^ Y * (2*C) ^ Nat.log Y N := by
  let K := Nat.log Y N
  let X := Fin Y → Fin (Nat.log 2 N + 1)
  let I := (univ : Finset X) ×ˢ range (K+1)
  let key := fun a : ℕ => (signature Y N a, (layers Y a).card)
  have hmap : Set.MapsTo key (A : Set ℕ) (I : Set (X × ℕ)) := by
    intro a ha
    obtain ⟨ha₀, haN⟩ := mem_Icc.mp (hA ha)
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr
      (Nat.lt_succ_of_le (layers_bound ha₀ haN hY))⟩
  have hcard (z : X × ℕ) (hz : z ∈ I) :
      (A.filter fun a => key a = z).card ≤ C ^ K := by
    let B := A.filter fun a => key a = z
    have hBA : B ⊆ A := filter_subset _ _
    have he (a : ℕ) (ha : a ∈ B) : key a = z := (mem_filter.mp ha).2
    have hle : z.2 ≤ K := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hz).2)
    have hf : Avoids r B := fun S hS => avoid S (hS.trans hBA)
    refine le_trans ?_ (Nat.pow_le_pow_right hC hle)
    exact class_bound (Y := Y) hexp (hBA.trans hA) hf
      (fun a ha b hb => congrArg Prod.fst ((he a ha).trans (he b hb).symm))
      (fun a ha => congrArg Prod.snd (he a ha))
  calc
    A.card = ∑ z ∈ I, (A.filter fun a => key a = z).card := card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _z ∈ I, C ^ K := sum_le_sum hcard
    _ = I.card * C ^ K := sum_const_nat (fun _ _ => rfl)
    _ = (Nat.log 2 N + 1) ^ Y * (K+1) * C ^ K := by
      simp [I, X]
    _ ≤ (Nat.log 2 N + 1) ^ Y * (2^K) * C ^ K := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := K)))
    _ = _ := by rw [mul_pow, Nat.mul_assoc]

end GcdSunflower
