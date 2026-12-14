import Mathlib
open Finset
private theorem sq12 (p : ℕ) (hp : p.Prime) (h : p ≠ 3) : p = 2 ∨ p^2 % 12 = 1 := by
  by_cases h2 : p = 2
  · exact Or.inl h2
  right
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with ha|ha <;> omega
  have ho := (hp.eq_two_or_odd.resolve_left h2)
  rw [Nat.pow_mod]
  have a : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases a with a|a|a|a <;> rw [a] <;> decide


theorem Conjectures.Goldbach.PrimeSquarePairElevenModTwelve : (by
  classical
  exact
    ∀ k : ℕ, 1 ≤ k →
      let n := 12*k+11
      let P := (Finset.Icc 2 n).filter Nat.Prime
      let R := (P ×ˢ P).filter fun a =>
        a.1^2 + a.2^2 + 2 ≤ n ∧ (n - (a.1^2 + a.2^2)).Prime
      let B := P.filter fun q => q^2 + 11 ≤ n ∧ (n-9-q^2).Prime
      R.card + (if (n-18).Prime then 1 else 0) = 2 * B.card) := by
  intro k hk n P R B
  let A := B.image (fun q => (3,q))
  let C := B.image (fun q => (q,3))
  have hn : 23 ≤ n := by unfold n; omega
  have h3 : 3 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by omega⟩,Nat.prime_three⟩
  have eq : R = A ∪ C := by
    ext ⟨p,q⟩
    simp only [R,A,C,mem_filter,mem_product,mem_union,mem_image,Prod.mk.injEq,B]
    constructor
    · rintro ⟨⟨hp,hq⟩,hl,hr⟩
      have tri : p = 3 ∨ q = 3 := by
        by_contra! ne
        have hr3 : 3 ∣ n - (p^2+q^2) := by
          have he : n = 12*k+11 := rfl
          rcases sq12 p (mem_filter.mp hp).2 ne.1 with rfl|h₁ <;>
            rcases sq12 q (mem_filter.mp hq).2 ne.2 with rfl|h₂ <;> norm_num at * <;> omega
        have hr' := (Nat.dvd_prime hr).mp hr3
        have he : n = 12*k+11 := rfl
        rcases sq12 p (mem_filter.mp hp).2 ne.1 with rfl|h₁ <;>
          rcases sq12 q (mem_filter.mp hq).2 ne.2 with rfl|h₂ <;> norm_num at * <;> omega
      rcases tri with rfl|rfl
      · exact Or.inl ⟨q,⟨hq,by norm_num at *; omega,by convert hr using 1; norm_num; omega⟩,rfl,rfl⟩
      · exact Or.inr ⟨p,⟨hp,by norm_num at *; omega,by convert hr using 1; norm_num; omega⟩,rfl,rfl⟩
    · rintro (⟨q,⟨h,l,r⟩,rfl,rfl⟩|⟨p,⟨h,l,r⟩,rfl,rfl⟩)
      · exact ⟨⟨h3,h⟩,by norm_num; omega,by convert r using 1; norm_num; omega⟩
      · exact ⟨⟨h,h3⟩,by norm_num; omega,by convert r using 1; norm_num; omega⟩
  have ab : A ∩ C = if (n-18).Prime then {(3,3)} else ∅ := by
    ext ⟨p,q⟩
    have hb : 3 ∈ B ↔ (n-18).Prime := by
      simp only [B,mem_filter,h3,true_and]
      norm_num
      have e : n-9-9 = n-18 := by omega
      rw [e]; simp [show 20 ≤ n by omega]
    simp only [A,C,mem_inter,mem_image,Prod.mk.injEq]
    split <;> simp only [mem_singleton,Prod.mk.injEq,notMem_empty] <;> grind
  have ha : A.card = B.card := card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2)
  have hc : C.card = B.card := card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).1)
  have h := card_union_add_card_inter A C
  rw [ab,ha,hc,← eq] at h
  split_ifs at * <;> simp at h <;> omega
