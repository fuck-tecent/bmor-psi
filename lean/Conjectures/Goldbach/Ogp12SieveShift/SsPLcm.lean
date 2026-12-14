import Conjectures.Goldbach.Ogp12SieveShift.SsPError

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset
noncomputable section

def ssD (A : Finset ℕ) (U : ℕ) : Finset ℕ :=
  (Nat.divisors (∏ p ∈ A,p)).filter (fun d => d ≤ U)

def ssNorm (A : Finset ℕ) (H : ℕ → ℝ) (U : ℕ) : ℝ :=
  ∑ d ∈ ssD A U, ∏ p ∈ d.primeFactors, H p/(1-H p)

namespace SComp

variable {A : Finset ℕ} {U d e m : ℕ}

lemma sq_prod (hs : ∀ p ∈ A, Nat.Prime p) : Squarefree (∏ p ∈ A,p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ A,p)
  rwa [Nat.primeFactors_prod hs] at h

lemma sqD (hs : ∀ p ∈ A, Nat.Prime p) (hd : d ∈ ssD A U) : Squarefree d :=
  (sq_prod hs).squarefree_of_dvd (Nat.mem_divisors.mp (mem_filter.mp hd).1).1

lemma facD (hs : ∀ p ∈ A, Nat.Prime p) (hd : d ∈ ssD A U) : d.primeFactors ⊆ A := by
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp (mem_filter.mp hd).1
  have hf := Nat.primeFactors_mono hd hn
  rwa [Nat.primeFactors_prod hs] at hf

lemma lcmD (hd : d ∈ ssD A U) (he : e ∈ ssD A U) : Nat.lcm d e ∈ ssD A (U^2) := by
  obtain ⟨hd,hd'⟩ := mem_filter.mp hd
  obtain ⟨he,he'⟩ := mem_filter.mp he
  have h := Nat.lcm_le_mul (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he)
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
  obtain ⟨he,_⟩ := Nat.mem_divisors.mp he
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd hd he,hn⟩,
    h.trans (by rw [sq]; exact Nat.mul_le_mul hd' he')⟩

lemma fac_lcm (hd : d ≠ 0) (he : e ≠ 0) :
    (Nat.lcm d e).primeFactors = d.primeFactors ∪ e.primeFactors := by
  apply Subset.antisymm
  · rw [← Nat.primeFactors_mul hd he]
    exact Nat.primeFactors_mono (Nat.lcm_dvd_mul d e) (mul_ne_zero hd he)
  · have hn := (Nat.lcm_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he)).ne'
    exact union_subset (Nat.primeFactors_mono (Nat.dvd_lcm_left _ _) hn)
      (Nat.primeFactors_mono (Nat.dvd_lcm_right _ _) hn)

def tag (a : ℕ × ℕ) (p : ℕ) : Fin 3 :=
  if p ∈ a.1.primeFactors then
    if p ∈ a.2.primeFactors then 2 else 1
  else 0

lemma tag_rec (d e p : ℕ) (h : p ∈ d.primeFactors ∪ e.primeFactors) :
    (p ∈ d.primeFactors ↔ tag (d,e) p ≠ 0) ∧
    (p ∈ e.primeFactors ↔ tag (d,e) p ≠ 1) := by
  by_cases hd : p ∈ d.primeFactors
  · by_cases he : p ∈ e.primeFactors <;> simp [tag,hd,he]
  · have he := (mem_union.mp h).resolve_left hd
    simp [tag,hd,he]

lemma tag_sides (d e p : ℕ) (hm : Nat.lcm d e = m)
    (hd : d ≠ 0) (he : e ≠ 0) :
    (p ∈ d.primeFactors ↔ p ∈ m.primeFactors ∧ tag (d,e) p ≠ 0) ∧
    (p ∈ e.primeFactors ↔ p ∈ m.primeFactors ∧ tag (d,e) p ≠ 1) := by
  rw [← hm,fac_lcm hd he]
  by_cases h : p ∈ d.primeFactors ∪ e.primeFactors
  · simp only [h,true_and,tag_rec d e p h]
  · simp only [mem_union,not_or] at h
    simp [h.1,h.2]

lemma lcm_count (hm : Squarefree m) (D : Finset ℕ) :
    ((D ×ˢ D).filter (fun a => Nat.lcm a.1 a.2 = m)).card ≤
      3 ^ m.primeFactors.card := by
  let f : ℕ × ℕ → (↥m.primeFactors → Fin 3) := fun a p => tag a p.val
  have hq : (univ : Finset (↥m.primeFactors → Fin 3)).card = 3 ^ m.primeFactors.card := by
    simp
  rw [← hq]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  rintro ⟨d,e⟩ ha ⟨i,j⟩ hb hab
  have h₁ : Nat.lcm d e = m := (mem_filter.mp ha).2
  have h₂ : Nat.lcm i j = m := (mem_filter.mp hb).2
  have hd := hm.squarefree_of_dvd (h₁ ▸ Nat.dvd_lcm_left d e : d ∣ m)
  have he := hm.squarefree_of_dvd (h₁ ▸ Nat.dvd_lcm_right d e : e ∣ m)
  have hi := hm.squarefree_of_dvd (h₂ ▸ Nat.dvd_lcm_left i j : i ∣ m)
  have hj := hm.squarefree_of_dvd (h₂ ▸ Nat.dvd_lcm_right i j : j ∣ m)
  have h (p : ℕ) :
      (p ∈ d.primeFactors ↔ p ∈ i.primeFactors) ∧ (p ∈ e.primeFactors ↔ p ∈ j.primeFactors) := by
    obtain ⟨h₃,h₄⟩ := tag_sides d e p h₁ hd.ne_zero he.ne_zero
    obtain ⟨h₅,h₆⟩ := tag_sides i j p h₂ hi.ne_zero hj.ne_zero
    rw [h₃,h₄,h₅,h₆]
    by_cases hp : p ∈ m.primeFactors
    · have ht : tag (d,e) p = tag (i,j) p := congrFun hab ⟨p,hp⟩
      simp [ht]
    · simp [hp]
  have hdi := Finset.ext (fun p => (h p).1)
  have hej := Finset.ext (fun p => (h p).2)
  apply Prod.ext
  · change d = i
    rw [← Nat.prod_primeFactors_of_squarefree hd, hdi, Nat.prod_primeFactors_of_squarefree hi]
  · change e = j
    rw [← Nat.prod_primeFactors_of_squarefree he, hej, Nat.prod_primeFactors_of_squarefree hj]

lemma lcm_sum (hs : ∀ p ∈ A, Nat.Prime p) (R : ℕ → ℝ)
    (hr : ∀ m ∈ ssD A (U^2), 0 ≤ R m) :
    ∑ d ∈ ssD A U, ∑ e ∈ ssD A U, R (Nat.lcm d e) ≤
      ∑ m ∈ ssD A (U^2), (3:ℝ)^m.primeFactors.card * R m := by
  let D := ssD A U
  let l := fun a : ℕ × ℕ => Nat.lcm a.1 a.2
  have hl : ∀ a ∈ D ×ˢ D, l a ∈ ssD A (U^2) :=
    fun a ha => lcmD (mem_product.mp ha).1 (mem_product.mp ha).2
  have hf := sum_fiberwise_of_maps_to hl (fun a => R (l a))
  rw [sum_product] at hf
  apply le_trans (le_of_eq hf.symm)
  apply sum_le_sum
  intro m hm
  calc
    _ = ∑ _a ∈ (D ×ˢ D).filter (fun a => l a = m), R m := by
      exact sum_congr rfl (fun a ha => congrArg R (mem_filter.mp ha).2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hr m hm)
      exact_mod_cast lcm_count (sqD hs hm) D

end SComp
end
end Conjectures.Goldbach.Ogp12SieveShift_aux
