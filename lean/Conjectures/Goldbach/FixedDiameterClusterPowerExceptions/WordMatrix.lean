import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Word

/-! The absolute values of the constant coefficients of pairs of letters
give a symmetric matrix.  Summing a row factors over the individual primes.
A letter outside the output support contributes the diagonal weight with
a small Euler correction.  At an output prime we forget the letter and pay
for the size of the alphabet instead. -/

namespace FixedCluster

open Finset
noncomputable section

def squareCost (K : ℕ) : ℝ := 4 * ((K:ℝ) + 1)^2

namespace Square

variable {D R K p : ℕ} {s d : Finset ℕ}

def alphabet (D R : ℕ) : Finset ℕ := (Nat.primesLE R).filter (D < ·)

theorem alphabet_spec {p D R : ℕ} (hp : p ∈ alphabet D R) : p.Prime ∧ D < p :=
  ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩

theorem sum_words_prod (s : Finset ℕ) (f : ℕ → Option (Fin K) → ℝ) :
    (∑ u ∈ words K s, ∏ p ∈ s, f p (u p)) = ∏ p ∈ s, ∑ a, f p a := by
  classical
  rw [← prod_attach, ← show (@univ (↥s) _) = s.attach from rfl,
    Fintype.prod_sum (κ := fun _ => Option (Fin K))]
  apply sum_bij (fun u _ (p : ↥s) => u p.val)
  · exact fun _ _ => mem_univ _
  · intro u hu v hv h
    funext p
    by_cases hp : p ∈ s
    · exact congrFun h ⟨p, hp⟩
    · exact (mem_words.mp hu _ hp).trans (mem_words.mp hv _ hp).symm
  · intro v _
    refine ⟨fun p => if hp : p ∈ s then v ⟨p,hp⟩ else none, ?_, ?_⟩
    · exact mem_words.mpr fun p hp => dite_eq_right hp
    · funext p
      exact dite_eq_left p.property
  · intro u _
    exact (prod_attach s (fun p => f p (u p))).symm

def drop (d : Finset ℕ) (u : SlotWord K) : SlotWord K :=
  fun p => if p ∈ d then none else u p

theorem drop_mem {u : SlotWord K} (hu : u ∈ words K s) (d : Finset ℕ) :
    drop d u ∈ words K s := by
  refine mem_words.mpr fun p hp => ?_
  simp [drop, mem_words.mp hu p hp]

theorem drop_subword (d : Finset ℕ) (u : SlotWord K) : subword (drop d u) u := by
  intro p
  by_cases hp : p ∈ d <;> simp [drop, hp]

theorem sum_drop_le (s d : Finset ℕ) (F : SlotWord K → ℝ)
    (hF : ∀ u, 0 ≤ F u) :
    ∑ u ∈ words K s, F (drop d u) ≤ ((K : ℝ)+1)^d.card * ∑ u ∈ words K s, F u := by
  classical
  let f : SlotWord K → SlotWord K × (↥d → Option (Fin K)) :=
    fun u => (drop d u, fun p => u p.val)
  have hi : Function.Injective f := by
    intro u v h
    funext p
    by_cases hp : p ∈ d
    · exact congrFun (congrArg Prod.snd h) ⟨p,hp⟩
    · simpa only [f, drop, ite_eq_right hp] using congrFun (congrArg Prod.fst h) p
  have hs : (words K s).image f ⊆ words K s ×ˢ univ := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨drop_mem hu d, mem_univ _⟩
  calc
    _ = ∑ z ∈ (words K s).image f, F z.1 := (sum_image hi.injOn).symm
    _ ≤ ∑ z ∈ words K s ×ˢ (@univ (↥d → Option (Fin K)) _), F z.1 :=
      sum_le_sum_of_subset_of_nonneg hs fun z _ _ => hF z.1
    _ = _ := by
      rw [sum_product, mul_sum]
      apply sum_congr rfl
      intro u _
      simp

theorem wordProd_eq (s : Finset ℕ) (u : SlotWord K) :
    wordProd s u = ∏ p ∈ s with u p ≠ none, p := by
  rw [prod_filter, wordProd]
  exact prod_congr rfl fun p _ => by split <;> simp_all

theorem wordProd_pos (hs : ∀ p ∈ s, Nat.Prime p) (u : SlotWord K) :
    0 < wordProd s u := by
  rw [wordProd_eq]
  exact prod_pos fun p hp => (hs p (mem_filter.mp hp).1).pos

theorem wordProd_factors (hs : ∀ p ∈ s, Nat.Prime p) (u : SlotWord K) :
    (wordProd s u).primeFactors = s.filter (fun p => u p ≠ none) := by
  rw [wordProd_eq, Nat.primeFactors_prod (fun p hp => hs p (mem_filter.mp hp).1)]

theorem wordProd_totient (hs : ∀ p ∈ s, Nat.Prime p) (u : SlotWord K) :
    ((wordProd s u).totient : ℝ) = ∏ p ∈ s with u p ≠ none, ((p:ℝ) - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, wordProd_factors hs,
    ← wordProd_eq, Nat.div_self (wordProd_pos hs u), one_mul, Nat.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (hs p (mem_filter.mp hp).1).one_le, Nat.cast_one]

def diag (p : ℕ) (a : Option (Fin K)) : ℝ :=
  if a = none then 1 else 1 / ((p:ℝ)-1)

def pair (p : ℕ) (a b : Option (Fin K)) : ℝ :=
  if a = b then diag p a else if a = none ∨ b = none then 0 else -1 / ((p:ℝ)-1)^2

theorem diag_nonneg (hp : Nat.Prime p) (a : Option (Fin K)) : 0 ≤ diag p a := by
  have hp' : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  unfold diag
  split
  · exact zero_le_one
  · exact div_nonneg zero_le_one (sub_nonneg.mpr hp')

theorem pair_symm (p : ℕ) (a b : Option (Fin K)) : pair p a b = pair p b a := by
  by_cases h : a = b
  · rw [h]
  · simp only [pair, ite_eq_right h, ite_eq_right (Ne.symm h), or_comm]

theorem diag_prod (hs : ∀ p ∈ s, Nat.Prime p) (u : SlotWord K) :
    ∏ p ∈ s, diag p (u p) = 1 / ((wordProd s u).totient : ℝ) := by
  rw [wordProd_totient hs, prod_filter, one_div, ← prod_inv_distrib]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : u p = none <;> simp [diag,hp]

theorem pair_prod_diag (hs : ∀ p ∈ s, Nat.Prime p) (u : SlotWord K) :
    ∏ p ∈ s, pair p (u p) (u p) = 1 / ((wordProd s u).totient : ℝ) := by
  simpa only [pair, ite_true] using diag_prod hs u

theorem pair_none_sum (p : ℕ) :
    (∑ b : Option (Fin K), |pair p none b|) = 1 := by
  simp [Fintype.sum_option, pair, diag]

theorem pair_some_sum (hp : Nat.Prime p) (i : Fin K) :
    (∑ b : Option (Fin K), |pair p (some i) b|) ≤
      (1 / ((p:ℝ)-1)) * (1 + (K:ℝ)/((p:ℝ)-1)) := by
  have hp' : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have h₁ : 0 ≤ 1 / ((p:ℝ) - 1) := div_nonneg zero_le_one (sub_nonneg.mpr hp')
  have h₂ : 0 ≤ 1 / ((p:ℝ) - 1)^2 := by positivity
  rw [Fintype.sum_option]
  simp only [pair, reduceCtorEq, false_or, ite_false, ite_true, abs_zero, zero_add]
  calc
    _ ≤ ∑ j : Fin K, ((if i = j then 1 / ((p:ℝ) - 1) else 0) + 1 / ((p:ℝ)-1)^2) := by
      refine sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · simp only [h, diag, reduceCtorEq, ite_true, ite_false, abs_of_nonneg h₁]
        exact le_add_of_nonneg_right h₂
      · simp [h, neg_div]
    _ = _ := by
      rw [sum_add_distrib]
      simp
      rw [← inv_pow]
      ring

end Square
end
end FixedCluster
