import Conjectures.TriangleLogSaving.Am112.AmSpec
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.PrimeCounting
namespace PairBudget
open Finset
noncomputable section

def AllPrime (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p

theorem AllPrime.mono {P Q : Finset ℕ} (h : AllPrime P) (hs : Q ⊆ P) : AllPrime Q :=
  fun _ hp => h _ (hs hp)

theorem primesLE_ok (y : ℕ) : AllPrime y.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2

theorem AllPrime.pos {P : Finset ℕ} (h : AllPrime P) : 0 < size P :=
  prod_pos (fun p hp => (h p hp).pos)

theorem size_dvd {p : ℕ} {P : Finset ℕ} (hp : p ∈ P) : p ∣ size P := dvd_prod_of_mem id hp

theorem size_coprime {p : ℕ} {P : Finset ℕ} (hP : AllPrime P) (hp : p.Prime) (hn : p ∉ P) :
    p.Coprime (size P) := by
  exact Nat.coprime_prod_right_iff.mpr (fun q hq =>
    (Nat.coprime_primes hp (hP q hq)).mpr (fun he => hn (he ▸ hq)))

theorem family_card {P : Finset ℕ} (hP : AllPrime P) (z : ℕ) : (family P z).card ≤ z := by
  have hp : ∀ D ∈ family P z, AllPrime D :=
    fun _ hD => hP.mono (mem_powerset.mp (mem_filter.mp hD).1)
  have hi : Set.InjOn size (family P z) := by
    intro D hD E hE he
    exact (Nat.primeFactors_prod (hp D hD)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hp E hE)))
  have hs : (family P z).image size ⊆ Icc 1 z := by
    intro a ha
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨(hp _ hD).pos,(mem_filter.mp hD).2⟩
  rw [← card_image_of_injOn hi]
  exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)

def Period (m : ℕ) (f : ℕ → ℝ) : Prop := ∀ ⦃a b : ℕ⦄, a ≡ b [MOD m] → f a = f b

theorem crt_sum {p q : ℕ} {f g : ℕ → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) (hf : Period p f) (hg : Period q g) :
    ∑ i ∈ range (p*q), f i * g i =
      (∑ i ∈ range p, f i) * (∑ j ∈ range q, g j) := by
  let r := fun i : ℕ => (i % p,i % q)
  have hi : Set.InjOn r ↑(range (p*q)) := by
    intro a ha b hb he
    have hm : a ≡ b [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    exact hm.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have hs : (range (p*q)).image r = range p ×ˢ range q := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),mem_range.mpr (Nat.mod_lt _ hq)⟩
    · rw [card_image_of_injOn hi,card_product,card_range,card_range,card_range]
  calc
    _ = ∑ u ∈ (range (p*q)).image r, f u.1 * g u.2 := by
      rw [sum_image hi]
      refine sum_congr rfl ?_
      intro i _
      exact congrArg₂ (·*·) (hf (Nat.mod_modEq i p)).symm (hg (Nat.mod_modEq i q)).symm
    _ = _ := by
      rw [hs,sum_product, sum_mul]
      exact sum_congr rfl (fun i _ => (mul_sum (range q) g (f i)).symm)

theorem prod_period (S : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ S, Period p (f p)) : Period (size S) (fun i => ∏ p ∈ S, f p i) := by
  intro a b h
  exact prod_congr rfl (fun p hp => hf p hp (h.of_dvd (size_dvd hp)))

theorem prod_crt {S : Finset ℕ} (hs : AllPrime S) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ S, Period p (f p)) :
    ∑ i ∈ range (size S), ∏ p ∈ S, f p i =
      ∏ p ∈ S, ∑ i ∈ range p, f p i := by
  induction S using Finset.induction_on with
  | empty => simp [size]
  | @insert p S hn ih =>
    have hS := hs.mono (subset_insert p S)
    have hp := hs p (mem_insert_self _ _)
    have hfS := fun q hq => hf q (mem_insert.mpr (Or.inr hq))
    have he : size (insert p S) = p * size S := prod_insert hn
    simp only [he,prod_insert hn]
    rw [crt_sum hp.pos hS.pos (size_coprime hS hp hn)
      (hf p (mem_insert_self _ _)) (prod_period S f hfS),ih hS hfS]

theorem period_sum_mul {m : ℕ} {f : ℕ → ℝ} (hf : Period m f) (a : ℕ) :
    ∑ i ∈ range (a*m), f i = a * ∑ i ∈ range m, f i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    exact hf (by simp [Nat.ModEq])

theorem period_upper {m : ℕ} {f : ℕ → ℝ} {A B : ℝ} (hm : 0 < m) (hf : Period m f)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : ∑ i ∈ range m, f i ≤ (m:ℝ)*A)
    (hb : ∀ i, f i ≤ B) (N : ℕ) :
    ∑ i ∈ range N, f i ≤ N*A + m*B := by
  let q := N/m
  let r := N % m
  have he : q*m+r=N := by rw [mul_comm,add_comm]; exact Nat.mod_add_div N m
  have h₁ : (↑q:ℝ) * m ≤ N := by exact_mod_cast (show q*m ≤ N by omega)
  have h₂ : (↑r:ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt N hm).le
  calc
    _ = ∑ i ∈ range (q*m+r), f i := by rw [he]
    _ = q * (∑ i ∈ range m, f i) + ∑ i ∈ range r, f (q*m+i) := by
      rw [sum_range_add,period_sum_mul hf]
    _ ≤ q * ((m:ℝ)*A) + ∑ _i ∈ range r, B :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) (sum_le_sum (fun i _ => hb _))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,←mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ hA) (mul_le_mul_of_nonneg_right h₂ hB)

end
end PairBudget
