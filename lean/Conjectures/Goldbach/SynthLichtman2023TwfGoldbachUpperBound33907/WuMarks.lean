import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFamily

/-!
SPDX-License-Identifier: Apache-2.0

The first two marks are forced.  The third is free.  For a fixed
complement and a fixed third mark use all orderings of the remaining
prime factors, so the reciprocal factorial is exact in this step.
-/
noncomputable section

namespace WuChen
open Finset
open scoped Classical

def marks (N m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun q => (N:ℝ)^b ≤ q ∧ (q:ℝ) < (N:ℝ)^a

def rough (N m : ℕ) (z : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → (N:ℝ)^z ≤ q

def fibre (k N m : ℕ) : Finset (Family k) :=
  (switched k N).filter fun t => prod t = m

def extra (N m : ℕ) : ℝ :=
  ((fibre 1 N m).card:ℝ) + ((fibre 2 N m).card:ℝ) / 2 + ((fibre 3 N m).card:ℝ) / 6

lemma extra_nonneg (N m : ℕ) : 0 ≤ extra N m := by unfold extra; positivity

lemma factors_le {N m : ℕ} (hN : 1 < N) (hm : m < N) (h : rough N m b) :
    m.primeFactors.card ≤ 6 := by
  by_cases hz : m = 0
  · simp [hz]
  by_contra! hc
  have hN1 : (1:ℝ) < N := by exact_mod_cast hN
  have hh : (1:ℝ) ≤ b * m.primeFactors.card := by
    have ht : (7:ℝ) ≤ m.primeFactors.card := by exact_mod_cast Nat.succ_le_of_lt hc
    unfold b
    linarith only [ht]
  have hh' : (N:ℝ) ≤ m := by
    calc
      (N:ℝ) = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (N:ℝ)^(b*m.primeFactors.card) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le hh
      _ = ∏ _q ∈ m.primeFactors, (N:ℝ)^b := by
        rw [prod_const,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      _ ≤ ∏ q ∈ m.primeFactors, (q:ℝ) := by
        refine prod_le_prod₀ (fun _ _ => by positivity) ?_
        intro q hq
        exact h q (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
      _ ≤ (m:ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd m))
  exact hm.not_ge (Nat.cast_le.mp hh')

lemma marks_le {N m : ℕ} (hN : 1 < N) (hm : m < N) (h : rough N m b) :
    (marks N m).card ≤ 6 :=
  (card_filter_le _ _).trans (factors_le hN hm h)

private theorem ordered_prod {k : ℕ} (S : Finset ℕ) (e : Fin k ≃ ↥S) :
    (∏ i, (e i : ℕ)) = ∏ q ∈ S, q := by
  calc
    _ = ∏ i : S, (i:ℕ) := Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = ∏ q ∈ S, q := prod_attach S (fun i => i)

theorem one_mark {N m x y z k : ℕ} (hN : m < N) (hp : (N-m).Prime)
    (hsq : Squarefree m) (hx : x ∈ m.primeFactors)
    (hy : y ∈ m.primeFactors.erase x) (hz : z ∈ (m.primeFactors.erase x).erase y)
    (hb : (N:ℝ)^b ≤ x) (hxy : x < y) (hyz : y < z) (ha : (z:ℝ) < (N:ℝ)^a)
    (hrest : ∀ q ∈ (m.primeFactors.erase x).erase y, y < q)
    (hk : m.primeFactors.card = k + 3) :
    k.factorial ≤ ((fibre k N m).filter fun t => t.2.2.1 = z).card := by
  let S := ((m.primeFactors.erase x).erase y).erase z
  have hS : S.card = k := by
    unfold S
    rw [card_erase_of_mem hz,card_erase_of_mem hy,card_erase_of_mem hx,hk]
    omega
  have he : Nonempty (Fin k ≃ ↥S) :=
    Fintype.card_eq.mp (by simp [hS])
  have hc : (univ : Finset (Fin k ≃ ↥S)).card = k.factorial := by
    rw [card_univ,Fintype.card_equiv he.some,Fintype.card_fin]
  have ht : ∀ q ∈ S, q ∈ m.primeFactors :=
    fun _ hq => mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hq))
  have hqN (q : ℕ) (hq : q ∈ m.primeFactors) : q ∈ range N := by
    obtain ⟨_,hd,hm⟩ := Nat.mem_primeFactors.mp hq
    exact mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd).trans_lt hN)
  have hmy := mem_of_mem_erase hy
  have hmz := mem_of_mem_erase (mem_of_mem_erase hz)
  have hm : x*y*z*(∏ q ∈ S, q) = m := by
    unfold S
    rw [mul_assoc (x*y) z, mul_prod_erase _ (fun q => q) hz, mul_assoc x y,
      mul_prod_erase _ (fun q => q) hy, mul_prod_erase _ (fun q => q) hx,
      Nat.prod_primeFactors_of_squarefree hsq]
  let f : (Fin k ≃ ↥S) → Family k := fun e => (x,y,z,fun i => (e i : ℕ))
  rw [← hc]
  apply card_le_card_of_injOn f
  · intro e _
    have heq : prod (f e) = m := by
      change x*y*z*(∏ i, (e i : ℕ)) = m
      rw [ordered_prod, hm]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,
      by rw [heq]; exact hp⟩,heq⟩,rfl⟩
    · exact mem_product.mpr ⟨hqN x hx,mem_product.mpr ⟨hqN y hmy,
        mem_product.mpr ⟨hqN z hmz,Fintype.mem_piFinset.mpr fun i =>
        hqN _ (ht _ (e i).property)⟩⟩⟩
    refine ⟨(Nat.mem_primeFactors.mp hx).1,(Nat.mem_primeFactors.mp hmy).1,
      (Nat.mem_primeFactors.mp hmz).1, hb,hxy,hyz,ha, ?_,heq.trans_lt hN⟩
    intro i
    exact ⟨(Nat.mem_primeFactors.mp (ht _ (e i).property)).1,
      hrest _ (mem_of_mem_erase (e i).property)⟩
  intro e _ e' _ hef
  exact Equiv.ext fun i => Subtype.ext (congrArg (fun t : Family k => t.2.2.2 i) hef)

end WuChen
end
