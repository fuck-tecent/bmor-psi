import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Upper

namespace SignedDebit
open Finset MidpointRows MidpointWindow MidpointSeed MidpointWorkbench
open scoped Classical
noncomputable section

def primes (N : ℕ) (X : ℝ) := (range (N+1)).filter fun p : ℕ => p.Prime ∧ (p:ℝ) < X

def subsets (N L : ℕ) (X : ℝ) :=
  (primes N X).powerset.filter fun s => s.prod id < L

def modulus (M : ℕ) (s : Finset ℕ) := M * s.prod id

def liftWeight (N M L : ℕ) (X : ℝ) (v : Finset ℕ → ℝ) (d : ℕ) :=
  if d ∈ (subsets N L X).image (modulus M) then v (d / M).primeFactors else 0

theorem factors {N L : ℕ} {X : ℝ} {s : Finset ℕ} (hs : s ∈ subsets N L X) :
    (s.prod id).primeFactors = s := by
  have hp : ∀ p ∈ s, p.Prime :=
    fun p h => (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) h)).2.1
  simpa only [id_eq] using Nat.primeFactors_prod hp

theorem marked_factors {N M L : ℕ} {X : ℝ} {s : Finset ℕ} (hM : 0 < M)
    (hs : s ∈ subsets N L X) : (modulus M s / M).primeFactors = s := by
  rw [modulus,Nat.mul_div_cancel_left _ hM, factors hs]

theorem lift_sum {N M L D : ℕ} {X : ℝ} (v : Finset ℕ → ℝ) (f : ℕ → ℝ)
    (hM : 0 < M) (hD : M*L ≤ D) :
    (∑ d ∈ range D, liftWeight N M L X v d * f d) =
      ∑ s ∈ subsets N L X, v s * f (modulus M s) := by
  have hi : Set.InjOn (modulus M) (↑(subsets N L X) : Set (Finset ℕ)) := by
    intro s hs t ht e
    rw [← marked_factors hM hs,← marked_factors hM ht,e]
  have hsub : (subsets N L X).image (modulus M) ⊆ range D := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (mem_filter.mp hs).2 hM).trans_le hD)
  rw [← sum_subset hsub (f := fun d => liftWeight N M L X v d * f d)
    (fun d _ hd => by simp [liftWeight,hd]), sum_image hi]
  apply sum_congr rfl
  intro s hs
  rw [liftWeight,ite_eq_left (mem_image_of_mem _ hs),marked_factors hM hs]

theorem lift_supported {N M L D r t : ℕ} {X : ℝ} {v : Finset ℕ → ℝ}
    (hv : ∀ s, |v s| ≤ 1) (hr : r ∈ large N M) (ht : t ∈ large N M) :
    Supported N D r t (liftWeight N M L X v) := by
  intro d _
  unfold liftWeight
  split
  · rename_i hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    have hm : 0 < M := Nat.pos_of_ne_zero ((Nat.mem_primeFactors.mp (mem_filter.mp hr).1).2.2)
    have hpos : modulus M s ≠ 0 := by
      apply (Nat.mul_pos hm _).ne'
      exact Finset.prod_pos fun p hp =>
        (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2.1.pos
    have hsub : large N M ⊆ large N (modulus M s) := by
      intro p hp
      obtain ⟨hf,hl⟩ := mem_filter.mp hp
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hf
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hpr,hdiv.trans (dvd_mul_right _ _),hpos⟩,hl⟩
    rw [ite_eq_left (And.intro (hsub hr) (hsub ht))]
    exact hv _
  · rw [abs_zero]
    split <;> norm_num

theorem lift_eval {N M L D n : ℕ} {X : ℝ} {v : Finset ℕ → ℝ}
    (hM : 0 < M) (hD : M*L ≤ D) (hn : 0 < n)
    (hc : ∀ p ∈ primes N X, Nat.Coprime M p)
    (hz : ∀ s : Finset ℕ, L ≤ s.prod id → v s = 0) :
    eval D n (liftWeight N M L X v) =
      if M ∣ n then ∑ s ∈ (primes N X ∩ n.primeFactors).powerset, v s else 0 := by
  have hm (s : Finset ℕ) (hs : s ⊆ primes N X) :
      modulus M s ∣ n ↔ M ∣ n ∧ s ⊆ n.primeFactors := by
    have hcop : M.Coprime (s.prod id) := Nat.coprime_prod_right_iff.mpr fun p hp => hc p (hs hp)
    constructor
    · intro h
      refine ⟨(dvd_mul_right M (s.prod id)).trans h,fun p hp => ?_⟩
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (hs hp)).2.1,
        (dvd_prod_of_mem id hp).trans ((dvd_mul_left _ M).trans h),hn.ne'⟩
    · rintro ⟨ha,hb⟩
      exact hcop.mul_dvd_of_dvd_of_dvd ha
        ((prod_dvd_prod_of_subset _ _ id hb).trans (Nat.prod_primeFactors_dvd n))
  have h := lift_sum (N := N) (X := X) v (fun d => if d ∣ n then 1 else 0) hM hD
  simp only [mul_ite,mul_one,mul_zero] at h
  unfold eval
  rw [h]
  unfold subsets
  rw [sum_filter]
  calc
    _ = ∑ s ∈ (primes N X).powerset, if M ∣ n ∧ s ⊆ n.primeFactors then v s else 0 := by
      apply sum_congr rfl
      intro s hs
      simp only [hm s (mem_powerset.mp hs)]
      by_cases hl : s.prod id < L
      · simp only [hl,ite_true]
      · simp [hl,hz s (le_of_not_gt hl)]
    _ = _ := by
      by_cases hmn : M ∣ n
      · simp only [hmn,true_and,ite_true,← sum_filter]
        congr 1
        ext s
        simp only [mem_filter,mem_powerset,subset_inter_iff]
      · simp [hmn]

end
end SignedDebit
