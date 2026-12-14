import Conjectures.Goldbach.BwSphereMeanSquare.Prime.EnergyRam
namespace Sphere
open Finset GoldbachDensity ArithmeticFunction Complex AddCircle MeasureTheory GoldbachDensityCircle
open scoped Topology Interval
noncomputable section

private noncomputable def arithmeticAmplitude (q : ℕ) : ℂ :=
  ((moebius q : ℤ):ℂ)/(q.totient:ℂ)

private noncomputable def ramanujanMass (n q : ℕ) : ℂ :=
  arithmeticAmplitude q ^ 2 *
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a

private theorem totient_primeSupport {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    (modulusOf S).totient = ∏ p∈S,(p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | insert p S hp ih =>
    have hP := hS p (mem_insert_self ..)
    have hS' q hq := hS q (mem_insert_of_mem hq)
    change (∏ q ∈ insert p S,q).totient = _
    rw [prod_insert hp,prod_insert hp,Nat.totient_mul,Nat.totient_prime hP,← ih hS']
    · rfl
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))

private theorem ramanujanMass_support (n : ℕ) {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    ramanujanMass n (modulusOf S) = (localProduct n S : ℂ) := by
  let q := modulusOf S
  have hF : q.primeFactors = S := Nat.primeFactors_prod hS
  have hsquare : Squarefree q := by
    have hh := Nat.squarefree_prod_primeFactors q
    rw [hF] at hh
    exact hh
  have hμ : (((moebius q:ℤ):ℂ))^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree hsquare
  have hφ : (q.totient:ℂ) = ∏ p∈S, ((p:ℂ)-1) := by
    rw [show q.totient = ∏ p∈S,(p-1) from totient_primeSupport hS,Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (hS p hp).one_le,Nat.cast_one]
  have hR : (∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a) =
      ∏ p∈S, ((if p∣n then (p:ℂ) else 0)-1) := squarefree_ramanujan_sum S hS n
  change arithmeticAmplitude q ^ 2 * _ = _
  rw [arithmeticAmplitude,div_pow,hμ,hR,hφ,← Finset.prod_pow]
  unfold localProduct
  push_cast
  rw [one_div_mul_eq_div,← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases h : p∣n
  · simp [localTerm,h,field]
  · simp [localTerm,h]

private theorem ramanujanMass_nonSquarefree (n : ℕ) {q : ℕ} (h : ¬Squarefree q) :
    ramanujanMass n q = 0 := by
  simp [ramanujanMass,arithmeticAmplitude,moebius_eq_zero_of_not_squarefree h]

private theorem sum_moduli_by_support (n P : ℕ) (I : ℕ → ℂ) :
    (∑ q ∈ Icc 1 P, ramanujanMass n q * I q) =
      ∑ s ∈ (primesThrough P).powerset, if modulusOf s ≤ P then
        (localProduct n s : ℂ)*I (modulusOf s) else 0 := by
  classical
  let T := (Icc 1 P).filter Squarefree
  let U := ((primesThrough P).powerset).filter (fun s => modulusOf s ≤ P)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p∈s,Nat.Prime p :=
    fun p hp => (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hi,hsq⟩ := mem_filter.mp h
      obtain ⟨hql,hqu⟩ := mem_Icc.mp hi
      have he : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
      refine mem_image.mpr ⟨q.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr ?_,by rwa [he]⟩,he⟩
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
        (Nat.mem_primeFactors.mp hp).1⟩
    · intro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (modulusOf s)
      rw [hF hs] at hsqp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prod_pos (fun p hp => (hprime hs p hp).pos),
        (mem_filter.mp hs).2⟩,hsqp⟩
  have hinj : Set.InjOn modulusOf (U:Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))
  calc
    _ = ∑ q ∈ T, ramanujanMass n q * I q := by
      symm
      apply sum_subset (filter_subset ..)
      intro q hq hnq
      have hs : ¬Squarefree q := fun h => hnq (mem_filter.mpr ⟨hq,h⟩)
      simp [ramanujanMass_nonSquarefree n hs]
    _ = ∑ s ∈ U, ramanujanMass n (modulusOf s) * I (modulusOf s) := by
      rw [heq,sum_image hinj]
    _ = ∑ s ∈ U, (localProduct n s:ℂ)*I (modulusOf s) :=
      sum_congr rfl (fun s hs => by rw [ramanujanMass_support n (hprime hs)])
    _ = _ := sum_filter ..
open SpBWA
theorem ram_sum (m P : ℕ) :
    (∑ q ∈ Icc 1 P, ((c q ^ 2 : ℝ):ℂ) * EnergyRam.ram m q) =
      (truncatedSingular m P:ℂ) := by
  have h := sum_moduli_by_support m P (fun _ => 1)
  simp only [mul_one] at h
  rw [truncatedSingular,Complex.ofReal_sum]
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero]
  rw [← h]
  apply sum_congr rfl
  intro q hq
  rw [EnergyRam.ramNat _ _ (mem_Icc.mp hq).1]
  unfold c ramanujanMass arithmeticAmplitude
  push_cast
  rfl
end
end Sphere
