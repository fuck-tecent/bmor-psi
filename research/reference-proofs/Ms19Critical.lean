import Mathlib

/- Quadratic critical parameters, paper 19, §8.2.
   https://github.com/OurGoldbachProofs/anon-manuscript/blob/66d7489e5d813a3902999a437c9fa6b7950aa173/19-full-1d-morton-silverman-and-dynamical-lang/paper/main.tex#L1198-L1207
   F k = f_c^[k+1](0). Alternate proof of simplicity before divisor inversion. -/
namespace Ms19Critical
open Polynomial

noncomputable section

def F : ℕ → ℤ[X]
  | 0 => X
  | k+1 => F k ^ 2 + X

theorem size (k : ℕ) : (F k).Monic ∧ (F k).natDegree = 2^k := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    have lt : (X : ℤ[X]).natDegree < (F k ^ 2).natDegree := by
      rw [natDegree_X, natDegree_pow, ih.2]
      have : 0 < 2^k := by positivity
      omega
    rw [F]
    refine ⟨(ih.1.pow 2).add_of_left (degree_lt_degree lt), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt lt, natDegree_pow, ih.2, pow_succ, mul_comm]

private lemma half : ¬ IsIntegral ℤ (1/2 : ℂ) := by
  intro h
  have hh : IsIntegral ℤ ((1/2 : ℚ) : ℂ) := by push_cast; exact h
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp hh)
  have e : (z : ℚ) * 2 = 1 := by
    change (z : ℚ) = _ at hz
    rw [hz]
    norm_num
  have : z * 2 = 1 := by exact_mod_cast e
  omega

private lemma form (c : ℂ) (hc : IsIntegral ℤ c) (k : ℕ) :
    ∃ a u : ℂ, IsIntegral ℤ a ∧ IsIntegral ℤ u ∧
    aeval c (F k) = a^2+c ∧
    aeval c (derivative (F k)) = 1+2*a*(1+2*u) := by
  induction k with
  | zero => exact ⟨0,0,isIntegral_zero,isIntegral_zero,by simp [F],by simp [F]⟩
  | succ k ih =>
    obtain ⟨a,u,ha,hu,hx,hy⟩ := ih
    have two : IsIntegral ℤ (2 : ℂ) := by
      simpa [one_add_one_eq_two] using (isIntegral_one (R := ℤ) (B := ℂ)).add isIntegral_one
    refine ⟨a^2+c,a*(1+2*u),(ha.pow 2).add hc,ha.mul (isIntegral_one.add (two.mul hu)),?_,?_⟩
    · simp only [F, map_add, map_pow, aeval_X, hx]
    · have htwo : aeval c (2 : ℤ[X]) = (2 : ℂ) := by
        rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
      simp [F, derivative_pow, hx, hy, htwo]
      ring

theorem simple (k n : ℕ) (hn : 0 < n) (c : ℂ)
    (h : aeval c (F (k+n) + F k) = 0) :
    aeval c (derivative (F (k+n) + F k)) ≠ 0 := by
  have lt : (F k).natDegree < (F (k+n)).natDegree := by
    rw [(size k).2, (size (k+n)).2]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  have hc : IsIntegral ℤ c := ⟨_, (size (k+n)).1.add_of_left (degree_lt_degree lt), h⟩
  obtain ⟨a,u,ha,hu,ax,ay⟩ := form c hc (k+n)
  obtain ⟨b,v,hb,hv,bx,by'⟩ := form c hc k
  intro d
  rw [map_add,ax,bx] at h
  rw [map_add,map_add,ay,by'] at d
  let w := a*u+b*v
  have hw : IsIntegral ℤ w := (ha.mul hu).add (hb.mul hv)
  have eq : 1/2 = a*b-c-(w+w)-(w^2+w^2) := by
    dsimp [w]
    linear_combination h / 2 + (1+2*(a*u+b*v)-a-b) * d / 4
  apply half
  rw [eq]
  exact (((ha.mul hb).sub hc).sub (hw.add hw)).sub ((hw.pow 2).add (hw.pow 2))

theorem value (k : ℕ) (c : ℂ) :
    aeval c (F k) = (fun z : ℂ => z^2+c)^[k+1] 0 := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    rw [F, map_add, map_pow, aeval_X, ih, Function.iterate_succ_apply' _ (k+1)]

theorem degree_sum (k n : ℕ) (hn : 0 < n) :
    (F (k+n) + F k).natDegree = 2^(k+n) := by
  have lt : (F k).natDegree < (F (k+n)).natDegree := by
    rw [(size k).2, (size (k+n)).2]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  rw [natDegree_add_eq_left_of_natDegree_lt lt, (size (k+n)).2]

open Function
open scoped Classical

def f (c z : ℂ) := z^2+c
def period (k : ℕ) (c : ℂ) := minimalPeriod (f c) (-aeval c (F k))
def H (k n : ℕ) := (F (k+n)+F k).map (algebraMap ℤ ℂ)
def parameters (k n : ℕ) := (H k n).roots.toFinset
def exactSet (k n : ℕ) := (parameters k n).filter fun c => period k c = n

theorem degreeH (k n : ℕ) (hn : 0 < n) : (H k n).natDegree = 2^(k+n) := by
  rw [H, natDegree_map_eq_of_injective (by exact Int.cast_injective), degree_sum k n hn]

theorem separableH (k n : ℕ) (hn : 0 < n) : (H k n).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro c
  simp only [H, coe_aeval_eq_eval, derivative_map, eval_map]
  exact or_iff_not_imp_left.mpr fun h => simple k n hn c (not_not.mp h)

theorem cardParameters (k n : ℕ) (hn : 0 < n) :
    (parameters k n).card = 2^(k+n) := by
  rw [parameters, Multiset.toFinset_card_of_nodup (nodup_roots (separableH k n hn)),
      IsAlgClosed.card_roots_eq_natDegree, degreeH k n hn]

theorem memParameters (k n : ℕ) (hn : 0 < n) (c : ℂ) :
    c ∈ parameters k n ↔ period k c ∣ n := by
  have ne : H k n ≠ 0 := by
    intro h
    have hh := degreeH k n hn
    rw [h,natDegree_zero] at hh
    exact (by positivity : 0 < (2:ℕ)^(k+n)).ne hh
  rw [parameters, Multiset.mem_toFinset, mem_roots ne, IsRoot.def, H, eval_map]
  change aeval c (F (k+n)+F k) = 0 ↔ _
  rw [map_add, period, ← isPeriodicPt_iff_minimalPeriod_dvd, value, value]
  change _ ↔ (f c)^[n] (-((f c)^[k+1] 0)) = -((f c)^[k+1] 0)
  rw [show k+n+1 = n+(k+1) by omega, iterate_add_apply, add_eq_zero_iff_eq_neg]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_apply, iterate_succ_apply (f c) m (-_)]
  simp [f]
  rfl

theorem memExact (k n : ℕ) (hn : 0 < n) (c : ℂ) :
    c ∈ exactSet k n ↔ period k c = n := by
  rw [exactSet, Finset.mem_filter, memParameters k n hn]
  exact and_iff_right_of_imp fun h => h ▸ dvd_refl _

theorem count (k n : ℕ) (hn : 0 < n) :
    ((exactSet k n).card : ℤ) =
      ∑ j ∈ n.divisors, ArithmeticFunction.moebius (n/j) * (2 : ℤ) ^ (k+j) := by
  have total : ∀ m > 0, ∑ j ∈ Nat.divisors m, ((exactSet k j).card : ℤ) = 2^(k+m) := by
    intro m hm
    have maps : Set.MapsTo (period k) (parameters k m : Set ℂ) (m.divisors : Set ℕ) :=
      fun c hc => Nat.mem_divisors.mpr ⟨(memParameters k m hm c).mp hc,hm.ne'⟩
    have eq : ∑ j ∈ m.divisors, (exactSet k j).card = 2^(k+m) := by
      rw [← cardParameters k m hm, Finset.card_eq_sum_card_fiberwise maps]
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      ext c
      rw [memExact k j (Nat.pos_of_mem_divisors hj),Finset.mem_filter,memParameters k m hm]
      exact (and_iff_right_of_imp fun e => e.symm ▸ (Nat.mem_divisors.mp hj).1).symm
    exact_mod_cast eq
  have inv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp total n hn
  simp only [Int.cast_id] at inv
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (ArithmeticFunction.moebius i : ℤ) * 2 ^ (k+j))] at inv
  exact inv.symm

/-- At level m = k+2 these are the critical parameters of exact period n
    for the signed predecessor. This does not assert that 0 has exact tail m. -/
theorem critical_count (k n : ℕ) (hn : 0 < n) :
    ∃ A : Finset ℂ, (∀ a : ℂ,
      (a ∈ A ↔ Function.minimalPeriod (fun z : ℂ => z^2+a)
        (-((fun z : ℂ => z^2+a)^[k+1] 0)) = n)) ∧
      (A.card : ℤ) = ∑ j ∈ n.divisors, ArithmeticFunction.moebius (n/j) * (2 : ℤ)^(k+j) ∧
      ∀ a ∈ A, aeval a (F (k+n) + F k) = 0 ∧
        aeval a (derivative (F (k+n) + F k)) ≠ 0 ∧
        ∀ j : ℕ, 0 < j → j < n → aeval a (F (k+j) + F k) ≠ 0 := by
  refine ⟨exactSet k n, ?_, count k n hn, ?_⟩
  · intro a
    rw [memExact k n hn, period, value]
    rfl
  intro a ha
  have aux (j : ℕ) (hj : 0 < j) :
      aeval a (F (k+j) + F k) = 0 ↔ n ∣ j := by
    have hne : H k j ≠ 0 := fun h => by
      have hd := degreeH k j hj
      rw [h, natDegree_zero] at hd
      exact (by positivity : 0 < (2:ℕ)^(k+j)).ne hd
    have he := memParameters k j hj a
    rw [(memExact k n hn a).mp ha, parameters, Multiset.mem_toFinset, mem_roots hne,
        IsRoot.def, H, eval_map] at he
    exact he
  have hz := (aux n hn).mpr (dvd_refl _)
  exact ⟨hz, simple k n hn a hz, fun j hj lt h => (Nat.not_le_of_lt lt)
    (Nat.le_of_dvd hj ((aux j hj).mp h))⟩

#print axioms value
#print axioms degree_sum
#print axioms simple
#print axioms critical_count
end
end Ms19Critical
