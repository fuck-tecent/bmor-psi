import Mathlib
open Polynomial
namespace CuspPair

lemma topSplit (x : ℤ) (hx : 100 ≤ x) : ∃ a : ℤ, 0 < a ∧ a < x ∧ a ∣ 16 ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ x-a ∧ ¬ 5 ∣ x-a := by
  by_cases h : 3 ∣ x-2
  · by_cases k : 5 ∣ x-4
    · exact ⟨16, by omega, by omega, dvd_refl _, by decide, by omega, by omega⟩
    · exact ⟨4, by omega, by omega, by decide, by decide, by omega, k⟩
  · by_cases k : 5 ∣ x-2
    · exact ⟨8, by omega, by omega, by decide, by decide, by omega, by omega⟩
    · exact ⟨2, by omega, by omega, by decide, by decide, h, k⟩

lemma secondSplit (x : ℤ) (hx : 100 ≤ x) : ∃ b : ℤ, 0 < b ∧ b < x ∧ b ∣ 75 ∧ 5 ∣ b ∧ 3 ∣ x-b := by
  by_cases h : 3 ∣ x-5
  · exact ⟨5, by omega, by omega, by decide, by decide, h⟩
  by_cases k : 3 ∣ x-25
  · exact ⟨25, by omega, by omega, by decide, by decide, k⟩
  exact ⟨15, by omega, by omega, by decide, by decide, by omega⟩

lemma baseSplit (x : ℤ) (hx : 300 ≤ x) : ∃ a : ℤ, 0 < a ∧ a < x ∧ 3 ∣ a ∧ ¬ 9 ∣ a ∧ 5 ∣ x-a ∧ ¬ 25 ∣ x-a := by
  refine ⟨3 + 9 * ((14 * (x-8)) % 25), ?_⟩
  omega

lemma midSplit (x : ℤ) : ∃ a : ℤ, 0 < a ∧ a < 100 ∧ 3 ∣ a ∧ ¬ 2 ∣ a ∧ 5 ∣ x-a := by
  refine ⟨3 + 6 * ((x-3) % 5), ?_⟩
  omega

lemma prim (p : ℤ[X]) (m : ℤ) (i j : ℕ) (hi : p.coeff i ∣ m)
    (hj : IsCoprime m (p.coeff j)) : p.IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  exact hj.isUnit_of_dvd' ((hr i).trans hi) (hr j)

lemma eis (p : ℤ[X]) (n : ℕ) (q : ℤ) (hq : Prime q) (hn : 4 ≤ n)
    (hd : p.natDegree = n) (ht : ¬ q ∣ p.coeff n)
    (hl : ∀ i, i < n → q ∣ p.coeff i) (hc : ¬ q^2 ∣ p.coeff 0)
    (hp : p.IsPrimitive) : Irreducible p := by
  have hz : p ≠ 0 := by intro e; simp [e] at hd; omega
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hq.ne_zero).mpr hq)
  · simpa [Ideal.mem_span_singleton, leadingCoeff, hd] using ht
  · intro i hi
    rw [degree_eq_natDegree hz, hd] at hi
    exact Ideal.mem_span_singleton.mpr (hl i (by exact_mod_cast hi))
  · exact natDegree_pos_iff_degree_pos.mp (by omega)
  · rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  · exact hp

lemma cusp (p : ℤ[X]) (hp : Irreducible p) (hc : p.coeff 1 = 0) :
    p.coeff 1 = 0 ∧ ¬ (p = 1 ∨ p = -1) ∧
    ∀ a b : ℤ[X], a.coeff 1 = 0 → b.coeff 1 = 0 → p = a*b →
      ((a = 1 ∨ a = -1) ∨ (b = 1 ∨ b = -1)) := by
  have unit : ∀ a : ℤ[X], IsUnit a → a = 1 ∨ a = -1 := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := Polynomial.isUnit_iff.mp ha
    rcases Int.isUnit_iff.mp hr with rfl | rfl <;> simp
  refine ⟨hc, ?_, fun a b _ _ e => (hp.isUnit_or_isUnit e).imp (unit a) (unit b)⟩
  rintro (rfl | rfl) <;> apply hp.not_isUnit <;> simp

end CuspPair
open CuspPair

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.AntoPolyCuspidalCubicPoscoeffConjecture : (by
  classical
  exact
    let inCusp : Polynomial ℤ → Prop := fun f => f.coeff 1 = 0
    let isUnitCusp : Polynomial ℤ → Prop := fun u => u = 1 ∨ u = -1
    let isIrredCusp : Polynomial ℤ → Prop := fun g =>
      inCusp g ∧ ¬ isUnitCusp g ∧
      ∀ a b : Polynomial ℤ, inCusp a → inCusp b → g = a * b → (isUnitCusp a ∨ isUnitCusp b)
    ∀ n : ℕ, 4 ≤ n → ∃ H₀ : ℕ, ∀ f : Polynomial ℤ,
      inCusp f → f.natDegree = n →
      (H₀ : ℤ) ≤ f.coeff 0 → (∀ k : ℕ, 2 ≤ k → k ≤ n → (H₀ : ℤ) ≤ f.coeff k) →
      ∃ g h : Polynomial ℤ,
        isIrredCusp g ∧ isIrredCusp h ∧ g.natDegree = n ∧ h.natDegree = n ∧
        0 < g.coeff 0 ∧ 0 < h.coeff 0 ∧
        (∀ k : ℕ, 2 ≤ k → k ≤ n → 0 < g.coeff k ∧ 0 < h.coeff k) ∧ g + h = f) := by
  classical
  dsimp only
  intro n hn
  refine ⟨300, ?_⟩
  intro f hf fd f0 fk
  norm_num at f0 fk
  obtain ⟨t,tp,tl,td,t3,u3,u5⟩ := topSplit (f.coeff n) (by have := fk n (by omega) le_rfl; omega)
  obtain ⟨b,bp,bl,bd,b5,b3⟩ := secondSplit (f.coeff 2) (by have := fk 2 le_rfl (by omega); omega)
  obtain ⟨c,cp,cl,c3,c9,c5,c25⟩ := baseSplit (f.coeff 0) f0
  choose m hm using fun i => midSplit (f.coeff i)
  let a := fun i : ℕ => if i = n then t else if i = 0 then c else if i = 1 then 0
    else if i = 2 then f.coeff 2 - b else m i
  let g : ℤ[X] := ∑ i ∈ Finset.range (n+1), monomial i (a i)
  let h := f - g
  have gc (i : ℕ) : g.coeff i = if i ≤ n then a i else 0 := by
    simp [g, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Nat.lt_succ_iff]
  have hc (i : ℕ) : h.coeff i = f.coeff i - g.coeff i := coeff_sub _ _ _
  have gt : g.coeff n = t := by simp [gc,a]
  have ht : h.coeff n = f.coeff n - t := by rw [hc,gt]
  have g0 : g.coeff 0 = c := by simp [gc,a,show 0 ≠ n by omega]
  have h0 : h.coeff 0 = f.coeff 0 - c := by rw [hc,g0]
  have g1 : g.coeff 1 = 0 := by simp [gc,a,show 1 ≠ n by omega,show 1 ≤ n by omega]
  have h1 : h.coeff 1 = 0 := by rw [hc,g1,hf,sub_zero]
  have g2 : g.coeff 2 = f.coeff 2 - b := by simp [gc,a,show 2 ≠ n by omega,show 2 ≤ n by omega]
  have h2 : h.coeff 2 = b := by rw [hc,g2]; ring
  have gm (i : ℕ) (hi : 3 ≤ i) (hin : i < n) : g.coeff i = m i := by
    simp [gc,a,hin.le,hin.ne,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
  have gd : g.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by rw [gc, if_neg (by omega)])) (by omega)
  have hd : h.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le f g).trans (by simp [fd,gd])) (by omega)
  have p2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have p3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have p5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have gi : Irreducible g := by
    apply eis g n 3 p3 hn gd (gt.symm ▸ t3 : ¬ 3 ∣ g.coeff n)
    · intro i hi
      by_cases k : 3 ≤ i
      · rw [gm i k hi]
        exact (hm i).2.2.1
      interval_cases i
      · rwa [g0]
      · rw [g1]; exact dvd_zero _
      · rwa [g2]
    · rw [g0]; exact c9
    · apply prim g 16 n 3 (by rwa [gt])
      rw [gm 3 le_rfl (by omega)]
      exact IsCoprime.pow_left (m := 4) (p2.coprime_iff_not_dvd.mpr (hm 3).2.2.2.1)
  have hi : Irreducible h := by
    apply eis h n 5 p5 hn hd (by rwa [ht])
    · intro i il
      by_cases k : 3 ≤ i
      · rw [hc,gm i k il]
        exact (hm i).2.2.2.2
      interval_cases i
      · rwa [h0]
      · rw [h1]; exact dvd_zero _
      · rwa [h2]
    · rw [h0]; exact c25
    · apply prim h 75 2 n (by rwa [h2])
      rw [ht]
      exact (p3.coprime_iff_not_dvd.mpr u3).mul_left
        (IsCoprime.pow_left (m := 2) (p5.coprime_iff_not_dvd.mpr u5))
  refine ⟨g,h,cusp g gi g1,cusp h hi h1,gd,hd,by omega,by omega,?_,by simp [h]⟩
  intro i il iu
  rw [hc]
  by_cases e : i = n
  · subst i; omega
  by_cases e2 : i = 2
  · subst i; omega
  rw [gm i (by omega) (by omega)]
  have := fk i il iu
  have := hm i
  omega

