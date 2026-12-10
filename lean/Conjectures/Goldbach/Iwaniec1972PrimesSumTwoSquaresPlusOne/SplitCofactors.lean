import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Reciprocals
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Selberg

open Finset Real IwaniecShift.Selberg.CentralSelberg

namespace IwaniecShift

private noncomputable def cofactorMass (n : ℕ) : ℝ := singular n / n

theorem singular_mul {m n : ℕ} (h : m.Coprime n) :
    singular (m*n) = singular m * singular n := by
  rw [singular,singular,singular,h.primeFactors_mul,filter_union,prod_union]
  apply Finset.disjoint_filter_filter
  exact h.disjoint_primeFactors

private lemma mass_prime_power (p : ℕ) (j : ℕ) :
    cofactorMass (p^(j+1)) = singular p * (1/(p:ℝ))^(j+1) := by
  simp [cofactorMass, singular,Nat.primeFactors_pow_succ, div_eq_mul_inv]

private lemma localMass {p : ℕ} (hp : p.Prime) :
    HasSum (fun j : ℕ => cofactorMass (p^j)) (1 + singular p/((p:ℝ)-1)) := by
  have hp' : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hgeo := hasSum_geometric_of_lt_one (by positivity : 0 ≤ 1/(p:ℝ))
    ((div_lt_one (by positivity)).mpr hp')
  have htail := (hgeo.mul_left (singular p * (1/(p:ℝ))))
  rw [← hasSum_nat_add_iff' 1]
  have h0 : cofactorMass 1 = 1 := by simp [cofactorMass,singular]
  simp only [sum_range_one,pow_zero,h0]
  convert htail using 1
  · ext j; rw [mass_prime_power p,pow_succ]; ring
  · field_simp; ring

/-- The singular series in the affine upper sieve, summed over the permitted
cofactors, has square-root logarithmic growth. -/
theorem split_cofactor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ k ∈ (Icc 1 X).filter (fun k => ∀ p ∈ k.primeFactors, p % 4 = 1), singular k / k)
        ≤ C * Real.sqrt (Real.log X) := by
  obtain ⟨K,hK,hM⟩ := mertens_reciprocal_mod_four (a := 1) (Or.inl rfl)
  let R := ∑' p : ℕ, 1/(p:ℝ)^2
  let B := K/Real.log 2 - Real.log (Real.log 2)/2 + 6*R
  refine ⟨Real.exp B, Real.exp_pos _, ?_⟩
  intro X hX
  let S := (Ioc 2 X).filter (fun p => p.Prime ∧ p % 4 = 1)
  let T := (Icc 1 X).filter (fun k => ∀ p ∈ k.primeFactors, p % 4 = 1)
  have hP {p : ℕ} (hp : p ∈ S) : p.Prime ∧ 2 < p :=
    ⟨(mem_filter.mp hp).2.1,(mem_Ioc.mp (mem_filter.mp hp).1).1⟩
  have hT (k : ℕ) (hk : k ∈ T) : k ∈ Nat.factoredNumbers S := by
    obtain ⟨hkI,hkf⟩ := mem_filter.mp hk
    obtain ⟨hk1,hkX⟩ := mem_Icc.mp hkI
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
    intro p hp
    have hp1 := hkf p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h2 := hpp.two_le
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(Nat.le_of_dvd hk1 (Nat.dvd_of_mem_primeFactors hp)).trans hkX⟩,hpp,hp1⟩
  have hnon (k : ℕ) : 0 ≤ cofactorMass k := div_nonneg (zero_le_one.trans (singular_one_le k)) (Nat.cast_nonneg _)
  obtain ⟨_,hEuler⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := cofactorMass) (by simp [cofactorMass,singular])
    (fun {m n} h => by simp [cofactorMass,singular_mul h,div_mul_div_comm])
    (fun {p} hp => by simpa only [Real.norm_of_nonneg (hnon _)] using (localMass hp).summable) S
  have hupper : (∑ k ∈ T, cofactorMass k) ≤ ∏ p ∈ S, (1+1/((p:ℝ)-2)) := by
    calc
      _ = ∑ k ∈ T.subtype (fun k => k ∈ Nat.factoredNumbers S), cofactorMass k :=
        (sum_subtype_of_mem cofactorMass hT).symm
      _ ≤ _ := hEuler.summable.sum_le_tsum _ (fun k _ => hnon k)
      _ = _ := by
        rw [hEuler.tsum_eq,filter_eq_self.mpr (fun p hp => (hP hp).1)]
        apply prod_congr rfl
        intro p hp
        obtain ⟨hpp,hp2⟩ := hP hp
        rw [(localMass hpp).tsum_eq]
        rw [singular,hpp.primeFactors,filter_eq_self.mpr (fun x hx => (mem_singleton.mp hx) ▸ hp2),prod_singleton]
        have hp2' : (2:ℝ)<p := by exact_mod_cast hp2
        have hg : (1 + 1/((p:ℝ)-2)) / ((p:ℝ)-1) = 1/((p:ℝ)-2) := by
          apply (div_eq_iff (by linarith : (p:ℝ)-1 ≠ 0)).mpr
          field_simp [show (p:ℝ)-2 ≠ 0 by linarith]
          ring
        rw [hg]
  have hpr (p : ℕ) (hp : p ∈ S) : 1/((p:ℝ)-2) ≤ 1/p + 6/(p:ℝ)^2 := by
    have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (hP hp).2
    have hp0 : (0:ℝ) < p := by linarith
    field_simp [show (0:ℝ)<(p:ℝ)-2 by linarith]; nlinarith
  have hr : Summable (fun p : ℕ => 1/(p:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have hsq : (∑ p ∈ S, 1/(p:ℝ)^2) ≤ R := hr.sum_le_tsum _ (fun _ _ => by positivity)
  have hm := (abs_le.mp (hM 2 X (by decide) hX)).2
  change (∑ p ∈ S, 1/(p:ℝ)) - _ ≤ _ at hm
  have hsum : (∑ p ∈ S, 1/((p:ℝ)-2)) ≤ B + Real.log (Real.log X)/2 := by
    have h1 := sum_le_sum hpr
    dsimp only [B]
    simp only [sum_add_distrib,div_eq_mul_inv, ← mul_sum] at h1
    simp only [div_eq_mul_inv,one_mul] at hsq hm ⊢
    push_cast at hm; linarith only [h1,hm,hsq]
  refine hupper.trans ?_
  calc
    _ ≤ ∏ p ∈ S, Real.exp (1/((p:ℝ)-2)) := by
      apply prod_le_prod₀
      · intro p hp; have hh : (2:ℝ)<p := by exact_mod_cast (hP hp).2
        positivity
      · intro p _; linarith only [Real.add_one_le_exp (1/((p:ℝ)-2))]
    _ = Real.exp (∑ p ∈ S, 1/((p:ℝ)-2)) := (Real.exp_sum ..).symm
    _ ≤ Real.exp (B + Real.log (Real.log X)/2) := Real.exp_le_exp.mpr hsum
    _ = _ := by
      rw [Real.exp_add, Real.exp_half, Real.exp_log (Real.log_pos (by exact_mod_cast (show 1<X by omega)))]

end IwaniecShift
