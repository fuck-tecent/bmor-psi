import Mathlib

theorem Conjectures.Goldbach.LinnikSingleShiftPairwiseOddRamification : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    ∀ (u P : ℕ) (E : Finset ℕ), Odd u → 0 < P →
      (∀ k ∈ E, 1 ≤ k ∧ 2^k < u) →
      (∀ i ∈ E, ∀ j ∈ E, i < j → j-i ∣ P) →
      ((∀ i ∈ E, ∀ j ∈ E, i ≠ j → Nat.gcd (u-2^i) (u-2^j) ∣ 2^P-1) ∧
        (2^P-1 ∣ u → rad (∏ k ∈ E, (u-2^k)) = ∏ k ∈ E, rad (u-2^k)))) := by
  classical
  intro rad u P E hu _ hE hP
  have dcop (i j : ℕ) (hi : i ∈ E) :
      (Nat.gcd (u-2^i) (u-2^j)).Coprime 2 := by
    have di := Nat.gcd_dvd_left (u-2^i) (u-2^j)
    obtain ⟨lo,less⟩ := hE i hi
    have d2 : 2 ∣ (2:ℕ)^i := dvd_pow_self 2 (by omega)
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro de
    have even := de.trans di
    obtain ⟨v,hv⟩ := hu
    omega
  have ordered (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) (ij : i<j) :
      Nat.gcd (u-2^i) (u-2^j) ∣ 2^P-1 := by
    let d := Nat.gcd (u-2^i) (u-2^j)
    have di : d ∣ u-2^i := Nat.gcd_dvd_left _ _
    have dj : d ∣ u-2^j := Nat.gcd_dvd_right _ _
    have qi := (hE i hi).2
    have qj := (hE j hj).2
    have ijp : (2:ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) ij.le
    have e : (u-2^i)-(u-2^j)=2^j-2^i := by omega
    have delta := Nat.dvd_sub di dj
    rw [e] at delta
    have poweq : (2:ℕ)^j=2^i*2^(j-i) := by rw [←pow_add,show i+(j-i)=j by omega]
    have s : 2^j-2^i=2^i*(2^(j-i)-1) := by rw [Nat.mul_sub_left_distrib,Nat.mul_one,←poweq]
    rw [s] at delta
    have dclean := ((dcop i j hi).pow_right i).dvd_of_dvd_mul_left delta
    exact dclean.trans ((Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1<(2:ℕ))).mpr (hP i hi j hj ij))
  have allpairs (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) (ne : i ≠ j) :
      Nat.gcd (u-2^i) (u-2^j) ∣ 2^P-1 := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ordered i hi j hj h
    · rw [Nat.gcd_comm]; exact ordered j hj i hi h
  refine ⟨allpairs,?_⟩
  intro hU
  have cops (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) (ne : i ≠ j) :
      (u-2^i).Coprime (u-2^j) := by
    let d := Nat.gcd (u-2^i) (u-2^j)
    have du : d ∣ u := (allpairs i hi j hj ne).trans hU
    have dx : d ∣ u-2^i := Nat.gcd_dvd_left _ _
    have di := Nat.dvd_sub du dx
    have hiu := (hE i hi).2
    rw [Nat.sub_sub_self hiu.le] at di
    have gcd1 : d.gcd (2^i)=1 := (dcop i j hi).pow_right i
    have divides : d ∣ 1 := gcd1 ▸ Nat.dvd_gcd (dvd_refl d) di
    exact Nat.dvd_one.mp divides
  have rr := UniqueFactorizationMonoid.radical_prod (f := fun k : ℕ => u-2^k) E
    (fun i hi j hj ne => Nat.coprime_iff_isRelPrime.mp (cops i hi j hj ne))
  simpa only [Nat.radical_eq_prod_primeFactors,rad] using rr
