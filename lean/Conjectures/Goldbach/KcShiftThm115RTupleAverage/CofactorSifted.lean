import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SelbergResidues

open Finset

namespace KcShiftTuple

/-- Each prime tuple of large forms belongs to the sifted set on the enclosing interval. -/
theorem cofactor_sifted {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    {Q z : ℝ} (hQ : 0 ≤ Q) (hN : (N.natAbs : ℝ) ≤ Q/2) (hz : z ≤ Q/2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) :
    ((Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter fun q : ℕ => q.Prime ∧ ∀ i, Nat.Prime (((a i : ℤ)*q+N).toNat)) ⊆
    ((Ico 0 (0+(⌊2*Q⌋₊+1))).filter fun q : ℕ => ∀ p ∈ P, ¬p ∣ (sieveValue N a (q : ℤ)).natAbs) := by
  intro q hq
  obtain ⟨hI,hq',hf⟩ := mem_filter.mp hq
  obtain ⟨hq₁,hq₂⟩ := mem_Ioc.mp hI
  have hqR : Q < (q : ℝ) := (Nat.floor_lt hQ).mp hq₁
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩,?_⟩
  intro p hp hdiv
  obtain ⟨hpp,hpz⟩ := hP p hp
  have hpq : p < q := by exact_mod_cast (by linarith : (p:ℝ) < q)
  simp only [sieveValue,Int.natAbs_mul,Int.natAbs_prod,Int.natAbs_natCast,Int.cast_id] at hdiv
  rcases hpp.dvd_mul.mp hdiv with h | h
  · exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hpp hq').mp h)
  · obtain ⟨i,_,hh⟩ := (hpp.prime.dvd_finsetProd_iff _).mp h
    have hpN : p + N.natAbs < q := by exact_mod_cast (by push_cast; linarith : ((p + N.natAbs : ℕ) : ℝ) < q)
    have ha' : (1 : ℤ) ≤ a i := by exact_mod_cast ha i
    have hN' : -(N.natAbs : ℤ) ≤ N := by omega
    have hv : (p : ℤ) < (a i : ℤ)*q+N := by
      have h' : (p : ℤ) + N.natAbs < q := by exact_mod_cast hpN
      nlinarith [mul_le_mul_of_nonneg_right ha' (Int.natCast_nonneg q)]
    have heq : ((a i : ℤ)*q+N).natAbs = ((a i : ℤ)*q+N).toNat := by omega
    rw [heq] at hh
    have := (Nat.prime_dvd_prime_iff_eq hpp (hf i)).mp hh
    omega

end KcShiftTuple
