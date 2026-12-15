import Mathlib

theorem Conjectures.Goldbach.Wave15Energy : (by
  classical
  exact
    ∀ (m : ℕ) (w : ℂ), 3 ≤ m → IsPrimitiveRoot w m →
    let I := Finset.range m
    let P := fun j : ℕ => Nat.Prime (2*j+1)
    let F := fun k : ℕ => ∑ j ∈ I, if P j then w^(j*k) else 0
    let R := (I.filter (fun j => P j ∧ P (m-1-j))).card
    let A := fun G : ℕ → ℂ => (∑ k ∈ I, w^k * (G k)^2)/(m : ℂ)
    (∑ k ∈ I, ‖F k‖^2) = (m : ℝ)*(I.filter P).card) := by
  classical
  intro M ζ hM hζ I P F R A
  let T := I.filter P
  let c := fun j k : ℕ => ζ^(k*j)
  have hζ0 := hζ.ne_zero (by omega : M ≠ 0)
  have phase (j k : ℕ) : c j k = (ζ ^ k) ^ j := pow_mul _ _ _
  have unit (j k : ℕ) : ‖c j k‖ = 1 := by
    simp [c, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)]
  have orth (k l : ℕ) (hk : k < M) (hl : l < M) :
      ∑ j ∈ Finset.range M, c j k * (starRingEnd ℂ) (c j l) =
        if k = l then (M : ℂ) else 0 := by
    have term (j : ℕ) : c j k * (starRingEnd ℂ) (c j l) = (ζ^k / ζ^l)^j := by
      rw [← Complex.inv_eq_conj (unit j l), phase, phase, div_pow, div_eq_mul_inv]
    simp_rw [term]
    by_cases hkl : k = l
    · subst l
      simp [div_self (pow_ne_zero k hζ0)]
    · rw [ite_eq_right hkl, geom_sum_eq]
      · have hpow (i : ℕ) : (ζ^i)^M = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        simp [div_pow, hpow]
      · exact fun h => hkl (hζ.pow_inj hk hl ((div_eq_one_iff_eq (pow_ne_zero _ hζ0)).mp h))
  have expand (j : ℕ) :
      F j * (starRingEnd ℂ) (F j) =
        ∑ k ∈ T, ∑ l ∈ T, c j k * (starRingEnd ℂ) (c j l) := by
    have hf : F j = ∑ k ∈ T, c j k := by
      simp only [F, T, c, Finset.sum_filter]
    rw [hf, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', expand]
  rw [Finset.sum_comm, mul_comm]
  change _ = (T.card : ℂ) * (M : ℂ)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  have lt (a : ℕ) (ha : a ∈ T) : a < M :=
    Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  rw [Finset.sum_congr rfl (fun l hl => orth k l (lt k hk) (lt l hl))]
  simp [hk]

