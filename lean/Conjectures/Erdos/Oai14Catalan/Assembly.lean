import Conjectures.Erdos.Oai14Catalan.Denominators

namespace CatalanAssembly

def Cubes : Prop := ∀ x y u v : ℚ, x ≠ 0 → y ≠ 0 → |u| = 1 → |v| = 1 →
  u*x^2+v*y^3=1 → u*x^2=9 ∧ v*y^3 = -8

def Fours : Prop := ∀ x y u v : ℚ, x ≠ 0 → y ≠ 0 → |u| = 1 → |v| = 1 →
  u*x^2+v*y^4=1 → False

def OddPrimes : Prop := ∀ (x y u v : ℚ) (p : ℕ),
  x ≠ 0 → y ≠ 0 → |u| = 1 → |v| = 1 → p.Prime → 5 ≤ p →
  u*x^2+v*y^p=1 → False

theorem exponent_eight {y v : ℚ} {j : ℕ} (hv : |v| = 1) (hj : 3 ≤ j)
    (he : v*y^j = -8) : j = 3 := by
  have eqn : y.num.natAbs ^ j = 8 := by
    have h := congrArg (fun z : ℚ => z.num.natAbs) he
    rw [CatalanReduction.abs_num_unit_pow v y j hv] at h
    norm_num at h
    exact h
  have hj0 : j ≠ 0 := by omega
  have ha : 2 ≤ y.num.natAbs := by
    by_contra h
    have h1 : y.num.natAbs ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0 <;>
      simp [h0,hj0] at eqn
  by_contra hn
  have hj4 : 4 ≤ j := by omega
  have bound : (2 : ℕ)^4 ≤ y.num.natAbs^j := by
    calc
      (2 : ℕ)^4 ≤ y.num.natAbs^4 := Nat.pow_le_pow_left ha 4
      _ ≤ y.num.natAbs^j := Nat.pow_le_pow_right (by omega) hj4
  norm_num [eqn] at bound

theorem square_case (cube : Cubes) (four : Fours) (odd : OddPrimes)
    (x y u v : ℚ) (j : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : |u| = 1) (hv : |v| = 1) (hj : 3 ≤ j)
    (he : u*x^2+v*y^j=1) : j=3 ∧ u*x^2=9 ∧ v*y^j = -8 := by
  have hj2 : 2 < j := by omega
  rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hj2 with hd | ⟨p,hp,hd,ho⟩
  · obtain ⟨k,hk⟩ := hd
    have pw : (y^k)^4 = y^j := by rw [← pow_mul, Nat.mul_comm k 4, ← hk]
    exact False.elim (four x (y^k) u v hx (pow_ne_zero k hy) hu hv (by rwa [pw]))
  · obtain ⟨k,hk⟩ := hd
    have pw : (y^k)^p = y^j := by rw [← pow_mul, Nat.mul_comm k p, ← hk]
    by_cases hp3 : p = 3
    · subst p
      have vals := cube x (y^k) u v hx (pow_ne_zero k hy) hu hv (by rwa [pw])
      have ev : v*y^j = -8 := by simpa only [pw] using vals.2
      exact ⟨exponent_eight hv hj ev, vals.1, ev⟩
    · have h5 : 5 ≤ p := by
        have hp2 := hp.two_le
        rcases ho with ⟨r,hr⟩
        omega
      exact False.elim (odd x (y^k) u v p hx (pow_ne_zero k hy) hu hv hp h5 (by rwa [pw]))

theorem classify (beal : CatalanReduction.Beal) (cube : Cubes) (four : Fours)
    (odd : OddPrimes) :
    ∀ (x y u v : ℚ) (i j : ℕ), x ≠ 0 → y ≠ 0 → |u| = 1 → |v| = 1 →
    2 ≤ i → 2 ≤ j → (i,j) ≠ (2,2) → u*x^i+v*y^j=1 →
    (i=2 ∧ j=3 ∧ u*x^i=9 ∧ v*y^j = -8) ∨
    (j=2 ∧ i=3 ∧ v*y^j=9 ∧ u*x^i = -8) := by
  intro x y u v i j hx hy hu hv hi hj hne he
  by_cases h2 : i=2
  · subst i
    have hj3 : 3 ≤ j := by
      by_contra h
      have : j=2 := by omega
      exact hne (by simp [this])
    obtain ⟨h3,hxv,hyv⟩ := square_case cube four odd x y u v j hx hy hu hv hj3 he
    exact Or.inl ⟨rfl,h3,hxv,hyv⟩
  by_cases h2j : j=2
  · subst j
    have hi3 : 3 ≤ i := by omega
    have hs : v*y^2+u*x^i=1 := by linarith
    obtain ⟨h3,hyv,hxv⟩ := square_case cube four odd y x v u i hy hx hv hu hi3 hs
    exact Or.inr ⟨rfl,h3,hyv,hxv⟩
  exact False.elim (CatalanReduction.no_both_large beal hx hy hu hv (by omega) (by omega) he)

end CatalanAssembly
