import Conjectures.Erdos.Oai14Catalan.Cubes.Rational

namespace CatalanReduction

theorem den_complement (q : ℚ) : (1 - q).den = q.den := by
  have dvd (q : ℚ) : (1 - q).den ∣ q.den := by
    have hq : (q.den : ℚ) ≠ 0 := by positivity
    have e : 1 - q = Rat.divInt ((q.den : ℤ) - q.num) q.den := by
      rw [Rat.divInt_eq_div]
      push_cast
      rw [sub_div, div_self hq, Rat.num_div_den]
    have h := Rat.den_dvd ((q.den : ℤ) - q.num) q.den
    rw [← e] at h
    exact_mod_cast h
  apply Nat.dvd_antisymm (dvd q)
  have h := dvd (1 - q)
  have e : 1 - (1 - q) = q := by ring
  rwa [e] at h

theorem den_unit_mul (u q : ℚ) (hu : |u| = 1) : (u * q).den = q.den := by
  rcases eq_or_eq_neg_of_abs_eq hu with rfl | rfl <;> simp

theorem abs_num_unit_pow (u x : ℚ) (n : ℕ) (hu : |u| = 1) :
    (u * x ^ n).num.natAbs = x.num.natAbs ^ n := by
  rcases eq_or_eq_neg_of_abs_eq hu with rfl | rfl <;>
    simp [Rat.num_pow, Int.natAbs_pow]

theorem same_den {x y u v : ℚ} {i j : ℕ}
    (hu : |u| = 1) (hv : |v| = 1) (he : u * x ^ i + v * y ^ j = 1) :
    x.den ^ i = y.den ^ j := by
  have e : u * x ^ i = 1 - v * y ^ j := by linarith
  calc
    x.den ^ i = (u * x ^ i).den := by rw [den_unit_mul u _ hu, Rat.den_pow]
    _ = (1 - v * y ^ j).den := congrArg Rat.den e
    _ = y.den ^ j := by rw [den_complement, den_unit_mul v _ hv, Rat.den_pow]

theorem numerator_sum {x y u v : ℚ} {i j : ℕ}
    (hu : |u| = 1) (hv : |v| = 1) (he : u * x ^ i + v * y ^ j = 1) :
    (u * x ^ i).num + (v * y ^ j).num = (x.den : ℤ) ^ i := by
  have denx : (u * x ^ i).den = x.den ^ i := by
    rw [den_unit_mul u _ hu, Rat.den_pow]
  have deny : (v * y ^ j).den = x.den ^ i := by
    rw [den_unit_mul v _ hv, Rat.den_pow, same_den hu hv he]
  have repr (q : ℚ) : (q.num : ℚ) = q * q.den :=
    (div_eq_iff (by positivity : (q.den : ℚ) ≠ 0)).mp (Rat.num_div_den q)
  have e : ((u * x ^ i).num : ℚ) + ((v * y ^ j).num : ℚ) = (x.den : ℚ) ^ i := by
    rw [repr, repr, denx, deny]
    push_cast
    rw [← add_mul, he, one_mul]
  exact_mod_cast e

theorem absolute_triple {x y u v : ℚ} {i j : ℕ}
    (hu : |u| = 1) (hv : |v| = 1) (he : u * x ^ i + v * y ^ j = 1) :
    x.num.natAbs ^ i + y.num.natAbs ^ j = x.den ^ i ∨
    x.num.natAbs ^ i + x.den ^ i = y.num.natAbs ^ j ∨
    y.num.natAbs ^ j + x.den ^ i = x.num.natAbs ^ i := by
  have e := numerator_sum hu hv he
  have tri (A B D : ℤ) (h : A + B = D) :
      A.natAbs + B.natAbs = D.natAbs ∨
      A.natAbs + D.natAbs = B.natAbs ∨
      B.natAbs + D.natAbs = A.natAbs := by omega
  have h := tri _ _ _ e
  simpa only [abs_num_unit_pow u x i hu, abs_num_unit_pow v y j hv,
    Int.natAbs_pow, Int.natAbs_natCast] using h

def Beal : Prop :=
  ∀ A B C i j k : ℕ, 0 < A → 0 < B → 0 < C →
    3 ≤ i → 3 ≤ j → 3 ≤ k → A ^ i + B ^ j = C ^ k →
    ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C

theorem no_both_large (beal : Beal) {x y u v : ℚ} {i j : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : |u| = 1) (hv : |v| = 1)
    (hi : 3 ≤ i) (hj : 3 ≤ j) (he : u * x ^ i + v * y ^ j = 1) : False := by
  have ha : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)
  have hb : 0 < y.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hy)
  have hc : 0 < x.den := x.den_pos
  have no (p : ℕ) (hp : p.Prime) (hpa : p ∣ x.num.natAbs) (hpc : p ∣ x.den) : False := by
    have h := Nat.dvd_gcd hpa hpc
    rw [x.reduced.gcd_eq_one] at h
    exact hp.ne_one (Nat.dvd_one.mp h)
  rcases absolute_triple hu hv he with e | e | e
  · obtain ⟨p,hp,hpa,_,hpc⟩ := beal _ _ _ i j i ha hb hc hi hj hi e
    exact no p hp hpa hpc
  · obtain ⟨p,hp,hpa,hpc,_⟩ := beal _ _ _ i i j ha hc hb hi hi hj e
    exact no p hp hpa hpc
  · obtain ⟨p,hp,_,hpc,hpa⟩ := beal _ _ _ j i i hb hc ha hj hi hi e
    exact no p hp hpa hpc

theorem clear_prime {x y u v : ℚ} {p : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : |u| = 1) (hv : |v| = 1)
    (hp : p.Prime) (h5 : 5 ≤ p) (he : u * x ^ 2 + v * y ^ p = 1) :
    ∃ w s t : ℕ, 0 < w ∧ 0 < s ∧ 0 < t ∧ w.Coprime t ∧ s.Coprime t ∧
      (w ^ 2 = t ^ (2 * p) + s ^ p ∨
       t ^ (2 * p) = w ^ 2 + s ^ p ∨
       w ^ 2 + t ^ (2 * p) = s ^ p) := by
  have cp : Nat.Coprime 2 p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
    omega
  obtain ⟨t, hxt, hyt⟩ :=
    Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow cp (same_den hu hv he)
  have ht : 0 < t := by
    by_contra h
    have ht0 : t = 0 := by omega
    simp [ht0, hp.ne_zero] at hxt
  have hwt : x.num.natAbs.Coprime t := by
    have hc := x.reduced
    rw [hxt, Nat.coprime_pow_right_iff hp.pos] at hc
    exact hc
  have hst : y.num.natAbs.Coprime t := by
    have hc := y.reduced
    rw [hyt, Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ))] at hc
    exact hc
  refine ⟨x.num.natAbs, y.num.natAbs, t,
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx),
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hy), ht, hwt, hst, ?_⟩
  have hd : x.den ^ 2 = t ^ (2 * p) := by rw [hxt, ← pow_mul, Nat.mul_comm]
  rcases absolute_triple hu hv he with e | e | e
  · exact Or.inr (Or.inl (by simpa only [hd] using e.symm))
  · exact Or.inr (Or.inr (by simpa only [hd] using e))
  · exact Or.inl (by simpa only [hd, Nat.add_comm] using e.symm)

end CatalanReduction
