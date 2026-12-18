import Conjectures.BenGreen.PyjamaDouble.Part009

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)











namespace OMA.Port25

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma natCast_pow_eq_one_iff {B : ℕ} (hB : 0 < B) (M m : ℕ) :
    (B : ZMod M) ^ m = 1 ↔ M ∣ B ^ m - 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hB)]

section LTE

variable {p : ℕ}


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pow_sub_one_dvd_iff (hpr : p.Prime) (hodd : Odd p) {B : ℕ} (hB : 2 ≤ B)
    (h1 : orderOf (B : ZMod p) = p - 1) (h2 : (B : ZMod (p ^ 2)) ^ (p - 1) ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    p ^ k ∣ B ^ m - 1 ↔ (p - 1) * p ^ (k - 1) ∣ m := by
  have hp : Fact p.Prime := ⟨hpr⟩
  have hp2 : 2 ≤ p := hpr.two_le
  have hB0 : 0 < B := by omega
  set x := B ^ (p - 1) with hxdef
  have hx1 : 1 < x := Nat.one_lt_pow (by omega) (by omega)
  have hpx : p ∣ x - 1 := by
    have h := pow_orderOf_eq_one (B : ZMod p)
    rw [h1] at h
    exact (natCast_pow_eq_one_iff hB0 p (p - 1)).mp h
  have hnx : ¬ p ∣ x := by
    intro h
    have h3 : p ∣ x - (x - 1) := Nat.dvd_sub h hpx
    rw [Nat.sub_sub_self hx1.le] at h3
    exact hpr.one_lt.ne' (Nat.dvd_one.mp h3)
  have hv1 : multiplicity p (x - 1) = 1 := by
    have hne : x - 1 ≠ 0 := by omega
    have hge : 1 ≤ multiplicity p (x - 1) := (multiplicity_dvd_iff_le (p := p) (n := 1) hne).mp (by simpa using hpx)
    have hlt : ¬ 2 ≤ multiplicity p (x - 1) := by
      intro h
      apply h2
      rw [natCast_pow_eq_one_iff hB0]
      exact (multiplicity_dvd_iff_le hne).mpr h
    omega
  have hlte : ∀ m' : ℕ, m' ≠ 0 → multiplicity p (x ^ m' - 1) = 1 + multiplicity p m' := by
    intro m' hm'
    have := Nat.multiplicity_pow_sub_pow hodd hx1 hpx hnx hm'
    rw [one_pow] at this
    rw [this, hv1]
  have hxm : ∀ m' : ℕ, m' ≠ 0 → x ^ m' - 1 ≠ 0 := by
    intro m' hm'
    have : 1 < x ^ m' := Nat.one_lt_pow hm' hx1
    omega
  constructor
  · intro hdvd
    have hpm : p ∣ B ^ m - 1 := dvd_trans (dvd_pow_self p (by omega)) hdvd
    have hord : p - 1 ∣ m := by
      rw [← h1]
      apply orderOf_dvd_of_pow_eq_one
      exact (natCast_pow_eq_one_iff hB0 p m).mpr hpm
    obtain ⟨m', rfl⟩ := hord
    rcases Nat.eq_zero_or_pos m' with rfl | hm'
    · simp
    rw [pow_mul] at hdvd
    have hle : k ≤ multiplicity p (x ^ m' - 1) := (multiplicity_dvd_iff_le (hxm m' hm'.ne')).mp hdvd
    rw [hlte m' hm'.ne'] at hle
    have : p ^ (k - 1) ∣ m' := (multiplicity_dvd_iff_le hm'.ne').mpr (by omega)
    exact mul_dvd_mul_left _ this
  · rintro ⟨c, rfl⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    have hm' : p ^ (k - 1) * c ≠ 0 := by positivity
    rw [mul_assoc, pow_mul]
    apply (multiplicity_dvd_iff_le (hxm _ hm')).mpr
    rw [hlte _ hm', Nat.multiplicity_mul (by positivity) hc.ne', Nat.multiplicity_prime_pow]
    omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma orderOf_natCast_prime_pow (hpr : p.Prime) (hodd : Odd p) {B : ℕ} (hB : 2 ≤ B)
    (h1 : orderOf (B : ZMod p) = p - 1) (h2 : (B : ZMod (p ^ 2)) ^ (p - 1) ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    orderOf (B : ZMod (p ^ k)) = (p - 1) * p ^ (k - 1) := by
  have hB0 : 0 < B := by omega
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [natCast_pow_eq_one_iff hB0, pow_sub_one_dvd_iff hpr hodd hB h1 h2 hk]
  · rw [← pow_sub_one_dvd_iff hpr hodd hB h1 h2 hk, ← natCast_pow_eq_one_iff hB0]
    exact pow_orderOf_eq_one _

end LTE



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma exists_pow_eq_of_orderOf_eq_card {n : ℕ} [NeZero n] (x : ZMod n)
    (hx : orderOf x = Nat.card (ZMod n)ˣ) (u : ZMod n) (hu : IsUnit u) :
    ∃ t < orderOf x, x ^ t = u := by
  have hpos : 0 < orderOf x := by rw [hx, Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hxu : IsUnit x := IsUnit.of_pow_eq_one (pow_orderOf_eq_one x) hpos.ne'
  set X := hxu.unit with hX
  have hord : orderOf X = orderOf x := by rw [← orderOf_units, IsUnit.unit_spec]
  have himg : (Finset.range (orderOf X)).image (fun t => X ^ t) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn, Finset.card_range, hord, hx, Nat.card_eq_fintype_card]
    intro a ha b hb hab
    exact pow_injOn_Iio_orderOf (by simpa using ha) (by simpa using hb) hab
  have hmem : hu.unit ∈ (Finset.range (orderOf X)).image (fun t => X ^ t) := by
    rw [himg]; exact Finset.mem_univ _
  obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hmem
  refine ⟨t, by rw [← hord]; simpa using ht, ?_⟩
  have := congrArg (fun y : (ZMod n)ˣ => (y : ZMod n)) hteq
  simpa [hX] using this


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma card_units_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (ZMod (p ^ k))ˣ = (p - 1) * p ^ (k - 1) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega),
    mul_comm]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma sq_eq_zero_of_pow_eq_zero {p : ℕ} (hp : p.Prime) {y : ZMod (p ^ 2)} {n : ℕ}
    (hy : y ^ n = 0) : y * y = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : ((y.val : ℕ) : ZMod (p ^ 2)) = y := ZMod.natCast_zmod_val y
  have hdvd : p ∣ y.val := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      rw [pow_zero] at hy
      have h1 : (1 : ZMod (p ^ 2)) ≠ 0 := by
        have : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow (by norm_num) hp.one_lt⟩
        exact one_ne_zero
      exact h1 hy
    · rw [← hv, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at hy
      exact hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by norm_num)) hy)
  obtain ⟨c, hc⟩ := hdvd
  rw [← hv, hc, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ⟨c * c, by ring⟩

section Multiplier

variable {π : GaussianInt} {p : ℕ}

namespace DigitPrime

variable (hπ : DigitPrime π p)
include hπ


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def mult (ρ : GaussianInt) (n : ℕ) : ZMod (p ^ n) := hπ.ψ n ρ * (hπ.ψ n (star ρ))⁻¹

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma mult_mul {ρ : GaussianInt} {n : ℕ} (hn : 0 < n) (hρ : ¬ π ∣ star ρ) :
    hπ.mult ρ n * hπ.ψ n (star ρ) = hπ.ψ n ρ := by
  unfold mult
  rw [mul_assoc, mul_comm _ (hπ.ψ n (star ρ)),
    ZMod.mul_inv_of_unit _ ((hπ.isUnit_ψ_iff hn _).mpr hρ), mul_one]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma isUnit_mult {ρ : GaussianInt} {n : ℕ} (hn : 0 < n) (hρ : ¬ π ∣ ρ) (hρ' : ¬ π ∣ star ρ) :
    IsUnit (hπ.mult ρ n) := by
  have h := hπ.mult_mul hn hρ'
  have hu : IsUnit (hπ.ψ n ρ) := (hπ.isUnit_ψ_iff hn _).mpr hρ
  rw [← h] at hu
  exact isUnit_of_mul_isUnit_left hu


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cast_ψ {n : ℕ} (hn : 2 ≤ n) (z : GaussianInt) :
    ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ 2)) (hπ.ψ n z) =
      (z.re : ZMod (p ^ 2)) + z.im * ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ 2))
        (rootψ π p n) := by
  rw [ψ_apply, map_add, map_mul, map_intCast, map_intCast]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cast_root_mul_self {n : ℕ} (hn : 2 ≤ n) :
    ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ 2)) (rootψ π p n) *
      ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ 2)) (rootψ π p n) = -1 := by
  rw [← map_mul, hπ.rootψ_mul_self, map_neg, map_one]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cast_ψ_π_sq {n : ℕ} (hn : 2 ≤ n) :
    ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ 2)) (hπ.ψ n π) *
      ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ 2)) (hπ.ψ n π) = 0 := by
  apply sq_eq_zero_of_pow_eq_zero hπ.prime (n := n)
  rw [← map_pow, ← map_pow, hπ.ψ_pow_self, map_zero]

end DigitPrime

end Multiplier

end OMA.Port25
