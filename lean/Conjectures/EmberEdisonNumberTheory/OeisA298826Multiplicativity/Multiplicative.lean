import Conjectures.EmberEdisonNumberTheory.OeisA298826DirichletConvolution.Convolution

namespace Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution

open Finset Nat

theorem twinWeight_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    twinWeight (m * n) = twinWeight m * twinWeight n := by
  unfold twinWeight
  by_cases hm : m ∣ 2
  · by_cases hn : n ∣ 2
    · rcases (Nat.dvd_prime Nat.prime_two).mp hm with rfl | rfl <;>
        rcases (Nat.dvd_prime Nat.prime_two).mp hn with rfl | rfl
      · simp
      · simp
      · simp
      · simp at h
    · have hmn : ¬ m * n ∣ 2 := fun hdiv =>
        hn (dvd_trans (Nat.dvd_mul_left n m) hdiv)
      simp [hm, hn, hmn]
  · have hmn : ¬ m * n ∣ 2 := fun hdiv =>
      hm (dvd_trans (Nat.dvd_mul_right m n) hdiv)
    simp [hm, hmn]

private theorem gcd_mul_mul_of_coprime {a b c d : ℕ}
    (hab : a.Coprime b) (hcd : c.Coprime d) (had : a.Coprime d) (hbc : b.Coprime c) :
    (a * b).gcd (c * d) = a.gcd c * b.gcd d := by
  rw [Nat.Coprime.gcd_mul (a * b) hcd, Nat.gcd_comm (a * b) c, Nat.gcd_comm (a * b) d,
    Nat.Coprime.gcd_mul c hab, Nat.Coprime.gcd_mul d hab, hbc.symm.gcd_eq_one,
    had.symm.gcd_eq_one, Nat.gcd_comm c a, Nat.gcd_comm d b]
  ring

private theorem G_term_mul_of_coprime {a c b d : ℕ}
    (hab : a.Coprime b) (hcd : c.Coprime d) (had : a.Coprime d) (hbc : b.Coprime c) :
    ArithmeticFunction.moebius (a * b) * ArithmeticFunction.moebius (c * d) *
        twinWeight ((a * b).gcd (c * d)) =
      (ArithmeticFunction.moebius a * ArithmeticFunction.moebius c *
        twinWeight (a.gcd c)) *
      (ArithmeticFunction.moebius b * ArithmeticFunction.moebius d *
        twinWeight (b.gcd d)) := by
  have hgcd : (a.gcd c).Coprime (b.gcd d) :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_left b d) hab
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcd,
    gcd_mul_mul_of_coprime hab hcd had hbc, twinWeight_mul_of_coprime hgcd]
  ring

theorem G_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    G (m * n) = G m * G n := by
  rw [G_apply, G_apply, G_apply, sum_mul_sum, ← sum_product']
  symm
  apply sum_nbij fun factor : (ℕ × ℕ) × (ℕ × ℕ) =>
    (factor.1.1 * factor.2.1, factor.1.2 * factor.2.2)
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hmem
    simp only [mem_divisorsAntidiagonal, Ne, mem_product] at hmem
    rcases hmem with ⟨⟨rfl, hm⟩, ⟨rfl, hn⟩⟩
    simp only [mem_divisorsAntidiagonal, mul_eq_zero, Ne]
    constructor
    · ring
    rw [mul_eq_zero] at *
    exact not_or_intro hm hn
  · simp only [Set.InjOn, mem_coe, mem_divisorsAntidiagonal, mem_product, Prod.mk_inj]
    rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨rfl, hm⟩, ⟨rfl, hn⟩⟩
      ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ hcd hmap
    ext
    · trans Nat.gcd (a1 * a2) (a1 * b1)
      · rw [Nat.gcd_mul_left, h.coprime_mul_left.coprime_mul_right_right.gcd_eq_one, mul_one]
      · rw [← hcd.1.1, ← hcd.2.1] at h
        rw [← hcd.1.1, hmap.1, Nat.gcd_mul_left,
          h.coprime_mul_left.coprime_mul_right_right.gcd_eq_one, mul_one]
    · trans Nat.gcd (a1 * a2) (a2 * b2)
      · rw [mul_comm, Nat.gcd_mul_left, h.coprime_mul_right.coprime_mul_left_right.gcd_eq_one,
          mul_one]
      · rw [← hcd.1.1, ← hcd.2.1] at h
        rw [← hcd.1.1, hmap.2, mul_comm, Nat.gcd_mul_left,
          h.coprime_mul_right.coprime_mul_left_right.gcd_eq_one, mul_one]
    · trans Nat.gcd (b1 * b2) (a1 * b1)
      · rw [mul_comm, Nat.gcd_mul_right,
          h.coprime_mul_right.coprime_mul_left_right.symm.gcd_eq_one, one_mul]
      · rw [← hcd.1.1, ← hcd.2.1] at h
        rw [← hcd.2.1, hmap.1, mul_comm c1 d1, Nat.gcd_mul_left,
          h.coprime_mul_right.coprime_mul_left_right.symm.gcd_eq_one, mul_one]
    · trans Nat.gcd (b1 * b2) (a2 * b2)
      · rw [Nat.gcd_mul_right, h.coprime_mul_left.coprime_mul_right_right.symm.gcd_eq_one, one_mul]
      · rw [← hcd.1.1, ← hcd.2.1] at h
        rw [← hcd.2.1, hmap.2, Nat.gcd_mul_right,
          h.coprime_mul_left.coprime_mul_right_right.symm.gcd_eq_one, one_mul]
  · simp only [Set.SurjOn, Set.subset_def, mem_coe, mem_divisorsAntidiagonal, mem_product,
      Set.mem_image]
    rintro ⟨b1, b2⟩ hmem
    use ((b1.gcd m, b2.gcd m), (b1.gcd n, b2.gcd n))
    rw [← h.gcd_mul _, ← h.gcd_mul _, ← hmem.1,
      gcd_mul_gcd_of_coprime_of_mul_eq_mul h hmem.1,
      gcd_mul_gcd_of_coprime_of_mul_eq_mul h.symm _]
    · rw [Ne, mul_eq_zero, not_or] at hmem
      simp [hmem.2.1, hmem.2.2]
    rw [mul_comm n m, hmem.1]
  · simp only [mem_divisorsAntidiagonal, mem_product]
    rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨rfl, hm⟩, ⟨rfl, hn⟩⟩
    exact (G_term_mul_of_coprime
      h.coprime_mul_right.coprime_mul_right_right
      h.coprime_mul_left.coprime_mul_left_right
      h.coprime_mul_right.coprime_mul_left_right
      h.coprime_mul_left.coprime_mul_right_right.symm).symm

theorem G_one : G 1 = 1 := by
  simp [G_apply, twinWeight]

theorem isMultiplicative_G : G.IsMultiplicative :=
  ⟨G_one, fun h => G_mul_of_coprime h⟩

def a : ArithmeticFunction ℤ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℤ) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * G

theorem isMultiplicative_a : a.IsMultiplicative := by
  unfold a
  exact (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    ArithmeticFunction.isMultiplicative_zeta.natCast).mul isMultiplicative_G

end Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution
