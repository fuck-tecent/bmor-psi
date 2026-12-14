import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PuncturePatch

namespace Goldbach.IsolatedLoggap

open Finset

private theorem mem_of_prime_dvd_product {U : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hU : ∀ l ∈ U, l.Prime) (hd : p ∣ ∏ l ∈ U, l) : p ∈ U := by
  by_contra hn
  have hc : p.Coprime (∏ l ∈ U, l) := by
    apply Nat.Coprime.prod_right
    intro l hl
    exact hp.coprime_iff_not_dvd.mpr fun h =>
      hn ((Nat.prime_dvd_prime_iff_eq hp (hU l hl)).mp h ▸ hl)
  have hh := Nat.dvd_gcd (dvd_refl p) hd
  rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hh
  exact hp.ne_one (Nat.dvd_one.mp hh)

private theorem covered_by_prime_of_gcd {U : Finset ℕ} {c : ℤ}
    (hU : ∀ p ∈ U, p.Prime) (h : 1 < Int.gcd c (↑(∏ p ∈ U, p : ℕ) : ℤ)) :
    ∃ p ∈ U, (p : ℤ) ∣ c := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h.ne'
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at hd
  exact ⟨p, mem_of_prime_dvd_product hp hU (hd.trans (Nat.gcd_dvd_right ..)),
    Int.natCast_dvd.mpr (hd.trans (Nat.gcd_dvd_left ..))⟩

private theorem prime_avoids_center_of_gcd {U : Finset ℕ} {c : ℤ} {p : ℕ}
    (hp : p.Prime) (hm : p ∈ U) (h : Int.gcd c (↑(∏ p ∈ U, p : ℕ) : ℤ) = 1) :
    ¬ (p : ℤ) ∣ c := by
  intro hd
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at h
  have hh : p ∣ c.natAbs.gcd (∏ p ∈ U, p) :=
    Nat.dvd_gcd (Int.natCast_dvd.mp hd) (dvd_prod_of_mem id hm)
  rw [h] at hh
  exact hp.ne_one (Nat.dvd_one.mp hh)




theorem exists_scaled_ternary_cover {N b : ℤ} (hN : Odd N) (U : Finset ℕ) (h : ℕ)
    (hU : ∀ p ∈ U, p.Prime)
    (hb : Int.gcd b (↑(∏ p ∈ U, p : ℕ) : ℤ) = 1)
    (hc : Int.gcd (2*N-b) (↑(∏ p ∈ U, p : ℕ) : ℤ) = 1)
    (hcover : ∀ v : ℤ, -(h : ℤ) ≤ v → v ≤ h → v ≠ 0 →
      1 < Int.gcd (b+v) (↑(∏ p ∈ U, p : ℕ) : ℤ) ∧
      1 < Int.gcd (2*N-b+v) (↑(∏ p ∈ U, p : ℕ) : ℤ)) :
    ∃ (M : ℕ) (a c : ℤ), 0 < M ∧ 2 ∣ M ∧ M ≤ 2 * ∏ p ∈ U, p ∧
      Int.gcd a M = 1 ∧ Int.gcd c M = 1 ∧ 2*a+c=N ∧
      ∀ j : ℤ, -((h/4 : ℕ) : ℤ) ≤ j → j ≤ (h/4 : ℕ) → j ≠ 0 →
        (∃ p ∈ U, p ∣ M ∧ (p : ℤ) ∣ a+j) ∧
        (∃ p ∈ U, p ∣ M ∧ (p : ℤ) ∣ c+j) := by
  classical
  let D : ℕ := ∏ p ∈ U.erase 2, p
  have hD : 0 < D := prod_pos fun p hp => (hU p (mem_of_mem_erase hp)).pos
  have hDodd : Odd (D : ℤ) := by
    apply Int.not_even_iff_odd.mp
    intro hd
    apply (notMem_erase 2 U)
    exact mem_of_prime_dvd_product Nat.prime_two (fun p hp => hU p (mem_of_mem_erase hp))
      (by exact_mod_cast (even_iff_two_dvd.mp hd))
  let t : ℤ := ((D : ℤ)+1)/2
  have ht : 2*t = (D : ℤ)+1 := by obtain ⟨k, hk⟩ := hDodd; dsimp [t]; omega
  let a : ℤ := ((D : ℤ)+1) * (t^2*b) - D
  let c : ℤ := N - 2*a
  have haodd : ¬ (2 : ℤ) ∣ a := by
    obtain ⟨k, hk⟩ := hDodd
    have he : a = 2*(t*(t^2*b)) - D := by dsimp [a]; rw [← ht]; ring
    omega
  have hcodd : ¬ (2 : ℤ) ∣ c := by obtain ⟨k, hk⟩ := hN; dsimp [c]; omega
  have hma : 4*a ≡ b [ZMOD (D : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((D : ℤ)^2 + 3*D + 3)*b+4, ?_⟩
    dsimp [a]
    linear_combination -((D : ℤ)+1)*b*(2*t+(D : ℤ)+1)*ht
  have hmc : 2*c ≡ 2*N-b [ZMOD (D : ℤ)] := by
    simpa only [c, show 2*(N-2*a)=2*N-4*a by ring] using
      (Int.ModEq.refl (2*N)).sub hma
  let V : Finset ℕ := insert 2 (U.erase 2)
  have hV : ∏ p ∈ V, p = 2*D := prod_insert (notMem_erase 2 U)
  have hprimeV (p : ℕ) (hp : p ∈ V) : p.Prime := by
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact hU p (mem_of_mem_erase hp)
  have hpd {p : ℕ} (hp : p ∈ U.erase 2) : (p : ℤ) ∣ (D : ℤ) := by
    exact_mod_cast dvd_prod_of_mem id hp
  have hga : Int.gcd a (↑(2*D : ℕ) : ℤ) = 1 := by
    rw [← hV]
    apply int_gcd_prime_product_eq_one V a hprimeV
    intro p hp hd
    rcases mem_insert.mp hp with rfl | hp
    · exact haodd hd
    · exact prime_avoids_center_of_gcd (hU p (mem_of_mem_erase hp)) (mem_of_mem_erase hp) hb
        (((hma.of_dvd (hpd hp)).dvd_iff).mp (dvd_mul_of_dvd_right hd 4))
  have hgc : Int.gcd c (↑(2*D : ℕ) : ℤ) = 1 := by
    rw [← hV]
    apply int_gcd_prime_product_eq_one V c hprimeV
    intro p hp hd
    rcases mem_insert.mp hp with rfl | hp
    · exact hcodd hd
    · exact prime_avoids_center_of_gcd (hU p (mem_of_mem_erase hp)) (mem_of_mem_erase hp) hc
        (((hmc.of_dvd (hpd hp)).dvd_iff).mp (dvd_mul_of_dvd_right hd 2))
  have hDle : D ≤ ∏ p ∈ U, p := Nat.le_of_dvd (prod_pos fun p hp => (hU p hp).pos)
    (prod_dvd_prod_of_subset _ _ id (erase_subset ..))
  refine ⟨2*D, a, c, by omega, dvd_mul_right 2 D, by omega, hga, hgc, by dsimp [c]; ring, ?_⟩
  intro j hj₁ hj₂ hj
  have hHJ : (4 : ℤ) * ((h/4 : ℕ) : ℤ) ≤ h := by exact_mod_cast (show 4*(h/4) ≤ h by omega)
  have ⟨p, hp, hd⟩ := covered_by_prime_of_gcd hU
    (hcover (4*j) (by omega) (by omega) (by omega)).1
  have ⟨q, hq, he⟩ := covered_by_prime_of_gcd hU
    (hcover (2*j) (by omega) (by omega) (by omega)).2
  have hp₂ : p ≠ 2 := by
    rintro rfl
    exact prime_avoids_center_of_gcd Nat.prime_two hp hb (by norm_num at hd ⊢; omega)
  have hq₂ : q ≠ 2 := by
    rintro rfl
    exact prime_avoids_center_of_gcd Nat.prime_two hq hc (by norm_num at he ⊢; omega)
  have hpD := hpd (mem_erase.mpr ⟨hp₂, hp⟩)
  have hqD := hpd (mem_erase.mpr ⟨hq₂, hq⟩)
  have hpa : (p : ℤ) ∣ 4*(a+j) := by
    rw [mul_add]
    exact (((hma.of_dvd hpD).add (Int.ModEq.refl (4*j))).dvd_iff).mpr hd
  have hqc : (q : ℤ) ∣ 2*(c+j) := by
    rw [mul_add]
    exact (((hmc.of_dvd hqD).add (Int.ModEq.refl (2*j))).dvd_iff).mpr he
  have not_dvd_two (l : ℕ) (hl : l.Prime) (hn : l ≠ 2) : ¬ (l : ℤ) ∣ 2 := by
    intro hh
    exact hn ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (by exact_mod_cast hh))
  have hpc : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (hU p hp)
  have hq' : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp (hU q hq)
  have hp₄ : ¬ (p : ℤ) ∣ 4 := by
    intro hh
    have hpp := hpc.dvd_mul.mp (show (p : ℤ) ∣ (2:ℤ)*2 by norm_num; exact hh)
    exact not_dvd_two p (hU p hp) hp₂ (hpp.elim id id)
  exact ⟨⟨p, hp, dvd_mul_of_dvd_right (by exact_mod_cast hpD) 2, (hpc.dvd_mul.mp hpa).resolve_left hp₄⟩,
    ⟨q, hq, dvd_mul_of_dvd_right (by exact_mod_cast hqD) 2,
      (hq'.dvd_mul.mp hqc).resolve_left (not_dvd_two q (hU q hq) hq₂)⟩⟩

end Goldbach.IsolatedLoggap
