import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CollisionAverage
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.SingleResidueCount
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.GRHPrimeClass
import Main

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators




def PrimeCollisionAverageBound : Prop :=
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q P : Finset ℕ) (L U D B : ℕ) (r s : ℤ) (A : ℝ),
        2 ≤ L → L ≤ U → D ≤ L → U ≤ D ^ 2 → 0 < B →
        (∀ q ∈ Q, L < q ∧ q ≤ U ∧ q.Prime) →
        (∀ p ∈ P, p.Prime ∧ B < p) → 0 < r.natAbs → r.natAbs ≤ B →
        0 ≤ A → A ≤ (B : ℝ) / 2 →
        let X := ((U : ℝ) - (L : ℝ)) / Real.log (L : ℝ)
        let R := max ((D : ℝ) + 1)
          (2 * C * Real.sqrt (U : ℝ) * Real.log (2 * (D : ℝ) * (U : ℝ)) ^ 2 /
            Real.log (L : ℝ))
        (∑ q ∈ Q, collisionError P A ((q : ℤ) * r + s)) ≤
          2 * X * A / (B : ℝ) + R * (Real.exp (A * ∑ p ∈ P, 1 / (p : ℝ)) - 1)

theorem exists_grh_prime_collision_average
    (hGRH : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (z : ℂ),
      0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) :
    PrimeCollisionAverageBound := by
  classical
  obtain ⟨C, hC, hsmall⟩ := exists_grhPrimeClassUpper_small hGRH
  refine ⟨C, hC, ?_⟩
  intro Q P L U D B r s A hL hLU hDL hUD hB hQ hP hr hrB hA hAB
  dsimp only
  let X := ((U : ℝ) - (L : ℝ)) / Real.log (L : ℝ)
  let E := 2 * C * Real.sqrt (U : ℝ) * Real.log (2 * (D : ℝ) * (U : ℝ)) ^ 2 /
    Real.log (L : ℝ)
  let R := max ((D : ℝ) + 1) E
  have hX : 0 ≤ X := by
    have hlog : 0 < Real.log (L : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < L by omega))
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLU)) hlog.le
  have hR : 0 ≤ R := (by positivity : (0 : ℝ) ≤ (D : ℝ) + 1).trans (le_max_left _ _)
  apply sum_collisionError_le Q (fun q : ℕ => (q : ℤ) * r + s) P hB
    (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2) hA hAB hX hR
  intro S hS
  let d := ∏ p ∈ S, p
  have hsub : S ⊆ P := mem_powerset.mp (mem_erase.mp hS).2
  have hd : 0 < d := Finset.prod_pos (fun p hp => (hP p (hsub hp)).1.pos)
  have hcop : Int.gcd r (d : ℤ) = 1 := by
    rw [Int.gcd_def, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hprime, hpB⟩ := hP p (hsub hp)
    exact (Nat.coprime_of_lt_prime hr.ne' (hrB.trans_lt hpB) hprime).symm
  change ((Q.filter (fun q : ℕ => (d : ℤ) ∣ (q : ℤ) * r + s)).card : ℝ) ≤
    X / (d.totient : ℝ) + R
  by_cases hdD : d ≤ D
  · obtain ⟨a, _, ha⟩ := affine_dvd_iff_modEq (s := s) hd hcop
    have hclass : Q.filter (fun q : ℕ => (d : ℤ) ∣ (q : ℤ) * r + s) ⊆ primeClass d a L U := by
      intro q hq
      obtain ⟨hqQ, hqd⟩ := mem_filter.mp hq
      obtain ⟨hqL, hqU, hqp⟩ := hQ q hqQ
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqL, hqU⟩, (ha q).mp hqd, hqp⟩
    exact (Nat.cast_le.mpr (card_le_card hclass)).trans
      ((hsmall d D a L U hd hdD hDL hL hLU).trans (by
        gcongr
        exact le_max_right _ _))
  · have hc : ((Q.filter (fun q : ℕ => (d : ℤ) ∣ (q : ℤ) * r + s)).card : ℝ) ≤
        (D : ℝ) + 1 := by
      exact_mod_cast card_filter_affine_dvd_le_large (fun q hq => (hQ q hq).2.1)
        hUD (lt_of_not_ge hdD) hcop
    exact hc.trans ((le_max_left _ _).trans (le_add_of_nonneg_left (div_nonneg hX (Nat.cast_nonneg _))))



theorem prime_collision_average : PrimeCollisionAverageBound :=
  exists_grh_prime_collision_average LFunction_eq_zero_re



theorem sum_collisionError_translate (T P : Finset ℕ) (Y B : ℕ) (s : ℤ) (A : ℝ)
    (hT : ∀ t ∈ T, t ≤ Y) (hB : 0 < B)
    (hP : ∀ p ∈ P, p.Prime ∧ B < p) (hA : 0 ≤ A) (hAB : A ≤ (B : ℝ) / 2) :
    (∑ t ∈ T, collisionError P A ((t : ℤ) + s)) ≤
      2 * (Y : ℝ) * A / (B : ℝ) + (Real.exp (A * ∑ p ∈ P, 1 / (p : ℝ)) - 1) := by
  simpa only [one_mul] using
    (sum_collisionError_le T (fun t : ℕ => (t : ℤ) + s) P hB
      (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2) hA hAB
      (Nat.cast_nonneg Y) zero_le_one (by
        intro S hS
        let d := ∏ p ∈ S, p
        have hsub : S ⊆ P := mem_powerset.mp (mem_erase.mp hS).2
        have hd : 0 < d := Finset.prod_pos (fun p hp => (hP p (hsub hp)).1.pos)
        have hcard := card_filter_affine_dvd_le (r := 1) (s := s) hT hd (by simp)
        simp only [mul_one] at hcard
        have hφpos : 0 < (d.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hd
        have hφle : (d.totient : ℝ) ≤ d := Nat.cast_le.mpr (Nat.totient_le d)
        calc
          _ ≤ (((Y / d : ℕ) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
          _ ≤ (Y : ℝ) / (d : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_one]
            gcongr
            exact Nat.cast_div_le
          _ ≤ _ := by
            linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg Y) hφpos hφle]))

end Goldbach.IsolatedLoggap
