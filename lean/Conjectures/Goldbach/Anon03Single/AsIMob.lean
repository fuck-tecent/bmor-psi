import Conjectures.Goldbach.Anon03Single.AsIRc

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
namespace ASingle.TI

private lemma dist_dvd (d p q : ℕ) :
    d ∣ Nat.dist p q ↔ p % d = q % d := by
  rcases le_total p q with hp | hq
  · rw [Nat.dist_eq_sub_of_le hp]
    exact (Nat.modEq_iff_dvd' hp).symm
  · rw [Nat.dist_eq_sub_of_le_right hq, eq_comm]
    exact (Nat.modEq_iff_dvd' hq).symm

lemma rc_le (r p q : ℕ) : |rc r (Nat.dist p q)| ≤ kern r p q := by
  unfold rc kern
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  simp only [dist_dvd]
  split
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by
      exact_mod_cast abs_moebius_le_one (n := r / d))
  · exact (abs_zero).le

private lemma rc_gcd {d : ℕ} (hd : 0 < d) (e p q : ℕ) :
    (∑ a ∈ d.divisors, if a ∣ e then rc a (Nat.dist p q) else 0) =
    if p % (d.gcd e) = q % (d.gcd e) then (d.gcd e : ℝ) else 0 := by
  have hg : 0 < d.gcd e := Nat.gcd_pos_of_pos_left e hd
  have heq : d.divisors.filter (fun a => a ∣ e) = (d.gcd e).divisors := by
    ext a
    simp [Nat.mem_divisors, hd.ne', hg.ne', Nat.dvd_gcd_iff]
  rw [← sum_filter, heq, rc_sum hg]
  simp only [dist_dvd]

/-- The two inversions isolate the common diagonal of the moduli. -/
lemma cov_main {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (p q : ℕ) :
    (∑ d ∈ r.divisors, ∑ e ∈ s.divisors, (moebius (r/d):ℝ) * (moebius (s/e):ℝ) *
      (if p % (d.gcd e) = q % (d.gcd e) then (d.gcd e:ℝ) else 0)) =
    if r = s then rc r (Nat.dist p q) else 0 := by
  let F (e : ℕ) := if r ∣ e then rc r (Nat.dist p q) else 0
  have hfirst (e : ℕ) :
      (∑ d ∈ r.divisors, (moebius (r/d):ℝ) *
        (if p % (d.gcd e) = q % (d.gcd e) then (d.gcd e:ℝ) else 0)) = F e :=
    (divisors_mobius (f := fun a => if a ∣ e then rc a (Nat.dist p q) else 0)
      (g := fun d => if p % (d.gcd e) = q % (d.gcd e) then (d.gcd e:ℝ) else 0)).mp
      (fun _ hd => rc_gcd hd e p q) r hr
  have hsecond := (divisors_mobius
    (f := fun a => if r = a then rc r (Nat.dist p q) else 0) (g := F)).mp
    (fun a ha => by simp [F, Nat.mem_divisors, ha.ne']) s hs
  rw [sum_comm]
  refine Eq.trans ?_ hsecond
  refine sum_congr rfl fun e _ => ?_
  rw [← hfirst, mul_sum]
  exact sum_congr rfl fun d _ => by ring

end ASingle.TI
