import Mathlib

/-! Local copy of Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanColumnSquareBudget from Goldbach-Proofs/goldbach-proofs at commit 7ba6228076419572c41843f9324be0c75834ab02. Original proof and attributions retained. Only packaging and module names differ. -/

namespace LaplaceMajorModelPackage

open Finset ArithmeticFunction

namespace RamanujanColumn

private lemma inversion (g : ℕ) (hg : 0 < g) :
    ∑ d ∈ g.divisors, (d : ℝ) * (moebius (g/d) : ℝ) = g.totient := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := fun n => (n.totient:ℝ)) (g := fun n => (n:ℝ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n) g hg
  rw [Nat.sum_divisorsAntidiagonal' (f := fun i j => (moebius i : ℝ)*(j:ℝ))] at h
  simpa only [mul_comm] using h

theorem pointwise (q N : ℕ) (hq : 0 < q) (hsq : Squarefree q) :
    |∑ d ∈ q.divisors.filter (fun d => d ∣ N), (d:ℝ)*(moebius (q/d):ℝ)| ≤ q.gcd N := by
  let g := q.gcd N
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have hgq : g ∣ q := Nat.gcd_dvd_left _ _
  have hfac : q/g*g = q := Nat.div_mul_cancel hgq
  have hcop : (q/g).Coprime g := Nat.coprime_of_squarefree_mul (by rwa [hfac])
  have hset : q.divisors.filter (fun d => d ∣ N) = g.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    exact ⟨fun h => ⟨Nat.dvd_gcd h.1.1 h.2, hg.ne'⟩,
      fun h => ⟨⟨dvd_trans h.1 hgq, hq.ne'⟩, dvd_trans h.1 (Nat.gcd_dvd_right q N)⟩⟩
  rw [hset]
  have heq : (∑ d ∈ g.divisors, (d:ℝ)*(moebius (q/d):ℝ)) =
      (moebius (q/g):ℝ) * (g.totient:ℝ) := by
    rw [← inversion g hg, mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdg := Nat.dvd_of_mem_divisors hd
    have hsplit : q/d = q/g*(g/d) := by rw [← Nat.mul_div_assoc _ hdg,hfac]
    rw [hsplit, isMultiplicative_moebius.map_mul_of_coprime (hcop.of_dvd_right (Nat.div_dvd_of_dvd hdg)), Int.cast_mul]
    ring
  rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) g.totient)]
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast (abs_moebius_le_one (n:=q/g)))).trans (by exact_mod_cast Nat.totient_le g)

end RamanujanColumn


theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanColumnSquareBudget : (by
  classical
  exact
    let c := fun (q N : ℕ) =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
        (d : ℝ)*(ArithmeticFunction.moebius (q/d) : ℝ)
    ∀ q : ℕ, 0 < q → Squarefree q → ∀ H : ℕ,
      (∑ N ∈ Finset.Icc 1 H, (c q N)^2) ≤ (H : ℝ)*(∑ d ∈ q.divisors, (d : ℝ))) := by
  classical
  intro c q hq hsq H
  have hset : Finset.Icc 1 H = Finset.Ioc 0 H := by ext n; simp only [mem_Icc,mem_Ioc]; omega
  rw [hset, Finset.mul_sum]
  calc
    _ ≤ ∑ N ∈ Ioc 0 H, ∑ d ∈ q.divisors, (if d ∣ N then (d:ℝ)^2 else 0) := by
      apply sum_le_sum
      intro N _
      have hp : |c q N| ≤ (q.gcd N:ℝ) := RamanujanColumn.pointwise q N hq hsq
      have hg : q.gcd N ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩
      have hh := Finset.single_le_sum (f := fun d : ℕ => if d ∣ N then (d:ℝ)^2 else 0)
        (fun d _ => ite_nonneg (sq_nonneg _) le_rfl) hg
      rw [if_pos (Nat.gcd_dvd_right q N)] at hh
      apply le_trans _ hh
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2
    _ = ∑ d ∈ q.divisors, ∑ N ∈ Ioc 0 H, (if d ∣ N then (d:ℝ)^2 else 0) := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
      have h : (↑(H/d):ℝ)*d ≤ H := by exact_mod_cast Nat.div_mul_le_self H d
      nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) d)]

end LaplaceMajorModelPackage
