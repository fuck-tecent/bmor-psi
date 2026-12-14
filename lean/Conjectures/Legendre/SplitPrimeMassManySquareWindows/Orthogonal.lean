import Mathlib.Algebra.BigOperators.Field
import Conjectures.Legendre.SplitPrimeMassManySquareWindows.Weights

noncomputable section
namespace ModFiveSieve
open ArithmeticFunction Finset

variable {s : BoundingSieve} {u d e : ℕ}

lemma mobiusSum (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have h : (∑ d ∈ n.divisors, moebius d) = if n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  exact_mod_cast h

lemma orth {k x : ℕ} (hk : k ∈ dom s u) (hx : x ∈ dom s u) :
    (∑ d ∈ (dom s u).filter (k ∣ ·), if d ∣ x then (moebius d : ℝ) else 0) =
      if x = k then (moebius k : ℝ) else 0 := by
  by_cases hkx : k ∣ x
  · obtain ⟨m, rfl⟩ := hkx
    have hk0 := (sf hk).ne_zero.bot_lt
    have hm := Nat.coprime_of_squarefree_mul (sf hx)
    have he : k*m = k ↔ m = 1 := by
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hk0 (h.trans (mul_one k).symm), fun h => by rw [h, mul_one]⟩
    have hm0 : m ≠ 0 := right_ne_zero_of_mul (sf hx).ne_zero
    rw [← sum_filter]
    calc
      _ = (moebius k : ℝ) * ∑ t ∈ m.divisors, (moebius t : ℝ) := by
        rw [mul_sum]
        symm
        refine sum_bij (fun t _ => k*t) ?_ ?_ ?_ ?_
        · intro t ht
          have htm := Nat.mul_dvd_mul_left k (Nat.mem_divisors.mp ht).1
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub hx htm,dvd_mul_right _ _⟩,htm⟩
        · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hk0 h
        · intro d hd
          obtain ⟨hd, hdm⟩ := mem_filter.mp hd
          obtain ⟨t,rfl⟩ := (mem_filter.mp hd).2
          exact ⟨t,Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mul_dvd_mul_left hk0 hdm),hm0⟩,rfl⟩
        · intro t ht
          rw [isMultiplicative_moebius.map_mul_of_coprime
            (hm.of_dvd_right (Nat.mem_divisors.mp ht).1), Int.cast_mul]
      _ = _ := by rw [mobiusSum]; simp [he, mul_ite]
  · rw [ite_eq_right (show x ≠ k by rintro rfl; exact hkx dvd_rfl)]
    exact sum_eq_zero fun d hd => ite_eq_right (fun h => hkx ((mem_filter.mp hd).2.trans h))

def diagonal (s : BoundingSieve) (u k : ℕ) : ℝ :=
  ∑ d ∈ (dom s u).filter (k ∣ ·), s.nu d * wt s u d

lemma diagonal_eq {k : ℕ} (hk : k ∈ dom s u) (hu : 1 ≤ u) :
    diagonal s u k = (moebius k : ℝ) * s.selbergTerms k / total s u := by
  calc
    _ = ∑ d ∈ (dom s u).filter (k ∣ ·), ∑ x ∈ dom s u,
        (if d ∣ x then (moebius d : ℝ) else 0) * s.selbergTerms x / total s u := by
      refine sum_congr rfl fun d hd => ?_
      have hn := npos (mem_filter.mp hd).1
      have hg := gpos s hu
      rw [wt, mass, mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split <;> field_simp
      <;> ring
    _ = _ := by
      rw [sum_comm]
      calc
        _ = ∑ x ∈ dom s u, if x = k then (moebius k : ℝ) * s.selbergTerms x / total s u else 0 := by
          refine sum_congr rfl fun x hx => ?_
          rw [← sum_div, ← sum_mul, orth hk hx]
          split <;> simp
        _ = _ := by simp [hk]

lemma kernel_eq (hd : d ∈ dom s u) (_he : e ∈ dom s u) :
    s.nu (Nat.lcm d e) =
      s.nu d * s.nu e * ∑ k ∈ dom s u,
        if k ∣ d ∧ k ∣ e then (s.selbergTerms k)⁻¹ else 0 := by
  have ht := sub hd (Nat.gcd_dvd_left d e)
  rw [s.nu_mult.map_lcm (npos ht).ne', div_eq_mul_inv,
    BoundingSieve.nu_inv_eq_sum_divisors_inv_selbergTerms (dvdP ht)]
  congr 1
  simp only [Nat.dvd_gcd_iff]
  symm
  apply sum_subset (filter_subset _ _)
  intro k hk hn
  exact ite_eq_right fun h => hn (sub hd h.1)

lemma optimum (s : BoundingSieve) (hu : 1 ≤ u) :
    (∑ d ∈ dom s u, ∑ e ∈ dom s u, wt s u d * wt s u e * s.nu (Nat.lcm d e)) =
      1 / total s u := by
  let z := fun k d => if k ∣ d then s.nu d * wt s u d else 0
  calc
    _ = ∑ d ∈ dom s u, ∑ e ∈ dom s u, ∑ k ∈ dom s u,
        (s.selbergTerms k)⁻¹ * z k d * z k e := by
      refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
      rw [kernel_eq hd he, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k ∣ d <;> by_cases g : k ∣ e <;> simp [z,h,g] <;> ring
    _ = ∑ k ∈ dom s u, (s.selbergTerms k)⁻¹ * (diagonal s u k)^2 := by
      simp only [diagonal, sum_filter, sq, ← mul_assoc, sum_mul, mul_sum, z]
      conv_lhs => enter [2, d]; rw [sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ dom s u, s.selbergTerms k / total s u ^ 2 := by
      refine sum_congr rfl fun k hk => ?_
      have hsq : (moebius k : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree (sf hk)
      rw [diagonal_eq hk hu, div_pow, mul_pow, hsq]
      have hp := wpos hk
      have hg := gpos s hu
      field_simp
    _ = _ := by
      rw [← sum_div]
      change total s u / total s u ^ 2 = _
      have hg := gpos s hu
      field_simp
end ModFiveSieve
