import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.SquareBridge

open Finset
namespace Estermann
noncomputable section

theorem diagonal_sum_le (f M : ℕ) :
    ∑ n ∈ Icc 1 M, (diagonal (n+f)).card ≤ (M+f).sqrt := by
  let roots := Icc 1 (M+f).sqrt
  have fiber (n : ℕ) (hn : n ∈ Icc 1 M) :
      (diagonal (n+f)).card = (roots.filter fun x => x*x-f = n).card := by
    obtain ⟨hpos,hmax⟩ := mem_Icc.mp hn
    apply card_nbij' Prod.fst (fun x => (x,x))
    · rintro ⟨x,y⟩ hxy
      obtain ⟨ha,h⟩ := mem_filter.mp hxy
      change x=y at h
      subst y
      have hx := Nat.left_ne_zero_of_mem_divisorsAntidiagonal ha
      have he := (Nat.mem_divisorsAntidiagonal.mp ha).1
      change x*x = n+f at he
      change x ∈ roots.filter (fun z => z*z-f=n)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr (by omega)⟩,by omega⟩
    · intro x hx
      have he := (mem_filter.mp hx).2
      have hp : x*x=n+f := by omega
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hp,by omega⟩,rfl⟩
    · rintro ⟨x,y⟩ hxy
      have h := (mem_filter.mp hxy).2
      change x=y at h
      change (x,x)=(x,y)
      rw [h]
    · exact fun _ _ => rfl
  rw [sum_congr rfl fiber, sum_card_fiberwise_eq_card_filter roots (Icc 1 M) (fun x => x*x-f)]
  simpa [roots, Nat.card_Icc] using
    (card_filter_le roots (fun x => x*x-f ∈ Icc 1 M))

theorem square_difference (f M : ℕ) :
    4 * (∑ q ∈ Icc 1 M.sqrt, (points q f M : ℝ)) - correlation f M =
      ∑ n ∈ Icc 1 M,
        (((diagonal n).card : ℝ) * (2 * ((smallPairs (n+f)).card : ℝ)) +
        (n.divisors.card : ℝ) * (diagonal (n+f)).card) := by
  have hs : (∑ q ∈ Icc 1 M.sqrt, (points q f M : ℝ)) =
      ∑ n ∈ Icc 1 M, ((smallPairs n).card : ℝ) * (smallPairs (n+f)).card := by
    exact_mod_cast points_sum f M
  rw [hs, correlation, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  have h (j : ℕ) : (j.divisors.card : ℝ) + (diagonal j).card = 2 * (smallPairs j).card := by
    exact_mod_cast hyperbola j
  nlinarith only [congrArg (fun x : ℝ => x * (2 * ((smallPairs (n+f)).card : ℝ))) (h n),
    congrArg (fun x : ℝ => (n.divisors.card : ℝ) * x) (h (n+f))]

private theorem small_card_le (n : ℕ) : (smallPairs n).card ≤ n.divisors.card := by
  calc
    _ ≤ n.divisorsAntidiagonal.card := card_filter_le _ _
    _ = _ := by rw [← Nat.map_div_right_divisors, card_map]

/-- All square corrections are controlled by a single divisor bound, since a
positive square contributes exactly once to the unweighted diagonal sum. -/
theorem square_correction (f : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      |correlation f M - 4 * (∑ q ∈ Icc 1 M.sqrt, (points q f M : ℝ))| ≤
        C * (M : ℝ)^(3/4 : ℝ) := by
  obtain ⟨A,hA,hτ⟩ := Estermann.card_divisors_for_estermann
    (by norm_num : (0:ℝ) < 1/4)
  refine ⟨3*A*(1+(f:ℝ))^(3/4:ℝ),by positivity,?_⟩
  intro M hM
  let X : ℝ := M+f
  let D : ℝ := A*X^(1/4:ℝ)
  have hX : 0 < X := by dsimp [X]; exact_mod_cast (show 0<M+f by omega)
  have hD : 0 ≤ D := mul_nonneg hA.le (Real.rpow_nonneg hX.le _)
  have tau (j : ℕ) (hj : 1 ≤ j) (hmax : j ≤ M+f) : (j.divisors.card : ℝ) ≤ D := by
    refine (hτ j hj).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp [X]; exact_mod_cast hmax) (by norm_num)
  have hpos := sum_nonneg (s:=Icc 1 M) (f:=fun n : ℕ =>
      ((diagonal n).card:ℝ)*(2*((smallPairs (n+f)).card:ℝ))+
      (n.divisors.card:ℝ)*(diagonal (n+f)).card) (fun _ _ => by positivity)
  rw [abs_sub_comm, square_difference, abs_of_nonneg hpos]
  have hsum (g : ℕ) :
      ∑ n ∈ Icc 1 M, ((diagonal (n+g)).card:ℝ) ≤ ((M+g).sqrt:ℝ) := by
    exact_mod_cast diagonal_sum_le g M
  have hs0 : ∑ n ∈ Icc 1 M, ((diagonal n).card:ℝ) ≤ ((M+f).sqrt:ℝ) := by
    have h := hsum 0
    simp only [Nat.add_zero] at h
    refine h.trans ?_
    exact_mod_cast Nat.sqrt_le_sqrt (show M ≤ M+f by omega)
  have hs1 := hsum f
  have hS : ((M+f).sqrt : ℝ) ≤ X^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by positivity) hX.le).2
    dsimp [X]
    exact_mod_cast Nat.sqrt_le' (M+f)
  calc
    _ ≤ ∑ n ∈ Icc 1 M, (((diagonal n).card:ℝ)*(2*D) + D*(diagonal (n+f)).card) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨h1,h2⟩ := mem_Icc.mp hn
      have hτ0 := tau n h1 (by omega)
      have hτ1 := tau (n+f) (by omega) (by omega)
      have hsmall : ((smallPairs (n+f)).card:ℝ) ≤ D :=
        le_trans (by exact_mod_cast small_card_le (n+f)) hτ1
      gcongr
    _ ≤ 3*D*(((M+f).sqrt):ℝ) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_right hs0 (mul_nonneg (by norm_num : (0:ℝ)≤2) hD),
        mul_le_mul_of_nonneg_left hs1 hD]
    _ ≤ 3*D*X^(1/2:ℝ) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 3*A*X^(3/4:ℝ) := by
      dsimp only [D]
      rw [show (3/4 : ℝ) = 1/4 + 1/2 by norm_num, Real.rpow_add hX]
      ring
    _ ≤ 3*A*((M:ℝ)*(1+(f:ℝ)))^(3/4 : ℝ) := by
      have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
      have hle : X ≤ (M:ℝ)*(1+(f:ℝ)) := by
        dsimp [X]
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg f)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX.le hle (by norm_num)) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

end
end Estermann
