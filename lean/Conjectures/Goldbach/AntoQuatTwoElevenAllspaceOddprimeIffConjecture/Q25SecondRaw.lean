import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25PowerCut
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25RightClass
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25SelbergApplied

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,5,10).

namespace Q25
open Q25MaxCore Finset Filter ArithmeticFunction
open scoped Classical
noncomputable section

def APbudget (D A N H : ℕ) (U K C : ℝ) : ℝ :=
  (H:ℝ) * (U * (K * Real.sqrt (6*(D*N):ℝ))) +
    Real.sqrt ((5*(N:ℝ)*U^2) *
      (C * (↑(D*A*H) : ℝ) * (selbergScale D N : ℝ) *
        (Real.log (4 * (selbergScale D N : ℝ) + 2)) ^ 6))

lemma centeringBounds (D r N H q n t : ℕ) (c : ℤ)
    (h0 : 1000 ≤ D*N) (hc : 100*c.natAbs ≤ D*N)
    (hh : 100*(r*(H+1)) ≤ D*N) (hq : 100*(r*q) ≤ D*N)
    (hi : 3*(N:ℤ) ≤ 4*(n:ℤ) ∧ (n:ℤ) ≤ 5*(N:ℤ)) (ht : t ≤ H) :
    (↑(r*q) : ℤ) < c + (D:ℤ)*n - (r:ℤ)*t ∧
      c + (D:ℤ)*n - (r:ℤ)*t ≤ (↑(6*(D*N) : ℕ) : ℤ) := by
  have hlo : 3*(↑(D*N) : ℤ) ≤ 4*((D:ℤ)*n) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hi.1 (Int.natCast_nonneg D)]
  have hhi : (D:ℤ)*n ≤ 5*(↑(D*N) : ℤ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hi.2 (Int.natCast_nonneg D)]
  have ht' : (r:ℤ)*t ≤ (↑(r*(H+1)) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left r (ht.trans (Nat.le_succ H))
  have ht0 : 0 ≤ (r:ℤ)*t := by positivity
  omega

set_option maxHeartbeats 900000 in
theorem secondRaw :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 < C ∧ ∀ (P : Params) (N H q i j : ℕ) (U : ℝ) (u : ℕ → ℂ),
      0 < q → 0 < H → 1000 ≤ P.D*N → 100*P.c'.natAbs ≤ P.D*N →
      100*(P.D*P.A*(H+1)) ≤ P.D*N → 100*(P.D*P.A*q) ≤ P.D*N → 0 ≤ U →
      (∀ n ∈ Ioc (3*N/4) (5*N), ‖u n‖ ≤ U) →
      ‖∑ n ∈ (Ioc (3*N/4) (5*N)).filter (fun n : ℕ => (n:ZMod q) = i), u n *
        ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t:ZMod q)=j),
            (θ (P.c' + (P.D:ℤ)*((n:ℤ) - (P.A:ℤ)*t)) : ℂ)) -
          (if IsUnit ((P.c'+(P.D:ℤ)*((i:ℤ)-(P.A:ℤ)*j) : ℤ) : ZMod (P.D*P.A*q)) then
            (P.D:ℂ)*P.A*H/(P.D*P.A*q).totient else 0))‖ ≤
        APbudget P.D P.A N H U K C := by
  obtain ⟨C,hC,hS⟩ := shortProgressionMoment_window
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|K|, C, abs_nonneg _, hC, ?_⟩
  intro P N H q i j U u hq0 hH h0 hc hh hq hU hu
  let I := (Ioc (3*N/4) (5*N)).filter (fun n : ℕ => (n:ZMod q) = i)
  let J := (Icc 1 H).filter (fun t : ℕ => (t:ZMod q)=j)
  let V := 6*(P.D*N)
  let b := fun (n t : ℕ) => P.c' + (P.D:ℤ)*n - (↑(P.D*P.A):ℤ)*t
  have b_eq (n t : ℕ) : b n t = P.c' + (P.D:ℤ)*((n:ℤ) - (P.A:ℤ)*t) := by
    unfold b
    push_cast
    ring
  have hi (n) (hn : n ∈ I) : 3*(N:ℤ) ≤ 4*(n:ℤ) ∧ (n:ℤ) ≤ 5*(N:ℤ) := by
    have := mem_Ioc.mp (mem_filter.mp hn).1
    omega
  have hr := Nat.mul_pos P.hD P.hA
  have hmo := Nat.mul_pos hr hq0
  have : NeZero q := ⟨hq0.ne'⟩
  have : NeZero (P.D*P.A*q) := ⟨hmo.ne'⟩
  have hb (t) (ht : t ∈ J) (n) (hn : n ∈ I) :
      (↑(P.D*P.A*q) : ℤ) < b n t ∧ b n t ≤ V :=
    centeringBounds P.D (P.D*P.A) N H q n t _ h0 hc hh hq (hi n hn)
      (mem_Icc.mp (mem_filter.mp ht).1).2
  have hub : ∀ n ∈ I, ‖u n‖ ≤ U := fun n hn => hu n (mem_filter.mp hn).1
  have hu' (n t : ℕ) (hn : n ∈ I) (ht : (t:ZMod q)=j) :
      IsUnit ((b n t : ℤ) : ZMod (P.D*P.A*q)) ↔
        IsUnit ((P.c'+(P.D:ℤ)*((i:ℤ)-(P.A:ℤ)*j) : ℤ) : ZMod (P.D*P.A*q)) := by
    rw [b_eq]
    exact right_unit P (mem_filter.mp hn).2 ht
  simp_rw [← b_eq]
  split
  next h =>
    rw [b_eq] at h
    have hsel := hS P.D (P.D*P.A) q P.c' N H j I P.hD hr hH h0 hc hh (by omega)
      (fun n hn => (hu' n j hn rfl).mpr h) hi
    have hpp := primePower_cut (I := I) (J := J) (V := V) u hU hub b
      (fun t _ n _ m _ he => Nat.cast_injective (R := ℤ)
        (base_inj P.hD P.c' (sub_left_inj.mp he)))
      (fun t ht n hn => ⟨lt_trans (by exact_mod_cast hmo) (hb t ht n hn).1, (hb t ht n hn).2⟩)
    have hJ : (J.card:ℝ) ≤ H := by
      have hj := card_filter_le (Icc 1 H) (fun t : ℕ => (t:ZMod q)=j)
      rw [Nat.card_Icc] at hj
      exact_mod_cast (show J.card ≤ H by unfold J; omega)
    have hI : (I.card:ℝ) ≤ 5*N := by
      have hi' := card_filter_le (Ioc (3*N/4) (5*N)) (fun n : ℕ => (n:ZMod q) = i)
      rw [Nat.card_Ioc] at hi'
      exact_mod_cast (show I.card ≤ 5*N by unfold I; omega)
    have hU2 : (∑ n ∈ I, ‖u n‖^2) ≤ 5*(N:ℝ)*U^2 := by
      refine (sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hub n hn) 2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hI (sq_nonneg _)
    let e := fun n => (∑ t ∈ J, vonMangoldt (b n t).toNat) -
       (↑(P.D*P.A*H) : ℝ)/(P.D*P.A*q).totient
    have hwt := weightedError I u e _ hsel
    refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) ?_))
      ((norm_add_le _ _).trans (add_le_add (hpp.trans ?_) (Real.le_sqrt_of_sq_le
        (hwt.trans (mul_le_mul_of_nonneg_right hU2 (by positivity))))))
    · rw [← sum_add_distrib]
      apply sum_congr rfl
      intro n _
      dsimp only [e]
      push_cast
      ring
    · have hpsi : Chebyshev.psi V - Chebyshev.theta V ≤ |K| * Real.sqrt (6*(P.D*N):ℝ) := by
        have hV : (V:ℝ) = 6*(P.D*N) := by unfold V; push_cast; rfl
        rw [← hV]
        exact (hK _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpsi hU)
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hJ (by positivity))
  next h =>
    rw [b_eq] at h
    have hz (n) (hn : n ∈ I) : ∑ t ∈ J, (θ (b n t) : ℂ) = 0 := by
      apply sum_eq_zero
      intro t ht
      rw [theta_zero_nonunit hmo (hb t ht n hn).1
        ((hu' n t hn (mem_filter.mp ht).2).not.mpr h), Complex.ofReal_zero]
    have hs : ∑ n ∈ I, u n * ((∑ t ∈ J, (θ (b n t) : ℂ)) - 0) = 0 := by
      apply sum_eq_zero
      intro n hn
      rw [hz n hn, sub_zero, mul_zero]
    rw [hs, norm_zero]
    unfold APbudget
    positivity
end
end Q25
