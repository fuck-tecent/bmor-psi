import Mathlib

namespace KcShortRectangle

open Polynomial

section Roots

variable {I R : Type*} [CommRing R] [IsDomain R]

/-- A finite set injected into the zero set of a nonzero polynomial is bounded by its degree. -/
theorem card_le_degree_of_zeros {S : Finset I} {x : I → R} {P : R[X]}
    (hx : Set.InjOn x (↑S : Set I)) (hP : P ≠ 0)
    (hzero : ∀ a ∈ S, P.eval (x a) = 0) :
    S.card ≤ P.natDegree := by
  classical
  calc
    S.card ≤ P.roots.toFinset.card :=
      Finset.card_le_card_of_injOn x (fun a ha =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr
          (hzero a ha))) hx
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _

end Roots

section IntegerRelation

variable {I : Type*}

/-- For a nonconstant denominator, each permitted denominator value divides the nonzero
Bézout constant. Each signed divisor occurs on at most `A.natDegree` first coordinates. -/
theorem card_le_signed_divisors_of_bezout (S : Finset I) (x y : I → ℤ)
    (A B U V : ℤ[X]) (D : ℤ) (hD : D ≠ 0) (hA : 0 < A.natDegree)
    (hx : Set.InjOn x (↑S : Set I))
    (hrel : ∀ a ∈ S, A.eval (x a) * y a + B.eval (x a) = 0)
    (hbezout : A * U + B * V = C D) :
    S.card ≤ A.natDegree * D.divisors.card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := fun a => A.eval (x a)) (t := D.divisors) ?_ _ ?_
  · intro a ha
    have hAb : A.eval (x a) ∣ B.eval (x a) := by
      use -y a
      linarith [hrel a ha, mul_neg (A.eval (x a)) (y a)]
    have hev := congrArg (Polynomial.eval (x a)) hbezout
    simp only [eval_add, eval_mul, eval_C] at hev
    refine Int.mem_divisors.mpr ⟨?_, hD⟩
    rw [← hev]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hAb _)
  · intro d _hd
    have hnonzero : A - C d ≠ 0 := by
      intro he
      have he' : A = C d := sub_eq_zero.mp he
      simp [he'] at hA
    have hfiber := card_le_degree_of_zeros
      (S := S.filter (fun a => A.eval (x a) = d)) (P := A - C d) (x := x)
      (hx.mono (fun _ ha => (Finset.mem_filter.mp ha).1)) hnonzero
      (fun a ha => by simp [(Finset.mem_filter.mp ha).2])
    exact hfiber.trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))

/-- Rational coprimality produces the requisite integral certificate by the Sylvester map. -/
theorem card_le_signed_divisors_of_resultant (S : Finset I) (x y : I → ℤ)
    (A B : ℤ[X]) (hA : 0 < A.natDegree)
    (hcoprime : IsCoprime (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)))
    (hx : Set.InjOn x (↑S : Set I))
    (hrel : ∀ a ∈ S, A.eval (x a) * y a + B.eval (x a) = 0) :
    A.resultant B ≠ 0 ∧ S.card ≤ A.natDegree * (A.resultant B).divisors.card := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hD : A.resultant B ≠ 0 := by
    intro h
    have hm := congrArg (Int.castRingHom ℚ) h
    rw [map_zero, ← Polynomial.resultant_map_map] at hm
    have hz : (A.map (Int.castRingHom ℚ)).resultant (B.map (Int.castRingHom ℚ)) = 0 := by
      simpa only [Polynomial.natDegree_map_eq_of_injective hinj] using hm
    exact (Polynomial.resultant_eq_zero_iff.mp hz).2 hcoprime
  obtain ⟨U, V, -, -, hUV⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant A B le_rfl le_rfl (Or.inl hA.ne')
  exact ⟨hD, card_le_signed_divisors_of_bezout S x y A B U V _ hD hA hx hrel hUV⟩

/-- The signed divisor finset contains two copies of the positive divisors of the absolute value. -/
theorem card_signed_divisors (D : ℤ) : D.divisors.card = 2 * D.natAbs.divisors.card := by
  rw [Int.divisors, Finset.card_disjUnion]
  simp [two_mul]

end IntegerRelation

section ConstantDenominator

variable {I K : Type*} [CommRing K] [IsDomain K]

/-- In the constant-denominator case, the exceptional prime gives a nonzero polynomial
that vanishes at every first coordinate. The coprimality condition is only needed when
the integer denominator reduces to zero modulo that prime. -/
theorem card_le_of_constant_denominator (S : Finset I) (x y : I → K)
    (c root : K) (B L U : K[X]) (d : ℕ)
    (hx : Set.InjOn x (↑S : Set I))
    (hB : B.natDegree ≤ d) (hLdeg : L.natDegree ≤ 1) (hUdeg : U.natDegree ≤ 1)
    (hL : L ≠ 0) (hroot : L.eval root = 0) (hU : U.eval root ≠ 0)
    (hprimitive : c = 0 → B ≠ 0)
    (hrel : ∀ a ∈ S, c * y a + B.eval (x a) = 0)
    (hmod : ∀ a ∈ S, L.eval (x a) * y a = U.eval (x a)) :
    S.card ≤ d + 1 := by
  have habs : L * B + C c * U ≠ 0 := by
    by_cases hc : c = 0
    · simpa [hc] using mul_ne_zero hL (hprimitive hc)
    · intro he
      have hev := congrArg (Polynomial.eval root) he
      have hcu : c * U.eval root = 0 := by simpa [hroot] using hev
      exact mul_ne_zero hc hU hcu
  have hvanish (a : I) (ha : a ∈ S) : (L * B + C c * U).eval (x a) = 0 := by
    simp only [eval_add, eval_mul, eval_C]
    linear_combination L.eval (x a) * (hrel a ha) - c * (hmod a ha)
  refine (card_le_degree_of_zeros hx habs hvanish).trans
    ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  · refine natDegree_mul_le.trans ?_
    omega
  · refine natDegree_mul_le.trans ?_
    simp only [natDegree_C, zero_add]
    omega

variable {p : ℕ}

/-- If the first coordinates lie in a box of width strictly below `p`, reducing modulo
`p` preserves their distinctness. -/
theorem injOn_zmod_cast_of_small_differences (S : Finset I) (x : I → ℤ)
    (hx : Set.InjOn x (↑S : Set I))
    (hwidth : ∀ a ∈ S, ∀ b ∈ S, (x a - x b).natAbs < p) :
    Set.InjOn (fun a => (x a : ZMod p)) (↑S : Set I) := by
  intro a ha b hb hab
  apply hx ha hb
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x a) (x b) p).mp hab
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    (by simpa only [Int.natAbs_natCast] using hwidth b hb a ha)
  exact (sub_eq_zero.mp hz).symm

/-- The application of the constant-denominator argument to the original integer
relation and the nondegenerate congruence at a prime. -/
theorem card_le_of_integer_constant_denominator [Fact p.Prime]
    (S : Finset I) (x y : I → ℤ) (c : ℤ) (B : ℤ[X])
    (root : ZMod p) (L U : (ZMod p)[X]) (d : ℕ)
    (hx : Set.InjOn x (↑S : Set I))
    (hwidth : ∀ a ∈ S, ∀ b ∈ S, (x a - x b).natAbs < p)
    (hB : B.natDegree ≤ d) (hLdeg : L.natDegree ≤ 1) (hUdeg : U.natDegree ≤ 1)
    (hL : L ≠ 0) (hroot : L.eval root = 0) (hU : U.eval root ≠ 0)
    (hprimitive : (p : ℤ) ∣ c → ∃ j, ¬ (p : ℤ) ∣ B.coeff j)
    (hrel : ∀ a ∈ S, c * y a + B.eval (x a) = 0)
    (hmod : ∀ a ∈ S, L.eval (x a : ZMod p) * (y a : ZMod p) = U.eval (x a : ZMod p)) :
    S.card ≤ d + 1 := by
  let castZMod := Int.castRingHom (ZMod p)
  refine card_le_of_constant_denominator S (fun a => (x a : ZMod p))
    (fun a => (y a : ZMod p)) (c : ZMod p) root (B.map castZMod) L U d
    (injOn_zmod_cast_of_small_differences S x hx hwidth)
    (Polynomial.natDegree_map_le.trans hB) hLdeg hUdeg hL hroot hU ?_ ?_ hmod
  · intro hc hmap
    obtain ⟨j, hj⟩ := hprimitive ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc)
    have hcoeff := congrArg (fun P : (ZMod p)[X] => P.coeff j) hmap
    exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd (B.coeff j) p).mp
      (by simpa [castZMod] using hcoeff))
  · intro a ha
    change castZMod c * castZMod (y a) + (B.map castZMod).eval (castZMod (x a)) = 0
    rw [Polynomial.eval_map_apply, ← map_mul, ← map_add, hrel a ha, map_zero]

end ConstantDenominator

end KcShortRectangle
