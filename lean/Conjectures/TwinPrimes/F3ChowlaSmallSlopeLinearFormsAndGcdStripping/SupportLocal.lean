import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Conjectures.TwinPrimes.F3ChowlaWronskianFrobeniusBasisAndShortBoxDual
import Conjectures.TwinPrimes.F3ChowlaTwoGroupWitnessVarianceAndSharedPrimes
import Conjectures.Goldbach.TgfqtLong.Stepanov
import Conjectures.TwinPrimes.FqtPelletDerivativeFiber
import Conjectures.TwinPrimes.F3ChowlaLinWanLaurentTorusAndJetFourier

/- CubicChar -/
namespace Chowla02
open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem quad_cube (u : F) : quadraticChar F (u^3) = quadraticChar F u := by
  by_cases hu : u = 0
  · simp [hu]
  rw [pow_succ, map_mul, quadraticChar_sq_one' hu, one_mul]

theorem quad_cubic_shift (hF : ringChar F = 3) (A B : F) (hB : B ≠ 0) :
    ∃ t : F, ∀ w : F, quadraticChar F (A + B*w^3) =
      quadraticChar F B * quadraticChar F (w+t) := by
  obtain ⟨t, ht, _⟩ := (cubicPart F hF).2 A B hB
  exact ⟨t, fun w => by rw [ht, map_mul, quad_cube]⟩

theorem quad_abs_le_one (x : F) : |(quadraticChar F x : ℝ)| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

/-- Removing a square factor loses at most one unit for each distinct
root of that square. A zero of the odd factor needs no special case. -/
theorem quad_remove_square (f g : F → F) (D : Finset F)
    (hD : ∀ x, g x = 0 → x ∈ D) :
    |∑ x : F, (quadraticChar F (f x * (g x)^2) : ℝ)| ≤
      |∑ x : F, (quadraticChar F (f x) : ℝ)| + D.card := by
  let e := fun x => (quadraticChar F (f x * (g x)^2) : ℝ) - quadraticChar F (f x)
  have he (x : F) (hx : g x ≠ 0) : e x = 0 := by
    simp only [e, map_mul, quadraticChar_sq_one' hx, mul_one, sub_self]
  have he' : ∑ x : F, e x = ∑ x ∈ D, e x :=
    (sum_subset (subset_univ D) fun x _ hx => he x fun hg => hx (hD x hg)).symm
  have hb : |∑ x : F, e x| ≤ (D.card : ℝ) := by
    rw [he']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt (x : F) (_ : x ∈ D) : |e x| ≤ 1 := by
      by_cases hx : g x = 0
      · simpa [e, hx] using quad_abs_le_one (f x)
      simp [he x hx]
    simpa using sum_le_card_nsmul D (fun x => |e x|) 1 hpt
  have hid : ∑ x : F, (quadraticChar F (f x * (g x)^2) : ℝ) =
      (∑ x : F, (quadraticChar F (f x) : ℝ)) + ∑ x : F, e x := by
    unfold e
    rw [sum_sub_distrib]
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hb)

theorem quad_cube_scale (c : F) (f : F → F) :
    |∑ x : F, (quadraticChar F (c * (f x)^3) : ℝ)| ≤
      |∑ x : F, (quadraticChar F (f x) : ℝ)| := by
  simp only [map_mul, quad_cube, Int.cast_mul, ← mul_sum, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (quad_abs_le_one c)

end Chowla02

/- CommunityBridge -/
namespace Chowla02
open Polynomial Finset

/-- After discarding even multiplicities, only distinct odd roots remain.
This is a complete local sum and does not assert a short interval bound. -/
theorem complete_cubic_sum {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F = 3) (c : F) (g : F → F) (U D : Finset F)
    (hU : U.Nonempty) (hD : ∀ x, g x = 0 → x ∈ D) :
    |∑ x : F, (quadraticChar F (c * (∏ y ∈ U, (x-y))^3 * g x^2) : ℝ)| ≤
      16 * (U.card : ℝ) * Real.sqrt (Fintype.card F) + D.card := by
  have hsq := TgfqtLongProof.Stepanov.FiniteField.abs_sum_quadraticChar_prod_sub_le
    (by omega : ringChar F ≠ 2) hU
  let f (x : F) := ∏ y ∈ U, (x-y)
  exact (quad_remove_square (fun x => c * (f x)^3) g D hD).trans
    (add_le_add ((quad_cube_scale c f).trans hsq) le_rfl)

noncomputable def pack3 (a b c : R3) := a^3 + X*b^3 + X^2*c^3

/-- Produce a Wronskian for any primitive packed polynomial. -/
theorem primitive_pack_exists (z₀ z₁ z₂ : R3)
    (hz : ∀ d : R3, d ∣ z₀ → d ∣ z₁ → d ∣ z₂ → IsUnit d) :
    ∃ L K : R3, W L K = pack3 z₀ z₁ z₂ := by
  have T := Conjectures.TwinPrimes.F3ChowlaWronskianFrobeniusBasisAndShortBoxDual
  obtain ⟨B, _, he₀, he₁, he₂, _, _⟩ := T.2.2.2 R3 z₀ z₁ z₂ hz
  refine ⟨pack3 (B 0 1) (B 1 1) (B 2 1), pack3 (B 0 2) (B 1 2) (B 2 2), ?_⟩
  have he := (T.1 (B 0 1) (B 1 1) (B 2 1) (B 0 2) (B 1 2) (B 2 2)).2
  rw [he₀, he₁, he₂] at he
  exact he

/-- At a shared irreducible factor both raw pairs lie on the same
projective line. Descend the field statement back to divisibility. -/
theorem shared_prime_dvd {P : R3} (hi : Irreducible P)
    (c d u v R S : R3) (ha : P ∣ c^3*R + d^3*S)
    (hb : P ∣ u^3*R + v^3*S) (hn : ¬ P ∣ R ∨ ¬ P ∣ S) :
    P ∣ c*v-u*d := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  have hc : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P)).injective 3
  have h3 := ringChar.eq (AdjoinRoot P) 3
  let f := AdjoinRoot.mk P
  have h := (Conjectures.TwinPrimes.F3ChowlaTwoGroupWitnessVarianceAndSharedPrimes.2.1.2
    (AdjoinRoot P) (f c) (f d) (f u) (f v) (f R) (f S) h3).1
  have ha' := (AdjoinRoot.mk_eq_zero (f := P)).mpr ha
  have hb' := (AdjoinRoot.mk_eq_zero (f := P)).mpr hb
  rw [map_add, map_mul, map_pow, map_mul, map_pow] at ha' hb'
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_mul, map_mul]
  refine h ⟨ha', hb', ?_⟩
  exact hn.imp (fun h0 h1 => h0 (AdjoinRoot.mk_eq_zero.mp h1))
    (fun h0 h1 => h0 (AdjoinRoot.mk_eq_zero.mp h1))

end Chowla02

/- PelletMu -/
namespace Chowla02

open Polynomial UniqueFactorizationMonoid
open scoped Classical

/-- The community support counts monic irreducible divisors once. The
normalized factors in the problem carry their full multiplicities. -/
theorem pellet_support_eq {f : R3} (hf : f ≠ 0) :
    FqtBezoutUnitsAndProgressionAvgAux.primes f = (normalizedFactors f).toFinset := by
  ext p
  rw [FqtBezoutUnitsAndProgressionAvgAux.mem_primes_iff hf, Multiset.mem_toFinset,
    Polynomial.mem_normalizedFactors_iff hf]
  exact and_left_comm

variable {mu : R3 → ℤ}

/-- The two definitions agree also at zero and on nonmonic polynomials. -/
theorem mu_eq_fqtPellet_all (hmu : IsMobius3 mu) (f : R3) :
    mu f = FqtPellet.mu f := by
  unfold FqtPellet.mu
  by_cases hs : Squarefree f
  · have hn := hs.ne_zero
    have hd := (squarefree_iff_nodup_normalizedFactors hn).mp hs
    rw [ite_eq_left hs, ((hmu f).2 hn).1 hs, pellet_support_eq hn,
      Multiset.toFinset_card_of_nodup hd]
  · rw [ite_eq_right hs]
    by_cases hf : f = 0
    · exact (hmu f).1 hf
    · exact ((hmu f).2 hf).2 hs

theorem mu_eq_fqtPellet (hmu : IsMobius3 mu) :
    ∀ f : R3, f.Monic → mu f = FqtPellet.mu f :=
  fun f _ => mu_eq_fqtPellet_all hmu f

private theorem odd_card_three : Odd (Fintype.card (ZMod 3)) := by
  rw [ZMod.card]
  exact ⟨1, rfl⟩

/-- Pellet's discriminant formula for the exact Möbius convention in Task 02. -/
theorem mu_pellet (hmu : IsMobius3 mu) (f : R3) (hf : f.Monic) :
    mu f = (-1 : ℤ) ^ f.natDegree * quadraticChar (ZMod 3) f.discr :=
  (mu_eq_fqtPellet hmu f hf).trans (FqtPellet.pellet odd_card_three f hf)

/-- The first Hasse derivative agrees with the ordinary derivative, so the
community resultant identity uses exactly the axis appearing in the task. -/
theorem mu_pellet_W (hmu : IsMobius3 mu) {A f : R3}
    (hf : f.Monic) (hc : IsCoprime f A) :
    mu f = (-1 : ℤ) ^ f.natDegree * quadraticChar (ZMod 3)
      ((FqtPellet.eps (ZMod 3) f.natDegree * f.resultant (W A f)) / f.resultant A) := by
  rw [mu_pellet hmu f hf, FqtPellet.deriv_relation hf hc, W, hasseDeriv_one]

theorem mu_zero_of_W_zero (hmu : IsMobius3 mu) {A f : R3}
    (hf : f.Monic) (hc : IsCoprime f A) (hn : 1 ≤ f.natDegree) (hw : W A f = 0) :
    mu f = 0 := by
  rw [mu_eq_fqtPellet hmu f hf]
  apply FqtPellet.deriv_zero odd_card_three hf hc hn
  simpa only [W, hasseDeriv_one] using hw

end Chowla02

/- TorusSides -/
namespace Chowla02
open Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The second linear coefficient may be the only nonzero one.
Set v = s*t to reduce the phase to (κ/v + b*v)/s. -/
theorem second_linear_exact (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ b : K) :
    (∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s^2*t) + b*t)) =
      1 + (Fintype.card K : ℂ) * (((nz K).filter fun v => b*v^2 = -κ).card - (1:ℂ)) := by
  let z (v : K) := κ / v + b*v
  have hre (s : K) (hs : s ∈ nz K) :
      ∑ t ∈ nz K, ψ (κ / (s^2*t) + b*t) = ∑ v ∈ nz K, ψ (z v / s) := by
    have hs0 : s ≠ 0 := (mem_filter.mp hs).2
    refine sum_bij (fun t _ => s*t) ?_ ?_ ?_ ?_
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _, mul_ne_zero hs0 (mem_filter.mp ht).2⟩
    · exact fun _ _ _ _ h => mul_left_cancel₀ hs0 h
    · intro v hv
      exact ⟨v/s, mem_filter.mpr ⟨mem_univ _, div_ne_zero (mem_filter.mp hv).2 hs0⟩,
        mul_div_cancel₀ _ hs0⟩
    · intro t ht
      have ht0 : t ≠ 0 := (mem_filter.mp ht).2
      unfold z
      congr 1
      field_simp
  have hn : ((nz K).card : ℂ) = Fintype.card K - (1:ℂ) := by
    have he : nz K = univ.erase (0 : K) := by ext; simp [nz]
    rw [he, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hpt (v : K) (hv : v ∈ nz K) : (∑ s ∈ nz K, ψ (z v / s)) =
      (if b*v^2 = -κ then (Fintype.card K : ℂ) else 0) - 1 := by
    have hv0 : v ≠ 0 := (mem_filter.mp hv).2
    have hiff : z v = 0 ↔ b*v^2 = -κ := by
      unfold z
      field_simp
      constructor <;> intro h <;> linear_combination h
    by_cases h : z v = 0
    · simp [h, hiff.mp h, hn]
    · rw [ite_eq_right (mt hiff.mpr h),
        unpunct ψ hp (fun s => z v / s) (scalInv _ h) (by simp), zero_sub]
  rw [sum_congr rfl hre, sum_comm, sum_congr rfl hpt, sum_sub_distrib, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hn]
  ring

theorem second_linear_bound (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ b : K) (hb : b ≠ 0) :
    ‖∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s^2*t) + b*t)‖ ≤
      (Fintype.card K : ℝ) + 1 := by
  let E := (nz K).filter fun v => b*v^2 = -κ
  have hc : E.card ≤ 2 := by
    by_cases he : E.Nonempty
    · obtain ⟨v, hv⟩ := he
      have hev (u : K) (hu : u ∈ E) : b*u^2 = -κ := (mem_filter.mp hu).2
      refine le_trans (card_le_card (t := ({v,-v} : Finset K)) ?_) card_le_two
      intro u hu
      simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hb
        ((hev u hu).trans (hev v hv).symm)))
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hnorm : ‖(E.card : ℂ) - 1‖ ≤ 1 := by
    have hr : (E.card : ℝ) ≤ 2 := by exact_mod_cast hc
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) E.card], by linarith⟩
  rw [second_linear_exact ψ hp κ b]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_natCast, add_comm (1 : ℝ)]
  exact add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) hnorm) le_rfl

theorem first_linear_transpose (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ a : K) (ha : a ≠ 0) :
    ‖∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s*t^2) + a*s)‖ ≤
      (Fintype.card K : ℝ) + 1 := by
  rw [sum_comm]
  simpa only [mul_comm _ (_^2)] using second_linear_bound ψ hp κ a ha

/-- The estimate applies also when either linear coefficient vanishes. -/
theorem torus_uniform [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ a b : K) (hκ : κ ≠ 0) :
    ‖∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s^2*t) + a*s + b*t)‖ ≤
      4 * (Fintype.card K : ℝ) := by
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul, add_zero]
    exact (oneSide ψ hp κ a hκ).trans (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card K)])
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, add_zero]
    refine (second_linear_bound ψ hp κ b hb).trans ?_
    have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    linarith
  exact fullBound ψ hp κ a b hκ ha hb

end Chowla02

/- Local source credit: Chowla02, Task02Local.lean. The proof text is included here. -/
