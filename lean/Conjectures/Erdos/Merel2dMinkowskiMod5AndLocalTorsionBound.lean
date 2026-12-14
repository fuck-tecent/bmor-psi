import Mathlib

namespace Mink192

private theorem chooseTwo (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    p ∣ Nat.choose p 2 :=
  (Fact.out : Nat.Prime p).dvd_choose_self (by decide) hp3

private theorem valuationPart (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    ∀ j k : ℕ, 1 ≤ j → 2 ≤ k → k ≤ p →
      j + 1 < padicValNat p (Nat.choose p k) + k*j := by
  intro j k hj hk hkp
  rcases eq_or_lt_of_le hk with he | he
  · subst k
    have hv : 1 ≤ padicValNat p (Nat.choose p 2) := by
      rw [Nat.padicValNat_def]
      exact one_le_multiplicity_of_dvd (Nat.choose_pos hkp).ne' (chooseTwo p hp3)
    omega
  · have hm : 3 * j ≤ k * j := Nat.mul_le_mul_right j he
    omega

private theorem expandThird {R : Type} [Ring R] (B : R) (q : ℕ) :
    ∃ D : R, (1 + B)^q = 1 + (q : R)*B + (Nat.choose q 2 : R)*B^2 + B^3*D := by
  induction q with
  | zero =>
    exact ⟨0, by simp [Nat.choose]⟩
  | succ q ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨D + (Nat.choose q 2 : R) + B*D, ?_⟩
    have hc : Nat.choose q.succ 2 = q + Nat.choose q 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ q 1
    have h₁ : B * ((q : R) * B) = (q : R) * B^2 := by
      rw [← mul_assoc, ← (Nat.cast_commute q B).eq, mul_assoc, sq]
    have h₂ : B * ((Nat.choose q 2 : R) * B^2) = B^3 * (Nat.choose q 2 : R) := by
      rw [(Nat.cast_commute (Nat.choose q 2) (B^2)).eq, ← mul_assoc, pow_succ' B 2]
    rw [pow_succ' (1+B) q, hD, hc]
    simp only [Nat.cast_succ, Nat.cast_add]
    rw [add_mul (1 : R) B, one_mul, mul_add B, mul_add B, mul_add B, h₁, h₂]
    noncomm_ring


private theorem matDiv {R : Type} [CommRing R] {n : ℕ} (a b : R)
    (X Y : Matrix (Fin n) (Fin n) R)
    (hx : ∀ i j, a ∣ X i j) (hy : ∀ i j, b ∣ Y i j) :
    ∀ i j, a*b ∣ (X*Y) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => mul_dvd_mul (hx i k) (hy k j)

private theorem constMul {R : Type} [CommRing R] {n : ℕ} (a : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((a : Matrix (Fin n) (Fin n) R) * B) i j = (a : R) * B i j := by
  rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]

private theorem primePart (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    (q : ℕ) (hq : q.Prime) (n : ℕ) (A : Matrix (Fin n) (Fin n) (PadicInt p))
    (ht : A^q = 1) (hd : ∀ i j, (p : PadicInt p) ∣ (A - 1) i j) : A = 1 := by
  let B := A - 1
  obtain ⟨D,hD⟩ := expandThird B q
  have hB : 1 + B = A := by unfold B; abel
  rw [hB, ht] at hD
  have he : (q : Matrix (Fin n) (Fin n) (PadicInt p))*B =
      -((Nat.choose q 2 : Matrix (Fin n) (Fin n) (PadicInt p))*B^2 + B^3*D) := by
    apply eq_neg_of_add_eq_zero_left
    exact add_left_cancel (a := (1 : Matrix (Fin n) (Fin n) (PadicInt p)))
      (by rw [← add_assoc, ← add_assoc, ← hD, add_zero])
  have hentry (i j : Fin n) : (q : PadicInt p) * B i j =
      -((Nat.choose q 2 : PadicInt p)*(B^2) i j + (B^3*D) i j) := by
    simpa only [constMul, Matrix.neg_apply, Matrix.add_apply]
      using congrArg (fun X => X i j) he
  have step (k : ℕ) (hk : 1 ≤ k) (H : ∀ i j, (p : PadicInt p)^k ∣ B i j) :
      ∀ i j, (p : PadicInt p)^(k+1) ∣ B i j := by
    have hs : ∀ i j, (p : PadicInt p)^(k+k) ∣ (B^2) i j := by
      rw [pow_add, sq]
      exact matDiv _ _ B B H H
    have hc : ∀ i j, (p : PadicInt p)^(k+k+k) ∣ (B^3*D) i j := by
      have h3 : ∀ i j, (p : PadicInt p)^(k+k+k) ∣ (B^3) i j := by
        rw [pow_add, pow_succ B 2]
        exact matDiv _ _ _ _ hs H
      simpa only [mul_one] using matDiv _ 1 _ D h3 (fun _ _ => one_dvd _)
    intro i j
    by_cases h : p = q
    · subst q
      have hb : (p : PadicInt p) ∣ (Nat.choose p 2 : PadicInt p) :=
        Nat.cast_dvd_cast (chooseTwo p hp3)
      apply (mul_dvd_mul_iff_left (NeZero.ne (p : PadicInt p))).mp
      rw [hentry, dvd_neg, ← pow_succ']
      apply dvd_add
      · refine dvd_trans (pow_dvd_pow _ (show k+1+1 ≤ 1+(k+k) by omega)) ?_
        rw [pow_add, pow_one]
        exact mul_dvd_mul hb (hs i j)
      · exact dvd_trans (pow_dvd_pow _ (by omega : k+1+1 ≤ k+k+k)) (hc i j)
    · have hnd : ¬ (p : PadicInt p) ∣ (q : PadicInt p) := by
        intro hdq
        have h1 : (p : PadicInt p)^1 ∣ ((q : ℤ) : PadicInt p) := by simpa using hdq
        have h2 := (PadicInt.pow_p_dvd_int_iff 1 (q : ℤ)).mp h1
        rw [pow_one] at h2
        exact h ((Nat.dvd_prime_two_le hq (by omega : 2 ≤ p)).mp (by exact_mod_cast h2))
      apply PadicInt.prime_p.pow_dvd_of_dvd_mul_left _ hnd
      rw [hentry, dvd_neg]
      exact dvd_add (dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow _ (by omega : k+1 ≤ k+k)) (hs i j)) _)
        (dvd_trans (pow_dvd_pow _ (by omega : k+1 ≤ k+k+k)) (hc i j))
  have hfull (k : ℕ) : ∀ i j, (p : PadicInt p)^(k+1) ∣ B i j := by
    induction k with
    | zero => simpa only [zero_add, pow_one] using hd
    | succ k ih => exact step _ (by omega) ih
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  change B i j = 0
  by_contra hne
  have hle := (PadicInt.mem_span_pow_iff_le_valuation (B i j) hne
    ((B i j).valuation+1)).mp (Ideal.mem_span_singleton.mpr (hfull _ i j))
  exact Nat.not_succ_le_self _ hle

private theorem padicPart (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (PadicInt p)),
    (∃ m : ℕ, 1 ≤ m ∧ A^m = 1) → (∀ i j, (p : PadicInt p) ∣ (A - 1) i j) → A = 1 := by
  rintro n A ⟨m, hm, hA⟩ hd
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : m = 1
    · simpa only [he, pow_one] using hA
    obtain ⟨q, hq, d, hmd⟩ := Nat.exists_prime_and_dvd he
    have hpos : 1 ≤ d := by
      by_contra h
      have hz : d = 0 := by omega
      rw [hz, mul_zero] at hmd
      omega
    have hlt : d < m := by
      rw [hmd]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hq.one_lt hpos
    refine ih d hlt hpos (primePart p hp3 q hq n (A^d) ?_ ?_)
    · rw [← pow_mul, Nat.mul_comm d q, ← hmd, hA]
    · intro i j
      rw [← geom_sum_mul A d, Matrix.mul_apply]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hd k j) _

private theorem integralPart (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    (∃ m : ℕ, 1 ≤ m ∧ A^m = 1) → (∀ i j, (p : ℤ) ∣ (A - 1) i j) → A = 1 := by
  rintro n A ⟨m, hm, hA⟩ hd
  let φ : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) (PadicInt p) :=
    (Int.castRingHom (PadicInt p)).mapMatrix
  have he : φ A = 1 := by
    refine padicPart p hp3 n (φ A) ⟨m, hm, ?_⟩ ?_
    · rw [← map_pow, hA, map_one]
    · intro i j
      rw [← map_one φ, ← map_sub]
      change (p : PadicInt p) ∣ ((A - 1) i j : PadicInt p)
      obtain ⟨z, hz⟩ := hd i j
      exact ⟨(z : PadicInt p), by rw [hz, Int.cast_mul, Int.cast_natCast]⟩
  rw [← map_one φ] at he
  apply Matrix.ext
  intro i j
  apply Int.cast_injective (α := PadicInt p)
  exact congrArg (fun M : Matrix (Fin n) (Fin n) (PadicInt p) => M i j) he



private theorem atTwo :
(∀ n : ℕ, 1 ≤ n →
  let A : Matrix (Fin n) (Fin n) ℤ := -1
  A^2 = 1 ∧ (∀ i j, (2 : ℤ) ∣ (A - 1) i j) ∧ A ≠ 1) := by
  intro n hn A
  refine ⟨by simp [A, sq], ?_, ?_⟩
  · intro i j
    refine ⟨-((1 : Matrix (Fin n) (Fin n) ℤ) i j), ?_⟩
    rw [Matrix.sub_apply, show A = -1 by rfl, Matrix.neg_apply]
    ring
  · intro h
    let i : Fin n := ⟨0, hn⟩
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) h
    norm_num [A] at he

private theorem smallEnd :
(∀ (B V : Type) [DivisionRing B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
  4 ≤ Module.finrank ℚ B → 1 ≤ Module.finrank ℚ V → Module.finrank ℚ V ≤ 2 →
  IsEmpty (B →ₐ[ℚ] Module.End ℚ V)) := by
  intro B V _ _ _ _ _ _ hb hv hl
  refine ⟨fun f => ?_⟩
  obtain ⟨v, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hv
  let L : B →ₗ[ℚ] V := (LinearMap.applyₗ (R := ℚ) (M₂ := V) v).comp f.toLinearMap
  have hi : Function.Injective L := by
    intro x y he
    by_contra hxy
    have hzero : f (x - y) v = 0 := by
      change f x v = f y v at he
      rw [map_sub, LinearMap.sub_apply, he, sub_self]
    apply hne
    calc
      v = f ((x-y)⁻¹ * (x-y)) v := by
        rw [inv_mul_cancel₀ (sub_ne_zero.mpr hxy), map_one, one_apply_eq_self]
      _ = 0 := by rw [map_mul, mul_apply_eq_comp, hzero, map_zero]
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  omega

private theorem groupBound :
(∀ (G : Type) [AddCommGroup G] [Finite G] (M₂ M₃ : ℝ), 0 ≤ M₂ → 0 ≤ M₃ →
  (Nat.card {x : G // Odd (addOrderOf x)} : ℝ) ≤ M₂ →
  (Nat.card {x : G // ¬ 3 ∣ addOrderOf x} : ℝ) ≤ M₃ →
  (Nat.card G : ℝ) ≤ M₂ * M₃) := by
  intro G _ _ M₂ M₃ hM₂ _ h₂ h₃
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := G)).ne'
  have hc : Nat.Coprime (2^k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat).pow_left k
  have ha (x : G) : Odd (addOrderOf ((2^k : ℕ) • x)) := by
    apply hm.of_dvd_nat
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← mul_smul, Nat.mul_comm, ← he]
    exact card_nsmul_eq_zero'
  have hb (x : G) : ¬ 3 ∣ addOrderOf (m • x) := by
    have hd : addOrderOf (m • x) ∣ 2^k := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← mul_smul, ← he]
      exact card_nsmul_eq_zero'
    intro h
    exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow (dvd_trans h hd))
  let f : G → {x : G // Odd (addOrderOf x)} × {x : G // ¬ 3 ∣ addOrderOf x} :=
    fun x => (⟨(2^k : ℕ) • x, ha x⟩, ⟨m • x, hb x⟩)
  have hi : Function.Injective f := by
    intro x y h
    have hx : (2^k : ℕ) • x = (2^k : ℕ) • y := congrArg Subtype.val (congrArg Prod.fst h)
    have hy : m • x = m • y := congrArg Subtype.val (congrArg Prod.snd h)
    have hpow : addOrderOf (x-y) ∣ 2^k := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub, hx, sub_self]
    have hodd : addOrderOf (x-y) ∣ m := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub, hy, sub_self]
    have hg := Nat.dvd_gcd hpow hodd
    rw [hc.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hg
    exact sub_eq_zero.mp hg
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at hh
  exact le_trans (by exact_mod_cast hh)
    (mul_le_mul h₂ h₃ (Nat.cast_nonneg _) hM₂)

end Mink192

open Mink192 in
theorem Conjectures.Erdos.Merel2dMinkowskiMod5AndLocalTorsionBound : (
(∀ (p : ℕ) [Fact (Nat.Prime p)], 3 ≤ p →
  (∀ j k : ℕ, 1 ≤ j → 2 ≤ k → k ≤ p →
    j + 1 < padicValNat p (Nat.choose p k) + k*j) ∧
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    (∃ m : ℕ, 1 ≤ m ∧ A^m = 1) → (∀ i j, (p : ℤ) ∣ (A - 1) i j) → A = 1) ∧
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (PadicInt p)),
    (∃ m : ℕ, 1 ≤ m ∧ A^m = 1) → (∀ i j, (p : PadicInt p) ∣ (A - 1) i j) → A = 1)) ∧
(∀ n : ℕ, 1 ≤ n →
  let A : Matrix (Fin n) (Fin n) ℤ := -1
  A^2 = 1 ∧ (∀ i j, (2 : ℤ) ∣ (A - 1) i j) ∧ A ≠ 1) ∧
(∀ (B V : Type) [DivisionRing B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
  4 ≤ Module.finrank ℚ B → 1 ≤ Module.finrank ℚ V → Module.finrank ℚ V ≤ 2 →
  IsEmpty (B →ₐ[ℚ] Module.End ℚ V)) ∧
(∀ (G : Type) [AddCommGroup G] [Finite G] (M₂ M₃ : ℝ), 0 ≤ M₂ → 0 ≤ M₃ →
  (Nat.card {x : G // Odd (addOrderOf x)} : ℝ) ≤ M₂ →
  (Nat.card {x : G // ¬ 3 ∣ addOrderOf x} : ℝ) ≤ M₃ →
  (Nat.card G : ℝ) ≤ M₂ * M₃)) := by
  refine ⟨?_, atTwo, smallEnd, groupBound⟩
  intro p hp hp3
  exact ⟨valuationPart p hp3, integralPart p hp3, padicPart p hp3⟩
