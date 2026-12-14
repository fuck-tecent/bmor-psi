import Mathlib

/- The Fourier inversion and orbit estimates adapt the verified
Hua1938WaringGoldbachNinePrimeCubes.Local module. -/
namespace KawadaQuinticDensity
open Finset Polynomial
open scoped Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime]

private def quintics : Finset (ZMod p) :=
  (univ.erase 0).image fun x => x ^ 5

private theorem mem_quintics {a : ZMod p} :
    a ∈ quintics ↔ ∃ x : ZMod p, x ≠ 0 ∧ x ^ 5 = a := by
  simp [quintics]

private theorem card_quintic_fiber_le {A : Finset (ZMod p)} (b : ZMod p) :
    (A.filter (fun x => x ^ 5 = b)).card ≤ 5 := by
  classical
  calc
    _ ≤ (nthRoots 5 b).toFinset.card := by
      apply card_le_card
      intro x hx
      exact Multiset.mem_toFinset.mpr ((mem_nthRoots (by decide)).mpr (mem_filter.mp hx).2)
    _ ≤ _ := (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

private theorem card_quintics_bound : p - 1 ≤ 5 * (quintics (p := p)).card := by
  classical
  let A := (univ : Finset (ZMod p)).erase 0
  let F (b : ZMod p) := A.filter fun x => x ^ 5 = b
  have hcard : A.card = ∑ b ∈ quintics, (F b).card :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ hx
  calc
    p - 1 = A.card := by simp [A, card_erase_of_mem, ZMod.card]
    _ = ∑ b ∈ quintics, (F b).card := hcard
    _ ≤ ∑ _b ∈ quintics (p := p), 5 := sum_le_sum fun b _ => card_quintic_fiber_le b
    _ = 5 * (quintics (p := p)).card := by simp [mul_comm]

def unitGaussChar {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) ^ 5)

def quinticCount {q : ℕ} [NeZero q] (n : ZMod q) : ℕ :=
  (univ.filter (fun x : Fin 21 → (ZMod q)ˣ => ∑ i, (x i : ZMod q) ^ 5 = n)).card

theorem quinticCount_fourier {q : ℕ} [NeZero q] (n : ZMod q) :
    ∑ a : ZMod q, unitGaussChar a ^ 21 * ZMod.stdAddChar (-(a * n)) =
      (q : ℂ) * quinticCount n := by
  classical
  have hprod (a : ZMod q) (t : Finset (Fin 21)) (x : Fin 21 → (ZMod q)ˣ) :
      ∏ i ∈ t, ZMod.stdAddChar (a * (x i : ZMod q) ^ 5) =
        ZMod.stdAddChar (a * ∑ i ∈ t, (x i : ZMod q) ^ 5) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [prod_insert hi, sum_insert hi, mul_add, AddChar.map_add_eq_mul, ih]
  simp_rw [unitGaussChar, Fintype.sum_pow, sum_mul, hprod,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card, sub_eq_zero]
  rw [quinticCount, ← nsmul_eq_mul', ← sum_const, sum_filter]
  simp [apply_ite]

private theorem unitGaussChar_eq_erase (a : ZMod p) :
    unitGaussChar a = ∑ x ∈ univ.erase 0, ZMod.stdAddChar (a * x ^ 5) := by
  classical
  unfold unitGaussChar
  refine sum_bij (fun u _ => (u : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩
  · intro u _ v _ h
    exact Units.ext h
  · intro x hx
    exact ⟨Units.mk0 x (mem_erase.mp hx).1, mem_univ _, rfl⟩

private theorem unitGaussChar_parseval_le :
    ∑ a : ZMod p, Complex.normSq (unitGaussChar a) ≤ 5 * (p : ℝ) * ((p : ℝ) - 1) := by
  classical
  let S := (univ : Finset (ZMod p)).erase 0
  let ψ := ZMod.stdAddChar (N := p)
  have hS : S.card = p - 1 := by simp [S, card_erase_of_mem, ZMod.card]
  have hSreal : (S.card : ℝ) = (p : ℝ) - 1 := by
    rw [hS, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  have hnorm (a : ZMod p) : (Complex.normSq (unitGaussChar a) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, ψ (a * (y ^ 5 - x ^ 5)) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, unitGaussChar_eq_erase]
    simp only [map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hinner (x : ZMod p) :
      ∑ y ∈ S, ∑ a : ZMod p, ψ (a * (y ^ 5 - x ^ 5)) =
        (p : ℂ) * (S.filter (fun y => y ^ 5 = x ^ 5)).card := by
    dsimp only [ψ]
    simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, sub_eq_zero]
    push_cast
    rw [sum_ite, sum_const, sum_const_zero, add_zero]
    simp [nsmul_eq_mul, mul_comm]
  have hiden : ∑ a : ZMod p, Complex.normSq (unitGaussChar a) =
      ∑ x ∈ S, (p : ℝ) * (S.filter (fun y => y ^ 5 = x ^ 5)).card := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hnorm]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, hinner]
  rw [hiden]
  calc
    _ ≤ ∑ _x ∈ S, (p : ℝ) * 5 := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_quintic_fiber_le (A := S) (x ^ 5))
        (Nat.cast_nonneg p)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hSreal]; ring

private theorem unitGaussChar_mul_quintic (a c : ZMod p) (hc : c ≠ 0) :
    unitGaussChar (a * c ^ 5) = unitGaussChar a := by
  classical
  rw [unitGaussChar_eq_erase, unitGaussChar_eq_erase]
  refine sum_bij (fun x _ => c * x) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_erase.mpr ⟨mul_ne_zero hc (mem_erase.mp hx).1, mem_univ _⟩
  · intro x _ y _ h
    exact mul_left_cancel₀ hc h
  · intro y hy
    refine ⟨c⁻¹ * y, mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hc) (mem_erase.mp hy).1,
      mem_univ _⟩, ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · intro x _
    rw [mul_pow, mul_assoc]

/-- A quintic sum at a nonzero frequency has square-root cancellation at each prime. -/
theorem norm_unitGaussChar_prime_le (a : ZMod p) (ha : a ≠ 0) :
    ‖unitGaussChar a‖ ≤ 5 * Real.sqrt (p : ℝ) := by
  classical
  let H := quintics (p := p)
  let B := H.image fun x => a * x
  have hcard : B.card = H.card := card_image_of_injective _ (mul_right_injective₀ ha)
  have hinv (b : ZMod p) (hb : b ∈ B) : unitGaussChar b = unitGaussChar a := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    obtain ⟨x, hx, rfl⟩ := mem_quintics.mp hc
    exact unitGaussChar_mul_quintic a x hx
  have hsum : (H.card : ℝ) * Complex.normSq (unitGaussChar a) =
      ∑ b ∈ B, Complex.normSq (unitGaussChar b) := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun b hb => congrArg Complex.normSq (hinv b hb).symm
  have hle : (H.card : ℝ) * Complex.normSq (unitGaussChar a) ≤
      5 * (p : ℝ) * ((p : ℝ) - 1) := by
    rw [hsum]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B) ?_) unitGaussChar_parseval_le
    exact fun b _ _ => Complex.normSq_nonneg _
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hHp : (p : ℝ) - 1 ≤ 5 * (H.card : ℝ) := by
    have hh : ((p - 1 : ℕ) : ℝ) ≤ ((5 * H.card : ℕ) : ℝ) := by
      exact Nat.cast_le.mpr (card_quintics_bound (p := p))
    simpa only [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat] using hh
  have hsq : Complex.normSq (unitGaussChar a) ≤ 25 * (p : ℝ) := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hp)).mp
    calc
      _ ≤ (5 * (H.card : ℝ)) * Complex.normSq (unitGaussChar a) :=
        mul_le_mul_of_nonneg_right hHp (Complex.normSq_nonneg _)
      _ = 5 * ((H.card : ℝ) * Complex.normSq (unitGaussChar a)) := by ring
      _ ≤ _ := by nlinarith only [hle]
  rw [Complex.normSq_eq_norm_sq] at hsq
  have hs : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  nlinarith only [hs, hsq, norm_nonneg (unitGaussChar a), Real.sqrt_nonneg (p : ℝ)]


theorem quintic_density_error (n : ZMod p) :
    ‖(p : ℂ) * (quinticCount n : ℂ) / ((p : ℂ) - 1) ^ 21 - 1‖ ≤
      (5 : ℝ) ^ 21 * 2 ^ 20 / (p : ℝ) ^ 9 := by
  classical
  let d : ℝ := (p : ℝ) - 1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hcast : (d : ℂ) = (p : ℂ) - 1 := by simp [d]
  have hdn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let f := fun a : ZMod p => unitGaussChar a ^ 21 * ZMod.stdAddChar (-(a * n))
  let B := (univ : Finset (ZMod p)).erase 0
  have hB : (B.card : ℝ) = d := by
    simp [B, d, card_erase_of_mem, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le]
  have hzero : f 0 = (d : ℂ) ^ 21 := by
    simp [f, unitGaussChar, AddChar.map_zero_eq_one, hcast, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime), Nat.cast_sub (Fact.out : p.Prime).one_le]
  have hid : (∑ a ∈ B, f a) + (d : ℂ)^21 = (p : ℂ) * (quinticCount n : ℂ) := by
    rw [← hzero, sum_erase_add _ _ (mem_univ 0)]
    exact quinticCount_fourier n
  have herr : (p : ℂ) * (quinticCount n : ℂ) / ((p : ℂ)-1)^21 - 1 =
      (∑ a ∈ B, f a) / (d : ℂ)^21 := by
    rw [← hid, ← hcast]
    field_simp
    exact add_sub_cancel_right _ _
  have hsum : ‖∑ a ∈ B, f a‖ ≤ d * (5 * Real.sqrt (p : ℝ))^21 := by
    calc
      _ ≤ ∑ a ∈ B, ‖f a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ B, (5 * Real.sqrt (p : ℝ))^21 := by
        refine sum_le_sum fun a ha => ?_
        rw [show ‖f a‖ = ‖unitGaussChar a‖^21 by simp [f, norm_pow]]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_unitGaussChar_prime_le a (mem_erase.mp ha).1) 21
      _ = _ := by simp [hB]
  rw [herr, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  calc
    _ ≤ (d * (5 * Real.sqrt (p : ℝ))^21) / d^21 :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = 5^21 * (p : ℝ)^10 * Real.sqrt (p : ℝ) / d^20 := by
      have hsqrt : Real.sqrt (p : ℝ)^21 = (p : ℝ)^10 * Real.sqrt (p : ℝ) := by
        rw [show (21 : ℕ) = 2 * 10 + 1 by decide, pow_succ, pow_mul, Real.sq_sqrt hp0.le]
      rw [mul_pow, hsqrt]
      field_simp
    _ ≤ 5^21 * (p : ℝ)^11 / d^20 := by
      rw [show (p : ℝ)^11 = (p : ℝ)^10 * (p : ℝ) by ring, ← mul_assoc]
      gcongr
      exact Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
    _ ≤ 5^21 * (p : ℝ)^11 / ((p : ℝ)/2)^20 := by
      have hhalf : (p : ℝ)/2 ≤ d := by dsimp [d]; linarith
      gcongr
    _ = _ := by field_simp

theorem quintic_majorant_summable :
    Summable (fun p : ℕ => (5 : ℝ)^21 * 2^20 / (p : ℝ)^9) := by
  simpa only [div_eq_mul_inv] using
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (9 : ℕ))).mul_left ((5 : ℝ)^21 * 2^20)

end
end KawadaQuinticDensity
