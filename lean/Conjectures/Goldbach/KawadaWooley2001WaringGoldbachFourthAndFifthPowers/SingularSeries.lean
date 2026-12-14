import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.LocalSeries
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.LocalPowers
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDensity

section
/- The Fourier inversion and orbit estimates adapt the verified
Hua1938WaringGoldbachNinePrimeCubes.Local module. -/
namespace KawadaQuarticDensity
open Finset Polynomial
open scoped Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime]

private def quartics : Finset (ZMod p) :=
  (univ.erase 0).image fun x => x ^ 4

private theorem mem_quartics {a : ZMod p} :
    a ∈ quartics ↔ ∃ x : ZMod p, x ≠ 0 ∧ x ^ 4 = a := by
  simp [quartics]

private theorem card_quartic_fiber_le {A : Finset (ZMod p)} (b : ZMod p) :
    (A.filter (fun x => x ^ 4 = b)).card ≤ 4 := by
  classical
  calc
    _ ≤ (nthRoots 4 b).toFinset.card := by
      apply card_le_card
      intro x hx
      exact Multiset.mem_toFinset.mpr ((mem_nthRoots (by decide)).mpr (mem_filter.mp hx).2)
    _ ≤ _ := (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

private theorem card_quartics_bound : p - 1 ≤ 4 * (quartics (p := p)).card := by
  classical
  let A := (univ : Finset (ZMod p)).erase 0
  let F (b : ZMod p) := A.filter fun x => x ^ 4 = b
  have hcard : A.card = ∑ b ∈ quartics, (F b).card :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ hx
  calc
    p - 1 = A.card := by simp [A, card_erase_of_mem, ZMod.card]
    _ = ∑ b ∈ quartics, (F b).card := hcard
    _ ≤ ∑ _b ∈ quartics (p := p), 4 := sum_le_sum fun b _ => card_quartic_fiber_le b
    _ = 4 * (quartics (p := p)).card := by simp [mul_comm]

def unitGaussChar {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) ^ 4)

def quarticCount {q : ℕ} [NeZero q] (n : ZMod q) : ℕ :=
  (univ.filter (fun x : Fin 14 → (ZMod q)ˣ => ∑ i, (x i : ZMod q) ^ 4 = n)).card

theorem quarticCount_fourier {q : ℕ} [NeZero q] (n : ZMod q) :
    ∑ a : ZMod q, unitGaussChar a ^ 14 * ZMod.stdAddChar (-(a * n)) =
      (q : ℂ) * quarticCount n := by
  classical
  have hprod (a : ZMod q) (t : Finset (Fin 14)) (x : Fin 14 → (ZMod q)ˣ) :
      ∏ i ∈ t, ZMod.stdAddChar (a * (x i : ZMod q) ^ 4) =
        ZMod.stdAddChar (a * ∑ i ∈ t, (x i : ZMod q) ^ 4) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [prod_insert hi, sum_insert hi, mul_add, AddChar.map_add_eq_mul, ih]
  simp_rw [unitGaussChar, Fintype.sum_pow, sum_mul, hprod,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card, sub_eq_zero]
  rw [quarticCount, ← nsmul_eq_mul', ← sum_const, sum_filter]
  simp [apply_ite]

private theorem unitGaussChar_eq_erase (a : ZMod p) :
    unitGaussChar a = ∑ x ∈ univ.erase 0, ZMod.stdAddChar (a * x ^ 4) := by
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
    ∑ a : ZMod p, Complex.normSq (unitGaussChar a) ≤ 4 * (p : ℝ) * ((p : ℝ) - 1) := by
  classical
  let S := (univ : Finset (ZMod p)).erase 0
  let ψ := ZMod.stdAddChar (N := p)
  have hS : S.card = p - 1 := by simp [S, card_erase_of_mem, ZMod.card]
  have hSreal : (S.card : ℝ) = (p : ℝ) - 1 := by
    rw [hS, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  have hnorm (a : ZMod p) : (Complex.normSq (unitGaussChar a) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, ψ (a * (y ^ 4 - x ^ 4)) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, unitGaussChar_eq_erase]
    simp only [map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hinner (x : ZMod p) :
      ∑ y ∈ S, ∑ a : ZMod p, ψ (a * (y ^ 4 - x ^ 4)) =
        (p : ℂ) * (S.filter (fun y => y ^ 4 = x ^ 4)).card := by
    dsimp only [ψ]
    simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, sub_eq_zero]
    push_cast
    rw [sum_ite, sum_const, sum_const_zero, add_zero]
    simp [nsmul_eq_mul, mul_comm]
  have hiden : ∑ a : ZMod p, Complex.normSq (unitGaussChar a) =
      ∑ x ∈ S, (p : ℝ) * (S.filter (fun y => y ^ 4 = x ^ 4)).card := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hnorm]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, hinner]
  rw [hiden]
  calc
    _ ≤ ∑ _x ∈ S, (p : ℝ) * 4 := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_quartic_fiber_le (A := S) (x ^ 4))
        (Nat.cast_nonneg p)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hSreal]; ring

private theorem unitGaussChar_mul_quartic (a c : ZMod p) (hc : c ≠ 0) :
    unitGaussChar (a * c ^ 4) = unitGaussChar a := by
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

/-- A quartic sum at a nonzero frequency has square-root cancellation at each prime. -/
theorem norm_unitGaussChar_prime_le (a : ZMod p) (ha : a ≠ 0) :
    ‖unitGaussChar a‖ ≤ 4 * Real.sqrt (p : ℝ) := by
  classical
  let H := quartics (p := p)
  let B := H.image fun x => a * x
  have hcard : B.card = H.card := card_image_of_injective _ (mul_right_injective₀ ha)
  have hinv (b : ZMod p) (hb : b ∈ B) : unitGaussChar b = unitGaussChar a := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    obtain ⟨x, hx, rfl⟩ := mem_quartics.mp hc
    exact unitGaussChar_mul_quartic a x hx
  have hsum : (H.card : ℝ) * Complex.normSq (unitGaussChar a) =
      ∑ b ∈ B, Complex.normSq (unitGaussChar b) := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun b hb => congrArg Complex.normSq (hinv b hb).symm
  have hle : (H.card : ℝ) * Complex.normSq (unitGaussChar a) ≤
      4 * (p : ℝ) * ((p : ℝ) - 1) := by
    rw [hsum]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B) ?_) unitGaussChar_parseval_le
    exact fun b _ _ => Complex.normSq_nonneg _
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hHp : (p : ℝ) - 1 ≤ 4 * (H.card : ℝ) := by
    have hh : ((p - 1 : ℕ) : ℝ) ≤ ((4 * H.card : ℕ) : ℝ) := by
      exact Nat.cast_le.mpr (card_quartics_bound (p := p))
    simpa only [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat] using hh
  have hsq : Complex.normSq (unitGaussChar a) ≤ 16 * (p : ℝ) := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hp)).mp
    calc
      _ ≤ (4 * (H.card : ℝ)) * Complex.normSq (unitGaussChar a) :=
        mul_le_mul_of_nonneg_right hHp (Complex.normSq_nonneg _)
      _ = 4 * ((H.card : ℝ) * Complex.normSq (unitGaussChar a)) := by ring
      _ ≤ _ := by nlinarith only [hle]
  rw [Complex.normSq_eq_norm_sq] at hsq
  have hs : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  nlinarith only [hs, hsq, norm_nonneg (unitGaussChar a), Real.sqrt_nonneg (p : ℝ)]


theorem quartic_density_error (n : ZMod p) :
    ‖(p : ℂ) * (quarticCount n : ℂ) / ((p : ℂ) - 1) ^ 14 - 1‖ ≤
      (4 : ℝ) ^ 14 * 2 ^ 13 / (p : ℝ) ^ 6 := by
  classical
  let d : ℝ := (p : ℝ) - 1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hcast : (d : ℂ) = (p : ℂ) - 1 := by simp [d]
  have hdn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let f := fun a : ZMod p => unitGaussChar a ^ 14 * ZMod.stdAddChar (-(a * n))
  let B := (univ : Finset (ZMod p)).erase 0
  have hB : (B.card : ℝ) = d := by
    simp [B, d, card_erase_of_mem, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le]
  have hzero : f 0 = (d : ℂ) ^ 14 := by
    simp [f, unitGaussChar, AddChar.map_zero_eq_one, hcast, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime), Nat.cast_sub (Fact.out : p.Prime).one_le]
  have hid : (∑ a ∈ B, f a) + (d : ℂ)^14 = (p : ℂ) * (quarticCount n : ℂ) := by
    rw [← hzero, sum_erase_add _ _ (mem_univ 0)]
    exact quarticCount_fourier n
  have herr : (p : ℂ) * (quarticCount n : ℂ) / ((p : ℂ)-1)^14 - 1 =
      (∑ a ∈ B, f a) / (d : ℂ)^14 := by
    rw [← hid, ← hcast]
    field_simp
    exact add_sub_cancel_right _ _
  have hsum : ‖∑ a ∈ B, f a‖ ≤ d * (4 * Real.sqrt (p : ℝ))^14 := by
    calc
      _ ≤ ∑ a ∈ B, ‖f a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ B, (4 * Real.sqrt (p : ℝ))^14 := by
        refine sum_le_sum fun a ha => ?_
        rw [show ‖f a‖ = ‖unitGaussChar a‖^14 by simp [f, norm_pow]]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_unitGaussChar_prime_le a (mem_erase.mp ha).1) 14
      _ = _ := by simp [hB]
  rw [herr, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  calc
    _ ≤ (d * (4 * Real.sqrt (p : ℝ))^14) / d^14 :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = 4^14 * (p : ℝ)^7 / d^13 := by
      rw [mul_pow, show Real.sqrt (p : ℝ)^14 = (p : ℝ)^7 by
        rw [show (14 : ℕ) = 2 * 7 by decide, pow_mul, Real.sq_sqrt hp0.le]]
      field_simp
    _ ≤ 4^14 * (p : ℝ)^7 / ((p : ℝ)/2)^13 := by
      have hhalf : (p : ℝ)/2 ≤ d := by dsimp [d]; linarith
      gcongr
    _ = _ := by field_simp

theorem quartic_majorant_summable :
    Summable (fun p : ℕ => (4 : ℝ)^14 * 2^13 / (p : ℝ)^6) := by
  simpa only [div_eq_mul_inv] using
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (6 : ℕ))).mul_left ((4 : ℝ)^14 * 2^13)

end
end KawadaQuarticDensity
end

section
namespace KawadaGauss
open Finset
noncomputable section

inductive PowerCase | quartic | quintic

namespace PowerCase

def degree : PowerCase → ℕ | quartic => 4 | quintic => 5
def arity : PowerCase → ℕ | quartic => 14 | quintic => 21
def cutoff : PowerCase → ℕ → ℕ
  | quartic, p => if p = 2 then 5 else 1
  | quintic, p => if p = 5 then 3 else 1
def admissible : PowerCase → ℕ → Prop
  | quartic, n => (n : ℤ) ≡ 14 [ZMOD 240]
  | quintic, n => (n : ℤ) ≡ 1 [ZMOD 2]

abbrev term (t : PowerCase) (q n : ℕ) := singularTerm t.degree t.arity q n

theorem above_cutoff (t : PowerCase) {p r : ℕ} [Fact p.Prime] (hr : t.cutoff p < r)
    (n : ℕ) : t.term (p^r) n = 0 := by
  have hr0 : 0 < r := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
  apply sum_eq_zero
  intro a ha
  have hunit := (ZMod.isUnit_iff_coprime a (p^(j+1))).mpr (mem_filter.mp ha).2
  cases t with
  | quartic =>
    have h := quartic_prime_power_zero (p := p) j
      (by simp only [cutoff] at hr; split at hr <;> omega)
      (by intro he; simp [cutoff,he] at hr; omega) _ hunit
    simp [normalizedFrequency, degree, arity, unitGauss_eq_char, h]
  | quintic =>
    have h := quintic_prime_power_zero (p := p) j
      (by simp only [cutoff] at hr; split at hr <;> omega)
      (by intro he; simp [cutoff,he] at hr; omega) _ hunit
    simp [normalizedFrequency, degree, arity, unitGauss_eq_char, h]

/-- The local factor is a finite sum even at the primes dividing the degree. -/
def factor (t : PowerCase) (p n : ℕ) : ℂ :=
  ∑ j ∈ range (t.cutoff p + 1), t.term (p^j) n

theorem factor_eq_tsum (t : PowerCase) {p : ℕ} [Fact p.Prime] (n : ℕ) :
    t.factor p n = ∑' j, t.term (p^j) n := by
  symm
  apply tsum_eq_sum
  intro j hj
  exact t.above_cutoff (by rw [mem_range] at hj; omega) n

theorem factor_eq_count (t : PowerCase) {p : ℕ} [Fact p.Prime] (n : ℕ) :
    t.factor p n = ((p^t.cutoff p : ℕ) : ℂ) * unitPowerCount t.degree t.arity
      (n : ZMod (p^t.cutoff p)) / (((p^t.cutoff p).totient : ℕ) : ℂ)^t.arity := by
  exact (Nat.sum_divisors_prime_pow (k := t.cutoff p) (f := fun d => t.term d n)
    (Fact.out : p.Prime)).symm.trans (sum_divisors_singularTerm t.degree t.arity n)

theorem factor_re_lower (t : PowerCase) {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : t.admissible n) :
    ((p^t.cutoff p : ℕ) : ℝ) / (((p^t.cutoff p).totient : ℕ) : ℝ)^t.arity ≤ (t.factor p n).re := by
  have hrep : ∃ u : Fin t.arity → (ZMod (p^t.cutoff p))ˣ,
      ∑ i, (u i).val ^ t.degree = (n : ZMod (p^t.cutoff p)) := by
    cases t with
    | quartic =>
      obtain ⟨u,hu⟩ := KawadaWooley.fourteen_quartic_units_all_powers
        (n := (n : ℤ)) hn p (quartic.cutoff p)
      refine ⟨u,?_⟩
      change (∑ i : Fin 14, (u i).val^4) = _
      simpa only [Int.cast_natCast] using hu
    | quintic =>
      obtain ⟨u,hu⟩ := KawadaWooley.twentyOne_quintic_units_all_powers
        (n := (n : ℤ)) hn p (quintic.cutoff p)
      refine ⟨u,?_⟩
      change (∑ i : Fin 21, (u i).val^5) = _
      simpa only [Int.cast_natCast] using hu
  obtain ⟨u,hu⟩ := hrep
  have hcount := unitPowerCount_pos t.degree t.arity
    ⟨fun i => (u i).val, fun i => (u i).isUnit, hu⟩
  have hc : (1 : ℝ) ≤ unitPowerCount t.degree t.arity (n : ZMod (p^t.cutoff p)) := by
    exact_mod_cast hcount
  rw [t.factor_eq_count]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hc) (by positivity)

theorem term_at_prime (t : PowerCase) {p : ℕ} [Fact p.Prime] (n : ℕ) :
    t.term p n = (p : ℂ) * unitPowerCount t.degree t.arity (n : ZMod p) /
      ((p : ℂ)-1)^t.arity - 1 := by
  have hp : p.Prime := Fact.out
  have h := sum_divisors_singularTerm t.degree t.arity (q := p) n
  rw [Nat.Prime.divisors hp, Finset.sum_insert (by simp [hp.ne_one.symm]), Finset.sum_singleton,
    singularTerm_one, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one] at h
  change singularTerm t.degree t.arity p n = _
  linear_combination h

theorem term_prime_decay (t : PowerCase) {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖t.term p n‖ ≤ (5 : ℝ)^21 * 2^20 / (p : ℝ)^3 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [t.term_at_prime]
  cases t with
  | quartic =>
    apply (KawadaQuarticDensity.quartic_density_error (n : ZMod p)).trans
    apply div_le_div₀ (by positivity) (by norm_num) (by positivity)
    exact pow_le_pow_right₀ hp (by decide : 3 ≤ 6)
  | quintic =>
    apply (KawadaQuinticDensity.quintic_density_error (n : ZMod p)).trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ hp (by decide : 3 ≤ 9)

end PowerCase
end
end KawadaGauss
end

section
/- The multiplicative majorant uses the prime-factorization argument of
NinePrimeCubes.Local with the two corresponding Gauss-sum bounds. -/
namespace KawadaGauss.PowerCase
open Finset
open scoped ArithmeticFunction
noncomputable section

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by simp [phase, Complex.norm_exp]

private theorem card_coprime (q : ℕ) :
    ((range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
  simp [Nat.totient, Nat.coprime_comm]

theorem norm_unitGauss_le_totient (degree q a : ℕ) : ‖unitGauss degree q a‖ ≤ (q.totient : ℝ) := by
  unfold unitGauss
  exact (norm_sum_le _ _).trans_eq (by simp [norm_phase, card_coprime])

theorem norm_singularTerm_le (t : PowerCase) (q n : ℕ) : ‖t.term q n‖ ≤ (q : ℝ) := by
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · simp [term,singularTerm]
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  calc
    _ ≤ ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖normalizedFrequency t.degree t.arity q n a‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a ∈ (range q).filter (fun a => Nat.Coprime a q), (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [normalizedFrequency, norm_mul, norm_pow, norm_div, norm_phase, mul_one,
        Complex.norm_natCast, ← one_pow t.arity]
      exact pow_le_pow_left₀ (by positivity) ((div_le_one ht).mpr (norm_unitGauss_le_totient t.degree q a)) t.arity
    _ = (q.totient : ℝ) := by simp [card_coprime]
    _ ≤ _ := by exact_mod_cast Nat.totient_le q

theorem singularTerm_quadratic_bound (t : PowerCase) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ q n : ℕ, ‖t.term q n‖ ≤ D*(1/(q:ℝ)^2) := by
  let L : ℕ := 5 ^ 21 * 2 ^ 20 + 6
  let B (p : ℕ) : ℝ := (p : ℝ) ^ 15 + 1
  let D := ∏ p ∈ range L, B p
  have hB p : 1 ≤ B p := by
    dsimp only [B]
    linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) 15]
  have hD : 0 ≤ D := Finset.prod_nonneg fun p _ => zero_le_one.trans (hB p)
  refine ⟨D,hD,?_⟩
  intro q n
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · simp [term,singularTerm]
  let w (m : ℕ) := (m : ℝ) ^ 2 * ‖t.term m n‖
  have hmul x y (hxy : x.Coprime y) : w (x * y) = w x * w y := by
    have ha := (isMultiplicative_singularCoefficient t.degree t.arity n).2 hxy
    change t.term (x * y) n = t.term x n * t.term y n at ha
    simp only [w, Nat.cast_mul, mul_pow, ha, norm_mul]
    ring
  have hw1 : w 1 = 1 := by simp [w,term]
  have hsmall {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
      w (p ^ r) ≤ B p := by
    have : Fact p.Prime := ⟨hp⟩
    by_cases h : r ≤ 5
    · calc
        _ ≤ ((p ^ r : ℕ) : ℝ) ^ 2 * (↑(p ^ r) : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_singularTerm_le t _ _) (by positivity)
        _ = (p : ℝ) ^ (3 * r) := by
          push_cast
          rw [mul_comm 3, pow_mul]
          ring
        _ ≤ (p : ℝ) ^ 15 :=
          pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
        _ ≤ _ := by simp [B]
    · have hcut : t.cutoff p ≤ 5 := by cases t <;> simp [cutoff] <;> split <;> decide
      simp [w, t.above_cutoff (lt_of_le_of_lt hcut (lt_of_not_ge h)) n, zero_le_one.trans (hB p)]
  have hlarge {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hpL : L ≤ p) :
      w (p ^ r) ≤ 1 := by
    have hbig : 5 < p := lt_of_lt_of_le (by norm_num [L]) hpL
    have hcut : t.cutoff p = 1 := by cases t <;> simp [cutoff, show p ≠ 2 by omega, show p ≠ 5 by omega]
    have : Fact p.Prime := ⟨hp⟩
    by_cases he : r = 1
    · subst r
      have hpR : 0 < (p : ℝ) := by positivity
      have hK : (5 : ℝ) ^ 21 * 2 ^ 20 ≤ p := by
        have h := Nat.cast_le (α := ℝ).mpr hpL
        push_cast [L] at h
        linarith
      calc
        w (p ^ 1) ≤ (p : ℝ) ^ 2 * ((5 : ℝ) ^ 21 * 2 ^ 20 / (p : ℝ) ^ 3) := by
          simpa only [pow_one, w] using mul_le_mul_of_nonneg_left (t.term_prime_decay (p := p) n)
            (sq_nonneg (p : ℝ))
        _ = (5 : ℝ) ^ 21 * 2 ^ 20 / p := by field_simp
        _ ≤ 1 := (div_le_one hpR).mpr hK
    · simp [w, t.above_cutoff (p := p) (by omega : t.cutoff p < r) n]
  have hweight : w q ≤ D := by
    rw [Nat.multiplicative_factorization w hmul hw1 hq.ne',
      Nat.prod_factorization_eq_prod_primeFactors,
      ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < L)]
    let S := q.primeFactors.filter (fun p => p < L)
    let T := q.primeFactors.filter (fun p => ¬p < L)
    change (∏ p ∈ S, w (p ^ q.factorization p)) * (∏ p ∈ T, w (p ^ q.factorization p)) ≤ D
    have hw0 (m : ℕ) : 0 ≤ w m := by dsimp [w,term]; positivity
    have hS : (∏ p ∈ S, w (p ^ q.factorization p)) ≤ D := by
      refine (Finset.prod_le_prod₀ (g := B) (fun _ _ => hw0 _) (fun p hp => ?_)).trans ?_
      · have hmem : p ∈ q.primeFactors := (mem_filter.mp hp).1
        have hm : p ∈ q.factorization.support := by simpa using hmem
        exact hsmall (Nat.prime_of_mem_primeFactors hmem) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm))
      · exact Finset.prod_le_prod_of_subset_of_one_le₀
          (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
          (fun p _ => zero_le_one.trans (hB p)) (fun p _ _ => hB p)
    have hT : (∏ p ∈ T, w (p ^ q.factorization p)) ≤ 1 := by
      rw [← Finset.prod_const_one]
      refine Finset.prod_le_prod₀ (fun _ _ => hw0 _) (fun p hp => ?_)
      have hmem : p ∈ q.primeFactors := (mem_filter.mp hp).1
      exact hlarge (Nat.prime_of_mem_primeFactors hmem)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (show p ∈ q.factorization.support by simpa using hmem))) (le_of_not_gt (mem_filter.mp hp).2)
    exact (mul_le_mul hS hT (Finset.prod_nonneg fun _ _ => hw0 _) hD).trans_eq (mul_one _)
  have hqR : 0 < (q : ℝ) ^ 2 := by positivity
  change ‖t.term q n‖ ≤ D * (1 / (q : ℝ) ^ 2)
  rw [mul_one_div, le_div_iff₀ hqR]
  simpa only [w, mul_comm] using hweight

theorem singularSeries_majorant (t : PowerCase) : ∃ b : ℕ → ℝ, Summable b ∧
    ∀ q n : ℕ, ‖t.term q n‖ ≤ b q := by
  obtain ⟨D,_,hD⟩ := t.singularTerm_quadratic_bound
  exact ⟨fun q => D*(1/(q:ℝ)^2),
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left D,hD⟩

def singularSeries (t : PowerCase) (n : ℕ) : ℂ := ∑' q, t.term q n

theorem hasProd_factor (t : PowerCase) (n : ℕ) :
    HasProd (fun p : Nat.Primes => t.factor p.val n) (t.singularSeries n) := by
  obtain ⟨b, hb, hb_le⟩ := singularSeries_majorant t
  have hnorm : Summable fun q => ‖singularCoefficient t.degree t.arity n q‖ :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => hb_le q n)
  have hp := (isMultiplicative_singularCoefficient t.degree t.arity n).eulerProduct_hasProd hnorm
  convert hp using 1
  · ext p
    have : Fact p.val.Prime := ⟨p.prop⟩
    exact t.factor_eq_tsum n
  · rfl

end
end KawadaGauss.PowerCase
end
