import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters

open scoped BigOperators Classical ComplexConjugate
open Finset Complex Filter Topology Set MeasureTheory

namespace Zneg2Chen

noncomputable section

/-!
## Part 1: Jacobi Two-Square Formula and Dedekind Zeta `gZeta` for `ℚ(i)`

We construct the unique nonprincipal Dirichlet character `chi8` mod 4, prove Jacobi's
formula `gRepCount n = chi8.zetaMul n`, and identify `LSeries gRepCount = gZeta` on `Re(s) > 1`.
-/

private def chi8Int (x : ZMod 8) : ℤ :=
  match x.val with
  | 1 => 1
  | 3 => 1
  | 5 => -1
  | 7 => -1
  | _ => 0

/-- The primitive quadratic Dirichlet character modulo 8 (`χ_{-8}`) associated to `ℚ(√-2)`. -/
def chi8 : DirichletCharacter ℂ 8 where
  toFun x := (chi8Int x : ℂ)
  map_one' := by exact_mod_cast (by decide : chi8Int 1 = 1)
  map_mul' a b := by
    have hint : ∀ x y : ZMod 8, chi8Int (x * y) = chi8Int x * chi8Int y := by decide
    have h := congrArg (Int.cast (R := ℂ)) (hint a b)
    simpa only [Int.cast_mul] using h
  map_nonunit' a ha := by
    fin_cases a
    · exact_mod_cast (by decide : chi8Int 0 = 0)
    · exfalso; exact ha isUnit_one
    · exact_mod_cast (by decide : chi8Int 2 = 0)
    · exfalso; exact ha ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
    · exact_mod_cast (by decide : chi8Int 4 = 0)
    · exfalso; exact ha ⟨⟨5, 5, by decide, by decide⟩, rfl⟩
    · exact_mod_cast (by decide : chi8Int 6 = 0)
    · exfalso; exact ha ⟨⟨7, 7, by decide, by decide⟩, rfl⟩

lemma chi8_ne_one : chi8 ≠ 1 := by
  intro h
  have h5 := congrArg (fun f : DirichletCharacter ℂ 8 => f (5 : ZMod 8)) h
  have hL : chi8 (5 : ZMod 8) = -1 := by
    change (chi8Int (5 : ZMod 8) : ℂ) = -1
    exact_mod_cast (by decide : chi8Int 5 = -1)
  have hR : (1 : DirichletCharacter ℂ 8) (5 : ZMod 8) = 1 := by
    apply MulChar.one_apply
    exact ⟨⟨5, 5, by decide, by decide⟩, rfl⟩
  rw [hL, hR] at h5
  norm_num at h5

lemma chi8_sq : chi8 ^ 2 = 1 := by
  ext u
  have hsq : ∀ x : (ZMod 8)ˣ, chi8Int (x : ZMod 8) * chi8Int (x : ZMod 8) = 1 := by decide
  rw [pow_two, MulChar.mul_apply, MulChar.one_apply u.isUnit]
  change (chi8Int (u : ZMod 8) : ℂ) * (chi8Int (u : ZMod 8) : ℂ) = 1
  exact_mod_cast hsq u

lemma chi8_apply_nat (n : ℕ) :
    chi8 (n : ZMod 8) =
      if Nat.mod n 8 = 1 ∨ Nat.mod n 8 = 3 then 1
      else if Nat.mod n 8 = 5 ∨ Nat.mod n 8 = 7 then -1 else 0 := by
  have hcast : (n : ZMod 8) = ((Nat.mod n 8 : ℕ) : ZMod 8) := by
    have h : 8 * (n / 8) + Nat.mod n 8 = n := Nat.div_add_mod n 8
    calc (n : ZMod 8) = ((8 * (n / 8) + Nat.mod n 8 : ℕ) : ZMod 8) := by rw [h]
      _ = ((8 : ℕ) : ZMod 8) * ((n / 8 : ℕ) : ZMod 8) + ((Nat.mod n 8 : ℕ) : ZMod 8) := by
            push_cast; ring
      _ = ((Nat.mod n 8 : ℕ) : ZMod 8) := by
            have h8 : ((8 : ℕ) : ZMod 8) = 0 := by decide
            rw [h8, zero_mul, zero_add]
  rw [hcast]
  have hlt : Nat.mod n 8 < 8 := Nat.mod_lt n (by norm_num)
  interval_cases h : Nat.mod n 8
  · change (chi8Int (0 : ZMod 8) : ℂ) = 0; exact_mod_cast (by decide : chi8Int 0 = 0)
  · change (chi8Int (1 : ZMod 8) : ℂ) = 1; exact_mod_cast (by decide : chi8Int 1 = 1)
  · change (chi8Int (2 : ZMod 8) : ℂ) = 0; exact_mod_cast (by decide : chi8Int 2 = 0)
  · change (chi8Int (3 : ZMod 8) : ℂ) = 1; exact_mod_cast (by decide : chi8Int 3 = 1)
  · change (chi8Int (4 : ZMod 8) : ℂ) = 0; exact_mod_cast (by decide : chi8Int 4 = 0)
  · change (chi8Int (5 : ZMod 8) : ℂ) = -1; exact_mod_cast (by decide : chi8Int 5 = -1)
  · change (chi8Int (6 : ZMod 8) : ℂ) = 0; exact_mod_cast (by decide : chi8Int 6 = 0)
  · change (chi8Int (7 : ZMod 8) : ℂ) = -1; exact_mod_cast (by decide : chi8Int 7 = -1)

/-- Set of primary elements of norm `n`. -/
def gPrimaryNormSet (n : ℕ) : Finset ZInt :=
  (gPrimaryBall n).filter (fun z => gnorm z = n)

lemma mem_gPrimaryNormSet {n : ℕ} {z : ZInt} :
    z ∈ gPrimaryNormSet n ↔ IsPrimary z ∧ gnorm z = n := by
  simp only [gPrimaryNormSet, Finset.mem_filter, mem_gPrimaryBall]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

/-- Number of primary elements of norm `n`. -/
def gRepCount (n : ℕ) : ℕ :=
  (gPrimaryNormSet n).card

lemma gPrimaryNormSet_zero : gPrimaryNormSet 0 = ∅ := by
  ext z
  simp only [mem_gPrimaryNormSet, Finset.notMem_empty, iff_false, not_and]
  intro hp h0
  exact isPrimary_ne_zero hp ((gnorm_eq_zero_iff z).1 h0)

lemma gRepCount_zero : gRepCount 0 = 0 := by
  simp [gRepCount, gPrimaryNormSet_zero]

lemma gPrimaryNormSet_one : gPrimaryNormSet 1 = {1} := by
  ext z
  simp only [mem_gPrimaryNormSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1⟩
    have hu : IsUnit z := (isUnit_iff_gnorm_eq_one z).2 h1
    have hpr := primary_eq_one_iff_isUnit.2 hu
    rwa [primary_eq_self hp] at hpr
  · rintro rfl
    exact ⟨isPrimary_one, gnorm_one⟩

lemma gRepCount_one : gRepCount 1 = 1 := by
  simp [gRepCount, gPrimaryNormSet_one]

/-- Decomposition of a sum over `gPrimaryBall X` into exact norm fibers `1 ≤ n ≤ X`. -/
lemma sum_gPrimaryBall_eq_sum_norm {M : Type*} [AddCommMonoid M]
    (X : ℕ) (f : ZInt → M) :
    ∑ z ∈ gPrimaryBall X, f z =
      ∑ n ∈ Finset.Icc 1 X, ∑ z ∈ gPrimaryNormSet n, f z := by
  have hfib : ∑ z ∈ gPrimaryBall X, f z =
      ∑ n ∈ Finset.Icc 1 X, ∑ z ∈ (gPrimaryBall X).filter (fun z => gnorm z = n), f z := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun z hz => ?_) _
    have hp := (mem_gPrimaryBall.1 hz).1
    have hle := (mem_gPrimaryBall.1 hz).2
    have hpos : 0 < gnorm z := (gnorm_pos_iff z).2 (isPrimary_ne_zero hp)
    exact Finset.mem_Icc.2 ⟨hpos, hle⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hle : n ≤ X := (Finset.mem_Icc.1 hn).2
  congr 1
  ext z
  simp only [Finset.mem_filter, mem_gPrimaryBall, mem_gPrimaryNormSet]
  constructor
  · rintro ⟨⟨hp, _⟩, heq⟩; exact ⟨hp, heq⟩
  · rintro ⟨hp, heq⟩; exact ⟨⟨hp, heq ▸ hle⟩, heq⟩

lemma card_gPrimaryBall_eq_sum_gRepCount (X : ℕ) :
    (gPrimaryBall X).card = ∑ n ∈ Finset.Icc 1 X, gRepCount n := by
  have h := sum_gPrimaryBall_eq_sum_norm X (fun _ => (1 : ℕ))
  simpa [gRepCount] using h

lemma associated_of_mul_left_cancel {a b c : ZInt} (ha : a ≠ 0)
    (h : Associated (a * b) (a * c)) : Associated b c := by
  rcases h with ⟨u, hu⟩
  refine ⟨u, mul_left_cancel₀ ha ?_⟩
  calc a * (b * (u : ZInt)) = a * b * (u : ZInt) := by ring
    _ = a * c := hu

/-- Primary integers with coprime norms are coprime in `ℤ[i]`. -/
lemma isCoprime_of_coprime_gnorm {x y : ZInt} (h : Nat.Coprime (gnorm x) (gnorm y)) :
    IsCoprime x y := by
  by_cases hx : x = 0
  · subst hx
    rw [gnorm_zero, Nat.coprime_zero_left] at h
    rcases (isUnit_iff_gnorm_eq_one y).2 h with ⟨u, hu⟩
    exact ⟨0, u.inv, by rw [← hu, zero_mul, zero_add, mul_comm]; exact u.val_inv⟩
  by_cases hy : y = 0
  · subst hy
    rw [gnorm_zero, Nat.coprime_zero_right] at h
    rcases (isUnit_iff_gnorm_eq_one x).2 h with ⟨u, hu⟩
    exact ⟨u.inv, 0, by rw [← hu, zero_mul, add_zero, mul_comm]; exact u.val_inv⟩
  rw [← gCoprime_iff_isCoprime hx hy]
  refine ⟨hx, hy, ?_⟩
  rw [Finset.disjoint_left]
  intro p hpx hpy
  have hdx : gnorm p ∣ gnorm x := gnorm_dvd_of_dvd (mem_gPrimeFactors.1 hpx).2.2
  have hdy : gnorm p ∣ gnorm y := gnorm_dvd_of_dvd (mem_gPrimeFactors.1 hpy).2.2
  have hd1 : gnorm p ∣ Nat.gcd (gnorm x) (gnorm y) := Nat.dvd_gcd hdx hdy
  rw [h.gcd_eq_one, Nat.dvd_one] at hd1
  have h2 := gnorm_prime_ge_two (mem_gPrimeFactors.1 hpx).2.1.2
  omega

/-- Multiplicativity of `gRepCount`. -/
lemma gRepCount_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    gRepCount (a * b) = gRepCount a * gRepCount b := by
  by_cases ha : a = 0
  · subst ha; simp [gRepCount_zero]
  by_cases hb : b = 0
  · subst hb; simp [gRepCount_zero]
  unfold gRepCount
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => primary (p.1 * p.2)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.1 hp with ⟨h1, h2⟩
    rcases mem_gPrimaryNormSet.1 h1 with ⟨hp1, hn1⟩
    rcases mem_gPrimaryNormSet.1 h2 with ⟨hp2, hn2⟩
    refine mem_gPrimaryNormSet.2 ⟨isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hp1)
      (isPrimary_ne_zero hp2)), ?_⟩
    rw [gnorm_primary, gnorm_mul, hn1, hn2]
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.1 hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_product.1 hp2 with ⟨h2a, h2b⟩
    rcases mem_gPrimaryNormSet.1 h1a with ⟨hp1a, hn1a⟩
    rcases mem_gPrimaryNormSet.1 h1b with ⟨hp1b, hn1b⟩
    rcases mem_gPrimaryNormSet.1 h2a with ⟨hp2a, hn2a⟩
    rcases mem_gPrimaryNormSet.1 h2b with ⟨hp2b, hn2b⟩
    have hass : Associated (p1.1 * p1.2) (p2.1 * p2.2) :=
      associated_iff_primary_eq.2 heq
    have hc12 : IsCoprime p1.1 p2.2 := isCoprime_of_coprime_gnorm (by rw [hn1a, hn2b]; exact hcop)
    have hc21 : IsCoprime p2.1 p1.2 := isCoprime_of_coprime_gnorm (by rw [hn2a, hn1b]; exact hcop)
    have hd1 : p1.1 ∣ p2.1 := hc12.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.dvd)
    have hd2 : p2.1 ∣ p1.1 := hc21.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.symm.dvd)
    have hx : p1.1 = p2.1 := primary_unique hp1a hp2a (associated_of_dvd_dvd hd1 hd2)
    have hass_y : Associated p1.2 p2.2 := by
      rw [hx] at hass
      exact associated_of_mul_left_cancel (isPrimary_ne_zero hp2a) hass
    have hy : p1.2 = p2.2 := primary_unique hp1b hp2b hass_y
    exact Prod.ext hx hy
  · intro z hz
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, hzn⟩
    have hzne : z ≠ 0 := isPrimary_ne_zero hzp
    let Sa := (gPrimeFactors z).filter (fun p => gnorm p ∣ a)
    let Sb := (gPrimeFactors z).filter (fun p => gnorm p ∣ b)
    have hpart : ∀ p ∈ gPrimeFactors z, (gnorm p ∣ a ∧ ¬ gnorm p ∣ b) ∨
        (gnorm p ∣ b ∧ ¬ gnorm p ∣ a) := by
      intro p hp
      have hpp := (mem_gPrimeFactors.1 hp).2.1
      have hdp : gnorm p ∣ a * b := hzn ▸ gnorm_dvd_of_dvd (mem_gPrimeFactors.1 hp).2.2
      have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
      have hnotboth : ¬ (gnorm p ∣ a ∧ gnorm p ∣ b) := by
        rintro ⟨hda, hdb⟩
        have h1 := Nat.dvd_gcd hda hdb
        rw [hcop.gcd_eq_one, Nat.dvd_one] at h1
        omega
      rcases primaryPrime_dichotomy hpp with rfl | ⟨hq, _⟩ | ⟨q, hq, _, rfl⟩
      · rw [gnorm_gSqrtNeg2] at hdp ⊢
        rcases Nat.Prime.dvd_mul Nat.prime_two |>.1 hdp with h1 | h2'
        · left; exact ⟨h1, fun h => hnotboth ⟨h1, h⟩⟩
        · right; exact ⟨h2', fun h => hnotboth ⟨h, h2'⟩⟩
      · rcases hq.dvd_mul.1 hdp with h1 | h2'
        · left; exact ⟨h1, fun h => hnotboth ⟨h1, h⟩⟩
        · right; exact ⟨h2', fun h => hnotboth ⟨h, h2'⟩⟩
      · rw [gnorm_natCast] at hdp hnotboth ⊢
        have hqd : q ∣ a * b := dvd_trans (dvd_pow_self q (by norm_num)) hdp
        rcases hq.dvd_mul.1 hqd with hqa | hqb
        · have hncb : Nat.Coprime (q ^ 2) b := by
            refine Nat.Coprime.pow_left 2 ?_
            exact hq.coprime_iff_not_dvd.2 fun h =>
              hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa h)
          have hda : q ^ 2 ∣ a := hncb.dvd_of_dvd_mul_right hdp
          left; exact ⟨hda, fun h => hnotboth ⟨hda, h⟩⟩
        · have hnca : Nat.Coprime (q ^ 2) a := by
            refine Nat.Coprime.pow_left 2 ?_
            exact hq.coprime_iff_not_dvd.2 fun h =>
              hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hqb)
          have hdb : q ^ 2 ∣ b := hnca.dvd_of_dvd_mul_left hdp
          right; exact ⟨hdb, fun h => hnotboth ⟨h, hdb⟩⟩
    have hunion : Sa ∪ Sb = gPrimeFactors z := by
      ext p
      simp only [Sa, Sb, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp
        rcases hpart p hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · left; exact ⟨hp, h1⟩
        · right; exact ⟨hp, h1⟩
    have hdisj : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]
      intro p hpa hpb
      rcases hpart p (Finset.mem_filter.1 hpa).1 with ⟨_, hnb⟩ | ⟨_, hna⟩
      · exact hnb (Finset.mem_filter.1 hpb).2
      · exact hna (Finset.mem_filter.1 hpa).2
    let x := primary (∏ p ∈ Sa, p ^ gVal z p)
    let y := primary (∏ p ∈ Sb, p ^ gVal z p)
    have hxne : (∏ p ∈ Sa, p ^ gVal z p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp =>
        pow_ne_zero _ (mem_gPrimeFactors.1 (Finset.mem_filter.1 hp).1).2.1.2.ne_zero
    have hyne : (∏ p ∈ Sb, p ^ gVal z p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp =>
        pow_ne_zero _ (mem_gPrimeFactors.1 (Finset.mem_filter.1 hp).1).2.1.2.ne_zero
    have hxy : primary (x * y) = z := by
      dsimp [x, y]
      rw [primary_mul_primary_left, primary_mul_primary_right, ← Finset.prod_union hdisj, hunion]
      have hass := associated_prod_gPrimeFactors z hzne
      exact (associated_iff_primary_eq.1 hass).symm.trans (primary_eq_self hzp)
    have hgn_prod : gnorm x * gnorm y = a * b := by
      rw [← gnorm_mul, ← gnorm_primary, hxy, hzn]
    have hcop_xb : Nat.Coprime (gnorm x) b := by
      dsimp [x]
      rw [gnorm_primary, gnorm_prod]
      refine Nat.Coprime.prod_left fun p hp => ?_
      rw [gnorm_pow]
      refine Nat.Coprime.pow_left _ ?_
      have hpa : gnorm p ∣ a := (Finset.mem_filter.1 hp).2
      exact Nat.Coprime.coprime_dvd_left hpa hcop
    have hcop_ya : Nat.Coprime (gnorm y) a := by
      dsimp [y]
      rw [gnorm_primary, gnorm_prod]
      refine Nat.Coprime.prod_left fun p hp => ?_
      rw [gnorm_pow]
      refine Nat.Coprime.pow_left _ ?_
      have hpb : gnorm p ∣ b := (Finset.mem_filter.1 hp).2
      exact Nat.Coprime.coprime_dvd_left hpb hcop.symm
    have hxa : gnorm x ∣ a := hcop_xb.dvd_of_dvd_mul_right ⟨gnorm y, by linarith only [hgn_prod]⟩
    have hyb : gnorm y ∣ b := hcop_ya.dvd_of_dvd_mul_left ⟨gnorm x, by linarith only [hgn_prod]⟩
    have hxa_le : gnorm x ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hxa
    have hyb_le : gnorm y ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hyb
    have hgnx : gnorm x = a := by
      by_contra hlt
      have : gnorm x < a := lt_of_le_of_ne hxa_le hlt
      have : gnorm x * gnorm y < a * b := by nlinarith only [this, hyb_le, Nat.pos_of_ne_zero hb]
      omega
    have hgny : gnorm y = b := by
      rw [hgnx] at hgn_prod
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hgn_prod
    refine ⟨(x, y), Finset.mem_product.2 ⟨mem_gPrimaryNormSet.2 ⟨isPrimary_primary hxne, hgnx⟩,
      mem_gPrimaryNormSet.2 ⟨isPrimary_primary hyne, hgny⟩⟩, hxy⟩

/-- Prime-power evaluation of `chi8.zetaMul`. -/
private lemma chi8_zetaMul_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    chi8.zetaMul (q ^ k) = ∑ i ∈ Finset.range (k + 1), chi8 ((q ^ i : ℕ) : ZMod 8) := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.mul_apply]
  have hanti : ∑ x ∈ (q ^ k).divisorsAntidiagonal,
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 *
          (toArithmeticFunction (fun n : ℕ => chi8 (n : ZMod 8))) x.2 =
      ∑ d ∈ (q ^ k).divisors,
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (q ^ k / d) *
          (toArithmeticFunction (fun n : ℕ => chi8 (n : ZMod 8))) d :=
    Nat.sum_divisorsAntidiagonal' (f := fun a b =>
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) a *
        (toArithmeticFunction (fun n : ℕ => chi8 (n : ZMod 8))) b)
  rw [hanti, Nat.divisors_prime_pow hq, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk]
  have hne1 : q ^ i ≠ 0 := pow_ne_zero i hq.ne_zero
  have hne2 : q ^ k / q ^ i ≠ 0 := by
    have hle : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hpow := Nat.pow_dvd_pow q hle
    exact Nat.div_ne_zero_iff.2 ⟨hne1, Nat.le_of_dvd (pow_pos hq.pos k) hpow⟩
  have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (q ^ k / q ^ i) = 1 := by
    simp [ArithmeticFunction.zeta_apply, hne2]
  have hchi : (toArithmeticFunction (fun n : ℕ => chi8 (n : ZMod 8))) (q ^ i) =
      chi8 ((q ^ i : ℕ) : ZMod 8) := by
    change (if q ^ i = 0 then 0 else chi8 ((q ^ i : ℕ) : ZMod 8)) = _
    rw [ite_eq_right_iff.2 (fun h => absurd h hne1)]
  rw [hzeta, hchi, one_mul]

/-- Prime-power evaluation of `gRepCount` matching `chi8.zetaMul`. -/
private lemma gRepCount_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    (gRepCount (q ^ k) : ℂ) = chi8.zetaMul (q ^ k) := by
  rw [chi8_zetaMul_prime_pow hq k]
  by_cases hq2 : q = 2
  · subst hq2
    -- Every primary z with gnorm z = 2^k equals primary (gSqrtNeg2 ^ k)
    have hset : gPrimaryNormSet (2 ^ k) = {primary (gSqrtNeg2 ^ k)} := by
      ext z
      simp only [mem_gPrimaryNormSet, Finset.mem_singleton]
      constructor
      · rintro ⟨hzp, hzn⟩
        have hzne := isPrimary_ne_zero hzp
        have hpf : gPrimeFactors z ⊆ {gSqrtNeg2} := by
          intro p hp
          rw [Finset.mem_singleton]
          have hpp := (mem_gPrimeFactors.1 hp).2.1
          have hdp : gnorm p ∣ 2 ^ k := hzn ▸ gnorm_dvd_of_dvd (mem_gPrimeFactors.1 hp).2.2
          rcases primaryPrime_dichotomy hpp with h1 | ⟨hqp, hq1⟩ | ⟨r, hrp, hr3, rfl⟩
          · exact h1
          · have h2d := hqp.dvd_of_dvd_pow hdp
            have h2e := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h2d
            rw [h2e] at hq1; exact absurd hq1 (by decide)
          · rw [gnorm_natCast] at hdp
            have hrd := hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp)
            have hre := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 hrd
            rw [hre] at hr3; exact absurd hr3 (by decide)
        have hgn_val : gnorm z = 2 ^ gVal z gSqrtNeg2 := by
          rw [gnorm_eq_prod_gPrimeFactors hzne]
          by_cases hmem : gSqrtNeg2 ∈ gPrimeFactors z
          · have heq : gPrimeFactors z = {gSqrtNeg2} :=
              Finset.Subset.antisymm hpf (Finset.singleton_subset_iff.2 hmem)
            rw [heq, Finset.prod_singleton, gnorm_gSqrtNeg2]
          · have hemp : gPrimeFactors z = ∅ := by
              ext p; simp only [Finset.notMem_empty, iff_false]
              intro hp; exact hmem ((Finset.mem_singleton.1 (hpf hp)) ▸ hp)
            rw [hemp, Finset.prod_empty,
              gVal_eq_zero_of_not_mem hzne isPrimaryPrime_gSqrtNeg2 hmem, pow_zero]
        have hk : gVal z gSqrtNeg2 = k := by
          have : 2 ^ gVal z gSqrtNeg2 = 2 ^ k := by rw [← hgn_val, hzn]
          exact Nat.pow_right_injective (by norm_num : 1 < 2) this
        have hass := associated_prod_gPrimeFactors z hzne
        have hprod : ∏ p ∈ gPrimeFactors z, p ^ gVal z p = gSqrtNeg2 ^ k := by
          by_cases hmem : gSqrtNeg2 ∈ gPrimeFactors z
          · have heq : gPrimeFactors z = {gSqrtNeg2} :=
              Finset.Subset.antisymm hpf (Finset.singleton_subset_iff.2 hmem)
            rw [heq, Finset.prod_singleton, hk]
          · have hemp : gPrimeFactors z = ∅ := by
              ext p; simp only [Finset.notMem_empty, iff_false]
              intro hp; exact hmem ((Finset.mem_singleton.1 (hpf hp)) ▸ hp)
            have hk0 : k = 0 := by
              rw [← hk, gVal_eq_zero_of_not_mem hzne isPrimaryPrime_gSqrtNeg2 hmem]
            rw [hemp, Finset.prod_empty, hk0, pow_zero]
        rw [hprod] at hass
        exact (primary_eq_self hzp).symm.trans (associated_iff_primary_eq.1 hass)
      · rintro rfl
        refine ⟨isPrimary_primary (pow_ne_zero k isPrimaryPrime_gSqrtNeg2.2.ne_zero), ?_⟩
        rw [gnorm_primary, gnorm_pow, gnorm_gSqrtNeg2]
    rw [gRepCount, hset, Finset.card_singleton, Nat.cast_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      have h2i : Nat.mod (2 ^ i) 8 = 2 ∨ Nat.mod (2 ^ i) 8 = 4 ∨ Nat.mod (2 ^ i) 8 = 0 := by
        cases i with
        | zero => exact absurd rfl hi
        | succ j =>
          cases j with
          | zero => left; decide
          | succ m =>
            cases m with
            | zero => right; left; decide
            | succ k =>
              right; right
              change 2 ^ (k + 1 + 1 + 1) % 8 = 0
              rw [Nat.mod_eq_zero_of_dvd]
              exact ⟨2 ^ k, by ring⟩
      rw [chi8_apply_nat]
      rcases h2i with h | h | h <;> simp [h]
    · intro h0; exfalso; exact h0 (Finset.mem_range.2 (Nat.succ_pos k))
  · have hqodd : (Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3) ∨ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7) := by
      have hq2' := hq.two_le
      have hlt := Nat.mod_lt q (by norm_num : 0 < 8)
      have hdiv : 8 * (q / 8) + Nat.mod q 8 = q := Nat.div_add_mod q 8
      have hmod2 : Nat.mod q 2 ≠ 0 := by
        intro h0
        have h2d : 2 ∣ q := Nat.dvd_of_mod_eq_zero h0
        exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2d).symm
      have h2div : 2 * (q / 2) + Nat.mod q 2 = q := Nat.div_add_mod q 2
      have h2lt := Nat.mod_lt q (by norm_num : 0 < 2)
      omega
    rcases hqodd with hq1 | hq3
    · -- Split prime q ≡ 1 (mod 4): two distinct primary primes p1, p2 of norm q
      have hcard2 := card_primaryPrimes_with_gnorm_split hq hq1
      rw [Finset.card_eq_two] at hcard2
      obtain ⟨p1, p2, hne12, hset12⟩ := hcard2
      have hp1_mem : p1 ∈ (gPrimaryPrimes q).filter (fun p => gnorm p = q) := by
        rw [hset12]; simp
      have hp2_mem : p2 ∈ (gPrimaryPrimes q).filter (fun p => gnorm p = q) := by
        rw [hset12]; simp
      have hp1 : IsPrimaryPrime p1 := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hp1_mem).1).1
      have hp2 : IsPrimaryPrime p2 := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hp2_mem).1).1
      have hgn1 : gnorm p1 = q := (Finset.mem_filter.1 hp1_mem).2
      have hgn2 : gnorm p2 = q := (Finset.mem_filter.1 hp2_mem).2
      have hbij : (gPrimaryNormSet (q ^ k)).card = (Finset.range (k + 1)).card := by
        symm
        refine Finset.card_bij (fun j _ => primary (p1 ^ j * p2 ^ (k - j))) ?_ ?_ ?_
        · intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hne : p1 ^ j * p2 ^ (k - j) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ hp1.2.ne_zero) (pow_ne_zero _ hp2.2.ne_zero)
          refine mem_gPrimaryNormSet.2 ⟨isPrimary_primary hne, ?_⟩
          rw [gnorm_primary, gnorm_mul, gnorm_pow, gnorm_pow, hgn1, hgn2, ← pow_add,
            Nat.add_sub_cancel' hjk]
        · intro j1 hj1 j2 hj2 heq
          have hne1 : p1 ^ j1 * p2 ^ (k - j1) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ hp1.2.ne_zero) (pow_ne_zero _ hp2.2.ne_zero)
          have hne2 : p1 ^ j2 * p2 ^ (k - j2) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ hp1.2.ne_zero) (pow_ne_zero _ hp2.2.ne_zero)
          have hval1 : gVal (primary (p1 ^ j1 * p2 ^ (k - j1))) p1 = j1 := by
            rw [gVal_primary hne1 hp1.2, gVal_mul (pow_ne_zero _ hp1.2.ne_zero)
              (pow_ne_zero _ hp2.2.ne_zero) hp1.2, gVal_pow hp1.2.ne_zero hp1.2,
              gVal_pow hp2.2.ne_zero hp1.2, gVal_self_of_prime hp1.2, mul_one]
            have h0 : gVal p2 p1 = 0 := by
              by_contra hpos
              have hd : p1 ∣ p2 := (gVal_pos_iff hp2.2.ne_zero hp1.2).1 (Nat.pos_of_ne_zero hpos)
              rcases hd with ⟨c, hc⟩
              rcases hp2.2.irreducible.isUnit_or_isUnit hc with hu | hu
              · exact hp1.2.not_isUnit hu
              · exact hne12 (primary_unique hp1.1 hp2.1 ⟨hu.unit, by rw [hc, IsUnit.unit_spec]⟩)
            rw [h0, mul_zero, add_zero]
          have hval2 : gVal (primary (p1 ^ j2 * p2 ^ (k - j2))) p1 = j2 := by
            rw [gVal_primary hne2 hp1.2, gVal_mul (pow_ne_zero _ hp1.2.ne_zero)
              (pow_ne_zero _ hp2.2.ne_zero) hp1.2, gVal_pow hp1.2.ne_zero hp1.2,
              gVal_pow hp2.2.ne_zero hp1.2, gVal_self_of_prime hp1.2, mul_one]
            have h0 : gVal p2 p1 = 0 := by
              by_contra hpos
              have hd : p1 ∣ p2 := (gVal_pos_iff hp2.2.ne_zero hp1.2).1 (Nat.pos_of_ne_zero hpos)
              rcases hd with ⟨c, hc⟩
              rcases hp2.2.irreducible.isUnit_or_isUnit hc with hu | hu
              · exact hp1.2.not_isUnit hu
              · exact hne12 (primary_unique hp1.1 hp2.1 ⟨hu.unit, by rw [hc, IsUnit.unit_spec]⟩)
            rw [h0, mul_zero, add_zero]
          rw [← hval1, heq, hval2]
        · intro z hz
          rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, hzn⟩
          have hzne := isPrimary_ne_zero hzp
          have hpf : gPrimeFactors z ⊆ {p1, p2} := by
            intro p hp
            have hpp := (mem_gPrimeFactors.1 hp).2.1
            have hdp : gnorm p ∣ q ^ k := hzn ▸ gnorm_dvd_of_dvd (mem_gPrimeFactors.1 hp).2.2
            have hgnp : gnorm p = q := by
              rcases primaryPrime_dichotomy hpp with rfl | ⟨hqp, _⟩ | ⟨r, hrp, hr3, rfl⟩
              · rw [gnorm_gSqrtNeg2] at hdp
                have h2q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1
                  (Nat.prime_two.dvd_of_dvd_pow hdp)
                exact absurd h2q.symm hq2
              · exact (Nat.prime_dvd_prime_iff_eq hqp hq).1 (hqp.dvd_of_dvd_pow hdp)
              · rw [gnorm_natCast] at hdp
                have hrq := (Nat.prime_dvd_prime_iff_eq hrp hq).1
                  (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
                rw [hrq] at hr3; omega
            have hmem : p ∈ (gPrimaryPrimes q).filter (fun p => gnorm p = q) :=
              Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hpp, hgnp.le⟩, hgnp⟩
            rwa [hset12] at hmem
          have hprod_eq : ∏ p ∈ gPrimeFactors z, p ^ gVal z p =
              p1 ^ gVal z p1 * p2 ^ gVal z p2 := by
            have h1 : ∏ p ∈ gPrimeFactors z, p ^ gVal z p =
                ∏ p ∈ ({p1, p2} : Finset ZInt), p ^ gVal z p :=
              Finset.prod_subset hpf (fun p hp hnot => by
                rw [gVal_eq_zero_of_not_mem hzne
                  (by rcases Finset.mem_insert.1 hp with rfl | h2
                      · exact hp1
                      · rw [Finset.mem_singleton.1 h2]; exact hp2) hnot, pow_zero])
            rw [h1, Finset.prod_pair hne12]
          have hsum_val : gVal z p1 + gVal z p2 = k := by
            have hgn_eq : gnorm z = q ^ (gVal z p1 + gVal z p2) := by
              rw [gnorm_eq_prod_gPrimeFactors hzne]
              have h1 : ∏ p ∈ gPrimeFactors z, gnorm p ^ gVal z p =
                  ∏ p ∈ ({p1, p2} : Finset ZInt), gnorm p ^ gVal z p :=
                Finset.prod_subset hpf (fun p hp hnot => by
                  rw [gVal_eq_zero_of_not_mem hzne
                    (by rcases Finset.mem_insert.1 hp with rfl | h2
                        · exact hp1
                        · rw [Finset.mem_singleton.1 h2]; exact hp2) hnot, pow_zero])
              rw [h1, Finset.prod_pair hne12, hgn1, hgn2, ← pow_add]
            have : q ^ (gVal z p1 + gVal z p2) = q ^ k := by rw [← hgn_eq, hzn]
            exact Nat.pow_right_injective hq.one_lt this
          refine ⟨gVal z p1, Finset.mem_range.2 (by omega), ?_⟩
          have hsub : k - gVal z p1 = gVal z p2 := by omega
          rw [hsub, ← hprod_eq]
          have hass := associated_prod_gPrimeFactors z hzne
          exact (associated_iff_primary_eq.1 hass).symm.trans (primary_eq_self hzp)
      rw [gRepCount, hbij, Finset.card_range]
      have hchi_one : ∀ i : ℕ, chi8 ((q ^ i : ℕ) : ZMod 8) = 1 := by
        intro i
        rw [Nat.cast_pow, map_pow]
        have hq_chi : chi8 (q : ZMod 8) = 1 := by rw [chi8_apply_nat]; simp [hq1]
        rw [hq_chi, one_pow]
      simp_rw [hchi_one]
      simp
    · -- Inert prime q ≡ 3 (mod 4)
      have hqp_prim : IsPrimaryPrime (q : ZInt) :=
        ⟨isPrimary_natCast hq.pos, prime_natCast_of_mod_eight_five_or_seven hq hq3⟩
      have hchi_q : chi8 (q : ZMod 8) = -1 := by
        rw [chi8_apply_nat]
        have hn13 : ¬ (Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3) := by omega
        simp [hn13, hq3]
      have hsum_alt : ∑ i ∈ Finset.range (k + 1), chi8 ((q ^ i : ℕ) : ZMod 8) =
          if Even k then 1 else 0 := by
        have hrew : ∀ i : ℕ, chi8 ((q ^ i : ℕ) : ZMod 8) = (-1 : ℂ) ^ i := by
          intro i; rw [Nat.cast_pow, map_pow, hchi_q]
        simp_rw [hrew]
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hm : Even m
          · have hnot : ¬ Even (m + 1) := by rcases hm with ⟨r, rfl⟩; intro ⟨s, hs⟩; omega
            have hpow : (-1 : ℂ) ^ (m + 1) = -1 := by
              rcases hm with ⟨r, rfl⟩; rw [pow_succ, ← two_mul, pow_mul]; norm_num
            simp [hm, hnot, hpow]
          · have hev : Even (m + 1) := by
              rw [Nat.not_even_iff_odd] at hm; rcases hm with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
            have hpow : (-1 : ℂ) ^ (m + 1) = 1 := by
              rcases hev with ⟨r, hr⟩; rw [hr, ← two_mul, pow_mul]; norm_num
            simp [hm, hev, hpow]
      rw [hsum_alt]
      by_cases hev : Even k
      · rcases hev with ⟨m, rfl⟩
        have hset : gPrimaryNormSet (q ^ (m + m)) = {primary ((q : ZInt) ^ m)} := by
          ext z
          simp only [mem_gPrimaryNormSet, Finset.mem_singleton]
          constructor
          · rintro ⟨hzp, hzn⟩
            have hzne := isPrimary_ne_zero hzp
            have hpf : gPrimeFactors z ⊆ {(q : ZInt)} := by
              intro p hp
              rw [Finset.mem_singleton]
              have hpp := (mem_gPrimeFactors.1 hp).2.1
              have hdp : gnorm p ∣ q ^ (m + m) := hzn ▸ gnorm_dvd_of_dvd (mem_gPrimeFactors.1 hp).2.2
              rcases primaryPrime_dichotomy hpp with rfl | ⟨hqp, hq1⟩ | ⟨r, hrp, _, rfl⟩
              · rw [gnorm_gSqrtNeg2] at hdp
                have h2q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1
                  (Nat.prime_two.dvd_of_dvd_pow hdp)
                exact absurd h2q.symm hq2
              · have hqe := (Nat.prime_dvd_prime_iff_eq hqp hq).1 (hqp.dvd_of_dvd_pow hdp)
                rw [hqe] at hq1; omega
              · rw [gnorm_natCast] at hdp
                have hrq := (Nat.prime_dvd_prime_iff_eq hrp hq).1
                  (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
                rw [hrq]
            have hgn_val : gnorm z = q ^ (2 * gVal z (q : ZInt)) := by
              rw [gnorm_eq_prod_gPrimeFactors hzne]
              have h1 : ∏ p ∈ gPrimeFactors z, gnorm p ^ gVal z p =
                  ∏ p ∈ ({(q : ZInt)} : Finset ZInt), gnorm p ^ gVal z p :=
                Finset.prod_subset hpf (fun p hp hnot => by
                  rw [Finset.mem_singleton.1 hp] at hnot ⊢
                  rw [gVal_eq_zero_of_not_mem hzne hqp_prim hnot, pow_zero])
              rw [h1, Finset.prod_singleton, gnorm_natCast, ← pow_mul]
            have hval : gVal z (q : ZInt) = m := by
              have : q ^ (2 * gVal z (q : ZInt)) = q ^ (m + m) := by rw [← hgn_val, hzn]
              have he := Nat.pow_right_injective hq.one_lt this
              omega
            have hprod : ∏ p ∈ gPrimeFactors z, p ^ gVal z p = (q : ZInt) ^ m := by
              have h1 : ∏ p ∈ gPrimeFactors z, p ^ gVal z p =
                  ∏ p ∈ ({(q : ZInt)} : Finset ZInt), p ^ gVal z p :=
                Finset.prod_subset hpf (fun p hp hnot => by
                  rw [Finset.mem_singleton.1 hp] at hnot ⊢
                  rw [gVal_eq_zero_of_not_mem hzne hqp_prim hnot, pow_zero])
              rw [h1, Finset.prod_singleton, hval]
            have hass := associated_prod_gPrimeFactors z hzne
            rw [hprod] at hass
            exact (primary_eq_self hzp).symm.trans (associated_iff_primary_eq.1 hass)
          · rintro rfl
            refine ⟨isPrimary_primary (pow_ne_zero m hqp_prim.2.ne_zero), ?_⟩
            rw [gnorm_primary, gnorm_pow, gnorm_natCast, ← pow_mul, two_mul]
        rw [gRepCount, hset, Finset.card_singleton, Nat.cast_one]
        simp [Even.add_self]
      · have hemp : gPrimaryNormSet (q ^ k) = ∅ := by
          ext z
          simp only [mem_gPrimaryNormSet, Finset.notMem_empty, iff_false, not_and]
          intro hzp hzn
          have hzne := isPrimary_ne_zero hzp
          have hpf : gPrimeFactors z ⊆ {(q : ZInt)} := by
            intro p hp
            rw [Finset.mem_singleton]
            have hpp := (mem_gPrimeFactors.1 hp).2.1
            have hdp : gnorm p ∣ q ^ k := hzn ▸ gnorm_dvd_of_dvd (mem_gPrimeFactors.1 hp).2.2
            rcases primaryPrime_dichotomy hpp with rfl | ⟨hqp, hq1⟩ | ⟨r, hrp, _, rfl⟩
            · rw [gnorm_gSqrtNeg2] at hdp
              have h2q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1
                (Nat.prime_two.dvd_of_dvd_pow hdp)
              exact absurd h2q.symm hq2
            · have hqe := (Nat.prime_dvd_prime_iff_eq hqp hq).1 (hqp.dvd_of_dvd_pow hdp)
              rw [hqe] at hq1; omega
            · rw [gnorm_natCast] at hdp
              have hrq := (Nat.prime_dvd_prime_iff_eq hrp hq).1
                (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
              rw [hrq]
          have hgn_val : gnorm z = q ^ (2 * gVal z (q : ZInt)) := by
            rw [gnorm_eq_prod_gPrimeFactors hzne]
            have h1 : ∏ p ∈ gPrimeFactors z, gnorm p ^ gVal z p =
                ∏ p ∈ ({(q : ZInt)} : Finset ZInt), gnorm p ^ gVal z p :=
              Finset.prod_subset hpf (fun p hp hnot => by
                rw [Finset.mem_singleton.1 hp] at hnot ⊢
                rw [gVal_eq_zero_of_not_mem hzne hqp_prim hnot, pow_zero])
            rw [h1, Finset.prod_singleton, gnorm_natCast, ← pow_mul]
          have : q ^ (2 * gVal z (q : ZInt)) = q ^ k := by rw [← hgn_val, hzn]
          have he := Nat.pow_right_injective hq.one_lt this
          exact hev ⟨gVal z (q : ZInt), by omega⟩
        rw [gRepCount, hemp, Finset.card_empty, Nat.cast_zero, ite_eq_right hev]

/-- Jacobi's two-square identity: the number of primary Gaussian integers of norm `n`
equals `(1 * χ₄)(n)`. -/
theorem gRepCount_eq_zetaMul_chi8 (n : ℕ) :
    (gRepCount n : ℂ) = chi8.zetaMul n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [gRepCount_zero]
    by_cases hn1 : n = 1
    · subst hn1; rw [gRepCount_one, Nat.cast_one, chi8.isMultiplicative_zetaMul.map_one]
    have hgt1 : 1 < n := by omega
    let p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    let k := n.factorization p
    have hpk : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ k
    have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk
    have hcop : Nat.Coprime (p ^ k) m := by
      have h1 := Nat.coprime_ordCompl hp hn0
      exact h1.pow_left k
    have hk_pos : 0 < k := by
      exact Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.minFac_dvd n)
    have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
    have hm_lt : m < n := Nat.div_lt_self (by omega) hpk_gt1
    rw [← hmul, gRepCount_mul_of_coprime hcop, Nat.cast_mul,
      chi8.isMultiplicative_zetaMul.map_mul_of_coprime hcop,
      gRepCount_prime_pow hp k, ih m hm_lt]

/-- Dedekind zeta function of `ℚ(i)`, defined as `ζ(s) L(s, χ₄)`. -/
def gZeta (s : ℂ) : ℂ :=
  riemannZeta s * chi8.LFunction s

lemma LSeriesSummable_gRepCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (gRepCount n : ℂ)) s := by
  refine (LSeriesSummable_congr s (fun {n} _ => gRepCount_eq_zetaMul_chi8 n)).2 ?_
  exact chi8.LSeriesSummable_zetaMul hs

lemma LSeries_gRepCount_eq_gZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (gRepCount n : ℂ)) s = gZeta s := by
  rw [LSeries_congr (fun {n} _ => gRepCount_eq_zetaMul_chi8 n) s]
  exact OAI.LargePrimeGaps.LSeries_zetaMul_eq chi8 hs

lemma gZeta_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ gZeta s :=
  (differentiableAt_riemannZeta hs).mul
    ((DirichletCharacter.differentiable_LFunction chi8_ne_one).differentiableAt)

lemma gZeta_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) (_hs1 : s ≠ 1) : gZeta s ≠ 0 :=
  mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re chi8 (.inl chi8_ne_one) hs)

lemma chi8_LFunction_one_pos : 0 < (chi8.LFunction 1).re ∧ (chi8.LFunction 1).im = 0 :=
  ⟨OAI.LargePrimeGaps.quadratic_LFunction_re_pos_one chi8_ne_one chi8_sq,
    OAI.LargePrimeGaps.quadratic_LFunction_im chi8_ne_one chi8_sq (x := 1) zero_lt_one⟩

set_option maxHeartbeats 800000 in
lemma gZeta_re_neg_near_one :
    ∃ β₀ : ℝ, 99 / 100 ≤ β₀ ∧ β₀ < 1 ∧
      ∀ β : ℝ, β₀ ≤ β → β < 1 → (gZeta (β : ℂ)).im = 0 ∧ (gZeta (β : ℂ)).re < 0 := by
  have hc : Continuous (fun x : ℝ => (chi8.LFunction (x : ℂ)).re) :=
    Complex.continuous_re.comp
      ((DirichletCharacter.differentiable_LFunction chi8_ne_one).continuous.comp
        Complex.continuous_ofReal)
  have h1 : 0 < (chi8.LFunction (1 : ℂ)).re := chi8_LFunction_one_pos.1
  have hev : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), 0 < (chi8.LFunction (x : ℂ)).re :=
    (hc.continuousAt.tendsto).eventually (lt_mem_nhds h1)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let β₀ := max (99 / 100 : ℝ) (1 - δ / 2)
  refine ⟨β₀, le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ]), fun β hβ0 hβ1 => ?_⟩
  have hβ99 : 99 / 100 ≤ β := le_trans (le_max_left _ _) hβ0
  have hβpos : 0 < β := by linarith only [hβ99]
  have hdist : dist β 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith only [hβ1])]
    have : 1 - δ / 2 ≤ β := le_trans (le_max_right _ _) hβ0
    linarith only [this, hδ]
  have hchi_re : 0 < (chi8.LFunction (β : ℂ)).re := hball hdist
  have hchi_im : (chi8.LFunction (β : ℂ)).im = 0 :=
    OAI.LargePrimeGaps.quadratic_LFunction_im chi8_ne_one chi8_sq hβpos
  have hz_re : (riemannZeta (β : ℂ)).re < 0 :=
    OAI.LargePrimeGaps.zeta_re_neg_near_one hβ99 hβ1
  have hz_im : (riemannZeta (β : ℂ)).im = 0 := by
    have hreg := OAI.LargePrimeGaps.zetaRegular_eq (s := (β : ℂ)) (by simpa using hβpos)
      (by intro h; have := congrArg Complex.re h; simp at this; linarith only [this, hβ1])
    have him_reg : (OAI.LargePrimeGaps.zetaRegular (β : ℂ)).im = 0 := by
      unfold OAI.LargePrimeGaps.zetaRegular
      apply OAI.LargePrimeGaps.regularSeries_im_zero
      · intro n; unfold OAI.LargePrimeGaps.positiveCoefficients; split_ifs <;> simp
      · simp
      · exact zero_le_one
      · intro t ht; exact OAI.LargePrimeGaps.discrepancy_constant_bound ht.le
      · exact hβpos
    have hpole_im : ((1 : ℂ) / ((β : ℂ) - 1)).im = 0 := by
      have : (1 : ℂ) / ((β : ℂ) - 1) = (((1 : ℝ) / (β - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    have hsub := congrArg Complex.im hreg
    simp only [Complex.sub_im, him_reg, hpole_im, sub_zero] at hsub
    exact hsub.symm
  refine ⟨?_, ?_⟩
  · simp [gZeta, Complex.mul_im, hz_im, hchi_im]
  · simp only [gZeta, Complex.mul_re, hz_im, hchi_im, mul_zero, sub_zero]
    exact mul_neg_of_neg_of_pos hz_re hchi_re


end
end Zneg2Chen
