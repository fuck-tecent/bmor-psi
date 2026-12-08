import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters

open scoped BigOperators Classical ComplexConjugate
open Finset Complex Filter Topology Set MeasureTheory

namespace GaussianChen

noncomputable section

/-!
## Part 1: Jacobi Two-Square Formula and Dedekind Zeta `gZeta` for `ℚ(i)`

We construct the unique nonprincipal Dirichlet character `chi4` mod 4, prove Jacobi's
formula `gRepCount n = chi4.zetaMul n`, and identify `LSeries gRepCount = gZeta` on `Re(s) > 1`.
-/

private def chi4Int (x : ZMod 4) : ℤ :=
  match x.val with
  | 1 => 1
  | 3 => -1
  | _ => 0

/-- The unique nonprincipal Dirichlet character modulo 4 (`χ₄`). -/
def chi4 : DirichletCharacter ℂ 4 where
  toFun x := (chi4Int x : ℂ)
  map_one' := by exact_mod_cast (by decide : chi4Int 1 = 1)
  map_mul' a b := by
    have hint : ∀ x y : ZMod 4, chi4Int (x * y) = chi4Int x * chi4Int y := by decide
    have h := congrArg (Int.cast (R := ℂ)) (hint a b)
    simpa only [Int.cast_mul] using h
  map_nonunit' a ha := by
    fin_cases a
    · exact_mod_cast (by decide : chi4Int 0 = 0)
    · exfalso; exact ha isUnit_one
    · exact_mod_cast (by decide : chi4Int 2 = 0)
    · exfalso; exact ha ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

lemma chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hL : chi4 (3 : ZMod 4) = -1 := by
    change (chi4Int (3 : ZMod 4) : ℂ) = -1
    exact_mod_cast (by decide : chi4Int 3 = -1)
  have hR : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 := by
    apply MulChar.one_apply
    exact ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  rw [hL, hR] at h3
  norm_num at h3

lemma chi4_sq : chi4 ^ 2 = 1 := by
  ext u
  have hu : u = 1 ∨ u = ⟨3, 3, by decide, by decide⟩ := by
    have hv : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 := by
      have : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      exact this u.val
    rcases hv with h0 | h1 | h2 | h3
    · exfalso
      have h0' : IsUnit (0 : ZMod 4) := h0 ▸ u.isUnit
      rcases h0' with ⟨v, hv⟩
      have h10 : (1 : ZMod 4) = 0 := by
        calc (1 : ZMod 4) = v.val * v.inv := v.val_inv.symm
          _ = 0 * v.inv := by rw [hv]
          _ = 0 := zero_mul _
      exact (by decide : (1 : ZMod 4) ≠ 0) h10
    · left; exact Units.ext h1
    · exfalso
      have h2' : IsUnit (2 : ZMod 4) := h2 ▸ u.isUnit
      rcases h2' with ⟨v, hv⟩
      have hmul : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by decide
      have : (2 : ZMod 4) = 0 := by
        calc (2 : ZMod 4) = (2 : ZMod 4) * (v.val * v.inv) := by rw [v.val_inv, mul_one]
          _ = ((2 : ZMod 4) * v.val) * v.inv := by ring
          _ = ((2 : ZMod 4) * (2 : ZMod 4)) * v.inv := by rw [hv]
          _ = 0 := by rw [hmul, zero_mul]
      exact (by decide : (2 : ZMod 4) ≠ 0) this
    · right; exact Units.ext h3
  rcases hu with rfl | rfl
  · simp
  · rw [sq, MulChar.mul_apply]
    have h3 : chi4 (3 : ZMod 4) = -1 := by
      change (chi4Int (3 : ZMod 4) : ℂ) = -1
      exact_mod_cast (by decide : chi4Int 3 = -1)
    have h1 : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
      MulChar.one_apply ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
    change chi4 (3 : ZMod 4) * chi4 (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4)
    rw [h3, h1]; norm_num

lemma chi4_apply_nat (n : ℕ) :
    chi4 (n : ZMod 4) =
      if Nat.mod n 4 = 1 then 1 else if Nat.mod n 4 = 3 then -1 else 0 := by
  have hcast : (n : ZMod 4) = ((Nat.mod n 4 : ℕ) : ZMod 4) := by
    have h : 4 * (n / 4) + Nat.mod n 4 = n := Nat.div_add_mod n 4
    calc (n : ZMod 4) = ((4 * (n / 4) + Nat.mod n 4 : ℕ) : ZMod 4) := by rw [h]
      _ = ((4 : ℕ) : ZMod 4) * ((n / 4 : ℕ) : ZMod 4) + ((Nat.mod n 4 : ℕ) : ZMod 4) := by
          push_cast; ring
      _ = ((Nat.mod n 4 : ℕ) : ZMod 4) := by
          have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
          rw [h4, zero_mul, zero_add]
  rw [hcast]
  have hlt : Nat.mod n 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases h : Nat.mod n 4
  · change (chi4Int (0 : ZMod 4) : ℂ) = 0
    exact_mod_cast (by decide : chi4Int 0 = 0)
  · change (chi4Int (1 : ZMod 4) : ℂ) = 1
    exact_mod_cast (by decide : chi4Int 1 = 1)
  · change (chi4Int (2 : ZMod 4) : ℂ) = 0
    exact_mod_cast (by decide : chi4Int 2 = 0)
  · change (chi4Int (3 : ZMod 4) : ℂ) = -1
    exact_mod_cast (by decide : chi4Int 3 = -1)

/-- The finite set of primary Gaussian integers of exact norm `n`. -/
def gPrimaryNormSet (n : ℕ) : Finset GaussianInt :=
  (gPrimaryBall n).filter (fun z => gnorm z = n)

lemma mem_gPrimaryNormSet {n : ℕ} {z : GaussianInt} :
    z ∈ gPrimaryNormSet n ↔ IsPrimary z ∧ gnorm z = n := by
  simp only [gPrimaryNormSet, Finset.mem_filter, mem_gPrimaryBall]
  exact ⟨fun ⟨⟨hp, _⟩, heq⟩ => ⟨hp, heq⟩, fun ⟨hp, heq⟩ => ⟨⟨hp, heq.le⟩, heq⟩⟩

/-- Number of primary Gaussian integers of norm `n` (equals `r₂(n) / 4` for `n ≥ 1`). -/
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
    (X : ℕ) (f : GaussianInt → M) :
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

lemma associated_of_mul_left_cancel {a b c : GaussianInt} (ha : a ≠ 0)
    (h : Associated (a * b) (a * c)) : Associated b c := by
  rcases h with ⟨u, hu⟩
  refine ⟨u, mul_left_cancel₀ ha ?_⟩
  calc a * (b * (u : GaussianInt)) = a * b * (u : GaussianInt) := by ring
    _ = a * c := hu

/-- Primary integers with coprime norms are coprime in `ℤ[i]`. -/
lemma isCoprime_of_coprime_gnorm {x y : GaussianInt} (h : Nat.Coprime (gnorm x) (gnorm y)) :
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
      · rw [gnorm_gOnePlusI] at hdp ⊢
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

/-- Prime-power evaluation of `chi4.zetaMul`. -/
private lemma chi4_zetaMul_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    chi4.zetaMul (q ^ k) = ∑ i ∈ Finset.range (k + 1), chi4 ((q ^ i : ℕ) : ZMod 4) := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.mul_apply]
  have hanti : ∑ x ∈ (q ^ k).divisorsAntidiagonal,
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 *
          (toArithmeticFunction (fun n : ℕ => chi4 (n : ZMod 4))) x.2 =
      ∑ d ∈ (q ^ k).divisors,
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (q ^ k / d) *
          (toArithmeticFunction (fun n : ℕ => chi4 (n : ZMod 4))) d :=
    Nat.sum_divisorsAntidiagonal' (f := fun a b =>
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) a *
        (toArithmeticFunction (fun n : ℕ => chi4 (n : ZMod 4))) b)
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
  have hchi : (toArithmeticFunction (fun n : ℕ => chi4 (n : ZMod 4))) (q ^ i) =
      chi4 ((q ^ i : ℕ) : ZMod 4) := by
    change (if q ^ i = 0 then 0 else chi4 ((q ^ i : ℕ) : ZMod 4)) = _
    rw [ite_eq_right_iff.2 (fun h => absurd h hne1)]
  rw [hzeta, hchi, one_mul]

/-- Prime-power evaluation of `gRepCount` matching `chi4.zetaMul`. -/
private lemma gRepCount_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    (gRepCount (q ^ k) : ℂ) = chi4.zetaMul (q ^ k) := by
  rw [chi4_zetaMul_prime_pow hq k]
  by_cases hq2 : q = 2
  · subst hq2
    -- Every primary z with gnorm z = 2^k equals primary (gOnePlusI ^ k)
    have hset : gPrimaryNormSet (2 ^ k) = {primary (gOnePlusI ^ k)} := by
      ext z
      simp only [mem_gPrimaryNormSet, Finset.mem_singleton]
      constructor
      · rintro ⟨hzp, hzn⟩
        have hzne := isPrimary_ne_zero hzp
        have hpf : gPrimeFactors z ⊆ {gOnePlusI} := by
          intro p hp
          rw [Finset.mem_singleton]
          have hpp := (mem_gPrimeFactors.1 hp).2.1
          have hdp : gnorm p ∣ 2 ^ k := hzn ▸ gnorm_dvd_of_dvd (mem_gPrimeFactors.1 hp).2.2
          rcases primaryPrime_dichotomy hpp with h1 | ⟨hqp, hq1⟩ | ⟨r, hrp, hr3, rfl⟩
          · exact h1
          · have h2d := hqp.dvd_of_dvd_pow hdp
            have h2e := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h2d
            rw [h2e] at hq1; norm_num at hq1
          · rw [gnorm_natCast] at hdp
            have hrd := hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp)
            have hre := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 hrd
            rw [hre] at hr3; exact absurd hr3 (by decide)
        have hgn_val : gnorm z = 2 ^ gVal z gOnePlusI := by
          rw [gnorm_eq_prod_gPrimeFactors hzne]
          by_cases hmem : gOnePlusI ∈ gPrimeFactors z
          · have heq : gPrimeFactors z = {gOnePlusI} :=
              Finset.Subset.antisymm hpf (Finset.singleton_subset_iff.2 hmem)
            rw [heq, Finset.prod_singleton, gnorm_gOnePlusI]
          · have hemp : gPrimeFactors z = ∅ := by
              ext p; simp only [Finset.notMem_empty, iff_false]
              intro hp; exact hmem ((Finset.mem_singleton.1 (hpf hp)) ▸ hp)
            rw [hemp, Finset.prod_empty,
              gVal_eq_zero_of_not_mem hzne isPrimaryPrime_gOnePlusI hmem, pow_zero]
        have hk : gVal z gOnePlusI = k := by
          have : 2 ^ gVal z gOnePlusI = 2 ^ k := by rw [← hgn_val, hzn]
          exact Nat.pow_right_injective (by norm_num : 1 < 2) this
        have hass := associated_prod_gPrimeFactors z hzne
        have hprod : ∏ p ∈ gPrimeFactors z, p ^ gVal z p = gOnePlusI ^ k := by
          by_cases hmem : gOnePlusI ∈ gPrimeFactors z
          · have heq : gPrimeFactors z = {gOnePlusI} :=
              Finset.Subset.antisymm hpf (Finset.singleton_subset_iff.2 hmem)
            rw [heq, Finset.prod_singleton, hk]
          · have hemp : gPrimeFactors z = ∅ := by
              ext p; simp only [Finset.notMem_empty, iff_false]
              intro hp; exact hmem ((Finset.mem_singleton.1 (hpf hp)) ▸ hp)
            have hk0 : k = 0 := by
              rw [← hk, gVal_eq_zero_of_not_mem hzne isPrimaryPrime_gOnePlusI hmem]
            rw [hemp, Finset.prod_empty, hk0, pow_zero]
        rw [hprod] at hass
        exact (primary_eq_self hzp).symm.trans (associated_iff_primary_eq.1 hass)
      · rintro rfl
        refine ⟨isPrimary_primary (pow_ne_zero k isPrimaryPrime_gOnePlusI.2.ne_zero), ?_⟩
        rw [gnorm_primary, gnorm_pow, gnorm_gOnePlusI]
    rw [gRepCount, hset, Finset.card_singleton, Nat.cast_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      have h2i : Nat.mod (2 ^ i) 4 = 2 ∨ Nat.mod (2 ^ i) 4 = 0 := by
        cases i with
        | zero => exact absurd rfl hi
        | succ j =>
          cases j with
          | zero => left; decide
          | succ m =>
            right
            change 2 ^ (m + 1 + 1) % 4 = 0
            rw [Nat.mod_eq_zero_of_dvd]
            exact ⟨2 ^ m, by ring⟩
      rw [chi4_apply_nat]
      rcases h2i with h | h <;> simp [h]
    · intro h0; exfalso; exact h0 (Finset.mem_range.2 (Nat.succ_pos k))
  · have hqodd : Nat.mod q 4 = 1 ∨ Nat.mod q 4 = 3 := by
      have hq2' := hq.two_le
      have hlt := Nat.mod_lt q (by norm_num : 0 < 4)
      have hdiv : 4 * (q / 4) + Nat.mod q 4 = q := Nat.div_add_mod q 4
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
              · rw [gnorm_gOnePlusI] at hdp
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
                ∏ p ∈ ({p1, p2} : Finset GaussianInt), p ^ gVal z p :=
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
                  ∏ p ∈ ({p1, p2} : Finset GaussianInt), gnorm p ^ gVal z p :=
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
      have hchi_one : ∀ i : ℕ, chi4 ((q ^ i : ℕ) : ZMod 4) = 1 := by
        intro i
        rw [Nat.cast_pow, map_pow]
        have hq_chi : chi4 (q : ZMod 4) = 1 := by rw [chi4_apply_nat, hq1]; simp
        rw [hq_chi, one_pow]
      simp_rw [hchi_one]
      simp
    · -- Inert prime q ≡ 3 (mod 4)
      have hqp_prim : IsPrimaryPrime (q : GaussianInt) := by
        have : Fact q.Prime := ⟨hq⟩
        have hp : Prime (q : GaussianInt) :=
          (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime q).2 hq3
        exact ⟨isPrimary_natCast hq.pos, hp⟩
      have hchi_q : chi4 (q : ZMod 4) = -1 := by rw [chi4_apply_nat, hq3]; simp
      have hsum_alt : ∑ i ∈ Finset.range (k + 1), chi4 ((q ^ i : ℕ) : ZMod 4) =
          if Even k then 1 else 0 := by
        have hrew : ∀ i : ℕ, chi4 ((q ^ i : ℕ) : ZMod 4) = (-1 : ℂ) ^ i := by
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
        have hset : gPrimaryNormSet (q ^ (m + m)) = {primary ((q : GaussianInt) ^ m)} := by
          ext z
          simp only [mem_gPrimaryNormSet, Finset.mem_singleton]
          constructor
          · rintro ⟨hzp, hzn⟩
            have hzne := isPrimary_ne_zero hzp
            have hpf : gPrimeFactors z ⊆ {(q : GaussianInt)} := by
              intro p hp
              rw [Finset.mem_singleton]
              have hpp := (mem_gPrimeFactors.1 hp).2.1
              have hdp : gnorm p ∣ q ^ (m + m) := hzn ▸ gnorm_dvd_of_dvd (mem_gPrimeFactors.1 hp).2.2
              rcases primaryPrime_dichotomy hpp with rfl | ⟨hqp, hq1⟩ | ⟨r, hrp, _, rfl⟩
              · rw [gnorm_gOnePlusI] at hdp
                have h2q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1
                  (Nat.prime_two.dvd_of_dvd_pow hdp)
                exact absurd h2q.symm hq2
              · have hqe := (Nat.prime_dvd_prime_iff_eq hqp hq).1 (hqp.dvd_of_dvd_pow hdp)
                rw [hqe] at hq1; omega
              · rw [gnorm_natCast] at hdp
                have hrq := (Nat.prime_dvd_prime_iff_eq hrp hq).1
                  (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
                rw [hrq]
            have hgn_val : gnorm z = q ^ (2 * gVal z (q : GaussianInt)) := by
              rw [gnorm_eq_prod_gPrimeFactors hzne]
              have h1 : ∏ p ∈ gPrimeFactors z, gnorm p ^ gVal z p =
                  ∏ p ∈ ({(q : GaussianInt)} : Finset GaussianInt), gnorm p ^ gVal z p :=
                Finset.prod_subset hpf (fun p hp hnot => by
                  rw [Finset.mem_singleton.1 hp] at hnot ⊢
                  rw [gVal_eq_zero_of_not_mem hzne hqp_prim hnot, pow_zero])
              rw [h1, Finset.prod_singleton, gnorm_natCast, ← pow_mul]
            have hval : gVal z (q : GaussianInt) = m := by
              have : q ^ (2 * gVal z (q : GaussianInt)) = q ^ (m + m) := by rw [← hgn_val, hzn]
              have he := Nat.pow_right_injective hq.one_lt this
              omega
            have hprod : ∏ p ∈ gPrimeFactors z, p ^ gVal z p = (q : GaussianInt) ^ m := by
              have h1 : ∏ p ∈ gPrimeFactors z, p ^ gVal z p =
                  ∏ p ∈ ({(q : GaussianInt)} : Finset GaussianInt), p ^ gVal z p :=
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
          have hpf : gPrimeFactors z ⊆ {(q : GaussianInt)} := by
            intro p hp
            rw [Finset.mem_singleton]
            have hpp := (mem_gPrimeFactors.1 hp).2.1
            have hdp : gnorm p ∣ q ^ k := hzn ▸ gnorm_dvd_of_dvd (mem_gPrimeFactors.1 hp).2.2
            rcases primaryPrime_dichotomy hpp with rfl | ⟨hqp, hq1⟩ | ⟨r, hrp, _, rfl⟩
            · rw [gnorm_gOnePlusI] at hdp
              have h2q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1
                (Nat.prime_two.dvd_of_dvd_pow hdp)
              exact absurd h2q.symm hq2
            · have hqe := (Nat.prime_dvd_prime_iff_eq hqp hq).1 (hqp.dvd_of_dvd_pow hdp)
              rw [hqe] at hq1; omega
            · rw [gnorm_natCast] at hdp
              have hrq := (Nat.prime_dvd_prime_iff_eq hrp hq).1
                (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
              rw [hrq]
          have hgn_val : gnorm z = q ^ (2 * gVal z (q : GaussianInt)) := by
            rw [gnorm_eq_prod_gPrimeFactors hzne]
            have h1 : ∏ p ∈ gPrimeFactors z, gnorm p ^ gVal z p =
                ∏ p ∈ ({(q : GaussianInt)} : Finset GaussianInt), gnorm p ^ gVal z p :=
              Finset.prod_subset hpf (fun p hp hnot => by
                rw [Finset.mem_singleton.1 hp] at hnot ⊢
                rw [gVal_eq_zero_of_not_mem hzne hqp_prim hnot, pow_zero])
            rw [h1, Finset.prod_singleton, gnorm_natCast, ← pow_mul]
          have : q ^ (2 * gVal z (q : GaussianInt)) = q ^ k := by rw [← hgn_val, hzn]
          have he := Nat.pow_right_injective hq.one_lt this
          exact hev ⟨gVal z (q : GaussianInt), by omega⟩
        rw [gRepCount, hemp, Finset.card_empty, Nat.cast_zero, ite_eq_right hev]

/-- Jacobi's two-square identity: the number of primary Gaussian integers of norm `n`
equals `(1 * χ₄)(n)`. -/
theorem gRepCount_eq_zetaMul_chi4 (n : ℕ) :
    (gRepCount n : ℂ) = chi4.zetaMul n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [gRepCount_zero]
    by_cases hn1 : n = 1
    · subst hn1; rw [gRepCount_one, Nat.cast_one, chi4.isMultiplicative_zetaMul.map_one]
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
      chi4.isMultiplicative_zetaMul.map_mul_of_coprime hcop,
      gRepCount_prime_pow hp k, ih m hm_lt]

/-- Dedekind zeta function of `ℚ(i)`, defined as `ζ(s) L(s, χ₄)`. -/
def gZeta (s : ℂ) : ℂ :=
  riemannZeta s * chi4.LFunction s

lemma LSeriesSummable_gRepCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (gRepCount n : ℂ)) s := by
  refine (LSeriesSummable_congr s (fun {n} _ => gRepCount_eq_zetaMul_chi4 n)).2 ?_
  exact chi4.LSeriesSummable_zetaMul hs

lemma LSeries_gRepCount_eq_gZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (gRepCount n : ℂ)) s = gZeta s := by
  rw [LSeries_congr (fun {n} _ => gRepCount_eq_zetaMul_chi4 n) s]
  exact OAI.LargePrimeGaps.LSeries_zetaMul_eq chi4 hs

lemma gZeta_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ gZeta s :=
  (differentiableAt_riemannZeta hs).mul
    ((DirichletCharacter.differentiable_LFunction chi4_ne_one).differentiableAt)

lemma gZeta_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) (_hs1 : s ≠ 1) : gZeta s ≠ 0 :=
  mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) hs)

lemma chi4_LFunction_one_pos : 0 < (chi4.LFunction 1).re ∧ (chi4.LFunction 1).im = 0 :=
  ⟨OAI.LargePrimeGaps.quadratic_LFunction_re_pos_one chi4_ne_one chi4_sq,
    OAI.LargePrimeGaps.quadratic_LFunction_im chi4_ne_one chi4_sq (x := 1) zero_lt_one⟩

lemma gZeta_re_neg_near_one :
    ∃ β₀ : ℝ, 99 / 100 ≤ β₀ ∧ β₀ < 1 ∧
      ∀ β : ℝ, β₀ ≤ β → β < 1 → (gZeta (β : ℂ)).im = 0 ∧ (gZeta (β : ℂ)).re < 0 := by
  have hc : Continuous (fun x : ℝ => (chi4.LFunction (x : ℂ)).re) :=
    Complex.continuous_re.comp
      ((DirichletCharacter.differentiable_LFunction chi4_ne_one).continuous.comp
        Complex.continuous_ofReal)
  have h1 : 0 < (chi4.LFunction (1 : ℂ)).re := chi4_LFunction_one_pos.1
  have hev : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), 0 < (chi4.LFunction (x : ℂ)).re :=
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
  have hchi_re : 0 < (chi4.LFunction (β : ℂ)).re := hball hdist
  have hchi_im : (chi4.LFunction (β : ℂ)).im = 0 :=
    OAI.LargePrimeGaps.quadratic_LFunction_im chi4_ne_one chi4_sq hβpos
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

/-!
## Part 2: Hecke Dirichlet Series, Convolution Identities, and 3-4-1 Inequality
-/

/-- Dirichlet series coefficient `a_χ(n) = ∑_{N(z)=n, z primary} χ(z)`. -/
def gDirCoeff {d : GaussianInt} (χ : GaussianChar d) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, gCharEval χ z

/-- Möbius-twisted coefficient `∑_{N(z)=n, z primary} μ(z) χ(z)`. -/
def gMuCoeff {d : GaussianInt} (χ : GaussianChar d) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, (gMu z : ℂ) * gCharEval χ z

/-- von Mangoldt-twisted coefficient `∑_{N(z)=n, z primary} Λ(z) χ(z)`. -/
def gPrimeCoeff {d : GaussianInt} (χ : GaussianChar d) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z

/-- Logarithmic Hecke coefficient `∑_{N(p^k)=n} χ(p^k) / k = gPrimeCoeff χ n / log n`. -/
def gLogCoeff {d : GaussianInt} (χ : GaussianChar d) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else gPrimeCoeff χ n / (Real.log (n : ℝ) : ℂ)

lemma gDirCoeff_zero {d : GaussianInt} (χ : GaussianChar d) : gDirCoeff χ 0 = 0 := by
  simp [gDirCoeff, gPrimaryNormSet_zero]

lemma gDirCoeff_one {d : GaussianInt} (χ : GaussianChar d) : gDirCoeff χ 1 = 1 := by
  simp [gDirCoeff, gPrimaryNormSet_one, gCharEval_one]

lemma gMuCoeff_zero {d : GaussianInt} (χ : GaussianChar d) : gMuCoeff χ 0 = 0 := by
  simp [gMuCoeff, gPrimaryNormSet_zero]

lemma gPrimeCoeff_zero {d : GaussianInt} (χ : GaussianChar d) : gPrimeCoeff χ 0 = 0 := by
  simp [gPrimeCoeff, gPrimaryNormSet_zero]

lemma gPrimeCoeff_one {d : GaussianInt} (χ : GaussianChar d) : gPrimeCoeff χ 1 = 0 := by
  simp [gPrimeCoeff, gPrimaryNormSet_one, gLambda_one]

lemma gLogCoeff_zero {d : GaussianInt} (χ : GaussianChar d) : gLogCoeff χ 0 = 0 := by
  simp [gLogCoeff]

lemma gLogCoeff_one {d : GaussianInt} (χ : GaussianChar d) : gLogCoeff χ 1 = 0 := by
  simp [gLogCoeff]

lemma gDirCoeff_one_modOne (n : ℕ) :
    gDirCoeff (1 : GaussianChar 1) n = (gRepCount n : ℂ) := by
  unfold gDirCoeff gRepCount
  have h1 : ∀ z : GaussianInt, gCharEval (1 : GaussianChar 1) z = 1 := by
    intro z
    unfold gCharEval
    apply MulChar.one_apply
    rw [isUnit_gModMk_iff]
    exact isCoprime_one_right
  simp_rw [h1]
  simp

lemma norm_gDirCoeff_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (n : ℕ) :
    ‖gDirCoeff χ n‖ ≤ (gRepCount n : ℝ) := by
  unfold gDirCoeff gRepCount
  calc ‖∑ z ∈ gPrimaryNormSet n, gCharEval χ z‖
      ≤ ∑ z ∈ gPrimaryNormSet n, ‖gCharEval χ z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ gPrimaryNormSet n, (1 : ℝ) :=
        Finset.sum_le_sum fun z _ => norm_gCharEval_le_one hd χ z
    _ = ((gPrimaryNormSet n).card : ℝ) := by simp

lemma norm_gMuCoeff_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (n : ℕ) :
    ‖gMuCoeff χ n‖ ≤ (gRepCount n : ℝ) := by
  unfold gMuCoeff gRepCount
  calc ‖∑ z ∈ gPrimaryNormSet n, (gMu z : ℂ) * gCharEval χ z‖
      ≤ ∑ z ∈ gPrimaryNormSet n, ‖(gMu z : ℂ) * gCharEval χ z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ gPrimaryNormSet n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [norm_mul, Complex.norm_intCast]
        have hmu : |(gMu z : ℝ)| ≤ 1 := by
          unfold gMu; split_ifs
          · rw [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
          · simp
        have hc := norm_gCharEval_le_one hd χ z
        calc |(gMu z : ℝ)| * ‖gCharEval χ z‖ ≤ 1 * 1 :=
              mul_le_mul hmu hc (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = ((gPrimaryNormSet n).card : ℝ) := by simp

/-- At most 2 primary Gaussian prime powers share any exact norm `n`. -/
lemma card_gLambda_ne_zero_norm_le_two (n : ℕ) :
    ((gPrimaryNormSet n).filter (fun z => gLambda z ≠ 0)).card ≤ 2 := by
  by_cases hn1 : n ≤ 1
  · have hemp : (gPrimaryNormSet n).filter (fun z => gLambda z ≠ 0) = ∅ := by
      ext z
      simp only [Finset.mem_filter, mem_gPrimaryNormSet, Finset.notMem_empty, iff_false, not_and]
      intro ⟨hp, hgn⟩
      by_cases hn0 : n = 0
      · subst hn0; exfalso; exact isPrimary_ne_zero hp ((gnorm_eq_zero_iff z).1 hgn)
      · have hn_eq : n = 1 := by omega
        subst hn_eq
        have hz1 : z = 1 := by
          have := mem_gPrimaryNormSet.2 ⟨hp, hgn⟩
          rw [gPrimaryNormSet_one, Finset.mem_singleton] at this
          exact this
        subst hz1; simp [gLambda_one]
    rw [hemp]; simp
  let q := n.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  let S := (gPrimaryPrimes (q ^ 2)).filter (fun p => gnorm p = q ∨ gnorm p = q ^ 2)
  have hS_le : S.card ≤ 2 := by
    by_cases hq2 : q = 2
    · have hsub : S ⊆ {gOnePlusI} := by
        intro p hp
        rw [Finset.mem_singleton]
        have hpp := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hp).1).1
        have hgn := (Finset.mem_filter.1 hp).2
        rcases primaryPrime_dichotomy hpp with h1 | ⟨hqp, hq1⟩ | ⟨r, hrp, hr3, rfl⟩
        · exact h1
        · rcases hgn with h | h
          · rw [h, hq2] at hq1; norm_num at hq1
          · rw [h, hq2] at hqp; norm_num at hqp
        · rw [gnorm_natCast] at hgn
          rcases hgn with h | h
          · have : r * r = 2 := by nlinarith only [h, hq2]
            have hr2 := hrp.two_le; nlinarith only [this, hr2]
          · have : r = 2 := by nlinarith only [h, hq2, hrp.two_le]
            rw [this] at hr3; exact absurd hr3 (by decide)
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hqodd : Nat.mod q 4 = 1 ∨ Nat.mod q 4 = 3 := by
        have hq2' := hq.two_le
        have hlt := Nat.mod_lt q (by norm_num : 0 < 4)
        have hdiv : 4 * (q / 4) + Nat.mod q 4 = q := Nat.div_add_mod q 4
        have hmod2 : Nat.mod q 2 ≠ 0 := by
          intro h0
          exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 (Nat.dvd_of_mod_eq_zero h0)).symm
        have h2div : 2 * (q / 2) + Nat.mod q 2 = q := Nat.div_add_mod q 2
        have h2lt := Nat.mod_lt q (by norm_num : 0 < 2)
        omega
      have hnot_sq : ¬ Nat.Prime (q ^ 2) := by
        intro hpsq
        have heq := (Nat.prime_dvd_prime_iff_eq hq hpsq).1 (dvd_pow_self q (by norm_num))
        have hq2' := hq.two_le
        nlinarith only [heq, hq2']
      rcases hqodd with hq1 | hq3
      · have hsub : S ⊆ (gPrimaryPrimes q).filter (fun p => gnorm p = q) := by
          intro p hp
          have hpp := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hp).1).1
          have hgn := (Finset.mem_filter.1 hp).2
          have hgnq : gnorm p = q := by
            rcases hgn with h | h
            · exact h
            · exfalso
              rcases primaryPrime_dichotomy hpp with rfl | ⟨hqp, _⟩ | ⟨r, hrp, hr3, rfl⟩
              · rw [gnorm_gOnePlusI] at h
                have hq2' := hq.two_le; nlinarith only [h, hq2']
              · rw [h] at hqp; exact hnot_sq hqp
              · rw [gnorm_natCast] at h
                have : r = q := by nlinarith only [h, hrp.two_le, hq.two_le]
                rw [this] at hr3; omega
          exact Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hpp, hgnq.le⟩, hgnq⟩
        exact (Finset.card_le_card hsub).trans (card_primaryPrimes_with_gnorm_split hq hq1).le
      · have hsub : S ⊆ {(q : GaussianInt)} := by
          intro p hp
          rw [Finset.mem_singleton]
          have hpp := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hp).1).1
          have hgn := (Finset.mem_filter.1 hp).2
          rcases primaryPrime_dichotomy hpp with rfl | ⟨hqp, hq1⟩ | ⟨r, hrp, _, rfl⟩
          · rw [gnorm_gOnePlusI] at hgn
            rcases hgn with h | h
            · exact absurd h.symm hq2
            · have hq2' := hq.two_le; nlinarith only [h, hq2']
          · rcases hgn with h | h
            · rw [h] at hq1; omega
            · rw [h] at hqp; exact absurd hqp hnot_sq
          · rw [gnorm_natCast] at hgn
            rcases hgn with h | h
            · exfalso; have hr2 := hrp.two_le; have : r ∣ q := ⟨r, by nlinarith only [h]⟩
              have hreq := (Nat.prime_dvd_prime_iff_eq hrp hq).1 this
              nlinarith only [h, hreq, hr2]
            · have : r = q := by nlinarith only [h, hrp.two_le, hq.two_le]
              rw [this]
        exact (Finset.card_le_card hsub).trans (by simp)
  -- Map `(gPrimaryNormSet n).filter (gLambda ≠ 0)` injectively into `S`
  have hinj : ((gPrimaryNormSet n).filter (fun z => gLambda z ≠ 0)).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun z =>
      if h : (gPrimeFactors z).Nonempty then h.choose else 1) ?_ ?_
    · intro z hz
      have hzmem := (Finset.mem_filter.1 hz).1
      have hlam := (Finset.mem_filter.1 hz).2
      rcases mem_gPrimaryNormSet.1 hzmem with ⟨hzp, hzn⟩
      have hex : ∃ p ∈ gPrimeFactors z, z = primary (p ^ gVal z p) := by
        by_contra hall; push Not at hall; apply hlam
        unfold gLambda; refine Finset.sum_eq_zero fun p hp => by simp [hall p hp]
      obtain ⟨p, hp, hzp_eq⟩ := hex
      have hne_pf : (gPrimeFactors z).Nonempty := ⟨p, hp⟩
      dsimp only
      rw [dite_eq_left hne_pf]
      have hp_ch : hne_pf.choose ∈ gPrimeFactors z := hne_pf.choose_spec
      have hpp := (mem_gPrimeFactors.1 hp_ch).2.1
      have hpc : hne_pf.choose = p := by
        have hpp0 := (mem_gPrimeFactors.1 hp).2.1
        have hvp : 1 ≤ gVal z p := (gVal_pos_iff (isPrimary_ne_zero hzp) hpp0.2).2
          (mem_gPrimeFactors.1 hp).2.2
        have hpf_eq : gPrimeFactors z = {p} := by
          rw [hzp_eq, gPrimeFactors_primary, gPrimeFactors_pow hpp0.2.ne_zero hvp,
            gPrimeFactors_prime hpp0]
        have hmem_s : hne_pf.choose ∈ ({p} : Finset GaussianInt) := hpf_eq ▸ hp_ch
        exact Finset.mem_singleton.1 hmem_s
      rw [hpc]
      have hpp0 := (mem_gPrimeFactors.1 hp).2.1
      have hgn_pow : gnorm p ^ gVal z p = n := by
        set k := gVal z p
        rw [← hzn, hzp_eq, gnorm_primary, gnorm_pow]
      have hqd : q ∣ gnorm p ^ gVal z p := hgn_pow.symm ▸ Nat.minFac_dvd n
      have hq_dvd_p : q ∣ gnorm p := hq.dvd_of_dvd_pow hqd
      have hgn_or : gnorm p = q ∨ gnorm p = q ^ 2 := by
        rcases primaryPrime_dichotomy hpp0 with rfl | ⟨hqp, _⟩ | ⟨r, hrp, _, rfl⟩
        · rw [gnorm_gOnePlusI] at hq_dvd_p ⊢
          left; exact ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hq_dvd_p).symm
        · left; exact ((Nat.prime_dvd_prime_iff_eq hq hqp).1 hq_dvd_p).symm
        · rw [gnorm_natCast] at hq_dvd_p ⊢
          have hqr := (Nat.prime_dvd_prime_iff_eq hq hrp).1 (hq.dvd_of_dvd_pow hq_dvd_p)
          right; rw [hqr]
      refine Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hpp0, ?_⟩, hgn_or⟩
      rcases hgn_or with h | h
      · rw [h]; exact Nat.le_self_pow (by norm_num) q
      · rw [h]
    · intro z1 hz1 z2 hz2 heq
      have hlam1 := (Finset.mem_filter.1 hz1).2
      have hlam2 := (Finset.mem_filter.1 hz2).2
      rcases mem_gPrimaryNormSet.1 (Finset.mem_filter.1 hz1).1 with ⟨hzp1, hzn1⟩
      rcases mem_gPrimaryNormSet.1 (Finset.mem_filter.1 hz2).1 with ⟨hzp2, hzn2⟩
      have hex1 : ∃ p ∈ gPrimeFactors z1, z1 = primary (p ^ gVal z1 p) := by
        by_contra hall; push Not at hall; apply hlam1
        unfold gLambda; refine Finset.sum_eq_zero fun p hp => by simp [hall p hp]
      have hex2 : ∃ p ∈ gPrimeFactors z2, z2 = primary (p ^ gVal z2 p) := by
        by_contra hall; push Not at hall; apply hlam2
        unfold gLambda; refine Finset.sum_eq_zero fun p hp => by simp [hall p hp]
      obtain ⟨p1, hp1, hz1_eq⟩ := hex1
      obtain ⟨p2, hp2, hz2_eq⟩ := hex2
      have hne1 : (gPrimeFactors z1).Nonempty := ⟨p1, hp1⟩
      have hne2 : (gPrimeFactors z2).Nonempty := ⟨p2, hp2⟩
      simp only [dite_eq_left hne1, dite_eq_left hne2] at heq
      have hpp1 := (mem_gPrimeFactors.1 hp1).2.1
      have hpp2 := (mem_gPrimeFactors.1 hp2).2.1
      have hv1 : 1 ≤ gVal z1 p1 := (gVal_pos_iff (isPrimary_ne_zero hzp1) hpp1.2).2
        (mem_gPrimeFactors.1 hp1).2.2
      have hv2 : 1 ≤ gVal z2 p2 := (gVal_pos_iff (isPrimary_ne_zero hzp2) hpp2.2).2
        (mem_gPrimeFactors.1 hp2).2.2
      have hpf1 : gPrimeFactors z1 = {p1} := by
        rw [hz1_eq, gPrimeFactors_primary, gPrimeFactors_pow hpp1.2.ne_zero hv1,
          gPrimeFactors_prime hpp1]
      have hpf2 : gPrimeFactors z2 = {p2} := by
        rw [hz2_eq, gPrimeFactors_primary, gPrimeFactors_pow hpp2.2.ne_zero hv2,
          gPrimeFactors_prime hpp2]
      have hc1 : hne1.choose = p1 := Finset.mem_singleton.1 (hpf1 ▸ hne1.choose_spec)
      have hc2 : hne2.choose = p2 := Finset.mem_singleton.1 (hpf2 ▸ hne2.choose_spec)
      have hp_eq : p1 = p2 := hc1.symm.trans (heq.trans hc2)
      subst hp_eq
      have hgn1 : gnorm p1 ^ gVal z1 p1 = n := by
        set k1 := gVal z1 p1
        rw [← hzn1, hz1_eq, gnorm_primary, gnorm_pow]
      have hgn2 : gnorm p1 ^ gVal z2 p1 = n := by
        set k2 := gVal z2 p1
        rw [← hzn2, hz2_eq, gnorm_primary, gnorm_pow]
      have h2 := gnorm_prime_ge_two hpp1.2
      have hk_eq : gVal z1 p1 = gVal z2 p1 :=
        Nat.pow_right_injective (by omega : 1 < gnorm p1) (hgn1.trans hgn2.symm)
      rw [hz1_eq, hz2_eq, hk_eq]
  exact hinj.trans hS_le

lemma norm_gPrimeCoeff_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (n : ℕ) :
    ‖gPrimeCoeff χ n‖ ≤ 2 * Real.log (n : ℝ) := by
  by_cases hn1 : n ≤ 1
  · have h0 : gPrimeCoeff χ n = 0 := by
      interval_cases n
      · exact gPrimeCoeff_zero χ
      · exact gPrimeCoeff_one χ
    rw [h0, norm_zero]
    have hlog : 0 ≤ Real.log (n : ℝ) := by
      interval_cases n <;> simp
    linarith only [hlog]
  unfold gPrimeCoeff
  let F := (gPrimaryNormSet n).filter (fun z => gLambda z ≠ 0)
  have hsum : ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z =
      ∑ z ∈ F, (gLambda z : ℂ) * gCharEval χ z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : gLambda z = 0 <;> simp [h]
  rw [hsum]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  calc ‖∑ z ∈ F, (gLambda z : ℂ) * gCharEval χ z‖
      ≤ ∑ z ∈ F, ‖(gLambda z : ℂ) * gCharEval χ z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ F, Real.log (n : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hzm := (Finset.mem_filter.1 hz).1
        rcases mem_gPrimaryNormSet.1 hzm with ⟨hzp, hzn⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
        have hle := gLambda_le_log_gnorm (isPrimary_ne_zero hzp)
        rw [hzn] at hle
        exact (mul_le_of_le_one_right (gLambda_nonneg z) (norm_gCharEval_le_one hd χ z)).trans hle
    _ = (F.card : ℝ) * Real.log (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_gLambda_ne_zero_norm_le_two n) hlog_nn

lemma norm_gLogCoeff_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (n : ℕ) :
    ‖gLogCoeff χ n‖ ≤ 2 := by
  unfold gLogCoeff
  split_ifs with h
  · norm_num
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog, div_le_iff₀ hlog]
    exact norm_gPrimeCoeff_le hd χ n

lemma LSeriesSummable_gDirCoeff {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gDirCoeff χ) s := by
  refine (LSeriesSummable_gRepCount hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_gDirCoeff_le hd χ n) (norm_nonneg _)

lemma LSeriesSummable_gMuCoeff {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gMuCoeff χ) s := by
  refine (LSeriesSummable_gRepCount hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_gMuCoeff_le hd χ n) (norm_nonneg _)

lemma LSeriesSummable_gLogCoeff {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gLogCoeff χ) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 2) (fun n _ => norm_gLogCoeff_le hd χ n) hs

lemma LSeriesSummable_gPrimeCoeff {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gPrimeCoeff χ) s := by
  have habs : LSeries.abscissaOfAbsConv (gLogCoeff χ) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun z hz =>
      LSeriesSummable_gLogCoeff hd χ hz)
  have hlog := LSeriesSummable_logMul_of_lt_re (f := gLogCoeff χ)
    (lt_of_le_of_lt habs (by exact_mod_cast hs))
  refine (LSeriesSummable_congr s fun {n} hn => ?_).2 hlog
  simp only [LSeries.logMul, gLogCoeff]
  by_cases h1 : n = 1
  · subst h1; simp [gPrimeCoeff_one]
  · have hgt : ¬ n ≤ 1 := by omega
    rw [ite_eq_right hgt]
    have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hclog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hclog]
    field_simp [hlogne]

lemma abscissaOfAbsConv_gDirCoeff_le_one {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    LSeries.abscissaOfAbsConv (gDirCoeff χ) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hs =>
    LSeriesSummable_gDirCoeff hd χ hs)

lemma abscissaOfAbsConv_gLogCoeff_le_one {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) :
    LSeries.abscissaOfAbsConv (gLogCoeff χ) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hs =>
    LSeriesSummable_gLogCoeff hd χ hs)

/-- Universal Dirichlet convolution identity on `gPrimaryNormSet` via primary divisors. -/
lemma gPrimaryNormSet_conv (f g : GaussianInt → ℂ) (n : ℕ) :
    LSeries.convolution (fun k => ∑ x ∈ gPrimaryNormSet k, f x)
        (fun k => ∑ y ∈ gPrimaryNormSet k, g y) n =
      ∑ z ∈ gPrimaryNormSet n, ∑ e ∈ gDivisors z, f e * g (primary (z / e)) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [LSeries.convolution_map_zero, gPrimaryNormSet_zero, Finset.sum_empty]
  rw [LSeries.convolution_def]
  dsimp only
  -- Expand LHS into a sigma sum over pairs (a, b) with a * b = n and (x, y) in gPrimaryNormSet a × b
  have hlhs : ∑ p ∈ n.divisorsAntidiagonal,
        (∑ x ∈ gPrimaryNormSet p.1, f x) * (∑ y ∈ gPrimaryNormSet p.2, g y) =
      ∑ ab ∈ n.divisorsAntidiagonal,
        ∑ xy ∈ gPrimaryNormSet ab.1 ×ˢ gPrimaryNormSet ab.2, f xy.1 * g xy.2 := by
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_product]
  rw [hlhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun s _ => (⟨primary (s.2.1 * s.2.2), s.2.1⟩ : Σ z : GaussianInt, GaussianInt))
    ?_ ?_ ?_ ?_
  · intro s hs
    rcases Finset.mem_sigma.1 hs with ⟨hab, hxy⟩
    rcases Nat.mem_divisorsAntidiagonal.1 hab with ⟨hprod, _⟩
    rcases Finset.mem_product.1 hxy with ⟨hx, hy⟩
    rcases mem_gPrimaryNormSet.1 hx with ⟨hxp, hxn⟩
    rcases mem_gPrimaryNormSet.1 hy with ⟨hyp, hyn⟩
    have hmul_ne : s.2.1 * s.2.2 ≠ 0 := mul_ne_zero (isPrimary_ne_zero hxp) (isPrimary_ne_zero hyp)
    have hzp : IsPrimary (primary (s.2.1 * s.2.2)) := isPrimary_primary hmul_ne
    have hzn : gnorm (primary (s.2.1 * s.2.2)) = n := by
      rw [gnorm_primary, gnorm_mul, hxn, hyn, hprod]
    refine Finset.mem_sigma.2 ⟨mem_gPrimaryNormSet.2 ⟨hzp, hzn⟩, ?_⟩
    refine mem_gDivisors.2 ⟨isPrimary_ne_zero hzp, hxp, ?_⟩
    rw [(primary_associated _).dvd_iff_dvd_right]
    exact dvd_mul_right _ _
  · intro s1 hs1 s2 hs2 heq
    rcases Finset.mem_sigma.1 hs1 with ⟨hab1, hxy1⟩
    rcases Finset.mem_sigma.1 hs2 with ⟨hab2, hxy2⟩
    rcases Finset.mem_product.1 hxy1 with ⟨hx1, hy1⟩
    rcases Finset.mem_product.1 hxy2 with ⟨hx2, hy2⟩
    rcases mem_gPrimaryNormSet.1 hx1 with ⟨hxp1, hxn1⟩
    rcases mem_gPrimaryNormSet.1 hy1 with ⟨hyp1, hyn1⟩
    rcases mem_gPrimaryNormSet.1 hx2 with ⟨hxp2, hxn2⟩
    rcases mem_gPrimaryNormSet.1 hy2 with ⟨hyp2, hyn2⟩
    have hfst : primary (s1.2.1 * s1.2.2) = primary (s2.2.1 * s2.2.2) := congrArg Sigma.fst heq
    have hsnd : s1.2.1 = s2.2.1 := by
      have := congrArg Sigma.snd heq; simpa using this
    have hass : Associated (s1.2.1 * s1.2.2) (s2.2.1 * s2.2.2) :=
      associated_iff_primary_eq.2 hfst
    rw [hsnd] at hass
    have hy_ass : Associated s1.2.2 s2.2.2 := by
      rcases hass with ⟨u, hu⟩
      exact ⟨u, mul_left_cancel₀ (isPrimary_ne_zero hxp2) (by rw [← mul_assoc, hu])⟩
    have hy_eq : s1.2.2 = s2.2.2 := primary_unique hyp1 hyp2 hy_ass
    have hab_eq : s1.1 = s2.1 := Prod.ext (hxn1.symm.trans (hsnd ▸ hxn2))
      (hyn1.symm.trans (hy_eq ▸ hyn2))
    exact Sigma.ext hab_eq (heq_of_eq (Prod.ext hsnd hy_eq))
  · intro t ht
    rcases Finset.mem_sigma.1 ht with ⟨hz, he⟩
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, hzn⟩
    have hcof := cofactor_mem_gDivisors he
    have hep := (mem_gDivisors.1 he).2.1
    have hcp := (mem_gDivisors.1 hcof).2.1
    have hmul : primary (t.2 * primary (t.1 / t.2)) = t.1 := by
      rw [primary_mul_cofactor he, primary_eq_self hzp]
    have hgn_mul : gnorm t.2 * gnorm (primary (t.1 / t.2)) = n := by
      rw [← gnorm_mul, ← gnorm_primary, hmul, hzn]
    refine ⟨⟨(gnorm t.2, gnorm (primary (t.1 / t.2))), (t.2, primary (t.1 / t.2))⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.2 ⟨Nat.mem_divisorsAntidiagonal.2 ⟨hgn_mul, hn0⟩,
        Finset.mem_product.2 ⟨mem_gPrimaryNormSet.2 ⟨hep, rfl⟩,
          mem_gPrimaryNormSet.2 ⟨hcp, rfl⟩⟩⟩
    · exact Sigma.ext hmul (heq_of_eq rfl)
  · intro s hs
    rcases Finset.mem_sigma.1 hs with ⟨_, hxy⟩
    rcases Finset.mem_product.1 hxy with ⟨hx, hy⟩
    rcases mem_gPrimaryNormSet.1 hx with ⟨hxp, _⟩
    rcases mem_gPrimaryNormSet.1 hy with ⟨hyp, _⟩
    have hdiv : primary (primary (s.2.1 * s.2.2) / s.2.1) = s.2.2 := by
      have hmul_ne : s.2.1 * s.2.2 ≠ 0 := mul_ne_zero (isPrimary_ne_zero hxp) (isPrimary_ne_zero hyp)
      have hzp := isPrimary_primary hmul_ne
      have hd : s.2.1 ∣ primary (s.2.1 * s.2.2) :=
        (primary_associated _).dvd_iff_dvd_right.2 (dvd_mul_right _ _)
      have he_mem : s.2.1 ∈ gDivisors (primary (s.2.1 * s.2.2)) :=
        mem_gDivisors.2 ⟨isPrimary_ne_zero hzp, hxp, hd⟩
      have hpmc := primary_mul_cofactor he_mem
      rw [primary_eq_self hzp] at hpmc
      have hass := associated_of_mul_left_cancel (isPrimary_ne_zero hxp) (associated_iff_primary_eq.2 hpmc)
      exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors he_mem)).2.1 hyp hass
    simp only [hdiv]

lemma gMuCoeff_conv_gDirCoeff {d : GaussianInt} {χ : GaussianChar d} (he : IsEvenChar χ) :
    LSeries.convolution (gMuCoeff χ) (gDirCoeff χ) = LSeries.delta := by
  ext n
  have hconv := gPrimaryNormSet_conv (fun x => (gMu x : ℂ) * gCharEval χ x) (gCharEval χ) n
  change LSeries.convolution (gMuCoeff χ) (gDirCoeff χ) n = _ at hconv
  rw [hconv]
  have hrew : ∀ z ∈ gPrimaryNormSet n,
      ∑ e ∈ gDivisors z, ((gMu e : ℂ) * gCharEval χ e) * gCharEval χ (primary (z / e)) =
        gCharEval χ z * ∑ e ∈ gDivisors z, (gMu e : ℂ) := by
    intro z hz
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e hde => ?_
    have hzp := (mem_gPrimaryNormSet.1 hz).1
    have hmul : gCharEval χ e * gCharEval χ (primary (z / e)) = gCharEval χ z := by
      rw [← gCharEval_mul, ← isEvenChar_primary he, primary_mul_cofactor hde, primary_eq_self hzp]
    calc ((gMu e : ℂ) * gCharEval χ e) * gCharEval χ (primary (z / e))
        = (gCharEval χ e * gCharEval χ (primary (z / e))) * (gMu e : ℂ) := by ring
      _ = gCharEval χ z * (gMu e : ℂ) := by rw [hmul]
  rw [Finset.sum_congr rfl hrew]
  by_cases hn1 : n = 1
  · subst hn1
    simp [gPrimaryNormSet_one, gDivisors_one, gMu_one, gCharEval_one, LSeries.delta]
  · simp only [LSeries.delta, ite_eq_right hn1]
    refine Finset.sum_eq_zero fun z hz => ?_
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, hzn⟩
    have hnu : ¬ IsUnit z := fun hu => hn1 (hzn ▸ (isUnit_iff_gnorm_eq_one z).1 hu)
    have hmu0 : ∑ e ∈ gDivisors z, gMu e = 0 := by
      rw [sum_gDivisors_gMu (isPrimary_ne_zero hzp), ite_eq_right hnu]
    have hmuC : ∑ e ∈ gDivisors z, (gMu e : ℂ) = 0 := by exact_mod_cast hmu0
    rw [hmuC, mul_zero]

lemma gPrimeCoeff_conv_gDirCoeff {d : GaussianInt} {χ : GaussianChar d} (he : IsEvenChar χ) :
    LSeries.convolution (gPrimeCoeff χ) (gDirCoeff χ) = LSeries.logMul (gDirCoeff χ) := by
  ext n
  have hconv := gPrimaryNormSet_conv (fun x => (gLambda x : ℂ) * gCharEval χ x) (gCharEval χ) n
  change LSeries.convolution (gPrimeCoeff χ) (gDirCoeff χ) n = _ at hconv
  rw [hconv]
  have hrew : ∀ z ∈ gPrimaryNormSet n,
      ∑ e ∈ gDivisors z, ((gLambda e : ℂ) * gCharEval χ e) * gCharEval χ (primary (z / e)) =
        (Real.log (n : ℝ) : ℂ) * gCharEval χ z := by
    intro z hz
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, hzn⟩
    have hsum_lam : ∑ e ∈ gDivisors z, (gLambda e : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← hzn, ← Complex.ofReal_sum, sum_gDivisors_gLambda (isPrimary_ne_zero hzp)]
    rw [← hsum_lam, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e hde => ?_
    have hmul : gCharEval χ e * gCharEval χ (primary (z / e)) = gCharEval χ z := by
      rw [← gCharEval_mul, ← isEvenChar_primary he, primary_mul_cofactor hde, primary_eq_self hzp]
    calc ((gLambda e : ℂ) * gCharEval χ e) * gCharEval χ (primary (z / e))
        = (gLambda e : ℂ) * (gCharEval χ e * gCharEval χ (primary (z / e))) := by ring
      _ = (gLambda e : ℂ) * gCharEval χ z := by rw [hmul]
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  simp only [LSeries.logMul, gDirCoeff]
  rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]

lemma LSeries_gDirCoeff_ne_zero {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {s : ℂ} (hs : 1 < s.re) : LSeries (gDirCoeff χ) s ≠ 0 := by
  have hmul : LSeries (gMuCoeff χ) s * LSeries (gDirCoeff χ) s = 1 := by
    rw [← LSeries_convolution' (LSeriesSummable_gMuCoeff hd χ hs) (LSeriesSummable_gDirCoeff hd χ hs),
      gMuCoeff_conv_gDirCoeff he, LSeries_delta]
    rfl
  exact right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)

lemma LSeries_gPrimeCoeff_eq_neg_logDeriv {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gPrimeCoeff χ) s = -deriv (LSeries (gDirCoeff χ)) s / LSeries (gDirCoeff χ) s := by
  have hne := LSeries_gDirCoeff_ne_zero hd he hs
  have habs : LSeries.abscissaOfAbsConv (gDirCoeff χ) < (s.re : EReal) :=
    lt_of_le_of_lt (abscissaOfAbsConv_gDirCoeff_le_one hd χ) (by exact_mod_cast hs)
  have hderiv := LSeries_deriv habs
  have hconv := LSeries_convolution' (LSeriesSummable_gPrimeCoeff hd χ hs)
    (LSeriesSummable_gDirCoeff hd χ hs)
  rw [gPrimeCoeff_conv_gDirCoeff he] at hconv
  rw [eq_div_iff hne, hderiv, neg_neg, ← hconv]

/-- Exponential identity `L_G(s, χ) = exp(LSeries (gLogCoeff χ) s)` for `Re(s) > 1`. -/
theorem LSeries_gDirCoeff_eq_exp_gLogCoeff {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gDirCoeff χ) s = Complex.exp (LSeries (gLogCoeff χ) s) := by
  let H : ℂ → ℂ := fun z => LSeries (gDirCoeff χ) z * Complex.exp (-LSeries (gLogCoeff χ) z)
  have hderiv_zero : ∀ z ∈ {w : ℂ | 1 < w.re}, deriv H z = 0 := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (gDirCoeff χ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_gDirCoeff_le_one hd χ) (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (gLogCoeff χ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_gLogCoeff_le_one hd χ) (by exact_mod_cast hz)
    have hd1 := LSeries_hasDerivAt habs1
    have hd2 := (LSeries_hasDerivAt habs2).neg.cexp
    have hdH := hd1.mul hd2
    have hderivH : deriv H z =
        -LSeries (LSeries.logMul (gDirCoeff χ)) z * Complex.exp (-LSeries (gLogCoeff χ) z) +
          LSeries (gDirCoeff χ) z *
            (Complex.exp (-LSeries (gLogCoeff χ) z) * - -LSeries (LSeries.logMul (gLogCoeff χ)) z) :=
      hdH.deriv
    rw [hderivH]
    have hlog_eq : LSeries (LSeries.logMul (gLogCoeff χ)) z = LSeries (gPrimeCoeff χ) z := by
      refine LSeries_congr (fun {n} hn => ?_) z
      simp only [LSeries.logMul, gLogCoeff]
      by_cases h1 : n = 1
      · subst h1; simp [gPrimeCoeff_one]
      · have hgt : ¬ n ≤ 1 := by omega
        rw [ite_eq_right hgt]
        have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
        have hclog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
        rw [hclog]
        field_simp [hlogne]
    have hconv : LSeries (LSeries.logMul (gDirCoeff χ)) z =
        LSeries (gPrimeCoeff χ) z * LSeries (gDirCoeff χ) z := by
      rw [← gPrimeCoeff_conv_gDirCoeff he]
      exact LSeries_convolution' (LSeriesSummable_gPrimeCoeff hd χ hz)
        (LSeriesSummable_gDirCoeff hd χ hz)
    rw [hlog_eq, hconv]
    ring
  have hopen_set : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv_set : Convex ℝ {w : ℂ | 1 < w.re} := convex_halfSpace_re_gt 1
  have hdiff : DifferentiableOn ℂ H {w : ℂ | 1 < w.re} := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (gDirCoeff χ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_gDirCoeff_le_one hd χ) (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (gLogCoeff χ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_gLogCoeff_le_one hd χ) (by exact_mod_cast hz)
    exact ((LSeries_hasDerivAt habs1).differentiableAt.mul
      (LSeries_hasDerivAt habs2).differentiableAt.neg.cexp).differentiableWithinAt
  have hconst : ∀ z ∈ {w : ℂ | 1 < w.re}, H z = H 2 := fun z hz =>
    hopen_set.is_const_of_deriv_eq_zero hconv_set.isPreconnected hdiff hderiv_zero hz (by norm_num)
  have htend : Tendsto (fun x : ℝ => H (x : ℂ)) atTop (𝓝 1) := by
    have h1 := LSeries.tendsto_atTop (f := gDirCoeff χ)
      (lt_of_le_of_lt (abscissaOfAbsConv_gDirCoeff_le_one hd χ) (EReal.coe_lt_top 1))
    have h2 := LSeries.tendsto_atTop (f := gLogCoeff χ)
      (lt_of_le_of_lt (abscissaOfAbsConv_gLogCoeff_le_one hd χ) (EReal.coe_lt_top 1))
    rw [gDirCoeff_one] at h1
    rw [gLogCoeff_one] at h2
    have h3 : Tendsto (fun x : ℝ => Complex.exp (-LSeries (gLogCoeff χ) (x : ℂ))) atTop
        (𝓝 (Complex.exp (-0))) := (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h2
    simpa only [neg_zero, Complex.exp_zero, mul_one] using h1.mul h3
  have hev_const : ∀ᶠ x : ℝ in atTop, H (x : ℂ) = H 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact hconst (x : ℂ) (by simpa using hx)
  have hH2 : H 2 = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm)) htend
  have hHs : H s = 1 := (hconst s hs).trans hH2
  dsimp [H] at hHs
  calc LSeries (gDirCoeff χ) s
      = (LSeries (gDirCoeff χ) s * Complex.exp (-LSeries (gLogCoeff χ) s)) *
          Complex.exp (LSeries (gLogCoeff χ) s) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (LSeries (gLogCoeff χ) s) := by rw [hHs, one_mul]

/-- The 3-4-1 trigonometric inequality for Hecke L-series on `Re(s) > 1`. -/
theorem gLSeries_three_four_one {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖LSeries (gDirCoeff (1 : GaussianChar d)) (σ : ℂ)‖ ^ 3 *
      ‖LSeries (gDirCoeff χ) ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (gDirCoeff (χ ^ 2)) ((σ : ℂ) + 2 * I * t)‖ := by
  have he1 : IsEvenChar (1 : GaussianChar d) := isEvenChar_one
  have he2 : IsEvenChar (χ ^ 2) := by rw [sq]; exact isEvenChar_mul he he
  rw [LSeries_gDirCoeff_eq_exp_gLogCoeff hd he1 (by simpa using hσ),
    LSeries_gDirCoeff_eq_exp_gLogCoeff hd he (by simp; linarith only [hσ]),
    LSeries_gDirCoeff_eq_exp_gLogCoeff hd he2 (by simp; linarith only [hσ])]
  simp only [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.2
  have hs1 := (LSeriesSummable_gLogCoeff hd (1 : GaussianChar d) (s := (σ : ℂ)) (by simpa using hσ))
  have hs2 := (LSeriesSummable_gLogCoeff hd χ (s := (σ : ℂ) + I * t) (by simp; linarith only [hσ]))
  have hs3 := (LSeriesSummable_gLogCoeff hd (χ ^ 2) (s := (σ : ℂ) + 2 * I * t)
    (by simp; linarith only [hσ]))
  have hre1 : (LSeries (gLogCoeff (1 : GaussianChar d)) (σ : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (gLogCoeff (1 : GaussianChar d)) (σ : ℂ) n).re :=
    Complex.re_tsum hs1
  have hre2 : (LSeries (gLogCoeff χ) ((σ : ℂ) + I * t)).re =
      ∑' n : ℕ, (LSeries.term (gLogCoeff χ) ((σ : ℂ) + I * t) n).re :=
    Complex.re_tsum hs2
  have hre3 : (LSeries (gLogCoeff (χ ^ 2)) ((σ : ℂ) + 2 * I * t)).re =
      ∑' n : ℕ, (LSeries.term (gLogCoeff (χ ^ 2)) ((σ : ℂ) + 2 * I * t) n).re :=
    Complex.re_tsum hs3
  have hr1 : Summable (fun n => (LSeries.term (gLogCoeff (1 : GaussianChar d)) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  have hr2 : Summable (fun n => (LSeries.term (gLogCoeff χ) ((σ : ℂ) + I * t) n).re) :=
    Complex.reCLM.summable hs2
  have hr3 : Summable (fun n => (LSeries.term (gLogCoeff (χ ^ 2)) ((σ : ℂ) + 2 * I * t) n).re) :=
    Complex.reCLM.summable hs3
  rw [hre1, hre2, hre3]
  simp only [Nat.cast_ofNat]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hr1.mul_left 3).tsum_add (hr2.mul_left 4),
    ← ((hr1.mul_left 3).add (hr2.mul_left 4)).tsum_add hr3]
  refine tsum_nonneg fun n => ?_
  by_cases hn1 : n ≤ 1
  · interval_cases n <;> simp [LSeries.term, gLogCoeff]
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  simp only [LSeries.term_of_ne_zero hn0, gLogCoeff, ite_eq_right hn1, gPrimeCoeff]
  -- Factor out (n : ℝ)^(-σ) / log n > 0 and sum over z ∈ gPrimaryNormSet n
  have hcpow1 : (n : ℂ) ^ ((σ : ℂ)) = ((n : ℝ) ^ σ : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]
  have hcpow2 : ((n : ℂ) ^ ((σ : ℂ) + I * t))⁻¹ =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t)) := by
    rw [← Complex.cpow_neg, show -((σ : ℂ) + I * t) = ((-σ : ℝ) : ℂ) + (-(I * t)) by push_cast; ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0), ← Complex.ofReal_natCast,
      Complex.ofReal_cpow hnpos.le]
  have hcpow3 : ((n : ℂ) ^ ((σ : ℂ) + 2 * I * t))⁻¹ =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2 := by
    rw [← Complex.cpow_neg,
      show -((σ : ℂ) + 2 * I * t) = ((-σ : ℝ) : ℂ) + (-(I * t) + -(I * t)) by push_cast; ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0),
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0),
      ← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le, sq]
  have hphase_norm : ‖(n : ℂ) ^ (-(I * t))‖ = 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    simp
  have hrew1 : ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (1 : GaussianChar d) z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (σ : ℂ)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval (1 : GaussianChar d) z).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow1, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_neg hnpos.le, mul_comm _ ((((Real.log (n : ℝ))⁻¹ * _) : ℝ) : ℂ),
      Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : (Real.log (n : ℝ))⁻¹ * (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) / Real.log (n : ℝ) := by ring
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew2 : ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval χ z * (n : ℂ) ^ (-(I * t))).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow2, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t))) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * (gCharEval χ z * (n : ℂ) ^ (-(I * t))) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew3 : ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (χ ^ 2) z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + 2 * I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * ((gCharEval χ z * (n : ℂ) ^ (-(I * t))) ^ 2).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow3, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (χ ^ 2) z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * ((gCharEval χ z * (n : ℂ) ^ (-(I * t))) ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hch2 : gCharEval (χ ^ 2) z = gCharEval χ z ^ 2 := by
        unfold gCharEval; rw [sq, MulChar.mul_apply, sq]
      rw [hch2, mul_pow]; push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  rw [hrew1, hrew2, hrew3]
  have hcomb : (3 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval (1 : GaussianChar d) z).re) +
      (4 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval χ z * (n : ℂ) ^ (-(I * t))).re) +
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * ((gCharEval χ z * (n : ℂ) ^ (-(I * t))) ^ 2).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z *
          (3 * (gCharEval (1 : GaussianChar d) z).re +
           4 * (gCharEval χ z * (n : ℂ) ^ (-(I * t))).re +
           ((gCharEval χ z * (n : ℂ) ^ (-(I * t))) ^ 2).re) := by
    rw [← mul_assoc 3, ← mul_assoc 4, mul_comm 3 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)),
      mul_comm 4 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)), mul_assoc, mul_assoc,
      ← mul_add, ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hcomb]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (gLambda_nonneg z) ?_)
  by_cases hcop : IsCoprime z d
  · have h1 : (gCharEval (1 : GaussianChar d) z).re = 1 := by
      unfold gCharEval; rw [MulChar.one_apply ((isUnit_gModMk_iff).2 hcop)]; simp
    set u : ℂ := gCharEval χ z * (n : ℂ) ^ (-(I * t))
    have hu : ‖u‖ ≤ 1 := by
      dsimp [u]; rw [norm_mul, hphase_norm, mul_one]; exact norm_gCharEval_le_one hd χ z
    have hsq : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
      have hn2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith only [hu, norm_nonneg u, hn2]
    have hu2 : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    rw [h1, hu2]
    nlinarith only [hsq, sq_nonneg (u.re + 1)]
  · have h1 : gCharEval (1 : GaussianChar d) z = 0 := gCharEval_eq_zero_of_not_isCoprime _ hcop
    have h2 : gCharEval χ z = 0 := gCharEval_eq_zero_of_not_isCoprime _ hcop
    simp [h1, h2]

/-- Finite Euler factor `∏_{p ∣ d} (1 - N(p)^{-s})` relating `L_G(s, 1_d)` to `gZeta s`. -/
def gEulerFactor (d : GaussianInt) (s : ℂ) : ℂ :=
  ∏ p ∈ gPrimeFactors d, (1 - (gnorm p : ℂ) ^ (-s))

lemma gEulerFactor_eq_sum_gDivisors {d : GaussianInt} (hd : d ≠ 0) (s : ℂ) :
    gEulerFactor d s = ∑ e ∈ gDivisors d, (gMu e : ℂ) * (gnorm e : ℂ) ^ (-s) := by
  unfold gEulerFactor
  rw [Finset.prod_sub]
  -- Expand ∏_{p ∈ gPrimeFactors d} (1 - N(p)^(-s)) = ∑_{S ⊆ gPrimeFactors d} (-1)^|S| ∏_{p ∈ S} N(p)^(-s)
  have hsum_pow : ∑ S ∈ (gPrimeFactors d).powerset,
      ((-1 : ℂ) ^ S.card * ∏ p ∈ S, (gnorm p : ℂ) ^ (-s)) =
      ∑ e ∈ (gDivisors d).filter gSquarefree, (gMu e : ℂ) * (gnorm e : ℂ) ^ (-s) := by
    refine Finset.sum_bij (fun S _ => primary (∏ p ∈ S, p)) ?_ ?_ ?_ ?_
    · intro S hS
      have hsub := Finset.mem_powerset.1 hS
      have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
        (mem_gPrimeFactors.1 (hsub hp)).2.1.2.ne_zero
      have hsq : gSquarefree (primary (∏ p ∈ S, p)) := by
        refine ⟨primary_ne_zero_iff.2 hne, fun p hp => ?_⟩
        have hpp := (mem_gPrimeFactors.1 hp).2.1
        rw [gVal_primary hne hpp.2,
          gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hsub hq)).2.1) hpp]
        split_ifs <;> omega
      have hdvd : primary (∏ p ∈ S, p) ∣ d := by
        rw [(primary_associated _).dvd_iff_dvd_left]
        have h1 : (∏ p ∈ S, p) ∣ ∏ p ∈ gPrimeFactors d, p ^ gVal d p := by
          calc (∏ p ∈ S, p) ∣ ∏ p ∈ S, p ^ gVal d p := Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
                dvd_pow_self p ((gVal_pos_iff hd (mem_gPrimeFactors.1 (hsub hp)).2.1.2).2
                  (mem_gPrimeFactors.1 (hsub hp)).2.2).ne'
            _ ∣ ∏ p ∈ gPrimeFactors d, p ^ gVal d p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
        exact dvd_trans h1 (associated_prod_gPrimeFactors d hd).symm.dvd
      exact Finset.mem_filter.2 ⟨mem_gDivisors.2 ⟨hd, isPrimary_primary hne, hdvd⟩, hsq⟩
    · intro S1 hS1 S2 hS2 heq
      have hsub1 := Finset.mem_powerset.1 hS1
      have hsub2 := Finset.mem_powerset.1 hS2
      have hne1 : (∏ p ∈ S1, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
        (mem_gPrimeFactors.1 (hsub1 hp)).2.1.2.ne_zero
      have hne2 : (∏ p ∈ S2, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
        (mem_gPrimeFactors.1 (hsub2 hp)).2.1.2.ne_zero
      ext p
      by_cases hpp : IsPrimaryPrime p
      · have hv1 := gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hsub1 hq)).2.1) hpp
        have hv2 := gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hsub2 hq)).2.1) hpp
        have hveq : gVal (∏ q ∈ S1, q) p = gVal (∏ q ∈ S2, q) p := by
          rw [← gVal_primary hne1 hpp.2, heq, gVal_primary hne2 hpp.2]
        rw [hv1, hv2] at hveq
        by_cases h1 : p ∈ S1 <;> by_cases h2 : p ∈ S2 <;> simp [h1, h2] at hveq ⊢
      · exact ⟨fun h => absurd (mem_gPrimeFactors.1 (hsub1 h)).2.1 hpp,
               fun h => absurd (mem_gPrimeFactors.1 (hsub2 h)).2.1 hpp⟩
    · intro e he
      rcases Finset.mem_filter.1 he with ⟨hed, hsq⟩
      rcases mem_gDivisors.1 hed with ⟨_, hep, hed_dvd⟩
      have hsub : gPrimeFactors e ⊆ gPrimeFactors d := fun p hp =>
        mem_gPrimeFactors.2 ⟨hd, (mem_gPrimeFactors.1 hp).2.1,
          dvd_trans (mem_gPrimeFactors.1 hp).2.2 hed_dvd⟩
      refine ⟨gPrimeFactors e, Finset.mem_powerset.2 hsub, ?_⟩
      have hprod_eq : ∏ p ∈ gPrimeFactors e, p = ∏ p ∈ gPrimeFactors e, p ^ gVal e p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have h1 : 1 ≤ gVal e p := (gVal_pos_iff (isPrimary_ne_zero hep)
          (mem_gPrimeFactors.1 hp).2.1.2).2 (mem_gPrimeFactors.1 hp).2.2
        have hle : gVal e p ≤ 1 := hsq.2 p hp
        have hval1 : gVal e p = 1 := by omega
        rw [hval1, pow_one]
      rw [hprod_eq]
      exact (associated_iff_primary_eq.1 (associated_prod_gPrimeFactors
        e (isPrimary_ne_zero hep))).symm.trans (primary_eq_self hep)
    · intro S hS
      have hsub := Finset.mem_powerset.1 hS
      have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
        (mem_gPrimeFactors.1 (hsub hp)).2.1.2.ne_zero
      have hpf : gPrimeFactors (primary (∏ p ∈ S, p)) = S := by
        ext p
        rw [gPrimeFactors_primary]
        constructor
        · intro hp
          have hpp := (mem_gPrimeFactors.1 hp).2.1
          have hv := gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hsub hq)).2.1) hpp
          have hpos : 0 < gVal (∏ q ∈ S, q) p :=
            (gVal_pos_iff hne hpp.2).2 (mem_gPrimeFactors.1 hp).2.2
          rw [hv] at hpos
          by_contra hnot; simp [hnot] at hpos
        · intro hp
          exact mem_gPrimeFactors.2 ⟨hne, (mem_gPrimeFactors.1 (hsub hp)).2.1,
            Finset.dvd_prod_of_mem _ hp⟩
      have hsq : gSquarefree (primary (∏ p ∈ S, p)) := by
        refine ⟨primary_ne_zero_iff.2 hne, fun p hp => ?_⟩
        have hpp := (mem_gPrimeFactors.1 hp).2.1
        rw [gVal_primary hne hpp.2,
          gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hsub hq)).2.1) hpp]
        split_ifs <;> omega
      have hmu : (gMu (primary (∏ p ∈ S, p)) : ℂ) = (-1 : ℂ) ^ S.card := by
        unfold gMu
        rw [ite_eq_left ⟨isPrimary_primary hne, hsq⟩, hpf]
        push_cast; rfl
      have hpow : (gnorm (primary (∏ p ∈ S, p)) : ℂ) ^ (-s) =
          ∏ p ∈ S, (gnorm p : ℂ) ^ (-s) := by
        rw [gnorm_primary, gnorm_prod]
        clear hpf hsq hmu hne hS hsub
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p T hpT ih =>
          rw [Finset.prod_insert hpT, Finset.prod_insert hpT, Nat.cast_mul]
          have hpos1 : (0 : ℝ) ≤ (gnorm p : ℝ) := Nat.cast_nonneg _
          have hpos2 : (0 : ℝ) ≤ ((∏ q ∈ T, gnorm q : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [← Complex.ofReal_natCast (gnorm p), ← Complex.ofReal_natCast (∏ q ∈ T, gnorm q),
            Complex.mul_cpow_ofReal_nonneg hpos1 hpos2, Complex.ofReal_natCast,
            Complex.ofReal_natCast, ih]
      rw [hmu, hpow]
  have hsum_all : ∑ e ∈ (gDivisors d).filter gSquarefree, (gMu e : ℂ) * (gnorm e : ℂ) ^ (-s) =
      ∑ e ∈ gDivisors d, (gMu e : ℂ) * (gnorm e : ℂ) ^ (-s) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : gSquarefree e
    · simp [h]
    · simp [gMu, h]
  rw [← hsum_all, ← hsum_pow]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.prod_const, one_pow, mul_one]

lemma LSeries_gDirCoeff_one_eq_eulerFactor_mul_gZeta {d : GaussianInt} (hd : d ≠ 0)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (gDirCoeff (1 : GaussianChar d)) s = gEulerFactor d s * gZeta s := by
  -- Show gDirCoeff 1 = a ⍟ gRepCount where a n = ∑_{e ∈ gDivisors d, gnorm e = n} gMu e
  let a : ℕ → ℂ := fun n =>
    ∑ e ∈ (gDivisors d).filter (fun e => gnorm e = n), (gMu e : ℂ)
  have ha_fin : a =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (gnorm d)] with n hn
    change ∑ e ∈ (gDivisors d).filter (fun e => gnorm e = n), (gMu e : ℂ) = 0
    refine Finset.sum_eq_zero fun e he => ?_
    exfalso
    have hle := gnorm_le_of_dvd hd (mem_gDivisors.1 (Finset.mem_filter.1 he).1).2.2
    have heq := (Finset.mem_filter.1 he).2
    omega
  have ha_summ : LSeriesSummable a s := by
    refine (LSeriesSummable_congr' s ha_fin).2 LSeriesSummable_zero
  have ha_LSeries : LSeries a s = gEulerFactor d s := by
    rw [gEulerFactor_eq_sum_gDivisors hd s]
    have hsupp : ∀ n, n ∉ Finset.Icc 1 (gnorm d) → LSeries.term a s n = 0 := by
      intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · rw [LSeries.term_of_ne_zero hn0]
        have hgt : gnorm d < n := by
          simp only [Finset.mem_Icc, not_and, not_le] at hn
          exact hn (Nat.pos_of_ne_zero hn0)
        have ha0 : a n = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          exfalso
          have hle := gnorm_le_of_dvd hd (mem_gDivisors.1 (Finset.mem_filter.1 he).1).2.2
          have heq := (Finset.mem_filter.1 he).2
          omega
        simp [ha0]
    rw [LSeries, tsum_eq_sum hsupp]
    have hrew : ∑ n ∈ Finset.Icc 1 (gnorm d), LSeries.term a s n =
        ∑ n ∈ Finset.Icc 1 (gnorm d),
          ∑ e ∈ (gDivisors d).filter (fun e => gnorm e = n), (gMu e : ℂ) * (gnorm e : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
      rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg]
      dsimp [a]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
    rw [hrew]
    refine Finset.sum_fiberwise_of_maps_to (fun e he => ?_) _
    have hed := mem_gDivisors.1 he
    exact Finset.mem_Icc.2 ⟨(gnorm_pos_iff e).2 (isPrimary_ne_zero hed.2.1),
      gnorm_le_of_dvd hd hed.2.2⟩
  have hconv : LSeries.convolution a (fun n => (gRepCount n : ℂ)) = gDirCoeff (1 : GaussianChar d) := by
    funext n
    have ha_eq : ∀ k, a k = ∑ x ∈ gPrimaryNormSet k, (if x ∈ gDivisors d then (gMu x : ℂ) else 0) := by
      intro k
      show ∑ x ∈ (gDivisors d).filter (fun e => gnorm e = k), (gMu x : ℂ) = _
      rw [← Finset.sum_filter]
      congr 1; ext x
      simp only [Finset.mem_filter, mem_gDivisors, mem_gPrimaryNormSet]
      exact ⟨fun ⟨⟨_, hp, hdvd⟩, hgn⟩ => ⟨⟨hp, hgn⟩, ⟨hd, hp, hdvd⟩⟩,
             fun ⟨⟨hp, hgn⟩, ⟨_, _, hdvd⟩⟩ => ⟨⟨hd, hp, hdvd⟩, hgn⟩⟩
    have hr_eq : ∀ k, (gRepCount k : ℂ) = ∑ _y ∈ gPrimaryNormSet k, (1 : ℂ) := by
      intro k; simp [gRepCount]
    have hcf : LSeries.convolution a (fun k => (gRepCount k : ℂ)) =
        LSeries.convolution
          (fun k => ∑ x ∈ gPrimaryNormSet k, (if x ∈ gDivisors d then (gMu x : ℂ) else 0))
          (fun k => ∑ _y ∈ gPrimaryNormSet k, (1 : ℂ)) := by
      funext k; simp only [LSeries.convolution_def, ha_eq, hr_eq]
    rw [hcf, gPrimaryNormSet_conv]
    unfold gDirCoeff
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, _⟩
    simp only [mul_one, ← Finset.sum_filter]
    have hgcd_ne : EuclideanDomain.gcd z d ≠ 0 := fun h0 =>
      hd (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_right z d))
    have hfilt : (gDivisors z).filter (fun e => e ∈ gDivisors d) =
        gDivisors (EuclideanDomain.gcd z d) := by
      ext e
      simp only [Finset.mem_filter, mem_gDivisors]
      exact ⟨fun ⟨⟨_, hep, hez⟩, ⟨_, _, hed⟩⟩ =>
              ⟨hgcd_ne, hep, EuclideanDomain.dvd_gcd hez hed⟩,
             fun ⟨_, hep, heg⟩ =>
              ⟨⟨isPrimary_ne_zero hzp, hep, dvd_trans heg (EuclideanDomain.gcd_dvd_left z d)⟩,
               ⟨hd, hep, dvd_trans heg (EuclideanDomain.gcd_dvd_right z d)⟩⟩⟩
    rw [hfilt]
    have hmu := sum_gDivisors_gMu hgcd_ne
    have hmuC : ∑ e ∈ gDivisors (EuclideanDomain.gcd z d), (gMu e : ℂ) =
        if IsUnit (EuclideanDomain.gcd z d) then 1 else 0 := by
      have : ((∑ e ∈ gDivisors (EuclideanDomain.gcd z d), gMu e : ℤ) : ℂ) =
          ((if IsUnit (EuclideanDomain.gcd z d) then (1 : ℤ) else 0 : ℤ) : ℂ) :=
        congrArg Int.cast hmu
      simpa using this
    rw [hmuC]
    have hcop_iff : IsUnit (EuclideanDomain.gcd z d) ↔ IsCoprime z d := by
      constructor
      · intro hu
        have hbez := EuclideanDomain.gcd_eq_gcd_ab z d
        rcases hu with ⟨u, hu⟩
        refine ⟨EuclideanDomain.gcdA z d * u.inv, EuclideanDomain.gcdB z d * u.inv, ?_⟩
        calc EuclideanDomain.gcdA z d * u.inv * z + EuclideanDomain.gcdB z d * u.inv * d
            = (z * EuclideanDomain.gcdA z d + d * EuclideanDomain.gcdB z d) * u.inv := by ring
          _ = EuclideanDomain.gcd z d * u.inv := by rw [← hbez]
          _ = u.val * u.inv := by rw [hu]
          _ = 1 := u.val_inv
      · rintro ⟨a, b, hab⟩
        exact isUnit_of_dvd_one ⟨a * (z / EuclideanDomain.gcd z d) +
          b * (d / EuclideanDomain.gcd z d), by
          have hz1 := EuclideanDomain.mul_div_cancel' hgcd_ne (EuclideanDomain.gcd_dvd_left z d)
          have hd1 := EuclideanDomain.mul_div_cancel' hgcd_ne (EuclideanDomain.gcd_dvd_right z d)
          calc 1 = a * z + b * d := hab.symm
            _ = a * (EuclideanDomain.gcd z d * (z / EuclideanDomain.gcd z d)) +
                b * (EuclideanDomain.gcd z d * (d / EuclideanDomain.gcd z d)) := by rw [hz1, hd1]
            _ = EuclideanDomain.gcd z d * (a * (z / EuclideanDomain.gcd z d) +
                b * (d / EuclideanDomain.gcd z d)) := by ring⟩
    by_cases hcop : IsCoprime z d
    · rw [ite_eq_left (hcop_iff.2 hcop)]
      unfold gCharEval; rw [MulChar.one_apply ((isUnit_gModMk_iff).2 hcop)]
    · rw [ite_eq_right (fun hu => hcop (hcop_iff.1 hu)), gCharEval_eq_zero_of_not_isCoprime _ hcop]
  rw [← hconv, LSeries_convolution' ha_summ (LSeriesSummable_gRepCount hs), ha_LSeries,
    LSeries_gRepCount_eq_gZeta hs]

/-- Polynomial-in-`N(d)^ε` bound on `gEulerFactor d s` for `Re(s) ≥ 0`. -/
theorem norm_gEulerFactor_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : GaussianInt, d ≠ 0 → ∀ s : ℂ, 0 ≤ s.re →
      ‖gEulerFactor d s‖ ≤ C * (gnorm d : ℝ) ^ ε := by
  let M : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  let C : ℝ := (2 : ℝ) ^ (gPrimaryPrimes M).card
  refine ⟨C, by dsimp [C]; positivity, fun d hd s hs => ?_⟩
  unfold gEulerFactor
  rw [norm_prod]
  have hfac : ∀ p ∈ gPrimeFactors d, ‖(1 : ℂ) - (gnorm p : ℂ) ^ (-s)‖ ≤ 2 := by
    intro p hp
    have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two (mem_gPrimeFactors.1 hp).2.1.2
    have hppos : (0 : ℝ) < gnorm p := by exact_mod_cast (by omega : 0 < gnorm p)
    calc ‖(1 : ℂ) - (gnorm p : ℂ) ^ (-s)‖
        ≤ ‖(1 : ℂ)‖ + ‖(gnorm p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ = 1 + (gnorm p : ℝ) ^ (-s.re) := by
          rw [norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hppos,
            Complex.neg_re]
      _ ≤ 1 + 1 := by
          exact add_le_add le_rfl (Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast (by omega : 1 ≤ gnorm p)) (by linarith only [hs]))
      _ = 2 := by norm_num
  let S1 := (gPrimeFactors d).filter (fun p => gnorm p ≤ M)
  let S2 := (gPrimeFactors d).filter (fun p => ¬ gnorm p ≤ M)
  have hsplit : ∏ p ∈ gPrimeFactors d, ‖(1 : ℂ) - (gnorm p : ℂ) ^ (-s)‖ =
      (∏ p ∈ S1, ‖(1 : ℂ) - (gnorm p : ℂ) ^ (-s)‖) *
        (∏ p ∈ S2, ‖(1 : ℂ) - (gnorm p : ℂ) ^ (-s)‖) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit]
  have h1 : ∏ p ∈ S1, ‖(1 : ℂ) - (gnorm p : ℂ) ^ (-s)‖ ≤ C := by
    have hsub : S1 ⊆ gPrimaryPrimes M := fun p hp =>
      mem_gPrimaryPrimes.2 ⟨(mem_gPrimeFactors.1 (Finset.mem_filter.1 hp).1).2.1,
        (Finset.mem_filter.1 hp).2⟩
    calc ∏ p ∈ S1, ‖(1 : ℂ) - (gnorm p : ℂ) ^ (-s)‖
        ≤ ∏ _p ∈ S1, (2 : ℝ) := by
          gcongr with p hp
          exact hfac p (Finset.mem_filter.1 hp).1
      _ = (2 : ℝ) ^ S1.card := Finset.prod_const _
      _ ≤ (2 : ℝ) ^ (gPrimaryPrimes M).card :=
          pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hsub)
  have h2 : ∏ p ∈ S2, ‖(1 : ℂ) - (gnorm p : ℂ) ^ (-s)‖ ≤ (gnorm d : ℝ) ^ ε := by
    have hgt : ∀ p ∈ S2, 2 ≤ (gnorm p : ℝ) ^ ε := by
      intro p hp
      have hM : (M : ℝ) < (gnorm p : ℝ) := by
        have := (Finset.mem_filter.1 hp).2; exact_mod_cast (show M < gnorm p by omega)
      have h2le : (2 : ℝ) ^ (1 / ε) ≤ (gnorm p : ℝ) :=
        (Nat.le_ceil _).trans hM.le
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (gnorm p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h2le hε.le
    have hprod_rpow : ∀ T : Finset GaussianInt,
        ∏ p ∈ T, (gnorm p : ℝ) ^ ε = ((∏ p ∈ T, gnorm p : ℕ) : ℝ) ^ ε := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p U hpU ih =>
        rw [Finset.prod_insert hpU, Finset.prod_insert hpU, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
    calc ∏ p ∈ S2, ‖(1 : ℂ) - (gnorm p : ℂ) ^ (-s)‖
        ≤ ∏ p ∈ S2, (gnorm p : ℝ) ^ ε := by
          gcongr with p hp
          exact (hfac p (Finset.mem_filter.1 hp).1).trans (hgt p hp)
      _ = ((∏ p ∈ S2, gnorm p : ℕ) : ℝ) ^ ε := hprod_rpow S2
      _ ≤ (gnorm d : ℝ) ^ ε := by
            refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hε.le
            have hdvd : (∏ p ∈ S2, gnorm p) ∣ gnorm d := by
              rw [gnorm_eq_prod_gPrimeFactors hd]
              calc (∏ p ∈ S2, gnorm p)
                  ∣ ∏ p ∈ S2, gnorm p ^ gVal d p :=
                    Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
                      dvd_pow_self _ ((gVal_pos_iff hd
                        (mem_gPrimeFactors.1 (Finset.mem_filter.1 hp).1).2.1.2).2
                        (mem_gPrimeFactors.1 (Finset.mem_filter.1 hp).1).2.2).ne'
                _ ∣ ∏ p ∈ gPrimeFactors d, gnorm p ^ gVal d p :=
                    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
            exact_mod_cast Nat.le_of_dvd ((gnorm_pos_iff d).2 hd) hdvd
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by dsimp [C]; positivity)

/-!
## Part 3: Analytic Continuation of `gLFunction χ` to `Re(s) > 1/2` and Growth Bounds
-/

/-- Character sum over primary Gaussian integers of norm at most `N`. -/
def gDirSum {d : GaussianInt} (χ : GaussianChar d) (N : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryBall N, gCharEval χ z

lemma gDirSum_eq_sum_gDirCoeff {d : GaussianInt} (χ : GaussianChar d) (N : ℕ) :
    gDirSum χ N = ∑ n ∈ Finset.Icc 1 N, gDirCoeff χ n :=
  sum_gPrimaryBall_eq_sum_norm N (gCharEval χ)

lemma norm_gDirSum_le {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) (N : ℕ) :
    ‖gDirSum χ N‖ ≤ 20 * Real.sqrt ((gnorm d : ℝ) * (N : ℝ)) :=
  norm_sum_gPrimaryBall_nonprincipal_le hd hχ he N

lemma norm_gDirSum_floor_le {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖gDirSum χ ⌊t⌋₊‖ ≤ 20 * Real.sqrt (gnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
  calc ‖gDirSum χ ⌊t⌋₊‖
      ≤ 20 * Real.sqrt ((gnorm d : ℝ) * (⌊t⌋₊ : ℝ)) := norm_gDirSum_le hd he hχ ⌊t⌋₊
    _ = 20 * Real.sqrt (gnorm d : ℝ) * Real.sqrt (⌊t⌋₊ : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]
    _ ≤ 20 * Real.sqrt (gnorm d : ℝ) * Real.sqrt t := by
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le ht)) (by positivity)
    _ = 20 * Real.sqrt (gnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
        congr 1; exact Real.sqrt_eq_rpow t

lemma measurable_gDirSum_floor {d : GaussianInt} (χ : GaussianChar d) :
    Measurable (fun t : ℝ => gDirSum χ ⌊t⌋₊) :=
  (measurable_of_countable (fun N : ℕ => gDirSum χ N)).comp Nat.measurable_floor

/-- Abel summation tail integral `∫_{u}^∞ gDirSum χ ⌊t⌋₊ * t^{-(s+1)} dt`. -/
def gTail {d : GaussianInt} (χ : GaussianChar d) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi u, gDirSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

/-- Analytic continuation of nonprincipal even Hecke `L_G(s, χ)` to `Re(s) > 1/2`. -/
def gLFunction {d : GaussianInt} (χ : GaussianChar d) (s : ℂ) : ℂ :=
  s * gTail χ 1 s

lemma gTail_integrable {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ => gDirSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Set.Ioi u) := by
  have hp : (1 / 2 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul (20 * Real.sqrt (gnorm d : ℝ))
  have hm_pow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi u)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith only [hs]) hu).aestronglyMeasurable
  refine hi.mono' ((measurable_gDirSum_floor χ).aestronglyMeasurable.restrict.mul hm_pow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := hu.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simp only [neg_re, add_re, one_re]
  calc ‖gDirSum χ ⌊t⌋₊‖ * t ^ (-(s.re + 1))
      ≤ (20 * Real.sqrt (gnorm d : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (norm_gDirSum_floor_le hd he hχ htpos.le)
          (Real.rpow_nonneg htpos.le _)
    _ = 20 * Real.sqrt (gnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring

lemma gTail_norm_le {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖gTail χ u s‖ ≤ 20 * Real.sqrt (gnorm d : ℝ) * u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
  have hp : (1 / 2 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul (20 * Real.sqrt (gnorm d : ℝ))
  calc ‖gTail χ u s‖
      ≤ ∫ t in Set.Ioi u, 20 * Real.sqrt (gnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
        apply norm_integral_le_of_norm_le hi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := hu.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
        simp only [neg_re, add_re, one_re]
        calc ‖gDirSum χ ⌊t⌋₊‖ * t ^ (-(s.re + 1))
            ≤ (20 * Real.sqrt (gnorm d : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right (norm_gDirSum_floor_le hd he hχ htpos.le)
                (Real.rpow_nonneg htpos.le _)
          _ = 20 * Real.sqrt (gnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
              rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
    _ = 20 * Real.sqrt (gnorm d : ℝ) * (-u ^ ((1 / 2 : ℝ) - s.re - 1 + 1) /
          ((1 / 2 : ℝ) - s.re - 1 + 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hu]
    _ = 20 * Real.sqrt (gnorm d : ℝ) * u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
        have h1 : (1 / 2 : ℝ) - s.re - 1 + 1 = (1 / 2 : ℝ) - s.re := by ring
        rw [h1]
        have hne1 : (1 / 2 : ℝ) - s.re ≠ 0 := by linarith only [hs]
        have hne2 : s.re - 1 / 2 ≠ 0 := by linarith only [hs]
        have hneg : -u ^ ((1 / 2 : ℝ) - s.re) / ((1 / 2 : ℝ) - s.re) =
            u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
          rw [div_eq_div_iff hne1 hne2]; ring
        rw [hneg]; ring

lemma gTail_eq_mellin {d : GaussianInt} (χ : GaussianChar d) {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    gTail χ u s = mellin ((Set.Ioi u).indicator (fun t : ℝ => gDirSum χ ⌊t⌋₊)) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Set.Ioi u ∩ Set.Ioi 0 = Set.Ioi u := Set.inter_eq_left.2 fun t ht => hu.trans_lt ht
  rw [he]
  unfold gTail
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2; ring

lemma gTail_differentiableAt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (gTail χ u) s := by
  let B : ℝ → ℂ := (Set.Ioi u).indicator (fun t => gDirSum χ ⌊t⌋₊)
  have hm : Measurable B := (measurable_gDirSum_floor χ).indicator measurableSet_Ioi
  have hBbound : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ 20 * Real.sqrt (gnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
    intro t ht
    by_cases htu : t ∈ Set.Ioi u
    · simp only [B, Set.indicator_of_mem htu]
      exact norm_gDirSum_floor_le hd he hχ ht
    · simp only [B, Set.indicator_of_notMem htu, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht _)
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) := by
    intro x hx
    have hmem : Set.Ioo (0 : ℝ) (x + 1) ∈ 𝓝[Set.Ioi 0] x :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hx (by linarith only))
    refine ⟨Set.Ioo (0 : ℝ) (x + 1), hmem, ?_⟩
    have hconst : IntegrableOn (fun _ : ℝ => 20 * Real.sqrt (gnorm d : ℝ) * (x + 1) ^ (1 / 2 : ℝ))
        (Set.Ioo (0 : ℝ) (x + 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    calc ‖B t‖ ≤ 20 * Real.sqrt (gnorm d : ℝ) * t ^ (1 / 2 : ℝ) := hBbound t ht0
      _ ≤ 20 * Real.sqrt (gnorm d : ℝ) * (x + 1) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ht0 ht.2.le (by norm_num))
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2 : ℝ)))) := by
    refine Asymptotics.isBigO_iff.2 ⟨20 * Real.sqrt (gnorm d : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    exact hBbound t ht
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B, not_lt.2 ht.le]
  have hd_mel := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simp only [neg_re]; linarith only [hs] : (-s).re < -(1 / 2 : ℝ))
    hbot (by simp only [neg_re]; linarith only : -s.re - 1 < (-s).re)
  have heq : gTail χ u = fun z => mellin B (-z) := funext (gTail_eq_mellin χ hu.le)
  rw [heq]
  exact hd_mel.comp s differentiableAt_id.neg

lemma gLFunction_differentiableAt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (gLFunction χ) s :=
  differentiableAt_id.mul (gTail_differentiableAt hd he hχ zero_lt_one hs)

lemma gLFunction_analyticAt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (gLFunction χ) s := by
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (gLFunction χ) {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    fun z hz => (gLFunction_differentiableAt hd he hχ hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

lemma gLFunction_eq_LSeries {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    {s : ℂ} (hs : 1 < s.re) : gLFunction χ s = LSeries (gDirCoeff χ) s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖gDirCoeff χ k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.2 ⟨20, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Real.rpow_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    calc ∑ k ∈ Finset.Icc 1 n, ‖gDirCoeff χ k‖
        ≤ ∑ k ∈ Finset.Icc 1 n, (gRepCount k : ℝ) :=
          Finset.sum_le_sum fun k _ => norm_gDirCoeff_le hd χ k
      _ = ((gPrimaryBall n).card : ℝ) := by
          rw [card_gPrimaryBall_eq_sum_gRepCount, Nat.cast_sum]
      _ ≤ 20 * (n : ℝ) := card_gPrimaryBall_le_twenty hn
  rw [LSeries_eq_mul_integral' (gDirCoeff χ) zero_le_one hs hO]
  unfold gLFunction gTail
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [gDirSum_eq_sum_gDirCoeff]

lemma gLFunction_cutoff {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    gLFunction χ s = (∑ n ∈ Finset.Icc 1 N, gDirCoeff χ n * (n : ℂ) ^ (-s)) -
      gDirSum χ N * (N : ℂ) ^ (-s) + s * gTail χ N s := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hi := gTail_integrable hd he hχ zero_lt_one hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hab := OAI.LargePrimeGaps.weighted_sum_abel (gDirCoeff_zero χ) hN (by linarith only [hs])
  have hint : (∫ t in (1 : ℝ)..(N : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, gDirCoeff χ n) * (t : ℂ) ^ (-(s + 1))) =
      gTail χ 1 s - gTail χ N s := by
    have hcongr : (∫ t in (1 : ℝ)..(N : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, gDirCoeff χ n) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in (1 : ℝ)..(N : ℝ), gDirSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) :=
      intervalIntegral.integral_congr fun t _ => by rw [gDirSum_eq_sum_gDirCoeff]
    rw [hcongr, ← htail]
    rfl
  rw [hint, ← gDirSum_eq_sum_gDirCoeff] at hab
  unfold gLFunction
  linear_combination -hab

/-- Small-power bound for `gLFunction χ` near `Re(s) = 1`. -/
theorem gLFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → χ ≠ 1 → ∀ s : ℂ, 1 - ε ≤ s.re →
        ‖gLFunction χ s‖ ≤ K * ((gnorm d : ℝ) * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
  have hsumm : Summable (fun n : ℕ => (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) := by
    have hL := (LSeriesSummable_gRepCount (s := ((1 + ε : ℝ) : ℂ)) (by simp; linarith only [hε])).norm
    refine hL.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [gRepCount_zero]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re,
        div_eq_mul_inv, ← Real.rpow_neg hnpos.le]
      congr 2; ring
  let Sε : ℝ := ∑' n : ℕ, (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)
  have hSε : 0 ≤ Sε := tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let K₀ : ℝ := Sε + 100
  have hK₀ : 0 < K₀ := by dsimp [K₀]; linarith only [hSε]
  refine ⟨K₀ * (2 : ℝ) ^ (2 * ε), by positivity, fun d hd χ he hχ s hs => ?_⟩
  have hd1 : (1 : ℝ) ≤ gnorm d := by exact_mod_cast (gnorm_pos_iff d).2 hd
  let B : ℝ := (gnorm d : ℝ) * (‖s‖ + 2) ^ 2
  have hB : 4 ≤ B := by
    dsimp [B]
    have : 4 ≤ (‖s‖ + 2) ^ 2 := by nlinarith only [norm_nonneg s]
    nlinarith only [hd1, this]
  have hBpos : 0 < B := by linarith only [hB]
  let N : ℕ := ⌈B⌉₊
  have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith only [hB, hBN])
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNP : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have hN2 : (N : ℝ) ≤ 2 * B := by
    have hlt : (N : ℝ) < B + 1 := Nat.ceil_lt_add_one hBpos.le
    linarith only [hlt, hB]
  have hs_half : 1 / 2 < s.re := by linarith only [hs, hε1]
  have hs_quarter : 1 / 4 ≤ s.re - 1 / 2 := by linarith only [hs, hε1]
  rw [gLFunction_cutoff hd he hχ hN1 hs_half]
  -- Term 1: finite sum bound
  have hterm1 : ‖∑ n ∈ Finset.Icc 1 N, gDirCoeff χ n * (n : ℂ) ^ (-s)‖ ≤ Sε * (N : ℝ) ^ (2 * ε) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, gDirCoeff χ n * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖gDirCoeff χ n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
          have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hn).2
          have hn0 : (0 : ℝ) < n := by linarith only [hn1]
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0,
            Complex.neg_re]
          calc ‖gDirCoeff χ n‖ * (n : ℝ) ^ (-s.re)
              ≤ (gRepCount n : ℝ) * (n : ℝ) ^ (-s.re) :=
                mul_le_mul_of_nonneg_right (norm_gDirCoeff_le hd χ n) (Real.rpow_nonneg hn0.le _)
            _ ≤ (gRepCount n : ℝ) * (n : ℝ) ^ (-1 + ε) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])) (Nat.cast_nonneg _)
            _ = ((gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (n : ℝ) ^ (2 * ε) := by
                rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
            _ ≤ ((gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
                  (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _))
      _ = (∑ n ∈ Finset.Icc 1 N, (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) := by
          rw [Finset.sum_mul]
      _ ≤ Sε * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_right
            (hsumm.sum_le_tsum _ fun n _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (Real.rpow_nonneg hNP.le _)
  -- Term 2: boundary term
  have hsqrt_d : Real.sqrt (gnorm d : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_sqrt ?_
    have : (gnorm d : ℝ) ≤ B := by
      dsimp [B]
      have : (1 : ℝ) ≤ (‖s‖ + 2) ^ 2 := by nlinarith only [norm_nonneg s]
      nlinarith only [hd1, this]
    exact this.trans hBN
  have hterm2 : ‖gDirSum χ N * (N : ℂ) ^ (-s)‖ ≤ 20 * (N : ℝ) ^ (2 * ε) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNP, Complex.neg_re]
    have h1 := norm_gDirSum_floor_le hd he hχ hNP.le
    rw [Nat.floor_natCast] at h1
    calc ‖gDirSum χ N‖ * (N : ℝ) ^ (-s.re)
        ≤ (20 * Real.sqrt (gnorm d : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNP.le _)
      _ ≤ (20 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-s.re) := by
          gcongr
      _ = 20 * (N : ℝ) ^ (1 - s.re) := by
          rw [mul_assoc 20, mul_assoc 20, ← Real.rpow_add hNP, ← Real.rpow_add hNP]
          congr 2; ring
      _ ≤ 20 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hε]))
            (by norm_num)
  -- Term 3: tail term
  have hterm3 : ‖s * gTail χ N s‖ ≤ 80 * (N : ℝ) ^ (2 * ε) := by
    rw [norm_mul]
    have htl := gTail_norm_le hd he hχ hNP hs_half
    have hs_sqrt : ‖s‖ * Real.sqrt (gnorm d : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (‖s‖ * Real.sqrt (gnorm d : ℝ)) ^ 2 ≤ (N : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have : ‖s‖ ^ 2 * (gnorm d : ℝ) ≤ B := by
          dsimp [B]
          have : ‖s‖ ^ 2 ≤ (‖s‖ + 2) ^ 2 := by nlinarith only [norm_nonneg s]
          nlinarith only [hd1, this]
        exact this.trans hBN
      exact (Real.le_sqrt (mul_nonneg (norm_nonneg s) (Real.sqrt_nonneg _)) hNP.le).2 hsq
    have hdiv4 : 1 / (s.re - 1 / 2) ≤ 4 := by
      rw [div_le_iff₀ (by linarith only [hs_quarter])]
      linarith only [hs_quarter]
    calc ‖s‖ * ‖gTail χ N s‖
        ≤ ‖s‖ * (20 * Real.sqrt (gnorm d : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2)) :=
          mul_le_mul_of_nonneg_left htl (norm_nonneg s)
      _ = 20 * (‖s‖ * Real.sqrt (gnorm d : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * (1 / (s.re - 1 / 2)) := by
          ring
      _ ≤ 20 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * 4 := by
          have hnn1 : 0 ≤ (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) := Real.rpow_nonneg hNP.le _
          have hnn2 : 0 ≤ 1 / (s.re - 1 / 2) := by positivity
          have ha := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs_sqrt (by norm_num : (0 : ℝ) ≤ 20)) hnn1
          have hb := mul_le_mul ha hdiv4 hnn2 (by positivity)
          exact hb
      _ = 80 * (N : ℝ) ^ (1 - s.re) := by
          rw [show 20 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * 4 =
            80 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re)) by ring,
            ← Real.rpow_add hNP]
          congr 2; ring
      _ ≤ 80 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hε]))
            (by norm_num)
  calc ‖(∑ n ∈ Finset.Icc 1 N, gDirCoeff χ n * (n : ℂ) ^ (-s)) -
          gDirSum χ N * (N : ℂ) ^ (-s) + s * gTail χ N s‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 N, gDirCoeff χ n * (n : ℂ) ^ (-s)) -
          gDirSum χ N * (N : ℂ) ^ (-s)‖ + ‖s * gTail χ N s‖ := norm_add_le _ _
    _ ≤ (‖∑ n ∈ Finset.Icc 1 N, gDirCoeff χ n * (n : ℂ) ^ (-s)‖ +
          ‖gDirSum χ N * (N : ℂ) ^ (-s)‖) + ‖s * gTail χ N s‖ :=
        (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (Sε * (N : ℝ) ^ (2 * ε) + 20 * (N : ℝ) ^ (2 * ε)) + 80 * (N : ℝ) ^ (2 * ε) := by
        linarith only [hterm1, hterm2, hterm3]
    _ = K₀ * (N : ℝ) ^ (2 * ε) := by dsimp [K₀]; ring
    _ ≤ K₀ * (2 * B) ^ (2 * ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hNP.le hN2 (by positivity)) hK₀.le
    _ = K₀ * (2 : ℝ) ^ (2 * ε) * B ^ (2 * ε) := by
        rw [Real.mul_rpow (by norm_num) hBpos.le]; ring

/-- Cauchy derivative bound for `deriv (gLFunction χ)` near `Re(s) = 1`. -/
theorem deriv_gLFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → χ ≠ 1 → ∀ s : ℂ, 1 - ε / 2 ≤ s.re →
        ‖deriv (gLFunction χ) s‖ ≤ K * ((gnorm d : ℝ) * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
  obtain ⟨K, hK, hb⟩ := gLFunction_norm_small_power hε hε1
  refine ⟨K * (4 : ℝ) ^ (2 * ε) / (ε / 2), by positivity, fun d hd χ he hχ s hs => ?_⟩
  have hε2 : 0 < ε / 2 := by positivity
  have hre : ∀ z : ℂ, dist z s ≤ ε / 2 → 1 - ε ≤ z.re := by
    intro z hz
    have hd := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd
    linarith only [hd, hz, hs]
  have hdiff : DiffContOnCl ℂ (gLFunction χ) (Metric.ball s (ε / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    have hzr := hre z (Metric.mem_closedBall.1 hz)
    exact (gLFunction_differentiableAt hd he hχ (by linarith only [hzr, hε1])).differentiableWithinAt
  have hbnd : ∀ z ∈ Metric.sphere s (ε / 2),
      ‖gLFunction χ z‖ ≤ K * (4 : ℝ) ^ (2 * ε) * ((gnorm d : ℝ) * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
    intro z hz
    have hdist := Metric.mem_sphere.1 hz
    have hzr := hre z hdist.le
    have hnorm : ‖z‖ + 2 ≤ 2 * (‖s‖ + 2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
      rw [hdist] at this
      linarith only [this, hε1, norm_nonneg s]
    have hsq : (gnorm d : ℝ) * (‖z‖ + 2) ^ 2 ≤ 4 * ((gnorm d : ℝ) * (‖s‖ + 2) ^ 2) := by
      have hsq' : (‖z‖ + 2) ^ 2 ≤ 4 * (‖s‖ + 2) ^ 2 := by nlinarith only [hnorm, norm_nonneg z, norm_nonneg s]
      have hd0 : (0 : ℝ) ≤ gnorm d := Nat.cast_nonneg _
      nlinarith only [hsq', hd0]
    calc ‖gLFunction χ z‖
        ≤ K * ((gnorm d : ℝ) * (‖z‖ + 2) ^ 2) ^ (2 * ε) := hb d hd χ he hχ z hzr
      _ ≤ K * (4 * ((gnorm d : ℝ) * (‖s‖ + 2) ^ 2)) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK.le
      _ = K * (4 : ℝ) ^ (2 * ε) * ((gnorm d : ℝ) * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hdiff hbnd
  convert hder using 1
  ring

/-- Uniform disk bound on `Metric.closedBall 2 (11 / 8)` (where `Re(s) ≥ 5 / 8 > 1 / 2`). -/
theorem gLFunction_norm_closedBall {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ)) :
    ‖gLFunction χ s‖ ≤ 640 * Real.sqrt (gnorm d : ℝ) := by
  have hdist : ‖s - 2‖ ≤ 11 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hsre : 5 / 8 ≤ s.re := by
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    linarith only [h, hdist]
  have hsnorm : ‖s‖ ≤ 4 := by
    have h := norm_add_le (s - 2) 2
    rw [sub_add_cancel] at h
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith only [h, hdist, h2]
  unfold gLFunction
  rw [norm_mul]
  have htl := gTail_norm_le hd he hχ zero_lt_one (s := s) (by linarith only [hsre])
  rw [Real.one_rpow, mul_one] at htl
  have hdiv8 : 1 / (s.re - 1 / 2) ≤ 8 := by
    rw [div_le_iff₀ (by linarith only [hsre])]
    linarith only [hsre]
  calc ‖s‖ * ‖gTail χ 1 s‖
      ≤ 4 * (20 * Real.sqrt (gnorm d : ℝ) / (s.re - 1 / 2)) :=
        mul_le_mul hsnorm htl (norm_nonneg _) (by norm_num)
    _ = 80 * Real.sqrt (gnorm d : ℝ) * (1 / (s.re - 1 / 2)) := by ring
    _ ≤ 80 * Real.sqrt (gnorm d : ℝ) * 8 :=
        mul_le_mul_of_nonneg_left hdiv8 (by positivity)
    _ = 640 * Real.sqrt (gnorm d : ℝ) := by ring

/-- Quadratic characters take real values (`0, ±1`). -/
lemma gCharEval_im_zero_of_quadratic {d : GaussianInt} {χ : GaussianChar d}
    (hχ2 : χ ^ 2 = 1) (z : GaussianInt) : (gCharEval χ z).im = 0 := by
  unfold gCharEval
  rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ2 (gModMk d z) with h | h | h <;> simp [h]

/-- For real `x > 1/2` and quadratic nonprincipal even `χ`, `gLFunction χ x` is real. -/
lemma gLFunction_im_zero_of_quadratic {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 / 2 < x) :
    (gLFunction χ (x : ℂ)).im = 0 := by
  have hi := gTail_integrable hd he hχ zero_lt_one (s := (x : ℂ)) (by simpa using hx)
  have htail_im : (gTail χ 1 (x : ℂ)).im = 0 := by
    unfold gTail
    change RCLike.im (∫ t in Set.Ioi (1 : ℝ), gDirSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((x : ℂ) + 1))) = 0
    rw [← integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t : ℂ) ^ (-((x : ℂ) + 1))).im = 0 := by
      rw [show -((x : ℂ) + 1) = ((-(x + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (zero_lt_one.trans ht).le, Complex.ofReal_im]
    have hs_im : (gDirSum χ ⌊t⌋₊).im = 0 := by
      unfold gDirSum
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun z _ => gCharEval_im_zero_of_quadratic hχ2 z
    change (gDirSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((x : ℂ) + 1))).im = 0
    rw [Complex.mul_im, hp, hs_im, mul_zero, zero_mul, add_zero]
  unfold gLFunction
  simp [Complex.mul_im, htail_im]

/-- For real `x > 1` and quadratic even `χ`, `(gLFunction χ x).re > 0`. -/
lemma gLFunction_re_pos_of_one_lt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    0 < (gLFunction χ (x : ℂ)).re := by
  rw [gLFunction_eq_LSeries hd (by simpa using hx),
    LSeries_gDirCoeff_eq_exp_gLogCoeff hd he (by simpa using hx)]
  have him : (LSeries (gLogCoeff χ) (x : ℂ)).im = 0 := by
    have hs := LSeriesSummable_gLogCoeff hd χ (s := (x : ℂ)) (by simpa using hx)
    rw [LSeries, Complex.im_tsum hs]
    have hzero : ∀ n : ℕ, (LSeries.term (gLogCoeff χ) (x : ℂ) n).im = 0 := by
      intro n
      by_cases hn1 : n ≤ 1
      · interval_cases n <;> simp [LSeries.term, gLogCoeff]
      have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      simp only [LSeries.term_of_ne_zero hn0, gLogCoeff, ite_eq_right hn1]
      have hcoeff_im : (gPrimeCoeff χ n).im = 0 := by
        unfold gPrimeCoeff
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [Complex.mul_im, Complex.ofReal_im, zero_mul, gCharEval_im_zero_of_quadratic hχ2 z,
          mul_zero, add_zero]
      have hpow : (n : ℂ) ^ (x : ℂ) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]
      have hreal : gPrimeCoeff χ n = ((gPrimeCoeff χ n).re : ℂ) :=
        Complex.ext rfl (by simp [hcoeff_im])
      rw [hreal, hpow, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_im]
    simp_rw [hzero]
    simp
  rw [Complex.exp_re, him, Real.cos_zero, mul_one]
  exact Real.exp_pos _

end

end GaussianChen
