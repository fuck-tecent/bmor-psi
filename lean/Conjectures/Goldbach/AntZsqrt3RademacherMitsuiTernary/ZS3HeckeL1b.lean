import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1a
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Lattice

/-!
# ZS3HeckeL1b: norm sets of ideals, `r_K = 1 * chi12`, the Dedekind zeta function of `ℚ(√3)`
and the prime ideal theorem for `ZS3 = ℤ[√3]`

Port of Sections 3-4 of the template file QGold5HeckeL1 (HECKE_DESIGN 3.2). Namespace
`ZS3Mitsui`; depends on Mathlib, CosetLograngeAp, ZS3Arithmetic, ZS3HeckeL1a, ZS3Lattice.
Ideals are represented by `IsRep` elements (ALL nonzero ideals, both signs of the norm).

## PUBLIC DECLARATIONS (exact statements)

All names and statements of HECKE_DESIGN 3.2 (Sections 3 and 4) are provided EXACTLY as written
there (no deviation). Extra public declarations are flagged with [EXTRA].

Section 3 (norm sets, representation count, Dedekind zeta):
* `def qRepNormSet (n : ℕ) : Finset ZS3 := (qRepBall n).filter (fun z => qnorm z = n)`
* `mem_qRepNormSet {n : ℕ} {z : ZS3} : z ∈ qRepNormSet n ↔ IsRep z ∧ qnorm z = n`
* `def qRepCount (n : ℕ) : ℕ := (qRepNormSet n).card`   (number of ideals of norm `n`)
* `qRepNormSet_zero : qRepNormSet 0 = ∅`, `qRepCount_zero : qRepCount 0 = 0`
* `qRepNormSet_one : qRepNormSet 1 = {1}`, `qRepCount_one : qRepCount 1 = 1`
* `sum_qRepBall_eq_sum_norm {M : Type*} [AddCommMonoid M] (X : ℕ) (f : ZS3 → M) :
    ∑ z ∈ qRepBall X, f z = ∑ n ∈ Finset.Icc 1 X, ∑ z ∈ qRepNormSet n, f z`
* `card_qRepBall_eq_sum_qRepCount (X : ℕ) :
    (qRepBall X).card = ∑ n ∈ Finset.Icc 1 X, qRepCount n`
* `isCoprime_of_coprime_qnorm {x y : ZS3} (h : Nat.Coprime (qnorm x) (qnorm y)) : IsCoprime x y`
* [EXTRA] `qnorm_repPrime_eq_prime_pow {p : ZS3} (hp1 : IsRep p) (hp2 : Prime p) :
    ∃ q e : ℕ, Nat.Prime q ∧ 1 ≤ e ∧ qnorm p = q ^ e`
* `sum_qRepNormSet_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (f : ZS3 → ℂ)
    (hf : ∀ x y : ZS3, x ≠ 0 → y ≠ 0 → f (toRep (x * y)) = f x * f y) :
    ∑ z ∈ qRepNormSet (a * b), f z =
      (∑ x ∈ qRepNormSet a, f x) * (∑ y ∈ qRepNormSet b, f y)`
* `qRepCount_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    qRepCount (a * b) = qRepCount a * qRepCount b`
* [EXTRA] `repPrime_of_qnorm_dvd_prime_pow {p : ZS3} (hp1 : IsRep p) (hp2 : Prime p) {q : ℕ}
    (hq : Nat.Prime q) {k : ℕ} (hdp : qnorm p ∣ q ^ k) :
    (q = 2 ∧ p = pi2) ∨ (q = 3 ∧ p = pi3) ∨
    ((Nat.mod q 12 = 1 ∨ Nat.mod q 12 = 11) ∧ qnorm p = q) ∨
    ((Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) ∧ p = (q : ZS3))`
* [EXTRA] `eq_toRep_pow_of_qPrimeDivisors_subset {z p : ZS3} (hz : IsRep z) (hp1 : IsRep p)
    (hp2 : Prime p) (hpf : qPrimeDivisors z ⊆ {p}) : z = toRep (p ^ qVal z p)`
* [EXTRA] `qRepNormSet_pow_eq_singleton {p : ZS3} (hp1 : IsRep p) (hp2 : Prime p) (k : ℕ)
    (hall : ∀ z : ZS3, IsRep z → qnorm z = qnorm p ^ k → qPrimeDivisors z ⊆ {p}) :
    qRepNormSet (qnorm p ^ k) = {toRep (p ^ k)}`
* `qRepNormSet_two_pow (k : ℕ) : qRepNormSet (2 ^ k) = {toRep (pi2 ^ k)}`
* `qRepNormSet_three_pow (k : ℕ) : qRepNormSet (3 ^ k) = {toRep (pi3 ^ k)}`
* [EXTRA] `qRepNormSet_inert_pow_even {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) (m : ℕ) :
    qRepNormSet (q ^ (2 * m)) = {toRep ((q : ZS3) ^ m)}`
* [EXTRA] `qRepNormSet_inert_pow_odd {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) (m : ℕ) : qRepNormSet (q ^ (2 * m + 1)) = ∅`
* [EXTRA] `card_qRepNormSet_split_pow {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 1 ∨ Nat.mod q 12 = 11) (k : ℕ) :
    (qRepNormSet (q ^ k)).card = k + 1`
* [EXTRA] `chi12_natCast_pow (q i : ℕ) :
    chi12 ((q ^ i : ℕ) : ZMod 12) = chi12 ((q : ℕ) : ZMod 12) ^ i`
* `chi12_zetaMul_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    chi12.zetaMul (q ^ k) = ∑ i ∈ Finset.range (k + 1), chi12 ((q ^ i : ℕ) : ZMod 12)`
* `qRepCount_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    (qRepCount (q ^ k) : ℂ) = chi12.zetaMul (q ^ k)`
* `qRepCount_eq_zetaMul_chi12 (n : ℕ) : (qRepCount n : ℂ) = chi12.zetaMul n`
* `def qZeta (s : ℂ) : ℂ := riemannZeta s * chi12.LFunction s`
* `LSeriesSummable_qRepCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (qRepCount n : ℂ)) s`
* `LSeries_qRepCount_eq_qZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (qRepCount n : ℂ)) s = qZeta s`
* `qZeta_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ qZeta s`
* `chi12_LFunction_one_pos : 0 < (chi12.LFunction 1).re ∧ (chi12.LFunction 1).im = 0`
* `qZeta_re_neg_near_one : ∃ β₀ : ℝ, 99 / 100 ≤ β₀ ∧ β₀ < 1 ∧
    ∀ β : ℝ, β₀ ≤ β → β < 1 → (qZeta (β : ℂ)).im = 0 ∧ (qZeta (β : ℂ)).re < 0`

Section 4 (von Mangoldt fibre identity and the prime ideal theorem):
* [EXTRA] `qLambda_one : qLambda 1 = 0`
* `sum_qRepNormSet_qLambda_eq (n : ℕ) : (∑ z ∈ qRepNormSet n, (qLambda z : ℂ)) =
    (1 + chi12 (n : ZMod 12)) * (ArithmeticFunction.vonMangoldt n : ℂ)`
* `zs3_prime_ideal_theorem (B : ℝ) (hB : 0 < B) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    |(∑ x ∈ qRepBall X, qLambda x) - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ B`
* `sum_qPrimaryBall_qLambda_le_sum_qRepBall (X : ℕ) :
    ∑ x ∈ qPrimaryBall X, qLambda x ≤ ∑ x ∈ qRepBall X, qLambda x`

## DIFFERENCES FROM THE TEMPLATE (QGold5HeckeL1 Sections 3-4)

* `qPrimaryNormSet` -> `qRepNormSet`, `qPrimaryBall` -> `qRepBall`, `toPrimary` -> `toRep`,
  `chi5` -> `chi12`, `qgold_prime_ideal_theorem` -> `zs3_prime_ideal_theorem` (main term `X`,
  sum over ALL `IsRep` elements, i.e. all prime ideals).
* The multiplicativity of the count is derived from the weighted version
  `sum_qRepNormSet_mul_of_coprime` (same bijection `(x, y) ↦ toRep (x * y)`).
* Prime powers are a four-case analysis (ramified `2`, ramified `3`, split, inert); the
  ramified and inert norm sets are exposed as lemmas, and `chi12_zetaMul_prime_pow`,
  `qRepCount_prime_pow` are public (they are private in the template).
* The small-range constant in the prime ideal theorem uses `card_qRepBall_le_linear`
  (`240 * X`, template `60 * X`); the Siegel-Walfisz threshold is `exp 12` (template `exp 5`).
-/

namespace ZS3Mitsui

open scoped BigOperators Classical Topology

noncomputable section

/-! ### Section 3: Dedekind zeta factorization `qRepCount n = chi12.zetaMul n` and `qZeta` -/

/-- Set of `IsRep` elements of norm `n` (ideals of norm `n`). -/
def qRepNormSet (n : ℕ) : Finset ZS3 :=
  (qRepBall n).filter (fun z => qnorm z = n)

lemma mem_qRepNormSet {n : ℕ} {z : ZS3} :
    z ∈ qRepNormSet n ↔ IsRep z ∧ qnorm z = n := by
  simp only [qRepNormSet, Finset.mem_filter, mem_qRepBall]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

/-- Number of `IsRep` elements of norm `n` in `ZS3`, i.e. the number of ideals of norm `n`. -/
def qRepCount (n : ℕ) : ℕ := (qRepNormSet n).card

lemma qRepNormSet_zero : qRepNormSet 0 = ∅ := by
  ext z; simp only [mem_qRepNormSet, Finset.notMem_empty, iff_false, not_and]
  intro hp h0; exact hp.ne_zero ((qnorm_eq_zero_iff z).mp h0)

lemma qRepCount_zero : qRepCount 0 = 0 := by simp [qRepCount, qRepNormSet_zero]

lemma qRepNormSet_one : qRepNormSet 1 = {1} := by
  ext z; simp only [mem_qRepNormSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1⟩
    have hu : IsUnit z := (qnorm_eq_one_iff z).mp h1
    rw [← toRep_eq_of_isRep hp]
    exact toRep_of_isUnit hu
  · rintro rfl; exact ⟨isRep_one, qnorm_one⟩

lemma qRepCount_one : qRepCount 1 = 1 := by simp [qRepCount, qRepNormSet_one]

lemma sum_qRepBall_eq_sum_norm {M : Type*} [AddCommMonoid M] (X : ℕ) (f : ZS3 → M) :
    ∑ z ∈ qRepBall X, f z = ∑ n ∈ Finset.Icc 1 X, ∑ z ∈ qRepNormSet n, f z := by
  have hfib : ∑ z ∈ qRepBall X, f z =
      ∑ n ∈ Finset.Icc 1 X, ∑ z ∈ (qRepBall X).filter (fun z => qnorm z = n), f z := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun z hz => ?_) _
    exact Finset.mem_Icc.mpr ⟨(qnorm_pos_iff z).mpr (mem_qRepBall.mp hz).1.ne_zero,
      (mem_qRepBall.mp hz).2⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun n hn => ?_
  congr 1; ext z
  simp only [Finset.mem_filter, mem_qRepBall, mem_qRepNormSet]
  have hle := (Finset.mem_Icc.mp hn).2
  exact ⟨fun ⟨⟨hp, _⟩, heq⟩ => ⟨hp, heq⟩, fun ⟨hp, heq⟩ => ⟨⟨hp, heq ▸ hle⟩, heq⟩⟩

lemma card_qRepBall_eq_sum_qRepCount (X : ℕ) :
    (qRepBall X).card = ∑ n ∈ Finset.Icc 1 X, qRepCount n := by
  simpa [qRepCount] using sum_qRepBall_eq_sum_norm X (fun _ => (1 : ℕ))

lemma isCoprime_of_coprime_qnorm {x y : ZS3} (h : Nat.Coprime (qnorm x) (qnorm y)) :
    IsCoprime x y := by
  by_cases hx : x = 0
  · subst hx; rw [qnorm_zero, Nat.coprime_zero_left] at h
    rcases (qnorm_eq_one_iff y).mp h with ⟨u, hu⟩
    exact ⟨0, (u⁻¹ : ZS3ˣ), by
      rw [← hu, zero_mul, zero_add, ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
  by_cases hy : y = 0
  · subst hy; rw [qnorm_zero, Nat.coprime_zero_right] at h
    rcases (qnorm_eq_one_iff x).mp h with ⟨u, hu⟩
    exact ⟨(u⁻¹ : ZS3ˣ), 0, by
      rw [← hu, zero_mul, add_zero, ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
  let g := EuclideanDomain.gcd x y
  have hgu : IsUnit g := by
    rw [← qnorm_eq_one_iff]
    have hd1 : qnorm g ∣ qnorm x := qnorm_dvd_of_dvd (EuclideanDomain.gcd_dvd_left x y)
    have hd2 : qnorm g ∣ qnorm y := qnorm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right x y)
    exact Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  rcases hgu with ⟨u, hu⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab x y
  refine ⟨((u⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdA x y,
          ((u⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdB x y, ?_⟩
  calc ((u⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdA x y * x +
        ((u⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdB x y * y
      = ((u⁻¹ : ZS3ˣ) : ZS3) * g := by dsimp [g]; rw [hbez]; ring
    _ = ((u⁻¹ : ZS3ˣ) : ZS3) * (u : ZS3) := by rw [hu]
    _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- The norm of an `IsRep` prime is a prime (ramified, split) or the square of a prime
(inert). -/
lemma qnorm_repPrime_eq_prime_pow {p : ZS3} (hp1 : IsRep p) (hp2 : Prime p) :
    ∃ q e : ℕ, Nat.Prime q ∧ 1 ≤ e ∧ qnorm p = q ^ e := by
  rcases repPrime_dichotomy hp1 hp2 with rfl | rfl | ⟨hqp, _⟩ | ⟨r, hrp, _, rfl⟩
  · exact ⟨2, 1, Nat.prime_two, le_rfl, by rw [qnorm_pi2, pow_one]⟩
  · exact ⟨3, 1, Nat.prime_three, le_rfl, by rw [qnorm_pi3, pow_one]⟩
  · exact ⟨qnorm p, 1, hqp, le_rfl, (pow_one _).symm⟩
  · exact ⟨r, 2, hrp, by norm_num, qnorm_natCast r⟩

/-- Weighted multiplicativity of the norm fibres: for coprime `a`, `b` the map
`(x, y) ↦ toRep (x * y)` is a bijection `qRepNormSet a × qRepNormSet b → qRepNormSet (a * b)`. -/
lemma sum_qRepNormSet_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (f : ZS3 → ℂ)
    (hf : ∀ x y : ZS3, x ≠ 0 → y ≠ 0 → f (toRep (x * y)) = f x * f y) :
    ∑ z ∈ qRepNormSet (a * b), f z =
      (∑ x ∈ qRepNormSet a, f x) * (∑ y ∈ qRepNormSet b, f y) := by
  by_cases ha : a = 0
  · subst ha; simp [qRepNormSet_zero]
  by_cases hb : b = 0
  · subst hb; simp [qRepNormSet_zero]
  rw [Finset.sum_mul_sum,
    ← Finset.sum_product' (qRepNormSet a) (qRepNormSet b) (fun x y => f x * f y)]
  symm
  refine Finset.sum_bij (fun p _ => toRep (p.1 * p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases mem_qRepNormSet.mp h1 with ⟨hp1, hn1⟩
    rcases mem_qRepNormSet.mp h2 with ⟨hp2, hn2⟩
    refine mem_qRepNormSet.mpr ⟨toRep_isRep (mul_ne_zero hp1.ne_zero hp2.ne_zero), ?_⟩
    rw [qnorm_toRep, qnorm_mul, hn1, hn2]
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp hp2 with ⟨h2a, h2b⟩
    rcases mem_qRepNormSet.mp h1a with ⟨hp1a, hn1a⟩
    rcases mem_qRepNormSet.mp h1b with ⟨hp1b, hn1b⟩
    rcases mem_qRepNormSet.mp h2a with ⟨hp2a, hn2a⟩
    rcases mem_qRepNormSet.mp h2b with ⟨hp2b, hn2b⟩
    have hass : Associated (p1.1 * p1.2) (p2.1 * p2.2) := toRep_eq_iff_associated.mp heq
    have hc12 : IsCoprime p1.1 p2.2 := isCoprime_of_coprime_qnorm (by rw [hn1a, hn2b]; exact hcop)
    have hc21 : IsCoprime p2.1 p1.2 := isCoprime_of_coprime_qnorm (by rw [hn2a, hn1b]; exact hcop)
    have hd1 : p1.1 ∣ p2.1 :=
      hc12.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.dvd)
    have hd2 : p2.1 ∣ p1.1 :=
      hc21.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.symm.dvd)
    have hx : p1.1 = p2.1 := by
      rw [← toRep_eq_of_isRep hp1a, ← toRep_eq_of_isRep hp2a, toRep_eq_iff_associated]
      exact associated_of_dvd_dvd hd1 hd2
    have hy : p1.2 = p2.2 := by
      rw [hx] at hass
      rcases hass with ⟨u, hu⟩
      have hass2 : Associated p1.2 p2.2 :=
        ⟨u, mul_left_cancel₀ hp2a.ne_zero (by rw [← mul_assoc, hu])⟩
      rw [← toRep_eq_of_isRep hp1b, ← toRep_eq_of_isRep hp2b, toRep_eq_iff_associated]
      exact hass2
    exact Prod.ext hx hy
  · intro z hz
    rcases mem_qRepNormSet.mp hz with ⟨hzp, hzn⟩
    have hzne := hzp.ne_zero
    let Sa := (qPrimeDivisors z).filter (fun p => qnorm p ∣ a)
    let Sb := (qPrimeDivisors z).filter (fun p => qnorm p ∣ b)
    have hpart : ∀ p ∈ qPrimeDivisors z,
        (qnorm p ∣ a ∧ ¬ qnorm p ∣ b) ∨ (qnorm p ∣ b ∧ ¬ qnorm p ∣ a) := by
      intro p hp
      obtain ⟨hp1, hp2, hpz⟩ := (mem_qPrimeDivisors hzne).mp hp
      have hdp : qnorm p ∣ a * b := hzn ▸ qnorm_dvd_of_dvd hpz
      obtain ⟨q, e, hq, he, hqe⟩ := qnorm_repPrime_eq_prime_pow hp1 hp2
      rw [hqe] at hdp ⊢
      have hqdvd : q ∣ q ^ e := dvd_pow_self q (by omega)
      rcases hq.dvd_mul.mp (dvd_trans hqdvd hdp) with hqa | hqb
      · have hnb : ¬ q ∣ b := fun h =>
          hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa h)
        have hncb : Nat.Coprime (q ^ e) b := (hq.coprime_iff_not_dvd.mpr hnb).pow_left e
        exact Or.inl ⟨hncb.dvd_of_dvd_mul_right hdp, fun h => hnb (dvd_trans hqdvd h)⟩
      · have hna : ¬ q ∣ a := fun h =>
          hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hqb)
        have hnca : Nat.Coprime (q ^ e) a := (hq.coprime_iff_not_dvd.mpr hna).pow_left e
        exact Or.inr ⟨hnca.dvd_of_dvd_mul_left hdp, fun h => hna (dvd_trans hqdvd h)⟩
    have hunion : Sa ∪ Sb = qPrimeDivisors z := by
      ext p; simp only [Sa, Sb, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp
      · intro hp
        rcases hpart p hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, h1⟩
    have hdisj : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]; intro p hpa hpb
      rcases hpart p (Finset.mem_filter.mp hpa).1 with ⟨_, hnb⟩ | ⟨_, hna⟩
      · exact hnb (Finset.mem_filter.mp hpb).2
      · exact hna (Finset.mem_filter.mp hpa).2
    let x := toRep (∏ p ∈ Sa, p ^ qVal z p)
    let y := toRep (∏ p ∈ Sb, p ^ qVal z p)
    have hxne : (∏ p ∈ Sa, p ^ qVal z p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ ((mem_qPrimeDivisors hzne).mp (Finset.mem_filter.mp hp).1).2.1.ne_zero
    have hyne : (∏ p ∈ Sb, p ^ qVal z p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ ((mem_qPrimeDivisors hzne).mp (Finset.mem_filter.mp hp).1).2.1.ne_zero
    have hxy : toRep (x * y) = z := by
      dsimp [x, y]
      rw [← toRep_mul, ← Finset.prod_union hdisj, hunion]
      exact (toRep_eq_iff_associated.mpr (associated_prod_qPrimeDivisors z hzne)).trans
        (toRep_eq_of_isRep hzp)
    have hgn_prod : qnorm x * qnorm y = a * b := by
      rw [← qnorm_mul, ← qnorm_toRep, hxy, hzn]
    have hcop_xb : Nat.Coprime (qnorm x) b := by
      dsimp [x]; rw [qnorm_toRep, qnorm_prod]
      exact Nat.Coprime.prod_left fun p hp => by
        rw [qnorm_pow]
        exact (Nat.Coprime.coprime_dvd_left (Finset.mem_filter.mp hp).2 hcop).pow_left _
    have hcop_ya : Nat.Coprime (qnorm y) a := by
      dsimp [y]; rw [qnorm_toRep, qnorm_prod]
      exact Nat.Coprime.prod_left fun p hp => by
        rw [qnorm_pow]
        exact (Nat.Coprime.coprime_dvd_left (Finset.mem_filter.mp hp).2 hcop.symm).pow_left _
    have hxa_le : qnorm x ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha)
      (hcop_xb.dvd_of_dvd_mul_right ⟨qnorm y, by linarith⟩)
    have hyb_le : qnorm y ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb)
      (hcop_ya.dvd_of_dvd_mul_left ⟨qnorm x, by linarith⟩)
    have hgnx : qnorm x = a := by
      by_contra hlt
      have h1 : qnorm x < a := lt_of_le_of_ne hxa_le hlt
      have h2 : qnorm x * qnorm y < a * b := by nlinarith [Nat.pos_of_ne_zero hb]
      omega
    have hgny : qnorm y = b := by
      rw [hgnx] at hgn_prod; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hgn_prod
    exact ⟨(x, y), Finset.mem_product.mpr ⟨mem_qRepNormSet.mpr ⟨toRep_isRep hxne, hgnx⟩,
      mem_qRepNormSet.mpr ⟨toRep_isRep hyne, hgny⟩⟩, hxy⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact (hf p.1 p.2 (mem_qRepNormSet.mp h1).1.ne_zero (mem_qRepNormSet.mp h2).1.ne_zero).symm

lemma qRepCount_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    qRepCount (a * b) = qRepCount a * qRepCount b := by
  have h := sum_qRepNormSet_mul_of_coprime hcop (fun _ => (1 : ℂ)) (fun _ _ _ _ => by simp)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  unfold qRepCount
  exact_mod_cast h

/-- An `IsRep` prime whose norm divides a power of the rational prime `q` lies over `q`. -/
lemma repPrime_of_qnorm_dvd_prime_pow {p : ZS3} (hp1 : IsRep p) (hp2 : Prime p) {q : ℕ}
    (hq : Nat.Prime q) {k : ℕ} (hdp : qnorm p ∣ q ^ k) :
    (q = 2 ∧ p = pi2) ∨ (q = 3 ∧ p = pi3) ∨
    ((Nat.mod q 12 = 1 ∨ Nat.mod q 12 = 11) ∧ qnorm p = q) ∨
    ((Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) ∧ p = (q : ZS3)) := by
  rcases repPrime_dichotomy hp1 hp2 with rfl | rfl | ⟨hqp, hmod⟩ | ⟨r, hrp, hr, rfl⟩
  · rw [qnorm_pi2] at hdp
    exact Or.inl ⟨((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
      (Nat.prime_two.dvd_of_dvd_pow hdp)).symm, rfl⟩
  · rw [qnorm_pi3] at hdp
    exact Or.inr (Or.inl ⟨((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      (Nat.prime_three.dvd_of_dvd_pow hdp)).symm, rfl⟩)
  · have he := (Nat.prime_dvd_prime_iff_eq hqp hq).mp (hqp.dvd_of_dvd_pow hdp)
    exact Or.inr (Or.inr (Or.inl ⟨by rw [← he]; exact hmod, he⟩))
  · rw [qnorm_natCast] at hdp
    have hrq := (Nat.prime_dvd_prime_iff_eq hrp hq).mp
      (hrp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by norm_num)) hdp))
    subst hrq
    exact Or.inr (Or.inr (Or.inr ⟨hr, rfl⟩))

private lemma not_mod_two : ¬ ((Nat.mod 2 12 = 1 ∨ Nat.mod 2 12 = 11) ∨
    (Nat.mod 2 12 = 5 ∨ Nat.mod 2 12 = 7)) := by decide

private lemma not_mod_three : ¬ ((Nat.mod 3 12 = 1 ∨ Nat.mod 3 12 = 11) ∨
    (Nat.mod 3 12 = 5 ∨ Nat.mod 3 12 = 7)) := by decide

private lemma not_split_and_inert {q : ℕ} (h1 : Nat.mod q 12 = 1 ∨ Nat.mod q 12 = 11)
    (h2 : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) : False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> exact absurd h2 (by decide)

/-- If the only prime divisor of `z` is `p`, then `z` is the representative of a power of `p`. -/
lemma eq_toRep_pow_of_qPrimeDivisors_subset {z p : ZS3} (hz : IsRep z) (hp1 : IsRep p)
    (hp2 : Prime p) (hpf : qPrimeDivisors z ⊆ {p}) : z = toRep (p ^ qVal z p) := by
  have hzne := hz.ne_zero
  have hprod : ∏ r ∈ qPrimeDivisors z, r ^ qVal z r = p ^ qVal z p := by
    have h1 : ∏ r ∈ qPrimeDivisors z, r ^ qVal z r =
        ∏ r ∈ ({p} : Finset ZS3), r ^ qVal z r :=
      Finset.prod_subset hpf fun r hr hnot => by
        rw [Finset.mem_singleton.mp hr] at hnot ⊢
        rw [qVal_eq_zero_of_not_mem hzne hp1 hp2 hnot, pow_zero]
    rw [h1, Finset.prod_singleton]
  have hass := associated_prod_qPrimeDivisors z hzne
  rw [hprod] at hass
  calc z = toRep z := (toRep_eq_of_isRep hz).symm
    _ = toRep (p ^ qVal z p) := toRep_eq_iff_associated.mpr hass.symm

/-- If every ideal of norm `(N p) ^ k` is supported on the prime `p`, there is exactly one. -/
lemma qRepNormSet_pow_eq_singleton {p : ZS3} (hp1 : IsRep p) (hp2 : Prime p) (k : ℕ)
    (hall : ∀ z : ZS3, IsRep z → qnorm z = qnorm p ^ k → qPrimeDivisors z ⊆ {p}) :
    qRepNormSet (qnorm p ^ k) = {toRep (p ^ k)} := by
  ext z; simp only [mem_qRepNormSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hzr, hzn⟩
    have h := eq_toRep_pow_of_qPrimeDivisors_subset hzr hp1 hp2 (hall z hzr hzn)
    have hn := congrArg qnorm h
    rw [qnorm_toRep, qnorm_pow] at hn
    have hk : qVal z p = k :=
      Nat.pow_right_injective (two_le_qnorm_of_prime hp2) (hn.symm.trans hzn)
    rw [← hk]; exact h
  · rintro rfl
    exact ⟨toRep_isRep (pow_ne_zero k hp2.ne_zero), by rw [qnorm_toRep, qnorm_pow]⟩

lemma qRepNormSet_two_pow (k : ℕ) : qRepNormSet (2 ^ k) = {toRep (pi2 ^ k)} := by
  have h := qRepNormSet_pow_eq_singleton isRep_pi2 prime_pi2 k ?_
  · rwa [qnorm_pi2] at h
  · intro z hzr hzn p hp
    rw [qnorm_pi2] at hzn
    obtain ⟨hp1, hp2, hpz⟩ := (mem_qPrimeDivisors hzr.ne_zero).mp hp
    have hdp : qnorm p ∣ 2 ^ k := hzn ▸ qnorm_dvd_of_dvd hpz
    rw [Finset.mem_singleton]
    rcases repPrime_of_qnorm_dvd_prime_pow hp1 hp2 Nat.prime_two hdp with
      ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (by norm_num)
    · exact absurd (Or.inl h) not_mod_two
    · exact absurd (Or.inr h) not_mod_two

lemma qRepNormSet_three_pow (k : ℕ) : qRepNormSet (3 ^ k) = {toRep (pi3 ^ k)} := by
  have h := qRepNormSet_pow_eq_singleton isRep_pi3 prime_pi3 k ?_
  · rwa [qnorm_pi3] at h
  · intro z hzr hzn p hp
    rw [qnorm_pi3] at hzn
    obtain ⟨hp1, hp2, hpz⟩ := (mem_qPrimeDivisors hzr.ne_zero).mp hp
    have hdp : qnorm p ∣ 3 ^ k := hzn ▸ qnorm_dvd_of_dvd hpz
    rw [Finset.mem_singleton]
    rcases repPrime_of_qnorm_dvd_prime_pow hp1 hp2 Nat.prime_three hdp with
      ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (by norm_num)
    · exact h
    · exact absurd (Or.inl h) not_mod_three
    · exact absurd (Or.inr h) not_mod_three

private lemma qPrimeDivisors_subset_inert {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) {z : ZS3} (hz : z ≠ 0) {k : ℕ}
    (hzn : qnorm z = q ^ k) : qPrimeDivisors z ⊆ {(q : ZS3)} := by
  intro p hp
  obtain ⟨hp1, hp2, hpz⟩ := (mem_qPrimeDivisors hz).mp hp
  have hdp : qnorm p ∣ q ^ k := hzn ▸ qnorm_dvd_of_dvd hpz
  rw [Finset.mem_singleton]
  rcases repPrime_of_qnorm_dvd_prime_pow hp1 hp2 hq hdp with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
  · subst h; exact absurd (Or.inr hmod) not_mod_two
  · subst h; exact absurd (Or.inr hmod) not_mod_three
  · exact (not_split_and_inert h hmod).elim
  · exact h

lemma qRepNormSet_inert_pow_even {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) (m : ℕ) :
    qRepNormSet (q ^ (2 * m)) = {toRep ((q : ZS3) ^ m)} := by
  have hqr : IsRep (q : ZS3) := isRep_natCast hq.pos
  have hqp : Prime (q : ZS3) := prime_natCast_of_mod_twelve_five_or_seven hq hmod
  have h := qRepNormSet_pow_eq_singleton hqr hqp m ?_
  · rwa [qnorm_natCast, ← pow_mul] at h
  · intro z hzr hzn
    rw [qnorm_natCast, ← pow_mul] at hzn
    exact qPrimeDivisors_subset_inert hq hmod hzr.ne_zero hzn

lemma qRepNormSet_inert_pow_odd {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) (m : ℕ) :
    qRepNormSet (q ^ (2 * m + 1)) = ∅ := by
  have hqr : IsRep (q : ZS3) := isRep_natCast hq.pos
  have hqp : Prime (q : ZS3) := prime_natCast_of_mod_twelve_five_or_seven hq hmod
  ext z; simp only [mem_qRepNormSet, Finset.notMem_empty, iff_false, not_and]
  intro hzr hzn
  have h := eq_toRep_pow_of_qPrimeDivisors_subset hzr hqr hqp
    (qPrimeDivisors_subset_inert hq hmod hzr.ne_zero hzn)
  have hn := congrArg qnorm h
  rw [qnorm_toRep, qnorm_pow, qnorm_natCast, ← pow_mul, hzn] at hn
  have he : 2 * m + 1 = 2 * qVal z (q : ZS3) := Nat.pow_right_injective hq.two_le hn
  omega

private lemma qnorm_eq_of_split {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 1 ∨ Nat.mod q 12 = 11) {p : ZS3} (hp1 : IsRep p) (hp2 : Prime p)
    {k : ℕ} (hdp : qnorm p ∣ q ^ k) : qnorm p = q := by
  rcases repPrime_of_qnorm_dvd_prime_pow hp1 hp2 hq hdp with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · subst h; exact absurd (Or.inl hmod) not_mod_two
  · subst h; exact absurd (Or.inl hmod) not_mod_three
  · exact h
  · exact (not_split_and_inert hmod h).elim

/-- A split prime `q` has exactly `k + 1` ideals of norm `q ^ k`. -/
lemma card_qRepNormSet_split_pow {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 1 ∨ Nat.mod q 12 = 11) (k : ℕ) :
    (qRepNormSet (q ^ k)).card = k + 1 := by
  obtain ⟨p1, p2, hne12, hp1_prim, hp1, hgn1, hp2_prim, hp2, hgn2, _, huniq⟩ :=
    exists_two_rep_primes_of_split hq hmod
  rw [← Finset.card_range (k + 1)]
  symm
  refine Finset.card_bij (fun j _ => toRep (p1 ^ j * p2 ^ (k - j))) ?_ ?_ ?_
  · intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : p1 ^ j * p2 ^ (k - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hp2.ne_zero)
    refine mem_qRepNormSet.mpr ⟨toRep_isRep hne, ?_⟩
    rw [qnorm_toRep, qnorm_mul, qnorm_pow, qnorm_pow, hgn1, hgn2, ← pow_add,
      Nat.add_sub_cancel' hjk]
  · intro j1 _ j2 _ heq
    have hv : ∀ j : ℕ, qVal (toRep (p1 ^ j * p2 ^ (k - j))) p1 = j := fun j => by
      rw [qVal_toRep (mul_ne_zero (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hp2.ne_zero)) hp1,
        qVal_mul (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hp2.ne_zero) hp1,
        qVal_pow hp1.ne_zero hp1, qVal_pow hp2.ne_zero hp1, qVal_self_of_prime hp1,
        qVal_prime_of_ne hp2_prim hp2 hp1_prim hp1 hne12.symm, mul_one, mul_zero, add_zero]
    have h1 := hv j1
    rw [heq, hv j2] at h1
    exact h1.symm
  · intro z hz
    rcases mem_qRepNormSet.mp hz with ⟨hzp, hzn⟩
    have hzne := hzp.ne_zero
    have hpf : qPrimeDivisors z ⊆ {p1, p2} := by
      intro p hp
      obtain ⟨hp_1, hp_2, hpz⟩ := (mem_qPrimeDivisors hzne).mp hp
      have hdp : qnorm p ∣ q ^ k := hzn ▸ qnorm_dvd_of_dvd hpz
      have hgnp : qnorm p = q := qnorm_eq_of_split hq hmod hp_1 hp_2 hdp
      rcases huniq p hp_1 hp_2 hgnp with rfl | rfl <;> simp
    have hprod_eq : ∏ p ∈ qPrimeDivisors z, p ^ qVal z p = p1 ^ qVal z p1 * p2 ^ qVal z p2 := by
      have h1 : ∏ p ∈ qPrimeDivisors z, p ^ qVal z p =
          ∏ p ∈ ({p1, p2} : Finset ZS3), p ^ qVal z p :=
        Finset.prod_subset hpf fun p hp hnot => by
          rcases Finset.mem_insert.mp hp with rfl | h2
          · rw [qVal_eq_zero_of_not_mem hzne hp1_prim hp1 hnot, pow_zero]
          · rw [Finset.mem_singleton.mp h2] at hnot ⊢
            rw [qVal_eq_zero_of_not_mem hzne hp2_prim hp2 hnot, pow_zero]
      rw [h1, Finset.prod_pair hne12]
    have hsum_val : qVal z p1 + qVal z p2 = k := by
      have hgn_eq : qnorm z = q ^ (qVal z p1 + qVal z p2) := by
        rw [qnorm_eq_prod_qPrimeDivisors hzne]
        have h1 : ∏ p ∈ qPrimeDivisors z, qnorm p ^ qVal z p =
            ∏ p ∈ ({p1, p2} : Finset ZS3), qnorm p ^ qVal z p :=
          Finset.prod_subset hpf fun p hp hnot => by
            rcases Finset.mem_insert.mp hp with rfl | h2
            · rw [qVal_eq_zero_of_not_mem hzne hp1_prim hp1 hnot, pow_zero]
            · rw [Finset.mem_singleton.mp h2] at hnot ⊢
              rw [qVal_eq_zero_of_not_mem hzne hp2_prim hp2 hnot, pow_zero]
        rw [h1, Finset.prod_pair hne12, hgn1, hgn2, ← pow_add]
      exact Nat.pow_right_injective hq.two_le (hgn_eq.symm.trans hzn)
    refine ⟨qVal z p1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show k - qVal z p1 = qVal z p2 by omega, ← hprod_eq]
    exact (toRep_eq_iff_associated.mpr (associated_prod_qPrimeDivisors z hzne)).trans
      (toRep_eq_of_isRep hzp)

lemma chi12_natCast_pow (q i : ℕ) :
    chi12 ((q ^ i : ℕ) : ZMod 12) = chi12 ((q : ℕ) : ZMod 12) ^ i := by
  rw [Nat.cast_pow, map_pow]

private lemma chi12_ramified {q : ℕ} (h : q = 2 ∨ q = 3) : chi12 ((q : ℕ) : ZMod 12) = 0 := by
  rw [chi12_apply_nat]
  rcases h with rfl | rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]

private lemma chi12_split {q : ℕ} (h : Nat.mod q 12 = 1 ∨ Nat.mod q 12 = 11) :
    chi12 ((q : ℕ) : ZMod 12) = 1 := by
  rw [chi12_apply_nat, ite_eq_left h]

private lemma chi12_inert {q : ℕ} (h : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) :
    chi12 ((q : ℕ) : ZMod 12) = -1 := by
  rw [chi12_apply_nat, ite_eq_right (fun h' => not_split_and_inert h' h), ite_eq_left h]

private lemma prime_mod_twelve_cases {q : ℕ} (hq : Nat.Prime q) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    (Nat.mod q 12 = 1 ∨ Nat.mod q 12 = 11) ∨ (Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) := by
  have hn2 : ¬ 2 ∣ q := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have hn3 : ¬ 3 ∣ q := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
  change (q % 12 = 1 ∨ q % 12 = 11) ∨ (q % 12 = 5 ∨ q % 12 = 7)
  omega

private lemma sum_range_zero_pow (k : ℕ) : ∑ i ∈ Finset.range (k + 1), (0 : ℂ) ^ i = 1 := by
  rw [Finset.sum_range_succ']
  simp

private lemma sum_range_neg_one_pow_even (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ i = 1 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp1 : (-1 : ℂ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℂ) ^ (2 * r + 1 + 1) = 1 := by
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
    rw [hp1, hp2]; ring

private lemma sum_range_neg_one_pow_odd (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1 + 1), (-1 : ℂ) ^ i = 0 := by
  rw [Finset.sum_range_succ, sum_range_neg_one_pow_even]
  have hp1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hp1]; ring

lemma chi12_zetaMul_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    chi12.zetaMul (q ^ k) = ∑ i ∈ Finset.range (k + 1), chi12 ((q ^ i : ℕ) : ZMod 12) := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.mul_apply]
  have hanti := Nat.sum_divisorsAntidiagonal' (n := q ^ k) (f := fun a b =>
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) a *
      (toArithmeticFunction (fun n : ℕ => chi12 (n : ZMod 12))) b)
  rw [hanti, Nat.divisors_prime_pow hq, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk]
  have hne1 : q ^ i ≠ 0 := pow_ne_zero i hq.ne_zero
  have hne2 : q ^ k / q ^ i ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hne1, Nat.le_of_dvd (pow_pos hq.pos k)
      (Nat.pow_dvd_pow q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))⟩
  have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (q ^ k / q ^ i) = 1 := by
    simp [ArithmeticFunction.zeta_apply, hne2]
  have hchi : (toArithmeticFunction (fun n : ℕ => chi12 (n : ZMod 12))) (q ^ i) =
      chi12 ((q ^ i : ℕ) : ZMod 12) := by
    change (if q ^ i = 0 then 0 else chi12 ((q ^ i : ℕ) : ZMod 12)) = _
    rw [ite_eq_right hne1]
  rw [hzeta, hchi, one_mul]

/-- Prime-power case of `r_K = 1 * chi12` (ramified `2`, ramified `3`, split, inert). -/
lemma qRepCount_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    (qRepCount (q ^ k) : ℂ) = chi12.zetaMul (q ^ k) := by
  rw [chi12_zetaMul_prime_pow hq k]
  simp only [chi12_natCast_pow]
  by_cases hq2 : q = 2
  · rw [chi12_ramified (Or.inl hq2), sum_range_zero_pow]
    subst hq2
    rw [qRepCount, qRepNormSet_two_pow, Finset.card_singleton, Nat.cast_one]
  by_cases hq3 : q = 3
  · rw [chi12_ramified (Or.inr hq3), sum_range_zero_pow]
    subst hq3
    rw [qRepCount, qRepNormSet_three_pow, Finset.card_singleton, Nat.cast_one]
  rcases prime_mod_twelve_cases hq hq2 hq3 with hsplit | hinert
  · rw [chi12_split hsplit, qRepCount, card_qRepNormSet_split_pow hq hsplit]
    simp
  · rw [chi12_inert hinert]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [sum_range_neg_one_pow_even, qRepCount, qRepNormSet_inert_pow_even hq hinert,
        Finset.card_singleton, Nat.cast_one]
    · rw [sum_range_neg_one_pow_odd, qRepCount, qRepNormSet_inert_pow_odd hq hinert,
        Finset.card_empty, Nat.cast_zero]

/-- Dedekind representation identity for `ℚ(√3)`: `qRepCount n = (1 * χ₁₂)(n)`. -/
theorem qRepCount_eq_zetaMul_chi12 (n : ℕ) : (qRepCount n : ℂ) = chi12.zetaMul n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [qRepCount_zero]
    by_cases hn1 : n = 1
    · subst hn1; rw [qRepCount_one, Nat.cast_one, chi12.isMultiplicative_zetaMul.map_one]
    let p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    let k := n.factorization p
    have hpk : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ k
    have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk
    have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn0).pow_left k
    have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.minFac_dvd n)
    have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
    have hm_lt : m < n := Nat.div_lt_self (by omega) hpk_gt1
    rw [← hmul, qRepCount_mul_of_coprime hcop, Nat.cast_mul,
      chi12.isMultiplicative_zetaMul.map_mul_of_coprime hcop,
      qRepCount_prime_pow hp k, ih m hm_lt]

/-- Dedekind zeta function of `ℚ(√3)`, defined as `ζ(s) L(s, χ₁₂)`. -/
def qZeta (s : ℂ) : ℂ := riemannZeta s * chi12.LFunction s

lemma LSeriesSummable_qRepCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (qRepCount n : ℂ)) s :=
  (LSeriesSummable_congr s (fun {n} _ => qRepCount_eq_zetaMul_chi12 n)).mpr
    (chi12.LSeriesSummable_zetaMul hs)

lemma LSeries_qRepCount_eq_qZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (qRepCount n : ℂ)) s = qZeta s := by
  rw [LSeries_congr (fun {n} _ => qRepCount_eq_zetaMul_chi12 n) s]
  exact OAI.LargePrimeGaps.LSeries_zetaMul_eq chi12 hs

lemma qZeta_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ qZeta s :=
  (differentiableAt_riemannZeta hs).mul
    ((DirichletCharacter.differentiable_LFunction chi12_ne_one).differentiableAt)

lemma chi12_LFunction_one_pos : 0 < (chi12.LFunction 1).re ∧ (chi12.LFunction 1).im = 0 :=
  ⟨OAI.LargePrimeGaps.quadratic_LFunction_re_pos_one chi12_ne_one chi12_sq,
    OAI.LargePrimeGaps.quadratic_LFunction_im chi12_ne_one chi12_sq (x := 1) zero_lt_one⟩

/-- Generic form of the negativity statement (the L-function is an abstract function here, so
that no type-checking step has to look inside `chi12.LFunction`). -/
private lemma zeta_mul_re_neg_near_one (L : ℂ → ℂ)
    (hc : Continuous (fun x : ℝ => (L (x : ℂ)).re)) (h1 : 0 < (L ((1 : ℝ) : ℂ)).re)
    (him : ∀ x : ℝ, 0 < x → (L (x : ℂ)).im = 0) :
    ∃ β₀ : ℝ, 99 / 100 ≤ β₀ ∧ β₀ < 1 ∧
      ∀ β : ℝ, β₀ ≤ β → β < 1 → (riemannZeta (β : ℂ) * L (β : ℂ)).im = 0 ∧
        (riemannZeta (β : ℂ) * L (β : ℂ)).re < 0 := by
  have hev : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), 0 < (L (x : ℂ)).re :=
    (hc.continuousAt.tendsto).eventually (lt_mem_nhds h1)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let β₀ := max (99 / 100 : ℝ) (1 - δ / 2)
  refine ⟨β₀, le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ]), fun β hβ0 hβ1 => ?_⟩
  have hβ99 : 99 / 100 ≤ β := le_trans (le_max_left _ _) hβ0
  have hβpos : 0 < β := by linarith only [hβ99]
  have hdist : dist β 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith only [hβ1])]
    linarith only [le_trans (le_max_right _ _) hβ0, hδ]
  have hchi_re : 0 < (L (β : ℂ)).re := hball hdist
  have hchi_im : (L (β : ℂ)).im = 0 := him β hβpos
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
  exact ⟨by simp [Complex.mul_im, hz_im, hchi_im],
    by simp only [Complex.mul_re, hz_im, hchi_im, mul_zero, sub_zero]
       exact mul_neg_of_neg_of_pos hz_re hchi_re⟩

/-- Real negativity of `qZeta` just to the left of `s = 1`. -/
lemma qZeta_re_neg_near_one :
    ∃ β₀ : ℝ, 99 / 100 ≤ β₀ ∧ β₀ < 1 ∧
      ∀ β : ℝ, β₀ ≤ β → β < 1 → (qZeta (β : ℂ)).im = 0 ∧ (qZeta (β : ℂ)).re < 0 :=
  zeta_mul_re_neg_near_one (fun s => chi12.LFunction s)
    (Complex.continuous_re.comp
      ((DirichletCharacter.differentiable_LFunction chi12_ne_one).continuous.comp
        Complex.continuous_ofReal))
    (by rw [Complex.ofReal_one]; exact chi12_LFunction_one_pos.1)
    (fun _ hx => OAI.LargePrimeGaps.quadratic_LFunction_im chi12_ne_one chi12_sq hx)

/-! ### Section 4: Prime ideal theorem for `ZS3` from `OAI.LargePrimeGaps.siegelWalfisz` -/

lemma qLambda_one : qLambda 1 = 0 := by
  unfold qLambda
  rw [dite_eq_right]
  rintro ⟨p, k, _, hp, hk, hass⟩
  have h1 : qnorm p ^ k = 1 := by rw [← qnorm_pow, qnorm_eq_of_associated hass, qnorm_one]
  have h2 := two_le_qnorm_of_prime hp
  have h3 : 2 ≤ qnorm p ^ k := le_trans h2 (Nat.le_self_pow (by omega) _)
  omega

private lemma exists_prime_pow_of_qLambda_ne_zero {z : ZS3} (h : qLambda z ≠ 0) :
    ∃ (p : ZS3) (j : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ j ∧ Associated (p ^ j) z := by
  by_contra hno
  unfold qLambda at h
  rw [dite_eq_right (fun hh => absurd hh hno)] at h
  exact h rfl

private lemma sum_qLambda_of_singleton {q k : ℕ} {p : ZS3} (hp : Prime p) (hk : 1 ≤ k)
    (hset : qRepNormSet (q ^ k) = {toRep (p ^ k)}) :
    (∑ z ∈ qRepNormSet (q ^ k), (qLambda z : ℂ)) = ((Real.log (qnorm p : ℝ) : ℝ) : ℂ) := by
  rw [hset, Finset.sum_singleton, qLambda_of_associated (toRep_associated _),
    qLambda_prime_pow hp hk]

/-- Exact norm-fibre identity: `∑ z ∈ qRepNormSet n, qLambda z = (1 + χ₁₂(n)) * Λ(n)`. -/
lemma sum_qRepNormSet_qLambda_eq (n : ℕ) :
    (∑ z ∈ qRepNormSet n, (qLambda z : ℂ)) =
      (1 + chi12 (n : ZMod 12)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [qRepNormSet_zero]
  by_cases hn1 : n = 1
  · subst hn1
    rw [qRepNormSet_one, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one,
      Complex.ofReal_zero, mul_zero, qLambda_one, Complex.ofReal_zero]
  by_cases hpp : IsPrimePow n
  · rcases hpp with ⟨q, k, hq_ir, hk_pos, rfl⟩
    have hq : Nat.Prime q := Nat.prime_iff.mpr hq_ir
    have hk1 : 1 ≤ k := hk_pos
    have hlam_nat : ArithmeticFunction.vonMangoldt (q ^ k) = Real.log (q : ℝ) :=
      (ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne').trans
        (ArithmeticFunction.vonMangoldt_apply_prime hq)
    rw [hlam_nat, chi12_natCast_pow]
    by_cases hq2 : q = 2
    · rw [chi12_ramified (Or.inl hq2), zero_pow hk_pos.ne', add_zero, one_mul]
      subst hq2
      rw [sum_qLambda_of_singleton prime_pi2 hk1 (qRepNormSet_two_pow k), qnorm_pi2]
    by_cases hq3 : q = 3
    · rw [chi12_ramified (Or.inr hq3), zero_pow hk_pos.ne', add_zero, one_mul]
      subst hq3
      rw [sum_qLambda_of_singleton prime_pi3 hk1 (qRepNormSet_three_pow k), qnorm_pi3]
    rcases prime_mod_twelve_cases hq hq2 hq3 with hsplit | hinert
    · obtain ⟨p1, p2, hne12, hp1_prim, hp1, hgn1, hp2_prim, hp2, hgn2, _, huniq⟩ :=
        exists_two_rep_primes_of_split hq hsplit
      rw [chi12_split hsplit, one_pow]
      set z1 := toRep (p1 ^ k) with hz1_def
      set z2 := toRep (p2 ^ k) with hz2_def
      have hz1_mem : z1 ∈ qRepNormSet (q ^ k) :=
        mem_qRepNormSet.mpr ⟨toRep_isRep (pow_ne_zero _ hp1.ne_zero),
          by rw [qnorm_toRep, qnorm_pow, hgn1]⟩
      have hz2_mem : z2 ∈ qRepNormSet (q ^ k) :=
        mem_qRepNormSet.mpr ⟨toRep_isRep (pow_ne_zero _ hp2.ne_zero),
          by rw [qnorm_toRep, qnorm_pow, hgn2]⟩
      have hz12_ne : z1 ≠ z2 := by
        intro h
        have hv1 : qVal z1 p1 = k := by
          rw [hz1_def, qVal_toRep (pow_ne_zero _ hp1.ne_zero) hp1, qVal_pow hp1.ne_zero hp1,
            qVal_self_of_prime hp1, mul_one]
        have hv2 : qVal z2 p1 = 0 := by
          rw [hz2_def, qVal_toRep (pow_ne_zero _ hp2.ne_zero) hp1, qVal_pow hp2.ne_zero hp1,
            qVal_prime_of_ne hp2_prim hp2 hp1_prim hp1 hne12.symm, mul_zero]
        rw [h] at hv1; omega
      have hsupp : ∀ z ∈ qRepNormSet (q ^ k), z ∉ ({z1, z2} : Finset ZS3) →
          (qLambda z : ℂ) = 0 := by
        intro z hz hnot
        suffices h0 : qLambda z = 0 by rw [h0, Complex.ofReal_zero]
        by_contra hne0
        obtain ⟨p, j, hp_1, hp_2, hj1, hass⟩ := exists_prime_pow_of_qLambda_ne_zero hne0
        have hgnz := (mem_qRepNormSet.mp hz).2
        have hpn_pow : qnorm p ^ j = q ^ k := by
          rw [← qnorm_pow, qnorm_eq_of_associated hass, hgnz]
        have hdp : qnorm p ∣ q ^ k := hpn_pow ▸ dvd_pow_self (qnorm p) (by omega)
        have hgnp : qnorm p = q := qnorm_eq_of_split hq hsplit hp_1 hp_2 hdp
        rw [hgnp] at hpn_pow
        have hjk : j = k := Nat.pow_right_injective hq.two_le hpn_pow
        subst hjk
        have hz_eq : z = toRep (p ^ j) := by
          rw [← toRep_eq_of_isRep (mem_qRepNormSet.mp hz).1, toRep_eq_iff_associated]
          exact hass.symm
        rcases huniq p hp_1 hp_2 hgnp with rfl | rfl
        · exact hnot (by rw [hz_eq]; exact Finset.mem_insert_self _ _)
        · exact hnot (by
            rw [hz_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [← Finset.sum_subset (show ({z1, z2} : Finset ZS3) ⊆ qRepNormSet (q ^ k) by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hz1_mem
          · rw [Finset.mem_singleton.mp h2]; exact hz2_mem) hsupp,
        Finset.sum_pair hz12_ne]
      rw [hz1_def, hz2_def, qLambda_of_associated (toRep_associated _),
        qLambda_prime_pow hp1 hk1, hgn1,
        qLambda_of_associated (toRep_associated _), qLambda_prime_pow hp2 hk1, hgn2]
      ring
    · have hqp : Prime (q : ZS3) := prime_natCast_of_mod_twelve_five_or_seven hq hinert
      rw [chi12_inert hinert]
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm_pos : 1 ≤ m := by omega
        have hpow1 : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
        have hset := qRepNormSet_inert_pow_even hq hinert m
        rw [hpow1, hset, Finset.sum_singleton, qLambda_of_associated (toRep_associated _),
          qLambda_prime_pow hqp hm_pos, qnorm_natCast, Nat.cast_pow, Real.log_pow]
        push_cast; ring
      · have hpow1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [hpow1, qRepNormSet_inert_pow_odd hq hinert, Finset.sum_empty]; ring
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, Complex.ofReal_zero, mul_zero]
    refine Finset.sum_eq_zero fun z hz => ?_
    suffices h0 : qLambda z = 0 by rw [h0, Complex.ofReal_zero]
    by_contra hne0
    obtain ⟨p, j, hp1, hp2, hj1, hass⟩ := exists_prime_pow_of_qLambda_ne_zero hne0
    have hgn : qnorm p ^ j = n := by
      rw [← qnorm_pow, qnorm_eq_of_associated hass, (mem_qRepNormSet.mp hz).2]
    apply hpp
    rw [← hgn]
    obtain ⟨q, e, hq, he, hqe⟩ := qnorm_repPrime_eq_prime_pow hp1 hp2
    rw [hqe, ← pow_mul]
    exact (Nat.prime_iff.mp hq).isPrimePow.pow (Nat.mul_ne_zero (by omega) (by omega))

/-- **Prime ideal theorem for `ZS3`** (all prime ideals, main term `X`):
`|(∑ x ∈ qRepBall X, qLambda x) - X| ≤ C * X / (log X)^B`, proved directly from
`OAI.LargePrimeGaps.siegelWalfisz` applied to the trivial character and to `chi12`. -/
theorem zs3_prime_ideal_theorem (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ x ∈ qRepBall X, qLambda x) - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := OAI.LargePrimeGaps.siegelWalfisz B 1 hB zero_lt_one
  set X₀ : ℕ := max (⌈x₀⌉₊ + 1) (⌈Real.exp 12⌉₊ + 1)
  have hsum_id : ∀ X : ℕ, ((∑ x ∈ qRepBall X, qLambda x : ℝ) : ℂ) =
      OAI.LargePrimeGaps.primeCharacterPrefix (X : ℝ) (1 : DirichletCharacter ℂ 1) +
      OAI.LargePrimeGaps.primeCharacterPrefix (X : ℝ) chi12 := by
    intro X
    rw [Complex.ofReal_sum, sum_qRepBall_eq_sum_norm]
    simp_rw [sum_qRepNormSet_qLambda_eq]
    unfold OAI.LargePrimeGaps.primeCharacterPrefix
    rw [Nat.floor_natCast, ← Finset.sum_add_distrib]
    have hIcc : Finset.Icc 1 X = Finset.Ioc 0 X := by ext n; simp; omega
    rw [hIcc]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [this, map_one]
    rw [h1]; ring
  let Csmall : ℝ :=
    (240 * (X₀ : ℝ) * (Real.log (X₀ : ℝ) + 1) + (X₀ : ℝ)) * (Real.log (X₀ : ℝ) + 1) ^ B
  let C : ℝ := max (2 * M) (Csmall + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * M) (le_max_left _ _)
  refine ⟨C, hC_pos, fun X hX2 => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hbig : X₀ ≤ X
  · have hx0_le : x₀ ≤ (X : ℝ) := by
      have h1 : x₀ ≤ (⌈x₀⌉₊ : ℝ) := Nat.le_ceil x₀
      have h2 : (⌈x₀⌉₊ + 1 : ℕ) ≤ X := le_trans (le_max_left _ _) hbig
      have h2r : ((⌈x₀⌉₊ + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2
      push_cast at h2r; linarith
    have hlog12 : 12 ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp 12 ≤ (⌈Real.exp 12⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp 12⌉₊ + 1 : ℕ) ≤ X := le_trans (le_max_right _ _) hbig
      have h2r : ((⌈Real.exp 12⌉₊ + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2
      push_cast at h2r
      have h3 := Real.log_le_log (Real.exp_pos 12) (by linarith : Real.exp 12 ≤ (X : ℝ))
      rwa [Real.log_exp] at h3
    have h1_prim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
      unfold DirichletCharacter.IsPrimitive
      exact Nat.dvd_one.mp (DirichletCharacter.conductor_dvd_level _)
    have hsw1 := hSW (X : ℝ) hx0_le 1 zero_lt_one
      (by rw [Real.rpow_one]; norm_num; linarith) 1 h1_prim
    have hsw12 := hSW (X : ℝ) hx0_le 12 (by decide)
      (by rw [Real.rpow_one]; norm_num; linarith) chi12 chi12_isPrimitive
    unfold OAI.LargePrimeGaps.primeCharacterError at hsw1 hsw12
    rw [ite_eq_left rfl, Complex.ofReal_natCast] at hsw1
    rw [ite_eq_right chi12_ne_one, sub_zero] at hsw12
    have hdiffC : (((∑ x ∈ qRepBall X, qLambda x) - (X : ℝ) : ℝ) : ℂ) =
        (OAI.LargePrimeGaps.primeCharacterPrefix (X : ℝ) (1 : DirichletCharacter ℂ 1) - (X : ℂ)) +
        OAI.LargePrimeGaps.primeCharacterPrefix (X : ℝ) chi12 := by
      rw [Complex.ofReal_sub, Complex.ofReal_natCast, hsum_id X]; ring
    have hnorm : |(∑ x ∈ qRepBall X, qLambda x) - (X : ℝ)| ≤
        2 * M * (X : ℝ) * (Real.log (X : ℝ)) ^ (-B) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiffC]
      exact (norm_add_le _ _).trans (by linarith only [hsw1, hsw12])
    rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv] at hnorm
    have h2M_le : 2 * M ≤ C := le_max_left _ _
    have hfrac_nn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ B := by positivity
    calc |(∑ x ∈ qRepBall X, qLambda x) - (X : ℝ)|
        ≤ 2 * M * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by linarith
      _ = (2 * M) * ((X : ℝ) / (Real.log (X : ℝ)) ^ B) := by ring
      _ ≤ C * ((X : ℝ) / (Real.log (X : ℝ)) ^ B) := mul_le_mul_of_nonneg_right h2M_le hfrac_nn
      _ = C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
  · push Not at hbig
    have hX_le : (X : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hbig.le
    have hsum_le : ∑ x ∈ qRepBall X, qLambda x ≤ 240 * (X : ℝ) * Real.log (X : ℝ) := by
      calc ∑ x ∈ qRepBall X, qLambda x
          ≤ ∑ _x ∈ qRepBall X, Real.log (X : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hp := (mem_qRepBall.mp hx).1
            have hle := (mem_qRepBall.mp hx).2
            exact (qLambda_le_log_qnorm hp.ne_zero).trans
              (Real.log_le_log (by exact_mod_cast (qnorm_pos_iff x).mpr hp.ne_zero)
                (by exact_mod_cast hle))
        _ = ((qRepBall X).card : ℝ) * Real.log (X : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (240 * (X : ℝ)) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (card_qRepBall_le_linear (by omega)) hlogX_pos.le
        _ = 240 * (X : ℝ) * Real.log (X : ℝ) := by ring
    have hsum_nn : 0 ≤ ∑ x ∈ qRepBall X, qLambda x :=
      Finset.sum_nonneg fun x _ => qLambda_nonneg x
    have habs : |(∑ x ∈ qRepBall X, qLambda x) - (X : ℝ)| ≤
        240 * (X : ℝ) * Real.log (X : ℝ) + (X : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith [mul_pos hXpos hlogX_pos]
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) + 1 := by
      have := Real.log_le_log hXpos hX_le; linarith
    have hpow_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (X₀ : ℝ) + 1) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le hlog_le hB.le
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hX0_ge1 : 1 ≤ X₀ := le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
    have hlogX0_nn : 0 ≤ Real.log (X₀ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hX0_ge1)
    have hCsmall_le : Csmall ≤ C := le_trans (by linarith) (le_max_right _ _)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos B)]
    calc |(∑ x ∈ qRepBall X, qLambda x) - (X : ℝ)| * (Real.log (X : ℝ)) ^ B
        ≤ (240 * (X : ℝ) * Real.log (X : ℝ) + (X : ℝ)) * (Real.log (X₀ : ℝ) + 1) ^ B :=
          mul_le_mul habs hpow_le (Real.rpow_nonneg hlogX_pos.le B) (by positivity)
      _ ≤ (240 * (X₀ : ℝ) * (Real.log (X₀ : ℝ) + 1) + (X₀ : ℝ)) *
            (Real.log (X₀ : ℝ) + 1) ^ B := by
          have h1 : 240 * (X : ℝ) * Real.log (X : ℝ) + (X : ℝ) ≤
              240 * (X₀ : ℝ) * (Real.log (X₀ : ℝ) + 1) + (X₀ : ℝ) := by
            have : 240 * (X : ℝ) * Real.log (X : ℝ) ≤
                240 * (X₀ : ℝ) * (Real.log (X₀ : ℝ) + 1) :=
              mul_le_mul (by linarith) hlog_le hlogX_pos.le (by positivity)
            linarith
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Csmall := rfl
      _ ≤ C * (X : ℝ) := by
          have : Csmall ≤ C := hCsmall_le
          nlinarith [hC_pos, hX_ge1]

/-- The totally positive part of the von Mangoldt sum is at most the full sum. -/
lemma sum_qPrimaryBall_qLambda_le_sum_qRepBall (X : ℕ) :
    ∑ x ∈ qPrimaryBall X, qLambda x ≤ ∑ x ∈ qRepBall X, qLambda x :=
  Finset.sum_le_sum_of_subset_of_nonneg (qPrimaryBall_subset_qRepBall X)
    (fun x _ _ => qLambda_nonneg x)

end

end ZS3Mitsui
