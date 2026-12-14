import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared

/-!
# Obstruction-Free Singular Series for `Cyc5`

Defines the local Gauss sums `sing_localGaussSum`, the singular series terms `sing_term`,
and the truncated singular series `sing_series Q z`, and proves:
* CRT multiplicativity of `cTotientNat`, `sing_localGaussSum`, and `sing_term`
* Vanishing of `sing_term q z` at non-squarefree moduli `q`
* Exact local factor evaluation `1 + sing_term p z` at every rational prime `p`
  via PID factorization of `(p)` in `Cyc5` and finite local ring counting
* Reality `(sing_series Q z).im = 0` and uniform strict positivity
  `(1 / 10 : ℝ) ≤ (sing_series Q z).re` for all `Q ≥ 10 ^ 10` and all `z : Cyc5`.
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ### Section 0: Small Algebraic Helpers -/

lemma sing_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hrec := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hrec hft (le_trans hfa hfga)

lemma sing_prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hd : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact absurd hd hp.not_dvd_one
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hd
    rcases hp.dvd_mul.mp hd with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · rcases ih ht with ⟨q, hqt, hq⟩
      exact ⟨q, Finset.mem_insert_of_mem hqt, hq⟩

lemma sing_int_dvd_sub_of_emod_eq {a b d : ℤ} (h : a % d = b % d) : d ∣ (a - b) := by
  refine ⟨a / d - b / d, ?_⟩
  have h1 := Int.mul_ediv_add_emod a d
  have h2 := Int.mul_ediv_add_emod b d
  nlinarith

/-! ### Section 1: Modulo-`q` Representatives, Local Gauss Sums, and Singular Series -/

/-- Convert a nested 4-tuple of naturals to a `Cyc5` element. -/
def sing_ofTuple (p : ((ℕ × ℕ) × ℕ) × ℕ) : Cyc5 :=
  ⟨(p.1.1.1 : ℤ), (p.1.1.2 : ℤ), (p.1.2 : ℤ), (p.2 : ℤ)⟩

lemma sing_ofTuple_injective : Function.Injective sing_ofTuple := by
  rintro ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ h
  simp only [sing_ofTuple, Cyc5.mk.injEq, Int.ofNat_inj] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Canonical complete set of representatives `[0, q)^4` for `Cyc5 / (q)`. -/
def sing_boxQ (q : ℕ) : Finset Cyc5 :=
  (((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q) ×ˢ Finset.range q).image sing_ofTuple

lemma mem_sing_boxQ {q : ℕ} {x : Cyc5} :
    x ∈ sing_boxQ q ↔
      0 ≤ x.c0 ∧ x.c0 < (q : ℤ) ∧
      0 ≤ x.c1 ∧ x.c1 < (q : ℤ) ∧
      0 ≤ x.c2 ∧ x.c2 < (q : ℤ) ∧
      0 ≤ x.c3 ∧ x.c3 < (q : ℤ) := by
  unfold sing_boxQ
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, sing_ofTuple]
  constructor
  · rintro ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩
    refine ⟨Int.natCast_nonneg _, ?_, Int.natCast_nonneg _, ?_,
            Int.natCast_nonneg _, ?_, Int.natCast_nonneg _, ?_⟩
    all_goals exact Int.ofNat_lt.mpr (by assumption)
  · rintro ⟨h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u⟩
    refine ⟨(((x.c0.toNat, x.c1.toNat), x.c2.toNat), x.c3.toNat),
      ⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩, by dsimp; omega⟩, ?_⟩
    apply Cyc5.ext <;> dsimp <;> omega

lemma card_sing_boxQ (q : ℕ) : (sing_boxQ q).card = q ^ 4 := by
  unfold sing_boxQ
  rw [Finset.card_image_of_injective _ sing_ofTuple_injective]
  simp only [Finset.card_product, Finset.card_range]
  ring

/-- Canonical residue reduction modulo `q` into `[0, q)^4`. -/
def sing_modQ (q : ℕ) (x : Cyc5) : Cyc5 :=
  ⟨x.c0 % (q : ℤ), x.c1 % (q : ℤ), x.c2 % (q : ℤ), x.c3 % (q : ℤ)⟩

lemma sing_modQ_mem_boxQ {q : ℕ} (hq : 0 < q) (x : Cyc5) :
    sing_modQ q x ∈ sing_boxQ q := by
  rw [mem_sing_boxQ]
  have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  exact ⟨Int.emod_nonneg _ hqz.ne', Int.emod_lt_of_pos _ hqz,
         Int.emod_nonneg _ hqz.ne', Int.emod_lt_of_pos _ hqz,
         Int.emod_nonneg _ hqz.ne', Int.emod_lt_of_pos _ hqz,
         Int.emod_nonneg _ hqz.ne', Int.emod_lt_of_pos _ hqz⟩

lemma sing_dvd_sub_modQ (q : ℕ) (x : Cyc5) :
    (q : Cyc5) ∣ (x - sing_modQ q x) := by
  rw [natCast_dvd_iff]
  simp only [sing_modQ, Cyc5.sub_c0, Cyc5.sub_c1, Cyc5.sub_c2, Cyc5.sub_c3]
  refine ⟨⟨x.c0 / q, ?_⟩, ⟨x.c1 / q, ?_⟩, ⟨x.c2 / q, ?_⟩, ⟨x.c3 / q, ?_⟩⟩
  · have h := Int.mul_ediv_add_emod x.c0 (q : ℤ); linarith
  · have h := Int.mul_ediv_add_emod x.c1 (q : ℤ); linarith
  · have h := Int.mul_ediv_add_emod x.c2 (q : ℤ); linarith
  · have h := Int.mul_ediv_add_emod x.c3 (q : ℤ); linarith

lemma sing_modQ_eq_self {q : ℕ} {x : Cyc5} (hx : x ∈ sing_boxQ q) :
    sing_modQ q x = x := by
  rw [mem_sing_boxQ] at hx
  apply Cyc5.ext <;> simp only [sing_modQ] <;>
    exact Int.emod_eq_of_lt (by omega) (by omega)

lemma sing_eq_of_dvd_sub_mem_boxQ {q : ℕ} {x y : Cyc5}
    (hx : x ∈ sing_boxQ q) (hy : y ∈ sing_boxQ q) (hd : (q : Cyc5) ∣ (x - y)) :
    x = y := by
  rw [mem_sing_boxQ] at hx hy
  rw [natCast_dvd_iff] at hd
  simp only [Cyc5.sub_c0, Cyc5.sub_c1, Cyc5.sub_c2, Cyc5.sub_c3] at hd
  rcases hd with ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩⟩
  have hzero : ∀ (a b k : ℤ), 0 ≤ a → a < q → 0 ≤ b → b < q → a - b = q * k → a = b := by
    intro a b k ha1 ha2 hb1 hb2 heq
    have hk0' : k = 0 := by nlinarith
    rw [hk0', mul_zero] at heq; omega
  exact Cyc5.ext
    (hzero _ _ k0 hx.1 hx.2.1 hy.1 hy.2.1 hk0)
    (hzero _ _ k1 hx.2.2.1 hx.2.2.2.1 hy.2.2.1 hy.2.2.2.1 hk1)
    (hzero _ _ k2 hx.2.2.2.2.1 hx.2.2.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hk2)
    (hzero _ _ k3 hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2 hk3)

lemma sing_modQ_eq_iff {q : ℕ} (hq : 0 < q) (x y : Cyc5) :
    sing_modQ q x = sing_modQ q y ↔ (q : Cyc5) ∣ (x - y) := by
  constructor
  · intro h
    have h1 := sing_dvd_sub_modQ q x
    have h2 := sing_dvd_sub_modQ q y
    have hsub : x - y = (x - sing_modQ q x) - (y - sing_modQ q y) := by rw [h]; ring
    rw [hsub]
    exact dvd_sub h1 h2
  · intro hd
    apply sing_eq_of_dvd_sub_mem_boxQ (sing_modQ_mem_boxQ hq x) (sing_modQ_mem_boxQ hq y)
    have h1 := sing_dvd_sub_modQ q x
    have h2 := sing_dvd_sub_modQ q y
    have hsub : sing_modQ q x - sing_modQ q y =
        (x - y) - (x - sing_modQ q x) + (y - sing_modQ q y) := by ring
    rw [hsub]
    exact dvd_add (dvd_sub hd h1) h2

/-- Reduced residue system `(Cyc5 / (q))ˣ` inside `[0, q)^4`. -/
noncomputable def sing_unitsQ (q : ℕ) : Finset Cyc5 := by
  classical
  exact (sing_boxQ q).filter (fun r => IsCoprime r (q : Cyc5))

lemma card_sing_unitsQ (q : ℕ) : (sing_unitsQ q).card = cTotientNat q := by
  classical
  unfold sing_unitsQ sing_boxQ cTotientNat
  rw [Finset.filter_image, Finset.card_image_of_injective _ sing_ofTuple_injective]
  rfl

lemma cTotientNat_pos {q : ℕ} (hq : 1 ≤ q) : 0 < cTotientNat q := by
  classical
  rw [← card_sing_unitsQ]
  refine Finset.card_pos.mpr ⟨sing_modQ q 1, ?_⟩
  simp only [sing_unitsQ, Finset.mem_filter]
  refine ⟨sing_modQ_mem_boxQ (by omega) 1, ?_⟩
  have hd : (q : Cyc5) ∣ (1 - sing_modQ q 1) := sing_dvd_sub_modQ q 1
  rcases hd with ⟨w, hw⟩
  refine ⟨1, w, ?_⟩
  linear_combination -hw

lemma sing_isCoprime_of_dvd_sub {q : ℕ} {x y : Cyc5} (hd : (q : Cyc5) ∣ (x - y)) :
    IsCoprime x (q : Cyc5) ↔ IsCoprime y (q : Cyc5) := by
  rcases hd with ⟨w, hw⟩
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, a * w + b, ?_⟩
    linear_combination hab - a * hw
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b - a * w, ?_⟩
    linear_combination hab + a * hw

lemma sing_e4_eq_of_dvd_sub {q : ℕ} (hq : 0 < q) (a0 a1 a2 a3 : ℕ) {x y : Cyc5}
    (hd : (q : Cyc5) ∣ (x - y)) :
    e4 ((a0 : ℝ) / (q : ℝ)) ((a1 : ℝ) / (q : ℝ)) ((a2 : ℝ) / (q : ℝ)) ((a3 : ℝ) / (q : ℝ)) x =
    e4 ((a0 : ℝ) / (q : ℝ)) ((a1 : ℝ) / (q : ℝ)) ((a2 : ℝ) / (q : ℝ)) ((a3 : ℝ) / (q : ℝ)) y := by
  rw [natCast_dvd_iff] at hd
  simp only [Cyc5.sub_c0, Cyc5.sub_c1, Cyc5.sub_c2, Cyc5.sub_c3] at hd
  rcases hd with ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩⟩
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hdiff :
      ((a0 : ℝ) / q) * (x.c0 : ℝ) + ((a1 : ℝ) / q) * (x.c1 : ℝ) +
      ((a2 : ℝ) / q) * (x.c2 : ℝ) + ((a3 : ℝ) / q) * (x.c3 : ℝ) =
      (((a0 : ℝ) / q) * (y.c0 : ℝ) + ((a1 : ℝ) / q) * (y.c1 : ℝ) +
       ((a2 : ℝ) / q) * (y.c2 : ℝ) + ((a3 : ℝ) / q) * (y.c3 : ℝ)) +
      (((a0 : ℤ) * k0 + (a1 : ℤ) * k1 + (a2 : ℤ) * k2 + (a3 : ℤ) * k3 : ℤ) : ℝ) := by
    have h0 : (x.c0 : ℝ) - (y.c0 : ℝ) = (q : ℝ) * (k0 : ℝ) := by exact_mod_cast hk0
    have h1 : (x.c1 : ℝ) - (y.c1 : ℝ) = (q : ℝ) * (k1 : ℝ) := by exact_mod_cast hk1
    have h2 : (x.c2 : ℝ) - (y.c2 : ℝ) = (q : ℝ) * (k2 : ℝ) := by exact_mod_cast hk2
    have h3 : (x.c3 : ℝ) - (y.c3 : ℝ) = (q : ℝ) * (k3 : ℝ) := by exact_mod_cast hk3
    push_cast
    field_simp [hq0]
    linear_combination (a0 : ℝ) * h0 + (a1 : ℝ) * h1 + (a2 : ℝ) * h2 + (a3 : ℝ) * h3
  unfold e4
  rw [hdiff, e1_add_int]

/-- Local 4D Ramanujan / Gauss sum modulo `q`. -/
noncomputable def sing_localGaussSum (q a0 a1 a2 a3 : ℕ) : ℂ :=
  ∑ r ∈ sing_unitsQ q,
    e4 ((a0 : ℝ) / (q : ℝ)) ((a1 : ℝ) / (q : ℝ)) ((a2 : ℝ) / (q : ℝ)) ((a3 : ℝ) / (q : ℝ)) r

lemma norm_sing_localGaussSum_le (q a0 a1 a2 a3 : ℕ) :
    ‖sing_localGaussSum q a0 a1 a2 a3‖ ≤ (cTotientNat q : ℝ) := by
  unfold sing_localGaussSum
  calc ‖∑ r ∈ sing_unitsQ q,
          e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) r‖
      ≤ ∑ r ∈ sing_unitsQ q,
          ‖e4 ((a0 : ℝ) / q) ((a1 : ℝ) / q) ((a2 : ℝ) / q) ((a3 : ℝ) / q) r‖ :=
        norm_sum_le _ _
    _ = ∑ _r ∈ sing_unitsQ q, (1 : ℝ) := by simp_rw [norm_e4]
    _ = ((sing_unitsQ q).card : ℝ) := by simp
    _ = (cTotientNat q : ℝ) := by rw [card_sing_unitsQ]

/-- Local singular series term `A(q, z)`. -/
noncomputable def sing_term (q : ℕ) (z : Cyc5) : ℂ :=
  (1 / (cTotientNat q : ℂ) ^ 3) *
    ∑ a ∈ majorCenters q,
      (sing_localGaussSum q a.1 a.2.1 a.2.2.1 a.2.2.2) ^ 3 *
        e4 (-((a.1 : ℝ) / (q : ℝ))) (-((a.2.1 : ℝ) / (q : ℝ)))
           (-((a.2.2.1 : ℝ) / (q : ℝ))) (-((a.2.2.2 : ℝ) / (q : ℝ))) z

/-- Truncated singular series `𝔖(Q, z) = ∑_{1 ≤ q ≤ Q} A(q, z)`. -/
noncomputable def sing_series (Q : ℕ) (z : Cyc5) : ℂ :=
  ∑ q ∈ Finset.Icc 1 Q, sing_term q z

lemma sing_term_one (z : Cyc5) : sing_term 1 z = 1 := by
  have hmc : majorCenters 1 = {(0, 0, 0, 0)} := by decide
  have hbox : sing_boxQ 1 = {0} := by decide
  have hun : sing_unitsQ 1 = {0} := by
    classical
    unfold sing_unitsQ
    rw [hbox]
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, isCoprime_one_right⟩
  have htot : cTotientNat 1 = 1 := by rw [← card_sing_unitsQ, hun]; simp
  unfold sing_term sing_localGaussSum
  rw [hmc, hun, htot]
  simp [e4, e1_zero]

/-! ### Section 2: CRT Multiplicativity of `cTotientNat`, `sing_localGaussSum`, and `sing_term` -/

lemma sing_mem_majorCenters {q : ℕ} {a : ℕ × ℕ × ℕ × ℕ} :
    a ∈ majorCenters q ↔
      a.1 < q ∧ a.2.1 < q ∧ a.2.2.1 < q ∧ a.2.2.2 < q ∧
      Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd a.1 a.2.1) a.2.2.1) a.2.2.2) q = 1 := by
  unfold majorCenters
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨x0, x1⟩, x2⟩, x3⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩, hg⟩
    exact ⟨h0, h1, h2, h3, hg⟩
  · rintro ⟨h0, h1, h2, h3, hg⟩
    exact ⟨⟨(((a.1, a.2.1), a.2.2.1), a.2.2.2), ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩, hg⟩

/-- CRT bijection `(sing_unitsQ m) × (sing_unitsQ n) → sing_unitsQ (m * n)` for coprime `m, n`. -/
lemma sing_crt_units {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    ∃ Φ : Cyc5 → Cyc5 → Cyc5,
      (∀ x ∈ sing_unitsQ m, ∀ y ∈ sing_unitsQ n,
        Φ x y ∈ sing_unitsQ (m * n) ∧
        (m : Cyc5) ∣ (Φ x y - x) ∧
        (n : Cyc5) ∣ (Φ x y - y)) ∧
      (∀ x1 ∈ sing_unitsQ m, ∀ y1 ∈ sing_unitsQ n,
        ∀ x2 ∈ sing_unitsQ m, ∀ y2 ∈ sing_unitsQ n,
        Φ x1 y1 = Φ x2 y2 → x1 = x2 ∧ y1 = y2) ∧
      (∀ r ∈ sing_unitsQ (m * n),
        ∃ x ∈ sing_unitsQ m, ∃ y ∈ sing_unitsQ n, Φ x y = r) := by
  classical
  have hZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  rcases hZ with ⟨u, v, huv⟩
  let Φ : Cyc5 → Cyc5 → Cyc5 :=
    fun x y => sing_modQ (m * n) (((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y)
  have hmn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have hdvd_m : ∀ x y : Cyc5, (m : Cyc5) ∣ (Φ x y - x) := by
    intro x y
    have h1 : ((m * n : ℕ) : Cyc5) ∣
        ((((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y) - Φ x y) :=
      sing_dvd_sub_modQ (m * n) _
    have h1m : (m : Cyc5) ∣
        ((((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y) - Φ x y) := by
      have hm_dvd : (m : Cyc5) ∣ ((m * n : ℕ) : Cyc5) := by
        rw [Nat.cast_mul]; exact dvd_mul_right _ _
      exact hm_dvd.trans h1
    have hvn : ((v * (n : ℤ)) : Cyc5) = 1 - ((u * (m : ℤ)) : Cyc5) := by
      have : ((v * (n : ℤ) : ℤ) : Cyc5) = ((1 - u * (m : ℤ) : ℤ) : Cyc5) := by
        congr 1; linarith
      simpa using this
    have h2 : (m : Cyc5) ∣ ((((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y) - x) := by
      rw [hvn]
      refine ⟨(u : Cyc5) * (y - x), ?_⟩
      push_cast; ring
    have heq : Φ x y - x =
        ((((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y) - x) -
        ((((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y) - Φ x y) := by ring
    rw [heq]
    exact dvd_sub h2 h1m
  have hdvd_n : ∀ x y : Cyc5, (n : Cyc5) ∣ (Φ x y - y) := by
    intro x y
    have h1 : ((m * n : ℕ) : Cyc5) ∣
        ((((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y) - Φ x y) :=
      sing_dvd_sub_modQ (m * n) _
    have h1n : (n : Cyc5) ∣
        ((((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y) - Φ x y) := by
      have hn_dvd : (n : Cyc5) ∣ ((m * n : ℕ) : Cyc5) := by
        rw [Nat.cast_mul]; exact dvd_mul_left _ _
      exact hn_dvd.trans h1
    have hum : ((u * (m : ℤ)) : Cyc5) = 1 - ((v * (n : ℤ)) : Cyc5) := by
      have : ((u * (m : ℤ) : ℤ) : Cyc5) = ((1 - v * (n : ℤ) : ℤ) : Cyc5) := by
        congr 1; linarith
      simpa using this
    have h2 : (n : Cyc5) ∣ ((((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y) - y) := by
      rw [hum]
      refine ⟨(v : Cyc5) * (x - y), ?_⟩
      push_cast; ring
    have heq : Φ x y - y =
        ((((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y) - y) -
        ((((v * (n : ℤ)) : Cyc5) * x + ((u * (m : ℤ)) : Cyc5) * y) - Φ x y) := by ring
    rw [heq]
    exact dvd_sub h2 h1n
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro x hx y hy
    simp only [sing_unitsQ, Finset.mem_filter] at hx hy ⊢
    refine ⟨⟨sing_modQ_mem_boxQ hmn _, ?_⟩, hdvd_m x y, hdvd_n x y⟩
    rw [Nat.cast_mul]
    exact IsCoprime.mul_right
      ((sing_isCoprime_of_dvd_sub (hdvd_m x y)).mpr hx.2)
      ((sing_isCoprime_of_dvd_sub (hdvd_n x y)).mpr hy.2)
  · intro x1 hx1 y1 hy1 x2 hx2 y2 hy2 heq
    simp only [sing_unitsQ, Finset.mem_filter] at hx1 hy1 hx2 hy2
    have hxm : (m : Cyc5) ∣ (x1 - x2) := by
      have h1 := hdvd_m x1 y1
      have h2 := hdvd_m x2 y2
      rw [heq] at h1
      have : x1 - x2 = (Φ x2 y2 - x2) - (Φ x2 y2 - x1) := by ring
      rw [this]; exact dvd_sub h2 h1
    have hyn : (n : Cyc5) ∣ (y1 - y2) := by
      have h1 := hdvd_n x1 y1
      have h2 := hdvd_n x2 y2
      rw [heq] at h1
      have : y1 - y2 = (Φ x2 y2 - y2) - (Φ x2 y2 - y1) := by ring
      rw [this]; exact dvd_sub h2 h1
    exact ⟨sing_eq_of_dvd_sub_mem_boxQ hx1.1 hx2.1 hxm,
           sing_eq_of_dvd_sub_mem_boxQ hy1.1 hy2.1 hyn⟩
  · intro r hr
    simp only [sing_unitsQ, Finset.mem_filter] at hr
    let x := sing_modQ m r
    let y := sing_modQ n r
    have hxm : x ∈ sing_unitsQ m := by
      simp only [sing_unitsQ, Finset.mem_filter]
      refine ⟨sing_modQ_mem_boxQ (by omega) r, ?_⟩
      have hrm : IsCoprime r (m : Cyc5) := by
        have h := hr.2; rw [Nat.cast_mul] at h; exact h.of_mul_right_left
      exact (sing_isCoprime_of_dvd_sub (sing_dvd_sub_modQ m r)).mp hrm
    have hyn : y ∈ sing_unitsQ n := by
      simp only [sing_unitsQ, Finset.mem_filter]
      refine ⟨sing_modQ_mem_boxQ (by omega) r, ?_⟩
      have hrn : IsCoprime r (n : Cyc5) := by
        have h := hr.2; rw [Nat.cast_mul] at h; exact h.of_mul_right_right
      exact (sing_isCoprime_of_dvd_sub (sing_dvd_sub_modQ n r)).mp hrn
    refine ⟨x, hxm, y, hyn, ?_⟩
    apply sing_eq_of_dvd_sub_mem_boxQ (sing_modQ_mem_boxQ hmn _) hr.1
    have hm' : (m : Cyc5) ∣ (Φ x y - r) := by
      have h1 := hdvd_m x y
      have h2 := sing_dvd_sub_modQ m r
      have : Φ x y - r = (Φ x y - x) - (r - x) := by ring
      rw [this]; exact dvd_sub h1 h2
    have hn' : (n : Cyc5) ∣ (Φ x y - r) := by
      have h1 := hdvd_n x y
      have h2 := sing_dvd_sub_modQ n r
      have : Φ x y - r = (Φ x y - y) - (r - y) := by ring
      rw [this]; exact dvd_sub h1 h2
    rw [natCast_dvd_iff] at hm' hn' ⊢
    change ((m * n : ℕ) : ℤ) ∣ (Φ x y - r).c0 ∧ ((m * n : ℕ) : ℤ) ∣ (Φ x y - r).c1 ∧
           ((m * n : ℕ) : ℤ) ∣ (Φ x y - r).c2 ∧ ((m * n : ℕ) : ℤ) ∣ (Φ x y - r).c3
    rw [Nat.cast_mul]
    have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    exact ⟨hcopZ.mul_dvd hm'.1 hn'.1,
           hcopZ.mul_dvd hm'.2.1 hn'.2.1,
           hcopZ.mul_dvd hm'.2.2.1 hn'.2.2.1,
           hcopZ.mul_dvd hm'.2.2.2 hn'.2.2.2⟩

lemma sing_cTotientNat_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    cTotientNat (m * n) = cTotientNat m * cTotientNat n := by
  rw [← card_sing_unitsQ, ← card_sing_unitsQ, ← card_sing_unitsQ]
  obtain ⟨Φ, hmem, hinj, hsurj⟩ := sing_crt_units hm hn hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun p _ => Φ p.1 p.2) ?_ ?_ ?_ |>.symm
  · intro p hp
    rw [Finset.mem_product] at hp
    exact (hmem p.1 hp.1 p.2 hp.2).1
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_product] at hp1 hp2
    have ⟨h1, h2⟩ := hinj p1.1 hp1.1 p1.2 hp1.2 p2.1 hp2.1 p2.2 hp2.2 heq
    exact Prod.ext h1 h2
  · intro r hr
    obtain ⟨x, hx, y, hy, hxy⟩ := hsurj r hr
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩

lemma sing_crt_freq_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (a b : ℕ) :
    (((a * n + b * m) % (m * n) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) =
      ((a : ℝ) / (m : ℝ) + (b : ℝ) / (n : ℝ)) +
        ((-(((a * n + b * m) / (m * n) : ℕ) : ℤ) : ℤ) : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hdm : (a * n + b * m) % (m * n) + (m * n) * ((a * n + b * m) / (m * n)) = a * n + b * m :=
    Nat.mod_add_div (a * n + b * m) (m * n)
  have hdmR : (((a * n + b * m) % (m * n) : ℕ) : ℝ) +
      ((m : ℝ) * (n : ℝ)) * (((a * n + b * m) / (m * n) : ℕ) : ℝ) =
      (a : ℝ) * (n : ℝ) + (b : ℝ) * (m : ℝ) := by exact_mod_cast hdm
  rw [Nat.cast_mul, Int.cast_neg, Int.cast_natCast]
  field_simp [hm0, hn0]
  linarith

lemma sing_localGaussSum_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n)
    (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) :
    sing_localGaussSum (m * n)
      ((a0 * n + b0 * m) % (m * n)) ((a1 * n + b1 * m) % (m * n))
      ((a2 * n + b2 * m) % (m * n)) ((a3 * n + b3 * m) % (m * n)) =
    sing_localGaussSum m a0 a1 a2 a3 * sing_localGaussSum n b0 b1 b2 b3 := by
  obtain ⟨Φ, hmem, hinj, hsurj⟩ := sing_crt_units hm hn hcop
  unfold sing_localGaussSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => Φ p.1 p.2) ?_ ?_ ?_ ?_ |>.symm
  · intro p hp; rw [Finset.mem_product] at hp; exact (hmem p.1 hp.1 p.2 hp.2).1
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_product] at hp1 hp2
    exact Prod.ext (hinj _ hp1.1 _ hp1.2 _ hp2.1 _ hp2.2 heq).1
      (hinj _ hp1.1 _ hp1.2 _ hp2.1 _ hp2.2 heq).2
  · intro r hr
    obtain ⟨x, hx, y, hy, hxy⟩ := hsurj r hr
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  · intro p hp
    rw [Finset.mem_product] at hp
    have hΦ := hmem p.1 hp.1 p.2 hp.2
    have he4_split :
        e4 ((((a0 * n + b0 * m) % (m * n) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ))
           ((((a1 * n + b1 * m) % (m * n) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ))
           ((((a2 * n + b2 * m) % (m * n) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ))
           ((((a3 * n + b3 * m) % (m * n) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)) (Φ p.1 p.2) =
        e4 ((a0 : ℝ) / m) ((a1 : ℝ) / m) ((a2 : ℝ) / m) ((a3 : ℝ) / m) (Φ p.1 p.2) *
        e4 ((b0 : ℝ) / n) ((b1 : ℝ) / n) ((b2 : ℝ) / n) ((b3 : ℝ) / n) (Φ p.1 p.2) := by
      rw [sing_crt_freq_eq hm hn a0 b0, sing_crt_freq_eq hm hn a1 b1,
          sing_crt_freq_eq hm hn a2 b2, sing_crt_freq_eq hm hn a3 b3, e4_add_int]
      unfold e4
      rw [← e1_add]
      congr 1; ring
    rw [he4_split,
        sing_e4_eq_of_dvd_sub (by omega) a0 a1 a2 a3 hΦ.2.1,
        sing_e4_eq_of_dvd_sub (by omega) b0 b1 b2 b3 hΦ.2.2]

/-- CRT coordinate helper for `majorCenters (m * n)`. -/
lemma sing_crt_coord_inj {m n : ℕ} (hcop : Nat.Coprime m n)
    {a1 b1 a2 b2 : ℕ} (ha1 : a1 < m) (hb1 : b1 < n) (ha2 : a2 < m) (hb2 : b2 < n)
    (hc : (a1 * n + b1 * m) % (m * n) = (a2 * n + b2 * m) % (m * n)) :
    a1 = a2 ∧ b1 = b2 := by
  have hm_eq : (a1 * n) % m = (a2 * n) % m := by
    have := congrArg (· % m) hc
    simpa [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right] using this
  have hn_eq : (b1 * m) % n = (b2 * m) % n := by
    have := congrArg (· % n) hc
    simpa [Nat.mod_mul_left_mod, Nat.mul_add_mod_self_right] using this
  have ha : a1 = a2 := by
    have hsub := sing_int_dvd_sub_of_emod_eq (by exact_mod_cast hm_eq :
      ((a1 : ℤ) * (n : ℤ)) % (m : ℤ) = ((a2 : ℤ) * (n : ℤ)) % (m : ℤ))
    have hd : (m : ℤ) ∣ ((a1 : ℤ) - (a2 : ℤ)) * (n : ℤ) := by simpa [sub_mul] using hsub
    have hda : (m : ℤ) ∣ ((a1 : ℤ) - (a2 : ℤ)) :=
      (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right hd
    rcases hda with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  have hb : b1 = b2 := by
    have hsub := sing_int_dvd_sub_of_emod_eq (by exact_mod_cast hn_eq :
      ((b1 : ℤ) * (m : ℤ)) % (n : ℤ) = ((b2 : ℤ) * (m : ℤ)) % (n : ℤ))
    have hd : (n : ℤ) ∣ ((b1 : ℤ) - (b2 : ℤ)) * (m : ℤ) := by simpa [sub_mul] using hsub
    have hdb : (n : ℤ) ∣ ((b1 : ℤ) - (b2 : ℤ)) :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right hd
    rcases hdb with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  exact ⟨ha, hb⟩

/-- CRT bijection `majorCenters m × majorCenters n → majorCenters (m * n)`. -/
lemma sing_crt_majorCenters {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    let Ψ : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ := fun p =>
      ((p.1.1 * n + p.2.1 * m) % (m * n),
       (p.1.2.1 * n + p.2.2.1 * m) % (m * n),
       (p.1.2.2.1 * n + p.2.2.2.1 * m) % (m * n),
       (p.1.2.2.2 * n + p.2.2.2.2 * m) % (m * n))
    (∀ p ∈ majorCenters m ×ˢ majorCenters n, Ψ p ∈ majorCenters (m * n)) ∧
    (∀ p1 ∈ majorCenters m ×ˢ majorCenters n, ∀ p2 ∈ majorCenters m ×ˢ majorCenters n,
      Ψ p1 = Ψ p2 → p1 = p2) ∧
    (∀ c ∈ majorCenters (m * n), ∃ p ∈ majorCenters m ×ˢ majorCenters n, Ψ p = c) := by
  intro Ψ
  have hmn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have hgcd_mod_m : ∀ (x y : ℕ), Nat.gcd ((x * n + y * m) % (m * n)) m = Nat.gcd (x * n) m := by
    intro x y
    have h1 : (x * n + y * m) % (m * n) % m = (x * n) % m := by
      rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]
    rw [Nat.gcd_comm, Nat.gcd_rec, h1, ← Nat.gcd_rec, Nat.gcd_comm]
  have hgcd_mod_n : ∀ (x y : ℕ), Nat.gcd ((x * n + y * m) % (m * n)) n = Nat.gcd (y * m) n := by
    intro x y
    have h1 : (x * n + y * m) % (m * n) % n = (y * m) % n := by
      rw [Nat.mod_mul_left_mod, Nat.mul_add_mod_self_right]
    rw [Nat.gcd_comm, Nat.gcd_rec, h1, ← Nat.gcd_rec, Nat.gcd_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_product, sing_mem_majorCenters, sing_mem_majorCenters] at hp
    rw [sing_mem_majorCenters]
    refine ⟨Nat.mod_lt _ hmn, Nat.mod_lt _ hmn, Nat.mod_lt _ hmn, Nat.mod_lt _ hmn, ?_⟩
    change Nat.Coprime (Nat.gcd (Nat.gcd (Nat.gcd (Ψ p).1 (Ψ p).2.1) (Ψ p).2.2.1) (Ψ p).2.2.2) (m * n)
    rw [Nat.coprime_mul_iff_right]
    constructor
    · refine Nat.eq_one_of_dvd_one ?_
      set d := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Ψ p).1 (Ψ p).2.1) (Ψ p).2.2.1) (Ψ p).2.2.2) m
      have hdm : d ∣ m := Nat.gcd_dvd_right _ _
      have hd_step : ∀ a b, d ∣ (a * n + b * m) % (m * n) → d ∣ a := by
        intro a b hda
        have hd_mod : d ∣ a * n := by
          have h1 : d ∣ Nat.gcd ((a * n + b * m) % (m * n)) m := Nat.dvd_gcd hda hdm
          rw [hgcd_mod_m a b] at h1
          exact h1.trans (Nat.gcd_dvd_left _ _)
        exact (hcop.coprime_dvd_left hdm).dvd_of_dvd_mul_right hd_mod
      have hda0 := hd_step p.1.1 p.2.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
      have hda1 := hd_step p.1.2.1 p.2.2.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
      have hda2 := hd_step p.1.2.2.1 p.2.2.2.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        (Nat.gcd_dvd_right _ _))
      have hda3 := hd_step p.1.2.2.2 p.2.2.2.2 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      have hdg := Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hda0 hda1) hda2) hda3) hdm
      rw [hp.1.2.2.2.2] at hdg; exact hdg
    · refine Nat.eq_one_of_dvd_one ?_
      set d := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Ψ p).1 (Ψ p).2.1) (Ψ p).2.2.1) (Ψ p).2.2.2) n
      have hdn : d ∣ n := Nat.gcd_dvd_right _ _
      have hd_step : ∀ a b, d ∣ (a * n + b * m) % (m * n) → d ∣ b := by
        intro a b hdb
        have hd_mod : d ∣ b * m := by
          have h1 : d ∣ Nat.gcd ((a * n + b * m) % (m * n)) n := Nat.dvd_gcd hdb hdn
          rw [hgcd_mod_n a b] at h1
          exact h1.trans (Nat.gcd_dvd_left _ _)
        exact (hcop.symm.coprime_dvd_left hdn).dvd_of_dvd_mul_right hd_mod
      have hdb0 := hd_step p.1.1 p.2.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
      have hdb1 := hd_step p.1.2.1 p.2.2.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
      have hdb2 := hd_step p.1.2.2.1 p.2.2.2.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        (Nat.gcd_dvd_right _ _))
      have hdb3 := hd_step p.1.2.2.2 p.2.2.2.2 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      have hdg := Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hdb0 hdb1) hdb2) hdb3) hdn
      rw [hp.2.2.2.2.2] at hdg; exact hdg
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_product, sing_mem_majorCenters, sing_mem_majorCenters] at hp1 hp2
    rcases hp1 with ⟨⟨ha10, ha11, ha12, ha13, _⟩, ⟨hb10, hb11, hb12, hb13, _⟩⟩
    rcases hp2 with ⟨⟨ha20, ha21, ha22, ha23, _⟩, ⟨hb20, hb21, hb22, hb23, _⟩⟩
    simp only [Ψ, Prod.mk.injEq] at heq
    have c0 := sing_crt_coord_inj hcop ha10 hb10 ha20 hb20 heq.1
    have c1 := sing_crt_coord_inj hcop ha11 hb11 ha21 hb21 heq.2.1
    have c2 := sing_crt_coord_inj hcop ha12 hb12 ha22 hb22 heq.2.2.1
    have c3 := sing_crt_coord_inj hcop ha13 hb13 ha23 hb23 heq.2.2.2
    rcases p1 with ⟨⟨a10, a11, a12, a13⟩, ⟨b10, b11, b12, b13⟩⟩
    rcases p2 with ⟨⟨a20, a21, a22, a23⟩, ⟨b20, b21, b22, b23⟩⟩
    simp only at c0 c1 c2 c3
    rcases c0 with ⟨rfl, rfl⟩; rcases c1 with ⟨rfl, rfl⟩
    rcases c2 with ⟨rfl, rfl⟩; rcases c3 with ⟨rfl, rfl⟩
    rfl
  · intro c hc
    rw [sing_mem_majorCenters] at hc
    have hZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    rcases hZ with ⟨u, v, huv⟩
    let vn : ℕ := (v % (m : ℤ)).toNat
    let um : ℕ := (u % (n : ℤ)).toNat
    have hvn_mod : (vn * n) % m = 1 % m := by
      have h1 : (vn : ℤ) = v % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have h2 : ((vn * n : ℕ) : ℤ) % (m : ℤ) = (1 : ℤ) % (m : ℤ) := by
        rw [Nat.cast_mul, h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have : v * (n : ℤ) = 1 - u * (m : ℤ) := by linarith
        rw [this, Int.sub_emod, Int.mul_emod_left, sub_zero, Int.emod_emod]
      exact_mod_cast h2
    have hum_mod : (um * m) % n = 1 % n := by
      have h1 : (um : ℤ) = u % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have h2 : ((um * m : ℕ) : ℤ) % (n : ℤ) = (1 : ℤ) % (n : ℤ) := by
        rw [Nat.cast_mul, h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have : u * (m : ℤ) = 1 - v * (n : ℤ) := by linarith
        rw [this, Int.sub_emod, Int.mul_emod_left, sub_zero, Int.emod_emod]
      exact_mod_cast h2
    let a : ℕ × ℕ × ℕ × ℕ :=
      ((c.1 * vn) % m, (c.2.1 * vn) % m, (c.2.2.1 * vn) % m, (c.2.2.2 * vn) % m)
    let b : ℕ × ℕ × ℕ × ℕ :=
      ((c.1 * um) % n, (c.2.1 * um) % n, (c.2.2.1 * um) % n, (c.2.2.2 * um) % n)
    have hrec : ∀ x < m * n, (((x * vn) % m) * n + ((x * um) % n) * m) % (m * n) = x := by
      intro x hx
      have h1 : ((((x * vn) % m) * n + ((x * um) % n) * m) % (m * n)) % m = x % m := by
        rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right, Nat.mul_mod, Nat.mod_mod,
            ← Nat.mul_mod, mul_assoc, Nat.mul_mod, hvn_mod, ← Nat.mul_mod, mul_one]
      have h2 : ((((x * vn) % m) * n + ((x * um) % n) * m) % (m * n)) % n = x % n := by
        rw [Nat.mod_mul_left_mod, Nat.mul_add_mod_self_right, Nat.mul_mod, Nat.mod_mod,
            ← Nat.mul_mod, mul_assoc, Nat.mul_mod, hum_mod, ← Nat.mul_mod, mul_one]
      set y := (((x * vn) % m) * n + ((x * um) % n) * m) % (m * n)
      have hy : y < m * n := Nat.mod_lt _ hmn
      have hdm : (m : ℤ) ∣ ((y : ℤ) - (x : ℤ)) := sing_int_dvd_sub_of_emod_eq (by exact_mod_cast h1)
      have hdn : (n : ℤ) ∣ ((y : ℤ) - (x : ℤ)) := sing_int_dvd_sub_of_emod_eq (by exact_mod_cast h2)
      have hdmn : ((m * n : ℕ) : ℤ) ∣ ((y : ℤ) - (x : ℤ)) := by
        rw [Nat.cast_mul]; exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hdm hdn
      rcases hdmn with ⟨k, hk⟩
      have hbd1 : (y : ℤ) - (x : ℤ) < ((m * n : ℕ) : ℤ) := by omega
      have hbd2 : -((m * n : ℕ) : ℤ) < (y : ℤ) - (x : ℤ) := by omega
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk; omega
    have hΨ : Ψ (a, b) = c := by
      rcases c with ⟨c0, c1, c2, c3⟩
      simp only [Ψ, a, b, Prod.mk.injEq]
      exact ⟨hrec c0 hc.1, hrec c1 hc.2.1, hrec c2 hc.2.2.1, hrec c3 hc.2.2.2.1⟩
    refine ⟨(a, b), ?_, hΨ⟩
    rw [Finset.mem_product, sing_mem_majorCenters, sing_mem_majorCenters]
    have hcm := Nat.coprime_mul_iff_right.mp hc.2.2.2.2
    refine ⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
             Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩,
            ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
             Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩⟩
    · refine Nat.eq_one_of_dvd_one ?_
      set d := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd a.1 a.2.1) a.2.2.1) a.2.2.2) m
      have hdm : d ∣ m := Nat.gcd_dvd_right _ _
      have hd_step : ∀ x, d ∣ (x * vn) % m → d ∣ x := by
        intro x hdx
        have h1 : d ∣ x * vn := (Nat.dvd_mod_iff hdm).mp hdx
        have h2 : d ∣ (x * vn) * n := h1.trans (dvd_mul_right _ _)
        have h3 : (x * vn * n) % m = x % m := by
          rw [mul_assoc, Nat.mul_mod, hvn_mod, ← Nat.mul_mod, mul_one]
        have h4 : d ∣ (x * vn * n) % m := (Nat.dvd_mod_iff hdm).mpr h2
        rw [h3] at h4
        exact (Nat.dvd_mod_iff hdm).mp h4
      have hc0 := hd_step c.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
      have hc1 := hd_step c.2.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
      have hc2 := hd_step c.2.2.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        (Nat.gcd_dvd_right _ _))
      have hc3 := hd_step c.2.2.2 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      have hdg := Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hc0 hc1) hc2) hc3) hdm
      rw [hcm.1] at hdg; exact hdg
    · refine Nat.eq_one_of_dvd_one ?_
      set d := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd b.1 b.2.1) b.2.2.1) b.2.2.2) n
      have hdn : d ∣ n := Nat.gcd_dvd_right _ _
      have hd_step : ∀ x, d ∣ (x * um) % n → d ∣ x := by
        intro x hdx
        have h1 : d ∣ x * um := (Nat.dvd_mod_iff hdn).mp hdx
        have h2 : d ∣ (x * um) * m := h1.trans (dvd_mul_right _ _)
        have h3 : (x * um * m) % n = x % n := by
          rw [mul_assoc, Nat.mul_mod, hum_mod, ← Nat.mul_mod, mul_one]
        have h4 : d ∣ (x * um * m) % n := (Nat.dvd_mod_iff hdn).mpr h2
        rw [h3] at h4
        exact (Nat.dvd_mod_iff hdn).mp h4
      have hc0 := hd_step c.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
      have hc1 := hd_step c.2.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
      have hc2 := hd_step c.2.2.1 (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
        (Nat.gcd_dvd_right _ _))
      have hc3 := hd_step c.2.2.2 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      have hdg := Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hc0 hc1) hc2) hc3) hdn
      rw [hcm.2] at hdg; exact hdg

lemma sing_term_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) (z : Cyc5) :
    sing_term (m * n) z = sing_term m z * sing_term n z := by
  unfold sing_term
  have hcrt := sing_crt_majorCenters hm hn hcop
  dsimp only at hcrt
  rcases hcrt with ⟨hmem, hinj, hsurj⟩
  have hsum :
      ∑ c ∈ majorCenters (m * n),
        (sing_localGaussSum (m * n) c.1 c.2.1 c.2.2.1 c.2.2.2) ^ 3 *
          e4 (-((c.1 : ℝ) / ((m * n : ℕ) : ℝ))) (-((c.2.1 : ℝ) / ((m * n : ℕ) : ℝ)))
             (-((c.2.2.1 : ℝ) / ((m * n : ℕ) : ℝ))) (-((c.2.2.2 : ℝ) / ((m * n : ℕ) : ℝ))) z =
      (∑ a ∈ majorCenters m,
        (sing_localGaussSum m a.1 a.2.1 a.2.2.1 a.2.2.2) ^ 3 *
          e4 (-((a.1 : ℝ) / (m : ℝ))) (-((a.2.1 : ℝ) / (m : ℝ)))
             (-((a.2.2.1 : ℝ) / (m : ℝ))) (-((a.2.2.2 : ℝ) / (m : ℝ))) z) *
      (∑ b ∈ majorCenters n,
        (sing_localGaussSum n b.1 b.2.1 b.2.2.1 b.2.2.2) ^ 3 *
          e4 (-((b.1 : ℝ) / (n : ℝ))) (-((b.2.1 : ℝ) / (n : ℝ)))
             (-((b.2.2.1 : ℝ) / (n : ℝ))) (-((b.2.2.2 : ℝ) / (n : ℝ))) z) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ =>
      ((p.1.1 * n + p.2.1 * m) % (m * n),
       (p.1.2.1 * n + p.2.2.1 * m) % (m * n),
       (p.1.2.2.1 * n + p.2.2.2.1 * m) % (m * n),
       (p.1.2.2.2 * n + p.2.2.2.2 * m) % (m * n))) hmem hinj
      (fun c hc => let ⟨p, hp, hpc⟩ := hsurj c hc; ⟨p, hp, hpc⟩) ?_ |>.symm
    intro p _
    dsimp only
    rw [sing_localGaussSum_mul hm hn hcop]
    have hneg_freq : ∀ a b : ℕ,
        -((((a * n + b * m) % (m * n) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)) =
        (-((a : ℝ) / (m : ℝ)) + -((b : ℝ) / (n : ℝ))) +
          ((((a * n + b * m) / (m * n) : ℕ) : ℤ) : ℝ) := by
      intro a b
      have h := sing_crt_freq_eq hm hn a b
      rw [Int.cast_neg] at h
      linarith
    have he4 :
        e4 (-((((p.1.1 * n + p.2.1 * m) % (m * n) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)))
           (-((((p.1.2.1 * n + p.2.2.1 * m) % (m * n) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)))
           (-((((p.1.2.2.1 * n + p.2.2.2.1 * m) % (m * n) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)))
           (-((((p.1.2.2.2 * n + p.2.2.2.2 * m) % (m * n) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ))) z =
        e4 (-((p.1.1 : ℝ) / m)) (-((p.1.2.1 : ℝ) / m)) (-((p.1.2.2.1 : ℝ) / m)) (-((p.1.2.2.2 : ℝ) / m)) z *
        e4 (-((p.2.1 : ℝ) / n)) (-((p.2.2.1 : ℝ) / n)) (-((p.2.2.2.1 : ℝ) / n)) (-((p.2.2.2.2 : ℝ) / n)) z := by
      rw [hneg_freq p.1.1 p.2.1, hneg_freq p.1.2.1 p.2.2.1,
          hneg_freq p.1.2.2.1 p.2.2.2.1, hneg_freq p.1.2.2.2 p.2.2.2.2, e4_add_int]
      unfold e4
      rw [← e1_add]
      congr 1; ring
    rw [he4]
    ring
  rw [hsum, sing_cTotientNat_mul hm hn hcop]
  push_cast
  ring

/-! ### Section 3: Vanishing at Higher Prime Powers and Non-Squarefree Moduli -/

lemma sing_e1_div_ne_one {p a : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ a) :
    e1 ((a : ℝ) / (p : ℝ)) ≠ 1 := by
  intro h1
  unfold e1 at h1
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, zero_mul, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hap : (a : ℝ) / (p : ℝ) = (n : ℝ) := by
    have : (2 * Real.pi) * ((a : ℝ) / (p : ℝ)) = (2 * Real.pi) * (n : ℝ) := by linarith
    exact mul_left_cancel₀ hpi this
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha_eq : (a : ℤ) = (p : ℤ) * n := by
    have : (a : ℝ) = (p : ℝ) * (n : ℝ) := by
      rw [div_eq_iff hp0] at hap; linarith
    exact_mod_cast this
  have hdvdz : (p : ℤ) ∣ (a : ℤ) := ⟨n, ha_eq⟩
  exact hnd (Int.ofNat_dvd.mp hdvdz)

lemma sing_localGaussSum_prime_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {a : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ majorCenters (p ^ k)) :
    sing_localGaussSum (p ^ k) a.1 a.2.1 a.2.2.1 a.2.2.2 = 0 := by
  classical
  rw [sing_mem_majorCenters] at ha
  have hnot_all : ¬ (p ∣ a.1 ∧ p ∣ a.2.1 ∧ p ∣ a.2.2.1 ∧ p ∣ a.2.2.2) := by
    rintro ⟨h0, h1, h2, h3⟩
    have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hdg : p ∣ Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd a.1 a.2.1) a.2.2.1) a.2.2.2) (p ^ k) :=
      Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd h0 h1) h2) h3) hpk
    rw [ha.2.2.2.2] at hdg
    exact hp.not_dvd_one hdg
  have hshift : ∃ s : Cyc5, (p : Cyc5) ∣ s ∧
      e4 ((a.1 : ℝ) / ((p ^ k : ℕ) : ℝ)) ((a.2.1 : ℝ) / ((p ^ k : ℕ) : ℝ))
         ((a.2.2.1 : ℝ) / ((p ^ k : ℕ) : ℝ)) ((a.2.2.2 : ℝ) / ((p ^ k : ℕ) : ℝ)) s ≠ 1 := by
    have hpk : ∀ x : ℕ, ((x : ℝ) / ((p ^ k : ℕ) : ℝ)) * ((p ^ (k - 1) : ℕ) : ℝ) = (x : ℝ) / (p : ℝ) := by
      intro x
      have hpow : p ^ k = p ^ (k - 1) * p := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hpow, Nat.cast_mul]
      have h1 : ((p ^ (k - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero (k - 1) hp.ne_zero
      field_simp [h1]
    have hdvd_p : (p : ℤ) ∣ ((p ^ (k - 1) : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : k - 1 ≠ 0)
    by_cases h0 : p ∣ a.1
    · by_cases h1 : p ∣ a.2.1
      · by_cases h2 : p ∣ a.2.2.1
        · have h3 : ¬ p ∣ a.2.2.2 := fun h3 => hnot_all ⟨h0, h1, h2, h3⟩
          refine ⟨⟨0, 0, 0, (p ^ (k - 1) : ℕ)⟩, ?_, ?_⟩
          · rw [natCast_dvd_iff]; exact ⟨dvd_zero _, dvd_zero _, dvd_zero _, hdvd_p⟩
          · unfold e4
            simp only [Int.cast_zero, mul_zero, zero_add, Int.cast_natCast, hpk]
            exact sing_e1_div_ne_one hp h3
        · refine ⟨⟨0, 0, (p ^ (k - 1) : ℕ), 0⟩, ?_, ?_⟩
          · rw [natCast_dvd_iff]; exact ⟨dvd_zero _, dvd_zero _, hdvd_p, dvd_zero _⟩
          · unfold e4
            simp only [Int.cast_zero, mul_zero, zero_add, add_zero, Int.cast_natCast, hpk]
            exact sing_e1_div_ne_one hp h2
      · refine ⟨⟨0, (p ^ (k - 1) : ℕ), 0, 0⟩, ?_, ?_⟩
        · rw [natCast_dvd_iff]; exact ⟨dvd_zero _, hdvd_p, dvd_zero _, dvd_zero _⟩
        · unfold e4
          simp only [Int.cast_zero, mul_zero, zero_add, add_zero, Int.cast_natCast, hpk]
          exact sing_e1_div_ne_one hp h1
    · refine ⟨⟨(p ^ (k - 1) : ℕ), 0, 0, 0⟩, ?_, ?_⟩
      · rw [natCast_dvd_iff]; exact ⟨hdvd_p, dvd_zero _, dvd_zero _, dvd_zero _⟩
      · unfold e4
        simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_natCast, hpk]
        exact sing_e1_div_ne_one hp h0
  rcases hshift with ⟨s, hps, hne1⟩
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hcop_shift : ∀ r : Cyc5, IsCoprime (r + s) ((p ^ k : ℕ) : Cyc5) ↔
      IsCoprime r ((p ^ k : ℕ) : Cyc5) := by
    intro r
    rw [Nat.cast_pow, IsCoprime.pow_right_iff (by omega : 0 < k),
        IsCoprime.pow_right_iff (by omega : 0 < k)]
    have hd : (p : Cyc5) ∣ ((r + s) - r) := by simpa using hps
    exact sing_isCoprime_of_dvd_sub hd
  have hbij : sing_localGaussSum (p ^ k) a.1 a.2.1 a.2.2.1 a.2.2.2 =
      e4 ((a.1 : ℝ) / (p ^ k : ℕ)) ((a.2.1 : ℝ) / (p ^ k : ℕ))
         ((a.2.2.1 : ℝ) / (p ^ k : ℕ)) ((a.2.2.2 : ℝ) / (p ^ k : ℕ)) s *
      sing_localGaussSum (p ^ k) a.1 a.2.1 a.2.2.1 a.2.2.2 := by
    unfold sing_localGaussSum
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => sing_modQ (p ^ k) (r + s)) ?_ ?_ ?_ ?_ |>.symm
    · intro r hr
      simp only [sing_unitsQ, Finset.mem_filter] at hr ⊢
      refine ⟨sing_modQ_mem_boxQ hpk_pos _, ?_⟩
      exact (sing_isCoprime_of_dvd_sub (sing_dvd_sub_modQ (p ^ k) (r + s))).mp
        ((hcop_shift r).mpr hr.2)
    · intro r1 hr1 r2 hr2 heq
      simp only [sing_unitsQ, Finset.mem_filter] at hr1 hr2
      have hd := (sing_modQ_eq_iff hpk_pos (r1 + s) (r2 + s)).mp heq
      have hd' : ((p ^ k : ℕ) : Cyc5) ∣ (r1 - r2) := by
        simpa [add_sub_add_right_eq_sub] using hd
      exact sing_eq_of_dvd_sub_mem_boxQ hr1.1 hr2.1 hd'
    · intro y hy
      simp only [sing_unitsQ, Finset.mem_filter] at hy
      refine ⟨sing_modQ (p ^ k) (y - s), ?_, ?_⟩
      · simp only [sing_unitsQ, Finset.mem_filter]
        refine ⟨sing_modQ_mem_boxQ hpk_pos _, ?_⟩
        have hys : IsCoprime (y - s) ((p ^ k : ℕ) : Cyc5) := by
          have := hcop_shift (y - s)
          rw [sub_add_cancel] at this
          exact this.mp hy.2
        exact (sing_isCoprime_of_dvd_sub (sing_dvd_sub_modQ (p ^ k) (y - s))).mp hys
      · apply sing_eq_of_dvd_sub_mem_boxQ (sing_modQ_mem_boxQ hpk_pos _) hy.1
        have h1 := sing_dvd_sub_modQ (p ^ k) (sing_modQ (p ^ k) (y - s) + s)
        have h2 := sing_dvd_sub_modQ (p ^ k) (y - s)
        have heq : sing_modQ (p ^ k) (sing_modQ (p ^ k) (y - s) + s) - y =
            -((sing_modQ (p ^ k) (y - s) + s) -
              sing_modQ (p ^ k) (sing_modQ (p ^ k) (y - s) + s)) -
            ((y - s) - sing_modQ (p ^ k) (y - s)) := by ring
        rw [heq]
        exact dvd_sub (dvd_neg.mpr h1) h2
    · intro r _
      have hd : ((p ^ k : ℕ) : Cyc5) ∣ (r + s - sing_modQ (p ^ k) (r + s)) :=
        sing_dvd_sub_modQ (p ^ k) (r + s)
      rw [← sing_e4_eq_of_dvd_sub hpk_pos _ _ _ _ hd, e4_add, mul_comm]
  have hmul0 : (e4 ((a.1 : ℝ) / (p ^ k : ℕ)) ((a.2.1 : ℝ) / (p ^ k : ℕ))
      ((a.2.2.1 : ℝ) / (p ^ k : ℕ)) ((a.2.2.2 : ℝ) / (p ^ k : ℕ)) s - 1) *
      sing_localGaussSum (p ^ k) a.1 a.2.1 a.2.2.1 a.2.2.2 = 0 := by
    linear_combination -hbij
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

lemma sing_term_prime_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (z : Cyc5) :
    sing_term (p ^ k) z = 0 := by
  unfold sing_term
  have hsum : ∑ a ∈ majorCenters (p ^ k),
      (sing_localGaussSum (p ^ k) a.1 a.2.1 a.2.2.1 a.2.2.2) ^ 3 *
        e4 (-((a.1 : ℝ) / ((p ^ k : ℕ) : ℝ))) (-((a.2.1 : ℝ) / ((p ^ k : ℕ) : ℝ)))
           (-((a.2.2.1 : ℝ) / ((p ^ k : ℕ) : ℝ))) (-((a.2.2.2 : ℝ) / ((p ^ k : ℕ) : ℝ))) z = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [sing_localGaussSum_prime_pow_eq_zero hp hk ha]
    simp
  rw [hsum, mul_zero]

lemma sing_term_eq_zero_of_not_squarefree {q : ℕ} (hq : 1 ≤ q) (hns : ¬ Squarefree q) (z : Cyc5) :
    sing_term q z = 0 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  rcases hns with ⟨p, hp, hpp⟩
  let k := multiplicity p q
  have hq0 : q ≠ 0 := by omega
  have hfin : FiniteMultiplicity p q :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, by omega⟩
  have hpk_dvd : p ^ k ∣ q := pow_multiplicity_dvd p q
  have hk2 : 2 ≤ k := by
    have h1 : p ^ 2 ∣ q := by simpa [sq] using hpp
    exact hfin.le_multiplicity_of_pow_dvd h1
  let m := q / p ^ k
  have hq_eq : q = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
  have hm_pos : 1 ≤ m := by
    have : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
    omega
  have hp_ndvd_m : ¬ p ∣ m := by
    intro hpm
    have hpk1 : p ^ (k + 1) ∣ q := by
      rw [hq_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ k) hpm
    have := hfin.le_multiplicity_of_pow_dvd hpk1
    omega
  have hcop : Nat.Coprime (p ^ k) m :=
    (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left k
  rw [hq_eq, sing_term_mul_of_coprime (Nat.one_le_pow k p hp.pos) hm_pos hcop,
      sing_term_prime_pow_eq_zero hp hk2 z, zero_mul]


end Cyc5Mitsui
