import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadArith
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadForms
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.LinearFraction
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.PairKloosterman
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.BilinearDispersion
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.BilinearDispersionMain

/-!
# Bilinear Dispersion Assembly (`bilinear_dispersion_bound`)

Sums the Cauchy–Schwarz + Kloosterman dispersion bound from `BilinearDispersionMain`
over the diagonal (`h₁ n₂ = h₂ n₁`), `k = 0` off-diagonal, and `k ≠ 0` terms, and
assembles all dyadic blocks plus the global smoothing boundary bound into the main
bilinear dispersion theorem `bilinear_dispersion_bound` (`M ≤ X^{0.9985}`, `N ≤ X^{0.0835}`,
error `≤ C * X^{0.9999}`).
-/

noncomputable section

open Finset Complex Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- Elementary harmonic-square-root bound `∑_{t=1}^K 1 / √t ≤ 2 √K`. -/
lemma sum_inv_sqrt_Icc_le (K : ℕ) :
    ∑ t ∈ Finset.Icc 1 K, (1 / Real.sqrt (t : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hdiff : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      rw [div_le_iff₀ hsq_pos]
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        rw [Real.mul_self_sqrt hk1_pos.le]; push_cast; rfl
      have hsqk : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_nn
      have hprod : Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 / 2 := by
        have : (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hk_nn, Real.sq_sqrt hk1_pos.le]; push_cast; nlinarith
        exact le_of_sq_le_sq this (by positivity)
      nlinarith
    linarith

/-- For `Δ ≥ 1` and `S ≥ 1`, `∑_{b=1}^S √(gcd(Δ, b)) / √b ≤ 2 * d(Δ) * √S`. -/
lemma sum_sqrt_gcd_div_sqrt_le {Δ S : ℕ} (hΔ : 1 ≤ Δ) :
    ∑ b ∈ Finset.Icc 1 S, Real.sqrt (Nat.gcd Δ b : ℝ) / Real.sqrt (b : ℝ) ≤
      2 * (Δ.divisors.card : ℝ) * Real.sqrt (S : ℝ) := by
  have hpart : Finset.Icc 1 S =
      Δ.divisors.biUnion (fun d => (Finset.Icc 1 S).filter (fun b => Nat.gcd Δ b = d)) := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro hb
      exact ⟨Nat.gcd Δ b, ⟨Nat.gcd_dvd_left Δ b, by omega⟩, hb, rfl⟩
    · rintro ⟨_, _, hb, _⟩; exact hb
  have hdisj : Set.PairwiseDisjoint (↑Δ.divisors)
      (fun d => (Finset.Icc 1 S).filter (fun b => Nat.gcd Δ b = d)) := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro b h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hterm : ∀ d ∈ Δ.divisors,
      ∑ b ∈ (Finset.Icc 1 S).filter (fun b => Nat.gcd Δ b = d),
        Real.sqrt (Nat.gcd Δ b : ℝ) / Real.sqrt (b : ℝ) ≤ 2 * Real.sqrt (S : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
    have hsub_le : ∑ b ∈ (Finset.Icc 1 S).filter (fun b => Nat.gcd Δ b = d),
          Real.sqrt (Nat.gcd Δ b : ℝ) / Real.sqrt (b : ℝ) ≤
        ∑ t ∈ Finset.Icc 1 (S / d), (1 / Real.sqrt (t : ℝ)) := by
      let f : ℕ → ℕ := fun b => b / d
      have hmaps : ∀ b ∈ (Finset.Icc 1 S).filter (fun b => Nat.gcd Δ b = d), f b ∈ Finset.Icc 1 (S / d) := by
        intro b hb
        have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
        have hdb : d ∣ b := (Finset.mem_filter.mp hb).2 ▸ Nat.gcd_dvd_right Δ b
        rw [Finset.mem_Icc]; dsimp only [f]
        have hmul : d * (b / d) = b := Nat.mul_div_cancel' hdb
        have hbd1 : 1 ≤ b / d := by
          by_contra h0
          have hz : b / d = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
          rw [hz, mul_zero] at hmul
          have hb1 := hbI.1; omega
        exact ⟨hbd1, Nat.div_le_div_right hbI.2⟩
      have hinj : Set.InjOn f ↑((Finset.Icc 1 S).filter (fun b => Nat.gcd Δ b = d)) := by
        intro b₁ h1 b₂ h2 heq
        dsimp only [f] at heq
        have hd1 : d ∣ b₁ := (Finset.mem_filter.mp h1).2 ▸ Nat.gcd_dvd_right Δ b₁
        have hd2 : d ∣ b₂ := (Finset.mem_filter.mp h2).2 ▸ Nat.gcd_dvd_right Δ b₂
        calc b₁ = d * (b₁ / d) := (Nat.mul_div_cancel' hd1).symm
          _ = d * (b₂ / d) := by rw [heq]
          _ = b₂ := Nat.mul_div_cancel' hd2
      have hval : ∀ b ∈ (Finset.Icc 1 S).filter (fun b => Nat.gcd Δ b = d),
          Real.sqrt (Nat.gcd Δ b : ℝ) / Real.sqrt (b : ℝ) = 1 / Real.sqrt ((f b : ℕ) : ℝ) := by
        intro b hb
        have hg : Nat.gcd Δ b = d := (Finset.mem_filter.mp hb).2
        have hdb : d ∣ b := hg ▸ Nat.gcd_dvd_right Δ b
        have hmul : (b : ℝ) = (d : ℝ) * ((b / d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdb).symm
        rw [hg, hmul, Real.sqrt_mul (by positivity)]
        have hsqd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)).ne'
        dsimp only [f]; field_simp [hsqd]
      rw [Finset.sum_congr rfl hval]
      have himg : ∑ b ∈ (Finset.Icc 1 S).filter (fun b => Nat.gcd Δ b = d), (1 / Real.sqrt ((f b : ℕ) : ℝ)) =
          ∑ t ∈ ((Finset.Icc 1 S).filter (fun b => Nat.gcd Δ b = d)).image f, (1 / Real.sqrt (t : ℝ)) :=
        (Finset.sum_image (f := fun t : ℕ => 1 / Real.sqrt (t : ℝ)) hinj).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
    calc ∑ b ∈ (Finset.Icc 1 S).filter (fun b => Nat.gcd Δ b = d), _
        ≤ ∑ t ∈ Finset.Icc 1 (S / d), (1 / Real.sqrt (t : ℝ)) := hsub_le
      _ ≤ 2 * Real.sqrt ((S / d : ℕ) : ℝ) := sum_inv_sqrt_Icc_le (S / d)
      _ ≤ 2 * Real.sqrt (S : ℝ) := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self S d)) (by norm_num)
  calc ∑ d ∈ Δ.divisors, _ ≤ ∑ _d ∈ Δ.divisors, (2 * Real.sqrt (S : ℝ)) := Finset.sum_le_sum hterm
    _ = (Δ.divisors.card : ℝ) * (2 * Real.sqrt (S : ℝ)) := by simp
    _ = 2 * (Δ.divisors.card : ℝ) * Real.sqrt (S : ℝ) := by ring

/-- Count of diagonal quadruples `(n₁, n₂, h₁, h₂)` with `h₁ n₂ = h₂ n₁` via `t = |h₁| n₂ = |h₂| n₁`. -/
lemma diag_quad_count_le {N₀ N_hi H₀ : ℕ} (hN₀ : 1 ≤ N₀) (hNhi : N_hi < 2 * N₀) (hH₀ : 1 ≤ H₀) :
    let I_H : Finset ℤ := Finset.Icc (1 : ℤ) (H₀ : ℤ) ∪ Finset.Icc (-(H₀ : ℤ)) (-1 : ℤ)
    (((Finset.Icc N₀ N_hi ×ˢ Finset.Icc N₀ N_hi) ×ˢ (I_H ×ˢ I_H)).filter
      (fun q => q.2.1 * (q.1.2 : ℤ) = q.2.2 * (q.1.1 : ℤ))).card ≤
      2 * ∑ t ∈ Finset.Icc 1 (2 * H₀ * N₀), t.divisors.card ^ 2 := by
  intro I_H
  let Q_diag := ((Finset.Icc N₀ N_hi ×ˢ Finset.Icc N₀ N_hi) ×ˢ (I_H ×ˢ I_H)).filter
    (fun q => q.2.1 * (q.1.2 : ℤ) = q.2.2 * (q.1.1 : ℤ))
  let Target : Finset (ℕ × Bool × ℕ × ℕ) :=
    (Finset.Icc 1 (2 * H₀ * N₀)).biUnion fun t =>
      ({true, false} : Finset Bool).biUnion fun sg =>
        (t.divisors ×ˢ t.divisors).image fun p => (t, sg, p.1, p.2)
  let emb : (ℕ × ℕ) × (ℤ × ℤ) → ℕ × Bool × ℕ × ℕ :=
    fun q => (q.2.1.natAbs * q.1.2, decide (0 < q.2.1), q.1.1, q.1.2)
  have hmaps : ∀ q ∈ Q_diag, emb q ∈ Target := by
    intro q hq
    have hmem := (Finset.mem_filter.mp hq).1
    have heq : q.2.1 * (q.1.2 : ℤ) = q.2.2 * (q.1.1 : ℤ) := (Finset.mem_filter.mp hq).2
    have hn1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
    have hn2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).2
    have hh1 := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
    have hh1_abs : 1 ≤ q.2.1.natAbs ∧ q.2.1.natAbs ≤ H₀ := by
      dsimp only [I_H] at hh1; rcases Finset.mem_union.mp hh1 with h | h <;> rw [Finset.mem_Icc] at h <;> omega
    have ht_pos : 1 ≤ q.2.1.natAbs * q.1.2 := Nat.mul_pos (by omega) (by omega)
    have ht_le : q.2.1.natAbs * q.1.2 ≤ 2 * H₀ * N₀ := by nlinarith
    have heq_abs : q.2.1.natAbs * q.1.2 = q.2.2.natAbs * q.1.1 := by
      have h1 := congrArg Int.natAbs heq
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
    simp only [Target, emb, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Nat.mem_divisors]
    refine ⟨q.2.1.natAbs * q.1.2, Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩, decide (0 < q.2.1), by cases decide (0 < q.2.1) <;> simp,
      (q.1.1, q.1.2), ⟨⟨⟨q.2.2.natAbs, by rw [heq_abs, mul_comm]⟩, by omega⟩, ⟨⟨q.2.1.natAbs, mul_comm _ _⟩, by omega⟩⟩, rfl⟩
  have hinj : Set.InjOn emb ↑Q_diag := by
    intro q₁ h1 q₂ h2 hemb
    have heq1 : q₁.2.1 * (q₁.1.2 : ℤ) = q₁.2.2 * (q₁.1.1 : ℤ) := (Finset.mem_filter.mp h1).2
    have heq2 : q₂.2.1 * (q₂.1.2 : ℤ) = q₂.2.2 * (q₂.1.1 : ℤ) := (Finset.mem_filter.mp h2).2
    have hn1_1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).1
    have hn2_1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2
    have hn1_eq : q₁.1.1 = q₂.1.1 := congrArg (fun x => x.2.2.1) hemb
    have hn2_eq : q₁.1.2 = q₂.1.2 := congrArg (fun x => x.2.2.2) hemb
    have ht_eq : q₁.2.1.natAbs * q₁.1.2 = q₂.2.1.natAbs * q₂.1.2 := congrArg Prod.fst hemb
    have hsg_eq : decide (0 < q₁.2.1) = decide (0 < q₂.2.1) := congrArg (fun x => x.2.1) hemb
    rw [← hn2_eq] at ht_eq
    have habs_h1 : q₁.2.1.natAbs = q₂.2.1.natAbs := Nat.eq_of_mul_eq_mul_right (by omega) ht_eq
    have hh1_ne1 : q₁.2.1 ≠ 0 := by
      have hh1 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).1
      dsimp only [I_H] at hh1; rcases Finset.mem_union.mp hh1 with h | h <;> rw [Finset.mem_Icc] at h <;> omega
    have hh1_ne2 : q₂.2.1 ≠ 0 := by
      have hh1 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).1
      dsimp only [I_H] at hh1; rcases Finset.mem_union.mp hh1 with h | h <;> rw [Finset.mem_Icc] at h <;> omega
    have hh1_eq : q₁.2.1 = q₂.2.1 := by
      have hsg : (0 < q₁.2.1) ↔ (0 < q₂.2.1) := by simpa using congrArg (· = true) hsg_eq
      omega
    have hh2_eq : q₁.2.2 = q₂.2.2 := by
      have : q₁.2.2 * (q₁.1.1 : ℤ) = q₂.2.2 * (q₁.1.1 : ℤ) := by
        rw [← heq1, hh1_eq, hn2_eq, heq2, ← hn1_eq]
      exact mul_right_cancel₀ (by exact_mod_cast (by omega : q₁.1.1 ≠ 0)) this
    rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩; rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    dsimp only at hn1_eq hn2_eq hh1_eq hh2_eq; subst hn1_eq hn2_eq hh1_eq hh2_eq; rfl
  have hcard_le : Q_diag.card ≤ Target.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  refine hcard_le.trans ?_
  dsimp only [Target]
  calc ((Finset.Icc 1 (2 * H₀ * N₀)).biUnion _).card
      ≤ ∑ t ∈ Finset.Icc 1 (2 * H₀ * N₀),
          (({true, false} : Finset Bool).biUnion fun sg => (t.divisors ×ˢ t.divisors).image fun p => (t, sg, p.1, p.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.Icc 1 (2 * H₀ * N₀), (2 * t.divisors.card ^ 2) := by
        refine Finset.sum_le_sum fun t _ => ?_
        refine (Finset.card_biUnion_le).trans ?_
        simp only [Finset.sum_pair (by decide : true ≠ false)]
        have h1 : ((t.divisors ×ˢ t.divisors).image fun p => (t, true, p.1, p.2)).card ≤ t.divisors.card ^ 2 :=
          Finset.card_image_le.trans (by rw [Finset.card_product, sq])
        have h2 : ((t.divisors ×ˢ t.divisors).image fun p => (t, false, p.1, p.2)).card ≤ t.divisors.card ^ 2 :=
          Finset.card_image_le.trans (by rw [Finset.card_product, sq])
        omega
    _ = 2 * ∑ t ∈ Finset.Icc 1 (2 * H₀ * N₀), t.divisors.card ^ 2 := by rw [Finset.mul_sum]

/-- Smooth-part / coprime-part decomposition bounds for `s ∈ Icc 1 S` relative to `M_n = n₁ * n₂`:
both the `k ≠ 0` sum `∑ √(s_pure * s_bad^3)` and the `k = 0` sum `∑ √(gcd(Δ, s_pure)) / √s_pure`. -/
lemma sum_smooth_decomp_bounds {S M_n E : ℕ} (hS : 1 ≤ S) (hM : 1 ≤ M_n)
    (hSE : ∀ p ∈ M_n.primeFactors, S < p ^ (E + 1)) :
    (∑ s ∈ Finset.Icc 1 S,
      Real.sqrt ((coprimePart s M_n : ℝ) * ((smoothPart s M_n : ℝ) ^ 3))) ≤
      (((E + 1) ^ M_n.primeFactors.card : ℕ) : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ)) ∧
    (∀ Δ : ℕ, 1 ≤ Δ →
      ∑ s ∈ Finset.Icc 1 S,
        Real.sqrt (Nat.gcd Δ (coprimePart s M_n) : ℝ) / Real.sqrt (coprimePart s M_n : ℝ) ≤
      (((E + 1) ^ M_n.primeFactors.card : ℕ) : ℝ) * (2 * (Δ.divisors.card : ℝ) * Real.sqrt (S : ℝ))) := by
  let Sm : Finset ℕ := (Finset.Icc 1 S).filter (fun a => ∀ p, p.Prime → p ∣ a → p ∣ M_n)
  have hSm_card : (Sm.card : ℝ) ≤ (((E + 1) ^ M_n.primeFactors.card : ℕ) : ℝ) := by
    exact_mod_cast smooth_count_le_pow hM hSE
  have hpart : Finset.Icc 1 S =
      Sm.biUnion (fun a => (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a)) := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hs
      have hs1 := (Finset.mem_Icc.mp hs).1
      have hs2 := (Finset.mem_Icc.mp hs).2
      refine ⟨smoothPart s M_n, ?_, hs, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨smoothPart_pos s M_n,
        (Nat.le_of_dvd (by omega) (smoothPart_dvd (by omega) M_n)).trans hs2⟩,
        fun p hp hpa => (prime_dvd_smoothPart hp hpa).2⟩
    · rintro ⟨_, _, hs, _⟩; exact hs
  have hdisj : Set.PairwiseDisjoint (↑Sm)
      (fun a => (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a)) := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro s h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  constructor
  · rw [hpart, Finset.sum_biUnion hdisj]
    have hterm : ∀ a ∈ Sm,
        ∑ s ∈ (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a),
          Real.sqrt ((coprimePart s M_n : ℝ) * ((smoothPart s M_n : ℝ) ^ 3)) ≤
          (S : ℝ) * Real.sqrt (S : ℝ) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hcard_le : (((Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a)).card : ℝ) ≤ (S : ℝ) / (a : ℝ) := by
        let g_div : ℕ → ℕ := fun s => s / a
        have hmaps : ∀ s ∈ (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a), g_div s ∈ Finset.Icc 1 (S / a) := by
          intro s hs
          have hsI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
          have hda : a ∣ s := (Finset.mem_filter.mp hs).2 ▸ smoothPart_dvd (by omega) M_n
          have hmul : a * (s / a) = s := Nat.mul_div_cancel' hda
          have hsa1 : 1 ≤ s / a := by
            by_contra h0
            have hz : s / a = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
            rw [hz, mul_zero] at hmul
            have hs1 := hsI.1; omega
          exact Finset.mem_Icc.mpr ⟨hsa1, Nat.div_le_div_right hsI.2⟩
        have hinj : Set.InjOn g_div ↑((Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a)) := by
          intro s₁ h1 s₂ h2 heq
          dsimp only [g_div] at heq
          have hs1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
          have hs2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
          have hd1 : a ∣ s₁ := (Finset.mem_filter.mp h1).2 ▸ smoothPart_dvd (by omega) M_n
          have hd2 : a ∣ s₂ := (Finset.mem_filter.mp h2).2 ▸ smoothPart_dvd (by omega) M_n
          calc s₁ = a * (s₁ / a) := (Nat.mul_div_cancel' hd1).symm
            _ = a * (s₂ / a) := by rw [heq]
            _ = s₂ := Nat.mul_div_cancel' hd2
        have hc : ((Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a)).card ≤ S / a := by
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)).trans
            (by rw [Nat.card_Icc]; exact le_of_eq (Nat.add_sub_cancel (S / a) 1))
        calc (((Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a)).card : ℝ)
            ≤ ((S / a : ℕ) : ℝ) := by exact_mod_cast hc
          _ ≤ (S : ℝ) / (a : ℝ) := Nat.cast_div_le
      have hpt : ∀ s ∈ (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a),
          Real.sqrt ((coprimePart s M_n : ℝ) * ((smoothPart s M_n : ℝ) ^ 3)) ≤
            Real.sqrt ((S : ℝ) * (a : ℝ) ^ 2) := by
        intro s hs
        have hsI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
        have hsa : smoothPart s M_n = a := (Finset.mem_filter.mp hs).2
        have hfac : a * coprimePart s M_n = s := hsa ▸ smoothPart_mul_coprimePart (by omega) M_n
        have hfacR : (coprimePart s M_n : ℝ) * (a : ℝ) = (s : ℝ) := by
          have : coprimePart s M_n * a = s := by linarith
          exact_mod_cast this
        rw [hsa]
        refine Real.sqrt_le_sqrt ?_
        have hrew : (coprimePart s M_n : ℝ) * (a : ℝ) ^ 3 = ((coprimePart s M_n : ℝ) * (a : ℝ)) * (a : ℝ) ^ 2 := by ring
        rw [hrew, hfacR]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsI.2) (sq_nonneg _)
      calc ∑ s ∈ (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a), _
          ≤ ∑ _s ∈ (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a), Real.sqrt ((S : ℝ) * (a : ℝ) ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (((Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a)).card : ℝ) * Real.sqrt ((S : ℝ) * (a : ℝ) ^ 2) := by simp
        _ ≤ ((S : ℝ) / (a : ℝ)) * (Real.sqrt (S : ℝ) * (a : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
            exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (S : ℝ) * Real.sqrt (S : ℝ) := by
            have ha0 : (a : ℝ) ≠ 0 := by positivity
            field_simp [ha0]
    calc ∑ a ∈ Sm, _ ≤ ∑ _a ∈ Sm, ((S : ℝ) * Real.sqrt (S : ℝ)) := Finset.sum_le_sum hterm
      _ = (Sm.card : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hSm_card (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  · intro Δ hΔ
    rw [hpart, Finset.sum_biUnion hdisj]
    have hterm : ∀ a ∈ Sm,
        ∑ s ∈ (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a),
          Real.sqrt (Nat.gcd Δ (coprimePart s M_n) : ℝ) / Real.sqrt (coprimePart s M_n : ℝ) ≤
        2 * (Δ.divisors.card : ℝ) * Real.sqrt (S : ℝ) := by
      intro a _
      let g_cp : ℕ → ℕ := fun s => coprimePart s M_n
      have hmaps : ∀ s ∈ (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a), g_cp s ∈ Finset.Icc 1 S := by
        intro s hs
        have hsI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
        exact Finset.mem_Icc.mpr ⟨coprimePart_pos s M_n,
          (Nat.le_of_dvd (by omega) (coprimePart_dvd (by omega) M_n)).trans hsI.2⟩
      have hinj : Set.InjOn g_cp ↑((Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a)) := by
        intro s₁ h1 s₂ h2 heq
        have hs1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
        have hs2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        calc s₁ = smoothPart s₁ M_n * coprimePart s₁ M_n := (smoothPart_mul_coprimePart (by omega) M_n).symm
          _ = a * g_cp s₁ := by rw [(Finset.mem_filter.mp h1).2]
          _ = a * g_cp s₂ := by rw [heq]
          _ = smoothPart s₂ M_n * coprimePart s₂ M_n := by rw [(Finset.mem_filter.mp h2).2]
          _ = s₂ := smoothPart_mul_coprimePart (by omega) M_n
      have himg : ∑ s ∈ (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a),
            Real.sqrt (Nat.gcd Δ (g_cp s) : ℝ) / Real.sqrt (g_cp s : ℝ) =
          ∑ b ∈ ((Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a)).image g_cp,
            Real.sqrt (Nat.gcd Δ b : ℝ) / Real.sqrt (b : ℝ) :=
        (Finset.sum_image (f := fun b : ℕ => Real.sqrt (Nat.gcd Δ b : ℝ) / Real.sqrt (b : ℝ)) hinj).symm
      calc ∑ s ∈ (Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a), _
          = ∑ b ∈ ((Finset.Icc 1 S).filter (fun s => smoothPart s M_n = a)).image g_cp,
              Real.sqrt (Nat.gcd Δ b : ℝ) / Real.sqrt (b : ℝ) := himg
        _ ≤ ∑ b ∈ Finset.Icc 1 S, Real.sqrt (Nat.gcd Δ b : ℝ) / Real.sqrt (b : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
        _ ≤ 2 * (Δ.divisors.card : ℝ) * Real.sqrt (S : ℝ) := sum_sqrt_gcd_div_sqrt_le hΔ
    calc ∑ a ∈ Sm, _ ≤ ∑ _a ∈ Sm, (2 * (Δ.divisors.card : ℝ) * Real.sqrt (S : ℝ)) := Finset.sum_le_sum hterm
      _ = (Sm.card : ℝ) * (2 * (Δ.divisors.card : ℝ) * Real.sqrt (S : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hSm_card
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))

/-- Trivial bound on a dyadic block `(M₀, N₀)` with `M₀ * N₀ ≤ X^{9995/10000}`:
uses `|quadRem g X (m * n)| ≤ g.rho (m * n) ≤ d(m) * d(n) ≤ C * (m n)^ε`. -/
theorem dyadic_small_block_bound (g : QuadPoly) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X M₀ M_hi N₀ N_hi : ℕ) (α β : ℕ → ℝ),
      (2 : ℝ) ≤ (X : ℝ) →
      1 ≤ M₀ → M_hi < 2 * M₀ → 1 ≤ N₀ → N_hi < 2 * N₀ →
      ((M₀ : ℝ) * (N₀ : ℝ)) ≤ (X : ℝ) ^ (9995 / 10000 : ℝ) →
      (∀ m, |α m| ≤ 1) → (∀ n, |β n| ≤ 1) →
      (∀ m, α m ≠ 0 → Squarefree m ∧ Nat.Coprime m g.badMod) →
      (∀ n, β n ≠ 0 → Squarefree n ∧ Nat.Coprime n g.badMod) →
      |∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| ≤
          C * (X : ℝ) ^ (9997 / 10000 : ℝ) := by
  obtain ⟨Cd, hCd, hdiv⟩ := divisors_card_le_rpow (ε := (1 / 10000 : ℝ)) (by norm_num)
  refine ⟨16 * Cd ^ 2, by positivity, fun X M₀ M_hi N₀ N_hi α β hX hM₀ hMhi hN₀ hNhi hMN hα hβ hα_sf hβ_sf => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hterm : ∀ m ∈ Finset.Icc M₀ M_hi, ∀ n ∈ Finset.Icc N₀ N_hi,
      |if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| ≤
        Cd ^ 2 * ((2 * (M₀ : ℝ)) * (2 * (N₀ : ℝ))) ^ (1 / 10000 : ℝ) := by
    intro m hm n hn
    by_cases hcop : Nat.Coprime m n
    · rw [if_pos hcop, abs_mul, abs_mul]
      by_cases h0 : α m = 0 ∨ β n = 0
      · rcases h0 with h0 | h0 <;> simp [h0] <;> positivity
      push Not at h0
      have hm_sf := (hα_sf m h0.1).1
      have hn_sf := (hβ_sf n h0.2).1
      have hmn_sf : Squarefree (m * n) := (Nat.squarefree_mul hcop).mpr ⟨hm_sf, hn_sf⟩
      have hm_pos : 1 ≤ m := by rw [Finset.mem_Icc] at hm; omega
      have hn_pos : 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
      have hrem := abs_quadRem_le_rho g X (Nat.mul_pos hm_pos hn_pos)
      have hrho : (g.rho (m * n) : ℝ) ≤ ((m * n).divisors.card : ℝ) := by
        exact_mod_cast g.rho_squarefree_le_divisors hmn_sf
          (Nat.Coprime.mul_left (hα_sf m h0.1).2 (hβ_sf n h0.2).2)
      have hdiv_mn : ((m * n).divisors.card : ℝ) = (m.divisors.card : ℝ) * (n.divisors.card : ℝ) := by
        rw [divisors_card_mul_of_coprime hcop, Nat.cast_mul]
      have hm_le : (m : ℝ) ≤ 2 * (M₀ : ℝ) := by
        rw [Finset.mem_Icc] at hm; exact_mod_cast (by omega : m ≤ 2 * M₀)
      have hn_le : (n : ℝ) ≤ 2 * (N₀ : ℝ) := by
        rw [Finset.mem_Icc] at hn; exact_mod_cast (by omega : n ≤ 2 * N₀)
      have hdm : (m.divisors.card : ℝ) ≤ Cd * (2 * (M₀ : ℝ)) ^ (1 / 10000 : ℝ) :=
        (hdiv m hm_pos).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hm_le (by norm_num)) hCd.le)
      have hdn : (n.divisors.card : ℝ) ≤ Cd * (2 * (N₀ : ℝ)) ^ (1 / 10000 : ℝ) :=
        (hdiv n hn_pos).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hn_le (by norm_num)) hCd.le)
      have hprod : |quadRem g X (m * n)| ≤ Cd ^ 2 * ((2 * (M₀ : ℝ)) * (2 * (N₀ : ℝ))) ^ (1 / 10000 : ℝ) := by
        calc |quadRem g X (m * n)| ≤ (g.rho (m * n) : ℝ) := hrem
          _ ≤ ((m * n).divisors.card : ℝ) := hrho
          _ = (m.divisors.card : ℝ) * (n.divisors.card : ℝ) := hdiv_mn
          _ ≤ (Cd * (2 * (M₀ : ℝ)) ^ (1 / 10000 : ℝ)) * (Cd * (2 * (N₀ : ℝ)) ^ (1 / 10000 : ℝ)) :=
              mul_le_mul hdm hdn (by positivity) (by positivity)
          _ = Cd ^ 2 * ((2 * (M₀ : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N₀ : ℝ)) ^ (1 / 10000 : ℝ)) := by ring
          _ = Cd ^ 2 * ((2 * (M₀ : ℝ)) * (2 * (N₀ : ℝ))) ^ (1 / 10000 : ℝ) := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
      calc |α m| * |β n| * |quadRem g X (m * n)|
          ≤ 1 * 1 * (Cd ^ 2 * ((2 * (M₀ : ℝ)) * (2 * (N₀ : ℝ))) ^ (1 / 10000 : ℝ)) :=
            mul_le_mul (mul_le_mul (hα m) (hβ n) (abs_nonneg _) zero_le_one) hprod (abs_nonneg _) (by norm_num)
        _ = Cd ^ 2 * ((2 * (M₀ : ℝ)) * (2 * (N₀ : ℝ))) ^ (1 / 10000 : ℝ) := by ring
    · rw [if_neg hcop, abs_zero]; positivity
  have hcardM : ((Finset.Icc M₀ M_hi).card : ℝ) ≤ (M₀ : ℝ) := by
    have : (Finset.Icc M₀ M_hi).card ≤ M₀ := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hcardN : ((Finset.Icc N₀ N_hi).card : ℝ) ≤ (N₀ : ℝ) := by
    have : (Finset.Icc N₀ N_hi).card ≤ N₀ := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  calc |∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
          if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0|
      ≤ ∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
          |if Nat.Coprime m n then α m * β n * quadRem g X (m * n) else 0| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _m ∈ Finset.Icc M₀ M_hi, ∑ _n ∈ Finset.Icc N₀ N_hi,
          (Cd ^ 2 * ((2 * (M₀ : ℝ)) * (2 * (N₀ : ℝ))) ^ (1 / 10000 : ℝ)) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm m hm n hn
    _ = ((Finset.Icc M₀ M_hi).card : ℝ) * ((Finset.Icc N₀ N_hi).card : ℝ) *
          (Cd ^ 2 * ((2 * (M₀ : ℝ)) * (2 * (N₀ : ℝ))) ^ (1 / 10000 : ℝ)) := by simp [mul_assoc]
    _ ≤ (M₀ : ℝ) * (N₀ : ℝ) * (Cd ^ 2 * (4 * ((M₀ : ℝ) * (N₀ : ℝ))) ^ (1 / 10000 : ℝ)) := by
        have hrew : (2 * (M₀ : ℝ)) * (2 * (N₀ : ℝ)) = 4 * ((M₀ : ℝ) * (N₀ : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hcardM hcardN (by positivity) (by positivity)) (by positivity)
    _ ≤ (X : ℝ) ^ (9995 / 10000 : ℝ) * (Cd ^ 2 * (4 * (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ (1 / 10000 : ℝ)) := by
        refine mul_le_mul hMN ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hMN (by norm_num)) (by norm_num)) (by positivity)
    _ ≤ 16 * Cd ^ 2 * (X : ℝ) ^ (9997 / 10000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX_pos.le]
        have h4 : (4 : ℝ) ^ (1 / 10000 : ℝ) ≤ 16 := by
          have : (4 : ℝ) ^ (1 / 10000 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          norm_num at this; linarith
        have hexp_le : (X : ℝ) ^ (9995 / 10000 : ℝ) * (X : ℝ) ^ ((9995 / 10000 : ℝ) * (1 / 10000 : ℝ)) ≤
            (X : ℝ) ^ (9997 / 10000 : ℝ) := by
          rw [← Real.rpow_add hX_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hrew : (X : ℝ) ^ (9995 / 10000 : ℝ) * (Cd ^ 2 * ((4 : ℝ) ^ (1 / 10000 : ℝ) *
              (X : ℝ) ^ ((9995 / 10000 : ℝ) * (1 / 10000 : ℝ)))) =
            (4 : ℝ) ^ (1 / 10000 : ℝ) * Cd ^ 2 *
              ((X : ℝ) ^ (9995 / 10000 : ℝ) * (X : ℝ) ^ ((9995 / 10000 : ℝ) * (1 / 10000 : ℝ))) := by ring
        rw [hrew]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h4 (by positivity)) hexp_le (by positivity) (by positivity)

/-- Auxiliary bound on the prime-factor count `ω(n) ≤ 1680` when `n ≤ 2 * X^{835/10000}`,
`X ≥ 10^8`, `2 ≤ X^{5/10000}`, and every prime factor of `n` is `≥ X^{1/20000}`. -/
lemma primeFactors_card_le_1680 {X n : ℕ} (hX : (10 ^ 8 : ℕ) ≤ X)
    (h2_le : (2 : ℝ) ≤ (X : ℝ) ^ (5 / 10000 : ℝ)) (hn1 : 1 ≤ n)
    (hn_le : (n : ℝ) ≤ 2 * (X : ℝ) ^ (835 / 10000 : ℝ))
    (hmin : ∀ p ∈ n.primeFactors, (X : ℝ) ^ (1 / 20000 : ℝ) ≤ (p : ℝ)) :
    n.primeFactors.card ≤ 1680 := by
  have hX_R : (10 ^ 8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hP_gt1 : 1 < (X : ℝ) ^ (1 / 20000 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hbd := primeFactors_card_le_of_min_prime hn1 hP_gt1 hmin
  rw [Real.log_rpow hX_pos] at hbd
  have hn_le2 : (n : ℝ) ≤ (X : ℝ) ^ (840 / 10000 : ℝ) := by
    calc (n : ℝ) ≤ 2 * (X : ℝ) ^ (835 / 10000 : ℝ) := hn_le
      _ ≤ (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (835 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = (X : ℝ) ^ (840 / 10000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
  have hlog_n : Real.log (n : ℝ) ≤ (840 / 10000 : ℝ) * Real.log (X : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast hn1) hn_le2
    rwa [Real.log_rpow hX_pos] at h
  have hcardR : (n.primeFactors.card : ℝ) ≤ 1680 := by
    have hmul : (n.primeFactors.card : ℝ) * ((1 / 20000 : ℝ) * Real.log (X : ℝ)) ≤
        1680 * ((1 / 20000 : ℝ) * Real.log (X : ℝ)) := by linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  exact_mod_cast hcardR

/-- For any `C : ℝ` and `α > 0`, there exists `X₀ ≥ 10^8` such that `C < X^α` for all `X ≥ X₀`. -/
lemma exists_nat_rpow_gt (C : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℕ, (10 ^ 8 : ℕ) ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → C < (X : ℝ) ^ α := by
  have ht := (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hev := ht.eventually (Filter.eventually_gt_atTop C)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max (10 ^ 8) N₀, le_max_left _ _, fun X hX => hN₀ X (le_trans (le_max_right _ _) hX)⟩

private lemma sum_swap_5 {α₁ α₂ α₃ α₄ α₅ : Type*} (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (s₄ : Finset α₄) (s₅ : Finset α₅) (f : α₁ → α₂ → α₃ → α₄ → α₅ → ℝ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ e ∈ s₅, f a b c d e =
    ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ e ∈ s₅, ∑ a ∈ s₁, f a b c d e := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

private lemma sum_mul_2 {α₁ α₂ : Type*} (s₁ : Finset α₁) (s₂ : Finset α₂) (c : ℝ) (f : α₁ → α₂ → ℝ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, c * f a b = c * ∑ a ∈ s₁, ∑ b ∈ s₂, f a b := by
  simp only [← Finset.mul_sum]

private lemma sum_mul_3 {α₁ α₂ α₃ : Type*} (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (c : ℝ) (f : α₁ → α₂ → α₃ → ℝ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ d ∈ s₃, c * f a b d = c * ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ d ∈ s₃, f a b d := by
  simp only [← Finset.mul_sum]

private lemma sum_add_5 {α₁ α₂ α₃ α₄ α₅ : Type*} (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (s₄ : Finset α₄) (s₅ : Finset α₅) (f g : α₁ → α₂ → α₃ → α₄ → α₅ → ℝ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ e ∈ s₅, (f a b c d e + g a b c d e) =
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ e ∈ s₅, f a b c d e) +
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ e ∈ s₅, g a b c d e) := by
  simp only [Finset.sum_add_distrib]

set_option maxHeartbeats 400000 in
private lemma large_block_k0_sum_bound {X M₀ N₀ N_hi R_max H₀ : ℕ}
    {N_supp : Finset ℕ} {I_H : Finset ℤ} {CR Cd Csm K_c : ℝ}
    (hX_pos : (0 : ℝ) < (X : ℝ)) (hM₀_pos : (0 : ℝ) < (M₀ : ℝ)) (hN₀_pos : (0 : ℝ) < (N₀ : ℝ))
    (hN₀ : 1 ≤ N₀) (hNhi : N_hi < 2 * N₀)
    (hN_sub : N_supp ⊆ Finset.Icc N₀ N_hi)
    (hI_H_eq : I_H = Finset.Icc (1 : ℤ) (H₀ : ℤ) ∪ Finset.Icc (-(H₀ : ℤ)) (-1 : ℤ))
    (hR_ge1 : 1 ≤ R_max) (hR_le : (R_max : ℝ) ≤ CR * Real.sqrt (M₀ : ℝ)) (hR_leX : R_max ≤ X)
    (h2R1_le : ((2 * R_max + 1 : ℕ) : ℝ) ≤ 3 * CR * Real.sqrt (M₀ : ℝ))
    (hH₀_ge1 : 1 ≤ H₀) (hH₀_le : (H₀ : ℝ) ≤ 16 * K_c * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ))
    (h4HN_leX : 4 * H₀ * N₀ ≤ X)
    (hCR1 : 1 ≤ CR) (hCd : 0 < Cd) (hCsm : 0 < Csm) (hKc : 0 < K_c)
    (hcard_N : (N_supp.card : ℝ) ≤ (N₀ : ℝ)) (hcard_H : (I_H.card : ℝ) = 2 * (H₀ : ℝ))
    (hM34 : Real.sqrt (M₀ : ℝ) * Real.sqrt (Real.sqrt (M₀ : ℝ)) = (M₀ : ℝ) ^ (3 / 4 : ℝ))
    (hdiv_leX : ∀ t : ℕ, 1 ≤ t → t ≤ X → (t.divisors.card : ℝ) ≤ Cd * (X : ℝ) ^ (1 / 100000 : ℝ))
    (hsm_cond : ∀ n₁ ∈ N_supp, ∀ n₂ ∈ N_supp, ∀ p ∈ (n₁ * n₂).primeFactors, R_max < p ^ (11999 + 1))
    (hsm_pow : ∀ n₁ ∈ N_supp, ∀ n₂ ∈ N_supp, (((11999 + 1) ^ (n₁ * n₂).primeFactors.card : ℕ) : ℝ) ≤ Csm) :
    ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
      ∑ s ∈ Finset.Icc 1 R_max,
        (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
          ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) ≤
      (3 * CR * CR * Cd * (4 * (16 * K_c) * Cd ^ 2)) *
        ((M₀ : ℝ) * (M₀ : ℝ) * (N₀ : ℝ) ^ 2 / (X : ℝ) ^ (9995 / 10000 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ)) +
      (3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (4 * (16 * K_c) ^ 2)) *
        ((N₀ : ℝ) ^ 2 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 * ((M₀ : ℝ) ^ (3 / 4 : ℝ)) * (X : ℝ) ^ (2 / 100000 : ℝ)) := by
  have hsplit0 : ∀ n₁ ∈ N_supp, ∀ n₂ ∈ N_supp, ∀ h₁ ∈ I_H, ∀ h₂ ∈ I_H,
      ∑ s ∈ Finset.Icc 1 R_max,
        (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
          ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) ≤
      (if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then
        3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)
       else
        3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ)) := by
    intro n₁ hn₁ n₂ hn₂ h₁ hh₁ h₂ hh₂
    have hn₁I := Finset.mem_Icc.mp (hN_sub hn₁)
    have hn₂I := Finset.mem_Icc.mp (hN_sub hn₂)
    by_cases hdiag : h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ)
    · rw [if_pos hdiag]
      have hsub0 : h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ) = 0 := sub_eq_zero.mpr hdiag
      have hpt : ∀ s ∈ Finset.Icc 1 R_max,
          (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
            ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
            Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) ≤
          3 * CR * Real.sqrt (M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ)) := by
        intro s hs
        rw [hsub0, Int.natAbs_zero, Nat.gcd_zero_left]
        have hsp_pos : 0 < coprimePart s (n₁ * n₂) := coprimePart_pos s (n₁ * n₂)
        have hsp_le : coprimePart s (n₁ * n₂) ≤ X :=
          le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hs).1 (coprimePart_dvd (Finset.mem_Icc.mp hs).1 _))
            ((Finset.mem_Icc.mp hs).2.trans hR_leX)
        have hsq0 : Real.sqrt (coprimePart s (n₁ * n₂) : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr (by exact_mod_cast hsp_pos)).ne'
        have hcancel : (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
            ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) * Real.sqrt (coprimePart s (n₁ * n₂) : ℝ) =
            ((2 * R_max + 1 : ℕ) : ℝ) * ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) := by
          field_simp [hsq0]
        rw [hcancel]
        exact mul_le_mul h2R1_le (hdiv_leX _ hsp_pos hsp_le) (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _))
      calc ∑ s ∈ Finset.Icc 1 R_max, _
          ≤ ∑ _s ∈ Finset.Icc 1 R_max, (3 * CR * Real.sqrt (M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ))) :=
            Finset.sum_le_sum hpt
        _ = (R_max : ℝ) * (3 * CR * Real.sqrt (M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (CR * Real.sqrt (M₀ : ℝ)) * (3 * CR * Real.sqrt (M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ))) :=
            mul_le_mul_of_nonneg_right hR_le (by positivity)
        _ = 3 * CR * CR * Cd * (Real.sqrt (M₀ : ℝ) * Real.sqrt (M₀ : ℝ)) * (X : ℝ) ^ (1 / 100000 : ℝ) := by ring
        _ = 3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) := by rw [Real.mul_self_sqrt hM₀_pos.le]
    · rw [if_neg hdiag]
      set Δ : ℕ := (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs
      have hΔ_pos : 1 ≤ Δ := Int.natAbs_pos.mpr (sub_ne_zero.mpr hdiag)
      have hΔ_leX : Δ ≤ X := by
        have hh1 : h₁.natAbs ≤ H₀ := by
          rw [hI_H_eq] at hh₁; rcases Finset.mem_union.mp hh₁ with h | h <;> rw [Finset.mem_Icc] at h <;> omega
        have hh2 : h₂.natAbs ≤ H₀ := by
          rw [hI_H_eq] at hh₂; rcases Finset.mem_union.mp hh₂ with h | h <;> rw [Finset.mem_Icc] at h <;> omega
        have h1 : Δ ≤ h₁.natAbs * n₂ + h₂.natAbs * n₁ := by
          dsimp only [Δ]
          have ht := Int.natAbs_sub_le (h₁ * (n₂ : ℤ)) (h₂ * (n₁ : ℤ))
          simpa [Int.natAbs_mul, Int.natAbs_natCast] using ht
        have h2 : h₁.natAbs * n₂ + h₂.natAbs * n₁ ≤ 4 * H₀ * N₀ := by
          have ha := Nat.mul_le_mul hh1 (le_trans hn₂I.2 hNhi.le)
          have hb := Nat.mul_le_mul hh2 (le_trans hn₁I.2 hNhi.le)
          calc h₁.natAbs * n₂ + h₂.natAbs * n₁ ≤ H₀ * (2 * N₀) + H₀ * (2 * N₀) := Nat.add_le_add ha hb
            _ = 4 * H₀ * N₀ := by ring
        exact (h1.trans h2).trans h4HN_leX
      have hsm := (sum_smooth_decomp_bounds hR_ge1 (Nat.mul_pos (by omega) (by omega)) (hsm_cond n₁ hn₁ n₂ hn₂)).2 Δ hΔ_pos
      have hpt : ∀ s ∈ Finset.Icc 1 R_max,
          (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
            ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
            Real.sqrt (Nat.gcd Δ (coprimePart s (n₁ * n₂)) : ℝ) ≤
          (3 * CR * Real.sqrt (M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ))) *
            (Real.sqrt (Nat.gcd Δ (coprimePart s (n₁ * n₂)) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) := by
        intro s hs
        have hsp_pos := coprimePart_pos s (n₁ * n₂)
        have hsp_le : coprimePart s (n₁ * n₂) ≤ X :=
          le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hs).1 (coprimePart_dvd (Finset.mem_Icc.mp hs).1 _))
            ((Finset.mem_Icc.mp hs).2.trans hR_leX)
        have hrew : (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
            ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
            Real.sqrt (Nat.gcd Δ (coprimePart s (n₁ * n₂)) : ℝ) =
            (((2 * R_max + 1 : ℕ) : ℝ) * ((coprimePart s (n₁ * n₂)).divisors.card : ℝ)) *
            (Real.sqrt (Nat.gcd Δ (coprimePart s (n₁ * n₂)) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h2R1_le (hdiv_leX _ hsp_pos hsp_le) (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)))
          (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hsqR : Real.sqrt (R_max : ℝ) ≤ Real.sqrt CR * Real.sqrt (Real.sqrt (M₀ : ℝ)) := by
        rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hR_le
      calc ∑ s ∈ Finset.Icc 1 R_max, _
          ≤ (3 * CR * Real.sqrt (M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ))) *
              ∑ s ∈ Finset.Icc 1 R_max, Real.sqrt (Nat.gcd Δ (coprimePart s (n₁ * n₂)) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ (3 * CR * Real.sqrt (M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ))) *
              (Csm * (2 * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ)) * (Real.sqrt CR * Real.sqrt (Real.sqrt (M₀ : ℝ))))) := by
            refine mul_le_mul_of_nonneg_left (hsm.trans ?_) (by positivity)
            exact mul_le_mul (hsm_pow n₁ hn₁ n₂ hn₂)
              (mul_le_mul (mul_le_mul_of_nonneg_left (hdiv_leX Δ hΔ_pos hΔ_leX) (by norm_num)) hsqR (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = 3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) *
              (Real.sqrt (M₀ : ℝ) * Real.sqrt (Real.sqrt (M₀ : ℝ))) *
              ((X : ℝ) ^ (1 / 100000 : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) := by ring
        _ = 3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ) := by
            rw [hM34, ← Real.rpow_add hX_pos]; norm_num
  have hdiag_cnt :
      (((N_supp ×ˢ N_supp) ×ˢ (I_H ×ˢ I_H)).filter (fun q => q.2.1 * (q.1.2 : ℤ) = q.2.2 * (q.1.1 : ℤ))).card ≤
      2 * ∑ t ∈ Finset.Icc 1 (2 * H₀ * N₀), t.divisors.card ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (diag_quad_count_le hN₀ hNhi hH₀_ge1)
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨?_, hq.2⟩
    have hm := Finset.mem_product.mp hq.1
    have h12 := Finset.mem_product.mp hm.1
    rw [hI_H_eq] at hm
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hN_sub h12.1, hN_sub h12.2⟩, hm.2⟩
  have hdiag_cntR :
      ((((N_supp ×ˢ N_supp) ×ˢ (I_H ×ˢ I_H)).filter (fun q => q.2.1 * (q.1.2 : ℤ) = q.2.2 * (q.1.1 : ℤ))).card : ℝ) ≤
      4 * (16 * K_c) * Cd ^ 2 * ((M₀ : ℝ) * (N₀ : ℝ) ^ 2 / (X : ℝ) ^ (9995 / 10000 : ℝ)) * (X : ℝ) ^ (2 / 100000 : ℝ) := by
    have hc : ((((N_supp ×ˢ N_supp) ×ˢ (I_H ×ˢ I_H)).filter (fun q => q.2.1 * (q.1.2 : ℤ) = q.2.2 * (q.1.1 : ℤ))).card : ℝ) ≤
        2 * ∑ t ∈ Finset.Icc 1 (2 * H₀ * N₀), ((t.divisors.card : ℝ) ^ 2) := by
      have h1 : (((((N_supp ×ˢ N_supp) ×ˢ (I_H ×ˢ I_H)).filter (fun q => q.2.1 * (q.1.2 : ℤ) = q.2.2 * (q.1.1 : ℤ))).card : ℕ) : ℝ) ≤
          ((2 * ∑ t ∈ Finset.Icc 1 (2 * H₀ * N₀), t.divisors.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast hdiag_cnt
      simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using h1
    have ht_bd : ∑ t ∈ Finset.Icc 1 (2 * H₀ * N₀), ((t.divisors.card : ℝ) ^ 2) ≤
        ((2 * H₀ * N₀ : ℕ) : ℝ) * (Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ)) := by
      have hpt : ∀ t ∈ Finset.Icc 1 (2 * H₀ * N₀), ((t.divisors.card : ℝ) ^ 2) ≤ Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) := by
        intro t ht
        have htI := Finset.mem_Icc.mp ht
        have htX : t ≤ X := htI.2.trans (le_trans (Nat.mul_le_mul_right N₀ (Nat.mul_le_mul_right H₀ (by norm_num))) h4HN_leX)
        have hd := hdiv_leX t htI.1 htX
        calc (t.divisors.card : ℝ) ^ 2 ≤ (Cd * (X : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
          _ = Cd ^ 2 * ((X : ℝ) ^ (1 / 100000 : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) := by ring
          _ = Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      calc ∑ t ∈ Finset.Icc 1 (2 * H₀ * N₀), _ ≤ ∑ _t ∈ Finset.Icc 1 (2 * H₀ * N₀), (Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = ((2 * H₀ * N₀ : ℕ) : ℝ) * _ := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc _ ≤ 2 * (((2 * H₀ * N₀ : ℕ) : ℝ) * (Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ))) :=
          hc.trans (mul_le_mul_of_nonneg_left ht_bd (by norm_num))
      _ = 4 * (H₀ : ℝ) * (N₀ : ℝ) * Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) := by push_cast; ring
      _ ≤ 4 * (16 * K_c * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ)) * (N₀ : ℝ) * Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hH₀_le (by norm_num : (0 : ℝ) ≤ 4)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hN₀_pos.le) (by positivity)) (by positivity)
      _ = _ := by ring
  calc ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H, _
      ≤ ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
          (if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then 3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) else 0) +
        ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
          (3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ =>
          Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => (hsplit0 n₁ hn₁ n₂ hn₂ h₁ hh₁ h₂ hh₂).trans ?_
        split_ifs
        · linarith [show (0 : ℝ) ≤ 3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ) by positivity]
        · linarith
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · have hsum_diag :
              ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
                (if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then 3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) else 0) =
              ((((N_supp ×ˢ N_supp) ×ˢ (I_H ×ˢ I_H)).filter (fun q => q.2.1 * (q.1.2 : ℤ) = q.2.2 * (q.1.1 : ℤ))).card : ℝ) *
                (3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) := by
            have h2 : ∑ p ∈ N_supp ×ˢ N_supp, ∑ h ∈ I_H ×ˢ I_H,
                (if h.1 * (p.2 : ℤ) = h.2 * (p.1 : ℤ) then 3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) else 0) =
                ∑ q ∈ (N_supp ×ˢ N_supp) ×ˢ (I_H ×ˢ I_H),
                (if q.2.1 * (q.1.2 : ℤ) = q.2.2 * (q.1.1 : ℤ) then 3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) else 0) :=
              (Finset.sum_product' _ _ _).symm
            have h1 : ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h ∈ I_H ×ˢ I_H,
                (if h.1 * (n₂ : ℤ) = h.2 * (n₁ : ℤ) then 3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) else 0) =
                ∑ p ∈ N_supp ×ˢ N_supp, ∑ h ∈ I_H ×ˢ I_H,
                (if h.1 * (p.2 : ℤ) = h.2 * (p.1 : ℤ) then 3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) else 0) :=
              (Finset.sum_product' _ _ _).symm
            have h0 : ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
                (if h₁ * (n₂ : ℤ) = h₂ * (n₁ : ℤ) then 3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) else 0) =
                ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h ∈ I_H ×ˢ I_H,
                (if h.1 * (n₂ : ℤ) = h.2 * (n₁ : ℤ) then 3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.sum_product' _ _ _).symm
            rw [h0, h1, h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hsum_diag]
          calc _ ≤ (4 * (16 * K_c) * Cd ^ 2 * ((M₀ : ℝ) * (N₀ : ℝ) ^ 2 / (X : ℝ) ^ (9995 / 10000 : ℝ)) * (X : ℝ) ^ (2 / 100000 : ℝ)) *
                (3 * CR * CR * Cd * (M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) :=
              mul_le_mul_of_nonneg_right hdiag_cntR (by positivity)
            _ = (3 * CR * CR * Cd * (4 * (16 * K_c) * Cd ^ 2)) *
                ((M₀ : ℝ) * (M₀ : ℝ) * (N₀ : ℝ) ^ 2 / (X : ℝ) ^ (9995 / 10000 : ℝ) *
                  ((X : ℝ) ^ (2 / 100000 : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ))) := by ring
            _ = _ := by rw [← Real.rpow_add hX_pos]; norm_num
        · simp only [Finset.sum_const, nsmul_eq_mul, hcard_H]
          have hcard_prod : (N_supp.card : ℝ) * ((N_supp.card : ℝ) * (2 * (H₀ : ℝ) * (2 * (H₀ : ℝ)))) ≤
              (4 * (16 * K_c) ^ 2) * ((N₀ : ℝ) ^ 2 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2) := by
            have hN2 : (N_supp.card : ℝ) * (N_supp.card : ℝ) ≤ (N₀ : ℝ) ^ 2 := by
              rw [sq]; exact mul_le_mul hcard_N hcard_N (Nat.cast_nonneg _) hN₀_pos.le
            have hH2 : (H₀ : ℝ) * (H₀ : ℝ) ≤ (16 * K_c) ^ 2 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 :=
              (mul_le_mul hH₀_le hH₀_le (by positivity) (by positivity)).trans_eq (by ring)
            have hmul := mul_le_mul hN2 (mul_le_mul_of_nonneg_left hH2 (by norm_num : (0 : ℝ) ≤ 4)) (by positivity) (by positivity)
            linarith
          have hrew : (N_supp.card : ℝ) * ((N_supp.card : ℝ) * (2 * (H₀ : ℝ) * (2 * (H₀ : ℝ) *
              (3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ))))) =
              ((N_supp.card : ℝ) * ((N_supp.card : ℝ) * (2 * (H₀ : ℝ) * (2 * (H₀ : ℝ))))) *
              (3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ)) := by ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_right hcard_prod (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 400000 in
private lemma large_block_kne0_sum_bound {X M₀ N₀ N_hi R_max H₀ : ℕ}
    {N_supp : Finset ℕ} {I_H : Finset ℤ} {CR Cd Csm Csix Clog K_c : ℝ}
    (hX_pos : (0 : ℝ) < (X : ℝ)) (hN₀_pos : (0 : ℝ) < (N₀ : ℝ))
    (hN₀ : 1 ≤ N₀) (hNhi : N_hi < 2 * N₀)
    (hN_sub : N_supp ⊆ Finset.Icc N₀ N_hi)
    (hR_ge1 : 1 ≤ R_max) (hR_leX : R_max ≤ X) (hRN2_leX : R_max * (2 * N₀) ^ 2 ≤ X)
    (hH₀_le : (H₀ : ℝ) ≤ 16 * K_c * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ))
    (hCR1 : 1 ≤ CR) (hCd : 0 < Cd) (hCsm : 0 < Csm) (hCsix : 0 < Csix) (hCsix_eq : Csix = (6 : ℝ) ^ (3360 : ℕ))
    (hClog : 0 < Clog) (hKc : 0 < K_c)
    (hcard_N : (N_supp.card : ℝ) ≤ (N₀ : ℝ)) (hcard_H : (I_H.card : ℝ) = 2 * (H₀ : ℝ))
    (hR32 : (R_max : ℝ) * Real.sqrt (R_max : ℝ) ≤ CR * Real.sqrt CR * (M₀ : ℝ) ^ (3 / 4 : ℝ))
    (hdiv_leX : ∀ t : ℕ, 1 ≤ t → t ≤ X → (t.divisors.card : ℝ) ≤ Cd * (X : ℝ) ^ (1 / 100000 : ℝ))
    (hlog_leX : ∀ t : ℕ, 1 ≤ t → t ≤ X → Real.log (t : ℝ) + 1 ≤ (Clog + 1) * (X : ℝ) ^ (1 / 100000 : ℝ))
    (hpf_le : ∀ n ∈ N_supp, n.primeFactors.card ≤ 1680)
    (hsm_cond : ∀ n₁ ∈ N_supp, ∀ n₂ ∈ N_supp, ∀ p ∈ (n₁ * n₂).primeFactors, R_max < p ^ (11999 + 1))
    (hsm_pow : ∀ n₁ ∈ N_supp, ∀ n₂ ∈ N_supp, (((11999 + 1) ^ (n₁ * n₂).primeFactors.card : ℕ) : ℝ) ≤ Csm) :
    ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
      ∑ s ∈ Finset.Icc 1 R_max,
        ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
          (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
          (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
          Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ)) ≤
      (Cd ^ 2 * Csix * (Clog + 1) * (2 * Csm * CR * Real.sqrt CR) * (4 * (16 * K_c) ^ 2)) *
        ((N₀ : ℝ) ^ 3 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 * ((M₀ : ℝ) ^ (3 / 4 : ℝ)) * (X : ℝ) ^ (3 / 100000 : ℝ)) := by
  have hterm2 : ∀ n₁ ∈ N_supp, ∀ n₂ ∈ N_supp,
      ∑ s ∈ Finset.Icc 1 R_max,
        ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
          (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
          (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
          Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ)) ≤
      Cd ^ 2 * Csix * (Clog + 1) * (2 * Csm * CR * Real.sqrt CR) *
        (N₀ : ℝ) * (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ) := by
    intro n₁ hn₁ n₂ hn₂
    have hn₁I := Finset.mem_Icc.mp (hN_sub hn₁)
    have hn₂I := Finset.mem_Icc.mp (hN_sub hn₂)
    have hsqN : Real.sqrt ((n₁ * n₂ : ℕ) : ℝ) ≤ 2 * (N₀ : ℝ) := by
      have h1 : ((n₁ * n₂ : ℕ) : ℝ) ≤ (2 * (N₀ : ℝ)) ^ 2 := by
        have : n₁ * n₂ ≤ (2 * N₀) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (le_trans hn₁I.2 hNhi.le) (le_trans hn₂I.2 hNhi.le)
        have hcast : ((n₁ * n₂ : ℕ) : ℝ) ≤ (((2 * N₀) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
        simpa [Nat.cast_pow, Nat.cast_mul] using hcast
      calc Real.sqrt ((n₁ * n₂ : ℕ) : ℝ) ≤ Real.sqrt ((2 * (N₀ : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * (N₀ : ℝ) := Real.sqrt_sq (by positivity)
    have hsm1 := (sum_smooth_decomp_bounds hR_ge1 (Nat.mul_pos (by omega) (by omega)) (hsm_cond n₁ hn₁ n₂ hn₂)).1
    have hpt : ∀ s ∈ Finset.Icc 1 R_max,
        ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
          (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
          (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
          Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ)) ≤
        (Cd ^ 2 * Csix * (Clog + 1) * (2 * (N₀ : ℝ)) * (X : ℝ) ^ (3 / 100000 : ℝ)) *
          Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3)) := by
      intro s hs
      have hsI := Finset.mem_Icc.mp hs
      have hsp_pos := coprimePart_pos s (n₁ * n₂)
      have hsp_le : coprimePart s (n₁ * n₂) ≤ X :=
        le_trans (Nat.le_of_dvd hsI.1 (coprimePart_dvd hsI.1 _)) (hsI.2.trans hR_leX)
      have hd_sq : ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 ≤ Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) := by
        calc _ ≤ (Cd * (X : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_leX _ hsp_pos hsp_le) 2
          _ = Cd ^ 2 * ((X : ℝ) ^ (1 / 100000 : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) := by ring
          _ = Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      have hsix : (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) ≤ Csix := by
        have h1 : (coprimePart n₁ (s * n₂)).primeFactors.card ≤ 1680 :=
          le_trans (Finset.card_le_card (Nat.primeFactors_mono (coprimePart_dvd (by omega) _) (by omega))) (hpf_le n₁ hn₁)
        have h2 : (coprimePart n₂ (s * n₁)).primeFactors.card ≤ 1680 :=
          le_trans (Finset.card_le_card (Nat.primeFactors_mono (coprimePart_dvd (by omega) _) (by omega))) (hpf_le n₂ hn₂)
        rw [hCsix_eq]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hq_pos : 1 ≤ s * Nat.lcm n₁ n₂ := Nat.mul_pos hsI.1 (Nat.lcm_pos (by omega) (by omega))
      have hq_leX : s * Nat.lcm n₁ n₂ ≤ X := by
        have hlcm : Nat.lcm n₁ n₂ ≤ n₁ * n₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul n₁ n₂)
        have h1 : s * Nat.lcm n₁ n₂ ≤ R_max * (2 * N₀) ^ 2 :=
          Nat.mul_le_mul hsI.2 (hlcm.trans (by rw [sq]; exact Nat.mul_le_mul (le_trans hn₁I.2 hNhi.le) (le_trans hn₂I.2 hNhi.le)))
        exact h1.trans hRN2_leX
      have hlg := hlog_leX (s * Nat.lcm n₁ n₂) hq_pos hq_leX
      rw [Real.sqrt_mul (by positivity)]
      have hprod : ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
          (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
          (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) * Real.sqrt ((n₁ * n₂ : ℕ) : ℝ) ≤
          Cd ^ 2 * Csix * (Clog + 1) * (2 * (N₀ : ℝ)) * (X : ℝ) ^ (3 / 100000 : ℝ) := by
        have hlog_nn : 0 ≤ Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pos)
        have hA := mul_le_mul hd_sq hsix (pow_nonneg (by norm_num) _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hX_pos.le _))
        have hB := mul_le_mul hA hlg (by linarith) (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hX_pos.le _)) hCsix.le)
        have hC := mul_le_mul hB hsqN (Real.sqrt_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hX_pos.le _)) hCsix.le)
            (mul_nonneg (by linarith) (Real.rpow_nonneg hX_pos.le _)))
        refine hC.trans_eq ?_
        have hx3 : (X : ℝ) ^ (2 / 100000 : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) = (X : ℝ) ^ (3 / 100000 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        linear_combination (Cd ^ 2 * Csix * (Clog + 1) * (2 * (N₀ : ℝ))) * hx3
      have hrew : ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
          (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
          (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
          (Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3)) * Real.sqrt ((n₁ * n₂ : ℕ) : ℝ)) =
          (((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
          (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
          (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) * Real.sqrt ((n₁ * n₂ : ℕ) : ℝ)) *
          Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _)
    calc ∑ s ∈ Finset.Icc 1 R_max, _
        ≤ (Cd ^ 2 * Csix * (Clog + 1) * (2 * (N₀ : ℝ)) * (X : ℝ) ^ (3 / 100000 : ℝ)) *
            ∑ s ∈ Finset.Icc 1 R_max, Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ (Cd ^ 2 * Csix * (Clog + 1) * (2 * (N₀ : ℝ)) * (X : ℝ) ^ (3 / 100000 : ℝ)) *
            (Csm * (CR * Real.sqrt CR * (M₀ : ℝ) ^ (3 / 4 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (hsm1.trans ?_) (by positivity)
          exact mul_le_mul (hsm_pow n₁ hn₁ n₂ hn₂) hR32 (by positivity) (by positivity)
      _ = _ := by ring
  calc ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H, _
      ≤ ∑ _n₁ ∈ N_supp, ∑ _n₂ ∈ N_supp, ∑ _h₁ ∈ I_H, ∑ _h₂ ∈ I_H,
          (Cd ^ 2 * Csix * (Clog + 1) * (2 * Csm * CR * Real.sqrt CR) *
            (N₀ : ℝ) * (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ)) :=
        Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ =>
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hterm2 n₁ hn₁ n₂ hn₂
    _ = ((N_supp.card : ℝ) * ((N_supp.card : ℝ) * (2 * (H₀ : ℝ) * (2 * (H₀ : ℝ))))) *
          (Cd ^ 2 * Csix * (Clog + 1) * (2 * Csm * CR * Real.sqrt CR) *
            (N₀ : ℝ) * (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard_H]; ring
    _ ≤ ((4 * (16 * K_c) ^ 2) * ((N₀ : ℝ) ^ 2 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2)) *
          (Cd ^ 2 * Csix * (Clog + 1) * (2 * Csm * CR * Real.sqrt CR) *
            (N₀ : ℝ) * (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hN2 : (N_supp.card : ℝ) * (N_supp.card : ℝ) ≤ (N₀ : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul hcard_N hcard_N (Nat.cast_nonneg _) hN₀_pos.le
        have hH2 : (H₀ : ℝ) * (H₀ : ℝ) ≤ (16 * K_c) ^ 2 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 :=
          (mul_le_mul hH₀_le hH₀_le (by positivity) (by positivity)).trans_eq (by ring)
        have hmul := mul_le_mul hN2 (mul_le_mul_of_nonneg_left hH2 (by norm_num : (0 : ℝ) ≤ 4)) (by positivity) (by positivity)
        linarith
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- Core summation of the right-hand side of `dyadic_large_block_cs_bound` on a large dyadic block
(`M₀ ≤ X^{9985/10000}`, `N₀ ≤ X^{835/10000}`, `X^{9995/10000} ≤ M₀ * N₀`), yielding `≤ C * X^{9998/10000}`
for the smoothed remainder sum on the block. -/
theorem dyadic_large_block_smoothed_bound (g : QuadPoly) (hb : Even g.b) :
    ∃ (X₀ : ℕ) (C : ℝ), (10 ^ 8 : ℕ) ≤ X₀ ∧ 0 < C ∧
    ∀ (X M₀ M_hi N₀ N_hi : ℕ) (α β : ℕ → ℝ),
      X₀ ≤ X →
      1 ≤ M₀ → M_hi < 2 * M₀ → (M₀ : ℝ) ≤ (X : ℝ) ^ (9985 / 10000 : ℝ) →
      1 ≤ N₀ → N_hi < 2 * N₀ → (N₀ : ℝ) ≤ (X : ℝ) ^ (835 / 10000 : ℝ) →
      (X : ℝ) ^ (9995 / 10000 : ℝ) ≤ (M₀ : ℝ) * (N₀ : ℝ) →
      (∀ m, |α m| ≤ 1) → (∀ n, |β n| ≤ 1) →
      (∀ m, α m ≠ 0 → Squarefree m ∧ Nat.Coprime m g.badMod) →
      (∀ n, β n ≠ 0 → Squarefree n ∧ Nat.Coprime n g.badMod ∧
        ∀ p ∈ n.primeFactors, (X : ℝ) ^ (1 / 20000 : ℝ) ≤ (p : ℝ)) →
      let K : ℕ := 40000
      let L : ℕ := ⌊(X : ℝ) ^ (9996 / 10000 : ℝ) / (2 * (K : ℝ))⌋₊
      |∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          α m * β n * (smoothQuadCount g K L X (m * n) -
            (X : ℝ) * (g.rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ))
        else 0| ≤ C * (X : ℝ) ^ (9998 / 10000 : ℝ) := by
  obtain ⟨C_Q, hCQ1, hform⟩ := exists_form_param_inj g hb
  obtain ⟨Cd, hCd, hdiv⟩ := divisors_card_le_rpow (ε := (1 / 100000 : ℝ)) (by norm_num)
  obtain ⟨Clog, hClog, hlog_bd⟩ := log_pow_le_const_rpow (A := 1) (δ := (1 / 100000 : ℝ)) (by norm_num) (by norm_num)
  let C_thr : ℝ := max (2 * ((|g.disc|.toNat + g.a : ℕ) : ℝ) + 10)
    (max (C_Q * Real.sqrt ((2 * g.a : ℕ) : ℝ) + 10) (64 * 40000 + 10))
  obtain ⟨X₀, hX₀_ge, hX₀⟩ := exists_nat_rpow_gt C_thr (α := (1 / 20000 : ℝ)) (by norm_num)
  let CQ_tv : ℝ := 4 * (2 * (|g.disc| : ℝ) + (g.b.natAbs : ℝ) + 1) * C_Q * Real.sqrt ((2 * g.a : ℕ) : ℝ)
  let CR : ℝ := C_Q * Real.sqrt ((2 * g.a : ℕ) : ℝ)
  let CV : ℝ := 1 + 16 * CR * CQ_tv ^ 2 * (1 + 2 * Real.pi * (128 * 40000 + 16 * 40000))
  obtain ⟨Csm, hCsm_pos, hCsm_eq⟩ : ∃ c : ℝ, 0 < c ∧ c = (12000 : ℝ) ^ (3360 : ℕ) := ⟨_, by positivity, rfl⟩
  obtain ⟨Csix, hCsix_pos, hCsix_eq⟩ : ∃ c : ℝ, 0 < c ∧ c = (6 : ℝ) ^ (3360 : ℕ) := ⟨_, by positivity, rfl⟩
  let Cform : ℝ := ((BinQuad.reducedForms g.disc).card : ℝ) + 1
  let K_c : ℝ := 40000
  let C_sq : ℝ := Cform * Cd ^ 3 * (2 * CV) * (
    (3 * CR * CR * Cd * (4 * (16 * K_c) * Cd ^ 2)) +
    (3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (4 * (16 * K_c) ^ 2)) +
    (Cd ^ 2 * Csix * (Clog + 1) * (2 * Csm * CR * Real.sqrt CR) * (4 * (16 * K_c) ^ 2)))
  refine ⟨X₀, Real.sqrt C_sq + 5, hX₀_ge, add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by norm_num), ?_⟩
  intro X M₀ M_hi N₀ N_hi α β hX hM₀ hMhi hM₀_hi hN₀ hNhi hN₀_hi hMN_lo hα hβ hα_sf hβ_sf K L
  have hX_ge8 : (10 ^ 8 : ℕ) ≤ X := le_trans hX₀_ge hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hthr : C_thr < (X : ℝ) ^ (1 / 20000 : ℝ) := hX₀ X hX
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hMN_hi : (M₀ : ℝ) * (N₀ : ℝ) ≤ (X : ℝ) ^ (1082 / 1000 : ℝ) := by
    calc (M₀ : ℝ) * (N₀ : ℝ) ≤ (X : ℝ) ^ (9985 / 10000 : ℝ) * (X : ℝ) ^ (835 / 10000 : ℝ) :=
          mul_le_mul hM₀_hi hN₀_hi (by positivity) (by positivity)
      _ = (X : ℝ) ^ (1082 / 1000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
  have hMN_lo999 : (X : ℝ) ^ (999 / 1000 : ℝ) ≤ (M₀ : ℝ) * (N₀ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)).trans hMN_lo
  have hM₀_lo : (X : ℝ) ^ (916 / 1000 : ℝ) ≤ (M₀ : ℝ) := by
    have hmul : (X : ℝ) ^ (916 / 1000 : ℝ) * (N₀ : ℝ) ≤ (M₀ : ℝ) * (N₀ : ℝ) := by
      calc (X : ℝ) ^ (916 / 1000 : ℝ) * (N₀ : ℝ)
          ≤ (X : ℝ) ^ (916 / 1000 : ℝ) * (X : ℝ) ^ (835 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left hN₀_hi (by positivity)
        _ = (X : ℝ) ^ (9995 / 10000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ (M₀ : ℝ) * (N₀ : ℝ) := hMN_lo
    exact le_of_mul_le_mul_right hmul hN₀_pos
  have hM₀_disc : |g.disc| < (M₀ : ℤ) := by
    have h1 : ((|g.disc| : ℤ) : ℝ) + 1 < (X : ℝ) ^ (1 / 20000 : ℝ) := by
      have hct : 2 * ((|g.disc|.toNat + g.a : ℕ) : ℝ) + 10 ≤ C_thr := le_max_left _ _
      have hdn : ((|g.disc| : ℤ) : ℝ) ≤ ((|g.disc|.toNat : ℕ) : ℝ) := by
        have : |g.disc| ≤ ((|g.disc|.toNat : ℕ) : ℤ) := by omega
        exact_mod_cast this
      have hga_nn : (0 : ℝ) ≤ (g.a : ℝ) := by positivity
      have hdn_nn : (0 : ℝ) ≤ ((|g.disc|.toNat : ℕ) : ℝ) := by positivity
      push_cast at hct; linarith
    have h2 : (X : ℝ) ^ (1 / 20000 : ℝ) ≤ (X : ℝ) ^ (916 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hR : ((|g.disc| : ℤ) : ℝ) < (M₀ : ℝ) := by linarith
    exact_mod_cast hR
  -- Truncate Fourier sum via fourier_tail_block_bound
  let H₀ : ℕ := ⌈8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ)⌉₊
  let I_H : Finset ℤ := Finset.Icc (1 : ℤ) (H₀ : ℤ) ∪ Finset.Icc (-(H₀ : ℤ)) (-1 : ℤ)
  have htail := fourier_tail_block_bound g hX_ge8 hM₀ hMhi hN₀ hNhi hMN_hi hMN_lo999 α β hα hβ
  have hI_H_disj : Disjoint (Finset.Icc (1 : ℤ) (H₀ : ℤ)) (Finset.Icc (-(H₀ : ℤ)) (-1 : ℤ)) := by
    rw [Finset.disjoint_left]; intro h h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hH₀_ge1 : 1 ≤ H₀ := by
    refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
    have hge : 8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) ≤ (H₀ : ℝ) :=
      Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hge
    have hpos : (0 : ℝ) < 8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) := by
      dsimp only [K]; positivity
    linarith
  have hH₀_le : (H₀ : ℝ) ≤ 16 * K_c * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) := by
    have h1 : 8 * K_c ≤ 8 * K_c * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hMN_lo (by dsimp only [K_c]; norm_num)
    have hceil : (H₀ : ℝ) < 8 * K_c * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) + 1 := by
      have hc := Nat.ceil_lt_add_one (a := 8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ)) (by dsimp only [K]; positivity)
      have hKe : (K : ℝ) = K_c := by dsimp only [K, K_c]; norm_num
      dsimp only [H₀]; rwa [hKe] at hc
    have hKc1 : (1 : ℝ) ≤ 8 * K_c := by dsimp only [K_c]; norm_num
    have hdbl : 16 * K_c * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) =
        2 * (8 * K_c * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ)) := by ring
    linarith
  have hKL : 2 * K * L ≤ X := by
    have hfl : (L : ℝ) ≤ (X : ℝ) ^ (9996 / 10000 : ℝ) / (2 * (K : ℝ)) := Nat.floor_le (by dsimp only [K]; positivity)
    have h2KL : ((2 * K * L : ℕ) : ℝ) ≤ (X : ℝ) ^ (9996 / 10000 : ℝ) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hfl (by dsimp only [K]; positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
      have hK0 : (2 * (K : ℝ)) ≠ 0 := by dsimp only [K]; norm_num
      have hcancel : 2 * (K : ℝ) * ((X : ℝ) ^ (9996 / 10000 : ℝ) / (2 * (K : ℝ))) = (X : ℝ) ^ (9996 / 10000 : ℝ) :=
        mul_div_cancel₀ _ hK0
      linarith
    have hleX : (X : ℝ) ^ (9996 / 10000 : ℝ) ≤ (X : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (X : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    exact_mod_cast (h2KL.trans hleX)
  have hβ_n2a : ∀ n, β n ≠ 0 → ∀ Q₀ ∈ BinQuad.reducedForms g.disc, Nat.Coprime n (2 * Q₀.a.natAbs) := by
    intro n hn Q₀ hQ₀
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpn : p ∣ n := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hp2a : p ∣ 2 * Q₀.a.natAbs := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hp_min : (X : ℝ) ^ (1 / 20000 : ℝ) ≤ (p : ℝ) :=
      (hβ_sf n hn).2.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, (hβ_sf n hn).1.ne_zero⟩)
    have hQ_props := BinQuad.mem_reducedForms_iff.mp hQ₀
    have ha_pos : 0 < 2 * Q₀.a.natAbs := by
      have : 0 < Q₀.a.natAbs := Int.natAbs_pos.mpr hQ_props.2.1; omega
    have hp_le : p ≤ 2 * Q₀.a.natAbs := Nat.le_of_dvd ha_pos hp2a
    have ha_le : Q₀.a.natAbs ≤ |g.disc|.toNat := by
      have h1 : (Q₀.a.natAbs : ℤ) ≤ |g.disc| := by rw [← Int.abs_eq_natAbs]; exact hQ_props.2.2.1
      omega
    have hct : 2 * ((|g.disc|.toNat + g.a : ℕ) : ℝ) + 10 ≤ C_thr := le_max_left _ _
    have hp_leR : (p : ℝ) ≤ 2 * ((|g.disc|.toNat + g.a : ℕ) : ℝ) := by
      have : p ≤ 2 * (|g.disc|.toNat + g.a) := by omega
      exact_mod_cast this
    linarith
  obtain ⟨Q_of, M_of, hparam, hinj⟩ := hform hM₀_disc hMhi
  have hCS := dyadic_large_block_cs_bound g hb hCQ1 (by omega : 1 ≤ X) hKL hM₀ hMhi hN₀ hNhi hH₀_ge1
    hM₀_disc α β hα hβ (fun n hn => ⟨(hβ_sf n hn).1, (hβ_sf n hn).2.1⟩) hβ_n2a Q_of M_of hparam hinj
  dsimp only at hCS
  set R_max : ℕ := ⌊C_Q * Real.sqrt (((2 * g.a : ℕ) : ℝ) * (M₀ : ℝ))⌋₊
  set M_supp : Finset ℕ := (Finset.Icc M₀ M_hi).filter (fun m => α m ≠ 0)
  set N_supp : Finset ℕ := (Finset.Icc N₀ N_hi).filter (fun n => β n ≠ 0)
  set V_pair : ℝ := 1 + 2 * ((2 * R_max : ℕ) : ℝ) * (4 * CQ_tv ^ 2 / Real.sqrt (M₀ : ℝ)) *
    (1 + 2 * Real.pi * (((H₀ : ℝ) / (N₀ : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ) + 1)))
  have hCR1 : 1 ≤ CR := by
    dsimp only [CR]
    have h1 : (1 : ℝ) ≤ Real.sqrt ((2 * g.a : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : 1 ≤ 2 * g.a := by have := g.ha; omega
      exact_mod_cast this
    have := mul_le_mul hCQ1 h1 (by norm_num) (by linarith); linarith
  have hCR_lt : CR < (X : ℝ) ^ (1 / 20000 : ℝ) := by
    have : CR + 10 ≤ C_thr := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have h2_lt : (2 : ℝ) < (X : ℝ) ^ (1 / 20000 : ℝ) := by
    have h10 : (10 : ℝ) ≤ C_thr := le_trans (by linarith [show (0 : ℝ) ≤ 2 * ((|g.disc|.toNat + g.a : ℕ) : ℝ) by positivity]) (le_max_left _ _)
    linarith
  have h2M₀_leX : 2 * M₀ ≤ X := by
    have hR : (2 * (M₀ : ℝ)) ≤ (X : ℝ) := by
      calc 2 * (M₀ : ℝ) ≤ (X : ℝ) ^ (1 / 20000 : ℝ) * (X : ℝ) ^ (9985 / 10000 : ℝ) :=
            mul_le_mul h2_lt.le hM₀_hi (by positivity) (by positivity)
        _ = (X : ℝ) ^ (19971 / 20000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast (by simpa [Nat.cast_mul] using hR : ((2 * M₀ : ℕ) : ℝ) ≤ (X : ℝ))
  have h2N₀_leX : 2 * N₀ ≤ X := by
    have hR : (2 * (N₀ : ℝ)) ≤ (X : ℝ) := by
      calc 2 * (N₀ : ℝ) ≤ (X : ℝ) ^ (1 / 20000 : ℝ) * (X : ℝ) ^ (835 / 10000 : ℝ) :=
            mul_le_mul h2_lt.le hN₀_hi (by positivity) (by positivity)
        _ = (X : ℝ) ^ (1671 / 20000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast (by simpa [Nat.cast_mul] using hR : ((2 * N₀ : ℕ) : ℝ) ≤ (X : ℝ))
  have hR_le : (R_max : ℝ) ≤ CR * Real.sqrt (M₀ : ℝ) := by
    calc (R_max : ℝ) ≤ C_Q * Real.sqrt (((2 * g.a : ℕ) : ℝ) * (M₀ : ℝ)) :=
          Nat.floor_le (by positivity)
      _ = CR * Real.sqrt (M₀ : ℝ) := by rw [Real.sqrt_mul (by positivity)]; dsimp only [CR]; ring
  have hR_ge1 : 1 ≤ R_max := by
    refine Nat.le_floor ?_
    rw [Real.sqrt_mul (by positivity)]
    have hsqM : (1 : ℝ) ≤ Real.sqrt (M₀ : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hM₀
    have h := mul_le_mul hCR1 hsqM (by norm_num) (by linarith)
    dsimp only [CR] at h
    have h1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [h1, ← mul_assoc]; linarith
  have h2R1_le : ((2 * R_max + 1 : ℕ) : ℝ) ≤ 3 * CR * Real.sqrt (M₀ : ℝ) := by
    have hsqM : (1 : ℝ) ≤ Real.sqrt (M₀ : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hM₀
    have h1 : (1 : ℝ) ≤ CR * Real.sqrt (M₀ : ℝ) := by have := mul_le_mul hCR1 hsqM (by norm_num) (by linarith); linarith
    push_cast; linarith
  have hR_lt_X6 : (R_max : ℝ) < (X : ℝ) ^ (6 / 10 : ℝ) := by
    have hsqM : Real.sqrt (M₀ : ℝ) ≤ (X : ℝ) ^ (5 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc (M₀ : ℝ) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (9985 / 10000 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hM₀_hi (by norm_num)
        _ = (X : ℝ) ^ (9985 / 20000 : ℝ) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
        _ ≤ (X : ℝ) ^ (5 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    calc (R_max : ℝ) ≤ CR * Real.sqrt (M₀ : ℝ) := hR_le
      _ < (X : ℝ) ^ (1 / 20000 : ℝ) * (X : ℝ) ^ (5 / 10 : ℝ) := by
          have := mul_lt_mul_of_pos_right hCR_lt (Real.sqrt_pos.mpr hM₀_pos)
          exact this.trans_le (mul_le_mul_of_nonneg_left hsqM (by positivity))
      _ = (X : ℝ) ^ (10001 / 20000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      _ ≤ (X : ℝ) ^ (6 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hR_leX : R_max ≤ X := by
    have h1 : (R_max : ℝ) ≤ (X : ℝ) := by
      have h6 : (X : ℝ) ^ (6 / 10 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      rw [Real.rpow_one] at h6; linarith
    exact_mod_cast h1
  have h4HN_leX : 4 * H₀ * N₀ ≤ X := by
    have h64K : (64 * K_c : ℝ) < (X : ℝ) ^ (1 / 20000 : ℝ) := by
      have : 64 * K_c + 10 ≤ C_thr := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hR : ((4 * H₀ * N₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast
      have h1 : (H₀ : ℝ) ≤ 16 * K_c * (X : ℝ) ^ (825 / 10000 : ℝ) := by
        calc (H₀ : ℝ) ≤ 16 * K_c * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) := hH₀_le
          _ ≤ 16 * K_c * (X : ℝ) ^ (1082 / 1000 : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMN_hi (by dsimp only [K_c]; norm_num)) (by positivity)
          _ = 16 * K_c * ((X : ℝ) ^ (1082 / 1000 : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) := by ring
          _ = 16 * K_c * (X : ℝ) ^ (825 / 10000 : ℝ) := by rw [← Real.rpow_sub hX_pos]; norm_num
      calc 4 * (H₀ : ℝ) * (N₀ : ℝ)
          ≤ 4 * (16 * K_c * (X : ℝ) ^ (825 / 10000 : ℝ)) * (X : ℝ) ^ (835 / 10000 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hN₀_hi (by positivity) (by positivity)
        _ = (64 * K_c) * ((X : ℝ) ^ (825 / 10000 : ℝ) * (X : ℝ) ^ (835 / 10000 : ℝ)) := by ring
        _ ≤ (X : ℝ) ^ (1 / 20000 : ℝ) * (X : ℝ) ^ (166 / 1000 : ℝ) := by
            rw [← Real.rpow_add hX_pos]
            refine mul_le_mul h64K.le ?_ (by positivity) (by positivity)
            norm_num
        _ = (X : ℝ) ^ (3321 / 20000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast hR
  have hRN2_leX : R_max * (2 * N₀) ^ 2 ≤ X := by
    have h4lt : (4 : ℝ) < (X : ℝ) ^ (1 / 20000 : ℝ) := by
      have : (10 : ℝ) ≤ C_thr := le_trans (by linarith [show (0 : ℝ) ≤ 2 * ((|g.disc|.toNat + g.a : ℕ) : ℝ) by positivity]) (le_max_left _ _)
      linarith
    have hR : ((R_max * (2 * N₀) ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast
      have hNsq : (2 * (N₀ : ℝ)) ^ 2 ≤ 4 * (X : ℝ) ^ (167 / 1000 : ℝ) := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc (N₀ : ℝ) ^ 2 ≤ ((X : ℝ) ^ (835 / 10000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hN₀_hi 2
          _ = (X : ℝ) ^ (167 / 1000 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      calc (R_max : ℝ) * (2 * (N₀ : ℝ)) ^ 2
          ≤ (X : ℝ) ^ (6 / 10 : ℝ) * (4 * (X : ℝ) ^ (167 / 1000 : ℝ)) :=
            mul_le_mul hR_lt_X6.le hNsq (by positivity) (by positivity)
        _ = 4 * ((X : ℝ) ^ (6 / 10 : ℝ) * (X : ℝ) ^ (167 / 1000 : ℝ)) := by ring
        _ ≤ (X : ℝ) ^ (1 / 20000 : ℝ) * (X : ℝ) ^ (767 / 1000 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; norm_num
            exact mul_le_mul_of_nonneg_right h4lt.le (by positivity)
        _ = (X : ℝ) ^ (15341 / 20000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast hR
  -- Bound V_pair ≤ CV * X^{5/10000}
  have hV_le : V_pair ≤ CV * (X : ℝ) ^ (5 / 10000 : ℝ) := by
    have hX5_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (5 / 10000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    have hH_div_N : (H₀ : ℝ) / (N₀ : ℝ) ≤ 16 * K_c := by
      have h1 : (H₀ : ℝ) / (N₀ : ℝ) ≤ 16 * K_c * (M₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ) := by
        rw [div_le_iff₀ hN₀_pos]
        exact hH₀_le.trans_eq (by ring)
      have hM_le : (M₀ : ℝ) ≤ (X : ℝ) ^ (9995 / 10000 : ℝ) :=
        hM₀_hi.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
      have h2 : 16 * K_c * (M₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ) ≤ 16 * K_c := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hM_le (by dsimp only [K_c]; norm_num)
      exact h1.trans h2
    have hHX_MN : ((H₀ : ℝ) / (N₀ : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ)) ≤ 128 * K_c * (X : ℝ) ^ (5 / 10000 : ℝ) := by
      have hrew : ((H₀ : ℝ) / (N₀ : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ)) = (H₀ : ℝ) * (8 * (X : ℝ) / ((M₀ : ℝ) * (N₀ : ℝ))) := by ring
      rw [hrew]
      calc (H₀ : ℝ) * (8 * (X : ℝ) / ((M₀ : ℝ) * (N₀ : ℝ)))
          ≤ (16 * K_c * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ)) * (8 * (X : ℝ) / ((M₀ : ℝ) * (N₀ : ℝ))) :=
            mul_le_mul_of_nonneg_right hH₀_le (by positivity)
        _ = 128 * K_c * ((X : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) := by
            field_simp [hM₀_pos.ne', hN₀_pos.ne']; ring
        _ = 128 * K_c * (X : ℝ) ^ (5 / 10000 : ℝ) := by
            conv_lhs => rhs; lhs; rw [← Real.rpow_one (X : ℝ)]
            rw [← Real.rpow_sub hX_pos]; norm_num
    have h2R_sq : ((2 * R_max : ℕ) : ℝ) / Real.sqrt (M₀ : ℝ) ≤ 2 * CR := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hM₀_pos)]; push_cast; linarith
    have hbracket : 1 + 2 * Real.pi * (((H₀ : ℝ) / (N₀ : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ) + 1)) ≤
        (1 + 2 * Real.pi * (128 * K_c + 16 * K_c)) * (X : ℝ) ^ (5 / 10000 : ℝ) := by
      have hmul : ((H₀ : ℝ) / (N₀ : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ) + 1) ≤ (128 * K_c + 16 * K_c) * (X : ℝ) ^ (5 / 10000 : ℝ) := by
        rw [mul_add, mul_one]
        have h16 : (H₀ : ℝ) / (N₀ : ℝ) ≤ (16 * K_c) * (X : ℝ) ^ (5 / 10000 : ℝ) :=
          hH_div_N.trans (le_mul_of_one_le_right (by dsimp only [K_c]; norm_num) hX5_ge1)
        linarith
      have := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    have hpre : 2 * ((2 * R_max : ℕ) : ℝ) * (4 * CQ_tv ^ 2 / Real.sqrt (M₀ : ℝ)) ≤ 16 * CR * CQ_tv ^ 2 := by
      have hrew : 2 * ((2 * R_max : ℕ) : ℝ) * (4 * CQ_tv ^ 2 / Real.sqrt (M₀ : ℝ)) =
          8 * CQ_tv ^ 2 * (((2 * R_max : ℕ) : ℝ) / Real.sqrt (M₀ : ℝ)) := by ring
      rw [hrew]
      have := mul_le_mul_of_nonneg_left h2R_sq (by positivity : (0 : ℝ) ≤ 8 * CQ_tv ^ 2)
      linarith
    dsimp only [V_pair, CV, K_c] at hpre hbracket ⊢
    have hprod := mul_le_mul hpre hbracket (by positivity) (by positivity)
    have hrew : (1 + 16 * CR * CQ_tv ^ 2 * (1 + 2 * Real.pi * (128 * 40000 + 16 * 40000))) * (X : ℝ) ^ (5 / 10000 : ℝ) =
        (X : ℝ) ^ (5 / 10000 : ℝ) + (16 * CR * CQ_tv ^ 2) * ((1 + 2 * Real.pi * (128 * 40000 + 16 * 40000)) * (X : ℝ) ^ (5 / 10000 : ℝ)) := by ring
    linarith only [hprod, hX5_ge1, hrew]
  -- Uniform divisor and log bounds via ≤ X
  have hdiv_leX : ∀ t : ℕ, 1 ≤ t → t ≤ X → (t.divisors.card : ℝ) ≤ Cd * (X : ℝ) ^ (1 / 100000 : ℝ) := fun t ht1 htX =>
    (hdiv t ht1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast htX) (by norm_num)) hCd.le)
  have hlog_leX : ∀ t : ℕ, 1 ≤ t → t ≤ X → Real.log (t : ℝ) + 1 ≤ (Clog + 1) * (X : ℝ) ^ (1 / 100000 : ℝ) := by
    intro t ht1 htX
    have h1 : Real.log (t : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by exact_mod_cast ht1) (by exact_mod_cast htX)
    have h2 : Real.log (X : ℝ) ≤ Clog * (X : ℝ) ^ (1 / 100000 : ℝ) := by simpa using hlog_bd (X : ℝ) hX_ge1
    have h3 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 100000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    linarith
  have hM_sum : ∑ m ∈ M_supp, (g.rho m : ℝ) ≤ (M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ)) := by
    have hpt : ∀ m ∈ M_supp, (g.rho m : ℝ) ≤ Cd * (X : ℝ) ^ (1 / 100000 : ℝ) := by
      intro m hm
      have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hmsf := hα_sf m (Finset.mem_filter.mp hm).2
      have hrho : (g.rho m : ℝ) ≤ (m.divisors.card : ℝ) := by exact_mod_cast g.rho_squarefree_le_divisors hmsf.1 hmsf.2
      exact hrho.trans (hdiv_leX m (by omega) (by omega))
    have hcard : (M_supp.card : ℝ) ≤ (M₀ : ℝ) := by
      have : M_supp.card ≤ M₀ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    calc ∑ m ∈ M_supp, (g.rho m : ℝ) ≤ ∑ _m ∈ M_supp, (Cd * (X : ℝ) ^ (1 / 100000 : ℝ)) := Finset.sum_le_sum hpt
      _ = (M_supp.card : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hrho_n : ∀ n ∈ N_supp, (g.rho n : ℝ) ≤ Cd * (X : ℝ) ^ (1 / 100000 : ℝ) := by
    intro n hn
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hnsf := hβ_sf n (Finset.mem_filter.mp hn).2
    have hrho : (g.rho n : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast g.rho_squarefree_le_divisors hnsf.1 hnsf.2.1
    exact hrho.trans (hdiv_leX n (by omega) (by omega))
  -- Now bound the inner sum for each Q₀ ∈ reducedForms g.disc by splitting into diag, off-diag, and k ≠ 0
  have hQ₀_sum : ∀ Q₀ ∈ BinQuad.reducedForms g.disc,
      ∑ s ∈ Finset.Icc 1 R_max, ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp,
        ((g.rho n₁ : ℝ) * (g.rho n₂ : ℝ)) / ((n₁ : ℝ) * (n₂ : ℝ)) *
        ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
          2 * V_pair * (
            (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
              ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
              Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) +
            ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
              (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
              (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
              Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))) ≤
      (Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (2 * CV * (X : ℝ) ^ (5 / 10000 : ℝ)) * (
        (3 * CR * CR * Cd * (4 * (16 * K_c) * Cd ^ 2)) * ((M₀ : ℝ) * (M₀ : ℝ) * (N₀ : ℝ) ^ 2 / (X : ℝ) ^ (9995 / 10000 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ)) +
        (3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (4 * (16 * K_c) ^ 2)) * ((N₀ : ℝ) ^ 2 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 * ((M₀ : ℝ) ^ (3 / 4 : ℝ)) * (X : ℝ) ^ (2 / 100000 : ℝ)) +
        (Cd ^ 2 * Csix * (Clog + 1) * (2 * Csm * CR * Real.sqrt CR) * (4 * (16 * K_c) ^ 2)) * ((N₀ : ℝ) ^ 3 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 * ((M₀ : ℝ) ^ (3 / 4 : ℝ)) * (X : ℝ) ^ (3 / 100000 : ℝ))) := by
    intro Q₀ _
    -- First pull out (Cd^2 X^{2/100000} / N₀^2) * (2 CV X^{5/10000}) and swap ∑ s inside ∑ n₁, n₂, h₁, h₂
    have hcoeff_n : ∀ n₁ ∈ N_supp, ∀ n₂ ∈ N_supp,
        ((g.rho n₁ : ℝ) * (g.rho n₂ : ℝ)) / ((n₁ : ℝ) * (n₂ : ℝ)) ≤
        Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2 := by
      intro n₁ hn₁ n₂ hn₂
      have h1 := hrho_n n₁ hn₁; have h2 := hrho_n n₂ hn₂
      have hnum : (g.rho n₁ : ℝ) * (g.rho n₂ : ℝ) ≤ Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) := by
        calc (g.rho n₁ : ℝ) * (g.rho n₂ : ℝ)
            ≤ (Cd * (X : ℝ) ^ (1 / 100000 : ℝ)) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = Cd ^ 2 * ((X : ℝ) ^ (1 / 100000 : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) := by ring
          _ = Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      have hden : (N₀ : ℝ) ^ 2 ≤ (n₁ : ℝ) * (n₂ : ℝ) := by
        rw [sq]
        have hn1 : (N₀ : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
        have hn2 : (N₀ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
        exact mul_le_mul hn1 hn2 hN₀_pos.le (by linarith)
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hswap :
        ∑ s ∈ Finset.Icc 1 R_max, ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp,
          ((g.rho n₁ : ℝ) * (g.rho n₂ : ℝ)) / ((n₁ : ℝ) * (n₂ : ℝ)) *
          ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
            2 * V_pair * (
              (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
                ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
                Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) +
              ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
                (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
                (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
                Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))) ≤
        (Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (2 * CV * (X : ℝ) ^ (5 / 10000 : ℝ)) *
          ((∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
            ∑ s ∈ Finset.Icc 1 R_max,
              (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
                ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
                Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ)) +
           (∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
            ∑ s ∈ Finset.Icc 1 R_max,
              ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
                (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
                (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
                Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ)))) := by
      have hterm_le : ∀ s ∈ Finset.Icc 1 R_max, ∀ n₁ ∈ N_supp, ∀ n₂ ∈ N_supp,
          ((g.rho n₁ : ℝ) * (g.rho n₂ : ℝ)) / ((n₁ : ℝ) * (n₂ : ℝ)) *
          ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
            2 * V_pair * (
              (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
                ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
                Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) +
              ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
                (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
                (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
                Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))) ≤
          (Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (2 * CV * (X : ℝ) ^ (5 / 10000 : ℝ)) *
          ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H, (
            (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
              ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
              Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) +
            ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
              (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
              (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
              Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))) := by
        intro s hs n₁ hn₁ n₂ hn₂
        have hsum_nn : 0 ≤ ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H, (
            (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
              ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
              Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) +
            ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
              (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
              (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
              Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))) := by
          refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            (add_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) ?_)
          have hlog_nn : 0 ≤ Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) := by
            have hs1 := (Finset.mem_Icc.mp hs).1
            have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
            have hn2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
            have h1 : 1 ≤ s * Nat.lcm n₁ n₂ := Nat.mul_pos (by omega) (Nat.lcm_pos (by omega) (by omega))
            exact Real.log_nonneg (by exact_mod_cast h1)
          exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)) (by linarith)) (Real.sqrt_nonneg _)
        rw [sum_mul_2, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hsum_nn
        exact mul_le_mul (hcoeff_n n₁ hn₁ n₂ hn₂) (by linarith only [hV_le]) (by dsimp only [V_pair, CQ_tv]; positivity) (by positivity)
      calc ∑ s ∈ Finset.Icc 1 R_max, ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, _
          ≤ ∑ s ∈ Finset.Icc 1 R_max, ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp,
              (Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (2 * CV * (X : ℝ) ^ (5 / 10000 : ℝ)) *
              ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H, _ :=
            Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => hterm_le s hs n₁ hn₁ n₂ hn₂
        _ = (Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (2 * CV * (X : ℝ) ^ (5 / 10000 : ℝ)) * _ := by
            rw [sum_mul_3]
            exact congrArg _ ((sum_add_5 _ _ _ _ _ _ _).trans
              (congrArg₂ (· + ·) (sum_swap_5 _ _ _ _ _ _) (sum_swap_5 _ _ _ _ _ _)))
    refine hswap.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- Auxiliary prime-factor & smooth-count bounds for n₁, n₂ ∈ N_supp
    have hpf_le : ∀ n ∈ N_supp, n.primeFactors.card ≤ 1680 := by
      intro n hn
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hnsf := hβ_sf n (Finset.mem_filter.mp hn).2
      have hn_le : (n : ℝ) ≤ 2 * (X : ℝ) ^ (835 / 10000 : ℝ) := by
        have h1 : (n : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * N₀)
        linarith
      exact primeFactors_card_le_1680 hX_ge8
        (h2_lt.le.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
        (by omega) hn_le hnsf.2.2
    have hsm_cond : ∀ n₁ ∈ N_supp, ∀ n₂ ∈ N_supp, ∀ p ∈ (n₁ * n₂).primeFactors, R_max < p ^ (11999 + 1) := by
      intro n₁ hn₁ n₂ hn₂ p hp
      have hnsf1 := hβ_sf n₁ (Finset.mem_filter.mp hn₁).2
      have hnsf2 := hβ_sf n₂ (Finset.mem_filter.mp hn₂).2
      have hp_min : (X : ℝ) ^ (1 / 20000 : ℝ) ≤ (p : ℝ) := by
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp hdvd with h1 | h2
        · exact hnsf1.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1, hnsf1.1.ne_zero⟩)
        · exact hnsf2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h2, hnsf2.1.ne_zero⟩)
      have hR_lt : (R_max : ℝ) < ((p ^ 12000 : ℕ) : ℝ) := by
        calc (R_max : ℝ) < (X : ℝ) ^ (6 / 10 : ℝ) := hR_lt_X6
          _ = ((X : ℝ) ^ (1 / 20000 : ℝ)) ^ (12000 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
          _ ≤ (p : ℝ) ^ (12000 : ℕ) := pow_le_pow_left₀ (by positivity) hp_min 12000
          _ = ((p ^ 12000 : ℕ) : ℝ) := by push_cast; rfl
      exact_mod_cast hR_lt
    have hsm_pow : ∀ n₁ ∈ N_supp, ∀ n₂ ∈ N_supp, (((11999 + 1) ^ (n₁ * n₂).primeFactors.card : ℕ) : ℝ) ≤ Csm := by
      intro n₁ hn₁ n₂ hn₂
      have h1 : (n₁ * n₂).primeFactors.card ≤ 3360 := by
        have hsub : (n₁ * n₂).primeFactors ⊆ n₁.primeFactors ∪ n₂.primeFactors := by
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hdvd := Nat.dvd_of_mem_primeFactors hp
          rw [Finset.mem_union]
          rcases hpr.dvd_mul.mp hdvd with h1 | h2
          · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hpr, h1, (hβ_sf n₁ (Finset.mem_filter.mp hn₁).2).1.ne_zero⟩)
          · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hpr, h2, (hβ_sf n₂ (Finset.mem_filter.mp hn₂).2).1.ne_zero⟩)
        calc (n₁ * n₂).primeFactors.card ≤ (n₁.primeFactors ∪ n₂.primeFactors).card := Finset.card_le_card hsub
          _ ≤ n₁.primeFactors.card + n₂.primeFactors.card := Finset.card_union_le _ _
          _ ≤ 1680 + 1680 := add_le_add (hpf_le n₁ hn₁) (hpf_le n₂ hn₂)
      rw [hCsm_eq]; push_cast; norm_num; exact pow_le_pow_right₀ (by norm_num) h1
    have hcard_N : (N_supp.card : ℝ) ≤ (N₀ : ℝ) := by
      have : N_supp.card ≤ N₀ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    have hcard_H : (I_H.card : ℝ) = 2 * (H₀ : ℝ) := by
      have hcard_HN : I_H.card = 2 * H₀ := by
        dsimp only [I_H]; rw [Finset.card_union_of_disjoint hI_H_disj, Int.card_Icc, Int.card_Icc]; omega
      exact_mod_cast hcard_HN
    have hM34 : Real.sqrt (M₀ : ℝ) * Real.sqrt (Real.sqrt (M₀ : ℝ)) = (M₀ : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM₀_pos.le, ← Real.rpow_add hM₀_pos]; norm_num
    have hR32 : (R_max : ℝ) * Real.sqrt (R_max : ℝ) ≤ CR * Real.sqrt CR * (M₀ : ℝ) ^ (3 / 4 : ℝ) := by
      have hsqR : Real.sqrt (R_max : ℝ) ≤ Real.sqrt CR * Real.sqrt (Real.sqrt (M₀ : ℝ)) := by
        rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hR_le
      calc (R_max : ℝ) * Real.sqrt (R_max : ℝ)
          ≤ (CR * Real.sqrt (M₀ : ℝ)) * (Real.sqrt CR * Real.sqrt (Real.sqrt (M₀ : ℝ))) :=
            mul_le_mul hR_le hsqR (by positivity) (by positivity)
        _ = CR * Real.sqrt CR * (Real.sqrt (M₀ : ℝ) * Real.sqrt (Real.sqrt (M₀ : ℝ))) := by ring
        _ = CR * Real.sqrt CR * (M₀ : ℝ) ^ (3 / 4 : ℝ) := by rw [hM34]
    have hN_sub : N_supp ⊆ Finset.Icc N₀ N_hi := Finset.filter_subset _ _
    have hKc_pos : 0 < K_c := by dsimp only [K_c]; norm_num
    refine add_le_add ?_ ?_
    · exact large_block_k0_sum_bound hX_pos hM₀_pos hN₀_pos hN₀ hNhi hN_sub rfl hR_ge1 hR_le hR_leX
        h2R1_le hH₀_ge1 hH₀_le h4HN_leX hCR1 hCd hCsm_pos hKc_pos hcard_N hcard_H hM34 hdiv_leX hsm_cond hsm_pow
    · exact large_block_kne0_sum_bound hX_pos hN₀_pos hN₀ hNhi hN_sub hR_ge1 hR_leX hRN2_leX hH₀_le
        hCR1 hCd hCsm_pos hCsix_pos hCsix_eq hClog hKc_pos hcard_N hcard_H hR32 hdiv_leX hlog_leX hpf_le hsm_cond hsm_pow
  -- Combine hCS with hQ₀_sum and finish via exponent arithmetic ≤ C_sq * X^{19996/10000}
  have htrunc_sq :
      ‖∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ∑ h ∈ I_H,
              boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
        else 0‖ ^ 2 ≤ C_sq * (X : ℝ) ^ (19996 / 10000 : ℝ) := by
    have hsum_Q := Finset.sum_le_sum hQ₀_sum
    have hQ_card : ((BinQuad.reducedForms g.disc).card : ℝ) ≤ Cform := by dsimp only [Cform]; linarith
    have hE1 : ((X : ℝ) / (M₀ : ℝ)) ^ 2 * ((M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) *
        ((X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (X : ℝ) ^ (5 / 10000 : ℝ) *
        ((M₀ : ℝ) * (M₀ : ℝ) * (N₀ : ℝ) ^ 2 / (X : ℝ) ^ (9995 / 10000 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ)) ≤
        (X : ℝ) ^ (19996 / 10000 : ℝ) := by
      have hsimp : ((X : ℝ) / (M₀ : ℝ)) ^ 2 * ((M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) *
          ((X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (X : ℝ) ^ (5 / 10000 : ℝ) *
          ((M₀ : ℝ) * (M₀ : ℝ) * (N₀ : ℝ) ^ 2 / (X : ℝ) ^ (9995 / 10000 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ)) =
          (M₀ : ℝ) * ((X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ) *
            (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) := by
        rw [show (X : ℝ) ^ (2 : ℝ) = (X : ℝ) ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast (X : ℝ) 2]
        field_simp [hM₀_pos.ne', hN₀_pos.ne']
      rw [hsimp]
      have hpow : (X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ) *
          (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ) =
          (X : ℝ) ^ (100106 / 100000 : ℝ) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
          ← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]; norm_num
      rw [hpow]
      calc (M₀ : ℝ) * (X : ℝ) ^ (100106 / 100000 : ℝ)
          ≤ (X : ℝ) ^ (9985 / 10000 : ℝ) * (X : ℝ) ^ (100106 / 100000 : ℝ) :=
            mul_le_mul_of_nonneg_right hM₀_hi (by positivity)
        _ = (X : ℝ) ^ (199956 / 100000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ (X : ℝ) ^ (19996 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hE3 : ((X : ℝ) / (M₀ : ℝ)) ^ 2 * ((M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) *
        ((X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (X : ℝ) ^ (5 / 10000 : ℝ) *
        ((N₀ : ℝ) ^ 3 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 *
          (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ)) ≤
        (X : ℝ) ^ (19996 / 10000 : ℝ) := by
      have hM74 : (M₀ : ℝ) * (M₀ : ℝ) ^ (3 / 4 : ℝ) = (M₀ : ℝ) ^ (7 / 4 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (M₀ : ℝ)]
        rw [← Real.rpow_add hM₀_pos]; norm_num
      have hsimp : ((X : ℝ) / (M₀ : ℝ)) ^ 2 * ((M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) *
          ((X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (X : ℝ) ^ (5 / 10000 : ℝ) *
          ((N₀ : ℝ) ^ 3 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 *
            (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ)) =
          ((M₀ : ℝ) * (M₀ : ℝ) ^ (3 / 4 : ℝ)) * (N₀ : ℝ) ^ 3 *
            ((X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ) *
              (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ) / ((X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2) := by
        rw [show (X : ℝ) ^ (2 : ℝ) = (X : ℝ) ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast (X : ℝ) 2]
        field_simp [hM₀_pos.ne', hN₀_pos.ne']
      rw [hsimp, hM74]
      have hpow : (X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ) *
          (X : ℝ) ^ (5 / 10000 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ) / ((X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 =
          (X : ℝ) ^ (156 / 100000 : ℝ) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ (9995 / 10000 : ℝ)) 2, ← Real.rpow_mul hX_pos.le,
          ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
          ← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]; norm_num
      have hM_le : (M₀ : ℝ) ^ (7 / 4 : ℝ) ≤ (X : ℝ) ^ ((9985 / 10000 : ℝ) * (7 / 4 : ℝ)) := by
        calc (M₀ : ℝ) ^ (7 / 4 : ℝ) ≤ ((X : ℝ) ^ (9985 / 10000 : ℝ)) ^ (7 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hM₀_hi (by norm_num)
          _ = _ := by rw [← Real.rpow_mul hX_pos.le]
      have hN_le : (N₀ : ℝ) ^ 3 ≤ (X : ℝ) ^ ((835 / 10000 : ℝ) * 3) := by
        calc (N₀ : ℝ) ^ 3 ≤ ((X : ℝ) ^ (835 / 10000 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hN₀_hi 3
          _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      rw [hpow]
      calc (M₀ : ℝ) ^ (7 / 4 : ℝ) * (N₀ : ℝ) ^ 3 * (X : ℝ) ^ (156 / 100000 : ℝ)
          ≤ (X : ℝ) ^ ((9985 / 10000 : ℝ) * (7 / 4 : ℝ)) * (X : ℝ) ^ ((835 / 10000 : ℝ) * 3) * (X : ℝ) ^ (156 / 100000 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hM_le hN_le (by positivity) (by positivity)) (by positivity)
        _ = (X : ℝ) ^ ((9985 / 10000 : ℝ) * (7 / 4 : ℝ) + (835 / 10000 : ℝ) * 3 + 156 / 100000) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        _ ≤ (X : ℝ) ^ (19996 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hE2 : ((X : ℝ) / (M₀ : ℝ)) ^ 2 * ((M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) *
        ((X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (X : ℝ) ^ (5 / 10000 : ℝ) *
        ((N₀ : ℝ) ^ 2 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 *
          (M₀ : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (2 / 100000 : ℝ)) ≤
        (X : ℝ) ^ (19996 / 10000 : ℝ) := by
      refine le_trans ?_ hE3
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hN23 : (N₀ : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 3 := by
        have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hN1
      have hX23 : (X : ℝ) ^ (2 / 100000 : ℝ) ≤ (X : ℝ) ^ (3 / 100000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN23 (by positivity)) (by positivity))
        hX23 (by positivity) (by positivity)
    set S3 : ℝ :=
      (3 * CR * CR * Cd * (4 * (16 * K_c) * Cd ^ 2)) * ((M₀ : ℝ) * (M₀ : ℝ) * (N₀ : ℝ) ^ 2 / (X : ℝ) ^ (9995 / 10000 : ℝ) * (X : ℝ) ^ (3 / 100000 : ℝ)) +
      (3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (4 * (16 * K_c) ^ 2)) * ((N₀ : ℝ) ^ 2 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 * ((M₀ : ℝ) ^ (3 / 4 : ℝ)) * (X : ℝ) ^ (2 / 100000 : ℝ)) +
      (Cd ^ 2 * Csix * (Clog + 1) * (2 * Csm * CR * Real.sqrt CR) * (4 * (16 * K_c) ^ 2)) * ((N₀ : ℝ) ^ 3 * ((M₀ : ℝ) * (N₀ : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ^ 2 * ((M₀ : ℝ) ^ (3 / 4 : ℝ)) * (X : ℝ) ^ (3 / 100000 : ℝ))
    refine hCS.trans ?_
    refine le_trans (b := (((X : ℝ) / (M₀ : ℝ)) ^ 2) * ((M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ))) *
          (Cform * ((Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (2 * CV * (X : ℝ) ^ (5 / 10000 : ℝ)) * S3))) ?_ ?_
    · refine mul_le_mul (mul_le_mul_of_nonneg_left hM_sum (by positivity)) ?_ ?_ (by positivity)
      · calc ∑ Q₀ ∈ BinQuad.reducedForms g.disc, _
            ≤ ((BinQuad.reducedForms g.disc).card : ℝ) * _ := by simpa only [Finset.sum_const, nsmul_eq_mul] using hsum_Q
          _ ≤ Cform * _ := mul_le_mul_of_nonneg_right hQ_card (by positivity)
      · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun s hs =>
          Finset.sum_nonneg fun n₁ hn₁ => Finset.sum_nonneg fun n₂ hn₂ =>
          mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by dsimp only [V_pair, CQ_tv]; positivity)
            (add_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) ?_))
        have hlog_nn : 0 ≤ Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) := Real.log_nonneg (by
          have hs1 := (Finset.mem_Icc.mp hs).1
          have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
          have hn2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
          exact_mod_cast Nat.mul_pos hs1 (Nat.lcm_pos (by omega) (by omega)))
        exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)) (by linarith)) (Real.sqrt_nonneg _)
    · dsimp only [C_sq]
      have hdist : ∀ (A B1 B2 B3 T1 T2 T3 E : ℝ), 0 ≤ A → 0 ≤ B1 → 0 ≤ B2 → 0 ≤ B3 →
          A * T1 ≤ E → A * T2 ≤ E → A * T3 ≤ E →
          A * (B1 * T1 + B2 * T2 + B3 * T3) ≤ (B1 + B2 + B3) * E := fun A B1 B2 B3 T1 T2 T3 E _ hB1 hB2 hB3 h1 h2 h3 => by
        have : A * (B1 * T1 + B2 * T2 + B3 * T3) = B1 * (A * T1) + B2 * (A * T2) + B3 * (A * T3) := by ring
        rw [this]
        have p1 := mul_le_mul_of_nonneg_left h1 hB1
        have p2 := mul_le_mul_of_nonneg_left h2 hB2
        have p3 := mul_le_mul_of_nonneg_left h3 hB3
        linarith
      have hA_eq : (((X : ℝ) / (M₀ : ℝ)) ^ 2) * ((M₀ : ℝ) * (Cd * (X : ℝ) ^ (1 / 100000 : ℝ))) *
          (Cform * ((Cd ^ 2 * (X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (2 * CV * (X : ℝ) ^ (5 / 10000 : ℝ)) * S3)) =
          (Cform * Cd ^ 3 * (2 * CV)) *
          ((((X : ℝ) / (M₀ : ℝ)) ^ 2 * ((M₀ : ℝ) * (X : ℝ) ^ (1 / 100000 : ℝ)) *
            ((X : ℝ) ^ (2 / 100000 : ℝ) / (N₀ : ℝ) ^ 2) * (X : ℝ) ^ (5 / 10000 : ℝ)) * S3) := by ring
      rw [hA_eq, mul_assoc (Cform * Cd ^ 3 * (2 * CV))]
      refine mul_le_mul_of_nonneg_left ?_ (by
        have hCform_nn : 0 ≤ Cform := add_nonneg (Nat.cast_nonneg _) zero_le_one
        have hCQ_nn : 0 ≤ CQ_tv := by dsimp only [CQ_tv]; positivity
        have hCV_nn : 0 ≤ CV := by dsimp only [CV]; positivity
        exact mul_nonneg (mul_nonneg hCform_nn (pow_nonneg hCd.le 3)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCV_nn))
      exact hdist _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity) hE1 hE2 hE3
  -- Take square root and add Fourier tail ≤ 4
  have htrunc_le :
      ‖∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ∑ h ∈ I_H,
              boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
        else 0‖ ≤ Real.sqrt C_sq * (X : ℝ) ^ (9998 / 10000 : ℝ) := by
    have hCsq_nn : 0 ≤ C_sq := by
      have hCform_nn : 0 ≤ Cform := add_nonneg (Nat.cast_nonneg _) zero_le_one
      have hCR_nn : 0 ≤ CR := by linarith
      have hCQ_nn : 0 ≤ CQ_tv := by dsimp only [CQ_tv]; positivity
      have hCV_nn : 0 ≤ CV := by dsimp only [CV]; positivity
      have hKc_nn : 0 ≤ K_c := by dsimp only [K_c]; norm_num
      have h1 : 0 ≤ Cform * Cd ^ 3 * (2 * CV) :=
        mul_nonneg (mul_nonneg hCform_nn (pow_nonneg hCd.le 3)) (mul_nonneg (by norm_num) hCV_nn)
      have h2 : 0 ≤ 3 * CR * CR * Cd * (4 * (16 * K_c) * Cd ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCR_nn) hCR_nn) hCd.le)
          (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hKc_nn)) (sq_nonneg _))
      have h3 : 0 ≤ 3 * CR * Cd * Csm * (2 * Cd * Real.sqrt CR) * (4 * (16 * K_c) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCR_nn) hCd.le) hCsm_pos.le)
          (mul_nonneg (mul_nonneg (by norm_num) hCd.le) (Real.sqrt_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      have h4 : 0 ≤ Cd ^ 2 * Csix * (Clog + 1) * (2 * Csm * CR * Real.sqrt CR) * (4 * (16 * K_c) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hCsix_pos.le) (by linarith))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsm_pos.le) hCR_nn) (Real.sqrt_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      exact mul_nonneg h1 (add_nonneg (add_nonneg h2 h3) h4)
    have hsq : (Real.sqrt C_sq * (X : ℝ) ^ (9998 / 10000 : ℝ)) ^ 2 = C_sq * (X : ℝ) ^ (19996 / 10000 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hCsq_nn,
        ← Real.rpow_natCast ((X : ℝ) ^ _) 2, ← Real.rpow_mul hX_pos.le]; norm_num
    rw [← hsq] at htrunc_sq
    exact le_of_sq_le_sq htrunc_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hX_pos.le _))
  have hcast_eq :
      |∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          α m * β n * (smoothQuadCount g K L X (m * n) -
            (X : ℝ) * (g.rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ))
        else 0| =
      ‖∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n * (smoothQuadCount g K L X (m * n) -
            (X : ℝ) * (g.rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1; push_cast
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hIH_union :
      (∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ∑ h ∈ I_H,
              boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
        else 0) =
      (∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ((∑ h ∈ Finset.Icc (1 : ℤ) (H₀ : ℤ),
                boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))) +
             (∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (-1 : ℤ),
                boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))))
        else 0) := by
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> [rw [Finset.sum_union hI_H_disj]; rfl]
  rw [hcast_eq]
  have htri := norm_le_norm_add_norm_sub'
    (∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
      if Nat.Coprime m n then
        ((α m * β n * (smoothQuadCount g K L X (m * n) -
          (X : ℝ) * (g.rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ)) : ℝ) : ℂ)
      else 0)
    (∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
      if Nat.Coprime m n then
        ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
          ∑ h ∈ I_H,
            boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
              ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
      else 0)
  rw [hIH_union] at htri
  have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ (9998 / 10000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
  dsimp only at htail
  rw [hIH_union] at htrunc_le
  refine htri.trans ?_
  calc _ ≤ Real.sqrt C_sq * (X : ℝ) ^ (9998 / 10000 : ℝ) + 4 := add_le_add htrunc_le htail
    _ ≤ (Real.sqrt C_sq + 5) * (X : ℝ) ^ (9998 / 10000 : ℝ) := by rw [add_mul]; linarith only [h1_le]

end Iwaniec1978
