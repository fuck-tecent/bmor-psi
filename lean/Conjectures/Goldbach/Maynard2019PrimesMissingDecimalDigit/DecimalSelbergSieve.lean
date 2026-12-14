import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selberg Lambda^2 Sieve with Coprime Support

Self-contained Selberg Lambda^2 sieve restricted to squarefree moduli `d ≤ D` coprime to `q`:
- `selbergSet q D`: squarefree `r ∈ [1, D]` coprime to `q`.
- `selbergG q D`: normalizing sum `∑_{r ∈ selbergSet q D} 1 / φ(r)`.
- `selbergWeight q D d`: optimal Selberg weights satisfying `λ_1 = 1` and `|λ_d| ≤ 1`.
- Exact diagonalization `∑_{d₁, d₂} λ_{d₁} λ_{d₂} / lcm(d₁, d₂) = 1 / selbergG q D`.
- Logarithmic lower bound `selbergG q D ≥ (1 / q) * log (D / q)`.
- Quadratic upper bound for elements with no prime factor `≤ D`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset

section SelbergWeights

/-- Squarefree moduli `r ∈ [1, D]` coprime to `q`. -/
def selbergSet (q D : ℕ) : Finset ℕ :=
  (Finset.Icc 1 D).filter (fun r => Squarefree r ∧ Nat.Coprime r q)

lemma mem_selbergSet {q D r : ℕ} :
    r ∈ selbergSet q D ↔ 1 ≤ r ∧ r ≤ D ∧ Squarefree r ∧ Nat.Coprime r q := by
  simp [selbergSet, and_assoc]

lemma one_mem_selbergSet {q D : ℕ} (hD : 1 ≤ D) : 1 ∈ selbergSet q D := by
  rw [mem_selbergSet]
  exact ⟨le_refl 1, hD, squarefree_one, Nat.coprime_one_left q⟩

lemma dvd_mem_selbergSet {q D d r : ℕ} (hr : r ∈ selbergSet q D) (hdr : d ∣ r) :
    d ∈ selbergSet q D := by
  rw [mem_selbergSet] at hr ⊢
  rcases hr with ⟨hr1, hrD, hrsq, hrcop⟩
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hdr; omega
  exact ⟨hd_pos, le_trans (Nat.le_of_dvd hr1 hdr) hrD, hrsq.squarefree_of_dvd hdr,
    hrcop.coprime_dvd_left hdr⟩

/-- Normalizing sum `G(q, D) = ∑_{r ∈ selbergSet q D} 1 / φ(r)`. -/
noncomputable def selbergG (q D : ℕ) : ℝ :=
  ∑ r ∈ selbergSet q D, (1 : ℝ) / (Nat.totient r : ℝ)

lemma one_le_selbergG {q D : ℕ} (hD : 1 ≤ D) : 1 ≤ selbergG q D := by
  unfold selbergG
  have h1 := one_mem_selbergSet (q := q) hD
  have hle : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ ∑ r ∈ selbergSet q D, (1 : ℝ) / (Nat.totient r : ℝ) :=
    Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ)) (fun r _ => by positivity) h1
  simpa using hle

lemma selbergG_pos {q D : ℕ} (hD : 1 ≤ D) : 0 < selbergG q D :=
  lt_of_lt_of_le zero_lt_one (one_le_selbergG hD)

/-- Optimal Selberg weights supported on `selbergSet q D`. -/
noncomputable def selbergWeight (q D d : ℕ) : ℝ :=
  if d ∈ selbergSet q D then
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (d : ℝ) / selbergG q D *
      ∑ r ∈ (selbergSet q D).filter (fun r => d ∣ r), (1 : ℝ) / (Nat.totient r : ℝ)
  else 0

lemma selbergWeight_of_not_mem {q D d : ℕ} (hd : d ∉ selbergSet q D) :
    selbergWeight q D d = 0 := by
  simp [selbergWeight, hd]

lemma selbergWeight_one {q D : ℕ} (hD : 1 ≤ D) : selbergWeight q D 1 = 1 := by
  have h1 := one_mem_selbergSet (q := q) hD
  have hGpos := selbergG_pos (q := q) hD
  simp only [selbergWeight, h1, ↓reduceIte, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    Nat.cast_one, one_mul]
  have hfilt : (selbergSet q D).filter (fun r => 1 ∣ r) = selbergSet q D := by
    ext r; simp
  rw [hfilt]
  change 1 / selbergG q D * selbergG q D = 1
  field_simp [hGpos.ne']

lemma coprime_div_of_squarefree_dvd {d r : ℕ} (hr : Squarefree r) (hdr : d ∣ r) :
    Nat.Coprime d (r / d) := by
  rcases hdr with ⟨t, rfl⟩
  by_cases hd0 : d = 0
  · subst hd0; simp at hr
  rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hd0)]
  exact (Nat.squarefree_mul_iff.mp hr).1

/-- For squarefree `d ≥ 1`, `d / φ(d) = ∑_{e ∣ d} 1 / φ(e)`. -/
lemma div_totient_eq_sum_inv_totient {d : ℕ} (hd1 : 1 ≤ d) (hdsq : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) =
      ∑ e ∈ d.divisors, (1 : ℝ) / (Nat.totient e : ℝ) := by
  have hφd_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hd1
  have hsum_tot : (d : ℝ) = ∑ e ∈ d.divisors, (Nat.totient e : ℝ) := by
    exact_mod_cast (Nat.sum_totient d).symm
  rw [hsum_tot, Finset.sum_div]
  refine Finset.sum_bij (fun e _ => d / e) ?_ ?_ ?_ ?_
  · intro e he
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), by omega⟩
  · intro e₁ he₁ e₂ he₂ heq
    have hd1_dvd : e₁ ∣ d := Nat.dvd_of_mem_divisors he₁
    have hd2_dvd : e₂ ∣ d := Nat.dvd_of_mem_divisors he₂
    have h1 := Nat.mul_div_cancel' hd1_dvd
    have h2 := Nat.mul_div_cancel' hd2_dvd
    have hpos : 0 < d / e₁ := Nat.div_pos (Nat.le_of_dvd hd1 hd1_dvd)
      (Nat.pos_of_dvd_of_pos hd1_dvd hd1)
    have hmul : e₁ * (d / e₁) = e₂ * (d / e₁) := by rw [h1, heq, h2]
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · intro e he
    have hed : e ∣ d := Nat.dvd_of_mem_divisors he
    refine ⟨d / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hed, by omega⟩, ?_⟩
    exact Nat.div_div_self hed (by omega)
  · intro e he
    have hed : e ∣ d := Nat.dvd_of_mem_divisors he
    have hcop : Nat.Coprime e (d / e) := coprime_div_of_squarefree_dvd hdsq hed
    have hφmul : Nat.totient d = Nat.totient e * Nat.totient (d / e) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hed]
      exact Nat.totient_mul hcop
    have hφe_pos : (0 : ℝ) < (Nat.totient e : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hed hd1)
    have hφde_pos : (0 : ℝ) < (Nat.totient (d / e) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hd1 hed)
        (Nat.pos_of_dvd_of_pos hed hd1))
    rw [hφmul, Nat.cast_mul]
    field_simp [hφe_pos.ne', hφde_pos.ne']

/-- Uniform bound `|selbergWeight q D d| ≤ 1` for all `d`. -/
theorem abs_selbergWeight_le_one {q D : ℕ} (hD : 1 ≤ D) (d : ℕ) :
    |selbergWeight q D d| ≤ 1 := by
  by_cases hd : d ∈ selbergSet q D
  · have hGpos := selbergG_pos (q := q) hD
    rcases mem_selbergSet.mp hd with ⟨hd1, hdD, hdsq, hdcop⟩
    have hμ : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hdsq]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hsum_nn : 0 ≤ ∑ r ∈ (selbergSet q D).filter (fun r => d ∣ r),
        (1 : ℝ) / (Nat.totient r : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have habs : |selbergWeight q D d| =
        (d : ℝ) / selbergG q D *
          ∑ r ∈ (selbergSet q D).filter (fun r => d ∣ r), (1 : ℝ) / (Nat.totient r : ℝ) := by
      simp only [selbergWeight, hd, ↓reduceIte, abs_mul, abs_div, hμ, one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), abs_of_pos hGpos, abs_of_nonneg hsum_nn]
    rw [habs, div_mul_eq_mul_div, div_le_one hGpos]
    -- Reindex `r = d * t` with `t ∈ T` where `T = (selbergSet q (D / d)).filter (Coprime · d)`.
    let T : Finset ℕ := (selbergSet q (D / d)).filter (fun t => Nat.Coprime t d)
    have hreindex :
        ∑ r ∈ (selbergSet q D).filter (fun r => d ∣ r), (1 : ℝ) / (Nat.totient r : ℝ) =
          (1 / (Nat.totient d : ℝ)) * ∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter] at hr
        rcases hr with ⟨hrS, hdr⟩
        rcases mem_selbergSet.mp hrS with ⟨hr1, hrD, hrsq, hrcop⟩
        rw [Finset.mem_filter, mem_selbergSet]
        have htd : r / d ∣ r := Nat.div_dvd_of_dvd hdr
        have ht1 : 1 ≤ r / d := Nat.div_pos (Nat.le_of_dvd hr1 hdr) hd1
        have htD : r / d ≤ D / d := Nat.div_le_div_right hrD
        exact ⟨⟨ht1, htD, hrsq.squarefree_of_dvd htd, hrcop.coprime_dvd_left htd⟩,
          (coprime_div_of_squarefree_dvd hrsq hdr).symm⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
        rw [← h1, ← h2, heq]
      · intro t ht
        rw [Finset.mem_filter, mem_selbergSet] at ht
        rcases ht with ⟨⟨ht1, htD, htsq, htcop⟩, htd⟩
        refine ⟨d * t, ?_, Nat.mul_div_cancel_left t hd1⟩
        rw [Finset.mem_filter, mem_selbergSet]
        have hdtD : d * t ≤ D := le_trans (Nat.mul_le_mul_left d htD) (Nat.mul_div_le D d)
        have hdt1 : 1 ≤ d * t := Nat.mul_pos hd1 ht1
        have hdtsq : Squarefree (d * t) := (Nat.squarefree_mul htd.symm).mpr ⟨hdsq, htsq⟩
        exact ⟨⟨hdt1, hdtD, hdtsq, hdcop.mul_left htcop⟩, dvd_mul_right d t⟩
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hdr⟩
        have hrsq := (mem_selbergSet.mp hrS).2.2.1
        have hcop := coprime_div_of_squarefree_dvd hrsq hdr
        have hφ : Nat.totient r = Nat.totient d * Nat.totient (r / d) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hdr]
          exact Nat.totient_mul hcop
        rw [hφ, Nat.cast_mul]
        ring
    rw [hreindex, ← mul_assoc, mul_one_div, div_totient_eq_sum_inv_totient hd1 hdsq,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    -- Map `(e, t) ↦ e * t` injectively into `selbergSet q D`.
    let prodFn : ℕ × ℕ → ℕ := fun p => p.1 * p.2
    have hprod_mem : ∀ p ∈ d.divisors ×ˢ T, prodFn p ∈ selbergSet q D := by
      intro ⟨e, t⟩ hp
      rw [Finset.mem_product, Finset.mem_filter, mem_selbergSet] at hp
      rcases hp with ⟨he, ⟨ht1, htD, htsq, htcop⟩, htd⟩
      have hed : e ∣ d := Nat.dvd_of_mem_divisors he
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hed hd1
      have hed_le : e ≤ d := Nat.le_of_dvd hd1 hed
      have hcop_et : Nat.Coprime e t := htd.symm.coprime_dvd_left hed
      rw [mem_selbergSet]
      refine ⟨Nat.mul_pos he1 ht1, ?_, (Nat.squarefree_mul hcop_et).mpr
        ⟨hdsq.squarefree_of_dvd hed, htsq⟩, (hdcop.coprime_dvd_left hed).mul_left htcop⟩
      exact le_trans (Nat.mul_le_mul hed_le htD) (Nat.mul_div_le D d)
    have hprod_inj : ∀ p₁ ∈ d.divisors ×ˢ T, ∀ p₂ ∈ d.divisors ×ˢ T,
        prodFn p₁ = prodFn p₂ → p₁ = p₂ := by
      intro ⟨e₁, t₁⟩ hp₁ ⟨e₂, t₂⟩ hp₂ heq
      rw [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      have he₁d : e₁ ∣ d := Nat.dvd_of_mem_divisors hp₁.1
      have he₂d : e₂ ∣ d := Nat.dvd_of_mem_divisors hp₂.1
      have ht₁d : Nat.Coprime t₁ d := hp₁.2.2
      have ht₂d : Nat.Coprime t₂ d := hp₂.2.2
      have hg₁ : Nat.gcd (e₁ * t₁) d = e₁ := by
        rw [ht₁d.gcd_mul_right_cancel e₁, Nat.gcd_eq_left he₁d]
      have hg₂ : Nat.gcd (e₂ * t₂) d = e₂ := by
        rw [ht₂d.gcd_mul_right_cancel e₂, Nat.gcd_eq_left he₂d]
      have he_eq : e₁ = e₂ := by rw [← hg₁, ← hg₂]; exact congrArg (fun x => Nat.gcd x d) heq
      subst he_eq
      have he₁_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos he₁d hd1
      have ht_eq : t₁ = t₂ := Nat.eq_of_mul_eq_mul_left he₁_pos heq
      subst ht_eq
      rfl
    have hterm_eq : ∀ p ∈ d.divisors ×ˢ T,
        (1 : ℝ) / (Nat.totient p.1 : ℝ) * ((1 : ℝ) / (Nat.totient p.2 : ℝ)) =
          (1 : ℝ) / (Nat.totient (prodFn p) : ℝ) := by
      intro ⟨e, t⟩ hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      have hed : e ∣ d := Nat.dvd_of_mem_divisors hp.1
      have hcop_et : Nat.Coprime e t := hp.2.2.symm.coprime_dvd_left hed
      dsimp [prodFn]
      rw [Nat.totient_mul hcop_et, Nat.cast_mul]
      ring
    calc
      ∑ p ∈ d.divisors ×ˢ T, (1 : ℝ) / (Nat.totient p.1 : ℝ) * ((1 : ℝ) / (Nat.totient p.2 : ℝ))
          = ∑ p ∈ d.divisors ×ˢ T, (1 : ℝ) / (Nat.totient (prodFn p) : ℝ) :=
        Finset.sum_congr rfl hterm_eq
      _ = ∑ r ∈ (d.divisors ×ˢ T).image prodFn, (1 : ℝ) / (Nat.totient r : ℝ) := by
        symm
        exact Finset.sum_image (fun x hx y hy h => hprod_inj x hx y hy h)
      _ ≤ ∑ r ∈ selbergSet q D, (1 : ℝ) / (Nat.totient r : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
        exact hprod_mem p hp
      _ = selbergG q D := rfl
  · simp [selbergWeight_of_not_mem hd]

/-- Exact Möbius inversion evaluation of `∑_{r ∣ d ∈ S} λ_d / d = μ(r) / (G * φ(r))`. -/
lemma sum_selbergWeight_div_eq {q D r : ℕ} (hD : 1 ≤ D) (hr : r ∈ selbergSet q D) :
    ∑ d ∈ (selbergSet q D).filter (fun d => r ∣ d), selbergWeight q D d / (d : ℝ) =
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergG q D * (Nat.totient r : ℝ)) := by
  have hGpos := selbergG_pos (q := q) hD
  have hstep1 :
      ∑ d ∈ (selbergSet q D).filter (fun d => r ∣ d), selbergWeight q D d / (d : ℝ) =
        (1 / selbergG q D) *
          ∑ d ∈ (selbergSet q D).filter (fun d => r ∣ d),
            ∑ u ∈ (selbergSet q D).filter (fun u => d ∣ u),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (Nat.totient u : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdS : d ∈ selbergSet q D := (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := (mem_selbergSet.mp hdS).1
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    simp only [selbergWeight, hdS, ↓reduceIte]
    rw [mul_div_right_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp [hdR, hGpos.ne']
  rw [hstep1]
  -- Swap the order of summation: `u ∈ selbergSet q D` with `r ∣ u`, inner sum over `r ∣ d ∣ u`.
  have hswap :
      ∑ d ∈ (selbergSet q D).filter (fun d => r ∣ d),
        ∑ u ∈ (selbergSet q D).filter (fun u => d ∣ u),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (Nat.totient u : ℝ) =
      ∑ u ∈ (selbergSet q D).filter (fun u => r ∣ u),
        (1 / (Nat.totient u : ℝ)) *
          ∑ d ∈ u.divisors.filter (fun d => r ∣ d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    have hleft :
        ∑ d ∈ (selbergSet q D).filter (fun d => r ∣ d),
          ∑ u ∈ (selbergSet q D).filter (fun u => d ∣ u),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (Nat.totient u : ℝ) =
        ∑ d ∈ (selbergSet q D).filter (fun d => r ∣ d),
          ∑ u ∈ (selbergSet q D).filter (fun u => r ∣ u),
            if d ∣ u then ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (Nat.totient u : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨huS, hdu⟩
        exact ⟨⟨huS, dvd_trans (Finset.mem_filter.mp hd).2 hdu⟩, hdu⟩
      · intro ⟨⟨huS, _⟩, hdu⟩
        exact ⟨huS, hdu⟩
    rw [hleft, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have huS : u ∈ selbergSet q D := (Finset.mem_filter.mp hu).1
    have hu1 : 1 ≤ u := (mem_selbergSet.mp huS).1
    refine Finset.sum_congr ?_ (fun d _ => by ring)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro ⟨⟨_, hrd⟩, hdu⟩
      exact ⟨⟨hdu, by omega⟩, hrd⟩
    · intro ⟨⟨hdu, _⟩, hrd⟩
      exact ⟨⟨dvd_mem_selbergSet huS hdu, hrd⟩, hdu⟩
  rw [hswap]
  -- Evaluate the inner Möbius sum: `∑_{r ∣ d ∣ u} μ(d) = if u = r then μ(r) else 0`.
  have hinner : ∀ u ∈ (selbergSet q D).filter (fun u => r ∣ u),
      ∑ d ∈ u.divisors.filter (fun d => r ∣ d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
        if u = r then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huS, hru⟩
    rcases mem_selbergSet.mp huS with ⟨hu1, _, husq, _⟩
    have hr1 : 1 ≤ r := (mem_selbergSet.mp hr).1
    have hbij :
        ∑ d ∈ u.divisors.filter (fun d => r ∣ d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
            ∑ v ∈ (u / r).divisors, ((ArithmeticFunction.moebius v : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun d _ => d / r) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rcases hd with ⟨⟨hdu, _⟩, hrd⟩
        rw [Nat.mem_divisors]
        refine ⟨?_, (Nat.div_pos (Nat.le_of_dvd hu1 hru) hr1).ne'⟩
        rcases hru with ⟨t, rfl⟩
        rcases hrd with ⟨s, rfl⟩
        rw [Nat.mul_div_cancel_left s hr1, Nat.mul_div_cancel_left t hr1]
        exact (Nat.mul_dvd_mul_iff_left hr1).mp hdu
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2
        rw [← h1, ← h2, heq]
      · intro v hv
        rw [Nat.mem_divisors] at hv
        refine ⟨r * v, ?_, Nat.mul_div_cancel_left v hr1⟩
        rw [Finset.mem_filter, Nat.mem_divisors]
        have hrv : r * v ∣ u := by
          have := Nat.mul_dvd_mul_left r hv.1
          rwa [Nat.mul_div_cancel' hru] at this
        exact ⟨⟨hrv, by omega⟩, dvd_mul_right r v⟩
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rcases hd with ⟨⟨hdu, _⟩, hrd⟩
        have hdsq : Squarefree d := husq.squarefree_of_dvd hdu
        have hcop : Nat.Coprime r (d / r) := coprime_div_of_squarefree_dvd hdsq hrd
        have hmul : d = r * (d / r) := (Nat.mul_div_cancel' hrd).symm
        conv_lhs => rw [hmul]
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
        push_cast
        rfl
    rw [hbij]
    have hmoeb : (∑ v ∈ (u / r).divisors, (ArithmeticFunction.moebius v : ℤ)) =
        if u / r = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f (u / r))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] at h
      rw [← h, Nat.sum_divisorsAntidiagonal (f := fun a b =>
        ArithmeticFunction.moebius a * ((if b = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hur_pos : 0 < u / r := Nat.div_pos (Nat.le_of_dvd hu1 hru) hr1
      have hdiv_pos : 0 < (u / r) / v :=
        Nat.div_pos (Nat.le_of_dvd hur_pos (Nat.dvd_of_mem_divisors hv))
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hv) hur_pos)
      simp [hdiv_pos.ne']
    have hmoebR : (∑ v ∈ (u / r).divisors, ((ArithmeticFunction.moebius v : ℤ) : ℝ)) =
        if u / r = 1 then 1 else 0 := by
      have h := congrArg (Int.cast (R := ℝ)) hmoeb
      push_cast at h
      split_ifs at h ⊢ <;> simpa using h
    rw [hmoebR]
    have heq_iff : u / r = 1 ↔ u = r := by
      constructor
      · intro h1
        have := Nat.mul_div_cancel' hru
        rw [h1, mul_one] at this
        exact this.symm
      · intro h1; subst h1; exact Nat.div_self hr1
    by_cases hur : u = r
    · simp [hur, Nat.div_self hr1]
    · have hne : u / r ≠ 1 := fun h => hur (heq_iff.mp h)
      simp [hur, hne]
  have hcollapse :
      ∑ u ∈ (selbergSet q D).filter (fun u => r ∣ u),
        (1 / (Nat.totient u : ℝ)) *
          ∑ d ∈ u.divisors.filter (fun d => r ∣ d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      (1 / (Nat.totient r : ℝ)) * ((ArithmeticFunction.moebius r : ℤ) : ℝ) := by
    rw [Finset.sum_eq_single r]
    · rw [hinner r (Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩)]
      simp
    · intro u hu hune
      rw [hinner u hu]
      simp [hune]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩) hnot
  rw [hcollapse]
  ring

/-- Exact Selberg diagonalization: `∑_{d₁, d₂ ∈ S} λ_{d₁} λ_{d₂} / lcm(d₁, d₂) = 1 / G(q, D)`. -/
theorem selberg_main_term_eq {q D : ℕ} (hD : 1 ≤ D) :
    ∑ d₁ ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D,
        selbergWeight q D d₁ * selbergWeight q D d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
      1 / selbergG q D := by
  have hGpos := selbergG_pos (q := q) hD
  -- Expand `1 / lcm(d₁, d₂) = (1 / (d₁ * d₂)) * ∑_{r ∣ gcd(d₁, d₂)} φ(r)`.
  have hexpand : ∀ d₁ ∈ selbergSet q D, ∀ d₂ ∈ selbergSet q D,
      selbergWeight q D d₁ * selbergWeight q D d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
        ∑ r ∈ selbergSet q D,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (Nat.totient r : ℝ) * (selbergWeight q D d₁ / (d₁ : ℝ)) *
              (selbergWeight q D d₂ / (d₂ : ℝ))
          else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have hd₁1 : 1 ≤ d₁ := (mem_selbergSet.mp hd₁).1
    have hd₂1 : 1 ≤ d₂ := (mem_selbergSet.mp hd₂).1
    have hd₁R : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₁ ≠ 0)
    have hd₂R : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₂ ≠ 0)
    have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁1 hd₂1
    have hlcmR : ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hlcm_pos.ne'
    have hgcd_lcm : (Nat.gcd d₁ d₂ : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    rw [← Finset.sum_filter]
    have hfilt : (selbergSet q D).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext r
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · intro ⟨_, hr1, hr2⟩
        exact ⟨Nat.dvd_gcd hr1 hr2, (Nat.gcd_pos_of_pos_left d₂ hd₁1).ne'⟩
      · intro ⟨hrg, _⟩
        have hr1 : r ∣ d₁ := dvd_trans hrg (Nat.gcd_dvd_left d₁ d₂)
        have hr2 : r ∣ d₂ := dvd_trans hrg (Nat.gcd_dvd_right d₁ d₂)
        exact ⟨dvd_mem_selbergSet hd₁ hr1, hr1, hr2⟩
    rw [hfilt]
    have hfactor :
        ∑ r ∈ (Nat.gcd d₁ d₂).divisors,
          (Nat.totient r : ℝ) * (selbergWeight q D d₁ / (d₁ : ℝ)) *
            (selbergWeight q D d₂ / (d₂ : ℝ)) =
        (∑ r ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient r : ℝ)) *
          ((selbergWeight q D d₁ / (d₁ : ℝ)) * (selbergWeight q D d₂ / (d₂ : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfactor]
    have hsum_tot : (∑ r ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient r : ℝ)) = (Nat.gcd d₁ d₂ : ℝ) := by
      exact_mod_cast Nat.sum_totient (Nat.gcd d₁ d₂)
    rw [hsum_tot]
    field_simp [hd₁R, hd₂R, hlcmR]
    calc
      selbergWeight q D d₁ * selbergWeight q D d₂ * (d₁ : ℝ) * (d₂ : ℝ)
          = (selbergWeight q D d₁ * selbergWeight q D d₂) * ((d₁ : ℝ) * (d₂ : ℝ)) := by ring
      _ = (selbergWeight q D d₁ * selbergWeight q D d₂) *
            ((Nat.gcd d₁ d₂ : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by rw [← hgcd_lcm]
      _ = selbergWeight q D d₁ * selbergWeight q D d₂ * ((Nat.lcm d₁ d₂ : ℕ) : ℝ) *
            (Nat.gcd d₁ d₂ : ℝ) := by ring
  calc
    ∑ d₁ ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D,
        selbergWeight q D d₁ * selbergWeight q D d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)
        = ∑ d₁ ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D, ∑ r ∈ selbergSet q D,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (Nat.totient r : ℝ) * (selbergWeight q D d₁ / (d₁ : ℝ)) *
                (selbergWeight q D d₂ / (d₂ : ℝ))
            else 0 := by
      refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ =>
        hexpand d₁ hd₁ d₂ hd₂
    _ = ∑ r ∈ selbergSet q D, (Nat.totient r : ℝ) *
          (∑ d ∈ (selbergSet q D).filter (fun d => r ∣ d), selbergWeight q D d / (d : ℝ)) ^ 2 := by
      have hcomm1 :
          ∑ d₁ ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D, ∑ r ∈ selbergSet q D,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (Nat.totient r : ℝ) * (selbergWeight q D d₁ / (d₁ : ℝ)) *
                  (selbergWeight q D d₂ / (d₂ : ℝ))
              else 0) =
          ∑ r ∈ selbergSet q D, ∑ d₁ ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (Nat.totient r : ℝ) * (selbergWeight q D d₁ / (d₁ : ℝ)) *
                  (selbergWeight q D d₂ / (d₂ : ℝ))
              else 0) := by
        calc
          _ = ∑ d₁ ∈ selbergSet q D, ∑ r ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D, _ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hcomm1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases hr1 : r ∣ d₁
      · simp only [hr1, true_and, ↓reduceIte]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        split_ifs <;> ring
      · simp [hr1]
    _ = ∑ r ∈ selbergSet q D, (Nat.totient r : ℝ) *
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergG q D * (Nat.totient r : ℝ))) ^ 2 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [sum_selbergWeight_div_eq hD hr]
    _ = (1 / (selbergG q D) ^ 2) * ∑ r ∈ selbergSet q D, (1 : ℝ) / (Nat.totient r : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rcases mem_selbergSet.mp hr with ⟨hr1, _, hrsq, _⟩
      have hφr_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hr1
      have hμ2 : (((ArithmeticFunction.moebius r : ℤ) : ℝ)) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hrsq]
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      field_simp [hGpos.ne', hφr_pos.ne']
      rw [hμ2]
    _ = 1 / selbergG q D := by
      change (1 / (selbergG q D) ^ 2) * selbergG q D = 1 / selbergG q D
      field_simp [hGpos.ne']

end SelbergWeights

section SelbergGLowerBound

private lemma sum_inv_pow_le {p D : ℕ} (hp : 2 ≤ p) :
    ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((p : ℝ) ^ e) ≤ 1 / ((p : ℝ) - 1) := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hgeom : (∑ e ∈ Finset.range D, ((1 : ℝ) / (p : ℝ)) ^ e) * ((1 : ℝ) / (p : ℝ) - 1) =
      ((1 : ℝ) / (p : ℝ)) ^ D - 1 := geom_sum_mul _ D
  have hreindex : ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((p : ℝ) ^ e) =
      ((1 : ℝ) / (p : ℝ)) * ∑ e ∈ Finset.range D, ((1 : ℝ) / (p : ℝ)) ^ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
    · intro e he; simp only [Finset.mem_Icc, Finset.mem_range] at he ⊢; omega
    · intro e₁ he₁ e₂ he₂ h; simp only [Finset.mem_Icc] at he₁ he₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro e he
      simp only [Finset.mem_Icc] at he
      rw [one_div_pow, one_div_mul_one_div, ← pow_succ', Nat.sub_add_cancel he.1]
  rw [hreindex]
  have hsum_eq : ∑ e ∈ Finset.range D, ((1 : ℝ) / (p : ℝ)) ^ e =
      (1 - ((1 : ℝ) / (p : ℝ)) ^ D) / (1 - (1 : ℝ) / (p : ℝ)) := by
    have hne : (1 : ℝ) - (1 : ℝ) / (p : ℝ) ≠ 0 := by
      have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one hppos).mpr hp1
      linarith
    rw [eq_div_iff hne]
    linarith
  rw [hsum_eq]
  have hden : ((1 : ℝ) / (p : ℝ)) * (1 - ((1 : ℝ) / (p : ℝ)) ^ D) / (1 - (1 : ℝ) / (p : ℝ)) =
      (1 - ((1 : ℝ) / (p : ℝ)) ^ D) / ((p : ℝ) - 1) := by
    field_simp [hppos.ne', hpm1.ne']
  rw [← mul_div_assoc, hden]
  apply div_le_div_of_nonneg_right _ hpm1.le
  have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ D := by positivity
  linarith

/-- For any finite set `S` of primes, the sum of `1 / n` over `n ∈ [1, D]` with `n.primeFactors = S`
is at most `∏ p ∈ S, 1 / (p - 1)`. -/
private lemma sum_inv_primeFactors_eq_le (D : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = S), (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    have hf : (Finset.Icc 1 D).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_singleton]
      by_contra hne
      have hgt : 1 < n := by omega
      have hp_mem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd n, by omega⟩
      rw [hn.2] at hp_mem
      exact Finset.notMem_empty _ hp_mem
    calc
      ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = ∅), (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 : ℝ) / ((p : ℝ) - 1) := by simp
  | insert p S hpS ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS_prime : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let M : Finset ℕ := (Finset.Icc 1 D).filter (fun m => m.primeFactors = S)
    let A : Finset ℕ := (Finset.Icc 1 D).filter (fun n => n.primeFactors = insert p S)
    -- Map `n ∈ A` injectively to `(n.factorization p, n / p ^ (n.factorization p)) ∈ Icc 1 D ×ˢ M`.
    let splitFn : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    have hsplit_mem : ∀ n ∈ A, splitFn n ∈ Finset.Icc 1 D ×ˢ M := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnD⟩, hpf⟩
      have hp_mem : p ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_self p S
      have he_pos : 1 ≤ n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp_mem))
      have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have he_le : n.factorization p ≤ D := by
        have h1 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
        have h2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
          Nat.pow_le_pow_left hp_prime.two_le _
        have h3 : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd hn1 hdvd
        omega
      let m := n / p ^ (n.factorization p)
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) (pow_pos hp_prime.pos _)
      have hmD : m ≤ D := le_trans (Nat.div_le_self n _) hnD
      have hmn : p ^ (n.factorization p) * m = n := Nat.mul_div_cancel' hdvd
      have hm_ndvd : ¬ p ∣ m := by
        intro hpm
        have hdvd2 : p ^ (n.factorization p + 1) ∣ n := by
          rcases hpm with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have h1 : p ^ (n.factorization p + 1) * c = p ^ (n.factorization p) * (p * c) := by
            rw [pow_succ]; ring
          rw [h1, ← hc, hmn]
        have hle := (hp_prime.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hdvd2
        omega
      have hmpf : m.primeFactors = S := by
        ext r
        constructor
        · intro hr
          have hr_n : r ∈ n.primeFactors := by
            rw [Nat.mem_primeFactors] at hr ⊢
            exact ⟨hr.1, dvd_trans hr.2.1 (Nat.div_dvd_of_dvd hdvd), by omega⟩
          rw [hpf, Finset.mem_insert] at hr_n
          rcases hr_n with rfl | hrS
          · exact absurd (Nat.dvd_of_mem_primeFactors hr) hm_ndvd
          · exact hrS
        · intro hrS
          have hr_n : r ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_of_mem hrS
          have hr_prime : Nat.Prime r := hS_prime r hrS
          have hr_ne : r ≠ p := fun h => hpS (h ▸ hrS)
          have hr_dvd_n : r ∣ p ^ (n.factorization p) * m := by
            rw [hmn]; exact Nat.dvd_of_mem_primeFactors hr_n
          have hcop : Nat.Coprime r (p ^ (n.factorization p)) :=
            ((Nat.coprime_primes hr_prime hp_prime).mpr hr_ne).pow_right _
          exact Nat.mem_primeFactors.mpr ⟨hr_prime, hcop.dvd_of_dvd_mul_left hr_dvd_n, by omega⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he_pos, he_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmD⟩, hmpf⟩⟩
    have hsplit_inj : ∀ n₁ ∈ A, ∀ n₂ ∈ A, splitFn n₁ = splitFn n₂ → n₁ = n₂ := by
      intro n₁ _ n₂ _ heq
      rcases Prod.mk.inj heq with ⟨he, hm⟩
      have h1 := Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p)
      have h2 := Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p)
      rw [← h1, ← h2, hm, he]
    have hterm : ∀ n ∈ A, (1 : ℝ) / (n : ℝ) =
        (1 : ℝ) / ((p : ℝ) ^ (splitFn n).1) * ((1 : ℝ) / ((splitFn n).2 : ℝ)) := by
      intro n _
      dsimp [splitFn]
      have hm := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hmR : ((p : ℝ) ^ (n.factorization p)) * ((n / p ^ (n.factorization p) : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hm
      rw [← hmR]
      ring
    calc
      ∑ n ∈ A, (1 : ℝ) / (n : ℝ)
          = ∑ n ∈ A, (1 : ℝ) / ((p : ℝ) ^ (splitFn n).1) * ((1 : ℝ) / ((splitFn n).2 : ℝ)) :=
        Finset.sum_congr rfl hterm
      _ = ∑ x ∈ A.image splitFn, (1 : ℝ) / ((p : ℝ) ^ x.1) * ((1 : ℝ) / (x.2 : ℝ)) := by
        symm; exact Finset.sum_image (fun x hx y hy h => hsplit_inj x hx y hy h)
      _ ≤ ∑ x ∈ Finset.Icc 1 D ×ˢ M, (1 : ℝ) / ((p : ℝ) ^ x.1) * ((1 : ℝ) / (x.2 : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro x hx; rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩; exact hsplit_mem n hn
      _ = (∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((p : ℝ) ^ e)) * (∑ m ∈ M, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => by dsimp only; rw [Finset.mul_sum]
      _ ≤ (1 / ((p : ℝ) - 1)) * ∏ q ∈ S, (1 : ℝ) / ((q : ℝ) - 1) := by
        refine mul_le_mul (sum_inv_pow_le hp_prime.two_le) (ih hS_prime)
          (Finset.sum_nonneg fun _ _ => by positivity) ?_
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      _ = ∏ q ∈ insert p S, (1 : ℝ) / ((q : ℝ) - 1) := by
        rw [Finset.prod_insert hpS]

private lemma totient_squarefree_eq_prod {r : ℕ} (hr1 : 1 ≤ r) (hrsq : Squarefree r) :
    (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
  have h1 : Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_prod_factorization (by omega : r ≠ 0)]
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hfac1 : r.factorization p = 1 := by
      have hge : 1 ≤ r.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
      have hle : r.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hdvd : p ^ 2 ∣ r :=
          (hp_prime.pow_dvd_iff_le_factorization (by omega : r ≠ 0)).mpr hgt
        have hunit := hrsq p (by simpa [sq] using hdvd)
        exact hp_prime.not_isUnit hunit
      omega
    rw [hfac1]
    simp
  rw [h1, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by omega : p - 1 + 1 = p)
  linarith

private lemma harmonic_sum_ge_log (M : ℕ) :
    Real.log ((M + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) := by
  induction M with
  | zero => simp [Real.log_one]
  | succ M ih =>
    have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hM2 : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((M + 2 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) ≤
        1 / ((M + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hM2.ne' hM1.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hM2 hM1)
      have heq : ((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 = 1 / ((M + 1 : ℕ) : ℝ) := by
        field_simp [hM1.ne']
        push_cast
        ring
      linarith
    linarith

/-- Logarithmic lower bound: `selbergG q D ≥ (1 / q) * log (D / q)` for `2 ≤ q ≤ D`. -/
theorem selbergG_ge_log {q D : ℕ} (hq : 2 ≤ q) (hD : q ≤ D) :
    Real.log ((D : ℝ) / (q : ℝ)) / (q : ℝ) ≤ selbergG q D := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Step 1: `∑_{n ∈ Icc 1 D, Coprime n q} 1 / n ≤ selbergG q D` via radical `rad n`.
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_mem : ∀ n ∈ (Finset.Icc 1 D).filter (fun n => Nat.Coprime n q),
      rad n ∈ selbergSet q D := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnD⟩, hncop⟩
    have hrad_dvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hrad_sq : Squarefree (rad n) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hprod_sq : ∀ S : Finset ℕ, (∀ r ∈ S, Nat.Prime r) → ¬ (p * p ∣ ∏ r ∈ S, r) := by
        intro S hSp hpp
        induction S using Finset.induction_on with
        | empty =>
          simp at hpp
          have := hp.two_le
          omega
        | insert a S ha ih =>
          rw [Finset.prod_insert ha] at hpp
          have ha_prime : Nat.Prime a := hSp a (Finset.mem_insert_self a S)
          have hS_prime : ∀ r ∈ S, Nat.Prime r := fun r hr => hSp r (Finset.mem_insert_of_mem hr)
          by_cases hpa : p = a
          · subst hpa
            have hd2 : p ∣ ∏ r ∈ S, r := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
            have hmem : ∀ T : Finset ℕ, (∀ r ∈ T, Nat.Prime r) → p ∣ ∏ r ∈ T, r → p ∈ T := by
              intro T hTp hdT
              induction T using Finset.induction_on with
              | empty =>
                simp at hdT
                have := hp.two_le; omega
              | insert b T hb ihT =>
                rw [Finset.prod_insert hb] at hdT
                rcases hp.dvd_mul.mp hdT with hpb | hpT
                · have hb_p := hTp b (Finset.mem_insert_self b T)
                  have := (Nat.prime_dvd_prime_iff_eq hp hb_p).mp hpb
                  subst this
                  exact Finset.mem_insert_self p T
                · exact Finset.mem_insert_of_mem
                    (ihT (fun r hr => hTp r (Finset.mem_insert_of_mem hr)) hpT)
            exact ha (hmem S hS_prime hd2)
          · have hcop : Nat.Coprime (p * p) a :=
              ((Nat.coprime_primes hp ha_prime).mpr hpa).mul_left
                ((Nat.coprime_primes hp ha_prime).mpr hpa)
            exact ih hS_prime (hcop.dvd_of_dvd_mul_left hpp)
      exact hprod_sq n.primeFactors (fun r hr => Nat.prime_of_mem_primeFactors hr) hdvd
    rw [mem_selbergSet]
    exact ⟨Nat.pos_of_dvd_of_pos hrad_dvd hn1, le_trans (Nat.le_of_dvd hn1 hrad_dvd) hnD,
      hrad_sq, hncop.coprime_dvd_left hrad_dvd⟩
  have hrad_pf : ∀ n : ℕ, 1 ≤ n → (rad n).primeFactors = n.primeFactors := by
    intro n hn1
    ext p
    simp only [Nat.mem_primeFactors]
    have hrad_dvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hrad_ne : rad n ≠ 0 := (Nat.pos_of_dvd_of_pos hrad_dvd hn1).ne'
    constructor
    · intro ⟨hp, hprad, _⟩
      exact ⟨hp, dvd_trans hprad hrad_dvd, by omega⟩
    · intro ⟨hp, hpn, _⟩
      have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
      exact ⟨hp, Finset.dvd_prod_of_mem _ hpm, hrad_ne⟩
  have hstep1 :
      ∑ n ∈ (Finset.Icc 1 D).filter (fun n => Nat.Coprime n q), (1 : ℝ) / (n : ℝ) ≤
        selbergG q D := by
    let C := (Finset.Icc 1 D).filter (fun n => Nat.Coprime n q)
    have hpart : ∑ n ∈ C, (1 : ℝ) / (n : ℝ) =
        ∑ r ∈ selbergSet q D, ∑ n ∈ C.filter (fun n => rad n = r), (1 : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    rw [hpart]
    unfold selbergG
    refine Finset.sum_le_sum fun r hr => ?_
    rcases mem_selbergSet.mp hr with ⟨hr1, _, hrsq, _⟩
    have hsub : C.filter (fun n => rad n = r) ⊆
        (Finset.Icc 1 D).filter (fun n => n.primeFactors = r.primeFactors) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hnC, hrad_eq⟩
      have hnIcc := (Finset.mem_filter.mp hnC).1
      refine ⟨hnIcc, ?_⟩
      rw [← hrad_eq, hrad_pf n (Finset.mem_Icc.mp hnIcc).1]
    calc
      ∑ n ∈ C.filter (fun n => rad n = r), (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.primeFactors = r.primeFactors),
              (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∏ p ∈ r.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) :=
        sum_inv_primeFactors_eq_le D r.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      _ = (1 : ℝ) / (Nat.totient r : ℝ) := by
        rw [totient_squarefree_eq_prod hr1 hrsq, one_div, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun _ _ => by rw [one_div]
  -- Step 2: Bound `∑_{n ∈ Icc 1 D, Coprime n q} 1 / n` using `n = q * j + 1`.
  let M : ℕ := (D - 1) / q
  have hstep2 : (1 / (q : ℝ)) * ∑ j ∈ Finset.Icc 1 (M + 1), (1 : ℝ) / (j : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 D).filter (fun n => Nat.Coprime n q), (1 : ℝ) / (n : ℝ) := by
    let f : ℕ → ℕ := fun j => q * (j - 1) + 1
    have hf_mem : ∀ j ∈ Finset.Icc 1 (M + 1),
        f j ∈ (Finset.Icc 1 D).filter (fun n => Nat.Coprime n q) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hle : q * (j - 1) ≤ D - 1 := by
        calc q * (j - 1) ≤ q * M := Nat.mul_le_mul_left q (by omega)
          _ ≤ D - 1 := Nat.mul_div_le (D - 1) q
      refine ⟨⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, ?_⟩
      dsimp [f]
      rw [add_comm, Nat.coprime_add_mul_left_left]
      exact Nat.coprime_one_left q
    have hf_inj : ∀ j₁ ∈ Finset.Icc 1 (M + 1), ∀ j₂ ∈ Finset.Icc 1 (M + 1),
        f j₁ = f j₂ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Icc] at hj₁ hj₂
      dsimp [f] at heq
      have hmul : q * (j₁ - 1) = q * (j₂ - 1) := by omega
      have hsub := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmul
      omega
    calc
      (1 / (q : ℝ)) * ∑ j ∈ Finset.Icc 1 (M + 1), (1 : ℝ) / (j : ℝ)
          = ∑ j ∈ Finset.Icc 1 (M + 1), (1 : ℝ) / ((q : ℝ) * (j : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.Icc 1 (M + 1), (1 : ℝ) / (f j : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        apply one_div_le_one_div_of_le (by dsimp [f]; positivity)
        have hnat : f j ≤ q * j := by
          dsimp [f]
          have : q * j = q * (j - 1) + q := by
            conv_lhs => rw [← Nat.sub_add_cancel hj.1]
            ring
          omega
        exact_mod_cast hnat
      _ = ∑ n ∈ (Finset.Icc 1 (M + 1)).image f, (1 : ℝ) / (n : ℝ) := by
        symm; exact Finset.sum_image (fun x hx y hy h => hf_inj x hx y hy h)
      _ ≤ ∑ n ∈ (Finset.Icc 1 D).filter (fun n => Nat.Coprime n q), (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro n hn; rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩; exact hf_mem j hj
  -- Step 3: `D / q ≤ M + 2`, so `log (D / q) ≤ log (M + 2) ≤ ∑_{j=1}^{M+1} 1 / j`.
  have hlog_le : Real.log ((D : ℝ) / (q : ℝ)) ≤ Real.log ((M + 2 : ℕ) : ℝ) := by
    apply Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < D)) hqpos)
    rw [div_le_iff₀ hqpos]
    have hnat : D ≤ (M + 2) * q := by
      have hdiv := Nat.div_add_mod (D - 1) q
      have hmod : (D - 1) % q < q := Nat.mod_lt (D - 1) (by omega)
      have hqM : D - 1 < q * (M + 1) := by dsimp [M]; nlinarith
      have hD1 : D ≤ q * (M + 1) + 1 := by omega
      nlinarith
    exact_mod_cast hnat
  calc
    Real.log ((D : ℝ) / (q : ℝ)) / (q : ℝ)
        = (1 / (q : ℝ)) * Real.log ((D : ℝ) / (q : ℝ)) := by ring
    _ ≤ (1 / (q : ℝ)) * Real.log ((M + 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ ≤ (1 / (q : ℝ)) * ∑ j ∈ Finset.Icc 1 (M + 1), (1 : ℝ) / (j : ℝ) :=
      mul_le_mul_of_nonneg_left (harmonic_sum_ge_log (M + 1)) (by positivity)
    _ ≤ ∑ n ∈ (Finset.Icc 1 D).filter (fun n => Nat.Coprime n q), (1 : ℝ) / (n : ℝ) := hstep2
    _ ≤ selbergG q D := hstep1

end SelbergGLowerBound

section SelbergUpperBound

/-- Selberg Lambda^2 quadratic upper bound for primes `p > D` in a finite set `A ⊆ [1, ∞)`. -/
theorem selberg_prime_upper_bound {q D : ℕ} (hD : 1 ≤ D) (A : Finset ℕ) (hA : ∀ n ∈ A, 1 ≤ n) :
    (((A.filter (fun p => p.Prime ∧ D < p)).card : ℝ)) ≤
      ∑ d₁ ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D,
        selbergWeight q D d₁ * selbergWeight q D d₂ *
          (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) := by
  let P := A.filter (fun p => p.Prime ∧ D < p)
  have hsub : P ⊆ A := Finset.filter_subset _ A
  have hone : ∀ p ∈ P, (∑ d ∈ p.divisors, selbergWeight q D d) ^ 2 = 1 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hprime, hDp⟩
    have hsum : ∑ d ∈ p.divisors, selbergWeight q D d = 1 := by
      rw [Finset.sum_eq_single 1]
      · exact selbergWeight_one hD
      · intro d hd hd1
        rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mem_divisors hd) with rfl | rfl
        · exact absurd rfl hd1
        · apply selbergWeight_of_not_mem
          intro hpS
          have := (mem_selbergSet.mp hpS).2.1
          omega
      · intro hnot
        exact absurd (Nat.one_mem_divisors.mpr hprime.ne_zero) hnot
    rw [hsum, one_pow]
  have hsq_le : ((P.card : ℝ)) ≤ ∑ n ∈ A, (∑ d ∈ n.divisors, selbergWeight q D d) ^ 2 := by
    calc
      ((P.card : ℝ)) = ∑ _p ∈ P, (1 : ℝ) := by simp
      _ = ∑ p ∈ P, (∑ d ∈ p.divisors, selbergWeight q D d) ^ 2 :=
        Finset.sum_congr rfl fun p hp => (hone p hp).symm
      _ ≤ ∑ n ∈ A, (∑ d ∈ n.divisors, selbergWeight q D d) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hexpand :
      ∑ n ∈ A, (∑ d ∈ n.divisors, selbergWeight q D d) ^ 2 =
        ∑ d₁ ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D,
          selbergWeight q D d₁ * selbergWeight q D d₂ *
            (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) := by
    have hinner : ∀ n ∈ A,
        ∑ d ∈ n.divisors, selbergWeight q D d =
          ∑ d ∈ selbergSet q D, if d ∣ n then selbergWeight q D d else 0 := by
      intro n hnA
      have hn0 : n ≠ 0 := Nat.ne_of_gt (hA n hnA)
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset ?_ ?_
      · intro d hd
        rw [Finset.mem_filter] at hd
        exact Nat.mem_divisors.mpr ⟨hd.2, hn0⟩
      · intro d hd hnot
        rw [Finset.mem_filter] at hnot
        have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hd_nmem : d ∉ selbergSet q D := fun h => hnot ⟨h, hd_dvd⟩
        exact selbergWeight_of_not_mem hd_nmem
    calc
      ∑ n ∈ A, (∑ d ∈ n.divisors, selbergWeight q D d) ^ 2
          = ∑ n ∈ A, (∑ d ∈ selbergSet q D, if d ∣ n then selbergWeight q D d else 0) ^ 2 :=
        Finset.sum_congr rfl fun n hn => by rw [hinner n hn]
      _ = ∑ n ∈ A, ∑ d₁ ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D,
            if Nat.lcm d₁ d₂ ∣ n then selbergWeight q D d₁ * selbergWeight q D d₂ else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h1 : d₁ ∣ n <;> by_cases h2 : d₂ ∣ n
        · have hl : Nat.lcm d₁ d₂ ∣ n := Nat.lcm_dvd h1 h2
          simp [h1, h2, hl]
        · have hl : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) h)
          simp [h1, h2, hl]
        · have hl : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h)
          simp [h1, h2, hl]
        · have hl : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h)
          simp [h1, h2, hl]
      _ = ∑ d₁ ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D, ∑ n ∈ A,
            if Nat.lcm d₁ d₂ ∣ n then selbergWeight q D d₁ * selbergWeight q D d₂ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ selbergSet q D, ∑ d₂ ∈ selbergSet q D,
            selbergWeight q D d₁ * selbergWeight q D d₂ *
              (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) := by
        refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

end SelbergUpperBound

end Maynard2019PrimesMissingDecimalDigit
