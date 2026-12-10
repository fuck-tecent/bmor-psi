import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P014

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Basic.
Source SHA256 f13bf7f0ca08c53175da81da162c7a5a7438c45f4af821ea6ada483150da769b; Git blob 3bf8fcbdb67808f6623978c8eb2d879e913f8ae9.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Block H-A (Section 3 of the fixed-shift paper), basic facts: the admissible family,
the mark sets, the elements of `A`, the size of `V`, the divisor bound for divisors of
elements of `A`, the major-arc kernel bound, and the size conditions on `L = log x`.
Forked from KcTargetThm26BilinearV2/Minor/Red/Marks.lean and Facts.lean (owner KSA). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

/-! ## The family -/

lemma lam_one_pos {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family x k lam B₀ θ₂)
    (hB : 0 < B₀) (hL : 1 < Real.log x) : 0 < lam 1 :=
  lt_of_lt_of_le (mul_pos hB (Real.log_pos hL)) hF.1

lemma lam_one_le {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family x k lam B₀ θ₂)
    (hB : 0 < B₀) (hL : 1 < Real.log x) : ∀ i : ℕ, 1 ≤ i → i ≤ k → lam 1 ≤ lam i := by
  have h1 := lam_one_pos hF hB hL
  intro i hi hik
  induction i with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_rfl
    · have ihn := ih hn (by omega)
      have h7 := hF.2.2 n hn (by omega)
      linarith

lemma lam_seven_le {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family x k lam B₀ θ₂)
    (hB : 0 < B₀) (hL : 1 < Real.log x) :
    ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → 7 * lam i ≤ lam j := by
  have h1 := lam_one_pos hF hB hL
  have hle := lam_one_le hF hB hL
  intro i j hi hij hjk
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge i n with hlt | hge
    · have ihn := ih hlt (by omega)
      have h7 := hF.2.2 n (by omega) (by omega)
      have hpos : 0 ≤ lam n := le_trans h1.le (hle n (by omega) (by omega))
      linarith
    · have hin : i = n := by omega
      subst hin
      exact hF.2.2 i hi (by omega)

lemma lam_mono {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family x k lam B₀ θ₂)
    (hB : 0 < B₀) (hL : 1 < Real.log x) :
    ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ k → lam i ≤ lam j := by
  intro i j hi hij hjk
  rcases Nat.lt_or_ge i j with hlt | hge
  · have h7 := lam_seven_le hF hB hL i j hi hlt hjk
    have hpos : 0 < lam i :=
      lt_of_lt_of_le (lam_one_pos hF hB hL) (lam_one_le hF hB hL i hi (by omega))
    linarith
  · have : i = j := by omega
    subst this; exact le_rfl

/-! ## Mark sets -/

lemma mem_markSet {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {i : Fin k} {ℓ : ℕ} :
    ℓ ∈ markSet x N k lam i ↔ (1 ≤ ℓ ∧ ℓ ≤ Nat.floor (5 * x) + N.natAbs) ∧ Nat.Prime ℓ ∧
      Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := by
  unfold markSet
  rw [Finset.mem_filter, Finset.mem_Icc]

lemma markSet_disjoint {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (markSet x N k lam i) (markSet x N k lam j) := by
  rw [Finset.disjoint_left]
  intro ℓ hi hj
  rw [mem_markSet] at hi hj
  have h1 := lam_one_pos hF hB hL
  have hle := lam_one_le hF hB hL
  have h7 := lam_seven_le hF hB hL
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hlt' : (i : ℕ) < (j : ℕ) := hlt
    have hs := h7 ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
    have hpos : 0 < lam ((i : ℕ) + 1) := lt_of_lt_of_le h1 (hle _ (by omega) (by omega))
    have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (lam ((j : ℕ) + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [hi.2.2.2, hj.2.2.1]
  · have hgt' : (j : ℕ) < (i : ℕ) := hgt
    have hs := h7 ((j : ℕ) + 1) ((i : ℕ) + 1) (by omega) (by omega) (by omega)
    have hpos : 0 < lam ((j : ℕ) + 1) := lt_of_lt_of_le h1 (hle _ (by omega) (by omega))
    have hexp : Real.exp (2 * lam ((j : ℕ) + 1)) ≤ Real.exp (lam ((i : ℕ) + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [hj.2.2.2, hi.2.2.1]

/-- Elements of `A` are products of one mark from each `P i`. -/
lemma inA_prod {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j))
    {a : ℕ} (hA : InA x N k lam a) :
    ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSet x N k lam i) ∧ a = ∏ i, f i := by
  classical
  obtain ⟨hsq, hcard, hone⟩ := hA
  have hex : ∀ i : Fin k, ∃ y, a.primeFactors.filter (fun ℓ => ℓ ∈ markSet x N k lam i) = {y} :=
    fun i => Finset.card_eq_one.mp (by convert hone i)
  choose f hf using hex
  have hfmem : ∀ i, f i ∈ a.primeFactors ∧ f i ∈ markSet x N k lam i := by
    intro i
    have : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ markSet x N k lam i) := by
      rw [hf i]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp this
  have hinj : Function.Injective f := by
    intro i j hfij
    by_contra hne
    have hd := hdisj i j hne
    have hi := (hfmem i).2
    rw [hfij] at hi
    exact Finset.disjoint_left.mp hd hi (hfmem j).2
  have hsub : Finset.univ.image f ⊆ a.primeFactors := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hfmem i).1
  have hcardim : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have heq : Finset.univ.image f = a.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardim, hcard])
  refine ⟨f, fun i => (hfmem i).2, ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsq, ← heq, Finset.prod_image]
  intro y _ z _ hyz
  exact hinj hyz

open Classical in
/-- Facts on the elements of `A_Y`. -/
lemma AY_facts {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {Y a : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    (ha : a ∈ AY x N k lam Y) :
    (Y ≤ a ∧ a ≤ 4 * Y) ∧ Squarefree a ∧ a.primeFactors.card = k ∧
      ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSet x N k lam i) ∧ a = ∏ i, f i := by
  unfold AY at ha
  obtain ⟨haI, hA⟩ := Finset.mem_filter.mp ha
  exact ⟨Finset.mem_Icc.mp haI, hA.1, hA.2.1,
    inA_prod (fun i j hij => markSet_disjoint hF hB hL hij) hA⟩

/-- Marks lie in `(exp λ₁, exp(2 L^θ₂)]`. -/
lemma mark_bounds {x : ℝ} {N : ℤ} {k p : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) {i : Fin k}
    (hp : p ∈ markSet x N k lam i) :
    Real.exp (lam 1) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Real.log x ^ θ₂) := by
  have hfi := mem_markSet.mp hp
  have h1 : lam 1 ≤ lam ((i : ℕ) + 1) := lam_one_le hF hB hL ((i : ℕ) + 1) (by omega) (by omega)
  have hlk : lam ((i : ℕ) + 1) ≤ lam k :=
    lam_mono hF hB hL ((i : ℕ) + 1) k (by omega) (by omega) le_rfl
  have hk2 : lam k ≤ Real.log x ^ θ₂ := hF.2.1
  exact ⟨lt_of_le_of_lt (Real.exp_le_exp.mpr h1) hfi.2.2.1,
    hfi.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩

/-- Prime factors of elements of `A_Y` are marks. -/
lemma AY_prime_mark {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {Y a p : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    (ha : a ∈ AY x N k lam Y) (hp : p.Prime) (hpa : p ∣ a) :
    Real.exp (lam 1) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Real.log x ^ θ₂) := by
  obtain ⟨_, _, _, f, hf, heq⟩ := AY_facts hF hB hL ha
  rw [heq] at hpa
  obtain ⟨i, _, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpa
  have hfi := mem_markSet.mp (hf i)
  have : p = f i := (Nat.prime_dvd_prime_iff_eq hp hfi.2.1).mp hpi
  exact mark_bounds hF hB hL (this ▸ hf i)

/-- Elements of `A_Y` are at most `exp(2 k L^θ₂)`. -/
lemma AY_le_exp {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {Y a : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    (ha : a ∈ AY x N k lam Y) :
    (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) := by
  obtain ⟨_, _, _, f, hf, heq⟩ := AY_facts hF hB hL ha
  rw [heq, Nat.cast_prod]
  calc ∏ i, ((f i : ℕ) : ℝ) ≤ ∏ _i : Fin k, Real.exp (2 * Real.log x ^ θ₂) :=
        KcThm26.MinRed.prod_le_prod_nonneg (fun i _ => Nat.cast_nonneg _)
          (fun i _ => (mark_bounds hF hB hL (hf i)).2)
    _ = Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; ring_nf

lemma sum_fin_lam (k : ℕ) (lam : ℕ → ℝ) :
    ∑ i : Fin k, lam ((i : ℕ) + 1) = ∑ i ∈ Finset.Icc 1 k, lam i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => lam (i + 1)) k]
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext y; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), add_comm]

/-- Elements of `A` lie in `(exp Λ, exp 2Λ]`, `Λ = Σ λ_i`. -/
lemma InA_exp_bounds {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {a : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) (hk : 1 ≤ k)
    (hA : InA x N k lam a) :
    Real.exp (∑ i ∈ Finset.Icc 1 k, lam i) < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) := by
  obtain ⟨f, hf, heq⟩ := inA_prod (fun i j hij => markSet_disjoint hF hB hL hij) hA
  rw [← sum_fin_lam, heq, Nat.cast_prod, Real.exp_sum, Finset.mul_sum, Real.exp_sum]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨Finset.prod_lt_prod_of_nonempty₀ (fun i _ => Real.exp_pos _)
    (fun i _ => (mem_markSet.mp (hf i)).2.2.1) hne, ?_⟩
  exact KcThm26.MinRed.prod_le_prod_nonneg (fun i _ => Nat.cast_nonneg _)
    (fun i _ => (mem_markSet.mp (hf i)).2.2.2)

/-! ## The size of `V` -/

lemma Vmass_nonneg (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : 0 ≤ Vmass x N k lam :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- `V ≥ 24^(-k)` once `λ₁ ≥ 40` and `exp(2 λ_k) ≤ 5x`. -/
lemma Vmass_lower {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) (h40 : 40 ≤ lam 1)
    (hk5 : Real.exp (2 * lam k) ≤ 5 * x) :
    ((1 : ℝ) / 24) ^ k ≤ Vmass x N k lam := by
  classical
  have hper : ∀ i : Fin k, (1 : ℝ) / 24 ≤ ∑ p ∈ markSet x N k lam i, (1 : ℝ) / (p : ℝ) := by
    intro i
    set T : ℝ := lam ((i : ℕ) + 1) with hTdef
    have hT1 : lam 1 ≤ T := lam_one_le hF hB hL _ (by omega) (by omega)
    have hTk : T ≤ lam k := lam_mono hF hB hL _ _ (by omega) (by omega) le_rfl
    have hge := KcThm26.MinRed.sum_inv_primes_exp_interval_ge (le_trans h40 hT1)
    refine le_trans hge (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hp5 : (p : ℝ) ≤ 5 * x :=
      le_trans hp_le_exp (le_trans (Real.exp_le_exp.mpr (by linarith)) hk5)
    refine mem_markSet.mpr ⟨⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hgt, hp_le_exp⟩
    have : p ≤ Nat.floor (5 * x) := Nat.le_floor hp5
    omega
  unfold Vmass
  calc ((1 : ℝ) / 24) ^ k = ∏ _i : Fin k, ((1 : ℝ) / 24) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin k, ∑ p ∈ markSet x N k lam i, (1 : ℝ) / (p : ℝ) :=
        KcThm26.MinRed.prod_le_prod_nonneg (fun _ _ => by positivity) (fun i _ => hper i)

/-! ## Divisor bounds -/

lemma card_divisors_le_of_sqf {a : ℕ} {k : ℕ} (hsq : Squarefree a) (hcard : a.primeFactors.card = k)
    {ℓ : ℕ} (hℓ : ℓ ∣ a) : ℓ.divisors.card ≤ 2 ^ k := by
  have ha0 : a ≠ 0 := hsq.ne_zero
  calc ℓ.divisors.card ≤ a.divisors.card := Finset.card_le_card (Nat.divisors_subset_of_dvd ha0 hℓ)
    _ = ∏ p ∈ a.primeFactors, (a.factorization p + 1) := Nat.card_divisors ha0
    _ ≤ ∏ _p ∈ a.primeFactors, 2 :=
        Finset.prod_le_prod (fun p _ => by have := hsq.natFactorization_le_one p; omega)
    _ = 2 ^ k := by rw [Finset.prod_const, hcard]

/-- The `τ₄`-type sum of KcShiftLem31 for a divisor of an element of `A`. -/
lemma tau4_le_of_sqf {a : ℕ} {k : ℕ} (hsq : Squarefree a) (hcard : a.primeFactors.card = k)
    {ℓ : ℕ} (hℓ : ℓ ∣ a) :
    (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ / d₁).divisors, (((ℓ / (d₁ * d₂)).divisors).card : ℝ)) ≤
      (8 : ℝ) ^ k := by
  have ha0 : a ≠ 0 := hsq.ne_zero
  have hdiv : ∀ m, m ∣ a → (m.divisors.card : ℝ) ≤ 2 ^ k := by
    intro m hm
    exact_mod_cast card_divisors_le_of_sqf hsq hcard hm
  have hinner : ∀ d₁ ∈ ℓ.divisors, (∑ d₂ ∈ (ℓ / d₁).divisors,
      (((ℓ / (d₁ * d₂)).divisors).card : ℝ)) ≤ (2 : ℝ) ^ k * 2 ^ k := by
    intro d₁ hd₁
    have hd1 : d₁ ∣ ℓ := Nat.dvd_of_mem_divisors hd₁
    have hl1 : ℓ / d₁ ∣ a := (Nat.div_dvd_of_dvd hd1).trans hℓ
    calc (∑ d₂ ∈ (ℓ / d₁).divisors, (((ℓ / (d₁ * d₂)).divisors).card : ℝ))
        ≤ ∑ _d₂ ∈ (ℓ / d₁).divisors, (2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun d₂ hd₂ => hdiv _ ?_
          have hd2 : d₂ ∣ ℓ / d₁ := Nat.dvd_of_mem_divisors hd₂
          rw [← Nat.div_div_eq_div_mul]
          exact (Nat.div_dvd_of_dvd hd2).trans hl1
      _ = ((ℓ / d₁).divisors.card : ℝ) * 2 ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ k * 2 ^ k := by
          exact mul_le_mul_of_nonneg_right (hdiv _ hl1) (by positivity)
  calc (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (ℓ / d₁).divisors, (((ℓ / (d₁ * d₂)).divisors).card : ℝ))
      ≤ ∑ _d₁ ∈ ℓ.divisors, (2 : ℝ) ^ k * 2 ^ k := Finset.sum_le_sum hinner
    _ = (ℓ.divisors.card : ℝ) * (2 ^ k * 2 ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * (2 ^ k * 2 ^ k) :=
        mul_le_mul_of_nonneg_right (hdiv _ hℓ) (by positivity)
    _ = (8 : ℝ) ^ k := by
        rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]; ring

/-! ## Size conditions on `L = log x` -/

lemma rpow_gap {a b K L : ℝ} (hab : a < b) (hK : 0 < K) (hL1 : 1 ≤ L)
    (hL : K ^ (1 / (b - a)) ≤ L) : K * L ^ a ≤ L ^ b := by
  have hLpos : 0 < L := by linarith
  have hba : 0 < b - a := by linarith
  have h1 : K ≤ L ^ (b - a) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hL hba.le
    rwa [← Real.rpow_mul hK.le, one_div_mul_cancel hba.ne', Real.rpow_one] at this
  calc K * L ^ a ≤ L ^ (b - a) * L ^ a :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le _)
    _ = L ^ b := by rw [← Real.rpow_add hLpos]; congr 1; ring

/-- The size conditions on `L` used in block H-A. -/
lemma L_large {θ₂ ζ : ℝ} {k : ℕ} (N : ℤ) (hθ : 0 < θ₂) (hθ1 : θ₂ < 1) (hθζ : θ₂ < ζ)
    (hk : 1 ≤ k) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      Real.exp 20 ≤ L ∧ 2 * ((N.natAbs : ℝ) + 1) ≤ L ∧ 4 * L ^ θ₂ ≤ L ^ ζ ∧
      32 * (k : ℝ) * L ^ θ₂ ≤ L := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set T3 : ℝ := (4 : ℝ) ^ (1 / (ζ - θ₂))
  set T4 : ℝ := (32 * (k : ℝ)) ^ (1 / (1 - θ₂))
  refine ⟨max (max (Real.exp 20) (2 * ((N.natAbs : ℝ) + 1))) (max (max T3 T4) 1),
    le_trans (le_max_right _ _) (le_max_right _ _), fun L hL => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h9⟩ := hL
  refine ⟨h1, h2, rpow_gap hθζ (by norm_num) h9 h3, ?_⟩
  have := rpow_gap (a := θ₂) (b := 1) (K := 32 * (k : ℝ)) hθ1 (by positivity) h9 h4
  rwa [Real.rpow_one] at this

/-- From `L` large to `x` large. -/
lemma x_large {θ₂ ζ : ℝ} {k : ℕ} (N : ℤ) (hθ : 0 < θ₂) (hθ1 : θ₂ < 1) (hθζ : θ₂ < ζ)
    (hk : 1 ≤ k) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      0 < x ∧ Real.exp 20 ≤ Real.log x ∧ 2 * ((N.natAbs : ℝ) + 1) ≤ Real.log x ∧
      4 * Real.log x ^ θ₂ ≤ Real.log x ^ ζ ∧ 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x := by
  obtain ⟨L₀, hL₀, hL⟩ := L_large (ζ := ζ) (k := k) N hθ hθ1 hθζ hk
  refine ⟨max 3 (Real.exp L₀), le_max_left _ _, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hlog : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact le_trans (le_max_right _ _) hx
  exact ⟨hxpos, hL _ hlog⟩

/-! ## The major-arc kernel -/

lemma vol_majorArcs (L A₀ : ℝ) (Y : ℕ) (hY : 1 ≤ Y) (hL : 1 ≤ L) (hA₀ : 0 < A₀) :
    MeasureTheory.volume (majorArcs L A₀ Y) ≤
      ENNReal.ofReal (16 * L ^ (3 * A₀) / (Y : ℝ)) := by
  have hLA : 1 ≤ L ^ A₀ := Real.one_le_rpow hL hA₀.le
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hδ : 0 ≤ 2 * L ^ A₀ / (Y : ℝ) := by positivity
  have h := (KcThm26.MinRed.major_arc_measurable_and_vol ⌊L ^ A₀⌋₊ (2 * L ^ A₀ / (Y : ℝ)) hδ).2.2
  refine le_trans h (ENNReal.ofReal_le_ofReal ?_)
  have hQ : (⌊L ^ A₀⌋₊ : ℝ) ≤ L ^ A₀ := Nat.floor_le (by positivity)
  have hQ0 : (0 : ℝ) ≤ ⌊L ^ A₀⌋₊ := Nat.cast_nonneg _
  have h3 : L ^ (3 * A₀) = L ^ A₀ * L ^ A₀ * L ^ A₀ := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
  rw [h3]
  have hle : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) ≤ L ^ A₀ * (4 * L ^ A₀) :=
    mul_le_mul hQ (by linarith) (by positivity) (by positivity)
  calc (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ)))
      ≤ L ^ A₀ * (4 * L ^ A₀) * (2 * (2 * L ^ A₀ / (Y : ℝ))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 16 * (L ^ A₀ * L ^ A₀ * L ^ A₀) / (Y : ℝ) := by ring

/-- `|H^maj_N(t)| ≤ 16 L^(3A₀) / Y`, and it vanishes unless `N ∣ t` and `|t/N| < 5 Y`. -/
lemma norm_Hmaj_le {x : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ} {Y : ℕ} (hψ : IsCutoff ψ)
    (hN : N ≠ 0) (hY : 1 ≤ Y) (hL : 1 ≤ Real.log x) (hA₀ : 0 < A₀) (t : ℤ) (a b : ℕ) :
    ‖Hmaj x N ψ A₀ Y t a b‖ ≤
      if N ∣ t ∧ |((t / N : ℤ) : ℝ)| < 5 * (Y : ℝ) then
        16 * Real.log x ^ (3 * A₀) / (Y : ℝ) else 0 := by
  unfold Hmaj
  by_cases hNt : N ∣ t
  · rw [if_pos hNt]
    have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
    obtain ⟨t₀, rfl⟩ := hNt
    have hdiv : N * t₀ / N = t₀ := Int.mul_ediv_cancel_left t₀ hN
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have harg : ((N * t₀ : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)) = (t₀ : ℝ) / (Y : ℝ) := by
      push_cast; field_simp
    rw [harg, hdiv]
    by_cases hsmall : |(t₀ : ℝ)| < 5 * (Y : ℝ)
    · rw [if_pos ⟨⟨t₀, rfl⟩, hsmall⟩]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ.2.2.2.2 _).1]
      have hvol := vol_majorArcs (Real.log x) A₀ Y hY hL hA₀
      have hV0 : 0 ≤ 16 * Real.log x ^ (3 * A₀) / (Y : ℝ) := by
        have : 0 ≤ Real.log x ^ (3 * A₀) := Real.rpow_nonneg (by linarith) _
        positivity
      have hint : ‖MeasureTheory.integral
          (MeasureTheory.volume.restrict (majorArcs (Real.log x) A₀ Y))
          (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
            (((t₀ - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))‖ ≤
            16 * Real.log x ^ (3 * A₀) / (Y : ℝ) := by
        have hbd : ∀ θ : ℝ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
            (((t₀ - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))‖ ≤ 1 := by
          intro θ
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t₀ - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ) =
              ((2 * Real.pi * θ * ((t₀ - (b : ℤ) + (a : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        haveI : MeasureTheory.IsFiniteMeasure
            (MeasureTheory.volume.restrict (majorArcs (Real.log x) A₀ Y)) := by
          constructor
          rw [MeasureTheory.Measure.restrict_apply_univ]
          exact lt_of_le_of_lt hvol ENNReal.ofReal_lt_top
        have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
          (μ := MeasureTheory.volume.restrict (majorArcs (Real.log x) A₀ Y)) (C := (1 : ℝ))
          (MeasureTheory.ae_of_all _ hbd)
        rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at h1
        have h2 : (MeasureTheory.volume (majorArcs (Real.log x) A₀ Y)).toReal ≤
            16 * Real.log x ^ (3 * A₀) / (Y : ℝ) := by
          calc (MeasureTheory.volume (majorArcs (Real.log x) A₀ Y)).toReal
              ≤ (ENNReal.ofReal (16 * Real.log x ^ (3 * A₀) / (Y : ℝ))).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
            _ = _ := ENNReal.toReal_ofReal hV0
        exact h1.trans h2
      calc ψ ((t₀ : ℝ) / (Y : ℝ)) * ‖MeasureTheory.integral _ _‖
          ≤ 1 * (16 * Real.log x ^ (3 * A₀) / (Y : ℝ)) :=
            mul_le_mul (hψ.2.2.2.2 _).2 hint (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [if_neg (fun h => hsmall h.2)]
      have hψ0 : ψ ((t₀ : ℝ) / (Y : ℝ)) = 0 := by
        apply hψ.2.2.1
        rw [abs_div, abs_of_pos hYpos, le_div_iff₀ hYpos]
        linarith [not_lt.mp hsmall]
      rw [hψ0]; simp
  · rw [if_neg hNt, if_neg (fun h => hNt h.1)]; simp

end KcShiftTII.HA

end
end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.FiberSpec.
Source SHA256 8297c57592bebe197e020417153c1663e87a7dc0354b7c6718f11049f16cc820; Git blob 5c735e838efc5e1cf100e175bdc4d2cb97ae1d0e.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-!
# Lemma 5.2 on a finite set of states

The frozen `Lem52Stmt` is about matrices on a `Fintype`.  Here it is transported to a kernel
`K` on a `Finset S` (the states of one fibre), with the powers `matPow S K` of
`KcThm26.MinRed` (main, Minor/Red/Common.lean).  The interaction relation is stated through the
powers: `v, v'` interact when some `w ∈ S` has `K^R w v ≠ 0` and `K^R w v' ≠ 0`.
-/

namespace KcShiftTII
namespace C2Red

open Finset KcThm26.MinRed

variable {σ : Type} [DecidableEq σ]

lemma matrix_pow_eq_matPow (S : Finset σ) (K : σ → σ → ℂ) (m : ℕ) (i j : S) :
    ((Matrix.of (fun a b : S => K a b)) ^ m) i j = matPow S K m i j := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, matPow]
    by_cases h : i = j
    · subst h; simp
    · have h' : (i : σ) ≠ j := fun e => h (Subtype.ext e)
      simp [h, h']
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [Matrix.of_apply, matPow]
    rw [← Finset.sum_coe_sort S (fun w => K i w * matPow S K m w j)]
    exact Finset.sum_congr rfl (fun w _ => by rw [ih])

/-- Lemma 5.2 on a set of states. -/
theorem lem52_finset (h52 : Lem52Stmt) (S : Finset σ) (K : σ → σ → ℂ)
    (hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u'))
    (R : ℕ) (hR : 1 ≤ R) (Sset : Finset σ) (hSS : Sset ⊆ S) (f : σ → ℂ)
    (hf0 : ∀ u, u ∉ Sset → f u = 0) (s : ℝ) (hs0 : 0 ≤ s) (hs : ∀ u, ‖f u‖ ≤ s) (Kc : ℝ)
    (hcnt : ∀ u ∈ Sset, ((Sset.filter (fun u' => ∃ w ∈ S,
        matPow S K R w u ≠ 0 ∧ matPow S K R w u' ≠ 0)).card : ℝ) ≤ Kc) :
    ‖∑ u ∈ S, ∑ u' ∈ S, star (f u) * K u u' * f u'‖ ≤
      (∑ u ∈ S, ‖f u‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
        (Kc * s ^ 2 * ∑ u ∈ Sset, ∑ w ∈ S, ‖matPow S K R w u‖ ^ 2) ^ (1 / (2 * (R : ℝ))) := by
  classical
  set A : Matrix S S ℂ := Matrix.of (fun a b : S => K a b) with hA
  have hAH : A.IsHermitian := by
    ext i j
    simp only [hA, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [hK i i.2 j j.2]; simp
  let Ss : Finset S := Finset.univ.filter (fun u : S => (u : σ) ∈ Sset)
  let f' : S → ℂ := fun u => f u
  have hf'0 : ∀ v, v ∉ Ss → f' v = 0 := by
    intro v hv
    apply hf0
    intro h; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hpow : ∀ (m : ℕ) (i j : S), (A ^ m) i j = matPow S K m i j :=
    fun m i j => matrix_pow_eq_matPow S K m i j
  have hcol : ∀ (v w : S), (Matrix.mulVec (A ^ R) (Pi.single v 1)) w = matPow S K R w v := by
    intro v w
    rw [Matrix.mulVec_single_one]; simp only [Matrix.col_apply]; exact hpow R w v
  have hcnt' : ∀ v ∈ Ss, ((Ss.filter (fun v' =>
      dotProduct (star (Matrix.mulVec (A ^ R) (Pi.single v 1)))
        (Matrix.mulVec (A ^ R) (Pi.single v' 1)) ≠ 0)).card : ℝ) ≤ Kc := by
    intro v hv
    have hvS : (v : σ) ∈ Sset := (Finset.mem_filter.mp hv).2
    refine le_trans ?_ (hcnt v hvS)
    have : ((Ss.filter (fun v' =>
      dotProduct (star (Matrix.mulVec (A ^ R) (Pi.single v 1)))
        (Matrix.mulVec (A ^ R) (Pi.single v' 1)) ≠ 0)).map (Function.Embedding.subtype _)) ⊆
        Sset.filter (fun u' => ∃ w ∈ S, matPow S K R w v ≠ 0 ∧ matPow S K R w u' ≠ 0) := by
      intro u hu
      rw [Finset.mem_map] at hu
      obtain ⟨v', hv', rfl⟩ := hu
      rw [Finset.mem_filter] at hv' ⊢
      refine ⟨(Finset.mem_filter.mp hv'.1).2, ?_⟩
      by_contra hno
      simp only [not_exists, not_and, not_not] at hno
      apply hv'.2
      unfold dotProduct
      apply Finset.sum_eq_zero
      intro w _
      simp only [Pi.star_apply, hcol]
      by_cases hw : matPow S K R w v = 0
      · simp [hw]
      · have := hno w w.2 hw
        simp only [Function.Embedding.coe_subtype] at this
        simp [this]
    have h2 := Finset.card_le_card this
    rw [Finset.card_map] at h2
    exact_mod_cast h2
  have key := h52 S A hAH R hR Ss f' hf'0 Kc s hs0 (fun v => hs v) hcnt'
  have e1 : dotProduct (star f') (Matrix.mulVec A f') =
      ∑ u ∈ S, ∑ u' ∈ S, star (f u) * K u u' * f u' := by
    unfold dotProduct Matrix.mulVec dotProduct
    simp only [Pi.star_apply, hA, Matrix.of_apply, f']
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl (fun u' _ => ?_)
    ring
  have e2 : (∑ v, ‖f' v‖ ^ 2) = ∑ u ∈ S, ‖f u‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S]
  have e3 : (∑ v ∈ Ss, ∑ w, ‖(Matrix.mulVec (A ^ R) (Pi.single v 1)) w‖ ^ 2) =
      ∑ u ∈ Sset, ∑ w ∈ S, ‖matPow S K R w u‖ ^ 2 := by
    simp only [hcol]
    rw [show Ss = Sset.subtype (fun u => u ∈ S) by
      ext v; simp [Ss, Finset.mem_subtype]]
    have h1 : ∀ v : S, (∑ w : S, ‖matPow S K R w v‖ ^ 2) = ∑ w ∈ S, ‖matPow S K R w v‖ ^ 2 :=
      fun v => Finset.sum_coe_sort S (fun w => ‖matPow S K R w v‖ ^ 2)
    simp only [h1]
    exact Finset.sum_subtype_of_mem (fun u => ∑ w ∈ S, ‖matPow S K R w u‖ ^ 2) hSS
  rw [e1, e2, e3] at key
  exact key

end C2Red
end KcShiftTII

end SourcePart002

