import Mathlib
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Basic
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common

/-!
# Basic properties of `markSetX`, `AsetX`, `AYX`, `VmassX` uniformly for `|N| <= x`

Establishes parameter facts for `ParamHypX`, disjointness of `markSetX`,
independence of the upper cutoff `Bd >= ceil(exp(2 lam k))`, coprimality to `|N|`,
and the uniform bounds `(1/30)^k <= VmassX <= 2^k` for all `|N| <= x`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShift148

open KcShiftTII KcShiftTII.HA
open Classical

lemma paramHypX_facts {θ₂ ζ ι ϱ C E ζβ : ℝ} {k : ℕ}
    (hP : ParamHypX θ₂ ζ ι ϱ C E ζβ k) :
    0 < Fpar C E ζ ζβ ∧
    Fpar C E ζ ζβ < tparX C E ζ ζβ ι ϱ k ∧
    1 < A0parX C E ζ ζβ ι ϱ k ∧
    0 < EsParX E (A0parX C E ζ ζβ ι ϱ k) ∧
    0 < D1ParX C E (A0parX C E ζ ζβ ι ϱ k) ∧
    (2 * tparX C E ζ ζβ ι ϱ k < ι * (k : ℝ) ∧ tparX C E ζ ζβ ι ϱ k + ϱ < ι * (k : ℝ)) ∧
    12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0parX C E ζ ζβ ι ϱ k + 3) ≤
      B0parX C E ζ ζβ ι ϱ k ∧
    10 * (c0parX k (A0parX C E ζ ζβ ι ϱ k) + tparX C E ζ ζβ ι ϱ k + 2) ≤
      B0parX C E ζ ζβ ι ϱ k ∧
    1000 * (8 * D1ParX C E (A0parX C E ζ ζβ ι ϱ k) + 4 * (k : ℝ) + 5) ≤
      B0parX C E ζ ζβ ι ϱ k ∧
    1000 ≤ B0parX C E ζ ζβ ι ϱ k := by
  obtain ⟨hθ0, _, _, _, _, hι, hθι, _, hC, hE, _, hF, hk, ⟨h2F, hFϱ⟩⟩ := hP
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hϱ0 : 0 < ϱ := by linarith only [hθ0, hι, hθι]
  have hmin : 0 < min (1 : ℝ) ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)
      (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by
      have hm : 0 < min ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ) (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ) :=
        lt_min (by linarith only [h2F]) (by linarith only [hFϱ])
      linarith only [hm])
  have hFt : Fpar C E ζ ζβ < tparX C E ζ ζβ ι ϱ k := by unfold tparX; linarith only [hmin]
  have ht_hi1 : tparX C E ζ ζβ ι ϱ k ≤
      Fpar C E ζ ζβ + (1 / 2) * ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ) := by
    unfold tparX
    have h1 := min_le_right (1 : ℝ) ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)
      (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ))
    have h2 := min_le_left ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ) (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ)
    linarith only [h1, h2]
  have ht_hi2 : tparX C E ζ ζβ ι ϱ k ≤
      Fpar C E ζ ζβ + (1 / 2) * (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ) := by
    unfold tparX
    have h1 := min_le_right (1 : ℝ) ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)
      (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ))
    have h2 := min_le_right ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ) (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ)
    linarith only [h1, h2]
  have hA0 : 1 < A0parX C E ζ ζβ ι ϱ k := by unfold A0parX; linarith only [hF, hFt]
  have hEs : 0 < EsParX E (A0parX C E ζ ζβ ι ϱ k) := by unfold EsParX; linarith only [hE, hA0]
  have hD1 : 0 < D1ParX C E (A0parX C E ζ ζβ ι ϱ k) := by unfold D1ParX; linarith only [hEs, hA0, hC]
  have hB1s : 50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0parX C E ζ ζβ ι ϱ k + 3) ≤
      B0parX C E ζ ζβ ι ϱ k := by
    unfold B0parX; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2s : 200 * (2 * tparX C E ζ ζβ ι ϱ k + 2 * c0parX k (A0parX C E ζ ζβ ι ϱ k) +
      (k : ℝ) * (ϱ + ι) + 20 * A0parX C E ζ ζβ ι ϱ k + 20) ≤ B0parX C E ζ ζβ ι ϱ k := by
    unfold B0parX; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hB3 : 1000 * (8 * D1ParX C E (A0parX C E ζ ζβ ι ϱ k) + 4 * (k : ℝ) + 5) ≤
      B0parX C E ζ ζβ ι ϱ k := by
    unfold B0parX; exact le_max_right _ _
  have hki0 : 0 ≤ (k : ℝ) * ι := by positivity
  have hkϱι0 : 0 ≤ (k : ℝ) * (ϱ + ι) := by positivity
  have hc00 : 0 < c0parX k (A0parX C E ζ ζβ ι ϱ k) := by unfold c0parX; linarith only [hk1, hA0]
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0parX C E ζ ζβ ι ϱ k + 3) ≤
      B0parX C E ζ ζβ ι ϱ k := by linarith only [hB1s, hki0, hE, hC, hA0]
  have hB2 : 10 * (c0parX k (A0parX C E ζ ζβ ι ϱ k) + tparX C E ζ ζβ ι ϱ k + 2) ≤
      B0parX C E ζ ζβ ι ϱ k := by linarith only [hB2s, hF, hFt, hc00, hkϱι0, hA0]
  refine ⟨hF, hFt, hA0, hEs, hD1, ⟨by linarith only [ht_hi1, h2F], by linarith only [ht_hi2, hFϱ]⟩,
    hB1, hB2, hB3, by linarith only [hB3, hD1, hk1]⟩

lemma paramHypX_sharp_B0 {θ₂ ζ ι ϱ C E ζβ : ℝ} {k : ℕ}
    (_hP : ParamHypX θ₂ ζ ι ϱ C E ζβ k) :
    50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0parX C E ζ ζβ ι ϱ k + 3) ≤
      B0parX C E ζ ζβ ι ϱ k ∧
    200 * (2 * tparX C E ζ ζβ ι ϱ k + 2 * (1 + 3 * A0parX C E ζ ζβ ι ϱ k + 2 * (k : ℝ)) +
      (k : ℝ) * (ϱ + ι) + 20 * A0parX C E ζ ζβ ι ϱ k + 20) ≤
      B0parX C E ζ ζβ ι ϱ k := by
  constructor
  · unfold B0parX; exact le_trans (le_max_left _ _) (le_max_left _ _)
  · have heq : 1 + 3 * A0parX C E ζ ζβ ι ϱ k + 2 * (k : ℝ) =
        c0parX k (A0parX C E ζ ζβ ι ϱ k) := by unfold c0parX; ring
    rw [heq]
    unfold B0parX; exact le_trans (le_max_right _ _) (le_max_left _ _)

lemma mem_markSetX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {i : Fin k} {ℓ : ℕ} :
    ℓ ∈ markSetX x N k lam i ↔
      (1 ≤ ℓ ∧ ℓ ≤ Nat.ceil (Real.exp (2 * lam k))) ∧ Nat.Prime ℓ ∧
      Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧
      ¬ (ℓ ∣ N.natAbs) := by
  unfold markSetX
  rw [Finset.mem_filter, Finset.mem_Icc]

lemma markSetX_eq_filter_Icc {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    {Bd : ℕ} (hBd : Real.exp (2 * lam k) ≤ (Bd : ℝ)) (i : Fin k) :
    markSetX x N k lam i =
      (Finset.Icc 1 Bd).filter (fun ℓ : ℕ =>
        Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
          (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs)) := by
  ext ℓ
  rw [mem_markSetX, Finset.mem_filter, Finset.mem_Icc]
  have hmono : lam ((i : ℕ) + 1) ≤ lam k := lam_mono hF hB hL _ _ (by omega) (by omega) le_rfl
  have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (2 * lam k) :=
    Real.exp_le_exp.mpr (by linarith)
  constructor
  · rintro ⟨⟨h1, _⟩, hpr, hlo, hhi, hnd⟩
    have hle : (ℓ : ℝ) ≤ (Bd : ℝ) := hhi.trans (hexp.trans hBd)
    exact ⟨⟨h1, Nat.cast_le.mp hle⟩, hpr, hlo, hhi, hnd⟩
  · rintro ⟨⟨h1, _⟩, hpr, hlo, hhi, hnd⟩
    have hle : (ℓ : ℝ) ≤ (Nat.ceil (Real.exp (2 * lam k)) : ℝ) :=
      hhi.trans (hexp.trans (Nat.le_ceil _))
    exact ⟨⟨h1, Nat.cast_le.mp hle⟩, hpr, hlo, hhi, hnd⟩

lemma markSetX_disjoint {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (markSetX x N k lam i) (markSetX x N k lam j) := by
  rw [Finset.disjoint_left]
  intro ℓ hi hj
  rw [mem_markSetX] at hi hj
  have h1 := lam_one_pos hF hB hL
  have hle := lam_one_le hF hB hL
  have h7 := lam_seven_le hF hB hL
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hs := h7 ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
    have hpos : 0 < lam ((i : ℕ) + 1) := lt_of_lt_of_le h1 (hle _ (by omega) (by omega))
    have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (lam ((j : ℕ) + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [hi.2.2.2.1, hj.2.2.1]
  · have hs := h7 ((j : ℕ) + 1) ((i : ℕ) + 1) (by omega) (by omega) (by omega)
    have hpos : 0 < lam ((j : ℕ) + 1) := lt_of_lt_of_le h1 (hle _ (by omega) (by omega))
    have hexp : Real.exp (2 * lam ((j : ℕ) + 1)) ≤ Real.exp (lam ((i : ℕ) + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [hj.2.2.2.1, hi.2.2.1]

lemma inAX_prod {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    {a : ℕ} (hA : InAX x N k lam a) :
    ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSetX x N k lam i) ∧ a = ∏ i, f i := by
  classical
  obtain ⟨hsq, hcard, hone⟩ := hA
  have hex : ∀ i : Fin k, ∃ y, a.primeFactors.filter (fun ℓ => ℓ ∈ markSetX x N k lam i) = {y} :=
    fun i => Finset.card_eq_one.mp (by convert hone i)
  choose f hf using hex
  have hfmem : ∀ i, f i ∈ a.primeFactors ∧ f i ∈ markSetX x N k lam i := by
    intro i
    have : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ markSetX x N k lam i) := by
      rw [hf i]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp this
  have hinj : Function.Injective f := by
    intro i j hfij
    by_contra hne
    have hi := (hfmem i).2
    rw [hfij] at hi
    exact Finset.disjoint_left.mp (hdisj i j hne) hi (hfmem j).2
  have himg : Finset.univ.image f = a.primeFactors := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact (hfmem i).1
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard]
  refine ⟨f, fun i => (hfmem i).2, ?_⟩
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [← himg, Finset.prod_image (fun i _ j _ hij => hinj hij)] at hprod
  exact hprod.symm

lemma prod_inAX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    {f : Fin k → ℕ} (hf : ∀ i, f i ∈ markSetX x N k lam i) :
    InAX x N k lam (∏ i, f i) := by
  classical
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi := hf i
    rw [hij] at hi
    exact Finset.disjoint_left.mp (hdisj i j hne) hi (hf j)
  have hpr : ∀ i, Nat.Prime (f i) := fun i => (mem_markSetX.mp (hf i)).2.1
  have hsq : Squarefree (∏ i, f i) := by
    have hsub : ∀ s : Finset (Fin k), Squarefree (∏ i ∈ s, f i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        refine (Nat.squarefree_mul ?_).mpr ⟨(hpr i).squarefree, ih⟩
        exact Nat.Coprime.prod_right fun j hj =>
          (Nat.coprime_primes (hpr i) (hpr j)).mpr (fun h => hi (hinj h ▸ hj))
    exact hsub Finset.univ
  have hpf : (∏ i, f i).primeFactors = Finset.univ.image f := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_image]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      obtain ⟨i, _, hpi⟩ := hp.prime.exists_mem_finset_dvd hdvd
      exact ⟨i, Finset.mem_univ _, ((Nat.prime_dvd_prime_iff_eq hp (hpr i)).mp hpi).symm⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨hpr i, Finset.dvd_prod_of_mem f (Finset.mem_univ i), hsq.ne_zero⟩
  refine ⟨hsq, ?_, ?_⟩
  · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · intro i
    rw [hpf]
    have hfilt : (Finset.univ.image f).filter (fun ℓ => ℓ ∈ markSetX x N k lam i) = {f i} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, hmem⟩
        by_contra hne
        have hij : j ≠ i := fun h => hne (congrArg f h)
        exact Finset.disjoint_left.mp (hdisj j i hij) (hf j) hmem
      · rintro rfl
        exact ⟨⟨i, rfl⟩, hf i⟩
    rw [hfilt, Finset.card_singleton]

lemma inAX_bounds {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    {a : ℕ} (hA : InAX x N k lam a) :
    1 ≤ a ∧ (a : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ∧
    Nat.Coprime a N.natAbs ∧
    ∀ p ∈ a.primeFactors,
      Real.exp (lam 1) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * lam k) ∧ ¬ (p ∣ N.natAbs) := by
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF hB hL hij
  obtain ⟨f, hf, rfl⟩ := inAX_prod hdisj hA
  have hpr : ∀ i, Nat.Prime (f i) := fun i => (mem_markSetX.mp (hf i)).2.1
  have hpos : 1 ≤ ∏ i : Fin k, f i := Finset.prod_pos fun i _ => (hpr i).pos
  have hsum_eq : ∑ i : Fin k, (2 * lam ((i : ℕ) + 1)) = 2 * ∑ i ∈ Finset.Icc 1 k, lam i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun (i : Fin k) _ => (i : ℕ) + 1)
      (fun j hj => ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_Icc]; omega
    · intro j _; exact Finset.mem_univ _
    · intro i _; ext; simp
    · intro j hj; rw [Finset.mem_Icc] at hj; dsimp only; omega
    · intro i _; rfl
  have hle : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) := by
    rw [Nat.cast_prod, ← hsum_eq, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
      (fun i _ => (mem_markSetX.mp (hf i)).2.2.2.1)
  have hcop : Nat.Coprime (∏ i : Fin k, f i) N.natAbs :=
    Nat.Coprime.prod_left fun i _ =>
      (hpr i).coprime_iff_not_dvd.mpr (mem_markSetX.mp (hf i)).2.2.2.2
  refine ⟨hpos, hle, hcop, ?_⟩
  intro p hp
  have hprp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨i, _, hpi⟩ := hprp.prime.exists_mem_finset_dvd hdvd
  have hpeq : p = f i := (Nat.prime_dvd_prime_iff_eq hprp (hpr i)).mp hpi
  subst hpeq
  have hfi := mem_markSetX.mp (hf i)
  have hlo : lam 1 ≤ lam ((i : ℕ) + 1) := lam_one_le hF hB hL _ (by omega) (by omega)
  have hhi : lam ((i : ℕ) + 1) ≤ lam k := lam_mono hF hB hL _ _ (by omega) (by omega) le_rfl
  exact ⟨lt_of_le_of_lt (Real.exp_le_exp.mpr hlo) hfi.2.2.1,
    hfi.2.2.2.1.trans (Real.exp_le_exp.mpr (by linarith)), hfi.2.2.2.2⟩

lemma mem_AsetX_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) {a : ℕ} :
    a ∈ AsetX x N k lam ↔ InAX x N k lam a := by
  unfold AsetX
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro hA
    obtain ⟨h1, hle, _, _⟩ := inAX_bounds hF hB hL hA
    exact ⟨⟨h1, Nat.cast_le.mp (hle.trans (Nat.le_ceil _))⟩, hA⟩

lemma AYX_subset_AsetX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) (Y : ℕ) :
    AYX x N k lam Y ⊆ AsetX x N k lam := by
  intro a ha
  exact (mem_AsetX_iff hF hB hL).mpr (Finset.mem_filter.mp ha).2

lemma sum_inv_AsetX_eq_VmassX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) :
    ∑ a ∈ AsetX x N k lam, (1 : ℝ) / (a : ℝ) = VmassX x N k lam := by
  classical
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF hB hL hij
  unfold VmassX
  rw [Finset.prod_univ_sum]
  symm
  refine Finset.sum_bij (fun f _ => ∏ i : Fin k, f i) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_AsetX_iff hF hB hL]
    exact prod_inAX hdisj fun i => Fintype.mem_piFinset.mp hf i
  · intro f₁ hf₁ f₂ hf₂ heq
    have h1 : ∀ i, f₁ i ∈ markSetX x N k lam i := fun i => Fintype.mem_piFinset.mp hf₁ i
    have h2 : ∀ i, f₂ i ∈ markSetX x N k lam i := fun i => Fintype.mem_piFinset.mp hf₂ i
    funext i
    have hp1 : Nat.Prime (f₁ i) := (mem_markSetX.mp (h1 i)).2.1
    have hdvd : f₁ i ∣ ∏ j : Fin k, f₂ j := heq ▸ Finset.dvd_prod_of_mem f₁ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := hp1.prime.exists_mem_finset_dvd hdvd
    have hfeq : f₁ i = f₂ j := (Nat.prime_dvd_prime_iff_eq hp1 (mem_markSetX.mp (h2 j)).2.1).mp hj
    have hij : i = j := by
      by_contra hne
      have hi1 := h1 i
      rw [hfeq] at hi1
      exact Finset.disjoint_left.mp (hdisj i j hne) hi1 (h2 j)
    subst hij; exact hfeq
  · intro a ha
    obtain ⟨f, hf, rfl⟩ := inAX_prod hdisj ((mem_AsetX_iff hF hB hL).mp ha)
    exact ⟨f, Fintype.mem_piFinset.mpr hf, rfl⟩
  · intro f _
    rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]

lemma sum_inv_AYX_le_VmassX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) (Y : ℕ) :
    ∑ a ∈ AYX x N k lam Y, (1 : ℝ) / (a : ℝ) ≤ VmassX x N k lam := by
  rw [← sum_inv_AsetX_eq_VmassX hF hB hL]
  exact Finset.sum_le_sum_of_subset_of_nonneg (AYX_subset_AsetX hF hB hL Y) (fun _ _ _ => by positivity)

lemma card_AYX_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) (Y : ℕ) :
    ((AYX x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) * VmassX x N k lam := by
  have hY : ∀ a ∈ AYX x N k lam Y, (1 : ℝ) ≤ (4 * (Y : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by
    intro a ha
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have ha1 := (inAX_bounds hF hB hL (Finset.mem_filter.mp ha).2).1
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hale : (a : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast haI.2
    rw [mul_one_div, one_le_div hapos]; exact hale
  calc ((AYX x N k lam Y).card : ℝ)
      = ∑ _a ∈ AYX x N k lam Y, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ AYX x N k lam Y, (4 * (Y : ℝ)) * ((1 : ℝ) / (a : ℝ)) := Finset.sum_le_sum hY
    _ = 4 * (Y : ℝ) * ∑ a ∈ AYX x N k lam Y, (1 : ℝ) / (a : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ 4 * (Y : ℝ) * VmassX x N k lam :=
        mul_le_mul_of_nonneg_left (sum_inv_AYX_le_VmassX hF hB hL Y) (by positivity)

/-- Uniform lower bound `1 / 30 <= ∑_{ℓ ∈ markSetX i} 1 / ℓ` for all `|N| <= x`. -/
lemma markSetX_inv_sum_ge {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 10 ≤ B₀) (hL : 4 ≤ Real.log x)
    (hN0 : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x) (h40 : 40 ≤ lam 1)
    (hsmall : 2 * Real.log x * Real.exp (-lam 1) ≤ 1 / 120) (i : Fin k) :
    (1 : ℝ) / 30 ≤ ∑ ℓ ∈ markSetX x N k lam i, (1 : ℝ) / (ℓ : ℝ) := by
  have hB0 : 0 < B₀ := by linarith
  have hL1 : 1 < Real.log x := by linarith
  set T : ℝ := lam ((i : ℕ) + 1) with hTdef
  have hT1 : lam 1 ≤ T := lam_one_le hF hB0 hL1 _ (by omega) (by omega)
  have hTk : T ≤ lam k := lam_mono hF hB0 hL1 _ _ (by omega) (by omega) le_rfl
  have hge := KcThm26.MinRed.sum_inv_primes_exp_interval_ge (le_trans h40 hT1)
  set S_all := (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
    (fun p : ℕ => Nat.Prime p ∧ Real.exp T < (p : ℝ)) with hSall
  set S_div := S_all.filter (fun p : ℕ => p ∣ N.natAbs) with hSdiv
  have hsub : S_all \ S_div ⊆ markSetX x N k lam i := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have hnd' : ¬ (p ∣ N.natAbs) := fun h => hp.2 (Finset.mem_filter.mpr ⟨hp.1, h⟩)
    have hpall := hp.1
    rw [hSall, Finset.mem_filter, Finset.mem_Icc] at hpall
    have hp_le : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast hpall.1.2) (Nat.floor_le (by positivity))
    have hp_ceil : p ≤ Nat.ceil (Real.exp (2 * lam k)) :=
      Nat.cast_le.mp (hp_le.trans ((Real.exp_le_exp.mpr (by linarith)).trans (Nat.le_ceil _)))
    exact mem_markSetX.mpr ⟨⟨hpall.1.1, hp_ceil⟩, hpall.2.1, hpall.2.2, hp_le, hnd'⟩
  have hSdiv_sub : S_div ⊆ N.natAbs.primeFactors := by
    intro p hp
    rw [hSdiv, Finset.mem_filter, hSall, Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨hp.1.2.1, hp.2, Int.natAbs_ne_zero.mpr hN0⟩
  have hcard_pf : (N.natAbs.primeFactors.card : ℝ) ≤ 2 * Real.log x := by
    have h2pow : 2 ^ N.natAbs.primeFactors.card ≤ N.natAbs := by
      have hprod : ∏ p ∈ N.natAbs.primeFactors, p ∣ N.natAbs := Nat.prod_primeFactors_dvd N.natAbs
      have hle1 : ∏ p ∈ N.natAbs.primeFactors, p ≤ N.natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN0)) hprod
      have hle2 : 2 ^ N.natAbs.primeFactors.card ≤ ∏ p ∈ N.natAbs.primeFactors, p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      exact hle2.trans hle1
    have h2r : (2 : ℝ) ^ N.natAbs.primeFactors.card ≤ x :=
      le_trans (by exact_mod_cast h2pow) hNx
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ N.natAbs.primeFactors.card) h2r
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) N.natAbs.primeFactors.card]
  have hdiv_sum : ∑ p ∈ S_div, (1 : ℝ) / (p : ℝ) ≤ 1 / 120 := by
    calc ∑ p ∈ S_div, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ S_div, Real.exp (-lam 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [hSdiv, Finset.mem_filter, hSall, Finset.mem_filter] at hp
          have hgt : Real.exp (lam 1) < (p : ℝ) :=
            lt_of_le_of_lt (Real.exp_le_exp.mpr hT1) hp.1.2.2
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos _) hgt.le
      _ = (S_div.card : ℝ) * Real.exp (-lam 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N.natAbs.primeFactors.card : ℝ) * Real.exp (-lam 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hSdiv_sub) (Real.exp_pos _).le
      _ ≤ (2 * Real.log x) * Real.exp (-lam 1) :=
          mul_le_mul_of_nonneg_right hcard_pf (Real.exp_pos _).le
      _ ≤ 1 / 120 := hsmall
  have hsum_sdiff : ∑ p ∈ S_all \ S_div, (1 : ℝ) / (p : ℝ) + ∑ p ∈ S_div, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ S_all, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  have hmono_s : ∑ p ∈ S_all \ S_div, (1 : ℝ) / (p : ℝ) ≤
      ∑ ℓ ∈ markSetX x N k lam i, (1 : ℝ) / (ℓ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  linarith

/-- Uniform upper bound `∑_{ℓ ∈ markSetX i} 1 / ℓ <= 6`. -/
lemma markSetX_inv_sum_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    (h40 : 40 ≤ lam 1) (i : Fin k) :
    ∑ ℓ ∈ markSetX x N k lam i, (1 : ℝ) / (ℓ : ℝ) ≤ 6 := by
  set T : ℝ := lam ((i : ℕ) + 1) with hTdef
  have hT1 : lam 1 ≤ T := lam_one_le hF hB hL _ (by omega) (by omega)
  have hle := KcThm26.MinRed.sum_inv_primes_exp_interval_le (le_trans (by linarith : (4 : ℝ) ≤ lam 1) hT1)
  have hsub : markSetX x N k lam i ⊆
      (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter (fun p : ℕ => Nat.Prime p ∧ Real.exp T < (p : ℝ)) := by
    intro p hp
    rw [mem_markSetX] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.1.1, Nat.le_floor hp.2.2.2.1⟩, hp.2.1, hp.2.2.1⟩
  calc ∑ ℓ ∈ markSetX x N k lam i, (1 : ℝ) / (ℓ : ℝ)
      ≤ ∑ ℓ ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
          (fun p : ℕ => Nat.Prime p ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (ℓ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 6 := hle

lemma VmassX_lower {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 10 ≤ B₀) (hL : 4 ≤ Real.log x)
    (hN0 : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x) (h40 : 40 ≤ lam 1)
    (hsmall : 2 * Real.log x * Real.exp (-lam 1) ≤ 1 / 120) :
    ((1 : ℝ) / 30) ^ k ≤ VmassX x N k lam := by
  unfold VmassX
  calc ((1 : ℝ) / 30) ^ k = ∏ _i : Fin k, ((1 : ℝ) / 30) := by
        rw [Finset.prod_const, Finset.card_fin]
    _ ≤ ∏ i : Fin k, ∑ ℓ ∈ markSetX x N k lam i, (1 : ℝ) / (ℓ : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => by norm_num)
          (fun i _ => markSetX_inv_sum_ge hF hB hL hN0 hNx h40 hsmall i)

lemma VmassX_upper {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) (h40 : 40 ≤ lam 1) :
    VmassX x N k lam ≤ (6 : ℝ) ^ k := by
  unfold VmassX
  calc ∏ i : Fin k, ∑ ℓ ∈ markSetX x N k lam i, (1 : ℝ) / (ℓ : ℝ)
      ≤ ∏ _i : Fin k, (6 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => by positivity)
          (fun i _ => markSetX_inv_sum_le hF hB hL h40 i)
    _ = (6 : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_fin]

end KcShift148
