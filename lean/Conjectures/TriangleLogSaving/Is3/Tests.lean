import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Conjectures.TriangleLogSaving.Is3Aux

-- ============================================================================
-- Section 0: Core Definitions (matching stmt.txt)
-- ============================================================================

def dFn : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card

noncomputable def AFn : (ℕ → Bool) → ℝ → ℝ :=
  fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dFn P n : ℝ)

noncomputable def LFn : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n,
    if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0

def SFn : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a - 1) * ∑ b ∈ Finset.Icc 1 (N - a), (f b - 1)

noncomputable def fFn : (ℕ → Bool) → ℂ → ℝ → ℂ :=
  fun P s x => ((AFn P x - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)

noncomputable def FFn : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s =>
  s + s * (s - 1) * ∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then fFn P s x else 0

def windFn : (ℝ → ℂ) → ℤ → Prop := fun h k =>
  ∃ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (u t) = h t) ∧
    u 1 - u 0 = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)

noncomputable def ZFn : ℂ → ℂ :=
  fun s => if s = 1 then 1 else (s - 1) * riemannZeta s

def P0 : ℕ → Bool := fun p => decide (Nat.Prime p)

def deltaFn (P : ℕ → Bool) (g : ℕ) : ℝ :=
  (if P g then (1 : ℝ) else 0) - (if P0 g then (1 : ℝ) else 0)

-- ============================================================================
-- Section 1: Arithmetic of dFn, AFn, LFn for P0 and Finite Perturbations
-- ============================================================================

def validSet (P : ℕ → Bool) (N m : ℕ) : Finset (Fin (N - 1) → Fin (N + 1)) :=
  Finset.univ.filter fun f =>
    (∏ i : Fin (N - 1), (i.val + 2) ^ (f i).val) = m ∧
    ∀ i : Fin (N - 1), (f i).val ≠ 0 → P (i.val + 2)

lemma factorization_lt_succ {n p : ℕ} (hn : n ≠ 0) : n.factorization p < n + 1 := by
  by_cases hp : Nat.Prime p
  · have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    have h2 : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
      Nat.pow_le_pow_left hp.two_le _
    have hlt := (n.factorization p).lt_two_pow_self
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    omega

lemma prod_prime_powers_factorization {n : ℕ} {S : Finset (Fin (n - 1))}
    {e : Fin (n - 1) → ℕ} {m : ℕ}
    (hprod : (∏ j ∈ S, (j.val + 2) ^ e j) = m)
    (hprime : ∀ j ∈ S, e j ≠ 0 → Nat.Prime (j.val + 2))
    {i : Fin (n - 1)} (hi : i ∈ S) :
    e i = m.factorization (i.val + 2) := by
  rw [← hprod, Nat.factorization_prod_apply (fun j _ => by positivity)]
  by_cases hei : e i = 0
  · rw [hei]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases hji : j = i
    · subst hji; simp [hei]
    · by_cases hej : e j = 0
      · simp [hej]
      · have hpj : Nat.Prime (j.val + 2) := hprime j hj hej
        have hne_p : j.val + 2 ≠ i.val + 2 := by intro h; apply hji; ext; omega
        rw [Nat.factorization_pow, Finsupp.smul_apply, hpj.factorization,
          Finsupp.single_eq_of_ne hne_p.symm, smul_zero]
  · have hpi : Nat.Prime (i.val + 2) := hprime i hi hei
    rw [Finset.sum_eq_single i]
    · rw [Nat.factorization_pow, Finsupp.smul_apply, hpi.factorization_self, smul_eq_mul, mul_one]
    · intro j hj hji
      have hne_p : j.val + 2 ≠ i.val + 2 := by intro h; apply hji; ext; omega
      by_cases hej : e j = 0
      · simp [hej]
      · have hpj : Nat.Prime (j.val + 2) := hprime j hj hej
        rw [Nat.factorization_pow, Finsupp.smul_apply, hpj.factorization,
          Finsupp.single_eq_of_ne hne_p.symm, smul_zero]
    · intro hnot; exact False.elim (hnot hi)

theorem dFn_P0_eq_one {n : ℕ} (hn1 : 1 ≤ n) : dFn P0 n = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hd : dFn P0 n = (validSet P0 n n).card := by simp [dFn, validSet, hn0]
  rw [hd]
  let f0 : Fin (n - 1) → Fin (n + 1) := fun i =>
    ⟨n.factorization (i.val + 2), factorization_lt_succ hn0⟩
  have hmem : f0 ∈ validSet P0 n n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hsupp : n.factorization.support ⊆
          Finset.image (fun i : Fin (n - 1) => i.val + 2) Finset.univ := by
        intro p hp
        have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hple : p ≤ n := Nat.le_of_dvd (by omega) hdvd
        have hp2 : 2 ≤ p := hprime.two_le
        refine Finset.mem_image.mpr ⟨⟨p - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      have hprod_eq : (∏ i : Fin (n - 1), (i.val + 2) ^ (f0 i).val) =
          ∏ p ∈ Finset.image (fun i : Fin (n - 1) => i.val + 2) Finset.univ,
            p ^ n.factorization p := by
        rw [Finset.prod_image (fun i _ j _ hij => by ext; omega)]
      rw [hprod_eq, ← Finset.prod_subset hsupp]
      · exact Nat.prod_factorization_pow_eq_self hn0
      · intro p _ hpnot
        have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpnot
        simp [h0]
    · intro i hne
      have hmem_pf : i.val + 2 ∈ n.primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hne
      simp [P0, Nat.prime_of_mem_primeFactors hmem_pf]
  have huniq : ∀ f ∈ validSet P0 n n, f = f0 := by
    intro f hf
    obtain ⟨hprod, hP⟩ := (Finset.mem_filter.mp hf).2
    funext i
    apply Fin.ext
    exact prod_prime_powers_factorization hprod
      (fun j _ hj => by simpa [P0] using hP j hj) (Finset.mem_univ i)
  have hset : validSet P0 n n = {f0} := by
    ext f
    simp only [Finset.mem_singleton]
    exact ⟨huniq f, fun h => h ▸ hmem⟩
  rw [hset, Finset.card_singleton]

theorem AFn_P0_eq_floor {x : ℝ} (hx : 0 ≤ x) : AFn P0 x = (⌊x⌋₊ : ℝ) := by
  let _ := hx
  unfold AFn
  have hcongr : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dFn P0 n : ℝ) = ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [dFn_P0_eq_one (Finset.mem_Icc.mp hn).1, Nat.cast_one]
  rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_one]

theorem abs_AFn_P0_sub_le {x : ℝ} (hx : 1 ≤ x) : |AFn P0 x - x| ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith
  rw [AFn_P0_eq_floor hx0]
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def smallSet (P : ℕ → Bool) (n X0 : ℕ) : Finset (Fin (n - 1) → Fin (n + 1)) :=
  (validSet P n n).filter fun f => ∀ i : Fin (n - 1), X0 < i.val + 2 → (f i).val = 0

def largeSet (P : ℕ → Bool) (n X0 : ℕ) : Finset (Fin (n - 1) → Fin (n + 1)) :=
  (validSet P n n).filter fun f => ¬ ∀ i : Fin (n - 1), X0 < i.val + 2 → (f i).val = 0

lemma largeSet_unique_large {P : ℕ → Bool} {n X0 : ℕ}
    (hn1 : 1 ≤ n) (hnX : n ≤ X0 * X0)
    {f : Fin (n - 1) → Fin (n + 1)} (hf : f ∈ largeSet P n X0) :
    ∃ i0 : Fin (n - 1), X0 < i0.val + 2 ∧ (f i0).val = 1 ∧
      ∀ j : Fin (n - 1), j ≠ i0 → X0 < j.val + 2 → (f j).val = 0 := by
  have hf_val := (Finset.mem_filter.mp hf).1
  have hf_not := (Finset.mem_filter.mp hf).2
  simp only [not_forall] at hf_not
  obtain ⟨i0, hi0X, hi0_ne⟩ := hf_not
  have hprod : (∏ j : Fin (n - 1), (j.val + 2) ^ (f j).val) = n :=
    (Finset.mem_filter.mp hf_val).2.1
  have hi0_eq1 : (f i0).val = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ (f i0).val := by omega
    have hdvd : (i0.val + 2) ^ (f i0).val ∣ n :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin (n - 1) => (j.val + 2) ^ (f j).val)
        (Finset.mem_univ i0)) (dvd_of_eq hprod)
    have hle : (i0.val + 2) ^ 2 ≤ n :=
      le_trans (Nat.pow_le_pow_right (by omega) hge2) (Nat.le_of_dvd (by omega) hdvd)
    have hgt : X0 * X0 < (i0.val + 2) ^ 2 := by nlinarith
    omega
  refine ⟨i0, hi0X, hi0_eq1, fun j hji hjX => ?_⟩
  by_contra hj_ne
  have hsub : ({i0, j} : Finset (Fin (n - 1))) ⊆ Finset.univ := Finset.subset_univ _
  have hdvd : (∏ k ∈ ({i0, j} : Finset (Fin (n - 1))), (k.val + 2) ^ (f k).val) ∣ n :=
    dvd_trans (Finset.prod_dvd_prod_of_subset ({i0, j} : Finset (Fin (n - 1))) Finset.univ
      (fun k : Fin (n - 1) => (k.val + 2) ^ (f k).val) hsub) (dvd_of_eq hprod)
  rw [Finset.prod_pair hji.symm] at hdvd
  have hle : (i0.val + 2) * (j.val + 2) ≤ n := by
    have h1 : i0.val + 2 ≤ (i0.val + 2) ^ (f i0).val := by simp [hi0_eq1]
    have h2 : j.val + 2 ≤ (j.val + 2) ^ (f j).val := by
      calc j.val + 2 = (j.val + 2) ^ 1 := (pow_one _).symm
        _ ≤ (j.val + 2) ^ (f j).val := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans (Nat.mul_le_mul h1 h2) (Nat.le_of_dvd (by omega) hdvd)
  have hgt : X0 * X0 < (i0.val + 2) * (j.val + 2) := by nlinarith
  omega

lemma largeSet_card_eq {P : ℕ → Bool} {n X0 : ℕ}
    (hX0 : 2 ≤ X0) (hagree : ∀ m ∈ Finset.Icc 2 X0, P m = P0 m)
    (hn1 : 1 ≤ n) (hnX : n ≤ X0 * X0) :
    (largeSet P n X0).card =
      ((Finset.Ioc X0 n).filter (fun g => g ∣ n ∧ P g = true)).card := by
  let _ := hX0
  let S_hi : Finset (Fin (n - 1)) := Finset.univ.filter (fun i : Fin (n - 1) => X0 < i.val + 2)
  let S_lo : Finset (Fin (n - 1)) := Finset.univ.filter (fun i : Fin (n - 1) => ¬ X0 < i.val + 2)
  let toGen : (Fin (n - 1) → Fin (n + 1)) → ℕ :=
    fun f => ∏ i ∈ S_hi, (i.val + 2) ^ (f i).val
  let fromGen : ℕ → (Fin (n - 1) → Fin (n + 1)) := fun g i =>
    if i.val + 2 = g then ⟨1, by omega⟩
    else if i.val + 2 ≤ X0 then
      ⟨(n / g).factorization (i.val + 2), by
        by_cases hg0 : n / g = 0
        · simp [hg0]
        · have hlt := factorization_lt_succ hg0 (p := i.val + 2)
          have hle : n / g ≤ n := Nat.div_le_self n g
          omega⟩
    else ⟨0, by omega⟩
  refine Finset.card_nbij' toGen fromGen ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨i0, hi0X, hi0_1, hother⟩ := largeSet_unique_large hn1 hnX hf
    have hf_val := (Finset.mem_filter.mp hf).1
    obtain ⟨hprod, hP⟩ := (Finset.mem_filter.mp hf_val).2
    have hto : toGen f = i0.val + 2 := by
      dsimp only [toGen]
      rw [Finset.prod_eq_single i0]
      · simp [hi0_1]
      · intro j hj hji
        have hjX : X0 < j.val + 2 := (Finset.mem_filter.mp hj).2
        simp [hother j hji hjX]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0X⟩))
    have hdvd_i0 : i0.val + 2 ∣ n := by
      have hdvd : (i0.val + 2) ^ (f i0).val ∣ n :=
        dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin (n - 1) => (j.val + 2) ^ (f j).val)
          (Finset.mem_univ i0)) (dvd_of_eq hprod)
      simpa [hi0_1] using hdvd
    rw [hto]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi0X, Nat.le_of_dvd (by omega) hdvd_i0⟩,
      hdvd_i0, hP i0 (by omega)⟩
  · intro g hg
    have hg_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hg).1
    obtain ⟨hdvd, hPg⟩ := (Finset.mem_filter.mp hg).2
    have hgX : X0 < g := hg_ioc.1
    have hgn : g ≤ n := hg_ioc.2
    let m := n / g
    have hmg : m * g = n := Nat.div_mul_cancel hdvd
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0, zero_mul] at hmg; omega
      · exact Nat.pos_of_ne_zero hm0
    have hmX : m < X0 := by
      by_contra hge
      have hge' : X0 ≤ m := Nat.le_of_not_lt hge
      have : X0 * X0 < m * g := by nlinarith
      omega
    let i_g : Fin (n - 1) := ⟨g - 2, by omega⟩
    have hi_g_val : i_g.val + 2 = g := by dsimp [i_g]; omega
    have hprod_hi : (∏ i ∈ S_hi, (i.val + 2) ^ (fromGen g i).val) = g := by
      rw [Finset.prod_eq_single i_g]
      · simp [fromGen, hi_g_val]
      · intro j hj hji
        have hjX : X0 < j.val + 2 := (Finset.mem_filter.mp hj).2
        have hjne : j.val + 2 ≠ g := by intro h; apply hji; ext; dsimp [i_g]; omega
        have hjle : ¬ j.val + 2 ≤ X0 := by omega
        simp [fromGen, hjne, hjle]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    have hprod_lo : (∏ i ∈ S_lo, (i.val + 2) ^ (fromGen g i).val) = m := by
      have hcongr : (∏ i ∈ S_lo, (i.val + 2) ^ (fromGen g i).val) =
          ∏ i ∈ S_lo, (i.val + 2) ^ m.factorization (i.val + 2) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hiX : i.val + 2 ≤ X0 := by
          have := (Finset.mem_filter.mp hi).2; omega
        have hine : i.val + 2 ≠ g := by omega
        simp [fromGen, hine, hiX, m]
      rw [hcongr]
      have himg : (∏ i ∈ S_lo, (i.val + 2) ^ m.factorization (i.val + 2)) =
          ∏ p ∈ Finset.image (fun i : Fin (n - 1) => i.val + 2) S_lo, p ^ m.factorization p := by
        rw [Finset.prod_image (fun i _ j _ hij => by ext; omega)]
      have hsupp : m.factorization.support ⊆
          Finset.image (fun i : Fin (n - 1) => i.val + 2) S_lo := by
        intro p hp
        have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hpm : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        have hp2 : 2 ≤ p := hpr.two_le
        refine Finset.mem_image.mpr ⟨⟨p - 2, by omega⟩, ?_, by dsimp; omega⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      rw [himg, ← Finset.prod_subset hsupp]
      · exact Nat.prod_factorization_pow_eq_self (by omega)
      · intro p _ hpnot
        simp [Finsupp.notMem_support_iff.mp hpnot]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin (n - 1) => X0 < i.val + 2)
        (fun i : Fin (n - 1) => (i.val + 2) ^ (fromGen g i).val)
      dsimp only [S_hi, S_lo] at hprod_hi hprod_lo
      rw [← hsplit, hprod_hi, hprod_lo, mul_comm, hmg]
    · intro i hne
      by_cases hig : i.val + 2 = g
      · rw [hig]; exact hPg
      · by_cases hiX : i.val + 2 ≤ X0
        · have hne' : (n / g).factorization (i.val + 2) ≠ 0 := by
            simpa [fromGen, hig, hiX] using hne
          have hmem_pf : i.val + 2 ∈ m.primeFactors := by
            rw [← Nat.support_factorization]
            exact Finsupp.mem_support_iff.mpr hne'
          have hpr : Nat.Prime (i.val + 2) := Nat.prime_of_mem_primeFactors hmem_pf
          rw [hagree (i.val + 2) (Finset.mem_Icc.mpr ⟨by omega, hiX⟩)]
          simp [P0, hpr]
        · simp [fromGen, hig, hiX] at hne
    · intro hall
      have h0 := hall i_g (by omega)
      simp [fromGen, hi_g_val] at h0
  · intro f hf
    obtain ⟨i0, hi0X, hi0_1, hother⟩ := largeSet_unique_large hn1 hnX hf
    have hf_val := (Finset.mem_filter.mp hf).1
    obtain ⟨hprod, hP⟩ := (Finset.mem_filter.mp hf_val).2
    have hto : toGen f = i0.val + 2 := by
      dsimp only [toGen]
      rw [Finset.prod_eq_single i0]
      · simp [hi0_1]
      · intro j hj hji
        exact by simp [hother j hji (Finset.mem_filter.mp hj).2]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0X⟩))
    rw [hto]
    let g := i0.val + 2
    have hprod_hi : (∏ j ∈ S_hi, (j.val + 2) ^ (f j).val) = g := hto
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin (n - 1) => X0 < j.val + 2)
      (fun j : Fin (n - 1) => (j.val + 2) ^ (f j).val)
    rw [hprod] at hsplit
    have hprod_lo : (∏ j ∈ S_lo, (j.val + 2) ^ (f j).val) = n / g := by
      have hmul : g * (∏ j ∈ S_lo, (j.val + 2) ^ (f j).val) = n := by
        simpa [S_hi, S_lo, hprod_hi] using hsplit
      exact (Nat.div_eq_of_eq_mul_right (by omega : 0 < g) hmul.symm).symm
    funext j
    apply Fin.ext
    by_cases hjX : X0 < j.val + 2
    · by_cases hji : j = i0
      · subst hji
        simp [fromGen, hi0_1]
      · have hjne_val : j.val ≠ i0.val := fun h => hji (Fin.ext h)
        have hjle : ¬ j.val + 2 ≤ X0 := by omega
        simp [fromGen, hjne_val, hjle, hother j hji hjX]
    · have hjle : j.val + 2 ≤ X0 := by omega
      have hjne_val : j.val ≠ i0.val := by omega
      have hj_lo : j ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjX⟩
      have hfact_eq := prod_prime_powers_factorization (n := n) (e := fun k => (f k).val) hprod_lo
        (fun k hk hfk => by
          have hkle : k.val + 2 ≤ X0 := by have := (Finset.mem_filter.mp hk).2; omega
          have hPk := hP k hfk
          rw [hagree (k.val + 2) (Finset.mem_Icc.mpr ⟨by omega, hkle⟩)] at hPk
          simpa [P0] using hPk)
        hj_lo
      simp [fromGen, hjne_val, hjle, g, hfact_eq]
  · intro g hg
    have hg_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hg).1
    have hgX : X0 < g := hg_ioc.1
    have hgn : g ≤ n := hg_ioc.2
    let i_g : Fin (n - 1) := ⟨g - 2, by omega⟩
    have hi_g_val : i_g.val + 2 = g := by dsimp [i_g]; omega
    dsimp only [toGen]
    rw [Finset.prod_eq_single i_g]
    · simp [fromGen, hi_g_val]
    · intro j hj hji
      have hjX : X0 < j.val + 2 := (Finset.mem_filter.mp hj).2
      have hjne : j.val + 2 ≠ g := by intro h; apply hji; ext; dsimp [i_g]; omega
      have hjle : ¬ j.val + 2 ≤ X0 := by omega
      simp [fromGen, hjne, hjle]
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))

theorem dFn_sub_one_of_agree {P : ℕ → Bool} {X0 n : ℕ}
    (hX0 : 2 ≤ X0) (hagree : ∀ m ∈ Finset.Icc 2 X0, P m = P0 m)
    (hn1 : 1 ≤ n) (hnX : n ≤ X0 * X0) :
    (dFn P n : ℝ) - 1 = ∑ g ∈ Finset.Ioc X0 n, if g ∣ n then deltaFn P g else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hd_split : ∀ Q : ℕ → Bool, dFn Q n = (smallSet Q n X0).card + (largeSet Q n X0).card := by
    intro Q
    have h1 := Finset.card_filter_add_card_filter_not
      (s := validSet Q n n) (p := fun f => ∀ i : Fin (n - 1), X0 < i.val + 2 → (f i).val = 0)
    simpa [dFn, validSet, smallSet, largeSet, hn0] using h1.symm
  have hdP := hd_split P
  have hdP0 := hd_split P0
  have hsmall : smallSet P n X0 = smallSet P0 n X0 := by
    ext f
    simp only [smallSet, validSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨hp, h1⟩, h2⟩ => ⟨⟨hp, fun i hi => ?_⟩, h2⟩,
            fun ⟨⟨hp, h1⟩, h2⟩ => ⟨⟨hp, fun i hi => ?_⟩, h2⟩⟩
    · have hiX : i.val + 2 ≤ X0 := by by_contra hgt; exact hi (h2 i (by omega))
      rw [← hagree (i.val + 2) (Finset.mem_Icc.mpr ⟨by omega, hiX⟩)]
      exact h1 i hi
    · have hiX : i.val + 2 ≤ X0 := by by_contra hgt; exact hi (h2 i (by omega))
      rw [hagree (i.val + 2) (Finset.mem_Icc.mpr ⟨by omega, hiX⟩)]
      exact h1 i hi
  have hlargeP := largeSet_card_eq hX0 hagree hn1 hnX
  have hlargeP0 := largeSet_card_eq (P := P0) hX0 (fun _ _ => rfl) hn1 hnX
  have h1 := dFn_P0_eq_one hn1
  have hdiff : (dFn P n : ℝ) - 1 =
      (((Finset.Ioc X0 n).filter (fun g => g ∣ n ∧ P g = true)).card : ℝ) -
      (((Finset.Ioc X0 n).filter (fun g => g ∣ n ∧ P0 g = true)).card : ℝ) := by
    have hEq1 : (dFn P n : ℝ) = (smallSet P0 n X0).card +
        (((Finset.Ioc X0 n).filter (fun g => g ∣ n ∧ P g = true)).card : ℝ) := by
      rw [hdP, hsmall, hlargeP]; push_cast; ring
    have hEq2_nat : 1 = (smallSet P0 n X0).card +
        ((Finset.Ioc X0 n).filter (fun g => g ∣ n ∧ P0 g = true)).card := by omega
    have hEq2 : (1 : ℝ) = (smallSet P0 n X0).card +
        (((Finset.Ioc X0 n).filter (fun g => g ∣ n ∧ P0 g = true)).card : ℝ) := by
      exact_mod_cast hEq2_nat
    linarith
  rw [hdiff, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold deltaFn
  by_cases hdvd : g ∣ n <;> by_cases hPg : P g = true <;> by_cases hP0g : P0 g = true <;>
    simp [hdvd, hPg, hP0g]

theorem AFn_bound_of_delta_bound {P : ℕ → Bool} {X0 Y0 : ℕ} {B : ℝ}
    (hX0 : 2 ≤ X0) (hXY : X0 ≤ Y0)
    (hagree : ∀ m ∈ Finset.Icc 2 Y0, P m = P0 m)
    (hB0 : 0 ≤ B)
    (hDelta : ∀ u : ℕ, |∑ g ∈ Finset.Ioc Y0 u, deltaFn P g| ≤ B)
    {x : ℝ} (hx1 : 1 ≤ x) (hxM : x ≤ (X0 * X0 : ℕ)) :
    |AFn P x - x| ≤ 1 + ((⌊x⌋₊ / (Y0 + 1) : ℕ) : ℝ) * B := by
  have hx0 : 0 ≤ x := by linarith
  let m := ⌊x⌋₊
  have hmX : m ≤ X0 * X0 := by
    have hle : (m : ℝ) ≤ (X0 * X0 : ℕ) := (Nat.floor_le hx0).trans hxM
    exact_mod_cast hle
  have hagreeX : ∀ k ∈ Finset.Icc 2 X0, P k = P0 k := fun k hk =>
    hagree k (Finset.Icc_subset_Icc_right hXY hk)
  have hdelta_zero : ∀ g ∈ Finset.Ioc X0 Y0, deltaFn P g = 0 := by
    intro g hg
    have hg1 := (Finset.mem_Ioc.mp hg).1
    have hg2 := (Finset.mem_Ioc.mp hg).2
    unfold deltaFn
    rw [hagree g (Finset.mem_Icc.mpr ⟨by omega, hg2⟩)]
    ring
  have hsum_d : AFn P x - (m : ℝ) =
      ∑ n ∈ Finset.Icc 1 m, ∑ g ∈ Finset.Ioc Y0 m, if g ∣ n then deltaFn P g else 0 := by
    unfold AFn
    have hm_ones : (m : ℝ) = ∑ _n ∈ Finset.Icc 1 m, (1 : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_one]
    conv_lhs => rw [hm_ones]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnm := (Finset.mem_Icc.mp hn).2
    rw [dFn_sub_one_of_agree hX0 hagreeX hn1 (le_trans hnm hmX)]
    by_cases hnY : n ≤ Y0
    · have hL0 : ∑ g ∈ Finset.Ioc X0 n, (if g ∣ n then deltaFn P g else 0) = 0 := by
        refine Finset.sum_eq_zero fun g hg => ?_
        have hgY : g ∈ Finset.Ioc X0 Y0 :=
          Finset.Ioc_subset_Ioc_right hnY hg
        simp [hdelta_zero g hgY]
      have hR0 : ∑ g ∈ Finset.Ioc Y0 m, (if g ∣ n then deltaFn P g else 0) = 0 := by
        refine Finset.sum_eq_zero fun g hg => ?_
        have hgY : Y0 < g := (Finset.mem_Ioc.mp hg).1
        have hndvd : ¬ g ∣ n := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
        simp [hndvd]
      rw [hL0, hR0]
    · have hnY' : Y0 < n := Nat.lt_of_not_ge hnY
      have hsplit : Finset.Ioc X0 n = Finset.Ioc X0 Y0 ∪ Finset.Ioc Y0 n :=
        (Finset.Ioc_union_Ioc_eq_Ioc hXY hnY'.le).symm
      rw [hsplit, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
      have hL0 : ∑ g ∈ Finset.Ioc X0 Y0, (if g ∣ n then deltaFn P g else 0) = 0 :=
        Finset.sum_eq_zero fun g hg => by simp [hdelta_zero g hg]
      rw [hL0, zero_add]
      refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hnm) fun g hg hgn => ?_
      have hgt : n < g := by
        simp only [Finset.mem_Ioc, not_and] at hg hgn
        have := hgn hg.1; omega
      have hndvd : ¬ g ∣ n := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
      simp [hndvd]
  rw [Finset.sum_comm] at hsum_d
  let R := m / (Y0 + 1)
  have hmul_cnt : ∀ g ∈ Finset.Ioc Y0 m,
      (∑ n ∈ Finset.Icc 1 m, if g ∣ n then deltaFn P g else 0) =
      ∑ r ∈ Finset.Icc 1 R, if r * g ≤ m then deltaFn P g else 0 := by
    intro g hg
    have hgY : Y0 + 1 ≤ g := (Finset.mem_Ioc.mp hg).1
    have hgm : g ≤ m := (Finset.mem_Ioc.mp hg).2
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun n => n / g) (fun r => r * g) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn_icc, hdvd⟩ := Finset.mem_filter.mp hn
      have hn1 := (Finset.mem_Icc.mp hn_icc).1
      have hnm := (Finset.mem_Icc.mp hn_icc).2
      have hmul := Nat.div_mul_cancel hdvd
      have hdiv1 : 1 ≤ n / g := by
        rcases eq_or_ne (n / g) 0 with h0 | h0
        · rw [h0, zero_mul] at hmul; omega
        · exact Nat.pos_of_ne_zero h0
      have hdivR : n / g ≤ R :=
        le_trans (Nat.div_le_div_right hnm) (Nat.div_le_div_left hgY (by omega))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdiv1, hdivR⟩, by omega⟩
    · intro r hr
      obtain ⟨hr_icc, hrm⟩ := Finset.mem_filter.mp hr
      have hr1 := (Finset.mem_Icc.mp hr_icc).1
      have hrg1 : 1 ≤ r * g := by nlinarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrg1, hrm⟩, dvd_mul_left g r⟩
    · intro n hn
      exact Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    · intro r _
      exact Nat.mul_div_cancel r (by omega : 0 < g)
    · intro _ _; rfl
  rw [Finset.sum_congr rfl hmul_cnt, Finset.sum_comm] at hsum_d
  have hinner : ∀ r ∈ Finset.Icc 1 R,
      (∑ g ∈ Finset.Ioc Y0 m, if r * g ≤ m then deltaFn P g else 0) =
      ∑ g ∈ Finset.Ioc Y0 (m / r), deltaFn P g := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [← Finset.sum_filter]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hg1, _⟩, hrg⟩
      exact ⟨hg1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
    · rintro ⟨hg1, hgd⟩
      have hrg : g * r ≤ m := (Nat.le_div_iff_mul_le (by omega)).mp hgd
      exact ⟨⟨hg1, by nlinarith⟩, by linarith⟩
  rw [Finset.sum_congr rfl hinner] at hsum_d
  have habs_sum : |AFn P x - (m : ℝ)| ≤ (R : ℝ) * B := by
    rw [hsum_d]
    calc |∑ r ∈ Finset.Icc 1 R, ∑ g ∈ Finset.Ioc Y0 (m / r), deltaFn P g|
      _ ≤ ∑ r ∈ Finset.Icc 1 R, |∑ g ∈ Finset.Ioc Y0 (m / r), deltaFn P g| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 R, B := Finset.sum_le_sum fun r _ => hDelta (m / r)
      _ = (R : ℝ) * B := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hfl1 : (m : ℝ) ≤ x := Nat.floor_le hx0
  have hfl2 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hxm : |(m : ℝ) - x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  let _ := hB0
  calc |AFn P x - x|
    _ = |(AFn P x - (m : ℝ)) + ((m : ℝ) - x)| := by ring_nf
    _ ≤ |AFn P x - (m : ℝ)| + |(m : ℝ) - x| := abs_add_le _ _
    _ ≤ (R : ℝ) * B + 1 := add_le_add habs_sum hxm
    _ = 1 + (R : ℝ) * B := by ring

theorem LFn_P0_eq_vonMangoldt (n : ℕ) :
    LFn P0 n = ArithmeticFunction.vonMangoldt n := by
  unfold LFn
  by_cases hpp : IsPrimePow n
  · rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p0, k0, hp0, hk0, rfl⟩ := hpp
    have hp0_le : p0 ≤ p0 ^ k0 := Nat.le_self_pow hk0.ne' p0
    have hk0_le : k0 ≤ p0 ^ k0 := by
      have h1 : k0 < 2 ^ k0 := k0.lt_two_pow_self
      have h2 : 2 ^ k0 ≤ p0 ^ k0 := Nat.pow_le_pow_left hp0.two_le k0
      omega
    rw [Finset.sum_eq_single p0]
    · have hpos : ((Finset.Icc 1 (p0 ^ k0)).filter (fun k : ℕ => p0 ^ k = p0 ^ k0)).card > 0 :=
        Finset.card_pos.mpr ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0, hk0_le⟩, rfl⟩⟩
      simp [P0, hp0, hpos, ArithmeticFunction.vonMangoldt_apply_pow hk0.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp0]
    · intro p _ hpne
      split_ifs with hcond
      · exfalso
        obtain ⟨hPp, hcard⟩ := hcond
        have hpr : Nat.Prime p := by simpa [P0] using hPp
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have heq : p ^ k = p0 ^ k0 := (Finset.mem_filter.mp hk).2
        have hdvd : p ∣ p0 ^ k0 := by
          rw [← heq]
          exact dvd_pow_self p (by omega)
        exact hpne ((Nat.prime_dvd_prime_iff_eq hpr hp0).mp (hpr.dvd_of_dvd_pow hdvd))
      · rfl
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hp0.two_le, hp0_le⟩))
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hcond
    · exfalso
      obtain ⟨hPp, hcard⟩ := hcond
      have hpr : Nat.Prime p := by simpa [P0] using hPp
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have heq : p ^ k = n := (Finset.mem_filter.mp hk).2
      exact hpp ((isPrimePow_nat_iff n).mpr ⟨p, k, hpr, hk1, heq⟩)
    · rfl

theorem LFn_sub_P0_of_agree {P : ℕ → Bool} {X0 n : ℕ}
    (hX0 : 2 ≤ X0) (hagree : ∀ m ∈ Finset.Icc 2 X0, P m = P0 m)
    (hn1 : 1 ≤ n) (hnX : n ≤ X0 * X0) :
    LFn P n - LFn P0 n = deltaFn P n * Real.log (n : ℝ) := by
  let _ := hX0
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp [LFn]
  · unfold LFn
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single n]
    · have hpos : ((Finset.Icc 1 n).filter (fun k : ℕ => n ^ k = n)).card > 0 :=
        Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩, pow_one n⟩⟩
      unfold deltaFn
      by_cases hPn : P n = true <;> by_cases hP0n : P0 n = true <;>
        simp [hPn, hP0n, hpos]
    · intro p hp hpne
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      by_cases hcard : ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
      · obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have heq : p ^ k = n := (Finset.mem_filter.mp hk).2
        have hk2 : 2 ≤ k := by
          rcases eq_or_lt_of_le hk1 with rfl | hk2
          · rw [pow_one] at heq; exact False.elim (hpne heq)
          · exact hk2
        have hpX : p ≤ X0 := by
          by_contra hgt
          have hp2_le : p ^ 2 ≤ n := heq ▸ Nat.pow_le_pow_right (by omega) hk2
          have : X0 * X0 < p ^ 2 := by nlinarith
          omega
        rw [hagree p (Finset.mem_Icc.mpr ⟨hp2, hpX⟩)]
        ring
      · simp [hcard]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hn2, le_rfl⟩))

-- ============================================================================
-- Section 2: Analyticity of ZFn, Mellin Identity FFn P0 0 = ZFn, and RH Tests
-- ============================================================================

def testFn : (ℕ → Bool) → ℕ → ℝ → ℕ → ℕ → ℝ → ℝ → ℝ → Prop :=
  fun P M θ D j T r b =>
    let σ := θ + (1 / 2 - θ) / ((j : ℝ) + 1)
    let p : ℝ → ℂ := fun t =>
      let x := σ + (2 - σ) * max 0 (min 1 (min (4 * t) (3 - 4 * t)))
      let y := -T + 2 * T * max 0 (min 1 (min (4 * t - 1) (4 - 4 * t)))
      (x : ℂ) + (y : ℂ) * Complex.I
    let J := Set.Icc (0 : ℝ) 1
    (∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      (1 / (j : ℝ) ≤ |s.re - 1 / 2| ∨ s ∈ p '' J) → b * r ≤ ‖FFn P M s‖) ∧
    ∃ k h : ℤ, windFn (FFn P M ∘ p) k ∧ windFn (ZFn ∘ p) h ∧
      |(k : ℝ) - (h : ℝ)| ≤ (D : ℝ) * Real.log (2 + (j : ℝ))

noncomputable def tailFn : ℕ → ℝ → ℕ → ℕ → ℝ → ℝ := fun M θ C j T =>
  let u := (1 / 2 - θ) / ((j : ℝ) + 1)
  (C : ℝ) * (2 + T) ^ 2 * (M : ℝ) ^ (-u) / u

def validFn : ℚ → ℕ → ℕ → (ℕ → ℚ) → (ℕ → ℚ) → Prop := fun θ C D T r =>
  0 < θ ∧ θ < 1 / 4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
  ∀ j : ℕ, 1 ≤ j → (j : ℚ) < T j ∧ T j < (j : ℚ) + 1 ∧ 0 < r j

theorem ZFn_analyticOnNhd : AnalyticOnNhd ℂ ZFn Set.univ := by
  have hdiff_ne : ∀ z : ℂ, z ≠ 1 → DifferentiableAt ℂ ZFn z := by
    intro z hz
    have hev : ZFn =ᶠ[nhds z] fun w : ℂ => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [ZFn, hw]
    exact (((differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).mul
      (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq hev)
  intro s _
  rcases eq_or_ne s 1 with rfl | hs
  · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun z hz => hdiff_ne z hz)
    · have hupd : ZFn = Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1 := by
        ext w; by_cases hw : w = 1 <;> simp [ZFn, hw]
      rw [hupd, continuousAt_update_same]
      exact riemannZeta_residue_one
  · have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    exact ((DifferentiableOn.analyticOnNhd
      (fun z hz => (hdiff_ne z hz).differentiableWithinAt) hopen) s hs)

noncomputable def IFn (P : ℕ → Bool) (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), fFn P s x

noncomputable def fFnDeriv (P : ℕ → Bool) (s : ℂ) (x : ℝ) : ℂ :=
  -((Real.log x : ℂ) * fFn P s x)

lemma FFn_zero_eq (P : ℕ → Bool) (s : ℂ) :
    FFn P 0 s = s + s * (s - 1) * IFn P s := by
  simp [FFn, IFn, MeasureTheory.integral_Ici_eq_integral_Ioi]

lemma measurable_AFn (P : ℕ → Bool) : Measurable (AFn P) := by
  change Measurable ((fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (dFn P n : ℝ)) ∘ Nat.floor)
  exact Measurable.of_discrete.comp Nat.measurable_floor

lemma aestronglyMeasurable_fFn (P : ℕ → Bool) (s : ℂ) :
    MeasureTheory.AEStronglyMeasurable (fFn P s)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  have h1 : Measurable (fun x : ℝ => ((AFn P x - x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_AFn P).sub measurable_id)
  have h2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
    exact ((Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hx0)).hasDerivAt.continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)

lemma aestronglyMeasurable_fFnDeriv (P : ℕ → Bool) (s : ℂ) :
    MeasureTheory.AEStronglyMeasurable (fFnDeriv P s)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hlog : Measurable (fun x : ℝ => (Real.log x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp Real.measurable_log
  exact (hlog.aestronglyMeasurable.mul (aestronglyMeasurable_fFn P s)).neg

lemma norm_fFn_P0_le (s : ℂ) {x : ℝ} (hx : 1 < x) :
    ‖fFn P0 s x‖ ≤ x ^ (-s.re - 1) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hpow : 0 ≤ x ^ (-s.re - 1) := Real.rpow_nonneg hx0.le _
  unfold fFn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [hre]
  simpa using mul_le_mul_of_nonneg_right (abs_AFn_P0_sub_le hx.le) hpow

lemma integrableOn_fFn_P0 {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn (fFn P0 s) (Set.Ioi (1 : ℝ)) := by
  have hexp : -s.re - 1 < -1 := by linarith
  have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
  refine hdom.mono' (aestronglyMeasurable_fFn P0 s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_fFn_P0_le s hx

lemma log_le_sixteen_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (x ^ (1 / 16 : ℝ)) ≤ x ^ (1 / 16 : ℝ) :=
    Real.log_le_self (Real.rpow_nonneg hx0.le _)
  rw [Real.log_rpow hx0] at h1
  linarith

lemma norm_fFnDeriv_P0_le {s : ℂ} (hs : 1 / 8 < s.re) {x : ℝ} (hx : 1 < x) :
    ‖fFnDeriv P0 s x‖ ≤ 16 * x ^ (-17 / 16 : ℝ) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hlog16 : Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := log_le_sixteen_rpow hx.le
  have hf : ‖fFn P0 s x‖ ≤ x ^ (-9 / 8 : ℝ) :=
    (norm_fFn_P0_le s hx).trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  unfold fFnDeriv
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
  calc Real.log x * ‖fFn P0 s x‖
    _ ≤ (16 * x ^ (1 / 16 : ℝ)) * x ^ (-9 / 8 : ℝ) :=
        mul_le_mul hlog16 hf (norm_nonneg _) (by positivity)
    _ = 16 * (x ^ (1 / 16 : ℝ) * x ^ (-9 / 8 : ℝ)) := by ring
    _ = 16 * x ^ (-17 / 16 : ℝ) := by
        rw [← Real.rpow_add hx0]; ring_nf

lemma hasDerivAt_fFn (P : ℕ → Bool) {x : ℝ} (hx : 1 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ => fFn P z x) (fFnDeriv P s x) s := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hexp : HasDerivAt (fun z : ℂ => -z - 1) (-1) s := by
    simpa using ((hasDerivAt_id s).neg).sub_const (1 : ℂ)
  have hpow : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-z - 1))
      ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1)) s :=
    hexp.const_cpow (Or.inl hxne)
  have hmul : HasDerivAt (fun z : ℂ => fFn P z x)
      (((AFn P x - x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1))) s :=
    hpow.const_mul ((AFn P x - x : ℝ) : ℂ)
  have hval : ((AFn P x - x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1)) =
      fFnDeriv P s x := by
    unfold fFnDeriv fFn
    rw [← Complex.ofReal_log hx0.le]
    ring
  rwa [hval] at hmul

theorem FFn_P0_analyticOnNhd :
    AnalyticOnNhd ℂ (FFn P0 0) {s : ℂ | 1 / 8 < s.re} := by
  have hopen : IsOpen {z : ℂ | 1 / 8 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s0 hs0 => ?_) hopen
  have hs0' : 1 / 8 < s0.re := hs0
  have hnhds : {z : ℂ | 1 / 8 < z.re} ∈ nhds s0 := hopen.mem_nhds hs0'
  have hbound_int : MeasureTheory.IntegrableOn
      (fun x : ℝ => 16 * x ^ (-17 / 16 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 16
  have hI : HasDerivAt (IFn P0) (∫ x in Set.Ioi (1 : ℝ), fFnDeriv P0 s0 x) s0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
      (Filter.Eventually.of_forall (fun z => aestronglyMeasurable_fFn P0 z))
      (integrableOn_fFn_P0 (by linarith))
      (aestronglyMeasurable_fFnDeriv P0 s0)
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx z hz
        exact norm_fFnDeriv_P0_le hz hx)
      hbound_int
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx z _
        exact hasDerivAt_fFn P0 hx z)).2
  have hid : HasDerivAt (fun z : ℂ => z) 1 s0 := hasDerivAt_id s0
  have hpoly : HasDerivAt (fun z : ℂ => z * (z - 1)) (1 * (s0 - 1) + s0 * 1) s0 :=
    hid.mul (hid.sub_const (1 : ℂ))
  have hcomb : HasDerivAt (fun z : ℂ => z + z * (z - 1) * IFn P0 z)
      (1 + ((1 * (s0 - 1) + s0 * 1) * IFn P0 s0 +
        s0 * (s0 - 1) * ∫ x in Set.Ioi (1 : ℝ), fFnDeriv P0 s0 x)) s0 :=
    hid.add (hpoly.mul hI)
  rw [show (fun z : ℂ => z + z * (z - 1) * IFn P0 z) = FFn P0 0 from
    funext (fun z => (FFn_zero_eq P0 z).symm)] at hcomb
  exact hcomb.differentiableAt.differentiableWithinAt

noncomputable def termFnP0 (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 0 else Set.indicator (Set.Ici (n : ℝ)) (fun y : ℝ => y ^ (-t - 1)) x

lemma FFn_P0_real_eq_ZFn {t : ℝ} (ht : 3 < t) :
    FFn P0 0 (t : ℂ) = ZFn (t : ℂ) := by
  have hI_real : IFn P0 (t : ℂ) =
      ((∫ x in Set.Ioi (1 : ℝ), (AFn P0 x - x) * x ^ (-t - 1) : ℝ) : ℂ) := by
    unfold IFn
    rw [← integral_complex_ofReal]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := (lt_trans zero_lt_one hx).le
    unfold fFn
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0]
    push_cast; rfl
  have hint_diff : MeasureTheory.IntegrableOn
      (fun x : ℝ => (AFn P0 x - x) * x ^ (-t - 1)) (Set.Ioi (1 : ℝ)) := by
    have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-t - 1)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hmeas : Measurable (fun x : ℝ => (AFn P0 x - x) * x ^ (-t - 1)) :=
      ((measurable_AFn P0).sub measurable_id).mul (measurable_id.pow_const (-t - 1))
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    simpa using mul_le_mul_of_nonneg_right (abs_AFn_P0_sub_le hx.le) (Real.rpow_nonneg hx0.le _)
  have hint_x : MeasureTheory.IntegrableOn (fun x : ℝ => x * x ^ (-t - 1)) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -t < -1) zero_lt_one).congr_fun
      (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    calc x ^ (-t) = x ^ (1 + (-t - 1)) := by ring_nf
      _ = x ^ (1 : ℝ) * x ^ (-t - 1) := Real.rpow_add hx0 1 (-t - 1)
      _ = x * x ^ (-t - 1) := by rw [Real.rpow_one]
  have hint_A : MeasureTheory.IntegrableOn
      (fun x : ℝ => AFn P0 x * x ^ (-t - 1)) (Set.Ioi (1 : ℝ)) := by
    refine (hint_diff.add hint_x).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  have hsplit : (∫ x in Set.Ioi (1 : ℝ), (AFn P0 x - x) * x ^ (-t - 1)) =
      (∫ x in Set.Ioi (1 : ℝ), AFn P0 x * x ^ (-t - 1)) -
        ∫ x in Set.Ioi (1 : ℝ), x * x ^ (-t - 1) := by
    rw [← MeasureTheory.integral_sub hint_A hint_x]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hx_val : (∫ x in Set.Ioi (1 : ℝ), x * x ^ (-t - 1)) = 1 / (t - 1) := by
    have hcongr : (∫ x in Set.Ioi (1 : ℝ), x * x ^ (-t - 1)) =
        ∫ x in Set.Ioi (1 : ℝ), x ^ (-t) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      calc x * x ^ (-t - 1) = x ^ (1 : ℝ) * x ^ (-t - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (-t - 1)) := (Real.rpow_add hx0 1 (-t - 1)).symm
        _ = x ^ (-t) := by ring_nf
    rw [hcongr, integral_Ioi_rpow_of_lt (by linarith : -t < -1) zero_lt_one, Real.one_rpow]
    have ht1 : t - 1 ≠ 0 := by linarith
    have hmt1 : -t + 1 ≠ 0 := by linarith
    field_simp [ht1, hmt1]; ring
  have hterm_int : ∀ n : ℕ, MeasureTheory.Integrable (termFnP0 t n)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    intro n; unfold termFnP0
    split_ifs with hn
    · exact MeasureTheory.integrable_zero _ _ _
    · exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).indicator measurableSet_Ici
  have hterm_val : ∀ n : ℕ, (∫ x in Set.Ioi (1 : ℝ), termFnP0 t n x) =
      if n = 0 then 0 else (n : ℝ) ^ (-t) / t := by
    intro n; unfold termFnP0
    split_ifs with hn
    · simp
    · rw [MeasureTheory.integral_indicator measurableSet_Ici,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ici]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hset : (∫ x in Set.Ici (n : ℝ) ∩ Set.Ioi (1 : ℝ), x ^ (-t - 1)) =
          ∫ x in Set.Ioi (n : ℝ), x ^ (-t - 1) := by
        rcases eq_or_lt_of_le hn1 with rfl | hn_gt
        · have heq : Set.Ici ((1 : ℕ) : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioi ((1 : ℕ) : ℝ) := by
            ext y; simp only [Nat.cast_one, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
            exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
          rw [heq]
        · have hn_real : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
          have heq : Set.Ici (n : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ici (n : ℝ) := by
            ext y; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
            exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le hn_real h⟩⟩
          rw [heq, MeasureTheory.integral_Ici_eq_integral_Ioi]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [hset, integral_Ioi_rpow_of_lt (by linarith) hn_pos]
      have hsub : -t - 1 + 1 = -t := by ring
      rw [hsub]
      have ht0 : t ≠ 0 := by linarith
      field_simp [ht0]
  have hterm_nn : ∀ n x, 0 ≤ termFnP0 t n x := by
    intro n x; unfold termFnP0
    split_ifs with hn
    · exact le_rfl
    · refine Set.indicator_apply_nonneg fun hx => ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
      exact Real.rpow_nonneg (le_trans (le_trans zero_le_one hn1) hx) _
  have hterm_sum : Summable (fun n : ℕ => ∫ x in Set.Ioi (1 : ℝ), ‖termFnP0 t n x‖) := by
    have hmaj : Summable (fun n : ℕ => (1 / t) * (n : ℝ) ^ (-t)) :=
      (Real.summable_nat_rpow.mpr (by linarith : -t < -1)).mul_left (1 / t)
    refine hmaj.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      fun n => ?_
    have hnorm : (∫ x in Set.Ioi (1 : ℝ), ‖termFnP0 t n x‖) =
        ∫ x in Set.Ioi (1 : ℝ), termFnP0 t n x :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
        Real.norm_of_nonneg (hterm_nn n x))
    rw [hnorm, hterm_val n]
    split_ifs with hn
    · subst hn; rw [Nat.cast_zero, Real.zero_rpow (by linarith : -t ≠ 0), mul_zero]
    · exact le_of_eq (by ring)
  have htsum_eq : ∀ x : ℝ, 1 < x → (∑' n : ℕ, termFnP0 t n x) = AFn P0 x * x ^ (-t - 1) := by
    intro x hx
    have hx0 : 0 ≤ x := (lt_trans zero_lt_one hx).le
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
    · rw [AFn_P0_eq_floor hx0]
      have hcongr : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, termFnP0 t n x =
          ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, x ^ (-t - 1) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hn2 := (Finset.mem_Icc.mp hn).2
        have hn0 : n ≠ 0 := by omega
        have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hn2
        simp [termFnP0, hn0, Set.indicator_of_mem (Set.mem_Ici.mpr hnx)]
      rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    · intro n hn
      unfold termFnP0
      split_ifs with hn0
      · rfl
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hnot : ¬ (n ≤ ⌊x⌋₊) := fun hle => hn (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
        have hnx : ¬ ((n : ℝ) ≤ x) := fun hle => hnot ((Nat.le_floor_iff hx0).mpr hle)
        exact Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hnx) _
  have hA_val : (∫ x in Set.Ioi (1 : ℝ), AFn P0 x * x ^ (-t - 1)) =
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-t)) / t := by
    have hcongr : (∫ x in Set.Ioi (1 : ℝ), AFn P0 x * x ^ (-t - 1)) =
        ∫ x in Set.Ioi (1 : ℝ), ∑' n : ℕ, termFnP0 t n x :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => (htsum_eq x hx).symm
    rw [hcongr, ← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hterm_sum]
    simp_rw [hterm_val]
    rw [← tsum_div_const]
    refine tsum_congr fun n => ?_
    split_ifs <;> simp
  let D : ℝ := ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-t)
  have hreal_alg : t + t * (t - 1) * (D / t - 1 / (t - 1)) = (t - 1) * D := by
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t - 1 ≠ 0 := by linarith
    field_simp [ht0, ht1]; ring
  have hD_zeta : (D : ℂ) = riemannZeta (t : ℂ) := by
    rw [← LSeries_one_eq_riemannZeta (by simp; linarith : 1 < (t : ℂ).re)]
    unfold D LSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, Pi.one_apply, one_div,
        ← Complex.cpow_neg]
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast; rfl
  have ht_ne1 : (t : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre; linarith
  rw [FFn_zero_eq, hI_real, hsplit, hA_val, hx_val]
  have hcast : (t : ℂ) + (t : ℂ) * ((t : ℂ) - 1) * (((D / t - 1 / (t - 1) : ℝ)) : ℂ) =
      (((t + t * (t - 1) * (D / t - 1 / (t - 1)) : ℝ)) : ℂ) := by push_cast; rfl
  rw [hcast, hreal_alg, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    hD_zeta]
  simp [ZFn, ht_ne1]

theorem FFn_P0_eq_ZFn {s : ℂ} (hs : 1 / 8 < s.re) :
    FFn P0 0 s = ZFn s := by
  let U : Set ℂ := {z : ℂ | 1 / 8 < z.re}
  have hU_preconn : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      subst hab; simpa using hy
    · have h1 : a * (1 / 8) < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * (1 / 8) ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have hZ_U : AnalyticOnNhd ℂ ZFn U := ZFn_analyticOnNhd.mono (Set.subset_univ U)
  have h4_mem : (4 : ℂ) ∈ U := by simp [U]; norm_num
  have hfreq : ∃ᶠ z in nhdsWithin (4 : ℂ) {(4 : ℂ)}ᶜ, FFn P0 0 z = ZFn z := by
    by_contra hnot
    rw [Filter.not_frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnot
    obtain ⟨ε, hε_pos, hε⟩ := hnot
    set σ : ℝ := 4 + ε / 2 with hσ_def
    have hdist : dist (σ : ℂ) (4 : ℂ) < ε := by
      have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
      rw [h4, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hsub : σ - 4 = ε / 2 := by linarith [hσ_def]
      rw [hsub, abs_of_pos (by linarith)]; linarith
    have hne : (σ : ℂ) ∈ ({(4 : ℂ)}ᶜ : Set ℂ) := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
      linarith [hσ_def]
    exact hε hdist hne (FFn_P0_real_eq_ZFn (by linarith [hσ_def]))
  exact FFn_P0_analyticOnNhd.eqOn_of_preconnected_of_frequently_eq hZ_U hU_preconn h4_mem hfreq hs

lemma exists_good_T (j : ℕ) :
    ∃ q : ℚ, (j : ℚ) < q ∧ q < (j : ℚ) + 1 ∧
      ZFn ((1 / 2 : ℂ) + (q : ℂ) * Complex.I) ≠ 0 ∧
      ZFn ((1 / 2 : ℂ) - (q : ℂ) * Complex.I) ≠ 0 := by
  let g : ℂ → ℂ := fun w => ZFn ((1 / 2 : ℂ) + w * Complex.I) * ZFn ((1 / 2 : ℂ) - w * Complex.I)
  have hg_anal : AnalyticOnNhd ℂ g Set.univ := by
    have hopen : IsOpen (Set.univ : Set ℂ) := isOpen_univ
    refine DifferentiableOn.analyticOnNhd (fun w _ => ?_) hopen
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) + z * Complex.I) w :=
      (differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) - z * Complex.I) w :=
      (differentiableAt_const _).sub (differentiableAt_id.mul (differentiableAt_const _))
    have hZ1 := (ZFn_analyticOnNhd _ (Set.mem_univ _)).differentiableAt.comp w hd1
    have hZ2 := (ZFn_analyticOnNhd _ (Set.mem_univ _)).differentiableAt.comp w hd2
    exact (hZ1.mul hZ2).differentiableWithinAt
  have hg_ne_all : g (-Complex.I / 2) ≠ 0 := by
    dsimp only [g]
    have h1 : (1 / 2 : ℂ) + (-Complex.I / 2) * Complex.I = 1 := by
      calc (1 / 2 : ℂ) + (-Complex.I / 2) * Complex.I
        _ = 1 / 2 - (Complex.I * Complex.I) / 2 := by ring
        _ = 1 := by rw [Complex.I_mul_I]; norm_num
    have h2 : (1 / 2 : ℂ) - (-Complex.I / 2) * Complex.I = 0 := by
      calc (1 / 2 : ℂ) - (-Complex.I / 2) * Complex.I
        _ = 1 / 2 + (Complex.I * Complex.I) / 2 := by ring
        _ = 0 := by rw [Complex.I_mul_I]; norm_num
    rw [h1, h2]
    have hZ1 : ZFn 1 = 1 := by simp [ZFn]
    have hZ0 : ZFn 0 = 1 / 2 := by
      simp [ZFn, riemannZeta_zero]; norm_num
    rw [hZ1, hZ0]; norm_num
  let w0 : ℂ := ((j : ℝ) + 1 / 2 : ℝ)
  have hnot_freq : ¬ (∃ᶠ w in nhdsWithin w0 {w0}ᶜ, g w = 0) := by
    intro hfreq
    have hzero := hg_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ w0) hfreq (Set.mem_univ (-Complex.I / 2))
    exact hg_ne_all hzero
  rw [Filter.not_frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnot_freq
  obtain ⟨ε, hε_pos, hε⟩ := hnot_freq
  set δ : ℝ := min (1 / 4) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : (j : ℝ) + 1 / 2 < (j : ℝ) + 1 / 2 + δ)
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / 2 := min_le_right _ _
  have hqj1 : (j : ℚ) < q := by exact_mod_cast (by linarith : (j : ℝ) < (q : ℝ))
  have hqj2 : q < (j : ℚ) + 1 := by exact_mod_cast (by linarith : (q : ℝ) < (j : ℝ) + 1)
  have hdist : dist ((q : ℝ) : ℂ) w0 < ε := by
    dsimp only [w0]
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hne_w0 : ((q : ℝ) : ℂ) ∈ ({w0}ᶜ : Set ℂ) := by
    intro heq
    dsimp only [w0] at heq
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re] at hre
    linarith
  have hgq : g ((q : ℝ) : ℂ) ≠ 0 := hε hdist hne_w0
  have hgq' : ZFn ((1 / 2 : ℂ) + (q : ℂ) * Complex.I) *
      ZFn ((1 / 2 : ℂ) - (q : ℂ) * Complex.I) ≠ 0 := by
    simpa [g] using hgq
  exact ⟨q, hqj1, hqj2, mul_ne_zero_iff.mp hgq' |>.1, mul_ne_zero_iff.mp hgq' |>.2⟩

noncomputable def σFn (θ : ℝ) (j : ℕ) : ℝ :=
  θ + (1 / 2 - θ) / ((j : ℝ) + 1)

noncomputable def pFn (θ : ℝ) (j : ℕ) (T : ℝ) (t : ℝ) : ℂ :=
  let σ := σFn θ j
  let x := σ + (2 - σ) * max 0 (min 1 (min (4 * t) (3 - 4 * t)))
  let y := -T + 2 * T * max 0 (min 1 (min (4 * t - 1) (4 - 4 * t)))
  (x : ℂ) + (y : ℂ) * Complex.I

lemma continuous_pFn (θ : ℝ) (j : ℕ) (T : ℝ) : Continuous (pFn θ j T) := by
  unfold pFn
  have hc1 : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 (min (4 * t) (3 - 4 * t)))) :=
    continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).min (continuous_const.sub (continuous_const.mul continuous_id))))
  have hc2 : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 (min (4 * t - 1) (4 - 4 * t)))) :=
    continuous_const.max (continuous_const.min
      (((continuous_const.mul continuous_id).sub continuous_const).min
        (continuous_const.sub (continuous_const.mul continuous_id))))
  have hcx : Continuous (fun t : ℝ => σFn θ j + (2 - σFn θ j) * max 0 (min 1 (min (4 * t) (3 - 4 * t)))) :=
    continuous_const.add (continuous_const.mul hc1)
  have hcy : Continuous (fun t : ℝ => -T + 2 * T * max 0 (min 1 (min (4 * t - 1) (4 - 4 * t)))) :=
    continuous_const.add (continuous_const.mul hc2)
  exact (Complex.continuous_ofReal.comp hcx).add
    ((Complex.continuous_ofReal.comp hcy).mul continuous_const)

lemma pFn_outside_Icc (θ : ℝ) (j : ℕ) (T : ℝ) {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    pFn θ j T t = ((σFn θ j : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I := by
  unfold pFn
  rcases ht with ht0 | ht1
  · have h1 : max (0 : ℝ) (min 1 (min (4 * t) (3 - 4 * t))) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith)))
    have h2 : max (0 : ℝ) (min 1 (min (4 * t - 1) (4 - 4 * t))) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith)))
    simp [h1, h2]
  · have h1 : max (0 : ℝ) (min 1 (min (4 * t) (3 - 4 * t))) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))
    have h2 : max (0 : ℝ) (min 1 (min (4 * t - 1) (4 - 4 * t))) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))
    simp [h1, h2]

lemma pFn_zero_eq_one (θ : ℝ) (j : ℕ) (T : ℝ) :
    pFn θ j T 0 = pFn θ j T 1 := by
  rw [pFn_outside_Icc θ j T (Or.inl le_rfl), pFn_outside_Icc θ j T (Or.inr le_rfl)]

lemma pFn_mem_image_Icc (θ : ℝ) (j : ℕ) (T : ℝ) (t : ℝ) :
    pFn θ j T t ∈ pFn θ j T '' Set.Icc 0 1 := by
  by_cases ht0 : t ≤ 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [pFn_outside_Icc θ j T (Or.inl le_rfl), pFn_outside_Icc θ j T (Or.inl ht0)]
  · by_cases ht1 : 1 ≤ t
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [pFn_outside_Icc θ j T (Or.inl le_rfl), pFn_outside_Icc θ j T (Or.inr ht1)]
    · exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩

lemma σFn_le_half (j : ℕ) : σFn (1 / 5) j ≤ 1 / 2 := by
  unfold σFn
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hdiv : (1 / 2 - (1 / 5 : ℝ)) / ((j : ℝ) + 1) ≤ 3 / 10 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

lemma σFn_lt_half {j : ℕ} (hj : 1 ≤ j) : σFn (1 / 5) j < 1 / 2 := by
  unfold σFn
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hdiv : (1 / 2 - (1 / 5 : ℝ)) / ((j : ℝ) + 1) ≤ 3 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

lemma pFn_bounds {j : ℕ} {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    σFn (1 / 5) j ≤ (pFn (1 / 5) j T t).re ∧ (pFn (1 / 5) j T t).re ≤ 2 ∧
      |(pFn (1 / 5) j T t).im| ≤ T := by
  have hσ_lt2 : σFn (1 / 5) j < 2 := by linarith [σFn_le_half j]
  set α := max (0 : ℝ) (min 1 (min (4 * t) (3 - 4 * t)))
  set β := max (0 : ℝ) (min 1 (min (4 * t - 1) (4 - 4 * t)))
  have hα0 : 0 ≤ α := le_max_left _ _
  have hα1 : α ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hβ0 : 0 ≤ β := le_max_left _ _
  have hβ1 : β ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hre : (pFn (1 / 5) j T t).re = σFn (1 / 5) j + (2 - σFn (1 / 5) j) * α := by
    simp [pFn, α]
  have him : (pFn (1 / 5) j T t).im = -T + 2 * T * β := by
    simp [pFn, β]
  rw [hre, him]
  refine ⟨by nlinarith, by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

lemma pFn_re_eq_half_imp {j : ℕ} (hj : 1 ≤ j) (T : ℝ) {t : ℝ}
    (hre : (pFn (1 / 5) j T t).re = 1 / 2) :
    pFn (1 / 5) j T t = (1 / 2 : ℂ) - (T : ℂ) * Complex.I ∨
    pFn (1 / 5) j T t = (1 / 2 : ℂ) + (T : ℂ) * Complex.I := by
  have hσ_lt : σFn (1 / 5) j < 1 / 2 := σFn_lt_half hj
  set α := max (0 : ℝ) (min 1 (min (4 * t) (3 - 4 * t)))
  set β := max (0 : ℝ) (min 1 (min (4 * t - 1) (4 - 4 * t)))
  have hre_eq : σFn (1 / 5) j + (2 - σFn (1 / 5) j) * α = 1 / 2 := by
    simpa [pFn, α] using hre
  have hα_pos : 0 < α := by nlinarith
  have hα_lt1 : α < 1 := by nlinarith
  have him_eq : (pFn (1 / 5) j T t).im = -T + 2 * T * β := by simp [pFn, β]
  by_cases ht14 : t < 1 / 4
  · left
    have hβ0 : β = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith)))
    apply Complex.ext
    · simpa using hre
    · rw [him_eq, hβ0]; simp
  · by_cases ht12 : t ≤ 1 / 2
    · exfalso
      have hmin : min (4 * t) (3 - 4 * t) ≥ 1 := le_min (by linarith) (by linarith)
      have hα1 : α = 1 := by
        dsimp only [α]
        rw [min_eq_left hmin, max_eq_right zero_le_one]
      linarith
    · by_cases ht34 : t < 3 / 4
      · right
        have hmin : 1 ≤ min (4 * t - 1) (4 - 4 * t) := le_min (by linarith) (by linarith)
        have hβ1 : β = 1 := by
          dsimp only [β]
          rw [min_eq_left hmin, max_eq_right zero_le_one]
        apply Complex.ext
        · simpa using hre
        · rw [him_eq, hβ1]
          simp only [mul_one, Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
            Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
            zero_mul, add_zero, zero_add]
          ring
      · exfalso
        have hα0 : α = 0 :=
          max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))
        linarith

def testSet (j : ℕ) (T : ℝ) : Set ℂ :=
  {s : ℂ | σFn (1 / 5) j ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T ∧
    (1 / (j : ℝ) ≤ |s.re - 1 / 2| ∨ s ∈ pFn (1 / 5) j T '' Set.Icc 0 1)}

lemma isCompact_testSet (j : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    IsCompact (testSet j T) := by
  let _ := hT
  have hclosed_rect : IsClosed {s : ℂ | σFn (1 / 5) j ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hclosed_cond : IsClosed ({s : ℂ | 1 / (j : ℝ) ≤ |s.re - 1 / 2|} ∪
      (pFn (1 / 5) j T '' Set.Icc 0 1)) :=
    (isClosed_le continuous_const
      (continuous_abs.comp (Complex.continuous_re.sub continuous_const))).union
      (isCompact_Icc.image (continuous_pFn (1 / 5) j T)).isClosed
  have hclosed : IsClosed (testSet j T) := by
    have heq : testSet j T = {s : ℂ | σFn (1 / 5) j ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T} ∩
        ({s : ℂ | 1 / (j : ℝ) ≤ |s.re - 1 / 2|} ∪ (pFn (1 / 5) j T '' Set.Icc 0 1)) := by
      ext s; simp only [testSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]; tauto
    rw [heq]; exact hclosed_rect.inter hclosed_cond
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (2 + T)) hclosed ?_
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right]
  have hσ0 : 0 ≤ σFn (1 / 5) j := by
    unfold σFn
    have : 0 ≤ (1 / 2 - (1 / 5 : ℝ)) / ((j : ℝ) + 1) := div_nonneg (by norm_num) (by positivity)
    linarith
  have habs_re : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2.1⟩
  exact (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add habs_re hs.2.2.1)

lemma ZFn_ne_zero_on_testSet (hRH : RiemannHypothesis) {j : ℕ} (hj : 1 ≤ j)
    {T : ℝ} (hZplus : ZFn ((1 / 2 : ℂ) + (T : ℂ) * Complex.I) ≠ 0)
    (hZminus : ZFn ((1 / 2 : ℂ) - (T : ℂ) * Complex.I) ≠ 0)
    {s : ℂ} (hs : s ∈ testSet j T) : ZFn s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [ZFn]
  · intro hZs
    have hzeta0 : riemannZeta s = 0 := by
      simp only [ZFn, hs1, ↓reduceIte] at hZs
      exact (mul_eq_zero.mp hZs).resolve_left (sub_ne_zero.mpr hs1)
    have hσ_pos : 0 < σFn (1 / 5) j := by
      unfold σFn
      have : 0 ≤ (1 / 2 - (1 / 5 : ℝ)) / ((j : ℝ) + 1) := div_nonneg (by norm_num) (by positivity)
      linarith
    have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith [hs.1]
    have hs_half : s.re = 1 / 2 := hRH s hzeta0 hnot_triv hs1
    rcases hs.2.2.2 with hfar | ⟨t, _, rfl⟩
    · rw [hs_half, sub_self, abs_zero] at hfar
      have hj_pos : (0 : ℝ) < 1 / (j : ℝ) := by positivity
      linarith
    · rcases pFn_re_eq_half_imp hj T hs_half with hminus | hplus
      · rw [hminus] at hZs; exact hZminus hZs
      · rw [hplus] at hZs; exact hZplus hZs

lemma exists_windFn_of_closed_loop {g : ℝ → ℂ}
    (hgc : Continuous g) (hg0 : ∀ t : ℝ, g t ≠ 0) (hclosed : g 0 = g 1) :
    ∃ h : ℤ, windFn g h := by
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      ⟨g, hgc⟩ (Complex.exp_log (hg0 0)) (fun t => hg0 t)
  have hF_app : ∀ t : ℝ, Complex.exp (F t) = g t := fun t => congr_fun hF t
  have hexp_eq : Complex.exp (F 1) = Complex.exp (F 0) := by
    rw [hF_app 1, hF_app 0, hclosed]
  obtain ⟨h, hh⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  refine ⟨h, F, F.continuous.continuousOn, fun t _ => hF_app t, ?_⟩
  rw [hh]; ring

lemma windFn_congr_of_close {g1 g2 : ℝ → ℂ} {h : ℤ}
    (hw1 : windFn g1 h)
    (hg2_cont : ContinuousOn g2 (Set.Icc 0 1))
    (hg1_closed : g1 0 = g1 1)
    (hg2_closed : g2 0 = g2 1)
    (hg1_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g1 t ≠ 0)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g2 t - g1 t‖ < ‖g1 t‖) :
    windFn g2 h := by
  obtain ⟨u1, hu1_cont, hu1_exp, hu1_diff⟩ := hw1
  let d : ℝ → ℂ := fun t => (g2 t - g1 t) / g1 t
  have hg1_cont : ContinuousOn g1 (Set.Icc 0 1) := by
    refine (Complex.continuous_exp.comp_continuousOn hu1_cont).congr fun t ht => (hu1_exp t ht).symm
  have hd_cont : ContinuousOn d (Set.Icc 0 1) :=
    (hg2_cont.sub hg1_cont).div hg1_cont hg1_ne
  have hd_lt1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖d t‖ < 1 := by
    intro t ht
    dsimp only [d]
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (hg1_ne t ht))).mpr (hclose t ht)
  let q : ℝ → ℂ := fun t => 1 + d t
  have hq_slit : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ∈ Complex.slitPlane :=
    fun t ht => Complex.mem_slitPlane_of_norm_lt_one (hd_lt1 t ht)
  have hq_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ≠ 0 :=
    fun t ht => Complex.slitPlane_ne_zero (hq_slit t ht)
  have hlog_cont : ContinuousOn (fun t => Complex.log (q t)) (Set.Icc 0 1) := by
    intro t ht
    exact ContinuousAt.comp_continuousWithinAt (continuousAt_clog (hq_slit t ht))
      (continuousOn_const.add hd_cont t ht)
  refine ⟨fun t => u1 t + Complex.log (q t), hu1_cont.add hlog_cont, ?_, ?_⟩
  · intro t ht
    rw [Complex.exp_add, hu1_exp t ht, Complex.exp_log (hq_ne t ht)]
    dsimp only [q, d]
    have hne := hg1_ne t ht
    field_simp [hne]; ring
  · have hq01 : q 0 = q 1 := by
      dsimp only [q, d]
      rw [hg1_closed, hg2_closed]
    dsimp only
    rw [hq01]
    calc (u1 1 + Complex.log (q 1)) - (u1 0 + Complex.log (q 1))
      _ = u1 1 - u1 0 := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) := hu1_diff

lemma continuousOn_FFn_halfPlane {P : ℕ → Bool} {M i : ℕ}
    (hM0 : M ≠ 0)
    (hA_M : ∀ x : ℝ, 1 ≤ x → x ≤ (M : ℝ) → |AFn P x - x| ≤ 100 * x ^ (1 / 5 : ℝ)) :
    ContinuousOn (FFn P M) {s : ℂ | σFn (1 / 5) i ≤ s.re} := by
  let S : Set ℂ := {s : ℂ | σFn (1 / 5) i ≤ s.re}
  let u : ℝ := (1 / 2 - (1 / 5 : ℝ)) / ((i : ℝ) + 1)
  have hu_pos : 0 < u := div_pos (by norm_num) (by positivity)
  let F : ℂ → ℝ → ℂ := fun s x => if x ≤ (M : ℝ) then fFn P s x else 0
  have hF_meas : ∀ s ∈ S, MeasureTheory.AEStronglyMeasurable (F s)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    intro s _
    have heq : F s = Set.indicator (Set.Iic (M : ℝ)) (fFn P s) := by
      ext x; simp [F, Set.indicator]
    rw [heq]
    exact (aestronglyMeasurable_fFn P s).indicator measurableSet_Iic
  have h_bound : ∀ s ∈ S, ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)),
      ‖F s x‖ ≤ 100 * x ^ (-u - 1) := by
    intro s hs
    have hs_re : 1 / 5 + u ≤ s.re := hs
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    dsimp only [F]
    split_ifs with hxM
    · unfold fFn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      calc |AFn P x - x| * x ^ (-s.re - 1)
        _ ≤ (100 * x ^ (1 / 5 : ℝ)) * x ^ (-s.re - 1) :=
            mul_le_mul_of_nonneg_right (hA_M x hx.le hxM) (Real.rpow_nonneg hx0.le _)
        _ = 100 * x ^ (1 / 5 - s.re - 1) := by
            rw [mul_assoc, ← Real.rpow_add hx0]; ring_nf
        _ ≤ 100 * x ^ (-u - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)) (by norm_num)
    · simp only [norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)
  have bound_int : MeasureTheory.Integrable (fun x : ℝ => 100 * x ^ (-u - 1))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -u - 1 < -1) zero_lt_one).const_mul 100
  have h_cont : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)),
      ContinuousOn (fun s : ℂ => F s x) S := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp only [F]
    split_ifs with hxM
    · exact (continuous_iff_continuousAt.mpr
        (fun s => (hasDerivAt_fFn P hx s).continuousAt)).continuousOn
    · exact continuousOn_const
  have hint_cont : ContinuousOn (fun s : ℂ => ∫ x in Set.Ioi (1 : ℝ), F s x) S :=
    MeasureTheory.continuousOn_of_dominated hF_meas h_bound bound_int h_cont
  have hFFn_eq : FFn P M = fun s : ℂ => s + s * (s - 1) * ∫ x in Set.Ioi (1 : ℝ), F s x := by
    ext s; simp [FFn, F, hM0, MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [hFFn_eq]
  exact continuousOn_id.add
    ((continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).mul hint_cont)

lemma norm_FFn_sub_ZFn_le {P : ℕ → Bool} {X0 M i : ℕ} {T : ℝ}
    (hX0 : 2 ≤ X0) (hXM : X0 ≤ M)
    (hagree : ∀ n ∈ Finset.Icc 2 X0, P n = P0 n)
    (hA_M : ∀ x : ℝ, 1 ≤ x → x ≤ (M : ℝ) → |AFn P x - x| ≤ 100 * x ^ (1 / 5 : ℝ))
    {s : ℂ} (hs_lo : σFn (1 / 5) i ≤ s.re) (hs_hi : s.re ≤ 2)
    (hT0 : 0 ≤ T) (hs_im : |s.im| ≤ T) :
    let u := (1 / 2 - (1 / 5 : ℝ)) / ((i : ℝ) + 1)
    ‖FFn P M s - ZFn s‖ ≤
      (2 + T) * (3 + T) * (101 / u) * (X0 : ℝ) ^ (-u) := by
  intro u
  have hu_pos : 0 < u := div_pos (by norm_num) (by positivity)
  have hσ_pos : 1 / 8 < s.re := by
    have : 1 / 5 + u ≤ s.re := hs_lo
    linarith
  rw [← FFn_P0_eq_ZFn hσ_pos]
  have hM0 : M ≠ 0 := by omega
  let gP : ℝ → ℂ := fun x => if x ≤ (M : ℝ) then fFn P s x else 0
  have hF_P : FFn P M s = s + s * (s - 1) * ∫ x in Set.Ioi (1 : ℝ), gP x := by
    simp [FFn, gP, hM0, MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [hF_P, FFn_zero_eq P0 s]
  have hsub_alg : (s + s * (s - 1) * ∫ x in Set.Ioi (1 : ℝ), gP x) -
      (s + s * (s - 1) * IFn P0 s) =
      s * (s - 1) * ((∫ x in Set.Ioi (1 : ℝ), gP x) - ∫ x in Set.Ioi (1 : ℝ), fFn P0 s x) := by
    unfold IFn; ring
  rw [hsub_alg]
  have hgP_meas : MeasureTheory.AEStronglyMeasurable gP
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    have heq : gP = Set.indicator (Set.Iic (M : ℝ)) (fFn P s) := by
      ext x; simp [gP, Set.indicator]
    rw [heq]
    exact (aestronglyMeasurable_fFn P s).indicator measurableSet_Iic
  have hgP_bound : ∀ x : ℝ, 1 < x → ‖gP x‖ ≤ 100 * x ^ (1 / 5 - s.re - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    dsimp only [gP]
    split_ifs with hxM
    · unfold fFn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      calc |AFn P x - x| * x ^ (-s.re - 1)
        _ ≤ (100 * x ^ (1 / 5 : ℝ)) * x ^ (-s.re - 1) :=
            mul_le_mul_of_nonneg_right (hA_M x hx.le hxM) (Real.rpow_nonneg hx0.le _)
        _ = 100 * (x ^ (1 / 5 : ℝ) * x ^ (-s.re - 1)) := by ring
        _ = 100 * x ^ (1 / 5 - s.re - 1) := by rw [← Real.rpow_add hx0]; ring_nf
    · simp only [norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)
  have hgP_int : MeasureTheory.IntegrableOn gP (Set.Ioi (1 : ℝ)) := by
    have hexp : 1 / 5 - s.re - 1 < -1 := by
      have : 1 / 5 + u ≤ s.re := hs_lo
      linarith
    refine ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul 100).mono' hgP_meas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    exact hgP_bound x hx
  have hf0_int : MeasureTheory.IntegrableOn (fFn P0 s) (Set.Ioi (1 : ℝ)) :=
    integrableOn_fFn_P0 (by linarith)
  rw [← MeasureTheory.integral_sub hgP_int hf0_int]
  let dom : ℝ → ℝ := Set.indicator (Set.Ioi (X0 : ℝ)) (fun x : ℝ => 101 * x ^ (-u - 1))
  have hdom_int : MeasureTheory.IntegrableOn dom (Set.Ioi (1 : ℝ)) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -u - 1 < -1) zero_lt_one).const_mul 101).indicator
      measurableSet_Ioi
  have hpt : ∀ x : ℝ, 1 < x → ‖gP x - fFn P0 s x‖ ≤ dom x := by
    intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    by_cases hxX : x ≤ (X0 : ℝ)
    · have hdom0 : dom x = 0 := Set.indicator_of_notMem (by simp; linarith) _
      have hxM : x ≤ (M : ℝ) := hxX.trans (by exact_mod_cast hXM)
      have hgPx : gP x = fFn P s x := by simp [gP, hxM]
      have hfl_le : ⌊x⌋₊ ≤ X0 := by
        have h1 : (⌊x⌋₊ : ℝ) ≤ (X0 : ℝ) := (Nat.floor_le hx0.le).trans hxX
        exact_mod_cast h1
      have hA_eq : AFn P x = AFn P0 x := by
        unfold AFn
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hnX : n ≤ X0 := (Finset.mem_Icc.mp hn).2.trans hfl_le
        have hd_sub := dFn_sub_one_of_agree hX0 hagree hn1 (by nlinarith)
        have hIoc_empty : Finset.Ioc X0 n = ∅ := Finset.Ioc_eq_empty_of_le hnX
        rw [hIoc_empty, Finset.sum_empty] at hd_sub
        rw [dFn_P0_eq_one hn1, Nat.cast_one]
        linarith
      rw [hgPx, hdom0]
      simp [fFn, hA_eq]
    · have hxX' : (X0 : ℝ) < x := lt_of_not_ge hxX
      have hdom_val : dom x = 101 * x ^ (-u - 1) := Set.indicator_of_mem hxX' _
      rw [hdom_val]
      have hexp_le1 : 1 / 5 - s.re - 1 ≤ -u - 1 := by
        have : 1 / 5 + u ≤ s.re := hs_lo
        linarith
      have hexp_le2 : -s.re - 1 ≤ -u - 1 := by linarith
      have hb1 : ‖gP x‖ ≤ 100 * x ^ (-u - 1) :=
        (hgP_bound x hx).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx.le hexp_le1) (by norm_num))
      have hb2 : ‖fFn P0 s x‖ ≤ x ^ (-u - 1) :=
        (norm_fFn_P0_le s hx).trans (Real.rpow_le_rpow_of_exponent_le hx.le hexp_le2)
      calc ‖gP x - fFn P0 s x‖
        _ ≤ ‖gP x‖ + ‖fFn P0 s x‖ := norm_sub_le _ _
        _ ≤ 100 * x ^ (-u - 1) + x ^ (-u - 1) := add_le_add hb1 hb2
        _ = 101 * x ^ (-u - 1) := by ring
  have hint_norm : ‖∫ x in Set.Ioi (1 : ℝ), (gP x - fFn P0 s x)‖ ≤
      (101 / u) * (X0 : ℝ) ^ (-u) := by
    calc ‖∫ x in Set.Ioi (1 : ℝ), (gP x - fFn P0 s x)‖
      _ ≤ ∫ x in Set.Ioi (1 : ℝ), dom x := by
          refine MeasureTheory.norm_integral_le_of_norm_le hdom_int ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
          exact hpt x hx
      _ = ∫ x in Set.Ioi (X0 : ℝ), 101 * x ^ (-u - 1) := by
          dsimp only [dom]
          rw [MeasureTheory.integral_indicator measurableSet_Ioi,
            MeasureTheory.Measure.restrict_restrict measurableSet_Ioi]
          have hX1 : (1 : ℝ) ≤ (X0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ X0)
          have heq : Set.Ioi (X0 : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioi (X0 : ℝ) :=
            Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hX1)
          rw [heq]
      _ = 101 * ∫ x in Set.Ioi (X0 : ℝ), x ^ (-u - 1) := MeasureTheory.integral_const_mul _ _
      _ = (101 / u) * (X0 : ℝ) ^ (-u) := by
          have hX0_pos : (0 : ℝ) < (X0 : ℝ) := by exact_mod_cast (by omega : 0 < X0)
          rw [integral_Ioi_rpow_of_lt (by linarith : -u - 1 < -1) hX0_pos]
          have hsub : -u - 1 + 1 = -u := by ring
          rw [hsub]
          have hu_ne : u ≠ 0 := hu_pos.ne'
          field_simp [hu_ne]
  have hs_norm : ‖s‖ ≤ 2 + T := by
    have hre_abs : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hs_hi⟩
    exact (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add hre_abs hs_im)
  have hs1_norm : ‖s - 1‖ ≤ 3 + T := by
    have hre_abs : |(s - 1).re| ≤ 3 := by
      simp only [Complex.sub_re, Complex.one_re]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him_abs : |(s - 1).im| ≤ T := by simpa using hs_im
    exact (Complex.norm_le_abs_re_add_abs_im (s - 1)).trans (add_le_add hre_abs him_abs)
  rw [norm_mul, norm_mul]
  let _ := hT0
  calc ‖s‖ * ‖s - 1‖ * ‖∫ x in Set.Ioi (1 : ℝ), (gP x - fFn P0 s x)‖
    _ ≤ ((2 + T) * (3 + T)) * ((101 / u) * (X0 : ℝ) ^ (-u)) :=
        mul_le_mul (mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by linarith))
          hint_norm (norm_nonneg _) (by positivity)
    _ = (2 + T) * (3 + T) * (101 / u) * (X0 : ℝ) ^ (-u) := by ring

lemma tendsto_two_pow_mul_rpow_neg {a : ℕ} (ha : 1 ≤ a) {u : ℝ} (hu : 0 < u) :
    Filter.Tendsto (fun k : ℕ => ((2 ^ (a * k) : ℕ) : ℝ) ^ (-u)) Filter.atTop (nhds 0) := by
  let α : ℝ := ((2 : ℝ) ^ a) ^ (-u)
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ a := one_lt_pow₀ (by norm_num) (by omega)
  have hα0 : 0 ≤ α := Real.rpow_nonneg (by positivity) _
  have hα1 : α < 1 := Real.rpow_lt_one_of_one_lt_of_neg h2a_gt1 (by linarith)
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).congr fun k => ?_
  dsimp only [α]
  rw [← Real.rpow_natCast (((2 : ℝ) ^ a) ^ (-u)) k, ← Real.rpow_mul (by positivity)]
  have hcast : ((2 ^ (a * k) : ℕ) : ℝ) = ((2 : ℝ) ^ a) ^ (k : ℝ) := by
    rw [Real.rpow_natCast, ← pow_mul]
    push_cast; rfl
  rw [hcast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

theorem exists_valid_and_good_of_agree (hRH : RiemannHypothesis) :
    ∃ (D : ℕ) (T r : ℕ → ℚ), validFn (1 / 5) 100 D T r ∧
      ∀ J : ℕ, 1 ≤ J → ∀ᶠ k : ℕ in Filter.atTop,
        ∀ P : ℕ → Bool,
          (∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P n = P0 n) →
          (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) →
            |AFn P x - x| ≤ 100 * x ^ (1 / 5 : ℝ)) →
          ∀ i ∈ Finset.Icc 1 J,
            tailFn (2 ^ (21 * k)) (1 / 5) 100 i (T i) ≤ (r i : ℝ) ∧
            testFn P (2 ^ (21 * k)) (1 / 5) D i (T i) (r i) 3 := by
  classical
  let T : ℕ → ℚ := fun j => if j = 0 then 0 else (exists_good_T j).choose
  have hT_spec : ∀ j : ℕ, 1 ≤ j →
      (j : ℚ) < T j ∧ T j < (j : ℚ) + 1 ∧
      ZFn ((1 / 2 : ℂ) + ((T j : ℝ) : ℂ) * Complex.I) ≠ 0 ∧
      ZFn ((1 / 2 : ℂ) - ((T j : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro j hj
    have hj0 : j ≠ 0 := by omega
    simpa [T, hj0] using (exists_good_T j).choose_spec
  have hexists_r : ∀ j : ℕ, ∃ q : ℚ, 0 < q ∧
      (1 ≤ j → ∀ s ∈ testSet j (T j : ℝ), 6 * (q : ℝ) < ‖ZFn s‖) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨hTj1, _, hZp, hZm⟩ := hT_spec j hj
      have hT_nn : (0 : ℝ) ≤ (T j : ℝ) := by
        have : (1 : ℚ) ≤ T j := le_trans (by exact_mod_cast hj) hTj1.le
        exact_mod_cast le_trans zero_le_one this
      have hK_comp : IsCompact (testSet j (T j : ℝ)) := isCompact_testSet j hT_nn
      have hp0_mem : pFn (1 / 5) j (T j : ℝ) 0 ∈ testSet j (T j : ℝ) := by
        obtain ⟨hb1, hb2, hb3⟩ := pFn_bounds (j := j) hT_nn 0
        exact ⟨hb1, hb2, hb3, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
      have hZ_cont : ContinuousOn (fun s : ℂ => ‖ZFn s‖) (testSet j (T j : ℝ)) :=
        continuous_norm.comp_continuousOn
          (ZFn_analyticOnNhd.continuousOn.mono (Set.subset_univ _))
      obtain ⟨s0, hs0_mem, hs0_min⟩ := hK_comp.exists_isMinOn ⟨_, hp0_mem⟩ hZ_cont
      have hm_pos : 0 < ‖ZFn s0‖ :=
        norm_pos_iff.mpr (ZFn_ne_zero_on_testSet hRH hj hZp hZm hs0_mem)
      obtain ⟨q, hq0, hqm⟩ := exists_rat_btwn (by linarith : (0 : ℝ) < ‖ZFn s0‖ / 6)
      refine ⟨q, by exact_mod_cast hq0, fun _ s hs => ?_⟩
      have hle : ‖ZFn s0‖ ≤ ‖ZFn s‖ := hs0_min hs
      linarith
    · exact ⟨1, one_pos, fun h => False.elim (hj h)⟩
  let r : ℕ → ℚ := fun j => (hexists_r j).choose
  have hr_spec : ∀ j : ℕ, 0 < r j ∧
      (1 ≤ j → ∀ s ∈ testSet j (T j : ℝ), 6 * (r j : ℝ) < ‖ZFn s‖) :=
    fun j => (hexists_r j).choose_spec
  refine ⟨1, T, r, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, fun j hj => ?_⟩
    exact ⟨(hT_spec j hj).1, (hT_spec j hj).2.1, (hr_spec j).1⟩
  · intro J _
    have hall : ∀ i ∈ Finset.Icc 1 J, ∀ᶠ k : ℕ in Filter.atTop,
        tailFn (2 ^ (21 * k)) (1 / 5) 100 i (T i) ≤ (r i : ℝ) ∧
        (let u := (1 / 2 - (1 / 5 : ℝ)) / ((i : ℝ) + 1)
         (2 + (T i : ℝ)) * (3 + (T i : ℝ)) * (101 / u) * ((2 ^ (19 * k) : ℕ) : ℝ) ^ (-u) ≤
           (r i : ℝ)) ∧
        1 ≤ k := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hr_pos : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast (hr_spec i).1
      set u : ℝ := (1 / 2 - (1 / 5 : ℝ)) / ((i : ℝ) + 1)
      have hu_pos : 0 < u := div_pos (by norm_num) (by positivity)
      have htail_lim : Filter.Tendsto
          (fun k : ℕ => tailFn (2 ^ (21 * k)) (1 / 5) 100 i (T i)) Filter.atTop (nhds 0) := by
        unfold tailFn
        have h1 := (tendsto_two_pow_mul_rpow_neg (by norm_num : 1 ≤ 21) hu_pos).const_mul
          ((100 : ℝ) * (2 + (T i : ℝ)) ^ 2)
        have h2 := h1.div_const u
        simpa [u] using h2
      have herr_lim : Filter.Tendsto
          (fun k : ℕ => (2 + (T i : ℝ)) * (3 + (T i : ℝ)) * (101 / u) *
            ((2 ^ (19 * k) : ℕ) : ℝ) ^ (-u)) Filter.atTop (nhds 0) := by
        simpa using (tendsto_two_pow_mul_rpow_neg (by norm_num : 1 ≤ 19) hu_pos).const_mul
          ((2 + (T i : ℝ)) * (3 + (T i : ℝ)) * (101 / u))
      have h_ev1 : ∀ᶠ k : ℕ in Filter.atTop,
          tailFn (2 ^ (21 * k)) (1 / 5) 100 i (T i) ≤ (r i : ℝ) :=
        (htail_lim.eventually (ge_mem_nhds hr_pos))
      have h_ev2 : ∀ᶠ k : ℕ in Filter.atTop,
          (2 + (T i : ℝ)) * (3 + (T i : ℝ)) * (101 / u) *
            ((2 ^ (19 * k) : ℕ) : ℝ) ^ (-u) ≤ (r i : ℝ) :=
        (herr_lim.eventually (ge_mem_nhds hr_pos))
      filter_upwards [h_ev1, h_ev2, Filter.eventually_ge_atTop 1] with k hk1 hk2 hk3
      exact ⟨hk1, hk2, hk3⟩
    filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 J)).mpr hall,
      Filter.eventually_ge_atTop 1] with k hk hk_ge1 P hagree hA_M i hi
    obtain ⟨htail_i, herr_i, _⟩ := hk i hi
    refine ⟨htail_i, ?_⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hT_nn : (0 : ℝ) ≤ (T i : ℝ) := by
      have : (1 : ℚ) ≤ T i := le_trans (by exact_mod_cast hi1) (hT_spec i hi1).1.le
      exact_mod_cast le_trans zero_le_one this
    have hX0_ge2 : 2 ≤ 2 ^ (19 * k) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (19 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hXM : 2 ^ (19 * k) ≤ 2 ^ (21 * k) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have herr_rect : ∀ s : ℂ, σFn (1 / 5) i ≤ s.re → s.re ≤ 2 → |s.im| ≤ (T i : ℝ) →
        ‖FFn P (2 ^ (21 * k)) s - ZFn s‖ ≤ (r i : ℝ) := by
      intro s h1 h2 h3
      exact (norm_FFn_sub_ZFn_le hX0_ge2 hXM hagree hA_M h1 h2 hT_nn h3).trans herr_i
    change (∀ s : ℂ, σFn (1 / 5) i ≤ s.re → s.re ≤ 2 → |s.im| ≤ (T i : ℝ) →
        (1 / (i : ℝ) ≤ |s.re - 1 / 2| ∨ s ∈ pFn (1 / 5) i (T i : ℝ) '' Set.Icc 0 1) →
        3 * (r i : ℝ) ≤ ‖FFn P (2 ^ (21 * k)) s‖) ∧
      ∃ k_1 h : ℤ, windFn (FFn P (2 ^ (21 * k)) ∘ pFn (1 / 5) i (T i : ℝ)) k_1 ∧
        windFn (ZFn ∘ pFn (1 / 5) i (T i : ℝ)) h ∧
        |(k_1 : ℝ) - (h : ℝ)| ≤ ((1 : ℕ) : ℝ) * Real.log (2 + (i : ℝ))
    refine ⟨?_, ?_⟩
    · intro s hs1 hs2 hs3 hs4
      have hs_mem : s ∈ testSet i (T i : ℝ) := ⟨hs1, hs2, hs3, hs4⟩
      have hr_pos : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast (hr_spec i).1
      have hZ_gt : 6 * (r i : ℝ) < ‖ZFn s‖ := (hr_spec i).2 hi1 s hs_mem
      have herr_s : ‖FFn P (2 ^ (21 * k)) s - ZFn s‖ ≤ (r i : ℝ) :=
        herr_rect s hs1 hs2 hs3
      have htri : ‖ZFn s‖ ≤ ‖FFn P (2 ^ (21 * k)) s‖ + ‖FFn P (2 ^ (21 * k)) s - ZFn s‖ := by
        calc ‖ZFn s‖ = ‖FFn P (2 ^ (21 * k)) s - (FFn P (2 ^ (21 * k)) s - ZFn s)‖ := by ring_nf
          _ ≤ ‖FFn P (2 ^ (21 * k)) s‖ + ‖FFn P (2 ^ (21 * k)) s - ZFn s‖ := norm_sub_le _ _
      linarith
    · have hp_in_K : ∀ t : ℝ, pFn (1 / 5) i (T i : ℝ) t ∈ testSet i (T i : ℝ) := by
        intro t
        obtain ⟨hb1, hb2, hb3⟩ := pFn_bounds (j := i) hT_nn t
        exact ⟨hb1, hb2, hb3, Or.inr (pFn_mem_image_Icc (1 / 5) i (T i : ℝ) t)⟩
      have hZp_cont : Continuous (ZFn ∘ pFn (1 / 5) i (T i : ℝ)) :=
        (ZFn_analyticOnNhd.continuousOn.comp_continuous (continuous_pFn (1 / 5) i (T i : ℝ))
          fun _ => Set.mem_univ _)
      have hZp_ne : ∀ t : ℝ, (ZFn ∘ pFn (1 / 5) i (T i : ℝ)) t ≠ 0 := by
        intro t
        dsimp only [Function.comp_apply]
        have hgt := (hr_spec i).2 hi1 _ (hp_in_K t)
        have hr_pos : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast (hr_spec i).1
        exact norm_pos_iff.mp (by linarith)
      have hZp_closed : (ZFn ∘ pFn (1 / 5) i (T i : ℝ)) 0 = (ZFn ∘ pFn (1 / 5) i (T i : ℝ)) 1 :=
        congrArg ZFn (pFn_zero_eq_one (1 / 5) i (T i : ℝ))
      obtain ⟨h, hwindZ⟩ := exists_windFn_of_closed_loop hZp_cont hZp_ne hZp_closed
      have hFp_cont : ContinuousOn (FFn P (2 ^ (21 * k)) ∘ pFn (1 / 5) i (T i : ℝ))
          (Set.Icc 0 1) :=
        ((continuousOn_FFn_halfPlane (i := i) (by positivity) hA_M).comp_continuous
          (continuous_pFn (1 / 5) i (T i : ℝ))
          (fun t => (pFn_bounds (j := i) hT_nn t).1)).continuousOn
      have hFp_closed : (FFn P (2 ^ (21 * k)) ∘ pFn (1 / 5) i (T i : ℝ)) 0 =
          (FFn P (2 ^ (21 * k)) ∘ pFn (1 / 5) i (T i : ℝ)) 1 :=
        congrArg (FFn P (2 ^ (21 * k))) (pFn_zero_eq_one (1 / 5) i (T i : ℝ))
      have hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖(FFn P (2 ^ (21 * k)) ∘ pFn (1 / 5) i (T i : ℝ)) t -
            (ZFn ∘ pFn (1 / 5) i (T i : ℝ)) t‖ <
          ‖(ZFn ∘ pFn (1 / 5) i (T i : ℝ)) t‖ := by
        intro t _
        dsimp only [Function.comp_apply]
        obtain ⟨hb1, hb2, hb3⟩ := pFn_bounds (j := i) hT_nn t
        have herr_t := herr_rect _ hb1 hb2 hb3
        have hZ_gt := (hr_spec i).2 hi1 _ (hp_in_K t)
        have hr_pos : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast (hr_spec i).1
        linarith
      have hwindF := windFn_congr_of_close hwindZ hFp_cont hZp_closed hFp_closed
        (fun t _ => hZp_ne t) hclose
      refine ⟨h, h, hwindF, hwindZ, ?_⟩
      rw [sub_self, abs_zero]
      have hlog_nn : 0 ≤ Real.log (2 + (i : ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])
      exact mul_nonneg (by positivity) hlog_nn

end Conjectures.TriangleLogSaving.Is3Aux
