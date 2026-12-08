import Conjectures.Goldbach.LinnikFourUnconditional.A1
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.LinnikFourUnconditional.A4
import Conjectures.Goldbach.LinnikFourUnconditional.A3
import Conjectures.Goldbach.LinnikFourUnconditional.A0

/-
Derived from goldbach-frontier. Copyright 2026 the authors.
Apache License, Version 2.0; see repository LICENSE.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Revision: b9a1090c996159da138958e0939535a836e49d63
Files: lean/Goldbach/Linnik4Assembly.lean; lean/Goldbach/Linnik4AssemblyAuxCentered.lean; lean/Goldbach/Linnik4AssemblyAuxCircle.lean; lean/Goldbach/Linnik4AssemblyAuxClass.lean; lean/Goldbach/Linnik4AssemblyAuxCount.lean; lean/Goldbach/Linnik4AssemblyAuxModel.lean
Modified by cjz97: module regrouping and supported command scopes; local compatibility spellings
-/


section
namespace Goldbach
open Finset MeasureTheory Linnik Linnik4
noncomputable section
namespace Linnik4Assembly
lemma addCount_comm' (a b : ℕ → ℂ) (N n : ℕ) : addCount a b N n = addCount b a N n := by
  unfold addCount
  refine sum_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj ⊢
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj ⊢
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    have h : n - (n - j) = j := by omega
    rw [h, mul_comm]
lemma vMW_eq (κ : ℝ) (X n : ℕ) : vMW κ n = gW κ X n + fW κ X n := by
  unfold vMW gW fW f₂
  ring
lemma pat_split (κ : ℝ) (X N n : ℕ) :
    pat (vMW κ) (vMW κ) N n = pat (gW κ X) (gW κ X) N n + 2 * pat (fW κ X) (gW κ X) N n +
      pat (fW κ X) (fW κ X) N n := by
  have hsplit : addCount (vMW κ) (vMW κ) N n = addCount (gW κ X) (gW κ X) N n +
      addCount (fW κ X) (gW κ X) N n + addCount (gW κ X) (fW κ X) N n +
      addCount (fW κ X) (fW κ X) N n := by
    simp only [addCount, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [vMW_eq κ X, vMW_eq κ X]
    ring
  rw [addCount_comm' (gW κ X) (fW κ X)] at hsplit
  unfold pat
  rw [hsplit]
  simp only [Complex.add_re]
  ring
lemma patCount_add (N : ℕ) (m : Mono) (u v : ℕ → ℝ) :
    patCount N m (fun n => u n + v n) = patCount N m u + patCount N m v := by
  unfold patCount
  simp only [← sum_add_distrib]
lemma patCount_smul (N : ℕ) (m : Mono) (c : ℝ) (u : ℕ → ℝ) :
    patCount N m (fun n => c * u n) = c * patCount N m u := by
  unfold patCount
  simp only [mul_sum]
lemma signedPat_add (D : Design) (N : ℕ) (u v : ℕ → ℝ) :
    signedPat D N (fun n => u n + v n) = signedPat D N u + signedPat D N v := by
  induction D with
  | nil => simp [signedPat]
  | cons mc D ih =>
    simp only [signedPat, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, patCount_add]
    ring
lemma signedPat_smul (D : Design) (N : ℕ) (c : ℝ) (u : ℕ → ℝ) :
    signedPat D N (fun n => c * u n) = c * signedPat D N u := by
  induction D with
  | nil => simp [signedPat]
  | cons mc D ih =>
    simp only [signedPat, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, patCount_smul]
    ring
lemma signedPat_congr (D : Design) (N : ℕ) {u v : ℕ → ℝ} (h : ∀ n, u n = v n) :
    signedPat D N u = signedPat D N v := by
  have : u = v := funext h
  rw [this]
lemma sum_sum_ite_eq_addCount' (a b : ℕ → ℂ) (N s T : ℕ) :
    ∑ m₁ ∈ Icc 1 N, ∑ m₂ ∈ Icc 1 N,
      (if (((m₁ + m₂ + s : ℕ) : ℤ) - (T : ℤ)) = 0 then a m₁ * b m₂ else 0) =
      addCount a b N (T - s) := by
  unfold addCount
  rw [sum_filter]
  refine sum_congr rfl fun m₁ hm₁ => ?_
  have hm₁' := mem_Icc.mp hm₁
  have hinner : ∀ m₂ ∈ Icc 1 N,
      (if (((m₁ + m₂ + s : ℕ) : ℤ) - (T : ℤ)) = 0 then a m₁ * b m₂ else 0) =
        if m₂ = T - s - m₁ then a m₁ * b m₂ else 0 := by
    intro m₂ hm₂
    have hm₂' := mem_Icc.mp hm₂
    have a1 := hm₁'.1
    have a2 := hm₂'.1
    have a3 := hm₂'.2
    by_cases h : m₂ = T - s - m₁
    · have h' : (((m₁ + m₂ + s : ℕ) : ℤ) - (T : ℤ)) = 0 := by push_cast; omega
      rw [if_pos h, if_pos h']
    · have h' : ¬ (((m₁ + m₂ + s : ℕ) : ℤ) - (T : ℤ)) = 0 := by push_cast; omega
      rw [if_neg h, if_neg h']
  rw [sum_congr rfl hinner, sum_ite_eq']
  by_cases hc : m₁ < T - s ∧ T - s - m₁ ≤ N
  · rw [if_pos hc, if_pos (mem_Icc.mpr ⟨by omega, by omega⟩)]
  · rw [if_neg hc, if_neg (fun h => hc ⟨by have := mem_Icc.mp h; omega, (mem_Icc.mp h).2⟩)]
lemma integral_sq_e' (a : ℕ → ℂ) (N s T : ℕ) :
    ∫ α, expSum a N α ^ 2 * e ((s : ℝ) * α) * e (-(T : ℝ) * α) ∂haar =
      addCount a a N (T - s) := by
  have hpt : ∀ α : ℝ, expSum a N α ^ 2 * e ((s : ℝ) * α) * e (-(T : ℝ) * α) =
      ∑ m₁ ∈ Icc 1 N, ∑ m₂ ∈ Icc 1 N, (a m₁ * a m₂) *
        e (((((m₁ + m₂ + s : ℕ) : ℤ) - (T : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [LinnikAssembly.expSum_sq, mul_assoc, sum_mul]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun m₂ _ => ?_
    rw [mul_assoc, ← Fourier.e_add, ← Fourier.e_add]
    congr 2
    push_cast
    ring
  simp only [hpt]
  rw [LinnikAssembly.integral_sum_sum_e, sum_sum_ite_eq_addCount']
lemma pow_sum_two_pow (s : Finset ℕ) (k : ℕ) (α : ℝ) :
    (∑ ν ∈ s, e ((2 : ℝ) ^ ν * α)) ^ k = ∑ p : Fin k → s, e ((powS p : ℝ) * α) := by
  rw [← Finset.sum_coe_sort s, Finset.sum_pow', Fintype.piFinset_univ]
  refine sum_congr rfl fun p _ => ?_
  rw [← LinnikAssembly.e_sum]
  congr 1
  unfold powS
  push_cast
  rw [sum_mul]
lemma conj_sum_two_pow (s : Finset ℕ) (α : ℝ) :
    starRingEnd ℂ (∑ ν ∈ s, e ((2 : ℝ) ^ ν * α)) = ∑ ν ∈ s, e ((2 : ℝ) ^ ν * (-α)) := by
  rw [map_sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [Fourier.conj_e]
  congr 1
  ring
lemma prod_four_sums {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (f₁ : ι₁ → ℂ) (f₂ : ι₂ → ℂ) (f₃ : ι₃ → ℂ) (f₄ : ι₄ → ℂ) :
    (∑ i, f₁ i) * (∑ j, f₂ j) * (∑ k, f₃ k) * (∑ m, f₄ m) =
      ∑ i, ∑ j, ∑ k, ∑ m, f₁ i * f₂ j * f₃ k * f₄ m := by
  rw [sum_mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum (s := (univ : Finset ι₃)), sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
lemma four_sums (l : ℕ) (m : Mono) (α : ℝ) :
    Ge l α ^ m.a * Go l α ^ m.b * starRingEnd ℂ (Ge l α) ^ m.c * starRingEnd ℂ (Go l α) ^ m.d =
      ∑ pe : Fin m.a → evens l, ∑ po : Fin m.b → odds l, ∑ qe : Fin m.c → evens l,
        ∑ qo : Fin m.d → odds l,
          e (((powS pe + powS po : ℕ) : ℝ) * α) * e (-((powS qe + powS qo : ℕ) : ℝ) * α) := by
  unfold Ge Go
  rw [conj_sum_two_pow, conj_sum_two_pow, pow_sum_two_pow, pow_sum_two_pow, pow_sum_two_pow,
    pow_sum_two_pow]
  rw [prod_four_sums]
  refine sum_congr rfl fun pe _ => sum_congr rfl fun po _ => sum_congr rfl fun qe _ =>
    sum_congr rfl fun qo _ => ?_
  simp only [← Fourier.e_add]
  congr 1
  push_cast
  ring
lemma integral_sum_finset {ι : Type*} (S : Finset ι) (u : ι → ℝ → ℂ)
    (hu : ∀ i, Continuous (u i)) :
    ∫ α, ∑ i ∈ S, u i α ∂haar = ∑ i ∈ S, ∫ α, u i α ∂haar :=
  integral_finsetSum _ fun i _ => LinnikAssembly.integrable_haar (hu i)
def cpat (N : ℕ) (m : Mono) (a : ℕ → ℂ) : ℂ :=
  ∑ pe : Fin m.a → evens (ell N), ∑ po : Fin m.b → odds (ell N),
    ∑ qe : Fin m.c → evens (ell N), ∑ qo : Fin m.d → odds (ell N),
      addCount a a N (N + powS qe + powS qo - (powS pe + powS po))
lemma re_cpat (N : ℕ) (m : Mono) (a : ℕ → ℂ) : (cpat N m a).re = patCount N m (pat a a N) := by
  unfold cpat patCount pat
  simp only [Complex.re_sum]
lemma integral_mono (a : ℕ → ℂ) (N : ℕ) (m : Mono) :
    ∫ α, expSum a N α ^ 2 * (Ge (ell N) α ^ m.a * Go (ell N) α ^ m.b *
      starRingEnd ℂ (Ge (ell N) α) ^ m.c * starRingEnd ℂ (Go (ell N) α) ^ m.d) *
        e (-(N : ℝ) * α) ∂haar = cpat N m a := by
  have hpt : ∀ α : ℝ, expSum a N α ^ 2 * (Ge (ell N) α ^ m.a * Go (ell N) α ^ m.b *
      starRingEnd ℂ (Ge (ell N) α) ^ m.c * starRingEnd ℂ (Go (ell N) α) ^ m.d) *
        e (-(N : ℝ) * α) =
      ∑ pe : Fin m.a → evens (ell N), ∑ po : Fin m.b → odds (ell N),
        ∑ qe : Fin m.c → evens (ell N), ∑ qo : Fin m.d → odds (ell N),
          expSum a N α ^ 2 * e (((powS pe + powS po : ℕ) : ℝ) * α) *
            e (-((N + powS qe + powS qo : ℕ) : ℝ) * α) := by
    intro α
    rw [four_sums, mul_sum, sum_mul]
    refine sum_congr rfl fun pe _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun po _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun qe _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun qo _ => ?_
    have h : e (-((N + powS qe + powS qo : ℕ) : ℝ) * α) =
        e (-((powS qe + powS qo : ℕ) : ℝ) * α) * e (-(N : ℝ) * α) := by
      rw [← Fourier.e_add]
      congr 1
      push_cast
      ring
    rw [h]
    ring
  have hc : ∀ (s T : ℕ), Continuous fun α : ℝ =>
      expSum a N α ^ 2 * e ((s : ℝ) * α) * e (-(T : ℝ) * α) := fun s T =>
    (((LinnikAssembly.continuous_expSum a N).pow 2).mul
      (LinnikAssembly.continuous_e_mul _)).mul (LinnikAssembly.continuous_e_mul _)
  simp only [hpt]
  unfold cpat
  rw [integral_sum_finset _ _ (fun pe => continuous_finsetSum _ fun po _ =>
    continuous_finsetSum _ fun qe _ => continuous_finsetSum _ fun qo _ => hc _ _)]
  refine sum_congr rfl fun pe _ => ?_
  rw [integral_sum_finset _ _ (fun po => continuous_finsetSum _ fun qe _ =>
    continuous_finsetSum _ fun qo _ => hc _ _)]
  refine sum_congr rfl fun po _ => ?_
  rw [integral_sum_finset _ _ (fun qe => continuous_finsetSum _ fun qo _ => hc _ _)]
  refine sum_congr rfl fun qe _ => ?_
  rw [integral_sum_finset _ _ (fun qo => hc _ _)]
  refine sum_congr rfl fun qo _ => ?_
  exact integral_sq_e' a N _ _
lemma continuous_Ge (l : ℕ) : Continuous (Ge l) := by
  unfold Ge
  exact continuous_finsetSum _ fun ν _ => LinnikAssembly.continuous_e_mul _
lemma continuous_Go (l : ℕ) : Continuous (Go l) := by
  unfold Go
  exact continuous_finsetSum _ fun ν _ => LinnikAssembly.continuous_e_mul _
lemma continuous_uv (l : ℕ) : Continuous (uv l) := by
  unfold uv
  exact ((continuous_Ge l).div_const _).prodMk ((continuous_Go l).div_const _)
lemma continuous_eval (m : Mono) : Continuous (m.eval) := by
  unfold Mono.eval
  fun_prop
lemma continuous_symbol (D : Design) : Continuous (symbol D) := by
  unfold symbol
  exact continuous_list_sum _ fun mc _ => continuous_const.mul (continuous_eval mc.1)
lemma pow_mul_eval {l : ℕ} (hl : 0 < l) (m : Mono) (hm : m.deg ≤ 4) (α : ℝ) :
    ((l : ℂ)) ^ 4 * m.eval (uv l α) = ((l : ℂ)) ^ (4 - m.deg) *
      (Ge l α ^ m.a * Go l α ^ m.b * starRingEnd ℂ (Ge l α) ^ m.c *
        starRingEnd ℂ (Go l α) ^ m.d) := by
  have hl' : ((l : ℂ)) ≠ 0 := by exact_mod_cast hl.ne'
  have h4 : (4 : ℕ) = (4 - m.deg) + m.a + m.b + m.c + m.d := by unfold Mono.deg at hm ⊢; omega
  unfold Mono.eval uv
  simp only [map_div₀, Complex.conj_natCast]
  rw [show ((l : ℂ)) ^ 4 = ((l : ℂ)) ^ ((4 - m.deg) + m.a + m.b + m.c + m.d) by rw [← h4]]
  simp only [pow_add, div_pow]
  field_simp
lemma centered_list (κ : ℝ) (X : ℕ) (hl : 0 < ell (Y X)) (D : Design)
    (hD : ∀ mc ∈ D, mc.1.deg ≤ 4) :
    ((ell (Y X) : ℕ) : ℂ) ^ 4 * ∫ α, FW κ X α ^ 2 * symbol D (uv (ell (Y X)) α) *
        e (-((Y X : ℕ) : ℝ) * α) ∂haar =
      (D.map fun mc => (mc.2 : ℂ) * ((ell (Y X) : ℕ) : ℂ) ^ (4 - mc.1.deg) *
        cpat (Y X) mc.1 (fW κ X)).sum := by
  have hcF : Continuous (FW κ X) := LinnikAssembly.continuous_expSum _ _
  have hcu := continuous_uv (ell (Y X))
  induction D with
  | nil => simp [symbol]
  | cons mc D ih =>
    have hD' : ∀ mc ∈ D, mc.1.deg ≤ 4 := fun mc' h => hD mc' (List.mem_cons_of_mem _ h)
    have hmc : mc.1.deg ≤ 4 := hD mc List.mem_cons_self
    have hsym : ∀ p, symbol (mc :: D) p = (mc.2 : ℂ) * mc.1.eval p + symbol D p := by
      intro p
      simp [symbol]
    have hsplit : ∀ α : ℝ, FW κ X α ^ 2 * symbol (mc :: D) (uv (ell (Y X)) α) *
        e (-((Y X : ℕ) : ℝ) * α) =
        (mc.2 : ℂ) * (FW κ X α ^ 2 * mc.1.eval (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α)) +
        FW κ X α ^ 2 * symbol D (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α) := by
      intro α
      rw [hsym]
      ring
    simp only [hsplit]
    have hi1 : Integrable (fun α => (mc.2 : ℂ) * (FW κ X α ^ 2 * mc.1.eval (uv (ell (Y X)) α) *
        e (-((Y X : ℕ) : ℝ) * α))) haar :=
      LinnikAssembly.integrable_haar (continuous_const.mul (((hcF.pow 2).mul
        ((continuous_eval _).comp hcu)).mul (LinnikAssembly.continuous_e_mul _)))
    have hi2 : Integrable (fun α => FW κ X α ^ 2 * symbol D (uv (ell (Y X)) α) *
        e (-((Y X : ℕ) : ℝ) * α)) haar :=
      LinnikAssembly.integrable_haar (((hcF.pow 2).mul
        ((continuous_symbol _).comp hcu)).mul (LinnikAssembly.continuous_e_mul _))
    rw [integral_add hi1 hi2, mul_add, ih hD', List.map_cons, List.sum_cons]
    congr 1
    have hpt : ∀ α : ℝ, ((ell (Y X) : ℕ) : ℂ) ^ 4 * (FW κ X α ^ 2 *
        mc.1.eval (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α)) =
        ((ell (Y X) : ℕ) : ℂ) ^ (4 - mc.1.deg) * (expSum (fW κ X) (Y X) α ^ 2 *
          (Ge (ell (Y X)) α ^ mc.1.a * Go (ell (Y X)) α ^ mc.1.b *
            starRingEnd ℂ (Ge (ell (Y X)) α) ^ mc.1.c *
              starRingEnd ℂ (Go (ell (Y X)) α) ^ mc.1.d) * e (-((Y X : ℕ) : ℝ) * α)) := by
      intro α
      have h := pow_mul_eval hl mc.1 hmc α
      unfold FW
      calc _ = (((ell (Y X) : ℕ) : ℂ) ^ 4 * mc.1.eval (uv (ell (Y X)) α)) *
            (expSum (fW κ X) (Y X) α ^ 2 * e (-((Y X : ℕ) : ℝ) * α)) := by ring
        _ = _ := by rw [h]; ring
    have hI : ((ell (Y X) : ℕ) : ℂ) ^ 4 * ∫ α, FW κ X α ^ 2 *
        mc.1.eval (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α) ∂haar =
        ((ell (Y X) : ℕ) : ℂ) ^ (4 - mc.1.deg) * cpat (Y X) mc.1 (fW κ X) := by
      rw [← integral_const_mul]
      simp only [hpt]
      rw [integral_const_mul, integral_mono]
    rw [integral_const_mul]
    calc _ = (mc.2 : ℂ) * (((ell (Y X) : ℕ) : ℂ) ^ 4 * ∫ α, FW κ X α ^ 2 *
        mc.1.eval (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α) ∂haar) := by ring
      _ = _ := by rw [hI]; ring
lemma patCount_split (N : ℕ) (m : Mono) (u v w : ℕ → ℝ) :
    patCount N m (fun n => u n + 2 * v n + w n) =
      patCount N m u + 2 * patCount N m v + patCount N m w := by
  unfold patCount
  simp only [sum_add_distrib, mul_sum]
lemma signedPat_split (D : Design) (N : ℕ) (u v w : ℕ → ℝ) :
    signedPat D N (fun n => u n + 2 * v n + w n) =
      signedPat D N u + 2 * signedPat D N v + signedPat D N w := by
  induction D with
  | nil => simp [signedPat]
  | cons mc D ih =>
    simp only [signedPat, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, patCount_split]
    ring
lemma signedPat_re (N : ℕ) (a : ℕ → ℂ) (D : Design) :
    signedPat D N (pat a a N) =
      ((D.map fun mc => (mc.2 : ℂ) * ((ell N : ℕ) : ℂ) ^ (4 - mc.1.deg) *
        cpat N mc.1 a).sum).re := by
  induction D with
  | nil => simp [signedPat]
  | cons mc D ih =>
    simp only [signedPat, List.map_cons, List.sum_cons, Complex.add_re] at ih ⊢
    rw [ih, ← re_cpat]
    congr 1
    rw [show (mc.2 : ℂ) * ((ell N : ℕ) : ℂ) ^ (4 - mc.1.deg) =
      (((mc.2 * ((ell N : ℕ) : ℝ) ^ (4 - mc.1.deg)) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
end Linnik4Assembly
open Linnik4Assembly
theorem lk4_expansion_of : lk4_expansion := by
  intro X κ D hl hD
  show signedPat D (Y X) (pat (vMW κ) (vMW κ) (Y X)) =
    signedPat D (Y X) (pat (gW κ X) (gW κ X) (Y X)) +
      2 * signedPat D (Y X) (pat (fW κ X) (gW κ X) (Y X)) +
      ((ell (Y X) : ℕ) : ℝ) ^ 4 * (centeredIntegral4 κ D X).re
  have hfun : pat (vMW κ) (vMW κ) (Y X) = fun n => pat (gW κ X) (gW κ X) (Y X) n +
      2 * pat (fW κ X) (gW κ X) (Y X) n + pat (fW κ X) (fW κ X) (Y X) n :=
    funext (pat_split κ X (Y X))
  have hff : signedPat D (Y X) (pat (fW κ X) (fW κ X) (Y X)) =
      ((ell (Y X) : ℕ) : ℝ) ^ 4 * (centeredIntegral4 κ D X).re := by
    rw [signedPat_re, ← centered_list κ X hl D hD]
    unfold centeredIntegral4
    rw [show ((ell (Y X) : ℕ) : ℂ) ^ 4 = (((((ell (Y X) : ℕ) : ℝ) ^ 4) : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul]
  rw [hfun, signedPat_split, hff]
end
end Goldbach
end

section
namespace Goldbach
open Finset Filter MeasureTheory Linnik Linnik5 Linnik4
open scoped Classical
noncomputable section
namespace Linnik4Assembly
lemma margin_arith (c s o lg : ℝ) (hc : 6601/10000 < c) (hs : s < 1952/1000) (ho : 27/50 ≤ o)
    (hl : lg < 694/1000) (t : ℕ) :
    1/100 < 2 * c * (certMain t - tailCoef t * (s - retained4)) -
      (majA * ((1 + kap^2) * ((1 - beta4) * lg + (4 - 1) * 2 * c * (s - o))) +
        majB * ((1 - kap^2) * ((4 - 1) * 2 * c * o))) := by
  have key : ∀ (cm tc : ℝ), 241300793487/250000000000 ≤ cm → 0 ≤ tc → tc ≤ 693987/3125000 →
      1/100 < 2 * c * (cm - tc * (s - 964728963181/500000000000)) -
        (389/2500 * ((1 + (1/5 : ℝ)^2) * ((1 - 4999/10000) * lg + (4 - 1) * 2 * c * (s - o))) +
          5703/40000 * ((1 - (1/5 : ℝ)^2) * ((4 - 1) * 2 * c * o))) := by
    intro cm tc hcm htc0 htc
    set B : ℝ := cm - tc * (s - 964728963181/500000000000) -
      3 * (389/2500) * (1 + (1/5 : ℝ)^2) * s +
      3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * o with hB
    have hB₁ : (241300793487/250000000000 : ℝ) -
        693987/3125000 * (1952/1000 - 964728963181/500000000000) -
        3 * (389/2500) * (1 + (1/5 : ℝ)^2) * (1952/1000) +
        3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * (27/50) < B := by
      rw [hB]
      nlinarith only [hs, ho, hcm, htc0, htc, mul_nonneg htc0 (sub_nonneg.mpr hs.le),
        mul_nonneg (sub_nonneg.mpr htc)
          (show (0 : ℝ) ≤ 1952/1000 - 964728963181/500000000000 by norm_num)]
    have hB₀ : (5/100 : ℝ) < (241300793487/250000000000 : ℝ) -
        693987/3125000 * (1952/1000 - 964728963181/500000000000) -
        3 * (389/2500) * (1 + (1/5 : ℝ)^2) * (1952/1000) +
        3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * (27/50) := by
      norm_num
    have hBpos : (5/100 : ℝ) < B := hB₀.trans hB₁
    have hprod : (6601/10000 : ℝ) * B < c * B :=
      mul_lt_mul_of_pos_right hc (by linarith)
    have hexp : 2 * c * (cm - tc * (s - 964728963181/500000000000)) -
        (389/2500 * ((1 + (1/5 : ℝ)^2) * ((1 - 4999/10000) * lg + (4 - 1) * 2 * c * (s - o))) +
          5703/40000 * ((1 - (1/5 : ℝ)^2) * ((4 - 1) * 2 * c * o))) =
        2 * (c * B) - 389/2500 * (1 + (1/5 : ℝ)^2) * (1 - 4999/10000) * lg := by
      rw [hB]; ring
    rw [hexp]
    nlinarith only [hprod, hB₁, hl]
  unfold certMain tailCoef retained4 majA majB kap beta4
  split_ifs with h0
  · exact key _ _ le_rfl (by norm_num) (by norm_num)
  · exact key _ _ (by norm_num) (by norm_num) le_rfl
lemma selbergCs_eq : selbergCs = 4 := by
  unfold selbergCs selbergC₁
  norm_num
lemma margin4_gt (htwin : lk_twin) (hsum : lk_order_sum) (hodd : lk4_sigma_odd) (t : ℕ) :
    1/100 < margin4 t := by
  have h := margin_arith C₂ sigma sigmaOdd (Real.log 2) htwin.2.1 hsum.2 hodd htwin.2.2.2 t
  unfold margin4 mainFloor4 pairCost4 sameConstant mixConstant
  rw [selbergCs_eq]
  exact h
lemma norm_Ge_le (l : ℕ) (α : ℝ) : ‖Ge l α‖ ≤ l := by
  unfold Ge
  calc ‖∑ ν ∈ evens l, e ((2 : ℝ) ^ ν * α)‖ ≤ ∑ ν ∈ evens l, ‖e ((2 : ℝ) ^ ν * α)‖ :=
        norm_sum_le _ _
    _ = ((evens l).card : ℝ) := by simp [Exc.norm_e]
    _ ≤ l := by
        have : (evens l).card ≤ (Icc 1 l).card := card_filter_le _ _
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast this
lemma norm_Go_le (l : ℕ) (α : ℝ) : ‖Go l α‖ ≤ l := by
  unfold Go
  calc ‖∑ ν ∈ odds l, e ((2 : ℝ) ^ ν * α)‖ ≤ ∑ ν ∈ odds l, ‖e ((2 : ℝ) ^ ν * α)‖ :=
        norm_sum_le _ _
    _ = ((odds l).card : ℝ) := by simp [Exc.norm_e]
    _ ≤ l := by
        have : (odds l).card ≤ (Icc 1 l).card := card_filter_le _ _
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast this
lemma norm_div_le_one {z : ℂ} {l : ℕ} (h : ‖z‖ ≤ l) : ‖z / (l : ℂ)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [norm_div, Complex.norm_natCast]
    exact (div_le_one (by exact_mod_cast hl)).mpr h
lemma norm_uv_le (l : ℕ) (α : ℝ) : ‖(uv l α).1‖ ≤ 1 ∧ ‖(uv l α).2‖ ≤ 1 :=
  ⟨norm_div_le_one (norm_Ge_le l α), norm_div_le_one (norm_Go_le l α)⟩
lemma norm_eval_le {m : Mono} {p : ℂ × ℂ} (h1 : ‖p.1‖ ≤ 1) (h2 : ‖p.2‖ ≤ 1) :
    ‖m.eval p‖ ≤ 1 := by
  unfold Mono.eval
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
    Complex.norm_conj, Complex.norm_conj]
  have a := pow_le_one₀ (norm_nonneg _) h1 (n := m.a)
  have b := pow_le_one₀ (norm_nonneg _) h2 (n := m.b)
  have c := pow_le_one₀ (norm_nonneg _) h1 (n := m.c)
  have d := pow_le_one₀ (norm_nonneg _) h2 (n := m.d)
  have a0 := pow_nonneg (norm_nonneg p.1) m.a
  have b0 := pow_nonneg (norm_nonneg p.2) m.b
  have c0 := pow_nonneg (norm_nonneg p.1) m.c
  have d0 := pow_nonneg (norm_nonneg p.2) m.d
  have h := mul_le_mul (mul_le_mul (mul_le_mul a b b0 zero_le_one) c c0 (by norm_num)) d d0
    (by norm_num)
  simpa using h
lemma norm_symbol_le (D : Design) {p : ℂ × ℂ} (h1 : ‖p.1‖ ≤ 1) (h2 : ‖p.2‖ ≤ 1) :
    ‖symbol D p‖ ≤ (D.map fun mc => |mc.2|).sum := by
  induction D with
  | nil => simp [symbol]
  | cons mc D ih =>
    have hs : symbol (mc :: D) p = (mc.2 : ℂ) * mc.1.eval p + symbol D p := by simp [symbol]
    rw [hs, List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |mc.2| * ‖mc.1.eval p‖ ≤ |mc.2| * 1 :=
          mul_le_mul_of_nonneg_left (norm_eval_le h1 h2) (abs_nonneg _)
      _ = |mc.2| := mul_one _
lemma abs_sum_designK4 : (designK4.map fun mc => |mc.2|).sum ≤ 14 := by
  simp only [designK4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [abs_of_pos, abs_of_neg]
lemma abs_sum_designOf (N : ℕ) : ((designOf N).map fun mc => |mc.2|).sum ≤ 14 := by
  unfold designOf
  split_ifs
  · unfold mirror
    rw [List.map_map]
    exact abs_sum_designK4
  · exact abs_sum_designK4
lemma majorant_nonneg (p : ℂ × ℂ) : 0 ≤ majorant p := by
  unfold majorant majA majB
  have h : 2 * |(p.1 * starRingEnd ℂ p.2).re| ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    have h1 : |(p.1 * starRingEnd ℂ p.2).re| ≤ ‖p.1‖ * ‖p.2‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
  have h2 := neg_abs_le (p.1 * starRingEnd ℂ p.2).re
  nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
lemma majorant_swap (p : ℂ × ℂ) : majorant (p.2, p.1) = majorant p := by
  unfold majorant
  simp only
  have : (p.2 * starRingEnd ℂ p.1).re = (p.1 * starRingEnd ℂ p.2).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [this]
  ring
lemma eval_swap (m : Mono) (p : ℂ × ℂ) : m.swap.eval p = m.eval (p.2, p.1) := by
  unfold Mono.swap Mono.eval
  simp only
  ring
lemma symbol_mirror (D : Design) (p : ℂ × ℂ) : symbol (mirror D) p = symbol D (p.2, p.1) := by
  unfold symbol mirror
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun mc _ => ?_
  simp only [Function.comp, eval_swap]
lemma swap_mem_region {F : List HalfSpace} (hswap : ∀ h ∈ F, h.swap ∈ F) {c : ℝ}
    {p : ℂ × ℂ} (hp : p ∈ region2 F c) : (p.2, p.1) ∈ region2 F c := by
  intro h hh
  have := hp h.swap (hswap h hh)
  unfold HalfSpace.swap HalfSpace.eval at this
  unfold HalfSpace.eval
  simp only at this ⊢
  linarith
lemma symbol_le_pointwise {F : List HalfSpace} (hmaj : lk4_majorant F)
    (hswap : ∀ h ∈ F, h.swap ∈ F) (N l : ℕ) (α : ℝ) :
    ‖symbol (designOf N) (uv l α)‖ ≤ majorant (uv l α) +
      14 * (if uv l α ∈ region2 F (1 + dil) then 0 else 1) := by
  have hb := norm_uv_le l α
  have hP := majorant_nonneg (uv l α)
  split_ifs with hreg
  · have hgood : ‖symbol (designOf N) (uv l α)‖ ≤ (1 - slack4) * majorant (uv l α) := by
      unfold designOf
      split_ifs
      · rw [symbol_mirror]
        have := hmaj _ (swap_mem_region hswap hreg)
        rwa [majorant_swap] at this
      · exact hmaj _ hreg
    have hs : (0 : ℝ) ≤ slack4 := by norm_num [slack4]
    nlinarith
  · have := norm_symbol_le (designOf N) hb.1 hb.2
    have := abs_sum_designOf N
    linarith
lemma isClosed_region2 (F : List HalfSpace) (c : ℝ) : IsClosed (region2 F c) :=
  Goldbach.Linnik4.Win.isClosed_region2 F c
lemma measurableSet_bad2 (F : List HalfSpace) (c : ℝ) (N : ℕ) :
    MeasurableSet (bad2 F c N 0) := by
  have h : bad2 F c N 0 = circle ∩ (fun α => uv (ell N) (α + 0)) ⁻¹' (region2 F c)ᶜ :=
    Set.ext fun _ => Iff.rfl
  rw [h]
  refine measurableSet_Ico.inter ?_
  exact ((isClosed_region2 F c).preimage
    ((continuous_uv _).comp (continuous_id.add continuous_const))).measurableSet.compl
lemma centered_le_mass {F : List HalfSpace} (hmaj : lk4_majorant F)
    (hswap : ∀ h ∈ F, h.swap ∈ F) (X : ℕ) :
    |(centeredIntegral4 (kapOf (Y X)) (designOf (Y X)) X).re| ≤
      majA * sameEnergy (kapOf (Y X)) X + majB * mixEnergy (kapOf (Y X)) X +
        14 * mass (bad2 F (1 + dil) (Y X) 0) (FW (kapOf (Y X)) X) := by
  set κ := kapOf (Y X)
  set l := ell (Y X)
  set B := bad2 F (1 + dil) (Y X) 0
  have hmeas : MeasurableSet B := measurableSet_bad2 F (1 + dil) (Y X)
  have hcF : Continuous (FW κ X) := LinnikAssembly.continuous_expSum _ _
  have hcu := continuous_uv l
  have hcs : Continuous fun α => symbol (designOf (Y X)) (uv l α) :=
    (continuous_symbol _).comp hcu
  have hc1 : Continuous fun α => (uv l α).1 := continuous_fst.comp hcu
  have hc2 : Continuous fun α => (uv l α).2 := continuous_snd.comp hcu
  have hint1 : Integrable (fun α => ‖FW κ X α‖ ^ 2 * ‖symbol (designOf (Y X)) (uv l α)‖) haar :=
    LinnikAssembly.integrable_haar_real ((hcF.norm.pow 2).mul hcs.norm)
  have hintS : Integrable (fun α => ‖FW κ X α‖ ^ 2 * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2))
      haar := LinnikAssembly.integrable_haar_real
        ((hcF.norm.pow 2).mul ((hc1.norm.pow 2).add (hc2.norm.pow 2)))
  have hintM : Integrable (fun α => ‖FW κ X α‖ ^ 2 *
      (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re)) haar :=
    LinnikAssembly.integrable_haar_real ((hcF.norm.pow 2).mul (continuous_const.mul
      (Complex.continuous_re.comp (hc1.mul (Complex.continuous_conj.comp hc2)))))
  have hintF : Integrable (fun α => ‖FW κ X α‖ ^ 2) haar :=
    LinnikAssembly.integrable_haar_real (hcF.norm.pow 2)
  have hint2 : Integrable (fun α =>
      majA * (‖FW κ X α‖ ^ 2 * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2)) +
      majB * (‖FW κ X α‖ ^ 2 * (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re)) +
      14 * B.indicator (fun α => ‖FW κ X α‖ ^ 2) α) haar :=
    ((hintS.const_mul majA).add (hintM.const_mul majB)).add
      ((hintF.indicator hmeas).const_mul 14)
  have step1 : |(centeredIntegral4 κ (designOf (Y X)) X).re| ≤
      ∫ α, ‖FW κ X α‖ ^ 2 * ‖symbol (designOf (Y X)) (uv l α)‖ ∂haar := by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold centeredIntegral4
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
    simp only [norm_mul, norm_pow, Exc.norm_e, mul_one]
    rfl
  have step2 : ∫ α, ‖FW κ X α‖ ^ 2 * ‖symbol (designOf (Y X)) (uv l α)‖ ∂haar ≤
      ∫ α, (majA * (‖FW κ X α‖ ^ 2 * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2)) +
        majB * (‖FW κ X α‖ ^ 2 * (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re)) +
        14 * B.indicator (fun α => ‖FW κ X α‖ ^ 2) α) ∂haar := by
    refine integral_mono_ae hint1 hint2 ?_
    have hae : ∀ᵐ α ∂haar, α ∈ circle := by
      unfold haar
      exact ae_restrict_mem measurableSet_Ico
    filter_upwards [hae] with α hα
    have hF0 : 0 ≤ ‖FW κ X α‖ ^ 2 := sq_nonneg _
    have hpt := symbol_le_pointwise hmaj hswap (Y X) l α
    have hmajeq : majorant (uv l α) = majA * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2) +
        majB * (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re) := by
      unfold majorant; ring
    have hind : (if uv l α ∈ region2 F (1 + dil) then (0 : ℝ) else 1) * ‖FW κ X α‖ ^ 2 =
        B.indicator (fun α => ‖FW κ X α‖ ^ 2) α := by
      split_ifs with hreg
      · rw [zero_mul, Set.indicator_of_notMem]
        intro hB
        exact hB.2 (by simpa using hreg)
      · rw [one_mul, Set.indicator_of_mem]
        exact ⟨hα, by simpa using hreg⟩
    show ‖FW κ X α‖ ^ 2 * ‖symbol (designOf (Y X)) (uv l α)‖ ≤ _
    rw [← hind]
    have := mul_le_mul_of_nonneg_left hpt hF0
    rw [hmajeq] at this
    nlinarith
  have step3 : ∫ α, (majA * (‖FW κ X α‖ ^ 2 * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2)) +
        majB * (‖FW κ X α‖ ^ 2 * (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re)) +
        14 * B.indicator (fun α => ‖FW κ X α‖ ^ 2) α) ∂haar =
      majA * sameEnergy κ X + majB * mixEnergy κ X + 14 * mass B (FW κ X) := by
    have hAB : Integrable (fun α =>
        majA * (‖FW κ X α‖ ^ 2 * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2)) +
        majB * (‖FW κ X α‖ ^ 2 * (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re))) haar :=
      (hintS.const_mul majA).add (hintM.const_mul majB)
    have hI : Integrable (fun α => 14 * B.indicator (fun α => ‖FW κ X α‖ ^ 2) α) haar :=
      (hintF.indicator hmeas).const_mul 14
    rw [integral_add hAB hI, integral_add (hintS.const_mul majA)
      (hintM.const_mul majB), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator hmeas]
    rfl
  linarith
end Linnik4Assembly
open Linnik4Assembly
theorem lk4_margin_of (htwin : lk_twin) (hsum : lk_order_sum) (hodd : lk4_sigma_odd) :
    lk4_margin :=
  ⟨margin4_gt htwin hsum hodd 0, margin4_gt htwin hsum hodd 2⟩
theorem lk4_centered_cost_of {F : List HalfSpace} (hmaj : lk4_majorant F)
    (hswap : ∀ h ∈ F, h.swap ∈ F) (hout : lk4_outside_mass F) : lk4_centered_cost := by
  intro H ε hε
  have hη : 0 < ε / 14 := by positivity
  filter_upwards [hout H kap (ε / 14) hη, hout H (-kap) (ε / 14) hη] with X h1 h2
  show |(centeredIntegral4 (kapOf (Y X)) (designOf (Y X)) X).re| ≤
    majA * sameEnergy (kapOf (Y X)) X + majB * mixEnergy (kapOf (Y X)) X + ε * ((Y X : ℕ) : ℝ)
  have hbase := centered_le_mass hmaj hswap X
  have hm : mass (bad2 F (1 + dil) (Y X) 0) (FW (kapOf (Y X)) X) ≤ ε / 14 * x X := by
    unfold kapOf
    split_ifs
    · exact h1
    · exact h2
  have hx : x X ≤ ((Y X : ℕ) : ℝ) := by
    rw [PowerSavingGap.cast_Y X]
    have : 0 ≤ x X := by unfold x; positivity
    linarith
  have : 14 * (ε / 14 * x X) ≤ ε * ((Y X : ℕ) : ℝ) := by nlinarith
  linarith
end
end Goldbach
end

section
namespace Goldbach
open Finset Filter Linnik Linnik4 ModelCount Linnik4Pairs
open scoped Classical
noncomputable section
namespace Linnik4Assembly
def clsI (lo hi x : ℕ) : Finset ℕ := (Ioc lo hi).filter (fun m => m % 3 = x)
lemma dvd_sub_iff_modEq {d m n : ℕ} (hmn : m ≤ n) : d ∣ n - m ↔ m ≡ n [MOD d] :=
  (Nat.modEq_iff_dvd' hmn).symm
theorem class_count_add (lo hi n x d1 d2 : ℕ) (hx3 : x < 3) (hx : x % 3 ≠ 0)
    (hxn : (n + 3 - x) % 3 ≠ 0) (hhi : hi < n) (hlh : lo ≤ hi) (h1 : 0 < d1) (h2 : 0 < d2) :
    |((((clsI lo hi x).filter (fun m => d1 ∣ m ∧ d2 ∣ n - m)).card : ℕ) : ℝ) -
      ((hi : ℝ) - lo) * g3 d1 d2 n| ≤ 1 := by
  unfold g3
  by_cases h3 : 3 ∣ d1 ∨ 3 ∣ d2
  · rw [if_pos h3, mul_zero, sub_zero]
    have hE : (clsI lo hi x).filter (fun m => d1 ∣ m ∧ d2 ∣ n - m) = ∅ := by
      refine filter_eq_empty_iff.mpr fun m hm hdm => ?_
      have hm' := mem_filter.mp hm
      have hmI := mem_Ioc.mp hm'.1
      have hmx := hm'.2
      rcases h3 with h | h
      · have := h.trans hdm.1; omega
      · have := h.trans hdm.2; omega
    rw [hE]; simp
  rw [if_neg h3]
  push Not at h3
  obtain ⟨r, hr3, hrd, hk⟩ := crt3 h3.2 x n
  have hset : (clsI lo hi x).filter (fun m => d1 ∣ m ∧ d2 ∣ n - m) =
      {m ∈ Ioc lo hi | m ≡ 0 [MOD d1] ∧ m ≡ r [MOD 3 * d2]} := by
    ext m
    simp only [clsI, mem_filter, mem_Ioc, Nat.modEq_zero_iff_dvd, hk, mod3_iff hx3]
    constructor
    · rintro ⟨⟨⟨hm1, hm2⟩, hmx⟩, hd1, hd2⟩
      exact ⟨⟨hm1, hm2⟩, hd1, hmx, (dvd_sub_iff_modEq (by omega)).mp hd2⟩
    · rintro ⟨⟨hm1, hm2⟩, hd1, hmx, hd2⟩
      exact ⟨⟨⟨hm1, hm2⟩, hmx⟩, hd1, (dvd_sub_iff_modEq (by omega)).mpr hd2⟩
  rw [hset]
  have hb := card_pair_bound lo hi d1 (3 * d2) r h1 (by omega) hlh
  have hg : Nat.gcd d1 (3 * d2) = Nat.gcd d1 d2 :=
    Nat.Coprime.gcd_mul_left_cancel_right d2 (not_three_coprime h3.1).symm
  have hdiv : Nat.gcd d1 d2 ∣ r ↔ Nat.gcd d1 d2 ∣ n := hrd.dvd_iff (Nat.gcd_dvd_right d1 d2)
  have hgt : gterm d1 (3 * d2) r = gterm d1 d2 n / 3 := by
    unfold gterm
    rw [hg]
    by_cases hgc : Nat.gcd d1 d2 ∣ n
    · rw [if_pos (hdiv.mpr hgc), if_pos hgc]; push_cast; field_simp
    · rw [if_neg (fun h => hgc (hdiv.mp h)), if_neg hgc]; simp
  rw [hgt] at hb
  exact hb
theorem model_model_add (R lo hi n x : ℕ) (hx3 : x < 3) (hx : x % 3 ≠ 0)
    (hxn : (n + 3 - x) % 3 ≠ 0) (hhi : hi < n) (hlh : lo ≤ hi) :
    |∑ m ∈ clsI lo hi x, modelR R m * modelR R (n - m) - ((hi : ℝ) - lo) * (S3 R n / 3)| ≤
      weightTotal R ^ 2 := by
  have hexp : ∑ m ∈ clsI lo hi x, modelR R m * modelR R (n - m) =
      ∑ d1 ∈ Icc 1 R, ∑ d2 ∈ Icc 1 R, modelWeight R d1 * modelWeight R d2 *
        ((((clsI lo hi x).filter (fun m => d1 ∣ m ∧ d2 ∣ n - m)).card : ℕ) : ℝ) := by
    simp only [modelR]
    exact pair_expand _ (Icc 1 R) (fun m => m) (fun m => n - m) (modelWeight R)
  rw [hexp, ← sum_g3]
  have h := quad_error (Icc 1 R) (modelWeight R)
    (fun d1 d2 => ((((clsI lo hi x).filter (fun m => d1 ∣ m ∧ d2 ∣ n - m)).card : ℕ) : ℝ))
    (fun d1 d2 => g3 d1 d2 n) ((hi : ℝ) - lo) 1 (fun d1 hd1 d2 hd2 =>
      class_count_add lo hi n x d1 d2 hx3 hx hxn hhi hlh (mem_Icc.mp hd1).1 (mem_Icc.mp hd2).1)
  rw [one_mul] at h
  exact h
theorem lam_model_add (H : DirichletLZerosOnLine) : ∃ C : ℝ, 0 < C ∧
    ∀ X R lo hi n t : ℕ, 3 ≤ X → 3 * R ≤ X → hi ≤ Y X → lo ≤ hi → hi < n → t < 3 →
      t % 3 ≠ 0 → (n + 3 - t) % 3 ≠ 0 →
      |∑ m ∈ clsI lo hi t, ArithmeticFunction.vonMangoldt m * modelR R (n - m) - ((hi : ℝ) - lo) * (sing R (3 * n) / 2)| ≤
        weightTotal R * (C * Real.sqrt (x X) * L X ^ 2) := by
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  refine ⟨C, hC, fun X R lo hi n t hX hR hhiY hlh hhi hx3 hx hxn => ?_⟩
  have hB : 0 ≤ C * Real.sqrt (x X) * L X ^ 2 := by positivity
  have hexp : ∑ m ∈ clsI lo hi t, ArithmeticFunction.vonMangoldt m * modelR R (n - m) =
      ∑ d ∈ Icc 1 R, modelWeight R d *
        ∑ m ∈ (clsI lo hi t).filter (fun m => d ∣ n - m), ArithmeticFunction.vonMangoldt m := by
    simp only [modelR, sum_filter, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun m _ => by split_ifs <;> ring
  rw [hexp, ← sum_delta3]
  refine weighted_sum_error R _ _ _ _ fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hdR : d ≤ R := (mem_Icc.mp hd).2
  by_cases h3 : 3 ∣ d
  · have hE : (clsI lo hi t).filter (fun m => d ∣ n - m) = ∅ := by
      refine filter_eq_empty_iff.mpr fun m hm hdm => ?_
      have hm' := mem_filter.mp hm
      have hmI := mem_Ioc.mp hm'.1
      have hmx := hm'.2
      have := h3.trans hdm
      omega
    have hδ : delta3 n d = 0 := by
      unfold delta3
      rw [if_neg]
      intro hcop
      have := Nat.Coprime.coprime_dvd_left h3 hcop
      exact absurd (Nat.Coprime.coprime_dvd_right (dvd_mul_right 3 n) this) (by norm_num)
    rw [hE, hδ, sum_empty]; simpa using hB
  obtain ⟨r, hr3, hrd, hk⟩ := crt3 h3 t n
  have hset : (clsI lo hi t).filter (fun m => d ∣ n - m) =
      (Ioc lo hi).filter (fun m => m ≡ r [MOD 3 * d]) := by
    ext m
    simp only [clsI, mem_filter, mem_Ioc, hk, mod3_iff hx3]
    constructor
    · rintro ⟨⟨⟨hm1, hm2⟩, hmx⟩, hdm⟩
      exact ⟨⟨hm1, hm2⟩, hmx, (dvd_sub_iff_modEq (by omega)).mp hdm⟩
    · rintro ⟨⟨hm1, hm2⟩, hmx, hdm⟩
      exact ⟨⟨⟨hm1, hm2⟩, hmx⟩, (dvd_sub_iff_modEq (by omega)).mpr hdm⟩
  rw [hset, ← re_classSum]
  have hp := hprime X (3 * d) r lo hi hX (by omega) (by omega) hlh hhiY
  rw [dens_crt hd0 h3 hx hr3 hrd Iff.rfl] at hp
  have hcc : ((hi - lo : ℕ) : ℂ) * ((delta3 n d : ℝ) : ℂ) =
      (((((hi : ℝ) - lo) * delta3 n d) : ℝ) : ℂ) := by
    push_cast [Nat.cast_sub hlh]; ring
  rw [hcc] at hp
  exact (abs_re_sub_le _ _).trans hp
lemma series_three_mul {n : ℕ} (hn : 0 < n) (he : Even n) :
    series (3 * n) = 4 * C₂ * localMass3 n := by
  unfold series
  rw [if_pos ⟨by omega, he.mul_left 3⟩, localMass_three_mul (by omega)]
  ring
lemma rpow_quarter_mono {R : ℕ} :
    (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) ≤ ((R : ℝ) + 1) ^ (1/4 : ℝ) := by
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have : ((R / 3 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.div_le_self R 3
  linarith
lemma T3_both (twin : lk_twin) : ∃ M : ℝ, 0 < M ∧ ∀ n R : ℕ, 0 < n → Even n →
    |T3 R n - 2 / 3 * series (3 * n)| ≤
        M * ((3 * n).divisors.card : ℝ) / (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) ∧
    |T3 (R / 3) n - 2 / 3 * series (3 * n)| ≤
        M * ((3 * n).divisors.card : ℝ) / (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) := by
  obtain ⟨M, hM, hT⟩ := T3_approx twin
  refine ⟨M, hM, fun n R hn he => ⟨?_, ?_⟩⟩
  · have h := hT n R hn he
    have hu : 0 < (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) := by positivity
    rw [le_div_iff₀ hu]
    calc |T3 R n - 2 / 3 * series (3 * n)| * (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)
        ≤ |T3 R n - 2 / 3 * series (3 * n)| * ((R : ℝ) + 1) ^ (1/4 : ℝ) :=
          mul_le_mul_of_nonneg_left rpow_quarter_mono (abs_nonneg _)
      _ ≤ _ := h
  · have h := hT n (R / 3) hn he
    have hu : 0 < (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) := by positivity
    rw [le_div_iff₀ hu]
    exact h
lemma S3_sub_le {τ : ℝ} {R n : ℕ} (hn : 0 < n) (he : Even n)
    (h1 : |T3 R n - 2 / 3 * series (3 * n)| ≤ τ) (h2 : |T3 (R / 3) n - 2 / 3 * series (3 * n)| ≤ τ) :
    |S3 R n / 3 - 2 * C₂ * localMass3 n| ≤ τ := by
  rw [S3_eq]
  have hs := series_three_mul hn he
  have e : (T3 R n + 5 / 4 * T3 (R / 3) n) / 3 - 2 * C₂ * localMass3 n =
      (T3 R n - 2 / 3 * series (3 * n)) / 3 + 5 / 12 * (T3 (R / 3) n - 2 / 3 * series (3 * n)) := by
    rw [hs]; ring
  rw [e]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> nlinarith
lemma sing_sub_S3_le {τ : ℝ} {R n : ℕ}
    (h1 : |T3 R n - 2 / 3 * series (3 * n)| ≤ τ) (h2 : |T3 (R / 3) n - 2 / 3 * series (3 * n)| ≤ τ) :
    |sing R (3 * n) / 2 - S3 R n / 3| ≤ τ := by
  rw [S3_eq, sing_three]
  have e : (T3 R n + T3 (R / 3) n / 2) / 2 - (T3 R n + 5 / 4 * T3 (R / 3) n) / 3 =
      ((T3 R n - 2 / 3 * series (3 * n)) - (T3 (R / 3) n - 2 / 3 * series (3 * n))) / 6 := by
    ring
  rw [e]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> nlinarith
lemma divisor_small' (M : ℝ) {η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ c : ℕ, 0 < c → c ≤ 2 * Y X →
      M * ((3 * c).divisors.card : ℝ) ≤ η * ((((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)) := by
  obtain ⟨A, hA, hdiv⟩ := card_divisors_pow_le 24
  let B : ℝ := 729 * 12 * A * (M / η) ^ 24
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B] with X hX hXB
  intro c hc hcY
  have hx1 := PowerSavingShell.one_le_x hX
  set d : ℝ := ((3 * c).divisors.card : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set u3 := (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)
  have hu30 : 0 ≤ u3 := Real.rpow_nonneg (by positivity) _
  have hu4 : x X ^ beta4 / 3 ≤ u3 ^ 4 := by
    rw [quarter_pow (by positivity)]
    have h3 : (Q₂ X : ℝ) ≤ 3 * ((Q₂ X / 3 : ℕ) : ℝ) + 2 := by
      have : Q₂ X ≤ 3 * (Q₂ X / 3) + 2 := by omega
      exact_mod_cast this
    have := lt_Q₂_add_one X
    linarith
  have hd24 : d ^ 24 ≤ 12 * A * x X := by
    have h := hdiv (3 * c) (by omega)
    have hc' : ((3 * c : ℕ) : ℝ) ≤ 12 * x X := by
      have : 3 * c ≤ 12 * X := by unfold Y at hcY; omega
      have h' : ((3 * c : ℕ) : ℝ) ≤ ((12 * X : ℕ) : ℝ) := by exact_mod_cast this
      simpa [x] using h'
    nlinarith
  have hx6 : x X ^ 2 ≤ (x X ^ beta4) ^ 6 := by
    rw [← Real.rpow_natCast (x X ^ beta4), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (x X)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [beta4])
  have hxB : B ≤ x X := hXB
  have h6 : (M * d) ^ 24 ≤ (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 := by
    have hη24 : 0 < η ^ 24 := by positivity
    have e1 : (M * d) ^ 24 = M ^ 24 * d ^ 24 := by ring
    have e2 : (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 = η ^ 24 * (x X ^ beta4) ^ 6 / 729 := by ring
    rw [e1, e2]
    have hMη : M ^ 24 = η ^ 24 * (M / η) ^ 24 := by field_simp
    have hB' : 729 * 12 * A * (M / η) ^ 24 ≤ x X := hxB
    have hx0 : 0 ≤ x X := by linarith
    calc M ^ 24 * d ^ 24 ≤ M ^ 24 * (12 * A * x X) := by gcongr
      _ = η ^ 24 * (12 * A * (M / η) ^ 24 * x X) := by rw [hMη]; ring
      _ ≤ η ^ 24 * (x X * x X / 729) := by
        apply mul_le_mul_of_nonneg_left _ hη24.le
        nlinarith
      _ ≤ η ^ 24 * (x X ^ beta4) ^ 6 / 729 := by
        have : x X * x X = x X ^ 2 := by ring
        rw [this, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hη24.le
        linarith
  have h4 : (M * d) ^ 4 ≤ (η * u3) ^ 4 := by
    have hpos : 0 ≤ η ^ 4 * (x X ^ beta4 / 3) := by positivity
    have h' : (M * d) ^ 4 ≤ η ^ 4 * (x X ^ beta4 / 3) := by
      have h6' : ((M * d) ^ 4) ^ 6 ≤ (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 := by
        rw [← pow_mul]; exact h6
      exact (pow_le_pow_iff_left₀ (pow_nonneg (by positivity) 4) hpos
        (by norm_num : (6 : ℕ) ≠ 0)).mp h6'
    calc (M * d) ^ 4 ≤ η ^ 4 * (x X ^ beta4 / 3) := h'
      _ ≤ η ^ 4 * u3 ^ 4 := by gcongr
      _ = (η * u3) ^ 4 := by ring
  exact le_of_pow4_le (by positivity) (by positivity) h4
lemma tau_small (twin : lk_twin) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ 2 * Y X → Even n →
      |T3 (Q₂ X) n - 2 / 3 * series (3 * n)| ≤ η ∧
      |T3 (Q₂ X / 3) n - 2 / 3 * series (3 * n)| ≤ η := by
  obtain ⟨M, hM, hT⟩ := T3_both twin
  filter_upwards [divisor_small' M hM hη] with X hX
  intro n hn hn2 he
  have hu : 0 < (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) := by positivity
  have hd := hX n hn hn2
  have hτ : M * ((3 * n).divisors.card : ℝ) / (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) ≤ η := by
    rw [div_le_iff₀ hu]; exact hd
  obtain ⟨h1, h2⟩ := hT n (Q₂ X) hn he
  exact ⟨h1.trans hτ, h2.trans hτ⟩
end Linnik4Assembly
end
end Goldbach
end

section
namespace Goldbach
open Finset Linnik Linnik4
noncomputable section
namespace Linnik4Assembly
lemma sum_cons_fun {β M : Type*} [Fintype β] [AddCommMonoid M] (k : ℕ)
    (H : (Fin (k + 1) → β) → M) :
    ∑ p, H p = ∑ x, ∑ p : Fin k → β, H (Fin.cons x p) := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => β).sum_comp, Fintype.sum_prod_type]
  rfl
lemma sum_fin_zero_fun {β M : Type*} [Fintype β] [AddCommMonoid M] (H : (Fin 0 → β) → M) :
    ∑ p, H p = H Fin.elim0 := by
  rw [Fintype.sum_unique]
  congr 1
lemma powS_cons {k : ℕ} {s : Finset ℕ} (x : s) (p : Fin k → s) :
    powS (Fin.cons x p : Fin (k + 1) → s) = 2 ^ (x : ℕ) + powS p := by
  unfold powS
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
lemma powS_zero {s : Finset ℕ} (p : Fin 0 → s) : powS p = 0 := by
  simp [powS]
def Q4 (F : ℕ → ℝ) (s₁ s₂ s₃ s₄ : Finset ℕ) : ℝ :=
  ∑ a : s₁, ∑ b : s₂, ∑ c : s₃, ∑ d : s₄,
    F (2 ^ (a : ℕ) + (2 ^ (b : ℕ) + (2 ^ (c : ℕ) + 2 ^ (d : ℕ))))
lemma tuple_sum_eq_Q4 (F : ℕ → ℝ) (s₁ s₂ : Finset ℕ) (j : ℕ) :
    (j = 0 → ∑ pe : Fin 0 → s₁, ∑ po : Fin 4 → s₂, F (powS pe + powS po) = Q4 F s₂ s₂ s₂ s₂) ∧
    (j = 1 → ∑ pe : Fin 1 → s₁, ∑ po : Fin 3 → s₂, F (powS pe + powS po) = Q4 F s₁ s₂ s₂ s₂) ∧
    (j = 2 → ∑ pe : Fin 2 → s₁, ∑ po : Fin 2 → s₂, F (powS pe + powS po) = Q4 F s₁ s₁ s₂ s₂) ∧
    (j = 3 → ∑ pe : Fin 3 → s₁, ∑ po : Fin 1 → s₂, F (powS pe + powS po) = Q4 F s₁ s₁ s₁ s₂) ∧
    (j = 4 → ∑ pe : Fin 4 → s₁, ∑ po : Fin 0 → s₂, F (powS pe + powS po) = Q4 F s₁ s₁ s₁ s₁) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
  · simp only [sum_cons_fun, sum_fin_zero_fun, powS_cons, powS_zero, add_zero, zero_add, add_assoc]
    rfl
lemma sum_sub_EO (l : ℕ) (f : ℕ → ℝ) :
    ∑ a : Icc 1 l, f a = ∑ a : evens l, f a + ∑ a : odds l, f a := by
  rw [Finset.sum_coe_sort (Icc 1 l) f, Finset.sum_coe_sort (evens l) f,
    Finset.sum_coe_sort (odds l) f]
  unfold evens odds
  have h := Finset.sum_filter_add_sum_filter_not (Icc 1 l) (fun ν => Even ν) f
  simp only [Nat.not_even_iff_odd] at h
  exact h.symm
lemma Q4_split1 (F : ℕ → ℝ) (l : ℕ) (s₂ s₃ s₄ : Finset ℕ) :
    Q4 F (Icc 1 l) s₂ s₃ s₄ = Q4 F (evens l) s₂ s₃ s₄ + Q4 F (odds l) s₂ s₃ s₄ :=
  sum_sub_EO l (fun x => ∑ b : s₂, ∑ c : s₃, ∑ d : s₄,
    F (2 ^ x + (2 ^ (b : ℕ) + (2 ^ (c : ℕ) + 2 ^ (d : ℕ)))))
lemma Q4_split2 (F : ℕ → ℝ) (l : ℕ) (s₁ s₃ s₄ : Finset ℕ) :
    Q4 F s₁ (Icc 1 l) s₃ s₄ = Q4 F s₁ (evens l) s₃ s₄ + Q4 F s₁ (odds l) s₃ s₄ := by
  unfold Q4
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  exact sum_sub_EO l (fun x => ∑ c : s₃, ∑ d : s₄,
    F (2 ^ (a : ℕ) + (2 ^ x + (2 ^ (c : ℕ) + 2 ^ (d : ℕ)))))
lemma Q4_split3 (F : ℕ → ℝ) (l : ℕ) (s₁ s₂ s₄ : Finset ℕ) :
    Q4 F s₁ s₂ (Icc 1 l) s₄ = Q4 F s₁ s₂ (evens l) s₄ + Q4 F s₁ s₂ (odds l) s₄ := by
  unfold Q4
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  exact sum_sub_EO l (fun x => ∑ d : s₄,
    F (2 ^ (a : ℕ) + (2 ^ (b : ℕ) + (2 ^ x + 2 ^ (d : ℕ)))))
lemma Q4_split4 (F : ℕ → ℝ) (l : ℕ) (s₁ s₂ s₃ : Finset ℕ) :
    Q4 F s₁ s₂ s₃ (Icc 1 l) = Q4 F s₁ s₂ s₃ (evens l) + Q4 F s₁ s₂ s₃ (odds l) := by
  unfold Q4
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  exact sum_sub_EO l (fun x => F (2 ^ (a : ℕ) + (2 ^ (b : ℕ) + (2 ^ (c : ℕ) + 2 ^ x))))
lemma Q4_swap12 (F : ℕ → ℝ) (s₁ s₂ s₃ s₄ : Finset ℕ) :
    Q4 F s₁ s₂ s₃ s₄ = Q4 F s₂ s₁ s₃ s₄ := by
  unfold Q4
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  congr 1
  ring
lemma Q4_swap23 (F : ℕ → ℝ) (s₁ s₂ s₃ s₄ : Finset ℕ) :
    Q4 F s₁ s₂ s₃ s₄ = Q4 F s₁ s₃ s₂ s₄ := by
  unfold Q4
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  congr 1
  ring
lemma Q4_swap34 (F : ℕ → ℝ) (s₁ s₂ s₃ s₄ : Finset ℕ) :
    Q4 F s₁ s₂ s₃ s₄ = Q4 F s₁ s₂ s₄ s₃ := by
  unfold Q4
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  congr 1
  ring
lemma Q4_expand (F : ℕ → ℝ) (l : ℕ) :
    Q4 F (Icc 1 l) (Icc 1 l) (Icc 1 l) (Icc 1 l) =
      Q4 F (odds l) (odds l) (odds l) (odds l) +
      4 * Q4 F (evens l) (odds l) (odds l) (odds l) +
      6 * Q4 F (evens l) (evens l) (odds l) (odds l) +
      4 * Q4 F (evens l) (evens l) (evens l) (odds l) +
      Q4 F (evens l) (evens l) (evens l) (evens l) := by
  set E := evens l
  set O := odds l
  rw [Q4_split1, Q4_split2, Q4_split2, Q4_split3, Q4_split3, Q4_split3, Q4_split3,
    Q4_split4, Q4_split4, Q4_split4, Q4_split4, Q4_split4, Q4_split4, Q4_split4, Q4_split4]
  have h1 := Q4_swap34 F E E O E
  have h2 := Q4_swap34 F E O O E
  have h3 := Q4_swap34 F O O O E
  have h4 := Q4_swap34 F O E O E
  have h5 := Q4_swap23 F E O E E
  have h6 := Q4_swap23 F E O E O
  have h7 := Q4_swap23 F O O E O
  have h8 := Q4_swap23 F O O E E
  have h9 := Q4_swap12 F O E E E
  have h10 := Q4_swap12 F O E E O
  have h11 := Q4_swap12 F O E O O
  have h12 := Q4_swap12 F O E O E
  linarith
def finIcc (l : ℕ) : Fin l ≃ (Icc 1 l : Finset ℕ) where
  toFun x := ⟨x.val + 1, by simp only [mem_Icc]; omega⟩
  invFun a := ⟨a.val - 1, by have := (mem_Icc.mp a.2); omega⟩
  left_inv x := by ext; simp
  right_inv a := by ext; have := (mem_Icc.mp a.2); simp only; omega
lemma tuples_eq_Q4 (F : ℕ → ℝ) (l : ℕ) :
    ∑ t : Fin 4 → Fin l, F (powSum t) = Q4 F (Icc 1 l) (Icc 1 l) (Icc 1 l) (Icc 1 l) := by
  have h : ∑ t : Fin 4 → Fin l, F (powSum t) =
      ∑ p : Fin 4 → (Icc 1 l : Finset ℕ), F (powS p) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 4)) (finIcc l)) _ _
      (fun t => ?_)
    congr 1
  rw [h]
  have h2 := (tuple_sum_eq_Q4 F (Icc 1 l) (Icc 1 l) 4).2.2.2.2 rfl
  rw [← h2]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_fin_zero_fun, powS_zero, add_zero]
lemma wt_le {κ : ℝ} (hκ : |κ| ≤ 1 / 5) (n : ℕ) : 0 ≤ wt κ n ∧ wt κ n ≤ 6 / 5 := by
  have h := abs_le.mp hκ
  unfold wt
  split_ifs <;> constructor <;> linarith
lemma pat_vMW_eq (κ : ℝ) (N n : ℕ) :
    pat (vMW κ) (vMW κ) N n = ∑ m ∈ (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N),
      wt κ m * wt κ (n - m) * (ArithmeticFunction.vonMangoldt m *
        ArithmeticFunction.vonMangoldt (n - m)) := by
  unfold pat addCount
  rw [Complex.re_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold vMW vM
  rw [show (wt κ m : ℂ) * ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      ((wt κ (n - m) : ℂ) * ((ArithmeticFunction.vonMangoldt (n - m) : ℝ) : ℂ)) =
      ((wt κ m * wt κ (n - m) * (ArithmeticFunction.vonMangoldt m *
        ArithmeticFunction.vonMangoldt (n - m)) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]
lemma pat_vMW_nonneg {κ : ℝ} (hκ : |κ| ≤ 1 / 5) (N n : ℕ) : 0 ≤ pat (vMW κ) (vMW κ) N n := by
  rw [pat_vMW_eq]
  refine sum_nonneg fun m _ => ?_
  exact mul_nonneg (mul_nonneg (wt_le hκ m).1 (wt_le hκ _).1)
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
lemma pat_vMW_le {κ : ℝ} (hκ : |κ| ≤ 1 / 5) {N n : ℕ} (hn : n ≤ N) :
    pat (vMW κ) (vMW κ) N n ≤ 36 / 25 * goldbachR n := by
  rw [pat_vMW_eq]
  have hset : (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N) = Icc 1 (n - 1) := by
    ext m
    simp only [mem_filter, mem_Icc]
    omega
  rw [hset]
  unfold goldbachR
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  have h1 := wt_le hκ m
  have h2 := wt_le hκ (n - m)
  have hΛ := mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := m))
    (ArithmeticFunction.vonMangoldt_nonneg (n := n - m))
  have hw : wt κ m * wt κ (n - m) ≤ 36 / 25 := by nlinarith
  exact mul_le_mul_of_nonneg_right hw hΛ
lemma patCount_nonneg {N : ℕ} {m : Mono} {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) :
    0 ≤ patCount N m v := by
  unfold patCount
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hv _
lemma patCount_sub (N a b : ℕ) (v : ℕ → ℝ) :
    patCount N ⟨a, b, 0, 0⟩ v = ∑ pe : Fin a → evens (ell N), ∑ po : Fin b → odds (ell N),
      v (N - (powS pe + powS po)) := by
  unfold patCount
  dsimp only
  refine sum_congr rfl fun pe _ => sum_congr rfl fun po _ => ?_
  rw [sum_fin_zero_fun, sum_fin_zero_fun, powS_zero, powS_zero, add_zero, add_zero]
lemma positive_le {N : ℕ} {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (h₀ : c₀ ≤ 1) (h₁ : c₁ ≤ 4) (h₂ : c₂ ≤ 6) (h₃ : c₃ ≤ 4) (h₄ : c₄ ≤ 1) :
    c₀ * patCount N ⟨0, 4, 0, 0⟩ v + c₁ * patCount N ⟨1, 3, 0, 0⟩ v +
      c₂ * patCount N ⟨2, 2, 0, 0⟩ v + c₃ * patCount N ⟨3, 1, 0, 0⟩ v +
      c₄ * patCount N ⟨4, 0, 0, 0⟩ v ≤ ∑ t : Fin 4 → Fin (ell N), v (N - powSum t) := by
  set F : ℕ → ℝ := fun s => v (N - s) with hF
  have hF0 : ∀ s, 0 ≤ F s := fun s => hv _
  have hQ0 : ∀ s₁ s₂ s₃ s₄, 0 ≤ Q4 F s₁ s₂ s₃ s₄ := fun _ _ _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hF0 _
  have e := tuple_sum_eq_Q4 F (evens (ell N)) (odds (ell N))
  have p0 : patCount N ⟨0, 4, 0, 0⟩ v = Q4 F (odds (ell N)) (odds (ell N)) (odds (ell N))
      (odds (ell N)) := by rw [patCount_sub, ← (e 0).1 rfl]
  have p1 : patCount N ⟨1, 3, 0, 0⟩ v = Q4 F (evens (ell N)) (odds (ell N)) (odds (ell N))
      (odds (ell N)) := by rw [patCount_sub, ← (e 1).2.1 rfl]
  have p2 : patCount N ⟨2, 2, 0, 0⟩ v = Q4 F (evens (ell N)) (evens (ell N)) (odds (ell N))
      (odds (ell N)) := by rw [patCount_sub, ← (e 2).2.2.1 rfl]
  have p3 : patCount N ⟨3, 1, 0, 0⟩ v = Q4 F (evens (ell N)) (evens (ell N)) (evens (ell N))
      (odds (ell N)) := by rw [patCount_sub, ← (e 3).2.2.2.1 rfl]
  have p4 : patCount N ⟨4, 0, 0, 0⟩ v = Q4 F (evens (ell N)) (evens (ell N)) (evens (ell N))
      (evens (ell N)) := by rw [patCount_sub, ← (e 4).2.2.2.2 rfl]
  have htot : ∑ t : Fin 4 → Fin (ell N), v (N - powSum t) =
      Q4 F (Icc 1 (ell N)) (Icc 1 (ell N)) (Icc 1 (ell N)) (Icc 1 (ell N)) :=
    tuples_eq_Q4 F (ell N)
  rw [p0, p1, p2, p3, p4, htot, Q4_expand]
  have a0 := hQ0 (odds (ell N)) (odds (ell N)) (odds (ell N)) (odds (ell N))
  have a1 := hQ0 (evens (ell N)) (odds (ell N)) (odds (ell N)) (odds (ell N))
  have a2 := hQ0 (evens (ell N)) (evens (ell N)) (odds (ell N)) (odds (ell N))
  have a3 := hQ0 (evens (ell N)) (evens (ell N)) (evens (ell N)) (odds (ell N))
  have a4 := hQ0 (evens (ell N)) (evens (ell N)) (evens (ell N)) (evens (ell N))
  nlinarith [mul_le_mul_of_nonneg_right h₀ a0, mul_le_mul_of_nonneg_right h₁ a1,
    mul_le_mul_of_nonneg_right h₂ a2, mul_le_mul_of_nonneg_right h₃ a3,
    mul_le_mul_of_nonneg_right h₄ a4]
lemma signedPat_append (A B : Design) (N : ℕ) (v : ℕ → ℝ) :
    signedPat (A ++ B) N v = signedPat A N v + signedPat B N v := by
  unfold signedPat
  rw [List.map_append, List.sum_append]
lemma signedPat_nonpos {N : ℕ} {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (B : Design)
    (hB : ∀ mc ∈ B, mc.2 ≤ 0) : signedPat B N v ≤ 0 := by
  induction B with
  | nil => simp [signedPat]
  | cons mc B ih =>
    have h1 : mc.2 ≤ 0 := hB mc List.mem_cons_self
    have h2 := ih (fun mc' h => hB mc' (List.mem_cons_of_mem _ h))
    simp only [signedPat, List.map_cons, List.sum_cons] at h2 ⊢
    have h3 : mc.2 * (ell N : ℝ) ^ (4 - mc.1.deg) * patCount N mc.1 v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 (by positivity))
        (patCount_nonneg hv)
    linarith
def posK4 : Design :=
  [(⟨0, 4, 0, 0⟩, 1), (⟨1, 3, 0, 0⟩, 529031/250000), (⟨2, 2, 0, 0⟩, 219937/50000),
   (⟨3, 1, 0, 0⟩, 191671/50000), (⟨4, 0, 0, 0⟩, 140199/200000)]
def negK4 : Design :=
  [(⟨3, 0, 0, 0⟩, -(152351/1000000)), (⟨2, 1, 0, 0⟩, -(41547/100000)),
   (⟨1, 2, 0, 0⟩, -(5529/12500)), (⟨0, 3, 0, 0⟩, -(144383/1000000)),
   (⟨2, 0, 0, 0⟩, -(27197/1000000)), (⟨1, 1, 0, 0⟩, -(30407/1000000)),
   (⟨0, 2, 0, 0⟩, -(6171/1000000)), (⟨1, 0, 1, 0⟩, -(1571/500000)),
   (⟨1, 0, 0, 1⟩, -(5017/1000000)), (⟨0, 1, 0, 1⟩, -(103/50000))]
lemma designK4_split : designK4 = posK4 ++ negK4 := rfl
lemma mirror_append (A B : Design) : mirror (A ++ B) = mirror A ++ mirror B := by
  unfold mirror
  rw [List.map_append]
lemma negK4_nonpos : ∀ mc ∈ negK4, mc.2 ≤ 0 := by
  intro mc h
  simp only [negK4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
lemma mirror_negK4_nonpos : ∀ mc ∈ mirror negK4, mc.2 ≤ 0 := by
  intro mc h
  unfold mirror at h
  obtain ⟨mc', hmc', rfl⟩ := List.mem_map.mp h
  exact negK4_nonpos mc' hmc'
lemma signedPat_le_tuples {N : ℕ} {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (D : Design)
    (hD : D = designK4 ∨ D = mirror designK4) :
    signedPat D N v ≤ ∑ t : Fin 4 → Fin (ell N), v (N - powSum t) := by
  rcases hD with rfl | rfl
  · rw [designK4_split, signedPat_append]
    have hneg := signedPat_nonpos (N := N) hv negK4 negK4_nonpos
    have hpos := positive_le (N := N) hv (c₀ := 1) (c₁ := 529031/250000) (c₂ := 219937/50000)
      (c₃ := 191671/50000) (c₄ := 140199/200000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hP : signedPat posK4 N v = 1 * patCount N ⟨0, 4, 0, 0⟩ v +
        529031/250000 * patCount N ⟨1, 3, 0, 0⟩ v + 219937/50000 * patCount N ⟨2, 2, 0, 0⟩ v +
        191671/50000 * patCount N ⟨3, 1, 0, 0⟩ v + 140199/200000 * patCount N ⟨4, 0, 0, 0⟩ v := by
      simp only [signedPat, posK4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Mono.deg, Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one]
      ring
    linarith
  · rw [designK4_split, mirror_append, signedPat_append]
    have hneg := signedPat_nonpos (N := N) hv (mirror negK4) mirror_negK4_nonpos
    have hpos := positive_le (N := N) hv (c₀ := 140199/200000) (c₁ := 191671/50000)
      (c₂ := 219937/50000) (c₃ := 529031/250000) (c₄ := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have hP : signedPat (mirror posK4) N v = 1 * patCount N ⟨4, 0, 0, 0⟩ v +
        529031/250000 * patCount N ⟨3, 1, 0, 0⟩ v + 219937/50000 * patCount N ⟨2, 2, 0, 0⟩ v +
        191671/50000 * patCount N ⟨1, 3, 0, 0⟩ v + 140199/200000 * patCount N ⟨0, 4, 0, 0⟩ v := by
      simp only [signedPat, mirror, posK4, Mono.swap, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Mono.deg, Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one]
      ring
    linarith
lemma kapOf_abs (N : ℕ) : |kapOf N| ≤ 1 / 5 := by
  unfold kapOf kap
  split_ifs <;> norm_num [abs_of_pos, abs_of_neg]
end Linnik4Assembly
open Linnik4Assembly
theorem lk4_count_le_of : lk4_count_le := by
  intro N _
  have hκ := kapOf_abs N
  have hv : ∀ n, 0 ≤ pat (vMW (kapOf N)) (vMW (kapOf N)) N n := pat_vMW_nonneg hκ N
  have hD : designOf N = designK4 ∨ designOf N = mirror designK4 := by
    unfold designOf
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  unfold TW
  refine (signedPat_le_tuples hv _ hD).trans ?_
  unfold mangoldtCount tuples
  rw [mul_sum]
  exact sum_le_sum fun t _ => pat_vMW_le hκ (Nat.sub_le _ _)
end
end Goldbach
end

section
namespace Goldbach
open Finset Filter Linnik Linnik4 ModelCount Linnik4Pairs
open scoped Classical
noncomputable section
namespace Linnik4Assembly
def loW (N n : ℕ) : ℕ := n - (N + 1)
def hiW (N n : ℕ) : ℕ := min N (n - 1)
lemma window_eq (N n : ℕ) :
    (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N) = Ioc (loW N n) (hiW N n) := by
  ext m
  simp only [mem_filter, mem_Icc, mem_Ioc, loW, hiW]
  omega
lemma addCount_class (κ : ℝ) (a b : ℕ → ℝ) (N n : ℕ) :
    (addCount (fun m => ((wt κ m * a m : ℝ) : ℂ)) (fun m => ((wt κ m * b m : ℝ) : ℂ)) N n).re =
      ∑ t ∈ range 3, wt κ t * wt κ ((n + 3 - t) % 3) *
        ∑ m ∈ clsI (loW N n) (hiW N n) t, a m * b (n - m) := by
  unfold addCount
  rw [window_eq, Complex.re_sum]
  have hpt : ∀ m, (((wt κ m * a m : ℝ) : ℂ) * ((wt κ (n - m) * b (n - m) : ℝ) : ℂ)).re =
      wt κ m * wt κ (n - m) * (a m * b (n - m)) := by
    intro m
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  simp only [hpt]
  rw [← sum_fiberwise_of_maps_to (s := Ioc (loW N n) (hiW N n)) (t := range 3)
    (g := fun m => m % 3) (fun m _ => mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
  refine sum_congr rfl fun t _ => ?_
  unfold clsI
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_filter.mp hm
  have hmI := mem_Ioc.mp hm'.1
  have hmt : m % 3 = t := hm'.2
  have hmn : (n - m) % 3 = (n + 3 - t) % 3 := by
    simp only [hiW, loW] at hmI
    omega
  rw [wt_mod κ m, hmt, wt_mod κ (n - m), hmn]
lemma lam3_eq (κ : ℝ) (n : ℕ) :
    ∑ t ∈ range 3, wt κ t * wt κ ((n + 3 - t) % 3) = lam3 κ n := by
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  obtain h0 | h1 | h2 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  · have a : (n + 3 - 1) % 3 = 2 := by omega
    have b : (n + 3 - 2) % 3 = 1 := by omega
    simp only [a, b, wt, lam3, h0]; norm_num; ring
  · have a : (n + 3 - 1) % 3 = 0 := by omega
    have b : (n + 3 - 2) % 3 = 2 := by omega
    simp only [a, b, wt, lam3, h1]; norm_num; ring
  · have a : (n + 3 - 1) % 3 = 1 := by omega
    have b : (n + 3 - 2) % 3 = 0 := by omega
    simp only [a, b, wt, lam3, h2]; norm_num; ring
lemma abs_wt_le (κ : ℝ) (n : ℕ) : |wt κ n| ≤ 1 + |κ| := by
  unfold wt
  have := abs_nonneg κ
  split_ifs
  · exact (abs_add_le _ _).trans (by simp)
  · exact (abs_sub _ _).trans (by simp)
  · simp; linarith
lemma abs_wt_mul_le (κ : ℝ) (a b : ℕ) : |wt κ a * wt κ b| ≤ (1 + |κ|) ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (abs_wt_le κ a) (abs_wt_le κ b) (abs_nonneg _) (by positivity)
lemma abs_lam3_le (κ : ℝ) (n : ℕ) : |lam3 κ n| ≤ 3 * (1 + |κ|) ^ 2 := by
  rw [← lam3_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ range 3, |wt κ t * wt κ ((n + 3 - t) % 3)|
      ≤ ∑ _t ∈ range 3, (1 + |κ|) ^ 2 := sum_le_sum fun t _ => abs_wt_mul_le κ _ _
    _ = 3 * (1 + |κ|) ^ 2 := by simp
lemma gW_eq (κ : ℝ) (X : ℕ) : gW κ X = fun m => ((wt κ m * modelR (Q₂ X) m : ℝ) : ℂ) := by
  funext m
  unfold gW g₂ model
  push_cast
  ring
lemma fW_fun (κ : ℝ) (X : ℕ) : fW κ X = fun m => ((wt κ m * f2r X m : ℝ) : ℂ) :=
  funext (fW_eq κ X)
lemma class_sum_le (κ : ℝ) (n : ℕ) (S : ℕ → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hS : ∀ t : ℕ, t < 3 → t % 3 ≠ 0 → (n + 3 - t) % 3 ≠ 0 → |S t| ≤ B) :
    |∑ t ∈ range 3, wt κ t * wt κ ((n + 3 - t) % 3) * S t| ≤ 3 * ((1 + |κ|) ^ 2 * B) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ t ∈ range 3, |wt κ t * wt κ ((n + 3 - t) % 3) * S t| ≤ (1 + |κ|) ^ 2 * B := by
    intro t ht
    have ht3 := mem_range.mp ht
    by_cases h1 : t % 3 = 0
    · rw [wt_zero_of h1]; simp only [zero_mul, abs_zero]; positivity
    by_cases h2 : (n + 3 - t) % 3 = 0
    · rw [wt_zero_of (show (n + 3 - t) % 3 % 3 = 0 by omega)]
      simp only [mul_zero, zero_mul, abs_zero]; positivity
    rw [abs_mul]
    exact mul_le_mul (abs_wt_mul_le κ _ _) (hS t ht3 h1 h2) (abs_nonneg _) (by positivity)
  calc _ ≤ ∑ _t ∈ range 3, (1 + |κ|) ^ 2 * B := sum_le_sum hterm
    _ = 3 * ((1 + |κ|) ^ 2 * B) := by simp
lemma window_facts {N n : ℕ} (hn : 0 < n) (hn2 : n ≤ 2 * N) :
    hiW N n < n ∧ loW N n ≤ hiW N n ∧ hiW N n ≤ N ∧
      0 ≤ ((hiW N n : ℕ) : ℝ) - (loW N n : ℕ) ∧ ((hiW N n : ℕ) : ℝ) - (loW N n : ℕ) ≤ N := by
  have h1 : hiW N n < n := by unfold hiW; omega
  have h2 : loW N n ≤ hiW N n := by unfold loW hiW; omega
  have h3 : hiW N n ≤ N := by unfold hiW; omega
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have : ((loW N n : ℕ) : ℝ) ≤ (hiW N n : ℕ) := by exact_mod_cast h2
    linarith
  · have : ((hiW N n : ℕ) : ℝ) ≤ N := by exact_mod_cast h3
    have : (0 : ℝ) ≤ (loW N n : ℕ) := Nat.cast_nonneg _
    linarith
lemma error_W {X : ℕ} (hX : 1 ≤ X) {C : ℝ} (hC : 0 ≤ C) :
    weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2) + weightTotal (Q₂ X) ^ 2 ≤
      (7 * C + 17) * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) := by
  have h := error_terms hX hC
  have hW0 := weightTotal_nonneg (Q₂ X)
  have h1 : 0 ≤ 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 := by positivity
  have h2 : 0 ≤ weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2) := by positivity
  have h3 : 0 ≤ Real.log (Y X) * (C * Real.sqrt (x X) * L X ^ 2) := by
    have := Real.log_natCast_nonneg (Y X)
    positivity
  dsimp only at h
  linarith
lemma model_target (twin : lk_twin) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ 2 * Y X → Even n →
      |pat (gW κ X) (gW κ X) (Y X) n -
        (((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ)) * (2 * C₂ * seriesW κ n)| ≤
        δ * (Y X : ℝ) := by
  set K := (1 + |κ|) ^ 2 with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith [abs_nonneg κ]
  set η := δ / (12 * K) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [tau_small twin hη0, budget 17 hη0, eventually_ge_atTop 1] with X hτ hbud hX1
  intro n hn hn2 he
  obtain ⟨hhi, hlh, -, hd0, hdN⟩ := window_facts hn hn2
  set d := ((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ) with hd
  have hN : (Y X : ℝ) = 2 * x X := PowerSavingGap.cast_Y X
  have hx0 : 0 ≤ x X := by unfold x; positivity
  have hWsq : weightTotal (Q₂ X) ^ 2 ≤ η * x X := by
    have := error_W hX1 (le_refl (0 : ℝ))
    have h0 : 0 ≤ weightTotal (Q₂ X) * (0 * Real.sqrt (x X) * L X ^ 2) := by simp
    linarith
  obtain ⟨hT1, hT2⟩ := hτ n hn hn2 he
  have hS3 := S3_sub_le hn he hT1 hT2
  rw [gW_eq]
  unfold pat
  rw [addCount_class, show 2 * C₂ * seriesW κ n = ∑ t ∈ range 3, wt κ t * wt κ ((n + 3 - t) % 3) *
      (2 * C₂ * localMass3 n) by rw [← sum_mul, lam3_eq]; unfold seriesW; ring, mul_sum,
    ← sum_sub_distrib]
  have hrw : ∀ t ∈ range 3, wt κ t * wt κ ((n + 3 - t) % 3) *
      ∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
      d * (wt κ t * wt κ ((n + 3 - t) % 3) * (2 * C₂ * localMass3 n)) =
      wt κ t * wt κ ((n + 3 - t) % 3) *
        (∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
          d * (2 * C₂ * localMass3 n)) := fun t _ => by ring
  rw [sum_congr rfl hrw]
  have hB0 : 0 ≤ weightTotal (Q₂ X) ^ 2 + d * η := by positivity
  refine (class_sum_le κ n _ _ hB0 fun t ht3 h1 h2 => ?_).trans ?_
  · have hmm := model_model_add (Q₂ X) _ _ n t ht3 h1 h2 hhi hlh
    rw [← hd] at hmm
    have hdS : |d * (S3 (Q₂ X) n / 3) - d * (2 * C₂ * localMass3 n)| ≤ d * η := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_left hS3 hd0
    calc _ = |(∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
          d * (S3 (Q₂ X) n / 3)) + (d * (S3 (Q₂ X) n / 3) - d * (2 * C₂ * localMass3 n))| := by
            ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hmm hdS)
  · have hdη : d * η ≤ (Y X : ℝ) * η := mul_le_mul_of_nonneg_right hdN hη0.le
    have hKη : 3 * K * (2 * η) * (Y X : ℝ) ≤ δ * (Y X : ℝ) / 2 := by
      have : 3 * K * (2 * η) = δ / 2 := by rw [hη]; field_simp; ring
      rw [this]; linarith [Nat.cast_nonneg (α := ℝ) (Y X)]
    have hxN : η * x X ≤ η * (Y X : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hη0.le; linarith
    nlinarith
lemma mixed_target (H : DirichletLZerosOnLine) (twin : lk_twin) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ 2 * Y X → Even n →
      |pat (fW κ X) (gW κ X) (Y X) n| ≤ δ * (Y X : ℝ) := by
  obtain ⟨C, hC, hlam⟩ := lam_model_add H
  set K := (1 + |κ|) ^ 2 with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith [abs_nonneg κ]
  set η := δ / (12 * K) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [tau_small twin hη0, budget (7 * C + 17) hη0, eventually_three_Q₂,
    eventually_ge_atTop 3] with X hτ hbud h3Q hX3
  intro n hn hn2 he
  obtain ⟨hhi, hlh, hhiN, hd0, hdN⟩ := window_facts hn hn2
  set d := ((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ) with hd
  have hN : (Y X : ℝ) = 2 * x X := PowerSavingGap.cast_Y X
  have hx0 : 0 ≤ x X := by unfold x; positivity
  have hE : weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2) + weightTotal (Q₂ X) ^ 2 ≤
      η * x X := by
    have := error_W (X := X) (by omega) hC.le
    calc _ ≤ (7 * C + 17) * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) := this
      _ = (7 * C + 17) * x X ^ (9999 / 10000 : ℝ) * L X ^ 4 := by ring
      _ ≤ η * x X := hbud
  obtain ⟨hT1, hT2⟩ := hτ n hn hn2 he
  have hsg := sing_sub_S3_le hT1 hT2
  rw [gW_eq, fW_fun]
  unfold pat
  rw [addCount_class]
  have hB0 : 0 ≤ weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2) +
      weightTotal (Q₂ X) ^ 2 + d * η := by
    have := weightTotal_nonneg (Q₂ X)
    positivity
  refine (class_sum_le κ n _ _ hB0 fun t ht3 h1 h2 => ?_).trans ?_
  · have hmm := model_model_add (Q₂ X) _ _ n t ht3 h1 h2 hhi hlh
    have hlm := hlam X (Q₂ X) _ _ n t hX3 h3Q (by unfold hiW; omega) hlh hhi ht3 h1 h2
    rw [← hd] at hmm hlm
    have hsplit : ∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, f2r X m * modelR (Q₂ X) (n - m) =
        (∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, ArithmeticFunction.vonMangoldt m * modelR (Q₂ X) (n - m) -
          d * (sing (Q₂ X) (3 * n) / 2)) -
        (∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
          d * (S3 (Q₂ X) n / 3)) + d * (sing (Q₂ X) (3 * n) / 2 - S3 (Q₂ X) n / 3) := by
      have hsub : ∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, f2r X m * modelR (Q₂ X) (n - m) =
          ∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, ArithmeticFunction.vonMangoldt m * modelR (Q₂ X) (n - m) -
            ∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun m _ => ?_
        unfold f2r
        ring
      rw [hsub]
      ring
    rw [hsplit]
    have hds : |d * (sing (Q₂ X) (3 * n) / 2 - S3 (Q₂ X) n / 3)| ≤ d * η := by
      rw [abs_mul, abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_left hsg hd0
    calc _ ≤ |(∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, ArithmeticFunction.vonMangoldt m * modelR (Q₂ X) (n - m) -
          d * (sing (Q₂ X) (3 * n) / 2)) -
        (∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
          d * (S3 (Q₂ X) n / 3))| + |d * (sing (Q₂ X) (3 * n) / 2 - S3 (Q₂ X) n / 3)| :=
          abs_add_le _ _
      _ ≤ (|∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, ArithmeticFunction.vonMangoldt m * modelR (Q₂ X) (n - m) -
          d * (sing (Q₂ X) (3 * n) / 2)| +
        |∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
          d * (S3 (Q₂ X) n / 3)|) + d * η := add_le_add (abs_sub _ _) hds
      _ ≤ _ := by linarith
  · have hdη : d * η ≤ (Y X : ℝ) * η := mul_le_mul_of_nonneg_right hdN hη0.le
    have hKη : 3 * K * (2 * η) * (Y X : ℝ) ≤ δ * (Y X : ℝ) / 2 := by
      have : 3 * K * (2 * η) = δ / 2 := by rw [hη]; field_simp; ring
      rw [this]; linarith [Nat.cast_nonneg (α := ℝ) (Y X)]
    have hxN : η * x X ≤ η * (Y X : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hη0.le; linarith
    nlinarith
lemma powS_le {k l : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 l) (p : Fin k → s) :
    powS p ≤ k * 2 ^ l := by
  unfold powS
  calc ∑ i, 2 ^ ((p i : ℕ)) ≤ ∑ _i : Fin k, 2 ^ l :=
        sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num)
          (mem_Icc.mp (hs (p i).2)).2
    _ = k * 2 ^ l := by simp
lemma powS_even {k l : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 l) (p : Fin k → s) :
    Even (powS p) := by
  unfold powS
  refine Finset.even_sum _ fun i _ => ?_
  have h1 := (mem_Icc.mp (hs (p i).2)).1
  exact (Nat.even_pow' (by omega)).mpr even_two
lemma evens_sub (l : ℕ) : evens l ⊆ Icc 1 l := filter_subset _ _
lemma odds_sub (l : ℕ) : odds l ⊆ Icc 1 l := filter_subset _ _
lemma pattern_target {N : ℕ} (hN : Even N) (h16 : 16 * 2 ^ ell N ≤ N) {m : Mono}
    (hm : m.deg ≤ 4) (pe : Fin m.a → evens (ell N)) (po : Fin m.b → odds (ell N))
    (qe : Fin m.c → evens (ell N)) (qo : Fin m.d → odds (ell N)) :
    let n := N + powS qe + powS qo - (powS pe + powS po)
    0 < n ∧ n ≤ 2 * N ∧ Even n ∧ |(n : ℝ) - N| ≤ 4 * 2 ^ ell N := by
  intro n
  have h1 := powS_le (evens_sub _) pe
  have h2 := powS_le (odds_sub _) po
  have h3 := powS_le (evens_sub _) qe
  have h4 := powS_le (odds_sub _) qo
  have hdeg : m.a + m.b + m.c + m.d ≤ 4 := hm
  have hP : powS pe + powS po ≤ 4 * 2 ^ ell N := by
    have := Nat.add_le_add h1 h2
    have : (m.a + m.b) * 2 ^ ell N ≤ 4 * 2 ^ ell N := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hQ : powS qe + powS qo ≤ 4 * 2 ^ ell N := by
    have := Nat.add_le_add h3 h4
    have : (m.c + m.d) * 2 ^ ell N ≤ 4 * 2 ^ ell N := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hpos : 0 < 2 ^ ell N := pow_pos (by norm_num) _
  have hn : n = N + (powS qe + powS qo) - (powS pe + powS po) := by
    show N + powS qe + powS qo - (powS pe + powS po) = _; omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hN
    obtain ⟨b1, hb1⟩ := powS_even (evens_sub _) pe
    obtain ⟨b2, hb2⟩ := powS_even (odds_sub _) po
    obtain ⟨b3, hb3⟩ := powS_even (evens_sub _) qe
    obtain ⟨b4, hb4⟩ := powS_even (odds_sub _) qo
    exact ⟨a + b3 + b4 - b1 - b2, by omega⟩
  · have hcast : (n : ℝ) = (N : ℝ) + ((powS qe + powS qo : ℕ) : ℝ) -
        ((powS pe + powS po : ℕ) : ℝ) := by
      rw [hn, Nat.cast_sub (by omega), Nat.cast_add]
    have hP' : ((powS pe + powS po : ℕ) : ℝ) ≤ 4 * 2 ^ ell N := by exact_mod_cast hP
    have hQ' : ((powS qe + powS qo : ℕ) : ℝ) ≤ 4 * 2 ^ ell N := by exact_mod_cast hQ
    have h0P : (0 : ℝ) ≤ ((powS pe + powS po : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0Q : (0 : ℝ) ≤ ((powS qe + powS qo : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hcast, abs_le]
    constructor <;> linarith
lemma card_evens_le (l : ℕ) : (evens l).card ≤ l := by
  have := card_filter_le (Icc 1 l) (fun ν => Even ν)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact this
lemma card_odds_le (l : ℕ) : (odds l).card ≤ l := by
  have := card_filter_le (Icc 1 l) (fun ν => Odd ν)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact this
lemma abs_patCount_le (N : ℕ) (m : Mono) (w : ℕ → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (pe : Fin m.a → evens (ell N)) (po : Fin m.b → odds (ell N))
      (qe : Fin m.c → evens (ell N)) (qo : Fin m.d → odds (ell N)),
      |w (N + powS qe + powS qo - (powS pe + powS po))| ≤ B) :
    |patCount N m w| ≤ (ell N : ℝ) ^ m.deg * B := by
  unfold patCount
  calc _ ≤ ∑ _pe : Fin m.a → evens (ell N), ∑ _po : Fin m.b → odds (ell N),
        ∑ _qe : Fin m.c → evens (ell N), ∑ _qo : Fin m.d → odds (ell N), B := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun pe _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun po _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun qe _ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun qo _ => hB pe po qe qo)
    _ = ((evens (ell N)).card : ℝ) ^ m.a * ((odds (ell N)).card : ℝ) ^ m.b *
        ((evens (ell N)).card : ℝ) ^ m.c * ((odds (ell N)).card : ℝ) ^ m.d * B := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (ell N : ℝ) ^ m.a * (ell N : ℝ) ^ m.b * (ell N : ℝ) ^ m.c * (ell N : ℝ) ^ m.d * B := by
        have hE : ((evens (ell N)).card : ℝ) ≤ ell N := by exact_mod_cast card_evens_le _
        have hO : ((odds (ell N)).card : ℝ) ≤ ell N := by exact_mod_cast card_odds_le _
        gcongr
    _ = (ell N : ℝ) ^ m.deg * B := by unfold Mono.deg; rw [pow_add, pow_add, pow_add]
lemma abs_signedPat_le (N : ℕ) (D : Design) (hD : ∀ mc ∈ D, mc.1.deg ≤ 4) (w : ℕ → ℝ)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : Mono, m.deg ≤ 4 → ∀ (pe : Fin m.a → evens (ell N)) (po : Fin m.b → odds (ell N))
      (qe : Fin m.c → evens (ell N)) (qo : Fin m.d → odds (ell N)),
      |w (N + powS qe + powS qo - (powS pe + powS po))| ≤ B) :
    |signedPat D N w| ≤ (D.map fun mc => |mc.2|).sum * ((ell N : ℝ) ^ 4 * B) := by
  induction D with
  | nil => simp [signedPat]
  | cons mc D ih =>
    have hD' : ∀ mc ∈ D, mc.1.deg ≤ 4 := fun mc' h => hD mc' (List.mem_cons_of_mem _ h)
    have hmc : mc.1.deg ≤ 4 := hD mc List.mem_cons_self
    have ih' := ih hD'
    simp only [signedPat, List.map_cons, List.sum_cons] at ih' ⊢
    have hp := abs_patCount_le N mc.1 w hB0 (hB mc.1 hmc)
    have hhead : |mc.2 * (ell N : ℝ) ^ (4 - mc.1.deg) * patCount N mc.1 w| ≤
        |mc.2| * ((ell N : ℝ) ^ 4 * B) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ell N : ℝ) ^ (4 - mc.1.deg))]
      have : (ell N : ℝ) ^ (4 - mc.1.deg) * |patCount N mc.1 w| ≤ (ell N : ℝ) ^ 4 * B := by
        calc (ell N : ℝ) ^ (4 - mc.1.deg) * |patCount N mc.1 w|
            ≤ (ell N : ℝ) ^ (4 - mc.1.deg) * ((ell N : ℝ) ^ mc.1.deg * B) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = (ell N : ℝ) ^ 4 * B := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmc]
      calc |mc.2| * (ell N : ℝ) ^ (4 - mc.1.deg) * |patCount N mc.1 w|
          = |mc.2| * ((ell N : ℝ) ^ (4 - mc.1.deg) * |patCount N mc.1 w|) := by ring
        _ ≤ |mc.2| * ((ell N : ℝ) ^ 4 * B) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    calc _ ≤ |mc.2 * (ell N : ℝ) ^ (4 - mc.1.deg) * patCount N mc.1 w| +
          |(List.map (fun mc => mc.2 * (ell N : ℝ) ^ (4 - mc.1.deg) * patCount N mc.1 w) D).sum| :=
          abs_add_le _ _
      _ ≤ _ := by linarith
lemma patCount_sub' (N : ℕ) (m : Mono) (u w : ℕ → ℝ) (c : ℝ) :
    patCount N m (fun n => u n - c * w n) = patCount N m u - c * patCount N m w := by
  unfold patCount
  simp only [sum_sub_distrib, mul_sum]
lemma signedPat_model_sub (κ : ℝ) {N : ℕ} (hl : ell N ≠ 0) (D : Design)
    (hD : ∀ mc ∈ D, mc.1.deg ≤ 4) (v : ℕ → ℝ) :
    signedPat D N v - scale N * (2 * C₂ * signedMean4 κ D N) =
      signedPat D N (fun n => v n - (N : ℝ) * (2 * C₂ * seriesW κ n)) := by
  have hl' : (ell N : ℝ) ≠ 0 := by exact_mod_cast hl
  induction D with
  | nil => simp [signedPat, signedMean4]
  | cons mc D ih =>
    have hD' : ∀ mc ∈ D, mc.1.deg ≤ 4 := fun mc' h => hD mc' (List.mem_cons_of_mem _ h)
    have hmc : mc.1.deg ≤ 4 := hD mc List.mem_cons_self
    have ih' := ih hD'
    simp only [signedPat, signedMean4, List.map_cons, List.sum_cons] at ih' ⊢
    rw [show (fun n => v n - (N : ℝ) * (2 * C₂ * seriesW κ n)) =
      (fun n => v n - ((N : ℝ) * (2 * C₂)) * seriesW κ n) by funext n; ring, patCount_sub']
    rw [show (fun n => v n - (N : ℝ) * (2 * C₂ * seriesW κ n)) =
      (fun n => v n - ((N : ℝ) * (2 * C₂)) * seriesW κ n) by funext n; ring] at ih'
    have hpow : (ell N : ℝ) ^ (4 - mc.1.deg) = (ell N : ℝ) ^ 4 / (ell N : ℝ) ^ mc.1.deg :=
      pow_sub₀ _ hl' hmc
    rw [hpow, ← ih']
    unfold scale
    ring
lemma window_len {N n : ℕ} (hn : 0 < n) (_hn2 : n ≤ 2 * N) :
    |((hiW N n : ℕ) : ℝ) - (loW N n : ℕ) - N| ≤ |(n : ℝ) - N| + 1 := by
  by_cases h : n ≤ N
  · have h1 : hiW N n = n - 1 := by unfold hiW; omega
    have h2 : loW N n = 0 := by unfold loW; omega
    rw [h1, h2, Nat.cast_sub (by omega)]
    have : (n : ℝ) ≤ N := by exact_mod_cast h
    rw [abs_le, abs_of_nonpos (by linarith)]
    push_cast
    constructor <;> linarith
  · have h1 : hiW N n = N := by unfold hiW; omega
    have h2 : loW N n = n - (N + 1) := rfl
    rw [h1, h2, Nat.cast_sub (by omega)]
    have : (N : ℝ) < n := by exact_mod_cast (not_le.mp h)
    rw [abs_le, abs_of_pos (by linarith)]
    push_cast
    constructor <;> linarith
lemma localMass3_le_localMass (n : ℕ) : localMass3 n ≤ localMass n := by
  unfold localMass3 localMass
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun d _ _ => LinnikAssembly.hWeight_nonneg d)
lemma seriesW_abs_le {X n : ℕ} {C : ℝ} (κ : ℝ) (hC : 0 < C)
    (hpartial : ∀ t : ℕ, 1 ≤ t → ∑ d ∈ Icc 1 t, hWeight d ≤ C * (1 + Real.log t))
    (hX : 1 ≤ X) (hn1 : 0 < n) (hn2 : n ≤ 2 * Y X) :
    |2 * C₂ * seriesW κ n| ≤ (2 * |C₂| * (3 * (1 + |κ|) ^ 2) * C * 2) * L X := by
  have hx1 := PowerSavingShell.one_le_x hX
  have hL1 := PowerSavingGap.one_le_L X
  have hlm0 := localMass3_nonneg n
  have hlog : 1 + Real.log n ≤ 2 * L X := by
    have hn4 : (n : ℝ) ≤ 2 * (2 * x X) := by
      have : (n : ℝ) ≤ 2 * (Y X : ℝ) := by exact_mod_cast hn2
      rw [PowerSavingGap.cast_Y X] at this; linarith
    have h1 : Real.log n ≤ Real.log (2 * (2 * x X)) :=
      Real.log_le_log (by exact_mod_cast hn1) hn4
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    unfold L at hL1 ⊢
    linarith
  have hlm : localMass3 n ≤ C * (2 * L X) := by
    calc localMass3 n ≤ localMass n := localMass3_le_localMass n
      _ ≤ ∑ d ∈ Icc 1 n, hWeight d := LinnikAssembly.localMass_le_sum hn1
      _ ≤ C * (1 + Real.log n) := hpartial n hn1
      _ ≤ C * (2 * L X) := mul_le_mul_of_nonneg_left hlog hC.le
  unfold seriesW
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hlm0, abs_two]
  have hl3 := abs_lam3_le κ n
  have : |lam3 κ n| * localMass3 n ≤ (3 * (1 + |κ|) ^ 2) * (C * (2 * L X)) :=
    mul_le_mul hl3 hlm hlm0 (by positivity)
  calc 2 * |C₂| * (|lam3 κ n| * localMass3 n) ≤ 2 * |C₂| * ((3 * (1 + |κ|) ^ 2) * (C * (2 * L X))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring
lemma sixteen_le {N : ℕ} (h1 : (2 : ℝ) ^ ell N ≤ (N : ℝ) / (16 * Real.log (N : ℝ) ^ 2))
    (hlg : 1 ≤ Real.log (N : ℝ)) : 16 * 2 ^ ell N ≤ N := by
  have hden : 0 < 16 * Real.log (N : ℝ) ^ 2 := by positivity
  have hP : (2 : ℝ) ^ ell N * (16 * Real.log (N : ℝ) ^ 2) ≤ N := (le_div_iff₀ hden).mp h1
  have hsq : 1 ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
  have : ((16 * 2 ^ ell N : ℕ) : ℝ) ≤ N := by
    push_cast
    have h0 : (0 : ℝ) ≤ 2 ^ ell N := by positivity
    nlinarith
  exact_mod_cast this
end Linnik4Assembly
open Linnik4Assembly
theorem lk4_model_main_of (harith : lk_arithmetic) (hcut : lk_cutoff) (twin : lk_twin) :
    lk4_model_main := by
  intro κ D hD ε hε
  obtain ⟨-, ⟨C, hC, hpartial⟩, -⟩ := harith
  set A := (D.map fun mc => |mc.2|).sum with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    clear hD hA
    induction D with
    | nil => simp
    | cons mc D ih => simp only [List.map_cons, List.sum_cons]; positivity
  set δ := ε / (A + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  set K' := 2 * |C₂| * (3 * (1 + |κ|) ^ 2) * C * 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  obtain ⟨X₄, -, hX₄⟩ := ps_log_budget_of (6 * K' / (δ / 2)) 1 1 (by norm_num)
  filter_upwards [model_target twin κ (half_pos hδ0), LinnikAssembly.tendsto_Y.eventually hcut.2.2.1,
    LinnikAssembly.eventually_log_Y_ge (max 1 (4 * K' / (δ / 2))),
    LinnikAssembly.tendsto_Y.eventually (hcut.1.eventually_ge_atTop 1), eventually_ge_atTop X₄,
    eventually_ge_atTop 1] with X hmod h1 h2 hl h4 hX1
  show |signedPat D (Y X) (pat (gW κ X) (gW κ X) (Y X)) -
    scale (Y X) * (2 * C₂ * signedMean4 κ D (Y X))| ≤ ε * scale (Y X)
  have hlg1 : 1 ≤ Real.log (Y X : ℝ) := le_trans (le_max_left _ _) h2
  have hKlg : 4 * K' ≤ δ / 2 * Real.log (Y X : ℝ) := by
    have := le_trans (le_max_right _ _) h2
    rw [div_le_iff₀ (half_pos hδ0)] at this
    linarith
  have hKL : 6 * (K' * L X) ≤ δ / 2 * (Y X : ℝ) := by
    have h4' := hX₄ X h4
    rw [pow_one, Real.rpow_one,
      abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hK'0) (half_pos hδ0).le),
      div_mul_eq_mul_div, div_le_iff₀ (half_pos hδ0)] at h4'
    rw [PowerSavingGap.cast_Y X]
    have e1 : δ / 2 * (2 * x X) = 2 * (x X * (δ / 2)) := by ring
    have e2 : 6 * (K' * L X) = 6 * K' * L X := by ring
    have hx0 : 0 ≤ x X * (δ / 2) := by
      have : 0 ≤ x X := by unfold x; positivity
      positivity
    rw [e1, e2]
    linarith
  have hL : L X = 1 + Real.log (Y X : ℝ) := by rw [PowerSavingGap.cast_Y X]; rfl
  have hP : (2 : ℝ) ^ ell (Y X) * (16 * Real.log (Y X : ℝ) ^ 2) ≤ (Y X : ℝ) := by
    have hden : 0 < 16 * Real.log (Y X : ℝ) ^ 2 := by positivity
    exact (le_div_iff₀ hden).mp h1
  have h16 := sixteen_le h1 hlg1
  have hev : Even (Y X) := ⟨X, by unfold Y; ring⟩
  rw [signedPat_model_sub κ (by omega) D hD]
  have hY0 : (0 : ℝ) ≤ (Y X : ℝ) := Nat.cast_nonneg _
  have hbound := abs_signedPat_le (Y X) D hD
    (fun n => pat (gW κ X) (gW κ X) (Y X) n - ((Y X : ℕ) : ℝ) * (2 * C₂ * seriesW κ n))
    (B := δ * (Y X : ℝ)) (by positivity) (fun m hm pe po qe qo => by
      obtain ⟨hn0, hn2, hne, hnN⟩ := pattern_target hev h16 hm pe po qe qo
      set n := Y X + powS qe + powS qo - (powS pe + powS po)
      have hmt := hmod n hn0 hn2 hne
      have hS := seriesW_abs_le κ hC hpartial hX1 hn0 hn2
      have hwl := window_len hn0 hn2
      have hshift := Goldbach.Lk5H.shift_cost5_le (P := (2 : ℝ) ^ ell (Y X)) (K := K')
        (lg := Real.log (Y X : ℝ)) (Lx := L X) (N := (Y X : ℝ)) (s := |(n : ℝ) - Y X|)
        (S := 2 * C₂ * seriesW κ n) (pow_nonneg zero_le_two _) hK'0 (half_pos hδ0) hlg1 hL hP
        hKlg hKL (hnN.trans (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 5) (pow_nonneg zero_le_two _))) hS
      have hsplit : pat (gW κ X) (gW κ X) (Y X) n - (Y X : ℝ) * (2 * C₂ * seriesW κ n) =
          (pat (gW κ X) (gW κ X) (Y X) n -
            (((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ)) * (2 * C₂ * seriesW κ n)) +
          ((((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ)) - Y X) * (2 * C₂ * seriesW κ n) := by
        ring
      show |pat (gW κ X) (gW κ X) (Y X) n - (Y X : ℝ) * (2 * C₂ * seriesW κ n)| ≤ δ * (Y X : ℝ)
      rw [hsplit]
      have h2t : |((((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ)) - Y X) *
          (2 * C₂ * seriesW κ n)| ≤ (|(n : ℝ) - Y X| + 1) * |2 * C₂ * seriesW κ n| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hwl (abs_nonneg _)
      refine (abs_add_le _ _).trans ?_
      calc _ ≤ δ / 2 * (Y X : ℝ) + δ / 2 * (Y X : ℝ) / 3 := add_le_add hmt (h2t.trans hshift)
        _ ≤ δ * (Y X : ℝ) := by nlinarith)
  calc _ ≤ A * ((ell (Y X) : ℝ) ^ 4 * (δ * (Y X : ℝ))) := hbound
    _ ≤ ε * scale (Y X) := by
      unfold scale
      have hAδ : A * δ ≤ ε := by
        rw [hδ, mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h0 : 0 ≤ (ell (Y X) : ℝ) ^ 4 * (Y X : ℝ) := by positivity
      calc A * ((ell (Y X) : ℝ) ^ 4 * (δ * (Y X : ℝ))) =
          (A * δ) * ((ell (Y X) : ℝ) ^ 4 * (Y X : ℝ)) := by ring
        _ ≤ ε * ((ell (Y X) : ℝ) ^ 4 * (Y X : ℝ)) := mul_le_mul_of_nonneg_right hAδ h0
        _ = _ := by ring
theorem lk4_mixed_of (hcut : lk_cutoff) (twin : lk_twin) : lk4_mixed := by
  intro H κ D hD ε hε
  set A := (D.map fun mc => |mc.2|).sum with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    clear hD hA
    induction D with
    | nil => simp
    | cons mc D ih => simp only [List.map_cons, List.sum_cons]; positivity
  set δ := ε / (A + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [mixed_target H twin κ hδ0, LinnikAssembly.tendsto_Y.eventually hcut.2.2.1,
    LinnikAssembly.eventually_log_Y_ge 1] with X hmix h1 h2
  show |signedPat D (Y X) (pat (fW κ X) (gW κ X) (Y X))| ≤ ε * scale (Y X)
  have h16 := sixteen_le h1 h2
  have hev : Even (Y X) := ⟨X, by unfold Y; ring⟩
  have hbound := abs_signedPat_le (Y X) D hD (pat (fW κ X) (gW κ X) (Y X))
    (B := δ * (Y X : ℝ)) (by positivity) (fun m hm pe po qe qo => by
      obtain ⟨hn0, hn2, hne, -⟩ := pattern_target hev h16 hm pe po qe qo
      exact hmix _ hn0 hn2 hne)
  calc _ ≤ A * ((ell (Y X) : ℝ) ^ 4 * (δ * (Y X : ℝ))) := hbound
    _ ≤ ε * scale (Y X) := by
      unfold scale
      have hAδ : A * δ ≤ ε := by
        rw [hδ, mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h0 : 0 ≤ (ell (Y X) : ℝ) ^ 4 * (Y X : ℝ) := by positivity
      calc A * ((ell (Y X) : ℝ) ^ 4 * (δ * (Y X : ℝ))) =
          (A * δ) * ((ell (Y X) : ℝ) ^ 4 * (Y X : ℝ)) := by ring
        _ ≤ ε * ((ell (Y X) : ℝ) ^ 4 * (Y X : ℝ)) := mul_le_mul_of_nonneg_right hAδ h0
        _ = _ := by ring
end
end Goldbach
end

section
namespace Goldbach
open Finset Filter Linnik Linnik5 Linnik4
noncomputable section
namespace Linnik4Assembly
lemma eventually_even_of_Y' {P : ℕ → Prop} (h : ∀ᶠ X : ℕ in atTop, P (Y X)) :
    ∀ᶠ N : ℕ in atTop, Even N → P N := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨2 * X₀, fun N hN hev => ?_⟩
  obtain ⟨m, hm⟩ := hev
  have hY : Y m = N := by unfold Y; omega
  rw [← hY]
  exact hX₀ m (by omega)
lemma assembly_arith4 {sc l4 N C2 mf SM Sgg Sfg cent sE mE T s' m' pc A B η : ℝ}
    (hsc : sc = N * l4) (hl4 : 0 ≤ l4) (hN : 0 ≤ N) (hC2 : 0 ≤ C2) (hC21 : C2 ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A + B ≤ 1) (hη : 0 ≤ η)
    (hT : T = Sgg + 2 * Sfg + l4 * cent) (hMM : |Sgg - sc * (2 * C2 * SM)| ≤ η * sc)
    (hSS : mf - η ≤ SM) (hMX : |Sfg| ≤ η * sc) (hCC : |cent| ≤ A * sE + B * mE + η * N)
    (hsE : sE ≤ (s' + η) * N) (hmE : mE ≤ (m' + η) * N) (hpc : pc = A * s' + B * m') :
    (2 * C2 * mf - pc - 8 * η) * sc ≤ T := by
  subst hsc hT hpc
  have hsc0 : 0 ≤ N * l4 := mul_nonneg hN hl4
  have a1 : N * l4 * (2 * C2 * (mf - η)) ≤ N * l4 * (2 * C2 * SM) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hsc0
  have a2 : -(η * (N * l4)) ≤ Sgg - N * l4 * (2 * C2 * SM) := (abs_le.mp hMM).1
  have a3 : -(η * (N * l4)) ≤ Sfg := (abs_le.mp hMX).1
  have a4 : -(A * sE + B * mE + η * N) ≤ cent := (abs_le.mp hCC).1
  have a5 : l4 * (-(A * sE + B * mE + η * N)) ≤ l4 * cent := mul_le_mul_of_nonneg_left a4 hl4
  have a6 : A * sE ≤ A * ((s' + η) * N) := mul_le_mul_of_nonneg_left hsE hA
  have a7 : B * mE ≤ B * ((m' + η) * N) := mul_le_mul_of_nonneg_left hmE hB
  have a8 : l4 * (A * sE + B * mE) ≤ l4 * (A * ((s' + η) * N) + B * ((m' + η) * N)) :=
    mul_le_mul_of_nonneg_left (by linarith) hl4
  have a9 : N * l4 * (2 * C2 * η) ≤ N * l4 * (2 * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hsc0
  have a10 : N * l4 * ((A + B) * η) ≤ N * l4 * η :=
    mul_le_mul_of_nonneg_left (by nlinarith) hsc0
  have hη0 : 0 ≤ N * l4 * η := mul_nonneg hsc0 hη
  nlinarith
lemma kapOf_sq (N : ℕ) : kapOf N ^ 2 = kap ^ 2 := by
  unfold kapOf; split_ifs <;> ring
lemma sameConstant_kapOf (N : ℕ) : sameConstant (kapOf N) = sameConstant kap := by
  unfold sameConstant; rw [kapOf_sq]
lemma mixConstant_kapOf (N : ℕ) : mixConstant (kapOf N) = mixConstant kap := by
  unfold mixConstant; rw [kapOf_sq]
lemma deg_designK4 : ∀ mc ∈ designK4, mc.1.deg ≤ 4 := by
  simp [designK4, Mono.deg]
lemma deg_mirror : ∀ mc ∈ mirror designK4, mc.1.deg ≤ 4 := by
  intro mc h
  unfold mirror at h
  obtain ⟨mc', hmc', rfl⟩ := List.mem_map.mp h
  have := deg_designK4 mc' hmc'
  unfold Mono.deg Mono.swap at *
  simp only
  omega
lemma deg_designOf (N : ℕ) : ∀ mc ∈ designOf N, mc.1.deg ≤ 4 := by
  unfold designOf
  split_ifs
  · exact deg_mirror
  · exact deg_designK4
lemma kap_sq_le : kap ^ 2 ≤ 1 := by norm_num [kap]
lemma neg_kap_sq_le : (-kap) ^ 2 ≤ 1 := by norm_num [kap]
lemma prime_power_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤ η * (Y X : ℝ) := by
  obtain ⟨X₆, -, hX₆⟩ := ps_log_budget_of (4 / η) (1 / 2) 2 (by norm_num)
  filter_upwards [eventually_ge_atTop X₆] with X hX₆'
  have hb := hX₆ X hX₆'
  rw [abs_of_pos (by positivity : (0 : ℝ) < 4 / η), div_mul_eq_mul_div,
    div_le_iff₀ hη, ← Real.sqrt_eq_rpow] at hb
  have hx0 : 0 ≤ x X := by unfold x; positivity
  have hN := PowerSavingGap.cast_Y X
  have hsq := PowerSavingGap.sqrt_Y_le X
  have hlog0 : 0 ≤ Real.log (Y X : ℝ) := Real.log_natCast_nonneg _
  have hlogL : Real.log (Y X : ℝ) ≤ L X := by
    rw [hN]
    unfold L
    linarith
  have hlog2 : Real.log (Y X : ℝ) ^ 2 ≤ L X ^ 2 := pow_le_pow_left₀ hlog0 hlogL 2
  have hsx : Real.sqrt (x X) * Real.sqrt (x X) = x X := Real.mul_self_sqrt hx0
  have hs0 := Real.sqrt_nonneg (x X)
  have h1 : 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤
      4 * (2 * Real.sqrt (x X)) * L X ^ 2 := by
    have := mul_le_mul hsq hlog2 (sq_nonneg _) (by positivity)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hb hs0
  have h3 : Real.sqrt (x X) * (Real.sqrt (x X) * η) = x X * η := by
    rw [← mul_assoc, hsx]
  calc 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2
      ≤ 4 * (2 * Real.sqrt (x X)) * L X ^ 2 := h1
    _ = 2 * (Real.sqrt (x X) * (4 * L X ^ 2)) := by ring
    _ ≤ 2 * (Real.sqrt (x X) * (Real.sqrt (x X) * η)) := by linarith
    _ = η * (Y X : ℝ) := by rw [h3, hN]; ring
lemma main_X (hcut : lk_cutoff) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (hcert : lk4_certificate) (hseries : lk4_signed_series)
    (H : DirichletLZerosOnLine) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (margin4 (cls (Y X)) - ε) * scale (Y X) ≤ TW (Y X) := by
  obtain ⟨F, hpos, hswap, hcw, hmaj⟩ := hcert
  have hout : lk4_outside_mass F := lk4_outside_mass_of hpos lk4_mass_gen_of
    (lk4_bad_measure_of hpos hcw) (lk4_row_majorant_of hpos (lk4_block_deviation_of hpos hcw))
    lk4_model_gap_of
  have hcc := lk4_centered_cost_of hmaj hswap hout
  have hpair := lk4_pair_energy_of hcut htwin hsum harith H (lk4_pair_bound3_closed H)
  have hmm := lk4_model_main_of harith hcut htwin
  have hmx := lk4_mixed_of hcut htwin H
  set η := ε / 8 with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [hmm kap designK4 deg_designK4 η hη0,
    hmm (-kap) designK4 deg_designK4 η hη0, hmm (-kap) (mirror designK4) deg_mirror η hη0,
    hmx kap designK4 deg_designK4 η hη0, hmx (-kap) designK4 deg_designK4 η hη0,
    hmx (-kap) (mirror designK4) deg_mirror η hη0, hcc H η hη0,
    hpair kap kap_sq_le η hη0, hpair (-kap) neg_kap_sq_le η hη0,
    LinnikAssembly.tendsto_Y.eventually (hseries η hη0),
    LinnikAssembly.tendsto_Y.eventually (hcut.1.eventually_ge_atTop 1)]
    with X hM1 hM2 hM3 hX1 hX2 hX3 hCC hP1 hP2 hSS hl
  dsimp only at hM1 hM2 hM3 hX1 hX2 hX3 hCC
  have hev : Even (Y X) := ⟨X, by unfold Y; ring⟩
  have hSS' := hSS hev
  have hMM : |signedPat (designOf (Y X)) (Y X)
      (pat (gW (kapOf (Y X)) X) (gW (kapOf (Y X)) X) (Y X)) - scale (Y X) *
        (2 * C₂ * signedMean4 (kapOf (Y X)) (designOf (Y X)) (Y X))| ≤ η * scale (Y X) ∧
      |signedPat (designOf (Y X)) (Y X)
        (pat (fW (kapOf (Y X)) X) (gW (kapOf (Y X)) X) (Y X))| ≤ η * scale (Y X) := by
    unfold kapOf designOf
    by_cases h2 : Y X % 3 = 2
    · rw [if_pos h2, if_neg (by omega)]; exact ⟨hM1, hX1⟩
    · rw [if_neg h2]
      by_cases h1 : Y X % 3 = 1
      · rw [if_pos h1]; exact ⟨hM3, hX3⟩
      · rw [if_neg h1]; exact ⟨hM2, hX2⟩
  have hPE : sameEnergy (kapOf (Y X)) X ≤ (sameConstant kap + η) * (Y X : ℝ) ∧
      mixEnergy (kapOf (Y X)) X ≤ (mixConstant kap + η) * (Y X : ℝ) := by
    have hs := sameConstant_kapOf (Y X)
    have hm := mixConstant_kapOf (Y X)
    unfold kapOf at hs hm ⊢
    split_ifs with h
    · rw [if_pos h] at hs hm; exact hP1
    · rw [if_neg h] at hs hm; rw [← hs, ← hm]; exact hP2
  have hexp := lk4_expansion_of X (kapOf (Y X)) (designOf (Y X)) (by omega) (deg_designOf _)
  dsimp only at hexp
  have hC2 : 0 ≤ C₂ := by linarith [htwin.2.1]
  have hC21 : C₂ ≤ 1 := by linarith [htwin.2.2.1]
  have key := assembly_arith4 (sc := scale (Y X)) (l4 := ((ell (Y X) : ℕ) : ℝ) ^ 4)
    (N := ((Y X : ℕ) : ℝ)) (C2 := C₂) (mf := mainFloor4 (cls (Y X)))
    (A := majA) (B := majB) (η := η)
    (by unfold scale; rfl) (by positivity) (Nat.cast_nonneg _) hC2 hC21
    (by norm_num [majA]) (by norm_num [majB]) (by norm_num [majA, majB]) hη0.le
    hexp hMM.1 hSS' hMM.2 hCC hPE.1 hPE.2 rfl
  have hm : margin4 (cls (Y X)) = 2 * C₂ * mainFloor4 (cls (Y X)) - pairCost4 := rfl
  rw [hm]
  unfold TW
  rw [show ε = 8 * η by rw [hη]; ring]
  exact key
lemma margin_cls (htwin : lk_twin) (hsum : lk_order_sum) (N : ℕ) :
    1 / 100 < margin4 (cls N) := by
  have h := lk4_margin_of htwin hsum (lk4_sigma_odd_of hsum)
  unfold cls
  split_ifs
  · exact h.1
  · exact h.2
lemma explicit_X (hcut : lk_cutoff) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (hcert : lk4_certificate) (hseries : lk4_signed_series)
    (H : DirichletLZerosOnLine) :
    ∀ᶠ X : ℕ in atTop, (5 / 1000 : ℝ) * scale (Y X) ≤ primeCount (Y X) 4 := by
  filter_upwards [main_X hcut htwin hsum harith hcert hseries H (ε := 1 / 1000) (by norm_num),
    prime_power_small (η := 1 / 1000) (by norm_num),
    LinnikAssembly.tendsto_Y.eventually (hcut.1.eventually_ge_atTop 1),
    eventually_ge_atTop 1] with X hmain hsmall hl hX1
  have hY1 : 1 ≤ Y X := by unfold Y; omega
  obtain ⟨-, hPP⟩ := lk_prime_powers_of (Y X) hY1
  have hcount := lk4_count_le_of (Y X) (by omega)
  have hmar := margin_cls htwin hsum (Y X)
  have hsc0 : 0 ≤ scale (Y X) := by unfold scale; positivity
  have hl4 : (0 : ℝ) ≤ (ell (Y X) : ℝ) ^ 4 := by positivity
  have hpp : (ell (Y X) : ℝ) ^ 4 * 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 ≤
      1 / 1000 * scale (Y X) := by
    unfold scale
    have := mul_le_mul_of_nonneg_left hsmall hl4
    nlinarith
  have h1 : (9 / 1000 : ℝ) * scale (Y X) ≤ TW (Y X) := by
    have : (9 / 1000 : ℝ) * scale (Y X) ≤ (margin4 (cls (Y X)) - 1 / 1000) * scale (Y X) :=
      mul_le_mul_of_nonneg_right (by linarith) hsc0
    linarith
  nlinarith
end Linnik4Assembly
open Linnik4Assembly
theorem lk4_quantitative_of (hcut : lk_cutoff) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (hcert : lk4_certificate) (hseries : lk4_signed_series) :
    lk4_quantitative := by
  intro H
  refine ⟨fun ε hε => eventually_even_of_Y' (P := fun N => (margin4 (cls N) - ε) * scale N ≤ TW N)
    (main_X hcut htwin hsum harith hcert hseries H hε), ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_even_of_Y' (P := fun N => (5 / 1000 : ℝ) * scale N ≤ primeCount N 4)
      (explicit_X hcut htwin hsum harith hcert hseries H))
  exact ⟨N₀, fun N hN hev => hN₀ N hN hev⟩
theorem lk4_target_of (hcut : lk_cutoff) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (hcert : lk4_certificate) (hseries : lk4_signed_series) :
    lk4_target := by
  intro H
  obtain ⟨N₁, hN₁⟩ := (lk4_quantitative_of hcut htwin hsum harith hcert hseries H).2
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hcut.1.eventually_ge_atTop 1)
  refine ⟨max (max N₁ N₂) 1, fun N hN hev => ?_⟩
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hbound := hN₁ N hN₁' hev
  have hell : 1 ≤ ell N := hN₂ N hN₂'
  have hscale : 0 < scale N := by
    unfold scale
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN1
    have h2 : (0 : ℝ) < ell N := by exact_mod_cast hell
    positivity
  have hpos : primeCount N 4 ≠ 0 :=
    (lt_of_lt_of_le (mul_pos (by norm_num) hscale) hbound).ne'
  unfold primeCount tuples at hpos
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hpos
  unfold primeWeight at ht
  obtain ⟨p, hp⟩ := nonempty_of_sum_ne_zero ht
  rw [mem_filter, mem_Icc] at hp
  obtain ⟨⟨hp1, hpn⟩, hpp, hqp⟩ := hp
  refine ⟨p, N - powSum t - p, (t 0).val + 1, (t 1).val + 1, (t 2).val + 1, (t 3).val + 1,
    hpp, hqp, by omega, by omega, by omega, by omega, ?_⟩
  have hsum4 : powSum t = 2 ^ ((t 0).val + 1) + 2 ^ ((t 1).val + 1) + 2 ^ ((t 2).val + 1) +
      2 ^ ((t 3).val + 1) := by
    unfold powSum
    rw [Fin.sum_univ_four]
  generalize 2 ^ ((t 0).val + 1) = a at hsum4 ⊢
  generalize 2 ^ ((t 1).val + 1) = b at hsum4 ⊢
  generalize 2 ^ ((t 2).val + 1) = c at hsum4 ⊢
  generalize 2 ^ ((t 3).val + 1) = d at hsum4 ⊢
  generalize powSum t = s at hsum4 hpn ⊢
  omega
end
end Goldbach
end
