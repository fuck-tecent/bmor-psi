import Mathlib
import Main
import Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelException.HyperbolaBound
import Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelException.AbelContinuation
import Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelException.PolyaVinogradovPrim

/-!
Proof of `Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelException`.

Under GRH (`LFunction_eq_zero_re_of_isPrimitive` from `Main`), no primitive Dirichlet L-function
has real zeros in `(1/2, 1)`. Combining the self-contained Mellin/Abel continuation
(`AbelContinuation`), primitive Polya-Vinogradov bound (`PolyaVinogradovPrim`), and explicit
hyperbola bound (`HyperbolaBound`) gives `L(1, χ) > 0.655 * ε * q^(-ε)` with no exceptional
character needed.
-/

namespace Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionMain

open Filter Topology Complex Finset
open Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionAux
open scoped BigOperators

noncomputable section

lemma abel_real_helper {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hneg : ∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1)
    {s : ℝ} (hs : 0 < s) :
    letI : NeZero q := ⟨by omega⟩
    let ψ := toDirichletChar hq h1 hmul hper hzero
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ) ^ s)
      Filter.atTop (nhds (ψ.LFunction (s : ℂ)).re) ∧
    (ψ.LFunction (s : ℂ)).im = 0 := by
  have : NeZero q := ⟨by omega⟩
  set ψ := toDirichletChar hq h1 hmul hper hzero
  have hψ : ψ ≠ 1 := toDirichletChar_ne_one hq h1 hmul hper hzero hneg
  have htendC := abel_dirichlet_complex ψ hψ (s := (s : ℂ)) (by simpa using hs)
  have hcast_eq : ∀ N : ℕ,
      (∑ k ∈ Finset.Icc 1 N, ((k : ℂ) ^ (-(s : ℂ))) * ψ (k : ZMod q)) =
        ((∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ) ^ s : ℝ) : ℂ) := by
    intro N
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show ψ (n : ZMod q) = (χ n : ℂ) from toDirichletChar_natCast hq h1 hmul hper hzero n,
      Complex.cpow_neg, Complex.ofReal_div, Complex.ofReal_cpow n.cast_nonneg,
      Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]
  have htendR : Filter.Tendsto
      (fun N : ℕ => ((∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ) ^ s : ℝ) : ℂ))
      Filter.atTop (nhds (ψ.LFunction (s : ℂ))) :=
    htendC.congr hcast_eq
  refine ⟨?_, ?_⟩
  · have hre := (Complex.continuous_re.tendsto _).comp htendR
    simpa [Function.comp_def] using hre
  · have him := (Complex.continuous_im.tendsto _).comp htendR
    have h0 : Filter.Tendsto
        (Complex.im ∘ fun N : ℕ => ((∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ) ^ s : ℝ) : ℂ))
        Filter.atTop (nhds (0 : ℝ)) := by
      refine tendsto_const_nhds.congr fun N => ?_
      simp
    exact tendsto_nhds_unique him h0

lemma polya_vinogradov_real_helper {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hprim : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ q →
      ∃ a b : ℕ, Nat.Coprime a q ∧ Nat.Coprime b q ∧ Nat.mod a d = Nat.mod b d ∧ χ a ≠ χ b)
    (M N : ℕ) :
    |∑ n ∈ Finset.Icc (M + 1) (M + N), χ n| ≤
      2 * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  have : NeZero q := ⟨by omega⟩
  have hprim' := toDirichletChar_isPrimitive hq h1 hmul hper hzero hprim
  have hPV := polya_vinogradov_primitive_local (by omega : 2 ≤ q) hprim' M N
  have hsum_eq : (∑ n ∈ Finset.Icc (M + 1) (M + N),
      toDirichletChar hq h1 hmul hper hzero (n : ZMod q)) =
      ((∑ n ∈ Finset.Icc (M + 1) (M + N), χ n : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact toDirichletChar_natCast hq h1 hmul hper hzero n
  rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs] at hPV
  exact hPV

end

end Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionMain

theorem Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelException : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 2 →
  ∃ (q0 : ℕ) (χ0 : ℕ → ℝ),
    ∀ q : ℕ, max (Real.exp (1 / ε)) (Real.exp 12) ≤ (q : ℝ) →
      ∀ χ : ℕ → ℝ,
        χ 1 = 1 →
        (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
        (∀ n : ℕ, χ (n + q) = χ n) →
        (∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1) →
        (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
        (∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1) →
        (∀ d : ℕ, 1 ≤ d → d < q → d ∣ q →
          ∃ a b : ℕ, Nat.Coprime a q ∧ Nat.Coprime b q ∧ a % d = b % d ∧ χ a ≠ χ b) →
        (q ≠ q0 ∨ ∃ n : ℕ, χ n ≠ χ0 n) →
        ∀ L : ℝ,
          Filter.Tendsto
            (fun N : ℕ => Finset.sum (Finset.Icc 1 N) (fun n => χ n / (n : ℝ)))
            Filter.atTop (nhds L) →
          ((655 : ℝ) / 1000) * ε * ((q : ℝ) ^ (-ε)) < L) := by
  intro ε hε0 hε1
  refine ⟨0, fun _ => 0, ?_⟩
  intro q hq χ h1 hmul hper hpm hzero hneg hprim _ L hL
  have hq_exp12 : Real.exp 12 ≤ (q : ℝ) := le_trans (le_max_right _ _) hq
  have h13 : (13 : ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
  have h3r : (3 : ℝ) ≤ (q : ℝ) := by linarith
  have hq3 : 3 ≤ q := by exact_mod_cast h3r
  have : NeZero q := ⟨by omega⟩
  have hprim_psi :=
    Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionAux.toDirichletChar_isPrimitive
      hq3 h1 hmul hper hzero hprim
  have hPV :=
    Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionMain.polya_vinogradov_real_helper
      hq3 h1 hmul hper hzero hprim
  have habel : ∀ s : ℝ, 0 < s →
      Filter.Tendsto (fun N : ℕ => Finset.sum (Finset.Icc 1 N) (fun n => χ n / (n : ℝ) ^ s))
        Filter.atTop
        (nhds ((Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionAux.toDirichletChar
          hq3 h1 hmul hper hzero).LFunction (s : ℂ)).re) ∧
      ((Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionAux.toDirichletChar
        hq3 h1 hmul hper hzero).LFunction (s : ℂ)).im = 0 :=
    fun s hs =>
      Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionMain.abel_real_helper
        hq3 h1 hmul hper hzero hneg hs
  have hnozero : ∀ x : ℝ, (1 / 2 : ℝ) < x → x < 1 →
      (Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionAux.toDirichletChar
        hq3 h1 hmul hper hzero).LFunction (x : ℂ) ≠ 0 := by
    intro x hx0 hx1 hz
    have hre := LFunction_eq_zero_re_of_isPrimitive q _ hprim_psi (x : ℂ)
      (by simpa using (by linarith : (0 : ℝ) < x)) (by simpa using hx1) hz
    have hre' : x = 1 / 2 := by simpa using hre
    linarith
  exact Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionAux.tatuzawa_of_no_real_zeros
    hε0 hε1 hq h1 hmul hper hpm hzero hneg hq3 hPV habel hnozero hL
