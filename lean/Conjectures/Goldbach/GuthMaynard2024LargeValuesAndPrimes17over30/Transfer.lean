import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.Chebyshev

open scoped BigOperators
namespace GMEndpoint

lemma phase_star (n : ℕ) (hn : 0 < n) (t : ℝ) :
    star (Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))) =
      ((n : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn)),
    ← Complex.ofReal_log (by positivity)]
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

lemma phase_norm (n : ℕ) (t : ℝ) :
    ‖Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Real.exp_zero]

 theorem endpoint_bound (N : ℕ) (b : ℕ → ℂ) (t : ℝ) (hN : 1 ≤ N)
    (hb : ∀ n ∈ Finset.Icc N (2*N), ‖b n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc N (2*N), b n * Complex.exp (Complex.I * ((t * Real.log (n:ℝ):ℝ):ℂ))‖ ≤
    1 + ‖∑ n ∈ Finset.Icc (N+1) (2*N), star (b n) * ((n:ℝ):ℂ)^(-(t:ℂ)*Complex.I)‖ := by
  let f : ℕ → ℂ := fun n => b n * Complex.exp (Complex.I * ((t * Real.log (n:ℝ):ℝ):ℂ))
  have hs : Finset.Icc N (2*N) = insert N (Finset.Icc (N+1) (2*N)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : N ∉ Finset.Icc (N+1) (2*N) := by simp
  have ht : (∑ n ∈ Finset.Icc (N+1) (2*N), star (b n) * ((n:ℝ):ℂ)^(-(t:ℂ)*Complex.I)) =
      star (∑ n ∈ Finset.Icc (N+1) (2*N), f n) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [f]
    rw [map_mul]
    congr 1
    exact (phase_star n (by have := (Finset.mem_Icc.mp hn).1; omega) t).symm
  change ‖∑ n ∈ Finset.Icc N (2*N), f n‖ ≤ _
  rw [hs, Finset.sum_insert hn, ht, norm_star]
  have hf : ‖f N‖ ≤ 1 := by
    dsimp [f]
    rw [norm_mul, phase_norm, mul_one]
    exact hb N (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  exact (norm_add_le _ _).trans (add_le_add hf le_rfl)

theorem one_bound (b : ℕ → ℂ) (t : ℝ)
    (hb : ∀ n ∈ Finset.Icc 1 (2*1), ‖b n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc 1 (2*1), b n * Complex.exp (Complex.I * ((t * Real.log (n:ℝ):ℝ):ℂ))‖ ≤ 2 := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (2*1), ‖b n * Complex.exp (Complex.I * ((t * Real.log (n:ℝ):ℝ):ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 (2*1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, phase_norm, mul_one]
      exact hb n hn
    _ = 2 := by norm_num

end GMEndpoint

open Finset
namespace LargeValuesTransfer
noncomputable section
lemma packing {R : ℕ} {T δ : ℝ} {t : Fin R → ℝ}
    (hT : 0 ≤ T) (hδ : 0 < δ) (hI : ∀ i, t i ∈ Set.Icc 0 T) (hS : ∀ i j, i ≠ j → δ ≤ |t i - t j|) :
    (R : ℝ) ≤ T / δ + 1 := by
  let f : Fin R → ℕ := fun i => Nat.floor (t i / δ)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hsep := hS i j hne
    have hi0 : 0 ≤ t i / δ := div_nonneg (hI i).1 hδ.le
    have hj0 : 0 ≤ t j / δ := div_nonneg (hI j).1 hδ.le
    have hfi1 : (f i : ℝ) ≤ t i / δ := Nat.floor_le hi0
    have hfi2 : t i / δ < (f i : ℝ) + 1 := Nat.lt_floor_add_one (t i / δ)
    have hfj1 : (f j : ℝ) ≤ t j / δ := Nat.floor_le hj0
    have hfj2 : t j / δ < (f j : ℝ) + 1 := Nat.lt_floor_add_one (t j / δ)
    have hfeq : (f i : ℝ) = (f j : ℝ) := by exact_mod_cast hij
    have hdiff : |t i / δ - t j / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiv : |t i - t j| / δ < 1 := by
      rwa [← sub_div, abs_div, abs_of_pos hδ] at hdiff
    have : |t i - t j| < δ := (div_lt_one hδ).mp hdiv
    linarith
  let M : ℕ := Nat.floor (T / δ) + 1
  have hmaps : ∀ i : Fin R, f i ∈ Finset.range M := by
    intro i
    rw [Finset.mem_range]
    have hle : t i / δ ≤ T / δ := div_le_div_of_nonneg_right (hI i).2 hδ.le
    have hfl : f i ≤ Nat.floor (T / δ) := Nat.floor_mono hle
    omega
  have hcard : R ≤ M := by
    have h1 : (Finset.univ.image f).card ≤ (Finset.range M).card :=
      Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hmaps i)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      Finset.card_range] at h1
    exact h1
  have hM : (M : ℝ) ≤ T / δ + 1 := by
    have hfl : (Nat.floor (T / δ) : ℝ) ≤ T / δ := Nat.floor_le (div_nonneg hT hδ.le)
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith
  exact le_trans (by exact_mod_cast hcard) hM



def quantity (N V T : ℝ) : ℝ := N^2/V^2 + N^((18:ℝ)/5)/V^4 + T*N^((12:ℝ)/5)/V^4

lemma quantity_nonneg {N V T : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) :
    0 ≤ quantity N V T := by unfold quantity; positivity

lemma quantity_half {N V T : ℝ} (_hN : 0 ≤ N) (hV : 0 < V) (_hT : 0 ≤ T) :
    quantity N (V/2) T ≤ 16 * quantity N V T := by
  unfold quantity
  have h : 0 ≤ N^2 / V^2 := by positivity
  field_simp
  nlinarith [sq_nonneg N, sq_nonneg V]

lemma scalar_transfer (ε C N R T V : ℝ) (he : 0 < ε) (hC : 0 < C)
    (hN : 1 ≤ N) (hT : 2 ≤ T) (hV : 0 < V) (hpack : R ≤ T+1)
    (hlarge : 2 < V → R ≤ C * (N*T)^(ε/2) * quantity N (V/2) T) :
    R ≤ (16*C+32) * (T+N)^ε * quantity N V T := by
  have hn : 0 ≤ N := by linarith
  have ht : 0 ≤ T := by linarith
  have hq := quantity_nonneg (V := V) hn ht
  have hfac : 1 ≤ (T+N)^ε := Real.one_le_rpow (by linarith) he.le
  by_cases hv : V ≤ 2
  · have hn12 : 1 ≤ N^((12:ℝ)/5) := Real.one_le_rpow hN (by norm_num)
    have hv4 : V^4 ≤ 16 := by
      calc V^4 ≤ (2:ℝ)^4 := pow_le_pow_left₀ hV.le hv 4
           _ = 16 := by norm_num
    have hterm : T/16 ≤ T*N^((12:ℝ)/5)/V^4 := by
      apply (le_div_iff₀ (by positivity : 0 < V^4)).mpr
      nlinarith [mul_nonneg ht (sub_nonneg.mpr hn12)]
    have hqterm : T*N^((12:ℝ)/5)/V^4 ≤ quantity N V T := by
      unfold quantity
      have : 0 ≤ N^((18:ℝ)/5)/V^4 := by positivity
      have : 0 ≤ N^2/V^2 := by positivity
      linarith
    have hbase : R ≤ 32*quantity N V T := by linarith
    have hcoef : 32 ≤ (16*C+32)*(T+N)^ε := by nlinarith
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoef hq)
  · have hgrowth : (N*T)^(ε/2) ≤ (T+N)^ε := by
      calc (N*T)^(ε/2) ≤ ((T+N)^2)^(ε/2) :=
          Real.rpow_le_rpow (mul_nonneg hn ht) (by nlinarith [sq_nonneg (T-N)]) (by positivity)
        _ = (T+N)^ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ T+N)]
          congr 1
          ring
    have h1 := hlarge (lt_of_not_ge hv)
    have hh := quantity_half hn hV ht
    have hqhalf := quantity_nonneg (V := V/2) hn ht
    calc R ≤ C*(N*T)^(ε/2)*quantity N (V/2) T := h1
      _ ≤ C*(T+N)^ε*(16*quantity N V T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgrowth hC.le) hh hqhalf (by positivity)
      _ ≤ (16*C+32)*(T+N)^ε*quantity N V T := by
        have := mul_nonneg (show 0 ≤ (T+N)^ε by positivity) hq
        nlinarith

def OldBound : Prop :=
(∀ ε : ℝ, 0 < ε → ∃ C_GM : ℝ, 0 < C_GM ∧
      ∀ (N R : ℕ) (T V : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ),
        2 ≤ N → 2 ≤ T → 0 < V →
        (∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖a n‖ ≤ 1) →
        (∀ i : Fin R, t i ∈ Set.Icc 0 T) →
        (∀ i j : Fin R, i ≠ j → 1 ≤ |t i - t j|) →
        (∀ i : Fin R, V ≤ ‖Finset.sum (Finset.Icc (N + 1) (2 * N))
          (fun n => a n * ((n : ℝ) : ℂ) ^ (-(t i : ℂ) * Complex.I))‖) →
        (R : ℝ) ≤ C_GM * ((N : ℝ) * T) ^ ε *
          ((N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ ((18 : ℝ) / 5) / V ^ 4 +
            T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4))

def NewBound : Prop :=
(∀ (ε : ℝ), 0 < ε →
  ∃ C_gm : ℝ, 0 < C_gm ∧
    ∀ (N R : ℕ) (T V : ℝ) (b : ℕ → ℂ) (t : Fin R → ℝ),
      1 ≤ N → 2 ≤ T → 0 < V →
      (∀ n ∈ Finset.Icc N (2 * N), ‖b n‖ ≤ 1) →
      (∀ r : Fin R, 0 ≤ t r ∧ t r ≤ T) →
      (∀ r₁ r₂ : Fin R, r₁ ≠ r₂ → 1 ≤ |t r₁ - t r₂|) →
      (∀ r : Fin R,
        V ≤ ‖∑ n ∈ Finset.Icc N (2 * N),
          b n * Complex.exp (Complex.I * (((t r * Real.log (n : ℝ)) : ℝ) : ℂ))‖) →
      (R : ℝ) ≤
        C_gm * ((T + (N : ℝ)) ^ ε) *
          (((N : ℝ) ^ 2) * (V ^ (-(2 : ℝ))) +
           ((N : ℝ) ^ ((18 : ℝ) / 5)) * (V ^ (-(4 : ℝ))) +
           T * ((N : ℝ) ^ ((12 : ℝ) / 5)) * (V ^ (-(4 : ℝ)))))

theorem transfer
    (hgm : OldBound)
    (hend : ∀ (N : ℕ) (b : ℕ → ℂ) (t : ℝ), 1 ≤ N →
      (∀ n ∈ Icc N (2*N), ‖b n‖ ≤ 1) →
      ‖∑ n ∈ Icc N (2*N), b n * Complex.exp (Complex.I * (((t * Real.log (n:ℝ)):ℝ):ℂ))‖ ≤
      1 + ‖∑ n ∈ Icc (N+1) (2*N), star (b n) * ((n:ℝ):ℂ)^(-(t:ℂ)*Complex.I)‖)
    (hone : ∀ (b : ℕ → ℂ) (t : ℝ),
      (∀ n ∈ Icc 1 (2*1), ‖b n‖ ≤ 1) →
      ‖∑ n ∈ Icc 1 (2*1), b n * Complex.exp (Complex.I * (((t * Real.log (n:ℝ)):ℝ):ℂ))‖ ≤ 2) :
    NewBound := by
  intro ε he
  obtain ⟨C,hC,hbound⟩ := hgm (ε/2) (by positivity)
  refine ⟨16*C+32, by positivity, ?_⟩
  intro N R T V b t hN hT hV hb ht hsep hfull
  have hp : (R:ℝ) ≤ T+1 := by
    simpa using packing (T := T) (δ := 1) (by linarith) zero_lt_one ht hsep
  have hraw := scalar_transfer ε C N R T V he hC (by exact_mod_cast hN) hT hV hp
  have hlarge : 2 < V → (R:ℝ) ≤ C*((N:ℝ)*T)^(ε/2)*quantity N (V/2) T := by
    intro hv2
    by_cases hr : R = 0
    · subst R
      simp only [Nat.cast_zero]
      exact mul_nonneg (by positivity) (quantity_nonneg (by positivity) (by linarith))
    have hn2 : 2 ≤ N := by
      by_contra hn
      have hn1 : N=1 := by omega
      subst N
      have hi : 0 < R := Nat.pos_of_ne_zero hr
      have hl := hfull ⟨0,hi⟩
      have hu := hone b (t ⟨0,hi⟩) hb
      linarith
    have htail : ∀ r : Fin R, V/2 ≤ ‖∑ n ∈ Icc (N+1) (2*N),
        star (b n) * ((n:ℝ):ℂ)^(-(t r:ℂ)*Complex.I)‖ := by
      intro r
      have := hend N b (t r) hN hb
      have := hfull r
      linarith
    exact hbound N R T (V/2) (fun n => star (b n)) t hn2 hT (by positivity)
      (fun n hn => by rw [norm_star]; exact hb n (mem_Icc.mpr ⟨by have := (mem_Icc.mp hn).1; omega, (mem_Icc.mp hn).2⟩))
      ht hsep htail
  have h := hraw hlarge
  simpa only [quantity, Real.rpow_neg hV.le, Real.rpow_ofNat, div_eq_mul_inv] using h

end
end LargeValuesTransfer

open Filter
namespace PsiTail

lemma log_bound (A s : ℝ) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ A ≤ x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop A hs).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hx hx1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) A),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) s), one_mul] using hx

lemma point_tail (ψ : ℝ → ℝ)
    (hψ : ∀ t : ℝ, 30000 ≤ t → |ψ t-t| ≤ Real.sqrt t * Real.log t ^ 2 / (8*Real.pi)) :
    ∀ᶠ t : ℝ in atTop, |ψ t-t| ≤ t ^ (8/15:ℝ) := by
  filter_upwards [log_bound 2 (1/30) (by norm_num), eventually_ge_atTop (30000:ℝ)] with t ht ht0
  have htpos : 0 < t := by linarith
  have hpi : (1:ℝ) ≤ 8*Real.pi := by linarith [Real.two_le_pi]
  calc |ψ t-t| ≤ Real.sqrt t * Real.log t ^ 2 / (8*Real.pi) := hψ t ht0
    _ ≤ Real.sqrt t * Real.log t ^ 2 := div_le_self (by positivity) hpi
    _ ≤ Real.sqrt t * t ^ (1/30:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg t)
      simpa only [Real.rpow_two] using ht
    _ = t ^ (8/15:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add htpos]
      norm_num

 theorem interval_tail (ψ : ℝ → ℝ)
    (hψ : ∀ t : ℝ, 30000 ≤ t → |ψ t-t| ≤ Real.sqrt t * Real.log t ^ 2 / (8*Real.pi))
    (ε A : ℝ) (hε : 0 < ε) (_hA : 0 < A) :
    ∃ X : ℝ, 3 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ y : ℝ,
      x ^ ((17:ℝ)/30+ε) ≤ y → y ≤ x →
      |ψ (x+y)-ψ x-y| ≤ 4*y / (Real.log x)^A := by
  have hh := (point_tail ψ hψ).and (log_bound A (1/30) (by norm_num))
  obtain ⟨X, hX⟩ := eventually_atTop.1 hh
  refine ⟨max 3 X, le_max_left _ _, ?_⟩
  intro x hx y hyl hyu
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have hxpwr : 0 < x ^ ((17:ℝ)/30+ε) := Real.rpow_pos_of_pos hxp _
  have hyp : 0 < y := hxpwr.trans_le hyl
  have hxx : X ≤ x := (le_max_right _ _).trans hx
  have hpoint := (hX x hxx).1
  have hpoint' := (hX (x+y) (by linarith)).1
  have hlog := (hX x hxx).2
  have hpow : (x+y) ^ (8/15:ℝ) ≤ 2 * x ^ (8/15:ℝ) := by
    calc (x+y) ^ (8/15:ℝ) ≤ (2*x) ^ (8/15:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2:ℝ) ^ (8/15:ℝ) * x ^ (8/15:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * x ^ (8/15:ℝ) := by
        gcongr
        calc (2:ℝ) ^ (8/15:ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one _
  have herr : |ψ (x+y)-ψ x-y| ≤ 3 * x ^ (8/15:ℝ) := by
    calc |ψ (x+y)-ψ x-y| = |(ψ (x+y)-(x+y))-(ψ x-x)| := by congr 1; ring
      _ ≤ |ψ (x+y)-(x+y)| + |ψ x-x| := abs_sub _ _
      _ ≤ (x+y) ^ (8/15:ℝ) + x ^ (8/15:ℝ) := add_le_add hpoint' hpoint
      _ ≤ 3*x ^ (8/15:ℝ) := by linarith
  have hlogpos : 0 < (Real.log x)^A := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  apply (le_div_iff₀ hlogpos).2
  calc |ψ (x+y)-ψ x-y| * (Real.log x)^A ≤ (3*x ^ (8/15:ℝ)) * x ^ (1/30:ℝ) :=
      mul_le_mul herr hlog (le_of_lt hlogpos) (by positivity)
    _ = 3*x ^ (17/30:ℝ) := by rw [mul_assoc, ← Real.rpow_add hxp]; norm_num
    _ ≤ 3*x ^ ((17:ℝ)/30+ε) := by gcongr; linarith
    _ ≤ 4*y := by nlinarith
end PsiTail

namespace GMShortInterval

theorem interval_mass (x y : ℝ) (hy : 0 ≤ y) :
    (∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + y⌋₊, ArithmeticFunction.vonMangoldt n) =
      Chebyshev.psi (x + y) - Chebyshev.psi x := by
  have hfloor := Nat.floor_mono (le_add_of_nonneg_right hy : x ≤ x + y)
  have hI : Finset.Icc (⌊x⌋₊ + 1) ⌊x + y⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  have hs := Finset.sum_union (f := fun n : ℕ => ArithmeticFunction.vonMangoldt n)
    (Finset.Ioc_disjoint_Ioc_of_le (a := 0) (b := ⌊x⌋₊) (c := ⌊x⌋₊) (d := ⌊x+y⌋₊) le_rfl)
  rw [Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hfloor] at hs
  rw [hI, Chebyshev.psi, Chebyshev.psi, hs]
  abel

theorem extend_bound (ε A X C : ℝ) (hε : 0 < ε) (hA : 0 < A) (_hX : 3 ≤ X) (hC : 0 < C)
    (hlarge : ∀ x y : ℝ, X ≤ x → x ^ ((17 : ℝ) / 30 + ε) ≤ y → y ≤ x →
      |Chebyshev.psi (x+y) - Chebyshev.psi x - y| ≤ C * y / (Real.log x) ^ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, 3 ≤ x → x ^ ((17 : ℝ) / 30 + ε) ≤ y → y ≤ x →
      |(∑ n ∈ Finset.Icc (⌊x⌋₊+1) ⌊x+y⌋₊, ArithmeticFunction.vonMangoldt n) - y| ≤
        K * y / (Real.log x) ^ A := by
  let M := Chebyshev.psi (2*X) + X
  let K := max C (M * (Real.log X)^A)
  have hCK : C ≤ K := le_max_left _ _
  have hK : 0 < K := hC.trans_le hCK
  refine ⟨K, hK, ?_⟩
  intro x y hx hy hyx
  have hy1 : 1 ≤ y := (Real.one_le_rpow (by linarith : 1 ≤ x) (by linarith : 0 ≤ (17 : ℝ)/30+ε)).trans hy
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hden : 0 < (Real.log x)^A := Real.rpow_pos_of_pos hlog _
  rw [interval_mass x y hy0]
  by_cases h : X ≤ x
  · exact (hlarge x y h hy hyx).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hy0) hden.le)
  · have hxX : x ≤ X := le_of_not_ge h
    have hyX : y ≤ X := hyx.trans hxX
    have hmass1 := Chebyshev.psi_mono (show x ≤ x+y by linarith)
    have hmass2 := Chebyshev.psi_mono (show x+y ≤ 2*X by linarith)
    have hA0 := Chebyshev.psi_nonneg x
    have hA1 := Chebyshev.psi_nonneg (2*X)
    have herr : |Chebyshev.psi (x+y)-Chebyshev.psi x-y| ≤ M := by
      dsimp [M]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hM : 0 ≤ M := by dsimp [M]; linarith
    have hlogs := Real.rpow_le_rpow hlog.le (Real.log_le_log (by linarith) hxX) hA.le
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ M * (Real.log X)^A := mul_le_mul herr hlogs hden.le hM
      _ ≤ K := le_max_right _ _
      _ ≤ K * y := le_mul_of_one_le_right hK.le hy1

end GMShortInterval

namespace GMShortInterval

theorem from_psi
    (htail : ∀ t : ℝ, 30000 ≤ t → |Chebyshev.psi t-t| ≤ Real.sqrt t * Real.log t ^ 2 / (8*Real.pi))
    (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 3 ≤ x → x ^ ((17 : ℝ) / 30 + ε) ≤ y → y ≤ x →
      |(∑ n ∈ Finset.Icc (⌊x⌋₊+1) ⌊x+y⌋₊, ArithmeticFunction.vonMangoldt n) - y| ≤
        C * y / (Real.log x) ^ A := by
  obtain ⟨X, hX, htail'⟩ := PsiTail.interval_tail Chebyshev.psi htail ε A hε hA
  exact extend_bound ε A X 4 hε hA hX (by norm_num) (fun x y hx => htail' x hx y)

end GMShortInterval
