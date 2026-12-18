import Conjectures.QuantumProblems.SicAllDimensions.P031
import Conjectures.QuantumProblems.SicAllDimensions.P040

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
lemma sicPack_wordCrossed_beta_eq_spacing_index {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ) :
    -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
      fiveTermLatticeArgument γ τ v₁ v₂) =
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ)) *
          (fiveTermLatticeIndex γ v₁ v₂ : ℝ) := by
  rw [fiveTermLatticeArgument_beta_eq h]
  ring
lemma sicPack_wordCrossed_spacing_pos {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) :
    0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ)) := by
  apply div_pos
  · exact sub_pos.mpr h.one_lt_fltDenominator
  · exact mul_pos (by exact_mod_cast h.lowerLeft_pos)
      (by exact_mod_cast finiteDilogOrder_pos h)
lemma sicPack_wordCrossed_width_eq_spacing_mul_order {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) :
    (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) =
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ)) *
          (finiteDilogOrder γ : ℝ) := by
  have hc : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast h.lowerLeft_pos.ne'
  have hN : (finiteDilogOrder γ : ℝ) ≠ 0 := by
    exact_mod_cast (finiteDilogOrder_pos h).ne'
  field_simp
lemma sicPack_wordCrossed_beta_bounds {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ)
    (hv : 1 ≤ fiveTermLatticeIndex γ v₁ v₂ ∧
      fiveTermLatticeIndex γ v₁ v₂ ≤ finiteDilogOrder γ) :
    0 < -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
        fiveTermLatticeArgument γ τ v₁ v₂) ∧
      -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
        fiveTermLatticeArgument γ τ v₁ v₂) ≤
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) := by
  rw [sicPack_wordCrossed_beta_eq_spacing_index h]
  have hs : (0 : ℝ) < (fiveTermLatticeIndex γ v₁ v₂ : ℝ) := by
    exact_mod_cast hv.1
  have hle : (fiveTermLatticeIndex γ v₁ v₂ : ℝ) ≤
      (finiteDilogOrder γ : ℝ) := by exact_mod_cast hv.2
  exact ⟨mul_pos (sicPack_wordCrossed_spacing_pos h) hs,
    (sicPack_wordCrossed_width_eq_spacing_mul_order h).symm ▸
      mul_le_mul_of_nonneg_left hle (sicPack_wordCrossed_spacing_pos h).le⟩
lemma sicPack_wordCrossed_closed_window_arithmetic (a x : ℝ) (N V S : ℤ)
    (ha : 0 < a) (hx₁ : a * (V : ℝ) < x)
    (hx₂ : x < a * ((V : ℝ) + 1))
    (hlo : x ≤ -a * (S : ℝ))
    (hhi : -a * (S : ℝ) ≤ x + a * (N : ℝ)) :
    -N - V ≤ S ∧ S < -V := by
  constructor
  · by_contra hn
    have hS : S ≤ -N - V - 1 := by omega
    have hSR : (S : ℝ) ≤ -(N : ℝ) - V - 1 := by exact_mod_cast hS
    nlinarith [mul_nonneg ha.le
      (show (0 : ℝ) ≤ -(N : ℝ) - V - 1 - S by linarith)]
  · by_contra hn
    have hS : -V ≤ S := by omega
    have hSR : -(V : ℝ) ≤ S := by exact_mod_cast hS
    nlinarith [mul_nonneg ha.le
      (show (0 : ℝ) ≤ (S : ℝ) + V by linarith)]
lemma sicPack_wordCrossed_window_arithmetic (a x : ℝ) (N V S : ℤ)
    (ha : 0 < a) (hx₁ : a * (V : ℝ) < x)
    (hx₂ : x < a * ((V : ℝ) + 1)) :
    (-N - V ≤ S ∧ S < -V) ↔
      x < -a * (S : ℝ) ∧ -a * (S : ℝ) < x + a * (N : ℝ) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hhiR : (S : ℝ) ≤ -(V : ℝ) - 1 := by
      exact_mod_cast (show S ≤ -V - 1 by omega)
    have hloR : -(N : ℝ) - V ≤ S := by exact_mod_cast hlo
    constructor
    · nlinarith [mul_nonneg ha.le
        (show (0 : ℝ) ≤ -(V : ℝ) - 1 - S by linarith)]
    · nlinarith [mul_nonneg ha.le
        (show (0 : ℝ) ≤ (S : ℝ) + N + V by linarith)]
  · rintro ⟨hlo, hhi⟩
    exact sicPack_wordCrossed_closed_window_arithmetic a x N V S ha hx₁ hx₂ hlo.le hhi.le
lemma sicPack_wordCrossed_kernel_mem_window_of_closed_strip {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ m k : ℤ) (x : ℝ)
    (hx₁ : -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
      fiveTermLatticeArgument γ τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
      fiveTermLatticeArgument γ τ v₁ v₂) +
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ)))
    (hm : 0 ≤ m ∧ m < γ 1 0)
    (hlo : x ≤ (fiveTermStripPolePosition γ τ m k).re)
    (hhi : (fiveTermStripPolePosition γ τ m k).re ≤
      x + (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ)) :
    (m, k) ∈ fiveTermWindow γ
      (-(finiteDilogOrder γ : ℤ) - fiveTermLatticeIndex γ v₁ v₂) := by
  let a : ℝ := (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
    ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ))
  have ha : 0 < a := sicPack_wordCrossed_spacing_pos h
  have hβ := sicPack_wordCrossed_beta_eq_spacing_index h v₁ v₂
  have hwidth := sicPack_wordCrossed_width_eq_spacing_mul_order h
  have hpos := fiveTermLatticeArgument_add_mul_eq h m k
  have hpos' : (fiveTermStripPolePosition γ τ m k).re =
      -a * (fiveTermLatticeIndex γ m k : ℝ) := by
    simp only [fiveTermStripPolePosition, Complex.ofReal_re]
    dsimp [a]
    linear_combination hpos
  have hx₁' : a * (fiveTermLatticeIndex γ v₁ v₂ : ℝ) < x := by
    rwa [← hβ]
  have hx₂' : x < a * ((fiveTermLatticeIndex γ v₁ v₂ : ℝ) + 1) := by
    rw [hβ] at hx₂
    convert hx₂ using 1
    ring
  have hw := sicPack_wordCrossed_closed_window_arithmetic a x
    (finiteDilogOrder γ) (fiveTermLatticeIndex γ v₁ v₂)
    (fiveTermLatticeIndex γ m k) ha hx₁' hx₂'
    (by rw [← hpos']; exact hlo)
    (by
      rw [← hpos']
      calc
        _ ≤ x + (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) := hhi
        _ = x + a * (finiteDilogOrder γ : ℝ) := by rw [hwidth])
  apply (mem_fiveTermWindow h _ (m, k)).2
  refine ⟨hm.1, hm.2, hw.1, ?_⟩
  change fiveTermLatticeIndex γ m k <
    -(finiteDilogOrder γ : ℤ) - fiveTermLatticeIndex γ v₁ v₂ +
      (finiteDilogOrder γ : ℤ)
  omega
lemma sicPack_wordCrossed_kernel_mem_window_iff_mem_strip {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ m k : ℤ) (x : ℝ)
    (hx₁ : -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
      fiveTermLatticeArgument γ τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
      fiveTermLatticeArgument γ τ v₁ v₂) +
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ)))
    (hm : 0 ≤ m ∧ m < γ 1 0) :
    (m, k) ∈ fiveTermWindow γ
      (-(finiteDilogOrder γ : ℤ) - fiveTermLatticeIndex γ v₁ v₂) ↔
      x < fiveTermLatticeArgument γ τ m k +
          (m : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) ∧
        fiveTermLatticeArgument γ τ m k +
            (m : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) <
          x + (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) := by
  let a : ℝ := (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
    ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ))
  have ha : 0 < a := sicPack_wordCrossed_spacing_pos h
  have hβ := sicPack_wordCrossed_beta_eq_spacing_index h v₁ v₂
  have hwidth := sicPack_wordCrossed_width_eq_spacing_mul_order h
  have hpos := fiveTermLatticeArgument_add_mul_eq h m k
  have hpos' : fiveTermLatticeArgument γ τ m k +
      (m : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) =
      -a * (fiveTermLatticeIndex γ m k : ℝ) := by
    dsimp [a]
    linear_combination hpos
  have hx₁' : a * (fiveTermLatticeIndex γ v₁ v₂ : ℝ) < x := by
    rwa [← hβ]
  have hx₂' : x < a * ((fiveTermLatticeIndex γ v₁ v₂ : ℝ) + 1) := by
    rw [hβ] at hx₂
    convert hx₂ using 1
    ring
  rw [mem_fiveTermWindow h _ (m, k), hpos', hwidth]
  convert sicPack_wordCrossed_window_arithmetic a x (finiteDilogOrder γ)
    (fiveTermLatticeIndex γ v₁ v₂) (fiveTermLatticeIndex γ m k) ha hx₁' hx₂' using 1
  simp only [hm.1, hm.2, true_and]
  ring_nf
lemma sicPack_wordCrossed_numerator_pole_arithmetic {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k l : ℤ)
    (hK : 0 < k + m)
    (hQ : γ 1 1 * k - γ 1 0 * l ≤ 0)
    (hz : (k : ℝ) * τ + l +
      (m : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) <
      (2 * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ)) :
    k + m = 1 ∧
      1 ≤ 1 - γ 1 1 * k + γ 1 0 * l ∧
      (k : ℝ) * τ + l +
        (m : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) =
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) +
          ((1 - γ 1 1 * k + γ 1 0 * l : ℤ) : ℝ) / (γ 1 0 : ℝ) := by
  let ε : ℝ := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let c : ℝ := γ 1 0
  let K : ℤ := k + m
  let J : ℤ := 1 - γ 1 1 * k + γ 1 0 * l
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast h.lowerLeft_pos
  have hε : 0 < ε := h.fltDenominator_pos
  have hJ : 1 ≤ J := by dsimp [J]; omega
  have heq : (k : ℝ) * τ + l + (m : ℝ) * ε / c =
      ((K : ℝ) * ε + (J : ℝ) - 1) / c := by
    have hlin : c * τ = ε - (γ 1 1 : ℝ) := by
      dsimp [ε, c, fltDenominator]
      ring
    apply (eq_div_iff hc.ne').2
    calc
      ((k : ℝ) * τ + l + (m : ℝ) * ε / c) * c =
          (k : ℝ) * (c * τ) + (l : ℝ) * c + (m : ℝ) * ε := by
            field_simp [hc.ne']
      _ = ((K : ℝ) * ε + (J : ℝ) - 1) := by
        rw [hlin]
        dsimp [K, J, c]
        push_cast
        ring
  have hKle : K ≤ 1 := by
    by_contra hn
    have hKtwo : 2 ≤ K := by omega
    have hKtwoR : (2 : ℝ) ≤ K := by exact_mod_cast hKtwo
    have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hmult : 2 * ε ≤ (K : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hKtwoR hε.le
    have hz' := hz
    change (k : ℝ) * τ + l + (m : ℝ) * ε / c < (2 * ε - 1) / c at hz'
    rw [heq] at hz'
    have hz'' := (div_lt_div_iff_of_pos_right hc).mp hz'
    linarith
  have hKone : K = 1 := by omega
  refine ⟨hKone, hJ, ?_⟩
  rw [heq, hKone]
  dsimp [ε, c, J]
  ring
def sicPack_wordCrossedKernelPoleSet (γ : SL(2, ℤ)) (τ : ℝ)
    (v₁ v₂ : ℤ) : Finset ℂ :=
  (fiveTermWindow γ (-(finiteDilogOrder γ : ℤ) - fiveTermLatticeIndex γ v₁ v₂)).image
    (fun mk => fiveTermStripPolePosition γ τ mk.1 mk.2)
def sicPack_wordCrossedProductPoleSet (γ : SL(2, ℤ)) (τ : ℝ)
    (F : Finset ℤ) : Finset ℂ :=
  (F.filter (0 < ·)).image (fun (j : ℤ) =>
    (((fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) +
      (j : ℝ) / (γ 1 0 : ℝ)) : ℂ))
lemma sicPack_wordCrossed_kernel_position_ne_rational {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k j : ℤ) (hj : 0 < j) :
    fiveTermStripPolePosition γ τ m k ≠ ((j : ℝ) / (γ 1 0 : ℝ) : ℂ) := by
  intro heq
  have hpos := fiveTermLatticeArgument_add_mul_eq h m k
  have hreal := congrArg Complex.re heq
  have hc : (0 : ℝ) < (γ 1 0 : ℝ) := by exact_mod_cast h.lowerLeft_pos
  have hN : (0 : ℝ) < (finiteDilogOrder γ : ℝ) := by
    exact_mod_cast finiteDilogOrder_pos h
  have hlin : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) *
      (fiveTermLatticeIndex γ m k : ℝ) =
      -(j : ℝ) * (finiteDilogOrder γ : ℝ) := by
    simp only [fiveTermStripPolePosition, Complex.ofReal_re] at hreal
    norm_cast at hreal
    rw [Rat.cast_divInt] at hreal
    rw [hreal] at hpos
    field_simp [hc.ne', hN.ne'] at hpos ⊢
    nlinarith
  have hS : fiveTermLatticeIndex γ m k ≠ 0 := by
    intro hzero
    rw [hzero] at hlin
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have hzero' : (j : ℝ) * (finiteDilogOrder γ : ℝ) = 0 := by
      simpa using hlin.symm
    exact (mul_ne_zero hjR.ne' hN.ne') hzero'
  have hεirr : Irrational (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
    change Irrational ((γ 1 0 : ℝ) * τ + γ 1 1)
    exact (h.irrational.intCast_mul h.lowerLeft_pos.ne').add_intCast _
  have hprod : Irrational ((fiveTermLatticeIndex γ m k : ℝ) *
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := hεirr.intCast_mul hS
  have heqInt : (fiveTermLatticeIndex γ m k : ℝ) *
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      ((fiveTermLatticeIndex γ m k - j * (finiteDilogOrder γ : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith [hlin]
  exact hprod.ne_int _ heqInt
lemma sicPack_wordCrossed_kernel_position_sub_width {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k : ℤ) :
    fiveTermStripPolePosition γ τ (m + γ 0 0 - 1) (k + γ 0 1) =
      fiveTermStripPolePosition γ τ m k -
        (((fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ)) : ℂ) := by
  have hS : fiveTermLatticeIndex γ (m + γ 0 0 - 1) (k + γ 0 1) =
      fiveTermLatticeIndex γ m k + finiteDilogOrder γ := by
    convert fiveTermLatticeIndex_add γ m k (γ 0 0 - 1) (γ 0 1) using 1
    · ring_nf
    · rw [fiveTermLatticeIndex_firstRow h]
  have hpos1 := fiveTermLatticeArgument_add_mul_eq h
    (m + γ 0 0 - 1) (k + γ 0 1)
  have hpos2 := fiveTermLatticeArgument_add_mul_eq h m k
  dsimp [fiveTermStripPolePosition]
  norm_cast
  rw [hS] at hpos1
  rw [hpos1, hpos2]
  rw [sicPack_wordCrossed_width_eq_spacing_mul_order h]
  push_cast
  ring
lemma sicPack_wordCrossed_kernel_product_positions_disjoint {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k j : ℤ) (hj : 0 < j) :
    fiveTermStripPolePosition γ τ m k ≠
      (((fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) +
        (j : ℝ) / (γ 1 0 : ℝ)) : ℂ) := by
  intro heq
  have hshift := sicPack_wordCrossed_kernel_position_sub_width h m k
  rw [heq] at hshift
  have hrational : fiveTermStripPolePosition γ τ
      (m + γ 0 0 - 1) (k + γ 0 1) =
      (((j : ℝ) / (γ 1 0 : ℝ)) : ℂ) := by
    convert hshift using 1
    push_cast
    ring
  exact sicPack_wordCrossed_kernel_position_ne_rational h _ _ j hj hrational
lemma sicPack_wordCrossed_product_position_injective {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) :
    Function.Injective (fun (j : ℤ) =>
      (((fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) +
        (j : ℝ) / (γ 1 0 : ℝ)) : ℂ)) := by
  intro j k hjk
  have hreal : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) +
      (j : ℝ) / (γ 1 0 : ℝ) =
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) +
      (k : ℝ) / (γ 1 0 : ℝ) := by
    dsimp at hjk
    exact_mod_cast hjk
  have hc : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast h.lowerLeft_pos.ne'
  have hcast : (j : ℝ) = k := by
    apply (div_left_inj₀ hc).mp
    linarith
  exact_mod_cast hcast
lemma sicPack_wordCrossed_raw_numerator_pole_location {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m : ℤ) (ζ : ℂ) (x : ℝ)
    (hx : x < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ))
    (hz : ζ.re ≤ x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ))
    (hord : meromorphicOrderAt (fun z => faddeevWord bs m 0 z τ)
      (ζ - (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (letterWord bs 1 0 : ℂ)) < 0) :
    ∃ j : ℤ, 1 ≤ j ∧
      ζ = (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ) + (j : ℝ) / (letterWord bs 1 0 : ℝ)) : ℂ) ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) ≤ x := by
  let z : ℂ := ζ - (m : ℂ) *
    fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) / (letterWord bs 1 0 : ℂ)
  have hlat : IsPeriodLatticePoint (τ : ℂ) z := by
    by_contra hn
    have ho := meromorphicOrderAt_faddeevWord_eq_zero bs m 0 h.periodsPos.slitPlane hn
    change meromorphicOrderAt (fun z => faddeevWord bs m 0 z τ) z < 0 at hord
    rw [ho] at hord
    exact (not_lt.mpr le_rfl) hord
  rcases hlat with ⟨l, k, hk⟩
  have horder : meromorphicOrderAt (fun z => faddeevWord bs m 0 z τ)
      ((k : ℂ) * (τ : ℂ) + l) < 0 := by
    change meromorphicOrderAt (fun z => faddeevWord bs m 0 z τ) z < 0 at hord
    rw [hk] at hord
    simpa only [add_comm] using hord
  obtain ⟨hK, hQ⟩ :=
    (meromorphicOrderAt_faddeevWord_neg_iff bs h.ne_nil m 0 k l
      h.fixedPoint.irrational (fun w hw => (h.periodsPos w hw).2)).1 horder
  have hζ : ζ = ((k : ℝ) * τ + l +
      (m : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) : ℂ) := by
    have hz' : ζ = ((l : ℂ) + (k : ℂ) * (τ : ℂ)) +
        (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ) := by
      dsimp [z] at hk
      linear_combination hk
    rw [hz']
    rw [← ofReal_fltDenominator]
    push_cast
    ring
  have hzreal : ζ.re = (k : ℝ) * τ + l +
      (m : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) := by
    rw [hζ]
    norm_cast
  have hupper : (k : ℝ) * τ + l +
      (m : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) <
      (2 * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ) := by
    rw [hzreal] at hz
    have hsum : fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) =
        (2 * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) := by ring
    linarith
  obtain ⟨_, hjpos, heq⟩ := sicPack_wordCrossed_numerator_pole_arithmetic h.fixedPoint
    m k l hK (by simpa only [add_zero] using hQ) hupper
  let j : ℤ := 1 - letterWord bs 1 1 * k + letterWord bs 1 0 * l
  refine ⟨j, hjpos, ?_, ?_⟩
  · rw [hζ]
    exact_mod_cast heq
  · have hζr : ζ.re = (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ) + (j : ℝ) / (letterWord bs 1 0 : ℝ) := by
      rw [hzreal]
      exact heq
    rw [hζr] at hz
    linarith
lemma sicPack_wordCrossed_denominator_order_nonpos_at_rational {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m v₁ v₂ j : ℤ) (hj : 0 ≤ j)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂) :
    meromorphicOrderAt
      (fun z : ℂ => faddeevWord bs (m + v₁) 0
        (z + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
      ((j : ℂ) / (letterWord bs 1 0 : ℂ) -
        (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ)) ≤ 0 := by
  let γ := letterWord bs
  let V := fiveTermLatticeIndex γ v₁ v₂
  let c : ℤ := γ 1 0
  let N := finiteDilogOrder γ
  let y := fiveTermLatticeArgument γ τ v₁ v₂
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let Z : ℂ := (j : ℂ) / (c : ℂ) - (m : ℂ) * (ε : ℂ) / (c : ℂ) + (y : ℂ)
  have hεcast : (ε : ℂ) = fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) := by
    simp [ε]
  rw [← hεcast]
  change meromorphicOrderAt
    ((fun z : ℂ => faddeevWord bs (m + v₁) 0 z τ) ∘ (· + (y : ℂ)))
      ((j : ℂ) / (c : ℂ) - (m : ℂ) * (ε : ℂ) / (c : ℂ)) ≤ 0
  rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
  change meromorphicOrderAt (fun z : ℂ => faddeevWord bs (m + v₁) 0 z τ) Z ≤ 0
  by_cases hlat : IsPeriodLatticePoint (τ : ℂ) Z
  · rcases hlat with ⟨l, k, hk⟩
    by_contra hn
    have hpos : 0 < meromorphicOrderAt (fun z : ℂ => faddeevWord bs (m + v₁) 0 z τ)
        ((k : ℂ) * (τ : ℂ) + l) := by
      change ¬ meromorphicOrderAt (fun z : ℂ => faddeevWord bs (m + v₁) 0 z τ) Z ≤ 0 at hn
      rw [hk] at hn
      simpa only [add_comm, not_le] using hn
    obtain ⟨hK, hQ⟩ :=
      (meromorphicOrderAt_faddeevWord_pos_iff bs h.ne_nil (m + v₁) 0 k l
        h.fixedPoint.irrational (fun w hw => (h.periodsPos w hw).2)).1 hpos
    have hc : 0 < c := h.fixedPoint.lowerLeft_pos
    have hN : 0 < (N : ℤ) := by exact_mod_cast finiteDilogOrder_pos h.fixedPoint
    have hV : 0 < V := by dsimp [V, γ]; omega
    have hε : ε = (c : ℝ) * τ + 1 - (1 - γ 1 1 : ℤ) := by
      dsimp [ε, c, fltDenominator]
      push_cast
      ring
    have hy : y = -((v₁ : ℝ) * ε / c) -
        (ε - 1) * V / ((c : ℝ) * (N : ℝ)) := by
      have hp := fiveTermLatticeArgument_add_mul_eq h.fixedPoint v₁ v₂
      dsimp [y, ε, c, N, V]
      linear_combination hp
    have harg : (j : ℝ) / c - ((m + v₁ : ℤ) : ℝ) * ε / c -
        (ε - 1) * V / ((c : ℝ) * (N : ℝ)) = (k : ℝ) * τ + l := by
      have hkre := congrArg Complex.re hk
      dsimp [Z] at hkre
      norm_cast at hkre
      rw [Rat.cast_divInt] at hkre
      rw [hy] at hkre
      dsimp [c, ε, N, V] at hkre ⊢
      push_cast at hkre ⊢
      convert hkre using 1 <;> ring
    have hQneg := faddeevCrossedDenominatorIndex_neg τ ε
      (1 - γ 1 1) c N V m v₁ j k l h.fixedPoint.irrational hc hN hV hj hε harg
    have hQneg' : γ 1 1 * k - γ 1 0 * l < 0 := by
      convert hQneg using 1
      ring
    dsimp [γ] at hQneg'
    omega
  · rw [meromorphicOrderAt_faddeevWord_eq_zero
      bs (m + v₁) 0 h.periodsPos.slitPlane hlat]
lemma sicPack_wordCrossed_denominator_order_nonpos_on_strip {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m v₁ v₂ : ℤ) (x : ℝ)
    (hx : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x)
    (z : ℂ) (hz : x ≤ z.re) :
    meromorphicOrderAt
      (fun ζ : ℂ => faddeevWord bs (m + v₁) 0
        (ζ + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
      (z - (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (letterWord bs 1 0 : ℂ)) ≤ 0 := by
  apply meromorphicOrderAt_faddeevWord_denominator_nonpos h m v₁
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)
  have hreal :
      (z - (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (letterWord bs 1 0 : ℂ)).re =
      z.re - (m : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) := by
    rw [← ofReal_fltDenominator]
    norm_cast
  rw [hreal]
  have hsum : -((m + v₁ : ℤ) : ℝ) *
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) -
        fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ =
      -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
          fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) -
        (m : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ) := by
    push_cast
    ring
  rw [hsum]
  linarith
lemma sicPack_wordCrossed_no_kernel_pole_outside_set {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ) (x : ℝ)
    (hx₁ : -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
      fiveTermLatticeArgument γ τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
      fiveTermLatticeArgument γ τ v₁ v₂) +
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ)))
    (z : ℂ) (hz₁ : x ≤ z.re)
    (hz₂ : z.re ≤ x + (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ))
    (hnot : z ∉ sicPack_wordCrossedKernelPoleSet γ τ v₁ v₂)
    (m : FiveTermIndex γ) (k : ℤ) :
    z ≠ fiveTermStripPolePosition γ τ ((m : ℕ) : ℤ) k := by
  intro heq
  have hm := fiveTermIndex_range h m
  have hmem := sicPack_wordCrossed_kernel_mem_window_of_closed_strip h v₁ v₂
    ((m : ℕ) : ℤ) k x hx₁ hx₂ hm
    (by rw [← heq]; exact hz₁) (by rw [← heq]; exact hz₂)
  apply hnot
  exact Finset.mem_image.mpr ⟨(((m : ℕ) : ℤ), k), hmem, heq.symm⟩
lemma sicPack_wordCrossed_kernel_poles_inside_strip {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ) (x : ℝ)
    (hx₁ : -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
      fiveTermLatticeArgument γ τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
      fiveTermLatticeArgument γ τ v₁ v₂) +
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((γ 1 0 : ℝ) * (finiteDilogOrder γ : ℝ)))
    (s : ℂ) (hs : s ∈ sicPack_wordCrossedKernelPoleSet γ τ v₁ v₂) :
    x < s.re ∧ s.re < x + (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (γ 1 0 : ℝ) ∧ s.im = 0 := by
  obtain ⟨⟨m, k⟩, hmk, rfl⟩ := Finset.mem_image.mp hs
  have hm := (mem_fiveTermWindow h _ (m, k)).mp hmk
  have hstrip := (sicPack_wordCrossed_kernel_mem_window_iff_mem_strip h v₁ v₂ m k x
    hx₁ hx₂ ⟨hm.1, hm.2.1⟩).1 hmk
  simpa only [fiveTermStripPolePosition, Complex.ofReal_re, Complex.ofReal_im] using
    (show x < fiveTermLatticeArgument γ τ m k +
        (m : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) ∧
      fiveTermLatticeArgument γ τ m k +
          (m : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) <
        x + (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) ∧
      (0 : ℝ) = 0 from ⟨hstrip.1, hstrip.2, rfl⟩)
lemma sicPack_wordCrossed_product_poles_inside_strip {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ) (x : ℝ) (F : Finset ℤ)
    (hx : x < fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / (γ 1 0 : ℝ) <
      -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
        fiveTermLatticeArgument γ τ v₁ v₂))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / (γ 1 0 : ℝ) < x ↔
        (j : ℝ) / (γ 1 0 : ℝ) <
          -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) +
            fiveTermLatticeArgument γ τ v₁ v₂)))
    (s : ℂ) (hs : s ∈ sicPack_wordCrossedProductPoleSet γ τ F) :
    x < s.re ∧ s.re < x + (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (γ 1 0 : ℝ) ∧ s.im = 0 := by
  obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hjF, hj⟩ := Finset.mem_filter.mp hjF
  have hc : 0 < (γ 1 0 : ℝ) := by exact_mod_cast h.lowerLeft_pos
  have hjpos : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjx : (j : ℝ) / (γ 1 0 : ℝ) < x :=
    (hgrid j (by omega)).2 ((hF j).1 hjF).2
  have hdiv : 1 / (γ 1 0 : ℝ) ≤ (j : ℝ) / (γ 1 0 : ℝ) :=
    (div_le_div_iff_of_pos_right hc).2 hjpos
  have hε : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) / (γ 1 0 : ℝ) +
      1 / (γ 1 0 : ℝ) =
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (γ 1 0 : ℝ) := by ring
  norm_cast
  rw [Rat.cast_divInt]
  refine ⟨?_, ?_, rfl⟩ <;> linarith
lemma sicPack_wordCrossed_pole_sets_disjoint {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ) (F : Finset ℤ) :
    Disjoint (sicPack_wordCrossedKernelPoleSet γ τ v₁ v₂) (sicPack_wordCrossedProductPoleSet γ τ F) := by
  apply Finset.disjoint_left.mpr
  intro s hK hP
  obtain ⟨⟨m, k⟩, _, rfl⟩ := Finset.mem_image.mp hK
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hP
  have hjpos : 0 < j := (Finset.mem_filter.mp hj).2
  exact sicPack_wordCrossed_kernel_product_positions_disjoint h m k j hjpos heq.symm
lemma sicPack_wordCrossed_numerator_order_nonneg_on_closed_strip {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m : ℤ) (x β : ℝ) (F : Finset ℤ)
    (hx : x < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / (letterWord bs 1 0 : ℝ) < x ↔
        (j : ℝ) / (letterWord bs 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) < β)
    (hreg : ¬ IsPeriodLatticePoint (τ : ℂ)
      (((x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ) -
        (m : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ)) : ℂ)))
    (z : ℂ) (hz : z.re ≤ x +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ))
    (hnot : z ∉ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F) :
    0 ≤ meromorphicOrderAt (fun ζ => faddeevWord bs m 0 ζ τ)
      (z - (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (letterWord bs 1 0 : ℂ)) := by
  by_contra hn
  have hneg : meromorphicOrderAt (fun ζ => faddeevWord bs m 0 ζ τ)
      (z - (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (letterWord bs 1 0 : ℂ)) < 0 := by simpa only [not_le] using hn
  obtain ⟨j, hj, hjz, hjx⟩ :=
    sicPack_wordCrossed_raw_numerator_pole_location h m z x hx hz hneg
  by_cases hstrict : (j : ℝ) / (letterWord bs 1 0 : ℝ) < x
  · have hmem : j ∈ F := (hF j).2 ⟨by omega, (hgrid j (by omega)).1 hstrict⟩
    apply hnot
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hmem, by omega⟩, hjz.symm⟩
  · have heq : (j : ℝ) / (letterWord bs 1 0 : ℝ) = x := by linarith
    have hzreal : z = ((x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ)) : ℂ) := by
      rw [hjz]
      exact_mod_cast (show
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) +
          (j : ℝ) / (letterWord bs 1 0 : ℝ) =
        x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) by rw [heq]; ring)
    apply hreg
    have hlat : IsPeriodLatticePoint (τ : ℂ)
        (z - (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ)) := by
      by_contra hnl
      have ho := meromorphicOrderAt_faddeevWord_eq_zero bs m 0 h.periodsPos.slitPlane hnl
      rw [ho] at hneg
      exact (not_lt.mpr le_rfl) hneg
    convert hlat using 1
    rw [hzreal]
    rw [← ofReal_fltDenominator]
    norm_cast
lemma sicPack_wordCrossed_shifted_term_order_ge_bound {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (m : FiveTermIndex (letterWord bs)) (z : ℂ) (b : ℤ)
    (hnot : ∀ k : ℤ,
      z ≠ fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k)
    (hnum : ((b : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun ζ => faddeevWord bs ((m : ℕ) : ℤ) 0 ζ τ)
        (z - ((m : ℕ) : ℂ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            (letterWord bs 1 0 : ℂ)))
    (hden : meromorphicOrderAt
      (fun ζ : ℂ => faddeevWord bs (((m : ℕ) : ℤ) + v₁) 0
        (ζ + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
      (z - ((m : ℕ) : ℂ) *
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ)) ≤ 0) :
    ((b : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      (fun ζ => fiveTermWordResidueKernel bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) *
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
              (letterWord bs 1 0 : ℂ))) z := by
  let c : ℂ := ((m : ℕ) : ℂ) *
    fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) / (letterWord bs 1 0 : ℂ)
  have hpole : ∀ k : ℤ, z - c ≠
      fiveTermLatticeArgument (letterWord bs) τ ((m : ℕ) : ℤ) k := by
    intro k hk
    apply hnot k
    calc
      z = (z - c) + c := by ring
      _ = _ := by rw [hk]; dsimp [fiveTermStripPolePosition, c]; rw [← ofReal_fltDenominator]; push_cast; ring
  rw [meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt]
  rw [meromorphicOrderAt_fiveTermWordResidueKernel h ℓ ((m : ℕ) : ℤ) v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) (z - c) hpole]
  have hneg : 0 ≤ -meromorphicOrderAt
      (fun ζ : ℂ => faddeevWord bs (((m : ℕ) : ℤ) + v₁) 0
        (ζ + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ) (z - c) := by
    rcases lt_or_eq_of_le hden with hlt | heq
    · exact (LinearOrderedAddCommGroupWithTop.neg_pos.mpr (Or.inl hlt)).le
    · rw [heq]
      simp
  have hle := le_add_of_nonneg_right
    (a := meromorphicOrderAt (fun ζ => faddeevWord bs ((m : ℕ) : ℤ) 0 ζ τ) (z - c)) hneg
  rw [← sub_eq_add_neg] at hle
  exact hnum.trans hle
lemma sicPack_wordCrossed_shifted_term_order_ge_neg_one {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (m : FiveTermIndex (letterWord bs)) (z : ℂ)
    (hnot : ∀ k : ℤ,
      z ≠ fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k)
    (hden : meromorphicOrderAt
      (fun ζ : ℂ => faddeevWord bs (((m : ℕ) : ℤ) + v₁) 0
        (ζ + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
      (z - ((m : ℕ) : ℂ) *
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ)) ≤ 0) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      (fun ζ => fiveTermWordResidueKernel bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) *
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
              (letterWord bs 1 0 : ℂ))) z := by
  exact sicPack_wordCrossed_shifted_term_order_ge_bound h ℓ v₁ v₂ w m z (-1) hnot
    (meromorphicOrderAt_faddeevWord_ge_neg_one bs h.ne_nil ((m : ℕ) : ℤ) 0
      h.fixedPoint.irrational (fun w hw => (h.periodsPos w hw).2) _) hden
lemma sicPack_wordCrossed_shifted_term_order_nonneg {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (m : FiveTermIndex (letterWord bs)) (z : ℂ)
    (hnot : ∀ k : ℤ,
      z ≠ fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k)
    (hnum : 0 ≤ meromorphicOrderAt (fun ζ => faddeevWord bs ((m : ℕ) : ℤ) 0 ζ τ)
      (z - ((m : ℕ) : ℂ) *
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ)))
    (hden : meromorphicOrderAt
      (fun ζ : ℂ => faddeevWord bs (((m : ℕ) : ℤ) + v₁) 0
        (ζ + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
      (z - ((m : ℕ) : ℂ) *
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ)) ≤ 0) :
    0 ≤ meromorphicOrderAt
      (fun ζ => fiveTermWordResidueKernel bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) *
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
              (letterWord bs 1 0 : ℂ))) z := by
  exact sicPack_wordCrossed_shifted_term_order_ge_bound h ℓ v₁ v₂ w m z 0 hnot hnum hden
lemma sicPack_wordCrossed_residue_sum_bounded_off_poles {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβ : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)))
    (hx : x < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / (letterWord bs 1 0 : ℝ) < x ↔
        (j : ℝ) / (letterWord bs 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) < β)
    (hreg : ∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ)
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)
        (x - ((m : ℕ) : ℝ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (letterWord bs 1 0 : ℝ)))
    (z : ℂ) (hz₁ : x ≤ z.re)
    (hz₂ : z.re ≤ x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ))
    (hK : z ∉ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂)
    (hP : z ∉ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] z)
      (fun ζ => ‖fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ‖) := by
  apply fiveTermWordResidueSum_bdd_of_order_nonneg h
  intro m
  have hnot := sicPack_wordCrossed_no_kernel_pole_outside_set h.fixedPoint v₁ v₂ x
    hβ hx₂ z hz₁ hz₂ hK m
  have hright := fiveTerm_strip_right_crossing h v₁ v₂ x hreg m
  have hright' : ¬ IsPeriodLatticePoint (τ : ℂ)
      (((x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ) -
        (((m : ℕ) : ℤ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ)) : ℂ)) := by
    convert hright.lattice.base using 1
    push_cast
    ring_nf
  have hnum := sicPack_wordCrossed_numerator_order_nonneg_on_closed_strip h
    ((m : ℕ) : ℤ) x β F hx hgrid hF hright' z hz₂ hP
  have hden := sicPack_wordCrossed_denominator_order_nonpos_on_strip h
    ((m : ℕ) : ℤ) v₁ v₂ x hβ z hz₁
  exact sicPack_wordCrossed_shifted_term_order_nonneg h ℓ v₁ v₂ w m z hnot hnum hden
lemma sicPack_wordCrossed_rectangle_removable {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβ : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)))
    (hx : x < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / (letterWord bs 1 0 : ℝ) < x ↔
        (j : ℝ) / (letterWord bs 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) < β)
    (hreg : ∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ)
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)
        (x - ((m : ℕ) : ℝ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (letterWord bs 1 0 : ℝ))) :
    ∀ Y : ℝ, ∃ E : Finset ℂ,
      Disjoint (sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
        sicPack_wordCrossedProductPoleSet (letterWord bs) τ F) E ∧
      DifferentiableOn ℂ
        (fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
        ((Icc x (x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ)) ×ℂ Icc (-Y) Y) \
          (↑(sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
            sicPack_wordCrossedProductPoleSet (letterWord bs) τ F) ∪ ↑E)) ∧
      (∀ e ∈ E, ∀ᶠ ζ in 𝓝[≠] e,
        DifferentiableAt ℂ (fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ) ζ) ∧
      (∀ e ∈ E, IsBoundedUnder (· ≤ ·) (𝓝[≠] e)
        (fun ζ => ‖fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ‖)) := by
  intro Y
  let A : Set ℂ := Icc x
    (x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ)) ×ℂ Icc (-Y) Y
  have hA : IsCompact A := isCompact_Icc.reProdIm isCompact_Icc
  apply exists_finset_removable_of_meromorphic_bounded _ A hA _
    (meromorphic_fiveTermWordResidueSum h ℓ v₁ w
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂))
  intro z hz hn
  have hK : z ∉ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ := by
    intro hm
    exact hn (by simp [hm])
  have hP : z ∉ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F := by
    intro hm
    exact hn (by simp [hm])
  exact sicPack_wordCrossed_residue_sum_bounded_off_poles h ℓ v₁ v₂ w x β F
    hβ hx₂ hx hgrid hF hreg z hz.1.1 hz.1.2 hK hP
lemma sicPack_wordCrossed_shifted_term_residue_zero {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (m : FiveTermIndex (letterWord bs)) (s : ℂ)
    (hnot : ∀ k : ℤ,
      s ≠ fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k)
    (hnum : 0 ≤ meromorphicOrderAt
      (fun ζ => faddeevWord bs ((m : ℕ) : ℤ) 0 ζ τ)
      (s - ((m : ℕ) : ℂ) *
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ)))
    (hden : meromorphicOrderAt
      (fun ζ : ℂ => faddeevWord bs (((m : ℕ) : ℤ) + v₁) 0
        (ζ + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
      (s - ((m : ℕ) : ℂ) *
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ)) ≤ 0) :
    Tendsto (fun ζ : ℂ => (ζ - s) *
      fiveTermWordResidueKernel bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
        (ζ - ((m : ℕ) : ℂ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            (letterWord bs 1 0 : ℂ))) (𝓝[≠] s) (𝓝 0) := by
  let f : ℂ → ℂ := fun ζ => fiveTermWordResidueKernel bs ℓ v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
    (ζ - ((m : ℕ) : ℂ) *
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        (letterWord bs 1 0 : ℂ))
  have hf : MeromorphicAt f s := by
    change MeromorphicAt ((fiveTermWordResidueKernel bs ℓ v₁ w
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)) ∘
        (fun ζ => ζ - ((m : ℕ) : ℂ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            (letterWord bs 1 0 : ℂ))) s
    apply (meromorphicAt_comp_sub_const_iff_meromorphicAt).2
    exact meromorphic_fiveTermWordResidueKernel h ℓ v₁ ((m : ℕ) : ℤ) w
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) _
  have ho := sicPack_wordCrossed_shifted_term_order_nonneg h ℓ v₁ v₂ w m s hnot hnum hden
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf ho
  have hs : Tendsto (fun ζ : ℂ => ζ - s) (𝓝[≠] s) (𝓝 0) := by
    simpa only [sub_self, id_eq] using
      (tendsto_id.sub_const s).mono_left
        (show 𝓝[≠] s ≤ 𝓝 s from nhdsWithin_le_nhds)
  simpa only [f, zero_mul] using hs.mul hc
lemma sicPack_wordCrossed_residue_sum_residue_exists_at_product_pole {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w x : ℝ)
    (hx : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)))
    (s : ℂ) (hs₁ : x ≤ s.re)
    (hs₂ : s.re ≤ x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ))
    (hK : s ∉ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂) :
    ∃ R : ℂ, Tendsto (fun ζ : ℂ => (ζ - s) *
      fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
      (𝓝[≠] s) (𝓝 R) := by
  have hm (m : FiveTermIndex (letterWord bs)) :
      ∃ R : ℂ, Tendsto (fun ζ : ℂ => (ζ - s) *
        fiveTermWordResidueKernel bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) *
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
              (letterWord bs 1 0 : ℂ))) (𝓝[≠] s) (𝓝 R) := by
    have hnot := sicPack_wordCrossed_no_kernel_pole_outside_set h.fixedPoint v₁ v₂ x
      hx hx₂ s hs₁ hs₂ hK m
    have hden := sicPack_wordCrossed_denominator_order_nonpos_on_strip h
      ((m : ℕ) : ℤ) v₁ v₂ x hx s hs₁
    let f : ℂ → ℂ := fun ζ => fiveTermWordResidueKernel bs ℓ v₁ w
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) *
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (letterWord bs 1 0 : ℂ))
    have hmer : MeromorphicAt f s := by
      change MeromorphicAt ((fiveTermWordResidueKernel bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)) ∘
          (fun ζ => ζ - ((m : ℕ) : ℂ) *
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
              (letterWord bs 1 0 : ℂ))) s
      apply (meromorphicAt_comp_sub_const_iff_meromorphicAt).2
      exact meromorphic_fiveTermWordResidueKernel h ℓ v₁ ((m : ℕ) : ℤ) w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) _
    exact tendsto_sub_mul_of_meromorphicOrderAt_ge_neg_one f s hmer
      (sicPack_wordCrossed_shifted_term_order_ge_neg_one h ℓ v₁ v₂ w m s hnot hden)
  choose R hR using hm
  refine ⟨∑ m : FiveTermIndex (letterWord bs), R m, ?_⟩
  have hsum := tendsto_finsetSum Finset.univ (fun m _ => hR m)
  convert hsum using 1
  funext ζ
  simp only [fiveTermWordResidueSum, Finset.mul_sum]
lemma sicPack_wordCrossed_rectangle_identity_of_residue_limits {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβeq : β = -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂))
    (hβ : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)))
    (hx : x < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / (letterWord bs 1 0 : ℝ) < x ↔
        (j : ℝ) / (letterWord bs 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) < β)
    (hreg : ∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ)
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)
        (x - ((m : ℕ) : ℝ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (letterWord bs 1 0 : ℝ)))
    (R : ℂ → ℂ)
    (hR : ∀ s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
        sicPack_wordCrossedProductPoleSet (letterWord bs) τ F,
      Tendsto (fun ζ : ℂ => (ζ - s) *
        fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
        (𝓝[≠] s) (𝓝 (R s)))
    (Y : ℝ) (hY : 0 < Y) :
    (∫ t : ℝ in x..x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ),
      fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ
        ((t : ℂ) + (-Y) * I)) -
    (∫ t : ℝ in x..x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ),
      fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ
        ((t : ℂ) + Y * I)) +
    I • (∫ t : ℝ in -Y..Y, fiveTermWordResidueSum bs ℓ v₁ w
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ
        (((x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) + t * I)) -
    I • (∫ t : ℝ in -Y..Y, fiveTermWordResidueSum bs ℓ v₁ w
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((x : ℂ) + t * I)) =
    2 * Real.pi * I *
      ∑ s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
        sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, R s := by
  let X : ℝ := x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
    (letterWord bs 1 0 : ℝ)
  let L : ℂ → ℂ := fiveTermWordResidueSum bs ℓ v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ
  let S : Finset ℂ := sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
    sicPack_wordCrossedProductPoleSet (letterWord bs) τ F
  have hzre : (((x : ℂ) + (-Y) * I)).re = x := by simp
  have hzim : (((x : ℂ) + (-Y) * I)).im = -Y := by simp
  have hwre : (((X : ℂ) + Y * I)).re = X := by simp
  have hwim : (((X : ℂ) + Y * I)).im = Y := by simp
  obtain ⟨E, hSE, hdiff, hEd, hEb⟩ :=
    sicPack_wordCrossed_rectangle_removable h ℓ v₁ v₂ w x β F
      hβ hx₂ hx hgrid hF hreg Y
  have hwidth : x ≤ X := by
    dsimp [X]
    have hpos : 0 < (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ) :=
      div_pos (sub_pos.mpr h.fixedPoint.one_lt_fltDenominator)
        (by exact_mod_cast h.fixedPoint.lowerLeft_pos)
    linarith
  have hdiff' := differentiableOn_rect_of_Icc L x X Y S E hwidth hY.le (by
    simpa only [L, S, X] using hdiff)
  have hrect := integral_boundary_rect_eq_sum_residues_of_bounded L
    ((x : ℂ) + (-Y) * I) ((X : ℂ) + Y * I) S E R
    hSE (by
      intro s hs
      obtain hsK | hsP := Finset.mem_union.mp hs
      · obtain ⟨hlo, hhi, him⟩ :=
          sicPack_wordCrossed_kernel_poles_inside_strip h.fixedPoint v₁ v₂ x hβ hx₂ s hsK
        simp only [hzre, hwre, hzim, hwim, him]
        exact ⟨hlo, hhi, by linarith, hY⟩
      · obtain ⟨hlo, hhi, him⟩ :=
          sicPack_wordCrossed_product_poles_inside_strip h.fixedPoint v₁ v₂ x F hx
            (by simpa only [hβeq] using hF) (by simpa only [hβeq] using hgrid) s hsP
        simp only [hzre, hwre, hzim, hwim, him]
        exact ⟨hlo, hhi, by linarith, hY⟩)
    hdiff' (by intro s hs; exact hR s hs) hEd hEb
  rw [hzre, hzim, hwre, hwim] at hrect
  dsimp only [L, S, X] at hrect
  simpa only [Complex.ofReal_neg] using hrect
abbrev wordCrossedResidueFiber (bs : List ℤ) (τ : ℝ)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (m : FiveTermIndex (letterWord bs)) (s : ℂ) : ℂ :=
  fiveTermWindowResidueFiber bs τ
    (-(finiteDilogOrder (letterWord bs) : ℤ) -
      fiveTermLatticeIndex (letterWord bs) v₁ v₂)
    ℓ v₁ w (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) m s
lemma sicPack_wordCrossed_residue_fiber_eq_of_pole {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w x : ℝ)
    (hx₁ : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)))
    (m : FiveTermIndex (letterWord bs)) (k : ℤ)
    (hlo : x < (fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k).re)
    (hhi : (fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k).re <
      x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ)) :
    wordCrossedResidueFiber bs τ ℓ v₁ v₂ w m
      (fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k) =
      fiveTermWordKernelResidue bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
        (fiveTermLatticeArgument (letterWord bs) τ ((m : ℕ) : ℤ) k) := by
  have hmem := (sicPack_wordCrossed_kernel_mem_window_iff_mem_strip h.fixedPoint v₁ v₂
    ((m : ℕ) : ℤ) k x hx₁ hx₂ (fiveTermIndex_range h.fixedPoint m)).2 (by
      simpa only [fiveTermStripPolePosition, Complex.ofReal_re, Int.cast_natCast] using
        (show x < (fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k).re ∧
          (fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k).re <
            x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
              (letterWord bs 1 0 : ℝ) from ⟨hlo, hhi⟩))
  exact fiveTermWindowResidueFiber_eq_of_pole h
    (-(finiteDilogOrder (letterWord bs) : ℤ) -
      fiveTermLatticeIndex (letterWord bs) v₁ v₂)
    ℓ v₁ w (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) m k hmem
lemma sicPack_wordCrossed_residue_fiber_eq_zero_of_no_pole (bs : List ℤ) (τ : ℝ)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (m : FiveTermIndex (letterWord bs)) (s : ℂ)
    (hnot : ∀ k : ℤ,
      s ≠ fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k) :
    wordCrossedResidueFiber bs τ ℓ v₁ v₂ w m s = 0 := by
  exact fiveTermWindowResidueFiber_eq_zero bs τ
    (-(finiteDilogOrder (letterWord bs) : ℤ) -
      fiveTermLatticeIndex (letterWord bs) v₁ v₂)
    ℓ v₁ w (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) m s hnot
lemma sicPack_wordCrossed_window_first_index {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ) (mk : ℤ × ℤ)
    (hmk : mk ∈ fiveTermWindow γ
      (-(finiteDilogOrder γ : ℤ) - fiveTermLatticeIndex γ v₁ v₂)) :
    ∃ m : FiveTermIndex γ, ((m : ℕ) : ℤ) = mk.1 := by
  obtain ⟨hm0, hm1, _, _⟩ := (mem_fiveTermWindow h _ mk).mp hmk
  have hc : 0 < γ 1 0 := h.lowerLeft_pos
  have hlt : mk.1.toNat < (γ 1 0).toNat := by
    exact (Int.toNat_lt_toNat hc).2 hm1
  refine ⟨⟨mk.1.toNat, hlt⟩, ?_⟩
  simp [Int.toNat_of_nonneg hm0]
lemma sicPack_wordCrossed_residue_fibers_at_position {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ) (s : ℂ) :
    (∑ m : FiveTermIndex (letterWord bs),
      wordCrossedResidueFiber bs τ ℓ v₁ v₂ w m s) =
      ∑ mk ∈ fiveTermWindow (letterWord bs)
          (-(finiteDilogOrder (letterWord bs) : ℤ) -
            fiveTermLatticeIndex (letterWord bs) v₁ v₂) with
        fiveTermStripPolePosition (letterWord bs) τ mk.1 mk.2 = s,
        fiveTermWordKernelResidue bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
          (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2) := by
  simp only [wordCrossedResidueFiber, fiveTermWindowResidueFiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mk hmk
  obtain ⟨m0, hm0⟩ := sicPack_wordCrossed_window_first_index h.fixedPoint v₁ v₂ mk hmk
  by_cases hs : fiveTermStripPolePosition (letterWord bs) τ mk.1 mk.2 = s
  · simp only [hs, and_true]
    rw [Finset.sum_eq_single m0]
    · simp [hm0]
    · intro m hm hne
      have hne' : mk.1 ≠ ((m : ℕ) : ℤ) := by
        intro heq
        apply hne
        apply Fin.ext
        exact_mod_cast (hm0.trans heq).symm
      simp [hne']
    · simp
  · simp [hs]
lemma sicPack_wordCrossed_residue_fibers_total {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w : ℝ) :
    (∑ s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂,
      ∑ m : FiveTermIndex (letterWord bs),
        wordCrossedResidueFiber bs τ ℓ v₁ v₂ w m s) =
      ∑ mk ∈ fiveTermWindow (letterWord bs)
          (-(finiteDilogOrder (letterWord bs) : ℤ) -
            fiveTermLatticeIndex (letterWord bs) v₁ v₂),
        fiveTermWordKernelResidue bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
          (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2) := by
  simp_rw [sicPack_wordCrossed_residue_fibers_at_position h]
  have hmap : ∀ mk ∈ fiveTermWindow (letterWord bs)
      (-(finiteDilogOrder (letterWord bs) : ℤ) -
        fiveTermLatticeIndex (letterWord bs) v₁ v₂),
      fiveTermStripPolePosition (letterWord bs) τ mk.1 mk.2 ∈
        sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ := by
    intro mk hmk
    exact Finset.mem_image.mpr ⟨mk, hmk, rfl⟩
  exact Finset.sum_fiberwise_of_maps_to hmap
    (fun mk => fiveTermWordKernelResidue bs ℓ v₁ w
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ mk.1
      (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2))
lemma sicPack_wordCrossed_shifted_term_residue_fiber_at_kernel_pole
    {bs : List ℤ} {τ : ℝ} (h : IsLetterWordFixedPoint bs τ)
    (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβ : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)))
    (hx : x < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / (letterWord bs 1 0 : ℝ) < x ↔
        (j : ℝ) / (letterWord bs 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) < β)
    (hreg : ∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ)
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)
        (x - ((m : ℕ) : ℝ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (letterWord bs 1 0 : ℝ)))
    (s : ℂ) (hs : s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂)
    (m : FiveTermIndex (letterWord bs)) :
    Tendsto (fun ζ : ℂ => (ζ - s) *
      fiveTermWordResidueKernel bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m : ℕ) : ℤ)
        (ζ - ((m : ℕ) : ℂ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            (letterWord bs 1 0 : ℂ))) (𝓝[≠] s)
      (𝓝 (wordCrossedResidueFiber bs τ ℓ v₁ v₂ w m s)) := by
  obtain ⟨hs₁, hs₂, _⟩ :=
    sicPack_wordCrossed_kernel_poles_inside_strip h.fixedPoint v₁ v₂ x hβ hx₂ s hs
  by_cases hp : ∃ k : ℤ,
      s = fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k
  · obtain ⟨k, rfl⟩ := hp
    rw [sicPack_wordCrossed_residue_fiber_eq_of_pole h ℓ v₁ v₂ w x hβ hx₂ m k hs₁ hs₂]
    exact tendsto_sub_mul_fiveTermWordResidueKernel_sub h ℓ w
      ((m : ℕ) : ℤ) k v₁ v₂
  · have hnot : ∀ k : ℤ,
        s ≠ fiveTermStripPolePosition (letterWord bs) τ ((m : ℕ) : ℤ) k := by
      simpa only [not_exists] using hp
    rw [sicPack_wordCrossed_residue_fiber_eq_zero_of_no_pole bs τ ℓ v₁ v₂ w m s hnot]
    have hP : s ∉ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F :=
      Finset.disjoint_left.mp (sicPack_wordCrossed_pole_sets_disjoint h.fixedPoint v₁ v₂ F) hs
    have hright := fiveTerm_strip_right_crossing h v₁ v₂ x hreg m
    have hright' : ¬ IsPeriodLatticePoint (τ : ℂ)
        (((x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) -
          (((m : ℕ) : ℤ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
            (letterWord bs 1 0 : ℝ)) : ℂ)) := by
      convert hright.lattice.base using 1
      push_cast
      ring_nf
    have hnum := sicPack_wordCrossed_numerator_order_nonneg_on_closed_strip h
      ((m : ℕ) : ℤ) x β F hx hgrid hF hright' s hs₂.le hP
    have hden := sicPack_wordCrossed_denominator_order_nonpos_on_strip h
      ((m : ℕ) : ℤ) v₁ v₂ x hβ s hs₁.le
    exact sicPack_wordCrossed_shifted_term_residue_zero h ℓ v₁ v₂ w m s hnot hnum hden
lemma sicPack_wordCrossed_residue_sum_residue_fibers_at_kernel_pole
    {bs : List ℤ} {τ : ℝ} (h : IsLetterWordFixedPoint bs τ)
    (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβ : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)))
    (hx : x < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / (letterWord bs 1 0 : ℝ) < x ↔
        (j : ℝ) / (letterWord bs 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) < β)
    (hreg : ∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ)
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)
        (x - ((m : ℕ) : ℝ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (letterWord bs 1 0 : ℝ)))
    (s : ℂ) (hs : s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂) :
    Tendsto (fun ζ : ℂ => (ζ - s) *
      fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
      (𝓝[≠] s)
      (𝓝 (∑ m : FiveTermIndex (letterWord bs),
        wordCrossedResidueFiber bs τ ℓ v₁ v₂ w m s)) := by
  have ht (m : FiveTermIndex (letterWord bs)) :=
    sicPack_wordCrossed_shifted_term_residue_fiber_at_kernel_pole h ℓ v₁ v₂ w x β F
      hβ hx₂ hx hgrid hF hreg s hs m
  have hsum := tendsto_finsetSum Finset.univ (fun m _ => ht m)
  convert hsum using 1
  funext ζ
  simp only [fiveTermWordResidueSum, Finset.mul_sum]
lemma sicPack_wordCrossed_product_residue_limits {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w x : ℝ) (F : Finset ℤ)
    (hβ : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)))
    (hx : x < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) <
        -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ) +
          fiveTermLatticeArgument (letterWord bs) τ v₁ v₂))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / (letterWord bs 1 0 : ℝ) < x ↔
        (j : ℝ) / (letterWord bs 1 0 : ℝ) <
          -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
            (letterWord bs 1 0 : ℝ) +
            fiveTermLatticeArgument (letterWord bs) τ v₁ v₂))) :
    ∃ RP : ℂ → ℂ,
      ∀ s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F,
        Tendsto (fun ζ : ℂ => (ζ - s) *
          fiveTermWordResidueSum bs ℓ v₁ w
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
          (𝓝[≠] s) (𝓝 (RP s)) := by
  have hprod (s : ℂ) (hs : s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F) :
      ∃ r : ℂ, Tendsto (fun ζ : ℂ => (ζ - s) *
        fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
        (𝓝[≠] s) (𝓝 r) := by
    obtain ⟨hlo, hhi, _⟩ := sicPack_wordCrossed_product_poles_inside_strip h.fixedPoint
      v₁ v₂ x F hx hF hgrid s hs
    have hK : s ∉ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ :=
      Finset.disjoint_right.mp (sicPack_wordCrossed_pole_sets_disjoint h.fixedPoint v₁ v₂ F) hs
    exact sicPack_wordCrossed_residue_sum_residue_exists_at_product_pole h ℓ v₁ v₂ w x
      hβ hx₂ s hlo.le hhi.le hK
  let RP : ℂ → ℂ := fun s =>
    if hs : s ∈ sicPack_wordCrossedProductPoleSet (letterWord bs) τ F then
      Classical.choose (hprod s hs) else 0
  refine ⟨RP, ?_⟩
  intro s hs
  simpa [RP, hs] using Classical.choose_spec (hprod s hs)
lemma sicPack_wordCrossed_integral_of_residue_limits {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβeq : β = -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂))
    (hβ : β < x)
    (hx₂ : x < β +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)))
    (hx : x < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / (letterWord bs 1 0 : ℝ) < x ↔
        (j : ℝ) / (letterWord bs 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / (letterWord bs 1 0 : ℝ) < β)
    (hreg : ∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ)
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)
        (x - ((m : ℕ) : ℝ) *
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ / (letterWord bs 1 0 : ℝ)))
    (hupper : (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ <
      fiveTermUpperRate (letterWord bs) ℓ w τ)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ v₁ w
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ < 0)
    (R : ℂ → ℂ)
    (hR : ∀ s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
        sicPack_wordCrossedProductPoleSet (letterWord bs) τ F,
      Tendsto (fun ζ : ℂ => (ζ - s) *
        fiveTermWordResidueSum bs ℓ v₁ w
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ζ)
        (𝓝[≠] s) (𝓝 (R s))) :
    (∫ t : ℝ, fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((x : ℂ) + t * I) * I) -
      (∫ t : ℝ, fiveTermWordResidueSum bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ
        (((x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) + t * I) * I) =
      -(2 * Real.pi * I) *
        ∑ s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
          sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, R s := by
  have hβ' : -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) < x := by
    simpa only [hβeq] using hβ
  have hx₂' : x < -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) +
      fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        ((letterWord bs 1 0 : ℝ) * (finiteDilogOrder (letterWord bs) : ℝ)) := by
    simpa only [hβeq] using hx₂
  let L : ℂ → ℂ := fiveTermWordResidueSum bs ℓ v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ
  let b : ℝ := x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
    (letterWord bs 1 0 : ℝ)
  have hright (m : FiveTermIndex (letterWord bs)) :
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ)
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)
        (b - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ)) :=
    fiveTerm_strip_right_crossing h v₁ v₂ x hreg m
  have hintleft := integrable_fiveTermWordResidueSum h ℓ v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) x hreg hupper hlower
  have hintright := integrable_fiveTermWordResidueSum h ℓ v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) b hright hupper hlower
  have hbottom := tendsto_intervalIntegral_fiveTermWordResidueSum_lower h ℓ v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) x b hlower
  have htop := tendsto_intervalIntegral_fiveTermWordResidueSum_upper h ℓ v₁ w
    (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) x b hupper
  have hrect : ∀ᶠ Y : ℝ in atTop,
      (∫ t : ℝ in x..b, L ((t : ℂ) + (-Y) * I)) -
      (∫ t : ℝ in x..b, L ((t : ℂ) + Y * I)) +
      I • (∫ t : ℝ in -Y..Y, L ((b : ℂ) + t * I)) -
      I • (∫ t : ℝ in -Y..Y, L ((x : ℂ) + t * I)) =
        2 * Real.pi * I *
          ∑ s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
            sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, R s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    simpa only [L, b] using sicPack_wordCrossed_rectangle_identity_of_residue_limits
      h ℓ v₁ v₂ w x β F hβeq hβ' hx₂' hx hgrid hF hreg R hR Y hY
  simpa only [L, b] using integral_vertical_sub_eq_neg_residue_of_rectangle
    L x b (∑ s ∈ sicPack_wordCrossedKernelPoleSet (letterWord bs) τ v₁ v₂ ∪
      sicPack_wordCrossedProductPoleSet (letterWord bs) τ F, R s)
    hintleft hintright hbottom htop hrect
end SIC
end
end
