import Conjectures.QuantumProblems.SicAllDimensions.P031
import Conjectures.QuantumProblems.SicAllDimensions.P080

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_beta_eq_spacing_index (d : ℕ) (hd : 3 < d) (v₁ v₂ : ℤ) :
    -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) =
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)) *
        (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) := by
  have h := principalFiveTermLatticeArgument_add_mul_eq d hd v₁ v₂
  linear_combination -h
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_spacing_pos (d : ℕ) (hd : 3 < d) :
    0 < (principalRoot d ^ 3 - 1) /
      (((principalA d) 1 0 : ℝ) *
        (principalFiveTermUpperIndexBound d : ℝ)) := by
  apply div_pos
  · exact sub_pos.mpr (one_lt_principalRoot_pow_three d hd)
  · exact mul_pos (by exact_mod_cast principalA_lowerLeft_pos d hd)
      (by exact_mod_cast principalFiveTermUpperIndexBound_pos d hd)
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_width_eq_spacing_mul_bound (d : ℕ) (hd : 3 < d) :
    (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) =
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)) *
        (principalFiveTermUpperIndexBound d : ℝ) := by
  have hc : ((principalA d) 1 0 : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast principalA_lowerLeft_pos d hd)
  have hH : (principalFiveTermUpperIndexBound d : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast principalFiveTermUpperIndexBound_pos d hd)
  field_simp
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_width_ge_beta (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ)
    (hv : principalFiveTermLatticeIndex d v₁ v₂ ≤
      principalFiveTermUpperIndexBound d) :
    -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) ≤
      (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) := by
  rw [sicPack_crossed_beta_eq_spacing_index d hd v₁ v₂,
    sicPack_crossed_width_eq_spacing_mul_bound d hd]
  have hvR : (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) ≤
      (principalFiveTermUpperIndexBound d : ℝ) := by exact_mod_cast hv
  exact mul_le_mul_of_nonneg_left hvR (sicPack_crossed_spacing_pos d hd).le
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_kernel_mem_window_of_closed_strip (d : ℕ) (hd : 3 < d)
    (v₁ v₂ m k : ℤ) (x : ℝ)
    (hx₁ : -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (hm : 0 ≤ m ∧ m < (d : ℤ) * ((d : ℤ) - 2))
    (hlo : x ≤ (principalFiveTermStripPolePosition d m k).re)
    (hhi : (principalFiveTermStripPolePosition d m k).re ≤
      x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)) :
    (m, k) ∈ principalFiveTermWindow d
      (-principalFiveTermUpperIndexBound d -
        principalFiveTermLatticeIndex d v₁ v₂) := by
  let a : ℝ := (principalRoot d ^ 3 - 1) /
    (((principalA d) 1 0 : ℝ) *
      (principalFiveTermUpperIndexBound d : ℝ))
  have ha : 0 < a := sicPack_crossed_spacing_pos d hd
  have hβ := sicPack_crossed_beta_eq_spacing_index d hd v₁ v₂
  have hwidth := sicPack_crossed_width_eq_spacing_mul_bound d hd
  have hpos := principalFiveTermLatticeArgument_add_mul_eq d hd m k
  have hpos' : (principalFiveTermStripPolePosition d m k).re =
      -a * (principalFiveTermLatticeIndex d m k : ℝ) := by
    simp only [principalFiveTermStripPolePosition, Complex.ofReal_re]
    dsimp [a]
    linear_combination hpos
  have hx₁' : a * (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) < x := by
    rwa [← hβ]
  have hx₂' : x < a * ((principalFiveTermLatticeIndex d v₁ v₂ : ℝ) + 1) := by
    rw [hβ] at hx₂
    convert hx₂ using 1
    ring
  have hw : -principalFiveTermUpperIndexBound d -
      principalFiveTermLatticeIndex d v₁ v₂ ≤
        principalFiveTermLatticeIndex d m k ∧
      principalFiveTermLatticeIndex d m k <
        -principalFiveTermLatticeIndex d v₁ v₂ := by
    have hlo' : x ≤ -a * (principalFiveTermLatticeIndex d m k : ℝ) := by
      rwa [← hpos']
    have hhi' : -a * (principalFiveTermLatticeIndex d m k : ℝ) ≤
        x + a * (principalFiveTermUpperIndexBound d : ℝ) := by
      rwa [← hpos', ← hwidth]
    constructor
    · by_contra hn
      have hS : principalFiveTermLatticeIndex d m k ≤
          -principalFiveTermUpperIndexBound d -
            principalFiveTermLatticeIndex d v₁ v₂ - 1 := by omega
      have hSR : (principalFiveTermLatticeIndex d m k : ℝ) ≤
          -(principalFiveTermUpperIndexBound d : ℝ) -
            (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) - 1 := by
        exact_mod_cast hS
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr
        (show (0 : ℝ) ≤ -(principalFiveTermUpperIndexBound d : ℝ) -
          (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) - 1 -
            (principalFiveTermLatticeIndex d m k : ℝ) by linarith))]
    · by_contra hn
      have hS : -principalFiveTermLatticeIndex d v₁ v₂ ≤
          principalFiveTermLatticeIndex d m k := by omega
      have hSR : -(principalFiveTermLatticeIndex d v₁ v₂ : ℝ) ≤
          (principalFiveTermLatticeIndex d m k : ℝ) := by exact_mod_cast hS
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr
        (show (0 : ℝ) ≤ (principalFiveTermLatticeIndex d m k : ℝ) +
          (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) by linarith))]
  apply (mem_principalFiveTermWindow d hd _ (m,k)).2
  refine ⟨hm.1, hm.2, hw.1, ?_⟩
  change principalFiveTermLatticeIndex d m k <
    -principalFiveTermUpperIndexBound d -
      principalFiveTermLatticeIndex d v₁ v₂ + principalFiveTermUpperIndexBound d
  omega
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_kernel_mem_window_iff_mem_strip (d : ℕ) (hd : 3 < d)
    (v₁ v₂ m k : ℤ) (x : ℝ)
    (hx₁ : -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (hm : 0 ≤ m ∧ m < (d : ℤ) * ((d : ℤ) - 2)) :
    (m, k) ∈ principalFiveTermWindow d
      (-principalFiveTermUpperIndexBound d -
        principalFiveTermLatticeIndex d v₁ v₂) ↔
      x < principalFiveTermLatticeArgument d m k +
          (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) ∧
        principalFiveTermLatticeArgument d m k +
          (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) <
          x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) := by
  let a : ℝ := (principalRoot d ^ 3 - 1) /
    (((principalA d) 1 0 : ℝ) *
      (principalFiveTermUpperIndexBound d : ℝ))
  have ha : 0 < a := sicPack_crossed_spacing_pos d hd
  have hβ := sicPack_crossed_beta_eq_spacing_index d hd v₁ v₂
  have hwidth := sicPack_crossed_width_eq_spacing_mul_bound d hd
  have hpos := principalFiveTermLatticeArgument_add_mul_eq d hd m k
  have hpos' : principalFiveTermLatticeArgument d m k +
      (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) =
      -a * (principalFiveTermLatticeIndex d m k : ℝ) := by
    dsimp [a]
    linear_combination hpos
  have hx₁' : a * (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) < x := by
    rwa [← hβ]
  have hx₂' : x < a * ((principalFiveTermLatticeIndex d v₁ v₂ : ℝ) + 1) := by
    rw [hβ] at hx₂
    convert hx₂ using 1
    ring
  constructor
  · intro hmem
    obtain ⟨_, _, hlo, hhi⟩ :=
      (mem_principalFiveTermWindow d hd _ (m, k)).1 hmem
    change principalFiveTermLatticeIndex d m k <
      -principalFiveTermUpperIndexBound d -
        principalFiveTermLatticeIndex d v₁ v₂ +
          principalFiveTermUpperIndexBound d at hhi
    have hhiR : (principalFiveTermLatticeIndex d m k : ℝ) ≤
        -(principalFiveTermLatticeIndex d v₁ v₂ : ℝ) - 1 := by
      exact_mod_cast (show principalFiveTermLatticeIndex d m k ≤
        -principalFiveTermLatticeIndex d v₁ v₂ - 1 by omega)
    have hloR : -(principalFiveTermUpperIndexBound d : ℝ) -
        (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) ≤
          (principalFiveTermLatticeIndex d m k : ℝ) := by exact_mod_cast hlo
    rw [hpos', hwidth]
    constructor
    · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr
        (show (0 : ℝ) ≤ -(principalFiveTermLatticeIndex d v₁ v₂ : ℝ) - 1 -
          (principalFiveTermLatticeIndex d m k : ℝ) by linarith))]
    · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr
        (show (0 : ℝ) ≤ (principalFiveTermLatticeIndex d m k : ℝ) +
          (principalFiveTermUpperIndexBound d : ℝ) +
          (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) by linarith))]
  · rintro ⟨hlo, hhi⟩
    apply sicPack_crossed_kernel_mem_window_of_closed_strip d hd v₁ v₂ m k x hx₁ hx₂ hm
    · simpa only [principalFiveTermStripPolePosition, Complex.ofReal_re,
        Int.cast_natCast] using le_of_lt hlo
    · simpa only [principalFiveTermStripPolePosition, Complex.ofReal_re,
        Int.cast_natCast] using le_of_lt hhi
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_numerator_pole_arithmetic (d : ℕ) (hd : 3 < d)
    (m k l : ℤ)
    (hK : 0 < k + m)
    (hQ : (1 - (d : ℤ)) * k - (d : ℤ) * ((d : ℤ) - 2) * l ≤ 0)
    (hz : (k : ℝ) * principalRoot d + l +
      (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) <
      (2 * principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)) :
    k + m = 1 ∧
      1 ≤ 1 + ((d : ℤ) - 1) * k + (principalA d) 1 0 * l ∧
      (k : ℝ) * principalRoot d + l +
        (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) =
        (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
          ((1 + ((d : ℤ) - 1) * k + (principalA d) 1 0 * l : ℤ) : ℝ) /
            ((principalA d) 1 0 : ℝ) := by
  let ε : ℝ := principalRoot d ^ 3
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  let K : ℤ := k + m
  let J : ℤ := 1 + ((d : ℤ) - 1) * k + (principalA d) 1 0 * l
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast principalA_lowerLeft_pos d hd
  have hε : 0 < ε := pow_pos (principalRoot_pos d hd) 3
  have hJ : 1 ≤ J := by
    dsimp [J]
    have hA : (principalA d) 1 0 = (d : ℤ) * ((d : ℤ) - 2) := by simp [coe_principalA]
    rw [hA]
    have hQ' : 0 ≤ ((d : ℤ) - 1) * k + (d : ℤ) * ((d : ℤ) - 2) * l := by
      have hrewrite : (1 - (d : ℤ)) * k - (d : ℤ) * ((d : ℤ) - 2) * l =
          -(((d : ℤ) - 1) * k + (d : ℤ) * ((d : ℤ) - 2) * l) := by ring
      rw [hrewrite] at hQ
      omega
    omega
  have heq : (k : ℝ) * principalRoot d + l + (m : ℝ) * ε / c =
      ((K : ℝ) * ε + (J : ℝ) - 1) / c := by
    have hε' := principalRoot_pow_three_eq d hd
    have hc' : c = (d : ℝ) * ((d : ℝ) - 2) := by simp [c, coe_principalA]
    have hlin : c * principalRoot d = ε + (d : ℝ) - 1 := by
      dsimp [ε]
      rw [hc']
      linarith
    apply (eq_div_iff hc.ne').2
    calc
      ((k : ℝ) * principalRoot d + l + (m : ℝ) * ε / c) * c =
          (k : ℝ) * (c * principalRoot d) + (l : ℝ) * c + (m : ℝ) * ε := by
            field_simp [hc.ne']
      _ = ((K : ℝ) * ε + (J : ℝ) - 1) := by
        rw [hlin]
        dsimp [K, J]
        push_cast
        ring
  have hKle : K ≤ 1 := by
    by_contra hn
    have hKtwo : 2 ≤ K := by omega
    have hKtwoR : (2 : ℝ) ≤ K := by exact_mod_cast hKtwo
    have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hmult : 2 * ε ≤ (K : ℝ) * ε := by
      exact mul_le_mul_of_nonneg_right hKtwoR hε.le
    have hz' := hz
    change (k : ℝ) * principalRoot d + l + (m : ℝ) * ε / c <
      (2 * ε - 1) / c at hz'
    rw [heq] at hz'
    have hz'' := (div_lt_div_iff_of_pos_right hc).mp hz'
    linarith
  have hKone : K = 1 := by omega
  refine ⟨hKone, hJ, ?_⟩
  rw [heq, hKone]
  dsimp [ε, c, J]
  ring
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_residue_rates (d : ℕ) (hd : 3 < d)
    (u₁ u₂ v₁ v₂ : ℤ)
    (hu : 0 ≤ principalFiveTermLatticeIndex d u₁ u₂ ∧
      principalFiveTermLatticeIndex d u₁ u₂ < principalFiveTermUpperIndexBound d)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d) :
    (principalRoot d ^ 3)⁻¹ < principalFiveTermUpperRate d (u₁ + 1)
      (principalFiveTermLatticeArgument d u₁ u₂) ∧
    principalFiveTermLowerRate d (u₁ + 1) v₁
      (principalFiveTermLatticeArgument d u₁ u₂)
      (principalFiveTermLatticeArgument d v₁ v₂) < 0 := by
  have huRate := (principalFiveTermLatticeRate_lt_one_sub_inv_iff d hd u₁ u₂).2 hu.2
  have huvRate := (principalFiveTermLatticeRates_add_pos_iff d hd u₁ u₂ v₁ v₂).2
    (show 0 < principalFiveTermLatticeIndex d u₁ u₂ +
      principalFiveTermLatticeIndex d v₁ v₂ by omega)
  rw [principalFiveTermUpperRate_latticeArgument d hd,
    principalFiveTermLowerRate_latticeArgument d hd]
  constructor <;> linarith
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_raw_numerator_pole_location (d : ℕ) (hd : 3 < d)
    (m : ℤ) (ζ : ℂ) (x : ℝ)
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hz : ζ.re ≤ x + (principalRoot d ^ 3 - 1) /
      ((principalA d) 1 0 : ℝ))
    (hord : meromorphicOrderAt (principalFaddeev d m 0)
      (ζ - (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) < 0) :
    ∃ j : ℤ, 1 ≤ j ∧
      ζ = ((principalRoot d ^ 3 - 1) /
        ((principalA d) 1 0 : ℝ) +
          (j : ℝ) / ((principalA d) 1 0 : ℝ) : ℂ) ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) ≤ x := by
  let z : ℂ := ζ - (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
    ((principalA d) 1 0 : ℂ)
  have hlat : IsPeriodLatticePoint (principalRoot d : ℂ) z := by
    by_contra hn
    have ho := meromorphicOrderAt_principalFaddeev_eq_zero
      d hd m 0 z hn
    change meromorphicOrderAt (principalFaddeev d m 0) z < 0 at hord
    rw [ho] at hord
    exact (not_lt.mpr le_rfl) hord
  rcases hlat with ⟨l, k, hk⟩
  have horder : meromorphicOrderAt (principalFaddeev d m 0)
      ((k : ℂ) * (principalRoot d : ℂ) + l) < 0 := by
    change meromorphicOrderAt (principalFaddeev d m 0) z < 0 at hord
    rw [hk] at hord
    simpa only [add_comm] using hord
  obtain ⟨hK, hQ⟩ :=
    (meromorphicOrderAt_principalFaddeev_neg_iff d hd m 0 k l).1 horder
  have hζ : ζ = ((k : ℝ) * principalRoot d + l +
      (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) : ℂ) := by
    have hc : ((principalA d) 1 0 : ℂ) =
        (((principalA d) 1 0 : ℝ) : ℂ) := by norm_cast
    have hz' : ζ = ((l : ℂ) + (k : ℂ) * (principalRoot d : ℂ)) +
        (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ) := by
      dsimp [z] at hk
      linear_combination hk
    rw [hz', hc]
    push_cast
    ring
  have hc : 0 < ((principalA d) 1 0 : ℝ) := by
    exact_mod_cast principalA_lowerLeft_pos d hd
  have hzreal : ζ.re = (k : ℝ) * principalRoot d + l +
      (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) := by
    rw [hζ]
    norm_cast
  have hupper : (k : ℝ) * principalRoot d + l +
      (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) <
      (2 * principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) := by
    rw [hzreal] at hz
    have hsum : principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
        (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) =
        (2 * principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) := by ring
    linarith
  obtain ⟨hKone, hjpos, heq⟩ := sicPack_crossed_numerator_pole_arithmetic d hd m k l hK
    (by simpa only [add_zero] using hQ) hupper
  let j : ℤ := 1 + ((d : ℤ) - 1) * k + (principalA d) 1 0 * l
  refine ⟨j, hjpos, ?_, ?_⟩
  · rw [hζ]
    exact_mod_cast heq
  · have hζr : ζ.re = (principalRoot d ^ 3 - 1) /
        ((principalA d) 1 0 : ℝ) +
          (j : ℝ) / ((principalA d) 1 0 : ℝ) := by
      rw [hzreal]
      exact heq
    rw [hζr] at hz
    linarith
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_denominator_order_nonpos_at_rational (d : ℕ) (hd : 3 < d)
    (m v₁ v₂ j : ℤ) (hj : 0 ≤ j)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂) :
    meromorphicOrderAt
      (fun z : ℂ => principalFaddeev d (m + v₁) 0
        (z + principalFiveTermLatticeArgument d v₁ v₂))
      ((j : ℂ) / ((principalA d) 1 0 : ℂ) -
        (m : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ)) ≤ 0 := by
  let V := principalFiveTermLatticeIndex d v₁ v₂
  let c : ℤ := (principalA d) 1 0
  let H := principalFiveTermUpperIndexBound d
  let y := principalFiveTermLatticeArgument d v₁ v₂
  let ε := principalRoot d ^ 3
  let Z : ℂ := (j : ℂ) / ((principalA d) 1 0 : ℂ) -
    (m : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ) +
      (principalFiveTermLatticeArgument d v₁ v₂ : ℂ)
  rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
  change meromorphicOrderAt (principalFaddeev d (m + v₁) 0) Z ≤ 0
  by_cases hlat : IsPeriodLatticePoint (principalRoot d : ℂ) Z
  · rcases hlat with ⟨l, k, hk⟩
    by_contra hn
    have hpos : 0 < meromorphicOrderAt (principalFaddeev d (m + v₁) 0)
        ((k : ℂ) * (principalRoot d : ℂ) + l) := by
      change ¬ meromorphicOrderAt (principalFaddeev d (m + v₁) 0) Z ≤ 0 at hn
      rw [hk] at hn
      simpa only [add_comm, not_le] using hn
    obtain ⟨hK, hQ⟩ :=
      (meromorphicOrderAt_principalFaddeev_pos_iff d hd (m + v₁) 0 k l).1 hpos
    have hρ : Irrational (principalRoot d) := principalRoot_irrational d hd
    have hc : 0 < c := principalA_lowerLeft_pos d hd
    have hH : 0 < H := principalFiveTermUpperIndexBound_pos d hd
    have hV : 0 < V := by omega
    have hε : ε = (c : ℝ) * principalRoot d + 1 - d := by
      convert principalRoot_pow_three_eq d hd using 1
      simp [c, coe_principalA]
      ring
    have hy : y = -((v₁ : ℝ) * ε / c) -
        (ε - 1) * V / ((c : ℝ) * (H : ℝ)) := by
      have h := principalFiveTermLatticeArgument_add_mul_eq d hd v₁ v₂
      dsimp [y, ε, c, H, V]
      linear_combination h
    have harg : (j : ℝ) / c - ((m + v₁ : ℤ) : ℝ) * ε / c -
        (ε - 1) * V / ((c : ℝ) * (H : ℝ)) =
        (k : ℝ) * principalRoot d + l := by
      have hkre := congrArg Complex.re hk
      dsimp [Z] at hkre
      norm_cast at hkre
      rw [Rat.cast_divInt] at hkre
      rw [show principalFiveTermLatticeArgument d v₁ v₂ =
        -((v₁ : ℝ) * ε / c) - (ε - 1) * V / ((c : ℝ) * (H : ℝ)) from hy] at hkre
      dsimp [c, ε, H, V] at hkre ⊢
      push_cast at hkre ⊢
      convert hkre using 1 <;> ring
    have hQneg := faddeevCrossedDenominatorIndex_neg
      (principalRoot d) ε d c H V m v₁ j k l hρ hc hH hV hj hε harg
    have hQneg' : (1 - (d : ℤ)) * k - (d : ℤ) * ((d : ℤ) - 2) * l < 0 := by
      simpa [c, coe_principalA] using hQneg
    omega
  · rw [meromorphicOrderAt_principalFaddeev_eq_zero
      d hd (m + v₁) 0 Z hlat]
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_kernel_position_ne_rational (d : ℕ) (hd : 3 < d)
    (m k j : ℤ) (hj : 0 < j) :
    principalFiveTermStripPolePosition d m k ≠
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) : ℂ) := by
  intro heq
  have hpos := principalFiveTermLatticeArgument_add_mul_eq d hd m k
  have hreal := congrArg Complex.re heq
  have hc : 0 < ((principalA d) 1 0 : ℝ) := by
    exact_mod_cast principalA_lowerLeft_pos d hd
  have hH : 0 < (principalFiveTermUpperIndexBound d : ℝ) := by
    exact_mod_cast principalFiveTermUpperIndexBound_pos d hd
  have hlin : (principalRoot d ^ 3 - 1) *
      principalFiveTermLatticeIndex d m k =
      -(j : ℝ) * principalFiveTermUpperIndexBound d := by
    simp only [principalFiveTermStripPolePosition, Complex.ofReal_re] at hreal
    norm_cast at hreal
    rw [Rat.cast_divInt] at hreal
    rw [hreal] at hpos
    field_simp [hc.ne', hH.ne'] at hpos ⊢
    nlinarith
  have hS : principalFiveTermLatticeIndex d m k ≠ 0 := by
    intro hzero
    rw [hzero] at hlin
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have hzero' : (j : ℝ) * (principalFiveTermUpperIndexBound d : ℝ) = 0 := by
      simpa using hlin.symm
    exact (mul_ne_zero hjR.ne' hH.ne') hzero'
  have hSreal : (principalFiveTermLatticeIndex d m k : ℝ) ≠ 0 := by exact_mod_cast hS
  have heps : principalRoot d ^ 3 - 1 =
      (-(j : ℝ) * principalFiveTermUpperIndexBound d) /
        principalFiveTermLatticeIndex d m k := by
    exact (eq_div_iff hSreal).2 hlin
  have hrat : ∃ q : ℚ, (q : ℝ) = principalRoot d ^ 3 - 1 := by
    refine ⟨(-(j : ℚ) * principalFiveTermUpperIndexBound d) /
      principalFiveTermLatticeIndex d m k, ?_⟩
    push_cast
    exact heps.symm
  exact principalRoot_pow_three_sub_one_irrational d hd hrat
def sicPack_crossedKernelPoleSet (d : ℕ) (v₁ v₂ : ℤ) : Finset ℂ :=
  (principalFiveTermWindow d
    (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂)).image
      (fun mk => principalFiveTermStripPolePosition d mk.1 mk.2)
def sicPack_crossedProductPoleSet (d : ℕ) (F : Finset ℤ) : Finset ℂ :=
  (F.filter (0 < ·)).image (fun (j : ℤ) =>
    (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
      (j : ℝ) / ((principalA d) 1 0 : ℝ)) : ℂ))
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_product_position_injective (d : ℕ) (hd : 3 < d) :
    Function.Injective (fun (j : ℤ) =>
      (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
        (j : ℝ) / ((principalA d) 1 0 : ℝ)) : ℂ)) := by
  intro j k h
  have hreal : (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
      (j : ℝ) / ((principalA d) 1 0 : ℝ) =
      (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
      (k : ℝ) / ((principalA d) 1 0 : ℝ) := by
    dsimp at h
    exact_mod_cast h
  have hc : ((principalA d) 1 0 : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  have hjk : (j : ℝ) = k := by
    apply (div_left_inj' hc).mp
    linarith
  exact_mod_cast hjk
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_kernel_position_sub_width (d : ℕ) (hd : 3 < d)
    (m k : ℤ) :
    principalFiveTermStripPolePosition d (m - d) (k + d) =
      principalFiveTermStripPolePosition d m k -
        (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)) : ℂ) := by
  have hS : principalFiveTermLatticeIndex d (m - d) (k + d) =
      principalFiveTermLatticeIndex d m k + principalFiveTermUpperIndexBound d := by
    simp [principalFiveTermLatticeIndex, principalFiveTermUpperIndexBound]
    ring
  have hpos1 := principalFiveTermLatticeArgument_add_mul_eq d hd (m - d) (k + d)
  have hpos2 := principalFiveTermLatticeArgument_add_mul_eq d hd m k
  have hc : ((principalA d) 1 0 : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  have hH : (principalFiveTermUpperIndexBound d : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalFiveTermUpperIndexBound_pos d hd))
  dsimp [principalFiveTermStripPolePosition]
  norm_cast
  rw [hS] at hpos1
  rw [hpos1, hpos2]
  push_cast
  field_simp [hc, hH]
  ring
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_kernel_product_positions_disjoint (d : ℕ) (hd : 3 < d)
    (m k j : ℤ) (hj : 0 < j) :
    principalFiveTermStripPolePosition d m k ≠
      (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
        (j : ℝ) / ((principalA d) 1 0 : ℝ)) : ℂ) := by
  intro heq
  have hshift := sicPack_crossed_kernel_position_sub_width d hd m k
  rw [heq] at hshift
  have hrational : principalFiveTermStripPolePosition d (m - d) (k + d) =
      (((j : ℝ) / ((principalA d) 1 0 : ℝ)) : ℂ) := by
    convert hshift using 1
    push_cast
    ring
  exact sicPack_crossed_kernel_position_ne_rational d hd (m - d) (k + d) j hj hrational
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_numerator_order_nonneg_on_closed_strip (d : ℕ) (hd : 3 < d)
    (m : ℤ) (x β : ℝ) (F : Finset ℤ)
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) < x ↔
        (j : ℝ) / ((principalA d) 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < β)
    (hreg : ¬ IsPeriodLatticePoint (principalRoot d : ℂ)
      (((x + (principalRoot d ^ 3 - 1) /
        ((principalA d) 1 0 : ℝ) -
        (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)) : ℂ)))
    (z : ℂ) (hz : z.re ≤ x + (principalRoot d ^ 3 - 1) /
      ((principalA d) 1 0 : ℝ))
    (hnot : z ∉ sicPack_crossedProductPoleSet d F) :
    0 ≤ meromorphicOrderAt (principalFaddeev d m 0)
      (z - (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) := by
  by_contra hn
  have hneg : meromorphicOrderAt (principalFaddeev d m 0)
      (z - (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) < 0 := by
    simpa only [not_le] using hn
  obtain ⟨j, hj, hjz, hjx⟩ := sicPack_crossed_raw_numerator_pole_location d hd m z x hx hz hneg
  by_cases hstrict : (j : ℝ) / ((principalA d) 1 0 : ℝ) < x
  · have hmem : j ∈ F := (hF j).2 ⟨by omega, (hgrid j (by omega)).1 hstrict⟩
    apply hnot
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hmem, by omega⟩, hjz.symm⟩
  · have heq : (j : ℝ) / ((principalA d) 1 0 : ℝ) = x := by linarith
    have hzreal : z = ((x + (principalRoot d ^ 3 - 1) /
        ((principalA d) 1 0 : ℝ)) : ℂ) := by
      rw [hjz]
      exact_mod_cast (show
        (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
          (j : ℝ) / ((principalA d) 1 0 : ℝ) =
          x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) by
            rw [heq]
            ring)
    apply hreg
    have hlat : IsPeriodLatticePoint (principalRoot d : ℂ)
        (z - (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ)) := by
      by_contra hnl
      have ho := meromorphicOrderAt_principalFaddeev_eq_zero
        d hd m 0 _ hnl
      rw [ho] at hneg
      exact (not_lt.mpr le_rfl) hneg
    convert hlat using 1
    rw [hzreal]
    norm_cast
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_denominator_order_nonpos_on_strip (d : ℕ) (hd : 3 < d)
    (m v₁ v₂ : ℤ) (x : ℝ)
    (hx : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (z : ℂ) (hz : x ≤ z.re) :
    meromorphicOrderAt
      (fun ζ : ℂ => principalFaddeev d (m + v₁) 0
        (ζ + principalFiveTermLatticeArgument d v₁ v₂))
      (z - (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) ≤ 0 := by
  apply meromorphicOrderAt_principalFaddeev_add_nonpos d hd m v₁
    (principalFiveTermLatticeArgument d v₁ v₂)
  have hreal :
      (z - (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)).re =
      z.re - (m : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) := by
    norm_cast
  rw [hreal]
  have hsum : -((m + v₁ : ℤ) : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) - principalFiveTermLatticeArgument d v₁ v₂ =
      -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
          principalFiveTermLatticeArgument d v₁ v₂) -
        (m : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ) := by
    push_cast
    ring
  rw [hsum]
  linarith
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_no_kernel_pole_outside_set (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) (x : ℝ)
    (hx₁ : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (z : ℂ) (hz₁ : x ≤ z.re)
    (hz₂ : z.re ≤ x + (principalRoot d ^ 3 - 1) /
      ((principalA d) 1 0 : ℝ))
    (hnot : z ∉ sicPack_crossedKernelPoleSet d v₁ v₂)
    (m : FiveTermIndex (principalA d)) (k : ℤ) :
    z ≠ principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k := by
  intro heq
  have hm := principalFiveTermIndex_range d hd m
  have hmem := sicPack_crossed_kernel_mem_window_of_closed_strip d hd v₁ v₂
    ((m : ℕ) : ℤ) k x hx₁ hx₂ hm
    (by rw [← heq]; exact hz₁) (by rw [← heq]; exact hz₂)
  apply hnot
  exact Finset.mem_image.mpr ⟨(((m : ℕ) : ℤ), k), hmem, heq.symm⟩
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_kernel_poles_inside_strip (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) (x : ℝ)
    (hx₁ : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (s : ℂ) (hs : s ∈ sicPack_crossedKernelPoleSet d v₁ v₂) :
    x < s.re ∧ s.re < x + (principalRoot d ^ 3 - 1) /
      ((principalA d) 1 0 : ℝ) ∧ s.im = 0 := by
  obtain ⟨⟨m,k⟩, hmk, rfl⟩ := Finset.mem_image.mp hs
  have hm := (mem_principalFiveTermWindow d hd _ (m,k)).mp hmk
  have hstrip := (sicPack_crossed_kernel_mem_window_iff_mem_strip d hd v₁ v₂ m k x
    hx₁ hx₂ ⟨hm.1, hm.2.1⟩).1 hmk
  simpa only [principalFiveTermStripPolePosition, Complex.ofReal_re,
    Complex.ofReal_im] using (show
      x < principalFiveTermLatticeArgument d m k +
        (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) ∧
      principalFiveTermLatticeArgument d m k +
        (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) <
        x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) ∧
      (0 : ℝ) = 0 from ⟨hstrip.1,hstrip.2,rfl⟩)
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_product_poles_inside_strip (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) (x : ℝ) (F : Finset ℤ)
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) <
        -((v₁ : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ) +
            principalFiveTermLatticeArgument d v₁ v₂))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) < x ↔
        (j : ℝ) / ((principalA d) 1 0 : ℝ) <
          -((v₁ : ℝ) * principalRoot d ^ 3 /
            ((principalA d) 1 0 : ℝ) +
              principalFiveTermLatticeArgument d v₁ v₂)))
    (s : ℂ) (hs : s ∈ sicPack_crossedProductPoleSet d F) :
    x < s.re ∧ s.re < x + (principalRoot d ^ 3 - 1) /
      ((principalA d) 1 0 : ℝ) ∧ s.im = 0 := by
  obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hjF, hj⟩ := Finset.mem_filter.mp hjF
  have hc : 0 < ((principalA d) 1 0 : ℝ) := by
    exact_mod_cast principalA_lowerLeft_pos d hd
  have hjpos : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjx : (j : ℝ) / ((principalA d) 1 0 : ℝ) < x :=
    (hgrid j (by omega)).2 ((hF j).1 hjF).2
  have hdiv : 1 / ((principalA d) 1 0 : ℝ) ≤
      (j : ℝ) / ((principalA d) 1 0 : ℝ) :=
    (div_le_div_iff_of_pos_right hc).2 hjpos
  have hε : (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) +
      1 / ((principalA d) 1 0 : ℝ) =
      principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) := by ring
  norm_cast
  rw [Rat.cast_divInt]
  refine ⟨?_, ?_, rfl⟩
  · linarith
  · linarith
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_pole_sets_disjoint (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) (F : Finset ℤ) :
    Disjoint (sicPack_crossedKernelPoleSet d v₁ v₂) (sicPack_crossedProductPoleSet d F) := by
  apply Finset.disjoint_left.mpr
  intro s hK hP
  obtain ⟨⟨m,k⟩, _, rfl⟩ := Finset.mem_image.mp hK
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hP
  have hjpos : 0 < j := (Finset.mem_filter.mp hj).2
  exact sicPack_crossed_kernel_product_positions_disjoint d hd m k j hjpos heq.symm
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_shifted_term_order_ge_bound (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (m : FiveTermIndex (principalA d))
    (z : ℂ) (b : ℤ)
    (hnot : ∀ k : ℤ, z ≠ principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k)
    (hnum : ((b : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (principalFaddeev d ((m : ℕ) : ℤ) 0)
        (z - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ)))
    (hden : meromorphicOrderAt
      (fun ζ : ℂ => principalFaddeev d (((m : ℕ) : ℤ) + v₁) 0
        (ζ + principalFiveTermLatticeArgument d v₁ v₂))
      (z - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) ≤ 0) :
    ((b : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      (fun ζ => principalFiveTermResidueKernel d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ))) z := by
  let c : ℂ := ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
    ((principalA d) 1 0 : ℂ)
  have hpole : ∀ k : ℤ, z - c ≠ principalFiveTermLatticeArgument d ((m : ℕ) : ℤ) k := by
    intro k hk
    apply hnot k
    calc
      z = (z - c) + c := by ring
      _ = _ := by rw [hk]; dsimp [principalFiveTermStripPolePosition]; push_cast; ring
  rw [meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt]
  rw [meromorphicOrderAt_principalFiveTermResidueKernel d hd ℓ ((m : ℕ) : ℤ) v₁ w
    (principalFiveTermLatticeArgument d v₁ v₂) (z - c) hpole]
  have hneg : 0 ≤ -meromorphicOrderAt
      (fun ζ : ℂ => principalFaddeev d (((m : ℕ) : ℤ) + v₁) 0
        (ζ + principalFiveTermLatticeArgument d v₁ v₂)) (z - c) := by
    rcases lt_or_eq_of_le hden with hlt | heq
    · exact (LinearOrderedAddCommGroupWithTop.neg_pos.mpr (Or.inl hlt)).le
    · rw [heq]
      simp
  have hle := le_add_of_nonneg_right
    (a := meromorphicOrderAt (principalFaddeev d ((m : ℕ) : ℤ) 0) (z - c)) hneg
  rw [← sub_eq_add_neg] at hle
  exact hnum.trans hle
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_shifted_term_order_ge_neg_one (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (m : FiveTermIndex (principalA d))
    (z : ℂ)
    (hnot : ∀ k : ℤ, z ≠ principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k)
    (hden : meromorphicOrderAt
      (fun ζ : ℂ => principalFaddeev d (((m : ℕ) : ℤ) + v₁) 0
        (ζ + principalFiveTermLatticeArgument d v₁ v₂))
      (z - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) ≤ 0) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      (fun ζ => principalFiveTermResidueKernel d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ))) z := by
  exact sicPack_crossed_shifted_term_order_ge_bound d hd ℓ v₁ v₂ w m z (-1)
    hnot (meromorphicOrderAt_principalFaddeev_ge_neg_one d hd
      ((m : ℕ) : ℤ) 0 _) hden
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_shifted_term_order_nonneg (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (m : FiveTermIndex (principalA d))
    (z : ℂ)
    (hnot : ∀ k : ℤ, z ≠ principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k)
    (hnum : 0 ≤ meromorphicOrderAt (principalFaddeev d ((m : ℕ) : ℤ) 0)
      (z - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)))
    (hden : meromorphicOrderAt
      (fun ζ : ℂ => principalFaddeev d (((m : ℕ) : ℤ) + v₁) 0
        (ζ + principalFiveTermLatticeArgument d v₁ v₂))
      (z - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) ≤ 0) :
    0 ≤ meromorphicOrderAt
      (fun ζ => principalFiveTermResidueKernel d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ))) z := by
  exact sicPack_crossed_shifted_term_order_ge_bound d hd ℓ v₁ v₂ w m z 0
    hnot hnum hden
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_residue_sum_bounded_off_poles (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβ : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) < x ↔
        (j : ℝ) / ((principalA d) 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < β)
    (hreg : ∀ (m : FiveTermIndex (principalA d)),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d v₁ v₂)
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ)))
    (z : ℂ) (hz₁ : x ≤ z.re)
    (hz₂ : z.re ≤ x + (principalRoot d ^ 3 - 1) /
      ((principalA d) 1 0 : ℝ))
    (hK : z ∉ sicPack_crossedKernelPoleSet d v₁ v₂)
    (hP : z ∉ sicPack_crossedProductPoleSet d F) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] z)
      (fun ζ => ‖principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ζ‖) := by
  apply principalFiveTermResidueSum_bdd_of_order_nonneg d hd
  intro m
  have hnot := sicPack_crossed_no_kernel_pole_outside_set d hd v₁ v₂ x
    hβ hx₂ z hz₁ hz₂ hK m
  have hright := principalFiveTerm_strip_right_crossing d hd v₁ v₂ x hreg m
  have hright' : ¬ IsPeriodLatticePoint (principalRoot d : ℂ)
      (((x + (principalRoot d ^ 3 - 1) /
        ((principalA d) 1 0 : ℝ) -
        (((m : ℕ) : ℤ) : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ)) : ℂ)) := by
    convert hright.lattice.base using 1
    push_cast
    ring_nf
  have hnum := sicPack_crossed_numerator_order_nonneg_on_closed_strip d hd
    ((m : ℕ) : ℤ) x β F hx hgrid hF hright' z hz₂ hP
  have hden := sicPack_crossed_denominator_order_nonpos_on_strip d hd
    ((m : ℕ) : ℤ) v₁ v₂ x hβ z hz₁
  exact sicPack_crossed_shifted_term_order_nonneg d hd ℓ v₁ v₂ w m z hnot hnum hden
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_rectangle_removable (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβ : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) < x ↔
        (j : ℝ) / ((principalA d) 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < β)
    (hreg : ∀ (m : FiveTermIndex (principalA d)),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d v₁ v₂)
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ))) :
    ∀ Y : ℝ, ∃ E : Finset ℂ,
      Disjoint (sicPack_crossedKernelPoleSet d v₁ v₂ ∪ sicPack_crossedProductPoleSet d F) E ∧
      DifferentiableOn ℂ
        (principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂))
        ((Icc x (x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)) ×ℂ
          Icc (-Y) Y) \ (↑(sicPack_crossedKernelPoleSet d v₁ v₂ ∪
            sicPack_crossedProductPoleSet d F) ∪ ↑E)) ∧
      (∀ e ∈ E, ∀ᶠ ζ in 𝓝[≠] e,
        DifferentiableAt ℂ (principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂)) ζ) ∧
      (∀ e ∈ E, IsBoundedUnder (· ≤ ·) (𝓝[≠] e)
        (fun ζ => ‖principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ζ‖)) := by
  intro Y
  let A : Set ℂ := Icc x
    (x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)) ×ℂ Icc (-Y) Y
  have hA : IsCompact A := isCompact_Icc.reProdIm isCompact_Icc
  apply exists_finset_removable_of_meromorphic_bounded _ A hA _
    (meromorphic_principalFiveTermResidueSum d hd ℓ v₁ w
      (principalFiveTermLatticeArgument d v₁ v₂))
  intro z hz hn
  have hK : z ∉ sicPack_crossedKernelPoleSet d v₁ v₂ := by
    intro hm
    exact hn (by simp [hm])
  have hP : z ∉ sicPack_crossedProductPoleSet d F := by
    intro hm
    exact hn (by simp [hm])
  exact sicPack_crossed_residue_sum_bounded_off_poles d hd ℓ v₁ v₂ w x β F
    hβ hx₂ hx hgrid hF hreg z hz.1.1 hz.1.2 hK hP
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_shifted_term_residue_zero (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (m : FiveTermIndex (principalA d)) (s : ℂ)
    (hnot : ∀ k : ℤ, s ≠ principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k)
    (hnum : 0 ≤ meromorphicOrderAt (principalFaddeev d ((m : ℕ) : ℤ) 0)
      (s - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)))
    (hden : meromorphicOrderAt
      (fun ζ : ℂ => principalFaddeev d (((m : ℕ) : ℤ) + v₁) 0
        (ζ + principalFiveTermLatticeArgument d v₁ v₂))
      (s - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ)) ≤ 0) :
    Tendsto (fun ζ : ℂ => (ζ - s) *
      principalFiveTermResidueKernel d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
        (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ))) (𝓝[≠] s) (𝓝 0) := by
  let f : ℂ → ℂ := fun ζ => principalFiveTermResidueKernel d ℓ v₁ w
    (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
    (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
      ((principalA d) 1 0 : ℂ))
  have hf : MeromorphicAt f s := by
    change MeromorphicAt ((principalFiveTermResidueKernel d ℓ v₁ w
      (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)) ∘
        (fun ζ => ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ))) s
    apply (meromorphicAt_comp_sub_const_iff_meromorphicAt).2
    exact meromorphic_principalFiveTermResidueKernel d hd ℓ v₁ w
      (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ) _
  have ho := sicPack_crossed_shifted_term_order_nonneg d hd ℓ v₁ v₂ w m s hnot hnum hden
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf ho
  have hs : Tendsto (fun ζ : ℂ => ζ - s) (𝓝[≠] s) (𝓝 0) := by
    simpa only [sub_self, id_eq] using
      (tendsto_id.sub_const s).mono_left (show 𝓝[≠] s ≤ 𝓝 s from nhdsWithin_le_nhds)
  simpa only [f, zero_mul] using hs.mul hc
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_residue_sum_residue_exists_at_product_pole (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w x : ℝ)
    (hx : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (s : ℂ) (hs₁ : x ≤ s.re)
    (hs₂ : s.re ≤ x + (principalRoot d ^ 3 - 1) /
      ((principalA d) 1 0 : ℝ))
    (hK : s ∉ sicPack_crossedKernelPoleSet d v₁ v₂) :
    ∃ R : ℂ, Tendsto (fun ζ : ℂ => (ζ - s) *
      principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ζ)
      (𝓝[≠] s) (𝓝 R) := by
  have hm (m : FiveTermIndex (principalA d)) :
      ∃ R : ℂ, Tendsto (fun ζ : ℂ => (ζ - s) *
        principalFiveTermResidueKernel d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ))) (𝓝[≠] s) (𝓝 R) := by
    have hnot := sicPack_crossed_no_kernel_pole_outside_set d hd v₁ v₂ x
      hx hx₂ s hs₁ hs₂ hK m
    have hden := sicPack_crossed_denominator_order_nonpos_on_strip d hd
      ((m : ℕ) : ℤ) v₁ v₂ x hx s hs₁
    let f : ℂ → ℂ := fun ζ => principalFiveTermResidueKernel d ℓ v₁ w
      (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ))
    have hmer : MeromorphicAt f s := by
      change MeromorphicAt ((principalFiveTermResidueKernel d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)) ∘
          (fun ζ => ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ))) s
      apply (meromorphicAt_comp_sub_const_iff_meromorphicAt).2
      exact meromorphic_principalFiveTermResidueKernel d hd ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ) _
    exact tendsto_sub_mul_of_meromorphicOrderAt_ge_neg_one f s hmer
      (sicPack_crossed_shifted_term_order_ge_neg_one d hd ℓ v₁ v₂ w m s hnot hden)
  choose R hR using hm
  refine ⟨∑ m : FiveTermIndex (principalA d), R m, ?_⟩
  have hsum := tendsto_finsetSum Finset.univ (fun m _ => hR m)
  convert hsum using 1
  funext ζ
  simp only [principalFiveTermResidueSum, Finset.mul_sum]
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_rectangle_identity_of_residue_limits (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβeq : β = -((v₁ : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂))
    (hβ : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) < x ↔
        (j : ℝ) / ((principalA d) 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < β)
    (hreg : ∀ (m : FiveTermIndex (principalA d)),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d v₁ v₂)
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ)))
    (R : ℂ → ℂ)
    (hR : ∀ s ∈ sicPack_crossedKernelPoleSet d v₁ v₂ ∪ sicPack_crossedProductPoleSet d F,
      Tendsto (fun ζ : ℂ => (ζ - s) *
        principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ζ) (𝓝[≠] s) (𝓝 (R s)))
    (Y : ℝ) (hY : 0 < Y) :
    (∫ t : ℝ in x..x + (principalRoot d ^ 3 - 1) /
        ((principalA d) 1 0 : ℝ),
      principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((t : ℂ) + (-Y) * I)) -
    (∫ t : ℝ in x..x + (principalRoot d ^ 3 - 1) /
        ((principalA d) 1 0 : ℝ),
      principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((t : ℂ) + Y * I)) +
    I • (∫ t : ℝ in -Y..Y, principalFiveTermResidueSum d ℓ v₁ w
      (principalFiveTermLatticeArgument d v₁ v₂)
        (((x + (principalRoot d ^ 3 - 1) /
          ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) + t * I)) -
    I • (∫ t : ℝ in -Y..Y, principalFiveTermResidueSum d ℓ v₁ w
      (principalFiveTermLatticeArgument d v₁ v₂) ((x : ℂ) + t * I)) =
    2 * Real.pi * I *
      ∑ s ∈ sicPack_crossedKernelPoleSet d v₁ v₂ ∪ sicPack_crossedProductPoleSet d F, R s := by
  let X : ℝ := x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)
  let L : ℂ → ℂ := principalFiveTermResidueSum d ℓ v₁ w
    (principalFiveTermLatticeArgument d v₁ v₂)
  let S : Finset ℂ := sicPack_crossedKernelPoleSet d v₁ v₂ ∪ sicPack_crossedProductPoleSet d F
  have hzre : (((x : ℂ) + (-Y) * I)).re = x := by simp
  have hzim : (((x : ℂ) + (-Y) * I)).im = -Y := by simp
  have hwre : (((X : ℂ) + Y * I)).re = X := by simp
  have hwim : (((X : ℂ) + Y * I)).im = Y := by simp
  obtain ⟨E, hSE, hdiff, hEd, hEb⟩ :=
    sicPack_crossed_rectangle_removable d hd ℓ v₁ v₂ w x β F
      hβ hx₂ hx hgrid hF hreg Y
  have hwidth : x ≤ X := by
    dsimp [X]
    have hpos : 0 < (principalRoot d ^ 3 - 1) /
        ((principalA d) 1 0 : ℝ) :=
      div_pos (sub_pos.mpr (one_lt_principalRoot_pow_three d hd))
        (by exact_mod_cast principalA_lowerLeft_pos d hd)
    linarith
  have hdiff' := differentiableOn_rect_of_Icc L x X Y S E hwidth hY.le (by
    simpa only [L, S, X] using hdiff)
  have hrect := integral_boundary_rect_eq_sum_residues_of_bounded L
    ((x : ℂ) + (-Y) * I) ((X : ℂ) + Y * I) S E R
    hSE (by
      intro s hs
      obtain hsK | hsP := Finset.mem_union.mp hs
      · obtain ⟨hlo, hhi, him⟩ := sicPack_crossed_kernel_poles_inside_strip d hd v₁ v₂
          x hβ hx₂ s hsK
        simp only [hzre, hwre, hzim, hwim, him]
        exact ⟨hlo, hhi, by linarith, hY⟩
      · obtain ⟨hlo, hhi, him⟩ := sicPack_crossed_product_poles_inside_strip d hd
          v₁ v₂ x F hx (by simpa only [hβeq] using hF)
            (by simpa only [hβeq] using hgrid) s hsP
        simp only [hzre, hwre, hzim, hwim, him]
        exact ⟨hlo, hhi, by linarith, hY⟩)
    hdiff' (by intro s hs; exact hR s hs) hEd hEb
  rw [hzre, hzim, hwre, hwim] at hrect
  dsimp only [L, S, X] at hrect
  simpa only [Complex.ofReal_neg] using hrect
abbrev crossedResidueFiber (d : ℕ) (ℓ v₁ v₂ : ℤ) (w : ℝ)
    (m : FiveTermIndex (principalA d)) (s : ℂ) : ℂ :=
  principalFiveTermWindowResidueFiber d
    (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂)
    ℓ v₁ w (principalFiveTermLatticeArgument d v₁ v₂) m s
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_residue_fiber_eq_of_pole (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w x : ℝ)
    (hx₁ : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (m : FiveTermIndex (principalA d)) (k : ℤ)
    (hlo : x < (principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k).re)
    (hhi : (principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k).re <
      x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)) :
    crossedResidueFiber d ℓ v₁ v₂ w m
      (principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k) =
      principalFiveTermKernelResidue d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d ((m : ℕ) : ℤ) k) := by
  have hmem := (sicPack_crossed_kernel_mem_window_iff_mem_strip d hd v₁ v₂
    ((m : ℕ) : ℤ) k x hx₁ hx₂ (principalFiveTermIndex_range d hd m)).2 (by
      simpa only [principalFiveTermStripPolePosition, Complex.ofReal_re,
        Int.cast_natCast] using (show
          x < (principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k).re ∧
          (principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k).re <
            x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) from
              ⟨hlo,hhi⟩))
  exact principalFiveTermWindowResidueFiber_eq_of_pole d hd
    (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂)
    ℓ v₁ w (principalFiveTermLatticeArgument d v₁ v₂) m k hmem
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_residue_fiber_eq_zero_of_no_pole (d : ℕ)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (m : FiveTermIndex (principalA d))
    (s : ℂ)
    (hnot : ∀ k : ℤ, s ≠ principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k) :
    crossedResidueFiber d ℓ v₁ v₂ w m s = 0 := by
  exact principalFiveTermWindowResidueFiber_eq_zero d
    (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂)
    ℓ v₁ w (principalFiveTermLatticeArgument d v₁ v₂) m s hnot
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_shifted_term_residue_fiber_at_kernel_pole
    (d : ℕ) (hd : 3 < d) (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβ : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) < x ↔
        (j : ℝ) / ((principalA d) 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < β)
    (hreg : ∀ (m : FiveTermIndex (principalA d)),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d v₁ v₂)
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ)))
    (s : ℂ) (hs : s ∈ sicPack_crossedKernelPoleSet d v₁ v₂)
    (m : FiveTermIndex (principalA d)) :
    Tendsto (fun ζ : ℂ => (ζ - s) *
      principalFiveTermResidueKernel d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((m : ℕ) : ℤ)
        (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ))) (𝓝[≠] s)
      (𝓝 (crossedResidueFiber d ℓ v₁ v₂ w m s)) := by
  obtain ⟨hs₁, hs₂, _⟩ := sicPack_crossed_kernel_poles_inside_strip d hd v₁ v₂ x hβ hx₂ s hs
  by_cases hp : ∃ k : ℤ, s = principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k
  · obtain ⟨k, rfl⟩ := hp
    rw [sicPack_crossed_residue_fiber_eq_of_pole d hd ℓ v₁ v₂ w x hβ hx₂ m k
      hs₁ hs₂]
    exact tendsto_sub_mul_principalFiveTermResidueKernel_sub d hd ℓ w
      ((m : ℕ) : ℤ) k v₁ v₂
  · have hnot : ∀ k : ℤ,
        s ≠ principalFiveTermStripPolePosition d ((m : ℕ) : ℤ) k := by
      simpa only [not_exists] using hp
    rw [sicPack_crossed_residue_fiber_eq_zero_of_no_pole d ℓ v₁ v₂ w m s hnot]
    have hP : s ∉ sicPack_crossedProductPoleSet d F :=
      Finset.disjoint_left.mp (sicPack_crossed_pole_sets_disjoint d hd v₁ v₂ F) hs
    have hright := principalFiveTerm_strip_right_crossing d hd v₁ v₂ x hreg m
    have hright' : ¬ IsPeriodLatticePoint (principalRoot d : ℂ)
        (((x + (principalRoot d ^ 3 - 1) /
          ((principalA d) 1 0 : ℝ) -
          (((m : ℕ) : ℤ) : ℝ) * principalRoot d ^ 3 /
            ((principalA d) 1 0 : ℝ)) : ℂ)) := by
      convert hright.lattice.base using 1
      push_cast
      ring_nf
    have hnum := sicPack_crossed_numerator_order_nonneg_on_closed_strip d hd
      ((m : ℕ) : ℤ) x β F hx hgrid hF hright' s hs₂.le hP
    have hden := sicPack_crossed_denominator_order_nonpos_on_strip d hd
      ((m : ℕ) : ℤ) v₁ v₂ x hβ s hs₁.le
    exact sicPack_crossed_shifted_term_residue_zero d hd ℓ v₁ v₂ w m s hnot hnum hden
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_residue_sum_residue_fibers_at_kernel_pole
    (d : ℕ) (hd : 3 < d) (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβ : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) < x ↔
        (j : ℝ) / ((principalA d) 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < β)
    (hreg : ∀ (m : FiveTermIndex (principalA d)),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d v₁ v₂)
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ)))
    (s : ℂ) (hs : s ∈ sicPack_crossedKernelPoleSet d v₁ v₂) :
    Tendsto (fun ζ : ℂ => (ζ - s) *
      principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ζ)
      (𝓝[≠] s)
      (𝓝 (∑ m : FiveTermIndex (principalA d),
        crossedResidueFiber d ℓ v₁ v₂ w m s)) := by
  have ht (m : FiveTermIndex (principalA d)) :=
    sicPack_crossed_shifted_term_residue_fiber_at_kernel_pole d hd ℓ v₁ v₂ w x β F
      hβ hx₂ hx hgrid hF hreg s hs m
  have hsum := tendsto_finsetSum Finset.univ (fun m _ => ht m)
  convert hsum using 1
  funext ζ
  simp only [principalFiveTermResidueSum, Finset.mul_sum]
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_window_first_index (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) (mk : ℤ × ℤ)
    (hmk : mk ∈ principalFiveTermWindow d
      (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂)) :
    ∃ m : FiveTermIndex (principalA d), ((m : ℕ) : ℤ) = mk.1 := by
  obtain ⟨hm0, hm1, _, _⟩ := (mem_principalFiveTermWindow d hd _ mk).mp hmk
  have hc : 0 < (principalA d) 1 0 := principalA_lowerLeft_pos d hd
  have hlt : mk.1.toNat < ((principalA d) 1 0).toNat := by
    apply (Int.toNat_lt_toNat hc).2
    simpa [coe_principalA] using hm1
  refine ⟨⟨mk.1.toNat, hlt⟩, ?_⟩
  simp [Int.toNat_of_nonneg hm0]
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_residue_fibers_at_position (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) (s : ℂ) :
    (∑ m : FiveTermIndex (principalA d),
      crossedResidueFiber d ℓ v₁ v₂ w m s) =
      ∑ mk ∈ principalFiveTermWindow d
          (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂) with
        principalFiveTermStripPolePosition d mk.1 mk.2 = s,
        principalFiveTermKernelResidue d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) mk.1
          (principalFiveTermLatticeArgument d mk.1 mk.2) := by
  simp only [crossedResidueFiber, principalFiveTermWindowResidueFiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mk hmk
  obtain ⟨m0, hm0⟩ := sicPack_crossed_window_first_index d hd v₁ v₂ mk hmk
  by_cases hs : principalFiveTermStripPolePosition d mk.1 mk.2 = s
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
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_residue_fibers_total (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w : ℝ) :
    (∑ s ∈ sicPack_crossedKernelPoleSet d v₁ v₂,
      ∑ m : FiveTermIndex (principalA d),
        crossedResidueFiber d ℓ v₁ v₂ w m s) =
      ∑ mk ∈ principalFiveTermWindow d
          (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂),
        principalFiveTermKernelResidue d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) mk.1
          (principalFiveTermLatticeArgument d mk.1 mk.2) := by
  simp_rw [sicPack_crossed_residue_fibers_at_position d hd]
  have hmap : ∀ mk ∈ principalFiveTermWindow d
      (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂),
      principalFiveTermStripPolePosition d mk.1 mk.2 ∈
        sicPack_crossedKernelPoleSet d v₁ v₂ := by
    intro mk hmk
    exact Finset.mem_image.mpr ⟨mk, hmk, rfl⟩
  exact Finset.sum_fiberwise_of_maps_to hmap
    (fun mk => principalFiveTermKernelResidue d ℓ v₁ w
      (principalFiveTermLatticeArgument d v₁ v₂) mk.1
      (principalFiveTermLatticeArgument d mk.1 mk.2))
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_product_residue_limits (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w x : ℝ) (F : Finset ℤ)
    (hβ : -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x)
    (hx₂ : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
        ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) <
        -((v₁ : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ) +
          principalFiveTermLatticeArgument d v₁ v₂))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) < x ↔
        (j : ℝ) / ((principalA d) 1 0 : ℝ) <
          -((v₁ : ℝ) * principalRoot d ^ 3 /
            ((principalA d) 1 0 : ℝ) +
            principalFiveTermLatticeArgument d v₁ v₂))) :
    ∃ RP : ℂ → ℂ,
      ∀ s ∈ sicPack_crossedProductPoleSet d F,
        Tendsto (fun ζ : ℂ => (ζ - s) *
          principalFiveTermResidueSum d ℓ v₁ w
            (principalFiveTermLatticeArgument d v₁ v₂) ζ)
          (𝓝[≠] s) (𝓝 (RP s)) := by
  have hprod (s : ℂ) (hs : s ∈ sicPack_crossedProductPoleSet d F) :
      ∃ r : ℂ, Tendsto (fun ζ : ℂ => (ζ - s) *
        principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ζ)
        (𝓝[≠] s) (𝓝 r) := by
    obtain ⟨hlo, hhi, _⟩ := sicPack_crossed_product_poles_inside_strip d hd
      v₁ v₂ x F hx hF hgrid s hs
    have hK : s ∉ sicPack_crossedKernelPoleSet d v₁ v₂ :=
      Finset.disjoint_right.mp (sicPack_crossed_pole_sets_disjoint d hd v₁ v₂ F) hs
    exact sicPack_crossed_residue_sum_residue_exists_at_product_pole d hd ℓ v₁ v₂ w x
      hβ hx₂ s hlo.le hhi.le hK
  let RP : ℂ → ℂ := fun s => if hs : s ∈ sicPack_crossedProductPoleSet d F then
    Classical.choose (hprod s hs) else 0
  refine ⟨RP, ?_⟩
  intro s hs
  simpa [RP, hs] using Classical.choose_spec (hprod s hs)
set_option maxHeartbeats 600000 in
lemma sicPack_crossed_integral_of_residue_limits (d : ℕ) (hd : 3 < d)
    (ℓ v₁ v₂ : ℤ) (w x β : ℝ) (F : Finset ℤ)
    (hβeq : β = -((v₁ : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂))
    (hβ : β < x)
    (hx₂ : x < β +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)))
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hgrid : ∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / ((principalA d) 1 0 : ℝ) < x ↔
        (j : ℝ) / ((principalA d) 1 0 : ℝ) < β))
    (hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < β)
    (hreg : ∀ (m : FiveTermIndex (principalA d)),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d v₁ v₂)
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ)))
    (hupper : (principalRoot d ^ 3)⁻¹ < principalFiveTermUpperRate d ℓ w)
    (hlower : principalFiveTermLowerRate d ℓ v₁ w
      (principalFiveTermLatticeArgument d v₁ v₂) < 0)
    (R : ℂ → ℂ)
    (hR : ∀ s ∈ sicPack_crossedKernelPoleSet d v₁ v₂ ∪ sicPack_crossedProductPoleSet d F,
      Tendsto (fun ζ : ℂ => (ζ - s) *
        principalFiveTermResidueSum d ℓ v₁ w
          (principalFiveTermLatticeArgument d v₁ v₂) ζ)
        (𝓝[≠] s) (𝓝 (R s))) :
    (∫ t : ℝ, principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((x : ℂ) + t * I) * I) -
      (∫ t : ℝ, principalFiveTermResidueSum d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂)
        (((x + (principalRoot d ^ 3 - 1) /
          ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) + t * I) * I) =
      -(2 * Real.pi * I) *
        ∑ s ∈ sicPack_crossedKernelPoleSet d v₁ v₂ ∪ sicPack_crossedProductPoleSet d F, R s := by
  have hβ' : -((v₁ : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) < x := by
    simpa only [hβeq] using hβ
  have hx₂' : x < -((v₁ : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) +
      principalFiveTermLatticeArgument d v₁ v₂) +
      (principalRoot d ^ 3 - 1) /
        (((principalA d) 1 0 : ℝ) *
          (principalFiveTermUpperIndexBound d : ℝ)) := by
    simpa only [hβeq] using hx₂
  let L : ℂ → ℂ := principalFiveTermResidueSum d ℓ v₁ w
    (principalFiveTermLatticeArgument d v₁ v₂)
  let b : ℝ := x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)
  have hright (m : FiveTermIndex (principalA d)) :
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ)
        (principalFiveTermLatticeArgument d v₁ v₂)
        (b - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
          ((principalA d) 1 0 : ℝ)) :=
    principalFiveTerm_strip_right_crossing d hd v₁ v₂ x hreg m
  have hintleft := integrable_principalFiveTermResidueSum d hd ℓ v₁ w
    (principalFiveTermLatticeArgument d v₁ v₂) x hreg hupper hlower
  have hintright := integrable_principalFiveTermResidueSum d hd ℓ v₁ w
    (principalFiveTermLatticeArgument d v₁ v₂) b hright hupper hlower
  have hbottom := tendsto_intervalIntegral_principalFiveTermResidueSum_lower
    d hd ℓ v₁ w (principalFiveTermLatticeArgument d v₁ v₂) x b hlower
  have htop := tendsto_intervalIntegral_principalFiveTermResidueSum_upper
    d hd ℓ v₁ w (principalFiveTermLatticeArgument d v₁ v₂) x b hupper
  have hrect : ∀ᶠ Y : ℝ in atTop,
      (∫ t : ℝ in x..b, L ((t : ℂ) + (-Y) * I)) -
      (∫ t : ℝ in x..b, L ((t : ℂ) + Y * I)) +
      I • (∫ t : ℝ in -Y..Y, L ((b : ℂ) + t * I)) -
      I • (∫ t : ℝ in -Y..Y, L ((x : ℂ) + t * I)) =
        2 * Real.pi * I *
          ∑ s ∈ sicPack_crossedKernelPoleSet d v₁ v₂ ∪ sicPack_crossedProductPoleSet d F, R s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    simpa only [L, b] using sicPack_crossed_rectangle_identity_of_residue_limits
      d hd ℓ v₁ v₂ w x β F hβeq hβ' hx₂' hx hgrid hF hreg R hR Y hY
  simpa only [L, b] using integral_vertical_sub_eq_neg_residue_of_rectangle
    L x b (∑ s ∈ sicPack_crossedKernelPoleSet d v₁ v₂ ∪
      sicPack_crossedProductPoleSet d F, R s)
    hintleft hintright hbottom htop hrect
end SIC
end
end
