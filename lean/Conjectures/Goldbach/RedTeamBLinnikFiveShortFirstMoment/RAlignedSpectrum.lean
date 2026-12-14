import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryReduction
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RLengthReduction
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryPressure

/-! Adapted from the Goldbach-Proofs contributors’ #2753,
Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AlignedSpectrum (Apache-2.0).
Only the sections used by the five-summand argument are included here. -/

/- PressNetDefs -/
section

/-! Conditional binary exponential sums, their mean squared magnitude, and
the high-frequency grid, using the same half-open cells as LongGrid. -/

namespace GBLin.Pressure
open Finset
open scoped BigOperators Classical
noncomputable section

def zz (d m : ℕ) [NeZero d] [NeZero m] (a : Fin d) (t : ℝ) : ℂ :=
  𝔼 i : Fin m, ph (((2^(a.val+1+d*i.val) : ℕ):ℝ)*t)

def xx (d m : ℕ) [NeZero d] [NeZero m] (t : ℝ) : ℝ :=
  𝔼 a : Fin d, ‖zz d m a t‖^2

def hot (d m : ℕ) [NeZero d] [NeZero m] : Finset ℕ :=
  (range (LongArc.cells (d*m))).filter
    (fun j => ∃ t ∈ LongArc.cell (d*m) j, (52205:ℝ)/100000 < xx d m t)

def hotSet (d m : ℕ) [NeZero d] [NeZero m] : Set ℝ :=
  ⋃ j ∈ hot d m, LongArc.cell (d*m) j

end
end GBLin.Pressure

end

/- PressNetCover -/
section

/-!
We work with a finite subcover of the high-energy part of the unit
polydisc. Its cardinality may depend on d, but never on the block length m.
The strict numerical gap is what permits taking an open subcover.
-/
namespace GBLin.Pressure.Net

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {d : ℕ}

def gain (s z : Fin d → ℂ) : ℝ :=
  𝔼 a, ((s a * z a).re - (941 / 2500 : ℝ) * ‖s a‖ ^ 2)

private def dual (z : Fin d → ℂ) (a : Fin d) : ℂ :=
  ((1250/941 : ℝ) : ℂ) * conj (z a)

private theorem dual_bound {z : Fin d → ℂ} (hz : ∀ a, ‖z a‖ ≤ 1) (a : Fin d) :
    ‖dual z a‖ ≤ 4 / 3 := by
  rw [dual, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
    Complex.norm_conj]
  linarith only [hz a]

private theorem dual_gain (z : Fin d → ℂ) :
    gain (dual z) z = (625/941:ℝ) * (𝔼 a, ‖z a‖^2) := by
  unfold gain
  rw [mul_expect]
  refine expect_congr rfl fun a _ => ?_
  rw [dual, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num), Complex.norm_conj]
  ring

theorem finite (d : ℕ) :
    ∃ S : Finset (Fin d → ℂ), (∀ s ∈ S, ∀ a, ‖s a‖ ≤ 4/3) ∧
      ∀ z : Fin d → ℂ, (∀ a, ‖z a‖ ≤ 1) → (522:ℝ)/1000 ≤ (𝔼 a, ‖z a‖^2) →
        ∃ s ∈ S, (3467:ℝ) / 10000 < gain s z := by
  let K := Metric.closedBall (0 : Fin d → ℂ) 1 ∩
    {z : Fin d → ℂ | (522:ℝ)/1000 ≤ (𝔼 a, ‖z a‖^2)}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_le continuous_const
    simp only [Fintype.expect_eq_sum_div_card]
    fun_prop
  let E := {s : Fin d → ℂ // ∀ a, ‖s a‖ ≤ 4/3}
  let U (s : E) := {z : Fin d → ℂ | (3467:ℝ)/10000 < gain s.val z}
  have hU (s : E) : IsOpen (U s) := by
    apply isOpen_lt continuous_const
    change Continuous (fun z => gain s.val z)
    simp only [gain, Fintype.expect_eq_sum_div_card]
    fun_prop
  have hball (z : Fin d → ℂ) : z ∈ Metric.closedBall (0 : Fin d → ℂ) 1 ↔ ∀ a, ‖z a‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have hsub : K ⊆ ⋃ s, U s := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨dual z, dual_bound ((hball z).mp hz.1)⟩, ?_⟩
    change (3467:ℝ)/10000 < gain (dual z) z
    have h := show (522:ℝ)/1000 ≤ (𝔼 a, ‖z a‖^2) from hz.2
    rw [dual_gain]
    linarith only [h]
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU hsub
  refine ⟨S.image Subtype.val, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, _, rfl⟩ := mem_image.mp hs
    exact t.property
  intro z hz h
  obtain ⟨s, hs, hz'⟩ := Set.mem_iUnion₂.mp (hS ⟨(hball z).mpr hz, h⟩)
  exact ⟨s.val, mem_image_of_mem _ hs, hz'⟩

end
end GBLin.Pressure.Net

end

/- PressNetGrid -/
section

/-! The phase estimate and grid arguments adapt LongGrid (after
BlueLinnikShortLargeValueEnergy) to conditional binary sums. -/

namespace GBLin.Pressure
open Finset MeasureTheory LongArc
open scoped Classical BigOperators ENNReal
noncomputable section

theorem zz_le (d m : ℕ) [NeZero d] [NeZero m] (a : Fin d) (t : ℝ) :
    ‖zz d m a t‖ ≤ 1 := by
  unfold zz
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le univ_nonempty fun i _ => ?_)
  exact (Complex.norm_exp_ofReal_mul_I _).le

private theorem net_ph_diff (s t : ℝ) :
    ‖ph s - ph t‖ ≤ 2 * Real.pi * |s - t| := by
  have he : ph s = ph (s - t) * ph t := by rw [← ph_add, sub_add_cancel]
  have ht : ‖ph t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  calc
    _ = ‖(ph (s - t) - 1) * ph t‖ := by rw [he, sub_mul, one_mul]
    _ = ‖ph (s - t) - 1‖ := by rw [norm_mul, ht, mul_one]
    _ ≤ |2 * Real.pi * (s - t)| := by
      unfold ph
      rw [mul_comm _ Complex.I]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (s - t))
    _ = _ := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem net_index {d m : ℕ} (a : Fin d) (i : Fin m) :
    a.val + 1 + d*i.val ≤ d*m := by
  have hd := Nat.mul_le_mul_left d i.isLt
  rw [Nat.mul_succ] at hd
  omega

theorem zz_lipschitz (d m : ℕ) [NeZero d] [NeZero m] (a : Fin d) (s t : ℝ) :
    ‖zz d m a s - zz d m a t‖ ≤ 8 * (2:ℝ)^(d*m) * |s-t| := by
  unfold zz
  rw [← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le univ_nonempty fun i _ => ?_)
  refine (net_ph_diff _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg
    (by positivity : (0:ℝ) ≤ (2^(a.val+1+d*i.val):ℕ)), ← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8)
    (pow_le_pow_right₀ (by norm_num) (net_index a i)) (by positivity) (by norm_num)) (abs_nonneg _)

theorem xx_lipschitz (d m : ℕ) [NeZero d] [NeZero m] (s t : ℝ) :
    |xx d m s - xx d m t| ≤ 16 * (2:ℝ)^(d*m) * |s-t| := by
  unfold xx
  rw [← expect_sub_distrib, ← Real.norm_eq_abs]
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤
    ‖zz d m a s‖ + ‖zz d m a t‖)]
  have hl := (abs_norm_sub_norm_le (zz d m a s) (zz d m a t)).trans
    (zz_lipschitz d m a s t)
  refine (mul_le_mul (add_le_add (zz_le d m a s) (zz_le d m a t))
    hl (abs_nonneg _) (by norm_num)).trans_eq ?_
  ring

theorem hot_cover (d m : ℕ) [NeZero d] [NeZero m] :
    Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < xx d m t} ⊆ hotSet d m := by
  let L := d*m
  have hL : 0 < L := Nat.mul_pos (NeZero.pos d) (NeZero.pos m)
  have h : (0 : ℝ) < cells L := by exact_mod_cast cells_pos hL
  rintro x ⟨⟨hx, hx'⟩, hb⟩
  have hx0 := mul_pos hx h
  have hu : ⌈x * cells L⌉₊ ≤ cells L :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left h.le hx')
  have hp : 0 < ⌈x * cells L⌉₊ := Nat.ceil_pos.mpr hx0
  let j := ⌈x * cells L⌉₊ - 1
  have he : (j:ℝ) + 1 = ⌈x * cells L⌉₊ := by
    exact_mod_cast (show j+1 = ⌈x * cells L⌉₊ by unfold j; omega)
  have hc : x ∈ cell L j := by
    rw [cell, Set.mem_Ioc, div_lt_iff₀ h, le_div_iff₀ h, he]
    exact ⟨by linarith [Nat.ceil_lt_add_one hx0.le], Nat.le_ceil _⟩
  have hj : j ∈ hot d m :=
    mem_filter.mpr ⟨mem_range.mpr (by change j < cells L; unfold j; omega), x, hc, hb⟩
  exact Set.mem_biUnion hj hc

theorem hot_inside {d m : ℕ} [NeZero d] [NeZero m] :
    hotSet d m ⊆ Set.Ioc (0:ℝ) 1 := by
  intro t ht
  obtain ⟨j, hj, ht⟩ := Set.mem_iUnion₂.mp ht
  have hj' := mem_range.mp (mem_filter.mp hj).1
  have h : (0 : ℝ) < cells (d*m) := by exact_mod_cast (Nat.zero_le j).trans_lt hj'
  refine ⟨lt_of_le_of_lt (by positivity : (0:ℝ) ≤ (j:ℝ)/cells (d*m)) ht.1, ht.2.trans ?_⟩
  rw [div_le_iff₀ h, one_mul]
  exact_mod_cast hj'

theorem hot_disjoint (d m : ℕ) [NeZero d] [NeZero m] :
    Set.PairwiseDisjoint (hot d m : Set ℕ) (cell (d*m)) := by
  intro i _ j _ hij
  have aux {i j : ℕ} (hij : i < j) : Disjoint (cell (d*m) i) (cell (d*m) j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact not_le.mpr hj.1 (hi.2.trans (div_le_div_of_nonneg_right h (by positivity)))
  exact (lt_or_gt_of_ne hij).elim aux fun h => (aux h).symm

theorem hot_measurable (d m : ℕ) [NeZero d] [NeZero m] : MeasurableSet (hotSet d m) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc

theorem hot_measure (d m : ℕ) [NeZero d] [NeZero m] :
    volume.real (hotSet d m) = (hot d m).card / (cells (d*m):ℝ) := by
  rw [hotSet, measureReal_biUnion_finset (hot_disjoint d m) (fun _ _ => measurableSet_Ioc)
    (fun _ _ => by rw [cell_volume]; exact ENNReal.ofReal_ne_top)]
  simp only [Measure.real, cell_volume, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 1/(cells (d*m):ℝ)), sum_const, nsmul_eq_mul, mul_one_div]

theorem hot_lower {d m : ℕ} [NeZero d] [NeZero m] (hL : 20 ≤ d*m) {t : ℝ}
    (ht : t ∈ hotSet d m) : (522:ℝ)/1000 ≤ xx d m t := by
  obtain ⟨j, hj, ht⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨s, hs, hx⟩ := (mem_filter.mp hj).2
  have hsmall : 16 * (2:ℝ)^(d*m) * (1 / (cells (d*m):ℝ)) ≤ 1 / 20000 := by
    rw [cells_cast]
    have hl : (20 : ℝ) ≤ (↑(d*m:ℕ):ℝ) := by exact_mod_cast hL
    have hp : (0:ℝ) < (↑(d*m:ℕ):ℝ) := by linarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have hclose := (xx_lipschitz d m s t).trans
    ((mul_le_mul_of_nonneg_left (cell_width hs ht) (by positivity)).trans hsmall)
  linarith only [hx, (abs_le.mp hclose).2]

end
end GBLin.Pressure

end

/- PressNetMoment -/
section

/-! Regroup the nonstationary pressure estimate along a rectangular grid
of d residue classes, each with m visits. -/

namespace GBLin.Pressure.Net
open Finset MeasureTheory
open scoped BigOperators
noncomputable section

variable {d m : ℕ} [NeZero d] [NeZero m]

private def label (d : ℕ) [NeZero d] (j : ℕ) : Fin d :=
  ⟨(j-1) % d, Nat.mod_lt _ (NeZero.pos _)⟩

private theorem label_idx (a : Fin d) (i : ℕ) :
    label d (a.val + 1 + d*i) = a := by
  apply Fin.ext
  change (a.val + 1 + d*i - 1) % d = a.val
  rw [show a.val + 1 + d*i - 1 = a.val + d*i by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

theorem sum_classes (d m : ℕ) [NeZero d] [NeZero m] (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 (d*m), f j = ∑ a : Fin d, ∑ i : Fin m, f (a.val+1+d*i.val) := by
  let F := fun p : Fin d × Fin m => f (p.1.val + 1 + d*p.2.val)
  have he := Fintype.sum_prod_type F
  rw [← he]
  symm
  refine sum_bij (fun p _ => p.1.val + 1 + d*p.2.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    exact mem_Icc.mpr ⟨by omega, net_index ..⟩
  · rintro ⟨a,i⟩ _ ⟨b,j⟩ _ hij
    dsimp only at hij
    have hab : a = b := by
      simpa only [label_idx] using congrArg (label d) hij
    subst b
    exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos d)
      (Nat.add_left_cancel hij)))
  intro j hj
  obtain ⟨hl, hu⟩ := mem_Icc.mp hj
  have hi : (j-1)/d < m := (Nat.div_lt_iff_lt_mul (NeZero.pos d)).mpr (by
    rw [Nat.mul_comm]
    omega)
  refine ⟨⟨label d j, ⟨_,hi⟩⟩, mem_univ _, ?_⟩
  change (j-1) % d + 1 + d * ((j-1)/d) = j
  have := Nat.mod_add_div (j-1) d
  omega

private theorem expand (d m : ℕ) [NeZero d] [NeZero m] (s : Fin d → ℂ) (t : ℝ) :
    ((d*m:ℕ):ℝ) * gain s (fun a => zz d m a t) =
      (∑ j ∈ Icc 1 (d*m), (s (label d j) * ph (((2^j : ℕ):ℝ)*t)).re) -
      (941/2500:ℝ) * (∑ j ∈ Icc 1 (d*m), ‖s (label d j)‖^2) := by
  have hE (f : Fin d → ℝ) : ((d*m:ℕ):ℝ) * (𝔼 a, f a) = ∑ a, (m:ℝ) * f a := by
    rw [Nat.cast_mul, mul_comm (d:ℝ), mul_assoc, ← Finset.mul_sum]
    exact congrArg ((m:ℝ) * ·) (by simpa using Fintype.card_mul_expect f)
  rw [gain, hE, Finset.mul_sum, ← sum_sub_distrib, sum_classes]
  refine sum_congr rfl fun a _ => ?_
  simp only [label_idx, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hZ : (m:ℂ) * zz d m a t =
      ∑ i : Fin m, ph (((2^(a.val+1+d*i.val) : ℕ):ℝ)*t) := by
    unfold zz
    simpa using Fintype.card_mul_expect
      (fun i : Fin m => ph (((2^(a.val+1+d*i.val) : ℕ):ℝ)*t))
  rw [← Complex.re_sum, ← Finset.mul_sum, ← hZ, mul_left_comm (s a), mul_sub]
  simp [Complex.mul_re]

def moment (m : ℕ) [NeZero m] (s : Fin d → ℂ) (t : ℝ) : ℝ :=
  Real.exp (((d*m:ℕ):ℝ) * gain s (fun a => zz d m a t))

theorem moment_pos (s : Fin d → ℂ) (t : ℝ) : 0 < moment m s t := Real.exp_pos _

theorem moment_continuous (s : Fin d → ℂ) : Continuous (moment m s) := by
  unfold moment
  simp only [gain, zz, Fintype.expect_eq_sum_div_card, ph]
  fun_prop

theorem moment_le (s : Fin d → ℂ) (hs : ∀ a, ‖s a‖ ≤ 4/3) :
    (∫ t in Set.Ioc (0:ℝ) 1, moment m s t) ≤ 1 := by
  have hm := mgf (d*m) (fun j => s (label d j)) (fun _ _ => hs _)
  rw [intervalIntegral.integral_of_le zero_le_one] at hm
  simp_rw [moment, expand d m, Real.exp_sub]
  rw [integral_div, div_le_one (Real.exp_pos _)]
  exact hm

end
end GBLin.Pressure.Net

end

/- PressNet -/
section

/-!
The number of grid cells that meet the high spectrum is bounded using
the sum of finitely many exponential tests from the pressure bound.
-/

namespace GBLin.Pressure
open Finset Filter MeasureTheory LongArc
open scoped Classical BigOperators

private theorem cover_measure {d m : ℕ} [NeZero d] [NeZero m] (hL : 20 ≤ d*m)
    (S : Finset (Fin d → ℂ)) (hs : ∀ s ∈ S, ∀ a, ‖s a‖ ≤ 4/3)
    (hcover : ∀ z : Fin d → ℂ, (∀ a, ‖z a‖ ≤ 1) → (522:ℝ)/1000 ≤ (𝔼 a, ‖z a‖^2) →
      ∃ s ∈ S, (3467:ℝ)/10000 < Net.gain s z) :
    volume.real (hotSet d m) * Real.exp ((3467/10000) * ((d*m:ℕ):ℝ)) ≤ S.card := by
  let F (t : ℝ) := ∑ s ∈ S, Net.moment m s t
  let T := Real.exp ((3467/10000) * ((d*m:ℕ):ℝ))
  have hcont : Continuous F :=
    continuous_finsetSum _ (fun s _ => Net.moment_continuous s)
  have hi : IntegrableOn F (Set.Ioc (0:ℝ) 1) := hcont.integrableOn_Ioc
  have hn (t : ℝ) : 0 ≤ F t := sum_nonneg fun _ _ => (Net.moment_pos _ _).le
  have ht (t : ℝ) (ht : t ∈ hotSet d m) : T ≤ F t := by
    obtain ⟨s, hs, hu⟩ := hcover (fun a => zz d m a t)
      (fun a => zz_le d m a t) (hot_lower hL ht)
    refine le_trans ?_ (single_le_sum (f := fun s => Net.moment m s t)
      (fun _ _ => (Net.moment_pos _ _).le) hs)
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm (3467/10000:ℝ)]
    exact mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)
  calc
    _ = ∫ _t in hotSet d m, T := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ t in hotSet d m, F t :=
      setIntegral_mono_on (continuous_const.integrableOn_Ioc.mono_set hot_inside)
        (hi.mono_set hot_inside) (hot_measurable d m) ht
    _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, F t :=
      setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ fun _ => @hot_inside d m _ _ _)
    _ = ∑ s ∈ S, ∫ t in Set.Ioc (0:ℝ) 1, Net.moment m s t :=
      integral_finsetSum _ (fun s _ => (Net.moment_continuous s).integrableOn_Ioc)
    _ ≤ ∑ _s ∈ S, (1:ℝ) := sum_le_sum fun s hs' => Net.moment_le _ (hs s hs')
    _ = _ := by simp

/-- A fixed number of residue classes costs only a fixed factor. -/
theorem hot_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m], 20 ≤ d*m →
      ((hot d m).card : ℝ) ≤ C * LongArc.cells (d*m) *
        Real.exp (-(3467/10000) * ((d*m:ℕ):ℝ)) := by
  obtain ⟨S, hs, hcover⟩ := Net.finite d
  refine ⟨(S.card:ℝ) + 1, by positivity, ?_⟩
  intro m _ hL
  have hm := cover_measure hL S hs hcover
  have hC : (0:ℝ) < cells (d*m) := Nat.cast_pos.mpr (cells_pos (by omega))
  rw [hot_measure, div_mul_eq_mul_div, div_le_iff₀ hC] at hm
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) hC.le)

theorem eventually_hot_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      ((hot d m).card : ℝ) ≤ C * LongArc.cells (d*m) *
        Real.exp (-(3467/10000) * ((d*m:ℕ):ℝ)) := by
  obtain ⟨C, hC, h⟩ := hot_bound d
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 20] with m hm
  exact h m (hm.trans (Nat.le_mul_of_pos_left m (NeZero.pos d)))

end GBLin.Pressure

end
