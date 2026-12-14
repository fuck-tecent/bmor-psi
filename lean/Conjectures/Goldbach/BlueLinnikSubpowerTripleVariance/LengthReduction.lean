import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicCore
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcSteps
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicModels
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryReduction
import Conjectures.Goldbach.LinnikTripleCenteredEnergy

/- LongGrid -/
section

/-!
The tilt inequalities and the orbit volume estimate are from
LinnikTripleCenteredEnergy by ranko-sama. The elementary exponential
difference estimate and the cell approximation adapt
BlueLinnikShortLargeValueEnergy to the scaled three-translate test.
-/

namespace GBLin.LongArc
open Finset Filter MeasureTheory
open scoped Classical ENNReal
open GoldbachLiLiuFourier GoldbachLiLiuTransferArithmetic
open GoldbachLinnikTriple (InGrhBody grhBody grhOrbitBody grhTilts grhTilt01 grhTilt02
  grhTilt03 grhTilt04 grhTilt05 grhTilt06 grhTilt07 grhTilt08 grhTilt09 grhTilt10)

noncomputable section

private theorem ph_diff (s t : ℝ) :
    ‖phase s - phase t‖ ≤ 2 * Real.pi * |s - t| := by
  have he : phase s = phase (s - t) * phase t := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ht : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  calc
    _ = ‖(phase (s - t) - 1) * phase t‖ := by rw [he, sub_mul, one_mul]
    _ = ‖phase (s - t) - 1‖ := by rw [norm_mul, ht, mul_one]
    _ ≤ |2 * Real.pi * (s - t)| := by
      unfold phase
      rw [mul_comm _ Complex.I]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (s - t))
    _ = _ := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem Z_lipschitz {L : ℕ} (hL : 0 < L) (s t : ℝ) :
    ‖Z L s - Z L t‖ ≤ 8 * (2 : ℝ)^L * |s - t| := by
  have h : (0 : ℝ) < L := by exact_mod_cast hL
  unfold Z dyadic
  rw [← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ h, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin L, 8 * (2 : ℝ)^L * |s - t| := by
      apply sum_le_sum
      intro j _
      refine (ph_diff _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ (j.val + 1) : ℕ)),
        ← mul_assoc]
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8)
        (pow_le_pow_right₀ (by norm_num) j.isLt) (by positivity) (by norm_num)) (abs_nonneg _)
    _ = _ := by simp [mul_comm]

private theorem coeff_bounds {a : Tilt} (ha : a ∈ grhTilts) :
    |a.x| ≤ 4 ∧ |a.y| ≤ 4 ∧ 1 / 2 ≤ a.t - 69 / 1000 := by
  simp only [grhTilts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [grhTilt01, grhTilt02, grhTilt03, grhTilt04, grhTilt05, grhTilt06,
      grhTilt07, grhTilt08, grhTilt09, grhTilt10, Tilt.x, Tilt.y, Tilt.t]

private theorem tilt_perturb {a b x y u v c δ : ℝ}
    (ha : |a| ≤ 4) (hb : |b| ≤ 4) (hc : 1 / 2 ≤ c) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hx : |x - u| ≤ δ / 100) (hy : |y - v| ≤ δ / 100)
    (h : a * u + b * v ≤ c) : a * ((1 - δ) * x) + b * ((1 - δ) * y) ≤ c := by
  have h1 := mul_le_mul ha hx (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul hb hy (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h1 h2
  have h3 : a * x + b * y ≤ c + 8 * (δ / 100) := by
    linarith [(le_abs_self _).trans h1, (le_abs_self _).trans h2]
  nlinarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hd'),
    mul_le_mul_of_nonneg_right hc hd, sq_nonneg δ, hd]

def cells (L : ℕ) : ℕ := 1000 * L ^ 2 * 2 ^ L

theorem cells_pos {L : ℕ} (hL : 0 < L) : 0 < cells L := by unfold cells; positivity

theorem cells_cast (L : ℕ) : (cells L : ℝ) = 1000 * (L : ℝ)^2 * 2^L := by
  unfold cells
  push_cast
  rfl

private theorem shrink_body {L : ℕ} (hL : 0 < L) {s t : ℝ}
    (hst : |s - t| ≤ 1 / (cells L : ℝ)) (ht : t ∈ grhBody L) : s ∈ body L := by
  have h : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 := one_le_pow₀ h (n := 2)
  have hd : 0 ≤ 1 / (L : ℝ)^2 := by positivity
  have hd' : 1 / (L : ℝ)^2 ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one h1
  have hz : ‖Z L s - Z L t‖ ≤ (1 / (L : ℝ)^2) / 100 := by
    refine (Z_lipschitz hL s t).trans ((mul_le_mul_of_nonneg_left hst (by positivity)).trans ?_)
    rw [cells_cast]
    have hl : (0 : ℝ) < L := by exact_mod_cast hL
    field_simp
    norm_num
  have hx := (Complex.abs_re_le_norm _).trans hz
  have hy := (Complex.abs_im_le_norm _).trans hz
  rw [Complex.sub_re] at hx
  rw [Complex.sub_im] at hy
  change InGrhBody (Z L t) at ht
  intro a ha
  obtain ⟨hax, hay, hc⟩ := coeff_bounds ha
  obtain ⟨hplus, hminus⟩ := ht a ha
  simp only [GoldbachLinnikTriple.inTiltBoth, Complex.re_ofReal_mul, Complex.im_ofReal_mul, shrink]
  refine ⟨tilt_perturb hax hay hc hd hd' hx hy hplus, ?_⟩
  simpa only [neg_mul, ← sub_eq_add_neg] using
    tilt_perturb hax (by rwa [abs_neg] : |-a.y| ≤ 4) hc hd hd' hx hy
      (by simpa only [neg_mul, ← sub_eq_add_neg] using hminus)

theorem shrink_orbit {L : ℕ} (hL : 0 < L) {s t : ℝ}
    (hst : |s - t| ≤ 1 / (cells L : ℝ)) (ht : t ∈ grhOrbitBody L) : s ∈ good L := by
  simp only [grhOrbitBody, Set.mem_inter_iff, Set.mem_preimage] at ht
  simp only [good, Set.mem_inter_iff, Set.mem_preimage]
  have aux (x : ℝ) : |s + x - (t + x)| ≤ 1 / (cells L : ℝ) := by
    rw [add_sub_add_right_eq_sub]
    exact hst
  exact ⟨⟨shrink_body hL hst ht.1.1, shrink_body hL (aux (1 / 3)) ht.1.2⟩,
    shrink_body hL (aux (2 / 3)) ht.2⟩

def cell (L j : ℕ) : Set ℝ := Set.Ioc ((j:ℝ)/cells L) (((j:ℝ)+1)/cells L)

def marked (L : ℕ) : Finset ℕ :=
  (range (cells L)).filter (fun j => ∃ s ∈ cell L j, s ∉ good L)

def markedSet (L : ℕ) : Set ℝ := ⋃ j ∈ marked L, cell L j

theorem cell_inside {L j : ℕ} (hj : j ∈ marked L) : cell L j ⊆ Set.Ioc (0:ℝ) 1 := by
  have hj' := mem_range.mp (mem_filter.mp hj).1
  have h : (0 : ℝ) < cells L := by exact_mod_cast (Nat.zero_le j).trans_lt hj'
  intro t ht
  refine ⟨lt_of_le_of_lt (by positivity : (0:ℝ) ≤ (j:ℝ)/cells L) ht.1, ht.2.trans ?_⟩
  rw [div_le_iff₀ h, one_mul]
  exact_mod_cast hj'

theorem cell_disjoint (L : ℕ) :
    Set.PairwiseDisjoint (marked L : Set ℕ) (cell L) := by
  intro i _ j _ hij
  have aux {i j : ℕ} (hij : i < j) : Disjoint (cell L i) (cell L j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact not_le.mpr hj.1 (hi.2.trans (div_le_div_of_nonneg_right h (by positivity)))
  exact (lt_or_gt_of_ne hij).elim aux fun h => (aux h).symm

theorem cell_width {L j : ℕ} {s t : ℝ} (hs : s ∈ cell L j) (ht : t ∈ cell L j) :
    |s - t| ≤ 1 / (cells L : ℝ) := by
  unfold cell at hs ht
  rw [Set.mem_Ioc] at hs ht
  rw [add_div] at hs ht
  rw [abs_le]
  constructor <;> linarith

theorem bad_subset_marked {L : ℕ} (hL : 0 < L) :
    Set.Ioc (0 : ℝ) 1 ∩ (good L)ᶜ ⊆ markedSet L := by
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
  have hj : j ∈ marked L :=
    mem_filter.mpr ⟨mem_range.mpr (by unfold j; omega), x, hc, hb⟩
  exact Set.mem_biUnion hj hc

theorem marked_subset_bad {L : ℕ} (hL : 0 < L) :
    markedSet L ⊆ Set.Ioc (0 : ℝ) 1 ∩ (grhOrbitBody L)ᶜ := by
  intro t ht
  obtain ⟨j, hj, ht⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨s, hs, hx⟩ := (mem_filter.mp hj).2
  exact ⟨cell_inside hj ht, fun h => hx (shrink_orbit hL (cell_width hs ht) h)⟩

theorem cell_volume (L j : ℕ) : volume (cell L j) = ENNReal.ofReal (1 / (cells L:ℝ)) := by
  rw [cell, Real.volume_Ioc, add_div, add_sub_cancel_left]

theorem marked_bound : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L →
    ((marked L).card:ℝ) ≤ C * Real.exp (-(347/1000) * (L:ℝ)) * cells L := by
  obtain ⟨C, hC, H⟩ := GoldbachLinnikTriple.grhOrbitBody_bad_volume
  refine ⟨C, hC, fun L hL => ?_⟩
  have ht := (measure_mono (marked_subset_bad hL)).trans (H L hL)
  rw [markedSet, measure_biUnion_finset (cell_disjoint L) (fun j _ => measurableSet_Ioc)] at ht
  simp only [cell_volume, sum_const, nsmul_eq_mul] at ht
  have h : (0 : ℝ) < cells L := by exact_mod_cast cells_pos hL
  rw [← div_le_iff₀ h]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
    (by positivity : 0 ≤ 1 / (cells L : ℝ)), ENNReal.toReal_ofReal
    (by positivity : 0 ≤ C * Real.exp (-(347 / 1000) * (L : ℝ))), mul_one_div] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top ht

end
end GBLin.LongArc

end

/- LongGridRat -/
section

/-!
The rational approximation on a whole cell follows
ShortLinnikCells.cell_rational in BlueLinnikShortLargeValueEnergy.
The auxiliary denominator is chosen to be a multiple of 32 so that
the geometric-sum estimate can use its full aperture.
-/

namespace GBLin.LongArc
open Finset Filter MeasureTheory
open scoped Classical

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem cell_rational (c : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ r : ℚ, r.den ≤ Q ∧ ∀ t : ℝ, |t-c| ≤ 1/(Q:ℝ)^2 →
      |t-(r:ℝ)| ≤ 2/((Q:ℝ)*r.den) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le c hQ
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hle : (r.den:ℝ) ≤ Q := by exact_mod_cast hden
  refine ⟨r, hden, fun t ht => ?_⟩
  have hc : |c-(r:ℝ)| ≤ 1/((Q:ℝ)*r.den) := hr.trans (by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr; linarith)
  have ht' : |t-c| ≤ 1/((Q:ℝ)*r.den) := ht.trans (by
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]; gcongr)
  calc |t-(r:ℝ)| ≤ |t-c|+|c-(r:ℝ)| := abs_sub_le _ _ _
       _ ≤ _ := (add_le_add ht' hc).trans_eq (by ring)

def gridRoot (L : ℕ) : ℝ := Real.sqrt ((2:ℝ)^L)
def gridJ (L : ℕ) : ℕ := ⌊gridRoot L / 32⌋₊

theorem gridRoot_pos (L : ℕ) : 0 < gridRoot L := by unfold gridRoot; positivity

theorem gridRoot_sq (L : ℕ) : gridRoot L ^ 2 = (2:ℝ)^L :=
  Real.sq_sqrt (by positivity)

theorem gridJ_bound (L : ℕ) : 32 * (gridJ L:ℝ) ≤ gridRoot L := by
  have := Nat.floor_le (show 0 ≤ gridRoot L / 32 by exact div_nonneg (gridRoot_pos L).le (by norm_num))
  unfold gridJ
  linarith

theorem gridJ_lower {L : ℕ} (hl : 10 ≤ L) : 0 < gridJ L ∧ gridRoot L ≤ 64 * (gridJ L:ℝ) := by
  have hr : 32 ≤ gridRoot L := by
    rw [gridRoot, Real.le_sqrt (by norm_num) (by positivity)]
    exact le_trans (by norm_num : (32:ℝ)^2 ≤ 2^10) (pow_le_pow_right₀ (by norm_num) hl)
  have hp : 1 ≤ gridJ L := Nat.le_floor (by norm_num; linarith)
  have hp' : (1:ℝ) ≤ gridJ L := by exact_mod_cast hp
  have ht : gridRoot L / 32 < (gridJ L:ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨hp, by linarith⟩

theorem gridQ_of_sqrt : ∀ᶠ N : ℕ in atTop, ∀ L, Range N L →
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ gridRoot L → q ∈ Q N := by
  filter_upwards [Q_interval, eventually_ge_atTop (1:ℕ)] with N hq hn
  intro L h q hq0 hqr
  have hlog : (2 : ℝ)^Nat.log 2 N ≤ (N:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  refine hq (mem_Icc.mpr ⟨hq0, Nat.le_floor (hqr.trans ?_)⟩)
  apply le_trans _ (Real.rpow_le_rpow (by positivity) hlog
    (show (0:ℝ) ≤ 49995 / 100000 by norm_num))
  rw [gridRoot, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_natCast_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have ht : (10000 : ℝ)*L ≤ 9999*(Nat.log 2 N : ℝ) := by exact_mod_cast h.2
  linarith

theorem gridRoot_sq_le {N L : ℕ} (hn : 1 ≤ N) (h : Range N L) : gridRoot L ^ 2 ≤ (N:ℝ) := by
  have hl : L ≤ Nat.log 2 N := by have := h.2; omega
  rw [gridRoot_sq]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans
    (Nat.pow_log_le_self 2 (by omega : N ≠ 0))

theorem grid_rat {L : ℕ} (hl : 10 ≤ L) (j : ℕ) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ (q:ℝ) ≤ gridRoot L ∧ a.natAbs.Coprime q ∧
      ∀ t ∈ cell L j, |t - (a:ℝ) / q| ≤ 1 / (2 * (q:ℝ)) ∧
      ‖(((q:ℝ)*t:ℝ) : AddCircle (1:ℝ))‖ ≤ 1 / (16 * (gridJ L:ℝ)) := by
  have hj := (gridJ_lower hl).1
  have hjr : (1:ℝ) ≤ gridJ L := by exact_mod_cast hj
  have hjp : (0:ℝ) < gridJ L := zero_lt_one.trans_le hjr
  have hQ : 0 < 32 * gridJ L := by positivity
  have hQ' : ((32 * gridJ L : ℕ):ℝ) ≤ gridRoot L := by
    push_cast
    exact gridJ_bound L
  have hQ2 : ((32 * gridJ L : ℕ):ℝ)^2 ≤ cells L := by
    refine (pow_le_pow_left₀ (by positivity) hQ' 2).trans ?_
    rw [gridRoot_sq, cells_cast]
    apply le_mul_of_one_le_left (by positivity)
    have hl' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith
  obtain ⟨r, hr, hcell⟩ := cell_rational ((j:ℝ)/cells L) _ hQ
  refine ⟨r.den, r.num, r.pos, (Nat.cast_le.mpr hr).trans hQ', r.reduced, ?_⟩
  intro t ht
  have h1 : |t - (j:ℝ)/cells L| ≤ 1 / ((32 * gridJ L : ℕ):ℝ)^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) hQ2)
    have ht' := ht.2
    rw [add_div] at ht'
    linarith
  have h2 := hcell t h1
  rw [Rat.cast_def] at h2
  push_cast at h2
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.pos
  constructor
  · refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [UnitAddCircle.norm_eq]
    refine (round_le _ r.num).trans ?_
    have he : (r.den:ℝ)*t - r.num = r.den * (t - (r.num:ℝ) / r.den) := by field_simp
    rw [he, abs_mul, abs_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left h2 hd.le).trans_eq (by field_simp; ring)

end
end GBLin.LongArc

end

/- LongBadLocal -/
section

/-!
Charge the nonnegative excess over the common principal-part majorant
on each marked cell. This leaves only a single integral of the majorant
on the complement of the major arcs.
-/

namespace GBLin.LongArc
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped Classical

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def excess (N : ℕ) (t : ℝ) : ℝ := max (‖SΛ N t‖^2 - 4 * tails N t) 0

theorem excess_continuous (N : ℕ) : Continuous (excess N) :=
  (((continuous_sharpSum N ArithmeticFunction.vonMangoldt).norm.pow 2).sub
    (continuous_const.mul (tails_continuous N))).max continuous_const

theorem excess_nonneg (N : ℕ) (t : ℝ) : 0 ≤ excess N t := le_max_right _ _

private theorem decomp (N q : ℕ) (t : ℝ) : SΛ N t = E N q t + sharpSum N (model q) t := by
  unfold SΛ E sharpSum errorCoeff
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_sub, sub_mul, sub_add_cancel]

private theorem sum_three (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add_left (norm_add_le x y) ‖z‖)) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ + ‖y‖ - ‖z‖),
    sq_nonneg ‖z‖]

private theorem excess_point {N q : ℕ} (hq : q ∈ Q N) (hqq : (q:ℝ)^2 ≤ (N:ℝ))
    {a : ℤ} (ha : a.natAbs.Coprime q) {t : ℝ} (ht : |t - (a:ℝ)/q| ≤ 1/(2*(q:ℝ))) :
    excess N t ≤ 4 * ‖E N q t‖^2 + 256 * N := by
  have hmodel := Arc.model_close N q a (Q_pos hq) ha _ ht
  rw [add_sub_cancel] at hmodel
  have hmp : ‖sharpSum N (model q) t - pole N q (t - (a:ℝ)/q)‖ ≤ 8 * (q:ℝ) := hmodel
  have hp := pole_le_tails_int N hq ha t
  refine max_le ?_ (by positivity)
  have h3 := sum_three (E N q t) (sharpSum N (model q) t - pole N q (t - (a:ℝ)/q))
    (pole N q (t - (a:ℝ)/q))
  rw [add_assoc, sub_add_cancel, ← decomp] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hmp 2
  nlinarith only [h3, h4, hp, hqq]

private theorem gridJ_le (L : ℕ) : (gridJ L:ℝ) ≤ gridRoot L := by
  linarith [gridJ_bound L, Nat.cast_nonneg (α := ℝ) (gridJ L)]

private theorem gridJ_le_cells {L : ℕ} (hl : 10 ≤ L) : (gridJ L:ℝ) ≤ cells L := by
  have hj : (1:ℝ) ≤ gridJ L := by exact_mod_cast (gridJ_lower hl).1
  have hr : 1 ≤ gridRoot L := hj.trans (gridJ_le L)
  refine (gridJ_le L).trans (le_trans (by nlinarith : gridRoot L ≤ gridRoot L ^ 2) ?_)
  rw [gridRoot_sq, cells_cast]
  apply le_mul_of_one_le_left (by positivity)
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  nlinarith

theorem cell_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ L, Range N L → 10 ≤ L →
      ∀ j ∈ marked L,
        (∫ t in cell L j, excess N t) ≤ C * (N:ℝ) * logScale N ^ 5 / gridJ L := by
  obtain ⟨C,hC,hvar⟩ := step_bound
  refine ⟨4*C+256, by positivity, ?_⟩
  filter_upwards [gridQ_of_sqrt, eventually_ge_atTop (1:ℕ)] with N hQ hn
  intro L h hl j hj
  obtain ⟨q,a,hq0,hq,ha,ht⟩ := grid_rat hl j
  have hjp := (gridJ_lower hl).1
  have hjr : (0:ℝ) < gridJ L := by exact_mod_cast hjp
  have hmul : q * gridJ L ≤ N := by
    have hm := mul_le_mul hq (gridJ_le L) (Nat.cast_nonneg _) (gridRoot_pos L).le
    rw [← sq] at hm
    exact_mod_cast hm.trans (gridRoot_sq_le hn h)
  have hqq := (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2).trans (gridRoot_sq_le hn h)
  have hv := hvar N q (gridJ L) hq0 hjp hmul (cell L j) measurableSet_Ioc
    (cell_inside hj) fun t htc => (ht t htc).2
  have he : Continuous (E N q) := continuous_sharpSum _ _
  have hi : IntegrableOn (fun t => 4 * ‖E N q t‖^2) (cell L j) :=
    (continuous_const.mul (he.norm.pow 2)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hc : IntegrableOn (fun _ : ℝ => 256 * (N:ℝ)) (cell L j) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hb : 256 * (N:ℝ) * (1 / cells L) ≤ 256 * N * logScale N ^ 5 / gridJ L := by
    rw [mul_one_div]
    refine (div_le_div_of_nonneg_left (by positivity) hjr (gridJ_le_cells hl)).trans ?_
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (one_le_logScale hn))) hjr.le
  calc
    _ ≤ ∫ t in cell L j, (4 * ‖E N q t‖^2 + 256 * N) := by
      refine setIntegral_mono_on ((excess_continuous N).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self) (hi.add hc) measurableSet_Ioc ?_
      exact fun t htc => excess_point (hQ L h q hq0 hq) hqq ha (ht t htc).1
    _ = 4 * (∫ t in cell L j, ‖E N q t‖^2) + 256 * (N:ℝ) * (1 / cells L) := by
      rw [integral_add hi hc, integral_const_mul, setIntegral_const, Measure.real, cell_volume,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm (1 / _)]
    _ ≤ 4 * (C * (N:ℝ) * logScale N ^ 5 / gridJ L) + 256 * N * logScale N ^ 5 / gridJ L := by
      exact add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) hb
    _ = _ := by ring

end
end GBLin.LongArc

end

/- LongBad -/
section

/-!
The marked cell count and the stepped variance leave an exponential
saving of 347 / 1000 minus log 2 / 2, uniform in the long range.
-/

namespace GBLin.LongArc
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped Classical Topology

noncomputable section

private theorem grid_log_bound {N L : ℕ} (hn : 1 ≤ N) (hl : 10 ≤ L)
    (h : Range N L) : logScale N ≤ 12 * (L:ℝ) := by
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ht := (GoldbachLinnikTriple.natLog_real_bounds hn).1
  have hv : Real.log (N:ℝ) / Real.log 2 < (Nat.log 2 N:ℝ) + 1 := by linarith
  have hn' : Real.log (N:ℝ) ≤ (Nat.log 2 N:ℝ) + 1 :=
    ((div_lt_iff₀ h2).mp hv).le.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_two_lt_d9]))
  have hb : 7 * (Nat.log 2 N:ℝ) ≤ 25 * L := by exact_mod_cast h.1
  have hl' : (10:ℝ) ≤ L := by exact_mod_cast hl
  rw [logScale, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

private theorem grid_exp (L : ℕ) :
    Real.exp (-(347 / 1000) * L) * (2:ℝ)^L =
      Real.exp (-(347 / 1000 - Real.log 2 / 2) * L) * gridRoot L := by
  have he : gridRoot L = Real.exp ((L:ℝ) * Real.log 2 / 2) := by
    rw [← Real.log_pow, ← Real.log_sqrt (by positivity), Real.exp_log (by positivity)]
    rfl
  rw [he, ← Real.exp_log (by positivity : (0:ℝ) < 2 ^ L), Real.log_pow,
      ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem marked_saving (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      ((marked L).card:ℝ) * C * (12 * (L:ℝ))^5 ≤ ε * gridJ L := by
  obtain ⟨A,hA,hcard⟩ := marked_bound
  let δ : ℝ := 347 / 1000 - Real.log 2 / 2
  let K : ℝ := 64000 * A * C * 12^5
  have hδ : 0 < δ := by unfold δ; linarith [Real.log_two_lt_d9]
  have hK : 0 < K := by unfold K; positivity
  have hlim : Tendsto (fun L : ℕ => (L:ℝ)^7 * Real.exp (-δ * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((7:ℕ):ℝ) δ hδ).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < ε / K by positivity)),
    eventually_ge_atTop (10:ℕ)] with L h hl
  have hs := (lt_div_iff₀ hK).mp h
  calc
    _ ≤ (A * Real.exp (-(347 / 1000) * L) * cells L) * C * (12 * (L:ℝ))^5 := by
      gcongr
      exact hcard L (by omega)
    _ = A * C * 1000 * 12^5 * (L:ℝ)^7 * (Real.exp (-(347 / 1000) * L) * 2^L) := by
      rw [cells_cast]
      ring
    _ = A * C * 1000 * 12^5 * (L:ℝ)^7 * (Real.exp (-δ * L) * gridRoot L) := by
      rw [grid_exp]
    _ ≤ A * C * 1000 * 12^5 * (L:ℝ)^7 * (Real.exp (-δ * L) * (64 * gridJ L)) := by
      gcongr
      exact (gridJ_lower hl).2
    _ = ((L:ℝ)^7 * Real.exp (-δ * L) * K) * gridJ L := by unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs.le (by positivity)

theorem excess_bound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ L, Range N L →
    (∫ t in markedSet L, excess N t) ≤ ε * (N:ℝ) := by
  obtain ⟨C,hC,hvar⟩ := cell_energy
  filter_upwards [hvar, range_eventually (marked_saving C hC ε hε),
    range_eventually (eventually_ge_atTop (10:ℕ)), eventually_ge_atTop (1:ℕ)]
    with N hv hsave hL hn
  intro L h
  have hl := hL L h
  have hj : (0:ℝ) < gridJ L := by exact_mod_cast (gridJ_lower hl).1
  have hlog : 0 < logScale N := zero_lt_one.trans_le (one_le_logScale hn)
  rw [markedSet, integral_biUnion_finset (s := cell L) (marked L) (fun _ _ => measurableSet_Ioc)
    (cell_disjoint L) (fun _ _ => (excess_continuous N).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)]
  calc
    _ ≤ ∑ _j ∈ marked L, C * (N:ℝ) * (12 * (L:ℝ)) ^ 5 / gridJ L := by
      refine sum_le_sum fun j hmem => (hv L h hl j hmem).trans ?_
      gcongr
      exact grid_log_bound hn hl h
    _ = ((marked L).card * C * (12 * (L:ℝ)) ^ 5) * N / gridJ L := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ hj, mul_right_comm ε]
      exact mul_le_mul_of_nonneg_right (hsave L h) (by positivity)

private theorem bad_point (N : ℕ) (t : ℝ) :
    ‖S N t‖^2 ≤ 2 * ‖S N t - SΛ N t‖^2 + 2 * excess N t + 8 * tails N t := by
  have hn : ‖S N t‖ ≤ ‖S N t - SΛ N t‖ + ‖SΛ N t‖ := by
    simpa only [sub_add_cancel] using norm_add_le (S N t - SΛ N t) (SΛ N t)
  have he : ‖SΛ N t‖^2 - 4 * tails N t ≤ excess N t := le_max_left _ _
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2,
    sq_nonneg (‖S N t - SΛ N t‖ - ‖SΛ N t‖), he]

private theorem restrict_le {A B : Set ℝ} (hab : A ⊆ B) (hb : B ⊆ Set.Ioc (0:ℝ) 1)
    {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ t, 0 ≤ f t) :
    (∫ t in A, f t) ≤ ∫ t in B, f t :=
  setIntegral_mono_set (hc.integrableOn_Icc.mono_set (hb.trans Set.Ioc_subset_Icc_self))
    (ae_of_all _ hn) (ae_of_all _ hab)

theorem bad (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L, Range N L →
    int N L ((maj N)ᶜ ∩ (good L)ᶜ) (fun _ => 1) ≤ ε := by
  have hp : 0 < ε / 8 := by positivity
  have hlim : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [cut_energy _ hp, tails_bound _ hp, excess_bound _ hp,
    hlim.eventually_ge_atTop 1, range_eventually (eventually_ge_atTop (1:ℕ)),
    eventually_ge_atTop (1:ℕ)] with N hcut htail hexc hlog hL hn
  intro L h
  let A := Set.Ioc (0:ℝ) 1 ∩ ((maj N)ᶜ ∩ (good L)ᶜ)
  have hA : MeasurableSet A := measurableSet_Ioc.inter
    ((maj_measurable N).compl.inter (good_measurable L).compl)
  have hi : A ⊆ Set.Ioc (0:ℝ) 1 := Set.inter_subset_left
  have hi' := hi.trans Set.Ioc_subset_Icc_self
  have hmark : A ⊆ markedSet L :=
    fun _ ht => bad_subset_marked (hL L h) ⟨ht.1,ht.2.2⟩
  have hminor : A ⊆ Set.Ioc (0:ℝ) 1 ∩ (maj N)ᶜ := fun _ ht => ⟨ht.1,ht.2.1⟩
  have hd : Continuous (fun t => ‖S N t - SΛ N t‖ ^ 2) :=
    ((S_continuous N).sub (continuous_sharpSum _ _)).norm.pow 2
  have hd' : (∫ t in A, ‖S N t - SΛ N t‖ ^ 2) ≤ (ε / 8) * N :=
    (restrict_le hi Set.Subset.rfl hd (fun _ => sq_nonneg _)).trans
      (hcut.trans (div_le_self (by positivity) (one_le_pow₀ hlog)))
  have he' : (∫ t in A, excess N t) ≤ (ε / 8) * N :=
    (restrict_le hmark ((marked_subset_bad (hL L h)).trans Set.inter_subset_left)
      (excess_continuous N) (excess_nonneg N)).trans (hexc L h)
  have ht' : (∫ t in A, tails N t) ≤ (ε / 8) * N :=
    (restrict_le hminor Set.inter_subset_left (tails_continuous N) (tails_nonneg N)).trans htail
  have hdI : IntegrableOn (fun t => 2 * ‖S N t - SΛ N t‖ ^ 2) A :=
    (continuous_const.mul hd).integrableOn_Icc.mono_set hi'
  have heI : IntegrableOn (fun t => 2 * excess N t) A :=
    (continuous_const.mul (excess_continuous N)).integrableOn_Icc.mono_set hi'
  have htI : IntegrableOn (fun t => 8 * tails N t) A :=
    (continuous_const.mul (tails_continuous N)).integrableOn_Icc.mono_set hi'
  simp only [int, mul_one]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∫ t in A, (2 * ‖S N t - SΛ N t‖^2 + 2 * excess N t + 8 * tails N t) :=
      setIntegral_mono_on (((S_continuous N).norm.pow 2).integrableOn_Icc.mono_set hi')
        ((hdI.add heI).add htI) hA fun t _ => bad_point N t
    _ ≤ _ := by
      have hdeI : IntegrableOn (fun t => 2 * ‖S N t - SΛ N t‖^2 + 2 * excess N t) A :=
        hdI.add heI
      rw [integral_add hdeI htI, integral_add hdI heI, integral_const_mul,
        integral_const_mul, integral_const_mul]
      linarith only [hd', he', ht', mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) N)]

end
end GBLin.LongArc

end

/- LongPSDCombine -/
section

/-!
Assembly in the range 7/25 ≤ L / ⌊log₂ N⌋ ≤ 9999/10000.
The indexing identity for the dyadic sum follows LinnikTripleCenteredEnergy.lean
by ranko-sama (57de868b029435038cdb1efc946b5e09d7b17258).
-/

namespace GBLin.LongArc
open Filter Finset MeasureTheory GoldbachLiLiuFourier GoldbachLiLiuMixedResidual LongPSD
open GoldbachLinnikTriple (K20 norm_sq_add_le_weighted)

private theorem diagonal_gain {N L : ℕ} (hr : Range N L) (hL : 1000000 ≤ L) :
    (17331/50000:ℝ) * (9999/10000) * ((Nat.log 2 N:ℝ)+1) / L -
      (4999/10000:ℝ) * (6931/10000) * (Nat.log 2 N:ℝ) / (2 * L) ≤
    (173344993/1000000000:ℝ)*(25/7) + 1/1000000 := by
  have hl : (1000000:ℝ) ≤ L := by exact_mod_cast hL
  have hb : 7 * (Nat.log 2 N:ℝ) ≤ 25 * (L:ℝ) := by exact_mod_cast hr.1
  have h0 : (0:ℝ) < L := by linarith
  field_simp
  linarith

private theorem clipped_sixth :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, Range N L →
      int N L Set.univ (moment 3 3) ≤ 2 - 1/10000 := by
  let ε : ℝ := 1/1000000
  have hε : 0 < ε := by norm_num [ε]
  filter_upwards [range_eventually (eventually_ge_atTop 1000000),
      residual_control ε hε, bad ε hε,
      major 1 1 (by decide) (by decide) ε hε,
      major 2 0 (by decide) (by decide) ε hε,
      major 3 3 (by decide) (by decide) ε hε,
      discrete11 ε hε, discrete20 ε hε, discrete33 ε hε,
      full11 ε hε, full20 ε hε] with N hL hr hb hm1 hm2 hm3 hd1 hd2 hd3 hf1 hf2
  intro L h
  have hres := hr L h
  rw [residual_eq, residual_eq, aW, bW] at hres
  have hbin := binaryGramLimit_le GoldbachLiLiuRomanoffAggregate.romanoff_cap_128675.le
  have hdiag := diagonal_gain h (hL L h)
  have he : ε = 1/1000000 := rfl
  have h11 : int N L Set.univ (moment 1 1) - int N L (maj N) (moment 1 1) ≤
      (751/250 : ℝ) * (5147/4000) + 173344993/1000000000 * (25/7) + 1/1000000 + 3*ε := by
    linear_combination hdiag + 751/250 * hbin + (abs_le.mp (hm1 L h)).1 + hd1 L h + hf1 L h
  have h20 : int N L Set.univ (moment 2 0) - int N L (maj N) (moment 2 0) ≤
      (751/250 : ℝ) * (110745/100000) + 3*ε := by
    linear_combination 751/250 * K20_bound + (abs_le.mp (hm2 L h)).1 + hd2 L h + hf2 L h
  have h33 : int N L (maj N) (moment 3 3) ≤ 103374/100000 + 2*ε := by
    linear_combination (abs_le.mp (hm3 L h)).2 + hd3 L h
  linear_combination (norm := (ring_nf; linarith only)) hres + 2 * hb L h + 142/1000 * h11 +
    99/1000 * h20 + h33 + (5+3*(142/1000+99/1000)) * he

theorem G2_eq (L : ℕ) (t : ℝ) : G2 L t = dyadic L t := by
  unfold G2 dyadic
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => phase (((2 ^ (k + 1) : ℕ) : ℝ) * t))]
  have hIcc : Icc 1 L = (range L).image (fun k => k + 1) := by
    ext x
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro hx; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hIcc, sum_image (fun a _ b _ h => by omega)]
  rfl

private theorem transfer (N L : ℕ) (hl : 0 < L) :
    avgEnergy N L ≤
      (1 + 1/1000000) * (∫ t in Set.Ioc (0:ℝ) 1, ‖S N t‖^2 * ‖Z L t‖^6) +
      (1 + 1000000) * (∫ t in Set.Ioc (0:ℝ) 1, ‖Sp N t - S N t‖^2) := by
  have hx := ((S_continuous N).norm.pow 2).mul ((Z_continuous L).norm.pow 6)
  have hy := ((Sp_continuous N).sub (S_continuous N)).norm.pow 2
  have hz := ((Sp_continuous N).mul ((Z_continuous L).pow 3)).norm.pow 2
  have hu : IntegrableOn (fun t => (1+1/1000000:ℝ) * (‖S N t‖^2 * ‖Z L t‖^6))
      (Set.Ioc (0:ℝ) 1) := ((continuous_const (y := (1 + 1/1000000:ℝ))).mul hx).integrableOn_Ioc
  have hv : IntegrableOn (fun t => (1+1000000:ℝ) * ‖Sp N t - S N t‖^2)
      (Set.Ioc (0:ℝ) 1) := ((continuous_const (y := (1 + 1000000:ℝ))).mul hy).integrableOn_Ioc
  rw [avgEnergy, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [G2_eq]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hu hv]
  refine integral_mono hz.integrableOn_Ioc (hu.add hv) ?_
  intro t
  change ‖Sp N t * (Z L t)^3‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow, norm_pow, ← pow_mul]
  have hp := norm_sq_add_le_weighted (1/1000000) (by norm_num)
    (S N t) (Sp N t - S N t)
  rw [add_sub_cancel] at hp
  have h6 : ‖Z L t‖^6 ≤ 1 := pow_le_one₀ (norm_nonneg _) (Z_norm_le hl t)
  have he := mul_le_of_le_one_right (sq_nonneg ‖Sp N t - S N t‖) h6
  dsimp
  norm_num at hp
  linarith only [he, mul_le_mul_of_nonneg_right hp (pow_nonneg (norm_nonneg (Z L t)) 6)]

theorem long_subpower :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, Range N L →
      avgEnergy N L ≤ (2-1/20000:ℝ) * (2 * N) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [clipped_sixth, clip_energy 1 zero_lt_one,
    ht.eventually_ge_atTop 10000, range_eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with N hc he hlog hL hN
  intro L hr
  have hx := hc L hr
  rw [int33, Set.inter_univ, div_le_iff₀ (by positivity)] at hx
  have hl : 10000 ≤ Real.log N := hlog
  have hs : (10000:ℝ)^4 ≤ (Real.log N)^4 := pow_le_pow_left₀ (by norm_num) hl 4
  have hh := he.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hs)
  refine (transfer N L (hL L hr)).trans ?_
  linarith only [hx, hh, Nat.cast_nonneg (α := ℝ) N]

end GBLin.LongArc

end

/- Long -/
section

/-!
The endpoint estimate specializes the integral calculation in
LinnikTripleCenteredEnergy.lean by ranko-sama, final assembly of
57de868b029435038cdb1efc946b5e09d7b17258. The explicit residual margin
allows a fixed interval of lengths to be removed from the question.
-/

namespace GBLin
open Filter Finset MeasureTheory
open scoped Classical Topology Interval

section Endpoint
open GoldbachLinnikTriple

private theorem full_energy :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, ‖GoldbachLinnikTriple.Sp N t * GoldbachLinnikTriple.G2 N t ^ 3‖ ^ 2) ≤
        (2 - 1 / 200 : ℝ) * 2 * N * ((Nat.log 2 N : ℕ) : ℝ) ^ 6 := by
  have hGRH : GRHProp := New.zeros_on_line New.grh
  filter_upwards [full_to_clipped_midLen_bridge, clipped_midLen_sixth_energy_eventually hGRH,
    eventually_ge_atTop (4 : ℕ)] with N hBridge hSixth hN
  have hLpos : 0 < Nat.log 2 N := Nat.log_pos (by decide) (by omega)
  have hLR : (0 : ℝ) < (Nat.log 2 N : ℕ) := by exact_mod_cast hLpos
  have hcomb :
      ∫ t in (0 : ℝ)..1, ‖GoldbachLinnikTriple.Sp N t * (GoldbachLinnikTriple.G2 N t / (Nat.log 2 N : ℂ)) ^ 3‖ ^ 2 ≤
        (2 - 1 / 200 : ℝ) * (2 * (N : ℝ)) := by
    have h1 : (1 + 1 / 500 : ℝ) * ((1985 / 1000 : ℝ) * (2 * (N : ℝ))) + (1 / 500 : ℝ) * (2 * (N : ℝ)) ≤
        (2 - 1 / 200 : ℝ) * (2 * (N : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith [hBridge, hSixth]
  have hscale (t : ℝ) :
      ‖GoldbachLinnikTriple.Sp N t * GoldbachLinnikTriple.G2 N t ^ 3‖ ^ 2 =
        ((Nat.log 2 N : ℕ) : ℝ) ^ 6 * ‖GoldbachLinnikTriple.Sp N t * (GoldbachLinnikTriple.G2 N t / (Nat.log 2 N : ℂ)) ^ 3‖ ^ 2 := by
    rw [div_pow, ← mul_div_assoc, norm_div, norm_pow, Complex.norm_natCast, div_pow, ← pow_mul]
    have h6 : (((Nat.log 2 N : ℕ) : ℝ) ^ (3 * 2)) ≠ 0 := pow_ne_zero _ hLR.ne'
    have h32 : 3 * 2 = 6 := by decide
    rw [h32] at h6 ⊢
    field_simp [h6]
  simp_rw [hscale]
  rw [intervalIntegral.integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left hcomb (pow_nonneg hLR.le 6)
  linarith [show ((Nat.log 2 N : ℕ) : ℝ) ^ 6 * ((2 - 1 / 200 : ℝ) * (2 * (N : ℝ))) =
    (2 - 1 / 200 : ℝ) * 2 * (N : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) ^ 6 by ring]

theorem endpoint :
    ∀ᶠ N : ℕ in atTop,
      mass N (Nat.log 2 N) ≤ (2 - 1 / 200) * 2 * (N : ℝ) * (Nat.log 2 N : ℝ)^6 := by
  filter_upwards [full_energy] with N hN
  exact (GoldbachLinnikTriple.parseval_bridge N).trans hN

end Endpoint

theorem long_mass :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, L ≤ Nat.log 2 N → 9999 * Nat.log 2 N ≤ 10000 * L →
      mass N L ≤ (2 - 1 / 500) * 2 * (N : ℝ) * (L : ℝ)^6 := by
  filter_upwards [endpoint] with N hN L h hi
  exact near_transfer h hi hN

theorem long_variance :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ L : ℕ, admissible N L →
      9999 * Nat.log 2 N ≤ 10000 * L →
      fluct N L ≤ (1 - 1 / 1000) * 2 * (N : ℝ) * (L : ℝ)^6 := by
  filter_upwards [long_mass, centered (1 / 500) (by norm_num)] with N hm h hev L hL hi
  rw [show (1 / 1000 : ℝ) = (1 / 500 : ℝ) / 2 by norm_num]
  exact h hev L hL (hm L hL.2 hi)

theorem short_pairs_iff : ShortPairSaving ↔ Target := by
  rw [← pair_iff_target]
  constructor
  · rintro ⟨ε,hε,he,h⟩
    refine ⟨min ε (1 / 500), lt_min hε (by norm_num), lt_of_le_of_lt (min_le_left _ _) he, ?_⟩
    filter_upwards [h,long_mass] with N hs hl hev L ha
    rcases lt_or_ge (10000 * L) (9999 * Nat.log 2 N) with ht|ht
    · exact (hs hev L ha ht).trans (by gcongr; exact min_le_left _ _)
    · have h₀ : 0 ≤ tieMass N L :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (pw_nonneg _) (pw_nonneg _)
      calc
        _ ≤ mass N L := by rw [mass_split]; exact le_add_of_nonneg_left h₀
        _ ≤ _ := (hl L ha.2 ht).trans (by gcongr; exact min_le_right _ _)
  · rintro ⟨ε,hε,he,h⟩
    refine ⟨ε,hε,he,?_⟩
    filter_upwards [h] with N hs hev L ha _
    exact hs hev L ha

theorem short_integral_iff_target : ShortIntegral ↔ Target :=
  short_integral_iff.trans (short_energy_iff_pairs.trans short_pairs_iff)

end GBLin

end

/- ShortFinal -/
section

/-! The only remaining lengths are strictly below seven twenty-fifths
of the full dyadic length. -/

namespace GBLin
open Filter

theorem target_of_low_range {ε : ℝ} (hε : 0 < ε)
    (hshort : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ L : ℕ, admissible N L → 25 * L < 7 * Nat.log 2 N →
        avgEnergy N L ≤ (2 - ε) * (2 * (N : ℝ))) : Target := by
  apply short_integral_iff_target.mp
  refine ⟨min ε (1 / 20000), lt_min hε (by norm_num),
    lt_of_le_of_lt (min_le_right ..) (by norm_num), ?_⟩
  filter_upwards [hshort, LongArc.long_subpower] with N hs hl hev L ha hu
  rcases lt_or_ge (25 * L) (7 * Nat.log 2 N) with h | h
  · exact (hs hev L ha h).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left ..) _) (by positivity))
  · exact (hl L ⟨h, hu.le⟩).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right ..) _) (by positivity))

def LowIntegral : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ L : ℕ, admissible N L → 25 * L < 7 * Nat.log 2 N →
      avgEnergy N L ≤ (2 - ε) * (2 * (N : ℝ))

theorem low_integral_iff_target : LowIntegral ↔ Target := by
  constructor
  · rintro ⟨ε, hp, h⟩
    exact target_of_low_range hp h
  intro h
  obtain ⟨ε, hp, _, hs⟩ := short_integral_iff_target.mpr h
  refine ⟨ε, hp, ?_⟩
  filter_upwards [hs] with N hN he L ha hL
  exact hN he L ha (by omega)

end GBLin

end
