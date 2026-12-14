import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryReduction
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.LengthReduction
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryPressure

/- AlignedGrowth -/
section

/-! Elementary growth estimates for the aligned lengths. -/
namespace GBLin.Aligned
open Filter

theorem tendsto_mul (M : ℕ) [NeZero M] :
    Tendsto (fun T : ℕ => M*T) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (NeZero.pos M)) tendsto_id

theorem log_square (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      2 * Real.log N ≤ ε * (m:ℝ)^2 := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 0,
    ht.eventually_ge_atTop (32 * (d:ℝ)^4 / ε^2)] with N hN hs m hm
  have hc : 32 * (d:ℝ)^4 ≤ Real.log N * ε^2 :=
    (div_le_iff₀ (by positivity)).mp hs
  rw [Nat.cast_mul] at hm
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hN
  linear_combination 4 * hm + (m:ℝ)^4 * hc

theorem eventually_length (d : ℕ) {P : ℕ → Prop} (h : ∀ᶠ m : ℕ in atTop, P m) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 → P m := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop ((k:ℝ)^2),
    log_square d (by norm_num : (0:ℝ) < 2)] with N hN hs m hm
  apply hk
  have he : (k:ℝ) ≤ m := le_of_sq_le_sq (by linarith only [hN, hs m hm]) (by positivity)
  exact_mod_cast he

theorem log_div_square (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      2 * Real.log N / (m:ℝ)^2 ≤ ε := by
  filter_upwards [log_square d hε, eventually_length d (eventually_gt_atTop 0)]
    with N hN hp m hm
  have hpos := hp m hm
  exact (div_le_iff₀ (by positivity)).mpr (hN m hm)

theorem twice_pow {N L : ℕ} (hN : 4 ≤ N) (h : (2:ℝ)^L ≤ (N:ℝ)^(2805/10000:ℝ)) :
    2*2^L ≤ N := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h2 : (2:ℝ) ≤ Real.sqrt N := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast hN
  have h3 : (2:ℝ)^L ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact h.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  have h4 : (2:ℝ)*2^L ≤ N := by
    refine (mul_le_mul h2 h3 (by positivity) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← sq, Real.sq_sqrt (by positivity)]
  exact_mod_cast h4

end GBLin.Aligned

end

/- AlignedRound -/
section

/-! Passing from arbitrary short lengths to the next two multiples.
The input to the monotonicity argument is the unnormalised second moment. -/

namespace GBLin.Aligned
open Filter Finset
open scoped Topology

theorem mass_mono_left {N N' : ℕ} (h : N ≤ N') (L : ℕ) : mass N L ≤ mass N' L := by
  unfold mass
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  exact filter_subset_filter _ (range_mono (Nat.succ_le_succ h))

theorem admissible_eventually {P : ℕ → Prop} (h : ∀ᶠ L : ℕ in atTop, P L) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, admissible N L → P L := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (2^(k^4))] with N hN L ha
  refine hk L ((Nat.pow_le_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mp ?_)
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hN).trans
    ((Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _).trans ha.1)

private theorem rounded_le (n c : ℕ) : c*(n/c+1) ≤ n + c := by
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_div_le n c) _

private theorem height_lower {N L N' L' : ℕ} (hN : 4 ≤ N)
    (h1 : N ≤ N') (h2 : N' ≤ 2*N) (hL : L ≤ L') (ha : admissible N L) :
    (Real.log N')^3 ≤ 8 * (L':ℝ)^4 := by
  let b := Nat.log 2 N
  have hb : 2 ≤ b := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hx : N' ≤ 2^(b+2) := by
    have hc : N < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) N
    rw [pow_succ _ (b+1)]
    omega
  have hl : Real.log N' ≤ 2 * (b:ℝ) := by
    have hpos : (0:ℝ) < N' := by exact_mod_cast (by omega : 0 < N')
    have hh := Real.log_le_log hpos (show (N':ℝ) ≤ (2:ℝ)^(b+2) by exact_mod_cast hx)
    rw [Real.log_pow] at hh
    have hf := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (Nat.cast_nonneg (α := ℝ) (b+2))
    have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
    push_cast at hh hf
    linarith only [hh,hf,hb']
  calc
    _ ≤ (2*(b:ℝ))^3 := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hl _
    _ = 8 * (b:ℝ)^3 := by ring
    _ ≤ _ := by
      have hu : b^3 ≤ L'^4 := ha.1.trans (Nat.pow_le_pow_left hL 4)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by norm_num)

private theorem height_upper {N L N' L' d : ℕ} (hN : 4 ≤ N)
    (h1 : N ≤ N') (hL : L' ≤ L+d) (hd : 2000*d ≤ Nat.log 2 N)
    (hl : 25*L < 7*Nat.log 2 N) : (2:ℝ)^L' ≤ (N':ℝ)^(2805/10000:ℝ) := by
  have hc : 10000*L' ≤ 2805*Nat.log 2 N := by omega
  have hb : (2:ℝ)^Nat.log 2 N ≤ (N':ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 (by omega : N ≠ 0)).trans h1
  calc
    _ ≤ ((2:ℝ)^Nat.log 2 N)^(2805/10000:ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hr : 10000*(L':ℝ) ≤ 2805*(Nat.log 2 N:ℝ) := by exact_mod_cast hc
      linarith
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hb (by norm_num)

private theorem rounded_factor {n l : ℕ} (hl : 0 < l) (hn : l ≤ n) (c : ℕ) :
    ((c*(n/c+1):ℕ):ℝ) ≤ (1 + (c:ℝ)/l) * n := by
  have hl' : (0:ℝ) < l := by positivity
  calc
    _ ≤ (n:ℝ) + c := by exact_mod_cast rounded_le n c
    _ = (n:ℝ) + (c:ℝ)/l*l := by rw [div_mul_cancel₀ _ hl'.ne']
    _ ≤ (n:ℝ) + (c:ℝ)/l*n := by gcongr
    _ = _ := by ring

private theorem small_factors (M d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (2-ε)*(1+(M:ℝ)/L)*(1+(d:ℝ)/L)^6 ≤ 2-ε/2 := by
  have h (c : ℕ) : Tendsto (fun L : ℕ => 1+(c:ℝ)/L) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (c:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun L : ℕ => (2-ε)*(1+(M:ℝ)/L)*(1+(d:ℝ)/L)^6) atTop (𝓝 (2-ε)) := by
    simpa only [one_pow, mul_one] using
      ((tendsto_const_nhds (x := 2-ε)).mul (h M)).mul ((h d).pow 6)
  exact (ht.eventually (gt_mem_nhds (show 2-ε < 2-ε/2 by linarith))).mono (fun _ hx => le_of_lt hx)

theorem low_mass {δ : ℝ} (hp : 0 < δ) (d M : ℕ) [NeZero d] [NeZero M]
    (hb : ∀ᶠ T : ℕ in atTop, ∀ m : ℕ,
      (Real.log ((M*T:ℕ):ℝ))^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      (2:ℝ)^(d*m) ≤ ((M*T:ℕ):ℝ)^(2805/10000:ℝ) →
      mass (M*T) (d*m) ≤ (2-δ)*2*((M*T:ℕ):ℝ)*((d*m:ℕ):ℝ)^6) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, admissible N L → 25*L < 7*Nat.log 2 N →
      mass N L ≤ (2-min δ 1 / 2)*2*(N:ℝ)*(L:ℝ)^6 := by
  let ε := min δ 1
  have hε : 0 < ε := lt_min hp zero_lt_one
  have hε2 : 0 ≤ 2-ε := by linarith [show ε ≤ 1 from min_le_right _ _]
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_ge_atTop (M*T₀), eventually_ge_atTop M, eventually_ge_atTop 4,
    eventually_ge_atTop (2^(2000*d)), admissible_eventually (eventually_gt_atTop 0),
    admissible_eventually (small_factors M d hε)]
    with N hTN hMN hN hd hpos hsmall L ha hl
  let T := N/M+1
  let m := L/d+1
  have hT : N ≤ M*T := (Nat.lt_mul_div_succ N (NeZero.pos M)).le
  have hL : L ≤ d*m := (Nat.lt_mul_div_succ L (NeZero.pos d)).le
  have hu : M*T ≤ 2*N := (rounded_le N M).trans (by omega)
  have h₁ := height_lower hN hT hu hL ha
  have h₂ := height_upper hN hT (rounded_le L d) (Nat.le_log_of_pow_le (by decide) hd) hl
  have ht : T₀ ≤ T := Nat.le_of_mul_le_mul_left (hTN.trans hT) (NeZero.pos M)
  have h₃ := hT₀ T ht m h₁ h₂
  have h₄ := rounded_factor (hpos L ha) (ha.2.trans (Nat.log_le_self 2 N)) M
  have h₅ := rounded_factor (hpos L ha) le_rfl d
  calc
    _ ≤ mass (M*T) (d*m) := (mass_mono_left hT L).trans (mass_mono hL _)
    _ ≤ (2-δ)*2*((M*T:ℕ):ℝ)*((d*m:ℕ):ℝ)^6 := h₃
    _ ≤ (2-ε)*2*((M*T:ℕ):ℝ)*((d*m:ℕ):ℝ)^6 := by gcongr; exact min_le_left _ _
    _ ≤ (2-ε)*2*((1+(M:ℝ)/L)*N)*((1+(d:ℝ)/L)*L)^6 := by gcongr
    _ = ((2-ε)*(1+(M:ℝ)/L)*(1+(d:ℝ)/L)^6)*2*(N:ℝ)*(L:ℝ)^6 := by ring
    _ ≤ _ := by gcongr; exact hsmall L ha

end GBLin.Aligned

end

/- Aligned -/
section

/-! Complete reduction to moments at aligned short lengths. -/
namespace GBLin
open Filter

theorem target_of_aligned {δ : ℝ} (hp : 0 < δ) (d M : ℕ) [NeZero d] [NeZero M]
    (hb : ∀ᶠ T : ℕ in atTop, ∀ m : ℕ,
      (Real.log ((M*T:ℕ):ℝ))^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      (2:ℝ)^(d*m) ≤ ((M*T:ℕ):ℝ)^(2805/10000:ℝ) →
      mass (M*T) (d*m) ≤ (2-δ)*2*((M*T:ℕ):ℝ)*((d*m:ℕ):ℝ)^6) : Target := by
  let ε : ℝ := min (min δ 1 / 2) (1/20000)
  have hε : 0 < ε := lt_min (half_pos (lt_min hp zero_lt_one)) (by norm_num)
  have hε₁ : ε ≤ min δ 1 / 2 := min_le_left _ _
  have hε₂ : ε ≤ 1/20000 := min_le_right _ _
  have hε₃ : ε ≤ 1/500 := by linarith
  refine target_of_mass hε (by linarith) ?_
  filter_upwards [Aligned.low_mass hp d M hb, long_mass, LongArc.long_subpower,
    Aligned.admissible_eventually (eventually_gt_atTop 0)]
    with N hlow hlong hmid hpos _ L ha
  rcases lt_or_ge (25*L) (7*Nat.log 2 N) with hlo|hlo
  · exact (hlow L ha hlo).trans (by gcongr)
  rcases le_total (9999*Nat.log 2 N) (10000*L) with hhi|hhi
  · exact (hlong L ha.2 hhi).trans (by gcongr)
  have h := hmid L ⟨hlo,hhi⟩
  calc
    mass N L ≤ energy N L := parseval_bridge N L
    _ = (L:ℝ)^6 * avgEnergy N L := energy_eq_scaled (hpos L ha)
    _ ≤ (L:ℝ)^6 * ((2-1/20000)*(2*(N:ℝ))) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2-1/20000)*2*(N:ℝ)*(L:ℝ)^6 := by ring
    _ ≤ _ := by gcongr

end GBLin

end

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
