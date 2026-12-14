import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Forms
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.QuantCases
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.U3Phase

/-!
# Growth below powers of the logarithm

The two classes track functions and their logarithms respectively. The
logarithmic formulation allows products with a varying number of factors.
-/

namespace BilateralAnchor

open Filter

def Slow (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, |f N| ≤ (Real.log N)^ε

def Mild (f : ℕ → ℝ) : Prop :=
  (∀ᶠ N : ℕ in atTop, 0 < f N) ∧ Slow (fun N => Real.log (f N))

variable {f g : ℕ → ℝ}

private theorem log_nat_top : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem Slow.const (c : ℝ) : Slow (fun _ => c) := by
  intro ε hε
  exact ((tendsto_rpow_atTop hε).comp log_nat_top).eventually_ge_atTop |c|

theorem Slow.mono (hf : Slow f) (h : ∀ᶠ N in atTop, |g N| ≤ |f N|) : Slow g := by
  intro ε hε
  filter_upwards [h, hf ε hε] with N hN hN' using hN.trans hN'

theorem Slow.congr (hf : Slow f) (h : f =ᶠ[atTop] g) : Slow g := by
  apply hf.mono
  filter_upwards [h] with N hN
  rw [hN]

theorem Slow.neg (hf : Slow f) : Slow (fun N => -f N) :=
  hf.mono (Eventually.of_forall fun _ => (abs_neg _).le)

theorem Slow.abs (hf : Slow f) : Slow (fun N => |f N|) :=
  hf.mono (Eventually.of_forall fun _ => (abs_abs _).le)

theorem Slow.add (hf : Slow f) (hg : Slow g) : Slow (fun N => f N + g N) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards [hf _ hhalf, hg _ hhalf, log_nat_top.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop hhalf).comp log_nat_top).eventually_ge_atTop 2] with N h₁ h₂ hN hpow
  change 2 ≤ (Real.log N) ^ (ε / 2) at hpow
  calc
    _ ≤ |f N| + |g N| := abs_add_le _ _
    _ ≤ 2 * (Real.log N) ^ (ε / 2) := by rw [two_mul]; exact add_le_add h₁ h₂
    _ ≤ (Real.log N) ^ (ε / 2) * (Real.log N) ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hN.le _)
    _ = _ := by rw [← Real.rpow_add hN, add_halves]

theorem Slow.sub (hf : Slow f) (hg : Slow g) : Slow (fun N => f N - g N) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Slow.mul (hf : Slow f) (hg : Slow g) : Slow (fun N => f N * g N) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards [hf _ hhalf, hg _ hhalf, log_nat_top.eventually_gt_atTop 0] with N h₁ h₂ hN
  rw [abs_mul]
  calc
    _ ≤ (Real.log N) ^ (ε / 2) * (Real.log N) ^ (ε / 2) :=
      mul_le_mul h₁ h₂ (abs_nonneg _) (Real.rpow_nonneg hN.le _)
    _ = _ := by rw [← Real.rpow_add hN, add_halves]

theorem Slow.pow (hf : Slow f) (k : ℕ) : Slow (fun N => f N ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using Slow.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem Slow.log_log : Slow (fun N => Real.log (Real.log N)) := by
  intro ε hε
  have h := (isLittleO_log_rpow_atTop hε).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [log_nat_top.eventually h, log_nat_top.eventually_ge_atTop 0] with N hN h₀
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg h₀ ε)] using hN

theorem Mild.const {c : ℝ} (hc : 0 < c) : Mild (fun _ => c) :=
  ⟨Eventually.of_forall fun _ => hc, Slow.const (Real.log c)⟩

theorem Mild.congr (hf : Mild f) (h : f =ᶠ[atTop] g) : Mild g := by
  refine ⟨?_, hf.2.congr ?_⟩
  · filter_upwards [h, hf.1] with N he hN using he ▸ hN
  · filter_upwards [h] with N hN using congrArg Real.log hN

theorem Mild.mul (hf : Mild f) (hg : Mild g) : Mild (fun N => f N * g N) := by
  refine ⟨?_, (hf.2.add hg.2).congr ?_⟩
  · filter_upwards [hf.1, hg.1] with N h₁ h₂ using mul_pos h₁ h₂
  · filter_upwards [hf.1, hg.1] with N h₁ h₂ using (Real.log_mul h₁.ne' h₂.ne').symm

theorem Mild.inv (hf : Mild f) : Mild (fun N => (f N)⁻¹) := by
  refine ⟨?_, hf.2.neg.congr ?_⟩
  · filter_upwards [hf.1] with N hN using inv_pos.mpr hN
  · exact Eventually.of_forall fun _ => (Real.log_inv _).symm

theorem Mild.div (hf : Mild f) (hg : Mild g) : Mild (fun N => f N / g N) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem Mild.sqrt (hf : Mild f) : Mild (fun N => Real.sqrt (f N)) := by
  refine ⟨?_, (hf.2.mul (Slow.const (2 : ℝ)⁻¹)).congr ?_⟩
  · filter_upwards [hf.1] with N hN using Real.sqrt_pos.mpr hN
  · filter_upwards [hf.1] with N hN
    simp only [Real.log_sqrt hN.le, div_eq_mul_inv]

theorem Mild.exp (hf : Slow f) : Mild (fun N => Real.exp (f N)) :=
  ⟨Eventually.of_forall fun _ => Real.exp_pos _,
    hf.congr (Eventually.of_forall fun _ => (Real.log_exp _).symm)⟩

theorem Mild.npow (hf : Mild f) {d : ℕ → ℕ} (hd : Slow (fun N => (d N : ℝ))) :
    Mild (fun N => (f N) ^ d N) := by
  refine ⟨?_, (hd.mul hf.2).congr ?_⟩
  · filter_upwards [hf.1] with N hN using pow_pos hN _
  · exact Eventually.of_forall fun _ => (Real.log_pow _ _).symm

theorem Mild.pow (hf : Mild f) (k : ℕ) : Mild (fun N => f N ^ k) :=
  hf.npow (d := fun _ => k) (Slow.const k)

private theorem mild_choice (hf : Mild f) (hg : Mild g) {u : ℕ → ℝ}
    (hu : ∀ N, u N = f N ∨ u N = g N) : Mild u := by
  constructor
  · filter_upwards [hf.1, hg.1] with N h₁ h₂
    rcases hu N with h | h <;> rw [h] <;> assumption
  · intro ε hε
    filter_upwards [hf.2 ε hε, hg.2 ε hε] with N h₁ h₂
    rcases hu N with h | h <;> rw [h] <;> assumption

theorem Mild.min (hf : Mild f) (hg : Mild g) : Mild (fun N => min (f N) (g N)) :=
  mild_choice hf hg fun _ => min_choice _ _

theorem Mild.max (hf : Mild f) (hg : Mild g) : Mild (fun N => max (f N) (g N)) :=
  mild_choice hf hg fun _ => max_choice _ _

theorem Mild.add (hf : Mild f) (hg : Mild g) : Mild (fun N => f N + g N) := by
  have hmax := hf.max hg
  refine ⟨?_, (hmax.2.abs.add (Slow.const |Real.log 2|)).mono ?_⟩
  · filter_upwards [hf.1, hg.1] with N h₁ h₂ using add_pos h₁ h₂
  · filter_upwards [hf.1, hg.1] with N h₁ h₂
    have h₀ : 0 < Max.max (f N) (g N) := lt_of_lt_of_le h₁ (le_max_left _ _)
    have hlo := Real.log_le_log h₀ (max_le (le_add_of_nonneg_right h₂.le)
      (le_add_of_nonneg_left h₁.le))
    have hhi := Real.log_le_log (add_pos h₁ h₂)
      (show f N + g N ≤ 2 * Max.max (f N) (g N) by
        rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
    rw [Real.log_mul (by norm_num) h₀.ne'] at hhi
    have ha : 0 ≤ |Real.log (Max.max (f N) (g N))| + |Real.log 2| := by positivity
    rw [abs_of_nonneg ha, abs_le]
    constructor
    · linarith only [hlo, neg_abs_le (Real.log (Max.max (f N) (g N))), abs_nonneg (Real.log 2)]
    · linarith only [hhi, le_abs_self (Real.log (Max.max (f N) (g N))), le_abs_self (Real.log 2)]

end BilateralAnchor

namespace BilateralAnchor

open Filter

theorem log_height_lower :
    ∀ᶠ N : ℕ in atTop, 0 < (H N : ℝ) ∧ 0 ≤ Real.log N ∧
      Real.log N ≤ 20 * Real.log (H N : ℝ) := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_height, ht.eventually_ge_atTop 20] with N hn hl
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by have := hn.2.1; omega)
  have hh : (1 : ℝ) ≤ H N := by exact_mod_cast hn.2.2
  have hh' := zero_lt_one.trans_le hh
  have hfloor : (N : ℝ) ^ (1 / 10 : ℝ) < (H N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ 2 * (H N : ℝ) := by linarith only [hfloor, hh]
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_rpow hN, Real.log_mul (by norm_num) hh'.ne'] at hlog
  refine ⟨hh', by linarith only [hl], ?_⟩
  linarith only [hl, hlog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem Mild.le_height {f : ℕ → ℝ} (hf : Mild f) :
    ∀ᶠ N : ℕ in atTop, f N ≤ Real.sqrt (H N : ℝ) := by
  have hscaled := (Slow.const 40).mul hf.2
  filter_upwards [log_height_lower, hf.1, hscaled 1 zero_lt_one] with N hh hp hs
  rw [Real.rpow_one] at hs
  apply (Real.log_le_log_iff hp (Real.sqrt_pos.mpr hh.1)).mp
  rw [Real.log_sqrt hh.1.le]
  linarith only [hh.2.2, (le_abs_self _).trans hs]

theorem Mild.exp_saving {f g : ℕ → ℝ} (hf : Mild f) (hg : Mild g) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      f N * Real.exp (-c * (Real.log (H N : ℝ)) ^ (1 / 10 : ℝ)) ≤ g N := by
  let r := (1 / 10 : ℝ)
  have hr : 0 < r := by norm_num [r]
  have hscaled := (Slow.const ((20 : ℝ) ^ r / c)).mul (hf.2.sub hg.2)
  filter_upwards [log_height_lower, hf.1, hg.1, hscaled r hr] with N hh hp hq hs
  have hl : 0 ≤ Real.log (H N : ℝ) := by linarith only [hh.2.1, hh.2.2]
  have hbound : (20 : ℝ) ^ r / c * (Real.log (f N) - Real.log (g N)) ≤
      (20 * Real.log (H N : ℝ)) ^ r :=
    ((le_abs_self _).trans hs).trans (Real.rpow_le_rpow hh.2.1 hh.2.2 hr.le)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 20) hl, div_mul_eq_mul_div, mul_div_assoc] at hbound
  have hdiff := (div_le_iff₀ hc).mp (le_of_mul_le_mul_left hbound (by positivity))
  apply (Real.log_le_log_iff (mul_pos hp (Real.exp_pos _)) hq).mp
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  change Real.log (f N) + -c * Real.log (H N : ℝ) ^ r ≤ Real.log (g N)
  linarith only [hdiff]

end BilateralAnchor

namespace BilateralAnchor
open MrtTt2018 Filter

theorem mild_log : Mild (fun N : ℕ => Real.log N) :=
  ⟨(eventually_gt_atTop 1).mono fun _ hn => Real.log_pos (by exact_mod_cast hn), Slow.log_log⟩

theorem slow_corr : Slow corrCost := by
  have hinner := (Slow.const 1).add ((Slow.const 6).mul Slow.log_log)
  refine ((Slow.const (10 ^ 110)).mul (((Slow.const (10^60)).mul (hinner.pow 5)).pow 10)).congr ?_
  filter_upwards with N
  simp only [corrCost, inverseCost, linearCost, one_div, inv_inv, Real.log_pow, Nat.cast_ofNat]

noncomputable def phaseRank (N : ℕ) := ⌊corrCost N⌋₊
noncomputable def phaseRadius (N : ℕ) := Real.exp (-corrCost N)
noncomputable def phaseKappa (N : ℕ) := 1 / (200 * ((phaseRank N : ℝ) + 1))
noncomputable def phaseEps (N : ℕ) := phaseRadius N / (100 * Real.log N)

theorem mild_radius : Mild phaseRadius := Mild.exp slow_corr.neg

theorem mild_phaseEps : Mild phaseEps :=
  mild_radius.div ((Mild.const (by norm_num : (0 : ℝ) < 100)).mul mild_log)

theorem slow_rank : Slow (fun N => (phaseRank N : ℝ)) := by
  apply slow_corr.mono
  filter_upwards with N
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.floor_mono (le_abs_self (corrCost N)) |>
    Nat.cast_le.mpr).trans (Nat.floor_le (abs_nonneg _))

variable {d : ℕ → ℕ}

theorem Slow.nat_succ (hd : Slow (fun N => (d N : ℝ))) :
    Slow (fun N => ((d N + 1 : ℕ) : ℝ)) := by
  simpa only [Nat.cast_add, Nat.cast_one] using hd.add (Slow.const 1)

theorem Slow.mild_above_one {f : ℕ → ℝ} (hf : Slow f)
    (h : ∀ᶠ N in atTop, 1 ≤ f N) : Mild f := by
  refine ⟨h.mono fun _ hn => zero_lt_one.trans_le hn, hf.mono ?_⟩
  filter_upwards [h] with N hn
  rw [abs_of_nonneg (Real.log_nonneg hn), abs_of_nonneg (zero_le_one.trans hn)]
  linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn)]

theorem mild_rank_add : Mild (fun N => (phaseRank N : ℝ) + 1) :=
  (slow_rank.add (Slow.const 1)).mild_above_one
    (Eventually.of_forall fun _ => le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem mild_kappa : Mild phaseKappa :=
  (Mild.const zero_lt_one).div ((Mild.const (by norm_num : (0 : ℝ) < 200)).mul mild_rank_add)

theorem Slow.lat {d : ℕ → ℕ} (hd : Slow (fun N => (d N : ℝ)))
    (h1 : ∀ N, 1 ≤ d N) : Mild (fun N => latConst (d N)) := by
  have hc : Mild (fun N => (d N : ℝ)) :=
    hd.mild_above_one (Eventually.of_forall fun N => by exact_mod_cast h1 N)
  have hf : Mild (fun N => ((d N).factorial : ℝ)) := by
    refine ⟨Eventually.of_forall fun N => Nat.cast_pos.mpr (Nat.factorial_pos _),
      (hc.npow hd).2.mono ?_⟩
    filter_upwards with N
    have hp : (1 : ℝ) ≤ ((d N).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [abs_of_nonneg (Real.log_nonneg hp)]
    exact (Real.log_le_log (zero_lt_one.trans_le hp)
      (by exact_mod_cast Nat.factorial_le_pow (d N) : ((d N).factorial : ℝ) ≤ (d N : ℝ) ^ d N)).trans
      (le_abs_self _)
  have he : Slow (fun N => ((d N * (d N - 1) / 2 : ℕ) : ℝ)) := by
    refine (hd.mul hd).mono (Eventually.of_forall fun N => ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d N : ℝ) * d N)]
    exact_mod_cast (Nat.div_le_self (d N * (d N - 1)) 2).trans
      (Nat.mul_le_mul_left (d N) (Nat.sub_le _ _))
  exact (hc.sqrt.mul hf).mul ((Mild.const (by norm_num : (0 : ℝ) < 2)).npow he)

theorem Slow.pipe (hd : Slow (fun N => (d N : ℝ))) :
    Slow (fun N => (pipeExpC (d N) : ℝ)) := by
  have h := (((Slow.const 8).mul hd.nat_succ).add
    ((Slow.const 6).mul (hd.nat_succ.pow 3))).add (Slow.const 1)
  simpa only [pipeExpC, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h

end BilateralAnchor

namespace BilateralAnchor

open Filter

theorem phase_error :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, P ≤ 20 * H N →
      2 * Real.sqrt (2 * (H N : ℝ)) * Real.log (2 * (H N : ℝ)) +
        4 * Real.log P * ((H N : ℝ) * phaseEps N) < (H N : ℝ) * Real.exp (-corrCost N) := by
  have hscale := (((Mild.const (by norm_num : (0 : ℝ) < 100)).mul mild_log).div
    mild_radius).le_height
  filter_upwards [eventually_height, mild_log.1, mild_radius.1, hscale] with N hn hl hr hs
  obtain ⟨hsize, _, hh⟩ := hn
  have hH : 0 < (H N : ℝ) := Nat.cast_pos.mpr hh
  have hlog : Real.log (2 * (H N : ℝ)) ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * H N ≤ N))
  have hsqrt : Real.sqrt (2 * (H N : ℝ)) ≤ 2 * Real.sqrt (H N : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) (Real.sqrt_nonneg _)
  have hsmall := (div_le_iff₀ hr).mp hs
  have hfirst : 2 * Real.sqrt (2 * (H N : ℝ)) * Real.log (2 * (H N : ℝ)) ≤
      (H N : ℝ) * phaseRadius N / 25 := by
    calc
      _ ≤ 2 * (2 * Real.sqrt (H N : ℝ)) * Real.log N :=
        (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hl.le)
      _ = Real.sqrt (H N : ℝ) * (100 * Real.log N) / 25 := by ring
      _ ≤ Real.sqrt (H N : ℝ) * (Real.sqrt (H N : ℝ) * phaseRadius N) / 25 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)) (by norm_num)
      _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt hH.le]
  intro P hp
  have hlogP : Real.log P ≤ Real.log N := by
    by_cases hz : P = 0
    · simpa only [hz, Nat.cast_zero, Real.log_zero] using hl.le
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
      (by exact_mod_cast (by omega : P ≤ N))
  have hsecond : 4 * Real.log P * ((H N : ℝ) * phaseEps N) ≤ (H N : ℝ) * phaseRadius N / 25 := by
    unfold phaseEps
    calc
      _ ≤ 4 * Real.log N * ((H N : ℝ) * (phaseRadius N / (100 * Real.log N))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogP (by norm_num)) (by positivity)
      _ = _ := by field_simp [hl.ne']; norm_num
  change _ < (H N : ℝ) * phaseRadius N
  linarith only [hfirst, hsecond, mul_pos hH hr]

end BilateralAnchor

namespace BilateralAnchor
open Filter MrtTt2018

set_option maxHeartbeats 1200000 in
theorem phase_scales (X₀ : ℕ) (_hX : 4 ≤ X₀) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ L : ℝ, Real.log N ≤ L ∧
      scaleReady 2 10 X₀ (H N) (phaseRank N) c C (phaseRadius N) (phaseKappa N) (phaseEps N) L := by
  have mc (x : ℝ) (hx : 0 < x) := Mild.const hx
  have m1 := mc 1 zero_lt_one
  have m2 := mc 2 (by norm_num)
  have m3 := mc 3 (by norm_num)
  have m4 := mc 4 (by norm_num)
  have m8 := mc 8 (by norm_num)
  have m10 := mc 10 (by norm_num)
  have m16 := mc 16 (by norm_num)
  have ms := slow_rank.nat_succ
  have md := ms.mild_above_one (Eventually.of_forall fun N => by
    exact_mod_cast (show 1 ≤ phaseRank N + 1 by omega))
  let m := fun N => (3 / phaseKappa N) ^ phaseRank N
  have hm : Mild m := (m3.div mild_kappa).npow slow_rank
  let e := fun N => 3 * phaseEps N
  have he : Mild e := m3.mul mild_phaseEps
  let a := fun N => min (phaseEps N / (32 * 2 * Real.exp 8)) (phaseEps N / (32 * 512))
  have ha : Mild a := (mild_phaseEps.div (mc _ (by positivity))).min
    (mild_phaseEps.div (mc _ (by positivity)))
  let b := fun N => min 1 (a N / (144 * 2))
  have hb : Mild b := m1.min (ha.div (mc _ (by norm_num)))
  let r := fun N => (b N / 8) ^ 16 / (729 * (8 * m N) ^ 16 * 64)
  have hr : Mild r := ((hb.div m8).pow 16).div
    (((mc 729 (by norm_num)).mul ((m8.mul hm).pow 16)).mul (mc 64 (by norm_num)))
  let q := fun N => max (2 : ℝ) X₀ * (256 * 10000000000000000 / (r N ^ 12 * b N))
  have hq : Mild q := (mc _ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    (le_max_left _ _))).mul ((mc (256 * 10000000000000000) (by norm_num)).div ((hr.pow 12).mul hb))
  let A := fun N =>
    max (max (max 10000000000 (phaseRadius N)⁻¹)
      (max (((phaseRank N + 1 : ℕ) : ℝ) * latConst (phaseRank N + 1)) (m N)))
      (max (max ((3 + 8 * Real.exp 8) / e N) (max (r N)⁻¹ (b N)⁻¹))
        (max (max (max 1 (576 * 10 * 2 / a N)) ((16 : ℝ) ^ (phaseRank N + 1) * 2 ^ 2 * 1024 * 16))
          (max (50000 * max (m N) 10 / a N) ((4 : ℝ) ^ (phaseRank N + 1)))))
  have hlat := ms.lat (fun N => by omega)
  have hA : Mild A :=
    (((mc 10000000000 (by norm_num)).max mild_radius.inv).max ((md.mul hlat).max hm)).max
      ((((mc (3 + 8 * Real.exp 8) (by positivity)).div he).max (hr.inv.max hb.inv)).max
        (((m1.max ((mc (576 * 10 * 2) (by norm_num)).div ha)).max
          ((((m16.npow ms).mul (m2.pow 2)).mul (mc 1024 (by norm_num))).mul m16)).max
            ((((mc 50000 (by norm_num)).mul (hm.max m10)).div ha).max (m4.npow ms))))
  let B := fun N => ((((A N ^ 4) ^ 10) ^ 20) ^ pipeExpC (phaseRank N)) *
    max (2 * 2 * C) (Real.log 2 + 8 * Real.exp 8 + 1)
  have hB : Mild B := ((((hA.pow 4).pow 10).pow 20).npow slow_rank.pipe).mul
    (mc _ (lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * 2 * C) (le_max_left _ _)))
  let D := fun N => 8 * (4 : ℝ) ^ (phaseRank N + 1) * 2 *
    (2 * ((A N ^ 4) ^ 10)) ^ (phaseRank N + 1)
  have hD : Mild D :=
    ((m8.mul (m4.npow ms)).mul m2).mul ((m2.mul ((hA.pow 4).pow 10)).npow ms)
  let F := fun N => max (128 * 2 * Real.exp 8 / phaseEps N + 1) (64 / phaseEps N + 1)
  have hF : Mild F := (((mc (128 * 2 * Real.exp 8) (by positivity)).div mild_phaseEps).add m1).max
    (((mc 64 (by norm_num)).div mild_phaseEps).add m1)
  let V := fun N => max (max 16 (Real.log 4 + Real.log 80 + 2))
    (max (max (8 * 2 * q N + 16 * 2 + 1) (1 + Real.sqrt (300000 * 2 / phaseEps N)))
      (max (128 * 2 ^ 2 * 36 / a N + 1) 1))
  have hV : Mild V :=
    (mc _ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_left _ _))).max
      ((((((m8.mul m2).mul hq).add (m16.mul m2)).add m1).max
        (m1.add (((mc (300000 * 2) (by norm_num)).div mild_phaseEps).sqrt))).max
          ((((mc (128 * 2 ^ 2 * 36) (by norm_num)).div ha).add m1).max m1))
  let L := fun N => V N + Real.log N
  have hL : Mild L := hV.add mild_log
  let i := fun N => 1600000 * pipeExpC (phaseRank N) + 3
  let j := fun N => 80000 * (phaseRank N + 1)
  have hi : Slow (fun N => (i N : ℝ)) := by
    simpa only [i, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (((Slow.const 1600000).mul slow_rank.pipe).add (Slow.const 3))
  have hj : Slow (fun N => (j N : ℝ)) := by
    simpa only [j, Nat.cast_mul, Nat.cast_ofNat] using (Slow.const 80000).mul ms
  have hfirst := hB.mul (hL.npow hi)
  have hs := hfirst.exp_saving ((he.div m16).min m1) hc
  filter_upwards [hV.1, mild_log.1, (m16.div he).le_height, hs, hfirst.le_height,
    (hD.mul (hL.npow hj)).le_height, (hF.mul (hL.pow 6006)).le_height]
    with N hv hl hsq he₁ he₂ hd₁ hf
  refine ⟨L N, le_add_of_nonneg_left hv.le, ?_⟩
  have hv' : V N ≤ L N := le_add_of_nonneg_right hl.le
  simp only [scaleReady, show (2 * 2 : ℕ) = 4 by decide, show (8 * 10 : ℕ) = 80 by decide, Nat.cast_ofNat]
  exact ⟨hv', hsq, ⟨he₁, he₂⟩, hd₁, hf⟩

end BilateralAnchor
