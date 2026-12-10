import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace BakerHarmanPintzShortWindow

open Finset Filter
open scoped Topology

namespace ShortPrimeInterval

theorem theta_interval (y x : ℝ) (hyx : y ≤ x) :
    Chebyshev.theta x - Chebyshev.theta y =
      ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
  let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
  have expand (z : ℝ) : Chebyshev.theta z = ∑ p ∈ Ioc 0 ⌊z⌋₊, w p := by
    simp [Chebyshev.theta, w, sum_filter]
  have split := Finset.sum_union (f := w)
    (Finset.Ioc_disjoint_Ioc_of_le
      (a := 0) (b := ⌊y⌋₊) (c := ⌊y⌋₊) (d := ⌊x⌋₊) le_rfl)
  rw [Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hyx)] at split
  rw [expand, expand, split, sum_filter]
  dsimp [w]
  abel

theorem interval_count_of_theta_errors
    (x y Ex Ey : ℝ) (hx : 1 < x) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hex : |Chebyshev.theta x - x| ≤ Ex)
    (hey : |Chebyshev.theta y - y| ≤ Ey)
    (he : Ex + Ey ≤ (x-y)/2) :
    (x-y)/(2*Real.log x) ≤
      (((Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ))).card : ℝ) := by
  classical
  let S := (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime
  let T := (Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ))
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hmass : (x-y)/2 ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [← theta_interval y x hyx]
    have hlo := (abs_le.mp hex).1
    have hhi := (abs_le.mp hey).2
    linarith
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨hi,hprime⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,hhi⟩,hprime,?_⟩
    exact (Nat.floor_lt hy).mp hlo |>.le
  have hweight : (∑ p ∈ S, Real.log (p : ℝ)) ≤ (S.card : ℝ)*Real.log x := by
    calc
      _ ≤ ∑ _p ∈ S, Real.log x := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hi,hprime⟩ := mem_filter.mp hp
        have hpx : (p : ℝ) ≤ x :=
          (show (p : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast (mem_Ioc.mp hi).2).trans (Nat.floor_le (by linarith))
        exact Real.log_le_log (by exact_mod_cast hprime.pos) hpx
      _ = _ := by simp
  have hcard : (S.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card hsub
  have hm : (x-y)/2 ≤ (T.card : ℝ)*Real.log x :=
    hmass.trans (hweight.trans (mul_le_mul_of_nonneg_right hcard hlog.le))
  change (x-y)/(2*Real.log x) ≤ (T.card : ℝ)
  apply (div_le_iff₀ (mul_pos (by norm_num) hlog)).mpr
  linarith

theorem sqrt_log_sq_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      Real.sqrt x * (Real.log x)^2 ≤ c * x^((21:ℝ)/40) := by
  have hl := (isLittleO_log_rpow_rpow_atTop (2:ℝ)
    (s := (1:ℝ)/40) (by norm_num)).bound hc
  filter_upwards [hl, eventually_gt_atTop (0:ℝ)] with x hx hx0
  have hb : (Real.log x)^2 ≤ c * x^((1:ℝ)/40) := by
    simpa only [Real.rpow_two, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.log x)), abs_of_nonneg (Real.rpow_nonneg hx0.le ((1:ℝ)/40))] using hx
  have hm := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg x)
  have heq : Real.sqrt x * x^((1:ℝ)/40) = x^((21:ℝ)/40) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    norm_num
  nlinarith


theorem quarter_window_count (C T : ℝ) (hC : 0 ≤ C)
    (hθ : ∀ t : ℝ, T ≤ t →
      |Chebyshev.theta t-t| ≤ C * (Real.sqrt t * (Real.log t)^2)) :
    ∀ᶠ x : ℝ in atTop,
      x^((21:ℝ)/40)/(8*Real.log x) ≤
        (((Icc 1 ⌊x⌋₊).filter (fun p : ℕ =>
          p.Prime ∧ x-x^((21:ℝ)/40)/4 ≤ (p:ℝ))).card : ℝ) := by
  have hCp : 0 < C+1 := by linarith
  have hs := sqrt_log_sq_small (1/(16*(C+1))) (by positivity)
  filter_upwards [hs, eventually_ge_atTop (max 4 (2 * max T 1))] with x hs hx
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hxT : 2 * max T 1 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  let w : ℝ := x^((21:ℝ)/40)
  let y : ℝ := x-w/4
  have hw0 : 0 ≤ w := Real.rpow_nonneg hx0.le _
  have hwx : w ≤ x := by
    calc
      w ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one _
  have hyhalf : x/2 ≤ y := by dsimp [y]; linarith
  have hy1 : 1 ≤ y := by linarith
  have hyT : T ≤ y := by have := le_max_left T 1; linarith
  have hyx : y ≤ x := by dsimp [y]; linarith
  have hxT' : T ≤ x := hyT.trans hyx
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hlogxy : Real.log y ≤ Real.log x :=
    Real.log_le_log (by linarith) hyx
  have hmon : Real.sqrt y * (Real.log y)^2 ≤ Real.sqrt x * (Real.log x)^2 := by
    gcongr
  have hsmall : C*(Real.sqrt x*(Real.log x)^2) ≤ w/16 := by
    have hs' : Real.sqrt x*(Real.log x)^2 ≤ (1/(16*(C+1)))*w := hs
    have hmul := mul_le_mul_of_nonneg_left hs' hC
    have hrat : C*(1/(16*(C+1))) ≤ 1/16 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr
      field_simp
      nlinarith
    have hw := mul_le_mul_of_nonneg_right hrat hw0
    nlinarith
  have hboundx := hθ x hxT'
  have hboundy := (hθ y hyT).trans (mul_le_mul_of_nonneg_left hmon hC)
  have hcount := interval_count_of_theta_errors x y
    (C*(Real.sqrt x*(Real.log x)^2)) (C*(Real.sqrt x*(Real.log x)^2))
    (by linarith) (by linarith) hyx hboundx hboundy
    (by dsimp [y]; linarith)
  have heq : (x-y)/(2*Real.log x) = w/(8*Real.log x) := by
    dsimp [y]
    ring
  rw [heq] at hcount
  exact hcount

end ShortPrimeInterval

open Filter
open scoped Topology

theorem bhp_gap_of_short_exists
    (hshort : ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, q.Prime ∧
      x - x ^ ((21 : ℝ) / 40) / 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ x) :
    ∃ P₀ : ℕ, 2 ≤ P₀ ∧ ∀ p : ℕ, P₀ ≤ p → p.Prime →
      ∃ q ∈ Finset.Icc (p + 1) (2 * p),
        q.Prime ∧ (((q - p : ℕ) : ℝ) ≤ (p : ℝ) ^ ((21 : ℝ) / 40)) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hshort
  obtain ⟨P₀, hP₀⟩ := exists_nat_ge (max 2 X₀)
  have hP2 : 2 ≤ P₀ := by exact_mod_cast (le_max_left 2 X₀).trans hP₀
  refine ⟨P₀, hP2, ?_⟩
  intro p hp _
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP2.trans hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hpX : X₀ ≤ (p : ℝ) :=
    (le_max_right 2 X₀).trans (hP₀.trans (by exact_mod_cast hp))
  have htpos : 0 < (p : ℝ) ^ ((21 : ℝ) / 40) := Real.rpow_pos_of_pos hp0 _
  have htbound : (p : ℝ) ^ ((21 : ℝ) / 40) ≤ p := by
    calc (p : ℝ) ^ ((21 : ℝ) / 40) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = p := Real.rpow_one _
  let x : ℝ := p + (p : ℝ) ^ ((21 : ℝ) / 40)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxp : x ≤ 2 * (p : ℝ) := by dsimp [x]; linarith
  have hxpow : x ^ ((21 : ℝ) / 40) ≤ 2 * (p : ℝ) ^ ((21 : ℝ) / 40) := by
    calc x ^ ((21 : ℝ) / 40) ≤ (2 * (p : ℝ)) ^ ((21 : ℝ) / 40) :=
          Real.rpow_le_rpow hx0 hxp (by norm_num)
      _ = (2 : ℝ) ^ ((21 : ℝ) / 40) * (p : ℝ) ^ ((21 : ℝ) / 40) :=
          Real.mul_rpow (by norm_num) hp0.le
      _ ≤ 2 * (p : ℝ) ^ ((21 : ℝ) / 40) := by
          apply mul_le_mul_of_nonneg_right _ htpos.le
          calc (2 : ℝ) ^ ((21 : ℝ) / 40) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one _
  obtain ⟨q, hqprime, hql, hqu⟩ := hX₀ x (by dsimp [x]; linarith)
  have hpq : p < q := by
    have : (p : ℝ) < q := by dsimp [x] at hql hxpow; linarith
    exact_mod_cast this
  refine ⟨q, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hqprime, ?_⟩
  · exact_mod_cast hqu.trans hxp
  · rw [Nat.cast_sub hpq.le]
    dsimp [x] at hqu
    linarith

theorem bhp_from_narrow_count
    (hcount : ∀ᶠ x : ℝ in atTop,
      (x ^ ((21 : ℝ) / 40) / 8) / Real.log x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ x - x ^ ((21 : ℝ) / 40) / 4 ≤ (p : ℝ))).card : ℝ)) :
    (∃ c x₀ : ℝ, 0 < c ∧ 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      c * x ^ ((21 : ℝ) / 40) / Real.log x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ x - x ^ ((21 : ℝ) / 40) ≤ (p : ℝ))).card : ℝ)) ∧
    (∃ P₀ : ℕ, 2 ≤ P₀ ∧ ∀ p : ℕ, P₀ ≤ p → p.Prime →
      ∃ q ∈ Finset.Icc (p + 1) (2 * p),
        q.Prime ∧ (((q - p : ℕ) : ℝ) ≤ (p : ℝ) ^ ((21 : ℝ) / 40))) := by
  classical
  have hlarge : ∀ᶠ x : ℝ in atTop, 3 ≤ x := eventually_ge_atTop 3
  constructor
  · obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hcount.and hlarge)
    refine ⟨1 / 8, max 3 X₀, by norm_num, le_max_left _ _, ?_⟩
    intro x hx
    obtain ⟨hcnt, hx3⟩ := hX₀ x ((le_max_right _ _).trans hx)
    have hx0 : 0 ≤ x := by linarith
    have hpow : 0 ≤ x ^ ((21 : ℝ) / 40) := Real.rpow_nonneg hx0 _
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ x - x ^ ((21 : ℝ) / 40) / 4 ≤ (p : ℝ)) ⊆
        (Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ x - x ^ ((21 : ℝ) / 40) ≤ (p : ℝ)) := by
      intro p hp
      obtain ⟨hpI, hpprime, hpl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpI, hpprime, by linarith⟩
    have hcard := Finset.card_le_card hsub
    have hcardR :
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ x - x ^ ((21 : ℝ) / 40) / 4 ≤ (p : ℝ))).card : ℝ) ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ x - x ^ ((21 : ℝ) / 40) ≤ (p : ℝ))).card : ℝ) := by
      exact_mod_cast hcard
    have heq : (1 / 8 : ℝ) * x ^ ((21 : ℝ) / 40) = x ^ ((21 : ℝ) / 40) / 8 := by ring
    rw [heq]
    exact hcnt.trans hcardR
  · apply bhp_gap_of_short_exists
    filter_upwards [hcount, hlarge] with x hcnt hx3
    have hx0 : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hleft : 0 < (x ^ ((21 : ℝ) / 40) / 8) / Real.log x := by positivity
    have hcard : 0 < ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ x - x ^ ((21 : ℝ) / 40) / 4 ≤ (p : ℝ))).card := by
      exact_mod_cast hleft.trans_le hcnt
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hcard
    obtain ⟨hqI, hprime, hl⟩ := Finset.mem_filter.mp hq
    refine ⟨q, hprime, hl, ?_⟩
    have hqfloor : (q : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hqI).2
    exact hqfloor.trans (Nat.floor_le hx0.le)

theorem fromTheta
    (htail : ∀ t : ℝ, (2 : ℝ)^24 ≤ t →
      |Chebyshev.theta t - t| ≤ Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi)) : (letI := Classical.propDecidable;
(∃ (c_bhp x₀ : ℝ), 0 < c_bhp ∧ 3 ≤ x₀ ∧
  ∀ (x : ℝ), x₀ ≤ x →
    c_bhp * (x ^ ((21 : ℝ) / 40)) / Real.log x ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ x - (x ^ ((21 : ℝ) / 40)) ≤ (p : ℝ))).card : ℝ)) ∧
(∃ P₀ : ℕ, 2 ≤ P₀ ∧
  ∀ p : ℕ, P₀ ≤ p → p.Prime →
    ∃ q ∈ Finset.Icc (p + 1) (2 * p),
      q.Prime ∧ (((q - p : ℕ) : ℝ) ≤ ((p : ℝ) ^ ((21 : ℝ) / 40))))) := by
  classical
  have hC : 0 ≤ (8 * Real.pi)⁻¹ := by positivity
  have hcount := ShortPrimeInterval.quarter_window_count (8 * Real.pi)⁻¹ ((2 : ℝ)^24) hC
    (fun t ht => (htail t ht).trans_eq (by ring))
  have hnormalized : ∀ᶠ x : ℝ in atTop,
      (x ^ ((21 : ℝ) / 40) / 8) / Real.log x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ x - x ^ ((21 : ℝ) / 40) / 4 ≤ (p : ℝ))).card : ℝ) := by
    filter_upwards [hcount] with x hx
    convert hx using 1
    ring
  obtain ⟨⟨c, X, hc, hX, hfirst⟩, ⟨P, hP, hgap⟩⟩ := bhp_from_narrow_count hnormalized
  constructor
  · refine ⟨c, X, hc, hX, ?_⟩
    intro x hx
    convert hfirst x hx using 1
    congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
  · refine ⟨P, hP, ?_⟩
    intro p hp hprime
    obtain ⟨q, hqI, hqprime, hqbound⟩ := hgap p hp hprime
    refine ⟨q, ?_, hqprime, ?_⟩
    · simpa only [Finset.mem_Icc] using hqI
    · exact hqbound

end BakerHarmanPintzShortWindow
