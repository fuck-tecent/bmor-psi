import Mathlib
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.SingularWheel
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.IntervalSieve
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.WheelFourthMoment

namespace KcDev.Main

open scoped BigOperators
open Finset Filter KcDev.SingularWheel KcDev.IntervalSieve KcDev.WheelFourthMoment
open Classical

noncomputable section

def AProp (θ : ℝ) : Prop :=
  ∀ (q : ℕ), 1 ≤ q → Squarefree q → ∀ (b : ℤ), Nat.Coprime b.natAbs q →
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, 0 < y → y ≤ x ^ θ →
      |(∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y))).filter
          (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) - y / (Nat.totient q : ℝ)| ≤ ε * x ^ θ

def TSset (h lo hi : ℝ) (lc rc : Bool) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
    ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
     (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))

def BProp (θ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → let h := M ^ θ;
    (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter
      (fun n : ℕ => Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool),
        0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
        |(∑ t ∈ TSset h lo hi lc rc, w t * w (n - t)) - (hi - lo) * S n| > η * h)).card : ℝ) ≤ η * h

/-! ### Reduction of real/Bool intervals TSset to integer Ioc -/

theorem TSset_eq_Ioc {h lo hi : ℝ} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ h)
    (lc rc : Bool) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ Nat.floor h ∧ TSset h lo hi lc rc = Finset.Ioc a b ∧
      |((b : ℝ) - (a : ℝ)) - (hi - lo)| ≤ 2 := by
  let a0 : ℕ := if lc = true then max 1 (Nat.ceil lo) - 1 else Nat.floor lo
  let b0 : ℕ := if rc = true then Nat.floor hi else if 0 < hi then Nat.ceil hi - 1 else 0
  have ha0_bounds : lo - 1 ≤ (a0 : ℝ) ∧ (a0 : ℝ) ≤ lo := by
    dsimp [a0]
    cases lc
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨by linarith [Nat.lt_floor_add_one lo], Nat.floor_le hlo⟩
    · simp only [ite_true]
      by_cases h1 : Nat.ceil lo ≤ 1
      · have hmax : max 1 (Nat.ceil lo) = 1 := max_eq_left h1
        have hlo1 : lo ≤ 1 := (Nat.le_ceil lo).trans (by exact_mod_cast h1)
        rw [hmax]; norm_num; constructor <;> linarith
      · have hmax : max 1 (Nat.ceil lo) = Nat.ceil lo := max_eq_right (by omega)
        have hge : 1 ≤ Nat.ceil lo := by omega
        rw [hmax, Nat.cast_sub hge, Nat.cast_one]
        exact ⟨by linarith [Nat.le_ceil lo], by linarith [Nat.ceil_lt_add_one hlo]⟩
  have hb0_bounds : hi - 1 ≤ (b0 : ℝ) ∧ (b0 : ℝ) ≤ hi := by
    dsimp [b0]
    cases rc
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hpos : 0 < hi
      · rw [ite_eq_left hpos]
        have hge : 1 ≤ Nat.ceil hi := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        rw [Nat.cast_sub hge, Nat.cast_one]
        exact ⟨by linarith [Nat.le_ceil hi], by linarith [Nat.ceil_lt_add_one (hlo.trans hlohi)]⟩
      · rw [ite_eq_right hpos]
        have h0 : hi = 0 := le_antisymm (not_lt.mp hpos) (hlo.trans hlohi)
        subst h0; norm_num
    · simp only [ite_true]
      exact ⟨by linarith [Nat.lt_floor_add_one hi], Nat.floor_le (hlo.trans hlohi)⟩
  have ha0_le_h : a0 ≤ Nat.floor h := Nat.le_floor (ha0_bounds.2.trans (hlohi.trans hhi))
  have hb0_le_h : b0 ≤ Nat.floor h := Nat.le_floor (hb0_bounds.2.trans hhi)
  have hTS_eq : TSset h lo hi lc rc = Finset.Ioc a0 b0 := by
    ext t
    simp only [TSset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    have hlow : (1 ≤ t ∧ (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ))) ↔ a0 < t := by
      dsimp [a0]
      cases lc
      · simp only [Bool.false_eq_true, ite_false]
        constructor
        · rintro ⟨_, hlt⟩
          exact (Nat.floor_lt hlo).mpr hlt
        · intro hlt
          exact ⟨by omega, (Nat.floor_lt hlo).mp hlt⟩
      · simp only [ite_true]
        rw [← Nat.ceil_le]
        have h1 : 1 ≤ max 1 (Nat.ceil lo) := le_max_left _ _
        omega
    have hhigh : 1 ≤ t → (t ≤ Nat.floor h ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi) ↔ t ≤ b0) := by
      intro ht1
      dsimp [b0]
      cases rc
      · simp only [Bool.false_eq_true, ite_false]
        by_cases hpos : 0 < hi
        · rw [ite_eq_left hpos]
          have hge : 1 ≤ Nat.ceil hi := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
          have hlt_iff : (t : ℝ) < hi ↔ t < Nat.ceil hi := by
            rw [← not_le, ← not_le, Nat.ceil_le]
          rw [hlt_iff]
          constructor
          · rintro ⟨_, hlt⟩; omega
          · intro hle
            have hlt : t < Nat.ceil hi := by omega
            have hle_fl : t ≤ Nat.floor h := hle.trans (by
              have hb0_eq : b0 = Nat.ceil hi - 1 := by dsimp [b0]; simp [hpos]
              exact hb0_eq ▸ hb0_le_h)
            exact ⟨hle_fl, hlt⟩
        · rw [ite_eq_right hpos]
          have h0 : hi = 0 := le_antisymm (not_lt.mp hpos) (hlo.trans hlohi)
          subst h0
          constructor
          · rintro ⟨_, hlt⟩
            have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
            linarith
          · intro hle; omega
      · simp only [ite_true]
        have hfl_le : Nat.floor hi ≤ Nat.floor h := Nat.floor_mono hhi
        constructor
        · rintro ⟨_, hle⟩; exact Nat.le_floor hle
        · intro hle
          exact ⟨hle.trans hfl_le, (show (t : ℝ) ≤ (Nat.floor hi : ℝ) by exact_mod_cast hle).trans
            (Nat.floor_le (hlo.trans hlohi))⟩
    constructor
    · rintro ⟨⟨ht1, hth⟩, h1, h2⟩
      exact ⟨hlow.mp ⟨ht1, h1⟩, (hhigh ht1).mp ⟨hth, h2⟩⟩
    · rintro ⟨h1, h2⟩
      have ht1 : 1 ≤ t := by omega
      have hlow' := hlow.mpr h1
      have hhigh' := (hhigh ht1).mpr h2
      exact ⟨⟨ht1, hhigh'.1⟩, hlow'.2, hhigh'.2⟩
  refine ⟨a0, max a0 b0, le_max_left _ _, max_le ha0_le_h hb0_le_h, ?_, ?_⟩
  · rw [hTS_eq]
    by_cases hle : a0 ≤ b0
    · rw [max_eq_right hle]
    · rw [max_eq_left (le_of_not_ge hle), Finset.Ioc_eq_empty (by omega), Finset.Ioc_eq_empty (by omega)]
  · by_cases hle : a0 ≤ b0
    · rw [max_eq_right hle, abs_le]
      constructor <;> linarith
    · rw [max_eq_left (le_of_not_ge hle), sub_self, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      have hba : (b0 : ℝ) < (a0 : ℝ) := by exact_mod_cast (lt_of_not_ge hle)
      linarith

/-! ### Representation (169) and residue-class bridge -/

theorem dvd_sub_iff_zmod_eq (q : ℕ) (m : ℕ) (b : ℤ) :
    (q : ℤ) ∣ (m : ℤ) - b ↔ (m : ZMod q) = (b : ZMod q) := by
  have h := ZMod.intCast_eq_intCast_iff_dvd_sub b (m : ℤ) q
  rw [Int.cast_natCast] at h
  exact h.symm.trans eq_comm

theorem isUnit_intCast_zmod_iff {q : ℕ} [NeZero q] (b : ℤ) :
    IsUnit (b : ZMod q) ↔ Nat.Coprime b.natAbs q := by
  by_cases hb : 0 ≤ b
  · have hcast : (b : ZMod q) = (b.natAbs : ZMod q) := by
      have : (b.natAbs : ℤ) = b := by rw [Int.natCast_natAbs, abs_of_nonneg hb]
      nth_rw 1 [← this]
      rw [Int.cast_natCast]
    rw [hcast]
    exact ZMod.isUnit_iff_coprime b.natAbs q
  · push Not at hb
    have hcast : (b : ZMod q) = -((b.natAbs : ZMod q)) := by
      have : -((b.natAbs : ℤ)) = b := by rw [Int.natCast_natAbs, abs_of_neg hb, neg_neg]
      nth_rw 1 [← this]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hcast, IsUnit.neg_iff]
    exact ZMod.isUnit_iff_coprime b.natAbs q

def TV (q A B : ℕ) (c : ZMod q) : ℝ :=
  ∑ m ∈ (Finset.Icc A B).filter (fun m : ℕ => (m : ZMod q) = c), w m

theorem PVminus_eq_sum_TV {z n a b : ℕ} (hab : a < b) (hnb : V z < n - b) (hbn : b ≤ n) :
    let : NeZero (V z) := ⟨V_ne_zero z⟩
    PVminus z n a b = ((V z : ℝ) / ((V z).totient : ℝ)) *
      ∑ c ∈ goldbachUnitSet (V z) n, TV (V z) (n - b) (n - a - 1) c := by
  let : NeZero (V z) := ⟨V_ne_zero z⟩
  let J := Finset.Icc (n - b) (n - a - 1)
  have hPV_J : PVminus z n a b = ∑ m ∈ J, betaV z (n - m) * w m := by
    unfold PVminus
    refine Finset.sum_bij (fun t _ => n - t) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨hta, htb⟩ := Finset.mem_Ioc.mp ht
      dsimp [J]; rw [Finset.mem_Icc]; omega
    · intro t1 ht1 t2 ht2 h
      have h1 : t1 ≤ n := (Finset.mem_Ioc.mp ht1).2.trans hbn
      have h2 : t2 ≤ n := (Finset.mem_Ioc.mp ht2).2.trans hbn
      omega
    · intro m hm
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
      refine ⟨n - m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      have htn : t ≤ n := (Finset.mem_Ioc.mp ht).2.trans hbn
      rw [Nat.sub_sub_self htn]
  rw [hPV_J]
  have hrew : ∑ m ∈ J, betaV z (n - m) * w m =
      ((V z : ℝ) / ((V z).totient : ℝ)) *
        ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod (V z)) ∈ goldbachUnitSet (V z) n), w m := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    have hmn : m ≤ n := by omega
    by_cases hpr : Nat.Prime m
    · have hmV : V z < m := lt_of_lt_of_le hnb hlo
      have hcopm : Nat.Coprime m (V z) := by
        apply (hpr.coprime_iff_not_dvd).mpr
        intro hdvd
        have hle := Nat.le_of_dvd (V_pos z) hdvd
        omega
      have hum : IsUnit (m : ZMod (V z)) := (ZMod.isUnit_iff_coprime m (V z)).mpr hcopm
      have hcop_iff : Nat.Coprime (n - m) (V z) ↔ (m : ZMod (V z)) ∈ goldbachUnitSet (V z) n := by
        rw [mem_goldbachUnitSet, ← ZMod.isUnit_iff_coprime, Nat.cast_sub hmn]
        exact ⟨fun h => ⟨hum, h⟩, fun h => h.2⟩
      unfold betaV
      by_cases h1 : Nat.Coprime (n - m) (V z)
      · rw [ite_eq_left h1, ite_eq_left (hcop_iff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hcop_iff.mpr h)), zero_mul]
    · simp [w, hpr]
  rw [hrew]
  congr 1
  symm
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := J.filter (fun m : ℕ => (m : ZMod (V z)) ∈ goldbachUnitSet (V z) n))
    (t := goldbachUnitSet (V z) n)
    (g := fun m : ℕ => (m : ZMod (V z)))
    (fun m hm => (Finset.mem_filter.mp hm).2)
    w
  rw [← hpart]
  refine Finset.sum_congr rfl fun c hc => ?_
  unfold TV
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter, J]
  constructor
  · rintro ⟨hm, hmc⟩; exact ⟨⟨hm, hmc ▸ hc⟩, hmc⟩
  · rintro ⟨⟨hm, _⟩, hmc⟩; exact ⟨hm, hmc⟩

/-! ### Direction (a) implies (b) -/

set_option maxHeartbeats 400000 in
theorem AProp_implies_BProp {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hA : AProp θ) : BProp θ := by
  obtain ⟨C_AD, hCAD_pos, h3AD⟩ := prop3AD_all_intervals hθ0 hθ1
  intro η hη
  have hpos_z1 : ∃ z1 : ℕ, 8 ≤ z1 ∧
      C_AD * (z1 : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ η := by
    have ht := tendsto_natCast_atTop_atTop (R := ℝ)
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp ht |>.const_mul C_AD).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht |>.const_mul (100 * Real.exp 18))
    simp only [mul_zero, add_zero, Function.comp_apply] at h1
    obtain ⟨z0, hz0⟩ := eventually_atTop.mp (h1.eventually (Iio_mem_nhds hη))
    exact ⟨max z0 8, le_max_right _ _, (hz0 _ (le_max_left _ _)).le⟩
  have hpos_z2 : ∃ z2 : ℕ, 8 ≤ z2 ∧
      C_AD * (z2 : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ η / 2 := by
    have ht := tendsto_natCast_atTop_atTop (R := ℝ)
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp ht |>.const_mul C_AD).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht |>.const_mul 8)
    simp only [mul_zero, add_zero, Function.comp_apply] at h1
    obtain ⟨z0, hz0⟩ := eventually_atTop.mp (h1.eventually (Iio_mem_nhds (by linarith : 0 < η / 2)))
    exact ⟨max z0 8, le_max_right _ _, (hz0 _ (le_max_left _ _)).le⟩
  obtain ⟨z1, hz1_8, hz1_bd⟩ := hpos_z1
  obtain ⟨z2, hz2_8, hz2_bd⟩ := hpos_z2
  let z := max z1 z2
  have hz8 : 8 ≤ z := le_trans hz1_8 (le_max_left _ _)
  have hz_card : C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ η := by
    have hle1 : (z1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_max_left z1 z2
    have h1 : (z : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (z1 : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < z1 by omega)) hle1 (by norm_num)
    have h2 : (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (z1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < z1 by omega)) hle1 (by norm_num)
    have h3 : C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) ≤ C_AD * (z1 : ℝ) ^ (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hCAD_pos.le
    have h4 : 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 100 * Real.exp 18 * (z1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h3, h4, hz1_bd]
  have hz_err : C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ η / 2 := by
    have hle2 : (z2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_max_right z1 z2
    have h1 : (z : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (z2 : ℝ) ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < z2 by omega)) hle2 (by norm_num)
    have h2 : (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (z2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < z2 by omega)) hle2 (by norm_num)
    have h3 : C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) ≤ C_AD * (z2 : ℝ) ^ (-(1 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hCAD_pos.le
    have h4 : 8 * (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 8 * (z2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h3, h4, hz2_bd]
  obtain ⟨M_AD, _, hAD⟩ := h3AD z hz8
  obtain ⟨M_76, _, h76⟩ := lemma76_interval hθ0 hθ1 hz8
  let εA : ℝ := η / (16 * (V z : ℝ))
  have hεA : 0 < εA := by
    dsimp [εA]
    have : (0 : ℝ) < (V z : ℝ) := by exact_mod_cast V_pos z
    positivity
  let Uset := (Finset.range (V z)).filter (fun r => Nat.Coprime r (V z))
  have hex_x0 : ∃ X0 : ℝ, ∀ r ∈ Uset, ∀ x : ℝ, X0 ≤ x → ∀ y : ℝ, 0 < y → y ≤ x ^ θ →
      |(∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y))).filter
          (fun m : ℕ => ((V z : ℕ) : ℤ) ∣ (m : ℤ) - (r : ℤ)), w m) - y / ((V z).totient : ℝ)| ≤
        εA * x ^ θ := by
    have hchoice : ∀ r : ℕ, ∃ xr : ℝ, r ∈ Uset →
        ∀ x : ℝ, xr ≤ x → ∀ y : ℝ, 0 < y → y ≤ x ^ θ →
          |(∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y))).filter
              (fun m : ℕ => ((V z : ℕ) : ℤ) ∣ (m : ℤ) - (r : ℤ)), w m) - y / ((V z).totient : ℝ)| ≤
            εA * x ^ θ := by
      intro r
      by_cases hr : r ∈ Uset
      · have hcop : Nat.Coprime (r : ℤ).natAbs (V z) := by
          simpa using (Finset.mem_filter.mp hr).2
        obtain ⟨xr, hxr⟩ := hA (V z) (V_pos z) (V_squarefree z) (r : ℤ) hcop εA hεA
        exact ⟨xr, fun _ => hxr⟩
      · exact ⟨0, fun h => (hr h).elim⟩
    choose f hf using hchoice
    refine ⟨Uset.sup' ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have h2 := two_dvd_V (by omega : 2 ≤ z)
      have := Nat.le_of_dvd (V_pos z) h2; omega), Nat.coprime_one_left _⟩⟩ f, ?_⟩
    intro r hr x hx y hy0 hyx
    exact hf r hr x ((Finset.le_sup' f hr).trans hx) y hy0 hyx
  obtain ⟨X0, hX0⟩ := hex_x0
  have hh_top : Tendsto (fun M : ℝ => M ^ θ) atTop atTop := tendsto_rpow_atTop hθ0
  have hrat : Tendsto (fun M : ℝ => M ^ θ / M) atTop (nhds 0) := by
    have ht := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - θ by linarith)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub hM, Real.rpow_one]
  have hfrac_pos : (1 / 2 : ℝ) < (3 / 4 : ℝ) ^ θ := by
    have h1 : (3 / 4 : ℝ) ^ (1 : ℝ) < (3 / 4 : ℝ) ^ θ :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hθ1
    rw [Real.rpow_one] at h1
    linarith
  have hev1 := hh_top.eventually_ge_atTop (max (16 * (V z : ℝ) / η) (8 / ((3 / 4 : ℝ) ^ θ - 1 / 2)))
  have hev2 := hrat.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hev1.and hev2)
  let M0 := max M_AD (max M_76 (max M1 (max (4 * max X0 0 + 4 * (V z : ℝ) + 16) 16)))
  refine ⟨M0, ?_⟩
  intro M hM h
  have hMAD : M_AD ≤ M := (le_max_left _ _).trans hM
  have hM76 : M_76 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  obtain ⟨hhbig, hratM⟩ := hM1 M (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM)
  have hM4X : 4 * max X0 0 + 4 * (V z : ℝ) + 16 ≤ M :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hM
  have hX0le : X0 ≤ max X0 0 := le_max_left _ _
  have hX0nn : 0 ≤ max X0 0 := le_max_right _ _
  have hM16 : 16 ≤ M :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hM
  have hMpos : 0 < M := by linarith
  have hhpos : 0 < h := Real.rpow_pos_of_pos hMpos θ
  have hhM : h ≤ M / 10 := by
    have : h / M < 1 / 10 := hratM
    rw [div_lt_div_iff₀ hMpos (by norm_num)] at this; linarith
  have hhV : 16 * (V z : ℝ) / η ≤ h := (le_max_left _ _).trans hhbig
  have hhSplit : 8 / ((3 / 4 : ℝ) ^ θ - 1 / 2) ≤ h := (le_max_right _ _).trans hhbig
  let H := Nat.floor h
  let Iall := Finset.Icc (Nat.ceil M) (Nat.floor (M + h))
  let BadAD := Iall.filter (fun n => ∃ a b : ℕ, a ≤ b ∧ b ≤ H ∧
    |Rminus n a b - PVminus z n a b| > C_AD * h * (z : ℝ) ^ (-(1 / 5 : ℝ)))
  let Bad76 := (Iall.filter Even).filter (fun n => S n * (sigmaZ z n + 1 / (z : ℝ)) > (z : ℝ) ^ (-(1 / 2 : ℝ)))
  have hBadAD_card : (BadAD.card : ℝ) ≤ C_AD * h * (z : ℝ) ^ (-(1 / 4 : ℝ)) := hAD M hMAD
  have hBad76_card : (Bad76.card : ℝ) ≤ 100 * Real.exp 18 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hthresh : 0 < (z : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hzpos _
    have hmarkov : (Bad76.card : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 100 * Real.exp 18 * h / (z : ℝ) := by
      calc
        (Bad76.card : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ))
          = ∑ _n ∈ Bad76, (z : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Bad76, S n * (sigmaZ z n + 1 / (z : ℝ)) :=
            Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
        _ ≤ ∑ n ∈ Iall.filter Even, S n * (sigmaZ z n + 1 / (z : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => ?_
            have hSn : 0 ≤ S n := by
              rw [S_eq_two_C2_singular]
              have := CentralSelberg.singular_one_le n
              have := C2_pos; positivity
            have hsig0 : 0 ≤ sigmaZ z n := Finset.sum_nonneg fun _ _ => by positivity
            positivity
        _ ≤ 100 * Real.exp 18 * h / (z : ℝ) := h76 M hM76
    have hdiv : (100 * Real.exp 18 * h / (z : ℝ)) / (z : ℝ) ^ (-(1 / 2 : ℝ)) =
        100 * Real.exp 18 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hzpow : (z : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ)) = (z : ℝ) ^ (1 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (z : ℝ)]
        rw [← Real.rpow_add hzpos]
        norm_num
      rw [div_div, hzpow, Real.rpow_neg hzpos.le, div_eq_mul_inv]
    exact ((le_div_iff₀ hthresh).mpr hmarkov).trans_eq hdiv
  have hPV_approx : ∀ n ∈ Iall, Even n → ∀ a b : ℕ, a ≤ b → b ≤ H →
      |PVminus z n a b - ((b - a : ℕ) : ℝ) * SV z n| ≤ (η / 4) * h := by
    intro n hn heven a b hab hbH
    let : NeZero (V z) := ⟨V_ne_zero z⟩
    have hnM : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
    have hn_hi : (n : ℝ) ≤ M + h :=
      (show (n : ℝ) ≤ (Nat.floor (M + h) : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hn).2).trans
        (Nat.floor_le (by linarith))
    have hb_le_h : (b : ℝ) ≤ h := (by exact_mod_cast hbH : (b : ℝ) ≤ (H : ℝ)).trans (Nat.floor_le hhpos.le)
    have hnb_big : (3 / 4 : ℝ) * M + 1 ≤ ((n - b : ℕ) : ℝ) := by
      have hbn : b ≤ n := by exact_mod_cast (show (b : ℝ) ≤ (n : ℝ) by linarith)
      rw [Nat.cast_sub hbn]
      linarith
    have hnb_gtV : V z < n - b := by
      have : (V z : ℝ) < ((n - b : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have hbn : b ≤ n := by exact_mod_cast (show (b : ℝ) ≤ (n : ℝ) by linarith)
    have hhalf_est : ∀ u v : ℕ, a ≤ u → u < v → v ≤ b → ((v - u : ℕ) : ℝ) ≤ h / 2 + 1 →
        |PVminus z n u v - ((v - u : ℕ) : ℝ) * SV z n| ≤ (η / 8) * h := by
      intro u v hau huv hvb hlen
      have hnv_gtV : V z < n - v := lt_of_lt_of_le hnb_gtV (Nat.sub_le_sub_left hvb n)
      have hvn : v ≤ n := hvb.trans hbn
      rw [PVminus_eq_sum_TV huv hnv_gtV hvn]
      have hSV_sum : ((v - u : ℕ) : ℝ) * SV z n =
          ((V z : ℝ) / ((V z).totient : ℝ)) *
            ∑ _c ∈ goldbachUnitSet (V z) n, ((v - u : ℕ) : ℝ) / ((V z).totient : ℝ) := by
        unfold SV
        rw [Finset.sum_const, nsmul_eq_mul, ← goldbachCoprimeCount_eq_card]
        ring
      rw [hSV_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (V z : ℝ) / ((V z).totient : ℝ))]
      let x : ℝ := ((n - v - 1 : ℕ) : ℝ)
      let y : ℝ := ((v - u : ℕ) : ℝ)
      have hnv1 : 1 ≤ n - v := by have := V_pos z; omega
      have hx_ge : (3 / 4 : ℝ) * M ≤ x := by
        have h1 : n - b ≤ n - v := Nat.sub_le_sub_left hvb n
        have h2 : ((n - b : ℕ) : ℝ) ≤ ((n - v : ℕ) : ℝ) := by exact_mod_cast h1
        dsimp [x]
        rw [Nat.cast_sub hnv1, Nat.cast_one]
        linarith
      have hx_X0 : X0 ≤ x := by linarith
      have hx_le_2M : x ≤ 2 * M := by
        dsimp [x]
        have : n - v - 1 ≤ n := by omega
        have : ((n - v - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hy0 : 0 < y := by dsimp [y]; exact_mod_cast (show 0 < v - u by omega)
      have hy_xθ : y ≤ x ^ θ := by
        have h1 : ((3 / 4 : ℝ) * M) ^ θ ≤ x ^ θ := Real.rpow_le_rpow (by linarith) hx_ge hθ0.le
        rw [Real.mul_rpow (by norm_num) hMpos.le] at h1
        have hgap : (1 : ℝ) ≤ ((3 / 4 : ℝ) ^ θ - 1 / 2) * h := by
          have := (div_le_iff₀ (show (0 : ℝ) < (3 / 4 : ℝ) ^ θ - 1 / 2 by linarith)).mp hhSplit
          linarith
        dsimp [y]
        linarith
      have hx_Icc : Finset.Icc (n - v) (n - u - 1) = Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y)) := by
        have hflx : Nat.floor x = n - v - 1 := Nat.floor_natCast (n - v - 1)
        have hflxy : Nat.floor (x + y) = n - u - 1 := by
          have heq : x + y = ((n - u - 1 : ℕ) : ℝ) := by
            dsimp [x, y]
            have : (n - v - 1) + (v - u) = n - u - 1 := by omega
            exact_mod_cast this
          rw [heq, Nat.floor_natCast]
        rw [hflx, hflxy]
        congr 1; omega
      have hterm_le : ∀ c ∈ goldbachUnitSet (V z) n,
          |TV (V z) (n - v) (n - u - 1) c - y / ((V z).totient : ℝ)| ≤ εA * x ^ θ := by
        intro c hc
        have hcU : c.val ∈ Uset := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr c.val_lt, (zmod_isUnit_iff_coprime_val c).mp ((mem_goldbachUnitSet c).mp hc).1⟩
        have hTV_eq : TV (V z) (n - v) (n - u - 1) c =
            ∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y))).filter
              (fun m : ℕ => ((V z : ℕ) : ℤ) ∣ (m : ℤ) - (c.val : ℤ)), w m := by
          unfold TV
          rw [hx_Icc]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext m
          simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          rw [dvd_sub_iff_zmod_eq (V z) m (c.val : ℤ), Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hTV_eq]
        exact hX0 c.val hcU x hx_X0 y hy0 hy_xθ
      have hxθ_le : x ^ θ ≤ 2 * h := by
        have h1 : x ^ θ ≤ (2 * M) ^ θ := Real.rpow_le_rpow (by linarith) hx_le_2M hθ0.le
        rw [Real.mul_rpow (by norm_num) hMpos.le] at h1
        have h2 : (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
        rw [Real.rpow_one] at h2
        have h3 := mul_le_mul_of_nonneg_right h2 hhpos.le
        linarith
      calc
        ((V z : ℝ) / ((V z).totient : ℝ)) *
            |∑ c ∈ goldbachUnitSet (V z) n, (TV (V z) (n - v) (n - u - 1) c - y / ((V z).totient : ℝ))|
          ≤ ((V z : ℝ) / ((V z).totient : ℝ)) *
              ∑ c ∈ goldbachUnitSet (V z) n, |TV (V z) (n - v) (n - u - 1) c - y / ((V z).totient : ℝ)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ((V z : ℝ) / ((V z).totient : ℝ)) *
              ∑ _c ∈ goldbachUnitSet (V z) n, (εA * x ^ θ) := by
            gcongr with c hc; exact hterm_le c hc
        _ = ((V z : ℝ) / ((V z).totient : ℝ)) * (((goldbachUnitSet (V z) n).card : ℝ) * (εA * x ^ θ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((V z : ℝ) / ((V z).totient : ℝ)) * (((V z).totient : ℝ) * (εA * (2 * h))) := by
            gcongr
            rw [← goldbachCoprimeCount_eq_card]
            exact_mod_cast goldbachCoprimeCount_le_totient n (V z)
        _ = (V z : ℝ) * (εA * (2 * h)) := by
            have hφ : ((V z).totient : ℝ) ≠ 0 := by exact_mod_cast (V_totient_pos z).ne'
            field_simp [hφ]
        _ = (η / 8) * h := by
            dsimp [εA]
            have hVne : (V z : ℝ) ≠ 0 := by exact_mod_cast (V_pos z).ne'
            field_simp [hVne]
            ring
    by_cases hab_eq : a = b
    · subst hab_eq
      simp [PVminus]
      positivity
    · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
      let mid := (a + b) / 2
      have hamid : a ≤ mid := by omega
      have hmidb : mid < b := by omega
      have hlen1 : ((mid - a : ℕ) : ℝ) ≤ h / 2 + 1 := by
        have : 2 * (mid - a) ≤ b - a := by omega
        have : (2 : ℝ) * ((mid - a : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast this
        have hba : ((b - a : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b a
        linarith
      have hlen2 : ((b - mid : ℕ) : ℝ) ≤ h / 2 + 1 := by
        have : 2 * (b - mid) ≤ b - a + 1 := by omega
        have : (2 : ℝ) * ((b - mid : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1 := by exact_mod_cast this
        have hba : ((b - a : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b a
        linarith
      have hsplitP : PVminus z n a b = PVminus z n a mid + PVminus z n mid b := by
        unfold PVminus
        have hU : Finset.Ioc a b = Finset.Ioc a mid ∪ Finset.Ioc mid b := by
          ext t; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
        have hD : Disjoint (Finset.Ioc a mid) (Finset.Ioc mid b) := by
          rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
        rw [hU, Finset.sum_union hD]
      have hsplitLen : ((b - a : ℕ) : ℝ) = ((mid - a : ℕ) : ℝ) + ((b - mid : ℕ) : ℝ) := by
        have : b - a = (mid - a) + (b - mid) := by omega
        exact_mod_cast this
      rw [hsplitP, hsplitLen, add_mul]
      have hrew : PVminus z n a mid + PVminus z n mid b - (((mid - a : ℕ) : ℝ) * SV z n + ((b - mid : ℕ) : ℝ) * SV z n) =
          (PVminus z n a mid - ((mid - a : ℕ) : ℝ) * SV z n) +
          (PVminus z n mid b - ((b - mid : ℕ) : ℝ) * SV z n) := by ring
      rw [hrew]
      have hpart2 := hhalf_est mid b hamid hmidb le_rfl hlen2
      have hpart1 : |PVminus z n a mid - ((mid - a : ℕ) : ℝ) * SV z n| ≤ (η / 8) * h := by
        by_cases ham : a = mid
        · rw [← ham]; simp [PVminus]; positivity
        · exact hhalf_est a mid le_rfl (lt_of_le_of_ne hamid ham) (le_of_lt hmidb) hlen1
      exact (abs_add_le _ _).trans (by linarith)
  have hsub_bad : Iall.filter (fun n => Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool),
      0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
      |(∑ t ∈ TSset h lo hi lc rc, w t * w (n - t)) - (hi - lo) * S n| > η * h) ⊆
      BadAD ∪ Bad76 := by
    intro n hn
    obtain ⟨hnI, heven, lo, hi, lc, rc, hlo, hlohi, hhi, hgt⟩ := Finset.mem_filter.mp hn
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    obtain ⟨hnAD, hn76⟩ := hnot
    obtain ⟨a, b, hab, hbH, hTS, hlen_diff⟩ := TSset_eq_Ioc hlo hlohi hhi lc rc
    have hR_eq : (∑ t ∈ TSset h lo hi lc rc, w t * w (n - t)) = Rminus n a b := by
      rw [hTS]; rfl
    rw [hR_eq] at hgt
    have h1 : |Rminus n a b - PVminus z n a b| ≤ C_AD * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
      by_contra hbad
      push Not at hbad
      exact hnAD (Finset.mem_filter.mpr ⟨hnI, a, b, hab, hbH, hbad⟩)
    have h2 : |PVminus z n a b - ((b - a : ℕ) : ℝ) * SV z n| ≤ (η / 4) * h :=
      hPV_approx n hnI heven a b hab hbH
    have h3 : |((b - a : ℕ) : ℝ) * SV z n - (hi - lo) * SV z n| ≤ (η / 4) * h := by
      have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
      rw [← sub_mul, abs_mul, hcast, abs_of_nonneg (SV_nonneg z n)]
      have hSVV : SV z n ≤ (V z : ℝ) :=
        (SV_le_ratio z n).trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast V_totient_pos z))
      have h16 : 2 * (V z : ℝ) ≤ (η / 4) * h := by
        have := (div_le_iff₀ hη).mp hhV
        linarith
      calc
        |(b : ℝ) - (a : ℝ) - (hi - lo)| * SV z n ≤ 2 * (V z : ℝ) :=
          mul_le_mul hlen_diff hSVV (SV_nonneg z n) (by norm_num)
        _ ≤ (η / 4) * h := h16
    have h4 : |(hi - lo) * SV z n - (hi - lo) * S n| ≤ 8 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h76_ok : S n * (sigmaZ z n + 1 / (z : ℝ)) ≤ (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
        by_contra hbad
        push Not at hbad
        exact hn76 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnI, heven⟩, hbad⟩)
      have hnpos : 0 < n := by
        have : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast (Finset.mem_Icc.mp hnI).1)
        exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
      have hdiffS := (abs_SV_sub_S_le hz8 heven hnpos).1
      have hdiffS' : |SV z n - S n| ≤ 8 * S n * (sigmaZ z n + 1 / (z : ℝ)) := by
        rw [abs_sub_comm]
        have hS0 : 0 ≤ S n := by
          rw [S_eq_two_C2_singular]; have := CentralSelberg.singular_one_le n; have := C2_pos; positivity
        have hsig0 : 0 ≤ sigmaZ z n := Finset.sum_nonneg fun _ _ => by positivity
        refine hdiffS.trans ?_
        have h48 : 4 * sigmaZ z n + 8 / (z : ℝ) ≤ 8 * (sigmaZ z n + 1 / (z : ℝ)) := by
          have h8z : 8 * (sigmaZ z n + 1 / (z : ℝ)) = 8 * sigmaZ z n + 8 / (z : ℝ) := by ring
          linarith only [hsig0, h8z]
        nlinarith only [hS0, h48]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ hi - lo)]
      have hhl : hi - lo ≤ h := by linarith
      calc
        (hi - lo) * |SV z n - S n| ≤ h * (8 * S n * (sigmaZ z n + 1 / (z : ℝ))) :=
          mul_le_mul hhl hdiffS' (abs_nonneg _) hhpos.le
        _ = 8 * h * (S n * (sigmaZ z n + 1 / (z : ℝ))) := by ring
        _ ≤ 8 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
    have htot : |Rminus n a b - (hi - lo) * S n| ≤ η * h := by
      have htri : |Rminus n a b - (hi - lo) * S n| ≤
          |Rminus n a b - PVminus z n a b| +
          |PVminus z n a b - ((b - a : ℕ) : ℝ) * SV z n| +
          |((b - a : ℕ) : ℝ) * SV z n - (hi - lo) * SV z n| +
          |(hi - lo) * SV z n - (hi - lo) * S n| := by
        have t1 := abs_sub_le (Rminus n a b) (PVminus z n a b) ((hi - lo) * S n)
        have t2 := abs_sub_le (PVminus z n a b) (((b - a : ℕ) : ℝ) * SV z n) ((hi - lo) * S n)
        have t3 := abs_sub_le (((b - a : ℕ) : ℝ) * SV z n) ((hi - lo) * SV z n) ((hi - lo) * S n)
        linarith only [t1, t2, t3]
      have hz_mul : C_AD * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (η / 2) * h := by
        have hm := mul_le_mul_of_nonneg_right hz_err hhpos.le
        linarith only [hm]
      linarith only [htri, h1, h2, h3, h4, hz_mul]
    linarith only [htot, hgt]
  calc
    (((Iall.filter _).card : ℝ)) ≤ ((BadAD ∪ Bad76).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_bad)
    _ ≤ (BadAD.card : ℝ) + (Bad76.card : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_union_le BadAD Bad76)).trans_eq (Nat.cast_add _ _)
    _ ≤ C_AD * h * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
      linarith only [hBadAD_card, hBad76_card]
    _ = (C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) * h := by ring
    _ ≤ η * h := by gcongr

/-! ### Direction (b) implies (a) -/

theorem sum_PVminus_over_Nset {z q : ℕ} (_hz : 2 ≤ z) (hq0 : 0 < q) (hqV : q ∣ V z)
    (τ A_n B_n A_m B_m : ℕ) (hAm : V z < A_m) (hBm : B_m < A_n) :
    let : NeZero q := ⟨hq0.ne'⟩
    let Nset := (Finset.Icc A_n B_n).filter (fun n => n ≡ τ [MOD q])
    let J := Finset.Icc A_m B_m
    let LN : ℝ := ((Finset.Icc A_n B_n).card : ℝ)
    |(∑ n ∈ Nset, ∑ m ∈ J, betaV z (n - m) * w m) -
      (LN / (q.totient : ℝ)) * ∑ a ∈ goldbachUnitSet q τ, TV q A_m B_m a| ≤
      (V z : ℝ) ^ 2 * ∑ m ∈ J, w m := by
  intro hqInst Nset J LN
  let : NeZero (V z) := ⟨V_ne_zero z⟩
  let W := V z / q
  have hVW : V z = q * W := (Nat.mul_div_cancel' hqV).symm
  have hsqV : Squarefree (V z) := V_squarefree z
  have hcopQW : Nat.Coprime q W := by rw [hVW] at hsqV; exact Nat.coprime_of_squarefree_mul hsqV
  have hWpos : 0 < W := Nat.div_pos (Nat.le_of_dvd (V_pos z) hqV) hq0
  have : NeZero W := ⟨hWpos.ne'⟩
  let e : ZMod (V z) ≃+* ZMod q × ZMod W :=
    (ZMod.ringEquivCongr hVW).trans (ZMod.chineseRemainder hcopQW)
  have hswap : (∑ n ∈ Nset, ∑ m ∈ J, betaV z (n - m) * w m) =
      ∑ m ∈ J, (∑ n ∈ Nset, betaV z (n - m)) * w m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul ..).symm
  have hmain_rew : (LN / (q.totient : ℝ)) * ∑ a ∈ goldbachUnitSet q τ, TV q A_m B_m a =
      ∑ m ∈ J, (if (m : ZMod q) ∈ goldbachUnitSet q τ then LN / (q.totient : ℝ) else 0) * w m := by
    have hfib : (∑ a ∈ goldbachUnitSet q τ, TV q A_m B_m a) =
        ∑ m ∈ J.filter (fun m : ℕ => (m : ZMod q) ∈ goldbachUnitSet q τ), w m := by
      have hpart := Finset.sum_fiberwise_of_maps_to
        (s := J.filter (fun m : ℕ => (m : ZMod q) ∈ goldbachUnitSet q τ))
        (t := goldbachUnitSet q τ)
        (g := fun m : ℕ => (m : ZMod q))
        (fun m hm => (Finset.mem_filter.mp hm).2) w
      rw [← hpart]
      refine Finset.sum_congr rfl fun a ha => ?_
      unfold TV
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter, J]
      constructor
      · rintro ⟨hm, hma⟩; exact ⟨⟨hm, hma ▸ ha⟩, hma⟩
      · rintro ⟨⟨hm, _⟩, hma⟩; exact ⟨hm, hma⟩
    rw [hfib, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  rw [hswap, hmain_rew, ← Finset.sum_sub_distrib]
  have hper_m : ∀ m ∈ J,
      |(∑ n ∈ Nset, betaV z (n - m)) * w m -
        (if (m : ZMod q) ∈ goldbachUnitSet q τ then LN / (q.totient : ℝ) else 0) * w m| ≤
      (V z : ℝ) ^ 2 * w m := by
    intro m hm
    obtain ⟨hmA, hmB⟩ := Finset.mem_Icc.mp hm
    by_cases hpr : Nat.Prime m
    · have hmV : V z < m := lt_of_lt_of_le hAm hmA
      have hcopmV : Nat.Coprime m (V z) := (hpr.coprime_iff_not_dvd).mpr fun hd => by
        have := Nat.le_of_dvd (V_pos z) hd; omega
      have hcopmq : Nat.Coprime m q := hcopmV.coprime_dvd_right hqV
      have humq : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hcopmq
      let Pm : ZMod (V z) → Prop := fun x =>
        (e x).1 = (τ : ZMod q) ∧ IsUnit (x - (m : ZMod (V z)))
      have : DecidablePred Pm := Classical.decPred Pm
      have hcnt_n : (∑ n ∈ Nset, betaV z (n - m)) =
          ((V z : ℝ) / ((V z).totient : ℝ)) *
            (((Finset.Icc A_n B_n).filter (fun n : ℕ => Pm (n : ZMod (V z)))).card : ℝ) := by
        have hfilt : (Finset.Icc A_n B_n).filter (fun n : ℕ => Pm (n : ZMod (V z))) =
            Nset.filter (fun n => Nat.Coprime (n - m) (V z)) := by
          ext n
          simp only [Finset.mem_filter, Nset, Pm]
          constructor
          · rintro ⟨hnI, h1, h2⟩
            have hmn : m ≤ n := by have := (Finset.mem_Icc.mp hnI).1; omega
            have hc1 : (e (n : ZMod (V z))).1 = (n : ZMod q) := congrArg Prod.fst (map_natCast e n)
            have hmod : n ≡ τ [MOD q] := (ZMod.natCast_eq_natCast_iff n τ q).mp (hc1.symm.trans h1)
            have hcop : Nat.Coprime (n - m) (V z) := by
              rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub hmn]; exact h2
            exact ⟨⟨hnI, hmod⟩, hcop⟩
          · rintro ⟨⟨hnI, hmod⟩, hcop⟩
            have hmn : m ≤ n := by have := (Finset.mem_Icc.mp hnI).1; omega
            have hc1 : (e (n : ZMod (V z))).1 = (n : ZMod q) := congrArg Prod.fst (map_natCast e n)
            have h1 : (e (n : ZMod (V z))).1 = (τ : ZMod q) :=
              hc1.trans ((ZMod.natCast_eq_natCast_iff n τ q).mpr hmod)
            have h2 : IsUnit ((n : ZMod (V z)) - (m : ZMod (V z))) := by
              rw [← Nat.cast_sub hmn]; exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
            exact ⟨hnI, h1, h2⟩
        rw [hfilt, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by unfold betaV; rfl
      have hcard_Pm : (Finset.univ.filter Pm).card =
          if (m : ZMod q) ∈ goldbachUnitSet q τ then W.totient else 0 := by
        by_cases hmem : (m : ZMod q) ∈ goldbachUnitSet q τ
        · rw [ite_eq_left hmem]
          have hu_diff : IsUnit ((τ : ZMod q) - (m : ZMod q)) := ((mem_goldbachUnitSet _).mp hmem).2
          rw [← card_zmod_coprime_eq_totient W]
          refine Finset.card_bij (fun x _ => (e x).2 - (m : ZMod W)) ?_ ?_ ?_
          · intro x hx
            obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hx
            have hmap : e (x - (m : ZMod (V z))) = ((e x).1 - (m : ZMod q), (e x).2 - (m : ZMod W)) := by
              rw [map_sub, map_natCast]; rfl
            have huW : IsUnit ((e x).2 - (m : ZMod W)) := (Prod.isUnit_iff.mp (hmap ▸ h2.map e)).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (zmod_isUnit_iff_coprime_val _).mp huW⟩
          · intro x1 hx1 x2 hx2 h
            have h1 := (Finset.mem_filter.mp hx1).2.1
            have h2 := (Finset.mem_filter.mp hx2).2.1
            have hsnd : (e x1).2 = (e x2).2 := sub_left_inj.mp h
            exact e.injective (Prod.ext (h1.trans h2.symm) hsnd)
          · intro u hu
            have huW : IsUnit u := (zmod_isUnit_iff_coprime_val u).mpr (Finset.mem_filter.mp hu).2
            let x := e.symm ((τ : ZMod q), u + (m : ZMod W))
            have hex : e x = ((τ : ZMod q), u + (m : ZMod W)) := e.apply_symm_apply _
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · rw [hex]
            · have hp : IsUnit ((τ : ZMod q) - (m : ZMod q), u) := Prod.isUnit_iff.mpr ⟨hu_diff, huW⟩
              have hmap : e.symm ((τ : ZMod q) - (m : ZMod q), u) = x - (m : ZMod (V z)) := by
                apply e.injective
                rw [e.apply_symm_apply, map_sub, hex, map_natCast]
                exact Prod.ext rfl (by simp)
              exact hmap ▸ hp.map e.symm
            · rw [hex]; simp
        · rw [ite_eq_right hmem]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ hPm => ?_)
          have hmap : e (x - (m : ZMod (V z))) = ((e x).1 - (m : ZMod q), (e x).2 - (m : ZMod W)) := by
            rw [map_sub, map_natCast]; rfl
          have huq : IsUnit ((τ : ZMod q) - (m : ZMod q)) := by
            rw [← hPm.1]
            exact (Prod.isUnit_iff.mp (hmap ▸ hPm.2.map e)).1
          exact hmem ((mem_goldbachUnitSet _).mpr ⟨humq, huq⟩)
      have hdisc : |(((Finset.Icc A_n B_n).filter (fun n : ℕ => Pm (n : ZMod (V z)))).card : ℝ) -
          LN * ((Finset.univ.filter Pm).card : ℝ) / (V z : ℝ)| ≤ ((Finset.univ.filter Pm).card : ℝ) := by
        by_cases hAB : B_n < A_n
        · have hemp : Finset.Icc A_n B_n = ∅ := Finset.Icc_eq_empty (by omega)
          dsimp [LN]; simp [hemp]
        · have hI : Finset.Icc A_n B_n = Finset.Ico A_n (A_n + (B_n + 1 - A_n)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          have hcard : (Finset.Icc A_n B_n).card = B_n + 1 - A_n := Nat.card_Icc A_n B_n
          dsimp [LN]
          rw [hcard, hI]
          exact OAI.Problem337.zmod_predicate_Ico_discrepancy (V z) Pm A_n (B_n + 1 - A_n)
      rw [← sub_mul, abs_mul, abs_of_nonneg (w_nonneg m)]
      refine mul_le_mul_of_nonneg_right ?_ (w_nonneg m)
      rw [hcnt_n]
      have hmain_eq : (if (m : ZMod q) ∈ goldbachUnitSet q τ then LN / (q.totient : ℝ) else 0) =
          ((V z : ℝ) / ((V z).totient : ℝ)) * (LN * ((Finset.univ.filter Pm).card : ℝ) / (V z : ℝ)) := by
        rw [hcard_Pm]
        by_cases hmem : (m : ZMod q) ∈ goldbachUnitSet q τ
        · rw [ite_eq_left hmem, ite_eq_left hmem]
          have htot : ((V z).totient : ℝ) = (q.totient : ℝ) * (W.totient : ℝ) := by
            rw [hVW, Nat.totient_mul hcopQW, Nat.cast_mul]
          have hVR : (V z : ℝ) ≠ 0 := by exact_mod_cast (V_pos z).ne'
          have hWφ : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hWpos).ne'
          have hqφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
          rw [htot]
          field_simp [hVR, hWφ, hqφ]
        · simp [hmem]
      rw [hmain_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (V z : ℝ) / ((V z).totient : ℝ))]
      calc
        ((V z : ℝ) / ((V z).totient : ℝ)) *
            |(((Finset.Icc A_n B_n).filter (fun n : ℕ => Pm (n : ZMod (V z)))).card : ℝ) -
              LN * ((Finset.univ.filter Pm).card : ℝ) / (V z : ℝ)|
          ≤ ((V z : ℝ) / ((V z).totient : ℝ)) * ((Finset.univ.filter Pm).card : ℝ) := by
            gcongr
        _ ≤ (V z : ℝ) * (V z : ℝ) := by
            have h1 : (V z : ℝ) / ((V z).totient : ℝ) ≤ (V z : ℝ) :=
              div_le_self (Nat.cast_nonneg _) (by exact_mod_cast V_totient_pos z)
            have h2 : ((Finset.univ.filter Pm).card : ℝ) ≤ (V z : ℝ) := by
              rw [hcard_Pm]
              split_ifs
              · exact_mod_cast (Nat.totient_le W).trans (Nat.div_le_self (V z) q)
              · positivity
            exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (V z : ℝ) ^ 2 := (sq _).symm
    · simp [w, hpr]
  calc
    |∑ m ∈ J, ((∑ n ∈ Nset, betaV z (n - m)) * w m -
        (if (m : ZMod q) ∈ goldbachUnitSet q τ then LN / (q.totient : ℝ) else 0) * w m)|
      ≤ ∑ m ∈ J, |(∑ n ∈ Nset, betaV z (n - m)) * w m -
          (if (m : ZMod q) ∈ goldbachUnitSet q τ then LN / (q.totient : ℝ) else 0) * w m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ J, (V z : ℝ) ^ 2 * w m := Finset.sum_le_sum hper_m
    _ = (V z : ℝ) ^ 2 * ∑ m ∈ J, w m := (Finset.mul_sum ..).symm

set_option maxHeartbeats 600000 in
theorem BProp_implies_AProp_even_half {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : BProp θ)
    (q : ℕ) (hq2 : 2 ∣ q) (hsq : Squarefree q) (b : ℤ) (hb : Nat.Coprime b.natAbs q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x0 : ℝ, 16 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, 0 < y → y ≤ x ^ θ / 2 →
      |(∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y))).filter
          (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) - y / (q.totient : ℝ)| ≤ ε * x ^ θ := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hsq.ne_zero
  let : NeZero q := ⟨hsq.ne_zero⟩
  obtain ⟨C_AD, hCAD_pos, h3AD⟩ := prop3AD_all_intervals hθ0 hθ1
  obtain ⟨M_wh, _, hWh⟩ := sum_w_Ico_le_h hθ0 hθ1
  let Klin : ℝ := (2 : ℝ) ^ q.primeFactors.card * (8 * (q.totient : ℝ))
  let Cbad : ℝ := (800 / θ + 2) * Real.exp 162
  have hKlin_pos : 0 < Klin := by
    have : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
    positivity
  have hCbad_pos : 0 < Cbad := by positivity
  -- Choose fixed z ≥ max 8 q so all z-dependent terms are ≤ ε / 3
  have hz_ex : ∃ z : ℕ, max 8 q ≤ z ∧
      Klin * (C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
          (Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) ≤ ε / 3 := by
    let g : ℕ → ℝ := fun z =>
      Klin * (C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ)) +
        C_AD * Cbad * (z : ℝ) ^ (-(1 / 5 : ℝ)) +
        100 * Real.exp 18 * Cbad * (z : ℝ) ^ (-(9 / 20 : ℝ)))
    have ht := tendsto_natCast_atTop_atTop (R := ℝ)
    have hg0 : Tendsto g atTop (nhds 0) := by
      have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp ht).const_mul C_AD
      have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht).const_mul 8
      have h3 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp ht).const_mul (C_AD * Cbad)
      have h4 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 20)).comp ht).const_mul (100 * Real.exp 18 * Cbad)
      have hall := (((h1.add h2).add h3).add h4).const_mul Klin
      simpa [g] using hall
    obtain ⟨z0, hz0⟩ := eventually_atTop.mp (hg0.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)))
    let z := max z0 (max 8 q)
    refine ⟨z, le_max_right _ _, ?_⟩
    have hzpos : (0 : ℝ) < (z : ℝ) := by
      have : 8 ≤ z := le_trans (le_max_left 8 q) (le_max_right z0 _)
      exact_mod_cast (show 0 < z by omega)
    have hlt := hz0 z (le_max_left _ _)
    have heq : C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
          (Cbad * (z : ℝ) ^ (1 / 20 : ℝ)) =
        C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ)) +
        C_AD * Cbad * (z : ℝ) ^ (-(1 / 5 : ℝ)) +
        100 * Real.exp 18 * Cbad * (z : ℝ) ^ (-(9 / 20 : ℝ)) := by
      have hp1 : (z : ℝ) ^ (-(1 / 4 : ℝ)) * (z : ℝ) ^ (1 / 20 : ℝ) = (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
        rw [← Real.rpow_add hzpos]; norm_num
      have hp2 : (z : ℝ) ^ (-(1 / 2 : ℝ)) * (z : ℝ) ^ (1 / 20 : ℝ) = (z : ℝ) ^ (-(9 / 20 : ℝ)) := by
        rw [← Real.rpow_add hzpos]; norm_num
      linear_combination C_AD * Cbad * hp1 + 100 * Real.exp 18 * Cbad * hp2
    rw [heq]
    exact hlt.le
  obtain ⟨z, hz_ge, hz_bound⟩ := hz_ex
  have hz8 : 8 ≤ z := le_trans (le_max_left 8 q) hz_ge
  have hqz : q ≤ z := le_trans (le_max_right 8 q) hz_ge
  have hqV : q ∣ V z := dvd_V_of_squarefree hsq fun p hp => (Nat.le_of_mem_primeFactors hp).trans hqz
  -- Now choose η > 0 depending on z so η-terms ≤ ε / 3
  let η : ℝ := (ε / 3) / (Klin * (1 + Cbad * (z : ℝ) ^ (1 / 20 : ℝ)))
  have hη : 0 < η := by positivity
  obtain ⟨M_B, hMB⟩ := hB η hη
  obtain ⟨M_AD, _, hAD⟩ := h3AD z hz8
  obtain ⟨M_76, _, h76⟩ := lemma76_interval hθ0 hθ1 hz8
  -- Choose x0 large enough so (V z)^2 / h term ≤ ε / 3 and all threshold inequalities hold
  let C_Verr : ℝ := Klin * ((V z : ℝ) ^ 2 * (800 / θ + 3))
  have hh_top : Tendsto (fun x : ℝ => x ^ θ) atTop atTop := tendsto_rpow_atTop hθ0
  have hrat : Tendsto (fun x : ℝ => x ^ θ / x) atTop (nhds 0) := by
    have ht := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - θ by linarith)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub hx, Real.rpow_one]
  have hev1 := hh_top.eventually_ge_atTop (max 32 (3 * C_Verr / ε + 1))
  have hev2 := hrat.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (hev1.and hev2)
  let x0 := max X1 (max M_B (max M_AD (max M_76 (max M_wh (max (2 * (V z : ℝ) + 16) 16)))))
  refine ⟨x0, le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))), ?_⟩
  intro x hx y hy0 hy_half
  have hX1x : X1 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨hxθ_big, hratx⟩ := hX1 x hX1x
  have hx16 : 16 ≤ x :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))).trans hx
  have hxV : 2 * (V z : ℝ) + 16 ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hx
  have hxpos : 0 < x := by linarith
  let M : ℝ := x + y
  let h : ℝ := M ^ θ
  let H : ℕ := Nat.floor h
  have hMx : x ≤ M := by dsimp [M]; linarith
  have hM_MB : M_B ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (hx.trans hMx)
  have hM_MAD : M_AD ≤ M := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hx.trans hMx)
  have hM_M76 : M_76 ≤ M :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans (hx.trans hMx)
  have hM_Mwh : M_wh ≤ M :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans (hx.trans hMx)
  have hxθ_le_h : x ^ θ ≤ h := Real.rpow_le_rpow hxpos.le hMx hθ0.le
  have hh32 : 32 ≤ h := ((le_max_left _ _).trans hxθ_big).trans hxθ_le_h
  have hhpos : 0 < h := by linarith
  have hM2x : M ≤ 2 * x := by
    have : x ^ θ / x < 1 / 10 := hratx
    have hxθx : x ^ θ ≤ x / 10 := by rw [div_lt_div_iff₀ hxpos (by norm_num)] at this; linarith
    dsimp [M]; linarith
  have hh_le_2xθ : h ≤ 2 * x ^ θ := by
    have h1 : h ≤ (2 * x) ^ θ := Real.rpow_le_rpow (by linarith) hM2x hθ0.le
    rw [Real.mul_rpow (by norm_num) hxpos.le] at h1
    have h2 : (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
    rw [Real.rpow_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hxpos.le θ)
    linarith
  have hy_h2 : y ≤ h / 2 := hy_half.trans (by linarith)
  let A_m := Nat.floor x + 1
  let B_m := Nat.floor (x + y)
  let J := Finset.Icc A_m B_m
  let A_n := Nat.floor M + 1
  let B_n := Nat.floor (M + h / 2)
  let Iall := Finset.Icc (Nat.ceil M) (Nat.floor (M + h))
  have hAm_gtV : V z < A_m := by
    have : (V z : ℝ) < (A_m : ℝ) := by
      dsimp [A_m]; push_cast; linarith [Nat.lt_floor_add_one x]
    exact_mod_cast this
  have hBm_lt_An : B_m < A_n := by dsimp [B_m, A_n, M]; omega
  have hJ_sum_le : ∑ m ∈ J, w m ≤ (800 / θ + 1) * h := by
    by_cases hJemp : B_m < A_m
    · have : J = ∅ := Finset.Icc_eq_empty (by omega)
      simp [this]; positivity
    · let L_J := B_m + 1 - A_m
      have hJIco : J = Finset.Ico A_m (A_m + L_J) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_Ico, J, L_J]; omega
      have hLJ_le : (L_J : ℝ) ≤ 2 * h := by
        have hBm_le : (B_m : ℝ) ≤ M := Nat.floor_le (by linarith)
        have hAm_ge : x < (A_m : ℝ) := by dsimp [A_m]; push_cast; exact Nat.lt_floor_add_one x
        have hsub : (L_J : ℝ) = (B_m : ℝ) + 1 - (A_m : ℝ) := by
          dsimp [L_J]
          have : A_m ≤ B_m + 1 := by omega
          rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
        linarith
      have hAmLJ : ((A_m + L_J : ℕ) : ℝ) ≤ 3 * M := by
        have : A_m + L_J = B_m + 1 := by dsimp [L_J]; omega
        rw [this]; push_cast
        have hBm_le : (B_m : ℝ) ≤ M := Nat.floor_le (by linarith)
        linarith
      rw [hJIco]
      exact hWh M hM_Mwh A_m L_J hLJ_le hAmLJ
  have hLN_ge : h / 4 ≤ ((Finset.Icc A_n B_n).card : ℝ) := by
    have hAn_le : (A_n : ℝ) ≤ M + 1 := by dsimp [A_n]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ M)]
    have hBn_ge : M + h / 2 - 1 < (B_n : ℝ) := by dsimp [B_n]; linarith [Nat.lt_floor_add_one (M + h / 2)]
    have hle : A_n ≤ B_n := by exact_mod_cast (show (A_n : ℝ) ≤ (B_n : ℝ) by linarith)
    rw [Nat.card_Icc, Nat.cast_sub (by omega : A_n ≤ B_n + 1), Nat.cast_add, Nat.cast_one]
    linarith
  have hLN_le : ((Finset.Icc A_n B_n).card : ℝ) ≤ h := by
    have hAn_ge : M < (A_n : ℝ) := by dsimp [A_n]; push_cast; exact Nat.lt_floor_add_one M
    have hBn_le : (B_n : ℝ) ≤ M + h / 2 := Nat.floor_le (by linarith)
    by_cases hle : A_n ≤ B_n
    · rw [Nat.card_Icc, Nat.cast_sub (by omega : A_n ≤ B_n + 1), Nat.cast_add, Nat.cast_one]; linarith
    · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero]; linarith
  -- Define bad sets inside Iall
  let BadB := Iall.filter (fun n => Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool),
      0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
      |(∑ t ∈ TSset h lo hi lc rc, w t * w (n - t)) - (hi - lo) * S n| > η * h)
  let BadAD := Iall.filter (fun n => ∃ a b : ℕ, a ≤ b ∧ b ≤ H ∧
      |Rminus n a b - PVminus z n a b| > C_AD * h * (z : ℝ) ^ (-(1 / 5 : ℝ)))
  let Bad76 := (Iall.filter Even).filter (fun n =>
      S n * (sigmaZ z n + 1 / (z : ℝ)) > (z : ℝ) ^ (-(1 / 2 : ℝ)))
  let BadAll := BadB ∪ (BadAD ∪ Bad76)
  have hBadB_card : (BadB.card : ℝ) ≤ η * h := hMB M hM_MB
  have hBadAD_card : (BadAD.card : ℝ) ≤ C_AD * h * (z : ℝ) ^ (-(1 / 4 : ℝ)) := hAD M hM_MAD
  have hBad76_card : (Bad76.card : ℝ) ≤ 100 * Real.exp 18 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hthresh : 0 < (z : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hzpos _
    have hmarkov : (Bad76.card : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 100 * Real.exp 18 * h / (z : ℝ) := by
      calc
        (Bad76.card : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ))
          = ∑ _n ∈ Bad76, (z : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Bad76, S n * (sigmaZ z n + 1 / (z : ℝ)) :=
            Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
        _ ≤ ∑ n ∈ Iall.filter Even, S n * (sigmaZ z n + 1 / (z : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => ?_
            have hSn : 0 ≤ S n := by
              rw [S_eq_two_C2_singular]; have := CentralSelberg.singular_one_le n; have := C2_pos; positivity
            have hsig0 : 0 ≤ sigmaZ z n := Finset.sum_nonneg fun _ _ => by positivity
            positivity
        _ ≤ 100 * Real.exp 18 * h / (z : ℝ) := h76 M hM_M76
    have hdiv : (100 * Real.exp 18 * h / (z : ℝ)) / (z : ℝ) ^ (-(1 / 2 : ℝ)) =
        100 * Real.exp 18 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hzpow : (z : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ)) = (z : ℝ) ^ (1 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (z : ℝ)]
        rw [← Real.rpow_add hzpos]
        norm_num
      rw [div_div, hzpow, Real.rpow_neg hzpos.le, div_eq_mul_inv]
    exact ((le_div_iff₀ hthresh).mpr hmarkov).trans_eq hdiv
  have hBadAll_card : (BadAll.card : ℝ) ≤
      (η + C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) * h := by
    have h1 : (BadAll.card : ℝ) ≤ (BadB.card : ℝ) + (BadAD.card : ℝ) + (Bad76.card : ℝ) := by
      have hu1 := Finset.card_union_le BadB (BadAD ∪ Bad76)
      have hu2 := Finset.card_union_le BadAD Bad76
      exact_mod_cast (hu1.trans (by omega))
    linarith
  -- Define ξ : ZMod q → ℝ and verify linear system (173) for every even τ
  let ξ : ZMod q → ℝ := fun a => TV q A_m B_m a - y / (q.totient : ℝ)
  let Bsys : ℝ := 8 * (q.totient : ℝ) *
      ((η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ)) +
        (η + C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
          (Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) * x ^ θ +
        ((V z : ℝ) ^ 2 * (800 / θ + 3)))
  have hBsys_nonneg : 0 ≤ Bsys := by positivity
  have hsys : ∀ τ : ℕ, Even τ → |∑ a ∈ goldbachUnitSet q τ, ξ a| ≤ Bsys := by
    intro τ hτ_even
    let Nset := (Finset.Icc A_n B_n).filter (fun n => n ≡ τ [MOD q])
    let LN : ℝ := ((Finset.Icc A_n B_n).card : ℝ)
    have hNset_sub : Nset ⊆ Iall := by
      intro n hn
      obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · have : M < (n : ℝ) := by
          have : (A_n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnlo
          dsimp [A_n] at this; push_cast at this
          linarith [Nat.lt_floor_add_one M]
        exact Nat.ceil_le.mpr this.le
      · exact hnhi.trans (Nat.floor_mono (by linarith))
    have hNset_even : ∀ n ∈ Nset, Even n := by
      intro n hn
      have hmod : n ≡ τ [MOD q] := (Finset.mem_filter.mp hn).2
      have h2mod : n ≡ τ [MOD 2] := hmod.of_dvd hq2
      rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
      change n % 2 = τ % 2 at h2mod
      rw [h2mod, ← Nat.dvd_iff_mod_eq_zero]
      exact even_iff_two_dvd.mp hτ_even
    have hgood_pt : ∀ n ∈ Nset, n ∉ BadAll →
        |(∑ m ∈ J, betaV z (n - m) * w m) - y * SV z n| ≤
          (η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) * h := by
      intro n hn hnot
      have hnI := hNset_sub hn
      have heven := hNset_even n hn
      have hnlo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hnhi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      have hn_gtM : M < (n : ℝ) := by
        have : (A_n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnlo
        dsimp [A_n] at this; push_cast at this
        linarith [Nat.lt_floor_add_one M]
      have hn_leMh : (n : ℝ) ≤ M + h / 2 :=
        (show (n : ℝ) ≤ (B_n : ℝ) by exact_mod_cast hnhi).trans (Nat.floor_le (by linarith))
      let lo : ℝ := (n : ℝ) - M
      let hi : ℝ := (n : ℝ) - x
      have hlo0 : 0 ≤ lo := by dsimp [lo]; linarith
      have hlohi : lo ≤ hi := by dsimp [lo, hi, M]; linarith
      have hhi_h : hi ≤ h := by dsimp [hi]; linarith
      have hTS_J : TSset h lo hi true false = J.image (fun m => n - m) := by
        ext t
        simp only [TSset, Finset.mem_filter, Finset.mem_Icc, ite_true, Bool.false_eq_true, ite_false,
          Finset.mem_image, J, A_m, B_m]
        constructor
        · rintro ⟨⟨ht1, hth⟩, htlo, hthi⟩
          have htn : t < n := by
            have : (t : ℝ) < (n : ℝ) := by dsimp [hi] at hthi; linarith
            exact_mod_cast this
          have hcast : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub htn.le
          refine ⟨n - t, ⟨?_, ?_⟩, by omega⟩
          · have hxlt : x < ((n - t : ℕ) : ℝ) := by dsimp [hi] at hthi; linarith
            exact (Nat.floor_lt hxpos.le).mpr hxlt
          · have hle : ((n - t : ℕ) : ℝ) ≤ x + y := by dsimp [lo, M] at htlo; linarith
            exact Nat.le_floor hle
        · rintro ⟨m, ⟨hmlo, hmhi⟩, rfl⟩
          have hm_gt : x < (m : ℝ) := (Nat.floor_lt hxpos.le).mp hmlo
          have hm_le : (m : ℝ) ≤ M := (show (m : ℝ) ≤ (B_m : ℝ) by exact_mod_cast hmhi).trans (Nat.floor_le (by linarith))
          have hmn : m < n := by exact_mod_cast (show (m : ℝ) < (n : ℝ) by linarith)
          have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn.le
          refine ⟨⟨by omega, Nat.le_floor (by rw [hcast]; linarith)⟩,
            by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
      obtain ⟨a_n, b_n, hab_n, hbH_n, hTS_Ioc, _⟩ := TSset_eq_Ioc hlo0 hlohi hhi_h true false
      have hPV_eq : (∑ m ∈ J, betaV z (n - m) * w m) = PVminus z n a_n b_n := by
        unfold PVminus
        rw [← hTS_Ioc, hTS_J]
        rw [Finset.sum_image (fun m1 hm1 m2 hm2 he => by
          have h1 : m1 ≤ n := by
            have : m1 ≤ B_m := (Finset.mem_Icc.mp hm1).2
            omega
          have h2 : m2 ≤ n := by
            have : m2 ≤ B_m := (Finset.mem_Icc.mp hm2).2
            omega
          omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmn : m ≤ n := by have := (Finset.mem_Icc.mp hm).2; omega
        rw [Nat.sub_sub_self hmn]
      have hR_eq : (∑ t ∈ TSset h lo hi true false, w t * w (n - t)) = Rminus n a_n b_n := by
        rw [hTS_Ioc]; rfl
      rw [hPV_eq]
      have hnotB : n ∉ BadB := fun h => hnot (Finset.mem_union_left _ h)
      have hnotAD : n ∉ BadAD := fun h => hnot (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hnot76 : n ∉ Bad76 := fun h => hnot (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      have h1 : |Rminus n a_n b_n - y * S n| ≤ η * h := by
        by_contra hbad
        push Not at hbad
        apply hnotB
        refine Finset.mem_filter.mpr ⟨hnI, heven, lo, hi, true, false, hlo0, hlohi, hhi_h, ?_⟩
        rw [hR_eq, show hi - lo = y by dsimp [lo, hi, M]; ring]
        exact hbad
      have h2 : |Rminus n a_n b_n - PVminus z n a_n b_n| ≤ C_AD * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
        by_contra hbad
        push Not at hbad
        exact hnotAD (Finset.mem_filter.mpr ⟨hnI, a_n, b_n, hab_n, hbH_n, hbad⟩)
      have h3 : |y * S n - y * SV z n| ≤ 8 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h76_ok : S n * (sigmaZ z n + 1 / (z : ℝ)) ≤ (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
          by_contra hbad
          push Not at hbad
          exact hnot76 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnI, heven⟩, hbad⟩)
        have hnpos : 0 < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
        have hdiff := (abs_SV_sub_S_le hz8 heven hnpos).1
        rw [← mul_sub, abs_mul, abs_of_pos hy0]
        have hS0 : 0 ≤ S n := by
          rw [S_eq_two_C2_singular]; have := CentralSelberg.singular_one_le n; have := C2_pos; positivity
        have hsig0 : 0 ≤ sigmaZ z n := Finset.sum_nonneg fun _ _ => by positivity
        have h8 : |S n - SV z n| ≤ 8 * S n * (sigmaZ z n + 1 / (z : ℝ)) := by
          refine hdiff.trans ?_
          have h48 : 4 * sigmaZ z n + 8 / (z : ℝ) ≤ 8 * (sigmaZ z n + 1 / (z : ℝ)) := by
            have h8z : 8 * (sigmaZ z n + 1 / (z : ℝ)) = 8 * sigmaZ z n + 8 / (z : ℝ) := by ring
            linarith only [hsig0, h8z]
          nlinarith only [hS0, h48]
        calc
          y * |S n - SV z n| ≤ h * (8 * S n * (sigmaZ z n + 1 / (z : ℝ))) :=
            mul_le_mul (by linarith only [hy_h2, hhpos]) h8 (abs_nonneg _) hhpos.le
          _ = 8 * h * (S n * (sigmaZ z n + 1 / (z : ℝ))) := by ring
          _ ≤ 8 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
      have htri : |PVminus z n a_n b_n - y * SV z n| ≤
          |PVminus z n a_n b_n - Rminus n a_n b_n| + |Rminus n a_n b_n - y * S n| + |y * S n - y * SV z n| := by
        have t1 := abs_sub_le (PVminus z n a_n b_n) (Rminus n a_n b_n) (y * SV z n)
        have t2 := abs_sub_le (Rminus n a_n b_n) (y * S n) (y * SV z n)
        linarith only [t1, t2]
      rw [abs_sub_comm (PVminus z n a_n b_n) (Rminus n a_n b_n)] at htri
      linarith only [htri, h1, h2, h3]
    have hbad_pt : ∀ n ∈ Nset,
        |(∑ m ∈ J, betaV z (n - m) * w m) - y * SV z n| ≤ Cbad * (z : ℝ) ^ (1 / 20 : ℝ) * h := by
      intro n _
      have hnn1 : 0 ≤ ∑ m ∈ J, betaV z (n - m) * w m :=
        Finset.sum_nonneg fun m _ => mul_nonneg (betaV_nonneg _ _) (w_nonneg _)
      have hnn2 : 0 ≤ y * SV z n := mul_nonneg hy0.le (SV_nonneg z n)
      have h1 : (∑ m ∈ J, betaV z (n - m) * w m) ≤
          (Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ)) * ((800 / θ + 1) * h) := by
        calc
          ∑ m ∈ J, betaV z (n - m) * w m
            ≤ ∑ m ∈ J, ((V z : ℝ) / ((V z).totient : ℝ)) * w m :=
              Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (betaV_le_ratio z _) (w_nonneg m)
          _ = ((V z : ℝ) / ((V z).totient : ℝ)) * ∑ m ∈ J, w m := (Finset.mul_sum ..).symm
          _ ≤ (Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ)) * ((800 / θ + 1) * h) :=
              mul_le_mul (wheel_ratio_le (by omega)) hJ_sum_le
                (Finset.sum_nonneg fun _ _ => w_nonneg _) (by positivity)
      have h2 : y * SV z n ≤ (Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ)) * h := by
        calc
          y * SV z n ≤ h * ((V z : ℝ) / ((V z).totient : ℝ)) :=
            mul_le_mul (by linarith) (SV_le_ratio z n) (SV_nonneg z n) hhpos.le
          _ ≤ h * (Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ)) := by
            gcongr; exact wheel_ratio_le (by omega)
          _ = _ := by ring
      have hsum : (Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ)) * ((800 / θ + 1) * h) +
          (Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ)) * h = Cbad * (z : ℝ) ^ (1 / 20 : ℝ) * h := by
        dsimp [Cbad]; ring
      rw [abs_le]
      constructor <;> linarith
    have hsum_diff : |(∑ n ∈ Nset, ∑ m ∈ J, betaV z (n - m) * w m) - (∑ n ∈ Nset, y * SV z n)| ≤
        ((η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) +
          (η + C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
            (Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) * h ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not Nset (fun n => n ∈ BadAll)]
      have hbad_sum : (∑ n ∈ Nset.filter (fun n => n ∈ BadAll),
            |(∑ m ∈ J, betaV z (n - m) * w m) - y * SV z n|) ≤
          (BadAll.card : ℝ) * (Cbad * (z : ℝ) ^ (1 / 20 : ℝ) * h) := by
        calc
          ∑ n ∈ Nset.filter (fun n => n ∈ BadAll), |(∑ m ∈ J, betaV z (n - m) * w m) - y * SV z n|
            ≤ ∑ _n ∈ Nset.filter (fun n => n ∈ BadAll), (Cbad * (z : ℝ) ^ (1 / 20 : ℝ) * h) :=
              Finset.sum_le_sum fun n hn => hbad_pt n (Finset.mem_filter.mp hn).1
          _ = ((Nset.filter (fun n => n ∈ BadAll)).card : ℝ) * (Cbad * (z : ℝ) ^ (1 / 20 : ℝ) * h) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (BadAll.card : ℝ) * (Cbad * (z : ℝ) ^ (1 / 20 : ℝ) * h) := by
              gcongr
              exact fun n hn => (Finset.mem_filter.mp hn).2
      have hgood_sum : (∑ n ∈ Nset.filter (fun n => n ∉ BadAll),
            |(∑ m ∈ J, betaV z (n - m) * w m) - y * SV z n|) ≤
          h * ((η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) * h) := by
        calc
          ∑ n ∈ Nset.filter (fun n => n ∉ BadAll), |(∑ m ∈ J, betaV z (n - m) * w m) - y * SV z n|
            ≤ ∑ _n ∈ Nset.filter (fun n => n ∉ BadAll),
                ((η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) * h) :=
              Finset.sum_le_sum fun n hn =>
                hgood_pt n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
          _ = ((Nset.filter (fun n => n ∉ BadAll)).card : ℝ) *
                ((η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) * h) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ h * ((η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) * h) := by
              gcongr
              exact (Nat.cast_le.mpr ((Finset.card_filter_le Nset _).trans
                (Finset.card_filter_le (Finset.Icc A_n B_n) _))).trans hLN_le
      have hbad_sum2 : (BadAll.card : ℝ) * (Cbad * (z : ℝ) ^ (1 / 20 : ℝ) * h) ≤
          ((η + C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) * h) *
            (Cbad * (z : ℝ) ^ (1 / 20 : ℝ) * h) :=
        mul_le_mul_of_nonneg_right hBadAll_card (by positivity)
      linarith only [hbad_sum, hgood_sum, hbad_sum2]
    -- Compare with main terms
    have hPV_sum := sum_PVminus_over_Nset (by omega : 2 ≤ z) hq0 hqV τ A_n B_n A_m B_m hAm_gtV hBm_lt_An
    have hSV_sum := sum_SV_Icc_mod_error (by omega : 2 ≤ z) hq0 hqV τ A_n B_n
    have hSV_y : |(∑ n ∈ Nset, y * SV z n) - y * ((LN / (q : ℝ)) * Sq q τ)| ≤ 2 * (V z : ℝ) ^ 2 * h := by
      rw [← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_pos hy0]
      calc
        y * |(∑ n ∈ Nset, SV z n) - (LN / (q : ℝ)) * Sq q τ|
          ≤ h * (2 * (V z : ℝ) ^ 2) := mul_le_mul (by linarith) hSV_sum (abs_nonneg _) hhpos.le
        _ = 2 * (V z : ℝ) ^ 2 * h := by ring
    have hPV_err : |(∑ n ∈ Nset, ∑ m ∈ J, betaV z (n - m) * w m) -
        (LN / (q.totient : ℝ)) * ∑ a ∈ goldbachUnitSet q τ, TV q A_m B_m a| ≤
        (V z : ℝ) ^ 2 * ((800 / θ + 1) * h) :=
      hPV_sum.trans (mul_le_mul_of_nonneg_left hJ_sum_le (sq_nonneg _))
    have hmain_comb : (LN / (q.totient : ℝ)) * (∑ a ∈ goldbachUnitSet q τ, TV q A_m B_m a) -
        y * ((LN / (q : ℝ)) * Sq q τ) = (LN / (q.totient : ℝ)) * ∑ a ∈ goldbachUnitSet q τ, ξ a := by
      have hSq_eq : y * ((LN / (q : ℝ)) * Sq q τ) =
          (LN / (q.totient : ℝ)) * ∑ _a ∈ goldbachUnitSet q τ, (y / (q.totient : ℝ)) := by
        unfold Sq
        rw [Finset.sum_const, nsmul_eq_mul, ← goldbachCoprimeCount_eq_card]
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
        have hφR : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
        field_simp [hqR, hφR]
      rw [hSq_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    have hmain_bound : (LN / (q.totient : ℝ)) * |∑ a ∈ goldbachUnitSet q τ, ξ a| ≤
        ((η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) +
          (η + C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
            (Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) * h ^ 2 +
        (V z : ℝ) ^ 2 * (800 / θ + 3) * h := by
      have htri : |(LN / (q.totient : ℝ)) * ∑ a ∈ goldbachUnitSet q τ, ξ a| ≤
          |(LN / (q.totient : ℝ)) * ∑ a ∈ goldbachUnitSet q τ, TV q A_m B_m a -
            ∑ n ∈ Nset, ∑ m ∈ J, betaV z (n - m) * w m| +
          |(∑ n ∈ Nset, ∑ m ∈ J, betaV z (n - m) * w m) - ∑ n ∈ Nset, y * SV z n| +
          |(∑ n ∈ Nset, y * SV z n) - y * ((LN / (q : ℝ)) * Sq q τ)| := by
        rw [← hmain_comb]
        have t1 := abs_sub_le ((LN / (q.totient : ℝ)) * ∑ a ∈ goldbachUnitSet q τ, TV q A_m B_m a)
          (∑ n ∈ Nset, ∑ m ∈ J, betaV z (n - m) * w m) (y * ((LN / (q : ℝ)) * Sq q τ))
        have t2 := abs_sub_le (∑ n ∈ Nset, ∑ m ∈ J, betaV z (n - m) * w m)
          (∑ n ∈ Nset, y * SV z n) (y * ((LN / (q : ℝ)) * Sq q τ))
        linarith only [t1, t2]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ LN / (q.totient : ℝ))] at htri
      rw [abs_sub_comm ((LN / (q.totient : ℝ)) * ∑ a ∈ goldbachUnitSet q τ, TV q A_m B_m a)] at htri
      linarith only [htri, hPV_err, hsum_diff, hSV_y]
    have hqφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hLN_pos : 0 < LN / (q.totient : ℝ) := div_pos (by linarith) hqφpos
    have hdiv_step : |∑ a ∈ goldbachUnitSet q τ, ξ a| ≤
        (4 * (q.totient : ℝ) / h) *
          (((η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) +
            (η + C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
              (Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) * h ^ 2 +
          (V z : ℝ) ^ 2 * (800 / θ + 3) * h) := by
      have hlow : (h / (4 * (q.totient : ℝ))) * |∑ a ∈ goldbachUnitSet q τ, ξ a| ≤
          (LN / (q.totient : ℝ)) * |∑ a ∈ goldbachUnitSet q τ, ξ a| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [div_le_div_iff₀ (by positivity) hqφpos]
        nlinarith only [hLN_ge, hqφpos]
      have hcomb := hlow.trans hmain_bound
      have hm := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 4 * (q.totient : ℝ) / h by positivity)
      have hcancel : (4 * (q.totient : ℝ) / h) * (h / (4 * (q.totient : ℝ))) = 1 := by
        field_simp [hhpos.ne', hqφpos.ne']
      linarith [show (4 * (q.totient : ℝ) / h) * ((h / (4 * (q.totient : ℝ))) * |∑ a ∈ goldbachUnitSet q τ, ξ a|) =
        |∑ a ∈ goldbachUnitSet q τ, ξ a| by rw [← mul_assoc, hcancel, one_mul]]
    refine hdiv_step.trans ?_
    have hsimp : (4 * (q.totient : ℝ) / h) *
        (((η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) +
          (η + C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
            (Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) * h ^ 2 +
        (V z : ℝ) ^ 2 * (800 / θ + 3) * h) =
        4 * (q.totient : ℝ) *
          (((η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) +
            (η + C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
              (Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) * h + (V z : ℝ) ^ 2 * (800 / θ + 3)) := by
      field_simp [hhpos.ne']
    rw [hsimp]
    dsimp [Bsys]
    have hcoeff_nn : 0 ≤ (η + C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ))) +
        (η + C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
          (Cbad * (z : ℝ) ^ (1 / 20 : ℝ)) := by positivity
    have hV_nn : 0 ≤ (V z : ℝ) ^ 2 * (800 / θ + 3) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hh_le_2xθ hcoeff_nn
    nlinarith only [h1, hV_nn, hqφpos]
  have hinv := linear_system_inversion q hq2 hsq ξ Bsys hBsys_nonneg hsys
    (b : ZMod q) ((isUnit_intCast_zmod_iff b).mpr hb)
  have hξb_eq : ξ (b : ZMod q) =
      (∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y))).filter
        (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) - y / (q.totient : ℝ) := by
    dsimp [ξ, TV, A_m, B_m]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, dvd_sub_iff_zmod_eq]
  rw [← hξb_eq]
  refine hinv.trans ?_
  have hBsys_split : (2 : ℝ) ^ q.primeFactors.card * Bsys =
      Klin * (C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
          (Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) * x ^ θ +
      Klin * (η * (1 + Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) * x ^ θ + C_Verr := by
    dsimp [Bsys, Klin, C_Verr]; ring
  rw [hBsys_split]
  have hxθ_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hterm1 : Klin * (C_AD * (z : ℝ) ^ (-(1 / 5 : ℝ)) + 8 * (z : ℝ) ^ (-(1 / 2 : ℝ)) +
      (C_AD * (z : ℝ) ^ (-(1 / 4 : ℝ)) + 100 * Real.exp 18 * (z : ℝ) ^ (-(1 / 2 : ℝ))) *
        (Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) * x ^ θ ≤ (ε / 3) * x ^ θ :=
    mul_le_mul_of_nonneg_right hz_bound hxθ_pos.le
  have hterm2 : Klin * (η * (1 + Cbad * (z : ℝ) ^ (1 / 20 : ℝ))) * x ^ θ = (ε / 3) * x ^ θ := by
    dsimp [η]
    have hden : Klin * (1 + Cbad * (z : ℝ) ^ (1 / 20 : ℝ)) ≠ 0 := by positivity
    field_simp [hden]
  have hterm3 : C_Verr ≤ (ε / 3) * x ^ θ := by
    have hx_big : 3 * C_Verr / ε ≤ x ^ θ := by
      have := (le_max_right 32 (3 * C_Verr / ε + 1)).trans hxθ_big
      linarith
    have hm := (div_le_iff₀ hε).mp hx_big
    linarith
  linarith

theorem BProp_implies_AProp_even {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : BProp θ)
    (q : ℕ) (hq2 : 2 ∣ q) (hsq : Squarefree q) (b : ℤ) (hb : Nat.Coprime b.natAbs q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x0 : ℝ, 16 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, 0 < y → y ≤ x ^ θ →
      |(∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y))).filter
          (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) - y / (q.totient : ℝ)| ≤ ε * x ^ θ := by
  obtain ⟨x1, hx1_16, hhalf⟩ := BProp_implies_AProp_even_half hθ0 hθ1 hB q hq2 hsq b hb (ε / 4) (by linarith)
  have hrat : Tendsto (fun x : ℝ => x ^ θ / x) atTop (nhds 0) := by
    have ht := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - θ by linarith)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub hx, Real.rpow_one]
  obtain ⟨x2, hx2⟩ := eventually_atTop.mp (hrat.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨max x1 (max x2 16), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro x hx y hy0 hyx
  have hx_x1 : x1 ≤ x := (le_max_left _ _).trans hx
  have hx_x2 : x2 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx16 : 16 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hxpos : 0 < x := by linarith
  have hxθ_le_x : x ^ θ ≤ x := by
    have : x ^ θ / x < 1 := hx2 x hx_x2
    exact ((div_lt_one hxpos).mp this).le
  let y1 : ℝ := y / 2
  let x' : ℝ := x + y1
  have hy1_pos : 0 < y1 := by dsimp [y1]; linarith
  have hy1_half : y1 ≤ x ^ θ / 2 := by dsimp [y1]; linarith
  have hx'_ge : x1 ≤ x' := hx_x1.trans (by dsimp [x']; linarith)
  have hy1_x' : y1 ≤ x' ^ θ / 2 :=
    hy1_half.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow hxpos.le (by dsimp [x']; linarith) hθ0.le) (by norm_num))
  have hx'_le_2x : x' ≤ 2 * x := by dsimp [x', y1]; linarith
  have hx'θ_le : x' ^ θ ≤ 2 * x ^ θ := by
    have h1 : x' ^ θ ≤ (2 * x) ^ θ := Real.rpow_le_rpow (by linarith) hx'_le_2x hθ0.le
    rw [Real.mul_rpow (by norm_num) hxpos.le] at h1
    have h2 : (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
    rw [Real.rpow_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hxpos.le θ)
    linarith
  have h1 := hhalf x hx_x1 y1 hy1_pos hy1_half
  have h2 := hhalf x' hx'_ge y1 hy1_pos hy1_x'
  have hsplit : Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y)) =
      Finset.Icc (Nat.floor x + 1) (Nat.floor x') ∪ Finset.Icc (Nat.floor x' + 1) (Nat.floor (x' + y1)) := by
    have hxx' : Nat.floor x ≤ Nat.floor x' := Nat.floor_mono (by dsimp [x']; linarith)
    have hx'xy : Nat.floor x' ≤ Nat.floor (x + y) := Nat.floor_mono (by dsimp [x', y1]; linarith)
    have hxy : x' + y1 = x + y := by dsimp [x', y1]; ring
    rw [hxy]
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (Nat.floor x + 1) (Nat.floor x'))
      (Finset.Icc (Nat.floor x' + 1) (Nat.floor (x' + y1))) := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.filter_union,
    Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hy_split : y / (q.totient : ℝ) = y1 / (q.totient : ℝ) + y1 / (q.totient : ℝ) := by
    dsimp [y1]; ring
  rw [hy_split]
  have hrew : (∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor x')).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) +
      (∑ m ∈ (Finset.Icc (Nat.floor x' + 1) (Nat.floor (x' + y1))).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) -
      (y1 / (q.totient : ℝ) + y1 / (q.totient : ℝ)) =
      ((∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor x')).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) -
        y1 / (q.totient : ℝ)) +
      ((∑ m ∈ (Finset.Icc (Nat.floor x' + 1) (Nat.floor (x' + y1))).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) -
        y1 / (q.totient : ℝ)) := by ring
  rw [hrew]
  have h2' : ε / 4 * x' ^ θ ≤ ε / 2 * x ^ θ := by nlinarith
  have hxθ0 : 0 ≤ x ^ θ := Real.rpow_nonneg hxpos.le θ
  have h1' : |(∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor x')).filter
      (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) - y1 / (q.totient : ℝ)| ≤ ε / 4 * x ^ θ := h1
  exact (abs_add_le _ _).trans (by nlinarith only [h1', h2, h2', hxθ0, hε])

theorem BProp_implies_AProp {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : BProp θ) : AProp θ := by
  intro q hq1 hsq b hb ε hε
  by_cases hq2 : 2 ∣ q
  · obtain ⟨x0, _, hx⟩ := BProp_implies_AProp_even hθ0 hθ1 hB q hq2 hsq b hb ε hε
    exact ⟨x0, hx⟩
  · have hcop2q : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr hq2
    have hsq2q : Squarefree (2 * q) := (Nat.squarefree_mul hcop2q).mpr ⟨Nat.prime_two.squarefree, hsq⟩
    let b' : ℤ := if Even b then b + (q : ℤ) else b
    have hodd_b' : ¬ (2 : ℤ) ∣ b' := by
      dsimp [b']
      by_cases he : Even b
      · rw [ite_eq_left he]
        intro h2
        obtain ⟨k, hk⟩ := he
        have h2b : (2 : ℤ) ∣ b := ⟨k, by omega⟩
        have h2qZ : (2 : ℤ) ∣ (q : ℤ) := (dvd_add_right h2b).mp h2
        exact hq2 (Int.ofNat_dvd.mp h2qZ)
      · rw [ite_eq_right he]
        intro ⟨k, hk⟩
        exact he ⟨k, by omega⟩
    have hcop_b'2 : Nat.Coprime b'.natAbs 2 := by
      rw [Nat.coprime_comm]
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      intro h2
      exact hodd_b' (Int.ofNat_dvd_left.mpr h2)
    have hcop_b'q : Nat.Coprime b'.natAbs q := by
      have : NeZero q := ⟨hsq.ne_zero⟩
      rw [← isUnit_intCast_zmod_iff]
      have hcast : (b' : ZMod q) = (b : ZMod q) := by
        dsimp [b']; split_ifs <;> simp
      rw [hcast]
      exact (isUnit_intCast_zmod_iff b).mpr hb
    have hcop_b'2q : Nat.Coprime b'.natAbs (2 * q) := hcop_b'2.mul_right hcop_b'q
    have htot2q : (2 * q).totient = q.totient := by
      rw [Nat.totient_mul hcop2q, Nat.totient_two, one_mul]
    obtain ⟨x0, hx0_16, h2q⟩ := BProp_implies_AProp_even hθ0 hθ1 hB (2 * q) (dvd_mul_right 2 q)
      hsq2q b' hcop_b'2q ε hε
    refine ⟨max x0 16, ?_⟩
    intro x hx y hy0 hyx
    have hx_x0 : x0 ≤ x := (le_max_left _ _).trans hx
    have hx16 : 16 ≤ x := (le_max_right _ _).trans hx
    have hres := h2q x hx_x0 y hy0 hyx
    rw [htot2q] at hres
    have hsum_eq :
        (∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y))).filter
          (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) =
        ∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y))).filter
          (fun m : ℕ => ((2 * q : ℕ) : ℤ) ∣ (m : ℤ) - b'), w m := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm16 : 16 ≤ m := by
        have hfl : 16 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
        have hmlo := (Finset.mem_Icc.mp hm).1
        omega
      by_cases hpr : Nat.Prime m
      · have hmodd : ¬ (2 : ℤ) ∣ (m : ℤ) := by
          intro h2
          have h2m : 2 ∣ m := Int.ofNat_dvd.mp h2
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2m
          omega
        have h2diff : (2 : ℤ) ∣ (m : ℤ) - b' := by
          have h1 : (m : ℤ) % 2 = 1 := by omega
          have h2 : b' % 2 = 1 := by omega
          omega
        have hqdiff : (q : ℤ) ∣ (m : ℤ) - b ↔ (q : ℤ) ∣ (m : ℤ) - b' := by
          dsimp [b']
          split_ifs
          · rw [show (m : ℤ) - (b + (q : ℤ)) = ((m : ℤ) - b) - (q : ℤ) by ring]
            exact (dvd_sub_left (dvd_refl (q : ℤ))).symm
          · rfl
        have hiff : (q : ℤ) ∣ (m : ℤ) - b ↔ ((2 * q : ℕ) : ℤ) ∣ (m : ℤ) - b' := by
          rw [hqdiff, Nat.cast_mul, Nat.cast_ofNat]
          constructor
          · intro hqd
            exact (Int.isCoprime_iff_nat_coprime.mpr
              (by simpa using hcop2q : (2 : ℤ).natAbs.Coprime (q : ℤ).natAbs)).mul_dvd h2diff hqd
          · intro h2qd
            exact (dvd_mul_left (q : ℤ) 2).trans h2qd
        by_cases h1 : (q : ℤ) ∣ (m : ℤ) - b
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h))]
      · simp [w, hpr]
    rw [hsum_eq]
    exact hres

end
end KcDev.Main

theorem Conjectures.Goldbach.KcDeviationComparisonEquivalence : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ θ : ℝ, 0 < θ → θ < 1 → ((∀ (q : ℕ), 1 ≤ q → Squarefree q → ∀ (b : ℤ), Nat.Coprime b.natAbs q → ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, 0 < y → y ≤ x ^ θ → |(∑ m ∈ (Finset.Icc (Nat.floor x + 1) (Nat.floor (x + y))).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - b), w m) - y / (Nat.totient q : ℝ)| ≤ ε * x ^ θ) ↔ (∀ η : ℝ, 0 < η → ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → let h := M ^ θ; (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ => Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); |(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > η * h))).card : ℝ) ≤ η * h))) := by
  classical
  intro w' twin' C2' S' θ hθ0 hθ1
  have hw : w' = KcDev.SingularWheel.w := by
    funext p; by_cases hp : Nat.Prime p <;> simp [w', KcDev.SingularWheel.w, hp]
  have htwin : twin' = KcDev.SingularWheel.twin := by
    funext p; by_cases hp : Nat.Prime p ∧ 2 < p <;> simp [twin', KcDev.SingularWheel.twin, hp]
  have hC2 : C2' = KcDev.SingularWheel.C2 := by
    dsimp only [C2', KcDev.SingularWheel.C2]; rw [htwin]
  have hS : S' = KcDev.SingularWheel.S := by
    funext n; dsimp only [S', KcDev.SingularWheel.S]; rw [hC2]
  have hiff : KcDev.Main.AProp θ ↔ KcDev.Main.BProp θ :=
    ⟨KcDev.Main.AProp_implies_BProp hθ0 hθ1, KcDev.Main.BProp_implies_AProp hθ0 hθ1⟩
  dsimp only [KcDev.Main.AProp, KcDev.Main.BProp, KcDev.Main.TSset] at hiff
  rw [hw, hS]
  dsimp only
  convert hiff
  apply Finset.filter_congr
  intro n _
  refine and_congr_right fun _ => exists_congr fun lo => exists_congr fun hi =>
    exists_congr fun lc => exists_congr fun rc =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine iff_of_eq (congrArg
    (fun s : Finset ℕ => |(∑ t ∈ s, KcDev.SingularWheel.w t * KcDev.SingularWheel.w (n - t)) -
      (hi - lo) * KcDev.SingularWheel.S n| > _) ?_)
  apply Finset.filter_congr
  intro _ _
  rfl
