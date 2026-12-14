import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore_P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical Topology

open Complex MeasureTheory Set Filter ArithmeticFunction

noncomputable section

theorem SW18_eq_pow : SW18 = (10 : ℤ) ^ 18 := by decide

theorem SW18_pos : (0 : ℤ) < SW18 := by decide

theorem SW18_real_pos : (0 : ℝ) < (SW18 : ℝ) := by exact_mod_cast SW18_pos

theorem SW18_real_eq_pow : (SW18 : ℝ) = (10 : ℝ) ^ (18 : ℕ) := by norm_num [SW18]

theorem SW18_NAT_eq : (SW18_NAT : ℤ) = SW18 := by decide

theorem SW22_eq_pow : SW22 = (10 : ℤ) ^ 22 := by decide

theorem SW22_pos : (0 : ℤ) < SW22 := by decide

theorem SW22_real_pos : (0 : ℝ) < (SW22 : ℝ) := by exact_mod_cast SW22_pos

theorem SW22_real_eq_pow : (SW22 : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by norm_num [SW22]

theorem SW28_eq_pow : SW28 = (10 : ℤ) ^ 28 := by decide

theorem SW28_pos : (0 : ℤ) < SW28 := by decide

theorem SW28_real_pos : (0 : ℝ) < (SW28 : ℝ) := by exact_mod_cast SW28_pos

theorem SW28_real_eq_pow : (SW28 : ℝ) = (10 : ℝ) ^ (28 : ℕ) := by norm_num [SW28]

theorem SW28_NAT_eq : (SW28_NAT : ℤ) = SW28 := by decide

theorem SW28_eq_SCALE_mul_SW18 : SW28 = SCALE * SW18 := by decide

theorem SW18_TO_10_eq : SW18_TO_10 = (10 : ℤ) ^ 8 := by decide

theorem SW18_TO_10_pos : (0 : ℤ) < SW18_TO_10 := by decide

theorem SW18_eq_SCALE_mul : SW18 = SCALE * SW18_TO_10 := by decide

theorem SW_PREC_eq_pow : (SW_PREC : ℤ) = (10 : ℤ) ^ 22 := by decide

theorem SW_PREC_pos : 0 < SW_PREC := by decide

theorem SW_PREC_eq_SW22 : (SW_PREC : ℤ) = SW22 := by decide

private theorem swPow10Int_go_eq : ∀ (fuel : ℕ) (base acc : ℤ) (e : ℕ),
    e < 2 ^ fuel → swPow10Int.go fuel base acc e = acc * base ^ e
  | 0, base, acc, e, he => by
    have : e = 0 := by simp at he; lia
    subst this; simp [swPow10Int.go]
  | f + 1, base, acc, e, he => by
    unfold swPow10Int.go
    by_cases h0 : e = 0
    · subst h0; simp
    · have h0b : (e == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ f := by
        have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        lia
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [swPow10Int_go_eq f (base * base) (acc * base) (e / 2) hhalf]
        have heq : e = 2 * (e / 2) + 1 := by lia
        conv_rhs => rw [heq]
        rw [pow_add, pow_one, pow_mul, mul_pow]
        ring
      · have hne : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [swPow10Int_go_eq f (base * base) acc (e / 2) hhalf]
        have heq : e = 2 * (e / 2) := by lia
        conv_rhs => rw [heq]
        rw [pow_mul, sq]

theorem swPow10Int_eq {n : ℕ} (hn : n < 2 ^ 64) : swPow10Int n = (10 : ℤ) ^ n := by
  unfold swPow10Int
  rw [swPow10Int_go_eq 64 10 1 n hn, one_mul]

theorem swPow10Int_real {n : ℕ} (hn : n < 2 ^ 64) : (swPow10Int n : ℝ) = (10 : ℝ) ^ n := by
  rw [swPow10Int_eq hn]; push_cast; rfl

theorem swPow10Int_pos {n : ℕ} (hn : n < 2 ^ 64) : (0 : ℤ) < swPow10Int n := by
  rw [swPow10Int_eq hn]; positivity

theorem swCeilDivN_le {n d : ℕ} (hd : 0 < d) : (n : ℝ) / (d : ℝ) ≤ (swCeilDivN n d : ℝ) := by
  unfold swCeilDivN
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdR]
  have hnat : n ≤ ((n + d - 1) / d) * d := by
    have hdiv := Nat.div_add_mod (n + d - 1) d
    have hmod := Nat.mod_lt (n + d - 1) hd
    lia
  exact_mod_cast hnat

namespace RatQ

def val (a : RatQ) : ℝ := (a.num : ℝ) / (a.den : ℝ)

def WF (a : RatQ) : Prop := 0 < a.den

theorem ofNat_wf (n : ℕ) : (ofNat n).WF := by simp [ofNat, WF]

theorem ofNat_val (n : ℕ) : (ofNat n).val = (n : ℝ) := by simp [ofNat, val]

theorem ofInt_wf (n : ℤ) : (ofInt n).WF := by simp [ofInt, WF]

theorem ofInt_val (n : ℤ) : (ofInt n).val = (n : ℝ) := by simp [ofInt, val]

theorem mkRed_wf (n : ℤ) (d : ℕ) : (mkRed n d).WF := by
  unfold mkRed WF
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte]
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    set g := Nat.gcd n.natAbs d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd_pos
    have hg_le : g ≤ d := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right n.natAbs d)
    split_ifs with hle
    · exact hd_pos
    · exact Nat.div_pos hg_le hg_pos

theorem mkRed_val (n : ℤ) {d : ℕ} (hd : 0 < d) : (mkRed n d).val = (n : ℝ) / (d : ℝ) := by
  unfold mkRed val
  simp only [beq_false_of_ne hd.ne', Bool.false_eq_true, ↓reduceIte]
  set g := Nat.gcd n.natAbs d
  split_ifs with hle
  · rfl
  · have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
    have hg_dvd_n : (g : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left n.natAbs d)
    have hn_eq : (n / (g : ℤ) : ℤ) * (g : ℤ) = n := Int.ediv_mul_cancel hg_dvd_n
    have hd_eq : (d / g) * g = d := Nat.div_mul_cancel hg_dvd_d
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hdgR : ((d / g : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos).ne'
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hnR : ((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
    have hdR' : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq
    rw [div_eq_div_iff hdgR hdR]
    calc ((n / (g : ℤ) : ℤ) : ℝ) * (d : ℝ)
        = ((n / (g : ℤ) : ℤ) : ℝ) * (((d / g : ℕ) : ℝ) * (g : ℝ)) := by rw [hdR']
      _ = (((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ)) * ((d / g : ℕ) : ℝ) := by ring
      _ = (n : ℝ) * ((d / g : ℕ) : ℝ) := by rw [hnR]

theorem add_wf (a b : RatQ) : (a.add b).WF := mkRed_wf _ _

theorem sub_wf (a b : RatQ) : (a.sub b).WF := mkRed_wf _ _

theorem mul_wf (a b : RatQ) : (a.mul b).WF := mkRed_wf _ _

theorem div_wf (a b : RatQ) : (a.div b).WF := by
  unfold div; split_ifs <;> first | exact mkRed_wf _ _ | exact one_pos

theorem add_val {a b : RatQ} (ha : a.WF) (hb : b.WF) : (a.add b).val = a.val + b.val := by
  unfold add; rw [mkRed_val _ (mul_pos ha hb)]; unfold val
  have haR : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbR : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; field_simp [haR, hbR]

theorem sub_val {a b : RatQ} (ha : a.WF) (hb : b.WF) : (a.sub b).val = a.val - b.val := by
  unfold sub; rw [mkRed_val _ (mul_pos ha hb)]; unfold val
  have haR : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbR : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; field_simp [haR, hbR]

theorem mul_val {a b : RatQ} (ha : a.WF) (hb : b.WF) : (a.mul b).val = a.val * b.val := by
  unfold mul; rw [mkRed_val _ (mul_pos ha hb)]; unfold val
  push_cast; rw [mul_div_mul_comm]

theorem div_val {a b : RatQ} (ha : a.WF) (hb : b.WF) (hb0 : b.num ≠ 0) :
    (a.div b).val = a.val / b.val := by
  unfold div
  have haR : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbR : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hbnR : (b.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  split_ifs with hp hn
  · have hpos : 0 < b.num.toNat := by lia
    rw [mkRed_val _ (mul_pos ha hpos)]
    unfold val
    have hto : (b.num.toNat : ℤ) = b.num := Int.toNat_of_nonneg hp.le
    have htoR : (b.num.toNat : ℝ) = (b.num : ℝ) := by exact_mod_cast hto
    push_cast; rw [htoR]; field_simp [haR, hbR, hbnR]
  · have hpos : 0 < b.num.natAbs := Int.natAbs_pos.mpr hb0
    rw [mkRed_val _ (mul_pos ha hpos)]
    unfold val
    have habs : ((b.num.natAbs : ℕ) : ℤ) = -b.num := by lia
    have habsR : (b.num.natAbs : ℝ) = -(b.num : ℝ) := by
      have h' : (((b.num.natAbs : ℕ) : ℤ) : ℝ) = ((-b.num : ℤ) : ℝ) := by exact_mod_cast habs
      simpa using h'
    push_cast; rw [habsR]; field_simp [haR, hbR, hbnR]
  · exact absurd (by lia : b.num = 0) hb0

theorem isPos_iff {a : RatQ} : a.isPos = true ↔ 0 < a.num ∧ a.WF := by
  unfold isPos WF
  simp only [Bool.and_eq_true, bltInt_eq, decide_eq_true_eq, Nat.ble_eq]
  lia

theorem isPos_val {a : RatQ} (h : a.isPos = true) : 0 < a.val := by
  obtain ⟨hnum, hden⟩ := isPos_iff.mp h
  unfold val; exact div_pos (by exact_mod_cast hnum) (Nat.cast_pos.mpr hden)

theorem isNonneg_iff {a : RatQ} : a.isNonneg = true ↔ 0 ≤ a.num ∧ a.WF := by
  unfold isNonneg WF
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq, Nat.ble_eq]
  lia

theorem isNonneg_val {a : RatQ} (h : a.isNonneg = true) : 0 ≤ a.val := by
  obtain ⟨hnum, hden⟩ := isNonneg_iff.mp h
  unfold val; exact div_nonneg (by exact_mod_cast hnum) (Nat.cast_nonneg _)

theorem le_iff {a b : RatQ} (ha : a.WF) (hb : b.WF) : a.le b = true ↔ a.val ≤ b.val := by
  unfold le val
  rw [bleInt_eq, decide_eq_true_eq, div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  exact_mod_cast Iff.rfl

theorem lt_iff {a b : RatQ} (ha : a.WF) (hb : b.WF) : a.lt b = true ↔ a.val < b.val := by
  unfold lt val
  rw [bltInt_eq, decide_eq_true_eq, div_lt_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  exact_mod_cast Iff.rfl

theorem to18Lo_le {a : RatQ} (ha : a.WF) : (a.to18Lo : ℝ) / (SW18 : ℝ) ≤ a.val := by
  unfold to18Lo val
  simp only [beq_false_of_ne ha.ne', Bool.false_eq_true, ↓reduceIte]
  have haZ : (0 : ℤ) < (a.den : ℤ) := Int.natCast_pos.mpr ha
  have h1 := ediv_real_le (a.num * SW18) haZ
  push_cast at h1
  rw [div_le_iff₀ SW18_real_pos]
  calc ((a.num * SW18 / (a.den : ℤ) : ℤ) : ℝ)
      ≤ (a.num : ℝ) * (SW18 : ℝ) / (a.den : ℝ) := h1
    _ = (a.num : ℝ) / (a.den : ℝ) * (SW18 : ℝ) := by ring

theorem le_to18Hi {a : RatQ} (ha : a.WF) : a.val ≤ (a.to18Hi : ℝ) / (SW18 : ℝ) := by
  unfold to18Hi val
  simp only [beq_false_of_ne ha.ne', Bool.false_eq_true, ↓reduceIte]
  have haZ : (0 : ℤ) < (a.den : ℤ) := Int.natCast_pos.mpr ha
  have h1 := le_ceilDiv_real (a.num * SW18) haZ
  push_cast at h1
  rw [le_div_iff₀ SW18_real_pos]
  calc (a.num : ℝ) / (a.den : ℝ) * (SW18 : ℝ)
      = (a.num : ℝ) * (SW18 : ℝ) / (a.den : ℝ) := by ring
    _ ≤ (ceilDiv (a.num * SW18) (a.den : ℤ) : ℝ) := h1

end RatQ

theorem mulHi18_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (SW18 : ℝ)) (hy : y ≤ (b : ℝ) / (SW18 : ℝ)) :
    x * y ≤ (mulHi18 a b : ℝ) / (SW18 : ℝ) := by
  unfold mulHi18
  have hcd := le_ceilDiv_real (a * b) SW18_pos
  push_cast at hcd
  calc x * y ≤ ((a : ℝ) / (SW18 : ℝ)) * ((b : ℝ) / (SW18 : ℝ)) :=
        mul_le_mul hx hy hy0 (hx0.trans hx)
    _ = ((a : ℝ) * (b : ℝ) / (SW18 : ℝ)) / (SW18 : ℝ) := by ring
    _ ≤ (ceilDiv (a * b) SW18 : ℝ) / (SW18 : ℝ) :=
        div_le_div_of_nonneg_right hcd SW18_real_pos.le

theorem mulLo18_sound {x y : ℝ} {a b : ℤ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hx : (a : ℝ) / (SW18 : ℝ) ≤ x) (hy : (b : ℝ) / (SW18 : ℝ) ≤ y) :
    (mulLo18 a b : ℝ) / (SW18 : ℝ) ≤ x * y := by
  unfold mulLo18
  have hed := ediv_real_le (a * b) SW18_pos
  push_cast at hed
  have haR : 0 ≤ (a : ℝ) / (SW18 : ℝ) := div_nonneg (by exact_mod_cast ha0) SW18_real_pos.le
  have hbR : 0 ≤ (b : ℝ) / (SW18 : ℝ) := div_nonneg (by exact_mod_cast hb0) SW18_real_pos.le
  calc ((a * b / SW18 : ℤ) : ℝ) / (SW18 : ℝ)
      ≤ ((a : ℝ) * (b : ℝ) / (SW18 : ℝ)) / (SW18 : ℝ) :=
        div_le_div_of_nonneg_right hed SW18_real_pos.le
    _ = ((a : ℝ) / (SW18 : ℝ)) * ((b : ℝ) / (SW18 : ℝ)) := by ring
    _ ≤ x * y := mul_le_mul hx hy hbR (haR.trans hx)

theorem divHi18_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hb : 0 < b)
    (hx : x ≤ (a : ℝ) / (SW18 : ℝ)) (hy : (b : ℝ) / (SW18 : ℝ) ≤ y) :
    x / y ≤ (divHi18 a b : ℝ) / (SW18 : ℝ) := by
  unfold divHi18
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hbR SW18_real_pos) hy
  have hcd := le_ceilDiv_real (a * SW18) hb
  push_cast at hcd
  calc x / y ≤ ((a : ℝ) / (SW18 : ℝ)) / ((b : ℝ) / (SW18 : ℝ)) := by
        calc x / y ≤ ((a : ℝ) / (SW18 : ℝ)) / y := div_le_div_of_nonneg_right hx hy_pos.le
          _ ≤ ((a : ℝ) / (SW18 : ℝ)) / ((b : ℝ) / (SW18 : ℝ)) :=
              div_le_div_of_nonneg_left (hx0.trans hx) (div_pos hbR SW18_real_pos) hy
    _ = ((a : ℝ) * (SW18 : ℝ) / (b : ℝ)) / (SW18 : ℝ) := by
        field_simp [SW18_real_pos.ne', hbR.ne']
    _ ≤ (ceilDiv (a * SW18) b : ℝ) / (SW18 : ℝ) :=
        div_le_div_of_nonneg_right hcd SW18_real_pos.le

theorem mulHi28_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (SW28 : ℝ)) (hy : y ≤ (b : ℝ) / (SW28 : ℝ)) :
    x * y ≤ (mulHi28 a b : ℝ) / (SW28 : ℝ) := by
  unfold mulHi28
  have hcd := le_ceilDiv_real (a * b) SW28_pos
  push_cast at hcd
  calc x * y ≤ ((a : ℝ) / (SW28 : ℝ)) * ((b : ℝ) / (SW28 : ℝ)) :=
        mul_le_mul hx hy hy0 (hx0.trans hx)
    _ = ((a : ℝ) * (b : ℝ) / (SW28 : ℝ)) / (SW28 : ℝ) := by ring
    _ ≤ (ceilDiv (a * b) SW28 : ℝ) / (SW28 : ℝ) :=
        div_le_div_of_nonneg_right hcd SW28_real_pos.le

theorem divHi28_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hb : 0 < b)
    (hx : x ≤ (a : ℝ) / (SW28 : ℝ)) (hy : (b : ℝ) / (SW28 : ℝ) ≤ y) :
    x / y ≤ (divHi28 a b : ℝ) / (SW28 : ℝ) := by
  unfold divHi28
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hbR SW28_real_pos) hy
  have hcd := le_ceilDiv_real (a * SW28) hb
  push_cast at hcd
  calc x / y ≤ ((a : ℝ) / (SW28 : ℝ)) / ((b : ℝ) / (SW28 : ℝ)) := by
        calc x / y ≤ ((a : ℝ) / (SW28 : ℝ)) / y := div_le_div_of_nonneg_right hx hy_pos.le
          _ ≤ ((a : ℝ) / (SW28 : ℝ)) / ((b : ℝ) / (SW28 : ℝ)) :=
              div_le_div_of_nonneg_left (hx0.trans hx) (div_pos hbR SW28_real_pos) hy
    _ = ((a : ℝ) * (SW28 : ℝ) / (b : ℝ)) / (SW28 : ℝ) := by
        field_simp [SW28_real_pos.ne', hbR.ne']
    _ ≤ (ceilDiv (a * SW28) b : ℝ) / (SW28 : ℝ) :=
        div_le_div_of_nonneg_right hcd SW28_real_pos.le

theorem sqrtHi18_sound {x : ℝ} {a : ℤ} (hx : x ≤ (a : ℝ) / (SW18 : ℝ)) :
    Real.sqrt x ≤ (sqrtHi18 a : ℝ) / (SW18 : ℝ) := by
  unfold sqrtHi18
  by_cases ha0 : a ≤ 0
  · simp only [bleInt_eq, decide_eq_true ha0, ↓reduceIte, Int.cast_zero, zero_div]
    have hx0 : x ≤ 0 := hx.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha0) SW18_real_pos.le)
    rw [Real.sqrt_eq_zero_of_nonpos hx0]
  · simp only [bleInt_eq, decide_eq_false ha0, Bool.false_eq_true, ↓reduceIte]
    set prod := a.toNat * SW18_NAT
    set r := Nat.sqrt prod
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by lia)
    have hprod_eq : (prod : ℝ) = (a : ℝ) * (SW18 : ℝ) := by
      dsimp [prod]; push_cast; rw [show (a.toNat : ℝ) = (a : ℝ) by exact_mod_cast ha_eq,
        show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
    split_ifs with hlt
    · have hsucc := Nat.lt_succ_sqrt prod
      have hle : prod ≤ (r + 1) ^ 2 := by rw [sq]; nlinarith [hsucc]
      have hprod_le : (prod : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hle
      rw [Int.cast_natCast, Real.sqrt_le_iff]
      refine ⟨div_nonneg (Nat.cast_nonneg _) SW18_real_pos.le, hx.trans ?_⟩
      rw [div_pow, div_le_div_iff₀ SW18_real_pos (sq_pos_of_pos SW18_real_pos)]
      calc (a : ℝ) * (SW18 : ℝ) ^ 2 = (prod : ℝ) * (SW18 : ℝ) := by rw [hprod_eq]; ring
        _ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * (SW18 : ℝ) := mul_le_mul_of_nonneg_right hprod_le SW18_real_pos.le
    · have hle : prod ≤ r ^ 2 := by rw [sq]; exact Nat.le_of_not_lt hlt
      have hprod_le : (prod : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hle
      rw [Int.cast_natCast, Real.sqrt_le_iff]
      refine ⟨div_nonneg (Nat.cast_nonneg _) SW18_real_pos.le, hx.trans ?_⟩
      rw [div_pow, div_le_div_iff₀ SW18_real_pos (sq_pos_of_pos SW18_real_pos)]
      calc (a : ℝ) * (SW18 : ℝ) ^ 2 = (prod : ℝ) * (SW18 : ℝ) := by rw [hprod_eq]; ring
        _ ≤ (r : ℝ) ^ 2 * (SW18 : ℝ) := mul_le_mul_of_nonneg_right hprod_le SW18_real_pos.le

namespace SwSci18

def val (a : SwSci18) : ℝ := (a.mant : ℝ) * (10 : ℝ) ^ a.exp10

def MemUpper (x : ℝ) (a : SwSci18) : Prop := 0 ≤ a.mant ∧ x ≤ a.val

theorem val_nonneg {a : SwSci18} (hm : 0 ≤ a.mant) : 0 ≤ a.val :=
  mul_nonneg (by exact_mod_cast hm) (zpow_nonneg (by norm_num) _)

theorem zero_val : SwSci18.zero.val = 0 := by simp [SwSci18.zero, SwSci18.val]

theorem one_val : SwSci18.one.val = 1 := by
  simp only [SwSci18.one, SwSci18.val, SW18_real_eq_pow]
  have h10 : (10 : ℝ) ≠ 0 := by norm_num
  rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  exact mul_inv_cancel₀ (pow_ne_zero 18 h10)

theorem zero_mem {x : ℝ} (hx : x ≤ 0) : MemUpper x SwSci18.zero := ⟨le_rfl, by rw [zero_val]; exact hx⟩

theorem one_mem : MemUpper 1 SwSci18.one := ⟨SW18_pos.le, by rw [one_val]⟩

private theorem upLoop_val (fuel : ℕ) (m e : ℤ) (hm : 0 ≤ m) :
    0 ≤ (upLoop fuel m e).mant ∧ (upLoop fuel m e).val = (m : ℝ) * (10 : ℝ) ^ e := by
  induction fuel generalizing m e with
  | zero => exact ⟨hm, rfl⟩
  | succ f ih =>
    unfold upLoop
    by_cases hlt : m < SW18
    · simp only [bltInt_eq, decide_eq_true hlt, ↓reduceIte]
      obtain ⟨hm', hv'⟩ := ih (m * 10) (e - 1) (by lia)
      refine ⟨hm', ?_⟩
      rw [hv']
      have h10 : (10 : ℝ) ≠ 0 := by norm_num
      push_cast; rw [zpow_sub_one₀ h10]; field_simp [h10]
    · simp only [bltInt_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, rfl⟩

private theorem downLoop_mem (fuel : ℕ) (m e : ℤ) (hm : 0 ≤ m) :
    0 ≤ (downLoop fuel m e).mant ∧ (m : ℝ) * (10 : ℝ) ^ e ≤ (downLoop fuel m e).val := by
  induction fuel generalizing m e with
  | zero => exact ⟨hm, le_rfl⟩
  | succ f ih =>
    unfold downLoop
    by_cases hle : SWSCI18_HI ≤ m
    · simp only [bleInt_eq, decide_eq_true hle, ↓reduceIte]
      have hcm_nn : 0 ≤ ceilDiv m 10 := by
        have h1 := self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10); lia
      obtain ⟨hm', hv'⟩ := ih (ceilDiv m 10) (e + 1) hcm_nn
      refine ⟨hm', le_trans ?_ hv'⟩
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hc : (m : ℝ) ≤ (ceilDiv m 10 : ℝ) * 10 := by
        exact_mod_cast self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
      rw [zpow_add_one₀ h10.ne']
      calc (m : ℝ) * (10 : ℝ) ^ e
          ≤ ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right hc (zpow_nonneg h10.le e)
        _ = (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * 10) := by ring
    · simp only [bleInt_eq, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, le_rfl⟩

theorem normPos_mem {x : ℝ} (m e : ℤ) (hx : x ≤ (m : ℝ) * (10 : ℝ) ^ e) :
    MemUpper x (normPos m e) := by
  unfold normPos
  by_cases hm0 : m ≤ 0
  · simp only [bleInt_eq, decide_eq_true hm0, ↓reduceIte]
    exact zero_mem (hx.trans (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0)
      (zpow_nonneg (by norm_num) e)))
  · simp only [bleInt_eq, decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]
    have hm_nn : 0 ≤ m := by lia
    by_cases hlt : m < SW18
    · simp only [bltInt_eq, decide_eq_true hlt, ↓reduceIte]
      obtain ⟨hm', hv'⟩ := upLoop_val 128 m e hm_nn
      exact ⟨hm', by rw [hv']; exact hx⟩
    · simp only [bltInt_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : SWSCI18_HI ≤ m
      · simp only [decide_eq_true hge, ↓reduceIte]
        obtain ⟨hm', hv'⟩ := downLoop_mem 128 m e hm_nn
        exact ⟨hm', hx.trans hv'⟩
      · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hm_nn, hx⟩

theorem ofNat_mem (n : ℕ) : MemUpper (n : ℝ) (ofNat n) := by
  unfold ofNat; exact normPos_mem n 0 (by simp)

theorem of18_mem {x : ℝ} {v : ℤ} (hx : x ≤ (v : ℝ) / (SW18 : ℝ)) : MemUpper x (of18 v) := by
  unfold of18
  refine normPos_mem v (-18) ?_
  rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    ← SW18_real_eq_pow]
  exact hx

theorem leSciHi_sound {a : SwSci18} {b : SciHi} (ha0 : 0 ≤ a.mant) (h : a.leSciHi b = true) :
    b.isWF = true ∧ a.val ≤ b.val := by
  unfold leSciHi at h
  by_cases hwf : b.isWF = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨hwf, ?_⟩
    have hb0 : 0 ≤ b.mant := SciHi.mant_nonneg_of_isWF hwf
    by_cases ha_le : a.mant ≤ 0
    · simp only [bleInt_eq, decide_eq_true ha_le, ↓reduceIte] at h
      have haeq : a.mant = 0 := le_antisymm ha_le ha0
      simp only [val, haeq, Int.cast_zero, zero_mul]
      exact SciHi.val_nonneg_of_nonneg hb0
    · simp only [bleInt_eq, decide_eq_false ha_le, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hb_le : b.mant ≤ 0
      · simp only [decide_eq_true hb_le, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true
      · simp only [decide_eq_false hb_le, Bool.false_eq_true, ↓reduceIte] at h
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        set diff := a.exp10 - b.exp10
        by_cases hdiff : 0 ≤ diff
        · simp only [decide_eq_true hdiff, ↓reduceIte] at h
          by_cases h25 : 25 < diff
          · simp only [bltInt_eq, decide_eq_true h25, ↓reduceIte] at h
            exact absurd h Bool.false_ne_true
          · simp only [bltInt_eq, decide_eq_false h25, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at h
            set dN := diff.toNat
            have hdN_eq : (dN : ℤ) = diff := Int.toNat_of_nonneg hdiff
            have hdN_lt : dN < 2 ^ 64 := by lia
            have hR : (a.mant : ℝ) * (10 : ℝ) ^ dN ≤ (b.mant : ℝ) := by
              have h' := (Int.cast_le (R := ℝ)).mpr h
              simpa [swPow10Int_real hdN_lt] using h'
            unfold val SciHi.val
            have hexp : a.exp10 = (dN : ℤ) + b.exp10 := by lia
            rw [hexp, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hR (zpow_pos h10 b.exp10).le
        · simp only [decide_eq_false hdiff, Bool.false_eq_true, ↓reduceIte] at h
          set negD := -diff
          by_cases h25 : 25 < negD
          · simp only [bltInt_eq, decide_eq_true h25, ↓reduceIte, decide_eq_true_eq] at h
            have hb_scale : SCALE ≤ b.mant := by
              unfold SciHi.isWF at hwf
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bleInt_eq, bltInt_eq,
                decide_eq_true_eq] at hwf
              rcases hwf with ⟨hm0, _⟩ | ⟨hge, _⟩
              · lia
              · exact hge
            have h19 : (a.mant : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := by
              have hhi : SWSCI18_HI = (10 : ℤ) ^ 19 := by norm_num [SWSCI18_HI]
              rw [hhi] at h; exact_mod_cast h
            have hb10 : (10 : ℝ) ^ (10 : ℕ) ≤ (b.mant : ℝ) := by
              rw [SCALE_eq_pow] at hb_scale; exact_mod_cast hb_scale
            set dN := negD.toNat
            have hdN_eq : (dN : ℤ) = negD := Int.toNat_of_nonneg (by lia)
            have hdN_ge : 26 ≤ dN := by lia
            have hpow_ge : (10 : ℝ) ^ (9 : ℕ) ≤ (10 : ℝ) ^ dN :=
              pow_le_pow_right₀ (by norm_num) (by lia)
            have hR : (a.mant : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ dN := by
              calc (a.mant : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := h19
                _ = (10 : ℝ) ^ (10 : ℕ) * (10 : ℝ) ^ (9 : ℕ) := by norm_num
                _ ≤ (b.mant : ℝ) * (10 : ℝ) ^ dN := mul_le_mul hb10 hpow_ge (by positivity) (by positivity)
            unfold val SciHi.val
            have hexp : b.exp10 = (dN : ℤ) + a.exp10 := by lia
            rw [hexp, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hR (zpow_pos h10 a.exp10).le
          · simp only [bltInt_eq, decide_eq_false h25, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at h
            set dN := negD.toNat
            have hdN_eq : (dN : ℤ) = negD := Int.toNat_of_nonneg (by lia)
            have hdN_lt : dN < 2 ^ 64 := by lia
            have hR : (a.mant : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ dN := by
              have h' := (Int.cast_le (R := ℝ)).mpr h
              simpa [swPow10Int_real hdN_lt] using h'
            unfold val SciHi.val
            have hexp : b.exp10 = (dN : ℤ) + a.exp10 := by lia
            rw [hexp, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hR (zpow_pos h10 a.exp10).le
  · simp only [Bool.eq_false_iff.mpr hwf, Bool.not_false, ↓reduceIte] at h
    exact absurd h Bool.false_ne_true

theorem memUpper_to_sciHi {x : ℝ} {a : SwSci18} {b : SciHi}
    (hx : MemUpper x a) (hle : a.leSciHi b = true) : SciHi.MemUpper x b := by
  obtain ⟨hwf, hval⟩ := leSciHi_sound hx.1 hle
  exact ⟨SciHi.mant_nonneg_of_isWF hwf, hx.2.trans hval⟩

theorem le18SciHi_sound {x : ℝ} {v : ℤ} {b : SciHi}
    (hx : x ≤ (v : ℝ) / (SW18 : ℝ)) (h : le18SciHi v b = true) : SciHi.MemUpper x b := by
  unfold le18SciHi at h
  by_cases hv : v ≤ 0
  · simp only [bleInt_eq, decide_eq_true hv, ↓reduceIte] at h
    have hx0 : x ≤ 0 := hx.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hv) SW18_real_pos.le)
    exact ⟨SciHi.mant_nonneg_of_isWF h, hx0.trans (SciHi.val_nonneg_of_isWF h)⟩
  · simp only [bleInt_eq, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte] at h
    exact memUpper_to_sciHi (of18_mem hx) h

theorem le18ScaleHi_sound {x : ℝ} {v targetHi : ℤ}
    (hx : x ≤ (v : ℝ) / (SW18 : ℝ)) (h : le18ScaleHi v targetHi = true) :
    x ≤ (targetHi : ℝ) / (SCALE : ℝ) := by
  unfold le18ScaleHi at h
  rw [bleInt_eq, decide_eq_true_eq] at h
  have hcd := le_ceilDiv_real v SW18_TO_10_pos
  have hS : (SW18 : ℝ) = (SCALE : ℝ) * (SW18_TO_10 : ℝ) := by exact_mod_cast SW18_eq_SCALE_mul
  calc x ≤ (v : ℝ) / (SW18 : ℝ) := hx
    _ = ((v : ℝ) / (SW18_TO_10 : ℝ)) / (SCALE : ℝ) := by rw [hS, div_div, mul_comm]
    _ ≤ (ceilDiv v SW18_TO_10 : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right hcd SCALE_real_pos.le
    _ ≤ (targetHi : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast h) SCALE_real_pos.le

end SwSci18

private theorem swExpHalvings_spec : ∀ (f num den2k k : ℕ),
    0 < den2k → 16 * num ≤ den2k * 2 ^ f →
    let k' := swExpHalvings f num den2k k
    k ≤ k' ∧ 16 * num ≤ den2k * 2 ^ (k' - k)
  | 0, num, den2k, k, _, hle => by
    simp only [swExpHalvings, Nat.sub_self, pow_zero, mul_one]
    exact ⟨le_rfl, by simpa using hle⟩
  | f + 1, num, den2k, k, hd, hle => by
    dsimp only [swExpHalvings]
    split_ifs with h16
    · simp only [Nat.sub_self, pow_zero, mul_one]
      exact ⟨le_rfl, Nat.ble_eq.mp h16⟩
    · have hle' : 16 * num ≤ (2 * den2k) * 2 ^ f := by
        have hp : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        rw [hp] at hle; linarith
      obtain ⟨hk1, h16'⟩ := swExpHalvings_spec f num (2 * den2k) (k + 1) (by lia) hle'
      refine ⟨by lia, ?_⟩
      have hpow : 2 ^ (swExpHalvings f num (2 * den2k) (k + 1) - k) =
          2 * 2 ^ (swExpHalvings f num (2 * den2k) (k + 1) - (k + 1)) := by
        have hsub : swExpHalvings f num (2 * den2k) (k + 1) - k =
            (swExpHalvings f num (2 * den2k) (k + 1) - (k + 1)) + 1 := by lia
        rw [hsub, pow_succ]; ring
      rw [hpow]; linarith

private theorem swExpTaylorLo_le : ∀ (f j num den2k term acc : ℕ),
    0 < den2k → 0 < j →
    (term : ℝ) ≤ (SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) / ((j - 1).factorial : ℝ) →
    (acc : ℝ) ≤ (SW_PREC : ℝ) * ∑ i ∈ Finset.range j, ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ) →
    (swExpTaylorLo f j num den2k term acc : ℝ) ≤
      (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + f), ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ)
  | 0, _, _, _, _, _, _, _, _, hacc => by simpa [swExpTaylorLo] using hacc
  | f + 1, j, num, den2k, term, acc, hd, hj, hterm, hacc => by
    unfold swExpTaylorLo
    have hdR : (0 : ℝ) < (den2k : ℝ) := Nat.cast_pos.mpr hd
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hdj_pos : 0 < den2k * j := mul_pos hd hj
    have hnext_le : ((term * num / (den2k * j) : ℕ) : ℝ) ≤
        (SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ j / (j.factorial : ℝ) := by
      have hdiv : ((term * num / (den2k * j) : ℕ) : ℝ) ≤ ((term * num : ℕ) : ℝ) / ((den2k * j : ℕ) : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hdj_pos)]
        exact_mod_cast Nat.div_mul_le_self (term * num) (den2k * j)
      have hj_eq : j = (j - 1) + 1 := by lia
      have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        have hnat : j.factorial = j * (j - 1).factorial := by
          calc j.factorial = ((j - 1) + 1).factorial := by rw [← hj_eq]
            _ = ((j - 1) + 1) * (j - 1).factorial := Nat.factorial_succ (j - 1)
            _ = j * (j - 1).factorial := by rw [← hj_eq]
        exact_mod_cast hnat
      have hpow : ((num : ℝ) / (den2k : ℝ)) ^ j = ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ)) := by
        calc ((num : ℝ) / (den2k : ℝ)) ^ j = ((num : ℝ) / (den2k : ℝ)) ^ ((j - 1) + 1) := by rw [← hj_eq]
          _ = ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ)) := pow_succ _ _
      refine hdiv.trans ?_
      rw [hpow, hfac]
      push_cast
      calc (term : ℝ) * (num : ℝ) / ((den2k : ℝ) * (j : ℝ))
          = (term : ℝ) * ((num : ℝ) / (den2k : ℝ)) / (j : ℝ) := by field_simp [hdR.ne', hjR.ne']
        _ ≤ ((SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
              ((num : ℝ) / (den2k : ℝ)) / (j : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hterm (by positivity)) hjR.le
        _ = (SW_PREC : ℝ) * (((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ))) /
              ((j : ℝ) * ((j - 1).factorial : ℝ)) := by ring
    have hacc' : ((acc + term * num / (den2k * j) : ℕ) : ℝ) ≤
        (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + 1), ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, ← mul_div_assoc]; push_cast; linarith
    have ih := swExpTaylorLo_le f (j + 1) num den2k (term * num / (den2k * j))
      (acc + term * num / (den2k * j)) hd (Nat.succ_pos j) (by simpa using hnext_le) hacc'
    have hidx : j + 1 + f = j + (f + 1) := by lia
    rwa [hidx] at ih

private theorem swExpTaylorLo_ge_acc :
    ∀ (f j num den2k term acc : ℕ), acc ≤ swExpTaylorLo f j num den2k term acc
  | 0, _, _, _, _, _ => le_rfl
  | f + 1, j, num, den2k, _term, acc =>
    le_trans (Nat.le_add_right acc _) (swExpTaylorLo_ge_acc f (j + 1) num den2k _ _)

private theorem swExpTaylorHi_ge : ∀ (f j num den2k term acc : ℕ),
    0 < den2k → 0 < j →
    (SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) / ((j - 1).factorial : ℝ) ≤ (term : ℝ) →
    (SW_PREC : ℝ) * ∑ i ∈ Finset.range j, ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ) ≤ (acc : ℝ) →
    let res := swExpTaylorHi f j num den2k term acc
    (SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ (j + f - 1) / ((j + f - 1).factorial : ℝ) ≤ (res.1 : ℝ) ∧
    (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + f), ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ) ≤ (res.2 : ℝ)
  | 0, _, _, _, _, _, _, _, hterm, hacc => by simpa [swExpTaylorHi] using ⟨hterm, hacc⟩
  | f + 1, j, num, den2k, term, acc, hd, hj, hterm, hacc => by
    unfold swExpTaylorHi
    have hdR : (0 : ℝ) < (den2k : ℝ) := Nat.cast_pos.mpr hd
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hdj_pos : 0 < den2k * j := mul_pos hd hj
    have hnext_ge : (SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ j / (j.factorial : ℝ) ≤
        (swCeilDivN (term * num) (den2k * j) : ℝ) := by
      have hcd := swCeilDivN_le (n := term * num) hdj_pos
      have hj_eq : j = (j - 1) + 1 := by lia
      have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        have hnat : j.factorial = j * (j - 1).factorial := by
          calc j.factorial = ((j - 1) + 1).factorial := by rw [← hj_eq]
            _ = ((j - 1) + 1) * (j - 1).factorial := Nat.factorial_succ (j - 1)
            _ = j * (j - 1).factorial := by rw [← hj_eq]
        exact_mod_cast hnat
      have hpow : ((num : ℝ) / (den2k : ℝ)) ^ j = ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ)) := by
        calc ((num : ℝ) / (den2k : ℝ)) ^ j = ((num : ℝ) / (den2k : ℝ)) ^ ((j - 1) + 1) := by rw [← hj_eq]
          _ = ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ)) := pow_succ _ _
      refine le_trans ?_ hcd
      rw [hpow, hfac]
      push_cast
      calc (SW_PREC : ℝ) * (((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ))) /
              ((j : ℝ) * ((j - 1).factorial : ℝ))
          = ((SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
              ((num : ℝ) / (den2k : ℝ)) / (j : ℝ) := by ring
        _ ≤ (term : ℝ) * ((num : ℝ) / (den2k : ℝ)) / (j : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hterm (by positivity)) hjR.le
        _ = (term : ℝ) * (num : ℝ) / ((den2k : ℝ) * (j : ℝ)) := by field_simp [hdR.ne', hjR.ne']
    have hacc' : (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + 1), ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ) ≤
        ((acc + swCeilDivN (term * num) (den2k * j) : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, ← mul_div_assoc]; push_cast; linarith
    have ih := swExpTaylorHi_ge f (j + 1) num den2k (swCeilDivN (term * num) (den2k * j))
      (acc + swCeilDivN (term * num) (den2k * j)) hd (Nat.succ_pos j) (by simpa using hnext_ge) hacc'
    have hidx : j + 1 + f = j + (f + 1) := by lia
    rwa [hidx] at ih

private theorem swDownFloor_sound : ∀ (f : ℕ) (m e : ℤ), 0 < m →
    0 < (swDownFloor f m e).1 ∧
    ((swDownFloor f m e).1 : ℝ) * (10 : ℝ) ^ (swDownFloor f m e).2 ≤ (m : ℝ) * (10 : ℝ) ^ e
  | 0, m, e, hm => ⟨hm, le_rfl⟩
  | f + 1, m, e, hm => by
    unfold swDownFloor
    by_cases hge : SW_NORM_HI ≤ m
    · simp only [bleInt_eq, decide_eq_true hge, ↓reduceIte]
      have hm10_pos : 0 < m / 10 := by
        have h10 : (10 : ℤ) ≤ SW_NORM_HI := by decide
        lia
      obtain ⟨hpos', hle'⟩ := swDownFloor_sound f (m / 10) (e + 1) hm10_pos
      refine ⟨hpos', hle'.trans ?_⟩
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hed : ((m / 10 : ℤ) : ℝ) * 10 ≤ (m : ℝ) := by
        exact_mod_cast ediv_mul_le_self m (by norm_num : (0 : ℤ) < 10)
      rw [zpow_add_one₀ h10.ne']
      calc ((m / 10 : ℤ) : ℝ) * ((10 : ℝ) ^ e * 10)
          = (((m / 10 : ℤ) : ℝ) * 10) * (10 : ℝ) ^ e := by ring
        _ ≤ (m : ℝ) * (10 : ℝ) ^ e := mul_le_mul_of_nonneg_right hed (zpow_nonneg h10.le e)
    · simp only [bleInt_eq, decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, le_rfl⟩

private theorem swDownCeil_sound : ∀ (f : ℕ) (m e : ℤ), 0 < m →
    0 < (swDownCeil f m e).1 ∧
    (m : ℝ) * (10 : ℝ) ^ e ≤ ((swDownCeil f m e).1 : ℝ) * (10 : ℝ) ^ (swDownCeil f m e).2
  | 0, m, e, hm => ⟨hm, le_rfl⟩
  | f + 1, m, e, hm => by
    unfold swDownCeil
    by_cases hge : SW_NORM_HI ≤ m
    · simp only [bleInt_eq, decide_eq_true hge, ↓reduceIte]
      have hcm_pos : 0 < ceilDiv m 10 := by
        have h1 := self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10); lia
      obtain ⟨hpos', hge'⟩ := swDownCeil_sound f (ceilDiv m 10) (e + 1) hcm_pos
      refine ⟨hpos', le_trans ?_ hge'⟩
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hcd : (m : ℝ) ≤ (ceilDiv m 10 : ℝ) * 10 := by
        exact_mod_cast self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
      rw [zpow_add_one₀ h10.ne']
      calc (m : ℝ) * (10 : ℝ) ^ e
          ≤ ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right hcd (zpow_nonneg h10.le e)
        _ = (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * 10) := by ring
    · simp only [bleInt_eq, decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, le_rfl⟩

private theorem swSquareLo_sound : ∀ (k : ℕ) (m e : ℤ) (y : ℝ),
    0 < m → 0 ≤ y → (m : ℝ) * (10 : ℝ) ^ e ≤ y →
    0 < (swSquareLo k m e).1 ∧
    ((swSquareLo k m e).1 : ℝ) * (10 : ℝ) ^ (swSquareLo k m e).2 ≤ y ^ (2 ^ k)
  | 0, m, e, y, hm, _, hle => by simpa [swSquareLo] using ⟨hm, hle⟩
  | k + 1, m, e, y, hm, hy, hle => by
    unfold swSquareLo; rw [swDownFloorF_eq]
    have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hsq_pos : 0 < m * m := mul_pos hm hm
    obtain ⟨hm'_pos, hm'_le⟩ := swDownFloor_sound 64 (m * m) (2 * e) hsq_pos
    have hsq_le : ((m * m : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e) ≤ y ^ 2 := by
      have hpow : (10 : ℝ) ^ (2 * e) = ((10 : ℝ) ^ e) ^ 2 := by
        rw [two_mul, zpow_add₀ h10.ne', sq]
      have hnn : 0 ≤ (m : ℝ) * (10 : ℝ) ^ e :=
        mul_nonneg (by exact_mod_cast hm.le) (zpow_nonneg h10.le e)
      rw [hpow]; push_cast
      have h1 : ((m : ℝ) * (m : ℝ)) * ((10 : ℝ) ^ e) ^ 2 = ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by ring
      rw [h1]; nlinarith
    obtain ⟨hpos', hle'⟩ := swSquareLo_sound k _ _ (y ^ 2) hm'_pos (sq_nonneg y) (hm'_le.trans hsq_le)
    refine ⟨hpos', ?_⟩
    rw [← pow_mul, ← pow_succ'] at hle'
    exact hle'

private theorem swSquareHi_sound : ∀ (k : ℕ) (m e : ℤ) (y : ℝ),
    0 < m → 0 ≤ y → y ≤ (m : ℝ) * (10 : ℝ) ^ e →
    0 < (swSquareHi k m e).1 ∧
    y ^ (2 ^ k) ≤ ((swSquareHi k m e).1 : ℝ) * (10 : ℝ) ^ (swSquareHi k m e).2
  | 0, m, e, y, hm, _, hle => by simpa [swSquareHi] using ⟨hm, hle⟩
  | k + 1, m, e, y, hm, hy, hle => by
    unfold swSquareHi; rw [swDownCeilF_eq]
    have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hsq_pos : 0 < m * m := mul_pos hm hm
    obtain ⟨hm'_pos, hm'_ge⟩ := swDownCeil_sound 64 (m * m) (2 * e) hsq_pos
    have hsq_ge : y ^ 2 ≤ ((m * m : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e) := by
      have hpow : (10 : ℝ) ^ (2 * e) = ((10 : ℝ) ^ e) ^ 2 := by
        rw [two_mul, zpow_add₀ h10.ne', sq]
      rw [hpow]; push_cast
      have h1 : ((m : ℝ) * (m : ℝ)) * ((10 : ℝ) ^ e) ^ 2 = ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by ring
      rw [h1]; nlinarith
    obtain ⟨hpos', hge'⟩ := swSquareHi_sound k _ _ (y ^ 2) hm'_pos (sq_nonneg y) (hsq_ge.trans hm'_ge)
    refine ⟨hpos', ?_⟩
    rw [← pow_mul, ← pow_succ'] at hge'
    exact hge'

theorem swExpPosLo20_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    let r := swExpPosLo20 num den
    0 < r.1 ∧ (r.1 : ℝ) * (10 : ℝ) ^ r.2 ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  unfold swExpPosLo20
  simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
  by_cases hnum : num = 0
  · subst hnum
    simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_div, Real.exp_zero]
    refine ⟨by exact_mod_cast SW_PREC_pos, ?_⟩
    have hsw : ((SW_PREC : ℤ) : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by rw [SW_PREC_eq_pow]; norm_num
    rw [hsw, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity)]
  · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
    set k := swExpHalvings 64 num den 0
    set d := den * (2 ^ k)
    have hd_pos : 0 < d := mul_pos hden (pow_pos two_pos k)
    set base := swExpTaylorLo 16 1 num d SW_PREC SW_PREC
    have hbase_pos : (0 : ℤ) < (base : ℤ) := by
      have := swExpTaylorLo_ge_acc 16 1 num d SW_PREC SW_PREC
      have hp := SW_PREC_pos; lia
    have hbase_le : (base : ℝ) ≤ (SW_PREC : ℝ) * Real.exp ((num : ℝ) / (d : ℝ)) := by
      have h1 := swExpTaylorLo_le 16 1 num d SW_PREC SW_PREC hd_pos one_pos (by simp) (by simp)
      have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (num : ℝ) / (d : ℝ) by positivity) (1 + 16)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have hscaled : ((base : ℤ) : ℝ) * (10 : ℝ) ^ (-22 : ℤ) ≤ Real.exp ((num : ℝ) / (d : ℝ)) := by
      have hsw : (SW_PREC : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by exact_mod_cast SW_PREC_eq_pow
      rw [Int.cast_natCast, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
        ← hsw, ← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr SW_PREC_pos)]
      linarith
    obtain ⟨hpos, hle⟩ := swSquareLo_sound k (base : ℤ) (-22) (Real.exp ((num : ℝ) / (d : ℝ)))
      hbase_pos (Real.exp_pos _).le hscaled
    refine ⟨hpos, hle.trans (le_of_eq ?_)⟩
    rw [← Real.exp_nat_mul]; congr 1
    have h2k : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    dsimp [d]; push_cast; field_simp [h2k, hdenR]

theorem expPosHi20_sound {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 64) :
    let r := expPosHi20 num den
    0 < r.1 ∧ Real.exp ((num : ℝ) / (den : ℝ)) ≤ (r.1 : ℝ) * (10 : ℝ) ^ r.2 := by
  unfold expPosHi20
  simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
  by_cases hnum : num = 0
  · subst hnum
    simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_div, Real.exp_zero]
    refine ⟨by exact_mod_cast SW_PREC_pos, ?_⟩
    have hsw : ((SW_PREC : ℤ) : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by rw [SW_PREC_eq_pow]; norm_num
    rw [hsw, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity)]
  · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
    set k := swExpHalvings 64 num den 0
    have hk_spec := swExpHalvings_spec 64 num den 0 hden hsmall
    have h16 : 16 * num ≤ den * 2 ^ k := by simpa [k] using hk_spec.2
    set d := den * 2 ^ k
    have hd_pos : 0 < d := mul_pos hden (pow_pos two_pos k)
    set x : ℝ := (num : ℝ) / (d : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx_le1 : |x| ≤ 1 := by
      rw [abs_of_nonneg hx0, div_le_one (Nat.cast_pos.mpr hd_pos)]
      have : num ≤ d := by lia
      exact_mod_cast this
    have hres := swExpTaylorHi_ge 16 1 num d SW_PREC SW_PREC hd_pos one_pos (by simp) (by simp)
    generalize swExpTaylorHi 16 1 num d SW_PREC SW_PREC = pair at hres ⊢
    rcases pair with ⟨lastTerm, sumTerms⟩
    rcases hres with ⟨hlast, hsum⟩
    have hrem_ge : (SW_PREC : ℝ) * (x ^ 17 * ((17 + 1 : ℝ) / ((17 : ℕ).factorial * 17))) ≤
        (swCeilDivN (lastTerm * num * 18) (d * 17 * 17) : ℝ) := by
      have hcd := swCeilDivN_le (n := lastTerm * num * 18) (d := d * 17 * 17) (by positivity)
      refine le_trans ?_ hcd
      have hfac17 : ((17 : ℕ).factorial : ℝ) = 17 * ((16 : ℕ).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hlast' : (SW_PREC : ℝ) * x ^ 16 / ((16 : ℕ).factorial : ℝ) ≤ (lastTerm : ℝ) := by
        simpa [x] using hlast
      rw [hfac17]
      push_cast
      calc (SW_PREC : ℝ) * (x ^ 17 * ((17 + 1 : ℝ) / (17 * ((16 : ℕ).factorial : ℝ) * 17)))
          = ((SW_PREC : ℝ) * x ^ 16 / ((16 : ℕ).factorial : ℝ)) * (num : ℝ) * 18 / ((d : ℝ) * 17 * 17) := by
            dsimp [x]; field_simp [hdR]; ring
        _ ≤ (lastTerm : ℝ) * (num : ℝ) * 18 / ((d : ℝ) * 17 * 17) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlast' (Nat.cast_nonneg _)) (by norm_num)
    have hexp_bd := Real.exp_bound hx_le1 (show 0 < 17 by norm_num)
    have hexp_le : Real.exp x ≤ (∑ i ∈ Finset.range 17, x ^ i / (i.factorial : ℝ)) +
        x ^ 17 * ((17 + 1 : ℝ) / ((17 : ℕ).factorial * 17)) := by
      have h1 := (abs_sub_le_iff.mp hexp_bd).1
      rw [abs_of_nonneg hx0] at h1
      norm_num at h1 ⊢; linarith
    have htot : (SW_PREC : ℝ) * Real.exp x ≤ ((sumTerms + swCeilDivN (lastTerm * num * 18) (d * 17 * 17) : ℕ) : ℝ) := by
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg SW_PREC)
      rw [mul_add] at h1
      have hsum' : (SW_PREC : ℝ) * ∑ i ∈ Finset.range 17, x ^ i / (i.factorial : ℝ) ≤ (sumTerms : ℝ) := by
        simpa [x] using hsum
      linarith
    have hscaled : Real.exp x ≤ (((sumTerms + swCeilDivN (lastTerm * num * 18) (d * 17 * 17) : ℕ) : ℤ) : ℝ) *
        (10 : ℝ) ^ (-22 : ℤ) := by
      have hsw : (SW_PREC : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by exact_mod_cast SW_PREC_eq_pow
      rw [Int.cast_natCast, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
        ← hsw, ← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr SW_PREC_pos)]
      linarith
    have hpos_m : (0 : ℤ) < ((sumTerms + swCeilDivN (lastTerm * num * 18) (d * 17 * 17) : ℕ) : ℤ) := by
      have hlt : (0 : ℝ) < ((sumTerms + swCeilDivN (lastTerm * num * 18) (d * 17 * 17) : ℕ) : ℝ) :=
        lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr SW_PREC_pos) (Real.exp_pos x)) htot
      exact_mod_cast hlt
    obtain ⟨hpos, hge⟩ := swSquareHi_sound k _ (-22) (Real.exp x) hpos_m (Real.exp_pos x).le hscaled
    refine ⟨hpos, le_trans (le_of_eq ?_) hge⟩
    rw [← Real.exp_nat_mul]; congr 1
    have h2k : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    dsimp [x, d]; push_cast; field_simp [h2k, hdenR]

theorem checkSwRatExpNegLeSci_sound {rNum rDen eNum eDen : ℕ} {target : SciHi}
    (h : checkSwRatExpNegLeSci rNum rDen eNum eDen target = true) :
    SciHi.MemUpper (((rNum : ℝ) / (rDen : ℝ)) * Real.exp (-((eNum : ℝ) / (eDen : ℝ)))) target := by
  unfold checkSwRatExpNegLeSci at h
  by_cases hbad : rDen = 0 ∨ eDen = 0 ∨ target.isWF = false
  · have hbb : (rDen == 0 || eDen == 0 || !target.isWF) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp only [hbb, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨hrDen_ne, heDen_ne, hwf_ne⟩
    have hwf : target.isWF = true := Bool.eq_true_of_not_eq_false hwf_ne
    have hbb : (rDen == 0 || eDen == 0 || !target.isWF) = false := by
      simp [beq_false_of_ne hrDen_ne, beq_false_of_ne heDen_ne, hwf]
    simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr0 : rNum = 0
    · subst hr0
      exact ⟨SciHi.mant_nonneg_of_isWF hwf, by simp; exact SciHi.val_nonneg_of_isWF hwf⟩
    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht0 : target.mant ≤ 0
      · simp only [bleInt_eq, decide_eq_true ht0, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
      · simp only [bleInt_eq, decide_eq_false ht0, Bool.false_eq_true, ↓reduceIte] at h
        have hrDen_pos : 0 < rDen := Nat.pos_of_ne_zero hrDen_ne
        have heDen_pos : 0 < eDen := Nat.pos_of_ne_zero heDen_ne
        have hexp := swExpPosLo20_sound eNum heDen_pos
        generalize swExpPosLo20 eNum eDen = me at hexp h
        rcases me with ⟨mLo, eLo⟩
        rcases hexp with ⟨hm_pos, hexp_le⟩
        have hm_nle : ¬ mLo ≤ 0 := by lia
        simp only [decide_eq_false hm_nle, Bool.false_eq_true, ↓reduceIte] at h
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        have hrhs_pos : (0 : ℤ) < (rDen : ℤ) * target.mant * mLo :=
          mul_pos (mul_pos (Int.natCast_pos.mpr hrDen_pos) (by lia)) hm_pos
        have hrhs_nnR : (0 : ℝ) ≤ (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) := by
          simpa using (Int.cast_le (R := ℝ)).mpr hrhs_pos.le
        have hcross : (rNum : ℝ) ≤ (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) * (10 : ℝ) ^ (target.exp10 + eLo) := by
          set eTot := target.exp10 + eLo
          by_cases he0 : 0 ≤ eTot
          · simp only [decide_eq_true he0, ↓reduceIte] at h
            by_cases h200 : 200 < eTot
            · simp only [bltInt_eq, decide_eq_true h200, ↓reduceIte, decide_eq_true_eq] at h
              have h1 : (rNum : ℝ) ≤ (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) * (10 : ℝ) ^ (200 : ℕ) := by
                have := (Int.cast_le (R := ℝ)).mpr h
                simpa [swPow10Int_real (show 200 < 2 ^ 64 by norm_num)] using this
              have h2 : (10 : ℝ) ^ (200 : ℕ) ≤ (10 : ℝ) ^ eTot := by
                rw [← Int.toNat_of_nonneg he0, zpow_natCast]
                exact pow_le_pow_right₀ (by norm_num) (by lia)
              exact h1.trans (mul_le_mul_of_nonneg_left h2 hrhs_nnR)
            · simp only [bltInt_eq, decide_eq_false h200, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at h
              have hlt : eTot.toNat < 2 ^ 64 := by lia
              have h1 : (rNum : ℝ) ≤ (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) * (10 : ℝ) ^ eTot.toNat := by
                have := (Int.cast_le (R := ℝ)).mpr h
                simpa [swPow10Int_real hlt] using this
              rwa [← zpow_natCast, Int.toNat_of_nonneg he0] at h1
          · simp only [decide_eq_false he0, Bool.false_eq_true, ↓reduceIte] at h
            set negE := (-eTot).toNat
            split_ifs at h with h200
            simp only [decide_eq_true_eq] at h
            have h200' : negE < 200 := by simp only [Nat.ble_eq] at h200; lia
            have hlt : negE < 2 ^ 64 := by lia
            have h1 : (rNum : ℝ) * (10 : ℝ) ^ negE ≤ (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) := by
              have := (Int.cast_le (R := ℝ)).mpr h
              simpa [swPow10Int_real hlt] using this
            have hpow : (10 : ℝ) ^ eTot = ((10 : ℝ) ^ negE)⁻¹ := by
              rw [show eTot = -(negE : ℤ) by lia, zpow_neg, zpow_natCast]
            rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h10 negE)]
            exact h1
        refine ⟨SciHi.mant_nonneg_of_isWF hwf, ?_⟩
        have hm_pow_pos : (0 : ℝ) < (mLo : ℝ) * (10 : ℝ) ^ eLo :=
          mul_pos (by exact_mod_cast hm_pos) (zpow_pos h10 eLo)
        have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrDen_pos
        have hinv_exp : Real.exp (-((eNum : ℝ) / (eDen : ℝ))) ≤ ((mLo : ℝ) * (10 : ℝ) ^ eLo)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ hm_pow_pos hexp_le
        refine (mul_le_mul_of_nonneg_left hinv_exp (div_nonneg (Nat.cast_nonneg _) hrDenR.le)).trans ?_
        rw [show ((rNum : ℝ) / (rDen : ℝ)) * ((mLo : ℝ) * (10 : ℝ) ^ eLo)⁻¹ =
            (rNum : ℝ) / ((rDen : ℝ) * ((mLo : ℝ) * (10 : ℝ) ^ eLo)) by rw [← div_eq_mul_inv, div_div],
          div_le_iff₀ (mul_pos hrDenR hm_pow_pos)]
        unfold SciHi.val
        have hrew : (target.mant : ℝ) * (10 : ℝ) ^ target.exp10 * ((rDen : ℝ) * ((mLo : ℝ) * (10 : ℝ) ^ eLo)) =
            (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) * (10 : ℝ) ^ (target.exp10 + eLo) := by
          push_cast; rw [zpow_add₀ h10.ne']; ring
        rw [hrew]; exact hcross

theorem checkSwRatExpPosLeSci_sound {rNum rDen eNum eDen : ℕ} {target : SciHi}
    (hsmall : 16 * eNum ≤ eDen * 2 ^ 64)
    (h : checkSwRatExpPosLeSci rNum rDen eNum eDen target = true) :
    SciHi.MemUpper (((rNum : ℝ) / (rDen : ℝ)) * Real.exp ((eNum : ℝ) / (eDen : ℝ))) target := by
  unfold checkSwRatExpPosLeSci at h
  by_cases hbad : rDen = 0 ∨ eDen = 0 ∨ target.isWF = false
  · have hbb : (rDen == 0 || eDen == 0 || !target.isWF) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp only [hbb, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨hrDen_ne, heDen_ne, hwf_ne⟩
    have hwf : target.isWF = true := Bool.eq_true_of_not_eq_false hwf_ne
    have hbb : (rDen == 0 || eDen == 0 || !target.isWF) = false := by
      simp [beq_false_of_ne hrDen_ne, beq_false_of_ne heDen_ne, hwf]
    simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr0 : rNum = 0
    · subst hr0
      exact ⟨SciHi.mant_nonneg_of_isWF hwf, by simp; exact SciHi.val_nonneg_of_isWF hwf⟩
    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht0 : target.mant ≤ 0
      · simp only [bleInt_eq, decide_eq_true ht0, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
      · simp only [bleInt_eq, decide_eq_false ht0, Bool.false_eq_true, ↓reduceIte] at h
        have hrDen_pos : 0 < rDen := Nat.pos_of_ne_zero hrDen_ne
        have heDen_pos : 0 < eDen := Nat.pos_of_ne_zero heDen_ne
        have hexp := expPosHi20_sound heDen_pos hsmall
        generalize expPosHi20 eNum eDen = me at hexp h
        rcases me with ⟨mHi, eHi⟩
        rcases hexp with ⟨hm_pos, hexp_ge⟩
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        have hrhs_pos : (0 : ℤ) < (rDen : ℤ) * target.mant :=
          mul_pos (Int.natCast_pos.mpr hrDen_pos) (by lia)
        have hcross : (((rNum : ℤ) * mHi : ℤ) : ℝ) * (10 : ℝ) ^ eHi ≤
            (((rDen : ℤ) * target.mant : ℤ) : ℝ) * (10 : ℝ) ^ target.exp10 := by
          set diff := eHi - target.exp10
          by_cases hd0 : 0 ≤ diff
          · simp only [decide_eq_true hd0, ↓reduceIte] at h
            by_cases h200 : 200 < diff
            · simp only [bltInt_eq, decide_eq_true h200, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
            · simp only [bltInt_eq, decide_eq_false h200, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at h
              have hlt : diff.toNat < 2 ^ 64 := by lia
              have h1 : (((rNum : ℤ) * mHi : ℤ) : ℝ) * (10 : ℝ) ^ diff.toNat ≤
                  (((rDen : ℤ) * target.mant : ℤ) : ℝ) := by
                have := (Int.cast_le (R := ℝ)).mpr h
                simpa [swPow10Int_real hlt] using this
              have heq : eHi = (diff.toNat : ℤ) + target.exp10 := by
                rw [Int.toNat_of_nonneg hd0]; ring
              rw [heq, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right h1 (zpow_pos h10 target.exp10).le
          · simp only [decide_eq_false hd0, Bool.false_eq_true, ↓reduceIte] at h
            set negD := (-diff).toNat
            have hneg_eq : (negD : ℤ) = -diff := Int.toNat_of_nonneg (by lia)
            have heq : target.exp10 = (negD : ℤ) + eHi := by lia
            split_ifs at h with h200
            · simp only [decide_eq_true_eq] at h
              have h200' : 200 ≤ negD := Nat.ble_eq.mp h200
              have hrhs_nnR : (0 : ℝ) ≤ (((rDen : ℤ) * target.mant : ℤ) : ℝ) := by
                simpa using (Int.cast_le (R := ℝ)).mpr hrhs_pos.le
              have h1 : (((rNum : ℤ) * mHi : ℤ) : ℝ) ≤
                  (((rDen : ℤ) * target.mant : ℤ) : ℝ) * (10 : ℝ) ^ (200 : ℕ) := by
                have := (Int.cast_le (R := ℝ)).mpr h
                simpa [swPow10Int_real (show 200 < 2 ^ 64 by norm_num)] using this
              have h2 : (10 : ℝ) ^ (200 : ℕ) ≤ (10 : ℝ) ^ negD := pow_le_pow_right₀ (by norm_num) h200'
              rw [heq, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (h1.trans (mul_le_mul_of_nonneg_left h2 hrhs_nnR))
                (zpow_pos h10 eHi).le
            · simp only [decide_eq_true_eq] at h
              have h200' : negD < 200 := by simp only [Nat.ble_eq] at h200; lia
              have hlt : negD < 2 ^ 64 := by lia
              have h1 : (((rNum : ℤ) * mHi : ℤ) : ℝ) ≤
                  (((rDen : ℤ) * target.mant : ℤ) : ℝ) * (10 : ℝ) ^ negD := by
                have := (Int.cast_le (R := ℝ)).mpr h
                simpa [swPow10Int_real hlt] using this
              rw [heq, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right h1 (zpow_pos h10 eHi).le
        refine ⟨SciHi.mant_nonneg_of_isWF hwf, ?_⟩
        have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrDen_pos
        calc ((rNum : ℝ) / (rDen : ℝ)) * Real.exp ((eNum : ℝ) / (eDen : ℝ))
            ≤ ((rNum : ℝ) / (rDen : ℝ)) * ((mHi : ℝ) * (10 : ℝ) ^ eHi) :=
              mul_le_mul_of_nonneg_left hexp_ge (div_nonneg (Nat.cast_nonneg _) hrDenR.le)
          _ = ((((rNum : ℤ) * mHi : ℤ) : ℝ) * (10 : ℝ) ^ eHi) / (rDen : ℝ) := by push_cast; ring
          _ ≤ ((((rDen : ℤ) * target.mant : ℤ) : ℝ) * (10 : ℝ) ^ target.exp10) / (rDen : ℝ) :=
              div_le_div_of_nonneg_right hcross hrDenR.le
          _ = target.val := by unfold SciHi.val; push_cast; field_simp [hrDenR.ne']

private theorem log_ratio_eq_integral_atanh {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) = ∫ t in (0 : ℝ)..x, 2 / (1 - t ^ 2) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have hd1 := ((hasDerivAt_id t).const_add (1 : ℝ)).log h1p
    have hd2 := ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1m
    have h1m2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1, ht.2]
    refine (hd1.sub hd2).congr_deriv ?_
    simp only [id_eq]; field_simp [h1p, h1m, h1m2]; ring
  have hcont : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (Set.uIcc 0 x) := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hne).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [hftc]
  simp only [add_zero, sub_zero, Real.log_one, sub_self, sub_zero]
  rw [Real.log_div (by linarith : (0 : ℝ) < 1 + x).ne' (by linarith : (0 : ℝ) < 1 - x).ne']

private theorem atanh_series_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 1 / 3) :
    (∑ j ∈ Finset.range 22, 2 * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) ≤
      Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      (∑ j ∈ Finset.range 22, 2 * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
        (2 * x ^ 45) / 40 := by
  have hx1 : x < 1 := by linarith
  rw [log_ratio_eq_integral_atanh hx0 hx1]
  have hint_poly : ∀ (n : ℕ), ∫ t in (0 : ℝ)..x, (2 : ℝ) * t ^ n = 2 * x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    push_cast; ring
  have hcont_sum : ∀ (m : ℕ), Continuous (fun t : ℝ => ∑ j ∈ Finset.range m, (2 : ℝ) * t ^ (2 * j)) := by
    intro m; induction m with
    | zero => simpa using continuous_const
    | succ m ih =>
      have : (fun t : ℝ => ∑ j ∈ Finset.range (m + 1), (2 : ℝ) * t ^ (2 * j)) =
          fun t => (∑ j ∈ Finset.range m, (2 : ℝ) * t ^ (2 * j)) + (2 : ℝ) * t ^ (2 * m) := by
        ext t; exact Finset.sum_range_succ _ m
      rw [this]; exact ih.add (continuous_const.mul (continuous_pow (2 * m)))
  have hsum_int : ∀ (m : ℕ), ∫ t in (0 : ℝ)..x, (∑ j ∈ Finset.range m, (2 : ℝ) * t ^ (2 * j)) =
      ∑ j ∈ Finset.range m, 2 * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hfn : (fun t : ℝ => ∑ j ∈ Finset.range (m + 1), (2 : ℝ) * t ^ (2 * j)) =
          fun t => (∑ j ∈ Finset.range m, (2 : ℝ) * t ^ (2 * j)) + (2 : ℝ) * t ^ (2 * m) := by
        ext t; exact Finset.sum_range_succ _ m
      have hi1 : IntervalIntegrable (fun t : ℝ => ∑ j ∈ Finset.range m, (2 : ℝ) * t ^ (2 * j)) MeasureTheory.volume 0 x :=
        (hcont_sum m).intervalIntegrable 0 x
      have hi2 : IntervalIntegrable (fun t : ℝ => (2 : ℝ) * t ^ (2 * m)) MeasureTheory.volume 0 x :=
        (continuous_const.mul (continuous_pow (2 * m))).intervalIntegrable 0 x
      rw [hfn, intervalIntegral.integral_add hi1 hi2, ih, hint_poly (2 * m), Finset.sum_range_succ]
  have hsum_int22 := hsum_int 22
  have hcont_rhs : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (Set.uIcc 0 x) := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hne).continuousWithinAt
  have hgeom : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 →
      (∑ j ∈ Finset.range 22, (2 : ℝ) * t ^ (2 * j)) ≤ 2 / (1 - t ^ 2) ∧
      2 / (1 - t ^ 2) ≤ (∑ j ∈ Finset.range 22, (2 : ℝ) * t ^ (2 * j)) + (9 / 4 : ℝ) * t ^ 44 := by
    intro t ht0 ht3
    have h1mt : 0 < 1 - t ^ 2 := by nlinarith
    have h1mt_ge : (8 / 9 : ℝ) ≤ 1 - t ^ 2 := by nlinarith
    have hsum_id : (1 - t ^ 2) * ∑ j ∈ Finset.range 22, t ^ (2 * j) = 1 - t ^ 44 := by
      have hg := geom_sum_mul (t ^ 2) 22
      have hpow : ∀ j ∈ Finset.range 22, (t ^ 2) ^ j = t ^ (2 * j) := fun j _ => by rw [← pow_mul]
      have h1 : (∑ j ∈ Finset.range 22, (t ^ 2) ^ j) * (t ^ 2 - 1) = t ^ 44 - 1 := by
        simpa [← pow_mul] using hg
      rw [Finset.sum_congr rfl hpow] at h1
      linarith
    have h2sum : ∑ j ∈ Finset.range 22, (2 : ℝ) * t ^ (2 * j) = 2 * (1 - t ^ 44) / (1 - t ^ 2) := by
      rw [← Finset.mul_sum, eq_div_iff h1mt.ne']
      linarith [hsum_id]
    rw [h2sum]
    constructor
    · apply div_le_div_of_nonneg_right _ h1mt.le
      have : 0 ≤ t ^ 44 := pow_nonneg ht0 44
      linarith
    · have hrem : 2 / (1 - t ^ 2) - 2 * (1 - t ^ 44) / (1 - t ^ 2) = 2 * t ^ 44 / (1 - t ^ 2) := by
        field_simp [h1mt.ne']; ring
      have hbd : 2 * t ^ 44 / (1 - t ^ 2) ≤ (9 / 4 : ℝ) * t ^ 44 := by
        rw [div_le_iff₀ h1mt]
        have : 0 ≤ t ^ 44 := pow_nonneg ht0 44
        nlinarith
      linarith
  constructor
  · rw [← hsum_int22]
    refine intervalIntegral.integral_mono_on hx0 ((hcont_sum 22).intervalIntegrable 0 x)
      hcont_rhs.intervalIntegrable fun t ht => (hgeom t ht.1 (ht.2.trans hx3)).1
  · have hrem_int : ∫ t in (0 : ℝ)..x, (9 / 4 : ℝ) * t ^ 44 = (2 * x ^ 45) / 40 := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero]; ring
    rw [← hsum_int22, ← hrem_int, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_mono_on hx0 hcont_rhs.intervalIntegrable
        (((hcont_sum 22).add (continuous_const.mul (continuous_pow 44))).intervalIntegrable 0 x)
        fun t ht => (hgeom t ht.1 (ht.2.trans hx3)).2
    · exact (hcont_sum 22).intervalIntegrable 0 x
    · exact (continuous_const.mul (continuous_pow 44)).intervalIntegrable 0 x

private theorem swAtanh2LoLoop_le : ∀ (f j u w pwr acc : ℕ),
    0 < w →
    (pwr : ℝ) ≤ 2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) →
    (acc : ℝ) ≤ (SW_PREC : ℝ) * ∑ i ∈ Finset.range j, 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) →
    (swAtanh2LoLoop f j u w pwr acc : ℝ) ≤
      (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + f), 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)
  | 0, _, _, _, _, _, _, _, hacc => by simpa [swAtanh2LoLoop] using hacc
  | f + 1, j, u, w, pwr, acc, hw, hpwr, hacc => by
    unfold swAtanh2LoLoop
    have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
    have h2j1 : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
    have hterm : ((pwr / (2 * j + 1) : ℕ) : ℝ) ≤
        (SW_PREC : ℝ) * (2 * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
      have hdiv : ((pwr / (2 * j + 1) : ℕ) : ℝ) ≤ (pwr : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ h2j1]; exact_mod_cast Nat.div_mul_le_self pwr (2 * j + 1)
      refine hdiv.trans ?_
      rw [show (SW_PREC : ℝ) * (2 * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) =
          (2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ) by ring]
      exact div_le_div_of_nonneg_right hpwr h2j1.le
    have hnext_pwr : ((pwr * u * u / (w * w) : ℕ) : ℝ) ≤
        2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * (j + 1) + 1) := by
      have hdiv : ((pwr * u * u / (w * w) : ℕ) : ℝ) ≤ ((pwr * u * u : ℕ) : ℝ) / ((w * w : ℕ) : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (mul_pos hw hw))]
        exact_mod_cast Nat.div_mul_le_self (pwr * u * u) (w * w)
      refine hdiv.trans ?_
      push_cast
      have hpow : ((u : ℝ) / (w : ℝ)) ^ (2 * (j + 1) + 1) =
          ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) * ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by lia, pow_add, sq]; ring
      rw [hpow]
      calc (pwr : ℝ) * (u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))
          = (pwr : ℝ) * ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) := by ring
        _ ≤ (2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1)) *
              ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) :=
            mul_le_mul_of_nonneg_right hpwr (by positivity)
        _ = _ := by ring
    have hacc' : ((acc + pwr / (2 * j + 1) : ℕ) : ℝ) ≤
        (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + 1), 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, Nat.cast_add]; exact add_le_add hacc hterm
    have ih := swAtanh2LoLoop_le f (j + 1) u w (pwr * u * u / (w * w)) (acc + pwr / (2 * j + 1)) hw hnext_pwr hacc'
    have hidx : j + 1 + f = j + (f + 1) := by lia
    rwa [hidx] at ih

private theorem swAtanh2HiLoop_ge : ∀ (f j u w pwr acc : ℕ),
    0 < w →
    2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) ≤ (pwr : ℝ) →
    (SW_PREC : ℝ) * ∑ i ∈ Finset.range j, 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤ (acc : ℝ) →
    let res := swAtanh2HiLoop f j u w pwr acc
    2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * (j + f) + 1) ≤ (res.1 : ℝ) ∧
    (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + f), 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤ (res.2 : ℝ)
  | 0, _, _, _, _, _, _, hpwr, hacc => by
    simp only [swAtanh2HiLoop, Nat.add_zero]; exact ⟨hpwr, hacc⟩
  | f + 1, j, u, w, pwr, acc, hw, hpwr, hacc => by
    unfold swAtanh2HiLoop
    have h2j1 : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
    have hterm : (SW_PREC : ℝ) * (2 * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) ≤
        (swCeilDivN pwr (2 * j + 1) : ℝ) := by
      have hcd := swCeilDivN_le (n := pwr) (d := 2 * j + 1) (by lia)
      refine le_trans ?_ hcd
      rw [show (SW_PREC : ℝ) * (2 * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) =
          (2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ) by ring]
      exact div_le_div_of_nonneg_right hpwr h2j1.le
    have hnext_pwr : 2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * (j + 1) + 1) ≤
        (swCeilDivN (pwr * u * u) (w * w) : ℝ) := by
      have hcd := swCeilDivN_le (n := pwr * u * u) (d := w * w) (mul_pos hw hw)
      refine le_trans ?_ hcd
      push_cast
      have hpow : ((u : ℝ) / (w : ℝ)) ^ (2 * (j + 1) + 1) =
          ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) * ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by lia, pow_add, sq]; ring
      rw [hpow]
      calc 2 * (SW_PREC : ℝ) * (((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) * ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))))
          = (2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1)) *
              ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) := by ring
        _ ≤ (pwr : ℝ) * ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) :=
            mul_le_mul_of_nonneg_right hpwr (by positivity)
        _ = (pwr : ℝ) * (u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ)) := by ring
    have hacc' : (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + 1), 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤
        ((acc + swCeilDivN pwr (2 * j + 1) : ℕ) : ℝ) := by
      have hcast : ((acc + swCeilDivN pwr (2 * j + 1) : ℕ) : ℝ) = (acc : ℝ) + (swCeilDivN pwr (2 * j + 1) : ℝ) :=
        Nat.cast_add _ _
      rw [Finset.sum_range_succ, mul_add, hcast]
      exact add_le_add hacc hterm
    have ih := swAtanh2HiLoop_ge f (j + 1) u w (swCeilDivN (pwr * u * u) (w * w))
      (acc + swCeilDivN pwr (2 * j + 1)) hw hnext_pwr hacc'
    have hidx : j + 1 + f = j + (f + 1) := by lia
    rwa [hidx] at ih

theorem atanh2Lo22_sound {u w : ℕ} (hw : 0 < w) (h3 : 3 * u ≤ w) :
    (atanh2Lo22 u w : ℝ) / (SW_PREC : ℝ) ≤ Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) := by
  unfold atanh2Lo22
  by_cases hu : u = 0
  · subst hu; simp [hw.ne']
  · simp only [beq_false_of_ne hw.ne', beq_false_of_ne hu, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
    set x : ℝ := (u : ℝ) / (w : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx3 : x ≤ 1 / 3 := by
      dsimp [x]; rw [div_le_div_iff₀ hwR (by norm_num)]; exact_mod_cast (show u * 3 ≤ 1 * w by lia)
    have hrat : ((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ)) = (1 + x) / (1 - x) := by
      dsimp [x]; field_simp [hwR.ne']
    rw [hrat, div_le_iff₀ (Nat.cast_pos.mpr SW_PREC_pos)]
    have hp0 : ((2 * SW_PREC * u / w : ℕ) : ℝ) ≤ 2 * (SW_PREC : ℝ) * x ^ 1 := by
      rw [pow_one]
      have hdiv : ((2 * SW_PREC * u / w : ℕ) : ℝ) ≤ ((2 * SW_PREC * u : ℕ) : ℝ) / (w : ℝ) := by
        rw [le_div_iff₀ hwR]; exact_mod_cast Nat.div_mul_le_self (2 * SW_PREC * u) w
      refine hdiv.trans (le_of_eq ?_)
      dsimp [x]; push_cast; ring
    have hloop := swAtanh2LoLoop_le 22 0 u w (2 * SW_PREC * u / w) 0 hw hp0 (by simp)
    have hser := (atanh_series_bounds hx0 hx3).1
    have hle := hloop.trans (mul_le_mul_of_nonneg_left hser (Nat.cast_nonneg _))
    simpa [mul_comm] using hle

theorem atanh2Hi22_sound {u w : ℕ} (hw : 0 < w) (h3 : 3 * u ≤ w) :
    Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) ≤ (atanh2Hi22 u w : ℝ) / (SW_PREC : ℝ) := by
  unfold atanh2Hi22
  by_cases hu : u = 0
  · subst hu; simp [hw.ne']
  · simp only [beq_false_of_ne hw.ne', beq_false_of_ne hu, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
    set x : ℝ := (u : ℝ) / (w : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx3 : x ≤ 1 / 3 := by
      dsimp [x]; rw [div_le_div_iff₀ hwR (by norm_num)]; exact_mod_cast (show u * 3 ≤ 1 * w by lia)
    have hrat : ((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ)) = (1 + x) / (1 - x) := by
      dsimp [x]; field_simp [hwR.ne']
    rw [hrat, le_div_iff₀ (Nat.cast_pos.mpr SW_PREC_pos)]
    have hp0 : 2 * (SW_PREC : ℝ) * x ^ 1 ≤ (swCeilDivN (2 * SW_PREC * u) w : ℝ) := by
      rw [pow_one]
      have hcd := swCeilDivN_le (n := 2 * SW_PREC * u) hw
      refine le_trans (le_of_eq ?_) hcd
      dsimp [x]; push_cast; ring
    have hloop := swAtanh2HiLoop_ge 22 0 u w (swCeilDivN (2 * SW_PREC * u) w) 0 hw hp0 (by simp)
    generalize swAtanh2HiLoop 22 0 u w (swCeilDivN (2 * SW_PREC * u) w) 0 = pair at hloop ⊢
    rcases pair with ⟨pEnd, sumTerms⟩
    rcases hloop with ⟨hpEnd, hsum⟩
    have htail : (SW_PREC : ℝ) * ((2 * x ^ 45) / 40) ≤ (swCeilDivN pEnd 40 : ℝ) := by
      have hcd := swCeilDivN_le (n := pEnd) (d := 40) (by norm_num)
      refine le_trans ?_ hcd
      rw [show (SW_PREC : ℝ) * ((2 * x ^ 45) / 40) = (2 * (SW_PREC : ℝ) * x ^ 45) / 40 by ring]
      exact div_le_div_of_nonneg_right (by simpa [x] using hpEnd) (by norm_num)
    have hser := (atanh_series_bounds hx0 hx3).2
    have hmul := mul_le_mul_of_nonneg_left hser (Nat.cast_nonneg SW_PREC)
    rw [mul_add] at hmul
    push_cast
    have hsum' : (SW_PREC : ℝ) * ∑ j ∈ Finset.range 22, 2 * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) ≤ (sumTerms : ℝ) := by
      simpa [x] using hsum
    linarith

theorem LOG2_LO22_sound : (LOG2_LO22 : ℝ) / (SW_PREC : ℝ) ≤ Real.log 2 := by
  have h := atanh2Lo22_sound (u := 1) (w := 3) (by norm_num) (by norm_num)
  norm_num at h; exact h

theorem LOG2_HI22_sound : Real.log 2 ≤ (LOG2_HI22 : ℝ) / (SW_PREC : ℝ) := by
  have h := atanh2Hi22_sound (u := 1) (w := 3) (by norm_num) (by norm_num)
  norm_num at h; exact h

private theorem swLog2Floor_spec : ∀ (f num d2k k : ℕ),
    0 < d2k → d2k ≤ num → num < d2k * 2 ^ (f + 1) →
    let res := swLog2Floor f num d2k k
    res.1 = d2k * 2 ^ (res.2 - k) ∧ k ≤ res.2 ∧ res.1 ≤ num ∧ num < 2 * res.1
  | 0, num, d2k, k, _, hle, hlt => by
    dsimp only [swLog2Floor]
    simp only [Nat.sub_self, pow_zero, mul_one, le_refl, true_and]
    exact ⟨hle, by simpa [pow_one, mul_comm] using hlt⟩
  | f + 1, num, d2k, k, hd, hle, hlt => by
    dsimp only [swLog2Floor]
    split_ifs with h2
    · have h2' : 2 * d2k ≤ num := Nat.ble_eq.mp h2
      have hlt' : num < (2 * d2k) * 2 ^ (f + 1) := by
        have hp : 2 ^ (f + 1 + 1) = 2 * 2 ^ (f + 1) := by ring
        rw [hp] at hlt; linarith
      obtain ⟨heq, hk1, h1, h2''⟩ := swLog2Floor_spec f num (2 * d2k) (k + 1) (by lia) h2' hlt'
      refine ⟨?_, by lia, h1, h2''⟩
      rw [heq]
      have hpow : 2 ^ ((swLog2Floor f num (2 * d2k) (k + 1)).2 - k) =
          2 * 2 ^ ((swLog2Floor f num (2 * d2k) (k + 1)).2 - (k + 1)) := by
        have hsub : (swLog2Floor f num (2 * d2k) (k + 1)).2 - k =
            ((swLog2Floor f num (2 * d2k) (k + 1)).2 - (k + 1)) + 1 := by lia
        rw [hsub, pow_succ]; ring
      rw [hpow]; ring
    · dsimp only
      simp only [Nat.sub_self, pow_zero, mul_one, le_refl, true_and]
      have h2' : num < 2 * d2k := by simp only [Nat.ble_eq] at h2; lia
      exact ⟨hle, h2'⟩

private theorem lt_mul_two_pow_200 {n d : ℕ} (hd : 0 < d) (hn : n < 2 ^ 20) :
    n < d * 2 ^ 200 :=
  lt_of_lt_of_le hn (le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide : 20 ≤ 200))
    (Nat.le_mul_of_pos_left _ hd))

theorem logPosHi22_sound {num den : ℕ} (hden : 0 < den) (hge : den ≤ num) (hlt : num < den * 2 ^ 200) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (logPosHi22 num den : ℝ) / (SW22 : ℝ) := by
  unfold logPosHi22
  by_cases heq : num = den
  · subst heq
    have hc : (num == 0 || decide (num ≤ num)) = true := by simp
    simp only [hc, ↓reduceIte, Int.cast_zero, zero_div]
    rw [div_self (Nat.cast_ne_zero.mpr hden.ne'), Real.log_one]
  · have hlt_dn : ¬ num ≤ den := Nat.not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
    have hc : (den == 0 || decide (num ≤ den)) = false := by
      simp [beq_false_of_ne hden.ne', decide_eq_false hlt_dn]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hfuel : ∀ f : ℕ, 200 ≤ f + 1 → num < den * 2 ^ (f + 1) := fun f hf =>
      lt_of_lt_of_le hlt (Nat.mul_le_mul_left den (Nat.pow_le_pow_right (Nat.succ_pos 1) hf))
    have hsp := swLog2Floor_spec 1024 num den 0 hden hge (hfuel 1024 (by decide))
    clear hlt hfuel
    generalize swLog2Floor 1024 num den 0 = pair at hsp ⊢
    rcases pair with ⟨d2k, k⟩
    rcases hsp with ⟨hd2k_eq, _, hle_num, hlt_2d⟩
    simp only [Nat.sub_zero] at hd2k_eq
    have hd2k_pos : 0 < d2k := by rw [hd2k_eq]; exact mul_pos hden (pow_pos two_pos k)
    set u := num - d2k
    set w := num + d2k
    have hw_pos : 0 < w := by lia
    have h3u : 3 * u ≤ w := by lia
    have hat := atanh2Hi22_sound hw_pos h3u
    have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) =
        (k : ℝ) * Real.log 2 + Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) := by
      have hwu : ((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ)) = (num : ℝ) / (d2k : ℝ) := by
        have hwR : (w : ℝ) = (num : ℝ) + (d2k : ℝ) := by dsimp [w]; push_cast; rfl
        have huR : (u : ℝ) = (num : ℝ) - (d2k : ℝ) := by dsimp [u]; exact Nat.cast_sub hle_num
        rw [hwR, huR]
        have hd2kR : (d2k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd2k_pos.ne'
        field_simp [hd2kR]; ring
      rw [hwu, hd2k_eq]
      have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
      have hnumR : (num : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by intro h; subst h; lia)).ne'
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdiv_eq : (num : ℝ) / ((den * 2 ^ k : ℕ) : ℝ) = ((num : ℝ) / (den : ℝ)) / (2 : ℝ) ^ k := by
        push_cast; rw [div_div]
      rw [hdiv_eq, Real.log_div (div_ne_zero hnumR hdenR) h2k_pos.ne', Real.log_pow]
      ring
    rw [hlog_eq, ← show ((SW_PREC : ℤ) : ℝ) = (SW22 : ℝ) by exact_mod_cast SW_PREC_eq_SW22]
    push_cast
    conv_rhs => rw [add_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left LOG2_HI22_sound (Nat.cast_nonneg k)) hat

theorem logPosHi18_sound {num den : ℕ} (hden : 0 < den) (hge : den ≤ num) (hlt : num < den * 2 ^ 200) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (logPosHi18 num den : ℝ) / (SW18 : ℝ) := by
  have h22 := logPosHi22_sound hden hge hlt
  clear hlt
  unfold logPosHi18
  unfold logPosHi22 at h22
  by_cases heq : num = den
  · subst heq
    have hc : (num == 0 || decide (num ≤ num)) = true := by simp
    simp only [hc, ↓reduceIte, Int.cast_zero, zero_div]
    rw [div_self (Nat.cast_ne_zero.mpr hden.ne'), Real.log_one]
  · have hlt_dn : ¬ num ≤ den := Nat.not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
    have hc : (den == 0 || decide (num ≤ den)) = false := by
      simp [beq_false_of_ne hden.ne', decide_eq_false hlt_dn]
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h22 ⊢
    generalize swLog2Floor 1024 num den 0 = pair at h22 ⊢
    rcases pair with ⟨d2k, k⟩
    set v22 := k * LOG2_HI22 + atanh2Hi22 (num - d2k) (num + d2k)
    have hcd := swCeilDivN_le (n := v22) (d := 10000) (by norm_num)
    simp only [Nat.cast_ofNat] at hcd
    have hS : (SW22 : ℝ) = 10000 * (SW18 : ℝ) := by unfold SW22 SW18; norm_num
    refine h22.trans ?_
    rw [hS, ← div_div, Int.cast_natCast, Int.cast_natCast]
    exact div_le_div_of_nonneg_right hcd SW18_real_pos.le

theorem logPosLo18_sound {num den : ℕ} (hden : 0 < den) (hge : den ≤ num) (hlt : num < den * 2 ^ 200) :
    (logPosLo18 num den : ℝ) / (SW18 : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  unfold logPosLo18
  by_cases heq : num = den
  · subst heq
    have hc : (num == 0 || decide (num ≤ num)) = true := by simp
    simp only [hc, ↓reduceIte, Int.cast_zero, zero_div]
    rw [div_self (Nat.cast_ne_zero.mpr hden.ne'), Real.log_one]
  · have hlt_dn : ¬ num ≤ den := Nat.not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
    have hc : (den == 0 || decide (num ≤ den)) = false := by
      simp [beq_false_of_ne hden.ne', decide_eq_false hlt_dn]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hfuel : ∀ f : ℕ, 200 ≤ f + 1 → num < den * 2 ^ (f + 1) := fun f hf =>
      lt_of_lt_of_le hlt (Nat.mul_le_mul_left den (Nat.pow_le_pow_right (Nat.succ_pos 1) hf))
    have hsp := swLog2Floor_spec 1024 num den 0 hden hge (hfuel 1024 (by decide))
    clear hlt hfuel
    generalize swLog2Floor 1024 num den 0 = pair at hsp ⊢
    rcases pair with ⟨d2k, k⟩
    rcases hsp with ⟨hd2k_eq, _, hle_num, hlt_2d⟩
    simp only [Nat.sub_zero] at hd2k_eq
    have hd2k_pos : 0 < d2k := by rw [hd2k_eq]; exact mul_pos hden (pow_pos two_pos k)
    set u := num - d2k
    set w := num + d2k
    have hat := atanh2Lo22_sound (by lia : 0 < w) (by lia : 3 * u ≤ w)
    have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) =
        (k : ℝ) * Real.log 2 + Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) := by
      have hwu : ((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ)) = (num : ℝ) / (d2k : ℝ) := by
        have hwR : (w : ℝ) = (num : ℝ) + (d2k : ℝ) := by dsimp [w]; push_cast; rfl
        have huR : (u : ℝ) = (num : ℝ) - (d2k : ℝ) := by dsimp [u]; exact Nat.cast_sub hle_num
        rw [hwR, huR]
        have hd2kR : (d2k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd2k_pos.ne'
        field_simp [hd2kR]; ring
      rw [hwu, hd2k_eq]
      have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
      have hnumR : (num : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdiv_eq : (num : ℝ) / ((den * 2 ^ k : ℕ) : ℝ) = ((num : ℝ) / (den : ℝ)) / (2 : ℝ) ^ k := by
        push_cast; rw [div_div]
      rw [hdiv_eq, Real.log_div (div_ne_zero hnumR hdenR) h2k_pos.ne', Real.log_pow]
      ring
    set v22 := k * LOG2_LO22 + atanh2Lo22 u w
    have hdiv : ((v22 / 10000 : ℕ) : ℝ) ≤ (v22 : ℝ) / 10000 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self v22 10000
    have hS : (SW_PREC : ℝ) = (SW18 : ℝ) * 10000 := by unfold SW_PREC SW18; norm_num
    rw [hlog_eq, Int.cast_natCast]
    calc ((v22 / 10000 : ℕ) : ℝ) / (SW18 : ℝ)
        ≤ ((v22 : ℝ) / 10000) / (SW18 : ℝ) := div_le_div_of_nonneg_right hdiv SW18_real_pos.le
      _ = (v22 : ℝ) / (SW_PREC : ℝ) := by rw [div_div, mul_comm, ← hS]
      _ = (k : ℝ) * ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ)) + (atanh2Lo22 u w : ℝ) / (SW_PREC : ℝ) := by
          dsimp [v22]; push_cast; rw [add_div, mul_div_assoc]
      _ ≤ (k : ℝ) * Real.log 2 + Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) := add_le_add (mul_le_mul_of_nonneg_left LOG2_LO22_sound (Nat.cast_nonneg k)) hat

theorem checkKernelMomentsCert_sound {grids : SharedPrimeGrids}
    (h : checkKernelMomentsCert grids = true) :
    SciHi.MemUpper (Real.exp (3 / 2000 : ℝ)) grids.expThreeHalfDelta ∧
    (let s := Real.exp (3 / 2000 : ℝ)
     SciHi.MemUpper ((∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / s)
       grids.linearMomentsSci.1 ∧
     SciHi.MemUpper ((∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / s)
       grids.linearMomentsSci.2.1 ∧
     SciHi.MemUpper ((∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / s)
       grids.linearMomentsSci.2.2) ∧
    (SciHi.MemUpper (∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
       grids.betaMomentsSci.1 ∧
     SciHi.MemUpper (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
       grids.betaMomentsSci.2.1 ∧
     SciHi.MemUpper (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
       grids.betaMomentsSci.2.2) := by
  unfold checkKernelMomentsCert at h
  rcases hbr : swBetaLoop 2048 0 0 0 0 with ⟨r0, r1, r2⟩
  rw [hbr] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hokExp, ⟨⟨hokL0, hokL1⟩, hokL2⟩⟩, ⟨⟨hokB0, hokB1⟩, hokB2⟩⟩

  have hexp32 : SciHi.MemUpper (Real.exp (3 / 2000 : ℝ)) grids.expThreeHalfDelta := by
    have h1 := checkSwRatExpPosLeSci_sound (rNum := 1) (rDen := 1) (eNum := 3) (eDen := 2000)
      (by norm_num) hokExp
    simpa using h1

  have hlin := linearKernelMoment_bounds (Δ := 1 / 1000) (by norm_num) (by norm_num)
  have hlf : Real.log 2000 ≤ (logPosHi18 2000 1 : ℝ) / (SW18 : ℝ) := by
    simpa using logPosHi18_sound (num := 2000) (den := 1) one_pos (by norm_num)
      (lt_mul_two_pow_200 one_pos (by norm_num))
  have hl5 : Real.log 5 ≤ (logPosHi18 5 1 : ℝ) / (SW18 : ℝ) := by
    simpa using logPosHi18_sound (num := 5) (den := 1) one_pos (by norm_num)
      (lt_mul_two_pow_200 one_pos (by norm_num))
  have hlf_nn : 0 ≤ Real.log 2000 := Real.log_nonneg (by norm_num)
  have hl5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlf2 : Real.log 2000 ^ 2 ≤ (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1) : ℝ) / (SW18 : ℝ) := by
    rw [sq]; exact mulHi18_sound hlf_nn hlf_nn hlf hlf
  have hlf3 : Real.log 2000 ^ 3 ≤
      (mulHi18 (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) (logPosHi18 2000 1) : ℝ) / (SW18 : ℝ) := by
    rw [show Real.log 2000 ^ 3 = Real.log 2000 ^ 2 * Real.log 2000 by ring]
    exact mulHi18_sound (sq_nonneg _) hlf_nn hlf2 hlf
  have hl52 : Real.log 5 ^ 2 ≤ (mulHi18 (logPosHi18 5 1) (logPosHi18 5 1) : ℝ) / (SW18 : ℝ) := by
    rw [sq]; exact mulHi18_sound hl5_nn hl5_nn hl5 hl5
  have hs_pos : 0 < Real.exp (3 / 2000 : ℝ) := Real.exp_pos _
  have hL0_le : (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
      Real.exp (3 / 2000 : ℝ) ≤ ((ceilDiv (5 * SW18) 3 + logPosHi18 2000 1 : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hdiv : (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
        Real.exp (3 / 2000 : ℝ) ≤ 5 / 3 + Real.log 2000 := by
      rw [div_le_iff₀ hs_pos]; linarith [show 3 * (1 / 1000 : ℝ) / 2 = 3 / 2000 by norm_num,
        show (2 : ℝ) / (1 / 1000 : ℝ) = 2000 by norm_num, hlin.1]
    have hc53 : (5 / 3 : ℝ) ≤ (ceilDiv (5 * SW18) 3 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (5 * SW18) (by norm_num : (0 : ℤ) < 3)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]; linarith
    push_cast; rw [add_div]; linarith
  have hL1_le : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
      Real.exp (3 / 2000 : ℝ) ≤
      ((ceilDiv (2 * logPosHi18 5 1) 3 +
        (ceilDiv (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) 2 + ceilDiv (4 * 1999 * SW18) 2000) +
        logPosHi18 2000 1 + SW18 + ceilDiv (2 * SW18) 2000 : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hdiv : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
        Real.exp (3 / 2000 : ℝ) ≤
        (2 / 3) * Real.log 5 + (Real.log 2000 ^ 2 / 2 + 4 * (1 - 1 / 2000)) + Real.log 2000 + 1 + 2 / 2000 := by
      rw [div_le_iff₀ hs_pos]; linarith [show 3 * (1 / 1000 : ℝ) / 2 = 3 / 2000 by norm_num,
        show (2 : ℝ) / (1 / 1000 : ℝ) = 2000 by norm_num, hlin.2.1]
    have hc1 : (2 / 3 : ℝ) * Real.log 5 ≤ (ceilDiv (2 * logPosHi18 5 1) 3 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (2 * logPosHi18 5 1) (by norm_num : (0 : ℤ) < 3)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]
      have hl5' : Real.log 5 * (SW18 : ℝ) ≤ (logPosHi18 5 1 : ℝ) := (le_div_iff₀ SW18_real_pos).mp hl5
      linarith
    have hc2 : Real.log 2000 ^ 2 / 2 ≤ (ceilDiv (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) 2 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) (by norm_num : (0 : ℤ) < 2)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]
      have hlf2' : Real.log 2000 ^ 2 * (SW18 : ℝ) ≤ (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1) : ℝ) :=
        (le_div_iff₀ SW18_real_pos).mp hlf2
      linarith
    have hc3 : (4 : ℝ) * (1 - 1 / 2000) ≤ (ceilDiv (4 * 1999 * SW18) 2000 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (4 * 1999 * SW18) (by norm_num : (0 : ℤ) < 2000)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]; linarith
    have hc4 : (2 / 2000 : ℝ) ≤ (ceilDiv (2 * SW18) 2000 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (2 * SW18) (by norm_num : (0 : ℤ) < 2000)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]; linarith
    have hsw1 : (SW18 : ℝ) / (SW18 : ℝ) = 1 := div_self SW18_real_pos.ne'
    push_cast; simp only [add_div, hsw1]; linarith
  have hL2_le : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
      Real.exp (3 / 2000 : ℝ) ≤
      ((ceilDiv (2 * mulHi18 (logPosHi18 5 1) (logPosHi18 5 1)) 3 +
        (ceilDiv (mulHi18 (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) (logPosHi18 2000 1)) 3 + 16 * SW18) +
        (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1) + 2 * logPosHi18 2000 1 + 2 * SW18 +
          ceilDiv (4 * logPosHi18 2000 1 + 2 * SW18) 2000 + ceilDiv (16 * SW18) (3 * 2000 * 2000)) : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hdiv : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
        Real.exp (3 / 2000 : ℝ) ≤
        (2 / 3) * Real.log 5 ^ 2 + (Real.log 2000 ^ 3 / 3 + 16) +
          (Real.log 2000 ^ 2 + 2 * Real.log 2000 + 2 + (4 * Real.log 2000 + 2) / 2000 + (16 / 3) / 2000 ^ 2) := by
      rw [div_le_iff₀ hs_pos]; linarith [show 3 * (1 / 1000 : ℝ) / 2 = 3 / 2000 by norm_num,
        show (2 : ℝ) / (1 / 1000 : ℝ) = 2000 by norm_num, hlin.2.2]
    have hc1 : (2 / 3 : ℝ) * Real.log 5 ^ 2 ≤ (ceilDiv (2 * mulHi18 (logPosHi18 5 1) (logPosHi18 5 1)) 3 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (2 * mulHi18 (logPosHi18 5 1) (logPosHi18 5 1)) (by norm_num : (0 : ℤ) < 3)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]
      have h' := (le_div_iff₀ SW18_real_pos).mp hl52; linarith
    have hc2 : Real.log 2000 ^ 3 / 3 ≤
        (ceilDiv (mulHi18 (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) (logPosHi18 2000 1)) 3 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (mulHi18 (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) (logPosHi18 2000 1)) (by norm_num : (0 : ℤ) < 3)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]
      have h' := (le_div_iff₀ SW18_real_pos).mp hlf3; linarith
    have hc3 : (4 * Real.log 2000 + 2) / 2000 ≤ (ceilDiv (4 * logPosHi18 2000 1 + 2 * SW18) 2000 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (4 * logPosHi18 2000 1 + 2 * SW18) (by norm_num : (0 : ℤ) < 2000)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]
      have h' := (le_div_iff₀ SW18_real_pos).mp hlf; linarith
    have hc4 : (16 / 3 : ℝ) / 2000 ^ 2 ≤ (ceilDiv (16 * SW18) (3 * 2000 * 2000) : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (16 * SW18) (by norm_num : (0 : ℤ) < 3 * 2000 * 2000)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]; linarith
    have hsw16 : (16 * (SW18 : ℝ)) / (SW18 : ℝ) = 16 := by field_simp [SW18_real_pos.ne']
    have hsw2 : (2 * (SW18 : ℝ)) / (SW18 : ℝ) = 2 := by field_simp [SW18_real_pos.ne']
    push_cast; simp only [add_div, hsw16, hsw2, mul_div_assoc]; linarith

  have hbeta := betaKernelMoment_riemann_plus_tail (step := 1 / 64) (by norm_num) (n := 2048) (by norm_num)
  have hbetaLoop_ge : ∀ (f j : ℕ) (m0 m1 m2 : ℤ) (s0 s1 s2 : ℝ),
      j + f ≤ 2048 →
      s0 ≤ (m0 : ℝ) / (SW18 : ℝ) → s1 ≤ (m1 : ℝ) / (SW18 : ℝ) → s2 ≤ (m2 : ℝ) / (SW18 : ℝ) →
      let res := swBetaLoop f j m0 m1 m2
      s0 + (∑ i ∈ Finset.Ico j (j + f),
        (1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) ≤
        (res.1 : ℝ) / (SW18 : ℝ) ∧
      s1 + (∑ i ∈ Finset.Ico j (j + f),
        ((1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
          Real.log (4 + ((i : ℝ) + 1) * (1 / 64))) ≤
        (res.2.1 : ℝ) / (SW18 : ℝ) ∧
      s2 + (∑ i ∈ Finset.Ico j (j + f),
        ((1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
          Real.log (4 + ((i : ℝ) + 1) * (1 / 64)) ^ 2) ≤
        (res.2.2 : ℝ) / (SW18 : ℝ) := by
    intro f
    induction f with
    | zero =>
      intro j m0 m1 m2 s0 s1 s2 _ h0 h1 h2
      simpa [swBetaLoop] using ⟨h0, h1, h2⟩
    | succ f ih =>
      intro j m0 m1 m2 s0 s1 s2 hle h0 h1 h2
      unfold swBetaLoop
      set j2 := j * j
      set pInt := (j2 + 9216) * (j2 + 25600)
      set rLo := Nat.sqrt (pInt * 1000000000000000000000000)
      have hpInt_pos : 0 < pInt := by dsimp [pInt]; positivity
      have hrLo_pos : 0 < rLo := by
        dsimp [rLo]; exact Nat.sqrt_pos.mpr (by positivity)
      have hrLo_le : (rLo : ℝ) ≤ Real.sqrt (pInt : ℝ) * (1000000000000 : ℝ) := by
        have hsq : rLo * rLo ≤ pInt * 1000000000000000000000000 := Nat.sqrt_le _
        have hsqR : (rLo : ℝ) ^ 2 ≤ (Real.sqrt (pInt : ℝ) * 1000000000000) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg pInt)]
          have : ((rLo * rLo : ℕ) : ℝ) ≤ ((pInt * 1000000000000000000000000 : ℕ) : ℝ) := by exact_mod_cast hsq
          push_cast at this; linarith
        exact le_of_sq_le_sq hsqR (by positivity)
      have hterm_eq :
          (1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4)) =
          64 / Real.sqrt (pInt : ℝ) := by
        have hp_eq : (((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4) =
            (pInt : ℝ) / (64 : ℝ) ^ 4 := by
          dsimp [pInt, j2]; push_cast; ring
        rw [hp_eq, Real.sqrt_div (Nat.cast_nonneg pInt),
          show Real.sqrt ((64 : ℝ) ^ 4) = 64 ^ 2 by
            rw [show (64 : ℝ) ^ 4 = ((64 : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]]
        have hsq_ne : Real.sqrt (pInt : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpInt_pos)).ne'
        field_simp [hsq_ne]
      set mass := ceilDiv ((64 * 1000000000000 : ℤ) * SW18) (rLo : ℤ)
      have hmass_ge :
          (1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4)) ≤
          (mass : ℝ) / (SW18 : ℝ) := by
        rw [hterm_eq]
        have hcd := le_ceilDiv_real ((64 * 1000000000000 : ℤ) * SW18) (Int.natCast_pos.mpr hrLo_pos)
        push_cast at hcd
        calc (64 : ℝ) / Real.sqrt (pInt : ℝ)
            = 64 * 1000000000000 / (Real.sqrt (pInt : ℝ) * 1000000000000) := by
              have hsq_ne : Real.sqrt (pInt : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpInt_pos)).ne'
              field_simp [hsq_ne]
          _ ≤ 64 * 1000000000000 / (rLo : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hrLo_pos) hrLo_le
          _ = (64 * 1000000000000 * (SW18 : ℝ) / (rLo : ℝ)) / (SW18 : ℝ) := by
              field_simp [SW18_real_pos.ne']
          _ ≤ (mass : ℝ) / (SW18 : ℝ) := div_le_div_of_nonneg_right
              (by dsimp only [mass]; rw [show (64 : ℝ) * 1000000000000 = 64000000000000 by norm_num]; exact hcd)
              SW18_real_pos.le
      set freq := logPosHi18 (256 + j + 1) 64
      have hfreq_ge : Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) ≤ (freq : ℝ) / (SW18 : ℝ) := by
        have harg : (4 + ((j : ℝ) + 1) * (1 / 64)) = ((256 + j + 1 : ℕ) : ℝ) / (64 : ℝ) := by
          push_cast; ring
        rw [harg]
        exact logPosHi18_sound (by norm_num) (by lia) (lt_mul_two_pow_200 (by norm_num) (by lia))
      have hterm0_nn : 0 ≤ (1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4)) := by
        positivity
      have hlog_nn : 0 ≤ Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ ((j : ℝ) + 1) * (1 / 64) by positivity])
      set mf := mulHi18 mass freq
      set mf2 := mulHi18 mf freq
      have hmf_ge :
          ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
            Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) ≤ (mf : ℝ) / (SW18 : ℝ) :=
        mulHi18_sound hterm0_nn hlog_nn hmass_ge hfreq_ge
      have hmf_nn :
          0 ≤ ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
            Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) := mul_nonneg hterm0_nn hlog_nn
      have hmf2_ge :
          ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
            Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) ^ 2 ≤ (mf2 : ℝ) / (SW18 : ℝ) := by
        rw [show ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
            Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) ^ 2 =
          (((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
            Real.log (4 + ((j : ℝ) + 1) * (1 / 64))) * Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) by ring]
        exact mulHi18_sound hmf_nn hlog_nn hmf_ge hfreq_ge
      have hstep := ih (j + 1) (m0 + mass) (m1 + mf) (m2 + mf2)
        (s0 + (1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4)))
        (s1 + ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
          Real.log (4 + ((j : ℝ) + 1) * (1 / 64)))
        (s2 + ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
          Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) ^ 2)
        (by lia)
        (by push_cast; rw [add_div]; linarith)
        (by push_cast; rw [add_div]; linarith)
        (by push_cast; rw [add_div]; linarith)
      have hIco : ∀ (g : ℕ → ℝ),
          g j + ∑ i ∈ Finset.Ico (j + 1) (j + 1 + f), g i = ∑ i ∈ Finset.Ico j (j + (f + 1)), g i := fun g => by
        rw [show j + 1 + f = j + (f + 1) by lia]
        exact (Finset.sum_eq_sum_Ico_succ_bot (by lia : j < j + (f + 1)) g).symm
      refine ⟨?_, ?_, ?_⟩
      · have h0' := hstep.1
        rw [add_assoc, hIco (fun i => (1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4)))] at h0'
        exact h0'
      · have h1' := hstep.2.1
        rw [add_assoc, hIco (fun i => ((1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) * Real.log (4 + ((i : ℝ) + 1) * (1 / 64)))] at h1'
        exact h1'
      · have h2' := hstep.2.2
        rw [add_assoc, hIco (fun i => ((1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) * Real.log (4 + ((i : ℝ) + 1) * (1 / 64)) ^ 2)] at h2'
        exact h2'
  have hbl := hbetaLoop_ge 2048 0 0 0 0 0 0 0 (by norm_num) (by simp) (by simp) (by simp)
  simp only [zero_add, Nat.Ico_zero_eq_range] at hbl
  rw [hbr] at hbl
  have hl32 : Real.log 32 ≤ (logPosHi18 32 1 : ℝ) / (SW18 : ℝ) := by
    simpa using logPosHi18_sound (num := 32) (den := 1) one_pos (by norm_num)
      (lt_mul_two_pow_200 one_pos (by norm_num))
  have hl32_nn : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hl32_2 : Real.log 32 ^ 2 ≤ (mulHi18 (logPosHi18 32 1) (logPosHi18 32 1) : ℝ) / (SW18 : ℝ) := by
    rw [sq]; exact mulHi18_sound hl32_nn hl32_nn hl32 hl32
  have hB0_le : (∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      ((r0 + ceilDiv SW18 32 : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hE : ((2048 : ℕ) : ℝ) * (1 / 64 : ℝ) = 32 := by norm_num
    have hc := le_ceilDiv_real SW18 (by norm_num : (0 : ℤ) < 32)
    push_cast at hc
    have ht : (1 / 32 : ℝ) ≤ (ceilDiv SW18 32 : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]; linarith
    push_cast; rw [add_div]; linarith [hbeta.1, hbl.1, hE]
  have hB1_le : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      ((r1 + ceilDiv (logPosHi18 32 1 + SW18) 32 + ceilDiv (2 * SW18) (32 * 32) : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hE : ((2048 : ℕ) : ℝ) * (1 / 64 : ℝ) = 32 := by norm_num
    have hc1 := le_ceilDiv_real (logPosHi18 32 1 + SW18) (by norm_num : (0 : ℤ) < 32)
    have hc2 := le_ceilDiv_real (2 * SW18) (by norm_num : (0 : ℤ) < 32 * 32)
    push_cast at hc1 hc2
    have ht1 : (Real.log 32 + 1) / 32 ≤ (ceilDiv (logPosHi18 32 1 + SW18) 32 : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]
      have h' := (le_div_iff₀ SW18_real_pos).mp hl32; linarith
    have ht2 : 2 / (32 : ℝ) ^ 2 ≤ (ceilDiv (2 * SW18) (32 * 32) : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]; linarith
    push_cast; simp only [add_div]; linarith [hbeta.2.1, hbl.2.1, hE]
  have hB2_le : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      ((r2 + ceilDiv (mulHi18 (logPosHi18 32 1) (logPosHi18 32 1) + 2 * logPosHi18 32 1 + 2 * SW18) 32 +
        ceilDiv (4 * logPosHi18 32 1 + 2 * SW18) (32 * 32) +
        ceilDiv (16 * SW18) (3 * 32 * 32 * 32) : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hE : ((2048 : ℕ) : ℝ) * (1 / 64 : ℝ) = 32 := by norm_num
    have hc1 := le_ceilDiv_real (mulHi18 (logPosHi18 32 1) (logPosHi18 32 1) + 2 * logPosHi18 32 1 + 2 * SW18)
      (by norm_num : (0 : ℤ) < 32)
    have hc2 := le_ceilDiv_real (4 * logPosHi18 32 1 + 2 * SW18) (by norm_num : (0 : ℤ) < 32 * 32)
    have hc3 := le_ceilDiv_real (16 * SW18) (by norm_num : (0 : ℤ) < 3 * 32 * 32 * 32)
    push_cast at hc1 hc2 hc3
    have ht1 : (Real.log 32 ^ 2 + 2 * Real.log 32 + 2) / 32 ≤
        (ceilDiv (mulHi18 (logPosHi18 32 1) (logPosHi18 32 1) + 2 * logPosHi18 32 1 + 2 * SW18) 32 : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]
      have h1 := (le_div_iff₀ SW18_real_pos).mp hl32
      have h2 := (le_div_iff₀ SW18_real_pos).mp hl32_2; linarith
    have ht2 : (4 * Real.log 32 + 2) / (32 : ℝ) ^ 2 ≤
        (ceilDiv (4 * logPosHi18 32 1 + 2 * SW18) (32 * 32) : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]
      have h1 := (le_div_iff₀ SW18_real_pos).mp hl32; linarith
    have ht3 : (16 / 3 : ℝ) / (32 : ℝ) ^ 3 ≤
        (ceilDiv (16 * SW18) (3 * 32 * 32 * 32) : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]; linarith
    push_cast; simp only [add_div]; linarith [hbeta.2.2, hbl.2.2, hE]
  exact ⟨hexp32,
    ⟨SwSci18.le18SciHi_sound hL0_le hokL0,
     SwSci18.le18SciHi_sound hL1_le hokL1,
     SwSci18.le18SciHi_sound hL2_le hokL2⟩,
    ⟨SwSci18.le18SciHi_sound hB0_le hokB0,
     SwSci18.le18SciHi_sound hB1_le hokB1,
     SwSci18.le18SciHi_sound hB2_le hokB2⟩⟩

theorem betaLogMellinBoundQ_val {bQ : RatQ} (hb : bQ.WF) (hb_pos : 0 < bQ.num) (J : ℕ) :
    (betaLogMellinBoundQ bQ J).WF ∧
    (betaLogMellinBoundQ bQ J).val = betaLogMellinBound bQ.val J := by
  have hb_ne : bQ.num ≠ 0 := hb_pos.ne'
  have hhSum : ∀ (f j : ℕ) (acc : RatQ), 1 ≤ j → acc.WF →
      (betaLogMellinBoundQ.hSum f j acc).WF ∧
      (betaLogMellinBoundQ.hSum f j acc).val =
        acc.val + ∑ i ∈ Finset.Ico j (j + f), (1 : ℝ) / (i : ℝ) := by
    intro f
    induction f with
    | zero => intro j acc _ hwf; simpa [betaLogMellinBoundQ.hSum] using hwf
    | succ f ih =>
      intro j acc hj1 hwf
      unfold betaLogMellinBoundQ.hSum
      have hj_pos : 0 < j := by lia
      have hstep := ih (j + 1) (acc.add ⟨1, j⟩) (by lia) (RatQ.add_wf _ _)
      refine ⟨hstep.1, ?_⟩
      rw [hstep.2, RatQ.add_val hwf (show (⟨1, j⟩ : RatQ).WF from hj_pos)]
      have hico : (⟨1, j⟩ : RatQ).val + ∑ i ∈ Finset.Ico (j + 1) (j + 1 + f), (1 : ℝ) / (i : ℝ) =
          ∑ i ∈ Finset.Ico j (j + (f + 1)), (1 : ℝ) / (i : ℝ) := by
        rw [show j + 1 + f = j + (f + 1) by lia]
        simpa [RatQ.val] using
          (Finset.sum_eq_sum_Ico_succ_bot (by lia : j < j + (f + 1)) (fun i : ℕ => (1 : ℝ) / (i : ℝ))).symm
      linarith
  have hdSum : ∀ (f j : ℕ) (acc : RatQ), 1 ≤ j → acc.WF →
      (betaLogMellinBoundQ.dSum f j acc).WF ∧
      (betaLogMellinBoundQ.dSum f j acc).val =
        acc.val + ∑ i ∈ Finset.Ico j (j + f),
          (15 : ℝ) / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 5) * (i : ℝ)) := by
    intro f
    induction f with
    | zero => intro j acc _ hwf; simpa [betaLogMellinBoundQ.dSum] using hwf
    | succ f ih =>
      intro j acc hj1 hwf
      unfold betaLogMellinBoundQ.dSum
      have hden_pos : 0 < (2 * j + 3) * (2 * j + 5) * j := by positivity
      have hstep := ih (j + 1) (acc.add ⟨15, (2 * j + 3) * (2 * j + 5) * j⟩) (by lia) (RatQ.add_wf _ _)
      refine ⟨hstep.1, ?_⟩
      rw [hstep.2, RatQ.add_val hwf (show (⟨15, (2 * j + 3) * (2 * j + 5) * j⟩ : RatQ).WF from hden_pos)]
      have hval_j : (⟨15, (2 * j + 3) * (2 * j + 5) * j⟩ : RatQ).val =
          (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ)) := by
        unfold RatQ.val; push_cast; rfl
      have hico :
          (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ)) +
            ∑ i ∈ Finset.Ico (j + 1) (j + 1 + f),
              (15 : ℝ) / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 5) * (i : ℝ)) =
          ∑ i ∈ Finset.Ico j (j + (f + 1)),
            (15 : ℝ) / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 5) * (i : ℝ)) := by
        rw [show j + 1 + f = j + (f + 1) by lia]
        exact (Finset.sum_eq_sum_Ico_succ_bot (by lia : j < j + (f + 1))
          (fun i : ℕ => (15 : ℝ) / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 5) * (i : ℝ)))).symm
      rw [hval_j]; linarith
  have hIco_eq : Finset.Ico 1 (1 + J) = Finset.Icc 1 J := by ext i; simp; lia
  have hH := hhSum J 1 (RatQ.ofNat 0) le_rfl (RatQ.ofNat_wf 0)
  rw [RatQ.ofNat_val, Nat.cast_zero, zero_add, hIco_eq] at hH
  have hH_eq : (betaLogMellinBoundQ.hSum J 1 (RatQ.ofNat 0)).val = harmonicSum J := by
    simpa [harmonicSum] using hH.2
  have htot_wf : ((betaLogMellinBoundQ.hSum J 1 (RatQ.ofNat 0)).div bQ).WF := RatQ.div_wf _ _
  have htot_val : ((betaLogMellinBoundQ.hSum J 1 (RatQ.ofNat 0)).div bQ).val = harmonicSum J / bQ.val := by
    rw [RatQ.div_val hH.1 hb hb_ne, hH_eq]
  unfold betaLogMellinBoundQ betaLogMellinBound
  by_cases hJ4 : J ≤ 4
  · have hnot : ¬ J > 4 := by lia
    simp only [hnot, hJ4, ↓reduceIte]
    have hD := hdSum J 1 (RatQ.ofNat 0) le_rfl (RatQ.ofNat_wf 0)
    rw [RatQ.ofNat_val, Nat.cast_zero, zero_add, hIco_eq] at hD
    set total := (betaLogMellinBoundQ.hSum J 1 (RatQ.ofNat 0)).div bQ
    set disc := betaLogMellinBoundQ.dSum J 1 (RatQ.ofNat 0)
    refine ⟨RatQ.sub_wf _ _, ?_⟩
    rw [RatQ.sub_val (RatQ.ofNat_wf 1) (RatQ.div_wf _ _),
      RatQ.div_val (RatQ.mul_wf _ _) hb hb_ne,
      RatQ.mul_val (RatQ.sub_wf _ _) hD.1,
      RatQ.sub_val (RatQ.ofNat_wf 1) (RatQ.div_wf _ _),
      RatQ.div_val htot_wf (RatQ.ofNat_wf 2) (by decide),
      RatQ.ofNat_val, RatQ.ofNat_val, Nat.cast_one, Nat.cast_ofNat, htot_val, hD.2]
    ring
  · have hgt : J > 4 := by lia
    simp only [hgt, hJ4, ↓reduceIte]
    refine ⟨RatQ.add_wf _ _, ?_⟩
    rw [RatQ.add_val (RatQ.ofNat_wf 1) htot_wf, RatQ.ofNat_val, Nat.cast_one, htot_val]

lemma sum_Icc_half_pow (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i = (((2 ^ K - 1 : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
    have h2 : 1 ≤ 2 ^ (K + 1) := Nat.one_le_pow (K + 1) 2 (by norm_num)
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
    rw [pow_succ, one_div_pow]
    field_simp [h2K]; ring

def swMellinNorm (c : FiniteCellCert) (N : ℕ) (Z : ℝ) : ℝ :=
  match c.mode with
  | .quad =>
    (6 * Real.log (N : ℝ) * betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps) /
      (Real.sqrt (N : ℝ) * sieveVolume N Z)
  | .linear =>
    (2 * Real.log (N : ℝ) *
      (∑ i ∈ Finset.range (c.primeLogSteps + 1),
        linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i)) /
      (Real.sqrt (N : ℝ) * sieveVolume N Z)

theorem checkSwNormCert28_sound {c : FiniteCellCert} {v28 : ℤ} {N : ℕ} {Z : ℝ}
    (hchk : checkSwNormCert28 c v28 = true)
    (heven : Even N) (hN_pos : 0 < N)
    (ha2 : 2 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hJ4 : c.mode = .quad → c.primeLogSteps ≤ 4 ∧ harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hv : (v28 : ℝ) / (SW28 : ℝ) ≤ sieveVolume N Z) :
    SciHi.MemUpper (swMellinNorm c N Z) c.swNormSci := by
  unfold checkSwNormCert28 at hchk
  by_cases hbad : c.aDen = 0 ∨ c.bDen = 0 ∨ v28 ≤ 0
  · have hb : (c.aDen == 0 || c.bDen == 0 || bleInt v28 0) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp only [hb, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨haDen_ne, hbDen_ne, hv28_pos⟩
    have haDen_pos : 0 < c.aDen := Nat.pos_of_ne_zero haDen_ne
    have hbDen_pos : 0 < c.bDen := Nat.pos_of_ne_zero hbDen_ne
    have hb_fl : (c.aDen == 0 || c.bDen == 0 || bleInt v28 0) = false := by
      simp [beq_false_of_ne haDen_ne, beq_false_of_ne hbDen_ne, decide_eq_false (by lia : ¬ v28 ≤ 0)]
    simp only [hb_fl, Bool.false_eq_true, ↓reduceIte] at hchk
    set aQ : RatQ := ⟨c.aNum, c.aDen⟩
    set bQ : RatQ := ⟨c.bNum, c.bDen⟩
    set vQ : RatQ := ⟨v28, SW28_NAT⟩
    have haQ_wf : aQ.WF := haDen_pos
    have hbQ_wf : bQ.WF := hbDen_pos
    have hvQ_wf : vQ.WF := show 0 < SW28_NAT by unfold SW28_NAT; positivity
    have hvQ_val : vQ.val = (v28 : ℝ) / (SW28 : ℝ) := by
      unfold vQ RatQ.val; rw [← SW28_NAT_eq, Int.cast_natCast]
    have hv_pos : 0 < (v28 : ℝ) / (SW28 : ℝ) := div_pos (by exact_mod_cast hv28_pos) SW28_real_pos
    have haQ_val : aQ.val = (c.aNum : ℝ) / (c.aDen : ℝ) := by simp [aQ, RatQ.val]
    have hbQ_val : bQ.val = (c.bNum : ℝ) / (c.bDen : ℝ) := by simp [bQ, RatQ.val]
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have hbQ_num_pos : 0 < bQ.num := by
      have : (0 : ℝ) < bQ.val := by rw [hbQ_val]; linarith
      have : (0 : ℝ) < (bQ.num : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hbDen_pos)).mp this
      exact_mod_cast this
    have hlog_div_sqrt : Real.log (N : ℝ) / Real.sqrt (N : ℝ) ≤ aQ.val * Real.exp (-aQ.val / 2) := by
      have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hsq : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNR]; ring_nf
      rw [hsq, div_eq_mul_inv, ← Real.exp_neg, show -(Real.log (N : ℝ) / 2) = -Real.log (N : ℝ) / 2 by ring, haQ_val]
      exact log_mul_exp_neg_half_antitone ha2 hlo
    have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
    have hinvV : 1 / sieveVolume N Z ≤ 1 / ((v28 : ℝ) / (SW28 : ℝ)) :=
      one_div_le_one_div_of_le hv_pos hv

    cases hmode : c.mode with
    | quad =>
      simp only [hmode] at hchk
      set normQ := (((RatQ.ofNat 6).mul aQ).mul (betaLogMellinBoundQ bQ c.primeLogSteps)).div vQ
      by_cases hnp : normQ.isPos = false
      · simp only [hnp, Bool.not_false, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
      · have hnp_t : normQ.isPos = true := Bool.eq_true_of_not_eq_false hnp
        simp only [hnp_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hsci := checkSwRatExpNegLeSci_sound hchk
        obtain ⟨hnum_pos, hden_pos⟩ := RatQ.isPos_iff.mp hnp_t
        have hnum_cast : ((normQ.num.toNat : ℕ) : ℝ) = (normQ.num : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
        have hbm := betaLogMellinBoundQ_val hbQ_wf hbQ_num_pos c.primeLogSteps
        have hnormQ_val : normQ.val =
            (6 * aQ.val * betaLogMellinBound bQ.val c.primeLogSteps) / ((v28 : ℝ) / (SW28 : ℝ)) := by
          dsimp [normQ]
          rw [RatQ.div_val (RatQ.mul_wf _ _) hvQ_wf (by dsimp [vQ]; lia),
            RatQ.mul_val (RatQ.mul_wf _ _) hbm.1, RatQ.mul_val (RatQ.ofNat_wf 6) haQ_wf,
            RatQ.ofNat_val, Nat.cast_ofNat, hbm.2, hvQ_val]
        have hbm_pos : 0 < betaLogMellinBound bQ.val c.primeLogSteps := by
          have hpos := RatQ.isPos_val hnp_t
          rw [hnormQ_val] at hpos
          have ha_pos : 0 < 6 * aQ.val := by rw [haQ_val]; linarith
          nlinarith [div_pos_iff_of_pos_right hv_pos |>.mp hpos]
        obtain ⟨hK4, hHK⟩ := hJ4 hmode
        have hbm_mono : betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps ≤
            betaLogMellinBound bQ.val c.primeLogSteps :=
          betaLogMellinBound_mono_L hK4 hL_pos hHK (hbQ_val.symm ▸ hhi)
        have hle : swMellinNorm c N Z ≤
            ((normQ.num.toNat : ℝ) / (normQ.den : ℝ)) * Real.exp (-((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ))) := by
          rw [hnum_cast, show (normQ.num : ℝ) / (normQ.den : ℝ) = normQ.val from rfl, hnormQ_val]
          unfold swMellinNorm; rw [hmode]
          have hexp_eq : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -aQ.val / 2 := by
            rw [haQ_val]; push_cast; ring
          rw [hexp_eq]
          have h1 : 6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
              betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps ≤
              6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps := by
            have h0 : 0 ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) := div_nonneg hL_pos.le (Real.sqrt_nonneg _)
            calc 6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps
                ≤ 6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * betaLogMellinBound bQ.val c.primeLogSteps :=
                  mul_le_mul_of_nonneg_left hbm_mono (by positivity)
              _ ≤ 6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_div_sqrt (by norm_num)) hbm_pos.le
          have hrhs_nn : 0 ≤ 6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps := by
            have : 0 < aQ.val := by rw [haQ_val]; linarith
            positivity
          calc (6 * Real.log (N : ℝ) * betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps) /
                (Real.sqrt (N : ℝ) * sieveVolume N Z)
              = (6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
                  betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps) * (1 / sieveVolume N Z) := by ring
            _ ≤ (6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps) *
                  (1 / sieveVolume N Z) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ (6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps) *
                  (1 / ((v28 : ℝ) / (SW28 : ℝ))) := mul_le_mul_of_nonneg_left hinvV hrhs_nn
            _ = _ := by ring
        exact ⟨hsci.1, hle.trans hsci.2⟩
    | linear =>
      simp only [hmode] at hchk
      set log2LoQ : RatQ := ⟨(LOG2_LO22 : ℤ), SW_PREC⟩
      set tick := log2LoQ.div bQ
      set geom : RatQ := ⟨((2 ^ c.primeLogSteps - 1 : ℕ) : ℤ), 2 ^ c.primeLogSteps⟩
      set mScale := (RatQ.ofNat 1).sub (tick.mul geom)
      set normQ := (((RatQ.ofNat 2).mul aQ).mul mScale).div vQ
      by_cases hnp : normQ.isPos = false
      · simp only [hnp, Bool.not_false, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
      · have hnp_t : normQ.isPos = true := Bool.eq_true_of_not_eq_false hnp
        simp only [hnp_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hsci := checkSwRatExpNegLeSci_sound hchk
        obtain ⟨hnum_pos, hden_pos⟩ := RatQ.isPos_iff.mp hnp_t
        have hnum_cast : ((normQ.num.toNat : ℕ) : ℝ) = (normQ.num : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
        have hlog2_wf : log2LoQ.WF := SW_PREC_pos
        have hgeom_wf : geom.WF := pow_pos two_pos _
        have hmScale_val : mScale.val =
            1 - (((LOG2_LO22 : ℝ) / (SW_PREC : ℝ)) / bQ.val) *
              ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
          dsimp [mScale, tick]
          rw [RatQ.sub_val (RatQ.ofNat_wf 1) (RatQ.mul_wf _ _),
            RatQ.mul_val (RatQ.div_wf _ _) hgeom_wf,
            RatQ.div_val hlog2_wf hbQ_wf hbQ_num_pos.ne',
            RatQ.ofNat_val, Nat.cast_one, sum_Icc_half_pow]
          simp [log2LoQ, geom, RatQ.val]
        have hnormQ_val : normQ.val = (2 * aQ.val * mScale.val) / ((v28 : ℝ) / (SW28 : ℝ)) := by
          dsimp [normQ]
          rw [RatQ.div_val (RatQ.mul_wf _ _) hvQ_wf (by dsimp [vQ]; lia),
            RatQ.mul_val (RatQ.mul_wf _ _) (RatQ.sub_wf _ _),
            RatQ.mul_val (RatQ.ofNat_wf 2) haQ_wf, RatQ.ofNat_val, Nat.cast_ofNat, hvQ_val]
        have hmScale_pos : 0 < mScale.val := by
          have hpos := RatQ.isPos_val hnp_t
          rw [hnormQ_val] at hpos
          have ha_pos : 0 < 2 * aQ.val := by rw [haQ_val]; linarith
          nlinarith [div_pos_iff_of_pos_right hv_pos |>.mp hpos]
        have hlin_le : ∑ i ∈ Finset.range (c.primeLogSteps + 1),
            linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i ≤ mScale.val := by
          have h := linearMellinScale_le_of_bounds c.primeLogSteps hL_pos (hbQ_val.symm ▸ hhi)
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) LOG2_LO22_sound
          rw [hmScale_val]
          have hrew : (1 - (c.primeLogSteps : ℝ) * ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val)) * 1 +
              ∑ i ∈ Finset.Icc 1 c.primeLogSteps,
                ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val) * (1 - (1 / 2 : ℝ) ^ i) =
              1 - ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val) *
                ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
            set α := (LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val
            have hsum : ∑ i ∈ Finset.Icc 1 c.primeLogSteps, α * (1 - (1 / 2 : ℝ) ^ i) =
                (c.primeLogSteps : ℝ) * α - α * ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
              have hcard : ((Finset.Icc 1 c.primeLogSteps).card : ℝ) = (c.primeLogSteps : ℝ) := by simp
              calc ∑ i ∈ Finset.Icc 1 c.primeLogSteps, α * (1 - (1 / 2 : ℝ) ^ i)
                  = ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (α - α * (1 / 2 : ℝ) ^ i) :=
                    Finset.sum_congr rfl fun _ _ => by ring
                _ = (∑ _i ∈ Finset.Icc 1 c.primeLogSteps, α) -
                      ∑ i ∈ Finset.Icc 1 c.primeLogSteps, α * (1 / 2 : ℝ) ^ i := Finset.sum_sub_distrib _ _
                _ = (c.primeLogSteps : ℝ) * α - α * ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
                    rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
            linarith
          linarith
        have hle : swMellinNorm c N Z ≤
            ((normQ.num.toNat : ℝ) / (normQ.den : ℝ)) * Real.exp (-((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ))) := by
          rw [hnum_cast, show (normQ.num : ℝ) / (normQ.den : ℝ) = normQ.val from rfl, hnormQ_val]
          unfold swMellinNorm; rw [hmode]
          have hexp_eq : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -aQ.val / 2 := by
            rw [haQ_val]; push_cast; ring
          rw [hexp_eq]
          have h1 : 2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
              (∑ i ∈ Finset.range (c.primeLogSteps + 1),
                linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i) ≤
              2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val := by
            have h0 : 0 ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) := div_nonneg hL_pos.le (Real.sqrt_nonneg _)
            calc _ ≤ 2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * mScale.val :=
                  mul_le_mul_of_nonneg_left hlin_le (by positivity)
              _ ≤ 2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_div_sqrt (by norm_num)) hmScale_pos.le
          have hrhs_nn : 0 ≤ 2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val := by
            have : 0 < aQ.val := by rw [haQ_val]; linarith
            positivity
          calc (2 * Real.log (N : ℝ) *
                (∑ i ∈ Finset.range (c.primeLogSteps + 1),
                  linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i)) /
                (Real.sqrt (N : ℝ) * sieveVolume N Z)
              = (2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
                  (∑ i ∈ Finset.range (c.primeLogSteps + 1),
                    linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i)) *
                  (1 / sieveVolume N Z) := by ring
            _ ≤ (2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val) * (1 / sieveVolume N Z) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ (2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val) * (1 / ((v28 : ℝ) / (SW28 : ℝ))) :=
                mul_le_mul_of_nonneg_left hinvV hrhs_nn
            _ = _ := by ring
        exact ⟨hsci.1, hle.trans hsci.2⟩

theorem checkSwNormCert_sound {c : FiniteCellCert} {v18 : ℤ} {N : ℕ} {Z : ℝ}
    (hchk : checkSwNormCert c v18 = true)
    (heven : Even N) (hN_pos : 0 < N)
    (ha2 : 2 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hJ4 : c.mode = .quad → c.primeLogSteps ≤ 4 ∧ harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hv : (v18 : ℝ) / (SW18 : ℝ) ≤ sieveVolume N Z) :
    SciHi.MemUpper (swMellinNorm c N Z) c.swNormSci := by
  apply checkSwNormCert28_sound hchk heven hN_pos ha2 hlo hhi hJ4
  have hS : (SW28 : ℝ) = (SCALE : ℝ) * (SW18 : ℝ) := by exact_mod_cast SW28_eq_SCALE_mul_SW18
  rw [Int.cast_mul, hS, mul_comm (SCALE : ℝ) (SW18 : ℝ), mul_div_mul_right _ _ SCALE_real_ne_zero]
  exact hv

private theorem sciHi_upLoop_val : ∀ (f : ℕ) (m e : ℤ),
    (SciHi.upLoop f m e).val = (m : ℝ) * (10 : ℝ) ^ e
  | 0, _, _ => rfl
  | f + 1, m, e => by
    unfold SciHi.upLoop
    split_ifs
    · rw [sciHi_upLoop_val f (m * 10) (e - 1)]
      have h10 : (10 : ℝ) ≠ 0 := by norm_num
      have he : e = (e - 1) + 1 := by ring
      conv_rhs => rw [he, zpow_add₀ h10, zpow_one]
      push_cast; ring
    · rfl

theorem sciHi_ofScaled12_val_eq_of_lt {xHi : ℤ} (h0 : 0 ≤ xHi) (hlt : xHi < SCI_HI) :
    (SciHi.ofScaled12 xHi).val = (xHi : ℝ) / (SCALE : ℝ) := by
  unfold SciHi.ofScaled12
  by_cases hx0 : xHi = 0
  · subst hx0; simp [SciHi.val]
  · have hpos : ¬ xHi ≤ 0 := by lia
    simp only [bleInt_eq, decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
    unfold SciHi.normPos
    simp only [bleInt_eq, decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
    have hnot_ge : ¬ SCI_HI ≤ xHi := by lia
    have hS : (SCALE : ℝ) = (10 : ℝ) ^ (10 : ℕ) := by rw [SCALE_eq_pow]; norm_num
    have hpow : (xHi : ℝ) * (10 : ℝ) ^ (-10 : ℤ) = (xHi : ℝ) / (SCALE : ℝ) := by
      rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← hS, div_eq_mul_inv]
    by_cases hltS : xHi < SCALE
    · simp only [bltInt_eq, decide_eq_true hltS, ↓reduceIte, sciHi_upLoop_val, hpow]
    · simp only [bltInt_eq, decide_eq_false hltS, Bool.false_eq_true, ↓reduceIte,
        decide_eq_false hnot_ge, SciHi.val, hpow]

end

end BuchstabSwitchingK2.FiniteSlabs
