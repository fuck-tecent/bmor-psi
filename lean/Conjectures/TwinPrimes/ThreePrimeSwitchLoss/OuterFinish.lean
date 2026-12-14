import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Core
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section PartOuterShape

namespace TripleSwitch

open Finset Real

noncomputable section

abbrev PrimeTriple := ℕ × ℕ × ℕ

def tripleProduct (z : PrimeTriple) : ℕ := z.1 * z.2.1 * z.2.2

def exponent (X : ℕ) (r : ℕ) : ℝ := log r / log X

def span (a : ℝ) : ℝ := (1 - 3 * a) / 2

def angleB (a v : ℝ) : ℝ := a + v * span a

def angleC (a v : ℝ) : ℝ := 1 - a - angleB a v

structure AngleCell where
  aLo : ℝ
  aHi : ℝ
  vLo : ℝ
  vHi : ℝ
  lower_a : (2 : ℝ) / 7 ≤ aLo
  ordered_a : aLo ≤ aHi
  upper_a : aHi ≤ 1 / 3
  lower_v : 0 ≤ vLo
  ordered_v : vLo ≤ vHi
  upper_v : vHi ≤ 1

def AngleCell.Contains (cell : AngleCell) (a v : ℝ) : Prop :=
  a ∈ Set.Icc cell.aLo cell.aHi ∧ v ∈ Set.Icc cell.vLo cell.vHi

def AngleCell.bLo (cell : AngleCell) : ℝ :=
  min (angleB cell.aLo cell.vLo) (angleB cell.aHi cell.vLo)

def AngleCell.bHi (cell : AngleCell) : ℝ :=
  max (angleB cell.aLo cell.vHi) (angleB cell.aHi cell.vHi)

def AngleCell.cLo (cell : AngleCell) : ℝ := angleC cell.aHi cell.vHi

def AngleCell.cHi (cell : AngleCell) : ℝ := angleC cell.aLo cell.vLo

def AngleCell.mass (cell : AngleCell) : ℝ :=
  ((cell.aHi - cell.aLo) / cell.aLo) *
    ((cell.vHi - cell.vLo) * span cell.aLo / cell.bLo) / cell.cLo

theorem AngleCell.aLo_pos (cell : AngleCell) : 0 < cell.aLo :=
  (by norm_num : (0 : ℝ) < 2 / 7).trans_le cell.lower_a

theorem AngleCell.bLo_pos (cell : AngleCell) : 0 < cell.bLo := by
  have h₁ : 0 ≤ span cell.aLo := by unfold span; linarith [cell.ordered_a, cell.upper_a]
  have h₂ : 0 ≤ span cell.aHi := by unfold span; linarith [cell.upper_a]
  exact lt_min (cell.aLo_pos.trans_le (le_add_of_nonneg_right (mul_nonneg cell.lower_v h₁)))
    ((cell.aLo_pos.trans_le cell.ordered_a).trans_le
      (le_add_of_nonneg_right (mul_nonneg cell.lower_v h₂)))

theorem AngleCell.cLo_ge (cell : AngleCell) : 1 / 3 ≤ cell.cLo := by
  have hs : 0 ≤ span cell.aHi := by unfold span; linarith [cell.upper_a]
  have hv := mul_le_of_le_one_left hs cell.upper_v
  unfold cLo angleC angleB span
  unfold span at hv
  linarith [cell.upper_a]

theorem AngleCell.cLo_pos (cell : AngleCell) : 0 < cell.cLo :=
  (by norm_num : (0 : ℝ) < 1 / 3).trans_le cell.cLo_ge

theorem AngleCell.mass_nonneg (cell : AngleCell) : 0 ≤ cell.mass := by
  have hs : 0 ≤ span cell.aLo := by unfold span; linarith [cell.ordered_a, cell.upper_a]
  unfold mass
  exact div_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr cell.ordered_a) cell.aLo_pos.le)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr cell.ordered_v) hs) cell.bLo_pos.le)) cell.cLo_pos.le

private theorem angleB_between {a A B v : ℝ} (ha : A ≤ a) (ha' : a ≤ B) :
    min (angleB A v) (angleB B v) ≤ angleB a v ∧
      angleB a v ≤ max (angleB A v) (angleB B v) := by
  by_cases hv : 0 ≤ 1 - 3*v/2
  · have h₁ := mul_nonneg (sub_nonneg.mpr ha) hv
    have h₂ := mul_nonneg (sub_nonneg.mpr ha') hv
    exact ⟨(min_le_left _ _).trans (by unfold angleB span; nlinarith only [h₁]),
      (show angleB a v ≤ angleB B v by unfold angleB span; nlinarith only [h₂]).trans
        (le_max_right _ _)⟩
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (le_of_not_ge hv)
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha') (le_of_not_ge hv)
    exact ⟨(min_le_right _ _).trans (by unfold angleB span; nlinarith only [h₂]),
      (show angleB a v ≤ angleB A v by unfold angleB span; nlinarith only [h₁]).trans
        (le_max_left _ _)⟩

theorem AngleCell.b_bounds {cell : AngleCell} {a v : ℝ} (h : cell.Contains a v) :
    cell.bLo ≤ angleB a v ∧ angleB a v ≤ cell.bHi := by
  have hs : 0 ≤ span a := by unfold span; linarith [h.1.2, cell.upper_a]
  have hlo := mul_le_mul_of_nonneg_right h.2.1 hs
  have hhi := mul_le_mul_of_nonneg_right h.2.2 hs
  exact ⟨(angleB_between h.1.1 h.1.2).1.trans (by unfold angleB; linarith only [hlo]),
    (show angleB a v ≤ angleB a cell.vHi by unfold angleB; linarith only [hhi]).trans
      (angleB_between h.1.1 h.1.2).2⟩

private theorem angleC_antitone_a {a A v : ℝ} (ha : a ≤ A) (hv : v ≤ 1) :
    angleC A v ≤ angleC a v := by
  have h := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2 - 3*v/2 by linarith)
  unfold angleC angleB span
  nlinarith only [h]

private theorem angleC_antitone_v {a v V : ℝ} (ha : a ≤ 1/3) (hv : v ≤ V) :
    angleC a V ≤ angleC a v := by
  have h := mul_le_mul_of_nonneg_right hv (show 0 ≤ span a by unfold span; linarith)
  unfold angleC angleB
  linarith only [h]

theorem AngleCell.c_bounds {cell : AngleCell} {a v : ℝ} (h : cell.Contains a v) :
    cell.cLo ≤ angleC a v ∧ angleC a v ≤ cell.cHi :=
  ⟨(angleC_antitone_v cell.upper_a h.2.2).trans
      (angleC_antitone_a h.1.2 (h.2.2.trans cell.upper_v)),
    (angleC_antitone_a h.1.1 (h.2.2.trans cell.upper_v)).trans
      (angleC_antitone_v (cell.ordered_a.trans cell.upper_a) h.2.1)⟩

theorem angle_of_switch {X r s : ℕ} (hX : 1 < X) (hr : 0 < r) (hrs : r < s)
    (hlo : X^2 ≤ r^7) (hhi : r * s^2 < X) :
    (2 : ℝ)/7 ≤ exponent X r ∧ exponent X r < 1/3 ∧
      ∃ v ∈ Set.Icc (0 : ℝ) 1, exponent X s = angleB (exponent X r) v := by
  have hXr : (1 : ℝ) < X := by exact_mod_cast hX
  have hL := log_pos hXr
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hr.trans hrs
  have h₁ := log_le_log (pow_pos (zero_lt_one.trans hXr) 2)
    (show (X : ℝ)^2 ≤ (r : ℝ)^7 by exact_mod_cast hlo)
  have h₂ := log_lt_log (mul_pos hr₀ (pow_pos hs₀ 2))
    (show (r : ℝ)*(s : ℝ)^2 < X by exact_mod_cast hhi)
  have h₃ := log_lt_log hr₀ (show (r : ℝ) < s by exact_mod_cast hrs)
  rw [log_mul hr₀.ne' (pow_ne_zero _ hs₀.ne'), log_pow] at h₂
  rw [log_pow, log_pow] at h₁
  norm_num at h₁ h₂
  let a := exponent X r
  let b := exponent X s
  have ha : (2 : ℝ)/7 ≤ a := (le_div_iff₀ hL).mpr (by linarith)
  have hab : a < b := div_lt_div_of_pos_right h₃ hL
  have hsum : a + 2*b < 1 := by
    have h := div_lt_div_of_pos_right h₂ hL
    rw [add_div, mul_div_assoc, div_self hL.ne'] at h
    exact h
  have ha' : a < 1/3 := by linarith only [hsum, hab]
  have hh : 0 < span a := by unfold span; linarith only [ha']
  let v := (b - a) / span a
  have hv₀ : 0 ≤ v := div_nonneg (sub_nonneg.mpr hab.le) hh.le
  have hv₁ : v ≤ 1 := (div_le_iff₀ hh).mpr (by unfold span; linarith only [hsum])
  have he : b = angleB a v := by
    unfold angleB v
    rw [div_mul_cancel₀ _ hh.ne']
    ring
  exact ⟨ha,ha',v,⟨hv₀,hv₁⟩,he⟩

theorem exponent_product {X : ℕ} {z : PrimeTriple} (hr : 0 < z.1)
    (hs : 0 < z.2.1) (ht : 0 < z.2.2) :
    exponent X (tripleProduct z) = exponent X z.1 + exponent X z.2.1 + exponent X z.2.2 := by
  have hr₀ : (0 : ℝ) < z.1 := by exact_mod_cast hr
  have hs₀ : (0 : ℝ) < z.2.1 := by exact_mod_cast hs
  have ht₀ : (0 : ℝ) < z.2.2 := by exact_mod_cast ht
  unfold exponent tripleProduct
  rw [Nat.cast_mul, Nat.cast_mul, log_mul (mul_pos hr₀ hs₀).ne' ht₀.ne',
    log_mul hr₀.ne' hs₀.ne', add_div, add_div]

end
end TripleSwitch

end PartOuterShape

section PartOuterPad

namespace TripleSwitch

open Filter
open scoped Topology

noncomputable section

def AngleCell.aLower (cell : AngleCell) (d : ℝ) : ℝ := cell.aLo - d

def AngleCell.aUpper (cell : AngleCell) (d : ℝ) : ℝ := cell.aHi + d

def AngleCell.bLower (cell : AngleCell) (d a : ℝ) : ℝ := angleB a cell.vLo - 2*d

def AngleCell.bUpper (cell : AngleCell) (d a : ℝ) : ℝ := angleB a cell.vHi + 2*d

def AngleCell.bMin (cell : AngleCell) (d : ℝ) : ℝ := cell.bLo - 3*d

def AngleCell.cMin (cell : AngleCell) (d : ℝ) : ℝ := cell.cLo - 4*d

def AngleCell.bWidth (cell : AngleCell) (d : ℝ) : ℝ :=
  (cell.vHi-cell.vLo) * (span cell.aLo + 3*d/2) + 4*d

def AngleCell.Padded (cell : AngleCell) (d a b : ℝ) : Prop :=
  a ∈ Set.Icc (cell.aLower d) (cell.aUpper d) ∧
    b ∈ Set.Icc (cell.bLower d a) (cell.bUpper d a)

def AngleCell.paddedMass (cell : AngleCell) (d : ℝ) : ℝ :=
  ((1+d)*((cell.aUpper d-cell.aLower d)/cell.aLower d)+d) *
    ((1+d)*(cell.bWidth d/cell.bMin d)+d) / cell.cMin d

theorem AngleCell.paddedMass_zero (cell : AngleCell) : cell.paddedMass 0 = cell.mass := by
  simp [paddedMass, mass, aLower, aUpper, bWidth, bMin, cMin]

theorem AngleCell.paddedMass_continuous (cell : AngleCell) :
    ContinuousAt cell.paddedMass 0 := by
  unfold paddedMass aLower aUpper bWidth bMin cMin
  have ha : cell.aLo-(0:ℝ) ≠ 0 := by simpa using cell.aLo_pos.ne'
  have hb : cell.bLo-3*(0:ℝ) ≠ 0 := by simpa using cell.bLo_pos.ne'
  have hc : cell.cLo-4*(0:ℝ) ≠ 0 := by simpa using cell.cLo_pos.ne'
  fun_prop

theorem angleB_lipschitz {a A v d : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1)
    (h : |a-A| ≤ d) : |angleB a v-angleB A v| ≤ d := by
  have hv₂ : |1-3*v/2| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  rw [show angleB a v-angleB A v = (a-A)*(1-3*v/2) by unfold angleB span; ring,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv₂).trans h

theorem AngleCell.mem_padded_of_close {cell : AngleCell} {d a v A B : ℝ}
    (h : cell.Contains a v) (hA : |A-a| ≤ d) (hB : |B-angleB a v| ≤ d) :
    cell.Padded d A B := by
  have h₁ := abs_le.mp (angleB_lipschitz cell.lower_v (cell.ordered_v.trans cell.upper_v) hA)
  have h₂ := abs_le.mp (angleB_lipschitz (cell.lower_v.trans cell.ordered_v) cell.upper_v hA)
  have hs : 0 ≤ span a := by unfold span; linarith [h.1.2,cell.upper_a]
  have hm₁ : angleB a cell.vLo ≤ angleB a v := by
    unfold angleB
    exact add_le_add_right (mul_le_mul_of_nonneg_right h.2.1 hs) _
  have hm₂ : angleB a v ≤ angleB a cell.vHi := by
    unfold angleB
    exact add_le_add_right (mul_le_mul_of_nonneg_right h.2.2 hs) _
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp hA
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hB
  have hal := h.1.1
  have hau := h.1.2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold aLower; linarith only [hal,ha₁]
  · unfold aUpper; linarith only [hau,ha₂]
  · unfold bLower; linarith only [h₁.2,hm₁,hb₁]
  · unfold bUpper; linarith only [h₂.1,hm₂,hb₂]

theorem AngleCell.padded_bounds {cell : AngleCell} {d a : ℝ} (hd : 0 ≤ d)
    (ha : a ∈ Set.Icc (cell.aLower d) (cell.aUpper d)) :
    cell.bMin d ≤ cell.bLower d a ∧
    a + cell.bUpper d a ≤ 1 - cell.cMin d ∧
    cell.bUpper d a - cell.bLower d a ≤ cell.bWidth d := by
  let A := max cell.aLo (min cell.aHi a)
  have hAl : cell.aLo ≤ A := le_max_left _ _
  have hAu : A ≤ cell.aHi := max_le cell.ordered_a (min_le_left _ _)
  have hal := ha.1
  have hau := ha.2
  unfold aLower at hal
  unfold aUpper at hau
  have hA₁ : a-d ≤ A := (le_min (by linarith only [hau]) (by linarith only [hd])).trans
    (le_max_right _ _)
  have hA₂ : A ≤ a+d := max_le (by linarith only [hal])
    ((min_le_right _ _).trans (le_add_of_nonneg_right hd))
  have hA : |a-A| ≤ d := abs_le.mpr (by constructor <;> linarith only [hA₁,hA₂])
  have h₁ := abs_le.mp (angleB_lipschitz cell.lower_v (cell.ordered_v.trans cell.upper_v) hA)
  have h₂ := abs_le.mp (angleB_lipschitz (cell.lower_v.trans cell.ordered_v) cell.upper_v hA)
  have hlo := (cell.b_bounds (a := A) (v := cell.vLo)
    ⟨⟨hAl,hAu⟩,⟨le_rfl,cell.ordered_v⟩⟩).1
  have hhi := (cell.c_bounds (a := A) (v := cell.vHi)
    ⟨⟨hAl,hAu⟩,⟨cell.ordered_v,le_rfl⟩⟩).1
  change cell.cLo ≤ 1 - A - angleB A cell.vHi at hhi
  refine ⟨?_,?_,?_⟩
  · unfold bMin bLower; linarith only [h₁.1,hlo]
  · unfold bUpper cMin; linarith only [hA₁,h₂.2,hhi]
  · have hw := mul_le_mul_of_nonneg_left (show span a ≤ span cell.aLo + 3*d/2 by
        unfold span; linarith only [hal]) (sub_nonneg.mpr cell.ordered_v)
    unfold bWidth bUpper bLower angleB
    linarith only [hw]

end
end TripleSwitch

end PartOuterPad

section PartOuterPrime

open Filter Finset
open scoped Topology

namespace TripleSwitch

noncomputable section

def primesUpTo (x : ℝ) : Finset ℕ := (Ioc 0 ⌊x⌋₊).filter Nat.Prime

def primesBetween (a b : ℝ) : Finset ℕ := primesUpTo b \ primesUpTo a

theorem mem_primesUpTo {p : ℕ} {x : ℝ} :
    p ∈ primesUpTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  constructor
  · intro h
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    exact ⟨hp,(Nat.le_floor_iff' hp.ne_zero).mp (mem_Ioc.mp hm).2⟩
  · rintro ⟨hp,hp'⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,(Nat.le_floor_iff' hp.ne_zero).mpr hp'⟩,hp⟩

theorem mem_primesBetween {p : ℕ} {a b : ℝ} :
    p ∈ primesBetween a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  change p ∈ primesUpTo b \ primesUpTo a ↔ _
  simp only [Finset.mem_sdiff, mem_primesUpTo]
  constructor
  · rintro ⟨⟨hp,hb⟩,ha⟩
    exact ⟨hp,lt_of_not_ge (fun h => ha ⟨hp,h⟩),hb⟩
  · rintro ⟨hp,ha,hb⟩
    exact ⟨⟨hp,hb⟩,fun h => (not_le_of_gt ha) h.2⟩

lemma primesUpTo_mono : Monotone primesUpTo := by
  intro x y hxy
  apply Finset.filter_subset_filter
  exact Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)

private lemma primesUpTo_card_le {x : ℝ} (hx : 0 ≤ x) :
    (primesUpTo x).card ≤ x := by
  have h := Finset.card_le_card (filter_subset Nat.Prime (Ioc 0 ⌊x⌋₊))
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hx)

private theorem pnt :
    Tendsto (fun x : ℝ => (primesUpTo x).card * Real.log x / x) atTop (𝓝 1) := by
  simpa [primesUpTo, Nat.modEq_one] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (a := 1) (q := 1) (by decide))

lemma pnt_absolute {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |(primesUpTo x).card * Real.log x - x| ≤ ε*x := by
  filter_upwards [pnt.eventually (Ioo_mem_nhds
    (show 1-ε < (1:ℝ) by linarith) (show (1:ℝ) < 1+ε by linarith)),
    eventually_gt_atTop (0:ℝ)] with x hx hx₀
  obtain ⟨hl,hu⟩ := hx
  have h₁ := (lt_div_iff₀ hx₀).mp hl
  have h₂ := (div_lt_iff₀ hx₀).mp hu
  exact abs_le.mpr (by
    constructor <;> linarith only [h₁,h₂])

/-- The cumulative prime number theorem, with the upper endpoint's logarithm,
uniformly over all intermediate endpoints. -/
theorem prime_cumulative_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ x →
      |(primesUpTo y).card * Real.log x - y| ≤ ε*x := by
  let c := min (ε/8) (1/2:ℝ)
  let δ := min (ε/8) (1/8:ℝ)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hc' : c ≤ (1/2:ℝ) := min_le_right _ _
  have hcε : c ≤ ε/8 := min_le_left _ _
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε/8 := min_le_left _ _
  have hcx := tendsto_id.const_mul_atTop hc
  have hℓ := Real.tendsto_log_atTop.comp hcx
  obtain ⟨T,hT⟩ := eventually_atTop.mp (pnt_absolute hδ)
  filter_upwards [eventually_gt_atTop (1:ℝ), hcx.eventually (eventually_ge_atTop T),
    hℓ.eventually (eventually_ge_atTop (max (1/δ) (-Real.log c)))] with x hx hxc hlogc
  intro y hy hxy
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hcx₀ : 0 < c*x := mul_pos hc hx₀
  have hlcx : 0 < Real.log (c*x) :=
    (one_div_pos.mpr hδ).trans_le ((le_max_left _ _).trans hlogc)
  have hcComp : Real.log x ≤ 2 * Real.log (c*x) := by
    have h := (le_max_right (1/δ) (-Real.log c)).trans hlogc
    change -Real.log c ≤ Real.log (c*x) at h
    linarith only [h, Real.log_mul hc.ne' hx₀.ne']
  have big {y : ℝ} (hc_y : c*x ≤ y) (hy_x : y ≤ x) :
      |(primesUpTo y).card * Real.log x - y| ≤ (3*δ)*x := by
    have hy₀ := hcx₀.trans_le hc_y
    have hlcy := Real.log_le_log hcx₀ hc_y
    have hly := hlcx.trans_le hlcy
    have hLxy := Real.log_le_log hy₀ hy_x
    have hquot : Real.log x / Real.log y ≤ 2 :=
      (div_le_iff₀ hly).mpr (hcComp.trans (by linarith only [hlcy]))
    have hquot₀ : 0 ≤ Real.log x / Real.log y := div_nonneg hlogx hly.le
    have hquot₁ : 1 ≤ Real.log x / Real.log y := (le_div_iff₀ hly).mpr (by simpa using hLxy)
    have hP := hT y (hxc.trans hc_y)
    have hg : y * (Real.log x / Real.log y - 1) ≤ δ*x := by
      have hXy : 0 < x/y := div_pos hx₀ hy₀
      have hh := Real.log_le_sub_one_of_pos hXy
      have ha : y * Real.log (x/y) ≤ x := by
        have hh' : Real.log (x/y) ≤ x/y := hh.trans (sub_le_self _ zero_le_one)
        have res := mul_le_mul_of_nonneg_left hh' hy₀.le
        have he : y * (x/y) = x := by field_simp
        rwa [he] at res
      have hb : 1 ≤ δ * Real.log y := by
        have h := ((le_max_left (1/δ) (-Real.log c)).trans hlogc).trans hlcy
        simpa [mul_comm] using (div_le_iff₀ hδ).mp h
      calc
        _ = (y * Real.log (x/y)) / Real.log y := by
          rw [Real.log_div hx₀.ne' hy₀.ne']
          field_simp
        _ ≤ x / Real.log y := div_le_div_of_nonneg_right ha hly.le
        _ ≤ δ*x := (div_le_iff₀ hly).mpr (by
          nlinarith only [mul_le_mul_of_nonneg_left hb hx₀.le])
    calc
      _ = |((primesUpTo y).card * Real.log y - y) * (Real.log x / Real.log y) +
          y * (Real.log x / Real.log y - 1)| := by
            congr 1
            field_simp
            ring
      _ ≤ |(primesUpTo y).card * Real.log y - y| * (Real.log x / Real.log y) +
          y * (Real.log x / Real.log y - 1) := by
            simpa [abs_mul, abs_of_nonneg hquot₀, abs_of_nonneg
              (mul_nonneg hy₀.le (sub_nonneg.mpr hquot₁))] using
              abs_add_le (((primesUpTo y).card * Real.log y - y) *
                (Real.log x / Real.log y)) (y * (Real.log x / Real.log y - 1))
      _ ≤ (δ*y)*2 + δ*x := add_le_add
            (mul_le_mul hP hquot hquot₀ (mul_nonneg hδ.le hy₀.le)) hg
      _ ≤ (3*δ)*x := by
        nlinarith only [mul_le_mul_of_nonneg_left hy_x hδ.le]
  by_cases hcy : c*x ≤ y
  · exact (big hcy hxy).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hδε,hε]) hx₀.le)
  · have hcy' := le_of_not_ge hcy
    have hcount := Finset.card_le_card (primesUpTo_mono hcy')
    have hc_x : c*x ≤ x := mul_le_of_le_one_left hx₀.le (hc'.trans (by norm_num))
    have hcP := (abs_le.mp (big le_rfl hc_x)).2
    have hz₁ : (primesUpTo y).card * Real.log x ≤ (c+3*δ)*x := by
      have hsmall := mul_le_mul_of_nonneg_right
        (show ((primesUpTo y).card:ℝ) ≤ (primesUpTo (c*x)).card from Nat.cast_le.mpr hcount)
        hlogx
      linarith only [hsmall,hcP]
    have hz₀ : 0 ≤ (primesUpTo y).card * Real.log x := mul_nonneg (by positivity) hlogx
    apply abs_le.mpr
    constructor <;> nlinarith only [hz₀,hz₁,hcy',hy,
      mul_le_mul_of_nonneg_right hcε hx₀.le,mul_le_mul_of_nonneg_right hδε hx₀.le]

/-- The prime interval asymptotic with additive error uniform in its lower endpoint. -/
theorem prime_interval_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ x →
      |((primesUpTo x \ primesUpTo y).card:ℝ) * Real.log x - (x-y)| ≤ ε*x := by
  filter_upwards [prime_cumulative_uniform (show 0 < ε/2 by positivity),
    eventually_gt_atTop (0:ℝ)] with x hu hx
  intro y hy hyx
  rw [card_sdiff_of_subset (primesUpTo_mono hyx)]
  push_cast [Finset.card_le_card (primesUpTo_mono hyx)]
  have h₁ := hu x hx.le le_rfl
  have h₂ := hu y hy hyx
  rw [show (((primesUpTo x).card:ℝ) - (primesUpTo y).card) * Real.log x - (x-y) =
      ((primesUpTo x).card * Real.log x - x) - ((primesUpTo y).card * Real.log x - y) by ring]
  exact (abs_sub _ _).trans (by linarith only [add_le_add h₁ h₂])

end
end TripleSwitch

end PartOuterPrime

section PartOuterFibre

open Filter Finset Real
open scoped Topology

namespace TripleSwitch

noncomputable section

def primeFibre (A B : ℝ) (r s : ℕ) : Finset ℕ :=
  primesBetween (A/((r:ℝ)*s)) (B/((r:ℝ)*s))

theorem mem_primeFibre {A B : ℝ} {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) :
    t ∈ primeFibre A B r s ↔ t.Prime ∧ A < (r:ℝ)*s*t ∧ (r:ℝ)*s*t ≤ B := by
  have hu : 0 < (r:ℝ)*s := mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hs)
  unfold primeFibre
  rw [mem_primesBetween, div_lt_iff₀ hu, le_div_iff₀ hu]
  simp only [mul_comm (t:ℝ)]

theorem log_nat_tendsto : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Count the last prime, retaining the actual moving product interval. -/
theorem prime_fibre_uniform {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ A B : ℝ, 0 ≤ A → A ≤ B → (X : ℝ) ≤ B →
      ∀ r s : ℕ, 0 < r → 0 < s → exponent X r + exponent X s ≤ 1-c →
        ((primeFibre A B r s).card : ℝ) ≤ (B - A + d*B) / ((r:ℝ)*s*c*log X) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (prime_interval_uniform hd)
  have hlarge : Tendsto (fun X : ℕ => exp (c * log (X:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp (log_nat_tendsto.const_mul_atTop hc)
  filter_upwards [hlarge.eventually (eventually_ge_atTop T),
    eventually_gt_atTop (1:ℕ)] with X hbig hX
  intro A B hA hAB hB r s hr hs hsum
  let u : ℝ := (r:ℝ)*s
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans hx
  have hlx := log_pos hx
  have hu : 0 < u := mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hs)
  have hb := hx₀.trans_le hB
  have hprod : log u ≤ (1-c)*log X := by
    unfold exponent at hsum
    rw [← add_div] at hsum
    simpa only [u, log_mul (Nat.cast_pos.mpr hr).ne' (Nat.cast_pos.mpr hs).ne'] using
      (div_le_iff₀ hlx).mp hsum
  have hlog : c * log X ≤ log (B/u) := by
    rw [log_div hb.ne' hu.ne']
    have hh := log_le_log hx₀ hB
    linarith only [hprod,hh]
  have ht := hbig.trans ((le_log_iff_exp_le (div_pos hb hu)).mp hlog)
  have hp := (abs_le.mp (hT (B/u) ht (A/u) (div_nonneg hA hu.le)
    (div_le_div_of_nonneg_right hAB hu.le))).2
  have he : B / u - A / u + d * (B / u) = (B-A+d*B)/u := by ring
  have hcard : ((primeFibre A B r s).card : ℝ) * (c*log X) ≤ (B-A+d*B)/u := by
    change (((primesUpTo (B/u) \ primesUpTo (A/u)).card : ℝ) * (c*log X)) ≤ _
    have hm := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ ((primesUpTo (B/u) \ primesUpTo (A/u)).card : ℝ) by positivity)
    linarith only [hm,hp,he]
  apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)*s*c*log X)).mpr
  have h := (le_div_iff₀ hu).mp hcard
  convert h using 1
  unfold u
  ring

end
end TripleSwitch

end PartOuterFibre

section PartOuterHarmonic

open Filter Finset Real MeasureTheory
open scoped Topology

namespace TripleSwitch

noncomputable section

private def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

private theorem sum_primeIndicator (x : ℝ) :
    (∑ n ∈ Icc 0 ⌊x⌋₊, primeIndicator n) = (primesUpTo x).card := by
  rw [show primesUpTo x = (Icc 0 ⌊x⌋₊).filter Nat.Prime by
    ext n
    simp only [primesUpTo, mem_filter, mem_Icc, mem_Ioc, zero_le, true_and]
    exact ⟨fun ⟨hn,hp⟩ => ⟨hn.2,hp⟩,fun ⟨hn,hp⟩ => ⟨⟨hp.pos,hn⟩,hp⟩⟩]
  simp only [primeIndicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem primesBetween_eq (a b : ℝ) :
    primesBetween a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
  ext n
  rw [mem_primesBetween, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hp,ha,hb⟩
    exact ⟨⟨lt_of_not_ge (fun h => (not_le_of_gt ha) ((Nat.le_floor_iff' hp.ne_zero).mp h)),
      (Nat.le_floor_iff' hp.ne_zero).mpr hb⟩,hp⟩
  · rintro ⟨⟨ha,hb⟩,hp⟩
    exact ⟨hp,lt_of_not_ge (fun h => (not_le_of_gt ha) ((Nat.le_floor_iff' hp.ne_zero).mpr h)),
      (Nat.le_floor_iff' hp.ne_zero).mp hb⟩

private theorem integrable_deriv_inv {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (deriv fun x : ℝ => x⁻¹) (Set.Icc a b) := by
  rw [deriv_inv']
  have hi : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (Set.Icc a b) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun _ hx => pow_ne_zero _ (ha.trans_le hx.1).ne')
  exact hi.neg.integrableOn_Icc

private theorem harmonic_abel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ p ∈ primesBetween a b, (p : ℝ)⁻¹) =
      (primesUpTo b).card / b - (primesUpTo a).card / a +
        ∫ x in a..b, (primesUpTo x).card / x^2 := by
  have h := sum_mul_eq_sub_sub_integral_mul primeIndicator ha.le hab
    (f := fun x : ℝ => x⁻¹)
    (fun x hx => (hasDerivAt_inv (ha.trans_le hx.1).ne').differentiableAt)
    (integrable_deriv_inv ha)
  simp only [sum_primeIndicator, deriv_inv', neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add,
    ← intervalIntegral.integral_of_le hab] at h
  rw [primesBetween_eq, sum_filter]
  simpa only [primeIndicator, mul_ite, mul_one, mul_zero, div_eq_mul_inv,
    mul_comm] using h

private theorem harmonic_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => (primesUpTo x).card / x^2) volume a b := by
  have hi := integrableOn_mul_sum_Icc primeIndicator (m := 0) ha.le (integrable_deriv_inv (b := b) ha)
  have hn : IntegrableOn (fun x : ℝ => -(deriv (fun t : ℝ => t⁻¹) x *
      ∑ k ∈ Icc 0 ⌊x⌋₊, primeIndicator k)) (Set.Icc a b) := hi.neg
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simpa only [deriv_inv', neg_mul, neg_neg, sum_primeIndicator, div_eq_mul_inv,
    mul_comm] using hn

/-- Harmonic mass with arbitrary moving endpoints above the same threshold. -/
theorem prime_harmonic_uniform {d : ℝ} (hd : 0 < d) :
    ∀ᶠ A : ℝ in atTop, ∀ a b : ℝ, A ≤ a → a ≤ b →
      (∑ p ∈ primesBetween a b, (p : ℝ)⁻¹) ≤
        (1+d) * ((log b-log a)/log a) + d := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (pnt_absolute hd)
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop ((1+d)/d))] with A hA hA₁ hAd
  intro a b hAa hab
  have ha := hA₁.trans_le hAa
  have ha₀ := zero_lt_one.trans ha
  have hb₀ := ha₀.trans_le hab
  have hla := log_pos ha
  have point {x : ℝ} (hx : a ≤ x) : (primesUpTo x).card / x ≤ (1+d) / log x := by
    have eq₁ := (abs_le.mp (hT x (hA.trans (hAa.trans hx)))).2
    exact (div_le_div_iff₀ (ha₀.trans_le hx) (log_pos (ha.trans_le hx))).mpr
      (by linarith only [eq₁])
  have hπb : (primesUpTo b).card / b ≤ d := by
    refine (point hab).trans ((div_le_iff₀ (log_pos (ha.trans_le hab))).mpr ?_)
    have hlog := log_le_log (zero_lt_one.trans hA₁) (hAa.trans hab)
    nlinarith only [(div_le_iff₀ hd).mp (hAd.trans hlog)]
  have hπa : 0 ≤ (primesUpTo a).card / a := by positivity
  let C := (1+d) / log a
  have hC : ∀ x ∈ Set.Icc a b, (primesUpTo x).card / x^2 ≤ C * x⁻¹ := by
    intro x hx
    have hx₀ := ha₀.trans_le hx.1
    have hlog := log_le_log ha₀ hx.1
    have hm : (1+d) / log x ≤ C := div_le_div_of_nonneg_left (by positivity) hla hlog
    calc
      (primesUpTo x).card / x^2 = ((primesUpTo x).card / x) * x⁻¹ := by
        rw [div_eq_mul_inv, pow_two, mul_inv_rev, div_eq_mul_inv, mul_assoc]
      _ ≤ C * x⁻¹ := mul_le_mul_of_nonneg_right ((point hx.1).trans hm) (inv_nonneg.mpr hx₀.le)
  have hI : IntervalIntegrable (fun x : ℝ => C * x⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a b) :=
      continuous_id.continuousOn.inv₀ (fun _ hx => (ha₀.trans_le hx.1).ne')
    exact continuousOn_const.mul hc
  have hi := intervalIntegral.integral_mono_on hab (harmonic_integrable ha₀ hab) hI hC
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha₀ hb₀,
    log_div hb₀.ne' ha₀.ne'] at hi
  rw [harmonic_abel ha₀ hab]
  calc
    _ ≤ d + C * (log b - log a) := by linarith only [hπa,hπb,hi]
    _ = _ := by unfold C; ring

private theorem sum_closed_le {a b : ℝ} {S : Finset ℕ}
    (ha : 0 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b) :
    (∑ p ∈ S, (p : ℝ)⁻¹) ≤ (∑ p ∈ primesBetween a b, (p : ℝ)⁻¹) + a⁻¹ := by
  classical
  let same := S.filter (fun p : ℕ => (p : ℝ) = a)
  let above := S.filter (fun p : ℕ => a < (p : ℝ))
  have hsplit : above ∪ same = S := by
    ext p
    simp only [above, same, mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases lt_or_eq_of_le (hS p h).2.1 with hl | he
      · exact Or.inl ⟨h,hl⟩
      · exact Or.inr ⟨h,he.symm⟩
  have hdis : Disjoint above same := disjoint_left.mpr (by
    intro p hp hp'
    obtain ⟨_,he⟩ := mem_filter.mp hp'
    exact (lt_irrefl a) (he ▸ (mem_filter.mp hp).2))
  have habove : above ⊆ primesBetween a b := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨hp',_,hb⟩ := hS p h₁
    exact mem_primesBetween.mpr ⟨hp',h₂,hb⟩
  have hs : (∑ p ∈ same, (p : ℝ)⁻¹) ≤ a⁻¹ := by
    have hcard : same.card ≤ 1 := card_le_one.mpr (by
      intro p hp q hq
      exact Nat.cast_inj.mp ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
    calc
      _ = ∑ _p ∈ same, a⁻¹ := sum_congr rfl fun _ hp => by rw [(mem_filter.mp hp).2]
      _ ≤ a⁻¹ := by
        by_cases h : same.Nonempty
        · have hc : same.card = 1 := le_antisymm hcard (one_le_card.mpr h)
          simp only [sum_const, hc, one_nsmul, le_refl]
        · have he : same = ∅ := not_nonempty_iff_eq_empty.mp h
          rw [he, sum_empty]
          exact inv_nonneg.mpr ha
  rw [← hsplit, sum_union hdis]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg habove (by intros; positivity)) hs

/-- A uniform harmonic bound in logarithmic coordinates, including both endpoints. -/
theorem prime_harmonic_log_band {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, ∀ a b : ℝ, m ≤ a → a ≤ b → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ a*L ≤ log p ∧ log p ≤ b*L) →
      (∑ p ∈ S, (p : ℝ)⁻¹) ≤ (1+d)*((b-a)/a)+d := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (prime_harmonic_uniform (show 0 < d/2 by positivity))
  have hexp : Tendsto (fun L : ℝ => exp (m*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hm)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hexp.eventually (eventually_ge_atTop (max T (2/d)))] with L hL hlarge
  intro a b ha hab S hS
  have ha₀ := hm.trans_le ha
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hL.le)
  have hlog := (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hL.le))
  have hmass := hT (exp (a*L)) ((le_max_left _ _).trans (hlarge.trans he))
    (exp (a*L)) (exp (b*L)) le_rfl hlog
  have hinv : (exp (a*L))⁻¹ ≤ d/2 := by
    rw [← one_div]
    refine (div_le_iff₀ (exp_pos _)).mpr ?_
    have h := (le_max_right _ _).trans (hlarge.trans he)
    nlinarith only [(div_le_iff₀ hd).mp h]
  have hq₀ : 0 ≤ (b-a)/a := div_nonneg (sub_nonneg.mpr hab) ha₀.le
  have hq : (b*L-a*L)/(a*L) = (b-a)/a := by
    field_simp
  simp only [log_exp, hq] at hmass
  calc
    (∑ p ∈ S, (p : ℝ)⁻¹) ≤ (∑ p ∈ primesBetween (exp (a*L)) (exp (b*L)), (p : ℝ)⁻¹) +
        (exp (a*L))⁻¹ := by
      apply sum_closed_le (exp_pos _).le
      intro p hp
      obtain ⟨hpp,hl,hu⟩ := hS p hp
      have hp₀ : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      exact ⟨hpp, exp_log hp₀ ▸ exp_le_exp.mpr hl, exp_log hp₀ ▸ exp_le_exp.mpr hu⟩
    _ ≤ (1+d/2)*((b-a)/a)+d/2+d/2 := add_le_add hmass hinv
    _ ≤ _ := by nlinarith only [mul_nonneg hq₀ hd.le]

end
end TripleSwitch

end PartOuterHarmonic

section PartOuterMass

open Filter Finset Real
open scoped Topology

namespace TripleSwitch

noncomputable section

def primeBand (X : ℕ) (a b : ℝ) : Finset ℕ :=
  (primesUpTo (exp (b*log X))).filter (fun p => a ≤ exponent X p)

theorem mem_primeBand {X p : ℕ} {a b : ℝ} (hX : 1 < X) :
    p ∈ primeBand X a b ↔ p.Prime ∧ exponent X p ∈ Set.Icc a b := by
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  rw [primeBand, mem_filter, mem_primesUpTo]
  constructor
  · rintro ⟨⟨hp,hq⟩,ha⟩
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact ⟨hp,ha,(div_le_iff₀ hL).mpr ((log_le_iff_le_exp hp₀).mpr hq)⟩
  · rintro ⟨hp,ha,hb⟩
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact ⟨⟨hp,(log_le_iff_le_exp hp₀).mp ((div_le_iff₀ hL).mp hb)⟩,ha⟩

def tripleEmbedding : (Σ _r : ℕ, Σ _s : ℕ, ℕ) ↪ PrimeTriple where
  toFun z := (z.1,z.2.1,z.2.2)
  inj' := by
    rintro ⟨r,s,t⟩ ⟨r',s',t'⟩ h
    change (r,s,t) = (r',s',t') at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl

def AngleCell.massTriples (cell : AngleCell) (d : ℝ) (X : ℕ) (A B : ℝ) : Finset PrimeTriple :=
  ((primeBand X (cell.aLower d) (cell.aUpper d)).sigma fun r =>
    (primeBand X (cell.bLower d (exponent X r)) (cell.bUpper d (exponent X r))).sigma fun s =>
      primeFibre A B r s).map tripleEmbedding

theorem AngleCell.mem_massTriples {cell : AngleCell} {d : ℝ} {X : ℕ} {A B : ℝ}
    {z : PrimeTriple} (hX : 1 < X) :
    z ∈ cell.massTriples d X A B ↔
      z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime ∧
        cell.Padded d (exponent X z.1) (exponent X z.2.1) ∧
        A < (tripleProduct z : ℝ) ∧ (tripleProduct z : ℝ) ≤ B := by
  rcases z with ⟨r,s,t⟩
  rw [massTriples, Finset.mem_map]
  constructor
  · rintro ⟨⟨r',s',t'⟩,hz,he⟩
    change (r',s',t') = (r,s,t) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp only [mem_sigma, mem_primeBand hX] at hz
    obtain ⟨⟨hr,hr'⟩,⟨hs,hs'⟩,ht⟩ := hz
    obtain ⟨ht',hA,hB⟩ := (mem_primeFibre hr.pos hs.pos).mp ht
    simp only [tripleProduct, Nat.cast_mul]
    exact ⟨hr,hs,ht',⟨hr',hs'⟩,hA,hB⟩
  · rintro ⟨hr,hs,ht,⟨hr',hs'⟩,hA,hB⟩
    refine ⟨⟨r,s,t⟩,?_,rfl⟩
    simp only [mem_sigma, mem_primeBand hX,
      mem_primeFibre hr.pos hs.pos]
    simp only [tripleProduct, Nat.cast_mul] at hA hB
    exact ⟨⟨hr,hr'⟩,⟨hs,hs'⟩,ht,hA,hB⟩

private theorem band_mass {X : ℕ} {m d : ℝ} (hX : 1 < X)
    (h : ∀ a b : ℝ, m ≤ a → a ≤ b → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ a*log X ≤ log p ∧ log p ≤ b*log X) →
      (∑ p ∈ S, (p : ℝ)⁻¹) ≤ (1+d)*((b-a)/a)+d)
    {a b : ℝ} (ha : m ≤ a) (hab : a ≤ b) :
    (∑ p ∈ primeBand X a b, (p : ℝ)⁻¹) ≤ (1+d)*((b-a)/a)+d := by
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  refine h _ _ ha hab _ (fun p hp => ?_)
  obtain ⟨hp,hl,hu⟩ := (mem_primeBand hX).mp hp
  exact ⟨hp,(le_div_iff₀ hL).mp hl,(div_le_iff₀ hL).mp hu⟩

/-- The harmonic volume of an angular cell bounds its triple count with moving product endpoints. -/
theorem AngleCell.massTriples_upper (cell : AngleCell) {d : ℝ} (hd : 0 < d)
    (ha : 0 < cell.aLower d) (hb : 0 < cell.bMin d) (hc : 0 < cell.cMin d) :
    ∀ᶠ X : ℕ in atTop, ∀ A B : ℝ, 0 ≤ A → A ≤ B → (X : ℝ) ≤ B →
      ((cell.massTriples d X A B).card : ℝ) ≤ ((B-A+d*B)/log X)*cell.paddedMass d := by
  let m := min (cell.aLower d) (cell.bMin d)
  have hm : 0 < m := lt_min ha hb
  filter_upwards [log_nat_tendsto.eventually (prime_harmonic_log_band hm hd),
    prime_fibre_uniform hc hd, eventually_gt_atTop (1:ℕ)] with X hharm hfib hX
  intro A B hA hAB hB
  let K := (B-A+d*B)/(cell.cMin d*log X)
  let J := (1+d)*(cell.bWidth d/cell.bMin d)+d
  let u := primeBand X (cell.aLower d) (cell.aUpper d)
  let v := fun r => primeBand X (cell.bLower d (exponent X r)) (cell.bUpper d (exponent X r))
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have hB₀ : 0 ≤ B := (Nat.cast_nonneg X).trans hB
  have hK : 0 ≤ K := div_nonneg (by linarith only [hAB,mul_nonneg hd.le hB₀])
    (mul_nonneg hc.le hL.le)
  have hJ : 0 ≤ J := by
    have hspan : 0 ≤ span cell.aLo := by unfold span; linarith [cell.ordered_a,cell.upper_a]
    have hwidth : 0 ≤ cell.bWidth d := by
      unfold bWidth
      positivity [sub_nonneg.mpr cell.ordered_v]
    exact add_nonneg (mul_nonneg (by positivity) (div_nonneg hwidth hb.le)) hd.le
  have hshort : (∑ r ∈ u, (r:ℝ)⁻¹) ≤ (1+d)*((cell.aUpper d-cell.aLower d)/cell.aLower d)+d :=
    band_mass hX hharm (min_le_left _ _) (by
      unfold aUpper aLower
      linarith [cell.ordered_a])
  have hlong (r : ℕ) (hr : r ∈ u) : (∑ s ∈ v r, (s:ℝ)⁻¹) ≤ J := by
    obtain ⟨_,hr'⟩ := (mem_primeBand hX).mp hr
    obtain ⟨hl,_,hw⟩ := cell.padded_bounds hd.le hr'
    by_cases hls : cell.bLower d (exponent X r) ≤ cell.bUpper d (exponent X r)
    · refine (band_mass hX hharm ((min_le_right _ _).trans hl) hls).trans ?_
      apply add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (div_le_div_of_nonneg_right hw ((hb.trans_le hl).le)).trans
        (div_le_div_of_nonneg_left (by linarith only [hls,hw]) hb hl)
    · have he : v r = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro s hs
        obtain ⟨_,hlo,hhi⟩ := (mem_primeBand hX).mp hs
        exact hls (hlo.trans hhi))
      rw [he,sum_empty]
      exact hJ
  have hf (r : ℕ) (hr : r ∈ u) (s : ℕ) (hs : s ∈ v r) :
      ((primeFibre A B r s).card : ℝ) ≤ (r:ℝ)⁻¹*((s:ℝ)⁻¹*K) := by
    obtain ⟨hp,hr'⟩ := (mem_primeBand hX).mp hr
    obtain ⟨hq,hs'⟩ := (mem_primeBand hX).mp hs
    have hbound := (cell.padded_bounds hd.le hr').2.1
    have hsum : exponent X r + exponent X s ≤ 1-cell.cMin d := by
      exact (add_le_add_right hs'.2 _).trans_eq (by ring) |>.trans hbound
    refine (hfib A B hA hAB hB r s hp.pos hq.pos hsum).trans_eq ?_
    unfold K
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  calc
    ((cell.massTriples d X A B).card : ℝ) = ∑ r ∈ u, ∑ s ∈ v r, ((primeFibre A B r s).card : ℝ) := by
      simp only [massTriples, card_map, card_sigma, Nat.cast_sum, u, v]
    _ ≤ ∑ r ∈ u, ∑ s ∈ v r, (r:ℝ)⁻¹*((s:ℝ)⁻¹*K) :=
      sum_le_sum fun r hr => sum_le_sum fun s hs => hf r hr s hs
    _ = ∑ r ∈ u, (r:ℝ)⁻¹*((∑ s ∈ v r, (s:ℝ)⁻¹)*K) := by
      simp only [sum_mul, mul_sum]
    _ ≤ ∑ r ∈ u, (r:ℝ)⁻¹*(J*K) := sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlong r hr) hK) (by positivity)
    _ = (∑ r ∈ u, (r:ℝ)⁻¹)*(J*K) := by rw [sum_mul]
    _ ≤ ((1+d)*((cell.aUpper d-cell.aLower d)/cell.aLower d)+d)*(J*K) :=
      mul_le_mul_of_nonneg_right hshort (mul_nonneg hJ hK)
    _ = _ := by unfold paddedMass J K; simp only [div_eq_mul_inv,mul_inv_rev]; ring

end
end TripleSwitch

end PartOuterMass

section PartOuterMesh

open Filter Finset Real
open scoped Topology

namespace TripleSwitch

noncomputable section

def geoKey (ρ : ℝ) (n : ℕ) : ℕ := ⌊log n / log ρ⌋₊

def geoBase (ρ : ℝ) (i : ℕ) : ℝ := exp (i * log ρ)

def geoPrimes (ρ : ℝ) (i : ℕ) : Finset ℕ :=
  (primesUpTo (ρ * geoBase ρ i)).filter (fun p => geoKey ρ p = i)

def tripleKey (ρ : ℝ) (z : PrimeTriple) : PrimeTriple :=
  (geoKey ρ z.1,geoKey ρ z.2.1,geoKey ρ z.2.2)

def geoBox (ρ : ℝ) (i : PrimeTriple) : Finset PrimeTriple :=
  geoPrimes ρ i.1 ×ˢ (geoPrimes ρ i.2.1 ×ˢ geoPrimes ρ i.2.2)

def geoSelected (ρ : ℝ) (i : PrimeTriple) : Finset PrimeTriple :=
  (geoBox ρ i).filter (fun z => (tripleProduct z-2).Prime)

def geoIndices (ρ : ℝ) (X : ℕ) : Finset PrimeTriple :=
  let k := geoKey ρ (X+2)+1
  range k ×ˢ (range k ×ˢ range k)

theorem geoKey_log_bounds {ρ : ℝ} (hρ : 1 < ρ) {r : ℕ} (hr : 0 < r) :
    (geoKey ρ r : ℝ)*log ρ ≤ log r ∧ log r < ((geoKey ρ r : ℝ)+1)*log ρ := by
  have hlog := log_pos hρ
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h := div_nonneg (log_nonneg hr') hlog.le
  exact ⟨(le_div_iff₀ hlog).mp (Nat.floor_le h),
    (div_lt_iff₀ hlog).mp (Nat.lt_floor_add_one (log (r:ℝ)/log ρ))⟩

theorem geoKey_bounds {ρ : ℝ} (hρ : 1 < ρ) {r : ℕ} (hr : 0 < r) :
    geoBase ρ (geoKey ρ r) ≤ r ∧ (r : ℝ) < ρ * geoBase ρ (geoKey ρ r) := by
  have hp := geoKey_log_bounds hρ hr
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hρ₀ := zero_lt_one.trans hρ
  unfold geoBase
  constructor
  · exact exp_log hr₀ ▸ exp_le_exp.mpr hp.1
  · have h := exp_lt_exp.mpr hp.2
    rw [exp_log hr₀, add_mul, one_mul, exp_add, exp_log hρ₀, mul_comm] at h
    exact h

theorem geoKey_mono {ρ : ℝ} (hρ : 1 < ρ) {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    geoKey ρ r ≤ geoKey ρ s := by
  unfold geoKey
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (log_le_log (by exact_mod_cast hr) (by exact_mod_cast hrs)) (log_nonneg hρ.le))

theorem mem_geoPrimes {ρ : ℝ} {p i : ℕ} (hρ : 1 < ρ) :
    p ∈ geoPrimes ρ i ↔ p.Prime ∧ geoKey ρ p = i := by
  rw [geoPrimes, mem_filter, mem_primesUpTo]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hp,rfl⟩
    exact ⟨⟨hp,(geoKey_bounds hρ hp.pos).2.le⟩,rfl⟩

theorem mem_geoBox {ρ : ℝ} {z i : PrimeTriple} (hρ : 1 < ρ) :
    z ∈ geoBox ρ i ↔ z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime ∧ tripleKey ρ z = i := by
  rcases z with ⟨r,s,t⟩
  rcases i with ⟨i,j,k⟩
  simp only [geoBox, mem_product, mem_geoPrimes hρ, tripleKey, Prod.mk.injEq]
  tauto

theorem geo_close {ρ : ℝ} (hρ : 1 < ρ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (h : geoKey ρ r = geoKey ρ s) : (r : ℝ) < ρ*s ∧ (s : ℝ) < ρ*r := by
  obtain ⟨hl,hu⟩ := geoKey_bounds hρ hr
  obtain ⟨hl',hu'⟩ := geoKey_bounds hρ hs
  rw [← h] at hl' hu'
  exact ⟨hu.trans_le (mul_le_mul_of_nonneg_left hl' (by linarith)),
    hu'.trans_le (mul_le_mul_of_nonneg_left hl (by linarith))⟩

theorem exponent_geo_close {ρ : ℝ} (hρ : 1 < ρ) {X r s : ℕ} (hX : 1 < X)
    (hr : 0 < r) (hs : 0 < s) (h : geoKey ρ r = geoKey ρ s) :
    |exponent X r - exponent X s| ≤ log ρ / log X := by
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  obtain ⟨hl,hu⟩ := geoKey_log_bounds hρ hr
  obtain ⟨hl',hu'⟩ := geoKey_log_bounds hρ hs
  rw [← h] at hl' hu'
  have hh : |log (r:ℝ)-log (s:ℝ)| ≤ log ρ := abs_le.mpr
    (by constructor <;> linarith only [hl,hu,hl',hu'])
  unfold exponent
  rw [← sub_div, abs_div, abs_of_nonneg hL.le]
  exact div_le_div_of_nonneg_right hh hL.le

theorem geo_product_close {ρ : ℝ} (hρ : 1 < ρ) {z w : PrimeTriple}
    (hz : z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime)
    (hw : w.1.Prime ∧ w.2.1.Prime ∧ w.2.2.Prime)
    (hi : tripleKey ρ z = tripleKey ρ w) :
    (tripleProduct z : ℝ) < ρ^3 * tripleProduct w ∧
      (tripleProduct w : ℝ) < ρ^3 * tripleProduct z := by
  obtain ⟨h₁,h₂,h₃⟩ := by simpa only [tripleKey, Prod.mk.injEq] using hi
  have p₁ := geo_close hρ hz.1.pos hw.1.pos h₁
  have p₂ := geo_close hρ hz.2.1.pos hw.2.1.pos h₂
  have p₃ := geo_close hρ hz.2.2.pos hw.2.2.pos h₃
  have hρ₀ := zero_lt_one.trans hρ
  have hz₂ : (0 : ℝ) < z.2.1 := Nat.cast_pos.mpr hz.2.1.pos
  have hz₃ : (0 : ℝ) < z.2.2 := Nat.cast_pos.mpr hz.2.2.pos
  have hw₂ : (0 : ℝ) < w.2.1 := Nat.cast_pos.mpr hw.2.1.pos
  have hw₃ : (0 : ℝ) < w.2.2 := Nat.cast_pos.mpr hw.2.2.pos
  simp only [tripleProduct, Nat.cast_mul]
  constructor
  · have h := mul_lt_mul_of_pos_left p₃.1 (mul_pos (Nat.cast_pos.mpr hz.1.pos)
      (Nat.cast_pos.mpr hz.2.1.pos))
    have h' := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left p₂.1 (Nat.cast_pos.mpr hz.1.pos)) (by positivity : 0 < ρ*(w.2.2:ℝ))
    have h'' := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right p₁.1 (by positivity : 0 < ρ*(w.2.1:ℝ)))
      (by positivity : 0 < ρ*(w.2.2:ℝ))
    exact (h.trans (h'.trans h'')).trans_eq (by ring)
  · have h := mul_lt_mul_of_pos_left p₃.2 (mul_pos (Nat.cast_pos.mpr hw.1.pos)
      (Nat.cast_pos.mpr hw.2.1.pos))
    have h' := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left p₂.2 (Nat.cast_pos.mpr hw.1.pos)) (by positivity : 0 < ρ*(z.2.2:ℝ))
    have h'' := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right p₁.2 (by positivity : 0 < ρ*(z.2.1:ℝ)))
      (by positivity : 0 < ρ*(z.2.2:ℝ))
    exact (h.trans (h'.trans h'')).trans_eq (by ring)

theorem tripleKey_mem_geoIndices {ρ : ℝ} (hρ : 1 < ρ) {X : ℕ} {z : PrimeTriple}
    (hz : z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime) (hprod : tripleProduct z ≤ X+2) :
    tripleKey ρ z ∈ geoIndices ρ X := by
  have h₁ : z.1 ≤ tripleProduct z := by
    unfold tripleProduct
    exact (Nat.le_mul_of_pos_right _ hz.2.1.pos).trans (Nat.le_mul_of_pos_right _ hz.2.2.pos)
  have h₂ : z.2.1 ≤ tripleProduct z := by
    unfold tripleProduct
    exact (Nat.le_mul_of_pos_left _ hz.1.pos).trans (Nat.le_mul_of_pos_right _ hz.2.2.pos)
  have h₃ : z.2.2 ≤ tripleProduct z := by
    unfold tripleProduct
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hz.1.pos hz.2.1.pos)
  simp only [geoIndices, tripleKey, mem_product, mem_range, Nat.lt_succ_iff]
  exact ⟨geoKey_mono hρ hz.1.pos (h₁.trans hprod),
    geoKey_mono hρ hz.2.1.pos (h₂.trans hprod), geoKey_mono hρ hz.2.2.pos (h₃.trans hprod)⟩

theorem geoBox_disjoint (ρ : ℝ) (hρ : 1 < ρ) {i j : PrimeTriple} (hij : i ≠ j) :
    Disjoint (geoBox ρ i) (geoBox ρ j) := disjoint_left.mpr (by
  intro z h₁ h₂
  exact hij (((mem_geoBox hρ).mp h₁).2.2.2.symm.trans (((mem_geoBox hρ).mp h₂).2.2.2)))

theorem geoIndices_card_bound {ρ : ℝ} (hρ : 1 < ρ) {X : ℕ} (hX : 3 ≤ X) :
    ((geoIndices ρ X).card : ℝ) ≤ (2/log ρ+1)^3 * (log X)^3 := by
  have hLρ := log_pos hρ
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hL : 1 ≤ log (X:ℝ) := by
    have he := exp_one_lt_d9
    have h₃ : (3 : ℝ) ≤ X := by exact_mod_cast hX
    exact (le_log_iff_exp_le (zero_lt_one.trans hXr)).mpr (by linarith only [he,h₃])
  have hXadd : (X : ℝ)+2 ≤ (X:ℝ)^2 := by
    have h₃ : (3 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith only [mul_nonneg (show 0 ≤ (X:ℝ)+1 by positivity)
      (show 0 ≤ (X:ℝ)-2 by linarith)]
  have hlog := log_le_log (show 0 < (X:ℝ)+2 by positivity) hXadd
  rw [log_pow] at hlog
  norm_num at hlog
  have hf := (geoKey_log_bounds hρ (show 0 < X+2 by omega)).1
  have hkey : ((geoKey ρ (X+2) + 1 : ℕ) : ℝ) ≤ (2/log ρ+1)*log (X:ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    have h₁ : (geoKey ρ (X+2) : ℝ) ≤ (2/log ρ)*log (X:ℝ) := by
      have he : (2/log ρ)*log (X:ℝ)*log ρ = 2*log (X:ℝ) := by field_simp
      have hp : (geoKey ρ (X+2) : ℝ)*log ρ ≤ (2/log ρ)*log (X:ℝ)*log ρ := by
        rw [he]
        push_cast at hf
        exact hf.trans hlog
      exact le_of_mul_le_mul_right hp hLρ
    linarith only [h₁,hL]
  have hpow := pow_le_pow_left₀ (show 0 ≤ ((geoKey ρ (X+2) + 1 : ℕ) : ℝ) by positivity) hkey 3
  rw [mul_pow] at hpow
  convert hpow using 1
  simp only [geoIndices, card_product, card_range, Nat.cast_mul]
  ring

end
end TripleSwitch

end PartOuterMesh

section PartOuterCore

open Filter Finset Real ChenCore
open scoped Topology

namespace TripleSwitch

noncomputable section

def switchTriple (X p : ℕ) : Prop := p.Prime ∧ ∃ r s t : ℕ,
  r.Prime ∧ s.Prime ∧ t.Prime ∧ r < s ∧ s < t ∧ p+2 = r*s*t ∧ X^2 ≤ r^7 ∧ r*s^2 < X

def switchPrimes (X Y : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun p => Y < p ∧ switchTriple X p) (fun _ => Classical.propDecidable _)
    (range (X+1))

theorem mem_switchPrimes {X Y p : ℕ} :
    p ∈ switchPrimes X Y ↔ p ∈ range (X+1) ∧ Y < p ∧ switchTriple X p :=
  @Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _

def cutoff (X : ℕ) : ℝ := (X:ℝ)/(log X)^5

def InWindow (X Y : ℕ) (z : PrimeTriple) : Prop :=
  Y+2 < tripleProduct z ∧ tripleProduct z ≤ X+2 ∧ cutoff X < (tripleProduct z:ℝ)

def HasAngle (cell : AngleCell) (X : ℕ) (z : PrimeTriple) : Prop :=
  ∃ v : ℝ, cell.Contains (exponent X z.1) v ∧ exponent X z.2.1 = angleB (exponent X z.1) v

structure AngleCover where
  n : ℕ
  cell : Fin n → AngleCell
  covers : ∀ a v : ℝ, (2:ℝ)/7 ≤ a → a ≤ 1/3 → 0 ≤ v → v ≤ 1 →
    ∃ i : Fin n, (cell i).Contains a v

def CellSieveUpper (cell : AngleCell) (K : ℝ) : Prop :=
  ∀ (ρ η : ℝ), 1 < ρ → ρ ≤ 101/100 → 0 < η →
    ∀ᶠ X : ℕ in atTop, ∀ i : PrimeTriple, i.1 < i.2.1 → i.2.1 < i.2.2 →
      (∃ z ∈ geoBox ρ i, InWindow X 0 z ∧ HasAngle cell X z) →
      ((geoSelected ρ i).card : ℝ) ≤ (geoBox ρ i).card*((K+η)*(2*twinConst)/log X) +
        (X:ℝ)/(log X)^7

def CoreTriple (X Y : ℕ) (z : PrimeTriple) : Prop :=
  z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime ∧
    z.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧ (tripleProduct z-2).Prime ∧
    X^2 ≤ z.1^7 ∧ z.1*z.2.1^2 < X ∧ InWindow X Y z

def coreTriples (X Y : ℕ) : Finset PrimeTriple :=
  let S := range (X+3)
  @Finset.filter _ (CoreTriple X Y) (fun _ => Classical.propDecidable _) (S ×ˢ (S ×ˢ S))

theorem mem_coreTriples {X Y : ℕ} {z : PrimeTriple} :
    z ∈ coreTriples X Y ↔ z ∈ range (X+3) ×ˢ (range (X+3) ×ˢ range (X+3)) ∧ CoreTriple X Y z :=
  @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

theorem coreTriples_spec {X Y : ℕ} {z : PrimeTriple} (hz : z ∈ coreTriples X Y) :
    z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime ∧ z.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧
      (tripleProduct z-2).Prime ∧ X^2 ≤ z.1^7 ∧ z.1*z.2.1^2 < X ∧ InWindow X Y z :=
  (mem_coreTriples.mp hz).2

theorem coreTriples_cover (mesh : AngleCover) {X Y : ℕ} (hX : 1 < X) {z : PrimeTriple}
    (hz : z ∈ coreTriples X Y) : ∃ i : Fin mesh.n, HasAngle (mesh.cell i) X z := by
  obtain ⟨hr,_,_,hrs,_,_,hlo,hhi,_⟩ := coreTriples_spec hz
  obtain ⟨ha,ha',v,hv,he⟩ := angle_of_switch hX hr.pos hrs hlo hhi
  obtain ⟨i,hi⟩ := mesh.covers _ _ ha ha'.le hv.1 hv.2
  exact ⟨i,v,hi,he⟩

theorem coreTriples_exponents {X Y : ℕ} (hX : 1 < X) {z : PrimeTriple}
    (hz : z ∈ coreTriples X Y) : (2:ℝ)/7 ≤ exponent X z.1 ∧
      (2:ℝ)/7 ≤ exponent X z.2.1 ∧ (2:ℝ)/7 ≤ exponent X z.2.2 := by
  obtain ⟨hr,hs,_,hrs,hst,_,hlo,hhi,_⟩ := coreTriples_spec hz
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have ha := (angle_of_switch hX hr.pos hrs hlo hhi).1
  have h₁ := log_le_log (Nat.cast_pos.mpr hr.pos) (Nat.cast_le.mpr hrs.le)
  have h₂ := log_le_log (Nat.cast_pos.mpr hs.pos) (Nat.cast_le.mpr hst.le)
  have hb : (2:ℝ)/7 ≤ exponent X z.2.1 := ha.trans (div_le_div_of_nonneg_right h₁ hL.le)
  exact ⟨ha,hb,hb.trans (div_le_div_of_nonneg_right h₂ hL.le)⟩

theorem twinConst_nat : ChenCore.twinConst =
    ∏' q : ℕ, if q.Prime ∧ 2 < q then 1-1/((q:ℝ)-1)^2 else 1 := by
  let f := fun q : ℕ => if q.Prime ∧ 2 < q then 1-1/((q:ℝ)-1)^2 else 1
  calc
    ChenCore.twinConst = ∏' p : Nat.Primes, f p := by
      apply tprod_congr
      intro p
      simp only [f, p.prop, true_and]
    _ = ∏' q : ℕ, f q := by
      apply tprod_subtype_eq_of_mulSupport_subset (s := {p : ℕ | p.Prime})
      intro q hq
      by_contra hq'
      have hf : f q = 1 := ite_eq_right (fun h => hq' h.1)
      exact hq hf

theorem switch_count_split {X Y : ℕ} (hX : 1 < X) :
    ((switchPrimes X Y).card : ℝ) ≤ cutoff X + (coreTriples X Y).card := by
  classical
  let P := switchPrimes X Y
  let tiny := P.filter (fun p : ℕ => (p:ℝ)+2 ≤ cutoff X)
  let big := P.filter (fun p : ℕ => cutoff X < (p:ℝ)+2)
  have hU : P = tiny ∪ big := by
    ext p
    simp only [tiny,big,mem_union,mem_filter]
    exact ⟨fun hp => (le_or_gt ((p:ℝ)+2) (cutoff X)).imp (fun h => ⟨hp,h⟩) (fun h => ⟨hp,h⟩),
      fun h => h.elim And.left And.left⟩
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have htiny : (tiny.card : ℝ) ≤ cutoff X := by
    have hcut : 0 ≤ cutoff X := by unfold cutoff; positivity
    have hsub : tiny ⊆ Ioc 0 ⌊cutoff X⌋₊ := by
      intro p hp
      obtain ⟨hp',hp''⟩ := mem_filter.mp hp
      obtain ⟨_,_,hprime,_⟩ := mem_switchPrimes.mp hp'
      exact mem_Ioc.mpr ⟨hprime.pos,(Nat.le_floor_iff hcut).mpr (by linarith only [hp''])⟩
    have hcard : (tiny.card:ℝ) ≤ (Ioc 0 ⌊cutoff X⌋₊).card := Nat.cast_le.mpr (card_le_card hsub)
    rw [Nat.card_Ioc, Nat.sub_zero] at hcard
    exact hcard.trans (Nat.floor_le hcut)
  have hbig : big.card ≤ (coreTriples X Y).card := by
    suffices hs : big ⊆ (coreTriples X Y).image (fun z => tripleProduct z-2) from
      (card_le_card hs).trans card_image_le
    intro p hp
    obtain ⟨hp',hp''⟩ := mem_filter.mp hp
    obtain ⟨hpX,hY,hprime,r,s,t,hr,hs,ht,hrs,hst,he,hlo,hhi⟩ := mem_switchPrimes.mp hp'
    have hXp : p ≤ X := by have := mem_range.mp hpX; omega
    have hprod : r*s*t ≤ X+2 := he ▸ Nat.add_le_add_right hXp 2
    have h₁ : r ≤ r*s*t :=
      (Nat.le_mul_of_pos_right r hs.pos).trans (Nat.le_mul_of_pos_right _ ht.pos)
    have h₂ : s ≤ r*s*t :=
      (Nat.le_mul_of_pos_left s hr.pos).trans (Nat.le_mul_of_pos_right _ ht.pos)
    have h₃ : t ≤ r*s*t := Nat.le_mul_of_pos_left _ (Nat.mul_pos hr.pos hs.pos)
    have hst' : (r*s*t-2).Prime := by rw [← he, Nat.add_sub_cancel]; exact hprime
    refine mem_image.mpr ⟨(r,s,t),mem_coreTriples.mpr ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · simp only [mem_product, mem_range]
      change r < X+3 ∧ s < X+3 ∧ t < X+3
      omega
    · exact hr
    · exact hs
    · exact ht
    · exact hrs
    · exact hst
    · exact hst'
    · exact hlo
    · exact hhi
    · change Y+2 < r*s*t ∧ r*s*t ≤ X+2 ∧ cutoff X < (↑(r*s*t) : ℝ)
      refine ⟨he ▸ Nat.add_lt_add_right hY 2,hprod,?_⟩
      rw [← he, Nat.cast_add]
      exact hp''
    · change r*s*t-2 = p
      rw [← he, Nat.add_sub_cancel]
  have hcard : (P.card : ℝ) ≤ (tiny.card : ℝ)+(big.card : ℝ) := by
    exact_mod_cast (show P.card ≤ tiny.card+big.card from hU ▸ card_union_le tiny big)
  exact hcard.trans (add_le_add htiny (Nat.cast_le.mpr hbig))

end
end TripleSwitch

end PartOuterCore

section PartOuterSupport

open Filter Finset Real
open scoped Topology

namespace TripleSwitch

noncomputable section

def windowLower (ρ : ℝ) (Y : ℕ) : ℝ := ((Y:ℝ)+2)/ρ^3

def windowUpper (ρ : ℝ) (X : ℕ) : ℝ := ρ^3*((X:ℝ)+2)

theorem geoBox_window {ρ : ℝ} (hρ : 1 < ρ) {X Y : ℕ} {i w z : PrimeTriple}
    (hw : w ∈ geoBox ρ i) (hwin : InWindow X Y w) (hz : z ∈ geoBox ρ i) :
    windowLower ρ Y < (tripleProduct z:ℝ) ∧ (tripleProduct z:ℝ) ≤ windowUpper ρ X ∧
      cutoff X/ρ^3 ≤ (tripleProduct z:ℝ) := by
  obtain ⟨hr,hs,ht,hi⟩ := (mem_geoBox hρ).mp hw
  obtain ⟨hr',hs',ht',hi'⟩ := (mem_geoBox hρ).mp hz
  have h := geo_product_close hρ ⟨hr,hs,ht⟩ ⟨hr',hs',ht'⟩ (hi.trans hi'.symm)
  obtain ⟨hY,hX,hcut⟩ := hwin
  have hρ₀ := zero_lt_one.trans hρ
  have hρ₀' : 0 < ρ^3 := by positivity
  exact ⟨(div_lt_iff₀ hρ₀').mpr (by
      rw [mul_comm (tripleProduct z:ℝ)]
      exact (show (Y:ℝ)+2 < (tripleProduct w:ℝ) by exact_mod_cast hY).trans h.1),
    h.2.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hX) hρ₀'.le),
    (div_le_iff₀ hρ₀').mpr (by rw [mul_comm (tripleProduct z:ℝ)]; exact (hcut.trans h.1).le)⟩

theorem cutoff_log_uniform {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, cutoff X/ρ^3 ≤ y → y ≤ windowUpper ρ X →
      0 < y ∧ |log y/log X - 1| ≤ d := by
  have hlow := Asymptotics.isLittleO_iff.mp isLittleO_log_id_atTop (show 0 < d/10 by positivity)
  have hρ₀ := zero_lt_one.trans hρ
  have hlρ := log_pos hρ
  filter_upwards [eventually_ge_atTop (2:ℕ), log_nat_tendsto.eventually hlow,
    log_nat_tendsto.eventually (eventually_ge_atTop ((3*log ρ+log 2)/(d/2)))] with X hX hlog hh
  intro y hylo hyhi
  have hXr : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : (0:ℝ) < X := by linarith
  have hL : 0 < log (X:ℝ) := log_pos (by linarith)
  have hcut : 0 < cutoff X := by unfold cutoff; positivity
  have hy := (div_pos hcut (pow_pos hρ₀ 3)).trans_le hylo
  refine ⟨hy,abs_le.mpr ⟨?_,?_⟩⟩
  · have hl := log_le_log (div_pos hcut (pow_pos hρ₀ 3)) hylo
    have hlc : log (cutoff X/ρ^3) = log X - 5*log (log X)-3*log ρ := by
      unfold cutoff
      rw [log_div (by positivity : (X:ℝ)/(log X)^5 ≠ 0) (pow_ne_zero _ hρ₀.ne'),
        log_div hX₀.ne' (pow_ne_zero _ hL.ne'), log_pow, log_pow]
      norm_num
    rw [hlc] at hl
    have hk : log (log X) ≤ d/10 * log (X:ℝ) := by
      change ‖log (log X)‖ ≤ d/10 * ‖log (X:ℝ)‖ at hlog
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL.le] at hlog
      exact (le_abs_self _).trans hlog
    have hconst := (div_le_iff₀ (show 0 < d/2 by positivity)).mp hh
    have hlog2 := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have h : (1-d)*log (X:ℝ) ≤ log y := by nlinarith only [hl,hk,hconst,hlog2]
    have h' := (le_div_iff₀ hL).mpr h
    linarith only [h']
  · have hl := log_le_log hy hyhi
    unfold windowUpper at hl
    rw [log_mul (pow_ne_zero _ hρ₀.ne') (by positivity),log_pow] at hl
    have h₂ := log_le_log (show 0 < (X:ℝ)+2 by positivity)
      (show (X:ℝ)+2 ≤ 2*X by linarith only [hXr])
    rw [log_mul two_ne_zero hX₀.ne'] at h₂
    have hconst := (div_le_iff₀ (show 0 < d/2 by positivity)).mp hh
    have h : log y ≤ (1+d)*log (X:ℝ) := by
      norm_num at hl
      nlinarith only [hl,h₂,hconst,mul_nonneg hd.le hL.le]
    have h' := (div_le_iff₀ hL).mpr h
    linarith only [h']

private theorem log_mesh_small {ρ d : ℝ} (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, 1 < X ∧ log ρ/log (X:ℝ) ≤ d := by
  filter_upwards [eventually_gt_atTop (1:ℕ),
    log_nat_tendsto.eventually (eventually_ge_atTop (log ρ/d))] with X hX hlog
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  exact ⟨hX,(div_le_iff₀ hL).mpr (by
    have h := (div_le_iff₀ hd).mp hlog
    nlinarith only [h])⟩

theorem geoBox_mass_subset {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ (Y : ℕ) (cell : AngleCell) (i w : PrimeTriple),
      w ∈ geoBox ρ i → InWindow X Y w → HasAngle cell X w →
        geoBox ρ i ⊆ cell.massTriples d X (windowLower ρ Y) (windowUpper ρ X) := by
  filter_upwards [log_mesh_small (ρ := ρ) hd] with X hX
  intro Y cell i w hw hwin hang z hz
  obtain ⟨r,s,t,hi⟩ := (mem_geoBox hρ).mp hw
  obtain ⟨r',s',t',hi'⟩ := (mem_geoBox hρ).mp hz
  have hEq := hi'.trans hi.symm
  obtain ⟨hEq₁,hEq₂,_⟩ := by simpa only [tripleKey, Prod.mk.injEq] using hEq
  obtain ⟨v,hcell,hb⟩ := hang
  have h₁ := (exponent_geo_close hρ hX.1 r'.pos r.pos hEq₁).trans hX.2
  have h₂ := (exponent_geo_close hρ hX.1 s'.pos s.pos hEq₂).trans hX.2
  rw [hb] at h₂
  have hPad := AngleCell.mem_padded_of_close hcell h₁ h₂
  obtain ⟨hY,hU,_⟩ := geoBox_window hρ hw hwin hz
  exact (AngleCell.mem_massTriples hX.1).mpr ⟨r',s',t',hPad,hY,hU⟩

theorem geoCellExponentBounds {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ (Y : ℕ) (cell : AngleCell) (i w z : PrimeTriple),
      w ∈ geoBox ρ i → InWindow X Y w → HasAngle cell X w → z ∈ geoBox ρ i →
        cell.aLo-d ≤ exponent X z.1 ∧ exponent X z.1 ≤ cell.aHi+d ∧
        cell.bLo-d ≤ exponent X z.2.1 ∧ exponent X z.2.1 ≤ cell.bHi+d ∧
        cell.cLo-d ≤ exponent X z.2.2 ∧ exponent X z.2.2 ≤ cell.cHi+d := by
  have hd' : 0 < d/4 := by positivity
  filter_upwards [log_mesh_small (ρ := ρ) hd', cutoff_log_uniform hρ hd'] with X hX hprod
  intro Y cell i w z hw hwin hang hz
  obtain ⟨r,s,t,hi⟩ := (mem_geoBox hρ).mp hw
  obtain ⟨r',s',t',hi'⟩ := (mem_geoBox hρ).mp hz
  have hEq := hi'.trans hi.symm
  obtain ⟨hEq₁,hEq₂,_⟩ := by simpa only [tripleKey, Prod.mk.injEq] using hEq
  obtain ⟨v,hcell,hb⟩ := hang
  have h₁ := abs_le.mp ((exponent_geo_close hρ hX.1 r'.pos r.pos hEq₁).trans hX.2)
  have h₂ := abs_le.mp ((exponent_geo_close hρ hX.1 s'.pos s.pos hEq₂).trans hX.2)
  obtain ⟨_,hU,hL⟩ := geoBox_window hρ hw hwin hz
  have h₃ := abs_le.mp (hprod _ hL hU).2
  change -(d/4) ≤ exponent X (tripleProduct z)-1 ∧
    exponent X (tripleProduct z)-1 ≤ d/4 at h₃
  rw [exponent_product r'.pos s'.pos t'.pos] at h₃
  have hB := AngleCell.b_bounds hcell
  have hC := AngleCell.c_bounds hcell
  unfold angleC at hC
  rw [← hb] at hB hC
  have hA := hcell.1
  exact ⟨by linarith only [hA.1,h₁.1,hd],by linarith only [hA.2,h₁.2,hd],
    by linarith only [hB.1,h₂.1,hd],by linarith only [hB.2,h₂.2,hd],
    by linarith only [hC.1,h₁.2,h₂.2,h₃.1,hd],
    by linarith only [hC.2,h₁.1,h₂.1,h₃.2,hd]⟩

end
end TripleSwitch

end PartOuterSupport

section PartOuterDiagonal

open Filter Finset Real
open scoped Topology

namespace TripleSwitch

noncomputable section

private def closePrimes (ρ : ℝ) (r : ℕ) : Finset ℕ := primesBetween r (ρ*r)

private def diagFibre (X r s : ℕ) : Finset ℕ :=
  (primesUpTo (((X:ℝ)+2)/((r:ℝ)*s))).filter (fun t => (2:ℝ)/7 ≤ exponent X t)

private def diagTriples (ρ : ℝ) (X : ℕ) : Finset PrimeTriple :=
  ((primeBand X (2/7) 2).sigma fun r => (closePrimes ρ r).sigma fun s =>
    diagFibre X r s).map tripleEmbedding

private theorem mem_diagTriples {ρ : ℝ} {X : ℕ} (hX : 1 < X) {z : PrimeTriple}
    (hz : z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime)
    (hz₁ : (2:ℝ)/7 ≤ exponent X z.1) (hz₂ : (2:ℝ)/7 ≤ exponent X z.2.2)
    (hrs : z.1 < z.2.1) (hclose : (z.2.1:ℝ) ≤ ρ*z.1) (hprod : tripleProduct z ≤ X+2) :
    z ∈ diagTriples ρ X := by
  rcases z with ⟨r,s,t⟩
  obtain ⟨hr,hs,ht⟩ := hz
  unfold diagTriples
  rw [Finset.mem_map]
  refine ⟨⟨r,s,t⟩,?_,rfl⟩
  simp only [mem_sigma, mem_primeBand hX, closePrimes, mem_primesBetween, diagFibre,
    mem_filter, mem_primesUpTo]
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have hXr : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hX₀ := (by norm_num : (0:ℝ) < 2).trans_le hXr
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hs.pos
  have hx : (X:ℝ)+2 ≤ (X:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (X:ℝ)+1 by positivity)
      (show 0 ≤ (X:ℝ)-2 by linarith)]
  have he₁ : r ≤ X+2 :=
    ((Nat.le_mul_of_pos_right r hs.pos).trans (Nat.le_mul_of_pos_right _ ht.pos)).trans hprod
  have he : exponent X r ≤ 2 := by
    have h := log_le_log hr₀ ((show (r:ℝ) ≤ (X:ℝ)+2 by exact_mod_cast he₁).trans hx)
    rw [log_pow] at h
    norm_num at h
    exact (div_le_iff₀ hL).mpr h
  have htbound : (t:ℝ) ≤ ((X:ℝ)+2)/((r:ℝ)*s) := by
    apply (le_div_iff₀ (mul_pos hr₀ hs₀)).mpr
    rw [mul_comm]
    exact_mod_cast hprod
  exact ⟨⟨hr,hz₁,he⟩,⟨hs,by exact_mod_cast hrs,hclose⟩,⟨ht,htbound⟩,hz₂⟩

private theorem diag_fibre_bound :
    ∀ᶠ X : ℕ in atTop, ∀ r s : ℕ, r.Prime → s.Prime →
      ((diagFibre X r s).card : ℝ) ≤ 14*(X:ℝ)/((r:ℝ)*s*log X) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (pnt_absolute (show (0:ℝ) < 1 by norm_num))
  have hlarge : Tendsto (fun X : ℕ => exp ((2:ℝ)/7 * log (X:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp (log_nat_tendsto.const_mul_atTop (by norm_num))
  filter_upwards [hlarge.eventually (eventually_ge_atTop T),
    eventually_gt_atTop (1:ℕ)] with X hbig hX
  intro r s hr hs
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hs.pos
  let y := ((X:ℝ)+2)/((r:ℝ)*s)
  by_cases he : (diagFibre X r s).Nonempty
  · obtain ⟨t,ht⟩ := he
    obtain ⟨⟨hp,hty⟩,htlog⟩ := by
      simpa only [diagFibre, mem_filter, mem_primesUpTo, y] using ht
    have ht₀ : (0:ℝ) < t := Nat.cast_pos.mpr (Nat.Prime.pos hp)
    have htl : (2:ℝ)/7 * log X ≤ log (t:ℝ) := (le_div_iff₀ hL).mp htlog
    have hly := htl.trans (log_le_log ht₀ hty)
    have hy := ht₀.trans_le hty
    have h := (abs_le.mp (hT y (hbig.trans ((le_log_iff_exp_le hy).mp hly)))).2
    have hcard : ((diagFibre X r s).card : ℝ) ≤ (primesUpTo y).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have hcomp := mul_le_mul hcard hly (by positivity : 0 ≤ (2:ℝ)/7*log X) (by positivity)
    have h' : ((diagFibre X r s).card : ℝ)*((2:ℝ)/7*log X) ≤ 2*y := by linarith only [h,hcomp]
    have h' := (le_div_iff₀ (mul_pos hr₀ hs₀)).mp (show
      ((diagFibre X r s).card : ℝ)*((2:ℝ)/7*log X) ≤ (2*((X:ℝ)+2))/((r:ℝ)*s) from by
        rw [mul_div_assoc]
        exact h')
    have hXr : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
    apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)*s*log X)).mpr
    linarith only [h',hXr]
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    positivity

private theorem diag_near_bound {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ r ∈ primeBand X (2/7) 2,
      (∑ s ∈ closePrimes ρ r, (s:ℝ)⁻¹) ≤ (7/2)*((ρ-1)+d*ρ)/log X := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (prime_interval_uniform hd)
  have hlarge : Tendsto (fun X : ℕ => exp ((2:ℝ)/7 * log (X:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp (log_nat_tendsto.const_mul_atTop (by norm_num))
  filter_upwards [hlarge.eventually (eventually_ge_atTop T),
    eventually_gt_atTop (1:ℕ)] with X hbig hX
  intro r hr
  obtain ⟨hp,hl,_⟩ := (mem_primeBand hX).mp hr
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hp.pos
  have hρ₀ := zero_lt_one.trans hρ
  have hrle : (r:ℝ) ≤ ρ*r := le_mul_of_one_le_left hr₀.le hρ.le
  have hlog := ((le_div_iff₀ hL).mp hl).trans (log_le_log hr₀ hrle)
  have hT' := hbig.trans ((le_log_iff_exp_le (mul_pos hρ₀ hr₀)).mp hlog)
  have hpc := (abs_le.mp (hT (ρ*r) hT' r hr₀.le hrle)).2
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ((closePrimes ρ r).card:ℝ) by positivity)
  have hc : ((closePrimes ρ r).card:ℝ) * ((2:ℝ)/7 * log X) ≤ ((ρ-1)+d*ρ)*r := by
    unfold closePrimes primesBetween at hmul ⊢
    nlinarith only [hmul,hpc]
  calc
    (∑ s ∈ closePrimes ρ r, (s:ℝ)⁻¹) ≤ ∑ _s ∈ closePrimes ρ r, (r:ℝ)⁻¹ := by
      refine sum_le_sum (fun s hs => ?_)
      obtain ⟨_,hs',_⟩ := mem_primesBetween.mp hs
      exact inv_anti₀ hr₀ hs'.le
    _ = ((closePrimes ρ r).card:ℝ) * (r:ℝ)⁻¹ := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hr₀).mpr
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hL).mpr
      nlinarith only [hc]

theorem near_pair_count {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset PrimeTriple,
      (∀ z ∈ S, (z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime) ∧
        (2:ℝ)/7 ≤ exponent X z.1 ∧ (2:ℝ)/7 ≤ exponent X z.2.2 ∧
        z.1 < z.2.1 ∧ (z.2.1:ℝ) ≤ ρ*z.1 ∧ tripleProduct z ≤ X+2) →
      (S.card : ℝ) ≤ 637*((ρ-1)+d*ρ)*(X:ℝ)/(log X)^2 := by
  filter_upwards [diag_fibre_bound, diag_near_bound hρ hd, eventually_gt_atTop (1:ℕ),
    log_nat_tendsto.eventually (prime_harmonic_log_band (show (0:ℝ) < 2/7 by norm_num)
      (show (0:ℝ) < 1 by norm_num))] with X hFib hNear hX hHarm
  let A := primeBand X (2/7) 2
  let c := (7/2)*((ρ-1)+d*ρ)/log X
  let k := 14*(X:ℝ)/log X
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have hρ₀ := zero_lt_one.trans hρ
  have hK : 0 ≤ k := by unfold k; positivity
  have hC : 0 ≤ c := by
    unfold c
    have h := sub_nonneg.mpr hρ.le
    positivity
  have h₁ : (∑ r ∈ A, (r:ℝ)⁻¹) ≤ 13 := by
    have h' := hHarm (2/7) 2 le_rfl (by norm_num) A (fun r hr => ?_)
    · norm_num at h'
      exact h'
    · obtain ⟨hp,hl,hu⟩ := (mem_primeBand hX).mp hr
      exact ⟨hp,(le_div_iff₀ hL).mp hl,(div_le_iff₀ hL).mp hu⟩
  intro S hS
  have hsub : S ⊆ diagTriples ρ X := fun z hz => by
    obtain ⟨hp,hr,ht,hrs,hclose,hprod⟩ := hS z hz
    exact mem_diagTriples hX hp hr ht hrs hclose hprod
  calc
    (S.card : ℝ) ≤ (diagTriples ρ X).card := Nat.cast_le.mpr (card_le_card hsub)
    _ = ∑ r ∈ A, ∑ s ∈ closePrimes ρ r, ((diagFibre X r s).card:ℝ) := by
      simp only [diagTriples, card_map, card_sigma, Nat.cast_sum, A]
    _ ≤ ∑ r ∈ A, ∑ s ∈ closePrimes ρ r, (r:ℝ)⁻¹*((s:ℝ)⁻¹*k) := by
      refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
      have h := hFib r s ((mem_primeBand hX).mp hr).1 (mem_primesBetween.mp hs).1
      refine h.trans_eq ?_
      unfold k
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = ∑ r ∈ A, (r:ℝ)⁻¹*((∑ s ∈ closePrimes ρ r, (s:ℝ)⁻¹)*k) := by
      simp only [sum_mul, mul_sum]
    _ ≤ ∑ r ∈ A, (r:ℝ)⁻¹*(c*k) := sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hNear r hr) hK) (by positivity)
    _ = (∑ r ∈ A, (r:ℝ)⁻¹)*(c*k) := by rw [sum_mul]
    _ ≤ 13*(c*k) := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hC hK)
    _ = _ := by unfold c k; simp only [div_eq_mul_inv, pow_two, mul_inv_rev]; ring

end
end TripleSwitch

end PartOuterDiagonal

section PartOuterAccounting

open Filter Finset Real
open scoped Topology

namespace TripleSwitch

noncomputable section

def activeKeys (ρ : ℝ) (X Y : ℕ) : Finset PrimeTriple :=
  @Finset.filter _ (fun i => i.1 < i.2.1 ∧ i.2.1 < i.2.2 ∧
    ∃ z ∈ coreTriples X Y, tripleKey ρ z = i) (fun _ => Classical.propDecidable _)
    (geoIndices ρ X)

theorem mem_activeKeys {ρ : ℝ} {X Y : ℕ} {i : PrimeTriple} :
    i ∈ activeKeys ρ X Y ↔ i ∈ geoIndices ρ X ∧ i.1 < i.2.1 ∧ i.2.1 < i.2.2 ∧
      ∃ z ∈ coreTriples X Y, tripleKey ρ z = i :=
  @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

def angleOwner (mesh : AngleCover) (ρ : ℝ) (X Y : ℕ) (i : PrimeTriple) : Fin mesh.n :=
  @dite _ (∃ j : Fin mesh.n, ∃ z ∈ coreTriples X Y,
    tripleKey ρ z = i ∧ HasAngle (mesh.cell j) X z) (Classical.propDecidable _)
    (fun h => h.choose)
    (fun _ => (mesh.covers (2/7) 0 le_rfl (by norm_num) le_rfl zero_le_one).choose)

theorem angleOwner_spec (mesh : AngleCover) {ρ : ℝ} {X Y : ℕ} (hX : 1 < X)
    {i : PrimeTriple} (hi : i ∈ activeKeys ρ X Y) :
    ∃ z ∈ coreTriples X Y, tripleKey ρ z = i ∧ HasAngle (mesh.cell (angleOwner mesh ρ X Y i)) X z := by
  obtain ⟨_,_,_,z,hz,he⟩ := mem_activeKeys.mp hi
  obtain ⟨j,hj⟩ := coreTriples_cover mesh hX hz
  have h : ∃ j : Fin mesh.n, ∃ z ∈ coreTriples X Y,
      tripleKey ρ z = i ∧ HasAngle (mesh.cell j) X z := ⟨j,z,hz,he,hj⟩
  unfold angleOwner
  rw [dite_eq_left h]
  exact h.choose_spec

theorem activeKeys_card_bound {ρ : ℝ} (hρ : 1 < ρ) {X Y : ℕ} (hX : 3 ≤ X) :
    ((activeKeys ρ X Y).card : ℝ) ≤ (2/log ρ+1)^3 * (log X)^3 :=
  (Nat.cast_le.mpr (card_le_card (fun _ hp => (mem_activeKeys.mp hp).1))).trans
    (geoIndices_card_bound hρ hX)

theorem raw_weighted (mesh : AngleCover) (w : Fin mesh.n → ℝ) (hw : ∀ j, 0 ≤ w j)
    {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d)
    (hcell : ∀ j : Fin mesh.n,
      0 < (mesh.cell j).aLower d ∧ 0 < (mesh.cell j).bMin d ∧ 0 < (mesh.cell j).cMin d) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Y ≤ X →
      (∑ i ∈ activeKeys ρ X Y, w (angleOwner mesh ρ X Y i)*((geoBox ρ i).card:ℝ)) ≤
        ((windowUpper ρ X-windowLower ρ Y+d*windowUpper ρ X)/log (X:ℝ))*
          ∑ j : Fin mesh.n, w j * (mesh.cell j).paddedMass d := by
  have h := eventually_all.mpr (fun j : Fin mesh.n =>
    (mesh.cell j).massTriples_upper hd (hcell j).1 (hcell j).2.1 (hcell j).2.2)
  filter_upwards [h, geoBox_mass_subset hρ hd, eventually_gt_atTop (1:ℕ)] with X hMass hSub hX
  intro Y hYX
  let A := windowLower ρ Y
  let B := windowUpper ρ X
  let keys := activeKeys ρ X Y
  let owner := angleOwner mesh ρ X Y
  have hρ₀ := zero_lt_one.trans hρ
  have hp : 1 ≤ ρ^3 := one_le_pow₀ hρ.le
  have hAB : 0 ≤ A ∧ A ≤ B ∧ (X:ℝ) ≤ B := by
    have hYX' : (Y:ℝ) ≤ X := by exact_mod_cast hYX
    have hXA : (X:ℝ)+2 ≤ B := le_mul_of_one_le_left (by positivity) hp
    have hYA : A ≤ (Y:ℝ)+2 := div_le_self (by positivity) hp
    have hYY : (Y:ℝ)+2 ≤ (X:ℝ)+2 := by linarith only [hYX']
    exact ⟨by unfold A windowLower; positivity, hYA.trans (hYY.trans hXA),
      (by linarith : (X:ℝ) ≤ (X:ℝ)+2).trans hXA⟩
  have cell_card (j : Fin mesh.n) :
      (∑ i ∈ keys.filter (fun i => owner i = j), ((geoBox ρ i).card:ℝ)) ≤
        ((B-A+d*B)/log (X:ℝ))*(mesh.cell j).paddedMass d := by
    let T := keys.filter (fun i => owner i = j)
    have hD : (T : Set PrimeTriple).PairwiseDisjoint (geoBox ρ) := by
      intro i _ i' _ hne
      exact geoBox_disjoint ρ hρ hne
    have he : (T.biUnion (geoBox ρ)).card ≤ ((mesh.cell j).massTriples d X A B).card := by
      apply card_le_card
      intro z hz
      obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
      obtain ⟨hi',he⟩ := mem_filter.mp hi
      obtain ⟨p,hp,hKey,hAngle⟩ := angleOwner_spec mesh hX hi'
      change angleOwner mesh ρ X Y i = j at he
      rw [he] at hAngle
      obtain ⟨hr,hs,ht,_,_,_,_,_,hWin⟩ := coreTriples_spec hp
      exact hSub Y (mesh.cell j) i p ((mem_geoBox hρ).mpr ⟨hr,hs,ht,hKey⟩) hWin hAngle hzi
    calc
      _ = ((T.biUnion (geoBox ρ)).card:ℝ) := by rw [card_biUnion hD, Nat.cast_sum]
      _ ≤ ((mesh.cell j).massTriples d X A B).card := Nat.cast_le.mpr he
      _ ≤ _ := hMass j A B hAB.1 hAB.2.1 hAB.2.2
  calc
    _ = ∑ j : Fin mesh.n, w j * (∑ i ∈ keys.filter (fun i => owner i = j), ((geoBox ρ i).card:ℝ)) := by
      rw [← Finset.sum_fiberwise keys owner]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have he : angleOwner mesh ρ X Y i = j := (mem_filter.mp hi).2
      rw [he]
    _ ≤ ∑ j : Fin mesh.n, w j * (((B-A+d*B)/log (X:ℝ))*(mesh.cell j).paddedMass d) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cell_card j) (hw j)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro _ _
      ring

private def rotateTriple : PrimeTriple ↪ PrimeTriple where
  toFun z := (z.2.1,z.2.2,z.1)
  inj' := by
    rintro ⟨r,s,t⟩ ⟨r',s',t'⟩ h
    change (s,t,r) = (s',t',r') at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl

private theorem near_count_second {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ,
      (((coreTriples X Y).filter (fun z => geoKey ρ z.2.1 = geoKey ρ z.2.2)).card : ℝ) ≤
        637*((ρ-1)+d*ρ)*(X:ℝ)/(log X)^2 := by
  filter_upwards [near_pair_count hρ hd, eventually_gt_atTop (1:ℕ)] with X hN hX
  intro Y
  let S := (coreTriples X Y).filter (fun z => geoKey ρ z.2.1 = geoKey ρ z.2.2)
  rw [← card_map rotateTriple (s := S)]
  apply hN (S.map rotateTriple)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨hr,hs,ht,_,hst,_,_,_,hWin⟩ := coreTriples_spec h₁
  obtain ⟨her,hes,_⟩ := coreTriples_exponents hX h₁
  have hclose := (geo_close hρ hs.pos ht.pos h₂).2.le
  refine ⟨⟨hs,ht,hr⟩,hes,her,hst,hclose,?_⟩
  exact (show tripleProduct (rotateTriple p) = tripleProduct p by
    change p.2.1*p.2.2*p.1 = p.1*p.2.1*p.2.2
    ring).trans_le hWin.2.1

private theorem near_count_first {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ,
      (((coreTriples X Y).filter (fun z => geoKey ρ z.1 = geoKey ρ z.2.1)).card : ℝ) ≤
        637*((ρ-1)+d*ρ)*(X:ℝ)/(log X)^2 := by
  filter_upwards [near_pair_count hρ hd, eventually_gt_atTop (1:ℕ)] with X hN hX
  intro Y
  apply hN
  intro z hz
  obtain ⟨hz',he⟩ := mem_filter.mp hz
  obtain ⟨hr,hs,ht,hrs,_,_,_,_,hWin⟩ := coreTriples_spec hz'
  obtain ⟨her,_,het⟩ := coreTriples_exponents hX hz'
  exact ⟨⟨hr,hs,ht⟩,her,het,hrs,(geo_close hρ hr.pos hs.pos he).2.le,hWin.2.1⟩

theorem core_count_boxes {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, ((coreTriples X Y).card : ℝ) ≤
      (∑ i ∈ activeKeys ρ X Y, ((geoSelected ρ i).card:ℝ)) +
        1274*((ρ-1)+d*ρ)*(X:ℝ)/(log X)^2 := by
  filter_upwards [near_count_first hρ hd, near_count_second hρ hd] with X hN₁ hN₂
  intro Y
  let D₁ := (coreTriples X Y).filter (fun z => geoKey ρ z.1 = geoKey ρ z.2.1)
  let D₂ := (coreTriples X Y).filter (fun z => geoKey ρ z.2.1 = geoKey ρ z.2.2)
  let boxes := (activeKeys ρ X Y).biUnion (geoSelected ρ)
  have hsub : coreTriples X Y ⊆ (boxes ∪ D₁) ∪ D₂ := by
    intro z hz
    obtain ⟨hr,hs,ht,hrs,hst,hPrime,_,_,hWin⟩ := coreTriples_spec hz
    have h₁ := geoKey_mono hρ hr.pos hrs.le
    have h₂ := geoKey_mono hρ hs.pos hst.le
    rcases lt_or_eq_of_le h₁ with h₁ | he
    · rcases lt_or_eq_of_le h₂ with h₂ | he
      · have hk := tripleKey_mem_geoIndices hρ ⟨hr,hs,ht⟩ hWin.2.1
        have hi := mem_activeKeys.mpr ⟨hk,h₁,h₂,z,hz,rfl⟩
        have hb := (mem_geoBox hρ).mpr ⟨hr,hs,ht,rfl⟩
        have hx : z ∈ boxes := mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨hb,hPrime⟩⟩
        exact mem_union_left _ (mem_union_left _ hx)
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,he⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,he⟩))
  have hcard : (coreTriples X Y).card ≤ boxes.card + D₁.card+D₂.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have H : (boxes.card : ℝ) ≤ ∑ i ∈ activeKeys ρ X Y, ((geoSelected ρ i).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s := activeKeys ρ X Y) (t := geoSelected ρ))
  have hcard' : ((coreTriples X Y).card : ℝ) ≤ (boxes.card:ℝ) + D₁.card+D₂.card := by
    exact_mod_cast hcard
  have HD₁ : (D₁.card:ℝ) ≤ 637*((ρ-1)+d*ρ)*(X:ℝ)/(log X)^2 := hN₁ Y
  have HD₂ : (D₂.card:ℝ) ≤ 637*((ρ-1)+d*ρ)*(X:ℝ)/(log X)^2 := hN₂ Y
  refine (hcard'.trans (add_le_add (add_le_add H HD₁) HD₂)).trans_eq ?_
  ring

end
end TripleSwitch

end PartOuterAccounting

section PartOuterScale

open Filter Finset Real ChenCore
open scoped Topology

namespace TripleSwitch

noncomputable section

def anglePrice (mesh refined : AngleCover) (K : ℝ) (surcharge : Fin mesh.n → ℝ) (d : ℝ) : ℝ :=
  (K+d)*(∑ j : Fin refined.n, (refined.cell j).paddedMass d) +
    ∑ j : Fin mesh.n, surcharge j*(mesh.cell j).paddedMass d

theorem anglePrice_zero (mesh refined : AngleCover) (K : ℝ) (surcharge : Fin mesh.n → ℝ) :
    anglePrice mesh refined K surcharge 0 = K*(∑ j : Fin refined.n, (refined.cell j).mass) +
      ∑ j : Fin mesh.n, surcharge j*(mesh.cell j).mass := by
  simp only [anglePrice, add_zero, AngleCell.paddedMass_zero]

theorem anglePrice_continuous (mesh refined : AngleCover) (K : ℝ) (surcharge : Fin mesh.n → ℝ) :
    ContinuousAt (anglePrice mesh refined K surcharge) 0 := by
  have h₀ : ContinuousAt (fun d : ℝ => ∑ j : Fin refined.n, (refined.cell j).paddedMass d) 0 :=
    tendsto_finsetSum univ fun j _ => (refined.cell j).paddedMass_continuous
  have hS : ContinuousAt (fun d : ℝ => ∑ j : Fin mesh.n, surcharge j*(mesh.cell j).paddedMass d) 0 :=
    tendsto_finsetSum univ fun j _ =>
      (show ContinuousAt (fun d : ℝ => surcharge j*(mesh.cell j).paddedMass d) 0 from
        continuousAt_const.mul (mesh.cell j).paddedMass_continuous)
  exact ((continuousAt_const.add continuousAt_id).mul h₀).add hS

theorem AngleCell.paddedMass_nonneg {cell : AngleCell} {d : ℝ} (hd : 0 ≤ d)
    (h : 0 < cell.aLower d ∧ 0 < cell.bMin d ∧ 0 < cell.cMin d) : 0 ≤ cell.paddedMass d := by
  have ha : 0 ≤ cell.aUpper d-cell.aLower d := by
    unfold AngleCell.aUpper AngleCell.aLower
    linarith [cell.ordered_a]
  have hs : 0 ≤ span cell.aLo := by unfold span; linarith [cell.ordered_a,cell.upper_a]
  have hb : 0 ≤ cell.bWidth d := by
    have hV := sub_nonneg.mpr cell.ordered_v
    unfold AngleCell.bWidth
    positivity
  unfold AngleCell.paddedMass
  have ha' := h.1
  have hb' := h.2.1
  have hc' := h.2.2
  positivity

theorem AngleCover.domains_eventually (mesh : AngleCover) :
    ∀ᶠ d : ℝ in 𝓝 0, ∀ j : Fin mesh.n,
      0 < (mesh.cell j).aLower d ∧ 0 < (mesh.cell j).bMin d ∧ 0 < (mesh.cell j).cMin d := by
  apply eventually_all.mpr
  intro j
  let c := mesh.cell j
  have ha : ContinuousAt c.aLower 0 := by unfold AngleCell.aLower; fun_prop
  have hb : ContinuousAt c.bMin 0 := by unfold AngleCell.bMin; fun_prop
  have hc : ContinuousAt c.cMin 0 := by unfold AngleCell.cMin; fun_prop
  have ha₀ : 0 < c.aLower 0 := by simpa [AngleCell.aLower] using c.aLo_pos
  have hb₀ : 0 < c.bMin 0 := by simpa [AngleCell.bMin] using c.bLo_pos
  have hc₀ : 0 < c.cMin 0 := by simpa [AngleCell.cMin] using c.cLo_pos
  filter_upwards [ha.eventually (lt_mem_nhds ha₀),hb.eventually (lt_mem_nhds hb₀),
    hc.eventually (lt_mem_nhds hc₀)] with d ha hb hc
  exact ⟨ha,hb,hc⟩

theorem window_width_bound {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/100)
    {X Y : ℕ} (hXY : Y ≤ X) (hX : 4 ≤ d*(X:ℝ)) :
    windowUpper (1+d) X-windowLower (1+d) Y+d*windowUpper (1+d) X ≤
      (X:ℝ)-Y+12*d*(X:ℝ) := by
  let ρ := 1+d
  have hρ : 1 ≤ ρ := by unfold ρ; linarith
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have h₁ : ρ^3 ≤ 1+4*d := by
    unfold ρ
    have he := mul_le_mul_of_nonneg_left hd' hd.le
    have he' := mul_le_mul_of_nonneg_left hd' (sq_nonneg d)
    nlinarith only [he,he',hd]
  have h₂ : (1-4*d)*ρ^3 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-4*d by linarith)).trans ?_
    nlinarith only [sq_nonneg d]
  have hY₀ : (0:ℝ) ≤ Y := Nat.cast_nonneg _
  have hX₀ : (0:ℝ) ≤ X := Nat.cast_nonneg _
  have hY : (Y:ℝ) ≤ X := by exact_mod_cast hXY
  have hY' : (Y:ℝ)-4*d*(X:ℝ) ≤ windowLower ρ Y := by
    have h := mul_le_mul_of_nonneg_right hY (show 0 ≤ 4*d by positivity)
    have h' : (1-4*d)*((Y:ℝ)+2) ≤ windowLower ρ Y := by
      apply (le_div_iff₀ (pow_pos hρ₀ 3)).mpr
      calc
        _ = ((1-4*d)*ρ^3)*((Y:ℝ)+2) := by ring
        _ ≤ (Y:ℝ)+2 := mul_le_of_le_one_left (by positivity) h₂
    nlinarith only [h,h',hd']
  have hU : windowUpper ρ X ≤ (X:ℝ)+5*d*X := by
    unfold windowUpper
    have h := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (X:ℝ)+2 by positivity)
    nlinarith only [h,hd',hX]
  have hUd : d*windowUpper ρ X ≤ 2*d*X := by
    rw [mul_comm (2:ℝ) d, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have h := mul_le_mul_of_nonneg_right hd' hX₀
    nlinarith only [h,hU,hX₀]
  change windowUpper ρ X-windowLower ρ Y+d*windowUpper ρ X ≤ _
  nlinarith only [hU,hY',hUd,mul_nonneg hd.le hX₀]

theorem fixed_outer_bound (mesh refined : AngleCover) {K : ℝ} (hK : 0 ≤ K)
    (S : Fin mesh.n → ℝ) (hS : ∀ j, 0 ≤ S j)
    (hSieve : ∀ j, CellSieveUpper (mesh.cell j) (K+S j))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/100)
    (hcell : ∀ j : Fin mesh.n,
      0 < (mesh.cell j).aLower d ∧ 0 < (mesh.cell j).bMin d ∧ 0 < (mesh.cell j).cMin d)
    (hrefined : ∀ j : Fin refined.n,
      0 < (refined.cell j).aLower d ∧ 0 < (refined.cell j).bMin d ∧ 0 < (refined.cell j).cMin d) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Y ≤ X →
      ((switchPrimes X Y).card : ℝ) ≤
        ((2*twinConst)*anglePrice mesh refined K S d*((X:ℝ)-Y+12*d*X)+1274*(d+d*(1+d))*X)/
          (log X)^2 + cutoff X + (2/log (1+d)+1)^3*(X:ℝ)/(log X)^4 := by
  let ρ := 1+d
  let C := (2/log ρ+1)^3
  have hρ : 1 < ρ := by unfold ρ; linarith
  have hρ' : ρ ≤ 101/100 := by unfold ρ; linarith
  have hs := eventually_all.mpr (fun j => hSieve j ρ d hρ hρ' hd)
  have hXd := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd
  filter_upwards [hs,raw_weighted mesh S hS hρ hd hcell,
    raw_weighted refined (fun _ => 1) (fun _ => zero_le_one) hρ hd hrefined,
    core_count_boxes hρ hd, eventually_ge_atTop (3:ℕ),
    hXd.eventually (eventually_ge_atTop (4:ℝ))] with X hSieve' hW hBase hBoxes hX hDX
  intro Y hYX
  have hX₁ : 1 < X := by omega
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX₁)
  let key := activeKeys ρ X Y
  let R₀ := ∑ i ∈ key, ((geoBox ρ i).card:ℝ)
  let RS := ∑ i ∈ key, S (angleOwner mesh ρ X Y i)*((geoBox ρ i).card:ℝ)
  let length := windowUpper ρ X-windowLower ρ Y+d*windowUpper ρ X
  let V := anglePrice mesh refined K S d
  let e := (X:ℝ)/(log X)^7
  have he : 0 ≤ e := by unfold e; positivity
  have hT : 0 ≤ 2*twinConst := by linarith [twinConst_pos]
  have hKD : 0 ≤ K+d := add_nonneg hK hd.le
  have hV : 0 ≤ V := by
    unfold V anglePrice
    exact add_nonneg (mul_nonneg hKD (sum_nonneg fun j _ =>
      AngleCell.paddedMass_nonneg hd.le (hrefined j)))
      (sum_nonneg fun j _ => mul_nonneg (hS j) (AngleCell.paddedMass_nonneg hd.le (hcell j)))
  have hsieve : (∑ i ∈ key, ((geoSelected ρ i).card:ℝ)) ≤
      (2*twinConst/log (X:ℝ))*((K+d)*R₀+RS) + key.card*e := by
    calc
      _ ≤ ∑ i ∈ key, (((geoBox ρ i).card:ℝ)*
          ((K+S (angleOwner mesh ρ X Y i)+d)*(2*twinConst)/log (X:ℝ)) + e) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨_,hi₁,hi₂,_⟩ := mem_activeKeys.mp hi
        obtain ⟨z,hz,hkey,hangle⟩ := angleOwner_spec mesh hX₁ hi
        obtain ⟨hr,hs,ht,_,_,_,_,_,hyw,hw,hl⟩ := coreTriples_spec hz
        have hWin : InWindow X 0 z := ⟨(Nat.add_le_add_right (Nat.zero_le Y) 2).trans_lt hyw,hw,hl⟩
        exact hSieve' (angleOwner mesh ρ X Y i) i hi₁ hi₂
          ⟨z,(mem_geoBox hρ).mpr ⟨hr,hs,ht,hkey⟩,hWin,hangle⟩
      _ = (∑ i ∈ key, (2*twinConst/log (X:ℝ))*
          ((K+d)*((geoBox ρ i).card:ℝ)+S (angleOwner mesh ρ X Y i)*((geoBox ρ i).card:ℝ)))+
            key.card*e := by
        simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add]
        congr 1
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro _ _
        ring
      _ = _ := by simp only [mul_add,mul_sum,sum_add_distrib,R₀,RS]
  have hR : (K+d)*R₀+RS ≤ (length/log (X:ℝ))*V := by
    have h₀ : R₀ ≤ (length/log (X:ℝ))*(∑ j : Fin refined.n, (refined.cell j).paddedMass d) := by
      simpa only [one_mul, R₀, key, length] using hBase Y hYX
    have h₁ : RS ≤ (length/log (X:ℝ))*(∑ j : Fin mesh.n, S j*(mesh.cell j).paddedMass d) :=
      hW Y hYX
    calc
      _ ≤ (K+d)*((length/log (X:ℝ))*(∑ j : Fin refined.n, (refined.cell j).paddedMass d)) +
          (length/log (X:ℝ))*(∑ j : Fin mesh.n, S j*(mesh.cell j).paddedMass d) :=
        by exact add_le_add (mul_le_mul_of_nonneg_left h₀ hKD) h₁
      _ = _ := by unfold V anglePrice; ring
  have he' : (key.card:ℝ)*e ≤ C*(X:ℝ)/(log X)^4 := by
    calc
      _ ≤ (C*(log X)^3)*e := mul_le_mul_of_nonneg_right (activeKeys_card_bound hρ hX) he
      _ = _ := by unfold e; field_simp
  have hlen : length ≤ (X:ℝ)-Y+12*d*X := window_width_bound hd hd' hYX hDX
  have hmain : (2*twinConst/log (X:ℝ))*((K+d)*R₀+RS) ≤
      (2*twinConst)*V*((X:ℝ)-Y+12*d*X)/(log X)^2 := by
    calc
      _ ≤ (2*twinConst/log (X:ℝ))*((length/log (X:ℝ))*V) :=
        mul_le_mul_of_nonneg_left hR (div_nonneg hT hL.le)
      _ = (2*twinConst)*V*length/(log X)^2 := by rw [pow_two]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (mul_nonneg hT hV))
        (sq_nonneg (log (X:ℝ)))
  have hDiag : 1274*((ρ-1)+d*ρ)*(X:ℝ)/(log X)^2 =
      1274*(d+d*(1+d))*(X:ℝ)/(log X)^2 := by unfold ρ; ring
  have hB := hBoxes Y
  rw [hDiag] at hB
  have hCount := switch_count_split (X := X) (Y := Y) hX₁
  rw [add_div]
  change _ ≤ _ + cutoff X + C*(X:ℝ)/(log X)^4
  linarith only [hCount,hB,hsieve,hmain,he']

end
end TripleSwitch

end PartOuterScale

section PartOuterFinish

open Filter Finset Real ChenCore
open scoped Topology

namespace TripleSwitch

noncomputable section

def GlobalMassUpper (M : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ mesh : AngleCover, (∑ j : Fin mesh.n, (mesh.cell j).mass) ≤ M+η

theorem cutoff_and_mesh_error (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, cutoff X+C*(X:ℝ)/(log X)^4 ≤ e*(X:ℝ)/(log X)^2 := by
  have hlog : Tendsto (fun X : ℕ => (log (X:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp log_nat_tendsto
  have ht : Tendsto (fun X : ℕ => ((log (X:ℝ))⁻¹)^3+C*((log (X:ℝ))⁻¹)^2) atTop (𝓝 0) := by
    simpa using (hlog.pow 3).add ((hlog.pow 2).const_mul C)
  filter_upwards [ht.eventually (gt_mem_nhds he)] with X hX
  calc
    cutoff X+C*(X:ℝ)/(log X)^4 =
        ((X:ℝ)/(log X)^2)*(((log (X:ℝ))⁻¹)^3+C*((log (X:ℝ))⁻¹)^2) := by
      simp only [cutoff,div_eq_mul_inv,inv_pow]
      ring
    _ ≤ ((X:ℝ)/(log X)^2)*e := mul_le_mul_of_nonneg_left hX.le (by positivity)
    _ = _ := by ring

theorem eventual_switch_upper (mesh : AngleCover) {K M : ℝ} (hK : 0 ≤ K)
    (S : Fin mesh.n → ℝ) (hS : ∀ j, 0 ≤ S j)
    (hMass : GlobalMassUpper M)
    (hBudget : K*M + (∑ j : Fin mesh.n, S j*(mesh.cell j).mass) ≤ 3/20)
    (hSieve : ∀ j, CellSieveUpper (mesh.cell j) (K+S j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Y ≤ X →
      ((switchPrimes X Y).card : ℝ) ≤
        (((3:ℝ)/20*(2*twinConst))*((X-Y:ℕ):ℝ)+ε*(X:ℝ))/(log X)^2 := by
  let τ := min (ε/10000) (1/100:ℝ)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ₁ : τ ≤ (1:ℝ)/100 := min_le_right _ _
  have hτε : τ ≤ ε/10000 := min_le_left _ _
  let η := τ/(K+1)
  have hη : 0 < η := div_pos hτ (by positivity)
  obtain ⟨refined,hRef⟩ := hMass η hη
  let V := anglePrice mesh refined K S
  have hη' : K*η ≤ τ := by
    unfold η
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < K+1)).mpr
    nlinarith only [hτ]
  have hV₀ : V 0 ≤ 3/20+τ := by
    have hmul := mul_le_mul_of_nonneg_left hRef hK
    change anglePrice mesh refined K S 0 ≤ _
    rw [anglePrice_zero]
    nlinarith only [hmul,hBudget,hη']
  have hCont : ContinuousAt V 0 := anglePrice_continuous mesh refined K S
  have hDom : ∀ᶠ d : ℝ in 𝓝 0,
      V d < V 0+τ ∧ (∀ j : Fin mesh.n,
        0 < (mesh.cell j).aLower d ∧ 0 < (mesh.cell j).bMin d ∧ 0 < (mesh.cell j).cMin d) ∧
      (∀ j : Fin refined.n,
        0 < (refined.cell j).aLower d ∧ 0 < (refined.cell j).bMin d ∧ 0 < (refined.cell j).cMin d) := by
    filter_upwards [hCont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hτ)),
      mesh.domains_eventually, refined.domains_eventually] with d hv hd hd'
    exact ⟨hv,hd,hd'⟩
  obtain ⟨δ,hδ,hSm⟩ := Metric.eventually_nhds_iff.mp hDom
  let d := min (δ/2) (τ/2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdτ : d ≤ τ := (min_le_right _ _).trans (by linarith only [hτ])
  have hdl : dist d (0:ℝ) < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hd.le]
    exact (min_le_left _ _).trans_lt (by linarith only [hδ])
  obtain ⟨hV,hD,hD'⟩ := hSm hdl
  have hV' : V d ≤ 3/20+2*τ := by linarith only [hV,hV₀]
  have hV₁ : V d ≤ 1 := by linarith only [hV',hτ₁]
  let C := (2/log (1+d)+1)^3
  filter_upwards [fixed_outer_bound mesh refined hK S hS hSieve hd (hdτ.trans hτ₁) hD hD',
    cutoff_and_mesh_error C (show 0 < ε/2 by positivity)] with X hMain hErr
  intro Y hYX
  let U : ℝ := X
  let Δ : ℝ := (X:ℝ)-Y
  let T := 2*twinConst
  have hU : 0 ≤ U := by positivity
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (Nat.cast_le.mpr hYX)
  have hΔU : Δ ≤ U := sub_le_self _ (Nat.cast_nonneg Y)
  have hT : 0 ≤ T := by unfold T; linarith [twinConst_pos]
  have hT₁ : T ≤ 2 := by unfold T; linarith [twinConst_le_one]
  have hTPrice : T*(V d) ≤ T*(3/20)+4*τ := by
    have ht := mul_le_mul_of_nonneg_left hV' hT
    have ht' := mul_le_mul_of_nonneg_right hT₁ hτ.le
    nlinarith only [ht,ht']
  have hTPrice₁ : T*(V d) ≤ 2 := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hV₁ hT).trans
      (show T*1 ≤ 2 by simpa only [mul_one] using hT₁)
  have hβ : 1274*(d+d*(1+d)) ≤ 3822*τ := by
    have hh := mul_le_mul_of_nonneg_left (show d ≤ 1 by linarith only [hdτ,hτ₁]) hd.le
    nlinarith only [hh,hdτ]
  have hP : T*(V d)*(Δ+12*d*U)+1274*(d+d*(1+d))*U ≤
      (3/20)*T*Δ+(ε/2)*U := by
    have h₁ := mul_le_mul_of_nonneg_right hTPrice hΔ
    have h₂ := mul_le_mul_of_nonneg_right hΔU hτ.le
    have h₃ := mul_le_mul_of_nonneg_right hTPrice₁ (show 0 ≤ 12*d*U by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hdτ hU
    have h₅ := mul_le_mul_of_nonneg_right hβ hU
    have h₆ := mul_le_mul_of_nonneg_right hτε hU
    nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,mul_nonneg hε.le hU]
  have hBound := div_le_div_of_nonneg_right hP (sq_nonneg (log (X:ℝ)))
  have hX' : ((X-Y:ℕ):ℝ) = Δ := Nat.cast_sub hYX
  rw [hX']
  calc
    _ ≤ (T*(V d)*(Δ+12*d*U)+1274*(d+d*(1+d))*U)/(log X)^2 +
        cutoff X+C*(X:ℝ)/(log X)^4 := hMain Y hYX
    _ ≤ ((3/20)*T*Δ+(ε/2)*U)/(log X)^2+(ε/2)*U/(log X)^2 := by
      rw [add_assoc]
      exact add_le_add hBound hErr
    _ = _ := by unfold T U; ring

theorem finish (mesh : AngleCover) {K M : ℝ} (hK : 0 ≤ K)
    (S : Fin mesh.n → ℝ) (hS : ∀ j, 0 ≤ S j)
    (hMass : GlobalMassUpper M)
    (hBudget : K*M + (∑ j : Fin mesh.n, S j*(mesh.cell j).mass) ≤ 3/20)
    (hSieve : ∀ j, CellSieveUpper (mesh.cell j) (K+S j)) :
    (let triple := fun (U p : ℕ) => p.Prime ∧ ∃ r s t : ℕ,
      r.Prime ∧ s.Prime ∧ t.Prime ∧ r < s ∧ s < t ∧ p+2 = r*s*t ∧ U^2 ≤ r^7 ∧ r*s^2 < U;
    let count := fun (U Y : ℕ) => (@Finset.filter ℕ (fun p => Y < p ∧ triple U p)
      (fun _ => Classical.propDecidable _) (Finset.range (U+1))).card;
    let twinC := ∏' q : ℕ, if q.Prime ∧ 2 < q then 1-1/((q:ℝ)-1)^2 else 1;
    ∀ ε : ℝ, 0 < ε → ∃ U₀ : ℕ, 2 ≤ U₀ ∧ ∀ U Y : ℕ, U₀ ≤ U → Y ≤ U →
      (count U Y : ℝ) ≤ ((3:ℝ)/20*(2*twinC)*((U-Y:ℕ):ℝ)+ε*(U:ℝ))/(Real.log (U:ℝ))^2) := by
  dsimp only
  intro ε hε
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (eventual_switch_upper mesh hK S hS hMass hBudget hSieve hε)
  refine ⟨max 2 X₀,le_max_left _ _,?_⟩
  intro X Y hX hY
  change ((switchPrimes X Y).card : ℝ) ≤ _
  rw [← twinConst_nat]
  exact hX₀ X ((le_max_right _ _).trans hX) Y hY

end
end TripleSwitch

end PartOuterFinish
