import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.WangDiscreteShell
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSModel
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.TransformLip
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellMoments
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5PoissonAuxShell
import Mathlib.Data.ZMod.Units

/- WangProjectBridge -/
section SourceWangProjectBridge

namespace WangSieve

open WangRationalEnergy Finset WangDS.DS5Plan

noncomputable section

lemma toUnit_val {q : ℕ} [NeZero q] (v : (ZMod q)ˣ) :
    toUnit q (v : ZMod q).val = v := by
  apply Units.ext
  rw [toUnit, dite_eq_left (ZMod.val_coe_unit_coprime v), ZMod.coe_unitOfCoprime,
    ZMod.natCast_zmod_val]

lemma unit_val_mem {q : ℕ} [NeZero q] (v : (ZMod q)ˣ) :
    (v : ZMod q).val ∈ unitsBelow q :=
  mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime v⟩

lemma val_toUnit {q a : ℕ} [NeZero q] (ha : a ∈ unitsBelow q) :
    (toUnit q a : ZMod q).val = a := by
  rw [toUnit, dite_eq_left (mem_filter.mp ha).2, ZMod.coe_unitOfCoprime,
    ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1)]

lemma sum_units_val {q : ℕ} [NeZero q] {R : Type} [AddCommMonoid R] (f : ℕ → R) :
    (∑ v : (ZMod q)ˣ, f (v : ZMod q).val) = ∑ a ∈ unitsBelow q, f a := by
  refine sum_bij' (fun v _ => (v : ZMod q).val) (fun a _ => toUnit q a)
    (fun v _ => unit_val_mem v) (fun _ _ => mem_univ _)
    (fun v _ => toUnit_val v) (fun _ ha => val_toUnit ha) (fun _ _ => rfl)

lemma unitsBelow_card (q : ℕ) [NeZero q] : (unitsBelow q).card = q.totient := by
  simpa [ZMod.card_units_eq_totient] using (sum_units_val (q:=q) (fun _ => (1:ℕ))).symm

lemma unitsMap_toUnit {q h : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q) (v : (ZMod q)ˣ) :
    ZMod.unitsMap hh v = toUnit h (v : ZMod q).val := by
  apply Units.ext
  rw [ZMod.unitsMap_val, toUnit,
    dite_eq_left ((ZMod.val_coe_unit_coprime v).of_dvd_right hh), ZMod.coe_unitOfCoprime]
  exact ZMod.cast_eq_val _

theorem shortFraction_to_Z {P J h : ℕ} [NeZero h] {F : ℝ}
    (hF : 0 < F) (hP : ⌊8*F⌋₊ ≤ P) (hJ : J ≤ P)
    {d : ℕ → ℤ → ℂ} {b : Label → ℂ}
    (hb : ∀ l ∈ tags P, l.1.Coprime h → b l =
      if l.1 ∈ Icc ⌈F⌉₊ ⌊8*F⌋₊ ∧ l.2 ∈ shortNumerators J then d l.1 l.2 else 0)
    (t : (ZMod h)ˣ) :
    shortFractionSum F J d (↑t : ZMod h) = Z P b h t := by
  let s := shortDenominators h F ×ˢ shortNumerators J
  have hs : s ⊆ (tags P).filter (fun l => l.1.Coprime h) := by
    intro l hl
    obtain ⟨hn,hj⟩ := mem_product.mp hl
    obtain ⟨hn,hcop⟩ := mem_filter.mp hn
    obtain ⟨hl₁,hl₂⟩ := mem_Icc.mp hn
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr
      ⟨(Nat.ceil_pos.mpr hF).trans_le hl₁, hl₂.trans hP⟩,
      mem_Icc.mpr ⟨by omega, by omega⟩⟩, hcop⟩
  have hz (l : Label) (hl : l ∈ (tags P).filter (fun l => l.1.Coprime h)) (ho : l ∉ s) :
      b l * ZMod.stdAddChar (arg h t l) = 0 := by
    obtain ⟨hl,hcop⟩ := mem_filter.mp hl
    have hfalse : ¬ (l.1 ∈ Icc ⌈F⌉₊ ⌊8*F⌋₊ ∧ l.2 ∈ shortNumerators J) :=
      fun hh => ho (mem_product.mpr ⟨mem_filter.mpr ⟨hh.1,hcop⟩, hh.2⟩)
    rw [hb _ hl hcop, ite_eq_right hfalse, zero_mul]
  rw [Z, ← sum_subset hs hz]
  unfold s
  rw [sum_product, shortFractionSum]
  refine sum_congr rfl ?_
  intro n hn
  refine sum_congr rfl ?_
  intro j hj
  obtain ⟨hn,hcop⟩ := mem_filter.mp hn
  have hl := hs (mem_product.mpr ⟨mem_filter.mpr ⟨hn,hcop⟩, hj⟩ : (n,j) ∈ s)
  rw [hb _ (mem_filter.mp hl).1 hcop, ite_eq_left ⟨hn,hj⟩]
  rfl

lemma z_eq_inverse {h : ℕ} [NeZero h] (z : (ZMod h)ˣ) :
    z = (toUnit h ((z⁻¹ : (ZMod h)ˣ) : ZMod h).val)⁻¹ := by
  rw [toUnit_val, inv_inv]

theorem project_Z_to_adjusted {P g q h : ℕ} [NeZero q] [NeZero h]
    (hh : h ∣ q) (hq : q = g*h) (z : (ZMod h)ˣ)
    {c : ℕ → ℕ} (hz : z = (toUnit h (c h))⁻¹) (b : ℕ → Label → ℂ) (a : (ZMod q)ˣ) :
    project (fun v => Z P (b h) h (z * (ZMod.unitsMap hh v)⁻¹)) a =
      adjusted P g b c (h-1) (a : ZMod q).val := by
  subst q
  subst z
  cases h with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ i =>
      have hval (v : (ZMod (g*(i+1)))ˣ) :
          Z P (b (i+1)) (i+1) ((toUnit (i+1) (c (i+1)))⁻¹ * (ZMod.unitsMap hh v)⁻¹) =
            sample P b c i (v : ZMod (g*(i+1))).val := by
        rw [unitsMap_toUnit, sample, inversePoint, mul_inv]
      change project _ a = adjusted P g b c i (a : ZMod (g*(i+1))).val
      unfold project adjusted centered average
      simp_rw [hval]
      rw [sum_units_val, unitsBelow_card]

theorem project_shortFraction_to_adjusted {P J g q h : ℕ} [NeZero q] [NeZero h] {F : ℝ}
    (hh : h ∣ q) (hq : q = g*h) (z : (ZMod h)ˣ)
    {c : ℕ → ℕ} (hz : z = (toUnit h (c h))⁻¹) (M : ℂ)
    (hF : 0 < F) (hP : ⌊8*F⌋₊ ≤ P) (hJ : J ≤ P)
    {d : ℕ → ℤ → ℂ} {b : ℕ → Label → ℂ}
    (hb : ∀ l ∈ tags P, l.1.Coprime h → b h l =
      if l.1 ∈ Icc ⌈F⌉₊ ⌊8*F⌋₊ ∧ l.2 ∈ shortNumerators J then d l.1 l.2 else 0)
    (a : (ZMod q)ˣ) :
    project (fun v => M * shortFractionSum F J d (↑(z * (ZMod.unitsMap hh v)⁻¹) : ZMod h)) a =
      M * adjusted P g b c (h-1) (a : ZMod q).val := by
  rw [← project_Z_to_adjusted hh hq z hz b a]
  unfold project
  simp_rw [shortFraction_to_Z hF hP hJ hb]
  rw [← mul_sum, mul_sub, mul_div_assoc]

end
end WangSieve

end SourceWangProjectBridge

/- VariationClip -/
section SourceVariationClip

namespace WangDS.Rectangle
open Finset WangRationalEnergy WangSieve Function DS5Plan
noncomputable section

def clipInv (R : ℝ) (j : ℕ) := (max R (j:ℝ))⁻¹

theorem clip_mono {R : ℝ} (hR : 0 < R) (j : ℕ) :
    clipInv R (j+1) ≤ clipInv R j := by
  exact inv_anti₀ (hR.trans_le (le_max_left _ _))
    (max_le_max_left _ (Nat.cast_le.mpr (Nat.le_succ j)))

theorem variation_of_clip {P H : ℕ} {b : ℕ → Label → ℂ} {U V R : ℝ}
    (hR : 0 < R) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h0 : ∀ l ∈ tags P, b 0 l = 0) (h1 : ∀ l ∈ tags P, ‖b 1 l‖ ≤ U)
    (hstep : ∀ j : ℕ, 0 < j → ∀ l ∈ tags P,
      ‖b (j+1) l - b j l‖ ≤ V * (clipInv R j - clipInv R (j+1))) :
    Variation P H b (U + V/R) := by
  let w (j : ℕ) := (if j = 0 then U else 0) + V * (clipInv R j - clipInv R (j+1))
  have hpos (j : ℕ) := mul_nonneg hV (sub_nonneg.mpr (clip_mono hR j))
  refine ⟨h0,w,fun j _ => add_nonneg (by split; exact hU; exact le_rfl) (hpos j),?_,?_⟩
  · unfold w
    rw [sum_add_distrib, sum_ite_eq', ← mul_sum, sum_range_sub']
    refine add_le_add (by split; exact le_rfl; exact hU) ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hV
    have hs : 0 ≤ clipInv R H := by unfold clipInv; positivity
    rw [show clipInv R 0 = R⁻¹ by simp [clipInv, max_eq_left hR.le]]
    exact sub_le_self _ hs
  · intro j _ l hl
    rcases Nat.eq_zero_or_pos j with rfl|hp
    · rw [h0 l hl,sub_zero]
      exact (h1 l hl).trans (le_add_of_nonneg_right (hpos 0))
    · simpa only [w,ite_eq_right hp.ne',zero_add] using hstep j hp l hl

def osc (R A B : ℝ) (W : ℝ → ℝ → ℂ) (p : ℤ × ℤ) (j : ℕ) : ℂ :=
  ft2 W ((p.1:ℝ)*A*clipInv R j) ((p.2:ℝ)*B*clipInv R j)

theorem step_arg {R E : ℝ} (hR : 0 < R) {x : ℝ} (hx : |x| ≤ E) (j : ℕ) :
    |x*clipInv R (j+1)-x*clipInv R j| ≤ E*(clipInv R j-clipInv R (j+1)) := by
  rw [abs_sub_comm,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (clip_mono hR j))]
  exact mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (clip_mono hR j))

theorem osc_step {W : ℝ → ℝ → ℂ} {R M A B E : ℝ} {p : ℤ × ℤ} (hR : 0 < R)
    (hw : vanishes W) (hc : Continuous (uncurry W)) (hm : ∀ p, ‖uncurry W p‖ ≤ M)
    (hu : |(p.1:ℝ)*A| ≤ E) (hv : |(p.2:ℝ)*B| ≤ E) (j : ℕ) :
    ‖osc R A B W p (j+1) - osc R A B W p j‖ ≤
      108*Real.pi*M*E * (clipInv R j - clipInv R (j+1)) := by
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hm (0,0))
  unfold osc
  refine (ft_lip hw hc hm _ _ _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (step_arg hR hu j) (step_arg hR hv j))
    (show 0 ≤ 54*Real.pi*M by positivity)).trans_eq (by ring)

end
end WangDS.Rectangle

end SourceVariationClip

/- DoubleSieve5TypeI2ShellDual -/
section SourceDoubleSieve5TypeI2ShellDual

/- Based on A. D. Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Selected definitions and results adapted for compiler version 4.36.0, namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

def dualRectangle (A B : ℝ) : Finset (ℤ × ℤ) :=
  Icc (-⌊A⌋) ⌊A⌋ ×ˢ Icc (-⌊B⌋) ⌊B⌋

theorem mem_dualRectangle {A B : ℝ} {p : ℤ × ℤ} :
    p ∈ dualRectangle A B ↔ |(p.1 : ℝ)| ≤ A ∧ |(p.2 : ℝ)| ≤ B := by
  have h (J : ℝ) (z : ℤ) : z ∈ Icc (-⌊J⌋) ⌊J⌋ ↔ |(z : ℝ)| ≤ J := by
    rw [mem_Icc, abs_le, ← neg_le_neg_iff, neg_neg, Int.le_floor, Int.le_floor, Int.cast_neg]
    constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith only [hl], hu⟩
  rw [dualRectangle, mem_product, h, h]

/-- The rectangular set of retained Poisson frequencies satisfies the tail test
in the Stage 2 truncation theorem. -/
theorem dualRectangle_tail {T a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℤ × ℤ}
    (hp : p ∉ dualRectangle (T / a) (T / b)) :
    T ≤ max (|(p.1 : ℝ)| * a) (|(p.2 : ℝ)| * b) := by
  rw [mem_dualRectangle, not_and_or, not_le, not_le] at hp
  rcases hp with h | h
  · exact ((div_lt_iff₀ ha).mp h).le.trans (le_max_left _ _)
  · exact ((div_lt_iff₀ hb).mp h).le.trans (le_max_right _ _)

/-- Group the two frequencies by their signed product, dropping the two axes. -/
def dualCoefficient (S : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℂ) (z : ℤ) : ℂ :=
  if z = 0 then 0 else ∑ p ∈ S.filter (fun p => p.1 * p.2 = z), W p

theorem signed_factor_fiber_card (S : Finset (ℤ × ℤ)) {z : ℤ} (hz : z ≠ 0) :
    (S.filter (fun p => p.1 * p.2 = z)).card ≤ 2 * z.natAbs.divisors.card := by
  let E (p : ℤ × ℤ) : ℕ × Bool := (p.1.natAbs, decide (0 ≤ p.1))
  let B := z.natAbs.divisors ×ˢ (univ : Finset Bool)
  have hB : B.card = 2 * z.natAbs.divisors.card := by simp [B, card_product, mul_comm]
  rw [← hB]
  refine card_le_card_of_injOn E ?_ ?_
  · intro p hp
    have he := (mem_filter.mp hp).2
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_, by simpa using hz⟩, mem_univ _⟩
    rw [← he, Int.natAbs_mul]
    exact dvd_mul_right _ _
  · intro p hp t ht he
    have hp' := (mem_filter.mp hp).2
    have ht' := (mem_filter.mp ht).2
    have ha := congrArg Prod.fst he
    change p.1.natAbs = t.1.natAbs at ha
    have hs : decide (0 ≤ p.1) = decide (0 ≤ t.1) := congrArg Prod.snd he
    have hp0 : p.1 ≠ 0 := by intro h; exact hz (by simpa [h] using hp'.symm)
    have ht0 : t.1 ≠ 0 := by intro h; exact hz (by simpa [h] using ht'.symm)
    have h₁ : p.1 = t.1 := by
      rcases Int.natAbs_eq_natAbs_iff.mp ha with h | h
      · exact h
      · exfalso
        by_cases hn : 0 ≤ p.1
        · have hn' : 0 ≤ t.1 := by simpa [hn] using hs.symm
          omega
        · have hn' : ¬ 0 ≤ t.1 := by simpa [hn] using hs.symm
          omega
    have h₂ : p.2 = t.2 := mul_left_cancel₀ hp0 (by rw [hp', h₁, ht'])
    exact Prod.ext h₁ h₂

theorem dualCoefficient_le (S : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℂ) (z : ℤ) (U : ℝ)
    (hU : 0 ≤ U) (hW : ∀ p ∈ S, ‖W p‖ ≤ U) :
    ‖dualCoefficient S W z‖ ≤ (2 * (z.natAbs.divisors.card : ℝ)) * U := by
  by_cases hz : z = 0
  · simp [dualCoefficient, hz]
  · simp only [dualCoefficient, ite_eq_right hz]
    calc
      _ ≤ ∑ p ∈ S.filter (fun p => p.1 * p.2 = z), ‖W p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S.filter (fun p => p.1 * p.2 = z), U := sum_le_sum fun p hp => hW p (mem_filter.mp hp).1
      _ = ((S.filter (fun p => p.1 * p.2 = z)).card : ℝ) * U := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast signed_factor_fiber_card S hz) hU

theorem dual_group_sum (S : Finset (ℤ × ℤ)) (J : Finset ℤ) (W : ℤ × ℤ → ℂ) (phase : ℤ → ℂ)
    (hJ : ∀ p ∈ S, p.1 * p.2 ≠ 0 → p.1 * p.2 ∈ J) :
    (∑ p ∈ S.filter (fun p => p.1 * p.2 ≠ 0), W p * phase (p.1 * p.2)) =
      ∑ z ∈ J, dualCoefficient S W z * phase z := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 * p.2)
    (fun p hp => hJ p (mem_filter.mp hp).1 (mem_filter.mp hp).2)]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z = 0
  · rw [dualCoefficient, ite_eq_left hz, zero_mul]
    apply sum_eq_zero
    intro p hp
    exact False.elim ((mem_filter.mp (mem_filter.mp hp).1).2 ((mem_filter.mp hp).2.trans hz))
  · rw [dualCoefficient, ite_eq_right hz, sum_mul]
    have hS : (S.filter (fun p => p.1 * p.2 ≠ 0)).filter (fun p => p.1 * p.2 = z) =
        S.filter (fun p => p.1 * p.2 = z) := by
      ext p
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hp, _⟩, he⟩
        exact ⟨hp, he⟩
      · rintro ⟨hp, he⟩
        exact ⟨⟨hp, he ▸ hz⟩, he⟩
    rw [hS]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellDual

/- PacketVariation -/
section SourcePacketVariation

namespace WangDS.Rectangle
open Finset WangRationalEnergy WangSieve Function DS5Plan DoubleSieve5TypeI2Shell
noncomputable section

structure Packet where
  X : ℕ
  b : TwoSmoothBox
  W : ℕ → ℝ → ℝ → ℂ
  d : ℕ
  d₁ : ℕ
  d₂ : ℕ
  t₁ : ℕ
  t₂ : ℕ
  g : ℕ
  R : ℝ
  E : ℝ

namespace Packet
variable (z : Packet)

def V := z.d * (z.d₁*z.t₁) * (z.d₂*z.t₂)
def A := z.b.left / (z.d₁*z.t₁ : ℕ)
def B := z.b.right / (z.d₂*z.t₂ : ℕ)
def F := z.b.short / z.d
def grid := dualRectangle (z.E/z.A) (z.E/z.B)
def keep (n : ℕ) : Prop :=
  n ∈ Icc ⌈z.F⌉₊ ⌊8*z.F⌋₊ ∧ z.d*n ∈ dyad z.X z.b.short ∧ n.Coprime (z.g/z.d)

def amplitude (h n : ℕ) (p : ℤ × ℤ) : ℂ :=
  z.b.c (z.d*n) * osc z.R z.A z.B (z.W (z.d*n)) p h

open scoped Classical in
def coeff (h : ℕ) (l : Label) : ℂ :=
  if h ≠ 0 ∧ z.keep l.1 then dualCoefficient z.grid (z.amplitude h l.1) l.2 else 0

theorem grid_scale (ha : 0 < z.A) (hb : 0 < z.B) {p : ℤ × ℤ} (hp : p ∈ z.grid) :
    |(p.1:ℝ)*z.A| ≤ z.E ∧ |(p.2:ℝ)*z.B| ≤ z.E := by
  obtain ⟨h₁,h₂⟩ := mem_dualRectangle.mp hp
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  exact ⟨(le_div_iff₀ ha).mp h₁,(le_div_iff₀ hb).mp h₂⟩

theorem grid_product (ha : 0 < z.A) (hb : 0 < z.B) {P : ℕ}
    (hp : z.E^2/(z.A*z.B) ≤ P) (p : ℤ × ℤ) (hpg : p ∈ z.grid) :
    p.1*p.2 ∈ shortNumerators P := by
  obtain ⟨h₁,h₂⟩ := z.grid_scale ha hb hpg
  have hj : |((p.1*p.2:ℤ):ℝ)| ≤ P := by
    apply le_trans _ hp
    rw [le_div_iff₀ (by positivity),Int.cast_mul,abs_mul]
    rw [abs_mul,abs_of_pos ha] at h₁
    rw [abs_mul,abs_of_pos hb] at h₂
    rw [mul_mul_mul_comm,sq]
    exact mul_le_mul h₁ h₂ (by positivity) ((abs_nonneg _).trans
      (show |(p.1:ℝ)*z.A| ≤ z.E by rwa [abs_mul,abs_of_pos ha]))
  have hj' : |p.1*p.2| ≤ (P:ℤ) := by exact_mod_cast hj
  exact mem_Icc.mpr (abs_le.mp hj')

theorem dual_sub (S : Finset (ℤ × ℤ)) (f f' : ℤ × ℤ → ℂ) (k : ℤ) :
    dualCoefficient S f k - dualCoefficient S f' k =
    dualCoefficient S (fun p => f p - f' p) k := by
  by_cases hk : k = 0
  · simp [dualCoefficient,hk]
  · simp only [dualCoefficient,ite_eq_right hk,sum_sub_distrib]

theorem coeff_variation {P H : ℕ} {C M T : ℝ}
    (hR : 0 < z.R) (hE : 0 ≤ z.E) (ha : 0 < z.A) (hb : 0 < z.B)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hbc : ∀ n ∈ dyad z.X z.b.short, ‖z.b.c n‖ ≤ C)
    (hw : ∀ n, vanishes (z.W n)) (hc : ∀ n, Continuous (uncurry (z.W n)))
    (hm : ∀ n p, ‖uncurry (z.W n) p‖ ≤ M)
    (ht : ∀ m : ℕ, 0 < m → m ≤ P → (m.divisors.card:ℝ) ≤ T) :
    Variation P H z.coeff (2*T*(C*(9*M)) + (2*T*(C*(108*Real.pi*M*z.E)))/z.R) := by
  classical
  have hd (l : Label) (hl : l ∈ tags P) : (l.2.natAbs.divisors.card:ℝ) ≤ T := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_product.mp hl).2
    by_cases hk : l.2 = 0
    · simpa [hk] using hT
    · exact ht _ (by omega) (by omega)
  apply variation_of_clip hR (by positivity) (by positivity)
  · intro l _
    simp [coeff]
  · intro l hl
    by_cases hk : z.keep l.1
    · rw [coeff,ite_eq_left (show 1 ≠ 0 ∧ z.keep l.1 from ⟨one_ne_zero,hk⟩)]
      refine (dualCoefficient_le _ _ _ (C*(9*M)) (by positivity) ?_).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd l hl) (by norm_num))
          (by positivity))
      intro p _
      rw [amplitude,norm_mul]
      exact mul_le_mul (hbc _ hk.2.1) (ft_bound (hw _) (hc _) (hm _) _ _) (norm_nonneg _) hC
    · simp only [coeff,hk,and_false,↓reduceIte,norm_zero]
      positivity
  intro j hj l hl
  have hΔ := sub_nonneg.mpr (clip_mono hR j)
  by_cases hk : z.keep l.1
  · simp only [coeff,hk, hj.ne',Nat.succ_ne_zero,ne_eq,not_false_eq_true,and_self,↓reduceIte]
    rw [dual_sub]
    let Q := 108*Real.pi*M*z.E
    let Δ := clipInv z.R j - clipInv z.R (j+1)
    have hQ : 0 ≤ Q := by unfold Q; positivity
    have hΔ' : 0 ≤ Δ := hΔ
    refine (dualCoefficient_le _ _ _ (C*(Q*Δ)) (by positivity) ?_).trans ?_
    · intro p hp
      obtain ⟨hu,hv⟩ := z.grid_scale ha hb hp
      rw [amplitude,amplitude,← mul_sub,norm_mul]
      exact mul_le_mul (hbc _ hk.2.1) (osc_step hR (hw _) (hc _) (hm _) hu hv j)
        (norm_nonneg _) hC
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd l hl)
        (by norm_num : (0:ℝ) ≤ 2)) (show 0 ≤ C*(Q*Δ) by positivity)).trans_eq
          (by unfold Q Δ; ring)
  · simp only [coeff,hk,and_false,↓reduceIte,sub_self,norm_zero]
    exact mul_nonneg (by positivity) hΔ

end Packet
end
end WangDS.Rectangle

end SourcePacketVariation

/- PacketArith -/
section SourcePacketArith

namespace WangDS.Rectangle
open Finset WangRationalEnergy WangSieve DS5Plan DoubleSieve5TypeI2Shell
noncomputable section

theorem project_uniform {q : ℕ} [NeZero q] {f f' : (ZMod q)ˣ → ℂ} {U : ℝ}
    (h : ∀ v, ‖f v - f' v‖ ≤ U) (a : (ZMod q)ˣ) :
    ‖project f a - project f' a‖ ≤ 2*U := by
  have hq : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  rw [← project_sub, project, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (h a) ?_)
  rw [norm_div,Complex.norm_natCast, div_le_iff₀ hq]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun v _ => h v)).trans_eq ?_)
  rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,mul_comm]

namespace Packet
variable (z : Packet)

def signedInvParam (h : ℕ) : ℕ := (-((z.V / z.g:ℕ) : ZMod h)).val

theorem unit_parameter {h : ℕ} [NeZero h] (u : (ZMod h)ˣ)
    (hu : (u : ZMod h) = ((z.V / z.g:ℕ) : ZMod h)) :
    (-1 : (ZMod h)ˣ)*u⁻¹ = (toUnit h (z.signedInvParam h))⁻¹ := by
  have hv : ((((-1 : (ZMod h)ˣ)*u⁻¹)⁻¹ : (ZMod h)ˣ) : ZMod h).val = z.signedInvParam h := by
    simp [signedInvParam,hu]
  exact (z_eq_inverse _).trans (by rw [hv])

theorem reduced {q h : ℕ} (hg : 0 < z.g) (hq : q = z.g*h)
    (hgcd : q.gcd z.V = z.g) :
    h = q / q.gcd z.V ∧ (z.V/z.g).Coprime h := by
  have hh : q / z.g = h := by rw [hq, Nat.mul_div_cancel_left h hg]
  refine ⟨by rw [hgcd,hh],?_⟩
  have hc := (Nat.coprime_div_gcd_div_gcd (show 0 < q.gcd z.V by rwa [hgcd])).symm
  rw [hgcd,hh] at hc
  exact hc

theorem divide_g {q : ℕ} (hd : z.d ∣ q) (hgcd : q.gcd z.V = z.g) : z.d ∣ z.g := by
  rw [← hgcd]
  exact Nat.dvd_gcd hd ((dvd_mul_right z.d _).trans (dvd_mul_right _ _))

theorem divided_coprime {q h n : ℕ} (hd : z.d ∣ z.g) (hq : q = z.g*h)
    (hn : n.Coprime h) :
    n.Coprime (q/z.d) ↔ n.Coprime (z.g/z.d) := by
  rw [hq,Nat.mul_comm,Nat.mul_div_assoc h hd,Nat.coprime_mul_iff_right, and_iff_right hn]

theorem amp_real {h : ℕ} (hh : z.R ≤ h) (n : ℕ) (p : ℤ × ℤ) :
    z.amplitude h n p =
    z.b.c (z.d*n) * ft2 (z.W (z.d*n)) ((p.1:ℝ)*z.A/h) ((p.2:ℝ)*z.B/h) := by
  simp only [amplitude,osc,clipInv,max_eq_right hh,div_eq_mul_inv]

theorem rect_in_grid {h : ℕ} [NeZero h] {T : ℝ} (ha : 0 < z.A) (hb : 0 < z.B)
    (hE : T*h ≤ z.E) :
    dualRectangle (T / (z.A/h)) (T / (z.B/h)) ⊆ z.grid := by
  intro p hp
  rw [mem_dualRectangle,div_div_eq_mul_div,div_div_eq_mul_div] at hp
  exact mem_dualRectangle.mpr ⟨hp.1.trans (div_le_div_of_nonneg_right hE ha.le),
    hp.2.trans (div_le_div_of_nonneg_right hE hb.le)⟩

end Packet
end
end WangDS.Rectangle

end SourcePacketArith

/- DoubleSieve5TypeI2ShellPoissonLattice -/
section SourceDoubleSieve5TypeI2ShellPoissonLattice

/- Based on A. D. Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Selected definitions and results adapted for compiler version 4.36.0, namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset Function DS5Plan DoubleSieve5Poisson
open scoped Classical ContDiff

noncomputable section

def dividedShort (X q h d : ℕ) (b : TwoSmoothBox) : Finset ℕ :=
  (shortDenominators h (b.short / d)).filter fun n =>
    d * n ∈ dyad X b.short ∧ n.Coprime (q / d)

theorem mem_dividedShort {X q h d n : ℕ} {b : TwoSmoothBox} (hd : 0 < d)
    (hh : h ∣ q / d) :
    n ∈ dividedShort X q h d b ↔ d * n ∈ dyad X b.short ∧ n.Coprime (q / d) := by
  refine ⟨fun hn => (Finset.mem_filter.mp hn).2, ?_⟩
  rintro ⟨hn, hc⟩
  refine Finset.mem_filter.mpr ⟨?_, hn, hc⟩
  obtain ⟨hnl, hnu⟩ := (Finset.mem_filter.mp hn).2
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlow : b.short / d ≤ (n : ℝ) := (div_le_iff₀ hdR).2 (by
    simpa [Nat.cast_mul, mul_comm] using hnl)
  have hhigh : (n : ℝ) < 2 * (b.short / d) := by
    rw [← mul_div_assoc, lt_div_iff₀ hdR]
    simpa [Nat.cast_mul, mul_comm] using hnu
  have hs : 0 ≤ b.short / d := by linarith only [hhigh, Nat.cast_nonneg (α := ℝ) n]
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨Nat.ceil_le.mpr hlow, Nat.le_floor (by linarith only [hhigh, hs])⟩, hc.coprime_dvd_right hh⟩

private theorem sum_dividedShort {X q h d : ℕ} {b : TwoSmoothBox} (hd : 0 < d) (hh : h ∣ q / d)
    (G : ℕ → ℂ) :
    (∑ n ∈ (dyad X b.short).filter (fun n => d ∣ n ∧ (n / d).Coprime (q / d)), G n) =
      ∑ n ∈ dividedShort X q h d b, G (d * n) := by
  refine Finset.sum_nbij' (fun n => n / d) (d * ·) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hdiv, hc⟩ := Finset.mem_filter.mp hn
    exact (mem_dividedShort hd hh).mpr ⟨by rwa [Nat.mul_div_cancel' hdiv], hc⟩
  · intro n hn
    obtain ⟨hn, hc⟩ := (mem_dividedShort hd hh).mp hn
    exact Finset.mem_filter.mpr ⟨hn, dvd_mul_right _ _, by simpa [Nat.mul_comm d n, hd] using hc⟩
  · intro n hn
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.1
  · intro n _
    exact Nat.mul_div_cancel_left n hd
  · intro n hn
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.1]

/-- The compact support of a scaled smooth weight gives the exact positive
integer lattice used in the frozen chart. -/
theorem smooth_scaled_lattice_sum {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {W : ℝ → ℝ → ℂ}
    (hS : ∀ u v : ℝ, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W u v = 0)
    (G : ℤ × ℤ → ℂ) :
    (∑' p : ℤ × ℤ, W ((p.1 : ℝ) / A) ((p.2 : ℝ) / B) * G p) =
      ∑ u ∈ Icc 1 ⌊3 * A⌋₊, ∑ v ∈ Icc 1 ⌊3 * B⌋₊,
        W ((u : ℝ) / A) ((v : ℝ) / B) * G ((u : ℤ), (v : ℤ)) := by
  let E : ℕ × ℕ ↪ ℤ × ℤ := ⟨fun p => ((p.1 : ℤ), (p.2 : ℤ)), by
    intro p q hp
    have h₁ : (p.1 : ℤ) = (q.1 : ℤ) := congrArg Prod.fst hp
    have h₂ : (p.2 : ℤ) = (q.2 : ℤ) := congrArg Prod.snd hp
    exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)⟩
  let I := Icc 1 ⌊3 * A⌋₊ ×ˢ Icc 1 ⌊3 * B⌋₊
  have hcoord {a : ℝ} (ha : 0 < a) (p : ℤ) (hp : (p : ℝ) / a ∈ Set.Icc (1 / 2 : ℝ) 3) :
      p.toNat ∈ Icc 1 ⌊3 * a⌋₊ ∧ (p.toNat : ℤ) = p := by
    have h₁ : (0 : ℝ) < p :=
      (mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) ha).trans_le ((le_div_iff₀ ha).mp hp.1)
    have h₂ := (div_le_iff₀ ha).mp hp.2
    have hpi : (0 : ℤ) < p := by exact_mod_cast h₁
    have hp' := Int.toNat_of_nonneg hpi.le
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, hp'⟩
    exact_mod_cast (show ((p.toNat : ℤ) : ℝ) ≤ 3 * a by rwa [hp'])
  have hzero (p : ℤ × ℤ) (hp : p ∉ I.map E) :
      W ((p.1 : ℝ) / A) ((p.2 : ℝ) / B) * G p = 0 := by
    apply mul_eq_zero.mpr
    left
    apply hS
    by_contra! h
    have ⟨h₁, e₁⟩ := hcoord hA p.1 h.1
    have ⟨h₂, e₂⟩ := hcoord hB p.2 h.2
    exact hp (Finset.mem_map.mpr ⟨(p.1.toNat, p.2.toNat), Finset.mem_product.mpr ⟨h₁, h₂⟩,
      Prod.ext e₁ e₂⟩)
  rw [tsum_eq_sum (s := I.map E) hzero, Finset.sum_map]
  simp only [I, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  change W (((u : ℤ) : ℝ) / A) (((v : ℤ) : ℝ) / B) * G ((u : ℤ), (v : ℤ)) = _
  push_cast
  rfl

private theorem residue_phase_eq {q h V n : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q)
    (u : (ZMod h)ˣ) (hu : (u : ZMod h) = ((V / q.gcd V : ℕ) : ZMod h))
    (hn : n.Coprime h) (a : (ZMod q)ˣ) (p : ℤ × ℤ) :
    ZMod.stdAddChar (-(p.1 : ZMod h) * (p.2 : ZMod h) *
        (((a : ZMod q).val * (V / q.gcd V) * n : ℕ) : ZMod h)⁻¹) =
      ZMod.stdAddChar
        ((↑((-1 : (ZMod h)ˣ) * u⁻¹ * (ZMod.unitsMap hh a)⁻¹) : ZMod h) *
          (↑(p.1 * p.2) : ZMod h) * invResidue n) := by
  let v : (ZMod h)ˣ := ZMod.unitOfCoprime n hn
  have hc : ((ZMod.unitsMap hh a : (ZMod h)ˣ) : ZMod h) =
      ((a : ZMod q).val : ZMod h) :=
    (ZMod.unitsMap_val hh a).trans (ZMod.cast_eq_val (a : ZMod q))
  have he : ((((ZMod.unitsMap hh a) * u * v : (ZMod h)ˣ) : ZMod h)) =
      (((a : ZMod q).val * (V / q.gcd V) * n : ℕ) : ZMod h) := by
    simp only [Units.val_mul, hc, hu, v, ZMod.coe_unitOfCoprime, Nat.cast_mul]
  congr 1
  rw [← he, ZMod.inv_coe_unit, mul_inv_rev, mul_inv_rev]
  simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul]
  rw [← show (↑(v⁻¹) : ZMod h) = invResidue n from rfl]
  ring

/-- Apply complete double Poisson after dividing the short coordinate.
The reduced chart uses the inverse of the lifted numerator and a fixed unit. -/
theorem smoothChart_dual {X q h d₀ d₁ d₂ t₁ t₂ : ℕ} [NeZero q] [NeZero h]
    {b : TwoSmoothBox} (W : ℕ → ℝ → ℝ → ℂ) (a : (ZMod q)ˣ)
    (hd : d₀ ∣ q) (hdiv : h ∣ q) (hh : h = q / q.gcd (d₀ * (d₁ * t₁) * (d₂ * t₂)))
    (hA : 0 < b.left / (d₁ * t₁ : ℕ)) (hB : 0 < b.right / (d₂ * t₂ : ℕ))
    (hW : ∀ n, ContDiff ℝ ∞ (uncurry (W n)))
    (hS : ∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) :
    let V := d₀ * (d₁ * t₁) * (d₂ * t₂)
    let A := b.left / (d₁ * t₁ : ℕ)
    let B := b.right / (d₂ * t₂ : ℕ)
    ∀ (z : (ZMod h)ˣ), (z : ZMod h) = ((V / q.gcd V : ℕ) : ZMod h) →
      smoothChart X b d₀ d₁ d₂ t₁ t₂ W a =
        ∑ n ∈ dividedShort X q h d₀ b,
          b.c (d₀ * n) * (((A * B / h : ℝ) : ℂ) * ∑' p : ℤ × ℤ,
            ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h) *
              ZMod.stdAddChar
                ((↑((-1 : (ZMod h)ˣ) * z⁻¹ * (ZMod.unitsMap hdiv a)⁻¹) : ZMod h) *
                  (↑(p.1 * p.2) : ZMod h) * invResidue n)) := by
  dsimp only
  intro z hz
  let V := d₀ * (d₁ * t₁) * (d₂ * t₂)
  let A := b.left / (d₁ * t₁ : ℕ)
  let B := b.right / (d₂ * t₂ : ℕ)
  have hd₀ : 0 < d₀ := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  have hshort : h ∣ q / d₀ := by
    rw [hh]
    exact ds5_reduced_modulus_dvd hd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  unfold smoothChart
  rw [sum_dividedShort hd₀ hshort]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := (mem_dividedShort hd₀ hshort).mp hn
  have hcompact : HasCompactSupport (uncurry (W (d₀ * n))) := by
    apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc)
    intro p hp
    apply hS
    simpa only [Set.mem_prod, not_and_or] using hp
  have hp := ds5_poisson_exact_gcd a A B (W (d₀ * n)) hd hn'.2 hh hA hB (hW _) hcompact
  dsimp only at hp
  simp_rw [residue_phase_eq hdiv z hz (hn'.2.coprime_dvd_right hshort)] at hp
  rw [← hp]
  let G (p : ℤ × ℤ) := e (((a : ZMod q).val : ℝ) * V * n * (p.1 : ℝ) * (p.2 : ℝ) / q)
  rw [smooth_scaled_lattice_sum hA hB (hS _) G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have he : ZMod.stdAddChar ((a : ZMod q) * ((d₀ * n * d₁ * d₂ * t₁ * t₂ * u * v : ℕ) : ZMod q)) =
      G ((u : ℤ), (v : ℤ)) := by
    calc
      _ = ZMod.stdAddChar (((((a : ZMod q).val * V * n * u * v : ℕ) : ℤ)) : ZMod q) := by
        rw [Int.cast_natCast]
        push_cast
        rw [ZMod.natCast_zmod_val]
        unfold V
        push_cast
        ring
      _ = _ := by
        rw [stdAddChar_int]
        unfold G
        push_cast
        ring
  rw [he]
  ring

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellPoissonLattice
