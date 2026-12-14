import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.Sides
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Units

private alias wangPackAddLeAddLeft := add_le_add_left

/- DSModel -/
section SourceDSModel

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Definitions from Defs, PowerSavingDefs and DoubleSieve5Defs,
   isolated in a new namespace and adapted for the 4.36.0 environment. -/

namespace WangDS

open Finset MeasureTheory
open scoped Classical

noncomputable section

noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

def x (X : ℕ) : ℝ := X
def Y (X : ℕ) : ℕ := 2 * X
def L (X : ℕ) : ℝ := 1 + Real.log (2 * x X)
def m (A : Finset ℕ) : ℝ := A.card
def Q (X : ℕ) : ℕ := ⌊Real.sqrt (x X)⌋₊

namespace DS5Plan

structure TwoSmoothBox where
  short : ℝ
  left : ℝ
  right : ℝ
  nCut : Set ℝ
  vCut : Set ℝ
  wCut : Set ℝ
  productCut : Set ℝ
  leftLog : Bool
  rightLog : Bool
  c : ℕ → ℂ

def smooth (withLog : Bool) (u : ℝ) : ℂ := if withLog then Real.log u else 1

def dyad (X : ℕ) (D : ℝ) : Finset ℕ :=
  (Icc 1 (Y X)).filter fun j => D ≤ (j : ℝ) ∧ (j : ℝ) < 2 * D

def boxSumWith (X : ℕ) (b : TwoSmoothBox) (mask : ℕ → ℕ → ℕ → Prop) (α : ℝ) : ℂ :=
  ∑ n ∈ dyad X b.short, ∑ v ∈ dyad X b.left, ∑ w ∈ dyad X b.right,
    if (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
      ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X ∧ mask n v w then
      b.c n * smooth b.leftLog v * smooth b.rightLog w * e ((n * v * w : ℕ) * α)
    else 0

def boxSum (X : ℕ) (b : TwoSmoothBox) (α : ℝ) : ℂ := boxSumWith X b (fun _ _ _ => True) α

def FixedBox (X : ℕ) (b : TwoSmoothBox) (K : ℝ) : Prop :=
  1 ≤ b.short ∧ 1 ≤ b.left ∧ 1 ≤ b.right ∧
  x X / K ≤ b.short * b.left * b.right ∧ b.short * b.left * b.right ≤ K * x X ∧
  (∃ l h : ℝ, b.nCut = Set.Ioc l h) ∧ (∃ l h : ℝ, b.vCut = Set.Ioc l h) ∧
  (∃ l h : ℝ, b.wCut = Set.Ioc l h) ∧
  (∃ l h : ℝ, x X / 8 ≤ l ∧ h ≤ 2 * x X ∧ b.productCut = Set.Ioc l h)

def mellin (u : ℝ) (t : ℝ) : ℂ := e (t * Real.log u / (2 * Real.pi))

def HasMaskedTwists (family : ℕ → Set TwoSmoothBox) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X (b : TwoSmoothBox),
    3 ≤ X → b ∈ family X →
    (∀ n ∈ dyad X b.short, ‖b.c n‖ ≤ C * x X ^ ε) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (d v : ℕ) (l h t : ℝ),
      q ≤ Q X → χ ≠ 1 → 1 ≤ d → 1 ≤ v → v ≤ Y X → |t| ≤ x X ^ (4 : ℕ) →
      ‖∑ n ∈ (dyad X b.short).filter (fun n =>
          d ∣ n ∧ (n / d).Coprime v ∧ l < (n : ℝ) ∧ (n : ℝ) ≤ h),
          b.c n * χ ((n / d : ℕ) : ZMod q) * mellin ((n : ℝ) / b.short) t‖ ≤
        C * Real.sqrt (b.short / d) * x X ^ ε)

end DS5Plan

end

end WangDS

namespace WangBoxBudget

noncomputable section

open WangDS WangDS.DS5Plan Finset

def twistPhase (t : ℝ) (n : ℕ) : ℂ :=
      Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)

def twistInput (D : ℝ → ℝ) (X : ℕ) (c : ℕ → ℂ) : Prop :=
      (∀ n : ℕ, c n ≠ 0 → 1 ≤ n ∧ n ≤ 2*X) ∧
      ∀ ν : ℝ, 0 < ν →
        (∀ n : ℕ, ‖c n‖ ≤ D ν*(X : ℝ)^ν) ∧
        (∀ (d v q l u : ℕ) [NeZero q] (F t : ℝ) (χ : DirichletCharacter ℂ q),
          0 < d → 0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
          1/2 ≤ F → F ≤ 2*(X : ℝ) → F ≤ (l : ℝ) → (u : ℝ) ≤ 2*F →
          |t| ≤ (X : ℝ)^4 →
          ‖∑ n ∈ (Finset.Icc l u).filter (fun n => 0 < n ∧ n.Coprime v),
            c (d*n)*χ (n : ZMod q)*twistPhase t n‖ ≤ D ν*Real.sqrt F*(X : ℝ)^ν)

def twistFamily (D : ℝ → ℝ) (X : ℕ) : Set TwoSmoothBox :=
  {b | twistInput D X b.c}

end

end WangBoxBudget

end SourceDSModel

/- DSInterval -/
section SourceDSInterval

namespace WangBoxBudget

noncomputable section

open WangDS WangDS.DS5Plan Finset

def twistWindow (X d v : ℕ) (D l h : ℝ) : Finset ℕ :=
  (dyad X D).filter (fun n =>
    d ∣ n ∧ (n/d).Coprime v ∧ l < (n:ℝ) ∧ (n:ℝ) ≤ h)

private theorem twist_window_bounds {X d v n : ℕ} {D l h : ℝ} (hd : 0 < d)
    (hn : n ∈ twistWindow X d v D l h) :
    0 < n / d ∧ D / (d:ℝ) ≤ ((n/d : ℕ) : ℝ) ∧
    ((n/d : ℕ) : ℝ) < 2 * (D / d) ∧ ((n/d : ℕ) : ℝ) ≤ 2*(X:ℝ) := by
  obtain ⟨hdyad,hdiv,_⟩ := mem_filter.mp hn
  obtain ⟨hr,hleft,hright⟩ := mem_filter.mp hdyad
  obtain ⟨h1,h2⟩ := mem_Icc.mp hr
  have hde : ((n/d : ℕ) : ℝ) * d = (n:ℝ) := by exact_mod_cast Nat.div_mul_cancel hdiv
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨Nat.div_pos (Nat.le_of_dvd h1 hdiv) hd, ?_, ?_, ?_⟩
  · rwa [div_le_iff₀ hd', hde]
  · rwa [← mul_div_assoc, lt_div_iff₀ hd', hde]
  · exact_mod_cast ((Nat.div_le_self n d).trans (show n ≤ 2*X from h2))

theorem twist_window_rescale {X d v : ℕ} {D l h : ℝ} (hd : 0 < d)
    (hne : (twistWindow X d v D l h).Nonempty) :
    1/2 ≤ D / d ∧ D / d ≤ 2*(X:ℝ) ∧
    ∃ A B : ℕ, D / d ≤ (A:ℝ) ∧ (B:ℝ) ≤ 2*(D / d) ∧
    twistWindow X d v D l h =
      ((Icc A B).filter fun m => 0 < m ∧ m.Coprime v).image (fun m => d*m) := by
  let s := twistWindow X d v D l h
  let a := s.min' hne
  let b := s.max' hne
  have ha : a ∈ s := min'_mem s hne
  have hb : b ∈ s := max'_mem s hne
  obtain ⟨ha0,ha1,ha2,ha3⟩ := twist_window_bounds hd ha
  have ha0' : (1:ℝ) ≤ ((a/d : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ a / d from ha0)
  refine ⟨by linarith, ha1.trans ha3, a/d, b/d, ha1, (twist_window_bounds hd hb).2.2.1.le, ?_⟩
  have ha' : d * (a/d) = a := Nat.mul_div_cancel' (mem_filter.mp ha).2.1
  have hb' : d * (b/d) = b := Nat.mul_div_cancel' (mem_filter.mp hb).2.1
  ext n
  constructor
  · intro hn
    have hn' : d * (n/d) = n := Nat.mul_div_cancel' (mem_filter.mp hn).2.1
    refine mem_image.mpr ⟨n/d,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,
      (twist_window_bounds hd hn).1,(mem_filter.mp hn).2.2.1⟩,hn'⟩
    · apply Nat.le_of_mul_le_mul_left _ hd
      rw [ha',hn']
      exact min'_le s n hn
    · apply Nat.le_of_mul_le_mul_left _ hd
      rw [hb',hn']
      exact le_max' s n hn
  · intro hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hm',_,hcop⟩ := mem_filter.mp hm
    obtain ⟨hmin,hmax⟩ := mem_Icc.mp hm'
    have h1 : a ≤ d*m := ha'.symm.le.trans (Nat.mul_le_mul_left d hmin)
    have h2 : d*m ≤ b := (Nat.mul_le_mul_left d hmax).trans hb'.le
    have h1' : (a:ℝ) ≤ ((d*m : ℕ):ℝ) := by exact_mod_cast h1
    have h2' : ((d*m : ℕ):ℝ) ≤ b := by exact_mod_cast h2
    obtain ⟨hay, _, _, hal, _⟩ := mem_filter.mp ha
    obtain ⟨hby, _, _, _, hbh⟩ := mem_filter.mp hb
    obtain ⟨haI, haD, _⟩ := mem_filter.mp hay
    obtain ⟨hbI, _, hbD⟩ := mem_filter.mp hby
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp haI).1.trans h1,
      h2.trans (mem_Icc.mp hbI).2⟩, haD.trans h1', h2'.trans_lt hbD⟩, Nat.dvd_mul_right _ _,
      ?_,hal.trans_le h1',h2'.trans hbh⟩
    rw [Nat.mul_div_cancel_left m hd]
    exact hcop

end

end WangBoxBudget

end SourceDSInterval

/- DSTwist -/
section SourceDSTwist

namespace WangBoxBudget

noncomputable section

open WangDS WangDS.DS5Plan Finset

theorem mellin_as_exp (u t : ℝ) :
    mellin u t = Complex.exp (((t * Real.log u : ℝ):ℂ) * Complex.I) := by
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold DS5Plan.mellin e
  push_cast
  congr 1
  field_simp

theorem mellin_norm (u t : ℝ) : ‖mellin u t‖ = 1 := by
  rw [mellin_as_exp, Complex.norm_exp_ofReal_mul_I]

theorem mellin_factor {d m : ℕ} {D : ℝ} (hd : 0 < d) (hD : 0 < D)
    (hm : 0 < m) (t : ℝ) :
    mellin (((d*m : ℕ) : ℝ) / D) t = mellin ((d:ℝ)/D) t * twistPhase (-t) m := by
  have hu : ((d:ℝ)/D) ≠ 0 := by positivity
  have hm' : (m:ℝ) ≠ 0 := by positivity
  unfold twistPhase
  rw [mellin_as_exp, mellin_as_exp, Nat.cast_mul, mul_div_right_comm,
    Real.log_mul hu hm', neg_neg, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem twist_window_sum {X d v q : ℕ} [NeZero q] {D l h : ℝ} (hd : 0 < d)
    (hD : 0 < D) {A B : ℕ}
    (heq : twistWindow X d v D l h =
      ((Icc A B).filter fun m => 0 < m ∧ m.Coprime v).image (fun m => d*m))
    (χ : DirichletCharacter ℂ q) (c : ℕ → ℂ) (t : ℝ) :
    ‖∑ n ∈ twistWindow X d v D l h, c n * χ ((n / d : ℕ) : ZMod q) *
        mellin ((n:ℝ) / D) t‖ =
    ‖∑ n ∈ (Icc A B).filter (fun m => 0 < m ∧ m.Coprime v),
        c (d*n) * χ (n : ZMod q) * twistPhase (-t) n‖ := by
  have hm : ∀ z : ℂ, ‖z‖ = ‖mellin ((d:ℝ)/D) t * z‖ :=
    fun z => by rw [norm_mul, mellin_norm, one_mul]
  rw [heq, sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hd h)]
  conv_rhs => rw [hm, mul_sum]
  refine congrArg norm (sum_congr rfl fun n hn => ?_)
  rw [Nat.mul_div_cancel_left n hd, mellin_factor hd hD (mem_filter.mp hn).2.1, mul_left_comm]

theorem twistFamily_masks (D : ℝ → ℝ) (hD : ∀ ν, 0 < ν → 0 < D ν) :
    HasMaskedTwists (twistFamily D) := by
  intro ε hε
  refine ⟨D ε, hD ε hε, ?_⟩
  intro X b _ hmem
  obtain ⟨hpoint,htwist⟩ := (show twistInput D X b.c from hmem).2 ε hε
  refine ⟨fun n _ => hpoint n, ?_⟩
  intro q hq χ d v l h t hqX hχ hd hv hvX ht
  change ‖∑ n ∈ twistWindow X d v b.short l h, b.c n * χ ((n / d : ℕ) : ZMod q) *
        mellin ((n:ℝ) / b.short) t‖ ≤ D ε * Real.sqrt (b.short/d) * (X:ℝ)^ε
  by_cases hne : (twistWindow X d v b.short l h).Nonempty
  · obtain ⟨hF1,hF2,A,B,hl,hu,heq⟩ := twist_window_rescale hd hne
    have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
    have hb : 0 < b.short := by
      rw [le_div_iff₀ hd0] at hF1
      linarith
    rw [twist_window_sum hd hb heq]
    unfold Q x at hqX
    rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at hqX
    exact htwist d v q A B (b.short/d) (-t) χ hd hv hvX hqX hχ hF1 hF2 hl hu
      (by rw [abs_neg]; exact ht)
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
    have := hD ε hε
    positivity

end

end WangBoxBudget

end SourceDSTwist

/- DSShift -/
section SourceDSShift

namespace WangDS.DoubleSieve5TypeI2Shell

open WangDS.DS5Plan

noncomputable section

/- From DoubleSieve5TypeI2Shell, Droll et al., Apache-2.0.
   Isolated here to use only the necessary interfaces. -/
def RetainedSides (X : ℕ) (b : TwoSmoothBox) (r : ℝ) : Prop :=
  b.left ≤ x X ^ (1 / 2 - 5 * r) ∧ b.right ≤ x X ^ (1 / 2 - 5 * r) ∧
    x X ^ (20 * r) ≤ min b.left b.right

end

end WangDS.DoubleSieve5TypeI2Shell

namespace WangBoxBudget

noncomputable section

open WangDS WangDS.DS5Plan WangDS.DoubleSieve5TypeI2Shell Finset

def shiftScale (D : ℝ) : ℝ := (⌊D⌋₊:ℝ) + 1

def asDroll (c : ℕ → ℂ) (Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout : ℝ)
    (b₁ b₂ : Bool) : TwoSmoothBox where
  short := shiftScale Y
  left := shiftScale D₁
  right := shiftScale D₂
  nCut := Set.Ioc L U
  vCut := Set.Ioc L₁ U₁
  wCut := Set.Ioc L₂ U₂
  productCut := Set.Ioc Lout Uout
  leftLog := b₁
  rightLog := b₂
  c := c

theorem shift_gt (D : ℝ) : D < shiftScale D := Nat.lt_floor_add_one D

theorem shift_le {D : ℝ} (hD : 1 ≤ D) : shiftScale D ≤ 2*D := by
  unfold shiftScale
  linarith [Nat.floor_le (zero_le_one.trans hD)]

theorem shift_ge_one (D : ℝ) : 1 ≤ shiftScale D := by
  unfold shiftScale
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem shift_mono {A B : ℝ} (h : A ≤ B) : shiftScale A ≤ shiftScale B :=
  wangPackAddLeAddLeft (Nat.cast_le.mpr (Nat.floor_mono h)) _

theorem asDroll_fixed {X : ℕ} {Y D₁ D₂ : ℝ} (c : ℕ → ℂ)
    (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (b₁ b₂ : Bool)
    (hY : 1 ≤ Y) (hd₁ : 1 ≤ D₁) (hd₂ : 1 ≤ D₂)
    (hprod : (X:ℝ)/64 ≤ Y * D₁ * D₂) (hprod' : Y * D₁ * D₂ ≤ 2*(X:ℝ))
    (hlo : (X:ℝ)/8 ≤ Lout) (huo : Uout ≤ 2*(X:ℝ)) :
    FixedBox X (asDroll c Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂) 64 := by
  have hy0 := zero_le_one.trans hY
  have hd10 := zero_le_one.trans hd₁
  have hd20 := zero_le_one.trans hd₂
  have hy0' := zero_le_one.trans (shift_ge_one Y)
  have hd10' := zero_le_one.trans (shift_ge_one D₁)
  have hd20' := zero_le_one.trans (shift_ge_one D₂)
  refine ⟨shift_ge_one _, shift_ge_one _, shift_ge_one _, ?_, ?_, ⟨L,U,rfl⟩,
    ⟨L₁,U₁,rfl⟩, ⟨L₂,U₂,rfl⟩, ⟨Lout,Uout,hlo,huo,rfl⟩⟩
  · exact hprod.trans (mul_le_mul
      (mul_le_mul (shift_gt Y).le (shift_gt D₁).le hd10 hy0') (shift_gt D₂).le hd20
        (mul_nonneg hy0' hd10'))
  · have hu : shiftScale Y * shiftScale D₁ * shiftScale D₂ ≤ (2*Y)*(2*D₁)*(2*D₂) :=
      mul_le_mul (mul_le_mul (shift_le hY) (shift_le hd₁) hd10' (by positivity)) (shift_le hd₂)
        hd20' (by positivity)
    change shiftScale Y * shiftScale D₁ * shiftScale D₂ ≤ 64*(X:ℝ)
    linarith [Nat.cast_nonneg (α:=ℝ) X]

theorem asDroll_retained {X : ℕ} {D₁ D₂ a t : ℝ} (c : ℕ → ℂ)
    (Y L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (b₁ b₂ : Bool)
    (hx : (1:ℝ) ≤ X) (h2 : 2 ≤ (X:ℝ)^t) (hD₂ : 1 ≤ D₂)
    (ht : t ≤ a/200) (ha : 0 < a)
    (hD : D₁ ≤ D₂) (hlo : (X:ℝ)^(20*t) ≤ D₁)
    (hhi : D₂ ≤ (X:ℝ)^(1/2-a/4)) :
    RetainedSides X (asDroll c Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂) t := by
  have hh : shiftScale D₂ ≤ (X:ℝ)^(1/2-5*t) := by
    calc
      _ ≤ 2*D₂ := shift_le hD₂
      _ ≤ (X:ℝ)^t * (X:ℝ)^(1/2-a/4) :=
        mul_le_mul h2 hhi (zero_le_one.trans hD₂) (by positivity)
      _ = (X:ℝ)^(t + (1/2-a/4)) := (Real.rpow_add (zero_lt_one.trans_le hx) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hl := hlo.trans (shift_gt D₁).le
  exact ⟨(shift_mono hD).trans hh, hh, le_min hl (hl.trans (shift_mono hD))⟩

theorem mem_dyad_shift {X n : ℕ} {D l u : ℝ}
    (hX : n ≤ 2*X) (hd : 1 ≤ D) (hl : D ≤ l) (hu : u ≤ 2*D)
    (hn : n ∈ indices l u) : n ∈ dyad X (shiftScale D) := by
  obtain ⟨hn0,hnl⟩ := mem_filter.mp hn
  obtain ⟨hn1,hnu⟩ := mem_Icc.mp hn0
  have hD0 : 0 ≤ D := zero_le_one.trans hd
  have hnD := hl.trans_lt hnl
  have hf : ⌊D⌋₊ < n := (Nat.floor_lt hD0).mpr hnD
  have hu0 : 0 ≤ u := le_of_not_gt fun h => by
    have := Nat.floor_of_nonpos h.le
    omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1,hX⟩,?_,?_⟩
  · unfold shiftScale
    exact_mod_cast (show ⌊D⌋₊ + 1 ≤ n from hf)
  · exact ((Nat.cast_le.mpr hnu).trans (Nat.floor_le hu0)).trans_lt
      (hu.trans_lt (mul_lt_mul_of_pos_left (shift_gt D) (by norm_num)))

end

end WangBoxBudget

end SourceDSShift

/- DSArc -/
section SourceDSArc

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Interfaces from PowerSavingDefs, SieveRangeDefs and DoubleSieve5Defs. -/

namespace WangDS

noncomputable section

open Finset MeasureTheory

structure ArcData where
  q : ℕ
  num : ℕ
  β : ℝ
  shift : ℤ

def B (X : ℕ) (d : ArcData) : ℝ := (d.q : ℝ) * (1 + x X * |d.β|)
def srEta (X : ℕ) : ℝ := 1 / L X ^ 5
def srAhat (A : Finset ℕ) (α : ℝ) : ℂ := ∑ n ∈ A, e ((n : ℝ) * α)

namespace DS5Plan

def spectrum (X : ℕ) (A : Finset ℕ) (level R : ℝ) (arc : ℝ → ArcData) : Set ℝ :=
  {α ∈ Set.Ico (0 : ℝ) 1 | level * srEta X * m A ≤ ‖srAhat A α‖ ∧ R ≤ B X (arc α)}

def ArcWide (X : ℕ) (α : ℝ) (d : ArcData) : Prop :=
  1 ≤ d.q ∧ d.q ≤ Q X ∧ d.num < d.q ∧ d.num.Coprime d.q ∧
    |d.β| ≤ 2 / ((d.q : ℝ) * Real.sqrt (x X)) ∧
    α = (d.num : ℝ) / d.q + d.β + d.shift

end DS5Plan

end

end WangDS

end SourceDSArc

/- DSPoissonDefs -/
section SourceDSPoissonDefs

/- Based on A. D. Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Selected definitions and results adapted for compiler version 4.36.0, namespace WangDS. -/

namespace WangDS
open Finset MeasureTheory
open scoped Classical
noncomputable section

namespace ModelMajor
theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_eq_exp_I_mul (x : ℝ) :
    e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold e
  congr 1
  push_cast
  ring

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq_exp_I_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
end ModelMajor

namespace DS5Plan
def invResidue {q : ℕ} (n : ℕ) : ZMod q := (n : ZMod q)⁻¹

def shortDenominators (q : ℕ) (F : ℝ) : Finset ℕ :=
  (Icc ⌈F⌉₊ ⌊8 * F⌋₊).filter fun n => n.Coprime q

def shortNumerators (K : ℕ) : Finset ℤ := Icc (-(K : ℤ)) (K : ℤ)

def shortFractionSum {q : ℕ} [NeZero q] (F : ℝ) (K : ℕ) (c : ℕ → ℤ → ℂ)
    (v : ZMod q) : ℂ :=
  ∑ n ∈ shortDenominators q F, ∑ j ∈ shortNumerators K,
    c n j * ZMod.stdAddChar (v * (j : ZMod q) * invResidue n)

def completeBilinear : Prop :=
  ∀ (q : ℕ) [NeZero q] (c j k : ZMod q), IsUnit c →
    (∑ a : ZMod q, ∑ b : ZMod q, ZMod.stdAddChar (c * a * b + j * a + k * b)) =
      (q : ℂ) * ZMod.stdAddChar (-j * k * c⁻¹)

def ft2 (W : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  ∫ u, ∫ v, W u v * e (-(s * u + t * v))

def project {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  f a - (∑ k : (ZMod q)ˣ, f k) / (Nat.totient q : ℂ)

def chart {q : ℕ} [NeZero q] (T : ℝ → ℂ) (β : ℝ) (a : (ZMod q)ˣ) : ℂ :=
  T (((a : ZMod q).val : ℝ) / q + β)

def smoothChart {q : ℕ} [NeZero q] (X : ℕ) (b : TwoSmoothBox)
    (d₀ d₁ d₂ t₁ t₂ : ℕ) (W : ℕ → ℝ → ℝ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  let A := b.left / (d₁ * t₁ : ℕ)
  let B := b.right / (d₂ * t₂ : ℕ)
  ∑ n ∈ (dyad X b.short).filter (fun n => d₀ ∣ n ∧ (n / d₀).Coprime (q / d₀)),
    ∑ u ∈ Icc 1 ⌊3 * A⌋₊, ∑ v ∈ Icc 1 ⌊3 * B⌋₊,
      b.c n * W n ((u : ℝ) / A) ((v : ℝ) / B) *
        ZMod.stdAddChar ((a : ZMod q) * ((n * d₁ * d₂ * t₁ * t₂ * u * v : ℕ) : ZMod q))

end DS5Plan
end
end WangDS

end SourceDSPoissonDefs
