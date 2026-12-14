import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSModel
import Statements
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- DSFourierDefs -/
section SourceDSFourierDefs

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5Defs, SieveRangeDefs, SieveRange2Defs to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS

open Finset MeasureTheory
open scoped Classical
noncomputable section

def srMu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)
def sr2Eventually (F : ℕ → Prop) : Prop := ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → F X

namespace DS5Plan

def localFourier : Prop :=
  ∀ A ε : ℝ, 0 ≤ A → 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℕ) (μ : Measure ℝ) (g : ℝ → ℂ) (V₀ Δ : ℝ),
      3 ≤ X → Integrable g μ → μ (Set.Icc (x X / 16) (4 * x X))ᶜ = 0 →
      (∫ y, ‖g y‖ ∂μ) ≤ x X ^ A → x X ^ (-A) ≤ V₀ →
      0 < Δ → Δ ≤ 1 →
      (∀ t : ℝ, |t| ≤ x X ^ (2 : ℕ) → ‖∫ y, g y * mellin (y / x X) t ∂μ‖ ≤ V₀) →
      (∫ β in Set.Icc (-Δ) Δ, ‖∫ y, g y * e (β * y) ∂μ‖ ^ 2) ≤
        C * V₀ ^ 2 * x X ^ ε * Δ

def smoothTwist : Prop :=
  DirichletLZerosOnLine → ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ (X q v d : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (useLog : Bool) (D l h t : ℝ),
      3 ≤ X → (q : ℝ) ≤ x X ^ B → 1 ≤ v → (v : ℝ) ≤ x X ^ B →
      1 ≤ d → (d : ℝ) ≤ x X ^ B → 1 / 2 ≤ D → D ≤ l → l ≤ h → h ≤ 2 * D →
      h ≤ x X ^ B → |t| ≤ x X ^ B →
      ‖(∑ n ∈ (Icc 1 ⌊h⌋₊).filter (fun n : ℕ => l < (n : ℝ) ∧ n.Coprime v),
          smooth useLog ((d : ℝ) * n) * χ (n : ZMod q) * mellin ((n : ℝ) / D) t) -
        (if χ = 1 then
          (((Nat.totient (q.lcm v) : ℝ) / q.lcm v : ℝ) : ℂ) *
            (∫ u in l..h, smooth useLog ((d : ℝ) * u) * mellin (u / D) t)
         else 0)‖ ≤ C * Real.sqrt D * x X ^ ε

def lFunctionSubpower : Prop :=
  DirichletLZerosOnLine → ∀ κ ε : ℝ, 0 < κ → κ ≤ 1 / 4 → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      1 / 2 + κ ≤ z.re → z.re ≤ 2 → (χ ≠ 1 ∨ 1 / 10 ≤ ‖z - 1‖) →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((q : ℝ) * (|z.im| + 2)) ^ ε

def deltaQ (X q : ℕ) : ℝ := 2 / ((q : ℝ) * Real.sqrt (x X))

def maskedBox (X : ℕ) (b : TwoSmoothBox) (d v : ℕ × ℕ × ℕ) : ℝ → ℂ :=
  boxSumWith X b fun n u w => d.1 ∣ n ∧ d.2.1 ∣ u ∧ d.2.2 ∣ w ∧
    (n / d.1).Coprime v.1 ∧ (u / d.2.1).Coprime v.2.1 ∧ (w / d.2.2).Coprime v.2.2

def smoothError (X : ℕ) (D : ℝ) (cut : Set ℝ) (useLog : Bool) (d v : ℕ)
    (f : ℝ → ℂ) : ℂ :=
  (∑ n ∈ dyad X D, if (n : ℝ) ∈ cut ∧ d ∣ n ∧ (n / d).Coprime v then
      smooth useLog n * f n else 0) -
  (((Nat.totient v : ℝ) / ((v : ℝ) * d) : ℝ) : ℂ) *
    (∫ u in (Set.Ico D (min (2 * D) (x (Y X))) ∩ cut), smooth useLog u * f u)

def principalError (X q : ℕ) (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ) (β : ℝ) : ℂ :=
  let h := q / q.gcd (d.1 * d.2.1 * d.2.2)
  (((srMu h / Nat.totient h : ℝ) : ℂ)) *
    ∑ n ∈ dyad X b.short,
      if (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1) then
        b.c n * smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1) (fun u =>
          smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2) (fun v =>
            if (n : ℝ) * u * v ∈ b.productCut then e (β * n * u * v) else 0))
      else 0

def principalEstimates : Prop :=
  DirichletLZerosOnLine → ∀ (K ε : ℝ) (family : ℕ → Set TwoSmoothBox),
    1 ≤ K → 0 < ε → HasMaskedTwists family → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q : ℕ) [NeZero q] (d : ℕ × ℕ × ℕ),
        b ∈ family X → FixedBox X b K → q ≤ Q X →
        (d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q) →
        (d.1 : ℝ) ≤ 2 * b.short → (d.2.1 : ℝ) ≤ 2 * b.left → (d.2.2 : ℝ) ≤ 2 * b.right →
        let D := d.1 * d.2.1 * d.2.2
        let h := q / q.gcd D
        let T := maskedBox X b d (q / d.1, q / d.2.1, q / d.2.2)
        ((q : ℝ) * (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q),
          ‖principalError X q b d β‖ ^ 2) ≤
            C * q * deltaQ X q * (x X / D) * (b.short / d.1) /
              (Nat.totient h : ℝ) ^ 2 * x X ^ ε) ∧
        (∀ β : ℝ, |β| ≤ deltaQ X q →
          ‖(∑ a : (ZMod q)ˣ, chart T β a) / (Nat.totient q : ℂ) - principalError X q b d β‖ ≤
            C * x X ^ (1 + ε) / ((q : ℝ) * (1 + x X * |β|)))

def projectedL2 : Prop :=
  DirichletLZerosOnLine → ∀ (K ε : ℝ) (family : ℕ → Set TwoSmoothBox),
    1 ≤ K → 0 < ε → HasMaskedTwists family → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q : ℕ) [NeZero q] (d v : ℕ × ℕ × ℕ),
        b ∈ family X → FixedBox X b K → q ≤ Q X →
        (d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q) →
        (v.1 ∣ q ∧ v.2.1 ∣ q ∧ v.2.2 ∣ q) →
        (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q),
          ∑ a : (ZMod q)ˣ, ‖project (chart (maskedBox X b d v) β) a‖ ^ 2) ≤
            C * q * (x X / (d.1 * d.2.1 * d.2.2 : ℕ)) * deltaQ X q * x X ^ ε

def spectrumMeasure : Prop :=
  ∀ X (A : Finset ℕ) (level : ℝ), 3 ≤ X → A.Nonempty → 0 < level →
    (volume {α ∈ Set.Ico (0 : ℝ) 1 | level * srEta X * m A ≤ ‖srAhat A α‖}).toReal ≤
      1 / ((level * srEta X) ^ 2 * m A)

end DS5Plan

end

end WangDS

end SourceDSFourierDefs

/- DoubleSieve5TypeI2ShellCharts -/
section SourceDoubleSieve5TypeI2ShellCharts

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5TypeI2ShellCharts to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Set MeasureTheory Function DS5Plan
open scoped Classical

noncomputable section

/-- Reduced rational centres, with the integer translates potentially meeting the circle. -/
def wideCentres (X : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  ((Finset.Icc 1 (Q X)) ×ˢ ((Finset.range (Q X)) ×ˢ Finset.Icc (-1 : ℤ) 1)).filter
    fun i => i.2.1 < i.1 ∧ i.2.1.Coprime i.1

def centre (i : ℕ × ℕ × ℤ) : ℝ := (i.2.1 : ℝ) / i.1 + i.2.2

def wideCell (X : ℕ) (R : ℝ) (i : ℕ × ℕ × ℤ) : Set ℝ :=
  {α | |α - centre i| ≤ deltaQ X i.1 ∧ R ≤ (i.1 : ℝ) * (1 + x X * |α - centre i|)}

theorem measurable_wideCell (X : ℕ) (R : ℝ) (i : ℕ × ℕ × ℤ) :
    MeasurableSet (wideCell X R i) := by
  have hf : Measurable (fun α : ℝ => |α - centre i|) := by fun_prop
  have hg : Measurable (fun α : ℝ => (i.1 : ℝ) * (1 + x X * |α - centre i|)) := by fun_prop
  exact (measurableSet_le hf measurable_const).inter (measurableSet_le measurable_const hg)

theorem arcWide_centre {X : ℕ} (hX : 4 ≤ X) {α : ℝ} {d : ArcData}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hd : ArcWide X α d) :
    let i := (d.q, d.num, d.shift)
    i ∈ wideCentres X ∧ α - centre i = d.β := by
  obtain ⟨hq, hqQ, hnum, hcop, hβ, heq⟩ := hd
  have hq₀ : 0 < (d.q : ℝ) := by exact_mod_cast (show 0 < d.q from hq)
  have hq₁ : 1 ≤ (d.q : ℝ) := by exact_mod_cast hq
  have hx : 4 ≤ x X := by unfold x; exact_mod_cast hX
  have hs : 2 ≤ Real.sqrt (x X) := by
    have hh : Real.sqrt 4 ≤ Real.sqrt (x X) := Real.sqrt_le_sqrt hx
    norm_num at hh ⊢
    exact hh
  have hden : 2 ≤ (d.q : ℝ) * Real.sqrt (x X) :=
    (le_mul_of_one_le_left (by linarith only [hs]) hq₁ |> fun h => hs.trans h)
  have hd' : |d.β| ≤ 1 :=
    hβ.trans ((div_le_one (by positivity : 0 < (d.q : ℝ) * Real.sqrt (x X))).mpr hden)
  have hβ' := abs_le.mp hd'
  have hc0 : 0 ≤ (d.num : ℝ) / d.q := by positivity
  have hc1 : (d.num : ℝ) / d.q < 1 := (div_lt_one hq₀).2 (Nat.cast_lt.mpr hnum)
  have hshift : (-1 : ℤ) ≤ d.shift ∧ d.shift ≤ 1 := by
    have hh₁ : (-2 : ℝ) < (d.shift : ℝ) := by linarith only [heq, hα.1, hc1, hβ'.2]
    have hh₂ : (d.shift : ℝ) < 2 := by linarith only [heq, hα.2, hc0, hβ'.1]
    have hj₁ : (-2 : ℤ) < d.shift := by exact_mod_cast hh₁
    have hj₂ : d.shift < (2 : ℤ) := by exact_mod_cast hh₂
    omega
  constructor
  · refine Finset.mem_filter.mpr ⟨?_, hnum, hcop⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq, hqQ⟩,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hnum.trans_le hqQ), Finset.mem_Icc.mpr hshift⟩⟩
  · dsimp [centre]
    linarith only [heq]

theorem spectrum_subset_wideCells {X : ℕ} (hX : 4 ≤ X) {A : Finset ℕ} {level R : ℝ}
    {arc : ℝ → ArcData} (harc : ∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α)) :
    DS5Plan.spectrum X A level R arc ⊆ ⋃ i : wideCentres X, wideCell X R i.val := by
  intro α hα
  have ha := harc α hα.1
  obtain ⟨hi, hβ⟩ := arcWide_centre hX hα.1 ha
  refine Set.mem_iUnion.mpr ⟨⟨((arc α).q, (arc α).num, (arc α).shift), hi⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · rw [hβ]
    exact ha.2.2.2.2.1
  · rw [hβ]
    exact hα.2.2

/-- Reselect charts measurably on the given measurable spectrum. Only membership
in the original spectrum is used, so the original assignment may be arbitrary. -/
theorem spectrum_disjoint_wideCells {X : ℕ} (hX : 4 ≤ X) {A : Finset ℕ} {level R : ℝ}
    {arc : ℝ → ArcData} (harc : ∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α))
    (hs : MeasurableSet (DS5Plan.spectrum X A level R arc)) :
    ∃ U : wideCentres X → Set ℝ,
      (∀ i, MeasurableSet (U i)) ∧ Pairwise (Disjoint on U) ∧
      (⋃ i, U i) = DS5Plan.spectrum X A level R arc ∧ ∀ i, U i ⊆ wideCell X R i.val := by
  let S := DS5Plan.spectrum X A level R arc
  let N := Fintype.card (wideCentres X)
  let E : wideCentres X ≃ Fin N := Fintype.equivFin _
  let F (i : Fin N) := S ∩ wideCell X R (E.symm i).val
  let U : wideCentres X → Set ℝ := fun i => disjointed F (E i)
  have hmf (i : Fin N) : MeasurableSet (F i) := hs.inter (measurable_wideCell _ _ _)
  have hmu (i : Fin N) : MeasurableSet (disjointed F i) := by
    rw [disjointed_eq_inter_compl]
    exact (hmf i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hmf j).compl)
  refine ⟨U, fun i => hmu (E i), fun _ _ h => disjoint_disjointed F (E.injective.ne h), ?_, ?_⟩
  · change (⋃ i, disjointed F (E i)) = S
    rw [E.surjective.iUnion_comp, iUnion_disjointed]
    simp only [F, ← Set.inter_iUnion]
    have he := E.symm.surjective.iUnion_comp (fun i : wideCentres X => wideCell X R i.val)
    rw [he]
    exact inter_eq_left.mpr (spectrum_subset_wideCells hX harc)
  · intro i
    simpa only [U, F, Equiv.symm_apply_apply] using
      (disjointed_subset F (E i)).trans Set.inter_subset_right

/-- The total full-unit chart length. Integrating a full-unit bound of size
C*q over the wide arcs costs at most 4*C. -/
theorem wide_arc_length_sum {X : ℕ} (hX : 1 ≤ X) :
    ∑ q ∈ Finset.Icc 1 (Q X), (q : ℝ) * (2 * deltaQ X q) ≤ 4 := by
  have hx : 0 < x X := by unfold x; exact_mod_cast (show 0 < X from hX)
  have hp := Real.sqrt_pos.mpr hx
  have hcount : ((Finset.Icc 1 (Q X)).card : ℝ) ≤ Real.sqrt (x X) := by
    simpa only [Q, Nat.card_Icc, Nat.add_sub_cancel] using Nat.floor_le hp.le
  calc
    _ = ∑ _q ∈ Finset.Icc 1 (Q X), 4 / Real.sqrt (x X) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by have := (Finset.mem_Icc.mp hq).1; omega)
      unfold deltaQ
      field_simp
      norm_num
    _ = ((Finset.Icc 1 (Q X)).card : ℝ) * (4 / Real.sqrt (x X)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (x X) * (4 / Real.sqrt (x X)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := mul_div_cancel₀ _ hp.ne'

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellCharts
