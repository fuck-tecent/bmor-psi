import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit14
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit34
import Conjectures.Erdos.P408.Unit35
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit48
import Conjectures.Erdos.P408.Unit49
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit50
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit52
import Conjectures.Erdos.P408.Unit53
import Conjectures.Erdos.P408.Unit54
import Conjectures.Erdos.P408.Unit56
import Conjectures.Erdos.P408.Unit57
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
theorem eventually_replacement {C CX alo ahi Dstar g: ℝ} (hC: 0 < C) (hD: 0 < Dstar)
    (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hK : bandThreshold Dstar C ≤ K)
    (hg : 0 < g) :
    ∃ C₂ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j : ℕ,
      ‖cauchySquare x d (2 ^ j) - majorSquare (arcExp Dstar C) x d (2 ^ j)‖ ≤
        C₂ * d.X * 2 ^ j * Real.log x ^ (-(squarePrec Dstar + 1)) := by
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hq₁ : (1 / 2 : ℝ) < 1 := by norm_num
  set A₀ := arcExp Dstar C
  set D₁ := squarePrec Dstar
  obtain ⟨CA, hA⟩ :=
    eventually_square_decomposition (K := K) hCX halo hahi hg (1 / 2) A₀ (D₁ + 2)
  obtain ⟨CB, hB⟩ :=
    eventually_goodness_removal (K := K) (C := C) hq hq₁ hCX halo hahi hg A₀ (D₁ + 2)
  have hM := eventually_detMoment hq hq₁ hC hD hCX halo hahi hK hg
  obtain ⟨CD, hD⟩ :=
    eventually_pairing_of_moment (K := K) (C := C) (CX := CX) (alo := alo) hq hq₁ hahi hg A₀
      (momentPrec Dstar C)
  refine ⟨|CA| + 2 * (|CB| + |CD|), ?_⟩
  filter_upwards [hA, hB, hM, hD, eventually_ge_atTop (Real.exp 1)] with x hA hB hM hD hx
  intro d hd j
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < Real.log x := by linarith
  have hX : 0 < d.X := lt_of_lt_of_le (div_pos hx0 (by linarith)) hd.X_ge
  set L := Real.log x
  have hexp : 4 * C - momentPrec Dstar C = -(D₁ + 2) := by
    simp only [momentPrec, D₁]; ring
  have hP : 0 ≤ L ^ (-(D₁ + 2)) := (rpow_pos_of_pos hL0 _).le
  have hterm : ∀ k : ℕ, ‖((2 : ℂ) ^ k)⁻¹ * rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖ ≤
      (|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2)) := by
    intro k
    have h₁ := hB d hd j k
    have h₂ := hD d hd j k (hM d hd j k)
    rw [hexp] at h₂
    have hUV : 0 ≤ (2 : ℝ) ^ k * 2 ^ j * d.X := by positivity
    have hrow : ‖rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖ ≤
        (|CB| + |CD|) * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) := by
      calc ‖rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖
          = ‖(rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k) - pairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)) +
              pairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖ := by rw [sub_add_cancel]
        _ ≤ ‖rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k) - pairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖ +
              ‖pairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖ := norm_add_le _ _
        _ ≤ CB * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) +
              CD * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) := add_le_add h₁ h₂
        _ ≤ |CB| * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) +
              |CD| * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) := by
          gcongr <;> exact le_abs_self _
        _ = (|CB| + |CD|) * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2)) := by ring
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_two]
    calc ((2 : ℝ) ^ k)⁻¹ * ‖rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖
        ≤ ((2 : ℝ) ^ k)⁻¹ * ((|CB| + |CD|) * ((2 : ℝ) ^ k * 2 ^ j * d.X) * L ^ (-(D₁ + 2))) := by
          gcongr
      _ = (|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2)) := by
          field_simp
  have hS : ‖∑ k ∈ range (⌊L⌋₊ + 1), ((2 : ℂ) ^ k)⁻¹ * rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖ ≤
      2 * L * ((|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2))) := by
    have hfloor : (⌊L⌋₊ : ℝ) + 1 ≤ 2 * L := by
      have := Nat.floor_le hL0.le
      linarith
    calc _ ≤ ∑ k ∈ range (⌊L⌋₊ + 1),
          ‖((2 : ℂ) ^ k)⁻¹ * rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range (⌊L⌋₊ + 1), (|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2)) :=
          sum_le_sum fun k _ => hterm k
      _ = ((⌊L⌋₊ : ℝ) + 1) * ((|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2))) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * L * ((|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2))) := by
          gcongr
  have hLpow : L * L ^ (-(D₁ + 2)) = L ^ (-(D₁ + 1)) := by
    rw [show -(D₁ + 1) = 1 + -(D₁ + 2) by ring, rpow_add hL0, rpow_one]
  have hmono : L ^ (-(D₁ + 2)) ≤ L ^ (-(D₁ + 1)) :=
    rpow_le_rpow_of_exponent_le hL (by linarith)
  set S := ∑ k ∈ range (⌊L⌋₊ + 1), ((2 : ℂ) ^ k)⁻¹ * rowPairing (1 / 2) A₀ x d (2 ^ j) (2 ^ k)
  calc ‖cauchySquare x d (2 ^ j) - majorSquare A₀ x d (2 ^ j)‖
      = ‖(cauchySquare x d (2 ^ j) - majorSquare A₀ x d (2 ^ j) - S) + S‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖cauchySquare x d (2 ^ j) - majorSquare A₀ x d (2 ^ j) - S‖ + ‖S‖ := norm_add_le _ _
    _ ≤ CA * d.X * 2 ^ j * L ^ (-(D₁ + 2)) +
          2 * L * ((|CB| + |CD|) * (d.X * 2 ^ j) * L ^ (-(D₁ + 2))) := add_le_add (hA d hd j) hS
    _ ≤ |CA| * d.X * 2 ^ j * L ^ (-(D₁ + 1)) +
          2 * (|CB| + |CD|) * (d.X * 2 ^ j) * (L * L ^ (-(D₁ + 2))) := by
        have : CA * d.X * 2 ^ j * L ^ (-(D₁ + 2)) ≤ |CA| * d.X * 2 ^ j * L ^ (-(D₁ + 1)) := by
          gcongr
          exact le_abs_self _
        exact add_le_add this (le_of_eq (by ring))
    _ = (|CA| + 2 * (|CB| + |CD|)) * d.X * 2 ^ j * L ^ (-(D₁ + 1)) := by
        rw [hLpow]; ring
end Erdos408.OneSided
end

section
namespace Erdos408
open Filter OneSided
theorem oneSidedTypeII: OneSidedTypeII := by
  intro q C Dstar CX alo ahi hq hq₁ hC hD hCX halo _ hahi
  refine ⟨bandThreshold Dstar C, arcExp Dstar C, freqExp Dstar C, twistExp Dstar C,
    fun K hK g c₄ cG hg => ?_⟩
  obtain ⟨C₂, h₂⟩ := eventually_replacement (K := K) hC hD hCX halo hahi hK hg
  obtain ⟨C₃, h₃⟩ := eventually_majorSquare (K := K) (Dstar := Dstar) (c₄ := c₄) (cG := cG)
    hC hD hCX halo hahi
  obtain ⟨C₁, h₁⟩ := cauchy_reduction (K := K) (Dstar := Dstar) (C := C) (CX := CX) hq hq₁ halo hahi
    ((one_le_bandThreshold hD hC).trans hK) hg (|C₂| + |C₃|)
  refine ⟨C₁, ?_⟩
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop (Real.exp 1)] with x h₁ h₂ h₃ hx
  intro a γ Hm Hn F α β ha hgap hγ hHm hHn hX₁ hX₂ hF hFinv hα hP4 hβ hG
  let d : Data K := ⟨a, γ, Hm, Hn, F, α, β⟩
  have hd : Admissible C CX alo ahi g x d :=
    ⟨ha, hgap, hγ, hHm, hHn, hX₁, hX₂, hF, hFinv, hα, hβ⟩
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hX : 0 < d.X := lt_of_lt_of_le (div_pos hx0 (by linarith)) hd.X_ge
  refine h₁ d hd fun j => ?_
  calc ‖cauchySquare x d (2 ^ j)‖
      = ‖(cauchySquare x d (2 ^ j) - majorSquare (arcExp Dstar C) x d (2 ^ j)) +
          majorSquare (arcExp Dstar C) x d (2 ^ j)‖ := by rw [sub_add_cancel]
    _ ≤ ‖cauchySquare x d (2 ^ j) - majorSquare (arcExp Dstar C) x d (2 ^ j)‖ +
          ‖majorSquare (arcExp Dstar C) x d (2 ^ j)‖ := norm_add_le _ _
    _ ≤ C₂ * d.X * 2 ^ j * Real.log x ^ (-(squarePrec Dstar + 1)) +
          C₃ * d.X * 2 ^ j * Real.log x ^ (-(squarePrec Dstar + 1)) := add_le_add (h₂ d hd j) (h₃ d hd hP4 hG j)
    _ = (C₂ + C₃) * (d.X * 2 ^ j * Real.log x ^ (-(squarePrec Dstar + 1))) := by ring
    _ ≤ (|C₂| + |C₃|) * (d.X * 2 ^ j * Real.log x ^ (-(squarePrec Dstar + 1))) := by
        gcongr <;> exact le_abs_self _
    _ ≤ (|C₂| + |C₃|) * (d.X * 2 ^ j * Real.log x ^ (-squarePrec Dstar)) := by
        gcongr
        linarith
    _ = (|C₂| + |C₃|) * d.X * 2 ^ j * Real.log x ^ (-squarePrec Dstar) := by ring
end Erdos408
end

section
namespace Erdos408.TwoSided
def GroupAdmissible (c₀ C₀ vlo vhi x: ℝ) {ι: Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (big : Finset ι) : Prop :=
  (∀ g h, g ≠ h → Disjoint (P g) (P h)) ∧
  c₀ * Real.log (Real.log x) ≤ (Finset.univ \ big).card ∧
  ((Finset.univ \ big).card : ℝ) ≤ C₀ * Real.log (Real.log x) ∧
  c₀ * Real.log (Real.log x) ≤ big.card ∧ (big.card : ℝ) ≤ C₀ * Real.log (Real.log x) ∧
  (∀ g, vlo ≤ harmonicMass (P g) ∧ harmonicMass (P g) ≤ vhi) ∧
  (∀ g ∉ big, P g ⊆ primesIcc (Real.exp (Real.log x ^ (0.27 : ℝ)))
    (Real.exp (Real.log x ^ (0.36 : ℝ)))) ∧
  (∀ g ∈ big, P g ⊆ primesIcc (Real.exp (Real.log x ^ (0.39 : ℝ)))
    (Real.exp (Real.log x ^ (0.46 : ℝ)))) ∧
  ∀ g ∈ big, ∃ y z : ℝ, P g = primesIcc y z
def InertAdmissible (K₀: ℕ) (CN alo ahi x: ℝ) {r: ℕ} (a: Fin r → ℝ): Prop :=
  (r : ℝ) ≤ K₀ + CN * Real.log (Real.log (Real.log x)) ∧ (∀ i, alo ≤ a i ∧ a i ≤ ahi) ∧
    ∀ i j, i ≠ j → Disjoint (band x (a i)) (band x (a j))
def CoreAdmissible (B₀ x: ℝ) {ι: Type} [Fintype ι] (P: ι → Finset ℕ) (G: ℕ → ℝ) :
    Prop :=
  (∀ n, G n = G (stripPrimes (Finset.univ.biUnion P) n)) ∧
    ∀ n, 0 ≤ G n ∧ G n ≤ Real.log x ^ B₀
def CutoffAdmissible (κ CΨ: ℝ) (M: ℕ → ℝ) (x: ℝ) (Ψ: ℝ → ℝ): Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ ∧ (∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) ∧
    ∀ (k : ℕ) (y : ℝ), |iteratedDeriv k Ψ y| ≤ M k * Real.log (Real.log x) ^ (CΨ * k)
noncomputable def centeredCore (x q : ℝ) {r d : ℕ} (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ)
    (Bc : (Fin d → ℕ) → ℝ) (n : ℕ) : ℝ :=
  markedWeight Finset.univ q (fun i => band x (a i)) n *
    (slotCount x u v Bc n - slotMean x u v Bc)
noncomputable def twoSidedSum (x q q₀ κ : ℝ) {r d : ℕ} (a : Fin r → ℝ)
    (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ) {ι : Type} [Fintype ι]
    (P : ι → Finset ℕ) (G : ℕ → ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊, Ψ (w / x) / w * centeredCore x q a u v Bc w * G (w + 1) *
    markedWeight Finset.univ q₀ P w * markedWeight Finset.univ q₀ P (w + 1)
def unsharedSlots {ι: Type} {J: ℕ} (C: ι → Finset (Fin J)) (g: ι) :
    Finset (Fin (J + 1)) :=
  insert (Fin.last J) ((C g).map Fin.castSuccEmb)
noncomputable def slotLists {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    {M : ℕ} (S : ι → Finset (Fin M)) (n : ℕ) : Finset (ι → Fin M → ℕ) :=
  (Fintype.piFinset fun g => Fintype.piFinset fun i => if i ∈ S g then P g else {1}).filter
    fun p => ∀ g, Set.InjOn (p g) (S g) ∧ ∀ i ∈ S g, p g i ∣ n
noncomputable def markedListWeight {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (q₀ : ℝ) {M : ℕ} (S : ι → Finset (Fin M))
    (b : (ι → Fin M → ℕ) → ℂ) (n : ℕ) : ℂ :=
  ((q₀ ^ ((groupPrimeCount P n : ℤ) - ∑ g, ((S g).card : ℤ)) *
      ∏ g, (harmonicMass (P g))⁻¹ ^ (S g).card : ℝ) : ℂ) * ∑ p ∈ slotLists P S n, b p
noncomputable def strippedComparison (x q₀ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) {J : ℕ} (A B : ι → Finset (Fin J)) (φ φ' ψ ψ' : ℕ → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) : ℂ :=
  ∑ a ∈ auxLabels P (fun g => A g ∪ B g),
    ((∏ g, ∏ i ∈ A g ∪ B g, (harmonicMass (P g) * a g i)⁻¹ : ℝ) : ℂ) *
      φ (slotProduct A a) * φ' (slotProduct B a) *
      ∑ w ∈ Finset.Icc 1 ⌊x ^ 2⌋₊,
        ((Ψ (w / (x * slotProduct (fun g => A g ∪ B g) a)) / w * F w *
            G (w + slotProduct (fun g => A g ∪ B g) a) : ℝ) : ℂ) *
          markedListWeight P q₀ (unsharedSlots fun g => A g ∪ B g)
            (fun p => ψ' (slotProduct B fun g i => p g i.castSucc)) w *
          markedListWeight P q₀ (unsharedSlots fun g => A g ∪ B g)
            (fun p => ψ (slotProduct A fun g i => p g i.castSucc))
            (w + slotProduct (fun g => A g ∪ B g) a)
def ComparisonPattern (m₀: ℕ) {ι: Type} [Fintype ι] (big: Finset ι) {J: ℕ}
    (A B : ι → Finset (Fin J)) (φ φ' ψ ψ' : ℕ → ℂ) (U U' : ℝ) : Prop :=
  (∀ g, Disjoint (A g) (B g) ∧ (A g ∪ B g).card ≤ m₀) ∧ (∀ g ∉ big, A g = ∅ ∧ B g = ∅) ∧
    ((∃ g, (A g).Nonempty) ∧ ∃ g, (B g).Nonempty) ∧
    (∀ n, ‖φ n‖ ≤ 1 ∧ ‖φ' n‖ ≤ 1 ∧ ‖ψ n‖ ≤ 1 ∧ ‖ψ' n‖ ≤ 1) ∧
    (∀ n, φ n ≠ 0 → U ≤ n ∧ n ≤ Real.exp 1 * U) ∧
    ∀ n, φ' n ≠ 0 → U' ≤ n ∧ n ≤ Real.exp 1 * U'
noncomputable def endpointCoeff (x q q₀ : ℝ) {r d : ℕ} (a : Fin r → ℝ)
    (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) {J : ℕ} (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ)
    (ψ₁ : ℝ → ℂ) (Y σ : ℝ) (w : ℕ) : ℂ :=
  ψ₁ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * (centeredCore x q a u v Bc w : ℂ) *
    markedListWeight P q₀ (unsharedSlots C) b w
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
open Filter MeasureTheory
theorem markedWeight_coe_sort (s: Finset (Finset ℕ)) (q: ℝ) (n: ℕ) :
    markedWeight s q id n = markedWeight (Finset.univ : Finset s) q Subtype.val n := by
  unfold markedWeight
  rw [Finset.card_univ, Fintype.card_coe, Finset.sum_coe_sort s fun i => primeCount i n,
    Finset.prod_coe_sort s fun i => (primeCount i n : ℝ) / harmonicMass i]
  rfl
theorem biUnion_coe_sort (s: Finset (Finset ℕ)) :
    s.biUnion id = (Finset.univ : Finset s).biUnion Subtype.val := by
  ext p
  simp
theorem groupAdmissible_coe_sort {c₀ C₀ vlo vhi x: ℝ} {Sg Bg: Finset (Finset ℕ)}
    (hdisj : Disjoint Sg Bg) (hpw : (Sg ∪ Bg : Set (Finset ℕ)).PairwiseDisjoint id)
    (hS₁ : c₀ * Real.log (Real.log x) ≤ Sg.card)
    (hS₂ : (Sg.card : ℝ) ≤ C₀ * Real.log (Real.log x))
    (hB₁ : c₀ * Real.log (Real.log x) ≤ Bg.card)
    (hB₂ : (Bg.card : ℝ) ≤ C₀ * Real.log (Real.log x))
    (hV : ∀ P ∈ Sg ∪ Bg, vlo ≤ harmonicMass P ∧ harmonicMass P ≤ vhi)
    (hSr : ∀ P ∈ Sg, P ⊆ primesIcc (Real.exp (Real.log x ^ (0.27 : ℝ)))
      (Real.exp (Real.log x ^ (0.36 : ℝ))))
    (hBr : ∀ P ∈ Bg, P ⊆ primesIcc (Real.exp (Real.log x ^ (0.39 : ℝ)))
      (Real.exp (Real.log x ^ (0.46 : ℝ))))
    (hBi : ∀ P ∈ Bg, ∃ y z : ℝ, P = primesIcc y z) :
    GroupAdmissible c₀ C₀ vlo vhi x (Subtype.val : ↥(Sg ∪ Bg) → Finset ℕ)
      (Finset.univ.filter fun g => g.1 ∈ Bg) := by
  have hsmall : ((Finset.univ : Finset ↥(Sg ∪ Bg)) \
      Finset.univ.filter fun g => g.1 ∈ Bg).card = Sg.card := by
    refine Finset.card_bij (fun g _ => g.1) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hg
      rcases Finset.mem_union.1 g.2 with h | h
      · exact h
      · exact absurd h hg
    · intro g₁ _ g₂ _ h
      exact Subtype.ext h
    · intro P hP
      refine ⟨⟨P, Finset.mem_union_left _ hP⟩, ?_, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
      exact Finset.disjoint_left.1 hdisj hP
  have hbig : (Finset.univ.filter fun g : ↥(Sg ∪ Bg) => g.1 ∈ Bg).card = Bg.card := by
    refine Finset.card_bij (fun g _ => g.1) ?_ ?_ ?_
    · intro g hg
      exact (Finset.mem_filter.1 hg).2
    · intro g₁ _ g₂ _ h
      exact Subtype.ext h
    · intro P hP
      exact ⟨⟨P, Finset.mem_union_right _ hP⟩, by simpa using hP, rfl⟩
  refine ⟨fun g h hgh => hpw (by rw [← Finset.coe_union]; exact g.2)
      (by rw [← Finset.coe_union]; exact h.2)
      fun h' => hgh (Subtype.ext h'), ?_, ?_, ?_, ?_,
    fun g => hV g.1 g.2, fun g hg => ?_, fun g hg => hBr g.1 (Finset.mem_filter.1 hg).2,
    fun g hg => hBi g.1 (Finset.mem_filter.1 hg).2⟩
  · rw [hsmall]; exact hS₁
  · rw [hsmall]; exact hS₂
  · rw [hbig]; exact hB₁
  · rw [hbig]; exact hB₂
  · have hg' : g.1 ∉ Bg := fun h => hg (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rcases Finset.mem_union.1 g.2 with h | h
    · exact hSr g.1 h
    · exact absurd h hg'
noncomputable def twistedPoly (Y : ℝ) (c : ℕ → ℂ) (h : ℤ) (k : ℕ) (t : ℝ) : ℂ :=
  (Y : ℂ)⁻¹ * ∑ w ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
    c w * Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
      (w : ℂ) ^ ((t : ℂ) * Complex.I)
theorem twistedPoly_sub_add (Y: ℝ) (c₁ c₂ c₃: ℕ → ℂ) (h: ℤ) (k: ℕ) (t: ℝ) :
    twistedPoly Y (fun w => c₁ w - c₂ w + c₃ w) h k t =
      twistedPoly Y c₁ h k t - twistedPoly Y c₂ h k t + twistedPoly Y c₃ h k t := by
  simp only [twistedPoly, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  ring
theorem continuous_norm_twistedPoly_sq {Y: ℝ} (hY: 0 < Y) (c: ℕ → ℂ) (h: ℤ) (k: ℕ) :
    Continuous fun t => ‖twistedPoly Y c h k t‖ ^ 2 := by
  unfold twistedPoly
  refine ((continuous_const.mul (continuous_finsetSum _ fun w hw =>
    continuous_const.mul ?_)).norm).pow 2
  refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
  have hw : 1 ≤ w := le_trans (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hY).ne')
    (Finset.mem_Icc.1 hw).1
  exact_mod_cast (Nat.one_le_iff_ne_zero.1 hw)
theorem integral_norm_twistedPoly_sub_add_le {Y: ℝ} (hY: 0 < Y) (c₁ c₂ c₃: ℕ → ℂ) (h: ℤ)
    (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖twistedPoly Y (fun w => c₁ w - c₂ w + c₃ w) h k t‖ ^ 2 ≤
      3 * ((∫ t in a..b, ‖twistedPoly Y c₁ h k t‖ ^ 2) +
        (∫ t in a..b, ‖twistedPoly Y c₂ h k t‖ ^ 2) +
        ∫ t in a..b, ‖twistedPoly Y c₃ h k t‖ ^ 2) := by
  have hi : ∀ c, IntervalIntegrable (fun t => ‖twistedPoly Y c h k t‖ ^ 2) volume a b :=
    fun c => (continuous_norm_twistedPoly_sq hY c h k).intervalIntegrable a b
  rw [← intervalIntegral.integral_add (hi c₁) (hi c₂),
    ← intervalIntegral.integral_add ((hi c₁).add (hi c₂)) (hi c₃),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (hi _)
    ((((hi c₁).add (hi c₂)).add (hi c₃)).const_mul 3) fun t _ => ?_
  rw [twistedPoly_sub_add]
  have h₁ := norm_nonneg (twistedPoly Y c₁ h k t)
  have h₂ := norm_nonneg (twistedPoly Y c₂ h k t)
  have h₃ := norm_nonneg (twistedPoly Y c₃ h k t)
  have hle : ‖twistedPoly Y c₁ h k t - twistedPoly Y c₂ h k t + twistedPoly Y c₃ h k t‖ ≤
      ‖twistedPoly Y c₁ h k t‖ + ‖twistedPoly Y c₂ h k t‖ + ‖twistedPoly Y c₃ h k t‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  calc ‖twistedPoly Y c₁ h k t - twistedPoly Y c₂ h k t + twistedPoly Y c₃ h k t‖ ^ 2
      ≤ (‖twistedPoly Y c₁ h k t‖ + ‖twistedPoly Y c₂ h k t‖ + ‖twistedPoly Y c₃ h k t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ 3 * (‖twistedPoly Y c₁ h k t‖ ^ 2 + ‖twistedPoly Y c₂ h k t‖ ^ 2 +
          ‖twistedPoly Y c₃ h k t‖ ^ 2) := by
        nlinarith [sq_nonneg (‖twistedPoly Y c₁ h k t‖ - ‖twistedPoly Y c₂ h k t‖),
          sq_nonneg (‖twistedPoly Y c₂ h k t‖ - ‖twistedPoly Y c₃ h k t‖),
          sq_nonneg (‖twistedPoly Y c₁ h k t‖ - ‖twistedPoly Y c₃ h k t‖)]
theorem integral_norm_twistedPoly_sq_mono {Y: ℝ} (hY: 0 < Y) (c: ℕ → ℂ) (h: ℤ) (k: ℕ)
    {a b a' b' : ℝ} (ha : a' ≤ a) (hab : a ≤ b) (hb : b ≤ b') :
    ∫ t in a..b, ‖twistedPoly Y c h k t‖ ^ 2 ≤ ∫ t in a'..b', ‖twistedPoly Y c h k t‖ ^ 2 :=
  intervalIntegral.integral_mono_interval ha hab hb
    (Eventually.of_forall fun t => by positivity)
    ((continuous_norm_twistedPoly_sq hY c h k).intervalIntegrable a' b')
theorem norm_integral_mul_le_of_split {a Φ: ℝ → ℂ} (ha: Integrable a) {R B₁ B₂: ℝ}
    (hB₁ : 0 ≤ B₁) (h₁ : ∀ ξ, |ξ| ≤ R → ‖Φ ξ‖ ≤ B₁)
    (h₂ : ∀ ξ, ‖Φ ξ‖ ≤ B₂) :
    ‖∫ ξ, a ξ * Φ ξ‖ ≤ B₁ * (∫ ξ, ‖a ξ‖) + B₂ * ∫ ξ in {ξ : ℝ | R < |ξ|}, ‖a ξ‖ := by
  have hs : MeasurableSet {ξ : ℝ | R < |ξ|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hi₁ : Integrable fun ξ => B₁ * ‖a ξ‖ := ha.norm.const_mul B₁
  have hi₂ : Integrable ({ξ : ℝ | R < |ξ|}.indicator fun ξ => B₂ * ‖a ξ‖) :=
    (ha.norm.const_mul B₂).indicator hs
  refine (norm_integral_le_of_norm_le (hi₁.add hi₂) (Eventually.of_forall fun ξ => ?_)).trans_eq
    ?_
  · rw [norm_mul]
    by_cases hξ : R < |ξ|
    · rw [Pi.add_apply, Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | R < |ξ|} from hξ)]
      nlinarith [h₂ ξ, norm_nonneg (a ξ), norm_nonneg (Φ ξ)]
    · rw [Pi.add_apply, Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | R < |ξ|} from hξ)]
      nlinarith [h₁ ξ (not_lt.1 hξ), norm_nonneg (a ξ)]
  · rw [integral_add' hi₁ hi₂, integral_indicator hs, integral_const_mul, integral_const_mul]
theorem eventually_logLog_add_pow_le (E₀: ℝ) (n: ℕ) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ Real.log (Real.log x) + E₀ ∧
      (Real.log (Real.log x) + E₀) ^ n ≤ Real.log x := by
  have hT := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hT.eventually_ge_atTop (|E₀| + 1),
    ((Real.tendsto_exp_div_pow_atTop n).comp hT).eventually_ge_atTop (2 ^ n),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x h₁ h₂ hL
  simp only [Function.comp_apply] at h₁ h₂
  set T := Real.log (Real.log x)
  have hT0 : 0 < T := by linarith [abs_nonneg E₀]
  refine ⟨by linarith [neg_abs_le E₀], ?_⟩
  rw [le_div_iff₀ (by positivity)] at h₂
  calc (T + E₀) ^ n ≤ (2 * T) ^ n :=
        pow_le_pow_left₀ (by linarith [neg_abs_le E₀]) (by linarith [le_abs_self E₀]) n
    _ = 2 ^ n * T ^ n := mul_pow _ _ _
    _ ≤ Real.exp T := h₂
    _ = Real.log x := Real.exp_log hL
theorem eventually_exp_neg_margin_le {c: ℝ} (hc: 0 < c) (D: ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (-(c * Real.log x / Real.log (Real.log x) ^ 20)) ≤ Real.log x ^ (-D) := by
  have hT := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hT.eventually_gt_atTop 0,
    ((Real.tendsto_exp_div_pow_atTop 21).comp hT).eventually_ge_atTop ((|D| + 1) / c),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hT0 h₂ hL
  simp only [Function.comp_apply] at hT0 h₂
  rw [Real.rpow_def_of_pos hL, Real.exp_le_exp]
  set T := Real.log (Real.log x)
  rw [Real.exp_log hL, div_le_iff₀ (by positivity)] at h₂
  have h₃ : (|D| + 1) * T ^ 21 ≤ c * Real.log x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h₂
    linarith
  have key : D * T ≤ c * Real.log x / T ^ 20 := by
    rw [le_div_iff₀ (by positivity)]
    have h21 : T ^ 21 = T * T ^ 20 := by ring
    have hT20 : 0 < T ^ 20 := by positivity
    nlinarith [le_abs_self D, mul_pos hT0 hT20]
  linarith
theorem eventually_log_rpow_le_self (r: ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ r ≤ x := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r one_pos).bound one_pos,
    Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hL hx0
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg hL.le r), Real.rpow_one,
    Real.norm_of_nonneg hx0.le, one_mul] at hx
theorem pow_le_rpow_mul_log {K L C: ℝ} (hK: 1 ≤ K) (hL: 0 < L) {n: ℕ}
    (hn : (n : ℝ) ≤ C * Real.log L) : K ^ n ≤ L ^ (C * Real.log K) := by
  rw [← Real.rpow_natCast]
  calc K ^ (n : ℝ) ≤ K ^ (C * Real.log L) := Real.rpow_le_rpow_of_exponent_le hK hn
    _ = L ^ (C * Real.log K) := by
        rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hL]
        ring_nf
section
open Finset
theorem markedWeight_bands_le {q x: ℝ} (hq: 0 < q) (hq₁: q < 1) {r: ℕ} (a: Fin r → ℝ)
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (a i))) (n : ℕ) :
    0 ≤ markedWeight Finset.univ q (fun i => band x (a i)) n ∧
      markedWeight Finset.univ q (fun i => band x (a i)) n ≤ (2 / (1 - q)) ^ r := by
  rw [TypeII.markedWeight_eq_prod hq.ne']
  refine ⟨prod_nonneg fun i _ => TypeII.bandWeight_nonneg hq _ _ _, ?_⟩
  calc ∏ i, bandWeight q x (a i) n ≤ ∏ _i : Fin r, 2 / (1 - q) := by
        refine prod_le_prod₀ (fun i _ => TypeII.bandWeight_nonneg hq _ _ _) fun i _ => ?_
        have hVi := hV i
        calc bandWeight q x (a i) n
            ≤ 1 / ((1 - q) * harmonicMass (band x (a i))) :=
              TypeII.bandWeight_le hq hq₁ _ _ _ (by linarith)
          _ ≤ 2 / (1 - q) := by
              rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
              nlinarith
    _ = (2 / (1 - q)) ^ r := by rw [prod_const, card_univ, Fintype.card_fin]
theorem eventually_markedWeight_band_le (q alo ahi: ℝ) (K₀: ℕ) (CN: ℝ) (hq: 0 < q)
    (hq₁ : q < 1) (halo : 1 / 10 < alo) :
    ∀ᶠ x : ℝ in atTop, ∀ (r : ℕ) (a : Fin r → ℝ), InertAdmissible K₀ CN alo ahi x a →
      ∀ n : ℕ, 0 ≤ markedWeight Finset.univ q (fun i => band x (a i)) n ∧
        markedWeight Finset.univ q (fun i => band x (a i)) n ≤ Real.log x := by
  set ℓ := Real.log (2 / (1 - q)) with hℓ
  have hq2 : 1 < 2 / (1 - q) := by rw [one_lt_div (by linarith)]; linarith
  have hℓ0 : 0 < ℓ := Real.log_pos hq2
  have hT : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlog := Real.isLittleO_log_id_atTop.bound
    (by positivity : (0 : ℝ) < 1 / (2 * (|CN| * ℓ + 1)))
  filter_upwards [hT.eventually hlog, hT.eventually_ge_atTop (2 * K₀ * ℓ + 1),
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    OneSided.eventually_harmonicMass_band halo.le] with x hlx hTK hL hV
  intro r a ha n
  set T := Real.log (Real.log x) with hTdef
  have hT1 : 1 ≤ T := le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) K₀]) hTK
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT1
  rw [Real.norm_of_nonneg hlT, id, Real.norm_of_nonneg (by linarith)] at hlx
  obtain ⟨h₀, h₁⟩ := markedWeight_bands_le hq hq₁ a (fun i => (hV (a i) (ha.2.1 i).1).1) n
  refine ⟨h₀, h₁.trans ?_⟩
  calc (2 / (1 - q)) ^ r = Real.exp (r * ℓ) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ Real.exp T := by
        rw [Real.exp_le_exp]
        have hr : (r : ℝ) ≤ K₀ + |CN| * Real.log T := ha.1.trans (by
          gcongr
          exact le_abs_self CN)
        have h₁ : |CN| * ℓ * Real.log T ≤ T / 2 := by
          have h := mul_le_mul_of_nonneg_left hlx (by positivity : 0 ≤ |CN| * ℓ)
          calc |CN| * ℓ * Real.log T ≤ |CN| * ℓ * (1 / (2 * (|CN| * ℓ + 1)) * T) := h
            _ ≤ T / 2 := by
                rw [← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀
                  (by positivity) (by norm_num)]
                nlinarith [abs_nonneg CN]
        calc (r : ℝ) * ℓ ≤ (K₀ + |CN| * Real.log T) * ℓ := mul_le_mul_of_nonneg_right hr hℓ0.le
          _ = K₀ * ℓ + |CN| * ℓ * Real.log T := by ring
          _ ≤ T := by linarith
    _ = Real.log x := Real.exp_log hL
theorem abs_slotCount_le_of_le_cube {x ε: ℝ} (hx: 1 < x) (hε: 0 < ε) {k: ℕ}
    {u v : Fin (k + 1) → ℝ} (hu : ∀ i, ε ≤ u i) {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, |B Q| ≤ 1)
    {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ x ^ 3) :
    |slotCount x u v B n| ≤ (3 / ε) ^ (k + 1) := by
  have hy : 1 < x ^ (3 / 2 : ℝ) := Real.one_lt_rpow hx (by norm_num)
  have hε' : 0 < 2 * ε / 3 := by positivity
  have hpow : (x ^ (3 / 2 : ℝ)) ^ (2 * ε / 3) = x ^ ε := by
    rw [← Real.rpow_mul (by linarith)]
    congr 1
    ring
  have hsq : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hcard := Sieve.card_primeFactors_gt_le hy hε' hn (by rw [hsq]; exact hnx)
  rw [hpow, show 2 / (2 * ε / 3) = 3 / ε by field_simp] at hcard
  set P := n.primeFactors.filter fun p : ℕ => x ^ ε < (p : ℝ)
  have hsub : (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ n) ⊆
      Fintype.piFinset fun _ => P := by
    intro Q hQ
    obtain ⟨hQ, hdvd⟩ := mem_filter.1 hQ
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨-, hp, hlt⟩ := (Sieve.mem_slotTuples.1 hQ).1 i
    refine mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, (dvd_prod_of_mem _ (mem_univ i)).trans hdvd,
      hn.ne'⟩, lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx.le (hu i)) hlt⟩
  calc |slotCount x u v B n|
      ≤ ∑ Q ∈ (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ n), |B (Fin.init Q)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ Q ∈ (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ n), (1 : ℝ) :=
        sum_le_sum fun _ _ => hB _
    _ ≤ #(Fintype.piFinset fun _ : Fin (k + 1) => P) := by
        rw [sum_const, nsmul_one]
        exact_mod_cast card_le_card hsub
    _ = (#P : ℝ) ^ (k + 1) := by rw [Fintype.card_piFinset]; simp
    _ ≤ (3 / ε) ^ (k + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
theorem eventually_abs_centeredCore_le_log (q alo ahi: ℝ) (K₀: ℕ) (CN c: ℝ) (d: ℕ)
    (hq : 0 < q) (hq₁ : q < 1) (halo : 1 / 10 < alo) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ)
      (Bc : (Fin d → ℕ) → ℝ),
      InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ 3 →
        |centeredCore x q a u v Bc n| ≤ Real.log x := by
  obtain ⟨E, -, hmert⟩ := Sieve.abs_sum_inv_primes_sub_le
  set β := Real.log (2 / (1 - q))
  set N₁ := ⌈β * (K₀ + max CN 0)⌉₊
  have hβ : 0 < β := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hT := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hs := Real.tendsto_log_atTop.comp hT
  filter_upwards [OneSided.eventually_harmonicMass_band halo.le, eventually_ge_atTop 2,
    hs.eventually_ge_atTop 1, hT.eventually_ge_atTop (max (3 / c) (max E 2)),
    eventually_logLog_add_pow_le 0 (N₁ + (21 * (d + 1) + 1))]
    with x hV hx2 hs1 hT2 hpow r a u v Bc ha hslot hB n hn1 hnx
  simp only [Function.comp_apply] at hs1 hT2
  rw [add_zero] at hpow
  set T := Real.log (Real.log x) with hTdef
  set s := Real.log T
  have hT3c : 3 / c ≤ T := (le_max_left _ _).trans hT2
  have hTE : E ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT2
  have hT2' : 2 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT2
  have hT0 : 0 < T := by linarith
  obtain ⟨hW0, hW1⟩ := markedWeight_bands_le hq hq₁ a (fun i => (hV (a i) (ha.2.1 i).1).1) n
  have hW : markedWeight Finset.univ q (fun i => band x (a i)) n ≤ T ^ N₁ := by
    refine hW1.trans ?_
    have hr : (r : ℝ) * β ≤ N₁ * s := by
      have h₁ : (r : ℝ) ≤ (K₀ + max CN 0) * s := by
        have hK : (K₀ : ℝ) ≤ K₀ * s := le_mul_of_one_le_right (Nat.cast_nonneg _) hs1
        nlinarith [ha.1, le_max_left CN 0, le_max_right CN 0]
      have h₂ : β * (K₀ + max CN 0) ≤ N₁ := Nat.le_ceil _
      nlinarith
    calc (2 / (1 - q)) ^ r = Real.exp (r * β) := by
          rw [Real.exp_nat_mul, Real.exp_log (by apply div_pos <;> linarith)]
      _ ≤ Real.exp (N₁ * s) := Real.exp_le_exp.2 hr
      _ = T ^ N₁ := by rw [Real.exp_nat_mul, Real.exp_log hT0]
  have hε : 0 < c / T ^ 20 := by positivity
  have hF : |slotCount x u v Bc n| ≤ T ^ (21 * (d + 1)) := by
    have h := abs_slotCount_le_of_le_cube (v := v) (by linarith) hε hslot.1 hB hn1 hnx
    refine h.trans ?_
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_div_eq_mul_div, div_le_iff₀ hc, pow_succ]
    rw [div_le_iff₀ hc] at hT3c
    nlinarith [pow_pos hT0 20]
  have hC : |slotMean x u v Bc| ≤ T ^ (21 * (d + 1)) := by
    have hv1 : ∑ i, v i ≤ 1 := by
      have h : ∑ i, v i ≤ 1 - c / T ^ 20 := hslot.2
      linarith
    have h1 := Sieve.sum_inv_slotTuples_le (x := x) (by linarith) hv1 (u := u)
    have h2 : ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p ≤ T + E :=
      Sieve.sum_inv_primes_le_logLog hmert hx2 le_rfl
    have h0 : 0 ≤ ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p := sum_nonneg fun _ _ => by positivity
    have h3 : |slotMean x u v Bc| ≤ ∑ Q ∈ slotTuples x u v, 1 / ∏ i, (Q i : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Q _ => ?_)
      have h0 : (0 : ℝ) ≤ ∏ i, (Q i : ℝ) := prod_nonneg fun i _ => Nat.cast_nonneg _
      rw [abs_div, abs_of_nonneg h0]
      exact div_le_div_of_nonneg_right (hB _) h0
    have h21 : 2 * T ≤ T ^ 21 := by
      have h20 : 2 ≤ T ^ 20 := hT2'.trans (le_self_pow₀ (by linarith) (by norm_num))
      rw [pow_succ']
      nlinarith [mul_le_mul_of_nonneg_left h20 hT0.le]
    calc |slotMean x u v Bc| ≤ (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (d + 1) := h3.trans h1
      _ ≤ (2 * T) ^ (d + 1) := pow_le_pow_left₀ h0 (by linarith) _
      _ ≤ (T ^ 21) ^ (d + 1) := pow_le_pow_left₀ (by positivity) h21 _
      _ = T ^ (21 * (d + 1)) := by rw [pow_mul]
  have hΔ : |slotCount x u v Bc n - slotMean x u v Bc| ≤ T ^ (21 * (d + 1) + 1) := by
    rw [pow_succ]
    calc |slotCount x u v Bc n - slotMean x u v Bc|
        ≤ |slotCount x u v Bc n| + |slotMean x u v Bc| := abs_sub _ _
      _ ≤ T ^ (21 * (d + 1)) * T := by nlinarith [pow_pos hT0 (21 * (d + 1))]
  unfold centeredCore
  rw [abs_mul, abs_of_nonneg hW0]
  calc markedWeight Finset.univ q (fun i => band x (a i)) n *
        |slotCount x u v Bc n - slotMean x u v Bc|
      ≤ T ^ N₁ * T ^ (21 * (d + 1) + 1) := mul_le_mul hW hΔ (abs_nonneg _) (by positivity)
    _ = T ^ (N₁ + (21 * (d + 1) + 1)) := (pow_add _ _ _).symm
    _ ≤ Real.log x := hpow.2
theorem card_slotLists_le {ι: Type} [Fintype ι] [DecidableEq ι] (P: ι → Finset ℕ) {M: ℕ}
    (S : ι → Finset (Fin M)) (n : ℕ) :
    #(slotLists P S n) ≤ ∏ g, primeCount (P g) n ^ #(S g) := by
  calc #(slotLists P S n)
      ≤ #(Fintype.piFinset fun g => Fintype.piFinset fun i =>
          if i ∈ S g then (P g).filter (· ∣ n) else {1}) := by
        refine card_le_card fun p hp => ?_
        obtain ⟨hmem, hp⟩ := mem_filter.1 hp
        rw [Fintype.mem_piFinset] at hmem ⊢
        intro g
        have hg := Fintype.mem_piFinset.1 (hmem g)
        rw [Fintype.mem_piFinset]
        intro i
        have hi := hg i
        split_ifs at hi ⊢ with h
        · exact mem_filter.2 ⟨hi, (hp g).2 i h⟩
        · exact hi
    _ = ∏ g, primeCount (P g) n ^ #(S g) := by
        rw [Fintype.card_piFinset]
        refine prod_congr rfl fun g _ => ?_
        rw [Fintype.card_piFinset]
        rw [show (∏ i, #(if i ∈ S g then (P g).filter (· ∣ n) else {1})) =
            ∏ i, if i ∈ S g then primeCount (P g) n else 1 from
          prod_congr rfl fun i _ => by split_ifs <;> simp [primeCount]]
        rw [Fintype.prod_ite_mem, prod_const]
theorem exists_markedListWeight_factor_le {q₀ vlo: ℝ} (hq₀: 0 < q₀) (hq₀₁: q₀ < 1)
    (hvlo : 0 < vlo) (m₀ : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z t : ℕ, t ≤ m₀ + 1 → ∀ V : ℝ, vlo ≤ V →
      q₀ ^ ((z : ℤ) - t) * (z : ℝ) ^ t * V⁻¹ ^ t ≤ K := by
  obtain ⟨B, hB⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (m₀ + 1)
    (by rw [abs_of_pos hq₀]; exact hq₀₁)).bddAbove_range
  set β := q₀⁻¹ * max 1 vlo⁻¹ with hβ
  have hβ1 : 1 ≤ β := one_le_mul_of_one_le_of_one_le (one_le_inv₀ hq₀ |>.2 hq₀₁.le)
    (le_max_left _ _)
  refine ⟨(1 + max B 0) * β ^ (m₀ + 1),
    one_le_mul_of_one_le_of_one_le (by linarith [le_max_right B 0]) (one_le_pow₀ hβ1),
    fun z t ht V hV => ?_⟩
  have hV0 : 0 < V := hvlo.trans_le hV
  have hz : (z : ℝ) ^ t * q₀ ^ z ≤ 1 + max B 0 := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · rw [pow_zero, mul_one, Nat.cast_zero]
      linarith [pow_le_one₀ (le_refl (0 : ℝ)) zero_le_one (n := t), le_max_right B 0]
    · have h₁ : (z : ℝ) ^ t ≤ (z : ℝ) ^ (m₀ + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast hz) ht
      have h₂ : (z : ℝ) ^ (m₀ + 1) * q₀ ^ z ≤ B := hB ⟨z, rfl⟩
      nlinarith [pow_pos hq₀ z, le_max_left B 0]
  have hq : (q₀⁻¹ * V⁻¹) ^ t ≤ β ^ (m₀ + 1) := by
    have h₁ : q₀⁻¹ * V⁻¹ ≤ β := by
      refine mul_le_mul_of_nonneg_left ((inv_anti₀ hvlo hV).trans (le_max_right _ _))
        (inv_nonneg.2 hq₀.le)
    calc (q₀⁻¹ * V⁻¹) ^ t ≤ β ^ t := pow_le_pow_left₀ (by positivity) h₁ t
      _ ≤ β ^ (m₀ + 1) := pow_le_pow_right₀ hβ1 ht
  have hsplit : q₀ ^ ((z : ℤ) - t) * (z : ℝ) ^ t * V⁻¹ ^ t =
      ((z : ℝ) ^ t * q₀ ^ z) * (q₀⁻¹ * V⁻¹) ^ t := by
    rw [zpow_sub₀ hq₀.ne', zpow_natCast, zpow_natCast]
    ring
  rw [hsplit]
  exact mul_le_mul hz hq (by positivity) (by linarith [le_max_right B 0])
theorem exists_norm_markedListWeight_le_pow {q₀ vlo: ℝ} (hq₀: 0 < q₀) (hq₀₁: q₀ < 1)
    (hvlo : 0 < vlo) (m₀ : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ),
      (∀ g, vlo ≤ harmonicMass (P g)) → ∀ (M : ℕ) (S : ι → Finset (Fin M))
        (b : (ι → Fin M → ℕ) → ℂ), (∀ g, (S g).card ≤ m₀ + 1) → (∀ p, ‖b p‖ ≤ 1) →
        ∀ n : ℕ, ‖markedListWeight P q₀ S b n‖ ≤ K ^ Fintype.card ι := by
  obtain ⟨K, hK1, hK⟩ := exists_markedListWeight_factor_le hq₀ hq₀₁ hvlo m₀
  refine ⟨K, hK1, fun {ι} _ _ P hV M S b hS hb n => ?_⟩
  set ω : ι → ℕ := fun g => primeCount (P g) n with hω
  have hcard : ((slotLists P S n).card : ℝ) ≤ ∏ g, (ω g : ℝ) ^ (S g).card := by
    exact_mod_cast card_slotLists_le P S n
  have hexp : ((groupPrimeCount P n : ℤ) - ∑ g, ((S g).card : ℤ)) =
      ∑ g, ((ω g : ℤ) - (S g).card) := by
    rw [sum_sub_distrib]
    unfold groupPrimeCount
    push_cast
    rfl
  have hpos : 0 ≤ q₀ ^ ((groupPrimeCount P n : ℤ) - ∑ g, ((S g).card : ℤ)) *
      ∏ g, (harmonicMass (P g))⁻¹ ^ (S g).card := by
    have : ∀ g, 0 ≤ (harmonicMass (P g))⁻¹ := fun g =>
      inv_nonneg.2 (hvlo.le.trans (hV g))
    exact mul_nonneg (zpow_nonneg hq₀.le _) (prod_nonneg fun g _ => pow_nonneg (this g) _)
  unfold markedListWeight
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
  calc _ ≤ (q₀ ^ ((groupPrimeCount P n : ℤ) - ∑ g, ((S g).card : ℤ)) *
        ∏ g, (harmonicMass (P g))⁻¹ ^ (S g).card) * ∏ g, (ω g : ℝ) ^ (S g).card := by
        refine mul_le_mul_of_nonneg_left ?_ hpos
        refine (norm_sum_le _ _).trans ?_
        refine (sum_le_sum fun p _ => hb p).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact hcard
    _ = ∏ g, (q₀ ^ ((ω g : ℤ) - (S g).card) * (ω g : ℝ) ^ (S g).card *
        (harmonicMass (P g))⁻¹ ^ (S g).card) := by
        rw [hexp, ← TypeII.prod_zpow_eq _ hq₀.ne', prod_mul_distrib, prod_mul_distrib]
        ring
    _ ≤ ∏ _g : ι, K := by
        refine prod_le_prod₀ (fun g _ => ?_) fun g _ =>
          hK (ω g) (S g).card (hS g) _ (hV g)
        have : 0 ≤ (harmonicMass (P g))⁻¹ := inv_nonneg.2 (hvlo.le.trans (hV g))
        positivity
    _ = K ^ Fintype.card ι := by rw [prod_const, card_univ]
theorem exists_norm_markedListWeight_le_rpow (q₀ c₀ C₀ vlo vhi: ℝ) (hq₀: 0 < q₀)
    (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo) (m₀ : ℕ) :
    ∃ CW : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (M : ℕ) (S : ι → Finset (Fin M)) (b : (ι → Fin M → ℕ) → ℂ),
          (∀ g, (S g).card ≤ m₀ + 1) → (∀ p, ‖b p‖ ≤ 1) →
          ∀ n : ℕ, ‖markedListWeight P q₀ S b n‖ ≤ Real.log x ^ CW := by
  obtain ⟨K, hK1, hK⟩ := exists_norm_markedListWeight_le_pow hq₀ hq₀₁ hvlo m₀
  refine ⟨2 * |C₀| * Real.log K, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0]
    with x hL hT
  simp only [Function.comp_apply] at hT
  intro ι _ _ P big hadm M S b hS hb n
  have hcard : (Fintype.card ι : ℝ) ≤ 2 * |C₀| * Real.log (Real.log x) := by
    have h := card_sdiff_add_card_eq_card (subset_univ big)
    rw [card_univ] at h
    rw [← h]
    push_cast
    have h₁ := hadm.2.2.1
    have h₂ := hadm.2.2.2.2.1
    nlinarith [le_abs_self C₀]
  exact (hK P (fun g => (hadm.2.2.2.2.2.1 g).1) M S b hS hb n).trans
    (pow_le_rpow_mul_log hK1 hL hcard)
theorem markedWeight_congr {κ: Type*} (s: Finset κ) (q: ℝ) (G: κ → Finset ℕ) {m n: ℕ}
    (h : ∀ i ∈ s, ∀ p ∈ G i, p ∣ m ↔ p ∣ n) :
    markedWeight s q G m = markedWeight s q G n := by
  have hc : ∀ i ∈ s, primeCount (G i) m = primeCount (G i) n := fun i hi =>
    Sieve.primeCount_congr (h i hi)
  unfold markedWeight
  rw [sum_congr rfl hc, prod_congr rfl fun i hi => by rw [hc i hi]]
theorem markedListWeight_congr {ι: Type} [Fintype ι] [DecidableEq ι] {P: ι → Finset ℕ}
    (q₀ : ℝ) {M : ℕ} (S : ι → Finset (Fin M)) (b : (ι → Fin M → ℕ) → ℂ) {m n : ℕ}
    (h : ∀ g, ∀ p ∈ P g, p ∣ m ↔ p ∣ n) :
    markedListWeight P q₀ S b m = markedListWeight P q₀ S b n := by
  have hc : groupPrimeCount P m = groupPrimeCount P n := by
    unfold groupPrimeCount
    exact sum_congr rfl fun g _ => Sieve.primeCount_congr (h g)
  have hl : slotLists P S m = slotLists P S n := by
    unfold slotLists
    refine filter_congr fun p hp => ?_
    have hmem : ∀ g, ∀ i ∈ S g, p g i ∈ P g := by
      intro g i hi
      have := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hp g) i
      rwa [ite_eq_left hi] at this
    exact forall_congr' fun g => and_congr Iff.rfl
      (forall₂_congr fun i hi => h g _ (hmem g i hi))
  unfold markedListWeight
  rw [hc, hl]
theorem card_unsharedSlots {ι: Type} {J: ℕ} (C: ι → Finset (Fin J)) (g: ι) :
    (unsharedSlots C g).card = (C g).card + 1 := by
  rw [unsharedSlots, card_insert_of_notMem, card_map]
  simp [Fin.castSucc_ne_last]
theorem mem_auxLabels {ι: Type} [Fintype ι] [DecidableEq ι] {P: ι → Finset ℕ} {J: ℕ}
    {C : ι → Finset (Fin J)} {l : ι → Fin J → ℕ} :
    l ∈ auxLabels P C ↔ ∀ g i, l g i ∈ if i ∈ C g then P g else {1} := by
  simp only [auxLabels, Fintype.mem_piFinset]
noncomputable def labelMass {ι : Type} [Fintype ι] (P : ι → Finset ℕ) {J : ℕ}
    (C : ι → Finset (Fin J)) (a : ι → Fin J → ℕ) : ℝ :=
  ∏ g, ∏ i ∈ C g, (harmonicMass (P g) * a g i)⁻¹
theorem labelMass_nonneg {ι: Type} [Fintype ι] (P: ι → Finset ℕ) {J: ℕ}
    (C : ι → Finset (Fin J)) (a : ι → Fin J → ℕ) : 0 ≤ labelMass P C a := by
  unfold labelMass harmonicMass
  refine prod_nonneg fun g _ => prod_nonneg fun i _ => inv_nonneg.2 (mul_nonneg ?_ ?_)
  · exact sum_nonneg fun p _ => by positivity
  · exact Nat.cast_nonneg _
theorem sum_labelMass {ι: Type} [Fintype ι] [DecidableEq ι] {P: ι → Finset ℕ}
    (hV : ∀ g, harmonicMass (P g) ≠ 0) {J : ℕ} (C : ι → Finset (Fin J)) :
    ∑ a ∈ auxLabels P C, labelMass P C a = 1 := by
  unfold auxLabels labelMass
  have hslot : ∀ g (y : Fin J → ℕ), ∏ i ∈ C g, (harmonicMass (P g) * y i)⁻¹ =
      ∏ i, if i ∈ C g then (harmonicMass (P g) * y i)⁻¹ else 1 := fun g y => by
    rw [prod_ite_mem, univ_inter]
  simp_rw [hslot]
  rw [← prod_univ_sum (fun g => Fintype.piFinset fun i => if i ∈ C g then P g else {1})
    (fun g y => ∏ i, if i ∈ C g then (harmonicMass (P g) * y i)⁻¹ else 1)]
  refine prod_eq_one fun g _ => ?_
  rw [← prod_univ_sum (fun i => if i ∈ C g then P g else {1})
    (fun i p => if i ∈ C g then (harmonicMass (P g) * p)⁻¹ else 1)]
  refine prod_eq_one fun i _ => ?_
  split_ifs with hi
  · simp_rw [mul_inv, ← mul_sum]
    rw [show ∑ p ∈ P g, ((p : ℕ) : ℝ)⁻¹ = harmonicMass (P g) by simp [harmonicMass]]
    exact inv_mul_cancel₀ (hV g)
  · simp
theorem prime_of_groupAdmissible {c₀ C₀ vlo vhi x: ℝ} {ι: Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Finset ℕ} {big : Finset ι} (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big) {g : ι}
    {p : ℕ} (hp : p ∈ P g) : p.Prime := by
  by_cases hg : g ∈ big
  · exact (mem_filter.1 (hadm.2.2.2.2.2.2.2.1 g hg hp)).2
  · exact (mem_filter.1 (hadm.2.2.2.2.2.2.1 g hg hp)).2
theorem slotProduct_pos {c₀ C₀ vlo vhi x: ℝ} {ι: Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Finset ℕ} {big : Finset ι} (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big) {J : ℕ}
    {C : ι → Finset (Fin J)} {l : ι → Fin J → ℕ} (hl : l ∈ auxLabels P C)
    (S : ι → Finset (Fin J)) : 0 < slotProduct S l := by
  rw [mem_auxLabels] at hl
  refine prod_pos fun g _ => prod_pos fun i _ => ?_
  have := hl g i
  split_ifs at this with hi
  · exact (prime_of_groupAdmissible hadm this).pos
  · rw [mem_singleton.1 this]
    exact one_pos
theorem slotProduct_union {ι: Type} [Fintype ι] {J: ℕ} {A B: ι → Finset (Fin J)}
    (hAB : ∀ g, Disjoint (A g) (B g)) (l : ι → Fin J → ℕ) :
    slotProduct (fun g => A g ∪ B g) l = slotProduct A l * slotProduct B l := by
  simp only [slotProduct, prod_union (hAB _), prod_mul_distrib]
theorem continuous_sum_cpow {s: Finset ℕ} (hs: ∀ n ∈ s, n ≠ 0) (c: ℕ → ℂ) :
    Continuous fun t : ℝ => ∑ n ∈ s, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I) :=
  continuous_finsetSum _ fun n hn => continuous_const.mul
    (Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hs n hn)))
theorem integrable_mul_cpow {a: ℝ → ℂ} (ha: Integrable a) {y: ℝ} (hy: 0 < y) :
    Integrable fun ξ : ℝ => a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  refine ha.mul_bdd (c := 1)
    ((Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hy.ne'))).aestronglyMeasurable)
    (ae_of_all _ fun ξ => ?_)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp
theorem integral_norm_sum_sq_le {ι: Type*} (M: Finset ι) (γ: ι → ℂ)
    (hγ : ∀ m ∈ M, ‖γ m‖ ≤ 1) (J : ι → ℝ → ℂ) (hJ : ∀ m ∈ M, Continuous (J m)) {t₁ t₂ : ℝ}
    (h₁₂ : t₁ ≤ t₂) :
    ∫ t in t₁..t₂, ‖∑ m ∈ M, γ m * J m t‖ ^ 2 ≤
      #M * ∑ m ∈ M, ∫ t in t₁..t₂, ‖J m t‖ ^ 2 := by
  have hc : Continuous fun t => ‖∑ m ∈ M, γ m * J m t‖ ^ 2 :=
    ((continuous_finsetSum _ fun m hm => continuous_const.mul (hJ m hm)).norm).pow 2
  have hc' : ∀ m ∈ M, Continuous fun t => ‖J m t‖ ^ 2 := fun m hm => ((hJ m hm).norm).pow 2
  have hpt : ∀ t, ‖∑ m ∈ M, γ m * J m t‖ ^ 2 ≤ #M * ∑ m ∈ M, ‖J m t‖ ^ 2 := by
    intro t
    have h₁ : ‖∑ m ∈ M, γ m * J m t‖ ≤ ∑ m ∈ M, ‖J m t‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hγ m hm)
    calc ‖∑ m ∈ M, γ m * J m t‖ ^ 2 ≤ (∑ m ∈ M, ‖J m t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      _ ≤ #M * ∑ m ∈ M, ‖J m t‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  calc ∫ t in t₁..t₂, ‖∑ m ∈ M, γ m * J m t‖ ^ 2
      ≤ ∫ t in t₁..t₂, (#M : ℝ) * ∑ m ∈ M, ‖J m t‖ ^ 2 :=
        intervalIntegral.integral_mono_on h₁₂ (hc.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_finsetSum _ hc')).intervalIntegrable _ _)
          fun t _ => hpt t
    _ = #M * ∑ m ∈ M, ∫ t in t₁..t₂, ‖J m t‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          fun m hm => (hc' m hm).intervalIntegrable _ _]
end
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided.Arcs
open MeasureTheory
open Erdos821.Blueprint.Analytic (e dp mellin sqNorm)
open Erdos821.P5Core (localAdditivePolynomial integerAdditivePolynomial)
private theorem localAdditivePolynomial_eq_int (s: Finset ℕ) (a: ℕ → ℂ) (θ: ℝ) :
    localAdditivePolynomial s a θ =
      integerAdditivePolynomial (s.map Nat.castEmbedding) (fun z => a z.toNat) θ := by
  simp [localAdditivePolynomial, integerAdditivePolynomial, Finset.sum_map]
theorem continuous_localAdditivePolynomial (s: Finset ℕ) (a: ℕ → ℂ) :
    Continuous (localAdditivePolynomial s a) := by
  unfold localAdditivePolynomial Erdos821.Blueprint.Analytic.e
  fun_prop
theorem integral_norm_localAdditivePolynomial_sq (s: Finset ℕ) (a: ℕ → ℂ) :
    ∫ θ in (0 : ℝ)..1, ‖localAdditivePolynomial s a θ‖ ^ 2 = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  simp_rw [localAdditivePolynomial_eq_int]
  rw [Erdos821.P5Core.FourierArcTask_proof.2.1, Finset.sum_map]
  simp
private theorem integral_star_mul_mul_e (s s' : Finset ℕ) (f g: ℕ → ℂ) (d: ℕ) :
    ∫ θ in (0 : ℝ)..1, star (localAdditivePolynomial s (fun n => star (f n)) θ) *
        localAdditivePolynomial s' g θ * e (-θ * d) =
      ∑ n ∈ s, if n + d ∈ s' then f n * g (n + d) else 0 := by
  simp_rw [localAdditivePolynomial_eq_int]
  have h := Erdos821.P5Core.FourierArcTask_proof.1 (s.map Nat.castEmbedding)
    (s'.map Nat.castEmbedding) (fun z => star (f z.toNat)) (fun z => g z.toNat) d
  simp only [Int.cast_natCast] at h
  rw [← h, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.toNat_natCast, star_star]
  have hc : ∀ m : ℕ, ((m : ℤ) = (n : ℤ) + (d : ℤ)) ↔ m = n + d := fun m => by omega
  simp only [hc]
  rw [Finset.sum_ite_eq']
theorem integral_star_mul_mul_sum {Λ: Type*} (Ls: Finset Λ) (c: Λ → ℂ) (D: Λ → ℕ)
    (s s' : Finset ℕ) (f g : ℕ → ℂ) (hD : ∀ l ∈ Ls, c l ≠ 0 → ∀ n ∈ s, n + D l ∈ s') :
    ∫ θ in (0 : ℝ)..1, star (localAdditivePolynomial s (fun n => star (f n)) θ) *
        localAdditivePolynomial s' g θ * ∑ l ∈ Ls, c l * e (-θ * D l) =
      ∑ l ∈ Ls, c l * ∑ n ∈ s, f n * g (n + D l) := by
  have hi : ∀ l ∈ Ls, IntervalIntegrable (fun θ => c l *
      (star (localAdditivePolynomial s (fun n => star (f n)) θ) *
        localAdditivePolynomial s' g θ * e (-θ * D l))) volume 0 1 := fun l _ =>
    Continuous.intervalIntegrable (by
      have := continuous_localAdditivePolynomial s fun n => star (f n)
      have := continuous_localAdditivePolynomial s' g
      unfold Erdos821.Blueprint.Analytic.e
      fun_prop) _ _
  have hcongr : ∫ θ in (0 : ℝ)..1, star (localAdditivePolynomial s (fun n => star (f n)) θ) *
        localAdditivePolynomial s' g θ * ∑ l ∈ Ls, c l * e (-θ * D l) =
      ∫ θ in (0 : ℝ)..1, ∑ l ∈ Ls, c l *
        (star (localAdditivePolynomial s (fun n => star (f n)) θ) *
          localAdditivePolynomial s' g θ * e (-θ * D l)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hcongr, intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [intervalIntegral.integral_const_mul, integral_star_mul_mul_e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hc : c l = 0
  · simp [hc]
  · rw [ite_eq_left (hD l hl hc n hn)]
theorem norm_e (t: ℝ): ‖e t‖ = 1 := by
  rw [e, show 2 * (Real.pi : ℂ) * t * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
private theorem star_natCast_cpow {n: ℕ} (hn: n ≠ 0) (t: ℝ) :
    star ((n : ℂ) ^ ((t : ℂ) * Complex.I)) = (n : ℂ) ^ (((-t : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.natCast_log, Complex.star_def,
    ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring_nf
private theorem natCast_cpow_eq_mellin {n: ℕ} (hn: n ≠ 0) (t: ℝ) :
    (n : ℂ) ^ ((t : ℂ) * Complex.I) = mellin n t := by
  unfold Erdos821.Blueprint.Analytic.mellin
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.natCast_log]
  ring_nf
set_option maxHeartbeats 800000 in
theorem norm_sum_star_mul_cpow {Y: ℝ} (hY: 0 < Y) (f: ℕ → ℂ) (u: ℤ) (r: ℕ) (t: ℝ) :
    ‖∑ n ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
        star (f n) * e ((u : ℝ) / r * n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ =
      Y * ‖twistedPoly Y f (-u) r (-t)‖ := by
  rw [twistedPoly, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le,
    mul_inv_cancel_left₀ hY.ne', ← norm_star, star_sum]
  apply congrArg (fun z : ℂ => ‖z‖)
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (Nat.ceil_pos.2 hY) (Finset.mem_Icc.1 hn).1).ne'
  rw [star_mul', star_mul', star_star, star_natCast_cpow hn0, Erdos821.P5FourierArcProof.star_e,
    e]
  congr 2
  push_cast
  ring_nf
set_option maxHeartbeats 800000 in
theorem exists_integral_norm_localAdditivePolynomial_le (j: ℕ) (hj: 4 ≤ j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y H T₀ c : ℝ) (s : Finset ℕ) (a : ℕ → ℂ),
      10 ≤ Y → 1 ≤ H → H ≤ Y / 10 → (∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      2 * Y ≤ T₀ * H →
      ∫ θ in (c - 1 / H)..(c + 1 / H), ‖localAdditivePolynomial s a θ‖ ^ 2 ≤
        K / Y * (∫ t in (-T₀)..T₀,
          ‖∑ n ∈ s, a n * e (c * n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) +
        K * ((1 + T₀ * H / (2 * Y)) ^ (j - 4))⁻¹ * (1 / H + 2 * Real.log (4 * Y)) *
          ∑ n ∈ s, ‖a n‖ ^ 2 +
        K * (H / Y) ^ 2 * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  obtain ⟨K₃, hK₃, hLME⟩ := Erdos821.P5Core.LocalMellinEnergyTask_proof j (by omega)
  obtain ⟨KW, hKW, hWMV⟩ := Erdos821.P5Marked.weighted_mean_value
  refine ⟨K₃ * (KW + 1), by positivity, fun Y H T₀ c s a hY hH hHY hs hT₀ => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hH0 : 0 < H := by linarith
  set a' : ℕ → ℂ := fun n => a n * e (c * n) with ha'
  set S : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => by positivity
  have hsq : sqNorm s a' = S := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ha', norm_mul, norm_e, mul_one]
  have hshift : ∫ θ in (c - 1 / H)..(c + 1 / H), ‖localAdditivePolynomial s a θ‖ ^ 2 =
      ∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial s a' θ‖ ^ 2 := by
    rw [sub_eq_add_neg, ← neg_div, ← intervalIntegral.integral_comp_add_left _ c]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [localAdditivePolynomial, ha']
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← Erdos821.P5FourierArcProof.e_add]
    apply congrArg (fun z : ℝ => a n * e z)
    ring
  set F : ℝ → ℂ := dp s a' with hF
  have hFcont : Continuous F := Erdos821.P5Core.continuous_dp s a'
  have hFeq : ∀ t, F t = ∑ n ∈ s, a n * e (c * n) * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro t
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by
      have := (hs n hn).1
      rintro rfl
      norm_num at this
      linarith
    rw [natCast_cpow_eq_mellin hn0]
  set N : ℕ := ⌊2 * Y⌋₊ with hN
  set g : ℕ → ℂ := fun n => if n ∈ s then a' n else 0 with hg
  have hsub : s ⊆ Finset.Icc 1 N := by
    intro n hn
    have h₁ := (hs n hn).1
    have h₂ := (hs n hn).2
    refine Finset.mem_Icc.2 ⟨?_, Nat.le_floor h₂⟩
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hdpg : ∀ t, dp (Finset.Icc 1 N) g t = F t := by
    intro t
    simp only [dp, hF, hg, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
  have hsqg : sqNorm (Finset.Icc 1 N) g = S := by
    have hg2 : ∀ n, ‖g n‖ ^ 2 = if n ∈ s then ‖a' n‖ ^ 2 else 0 := fun n => by
      simp only [hg]
      split_ifs <;> simp
    rw [← hsq]
    simp only [sqNorm, hg2]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
  set h : ℝ := H / Y with hh
  have hh0 : 0 < h := div_pos hH0 hY0
  set ℓ : ℝ := T₀ * H / (2 * Y) with hℓ
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ, le_div_iff₀ (by positivity)]; linarith
  have h2ℓ : 2 * ℓ / h = T₀ := by
    rw [hℓ, hh]
    field_simp
  obtain ⟨hint, hwmv⟩ := hWMV N g h 0 hh0
  simp only [add_zero, hdpg, hsqg] at hint hwmv
  have hsplit := Erdos821.P5Marked.wj_integral_split hj hh0 hℓ1
    (by rw [abs_zero]; positivity) F hFcont hint
  simp only [add_zero, h2ℓ] at hsplit
  have hNlog : (N : ℝ) * Real.log (2 * N) ≤ 2 * Y * Real.log (4 * Y) := by
    have hN2 : (N : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h0
    exact mul_le_mul hN2 (Real.log_le_log (by positivity) (by linarith))
      (Real.log_nonneg (by linarith)) (by positivity)
  have hlog0 : 0 ≤ Real.log (4 * Y) := Real.log_nonneg (by linarith)
  have hwt : ∫ t, Erdos821.P5Marked.wt h t * ‖F t‖ ^ 2 ≤
      KW * Y * (1 / H + 2 * Real.log (4 * Y)) * S := by
    refine hwmv.trans ?_
    have : 1 / h + N * Real.log (2 * N) ≤ Y * (1 / H + 2 * Real.log (4 * Y)) := by
      rw [hh, one_div_div]
      have : Y / H = Y * (1 / H) := by ring
      nlinarith
    calc KW * (1 / h + N * Real.log (2 * N)) * S
        ≤ KW * (Y * (1 / H + 2 * Real.log (4 * Y))) * S := by gcongr
      _ = KW * Y * (1 / H + 2 * Real.log (4 * Y)) * S := by ring
  have hLME' := hLME Y H s a' hY hH hHY hs
  rw [hsq] at hLME'
  have hwj : ∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖dp s a' t‖ ^ 2 ≤
      (∫ t in (-T₀)..T₀, ‖F t‖ ^ 2) +
        ((1 + ℓ) ^ (j - 4))⁻¹ * (KW * Y * (1 / H + 2 * Real.log (4 * Y)) * S) := by
    refine hsplit.trans (add_le_add (le_of_eq ?_) ?_)
    · congr 1
    · exact mul_le_mul_of_nonneg_left hwt (by positivity)
  have hmain0 : 0 ≤ ∫ t in (-T₀)..T₀, ‖F t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by nlinarith) fun t _ => by positivity
  simp_rw [hFeq] at hwj hmain0
  rw [hshift]
  refine hLME'.trans ?_
  have hpos : 0 ≤ ((1 + ℓ) ^ (j - 4))⁻¹ := by positivity
  have hK₁ : K₃ ≤ K₃ * (KW + 1) := le_mul_of_one_le_right hK₃.le (by linarith)
  have hK₂ : K₃ * KW ≤ K₃ * (KW + 1) := by nlinarith
  calc K₃ / Y * (∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖dp s a' t‖ ^ 2) +
        K₃ * (H / Y) ^ 2 * S
      ≤ K₃ / Y * ((∫ t in (-T₀)..T₀,
          ‖∑ n ∈ s, a n * e (c * n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) +
          ((1 + ℓ) ^ (j - 4))⁻¹ * (KW * Y * (1 / H + 2 * Real.log (4 * Y)) * S)) +
        K₃ * (H / Y) ^ 2 * S := by gcongr
    _ = K₃ / Y * (∫ t in (-T₀)..T₀,
          ‖∑ n ∈ s, a n * e (c * n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) +
        K₃ * KW * ((1 + ℓ) ^ (j - 4))⁻¹ * (1 / H + 2 * Real.log (4 * Y)) * S +
        K₃ * (H / Y) ^ 2 * S := by
          generalize (∫ t in (-T₀)..T₀,
            ‖∑ n ∈ s, a n * e (c * n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) = Mn
          field_simp
    _ ≤ K₃ * (KW + 1) / Y * (∫ t in (-T₀)..T₀,
          ‖∑ n ∈ s, a n * e (c * n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) +
        K₃ * (KW + 1) * ((1 + ℓ) ^ (j - 4))⁻¹ * (1 / H + 2 * Real.log (4 * Y)) * S +
        K₃ * (KW + 1) * (H / Y) ^ 2 * S := by
          gcongr
end Erdos408.TwoSided.Arcs
end

section
namespace Erdos408.TwoSided.Arcs
open MeasureTheory
open Erdos821.Blueprint.Analytic (e)
open Erdos821.P5Core (localAdditivePolynomial)
private noncomputable def arcCentres (R : ℕ) : Finset ℝ :=
  ((Finset.Icc 1 R) ×ˢ (Finset.Icc (-(R : ℤ)) (2 * R))).image fun p => (p.2 : ℝ) / p.1
private theorem card_arcCentres_le (R: ℕ): ((arcCentres R).card: ℝ) ≤ 4 * (R: ℝ) ^ 2 := by
  have h : (arcCentres R).card ≤ R * (3 * R + 1) := by
    unfold arcCentres
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Icc, Int.card_Icc,
      show (2 * (R : ℤ) + 1 - -(R : ℤ)).toNat = 3 * R + 1 by omega, Nat.add_sub_cancel]
  calc ((arcCentres R).card : ℝ) ≤ ((R * (3 * R + 1) : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ 4 * (R : ℝ) ^ 2 := by
        push_cast
        nlinarith [show (R : ℝ) ≤ (R : ℝ) ^ 2 by
          rcases Nat.eq_zero_or_pos R with h0 | h0
          · simp [h0]
          · nlinarith [show (1 : ℝ) ≤ R by exact_mod_cast h0]]
theorem exists_norm_sum_shift_le (j: ℕ) (hj: 4 ≤ j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y H T₀ ε A B Ξ₀ : ℝ) (R : ℕ) {Λ : Type} (Ls : Finset Λ) (c : Λ → ℂ)
      (D : Λ → ℕ) (s' : Finset ℕ) (f g : ℕ → ℂ),
      10 ≤ Y → 1 ≤ H → H ≤ Y / 10 → 2 * Y ≤ T₀ * H → 0 ≤ ε → 0 ≤ Ξ₀ →
      (∀ l ∈ Ls, c l ≠ 0 → ∀ n ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, n + D l ∈ s') →
      ∑ n ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ‖f n‖ ^ 2 ≤ A → ∑ n ∈ s', ‖g n‖ ^ 2 ≤ B →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖∑ l ∈ Ls, c l * e (-θ * D l)‖ ≤ 1) →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (∀ (r : ℕ) (u : ℤ), 1 ≤ r → r ≤ R → -(R : ℤ) ≤ u → u ≤ 2 * R →
          1 / H < |θ - u / r|) →
        ‖∑ l ∈ Ls, c l * e (-θ * D l)‖ ≤ ε) →
      (∀ (r : ℕ) (u : ℤ), 1 ≤ r → r ≤ R →
        ∫ t in (-T₀)..T₀, ‖twistedPoly Y f (-u) r t‖ ^ 2 ≤ Ξ₀) →
      ‖∑ l ∈ Ls, c l * ∑ n ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, f n * g (n + D l)‖ ≤
        ε * Real.sqrt A * Real.sqrt B +
          4 * (R : ℝ) ^ 2 * Real.sqrt (K * (Y * Ξ₀ +
            ((1 + T₀ * H / (2 * Y)) ^ (j - 4))⁻¹ * (1 / H + 2 * Real.log (4 * Y)) * A +
            (H / Y) ^ 2 * A)) * Real.sqrt B := by
  obtain ⟨K, hK, harc⟩ := exists_integral_norm_localAdditivePolynomial_le j hj
  refine ⟨K, hK, ?_⟩
  intro Y H T₀ ε A B Ξ₀ R Λ Ls c D s' f g hY hH hHY hT₀ hε hΞ hD hfA hgB hM₁ hMε hΞ₀
  set s := Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with hs
  have hY0 : 0 < Y := by linarith
  have hH0 : 0 < H := by linarith
  have hsupp : ∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y := fun n hn =>
    ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1,
      (Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hn).2⟩
  set F := localAdditivePolynomial s (fun n => star (f n)) with hF
  set G := localAdditivePolynomial s' g with hG
  set M : ℝ → ℂ := fun θ => ∑ l ∈ Ls, c l * e (-θ * D l) with hM
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun n _ => by positivity).trans hfA
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun n _ => by positivity).trans hgB
  set Z : ℝ := ((1 + T₀ * H / (2 * Y)) ^ (j - 4))⁻¹ with hZ
  have hZ0 : 0 ≤ Z := by
    have : 0 ≤ T₀ * H / (2 * Y) := div_nonneg (by linarith) (by positivity)
    positivity
  have hlog : 0 ≤ Real.log (4 * Y) := Real.log_nonneg (by linarith)
  set E : ℝ := K * (Y * Ξ₀ + Z * (1 / H + 2 * Real.log (4 * Y)) * A + (H / Y) ^ 2 * A)
    with hE
  have hE0 : 0 ≤ E := by positivity
  have hFE : ∀ c ∈ arcCentres R, ∫ θ in (c - 1 / H)..(c + 1 / H), ‖F θ‖ ^ 2 ≤ E := by
    intro c hc
    obtain ⟨⟨r, u⟩, hru, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hr, -⟩ := Finset.mem_product.1 hru
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.1 hr
    have h := harc Y H T₀ ((u : ℝ) / r) s (fun n => star (f n)) hY hH hHY hsupp hT₀
    simp only [norm_star] at h
    have hmain : ∫ t in (-T₀)..T₀,
        ‖∑ n ∈ s, star (f n) * e ((u : ℝ) / r * n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
          Y ^ 2 * Ξ₀ := by
      simp_rw [hs, norm_sum_star_mul_cpow hY0, mul_pow]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_neg (fun t => ‖twistedPoly Y f (-u) r t‖ ^ 2), neg_neg]
      exact mul_le_mul_of_nonneg_left (hΞ₀ r u hr₁ hr₂) (by positivity)
    refine h.trans ?_
    have hsA : ∑ n ∈ s, ‖f n‖ ^ 2 ≤ A := hfA
    calc K / Y * (∫ t in (-T₀)..T₀,
          ‖∑ n ∈ s, star (f n) * e ((u : ℝ) / r * n) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) +
          K * Z * (1 / H + 2 * Real.log (4 * Y)) * ∑ n ∈ s, ‖f n‖ ^ 2 +
          K * (H / Y) ^ 2 * ∑ n ∈ s, ‖f n‖ ^ 2
        ≤ K / Y * (Y ^ 2 * Ξ₀) + K * Z * (1 / H + 2 * Real.log (4 * Y)) * A +
          K * (H / Y) ^ 2 * A := by gcongr
      _ = E := by
          rw [hE]
          field_simp
  have hFA : ∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 2 ≤ A := by
    rw [hF, integral_norm_localAdditivePolynomial_sq]
    simpa only [norm_star] using hfA
  have hGB : ∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2 ≤ B := by
    rw [hG, integral_norm_localAdditivePolynomial_sq]
    exact hgB
  have hMε' : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (∀ c ∈ arcCentres R, 1 / H < |θ - c|) → ‖M θ‖ ≤ ε := by
    intro θ hθ hc
    refine hMε θ hθ fun r u hr₁ hr₂ hu₁ hu₂ => hc _ (Finset.mem_image.2 ⟨(r, u), ?_, rfl⟩)
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hr₁, hr₂⟩, Finset.mem_Icc.2 ⟨hu₁, hu₂⟩⟩
  have hMcont : Continuous M := by
    simp only [hM, Erdos821.Blueprint.Analytic.e]
    fun_prop
  have hsplit := Erdos821.P5Core.FourierArcTask_proof.2.2 F G M (arcCentres R) (1 / H) A B E ε
    (continuous_localAdditivePolynomial _ _) (continuous_localAdditivePolynomial _ _) hMcont
    (by positivity) hA0 hB0 hE0 hε hFA hGB hM₁ hMε' hFE
  rw [hF, hG, hM, integral_star_mul_mul_sum Ls c D s s' f g hD] at hsplit
  refine hsplit.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (card_arcCentres_le R)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
end Erdos408.TwoSided.Arcs
end

section
namespace Erdos408.TwoSided.Arcs
open Filter
variable {ι: Type} [Fintype ι] [DecidableEq ι]
theorem sum_auxLabels_union (P: ι → Finset ℕ) {J: ℕ} {A B: ι → Finset (Fin J)}
    (hAB : ∀ g, Disjoint (A g) (B g)) (Φ : ℕ → ℕ → ℂ) :
    ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        (labelMass P (fun g => A g ∪ B g) l : ℂ) * Φ (slotProduct A l) (slotProduct B l) =
      ∑ l₁ ∈ auxLabels P A, ∑ l₂ ∈ auxLabels P B,
        (labelMass P A l₁ : ℂ) * (labelMass P B l₂ : ℂ) *
          Φ (slotProduct A l₁) (slotProduct B l₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p g i => if i ∈ A g then p.1 g i else p.2 g i)
    (fun l => (fun g i => if i ∈ A g then l g i else 1, fun g i => if i ∈ B g then l g i else 1))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    rw [mem_auxLabels] at h₁ h₂ ⊢
    intro g i
    by_cases hA : i ∈ A g
    · simpa [hA] using h₁ g i
    · simpa [hA] using h₂ g i
  · intro l hl
    rw [mem_auxLabels] at hl
    refine Finset.mem_product.2 ⟨mem_auxLabels.2 fun g i => ?_, mem_auxLabels.2 fun g i => ?_⟩
    · by_cases hA : i ∈ A g
      · simpa [hA] using hl g i
      · simp [hA]
    · by_cases hB : i ∈ B g
      · simpa [hB] using hl g i
      · simp [hB]
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    rw [mem_auxLabels] at h₁ h₂
    refine Prod.ext (funext fun g => funext fun i => ?_) (funext fun g => funext fun i => ?_)
    · by_cases hA : i ∈ A g
      · simp [hA]
      · have h := h₁ g i
        rw [ite_eq_right hA, Finset.mem_singleton] at h
        simp [hA, h]
    · by_cases hB : i ∈ B g
      · have hA : i ∉ A g := Finset.disjoint_right.1 (hAB g) hB
        simp [hA, hB]
      · have h := h₂ g i
        rw [ite_eq_right hB, Finset.mem_singleton] at h
        simp [hB, h]
  · intro l hl
    rw [mem_auxLabels] at hl
    refine funext fun g => funext fun i => ?_
    by_cases hA : i ∈ A g
    · simp [hA]
    · by_cases hB : i ∈ B g
      · simp [hA, hB]
      · have h := hl g i
        rw [ite_eq_right (by simp [hA, hB] : i ∉ A g ∪ B g), Finset.mem_singleton] at h
        simp [hA, hB, h]
  · intro p _
    have hA : slotProduct A (fun g i => if i ∈ A g then p.1 g i else p.2 g i) =
        slotProduct A p.1 :=
      Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i hi => by simp [hi]
    have hB : slotProduct B (fun g i => if i ∈ A g then p.1 g i else p.2 g i) =
        slotProduct B p.2 :=
      Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i hi => by
        simp [Finset.disjoint_right.1 (hAB g) hi]
    have hw : labelMass P (fun g => A g ∪ B g)
        (fun g i => if i ∈ A g then p.1 g i else p.2 g i) =
          labelMass P A p.1 * labelMass P B p.2 := by
      simp only [labelMass, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun g _ => ?_
      rw [Finset.prod_union (hAB g)]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [hi]
      · exact Finset.prod_congr rfl fun i hi => by simp [Finset.disjoint_right.1 (hAB g) hi]
    rw [hA, hB, hw]
    push_cast
    ring
private theorem sum_mul_eq_sum_image {Λ: Type*} (S: Finset Λ) (w: Λ → ℂ) (key: Λ → ℤ)
    (Ψ : ℤ → ℂ) :
    ∑ l ∈ S, w l * Ψ (key l) =
      ∑ z ∈ S.image key, (∑ l ∈ S.filter (fun l => key l = z), w l) * Ψ z := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := S.image key)
    fun l hl => Finset.mem_image_of_mem key hl]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [(Finset.mem_filter.1 hl).2]
private theorem sum_eq_add_filter_of_support (s: Finset ℤ) (f: ℤ → ℂ) (U: ℝ)
    (hf : ∀ z ∈ s, f z ≠ 0 → U ≤ (z : ℝ) ∧ (z : ℝ) ≤ 4 * U) :
    ∑ z ∈ s, f z = ∑ z ∈ s.filter (fun z : ℤ => U ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * U), f z +
      ∑ z ∈ s.filter (fun z : ℤ => 2 * U < (z : ℝ) ∧ (z : ℝ) ≤ 4 * U), f z := by
  rw [← Finset.sum_filter_of_ne (p := fun z : ℤ => U ≤ (z : ℝ) ∧ (z : ℝ) ≤ 4 * U) hf,
    ← Finset.sum_filter_add_sum_filter_not _ (fun z : ℤ => (z : ℝ) ≤ 2 * U), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  · refine Finset.sum_congr (Finset.filter_congr fun z _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨⟨h₁, -⟩, h₂⟩
      exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨h₁, by linarith⟩, h₂⟩
  · refine Finset.sum_congr (Finset.filter_congr fun z _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨⟨-, h₁⟩, h₂⟩
      exact ⟨lt_of_not_ge h₂, h₁⟩
    · rintro ⟨h₁, h₂⟩
      have : 0 ≤ U := by linarith
      exact ⟨⟨by linarith, h₂⟩, not_le.2 h₁⟩
theorem le_slotProduct {c₀ C₀ vlo vhi x: ℝ} {P: ι → Finset ℕ} {big: Finset ι}
    (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big) {J : ℕ} {C S : ι → Finset (Fin J)}
    (hC : ∀ g ∉ big, C g = ∅) (hS : ∀ g, S g ⊆ C g) {l : ι → Fin J → ℕ}
    (hl : l ∈ auxLabels P C) {g : ι} {i : Fin J} (hi : i ∈ S g) :
    Real.exp (Real.log x ^ (0.39 : ℝ)) ≤ slotProduct S l := by
  have hiC := hS g hi
  have hg : g ∈ big := by
    by_contra hg
    rw [hC g hg] at hiC
    exact Finset.notMem_empty i hiC
  have hl' := mem_auxLabels.1 hl
  have hmem : l g i ∈ P g := by simpa [hiC] using hl' g i
  have hp := hadm.2.2.2.2.2.2.2.1 g hg hmem
  simp only [primesIcc, Finset.mem_filter, Finset.mem_Icc] at hp
  have hdvd : l g i ∣ slotProduct S l :=
    (Finset.dvd_prod_of_mem _ hi).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ g))
  have hle : l g i ≤ slotProduct S l := Nat.le_of_dvd (slotProduct_pos hadm hl S) hdvd
  calc Real.exp (Real.log x ^ (0.39 : ℝ)) ≤ ⌈Real.exp (Real.log x ^ (0.39 : ℝ))⌉₊ :=
        Nat.le_ceil _
    _ ≤ l g i := by exact_mod_cast hp.1.1
    _ ≤ slotProduct S l := by exact_mod_cast hle
theorem eventually_slotProduct_le (c₀ C₀ vlo vhi: ℝ) (m₀: ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (J : ℕ) (C S : ι → Finset (Fin J)), (∀ g ∉ big, S g = ∅) →
        (∀ g, (S g).card ≤ m₀) → (∀ g, S g ⊆ C g) → ∀ l ∈ auxLabels P C,
          (slotProduct S l : ℝ) ≤ Real.exp (Real.log x ^ (0.465 : ℝ)) := by
  have hT := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.005 by norm_num)).bound
    (show (0 : ℝ) < 1 / (m₀ * |C₀| + 1) by positivity)
  filter_upwards [Real.tendsto_log_atTop.eventually hT,
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx hL
  intro ι _ _ P big hadm J C S hC hCm hSC l hl
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hl' := mem_auxLabels.1 hl
  have hslot : ∀ g, ∀ i ∈ S g, (l g i : ℝ) ≤ Real.exp (L ^ (0.46 : ℝ)) := by
    intro g i hi
    have hg : g ∈ big := by
      by_contra hg
      rw [hC g hg] at hi
      exact Finset.notMem_empty i hi
    have hmem : l g i ∈ P g := by simpa [hSC g hi] using hl' g i
    have hp := hadm.2.2.2.2.2.2.2.1 g hg hmem
    simp only [primesIcc, Finset.mem_filter, Finset.mem_Icc] at hp
    exact (Nat.le_floor_iff (Real.exp_pos _).le).1 hp.1.2
  have hprod : (slotProduct S l : ℝ) ≤ ∏ g, Real.exp (L ^ (0.46 : ℝ)) ^ (S g).card := by
    rw [slotProduct]
    push_cast
    refine Finset.prod_le_prod₀ (fun g _ => Finset.prod_nonneg fun i _ => by positivity)
      fun g _ => ?_
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => hslot g i hi
  have hsum : ((∑ g, (S g).card : ℕ) : ℝ) ≤ m₀ * |C₀| * Real.log L := by
    have h₁ : ∑ g, (S g).card = ∑ g ∈ big, (S g).card := by
      refine (Finset.sum_subset (Finset.subset_univ big) fun g _ hg => ?_).symm
      rw [hC g hg, Finset.card_empty]
    have h₂ : ∑ g, (S g).card ≤ big.card * m₀ := by
      rw [h₁]
      simpa [smul_eq_mul] using Finset.sum_le_card_nsmul big (fun g => (S g).card) m₀
        fun g _ => hCm g
    have h₃ : (big.card : ℝ) ≤ |C₀| * Real.log L :=
      hadm.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.log_nonneg hL.le))
    have h₄ : ((∑ g, (S g).card : ℕ) : ℝ) ≤ big.card * m₀ := by exact_mod_cast h₂
    nlinarith [Nat.cast_nonneg (α := ℝ) m₀]
  rw [Real.norm_of_nonneg (Real.log_nonneg hL.le),
    Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hx
  refine hprod.trans ?_
  rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul, Real.exp_le_exp]
  have hm : 0 ≤ (m₀ : ℝ) * |C₀| := by positivity
  have hlog : (m₀ * |C₀|) * Real.log L ≤ L ^ (0.005 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ m₀ * |C₀| + 1 by positivity)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    nlinarith [Real.log_nonneg hL.le]
  calc ((∑ g, (S g).card : ℕ) : ℝ) * L ^ (0.46 : ℝ)
        ≤ (m₀ * |C₀| * Real.log L) * L ^ (0.46 : ℝ) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ L ^ (0.005 : ℝ) * L ^ (0.46 : ℝ) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = L ^ (0.465 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
noncomputable def bilinearPhase (θ : ℝ) (n v : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * (-((1 : ℤ) : ℝ) * θ * n * v : ℝ) * Complex.I)
theorem norm_sum_bilinear_le {Λ₁ Λ₂: Type} (S₁: Finset Λ₁) (S₂: Finset Λ₂)
    (μ₁ : Λ₁ → ℝ) (μ₂ : Λ₂ → ℝ) (key₁ : Λ₁ → ℕ) (key₂ : Λ₂ → ℕ) (b₁ b₂ : ℕ → ℂ)
    (U V W K θ : ℝ) (hU : 0 < U) (hV : 0 < V) (hW : 0 ≤ W)
    (hμ₁ : ∀ l ∈ S₁, 0 ≤ μ₁ l) (hμ₂ : ∀ l ∈ S₂, 0 ≤ μ₂ l)
    (hm₁ : ∑ l ∈ S₁, μ₁ l = 1) (hm₂ : ∑ l ∈ S₂, μ₂ l = 1)
    (hb₁ : ∀ n, ‖b₁ n‖ ≤ 1) (hb₂ : ∀ n, ‖b₂ n‖ ≤ 1)
    (hs₁ : ∀ n, b₁ n ≠ 0 → U ≤ n ∧ (n : ℝ) ≤ 4 * U)
    (hs₂ : ∀ n, b₂ n ≠ 0 → V ≤ n ∧ (n : ℝ) ≤ 4 * V)
    (hρ₁ : ∀ n : ℕ, 1 ≤ n → ∑ l ∈ S₁.filter (fun l => key₁ l = n), μ₁ l ≤ W / n)
    (hρ₂ : ∀ n : ℕ, 1 ≤ n → ∑ l ∈ S₂.filter (fun l => key₂ l = n), μ₂ l ≤ W / n)
    (hbox : ∀ (U₀ V₀ : ℝ) (s t : Finset ℤ) (a b : ℤ → ℂ), (U₀ = U ∨ U₀ = 2 * U) →
      (V₀ = V ∨ V₀ = 2 * V) → (∀ n ∈ s, U₀ ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U₀) →
      (∀ n ∈ t, V₀ ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V₀) →
      ∑ n ∈ s, ‖a n‖ ^ 2 ≤ W / U₀ → ∑ n ∈ t, ‖b n‖ ^ 2 ≤ W / V₀ →
      ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * bilinearPhase θ n v‖ ≤ K) :
    ‖∑ l₁ ∈ S₁, ∑ l₂ ∈ S₂, (μ₁ l₁ : ℂ) * (μ₂ l₂ : ℂ) *
        (b₁ (key₁ l₁) * b₂ (key₂ l₂) * bilinearPhase θ (key₁ l₁) (key₂ l₂))‖ ≤ 4 * K := by
  have side : ∀ {Λ : Type} (S : Finset Λ) (μ : Λ → ℝ) (key : Λ → ℕ) (b : ℕ → ℂ) (U : ℝ),
      0 < U → (∀ l ∈ S, 0 ≤ μ l) → ∑ l ∈ S, μ l = 1 → (∀ n, ‖b n‖ ≤ 1) →
      (∀ n, b n ≠ 0 → U ≤ n ∧ (n : ℝ) ≤ 4 * U) →
      (∀ n : ℕ, 1 ≤ n → ∑ l ∈ S.filter (fun l => key l = n), μ l ≤ W / n) →
      let α : ℤ → ℂ := fun z => ∑ l ∈ S.filter (fun l => ((key l : ℕ) : ℤ) = z),
        (μ l : ℂ) * b (key l)
      (∀ z ∈ S.image (fun l => ((key l : ℕ) : ℤ)), α z ≠ 0 → U ≤ (z : ℝ) ∧ (z : ℝ) ≤ 4 * U) ∧
      ∀ U₀ : ℝ, (U₀ = U ∨ U₀ = 2 * U) → ∀ s ⊆ S.image (fun l => ((key l : ℕ) : ℤ)),
        (∀ z ∈ s, U₀ ≤ (z : ℝ)) → ∑ z ∈ s, ‖α z‖ ^ 2 ≤ W / U₀ := by
    intro Λ S μ key b U hU hμ hm hb hs hρ α
    have hα : ∀ z, ‖α z‖ ≤ ∑ l ∈ S.filter (fun l => ((key l : ℕ) : ℤ) = z), μ l := by
      intro z
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ l (Finset.mem_filter.1 hl).1)]
      exact mul_le_of_le_one_right (hμ l (Finset.mem_filter.1 hl).1) (hb _)
    refine ⟨fun z hz hαz => ?_, fun U₀ hU₀ s hs₀ hsU => ?_⟩
    · obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hαz
      have hbl : b (key l) ≠ 0 := fun h => hne (by rw [h, mul_zero])
      have hz : ((key l : ℕ) : ℤ) = z := (Finset.mem_filter.1 hl).2
      rw [← hz]
      exact_mod_cast hs _ hbl
    have hU₀ : 0 < U₀ := by rcases hU₀ with h | h <;> rw [h] <;> positivity
    have hpt : ∀ z ∈ s, ‖α z‖ ≤ W / U₀ := by
      intro z hz
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (hs₀ hz)
      have hn : U₀ ≤ (key l : ℝ) := by exact_mod_cast hsU _ hz
      have hn1 : 1 ≤ key l := by
        have : (0 : ℝ) < key l := lt_of_lt_of_le hU₀ hn
        exact_mod_cast this
      refine (hα _).trans ?_
      have hf : S.filter (fun l' => ((key l' : ℕ) : ℤ) = ((key l : ℕ) : ℤ)) =
          S.filter (fun l' => key l' = key l) :=
        Finset.filter_congr fun l' _ => Nat.cast_inj
      rw [hf]
      exact (hρ _ hn1).trans (div_le_div_of_nonneg_left hW hU₀ hn)
    have hsum : ∑ z ∈ s, ‖α z‖ ≤ 1 := by
      calc ∑ z ∈ s, ‖α z‖ ≤ ∑ z ∈ S.image (fun l => ((key l : ℕ) : ℤ)), ‖α z‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hs₀ fun _ _ _ => norm_nonneg _
        _ ≤ ∑ z ∈ S.image (fun l => ((key l : ℕ) : ℤ)),
              ∑ l ∈ S.filter (fun l => ((key l : ℕ) : ℤ) = z), μ l :=
            Finset.sum_le_sum fun z _ => hα z
        _ = 1 := by
            rw [Finset.sum_fiberwise_of_maps_to fun l hl => Finset.mem_image_of_mem _ hl, hm]
    calc ∑ z ∈ s, ‖α z‖ ^ 2 ≤ ∑ z ∈ s, W / U₀ * ‖α z‖ :=
          Finset.sum_le_sum fun z hz => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hpt z hz) (norm_nonneg _)
      _ = W / U₀ * ∑ z ∈ s, ‖α z‖ := by rw [Finset.mul_sum]
      _ ≤ W / U₀ * 1 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = W / U₀ := mul_one _
  obtain ⟨hsupp₁, hbox₁⟩ := side S₁ μ₁ key₁ b₁ U hU hμ₁ hm₁ hb₁ hs₁ hρ₁
  obtain ⟨hsupp₂, hbox₂⟩ := side S₂ μ₂ key₂ b₂ V hV hμ₂ hm₂ hb₂ hs₂ hρ₂
  set α : ℤ → ℂ := fun z => ∑ l ∈ S₁.filter (fun l => ((key₁ l : ℕ) : ℤ) = z),
    (μ₁ l : ℂ) * b₁ (key₁ l) with hα
  set β : ℤ → ℂ := fun z => ∑ l ∈ S₂.filter (fun l => ((key₂ l : ℕ) : ℤ) = z),
    (μ₂ l : ℂ) * b₂ (key₂ l) with hβ
  set s₁ := S₁.image (fun l => ((key₁ l : ℕ) : ℤ)) with hs₁def
  set s₂ := S₂.image (fun l => ((key₂ l : ℕ) : ℤ)) with hs₂def
  have hcol : ∑ l₁ ∈ S₁, ∑ l₂ ∈ S₂, (μ₁ l₁ : ℂ) * (μ₂ l₂ : ℂ) *
      (b₁ (key₁ l₁) * b₂ (key₂ l₂) * bilinearPhase θ (key₁ l₁) (key₂ l₂)) =
      ∑ z ∈ s₁, ∑ y ∈ s₂, α z * β y * bilinearPhase θ z y := by
    have h₁ : ∀ l₁ ∈ S₁, ∑ l₂ ∈ S₂, (μ₁ l₁ : ℂ) * (μ₂ l₂ : ℂ) *
        (b₁ (key₁ l₁) * b₂ (key₂ l₂) * bilinearPhase θ (key₁ l₁) (key₂ l₂)) =
        ((μ₁ l₁ : ℂ) * b₁ (key₁ l₁)) *
          ∑ y ∈ s₂, β y * bilinearPhase θ (key₁ l₁) y := by
      intro l₁ _
      rw [hs₂def, hβ, ← sum_mul_eq_sum_image S₂ (fun l₂ => (μ₂ l₂ : ℂ) * b₂ (key₂ l₂))
        (fun l₂ => ((key₂ l₂ : ℕ) : ℤ)) (bilinearPhase θ (key₁ l₁)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun l₂ _ => by ring
    rw [Finset.sum_congr rfl h₁, hs₁def, hα, sum_mul_eq_sum_image S₁
      (fun l₁ => (μ₁ l₁ : ℂ) * b₁ (key₁ l₁)) (fun l₁ => ((key₁ l₁ : ℕ) : ℤ))
      (fun z => ∑ y ∈ s₂, β y * bilinearPhase θ z y)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  set B₁ := s₁.filter (fun z : ℤ => U ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * U)
  set B₂ := s₁.filter (fun z : ℤ => 2 * U < (z : ℝ) ∧ (z : ℝ) ≤ 4 * U)
  set C₁ := s₂.filter (fun z : ℤ => V ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * V)
  set C₂ := s₂.filter (fun z : ℤ => 2 * V < (z : ℝ) ∧ (z : ℝ) ≤ 4 * V)
  have hinner : ∀ z, ∑ y ∈ s₂, α z * β y * bilinearPhase θ z y =
      ∑ y ∈ C₁, α z * β y * bilinearPhase θ z y + ∑ y ∈ C₂, α z * β y * bilinearPhase θ z y :=
    fun z => sum_eq_add_filter_of_support s₂ _ V fun y hy hne =>
      hsupp₂ y hy fun h => hne (by rw [h, mul_zero, zero_mul])
  have houter : ∑ z ∈ s₁, ∑ y ∈ s₂, α z * β y * bilinearPhase θ z y =
      ∑ z ∈ B₁, ∑ y ∈ s₂, α z * β y * bilinearPhase θ z y +
        ∑ z ∈ B₂, ∑ y ∈ s₂, α z * β y * bilinearPhase θ z y :=
    sum_eq_add_filter_of_support s₁ _ U fun z hz hne =>
      hsupp₁ z hz fun h => hne (Finset.sum_eq_zero fun y _ => by rw [h, zero_mul, zero_mul])
  rw [hcol, houter]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hb : ∀ (U₀ V₀ : ℝ) (B : Finset ℤ) (C : Finset ℤ), (U₀ = U ∨ U₀ = 2 * U) →
      (V₀ = V ∨ V₀ = 2 * V) → B ⊆ s₁ → C ⊆ s₂ → (∀ n ∈ B, U₀ ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U₀) →
      (∀ n ∈ C, V₀ ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V₀) →
      ‖∑ z ∈ B, ∑ y ∈ C, α z * β y * bilinearPhase θ z y‖ ≤ K :=
    fun U₀ V₀ B C hU₀ hV₀ hB hC hBs hCs => hbox U₀ V₀ B C α β hU₀ hV₀ hBs hCs
      (hbox₁ U₀ hU₀ B hB fun n hn => (hBs n hn).1) (hbox₂ V₀ hV₀ C hC fun n hn => (hCs n hn).1)
  have hB₁ : ∀ n ∈ B₁, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U := fun n hn => (Finset.mem_filter.1 hn).2
  have hB₂ : ∀ n ∈ B₂, 2 * U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (2 * U) := fun n hn => by
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hn).2
    exact ⟨h₁.le, by linarith⟩
  have hC₁ : ∀ n ∈ C₁, V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V := fun n hn => (Finset.mem_filter.1 hn).2
  have hC₂ : ∀ n ∈ C₂, 2 * V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (2 * V) := fun n hn => by
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hn).2
    exact ⟨h₁.le, by linarith⟩
  have e₁ := hb U V B₁ C₁ (Or.inl rfl) (Or.inl rfl) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hB₁ hC₁
  have e₂ := hb U (2 * V) B₁ C₂ (Or.inl rfl) (Or.inr rfl) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hB₁ hC₂
  have e₃ := hb (2 * U) V B₂ C₁ (Or.inr rfl) (Or.inl rfl) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hB₂ hC₁
  have e₄ := hb (2 * U) (2 * V) B₂ C₂ (Or.inr rfl) (Or.inr rfl) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hB₂ hC₂
  calc _ ≤ ‖∑ z ∈ B₁, ∑ y ∈ C₁, α z * β y * bilinearPhase θ z y‖ +
        ‖∑ z ∈ B₁, ∑ y ∈ C₂, α z * β y * bilinearPhase θ z y‖ +
        (‖∑ z ∈ B₂, ∑ y ∈ C₁, α z * β y * bilinearPhase θ z y‖ +
          ‖∑ z ∈ B₂, ∑ y ∈ C₂, α z * β y * bilinearPhase θ z y‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ K + K + (K + K) := add_le_add (add_le_add e₁ e₂) (add_le_add e₃ e₄)
    _ = 4 * K := by ring
end Erdos408.TwoSided.Arcs
end

section
namespace Erdos408.TwoSided.Arcs
open Filter
theorem eventually_add_le_rpow {a b: ℝ} (c₁ c₂: ℝ) (ha: 0 ≤ a) (hab: a < b) :
    ∀ᶠ L : ℝ in atTop, c₁ * L ^ a + c₂ ≤ L ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop (|c₁| + |c₂|),
    eventually_ge_atTop 1] with L h₁ hL
  have hLa : 1 ≤ L ^ a := Real.one_le_rpow hL ha
  have hsplit : L ^ b = L ^ (b - a) * L ^ a := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  rw [hsplit]
  have h₂ : c₁ * L ^ a ≤ |c₁| * L ^ a := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h₃ : c₂ ≤ |c₂| * L ^ a := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hLa)
  have h₄ : (|c₁| + |c₂|) * L ^ a ≤ L ^ (b - a) * L ^ a :=
    mul_le_mul_of_nonneg_right h₁ (by linarith)
  linarith
theorem norm_natCast_cpow_neg_le_one (n: ℕ) (σ: ℝ) :
    ‖(n : ℂ) ^ (-((σ : ℂ) * Complex.I))‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases h : -((σ : ℂ) * Complex.I) = 0
    · simp [h]
    · simp [Complex.zero_cpow h]
  · rw [Complex.norm_natCast_cpow_of_pos hn]
    simp
private theorem sum_norm_sq_le_card_mul {t: Finset ℕ} {h: ℕ → ℂ} {b: ℝ}
    (hb : ∀ n ∈ t, ‖h n‖ ≤ b) : ∑ n ∈ t, ‖h n‖ ^ 2 ≤ t.card * b ^ 2 := by
  have := Finset.sum_le_card_nsmul t (fun n => ‖h n‖ ^ 2) (b ^ 2) fun n hn =>
    pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2
  rwa [nsmul_eq_mul] at this
private theorem sqrt_add_le {a b: ℝ} (ha: 0 ≤ a) (hb: 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
private theorem card_Icc_ceil_floor_le {Y: ℝ} (hY: 0 ≤ Y) :
    ((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card : ℝ) ≤ 2 * Y + 1 := by
  rw [Nat.card_Icc]
  have h₁ : ⌊2 * Y⌋₊ + 1 - ⌈Y⌉₊ ≤ ⌊2 * Y⌋₊ + 1 := Nat.sub_le _ _
  have h₂ : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  calc ((⌊2 * Y⌋₊ + 1 - ⌈Y⌉₊ : ℕ) : ℝ) ≤ ((⌊2 * Y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h₁
    _ ≤ 2 * Y + 1 := by push_cast; linarith
theorem sum_norm_endpointCoeff_sq_le {x q q₀: ℝ} {r d: ℕ} (a: Fin r → ℝ)
    (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) {J : ℕ} (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ)
    (ψ₁ : ℝ → ℂ) {Y σ L CW M0 : ℝ} (hL : 0 < L) (hY : 1 ≤ Y) (hYx : 2 * Y ≤ x ^ 3)
    (hM : 3 * M0 ^ 2 ≤ L) (hψ : ∀ z, ‖ψ₁ z‖ ≤ M0)
    (hF : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ 3 → |centeredCore x q a u v Bc n| ≤ L)
    (hW : ∀ n, ‖markedListWeight P q₀ (unsharedSlots C) b n‖ ≤ L ^ CW) :
    ∑ w ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ‖endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w‖ ^ 2 ≤
      Y * L ^ (2 * CW + 3) := by
  have hM0 : 0 ≤ M0 := (norm_nonneg _).trans (hψ 0)
  have hpt : ∀ w ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
      ‖endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w‖ ≤ M0 * L ^ (1 + CW) := by
    intro w hw
    have hw1 : 1 ≤ w := le_trans (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne')
      (Finset.mem_Icc.1 hw).1
    have hw2 : (w : ℝ) ≤ x ^ 3 :=
      ((Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hw).2).trans (by linarith)
    rw [endpointCoeff, norm_mul, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hw1,
      Complex.norm_real, Real.norm_eq_abs, Real.rpow_add hL, Real.rpow_one]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
    have := hF w hw1 hw2
    have := hW w
    calc ‖ψ₁ (w / Y)‖ * |centeredCore x q a u v Bc w| *
          ‖markedListWeight P q₀ (unsharedSlots C) b w‖
        ≤ M0 * L * L ^ CW := by gcongr; exact hψ _
      _ = M0 * (L * L ^ CW) := by ring
  refine (sum_norm_sq_le_card_mul hpt).trans ?_
  have hsq : (M0 * L ^ (1 + CW)) ^ 2 = M0 ^ 2 * L ^ (2 * CW + 2) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hL.le]
    push_cast
    ring_nf
  rw [hsq]
  have hcard := card_Icc_ceil_floor_le (show 0 ≤ Y by linarith)
  calc ((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).card : ℝ) * (M0 ^ 2 * L ^ (2 * CW + 2))
      ≤ (3 * Y) * (M0 ^ 2 * L ^ (2 * CW + 2)) := by gcongr; linarith
    _ = Y * (3 * M0 ^ 2) * L ^ (2 * CW + 2) := by ring
    _ ≤ Y * L * L ^ (2 * CW + 2) := by gcongr
    _ = Y * L ^ (2 * CW + 3) := by
        rw [show 2 * CW + 3 = 2 * CW + 2 + 1 by ring, Real.rpow_add hL (2 * CW + 2) 1,
          Real.rpow_one]
        ring
theorem sum_norm_second_sq_le {L B₀ CW Y: ℝ} (hL: 4 ≤ L) (hY: 1 ≤ Y) (G: ℕ → ℝ)
    (W : ℕ → ℂ) (hG : ∀ n, 0 ≤ G n ∧ G n ≤ L ^ B₀) (hW : ∀ n, ‖W n‖ ≤ L ^ CW) :
    ∑ w ∈ Finset.Icc 0 ⌊3 * Y⌋₊, ‖(G w : ℂ) * W w‖ ^ 2 ≤ Y * L ^ (2 * B₀ + 2 * CW + 1) := by
  have hL0 : 0 < L := by linarith
  have hpt : ∀ w ∈ Finset.Icc 0 ⌊3 * Y⌋₊, ‖(G w : ℂ) * W w‖ ≤ L ^ (B₀ + CW) := by
    intro w _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG w).1, Real.rpow_add hL0]
    exact mul_le_mul (hG w).2 (hW w) (norm_nonneg _) (by positivity)
  refine (sum_norm_sq_le_card_mul hpt).trans ?_
  have hsq : (L ^ (B₀ + CW)) ^ 2 = L ^ (2 * B₀ + 2 * CW) := by
    rw [← Real.rpow_mul_natCast hL0.le]
    push_cast
    ring_nf
  rw [hsq, Nat.card_Icc]
  have hcard : ((⌊3 * Y⌋₊ + 1 - 0 : ℕ) : ℝ) ≤ 4 * Y := by
    rw [Nat.sub_zero]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 3 * Y by linarith)]
  calc ((⌊3 * Y⌋₊ + 1 - 0 : ℕ) : ℝ) * L ^ (2 * B₀ + 2 * CW)
      ≤ (4 * Y) * L ^ (2 * B₀ + 2 * CW) := by gcongr
    _ ≤ (L * Y) * L ^ (2 * B₀ + 2 * CW) := by gcongr
    _ = Y * L ^ (2 * B₀ + 2 * CW + 1) := by
        rw [Real.rpow_add hL0 (2 * B₀ + 2 * CW) 1, Real.rpow_one]
        ring
private theorem sqrt_mul_rpow {Y L: ℝ} (hY: 0 ≤ Y) (hL: 0 < L) (c: ℝ) :
    Real.sqrt (Y * L ^ c) = Real.sqrt Y * L ^ (c / 2) := by
  rw [Real.sqrt_mul hY, Real.sqrt_eq_rpow (L ^ c), ← Real.rpow_mul hL.le]
  ring_nf
theorem div_le_of_arcs {N Y L Kmin K₃ Am Am' A₀ CA CB Carc Ξ₀ E: ℝ} {R: ℕ} (hY: 0 < Y)
    (hL : 1 ≤ L) (hKmin : 0 ≤ Kmin) (hK₃ : 0 ≤ K₃) (hΞ : 0 ≤ Ξ₀)
    (hN : N ≤ 4 * (Kmin * L ^ (-Am')) * Real.sqrt (Y * L ^ CA) * Real.sqrt (Y * L ^ CB) +
      4 * (R : ℝ) ^ 2 * Real.sqrt E * Real.sqrt (Y * L ^ CB))
    (hE : E ≤ K₃ * (Y * (Ξ₀ + 2 * L ^ (-(2 * A₀))))) (hR : (R : ℝ) ≤ L ^ Carc)
    (hAm : -Am' + (CA + CB) / 2 ≤ -Am) :
    N / Y ≤ (4 * Kmin + 8 * Real.sqrt K₃) *
      (L ^ (-Am) + L ^ (2 * Carc + CB / 2) * (Real.sqrt Ξ₀ + L ^ (-A₀))) := by
  have hL0 : 0 < L := by linarith
  have hsY0 := Real.sqrt_nonneg Y
  have h₁ : 4 * (Kmin * L ^ (-Am')) * Real.sqrt (Y * L ^ CA) * Real.sqrt (Y * L ^ CB) ≤
      Y * (4 * Kmin * L ^ (-Am)) := by
    rw [sqrt_mul_rpow hY.le hL0, sqrt_mul_rpow hY.le hL0]
    have he : L ^ (-Am') * (L ^ (CA / 2) * L ^ (CB / 2)) = L ^ (-Am' + (CA + CB) / 2) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    have hle : L ^ (-Am' + (CA + CB) / 2) ≤ L ^ (-Am) :=
      Real.rpow_le_rpow_of_exponent_le hL hAm
    calc 4 * (Kmin * L ^ (-Am')) * (Real.sqrt Y * L ^ (CA / 2)) *
          (Real.sqrt Y * L ^ (CB / 2))
        = (Real.sqrt Y * Real.sqrt Y) *
            (4 * Kmin * (L ^ (-Am') * (L ^ (CA / 2) * L ^ (CB / 2)))) := by ring
      _ = Y * (4 * Kmin * (L ^ (-Am') * (L ^ (CA / 2) * L ^ (CB / 2)))) := by
          rw [Real.mul_self_sqrt hY.le]
      _ ≤ Y * (4 * Kmin * L ^ (-Am)) := by
          rw [he]
          gcongr
  have hA0 : 0 ≤ L ^ (-A₀) := by positivity
  have hsE : Real.sqrt E ≤ Real.sqrt K₃ * Real.sqrt Y * (Real.sqrt Ξ₀ + 2 * L ^ (-A₀)) := by
    refine (Real.sqrt_le_sqrt hE).trans ?_
    rw [Real.sqrt_mul hK₃, Real.sqrt_mul hY.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hsY0) (Real.sqrt_nonneg _)
    refine (sqrt_add_le hΞ (by positivity)).trans (add_le_add le_rfl ?_)
    rw [Real.sqrt_mul (by norm_num), show -(2 * A₀) = -A₀ * 2 by ring, Real.rpow_mul hL0.le,
      Real.rpow_two, Real.sqrt_sq hA0]
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    exact mul_le_mul_of_nonneg_right this hA0
  have hR2 : (R : ℝ) ^ 2 ≤ L ^ (2 * Carc) := by
    rw [mul_comm, Real.rpow_mul hL0.le, Real.rpow_two]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2
  have h₂ : 4 * (R : ℝ) ^ 2 * Real.sqrt E * Real.sqrt (Y * L ^ CB) ≤
      Y * (8 * Real.sqrt K₃ * (L ^ (2 * Carc + CB / 2) * (Real.sqrt Ξ₀ + L ^ (-A₀)))) := by
    rw [sqrt_mul_rpow hY.le hL0]
    have hK := Real.sqrt_nonneg K₃
    have hΞs := Real.sqrt_nonneg Ξ₀
    calc 4 * (R : ℝ) ^ 2 * Real.sqrt E * (Real.sqrt Y * L ^ (CB / 2))
        ≤ 4 * L ^ (2 * Carc) * (Real.sqrt K₃ * Real.sqrt Y * (Real.sqrt Ξ₀ + 2 * L ^ (-A₀))) *
            (Real.sqrt Y * L ^ (CB / 2)) := by gcongr
      _ = (Real.sqrt Y * Real.sqrt Y) * (4 * Real.sqrt K₃ * ((L ^ (2 * Carc) * L ^ (CB / 2)) *
            (Real.sqrt Ξ₀ + 2 * L ^ (-A₀)))) := by ring
      _ = Y * (4 * Real.sqrt K₃ * ((L ^ (2 * Carc) * L ^ (CB / 2)) *
            (Real.sqrt Ξ₀ + 2 * L ^ (-A₀)))) := by rw [Real.mul_self_sqrt hY.le]
      _ ≤ Y * (8 * Real.sqrt K₃ * (L ^ (2 * Carc + CB / 2) * (Real.sqrt Ξ₀ + L ^ (-A₀)))) := by
          rw [← Real.rpow_add hL0]
          have hp : 0 ≤ L ^ (2 * Carc + CB / 2) := by positivity
          refine mul_le_mul_of_nonneg_left ?_ hY.le
          nlinarith [mul_nonneg hK hp, mul_nonneg (mul_nonneg hK hp) hΞs,
            mul_nonneg (mul_nonneg hK hp) hA0]
  rw [div_le_iff₀ hY]
  have hm0 : 0 ≤ L ^ (-Am) := by positivity
  have hp0 : 0 ≤ L ^ (2 * Carc + CB / 2) * (Real.sqrt Ξ₀ + L ^ (-A₀)) := by positivity
  have hK := Real.sqrt_nonneg K₃
  calc N ≤ Y * (4 * Kmin * L ^ (-Am)) +
        Y * (8 * Real.sqrt K₃ * (L ^ (2 * Carc + CB / 2) * (Real.sqrt Ξ₀ + L ^ (-A₀)))) :=
        hN.trans (add_le_add h₁ h₂)
    _ ≤ _ := by
        have h₃ := mul_nonneg (mul_nonneg hY.le hKmin) hp0
        have h₄ := mul_nonneg (mul_nonneg hY.le hK) hm0
        nlinarith
private theorem inv_pow_mul_le {L T Q CA A₀: ℝ} {m: ℕ} (hL: 1 ≤ L) (hT: L ≤ T) (hQ: 0 ≤ Q)
    (hQL : Q ≤ L ^ 2) (hm : CA + 2 * A₀ + 2 ≤ m) :
    ((1 + T) ^ m)⁻¹ * Q * L ^ CA ≤ L ^ (-(2 * A₀)) := by
  have hL0 : 0 < L := by linarith
  have h₁ : ((1 + T) ^ m)⁻¹ ≤ L ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg hL0.le, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hL0.le (by linarith) m)
  calc ((1 + T) ^ m)⁻¹ * Q * L ^ CA ≤ L ^ (-(m : ℝ)) * L ^ (2 : ℝ) * L ^ CA := by
        rw [Real.rpow_two]
        gcongr
    _ = L ^ (-(m : ℝ) + 2 + CA) := by rw [Real.rpow_add hL0, Real.rpow_add hL0]
    _ ≤ L ^ (-(2 * A₀)) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
private theorem sq_mul_rpow_le {H Y x κ L CA A₀: ℝ} (hx: 0 < x) (hL: 0 < L) (hHY: 0 ≤ H / Y)
    (hHY' : H / Y ≤ 4 * κ / x) (hκx : 16 * κ ^ 2 ≤ x) (hLx : L ^ (CA + 2 * A₀) ≤ x) :
    (H / Y) ^ 2 * L ^ CA ≤ L ^ (-(2 * A₀)) := by
  have hsplit : L ^ CA = L ^ (CA + 2 * A₀) * L ^ (-(2 * A₀)) := by
    rw [← Real.rpow_add hL]
    ring_nf
  have hsq : (H / Y) ^ 2 ≤ 16 * κ ^ 2 / x ^ 2 := by
    calc (H / Y) ^ 2 ≤ (4 * κ / x) ^ 2 := pow_le_pow_left₀ hHY hHY' 2
      _ = 16 * κ ^ 2 / x ^ 2 := by ring
  have hp : 0 ≤ L ^ (-(2 * A₀)) := by positivity
  calc (H / Y) ^ 2 * L ^ CA ≤ 16 * κ ^ 2 / x ^ 2 * (L ^ (CA + 2 * A₀) * L ^ (-(2 * A₀))) := by
        rw [hsplit]
        gcongr
    _ ≤ x / x ^ 2 * (x * L ^ (-(2 * A₀))) := by gcongr
    _ = L ^ (-(2 * A₀)) := by field_simp
theorem norm_multiplier_le {ι: Type} [Fintype ι] [DecidableEq ι] {c₀ C₀ vlo vhi x: ℝ}
    {P : ι → Finset ℕ} {big : Finset ι} (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big)
    (hvlo : 0 < vlo) {J : ℕ} {A B : ι → Finset (Fin J)} (hAB : ∀ g, Disjoint (A g) (B g))
    (φ φ' : ℕ → ℂ) (σ U U' θ C₇ C Carc Am' Kmin : ℝ) (R : ℕ)
    (hφ : ∀ n, ‖φ n‖ ≤ 1) (hφ' : ∀ n, ‖φ' n‖ ≤ 1)
    (hsφ : ∀ n, φ n ≠ 0 → U ≤ n ∧ (n : ℝ) ≤ Real.exp 1 * U)
    (hsφ' : ∀ n, φ' n ≠ 0 → U' ≤ n ∧ (n : ℝ) ≤ Real.exp 1 * U')
    (hρA : ∀ n : ℕ, 1 ≤ n →
      ∑ l ∈ (auxLabels P A).filter (fun l => slotProduct A l = n), labelMass P A l ≤
        Real.log x ^ C₇ / n)
    (hρB : ∀ n : ℕ, 1 ≤ n →
      ∑ l ∈ (auxLabels P B).filter (fun l => slotProduct B l = n), labelMass P B l ≤
        Real.log x ^ C₇ / n)
    (hC2x : ∀ (U V θ : ℝ) (k : ℤ) (s t : Finset ℤ) (a b : ℤ → ℂ),
        Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ U → Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ V →
        U * V ≤ x ^ 2 → k ≠ 0 → |(k : ℝ)| ≤ Real.log x ^ C →
        (∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U) → (∀ n ∈ t, V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V) →
        ∑ n ∈ s, ‖a n‖ ^ 2 ≤ Real.log x ^ C / U → ∑ n ∈ t, ‖b n‖ ^ 2 ≤ Real.log x ^ C / V →
        (∀ (r : ℕ) (u : ℤ), 1 ≤ r → (r : ℝ) ≤ Real.log x ^ Carc →
          Real.log x ^ Carc / (U * V) < |θ - u / r|) →
        ‖∑ n ∈ s, ∑ v ∈ t, a n * b v *
            Complex.exp (2 * Real.pi * (-(k : ℝ) * θ * n * v : ℝ) * Complex.I)‖ ≤
          Kmin * Real.log x ^ (-Am'))
    (hU38 : Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ U)
    (hU'38 : Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ U') (hUUx : 4 * (U * U') ≤ x ^ 2)
    (hL : 1 ≤ Real.log x) (hC₇C : Real.log x ^ C₇ ≤ Real.log x ^ C)
    (hLC : 1 ≤ Real.log x ^ C)
    (hR : ∀ r : ℕ, (r : ℝ) ≤ Real.log x ^ Carc → r ≤ R)
    (hLCarc : Real.log x ^ Carc ≤ U * U') (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (harc : ∀ (r : ℕ) (u : ℤ), 1 ≤ r → r ≤ R → -(R : ℤ) ≤ u → u ≤ 2 * R →
      Real.log x ^ Carc / (U * U') < |θ - u / r|) :
    ‖∑ l ∈ auxLabels P (fun g => A g ∪ B g),
        (labelMass P (fun g => A g ∪ B g) l : ℂ) *
          (φ (slotProduct A l) * (slotProduct A l : ℂ) ^ (-((σ : ℂ) * Complex.I))) *
          (φ' (slotProduct B l) * (slotProduct B l : ℂ) ^ (-((σ : ℂ) * Complex.I))) *
          Erdos821.Blueprint.Analytic.e (-θ * (slotProduct (fun g => A g ∪ B g) l : ℕ))‖ ≤
      4 * (Kmin * Real.log x ^ (-Am')) := by
  set b₁ : ℕ → ℂ := fun n => φ n * (n : ℂ) ^ (-((σ : ℂ) * Complex.I)) with hb₁
  set b₂ : ℕ → ℂ := fun n => φ' n * (n : ℂ) ^ (-((σ : ℂ) * Complex.I)) with hb₂
  have hU0 : 0 < U := lt_of_lt_of_le (Real.exp_pos _) hU38
  have hU'0 : 0 < U' := lt_of_lt_of_le (Real.exp_pos _) hU'38
  have he4 : Real.exp 1 ≤ 4 := (Real.exp_one_lt_d9).le.trans (by norm_num)
  have hV : ∀ g, harmonicMass (P g) ≠ 0 := fun g =>
    (lt_of_lt_of_le hvlo (hadm.2.2.2.2.2.1 g).1).ne'
  have hμ : ∀ (S : ι → Finset (Fin J)) (l : ι → Fin J → ℕ), 0 ≤ labelMass P S l :=
    labelMass_nonneg P
  have hbil : ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
      (labelMass P (fun g => A g ∪ B g) l : ℂ) * b₁ (slotProduct A l) * b₂ (slotProduct B l) *
        Erdos821.Blueprint.Analytic.e (-θ * (slotProduct (fun g => A g ∪ B g) l : ℕ)) =
      ∑ l₁ ∈ auxLabels P A, ∑ l₂ ∈ auxLabels P B,
        (labelMass P A l₁ : ℂ) * (labelMass P B l₂ : ℂ) *
          (b₁ (slotProduct A l₁) * b₂ (slotProduct B l₂) *
            bilinearPhase θ (slotProduct A l₁) (slotProduct B l₂)) := by
    rw [← sum_auxLabels_union P hAB (fun n v => b₁ n * b₂ v * bilinearPhase θ n v)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [slotProduct_union hAB]
    simp only [Erdos821.Blueprint.Analytic.e, bilinearPhase]
    push_cast
    ring_nf
  refine (le_of_eq (congrArg norm hbil)).trans ?_
  have hb : ∀ (f : ℕ → ℂ) (n : ℕ), ‖f n‖ ≤ 1 →
      ‖f n * (n : ℂ) ^ (-((σ : ℂ) * Complex.I))‖ ≤ 1 := fun f n h => by
    rw [norm_mul]
    exact (mul_le_mul h (norm_natCast_cpow_neg_le_one n σ) (norm_nonneg _) zero_le_one).trans
      (by norm_num)
  refine norm_sum_bilinear_le (auxLabels P A) (auxLabels P B) (labelMass P A)
    (labelMass P B) (slotProduct A) (slotProduct B) b₁ b₂ U U' (Real.log x ^ C₇)
    (Kmin * Real.log x ^ (-Am')) θ hU0 hU'0 (Real.rpow_nonneg (by linarith) _) (fun l _ => hμ A l)
    (fun l _ => hμ B l) (sum_labelMass hV A) (sum_labelMass hV B)
    (fun n => hb φ n (hφ n)) (fun n => hb φ' n (hφ' n)) ?_ ?_ hρA hρB ?_
  · intro n hn
    have h := hsφ n fun h0 => hn (by rw [hb₁]; simp [h0])
    exact ⟨h.1, h.2.trans (by nlinarith)⟩
  · intro n hn
    have h := hsφ' n fun h0 => hn (by rw [hb₂]; simp [h0])
    exact ⟨h.1, h.2.trans (by nlinarith)⟩
  intro U₀ V₀ s t α β hU₀ hV₀ hs ht hα hβ
  have hU₀l : U ≤ U₀ := by rcases hU₀ with rfl | rfl <;> linarith
  have hV₀l : U' ≤ V₀ := by rcases hV₀ with rfl | rfl <;> linarith
  have hU₀u : U₀ ≤ 2 * U := by rcases hU₀ with rfl | rfl <;> linarith
  have hV₀u : V₀ ≤ 2 * U' := by rcases hV₀ with rfl | rfl <;> linarith
  have hUV : U * U' ≤ U₀ * V₀ := mul_le_mul hU₀l hV₀l hU'0.le (by linarith)
  have hUV0 : 0 < U * U' := mul_pos hU0 hU'0
  have hrad : Real.log x ^ Carc / (U₀ * V₀) ≤ Real.log x ^ Carc / (U * U') :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) hUV0 hUV
  have hrad1 : Real.log x ^ Carc / (U * U') ≤ 1 := (div_le_one hUV0).2 hLCarc
  refine hC2x U₀ V₀ θ 1 s t α β (hU38.trans hU₀l) (hU'38.trans hV₀l) ?_ one_ne_zero
    (by simpa using hLC) hs ht (hα.trans (div_le_div_of_nonneg_right hC₇C (by linarith)))
    (hβ.trans (div_le_div_of_nonneg_right hC₇C (by linarith))) ?_
  · calc U₀ * V₀ ≤ (2 * U) * (2 * U') := mul_le_mul hU₀u hV₀u (by linarith) (by linarith)
      _ = 4 * (U * U') := by ring
      _ ≤ x ^ 2 := hUUx
  · intro r u hr₁ hr₂
    have hrR := hR r hr₂
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr₁
    refine lt_of_le_of_lt hrad ?_
    by_cases hu₁ : -(R : ℤ) ≤ u
    · by_cases hu₂ : u ≤ 2 * R
      · exact harc r u hr₁ hrR hu₁ hu₂
      ·
        have h₁ : (2 * r + 1 : ℝ) ≤ u := by
          have : (2 * (r : ℤ) + 1) ≤ u := by omega
          exact_mod_cast this
        have h₂ : 2 < (u : ℝ) / r := by rw [lt_div_iff₀ hr0]; linarith
        refine lt_of_le_of_lt hrad1 ?_
        rw [abs_sub_comm, abs_of_pos (by linarith [hθ.2])]
        linarith [hθ.2]
    ·
      have h₁ : (u : ℝ) ≤ -(r : ℝ) - 1 := by
        have : u ≤ -(r : ℤ) - 1 := by omega
        exact_mod_cast this
      have h₂ : (u : ℝ) / r < -1 := by rw [div_lt_iff₀ hr0]; linarith
      refine lt_of_le_of_lt hrad1 ?_
      rw [abs_of_pos (by linarith [hθ.1])]
      linarith [hθ.1]
theorem energy_le {x L Y H T₀ κ K₃ Ξ₀ CA A₀: ℝ} {j: ℕ} (hx0: 0 < x) (hLx: Real.log x = L)
    (hL7 : 7 ≤ L) (hY1 : 1 ≤ Y) (hY_hi : Y ≤ x * Real.exp (L ^ (0.47 : ℝ))) (hH1 : 1 ≤ H)
    (hT₀H : 2 * Y * L ≤ T₀ * H) (hm : CA + 2 * A₀ + 2 ≤ ((j - 4 : ℕ) : ℝ))
    (hHY4 : H / Y ≤ 4 * κ / x) (hκx : 16 * κ ^ 2 ≤ x) (hLx' : L ^ (CA + 2 * A₀) ≤ x)
    (hK₃ : 0 ≤ K₃) :
    K₃ * (Y * Ξ₀ + ((1 + T₀ * H / (2 * Y)) ^ (j - 4))⁻¹ *
      (1 / H + 2 * Real.log (4 * Y)) * (Y * L ^ CA) + (H / Y) ^ 2 * (Y * L ^ CA)) ≤
      K₃ * (Y * (Ξ₀ + 2 * L ^ (-(2 * A₀)))) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hY0 : 0 < Y := by linarith
  have hlog4Y : Real.log (4 * Y) ≤ 3 * L := by
    have h₁ : Real.log Y ≤ L + L ^ (0.47 : ℝ) := by
      calc Real.log Y ≤ Real.log (x * Real.exp (L ^ (0.47 : ℝ))) :=
            Real.log_le_log hY0 hY_hi
        _ = L + L ^ (0.47 : ℝ) := by
            rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp, hLx]
    have h₂ : L ^ (0.47 : ℝ) ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (0.47 : ℝ) ≤ 1 by norm_num)
    have h₃ : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    rw [Real.log_mul (by norm_num) hY0.ne']
    linarith
  have hQ0 : 0 ≤ 1 / H + 2 * Real.log (4 * Y) := add_nonneg (by positivity) (mul_nonneg zero_le_two (Real.log_nonneg (by linarith)))
  have hQL : 1 / H + 2 * Real.log (4 * Y) ≤ L ^ 2 := by
    have h₁ : 1 / H ≤ 1 := by rw [div_le_one (by linarith)]; exact hH1
    have h₂ : 7 * L ≤ L ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL7 hL0.le
    linarith
  have hTL : L ≤ T₀ * H / (2 * Y) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hZ := inv_pow_mul_le hL1 hTL hQ0 hQL hm
  have hHq := sq_mul_rpow_le hx0 hL0 (div_nonneg (by linarith) hY0.le) hHY4 hκx hLx'
  refine mul_le_mul_of_nonneg_left ?_ hK₃
  have e₁ : ((1 + T₀ * H / (2 * Y)) ^ (j - 4))⁻¹ * (1 / H + 2 * Real.log (4 * Y)) *
      (Y * L ^ CA) = Y * (((1 + T₀ * H / (2 * Y)) ^ (j - 4))⁻¹ *
        (1 / H + 2 * Real.log (4 * Y)) * L ^ CA) := by ring
  have e₂ : (H / Y) ^ 2 * (Y * L ^ CA) = Y * ((H / Y) ^ 2 * L ^ CA) := by ring
  rw [e₁, e₂]
  have h₁ := mul_le_mul_of_nonneg_left hZ hY0.le
  have h₂ := mul_le_mul_of_nonneg_left hHq hY0.le
  linarith
end Erdos408.TwoSided.Arcs
end

section
namespace Erdos408.TwoSided
open Filter
open scoped Classical in
theorem eventually_sum_auxLabels_eq_le (c₀ C₀ vlo vhi: ℝ) (hvlo: 0 < vlo) (m₀: ℕ) :
    ∃ C₇ : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (J : ℕ) (A : ι → Finset (Fin J)), (∀ g, (A g).card ≤ m₀) →
        ∀ n : ℕ, 1 ≤ n →
          ∑ l ∈ (auxLabels P A).filter (fun l => slotProduct A l = n),
              ∏ g, ∏ i ∈ A g, (harmonicMass (P g) * l g i)⁻¹ ≤
            Real.log x ^ C₇ / n := by
  set β : ℝ := max 1 vlo⁻¹ with hβ
  set γ : ℝ := max 1 (m₀ : ℝ) * β with hγ
  have hβ1 : 1 ≤ β := le_max_left _ _
  have hγ1 : 1 ≤ γ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hβ1
  refine ⟨2 * m₀ * C₀ * Real.log γ, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hL
  intro ι _ _ P big hadm J A hA n hn
  set S := (auxLabels P A).filter (fun l => slotProduct A l = n) with hSdef
  set k : ℕ := m₀ * Fintype.card ι with hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hprime : ∀ g, ∀ p ∈ P g, p.Prime := by
    intro g p hp
    by_cases hg : g ∈ big
    · exact (Finset.mem_filter.1 (hadm.2.2.2.2.2.2.2.1 g hg hp)).2
    · exact (Finset.mem_filter.1 (hadm.2.2.2.2.2.2.1 g hg hp)).2
  have hterm : ∀ l ∈ S, ∏ g, ∏ i ∈ A g, (harmonicMass (P g) * l g i)⁻¹ ≤ β ^ k / n := by
    intro l hl
    have hln := (Finset.mem_filter.1 hl).2
    have hcast : (n : ℝ) = ∏ g, ∏ i ∈ A g, (l g i : ℝ) := by
      rw [← hln, slotProduct]
      push_cast
      rfl
    have hsplit : ∏ g, ∏ i ∈ A g, (harmonicMass (P g) * l g i)⁻¹ =
        (∏ g, ∏ _i ∈ A g, (harmonicMass (P g))⁻¹) / n := by
      rw [hcast, div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun g _ => ?_
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_inv _ _
    rw [hsplit]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    calc ∏ g, ∏ _i ∈ A g, (harmonicMass (P g))⁻¹ ≤ ∏ _g : ι, β ^ m₀ := by
          refine Finset.prod_le_prod₀ (fun g _ => Finset.prod_nonneg fun i _ =>
            inv_nonneg.2 (hvlo.le.trans (hadm.2.2.2.2.2.1 g).1)) fun g _ => ?_
          rw [Finset.prod_const]
          have hV := hadm.2.2.2.2.2.1 g
          have hVβ : (harmonicMass (P g))⁻¹ ≤ β :=
            (inv_anti₀ hvlo hV.1).trans (le_max_right _ _)
          exact (pow_le_pow_left₀ (inv_nonneg.2 (hvlo.le.trans hV.1)) hVβ _).trans
            (pow_le_pow_right₀ hβ1 (hA g))
      _ = β ^ k := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
  have hcard : (S.card : ℝ) ≤ max 1 (m₀ : ℝ) ^ k := by
    rcases S.eq_empty_or_nonempty with hS | ⟨l₀, hl₀⟩
    · rw [hS, Finset.card_empty, Nat.cast_zero]
      positivity
    have hl₀n := (Finset.mem_filter.1 hl₀).2
    have hl₀a := Finset.mem_filter.1 hl₀ |>.1
    simp only [auxLabels, Fintype.mem_piFinset] at hl₀a
    have hc : ∀ g, ((P g).filter (· ∣ n)).card ≤ (A g).card := by
      intro g
      refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_image_le (s := A g)
        (f := l₀ g))
      obtain ⟨hpP, hpn⟩ := Finset.mem_filter.1 hp
      have hpp := (hprime g p hpP).prime
      rw [← hl₀n, slotProduct] at hpn
      obtain ⟨g', -, hg'⟩ := (Prime.dvd_finsetProd_iff hpp _).1 hpn
      obtain ⟨i, hi, hgi⟩ := (Prime.dvd_finsetProd_iff hpp _).1 hg'
      have hmem : l₀ g' i ∈ P g' := by simpa [hi] using hl₀a g' i
      have heq : p = l₀ g' i := (Nat.prime_dvd_prime_iff_eq (hprime g p hpP)
        (hprime g' _ hmem)).1 hgi
      have hgg : g' = g := by
        by_contra hne
        exact Finset.disjoint_left.1 (hadm.1 g g' (Ne.symm hne)) hpP (heq ▸ hmem)
      subst hgg
      exact Finset.mem_image.2 ⟨i, hi, heq.symm⟩
    have hsub : S ⊆ Fintype.piFinset fun g =>
        Fintype.piFinset fun i => if i ∈ A g then (P g).filter (· ∣ n) else {1} := by
      intro l hl
      obtain ⟨hla, hln⟩ := Finset.mem_filter.1 hl
      simp only [auxLabels, Fintype.mem_piFinset] at hla
      simp only [Fintype.mem_piFinset]
      intro g i
      have := hla g i
      split_ifs with hi
      · rw [ite_eq_left hi] at this
        refine Finset.mem_filter.2 ⟨this, ?_⟩
        rw [← hln, slotProduct]
        exact (Finset.dvd_prod_of_mem _ hi).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ g))
      · rwa [ite_eq_right hi] at this
    have hpi : (Fintype.piFinset fun g =>
        Fintype.piFinset fun i => if i ∈ A g then (P g).filter (· ∣ n) else {1}).card ≤
          (max 1 m₀) ^ k := by
      rw [Fintype.card_piFinset]
      calc ∏ g, (Fintype.piFinset fun i =>
            if i ∈ A g then (P g).filter (· ∣ n) else {1}).card
          = ∏ g, ((P g).filter (· ∣ n)).card ^ (A g).card := by
            refine Finset.prod_congr rfl fun g _ => ?_
            rw [Fintype.card_piFinset]
            simp only [apply_ite Finset.card, Finset.card_singleton]
            rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
        _ ≤ ∏ _g : ι, (max 1 m₀) ^ m₀ := by
            refine Finset.prod_le_prod fun g _ => ?_
            exact (Nat.pow_le_pow_left ((hc g).trans ((hA g).trans (le_max_right _ _))) _).trans
              (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 m₀)) (hA g))
        _ = (max 1 m₀) ^ k := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    have := (Finset.card_le_card hsub).trans hpi
    calc (S.card : ℝ) ≤ ((max 1 m₀ ^ k : ℕ) : ℝ) := by exact_mod_cast this
      _ = max 1 (m₀ : ℝ) ^ k := by push_cast; rfl
  have hι : (Fintype.card ι : ℝ) ≤ 2 * C₀ * Real.log (Real.log x) := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ big)
    rw [Finset.card_univ] at h
    rw [← h]
    push_cast
    linarith [hadm.2.2.1, hadm.2.2.2.2.1]
  have hγk : γ ^ k ≤ Real.log x ^ (2 * m₀ * C₀ * Real.log γ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hL,
      Real.exp_le_exp, hk]
    push_cast
    have h₀ : (0 : ℝ) ≤ m₀ * Real.log γ := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hγ1)
    nlinarith [mul_le_mul_of_nonneg_left hι h₀]
  calc ∑ l ∈ S, ∏ g, ∏ i ∈ A g, (harmonicMass (P g) * l g i)⁻¹ ≤ S.card • (β ^ k / n) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = S.card * β ^ k / n := by rw [nsmul_eq_mul, mul_div_assoc]
    _ ≤ max 1 (m₀ : ℝ) ^ k * β ^ k / n := by gcongr
    _ = γ ^ k / n := by rw [hγ, mul_pow]
    _ ≤ Real.log x ^ (2 * m₀ * C₀ * Real.log γ) / n := by gcongr
theorem exists_minorArc_bound (C δ A: ℝ) (hC: 0 < C) (hδ: 0 < δ) (hA: 0 < A) :
    ∃ Carc K : ℝ, 0 < Carc ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (U V θ : ℝ) (k : ℤ) (s t : Finset ℤ) (a b : ℤ → ℂ),
        Real.exp (Real.log x ^ δ) ≤ U → Real.exp (Real.log x ^ δ) ≤ V → U * V ≤ x ^ 2 →
        k ≠ 0 → |(k : ℝ)| ≤ Real.log x ^ C →
        (∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U) → (∀ n ∈ t, V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V) →
        ∑ n ∈ s, ‖a n‖ ^ 2 ≤ Real.log x ^ C / U → ∑ n ∈ t, ‖b n‖ ^ 2 ≤ Real.log x ^ C / V →
        (∀ (r : ℕ) (u : ℤ), 1 ≤ r → (r : ℝ) ≤ Real.log x ^ Carc →
          Real.log x ^ Carc / (U * V) < |θ - u / r|) →
        ‖∑ n ∈ s, ∑ v ∈ t, a n * b v *
            Complex.exp (2 * Real.pi * (-(k : ℝ) * θ * n * v : ℝ) * Complex.I)‖ ≤
          K * Real.log x ^ (-A) :=
  Erdos821.P5Core.minorArcTask_proof Erdos821.Blueprint.Analytic.integer_bilinear_proof C δ A
    hC hδ hA
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
open Filter MeasureTheory
noncomputable def comparisonBilinear (x q q₀ : ℝ) {r d : ℕ} (a : Fin r → ℝ)
    (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) {J : ℕ} (A B : ι → Finset (Fin J)) (φ φ' ψ ψ' : ℕ → ℂ) (G : ℕ → ℝ)
    (ψ₁ : ℝ → ℂ) (Y σ : ℝ) : ℂ :=
  ∑ l ∈ auxLabels P (fun g => A g ∪ B g),
    ((∏ g, ∏ i ∈ A g ∪ B g, (harmonicMass (P g) * l g i)⁻¹ : ℝ) : ℂ) *
      (φ (slotProduct A l) * (slotProduct A l : ℂ) ^ (-((σ : ℂ) * Complex.I))) *
      (φ' (slotProduct B l) * (slotProduct B l : ℂ) ^ (-((σ : ℂ) * Complex.I))) *
      ∑ w ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
        endpointCoeff x q q₀ a u v Bc P (fun g => A g ∪ B g)
            (fun p => ψ' (slotProduct B fun g i => p g i.castSucc)) ψ₁ Y σ w *
          ((G (w + slotProduct (fun g => A g ∪ B g) l) : ℂ) *
            markedListWeight P q₀ (unsharedSlots fun g => A g ∪ B g)
              (fun p => ψ (slotProduct A fun g i => p g i.castSucc))
              (w + slotProduct (fun g => A g ∪ B g) l))
namespace Separation
private noncomputable def partPoint (a : ℝ) (m : ℕ) : ℝ :=
  a / 2 + m * (a / 4)
private noncomputable def partStep (a : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  Real.smoothTransition ((z - partPoint a m) / (a / 4))
private noncomputable def partBump (a : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  partStep a m z - partStep a (m + 1) z
private noncomputable def partPiece (a : ℝ) (m : ℕ) (w : ℝ) : ℂ :=
  ((partBump a m (partPoint a m * w) * (partPoint a m * w)⁻¹ : ℝ) : ℂ)
private theorem partStep_eq_zero {a: ℝ} (ha: 0 < a) {m: ℕ} {z: ℝ} (hz: z ≤ partPoint a m) :
    partStep a m z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by positivity))
private theorem partStep_eq_one {a: ℝ} (ha: 0 < a) {m: ℕ} {z: ℝ}
    (hz : partPoint a m + a / 4 ≤ z) : partStep a m z = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
private theorem partPoint_succ (a: ℝ) (m: ℕ): partPoint a (m + 1) = partPoint a m + a / 4 := by
  unfold partPoint
  push_cast
  ring
private theorem lt_of_partBump_ne_zero {a: ℝ} (ha: 0 < a) {m: ℕ} {z: ℝ}
    (hz : partBump a m z ≠ 0) : partPoint a m < z ∧ z < partPoint a m + a / 2 := by
  have hs := partPoint_succ a m
  by_contra h
  rcases not_and_or.1 h with h | h
  · refine hz ?_
    rw [partBump, partStep_eq_zero ha (not_lt.1 h), partStep_eq_zero ha (by linarith)]
    norm_num
  · refine hz ?_
    rw [partBump, partStep_eq_one ha (by linarith), partStep_eq_one ha (by linarith)]
    norm_num
private theorem half_le_partPoint {a: ℝ} (ha: 0 < a) (m: ℕ): a / 2 ≤ partPoint a m := by
  unfold partPoint
  have : 0 ≤ (m : ℝ) * (a / 4) := by positivity
  linarith
private theorem le_of_partPiece_ne_zero {a: ℝ} (ha: 0 < a) {m: ℕ} {w: ℝ}
    (hw : partPiece a m w ≠ 0) : 1 ≤ w ∧ w ≤ 2 := by
  have hy := half_le_partPoint ha m
  have hy0 : 0 < partPoint a m := by linarith
  have hb : partBump a m (partPoint a m * w) ≠ 0 := by
    intro h
    apply hw
    simp [partPiece, h]
  obtain ⟨h₁, h₂⟩ := lt_of_partBump_ne_zero ha hb
  constructor
  · by_contra h
    have : partPoint a m * w < partPoint a m * 1 := mul_lt_mul_of_pos_left (not_le.1 h) hy0
    linarith
  · by_contra h
    have : partPoint a m * 2 < partPoint a m * w := mul_lt_mul_of_pos_left (not_le.1 h) hy0
    linarith
private theorem contDiff_partStep {a: ℝ} (m: ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partStep a m) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
private theorem contDiff_partPiece {a: ℝ} (ha: 0 < a) (m: ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partPiece a m) := by
  have hy0 : 0 < partPoint a m := by linarith [half_le_partPoint ha m]
  have hbump : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w => partBump a m (partPoint a m * w) :=
    ((contDiff_partStep m).sub (contDiff_partStep (m + 1))).comp (contDiff_const.mul contDiff_id)
  refine Complex.ofRealCLM.contDiff.comp ?_
  rw [contDiff_iff_contDiffAt]
  intro w
  rcases lt_or_ge w 1 with hw | hw
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hw] with w' hw'
    by_contra h
    have h' : partPiece a m w' ≠ 0 := by
      rw [partPiece, Ne, Complex.ofReal_eq_zero]
      exact h
    exact absurd (le_of_partPiece_ne_zero ha h').1 (not_le.2 hw')
  · refine hbump.contDiffAt.mul ((contDiff_const.mul contDiff_id).contDiffAt.inv ?_)
    exact (mul_pos hy0 (show (0 : ℝ) < w by linarith)).ne'
private theorem exists_norm_iteratedDeriv_le {f: ℝ → ℂ} (hf: ContDiff ℝ ((⊤ : ℕ∞): WithTop ℕ∞) f)
    (hs : ∀ z, f z ≠ 0 → 1 ≤ z ∧ z ≤ 2) (j : ℕ) :
    ∃ C, ∀ z, ‖iteratedDeriv j f z‖ ≤ C := by
  have hc : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc fun z hz => by
    by_contra h
    exact hz (Set.mem_Icc.2 (hs z h))
  have hcj : HasCompactSupport (iteratedDeriv j f) := by
    rw [iteratedDeriv_eq_iterate]
    clear hs
    induction j with
    | zero => exact hc
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.deriv
  exact (hf.continuous_iteratedDeriv j (by exact_mod_cast le_top)).bounded_above_of_compact_support
    hcj
end Separation
open Separation in
theorem exists_partition (κ: ℝ) (hκ: 1 < κ) :
    ∃ (n : ℕ) (ψ₁ : Fin n → ℝ → ℂ) (y : Fin n → ℝ) (M₁ : ℕ → ℝ),
      (∀ m, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ₁ m) ∧
        (∀ z, ψ₁ m z ≠ 0 → 1 ≤ z ∧ z ≤ 2) ∧
        ∀ (j : ℕ) (z : ℝ), ‖iteratedDeriv j (ψ₁ m) z‖ ≤ M₁ j) ∧
      (∀ m, (4 * κ)⁻¹ ≤ y m ∧ y m ≤ 2 * κ * Real.exp 2) ∧
      ∀ z : ℝ, κ⁻¹ ≤ z → z ≤ κ * Real.exp 2 → ∑ m, ψ₁ m (z / y m) = ((z⁻¹ : ℝ) : ℂ) := by
  set a := κ⁻¹ with ha_def
  set b := κ * Real.exp 2 with hb_def
  have hκ0 : 0 < κ := by linarith
  have ha : 0 < a := inv_pos.2 hκ0
  have hab : a < b := by
    have : a < 1 := inv_lt_one_of_one_lt₀ hκ
    have : 1 < b := one_lt_mul_of_lt_of_le hκ (Real.one_le_exp (by norm_num))
    linarith
  set n := ⌈4 * b / a⌉₊ with hn
  have hsm := fun m : Fin n => contDiff_partPiece ha m
  have hss := fun (m : Fin n) z (h : partPiece a m z ≠ 0) => le_of_partPiece_ne_zero ha h
  choose C hC using fun (m : Fin n) j => exists_norm_iteratedDeriv_le (hsm m) (hss m) j
  refine ⟨n, fun m => partPiece a m, fun m => partPoint a m, fun j => ∑ m, C m j,
    fun m => ⟨hsm m, hss m, fun j z => (hC m j z).trans ?_⟩, fun m => ⟨?_, ?_⟩, ?_⟩
  · refine Finset.single_le_sum (f := fun m => C m j) (fun m' _ => ?_) (Finset.mem_univ m)
    exact (norm_nonneg _).trans (hC m' j 0)
  · refine le_trans ?_ (half_le_partPoint ha m)
    rw [ha_def, mul_inv]
    have : (4 : ℝ)⁻¹ ≤ 2⁻¹ := by norm_num
    calc 4⁻¹ * κ⁻¹ ≤ 2⁻¹ * κ⁻¹ := by gcongr
      _ = κ⁻¹ / 2 := by ring
  ·
    have hm : (m : ℝ) + 1 ≤ n := by exact_mod_cast m.2
    have hn' : (n : ℝ) < 4 * b / a + 1 := Nat.ceil_lt_add_one (by positivity)
    have hma : (m : ℝ) * (a / 4) < b := by
      have : (m : ℝ) < 4 * b / a := by linarith
      rw [lt_div_iff₀ ha] at this
      linarith
    show partPoint a m ≤ 2 * κ * Real.exp 2
    unfold partPoint
    have : a / 2 ≤ b := by linarith
    nlinarith
  · intro z hz₁ hz₂
    have hterm : ∀ m : Fin n, partPiece a m (z / partPoint a m) =
        ((partBump a m z * z⁻¹ : ℝ) : ℂ) := by
      intro m
      have hy0 : partPoint a m ≠ 0 := by linarith [half_le_partPoint ha m]
      rw [partPiece, mul_div_cancel₀ z hy0]
    simp only [hterm]
    rw [← Complex.ofReal_sum, ← Finset.sum_mul]
    congr 1
    have htel : ∑ m : Fin n, partBump a m z = partStep a 0 z - partStep a n z :=
      (Fin.sum_univ_eq_sum_range (fun m => partBump a m z) n).trans
        (Finset.sum_range_sub' (fun m => partStep a m z) n)
    rw [htel, partStep_eq_one ha, partStep_eq_zero ha]
    · ring
    · unfold partPoint
      have : 4 * b / a ≤ n := Nat.le_ceil _
      rw [div_le_iff₀ ha] at this
      linarith
    · unfold partPoint
      push_cast
      linarith
namespace Separation
private theorem eventually_log_add_mul_le (κ K: ℝ) (hK: 0 ≤ K) :
    ∀ᶠ x : ℝ in atTop,
      Real.log κ + K * Real.log (Real.log x) * Real.log x ^ (0.46 : ℝ) ≤ Real.log x := by
  have ho := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.54)).bound
    (show (0 : ℝ) < 1 / (2 * (K + 1)) by positivity))
  filter_upwards [Real.tendsto_log_atTop.eventually ho,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * |Real.log κ| + 1)] with x hx hL
  set L := Real.log x
  have hL1 : 1 ≤ L := by linarith [abs_nonneg (Real.log κ)]
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  rw [Real.norm_of_nonneg hlogL, Real.norm_of_nonneg (by positivity)] at hx
  have hsplit : L ^ (0.54 : ℝ) * L ^ (0.46 : ℝ) = L := by
    rw [← Real.rpow_add hL0]
    norm_num
  have h46 : 0 ≤ L ^ (0.46 : ℝ) := by positivity
  have h₁ : K * Real.log L * L ^ (0.46 : ℝ) ≤ K * (1 / (2 * (K + 1))) * L := by
    calc K * Real.log L * L ^ (0.46 : ℝ)
        ≤ K * (1 / (2 * (K + 1)) * L ^ (0.54 : ℝ)) * L ^ (0.46 : ℝ) := by gcongr
      _ = K * (1 / (2 * (K + 1))) * (L ^ (0.54 : ℝ) * L ^ (0.46 : ℝ)) := by ring
      _ = K * (1 / (2 * (K + 1))) * L := by rw [hsplit]
  have h₂ : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have h₃ : K * (1 / (2 * (K + 1))) * L ≤ 1 / 2 * L := mul_le_mul_of_nonneg_right h₂ hL0.le
  linarith [le_abs_self (Real.log κ)]
theorem eventually_mul_slotProduct_le (c₀ C₀ vlo vhi κ: ℝ) (hκ: 0 < κ) (m₀: ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (J : ℕ) (C : ι → Finset (Fin J)), (∀ g, (C g).card ≤ m₀) → (∀ g ∉ big, C g = ∅) →
        ∀ l ∈ auxLabels P C, κ * slotProduct C l ≤ x := by
  filter_upwards [eventually_log_add_mul_le κ (m₀ * |C₀|) (by positivity),
    eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0]
    with x hx hx0 hL0 hT0
  simp only [Function.comp_apply] at hT0
  intro ι _ _ P big hadm J C hC hCb l hl
  set E := Real.exp (Real.log x ^ (0.46 : ℝ)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hgi : ∀ g, ∏ i ∈ C g, (l g i : ℝ) ≤ if g ∈ big then E ^ m₀ else 1 := by
    intro g
    split_ifs with hg
    · calc ∏ i ∈ C g, (l g i : ℝ) ≤ ∏ _i ∈ C g, E := by
            refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
            have h := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hl g) i
            simp only [hi, ↓reduceIte] at h
            exact (mem_primesIcc.1 (hadm.2.2.2.2.2.2.2.1 g hg h)).2.2
        _ = E ^ (C g).card := Finset.prod_const _
        _ ≤ E ^ m₀ := pow_le_pow_right₀ hE1 (hC g)
    · rw [hCb g hg, Finset.prod_empty]
  have hprod : (slotProduct C l : ℝ) ≤ (E ^ m₀) ^ big.card := by
    unfold slotProduct
    push_cast
    calc ∏ g, ∏ i ∈ C g, (l g i : ℝ) ≤ ∏ g, if g ∈ big then E ^ m₀ else 1 :=
          Finset.prod_le_prod₀ (fun g _ => Finset.prod_nonneg fun i _ => by positivity)
            fun g _ => hgi g
      _ = (E ^ m₀) ^ big.card := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hT : (big.card : ℝ) ≤ |C₀| * Real.log (Real.log x) := by
    have h := hadm.2.2.2.2.1
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) hT0)
  have hpow : (E ^ m₀) ^ big.card ≤ Real.exp (m₀ * |C₀| * Real.log (Real.log x) *
      Real.log x ^ (0.46 : ℝ)) := by
    rw [← pow_mul, hE, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    have : 0 ≤ Real.log x ^ (0.46 : ℝ) := by positivity
    calc ((m₀ : ℝ) * big.card) * Real.log x ^ (0.46 : ℝ)
        ≤ ((m₀ : ℝ) * (|C₀| * Real.log (Real.log x))) * Real.log x ^ (0.46 : ℝ) := by gcongr
      _ = _ := by ring
  have hxκ : Real.exp (m₀ * |C₀| * Real.log (Real.log x) * Real.log x ^ (0.46 : ℝ)) ≤ x / κ := by
    rw [le_div_iff₀ hκ, ← Real.exp_log hκ, ← Real.exp_add, ← Real.exp_log hx0]
    rw [Real.exp_log hx0]
    calc Real.exp (_ + Real.log κ) ≤ Real.exp (Real.log x) := Real.exp_le_exp.2 (by linarith)
      _ = x := Real.exp_log hx0
  have := hprod.trans (hpow.trans hxκ)
  rw [le_div_iff₀ hκ] at this
  linarith
end Separation
end Erdos408.TwoSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
