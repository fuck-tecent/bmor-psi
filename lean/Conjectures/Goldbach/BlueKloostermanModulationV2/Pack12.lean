import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 12 of 64).
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/Defs.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory Filter Topology
open Erdos287.BesselTransform (LogTest derivativeBudget)

noncomputable def gR (R m : ℕ) : ℝ := (Nat.gcd R m : ℝ)

noncomputable def Zpar (R m : ℕ) (H J : ℝ) : ℝ := H * Real.sqrt R / Real.sqrt ((m : ℝ) * J)

noncomputable def Xm (R m : ℕ) : ℝ := max 1 ((R : ℝ) ^ 2 / (gR R m * m))

noncomputable def XJ (R : ℕ) (J : ℝ) : ℝ := max 1 ((R : ℝ) / J)

noncomputable def Tsh (R m : ℕ) (H J : ℝ) : ℝ :=
  H * Real.sqrt R / (Real.sqrt (max (m : ℝ) ((R : ℝ) ^ 2 / gR R m)) * Real.sqrt (max J (R : ℝ)))

noncomputable def Ypar (R m : ℕ) (H J : ℝ) : ℝ := Zpar R m H J / 14

noncomputable def Z0 : ℝ := 10000

noncomputable def starRHS (ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ) : ℝ :=
  (1 + |τ|) ^ (7 : ℕ) * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε *
    max 1 (Tsh R m H J) ^ (1/2 : ℝ) * (H * Real.sqrt R) * Anorm J γ *
      Real.sqrt (1 + Real.sqrt (gR R m * m) / R) * Real.sqrt (1 + J / R)

noncomputable def excBand : Set ℝ := Set.Icc (3/16) (1/4)

noncomputable def regBand : Set ℝ := Set.Ici (1/4)

noncomputable def excW (X r : ℝ) : ℝ := X ^ (2 * Real.sqrt (1/4 - r))

noncomputable def regW (T r : ℝ) : ℝ :=
  1 / Real.cosh (Real.pi * Real.sqrt (r - 1/4)) / (1 + Real.sqrt (r - 1/4) / T) ^ 4

noncomputable def xarg (R m j c : ℕ) : ℝ :=
  4 * Real.pi * Real.sqrt ((m : ℝ) * j) / ((c : ℝ) * Real.sqrt R)

noncomputable def geomSumL (R m : ℕ) (s : ℤ) (J l : ℝ) (φ : ℝ → ℂ) (β : ℕ → ℂ) : ℂ :=
  ∑ j ∈ Jd J, β j *
    ∑ i ∈ Finset.range ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (l * Real.sqrt R)⌋₊,
      if (i+1).Coprime R then
        S (i+1) (m : ZMod (i+1)) ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹) *
          (((1 : ℝ) / (((i+1 : ℕ) : ℝ) * Real.sqrt R) : ℝ) : ℂ) * φ (xarg R m j (i+1))
      else 0

noncomputable def geomSum (R m : ℕ) (s : ℤ) (J : ℝ) {Y : ℝ} (g : LogTest Y) (β : ℕ → ℂ) : ℂ :=
  geomSumL R m s J (Real.exp (-10) / Y) g.physical β

noncomputable def Dg {Y : ℝ} (g : LogTest Y) : ℝ :=
  2 * Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g

noncomputable def sgnC (s : ℤ) : ℂ := if s = 1 then 1 else ((2 / Real.pi : ℝ) : ℂ)

def IsProbe (u : ℝ) (ψ : ℝ → ℂ) : Prop :=
  Continuous ψ ∧ (∀ y, ψ y ≠ 0 → u ≤ y ∧ y ≤ 2 * u) ∧ ∀ y, ‖ψ y‖ ≤ 1

noncomputable def geoKernel (g h : ℝ → ℂ) (α β x : ℝ) (r s : ℝ) : ℂ :=
  (1 / (r * Real.sqrt (1 + s ^ 2)) : ℝ) •
    (g r * (starRingEnd ℂ) (h (x ^ 2 / (r * (1 + s ^ 2)))) *
      Complex.exp ((2 * Real.pi * Complex.I) *
        ((s * (α * r + β * (x ^ 2 / (r * (1 + s ^ 2)))) : ℝ) : ℂ)))

noncomputable def geoProfile (g h : ℝ → ℂ) (α β x : ℝ) : ℂ :=
  ∫ r in Set.Ioi (0 : ℝ), ∫ s : ℝ, geoKernel g h α β x r s

noncomputable def logMass (g : ℝ → ℂ) : ℝ := ∫ y in Set.Ioi (0 : ℝ), ‖g y‖ ^ 2 / y

noncomputable def GramM (R m : ℕ) (u : ℝ) (ψ : ℝ → ℂ) : ℂ :=
  (logMass ψ : ℂ) + ∑ i ∈ Finset.range ⌊(m : ℝ) / u⌋₊,
    if R ∣ i + 1 then
      (starRingEnd ℂ) (S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))) *
        (((1 : ℝ) / ((i+1 : ℕ) : ℝ) : ℝ) : ℂ) * geoProfile ψ ψ 1 1 ((m : ℝ) / ((i+1 : ℕ) : ℝ))
    else 0

noncomputable def petSumL (R m L : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L,
    if R ∣ i + 1 then
      ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) * min 1 ((m : ℝ) / ((i+1 : ℕ) : ℝ))
    else 0

structure SpecData where
  μ : ℕ → ℤ → ℕ → Measure ℝ
  ν : ℕ → ℤ → ℝ → (ℕ → ℂ) → ℕ → Measure ℝ
  mult : ℕ → ℤ → (Y : ℝ) → LogTest Y → ℕ → ℝ → ℂ
  maass : ℕ → ℕ → ℤ → ℝ → (ℕ → ℂ) → (Y : ℝ) → LogTest Y → ℕ → ℂ
  holo : ℕ → ℕ → ℤ → ℝ → (ℕ → ℂ) → (Y : ℝ) → LogTest Y → ℂ
  pet : ℕ → ℕ → ℕ → ℝ

def TracePt (R m : ℕ) (s : ℤ) (J Y : ℝ) : Prop :=
  0 < R ∧ 0 < m ∧ 1/2 ≤ J ∧ (s = 1 ∨ s = -1) ∧ 1 ≤ Y

def KuzTrace (D : SpecData) : Prop :=
  ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y), TracePt R m s J Y →
    Tendsto (fun U : ℕ => D.holo R m s J β Y g - D.maass R m s J β Y g U) atTop
      (𝓝 (sgnC s * geomSum R m s J g β))

def SpecCauchy (D : SpecData) : Prop :=
  ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (ρ : ℝ → ℝ),
    TracePt R m s J Y → Continuous ρ → (∀ r, 0 < ρ r) →
    ‖D.maass R m s J β Y g U‖ ≤
      Real.sqrt (∫ r, ‖D.mult R s Y g U r‖ * ρ r ∂D.μ R m U) *
        Real.sqrt (∫ r, ‖D.mult R s Y g U r‖ / ρ r ∂D.ν R s J β U)

def SpecSupport (D : SpecData) : Prop :=
  (∀ (R : ℕ) (n : ℤ) (U : ℕ), 0 < R → n ≠ 0 →
    IsFiniteMeasure (D.μ R n U) ∧ D.μ R n U (Set.Icc (3/16) (U : ℝ))ᶜ = 0) ∧
  (∀ (R : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (U : ℕ), 0 < R → 1/2 ≤ J → (s = 1 ∨ s = -1) →
    IsFiniteMeasure (D.ν R s J β U) ∧ D.ν R s J β U (Set.Icc (3/16) (U : ℝ))ᶜ = 0)

def SpecProfile (D : SpecData) : Prop :=
  ∀ (R : ℕ) (s : ℤ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (r : ℝ), 0 < R → (s = 1 ∨ s = -1) → 1 ≤ Y →
    (r ∈ excBand → ‖D.mult R s Y g U r‖ ≤ Dg g * Y ^ (2 * Real.sqrt (1/4 - r))) ∧
    (1/4 ≤ r → ‖D.mult R s Y g U r‖ ≤ Dg g * regW 1 r)

def ExcCoercive (D : SpecData) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (n : ℤ) (U : ℕ) (X : ℝ), 0 < R → n ≠ 0 → 1 ≤ X →
    ∃ ψ : ℝ → ℂ, IsProbe (1 / max 100 X) ψ ∧
      ∫ r in excBand, excW X r ∂D.μ R n U ≤ K * ‖GramM R n.natAbs (1 / max 100 X) ψ‖

def RegWindows (D : SpecData) : Prop :=
  ∃ K u₀ : ℝ, 0 < K ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
    ∀ (R : ℕ) (n : ℤ) (U : ℕ) (T B : ℝ), 0 < R → n ≠ 0 → 1 ≤ T →
      (∀ (u : ℝ) (ψ : ℝ → ℂ), u₀ ≤ u → u ≤ 1 / u₀ → IsProbe u ψ → ‖GramM R n.natAbs u ψ‖ ≤ B) →
        ∫ r in regBand, regW T r ∂D.μ R n U ≤ K * (1 + T) ^ 2 * B

def JSide (D : SpecData) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (U : ℕ), 0 < R → 1/2 ≤ J → (s = 1 ∨ s = -1) →
    ∫ r in excBand, excW (XJ R J) r ∂D.ν R s J β U + ∫ r in regBand, regW 1 r ∂D.ν R s J β U ≤
      K * (1 + J / R) * Anorm J β ^ 2

def PeterssonDiag (D : SpecData) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m w : ℕ) (B : ℝ), 0 < R → 0 < m → 1 ≤ w →
    (∀ L : ℕ, petSumL R m L ≤ B) → 0 ≤ D.pet R m w ∧ D.pet R m w ≤ K * (1 + B)

def HoloBound (D : SpecData) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) (B : ℝ),
    TracePt R m s J Y → 0 ≤ B → (∀ w : ℕ, 1 ≤ w → D.pet R m w ≤ B) →
      ‖D.holo R m s J β Y g‖ ≤ K * Dg g * Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β

structure SpecOK (D : SpecData) : Prop where
  trace : KuzTrace D
  cauchy : SpecCauchy D
  support : SpecSupport D
  profile : SpecProfile D
  excCoercive : ExcCoercive D
  regWindows : RegWindows D
  jSide : JSide D
  petDiag : PeterssonDiag D
  holo : HoloBound D

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/LeafArith.lean (this project)
section
namespace BlueMod.Exc

namespace LeafArith

lemma one_le_gR {R : ℕ} (m : ℕ) (hR : 0 < R) : (1 : ℝ) ≤ gR R m := by
  unfold gR; exact_mod_cast Nat.gcd_pos_of_pos_left m hR

lemma log_le {δ x P : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) (hxP : x ≤ P) :
    1 + Real.log x ≤ (1 + 1 / δ) * P ^ δ := by
  have hlog : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ
  have hpow : x ^ δ ≤ P ^ δ := Real.rpow_le_rpow (by linarith) hxP hδ.le
  have h1 : (1 : ℝ) ≤ P ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have : x ^ δ / δ ≤ P ^ δ / δ := div_le_div_of_nonneg_right hpow hδ.le
  calc 1 + Real.log x ≤ P ^ δ + P ^ δ / δ := by linarith
    _ = (1 + 1 / δ) * P ^ δ := by ring

lemma mXm {R m : ℕ} (hR : 0 < R) (hm : 0 < m) :
    max (m : ℝ) ((R : ℝ) ^ 2 / gR R m) = m * Xm R m := by
  have hg := one_le_gR m hR
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold Xm
  rw [mul_max_of_nonneg _ _ hm'.le, mul_one]
  congr 1
  field_simp

lemma JXJ {R : ℕ} {J : ℝ} (hJ : 0 < J) : max J (R : ℝ) = J * XJ R J := by
  unfold XJ
  rw [mul_max_of_nonneg _ _ hJ.le, mul_one]
  congr 1
  field_simp

lemma Y_sq_div {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hJ : 0 < J) :
    Ypar R m H J ^ 2 / (Xm R m * XJ R J) = Tsh R m H J ^ 2 / 196 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hXm : 1 ≤ Xm R m := le_max_left _ _
  have hXJ : 1 ≤ XJ R J := le_max_left _ _
  have e1 : Real.sqrt ((m : ℝ) * Xm R m) ^ 2 = (m : ℝ) * Xm R m := Real.sq_sqrt (by positivity)
  have e2 : Real.sqrt (J * XJ R J) ^ 2 = J * XJ R J := Real.sq_sqrt (by positivity)
  have e3 : Real.sqrt ((m : ℝ) * J) ^ 2 = (m : ℝ) * J := Real.sq_sqrt (by positivity)
  have hT : Tsh R m H J = H * Real.sqrt R / (Real.sqrt ((m : ℝ) * Xm R m) * Real.sqrt (J * XJ R J)) := by
    unfold Tsh; rw [mXm hR hm, JXJ hJ]
  rw [hT, Ypar, Zpar, div_pow, div_pow, div_pow, mul_pow (Real.sqrt ((m : ℝ) * Xm R m)), e1, e2, e3]
  have : 0 < Xm R m := by linarith
  have : 0 < XJ R J := by linarith
  field_simp
  ring

lemma maxY_le {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 ≤ H) (hJ : 0 < J) :
    max 1 (Ypar R m H J ^ 2 / (Xm R m * XJ R J)) ^ (1/4 : ℝ) ≤ max 1 (Tsh R m H J) ^ (1/2 : ℝ) := by
  have hT0 : 0 ≤ Tsh R m H J := by unfold Tsh; positivity
  have hle : max 1 (Ypar R m H J ^ 2 / (Xm R m * XJ R J)) ≤ max 1 (Tsh R m H J) ^ (2 : ℝ) := by
    rw [Real.rpow_two, Y_sq_div hR hm hJ]
    apply max_le
    · exact one_le_pow₀ (le_max_left _ _)
    · have h1 : Tsh R m H J ^ 2 / 196 ≤ Tsh R m H J ^ 2 := by
        have : 0 ≤ Tsh R m H J ^ 2 := sq_nonneg _
        linarith
      exact h1.trans (pow_le_pow_left₀ hT0 (le_max_right _ _) 2)
  calc max 1 (Ypar R m H J ^ 2 / (Xm R m * XJ R J)) ^ (1/4 : ℝ)
      ≤ (max 1 (Tsh R m H J) ^ (2 : ℝ)) ^ (1/4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hle (by norm_num)
    _ = max 1 (Tsh R m H J) ^ (1/2 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]; norm_num

lemma RmXm_le {R m : ℕ} (hR : 0 < R) (hm : 0 < m) :
    (R : ℝ) * m * Xm R m ≤ ((R : ℝ) * Real.sqrt R * m) ^ 2 := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg := one_le_gR m hR
  have hgm : 0 < gR R m * m := by positivity
  have hX : Xm R m ≤ (R : ℝ) ^ 2 := by
    unfold Xm
    apply max_le (one_le_pow₀ hR1)
    rw [div_le_iff₀ hgm]
    have : (1 : ℝ) ≤ gR R m * m := one_le_mul_of_one_le_of_one_le hg hm1
    have h0 : (0 : ℝ) ≤ (R : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hsR2 : Real.sqrt (R : ℝ) ^ 2 = R := Real.sq_sqrt (by positivity)
  have : ((R : ℝ) * Real.sqrt R * m) ^ 2 = (R : ℝ) * m * R ^ 2 * m := by
    rw [mul_pow, mul_pow, hsR2]; ring
  rw [this]
  have h0 : (R : ℝ) * m * Xm R m ≤ R * m * R ^ 2 :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have h1 : (R : ℝ) * m * R ^ 2 ≤ R * m * R ^ 2 * m := le_mul_of_one_le_right (by positivity) hm1
  linarith

lemma gmXm_le {R m : ℕ} (hR : 0 < R) (hm : 0 < m) :
    1 + Real.sqrt (gR R m * m * Xm R m) / R ≤ 2 * (1 + Real.sqrt (gR R m * m) / R) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hg := one_le_gR m hR
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hgm : 0 < gR R m * m := by positivity
  have hgmX : gR R m * m * Xm R m ≤ gR R m * m + (R : ℝ) ^ 2 := by
    unfold Xm
    rw [mul_max_of_nonneg _ _ hgm.le, mul_one]
    apply max_le (by nlinarith)
    rw [mul_div_cancel₀ _ hgm.ne']; nlinarith
  have hsq : Real.sqrt (gR R m * m * Xm R m) ≤ Real.sqrt (gR R m * m) + R := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt hgm.le
    have h0 : 0 ≤ Real.sqrt (gR R m * m) := Real.sqrt_nonneg _
    nlinarith
  have : Real.sqrt (gR R m * m * Xm R m) / R ≤ Real.sqrt (gR R m * m) / R + 1 := by
    rw [div_add_one hRpos.ne']; exact div_le_div_of_nonneg_right hsq hRpos.le
  have h0 : 0 ≤ Real.sqrt (gR R m * m) / R := by positivity
  linarith

lemma third_le {R m : ℕ} {ε P : ℝ} (hR : 0 < R) (hm : 0 < m) (hε : 0 < ε) (hP : 0 < P)
    (hRP : (R : ℝ) * Real.sqrt R * m ≤ 2 * P) :
    Real.sqrt (((R : ℝ) * m * Xm R m) ^ (ε / 8) * (1 + Real.sqrt (gR R m * m * Xm R m) / R))
      ≤ 2 ^ (ε / 8) * P ^ (ε / 8) * (Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (gR R m * m) / R)) := by
  have hXm : 1 ≤ Xm R m := le_max_left _ _
  have hRmX0 : 0 ≤ (R : ℝ) * m * Xm R m := by positivity
  have hRmX : (R : ℝ) * m * Xm R m ≤ (2 * P) ^ 2 :=
    (RmXm_le hR hm).trans (pow_le_pow_left₀ (by positivity) hRP 2)
  rw [Real.sqrt_mul (by positivity)]
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) (by positivity)
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hRmX0]
    calc ((R : ℝ) * m * Xm R m) ^ (ε / 8 * (1 / 2)) ≤ ((2 * P) ^ (2 : ℝ)) ^ (ε / 8 * (1 / 2)) := by
          apply Real.rpow_le_rpow hRmX0 _ (by positivity)
          rw [Real.rpow_two]; exact hRmX
      _ = 2 ^ (ε / 8) * P ^ (ε / 8) := by
          rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hP.le]
          congr 2 <;> ring
  · rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (gmXm_le hR hm)

lemma P_bounds {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 1 ≤ H) (hJ : 1/2 ≤ J)
    (hZ : Z0 ≤ Zpar R m H J) :
    1 ≤ 2 * Ypar R m H J ∧ 2 * Ypar R m H J ≤ (R : ℝ) * m * J * (H * Real.sqrt R) ∧
      (R : ℝ) * Real.sqrt R * m ≤ 2 * ((R : ℝ) * m * J * (H * Real.sqrt R)) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsR : 1 ≤ Real.sqrt (R : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hR1
  have hC1 : 1 ≤ H * Real.sqrt R := one_le_mul_of_one_le_of_one_le hH hsR
  have hRm1 : (1 : ℝ) ≤ (R : ℝ) * m := one_le_mul_of_one_le_of_one_le hR1 hm1
  have hRmJ : (1 : ℝ) / 2 ≤ (R : ℝ) * m * J := by nlinarith
  have hmJpos : 0 < (m : ℝ) * J := by positivity
  have hsmJpos : 0 < Real.sqrt ((m : ℝ) * J) := Real.sqrt_pos.2 hmJpos
  have hsmJ_half : 1 / 2 ≤ Real.sqrt ((m : ℝ) * J) := by
    rw [Real.le_sqrt (by norm_num) hmJpos.le]; nlinarith
  have hZle : Zpar R m H J ≤ 2 * (H * Real.sqrt R) := by
    unfold Zpar
    rw [div_le_iff₀ hsmJpos]; nlinarith
  have hCle : H * Real.sqrt R ≤ 2 * ((R : ℝ) * m * J * (H * Real.sqrt R)) := by nlinarith
  have hY : Ypar R m H J = Zpar R m H J / 14 := rfl
  have hZ0 : Z0 = 10000 := rfl
  refine ⟨by rw [hY]; linarith, by rw [hY]; linarith, ?_⟩
  have h1 : (1 : ℝ) ≤ 2 * J * H := by nlinarith
  have h0 : 0 ≤ (R : ℝ) * Real.sqrt R * m := by positivity
  have : (R : ℝ) * Real.sqrt R * m * 1 ≤ (R : ℝ) * Real.sqrt R * m * (2 * J * H) :=
    mul_le_mul_of_nonneg_left h1 h0
  linarith

end LeafArith

open LeafArith in
theorem exc_arith' (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (H J : ℝ),
    0 < R → 0 < m → 1 ≤ H → 1/2 ≤ J → (m : ℝ) * J ≤ H ^ 2 * R → Z0 ≤ Zpar R m H J →
    (1 + Real.log (2 * Ypar R m H J)) * max 1 (Ypar R m H J ^ 2 / (Xm R m * XJ R J)) ^ (1/4 : ℝ) *
        Real.sqrt (((R : ℝ) * m * Xm R m) ^ (ε / 8) * (1 + Real.sqrt (gR R m * m * Xm R m) / R))
      ≤ K * (((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε * max 1 (Tsh R m H J) ^ (1/2 : ℝ) *
          Real.sqrt (1 + Real.sqrt (gR R m * m) / R)) := by
  have hδpos : 0 < 7 * ε / 8 := by positivity
  refine ⟨(1 + 1 / (7 * ε / 8)) * 2 ^ (ε / 8) * Real.sqrt 2, by positivity, ?_⟩
  intro R m H J hR hm hH hJ _ hZ
  obtain ⟨h2Y1, h2YP, hRP⟩ := P_bounds hR hm hH hJ hZ
  have hPpos : 0 < (R : ℝ) * m * J * (H * Real.sqrt R) := by linarith
  have hA1 := log_le hδpos h2Y1 h2YP
  have hA1nn : 0 ≤ 1 + Real.log (2 * Ypar R m H J) := by
    have := Real.log_nonneg h2Y1; linarith
  have hA2 := maxY_le hR hm (by linarith : (0 : ℝ) ≤ H) (by linarith : (0 : ℝ) < J)
  have hA3 := third_le hR hm hε hPpos hRP
  have hPe : ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (7 * ε / 8) *
      ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (ε / 8) =
        ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε := by
    rw [← Real.rpow_add hPpos]; congr 1; ring
  calc _ ≤ ((1 + 1 / (7 * ε / 8)) * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (7 * ε / 8)) *
          max 1 (Tsh R m H J) ^ (1/2 : ℝ) *
          (2 ^ (ε / 8) * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (ε / 8) *
            (Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (gR R m * m) / R))) :=
        mul_le_mul (mul_le_mul hA1 hA2 (by positivity) (by positivity)) hA3 (Real.sqrt_nonneg _)
          (by positivity)
    _ = (1 + 1 / (7 * ε / 8)) * 2 ^ (ε / 8) * Real.sqrt 2 *
          ((((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (7 * ε / 8) *
            ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (ε / 8)) *
          max 1 (Tsh R m H J) ^ (1/2 : ℝ) * Real.sqrt (1 + Real.sqrt (gR R m * m) / R)) := by ring
    _ = _ := by rw [hPe]

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/LeafMellin.lean (this project)
section
open MeasureTheory Set Filter Topology
open scoped FourierTransform
open Erdos287.BesselTransform (LogTest derivativeBudget)

namespace BlueMod.Exc

namespace LeafMellin

open scoped ContDiff

lemma iteratedDeriv_cexp_mul_real (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => Complex.exp (c * u)) = fun u : ℝ => c ^ n * Complex.exp (c * u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c u := by
      simpa using ((hasDerivAt_id u).ofReal_comp).const_mul c
    have h : HasDerivAt (fun u : ℝ => Complex.exp (c * u)) (Complex.exp (c * u) * c) u := h1.cexp
    rw [(h.const_mul (c ^ n)).deriv]
    ring

lemma norm_iteratedDeriv_cexp_mul_real (c : ℂ) (hc : c.re = 0) (n : ℕ) (u : ℝ) :
    ‖iteratedDeriv n (fun u : ℝ => Complex.exp (c * u)) u‖ = ‖c‖ ^ n := by
  rw [iteratedDeriv_cexp_mul_real, norm_mul, norm_pow, Complex.norm_exp]
  simp [hc]

lemma norm_iteratedDeriv_mul_le' {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ)
    (x : ℝ) {A B : ℝ} (hA : ∀ i ≤ n, ‖iteratedDeriv i f x‖ ≤ A)
    (hB : ∀ i ≤ n, ‖iteratedDeriv i g x‖ ≤ B) :
    ‖iteratedDeriv n (fun y => f y * g y) x‖ ≤ 2 ^ n * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := n) (mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have h1 := hA i hi'
        have h2 := hB (n - i) (Nat.sub_le n i)
        have h3 : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (norm_nonneg _) (by positivity)
    _ = 2 ^ n * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose n

lemma exists_bound_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (N : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ N, ∀ x, ‖iteratedDeriv i f x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hc.exists_bound_iteratedFDeriv hf N
  exact ⟨M, hM0, fun i hi x => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hM i hi x⟩

lemma iteratedDeriv_eq_zero_of_notMem {f : ℝ → ℂ} {n : ℕ} {x : ℝ} (hx : x ∉ tsupport f) :
    iteratedDeriv n f x = 0 := by
  have h : iteratedFDeriv ℝ n f x = 0 := by
    by_contra h
    exact hx (support_iteratedFDeriv_subset n (Function.mem_support.2 h))
  rw [iteratedDeriv_eq_iteratedFDeriv, h]
  rfl

lemma integral_norm_le_of_bound {g : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b)
    (hg : ∀ x, x ∈ Icc a b → ‖g x‖ ≤ c) (hz : ∀ x, x ∉ Icc a b → g x = 0) :
    ∫ x, ‖g x‖ ≤ c * (b - a) := by
  have h1 : ∀ x, ‖g x‖ ≤ (Icc a b).indicator (fun _ => c) x := by
    intro x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]; exact hg x hx
    · rw [indicator_of_notMem hx, hz x hx, norm_zero]
  calc ∫ x, ‖g x‖ ≤ ∫ x, (Icc a b).indicator (fun _ => c) x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
          ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
          (ae_of_all _ h1)
    _ = c * (b - a) := by
        rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]

lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hc : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hc
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma integrable_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (iteratedDeriv n f) :=
  (hf.continuous_iteratedDeriv n (mod_cast le_top)).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv hc n)

variable {W : ℝ → ℂ}

noncomputable def Pw (W : ℝ → ℂ) (v : ℝ) : ℂ := ((Real.exp v : ℝ) : ℂ) * W (Real.exp v)

noncomputable def Ew (τ v : ℝ) : ℂ := phase (τ * Real.exp v)

noncomputable def Fw (W : ℝ → ℂ) (τ v : ℝ) : ℂ := Pw W v * Ew τ v

lemma omega_smooth (hW : GoodWeight W) : ContDiff ℝ ∞ W := contDiff_infty.2 hW.1

lemma Pw_contDiff (hW : GoodWeight W) : ContDiff ℝ ∞ (Pw W) :=
  (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).mul ((omega_smooth hW).comp Real.contDiff_exp)

lemma Ew_contDiff (τ : ℝ) : ContDiff ℝ ∞ (Ew τ) := by
  unfold Ew phase
  exact Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp)))

lemma norm_Ew (τ v : ℝ) : ‖Ew τ v‖ = 1 := by
  unfold Ew phase
  rw [Complex.norm_exp]
  simp

lemma Pw_eq_zero (hW : GoodWeight W) {v : ℝ} (hv : v ∉ Icc (Real.log (1/2)) (Real.log (5/2))) :
    Pw W v = 0 := by
  unfold Pw
  have : W (Real.exp v) = 0 := by
    by_contra h
    have hs := hW.2 (Function.mem_support.2 h)
    apply hv
    constructor
    · rw [Real.log_le_iff_le_exp (by norm_num)]; exact hs.1
    · rw [Real.le_log_iff_exp_le (by norm_num)]; exact hs.2
  rw [this, mul_zero]

lemma Pw_hasCompactSupport (hW : GoodWeight W) : HasCompactSupport (Pw W) :=
  HasCompactSupport.intro isCompact_Icc fun _ hv => Pw_eq_zero hW hv

lemma Fw_eq_zero (hW : GoodWeight W) (τ : ℝ) {v : ℝ}
    (hv : v ∉ Icc (Real.log (1/2)) (Real.log (5/2))) : Fw W τ v = 0 := by
  unfold Fw; rw [Pw_eq_zero hW hv, zero_mul]

lemma tsupport_Fw (hW : GoodWeight W) (τ : ℝ) :
    tsupport (Fw W τ) ⊆ Icc (Real.log (1/2)) (Real.log (5/2)) := by
  apply closure_minimal _ isClosed_Icc
  intro v hv
  by_contra h
  exact hv (Fw_eq_zero hW τ h)

lemma Fw_contDiff (hW : GoodWeight W) (τ : ℝ) : ContDiff ℝ ∞ (Fw W τ) :=
  (Pw_contDiff hW).mul (Ew_contDiff τ)

lemma Fw_hasCompactSupport (hW : GoodWeight W) (τ : ℝ) : HasCompactSupport (Fw W τ) :=
  HasCompactSupport.intro isCompact_Icc fun _ hv => Fw_eq_zero hW τ hv

lemma iteratedDeriv_const_mul_exp (τ : ℝ) (k : ℕ) (v : ℝ) :
    iteratedDeriv k (fun v => τ * Real.exp v) v = τ * Real.exp v := by
  rw [iteratedDeriv_const_mul_field τ Real.exp, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]

lemma Ew_deriv_bound (τ v : ℝ) (i : ℕ) (hi : i ≤ 8) :
    ‖iteratedDeriv i (Ew τ) v‖ ≤ (Nat.factorial 8 : ℝ) * (2 * Real.pi) ^ 8 *
      (1 + |τ| * Real.exp v) ^ 8 := by
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I with hc
  have hEw : Ew τ = (fun y : ℝ => Complex.exp (c * y)) ∘ (fun v => τ * Real.exp v) := by
    funext v; simp [Ew, phase, c]
  have hcn : ‖c‖ = 2 * Real.pi := by
    rw [hc, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  have hcre : c.re = 0 := by simp [c]
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith
  set D := 1 + |τ| * Real.exp v with hD
  have hD1 : 1 ≤ D := by
    have := abs_nonneg τ; have := Real.exp_pos v
    have : 0 ≤ |τ| * Real.exp v := by positivity
    linarith
  have hgc : ContDiff ℝ ∞ (fun y : ℝ => Complex.exp (c * y)) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hfc : ContDiff ℝ ∞ (fun v : ℝ => τ * Real.exp v) := contDiff_const.mul Real.contDiff_exp
  have key := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (f := fun v : ℝ => τ * Real.exp v) hgc
    hfc (mod_cast le_top) v (C := (2 * Real.pi) ^ 8) (D := D)
    (fun k hk => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedDeriv_cexp_mul_real c hcre, hcn]
      exact pow_le_pow_right₀ h2pi (hk.trans hi))
    (fun k hk1 _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_exp, Real.norm_eq_abs,
        abs_mul, abs_of_pos (Real.exp_pos v)]
      have : |τ| * Real.exp v ≤ D := by linarith
      exact this.trans (le_self_pow₀ hD1 (by omega : k ≠ 0)))
  rw [← hEw, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at key
  refine key.trans ?_
  have h1 : (Nat.factorial i : ℝ) ≤ Nat.factorial 8 := by exact_mod_cast Nat.factorial_le hi
  have h2 : D ^ i ≤ D ^ 8 := pow_le_pow_right₀ hD1 hi
  have h3 : (0 : ℝ) ≤ (2 * Real.pi) ^ 8 := by positivity
  calc (Nat.factorial i : ℝ) * (2 * Real.pi) ^ 8 * D ^ i
      ≤ (Nat.factorial 8 : ℝ) * (2 * Real.pi) ^ 8 * D ^ 8 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 (by positivity) (by positivity)
    _ = _ := rfl

lemma Fw_L1_bounds (hW : GoodWeight W) : ∃ A₀ A₈ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₈ ∧ ∀ τ : ℝ,
    ∫ v, ‖Fw W τ v‖ ≤ A₀ ∧ ∫ v, ‖iteratedDeriv 8 (Fw W τ) v‖ ≤ A₈ * (1 + |τ|) ^ 8 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedDeriv (Pw_contDiff hW) (Pw_hasCompactSupport hW) 8
  have hab : Real.log (1/2) ≤ Real.log (5/2) := Real.log_le_log (by norm_num) (by norm_num)
  have hba : 0 ≤ Real.log (5/2) - Real.log (1/2) := by linarith
  refine ⟨M * (Real.log (5/2) - Real.log (1/2)),
    2 ^ 8 * M * ((Nat.factorial 8 : ℝ) * (2 * Real.pi) ^ 8 * (5/2) ^ 8) *
      (Real.log (5/2) - Real.log (1/2)), by positivity, by positivity, fun τ => ⟨?_, ?_⟩⟩
  · apply integral_norm_le_of_bound hab
    · intro v _
      have := hM 0 (Nat.zero_le _) v
      rw [iteratedDeriv_zero] at this
      unfold Fw; rw [norm_mul, norm_Ew, mul_one]; exact this
    · intro v hv; exact Fw_eq_zero hW τ hv
  · have hL : 0 ≤ 1 + |τ| := by positivity
    have := integral_norm_le_of_bound (g := iteratedDeriv 8 (Fw W τ)) (a := Real.log (1/2))
      (b := Real.log (5/2))
      (c := 2 ^ 8 * M * ((Nat.factorial 8 : ℝ) * (2 * Real.pi) ^ 8 * (5/2 * (1 + |τ|)) ^ 8)) hab
      ?_ ?_
    · refine this.trans (le_of_eq ?_)
      ring
    · intro v hv
      have hev : Real.exp v ≤ 5/2 := by
        have := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 5/2)).1 hv.2
        exact this
      have hD : 1 + |τ| * Real.exp v ≤ 5/2 * (1 + |τ|) := by
        have := abs_nonneg τ
        nlinarith
      have hD0 : 0 ≤ 1 + |τ| * Real.exp v := by positivity
      have hF : Fw W τ = fun y => Pw W y * Ew τ y := rfl
      rw [hF]
      refine norm_iteratedDeriv_mul_le' (Pw_contDiff hW) (Ew_contDiff τ) 8 v
        (fun i hi => hM i hi v) (fun i hi => (Ew_deriv_bound τ v i hi).trans ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hD 8) (by positivity)
    · intro v hv
      exact iteratedDeriv_eq_zero_of_notMem (fun h => hv (tsupport_Fw hW τ h))

lemma weight_bound {x y A L : ℝ} (hL : 1 ≤ L) (hy0 : 0 ≤ y) (h1 : y ≤ A)
    (h2 : (1 + |x| ^ 8) * y ≤ A * L ^ 8) :
    y * (1 + |x|) ^ 6 ≤ 2 ^ 7 * A * L ^ 6 * (1 + (x / L) ^ 2)⁻¹ := by
  have hL0 : 0 < L := by linarith
  have hA : 0 ≤ A := hy0.trans h1
  have hx2 : (x / L) ^ 2 = (|x| / L) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  rw [hx2]
  set t := |x| with ht
  have ht0 : 0 ≤ t := abs_nonneg x
  have hpos : 0 < 1 + (t / L) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  rcases le_or_gt t L with htL | htL
  · have h3 : (1 + t) ^ 6 ≤ 2 ^ 6 * L ^ 6 := by
      calc (1 + t) ^ 6 ≤ (2 * L) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
        _ = 2 ^ 6 * L ^ 6 := by ring
    have h4 : (t / L) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; exact pow_le_pow_left₀ ht0 htL 2
    calc y * (1 + t) ^ 6 * (1 + (t / L) ^ 2) ≤ A * (2 ^ 6 * L ^ 6) * 2 := by
          apply mul_le_mul (mul_le_mul h1 h3 (by positivity) hA) (by linarith) (by positivity)
            (by positivity)
      _ = 2 ^ 7 * A * L ^ 6 := by ring
  · have ht1 : 1 ≤ t := by linarith
    have h3 : (1 + t) ^ 6 ≤ 2 ^ 6 * t ^ 6 := by
      calc (1 + t) ^ 6 ≤ (2 * t) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
        _ = 2 ^ 6 * t ^ 6 := by ring
    have h4 : 1 ≤ (t / L) ^ 2 := by
      rw [div_pow, one_le_div (by positivity)]; exact pow_le_pow_left₀ hL0.le htL.le 2
    have h5 : y * t ^ 8 ≤ A * L ^ 8 := by
      have : y * t ^ 8 ≤ (1 + t ^ 8) * y := by nlinarith
      linarith
    calc y * (1 + t) ^ 6 * (1 + (t / L) ^ 2) ≤ y * (2 ^ 6 * t ^ 6) * (2 * (t / L) ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h3 hy0) (by linarith) (by positivity)
            (by positivity)
      _ = 2 ^ 7 * (y * t ^ 8) / L ^ 2 := by field_simp
      _ ≤ 2 ^ 7 * (A * L ^ 8) / L ^ 2 := by gcongr
      _ = 2 ^ 7 * A * L ^ 6 := by field_simp

lemma integral_weight (A L : ℝ) (hL : 0 < L) :
    Integrable (fun x : ℝ => 2 ^ 7 * A * L ^ 6 * (1 + (x / L) ^ 2)⁻¹) ∧
    ∫ x : ℝ, 2 ^ 7 * A * L ^ 6 * (1 + (x / L) ^ 2)⁻¹ = 2 ^ 7 * A * L ^ 6 * (L * Real.pi) := by
  have hi : Integrable (fun x : ℝ => (1 + (x / L) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hL.ne'
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) L,
    integral_univ_inv_one_add_sq, abs_of_pos hL, smul_eq_mul]

theorem fourier_core (hW : GoodWeight W) : ∃ K : ℝ, 0 < K ∧ ∀ τ : ℝ,
    Integrable (𝓕 (Fw W τ)) ∧
    Integrable (fun ξ : ℝ => ‖𝓕 (Fw W τ) ξ‖ * (1 + |ξ|) ^ 6) ∧
    ∫ ξ : ℝ, ‖𝓕 (Fw W τ) ξ‖ * (1 + |ξ|) ^ 6 ≤ K * (1 + |τ|) ^ 7 ∧
    ∀ v : ℝ, ∫ ξ : ℝ, 𝐞 (ξ * v) • 𝓕 (Fw W τ) ξ = Fw W τ v := by
  obtain ⟨A₀, A₈, hA₀, hA₈, hA⟩ := Fw_L1_bounds hW
  refine ⟨2 ^ 7 * (A₀ + A₈) * Real.pi + 1, by positivity, fun τ => ?_⟩
  set L := 1 + |τ| with hL
  have hL1 : 1 ≤ L := by have := abs_nonneg τ; linarith
  have hF := Fw_contDiff hW τ
  have hFc := Fw_hasCompactSupport hW τ
  have hFint : Integrable (Fw W τ) := hF.continuous.integrable_of_hasCompactSupport hFc
  obtain ⟨hI0, hI8⟩ := hA τ
  have hdec0 : ∀ ξ, ‖𝓕 (Fw W τ) ξ‖ ≤ A₀ + A₈ := fun ξ =>
    (Real.norm_fourier_le_integral_norm _ ξ).trans (by linarith)
  have hdec : ∀ ξ : ℝ, (1 + |ξ| ^ 8) * ‖𝓕 (Fw W τ) ξ‖ ≤ (A₀ + A₈) * L ^ 8 := by
    intro ξ
    refine (Real.one_add_pow_mul_norm_fourier_le (n := 8) (contDiff_infty.1 hF 8)
      (fun k _ => integrable_iteratedDeriv hF hFc k) ξ).trans ?_
    have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL1
    have hpi : ((2 * Real.pi) ^ 8)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    have h8 : 0 ≤ ∫ v, ‖iteratedDeriv 8 (Fw W τ) v‖ := integral_nonneg fun _ => norm_nonneg _
    have h0 : (∫ v, ‖Fw W τ v‖) ≤ A₀ * L ^ 8 := hI0.trans (le_mul_of_one_le_right hA₀ hL8)
    calc (∫ v, ‖Fw W τ v‖) + ((2 * Real.pi) ^ 8)⁻¹ * ∫ v, ‖iteratedDeriv 8 (Fw W τ) v‖
        ≤ A₀ * L ^ 8 + 1 * (A₈ * L ^ 8) := add_le_add h0 (mul_le_mul hpi hI8 h8 (by norm_num))
      _ = (A₀ + A₈) * L ^ 8 := by ring
  have hpt : ∀ ξ : ℝ, ‖𝓕 (Fw W τ) ξ‖ * (1 + |ξ|) ^ 6 ≤
      2 ^ 7 * (A₀ + A₈) * L ^ 6 * (1 + (ξ / L) ^ 2)⁻¹ :=
    fun ξ => weight_bound hL1 (norm_nonneg _) (hdec0 ξ) (hdec ξ)
  have hcontF : Continuous (𝓕 (Fw W τ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hFint
  obtain ⟨hmaj, hmajI⟩ := integral_weight (A₀ + A₈) L (by linarith)
  have hwI : Integrable (fun ξ : ℝ => ‖𝓕 (Fw W τ) ξ‖ * (1 + |ξ|) ^ 6) := by
    refine hmaj.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact (hcontF.norm.mul ((continuous_const.add continuous_abs).pow 6)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt ξ
  have hFI : Integrable (𝓕 (Fw W τ)) := by
    refine hwI.mono' hcontF.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    have : 1 ≤ (1 + |ξ|) ^ 6 := one_le_pow₀ (by have := abs_nonneg ξ; linarith)
    exact le_mul_of_one_le_right (norm_nonneg _) this
  refine ⟨hFI, hwI, ?_, ?_⟩
  · calc ∫ ξ : ℝ, ‖𝓕 (Fw W τ) ξ‖ * (1 + |ξ|) ^ 6
        ≤ ∫ ξ : ℝ, 2 ^ 7 * (A₀ + A₈) * L ^ 6 * (1 + (ξ / L) ^ 2)⁻¹ :=
          integral_mono hwI hmaj hpt
      _ = 2 ^ 7 * (A₀ + A₈) * L ^ 6 * (L * Real.pi) := hmajI
      _ ≤ (2 ^ 7 * (A₀ + A₈) * Real.pi + 1) * L ^ 7 := by
          have h7 : 0 ≤ L ^ 7 := by positivity
          have : (2 ^ 7 * (A₀ + A₈) * Real.pi + 1) * L ^ 7 =
              2 ^ 7 * (A₀ + A₈) * L ^ 6 * (L * Real.pi) + L ^ 7 := by ring
          rw [this]; linarith
  · intro v
    have h := congrFun (hF.continuous.fourierInv_fourier_eq hFint hFI) v
    rw [Real.fourierInv_eq] at h
    rw [← h]
    congr 1
    funext ξ
    congr 2
    rw [RCLike.inner_apply]
    simp [mul_comm]

noncomputable def bump : ContDiffBump (5/2 : ℝ) := ⟨3/2, 8/5, by norm_num, by norm_num⟩

noncomputable def chi (x : ℝ) : ℂ := ((bump x : ℝ) : ℂ)

lemma chi_contDiff : ContDiff ℝ ∞ chi := Complex.ofRealCLM.contDiff.comp bump.contDiff

lemma chi_hasCompactSupport : HasCompactSupport chi :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

lemma chi_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 4) : chi x = 1 := by
  unfold chi
  rw [bump.one_of_mem_closedBall]
  · simp
  · rw [Real.closedBall_eq_Icc]
    have h1 : bump.rIn = 3/2 := rfl
    rw [h1]
    constructor <;> linarith [hx.1, hx.2]

lemma chi_support {x : ℝ} (hx : chi x ≠ 0) : x ∈ Ioo (9/10 : ℝ) (41/10) := by
  have h : bump x ≠ 0 := by
    intro h0; apply hx; unfold chi; rw [h0]; simp
  have h2 : x ∈ Function.support bump := h
  rw [bump.support_eq, Real.ball_eq_Ioo] at h2
  have h1 : bump.rOut = 8/5 := rfl
  rw [h1] at h2
  constructor <;> linarith [h2.1, h2.2]

lemma fourierChar_neg_mul (ξ : ℝ) :
    (fun u : ℝ => ((𝐞 (-(ξ * u)) : Circle) : ℂ)) =
      fun u : ℝ => Complex.exp ((-2 * Real.pi * ξ * Complex.I : ℂ) * u) := by
  funext u
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

noncomputable def prof (a ξ u : ℝ) : ℂ := chi (u + a) * ((𝐞 (-(ξ * u)) : Circle) : ℂ)

lemma prof_eq (a ξ : ℝ) : prof a ξ = fun u : ℝ => (fun y => chi (y + a)) u *
    (fun u : ℝ => Complex.exp ((-2 * Real.pi * ξ * Complex.I : ℂ) * u)) u := by
  funext u
  unfold prof
  rw [← fourierChar_neg_mul]

lemma shift_contDiff (a : ℝ) : ContDiff ℝ ∞ (fun y => chi (y + a)) :=
  chi_contDiff.comp (contDiff_id.add contDiff_const)

lemma cexp_contDiff (c : ℂ) : ContDiff ℝ ∞ (fun u : ℝ => Complex.exp (c * u)) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

lemma prof_contDiff (a ξ : ℝ) : ContDiff ℝ ∞ (prof a ξ) := by
  rw [prof_eq]; exact (shift_contDiff a).mul (cexp_contDiff _)

lemma prof_eq_zero {a ξ u : ℝ} (hu : u ∉ Icc (9/10 - a) (41/10 - a)) : prof a ξ u = 0 := by
  unfold prof
  have : chi (u + a) = 0 := by
    by_contra h
    have := chi_support h
    exact hu ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [this, zero_mul]

lemma prof_hasCompactSupport (a ξ : ℝ) : HasCompactSupport (prof a ξ) :=
  HasCompactSupport.intro isCompact_Icc fun _ hu => prof_eq_zero hu

lemma tsupport_prof (a ξ : ℝ) : tsupport (prof a ξ) ⊆ Icc (9/10 - a) (41/10 - a) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  by_contra h
  exact hu (prof_eq_zero h)

noncomputable def testFn (Y a ξ : ℝ) (hwin : ∀ u, u + a ∈ Ioo (9/10 : ℝ) (41/10) →
    Real.exp (-10) ≤ Y * Real.exp u ∧ Y * Real.exp u ≤ Real.exp 10 ∧ Real.exp u ≤ 1 / 100) :
    LogTest Y where
  profile := prof a ξ
  smooth := prof_contDiff a ξ
  compact := prof_hasCompactSupport a ξ
  window u hu := hwin u (chi_support (left_ne_zero_of_mul hu))

lemma prof_budget : ∃ K : ℝ, 0 < K ∧ ∀ a ξ : ℝ,
    (∑ j ∈ Finset.range 7, ∫ u, ‖iteratedDeriv j (prof a ξ) u‖) ≤ K * (1 + |ξ|) ^ 6 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedDeriv chi_contDiff chi_hasCompactSupport 6
  refine ⟨7 * (2 ^ 6 * M * (2 * Real.pi) ^ 6 * (16/5)) + 1, by positivity, fun a ξ => ?_⟩
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith
  have hξ : (1 : ℝ) ≤ 2 * Real.pi * (1 + |ξ|) := by
    have := abs_nonneg ξ; nlinarith
  set c : ℂ := -2 * Real.pi * ξ * Complex.I with hc
  have hcre : c.re = 0 := by simp [c]
  have hcn : ‖c‖ ≤ 2 * Real.pi * (1 + |ξ|) := by
    have : ‖c‖ = 2 * Real.pi * |ξ| := by
      rw [hc, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      simp
    rw [this]; nlinarith [Real.pi_pos]
  have hterm : ∀ j ∈ Finset.range 7, ∫ u, ‖iteratedDeriv j (prof a ξ) u‖ ≤
      2 ^ 6 * M * (2 * Real.pi) ^ 6 * (16/5) * (1 + |ξ|) ^ 6 := by
    intro j hj
    have hj6 : j ≤ 6 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hab : 9/10 - a ≤ 41/10 - a := by linarith
    have := integral_norm_le_of_bound (g := iteratedDeriv j (prof a ξ)) hab
      (c := 2 ^ 6 * M * (2 * Real.pi * (1 + |ξ|)) ^ 6) ?_ ?_
    · refine this.trans (le_of_eq ?_)
      ring
    · intro u _
      rw [prof_eq]
      have hb := norm_iteratedDeriv_mul_le' (shift_contDiff a) (cexp_contDiff c) j u (A := M)
        (B := (2 * Real.pi * (1 + |ξ|)) ^ 6)
        (fun i hi => by rw [iteratedDeriv_comp_add_const]; exact hM i (hi.trans hj6) _)
        (fun i hi => by
          rw [norm_iteratedDeriv_cexp_mul_real c hcre]
          calc ‖c‖ ^ i ≤ (2 * Real.pi * (1 + |ξ|)) ^ i := pow_le_pow_left₀ (norm_nonneg _) hcn i
            _ ≤ (2 * Real.pi * (1 + |ξ|)) ^ 6 := pow_le_pow_right₀ hξ (hi.trans hj6))
      refine hb.trans ?_
      have : (2 : ℝ) ^ j ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hj6
      have h0 : 0 ≤ M * (2 * Real.pi * (1 + |ξ|)) ^ 6 := by positivity
      calc (2 : ℝ) ^ j * M * (2 * Real.pi * (1 + |ξ|)) ^ 6
          = 2 ^ j * (M * (2 * Real.pi * (1 + |ξ|)) ^ 6) := by ring
        _ ≤ 2 ^ 6 * (M * (2 * Real.pi * (1 + |ξ|)) ^ 6) := mul_le_mul_of_nonneg_right this h0
        _ = 2 ^ 6 * M * (2 * Real.pi * (1 + |ξ|)) ^ 6 := by ring
    · intro u hu
      exact iteratedDeriv_eq_zero_of_notMem (fun h => hu (tsupport_prof a ξ h))
  calc (∑ j ∈ Finset.range 7, ∫ u, ‖iteratedDeriv j (prof a ξ) u‖)
      ≤ ∑ _j ∈ Finset.range 7, 2 ^ 6 * M * (2 * Real.pi) ^ 6 * (16/5) * (1 + |ξ|) ^ 6 :=
        Finset.sum_le_sum hterm
    _ = 7 * (2 ^ 6 * M * (2 * Real.pi) ^ 6 * (16/5)) * (1 + |ξ|) ^ 6 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (7 * (2 ^ 6 * M * (2 * Real.pi) ^ 6 * (16/5)) + 1) * (1 + |ξ|) ^ 6 := by
        have : 0 ≤ (1 + |ξ|) ^ 6 := by positivity
        nlinarith

lemma testFn_budget_eq (Y a ξ : ℝ) (hwin) :
    derivativeBudget (testFn Y a ξ hwin) =
      ∑ j ∈ Finset.range 7, ∫ u, ‖iteratedDeriv j (prof a ξ) u‖ := rfl

lemma testFn_physical (Y a ξ : ℝ) (hwin) {x : ℝ} (hx : 0 < x) :
    (testFn Y a ξ hwin).physical x =
      chi (Real.log x + a) * ((𝐞 (-(ξ * Real.log x)) : Circle) : ℂ) := by
  simp [Erdos287.BesselTransform.LogTest.physical, hx, testFn, prof]

lemma exp_nine_half_le : Real.exp (9/2) ≤ 100 := by
  have h1 : Real.exp (9/2) ^ 2 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 9 ≤ (2.7182818286 : ℝ) ^ 9 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 9
  have h3 : (2.7182818286 : ℝ) ^ 9 ≤ 100 ^ 2 := by norm_num
  have h4 : Real.exp (9/2) ^ 2 ≤ 100 ^ 2 := by rw [h1]; linarith
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1 h4

lemma window_ok {Z : ℝ} (hZ : 10000 ≤ Z) : ∀ u, u + Real.log Z ∈ Ioo (9/10 : ℝ) (41/10) →
    Real.exp (-10) ≤ Z / 14 * Real.exp u ∧ Z / 14 * Real.exp u ≤ Real.exp 10 ∧
      Real.exp u ≤ 1 / 100 := by
  intro u hu
  have hZpos : 0 < Z := by linarith
  have hw : Real.exp (u + Real.log Z) = Z * Real.exp u := by
    rw [Real.exp_add, Real.exp_log hZpos, mul_comm]
  have hlo : Real.exp (1/2) ≤ Z * Real.exp u := by
    rw [← hw]; exact Real.exp_le_exp.2 (lt_trans (by norm_num) hu.1).le
  have hhi : Z * Real.exp u ≤ Real.exp (9/2) := by
    rw [← hw]; exact Real.exp_le_exp.2 (lt_trans hu.2 (by norm_num)).le
  have h1 : (1 : ℝ) ≤ Real.exp (1/2) := Real.one_le_exp (by norm_num)
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by have := Real.add_one_le_exp (5 : ℝ); linarith
  have h10 : (14 : ℝ) ≤ Real.exp 10 := by
    have : Real.exp 10 = Real.exp 5 * Real.exp 5 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hm10 : Real.exp (-10) ≤ 1 / 14 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h10
  have h92 : Real.exp (9/2) ≤ Real.exp 10 := Real.exp_le_exp.2 (by norm_num)
  have h100 := exp_nine_half_le
  refine ⟨?_, ?_, ?_⟩
  · have : Z / 14 * Real.exp u = Z * Real.exp u / 14 := by ring
    rw [this]; linarith
  · have : Z / 14 * Real.exp u = Z * Real.exp u / 14 := by ring
    rw [this]
    have : 0 ≤ Z * Real.exp u := by positivity
    linarith
  · have hle : Z * Real.exp u ≤ 100 := hhi.trans h100
    have : 10000 * Real.exp u ≤ Z * Real.exp u :=
      mul_le_mul_of_nonneg_right hZ (Real.exp_pos u).le
    linarith

noncomputable def aj (R m : ℕ) (H : ℝ) (j : ℕ) : ℝ :=
  4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (H * Real.sqrt R)

noncomputable def gTerm (R m : ℕ) (s : ℤ) (φ : ℝ → ℂ) (j i : ℕ) : ℂ :=
  if (i+1).Coprime R then
    S (i+1) (m : ZMod (i+1)) ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹) *
      (((1 : ℝ) / (((i+1 : ℕ) : ℝ) * Real.sqrt R) : ℝ) : ℂ) * φ (xarg R m j (i+1))
  else 0

noncomputable def tTerm (W : ℝ → ℂ) (R m : ℕ) (H τ : ℝ) (s : ℤ) (j i : ℕ) : ℂ :=
  if (i+1).Coprime R then
    W ((i+1 : ℕ) / H) * phase (τ * ((i+1 : ℕ) / H)) *
      S (i+1) (m : ZMod (i+1)) ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹)
  else 0

lemma inner_eq (W : ℝ → ℂ) (R m : ℕ) (H τ : ℝ) (s : ℤ) (j : ℕ) :
    BlueMod.inner W R m H τ s j =
      ∑ i ∈ Finset.range ⌈(5/2 : ℝ) * H⌉₊, tTerm W R m H τ s j i := rfl

lemma geomSumL_eq (R m : ℕ) (s : ℤ) (J l : ℝ) (φ : ℝ → ℂ) (β : ℕ → ℂ) :
    geomSumL R m s J l φ β = ∑ j ∈ Jd J, β j *
      ∑ i ∈ Finset.range ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (l * Real.sqrt R)⌋₊,
        gTerm R m s φ j i := rfl

lemma sum_range_eq_of_vanish {f : ℕ → ℂ} {N₀ N₁ N₂ : ℕ} (h1 : N₀ ≤ N₁) (h2 : N₀ ≤ N₂)
    (hf : ∀ i, N₀ ≤ i → f i = 0) : ∑ i ∈ Finset.range N₁, f i = ∑ i ∈ Finset.range N₂, f i := by
  have key : ∀ N, N₀ ≤ N → ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range N₀, f i := by
    intro N hN
    rw [← Finset.sum_range_add_sum_Ico _ hN,
      Finset.sum_eq_zero (fun i hi => hf i (Finset.mem_Ico.1 hi).1), add_zero]
  rw [key N₁ h1, key N₂ h2]

lemma integrable_char_smul {f : ℝ → ℂ} (hf : Integrable f) (v : ℝ) :
    Integrable (fun ξ : ℝ => 𝐞 (ξ * v) • f ξ) := by
  have := (Real.fourierIntegral_convergent_iff (μ := volume) (f := f) (-v)).2 hf
  refine this.congr (ae_of_all _ fun ξ => ?_)
  simp only
  congr 2
  rw [inner_neg_right, neg_neg, RCLike.inner_apply]
  simp [mul_comm]

lemma chi_arg_one {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 < H) (hJ : 0 < J)
    {j : ℕ} (hj1 : J ≤ j) (hj2 : (j : ℝ) ≤ 2 * J) {c : ℝ} (hc : 0 < c) (hq1 : 1/2 ≤ c / H)
    (hq2 : c / H ≤ 5/2) :
    chi (Real.log (4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (c * Real.sqrt R)) +
      Real.log (Zpar R m H J)) = 1 := by
  apply chi_one
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hjpos : (0 : ℝ) < j := by linarith
  have hsR := Real.sqrt_pos.2 hRpos
  have hsmJ : 0 < Real.sqrt ((m : ℝ) * J) := Real.sqrt_pos.2 (by positivity)
  have hsmj : 0 < Real.sqrt ((m : ℝ) * j) := Real.sqrt_pos.2 (by positivity)
  have hx : 0 < 4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (c * Real.sqrt R) := by positivity
  have hZ : 0 < Zpar R m H J := by unfold Zpar; positivity
  rw [← Real.log_mul hx.ne' hZ.ne']
  have hprod : 4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (c * Real.sqrt R) * Zpar R m H J =
      4 * Real.pi * (H / c) * (Real.sqrt ((m : ℝ) * j) / Real.sqrt ((m : ℝ) * J)) := by
    unfold Zpar; field_simp
  have hρ1 : 1 ≤ Real.sqrt ((m : ℝ) * j) / Real.sqrt ((m : ℝ) * J) := by
    rw [le_div_iff₀ hsmJ, one_mul]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hρ2 : Real.sqrt ((m : ℝ) * j) / Real.sqrt ((m : ℝ) * J) ≤ 3/2 := by
    rw [div_le_iff₀ hsmJ, Real.sqrt_le_left (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    nlinarith
  have hHc1 : 2/5 ≤ H / c := by
    rw [le_div_iff₀ hc]; rw [div_le_iff₀ hH] at hq2; linarith
  have hHc2 : H / c ≤ 2 := by
    rw [div_le_iff₀ hc]; rw [le_div_iff₀ hH] at hq1; linarith
  have hpi1 := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have he1 := Real.exp_one_lt_d9
  have he2 := Real.exp_one_gt_d9
  have hpos : 0 < 4 * Real.pi * (H / c) * (Real.sqrt ((m : ℝ) * j) / Real.sqrt ((m : ℝ) * J)) := by
    positivity
  constructor
  · rw [Real.le_log_iff_exp_le (by rw [hprod]; exact hpos), hprod]
    have : (4 : ℝ) * 3 * (2/5) * 1 ≤
        4 * Real.pi * (H / c) * (Real.sqrt ((m : ℝ) * j) / Real.sqrt ((m : ℝ) * J)) := by
      gcongr
    linarith
  · rw [Real.log_le_iff_le_exp (by rw [hprod]; exact hpos), hprod]
    have h4 : (54 : ℝ) ≤ Real.exp 4 := by
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have := pow_le_pow_left₀ (by norm_num) he2.le 4
      norm_num at this
      linarith
    have : 4 * Real.pi * (H / c) * (Real.sqrt ((m : ℝ) * j) / Real.sqrt ((m : ℝ) * J)) ≤
        (4 : ℝ) * 3.15 * 2 * (3/2) := by
      gcongr
    linarith

lemma term_identity (hW : GoodWeight W) {τ : ℝ} (hFI : Integrable (𝓕 (Fw W τ)))
    (hinv : ∀ v : ℝ, ∫ ξ : ℝ, 𝐞 (ξ * v) • 𝓕 (Fw W τ) ξ = Fw W τ v)
    {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 < H) (hJ : 0 < J)
    (Y : ℝ) (hwin : ∀ u, u + Real.log (Zpar R m H J) ∈ Ioo (9/10 : ℝ) (41/10) →
      Real.exp (-10) ≤ Y * Real.exp u ∧ Y * Real.exp u ≤ Real.exp 10 ∧ Real.exp u ≤ 1 / 100)
    (s : ℤ) (γ : ℕ → ℂ) {j : ℕ} (hj1 : J ≤ j) (hj2 : (j : ℝ) ≤ 2 * J) (i : ℕ) :
    Integrable (fun ξ : ℝ => 𝓕 (Fw W τ) ξ * ((γ j * ((𝐞 (ξ * Real.log (aj R m H j)) : Circle) : ℂ)) *
        gTerm R m s (testFn Y (Real.log (Zpar R m H J)) ξ hwin).physical j i)) ∧
    ((H * Real.sqrt R : ℝ) : ℂ) * ∫ ξ : ℝ, 𝓕 (Fw W τ) ξ *
        ((γ j * ((𝐞 (ξ * Real.log (aj R m H j)) : Circle) : ℂ)) *
          gTerm R m s (testFn Y (Real.log (Zpar R m H J)) ξ hwin).physical j i) =
      γ j * tTerm W R m H τ s j i := by
  by_cases hc : (i+1).Coprime R
  swap
  · simp [gTerm, tTerm, hc]
  set a := Real.log (Zpar R m H J) with ha
  set c : ℝ := ((i+1 : ℕ) : ℝ) with hcdef
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hjpos : (0 : ℝ) < j := by linarith
  have hsR := Real.sqrt_pos.2 hRpos
  have hsmj : 0 < Real.sqrt ((m : ℝ) * j) := Real.sqrt_pos.2 (by positivity)
  set x := xarg R m j (i+1) with hx
  have hxdef : x = 4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (c * Real.sqrt R) := rfl
  have hxpos : 0 < x := by rw [hxdef]; positivity
  have hajpos : 0 < aj R m H j := by unfold aj; positivity
  have hratio : aj R m H j / x = c / H := by
    rw [hxdef]; unfold aj; field_simp
  have hv : Real.log (aj R m H j) + -Real.log x = Real.log (c / H) := by
    rw [← sub_eq_add_neg, ← Real.log_div hajpos.ne' hxpos.ne', hratio]
  set Sv := S (i+1) (m : ZMod (i+1)) ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹)
  set r : ℂ := (((1 : ℝ) / (c * Real.sqrt R) : ℝ) : ℂ) with hr
  set K0 : ℂ := γ j * Sv * r * chi (Real.log x + a) with hK0
  have hfun : (fun ξ : ℝ => 𝓕 (Fw W τ) ξ * ((γ j * ((𝐞 (ξ * Real.log (aj R m H j)) : Circle) : ℂ)) *
        gTerm R m s (testFn Y a ξ hwin).physical j i)) =
      fun ξ : ℝ => K0 * (𝐞 (ξ * Real.log (c / H)) • 𝓕 (Fw W τ) ξ) := by
    funext ξ
    have hg : gTerm R m s (testFn Y a ξ hwin).physical j i =
        Sv * r * (chi (Real.log x + a) * ((𝐞 (-(ξ * Real.log x)) : Circle) : ℂ)) := by
      simp only [gTerm, ite_eq_left hc]
      rw [← hx, testFn_physical _ _ _ _ hxpos]
    have hee : ((𝐞 (ξ * Real.log (aj R m H j)) : Circle) : ℂ) *
        ((𝐞 (-(ξ * Real.log x)) : Circle) : ℂ) = ((𝐞 (ξ * Real.log (c / H)) : Circle) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← hv, mul_add, mul_neg]
    rw [hg, Circle.smul_def, smul_eq_mul, ← hee, hK0]
    ring
  have hint : Integrable (fun ξ : ℝ => K0 * (𝐞 (ξ * Real.log (c / H)) • 𝓕 (Fw W τ) ξ)) :=
    (integrable_char_smul hFI _).const_mul K0
  refine ⟨hfun ▸ hint, ?_⟩
  rw [hfun, integral_const_mul, hinv]
  have hcH : 0 < c / H := div_pos hc0 hH
  have hF : Fw W τ (Real.log (c / H)) = ((c / H : ℝ) : ℂ) * W (c / H) * phase (τ * (c / H)) := by
    unfold Fw Pw Ew; rw [Real.exp_log hcH]
  rw [hF]
  simp only [tTerm, ite_eq_left hc]
  rw [← hcdef]
  by_cases hWz : W (c / H) = 0
  · rw [hWz]; ring
  have hsupp := hW.2 (Function.mem_support.2 hWz)
  have hchi : chi (Real.log x + a) = 1 := by
    rw [hxdef, ha]; exact chi_arg_one hR hm hH hJ hj1 hj2 hc0 hsupp.1 hsupp.2
  rw [hK0, hchi, hr]
  have hone : ((H * Real.sqrt R : ℝ) : ℂ) * (((1 : ℝ) / (c * Real.sqrt R) : ℝ) : ℂ) *
      ((c / H : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have : H * Real.sqrt R * (1 / (c * Real.sqrt R)) * (c / H) = 1 := by field_simp
    rw [this, Complex.ofReal_one]
  calc ((H * Real.sqrt R : ℝ) : ℂ) * (γ j * Sv * (((1 : ℝ) / (c * Real.sqrt R) : ℝ) : ℂ) * 1 *
        (((c / H : ℝ) : ℂ) * W (c / H) * phase (τ * (c / H))))
      = (((H * Real.sqrt R : ℝ) : ℂ) * (((1 : ℝ) / (c * Real.sqrt R) : ℝ) : ℂ) * ((c / H : ℝ) : ℂ)) *
          (γ j * (W (c / H) * phase (τ * (c / H)) * Sv)) := by ring
    _ = γ j * (W (c / H) * phase (τ * (c / H)) * Sv) := by rw [hone, one_mul]

lemma tTerm_eq_zero (hW : GoodWeight W) {R m : ℕ} {H τ : ℝ} (hH : 0 < H) (s : ℤ) (j : ℕ) {i : ℕ}
    (hi : ⌊(5/2 : ℝ) * H⌋₊ ≤ i) : tTerm W R m H τ s j i = 0 := by
  unfold tTerm
  split_ifs
  · have h1 : (5/2 : ℝ) * H < ((i+1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((5/2 : ℝ) * H)
      have h2 : (⌊(5/2 : ℝ) * H⌋₊ : ℝ) ≤ i := by exact_mod_cast hi
      push_cast; linarith
    have hW0 : W (((i+1 : ℕ) : ℝ) / H) = 0 := by
      by_contra h
      have := (hW.2 (Function.mem_support.2 h)).2
      rw [div_le_iff₀ hH] at this; linarith
    rw [hW0]; ring
  · rfl

lemma exp_neg_ten_le : Real.exp (-10) ≤ 1 / 14 := by
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by have := Real.add_one_le_exp (5 : ℝ); linarith
  have h10 : (14 : ℝ) ≤ Real.exp 10 := by
    have : Real.exp 10 = Real.exp 5 * Real.exp 5 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h10

lemma floor_le_geomRange {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 < H) (hJ : 0 < J)
    {j : ℕ} (hj1 : J ≤ j) :
    ⌊(5/2 : ℝ) * H⌋₊ ≤ ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) /
      (Real.exp (-10) / Ypar R m H J * Real.sqrt R)⌋₊ := by
  apply Nat.floor_le_floor
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hjpos : (0 : ℝ) < j := by linarith
  have hsR := Real.sqrt_pos.2 hRpos
  have hsmJ : 0 < Real.sqrt ((m : ℝ) * J) := Real.sqrt_pos.2 (by positivity)
  have hd : Real.exp (-10) / Ypar R m H J * Real.sqrt R =
      14 * Real.exp (-10) * Real.sqrt ((m : ℝ) * J) / H := by
    unfold Ypar Zpar; field_simp
  rw [hd, le_div_iff₀ (by positivity)]
  have h1 : (5/2 : ℝ) * H * (14 * Real.exp (-10) * Real.sqrt ((m : ℝ) * J) / H) =
      35 * Real.exp (-10) * Real.sqrt ((m : ℝ) * J) := by field_simp; ring
  rw [h1]
  have he := exp_neg_ten_le
  have hs : Real.sqrt ((m : ℝ) * J) ≤ Real.sqrt ((m : ℝ) * j) := Real.sqrt_le_sqrt (by nlinarith)
  have hpi := Real.pi_gt_three
  have h2 : 35 * Real.exp (-10) * Real.sqrt ((m : ℝ) * J) ≤ 35 * (1/14) * Real.sqrt ((m : ℝ) * J) :=
    mul_le_mul_of_nonneg_right (by linarith) hsmJ.le
  have h3 : 35 * (1/14) * Real.sqrt ((m : ℝ) * J) ≤ 4 * Real.pi * Real.sqrt ((m : ℝ) * j) := by
    have : 35 * (1/14 : ℝ) ≤ 4 * Real.pi := by linarith
    exact mul_le_mul this hs hsmJ.le (by positivity)
  linarith

end LeafMellin

open LeafMellin in

theorem exc_mellin' (ω : ℝ → ℂ) (hω : GoodWeight ω) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ) (B : ℝ),
      Admissible R m H J s → Z0 ≤ Zpar R m H J → 0 ≤ B →
      (∀ (g : LogTest (Ypar R m H J)) (β : ℕ → ℂ), (∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) →
          ‖geomSum R m s J g β‖ ≤ B * derivativeBudget g) →
      LHS ω R m H J τ s γ ≤ K * (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * B := by
  obtain ⟨KF, hKF, hF⟩ := fourier_core hω
  obtain ⟨Kb, hKb, hb⟩ := prof_budget
  refine ⟨Kb * KF, by positivity, ?_⟩
  intro R m H J τ s γ B hadm hZ hB hgeo
  obtain ⟨hR, hm, hH, hJ, -⟩ := hadm
  obtain ⟨hFI, hwI, hwB, hinv⟩ := hF τ
  have hH0 : 0 < H := by linarith
  have hJ0 : 0 < J := by linarith
  have hZ' : 10000 ≤ Zpar R m H J := hZ
  have hwin : ∀ u, u + Real.log (Zpar R m H J) ∈ Ioo (9/10 : ℝ) (41/10) →
      Real.exp (-10) ≤ Ypar R m H J * Real.exp u ∧ Ypar R m H J * Real.exp u ≤ Real.exp 10 ∧
        Real.exp u ≤ 1 / 100 :=
    window_ok hZ'
  have hC0 : 0 ≤ H * Real.sqrt R := by positivity
  let g : ℝ → LogTest (Ypar R m H J) := fun ξ =>
    testFn (Ypar R m H J) (Real.log (Zpar R m H J)) ξ hwin
  let β : ℝ → ℕ → ℂ := fun ξ j => γ j * ((𝐞 (ξ * Real.log (aj R m H j)) : Circle) : ℂ)
  have hβ : ∀ ξ j, ‖β ξ j‖ ≤ 2 * ‖γ j‖ := by
    intro ξ j
    simp only [β, norm_mul, Circle.norm_coe, mul_one]
    linarith [norm_nonneg (γ j)]
  have hgb : ∀ ξ, ‖geomSum R m s J (g ξ) (β ξ)‖ ≤ B * Kb * (1 + |ξ|) ^ 6 := by
    intro ξ
    refine (hgeo (g ξ) (β ξ) (hβ ξ)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [testFn_budget_eq]; exact hb _ _) hB
  have hjmem : ∀ j ∈ Jd J, J ≤ (j : ℝ) ∧ (j : ℝ) ≤ 2 * J := by
    intro j hj
    rw [Jd, Finset.mem_Ioc] at hj
    exact ⟨(Nat.lt_of_floor_lt hj.1).le, (Nat.cast_le.2 hj.2).trans (Nat.floor_le (by linarith))⟩
  have hexp : ∀ ξ, 𝓕 (Fw ω τ) ξ * geomSum R m s J (g ξ) (β ξ) =
      ∑ j ∈ Jd J, ∑ i ∈ Finset.range ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) /
        (Real.exp (-10) / Ypar R m H J * Real.sqrt R)⌋₊,
          𝓕 (Fw ω τ) ξ * (β ξ j * gTerm R m s (g ξ).physical j i) := by
    intro ξ
    rw [geomSum, geomSumL_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.mul_sum]
  have hint : ∀ j ∈ Jd J, ∀ i ∈ Finset.range ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) /
        (Real.exp (-10) / Ypar R m H J * Real.sqrt R)⌋₊,
      Integrable (fun ξ => 𝓕 (Fw ω τ) ξ * (β ξ j * gTerm R m s (g ξ).physical j i)) :=
    fun j hj i _ => (term_identity hω hFI hinv hR hm hH0 hJ0 _ hwin s γ (hjmem j hj).1
      (hjmem j hj).2 i).1
  have hid : ∑ j ∈ Jd J, γ j * BlueMod.inner ω R m H τ s j =
      ((H * Real.sqrt R : ℝ) : ℂ) * ∫ ξ, 𝓕 (Fw ω τ) ξ * geomSum R m s J (g ξ) (β ξ) := by
    rw [integral_congr_ae (ae_of_all _ hexp),
      integral_finsetSum _ (fun j hj => integrable_finsetSum _ (hint j hj)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finsetSum _ (hint j hj), Finset.mul_sum, inner_eq, Finset.mul_sum,
      sum_range_eq_of_vanish (N₀ := ⌊(5/2 : ℝ) * H⌋₊) (Nat.floor_le_ceil _)
        (floor_le_geomRange hR hm hH0 hJ0 (hjmem j hj).1)
        (fun i hi => by rw [tTerm_eq_zero hω hH0 s j hi, mul_zero])]
    apply Finset.sum_congr rfl
    intro i _
    exact ((term_identity hω hFI hinv hR hm hH0 hJ0 _ hwin s γ (hjmem j hj).1
      (hjmem j hj).2 i).2).symm
  unfold LHS
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0]
  have hnorm : ‖∫ ξ, 𝓕 (Fw ω τ) ξ * geomSum R m s J (g ξ) (β ξ)‖ ≤
      ∫ ξ, B * Kb * (‖𝓕 (Fw ω τ) ξ‖ * (1 + |ξ|) ^ 6) := by
    refine norm_integral_le_of_norm_le (hwI.const_mul _) (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]
    calc ‖𝓕 (Fw ω τ) ξ‖ * ‖geomSum R m s J (g ξ) (β ξ)‖
        ≤ ‖𝓕 (Fw ω τ) ξ‖ * (B * Kb * (1 + |ξ|) ^ 6) :=
          mul_le_mul_of_nonneg_left (hgb ξ) (norm_nonneg _)
      _ = B * Kb * (‖𝓕 (Fw ω τ) ξ‖ * (1 + |ξ|) ^ 6) := by ring
  rw [integral_const_mul] at hnorm
  have hBK : 0 ≤ B * Kb := by positivity
  calc H * Real.sqrt R * ‖∫ ξ, 𝓕 (Fw ω τ) ξ * geomSum R m s J (g ξ) (β ξ)‖
      ≤ H * Real.sqrt R * (B * Kb * (KF * (1 + |τ|) ^ 7)) :=
        mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hwB hBK)) hC0
    _ = Kb * KF * (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * B := by ring

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/ShapeReduction.lean (this project)
section
namespace BlueMod.Exc

private lemma pk1d8ca6_star_core (P E t1 t2 c sM A u1 u2 v1 v2 : ℝ) (hP : 0 ≤ P) (hE : 0 ≤ E) (ht1 : 0 ≤ t1)
    (ht : t1 ≤ t2) (hc : 0 < c) (hsM0 : 0 ≤ sM) (hsM : sM ≤ c) (hA : 0 ≤ A) (hu1 : 0 ≤ u1)
    (hu : u1 ≤ u2) (hv1 : 0 ≤ v1) (hv : v1 ≤ v2) :
    P * E * t1 * c * A * u1 * v1 ≤ 2 * (P * E * t2 * (c ^ 2 * A / (c + sM)) * u2 * v2) := by
  have hcs : 0 < c + sM := by linarith
  have hkey : c * A ≤ 2 * (c ^ 2 * A / (c + sM)) := by
    rw [mul_div_assoc', le_div_iff₀ hcs]
    nlinarith [mul_nonneg hc.le hA, mul_nonneg (mul_nonneg hc.le hA) (sub_nonneg.mpr hsM)]
  have hq0 : 0 ≤ c ^ 2 * A / (c + sM) := by positivity
  have hPE : 0 ≤ P * E := mul_nonneg hP hE
  have h1 : t1 * (c * A) * (u1 * v1) ≤ t2 * (2 * (c ^ 2 * A / (c + sM))) * (u2 * v2) := by
    apply mul_le_mul (mul_le_mul ht hkey (mul_nonneg hc.le hA) (ht1.trans ht))
      (mul_le_mul hu hv hv1 (hu1.trans hu)) (mul_nonneg hu1 hv1)
      (mul_nonneg (ht1.trans ht) (by positivity))
  calc P * E * t1 * c * A * u1 * v1 = (P * E) * (t1 * (c * A) * (u1 * v1)) := by ring
    _ ≤ (P * E) * (t2 * (2 * (c ^ 2 * A / (c + sM))) * (u2 * v2)) := mul_le_mul_of_nonneg_left h1 hPE
    _ = 2 * (P * E * t2 * (c ^ 2 * A / (c + sM)) * u2 * v2) := by ring

theorem starRHS_le_shape (ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ) (hR : 0 < R) (hH : 1 ≤ H)
    (hJ : 1/2 ≤ J) (hM : (m : ℝ) * J ≤ H ^ 2 * R) :
    starRHS ε R m H J τ γ ≤ 2 * shape (1/2) ε R m H J τ γ := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hH0 : 0 < H := by linarith
  have hJ0 : 0 < J := by linarith
  have hc : 0 < H * Real.sqrt R := by positivity
  have hsM : Real.sqrt ((m : ℝ) * J) ≤ H * Real.sqrt R := by
    calc Real.sqrt ((m : ℝ) * J) ≤ Real.sqrt (H ^ 2 * R) := Real.sqrt_le_sqrt hM
      _ = H * Real.sqrt R := by rw [Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH0.le]
  have hT0 : 0 ≤ Tsh R m H J := by unfold Tsh; positivity
  have ht : max 1 (Tsh R m H J) ^ (1/2 : ℝ) ≤ (1 + Tsh R m H J) ^ (1/2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (max_le (by linarith) (by linarith)) (by norm_num)
  have hq : 0 ≤ (m : ℝ) * J / (H * Real.sqrt R) ^ 2 := by positivity
  have hu : Real.sqrt (1 + Real.sqrt (gR R m * m) / R) ≤
      Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + Real.sqrt (gR R m * m) / R) :=
    Real.sqrt_le_sqrt (by linarith)
  have hv : Real.sqrt (1 + J / R) ≤ Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + J / R) :=
    Real.sqrt_le_sqrt (by linarith)
  have key := pk1d8ca6_star_core ((1 + |τ|) ^ (7 : ℕ)) (((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε)
    (max 1 (Tsh R m H J) ^ (1/2 : ℝ)) ((1 + Tsh R m H J) ^ (1/2 : ℝ)) (H * Real.sqrt R)
    (Real.sqrt ((m : ℝ) * J)) (Anorm J γ) _ _ _ _ (by positivity) (by positivity) (by positivity) ht hc
    (Real.sqrt_nonneg _) hsM (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hu (Real.sqrt_nonneg _) hv
  simpa only [starRHS, shape, Tsh, gR] using key

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/LeafGram.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory Set

namespace LeafGramAux

lemma integral_indicator_div (u c : ℝ) (hu : 0 < u) :
    ∫ r in Ioi (0:ℝ), (Icc u (2 * u)).indicator (fun r => c / r) r = c * Real.log 2 := by
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (fun r (hr : r ∈ Icc u (2 * u)) => (show (0:ℝ) < r from lt_of_lt_of_le hu hr.1)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have : (fun r : ℝ => c / r) = fun r => c * r⁻¹ := by ext r; ring
  rw [this, intervalIntegral.integral_const_mul, integral_inv_of_pos hu (by linarith)]
  congr 2
  field_simp

lemma integrable_indicator_div (u c : ℝ) (hu : 0 < u) :
    Integrable ((Icc u (2 * u)).indicator (fun r => c / r)) (volume.restrict (Ioi (0:ℝ))) := by
  refine Integrable.restrict ?_
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  refine ContinuousOn.integrableOn_Icc ?_
  exact continuousOn_const.div continuousOn_id (fun r hr => (lt_of_lt_of_le hu hr.1).ne')

lemma setIntegral_le_log2 {u c : ℝ} (hu : 0 < u) (f : ℝ → ℝ) (hf0 : ∀ r, 0 < r → 0 ≤ f r)
    (hf : ∀ r, 0 < r → f r ≤ (Icc u (2 * u)).indicator (fun r => c / r) r) :
    ∫ r in Ioi (0:ℝ), f r ≤ c * Real.log 2 := by
  rw [← integral_indicator_div u c hu]
  apply integral_mono_of_nonneg
  · exact ae_restrict_of_forall_mem measurableSet_Ioi hf0
  · exact integrable_indicator_div u c hu
  · exact ae_restrict_of_forall_mem measurableSet_Ioi hf

lemma kernel_norm_le {u : ℝ} (hu : 0 < u) {g h : ℝ → ℂ} (hg : IsProbe u g) (hh : IsProbe u h)
    (α β x r s : ℝ) (hr : 0 < r) :
    ‖geoKernel g h α β x r s‖ ≤
      (Icc (-Real.sqrt (x ^ 2 / (u * r))) (Real.sqrt (x ^ 2 / (u * r)))).indicator
        (fun _ => Real.sqrt (2 / (x ^ 2 / (u * r))) / r) s := by
  set A := x ^ 2 / (u * r) with hA
  have hind0 : 0 ≤ (Icc (-Real.sqrt A) (Real.sqrt A)).indicator (fun _ => Real.sqrt (2 / A) / r) s :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  by_cases hy : h (x ^ 2 / (r * (1 + s ^ 2))) = 0
  · have : geoKernel g h α β x r s = 0 := by unfold geoKernel; simp [hy]
    rw [this, norm_zero]
    exact hind0
  obtain ⟨hy1, hy2⟩ := hh.2.1 _ hy
  have hs1 : 0 < 1 + s ^ 2 := by positivity
  have hrs : 0 < r * (1 + s ^ 2) := mul_pos hr hs1
  have hur : 0 < u * r := mul_pos hu hr
  have e1 : u * (r * (1 + s ^ 2)) ≤ x ^ 2 := (le_div_iff₀ hrs).mp hy1
  have e2 : x ^ 2 ≤ 2 * u * (r * (1 + s ^ 2)) := (div_le_iff₀ hrs).mp hy2
  have hA1 : 1 + s ^ 2 ≤ A := by rw [hA, le_div_iff₀ hur]; linarith
  have hApos : 0 < A := by linarith
  have hA2 : A ≤ 2 * (1 + s ^ 2) := by rw [hA, div_le_iff₀ hur]; nlinarith
  have hsmem : s ∈ Icc (-Real.sqrt A) (Real.sqrt A) := by
    have : s ^ 2 ≤ A := by nlinarith
    rw [Set.mem_Icc, ← abs_le]
    exact Real.abs_le_sqrt this
  rw [Set.indicator_of_mem hsmem]
  unfold geoKernel
  rw [norm_smul, norm_mul, norm_mul]
  have hexp : ‖Complex.exp ((2 * Real.pi * Complex.I) *
      ((s * (α * r + β * (x ^ 2 / (r * (1 + s ^ 2)))) : ℝ) : ℂ))‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I) * ((s * (α * r + β * (x ^ 2 / (r * (1 + s ^ 2)))) : ℝ) : ℂ) =
        ((2 * Real.pi * (s * (α * r + β * (x ^ 2 / (r * (1 + s ^ 2))))) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, mul_one, Complex.norm_conj]
  have hg1 := hg.2.2 r
  have hh1 := hh.2.2 (x ^ 2 / (r * (1 + s ^ 2)))
  have hsq0 : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr hs1
  have hk : ‖(1 / (r * Real.sqrt (1 + s ^ 2)) : ℝ)‖ = 1 / (r * Real.sqrt (1 + s ^ 2)) := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hk]
  have hsq : 1 / Real.sqrt (1 + s ^ 2) ≤ Real.sqrt (2 / A) := by
    rw [div_le_iff₀ hsq0, ← Real.sqrt_mul (by positivity), Real.one_le_sqrt,
      div_mul_eq_mul_div, le_div_iff₀ hApos]
    linarith
  calc 1 / (r * Real.sqrt (1 + s ^ 2)) * (‖g r‖ * ‖h (x ^ 2 / (r * (1 + s ^ 2)))‖)
      ≤ 1 / (r * Real.sqrt (1 + s ^ 2)) * (1 * 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hg1 hh1 (norm_nonneg _) zero_le_one
    _ = (1 / Real.sqrt (1 + s ^ 2)) / r := by field_simp
    _ ≤ Real.sqrt (2 / A) / r := div_le_div_of_nonneg_right hsq hr.le

lemma inner_bound {u : ℝ} (hu : 0 < u) {g h : ℝ → ℂ} (hg : IsProbe u g) (hh : IsProbe u h)
    (α β x r : ℝ) (hr : 0 < r) :
    ‖∫ s : ℝ, geoKernel g h α β x r s‖ ≤
      (Icc u (2 * u)).indicator (fun r => 2 * Real.sqrt 2 / r) r := by
  by_cases hru : r ∈ Icc u (2 * u)
  · rw [Set.indicator_of_mem hru]
    refine (norm_integral_le_integral_norm _).trans ?_
    set A := x ^ 2 / (u * r) with hA
    have hA0 : 0 ≤ A := by positivity
    have hle : ∫ s, ‖geoKernel g h α β x r s‖ ≤
        ∫ s, (Icc (-Real.sqrt A) (Real.sqrt A)).indicator (fun _ => Real.sqrt (2 / A) / r) s := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
      · exact (integrableOn_const (C := Real.sqrt (2 / A) / r) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      · exact Filter.Eventually.of_forall (fun s => kernel_norm_le hu hg hh α β x r s hr)
    refine hle.trans ?_
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg A]), smul_eq_mul]
    have e : (Real.sqrt A - -Real.sqrt A) * (Real.sqrt (2 / A) / r) =
        2 * (Real.sqrt A * Real.sqrt (2 / A)) / r := by ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hr.le
    rw [← Real.sqrt_mul hA0]
    have : A * (2 / A) ≤ 2 := by
      rcases hA0.eq_or_lt with h0 | h0
      · rw [← h0]; norm_num
      · rw [mul_div_cancel₀ _ h0.ne']
    have := Real.sqrt_le_sqrt this
    linarith
  · rw [Set.indicator_of_notMem hru]
    have hg0 : g r = 0 := by
      by_contra hne
      exact hru (hg.2.1 r hne)
    have : (fun s => geoKernel g h α β x r s) = fun _ => 0 := by
      ext s; unfold geoKernel; simp [hg0]
    rw [this, integral_zero, norm_zero]

end LeafGramAux

open LeafGramAux

theorem geoProfile_bound' {u : ℝ} (hu : 0 < u) {g h : ℝ → ℂ} (hg : IsProbe u g) (hh : IsProbe u h)
    (α β x : ℝ) : ‖geoProfile g h α β x‖ ≤ 2 := by
  unfold geoProfile
  refine (norm_integral_le_integral_norm _).trans ?_
  have key : ∫ r in Ioi (0:ℝ), ‖∫ s : ℝ, geoKernel g h α β x r s‖ ≤
      (2 * Real.sqrt 2) * Real.log 2 := by
    apply setIntegral_le_log2 hu
    · intro r _; exact norm_nonneg _
    · intro r hr
      have := inner_bound hu hg hh α β x r hr
      simpa [mul_div_assoc] using this
  refine key.trans ?_
  have h1 := Real.log_two_lt_d9
  have h2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith [Real.sqrt_nonneg 2]

namespace LeafGramAux

lemma sum_range_dvd_eq (ℓ : ℕ) (F : ℕ → ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, (if ℓ ∣ i + 1 then F (i + 1) else 0) =
      ∑ c ∈ Finset.range (L / ℓ), F (ℓ * (c + 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_div]
    split_ifs with hd
    · rw [Finset.sum_range_succ]
      have e : ℓ * (L / ℓ + 1) = L + 1 := by
        have h1 := Nat.mul_div_cancel' hd
        rw [Nat.succ_div] at h1
        simpa only [hd, ↓reduceIte] using h1
      rw [e]
    · simp

lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ c ∈ Finset.range N, 1 / Real.sqrt ((c : ℝ) + 1) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have ha := Real.sqrt_nonneg (N : ℝ)
    have hb : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hab : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hb2 : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have ha2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    have key : 1 / Real.sqrt ((N : ℝ) + 1) ≤
        2 * Real.sqrt ((N : ℝ) + 1) - 2 * Real.sqrt (N : ℝ) := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ))]
    push_cast
    linarith

lemma sum_dvd_inv_sqrt_le (ℓ L : ℕ) (hℓ : 0 < ℓ) :
    ∑ i ∈ Finset.range L, (if ℓ ∣ i + 1 then 1 / Real.sqrt ((i + 1 : ℕ) : ℝ) else 0) ≤
      2 * Real.sqrt L / ℓ := by
  rw [sum_range_dvd_eq ℓ (fun q => 1 / Real.sqrt (q : ℝ)) L]
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsℓ : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ0
  have e : ∀ c : ℕ, 1 / Real.sqrt ((ℓ * (c + 1) : ℕ) : ℝ) =
      (1 / Real.sqrt ℓ) * (1 / Real.sqrt ((c : ℝ) + 1)) := by
    intro c
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  simp only [e]
  rw [← Finset.mul_sum]
  have hdiv : ((L / ℓ : ℕ) : ℝ) ≤ (L : ℝ) / ℓ := Nat.cast_div_le
  calc (1 / Real.sqrt ℓ) * ∑ c ∈ Finset.range (L / ℓ), 1 / Real.sqrt ((c : ℝ) + 1)
      ≤ (1 / Real.sqrt ℓ) * (2 * Real.sqrt ((L / ℓ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le _) (by positivity)
    _ ≤ (1 / Real.sqrt ℓ) * (2 * Real.sqrt ((L : ℝ) / ℓ)) := by
        gcongr
    _ = 2 * Real.sqrt L / ℓ := by
        rw [Real.sqrt_div' _ hℓ0.le]
        have hss : Real.sqrt (ℓ : ℝ) * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ0.le
        field_simp
        rw [Real.sq_sqrt hℓ0.le]
        ring

lemma sqrt_gcd_le (R m q : ℕ) (hm : 0 < m) (hRq : R ∣ q) :
    Real.sqrt (Nat.gcd m q) ≤
      Real.sqrt (gR R m) * ∑ d ∈ m.divisors, (if R * d ∣ q then Real.sqrt d else 0) := by
  obtain ⟨b, rfl⟩ := hRq
  have hd₀ : Nat.gcd m b ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hm.ne'⟩
  have hdiv : R * Nat.gcd m b ∣ R * b := Nat.mul_dvd_mul_left R (Nat.gcd_dvd_right _ _)
  have h1 : Nat.gcd m (R * b) ∣ Nat.gcd m R * Nat.gcd m b := Nat.gcd_mul_right_dvd_mul_gcd m R b
  have hpos : 0 < Nat.gcd m R * Nat.gcd m b :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hm) (Nat.gcd_pos_of_pos_left _ hm)
  have h2 : (Nat.gcd m (R * b) : ℝ) ≤ gR R m * (Nat.gcd m b : ℕ) := by
    unfold gR
    rw [Nat.gcd_comm R m]
    exact_mod_cast Nat.le_of_dvd hpos h1
  have hsum := Finset.single_le_sum (f := fun d => if R * d ∣ R * b then Real.sqrt d else 0)
    (fun d _ => by positivity) hd₀
  simp only [hdiv, ↓reduceIte] at hsum
  have hg0 : 0 ≤ gR R m := by unfold gR; positivity
  calc Real.sqrt (Nat.gcd m (R * b)) ≤ Real.sqrt (gR R m * (Nat.gcd m b : ℕ)) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt (gR R m) * Real.sqrt (Nat.gcd m b : ℕ) := Real.sqrt_mul hg0 _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)

lemma sqrt_mul_le (R d L : ℕ) (hR : 0 < R) (hd : 0 < d) :
    Real.sqrt d * (2 * Real.sqrt L / ((R * d : ℕ) : ℝ)) ≤ 2 * Real.sqrt L / R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : Real.sqrt d ≤ d := by
    calc Real.sqrt d ≤ Real.sqrt d * Real.sqrt d :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr hd1)
      _ = d := Real.mul_self_sqrt (by linarith)
  push_cast
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hR0]
  have hL := Real.sqrt_nonneg (L : ℝ)
  have : Real.sqrt d * (2 * Real.sqrt L) * R ≤ (d : ℝ) * (2 * Real.sqrt L) * R := by
    apply mul_le_mul_of_nonneg_right _ hR0.le
    exact mul_le_mul_of_nonneg_right hsd (by positivity)
  linarith

end LeafGramAux

theorem weil_count' (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (R m L : ℕ), 0 < R → 0 < m →
    ∑ i ∈ Finset.range L, (if R ∣ i + 1 then
        ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) else 0) ≤
      K * ((R : ℝ) * m * (L + 1)) ^ δ * Real.sqrt (gR R m * L) / R := by
  obtain ⟨C, hC, hCb⟩ := LeafWeilAux.divisor_bound δ hδ
  refine ⟨2 * C ^ 2, by positivity, ?_⟩
  intro R m L hR hm
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hg0 : 0 ≤ gR R m := by unfold gR; positivity
  set D : ℝ := C * (L : ℝ) ^ δ * Real.sqrt (gR R m) with hD
  have hD0 : 0 ≤ D := by positivity
  have hterm : ∀ i ∈ Finset.range L,
      (if R ∣ i + 1 then
        ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) else 0) ≤
      D * ∑ d ∈ m.divisors, Real.sqrt d *
        (if R * d ∣ i + 1 then 1 / Real.sqrt ((i + 1 : ℕ) : ℝ) else 0) := by
    intro i hi
    split_ifs with hRi
    · have hq : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
      have hsq : 0 < Real.sqrt ((i + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hq
      have hW := LeafWeilAux.norm_S_le (i+1) m (m : ZMod (i+1))
      have hτ : (((i+1).divisors.card : ℕ) : ℝ) ≤ C * (L : ℝ) ^ δ := by
        refine (hCb (i+1)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) ?_ hδ.le) hC.le)
        have := Finset.mem_range.mp hi
        exact_mod_cast this
      have hg := sqrt_gcd_le R m (i+1) hm hRi
      have hsq' : Real.sqrt ((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) =
          1 / Real.sqrt ((i + 1 : ℕ) : ℝ) := by
        rw [div_eq_div_iff hq.ne' hsq.ne', one_mul, Real.mul_self_sqrt hq.le]
      have hrhs : D * ∑ d ∈ m.divisors, Real.sqrt d *
            (if R * d ∣ i + 1 then 1 / Real.sqrt ((i + 1 : ℕ) : ℝ) else 0) =
          C * (L : ℝ) ^ δ * (Real.sqrt (gR R m) *
            ∑ d ∈ m.divisors, (if R * d ∣ i + 1 then Real.sqrt d else 0)) *
              (1 / Real.sqrt ((i + 1 : ℕ) : ℝ)) := by
        rw [hD, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        split_ifs <;> ring
      rw [hrhs]
      calc ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ)
          ≤ (((i+1).divisors.card : ℕ) : ℝ) * (Real.sqrt (Nat.gcd m (i+1)) *
              Real.sqrt ((i + 1 : ℕ) : ℝ)) / ((i+1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hW hq.le
        _ = (((i+1).divisors.card : ℕ) : ℝ) * Real.sqrt (Nat.gcd m (i+1)) *
              (Real.sqrt ((i + 1 : ℕ) : ℝ) / ((i+1 : ℕ) : ℝ)) := by ring
        _ = (((i+1).divisors.card : ℕ) : ℝ) * Real.sqrt (Nat.gcd m (i+1)) *
              (1 / Real.sqrt ((i + 1 : ℕ) : ℝ)) := by rw [hsq']
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul hτ hg (Real.sqrt_nonneg _) (by positivity)
    · apply mul_nonneg hD0
      exact Finset.sum_nonneg (fun d _ => by positivity)
  have hdsum : ∀ d ∈ m.divisors, Real.sqrt d * ∑ i ∈ Finset.range L,
      (if R * d ∣ i + 1 then 1 / Real.sqrt ((i + 1 : ℕ) : ℝ) else 0) ≤ 2 * Real.sqrt L / R := by
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    calc Real.sqrt d * ∑ i ∈ Finset.range L,
          (if R * d ∣ i + 1 then 1 / Real.sqrt ((i + 1 : ℕ) : ℝ) else 0)
        ≤ Real.sqrt d * (2 * Real.sqrt L / ((R * d : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_dvd_inv_sqrt_le (R * d) L (Nat.mul_pos hR hd0))
            (Real.sqrt_nonneg _)
      _ ≤ 2 * Real.sqrt L / R := sqrt_mul_le R d L hR hd0
  have hτm : ((m.divisors.card : ℕ) : ℝ) ≤ C * (m : ℝ) ^ δ := hCb m
  have hmL : ((m : ℝ) * L) ^ δ ≤ ((R : ℝ) * m * (L + 1)) ^ δ := by
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have h1 : (m : ℝ) * L ≤ (m : ℝ) * (L + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
    have h2 : 1 * ((m : ℝ) * (L + 1)) ≤ (R : ℝ) * ((m : ℝ) * (L + 1)) :=
      mul_le_mul_of_nonneg_right hR1 (by positivity)
    calc (m : ℝ) * L ≤ 1 * ((m : ℝ) * (L + 1)) := by linarith
      _ ≤ (R : ℝ) * ((m : ℝ) * (L + 1)) := h2
      _ = (R : ℝ) * m * (L + 1) := by ring
  calc ∑ i ∈ Finset.range L, (if R ∣ i + 1 then
        ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) else 0)
      ≤ ∑ i ∈ Finset.range L, D * ∑ d ∈ m.divisors, Real.sqrt d *
          (if R * d ∣ i + 1 then 1 / Real.sqrt ((i + 1 : ℕ) : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = D * ∑ d ∈ m.divisors, Real.sqrt d * ∑ i ∈ Finset.range L,
          (if R * d ∣ i + 1 then 1 / Real.sqrt ((i + 1 : ℕ) : ℝ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ D * ∑ d ∈ m.divisors, 2 * Real.sqrt L / R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdsum) hD0
    _ = C * (L : ℝ) ^ δ * Real.sqrt (gR R m) * ((m.divisors.card : ℕ) : ℝ) *
          (2 * Real.sqrt L / R) := by
        rw [Finset.sum_const, nsmul_eq_mul, hD]; ring
    _ ≤ C * (L : ℝ) ^ δ * Real.sqrt (gR R m) * (C * (m : ℝ) ^ δ) * (2 * Real.sqrt L / R) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hτm (by positivity)
    _ = 2 * C ^ 2 * ((m : ℝ) * L) ^ δ * (Real.sqrt (gR R m) * Real.sqrt L) / R := by
        rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    _ ≤ 2 * C ^ 2 * ((R : ℝ) * m * (L + 1)) ^ δ * (Real.sqrt (gR R m) * Real.sqrt L) / R := by
        apply div_le_div_of_nonneg_right _ hR0.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hmL (by positivity)
    _ = 2 * C ^ 2 * ((R : ℝ) * m * (L + 1)) ^ δ * Real.sqrt (gR R m * L) / R := by
        rw [Real.sqrt_mul hg0]

namespace LeafGramAux

lemma logMass_nonneg (ψ : ℝ → ℂ) : 0 ≤ logMass ψ := by
  unfold logMass
  exact setIntegral_nonneg measurableSet_Ioi (fun y hy => by
    have : (0 : ℝ) < y := hy
    positivity)

lemma logMass_le {u : ℝ} (hu : 0 < u) {ψ : ℝ → ℂ} (hψ : IsProbe u ψ) :
    logMass ψ ≤ Real.log 2 := by
  unfold logMass
  have := setIntegral_le_log2 (c := 1) hu (fun y => ‖ψ y‖ ^ 2 / y)
    (fun y hy => by positivity) (fun y hy => by
      by_cases h0 : ψ y = 0
      · simp only [h0, norm_zero]
        rw [zero_pow two_ne_zero, zero_div]
        exact Set.indicator_nonneg (fun r hr => by
          have : (0 : ℝ) < r := lt_of_lt_of_le hu hr.1
          positivity) _
      · rw [Set.indicator_of_mem (hψ.2.1 y h0)]
        apply div_le_div_of_nonneg_right _ hy.le
        have h1 := hψ.2.2 y
        have h2 := norm_nonneg (ψ y)
        nlinarith)
  simpa using this

lemma gram_term_le {u : ℝ} (hu : 0 < u) {ψ : ℝ → ℂ} (hψ : IsProbe u ψ) (R m i : ℕ) :
    ‖(if R ∣ i + 1 then
      (starRingEnd ℂ) (S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))) *
        (((1 : ℝ) / ((i+1 : ℕ) : ℝ) : ℝ) : ℂ) * geoProfile ψ ψ 1 1 ((m : ℝ) / ((i+1 : ℕ) : ℝ))
    else 0)‖ ≤
      2 * (if R ∣ i + 1 then
        ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) else 0) := by
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hG := geoProfile_bound' hu hψ hψ 1 1 ((m : ℝ) / ((i+1 : ℕ) : ℝ))
    have h0 : 0 ≤ ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ * (1 / ((i+1 : ℕ) : ℝ)) := by
      positivity
    calc ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ * (1 / ((i+1 : ℕ) : ℝ)) *
          ‖geoProfile ψ ψ 1 1 ((m : ℝ) / ((i+1 : ℕ) : ℝ))‖
        ≤ ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ * (1 / ((i+1 : ℕ) : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hG h0
      _ = 2 * (‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ)) := by ring
  · simp

end LeafGramAux

theorem gramM_bound' (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (u : ℝ) (ψ : ℝ → ℂ),
    0 < R → 0 < m → 0 < u → u ≤ 1 → IsProbe u ψ →
    ‖GramM R m u ψ‖ ≤ K * ((R : ℝ) * m / u) ^ δ * (1 + Real.sqrt (gR R m * m / u) / R) := by
  obtain ⟨K2, hK2, hW⟩ := weil_count' (δ / 2) (by positivity)
  refine ⟨Real.log 2 + 2 * K2 * (2 : ℝ) ^ (δ / 2), by positivity, ?_⟩
  intro R m u ψ hR hm hu hu1 hψ
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg0 : 0 ≤ gR R m := by unfold gR; positivity
  set L : ℕ := ⌊(m : ℝ) / u⌋₊ with hLdef
  set w : ℝ := u⁻¹ with hw
  have hw1 : 1 ≤ w := one_le_inv₀ hu |>.mpr hu1
  have hmu : (m : ℝ) / u = m * w := by rw [hw, div_eq_mul_inv]
  have hL : (L : ℝ) ≤ m * w := by rw [← hmu]; exact Nat.floor_le (by positivity)

  set Sg : ℝ := ∑ i ∈ Finset.range L, (if R ∣ i + 1 then
      ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) else 0) with hSg
  have hsum : ‖∑ i ∈ Finset.range L, (if R ∣ i + 1 then
      (starRingEnd ℂ) (S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))) *
        (((1 : ℝ) / ((i+1 : ℕ) : ℝ) : ℝ) : ℂ) * geoProfile ψ ψ 1 1 ((m : ℝ) / ((i+1 : ℕ) : ℝ))
      else 0)‖ ≤ 2 * Sg := by
    refine (norm_sum_le _ _).trans ?_
    rw [hSg, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => gram_term_le hu hψ R m i)
  have hlog : ‖(logMass ψ : ℂ)‖ ≤ Real.log 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (logMass_nonneg ψ)]
    exact logMass_le hu hψ
  have hGram : ‖GramM R m u ψ‖ ≤ Real.log 2 + 2 * Sg := by
    unfold GramM
    exact (norm_add_le _ _).trans (add_le_add hlog hsum)

  have hW' : Sg ≤ K2 * ((R : ℝ) * m * (L + 1)) ^ (δ / 2) * Real.sqrt (gR R m * L) / R :=
    hW R m L hR hm

  set P : ℝ := ((R : ℝ) * m / u) ^ δ with hP
  set Q : ℝ := Real.sqrt (gR R m * m / u) / R with hQ
  have hRmw : (R : ℝ) * m / u = R * m * w := by rw [hw, div_eq_mul_inv]
  have hP1 : 1 ≤ P := by
    rw [hP, hRmw]
    apply Real.one_le_rpow _ hδ.le
    have : (1 : ℝ) ≤ R * m := one_le_mul_of_one_le_of_one_le hR1 hm1
    nlinarith
  have hQ0 : 0 ≤ Q := by positivity
  have hX : ((R : ℝ) * m * (L + 1)) ^ (δ / 2) ≤ (2 : ℝ) ^ (δ / 2) * P := by
    have hbase : (R : ℝ) * m * (L + 1) ≤ 2 * ((R : ℝ) * m * w) ^ 2 := by
      have h1 : (L : ℝ) + 1 ≤ 2 * (m * w) := by
        have : (1 : ℝ) ≤ m * w := one_le_mul_of_one_le_of_one_le hm1 hw1
        linarith
      have h2 : (1 : ℝ) ≤ R * w := one_le_mul_of_one_le_of_one_le hR1 hw1
      have hRm : 0 ≤ (R : ℝ) * m := by positivity
      calc (R : ℝ) * m * (L + 1) ≤ (R : ℝ) * m * (2 * (m * w)) :=
            mul_le_mul_of_nonneg_left h1 hRm
        _ = 2 * (R * m * w) * m * 1 := by ring
        _ ≤ 2 * (R * m * w) * m * (R * w) := by
            apply mul_le_mul_of_nonneg_left h2; positivity
        _ = 2 * ((R : ℝ) * m * w) ^ 2 := by ring
    calc ((R : ℝ) * m * (L + 1)) ^ (δ / 2) ≤ (2 * ((R : ℝ) * m * w) ^ 2) ^ (δ / 2) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = (2 : ℝ) ^ (δ / 2) * P := by
          rw [Real.mul_rpow (by norm_num) (by positivity), hP, hRmw,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          rw [show ((2 : ℕ) : ℝ) * (δ / 2) = δ by push_cast; ring]
  have hY : Real.sqrt (gR R m * L) / R ≤ Q := by
    rw [hQ]
    apply div_le_div_of_nonneg_right _ hR0.le
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc, hmu]
    exact mul_le_mul_of_nonneg_left hL hg0
  have hW'' : Sg ≤ K2 * ((2 : ℝ) ^ (δ / 2) * P) * Q := by
    calc Sg ≤ K2 * ((R : ℝ) * m * (L + 1)) ^ (δ / 2) * Real.sqrt (gR R m * L) / R := hW'
      _ = K2 * ((R : ℝ) * m * (L + 1)) ^ (δ / 2) * (Real.sqrt (gR R m * L) / R) := by ring
      _ ≤ K2 * ((2 : ℝ) ^ (δ / 2) * P) * Q := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hX hK2.le) hY (by positivity) (by positivity)
  have h2d : 0 < (2 : ℝ) ^ (δ / 2) := by positivity
  have hlog0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc ‖GramM R m u ψ‖ ≤ Real.log 2 + 2 * Sg := hGram
    _ ≤ Real.log 2 + 2 * (K2 * ((2 : ℝ) ^ (δ / 2) * P) * Q) := by linarith
    _ ≤ (Real.log 2 + 2 * K2 * (2 : ℝ) ^ (δ / 2)) * P * (1 + Q) := by
        have hA : Real.log 2 ≤ Real.log 2 * P * (1 + Q) := by
          have : 1 ≤ P * (1 + Q) := by nlinarith
          nlinarith
        have hB : 0 ≤ 2 * K2 * (2 : ℝ) ^ (δ / 2) * P := by positivity
        nlinarith

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/LeafMaass.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest derivativeBudget derivativeBudget_nonneg)

namespace LeafMaass

lemma excW_nonneg {X : ℝ} (hX : 0 < X) (r : ℝ) : 0 ≤ excW X r := Real.rpow_nonneg hX.le _

lemma continuous_excW {X : ℝ} (hX : 0 < X) : Continuous (excW X) := by
  unfold excW
  exact Continuous.rpow continuous_const
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
    (fun _ => Or.inl hX.ne')

lemma regW_nonneg (r : ℝ) : 0 ≤ regW 1 r := by
  unfold regW
  have := Real.cosh_pos (Real.pi * Real.sqrt (r - 1/4))
  positivity

lemma regW_le_one (r : ℝ) : regW 1 r ≤ 1 := by
  unfold regW
  have hc : 1 ≤ Real.cosh (Real.pi * Real.sqrt (r - 1/4)) := Real.one_le_cosh _
  have h1 : 1 / Real.cosh (Real.pi * Real.sqrt (r - 1/4)) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hc
  have h2 : (1 : ℝ) ≤ (1 + Real.sqrt (r - 1/4) / 1) ^ 4 := by
    have : (0 : ℝ) ≤ Real.sqrt (r - 1/4) / 1 := by positivity
    exact one_le_pow₀ (by linarith)
  have h0 : 0 ≤ 1 / Real.cosh (Real.pi * Real.sqrt (r - 1/4)) := by positivity
  exact (div_le_self h0 h2).trans h1

lemma measurable_regW : Measurable (regW 1) := by
  unfold regW
  fun_prop

lemma alg {Y X₁ X₂ t : ℝ} (hY : 1 ≤ Y) (h1 : 1 ≤ X₁) (h2 : 1 ≤ X₂) (ht0 : 0 ≤ t) (ht : t ≤ 1/4) :
    Y ^ (2 * t) * (X₁ / X₂) ^ t ≤ max 1 (Y ^ 2 / (X₁ * X₂)) ^ (1/4 : ℝ) * X₁ ^ (2 * t) := by
  have hY0 : 0 < Y := by linarith
  have h10 : 0 < X₁ := by linarith
  have h20 : 0 < X₂ := by linarith
  set A : ℝ := Y ^ 2 / (X₁ * X₂) with hA
  have hA0 : 0 ≤ A := by positivity
  have key : Y ^ (2 * t) * (X₁ / X₂) ^ t = A ^ t * X₁ ^ (2 * t) := by
    have e1 : Y ^ (2 * t) = Y ^ t * Y ^ t := by rw [two_mul, Real.rpow_add hY0]
    have e2 : X₁ ^ (2 * t) = X₁ ^ t * X₁ ^ t := by rw [two_mul, Real.rpow_add h10]
    have e3 : (X₁ / X₂) ^ t = X₁ ^ t / X₂ ^ t := Real.div_rpow h10.le h20.le t
    have e4 : A ^ t = (Y ^ t) ^ 2 / (X₁ ^ t * X₂ ^ t) := by
      rw [hA, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow h10.le h20.le,
        ← Real.rpow_pow_comm hY0.le]
    have p1 : 0 < X₁ ^ t := Real.rpow_pos_of_pos h10 t
    have p2 : 0 < X₂ ^ t := Real.rpow_pos_of_pos h20 t
    rw [e1, e2, e3, e4]
    field_simp
  rw [key]
  have hx2 : 0 ≤ X₁ ^ (2 * t) := Real.rpow_nonneg h10.le _
  apply mul_le_mul_of_nonneg_right _ hx2
  calc A ^ t ≤ (max 1 A) ^ t := Real.rpow_le_rpow hA0 (le_max_right _ _) ht0
    _ ≤ (max 1 A) ^ (1/4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) ht

lemma integral_le_bands (μ' : Measure ℝ) [IsFiniteMeasure μ'] (U : ℕ)
    (hsupp : μ' (Set.Icc (3/16) (U : ℝ))ᶜ = 0) {X C : ℝ} (hX : 1 ≤ X) (hC : 0 ≤ C)
    (φ : ℝ → ℝ) (hφ0 : ∀ r, 0 ≤ φ r)
    (hexc : ∀ r, 3/16 ≤ r → r < 1/4 → φ r ≤ C * excW X r)
    (hreg : ∀ r, 1/4 ≤ r → φ r ≤ C * regW 1 r) :
    ∫ r, φ r ∂μ' ≤ C * (∫ r in excBand, excW X r ∂μ' + ∫ r in regBand, regW 1 r ∂μ') := by
  have hX0 : 0 < X := by linarith
  have hae : ∀ᵐ r ∂μ', r ∈ Set.Icc (3/16 : ℝ) (U : ℝ) := ae_iff.mpr hsupp
  have hEm : MeasurableSet excBand := (measurableSet_Icc : MeasurableSet (Set.Icc (3/16 : ℝ) (1/4)))
  have hRm : MeasurableSet regBand := (measurableSet_Ici : MeasurableSet (Set.Ici (1/4 : ℝ)))
  have hint1 : Integrable (excBand.indicator (excW X)) μ' := by
    rw [integrable_indicator_iff hEm]
    exact (continuous_excW hX0).integrableOn_Icc
  have hint2 : Integrable (regBand.indicator (regW 1)) μ' := by
    rw [integrable_indicator_iff hRm]
    refine (Integrable.of_bound measurable_regW.aestronglyMeasurable 1 (ae_of_all _ fun r => ?_)).integrableOn
    rw [Real.norm_eq_abs, abs_of_nonneg (regW_nonneg r)]
    exact regW_le_one r
  calc ∫ r, φ r ∂μ'
      ≤ ∫ r, C * (excBand.indicator (excW X) r + regBand.indicator (regW 1) r) ∂μ' := by
        refine integral_mono_of_nonneg (ae_of_all _ hφ0) ((hint1.add hint2).const_mul C) ?_
        filter_upwards [hae] with r hr
        by_cases h : 1/4 ≤ r
        · have h1 : regBand.indicator (regW 1) r = regW 1 r := Set.indicator_of_mem h _
          have h2 : 0 ≤ excBand.indicator (excW X) r :=
            Set.indicator_nonneg (fun r _ => excW_nonneg hX0 r) r
          rw [h1]
          calc φ r ≤ C * regW 1 r := hreg r h
            _ ≤ C * (excBand.indicator (excW X) r + regW 1 r) := by
              apply mul_le_mul_of_nonneg_left _ hC; linarith
        · replace h : r < 1/4 := lt_of_not_ge h
          have h1 : excBand.indicator (excW X) r = excW X r :=
            Set.indicator_of_mem (show r ∈ excBand from ⟨hr.1, h.le⟩) _
          have h2 : regBand.indicator (regW 1) r = 0 :=
            Set.indicator_of_notMem (by simp only [regBand, Set.mem_Ici, not_le]; exact h) _
          rw [h1, h2, add_zero]
          exact hexc r hr.1 h
    _ = C * (∫ r in excBand, excW X r ∂μ' + ∫ r in regBand, regW 1 r ∂μ') := by
        rw [integral_const_mul, integral_add hint1 hint2, integral_indicator hEm,
          integral_indicator hRm]

end LeafMaass

open LeafMaass in

theorem maass_bound' (D : SpecData) (hC : SpecCauchy D) (hS : SpecSupport D) (hP : SpecProfile D)
    (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (X₁ X₂ : ℝ)
    (hpt : TracePt R m s J Y) (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) :
    ‖D.maass R m s J β Y g U‖ ≤ Dg g * max 1 (Y ^ 2 / (X₁ * X₂)) ^ (1/4 : ℝ) *
      Real.sqrt (∫ r in excBand, excW X₁ r ∂D.μ R m U + ∫ r in regBand, regW 1 r ∂D.μ R m U) *
      Real.sqrt (∫ r in excBand, excW X₂ r ∂D.ν R s J β U + ∫ r in regBand, regW 1 r ∂D.ν R s J β U) := by
  obtain ⟨hR, hm, hJ, hs, hY⟩ := hpt
  have h10 : 0 < X₁ := by linarith
  have h20 : 0 < X₂ := by linarith
  have hq : 0 < X₁ / X₂ := div_pos h10 h20
  set ρ : ℝ → ℝ := fun r => (X₁ / X₂) ^ Real.sqrt (1/4 - r) with hρdef
  have hρc : Continuous ρ :=
    Continuous.rpow continuous_const (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
      (fun _ => Or.inl hq.ne')
  have hρp : ∀ r, 0 < ρ r := fun r => Real.rpow_pos_of_pos hq _
  have hcs := hC R m s J β Y g U ρ ⟨hR, hm, hJ, hs, hY⟩ hρc hρp
  set G : ℝ := max 1 (Y ^ 2 / (X₁ * X₂)) ^ (1/4 : ℝ) with hGdef
  set f : ℝ → ℂ := D.mult R s Y g U with hfdef
  have hDg : 0 ≤ Dg g := by
    have hb := derivativeBudget_nonneg g
    have hl : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    unfold Dg
    have : 0 ≤ 1 + Real.log (2 * Y) := by linarith
    positivity
  have hG1 : 1 ≤ G := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  have hDG : 0 ≤ Dg g * G := mul_nonneg hDg (by linarith)

  have hθ : ∀ r, 3/16 ≤ r → Real.sqrt (1/4 - r) ≤ 1/4 := by
    intro r hr
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hθ0 : ∀ r, 1/4 ≤ r → ρ r = 1 := by
    intro r hr
    simp only [hρdef, Real.sqrt_eq_zero'.mpr (by linarith : 1/4 - r ≤ 0), Real.rpow_zero]
  have hreg' : ∀ r, 1/4 ≤ r → ‖f r‖ ≤ Dg g * G * regW 1 r := by
    intro r hr
    calc ‖f r‖ ≤ Dg g * regW 1 r := (hP R s Y g U r hR hs hY).2 hr
      _ = Dg g * 1 * regW 1 r := by ring
      _ ≤ Dg g * G * regW 1 r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG1 hDg) (regW_nonneg r)

  obtain ⟨hμfin, hμsupp⟩ := hS.1 R (m : ℤ) U hR (by exact_mod_cast hm.ne')
  have h1 : ∫ r, ‖f r‖ * ρ r ∂D.μ R m U ≤
      Dg g * G * (∫ r in excBand, excW X₁ r ∂D.μ R m U + ∫ r in regBand, regW 1 r ∂D.μ R m U) := by
    refine integral_le_bands _ U hμsupp hX₁ hDG _ (fun r => mul_nonneg (norm_nonneg _) (hρp r).le) ?_ ?_
    · intro r hr1 hr2
      have hp := (hP R s Y g U r hR hs hY).1 ⟨hr1, hr2.le⟩
      calc ‖f r‖ * ρ r ≤ Dg g * Y ^ (2 * Real.sqrt (1/4 - r)) * ρ r :=
            mul_le_mul_of_nonneg_right hp (hρp r).le
        _ = Dg g * (Y ^ (2 * Real.sqrt (1/4 - r)) * (X₁ / X₂) ^ Real.sqrt (1/4 - r)) := by
            rw [hρdef]; ring
        _ ≤ Dg g * (G * X₁ ^ (2 * Real.sqrt (1/4 - r))) :=
            mul_le_mul_of_nonneg_left (alg hY hX₁ hX₂ (Real.sqrt_nonneg _) (hθ r hr1)) hDg
        _ = Dg g * G * excW X₁ r := by unfold excW; ring
    · intro r hr
      rw [hθ0 r hr, mul_one]; exact hreg' r hr

  obtain ⟨hνfin, hνsupp⟩ := hS.2 R s J β U hR hJ hs
  have h2 : ∫ r, ‖f r‖ / ρ r ∂D.ν R s J β U ≤
      Dg g * G * (∫ r in excBand, excW X₂ r ∂D.ν R s J β U +
        ∫ r in regBand, regW 1 r ∂D.ν R s J β U) := by
    refine integral_le_bands _ U hνsupp hX₂ hDG _ (fun r => div_nonneg (norm_nonneg _) (hρp r).le) ?_ ?_
    · intro r hr1 hr2
      have hp := (hP R s Y g U r hR hs hY).1 ⟨hr1, hr2.le⟩
      set t := Real.sqrt (1/4 - r) with ht
      have hsw : Y ^ (2 * t) / (X₁ / X₂) ^ t = Y ^ (2 * t) * (X₂ / X₁) ^ t := by
        rw [Real.div_rpow h10.le h20.le, Real.div_rpow h20.le h10.le]
        have p1 : 0 < X₁ ^ t := Real.rpow_pos_of_pos h10 t
        have p2 : 0 < X₂ ^ t := Real.rpow_pos_of_pos h20 t
        field_simp
      have hG' : G = max 1 (Y ^ 2 / (X₂ * X₁)) ^ (1/4 : ℝ) := by rw [hGdef, mul_comm X₂ X₁]
      calc ‖f r‖ / ρ r ≤ Dg g * Y ^ (2 * t) / ρ r :=
            div_le_div_of_nonneg_right hp (hρp r).le
        _ = Dg g * (Y ^ (2 * t) / (X₁ / X₂) ^ t) := by rw [hρdef]; ring
        _ = Dg g * (Y ^ (2 * t) * (X₂ / X₁) ^ t) := by rw [hsw]
        _ ≤ Dg g * (G * X₂ ^ (2 * t)) := by
            rw [hG']
            exact mul_le_mul_of_nonneg_left (alg hY hX₂ hX₁ (Real.sqrt_nonneg _) (hθ r hr1)) hDg
        _ = Dg g * G * excW X₂ r := by unfold excW; ring
    · intro r hr
      rw [hθ0 r hr, div_one]; exact hreg' r hr

  calc ‖D.maass R m s J β Y g U‖
      ≤ Real.sqrt (∫ r, ‖f r‖ * ρ r ∂D.μ R m U) * Real.sqrt (∫ r, ‖f r‖ / ρ r ∂D.ν R s J β U) := hcs
    _ ≤ Real.sqrt (Dg g * G * (∫ r in excBand, excW X₁ r ∂D.μ R m U +
            ∫ r in regBand, regW 1 r ∂D.μ R m U)) *
        Real.sqrt (Dg g * G * (∫ r in excBand, excW X₂ r ∂D.ν R s J β U +
            ∫ r in regBand, regW 1 r ∂D.ν R s J β U)) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.sqrt_mul hDG, Real.sqrt_mul hDG]
        have hsq := Real.mul_self_sqrt hDG
        set a := Real.sqrt (Dg g * G)
        set b := Real.sqrt (∫ r in excBand, excW X₁ r ∂D.μ R m U + ∫ r in regBand, regW 1 r ∂D.μ R m U)
        set c := Real.sqrt (∫ r in excBand, excW X₂ r ∂D.ν R s J β U +
          ∫ r in regBand, regW 1 r ∂D.ν R s J β U)
        calc a * b * (a * c) = (a * a) * b * c := by ring
          _ = Dg g * G * b * c := by rw [hsq]

end BlueMod.Exc
end

