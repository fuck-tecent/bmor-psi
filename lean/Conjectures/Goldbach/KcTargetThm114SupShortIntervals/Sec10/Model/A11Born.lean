import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.A11Raw
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.A11Arc
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.A11Geo
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Struct

/-! Section 10, Proposition A.11 (owner KTa3): the rows of the exact linked edges in which all
the arriving primes are born.

* `testA11`: the test of Proposition A.11, (G1) at `(g₁, g₂)` and (G3) at the second ratio
  `ρ₂(w) = rho2Rel`, with `X = M₁ M₂`.
* `modelA11`: the model with this test, the cell weight `cellW U T x y N r` and the positions
  `posOne`.
* `born_mass`: for a state `u` and a cofactor `d = c/b` of its label, the arriving products `T`
  of the born moves from `u` with cofactor `d` and nonzero weight satisfy
  `∑ 1/T ≤ 2^k (8 υ₁ min(1, l/X) + 3 L^(-K₀)) V` (multipliers compatible with `b`, Lemma A.13
  via the test (G3), the arc of length `l/(m s)` from `geo_arc`, and (A.26)). -/

namespace KcSec10.MW

open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.GW

noncomputable section

local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- The test of Proposition A.11: (G1) and (G3) at the second ratio. -/
def testA11 (lam : ℕ → ℝ) (N k M₁ M₂ Y D : ℕ) (s t₀ r g₁ g₂ d₁ γ₀ : ℝ) (Tc : ℕ → ℝ × ℝ)
    (w : ℤ × ℤ) (c : ℕ) : Prop :=
  g1TestW lam N k Y D g₁ g₂ r w c ∧
    KcSec10.Cells.G3 N k lam Tc Y D d₁ γ₀ ((M₁ : ℝ) * (M₂ : ℝ)) c
      (rho2Rel N M₁ M₂ Y D s t₀ r w)

/-- The model of Proposition A.11. -/
abbrev modelA11 (lam : ℕ → ℝ) (N k : ℕ) (ι ϱ A₀ : ℝ) (η ψ : ℝ → ℝ) (M₁ M₂ Y D : ℕ)
    (s t₀ r g₁ g₂ d₁ γ₀ : ℝ) (U : Finset ℕ) (Tc : ℕ → ℝ × ℝ) : ModelParamsW :=
  modelParamsW lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r
    (testA11 lam N k M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ Tc)
    (cellW U Tc (((D * Y * M₁ : ℕ) : ℝ) * s) ((M₂ : ℝ) * t₀) (N : ℝ) r)
    (posOne N M₁ M₂ Y D s t₀ r)

/-- `1/a ≤ 2^k V ϖ(a)` for `a ∈ A`. -/
theorem inv_le_varpi {N k : ℕ} {lam : ℕ → ℝ} (h : KcSec10.Bil.Adm k lam) {a : ℕ}
    (ha : KcThm26.InA N k lam a)
    (hV : ∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) :
    (1 : ℝ) / (a : ℝ) ≤ 2 ^ k * KcThm26.Vmass N k lam * KcThm114.varpi N k lam a := by
  rw [KcSec10.Bil.varpi_eq h ha]
  have ea : (a : ℝ) = ∏ i : Fin k, (KcSec10.Bil.pr N k lam a i : ℝ) := by
    conv_lhs => rw [KcSec10.Bil.eq_prod_pr h ha]
    push_cast
    rfl
  have h2 : (2 : ℝ) ^ k = ∏ _i : Fin k, (2 : ℝ) := by simp
  rw [ea, KcThm26.Vmass, one_div, ← Finset.prod_inv_distrib, h2, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun i _ => by positivity)
  intro i _
  have hp : (1 : ℝ) ≤ (KcSec10.Bil.pr N k lam a i : ℝ) := by
    exact_mod_cast KcSec10.Bil.pr_pos ha i
  have hv := hV i
  set V := ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)
  set p := (KcSec10.Bil.pr N k lam a i : ℝ)
  have e : 2 * V * (1 / (V * (p + 1))) = 2 / (p + 1) := by field_simp
  rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The windows of `b` and `a` meet when `b (N - p) = a (N - p')` with `p ∈ T_a`, `p' ∈ T_b`. -/
theorem windows_of_compat (N : ℕ) (Tc : ℕ → ℝ × ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {p p' : ℝ} (hp : (Tc a).1 ≤ p ∧ p ≤ (Tc a).2) (hp' : (Tc b).1 ≤ p' ∧ p' ≤ (Tc b).2)
    (he : (b : ℝ) * ((N : ℝ) - p) = (a : ℝ) * ((N : ℝ) - p')) :
    KcThm114.WindowsMeet N Tc b a := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hq : ((N : ℝ) - p) / a = ((N : ℝ) - p') / b := by
    rw [div_eq_div_iff har.ne' hbr.ne']; linarith
  unfold KcThm114.WindowsMeet
  have h1 : ((N : ℝ) - (Tc b).2) / b ≤ ((N : ℝ) - p') / b :=
    div_le_div_of_nonneg_right (by linarith) hbr.le
  have h2 : ((N : ℝ) - p') / b ≤ ((N : ℝ) - (Tc b).1) / b :=
    div_le_div_of_nonneg_right (by linarith) hbr.le
  have h3 : ((N : ℝ) - (Tc a).2) / a ≤ ((N : ℝ) - p) / a :=
    div_le_div_of_nonneg_right (by linarith) har.le
  have h4 : ((N : ℝ) - p) / a ≤ ((N : ℝ) - (Tc a).1) / a :=
    div_le_div_of_nonneg_right (by linarith) har.le
  refine max_le (le_min ?_ ?_) (le_min ?_ ?_)
  · linarith
  · linarith
  · linarith
  · linarith

set_option maxHeartbeats 4000000 in
/-- The born rows of Proposition A.11: for a state `u` and a cofactor `d` of its label,
`∑_T [born move with cofactor d and nonzero weight] / T ≤ 2^k (8 υ₁ υ₂ + 3 L^(-K₀)) V`. -/
theorem born_mass {lam : ℕ → ℝ} {N k : ℕ} {ι ϱ A₀ : ℝ} {η ψ : ℝ → ℝ} {M₁ M₂ Y D : ℕ}
    {s t₀ r g₁ g₂ d₁ γ₀ : ℝ} {U : Finset ℕ} {Tc : ℕ → ℝ × ℝ} {l υ₁ : ℝ}
    (hadm : KcSec10.Bil.Adm k lam)
    (hVi : ∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ))
    (hAY : KcThm26.AY N k lam Y = KcThm26.CM.AY lam N (Finset.range k) Y)
    (hVm : KcThm26.Vmass N k lam = KcThm26.CM.VV lam N (Finset.range k))
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hY : 1 ≤ Y) (hD : 1 ≤ D) (hs : 1 ≤ s) (hd₁ : 0 ≤ d₁)
    (hcells : KcThm114.IsCells N l Tc) (hυ0 : 0 ≤ υ₁) (hυ₁ : υ₁ ≤ 1)
    (hA26 : ∀ b ∈ U, b ∈ KcThm26.AY N k lam Y → KcThm114.nuY N k lam Tc Y b ≤ υ₁)
    (hX : (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ))
    (hL : 1 ≤ Real.log (N : ℝ))
    (h100 : 100 ≤ Real.log (N : ℝ) ^ KcSec10.Cells.K0of d₁)
    (hlog : 20 * (1 + Real.log (Real.log (N : ℝ) ^ (2 * KcSec10.Cells.K0of d₁))) ≤
      Real.log (N : ℝ) ^ KcSec10.Cells.K0of d₁)
    (h2π : 2 * Real.pi ≤ Real.log (N : ℝ) ^ (2 : ℝ)) :
    let P := modelA11 lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ U Tc
    ∀ u ∈ P.states, ∀ z : P.Memory, ∀ d ∈ P.cofactors u.2,
      ∑ T ∈ P.productsOn P.Jp, (if bornGood P u z T d then (1 : ℝ) / (T : ℝ) else 0) ≤
        (2 ^ k * (8 * υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) +
          3 * Real.log (N : ℝ) ^ (-KcSec10.Cells.K0of d₁))) * KcThm26.CM.VV P.lam P.H P.Jp := by
  intro P u hu z d hd
  -- the state `u`
  have hmem := Finset.mem_filter.mp hu
  obtain ⟨hw, hc⟩ := Finset.mem_product.mp hmem.1
  have htest : testA11 lam N k M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ Tc u.1 u.2 := hmem.2.2
  obtain ⟨_, hgcd, hsτ1, _hsτ16, hpos⟩ := Finset.mem_filter.mp hw
  change (1 : ℝ) ≤ s * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)) at hsτ1
  change (s * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)) ≤ 16) at _hsτ16
  change 1 ≤ t₀ * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)) -
      ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (u.1.2 : ℝ) ∧
    t₀ * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)) -
      ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (u.1.2 : ℝ) ≤ 2 at hpos
  have hcI := Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1
  change 1 ≤ u.2 ∧ u.2 ≤ 8 * D * Y at hcI
  -- the cofactor `d = c / b`
  obtain ⟨b, hbmem, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hbdivs, hbA, hDle, hlt⟩ := Finset.mem_filter.mp hbmem
  have hbdvd : b ∣ u.2 := (Nat.mem_divisors.mp hbdivs).1
  have hc0 : u.2 ≠ 0 := (Nat.mem_divisors.mp hbdivs).2
  change D ≤ u.2 / b at hDle
  change u.2 / b < 2 * D at hlt
  have hbAY : b ∈ KcThm26.AY N k lam Y := by rw [hAY]; exact hbA
  have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hbAY).1
  -- the second ratio
  have hM₂r : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂
  have hρ' : rho2Rel N M₁ M₂ Y D s t₀ r u.1 = -rrel r u.1 + (N : ℝ) /
      ((((D * Y * M₁ : ℕ) : ℝ) * s * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ))) *
        ((M₂ : ℝ) * t₀ * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)) -
          (N : ℝ) * (u.1.2 : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * s))) := by
    unfold rho2Rel u1Pt
    rw [u2Pt_eq N M₁ M₂ Y D s t₀ r u.1 (by positivity)]
  have hG3 := htest.2
  rw [hρ'] at hG3
  -- real quantities
  set L := Real.log (N : ℝ) with hLdef
  set K₀ := KcSec10.Cells.K0of d₁ with hK₀def
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hXdef
  set τ : ℝ := (u.1.1 : ℝ) + r * (u.1.2 : ℝ) with hτdef
  set Q : ℝ := ((D * Y * M₁ : ℕ) : ℝ) with hQdef
  set xr : ℝ := Q * s with hxrdef
  set yr : ℝ := (M₂ : ℝ) * t₀ with hyrdef
  set S : ℝ := yr * τ - (N : ℝ) * (u.1.2 : ℝ) / xr with hSdef
  set cr : ℝ := (u.2 : ℝ) with hcrdef
  set m : ℝ := xr * τ / cr with hmdef
  set ρ : ℝ := -rrel r u.1 + (N : ℝ) / ((xr * τ) * S) with hρdef
  set lamA : ℝ := l / (m * S) with hlamdef
  set ξ : ℝ := X / (m * S) with hξdef
  set c₀ : ℝ := cr * ρ - lamA with hc₀def
  have hLpos : 0 < L := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by
    have : 1 ≤ D * Y * M₁ := Nat.mul_pos (Nat.mul_pos hD hY) hM₁
    rw [hQdef]; exact_mod_cast this
  have hQe : Q = (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) := by rw [hQdef]; push_cast; ring
  have hxr : 0 < xr := by positivity
  have hτ : 0 < τ := by
    by_contra h
    have h' : τ ≤ 0 := le_of_not_gt h
    nlinarith
  set F : ℝ := t₀ * τ - ((N : ℝ) / (Q * (M₂ : ℝ) * s)) * (u.1.2 : ℝ) with hFdef
  have hSF : S = (M₂ : ℝ) * F := by
    rw [hSdef, hFdef, hyrdef, hxrdef]
    field_simp
  have hS1 : (M₂ : ℝ) ≤ S := by rw [hSF]; nlinarith [hpos.1]
  have hS2 : S ≤ 2 * (M₂ : ℝ) := by rw [hSF]; nlinarith [hpos.2]
  have hSpos : 0 < S := by linarith
  have hcpos : (0 : ℝ) < cr := by
    rw [hcrdef]; exact_mod_cast Nat.pos_of_ne_zero hc0
  have hcle : cr ≤ 8 * (D : ℝ) * (Y : ℝ) := by
    rw [hcrdef]; exact_mod_cast hcI.2
  have hcge : (D : ℝ) * (Y : ℝ) ≤ cr := by
    have h1 : u.2 = b * (u.2 / b) := (Nat.mul_div_cancel' hbdvd).symm
    have h2 : Y * D ≤ b * (u.2 / b) := Nat.mul_le_mul hbI.1 hDle
    rw [← h1] at h2
    rw [hcrdef]
    have : (Y : ℝ) * (D : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast h2
    linarith
  have hA1 : Q ≤ xr * τ := by
    rw [hxrdef, mul_assoc]; nlinarith
  have hA2 : xr * τ ≤ 16 * Q := by
    rw [hxrdef, mul_assoc]; nlinarith
  have hmS : 0 < m * S := by positivity
  have hXpos : 0 < X := by positivity
  have hξe : ξ = X * cr / (xr * τ * S) := by
    rw [hξdef, hmdef]; field_simp
  have hξ8 : ξ ≤ 8 := by
    rw [hξe, div_le_iff₀ (by positivity)]
    have : X * cr ≤ X * (8 * (D : ℝ) * (Y : ℝ)) := mul_le_mul_of_nonneg_left hcle hXpos.le
    have h2 : (M₂ : ℝ) * Q ≤ S * (xr * τ) := mul_le_mul hS1 hA1 (by positivity) hSpos.le
    rw [hQe] at h2
    nlinarith
  have hξ32 : 1 / 32 ≤ ξ := by
    rw [hξe, le_div_iff₀ (by positivity)]
    have : X * ((D : ℝ) * (Y : ℝ)) ≤ X * cr := mul_le_mul_of_nonneg_left hcge hXpos.le
    have h2 : xr * τ * S ≤ (16 * Q) * (2 * (M₂ : ℝ)) :=
      mul_le_mul hA2 hS2 hSpos.le (by positivity)
    rw [hQe] at h2
    nlinarith
  have hl0 : 0 < l := hcells.1
  have hlam0 : 0 ≤ lamA := by positivity
  have hlamξ : lamA = l / X * ξ := by rw [hlamdef, hξdef]; field_simp
  have hlam8 : lamA ≤ 8 * (l / X) := by
    rw [hlamξ]; have : 0 ≤ l / X := by positivity
    nlinarith
  -- the born moves
  have hsub : ∀ T ∈ P.productsOn P.Jp, bornGood P u z T (u.2 / b) →
      b ∈ U ∧ T ∈ KcSec10.Cells.Nb N k lam Tc Y b ∧
        Int.fract (((u.2 / b * T : ℕ) : ℝ) * ρ + (Tc T).1 * ξ / X - c₀) ≤ lamA := by
    intro T _ hT
    obtain ⟨v, hvR, hg, hew⟩ := hT
    obtain ⟨hvc, hraw⟩ := Finset.mem_filter.mp hvR
    obtain ⟨hin, ha, _⟩ := incoming_of_cohort_empty P hvc
    change v.2 / u.2.gcd v.2 = T at hin
    have hdep : u.2 / u.2.gcd v.2 = b := by rw [hg]; exact Nat.div_div_self hbdvd hc0
    set g := u.2.gcd v.2 with hgdef
    have hg0 : 0 < g := by rw [hg]; omega
    have hv2 : v.2 = T * g := by rw [← hin]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
    have hu2 : u.2 = b * g := by rw [← hdep]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have hTA : T ∈ KcThm26.AY N k lam Y := by
      rw [hAY, ← hin]; exact ha.2.1
    have hTI := Finset.mem_Icc.mp (Finset.mem_filter.mp hTA).1
    have hTpos : 0 < T := by omega
    have hbpos : 0 < b := by omega
    change cellInd U Tc xr yr (N : ℝ) r u v ≠ 0 at hew
    unfold cellInd at hew
    obtain ⟨h12, h3⟩ := mul_ne_zero_iff.mp hew
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h12
    rw [← hgdef] at h2 h3
    rw [hin] at h2
    rw [hdep] at h3
    have hU : u.2 / g ∈ U ∧ v.2 / g ∈ U := by
      unfold multInd at h1
      rw [← hgdef] at h1
      by_contra hn
      exact h1 (if_neg hn)
    rw [hdep] at hU
    have hpT : (Tc T).1 ≤ cellPt xr yr (N : ℝ) r u v ∧ cellPt xr yr (N : ℝ) r u v ≤ (Tc T).2 := by
      unfold inCell at h2
      by_contra hn
      exact h2 (if_neg hn)
    have hpb : (Tc b).1 ≤ cellPt xr yr (N : ℝ) r v u ∧ cellPt xr yr (N : ℝ) r v u ≤ (Tc b).2 := by
      unfold inCell at h3
      by_contra hn
      exact h3 (if_neg hn)
    have hdetZ : u.1.1 * v.1.2 - u.1.2 * v.1.1 = (v.2 : ℤ) - u.2 := hraw
    have hu2r : (u.2 : ℝ) = (b : ℝ) * (g : ℝ) := by rw [hu2]; push_cast; ring
    have hv2r : (v.2 : ℝ) = (T : ℝ) * (g : ℝ) := by rw [hv2]; push_cast; ring
    have hdetR : ((u.1.1 * v.1.2 - u.1.2 * v.1.1 : ℤ) : ℝ) = (T : ℝ) * g - (b : ℝ) * g := by
      rw [hdetZ]; push_cast; rw [hu2r, hv2r]
    have hcomp := compat_real xr yr (N : ℝ) r u.1 v.1 hxr.ne' (b : ℝ) (T : ℝ) (g : ℝ)
      (by positivity) (by positivity) (by positivity) hdetR
    have hpe : cellPt xr yr (N : ℝ) r u v = (xr * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ))) /
        ((b : ℝ) * g) * (yr * ((v.1.1 : ℝ) + r * (v.1.2 : ℝ)) - (N : ℝ) * (v.1.2 : ℝ) / xr) := by
      unfold cellPt; rw [hu2r]
    have hpe' : cellPt xr yr (N : ℝ) r v u = (xr * ((v.1.1 : ℝ) + r * (v.1.2 : ℝ))) /
        ((T : ℝ) * g) * (yr * ((u.1.1 : ℝ) + r * (u.1.2 : ℝ)) - (N : ℝ) * (u.1.2 : ℝ) / xr) := by
      unfold cellPt; rw [hv2r]
    have hwin : KcThm114.WindowsMeet N Tc b T := by
      refine windows_of_compat N Tc hTpos hbpos hpT hpb ?_
      rw [hpe, hpe']
      exact hcomp
    refine ⟨hU.1, Finset.mem_filter.mpr ⟨hTA, hwin⟩, ?_⟩
    have hp2 : cellPt xr yr (N : ℝ) r u v ≤ (Tc T).1 + l := by
      have := (hcells.2.2 T).2.2.2
      linarith [hpT.2]
    have hgeo := geo_arc xr yr (N : ℝ) r u.1 v.1 hgcd hxr hτ hSpos u.2 v.2
      (Nat.pos_of_ne_zero hc0) hdetZ (Tc T).1 l hpT.1 hp2
    simp only at hgeo
    have hcast : ((u.2 / b * T : ℕ) : ℝ) = (v.2 : ℝ) := by
      rw [hv2, ← hg, mul_comm]
    have hxi : (Tc T).1 * ξ / X = (Tc T).1 / (m * S) := by
      rw [hξdef]; field_simp
    rw [hcast, hxi, hc₀def, hlamdef]
    exact hgeo
  -- the sum
  by_cases hex : ∃ T ∈ P.productsOn P.Jp, bornGood P u z T (u.2 / b)
  · obtain ⟨T₀, hT₀, hg₀⟩ := hex
    have hbU := (hsub T₀ hT₀ hg₀).1
    have hW : ∑ a ∈ KcSec10.Cells.Nb N k lam Tc Y b, KcThm114.varpi N k lam a ≤ υ₁ :=
      hA26 b hbU hbAY
    -- the grid point
    set δX := KcSec10.Cells.deltaX N d₁ γ₀ with hδdef
    have hδ : 0 < δX := Real.rpow_pos_of_pos hLpos _
    set j : ℕ := ⌊(ξ - 1 / 32) / δX⌋₊ with hjdef
    have hq0 : 0 ≤ (ξ - 1 / 32) / δX := div_nonneg (by linarith) hδ.le
    have hj1 : (j : ℝ) ≤ (ξ - 1 / 32) / δX := Nat.floor_le hq0
    have hj2 : (ξ - 1 / 32) / δX < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj8 : (j : ℝ) ≤ 8 / δX :=
      hj1.trans (div_le_div_of_nonneg_right (by linarith) hδ.le)
    have hjξ : |ξ - KcSec10.Cells.xiG N d₁ γ₀ j| ≤ δX := by
      unfold KcSec10.Cells.xiG
      rw [← hδdef]
      have e1 := (le_div_iff₀ hδ).mp hj1
      have e2 := (div_lt_iff₀ hδ).mp hj2
      rw [abs_le]; constructor <;> nlinarith
    have hPa : ∀ a ∈ KcSec10.Cells.Nb N k lam Tc Y b,
        |(fun a => (Tc a).1) a * (ξ - KcSec10.Cells.xiG N d₁ γ₀ j)| ≤ (N : ℝ) * δX := by
      intro a _
      obtain ⟨h0, h1, h2, _⟩ := hcells.2.2 a
      simp only
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul (by linarith) hjξ (abs_nonneg _) (by positivity)
    have hNX : (N : ℝ) ≤ X * L ^ (γ₀ + 1) := by
      have h := mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hLpos.le (γ₀ + 1))
      rw [mul_assoc, ← Real.rpow_add hLpos, show -γ₀ - 1 + (γ₀ + 1) = 0 by ring,
        Real.rpow_zero, mul_one] at h
      exact h
    have hε : 2 * Real.pi * L ^ (2 * K₀) * ((N : ℝ) * δX) / X ≤ L ^ (-(2 * K₀)) := by
      rw [div_le_iff₀ hXpos]
      have e1 : L ^ (2 * K₀) * L ^ (γ₀ + 1) * δX = L ^ (-(2 * K₀)) * L ^ (-(2 : ℝ)) := by
        rw [hδdef, KcSec10.Cells.deltaX, ← hLdef, ← hK₀def, ← Real.rpow_add hLpos,
          ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        congr 1; ring
      have e2 : L ^ (-(2 : ℝ)) * L ^ (2 : ℝ) = 1 := by
        rw [← Real.rpow_add hLpos]; simp
      have hpos1 : 0 ≤ L ^ (2 * K₀) := by positivity
      have hpos2 : 0 ≤ L ^ (-(2 * K₀)) := by positivity
      have hpos3 : 0 ≤ L ^ (-(2 : ℝ)) := by positivity
      have h1 : 2 * Real.pi * L ^ (2 * K₀) * ((N : ℝ) * δX) ≤
          2 * Real.pi * L ^ (2 * K₀) * (X * L ^ (γ₀ + 1) * δX) := by
        gcongr
      have h2 : 2 * Real.pi * L ^ (2 * K₀) * (X * L ^ (γ₀ + 1) * δX) =
          X * (2 * Real.pi) * (L ^ (-(2 * K₀)) * L ^ (-(2 : ℝ))) := by
        rw [← e1]; ring
      have h3 : 2 * Real.pi * L ^ (-(2 : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h2π hpos3
        rw [mul_comm (L ^ (2 : ℝ)), e2] at this
        linarith
      have h4 : X * (2 * Real.pi) * (L ^ (-(2 * K₀)) * L ^ (-(2 : ℝ))) ≤ L ^ (-(2 * K₀)) * X := by
        have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hXpos.le hpos2)
        nlinarith
      linarith
    have hK₀pos : 0 < K₀ := by rw [hK₀def, KcSec10.Cells.K0of]; linarith
    have hG : ∀ l' : ℕ, 1 ≤ l' → (l' : ℝ) ≤ L ^ (2 * K₀) →
        ‖∑ a ∈ KcSec10.Cells.Nb N k lam Tc Y b, (KcThm114.varpi N k lam a : ℂ) *
            KcSec10.Cells.eC ((l' : ℝ) * (fun a => (Tc a).1) a *
              KcSec10.Cells.xiG N d₁ γ₀ j / X) *
            KcSec10.Cells.eC ((((l' * (u.2 / b) * a : ℕ) : ℤ) : ℝ) * ρ)‖ ≤ L ^ (-(2 * K₀)) := by
      intro l' hl1 hl2
      exact hG3 b hbAY hbdvd hDle hlt l' hl1 hl2 j hj8
    have hA := arc_G3 (KcSec10.Cells.Nb N k lam Tc Y b) (KcThm114.varpi N k lam)
      (fun a => (Tc a).1) (fun a _ => KcSec10.Cells.varpi_nonneg N k lam a) υ₁ hW hυ₁ L K₀
      hLpos hK₀pos h100 hlog (u.2 / b) ρ ξ (KcSec10.Cells.xiG N d₁ γ₀ j) X ((N : ℝ) * δX)
      hXpos hPa hε hG c₀ lamA hlam0
    set Fs := (KcSec10.Cells.Nb N k lam Tc Y b).filter (fun a =>
      Int.fract (((u.2 / b * a : ℕ) : ℝ) * ρ + (Tc a).1 * ξ / X - c₀) ≤ lamA) with hFs
    -- the mass of the arc
    have hmass : ∑ a ∈ Fs, KcThm114.varpi N k lam a ≤
        8 * υ₁ * min 1 (l / X) + 3 * L ^ (-K₀) := by
      have h3 : 0 ≤ 3 * L ^ (-K₀) := by positivity
      rcases le_total (l / X) 1 with hlX | hlX
      · rw [min_eq_right hlX]
        refine hA.trans ?_
        have := mul_le_mul_of_nonneg_right hlam8 hυ0
        nlinarith
      · rw [min_eq_left hlX]
        have hsub' : ∑ a ∈ Fs, KcThm114.varpi N k lam a ≤
            ∑ a ∈ KcSec10.Cells.Nb N k lam Tc Y b, KcThm114.varpi N k lam a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun a _ _ => KcSec10.Cells.varpi_nonneg N k lam a)
        nlinarith
    have hstep1 : ∑ T ∈ P.productsOn P.Jp, (if bornGood P u z T (u.2 / b) then (1 : ℝ) / (T : ℝ) else 0) ≤
        ∑ a ∈ Fs, (1 : ℝ) / (a : ℝ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro T hT
        obtain ⟨hTp, hTg⟩ := Finset.mem_filter.mp hT
        obtain ⟨_, hTN, hTarc⟩ := hsub T hTp hTg
        exact Finset.mem_filter.mpr ⟨hTN, hTarc⟩
      · intro a _ _; positivity
    have hstep2 : ∑ a ∈ Fs, (1 : ℝ) / (a : ℝ) ≤
        ∑ a ∈ Fs, 2 ^ k * KcThm26.Vmass N k lam * KcThm114.varpi N k lam a := by
      apply Finset.sum_le_sum
      intro a ha
      have haN := (Finset.mem_filter.mp ha).1
      have haA := (Finset.mem_filter.mp haN).1
      exact inv_le_varpi hadm (Finset.mem_filter.mp haA).2 hVi
    rw [← Finset.mul_sum] at hstep2
    have hVpos : 0 ≤ KcThm26.Vmass N k lam := by
      unfold KcThm26.Vmass; exact Finset.prod_nonneg (fun i _ => (hVi i).le)
    have hVeq : KcThm26.CM.VV P.lam P.H P.Jp = KcThm26.Vmass N k lam := hVm.symm
    rw [hVeq]
    calc _ ≤ _ := hstep1
      _ ≤ _ := hstep2
      _ ≤ 2 ^ k * KcThm26.Vmass N k lam * (8 * υ₁ * min 1 (l / X) + 3 * L ^ (-K₀)) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := by ring
  · have hex' : ∀ T ∈ P.productsOn P.Jp, ¬ bornGood P u z T (u.2 / b) :=
      fun T hT hg => hex ⟨T, hT, hg⟩
    have h0 : ∑ T ∈ P.productsOn P.Jp,
        (if bornGood P u z T (u.2 / b) then (1 : ℝ) / (T : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun T hT => if_neg (hex' T hT))
    rw [h0]
    have hV : 0 ≤ KcThm26.CM.VV P.lam P.H P.Jp := Finset.prod_nonneg (fun i _ =>
      Finset.sum_nonneg (fun p _ => by positivity))
    have h3 : 0 ≤ 3 * Real.log (N : ℝ) ^ (-KcSec10.Cells.K0of d₁) := by positivity
    have hmin : 0 ≤ min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) :=
      le_min zero_le_one (div_nonneg hcells.1.le (by positivity))
    positivity

end

end KcSec10.MW
