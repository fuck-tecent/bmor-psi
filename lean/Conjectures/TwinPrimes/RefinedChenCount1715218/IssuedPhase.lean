import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedCore
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.SmoothPoisson
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

/-
Adapted from the Goldbach-Proofs contributors, Apache-2.0.
Sources at ef86c8cf0973cda7d79612cc4c2e2555dd69f720 are listed below.
The small conductor estimates here use CosetLograngeAp, as in
PrimeSquareMinusTwoUpperSieve. Local dispersion declarations are renamed.
-/


open TwinSwitch.Disp

section ReboundETwoDI

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwoDI
section
namespace TwinSwitch.RChenETwo

 
noncomputable def phaseInv (a q : ℕ) (c : ℤ) : ℂ :=
  SwitchSqrt.eC ((c : ℝ) * (WeakChen17693.rChen_zmodInvNat q a : ℝ) / (q : ℝ))

end TwinSwitch.RChenETwo
end

section
open Finset
open scoped Classical

namespace TwinSwitch.RChenETwo

noncomputable section

 
def DIKernel (ψ : ℕ → ℝ) (N : ℝ) (u v : ℕ) (w : ℤ) : ℂ :=
  ∑ n₁ ∈ Icc 1 ⌈5*N⌉₊, ∑ n₂ ∈ Icc 1 ⌈5*N⌉₊,
    if Nat.Coprime (n₂*u) (n₁*v) then
      (ψ n₁ : ℂ) * (ψ n₂ : ℂ) * phaseInv (n₂*u) (n₁*v) w
    else 0

end

end TwinSwitch.RChenETwo

namespace TwinSwitch.RChenETwo
noncomputable section

def diWindow (U : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*U⌋₊).filter fun u => U ≤ (u:ℝ)

def diSign (negative : Bool) (k : ℕ) : ℤ := if negative then -(k : ℤ) else k

def diCost (N U V W : ℝ) : ℝ :=
  N * V * (U * V + W) * (N + N * U) +
  N ^ 3 * V * Real.sqrt ((U * V + W) * U) + N ^ 2 * W * U

 
def SpectralAt (x N C : ℝ) (ψ : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ ψ n ∧ ψ n ≤ 1) ∧
  (∀ n : ℕ, N ≤ (n : ℝ) → (n : ℝ) ≤ 2*N → ψ n = 1) ∧
  ∀ (U V W : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ),
    1 ≤ V → 1 ≤ W → W ≤ U*V →
    x ^ (16/1000 : ℝ) ≤ U → U ≤ x → V ≤ x →
    ‖∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
      B u v (diSign negative k) * DIKernel ψ N u v (diSign negative k)‖ ^ 2 ≤
      C * x ^ (1/10^12 : ℝ) * diCost N U V W *
       (∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
         ‖B u v (diSign negative k)‖ ^ 2)

def SpectralInput : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∀ N : ℝ, 1 < N → x ^ (3/10 : ℝ) ≤ N → N ≤ x →
    ∃ ψ : ℕ → ℝ, SpectralAt x N C ψ

end
end TwinSwitch.RChenETwo
end

end ReboundETwoDI

section ReboundETwoDefs

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwoDefs
section
open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenETwo
noncomputable section

def qWindow (Q : ℕ) : Finset ℕ :=
  (Icc 1 (3*Q)).filter fun q => Q ≤ 2*q ∧ Odd q

def freqs (H : ℕ) : Finset ℤ := (Icc (-(H:ℤ)) H).erase 0

def pairCond (q i j : ℕ) : Prop := i ≠ j ∧ Nat.Coprime i j ∧ i % q = j % q

def modCond (i j t u : ℕ) : Prop :=
  Nat.Coprime t u ∧ Odd t ∧ Odd u ∧ Nat.Coprime i t ∧ Nat.Coprime j u

def compDiv (q i j : ℕ) : ℤ := ((i : ℤ) - j) / (q : ℤ)

 
def smoothPhase (M : ℕ) (M₀ : ℝ) (q i t u : ℕ) (h : ℤ) : ℂ :=
  bumpHat ((h:ℝ)*M / ((q:ℝ)*t*u)) *
    eC (-(h:ℝ)*M₀ / ((q:ℝ)*t*u)) *
    eC (2*(h:ℝ) / ((q:ℝ)*t*u*i))

def rawInner (lwt : ℕ → ℂ) (M H T : ℕ) (M₀ : ℝ) (q i j : ℕ) : ℂ :=
  ∑ t ∈ Icc T (4*T), ∑ u ∈ Icc T (4*T),
    if modCond i j t u then
      lwt t * conj (lwt u) / ((t:ℂ)*u) *
        ∑ h ∈ freqs H,
          (smoothPhase M M₀ q i t u h / (q:ℂ)) *
            phaseInv (j*t) (i*u) (2*h*compDiv q i j)
    else 0

 
def raw (α lwt : ℕ → ℂ) (M N Q R S H : ℕ) (M₀ : ℝ) : ℂ :=
  ∑ q ∈ qWindow Q, ∑ i ∈ Icc N (2*N), ∑ j ∈ Icc N (2*N),
    if pairCond q i j then
      (bumpFun ((q:ℝ)/Q):ℂ) * α i * conj (α j) *
        rawInner lwt M H (R*S) M₀ q i j
    else 0

def splitWeight (R S : ℕ) (w : ℕ → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ s ∈ Icc S (2*S), ∑ r ∈ Icc R (2*R), if t = r*s then w r s else 0

end
end TwinSwitch.RChenETwo
end

end ReboundETwoDefs

section ReboundDispPoisson

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPoisson
section PartDispCRT

open Nat

namespace TwinSwitch.RChenDisp

lemma inverse_mul_modEq {d a : ℕ} (hd : 0 < d) (ha : Nat.Coprime a d) :
    a * WeakChen17693.rChen_zmodInvNat d a ≡ 1 [MOD d] := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one,
    WeakChen17693.rChen_zmodInvNat_eq, ZMod.natCast_zmod_val]
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime a d).mpr ha)

lemma intModEq_mul_cancel {d n : ℕ} {x y : ℤ} (hc : Nat.Coprime n d)
    (h : x * (n : ℤ) ≡ y * (n : ℤ) [ZMOD (d : ℤ)]) : x ≡ y [ZMOD (d : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  exact Int.dvd_of_dvd_mul_left_of_gcd_one (c := (n : ℤ))
    (by simpa [sub_mul] using h) (by exact_mod_cast hc.symm.gcd_eq_one)

lemma intModEq_common_factor {q r s : ℕ} {x y : ℤ} (hq : 0 < q) (hrs : Nat.Coprime r s)
    (hr : x ≡ y [ZMOD (q : ℤ) * r]) (hs : x ≡ y [ZMOD (q : ℤ) * s]) :
    x ≡ y [ZMOD (q : ℤ) * r * s] := by
  rw [Int.modEq_iff_dvd] at hr hs ⊢
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ y - x := dvd_trans (dvd_mul_right (q : ℤ) (r : ℤ)) hr
  rw [hk] at hr hs ⊢
  rw [mul_assoc (q : ℤ), mul_dvd_mul_iff_left hq0]
  rw [mul_dvd_mul_iff_left hq0] at hr hs
  have hc : IsCoprime (r : ℤ) (s : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hrs.gcd_eq_one)
  exact hc.mul_dvd hr hs

 
lemma jointResidue {q r s n₁ n₂ : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hn₁ : 0 < n₁) (_hn₂ : 0 < n₂)
    (hcop₁₂ : Nat.Coprime n₁ n₂) (hcoprs : Nat.Coprime r s)
    (hcop₁ : Nat.Coprime n₁ (q * r)) (hcop₂ : Nat.Coprime n₂ (q * s))
    (hnmod : n₁ ≡ n₂ [MOD q]) :
    let f : ℤ := ((n₁ : ℤ) - n₂) / (q : ℤ)
    let v := WeakChen17693.rChen_zmodInvNat (n₁ * s) (n₂ * r)
    ∃ μ : ℤ,
      (∀ m : ℤ, (m * (n₁ : ℤ) ≡ 2 [ZMOD (q : ℤ) * r]) ∧
          (m * (n₂ : ℤ) ≡ 2 [ZMOD (q : ℤ) * s]) ↔ m ≡ μ [ZMOD (q : ℤ) * r * s]) ∧
      (μ : ℝ) / ((q : ℝ) * r * s) =
        (2 * (f : ℝ) * v) / ((n₁ : ℝ) * s) + 2 / ((q : ℝ) * r * s * n₁) := by
  intro f v
  have hqf : (q : ℤ) * f = (n₁ : ℤ) - n₂ := by
    have hdiv : (q : ℤ) ∣ (n₁ : ℤ) - n₂ := (Int.natCast_modEq_iff.mpr hnmod.symm).dvd
    exact Int.mul_ediv_cancel' hdiv
  have hnr : Nat.Coprime (n₂ * r) (n₁ * s) :=
    (hcop₁₂.symm.mul_right (hcop₂.of_dvd_right (dvd_mul_left _ _))).mul_left
      ((hcop₁.of_dvd_right (dvd_mul_left _ _)).symm.mul_right hcoprs)
  have hv : ((n₂ : ℤ) * r) * (v : ℤ) ≡ 1 [ZMOD (n₁ : ℤ) * s] := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      Int.natCast_modEq_iff.mpr (inverse_mul_modEq (Nat.mul_pos hn₁ hs) hnr)
  let k : ℤ := 2 * f * v
  have hk : k * (n₂ : ℤ) * r ≡ 2 * f [ZMOD (n₁ : ℤ) * s] := by
    convert hv.mul_left (2 * f) using 1 <;> simp [k]
    ring
  obtain ⟨j, hj⟩ := hk.dvd
  have heq : ((q : ℤ) * r * k + 2) * n₂ = (n₁ : ℤ) * (2 - (q : ℤ) * j * s) := by
    linear_combination -(q : ℤ) * hj + 2 * hqf
  have hdvd : (n₁ : ℤ) ∣ (q : ℤ) * r * k + 2 := by
    exact Int.dvd_of_dvd_mul_left_of_gcd_one (c := (n₂ : ℤ))
      (by rw [heq]; exact dvd_mul_right _ _) (by exact_mod_cast hcop₁₂.gcd_eq_one)
  obtain ⟨μ, hμ⟩ := hdvd
  have hμ₁ : μ * (n₁ : ℤ) = (q : ℤ) * r * k + 2 := by simpa [mul_comm] using hμ.symm
  have hμ₂ : μ * (n₂ : ℤ) = 2 - (q : ℤ) * j * s := by
    have hn₁0 : (n₁ : ℤ) ≠ 0 := by exact_mod_cast hn₁.ne'
    apply mul_left_cancel₀ hn₁0
    linear_combination heq + (n₂ : ℤ) * hμ₁
  have hmod₁ : μ * (n₁ : ℤ) ≡ 2 [ZMOD (q : ℤ) * r] := by
    rw [Int.modEq_iff_dvd, hμ₁]
    exact ⟨-k, by ring⟩
  have hmod₂ : μ * (n₂ : ℤ) ≡ 2 [ZMOD (q : ℤ) * s] := by
    rw [Int.modEq_iff_dvd, hμ₂]
    exact ⟨j, by ring⟩
  refine ⟨μ, fun m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hm₁, hm₂⟩
    have hc₁ := intModEq_mul_cancel hcop₁ (by simpa only [Nat.cast_mul] using hm₁.trans hmod₁.symm)
    have hc₂ := intModEq_mul_cancel hcop₂ (by simpa only [Nat.cast_mul] using hm₂.trans hmod₂.symm)
    exact intModEq_common_factor hq hcoprs (by simpa only [Nat.cast_mul] using hc₁)
      (by simpa only [Nat.cast_mul] using hc₂)
  · intro h
    exact ⟨((h.of_dvd (dvd_mul_right _ _)).mul_right (n₁ : ℤ)).trans hmod₁,
      ((h.of_dvd (show (q : ℤ) * s ∣ (q : ℤ) * r * s by
        exact ⟨r, by ring⟩)).mul_right (n₂ : ℤ)).trans hmod₂⟩
  · have hc : (μ : ℝ) * (n₁ : ℝ) = (q : ℝ) * r * (k : ℝ) + 2 := by exact_mod_cast hμ₁
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    have hn' : (n₁ : ℝ) ≠ 0 := by exact_mod_cast hn₁.ne'
    have hk' : (k : ℝ) = 2 * (f : ℝ) * v := by exact_mod_cast (show k = 2 * f * v by rfl)
    rw [← hk']
    field_simp [hq', hr', hs', hn']
    linear_combination hc

end TwinSwitch.RChenDisp

end PartDispCRT

section PartDispPoisson

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

open SwitchSqrt

noncomputable section

 
lemma finite_poisson_bump (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (d N H : ℕ) (μ : ℤ) (M₀ M : ℝ), 1 ≤ d → 0 ≤ M₀ → 0 < M → M₀ + 3*M ≤ N →
      ‖(∑ m ∈ (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]),
        bumpC (((m : ℝ) - M₀)/M)) -
        ((M / d : ℝ) : ℂ) * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          bumpHat ((h : ℝ)*M/d) * eC ((h : ℝ)*((μ : ℝ)-M₀)/d)‖ ≤
        C * ((d : ℝ)/M) * ((d : ℝ)/(((H+1 : ℕ) : ℝ)*M)) ^ P := by
  obtain ⟨C, hC, hP⟩ := WeakChen17693.rChen_poisson_ap_bump_trunc_any P
  refine ⟨C, hC, ?_⟩
  intro d N H μ M₀ M hd hM₀ hM hN
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  let a : ℕ := (μ % (d : ℤ)).toNat
  have haz : (a : ℤ) = μ % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hdz.ne')
  have ha : a < d := by
    have hh := Int.emod_lt_of_pos μ hdz
    rw [← haz] at hh
    exact_mod_cast hh
  have hμa : (a : ℤ) ≡ μ [ZMOD (d : ℤ)] := by
    change (a : ℤ) % (d : ℤ) = μ % (d : ℤ)
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha), haz]
  have hfilt : (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]) =
      (Icc 1 N).filter (fun m : ℕ => m % d = a) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, h⟩
      have hh : m % d = a % d := Int.natCast_modEq_iff.mp (h.trans hμa.symm)
      exact ⟨hm, hh.trans (Nat.mod_eq_of_lt ha)⟩
    · rintro ⟨hm, h⟩
      exact ⟨hm, ((Int.natCast_modEq_iff).mpr (h.trans (Nat.mod_eq_of_lt ha).symm)).trans hμa⟩
  rw [hfilt, finset_ap_bump_eq_tsum d a N hd ha M₀ M hM₀ hM hN]
  have hphase (h : ℤ) : eC ((h : ℝ)*((μ : ℝ)-M₀)/d) = eC ((h : ℝ)*((a : ℝ)-M₀)/d) := by
    obtain ⟨j, hj⟩ := hμa.dvd
    have hjr : (μ : ℝ) - (a : ℝ) = (d : ℝ) * (j : ℝ) := by exact_mod_cast hj
    have hh : (h : ℝ)*((μ : ℝ)-M₀)/d = (h : ℝ)*((a : ℝ)-M₀)/d + ((h*j : ℤ) : ℝ) := by
      push_cast
      field_simp [hdr.ne']
      linear_combination (h : ℝ) * hjr
    rw [hh, eC_add, eC_int, mul_one]
  simp_rw [hphase]
  exact hP d hd (a : ℤ) M₀ M hM H

 
lemma joint_poisson_bump (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q r s n₁ n₂ N H : ℕ) (M₀ M : ℝ),
      0 < q → 0 < r → 0 < s → 0 < n₁ → 0 < n₂ →
      Nat.Coprime n₁ n₂ → Nat.Coprime r s → Nat.Coprime n₁ (q*r) → Nat.Coprime n₂ (q*s) →
      n₁ ≡ n₂ [MOD q] → 0 ≤ M₀ → 0 < M → M₀ + 3*M ≤ N →
      let d := q*r*s
      let f : ℤ := ((n₁ : ℤ) - n₂)/(q : ℤ)
      let v := WeakChen17693.rChen_zmodInvNat (n₁*s) (n₂*r)
      ‖(∑ m ∈ (Icc 1 N).filter (fun m : ℕ =>
          (m*n₁) ≡ 2 [MOD q*r] ∧ (m*n₂) ≡ 2 [MOD q*s]), bumpC (((m : ℝ)-M₀)/M)) -
        ((M/d : ℝ) : ℂ) * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          bumpHat ((h : ℝ)*M/d) * eC (-(h : ℝ)*M₀/d) *
            eC (2*(h : ℝ)/((d : ℝ)*n₁)) * eC (2*(h : ℝ)*f*v/((n₁ : ℝ)*s))‖ ≤
        C * ((d : ℝ)/M) * ((d : ℝ)/(((H+1 : ℕ) : ℝ)*M)) ^ P := by
  obtain ⟨C,hC,hP⟩ := finite_poisson_bump P
  refine ⟨C,hC,?_⟩
  intro q r s n₁ n₂ N H M₀ M hq hr hs hn₁ hn₂ hnrs hrs hn₁r hn₂s hnmod hM₀ hM hN d f v
  obtain ⟨μ,hμ,harg⟩ := jointResidue hq hr hs hn₁ hn₂ hnrs hrs hn₁r hn₂s hnmod
  have hfilt : (Icc 1 N).filter (fun m : ℕ => (m*n₁) ≡ 2 [MOD q*r] ∧ (m*n₂) ≡ 2 [MOD q*s]) =
      (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]) := by
    ext m
    have hh := hμ (m : ℤ)
    have hh' : ((m*n₁ : ℕ) : ℤ) ≡ ((2 : ℕ) : ℤ) [ZMOD ((q*r : ℕ) : ℤ)] ∧
        ((m*n₂ : ℕ) : ℤ) ≡ ((2 : ℕ) : ℤ) [ZMOD ((q*s : ℕ) : ℤ)] ↔
        (m : ℤ) ≡ μ [ZMOD (d : ℤ)] := by
      simpa only [d, Nat.cast_mul, Nat.cast_ofNat] using hh
    simpa only [Finset.mem_filter, Int.natCast_modEq_iff] using
      (and_congr_right (a := m ∈ Icc 1 N) fun _ => hh')
  rw [hfilt]
  have harg' : (μ : ℝ) / (d : ℝ) = 2*(f : ℝ)*v/((n₁ : ℝ)*s) + 2/((d : ℝ)*n₁) := by
    simpa only [d, Nat.cast_mul] using harg
  have hph (h : ℤ) : eC ((h : ℝ)*((μ : ℝ)-M₀)/d) =
      eC (-(h : ℝ)*M₀/d) * eC (2*(h : ℝ)/((d : ℝ)*n₁)) *
        eC (2*(h : ℝ)*f*v/((n₁ : ℝ)*s)) := by
    rw [← eC_add, ← eC_add]
    congr 1
    calc _ = (h : ℝ) * ((μ : ℝ)/d) - (h : ℝ)*M₀/d := by ring
      _ = _ := by rw [harg']; ring
  have htemp := hP d N H μ M₀ M (Nat.mul_pos (Nat.mul_pos hq hr) hs) hM₀ hM hN
  simpa only [hph, mul_assoc] using htemp

end
end TwinSwitch.RChenDisp

end PartDispPoisson

end ReboundDispPoisson

section ReboundDispSmoothPeriodic

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispSmoothPeriodic
section PartDispSmoothMean

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

open SwitchSqrt

noncomputable section

lemma card_shifted_progression_le_three (S : Finset ℕ) (a d : ℕ) (μ : ℤ) (hd : 0 < d)
    (hS : ∀ m ∈ S, a ≤ m ∧ m - a < 3 * d ∧ (m : ℤ) ≡ μ [ZMOD (d : ℤ)]) :
    S.card ≤ 3 := by
  have h := card_le_card_of_injOn (s := S) (t := range 3) (fun m => (m - a) / d) ?_ ?_
  · simpa using h
  · intro m hm
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (hS m hm).2.1)
  · intro m hm n hn hq
    obtain ⟨ham, _, hmμ⟩ := hS m hm
    obtain ⟨han, _, hnμ⟩ := hS n hn
    have hmod : m ≡ n [MOD d] := Int.natCast_modEq_iff.mp (hmμ.trans hnμ.symm)
    have hsub := Nat.ModEq.sub ham han hmod (Nat.ModEq.refl a)
    have hrem : (m - a) % d = (n - a) % d := hsub
    have hdiv₁ := Nat.div_add_mod (m - a) d
    have hdiv₂ := Nat.div_add_mod (n - a) d
    change (m - a) / d = (n - a) / d at hq
    rw [hq, hrem, hdiv₂] at hdiv₁
    omega

 
theorem finite_bump_progression_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d N M : ℕ) (μ : ℤ) (M₀ : ℝ), 1 ≤ d → 1 ≤ M → 0 ≤ M₀ →
        M₀ + 3 * (M : ℝ) ≤ N →
        ‖(∑ m ∈ (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]),
            bumpC (((m : ℝ) - M₀) / M)) -
          ((M / (d : ℝ) : ℝ) : ℂ) * bumpHat 0‖ ≤ C := by
  obtain ⟨C, hC, hPoisson⟩ := finite_poisson_bump 0
  refine ⟨max C 5, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro d N M μ M₀ hd hM hM₀ hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hsmall : d ≤ M
  · have hh := hPoisson d N 0 μ M₀ (M : ℝ) hd hM₀ hMR hN
    norm_num [eC_zero] at hh
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    refine hh.trans ?_
    calc
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hMR).mpr (by exact_mod_cast hsmall)) hC.le
      _ ≤ _ := by simpa only [mul_one] using le_max_left C (5 : ℝ)
  · let a : ℕ := ⌈M₀⌉₊
    let R := (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)])
    let S := R.filter (fun m : ℕ => bumpC (((m : ℝ) - M₀) / M) ≠ 0)
    have hS : ∀ m ∈ S, a ≤ m ∧ m - a < 3 * d ∧ (m : ℤ) ≡ μ [ZMOD (d : ℤ)] := by
      intro m hm
      obtain ⟨hmR, hmnon⟩ := mem_filter.mp hm
      have hleft : 1 / 2 < ((m : ℝ) - M₀) / M := by
        by_contra! h
        exact hmnon (by simp [bumpC, bumpFun_eq_zero_of_le h])
      have hright : ((m : ℝ) - M₀) / M < 5 / 2 := by
        by_contra! h
        exact hmnon (by simp [bumpC, bumpFun_eq_zero_of_ge h])
      have ham : a ≤ m := by
        exact Nat.ceil_le.mpr (by have := (lt_div_iff₀ hMR).mp hleft; linarith)
      have hma : (m : ℝ) - a < 3 * (d : ℝ) := by
        have hdM : (M : ℝ) < d := by exact_mod_cast (lt_of_not_ge hsmall)
        have haR : M₀ ≤ (a : ℝ) := Nat.le_ceil _
        have := (div_lt_iff₀ hMR).mp hright
        linarith
      refine ⟨ham, ?_, (mem_filter.mp hmR).2⟩
      exact_mod_cast (by rw [Nat.cast_sub ham, Nat.cast_mul, Nat.cast_ofNat]; exact hma :
        ((m - a : ℕ) : ℝ) < ((3 * d : ℕ) : ℝ))
    have hcard : S.card ≤ 3 := card_shifted_progression_le_three S a d μ hd hS
    have hsum : (∑ m ∈ R, bumpC (((m : ℝ) - M₀) / M)) =
        ∑ m ∈ S, bumpC (((m : ℝ) - M₀) / M) := by
      rw [show S = R.filter _ from rfl, sum_filter (s := R)]
      apply sum_congr rfl
      intro m _
      split_ifs with h
      · rfl
      · exact not_not.mp h
    have hsumNorm : ‖∑ m ∈ R, bumpC (((m : ℝ) - M₀) / M)‖ ≤ 3 := by
      rw [hsum]
      calc
        _ ≤ ∑ m ∈ S, ‖bumpC (((m : ℝ) - M₀) / M)‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ S, (1 : ℝ) := by
          apply sum_le_sum
          intro m _
          rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
          exact bumpFun_le_one _
        _ ≤ 3 := by simp only [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
    have hmainNorm : ‖((M / (d : ℝ) : ℝ) : ℂ) * bumpHat 0‖ ≤ 2 := by
      obtain ⟨c, hc₁, hc₂, hc⟩ := bumpHat_zero_real
      have hratio : (M : ℝ) / d ≤ 1 := (div_le_one hdR).mpr (by
        exact_mod_cast (lt_of_not_ge hsmall).le)
      rw [norm_mul, hc, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith : 0 ≤ c)]
      exact (mul_le_mul hratio hc₂ (by linarith) zero_le_one).trans_eq (one_mul _)
    exact (norm_sub_le _ _).trans ((add_le_add hsumNorm hmainNorm).trans ((show (3 : ℝ) + 2 ≤ 5 by norm_num).trans (le_max_right C 5)))

theorem finite_bump_unshifted_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d M : ℕ) (μ : ℤ), 1 ≤ d → 1 ≤ M →
        ‖(∑ m ∈ (Icc 1 (3 * M)).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]),
            bumpC ((m : ℝ) / M)) - ((M / (d : ℝ) : ℝ) : ℂ) * bumpHat 0‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := finite_bump_progression_mean
  refine ⟨C, hC, ?_⟩
  intro d M μ hd hM
  have hb := h d (3 * M) M μ 0 hd hM le_rfl (by push_cast; ring_nf; exact le_rfl)
  simpa only [sub_zero] using hb

end

end TwinSwitch.RChenDisp

end PartDispSmoothMean

section PartDispSmoothPeriodic

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

open SwitchSqrt

noncomputable section

lemma sum_multiples_periodic (S : Finset ℕ) (B A : ℕ → ℂ) (e f : ℕ)
    (he : 0 < e) (hf : 0 < f) :
    (∑ m ∈ S.filter (fun m => e ∣ m), B m * A (m % f)) =
      ∑ a ∈ range f, A ((e * a) % f) *
        ∑ m ∈ S.filter (fun m => m ≡ e * a [MOD e * f]), B m := by
  let T := S.filter (fun m => e ∣ m)
  let q (m : ℕ) := m / e % f
  have hm : ∀ m ∈ T, q m ∈ range f := by
    intro m _
    exact mem_range.mpr (Nat.mod_lt _ hf)
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro a ha
  have haf := mem_range.mp ha
  have hset : T.filter (fun m => q m = a) =
      S.filter (fun m => m ≡ e * a [MOD e * f]) := by
    ext m
    simp only [T, mem_filter]
    constructor
    · rintro ⟨⟨hmS, ⟨k, rfl⟩⟩, hquot⟩
      have hq' : k % f = a := by simpa [q, Nat.mul_div_cancel_left _ he] using hquot
      have hmod : k ≡ a [MOD f] := hq'.trans (Nat.mod_eq_of_lt haf).symm
      exact ⟨hmS, hmod.mul_left' e⟩
    · rintro ⟨hmS, hm⟩
      have hed : e ∣ m := (hm.dvd_iff (dvd_mul_right e f)).mpr (dvd_mul_right e a)
      obtain ⟨k, rfl⟩ := hed
      refine ⟨⟨hmS, dvd_mul_right e k⟩, ?_⟩
      have hm' := Nat.ModEq.mul_left_cancel' he.ne' hm
      change k % f = a % f at hm'
      have hq' : k % f = a := Eq.trans hm' (Nat.mod_eq_of_lt haf)
      simpa [q, Nat.mul_div_cancel_left _ he] using hq'
  rw [hset, mul_sum]
  apply sum_congr rfl
  intro m hm
  have hmod := (mem_filter.mp hm).2.of_dvd (dvd_mul_left f e)
  change m % f = (e * a) % f at hmod
  rw [hmod, mul_comm]

lemma sum_coprime_mobius (S : Finset ℕ) (w : ℕ) (hw : 1 ≤ w) (B : ℕ → ℂ) :
    (∑ m ∈ S.filter (fun m => Nat.Coprime m w), B m) =
      ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ m ∈ S.filter (fun m => e ∣ m), B m := by
  calc
    _ = ∑ m ∈ S, B m *
        ∑ e ∈ w.divisors, if e ∣ m then (ArithmeticFunction.moebius e : ℂ) else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      rw [WeakChen17693.rChen_sum_moebius_divisors_gcd_eq hw]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      split_ifs <;> ring

lemma card_range_modEq_of_dvd {N d : ℕ} (hd : 0 < d) (h : d ∣ N) (a : ℕ) :
    ((range N).filter (fun m => m ≡ a [MOD d])).card = N / d := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd a,
    Nat.mod_eq_zero_of_dvd h]
  simp

 
def coprimePeriodicMean (w f : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
    (((e * f : ℕ) : ℂ)⁻¹ * ∑ a ∈ range f, A ((e * a) % f))

 
theorem norm_bump_coprime_periodic_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w f N M : ℕ) (M₀ K : ℝ) (A : ℕ → ℂ),
        1 ≤ w → 1 ≤ f → 1 ≤ M → 0 ≤ M₀ → M₀ + 3 * (M : ℝ) ≤ N →
        0 ≤ K → (∀ a < f, ‖A a‖ ≤ K) →
        ‖(∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w),
          bumpC (((m : ℝ) - M₀) / M) * A (m % f)) -
          (M : ℂ) * bumpHat 0 * coprimePeriodicMean w f A‖ ≤
          C * K * (f : ℝ) * w.divisors.card := by
  obtain ⟨C, hC, hmean⟩ := finite_bump_progression_mean
  refine ⟨C, hC, ?_⟩
  intro w f N M M₀ K A hw hf hM hM₀ hN hK hA
  let B (m : ℕ) := bumpC (((m : ℝ) - M₀) / M)
  let P (e a : ℕ) :=
    ∑ m ∈ (Icc 1 N).filter (fun m => m ≡ e * a [MOD e * f]), B m
  let G (e : ℕ) := ((M / ((e * f : ℕ) : ℝ) : ℝ) : ℂ) * bumpHat 0
  have hsplit : (∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w), B m * A (m % f)) =
      ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ m ∈ (Icc 1 N).filter (fun m => e ∣ m), B m * A (m % f) := by
    exact sum_coprime_mobius _ _ hw _
  have hcoeff (e : ℕ) (he : e ∈ w.divisors) : 0 < e :=
    Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hw
  have hRewrite : (∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w), B m * A (m % f)) -
        (M : ℂ) * bumpHat 0 * coprimePeriodicMean w f A =
      ∑ e ∈ w.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ a ∈ range f, A ((e * a) % f) * (P e a - G e) := by
    rw [hsplit, coprimePeriodicMean, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    rw [sum_multiples_periodic _ B A e f (hcoeff e he) hf]
    have hmain : (M : ℂ) * bumpHat 0 *
        ((ArithmeticFunction.moebius e : ℂ) * (((e * f : ℕ) : ℂ)⁻¹ *
          ∑ a ∈ range f, A ((e * a) % f))) =
        (ArithmeticFunction.moebius e : ℂ) * ∑ a ∈ range f, A ((e * a) % f) * G e := by
      rw [← sum_mul]
      unfold G
      push_cast
      ring
    rw [hmain, ← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro a _
    unfold P
    ring
  change ‖(∑ m ∈ (Icc 1 N).filter (fun m => Nat.Coprime m w), B m * A (m % f)) -
    (M : ℂ) * bumpHat 0 * coprimePeriodicMean w f A‖ ≤ _
  rw [hRewrite]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ w.divisors, (f : ℝ) * (K * C) := by
      apply sum_le_sum
      intro e he
      have hμ : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
        have h := ArithmeticFunction.abs_moebius_le_one (n := e)
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast h
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖∑ a ∈ range f, A ((e * a) % f) * (P e a - G e)‖ :=
          mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
        _ ≤ 1 * ∑ a ∈ range f, K * C := by
          apply mul_le_mul_of_nonneg_left _ zero_le_one
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
          rw [norm_mul]
          have hPoiss := hmean (e * f) N M ((e * a : ℕ) : ℤ) M₀ (Nat.mul_pos (hcoeff e he) hf) hM hM₀ hN
          have hP : ‖P e a - G e‖ ≤ C := by
            simpa only [P, G, Int.natCast_modEq_iff] using hPoiss
          exact mul_le_mul (hA _ (Nat.mod_lt _ hf)) hP (norm_nonneg _) hK
        _ = _ := by simp
    _ = _ := by simp; ring

 
theorem coprimePeriodicMean_eq_units (w f : ℕ) (hw : 0 < w) (hf : 0 < f)
    (hfw : f ∣ w) (A : ℕ → ℂ) :
    coprimePeriodicMean w f A =
      (w : ℂ)⁻¹ * ∑ a ∈ (range w).filter (fun a => Nat.Coprime a w), A (a % f) := by
  let N := w * f
  let S := (range N).filter (fun m => Nat.Coprime m w)
  have hsum : (∑ m ∈ S, A (m % f)) = (N : ℂ) * coprimePeriodicMean w f A := by
    rw [show S = _ from rfl, sum_coprime_mobius _ _ hw, coprimePeriodicMean, mul_sum]
    apply sum_congr rfl
    intro e he
    have hew := Nat.dvd_of_mem_divisors he
    have he0 := Nat.pos_of_dvd_of_pos hew hw
    have hef : e * f ∣ N := Nat.mul_dvd_mul_right hew f
    have h := sum_multiples_periodic (range N) (fun _ => (1 : ℂ)) A e f he0 hf
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
    rw [h]
    simp_rw [card_range_modEq_of_dvd (Nat.mul_pos he0 hf) hef]
    rw [← sum_mul]
    rw [Nat.cast_div_charZero hef]
    ring
  let A' (a : ℕ) := if Nat.Coprime a w then A (a % f) else 0
  have hsum' : (∑ m ∈ S, A (m % f)) =
      (f : ℂ) * ∑ a ∈ (range w).filter (fun a => Nat.Coprime a w), A (a % f) := by
    have hLift : (∑ m ∈ S, A (m % f)) = ∑ m ∈ range N, A' (m % w) := by
      unfold S A'
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      simp only [ZMod.coprime_mod_iff_coprime, Nat.mod_mod_of_dvd m hfw]
    rw [hLift]
    have hz := sum_multiples_periodic (range N) (fun _ => (1 : ℂ)) A' 1 w (by decide) hw
    simp only [Nat.one_dvd, filter_true, one_mul, sum_const, nsmul_eq_mul, mul_one] at hz
    rw [hz]
    have hc (a : ℕ) : ((range N).filter (fun m => m ≡ a [MOD w])).card = f := by
      rw [card_range_modEq_of_dvd hw (dvd_mul_right w f : w ∣ N)]
      exact Nat.mul_div_cancel_left f hw
    simp_rw [hc]
    rw [← sum_mul, mul_comm]
    congr 1
    rw [sum_filter]
    apply sum_congr rfl
    intro a ha
    rw [Nat.mod_eq_of_lt (mem_range.mp ha)]
  have hfC : (f : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have heq := hsum.symm.trans hsum'
  unfold N at heq
  push_cast at heq
  apply (mul_left_cancel₀ hfC)
  calc
    _ = (w : ℂ)⁻¹ * (((w : ℂ) * f) * coprimePeriodicMean w f A) := by field_simp [hwC]
    _ = _ := by rw [heq]; ring

end

end TwinSwitch.RChenDisp

end PartDispSmoothPeriodic

end ReboundDispSmoothPeriodic

section ReboundSpectral

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.Spectral
section PartSpectralCore

open Finset
open scoped Classical
open Erdos287 Erdos287.DICutoff

namespace TwinSwitch.RChenETwo
noncomputable section

def spectralWeight (N : ℝ) (n : ℕ) : ℝ := phi order ((n : ℝ) / N)

theorem spectralWeight_bounds (N : ℝ) (n : ℕ) :
    0 ≤ spectralWeight N n ∧ spectralWeight N n ≤ 1 := phi_bounds _ _

theorem spectralWeight_full {N : ℝ} (hN : 0 < N) (n : ℕ)
    (hn : N ≤ n) (hn' : (n : ℝ) ≤ 2 * N) : spectralWeight N n = 1 := by
  apply phi_eq_one
  exact ⟨(le_div_iff₀ hN).mpr (by linarith), (div_le_iff₀ hN).mpr (by linarith)⟩

theorem integralReciprocal {q : ℕ} [NeZero q] (a : ℕ) (w : ℤ) :
    Kloosterman.reciprocalPhase q w (a : ZMod q) =
      if a.Coprime q then phaseInv a q w else 0 := by
  unfold Kloosterman.reciprocalPhase
  simp only [ZMod.isUnit_iff_coprime]
  split
  · unfold phaseInv WeakChen17693.rChen_zmodInvNat SwitchSqrt.eC
    rw [dif_neg (NeZero.ne q), ← DIPoisson.fourier_residue, fourier_coe_apply]
    push_cast
    congr 1
    ring
  · rfl

theorem spectralWeight_tsum {N : ℝ} (hN : 0 < N) (F : ℤ → ℂ) :
    (∑' n : ℤ, F n * schwartzPhi order ((n : ℝ) / N)) =
      ∑ k ∈ Icc 1 ⌈5 * N⌉₊, F k * spectralWeight N k := by
  let S := Icc 1 ⌈5 * N⌉₊
  rw [tsum_eq_sum (s := S.image Int.ofNat)]
  · rw [Finset.sum_image (by exact Int.ofNat_injective.injOn)]
    apply sum_congr rfl
    intro k hk
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, schwartzPhi_apply, spectralWeight]
  · intro n hn
    rw [schwartzPhi_apply]
    have hz : phi order ((n : ℝ) / N) = 0 := by
      by_cases h : n ≤ 0
      · apply phi_eq_zero_left
        exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hN.le).trans (by norm_num)
      · apply phi_eq_zero_right
        apply (le_div_iff₀ hN).mpr
        have hnk : ⌈5 * N⌉₊ < n.toNat := by
          by_contra! hk
          exact hn (mem_image.mpr ⟨n.toNat, mem_Icc.mpr ⟨by omega, hk⟩, Int.toNat_of_nonneg (by omega)⟩)
        have hn' : (⌈5 * N⌉₊ : ℤ) ≤ n := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hn')
    rw [hz, Complex.ofReal_zero, mul_zero]

theorem sumPNats {E : Type*} [AddCommMonoid E] (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n) (F : ℕ+ → E) (G : ℕ → E)
    (hFG : ∀ n : ℕ+, F n = G n) :
    (∑ n ∈ s.subtype (0 < ·), F n) = ∑ n ∈ s, G n := by
  refine sum_bij (fun n _ => n.val) ?_ ?_ ?_ ?_
  · intro n hn
    exact (mem_subtype.mp hn)
  · intro n hn m hm eq
    exact Subtype.ext eq
  · intro n hn
    exact ⟨⟨n, h n hn⟩, mem_subtype.mpr hn, rfl⟩
  · intro n _
    exact hFG n

end
end TwinSwitch.RChenETwo

end PartSpectralCore

section PartSpectralKernel

open Finset
open scoped Classical
open Erdos287 Erdos287.DICutoff Erdos287.PairPrimeMoment

namespace TwinSwitch.RChenETwo
noncomputable section

lemma integralReciprocal_cell (c v : ℕ+) (u : ℕ) (w : ℤ) (k : ℕ) :
    typeISecondNativeKernel c v u w k =
      if (k*u).Coprime (c.val*v.val) then phaseInv (k*u) (c.val*v.val) w else 0 := by
  have eq : c.val * v.val = DIPoisson.cellModulus v c := Nat.mul_comm _ _
  rw [eq]
  unfold typeISecondNativeKernel
  rw [← integralReciprocal, Nat.cast_mul, Int.cast_natCast, mul_comm]

theorem spectral_cell {N : ℝ} (hN : 0 < N) (u v : ℕ+) (w : ℤ) :
    (∑ c ∈ typeISecondCompactPNats N, schwartzPhi order ((c : ℝ) / N) *
      ∑' k : ℤ, typeISecondNativeKernel c v u w k * schwartzPhi order ((k : ℝ) / N)) =
    DIKernel (spectralWeight N) N u v w := by
  unfold DIKernel typeISecondCompactPNats
  refine sumPNats _ (fun n hn => (mem_Icc.mp hn).1) _ _ ?_
  intro c
  rw [spectralWeight_tsum hN, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [integralReciprocal_cell, schwartzPhi_apply]
  change ((spectralWeight N c : ℂ) * _) = _
  split <;> ring

theorem sumDiWindow {E : Type*} [AddCommMonoid E] (U : ℝ) (F : ℕ+ → E) (G : ℕ → E)
    (hFG : ∀ n : ℕ+, F n = G n) :
    (∑ n ∈ typeISecondWindowPNats U, F n) = ∑ n ∈ diWindow U, G n :=
  sumPNats (DIMellin.frequencyWindow U) (fun _ hn => DIMellin.frequencyWindow_pos hn) F G hFG

theorem spectral_block {N : ℝ} (hN : 0 < N) (U V W : ℝ) (negative : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) :
    sharedShortPhysicalBlock (schwartzPhi order) (schwartzPhi order) N N
      (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negative W)
      (typeISecondCompactPNats N) (fun u v w => B u v w) =
    ∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
      B u v (diSign negative k) * DIKernel (spectralWeight N) N u v (diSign negative k) := by
  unfold sharedShortPhysicalBlock
  refine sumDiWindow U _ _ fun u => ?_
  refine sumDiWindow V _ _ fun v => ?_
  rw [sharedShortSignedWindow_sum]
  apply sum_congr rfl
  intro k _
  rw [spectral_cell hN]
  rfl

theorem spectral_mass (U V W : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negative W) (fun u v w => B u v w) =
    ∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W, ‖B u v (diSign negative k)‖ ^ 2 := by
  unfold DITail.coefficientMass
  refine sumDiWindow U _ _ fun u => ?_
  refine sumDiWindow V _ _ fun v => ?_
  exact sharedShortSignedWindow_sum negative W (fun w => ‖B u v w‖ ^ 2)

end
end TwinSwitch.RChenETwo

end PartSpectralKernel

section PartSpectralScale

open Finset Filter
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
namespace TwinSwitch.RChenETwo
noncomputable section

theorem scaled_power_eventually (K a : ℝ) (ha : spectralLoss < a) :
    ∀ᶠ x : ℝ in atTop, K * x ^ spectralLoss ≤ x ^ a := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr ha)).eventually (eventually_ge_atTop K)] with x hx h
  calc
    _ ≤ x ^ (a - spectralLoss) * x ^ spectralLoss :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

theorem scale_upper {x N U V W P : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) (hU : 1 ≤ U)
    (hV : 1 ≤ V) (hW : 1 ≤ W) (hP : 1 ≤ P) (hNx : N ≤ x) (hUx : U ≤ x) (hVx : V ≤ x) :
    sourceWindowY U V N P W ≤ x ^ 3 := by
  have hs : Real.sqrt U ≤ x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, hUx.trans (by nlinarith)⟩
  have hd : 1 ≤ 2 * Real.pi * Real.sqrt (P * W) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
      (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hP hW))
  unfold sourceWindowY
  refine (div_le_self (by positivity) hd).trans ?_
  rw [pow_succ, sq]
  gcongr

theorem scale_lower {N U V W P L : ℝ} (hL : 1 ≤ L)
    (hN : 3200 * Real.exp 6 * L ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W) (hP : 1 ≤ P)
    (hW' : W ≤ U * V) (hP' : P ≤ 15 * L * V) :
    100 * Real.exp 6 ≤ sourceWindowY U V N P W := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hs : Real.sqrt (P * W) ≤ 4 * L * V * Real.sqrt U := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h15 : 15 * L ≤ 16 * L ^ 2 := by nlinarith
    calc
      P * W ≤ (15 * L * V) * (U * V) := by gcongr
      _ ≤ (16 * L ^ 2 * V) * (U * V) := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt hU0]; ring
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt (P * W))).mpr
  calc
    _ ≤ 100 * Real.exp 6 * (2 * 4 * (4 * L * V * Real.sqrt U)) := by
      gcongr
      exact Real.pi_lt_four.le
    _ = V * (3200 * Real.exp 6 * L) * Real.sqrt U := by ring
    _ ≤ V * N * Real.sqrt U := by gcongr

theorem window_bound {x N V : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) (hV : 1 ≤ V)
    (j : ℕ) (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V N N) + 1)) :
    secondHWindowScale j ≤ 15 * x ^ spectralLoss * V := by
  let Y := completionHeight spectralLoss x V N N
  have hY : 1 ≤ Y :=
    (by norm_num : (1:ℝ) ≤ 2).trans (completionHeight_ge_two hx (by norm_num [spectralLoss]))
  have hj' : j ≤ secondHRoundIndex Y := Nat.le_of_lt_succ (mem_range.mp hj)
  have hend : secondHWindowEnd j ≤ secondHRoundHeight Y :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hj')) 1
  have h : (secondHWindowEnd j : ℝ) ≤ 3 * Y :=
    (Nat.cast_le.mpr hend).trans (secondHRoundHeight_bounds hY).2
  have he : Y = 10 * x ^ spectralLoss * V := by
    dsimp [Y, completionHeight]
    rw [mul_div_cancel_right₀ V (by positivity : N ≠ 0), max_eq_right hV]
  rw [he] at h
  unfold secondHWindowScale
  linarith only [h]

theorem scale_inputs {x N U V W : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) (hV : 1 ≤ V)
    (hW : 1 ≤ W) (hW' : W ≤ U * V)
    (hNx : N ≤ x) (hUx : U ≤ x) (hVx : V ≤ x)
    (hN' : 3200 * Real.exp 6 * x ^ spectralLoss ≤ N) (hU' : 15 * x ^ spectralLoss ≤ U)
    (j : ℕ) (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V N N) + 1)) :
    secondHWindowScale j ≤ U * V ∧
    100 * Real.exp 6 ≤ sourceWindowY U V N (secondHWindowScale j) W ∧
    sourceWindowY U V N (secondHWindowScale j) W ≤ x ^ 3 := by
  have hL : 1 ≤ x ^ spectralLoss := Real.one_le_rpow hx (by norm_num [spectralLoss])
  have hU : 1 ≤ U := by linarith only [hL,hU']
  have hP := secondHWindowScale_one_le j
  have hP' := window_bound hx hN hV j hj
  exact ⟨hP'.trans (mul_le_mul_of_nonneg_right hU' (zero_le_one.trans hV)),
    scale_lower hL hN' hU hV hW hP hW' hP', scale_upper hx hN hU hV hW hP hNx hUx hVx⟩

end
end TwinSwitch.RChenETwo

end PartSpectralScale

section PartSpectral

open Finset Filter
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
namespace TwinSwitch.RChenETwo
noncomputable section

theorem spectralCost_eq (N U V W : ℝ) : correctedKSq U V W N N = diCost N U V W := by
  unfold correctedKSq diCost
  ring

theorem spectralInput : SpectralInput := by
  refine ⟨max 1 Threshold.spectralConstant, le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop ((ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ)),
    scaled_power_eventually (3200 * Real.exp 6) (3/10) (by norm_num [spectralLoss]),
    scaled_power_eventually 15 (16/1000) (by norm_num [spectralLoss])] with x hx4 hx0 hxN hxU
  have hx : 1 ≤ x := by linarith only [hx4]
  intro N hN hN' hNx
  have hN0 : 0 < N := zero_lt_one.trans hN
  refine ⟨spectralWeight N, spectralWeight_bounds N, spectralWeight_full hN0, ?_⟩
  intro U V W negative B hV hW hW' hU' hUx hVx
  have hU : 1 < U := by
    have ht := Real.one_le_rpow hx (by norm_num [spectralLoss] : 0 ≤ spectralLoss)
    linarith only [ht, hxU, hU']
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hx3 : x ≤ x ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 3)
  have hlev : 4 * (U * V) ≤ x ^ 3 := by
    rw [show x ^ 3 = x * (x * x) by ring]
    gcongr
  have hWx : W ≤ x ^ 3 :=
    hW'.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hlev)
  have hs := scale_inputs hx hN.le hV hW hW' hNx hUx hVx (hxN.trans hN') (hxU.trans hU')
  have hb := physical_classical_bound_M0 hx0 hU hV hW hW' hN.le (hNx.trans hx3)
    hN.le (hNx.trans hx3) (hUx.trans hx3) (hVx.trans hx3) hWx hlev negative B
    (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2.1) (fun j hj => (hs j hj).2.2)
  rw [spectral_block hN0, spectral_mass, spectralCost_eq] at hb
  refine hb.trans ?_
  have hcost : 0 ≤ diCost N U V W := by unfold diCost; positivity
  have hloss : 30 * IntervalMean.d + 10 * DITail.omega ≤ (1 / 10 ^ 12 : ℝ) := by
    norm_num [IntervalMean.d, DITail.omega]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hcost
  exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hx hloss)
    (by positivity) (zero_le_one.trans (le_max_left _ _))

end
end TwinSwitch.RChenETwo

end PartSpectral

end ReboundSpectral
