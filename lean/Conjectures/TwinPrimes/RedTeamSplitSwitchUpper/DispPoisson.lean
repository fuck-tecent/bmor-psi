import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorSmoothDiag

section PartDispCRT

open Nat

namespace TwinSwitch.Disp

lemma inverse_mul_modEq {d a : ℕ} (hd : 0 < d) (ha : Nat.Coprime a d) :
    a * WeakChen17693.zmodInvNat d a ≡ 1 [MOD d] := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one,
    WeakChen17693.zmodInvNat_eq, ZMod.natCast_zmod_val]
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

/-- A joint residue for the two progressions and its exact real phase, before reduction mod 1. -/
lemma jointResidue {q r s n₁ n₂ : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hn₁ : 0 < n₁) (_hn₂ : 0 < n₂)
    (hcop₁₂ : Nat.Coprime n₁ n₂) (hcoprs : Nat.Coprime r s)
    (hcop₁ : Nat.Coprime n₁ (q * r)) (hcop₂ : Nat.Coprime n₂ (q * s))
    (hnmod : n₁ ≡ n₂ [MOD q]) :
    let f : ℤ := ((n₁ : ℤ) - n₂) / (q : ℤ)
    let v := WeakChen17693.zmodInvNat (n₁ * s) (n₂ * r)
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

end TwinSwitch.Disp

end PartDispCRT

section PartDispPoisson

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

open SwitchSqrt

noncomputable section

/-- Finite Poisson summation with an arbitrary integral representative of the progression. -/
lemma finite_poisson_bump (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (d N H : ℕ) (μ : ℤ) (M₀ M : ℝ), 1 ≤ d → 0 ≤ M₀ → 0 < M → M₀ + 3*M ≤ N →
      ‖(∑ m ∈ (Icc 1 N).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (d : ℤ)]),
        bumpC (((m : ℝ) - M₀)/M)) -
        ((M / d : ℝ) : ℂ) * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          bumpHat ((h : ℝ)*M/d) * eC ((h : ℝ)*((μ : ℝ)-M₀)/d)‖ ≤
        C * ((d : ℝ)/M) * ((d : ℝ)/(((H+1 : ℕ) : ℝ)*M)) ^ P := by
  obtain ⟨C, hC, hP⟩ := WeakChen17693.poisson_ap_bump_trunc_any P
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

/-- A progression pair uses the same Poisson phase as the second dispersion frequency. -/
lemma joint_poisson_bump (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q r s n₁ n₂ N H : ℕ) (M₀ M : ℝ),
      0 < q → 0 < r → 0 < s → 0 < n₁ → 0 < n₂ →
      Nat.Coprime n₁ n₂ → Nat.Coprime r s → Nat.Coprime n₁ (q*r) → Nat.Coprime n₂ (q*s) →
      n₁ ≡ n₂ [MOD q] → 0 ≤ M₀ → 0 < M → M₀ + 3*M ≤ N →
      let d := q*r*s
      let f : ℤ := ((n₁ : ℤ) - n₂)/(q : ℤ)
      let v := WeakChen17693.zmodInvNat (n₁*s) (n₂*r)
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
end TwinSwitch.Disp

end PartDispPoisson
