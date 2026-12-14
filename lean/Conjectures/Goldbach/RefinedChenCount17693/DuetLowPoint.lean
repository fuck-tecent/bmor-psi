import Conjectures.Goldbach.RefinedChenCount17693.DuetLowGeometry
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowCharacters

/-!
SPDX-License-Identifier: Apache-2.0
Two prime variables can be estimated by the same character orthogonality
as in Goldbach-Proofs, PortWangSieveS1BaseCountLowerPremise/SieveCharacters.lean.
The first factor is the singleton {1}, leaving two GRH estimates.
-/
noncomputable section
namespace DuetBox
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open ChenBox (radius radius_pos cutoff level budget mods mem_mods divisor_envelope
  cutoff_le_level level_le polylog log_arg)

namespace Box
variable {k L r : ℕ} (B : Box k L)

def residue (r : ℕ) : ℝ :=
  ∑ q ∈ B.Q₂, ∑ s ∈ B.Q₃, if (q*s) % r = L % r then 1 else 0

theorem residue_complex :
    (B.residue r : ℂ) = boxClassMass (L:ZMod r) {1} B.Q₂ B.Q₃ := by
  simp only [residue, boxClassMass, Finset.sum_singleton, one_mul,
    Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, ZMod.natCast_eq_natCast_iff']
  refine sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
  simp only [eq_comm (a := (q*s) % r)]

theorem principal_complex (hc : L.Coprime r) :
    threeFactorTerm (L:ZMod r) {1} B.Q₂ B.Q₃ 1 =
      ∑ q ∈ B.Q₂, ∑ s ∈ B.Q₃, if (q*s).Coprime r then (1:ℂ) else 0 := by
  have ha := (ZMod.isUnit_iff_coprime L r).mpr hc
  have ha' : IsUnit (L:ZMod r)⁻¹ := by
    rw [← ha.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  rw [threeFactorTerm, MulChar.one_apply ha', one_mul]
  simp only [boxTwist, sum_singleton, Nat.cast_one, map_one, one_mul]
  rw [sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have he : (1 : DirichletCharacter ℂ r) ((q*s:ℕ):ZMod r) =
      if (q*s).Coprime r then (1:ℂ) else 0 := by
    split_ifs with h
    · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h)
    · exact MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime _ _).not.mpr h)
  simpa only [Nat.cast_mul, map_mul] using he

theorem err_complex (hc : L.Coprime r) :
    (B.err r : ℂ) = boxClassMass (L:ZMod r) {1} B.Q₂ B.Q₃ -
      threeFactorTerm (L:ZMod r) {1} B.Q₂ B.Q₃ 1 / (r.totient:ℂ) := by
  rw [← B.residue_complex, B.principal_complex hc]
  simp only [err, hbKernel, sum_sub_distrib, residue, Complex.ofReal_sub]
  congr 1
  simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_zero, Finset.sum_div]
  refine sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
  split <;> simp

end Box

def SmallPoint : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ L : ℕ, ∀ B : Box k L,
    ∀ r : ℕ, 0 < r → r ≤ 2^k → L.Coprime r →
      |B.err r| ≤ C * radius k ^ (1/2:ℝ) * (Real.log (radius k))^4

theorem low_saving (h : SmallPoint) (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, ∀ w : ℕ → ℝ,
      (∀ r, |w r| ≤ (r.divisors.card:ℝ)^J) →
      |weightedError (mods (cutoff k) L) w B.err| ≤ budget k A := by
  obtain ⟨C,hC,hp⟩ := h
  obtain ⟨D,hD,hw⟩ := divisor_envelope J (show (0:ℝ) < 1/1000000 by norm_num)
  filter_upwards [polylog (show (49999/100000:ℝ) + 1/1000000 + 1/2 < 1 by norm_num)
    (mul_pos hD hC) 4 A, eventually_gt_atTop 0] with k hs hk L B w hb
  let S := mods (cutoff k) L
  let H := radius k
  have hH : 0 < H := radius_pos k
  have ht := (cutoff_le_level k).trans (level_le k)
  have hcard : (S.card:ℝ) ≤ H ^ (49999/100000:ℝ) := by
    have h₀ : S ⊆ Ioc 0 (cutoff k) := fun _ hm => mem_Ioc.mpr (mem_mods.mp hm).1.1
    have hc := card_le_card h₀
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  let T := D * H ^ (1/1000000:ℝ) * (C * H ^ (1/2:ℝ) * (Real.log H)^4)
  have hT : 0 ≤ T := by unfold T; positivity
  have hh (r : ℕ) (hr : r ∈ S) : |w r * B.err r| ≤ T := by
    obtain ⟨⟨⟨hr₀,hr₁⟩,_⟩,hcop⟩ := mem_mods.mp hr
    rw [abs_mul]
    exact mul_le_mul ((hb r).trans (hw k r hr₀ (hr₁.trans ht)))
      (hp k hk L B r hr₀ (hr₁.trans ht) hcop) (abs_nonneg _) (by positivity)
  unfold weightedError
  calc
    _ ≤ ∑ r ∈ S, |w r * B.err r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ S, T := sum_le_sum hh
    _ = (S.card:ℝ) * T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ H ^ (49999/100000:ℝ) * T := mul_le_mul_of_nonneg_right hcard hT
    _ = D * C * H ^ ((49999/100000:ℝ) + 1/1000000 + 1/2) * Real.log H ^ 4 := by
      rw [Real.rpow_add hH, Real.rpow_add hH]
      unfold T
      ring
    _ ≤ _ := hs

theorem small_point (hgrh : DirichletGRH) : SmallPoint := by
  obtain ⟨C,hC,h⟩ := grh_prime_interval_nonprincipal hgrh
  refine ⟨C^2 * 3^4, by positivity, ?_⟩
  intro k hk L B r hr ht hc
  let _ : NeZero r := ⟨hr.ne'⟩
  let H := radius k
  have hH : 0 < H := radius_pos k
  let Y := Real.log (2*(r:ℝ)*H)
  let E (X : ℕ) := C * Real.sqrt X * Y^2
  have he (D X : ℕ) (hD : 2 ≤ D) (ho : D ≤ X) (hX : X ≤ 2^k)
      (χ : DirichletCharacter ℂ r) (hn : χ ≠ 1) :
      ‖boxTwist χ (primeInterval D X)‖ ≤ E X := by
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hr0 : 1 ≤ 2 * (r:ℝ) * X :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hr') hx
    have htop : 2*(r:ℝ)*X ≤ 2*(r:ℝ)*H :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hX) (by positivity)
    exact (h r χ hn D X hD ho).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg hr0) (Real.log_le_log (by linarith) htop) 2)
      (by positivity))
  have h₁ (χ : DirichletCharacter ℂ r) (_ : χ ≠ 1) : ‖boxTwist χ {1}‖ ≤ 1 := by
    simp [boxTwist]
  have hn (X : ℕ) : 0 ≤ E X := by unfold E; positivity
  have hu := norm_boxClassMass_sub_principal_le ((ZMod.isUnit_iff_coprime _ _).mpr hc)
    {1} B.Q₂ B.Q₃ zero_le_one (hn B.X₂) (hn B.X₃) h₁
    (he B.D₂ B.X₂ B.lo₂ B.ord₂ B.hi₂) (he B.D₃ B.X₃ B.lo₃ B.ord₃ B.hi₃)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, B.err_complex hc]
  refine hu.trans ?_
  have hg := log_arg hk hr ht
  calc
    _ = C^2 * (Real.sqrt B.X₂ * Real.sqrt B.X₃) * Y^4 := by unfold E; ring
    _ ≤ C^2 * H ^ (1/2:ℝ) * (3*Real.log H)^4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left B.sqrt_volume (by positivity))
        (pow_le_pow_left₀ hg.1 hg.2 4) (by positivity) (by positivity)
    _ = _ := by unfold H; ring

end DuetBox
end
