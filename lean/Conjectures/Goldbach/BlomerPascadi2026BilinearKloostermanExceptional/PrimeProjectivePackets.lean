import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.BlomerPascadiReduction
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.ProjectiveTrace

section

open scoped BigOperators ComplexConjugate

namespace BlomerPascadiResearch

noncomputable def packet {ι : Type*} {c : ℕ} [NeZero c]
    (s : Finset ι) (f : ι → ZMod c) (a : ι → ℂ) (x : ZMod c) : ℂ :=
  ∑ i ∈ s, a i * ZMod.stdAddChar (f i * x)

private theorem character_orthogonality {c : ℕ} [NeZero c] (u v : ZMod c) :
    (∑ x : ZMod c, ZMod.stdAddChar (u * x) * conj (ZMod.stdAddChar (v * x))) =
      if u = v then (c : ℂ) else 0 := by
  classical
  have ht (x : ZMod c) : ZMod.stdAddChar (u * x) * conj (ZMod.stdAddChar (v * x)) =
      ZMod.stdAddChar ((u - v) * x) := by
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  simp_rw [ht]
  by_cases he : u = v
  · simp [he, ZMod.card]
  · simpa only [ite_eq_right he, AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar c (sub_ne_zero.mpr he))

theorem packet_parseval {ι : Type*} {c : ℕ} [NeZero c] (s : Finset ι)
    (f : ι → ZMod c) (a : ι → ℂ) (hinj : Set.InjOn f (s : Set ι)) :
    (∑ x, ‖packet s f a x‖ ^ 2) = (c : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  let k (i j : ι) (x : ZMod c) :=
    ZMod.stdAddChar (f i * x) * conj (ZMod.stdAddChar (f j * x))
  let wt (i j : ι) := a i * conj (a j)
  have expand (x : ZMod c) : packet s f a x * conj (packet s f a x) =
      ∑ i ∈ s, ∑ j ∈ s, wt i j * k i j x := by
    simp only [packet, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp only [wt, k]; ring
  have rows (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, wt i j * (∑ x, k i j x)) = (c : ℂ) * (a i * conj (a i)) := by
    simp_rw [k, character_orthogonality]
    rw [Finset.sum_eq_single i]
    · simp [wt, mul_comm]
    · intro j hj hji
      have hne : f i ≠ f j := fun he => hji (hinj hi hj he).symm
      simp [hne]
    · intro hni
      exact (hni hi).elim
  have hcomplex : (∑ x, packet s f a x * conj (packet s f a x)) =
      (c : ℂ) * ∑ i ∈ s, a i * conj (a i) := by
    simp_rw [expand]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact rows i hi
  simp_rw [Complex.mul_conj'] at hcomplex
  exact_mod_cast hcomplex

theorem frozenKernel_as_characters {c : ℕ} [NeZero c] (m n : ℕ) :
    frozenKernel c m n = ∑ u : (ZMod c)ˣ,
      ZMod.stdAddChar ((m : ZMod c) * (u : ZMod c)) *
      ZMod.stdAddChar ((n : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
  classical
  unfold frozenKernel
  symm
  refine Finset.sum_bij (fun (u : (ZMod c)ˣ) _ => (u : ZMod c).val) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ he
    exact Units.ext (ZMod.val_injective c he)
  · intro x hx
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hx
    exact ⟨ZMod.unitOfCoprime x hcop, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)⟩
  · intro u _
    rw [← AddChar.map_add_eq_mul]
    have hcast : (m : ZMod c) * (u : ZMod c) + (n : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) =
        ((((m * (u : ZMod c).val + n * ((u⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℕ) : ℤ)) : ZMod c) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.stdAddChar_coe]
    push_cast
    simp only [ZMod.natCast_zmod_val, ZMod.inv_coe_unit, mul_div_assoc]

/-- The bilinear sum is the product of two Fourier packets restricted to the graph of inversion. -/
theorem frozen_as_reciprocal_packets {c : ℕ} [NeZero c] (s t : Finset ℕ) (a b : ℕ → ℂ) :
    (∑ m ∈ s, ∑ n ∈ t, a m * b n * frozenKernel c m n) =
      ∑ u : (ZMod c)ˣ, packet s (fun m => (m : ZMod c)) a u *
        packet t (fun n => (n : ZMod c)) b ((u⁻¹ : (ZMod c)ˣ) : ZMod c) := by
  simp_rw [frozenKernel_as_characters, Finset.mul_sum]
  simp_rw [packet, Finset.sum_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  exact Finset.sum_congr rfl fun u _ => by ring

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

/-- The Fourier multiplier of the uniform average of the first H translations. -/
noncomputable def shortMultiplier (c H m : ℕ) [NeZero c] : ℂ :=
  (∑ h ∈ Finset.range H, ZMod.stdAddChar ((m : ZMod c) * (h : ZMod c))) / (H : ℂ)

noncomputable def averageTranslations {c : ℕ} [NeZero c] (H : ℕ) (f : ZMod c → ℂ) (x : ZMod c) : ℂ :=
  (∑ h ∈ Finset.range H, f (x + (h : ZMod c))) / (H : ℂ)

private theorem additive_char_real_lower {c k : ℕ} [NeZero c] (hk : 6 * k ≤ c) :
    (1 / 2 : ℝ) ≤ (ZMod.stdAddChar (k : ZMod c)).re := by
  have hcN := Nat.pos_of_ne_zero (NeZero.ne c)
  have hc : 0 < (c : ℝ) := by exact_mod_cast hcN
  have hk' : 6 * (k : ℝ) ≤ c := by exact_mod_cast hk
  let θ : ℝ := 2 * Real.pi * k / c
  have he : ZMod.stdAddChar (k : ZMod c) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
    dsimp only [θ]
    push_cast
    ring_nf
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ' : θ ≤ Real.pi / 3 := (div_le_iff₀ hc).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le])
  rw [he, Complex.exp_mul_I, Complex.add_re, Complex.mul_I_re]
  simp only [Complex.cos_ofReal_re, Complex.sin_ofReal_im, neg_zero, add_zero]
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos]) hθ'

/-- No smoothing tail occurs on the initial frequency interval. -/
theorem short_multiplier_lower {c H m : ℕ} [NeZero c] (hH : 0 < H)
    (hphase : 6 * m * (H - 1) ≤ c) : (1 / 2 : ℝ) ≤ ‖shortMultiplier c H m‖ := by
  have hpos : 0 < (H : ℝ) := by exact_mod_cast hH
  let f (h : ℕ) := ZMod.stdAddChar ((m : ZMod c) * (h : ZMod c))
  have hlower (h : ℕ) (hh : h ∈ Finset.range H) : (1 / 2 : ℝ) ≤ (f h).re := by
    have hl : h ≤ H - 1 := by have := Finset.mem_range.mp hh; omega
    have hh' : 6 * (m * h) ≤ c := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hl).trans hphase
    simpa only [f, Nat.cast_mul] using additive_char_real_lower (c := c) hh'
  have hb : (H : ℝ) * (1 / 2) ≤ (∑ h ∈ Finset.range H, f h).re := by
    simpa using (Finset.sum_le_sum hlower)
  have hs : (H : ℝ) * (1 / 2) ≤ ‖∑ h ∈ Finset.range H, f h‖ := hb.trans (Complex.re_le_norm _)
  change 1 / 2 ≤ ‖(∑ h ∈ Finset.range H, f h) / (H : ℂ)‖
  rw [norm_div, Complex.norm_natCast, le_div_iff₀ hpos, mul_comm]
  exact hs

theorem average_packet {c : ℕ} [NeZero c] (H : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) (x : ZMod c) :
    averageTranslations H (packet s (fun m => (m : ZMod c)) a) x =
      packet s (fun m => (m : ZMod c)) (fun m => a m * shortMultiplier c H m) x := by
  unfold averageTranslations packet shortMultiplier
  simp only [mul_add, AddChar.map_add_eq_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [← Finset.mul_sum]
  ring

/-- Divide each occupied Fourier mode by the short multiplier to recover the original
packet after averaging. The new coefficients have norm at most two. -/
theorem packet_from_short_average {c H L : ℕ} [NeZero c] (hH : 0 < H)
    (hphase : 6 * L * (H - 1) ≤ c) (s : Finset ℕ) (hs : ∀ m ∈ s, m ≤ L)
    (a : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) :
    ∃ b : ℕ → ℂ, (∀ m ∈ s, ‖b m‖ ≤ 2) ∧
      ∀ x : ZMod c, packet s (fun m => (m : ZMod c)) a x =
        averageTranslations H (packet s (fun m => (m : ZMod c)) b) x := by
  let b (m : ℕ) := a m / shortMultiplier c H m
  have hbound (m : ℕ) (hm : m ∈ s) : (1 / 2 : ℝ) ≤ ‖shortMultiplier c H m‖ :=
    short_multiplier_lower hH ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (hs m hm))).trans hphase)
  refine ⟨b, ?_, ?_⟩
  · intro m hm
    obtain h := hbound m hm
    rw [show b m = a m / shortMultiplier c H m from rfl, norm_div, div_le_iff₀ (by linarith)]
    linarith [ha m hm]
  · intro x
    rw [average_packet]
    exact Finset.sum_congr rfl fun m hm => by
      have hn : shortMultiplier c H m ≠ 0 := norm_pos_iff.mp (by linarith [hbound m hm])
      simp [b, hn]

end BlomerPascadiResearch

end

section

open scoped BigOperators
open Matrix OnePoint

namespace BlomerPascadiResearch

def primeTranslation {F : Type*} [Field F] (h : F) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, h; 0, 1] (by simp [Matrix.det_fin_two_of])

def primeInversion (F : Type*) [Field F] : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [Matrix.det_fin_two_of])

theorem translation_infty {F : Type*} [Field F] [DecidableEq F] (h : F) :
    primeTranslation h • (∞ : OnePoint F) = ∞ := by
  simp [OnePoint.smul_infty_eq_ite, primeTranslation]

theorem translation_affine {F : Type*} [Field F] [DecidableEq F] (h x : F) :
    primeTranslation h • (x : OnePoint F) = ((x + h : F) : OnePoint F) := by
  simp [OnePoint.smul_some_eq_ite, primeTranslation]

theorem inversion_zero {F : Type*} [Field F] [DecidableEq F] :
    primeInversion F • ((0 : F) : OnePoint F) = ∞ := by
  simp [OnePoint.smul_some_eq_ite, primeInversion]

theorem inversion_affine {F : Type*} [Field F] [DecidableEq F] (x : F) (hx : x ≠ 0) :
    primeInversion F • (x : OnePoint F) = ((- x⁻¹ : F) : OnePoint F) := by
  simp [OnePoint.smul_some_eq_ite, primeInversion, hx, div_eq_mul_inv]

noncomputable def affineLift {F : Type*} (f : F → ℂ) (x : OnePoint F) : ℂ := x.elim 0 f

theorem affine_lift_sum {F : Type*} [Fintype F] (f : F → ℂ) :
    (∑ x, affineLift f x) = ∑ x, f x := by
  have h : (∑ x, affineLift f x) = affineLift f ∞ + ∑ x : F, affineLift f (x : OnePoint F) :=
    Fintype.sum_option _
  simpa [affineLift] using h

theorem affine_lift_energy {F : Type*} [Fintype F] (f : F → ℂ) :
    (∑ x, ‖affineLift f x‖ ^ 2) = ∑ x, ‖f x‖ ^ 2 := by
  have h : (∑ x, ‖affineLift f x‖ ^ 2) = ‖affineLift f ∞‖ ^ 2 +
      ∑ x : F, ‖affineLift f (x : OnePoint F)‖ ^ 2 := Fintype.sum_option _
  simpa [affineLift] using h

/-- At a prime modulus the original Kloosterman bilinear form is exactly the
projective-inversion pairing of two packets extended by zero at infinity. -/
theorem prime_frozen_projective {p : ℕ} [Fact p.Prime] (s t : Finset ℕ) (a b : ℕ → ℂ) :
    (∑ m ∈ s, ∑ n ∈ t, a m * b n * frozenKernel p m n) =
      ∑ x : OnePoint (ZMod p),
        affineLift (packet s (fun m => (m : ZMod p)) a) x *
        affineLift (fun y : ZMod p => packet t (fun n => (n : ZMod p)) b (-y)) (primeInversion (ZMod p) • x) := by
  classical
  let f := packet s (fun m => (m : ZMod p)) a
  let g := packet t (fun n => (n : ZMod p)) b
  let v (x : OnePoint (ZMod p)) := affineLift f x * affineLift (fun y => g (-y)) (primeInversion (ZMod p) • x)
  have split : (∑ x, v x) = v ∞ + ∑ x : ZMod p, v (x : OnePoint (ZMod p)) := Fintype.sum_option _
  have hzero : v ((0 : ZMod p) : OnePoint (ZMod p)) = 0 := by simp [v, inversion_zero, affineLift]
  have hinf : v ∞ = 0 := by simp [v, affineLift]
  rw [frozen_as_reciprocal_packets]
  change (∑ u : (ZMod p)ˣ, f u * g (↑(u⁻¹) : ZMod p)) = ∑ x, v x
  rw [split, hinf, zero_add, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
    hzero, add_zero]
  apply Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p))
  · intro u _
    exact Finset.mem_erase.mpr ⟨Units.ne_zero _, Finset.mem_univ _⟩
  · intro u _ v _ he
    exact Units.ext he
  · intro x hx
    exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
  · intro u _
    change f u * g (↑(u⁻¹) : ZMod p) = f u * affineLift (fun y => g (-y))
      (primeInversion (ZMod p) • ((u : ZMod p) : OnePoint (ZMod p)))
    rw [inversion_affine _ (Units.ne_zero u)]
    change f u * g (↑(u⁻¹) : ZMod p) = f u * g (- - (u : ZMod p)⁻¹)
    rw [neg_neg, ZMod.inv_coe_unit]

theorem unit_packet_total_zero {c : ℕ} [NeZero c] (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : ∀ m ∈ s, (m : ZMod c) ≠ 0) : ∑ x : ZMod c, packet s (fun m => (m : ZMod c)) a x = 0 := by
  unfold packet
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m hm
  rw [← Finset.mul_sum]
  have hχ := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar c (hs m hm))
  rw [show (∑ x : ZMod c, ZMod.stdAddChar ((m : ZMod c) * x)) = 0 by
    simpa only [AddChar.mulShift_apply, mul_comm] using hχ, mul_zero]

end BlomerPascadiResearch

end
