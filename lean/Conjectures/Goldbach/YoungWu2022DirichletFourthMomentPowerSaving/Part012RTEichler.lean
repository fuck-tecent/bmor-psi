import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.NormTrace
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M07
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part005RTPower
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part006RTHyperbolic

-- RTEichler. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset MeasureTheory
open scoped MatrixGroups ModularForm
def liftSL (N : ℕ) (x : PVec N) : SL(2, ℤ) :=
  Classical.epsilon fun γ : SL(2, ℤ) => (fun i => ((γ 1 i : ℤ) : ZMod N)) = x
def famF (N : ℕ) (k : ℤ) (f : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    (x : PVec N) (z : ℂ) : ℂ :=
  if h : 0 < z.im then (⇑f ∣[k] liftSL N x) (UpperHalfPlane.mk z h) else 0
def eich (w : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), g (z + Complex.I * t) * (Complex.I * t) ^ w * Complex.I
def eichFam (N w : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) : ℂ → ℂ :=
  eich w (famF N ((w : ℤ) + 2) f x)
def actF (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Ψ : PVec N → ℂ → ℂ) : PVec N → ℂ → ℂ :=
  fun y z => ∑ x with rowAct N x M = y, jj M z ^ w * Ψ x (mob M z)
def algActF (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) (Ψ : PVec N → ℂ → ℂ) :
    PVec N → ℂ → ℂ :=
  fun y z => ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * actF N w M Ψ y z
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson CongruenceSubgroup
open scoped MatrixGroups ModularForm
private lemma isCoprime_emod_an1 {d : ℕ} {a₁ c₁ : ℤ}
    (hac : IsCoprime (a₁ : ZMod d) (c₁ : ZMod d)) :
    IsCoprime (c₁ : ZMod d) ((a₁ % c₁ : ℤ) : ZMod d) := by
  have h : (a₁ % c₁ : ℤ) = a₁ + c₁ * (-(a₁ / c₁)) := by rw [Int.emod_def]; ring
  rw [h]
  push_cast
  exact hac.symm.add_mul_left_right _
theorem isCoprime_exists_int_lifts_an1 {d : ℕ} {a c : ZMod d} (hac : IsCoprime a c) :
    ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a ∧ (c₀ : ZMod d) = c ∧ IsCoprime a₀ c₀ := by
  obtain ⟨a₁, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨c₁, rfl⟩ := ZMod.intCast_surjective c
  suffices h : ∀ n, ∀ a₁ c₁ : ℤ, c₁.natAbs ≤ n →
      IsCoprime (a₁ : ZMod d) (c₁ : ZMod d) →
      ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = c₁ ∧ IsCoprime a₀ c₀ from
    h c₁.natAbs a₁ c₁ le_rfl hac
  have zero_case : ∀ a₁ : ℤ, IsCoprime (a₁ : ZMod d) 0 →
      ∃ a₀ c₀ : ℤ,
        (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = 0 ∧ IsCoprime a₀ c₀ := by
    intro a₁ hac
    have hunit : IsUnit (a₁ : ZMod d) := by rwa [isCoprime_zero_right] at hac
    exact ⟨a₁, d, rfl, by simp, ((ZMod.coe_int_isUnit_iff_isCoprime a₁ d).mp hunit).symm⟩
  intro n
  induction n with
  | zero =>
    intro a₁ c₁ hle hac
    have hc₁ : c₁ = 0 := by omega
    subst hc₁
    simpa using zero_case a₁ (by simpa using hac)
  | succ n ih =>
    intro a₁ c₁ hle hac
    by_cases hc₁ : c₁ = 0
    · subst hc₁; simpa using zero_case a₁ (by simpa using hac)
    obtain ⟨c₀, r₀, hc₀, hr₀, hcop⟩ := ih c₁ (a₁ % c₁)
      (Nat.lt_succ_iff.mp ((EuclideanDomain.remainder_lt a₁ hc₁).trans_le hle))
      (isCoprime_emod_an1 hac)
    refine ⟨r₀ + a₁ / c₁ * c₀, c₀, ?_, hc₀, hcop.symm.add_mul_right_left _⟩
    conv_rhs => rw [← Int.emod_add_ediv_mul a₁ c₁]
    push_cast
    rw [hr₀, hc₀]
theorem isCoprime_of_addOrderOf_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    IsCoprime (x 0) (x 1) := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (x 0)
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective (x 1)
  set m := Int.gcd a c with hm
  set d := Nat.gcd m N with hd
  have hdN : d ∣ N := Nat.gcd_dvd_right _ _
  have hdm : d ∣ m := Nat.gcd_dvd_left _ _
  have hda : (d : ℤ) ∣ a := (Int.natCast_dvd_natCast.mpr hdm).trans (Int.gcd_dvd_left a c)
  have hdc : (d : ℤ) ∣ c := (Int.natCast_dvd_natCast.mpr hdm).trans (Int.gcd_dvd_right a c)
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdN hNpos
  have hsmul : (N / d) • x = 0 := by
    have key : ∀ b : ℤ, (d : ℤ) ∣ b → ((N / d : ℕ) • ((b : ℤ) : ZMod N)) = 0 := by
      intro b hb
      obtain ⟨b', rfl⟩ := hb
      obtain ⟨N', hN'⟩ := hdN
      have : N / d = N' := by rw [hN']; exact Nat.mul_div_cancel_left _ hdpos
      rw [this, nsmul_eq_mul]
      have : ((N' : ℕ) : ZMod N) * (((d * b' : ℤ)) : ZMod N) = ((N : ℤ) * b' : ℤ) := by
        push_cast; rw [hN']; push_cast; ring
      rw [this]
      have : ((N : ℤ) : ZMod N) = 0 := by simp
      push_cast at this ⊢
      simp
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, Pi.zero_apply]
      rw [← ha]; exact key a hda
    · simp only [Fin.mk_one, Pi.smul_apply, Pi.zero_apply]
      rw [← hc]; exact key c hdc
  have hdiv : N ∣ N / d := by
    have := addOrderOf_dvd_of_nsmul_eq_zero hsmul
    rwa [hx] at this
  have hd1 : d = 1 := by
    have hle : N / d ≤ N := Nat.div_le_self _ _
    have hpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hdN) hdpos
    have heq : N / d = N := le_antisymm hle (Nat.le_of_dvd hpos hdiv)
    have := Nat.div_mul_cancel hdN
    rw [heq] at this
    nlinarith
  have hcop : IsCoprime (m : ℤ) (N : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]; exact hd1
  obtain ⟨s, t, hst⟩ := hcop
  have hbez : (m : ℤ) = a * Int.gcdA a c + c * Int.gcdB a c := Int.gcd_eq_gcd_ab a c
  refine ⟨(s * Int.gcdA a c : ℤ), (s * Int.gcdB a c : ℤ), ?_⟩
  have h1 : (s * Int.gcdA a c) * a + (s * Int.gcdB a c) * c + t * N = 1 := by
    rw [← hst, hbez]; ring
  have h2 := congrArg (fun z : ℤ => (z : ZMod N)) h1
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, add_zero] at h2
  rw [← ha, ← hc]
  push_cast
  linear_combination h2
theorem exists_lift_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    ∃ γ : SL(2, ℤ), (fun i => ((γ 1 i : ℤ) : ZMod N)) = x := by
  obtain ⟨a₀, c₀, ha, hc, hcop⟩ := isCoprime_exists_int_lifts_an1 (isCoprime_of_addOrderOf_an1 hx)
  obtain ⟨τ, h0, h1⟩ := (hcop.symm.neg_right).exists_SL2_col (0 : Fin 2)
  refine ⟨τ⁻¹, ?_⟩
  funext i
  fin_cases i
  · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h1, ← ha]
  · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h0, ← hc]
theorem liftSL_row_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    (fun i => ((liftSL N x 1 i : ℤ) : ZMod N)) = x :=
  Classical.epsilon_spec (p := fun γ : SL(2, ℤ) => (fun i => ((γ 1 i : ℤ) : ZMod N)) = x)
    (exists_lift_an1 hx)
theorem slash_eq_of_row_an1 {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (A B : SL(2, ℤ))
    (h : ∀ i, ((A 1 i : ℤ) : ZMod N) = ((B 1 i : ℤ) : ZMod N)) :
    (⇑f ∣[k] A) = ⇑f ∣[k] B := by
  have hmem : A * B⁻¹ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    push_cast
    rw [h0, h1]
    ring
  have hA : A = (A * B⁻¹) * B := by group
  conv_lhs => rw [hA]
  rw [SlashAction.slash_mul]
  congr 1
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq f _
    (Subgroup.mem_map_of_mem (Matrix.SpecialLinearGroup.mapGL ℝ) hmem)
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm
private lemma rowAct_matT_an1 {N : ℕ} (y : PVec N) :
    rowAct N y matT = ![y 0, y 0 + y 1] := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matT, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
private lemma fibre_matT_an1 {N : ℕ} [NeZero N] (x : PVec N) :
    (Finset.univ.filter fun y : PVec N => rowAct N y matT = x) = {![x 0, x 1 - x 0]} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    rowAct_matT_an1]
  constructor
  · intro h
    have h0 : y 0 = x 0 := by simpa using congrFun h 0
    have h1 : y 0 + y 1 = x 1 := by simpa using congrFun h 1
    ext i
    fin_cases i
    · simpa using h0
    · simp [← h1, h0]
  · intro h
    subst h
    ext i
    fin_cases i <;> simp
private lemma addOrderOf_T_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    addOrderOf (![x 0, x 1 - x 0] : PVec N) = N := by
  let f : PVec N →+ PVec N := AddMonoidHom.mk' (fun y => ![y 0, y 1 - y 0]) (by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring)
  have hf : Function.Injective f := by
    intro a b hab
    have h0 : a 0 = b 0 := by simpa [f] using congrFun hab 0
    have h1 : a 1 - a 0 = b 1 - b 0 := by simpa [f] using congrFun hab 1
    ext i
    fin_cases i
    · exact h0
    · simp only [Fin.mk_one]; rw [h0] at h1; simpa using h1
  have := addOrderOf_injective f hf x
  rw [hx] at this
  exact this
private lemma slash_T_apply_an1 (h : UpperHalfPlane → ℂ) (k : ℤ) (τ : UpperHalfPlane) :
    (h ∣[k] ModularGroup.T) τ = h ((1 : ℝ) +ᵥ τ) := by
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) (τ : ℂ) = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [ModularForm.SL_slash_def]
  simp only
  rw [UpperHalfPlane.modular_T_smul, hd]
  simp
private lemma T_row_an1 (L : SL(2, ℤ)) :
    ((L * ModularGroup.T) 1 0 : ℤ) = L 1 0 ∧ ((L * ModularGroup.T) 1 1 : ℤ) = L 1 0 + L 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]
theorem actF_T_eichFam (N : ℕ) [NeZero N] (w : ℕ) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) (hz : 0 < z.im) :
    actF N w matT (eichFam N w f) x z = eichFam N w f x z := by
  set x' : PVec N := ![x 0, x 1 - x 0] with hx'
  have hx'o : addOrderOf x' = N := addOrderOf_T_an1 hx
  have hslash : ((⇑f ∣[((w : ℤ) + 2)] liftSL N x') ∣[((w : ℤ) + 2)] ModularGroup.T) =
      ⇑f ∣[((w : ℤ) + 2)] liftSL N x := by
    rw [← SlashAction.slash_mul]
    refine slash_eq_of_row_an1 f _ _ fun i => ?_
    have h' := congrFun (liftSL_row_an1 hx'o) 0
    have h'' := congrFun (liftSL_row_an1 hx'o) 1
    have h1 := congrFun (liftSL_row_an1 hx) 0
    have h2 := congrFun (liftSL_row_an1 hx) 1
    obtain ⟨e0, e1⟩ := T_row_an1 (liftSL N x')
    fin_cases i
    · show (((liftSL N x' * ModularGroup.T) 1 0 : ℤ) : ZMod N) = (((liftSL N x) 1 0 : ℤ) : ZMod N)
      rw [e0, h', h1]
      simp [hx']
    · show (((liftSL N x' * ModularGroup.T) 1 1 : ℤ) : ZMod N) = (((liftSL N x) 1 1 : ℤ) : ZMod N)
      rw [e1]
      push_cast
      rw [h', h'', h2]
      simp [hx']
  have hfam : ∀ τ : ℂ, 0 < τ.im → famF N ((w : ℤ) + 2) f x' (τ + 1) = famF N ((w : ℤ) + 2) f x τ := by
    intro τ hτ
    have hτ1 : 0 < (τ + 1).im := by simpa using hτ
    simp only [famF, dite_eq_left hτ, dite_eq_left hτ1]
    have := congrFun hslash (UpperHalfPlane.mk τ hτ)
    rw [slash_T_apply_an1] at this
    have e : UpperHalfPlane.mk (τ + 1) hτ1 = (1 : ℝ) +ᵥ UpperHalfPlane.mk τ hτ := by
      ext
      simp [UpperHalfPlane.coe_vadd, add_comm]
    rw [e]
    exact this
  unfold actF
  rw [fibre_matT_an1, Finset.sum_singleton]
  have hj : jj matT z = 1 := by simp [jj, matT]
  have hm : mob matT z = z + 1 := by simp only [mob, hj, div_one]; simp [matT]
  rw [hj, hm, one_pow, one_mul]
  unfold eichFam eich
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hpos : 0 < (z + Complex.I * t).im := by
    have : (0 : ℝ) < t := ht
    simpa using add_pos_of_pos_of_nonneg hz (by simpa using this.le)
  have := hfam _ hpos
  rw [show z + 1 + Complex.I * t = z + Complex.I * t + 1 by ring, this]
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open MeasureTheory Set Filter Topology
def ExpDecayAn3 (g : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ τ : ℂ, ε ≤ τ.im → ‖g τ‖ ≤ C * Real.exp (-c * τ.im)
abbrev UHPAn3 : Set ℂ := {z : ℂ | 0 < z.im}
theorem isOpen_UHP_an3 : IsOpen UHPAn3 := isOpen_lt continuous_const Complex.continuous_im
theorem integrableOn_pow_exp_an3 (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-c * t)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ)) (b := c)
    (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith) one_pos hc
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]
def eichIntAn3 (m : ℕ) (g : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  g (z + Complex.I * t) * (Complex.I * t) ^ m * Complex.I
theorem eich_eq_an3 (m : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    eich m g z = ∫ t in Ioi (0 : ℝ), eichIntAn3 m g z t := rfl
theorem norm_eichInt_le_an3 {g : ℂ → ℂ} (m : ℕ) {ε C c : ℝ} (hc : 0 < c)
    (hg : ∀ τ : ℂ, ε ≤ τ.im → ‖g τ‖ ≤ C * Real.exp (-c * τ.im)) {z : ℂ} (hz : ε ≤ z.im)
    (hε : 0 ≤ ε) {t : ℝ} (ht : 0 < t) :
    ‖eichIntAn3 m g z t‖ ≤ |C| * (t ^ m * Real.exp (-c * t)) := by
  unfold eichIntAn3
  have him : (z + Complex.I * t).im = z.im + t := by simp
  have h1 := hg (z + Complex.I * t) (by rw [him]; linarith)
  rw [him] at h1
  have h2 : Real.exp (-c * (z.im + t)) ≤ Real.exp (-c * t) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h3 : ‖g (z + Complex.I * t)‖ ≤ |C| * Real.exp (-c * t) :=
    h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (by gcongr))
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, mul_one, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg ht.le, one_mul]
  calc ‖g (z + Complex.I * t)‖ * t ^ m ≤ |C| * Real.exp (-c * t) * t ^ m := by gcongr
    _ = |C| * (t ^ m * Real.exp (-c * t)) := by ring
theorem continuousOn_eichInt_an3 {g : ℂ → ℂ} (hcont : ContinuousOn g UHPAn3) (m : ℕ) (z : ℂ)
    (hz : z ∈ UHPAn3) : ContinuousOn (eichIntAn3 m g z) (Ioi 0) := by
  unfold eichIntAn3
  have hmaps : MapsTo (fun t : ℝ => z + Complex.I * t) (Ioi 0) UHPAn3 := fun t ht => by
    simp only [UHPAn3, mem_setOf_eq, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have : 0 < z.im := hz
    have : (0:ℝ) < t := ht
    simp; linarith
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const
  · exact hcont.comp (by fun_prop) hmaps
  · fun_prop
theorem integrableOn_eichInt_an3 {g : ℂ → ℂ} (hcont : ContinuousOn g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) : IntegrableOn (eichIntAn3 m g z) (Ioi 0) := by
  obtain ⟨C, c, hc, hg⟩ := hdec z.im hz
  refine Integrable.mono' ((integrableOn_pow_exp_an3 m hc).const_mul |C|)
    ((continuousOn_eichInt_an3 hcont m z hz).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_eichInt_le_an3 m hc hg le_rfl (le_of_lt hz) ht
theorem norm_eich_le_an3 {g : ℂ → ℂ} (hdec : ExpDecayAn3 g) (m : ℕ) :
    ∃ B : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖eich m g z‖ ≤ B := by
  obtain ⟨C, c, hc, hg⟩ := hdec 1 one_pos
  refine ⟨∫ t in Ioi (0:ℝ), |C| * (t ^ m * Real.exp (-c * t)), fun z hz => ?_⟩
  rw [eich_eq_an3]
  refine norm_integral_le_of_norm_le ((integrableOn_pow_exp_an3 m hc).const_mul |C|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_eichInt_le_an3 m hc hg hz zero_le_one ht
theorem expDecay_deriv_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g) :
    ExpDecayAn3 (deriv g) := by
  intro ε hε
  obtain ⟨C, c, hc, hg⟩ := hdec (ε / 2) (by linarith)
  refine ⟨|C| * Real.exp (c * (ε / 2)) / (ε / 2), c, hc, fun τ hτ => ?_⟩
  have hR : 0 < ε / 2 := by linarith
  have hsub : Metric.closedBall τ (ε / 2) ⊆ UHPAn3 := fun u hu => by
    have := Complex.abs_im_le_norm (u - τ)
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h2 : |(u - τ).im| ≤ ε / 2 := this.trans hu
    have h3 := (abs_le.mp h2).1
    simp only [UHPAn3, mem_setOf_eq]
    simp at h3
    linarith
  have hdc : DiffContOnCl ℂ g (Metric.ball τ (ε / 2)) :=
    ⟨(hd.mono ((Metric.ball_subset_closedBall).trans hsub)),
      (hd.continuousOn.mono (by rw [closure_ball _ hR.ne']; exact hsub))⟩
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := τ) (R := ε / 2)
    (C := |C| * Real.exp (-c * (τ.im - ε / 2))) hR hdc (fun u hu => by
      have hu' : dist u τ = ε / 2 := hu
      have := Complex.abs_im_le_norm (u - τ)
      rw [← dist_eq_norm, hu'] at this
      have h3 := (abs_le.mp this).1
      simp at h3
      have h4 := hg u (by linarith)
      calc ‖g u‖ ≤ C * Real.exp (-c * u.im) := h4
        _ ≤ |C| * Real.exp (-c * u.im) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * Real.exp (-c * (τ.im - ε / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
            apply Real.exp_le_exp.mpr
            nlinarith)
  refine key.trans (le_of_eq ?_)
  rw [show -c * (τ.im - ε / 2) = c * (ε / 2) + -c * τ.im by ring, Real.exp_add]
  ring
theorem hasDerivAt_eich_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) : HasDerivAt (eich m g) (eich m (deriv g) z) z := by
  have hzi : 0 < z.im := hz
  have hcont := hd.continuousOn
  have hdec' := expDecay_deriv_an3 hd hdec
  obtain ⟨C, c, hc, hg'⟩ := hdec' (z.im / 2) (by linarith)
  have hball : ∀ x ∈ Metric.ball z (z.im / 2), z.im / 2 ≤ x.im ∧ x ∈ UHPAn3 := fun x hx => by
    have := Complex.abs_im_le_norm (x - z)
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h3 := (abs_lt.mp (this.trans_lt hx)).1
    simp at h3
    exact ⟨by linarith, by show 0 < x.im; linarith⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun (x : ℂ) (t : ℝ) => eichIntAn3 m g x t) (F' := fun (x : ℂ) (t : ℝ) => eichIntAn3 m (deriv g) x t)
    (x₀ := z) (bound := fun t => |C| * (t ^ m * Real.exp (-c * t))) (s := Metric.ball z (z.im / 2))
    (Metric.ball_mem_nhds z (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · have : ∀ᶠ x in 𝓝 z, x ∈ UHPAn3 := isOpen_UHP_an3.mem_nhds hz
    filter_upwards [this] with x hx
    exact (continuousOn_eichInt_an3 hcont m x hx).aestronglyMeasurable measurableSet_Ioi
  · exact integrableOn_eichInt_an3 hcont hdec m hz
  · exact (continuousOn_eichInt_an3 ((hd.analyticOnNhd isOpen_UHP_an3).deriv.continuousOn) m z hz).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    exact norm_eichInt_le_an3 m hc hg' (hball x hx).1 (by linarith) ht
  · exact (integrableOn_pow_exp_an3 m hc).const_mul |C|
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have hx' := (hball x hx).2
    have hmem : x + Complex.I * t ∈ UHPAn3 := by
      show 0 < (x + Complex.I * t).im
      have : (0:ℝ) < t := ht
      have : 0 < x.im := hx'
      simp; linarith
    have hga : HasDerivAt g (deriv g (x + Complex.I * t)) (x + Complex.I * t) :=
      (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hmem)).hasDerivAt
    unfold eichIntAn3
    exact ((hga.comp_add_const x (Complex.I * t)).mul_const _).mul_const _
theorem tendsto_pow_exp_an3 (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-c * t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hc)).const_mul ((c ^ k)⁻¹)
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp, id]
  rw [mul_pow, neg_mul]
  field_simp
set_option maxHeartbeats 1000000 in
theorem hasDerivAt_u_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (k : ℕ) {z : ℂ}
    (hz : z ∈ UHPAn3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ k)
      (deriv g (z + Complex.I * t) * Complex.I * (Complex.I * t) ^ k +
        g (z + Complex.I * t) * ((k : ℂ) * (Complex.I * t) ^ (k - 1) * Complex.I)) t := by
  have hmem : z + Complex.I * t ∈ UHPAn3 := by
    show 0 < (z + Complex.I * t).im
    have : 0 < z.im := hz
    simp; linarith
  have hga : HasDerivAt g (deriv g (z + Complex.I * t)) (z + Complex.I * t) :=
    (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hmem)).hasDerivAt
  have hk : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I)
  have hk' : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I t := hk.const_add z
  have h1 : HasDerivAt (fun t : ℝ => g (z + Complex.I * (t : ℂ)))
      (deriv g (z + Complex.I * t) * Complex.I) t := hga.comp t hk'
  have h3 : HasDerivAt (fun t : ℝ => (Complex.I * (t : ℂ)) ^ k)
      ((k : ℂ) * (Complex.I * t) ^ (k - 1) * Complex.I) t :=
    (hasDerivAt_pow k (Complex.I * (t : ℂ))).comp t hk
  exact h1.fun_mul h3
theorem tendsto_u_an3 {g : ℂ → ℂ} (hdec : ExpDecayAn3 g) (k : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) :
    Tendsto (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ k) atTop (𝓝 0) := by
  obtain ⟨C, c, hc, hg⟩ := hdec z.im hz
  have h0 : Tendsto (fun t : ℝ => |C| * (t ^ k * Real.exp (-c * t))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_exp_an3 k hc).const_mul |C|
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h := norm_eichInt_le_an3 k hc hg le_rfl (le_of_lt (show 0 < z.im from hz)) ht
  unfold eichIntAn3 at h
  rw [norm_mul, Complex.norm_I, mul_one] at h
  exact h
theorem eich_zero_deriv_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    {z : ℂ} (hz : z ∈ UHPAn3) : eich 0 (deriv g) z = - g z := by
  have hdec' := expDecay_deriv_an3 hd hdec
  have hmem : ∀ t : ℝ, 0 < t → z + Complex.I * t ∈ UHPAn3 := fun t ht => by
    show 0 < (z + Complex.I * t).im
    have : 0 < z.im := hz
    simp; linarith
  have hcz : ContinuousWithinAt (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ 0)
      (Ici 0) 0 := by
    have hga : ContinuousAt g (z + Complex.I * ((0:ℝ):ℂ)) := by
      have : z + Complex.I * ((0:ℝ):ℂ) = z := by simp
      rw [this]
      exact (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hz)).continuousAt
    exact ((hga.comp (f := fun t : ℝ => z + Complex.I * (t:ℂ)) (by fun_prop)).mul
      continuousAt_const).continuousWithinAt
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0:ℝ)) (m := (0:ℂ))
    (f := fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ 0) (f' := eichIntAn3 0 (deriv g) z)
    hcz (fun t ht => (hasDerivAt_u_an3 hd 0 hz ht).congr_deriv (by simp [eichIntAn3]))
    (integrableOn_eichInt_an3 (hd.analyticOnNhd isOpen_UHP_an3).deriv.continuousOn hdec' 0 hz)
    (tendsto_u_an3 hdec 0 hz)
  rw [eich_eq_an3, key]
  simp
theorem eich_succ_deriv_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) :
    eich (m + 1) (deriv g) z = - ((m + 1 : ℕ) : ℂ) * eich m g z := by
  have hdec' := expDecay_deriv_an3 hd hdec
  have hdcont := (hd.analyticOnNhd isOpen_UHP_an3).deriv.continuousOn
  have hcz : ContinuousWithinAt (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ (m + 1))
      (Ici 0) 0 := by
    have hga : ContinuousAt g (z + Complex.I * ((0:ℝ):ℂ)) := by
      have : z + Complex.I * ((0:ℝ):ℂ) = z := by simp
      rw [this]
      exact (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hz)).continuousAt
    exact ((hga.comp (f := fun t : ℝ => z + Complex.I * (t:ℂ)) (by fun_prop)).mul
      (by fun_prop)).continuousWithinAt
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0:ℝ)) (m := (0:ℂ))
    (f := fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ (m + 1))
    (f' := fun t => eichIntAn3 (m + 1) (deriv g) z t + ((m + 1 : ℕ) : ℂ) * eichIntAn3 m g z t)
    hcz (fun t ht => (hasDerivAt_u_an3 hd (m + 1) hz ht).congr_deriv (by
      simp only [eichIntAn3]; push_cast; ring_nf))
    ((integrableOn_eichInt_an3 hdcont hdec' (m + 1) hz).add
      ((integrableOn_eichInt_an3 hd.continuousOn hdec m hz).const_mul _))
    (tendsto_u_an3 hdec (m + 1) hz)
  rw [integral_add (integrableOn_eichInt_an3 hdcont hdec' (m + 1) hz)
    ((integrableOn_eichInt_an3 hd.continuousOn hdec m hz).const_mul _), integral_const_mul] at key
  rw [eich_eq_an3, eich_eq_an3]
  have : (0:ℂ) - g (z + Complex.I * ((0:ℝ):ℂ)) * (Complex.I * ((0:ℝ):ℂ)) ^ (m + 1) = 0 := by
    simp
  rw [this] at key
  linear_combination key
theorem differentiableOn_eich_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) : DifferentiableOn ℂ (eich m g) UHPAn3 := fun z hz =>
  (hasDerivAt_eich_an3 hd hdec m hz).differentiableAt.differentiableWithinAt
theorem eich_poly_zero_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) : ∀ P : Polynomial ℂ, P.natDegree ≤ m → (∀ z ∈ UHPAn3, eich m g z = P.eval z) →
      ∀ z ∈ UHPAn3, g z = 0 := by
  induction m with
  | zero =>
    intro P hP h z hz
    have hPc := Polynomial.eq_C_of_natDegree_le_zero hP
    have hev : eich 0 g =ᶠ[𝓝 z] fun _ => P.coeff 0 := by
      filter_upwards [isOpen_UHP_an3.mem_nhds hz] with y hy
      rw [h y hy, hPc]; simp
    have h1 : HasDerivAt (eich 0 g) 0 z := (hasDerivAt_const z (P.coeff 0)).congr_of_eventuallyEq hev
    have h2 := hasDerivAt_eich_an3 hd hdec 0 hz
    rw [eich_zero_deriv_an3 hd hdec hz] at h2
    have := h1.unique h2
    exact neg_eq_zero.mp this.symm
  | succ m ih =>
    intro P hP h
    refine ih (Polynomial.C (-(((m + 1 : ℕ) : ℂ))⁻¹) * Polynomial.derivative P) ?_ ?_
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have := Polynomial.natDegree_derivative_le P
      omega
    · intro z hz
      have hev : eich (m + 1) g =ᶠ[𝓝 z] fun y => P.eval y := by
        filter_upwards [isOpen_UHP_an3.mem_nhds hz] with y hy
        exact h y hy
      have h1 : HasDerivAt (eich (m + 1) g) (Polynomial.eval z (Polynomial.derivative P)) z :=
        (Polynomial.hasDerivAt P z).congr_of_eventuallyEq hev
      have h2 := hasDerivAt_eich_an3 hd hdec (m + 1) hz
      rw [eich_succ_deriv_an3 hd hdec m hz] at h2
      have := h1.unique h2
      have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [this]
      field_simp
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Filter Topology UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise
theorem slash_cuspForm_an3 (N : ℕ) [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 N) k) (γ : SL(2, ℤ)) :
    ExpDecayAn3 (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0) ∧
    DifferentiableOn ℂ (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0)
      UHPAn3 := by
  set σ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hσ
  let f' := CuspForm.translate f σ
  have hf' : ⇑f' = ⇑f ∣[k] γ := CuspForm.coe_translate f γ
  haveI hΓ' : (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma0 N))).IsArithmetic := by
    have e : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ))
        (Matrix.SpecialLinearGroup.mapGL ℚ γ) = σ := by
      ext i j
      simp [hσ, Matrix.SpecialLinearGroup.mapGL]
    have := Subgroup.IsArithmetic.conj (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
        (Gamma0 N)) (Matrix.SpecialLinearGroup.mapGL ℚ γ)⁻¹
    rw [map_inv, e] at this
    exact this
  have hh : 0 < (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma0 N))).strictWidthInfty := Subgroup.strictWidthInfty_pos _
  have hmem := Subgroup.strictWidthInfty_mem_strictPeriods
    (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 N)))
  set h := (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma0 N))).strictWidthInfty with hhdef
  have hbig := CuspFormClass.exp_decay_atImInfty f' hh hmem
  obtain ⟨C1, hC1pos, hC1⟩ := hbig.exists_pos
  have hC1' := hC1.bound
  rw [UpperHalfPlane.atImInfty, eventually_comap, eventually_atTop] at hC1'
  obtain ⟨Y, hY⟩ := hC1'
  obtain ⟨C0, hC0⟩ := CuspFormClass.exists_bound f'
  have hk2 : (0:ℝ) ≤ (k:ℝ) / 2 := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    linarith
  have hhol : DifferentiableOn ℂ (f' ∘ UpperHalfPlane.ofComplex) UHPAn3 :=
    UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f')
  have hgeq : ∀ z : ℂ, (hz : 0 < z.im) →
      (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0) z =
        f' (UpperHalfPlane.mk z hz) := fun z hz => by
    simp only [hz, dite_eq_left, hf']
  refine ⟨?_, ?_⟩
  · intro ε hε
    set c : ℝ := 2 * Real.pi / h with hc
    have hcpos : 0 < c := by positivity
    refine ⟨max C1 (|C0| / ε ^ ((k:ℝ) / 2) * Real.exp (c * Y)), c, hcpos, fun τ hτ => ?_⟩
    have hτ0 : 0 < τ.im := lt_of_lt_of_le hε hτ
    rw [hgeq τ hτ0]
    by_cases hYτ : Y ≤ τ.im
    · have := hY τ.im hYτ (UpperHalfPlane.mk τ hτ0) rfl
      simp only [UpperHalfPlane.mk_im] at this
      refine this.trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have e : -2 * Real.pi * τ.im / h = -c * τ.im := by rw [hc]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · push_neg at hYτ
      have h1 := hC0 (UpperHalfPlane.mk τ hτ0)
      simp only [UpperHalfPlane.mk_im] at h1
      have hp : ε ^ ((k:ℝ) / 2) ≤ τ.im ^ ((k:ℝ) / 2) := Real.rpow_le_rpow hε.le hτ hk2
      have hεp : 0 < ε ^ ((k:ℝ) / 2) := Real.rpow_pos_of_pos hε _
      have h2 : ‖f' (UpperHalfPlane.mk τ hτ0)‖ ≤ |C0| / ε ^ ((k:ℝ) / 2) := by
        refine h1.trans ?_
        calc C0 / τ.im ^ ((k:ℝ) / 2) ≤ |C0| / τ.im ^ ((k:ℝ) / 2) :=
              div_le_div_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hτ0.le _)
          _ ≤ |C0| / ε ^ ((k:ℝ) / 2) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hεp hp
      refine h2.trans ?_
      have h3 : 1 ≤ Real.exp (c * (Y - τ.im)) := Real.one_le_exp (by nlinarith)
      have h4 : Real.exp (c * Y) * Real.exp (-c * τ.im) = Real.exp (c * (Y - τ.im)) *
          1 := by rw [← Real.exp_add]; ring_nf
      calc |C0| / ε ^ ((k:ℝ) / 2) ≤ |C0| / ε ^ ((k:ℝ) / 2) * (Real.exp (c * Y) *
            Real.exp (-c * τ.im)) := by
            rw [h4, mul_one]
            exact le_mul_of_one_le_right (by positivity) h3
        _ = |C0| / ε ^ ((k:ℝ) / 2) * Real.exp (c * Y) * Real.exp (-c * τ.im) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · refine (hhol.congr fun z hz => ?_)
    have hz' : 0 < z.im := hz
    exact (hgeq z hz').trans (by rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz'])
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open Set
theorem analyticOnNhd_eich_an1 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3)
    (hdec : ExpDecayAn3 g) (m : ℕ) : AnalyticOnNhd ℂ (eich m g) UHP_an1 :=
  (differentiableOn_eich_an3 hd hdec m).analyticOnNhd isOpen_UHP_an1
theorem iterate_deriv_eich_an1 (m : ℕ) : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g UHPAn3 →
    ExpDecayAn3 g →
    EqOn (deriv^[m + 1] (eich m g)) (fun z => ((-1) ^ (m + 1) * (m.factorial : ℂ)) * g z)
      UHP_an1 := by
  induction m with
  | zero =>
    intro g hd hdec z hz
    have := (hasDerivAt_eich_an3 hd hdec 0 hz).deriv
    rw [eich_zero_deriv_an3 hd hdec hz] at this
    simp only [zero_add, Function.iterate_one]
    rw [this]
    simp
  | succ m ih =>
    intro g hd hdec
    rw [Function.iterate_succ_apply]
    have h1 : EqOn (deriv (eich (m + 1) g))
        (fun z => (-((m + 1 : ℕ) : ℂ)) * eich m g z) UHP_an1 := by
      intro z hz
      rw [(hasDerivAt_eich_an3 hd hdec (m + 1) hz).deriv, eich_succ_deriv_an3 hd hdec m hz]
    refine (iterate_deriv_congr_an1 h1 (m + 1)).trans ?_
    intro z hz
    have e1 := iterate_deriv_const_mul_an1 (analyticOnNhd_eich_an1 hd hdec m)
      (-((m + 1 : ℕ) : ℂ)) (m + 1) hz
    simp only at e1 ⊢
    rw [e1, ih hd hdec hz]
    simp only [Nat.factorial_succ]
    push_cast
    ring
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup MeasureTheory Set
open scoped MatrixGroups ModularForm
private lemma rowAct_matS_an1 {N : ℕ} (y : PVec N) :
    rowAct N y matS = ![y 1, -y 0] := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matS, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
private lemma fibre_matS_an1 {N : ℕ} [NeZero N] (x : PVec N) :
    (Finset.univ.filter fun y : PVec N => rowAct N y matS = x) = {![-x 1, x 0]} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    rowAct_matS_an1]
  constructor
  · intro h
    have h0 : y 1 = x 0 := by simpa using congrFun h 0
    have h1 : -y 0 = x 1 := by simpa using congrFun h 1
    ext i
    fin_cases i
    · simp [← h1]
    · simpa using h0
  · intro h
    subst h
    ext i
    fin_cases i <;> simp
private lemma addOrderOf_S_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    addOrderOf (![-x 1, x 0] : PVec N) = N := by
  let f : PVec N →+ PVec N := AddMonoidHom.mk' (fun y => ![-y 1, y 0]) (by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring)
  have hf : Function.Injective f := by
    intro a b hab
    have h0 : -a 1 = -b 1 := by simpa [f] using congrFun hab 0
    have h1 : a 0 = b 0 := by simpa [f] using congrFun hab 1
    ext i
    fin_cases i
    · exact h1
    · simpa using h0
  have := addOrderOf_injective f hf x
  rw [hx] at this
  exact this
private lemma S_row_an1 (L : SL(2, ℤ)) :
    ((L * ModularGroup.S) 1 0 : ℤ) = L 1 1 ∧ ((L * ModularGroup.S) 1 1 : ℤ) = - L 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
private lemma slash_S_apply_an1 (h : UpperHalfPlane → ℂ) (k : ℤ) (τ : UpperHalfPlane) :
    (h ∣[k] ModularGroup.S) τ = h (ModularGroup.S • τ) * (τ : ℂ) ^ (-k) := by
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) (τ : ℂ) = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  rw [ModularForm.SL_slash_def]
  simp only
  rw [hd]
theorem exists_poly_eichFam_S (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (x : PVec N) (hx : addOrderOf x = N) :
    ∃ P ∈ degreeLT ℂ (w + 1), ∀ z : ℂ, 0 < z.im →
      eichFam N w f x z - actF N w matS (eichFam N w f) x z = P.eval z := by
  set x' : PVec N := ![-x 1, x 0] with hx'
  have hx'o : addOrderOf x' = N := addOrderOf_S_an1 hx
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by omega
  have hslash : ((⇑f ∣[((w : ℤ) + 2)] liftSL N x') ∣[((w : ℤ) + 2)] ModularGroup.S) =
      ⇑f ∣[((w : ℤ) + 2)] liftSL N x := by
    rw [← SlashAction.slash_mul]
    refine slash_eq_of_row_an1 f _ _ fun i => ?_
    have h' := congrFun (liftSL_row_an1 hx'o) 0
    have h'' := congrFun (liftSL_row_an1 hx'o) 1
    have h1 := congrFun (liftSL_row_an1 hx) 0
    have h2 := congrFun (liftSL_row_an1 hx) 1
    obtain ⟨e0, e1⟩ := S_row_an1 (liftSL N x')
    fin_cases i
    · show (((liftSL N x' * ModularGroup.S) 1 0 : ℤ) : ZMod N) = (((liftSL N x) 1 0 : ℤ) : ZMod N)
      rw [e0, h'', h1]
      simp [hx']
    · show (((liftSL N x' * ModularGroup.S) 1 1 : ℤ) : ZMod N) = (((liftSL N x) 1 1 : ℤ) : ZMod N)
      rw [e1]
      push_cast
      rw [h', h2]
      simp [hx']
  set g := famF N ((w : ℤ) + 2) f x with hgdef
  set g' := famF N ((w : ℤ) + 2) f x' with hg'def
  have hrel : ∀ z ∈ UHP_an1, g z = (z ^ (w + 2))⁻¹ * g' (-z⁻¹) := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hz2 : 0 < (-z⁻¹).im := neg_inv_mem_UHP_an1 hz
    have := congrFun hslash (UpperHalfPlane.mk z hz')
    rw [slash_S_apply_an1] at this
    have hS : ModularGroup.S • UpperHalfPlane.mk z hz' = UpperHalfPlane.mk (-z⁻¹) hz2 := by
      rw [UpperHalfPlane.modular_S_smul]
      ext
      simp only [UpperHalfPlane.mk_coe]
      exact inv_neg
    rw [hS] at this
    simp only [hgdef, hg'def, famF, dite_eq_left hz', dite_eq_left hz2]
    rw [← this]
    have e : (z : ℂ) ^ (-((w : ℤ) + 2)) = (z ^ (w + 2))⁻¹ := by
      rw [zpow_neg]
      congr 1
    simp only [UpperHalfPlane.mk_coe, e]
    ring
  obtain ⟨hdec, hd⟩ := slash_cuspForm_an3 N hk f (liftSL N x)
  obtain ⟨hdec', hd'⟩ := slash_cuspForm_an3 N hk f (liftSL N x')
  have hd1 : DifferentiableOn ℂ g UHPAn3 := hd
  have hdec1 : ExpDecayAn3 g := hdec
  have hd2 : DifferentiableOn ℂ g' UHPAn3 := hd'
  have hdec2 : ExpDecayAn3 g' := hdec'
  set c : ℂ := (-1) ^ (w + 1) * (w.factorial : ℂ) with hc
  have hE := iterate_deriv_eich_an1 w hd1 hdec1
  have hE' := iterate_deriv_eich_an1 w hd2 hdec2
  have hE'an := analyticOnNhd_eich_an1 hd2 hdec2 w
  have hEan := analyticOnNhd_eich_an1 hd1 hdec1 w
  have hKan := analyticOnNhd_Phi_an1 (w : ℤ) hE'an
  have hK : EqOn (deriv^[w + 1] (Phi_an1 (w : ℤ) (eich w g'))) (fun z => c * g z) UHP_an1 := by
    have hb := bol_an1 (w + 1) (a := (w : ℤ)) (H := eich w g') (by push_cast; ring) hE'an
    intro z hz
    rw [hb hz]
    simp only [Phi_an1]
    rw [hE' (neg_inv_mem_UHP_an1 hz), hrel z hz]
    have e : z ^ (-(w : ℤ) - 2) = (z ^ (w + 2))⁻¹ := by
      rw [show -(w : ℤ) - 2 = -((w + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [e]
    ring
  have hKc : AnalyticOnNhd ℂ (fun z => (-1 : ℂ) * Phi_an1 (w : ℤ) (eich w g') z) UHP_an1 :=
    fun y hy => analyticAt_const.mul (hKan y hy)
  have hP : EqOn (deriv^[w + 1] (fun z => eich w g z + (-1) * Phi_an1 (w : ℤ) (eich w g') z)) 0
      UHP_an1 := by
    intro z hz
    have := iterate_deriv_add_an1 hEan hKc (w + 1) hz
    rw [this]
    beta_reduce
    rw [iterate_deriv_const_mul_an1 hKan (-1) (w + 1) hz, hE hz]
    beta_reduce
    rw [hK hz, hc]
    simp only [Pi.zero_apply]
    ring
  obtain ⟨p, hp, hpe⟩ := exists_poly_of_iterate_deriv_eq_zero_an1 w
    (fun y hy => (hEan y hy).add (hKc y hy)) hP
  refine ⟨p, hp, fun z hz => ?_⟩
  have hzU : z ∈ UHP_an1 := hz
  have := hpe hzU
  have hj : jj matS z = z := by simp [jj, matS]
  have hm : mob matS z = -z⁻¹ := by
    simp only [mob, hj]
    simp [matS]
    field_simp
  unfold actF
  rw [fibre_matS_an1, Finset.sum_singleton, hj, hm]
  simp only [Pi.add_apply, Pi.mul_apply, Phi_an1, zpow_natCast] at this
  unfold eichFam
  linear_combination this
end RamanujanPeterssonGeneral
end
end

-- RTHecke. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson CongruenceSubgroup
open scoped MatrixGroups ModularForm
theorem exists_coprime_lift_an3 (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ c d : ℤ, IsCoprime c d ∧ (c : ZMod N) = x 0 ∧ (d : ZMod N) = x 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set a' : ℕ := (x 0).val + N with ha'
  set b' : ℕ := (x 1).val with hb'
  have ha'c : ((a' : ℕ) : ZMod N) = x 0 := by simp [ha']
  have hb'c : ((b' : ℕ) : ZMod N) = x 1 := by simp [hb']
  have ha0 : a' ≠ 0 := by omega
  have hprim : ∀ q : ℕ, q.Prime → q ∣ a' → q ∣ b' → q ∣ N → False := by
    intro q hq hqa hqb hqN
    obtain ⟨m, hm⟩ := hqN
    have hq2 := hq.two_le
    have hmN : m < N := by
      rcases Nat.eq_zero_or_pos m with h | h
      · omega
      · nlinarith
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    have : m • x = 0 := by
      funext i
      obtain ⟨k0, hk0⟩ := hqa
      obtain ⟨k1, hk1⟩ := hqb
      fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
        rw [← ha'c, hk0]
        push_cast
        have : ((q * m : ℕ) : ZMod N) = 0 := by rw [← hm]; exact ZMod.natCast_self N
        push_cast at this
        calc (m : ZMod N) * (q * k0) = (q * m) * k0 := by ring
          _ = 0 := by simp [this]
      · simp only [Fin.mk_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
        rw [← hb'c, hk1]
        push_cast
        have : ((q * m : ℕ) : ZMod N) = 0 := by rw [← hm]; exact ZMod.natCast_self N
        push_cast at this
        calc (m : ZMod N) * (q * k1) = (q * m) * k1 := by ring
          _ = 0 := by simp [this]
    have h1 : addOrderOf x ∣ m := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hx] at h1
    exact absurd (Nat.le_of_dvd hm0 h1) (by omega)
  classical
  set S : Finset ℕ := a'.primeFactors.filter (fun q => ¬ q ∣ b') with hS
  set t : ℕ := ∏ q ∈ S, q with ht
  have hcop : Nat.Coprime a' (b' + t * N) := by
    apply Nat.coprime_of_dvd
    intro q hq hqa hqd
    by_cases hqb : q ∣ b'
    · have hqtN : q ∣ t * N := (Nat.dvd_add_right hqb).mp hqd
      rcases (Nat.Prime.dvd_mul hq).mp hqtN with h | h
      · obtain ⟨s, hs, hqs⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
        have hsp : s.Prime := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hs).1)
        have := (Nat.prime_dvd_prime_iff_eq hq hsp).mp hqs
        subst this
        exact (Finset.mem_filter.mp hs).2 hqb
      · exact hprim q hq hqa hqb h
    · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqa, ha0⟩, hqb⟩
      have hqt : q ∣ t := Finset.dvd_prod_of_mem _ hqS
      exact hqb ((Nat.dvd_add_left (Dvd.dvd.mul_right hqt N)).mp hqd)
  refine ⟨(a' : ℤ), ((b' + t * N : ℕ) : ℤ), Nat.isCoprime_iff_coprime.mpr hcop, ?_, ?_⟩
  · simpa using ha'c
  · push_cast
    simp [hb'c.symm, ZMod.natCast_self]
theorem liftSL_spec_an3 (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) (i : Fin 2) :
    (((liftSL N x) 1 i : ℤ) : ZMod N) = x i := by
  obtain ⟨c, d, hcd, hc, hd⟩ := exists_coprime_lift_an3 N x hx
  obtain ⟨γ, h0, h1⟩ := hcd.exists_SL2_row 1
  have : ∃ γ : SL(2, ℤ), (fun i => ((γ 1 i : ℤ) : ZMod N)) = x := by
    refine ⟨γ, ?_⟩
    funext j
    fin_cases j
    · simpa [h0] using hc
    · simpa [h1] using hd
  have := Classical.epsilon_spec this
  exact congrFun this i
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open scoped MatrixGroups
open CongruenceSubgroup
def upM_an2 (a b d : ℕ) : Mat2 := !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]
theorem matN_mul_an2 (N : ℕ) (A B : Mat2) : matN N (A * B) = matN N A * matN N B := by
  simp only [matN]
  exact (Int.castRingHom (ZMod N)).mapMatrix.map_mul A B
theorem rowAct_mul_an2 (N : ℕ) (x : PVec N) (A B : Mat2) :
    rowAct N (rowAct N x A) B = rowAct N x (A * B) := by
  simp only [rowAct, matN_mul_an2, Matrix.vecMul_vecMul]
theorem matN_one_an2 (N : ℕ) : matN N (1 : Mat2) = 1 := by
  simp [matN]
def e1_an2 (N : ℕ) : PVec N := ![0, 1]
theorem rowAct_e1_liftSL_an2 (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    rowAct N (e1_an2 N) ((liftSL N x : SL(2, ℤ)) : Mat2) = x := by
  funext i
  rw [← liftSL_spec_an3 N x hx i]
  simp [rowAct, e1_an2, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
theorem exists_coset_an2 (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (y x : PVec N) (hy : addOrderOf y = N) (hx : addOrderOf x = N) (a b : ℕ) (ha : a ∣ p)
    (hb : b < p / a) (hxM : rowAct N x (upM_an2 a b (p / a)) = y) :
    ∃ (σ : SL(2, ℤ)) (a' b' : ℕ), σ ∈ Gamma0 N ∧ a' ∣ p ∧ b' < p / a' ∧
      ((liftSL N x : SL(2, ℤ)) : Mat2) * upM_an2 a b (p / a) =
        (σ : Mat2) * upM_an2 a' b' (p / a') * ((liftSL N y : SL(2, ℤ)) : Mat2) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have inv_l : ∀ g : SL(2, ℤ), ((g⁻¹ : SL(2, ℤ)) : Mat2) * (g : Mat2) = 1 := fun g => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have inv_r : ∀ g : SL(2, ℤ), (g : Mat2) * ((g⁻¹ : SL(2, ℤ)) : Mat2) = 1 := fun g => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  set γx := liftSL N x
  set γy := liftSL N y
  set M := upM_an2 a b (p / a) with hM
  set ε : Mat2 := (γx : Mat2) * M * ((γy⁻¹ : SL(2, ℤ)) : Mat2) with hε
  have hMdet : M.det = p := by
    rw [hM, upM_an2, Matrix.det_fin_two_of]
    have : a * (p / a) = p := Nat.mul_div_cancel' ha
    simp only [mul_zero, sub_zero]
    exact_mod_cast this
  have hεdet : ε.det = p := by
    rw [hε, Matrix.det_mul, Matrix.det_mul, hMdet, γx.det_coe, (γy⁻¹).det_coe]
    simp
  obtain ⟨ε'', a', b', ha', hb', hε''⟩ := exists_hnf p hp (ε 0 0) (ε 0 1) (ε 1 0) (ε 1 1)
    (by rw [← hεdet, Matrix.det_fin_two])
  rw [← Matrix.eta_fin_two ε] at hε''
  have hεσ : ε = ((ε''⁻¹ : SL(2, ℤ)) : Mat2) * upM_an2 a' b' (p / a') := by
    rw [upM_an2, ← hε'', ← Matrix.mul_assoc, inv_l, Matrix.one_mul]
  have hrow : rowAct N (e1_an2 N) ε = e1_an2 N := by
    rw [hε, ← rowAct_mul_an2, ← rowAct_mul_an2, rowAct_e1_liftSL_an2 N x hx, hxM,
      ← rowAct_e1_liftSL_an2 N y hy, rowAct_mul_an2, inv_r]
    funext i
    simp [rowAct, matN_one_an2]
  have hε10 : ((ε 1 0 : ℤ) : ZMod N) = 0 := by
    have := congrFun hrow 0
    simpa [rowAct, e1_an2, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using this
  have hσ10 : ((((ε''⁻¹ : SL(2, ℤ)) : Mat2) 1 0 : ℤ) : ZMod N) = 0 := by
    have h10 : ε 1 0 = ((ε''⁻¹ : SL(2, ℤ)) : Mat2) 1 0 * (a' : ℤ) := by
      have := congrFun (congrFun hεσ 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, upM_an2] using this
    rw [h10] at hε10
    push_cast at hε10
    have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hpN
    have hu : IsUnit (a' : ZMod N) := by
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd a' ha' with h | h
      · simp [h]
      · rw [h]; exact (ZMod.isUnit_iff_coprime p N).2 hcop
    exact (hu.mul_left_eq_zero).1 hε10
  refine ⟨ε''⁻¹, a', b', ?_, ha', hb', ?_⟩
  · rw [Gamma0_mem]; exact hσ10
  · rw [← hεσ, hε, Matrix.mul_assoc _ _ (γy : Mat2), inv_l γy, Matrix.mul_one]
theorem coset_inj_an2 (N : ℕ) [NeZero N] (p : ℕ) (x₁ x₂ y : PVec N) (a₁ b₁ a₂ b₂ a' b' : ℕ)
    (ha₁ : a₁ ∣ p) (hb₁ : b₁ < p / a₁) (ha₂ : a₂ ∣ p) (hb₂ : b₂ < p / a₂) (hp : 0 < p)
    (σ₁ σ₂ : SL(2, ℤ))
    (h₁ : ((liftSL N x₁ : SL(2, ℤ)) : Mat2) * upM_an2 a₁ b₁ (p / a₁) =
        (σ₁ : Mat2) * upM_an2 a' b' (p / a') * ((liftSL N y : SL(2, ℤ)) : Mat2))
    (h₂ : ((liftSL N x₂ : SL(2, ℤ)) : Mat2) * upM_an2 a₂ b₂ (p / a₂) =
        (σ₂ : Mat2) * upM_an2 a' b' (p / a') * ((liftSL N y : SL(2, ℤ)) : Mat2)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have inv_l : ∀ g : SL(2, ℤ), ((g⁻¹ : SL(2, ℤ)) : Mat2) * (g : Mat2) = 1 := fun g => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  set γ₁ := liftSL N x₁
  set γ₂ := liftSL N x₂
  set γy := liftSL N y
  set M' := upM_an2 a' b' (p / a')
  set ε : SL(2, ℤ) := γ₂⁻¹ * σ₂ * σ₁⁻¹ * γ₁ with hε
  have key : (ε : Mat2) * upM_an2 a₁ b₁ (p / a₁) = upM_an2 a₂ b₂ (p / a₂) := by
    have e1 : (ε : Mat2) * upM_an2 a₁ b₁ (p / a₁) =
        (γ₂⁻¹ : SL(2, ℤ)) * (σ₂ : Mat2) * ((σ₁⁻¹ : SL(2, ℤ)) : Mat2) *
          ((γ₁ : Mat2) * upM_an2 a₁ b₁ (p / a₁)) := by
      rw [hε]; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rw [e1, h₁]
    calc (γ₂⁻¹ : SL(2, ℤ)) * (σ₂ : Mat2) * ((σ₁⁻¹ : SL(2, ℤ)) : Mat2) *
            ((σ₁ : Mat2) * M' * (γy : Mat2))
        = (γ₂⁻¹ : SL(2, ℤ)) * ((σ₂ : Mat2) * M' * (γy : Mat2)) := by
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc _ ((σ₁⁻¹ : SL(2, ℤ)) : Mat2), inv_l, Matrix.mul_one]
      _ = upM_an2 a₂ b₂ (p / a₂) := by
          rw [← h₂, ← Matrix.mul_assoc, inv_l, Matrix.one_mul]
  have hpos : ∀ a, a ∣ p → 0 < a := fun a h => Nat.pos_of_dvd_of_pos h hp
  have hdpos : ∀ a, a ∣ p → 0 < p / a := fun a h => Nat.div_pos (Nat.le_of_dvd hp h) (hpos a h)
  have := hnf_unique (a₁ : ℤ) (b₁ : ℤ) ((p / a₁ : ℕ) : ℤ) (a₂ : ℤ) (b₂ : ℤ) ((p / a₂ : ℕ) : ℤ)
    (by exact_mod_cast hpos a₁ ha₁) (by exact_mod_cast hpos a₂ ha₂)
    (by exact_mod_cast hdpos a₁ ha₁) (by exact_mod_cast hdpos a₂ ha₂)
    (by positivity) (by exact_mod_cast hb₁) (by positivity) (by exact_mod_cast hb₂) ε key
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2.1⟩
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open scoped MatrixGroups ModularForm Manifold Pointwise
open CongruenceSubgroup UpperHalfPlane MeasureTheory Asymptotics Filter Set
def slT_an2 (N : ℕ) : SL(2, ℤ) := ⟨!![1, (N : ℤ); 0, 1], by simp⟩
theorem slash_exp_decay_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (γ : SL(2,ℤ)) :
   ∃ c > 0, (⇑f ∣[k] γ) =O[atImInfty] fun τ : ℍ => Real.exp (-c * τ.im) := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) with hg
  have hmem : (N : ℝ) ∈ (ConjAct.toConjAct g⁻¹ • (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have key : (ConjAct.toConjAct g⁻¹)⁻¹ • (Matrix.GeneralLinearGroup.upperRightHom (N : ℝ)) =
        Matrix.SpecialLinearGroup.mapGL ℝ (γ * (slT_an2 N) * γ⁻¹) := by
      have hT : Matrix.SpecialLinearGroup.mapGL ℝ (slT_an2 N) =
          Matrix.GeneralLinearGroup.upperRightHom (N : ℝ) := by
        ext i j
        change (((slT_an2 N : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) i j = _
        fin_cases i <;> fin_cases j <;> simp [slT_an2]
      have e : (ConjAct.toConjAct g⁻¹)⁻¹ = ConjAct.toConjAct g := by simp
      rw [e, map_mul, map_mul, hT, map_inv, ConjAct.smul_def]
      rfl
    rw [key]
    exact Subgroup.mem_map_of_mem _ (by
      rw [Gamma0_mem]
      have h1 := γ.det_coe
      rw [Matrix.det_fin_two] at h1
      have h2 : ((γ * slT_an2 N * γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
          -((N : ℤ) * (γ 1 0 : ℤ) * (γ 1 0 : ℤ)) := by
        have hs : (slT_an2 N : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (N : ℤ); 0, 1] := rfl
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hs,
          Matrix.SpecialLinearGroup.coe_inv]
        simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [h2]
      simp)
  have h := CuspFormClass.exp_decay_atImInfty (CuspForm.translate f g) hN hmem
  refine ⟨2 * Real.pi / N, by positivity, ?_⟩
  rw [hg, CuspForm.coe_translate] at h
  exact h.congr_right (fun τ => by congr 1; ring)
theorem integrableOn_ray_an2 (G : ℍ → ℂ) (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) (c : ℝ) (hc : 0 < c)
    (hdec : G =O[atImInfty] fun τ : ℍ => Real.exp (-c * τ.im)) (w : ℕ) (u : ℂ) (hu : 0 < u.im) :
    IntegrableOn (fun t : ℝ => (G ∘ ofComplex) (u + Complex.I * t) * (Complex.I * t) ^ w * Complex.I)
      (Ioi 0) := by
  have hcont : ContinuousOn (G ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.1 hG).continuousOn
  have hpath : ∀ t : ℝ, 0 ≤ t → 0 < (u + Complex.I * t).im := fun t ht => by
    simp; positivity
  set F : ℝ → ℂ := fun t => (G ∘ ofComplex) (u + Complex.I * t) * (Complex.I * t) ^ w * Complex.I with hF
  have hFc : ContinuousOn F (Ici 0) := by
    have h1 : ContinuousOn (fun t : ℝ => (G ∘ ofComplex) (u + Complex.I * t)) (Ici 0) :=
      hcont.comp (by fun_prop) (fun t ht => hpath t ht)
    exact (h1.mul (by fun_prop)).mul continuousOn_const
  have hnorm : IntegrableOn (fun t => ‖F t‖) (Ioi 0) := by
    refine integrable_of_isBigO_exp_neg (b := c / 2) (by positivity) hFc.norm ?_
    have h1 : (fun t : ℝ => (G ∘ ofComplex) (u + Complex.I * t)) =O[atTop]
        fun t : ℝ => Real.exp (-c * (u.im + t)) := by
      have ht : Tendsto (fun t : ℝ => (ofComplex (u + Complex.I * t) : ℍ)) atTop atImInfty := by
        rw [atImInfty, tendsto_comap_iff]
        refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ u.im tendsto_id)
        filter_upwards [eventually_ge_atTop 0] with t ht
        rw [Function.comp_apply, ofComplex_apply_of_im_pos (hpath t ht)]
        simp
      have := hdec.comp_tendsto ht
      refine this.congr' ?_ ?_
      · exact Eventually.of_forall fun t => rfl
      · filter_upwards [eventually_ge_atTop 0] with t ht
        rw [Function.comp_apply, ofComplex_apply_of_im_pos (hpath t ht)]
        simp
    have h2 : (fun t : ℝ => t ^ w) =O[atTop] fun t : ℝ => Real.exp (c / 2 * t) :=
      (isLittleO_pow_exp_pos_mul_atTop w (by positivity)).isBigO
    have h3 := h1.norm_left.mul h2.norm_left
    have h4 : (fun t => ‖F t‖) =ᶠ[atTop] fun t => ‖(G ∘ ofComplex) (u + Complex.I * t)‖ * ‖t ^ w‖ := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp [hF, norm_pow, abs_of_nonneg ht]
    have h5 : (fun t : ℝ => Real.exp (-c * (u.im + t)) * Real.exp (c / 2 * t)) =O[atTop]
        fun t : ℝ => Real.exp (-(c / 2) * t) := by
      refine (isBigO_const_mul_self (Real.exp (-c * u.im)) (fun t : ℝ => Real.exp (-(c / 2) * t)) atTop).congr_left ?_
      intro t
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    exact (h4.isBigO.trans (h3.trans h5))
  have hmeas : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))) :=
    (hFc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  exact Integrable.mono' hnorm hmeas (Eventually.of_forall fun t => le_rfl)
theorem mdifferentiable_slash_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (γ : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑f ∣[k] γ) := by
  rw [ModularForm.SL_slash, ← CuspForm.coe_translate f γ]
  exact (CuspForm.translate f (Matrix.SpecialLinearGroup.toGL
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ))).holo'
theorem integrableOn_famF_an2 (N : ℕ) [NeZero N] (w : ℕ) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) (u : ℂ) (hu : 0 < u.im) :
    IntegrableOn (fun t : ℝ => famF N ((w : ℤ) + 2) f x (u + Complex.I * t) *
      (Complex.I * t) ^ w * Complex.I) (Ioi 0) := by
  obtain ⟨c, hc, hdec⟩ := slash_exp_decay_an2 N ((w : ℤ) + 2) f (liftSL N x)
  refine (integrableOn_ray_an2 _ (mdifferentiable_slash_an2 N _ f _) c hc hdec w u hu).congr_fun ?_
    measurableSet_Ioi
  intro t ht
  have him : 0 < (u + Complex.I * t).im := by
    have : (0 : ℝ) < t := ht
    simp; positivity
  simp only [Function.comp_apply, famF, dite_eq_left him, ofComplex_apply_of_im_pos him]
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open scoped MatrixGroups ModularForm
open UpperHalfPlane
theorem det_map_cast_an2 (M : Mat2) : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
  simp [Matrix.det_fin_two]
open Classical in
def glM_an2 (M : Mat2) : GL (Fin 2) ℝ :=
  if h : M.det ≠ 0 then
    Matrix.GeneralLinearGroup.mkOfDetNeZero (M.map (Int.cast : ℤ → ℝ)) (by
      rw [det_map_cast_an2]
      exact_mod_cast h)
  else 1
theorem coe_glM_an2 (M : Mat2) (h : M.det ≠ 0) :
    (glM_an2 M : Matrix (Fin 2) (Fin 2) ℝ) = M.map (Int.cast : ℤ → ℝ) := by
  simp [glM_an2, h]
theorem det_glM_an2 (M : Mat2) (h : M.det ≠ 0) :
    ((Matrix.GeneralLinearGroup.det (glM_an2 M) : ℝˣ) : ℝ) = (M.det : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_glM_an2 M h, det_map_cast_an2]
theorem glM_an2_mul (A B : Mat2) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    glM_an2 (A * B) = glM_an2 A * glM_an2 B := by
  have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, coe_glM_an2 _ hAB, coe_glM_an2 _ hA, coe_glM_an2 _ hB]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem glM_an2_sl (γ : SL(2, ℤ)) :
    glM_an2 (γ : Mat2) = Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) := by
  have h : (γ : Mat2).det ≠ 0 := by simp
  ext i j
  rw [coe_glM_an2 _ h]
  rfl
theorem denom_glM_an2 (M : Mat2) (h : M.det ≠ 0) (z : ℂ) :
    denom (glM_an2 M) z = jj M z := by
  simp [denom, jj, coe_glM_an2 M h]
theorem num_glM_an2 (M : Mat2) (h : M.det ≠ 0) (z : ℂ) :
    num (glM_an2 M) z = (M 0 0 : ℂ) * z + M 0 1 := by
  simp [num, coe_glM_an2 M h]
theorem coe_smul_glM_an2 (M : Mat2) (h : 0 < M.det) (τ : ℍ) :
    ((glM_an2 M • τ : ℍ) : ℂ) = mob M τ := by
  rw [coe_smul_of_det_pos (by rw [det_glM_an2 M h.ne']; exact_mod_cast h), denom_glM_an2 M h.ne',
    num_glM_an2 M h.ne']
  rfl
theorem slash_glM_an2 (k : ℤ) (g : ℍ → ℂ) (M : Mat2) (h : 0 < M.det) (τ : ℍ) :
    (g ∣[k] glM_an2 M) τ = g (glM_an2 M • τ) * (M.det : ℂ) ^ (k - 1) * jj M τ ^ (-k) := by
  have hd : (0 : ℝ) < M.det := by exact_mod_cast h
  have hσ : σ (glM_an2 M) = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [σ, ite_eq_left (by rw [det_glM_an2 M h.ne']; exact hd)]
  rw [ModularForm.slash_apply, denom_glM_an2 M h.ne', det_glM_an2 M h.ne', abs_of_pos hd, hσ]
  simp
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane
theorem one_mem_strictPeriods_an2 (N : ℕ) :
    (1 : ℝ) ∈ ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  have hT : Matrix.SpecialLinearGroup.mapGL ℝ (slT_an2 1) =
      Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) := by
    ext i j
    change (((slT_an2 1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) i j = _
    fin_cases i <;> fin_cases j <;> simp [slT_an2]
  rw [← hT]
  refine Subgroup.mem_map_of_mem _ ?_
  rw [Gamma0_mem]
  simp [slT_an2]
theorem hecke_qexp_eigen_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (p : ℕ)
    [Fact p.Prime] (c : ℂ) (he : IsHeckeEigenformAt f p c) (z : ℍ) :
    (1 / (p : ℂ)) * ∑ b ∈ Finset.range p,
        f (ofComplex (((1 : ℕ) * (z : ℂ) + (b : ℂ)) / (p : ℂ))) +
      (p : ℂ) ^ (k - 1) * f (ofComplex ((((p : ℕ) : ℂ) * (z : ℂ) + ((0 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ))) =
      c * f z := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hF : ∀ w : ℍ, HasSum (fun n => (qExpansion 1 (⇑f)).coeff n *
      Function.Periodic.qParam 1 (w : ℂ) ^ n) (f w) :=
    fun w => ModularForm.hasSum_qExpansion f one_pos (one_mem_strictPeriods_an2 N) w
  have h1 := RamanujanPetersson.hasSum_hecke_piece (fun n => (qExpansion 1 (⇑f)).coeff n) (⇑f) hF
    1 p one_pos hp z
  have h2 := RamanujanPetersson.hasSum_hecke_piece (fun n => (qExpansion 1 (⇑f)).coeff n) (⇑f) hF
    p 1 hp one_pos z
  have h3 := (h1.mul_left (1 / (p : ℂ))).add (h2.mul_left ((p : ℂ) ^ (k - 1)))
  have h4 := (hF z).mul_left c
  have h5 : HasSum (fun n => c * ((qExpansion 1 (⇑f)).coeff n *
      Function.Periodic.qParam 1 (z : ℂ) ^ n)) ((1 / (p : ℂ)) * ∑ b ∈ Finset.range p,
        f (ofComplex (((1 : ℕ) * (z : ℂ) + (b : ℂ)) / (p : ℂ))) +
      (p : ℂ) ^ (k - 1) * ∑ b ∈ Finset.range 1,
        f (ofComplex ((((p : ℕ) : ℂ) * (z : ℂ) + (b : ℂ)) / ((1 : ℕ) : ℂ)))) := by
    refine Eq.mp (congrArg (fun F => HasSum F _) ?_) h3
    funext n
    have hn := he n
    simp only [coeff] at hn
    by_cases hpn : p ∣ n
    · simp only [hpn, ite_true, one_dvd, Nat.cast_one, one_mul, Nat.div_one] at hn ⊢
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [← mul_assoc, one_div, inv_mul_cancel₀ hp0, one_mul]
      linear_combination (Function.Periodic.qParam 1 (z : ℂ) ^ n) * hn
    · simp only [hpn, ite_false, one_dvd, ite_true, Nat.cast_one, one_mul, Nat.div_one] at hn ⊢
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [← mul_assoc, one_div, inv_mul_cancel₀ hp0, one_mul]
      linear_combination (Function.Periodic.qParam 1 (z : ℂ) ^ n) * hn
  have h6 := h5.unique h4
  simpa [Finset.sum_range_one] using h6.symm.symm
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane
def idx_an2 (p : ℕ) : Finset (Σ _ : ℕ, ℕ) := p.divisors.sigma fun a => Finset.range (p / a)
theorem det_upM_an2 (p a b : ℕ) (ha : a ∣ p) : (upM_an2 a b (p / a)).det = p := by
  rw [upM_an2, Matrix.det_fin_two_of]
  have : a * (p / a) = p := Nat.mul_div_cancel' ha
  simp only [mul_zero, sub_zero]
  exact_mod_cast this
theorem upM_an2_10 (a b d : ℕ) : upM_an2 a b d 1 0 = 0 := rfl
theorem upM_an2_11 (a b d : ℕ) : upM_an2 a b d 1 1 = (d : ℤ) := rfl
theorem upM_an2_00 (a b d : ℕ) : upM_an2 a b d 0 0 = (a : ℤ) := rfl
theorem upM_an2_01 (a b d : ℕ) : upM_an2 a b d 0 1 = (b : ℤ) := rfl
theorem jj_upM_an2 (a b d : ℕ) (z : ℂ) : jj (upM_an2 a b d) z = (d : ℂ) := by
  simp only [jj, upM_an2_10, upM_an2_11, Int.cast_zero, zero_mul, zero_add, Int.cast_natCast]
theorem slash_upM_an2 (k : ℤ) (g : ℍ → ℂ) (p a b : ℕ) (ha : a ∣ p) (hp : 0 < p) (v : ℍ) :
    (g ∣[k] glM_an2 (upM_an2 a b (p / a))) v =
      g (glM_an2 (upM_an2 a b (p / a)) • v) * (p : ℂ) ^ (k - 1) * ((p / a : ℕ) : ℂ) ^ (-k) := by
  have hd := det_upM_an2 p a b ha
  rw [slash_glM_an2 k g _ (by rw [hd]; exact_mod_cast hp), hd, jj_upM_an2]
  simp
theorem glM_smul_eq_ofComplex_an2 (M : Mat2) (h : 0 < M.det) (τ : ℍ) :
    glM_an2 M • τ = ofComplex (mob M τ) := by
  apply UpperHalfPlane.ext
  rw [coe_smul_glM_an2 M h, ofComplex_apply_of_im_pos (mob_im h τ.im_pos)]
theorem hecke_slash_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (p : ℕ)
    [Fact p.Prime] (c : ℂ) (he : IsHeckeEigenformAt f p c) (v : ℍ) :
    ∑ i ∈ idx_an2 p, (⇑f ∣[k] glM_an2 (upM_an2 i.1 i.2 (p / i.1))) v = c * f v := by
  have hpp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have H := hecke_qexp_eigen_an2 N k f p c he v
  have hdet : ∀ a, a ∣ p → ∀ b, 0 < (upM_an2 a b (p / a)).det := fun a ha b => by
    rw [det_upM_an2 p a b ha]; exact_mod_cast hpp.pos
  have hterm : ∀ a b, a ∣ p → (⇑f ∣[k] glM_an2 (upM_an2 a b (p / a))) v =
      f (ofComplex (((a : ℕ) * (v : ℂ) + (b : ℂ)) / ((p / a : ℕ) : ℂ))) * (p : ℂ) ^ (k - 1) *
        ((p / a : ℕ) : ℂ) ^ (-k) := by
    intro a b ha
    rw [slash_upM_an2 k _ p a b ha hpp.pos, glM_smul_eq_ofComplex_an2 _ (hdet a ha b)]
    simp only [mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
  have h1 : ∀ b : ℕ, (⇑f ∣[k] glM_an2 (upM_an2 1 b p)) v =
      f (ofComplex ((((1 : ℕ) : ℂ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) * (p : ℂ) ^ (k - 1) *
        (p : ℂ) ^ (-k) := by
    intro b
    have := hterm 1 b (one_dvd p)
    rwa [Nat.div_one] at this
  have h2 : (⇑f ∣[k] glM_an2 (upM_an2 p 0 1)) v =
      f (ofComplex (((p : ℂ) * (v : ℂ) + ((0 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ))) * (p : ℂ) ^ (k - 1) *
        ((1 : ℕ) : ℂ) ^ (-k) := by
    have := hterm p 0 dvd_rfl
    rwa [Nat.div_self hpp.pos] at this
  have hq : (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) = 1 / p := by
    rw [← zpow_add₀ hp0]
    have : (k - 1) + -k = -1 := by ring
    rw [this]; simp
  unfold idx_an2
  rw [Finset.sum_sigma, hpp.divisors, Finset.sum_pair hpp.one_lt.ne]
  simp only [Nat.div_one, Nat.div_self hpp.pos, Finset.range_one, Finset.sum_singleton]
  rw [← H, Finset.sum_congr rfl (fun b _ => h1 b), h2]
  have e : ∀ b : ℕ, f (ofComplex ((((1 : ℕ) : ℂ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) *
      (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) =
      1 / (p : ℂ) * f (ofComplex ((((1 : ℕ) : ℂ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) := by
    intro b; rw [mul_assoc, hq]; ring
  rw [Finset.sum_congr rfl (fun b _ => e b), ← Finset.mul_sum]
  simp only [Nat.cast_one, one_zpow, mul_one]
  ring
theorem slash_term_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k)
    (γx γy σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 N) (M M' : Mat2) (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (h : (γx : Mat2) * M = (σ : Mat2) * M' * (γy : Mat2)) :
    ((⇑f ∣[k] γx) ∣[k] glM_an2 M) = ((⇑f ∣[k] glM_an2 M') ∣[k] γy) := by
  have hdet : ∀ g : SL(2, ℤ), (g : Mat2).det ≠ 0 := fun g => by simp
  have hσ' : ⇑f ∣[k] glM_an2 (σ : Mat2) = ⇑f := by
    rw [glM_an2_sl]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hσ)
  rw [ModularForm.SL_slash f, ModularForm.SL_slash, ← glM_an2_sl, ← glM_an2_sl,
    ← SlashAction.slash_mul, ← glM_an2_mul _ _ (hdet _) hM, h, glM_an2_mul _ _ (by
      rw [Matrix.det_mul]; exact mul_ne_zero (hdet _) hM') (hdet _), glM_an2_mul _ _ (hdet _) hM',
    SlashAction.slash_mul, SlashAction.slash_mul, hσ']
theorem mem_idx_an2 (p a b : ℕ) (hp : 0 < p) : (⟨a, b⟩ : Σ _ : ℕ, ℕ) ∈ idx_an2 p ↔ a ∣ p ∧ b < p / a := by
  simp [idx_an2, Nat.mem_divisors, hp.ne']
theorem sum_slash_coset_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ) (he : IsHeckeEigenformAt f p c) (y : PVec N)
    (hy : addOrderOf y = N) (x : (Σ _ : ℕ, ℕ) → PVec N)
    (hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y) (τ : ℍ) :
    ∑ i ∈ idx_an2 p,
      ((⇑f ∣[k] liftSL N (x i)) ∣[k] glM_an2 (upM_an2 i.1 i.2 (p / i.1))) τ =
      c * (⇑f ∣[k] liftSL N y) τ := by
  have hpp : p.Prime := Fact.out
  have hmem : ∀ i ∈ idx_an2 p, i.1 ∣ p ∧ i.2 < p / i.1 := fun i hi => by
    obtain ⟨a, b⟩ := i
    exact (mem_idx_an2 p a b hpp.pos).1 hi
  have hex : ∀ i ∈ idx_an2 p, ∃ (σ : SL(2, ℤ)) (j : Σ _ : ℕ, ℕ), σ ∈ Gamma0 N ∧ j ∈ idx_an2 p ∧
      ((liftSL N (x i) : SL(2, ℤ)) : Mat2) * upM_an2 i.1 i.2 (p / i.1) =
        (σ : Mat2) * upM_an2 j.1 j.2 (p / j.1) * ((liftSL N y : SL(2, ℤ)) : Mat2) := by
    intro i hi
    obtain ⟨σ0, a', b', hσ, ha', hb', h⟩ := exists_coset_an2 N p hpN y (x i) hy (hx i hi).1 i.1 i.2
      (hmem i hi).1 (hmem i hi).2 (hx i hi).2
    exact ⟨σ0, ⟨a', b'⟩, hσ, (mem_idx_an2 p a' b' hpp.pos).2 ⟨ha', hb'⟩, h⟩
  choose! σ ψ hσ hψ hh using hex
  have hdet : ∀ a b, a ∣ p → (upM_an2 a b (p / a)).det ≠ 0 := fun a b ha => by
    rw [det_upM_an2 p a b ha]; exact_mod_cast hpp.ne_zero
  have step1 : ∀ i ∈ idx_an2 p,
      ((⇑f ∣[k] liftSL N (x i)) ∣[k] glM_an2 (upM_an2 i.1 i.2 (p / i.1))) τ =
      ((⇑f ∣[k] glM_an2 (upM_an2 (ψ i).1 (ψ i).2 (p / (ψ i).1))) ∣[k] liftSL N y) τ := by
    intro i hi
    have hj := hmem (ψ i) (hψ i hi)
    rw [slash_term_an2 N k f _ _ (σ i) (hσ i hi) _ _ (hdet _ _ (hmem i hi).1) (hdet _ _ hj.1)
      (hh i hi)]
  rw [Finset.sum_congr rfl step1]
  have hinj : Set.InjOn ψ (idx_an2 p) := by
    intro i hi j hj hij
    have hi' := hmem i hi
    have hj' := hmem j hj
    have := coset_inj_an2 N p (x i) (x j) y i.1 i.2 j.1 j.2 (ψ i).1 (ψ i).2 hi'.1 hi'.2 hj'.1 hj'.2
      hpp.pos (σ i) (σ j) (hh i hi) (by rw [hij]; exact hh j hj)
    obtain ⟨a, b⟩ := i
    obtain ⟨a₂, b₂⟩ := j
    simp only at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  have himg : (idx_an2 p).image ψ = idx_an2 p :=
    Finset.eq_of_subset_of_card_le (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact hψ i hi) (by rw [Finset.card_image_of_injOn hinj])
  rw [← Finset.sum_image (f := fun j : Σ _ : ℕ, ℕ =>
      ((⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1))) ∣[k] liftSL N y) τ) hinj, himg]
  have hsum : ∑ j ∈ idx_an2 p, ((⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1))) ∣[k] liftSL N y) τ =
      ((∑ j ∈ idx_an2 p, (⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1)))) ∣[k] liftSL N y) τ := by
    rw [SlashAction.sum_slash]
    simp [Finset.sum_apply]
  rw [hsum]
  have hfun : (∑ j ∈ idx_an2 p, (⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1)))) = c • ⇑f := by
    funext v
    rw [Finset.sum_apply, hecke_slash_an2 N k f p c he v]
    rfl
  rw [hfun, ModularForm.SL_slash, ModularForm.SL_slash, ModularForm.smul_slash]
  have hσ : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (liftSL N y))) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left]
    simp
  rw [hσ]
  rfl
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open scoped MatrixGroups
theorem algActF_eq_sum_of_subset_an2 (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg)
    (Ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) (s : Finset Mat2) (hs : ξ.coeff.support ⊆ s) :
    algActF N w ξ Ψ y z = ∑ M ∈ s, (ξ.coeff M : ℂ) * actF N w M Ψ y z := by
  unfold algActF
  refine Finset.sum_subset hs fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]
  simp
theorem algActF_add_an2 (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) (Ψ : PVec N → ℂ → ℂ)
    (y : PVec N) (z : ℂ) :
    algActF N w (ξ + η) Ψ y z = algActF N w ξ Ψ y z + algActF N w η Ψ y z := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [algActF_eq_sum_of_subset_an2 _ _ _ _ _ _ _ hs,
    algActF_eq_sum_of_subset_an2 N w ξ Ψ y z (ξ.coeff.support ∪ η.coeff.support)
      Finset.subset_union_left,
    algActF_eq_sum_of_subset_an2 N w η Ψ y z (ξ.coeff.support ∪ η.coeff.support)
      Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add]
  simp [add_mul]
theorem algActF_zero_an2 (N : ℕ) [NeZero N] (w : ℕ) (Ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    algActF N w 0 Ψ y z = 0 := by
  simp [algActF]
theorem algActF_hk_an2 (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Ψ : PVec N → ℂ → ℂ) (y : PVec N)
    (z : ℂ) : algActF N w (hk M) Ψ y z = actF N w M Ψ y z := by
  have : hk M = MonoidAlgebra.single M (1 : ℚ) := by
    simp [hk, MonoidAlgebra.of_apply]
  rw [this]
  unfold algActF
  rw [MonoidAlgebra.coeff_single]
  rw [Finsupp.support_single_ne_zero _ one_ne_zero]
  simp
theorem algActF_sum_hk_an2 {ι : Type*} (N : ℕ) [NeZero N] (w : ℕ) (s : Finset ι) (g : ι → Mat2)
    (Ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    algActF N w (∑ i ∈ s, hk (g i)) Ψ y z = ∑ i ∈ s, actF N w (g i) Ψ y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algActF_zero_an2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, algActF_add_an2, ih, algActF_hk_an2]
theorem exists_unique_row_an2 (N : ℕ) [NeZero N] (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N))
    (y : PVec N) :
    ∃ x : PVec N, rowAct N x M = y ∧ ∀ x' : PVec N, rowAct N x' M = y → x' = x := by
  have hdet : IsUnit (matN N M).det := by
    have : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
      simp only [matN]
      have := (Int.castRingHom (ZMod N)).map_det M
      simpa [RingHom.mapMatrix_apply] using this.symm
    rw [this]; exact hM
  refine ⟨Matrix.vecMul y (matN N M)⁻¹, ?_, ?_⟩
  · simp only [rowAct, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  · intro x' hx'
    simp only [rowAct] at hx'
    rw [← hx', Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
theorem addOrderOf_of_rowAct_an2 (N : ℕ) [NeZero N] (M : Mat2) (x y : PVec N)
    (hy : addOrderOf y = N) (hxy : rowAct N x M = y) : addOrderOf x = N := by
  let f : PVec N →+ PVec N :=
    { toFun := fun x => rowAct N x M
      map_zero' := by simp [rowAct]
      map_add' := fun a b => by simp [rowAct, Matrix.add_vecMul] }
  have h1 : addOrderOf x ∣ N := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    funext i
    simp
  have h2 : N ∣ addOrderOf x := by
    have e : f x = y := hxy
    have : addOrderOf (f x) ∣ addOrderOf x :=
      addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])
    rw [e, hy] at this
    exact this
  exact Nat.dvd_antisymm h1 h2
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open MeasureTheory Set
theorem eich_comp_upper_an2 (w : ℕ) (g : ℂ → ℂ) (a d : ℕ) (b : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℂ) :
    (d : ℂ) ^ w * eich w g (((a : ℂ) * z + b) / d) =
      ((a : ℂ) ^ (w + 1) / d) * eich w (fun σ => g (((a : ℂ) * σ + b) / d)) z := by
  have hr : (0 : ℝ) < (a : ℝ) / d := by positivity
  set r : ℝ := (a : ℝ) / d with hrdef
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hrC : (r : ℂ) = (a : ℂ) / d := by simp [hrdef]
  set φ : ℝ → ℂ := fun s => g (((a : ℂ) * z + b) / d + Complex.I * s) * (Complex.I * s) ^ w *
    Complex.I with hφ
  have h1 : eich w g (((a : ℂ) * z + b) / d) = ∫ s in Ioi (0 : ℝ), φ s := rfl
  have h2 := integral_comp_mul_left_Ioi φ 0 hr
  rw [mul_zero] at h2
  rw [h1, ← smul_inv_smul₀ hr.ne' (∫ s in Ioi (0 : ℝ), φ s), ← h2]
  simp only [eich]
  rw [Complex.real_smul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [hφ]
  have harg : ((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ) =
      ((a : ℂ) * (z + Complex.I * t) + b) / d := by
    push_cast; rw [hrC]; field_simp; ring
  rw [harg]
  push_cast
  rw [hrC]
  field_simp
  rw [show (a : ℂ) * Complex.I * t / d = ((a : ℂ) / d) * (Complex.I * t) by ring, mul_pow, div_pow]
  field_simp
  ring
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open MeasureTheory Set
open scoped MatrixGroups ModularForm
open CongruenceSubgroup
theorem eich_sum_an2 {ι : Type*} (w : ℕ) (s : Finset ι) (c : ι → ℂ) (g : ι → ℂ → ℂ) (z : ℂ)
    (hg : ∀ i ∈ s, IntegrableOn (fun t : ℝ => g i (z + Complex.I * t) * (Complex.I * t) ^ w *
      Complex.I) (Ioi 0)) :
    eich w (fun σ => ∑ i ∈ s, c i * g i σ) z = ∑ i ∈ s, c i * eich w (g i) z := by
  unfold eich
  have : ∀ t : ℝ, (∑ i ∈ s, c i * g i (z + Complex.I * t)) * (Complex.I * t) ^ w * Complex.I =
      ∑ i ∈ s, c i * (g i (z + Complex.I * t) * (Complex.I * t) ^ w * Complex.I) := by
    intro t
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [this]
  rw [integral_finsetSum _ (fun i hi => (hg i hi).const_mul (c i))]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
theorem eich_congr_an2 (w : ℕ) (g h : ℂ → ℂ) (z : ℂ) (hz : 0 < z.im)
    (hgh : ∀ σ : ℂ, 0 < σ.im → g σ = h σ) : eich w g z = eich w h z := by
  unfold eich
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : (0 : ℝ) < t := ht
  have him : 0 < (z + Complex.I * t).im := by simp; positivity
  simp only [hgh _ him]
theorem eich_const_mul_an2 (w : ℕ) (g : ℂ → ℂ) (c z : ℂ) :
    eich w (fun σ => c * g σ) z = c * eich w g z := by
  unfold eich
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)
theorem integrableOn_famF_scaled_an2 (N : ℕ) [NeZero N] (w : ℕ)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (x : PVec N) (a d b : ℕ) (ha : 0 < a) (hd : 0 < d)
    (z : ℂ) (hz : 0 < z.im) :
    IntegrableOn (fun t : ℝ => famF N ((w : ℤ) + 2) f x (((a : ℂ) * (z + Complex.I * t) + b) / d) *
      (Complex.I * t) ^ w * Complex.I) (Ioi 0) := by
  have hr : (0 : ℝ) < (a : ℝ) / d := by positivity
  set r : ℝ := (a : ℝ) / d with hrdef
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu : 0 < (((a : ℂ) * z + b) / d).im := by
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    positivity
  have h1 := integrableOn_famF_an2 N w f x (((a : ℂ) * z + b) / d) hu
  have h2 := (integrableOn_Ioi_comp_mul_left_iff _ 0 hr).2 (by simpa using h1)
  have h3 : IntegrableOn (fun t : ℝ => ((r : ℂ) ^ w)⁻¹ *
      (famF N ((w : ℤ) + 2) f x (((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ)) *
        (Complex.I * ((r * t : ℝ) : ℂ)) ^ w * Complex.I)) (Ioi 0) := Integrable.const_mul h2 _
  refine IntegrableOn.congr_fun h3 (fun t ht => ?_) measurableSet_Ioi
  have hrC : (r : ℂ) = (a : ℂ) / d := by simp [hrdef]
  have harg : ((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ) =
      ((a : ℂ) * (z + Complex.I * t) + b) / d := by
    push_cast; rw [hrC]; field_simp; ring
  rw [harg]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [mul_pow]
  field_simp
  simp only [mul_pow]
  ring
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open scoped MatrixGroups ModularForm
open UpperHalfPlane
theorem famF_eq_an2 (N : ℕ) (k : ℤ) (f : CuspForm (Gamma0 N) k) (x : PVec N) (u : ℂ)
    (hu : 0 < u.im) : famF N k f x u = (⇑f ∣[k] liftSL N x) ⟨u, hu⟩ := by
  simp [famF, hu]
theorem pointwise_an2 (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (c : ℂ) (he : IsHeckeEigenformAt f p c)
    (y : PVec N) (hy : addOrderOf y = N) (x : (Σ _ : ℕ, ℕ) → PVec N)
    (hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y) (σ : ℂ) (hσ : 0 < σ.im) :
    ∑ i ∈ idx_an2 p, ((i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ)) *
      famF N ((w : ℤ) + 2) f (x i) (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ)) =
      c * famF N ((w : ℤ) + 2) f y σ := by
  have hpp : p.Prime := Fact.out
  have key := sum_slash_coset_an2 N ((w : ℤ) + 2) f p hpN c he y hy x hx ⟨σ, hσ⟩
  rw [famF_eq_an2 N _ f y σ hσ, ← key]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨a, b⟩ := i
  obtain ⟨ha, hb⟩ := (mem_idx_an2 p a b hpp.pos).1 hi
  have hdet := det_upM_an2 p a b ha
  have hdpos : 0 < p / a :=
    Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)
  have hMpos : 0 < (upM_an2 a b (p / a)).det := by rw [hdet]; exact_mod_cast hpp.pos
  rw [slash_glM_an2 _ _ _ hMpos, hdet, jj_upM_an2]
  have hmob : ((glM_an2 (upM_an2 a b (p / a)) • (⟨σ, hσ⟩ : ℍ) : ℍ) : ℂ) =
      ((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ) := by
    rw [coe_smul_glM_an2 _ hMpos]
    simp only [mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
  have him : 0 < (((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ)).im := by
    rw [← hmob]; exact UpperHalfPlane.im_pos _
  rw [famF_eq_an2 N _ f _ _ him]
  have e : (⟨((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ), him⟩ : ℍ) =
      glM_an2 (upM_an2 a b (p / a)) • (⟨σ, hσ⟩ : ℍ) := UpperHalfPlane.ext hmob.symm
  rw [e]
  have hd0 : (((p / a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hpa : (p : ℂ) = (a : ℂ) * ((p / a : ℕ) : ℂ) := by
    have : a * (p / a) = p := Nat.mul_div_cancel' ha
    exact_mod_cast this.symm
  have hk : ((w : ℤ) + 2 - 1) = ((w + 1 : ℕ) : ℤ) := by push_cast; ring
  have hk2 : -((w : ℤ) + 2) = -((w + 2 : ℕ) : ℤ) := by push_cast; ring
  dsimp only
  simp only [Int.cast_natCast]
  rw [hk, hk2, zpow_natCast, zpow_neg, zpow_natCast, hpa]
  push_cast
  field_simp
  ring
theorem algActF_heckeInfty_eichFam (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (c : ℂ)
    (he : IsHeckeEigenformAt f p c) (y : PVec N) (hy : addOrderOf y = N) (z : ℂ) (hz : 0 < z.im) :
    algActF N w (heckeInfty p) (eichFam N w f) y z = c * eichFam N w f y z := by
  have hpp : p.Prime := Fact.out
  have hheckeInfty : heckeInfty p =
      ∑ i ∈ idx_an2 p, hk (upM_an2 i.1 i.2 (p / i.1)) := by
    unfold heckeInfty idx_an2
    rw [Finset.sum_sigma]
    rfl
  rw [hheckeInfty, algActF_sum_hk_an2]
  have hmem : ∀ i ∈ idx_an2 p, i.1 ∣ p ∧ i.2 < p / i.1 := fun i hi => by
    obtain ⟨a, b⟩ := i
    exact (mem_idx_an2 p a b hpp.pos).1 hi
  have hunit : IsUnit ((p : ℤ) : ZMod N) := by
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime p N).2 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpN)
  have hex : ∀ i ∈ idx_an2 p, ∃ x : PVec N, rowAct N x (upM_an2 i.1 i.2 (p / i.1)) = y ∧
      ∀ x' : PVec N, rowAct N x' (upM_an2 i.1 i.2 (p / i.1)) = y → x' = x := fun i hi =>
    exists_unique_row_an2 N _ (by rw [det_upM_an2 p _ _ (hmem i hi).1]; exact hunit) y
  choose! x hxr hxu using hex
  have hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y := fun i hi =>
    ⟨addOrderOf_of_rowAct_an2 N _ (x i) y hy (hxr i hi), hxr i hi⟩
  have hact : ∀ i ∈ idx_an2 p, actF N w (upM_an2 i.1 i.2 (p / i.1)) (eichFam N w f) y z =
      ((i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ)) *
        eich w (fun σ => famF N ((w : ℤ) + 2) f (x i)
          (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ))) z := by
    intro i hi
    obtain ⟨ha, hb⟩ := hmem i hi
    have hfilt : Finset.univ.filter (fun x' : PVec N =>
        rowAct N x' (upM_an2 i.1 i.2 (p / i.1)) = y) = {x i} := by
      ext x'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hxu i hi x', fun h => h ▸ hxr i hi⟩
    unfold actF
    rw [hfilt, Finset.sum_singleton, jj_upM_an2]
    simp only [eichFam, mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
    have := eich_comp_upper_an2 w (famF N ((w : ℤ) + 2) f (x i)) i.1 (p / i.1) (i.2 : ℤ)
      (Nat.pos_of_dvd_of_pos ha hpp.pos)
      (Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)) z
    simpa using this
  rw [Finset.sum_congr rfl hact]
  have hint : ∀ i ∈ idx_an2 p, MeasureTheory.IntegrableOn (fun t : ℝ => famF N ((w : ℤ) + 2) f (x i)
      (((i.1 : ℂ) * (z + Complex.I * t) + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ)) *
      (Complex.I * t) ^ w * Complex.I) (Set.Ioi 0) := fun i hi => by
    obtain ⟨ha, hb⟩ := hmem i hi
    exact integrableOn_famF_scaled_an2 N w f (x i) i.1 (p / i.1) i.2
      (Nat.pos_of_dvd_of_pos ha hpp.pos)
      (Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)) z hz
  rw [← eich_sum_an2 w (idx_an2 p) (fun i => (i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ))
    (fun i σ => famF N ((w : ℤ) + 2) f (x i)
      (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ))) z hint]
  rw [eich_congr_an2 w _ (fun σ => c * famF N ((w : ℤ) + 2) f y σ) z hz
    (fun σ hσ => pointwise_an2 N w p hpN f c he y hy x hx σ hσ), eich_const_mul_an2]
  rfl
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open scoped MatrixGroups ModularForm
theorem slash_eq_of_mem_Gamma0_an3 {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N) k)
    (σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 N) : (⇑f ∣[k] σ) = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq f _ ⟨σ, hσ, rfl⟩
theorem addOrderOf_unit_smul_an3 {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (y : PVec N) :
    addOrderOf (fun i => (u : ZMod N) * y i) = addOrderOf y := by
  have : (fun i => (u : ZMod N) * y i) = DistribSMul.toAddMonoidHom (PVec N) u y := by
    funext i; simp [Units.smul_def]
  rw [this]
  exact addOrderOf_injective _ (MulAction.injective u) y
theorem famF_unit_smul_an3 {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N) k)
    (u : (ZMod N)ˣ) (y : PVec N) (hy : addOrderOf y = N) :
    famF N k f (fun i => (u : ZMod N) * y i) = famF N k f y := by
  have hy' : addOrderOf (fun i => (u : ZMod N) * y i) = N := by
    rw [addOrderOf_unit_smul_an3]; exact hy
  set γ' := liftSL N (fun i => (u : ZMod N) * y i) with hγ'
  set γ := liftSL N y with hγ
  have hσ : γ' * γ⁻¹ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    have e1 := liftSL_spec_an3 N _ hy' 0
    have e2 := liftSL_spec_an3 N _ hy' 1
    have e3 := liftSL_spec_an3 N y hy 0
    have e4 := liftSL_spec_an3 N y hy 1
    rw [← hγ'] at e1 e2
    rw [← hγ] at e3 e4
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_neg]
    rw [e1, e2, e3, e4]
    ring
  have key : γ' = (γ' * γ⁻¹) * γ := by group
  have h2 : (⇑f ∣[k] γ') = ⇑f ∣[k] γ := by
    conv_lhs => rw [key]
    rw [SlashAction.slash_mul, slash_eq_of_mem_Gamma0_an3 f _ hσ]
  funext z
  unfold famF
  split_ifs with h
  · rw [← hγ', ← hγ, h2]
  · rfl
theorem eichFam_unit_smul_an3 {N : ℕ} [NeZero N] {w : ℕ} (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (u : (ZMod N)ˣ) (y : PVec N) (hy : addOrderOf y = N) :
    eichFam N w f (fun i => (u : ZMod N) * y i) = eichFam N w f y := by
  unfold eichFam
  rw [famF_unit_smul_an3 f u y hy]
theorem actF_pScal_eichFam (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (y : PVec N) (hy : addOrderOf y = N) (z : ℂ)
    (hz : 0 < z.im) :
    actF N w (pScal p) (eichFam N w f) y z = (p : ℂ) ^ w * eichFam N w f y z := by
  have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN
  set u : (ZMod N)ˣ := (ZMod.unitOfCoprime p hcop)⁻¹ with hu
  have hup : (u : ZMod N) * p = 1 := by
    have h1 := (ZMod.unitOfCoprime p hcop).inv_mul
    simpa [hu, ZMod.coe_unitOfCoprime] using h1
  have hrow : ∀ x : PVec N, rowAct N x (pScal p) = y ↔ x = fun i => (u : ZMod N) * y i := by
    intro x
    have hx : rowAct N x (pScal p) = fun i => (p : ZMod N) * x i := by
      funext i
      fin_cases i <;> simp [rowAct, matN, pScal, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        ring
    rw [hx]
    constructor
    · intro h
      funext i
      have h' := congrFun h i
      linear_combination (u : ZMod N) * h' + (-(x i)) * hup
    · intro h
      subst h
      funext i
      linear_combination (y i) * hup
  have hfib : (Finset.univ.filter fun x : PVec N => rowAct N x (pScal p) = y) =
      {fun i => (u : ZMod N) * y i} := by
    ext x; simp [hrow]
  have hjj : jj (pScal p) z = p := by simp [jj, pScal]
  have hmob : mob (pScal p) z = z := by
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    unfold mob
    rw [hjj]
    simp [pScal]
    field_simp
  unfold actF
  rw [hfib, Finset.sum_singleton, hjj, hmob, eichFam_unit_smul_an3 f u y hy]
end RamanujanPeterssonGeneral
end
end
