import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkSpace
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DworkFrobeniusOp.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork

open Filter Topology
open scoped BigOperators NNReal

section RadiiAndTate

variable {p : ℕ} [Fact p.Prime]

lemma dworkB_le_p_mul_dworkC : dworkB p ≤ (p : ℝ) * dworkC p := by
  linarith [dworkB_add_quarter_le_p_mul_dworkC (p := p)]

lemma dworkC_le_p_mul_dworkC : dworkC p ≤ (p : ℝ) * dworkC p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  nlinarith [dworkC_pos (p := p)]

lemma rho_lt_p_div_sub_one {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) :
    ρ < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact hρ.trans (div_lt_div_of_pos_right hp1 (by linarith))

lemma p_mul_rho_lt_p_div_sub_one {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) :
    (p : ℝ) * ρ < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h := mul_lt_mul_of_pos_left hρ hp_pos
  rwa [mul_one_div] at h

lemma one_lt_dworkRadius {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    1 < (dworkRadius p n ρ).1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [dworkRadius_val]
  exact Real.one_lt_rpow hp1 (mul_pos (Nat.cast_pos.mpr hn) hρ)

lemma dworkRadius_mul (k n : ℕ) (ρ : ℝ) :
    (dworkRadius p n ((k : ℝ) * ρ)).1 = (PosReal.pow (dworkRadius p n ρ) k).1 := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  simp only [dworkRadius_val, PosReal.pow_val, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  congr 1; ring

end RadiiAndTate

section RadiiQ

lemma one_lt_dworkRadius_dworkC (p m : ℕ) [Fact p.Prime] :
    1 < (dworkRadius p (m + 1) (dworkC p)).1 :=
  one_lt_dworkRadius (Nat.succ_pos m) dworkC_pos

lemma dworkRadius_pow_dworkC_le (p m : ℕ) [Fact p.Prime] :
    (PosReal.pow (dworkRadius p (m + 1) (dworkC p)) p).1 ≤
      (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)).1 :=
  le_of_eq (dworkRadius_mul p (m + 1) (dworkC p)).symm

lemma dworkRadius_dworkC_le_pow (p m : ℕ) [Fact p.Prime] :
    (dworkRadius p (m + 1) (dworkC p)).1 ≤
      (PosReal.pow (dworkRadius p (m + 1) (dworkC p)) p).1 := by
  rw [PosReal.pow_val]
  exact le_self_pow₀ (one_lt_dworkRadius_dworkC p m).le (Fact.out : p.Prime).ne_zero

def dworkCQ (p : ℕ) : ℕ → ℝ
  | 0 => dworkC p
  | 1 => dworkC p
  | d + 2 => dworkC p / (p : ℝ) ^ (d + 1)

def dworkRadiusQ (p : ℕ) [Fact p.Prime] (m d : ℕ) : PosReal :=
  dworkRadius p (m + 1) (dworkCQ p d)

@[simp] lemma dworkCQ_zero (p : ℕ) : dworkCQ p 0 = dworkC p := rfl

@[simp] lemma dworkCQ_one (p : ℕ) : dworkCQ p 1 = dworkC p := rfl

@[simp] lemma dworkRadiusQ_one (p m : ℕ) [Fact p.Prime] :
    dworkRadiusQ p m 1 = dworkRadius p (m + 1) (dworkC p) := rfl

lemma dworkCQ_succ_eq (p d : ℕ) : dworkCQ p (d + 1) = dworkC p / (p : ℝ) ^ d := by
  cases d <;> simp [dworkCQ]

lemma dworkCQ_pos (p d : ℕ) [Fact p.Prime] : 0 < dworkCQ p d := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  cases d with
  | zero => exact dworkC_pos
  | succ d => rw [dworkCQ_succ_eq]; exact div_pos dworkC_pos (pow_pos hp d)

lemma dworkCQ_le_dworkC (p d : ℕ) [Fact p.Prime] : dworkCQ p d ≤ dworkC p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  cases d with
  | zero => exact le_rfl
  | succ d => rw [dworkCQ_succ_eq]; exact div_le_self dworkC_pos.le (one_le_pow₀ hp1)

lemma dworkCQ_lt_inv_sub_one (p d : ℕ) [Fact p.Prime] : dworkCQ p d < 1 / ((p : ℝ) - 1) :=
  (dworkCQ_le_dworkC p d).trans_lt dworkC_lt_inv_sub_one

lemma dworkCQ_le_p_mul_dworkC (p d : ℕ) [Fact p.Prime] : dworkCQ p d ≤ (p : ℝ) * dworkC p :=
  (dworkCQ_le_dworkC p d).trans dworkC_le_p_mul_dworkC

lemma one_lt_dworkRadiusQ (p m d : ℕ) [Fact p.Prime] : 1 < (dworkRadiusQ p m d).1 :=
  one_lt_dworkRadius (Nat.succ_pos m) (dworkCQ_pos p d)

lemma p_mul_dworkCQ_succ (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    (p : ℝ) * dworkCQ p (d + 1) = dworkCQ p d := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [dworkCQ_succ_eq, dworkCQ_succ_eq, pow_succ]; field_simp [hp]

lemma pow_mul_dworkCQ (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    ((p ^ d : ℕ) : ℝ) * dworkCQ p d = (p : ℝ) * dworkC p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [dworkCQ_succ_eq, Nat.cast_pow, pow_succ]; field_simp [hp]

lemma pow_mul_dworkCQ_add (p : ℕ) [Fact p.Prime] {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) :
    ((p ^ d₂ : ℕ) : ℝ) * dworkCQ p (d₁ + d₂) = dworkCQ p d₁ := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁ ≠ 0)
  rw [show k + 1 + d₂ = (k + d₂) + 1 by omega, dworkCQ_succ_eq, dworkCQ_succ_eq, Nat.cast_pow,
    pow_add]
  field_simp [hp]

lemma dworkCQ_antitone (p : ℕ) [Fact p.Prime] {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (h : d₁ ≤ d₂) :
    dworkCQ p d₂ ≤ dworkCQ p d₁ := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁ ≠ 0)
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
  rw [dworkCQ_succ_eq, dworkCQ_succ_eq]
  exact div_le_div_of_nonneg_left dworkC_pos.le (pow_pos (zero_lt_one.trans_le hp1) k₁)
    (pow_le_pow_right₀ hp1 (by omega))

lemma dworkRadiusQ_pow_eq (p m : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    (PosReal.pow (dworkRadiusQ p m d) (p ^ d)).1 =
      (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)).1 := by
  rw [dworkRadiusQ, ← dworkRadius_mul, pow_mul_dworkCQ p hd]

lemma dworkRadiusQ_pow_le (p m : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    (PosReal.pow (dworkRadiusQ p m d) (p ^ d)).1 ≤
      (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)).1 :=
  le_of_eq (dworkRadiusQ_pow_eq p m hd)

lemma dworkRadiusQ_succ_pow_le (p m : ℕ) [Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    (PosReal.pow (dworkRadiusQ p m (d + 1)) p).1 ≤ (dworkRadiusQ p m d).1 := by
  rw [dworkRadiusQ, dworkRadiusQ, ← dworkRadius_mul, p_mul_dworkCQ_succ p hd]

lemma dworkRadiusQ_add_pow_le (p m : ℕ) [Fact p.Prime] {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) :
    (PosReal.pow (dworkRadiusQ p m (d₁ + d₂)) (p ^ d₂)).1 ≤ (dworkRadiusQ p m d₁).1 := by
  rw [dworkRadiusQ, dworkRadiusQ, ← dworkRadius_mul, pow_mul_dworkCQ_add p hd₁]

lemma dworkRadiusQ_le_one (p m d : ℕ) [Fact p.Prime] :
    (dworkRadiusQ p m d).1 ≤ (dworkRadius p (m + 1) (dworkC p)).1 :=
  dworkRadius_mono (p := p) (dworkCQ_le_dworkC p d)

lemma dworkRadiusQ_le_p_mul_dworkC (p m d : ℕ) [Fact p.Prime] :
    (dworkRadiusQ p m d).1 ≤ (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)).1 :=
  dworkRadius_mono (p := p) (dworkCQ_le_p_mul_dworkC p d)

lemma dworkRadiusQ_antitone (p m : ℕ) [Fact p.Prime] {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (h : d₁ ≤ d₂) :
    (dworkRadiusQ p m d₂).1 ≤ (dworkRadiusQ p m d₁).1 :=
  dworkRadius_mono (p := p) (dworkCQ_antitone p h1 h)

end RadiiQ

section TateOps

variable {p : ℕ} [Fact p.Prime]

def tateFrobRes {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k) (h : (PosReal.pow r₁ k).1 ≤ r₂.1) :
    TateDisk p r₂ →ₐ[ℂ_[p]] TateDisk p r₁ :=
  (TateDisk.frob k hk).comp (TateDisk.restrict h)

@[simp] lemma coeff_tateFrobRes {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k)
    (h : (PosReal.pow r₁ k).1 ≤ r₂.1) (f : TateDisk p r₂) (n : ℕ) :
    (tateFrobRes k hk h f).coeff n = if k ∣ n then f.coeff (n / k) else 0 := rfl

lemma evalZero_tateFrobRes {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k)
    (h : (PosReal.pow r₁ k).1 ≤ r₂.1) (f : TateDisk p r₂) :
    TateDisk.evalZero (tateFrobRes k hk h f) = TateDisk.evalZero f := by
  simp [TateDisk.evalZero_apply]

lemma eval_tateFrobRes {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k)
    (h : (PosReal.pow r₁ k).1 ≤ r₂.1) (z : ℂ_[p]) (hz : ‖z‖ ≤ r₁.1) (f : TateDisk p r₂) :
    TateDisk.eval z hz (tateFrobRes k hk h f) =
      TateDisk.eval (z ^ k)
        ((show ‖z ^ k‖ ≤ (PosReal.pow r₁ k).1 by
          rw [norm_pow, PosReal.pow_val]; exact pow_le_pow_left₀ (norm_nonneg z) hz k).trans h)
        f := by
  change ∑' n : ℕ, (tateFrobRes k hk h f).coeff n * z ^ n = ∑' q : ℕ, f.coeff q * (z ^ k) ^ q
  have hinj : Function.Injective (fun q : ℕ => k * q) :=
    fun _ _ hab => Nat.eq_of_mul_eq_mul_left hk hab
  rw [← hinj.tsum_eq (f := fun n : ℕ => (tateFrobRes k hk h f).coeff n * z ^ n)]
  · congr 1; ext q
    simp [coeff_tateFrobRes, Nat.mul_div_cancel_left q hk, pow_mul]
  · intro n hn
    by_cases hd : k ∣ n
    · obtain ⟨q, rfl⟩ := hd; exact ⟨q, rfl⟩
    · simp [coeff_tateFrobRes, hd] at hn

lemma D_tateFrobRes {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k)
    (h : (PosReal.pow r₁ k).1 ≤ r₂.1) (f : TateDisk p r₂) :
    TateDisk.D (tateFrobRes k hk h f) = (k : ℂ_[p]) • tateFrobRes k hk h (TateDisk.D f) := by
  apply TateDisk.ext; intro n; simp only [TateDisk.coeff_D, coeff_tateFrobRes, TateDisk.coeff_smul]
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd; rw [Nat.mul_div_cancel_left q hk, Nat.cast_mul]; ring
  · simp

lemma tateFrobRes_T {r₁ r₂ : PosReal} (k : ℕ) (hk : 0 < k) (h : (PosReal.pow r₁ k).1 ≤ r₂.1) :
    tateFrobRes k hk h (TateDisk.T : TateDisk p r₂) = (TateDisk.T : TateDisk p r₁) ^ k := by
  have hT : TateDisk.restrict h (TateDisk.T : TateDisk p r₂) = TateDisk.T :=
    TateDisk.ext fun _ => rfl
  rw [tateFrobRes, AlgHom.comp_apply, hT, TateDisk.frob_T]

lemma tateFrobRes_comp {r₁ r₂ r₃ : PosReal} {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁₂ : (PosReal.pow r₁ k₁).1 ≤ r₂.1) (h₂₃ : (PosReal.pow r₂ k₂).1 ≤ r₃.1)
    (h₁₃ : (PosReal.pow r₁ (k₁ * k₂)).1 ≤ r₃.1) (f : TateDisk p r₃) :
    tateFrobRes k₁ hk₁ h₁₂ (tateFrobRes k₂ hk₂ h₂₃ f) =
      tateFrobRes (k₁ * k₂) (Nat.mul_pos hk₁ hk₂) h₁₃ f := by
  apply TateDisk.ext; intro n; simp only [coeff_tateFrobRes]
  by_cases h12 : k₁ * k₂ ∣ n
  · obtain ⟨q, rfl⟩ := h12
    have hd1 : k₁ ∣ k₁ * k₂ * q := ⟨k₂ * q, by ring⟩
    have hdiv1 : k₁ * k₂ * q / k₁ = k₂ * q := by rw [mul_assoc, Nat.mul_div_cancel_left _ hk₁]
    simp [hd1, hdiv1, Nat.mul_div_cancel_left q hk₂,
      Nat.mul_div_cancel_left q (Nat.mul_pos hk₁ hk₂)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h12)]
    split_ifs with hd1 hd2
    · exfalso; apply h12
      obtain ⟨a, ha⟩ := hd1; rw [ha, Nat.mul_div_cancel_left a hk₁] at hd2
      obtain ⟨b, rfl⟩ := hd2; exact ⟨b, by rw [ha, mul_assoc]⟩
    · rfl
    · rfl

def tateUShift {r : PosReal} (k : ℕ) (hk : 0 < k) (u : ℕ) :
    TateDisk p r →L[ℂ_[p]] TateDisk p (PosReal.pow r k) :=
  LinearMap.mkContinuous
    { toFun := fun f => TateDisk.ofFun (fun n => f.coeff (k * n + u)) <| by
        have hmul : Tendsto (fun n : ℕ => k * n + u) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn =>
            hn.trans ((Nat.le_mul_of_pos_left n hk).trans (Nat.le_add_right _ u))⟩
        have hpos : (0 : ℝ) < r.1 ^ u := pow_pos r.2 u
        have h := ((TateDisk.tendsto_coeff_zero f).comp hmul).mul_const (r.1 ^ u)⁻¹
        rw [zero_mul] at h
        refine h.congr fun n => ?_
        simp only [Function.comp_apply, PosReal.pow_val, pow_add, pow_mul]
        field_simp [hpos.ne']
      map_add' := fun _ _ => TateDisk.ext fun _ => rfl
      map_smul' := fun _ _ => TateDisk.ext fun _ => rfl }
    (r.1 ^ u)⁻¹
    fun f => (TateDisk.norm_le_iff
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg r.2.le u)) (norm_nonneg f))).mpr fun n => by
      change ‖f.coeff (k * n + u)‖ * (r.1 ^ k) ^ n ≤ (r.1 ^ u)⁻¹ * ‖f‖
      have hpos : 0 < r.1 ^ u := pow_pos r.2 u
      have h := TateDisk.term_le_norm f (k * n + u)
      rw [pow_add, pow_mul] at h
      calc ‖f.coeff (k * n + u)‖ * (r.1 ^ k) ^ n
          = (r.1 ^ u)⁻¹ * (‖f.coeff (k * n + u)‖ * ((r.1 ^ k) ^ n * r.1 ^ u)) := by
            field_simp [hpos.ne']
        _ ≤ (r.1 ^ u)⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)

@[simp] lemma coeff_tateUShift {r : PosReal} (k : ℕ) (hk : 0 < k) (u : ℕ)
    (f : TateDisk p r) (n : ℕ) :
    (tateUShift k hk u f).coeff n = f.coeff (k * n + u) := rfl

lemma tateDisk_eq_sum_frob_tateUShift {r : PosReal} (k : ℕ) (hk : 0 < k) (a : TateDisk p r) :
    a = ∑ u : Fin k, TateDisk.T ^ u.1 * TateDisk.frob k hk (tateUShift k hk u.1 a) := by
  apply TateDisk.ext; intro n; rw [TateDisk.coeff_sum]
  let u₀ : Fin k := ⟨n % k, Nat.mod_lt n hk⟩
  rw [Finset.sum_eq_single u₀]
  · rw [TateDisk.coeff_mul, Finset.sum_eq_single (u₀.1, n - u₀.1)]
    · have hdiv : n - u₀.1 = k * (n / k) := by
        have := Nat.div_add_mod n k; dsimp only [u₀]; omega
      simp [TateDisk.coeff_T_pow, TateDisk.coeff_frob, hdiv, Nat.mul_div_cancel_left _ hk,
        u₀, Nat.div_add_mod n k]
    · intro kl hkl hne
      have hsum := Finset.mem_antidiagonal.mp hkl
      have hne1 : kl.1 ≠ u₀.1 := fun h1 => hne (Prod.ext h1 (by dsimp; omega))
      simp [TateDisk.coeff_T_pow, hne1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (Nat.mod_le n k))) hnot
  · intro u _ hu
    rw [TateDisk.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl => ?_
    have hsum := Finset.mem_antidiagonal.mp hkl
    by_cases h1 : kl.1 = u.1
    · rw [TateDisk.coeff_frob]; split_ifs with hd
      · exfalso; apply hu; apply Fin.ext; dsimp only [u₀]
        obtain ⟨q, hq⟩ := hd
        have hneq : n = u.1 + k * q := by omega
        rw [hneq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.2]
      · simp
    · simp [TateDisk.coeff_T_pow, h1]
  · exact fun hnot => absurd (Finset.mem_univ u₀) hnot

lemma sum_T_pow_mul_frob_conv {r : PosReal} (k : ℕ) (hk : 0 < k)
    (a : TateDisk p r) (c : Fin k → TateDisk p (PosReal.pow r k)) :
    (∑ u : Fin k, TateDisk.T ^ u.1 * TateDisk.frob k hk (tateUShift k hk u.1 a)) *
      (∑ v : Fin k, TateDisk.T ^ v.1 * TateDisk.frob k hk (c v)) =
    ∑ w : Fin k, TateDisk.T ^ w.1 * TateDisk.frob k hk
      (∑ u : Fin k,
        if h : u.1 ≤ w.1 then
          tateUShift k hk u.1 a * c ⟨w.1 - u.1, by omega⟩
        else
          TateDisk.T * tateUShift k hk u.1 a * c ⟨k + w.1 - u.1, by omega⟩) := by
  have hrhs : ∀ w : Fin k,
      TateDisk.T ^ w.1 * TateDisk.frob k hk
        (∑ u : Fin k,
          if h : u.1 ≤ w.1 then
            tateUShift k hk u.1 a * c ⟨w.1 - u.1, by omega⟩
          else
            TateDisk.T * tateUShift k hk u.1 a * c ⟨k + w.1 - u.1, by omega⟩) =
      ∑ u : Fin k,
        if h : u.1 ≤ w.1 then
          TateDisk.T ^ w.1 * TateDisk.frob k hk (tateUShift k hk u.1 a * c ⟨w.1 - u.1, by omega⟩)
        else
          TateDisk.T ^ (w.1 + k) *
            TateDisk.frob k hk (tateUShift k hk u.1 a * c ⟨k + w.1 - u.1, by omega⟩) := by
    intro w; rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with h
    · rfl
    · simp only [map_mul, TateDisk.frob_T, pow_add]; ring
  simp_rw [hrhs]; rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_nbij'
    (fun v : Fin k => ⟨(u.1 + v.1) % k, Nat.mod_lt _ hk⟩)
    (fun w : Fin k =>
      if h : u.1 ≤ w.1 then ⟨w.1 - u.1, by have := w.2; omega⟩
      else ⟨k + w.1 - u.1, by have := u.2; have := w.2; omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro v _
    have hu := u.2; have hv := v.2
    by_cases hlt : u.1 + v.1 < k
    · have hm : (u.1 + v.1) % k = u.1 + v.1 := Nat.mod_eq_of_lt hlt
      have hle : u.1 ≤ (u.1 + v.1) % k := by omega
      simp only [hle, ↓reduceDIte]; apply Fin.ext; dsimp; omega
    · have hm : (u.1 + v.1) % k = u.1 + v.1 - k :=
        calc (u.1 + v.1) % k = (k + (u.1 + v.1 - k)) % k := by congr 1; omega
          _ = (u.1 + v.1 - k) % k := Nat.add_mod_left _ _
          _ = u.1 + v.1 - k := Nat.mod_eq_of_lt (by omega)
      have hnot : ¬ u.1 ≤ (u.1 + v.1) % k := by omega
      simp only [hnot, ↓reduceDIte]; apply Fin.ext; dsimp; omega
  · intro w _
    have hu := u.2; have hw := w.2
    by_cases hle : u.1 ≤ w.1
    · simp only [hle, ↓reduceDIte]; apply Fin.ext; dsimp
      rw [Nat.add_sub_of_le hle, Nat.mod_eq_of_lt hw]
    · simp only [hle, ↓reduceDIte]; apply Fin.ext; dsimp
      rw [show u.1 + (k + w.1 - u.1) = k + w.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hw]
  · intro v _
    have hu := u.2; have hv := v.2
    by_cases hlt : u.1 + v.1 < k
    · have hm : (u.1 + v.1) % k = u.1 + v.1 := Nat.mod_eq_of_lt hlt
      have hle : u.1 ≤ (u.1 + v.1) % k := by omega
      dsimp only; simp only [hle, ↓reduceDIte]
      have hv' : (⟨(u.1 + v.1) % k - u.1, by omega⟩ : Fin k) = v := Fin.ext (by dsimp; omega)
      rw [hv', hm, pow_add, map_mul]; ring
    · have hm : (u.1 + v.1) % k = u.1 + v.1 - k :=
        calc (u.1 + v.1) % k = (k + (u.1 + v.1 - k)) % k := by congr 1; omega
          _ = (u.1 + v.1 - k) % k := Nat.add_mod_left _ _
          _ = u.1 + v.1 - k := Nat.mod_eq_of_lt (by omega)
      have hnot : ¬ u.1 ≤ (u.1 + v.1) % k := by omega
      dsimp only; simp only [hnot, ↓reduceDIte]
      have hv' : (⟨k + (u.1 + v.1) % k - u.1, by omega⟩ : Fin k) = v := Fin.ext (by dsimp; omega)
      rw [hv', show (u.1 + v.1) % k + k = u.1 + v.1 by omega, pow_add, map_mul]; ring

end TateOps

section MultivariateOperators

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : ℝ}

private lemma dworkWeight_mul_pi (k : ℕ) (v : Fin n → ℕ) :
    (dworkWeight p n ρ (fun j => k * v j)).1 = (dworkWeight p n ((k : ℝ) * ρ) v).1 := by
  simp only [dworkWeight_val, Nat.cast_mul, ← Finset.mul_sum]; congr 1; ring

private lemma dworkWeight_mul_add_const (k r : ℕ) (v : Fin n → ℕ) :
    (dworkWeight p n ρ (fun j => k * v j + r)).1 =
      (dworkWeight p n ((k : ℝ) * ρ) v).1 * (dworkRadius p n ρ).1 ^ r := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  simp only [dworkWeight_val, dworkRadius_val, Nat.cast_add, Nat.cast_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  congr 1; ring

def dworkFrob (k : ℕ) (hk : 0 < k) :
    DworkSpace p n ((k : ℝ) * ρ) →ₐ[ℂ_[p]] DworkSpace p n ρ where
  toFun f := DworkSpace.ofFun
    (fun v => if ∀ j, k ∣ v j then f.coeff (fun j => v j / k) else 0) <| by
      classical
      rw [Metric.tendsto_nhds]; intro ε hε
      have hfin := WeightedC0.finite_ge_of_tendsto_zero f.toWeighted hε
      set S : Finset (Fin n → ℕ) := hfin.toFinset.image fun w j => k * w j
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (dworkWeight p n ρ v).2.le)]
      split_ifs with hdiv
      · set w : Fin n → ℕ := fun j => v j / k
        have hvw : v = fun j => k * w j := funext fun j => (Nat.mul_div_cancel' (hdiv j)).symm
        have hnot : w ∉ hfin.toFinset := fun hm =>
          hv (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hm, hvw.symm⟩))
        have hlt : ‖f.coeff w‖ * (dworkWeight p n ((k : ℝ) * ρ) w).1 < ε :=
          lt_of_not_ge fun hge => hnot (hfin.mem_toFinset.mpr hge)
        rwa [hvw, dworkWeight_mul_pi]
      · simpa using hε
  map_one' := DworkSpace.ext fun v => by
    simp only [DworkSpace.coeff_ofFun, DworkSpace.coeff_one]
    by_cases hv : v = 0
    · subst hv; simp [Pi.zero_def]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
      split_ifs with hdiv h0
      · exfalso; apply hv; ext j
        have := congr_fun h0 j; dsimp at this
        rw [← Nat.mul_div_cancel' (hdiv j), this, mul_zero]; rfl
      · rfl
      · rfl
  map_mul' f g := DworkSpace.ext fun v => by
    simp only [DworkSpace.coeff_ofFun, DworkSpace.coeff_mul]
    split_ifs with hdiv
    · set w : Fin n → ℕ := fun j => v j / k
      have hvw : v = fun j => k * w j := funext fun j => (Nat.mul_div_cancel' (hdiv j)).symm
      symm
      rw [← Finset.sum_filter_of_ne (p := fun u : Fin n → ℕ => ∀ j, k ∣ u j)]
      · refine Finset.sum_nbij' (fun u j => u j / k) (fun z j => k * z j) ?_ ?_ ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter, mem_multiIic] at hu ⊢
          exact fun j => Nat.div_le_div_right (hu.1 j)
        · intro z hz; simp only [Finset.mem_filter, mem_multiIic] at hz ⊢
          exact ⟨fun j => by rw [hvw]; exact Nat.mul_le_mul_left k (hz j),
            fun j => dvd_mul_right k (z j)⟩
        · intro u hu; exact funext fun j => Nat.mul_div_cancel' ((Finset.mem_filter.mp hu).2 j)
        · intro z _; exact funext fun j => Nat.mul_div_cancel_left (z j) hk
        · intro u hu
          simp only [Finset.mem_filter, mem_multiIic] at hu
          have hsub_div : ∀ j, k ∣ v j - u j := fun j => Nat.dvd_sub (hdiv j) (hu.2 j)
          have hsub_eq : (fun j => (v j - u j) / k) = w - fun j => u j / k := funext fun j => by
            have h1 := Nat.mul_div_cancel' (hdiv j)
            have h2 := Nat.mul_div_cancel' (hu.2 j)
            have h3 := Nat.mul_div_cancel' (hsub_div j)
            exact Nat.eq_of_mul_eq_mul_left hk (by rw [h3, Pi.sub_apply, Nat.mul_sub, h1, h2])
          simp [hu.2, hsub_div, hsub_eq]
      · intro u _ hne; by_contra hnd; exact hne (by simp [hnd])
    · symm; refine Finset.sum_eq_zero fun u hu => ?_
      split_ifs with h1 h2
      · exfalso; apply hdiv; intro j
        exact Nat.add_sub_of_le (mem_multiIic.mp hu j) ▸ dvd_add (h1 j) (h2 j)
      · simp
      · simp
      · simp
  map_zero' := DworkSpace.ext fun _ => by simp
  map_add' _ _ := DworkSpace.ext fun _ => by
    simp only [DworkSpace.coeff_ofFun, DworkSpace.coeff_add]; split_ifs <;> simp
  commutes' c := DworkSpace.ext fun v => by
    simp only [DworkSpace.coeff_ofFun, DworkSpace.coeff_algebraMap]
    by_cases hv : v = 0
    · subst hv; simp [Pi.zero_def]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
      split_ifs with hdiv h0
      · exfalso; apply hv; ext j
        have := congr_fun h0 j; dsimp at this
        rw [← Nat.mul_div_cancel' (hdiv j), this, mul_zero]; rfl
      · rfl
      · rfl

@[simp] lemma coeff_dworkFrob (k : ℕ) (hk : 0 < k) (f : DworkSpace p n ((k : ℝ) * ρ))
    (v : Fin n → ℕ) :
    (dworkFrob k hk f).coeff v = if ∀ j, k ∣ v j then f.coeff (fun j => v j / k) else 0 := rfl

lemma norm_dworkFrob (k : ℕ) (hk : 0 < k) (f : DworkSpace p n ((k : ℝ) * ρ)) :
    ‖dworkFrob k hk f‖ = ‖f‖ :=
  le_antisymm ((DworkSpace.norm_le_iff (norm_nonneg f)).mpr fun v => by
    simp only [coeff_dworkFrob]; split_ifs with hdiv
    · set w : Fin n → ℕ := fun j => v j / k
      have hvw : v = fun j => k * w j := funext fun j => (Nat.mul_div_cancel' (hdiv j)).symm
      rw [hvw, dworkWeight_mul_pi]; exact DworkSpace.term_le_norm f w
    · simp [norm_nonneg f])
    ((DworkSpace.norm_le_iff (norm_nonneg _)).mpr fun w => by
      have h := DworkSpace.term_le_norm (dworkFrob k hk f) (fun j => k * w j)
      have hdiv : ∀ j, k ∣ k * w j := fun j => dvd_mul_right k (w j)
      have hsimp : (fun j => k * w j / k) = w := funext fun j => Nat.mul_div_cancel_left (w j) hk
      rw [coeff_dworkFrob, ite_eq_left_iff.mpr (fun hn => absurd hdiv hn), hsimp,
        dworkWeight_mul_pi] at h
      exact h)

lemma dworkFrob_ofTateDisk [NeZero n] (k : ℕ) (hk : 0 < k)
    (a : TateDisk p (dworkRadius p n ((k : ℝ) * ρ))) :
    dworkFrob k hk (DworkSpace.ofTateDisk a) =
      DworkSpace.ofTateDisk (tateFrobRes k hk (le_of_eq (dworkRadius_mul k n ρ).symm) a) := by
  apply DworkSpace.ext; intro v; simp only [coeff_dworkFrob, DworkSpace.coeff_ofTateDisk, coeff_tateFrobRes]
  by_cases hc : ∀ j, v j = v 0
  · by_cases hd0 : k ∣ v 0
    · have hd : ∀ j, k ∣ v j := fun j => hc j ▸ hd0
      simp [hc, hd]
    · simp [hc, hd0]
  · simp only [hc, ↓reduceIte]
    split_ifs with hd hq
    · exfalso; apply hc; intro j
      rw [← Nat.mul_div_cancel' (hd j), hq j, Nat.mul_div_cancel' (hd 0)]
    · rfl
    · rfl

lemma eval_dworkFrob (k : ℕ) (hk : 0 < k) (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ)
    (f : DworkSpace p n ((k : ℝ) * ρ)) :
    DworkSpace.eval x hx (dworkFrob k hk f) =
      DworkSpace.eval (fun j => x j ^ k) (fun j => by
        have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
        rw [norm_pow, mul_comm, Real.rpow_mul hp.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (norm_nonneg _) (hx j) k) f := by
  change ∑' v : Fin n → ℕ, (dworkFrob k hk f).coeff v * ∏ j, x j ^ v j =
    ∑' w : Fin n → ℕ, f.coeff w * ∏ j, (x j ^ k) ^ w j
  have hinj : Function.Injective (fun w : Fin n → ℕ => fun j => k * w j) :=
    fun _ _ h => funext fun j => Nat.eq_of_mul_eq_mul_left hk (congr_fun h j)
  rw [← hinj.tsum_eq (f := fun v : Fin n → ℕ => (dworkFrob k hk f).coeff v * ∏ j, x j ^ v j)]
  · congr 1; ext w
    have hdiv : ∀ j, k ∣ k * w j := fun j => dvd_mul_right k (w j)
    have hq : (fun j => k * w j / k) = w := funext fun j => Nat.mul_div_cancel_left (w j) hk
    simp [coeff_dworkFrob, hdiv, hq, pow_mul]
  · intro v hv
    by_cases hdiv : ∀ j, k ∣ v j
    · exact ⟨fun j => v j / k, funext fun j => Nat.mul_div_cancel' (hdiv j)⟩
    · simp [coeff_dworkFrob, hdiv] at hv

set_option maxHeartbeats 4000000 in
def dworkUpShift (k : ℕ) (hk : 0 < k) (r : ℕ) :
    DworkSpace p n ρ →L[ℂ_[p]] DworkSpace p n ((k : ℝ) * ρ) :=
  LinearMap.mkContinuous
    { toFun := fun f => DworkSpace.ofFun (fun v => f.coeff (fun j => k * v j + r)) <| by
        have hinj : Function.Injective (fun v : Fin n → ℕ => fun j => k * v j + r) :=
          fun _ _ h => funext fun j =>
            Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel (congr_fun h j))
        have hpos : (0 : ℝ) < (dworkRadius p n ρ).1 ^ r := pow_pos (dworkRadius p n ρ).2 r
        have h := ((DworkSpace.tendsto_coeff_zero f).comp hinj.tendsto_cofinite).mul_const
          ((dworkRadius p n ρ).1 ^ r)⁻¹
        rw [zero_mul] at h
        refine h.congr fun v => ?_
        simp only [Function.comp_apply, dworkWeight_mul_add_const]; field_simp [hpos.ne']
      map_add' := fun _ _ => DworkSpace.ext fun _ => rfl
      map_smul' := fun _ _ => DworkSpace.ext fun _ => rfl }
    ((dworkRadius p n ρ).1 ^ r)⁻¹
    fun f => (DworkSpace.norm_le_iff
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg (dworkRadius p n ρ).2.le r)) (norm_nonneg f))).mpr
      fun v => by
      change ‖f.coeff (fun j => k * v j + r)‖ * (dworkWeight p n ((k : ℝ) * ρ) v).1 ≤ _
      have hpos : 0 < (dworkRadius p n ρ).1 ^ r := pow_pos (dworkRadius p n ρ).2 r
      have h := DworkSpace.term_le_norm f (fun j => k * v j + r)
      rw [dworkWeight_mul_add_const] at h
      calc ‖f.coeff (fun j => k * v j + r)‖ * (dworkWeight p n ((k : ℝ) * ρ) v).1
          = ((dworkRadius p n ρ).1 ^ r)⁻¹ *
              (‖f.coeff (fun j => k * v j + r)‖ *
                ((dworkWeight p n ((k : ℝ) * ρ) v).1 * (dworkRadius p n ρ).1 ^ r)) := by
            field_simp [hpos.ne']
        _ ≤ ((dworkRadius p n ρ).1 ^ r)⁻¹ * ‖f‖ :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)

def dworkUp (k : ℕ) (hk : 0 < k) :
    DworkSpace p n ρ →L[ℂ_[p]] DworkSpace p n ((k : ℝ) * ρ) :=
  dworkUpShift k hk 0

@[simp] lemma coeff_dworkUpShift (k : ℕ) (hk : 0 < k) (r : ℕ) (f : DworkSpace p n ρ)
    (v : Fin n → ℕ) :
    (dworkUpShift k hk r f).coeff v = f.coeff (fun j => k * v j + r) := rfl

@[simp] lemma coeff_dworkUp (k : ℕ) (hk : 0 < k) (f : DworkSpace p n ρ) (v : Fin n → ℕ) :
    (dworkUp k hk f).coeff v = f.coeff (fun j => k * v j) := rfl

lemma norm_dworkUp_le (k : ℕ) (hk : 0 < k) (f : DworkSpace p n ρ) :
    ‖dworkUp k hk f‖ ≤ ‖f‖ :=
  (DworkSpace.norm_le_iff (norm_nonneg f)).mpr fun v => by
    simpa only [coeff_dworkUp, ← dworkWeight_mul_pi] using
      DworkSpace.term_le_norm f (fun j => k * v j)

lemma dworkUpShift_mul_dworkFrob {k r : ℕ} (hk : 0 < k) (hr : r < k)
    (f : DworkSpace p n ((k : ℝ) * ρ)) (g : DworkSpace p n ρ) :
    dworkUpShift k hk r (dworkFrob k hk f * g) = f * dworkUpShift k hk r g := by
  apply DworkSpace.ext; intro v; simp only [coeff_dworkUpShift, DworkSpace.coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun u : Fin n → ℕ => ∀ j, k ∣ u j)]
  · refine Finset.sum_nbij' (fun u j => u j / k) (fun w j => k * w j) ?_ ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, mem_multiIic] at hu ⊢; intro j
      have h1 : k * (u j / k) ≤ k * v j + r := by
        rw [Nat.mul_div_cancel' (hu.2 j)]; exact hu.1 j
      have hlt : k * (u j / k) < k * (v j + 1) := by rw [mul_add, mul_one]; omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
    · intro w hw; simp only [Finset.mem_filter, mem_multiIic] at hw ⊢
      exact ⟨fun j => (Nat.mul_le_mul_left k (hw j)).trans (Nat.le_add_right _ r),
        fun j => dvd_mul_right k (w j)⟩
    · intro u hu; exact funext fun j => Nat.mul_div_cancel' ((Finset.mem_filter.mp hu).2 j)
    · intro w _; exact funext fun j => Nat.mul_div_cancel_left (w j) hk
    · intro u hu
      simp only [Finset.mem_filter, mem_multiIic] at hu
      rw [coeff_dworkFrob, ite_eq_left_iff.mpr (fun h => absurd hu.2 h)]
      congr 2; ext j
      have h1 : k * (u j / k) = u j := Nat.mul_div_cancel' (hu.2 j)
      have hle : u j ≤ k * v j + r := hu.1 j
      have hlt : k * (u j / k) < k * (v j + 1) := by rw [h1, mul_add, mul_one]; omega
      have hle' : u j / k ≤ v j := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
      have hku : u j ≤ k * v j := by rw [← h1]; exact Nat.mul_le_mul_left k hle'
      simp only [Pi.sub_apply]
      rw [Nat.mul_sub, h1, Nat.sub_add_comm hku]
  · intro u _ hne; by_contra hnd; exact hne (by simp [coeff_dworkFrob, hnd])

lemma dworkUpShift_eulerOp (k : ℕ) (hk : 0 < k) (r : ℕ) (j : Fin n) (f : DworkSpace p n ρ) :
    dworkUpShift k hk r (DworkSpace.eulerOp j f) =
      (k : ℂ_[p]) • DworkSpace.eulerOp j (dworkUpShift k hk r f) +
        (r : ℂ_[p]) • dworkUpShift k hk r f := by
  apply DworkSpace.ext; intro v
  simp only [coeff_dworkUpShift, DworkSpace.coeff_eulerOp, DworkSpace.coeff_add,
    DworkSpace.coeff_smul, Nat.cast_add, Nat.cast_mul]
  ring

lemma dworkUp_eulerOp (k : ℕ) (hk : 0 < k) (j : Fin n) (f : DworkSpace p n ρ) :
    dworkUp k hk (DworkSpace.eulerOp j f) =
      (k : ℂ_[p]) • DworkSpace.eulerOp j (dworkUp k hk f) := by
  simpa [dworkUp] using dworkUpShift_eulerOp k hk 0 j f

lemma dworkUpShift_tElem_pow_mul_of_le {k r u : ℕ} (hk : 0 < k) (hur : u ≤ r)
    (g : DworkSpace p n ρ) :
    dworkUpShift k hk r ((DworkSpace.tElem : DworkSpace p n ρ) ^ u * g) =
      dworkUpShift k hk (r - u) g := by
  apply DworkSpace.ext; intro v; rw [coeff_dworkUpShift, coeff_dworkUpShift, DworkSpace.tElem_pow, DworkSpace.coeff_mul]
  rw [Finset.sum_eq_single (fun _ => u)]
  · rw [DworkSpace.coeff_monomial_same, one_mul]
    congr 1; ext j; simp only [Pi.sub_apply]; exact Nat.add_sub_assoc hur (k * v j)
  · intro w _ hw; rw [DworkSpace.coeff_monomial_ne hw, zero_mul]
  · intro hnot
    exact absurd (mem_multiIic.mpr fun j => hur.trans (Nat.le_add_left r (k * v j))) hnot

lemma dworkUpShift_tElem_pow_mul_of_gt {k r u : ℕ} (hk : 0 < k) (hru : r < u) (huk : u < k)
    (g : DworkSpace p n ρ) :
    dworkUpShift k hk r ((DworkSpace.tElem : DworkSpace p n ρ) ^ u * g) =
      DworkSpace.tElem * dworkUpShift k hk (k + r - u) g := by
  apply DworkSpace.ext; intro v
  rw [coeff_dworkUpShift, DworkSpace.tElem_pow, DworkSpace.coeff_mul,
    show (DworkSpace.tElem : DworkSpace p n ((k : ℝ) * ρ)) =
      DworkSpace.monomial (fun _ => 1) 1 from rfl, DworkSpace.coeff_mul]
  by_cases h1 : (fun _ : Fin n => 1) ≤ v
  · rw [Finset.sum_eq_single (fun _ => u), Finset.sum_eq_single (fun _ => 1)]
    · rw [DworkSpace.coeff_monomial_same, DworkSpace.coeff_monomial_same, one_mul, one_mul,
        coeff_dworkUpShift]
      congr 1; ext j
      have hvj : 1 ≤ v j := h1 j
      have hkj : k ≤ k * v j := Nat.le_mul_of_pos_right k hvj
      simp only [Pi.sub_apply]
      rw [Nat.mul_sub, mul_one]
      have hsub1 : k * v j - k + (k + r - u) = k * v j - k + k + r - u := by omega
      rw [hsub1, Nat.sub_add_cancel hkj]
    · intro w _ hw; rw [DworkSpace.coeff_monomial_ne hw, zero_mul]
    · exact fun hnot => absurd (mem_multiIic.mpr h1) hnot
    · intro w _ hw; rw [DworkSpace.coeff_monomial_ne hw, zero_mul]
    · exact fun hnot => absurd (mem_multiIic.mpr fun j => by
        have hkj : k ≤ k * v j := Nat.le_mul_of_pos_right k (h1 j)
        exact le_trans (le_of_lt huk) (hkj.trans (Nat.le_add_right _ r))) hnot
  · have hex : ∃ j : Fin n, v j = 0 := by
      by_contra hall; push Not at hall; exact h1 fun j => Nat.pos_of_ne_zero (hall j)
    obtain ⟨j₀, hj₀⟩ := hex
    have h0L : ∑ w ∈ multiIic (fun j => k * v j + r),
        (DworkSpace.monomial (fun _ => u) 1 : DworkSpace p n ρ).coeff w *
          g.coeff ((fun j => k * v j + r) - w) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have hne : w ≠ fun _ => u := fun heq => by
          have hle := mem_multiIic.mp hw j₀
          rw [heq, hj₀, mul_zero, zero_add] at hle; dsimp at hle; omega
        rw [DworkSpace.coeff_monomial_ne hne, zero_mul]
    have h0R : ∑ w ∈ multiIic v,
        (DworkSpace.monomial (fun _ => 1) 1 : DworkSpace p n ((k : ℝ) * ρ)).coeff w *
          (dworkUpShift k hk (k + r - u) g).coeff (v - w) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have hne : w ≠ fun _ => 1 := fun heq => h1 (heq ▸ mem_multiIic.mp hw)
        rw [DworkSpace.coeff_monomial_ne hne, zero_mul]
    rw [h0L, h0R]

lemma dworkUpShift_mul_ofTateDisk [NeZero n] {k r : ℕ} (hk : 0 < k) (hr : r < k)
    (a : TateDisk p (dworkRadius p n ρ)) (g : DworkSpace p n ρ) :
    dworkUpShift k hk r (DworkSpace.ofTateDisk a * g) =
      ∑ u : Fin k,
        if u.1 ≤ r then
          DworkSpace.ofTateDisk (TateDisk.restrict (le_of_eq (dworkRadius_mul k n ρ))
            (tateUShift k hk u.1 a)) * dworkUpShift k hk (r - u.1) g
        else
          DworkSpace.ofTateDisk (TateDisk.T * TateDisk.restrict (le_of_eq (dworkRadius_mul k n ρ))
            (tateUShift k hk u.1 a)) * dworkUpShift k hk (k + r - u.1) g := by
  have ha := tateDisk_eq_sum_frob_tateUShift k hk a
  conv_lhs => rw [ha]
  rw [map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul (DworkSpace.ofTateDisk (p := p)), map_pow (DworkSpace.ofTateDisk (p := p)),
    DworkSpace.ofTateDisk_T]
  set b : TateDisk p (dworkRadius p n ((k : ℝ) * ρ)) :=
    TateDisk.restrict (le_of_eq (dworkRadius_mul k n ρ)) (tateUShift k hk u.1 a)
  have hfrob : (DworkSpace.ofTateDisk (TateDisk.frob k hk (tateUShift k hk u.1 a)) :
      DworkSpace p n ρ) = dworkFrob k hk (DworkSpace.ofTateDisk b) := by
    rw [dworkFrob_ofTateDisk]; congr 1
  rw [hfrob, show (DworkSpace.tElem : DworkSpace p n ρ) ^ u.1 *
      dworkFrob k hk (DworkSpace.ofTateDisk b) * g =
      dworkFrob k hk (DworkSpace.ofTateDisk b) *
        ((DworkSpace.tElem : DworkSpace p n ρ) ^ u.1 * g) by ring,
    dworkUpShift_mul_dworkFrob hk hr]
  split_ifs with h
  · rw [dworkUpShift_tElem_pow_mul_of_le hk h]
  · rw [dworkUpShift_tElem_pow_mul_of_gt hk (lt_of_not_ge h) u.2,
      map_mul (DworkSpace.ofTateDisk (p := p)), DworkSpace.ofTateDisk_T]
    ring

end MultivariateOperators

end Dwork

end
