import Mathlib
import Conjectures.Erdos.P1101.Core

namespace Conjectures.Erdos.P1101

open Filter
open scoped Topology Classical ComplexConjugate

noncomputable section

def eChar (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem eChar_zero : eChar 0 = 1 := by simp [eChar]

theorem eChar_add (s t : ℝ) : eChar (s + t) = eChar s * eChar t := by
  simp only [eChar, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem eChar_neg (t : ℝ) : eChar (-t) = (eChar t)⁻¹ := by
  simp only [eChar, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

theorem norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  simp [eChar, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem eChar_int (k : ℤ) : eChar k = 1 := by
  rw [eChar, Complex.ofReal_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem eChar_conj (t : ℝ) : conj (eChar t) = eChar (-t) := by
  simp only [eChar, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem eChar_shift (t : ℝ) (n : ℤ) : eChar (t + n) = eChar t := by
  rw [eChar_add, eChar_int, mul_one]

private theorem eChar_nat_mul (n : ℕ) (t : ℝ) : eChar (n * t) = eChar t ^ n := by
  induction n with
  | zero => simp [eChar_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, eChar_add, ih, pow_succ]

private theorem eChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eChar (∑ i ∈ s, f i) = ∏ i ∈ s, eChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [eChar_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, eChar_add, ih]

private theorem chord_lower (t : ℝ) (ht : |t| ≤ 1 / 2) : 4 * |t| ≤ ‖eChar t - 1‖ := by
  let z := eChar (t / 2)
  have hz : ‖z‖ = 1 := norm_eChar _
  have him : z.im = Real.sin (Real.pi * t) := by
    have he : z = Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      unfold z eChar
      congr 1
      push_cast
      ring
    rw [he, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have hs : 2 * |t| ≤ |z.im| := by
    have hsin := Real.le_sin_mul (show 0 ≤ 2 * |t| by positivity) (by linarith)
    rw [show Real.pi / 2 * (2 * |t|) = Real.pi * |t| by ring] at hsin
    rw [him]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hsin ⊢
      exact hsin.trans (le_abs_self _)
    · rw [abs_of_nonpos h, mul_neg Real.pi, Real.sin_neg] at hsin
      rw [abs_of_nonpos h]
      exact hsin.trans (neg_le_abs _)
  have he : (z - conj z) * z = eChar t - 1 := by
    rw [sub_mul]
    unfold z
    rw [eChar_conj, ← eChar_add, ← eChar_add, neg_add_cancel, eChar_zero, add_halves]
  rw [← he, norm_mul, hz, mul_one]
  refine le_trans ?_ (Complex.abs_im_le_norm (z - conj z))
  rw [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem norm_geom_sum_eChar_le (W : ℕ) (t : ℝ) (ht : 0 < |t|) (hthalf : |t| ≤ 1 / 2) :
    ‖∑ x ∈ Finset.Icc 1 W, eChar ((x : ℝ) * t)‖ ≤ 1 / (2 * |t|) := by
  let z := eChar t
  have hz : ‖z‖ = 1 := norm_eChar _
  have he : (∑ x ∈ Finset.Icc 1 W, eChar ((x : ℝ) * t)) = z * ∑ x ∈ Finset.range W, z ^ x := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_range] at hx
      rw [Finset.mem_Icc]
      omega
    · intro x _ y _ hxy
      omega
    · intro y hy
      rw [Finset.mem_Icc] at hy
      exact ⟨y - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x _
      rw [eChar_nat_mul, pow_succ', show eChar t = z from rfl]
  have hmul := congrArg norm (geom_sum_mul z W)
  rw [norm_mul] at hmul
  have htwo : ‖z ^ W - 1‖ ≤ 2 := by
    simpa [norm_pow, hz, one_add_one_eq_two] using norm_sub_le (z ^ W) 1
  rw [he, norm_mul, hz, one_mul, le_div_iff₀ (by positivity : 0 < 2 * |t|)]
  have hb := mul_le_mul_of_nonneg_left (chord_lower t hthalf) (norm_nonneg (∑ x ∈ Finset.range W, z ^ x))
  change _ ≤ _ * ‖z - 1‖ at hb
  rw [hmul] at hb
  linarith

private theorem eChar_eq_one_iff (t : ℝ) : eChar t = 1 ↔ ∃ n : ℤ, t = n := by
  constructor
  · intro he
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
    refine ⟨n, ?_⟩
    rw [mul_comm (n : ℂ)] at hn
    have hp : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact_mod_cast mul_left_cancel₀ hp hn
  · rintro ⟨n, rfl⟩
    exact eChar_int _

theorem sum_eChar_zmod (M : ℕ) (hM : 0 < M) (y : ℤ) :
    (∑ l ∈ Finset.range M, eChar ((l : ℝ) * (y : ℝ) / (M : ℝ))) =
      if (M : ℤ) ∣ y then (M : ℂ) else 0 := by
  have hm : (M : ℝ) ≠ 0 := by positivity
  let z := eChar ((y : ℝ) / M)
  have he : z = 1 ↔ (M : ℤ) ∣ y := by
    rw [show z = eChar ((y : ℝ) / M) from rfl, eChar_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      rw [div_eq_iff hm, mul_comm] at hn
      exact ⟨n, by exact_mod_cast hn⟩
    · rintro ⟨n, rfl⟩
      refine ⟨n, (div_eq_iff hm).mpr ?_⟩
      push_cast
      ring
  simp_rw [mul_div_assoc, eChar_nat_mul]
  change (∑ l ∈ Finset.range M, z ^ l) = _
  split
  · rename_i hd
    simp [he.mpr hd]
  · rename_i hn
    have hpow : z ^ M = 1 := by
      unfold z
      rw [← eChar_nat_mul, mul_div_cancel₀ _ hm, eChar_int]
    exact (mul_eq_zero.mp ((geom_sum_mul z M).trans (sub_eq_zero.mpr hpow))).resolve_right
      (sub_ne_zero.mpr (mt he.mp hn))

def centeredM (M : ℕ) : Finset ℤ := Finset.Icc (-(((M : ℤ) - 1) / 2)) ((M : ℤ) / 2)

theorem card_centeredM (M : ℕ) : (centeredM M).card = M := by
  rw [centeredM, Int.card_Icc]
  omega

theorem sum_eChar_centered (M : ℕ) (hM : 0 < M) (y : ℤ) :
    (∑ l ∈ centeredM M, eChar ((l : ℝ) * (y : ℝ) / (M : ℝ))) =
      if (M : ℤ) ∣ y then (M : ℂ) else 0 := by
  let d := -(((M : ℤ) - 1) / 2)
  have he : (∑ l ∈ centeredM M, eChar ((l : ℝ) * y / M)) =
      eChar ((d : ℝ) * y / M) * ∑ l ∈ Finset.range M, eChar ((l : ℝ) * y / M) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun l _ => d + (l : ℤ)) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_range] at hl
      rw [centeredM, Finset.mem_Icc]
      unfold d
      omega
    · intro l _ m _ heq
      omega
    · intro l hl
      rw [centeredM, Finset.mem_Icc] at hl
      unfold d
      exact ⟨(l - -(((M : ℤ) - 1) / 2)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro l _
      rw [← eChar_add]
      congr 1
      push_cast
      ring
  rw [he, sum_eChar_zmod M hM]
  split
  · rename_i hd
    obtain ⟨n, rfl⟩ := hd
    have h : (d : ℝ) * ((↑M * n : ℤ) : ℝ) / M = ((d * n : ℤ) : ℝ) := by
      push_cast
      field_simp
    rw [h, eChar_int, one_mul]
  · rw [mul_zero]

def avgChar (M : ℕ) {Ω : Type*} [Fintype Ω] (Y : Ω → ℕ) (l : ℤ) : ℂ :=
  (Fintype.card Ω : ℂ)⁻¹ * ∑ ω : Ω, eChar ((l : ℝ) * (Y ω : ℝ) / (M : ℝ))

def shortFreqs (F : ℕ) : Finset ℤ := (Finset.Icc (-(F : ℤ)) (F : ℤ)).erase 0

def windowKernel (M p W : ℕ) (l : ℤ) : ℂ :=
  (∑ x ∈ Finset.Icc 1 W, eChar (-((l : ℝ) * (x : ℝ)) / M)) ^ p

private theorem norm_sum_units {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i, ‖f i‖ = 1) : ‖∑ i ∈ s, f i‖ ≤ (s.card : ℝ) := by
  apply (norm_sum_le _ _).trans
  simp [hf]

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem norm_avgChar_le (M : ℕ) (Y : Ω → ℕ) (l : ℤ) : ‖avgChar M Y l‖ ≤ 1 := by
  rw [avgChar, norm_mul, norm_inv, Complex.norm_natCast]
  have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_le_iff₀ hp, mul_one]
  exact norm_sum_units Finset.univ _ (fun _ => norm_eChar _)

theorem avgChar_zero (M : ℕ) (Y : Ω → ℕ) : avgChar M Y 0 = 1 := by
  have hc : (Fintype.card Ω : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avgChar, eChar_zero, hc]

theorem windowKernel_zero (M p W : ℕ) : windowKernel M p W 0 = (W : ℂ) ^ p := by
  simp [windowKernel, eChar_zero, Nat.card_Icc]

private theorem norm_window_le (M p W : ℕ) (l : ℤ) :
    ‖windowKernel M p W l‖ ≤ (W : ℝ) ^ p := by
  rw [windowKernel, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_units _ _ (fun _ => norm_eChar _)).trans ?_
  simp [Nat.card_Icc]

private theorem norm_window_far {M F W : ℕ} (p : ℕ) (hm : 0 < M) (hc : M ≤ F * W)
    {l : ℤ} (hl : l ∈ centeredM M) (hf : (F : ℤ) < |l|) :
    ‖windowKernel M p W l‖ ≤ (W : ℝ) ^ p * (1 / 2 : ℝ) ^ p := by
  rw [centeredM, Finset.mem_Icc] at hl
  have hhalf : (2 : ℝ) * |(l : ℝ)| ≤ M := by
    have hl' : 2 * |l| ≤ (M : ℤ) := by
      rcases le_total 0 l with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    exact_mod_cast hl'
  have hlt : (F : ℝ) < |(l : ℝ)| := by exact_mod_cast hf
  have hpos : (0 : ℝ) < M := by positivity
  have hlpos := (Nat.cast_nonneg F).trans_lt hlt
  let t := -(l : ℝ) / M
  have ht : |t| = |(l : ℝ)| / M := by unfold t; rw [abs_div, abs_neg, abs_of_pos hpos]
  have ht0 : 0 < |t| := ht.symm ▸ div_pos hlpos hpos
  have ht1 : |t| ≤ 1 / 2 := by rw [ht, div_le_iff₀ hpos]; linarith
  rw [windowKernel, norm_pow, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hphase (x : ℕ) : -((l : ℝ) * x) / M = (x : ℝ) * t := by unfold t; ring
  simp_rw [hphase]
  refine (norm_geom_sum_eChar_le W t ht0 ht1).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < 2 * |t|), ht]
  have hscale : (M : ℝ) ≤ |(l : ℝ)| * W := le_trans (by exact_mod_cast hc : (M : ℝ) ≤ F * (W : ℝ))
    (mul_le_mul_of_nonneg_right hlt.le (by positivity))
  field_simp
  nlinarith

private theorem window_vanish (M W p : ℕ) (hm : 0 < M) (y : ℤ)
    (hmiss : ∀ z : ℕ, p ≤ z → z ≤ p * W → ¬ (M : ℤ) ∣ (y - z)) :
    ∑ l ∈ centeredM M, windowKernel M p W l * eChar ((l : ℝ) * y / M) = 0 := by
  induction p generalizing y with
  | zero =>
    have hnd : ¬ (M : ℤ) ∣ y := by simpa using hmiss 0 le_rfl (by simp)
    simp only [windowKernel, pow_zero, one_mul, sum_eChar_centered M hm, ite_eq_right hnd]
  | succ p ih =>
    have expand (l : ℤ) : windowKernel M (p + 1) W l * eChar ((l : ℝ) * y / M) =
        ∑ x ∈ Finset.Icc 1 W, windowKernel M p W l * eChar ((l : ℝ) * ((y - x : ℤ) : ℝ) / M) := by
      rw [windowKernel, pow_succ, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← eChar_add]
      have he : -((l : ℝ) * x) / M + (l : ℝ) * y / M = (l : ℝ) * ((y - x : ℤ) : ℝ) / M := by
        push_cast
        ring
      rw [he]
      rfl
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro x hx
    apply ih
    intro z hz hzw
    rw [Finset.mem_Icc] at hx
    rw [sub_sub, ← Nat.cast_add]
    apply hmiss (x + z) (by omega)
    rw [Nat.succ_mul]
    omega

omit [Nonempty Ω] in
private theorem window_off_interval {M X p W : ℕ} (Y : Ω → ℕ) (hp : 1 ≤ p)
    (hpx : p * W < X) (hxm : X ≤ M) (hn : ¬ ∃ ω, 1 ≤ Y ω % M ∧ Y ω % M < X) :
    ∑ l ∈ centeredM M, windowKernel M p W l * avgChar M Y l = 0 := by
  have hterm (l : ℤ) : windowKernel M p W l * avgChar M Y l =
      (Fintype.card Ω : ℂ)⁻¹ * ∑ ω, windowKernel M p W l * eChar ((l : ℝ) * Y ω / M) := by
    rw [avgChar, ← Finset.mul_sum, mul_left_comm]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro ω _
  apply window_vanish M W p (by omega) (Y ω)
  intro z hz hzw hd
  have he : (z : ℤ) ≡ (Y ω : ℤ) [ZMOD (M : ℤ)] := Int.modEq_iff_dvd.mpr hd
  have he' : z % M = Y ω % M := by
    change (z : ℤ) % M = (Y ω : ℤ) % M at he
    exact_mod_cast he
  rw [Nat.mod_eq_of_lt (by omega : z < M)] at he'
  exact hn ⟨ω, he' ▸ hp.trans hz, he' ▸ hzw.trans_lt hpx⟩

private theorem norm_nonzero_window {M F W : ℕ} (p : ℕ) (Y : Ω → ℕ)
    (hm : 0 < M) (hc : M ≤ F * W) :
    ‖∑ l ∈ (centeredM M).erase 0, windowKernel M p W l * avgChar M Y l‖ ≤
      (W : ℝ) ^ p * ((∑ l ∈ shortFreqs F, ‖avgChar M Y l‖) + M * (1 / 2 : ℝ) ^ p) := by
  let freq := (centeredM M).erase 0
  let low := freq.filter fun l => |l| ≤ (F : ℤ)
  let high := freq.filter fun l => ¬ |l| ≤ (F : ℤ)
  have hsub : low ⊆ shortFreqs F := by
    intro l hl
    obtain ⟨hf, ha⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hf).1, Finset.mem_Icc.mpr (abs_le.mp ha)⟩
  have hcard : (high.card : ℝ) ≤ M := by
    have hh : high ⊆ centeredM M := fun l hl => (Finset.mem_erase.mp (Finset.mem_filter.mp hl).1).2
    exact_mod_cast (Finset.card_le_card hh).trans_eq (card_centeredM M)
  let cost := fun l : ℤ => ‖windowKernel M p W l * avgChar M Y l‖
  have hlow : ∑ l ∈ low, cost l ≤ (W : ℝ) ^ p * ∑ l ∈ shortFreqs F, ‖avgChar M Y l‖ := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)) ?_
    apply Finset.sum_le_sum
    intro l _
    unfold cost
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_window_le M p W l) (norm_nonneg _)
  have hhigh : ∑ l ∈ high, cost l ≤ (W : ℝ) ^ p * (M * (1 / 2 : ℝ) ^ p) := by
    calc
      _ ≤ ∑ _l ∈ high, (W : ℝ) ^ p * (1 / 2 : ℝ) ^ p := by
        apply Finset.sum_le_sum
        intro l hl
        obtain ⟨hf, hn⟩ := Finset.mem_filter.mp hl
        unfold cost
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_avgChar_le M Y l)).trans
          (norm_window_far p hm hc (Finset.mem_erase.mp hf).2 (lt_of_not_ge hn))
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm ((W : ℝ) ^ p)]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  apply (norm_sum_le _ _).trans
  rw [mul_add, ← Finset.sum_filter_add_sum_filter_not freq (fun l => |l| ≤ (F : ℤ)) cost]
  exact add_le_add hlow hhigh

theorem exists_in_interval_of_fourier_sum_lt (M X p W F : ℕ) (Y : Ω → ℕ)
    (hw : 1 ≤ W) (hp : 1 ≤ p) (hpx : p * W < X) (hxm : X ≤ M)
    (hf : 2 * F < M) (hc : M ≤ F * W)
    (hsmall : (∑ l ∈ shortFreqs F, ‖avgChar M Y l‖) + (M : ℝ) * (1 / 2 : ℝ) ^ p < 1) :
    ∃ ω : Ω, 1 ≤ Y ω % M ∧ Y ω % M < X := by
  by_contra hn
  have hm : 0 < M := by omega
  have hzero : (0 : ℤ) ∈ centeredM M := by rw [centeredM, Finset.mem_Icc]; omega
  have he := window_off_interval Y hp hpx hxm hn
  rw [← Finset.sum_erase_add _ _ hzero, windowKernel_zero, avgChar_zero, mul_one] at he
  have hb := norm_nonzero_window p Y hm hc
  rw [eq_neg_of_add_eq_zero_left he, norm_neg, norm_pow, Complex.norm_natCast] at hb
  have hw' : 0 < (W : ℝ) ^ p := by positivity
  exact (not_lt_of_ge hb) (mul_lt_of_lt_one_right hw' hsmall)

variable {r : ℕ} {S : Finset ℕ}

def crtModulus (Q : ℕ) (q : Fin r → ℕ) : ℕ := Q * ∏ i, q i

def crtPart (Q : ℕ) (q : Fin r → ℕ) (i : Fin r) : ℕ :=
  Q * ∏ j ∈ Finset.univ.erase i, q j

def crtCoeff (Q : ℕ) (q : Fin r → ℕ) (i : Fin r) : ℤ := Nat.gcdA (crtPart Q q i) (q i)

private def crtRaw (Q : ℕ) (q : Fin r → ℕ) (eS : Fin r ≃ ↥S) (σ : Equiv.Perm (Fin r)) : ℤ :=
  ∑ i, -((eS (σ i)).val : ℤ) * crtPart Q q i * crtCoeff Q q i

def crtCover (Q : ℕ) (q : Fin r → ℕ) (eS : Fin r ≃ ↥S) (σ : Equiv.Perm (Fin r)) : ℕ :=
  (crtRaw Q q eS σ % (crtModulus Q q : ℤ)).toNat

theorem crtPart_mul (Q : ℕ) (q : Fin r → ℕ) (i : Fin r) :
    crtPart Q q i * q i = crtModulus Q q := by
  rw [crtPart, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i), crtModulus]

theorem crtModulus_pos {Q : ℕ} {q : Fin r → ℕ} (hQ : 1 ≤ Q) (hq : ∀ i, 0 < q i) :
    0 < crtModulus Q q := Nat.mul_pos hQ (Finset.prod_pos fun i _ => hq i)

theorem crtCover_lt {Q : ℕ} {q : Fin r → ℕ} (hQ : 1 ≤ Q) (hq : ∀ i, 0 < q i)
    (eS : Fin r ≃ ↥S) (σ : Equiv.Perm (Fin r)) : crtCover Q q eS σ < crtModulus Q q := by
  have hp := crtModulus_pos hQ hq
  have h := Int.emod_lt_of_pos (crtRaw Q q eS σ) (show (0 : ℤ) < crtModulus Q q by positivity)
  unfold crtCover
  omega

private theorem crt_lift {Q : ℕ} {q : Fin r → ℕ} (hQ : 1 ≤ Q) (hq : ∀ i, 0 < q i)
    (eS : Fin r ≃ ↥S) (σ : Equiv.Perm (Fin r)) :
    ∃ n : ℤ, (crtCover Q q eS σ : ℤ) = crtRaw Q q eS σ + crtModulus Q q * n := by
  have hp := crtModulus_pos hQ hq
  let raw := crtRaw Q q eS σ
  let modulus : ℤ := crtModulus Q q
  refine ⟨-(raw / modulus), ?_⟩
  change ((raw % modulus).toNat : ℤ) = raw + modulus * -(raw / modulus)
  have hpos : 0 < modulus := by unfold modulus; positivity
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), mul_neg]
  linarith [Int.emod_add_mul_ediv raw modulus]

theorem crtCover_mod_Qs {Q : ℕ} {q : Fin r → ℕ} (hQ : 1 ≤ Q) (hq : ∀ i, 0 < q i)
    (eS : Fin r ≃ ↥S) (σ : Equiv.Perm (Fin r)) : Q ∣ crtCover Q q eS σ := by
  obtain ⟨n, he⟩ := crt_lift hQ hq eS σ
  rw [← Int.natCast_dvd_natCast, he]
  apply dvd_add
  · apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact_mod_cast (show Q ∣ crtPart Q q i from dvd_mul_right _ _)
  · apply dvd_mul_of_dvd_left
    exact_mod_cast (show Q ∣ crtModulus Q q from dvd_mul_right _ _)

theorem crtPart_coprime {Q : ℕ} {q : Fin r → ℕ} (hc : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (hbase : ∀ i, Nat.Coprime (q i) Q) (i : Fin r) : Nat.Coprime (crtPart Q q i) (q i) := by
  apply Nat.Coprime.mul_left (hbase i).symm
  exact Nat.coprime_prod_left_iff.mpr fun j hj => hc (Finset.mem_erase.mp hj).1

theorem crtCover_mod_q {Q : ℕ} {q : Fin r → ℕ} (hQ : 1 ≤ Q) (hq : ∀ i, 0 < q i)
    (hc : Pairwise (fun i j => Nat.Coprime (q i) (q j))) (hbase : ∀ i, Nat.Coprime (q i) Q)
    (eS : Fin r ≃ ↥S) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    q i ∣ (crtCover Q q eS σ + (eS (σ i)).val) := by
  obtain ⟨n, he⟩ := crt_lift hQ hq eS σ
  rw [← Int.natCast_dvd_natCast, Nat.cast_add, he, add_right_comm]
  apply dvd_add
  · rw [crtRaw, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_assoc]
    apply dvd_add
    · apply Finset.dvd_sum
      intro j hj
      have hd : q i ∣ crtPart Q q j := dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm,
          Finset.mem_univ _⟩)) _
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      exact_mod_cast hd
    · have hb := Nat.gcd_eq_gcd_ab (crtPart Q q i) (q i)
      rw [(crtPart_coprime hc hbase i).gcd_eq_one, Nat.cast_one] at hb
      refine ⟨((eS (σ i)).val : ℤ) * Nat.gcdB (crtPart Q q i) (q i), ?_⟩
      unfold crtCoeff
      linear_combination ((eS (σ i)).val : ℤ) * hb
  · apply dvd_mul_of_dvd_left
    exact_mod_cast (show q i ∣ crtModulus Q q by rw [← crtPart_mul Q q i]; exact dvd_mul_left _ _)

theorem crtCover_covers_interval {u : ℕ → ℕ} (h0 : 1 < u 0) (hmono : StrictMono u)
    {s h : ℕ} {q : Fin r → ℕ} (hc : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (hbase : ∀ i, Nat.Coprime (q i) (prefixProd u s)) (hidx : ∀ i, ∃ j, q i = u j)
    (hS : S = (Finset.Icc 1 h).filter (fun z => ∀ j < s, ¬ u j ∣ z))
    (eS : Fin r ≃ ↥S) (σ : Equiv.Perm (Fin r)) :
    ∀ z ∈ Finset.Icc 1 h, ∃ k, u k ∣ crtCover (prefixProd u s) q eS σ + z := by
  have hq (i : Fin r) : 0 < q i := by
    obtain ⟨j, hj⟩ := hidx i
    rw [hj]
    exact lt_of_lt_of_le (by decide : 0 < 2) (two_le_u h0 hmono j)
  have hQ := prefixProd_pos h0 hmono s
  intro z hz
  by_cases hfree : ∀ j < s, ¬ u j ∣ z
  · have hmem : z ∈ S := hS.symm ▸ Finset.mem_filter.mpr ⟨hz, hfree⟩
    obtain ⟨i, hi⟩ := (σ.trans eS).surjective ⟨z, hmem⟩
    obtain ⟨j, hj⟩ := hidx i
    have hd := crtCover_mod_q hQ hq hc hbase eS σ i
    change eS (σ i) = ⟨z, hmem⟩ at hi
    rw [hi, hj] at hd
    exact ⟨j, hd⟩
  · push Not at hfree
    obtain ⟨j, hj, hd⟩ := hfree
    have hp : u j ∣ prefixProd u s := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
    exact ⟨j, dvd_add (hp.trans (crtCover_mod_Qs hQ hq eS σ)) hd⟩

theorem crtCover_char_formula {Q : ℕ} {q : Fin r → ℕ} (hQ : 1 ≤ Q) (hq : ∀ i, 0 < q i)
    (eS : Fin r ≃ ↥S) (σ : Equiv.Perm (Fin r)) (l : ℤ) :
    eChar ((l : ℝ) * (crtCover Q q eS σ : ℝ) / (crtModulus Q q : ℝ)) =
      ∏ i, eChar (-((eS (σ i)).val : ℝ) * (l : ℝ) * (crtCoeff Q q i : ℝ) / (q i : ℝ)) := by
  obtain ⟨n, he⟩ := crt_lift hQ hq eS σ
  have hp : (0 : ℝ) < crtModulus Q q := by exact_mod_cast crtModulus_pos hQ hq
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) he
  push_cast at hcast
  have heq : (l : ℝ) * crtCover Q q eS σ / crtModulus Q q =
      (l : ℝ) * (crtRaw Q q eS σ : ℝ) / crtModulus Q q + ((l * n : ℤ) : ℝ) := by
    rw [hcast]
    push_cast
    field_simp
  rw [heq, eChar_shift, ← eChar_sum, crtRaw, Int.cast_sum, Finset.mul_sum, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : (0 : ℝ) < q i := by exact_mod_cast hq i
  push_cast
  apply (div_eq_div_iff hp.ne' hi.ne').mpr
  rw [← crtPart_mul Q q i, Nat.cast_mul]
  ring

def smallIndices (u : ℕ → ℕ) (H : ℕ) : Finset ℕ := (Finset.range (H + 1)).filter fun i => u i ≤ H

theorem mem_smallIndices {u : ℕ → ℕ} (hu : StrictMono u) (i H : ℕ) :
    i ∈ smallIndices u H ↔ u i ≤ H := by
  rw [smallIndices, Finset.mem_filter, Finset.mem_range]
  exact and_iff_right_of_imp fun hi => Nat.lt_succ_of_le ((hu.id_le i).trans hi)

theorem card_le_eventually {u : ℕ → ℕ} (hu : StrictMono u)
    (hsum : Summable (fun i => (1 : ℝ) / u i)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ((smallIndices u H).card : ℝ) ≤ ε * H := by
  let f := fun i : ℕ => (1 : ℝ) / u i
  have hpos (i) : 0 ≤ f i := by unfold f; positivity
  have ht : Tendsto (fun b => ∑ i ∈ Finset.range b, f i) atTop (𝓝 (∑' i, f i)) :=
    hsum.hasSum.tendsto_sum_nat
  obtain ⟨b, hb, hbpos⟩ := ((ht.eventually (Ioi_mem_nhds
    (show (∑' i, f i) - ε / 2 < ∑' i, f i from sub_lt_self _ (half_pos hε)))).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨N, hN⟩ := exists_nat_gt ((b : ℝ) / (ε / 2))
  filter_upwards [eventually_ge_atTop N] with H hH
  have hbH : (b : ℝ) ≤ H * (ε / 2) := (div_le_iff₀ (half_pos hε)).mp
    (hN.le.trans (by exact_mod_cast hH))
  let tail := smallIndices u H \ Finset.range b
  have htail : (∑ i ∈ tail, f i) ≤ ε / 2 := by
    have hd : Disjoint (Finset.range b) tail := Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi
    have hle := hsum.sum_le_tsum (Finset.range b ∪ tail) (fun i _ => hpos i)
    rw [Finset.sum_union hd] at hle
    change (∑ i ∈ Finset.range b, f i) + ∑ i ∈ tail, f i ≤ ∑' i, f i at hle
    linarith
  have hcount : (tail.card : ℝ) ≤ H * (ε / 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg H))
    rw [Finset.mul_sum]
    calc
      _ = ∑ _i ∈ tail, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hiH, hib⟩ := Finset.mem_sdiff.mp hi
        have hiu := (mem_smallIndices hu i H).mp hiH
        have hbi : b ≤ i := le_of_not_gt (fun h => hib (Finset.mem_range.mpr h))
        have hi0 : 0 < u i := (hbpos.trans hbi).trans (hu.id_le i)
        unfold f
        rw [← mul_div_assoc, mul_one, one_le_div (by positivity : (0 : ℝ) < u i)]
        exact_mod_cast hiu
  have hc : (smallIndices u H).card ≤ b + tail.card := by
    have hsub : smallIndices u H ⊆ Finset.range b ∪ tail := by
      intro i hi
      by_cases hij : i ∈ Finset.range b
      · exact Finset.mem_union_left _ hij
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hij⟩)
    simpa only [Finset.card_range] using (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hreal : ((smallIndices u H).card : ℝ) ≤ (b : ℝ) + tail.card := by exact_mod_cast hc
  linarith

theorem card_le_o_H {u : ℕ → ℕ} (hu : StrictMono u)
    (hsum : Summable (fun i => (1 : ℝ) / u i)) :
    Tendsto (fun H : ℕ => ((smallIndices u H).card : ℝ) / (H : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [card_le_eventually hu hsum (ε / 2) (half_pos hε), eventually_gt_atTop 0] with H hh hH
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity : (0 : ℝ) < H)]
  exact hh.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (by positivity))

def phaseBin (h : ℕ) (hh : 1 ≤ h) (x : ℝ) : Fin h :=
  ⟨⌊(h : ℝ) * Int.fract x⌋₊, by
    have hp : (0 : ℝ) < h := by positivity
    exact (Nat.floor_lt (mul_nonneg hp.le (Int.fract_nonneg x))).mpr
      (mul_lt_of_lt_one_right hp (Int.fract_lt_one x))⟩

private theorem bin_bounds {h : ℕ} (hh : 1 ≤ h) (x : ℝ) :
    ((phaseBin h hh x).val : ℝ) ≤ h * Int.fract x ∧
    (h : ℝ) * Int.fract x < ((phaseBin h hh x).val : ℝ) + 1 :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩

theorem phaseBin_eq_iff {h : ℕ} (hh : 1 ≤ h) (x : ℝ) (b : Fin h) :
    phaseBin h hh x = b ↔ (b.val : ℝ) / (h : ℝ) ≤ Int.fract x ∧
      Int.fract x < ((b.val + 1 : ℕ) : ℝ) / (h : ℝ) := by
  have hp : (0 : ℝ) < h := by positivity
  rw [div_le_iff₀ hp, lt_div_iff₀ hp, mul_comm (Int.fract x), Nat.cast_add, Nat.cast_one]
  exact Fin.ext_iff.trans (Nat.floor_eq_iff (mul_nonneg hp.le (Int.fract_nonneg x)))

private def geomNorm (h : ℕ) (t : ℝ) : ℝ := ‖∑ x ∈ Finset.Icc 1 h, eChar ((x : ℝ) * t)‖

private theorem geom_trivial (h : ℕ) (t : ℝ) : geomNorm h t ≤ h := by
  unfold geomNorm
  refine (norm_sum_units _ _ (fun _ => norm_eChar _)).trans ?_
  simp [Nat.card_Icc]

private theorem geom_shift (h : ℕ) (t : ℝ) (n : ℤ) : geomNorm h (t + n) = geomNorm h t := by
  unfold geomNorm
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_add, show (x : ℝ) * n = (((x : ℤ) * n : ℤ) : ℝ) by push_cast; rfl, eChar_shift]

private theorem geom_neg (h : ℕ) (t : ℝ) : geomNorm h (-t) = geomNorm h t := by
  unfold geomNorm
  simp only [mul_neg, ← eChar_conj, ← map_sum, RCLike.norm_conj]

private def binWeight (h a : ℕ) : ℝ := (h : ℝ) / max (a : ℝ) 1

private theorem weight_nonneg (h a : ℕ) : 0 ≤ binWeight h a := by unfold binWeight; positivity

private theorem geom_weight (h a : ℕ) (t : ℝ) (ht : |t| ≤ 1 / 2)
    (ha : (a : ℝ) ≤ h * |t| + 1) : geomNorm h t ≤ binWeight h a := by
  by_cases hs : a ≤ 1
  · simpa only [binWeight, max_eq_right (show (a : ℝ) ≤ 1 by exact_mod_cast hs), div_one]
      using geom_trivial h t
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
  have ht0 : 0 < |t| := by
    by_contra! he
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) h) he
    linarith
  apply (norm_geom_sum_eChar_le h t ht0 ht).trans
  rw [binWeight, max_eq_left (by linarith : (1 : ℝ) ≤ a), div_le_div_iff₀ (by positivity) (by linarith)]
  linarith

private theorem bin_pair_forward {h : ℕ} (hh : 1 ≤ h) (x y : ℝ)
    (hxy : Int.fract y ≤ Int.fract x) :
    geomNorm h (x - y) ≤ binWeight h (phaseBin h hh x - phaseBin h hh y).val +
      binWeight h (phaseBin h hh y - phaseBin h hh x).val := by
  let bx := phaseBin h hh x
  let byn := phaseBin h hh y
  have hx : (bx.val : ℝ) ≤ h * Int.fract x ∧ (h : ℝ) * Int.fract x < bx.val + 1 := bin_bounds hh x
  have hy : (byn.val : ℝ) ≤ h * Int.fract y ∧ (h : ℝ) * Int.fract y < byn.val + 1 := bin_bounds hh y
  have hb : byn.val ≤ bx.val := Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg h))
  have hd : (bx - byn).val = bx.val - byn.val := by
    rw [Fin.val_sub, show h - byn.val + bx.val = h + (bx.val - byn.val) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hr : (byn - bx).val ≤ h - bx.val + byn.val := by rw [Fin.val_sub]; exact Nat.mod_le _ _
  let t := Int.fract x - Int.fract y
  have ht : 0 ≤ t := sub_nonneg.mpr hxy
  have ht1 : t ≤ 1 := by unfold t; linarith [Int.fract_lt_one x, Int.fract_nonneg y]
  have he : x - y = t + ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by
    unfold t
    push_cast
    linarith [Int.fract_add_floor x, Int.fract_add_floor y]
  rw [he, geom_shift]
  by_cases hhalf : t ≤ 1 / 2
  · refine le_add_of_le_of_nonneg (geom_weight h (bx - byn).val t (by rwa [abs_of_nonneg ht]) ?_)
      (weight_nonneg _ _)
    rw [hd, Nat.cast_sub hb, abs_of_nonneg ht]
    unfold t
    linarith
  · have hshift : geomNorm h t = geomNorm h (t - 1) := by
      simpa [sub_eq_add_neg] using (geom_shift h t (-1)).symm
    rw [hshift]
    refine le_add_of_nonneg_of_le (weight_nonneg _ _) (geom_weight h (byn - bx).val (t - 1) ?_ ?_)
    · rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]; linarith
    · rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]
      have hr' : ((byn - bx).val : ℝ) ≤ (h : ℝ) - bx.val + byn.val := by
        simpa only [Nat.cast_add, Nat.cast_sub bx.isLt.le] using (Nat.cast_le (α := ℝ)).mpr hr
      unfold t
      linarith

private theorem bin_pair {h : ℕ} (hh : 1 ≤ h) (x y : ℝ) :
    geomNorm h (x - y) ≤ binWeight h (phaseBin h hh x - phaseBin h hh y).val +
      binWeight h (phaseBin h hh y - phaseBin h hh x).val := by
  rcases le_total (Int.fract y) (Int.fract x) with hxy | hyx
  · exact bin_pair_forward hh x y hxy
  · rw [← neg_sub y x, geom_neg, add_comm]
    exact bin_pair_forward hh y x hyx

private theorem weight_sum (h : ℕ) :
    ∑ b : Fin h, binWeight h b.val ≤ (h : ℝ) * (2 + Real.log h) := by
  rw [Fin.sum_univ_eq_sum_range (binWeight h)]
  have hsub : Finset.range h ⊆ insert 0 (Finset.Icc 1 h) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.mem_insert, Finset.mem_Icc]
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => weight_nonneg h a)).trans ?_
  rw [Finset.sum_insert (by simp)]
  have he : ∑ a ∈ Finset.Icc 1 h, binWeight h a = (h : ℝ) * (harmonic h : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    rw [binWeight, max_eq_left ha', div_eq_mul_inv, Rat.cast_inv, Rat.cast_natCast]
  rw [he, show binWeight h 0 = (h : ℝ) by simp [binWeight]]
  linarith [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log h) (Nat.cast_nonneg (α := ℝ) h)]

private theorem bin_sum {k h B : ℕ} (hh : 1 ≤ h) (α : Fin k → ℝ)
    (hb : ∀ b : Fin h, (Finset.univ.filter fun i => phaseBin h hh (α i) = b).card ≤ B)
    (y : ℝ) : ∑ i, geomNorm h (α i - y) ≤ 4 * B * h * (2 + Real.log (h : ℝ)) := by
  let _ : NeZero h := ⟨by omega⟩
  let base := phaseBin h hh y
  let cost := fun b : Fin h => binWeight h (b - base).val + binWeight h (base - b).val
  have hc (b : Fin h) : 0 ≤ cost b := add_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
  have htotal : (∑ b, cost b) ≤ 4 * h * (2 + Real.log (h : ℝ)) := by
    unfold cost
    have hr : (∑ b : Fin h, binWeight h (b - base).val) = ∑ b : Fin h, binWeight h b.val :=
      Fintype.sum_equiv (Equiv.subRight base) _ _ (fun _ => rfl)
    have hl : (∑ b : Fin h, binWeight h (base - b).val) = ∑ b : Fin h, binWeight h b.val :=
      Fintype.sum_equiv (Equiv.subLeft base) _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, hr, hl]
    linarith [weight_sum h, Finset.sum_nonneg (s := Finset.univ) (fun b (_ : b ∈ (Finset.univ : Finset (Fin h))) => weight_nonneg h b.val)]
  calc
    _ ≤ ∑ i, cost (phaseBin h hh (α i)) := Finset.sum_le_sum fun i _ => bin_pair hh (α i) y
    _ ≤ (B : ℝ) * ∑ b, cost b := by
      rw [← Finset.sum_fiberwise Finset.univ (fun i => phaseBin h hh (α i)), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      let fiber := Finset.univ.filter fun i => phaseBin h hh (α i) = b
      calc
        _ = ∑ _i ∈ fiber, cost b := Finset.sum_congr rfl fun i hi =>
          congrArg cost (Finset.mem_filter.mp hi).2
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb b) (hc b)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg (α := ℝ) B)]

def rSign (b : Bool) : ℂ := if b then 1 else -1

private theorem sign_norm (b : Bool) : ‖rSign b‖ = 1 := by cases b <;> simp [rSign]

private theorem sign_total {k : ℕ} (f : Fin k → Fin k) :
    (∑ ε : Fin k → Bool, (∏ i, rSign (ε i)) * ∏ j, rSign (ε (f j))) =
      if Function.Bijective f then (2 : ℂ) ^ k else 0 := by
  split
  · rename_i hf
    have he (ε : Fin k → Bool) : (∏ i, rSign (ε i)) * ∏ j, rSign (ε (f j)) = 1 := by
      have hperm := (Equiv.ofBijective f hf).prod_comp (fun i => rSign (ε i))
      change (∏ j, rSign (ε (f j))) = ∏ i, rSign (ε i) at hperm
      rw [hperm, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by cases ε i <;> simp [rSign]
    simp [he]
  · rename_i hf
    have hn : ¬ Function.Surjective f := fun hs => hf ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    unfold Function.Surjective at hn
    push Not at hn
    obtain ⟨a, ha⟩ := hn
    let flip := fun ε : Fin k → Bool => fun i => if i = a then !(ε i) else ε i
    have hi : Function.Involutive flip := by
      intro ε
      funext i
      by_cases h : i = a <;> simp [flip, h]
    let term := fun ε : Fin k → Bool => (∏ i, rSign (ε i)) * ∏ j, rSign (ε (f j))
    have hflip (ε : Fin k → Bool) : term (flip ε) = -term ε := by
      have hfirst : (∏ i, rSign (flip ε i)) = -(∏ i, rSign (ε i)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ (fun i => rSign (ε i)) (Finset.mem_univ a), ← neg_mul]
        congr 1
        · simp only [flip, ite_true]
          cases ε a <;> simp [rSign]
        · exact Finset.prod_congr rfl fun i hi' => by simp [flip, (Finset.mem_erase.mp hi').1]
      unfold term
      rw [hfirst, neg_mul]
      simp only [flip, ha, ite_false]
    have he := Fintype.sum_equiv (hi.toPerm) term (fun ε => -term ε)
      (fun ε => by change term ε = -term (flip ε); rw [hflip, neg_neg])
    rw [Finset.sum_neg_distrib] at he
    exact neg_eq_self.mp he.symm

theorem rademacher_identity {k : ℕ} (A : Fin k → Fin k → ℂ) :
    (∑ σ : Equiv.Perm (Fin k), ∏ j, A j (σ j)) = (2 ^ k : ℂ)⁻¹ *
      ∑ ε : Fin k → Bool, (∏ i, rSign (ε i)) * ∏ j, ∑ i, rSign (ε i) * A j i := by
  let term := fun f : Fin k → Fin k => ∏ j, A j (f j)
  have he : (∑ σ : Equiv.Perm (Fin k), ∏ j, A j (σ j)) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin k => Function.Bijective f), term f := by
    refine Finset.sum_bij (fun σ _ => (σ : Fin k → Fin k)) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
    · exact fun σ _ τ _ heq => Equiv.ext fun i => congrFun heq i
    · exact fun f hf => ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩
  rw [he, Finset.sum_filter]
  simp_rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin k), Finset.prod_mul_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  have hsign := sign_total f
  rw [← Finset.mul_sum]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hsign]
  split <;> simp [term]

private def signedWave {k : ℕ} (α : Fin k → ℝ) (ε : Fin k → Bool) (x : ℕ) : ℂ :=
  ∑ i, rSign (ε i) * eChar (-((x : ℝ) * α i))

private theorem wave_sq {k : ℕ} (α : Fin k → ℝ) (ε : Fin k → Bool) (x : ℕ) :
    ((‖signedWave α ε x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (rSign (ε i) * conj (rSign (ε j))) * eChar ((x : ℝ) * (α j - α i)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, signedWave, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, eChar_conj, neg_neg, mul_mul_mul_comm, ← eChar_add]
  rw [mul_sub, sub_eq_neg_add]

private theorem wave_energy {k h B : ℕ} (hh : 1 ≤ h) (α : Fin k → ℝ) (ε : Fin k → Bool)
    (hb : ∀ b : Fin h, (Finset.univ.filter fun i => phaseBin h hh (α i) = b).card ≤ B) :
    ∑ x ∈ Finset.Icc 1 h, ‖signedWave α ε x‖ ^ 2 ≤
      (k : ℝ) * (4 * B * h * (2 + Real.log (h : ℝ))) := by
  have he : ((∑ x ∈ Finset.Icc 1 h, ‖signedWave α ε x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (rSign (ε i) * conj (rSign (ε j))) *
        ∑ x ∈ Finset.Icc 1 h, eChar ((x : ℝ) * (α j - α i)) := by
    rw [Complex.ofReal_sum]
    simp_rw [wave_sq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have hn := congrArg norm he
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hn
  rw [hn]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k, (4 : ℝ) * B * h * (2 + Real.log (h : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans (le_trans ?_ (bin_sum hh α hb (α i)))
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_mul, RCLike.norm_conj, sign_norm, sign_norm, one_mul, one_mul]
      exact le_rfl
    _ = _ := by simp

private theorem prod_from_energy {k : ℕ} (a : Fin k → ℝ) {d : ℝ} (hd : 0 < d)
    (henergy : ∑ j, a j ^ 2 ≤ (k : ℝ) * d ^ 2) : ∏ j, a j ≤ d ^ k := by
  let ratio := fun j => a j ^ 2 / d ^ 2
  have hle : (∏ j, ratio j) ≤ ∏ j, Real.exp (ratio j - 1) := by
    apply Finset.prod_le_prod₀ (fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
    intro j _
    simpa using Real.add_one_le_exp (ratio j - 1)
  have hexp : Real.exp (∑ j, (ratio j - 1)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [Finset.sum_sub_distrib, sub_nonpos, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    unfold ratio
    rw [← Finset.sum_div]
    exact (div_le_iff₀ (by positivity : 0 < d ^ 2)).mpr henergy
  rw [Real.exp_sum] at hexp
  have hprod := hle.trans hexp
  unfold ratio at hprod
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_le_one (by positivity : 0 < (d ^ 2) ^ k), Finset.prod_pow, ← pow_mul, mul_comm 2 k, pow_mul] at hprod
  exact le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs]))

private theorem signed_product_bound {k h B : ℕ} (hh : 1 ≤ h) (hB : 1 ≤ B)
    (T : Fin k → ℕ) (hinj : Function.Injective T) (hrange : ∀ j, 1 ≤ T j ∧ T j ≤ h)
    (α : Fin k → ℝ) (hb : ∀ b : Fin h, (Finset.univ.filter fun i => phaseBin h hh (α i) = b).card ≤ B)
    (ε : Fin k → Bool) :
    ‖(∏ i, rSign (ε i)) * ∏ j, signedWave α ε (T j)‖ ≤
      (2 * Real.sqrt ((B : ℝ) * h * (2 + Real.log h))) ^ k := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ h by exact_mod_cast hh)
  rw [norm_mul, norm_prod, norm_prod]
  simp only [sign_norm, Finset.prod_const_one, one_mul]
  apply prod_from_energy _ (by positivity)
  have hs : Finset.univ.image T ⊆ Finset.Icc 1 h := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr (hrange j)
  have he : (∑ x ∈ Finset.univ.image T, ‖signedWave α ε x‖ ^ 2) ≤
      ∑ x ∈ Finset.Icc 1 h, ‖signedWave α ε x‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
  rw [Finset.sum_image hinj.injOn] at he
  refine (he.trans (wave_energy hh α ε hb)).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

private theorem factorial_scale {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    (k.factorial : ℝ)⁻¹ * d ^ k ≤ (d * Real.exp 1 / (k : ℝ)) ^ k := by
  have hp : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have he : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * k.factorial := by
    rw [← Real.exp_nat_mul, mul_one, ← div_le_iff₀ hp]
    exact Real.pow_div_factorial_le_exp _ (by positivity) _
  rw [← div_eq_inv_mul, div_pow, mul_pow, div_le_div_iff₀ hp (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg hd k)

theorem tensor_perm_avg_bound
    (k h B : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h) (hB : 1 ≤ B)
    (T : Fin k → ℕ) (hTinj : Function.Injective T) (hTrange : ∀ j, 1 ≤ T j ∧ T j ≤ h)
    (α : Fin k → ℝ)
    (hbin : ∀ b : Fin h, (Finset.univ.filter (fun i : Fin k =>
      (b.val : ℝ) / (h : ℝ) ≤ Int.fract (α i) ∧ Int.fract (α i) < ((b.val + 1 : ℕ) : ℝ) / (h : ℝ))).card ≤ B) :
    ‖((Nat.factorial k : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin k), ∏ j : Fin k, eChar (-((T j : ℝ) * α (σ j)))‖ ≤
      (2 * Real.exp 1 * Real.sqrt ((B : ℝ) * (h : ℝ) * (2 + Real.log (h : ℝ))) / (k : ℝ)) ^ k := by
  let d := 2 * Real.sqrt ((B : ℝ) * h * (2 + Real.log h))
  have hb (b : Fin h) : (Finset.univ.filter fun i => phaseBin h hh (α i) = b).card ≤ B := by
    simpa only [phaseBin_eq_iff hh] using hbin b
  let A := fun j i => eChar (-((T j : ℝ) * α i))
  have hperm : ‖∑ σ : Equiv.Perm (Fin k), ∏ j, A j (σ j)‖ ≤ d ^ k := by
    rw [rademacher_identity A, norm_mul, norm_inv, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
      inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ε : Fin k → Bool, d ^ k :=
        Finset.sum_le_sum fun ε _ => signed_product_bound hh hB T hTinj hTrange α hb ε
      _ = _ := by simp
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_right_comm 2 (Real.exp 1)]
  exact (mul_le_mul_of_nonneg_left hperm (by positivity)).trans
    (factorial_scale hk (show 0 ≤ d by unfold d; positivity))

def lightRows (h B : ℕ) (hh : 1 ≤ h) (α : Fin r → ℝ) : Finset (Fin r) :=
  Finset.univ.filter fun i =>
    (Finset.univ.filter fun j => phaseBin h hh (α j) = phaseBin h hh (α i)).card ≤ B

private theorem selected_bins {k h B : ℕ} (hh : 1 ≤ h) (α : Fin r → ℝ)
    (L : Finset (Fin r)) (hL : L ⊆ lightRows h B hh α) (eL : Fin k ≃ ↥L) (b : Fin h) :
    (Finset.univ.filter fun i : Fin k => (b.val : ℝ) / h ≤ Int.fract (α (eL i).val) ∧
      Int.fract (α (eL i).val) < ((b.val + 1 : ℕ) : ℝ) / h).card ≤ B := by
  simp_rw [← phaseBin_eq_iff hh]
  let fiber := Finset.univ.filter fun i : Fin k => phaseBin h hh (α (eL i).val) = b
  rcases fiber.eq_empty_or_nonempty with hempty | ⟨i, hi⟩
  · change fiber.card ≤ B
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  have hb := (Finset.mem_filter.mp (hL (eL i).property)).2
  rw [(Finset.mem_filter.mp hi).2] at hb
  refine le_trans ?_ hb
  apply Finset.card_le_card_of_injOn (fun j => (eL j).val)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · exact (Subtype.val_injective.comp eL.injective).injOn

private theorem perm_condition {k : ℕ} (f : Equiv.Perm (Fin r) → ℂ)
    (move : Equiv.Perm (Fin k) → Equiv.Perm (Fin r)) (bound : ℝ)
    (hlocal : ∀ σ, ‖(k.factorial : ℂ)⁻¹ * ∑ τ, f (σ * move τ)‖ ≤ bound) :
    ‖(r.factorial : ℂ)⁻¹ * ∑ σ, f σ‖ ≤ bound := by
  let inner := fun σ => (k.factorial : ℂ)⁻¹ * ∑ τ, f (σ * move τ)
  have he : ∑ σ, inner σ = ∑ σ, f σ := by
    unfold inner
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hre (τ) : ∑ σ, f (σ * move τ) = ∑ σ, f σ :=
      Fintype.sum_equiv (Equiv.mulRight (move τ)) _ _ (fun _ => rfl)
    simp_rw [hre]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast (Nat.factorial_pos k).ne')]
  rw [← he, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (show (0 : ℝ) < r.factorial by exact_mod_cast Nat.factorial_pos r)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), bound := Finset.sum_le_sum fun σ _ => hlocal σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem tensor_light_bin_bound (k h B : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h) (hB : 1 ≤ B)
    (T : Fin r → ℕ) (hTinj : Function.Injective T) (hTrange : ∀ j, 1 ≤ T j ∧ T j ≤ h)
    (α : Fin r → ℝ) (hlight : k ≤ (lightRows h B hh α).card) :
    ‖(r.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin r), ∏ i, eChar (-((T (σ i) : ℝ) * α i))‖ ≤
      (2 * Real.exp 1 * Real.sqrt ((B : ℝ) * h * (2 + Real.log h)) / k) ^ k := by
  obtain ⟨L, hL, hc⟩ := Finset.exists_subset_card_eq hlight
  let eL : Fin k ≃ ↥L := (Fintype.equivFinOfCardEq ((Fintype.card_coe L).trans hc)).symm
  let move := fun τ : Equiv.Perm (Fin k) => Equiv.Perm.extendDomain τ.symm eL
  refine perm_condition (fun σ => ∏ i, eChar (-((T (σ i) : ℝ) * α i))) move _ ?_
  intro σ
  let U := fun j => T (σ (eL j).val)
  let β := fun i => α (eL i).val
  let f := fun ρ : Equiv.Perm (Fin r) => fun i => eChar (-((T (ρ i) : ℝ) * α i))
  let outside := ∏ i ∈ Lᶜ, f σ i
  have hn : ‖outside‖ = 1 := by simp [outside, f, norm_prod, norm_eChar]
  have he (τ : Equiv.Perm (Fin k)) : (∏ i, f (σ * move τ) i) =
      (∏ j, eChar (-((U j : ℝ) * β (τ j)))) * outside := by
    rw [← Finset.prod_mul_prod_compl L]
    congr 1
    · symm
      refine Finset.prod_bij (fun j _ => (eL (τ j)).val) (fun j _ => (eL (τ j)).property) ?_ ?_ ?_
      · exact fun _ _ _ _ hj => τ.injective (eL.injective (Subtype.ext hj))
      · intro i hi
        obtain ⟨j, hj⟩ := (τ.trans eL).surjective ⟨i, hi⟩
        exact ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩
      · intro j _
        unfold f move
        rw [Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_image, τ.symm_apply_apply]
    · apply Finset.prod_congr rfl
      intro i hi
      unfold f move
      rw [Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype _ _ (Finset.mem_compl.mp hi)]
  change ‖(k.factorial : ℂ)⁻¹ * ∑ τ, ∏ i, f (σ * move τ) i‖ ≤ _
  simp_rw [he]
  rw [← Finset.sum_mul, ← mul_assoc, norm_mul, hn, mul_one]
  exact tensor_perm_avg_bound k h B hk hh hB U
    (hTinj.comp (σ.injective.comp (Subtype.val_injective.comp eL.injective)))
    (fun j => hTrange _) β (selected_bins hh α L hL eL)

theorem crtCover_avgChar_le {Q : ℕ} {q : Fin r → ℕ} (hQ : 1 ≤ Q) (hq : ∀ i, 0 < q i)
    (eS : Fin r ≃ ↥S) (l : ℤ) (k h B : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h) (hB : 1 ≤ B)
    (hS : S ⊆ Finset.Icc 1 h)
    (hlight : k ≤ (lightRows h B hh (fun i => (l : ℝ) * crtCoeff Q q i / (q i : ℝ))).card) :
    ‖avgChar (crtModulus Q q) (crtCover Q q eS) l‖ ≤
      (2 * Real.exp 1 * Real.sqrt ((B : ℝ) * h * (2 + Real.log h)) / k) ^ k := by
  let α := fun i => (l : ℝ) * crtCoeff Q q i / (q i : ℝ)
  let T := fun j => (eS j).val
  have he (σ : Equiv.Perm (Fin r)) :
      eChar ((l : ℝ) * (crtCover Q q eS σ : ℝ) / crtModulus Q q) =
        ∏ i, eChar (-((T (σ i) : ℝ) * α i)) := by
    rw [crtCover_char_formula hQ hq]
    apply Finset.prod_congr rfl
    intro i _
    unfold T α
    congr 1
    ring
  rw [avgChar, Fintype.card_perm, Fintype.card_fin]
  simp_rw [he]
  exact tensor_light_bin_bound k h B hk hh hB T (Subtype.val_injective.comp eS.injective)
    (fun j => Finset.mem_Icc.mp (hS (eS j).property)) α hlight

end

end Conjectures.Erdos.P1101
