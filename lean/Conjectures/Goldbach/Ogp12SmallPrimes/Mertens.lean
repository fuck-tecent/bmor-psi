import Conjectures.Goldbach.Ogp12SmallPrimes.Correction
import Conjectures.Goldbach.KcTargetLem109AllCharactersV2.Core

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset ArithmeticFunction Filter
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (firstTerms logarithmic_power power_saving log_large)
noncomputable section

def quadraticCharacter (δ : ℕ) [NeZero (4 * δ)] : DirichletCharacter ℂ (4 * δ) where
  toFun r := (twist δ r.val : ℂ)
  map_one' := by rw [ZMod.val_one_eq_one_mod, twist_mod]; simp [twist]
  map_mul' a b := by rw [ZMod.val_mul, twist_mod, twist_mul_all, Complex.ofReal_mul]
  map_nonunit' a ha := by
    have hn : ¬a.val.Coprime (4 * δ) := fun h => ha (by
      simpa using (ZMod.isUnit_iff_coprime a.val (4 * δ)).mpr h)
    simp [twist, hn]

lemma masked_character {δ : ℕ} (hδ : 0 < δ) (t : Bool) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 4 * δ ∧ ∃ χ : DirichletCharacter ℂ m,
      ∀ n : ℕ, χ (n : ZMod m) = ((if t then twist δ n else 1 : ℝ) : ℂ) := by
  cases t with
  | false =>
    refine ⟨1, by decide, by omega, 1, fun n => ?_⟩
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_one_right n))]
    simp
  | true =>
    let : NeZero (4 * δ) := ⟨by omega⟩
    refine ⟨4 * δ, by omega, le_rfl, quadraticCharacter δ, fun n => ?_⟩
    change (twist δ (n : ZMod (4 * δ)).val : ℂ) = (twist δ n : ℂ)
    rw [ZMod.val_natCast, twist_mod]

lemma masked_sum {δ m : ℕ} {t : Bool} {χ : DirichletCharacter ℂ m}
    (he : ∀ n : ℕ, χ (n : ZMod m) = ((if t then twist δ n else 1 : ℝ) : ℂ)) (q N : ℕ) :
    (afSum (maskedMu δ q t) N : ℂ) = ∑ n ∈ Icc 1 N,
      χ (n : ZMod m) * (if n.Coprime (δ * q) then (1 : ℂ) else 0) * (moebius n : ℂ) := by
  rw [afSum, Complex.ofReal_sum, show Ioc 0 N = Icc 1 N by ext; simp; omega]
  refine sum_congr rfl fun n _ => ?_
  rw [he]
  simp only [maskedMu, restrictAF, coe_mk, intCoe_apply, Complex.ofReal_mul, Complex.ofReal_intCast]
  change ((if n.Coprime (δ * q) then (if t then twist δ n else 1) else 0 : ℝ) : ℂ) * _ = _
  split_ifs <;> simp

lemma primitive_grh : GoldbachQuasiRh.q7f (1 / 2) := by
  intro q _ χ s _ hs hs' hz
  exact (CubicTracePrefix.dirichlet_grh_of_erh q χ s hs hs' hz).le

def maskCost (C : ℝ) (δ q : ℕ) := C * (8 * (δ : ℝ) ^ 2 * q) ^ (1 / 128 : ℝ)

theorem masked_prefix : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ q : ℕ, 0 < δ → 0 < q → ∀ t : Bool,
    PowerPrefix (maskedMu δ q t) (maskCost C δ q) := by
  obtain ⟨C, hC, h⟩ := GoldbachQuasiRh.q9r (le_refl (1 / 2 : ℝ)) (by norm_num)
    primitive_grh (by norm_num : (0 : ℝ) < 1 / 128)
  refine ⟨C, hC, ?_⟩
  intro δ q hδ hq t N
  have hC0 : 0 < C := by linarith
  rcases eq_zero_or_pos N with rfl | hN
  · simp only [afSum, Ioc_self, sum_empty, abs_zero]; unfold maskCost; positivity
  obtain ⟨m, hm, hle, χ, he⟩ := masked_character hδ t
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero (δ * q) := ⟨(Nat.mul_pos hδ hq).ne'⟩
  have hh := h m (δ * q) N hN χ 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one, abs_zero, add_zero,
    ← masked_sum he, Complex.norm_real, Real.norm_eq_abs] at hh
  refine hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC0.le) ?_ (by positivity)
    (by unfold maskCost; positivity))
  · apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    push_cast
    have hm' : (m : ℝ) ≤ 4 * δ := by exact_mod_cast hle
    linarith only [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ (δ : ℝ) * q)]
  · exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) (by
      unfold GoldbachQuasiRh.q0a; norm_num)

def residualCost (C : ℝ) := 3 * C * hyperbolaCost * massConstant

lemma root_prefix {δ q : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : Bool, PowerPrefix (maskedMu δ q t) B) (N : ℕ) :
    |firstTerms (rootMu δ q) N| ≤ residualCost B * (N : ℝ) ^ (15 / 16 : ℝ) := by
  have hh := hyperbola hB (maskedMu_bound δ q false) (maskedMu_bound δ q true) (h false) (h true)
  have hc := hyperbolaCost_nonneg
  have he : firstTerms (rootMu δ q) N = afSum (rootAF δ q) N := by
    rw [afSum, show Ioc 0 N = Icc 1 N by ext; simp; omega]; rfl
  rw [he, rootAF_eq, afSum, sum_Ioc_mul_eq_sum_sum]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right
    (mass_bound δ q N) (by positivity : 0 ≤ 3 * B * (N : ℝ) ^ (15 / 16 : ℝ) * hyperbolaCost)).trans_eq
    (by unfold residualCost; ring)))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (mem_Ioc.mp hd).1
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hh (N / d)) (abs_nonneg _)).trans ?_
  have hpow := Real.rpow_le_rpow (by positivity) (Nat.cast_div_le (α := ℝ) (m := N) (n := d))
    (by norm_num : (0 : ℝ) ≤ 15 / 16)
  rw [Real.div_rpow (by positivity) hd'.le] at hpow
  unfold residualMass
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 3 * B)) hc) (abs_nonneg _)).trans_eq (by ring)

theorem root_mertens (E : ℝ) : MertensSaving E := by
  obtain ⟨C, hC, hp⟩ := masked_prefix
  intro J
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hcast.eventually (eventually_ge_atTop 8), hcast.eventually (small_bound E),
    hcast.eventually (power_saving (by norm_num : (31 / 32 : ℝ) < 1) (residualCost C) 0 J)]
    with N hn hd hsave
  intro δ hδ hδ' q hq hq'
  have hC0 : 0 < C := by linarith
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hn0 : (0 : ℝ) < N := by linarith
  have hδN := (hd δ hδ').trans ((Real.rpow_le_rpow_of_exponent_le hn1
    (by norm_num : (3 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hqN := hq'.trans ((Real.rpow_le_rpow_of_exponent_le hn1
    (by norm_num : (4 / 9 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hsize : 8 * (δ : ℝ) ^ 2 * q ≤ (N : ℝ) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (mul_le_mul (mul_le_mul hn (pow_le_pow_left₀ (by positivity) hδN 2) (by positivity)
      (by positivity)) hqN (by positivity) (by positivity)).trans_eq (by ring)
  have hsmall := Real.rpow_le_rpow (by positivity) hsize (by norm_num : (0 : ℝ) ≤ 1 / 128)
  rw [← Real.rpow_mul hn0.le] at hsmall
  rw [pow_zero, mul_one, show (31 / 32 : ℝ) = 4 * (1 / 128) + 15 / 16 by norm_num,
    Real.rpow_add hn0] at hsave
  have hc := hyperbolaCost_nonneg
  have hm := massConstant_pos
  refine (root_prefix (by unfold maskCost; positivity) (hp δ q hδ hq) N).trans (le_trans ?_ hsave)
  unfold residualCost maskCost
  rw [← mul_assoc _ ((N : ℝ) ^ (4 * (1 / 128) : ℝ))]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ (N : ℝ) ^ (15 / 16 : ℝ))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsmall hC0.le) (by norm_num : (0 : ℝ) ≤ 3)) hc) hm.le).trans_eq (by ring)

theorem typeI_estimate {θ E : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (hE : 0 ≤ E) :
    UnitSaving θ E (FirstError θ) :=
  first_estimate hθ hθ' (typeI_coefficient_saving (series_saving hE (root_mertens _)) hθ hθ')

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
