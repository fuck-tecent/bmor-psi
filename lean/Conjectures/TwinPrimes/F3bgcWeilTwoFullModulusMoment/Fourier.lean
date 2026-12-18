import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Euler
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.GaussSum

namespace FullMoment
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Type} [Field F] [Fintype F]

/- The Fourier chain argument follows Zhang 2026, Lemma 2.6, after Alpöge.
   Each vertex may carry an arbitrary single-variable additive phase. -/
theorem chain_parseval (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h : F) (hh : h ≠ 0) (w : F → ℂ) :
    (∑ y, ‖∑ a, w a * ψ (h * (y * a))‖ ^ 2) =
      (Fintype.card F : ℝ) * (∑ a, ‖w a‖ ^ 2) := by
  have hgram (a b : F) :
      (∑ y, ψ (h * (y * a)) * conj (ψ (h * (y * b)))) =
        if a = b then (Fintype.card F : ℂ) else 0 := by
    have step (y : F) :
        ψ (h * (y * a)) * conj (ψ (h * (y * b))) = ψ (y * (h * (a - b))) := by
      rw [← Complex.inv_eq_conj (ψ.norm_apply _), ← div_eq_mul_inv, ← ψ.map_sub_eq_div]
      congr 1
      ring
    simp_rw [step]
    rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ)]
    simp [hh, sub_eq_zero]
  have hexp (z : F → ℂ) :
      ((‖∑ a, z a‖^2 : ℝ) : ℂ) = ∑ a, ∑ b, z a * conj (z b) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    simp_rw [mul_sum]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [hexp, map_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have he (b : F) :
      (∑ y, w a * ψ (h * (y * a)) * (conj (w b) * conj (ψ (h * (y * b))))) =
        w a * conj (w b) * (if a = b then (Fintype.card F : ℂ) else 0) := by
    rw [← hgram a b, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he, mul_ite, mul_zero]
  rw [sum_ite_eq (s := univ)]
  simp only [mem_univ, ite_true, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

def chainPhase : {k : ℕ} → (Fin k → F → F) → F → (Fin k → F) → F
  | 0, _, _, _ => 0
  | _+1, g, y, x => y * x 0 + (g 0 (x 0) +
      chainPhase (fun i => g i.succ) (x 0) (fun i => x i.succ))

def chainValue (ψ : AddChar F ℂ) (h : F) (f : F → ℂ) {k : ℕ}
    (g : Fin k → F → F) (y : F) : ℂ :=
  ∑ x : Fin k → F, (∏ i, f (x i)) * ψ (h * chainPhase g y x)

lemma chain_step (ψ : AddChar F ℂ) (h : F) (f : F → ℂ) {k : ℕ}
    (g : Fin (k+1) → F → F) (y : F) :
    chainValue ψ h f g y = ∑ a : F,
      (f a * ψ (h * g 0 a) * chainValue ψ h f (fun i : Fin k => g i.succ) a) *
      ψ (h * (y * a)) := by
  unfold chainValue
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => F)), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  change (∏ i : Fin (k+1), f (Fin.cons (α := fun _ => F) a x i)) *
    ψ (h * chainPhase g y (Fin.cons (α := fun _ => F) a x)) = _
  rw [Fin.prod_univ_succ]
  simp only [chainPhase, Fin.cons_zero, Fin.cons_succ, mul_add, ψ.map_add_eq_mul]
  ring

omit [Fintype F] in
theorem chainPhase_eq {k : ℕ} (g : Fin (k+1) → F → F)
    (y : F) (x : Fin (k+1) → F) :
    chainPhase g y x =
      y * x 0 + (∑ i, g i (x i)) + ∑ i : Fin k, x i.castSucc * x i.succ := by
  induction k generalizing y with
  | zero => simp [chainPhase]
  | succ k ih =>
    have h := ih (fun i => g i.succ) (x 0) (fun i => x i.succ)
    rw [chainPhase, h, Fin.sum_univ_succ (fun i => g i (x i)),
      Fin.sum_univ_succ (fun i : Fin (k+1) => x i.castSucc * x i.succ)]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ]
    ring

theorem chain_energy (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h : F) (hh : h ≠ 0)
    (f : F → ℂ) (C : ℝ) (hf : ∀ a, ‖f a‖ ≤ C * Real.sqrt (Fintype.card F))
    {k : ℕ} (g : Fin k → F → F) :
    (∑ y, ‖chainValue ψ h f g y‖ ^ 2) ≤
      (C ^ k * (Fintype.card F : ℝ) ^ k * Real.sqrt (Fintype.card F)) ^ 2 := by
  induction k with
  | zero =>
    simp [chainValue, chainPhase, Real.sq_sqrt]
  | succ k ih =>
    let z := chainValue ψ h f (fun i : Fin k => g i.succ)
    let q : ℝ := Fintype.card F
    have hq : 0 ≤ q := Nat.cast_nonneg _
    simp_rw [chain_step ψ h f g]
    rw [chain_parseval ψ hψ h hh]
    refine le_trans (b := q * ((C * Real.sqrt q)^2 * (∑ a, ‖z a‖ ^ 2))) ?_ ?_
    · refine mul_le_mul_of_nonneg_left ?_ hq
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [norm_mul, norm_mul, ψ.norm_apply, mul_one, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf a) _) (sq_nonneg _)
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ih (fun i => g i.succ)) (sq_nonneg _)) hq).trans ?_
      change q * ((C * Real.sqrt q)^2 * (C^k * q^k * Real.sqrt q)^2) ≤
        (C^(k+1) * q^(k+1) * Real.sqrt q)^2
      rw [pow_succ C, pow_succ q]
      simp only [mul_pow, Real.sq_sqrt hq]
      exact le_of_eq (by ring)

theorem chain_bound (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h : F) (hh : h ≠ 0)
    (f : F → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ a, ‖f a‖ ≤ C * Real.sqrt (Fintype.card F))
    {k : ℕ} (g : Fin k → F → F) (y : F) :
    ‖chainValue ψ h f g y‖ ≤
      C ^ k * (Fintype.card F : ℝ) ^ k * Real.sqrt (Fintype.card F) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact (single_le_sum (f := fun b => ‖chainValue ψ h f g b‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ y)).trans (chain_energy ψ hψ h hh f C hf g)

def chainSlice (f : F → ℂ) {k : ℕ} (g : Fin k → F → F) (c : F) : ℂ :=
  ∑ x : Fin k → F with chainPhase g 0 x + c = 0, ∏ i, f (x i)

theorem chain_identity (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (f : F → ℂ) {k : ℕ} (g : Fin k → F → F) (c : F) :
    (∑ x, f x)^k - Fintype.card F * chainSlice f g c =
      -∑ h ∈ univ.erase (0 : F), chainValue ψ h f g 0 * ψ (h * c) := by
  have hz : chainValue ψ 0 f g 0 * ψ (0 * c) = (∑ a, f a)^k := by
    simp [chainValue, Fintype.sum_pow]
  have hfull :
      (∑ h, chainValue ψ h f g 0 * ψ (h * c)) =
        (Fintype.card F : ℂ) * chainSlice f g c := by
    unfold chainSlice chainValue
    simp_rw [sum_mul, mul_assoc, ← ψ.map_add_eq_mul, ← mul_add]
    rw [sum_comm, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ)]
    split <;> simp [mul_comm]
  rw [← hfull, ← sum_erase_add _ (fun h => chainValue ψ h f g 0 * ψ (h * c))
    (mem_univ (0 : F)), hz]
  ring

theorem chain_remainder_bound (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (f : F → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ a, ‖f a‖ ≤ C * Real.sqrt (Fintype.card F))
    {k : ℕ} (g : Fin k → F → F) (c : F) :
    ‖(∑ x, f x)^k - Fintype.card F * chainSlice f g c‖ ≤
      C^k * (Fintype.card F : ℝ) ^ ((k : ℝ) + 3 / 2) := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [chain_identity ψ hψ, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (s := univ.erase (0 : F))
    (g := fun _ => C^k * q^k * Real.sqrt q) (fun h hh => ?_)).trans ?_
  · rw [norm_mul, ψ.norm_apply, mul_one]
    exact chain_bound ψ hψ h (mem_erase.mp hh).1 f C hC hf g 0
  · rw [sum_const, nsmul_eq_mul]
    have hc : ((univ.erase (0 : F)).card : ℝ) ≤ q := by
      exact Nat.cast_le.mpr (card_le_univ _)
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq ?_)
    change q * (C^k * q^k * Real.sqrt q) = C^k * q ^ ((k : ℝ) + 3 / 2)
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hq,
      Real.rpow_natCast, Real.rpow_add hq, Real.rpow_one, Real.sqrt_eq_rpow]
    ring

end
end FullMoment

namespace FullMoment
open Finset
open scoped Classical

lemma isolate_values {ι : Type} [Fintype ι] (z : ι → ℂ) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 1 ≤ n → ‖∑ i, z i ^ n‖ ≤ C * R^n) (s : Finset ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
      ‖∑ i, (∏ u ∈ s, (z i - u)) * z i ^ n‖ ≤ B * R^n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨C, hC, by simpa using h⟩
  | @insert u s hu ih =>
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨B * (R+‖u‖), by positivity, fun n hn => ?_⟩
    let a := fun i => ∏ v ∈ s, (z i - v)
    have he (i : ι) :
        (∏ v ∈ insert u s, (z i - v)) * z i ^ n =
          a i * z i^(n+1) - u * (a i * z i^n) := by
      rw [prod_insert hu]
      unfold a
      ring
    simp_rw [he]
    rw [sum_sub_distrib, ← mul_sum]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (hb _ (by omega : 1 ≤ n+1))
      (mul_le_mul_of_nonneg_left (hb n hn) (norm_nonneg _))).trans ?_
    exact le_of_eq (by ring)

theorem norm_le_of_power_traces {ι : Type} [Fintype ι] (z : ι → ℂ) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 1 ≤ n → ‖∑ i, z i ^ n‖ ≤ C * R^n) (i : ι) :
    ‖z i‖ ≤ R := by
  let s := (univ.image z).erase (z i)
  let v := ∏ u ∈ s, (z i - u)
  have hv : v ≠ 0 := by
    exact prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr (Ne.symm (mem_erase.mp hu).1)
  let w := univ.filter fun j => z j = z i
  have hw : 0 < w.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hpos : 0 < (w.card:ℝ) * ‖v‖ := mul_pos (by exact_mod_cast hw) (norm_pos_iff.mpr hv)
  obtain ⟨B,hB,hb⟩ := isolate_values z hR hC h s
  have hb' (n : ℕ) (hn : 1 ≤ n) : (w.card:ℝ) * ‖v‖ * ‖z i‖^n ≤ B * R^n := by
    have he : ∑ j, (∏ u ∈ s, (z j - u)) * z j ^ n = ∑ _j ∈ w, v * z i ^ n := by
      rw [show w = univ.filter (fun j => z j = z i) by rfl, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : z j = z i
      · rw [ite_eq_left hj, hj]
      · have hm : z j ∈ s := mem_erase.mpr ⟨hj, mem_image.mpr ⟨j, mem_univ _,rfl⟩⟩
        rw [ite_eq_right hj, prod_eq_zero hm (sub_self _), zero_mul]
    have ht := hb n hn
    rw [he, sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast, norm_mul, norm_pow,
      ← mul_assoc] at ht
    exact ht
  by_contra! hc
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B / ((w.card:ℝ) * ‖v‖))
    ((one_lt_div hR).mpr hc)
  have hh := hn.trans_le (pow_le_pow_right₀ ((one_lt_div hR).mpr hc).le
    (Nat.le_succ n))
  rw [div_pow, div_lt_div_iff₀ hpos (by positivity), mul_comm (‖z i‖ ^ _)] at hh
  exact (not_lt_of_ge (hb' _ (Nat.succ_pos n))) hh

lemma tensor_exponent (x : ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, 0 < d ∧
      (x^k)^d ≤ (((3:ℝ)^((k:ℝ) + 3/2))^d)) :
    x ≤ 3 := by
  by_contra! hc
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((3:ℝ)^((3:ℝ)/2))
    ((one_lt_div (by norm_num : (0:ℝ) < 3)).mpr hc)
  let k := m+1
  have hk : 1 ≤ k := Nat.succ_pos m
  have hh := hm.trans_le (pow_le_pow_right₀
    ((one_lt_div (by norm_num : (0:ℝ) < 3)).mpr hc).le (Nat.le_succ m))
  rw [div_pow, lt_div_iff₀ (by positivity), mul_comm, ← Real.rpow_natCast 3,
    ← Real.rpow_add (by norm_num : (0:ℝ)<3)] at hh
  obtain ⟨d,hd,hu⟩ := h k hk
  exact (not_lt_of_ge hu) (pow_lt_pow_left₀ hh (by positivity) hd.ne')

end FullMoment

namespace FullMoment
open Polynomial Finset
open scoped Classical
noncomputable section

def fiberFn {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F] [DecidableEq F]
    {ι : Type} [Fintype ι] (b : ι → Poly) (Δ : Poly) (t : F) : ℂ :=
  if aeval t Δ ≠ 0 then (rootSum b t : ℂ) else 0

def chainDifference {r k j : ℕ} (b : Fin (2*r) → Poly) (Δ : Poly)
    (g : Fin k → GaloisField 3 j → GaloisField 3 j) (c : GaloisField 3 j) : ℂ := by
  let : Fintype (GaloisField 3 j) := Fintype.ofFinite _
  exact (surface b Δ j)^k - (3:ℂ)^j * chainSlice (fiberFn b Δ) g c

lemma card_extension {j : ℕ} (hj : 1 ≤ j) [Fintype (GaloisField 3 j)] :
    Fintype.card (GaloisField 3 j) = 3^j := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 3 j (by omega)

lemma surface_sum {j r : ℕ} (b : Fin (2*r) → Poly) (Δ : Poly)
    [Fintype (GaloisField 3 j)] : surface b Δ j = ∑ t : GaloisField 3 j, fiberFn b Δ t := by
  have he : (inferInstance : Fintype (GaloisField 3 j)) = Fintype.ofFinite _ := Subsingleton.elim _ _
  cases he.symm
  unfold surface
  dsimp only
  rw [sum_filter]
  rfl

lemma surface_rough {j r : ℕ} (hj : 1 ≤ j) (b : Fin (2*r) → Poly) (Δ : Poly) :
    ‖surface b Δ j‖ ≤ (9:ℝ)^j := by
  let : Fintype (GaloisField 3 j) := Fintype.ofFinite _
  rw [surface_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _t : GaloisField 3 j, (3:ℝ)^j) (sum_le_sum fun t _ => ?_) ?_
  · unfold fiberFn
    split
    · rw [Complex.norm_real, Real.norm_eq_abs, rootSum]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (b := ∑ _x : GaloisField 3 j, (1:ℝ)) (sum_le_sum fun x _ =>
        Chowla02.quad_abs_le_one _) ?_
      simp [card_extension hj]
    · rw [norm_zero]
      positivity
  · rw [sum_const, card_univ, card_extension hj, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num

lemma chainDifference_bound {r k j : ℕ} (hj : 1 ≤ j) (b : Fin (2*r) → Poly) (Δ : Poly)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i l, p ∣ b i - b l → b i = b l)
    (g : Fin k → GaloisField 3 j → GaloisField 3 j) (c : GaloisField 3 j) :
    ‖chainDifference b Δ g c‖ ≤ (33*(r:ℝ))^k * ((3:ℝ)^((k:ℝ) + 3/2))^j := by
  let : Fintype (GaloisField 3 j) := Fintype.ofFinite _
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : GaloisField 3 j) ≠ 0)
  have hψ' : ψ ≠ 1 := by intro he; exact hψ (by rw [he]; rfl)
  have hpt (a : GaloisField 3 j) :
      ‖fiberFn b Δ a‖ ≤ (33*(r:ℝ)) * Real.sqrt (Fintype.card (GaloisField 3 j)) := by
    unfold fiberFn
    split
    · rename_i ha
      rw [Complex.norm_real, Real.norm_eq_abs, card_extension hj, Nat.cast_pow, Nat.cast_ofNat,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num), mul_one_div]
      exact rootSum_good b Δ hodd hsep (card_extension hj) a ha
    · rw [norm_zero]
      positivity
  have h := chain_remainder_bound ψ hψ' _ _ (by positivity : 0 ≤ 33*(r:ℝ)) hpt g c
  rw [card_extension hj, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (j:ℝ),
    Real.rpow_mul_natCast (by norm_num)] at h
  unfold chainDifference
  rw [surface_sum]
  exact h

end
end FullMoment

namespace FullMoment
open Finset
open scoped Classical

structure SurfaceSpectrum {r : ℕ} (b : Fin (2*r) → Poly) (Δ : Poly) where
  npos : ℕ
  nneg : ℕ
  top : Fin npos → ℂ
  low : Fin nneg → ℂ
  trace_eq : ∀ j : ℕ, 1 ≤ j → surface b Δ j = (∑ i, top i ^ j) - ∑ i, low i ^ j
  detection : ∀ k : ℕ, 1 ≤ k → ∃ (d : ℕ), 0 < d ∧ ∃ (m : ℕ) (z : Fin m → ℂ),
    (∀ i, ∃ l, z l = (top i ^ k) ^ d) ∧
    ∀ u : ℕ, 1 ≤ u → ∃ (g : Fin k → GaloisField 3 (d*u) → GaloisField 3 (d*u))
      (c : GaloisField 3 (d*u)), (∑ l, z l ^ u) = chainDifference b Δ g c

namespace SurfaceSpectrum
variable {r : ℕ} {b : Fin (2*r) → Poly} {Δ : Poly}

theorem top_bound (s : SurfaceSpectrum b Δ)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i l, p ∣ b i - b l → b i = b l)
    (i : Fin s.npos) : ‖s.top i‖ ≤ 3 := by
  apply tensor_exponent
  intro k hk
  obtain ⟨d,hd,m,z,hit,hs⟩ := s.detection k hk
  obtain ⟨l,hl⟩ := hit i
  refine ⟨d,hd,?_⟩
  rw [← norm_pow, ← norm_pow, ← hl]
  apply norm_le_of_power_traces z (by positivity) (by positivity : 0 ≤ (33*(r:ℝ))^k)
  intro u hu
  obtain ⟨g,c,h⟩ := hs u hu
  rw [h, ← pow_mul]
  exact chainDifference_bound (Nat.mul_pos hd hu) b Δ hodd hsep g c

theorem pos_trace_bound (s : SurfaceSpectrum b Δ)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i l, p ∣ b i - b l → b i = b l)
    (j : ℕ) : ‖∑ i, s.top i ^ j‖ ≤ (s.npos:ℝ) * 3^j := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _i : Fin s.npos, (3:ℝ)^j) (sum_le_sum fun i _ => ?_) ?_
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (s.top_bound hodd hsep i) j
  · simp

theorem low_bound (s : SurfaceSpectrum b Δ)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i l, p ∣ b i - b l → b i = b l)
    (i : Fin s.nneg) : ‖s.low i‖ ≤ 9 := by
  apply norm_le_of_power_traces s.low (by norm_num) (by positivity : 0 ≤ (s.npos:ℝ)+1)
  intro j hj
  have he : ∑ i, s.low i ^ j = (∑ i, s.top i ^ j) - surface b Δ j := by
    rw [s.trace_eq j hj, sub_sub_cancel]
  rw [he, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((s.pos_trace_bound hodd hsep j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)))
    (surface_rough hj b Δ))

theorem trace_bound (s : SurfaceSpectrum b Δ)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i l, p ∣ b i - b l → b i = b l)
    (j : ℕ) (hj : 1 ≤ j) :
    ‖surface b Δ j + ∑ i, s.low i ^ j‖ ≤ (s.npos:ℝ)*3^j := by
  rw [s.trace_eq j hj, sub_add_cancel]
  exact s.pos_trace_bound hodd hsep j

end SurfaceSpectrum
end FullMoment

namespace FullMoment
open Finset
open scoped Classical
noncomputable section
variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Field K] [CharZero K]

def quadGauss (ψ : AddChar F K) : K :=
  gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ

lemma quadGauss_char_ne_one (K : Type) [Field K] [CharZero K] (hc : ringChar F ≠ 2) :
    (quadraticChar F).ringHomComp (Int.castRingHom K) ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (show Function.Injective (Int.castRingHom K) from
    Int.cast_injective)).mpr (quadraticChar_ne_one hc)

lemma quadGauss_sq (hc : ringChar F ≠ 2) (ψ : AddChar F K) (hψ : ψ ≠ 1) :
    quadGauss ψ ^ 2 = (quadraticChar F (-1) : K) * Fintype.card F :=
  gaussSum_sq (quadGauss_char_ne_one K hc) ((quadraticChar_isQuadratic F).comp _)
    (AddChar.IsPrimitive.of_ne_one hψ)

lemma quadGauss_ne_zero (hc : ringChar F ≠ 2) (ψ : AddChar F K) (hψ : ψ ≠ 1) :
    quadGauss ψ ≠ 0 :=
  gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (quadGauss_char_ne_one K hc) (AddChar.IsPrimitive.of_ne_one hψ)

lemma quadGauss_shift (hc : ringChar F ≠ 2) (ψ : AddChar F K) (a : F) :
    (∑ y : F, (quadraticChar F y : K) * ψ (a * y)) =
      (quadraticChar F a : K) * quadGauss ψ := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero, Int.cast_zero]
    exact MulChar.sum_eq_zero_of_ne_one (quadGauss_char_ne_one K hc)
  · have h := gaussSum_mulShift_eq
      ((quadraticChar F).ringHomComp (Int.castRingHom K)) ψ (Units.mk0 a ha)
    rw [((quadraticChar_isQuadratic F).comp _).inv] at h
    exact h

theorem quadGauss_inversion (hc : ringChar F ≠ 2) (ψ : AddChar F K) (hψ : ψ ≠ 1) (a : F) :
    (quadraticChar F a : K) =
      (∑ y : F, (quadraticChar F y : K) * ψ (a * y)) / quadGauss ψ := by
  rw [quadGauss_shift hc, mul_div_cancel_right₀ _ (quadGauss_ne_zero hc ψ hψ)]

/-- The opposite sign on the second term cancels the factor at negative one
    in the quadratic Gauss square over every finite extension. -/
theorem quadGauss_pair (hc : ringChar F ≠ 2) (ψ : AddChar F K) (hψ : ψ ≠ 1) (a b : F) :
    (∑ y : F, ∑ z : F, (quadraticChar F y : K) * (quadraticChar F z : K) *
      ψ (a*y - b*z)) = (Fintype.card F : K) * (quadraticChar F (a*b) : K) := by
  have hs : (quadraticChar F (-1) : K) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
  calc
    _ = (∑ y : F, (quadraticChar F y : K) * ψ (a*y)) *
        (∑ z : F, (quadraticChar F z : K) * ψ (((-1)*b)*z)) := by
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [sub_eq_add_neg, ψ.map_add_eq_mul, neg_one_mul, neg_mul]
      ring
    _ = (quadraticChar F a : K) * (quadraticChar F b : K) * (quadraticChar F (-1) : K) *
        quadGauss ψ ^ 2 := by
      rw [quadGauss_shift hc, quadGauss_shift hc, map_mul, Int.cast_mul]
      ring
    _ = (Fintype.card F : K) * (quadraticChar F (a*b) : K) := by
      rw [quadGauss_sq hc ψ hψ, map_mul, Int.cast_mul]
      calc
        _ = (Fintype.card F : K) * ((quadraticChar F a : K) * (quadraticChar F b : K)) *
              (quadraticChar F (-1) : K)^2 := by ring
        _ = _ := by rw [hs, mul_one]

lemma quadGauss_good (hc : ringChar F ≠ 2) (ψ : AddChar F K) (hψ : ψ ≠ 1) (D G H : F) :
    (∑ y : F, ∑ z : F, (quadraticChar F y : K) * (quadraticChar F z : K) *
      ψ (H + (D*G*y - D*z))) =
      (Fintype.card F : K) * (if D = 0 then 0 else (quadraticChar F G : K) * ψ H) := by
  have h := quadGauss_pair hc ψ hψ (D*G) D
  have he : quadraticChar F (D*G*D) = if D = 0 then 0 else quadraticChar F G := by
    by_cases hd : D = 0
    · simp [hd]
    rw [show D*G*D = D^2*G by ring, map_mul, quadraticChar_sq_one' hd, one_mul, ite_eq_right hd]
  rw [he] at h
  calc
    _ = (∑ y : F, ∑ z : F, (quadraticChar F y : K) * (quadraticChar F z : K) *
      ψ (D*G*y - D*z)) * ψ H := by
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [ψ.map_add_eq_mul]
      ring
    _ = _ := by rw [h]; split <;> simp [mul_assoc]

omit [Fintype F] [DecidableEq F] [CharZero K] in
lemma gauss_additive_product {I : Type} [Fintype I] (ψ : AddChar F K) (f : I → F) :
    ψ (∑ i, f i) = ∏ i, ψ (f i) := by
  suffices ∀ s : Finset I, ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, ψ.map_add_eq_mul, ih]

theorem quadGauss_pairs {I : Type} [Fintype I] [DecidableEq I]
    (hc : ringChar F ≠ 2) (ψ : AddChar F K) (hψ : ψ ≠ 1) (A B : I → F) :
    (∑ u : I → F × F, (∏ i, (quadraticChar F (u i).1 : K) * (quadraticChar F (u i).2 : K)) *
      ψ (∑ i, (A i * (u i).1 - B i * (u i).2))) =
      (Fintype.card F : K)^(Fintype.card I) * (quadraticChar F (∏ i, A i * B i) : K) := by
  let w := fun i (p : F × F) =>
    (quadraticChar F p.1 : K) * (quadraticChar F p.2 : K) * ψ (A i * p.1 - B i * p.2)
  have hw (i : I) : (∑ p, w i p) = (Fintype.card F : K) * (quadraticChar F (A i*B i) : K) := by
    rw [Fintype.sum_prod_type]
    exact quadGauss_pair hc ψ hψ _ _
  calc
    _ = ∑ u : I → F × F, ∏ i, w i (u i) := by
      refine sum_congr rfl fun u _ => ?_
      rw [gauss_additive_product, ← prod_mul_distrib]
    _ = _ := by
      rw [← Fintype.prod_sum w]
      simp_rw [hw]
      rw [prod_mul_distrib, prod_const, card_univ, map_prod, Int.cast_prod]

def gaussPairCoords (I J F : Type) :
    (I ⊕ (J ⊕ J) → F) ≃ (I → F) × (J → F × F) :=
  (Equiv.sumArrowEquivProdArrow I (J ⊕ J) F).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumArrowEquivProdArrow J J F).trans
      (Equiv.arrowProdEquivProdArrow J (fun _ => F) (fun _ => F)).symm))

def gaussMask (I J : Type) [Fintype I] [Fintype J] (T : Finset I) :
    Finset (I ⊕ (J ⊕ J)) :=
  univ.filter fun i => Sum.elim (fun a => a ∈ T) (fun _ => True) i

def gaussPhase {I J : Type} [Fintype J]
    (A B : (I → F) → J → F) (H : (I → F) → F) (u : I ⊕ (J ⊕ J) → F) : F :=
  let x := fun i => u (.inl i)
  H x + ∑ i, (A x i * u (.inr (.inl i)) - B x i * u (.inr (.inr i)))

theorem quadGauss_affine {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hc : ringChar F ≠ 2) (ψ : AddChar F K) (hψ : ψ ≠ 1) (T : Finset I)
    (A B : (I → F) → J → F) (H : (I → F) → F) :
    (∑ u : I ⊕ (J ⊕ J) → F,
      (∏ i, if i ∈ gaussMask I J T then (quadraticChar F (u i) : K) else 1) *
      ψ (gaussPhase A B H u)) =
      (Fintype.card F : K)^(Fintype.card J) * ∑ x : I → F,
        (∏ i, if i ∈ T then (quadraticChar F (x i) : K) else 1) *
        (quadraticChar F (∏ j, A x j * B x j) : K) * ψ (H x) := by
  let e := gaussPairCoords I J F
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  let old := ∏ i, if i ∈ T then (quadraticChar F (x i) : K) else 1
  let new := fun u : J → F × F =>
    (∏ j, (quadraticChar F (u j).1 : K) * (quadraticChar F (u j).2 : K)) *
    ψ (∑ j, (A x j * (u j).1 - B x j * (u j).2))
  refine Eq.trans (b := old * ψ (H x) * ∑ u, new u) ?_ ?_
  · rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have h1 (i : I) : e.symm (x,u) (.inl i) = x i := rfl
    have h2 (i : J) : e.symm (x,u) (.inr (.inl i)) = (u i).1 := rfl
    have h3 (i : J) : e.symm (x,u) (.inr (.inr i)) = (u i).2 := rfl
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [gaussMask, mem_filter, mem_univ, true_and, Sum.elim_inl, Sum.elim_inr,
      h1, h2, h3, ite_true, gaussPhase, ψ.map_add_eq_mul, old, new, prod_mul_distrib]
    ring
  · unfold new old
    rw [quadGauss_pairs hc ψ hψ]
    ring

theorem quadGauss_affine_good {I : Type} [Fintype I] [DecidableEq I]
    (hc : ringChar F ≠ 2) (ψ : AddChar F K) (hψ : ψ ≠ 1) (T : Finset I)
    (D G H : (I → F) → F) :
    (∑ u : I ⊕ (Unit ⊕ Unit) → F,
      (∏ i, if i ∈ gaussMask I Unit T then (quadraticChar F (u i) : K) else 1) *
      ψ (gaussPhase (fun x (_ : Unit) => D x * G x) (fun x _ => D x) H u)) =
      (Fintype.card F : K) * ∑ x : I → F with D x ≠ 0,
        (∏ i, if i ∈ T then (quadraticChar F (x i) : K) else 1) *
        (quadraticChar F (G x) : K) * ψ (H x) := by
  refine (quadGauss_affine (J := Unit) hc ψ hψ T (fun x _ => D x * G x) (fun x _ => D x) H).trans ?_
  rw [Fintype.card_unit, pow_one, sum_filter]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hd : D x = 0
  · simp [hd]
  have he : D x * G x * D x = (D x)^2 * G x := by ring
  simp only [Fintype.prod_unique, he, map_mul, quadraticChar_sq_one' hd,
    one_mul, ite_eq_left hd]

theorem quadGauss_affine_extension {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hc : ringChar F ≠ 2) (ψ : AddChar F K) (hψ : ψ ≠ 1) (T : Finset I)
    (A B : (I → F) → J → F) (H : (I → F) → F)
    (q n : ℕ) (hq : Fintype.card F = q ^ n) :
    (∑ u : I ⊕ (J ⊕ J) → F,
      (∏ i, if i ∈ gaussMask I J T then (quadraticChar F (u i) : K) else 1) *
      ψ (gaussPhase A B H u)) =
      ((q : K) ^ Fintype.card J) ^ n * ∑ x : I → F,
        (∏ i, if i ∈ T then (quadraticChar F (x i) : K) else 1) *
        (quadraticChar F (∏ j, A x j * B x j) : K) * ψ (H x) := by
  rw [quadGauss_affine hc ψ hψ, hq, Nat.cast_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

end
end FullMoment
