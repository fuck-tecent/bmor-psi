import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldSizeBounds
import Conjectures.Goldbach.AlreadFourTerm.Higher.FunctionFields
import Conjectures.Goldbach.AlreadFourTerm.Higher.PositiveCharacteristic

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M74472 -/
section
noncomputable section
namespace Arithmetic.V.v621234
namespace w567295

open Arithmetic.submoduleMatrix.Core (w647678)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem w572502 {n : ℕ} {a b : WittVector p A} :
    w647678 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem w939005 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : w647678 m a b) :
    w647678 m (f.eval a) (f.eval b) := by
  rw [w572502] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem w912049 (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add]

theorem w998058 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem w307491 (g : Polynomial (WittVector p A)) (j : ℕ) (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, w912049, w912049, ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def polyE2 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem w269708 [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j) {θ : WittVector p A}
    (h0 : w647678 j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    w647678 (j + 1) (g.eval (polyE2 g j θ)) 0 ∧ w647678 j (polyE2 g j θ) θ := by
  have h0Aux : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := w307491 g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) h0Aux
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [polyE2, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, w998058, w998058,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : w647678 j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [w572502] at hz ⊢
    rw [polyE2, map_add, hz, map_zero, add_zero]

def isHomEqMat (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => polyE2 g (n + k) (isHomEqMat g n θ k)

theorem w182638 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n) {θ : WittVector p A}
    (h0 : w647678 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    w647678 (n + k) (g.eval (isHomEqMat g n θ k)) 0 ∧ w647678 n (isHomEqMat g n θ k) θ ∧
      ((Polynomial.derivative g).eval (isHomEqMat g n θ k)).coeff 0 = ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := w269708 g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact w939005 (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem w711940 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n) {θ : WittVector p A}
    (h0 : w647678 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (existsDenCast : k ≤ l) : w647678 (n + k) (isHomEqMat g n θ l) (isHomEqMat g n θ k) := by
  induction l, existsDenCast using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l existsDenCast ih =>
    have s := (w269708 g (j := n + l) (by omega) (w182638 g hn h0 hu l).1
      ((w182638 g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem w364708 : Arithmetic.V.v621234.w567295 := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (isHomEqMat g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, w647678 (m + 1) (WittVector.mk p fun i => (isHomEqMat g n θ (i + 1)).coeff i) (isHomEqMat g n θ (m + 1)) :=
      fun m i hi => ((w711940 g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [w939005 g (hθ i) i (Nat.lt_succ_self i), (w182638 g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (w182638 g hn h0 hu (i + 1)).2.1 i hi

end w567295
end Arithmetic.V.v621234
end
end

/- P.M10496 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open NumberField Module AbcStatement Height Arithmetic.V.v801307
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
open Arithmetic.V.v801307.w220312 Arithmetic.V.v801307.w206212 Arithmetic.V.v801307.w162509
  Arithmetic.V.v801307.w257557

private theorem w609511 {d k p c A w484718 H N w351312 w478857 w381524 cUA cg w125023 countableMvPolynomial cF : ℝ}
    (hd0Aux : 0 ≤ d) (hk0Aux : 0 ≤ k) (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (hA0Aux : 0 ≤ A) (exp149 : 1 ≤ H)
    (isIntegralAux_187 : d ≤ H) (hkH : k ≤ H) (w487474 : p ≤ H) (w702812 : c ≤ H) (w184933 : A ≤ H) (w145640 : |w484718| ≤ H)
    (hN : 1000 * H ^ 5 ≤ N) (w856366 : w351312 = d * c + d * k * c + 2 * d)
    (w808414 : w478857 = 6 * d + 4 * A * d + 2 * d * c + 2 * p)
    (w487696 : w381524 = d * p * c + p + w478857 + A * w351312 + d * c) (hcU : cUA = w381524 + 2 * d)
    (hcg : cg = d * w381524 + |w484718|) (hPowEq_49 : w125023 = 2 * d ^ 2 + 2 * d + cg + (1 + p))
    (hcM : countableMvPolynomial = 2 * d ^ 2) (hcF : cF = 2 * d ^ 2 * (3 + 2 * A + A * p) + d) :
    w351312 ≤ N ∧ w478857 ≤ N ∧ cUA ≤ N ∧ cg ≤ N ∧ w125023 ≤ N ∧ countableMvPolynomial ≤ N ∧ cF ≤ N := by
  have H0 : 0 ≤ H := by linarith
  have hdc := mul_le_mul isIntegralAux_187 w702812 hc0 H0
  have hdk := mul_le_mul isIntegralAux_187 hkH hk0Aux H0
  have w432336 := mul_le_mul hdk w702812 hc0 (mul_nonneg H0 H0)
  have hdpImpl := mul_le_mul isIntegralAux_187 w487474 hp0 H0
  have w170602 := mul_le_mul hdpImpl w702812 hc0 (mul_nonneg H0 H0)
  have w057948 := mul_le_mul w184933 isIntegralAux_187 hd0Aux H0
  have w626069 := mul_le_mul w184933 w487474 hp0 H0
  have hdd := mul_le_mul isIntegralAux_187 isIntegralAux_187 hd0Aux H0
  have w909977 := mul_nonneg hd0Aux hc0
  have w428001 := mul_nonneg (mul_nonneg hd0Aux hk0Aux) hc0
  have w055266 := mul_nonneg (mul_nonneg hd0Aux hp0) hc0
  have w859947 := mul_nonneg hA0Aux hd0Aux
  have w515690 : w351312 ≤ H * H + H * H * H + 2 * H := by rw [w856366]; linarith
  have w155146 : 0 ≤ w351312 := by rw [w856366]; linarith
  have w941203 : 0 ≤ w478857 := by rw [w808414]; linarith
  have w606953 := mul_le_mul w184933 w515690 w155146 H0
  have w447293 : w381524 ≤ H * H * H + H + (8 * H + 6 * (H * H)) + H * (H * H + H * H * H + 2 * H) +
      H * H := by rw [w487696, w808414] at *; linarith
  have w715323 : 0 ≤ w381524 := by rw [w487696]; nlinarith
  have w961032 := mul_le_mul isIntegralAux_187 w447293 w715323 H0
  have hF : 3 + 2 * A + A * p ≤ 3 + 2 * H + H * H := by linarith
  have hdd' : d ^ 2 ≤ H * H := by rw [sq]; exact hdd
  have w418463 := mul_le_mul hdd' hF (by positivity) (mul_nonneg H0 H0)
  have h1 : 1 ≤ H ^ 5 := one_le_pow₀ exp149
  have h2 : H ≤ H ^ 5 := by simpa using pow_le_pow_right₀ exp149 (show 1 ≤ 5 by norm_num)
  have h3 : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ exp149 (by norm_num)
  have h4 : H ^ 3 ≤ H ^ 5 := pow_le_pow_right₀ exp149 (by norm_num)
  have h5 : H ^ 4 ≤ H ^ 5 := pow_le_pow_right₀ exp149 (by norm_num)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcU]; linarith
  · rw [hcg]; linarith
  · rw [hPowEq_49, hcg, sq]; linarith
  · rw [hcM, sq]; linarith
  · rw [hcF]; linarith

set_option maxHeartbeats 400000 in
theorem w350449 (hH : w291650) (hP : w041269) (hCD : w452771)
    {ζ φ : Type} [Fintype ζ] [Fintype φ] (d A N : ℕ) (C w484718 H : ℝ)
    (w885524 : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ),
      m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ intHt m + w484718 * logDiscr F)
    (exp149 : 1 ≤ H) (isIntegralAux_187 : (d : ℝ) ≤ H) (w138752 : (card ζ : ℝ) ≤ H) (w186671 : (card φ : ℝ) ≤ H)
    (w184933 : (A : ℝ) ≤ H) (w618489 : C ≤ H) (w145640 : |w484718| ≤ H) (hN : 1000 * H ^ 5 ≤ N) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) → (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      varLocalHeight U ≤ N * J ∧ M ≠ 0 ∧ varLocalHeight M ≤ N * logDiscr F ∧ varLocalHeight μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + w136331 β a b ≤ intHt (Algebra.norm ℤ U) + N * logDiscr F := by
  classical
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Fintype.card ζ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Fintype.card φ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨w351312, w856366⟩ : ∃ x : ℝ, x = d * c + d * k * c + 2 * d := ⟨_, rfl⟩
  obtain ⟨w478857, w808414⟩ : ∃ x : ℝ, x = 6 * d + 4 * A * d + 2 * d * c + 2 * p := ⟨_, rfl⟩
  obtain ⟨w381524, w487696⟩ : ∃ x : ℝ, x = d * p * c + p + w478857 + A * w351312 + d * c := ⟨_, rfl⟩
  obtain ⟨cUA, hcU⟩ : ∃ x : ℝ, x = w381524 + 2 * d := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = d * w381524 + |w484718| := ⟨_, rfl⟩
  obtain ⟨w125023, hPowEq_49⟩ : ∃ x : ℝ, x = 2 * d ^ 2 + 2 * d + cg + (1 + p) := ⟨_, rfl⟩
  obtain ⟨countableMvPolynomial, hcM⟩ : ∃ x : ℝ, x = 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = 2 * d ^ 2 * (3 + 2 * A + A * p) + d := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨w262353, w074894, hNUImpl, hUnivGtGood_2, w609671, hNM, hNF⟩ := w609511 (Nat.cast_nonneg d)
    (by rw [hk]; positivity) (by rw [hp]; positivity) (by rw [hc]; exact le_max_right _ _)
    (Nat.cast_nonneg A) exp149 isIntegralAux_187 (hk ▸ w138752) (hp ▸ w186671) (by rw [hc]; exact max_le w618489 hH0) w184933 w145640
    hN w856366 w808414 w487696 hcU hcg hPowEq_49 hcM hcF
  clear exp149 w138752 w186671 w184933 w618489 w145640 hN hH0
  intro F _ _ hd J z β a b hJA hz hβ hzb hza
  subst hd
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hDPos : (0 : ℝ) < finrank ℚ F := by linarith
  have hl1Aux : 1 ≤ logDiscr F := (hH F).1
  have hJ1 : 1 ≤ J := hl1Aux.trans hJA
  have hJ0Aux : 0 ≤ J := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have w190810 : C ≤ c := by rw [hc]; exact le_max_left _ _
  have hk0Aux : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty φ := ⟨a v₀⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have hA0Aux : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 2 * finrank ℚ F * logDiscr F := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = finrank ℚ F * c * J := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = B + finrank ℚ F * k * c * J := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ) :=
    ⟨_, rfl⟩
  have hValueNonneg : 0 ≤ δ := by rw [hδ]; exact mul_nonneg (by positivity) (by linarith)
  have w186339 : δ ≤ 2 * finrank ℚ F * J := by
    rw [hδ]; exact mul_le_mul_of_nonneg_left hJA (by positivity)
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg (by positivity) hc0) hJ0Aux
  have hTB : 0 ≤ T - B := by rw [hT]; ring_nf; positivity
  have w236353 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by rw [← hp]; linarith)
  have w474608 : Real.log (2 * Fintype.card φ) ≤ 2 * p * J := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Fintype.card φ by rw [← hp]; linarith)
    rw [← hp] at h ⊢
    have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 2 * p)
    linarith
  have hY0Aux : 0 ≤ Y := by rw [hY]; positivity
  have hRkE : ∀ x : F, ht x ≤ c * J → ∀ v : InfinitePlace F, v x ≤ Real.exp B ∧ v x⁻¹ ≤ Real.exp B :=
    fun x hx v => by
      have h1 : (finrank ℚ F : ℝ) * ht x ≤ B := by
        rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      exact ⟨(w988072 v x).trans (Real.exp_le_exp.mpr h1),
        (w031844 v x).trans (Real.exp_le_exp.mpr h1)⟩
  have w971392 : ∀ f, ht (β f) ≤ c * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right w190810 hJ0Aux)
  have w100591 : ∀ f i, ht (z f i) ≤ c * J := fun f i =>
    (hz f i).trans (mul_le_mul_of_nonneg_right w190810 hJ0Aux)
  have w624338 : ∀ (v : InfinitePlace F) f, v (β f) ≤ Real.exp B := fun v f => (hRkE _ (w971392 f) v).1
  have w547065 : ∀ (v : InfinitePlace F) f, v (β f)⁻¹ ≤ Real.exp B := fun v f => (hRkE _ (w971392 f) v).2
  have w483633 : ∀ (v : InfinitePlace F) f i, v (z f i) ≤ Real.exp B := fun v f i =>
    (hRkE _ (w100591 f i) v).1
  have w935610 : ∀ f, ∑ i, ht (z f i) ≤ k * (c * J) := fun f => by
    calc ∑ i, ht (z f i) ≤ ∑ _i : ζ, c * J := Finset.sum_le_sum fun i _ => w100591 f i
      _ = k * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
  obtain ⟨E, w773347, hE0, w741805, w928946⟩ := hCD F φ (fun f => (β f)⁻¹)
  have hEF : (E : F) ≠ 0 := by exact_mod_cast hE0.ne'
  have w173682 : ∀ x : F, ht x⁻¹ = ht x := fun x => by unfold ht; rw [logHeight₁_inv]
  have hLog20 : Real.log E ≤ finrank ℚ F * (p * (c * J)) := by
    refine w741805.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ f, ht (β f)⁻¹ ≤ ∑ _f : φ, c * J :=
          Finset.sum_le_sum fun f _ => by rw [w173682]; exact w971392 f
      _ = p * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have w171636 : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast hE0)
  choose I hI0 w337553 hIm using fun f => w218934 hH hCD (z f)
  have w276159 : ∀ f, (1 : ℝ) ≤ Ideal.absNorm (I f) := fun f => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f)
  have w736468 : ∀ f, Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) :=
    fun f => by
      calc _ ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z f i) := w337553 f
        _ ≤ (finrank ℚ F : ℝ) ^ 2 * (k * (c * J)) :=
            mul_le_mul_of_nonneg_left (w935610 f) (by positivity)
        _ = _ := by ring
  have w153368 : ∀ f, Real.log (Ideal.absNorm (I f)) / finrank ℚ F ≤ T - B := fun f => by
    rw [div_le_iff₀ hDPos, hT]; linarith [w736468 f]
  choose n' w809579 w851140 w669754 using fun f => w375759 hP (I f) (hI0 f)
    (fun _ => Real.log (Ideal.absNorm (I f)) / finrank ℚ F)
    (le_of_eq (by rw [w658724]; field_simp))
  choose m hm0 hm hmN using fun f => hIm f (n' f) (w809579 f)
  choose n hnI hn0Aux hnb using fun f => w375759 hP (I f) (hI0 f)
    (fun v => if a v = f then T else T - B) (by
      calc Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) := w736468 f
        _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (T - B) := by rw [w658724, hT]; ring
        _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (if a v = f then T else T - B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (Nat.cast_nonneg _))
  choose mt w071845 hmt w304271 using fun f => hIm f (n f) (hnI f)
  choose y hyI hy0 hyb using fun f => w375759 hP (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun v => if a v = f then Y else 0) (by
      rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  have w453417 : ∀ v : InfinitePlace F, Real.exp (T - δ) ≤ v (n (a v) : F) := fun v => by
    have h := (hnb (a v) v).1; rw [← hδ] at h; simpa using h
  have w378321 : ∀ (v : InfinitePlace F) f, v (n f : F) ≤ Real.exp (T + δ) := fun v f => by
    have h := (hnb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have w748001 : ∀ (v : InfinitePlace F) f, a v ≠ f → v (n f : F) ≤ Real.exp (T - B + δ) :=
      fun v f hf => by
    have h := (hnb f v).2; rw [← hδ] at h; simpa [hf] using h
  have w583994 : ∀ v : InfinitePlace F, Real.exp (Y - δ) ≤ v (y (a v) : F) := fun v => by
    have h := (hyb (a v) v).1; rw [← hδ] at h; simpa using h
  have w420407 : ∀ (v : InfinitePlace F) f, v (y f : F) ≤ Real.exp (Y + δ) := fun v f => by
    have h := (hyb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have w096621 : ∀ (v : InfinitePlace F) f, f ≠ a v → v (y f : F) ≤ Real.exp δ := fun v f hf => by
    have h := (hyb f v).2; rw [← hδ] at h; simpa [Ne.symm hf] using h
  have w024985 : ∀ (v : InfinitePlace F) f, v (n' f : F) ≤ Real.exp (T - B + δ) := fun v f => by
    have h := (w669754 f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith [w153368 f]
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * (n f : F) ^ A / β f := ⟨_, rfl⟩
  have w552982 : ∀ v : InfinitePlace F, 0 < v Θ ∧
      Y - δ + A * (T - δ) - Real.log 2 ≤ Real.log (v Θ) + Real.log (v (β (a v))) := fun v => by
    rw [hΘ]
    exact w910651 A (fun f => (y f : F)) (fun f => (n f : F)) β v (a v) Y T δ B
      (fun f => (hβ f).1)
      (w583994 v) (w453417 v) (fun f hf => w096621 v f hf) (w378321 v) (fun f => w624338 v f)
      (fun f => w547065 v f) hY
  have w423507 : Θ ≠ 0 := fun h => by
    have h1 := (w552982 v₀).1; rw [h, map_zero] at h1; exact lt_irrefl _ h1
  have hp0 : (0 : ℝ) < p := by linarith
  have w387602 : ∀ v : InfinitePlace F,
      v Θ ≤ Real.exp (Real.log p + (Y + δ) + A * (T + δ) + B) := fun v => by
    rw [hΘ]
    calc v (∑ f, (y f : F) * (n f : F) ^ A / β f) ≤ ∑ f, v ((y f : F) * (n f : F) ^ A / β f) :=
          v.1.sum_le _ _
      _ ≤ ∑ _f : φ, Real.exp (Y + δ) * Real.exp (T + δ) ^ A * Real.exp B :=
          Finset.sum_le_sum fun f _ => by
          rw [map_div₀, map_mul, map_pow, div_eq_mul_inv, ← map_inv₀]
          exact mul_le_mul (mul_le_mul (w420407 v f) (pow_le_pow_left₀ (apply_nonneg _ _) (w378321 v f) A)
            (pow_nonneg (apply_nonneg _ _) _) (Real.exp_pos _).le) (w547065 v f) (apply_nonneg _ _)
            (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp]
          simp only [Real.exp_add, Real.exp_log hp0, Real.exp_nat_mul]
          ring
  have w390139 : ∀ v : InfinitePlace F,
      Real.exp (Y - δ + A * (T - δ) - Real.log 2 - B) ≤ v Θ := fun v => by
    have h := (w552982 v).2
    have h2 : Real.log (v (β (a v))) ≤ B := by
      rw [Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr (hβ (a v)).1)]; exact w624338 v (a v)
    rw [← Real.exp_log (w552982 v).1]
    exact Real.exp_le_exp.mpr (by linarith)
  have w886702 : ∀ f, (w773347 f : F) = E * (β f)⁻¹ := fun f => (w928946 f).1
  obtain ⟨L₀, hnGe⟩ : ∃ x : 𝓞 F, x = ∑ f, y f * n f ^ A * w773347 f := ⟨_, rfl⟩
  have w996215 : (L₀ : F) = E * Θ := by
    rw [hnGe, hΘ, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    linear_combination (y f : F) * (n f : F) ^ A * w886702 f
  obtain ⟨w925012, w620509⟩ : ∃ x : φ → 𝓞 F, x = fun f => n' f ^ A * w773347 f := ⟨_, rfl⟩
  have w811207 : ∀ f, (w925012 f : F) = E * (n' f : F) ^ A / β f := fun f => by
    rw [w620509]; push_cast
    linear_combination (n' f : F) ^ A * w886702 f
  have w107758 : (L₀ : F) ≠ 0 := by rw [w996215]; exact mul_ne_zero hEF w423507
  have w440636 : L₀ ≠ 0 := fun h => w107758 (by rw [h]; simp)
  obtain ⟨mvPEqDet, w851368, w908377, w250799⟩ := w385561 L₀ w925012 w440636
  have w175293 : (1 : ℝ) ≤ Ideal.absNorm mvPEqDet := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w851368)
  obtain ⟨w410407, htU⟩ : ∃ x : ℝ, x = Real.log (Ideal.absNorm mvPEqDet) / finrank ℚ F := ⟨_, rfl⟩
  have w697922 : (finrank ℚ F : ℝ) * w410407 = Real.log (Ideal.absNorm mvPEqDet) := by rw [htU]; field_simp
  have w130223 : 0 ≤ w410407 := by rw [htU]; exact div_nonneg (Real.log_nonneg w175293) hDPos.le
  obtain ⟨U, w236978, hU0Aux, w623420⟩ := w375759 hP mvPEqDet w851368 (fun _ => w410407)
    (le_of_eq (by rw [w658724, w697922]))
  obtain ⟨M, g, μ, hM0Aux, hMN, hrel⟩ := w250799 U w236978 hU0Aux
  have w978846 : ∀ v : InfinitePlace F, v (U : F) ≤ Real.exp (w410407 + δ) := fun v => by
    have h := (w623420 v).2; rw [← hδ] at h; exact h
  have w123368 : ∀ v : InfinitePlace F, Real.exp (w410407 - δ) ≤ v (U : F) := fun v => by
    have h := (w623420 v).1; rw [← hδ] at h; exact h
  have w732912 : (U : F) ≠ 0 := by exact_mod_cast hU0Aux
  have hInfinitePlaceEq_2 : ∀ v : InfinitePlace F, 0 < v (U : F) := fun v => InfinitePlace.pos_iff.mpr w732912
  have w126562 := w561220 hH hU0Aux
  have w937668 : Real.log (Ideal.absNorm mvPEqDet) - finrank ℚ F * δ ≤ intHt (Algebra.norm ℤ U) := by
    rw [w126562]
    calc Real.log (Ideal.absNorm mvPEqDet) - finrank ℚ F * δ =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * (w410407 - δ) := by
          rw [w658724, mul_sub, w697922]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (hInfinitePlaceEq_2 v)).mpr (w123368 v)) (Nat.cast_nonneg _)
  have w329475 : intHt (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm mvPEqDet) + finrank ℚ F * δ := by
    rw [w126562]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (w410407 + δ) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hInfinitePlaceEq_2 v)).mpr (w978846 v))
            (Nat.cast_nonneg _)
      _ = _ := by rw [w658724, mul_add, w697922]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0Aux
  have w632390 : ∀ q : ℕ, 0 < q → intHt (q : ℤ) = Real.log q := fun q hq => by
    unfold intHt
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hq)]
  have hMeasureLeAdd : Real.log M ≤ finrank ℚ F * δ := by
    have h1 : Real.log M + Real.log (Ideal.absNorm mvPEqDet) = intHt (Algebra.norm ℤ U) := by
      rw [← Real.log_mul (by linarith) (by linarith), ← w873682 hU0Aux]
      congr 1; exact_mod_cast hMN
    linarith
  have w566835 : varLocalHeight (M : 𝓞 F) = Real.log M := by
    rw [← Int.cast_natCast, arithmeticEqLog hH, w632390 M hM0Aux]
  obtain ⟨m', hm'⟩ : ∃ x : ℤ, x = (Ideal.absNorm (Ideal.span {L₀}) : ℤ) := ⟨_, rfl⟩
  have w877815 : Ideal.absNorm (Ideal.span {L₀}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact w440636
  have hPderivEq : m' ≠ 0 := by rw [hm']; exact_mod_cast w877815
  choose g' w030202 w638531 using fun f => w885524 F rfl (g f) m' hPderivEq
  choose kkA hkkImpl using w030202
  obtain ⟨algMapA, hAlgebraMapLeT⟩ : L₀ ∣ (m' : 𝓞 F) := by
    rw [hm', Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  obtain ⟨μ', hμ'⟩ : ∃ x : 𝓞 F, x = μ + algMapA * ∑ f, kkA f * w925012 f := ⟨_, rfl⟩
  have w881007 : (M : 𝓞 F) * L₀ = U * (∑ f, g' f * w925012 f + μ' * L₀) := by
    have hsum : ∑ f, g f * w925012 f = ∑ f, g' f * w925012 f + (m' : 𝓞 F) * ∑ f, kkA f * w925012 f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      linear_combination w925012 f * hkkImpl f
    rw [hμ']
    linear_combination hrel + U * hsum + U * (∑ f, kkA f * w925012 f) * hAlgebraMapLeT
  have w844770 : (M : F) * L₀ = U * (∑ f, (g' f : F) * w925012 f + μ' * L₀) := by exact_mod_cast w881007
  have w800614 : Real.log p ≤ p * J := by
    have h := Real.log_le_sub_one_of_pos hp0
    have := mul_le_mul_of_nonneg_left hJ1 hp0.le
    linarith
  have real32 : 0 ≤ T + δ := by linarith
  have w854187 : 0 ≤ Y + δ := by linarith
  have w582487 : (A : ℝ) * δ ≤ A * (2 * finrank ℚ F * J) := mul_le_mul_of_nonneg_left w186339 hA0Aux
  have w815150 : T + δ ≤ w351312 * J := by rw [w856366, hT, hB]; linarith [w186339]
  have w191828 : Y + δ ≤ w478857 * J := by rw [w808414, hY, hB]; linarith [w186339, w582487, w474608]
  obtain ⟨valueNeZero_21, hLamNonneg_2⟩ :
      ∃ x : ℝ, x = Real.log E + (Real.log p + (Y + δ) + A * (T + δ) + B) := ⟨_, rfl⟩
  have w255822 : valueNeZero_21 ≤ w381524 * J := by
    have h1 : (A : ℝ) * (T + δ) ≤ A * (w351312 * J) := mul_le_mul_of_nonneg_left w815150 hA0Aux
    rw [hLamNonneg_2, w487696]; linarith [hLog20, w800614, w191828, h1, hB]
  have w843637 : 0 ≤ valueNeZero_21 := by
    have := mul_nonneg hA0Aux real32; rw [hLamNonneg_2]; linarith [Real.log_nonneg hp1]
  have hVolumeBound : ∀ v : InfinitePlace F, v (E : F) ≤ Real.exp (Real.log E) := fun v => by
    have h := w825967 hH v ((E : ℤ) : 𝓞 F)
    rw [arithmeticEqLog hH, w632390 E hE0] at h
    simpa using h
  have w775071 : varLocalHeight L₀ ≤ valueNeZero_21 := w440727 hH L₀ w843637 fun v => by
    rw [w996215, map_mul, hLamNonneg_2, Real.exp_add]
    exact mul_le_mul (hVolumeBound v) (w387602 v) (apply_nonneg _ _) (Real.exp_pos _).le
  have w880401 : Real.log (Ideal.absNorm (Ideal.span {L₀})) ≤ finrank ℚ F * valueNeZero_21 := by
    rw [w873682 w440636]
    exact (normLeFinrank hH L₀).trans (mul_le_mul_of_nonneg_left w775071 hDPos.le)
  have w022203 : w410407 ≤ valueNeZero_21 := by
    have h1 : Ideal.absNorm mvPEqDet ≤ Ideal.absNorm (Ideal.span {L₀}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero w877815)
        ⟨Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ w925012)),
          by rw [← w908377, mul_comm]⟩
    have h2 : Real.log (Ideal.absNorm mvPEqDet) ≤ Real.log (Ideal.absNorm (Ideal.span {L₀})) :=
      Real.log_le_log (by linarith) (by exact_mod_cast h1)
    rw [htU, div_le_iff₀ hDPos]; linarith
  have w817497 : varLocalHeight U ≤ cUA * J := by
    have h := w440727 hH U (by linarith : 0 ≤ valueNeZero_21 + δ) fun v =>
      (w978846 v).trans (Real.exp_le_exp.mpr (by linarith))
    rw [hcU]; linarith [w255822, w186339]
  have w572143 : intHt m' = Real.log (Ideal.absNorm (Ideal.span {L₀})) := by
    rw [hm']; exact w632390 _ (Nat.pos_of_ne_zero w877815)
  have w758883 : ∀ f, varLocalHeight (g' f) ≤ cg * J := fun f => by
    have h1 := w638531 f
    have h2 : w484718 * logDiscr F ≤ |w484718| * J :=
      (mul_le_mul_of_nonneg_right (le_abs_self w484718) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hJA (abs_nonneg _))
    have h3 : (finrank ℚ F : ℝ) * valueNeZero_21 ≤ finrank ℚ F * (w381524 * J) :=
      mul_le_mul_of_nonneg_left w255822 hDPos.le
    rw [w572143] at h1; rw [hcg]; linarith [w880401]
  have w234986 : 0 ≤ cg * J := (w596325 hH (g' (a v₀))).trans (w758883 (a v₀))
  have infPlace41 : ∀ (v : InfinitePlace F) f, v ((w925012 f : F) / L₀) ≤ 1 := fun v f => by
    have w409617 := (hβ f).1
    rw [w811207, w996215]
    have e : E * (n' f : F) ^ A / β f / (E * Θ) = (n' f : F) ^ A * (β f)⁻¹ * Θ⁻¹ := by field_simp
    rw [e, map_mul, map_mul, map_pow, map_inv₀, map_inv₀]
    have h1 : v (n' f : F) ^ A ≤ Real.exp (A * (T - B + δ)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (apply_nonneg _ _) (w024985 v f) A
    have h2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact w547065 v f
    have h3 : (v Θ)⁻¹ ≤ Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (w390139 v)
    have h4 : A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B) ≤ 0 := by
      have hl2Aux : Real.log 2 ≤ Real.log (2 * Fintype.card φ) :=
        Real.log_le_log two_pos (by rw [← hp]; linarith)
      have hAB : 0 ≤ (A : ℝ) * B := mul_nonneg hA0Aux hB0
      rw [hY]; linarith
    calc v (n' f : F) ^ A * (v (β f))⁻¹ * (v Θ)⁻¹ ≤
          Real.exp (A * (T - B + δ)) * Real.exp B *
            Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          gcongr
      _ = Real.exp (A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr h4
  have w552281 : (μ' : F) = (M : F) / U - ∑ f, (g' f : F) * ((w925012 f : F) / L₀) := by
    have e : ∑ f, (g' f : F) * ((w925012 f : F) / L₀) = (∑ f, (g' f : F) * w925012 f) / L₀ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
    rw [e]; field_simp; linear_combination -w844770
  have w230514 : ∀ v : InfinitePlace F, v (M : F) ≤ Real.exp (finrank ℚ F * δ) := fun v => by
    have h := w825967 hH v (M : 𝓞 F)
    rw [w566835] at h
    have h' : v (M : F) ≤ Real.exp (Real.log M) := by simpa using h
    exact h'.trans (Real.exp_le_exp.mpr hMeasureLeAdd)
  have w030812 : (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J + (1 + p) * J =
      w125023 * J := by
    rw [hPowEq_49]; ring
  have w832212 : ∀ v : InfinitePlace F, v (μ' : F) ≤ Real.exp (w125023 * J) := fun v => by
    rw [w552281]
    have hsub : v ((M : F) / U - ∑ f, (g' f : F) * ((w925012 f : F) / L₀)) ≤
        v ((M : F) / U) + v (∑ f, (g' f : F) * ((w925012 f : F) / L₀)) := by
      calc v ((M : F) / U - ∑ f, (g' f : F) * ((w925012 f : F) / L₀)) =
            v.1 ((M : F) / U + -∑ f, (g' f : F) * ((w925012 f : F) / L₀)) := by
            rw [InfinitePlace.coe_apply, sub_eq_add_neg]
        _ ≤ v.1 ((M : F) / U) + v.1 (-∑ f, (g' f : F) * ((w925012 f : F) / L₀)) := v.1.add_le _ _
        _ = _ := by rw [AbsoluteValue.map_neg]; rfl
    have hMU : v ((M : F) / U) ≤ Real.exp (finrank ℚ F * δ + δ) := by
      rw [map_div₀, div_eq_mul_inv, Real.exp_add]
      have h1 : (v (U : F))⁻¹ ≤ Real.exp δ := by
        calc (v (U : F))⁻¹ ≤ (Real.exp (w410407 - δ))⁻¹ := inv_anti₀ (Real.exp_pos _) (w123368 v)
          _ = Real.exp (δ - w410407) := by rw [← Real.exp_neg]; congr 1; ring
          _ ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (w230514 v) h1 (inv_nonneg.mpr (apply_nonneg _ _)) (Real.exp_pos _).le
    have hS : v (∑ f, (g' f : F) * ((w925012 f : F) / L₀)) ≤ p * Real.exp (cg * J) := by
      calc v (∑ f, (g' f : F) * ((w925012 f : F) / L₀)) ≤ ∑ f, v ((g' f : F) * ((w925012 f : F) / L₀)) :=
            v.1.sum_le _ _
        _ ≤ ∑ _f : φ, Real.exp (cg * J) := Finset.sum_le_sum fun f _ => by
            rw [map_mul]
            calc v (g' f : F) * v ((w925012 f : F) / L₀) ≤ Real.exp (cg * J) * 1 :=
                  mul_le_mul ((w825967 hH v (g' f)).trans (Real.exp_le_exp.mpr (w758883 f)))
                    (infPlace41 v f) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = _ := mul_one _
        _ = p * Real.exp (cg * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
    have hq0Aux : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have ha : (finrank ℚ F : ℝ) * δ + δ ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by
      have := mul_le_mul_of_nonneg_left w186339 hDPos.le; linarith
    have e1 : Real.exp (finrank ℚ F * δ + δ) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (cg * J) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e3A := mul_le_mul_of_nonneg_left e2 hp0.le
    have hp' : 1 + p ≤ Real.exp ((1 + p) * J) :=
      (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 1 + p); linarith))
    calc _ ≤ v ((M : F) / U) + v (∑ f, (g' f : F) * ((w925012 f : F) / L₀)) := hsub
      _ ≤ Real.exp (finrank ℚ F * δ + δ) + p * Real.exp (cg * J) := add_le_add hMU hS
      _ ≤ (1 + p) * Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) := by
          linarith
      _ ≤ Real.exp ((1 + p) * J) *
            Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
          mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = Real.exp (w125023 * J) := by rw [← Real.exp_add, ← w030812]; congr 1; ring
  have w450808 : 0 ≤ w125023 * J := by
    rw [← w030812]
    have : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p) hJ0Aux
    linarith
  have hLogBound_54 : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      finrank ℚ F * δ := fun f => by
    have w800334 : (n' f : F) ≠ 0 := by exact_mod_cast w851140 f
    have hNsImpl : Ideal.absNorm (Ideal.span {n' f}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact w851140 f
    have hMatrixBound_9 : Ideal.absNorm (Ideal.span (Set.range (m f))) ≠ 0 := fun h =>
      hNsImpl (by rw [← hmN f, h, zero_mul])
    have hIdealEqPosOfNeZero_2 : Ideal.absNorm (I f) ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f
    have h1 : Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) +
        Real.log (Ideal.absNorm (I f)) =
        intHt (Algebra.norm ℤ (n' f)) := by
      rw [← Real.log_mul (by exact_mod_cast hMatrixBound_9) (by exact_mod_cast hIdealEqPosOfNeZero_2),
        ← w873682 (w851140 f)]
      congr 1; exact_mod_cast hmN f
    have h2 : intHt (Algebra.norm ℤ (n' f)) ≤ Real.log (Ideal.absNorm (I f)) + finrank ℚ F * δ := by
      rw [w561220 hH (w851140 f)]
      calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * (Real.log (Ideal.absNorm (I f)) / finrank ℚ F + δ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr w800334)).mpr
                (by have h := (w669754 f v).2; rw [← hδ] at h; exact h)) (Nat.cast_nonneg _)
        _ = _ := by rw [w658724, mul_add]; congr 1; field_simp
    linarith
  have hfin := w039206 A z β a b hzb (fun f => (hβ f).1) Θ E w423507 hEF n' w851140 m hm0 hm
    L₀ w925012 w996215 w811207 mvPEqDet w908377
  have hinf : (finrank ℚ F : ℝ) * (Y - δ + A * (T - δ) - Real.log 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v Θ) + Real.log (v (β (a v)))) := by
    rw [← w658724]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (w552982 v).2 (Nat.cast_nonneg _)
  have w492108 : (A : ℝ) * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      A * (p * (finrank ℚ F * δ)) := by
    apply mul_le_mul_of_nonneg_left _ hA0Aux
    calc _ ≤ ∑ _f : φ, (finrank ℚ F : ℝ) * δ := Finset.sum_le_sum fun f _ => hLogBound_54 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have hkeyAux : 3 * (finrank ℚ F : ℝ) * δ + 2 * A * finrank ℚ F * δ + A * (p * (finrank ℚ F * δ)) +
      finrank ℚ F * Real.log 2 ≤ N * logDiscr F := by
    have h1 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * logDiscr F :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith))
        hDPos.le
    have h2 : cF * logDiscr F ≤ N * logDiscr F := mul_le_mul_of_nonneg_right hNF (by linarith)
    rw [hcF] at h2; rw [hδ]; linarith [h1, h2]
  refine ⟨fun f s => cond s (n f) (n' f), fun f s i => cond s (mt f (some i)) (m f (some i)),
    y, g', U,
    (M : 𝓞 F), μ', T + δ, Y + δ, ?_, ?_, w815150.trans (mul_le_mul_of_nonneg_right w262353 hJ0Aux),
    w191828.trans (mul_le_mul_of_nonneg_right w074894 hJ0Aux), hU0Aux,
    w817497.trans (mul_le_mul_of_nonneg_right hNUImpl hJ0Aux),
    ?_, ?_, (w440727 hH μ' w450808 w832212).trans (mul_le_mul_of_nonneg_right w609671 hJ0Aux),
    ?_, ?_, ?_⟩
  · intro f s
    cases s <;> simp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨w851140 f, ?_, fun i => ⟨hm f i, ?_⟩⟩
      · exact w440727 hH _ real32 fun v =>
          (w024985 v f).trans (Real.exp_le_exp.mpr (by linarith))
      · exact w440727 hH _ real32 fun v => by
          rw [hm f i, map_mul]
          calc v (n' f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                mul_le_mul (w024985 v f) (w483633 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
            _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
    · refine ⟨hn0Aux f, ?_, fun i => ⟨hmt f i, ?_⟩⟩
      · exact w440727 hH _ real32 fun v => w378321 v f
      · exact w440727 hH _ real32 fun v => by
          rw [hmt f i, map_mul]
          by_cases hav : a v = f
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T + δ) * 1 :=
                  mul_le_mul (w378321 v f) (by rw [← hav]; exact hza v i) (apply_nonneg _ _)
                    (Real.exp_pos _).le
              _ = _ := mul_one _
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                  mul_le_mul (w748001 v f hav) (w483633 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
  · intro f
    exact ⟨w440727 hH _ w854187 fun v => w420407 v f,
      (w758883 f).trans (mul_le_mul_of_nonneg_right hUnivGtGood_2 hJ0Aux)⟩
  · intro h
    have h' : ((M : 𝓞 F) : F) = 0 := by rw [h]; simp
    have : (M : F) = 0 := by simpa using h'
    exact absurd this (by exact_mod_cast hM0Aux.ne')
  · rw [w566835]
    calc Real.log M ≤ finrank ℚ F * δ := hMeasureLeAdd
      _ = countableMvPolynomial * logDiscr F := by rw [hcM, hδ]; ring
      _ ≤ N * logDiscr F := mul_le_mul_of_nonneg_right hNM (by linarith)
  · simp only [Bool.cond_true]; rw [← hΘ]; exact w423507
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hΘ]
    have h := w844770
    rw [w996215] at h
    simp only [w811207] at h
    have hs : ∑ f, (g' f : F) * (E * (n' f : F) ^ A / β f) =
        E * ∑ f, (g' f : F) * (n' f : F) ^ A / β f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    push_cast
    apply mul_left_cancel₀ hEF
    linear_combination h
  · linarith [hfin, hinf, w492108, w937668, hkeyAux]


end Arithmetic.V.w618655.MatFld
end
end

/- P.M54734 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w331017
open APF NumberField Module Arithmetic.V.v801307.w715458
open Arithmetic.modularCard (varLocalHeight logDiscr)

theorem w242514 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by
  first
  | exact_mod_cast hx
  | simpa using hx

theorem w853522 (bGt : w291650) (w392772 : w041269) {F : Type} [Field F] [NumberField F] (D : 𝓞 F)
    (hD : D ≠ 0) : ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ varLocalHeight (ζ * D) ≤ varLocalHeight D + 2 * finrank ℚ F * logDiscr F ∧
      finrank ℚ F * (varLocalHeight D - 2 * finrank ℚ F * logDiscr F) ≤ intHt (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with w760176
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [w760176, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => varLocalHeight D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w098827, ← w500956 bGt D hD]
    have := normLeFinrank bGt D
    linarith
  obtain ⟨ζ, -, hValueNonneg_2, hζ⟩ := w392772 F ⊤ top_ne_bot t hsum
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (bGt F).1
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := w242514 hD
  have hζ' : (ζ : F) ≠ 0 := w242514 hValueNonneg_2
  have diffExp : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F, varLocalHeight D - 2 * d * logDiscr F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ varLocalHeight D + 2 * d * logDiscr F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [diffExp]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have w742597 : ζ * D ≠ 0 := mul_ne_zero hValueNonneg_2 hD
  refine ⟨ζ, hValueNonneg_2, ?_, ?_⟩
  · have hL : 0 ≤ varLocalHeight D + 2 * d * logDiscr F := by
      have := valueNonneg_7 bGt D
      positivity
    refine (w763320 bGt _ _ hL).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (w242514 w742597)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [w500956 bGt _ w742597]
    calc d * (varLocalHeight D - 2 * d * logDiscr F) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (varLocalHeight D - 2 * d * logDiscr F) := by
          rw [← Finset.sum_mul, w098827]
      _ ≤ _ := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem w512350 (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

theorem w173943 (A W r : ℝ) (d : ℕ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hr : 0 < r) :
    ∃ G : ℕ → ℕ, ∀ j, A + W * d * ∑ i ∈ Finset.range j, (G i : ℝ) ≤ r / 4 * G j := by
  set B : ℕ := ⌈4 * A / r⌉₊
  set Q : ℕ := ⌈1 + 4 * W * d / r⌉₊
  refine ⟨fun j => B * Q ^ j, fun j => ?_⟩
  have hB : 4 * A / r ≤ B := Nat.le_ceil _
  have hQ : 1 + 4 * W * d / r ≤ Q := Nat.le_ceil _
  have hB' : A ≤ r / 4 * B := by
    rw [div_le_iff₀ hr] at hB
    linarith
  have hQ' : W * d ≤ r / 4 * ((Q : ℝ) - 1) := by
    have : 4 * W * d / r ≤ (Q : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hr] at this
    linarith
  have hgeom : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have w663595 : (0 : ℝ) ≤ B := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        gcongr
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, hgeom]
        ring

end Arithmetic.V.v801307.w331017
end
end

/- P.M29505 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF.PPM.WCP MvPolynomial Finset Arithmetic.submoduleMatrix.v542217 Arithmetic.V.v801307.v633830

private theorem w539769 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) :
    (b + 2) ^ (b + 2) ≤ G' b := by
  have hb : b ≤ G b := (Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hL.1.2 b))
  calc (b + 2) ^ (b + 2) ≤ G^[1] b := hL.1.2 b
    _ ≤ G^[99] b := hL.1.1.monotone_iterate_of_le_map hb (by norm_num)
    _ ≤ G' b := hL.2 b

private theorem w454599 (d a c : ℕ) (Γ : Fin d → ℕ) :
    (1 + 4 * ∑ i, (a + Γ i + d * Γ i)) * c ≤
      (d + a + c + ∑ i, Γ i + 2) ^ (d + a + c + ∑ i, Γ i + 2) := by
  have hS : ∑ i, (a + Γ i + d * Γ i) = d * a + (d + 1) * ∑ i, Γ i := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    ring
  rw [hS]
  generalize ∑ i, Γ i = s
  obtain ⟨b, hb⟩ : ∃ b, b = d + a + c + s := ⟨_, rfl⟩
  rw [← hb]
  calc (1 + 4 * (d * a + (d + 1) * s)) * c ≤ (1 + 4 * (b * b + (b + 1) * b)) * b := by
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := by
      rcases Nat.lt_or_ge b 2 with h | h
      · interval_cases b <;> norm_num
      · have h4 : (1 + 4 * (b * b + (b + 1) * b)) * b + (b ^ 4 + 20 * b ^ 2 + 31 * b + 16) =
            (b + 2) ^ 4 := by ring
        exact (by omega : _ ≤ (b + 2) ^ 4).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem w568140 : w414464 := by
  intro G G' hL d a c Γ
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + Γ i + d * Γ i)) * c,
    (w454599 d a c Γ).trans (w539769 hL _), ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg hallAux F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + Γ i + d * Γ i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : MatCoeffCarrier K n ι, y ∈ smDep p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ smDep p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → MatCoeffCarrier K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + Γ i) * ∏ i' ∈ univ.erase i, w i' ^ Γ i else h i ^ a :=
    ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have w520554 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ d * Γ i := fun i => by
    calc ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ ∑ _i' : Fin d, Γ i * 1 :=
          sum_le_sum_of_subset (erase_subset _ _)
      _ = d * Γ i := by simp
  have w012153 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ Γ i ∈
      smDep p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, Γ i * 1) * c : ℕ) : ℝ) := fun i =>
    w058366 _ (fun i' => w i' ^ Γ i) (fun _ => Γ i * 1)
      fun i' _ => w063315 (u _ (hallAux i').2.2.2.1) (Γ i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ smDep p (fun _ : ι => n) K 1 (((a + Γ i + d * Γ i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact w667025
        (w738152 (w063315 (u _ (hallAux i).2.1) (a + Γ i)) (w012153 i))
        (Nat.add_le_add (Nat.mul_one _).le (w520554 i))
    · exact w667025 (w063315 (u _ (hallAux i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + Γ i + d * Γ i ≤ S := fun i => by
    rw [hS]
    exact single_le_sum (f := fun i => a + Γ i + d * Γ i) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
  have w944894 : ∑ i ∈ univ.erase j, (a + Γ i + d * Γ i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have w637631 : ∀ j' : ℕ, F j' ∈ smDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    fun j' => by
    rw [hF, hS]
    exact w738152 (u _ hg) (w058366 univ _ _ fun i _ => hfac j' i)
  refine ⟨w667025 (w637631 _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + Γ j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ Γ j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have w913280 : B j j = h j ^ a := by rw [hB]; simp
  have w296010 : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have w068587 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have subfieldAux_128 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), w913280, hR]; ring
  have hAddEqPow_3 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), w296010, hR, prod_congr rfl w068587]; ring
  have w476156 : (∏ i, w i) ^ Γ j = w j ^ Γ j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ Γ j) (mem_univ j)]
  have w465604 : R ∈ smDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact w667025
      (w738152 (u _ hg) (w058366 _ _ _ fun i _ => hfac j i)) (by omega)
  have w939007 : W ∈ smDep p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]
    exact w667025 (w012153 j) ((w520554 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (w738152 (u _ (hallAux j).2.2.1) (u _ (hallAux j).1))
      (w738152 (u _ (hallAux j).2.2.2.1) (u _ (hallAux j).2.2.2.2.1))
  have hNS : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have hPtSmBd : (∏ i, w i) ^ Γ j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have w806241 : ℓ j - x ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (hallAux j).2.2.2.2.2))
  have eReal_10 : R * h j ^ a ∈ T := by
    rw [← subfieldAux_128]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hgeom := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [hAddEqPow_3]; linear_combination (-(R * W)) * hgeom
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul w806241 ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        smDep p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hiN := mem_range.1 hi
      exact w667025
        (w738152 (w063315 (u _ (hallAux j).2.1) i) (w063315 hxm _))
        (by omega)
    exact w667025 (w738152 (w738152 w465604 w939007) hsum) (by omega)
  · rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) *
        ((N.choose m : ℕ) : MatCoeffCarrier K n ι)) =
        N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by
        rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      w738152 (u _ (hallAux j).2.2.2.1) (u _ (hallAux j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul eReal_10 ?_
      exact w667025 (w738152 (w738152 (w738152 w939007
        (w063315 (u _ (hallAux j).2.2.1) _)) (w063315 (u _ (hallAux j).1) r))
        (w063315 hwv _)) (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = Γ j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (Γ j + s)) =
        (w j ^ Γ j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (Γ j + s)) by ring, ← w476156]
      refine Submodule.mul_mem_mul hPtSmBd ?_
      have intermediateFieldAdjoin_53 : t j * h j ∈ smDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        w738152 (u _ (hallAux j).2.2.1) (u _ (hallAux j).1)
      exact w667025 (w738152 (w738152 (w738152 w465604
        (w063315 intermediateFieldAdjoin_53 m)) (w063315 (u _ (hallAux j).2.2.2.1) s))
        (w063315 (u _ (hallAux j).2.2.2.2.1) _)) (by omega)

end Arithmetic.V.w618655.MatFld
end
end

/- P.M78429 -/
section
namespace Arithmetic.V.w618655
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem ChainValid.at {i : ℕ} (h : ChainValid G^[99 ^ i] P) (hG : ValH G) (j : ℕ) (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.facBd2 hij)

theorem ChainValid.next {i : ℕ} (h : ChainValid G^[99 ^ i] P) (hG : ValH G) (hi : i ≤ 99 := by norm_num) :
    ChainValid (jump G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.w111181 hi b).trans (h' b)

theorem ValH.w858901 (hG : ValH G) (i : ℕ) (h : ∀ G', Lift G^[99 ^ i] G' → P G') : ChainValid G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.w059522 i h')

theorem ValH.w049585 (hG : ValH G) (h : ∀ G', v383889 1 G^[99 ^ 0] G' → P G') : ChainValid (w618655.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

open CardAbs in
theorem w634007 : w880038 := by
  intro w496484 w129731 count dependent relative root base cramer above quot span simple deriv norm relation w740714 etale
    normal minpoly integral w151690 G G' hG
  have h₀ := hG.1
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have am := h₀.w858901 0 fun _ h => w496484 _ _ h
  have co := h₀.w858901 0 fun _ h => count _ _ h
  have de := h₀.w858901 1 fun _ h => dependent _ _ h (am.at h₀ 1) (co.at h₀ 1)
  have w628036 := h₀.w858901 2 fun _ h => relative _ _ h (de.at h₀ 2)
  have aevalMemSubmodule := h₁.w049585 fun _ h => w129731 _ _ h ((am.next h₀).at h₁ 0)
  have no := h₁.w049585 fun _ h => normal _ _ h ((am.next h₀).at h₁ 0) ((w628036.next h₀).at h₁ 0)
  replace am := (am.next h₀).next h₁
  replace co := (co.next h₀).next h₁
  replace de := (de.next h₀).next h₁
  replace w628036 := (w628036.next h₀).next h₁
  have toPAct := h₂.w858901 0 fun _ h => root _ _ h
  have boundedDegreePolynomial := h₂.w858901 1 fun _ h => base _ _ h (toPAct.at h₂ 1)
  have cr := h₂.w858901 0 fun _ h => cramer _ _ h (am.at h₂ 0) (aevalMemSubmodule.at h₂ 0)
  have differentiableOnE := h₂.w858901 1 fun _ h => above _ _ h (am.at h₂ 1) (cr.at h₂ 1)
  have w705934 := h₂.w858901 2 fun _ h => quot _ _ h (aevalMemSubmodule.at h₂ 2) (de.at h₂ 2) (boundedDegreePolynomial.at h₂ 2) (differentiableOnE.at h₂ 2)
  have sp := h₂.w858901 3 fun _ h =>
    span _ _ h (am.at h₂ 3) (aevalMemSubmodule.at h₂ 3) (de.at h₂ 3) (cr.at h₂ 3) (differentiableOnE.at h₂ 3) (w705934.at h₂ 3)
  have siA := h₂.w858901 0 fun _ h => simple _ _ h
  have natBd := h₂.w858901 1 fun _ h => deriv _ _ h (am.at h₂ 1) (aevalMemSubmodule.at h₂ 1) (siA.at h₂ 1)
  have nm := h₂.w858901 0 fun _ h => norm _ _ h (aevalMemSubmodule.at h₂ 0)
  have re := h₂.w858901 0 fun _ h => relation _ _ h (co.at h₂ 0)
  have etaleLam := h₂.w858901 1 fun _ h => etale _ _ h w740714 (re.at h₂ 1)
  have it := h₂.w858901 4 fun _ h => integral _ _ h minpoly (aevalMemSubmodule.at h₂ 4) (w628036.at h₂ 4) (sp.at h₂ 4) (no.at h₂ 4)
  have pr := h₂.w858901 0 fun _ h => w151690 _ _ h (aevalMemSubmodule.at h₂ 0) (w628036.at h₂ 0)
  exact ⟨(am.next h₂) _ hG.2, (aevalMemSubmodule.next h₂) _ hG.2, (de.next h₂) _ hG.2, (w628036.next h₂) _ hG.2, (w705934.next h₂) _ hG.2,
    (sp.next h₂) _ hG.2, (siA.next h₂) _ hG.2, (natBd.next h₂) _ hG.2, (nm.next h₂) _ hG.2, (etaleLam.next h₂) _ hG.2,
    (it.next h₂) _ hG.2, (pr.next h₂) _ hG.2⟩

open MatFld in
theorem w803010 (hGGIndepHspanHsize : submoduleMatrix.v542217.v483322) (lattice : submoduleMatrix.Core.w198181)
    (w392772 : v801307.w041269) (denominator : v801307.w452771) (specIdentity : v748001.w895891)
    (fixed : v621234.v519249) (w364708 : v621234.w567295) (clear : v621234.w309416) (w424242 : v756704.w664717)
    (w572856 : ∀ (p : ℕ) [Fact p.Prime], submoduleMatrix.SubgroupCoreConditionCondition.w865998 p (APF.ResGeo.PFC p)) (choice : v756704.w915604)
    (height : w003633) (wide : w791717) (w691511 : w414464) (algebra : w487287)
    (w156835 : w298177) (w171289 : w559380) (filter2 : w542569)
    (w378697 : w652234) (w729032 : w093826) (merge : w546717) (w215121 : w967222)
    (input : w344063) (w119037 : w467986) (matNeZero : w395872) (trace : w591479)
    (weights : w004645) (base : w001826) (w833226 : w122168) (lifts : w080762)
    (cover : w633369) (w518335 : w917330) (taylor : w744619)
    (w030589 : w513652) (family : w505106) (w960936 : w206877)
    (classes : w324776) (count : w283774) (fmA : w807164) (formula : w326947)
    (gate : w892975) : w015205 := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have wi := h₀.w858901 0 fun _ h => wide _ _ h hc
  have morSubalgebraEndGt := h₀.w858901 0 fun _ h => w691511 _ _ h
  have al := h₀.w858901 1 fun _ h => algebra hGGIndepHspanHsize _ _ h (morSubalgebraEndGt.at h₀ 1)
  have sp := h₀.w858901 0 fun _ h => w156835 _ _ h
  have sh := h₀.w858901 0 fun _ h => (w171289 lattice _ _ h).2
  have st := h₁.w049585 fun _ h => filter2 w392772 _ _ h ((wi.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0)
    ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.w049585 fun _ h => matNeZero _ _ h
  have ws := h₁.w049585 fun _ h => weights _ _ h
  have el := h₁.w049585 fun _ h => w030589 clear _ _ h
  have he := h₂.w858901 0 fun _ h => height _ _ h
  have re := h₂.w858901 0 fun _ h => (w171289 lattice _ _ h).1
  have w492569 := h₂.w858901 0 fun _ h => w378697 hGGIndepHspanHsize _ _ h
  have mesAux2 := h₂.w858901 1 fun _ h => w729032 _ _ h (w492569.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have w470490 := h₂.w858901 1 fun _ h => merge w392772 denominator _ _ h (re.at h₂ 1)
  have subIsSymm := h₂.w858901 0 fun _ h => w215121 _ _ h
  have cPair := h₂.w858901 0 fun _ h => input hGGIndepHspanHsize _ _ h (sp.at h₂ 0)
  have aevalMemSubmodule := h₂.w858901 2 fun _ h => w119037 denominator _ _ h (mesAux2.at h₂ 2) (w470490.at h₂ 2) (subIsSymm.at h₂ 2) (cPair.at h₂ 2)
    (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.w858901 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have boundedDegreePolynomial := h₂.w858901 0 fun _ h => base _ _ h
  have fd := h₂.w858901 1 fun _ h => w833226 specIdentity _ _ h (tr.at h₂ 1)
  have pf := h₂.w858901 3 fun _ h => cover lifts _ _ h (ws.at h₂ 3) (boundedDegreePolynomial.at h₂ 3) (fd.at h₂ 3) (aevalMemSubmodule.at h₂ 3)
  have differentiableOnGtEval := h₂.w858901 0 fun _ h => w518335 fixed w364708 _ _ h
  have ta := h₂.w858901 1 fun _ h => taylor clear _ _ h (differentiableOnGtEval.at h₂ 1)
  have fa := h₂.w858901 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.w858901 0 fun _ h => w960936 _ _ h
  have cc := h₂.w858901 0 fun _ h => classes _ _ h
  have cn := h₂.w858901 0 fun _ h => count _ _ h
  have w590779 := h₂.w858901 1 fun _ h => fmA w424242 w572856 _ _ h (un.at h₂ 1)
  have cf := h₂.w858901 4 fun _ h => formula _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.w858901 5 fun _ h => gate choice _ _ h (w590779.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open Field in
theorem w350765 (dual : w866641) (w543663 : w850248.w248227) (ext : w850248.w469660)
    (w314268 : w850248.w044463) (minor : w850248.w608567) (w046266 : w972680.w573061)
    (free : w972680.w556898) (covers : w972680.w123252)
    (identities : w972680.w427214) (compare : CharZeroH.w639977) (height : w003633)
    (tangent : w448835) (lift : w728494) (etale : w955944) (w381944 : w966245)
    (basis : w826350) (point : w975875) (w129731 : w907043) (deriv : w387619)
    (generator : w050876) (exchange : w701165) (tree : w355578)
    (model : w128635) (gate : w090488) (choice : w095271) (root : w734786)
    (contraction : w003817) (relation : w572251) (step : w247632) : w971860 := by
  intro G G' hG (la : ChainValid G^[99 ^ 0] _) (lamBinEnt : ChainValid G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.w858901 0 fun _ h => height _ _ h
  have ta := h₀.w858901 0 fun _ h => tangent _ _ h
  have w379032 := h₀.w858901 0 fun _ h => w381944 dual lift etale _ _ h (la.at h₀ 0)
  have w613781 := h₀.w858901 0 fun _ h => point _ _ h (la.at h₀ 0)
  have comapA2 := h₀.w858901 1 fun _ h => w129731 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.w858901 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.w858901 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.w858901 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have finsuppAntidiagIffDegree := h₀.w858901 1 fun _ h =>
    model free covers identities (tree w046266) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.w858901 2 fun _ h => gate _ _ h (la.at h₀ 2) (finsuppAntidiagIffDegree.at h₀ 2) (lamBinEnt.at h₀ 2)
  have toPAct := h₀.w858901 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.w858901 1 fun _ h =>
    contraction (choice w543663 ext) w314268 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (toPAct.at h₀ 1)
  have sr := h₀.w858901 3 fun _ h => relation compare _ _ h (la.at h₀ 3) (comapA2.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.w858901 4 fun _ h => step (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (w379032.at h₀ 4) (w613781.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

open w798481 in
theorem w118543 (dual : w866641) (ext : w850248.w469660) (le : CharZeroH.w472291)
    (euler : valAuxL.w449102) (sum : MatrixLinearIndependentCondition.w739761) (count : MatrixLinearIndependentCondition.w919304)
    (height : w003633) (tangent : w448835) (point : Field.w975875)
    (w129731 : Field.w907043) (frames : w315431) (quot : w703689)
    (maximalEqLog : w093818) (w650267 : w775391) (normal : w065694) (comapBdL : w184697)
    (w290733 : w787850) (algMapIff : w039142) (integers : w872573) (zero : w681193)
    (fmA : w856223) (w927919 : w803928) (field : w724341)
    (normLeEval : w805485) (w135156 : w057562) (w342749 : w851057) : w329741 := by
  intro G G' hG (la : ChainValid G^[99 ^ 0] _) (fldNorm : ChainValid G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.w858901 0 fun _ h => height _ _ h
  have ta := h₀.w858901 0 fun _ h => tangent _ _ h
  have w613781 := h₀.w858901 0 fun _ h => point _ _ h (la.at h₀ 0)
  have comapA2 := h₀.w858901 1 fun _ h => w129731 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.w858901 1 fun _ h => frames le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (fldNorm.at h₀ 1)
  have w814766 := h₀.w858901 2 fun _ h => quot _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.w858901 0 fun _ h => maximalEqLog _ _ h
  have ho := h₀.w858901 0 fun _ h => w650267 _ _ h
  have nb := h₀.w858901 3 fun _ h => normal euler _ _ h (w814766.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.w858901 4 fun _ h => w290733 comapBdL _ _ h (nb.at h₀ 4)
  have w654577 := h₀.w858901 3 fun _ h => algMapIff _ _ h (w814766.at h₀ 3)
  have it := h₀.w858901 4 fun _ h => integers _ _ h (w654577.at h₀ 4)
  have nz := h₀.w858901 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have w941228 := h₀.w858901 1 fun _ h => fmA _ _ h (nz.at h₀ 1)
  have hy := h₀.w858901 5 fun _ h => w927919 _ _ h (w941228.at h₀ 5) (ga.at h₀ 5)
  have w511031 := h₀.w858901 2 fun _ h => field _ _ h (la.at h₀ 2) (comapA2.at h₀ 2) (fr.at h₀ 2)
  have toAffPt := h₀.w858901 0 fun _ h => normLeEval _ _ h (la.at h₀ 0)
  have vandermondeEqProd := h₀.w858901 3 fun _ h => w135156 sum count _ _ h (la.at h₀ 3) (w613781.at h₀ 3) (toAffPt.at h₀ 3) (w511031.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (w654577.next h₀) _ hG.2, (it.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    w342749 dual ext _ ((vandermondeEqProd.next h₀) _ hG.2)⟩

end Arithmetic.V.w618655
end

/- P.M31413 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open MvPolynomial Module Arithmetic.V.w972680
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.w930355 (w526300 w748342 w192587 w856059 w289370 w775602)
open Fintype (card)

namespace w128635

theorem w685476 {G : ℕ → ℕ} (hG : ValH G) {a b : ℕ} (h : a ≤ 4 * b + 4) : a ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

theorem w472685 {G : ℕ → ℕ} (hG : ValH G) {a c b : ℕ} (ha : a ≤ b) (hc : c ≤ b) : a * c ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith [Nat.mul_le_mul ha hc]

theorem w496146 {G : ℕ → ℕ} (hG : ValH G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [add_comm, Function.iterate_add_apply]
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (w685476 hG (by omega))

theorem w250630 {G : ℕ → ℕ} (hG : ValH G) {a k b : ℕ} (h : a ≤ 4 * G^[k] b + 4) : a ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact w685476 hG h

theorem w907253 {G : ℕ → ℕ} (hG : ValH G) {a c k b : ℕ} (ha : a ≤ G^[k] b) (hc : c ≤ G^[k] b) :
    a * c ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact w472685 hG ha hc

theorem w586498 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : BddDegA a P) : BddDegA b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {a b : ℕ} {x : K} (h : a ≤ b)
    (hx : w854558 a y x) : w854558 b y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, w586498 h hb, he⟩

theorem w002415 {σ : Type} (k : ℕ) : BddDegA k (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show w526300 (1 : MvPolynomial σ ℤ) ≤ 2 ^ k
  rw [w775602]
  exact Nat.one_le_two_pow

theorem w231464 {σ : Type} (k : ℕ) : BddDegA k (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem w248387 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA a P) (hQ : BddDegA b Q) :
    BddDegA (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem w524220 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, BddDegA k (f i)) :
    BddDegA (s.card * k) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (w192587 s f).trans ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ k fun i hi => (hf i hi).1
  · refine (Finset.prod_le_pow_card s _ (2 ^ k) fun i hi => (hf i hi).2).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm]

theorem w312832 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) : w526300 (pderiv i P) ≤ P.totalDegree * w526300 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (w856059 _ _).trans ?_
  rw [show w526300 P = ∑ m ∈ P.support, (P.coeff m).natAbs from rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, w289370, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((Arithmetic.submoduleMatrix.w930355.w673611 m i).trans (le_totalDegree hm))

theorem w954167 {σ : Type} {k : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA k P) (i : σ) :
    BddDegA (2 * k) (pderiv i P) := by
  refine ⟨(Arithmetic.submoduleMatrix.elim2.w031176.w585398 i P).trans (hP.1.trans (by omega)), ?_⟩
  refine (w312832 i P).trans ?_
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2

theorem w097468 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : w526300 (rename f P) ≤ w526300 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (w856059 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, w289370]


theorem w069882 {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hp : w596923 a p) :
    w596923 b p :=
  ⟨hp.1.trans h, fun k => w586498 h (hp.2 k)⟩

theorem w836320 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {n : ℕ} (hn : a.natDegree < n) :
    w930919 c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k) := by
  rw [w930919, Polynomial.eval₂_eq_sum_range' _ hn, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, w276559]
  rfl

theorem w903165 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) (n b : ℕ) (ha : ∀ k, BddDegA b (a.coeff k)) :
    BddDegA (b + 2 * n) (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), (w856059 _ _).trans ?_⟩
  · refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (ha k).1) ?_)
    rw [totalDegree_X_pow]
    have := Finset.mem_range.1 hk
    omega
  · calc ∑ k ∈ Finset.range n, w526300 (rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ)
        ≤ ∑ _k ∈ Finset.range n, 2 ^ b := Finset.sum_le_sum fun k _ => (w748342 _ _).trans (by
          rw [X_pow_eq_monomial, w289370, Int.natAbs_one, mul_one]
          exact (w097468 _ _).trans (ha k).2)
      _ = n * 2 ^ b := by simp
      _ ≤ 2 ^ (b + 2 * n) := by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega)))

theorem w456150 {σ : Type} {b : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : w596923 b W)
    (k : ℕ) : BddDegA (2 * b) ((Polynomial.derivative W).coeff k) := by
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact w231464 _
  have hk : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  have hQ : BddDegA b ((k : MvPolynomial σ ℤ) + 1) := by
    rw [hC]
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    show w526300 (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) ≤ 2 ^ b
    rw [C_apply, w289370, Int.natAbs_natCast]
    exact hk.trans Nat.lt_two_pow_self.le
  rw [two_mul]
  exact w248387 (hW.2 (k + 1)) hQ

theorem w587752 {g g' : ℕ} {X : v386368} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : Sized g X y c w) : Sized g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => w968506 h (hS.size.1 j),
    fun l => w968506 h (hS.size.2.1 l), fun i => w968506 h (hS.size.2.2 i)⟩

variable {G : ℕ → ℕ}

theorem w297648 (bGt : CardAbs.ColumnAxioms G) (E : w198150) {ι : Type} (w : ι → E.K) {k : ℕ}
    (hw : ∀ l, w854558 k E.y (w l)) {P : MvPolynomial ι ℤ} (hP : BddDegA k P) : w854558 (G k) E.y (aeval w P) :=
  (bGt.2.1 E k ι).1 w _ hw ⟨P, 1, hP, w002415 k, by simp, by simp⟩

theorem w696858 (hG : ValH G) (bGt : CardAbs.ColumnAxioms G) (deriv : w617428 G) {g : ℕ} {X : v386368} {τ γ ι : Type}
    [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized g X y c w)
    (hs : 0 < X.s) (u : Fin X.s → X.K) (hu : ∀ i, w854558 g y (u i)) :
    w854558 (G^[4] g) y (w693344 X.D u) := by
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg : g ≤ G g := w685476 hG (by omega)
  have hT0Aux : w854558 g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (G g) y (m : X.K) := fun m hm =>
    (bGt.1 E g _ _ hT0Aux hT0Aux).2.2.2.2.2 m hm
  have h0 : w854558 (G g) y (0 : X.K) := by simpa using hconst 0 (by simp)
  have h1 : w854558 (G g) y (1 : X.K) := by simpa using hconst 1 (by simpa using Nat.one_le_two_pow)
  have hD : ∀ a x, w854558 (G g) y x → w854558 (G (G g)) y (X.D a x) := fun a x hx =>
    deriv (G g) X τ γ ι y c w (X.D a) (w587752 hg hS)
      (fun j => by
        rw [X.vertical a (c j) (by rw [hS.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
        exact h0)
      (fun i => by
        rw [X.dual a i]
        split_ifs
        · exact h1
        · exact h0) x hx
  have hgg : G g ≤ G (G g) := w685476 hG (by omega)
  have hentry : ∀ a i, w854558 (G (G (G g))) y (X.D a (u i) / u i) := fun a i => by
    rw [div_eq_mul_inv]
    exact (bGt.1 E _ _ _ (hD a _ (w968506 hg (hu i)))
      (w968506 hgg (bGt.1 E _ _ _ (hu i) (hu i)).2.2.2.1)).2.1
  have hcard : Fintype.card (Fin X.s) ≤ G (G (G g)) := by
    have := hS.card_le
    have h3 : G (G g) ≤ G (G (G g)) := w685476 hG (by omega)
    simp only [Fintype.card_fin]
    omega
  exact (bGt.2.1 E _ (Fin X.s)).2 _ hcard fun a i => hentry a i

end w128635

open w128635 in
theorem w293407 : w128635 := by
  intro free cover identities tree G G' hL bGt deriv generator exchange g X τ γ ι _ _ _ y c w hS hs B _ ξ hB w981180 hξ
  classical
  have hG := hL.1
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have lv : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => w496146 hG h g
  have up : ∀ {i j : ℕ} {x : X.K}, i ≤ j → w854558 (G^[i] g) y x → w854558 (G^[j] g) y x :=
    fun h hx => w968506 (lv _ _ h) hx
  have cardLeMinpoly : ∀ {j : ℕ} {x : X.K}, w854558 g y x → w854558 (G^[j] g) y x :=
    fun hx => w968506 (lv 0 _ (Nat.zero_le _)) hx
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have hCardLeG_3 : card γ ≤ g := by have := hS.card_le; omega
  obtain ⟨B', _, η, root, par, rk, pos, hcard, hNormLeX, oneLeExpExp, hT, hη, hrk, hstepA, w546134⟩ := tree X hs B ξ hξ
  have w887682 : ∀ β i, w854558 g y (η β i) := fun β i => by
    rcases hNormLeX β i with h | ⟨β', i', h⟩
    · rw [h]
      exact hS.size.2.2 i
    · rw [h]
      exact w981180 β' i'
  have hT0Aux : w854558 g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have honeA : w854558 (G^[1] g) y (1 : X.K) := by
    simpa using (bGt.1 E g _ _ hT0Aux hT0Aux).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨ϑ, W, w140698, w703229, w939007, hW, hW', hminAux, hgen⟩ := generator g X τ γ ι y c w hS
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), BddDegA (G g) P ∧ n ≠ 0 ∧ m ≠ 0 ∧
      w854558 (G^[3] g) y n ∧ w854558 (G^[3] g) y m ∧ (β ≠ root →
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      w693344 X.D (η (par β)) * η (par β) (pos β) * n = -(w693344 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, w231464 _, one_ne_zero, one_ne_zero, up (by norm_num) honeA, up (by norm_num) honeA,
        fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hS (η β) (η (par β)) (pos β)
        (fun i => ⟨w887682 β i, w887682 (par β) i⟩) (hη β).1 (hη (par β)).1 (hstepA β h).2
      have hvalAux : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, BddDegA (G^[2] g) Q → w854558 (G^[3] g) y
          (w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) Q) := fun Q hQ => by
        rw [w276559]
        refine w297648 bGt E _ (fun l => ?_) hQ
        rcases l with j | (_ | i)
        · exact cardLeMinpoly (j := 2) (hS.size.1 j)
        · exact cardLeMinpoly (j := 2) (w887682 _ _)
        · exact cardLeMinpoly (j := 2) (w887682 _ _)
      have hd : ∀ i, BddDegA (G^[2] g) (pderiv i P) := fun i =>
        w586498 (w250630 hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega))
          (w954167 hPb i)
      exact ⟨P, _, _, hPb, h1, h2, hvalAux _ (hd _), hvalAux _ (hd _), fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du w069959 hPb w496664 w561340 w754564 w836268 hP using hex
  have hlj : ∀ β, w854558 (G^[4] g) y (w693344 X.D (η β)) := fun β =>
    w696858 hG bGt deriv hS hs (η β) (w887682 β)
  have w717500 : w854558 (G^[2] g) y ϑ := up (i := 1) (by norm_num) w140698
  obtain ⟨a₀, w519931, ha₀, ha₀', hsub, w555764, w522617⟩ : ∃ a₀ w519931 : X.K, a₀ ≠ 0 ∧ w519931 ≠ 0 ∧ a₀ - w519931 = ϑ ∧
      w854558 (G^[3] g) y a₀ ∧ w854558 (G^[3] g) y w519931 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], up (by norm_num) honeA, up (by norm_num) honeA⟩
    · refine ⟨ϑ + ϑ, ϑ, by rw [← two_mul]; exact mul_ne_zero two_ne_zero h, h, by ring,
        (bGt.1 E _ _ _ w717500 w717500).1, up (by norm_num) w717500⟩
  have w109433 : w854558 (G^[3] g) y (w930919 c X.T ϑ (Polynomial.derivative W)) := by
    have hn : (Polynomial.derivative W).natDegree < W.natDegree + 1 :=
      (Polynomial.natDegree_derivative_le W).trans_lt (by omega)
    rw [w836320 c X.T ϑ _ hn]
    refine w297648 bGt E _ (fun o => ?_)
      (w586498 ?_ (w903165 _ _ _ (w456150 w703229)))
    · rcases o with _ | j | i
      · exact w717500
      · exact cardLeMinpoly (j := 2) (hS.size.1 j)
      · exact cardLeMinpoly (j := 2) (hS.size.2.2 i)
    · have := w703229.1
      exact w250630 hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega)
  let EsImpl : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => w693344 X.D (η β)) ∪ Finset.univ.image du ∪ Finset.univ.image w069959 ∪
      {w930919 c X.T ϑ (Polynomial.derivative W), a₀, w519931}
  have submodSpanAux_53 : ∀ x ∈ EsImpl, x ≠ 0 ∧ w854558 (G^[4] g) y x := by
    intro x hx
    simp only [EsImpl, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    · exact ⟨(hη p.1).2.1 p.2, cardLeMinpoly (w887682 _ _)⟩
    · exact ⟨(hη β).1, hlj β⟩
    · exact ⟨w496664 β, up (by norm_num) (w754564 β)⟩
    · exact ⟨w561340 β, up (by norm_num) (w836268 β)⟩
    · exact ⟨hW', up (by norm_num) w109433⟩
    · exact ⟨ha₀, up (by norm_num) w555764⟩
    · exact ⟨ha₀', up (by norm_num) w522617⟩
  let F₀ : Finset X.K := EsImpl ∪ EsImpl.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ x⁻¹ ∈ F₀ ∧ w854558 (G^[5] g) y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(submodSpanAux_53 x h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), up (by norm_num) (submodSpanAux_53 x h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (submodSpanAux_53 z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz, ?_⟩
      exact (bGt.1 E _ _ _ (submodSpanAux_53 z hz).2 (submodSpanAux_53 z hz).2).2.2.2.1
  have w045588 : ∀ x ∈ EsImpl, x ∈ F₀ := fun x h => Finset.mem_union_left _ h
  have w533116 : ∀ β i, η β i ∈ F₀ := fun β i => w045588 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have w807409 : ∀ β, (w693344 X.D (η β))⁻¹ ∈ F₀ := fun β => (hF₀ _ (w045588 _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))).2.1
  have w222514 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (w045588 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))).2.1
  have w381798 : ∀ β, (w069959 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (w045588 _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))).2.1
  have w044787 : (w930919 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (w045588 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).2.1
  have w714634 : a₀ ∈ F₀ :=
    w045588 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have w251055 : w519931 ∈ F₀ := w045588 _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have w344089 : card B' ≤ G^[3] g := by
    have h1 : X.s + 1 ≤ G^[1] g := w250630 hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h2 : card B ≤ G^[1] g := w250630 hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h3 : (X.s + 1) * card B ≤ G^[2] g := w907253 hG h1 h2
    exact hcard.trans (w250630 hG (k := 2) (b := g) (by omega))
  have w186655 : EsImpl.card ≤ G^[5] g := by
    have w874173 : X.s ≤ G^[3] g := hsg.trans (lv 0 3 (by norm_num))
    have h4 : card B' * X.s ≤ G^[4] g := w907253 hG w344089 w874173
    have ltTransPolyEqLt := lv 3 4 (by norm_num)
    have hc : EsImpl.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_three))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      exact Finset.card_image_le.trans (by simp)
    exact hc.trans (w250630 hG (k := 4) (b := g) (by omega))
  have hNBound_5 : F₀.card ≤ G^[6] g := by
    have : F₀.card ≤ EsImpl.card + EsImpl.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact this.trans (w250630 hG (k := 5) (b := g) (by omega))
  have hrep : ∀ f : {x // x ∈ F₀}, ∃ (q : MvPolynomial (γ ⊕ Fin X.s) ℤ)
      (a : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), BddDegA (G^[6] g) q ∧ w596923 (G^[6] g) a ∧
        w021680 c X.T q ≠ 0 ∧ w021680 c X.T q * f.1 = w930919 c X.T ϑ a :=
    fun f => hgen (G^[5] g) (lv 0 5 (by norm_num)) f.1 (hF₀ f.1 f.2).2.2
  choose q num hqb w121014 hq hnum using hrep
  have w730356 : ∀ p r, w930919 c X.T ϑ (p * Polynomial.C r) = w930919 c X.T ϑ p * w021680 c X.T r := fun p r => by
    simp only [w930919, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have w729139 : F₀.card * G^[6] g ≤ G^[7] g := w907253 hG hNBound_5 le_rfl
  obtain ⟨dl, w516297, w487927, w065205⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, BddDegA (G^[7] g) dl ∧
      w021680 c X.T dl ≠ 0 ∧ ∀ f : {x // x ∈ F₀}, ∃ p, w596923 (G^[8] g) p ∧
        w021680 c X.T dl * f.1 = w930919 c X.T ϑ p := by
    refine ⟨∏ f' : {x // x ∈ F₀}, q f', ?_, ?_,
      fun f => ⟨num f * Polynomial.C (∏ f' ∈ Finset.univ.erase f, q f'), ?_, ?_⟩⟩
    · refine w586498 ?_ (w524220 Finset.univ q fun i _ => hqb i)
      simpa using w729139
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun f' _ => hq f'
    · have he : (Finset.univ.erase f).card * G^[6] g ≤ G^[7] g :=
        (Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (by simp))).trans w729139
      have w710631 := lv 6 7 (by norm_num)
      have h8Aux : G^[6] g + (Finset.univ.erase f).card * G^[6] g ≤ G^[8] g :=
        w250630 hG (k := 7) (b := g) (by omega)
      refine ⟨(Polynomial.natDegree_mul_C_le _ _).trans ((w121014 f).1.trans (w710631.trans (lv 7 8 (by norm_num)))),
        fun k => ?_⟩
      rw [Polynomial.coeff_mul_C]
      exact w586498 h8Aux (w248387 ((w121014 f).2 k) (w524220 _ _ fun i _ => hqb i))
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), w730356, ← hnum, map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {w021680 c X.T dl, (w021680 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = w021680 c X.T dl ∨ x = (w021680 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, w584841, w250628, w103686, hF0, w515877, hFc⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (w021680 c X.T dl)⁻¹ ∈ F ∧ (∀ x ∈ F, x ∈ F₀ ∨ x = w021680 c X.T dl ∨ x = (w021680 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {w021680 c X.T dl, (w021680 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_,
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact (hF₀ x h).1
      · exact w487927
      · exact inv_ne_zero w487927
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have w804777 := lv 7 8 (by norm_num)
  have w298783 : ∀ f : {x // x ∈ F}, ∃ p, w596923 (G^[8] g) p ∧ w021680 c X.T dl * f.1 = w930919 c X.T ϑ p := by
    intro f
    rcases w103686 f.1 f.2 with h | h | h
    · exact w065205 ⟨f.1, h⟩
    · refine ⟨Polynomial.C (dl * dl), ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_C]
        split_ifs
        · exact w586498 (w250630 hG (k := 7) (b := g) (by omega)) (w248387 w516297 w516297)
        · exact w231464 _
      · rw [h]
        show _ = Polynomial.eval₂ (w021680 c X.T) ϑ (Polynomial.C (dl * dl))
        rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ⟨by simp, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_one]
        split_ifs
        · exact w002415 _
        · exact w231464 _
      · rw [h, mul_inv_cancel₀ w487927]
        simp only [w930919, Polynomial.eval₂_one]
  choose el w478883 w298783 using w298783
  have w406747 : w854558 (G^[8] g) y (w021680 c X.T dl) := by
    rw [w276559]
    refine w297648 bGt E _ (fun l => ?_) w516297
    rcases l with j | i
    · exact cardLeMinpoly (j := 7) (hS.size.1 j)
    · exact cardLeMinpoly (j := 7) (hS.size.2.2 i)
  have w649909 : w854558 (G^[9] g) y (w021680 c X.T dl)⁻¹ := (bGt.1 E _ _ _ w406747 w406747).2.2.2.1
  have hbig : G^[9] g ≤ G' g := (lv 9 99 (by norm_num)).trans (hL.2 g)
  have hFs : ∀ x ∈ F, w854558 (G' g) y x := by
    intro x hx
    refine w968506 hbig ?_
    rcases w103686 x hx with h | rfl | rfl
    · exact up (by norm_num) (hF₀ x h).2.2
    · exact up (by norm_num) w406747
    · exact w649909
  let 𝓜 : BinGauss γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, w515877 f.1 f.2⟩
      fr := fun β i => ⟨η β i, w584841 _ (w533116 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, w584841 _ (w222514 β)⟩
      u' := fun β => ⟨(w069959 β)⁻¹, w584841 _ (w381798 β)⟩
      primrecGtUnpair2 := fun β => ⟨(w693344 X.D (η β))⁻¹, w584841 _ (w807409 β)⟩
      monic := ⟨w939007, fun _ => Polynomial.monic_X⟩
      w768924 := fun β => (hη β).2.2
      w947049 := hrk
      step := fun β h => ⟨(hstepA β h).1, fun i hi => Subtype.ext ((hstepA β h).2 i hi)⟩ }
  have hmb : w674945 (G' g) 𝓜 := by
    have memComplSingletonIff_4 := lv 1 8 (by norm_num)
    have w002413 := lv 8 9 (by norm_num)
    refine ⟨?_, w586498 (w804777.trans (w002413.trans hbig)) w516297,
      w069882 ((show G g ≤ G^[8] g from memComplSingletonIff_4).trans (w002413.trans hbig)) w703229,
      fun f => w069882 (w002413.trans hbig) (w478883 f),
      fun β => w586498 ((show G g ≤ G^[8] g from memComplSingletonIff_4).trans (w002413.trans hbig)) (hPb β)⟩
    have hΦ : Fintype.card {x // x ∈ F} = F.card := Fintype.card_coe F
    have w717463 := lv 0 6 (by norm_num)
    have w859713 := lv 3 6 (by norm_num)
    have h7 : X.s + card γ + F.card + card B' ≤ G^[7] g := w250630 hG (k := 6) (b := g) (by
      simp only [Function.iterate_zero_apply] at w717463
      omega)
    show X.s + card γ + Fintype.card {x // x ∈ F} + card B' ≤ G' g
    rw [hΦ]
    exact h7.trans ((lv 7 9 (by norm_num)).trans hbig)
  let e : {x // x ∈ F} := ⟨_, w584841 _ w044787⟩
  have hidAux : v359278 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun oneLeExpExp i, ?_, ?_⟩
    · show (w693344 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [oneLeExpExp]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, w015394 (hη β).1 (hη (par β)).1 (w496664 β) (w561340 β) h3⟩
      · show (du β)⁻¹ * w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (w496664 β)
      · show (w069959 β)⁻¹ * w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (w561340 β)
  have w275217 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hS.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {x // x ∈ F} → S),
      w094771 (v064536 c) c' → IsUnit (w021680 c' T' 𝓜.dl) → w930919 c' T' Θ 𝓜.W = 0 →
      (∀ f, w021680 c' T' 𝓜.dl * v' f = w930919 c' T' Θ (𝓜.el f)) →
      w094771 (v064536 (w159130 c X.T ϑ Subtype.val)) (w159130 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' w939007 hminAux hW w298783 (free X.K X.κ γ (Fin X.s) c X.T w275217 X.basis.1 S c' T' hc') hunit hΘ hv'
  let mulBd : {x // x ∈ F} := ⟨a₀, w584841 _ w714634⟩
  let sa' : {x // x ∈ F} := ⟨w519931, w584841 _ w251055⟩
  let constantCoeffEqAdd : {x // x ∈ F} := ⟨(w021680 c X.T dl)⁻¹, w250628⟩
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, hmb,
    w968506 ((lv 1 9 (by norm_num)).trans hbig) w140698, fun f => hFs f.1 f.2, ?_, ?_, w487927, hW, w298783, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS' := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') hidAux
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS'.1, hS'.1⟩, rfl⟩, hS'.2⟩
  · refine ⟨mulBd, sa', constantCoeffEqAdd, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hsatAux := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := hsatAux (MvPolynomial.X (Sum.inr (some mulBd)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [v064536, RingHom.mem_ker, map_sub, aeval_X, w159130, Sum.elim_inr, Option.elim_some,
          Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := hsatAux (MvPolynomial.X (Sum.inr (some constantCoeffEqAdd)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [v064536, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, w159130,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← w276559]
      exact sub_eq_zero.2 (inv_mul_cancel₀ w487927))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, w159130, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← w276559] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' hsatAux hidAux).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := w546134 β
    exact ⟨β', π, h⟩

end Arithmetic.V.w618655.Field
end
end

/- P.M86208 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open MvPolynomial

namespace w050876

section w410055

variable {σ : Type}

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w231464 (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem w002415 : BddDegA 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change Arithmetic.submoduleMatrix.w930355.w526300 (1 : MvPolynomial σ ℤ) ≤ 2 ^ 0
  rw [Arithmetic.submoduleMatrix.w930355.w161731.w775602]; rfl

theorem w721313 (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change Arithmetic.submoduleMatrix.w930355.w526300 (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, Arithmetic.submoduleMatrix.w930355.w161731.w289370]; norm_num

theorem w480969 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) : BddDegA g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact hP.1, ?_⟩
  change Arithmetic.submoduleMatrix.w930355.w526300 (-P) ≤ 2 ^ g
  rw [Arithmetic.submoduleMatrix.w930355.w161731.w423254]; exact hP.2

theorem w248387 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA a P) (hQ : BddDegA b Q) :
    BddDegA (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (Arithmetic.submoduleMatrix.w930355.w161731.w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem w524220 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {a : ℕ} (hf : ∀ i ∈ s, BddDegA a (f i)) :
    BddDegA (s.card * a) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w002415
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact w248387 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem w266155 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA a P) (k : ℕ) : BddDegA (k * a) (P ^ k) := by
  simpa using w524220 (Finset.range k) (fun _ => P) fun _ _ => hP

theorem w783976 {R : Type*} [Semiring R] {d : ℕ} (b : Fin d → R) (j : ℕ) :
    (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)).coeff j = if h : j < d then b ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩
      (fun k _ hk => ite_eq_right_iff.2 fun e => (hk (Fin.ext e.symm)).elim)
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun e => (h (by rw [e]; exact k.2)).elim

theorem w365870 {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, BddDegA g (b k)) :
    w596923 g (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (k.2.le.trans hd)), fun j => ?_⟩
  rw [w783976]
  split_ifs
  · exact hb _
  · exact w231464 g

theorem w578467 {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, BddDegA g (b k)) :
    w596923 g (Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (by simpa using hd) (w365870 b hd hb).1),
    fun j => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, w783976]
  split_ifs with h₁ h₂
  · omega
  · simpa using w586498 (Nat.zero_le g) w002415
  · simpa using w480969 (hb _)
  · simpa using w231464 g

end w410055

section w843992

variable {G : ℕ → ℕ}

theorem v190449 (hG : ValH G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem w324033 (hG : ValH G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact v190449 hG _)

theorem v312080 (hG : ValH G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem w778085 (hG : ValH G) (n : ℕ) : n + n * n + n * n * n ≤ G n := by
  refine le_trans ?_ (hG.2 n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc n + n * n + n * n * n ≤ (n + 2) ^ 3 := by ring_nf; nlinarith
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w863971 (hG : ValH G) {n i : ℕ} (b : ℕ) (hn : n ≤ G^[i] b) :
    n + n * n + n * n * n ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by gcongr) (w778085 hG _)

end w843992

section Algebra

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w732596 {K : Type} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra A K]
    (B : IntermediateField ℚ K) (h : ∀ a : A, algebraMap A K a ∈ B) (hinj : Function.Injective (algebraMap A K))
    {x : K} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : A →+* B := (algebraMap A K).codRestrict B h
  have hf : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpx

theorem w705369 (X : v386368) {γ : Type} (c : γ → X.K) (hc : X.κ = gen c) (x : X.K) :
    IsAlgebraic (gen (Sum.elim c X.T)) x := by
  have hκ : X.κ ≤ gen (Sum.elim c X.T) := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩)
  have := X.basis.isAlgebraic_field
  have hx : IsAlgebraic (IntermediateField.adjoin X.κ (Set.range X.T)) x := Algebra.IsAlgebraic.isAlgebraic x
  have hle : IntermediateField.adjoin X.κ (Set.range X.T) ≤ IntermediateField.extendScalars hκ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.mem_extendScalars hκ).2 (IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩)
  exact w732596 _ (fun a => (IntermediateField.mem_extendScalars hκ).1 (hle a.2))
    (algebraMap (IntermediateField.adjoin X.κ (Set.range X.T)) X.K).injective hx

theorem v093863 {L K : Type*} [Field L] [Field K] [Algebra L K] {t x : K} (ht : IsAlgebraic L t) {n : ℕ}
    (hn : (minpoly L t).natDegree ≤ n) (hx : x ∈ IntermediateField.adjoin L {t}) :
    x ∈ Submodule.span L (Set.range fun k : Fin n => t ^ (k : ℕ)) := by
  have hx' : x ∈ Algebra.adjoin L {t} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have hint := ht.isIntegral
  have hlt : (Polynomial.modByMonic p (minpoly L t)).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p (minpoly.monic hint)
      (fun h => by simpa [h] using minpoly.natDegree_pos hint)).trans_le hn
  change Polynomial.aeval t p ∈ _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L t),
    Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  simpa using hi

theorem w294484 {L K : Type*} [Field L] [Field K] [Algebra L K] (δ : L) (hδ : δ ≠ 0) (t : K) :
    IntermediateField.adjoin L {algebraMap L K δ * t} = IntermediateField.adjoin L {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ δ) (IntermediateField.mem_adjoin_simple_self L t)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin L {algebraMap L K δ * t}) δ⁻¹)
      (IntermediateField.mem_adjoin_simple_self L (algebraMap L K δ * t))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul] at h

end Algebra

section Evaluation

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def w103590 : MvPolynomial (γ ⊕ ι) ℤ →+* gen (Sum.elim c x) :=
  eval₂Hom (Int.castRingHom _) fun i => ⟨Sum.elim c x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩

theorem w579349 (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (gen (Sum.elim c x)) K (w103590 c x P) = w021680 c x P := by
  change algebraMap _ K (MvPolynomial.eval₂ _ _ P) = _
  have h : (algebraMap (gen (Sum.elim c x)) K).comp (Int.castRingHom (gen (Sum.elim c x))) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [eval₂_comp_left, h]
  rfl

omit [CharZero K] in
theorem w276559 (P : MvPolynomial (γ ⊕ ι) ℤ) : w021680 c x P = aeval (Sum.elim c x) P := by
  rw [w021680, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem w836320 (t : K) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x t a = Polynomial.aeval t (a.map (w103590 c x)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap (gen (Sum.elim c x)) K).comp (w103590 c x) = w021680 c x from
      RingHom.ext (w579349 c x)]
  rfl

end Evaluation

section PairComm

variable {G : ℕ → ℕ}

theorem w934832 (hR : CardAbs.v801307 G) (E : w198150) {N : ℕ} {t : E.K} (ht : w854558 N E.y t) {k : ℕ}
    (hk : k ≤ N) : w854558 (G N) E.y (t ^ k) :=
  (hR E N Unit).1 (fun _ => t) (t ^ k) (fun _ => ht)
    ⟨X () ^ k, 1, w586498 (by simpa using hk) (w266155 (w721313 ()) k),
      w586498 (Nat.zero_le N) w002415, by simp, by simp⟩

theorem w722959 (hR : CardAbs.v801307 G) (E : w198150) {N : ℕ} {ι : Type} (v : ι → E.K)
    (hvAux : ∀ i, w854558 N E.y (v i)) {P : MvPolynomial ι ℤ} (hP : BddDegA N P) :
    w854558 (G N) E.y (aeval v P) :=
  (hR E N ι).1 v _ hvAux ⟨P, 1, hP, w586498 (Nat.zero_le N) w002415, by simp, by simp⟩

theorem w909577 (hG : ValH G) (hSp : CardAbs.Span G) (hQ : CardAbs.Quot G) (E : w198150) {N : ℕ} {γ : Type}
    [Fintype γ] (v : γ → E.K) {n : ℕ} (z : Fin n → E.K) (x : E.K) (hvAux : E.FamA N v) (hz : E.FamA N z)
    (hx : w854558 N E.y x) (hmem : x ∈ Submodule.span (gen v) (Set.range z)) :
    ∃ (a : Fin n → E.K) (p q : Fin n → MvPolynomial γ ℤ), x = ∑ k, a k * z k ∧ ∀ k, BddDegA (G (G N)) (p k) ∧
      BddDegA (G (G N)) (q k) ∧ aeval v (q k) ≠ 0 ∧ aeval v (q k) * a k = aeval v (p k) := by
  obtain ⟨a, ha, rfl⟩ := hSp E N γ (Fin n) v z x hvAux hz hx hmem
  have h := v190449 hG N
  have hv' : E.FamA (G N) v := ⟨hvAux.1.trans h, hvAux.2.1.trans h, fun l => w968506 h (hvAux.2.2 l)⟩
  have hq : ∀ k, w913216 (G (G N)) v (a k) := fun k => hQ E (G N) γ v (a k) hv' (ha k).2 (ha k).1
  choose p q hpq using hq
  exact ⟨a, p, q, rfl, hpq⟩

end PairComm

theorem w893972 {K : Type} [CommRing K] {γ : Type} {n : ℕ} (v : γ → K) (a : Fin n → K)
    (p q : Fin n → MvPolynomial γ ℤ) (h : ∀ k, aeval v (q k) * a k = aeval v (p k)) (k : Fin n) :
    aeval v (p k * ∏ i ∈ Finset.univ.erase k, q i) = aeval v (∏ i, q i) * a k := by
  rw [map_mul, ← h k, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  ring

theorem w159122 {γ : Type} {n m : ℕ} (p q : Fin n → MvPolynomial γ ℤ) (hp : ∀ k, BddDegA m (p k))
    (hq : ∀ k, BddDegA m (q k)) (k : Fin n) : BddDegA (m + n * m) (p k * ∏ i ∈ Finset.univ.erase k, q i) :=
  w586498 (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simp))) _)
    (w248387 (hp k) (w524220 _ _ fun i _ => hq i))

theorem w294983 {γ : Type} {n m : ℕ} (q : Fin n → MvPolynomial γ ℤ) (hq : ∀ k, BddDegA m (q k)) :
    BddDegA (n * m) (∏ k, q k) := by
  simpa using w524220 Finset.univ q fun k _ => hq k

end w050876

open w050876 in
theorem w686574 : w050876 := by
  intro G G' hL w080602 g X τ γ ι _ _ _ y c w hS
  obtain ⟨hG, hG'⟩ := hL
  obtain ⟨w571516, hR, -, -, hQ, hSp, -, -, -, -, -, pr32⟩ := w080602
  classical
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hcard := hS.card_le
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => w324033 hG h g
  have h0 : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have w251034 : ∀ i, w854558 g y (Sum.elim c X.T i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have w946385 : ∀ N, g ≤ N → E.FamA N (Sum.elim c X.T) := fun N h =>
    ⟨by show Fintype.card τ ≤ N; omega, by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => w968506 h (w251034 i)⟩
  obtain ⟨w741417, -, hLeTransEq_21, w208439, hd, w094539⟩ := pr32 E g (γ ⊕ Fin X.s) ι (Sum.elim c X.T) w (w946385 g le_rfl)
    ⟨by show Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩ fun l => w705369 X c hS.base (w l)
  obtain ⟨d, w760176⟩ : ∃ d, (minpoly (gen (Sum.elim c X.T)) w741417).natDegree = d := ⟨_, rfl⟩
  rw [w760176] at hd
  have hd1Aux : d ≤ G^[1] g := hd
  have w046838 : w854558 (G^[1] g) y w741417 := hLeTransEq_21
  have w238426 : ∀ k ≤ d, w854558 (G^[2] g) y (w741417 ^ k) := fun k hk =>
    w934832 hR E w046838 (hk.trans hd1Aux)
  have w489349 : w741417 ^ d ∈ Submodule.span (gen (Sum.elim c X.T)) (Set.range fun k : Fin d => w741417 ^ (k : ℕ)) :=
    v093863 w208439 w760176.le (pow_mem (IntermediateField.mem_adjoin_simple_self _ w741417) d)
  have h12 : G^[1] g ≤ G^[2] g := it (by norm_num)
  obtain ⟨a, p, q, hsum, hpq⟩ := w909577 hG hSp hQ E (N := G^[2] g) (Sum.elim c X.T)
    (fun k : Fin d => w741417 ^ (k : ℕ)) (w741417 ^ d) (w946385 _ (h0 2))
    ⟨by show Fintype.card τ ≤ _; have := h0 2; omega, by simp only [Fintype.card_fin]; omega,
      fun k => w238426 k k.2.le⟩ (w238426 d le_rfl) w489349
  have hp : ∀ k, BddDegA (G^[4] g) (p k) := fun k => (hpq k).1
  have hq : ∀ k, BddDegA (G^[4] g) (q k) := fun k => (hpq k).2.1
  have hdm : d ≤ G^[4] g := hd1Aux.trans (it (by norm_num))
  have toIntegerAux : G^[4] g + G^[4] g * G^[4] g + G^[4] g * G^[4] g * G^[4] g ≤ G^[5] g :=
    w863971 hG g le_rfl
  have h1 : d * G^[4] g ≤ G^[4] g * G^[4] g := Nat.mul_le_mul_right _ hdm
  obtain ⟨b, hb⟩ : ∃ b : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      ∀ k, b k = p k * (∏ i ∈ Finset.univ.erase k, q i) * (∏ i, q i) ^ (d - 1 - (k : ℕ)) := ⟨_, fun _ => rfl⟩
  have hbbImpl : ∀ k, BddDegA (G^[5] g) (b k) := by
    intro k
    rw [hb k]
    refine w586498 ?_ (w248387 (w159122 p q hp hq k) (w266155 (w294983 q hq) (d - 1 - k)))
    have h2 : (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * G^[4] g * G^[4] g := by
      calc (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * (G^[4] g * G^[4] g) := Nat.mul_le_mul (by omega) h1
        _ = _ := by ring
    omega
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have w703229 : w596923 (G^[5] g) W := hW ▸ w578467 b (hd1Aux.trans (it (by norm_num))) hbbImpl
  have w000035 : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt b
  have w627810 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b)
  have hAevalGtElim : w021680 c X.T (∏ i, q i) ≠ 0 := by
    rw [w276559, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (hpq k).2.2.1
  obtain ⟨ϑ, hValuePos_4⟩ : ∃ ϑ, ϑ = w021680 c X.T (∏ i, q i) * w741417 := ⟨_, rfl⟩
  have hδ : w854558 (G^[6] g) y (w021680 c X.T (∏ i, q i)) := by
    rw [w276559]
    exact w722959 hR E (N := G^[5] g) _ (fun i => w968506 (h0 5) (w251034 i))
      (w586498 (by omega) (w294983 q hq))
  have w140698 : w854558 (G^[7] g) y ϑ := by
    rw [hValuePos_4]
    exact (w571516 E (G^[6] g) _ _ hδ (w968506 (it (by norm_num)) w046838)).2.1
  have hpowA : ∀ k ≤ d, w854558 (G^[8] g) y (ϑ ^ k) := fun k hk =>
    w934832 hR E w140698 (hk.trans (hd1Aux.trans (it (by norm_num))))
  have w504095 : IsIntegral (gen (Sum.elim c X.T)) w741417 := w208439.isIntegral
  have w178721 : IsAlgebraic (gen (Sum.elim c X.T)) ϑ := w705369 X c hS.base ϑ
  have w596670 := w178721.isIntegral
  have w191601 : w103590 c X.T (∏ i, q i) ≠ 0 := fun h => hAevalGtElim (by rw [← w579349, h, map_zero])
  have hadj : IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} =
      IntermediateField.adjoin (gen (Sum.elim c X.T)) {w741417} := by
    rw [hValuePos_4, ← w579349]
    exact w294484 _ w191601 w741417
  have hdegAux : (minpoly (gen (Sum.elim c X.T)) ϑ).natDegree = d := by
    rw [← w760176, ← IntermediateField.adjoin.finrank w596670, ← IntermediateField.adjoin.finrank w504095, hadj]
  have htop : ∀ x : X.K, x ∈ IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} := by
    intro x
    rw [hadj]
    have hle : gen (Sum.elim c w) ≤
        (IntermediateField.adjoin (gen (Sum.elim c X.T)) {w741417}).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | l, rfl⟩
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.algebraMap_mem _
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨.inl j, rfl⟩⟩ : gen (Sum.elim c X.T)))
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (w094539 l)
    have hx : x ∈ gen (Sum.elim c w) := by
      rw [hS.top]
      exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars ℚ).1 (hle hx)
  have hPolyGtMap : w930919 c X.T ϑ W = 0 := by
    have htermA : ∀ k : Fin d, w021680 c X.T (b k) * ϑ ^ (k : ℕ) =
        w021680 c X.T (∏ i, q i) ^ d * (a k * w741417 ^ (k : ℕ)) := by
      intro k
      have hk := k.2
      have hnum : w021680 c X.T (p k * ∏ i ∈ Finset.univ.erase k, q i) = w021680 c X.T (∏ i, q i) * a k := by
        rw [w276559, w276559]
        exact w893972 _ a p q (fun k => (hpq k).2.2.2) k
      rw [hb k, map_mul (w021680 c X.T) (p k * ∏ i ∈ Finset.univ.erase k, q i), hnum, map_pow, hValuePos_4, mul_pow]
      calc _ = w021680 c X.T (∏ i, q i) ^ (1 + (d - 1 - (k : ℕ)) + k) * (a k * w741417 ^ (k : ℕ)) := by ring
        _ = _ := by rw [show 1 + (d - 1 - (k : ℕ)) + k = d by omega]
    rw [hW]
    simp only [w930919, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [Finset.sum_congr rfl fun k _ => htermA k, ← Finset.mul_sum, ← hsum, hValuePos_4, mul_pow, sub_self]
  have w235466 : (W.map (w103590 c X.T)).natDegree = d := by
    rw [w627810.natDegree_map, Polynomial.natDegree_eq_of_degree_eq_some w000035]
  have w399536 : W.map (w103590 c X.T) = minpoly (gen (Sum.elim c X.T)) ϑ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic w596670) (w627810.map _)
      (minpoly.dvd _ _ (by rw [← w836320]; exact hPolyGtMap)) (by rw [w235466, hdegAux])
  have h5 : G^[5] g ≤ G' g := (it (by norm_num)).trans (hG' g)
  refine ⟨ϑ, W, w968506 ((it (by norm_num)).trans (hG' g)) w140698,
    ⟨w703229.1.trans h5, fun k => w586498 h5 (w703229.2 k)⟩, w627810, hPolyGtMap, ?_, ?_, ?_⟩
  · rw [w836320, ← Polynomial.derivative_map, w399536]
    exact (minpoly.irreducible w596670).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  · intro a' ha' ha0 k
    by_contra hNeA
    have hmapAux : a'.map (w103590 c X.T) ≠ 0 := fun h => hNeA (by
      rw [← w579349, ← Polynomial.coeff_map, h, Polynomial.coeff_zero, map_zero])
    have hle := minpoly.degree_le_of_ne_zero _ ϑ hmapAux (by rw [← w836320]; exact ha0)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero w596670), hdegAux] at hle
    exact lt_irrefl _ ((hle.trans Polynomial.degree_map_le).trans_lt (ha'.trans_eq w000035))
  · intro g' hg' x hx
    have it' : ∀ {i j : ℕ}, i ≤ j → G^[i] g' ≤ G^[j] g' := fun h => w324033 hG h g'
    have h0Aux : ∀ i, g' ≤ G^[i] g' := fun i => it' (Nat.zero_le i)
    have hgg : ∀ i, G^[i] g ≤ G^[i] g' := fun i => v312080 hG i hg'
    have w794527 : d ≤ G^[8] g' := hd1Aux.trans ((it (by norm_num)).trans (hgg 8))
    obtain ⟨a₂, p₂, q₂, w211822, w306323⟩ := w909577 hG hSp hQ E (N := G^[8] g') (Sum.elim c X.T)
      (fun k : Fin d => ϑ ^ (k : ℕ)) x (w946385 _ (hg'.trans (h0Aux 8)))
      ⟨by show Fintype.card τ ≤ _; have := h0Aux 8; omega, by simp only [Fintype.card_fin]; omega,
        fun k => w968506 (hgg 8) (hpowA k k.2.le)⟩ (w968506 (h0Aux 8) hx)
      (v093863 w178721 hdegAux.le (htop x))
    have hp₂ : ∀ k, BddDegA (G^[10] g') (p₂ k) := fun k => (w306323 k).1
    have hq₂ : ∀ k, BddDegA (G^[10] g') (q₂ k) := fun k => (w306323 k).2.1
    have w149503 : d ≤ G^[10] g' := w794527.trans (it' (by norm_num))
    have w331110 : G^[10] g' + G^[10] g' * G^[10] g' + G^[10] g' * G^[10] g' * G^[10] g' ≤ G^[11] g' :=
      w863971 hG g' le_rfl
    have h1Impl : d * G^[10] g' ≤ G^[10] g' * G^[10] g' := Nat.mul_le_mul_right _ w149503
    have h11Aux : G^[11] g' ≤ G' g' := (it' (by norm_num)).trans (hG' g')
    refine ⟨∏ k, q₂ k, ∑ k : Fin d, Polynomial.C (p₂ k * ∏ i ∈ Finset.univ.erase k, q₂ i) * Polynomial.X ^ (k : ℕ),
      w586498 (by omega) (w294983 q₂ hq₂),
      w365870 _ (by omega) fun k => w586498 (by omega) (w159122 p₂ q₂ hp₂ hq₂ k), ?_, ?_⟩
    · rw [w276559, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun k _ => (w306323 k).2.2.1
    · rw [w211822, Finset.mul_sum]
      simp only [w930919, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [w276559, w276559, w893972 _ a₂ p₂ q₂ (fun k => (w306323 k).2.2.2) k]
      ring

end Arithmetic.V.w618655.Field
end
end

/- P.M09560 -/
section

end

/- P.M03307 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.submoduleMatrix.Core

theorem w363927 (hE : w126998) (hD : w347211) (hR : w790259) (hW : w186466)
    (hC : w706934) (hT : w180145) (hP : w518688) (h1 : w721636)
    (hRD : w768826) (hRT : w478137) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), w111525 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum hEq34
  exact ⟨posBd p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => hRD hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum hEq34 b A hb hA hV⟩

theorem w818269
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), w111525 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w332132 p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w425830 p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w455595 p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), v462320 p K n) : v483322 :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩

theorem w303338 (hRE : w024467) (num5 : w017432) (hSLImpl : w197960)
    (hSC : w841411) (w203611 : w493294) (w775492 : Arithmetic.submoduleMatrix.w249689.v176865) (hT : v483322)
    (s n k a κ : ℕ) (hn : 0 < n) (hκ : PrimeCharPCond_46 (s * (n - 1)) ((a + w110723 s n) * k) κ)
    (p : ℕ) [Fact p.Prime] (hp : κ < p) (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type)
    [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α) (P : MatCoeffCarrier K n (α ⊕ β))
    (hs : Fintype.card σ ≤ s) (he : Function.Injective e) (hden : den.totalDegree ≤ k)
    (hnum : ∀ l, (num l).totalDegree ≤ k) (hEq34 : w445050 p K n (β := β) den ≠ 0)
    (hIn : v734020 p K n den num e u k P) :
    ∃ 𝒳, w808508 p K n den num e u a ((2 * k + n * k + 1) * w110723 s n) κ (w553117 n k (w110723 s n) a + w771857 n k (w110723 s n) a)
      (w450973 n k (w110723 s n) a + w692957 n k (w110723 s n) a + w500834 n k (w110723 s n) a + k * (w553117 n k (w110723 s n) a + w771857 n k (w110723 s n) a) + κ) P 𝒳 := by
  have hθ : 0 < w110723 s n := Nat.succ_pos _
  obtain ⟨T, hPowEqPoly, cofNorm, w416322, w421401⟩ := (hT p K n).1 α β den num k (w110723 s n) hn hθ hden hnum hEq34
  have hspec : w580950 p K n den num T k (w110723 s n) := ⟨hPowEqPoly, cofNorm, w416322, w421401⟩
  obtain ⟨hdegAux, hUnfoldE⟩ := num5 p K n α β den num T k (w110723 s n) a P hspec hIn.deg
  obtain ⟨Q, γ, A, j, hj, hAevalGtElim, hQ, hγ, hA, hV⟩ := hIn.top
  refine ⟨w313231 p K n T (w110723 s n) a P, ⟨hdegAux _ (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)), fun τ t₀ γ' h0 hτ hγ' hP => hUnfoldE τ t₀ γ' h0 hτ hγ' hP, ?_, ?_⟩⟩
  · intro f X hX
    obtain ⟨R, hR, w741127⟩ := hIn.loc f
    exact hSLImpl n k (w110723 s n) a p K α β den num T P R (u f) hRE hT w775492 hn hθ hden hnum hEq34 hspec hIn.deg hR w741127 _ _
      (Nat.le_add_right _ _) ((Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans
        (Nat.le_add_right _ _)) X hX
  · exact w203611 s n k (w110723 s n) a κ hκ p hp K α β den num σ e _ _ _ _ Q γ hn hs le_rfl he (hT p K n).2.2.2.1 hAevalGtElim hQ hγ
      le_rfl fun I hI => hSC n k (w110723 s n) a p K α β den num σ e T P Q γ A j hRE hT w775492 hn hθ he hden hnum hEq34 hspec
        hIn.deg hj hQ hγ hA hV _ _ _ (Nat.le_add_left _ _)
        (Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _) I hI

theorem w631765 (hRE : w024467) (num5 : w017432) (hSLImpl : w197960)
    (hSC : w841411) (w203611 : w493294) (w775492 : Arithmetic.submoduleMatrix.w249689.v176865) : w701079 := by
  intro hT s n k hn
  refine ⟨(2 * k + n * k + 1) * w110723 s n, fun a => ?_⟩
  obtain ⟨κ, hκ⟩ := mvPolyNeIsHomog_2 (s * (n - 1)) ((a + w110723 s n) * k)
  exact ⟨κ, _, _, fun p _ hp K _ _ _ α β σ φ _ _ _ _ den num e u P hs he hden hnum hEq34 hIn =>
    w303338 hRE num5 hSLImpl hSC w203611 w775492 hT s n k a κ hn hκ p hp K α β σ φ den num e u P hs he hden hnum hEq34 hIn⟩

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M71617 -/
section

end
