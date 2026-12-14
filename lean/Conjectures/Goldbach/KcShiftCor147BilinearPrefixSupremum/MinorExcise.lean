import Mathlib
import Conjectures.Goldbach.KcShiftCor147BilinearPrefixSupremum.Defs
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Minor.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Lem32
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Lem36
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise

/-!
# Uniform-in-N excision for `Prop34XStmt` (`ExciseXStmt`)

Proves `KcShift148.Minor.exciseX : KcShift148.Minor.ExciseXStmt`:
`‖QYX - QmajYX - SminPrimRoughX‖ ≤ C' * VmassX^2 * (M₁ * M₂) * Y * (log x)^(-E)`
with both `C'` and `x₀` completely independent of `N`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftCor147

open KcShift148 KcShift148.Minor

open KcShiftTII KcShiftTII.C2Red KcShiftTII.HA
open Classical

/-! ## Section 1: Sum helpers and expansion of `QYX` -/

private lemma sum3_mul_sum3X {R : Type*} [Semiring R] (A B C : Finset ℕ) (f g : ℕ → ℕ → ℕ → R) :
    (∑ a ∈ A, ∑ m ∈ B, ∑ n ∈ C, f a m n) * (∑ b ∈ A, ∑ r ∈ B, ∑ s ∈ C, g b r s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a m n * g b r s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]

private lemma sum_comm7X {R : Type*} [AddCommMonoid R] (Q A B C : Finset ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ q ∈ Q, ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f q a b m r n s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, ∑ q ∈ Q, f q a b m r n s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]

private lemma sum6_subX {R : Type*} [AddCommGroup R] (A B C : Finset ℕ)
    (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → R) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s) -
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, g a b m r n s) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C,
        (f a b m r n s - g a b m r n s) := by
  simp only [Finset.sum_sub_distrib]

private lemma norm_sum6_leX (A B C : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ‖∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, f a b m r n s‖ ≤
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ B, ∑ r ∈ B, ∑ n ∈ C, ∑ s ∈ C, ‖f a b m r n s‖ := by
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
  exact norm_sum_le _ _

/-- Expansion of `QYX` as a 6-fold sum over `(a, b, m, r, n, s)`. -/
private lemma QYX_expand {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η : ℝ → ℝ} {h : ℕ → ℂ}
    {I₁ I₂ : Finset ℕ} {α β : ℕ → ℂ} {Y : ℕ} (hY : 1 ≤ Y) :
    ((QYX x N k lam η h I₁ I₂ α β Y : ℝ) : ℂ) =
      ∑ a ∈ AYX x N k lam Y, ∑ b ∈ AYX x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if (∃ q ∈ Finset.Icc 1 (4 * (I₁.sup id) * (I₂.sup id) + N.natAbs),
            ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ) ∧
            ((r * s : ℕ) : ℤ) - N = (b : ℤ) * (q : ℤ))
        then ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
          α m * star (α r) * β n * star (β s)
        else 0 := by
  set A := AYX x N k lam Y
  set Qs := Finset.Icc 1 (4 * (I₁.sup id) * (I₂.sup id) + N.natAbs)
  let F : ℕ → ℕ → ℕ → ℕ → Prop := fun a m n q => ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ)
  let w : ℕ → ℕ → ℕ → ℂ := fun a m n => ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n
  let S : ℕ → ℂ := fun q => ∑ a ∈ A, ∑ m ∈ I₁, ∑ n ∈ I₂, if F a m n q then w a m n else 0
  have hQeq : QYX x N k lam η h I₁ I₂ α β Y = ∑ q ∈ Qs, ‖S q‖ ^ 2 := by
    unfold QYX
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [S, F, w, Nat.cast_mul]; rfl
  have hterm_q : ∀ q, ((‖S q‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if F a m n q then w a m n else 0) * star (if F b r s q then w b r s else 0) := by
    intro q
    have hsq : ((‖S q‖ ^ 2 : ℝ) : ℂ) = S q * star (S q) := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
    rw [hsq]
    have hstar : star (S q) =
        ∑ b ∈ A, ∑ r ∈ I₁, ∑ s ∈ I₂, star (if F b r s q then w b r s else 0) := by
      simp only [S, star_sum]
    rw [hstar]
    exact sum3_mul_sum3X A I₁ I₂ (fun a m n => if F a m n q then w a m n else 0)
      (fun b r s => star (if F b r s q then w b r s else 0))
  rw [hQeq, Complex.ofReal_sum]
  rw [Finset.sum_congr rfl fun q _ => hterm_q q]
  rw [sum_comm7X Qs A I₁ I₂]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
  have ha1 : 1 ≤ a := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    omega
  have hprod : ∀ q, (if F a m n q then w a m n else 0) * star (if F b r s q then w b r s else 0) =
      if F a m n q ∧ F b r s q then w a m n * star (w b r s) else 0 := by
    intro q; by_cases h1 : F a m n q <;> by_cases h2 : F b r s q <;> simp [h1, h2]
  simp_rw [hprod]
  rw [← Finset.sum_filter]
  have hw : w a m n * star (w b r s) =
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
        α m * star (α r) * β n * star (β s) := by
    simp only [w, star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hw]
  by_cases hex : ∃ q ∈ Qs, F a m n q ∧ F b r s q
  · rw [ite_eq_left hex]
    obtain ⟨q₀, hq₀, hF⟩ := hex
    have hone : Qs.filter (fun q => F a m n q ∧ F b r s q) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1, _⟩
        by_contra hne
        have e : (a : ℤ) * (q : ℤ) = (a : ℤ) * (q₀ : ℤ) := by
          have := hF.1; simp only [F] at h1 this; rw [← h1, ← this]
        have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        have : (q : ℤ) = (q₀ : ℤ) := mul_left_cancel₀ ha0 e
        exact hne (by exact_mod_cast this)
      · rintro rfl; exact ⟨hq₀, hF⟩
    rw [hone, Finset.sum_singleton]
  · rw [ite_eq_right hex]
    apply Finset.sum_eq_zero
    intro q hq
    exact absurd ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩ hex

/-! ## Section 2: `AYX` properties and uniform-in-`N` pair bounds -/

private lemma AYX_facts {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {Y a : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    (ha : a ∈ AYX x N k lam Y) :
    (Y ≤ a ∧ a ≤ 4 * Y) ∧ Squarefree a ∧ a.primeFactors.card = k ∧ Nat.Coprime a N.natAbs ∧
      (∀ p, p.Prime → p ∣ a →
        Real.exp (lam 1) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Real.log x ^ θ₂) ∧
          ¬ (p ∣ N.natAbs)) ∧
      (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) := by
  unfold AYX at ha
  obtain ⟨haI, hA⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha1, hale, hcop, hpf⟩ := inAX_bounds hF hB hL hA
  have hsum_le : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * Real.log x ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i
        ≤ ∑ _i ∈ Finset.Icc 1 k, Real.log x ^ θ₂ := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          exact (lam_mono hF hB hL i k hi.1 hi.2 le_rfl).trans hF.2.1
      _ = ((Finset.Icc 1 k).card : ℝ) * Real.log x ^ θ₂ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (k : ℝ) * Real.log x ^ θ₂ := by rw [Nat.card_Icc]; simp
  refine ⟨Finset.mem_Icc.mp haI, hA.1, hA.2.1, hcop, ?_, ?_⟩
  · intro p hp hpa
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, hA.1.ne_zero⟩
    obtain ⟨hlo, hhi, hnd⟩ := hpf p hmem
    exact ⟨hlo, hhi.trans (Real.exp_le_exp.mpr (by linarith [hF.2.1])), hnd⟩
  · exact hale.trans (Real.exp_le_exp.mpr (by linarith))

private lemma data_setupX {δ x θ₂ C ζ ζβ B₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α β : ℕ → ℂ} (hδ0 : 0 < δ) (hB : 10 ≤ B₀) (hxpos : 0 < x)
    (hL20 : Real.exp 20 ≤ Real.log x) (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIDataXd δ x N k lam B₀ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β) :
    1 < Real.log x ∧ 3 ≤ 4 * M₁ * M₂ ∧
    (∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂) ∧
    Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ 2 * Real.log x ∧
    (∀ Y a', a' ∈ AYX x N k lam Y → (a' : ℝ) ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) ^ (1 / 8 : ℝ)) ∧
    (∀ Y a' p, a' ∈ AYX x N k lam Y → p.Prime → p ∣ a' →
      Real.log x ^ B₀ < (p : ℝ) ∧ ¬ (p ∣ N.natAbs)) ∧
    (∀ m, ‖α m‖ ≤ Real.log x ^ C) ∧ (∀ n, ‖β n‖ ≤ Real.log x ^ C) ∧
    (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧ (N.natAbs : ℝ) ≤ x := by
  obtain ⟨hF, hR, hCo⟩ := hD
  obtain ⟨hM₁, hM₂, hX1, hX2, hNle, haM, hbM, hcM, hdM⟩ := hR
  have he20 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hL1 : 1 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hxpos] at this; linarith
  have hx4 : 4 ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hxpos] at this; linarith
  have hM₁1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ M₁ := le_trans (Real.one_le_rpow hx1 hδ0.le) hM₁
    exact_mod_cast this
  have hM₂1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ M₂ := le_trans (Real.one_le_rpow hx1 (by norm_num)) hM₂
    exact_mod_cast this
  have hB0 : 0 < B₀ := by linarith
  have hT3 : 3 ≤ 4 * M₁ * M₂ := by nlinarith
  have hTR : ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by push_cast; ring
  have hNx : (N.natAbs : ℝ) ≤ x := by
    have : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    linarith
  refine ⟨hL1, hT3, ?_, ?_, ?_, ?_, hCo.1, hCo.2.1, hX2, hM₁1, hM₂1, hNx⟩
  · intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * M₁ * M₂ := by ring
  · have hT0 : (0 : ℝ) < ((4 * M₁ * M₂ : ℕ) : ℝ) := by
      have : (0 : ℝ) < 3 := by norm_num
      exact lt_of_lt_of_le this (by exact_mod_cast hT3)
    have hle : ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ x ^ 2 := by
      rw [hTR]; nlinarith
    calc Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log hT0 hle
      _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
  · intro Y a' ha'
    have h1 := (AYX_facts hF hB0 hL1 ha').2.2.2.2.2
    have h2 : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x * (3 / 32) := by nlinarith
    have h3 : Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) ≤ x ^ (3 / 32 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr h2
    have h4 : x ^ (3 / 32 : ℝ) = (x ^ (3 / 4 : ℝ)) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_mul hxpos.le]; norm_num
    have h5 : (x ^ (3 / 4 : ℝ)) ^ (1 / 8 : ℝ) ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [hTR]
      have : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
      linarith
    linarith
  · intro Y a' p ha' hp hpa
    have h1 := (AYX_facts hF hB0 hL1 ha').2.2.2.2.1 p hp hpa
    have hLpos : 0 < Real.log x := by linarith
    have h2 : Real.log x ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      exact Real.exp_le_exp.mpr (by linarith [hF.1])
    exact ⟨lt_of_le_of_lt h2 h1.1, h1.2.2⟩

private lemma fixed_pair_coreX {C₃₁ : ℝ} (hC : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x θ₂ C ζ ζβ B₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α β : ℕ → ℂ} (hB : 10 ≤ B₀) (hxpos : 0 < x)
    (hL20 : Real.exp 20 ≤ Real.log x) (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    {δ : ℝ} (hδ0 : 0 < δ) (hD : TIIDataXd δ x N k lam B₀ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β)
    {Y : ℕ} (hY : 1 ≤ Y) {a' b' : ℕ} (ha' : a' ∈ AYX x N k lam Y) (hb' : b' ∈ AYX x N k lam Y)
    (t : ℤ) :
    (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
        then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤
      32 * C₃₁ * (8 : ℝ) ^ k * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) *
        Real.log x ^ (4 * C + 3) := by
  obtain ⟨hL1, hT3, hmn, hlogT, hAT, _, hα, hβ, _, _, _, _⟩ :=
    data_setupX hδ0 hB hxpos hL20 hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set T := 4 * M₁ * M₂ with hT
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have e : ∀ m r n s : ℕ, ((b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N) =
      ((b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) = t * N) := by
    intro m r n s; push_cast; ring_nf
  simp only [e]
  have h4 := HA.sum4_le (fun u l => (b' : ℤ) * (u : ℤ) - (a' : ℤ) * (l : ℤ) = t * N)
    (Finset.Ioc a b) (Finset.Ioc c₂ d₂) T hmn (fun m => ‖α m‖) (fun n => ‖β n‖) (L ^ C)
    (fun m => ⟨norm_nonneg _, hα m⟩) (fun n => ⟨norm_nonneg _, hβ n⟩)
  refine le_trans h4 ?_
  obtain ⟨⟨haY, _⟩, hasq, hacard, _, _, _⟩ := AYX_facts hF hB0 hL1 ha'
  obtain ⟨⟨hbY, _⟩, hbsq, hbcard, _, _, _⟩ := AYX_facts hF hB0 hL1 hb'
  have hp := HA.pair_tau_bound hC h31 T hT3 a' b' k hasq hacard hbsq hbcard
    (hAT Y a' ha') (hAT Y b' hb') t N
  rw [HA.pow_C_four hLpos]
  have hLC : 0 ≤ L ^ (4 * C) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left hp hLC) ?_
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have haYR : (Y : ℝ) ≤ a' := by exact_mod_cast haY
  have hbYR : (Y : ℝ) ≤ b' := by exact_mod_cast hbY
  have hinv : (1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2 ≤ 1 / (Y : ℝ) := by
    have h1 : 1 / (a' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) haYR
    have h2 : 1 / (b' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) hbYR
    linarith
  have hlogT0 : 0 ≤ Real.log (T : ℝ) := by
    apply Real.log_nonneg; exact_mod_cast (show 1 ≤ T by omega)
  have hlog3 : Real.log (T : ℝ) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogT0 hlogT 3
  have hTR : (T : ℝ) = 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by rw [hT]; push_cast; ring
  have hg0 : (0 : ℝ) ≤ (Nat.gcd a' b' : ℝ) := Nat.cast_nonneg _
  have hL43 : L ^ (4 * C + 3) = L ^ (4 * C) * L ^ 3 := by
    rw [Real.rpow_add hLpos]; norm_num
  rw [hL43]
  have hX0 : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
  calc L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 * (Nat.gcd a' b' : ℝ) *
        ((1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2))
      ≤ L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * (2 * L) ^ 3 * (Nat.gcd a' b' : ℝ) *
        (1 / (Y : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hLC
        apply mul_le_mul _ hinv (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hg0
        exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ = 32 * C₃₁ * 8 ^ k * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) *
        (L ^ (4 * C) * L ^ 3) := by
        rw [hTR]; ring

private lemma noncop_Qmaj_pair_leX {x A₀ C₃₅ C : ℝ} {N : ℤ} {ψ : ℝ → ℝ}
    {Y M₁ M₂ a' b' : ℕ} {I₁ I₂ : Finset ℕ} {α β : ℕ → ℂ}
    (hψ : IsCutoff ψ) (hN : N ≠ 0) (hY : 1 ≤ Y) (hL : 1 ≤ Real.log x) (hA₀ : 0 < A₀)
    (hC35 : 0 < C₃₅) (ha'1 : 1 ≤ a') (ha'4 : a' ≤ 4 * Y)
    (h35 : ∀ t : ℤ,
      ((∃ u l : ℤ, (b' : ℤ) * u - (a' : ℤ) * l = t * N) → ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t) ∧
      (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
          then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤
        C₃₅ * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * Real.log x ^ (4 * C + 3)) :
    (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
          ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
      224 * C₃₅ * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * Real.log x ^ (4 * C + 3 + 3 * A₀) := by
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  set d := Nat.gcd a' b' with hddef
  have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left b' (by omega)
  have hd4 : d ≤ 4 * Y := le_trans (Nat.gcd_le_left b' (by omega)) ha'4
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  set H₀ : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ) with hH₀def
  have hH₀0 : 0 ≤ H₀ := by positivity
  set Tset := (Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ)).filter
    (fun t : ℤ => (d : ℤ) ∣ t) with hTset
  set w : ℕ → ℕ → ℕ → ℕ → ℝ := fun m r n s => ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ with hwdef
  have hw0 : ∀ m r n s, 0 ≤ w m r n s := fun _ _ _ _ => by positivity
  have hpt : ∀ m r n s,
      w m r n s * ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤
        H₀ * ∑ t ∈ Tset,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 := by
    intro m r n s
    set t' : ℤ := (b' : ℤ) * m * n - (a' : ℤ) * r * s
    have hH := HA.norm_Hmaj_le hψ hN hY hL hA₀ t' a' b'
    have hR0 : 0 ≤ H₀ * ∑ t ∈ Tset, if t' = t * N then w m r n s else 0 :=
      mul_nonneg hH₀0 (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hw0])
    split_ifs at hH with hcond
    · obtain ⟨hNt, hsmall⟩ := hcond
      set t := t' / N
      have htN : t' = t * N := (Int.ediv_mul_cancel hNt).symm
      have htI : t ∈ Finset.Ioo (-((5 * Y : ℕ) : ℤ)) ((5 * Y : ℕ) : ℤ) := by
        rw [abs_lt] at hsmall
        refine Finset.mem_Ioo.mpr ⟨?_, ?_⟩
        · have : (-((5 * Y : ℕ) : ℤ) : ℝ) < ((t : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : ((t : ℤ) : ℝ) < (((5 * Y : ℕ) : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
      have hdt : (d : ℤ) ∣ t := by
        apply (h35 t).1
        refine ⟨(m * n : ℕ), (r * s : ℕ), ?_⟩
        push_cast
        linarith [htN]
      have htmem : t ∈ Tset := Finset.mem_filter.mpr ⟨htI, hdt⟩
      have hsingle := Finset.single_le_sum
        (f := fun t₀ : ℤ => if t' = t₀ * N then w m r n s else 0)
        (fun _ _ => by split_ifs <;> simp [hw0]) htmem
      rw [ite_eq_left htN] at hsingle
      calc w m r n s * ‖Hmaj x N ψ A₀ Y t' a' b'‖
          ≤ w m r n s * H₀ := mul_le_mul_of_nonneg_left hH (hw0 m r n s)
        _ = H₀ * w m r n s := mul_comm _ _
        _ ≤ H₀ * ∑ t₀ ∈ Tset, if t' = t₀ * N then w m r n s else 0 :=
            mul_le_mul_of_nonneg_left hsingle hH₀0
    · have : w m r n s * ‖Hmaj x N ψ A₀ Y t' a' b'‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hw0 m r n s) hH
      exact le_trans this hR0
  have h1 : (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      w m r n s * ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
      H₀ * ∑ t ∈ Tset, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 := by
    calc _ ≤ ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            H₀ * ∑ t ∈ Tset,
              if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
            Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hpt m r n s
      _ = H₀ * ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, ∑ t ∈ Tset,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0 := by
          simp only [← Finset.mul_sum]
      _ = _ := by
          congr 1
          exact HA.sum4_comm I₁ I₂ Tset
            (fun m r n s t => if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0)
  set Kp : ℝ := C₃₅ * (d : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3) with hKpdef
  have hKp0 : 0 ≤ Kp := by positivity
  have h2 : (∑ t ∈ Tset, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N then w m r n s else 0) ≤
      (Tset.card : ℝ) * Kp := by
    calc _ ≤ ∑ _t ∈ Tset, Kp := Finset.sum_le_sum fun t _ => (h35 t).2
      _ = (Tset.card : ℝ) * Kp := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Tset.card : ℝ) ≤ 14 * (Y : ℝ) / (d : ℝ) := HA.card_mult_Ioo Y d hd1 hd4
  have hLadd : L ^ (4 * C + 3 + 3 * A₀) = L ^ (4 * C + 3) * L ^ (3 * A₀) :=
    Real.rpow_add hLpos (4 * C + 3) (3 * A₀)
  calc (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        w m r n s * ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖)
      ≤ H₀ * ((Tset.card : ℝ) * Kp) := le_trans h1 (mul_le_mul_of_nonneg_left h2 hH₀0)
    _ ≤ H₀ * ((14 * (Y : ℝ) / (d : ℝ)) * Kp) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hKp0) hH₀0
    _ = 224 * C₃₅ * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * (L ^ (4 * C + 3) * L ^ (3 * A₀)) := by
        rw [hH₀def, hKpdef]
        field_simp [hYpos.ne', hdR.ne']
        ring
    _ = 224 * C₃₅ * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀) := by
        rw [hLadd]

/-! ## Section 3: Algebraic coprimality (`lem36X_parts`) and vanishing of `Hmin` -/

private lemma lem36X_parts {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {θ₂ B₀ ζ : ℝ}
    {Y a' b' m r n s : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL1 : 1 < Real.log x)
    (hθζ' : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    (ha' : a' ∈ AYX x N k lam Y) (hb' : b' ∈ AYX x N k lam Y) (hcop : Nat.Coprime a' b')
    (hm : m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))
    (hr : r = 1 ∨ Real.exp (Real.log x ^ ζ) < (r.minFac : ℝ)) :
    ((b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N →
      Nat.gcd b' s = 1 ∧ Nat.gcd a' n = 1) ∧
    (b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n) := by
  have ha'_pf := (AYX_facts hF hB hL1 ha').2.2.2.2.1
  have hb'_pf := (AYX_facts hF hB hL1 hb').2.2.2.2.1
  constructor
  · intro he
    have key : ∀ p, p.Prime → (p ∣ a' ∨ p ∣ b') →
        (p : ℤ) ∣ (b' : ℤ) * m * n - (a' : ℤ) * r * s → False := by
      intro p hp hpab hpd
      rw [he] at hpd
      have hboth : p ∣ a' ∧ p ∣ b' := by
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpd with h | h
        · rcases hpab with ha | hb
          · refine ⟨ha, ?_⟩
            have : (p : ℤ) ∣ (b' : ℤ) := by
              have := dvd_add h (Int.natCast_dvd_natCast.mpr ha); simpa using this
            exact Int.natCast_dvd_natCast.mp this
          · refine ⟨?_, hb⟩
            have : (p : ℤ) ∣ (a' : ℤ) := by
              have := dvd_sub (Int.natCast_dvd_natCast.mpr hb) h; simpa using this
            exact Int.natCast_dvd_natCast.mp this
        · exfalso
          have h1 : p ∣ N.natAbs := Int.natCast_dvd.mp h
          rcases hpab with ha | hb
          · exact (ha'_pf p hp ha).2.2 h1
          · exact (hb'_pf p hp hb).2.2 h1
      have h1 := Nat.dvd_gcd hboth.1 hboth.2
      rw [hcop.gcd_eq_one] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    refine ⟨Nat.coprime_of_dvd fun p hp hpb hps => key p hp (Or.inr hpb) ?_,
      Nat.coprime_of_dvd fun p hp hpa hpn => key p hp (Or.inl hpa) ?_⟩
    · refine dvd_sub ?_ ?_
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpb) _) _
      · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hps) _
    · refine dvd_sub ?_ ?_
      · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpn) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpa) _) _
  · intro he
    have hsmall : ∀ c ∈ ({a', b'} : Finset ℕ), ∀ p, p.Prime → p ∣ c →
        (p : ℝ) < Real.exp (Real.log x ^ ζ) := by
      intro c hc p hp hpc
      have hcY : c ∈ AYX x N k lam Y := by
        rcases Finset.mem_insert.mp hc with h | h
        · rw [h]; exact ha'
        · rw [Finset.mem_singleton.mp h]; exact hb'
      have := (AYX_facts hF hB hL1 hcY).2.2.2.2.1 p hp hpc
      exact lt_of_le_of_lt this.2.1 (Real.exp_lt_exp.mpr hθζ')
    have hrough : ∀ c ∈ ({a', b'} : Finset ℕ), ∀ q, (q = 1 ∨ Real.exp (Real.log x ^ ζ) <
        (q.minFac : ℝ)) → Nat.Coprime c q := by
      intro c hc q hq
      apply Nat.coprime_of_dvd
      intro p hp hpc hpq
      rcases hq with h1 | h1
      · rw [h1] at hpq; exact hp.one_lt.ne' (Nat.dvd_one.mp hpq)
      · have hle : q.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpq
        have : (q.minFac : ℝ) ≤ p := by exact_mod_cast hle
        have := hsmall c hc p hp hpc
        linarith
    have hb'r : Nat.Coprime b' r := hrough b' (by simp) r hr
    have ha'm : Nat.Coprime a' m := hrough a' (by simp) m hm
    constructor
    · have h1 : b' ∣ a' * (r * s) := ⟨m * n, by rw [← mul_assoc, ← he]; ring⟩
      have h2 : b' ∣ r * s := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h1
      exact Nat.Coprime.dvd_of_dvd_mul_left hb'r h2
    · have h1 : a' ∣ b' * (m * n) := ⟨r * s, by rw [← mul_assoc, he]; ring⟩
      have h2 : a' ∣ m * n := Nat.Coprime.dvd_of_dvd_mul_left hcop h1
      exact Nat.Coprime.dvd_of_dvd_mul_left ha'm h2

private lemma Hmin_eq_zero_of_dvd_t'X {x : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ} {Y : ℕ}
    {t' : ℤ} {a' b' p : ℕ}
    (hN : N ≠ 0) (hY : 1 ≤ Y) (hψ : IsCutoff ψ)
    (ht'0 : t' ≠ 0) (hp : p.Prime) (hpt' : (p : ℤ) ∣ t')
    (hpN : ¬ (p ∣ N.natAbs)) (hp5Y : 5 * (Y : ℝ) < (p : ℝ)) :
    Hmin x N ψ A₀ Y t' a' b' = 0 := by
  unfold Hmin
  by_cases hNt : N ∣ t'
  · rw [ite_eq_left hNt]
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    set t := t' / N
    have htN : t' = t * N := (Int.ediv_mul_cancel hNt).symm
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, zero_mul] at htN; exact ht'0 htN
    have hpNotN : ¬ ((p : ℤ) ∣ N) := fun hd => hpN (Int.natCast_dvd.mp hd)
    have hpt : (p : ℤ) ∣ t := by
      rw [htN] at hpt'
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpt' with h | h
      · exact h
      · exact absurd h hpNotN
    have hp_le_t : (p : ℝ) ≤ |(t : ℝ)| := by
      have h1 : p ∣ t.natAbs := Int.natCast_dvd.mp hpt
      have h2 : p ≤ t.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) h1
      have h3 : (p : ℝ) ≤ (t.natAbs : ℝ) := by exact_mod_cast h2
      have h4 : (t.natAbs : ℝ) = |(t : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith
    have harg : (t' : ℝ) / ((N : ℝ) * (Y : ℝ)) = (t : ℝ) / (Y : ℝ) := by
      rw [htN]; push_cast; field_simp [hNR, hYpos.ne']
    have hψ0 : ψ ((t' : ℝ) / ((N : ℝ) * (Y : ℝ))) = 0 := by
      rw [harg]
      apply hψ.2.2.1
      rw [abs_div, abs_of_pos hYpos, le_div_iff₀ hYpos]
      linarith
    rw [hψ0]
    simp
  · rw [ite_eq_right hNt]

private lemma Hmin_eq_zero_of_noncop_ms_rnX {x ζ : ℝ} {N : ℤ} {ψ : ℝ → ℝ} {A₀ : ℝ}
    {Y a' b' m r n s : ℕ}
    (hN : N ≠ 0) (hY : 1 ≤ Y) (hψ : IsCutoff ψ) (hb1 : 1 < b')
    (hm_rough : m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))
    (hr_rough : r = 1 ∨ Real.exp (Real.log x ^ ζ) < (r.minFac : ℝ))
    (hmN : Nat.Coprime m N.natAbs) (hrN : Nat.Coprime r N.natAbs)
    (hzero : b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n)
    (hbs : Nat.Coprime b' s)
    (h5Yexp : 5 * (Y : ℝ) ≤ Real.exp (Real.log x ^ ζ))
    (hnc : ¬ (Nat.Coprime m s ∧ Nat.Coprime r n)) :
    Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' = 0 := by
  set t' : ℤ := (b' : ℤ) * m * n - (a' : ℤ) * r * s
  have ht'0 : t' ≠ 0 := by
    intro h0
    have heqZ : (b' : ℤ) * m * n = (a' : ℤ) * r * s := sub_eq_zero.mp h0
    have heq : b' * m * n = a' * r * s := by exact_mod_cast heqZ
    have hbd : b' ∣ s := (hzero heq).1
    have hbg : b' ∣ Nat.gcd b' s := Nat.dvd_gcd dvd_rfl hbd
    rw [hbs.gcd_eq_one] at hbg
    have := Nat.dvd_one.mp hbg
    omega
  have hex : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ t' ∧ ¬ (p ∣ N.natAbs) ∧
      Real.exp (Real.log x ^ ζ) < (p : ℝ) := by
    by_cases hms : Nat.Coprime m s
    · have hrn : ¬ Nat.Coprime r n := fun h => hnc ⟨hms, h⟩
      set g := Nat.gcd r n
      have hg1 : g ≠ 1 := hrn
      have hp : g.minFac.Prime := Nat.minFac_prime hg1
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hpr : g.minFac ∣ r := hpg.trans (Nat.gcd_dvd_left r n)
      have hpn : g.minFac ∣ n := hpg.trans (Nat.gcd_dvd_right r n)
      refine ⟨g.minFac, hp, ?_, ?_, ?_⟩
      · refine dvd_sub ?_ ?_
        · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpn) _
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpr) _) _
      · intro hpd
        have h1 : g.minFac ∣ Nat.gcd r N.natAbs := Nat.dvd_gcd hpr hpd
        rw [hrN.gcd_eq_one] at h1
        exact hp.ne_one (Nat.dvd_one.mp h1)
      · rcases hr_rough with rfl | hgt
        · exact absurd (Nat.dvd_one.mp hpr) hp.ne_one
        · have hle : r.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hp.two_le hpr
          have hleR : (r.minFac : ℝ) ≤ (g.minFac : ℝ) := by exact_mod_cast hle
          linarith
    · set g := Nat.gcd m s
      have hg1 : g ≠ 1 := hms
      have hp : g.minFac.Prime := Nat.minFac_prime hg1
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hpm : g.minFac ∣ m := hpg.trans (Nat.gcd_dvd_left m s)
      have hps : g.minFac ∣ s := hpg.trans (Nat.gcd_dvd_right m s)
      refine ⟨g.minFac, hp, ?_, ?_, ?_⟩
      · refine dvd_sub ?_ ?_
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpm) _) _
        · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hps) _
      · intro hpd
        have h1 : g.minFac ∣ Nat.gcd m N.natAbs := Nat.dvd_gcd hpm hpd
        rw [hmN.gcd_eq_one] at h1
        exact hp.ne_one (Nat.dvd_one.mp h1)
      · rcases hm_rough with rfl | hgt
        · exact absurd (Nat.dvd_one.mp hpm) hp.ne_one
        · have hle : m.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hp.two_le hpm
          have hleR : (m.minFac : ℝ) ≤ (g.minFac : ℝ) := by exact_mod_cast hle
          linarith
  obtain ⟨p, hp, hpt', hpN, hpexp⟩ := hex
  exact Hmin_eq_zero_of_dvd_t'X hN hY hψ ht'0 hp hpt' hpN (lt_of_le_of_lt h5Yexp hpexp)

/-! ## Section 4: Equivalence of the cofactor condition for coprime `a', b'` -/

private lemma coprime_PQX_iff {N : ℤ} {I₁ I₂ : Finset ℕ} {a' b' m r n s : ℕ}
    (ha' : 1 ≤ a') (hcop : Nat.Coprime a' b')
    (hm : m ∈ I₁) (hn : n ∈ I₂)
    (hmn_pos : 0 < ((m * n : ℕ) : ℤ) - N) (hrs_pos : 0 < ((r * s : ℕ) : ℤ) - N) :
    (∃ q ∈ Finset.Icc 1 (4 * (I₁.sup id) * (I₂.sup id) + N.natAbs),
        ((m * n : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) ∧
        ((r * s : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ)) ↔
      (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N := by
  constructor
  · rintro ⟨q, _, h1, h2⟩
    have e1 : (b' : ℤ) * (((m * n : ℕ) : ℤ) - N) = (a' : ℤ) * (((r * s : ℕ) : ℤ) - N) := by
      rw [h1, h2]; ring
    push_cast at e1
    linarith
  · intro heq
    set u : ℕ := (((m * n : ℕ) : ℤ) - N).toNat
    set v : ℕ := (((r * s : ℕ) : ℤ) - N).toNat
    have hu : (u : ℤ) = ((m * n : ℕ) : ℤ) - N := Int.toNat_of_nonneg (le_of_lt hmn_pos)
    have hv : (v : ℤ) = ((r * s : ℕ) : ℤ) - N := Int.toNat_of_nonneg (le_of_lt hrs_pos)
    have hu_pos : 1 ≤ u := by omega
    have hbu_avZ : (b' : ℤ) * (u : ℤ) = (a' : ℤ) * (v : ℤ) := by
      rw [hu, hv]; push_cast; linarith
    have hbu_av : b' * u = a' * v := by exact_mod_cast hbu_avZ
    have ha_dvd_bu : a' ∣ b' * u := ⟨v, by rw [hbu_av]⟩
    have ha_dvd_u : a' ∣ u := hcop.dvd_of_dvd_mul_left ha_dvd_bu
    set q : ℕ := u / a'
    have haq : a' * q = u := Nat.mul_div_cancel' ha_dvd_u
    have hbq : b' * q = v := by
      have h1 : a' * (b' * q) = a' * v := by
        calc a' * (b' * q) = b' * (a' * q) := by ring
          _ = b' * u := by rw [haq]
          _ = a' * v := hbu_av
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a') h1
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · rw [hq0, mul_zero] at haq
        omega
      · exact hqpos
    have hq_le : q ≤ 4 * (I₁.sup id) * (I₂.sup id) + N.natAbs := by
      have hq_u : q ≤ u := by
        calc q = 1 * q := (one_mul q).symm
          _ ≤ a' * q := Nat.mul_le_mul_right q ha'
          _ = u := haq
      have hnegN : -N ≤ (N.natAbs : ℤ) := by
        have := neg_le_abs N
        simpa [Int.natCast_natAbs] using this
      have hu_le : u ≤ m * n + N.natAbs := by
        have : (u : ℤ) ≤ ((m * n + N.natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_add]; linarith
        exact_mod_cast this
      have hm_le : m ≤ I₁.sup id := Finset.le_sup (f := id) hm
      have hn_le : n ≤ I₂.sup id := Finset.le_sup (f := id) hn
      have hmn_sup : m * n ≤ (I₁.sup id) * (I₂.sup id) := Nat.mul_le_mul hm_le hn_le
      have h4 : (I₁.sup id) * (I₂.sup id) ≤ 4 * (I₁.sup id) * (I₂.sup id) := by
        have : 1 * ((I₁.sup id) * (I₂.sup id)) ≤ 4 * ((I₁.sup id) * (I₂.sup id)) :=
          Nat.mul_le_mul_right _ (by omega)
        linarith
      omega
    refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, hq_le⟩, ?_, ?_⟩
    · rw [← hu, ← haq]; push_cast; ring
    · rw [← hv, ← hbq]; push_cast; ring

/-! ## Section 5: Split helpers and main theorem `exciseXd` -/

private lemma excise_V2_and_5Y {x θ₂ ζ B₀ : ℝ} {N : ℤ} {k Y : ℕ} {lam : ℕ → ℝ}
    (hF : Family x k lam B₀ θ₂) (hB10 : 10 ≤ B₀) (hθ : 0 < θ₂)
    (hL20 : Real.exp 20 ≤ Real.log x) (hL240 : 240 ≤ Real.log x)
    (hgap : (2 * (k : ℝ) + 5) * Real.log x ^ θ₂ ≤ Real.log x ^ ζ)
    (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x) (hne : (AYX x N k lam Y).Nonempty) :
    1 ≤ (900 : ℝ) ^ k * VmassX x N k lam ^ 2 ∧ 5 * (Y : ℝ) ≤ Real.exp (Real.log x ^ ζ) := by
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith only [hL240]
  have hLpos : 0 < L := by linarith only [hL240]
  have hB0pos : 0 < B₀ := by linarith only [hB10]
  constructor
  · have hlogL : 20 ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hLpos]; exact hL20
    have h40 : 40 ≤ lam 1 := by nlinarith only [hF.1, hB10, hlogL]
    have h2logL : 2 * Real.log L ≤ lam 1 := by
      have hlogL0 : 0 ≤ Real.log L := by linarith only [hlogL]
      nlinarith only [hF.1, hB10, hlogL0]
    have hsmall : 2 * L * Real.exp (-lam 1) ≤ 1 / 120 := by
      have hexp : Real.exp (-lam 1) ≤ (1 : ℝ) / L ^ 2 := by
        calc Real.exp (-lam 1)
            ≤ Real.exp (-(2 * Real.log L)) := Real.exp_le_exp.mpr (by linarith only [h2logL])
          _ = (Real.exp (2 * Real.log L))⁻¹ := Real.exp_neg _
          _ = (L ^ 2)⁻¹ := by
              rw [show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num,
                Real.exp_nat_mul, Real.exp_log hLpos]
          _ = 1 / L ^ 2 := (one_div _).symm
      calc 2 * L * Real.exp (-lam 1)
          ≤ 2 * L * (1 / L ^ 2) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 2 / L := by field_simp [hLpos.ne']
        _ ≤ 2 / 240 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL240
        _ = 1 / 120 := by norm_num
    have hV := VmassX_lower hF hB10 (by linarith only [hL240]) hN hNx h40 hsmall
    have h1 : (((1 : ℝ) / 30) ^ k) ^ 2 ≤ VmassX x N k lam ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    have h2 : (900 : ℝ) ^ k * (((1 : ℝ) / 30) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    calc (1 : ℝ) = (900 : ℝ) ^ k * (((1 : ℝ) / 30) ^ k) ^ 2 := h2.symm
      _ ≤ (900 : ℝ) ^ k * VmassX x N k lam ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  · obtain ⟨a₀, ha₀⟩ := hne
    have hYa₀ : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (AYX_facts hF hB0pos hL1 ha₀).1.1
    have ha₀_exp : (a₀ : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      (AYX_facts hF hB0pos hL1 ha₀).2.2.2.2.2
    have h5e4 : (5 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4 : ℝ)]
    have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1.le hθ.le
    have hexp_le : 2 * (k : ℝ) * L ^ θ₂ + 4 ≤ L ^ ζ := by
      have : 2 * (k : ℝ) * L ^ θ₂ + 5 * L ^ θ₂ = (2 * (k : ℝ) + 5) * L ^ θ₂ := by ring
      linarith only [this, hLθ1, hgap]
    calc 5 * (Y : ℝ) ≤ 5 * Real.exp (2 * (k : ℝ) * L ^ θ₂) := by linarith only [hYa₀, ha₀_exp]
      _ ≤ Real.exp 4 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul_of_nonneg_right h5e4 (Real.exp_nonneg _)
      _ = Real.exp (2 * (k : ℝ) * L ^ θ₂ + 4) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr hexp_le

private lemma excise_diff_bound {x θ₂ C ζ ζβ B₀ A₀ δ : ℝ} {N : ℤ} {k : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {M₁ M₂ a b c₂ d₂ Y : ℕ} {α β h : ℕ → ℂ}
    (hη : IsBump η) (hψ : IsCutoff ψ) (hB0pos : 0 < B₀) (hL1 : 1 < Real.log x)
    (hθζ' : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ) (hk : 1 ≤ k) (hN : N ≠ 0) (hY : 1 ≤ Y)
    (hM1_1 : 1 ≤ M₁) (hM2_1 : 1 ≤ M₂)
    (hD : TIIDataXd δ x N k lam B₀ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β)
    (hh : ∀ a', ‖h a'‖ ≤ 1) (h5Yexp : 5 * (Y : ℝ) ≤ Real.exp (Real.log x ^ ζ)) :
    let A := AYX x N k lam Y
    let I₁ := Finset.Ioc a b
    let I₂ := Finset.Ioc c₂ d₂
    ‖((QYX x N k lam η h I₁ I₂ α β Y : ℝ) : ℂ) -
        QmajYX x N k lam η ψ A₀ h I₁ I₂ α β Y -
        SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β‖ ≤
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if ¬ Nat.Coprime a' b' ∧
            0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
            (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
            (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
        then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) +
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if ¬ Nat.Coprime a' b' then
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) +
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
          η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) := by
  intro A I₁ I₂
  set L := Real.log x
  have hF := hD.1
  have hR := hD.2.1
  have hCo := hD.2.2
  let W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a' b' m r n s =>
    ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
      α m * star (α r) * β n * star (β s)
  let PQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    ∃ q ∈ Finset.Icc 1 (4 * (I₁.sup id) * (I₂.sup id) + N.natAbs),
      ((m * n : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) ∧
      ((r * s : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ)
  let Pprim : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  have hSmin_eq : SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if Pprim a' b' m r n s then
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        else 0 := by
    unfold SminPrimRoughX
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    set I₁r := I₁.filter (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))
    have hrm_zero : ∀ m ∈ I₁, m ∉ I₁r → α m = 0 := by
      intro m hm hmr
      apply hCo.2.2.1 m
      intro hcond
      apply hmr
      exact Finset.mem_filter.mpr ⟨hm, hcond.2.2.1⟩
    have hr_sum : ∀ m,
        (∑ r ∈ I₁r, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0) =
        ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0 := by
      intro m
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrr => ?_
      have hαr : α r = 0 := hrm_zero r hr hrr
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      simp [W, hαr]
    calc _ = ∑ m ∈ I₁r, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
              if Pprim a' b' m r n s then
                W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
              else 0 := Finset.sum_congr rfl fun m _ => hr_sum m
      _ = _ := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hmr => ?_
          have hαm : α m = 0 := hrm_zero m hm hmr
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
            Finset.sum_eq_zero fun s _ => ?_
          simp [W, hαm]
  have hdiff : ((QYX x N k lam η h I₁ I₂ α β Y : ℝ) : ℂ) -
      QmajYX x N k lam η ψ A₀ h I₁ I₂ α β Y -
      SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
          (if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0)) := by
    rw [QYX_expand hY, hSmin_eq]
    unfold QmajYX
    rw [sum6_subX A I₁ I₂, sum6_subX A I₁ I₂]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [W, PQ]
    split_ifs <;> rfl
  let T1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if ¬ Nat.Coprime a' b' ∧
        0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
        (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
        (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
    then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0
  let T2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if ¬ Nat.Coprime a' b' then
      ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
        ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0
  let T3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
      η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
        ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0
  have hT1_nonneg : ∀ a' b' m r n s, 0 ≤ T1 a' b' m r n s := fun _ _ _ _ _ _ => by
    dsimp [T1]; split_ifs <;> positivity
  have hT2_nonneg : ∀ a' b' m r n s, 0 ≤ T2 a' b' m r n s := fun _ _ _ _ _ _ => by
    dsimp [T2]; split_ifs <;> positivity
  have hT3_nonneg : ∀ a' b' m r n s, 0 ≤ T3 a' b' m r n s := fun a' b' _ _ _ _ => by
    dsimp [T3]
    split_ifs
    · have hηa := (hη.2.2 ((a' : ℝ) / (Y : ℝ))).1
      have hηb := (hη.2.2 ((b' : ℝ) / (Y : ℝ))).1
      positivity
    · exact le_rfl
  have hW_norm_η : ∀ a' b' m r n s,
      ‖W a' b' m r n s‖ ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by
    intro a' b' m r n s
    have hηa := (hη.2.2 ((a' : ℝ) / (Y : ℝ))).1
    have hηb := (hη.2.2 ((b' : ℝ) / (Y : ℝ))).1
    have hha := hh a'
    have hhb := hh b'
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
      abs_of_nonneg hηa, abs_of_nonneg hηb]
    have hhh : ‖h a'‖ * ‖h b'‖ ≤ 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) hhb).trans hha
    have hrest : 0 ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by positivity
    calc η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖
        = (‖h a'‖ * ‖h b'‖) * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖)) := by ring
      _ ≤ 1 * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖)) := mul_le_mul_of_nonneg_right hhh hrest
      _ = _ := by ring
  have hW_norm : ∀ a' b' m r n s, ‖W a' b' m r n s‖ ≤ ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by
    intro a' b' m r n s
    have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
    have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
    have hηη : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 :=
      (mul_le_of_le_one_right hηa.1 hηb.2).trans hηa.2
    have h1 := hW_norm_η a' b' m r n s
    have hrest : 0 ≤ ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by positivity
    calc ‖W a' b' m r n s‖
        ≤ (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ))) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by linarith only [h1]
      _ ≤ 1 * (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := mul_le_mul_of_nonneg_right hηη hrest
      _ = _ := one_mul _
  have hM12pos : (0 : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by
    have h1 : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (show 0 < M₁ by omega)
    have h2 : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (show 0 < M₂ by omega)
    positivity
  have hNltM : (N : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by
    have hNR : (N : ℝ) ≤ (N.natAbs : ℝ) := by
      have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [e]; exact le_abs_self _
    linarith only [hNR, hR.2.2.2.2.1, hM12pos]
  have hpt : ∀ a' ∈ A, ∀ b' ∈ A, ∀ m ∈ I₁, ∀ r ∈ I₁, ∀ n ∈ I₂, ∀ s ∈ I₂,
      ‖(if PQ a' b' m r n s then W a' b' m r n s else 0) -
        W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
        (if Pprim a' b' m r n s then
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        else 0)‖ ≤
      T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s := by
    intro a' ha' b' hb' m hm r hr n hn s hs
    have hnonneg : 0 ≤ T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s := by
      linarith only [hT1_nonneg a' b' m r n s, hT2_nonneg a' b' m r n s, hT3_nonneg a' b' m r n s]
    by_cases hnz : α m ≠ 0 ∧ α r ≠ 0 ∧ β n ≠ 0 ∧ β s ≠ 0
    swap
    · have hW0 : W a' b' m r n s = 0 := by
        simp only [not_and_or, not_not] at hnz
        rcases hnz with h1 | h1 | h1 | h1 <;> simp [W, h1]
      simp [hW0]; exact hnonneg
    obtain ⟨hαm, hαr, hβn, hβs⟩ := hnz
    obtain ⟨⟨ha'Y, ha'4⟩, _, ha'card, _, _, _⟩ := AYX_facts hF hB0pos hL1 ha'
    obtain ⟨⟨hb'Y, hb'4⟩, _, hb'card, _, _, _⟩ := AYX_facts hF hB0pos hL1 hb'
    have ha'1 : 1 ≤ a' := le_trans hY ha'Y
    have hb'1 : 1 ≤ b' := le_trans hY hb'Y
    by_cases hcop : Nat.Coprime a' b'
    · have hmn_pos : 0 < ((m * n : ℕ) : ℤ) - N := by
        have hm1 : M₁ < m := lt_of_le_of_lt hR.2.2.2.2.2.1 (Finset.mem_Ioc.mp hm).1
        have hn1 : M₂ < n := lt_of_le_of_lt hR.2.2.2.2.2.2.2.1 (Finset.mem_Ioc.mp hn).1
        have hmnR : ((M₁ : ℝ) * (M₂ : ℝ)) ≤ ((m * n : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul (by exact_mod_cast hm1.le) (by exact_mod_cast hn1.le)
            (by positivity) (by positivity)
        have : (N : ℝ) < ((m * n : ℕ) : ℝ) := lt_of_lt_of_le hNltM hmnR
        have : (N : ℤ) < ((m * n : ℕ) : ℤ) := by exact_mod_cast this
        omega
      have hrs_pos : 0 < ((r * s : ℕ) : ℤ) - N := by
        have hr1 : M₁ < r := lt_of_le_of_lt hR.2.2.2.2.2.1 (Finset.mem_Ioc.mp hr).1
        have hs1 : M₂ < s := lt_of_le_of_lt hR.2.2.2.2.2.2.2.1 (Finset.mem_Ioc.mp hs).1
        have hrsR : ((M₁ : ℝ) * (M₂ : ℝ)) ≤ ((r * s : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul (by exact_mod_cast hr1.le) (by exact_mod_cast hs1.le)
            (by positivity) (by positivity)
        have : (N : ℝ) < ((r * s : ℕ) : ℝ) := lt_of_lt_of_le hNltM hrsR
        have : (N : ℤ) < ((r * s : ℕ) : ℤ) := by exact_mod_cast this
        omega
      have hPQ_iff := coprime_PQX_iff ha'1 hcop hm hn hmn_pos hrs_pos
      have hab : |(b' : ℤ) - (a' : ℤ)| ≤ 4 * (Y : ℤ) := by
        rw [abs_le]; omega
      have hsplit := C2Red.arc_split_shift (x := x) (A₀ := A₀) hN hY hψ.2.1
        ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' hab
      have hsub_eq : (if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' := by
        have h1 : (if PQ a' b' m r n s then W a' b' m r n s else 0) =
            W a' b' m r n s *
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N then 1 else 0) := by
          by_cases hq : PQ a' b' m r n s
          · rw [ite_eq_left hq, ite_eq_left (hPQ_iff.mp hq), mul_one]
          · rw [ite_eq_right hq, ite_eq_right (fun h => hq (hPQ_iff.mpr h)), mul_zero]
        rw [h1, ← hsplit]
        ring
      rw [hsub_eq]
      by_cases hpr : Pprim a' b' m r n s
      · rw [ite_eq_left hpr, sub_self, norm_zero]; exact hnonneg
      · rw [ite_eq_right hpr, sub_zero]
        have hm_rough : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) := by
          by_contra hc
          exact hαm (hCo.2.2.1 m (fun h => hc h.2.2.1))
        have hr_rough : r = 1 ∨ Real.exp (L ^ ζ) < (r.minFac : ℝ) := by
          by_contra hc
          exact hαr (hCo.2.2.1 r (fun h => hc h.2.2.1))
        have hmN : Nat.Coprime m N.natAbs := by
          by_contra hc
          exact hαm (hCo.2.2.1 m (fun h => hc h.2.2.2))
        have hrN : Nat.Coprime r N.natAbs := by
          by_contra hc
          exact hαr (hCo.2.2.1 r (fun h => hc h.2.2.2))
        have h36_alg := lem36X_parts (n := n) (s := s) hF hB0pos hL1 hθζ' ha' hb' hcop hm_rough hr_rough
        by_cases hbn : Nat.Coprime b' s ∧ Nat.Coprime a' n
        · have hnc : ¬ (Nat.Coprime m s ∧ Nat.Coprime r n) :=
            fun h => hpr ⟨hcop, hbn.1, hbn.2, h.1, h.2⟩
          have hb1 : 1 < b' := by
            by_contra hle1
            have hb_eq1 : b' = 1 := by omega
            rw [hb_eq1, Nat.primeFactors_one, Finset.card_empty] at hb'card
            omega
          have hHmin0 := Hmin_eq_zero_of_noncop_ms_rnX (A₀ := A₀) hN hY hψ hb1
            hm_rough hr_rough hmN hrN h36_alg.2 hbn.1 h5Yexp hnc
          rw [hHmin0, mul_zero, norm_zero]
          exact hnonneg
        · have hgt : 1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n := by
            have hgb0 : 0 < Nat.gcd b' s := Nat.gcd_pos_of_pos_left s (by omega)
            have hga0 : 0 < Nat.gcd a' n := Nat.gcd_pos_of_pos_left n (by omega)
            by_cases h1 : Nat.Coprime b' s
            · right
              have h2 : Nat.gcd a' n ≠ 1 := fun h => hbn ⟨h1, h⟩
              omega
            · left
              have h2 : Nat.gcd b' s ≠ 1 := h1
              omega
          have hne_t : (b' : ℤ) * m * n - (a' : ℤ) * r * s ≠ ((b' : ℤ) - (a' : ℤ)) * N := by
            intro heq
            have h1 := h36_alg.1 heq
            rcases hgt with h | h <;> omega
          rw [ite_eq_right hne_t] at hsplit
          have hHmin_eq : Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
              - Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' :=
            eq_neg_of_add_eq_zero_right hsplit
          rw [hHmin_eq, norm_mul, norm_neg]
          have hle3 : ‖W a' b' m r n s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤
              T3 a' b' m r n s := by
            dsimp [T3]
            rw [ite_eq_left ⟨hcop, hgt⟩]
            exact mul_le_mul_of_nonneg_right (hW_norm_η a' b' m r n s) (norm_nonneg _)
          linarith only [hle3, hT1_nonneg a' b' m r n s, hT2_nonneg a' b' m r n s]
    · have hpr_false : ¬ Pprim a' b' m r n s := fun h => hcop h.1
      rw [ite_eq_right hpr_false, sub_zero]
      have htri := norm_sub_le (if PQ a' b' m r n s then W a' b' m r n s else 0)
        (W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b')
      have h1 : ‖if PQ a' b' m r n s then W a' b' m r n s else 0‖ ≤ T1 a' b' m r n s := by
        by_cases hq : PQ a' b' m r n s
        · rw [ite_eq_left hq]
          obtain ⟨q, hqI, h1q, h2q⟩ := hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
          have ha0Z : (a' : ℤ) ≠ 0 := by exact_mod_cast (by omega : a' ≠ 0)
          have hb0Z : (b' : ℤ) ≠ 0 := by exact_mod_cast (by omega : b' ≠ 0)
          have hpos : 0 < ((m * n : ℕ) : ℤ) - N := by
            rw [h1q]; positivity
          have hda : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := ⟨q, h1q⟩
          have hdb : (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N := ⟨q, h2q⟩
          have hdiv : (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) =
              (((r * s : ℕ) : ℤ) - N) / (b' : ℤ) := by
            rw [h1q, h2q, Int.mul_ediv_cancel_left _ ha0Z, Int.mul_ediv_cancel_left _ hb0Z]
          dsimp [T1]
          rw [ite_eq_left ⟨hcop, hpos, hda, hdb, hdiv⟩]
          exact hW_norm a' b' m r n s
        · rw [ite_eq_right hq, norm_zero]
          exact hT1_nonneg a' b' m r n s
      have h2 : ‖W a' b' m r n s *
          Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤ T2 a' b' m r n s := by
        dsimp [T2]
        rw [ite_eq_left hcop, norm_mul]
        exact mul_le_mul_of_nonneg_right (hW_norm a' b' m r n s) (norm_nonneg _)
      linarith only [htri, h1, h2, hT3_nonneg a' b' m r n s]
  rw [hdiff]
  have hsum_add : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      (T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s)) =
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T1 a' b' m r n s) +
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T2 a' b' m r n s) +
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T3 a' b' m r n s) := by
    simp only [Finset.sum_add_distrib]
  calc ‖∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
          (if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0))‖
      ≤ ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          ‖(if PQ a' b' m r n s then W a' b' m r n s else 0) -
            W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
            (if Pprim a' b' m r n s then
              W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
            else 0)‖ := norm_sum6_leX A I₁ I₂ _
    _ ≤ ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          (T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s) :=
        Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' =>
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs =>
          hpt a' ha' b' hb' m hm r hr n hn s hs
    _ = _ := hsum_add

private lemma excise_S1_bound {C₃₁ x θ₂ C E B₀ : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {α β : ℕ → ℂ}
    (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    (hF : Family x k lam B₀ θ₂) (hB0pos : 0 < B₀) (hL1 : 1 < Real.log x) (hY : 1 ≤ Y)
    (hBE : E + 4 * C + 3 ≤ B₀) (hT3 : 3 ≤ 4 * M₁ * M₂)
    (hmn : ∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂)
    (hlogT : Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ 2 * Real.log x)
    (hAT : ∀ a' ∈ AYX x N k lam Y, (a' : ℝ) ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) ^ (1 / 8 : ℝ))
    (hα : ∀ m, ‖α m‖ ≤ Real.log x ^ C) (hβ : ∀ n, ‖β n‖ ≤ Real.log x ^ C)
    (hcount : ∑ a' ∈ AYX x N k lam Y,
        (((AYX x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) ≤
        32 * (Y : ℝ) ^ 2 / Real.log x ^ B₀)
    (hV2 : 1 ≤ (900 : ℝ) ^ k * VmassX x N k lam ^ 2) :
    (∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
      ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if ¬ Nat.Coprime a' b' ∧
            0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
            (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
            (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
        then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤
      (1024 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k) * VmassX x N k lam ^ 2 *
        ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  set A := AYX x N k lam Y
  set I₁ := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  set L := Real.log x
  have hLpos : 0 < L := by linarith only [hL1]
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have heq : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      if ¬ Nat.Coprime a' b' ∧
          0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
          (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
          (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
      then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) =
      ∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
        QpairAbs N I₁ I₂ α β a' b' := by
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b' _ => ?_
    unfold QpairAbs
    by_cases hcop : Nat.Coprime a' b'
    · rw [ite_eq_right (not_not.mpr hcop)]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      rw [ite_eq_right (fun h => h.1 hcop)]
    · rw [ite_eq_left hcop]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases hc : 0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
          (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
          (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
      · rw [ite_eq_left ⟨hcop, hc⟩, ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc h.2), ite_eq_right hc]
  rw [heq]
  set T := 4 * M₁ * M₂ with hTdef
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hXdef
  set Mp32 : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hMp32
  have hMp32_0 : 0 ≤ Mp32 := by positivity
  have hpair : ∀ a' ∈ A, ∀ b' ∈ A, QpairAbs N I₁ I₂ α β a' b' ≤ Mp32 := by
    intro a' ha' b' hb'
    unfold QpairAbs
    have h4 := HA.sum4_le (fun u l => 0 < (u : ℤ) - N ∧ (a' : ℤ) ∣ (u : ℤ) - N ∧
        (b' : ℤ) ∣ (l : ℤ) - N ∧ ((u : ℤ) - N) / (a' : ℤ) = ((l : ℤ) - N) / (b' : ℤ))
      I₁ I₂ T hmn (fun m => ‖α m‖) (fun n => ‖β n‖) (L ^ C)
      (fun m => ⟨norm_nonneg _, hα m⟩) (fun n => ⟨norm_nonneg _, hβ n⟩)
    refine le_trans h4 ?_
    obtain ⟨⟨haY, _⟩, hasq, hacard, _, _, _⟩ := AYX_facts hF hB0pos hL1 ha'
    obtain ⟨⟨hbY, _⟩, hbsq, hbcard, _, _, _⟩ := AYX_facts hF hB0pos hL1 hb'
    have hp := HA.pair_tau_bound32 hC31 h31 T hT3 a' b' k hasq hacard hbsq hbcard
      (hAT a' ha') (hAT b' hb') N
    rw [HA.pow_C_four hLpos]
    have hLC : 0 ≤ L ^ (4 * C) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left hp hLC) ?_
    have haYR : (Y : ℝ) ≤ a' := by exact_mod_cast haY
    have hbYR : (Y : ℝ) ≤ b' := by exact_mod_cast hbY
    have hinv : (1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2 ≤ 1 / (Y : ℝ) := by
      have h1 : 1 / (a' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le hYpos haYR
      have h2 : 1 / (b' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le hYpos hbYR
      linarith only [h1, h2]
    have hlogT0 : 0 ≤ Real.log (T : ℝ) := by
      apply Real.log_nonneg; exact_mod_cast (show 1 ≤ T by omega)
    have hlog3 : Real.log (T : ℝ) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogT0 hlogT 3
    have hTR : (T : ℝ) = 4 * X := by rw [hTdef, hXdef]; push_cast; ring
    have hL43 : L ^ (4 * C + 3) = L ^ (4 * C) * L ^ 3 := by
      rw [Real.rpow_add hLpos]; norm_num
    rw [hMp32, hL43]
    calc L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 *
          ((1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2))
        ≤ L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * (2 * L) ^ 3 * (1 / (Y : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hLC
          apply mul_le_mul _ hinv (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = 32 * C₃₁ * 8 ^ k * X / (Y : ℝ) * (L ^ (4 * C) * L ^ 3) := by
          rw [hTR]; ring
  have hLexp : L ^ (4 * C + 3) / L ^ B₀ ≤ L ^ (-E) := by
    rw [← Real.rpow_sub hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith only [hBE])
  calc (∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N I₁ I₂ α β a' b')
      ≤ ∑ a' ∈ A, ∑ _b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'), Mp32 :=
        Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' =>
          hpair a' ha' b' (Finset.mem_filter.mp hb').1
    _ = Mp32 * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ Mp32 * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := mul_le_mul_of_nonneg_left hcount hMp32_0
    _ = 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * (L ^ (4 * C + 3) / L ^ B₀) := by
        rw [hMp32]; field_simp [hYpos.ne']; ring
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLexp (by positivity)
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) *
          ((900 : ℝ) ^ k * VmassX x N k lam ^ 2) :=
        le_mul_of_one_le_right (by positivity) hV2
    _ = (1024 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k) * VmassX x N k lam ^ 2 *
          ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        rw [hXdef]; ring

private lemma excise_S2_bound {C₃₁ x θ₂ C E ζ ζβ B₀ A₀ δ : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {ψ : ℝ → ℝ} {α β : ℕ → ℂ}
    (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    (hψ : IsCutoff ψ) (hB10 : 10 ≤ B₀) (hA₀ : 0 < A₀) (hδ0 : 0 < δ)
    (hxpos : 0 < x) (hL20 : Real.exp 20 ≤ Real.log x) (hL1 : 1 < Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x) (hN : N ≠ 0) (hY : 1 ≤ Y)
    (hBEA : E + 4 * C + 3 + 3 * A₀ ≤ B₀)
    (hD : TIIDataXd δ x N k lam B₀ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β)
    (hcount : ∑ a' ∈ AYX x N k lam Y,
        (((AYX x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) ≤
        32 * (Y : ℝ) ^ 2 / Real.log x ^ B₀)
    (hV2 : 1 ≤ (900 : ℝ) ^ k * VmassX x N k lam ^ 2) :
    (∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
      ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if ¬ Nat.Coprime a' b' then
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤
      7168 * (32 * C₃₁ * (8 : ℝ) ^ k) * (900 : ℝ) ^ k * VmassX x N k lam ^ 2 *
        ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  set A := AYX x N k lam Y
  set I₁ := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  set L := Real.log x
  set C35 : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k
  have hC35pos : 0 < C35 := by positivity
  have hLpos : 0 < L := by linarith only [hL1]
  have hB0pos : 0 < B₀ := by linarith only [hB10]
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hF := hD.1
  set Mp : ℝ := 224 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀) with hMp
  have hMp0 : 0 ≤ Mp := by positivity
  have h1 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      if ¬ Nat.Coprime a' b' then
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
          ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
      else 0) =
      ∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
        ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ := by
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases hcop : Nat.Coprime a' b'
    · rw [ite_eq_right (not_not.mpr hcop)]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      rw [ite_eq_right (not_not.mpr hcop)]
    · rw [ite_eq_left hcop]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      rw [ite_eq_left hcop]
  rw [h1]
  have h2 : (∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
      ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
          ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
      Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
    calc _ ≤ ∑ a' ∈ A, ∑ _b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'), Mp := by
          refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
          have hb'A : b' ∈ A := (Finset.mem_filter.mp hb').1
          have ha'facts := AYX_facts hF hB0pos hL1 ha'
          refine noncop_Qmaj_pair_leX hψ hN hY hL1.le hA₀ hC35pos
            (le_trans hY ha'facts.1.1) ha'facts.1.2 (fun t => ⟨?_, ?_⟩)
          · rintro ⟨u, l, hul⟩
            have hcopN : Nat.Coprime (Nat.gcd a' b') N.natAbs :=
              Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left a' b') ha'facts.2.2.2.1
            have hdvd : ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t * N := by
              rw [← hul]
              exact dvd_sub
                (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a' b')) _)
                (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a' b')) _)
            have h1' : Nat.gcd a' b' ∣ t.natAbs * N.natAbs := by
              rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hdvd
            exact Int.natCast_dvd.mpr (hcopN.dvd_of_dvd_mul_right h1')
          · exact fixed_pair_coreX hC31 h31 hB10 hxpos hL20 hLk hδ0 hD hY ha' hb'A t
      _ = Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hLexp : L ^ (4 * C + 3 + 3 * A₀) / L ^ B₀ ≤ L ^ (-E) := by
    rw [← Real.rpow_sub hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith only [hBEA])
  calc _ ≤ Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) :=
        le_trans h2 (mul_le_mul_of_nonneg_left hcount hMp0)
    _ = 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (4 * C + 3 + 3 * A₀) / L ^ B₀) := by
        rw [hMp]; field_simp [hYpos.ne']; ring
    _ ≤ 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLexp (by positivity)
    _ ≤ 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
          ((900 : ℝ) ^ k * VmassX x N k lam ^ 2) :=
        le_mul_of_one_le_right (by positivity) hV2
    _ = 7168 * C35 * (900 : ℝ) ^ k * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) := by ring

private lemma excise_S3_bound {C₃₁ x θ₂ C E ζ ζβ B₀ A₀ δ : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {α β : ℕ → ℂ}
    (hC31 : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    (hη : IsBump η) (hψ : IsCutoff ψ) (hB10 : 10 ≤ B₀) (hA₀ : 0 < A₀) (hδ0 : 0 < δ)
    (hxpos : 0 < x) (hL20 : Real.exp 20 ≤ Real.log x) (hL1 : 1 < Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x) (hN : N ≠ 0) (hY : 1 ≤ Y)
    (hBEA : E + 4 * C + 3 + 3 * A₀ ≤ B₀)
    (hD : TIIDataXd δ x N k lam B₀ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β)
    (hmark : ∀ a' p, a' ∈ AYX x N k lam Y → p.Prime → p ∣ a' →
      Real.log x ^ B₀ < (p : ℝ) ∧ ¬ (p ∣ N.natAbs))
    (hV2 : 1 ≤ (900 : ℝ) ^ k * VmassX x N k lam ^ 2) :
    (∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
      ∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
          η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤
      (229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k) * (900 : ℝ) ^ k * VmassX x N k lam ^ 2 *
        ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  set A := AYX x N k lam Y
  set I₁ := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  set L := Real.log x
  set C36 : ℝ := 229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k
  have hLpos : 0 < L := by linarith only [hL1]
  have hB0pos : 0 < B₀ := by linarith only [hB10]
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hF := hD.1
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hXdef
  set Q : ℝ := L ^ B₀ with hQdef
  have hQpos : 0 < Q := Real.rpow_pos_of_pos hLpos _
  set H₀ : ℝ := 16 * L ^ (3 * A₀) / (Y : ℝ) with hH₀def
  have hH₀0 : 0 ≤ H₀ := by positivity
  set Kp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hKpdef
  have hKp0 : 0 ≤ Kp := by positivity
  set D36 : ℝ := H₀ * Kp * (2 * (k : ℝ)) * (14 * (Y : ℝ) / Q) with hD36def
  have hD36_0 : 0 ≤ D36 := by positivity
  have hpp : ∀ a' ∈ A, ∀ b' ∈ A,
      (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
          η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤ D36 := by
    intro a' ha' b' hb'
    by_cases hcop : Nat.Coprime a' b'
    · obtain ⟨⟨haY, ha4⟩, _, hacard, _, _, _⟩ := AYX_facts hF hB0pos hL1 ha'
      obtain ⟨⟨hbY, hb4⟩, _, hbcard, _, _, _⟩ := AYX_facts hF hB0pos hL1 hb'
      have hcore : ∀ t : ℤ, (∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
          then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤ Kp := by
        intro t
        have := fixed_pair_coreX hC31 h31 hB10 hxpos hL20 hLk hδ0 hD hY ha' hb' t
        rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one, mul_one] at this
        exact this
      have hpbig : ∀ p, p.Prime → (p ∣ a' ∨ p ∣ b') → Q < p ∧ ¬ (p : ℤ) ∣ N ∧ p ≤ 4 * Y := by
        intro p hp hpab
        have hm' : Q < p ∧ ¬ (p ∣ N.natAbs) := by
          rcases hpab with h1 | h1
          · exact hmark a' p ha' hp h1
          · exact hmark b' p hb' hp h1
        refine ⟨hm'.1, fun hpN => hm'.2 (Int.natCast_dvd.mp hpN), ?_⟩
        rcases hpab with h1 | h1
        · exact le_trans (Nat.le_of_dvd (by omega) h1) ha4
        · exact le_trans (Nat.le_of_dvd (by omega) h1) hb4
      exact HA.pair36 H₀ Kp Q hH₀0 hKp0 hQpos Y N a' b' k (by omega) (by omega)
        I₁ I₂ α β (fun t' => ‖Hmaj x N ψ A₀ Y t' a' b'‖)
        (η ((a' : ℝ) / (Y : ℝ))) (η ((b' : ℝ) / (Y : ℝ)))
        (hη.2.2 _) (hη.2.2 _) (fun _ => norm_nonneg _)
        (fun t' => HA.norm_Hmaj_le hψ hN hY hL1.le hA₀ t' a' b')
        hacard hbcard hpbig hcore
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_)) hD36_0
      exact ite_eq_right (fun h => hcop h.1)
  have hcardA : (A.card : ℝ) ≤ 4 * (Y : ℝ) := by
    have h1 : A.card ≤ (Finset.Icc Y (4 * Y)).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h1
    have : A.card ≤ 4 * Y := by omega
    exact_mod_cast this
  have hLexp : L ^ (4 * C + 3 + 3 * A₀ - B₀) ≤ L ^ (-E) :=
    Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith only [hBEA])
  calc _ ≤ ∑ _a' ∈ A, ∑ _b' ∈ A, D36 := Finset.sum_le_sum fun a' ha' =>
          Finset.sum_le_sum fun b' hb' => hpp a' ha' b' hb'
    _ = (A.card : ℝ) ^ 2 * D36 := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ (4 * (Y : ℝ)) ^ 2 * D36 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardA 2) hD36_0
    _ = C36 * X * (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀ - B₀) := by
          rw [Real.rpow_sub hLpos, Real.rpow_add hLpos, hD36def, hH₀def, hKpdef, hQdef]
          dsimp [C36]
          field_simp [hYpos.ne', (Real.rpow_pos_of_pos hLpos B₀).ne']
          ring
    _ ≤ C36 * X * (Y : ℝ) * L ^ (-E) :=
          mul_le_mul_of_nonneg_left hLexp (by positivity)
    _ ≤ C36 * X * (Y : ℝ) * L ^ (-E) * ((900 : ℝ) ^ k * VmassX x N k lam ^ 2) :=
          le_mul_of_one_le_right (by positivity) hV2
    _ = C36 * (900 : ℝ) ^ k * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) := by rw [hXdef]; ring

theorem exciseXd : ExciseXdStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hδ0 _hδ39 hP η ψ hη hψ
  obtain ⟨_, _, hA0_gt1, _, _, _, hB1, _, _, hB1000⟩ := paramHypX_facts hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, hι, _, _, hC, hE, _, _, hk, _⟩ := hP
  set A₀ := A0par C E ζ ζβ ι ϱ k
  set B₀ := B0parX C E ζ ζβ ι ϱ k
  have hA₀ : 0 < A₀ := by linarith only [hA0_gt1]
  have hB10 : 10 ≤ B₀ := by linarith only [hB1000]
  have hB0pos : 0 < B₀ := by linarith only [hB1000]
  have hBE : E + 4 * C + 3 ≤ B₀ := by
    have : 0 ≤ 2 * (k : ℝ) * ι := by positivity
    linarith only [hB1, this, hA₀, hC, hE]
  have hBEA : E + 4 * C + 3 + 3 * A₀ ≤ B₀ := by
    have : 0 ≤ 2 * (k : ℝ) * ι := by positivity
    linarith only [hB1, this, hA₀, hC, hE]
  obtain ⟨C₃₁, hC31, h31⟩ := HA.tau_sq_prog
  have hθ1 : θ₂ < 1 := by linarith only [hθ2]
  set T_gap : ℝ := ((2 * (k : ℝ) + 5) : ℝ) ^ (1 / (ζ - θ₂))
  set T_lk : ℝ := (32 * (k : ℝ)) ^ (1 / (1 - θ₂))
  set L₀ : ℝ := max (max (Real.exp 20) 240) (max T_gap T_lk)
  set x₀ : ℝ := max 3 (Real.exp L₀)
  have hx₀3 : 3 ≤ x₀ := le_max_left _ _
  set C32 : ℝ := 1024 * C₃₁ * (8 : ℝ) ^ k * (900 : ℝ) ^ k
  set C35 : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k
  set C36 : ℝ := 229376 * (k : ℝ) * C₃₁ * (8 : ℝ) ^ k
  refine ⟨C32 + (7168 * C35 + C36) * (900 : ℝ) ^ k, by positivity, x₀, hx₀3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans hx₀3 hx
  have hxpos : 0 < x := by linarith only [hx3]
  set L := Real.log x with hLdef
  have hL_ge : L₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_max_right _ _) hx
  have hL20 : Real.exp 20 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL240 : 240 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
  have hLTgap : T_gap ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hLTlk : T_lk ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
  have hL1 : 1 < L := by linarith only [hL240]
  have hLpos : 0 < L := by linarith only [hL240]
  have hgap : (2 * (k : ℝ) + 5) * L ^ θ₂ ≤ L ^ ζ :=
    HA.rpow_gap hθζ (by positivity) hL1.le hLTgap
  have hLk : 32 * (k : ℝ) * L ^ θ₂ ≤ L := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have := HA.rpow_gap (a := θ₂) (b := 1) (K := 32 * (k : ℝ)) hθ1 (by positivity) hL1.le hLTlk
    rwa [Real.rpow_one] at this
  have hθζ' : 2 * L ^ θ₂ < L ^ ζ := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hLθpos : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    nlinarith only [hk1, hLθpos, hgap]
  intro N hN lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hne
  obtain ⟨_, hT3, hmn, hlogT, hAT, hmark, hα, hβ, _, hM1_1, hM2_1, hNx⟩ :=
    data_setupX hδ0 hB10 hxpos hL20 hLk hD
  have hF := hD.1
  obtain ⟨hV2, h5Yexp⟩ := excise_V2_and_5Y hF hB10 hθ hL20 hL240 hgap hN hNx hne
  have hQ1 : 1 ≤ L ^ B₀ := Real.one_le_rpow hL1.le hB0pos.le
  have hcount := HA.noncop_pairs_le (AYX x N k lam Y) Y (L ^ B₀) hQ1
    (fun a' ha' => by
      have := (AYX_facts hF hB0pos hL1 ha').1
      exact ⟨le_trans hY this.1, this.2⟩)
    (fun a' ha' p hp hpa => (hmark Y a' p ha' hp hpa).1)
  have hdiff := excise_diff_bound (A₀ := A₀) hη hψ hB0pos hL1 hθζ' hk hN hY hM1_1 hM2_1 hD hh h5Yexp
  have hS1 := excise_S1_bound hC31 h31 hF hB0pos hL1 hY hBE hT3 hmn hlogT (hAT Y) hα hβ hcount hV2
  have hS2 := excise_S2_bound hC31 h31 hψ hB10 hA₀ hδ0 hxpos hL20 hL1 hLk hN hY hBEA hD hcount hV2
  have hS3 := excise_S3_bound hC31 h31 hη hψ hB10 hA₀ hδ0 hxpos hL20 hL1 hLk hN hY hBEA hD
    (hmark Y) hV2
  dsimp only at hdiff
  calc ‖((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajYX x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β‖
      ≤ _ := hdiff
    _ ≤ C32 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
        7168 * C35 * (900 : ℝ) ^ k * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) +
        C36 * (900 : ℝ) ^ k * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) := by linarith only [hS1, hS2, hS3]
    _ = (C32 + (7168 * C35 + C36) * (900 : ℝ) ^ k) * VmassX x N k lam ^ 2 *
          ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring

end KcShiftCor147
