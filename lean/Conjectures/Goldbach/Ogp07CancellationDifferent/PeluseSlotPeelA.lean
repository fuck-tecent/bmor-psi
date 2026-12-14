import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseWeylElim
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseZModDescent

/-!
# Non-Circular Inductive Slot-Peeling via Finite ZMod M Descent (PeluseSlotPeel)

Implements Astra 1038Z Section 2 non-circular slot-peeling induction E_1, ..., E_k using:
1. Cor38PhaseBoxHyp: exact KKL/PET box-norm phase contract for arbitrary polynomial phases R(y).
2. zmod_bilinear_extract_freq: 1D ZMod M Parseval + Cauchy-Schwarz + Weyl-set extraction.
3. peel_slot_base: degree-1 base step E_1 (uses only WeylPolyInverseHyp, zero PET).
4. peel_down_to_weyl: downward multi-slot peeling on arbitrary blocks L_big >= L_ell.
5. peel_slot_step and slot_peel_all: inductive step E_{ell+1} combining Cor38PhaseBoxHyp,
   boxPowR_le_gU_zmod, and zmod_descent_to_fourier with exact zero-wraparound identities.
-/

namespace Conjectures.Goldbach.Ogp07.PeluseExt

open Finset
open Conjectures.Goldbach.Ogp07.Common (eC)
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Exact KKL/PET Phase Box-Norm Contract and Polynomial Bounds -/

/-- Exact KKL/PET phase box-norm contract matching the co-pilot interface (`Cor38PhaseBoxHyp`). -/
def Cor38PhaseBoxHyp : Prop :=
  ∀ (ℓ : ℕ) (P : Fin (ℓ + 1) → Polynomial ℤ) (D_max : ℕ),
    1 ≤ ℓ → P 0 = 0 → (∀ i, (P i).eval 0 = 0) →
    (∀ i j : Fin (ℓ + 1), i < j → (P i).natDegree < (P j).natDegree) →
    (P (Fin.last ℓ)).natDegree ≤ D_max →
    let C_P : ℕ := 1 + ∑ i : Fin (ℓ + 1), ∑ t ∈ Finset.range ((P i).natDegree + 1), ((P i).coeff t).natAbs
    ∃ (s q₀ : ℕ) (c B c₀ : ℝ) (Y₀ : ℕ),
      2 ≤ s ∧ 1 ≤ q₀ ∧ 0 < c ∧ 1 ≤ B ∧ 0 < c₀ ∧ 1 ≤ Y₀ ∧
      ∀ (Y : ℕ), Y₀ ≤ Y →
        let L : ℕ := Y ^ (P (Fin.last ℓ)).natDegree
        ∀ (R : Polynomial ℝ), R.natDegree ≤ D_max →
        ∀ (f : Fin (ℓ + 1) → ℤ → ℂ) (ρ : ℝ),
          0 < ρ → ρ ≤ 1 →
          (∀ i n, ‖f i n‖ ≤ 1) →
          (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (L : ℤ) → f 0 n = 0) →
          (∀ i n, n ∉ Finset.Icc (-((C_P * L : ℕ) : ℤ)) (((C_P + 1) * L : ℕ) : ℤ) → f i n = 0) →
          ρ * ((L : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              eC (R.eval (y : ℝ)) *
                ∑ x ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ →
          ρ ≤ (Y : ℝ) ^ (-c₀) ∨
            ∃ (H : ℕ) (hH : 1 ≤ H), c * ρ ^ B * (L : ℝ) ≤ (H : ℝ) ∧ H ≤ L ∧
              c * ρ ^ B * (L : ℝ) ≤
                Peluse.boxPowR
                  (fun _ : Fin s => (Peluse.DirWeight.unifIcc 1 (H : ℤ) (by exact_mod_cast hH)).scale (q₀ : ℤ))
                  (f (Fin.last ℓ))

/-- Slot-peeling statement `E_ℓ` (`1 ≤ ℓ`) on an arbitrary `x`-block of length `L = Y^(deg P_ℓ)`. -/
def SlotPeelStatement (ℓ : ℕ) : Prop :=
  ∀ (P : Fin (ℓ + 1) → Polynomial ℤ) (D_max : ℕ),
    1 ≤ ℓ → P 0 = 0 → (∀ i, (P i).eval 0 = 0) →
    (∀ i j : Fin (ℓ + 1), i < j → (P i).natDegree < (P j).natDegree) →
    (P (Fin.last ℓ)).natDegree ≤ D_max →
    ∃ (c B c₀ : ℝ) (Y₀ : ℕ),
      0 < c ∧ c ≤ 1 ∧ 1 ≤ B ∧ 0 < c₀ ∧ 1 ≤ Y₀ ∧
      ∀ (Y : ℕ), Y₀ ≤ Y →
        let L : ℕ := Y ^ (P (Fin.last ℓ)).natDegree
        ∀ (R : Polynomial ℝ), R.natDegree ≤ D_max →
        ∀ (x₀ : ℤ) (f : Fin (ℓ + 1) → ℤ → ℂ) (ρ : ℝ),
          0 < ρ → ρ ≤ 1 →
          (∀ i n, ‖f i n‖ ≤ 1) →
          (∀ n : ℤ, n ∉ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)) → f 0 n = 0) →
          ρ * ((L : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              eC (R.eval (y : ℝ)) *
                ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)), ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ →
          ρ ≤ (Y : ℝ) ^ (-c₀) ∨
            ∃ θ : ℝ,
              let f' : Fin ℓ → ℤ → ℂ := fun i n =>
                if i.val = 0 then f 0 n * eC (θ * (n : ℝ)) else f i.castSucc n
              c * ρ ^ B * ((L : ℝ) * (Y : ℝ)) ≤
                ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                  eC (R.eval (y : ℝ) + θ * (((P (Fin.last ℓ)).eval y : ℤ) : ℝ)) *
                    ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
                      ∏ i : Fin ℓ, f' i (x + (P i.castSucc).eval y)‖

/-- Total `ℓ¹` coefficient bound `C_P` for a tuple of integer polynomials. -/
def polyL1Sum {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) : ℕ :=
  1 + ∑ i : Fin (ℓ + 1), polyL1Norm (P i)

lemma polyL1Sum_pos {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) : 1 ≤ polyL1Sum P := by
  unfold polyL1Sum; omega

lemma polyL1Norm_le_polyL1Sum {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) (i : Fin (ℓ + 1)) :
    polyL1Norm (P i) ≤ polyL1Sum P := by
  unfold polyL1Sum
  have h1 : polyL1Norm (P i) ≤ ∑ j : Fin (ℓ + 1), polyL1Norm (P j) :=
    Finset.single_le_sum (f := fun j => polyL1Norm (P j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma abs_poly_eval_le (p : Polynomial ℤ) {Y d : ℕ} (hY : 1 ≤ Y) (hd : p.natDegree ≤ d)
    {y : ℤ} (hy : |y| ≤ (Y : ℤ)) :
    |p.eval y| ≤ (polyL1Norm p : ℤ) * (Y : ℤ) ^ d := by
  rw [Polynomial.eval_eq_sum_range]
  have hY1 : (1 : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hY
  have hY0 : (0 : ℤ) ≤ (Y : ℤ) := by omega
  calc
    |∑ t ∈ Finset.range (p.natDegree + 1), p.coeff t * y ^ t|
        ≤ ∑ t ∈ Finset.range (p.natDegree + 1), |p.coeff t * y ^ t| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range (p.natDegree + 1), ((p.coeff t).natAbs : ℤ) * (Y : ℤ) ^ d := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htLe : t ≤ d := by
            have := Finset.mem_range.mp ht
            omega
          rw [abs_mul, abs_pow, Int.natCast_natAbs]
          have hPow : |y| ^ t ≤ (Y : ℤ) ^ d :=
            (pow_le_pow_left₀ (abs_nonneg y) hy t).trans (pow_le_pow_right₀ hY1 htLe)
          exact mul_le_mul_of_nonneg_left hPow (abs_nonneg _)
    _ = (polyL1Norm p : ℤ) * (Y : ℤ) ^ d := by
          rw [← Finset.sum_mul]; unfold polyL1Norm; push_cast; rfl

lemma eval_in_support_box {ℓ Y : ℕ} {P : Fin (ℓ + 1) → Polynomial ℤ}
    (hY : 1 ≤ Y) (hDegLe : ∀ i, (P i).natDegree ≤ (P (Fin.last ℓ)).natDegree)
    {x y : ℤ} (hx : x ∈ Finset.Icc (1 : ℤ) ((Y ^ (P (Fin.last ℓ)).natDegree : ℕ) : ℤ))
    (hy : y ∈ Finset.Icc (1 : ℤ) (Y : ℤ)) (i : Fin (ℓ + 1)) :
    let L : ℕ := Y ^ (P (Fin.last ℓ)).natDegree
    x + (P i).eval y ∈ Finset.Icc (-((polyL1Sum P * L : ℕ) : ℤ)) (((polyL1Sum P + 1) * L : ℕ) : ℤ) := by
  intro L
  rcases Finset.mem_Icc.mp hx with ⟨hx1, hxL⟩
  rcases Finset.mem_Icc.mp hy with ⟨hy1, hyY⟩
  have hyAbs : |y| ≤ (Y : ℤ) := abs_le.mpr ⟨by omega, hyY⟩
  have hAbs : |(P i).eval y| ≤ (polyL1Sum P : ℤ) * (L : ℤ) := by
    have h1 := abs_poly_eval_le (P i) hY (hDegLe i) hyAbs
    have h2 : (polyL1Norm (P i) : ℤ) ≤ (polyL1Sum P : ℤ) := by exact_mod_cast polyL1Norm_le_polyL1Sum P i
    have hL0 : (0 : ℤ) ≤ (L : ℤ) := Nat.cast_nonneg L
    have hLeq : ((Y : ℤ) ^ (P (Fin.last ℓ)).natDegree) = (L : ℤ) :=
      (Nat.cast_pow Y (P (Fin.last ℓ)).natDegree).symm
    rw [hLeq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hL0)
  rcases abs_le.mp hAbs with ⟨hLo, hHi⟩
  push_cast
  refine Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩

lemma natDegree_add_real_poly_le {R : Polynomial ℝ} {p : Polynomial ℤ} {D_max : ℕ} (θ : ℝ)
    (hR : R.natDegree ≤ D_max) (hp : p.natDegree ≤ D_max) :
    (R + Polynomial.C θ * p.map (Int.castRingHom ℝ)).natDegree ≤ D_max := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le hR ?_)
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact Polynomial.natDegree_map_le.trans hp

lemma eval_add_real_poly (R : Polynomial ℝ) (p : Polynomial ℤ) (θ : ℝ) (y : ℤ) :
    (R + Polynomial.C θ * p.map (Int.castRingHom ℝ)).eval (y : ℝ) =
      R.eval (y : ℝ) + θ * ((p.eval y : ℤ) : ℝ) := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_map, Polynomial.eval₂_at_intCast, Int.coe_castRingHom, Int.cast_id]

/-! ### 2. Multiplicative Difference Identities & 1D ZMod Parseval Extractor -/

lemma zDelta_mul {M r : ℕ} (k : Fin r → ZMod M) (f g : ZMod M → ℂ) (x : ZMod M) :
    zDelta k (fun z => f z * g z) x = zDelta k f x * zDelta k g x := by
  unfold zDelta
  simp_rw [Peluse.conjPow_mul, Finset.prod_mul_distrib]

lemma zDelta_finset_prod {M r : ℕ} {ι : Type*} (s : Finset ι) (k : Fin r → ZMod M)
    (g : ι → ZMod M → ℂ) (x : ZMod M) :
    zDelta k (fun z => ∏ i ∈ s, g i z) x = ∏ i ∈ s, zDelta k (g i) x := by
  induction s using Finset.induction_on with
  | empty =>
    unfold zDelta
    refine Finset.prod_eq_one fun ω _ => ?_
    simp only [Finset.prod_empty]
    unfold Peluse.conjPow; split_ifs <;> simp
  | @insert a t ha ih =>
    have hFun : (fun z => ∏ i ∈ insert a t, g i z) = fun z => g a z * ∏ i ∈ t, g i z := by
      ext z; exact Finset.prod_insert ha
    rw [hFun, zDelta_mul, ih, Finset.prod_insert ha]

lemma zDelta_const_mul {M r : ℕ} (hr : 1 ≤ r) (k : Fin r → ZMod M) {c : ℂ} (hc : ‖c‖ = 1)
    (g : ZMod M → ℂ) (x : ZMod M) :
    zDelta k (fun z => c * g z) x = zDelta k g x := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hkEq : k = Fin.cons (α := fun _ => ZMod M) (k 0) (Fin.tail k) := by
    ext i; cases i using Fin.cases <;> rfl
  rw [hkEq, zDelta_cons, zDelta_cons]
  have h1 : zDelta1 (k 0) (fun z => c * g z) = zDelta1 (k 0) g := by
    ext z
    unfold zDelta1
    have hUnit : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
    rw [star_mul']
    calc
      c * g z * (star c * star (g (z + k 0))) = (c * star c) * (g z * star (g (z + k 0))) := by ring
      _ = g z * star (g (z + k 0)) := by rw [hUnit, one_mul]
  rw [h1]

lemma zDelta_translate {M r : ℕ} (k : Fin r → ZMod M) (g : ZMod M → ℂ) (c x : ZMod M) :
    zDelta k (fun z => g (z + c)) x = zDelta k g (x + c) := by
  unfold zDelta
  refine Finset.prod_congr rfl fun ω _ => ?_
  congr 2; ring

/-- Reusable 1D `ZMod M` Parseval + Cauchy-Schwarz + `Ω`-pigeonhole frequency extractor. -/
theorem zmod_bilinear_extract_freq {M : ℕ} [NeZero M] {Y : Finset ℤ} (_hY : Y.Nonempty)
    {f₀ f₁ : ZMod M → ℂ} (hf₀ : ∀ x, ‖f₀ x‖ ≤ 1) (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1)
    (phase : ℤ → ℂ) (shift : ℤ → ZMod M)
    {ρ : ℝ} (hρ0 : 0 < ρ)
    (Ω : Finset (ZMod M))
    (hCorr : ρ ≤ ‖(((M : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ y ∈ Y, (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * phase y *
        ∑ x : ZMod M, f₀ x * f₁ (x + shift y)‖)
    (hTail : ∀ a : ZMod M, a ∉ Ω →
      ‖(((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, phase y * zChar M a (shift y)‖ ≤ ρ / 2) :
    Ω.Nonempty ∧
      ∃ a ∈ Ω,
        ρ / (2 * (Ω.card : ℝ)) ≤
          ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ *
            ‖(((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, phase y * zChar M a (shift y)‖ := by
  let G : ZMod M → ℂ := fun a => (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, phase y * zChar M a (shift y)
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hIdentity :
      (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * phase y *
          ∑ x : ZMod M, f₀ x * f₁ (x + shift y) =
        ∑ a : ZMod M, zHat M f₁ a * zHat M f₀ (-a) * G a := by
    have hPerY : ∀ y ∈ Y,
        (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, f₀ x * f₁ (x + shift y) =
          ∑ a : ZMod M, zHat M f₁ a * zHat M f₀ (-a) * zChar M a (shift y) := by
      intro y _
      rw [zInner_eq_sum_zHat M f₀ (fun x => f₁ (x + shift y))]
      refine Finset.sum_bij (fun a _ => -a) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => neg_injective h) (fun a _ => ⟨-a, Finset.mem_univ _, neg_neg a⟩)
        (fun a _ => ?_)
      rw [neg_neg, zHat_translate]; ring
    calc
      (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * phase y *
            ∑ x : ZMod M, f₀ x * f₁ (x + shift y)
          = ∑ y ∈ Y, (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * phase y *
              ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, f₀ x * f₁ (x + shift y)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ y ∈ Y, (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * phase y *
            ∑ a : ZMod M, zHat M f₁ a * zHat M f₀ (-a) * zChar M a (shift y) := by
            refine Finset.sum_congr rfl fun y hy => by rw [hPerY y hy]
      _ = ∑ a : ZMod M, zHat M f₁ a * zHat M f₀ (-a) * G a := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp [G]; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
  have hL2 (h : ZMod M → ℂ) (hh : ∀ x, ‖h x‖ ≤ 1) : ∑ a : ZMod M, ‖zHat M h a‖ ^ 2 ≤ 1 := by
    rw [zParseval]
    calc
      (M : ℝ)⁻¹ * ∑ x : ZMod M, ‖h x‖ ^ 2 ≤ (M : ℝ)⁻¹ * ∑ _x : ZMod M, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.mpr hMPos.le)
        have h1 := hh x; exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (one_pow 2)
      _ = 1 := by simp [Finset.sum_const, inv_mul_cancel₀ hMPos.ne']
  have hCS : ∑ a : ZMod M, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ ≤ 1 := by
    have hNeg : ∑ a : ZMod M, ‖zHat M f₀ (-a)‖ ^ 2 = ∑ a : ZMod M, ‖zHat M f₀ a‖ ^ 2 :=
      Finset.sum_bij (fun a _ => -a) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => neg_injective h) (fun a _ => ⟨-a, Finset.mem_univ _, neg_neg a⟩)
        (fun _ _ => rfl)
    have hSq : (∑ a : ZMod M, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖) ^ 2 ≤
        (∑ a : ZMod M, ‖zHat M f₁ a‖ ^ 2) * (∑ a : ZMod M, ‖zHat M f₀ (-a)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖zHat M f₁ a‖) (fun a => ‖zHat M f₀ (-a)‖)
    have hProd1 : (∑ a : ZMod M, ‖zHat M f₁ a‖ ^ 2) * (∑ a : ZMod M, ‖zHat M f₀ (-a)‖ ^ 2) ≤ 1 := by
      rw [hNeg]
      exact (mul_le_mul (hL2 f₁ hf₁) (hL2 f₀ hf₀) (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hNonneg : 0 ≤ ∑ a : ZMod M, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hRoot := Real.sqrt_le_sqrt (hSq.trans hProd1)
    rwa [Real.sqrt_sq hNonneg, Real.sqrt_one] at hRoot
  have hTotal : ρ ≤ ∑ a : ZMod M, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖ := by
    rw [hIdentity] at hCorr
    refine hCorr.trans ((norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, norm_mul]
  have hSplit :
      ∑ a : ZMod M, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖ =
        (∑ a ∈ Ω, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖) +
          ∑ a ∈ Finset.univ \ Ω, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖ := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Ω)]
  have hTailSum : ∑ a ∈ Finset.univ \ Ω, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖ ≤ ρ / 2 := by
    calc
      ∑ a ∈ Finset.univ \ Ω, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖
          ≤ ∑ a ∈ Finset.univ \ Ω, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * (ρ / 2) := by
            refine Finset.sum_le_sum fun a ha => ?_
            exact mul_le_mul_of_nonneg_left (hTail a (Finset.mem_sdiff.mp ha).2)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ∑ a : ZMod M, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * (ρ / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = (∑ a : ZMod M, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖) * (ρ / 2) := by rw [← Finset.sum_mul]
      _ ≤ 1 * (ρ / 2) := mul_le_mul_of_nonneg_right hCS (by linarith)
      _ = ρ / 2 := one_mul _
  have hHeadSum : ρ / 2 ≤ ∑ a ∈ Ω, ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖ := by linarith
  have hΩNe : Ω.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    rw [hEmp, Finset.sum_empty] at hHeadSum
    linarith
  obtain ⟨a, haΩ, haMax⟩ := Finset.exists_max_image Ω
    (fun a : ZMod M => ‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖) hΩNe
  have hCardPos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩNe.card_pos
  have hMaxBound : ρ / 2 ≤ (Ω.card : ℝ) * (‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖) := by
    calc
      ρ / 2 ≤ ∑ b ∈ Ω, ‖zHat M f₁ b‖ * ‖zHat M f₀ (-b)‖ * ‖G b‖ := hHeadSum
      _ ≤ ∑ _b ∈ Ω, (‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖) := Finset.sum_le_sum haMax
      _ = (Ω.card : ℝ) * (‖zHat M f₁ a‖ * ‖zHat M f₀ (-a)‖ * ‖G a‖) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hΩNe, a, haΩ, ?_⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (Ω.card : ℝ))]
  linarith

/-! ### 3. Weyl Frequency Membership from Polynomial Exponential Sums -/

lemma weyl_freq_mem_of_poly_sum {D_max d M Y : ℕ} [NeZero M] {C₀ B₀ γ : ℝ}
    (hWeyl : ∀ (N : ℕ), 1 ≤ N → ∀ (η : ℝ), 0 < η → η ≤ 1 → ∀ (coeff : ℕ → ℝ),
      η * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        eC (∑ i ∈ Finset.range (D_max + 1), coeff i * (n : ℝ) ^ i)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C₀ * η ^ (-B₀) ∧
        ∀ i ∈ Finset.Icc 1 D_max, Peluse.distInt ((q : ℝ) * coeff i) ≤ C₀ * η ^ (-B₀) / (N : ℝ) ^ i)
    (hY : 1 ≤ Y) (hd1 : 1 ≤ d) (hdD : d ≤ D_max)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {p : Polynomial ℤ} (hpDeg : p.natDegree = d)
    {R : Polynomial ℝ} (hRDeg : R.natDegree ≤ D_max)
    (sgn : ℤ) (a : ZMod M)
    (hSum : γ * (Y : ℝ) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        eC (R.eval (y : ℝ) + (sgn : ℝ) * (((a.val : ℝ) / (M : ℝ)) * ((p.eval y : ℤ) : ℝ)))‖) :
    a ∈ weylFreqSet M (sgn * p.leadingCoeff) (R.coeff d)
      ⌈C₀ * γ ^ (-B₀)⌉₊ (C₀ * γ ^ (-B₀) / (Y : ℝ) ^ d) := by
  let coeff : ℕ → ℝ := fun j => R.coeff j + (sgn : ℝ) * (((a.val : ℝ) / (M : ℝ)) * ((p.coeff j : ℤ) : ℝ))
  have hPhase (y : ℤ) :
      R.eval (y : ℝ) + (sgn : ℝ) * (((a.val : ℝ) / (M : ℝ)) * ((p.eval y : ℤ) : ℝ)) =
        ∑ j ∈ Finset.range (D_max + 1), coeff j * (y : ℝ) ^ j := by
    have hR : R.eval (y : ℝ) = ∑ j ∈ Finset.range (D_max + 1), R.coeff j * (y : ℝ) ^ j :=
      Polynomial.eval_eq_sum_range' (by omega) (y : ℝ)
    have hp : ((p.eval y : ℤ) : ℝ) = ∑ j ∈ Finset.range (D_max + 1), ((p.coeff j : ℤ) : ℝ) * (y : ℝ) ^ j := by
      rw [Polynomial.eval_eq_sum_range' (by omega : p.natDegree < D_max + 1) y]
      push_cast; rfl
    rw [hR, hp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp [coeff]; ring
  have hSum' : γ * (Y : ℝ) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (∑ j ∈ Finset.range (D_max + 1), coeff j * (y : ℝ) ^ j)‖ := by
    simpa only [hPhase] using hSum
  obtain ⟨q, hq1, hqLe, hDist⟩ := hWeyl Y hY γ hγ0 hγ1 coeff hSum'
  unfold weylFreqSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, Nat.le_ceil _ |> fun h => by exact_mod_cast hqLe.trans h⟩, ?_⟩
  have hdMem : d ∈ Finset.Icc 1 D_max := Finset.mem_Icc.mpr ⟨hd1, hdD⟩
  have hDd := hDist d hdMem
  have hCoeffD : coeff d = ((sgn * p.leadingCoeff : ℤ) : ℝ) * ((a.val : ℝ) / (M : ℝ)) + R.coeff d := by
    dsimp [coeff]
    have hLc : p.coeff d = p.leadingCoeff := by rw [← hpDeg]; rfl
    rw [hLc]; push_cast; ring
  rwa [hCoeffD] at hDd

/-! ### 4. Base Slot-Peeling Theorem `E_1` (Zero PET, Pure 1D ZMod Parseval + Weyl) -/

private lemma peel_slot_base_omega_card {C_M L : ℕ} [NeZero (C_M * L)] {C₀ B₀ ρ γ₀ : ℝ} {lc : ℤ}
    (hCM1 : 1 ≤ C_M) (hL1 : 1 ≤ L) (hC₀1 : 1 ≤ C₀) (hB₀1 : 1 ≤ B₀)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hlc : lc ≠ 0) :
    let M : ℕ := C_M * L
    let ρ' : ℝ := ρ / (C_M : ℝ)
    let Q_max : ℕ := ⌈C₀ * (ρ' / 2) ^ (-B₀)⌉₊
    let δ_max : ℝ := C₀ * (ρ' / 2) ^ (-B₀) / (L : ℝ)
    let K_Ω : ℝ := 16 * (C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1) *
      ((C_M : ℝ) * C₀ * (2 * (C_M : ℝ)) ^ B₀ + (C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1) * (lc.natAbs : ℝ) + 1)
    ((weylFreqSet M lc γ₀ Q_max δ_max).card : ℝ) ≤ K_Ω * ρ ^ (-2 * B₀) := by
  intro M ρ' Q_max δ_max K_Ω
  have hLPos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hCMPos : (0 : ℝ) < (C_M : ℝ) := by exact_mod_cast (show 0 < C_M by omega)
  have hρ'0 : 0 < ρ' := by dsimp [ρ']; positivity
  have hQPos : 1 ≤ Q_max := by
    dsimp [Q_max]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hCard := card_weylFreqSet_le M hlc γ₀ hQPos (by dsimp [δ_max]; positivity : 0 ≤ δ_max)
  have hQLe : (Q_max : ℝ) ≤ C₀ * (ρ' / 2) ^ (-B₀) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hρ'Neg : (ρ' / 2) ^ (-B₀) = (2 * (C_M : ℝ)) ^ B₀ * ρ ^ (-B₀) := by
    have hEq : ρ' / 2 = (2 * (C_M : ℝ))⁻¹ * ρ := by dsimp [ρ']; ring
    rw [hEq, Real.mul_rpow (by positivity) hρ0.le, Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity), inv_inv]
  have hρNeg1 : 1 ≤ ρ ^ (-B₀) := by
    rw [Real.rpow_neg hρ0.le, one_le_inv₀ (Real.rpow_pos_of_pos hρ0 B₀)]
    exact Real.rpow_le_one hρ0.le hρ1 (by linarith)
  have hQ_bound : (Q_max : ℝ) ≤ (C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1) * ρ ^ (-B₀) := by
    rw [hρ'Neg] at hQLe; linarith
  have hMδ_bound : (M : ℝ) * δ_max ≤ (C_M : ℝ) * C₀ * (2 * (C_M : ℝ)) ^ B₀ * ρ ^ (-B₀) := by
    dsimp [M, δ_max]; push_cast; rw [hρ'Neg]
    have hEq : (C_M : ℝ) * (L : ℝ) * (C₀ * ((2 * (C_M : ℝ)) ^ B₀ * ρ ^ (-B₀)) / (L : ℝ)) =
        (C_M : ℝ) * C₀ * (2 * (C_M : ℝ)) ^ B₀ * ρ ^ (-B₀) := by field_simp [hLPos.ne']
    exact hEq.le
  have hInner : (M : ℝ) * δ_max + (Q_max : ℝ) * (lc.natAbs : ℝ) + 1 ≤
      ((C_M : ℝ) * C₀ * (2 * (C_M : ℝ)) ^ B₀ + (C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1) * (lc.natAbs : ℝ) + 1) * ρ ^ (-B₀) := by
    have h2 := mul_le_mul_of_nonneg_right hQ_bound (Nat.cast_nonneg lc.natAbs)
    linarith
  have hA_nn : (0 : ℝ) ≤ (M : ℝ) * δ_max + (Q_max : ℝ) * (lc.natAbs : ℝ) + 1 := by
    have h0 : 0 ≤ (M : ℝ) * δ_max := by dsimp [δ_max]; positivity
    have h1 : 0 ≤ (Q_max : ℝ) * (lc.natAbs : ℝ) := by positivity
    linarith
  have hB_nn : (0 : ℝ) ≤ 16 * ((C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1) * ρ ^ (-B₀)) := by
    have h1 : (0 : ℝ) ≤ C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1 := by positivity
    have h2 : (0 : ℝ) ≤ ρ ^ (-B₀) := Real.rpow_nonneg hρ0.le _
    linarith [mul_nonneg h1 h2]
  have hProd : 16 * (Q_max : ℝ) * ((M : ℝ) * δ_max + (Q_max : ℝ) * (lc.natAbs : ℝ) + 1) ≤
      K_Ω * (ρ ^ (-B₀) * ρ ^ (-B₀)) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hQ_bound (by norm_num : (0 : ℝ) ≤ 16)) hInner hA_nn hB_nn
    refine h1.trans_eq ?_; dsimp [K_Ω]; ring
  have hPow2 : ρ ^ (-B₀) * ρ ^ (-B₀) = ρ ^ (-2 * B₀) := by
    rw [← Real.rpow_add hρ0]; congr 1; ring
  rw [hPow2] at hProd
  have hDrop1 : 16 * (Q_max : ℝ) * ((M : ℝ) * δ_max + (Q_max : ℝ) * (lc.natAbs : ℝ)) ≤
      16 * (Q_max : ℝ) * ((M : ℝ) * δ_max + (Q_max : ℝ) * (lc.natAbs : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact hCard.trans (hDrop1.trans hProd)

private lemma peel_slot_base_f0Hat {M C_P L W₀ : ℕ} [NeZero M] (x₀ : ℤ) (f0 : ℤ → ℂ) (a : ZMod M)
    (hW0 : (C_P + 1) * L < W₀) (hWM : W₀ < M) :
    let a₀ : ℤ := -((C_P * L : ℕ) : ℤ)
    let g₀ : ℤ → ℂ := fun n => if n ∈ Finset.Icc (1 : ℤ) (L : ℤ) then f0 (x₀ + n) else 0
    let θ : ℝ := (a.val : ℝ) / (M : ℝ)
    ‖zHat M (periodizeIcc M a₀ W₀ g₀) (-a)‖ =
      (M : ℝ)⁻¹ * ‖∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)), f0 x * eC (θ * (x : ℝ))‖ := by
  intro a₀ g₀ θ
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (NeZero.pos M)
  have hMulEq : (C_P + 1) * L = C_P * L + L := by ring
  unfold zHat; rw [neg_neg]
  have hFilt : ∑ z : ZMod M, periodizeIcc M a₀ W₀ g₀ z * zChar M a z =
      ∑ z ∈ Finset.univ.filter (fun z : ZMod M => C_P * L + 1 ≤ z.val ∧ z.val ≤ (C_P + 1) * L),
        periodizeIcc M a₀ W₀ g₀ z * zChar M a z := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun z _ hzNot => ?_).symm
    have hZero : periodizeIcc M a₀ W₀ g₀ z = 0 := by
      dsimp [periodizeIcc, g₀]
      split_ifs with hlt hmem
      · exfalso; apply hzNot
        rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
        dsimp [a₀] at h1 h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨by omega, by omega⟩⟩
      · rfl
      · rfl
    rw [hZero, zero_mul]
  have hSumEq : ∑ z : ZMod M, periodizeIcc M a₀ W₀ g₀ z * zChar M a z =
      eC (θ * (((C_P * L : ℕ) : ℝ) - (x₀ : ℝ))) *
        ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)), f0 x * eC (θ * (x : ℝ)) := by
    rw [hFilt, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun x _ => ((C_P * L + (x - x₀).toNat : ℕ) : ZMod M)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
      have hNat : (x - x₀).toNat ≤ L ∧ 1 ≤ (x - x₀).toNat := by omega
      have hLtM : C_P * L + (x - x₀).toNat < M := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hLtM]; constructor <;> omega
    · intro x₁ hx₁ x₂ hx₂ hEq
      rcases Finset.mem_Icc.mp hx₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_Icc.mp hx₂ with ⟨h2a, h2b⟩
      have hLt1 : C_P * L + (x₁ - x₀).toNat < M := by omega
      have hLt2 : C_P * L + (x₂ - x₀).toNat < M := by omega
      have hVal := congrArg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt hLt1, ZMod.val_natCast_of_lt hLt2] at hVal; omega
    · intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨h1, h2⟩
      refine ⟨x₀ + ((z.val - C_P * L : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hEqN : C_P * L + (x₀ + ((z.val - C_P * L : ℕ) : ℤ) - x₀).toNat = z.val := by omega
      rw [hEqN, ZMod.natCast_zmod_val]
    · intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
      have hxNat : (x - x₀).toNat ≤ L := by omega
      let m : ℕ := C_P * L + (x - x₀).toNat
      have hmW : m < W₀ := by dsimp [m]; omega
      have hmM : m < M := by omega
      have hValM : (m : ZMod M).val = m := ZMod.val_natCast_of_lt hmM
      have hToZ : (((x - x₀).toNat : ℕ) : ℤ) = x - x₀ := Int.toNat_of_nonneg (by omega)
      have ha0m : a₀ + (m : ℤ) = x - x₀ := by
        dsimp [a₀, m]; rw [hToZ]; ring
      have hf0Eq : periodizeIcc M a₀ W₀ g₀ (m : ZMod M) = f0 x := by
        dsimp [periodizeIcc]; rw [hValM]
        simp only [eq_true hmW, ↓reduceIte, ha0m]
        dsimp [g₀]
        have hMem : x - x₀ ∈ Finset.Icc (1 : ℤ) (L : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp only [eq_true hMem, ↓reduceIte, add_sub_cancel]
      have hToR : (((x - x₀).toNat : ℕ) : ℝ) = (x : ℝ) - (x₀ : ℝ) := by exact_mod_cast hToZ
      have hChEq : zChar M a (m : ZMod M) = eC (θ * (((C_P * L : ℕ) : ℝ) - (x₀ : ℝ))) * eC (θ * (x : ℝ)) := by
        unfold zChar; rw [hValM, ← eC_add]; congr 1
        dsimp [θ, m]; rw [Nat.cast_mul, Nat.cast_add, hToR]; ring
      change eC (θ * (((C_P * L : ℕ) : ℝ) - (x₀ : ℝ))) * (f0 x * eC (θ * (x : ℝ))) =
        periodizeIcc M a₀ W₀ g₀ (m : ZMod M) * zChar M a (m : ZMod M)
      rw [hf0Eq, hChEq]; ring
  rw [hSumEq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hMPos.le), norm_eC, one_mul]

theorem peel_slot_base (hW : WeylPolyInverseHyp) : SlotPeelStatement 1 := by
  intro P D_max _ hP0 hEval0 hDegMono hDegMax
  have hDeg0 : (P 0).natDegree = 0 := by rw [hP0, Polynomial.natDegree_zero]
  have hDeg1Pos : 1 ≤ (P (Fin.last 1)).natDegree := by
    have hLt := hDegMono 0 (Fin.last 1) (by decide)
    omega
  have hDmax1 : 1 ≤ D_max := by omega
  obtain ⟨C₀, B₀, hC₀1, hB₀1, hWeyl⟩ := hW D_max hDmax1
  let d₁ : ℕ := (P (Fin.last 1)).natDegree
  let C_P : ℕ := polyL1Sum P
  have hCP1 : 1 ≤ C_P := polyL1Sum_pos P
  let C_M : ℕ := 4 * C_P + 5
  have hCM1 : 1 ≤ C_M := by dsimp [C_M]; omega
  have hLcNe : (P (Fin.last 1)).leadingCoeff ≠ 0 := by
    intro h0
    have hPzero : P (Fin.last 1) = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    rw [hPzero, Polynomial.natDegree_zero] at hDeg1Pos
    omega
  let K_Ω : ℝ := 16 * (C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1) *
    ((C_M : ℝ) * C₀ * (2 * (C_M : ℝ)) ^ B₀ + (C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1) *
      ((P (Fin.last 1)).leadingCoeff.natAbs : ℝ) + 1)
  have hKΩ1 : 1 ≤ K_Ω := by
    have hP1 : (1 : ℝ) ≤ (2 * (C_M : ℝ)) ^ B₀ :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ 2 * C_M by omega)) (by linarith)
    have hA : (1 : ℝ) ≤ C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1 := by
      have : 1 ≤ C₀ * (2 * (C_M : ℝ)) ^ B₀ := one_le_mul_of_one_le_of_one_le hC₀1 hP1
      linarith
    have hB : (1 : ℝ) ≤ (C_M : ℝ) * C₀ * (2 * (C_M : ℝ)) ^ B₀ +
        (C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1) * ((P (Fin.last 1)).leadingCoeff.natAbs : ℝ) + 1 := by
      have h0 : 0 ≤ (C_M : ℝ) * C₀ * (2 * (C_M : ℝ)) ^ B₀ +
          (C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1) * ((P (Fin.last 1)).leadingCoeff.natAbs : ℝ) := by positivity
      linarith
    dsimp [K_Ω]
    have h16 : (1 : ℝ) ≤ 16 * (C₀ * (2 * (C_M : ℝ)) ^ B₀ + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le h16 hB
  let c_out : ℝ := 1 / (2 * K_Ω)
  let B_out : ℝ := 1 + 2 * B₀
  have hcout0 : 0 < c_out := by dsimp [c_out]; positivity
  have hcout1 : c_out ≤ 1 := by
    dsimp [c_out]; rw [div_le_one (by linarith)]; linarith
  have hBout1 : 1 ≤ B_out := by dsimp [B_out]; linarith
  refine ⟨c_out, B_out, 1, 1, hcout0, hcout1, hBout1, zero_lt_one, le_rfl, ?_⟩
  intro Y hY L R hRDeg x₀ f ρ hρ0 hρ1 hf1 hf0Supp hCorr
  right
  have hL1 : 1 ≤ L := Nat.one_le_pow d₁ Y hY
  have hLPos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  let M : ℕ := C_M * L
  have hM1 : 1 ≤ M := Nat.mul_pos hCM1 hL1
  have : NeZero M := ⟨by omega⟩
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  -- Shift `x' = x - x₀`, embed into `ZMod M` via `periodizeIcc M a₀ W₀`
  let a₀ : ℤ := -((C_P * L : ℕ) : ℤ)
  let W₀ : ℕ := (2 * C_P + 2) * L
  let B_sh : ℕ := C_P * L
  have hPad : W₀ + 2 * B_sh < M := by
    dsimp [W₀, B_sh, M, C_M]; nlinarith
  let g₀ : ℤ → ℂ := fun n => if n ∈ Finset.Icc (1 : ℤ) (L : ℤ) then f 0 (x₀ + n) else 0
  let g₁ : ℤ → ℂ := fun n => if n ∈ Finset.Icc a₀ (a₀ + (W₀ : ℤ) - 1) then f (Fin.last 1) (x₀ + n) else 0
  have hg₀Supp : ∀ n : ℤ, n ∉ Finset.Icc a₀ (a₀ + (W₀ : ℤ) - 1) → g₀ n = 0 := by
    intro n hn; dsimp [g₀]
    split_ifs with hm
    · exfalso; apply hn
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      dsimp [a₀, W₀]
      exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
    · rfl
  have hg₁Supp : ∀ n : ℤ, n ∉ Finset.Icc a₀ (a₀ + (W₀ : ℤ) - 1) → g₁ n = 0 := fun n hn => by
    dsimp [g₁]; simp only [eq_false hn, ↓reduceIte]
  let f₀Per : ZMod M → ℂ := periodizeIcc M a₀ W₀ g₀
  let f₁Per : ZMod M → ℂ := periodizeIcc M a₀ W₀ g₁
  have hf₀Per1 : ∀ z, ‖f₀Per z‖ ≤ 1 := fun z => by
    dsimp [f₀Per, periodizeIcc, g₀]; split_ifs
    · exact hf1 0 _
    · rw [norm_zero]; exact zero_le_one
    · rw [norm_zero]; exact zero_le_one
  have hf₁Per1 : ∀ z, ‖f₁Per z‖ ≤ 1 := fun z => by
    dsimp [f₁Per, periodizeIcc, g₁]; split_ifs
    · exact hf1 (Fin.last 1) _
    · rw [norm_zero]; exact zero_le_one
    · rw [norm_zero]; exact zero_le_one
  have hDegLeAll : ∀ i : Fin 2, (P i).natDegree ≤ d₁ := fun i => by
    fin_cases i
    · dsimp [d₁]; rw [hDeg0]; omega
    · exact le_rfl
  -- Exact zero-wraparound sum match for each `y ∈ [1, Y]`
  have hInnerEq : ∀ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
      ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)), ∏ i : Fin 2, f i (x + (P i).eval y) =
        ∑ z : ZMod M, f₀Per z * f₁Per (z + (((P (Fin.last 1)).eval y : ℤ) : ZMod M)) := by
    intro y hy
    have hProd2 (x : ℤ) : ∏ i : Fin 2, f i (x + (P i).eval y) =
        f 0 x * f (Fin.last 1) (x + (P (Fin.last 1)).eval y) := by
      rw [Fin.prod_univ_two, hP0, Polynomial.eval_zero, add_zero]; rfl
    simp_rw [hProd2]
    have hFilter :
        ∑ z : ZMod M, f₀Per z * f₁Per (z + (((P (Fin.last 1)).eval y : ℤ) : ZMod M)) =
          ∑ z ∈ Finset.univ.filter (fun z : ZMod M => C_P * L + 1 ≤ z.val ∧ z.val ≤ (C_P + 1) * L),
            f₀Per z * f₁Per (z + (((P (Fin.last 1)).eval y : ℤ) : ZMod M)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun z _ hzNot => ?_).symm
      have hZero : f₀Per z = 0 := by
        dsimp [f₀Per, periodizeIcc, g₀]
        split_ifs with hlt hmem
        · exfalso; apply hzNot
          rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
          dsimp [a₀] at h1 h2
          have hMulEq : (C_P + 1) * L = C_P * L + L := by ring
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨by omega, by omega⟩⟩
        · rfl
        · rfl
      rw [hZero, zero_mul]
    rw [hFilter]
    have hW0Gt : (C_P + 1) * L < W₀ := by
      dsimp [W₀]; exact Nat.mul_lt_mul_of_pos_right (by omega) hL1
    have hWMLt : W₀ < M := by
      dsimp [W₀, M, C_M]; exact Nat.mul_lt_mul_of_pos_right (by omega) hL1
    have hMulEq : (C_P + 1) * L = C_P * L + L := by ring
    refine Finset.sum_bij (fun x _ => ((C_P * L + (x - x₀).toNat : ℕ) : ZMod M)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
      have hNat : (x - x₀).toNat ≤ L ∧ 1 ≤ (x - x₀).toNat := by omega
      have hLtM : C_P * L + (x - x₀).toNat < M := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hLtM]
      constructor <;> omega
    · intro x₁ hx₁ x₂ hx₂ hEq
      rcases Finset.mem_Icc.mp hx₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_Icc.mp hx₂ with ⟨h2a, h2b⟩
      have h1Nat : (x₁ - x₀).toNat ≤ L := by omega
      have h2Nat : (x₂ - x₀).toNat ≤ L := by omega
      have hLt1 : C_P * L + (x₁ - x₀).toNat < M := by omega
      have hLt2 : C_P * L + (x₂ - x₀).toNat < M := by omega
      have hVal := congrArg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt hLt1, ZMod.val_natCast_of_lt hLt2] at hVal
      omega
    · intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨h1, h2⟩
      refine ⟨x₀ + ((z.val - C_P * L : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hEqN : C_P * L + (x₀ + ((z.val - C_P * L : ℕ) : ℤ) - x₀).toNat = z.val := by omega
      rw [hEqN, ZMod.natCast_zmod_val]
    · intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
      have hxNat : (x - x₀).toNat ≤ L := by omega
      let m : ℕ := C_P * L + (x - x₀).toNat
      have hmW : m < W₀ := by dsimp [m]; omega
      have hmM : m < M := by omega
      have hValM : (m : ZMod M).val = m := ZMod.val_natCast_of_lt hmM
      have ha0m : a₀ + (m : ℤ) = x - x₀ := by
        dsimp [a₀, m]
        have hTo : ((x - x₀).toNat : ℤ) = x - x₀ := Int.toNat_of_nonneg (by omega)
        rw [hTo]; ring
      have hf0Eq : f₀Per (m : ZMod M) = f 0 x := by
        dsimp [f₀Per, periodizeIcc]
        rw [hValM]; simp only [eq_true hmW, ↓reduceIte, ha0m]
        dsimp [g₀]
        have hMem : x - x₀ ∈ Finset.Icc (1 : ℤ) (L : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp only [eq_true hMem, ↓reduceIte, add_sub_cancel]
      have hPyLeB : |(P (Fin.last 1)).eval y| ≤ (B_sh : ℤ) := by
        rcases Finset.mem_Icc.mp hy with ⟨hy1, hyY⟩
        have h1 := abs_poly_eval_le (P (Fin.last 1)) hY le_rfl (abs_le.mpr ⟨by omega, hyY⟩)
        have h2 : (polyL1Norm (P (Fin.last 1)) : ℤ) ≤ (C_P : ℤ) := by
          exact_mod_cast polyL1Norm_le_polyL1Sum P (Fin.last 1)
        have hLeq : (Y : ℤ) ^ d₁ = (L : ℤ) := (Nat.cast_pow Y d₁).symm
        rw [hLeq] at h1
        have hB : (B_sh : ℤ) = (C_P : ℤ) * (L : ℤ) := Nat.cast_mul C_P L
        rw [hB]; exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg L))
      have hAbsPy : |(P (Fin.last 1)).eval y| ≤ ((2 * B_sh : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith [hPyLeB, Nat.cast_nonneg (α := ℤ) B_sh]
      have hf1Eq : f₁Per ((m : ZMod M) + (((P (Fin.last 1)).eval y : ℤ) : ZMod M)) =
          f (Fin.last 1) (x + (P (Fin.last 1)).eval y) := by
        have hBoxSub : x - x₀ + (P (Fin.last 1)).eval y ∈ Finset.Icc a₀ (a₀ + (W₀ : ℤ) - 1) := by
          rcases abs_le.mp hPyLeB with ⟨hp1, hp2⟩
          have hL1Z : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL1
          have ha0Eq : a₀ = -(B_sh : ℤ) := rfl
          have hW0Eq : (W₀ : ℤ) = 2 * (B_sh : ℤ) + 2 * (L : ℤ) := by
            dsimp [W₀, B_sh]; ring
          exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
        change periodizeIcc M a₀ W₀ g₁ ((m : ZMod M) + (((P (Fin.last 1)).eval y : ℤ) : ZMod M)) =
          f (Fin.last 1) (x + (P (Fin.last 1)).eval y)
        rw [periodizeIcc_add_int hg₁Supp hPad hmW hAbsPy, ha0m]
        dsimp only [g₁]
        split_ifs; congr 1; ring
      change f 0 x * f (Fin.last 1) (x + (P (Fin.last 1)).eval y) =
        f₀Per (m : ZMod M) * f₁Per ((m : ZMod M) + (((P (Fin.last 1)).eval y : ℤ) : ZMod M))
      rw [hf0Eq, hf1Eq]
  -- Apply `zmod_bilinear_extract_freq` with `ρ' := ρ / C_M` and `Ω := weylFreqSet`
  let ρ' : ℝ := ρ / (C_M : ℝ)
  have hρ'0 : 0 < ρ' := by dsimp [ρ']; positivity
  have hρ'1 : ρ' ≤ 1 := by
    dsimp [ρ']; rw [div_le_one (by positivity)]
    have hCM1R : (1 : ℝ) ≤ (C_M : ℝ) := by exact_mod_cast hCM1
    linarith
  let Q_max : ℕ := ⌈C₀ * (ρ' / 2) ^ (-B₀)⌉₊
  let δ_max : ℝ := C₀ * (ρ' / 2) ^ (-B₀) / (L : ℝ)
  let Ω : Finset (ZMod M) := weylFreqSet M ((P (Fin.last 1)).leadingCoeff) (R.coeff d₁) Q_max δ_max
  have hYNe : (Finset.Icc (1 : ℤ) (Y : ℤ)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hY⟩⟩
  have hYCard : ((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ) = (Y : ℝ) := by
    have : (Finset.Icc (1 : ℤ) (Y : ℤ)).card = Y := by rw [Int.card_Icc]; omega
    exact_mod_cast this
  have hCorrZMod :
      ρ' ≤ ‖(((M : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          ((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) * eC (R.eval (y : ℝ)) *
            ∑ z : ZMod M, f₀Per z * f₁Per (z + (((P (Fin.last 1)).eval y : ℤ) : ZMod M))‖ := by
    have hEqSum :
        (((M : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              ((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) * eC (R.eval (y : ℝ)) *
                ∑ z : ZMod M, f₀Per z * f₁Per (z + (((P (Fin.last 1)).eval y : ℤ) : ZMod M)) =
          ((((M : ℝ) * (Y : ℝ))⁻¹ : ℝ) : ℂ) *
            ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
              eC (R.eval (y : ℝ)) *
                ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)), ∏ i : Fin 2, f i (x + (P i).eval y) := by
      rw [hYCard, mul_inv, Complex.ofReal_mul, mul_assoc]
      refine congrArg ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hInnerEq y hy]; ring
    rw [hEqSum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hCorr (by positivity : (0 : ℝ) ≤ ((M : ℝ) * (Y : ℝ))⁻¹)
    refine le_trans ?_ h1
    dsimp [ρ', M]; push_cast
    field_simp [hLPos.ne', hYPos.ne', (show (C_M : ℝ) ≠ 0 by positivity)]
    exact le_rfl
  have hTail : ∀ a : ZMod M, a ∉ Ω →
      ‖((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
          zChar M a (((P (Fin.last 1)).eval y : ℤ) : ZMod M)‖ ≤ ρ' / 2 := by
    intro a haNot
    by_contra hGt
    rw [not_le] at hGt
    have hSumGe : (ρ' / 2) * (Y : ℝ) ≤
        ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          eC (R.eval (y : ℝ) + ((1 : ℤ) : ℝ) * (((a.val : ℝ) / (M : ℝ)) * (((P (Fin.last 1)).eval y : ℤ) : ℝ)))‖ := by
      rw [hYCard, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hYPos.le)] at hGt
      have h2 : (ρ' / 2) * (Y : ℝ) ≤ ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
          eC (R.eval (y : ℝ)) * zChar M a (((P (Fin.last 1)).eval y : ℤ) : ZMod M)‖ := by
        have h3 := (lt_div_iff₀ hYPos).mp (by rwa [← div_eq_inv_mul] at hGt)
        exact h3.le
      refine h2.trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun y _ => ?_
      rw [zChar_intCast_right, ← eC_add]; congr 1; push_cast; ring
    have hMem := weyl_freq_mem_of_poly_sum hWeyl hY hDeg1Pos hDegMax (by linarith) (by linarith)
      (rfl : (P (Fin.last 1)).natDegree = d₁) hRDeg 1 a hSumGe
    have hEqL : (Y : ℝ) ^ d₁ = (L : ℝ) := (Nat.cast_pow Y d₁).symm
    rw [one_mul, hEqL] at hMem
    exact haNot hMem
  obtain ⟨hΩNe, a, _, haLo⟩ := zmod_bilinear_extract_freq hYNe hf₀Per1 hf₁Per1
    (fun y => eC (R.eval (y : ℝ))) (fun y => (((P (Fin.last 1)).eval y : ℤ) : ZMod M))
    hρ'0 Ω hCorrZMod hTail
  -- Bound `Ω.card ≤ K_Ω * ρ ^ (-2 * B₀)` via `peel_slot_base_omega_card`!
  have hΩCard : (Ω.card : ℝ) ≤ K_Ω * ρ ^ (-2 * B₀) :=
    peel_slot_base_omega_card (C_M := C_M) (L := L) (γ₀ := R.coeff d₁) hCM1 hL1 hC₀1 hB₀1 hρ0 hρ1 hLcNe
  -- Convert `a` into `θ := (a.val : ℝ) / (M : ℝ)`!
  refine ⟨(a.val : ℝ) / (M : ℝ), ?_⟩
  let θ : ℝ := (a.val : ℝ) / (M : ℝ)
  have hHat1Le : ‖zHat M f₁Per a‖ ≤ 1 := norm_zHat_le_one M hf₁Per1 a
  have hDropF1 : ρ' / (2 * (Ω.card : ℝ)) ≤
      ‖zHat M f₀Per (-a)‖ *
        ‖((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
            zChar M a (((P (Fin.last 1)).eval y : ℤ) : ZMod M)‖ := by
    refine haLo.trans ?_
    have hN1 : 0 ≤ ‖zHat M f₀Per (-a)‖ := norm_nonneg _
    have hN2 : 0 ≤ ‖((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
          zChar M a (((P (Fin.last 1)).eval y : ℤ) : ZMod M)‖ := norm_nonneg _
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHat1Le hN1) hN2
    rwa [one_mul] at h1
  -- Unfold `zHat M f₀Per (-a)` and `G a` back to the target sum!
  have hUnfold :
      ‖zHat M f₀Per (-a)‖ *
          ‖((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
              zChar M a (((P (Fin.last 1)).eval y : ℤ) : ZMod M)‖ =
        ((M : ℝ) * (Y : ℝ))⁻¹ *
          ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            eC (R.eval (y : ℝ) + θ * (((P (Fin.last 1)).eval y : ℤ) : ℝ)) *
              ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
                ∏ i : Fin 1, (if i.val = 0 then f 0 (x + (P i.castSucc).eval y) *
                  eC (θ * ((x + (P i.castSucc).eval y : ℤ) : ℝ)) else f i.castSucc (x + (P i.castSucc).eval y))‖ := by
    have hF0Hat :
        ‖zHat M f₀Per (-a)‖ =
          (M : ℝ)⁻¹ * ‖∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)), f 0 x * eC (θ * (x : ℝ))‖ :=
      peel_slot_base_f0Hat x₀ (f 0) a
        (by dsimp [W₀]; exact Nat.mul_lt_mul_of_pos_right (by omega) hL1)
        (by dsimp [W₀, M, C_M]; exact Nat.mul_lt_mul_of_pos_right (by omega) hL1)
    have hGHat :
        ‖((((Finset.Icc (1 : ℤ) (Y : ℤ)).card : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
              zChar M a (((P (Fin.last 1)).eval y : ℤ) : ZMod M)‖ =
          (Y : ℝ)⁻¹ * ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            eC (R.eval (y : ℝ) + θ * (((P (Fin.last 1)).eval y : ℤ) : ℝ))‖ := by
      rw [hYCard, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hYPos.le)]
      congr 2; refine Finset.sum_congr rfl fun y _ => ?_
      rw [zChar_intCast_right, ← eC_add]; congr 1; dsimp [θ]; ring
    have hProd1 (y : ℤ) (x : ℤ) :
        ∏ i : Fin 1, (if i.val = 0 then f 0 (x + (P i.castSucc).eval y) *
          eC (θ * ((x + (P i.castSucc).eval y : ℤ) : ℝ)) else f i.castSucc (x + (P i.castSucc).eval y)) =
        f 0 x * eC (θ * (x : ℝ)) := by
      rw [Fin.prod_univ_one]
      have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      simp only [Fin.val_zero, ↓reduceIte, h0, hP0, Polynomial.eval_zero, add_zero]
    simp_rw [hProd1]
    rw [hF0Hat, hGHat, ← Finset.sum_mul, norm_mul, mul_inv]
    ring
  rw [hUnfold] at hDropF1
  have hFinalMul := mul_le_mul_of_nonneg_left hDropF1 (by positivity : (0 : ℝ) ≤ (M : ℝ) * (Y : ℝ))
  have hCancel : (M : ℝ) * (Y : ℝ) * (((M : ℝ) * (Y : ℝ))⁻¹ *
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        eC (R.eval (y : ℝ) + θ * (((P (Fin.last 1)).eval y : ℤ) : ℝ)) *
          ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
            ∏ i : Fin 1, (if i.val = 0 then f 0 (x + (P i.castSucc).eval y) *
              eC (θ * ((x + (P i.castSucc).eval y : ℤ) : ℝ)) else f i.castSucc (x + (P i.castSucc).eval y))‖) =
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        eC (R.eval (y : ℝ) + θ * (((P (Fin.last 1)).eval y : ℤ) : ℝ)) *
          ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)),
            ∏ i : Fin 1, (if i.val = 0 then f 0 (x + (P i.castSucc).eval y) *
              eC (θ * ((x + (P i.castSucc).eval y : ℤ) : ℝ)) else f i.castSucc (x + (P i.castSucc).eval y))‖ := by
    field_simp [hMPos.ne', hYPos.ne']
  rw [hCancel] at hFinalMul
  refine le_trans ?_ hFinalMul
  have hCardPos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩNe.card_pos
  have hRatio : c_out * ρ ^ B_out * ((L : ℝ) * (Y : ℝ)) ≤ (M : ℝ) * (Y : ℝ) * (ρ' / (2 * (Ω.card : ℝ))) := by
    have hLHS_eq : (M : ℝ) * (Y : ℝ) * (ρ' / (2 * (Ω.card : ℝ))) =
        (ρ / (2 * (Ω.card : ℝ))) * ((L : ℝ) * (Y : ℝ)) := by
      dsimp [M, ρ']; push_cast
      field_simp [(show (C_M : ℝ) ≠ 0 by positivity), hCardPos.ne']
    rw [hLHS_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hPowEq : ρ / (2 * (K_Ω * ρ ^ (-2 * B₀))) = c_out * ρ ^ B_out := by
      dsimp [c_out, B_out]
      have h1 : ρ / ρ ^ (-2 * B₀) = ρ ^ (1 + 2 * B₀) := by
        calc
          ρ / ρ ^ (-2 * B₀) = ρ ^ (1 : ℝ) / ρ ^ (-2 * B₀) := by rw [Real.rpow_one]
          _ = ρ ^ (1 - (-2 * B₀)) := (Real.rpow_sub hρ0 1 (-2 * B₀)).symm
          _ = ρ ^ (1 + 2 * B₀) := by congr 1; ring
      have hKne : K_Ω ≠ 0 := by linarith
      have hPne : ρ ^ (-2 * B₀) ≠ 0 := (Real.rpow_pos_of_pos hρ0 _).ne'
      rw [← h1]; field_simp [hKne, hPne]
    rw [← hPowEq]
    exact div_le_div_of_nonneg_left hρ0.le (by positivity) (mul_le_mul_of_nonneg_left hΩCard (by norm_num))
  exact hRatio

/-! ### 5. Downward Multi-Slot Peeling to 1D Weyl Sums -/

/-- Partitioning `[x₀ + 1, x₀ + L_big]` (`L_big ≥ L_blk`) into ceiling-many `L_blk`-blocks
preserves a good block with factor `1 / 2`. -/
lemma exists_good_subblock {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℤ) (hP0 : P 0 = 0)
    {Y L_big L_blk : ℕ} (hLblk : 1 ≤ L_blk) (hLe : L_blk ≤ L_big)
    (R : Polynomial ℝ) (x₀ : ℤ) (f : Fin (ℓ + 1) → ℤ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hCorr : ρ * ((L_big : ℝ) * (Y : ℝ)) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
        ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L_big : ℤ)), ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖) :
    ∃ (x₁ : ℤ) (f₁ : Fin (ℓ + 1) → ℤ → ℂ),
      (∀ i n, ‖f₁ i n‖ ≤ ‖f i n‖) ∧
      (∀ n : ℤ, n ∉ Finset.Icc (x₁ + 1) (x₁ + (L_blk : ℤ)) → f₁ 0 n = 0) ∧
      (∀ i : Fin (ℓ + 1), i ≠ 0 → f₁ i = f i) ∧
      (ρ / 2) * ((L_blk : ℝ) * (Y : ℝ)) ≤
        ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
          ∑ x ∈ Finset.Icc (x₁ + 1) (x₁ + (L_blk : ℤ)), ∏ i : Fin (ℓ + 1), f₁ i (x + (P i).eval y)‖ := by
  let B : ℕ := (L_big + L_blk - 1) / L_blk
  have hB1 : 1 ≤ B := by
    dsimp [B]; exact Nat.div_pos (by omega) hLblk
  have hBL_ge : L_big ≤ B * L_blk := by
    dsimp [B]
    have hDiv := Nat.div_add_mod (L_big + L_blk - 1) L_blk
    have hMod := Nat.mod_lt (L_big + L_blk - 1) hLblk
    rw [Nat.mul_comm] at hDiv
    omega
  have hBL_le : B * L_blk ≤ 2 * L_big := by
    dsimp [B]
    have hDiv := Nat.div_mul_le_self (L_big + L_blk - 1) L_blk
    omega
  let xBlk (t : ℕ) : ℤ := x₀ + (t : ℤ) * (L_blk : ℤ)
  let fBlk (t : ℕ) : Fin (ℓ + 1) → ℤ → ℂ := fun i n =>
    if i = 0 then
      if n ∈ Finset.Icc (xBlk t + 1) (xBlk t + (L_blk : ℤ)) ∧ n ≤ x₀ + (L_big : ℤ) then f 0 n else 0
    else f i n
  have hSplitX (y : ℤ) :
      ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L_big : ℤ)), ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y) =
        ∑ t ∈ Finset.range B, ∑ x ∈ Finset.Icc (xBlk t + 1) (xBlk t + (L_blk : ℤ)),
          ∏ i : Fin (ℓ + 1), fBlk t i (x + (P i).eval y) := by
    let blk (t : ℕ) : Finset ℤ := Finset.Icc (xBlk t + 1) (xBlk t + (L_blk : ℤ))
    have hTerm (t : ℕ) (x : ℤ) (hx : x ∈ blk t) :
        ∏ i : Fin (ℓ + 1), fBlk t i (x + (P i).eval y) =
          if x ≤ x₀ + (L_big : ℤ) then ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y) else 0 := by
      by_cases hle : x ≤ x₀ + (L_big : ℤ)
      · simp only [eq_true hle, ↓reduceIte]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [fBlk]
        by_cases hi0 : i = 0
        · subst hi0
          dsimp [blk] at hx
          simp only [↓reduceIte, hP0, Polynomial.eval_zero, add_zero, eq_true hx, eq_true hle, and_self]
        · simp only [eq_false hi0, ↓reduceIte]
      · simp only [eq_false hle, ↓reduceIte]
        refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (ℓ + 1))) ?_
        dsimp [fBlk]; simp only [↓reduceIte, hP0, Polynomial.eval_zero, add_zero, eq_false hle, and_false, ↓reduceIte]
    have hDisj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) blk := by
      intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
      rcases Finset.mem_Icc.mp hx₁ with ⟨a₁, b₁⟩
      rcases Finset.mem_Icc.mp hx₂ with ⟨a₂, b₂⟩
      dsimp [xBlk] at a₁ b₁ a₂ b₂
      have hL0 : (0 : ℤ) < (L_blk : ℤ) := by exact_mod_cast (show 0 < L_blk by omega)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((t₁ : ℤ) + 1) * (L_blk : ℤ) ≤ (t₂ : ℤ) * (L_blk : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) hL0.le
        nlinarith
      · have : ((t₂ : ℤ) + 1) * (L_blk : ℤ) ≤ (t₁ : ℤ) * (L_blk : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) hL0.le
        nlinarith
    have hUnion : (Finset.range B).biUnion blk = Finset.Icc (x₀ + 1) (x₀ + ((B * L_blk : ℕ) : ℤ)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, blk, xBlk]
      constructor
      · rintro ⟨t, ht, h1, h2⟩
        have h1Le : (t + 1) * L_blk ≤ B * L_blk := Nat.mul_le_mul_right L_blk (by omega)
        have h1Z : ((t : ℤ) + 1) * (L_blk : ℤ) ≤ ((B * L_blk : ℕ) : ℤ) := by exact_mod_cast h1Le
        have h0Z : (0 : ℤ) ≤ (t : ℤ) * (L_blk : ℤ) := by positivity
        exact ⟨by omega, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        let d : ℕ := (x - x₀ - 1).toNat
        have hdEq : (d : ℤ) = x - x₀ - 1 := Int.toNat_of_nonneg (by omega)
        have hdLt : d < B * L_blk := by
          have : (d : ℤ) < ((B * L_blk : ℕ) : ℤ) := by omega
          exact_mod_cast this
        let t : ℕ := d / L_blk
        have htLt : t < B := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hDivMod := Nat.div_add_mod d L_blk
        have hModLt := Nat.mod_lt d hLblk
        have hLo : (t : ℤ) * (L_blk : ℤ) ≤ (d : ℤ) := by
          have : t * L_blk ≤ d := Nat.div_mul_le_self d L_blk
          exact_mod_cast this
        have hHi : (d : ℤ) < (t : ℤ) * (L_blk : ℤ) + (L_blk : ℤ) := by
          have : d < t * L_blk + L_blk := by dsimp [t]; rw [Nat.mul_comm] at hDivMod; omega
          exact_mod_cast this
        refine ⟨t, htLt, by omega, by omega⟩
    have hRHS : ∑ t ∈ Finset.range B, ∑ x ∈ blk t, ∏ i : Fin (ℓ + 1), fBlk t i (x + (P i).eval y) =
        ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + ((B * L_blk : ℕ) : ℤ)),
          if x ≤ x₀ + (L_big : ℤ) then ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y) else 0 := by
      have h1 : ∑ t ∈ Finset.range B, ∑ x ∈ blk t, ∏ i : Fin (ℓ + 1), fBlk t i (x + (P i).eval y) =
          ∑ t ∈ Finset.range B, ∑ x ∈ blk t,
            if x ≤ x₀ + (L_big : ℤ) then ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y) else 0 :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x hx => hTerm t x hx
      rw [h1, ← Finset.sum_biUnion hDisj, hUnion]
    rw [hRHS]
    have hSub : Finset.Icc (x₀ + 1) (x₀ + (L_big : ℤ)) ⊆ Finset.Icc (x₀ + 1) (x₀ + ((B * L_blk : ℕ) : ℤ)) := by
      intro x hx; rcases Finset.mem_Icc.mp hx with ⟨a1, a2⟩
      have hBLZ : (L_big : ℤ) ≤ ((B * L_blk : ℕ) : ℤ) := by exact_mod_cast hBL_ge
      exact Finset.mem_Icc.mpr ⟨a1, by omega⟩
    rw [← Finset.sum_subset hSub]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hle := (Finset.mem_Icc.mp hx).2
      simp only [eq_true hle, ↓reduceIte]
    · intro x hx hxNot
      have hNotLe : ¬ (x ≤ x₀ + (L_big : ℤ)) := fun hle =>
        hxNot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, hle⟩)
      simp only [eq_false hNotLe, ↓reduceIte]
  have hTri : ρ * ((L_big : ℝ) * (Y : ℝ)) ≤
      ∑ t ∈ Finset.range B, ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
        ∑ x ∈ Finset.Icc (xBlk t + 1) (xBlk t + (L_blk : ℤ)), ∏ i : Fin (ℓ + 1), fBlk t i (x + (P i).eval y)‖ := by
    have hSwap :
        ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
            ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L_big : ℤ)), ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y) =
          ∑ t ∈ Finset.range B, ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
            ∑ x ∈ Finset.Icc (xBlk t + 1) (xBlk t + (L_blk : ℤ)), ∏ i : Fin (ℓ + 1), fBlk t i (x + (P i).eval y) := by
      simp_rw [hSplitX, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hSwap] at hCorr
    exact hCorr.trans (norm_sum_le _ _)
  have hBNe : (Finset.range B).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨t, _, htMax⟩ := Finset.exists_max_image (Finset.range B)
    (fun t => ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
      ∑ x ∈ Finset.Icc (xBlk t + 1) (xBlk t + (L_blk : ℤ)), ∏ i : Fin (ℓ + 1), fBlk t i (x + (P i).eval y)‖) hBNe
  refine ⟨xBlk t, fBlk t, ?_, ?_, ?_, ?_⟩
  · intro i n; dsimp [fBlk]; split_ifs with hi _
    · subst hi; exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  · intro n hn; dsimp [fBlk]; simp only [↓reduceIte, eq_false hn, false_and, ↓reduceIte]
  · intro i hi; ext n; dsimp [fBlk]; simp only [eq_false hi, ↓reduceIte]
  · have hSumLe : ρ * ((L_big : ℝ) * (Y : ℝ)) ≤
        (B : ℝ) * ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
          ∑ x ∈ Finset.Icc (xBlk t + 1) (xBlk t + (L_blk : ℤ)), ∏ i : Fin (ℓ + 1), fBlk t i (x + (P i).eval y)‖ := by
      calc
        ρ * ((L_big : ℝ) * (Y : ℝ)) ≤ _ := hTri
        _ ≤ ∑ _u ∈ Finset.range B, ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
              ∑ x ∈ Finset.Icc (xBlk t + 1) (xBlk t + (L_blk : ℤ)), ∏ i : Fin (ℓ + 1), fBlk t i (x + (P i).eval y)‖ :=
            Finset.sum_le_sum htMax
        _ = (B : ℝ) * _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hBLR : (B : ℝ) * (L_blk : ℝ) ≤ 2 * (L_big : ℝ) := by exact_mod_cast hBL_le
    have hBPos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hGe : (B : ℝ) * ((ρ / 2) * ((L_blk : ℝ) * (Y : ℝ))) ≤ ρ * ((L_big : ℝ) * (Y : ℝ)) := by
      have h1 : (B : ℝ) * ((ρ / 2) * ((L_blk : ℝ) * (Y : ℝ))) =
          ((B : ℝ) * (L_blk : ℝ)) * (ρ / 2 * (Y : ℝ)) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hBLR (by positivity : (0 : ℝ) ≤ ρ / 2 * (Y : ℝ))
      linarith
    exact le_of_mul_le_mul_left (hGe.trans hSumLe) hBPos

/-- Downward multi-slot peeling from `ℓ` (`1 ≤ ℓ`) down to a pure 1D Weyl exponential sum,
adding only polynomial phases of degree `≤ deg(P (Fin.last ℓ))`. -/
theorem peel_down_to_weyl {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hPeel : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ → SlotPeelStatement m)
    (P : Fin (ℓ + 1) → Polynomial ℤ) (D_max : ℕ)
    (hP0 : P 0 = 0) (hEval0 : ∀ i, (P i).eval 0 = 0)
    (hDegMono : ∀ i j : Fin (ℓ + 1), i < j → (P i).natDegree < (P j).natDegree)
    (hDegMax : (P (Fin.last ℓ)).natDegree ≤ D_max) :
    ∃ (c B c₀ : ℝ) (Y₀ : ℕ),
      0 < c ∧ c ≤ 1 ∧ 1 ≤ B ∧ 0 < c₀ ∧ 1 ≤ Y₀ ∧
      ∀ (Y L_big : ℕ), Y₀ ≤ Y → Y ^ (P (Fin.last ℓ)).natDegree ≤ L_big →
        ∀ (R : Polynomial ℝ), R.natDegree ≤ D_max →
        ∀ (x₀ : ℤ) (f : Fin (ℓ + 1) → ℤ → ℂ) (ρ : ℝ),
          0 < ρ → ρ ≤ 1 →
          (∀ i n, ‖f i n‖ ≤ 1) →
          (∀ n : ℤ, n ∉ Finset.Icc (x₀ + 1) (x₀ + (L_big : ℤ)) → f 0 n = 0) →
          ρ * ((L_big : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ)) *
              ∑ x ∈ Finset.Icc (x₀ + 1) (x₀ + (L_big : ℤ)), ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ →
          ρ ≤ (Y : ℝ) ^ (-c₀) ∨
            ∃ θ : Fin ℓ → ℝ,
              c * ρ ^ B * (Y : ℝ) ≤
                ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                  eC (R.eval (y : ℝ) + ∑ i : Fin ℓ, θ i * (((P i.succ).eval y : ℤ) : ℝ))‖ := by
  induction ℓ with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨c₁, B₁, c₀₁, Y₀₁, hc₁0, hc₁1, hB₁1, hc₀₁0, hY₀₁1, hStep1⟩ :=
        hPeel 1 le_rfl le_rfl P D_max le_rfl hP0 hEval0 hDegMono hDegMax
      let c_out : ℝ := c₁ / (2 : ℝ) ^ B₁
      let c₀_out : ℝ := c₀₁ / 2
      let Y₀_out : ℕ := max Y₀₁ (⌈(2 : ℝ) ^ (2 / c₀₁)⌉₊ + 2)
      have hcout0 : 0 < c_out := by dsimp [c_out]; positivity
      have hcout1 : c_out ≤ 1 := by
        dsimp [c_out]; rw [div_le_one (by positivity)]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B₁ := Real.one_le_rpow (by norm_num) (by linarith)
        linarith
      refine ⟨c_out, B₁, c₀_out, Y₀_out, hcout0, hcout1, hB₁1, by dsimp [c₀_out]; positivity,
        le_trans hY₀₁1 (le_max_left _ _), ?_⟩
      intro Y L_big hY hLbig R hRDeg x₀ f ρ hρ0 hρ1 hf1 _ hCorr
      have hYY₀ : Y₀₁ ≤ Y := (le_max_left _ _).trans hY
      have hY1 : 1 ≤ Y := le_trans hY₀₁1 hYY₀
      let L₁ : ℕ := Y ^ (P (Fin.last 1)).natDegree
      have hL₁1 : 1 ≤ L₁ := Nat.one_le_pow _ Y hY1
      obtain ⟨x₁, f₁, hf₁Le, hf₁0Supp, _, hBlkCorr⟩ :=
        exists_good_subblock P hP0 hL₁1 hLbig R x₀ f hρ0 hCorr
      have hf₁1 : ∀ i n, ‖f₁ i n‖ ≤ 1 := fun i n => (hf₁Le i n).trans (hf1 i n)
      rcases hStep1 Y hYY₀ R hRDeg x₁ f₁ (ρ / 2) (by linarith) (by linarith) hf₁1 hf₁0Supp hBlkCorr with
        hSmall | ⟨θ, hPeel1⟩
      · left
        have hYGe2 : (2 : ℝ) ^ (2 / c₀₁) ≤ (Y : ℝ) := by
          have h1 : ⌈(2 : ℝ) ^ (2 / c₀₁)⌉₊ ≤ Y := by
            have := (le_max_right Y₀₁ (⌈(2 : ℝ) ^ (2 / c₀₁)⌉₊ + 2)).trans hY; omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
        have h2Le : (2 : ℝ) ≤ (Y : ℝ) ^ (c₀₁ / 2) := by
          have h1 := Real.rpow_le_rpow (by positivity) hYGe2 (by positivity : (0 : ℝ) ≤ c₀₁ / 2)
          rw [← Real.rpow_mul (by norm_num), show (2 / c₀₁) * (c₀₁ / 2) = 1 by field_simp [hc₀₁0.ne'],
            Real.rpow_one] at h1
          exact h1
        have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
        calc
          ρ = 2 * (ρ / 2) := by ring
          _ ≤ (Y : ℝ) ^ (c₀₁ / 2) * (Y : ℝ) ^ (-c₀₁) :=
                mul_le_mul h2Le hSmall (by linarith) (by positivity)
          _ = (Y : ℝ) ^ (-c₀_out) := by
                rw [← Real.rpow_add hYPos]; congr 1; dsimp [c₀_out]; ring
      · right
        refine ⟨fun _ => θ, ?_⟩
        have hL₁Pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (show 0 < L₁ by omega)
        have hProd1 (y : ℤ) (x : ℤ) :
            ∏ i : Fin 1, (if i.val = 0 then f₁ 0 (x + (P i.castSucc).eval y) *
              eC (θ * ((x + (P i.castSucc).eval y : ℤ) : ℝ)) else f₁ i.castSucc (x + (P i.castSucc).eval y)) =
            f₁ 0 x * eC (θ * (x : ℝ)) := by
          rw [Fin.prod_univ_one]
          have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
          simp only [Fin.val_zero, ↓reduceIte, h0, hP0, Polynomial.eval_zero, add_zero]
        simp_rw [hProd1] at hPeel1
        rw [← Finset.sum_mul, norm_mul] at hPeel1
        have hXLe : ‖∑ x ∈ Finset.Icc (x₁ + 1) (x₁ + (L₁ : ℤ)), f₁ 0 x * eC (θ * (x : ℝ))‖ ≤ (L₁ : ℝ) := by
          calc
            ‖∑ x ∈ Finset.Icc (x₁ + 1) (x₁ + (L₁ : ℤ)), f₁ 0 x * eC (θ * (x : ℝ))‖
                ≤ ∑ x ∈ Finset.Icc (x₁ + 1) (x₁ + (L₁ : ℤ)), ‖f₁ 0 x * eC (θ * (x : ℝ))‖ := norm_sum_le _ _
            _ ≤ ∑ _x ∈ Finset.Icc (x₁ + 1) (x₁ + (L₁ : ℤ)), (1 : ℝ) :=
                  Finset.sum_le_sum fun x _ => by rw [norm_mul, norm_eC, mul_one]; exact hf₁1 0 x
            _ = (L₁ : ℝ) := by
                  simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
                  exact_mod_cast (show (x₁ + (L₁ : ℤ) + 1 - (x₁ + 1)).toNat = L₁ by omega)
        have hBound : c₁ * (ρ / 2) ^ B₁ * ((L₁ : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R.eval (y : ℝ) + θ * (((P (Fin.last 1)).eval y : ℤ) : ℝ))‖ * (L₁ : ℝ) :=
          hPeel1.trans (mul_le_mul_of_nonneg_left hXLe (norm_nonneg _))
        have hEq1 : c_out * ρ ^ B₁ * (Y : ℝ) * (L₁ : ℝ) = c₁ * (ρ / 2) ^ B₁ * ((L₁ : ℝ) * (Y : ℝ)) := by
          dsimp [c_out]
          rw [Real.div_rpow hρ0.le (by norm_num)]
          ring
        have hSumEq : ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            eC (R.eval (y : ℝ) + ∑ i : Fin 1, (fun _ : Fin 1 => θ) i * (((P i.succ).eval y : ℤ) : ℝ)) =
          ∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
            eC (R.eval (y : ℝ) + θ * (((P (Fin.last 1)).eval y : ℤ) : ℝ)) := by
          refine Finset.sum_congr rfl fun y _ => by rw [Fin.sum_univ_one]; rfl
        rw [hSumEq]
        exact le_of_mul_le_mul_right (by linarith) hL₁Pos
    · -- Inductive step `m ≥ 1`: peel top slot `m + 1`, then invoke `ih` on `P_sub` (`m` slots)!
      have hm1 : 1 ≤ m := by omega
      let P_sub : Fin (m + 1) → Polynomial ℤ := fun i => P i.castSucc
      have hPsub0 : P_sub 0 = 0 := hP0
      have hPsubEval : ∀ i, (P_sub i).eval 0 = 0 := fun i => hEval0 i.castSucc
      have hPsubMono : ∀ i j : Fin (m + 1), i < j → (P_sub i).natDegree < (P_sub j).natDegree :=
        fun i j hij => hDegMono i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hPsubDegLt : (P_sub (Fin.last m)).natDegree < (P (Fin.last (m + 1))).natDegree :=
        hDegMono (Fin.last m).castSucc (Fin.last (m + 1)) (by simp [Fin.lt_def])
      have hPsubDegMax : (P_sub (Fin.last m)).natDegree ≤ D_max := by omega
      obtain ⟨c_top, B_top, c₀_top, Y₀_top, hct0, hct1, hBt1, hc₀t0, hY₀t1, hPeelTop⟩ :=
        hPeel (m + 1) (by omega) le_rfl P D_max (by omega) hP0 hEval0 hDegMono hDegMax
      obtain ⟨c_lo, B_lo, c₀_lo, Y₀_lo, hcl0, hcl1, hBl1, hc₀l0, hY₀l1, hPeelLo⟩ :=
        ih hm1 (fun j hj1 hjm => hPeel j hj1 (by omega)) P_sub hPsub0 hPsubEval hPsubMono hPsubDegMax
      let c_mid : ℝ := c_top / (2 : ℝ) ^ B_top
      have hcmid0 : 0 < c_mid := by dsimp [c_mid]; positivity
      have hcmid1 : c_mid ≤ 1 := by
        dsimp [c_mid]; rw [div_le_one (by positivity)]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B_top := Real.one_le_rpow (by norm_num) (by linarith)
        linarith
      let c_out : ℝ := c_lo * c_mid ^ B_lo
      let B_out : ℝ := B_top * B_lo
      let c₀_out : ℝ := min (c₀_top / 2) (c₀_lo / (2 * B_top))
      have hcout0 : 0 < c_out := by dsimp [c_out]; positivity
      have hcout1 : c_out ≤ 1 := by
        dsimp [c_out]
        exact (mul_le_mul hcl1 (Real.rpow_le_one hcmid0.le hcmid1 (by linarith))
          (Real.rpow_nonneg hcmid0.le B_lo) zero_le_one).trans_eq (mul_one 1)
      have hBout1 : 1 ≤ B_out := one_le_mul_of_one_le_of_one_le hBt1 hBl1
      have hc₀out0 : 0 < c₀_out := lt_min (by positivity) (by positivity)
      let Y₀_thr1 : ℕ := ⌈(2 : ℝ) ^ (2 / c₀_top)⌉₊ + 2
      let Y₀_thr2 : ℕ := ⌈(c_mid⁻¹) ^ (2 / c₀_lo)⌉₊ + 2
      let Y₀_out : ℕ := max (max Y₀_top Y₀_lo) (max Y₀_thr1 Y₀_thr2)
      refine ⟨c_out, B_out, c₀_out, Y₀_out, hcout0, hcout1, hBout1, hc₀out0,
        le_trans hY₀t1 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
      intro Y L_big hY hLbig R hRDeg x₀ f ρ hρ0 hρ1 hf1 _ hCorr
      have hYYt : Y₀_top ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
      have hYYl : Y₀_lo ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY)
      have hYThr1 : Y₀_thr1 ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY)
      have hYThr2 : Y₀_thr2 ≤ Y := (le_max_right _ _).trans ((le_max_right _ _).trans hY)
      have hY1 : 1 ≤ Y := le_trans hY₀t1 hYYt
      have hYPos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      let L_top : ℕ := Y ^ (P (Fin.last (m + 1))).natDegree
      have hLtop1 : 1 ≤ L_top := Nat.one_le_pow _ Y hY1
      obtain ⟨x₁, f₁, hf₁Le, hf₁0Supp, _, hBlkCorr⟩ :=
        exists_good_subblock P hP0 hLtop1 hLbig R x₀ f hρ0 hCorr
      have hf₁1 : ∀ i n, ‖f₁ i n‖ ≤ 1 := fun i n => (hf₁Le i n).trans (hf1 i n)
      rcases hPeelTop Y hYYt R hRDeg x₁ f₁ (ρ / 2) (by linarith) (by linarith) hf₁1 hf₁0Supp hBlkCorr with
        hSmall1 | ⟨θ_top, hPeel1⟩
      · left
        have hYGe : (2 : ℝ) ^ (2 / c₀_top) ≤ (Y : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(2 : ℝ) ^ (2 / c₀_top)⌉₊ ≤ Y by dsimp [Y₀_thr1] at hYThr1; omega))
        have h2Le : (2 : ℝ) ≤ (Y : ℝ) ^ (c₀_top / 2) := by
          have h1 := Real.rpow_le_rpow (by positivity) hYGe (by positivity : (0 : ℝ) ≤ c₀_top / 2)
          rw [← Real.rpow_mul (by norm_num), show (2 / c₀_top) * (c₀_top / 2) = 1 by field_simp [hc₀t0.ne'],
            Real.rpow_one] at h1
          exact h1
        have hExp : -c₀_top / 2 ≤ -c₀_out := by
          have := min_le_left (c₀_top / 2) (c₀_lo / (2 * B_top))
          dsimp [c₀_out]; linarith
        calc
          ρ = 2 * (ρ / 2) := by ring
          _ ≤ (Y : ℝ) ^ (c₀_top / 2) * (Y : ℝ) ^ (-c₀_top) :=
                mul_le_mul h2Le hSmall1 (by linarith) (by positivity)
          _ = (Y : ℝ) ^ (-c₀_top / 2) := by rw [← Real.rpow_add hYPos]; congr 1; ring
          _ ≤ (Y : ℝ) ^ (-c₀_out) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY1) hExp
      · let R' : Polynomial ℝ := R + Polynomial.C θ_top * (P (Fin.last (m + 1))).map (Int.castRingHom ℝ)
        have hR'Deg : R'.natDegree ≤ D_max := natDegree_add_real_poly_le θ_top hRDeg hDegMax
        let f' : Fin (m + 1) → ℤ → ℂ := fun i n =>
          if i.val = 0 then f₁ 0 n * eC (θ_top * (n : ℝ)) else f₁ i.castSucc n
        have hf'1 : ∀ i n, ‖f' i n‖ ≤ 1 := fun i n => by
          dsimp [f']; split_ifs
          · rw [norm_mul, norm_eC, mul_one]; exact hf₁1 0 n
          · exact hf₁1 i.castSucc n
        have hf'0Supp : ∀ n : ℤ, n ∉ Finset.Icc (x₁ + 1) (x₁ + (L_top : ℤ)) → f' 0 n = 0 := fun n hn => by
          change f₁ 0 n * eC (θ_top * (n : ℝ)) = 0
          rw [hf₁0Supp n hn, zero_mul]
        let ρ' : ℝ := c_mid * ρ ^ B_top
        have hρ'0 : 0 < ρ' := by dsimp [ρ']; positivity
        have hρ'1 : ρ' ≤ 1 :=
          (mul_le_mul hcmid1 (Real.rpow_le_one hρ0.le hρ1 (by linarith))
            (Real.rpow_nonneg hρ0.le B_top) zero_le_one).trans_eq (mul_one 1)
        have hLsubLe : Y ^ (P_sub (Fin.last m)).natDegree ≤ L_top :=
          Nat.pow_le_pow_right hY1 hPsubDegLt.le
        have hPeel1' : ρ' * ((L_top : ℝ) * (Y : ℝ)) ≤
            ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ), eC (R'.eval (y : ℝ)) *
              ∑ x ∈ Finset.Icc (x₁ + 1) (x₁ + (L_top : ℤ)), ∏ i : Fin (m + 1), f' i (x + (P_sub i).eval y)‖ := by
          have hEqCoeff : ρ' = c_top * (ρ / 2) ^ B_top := by
            dsimp [ρ', c_mid]; rw [Real.div_rpow hρ0.le (by norm_num)]; ring
          rw [hEqCoeff]
          refine hPeel1.trans_eq ?_
          refine congrArg (‖·‖) (Finset.sum_congr rfl fun y _ => ?_)
          exact congrArg₂ (· * ·) (congrArg eC (eval_add_real_poly R (P (Fin.last (m + 1))) θ_top y).symm) rfl
        rcases hPeelLo Y L_top hYYl hLsubLe R' hR'Deg x₁ f' ρ' hρ'0 hρ'1 hf'1 hf'0Supp hPeel1' with
          hSmall2 | ⟨θ_sub, hWeyl2⟩
        · left
          have hYGe : (c_mid⁻¹) ^ (2 / c₀_lo) ≤ (Y : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(c_mid⁻¹) ^ (2 / c₀_lo)⌉₊ ≤ Y by dsimp [Y₀_thr2] at hYThr2; omega))
          have hInvLe : c_mid⁻¹ ≤ (Y : ℝ) ^ (c₀_lo / 2) := by
            have h1 := Real.rpow_le_rpow (by positivity) hYGe (by positivity : (0 : ℝ) ≤ c₀_lo / 2)
            rw [← Real.rpow_mul (by positivity), show (2 / c₀_lo) * (c₀_lo / 2) = 1 by field_simp [hc₀l0.ne'],
              Real.rpow_one] at h1
            exact h1
          have hρBt : ρ ^ B_top ≤ (Y : ℝ) ^ (-c₀_lo / 2) := by
            calc
              ρ ^ B_top = c_mid⁻¹ * ρ' := by dsimp [ρ']; field_simp [hcmid0.ne']
              _ ≤ (Y : ℝ) ^ (c₀_lo / 2) * (Y : ℝ) ^ (-c₀_lo) :=
                    mul_le_mul hInvLe hSmall2 hρ'0.le (by positivity)
              _ = (Y : ℝ) ^ (-c₀_lo / 2) := by rw [← Real.rpow_add hYPos]; congr 1; ring
          have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg hρ0.le B_top) hρBt (by positivity : (0 : ℝ) ≤ 1 / B_top)
          rw [← Real.rpow_mul hρ0.le, mul_one_div_cancel (by linarith : B_top ≠ 0), Real.rpow_one,
            ← Real.rpow_mul hYPos.le] at hRoot
          have hExp : (-c₀_lo / 2) * (1 / B_top) ≤ -c₀_out := by
            have := min_le_right (c₀_top / 2) (c₀_lo / (2 * B_top))
            have hEq : (-c₀_lo / 2) * (1 / B_top) = -(c₀_lo / (2 * B_top)) := by ring
            rw [hEq]; dsimp [c₀_out]; linarith
          exact hRoot.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY1) hExp)
        · right
          let θ : Fin (m + 1) → ℝ := Fin.snoc θ_sub θ_top
          refine ⟨θ, ?_⟩
          have hCoeffEq : c_out * ρ ^ B_out = c_lo * ρ' ^ B_lo := by
            dsimp [c_out, B_out, ρ']
            rw [Real.mul_rpow hcmid0.le (Real.rpow_nonneg hρ0.le B_top), ← Real.rpow_mul hρ0.le]
            ring
          rw [hCoeffEq]
          refine hWeyl2.trans_eq ?_
          refine congrArg (‖·‖) (Finset.sum_congr rfl fun y _ => congrArg eC ?_)
          rw [eval_add_real_poly]
          have hSumSnoc : ∑ i : Fin (m + 1), θ i * (((P i.succ).eval y : ℤ) : ℝ) =
              (∑ i : Fin m, θ_sub i * (((P_sub i.succ).eval y : ℤ) : ℝ)) +
                θ_top * (((P (Fin.last (m + 1))).eval y : ℤ) : ℝ) := by
            rw [Fin.sum_univ_castSucc]
            refine congrArg₂ (· + ·) ?_ ?_
            · refine Finset.sum_congr rfl fun i _ => ?_
              dsimp [θ, P_sub]; rw [Fin.snoc_castSucc]
            · dsimp [θ]; rw [Fin.snoc_last]
          rw [hSumSnoc]; ring

end

end Conjectures.Goldbach.Ogp07.PeluseExt
