import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCellDefs

/-!
Three-coordinate product cutoff. The Fourier expansion and logarithmic bound
adapt ABLQuarterModulusCutoff in Dyadic2kLitHighModulusGhClosure/Part006.lean
(Goldbach-Proofs, Apache-2.0). Both right coordinates have real test weights.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset
open scoped Classical
namespace MR.Peel

abbrev Test := ℕ → ℕ → ℕ → ℂ

def tensor (u v w : ℕ → ℂ) : Test := fun b m n => u b * v m * w n

def liftR (v : ℕ → ℝ) (m : ℕ) : ℂ := v m

private theorem complex_right (F : Test →ₗ[ℂ] ℂ) (C : ℝ)
    (h : ∀ (u : ℕ → ℂ) (v w : ℕ → ℝ),
      (∀ b, ‖u b‖ ≤ 1) → (∀ m, |v m| ≤ 1) → (∀ n, |w n| ≤ 1) →
        ‖F (tensor u (liftR v) (liftR w))‖ ≤ C)
    (u : ℕ → ℂ) (hu : ∀ b, ‖u b‖ ≤ 1) :
    ‖F (tensor u u u)‖ ≤ 4*C := by
  let a (m : ℕ) := (u m).re
  let b (m : ℕ) := (u m).im
  have ha (m : ℕ) : |a m| ≤ 1 := (Complex.abs_re_le_norm _).trans (hu _)
  have hb (m : ℕ) : |b m| ≤ 1 := (Complex.abs_im_le_norm _).trans (hu _)
  have hab (m : ℕ) : liftR a m + liftR b m * Complex.I = u m := Complex.re_add_im _
  have hlast (v : ℕ → ℝ) (hv : ∀ m, |v m| ≤ 1) :
      ‖F (tensor u (liftR v) u)‖ ≤ C+C := by
    have heq : tensor u (liftR v) u =
        tensor u (liftR v) (liftR a) + Complex.I • tensor u (liftR v) (liftR b) := by
      funext l m n
      simp only [tensor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hab n]
      ring
    rw [heq, map_add, map_smul, smul_eq_mul]
    refine (norm_add_le _ _).trans (add_le_add (h u v a hu hv ha) ?_)
    rw [norm_mul, Complex.norm_I, one_mul]
    exact h u v b hu hv hb
  have heq : tensor u u u = tensor u (liftR a) u + Complex.I • tensor u (liftR b) u := by
    funext l m n
    simp only [tensor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hab m]
    ring
  rw [heq, map_add, map_smul, smul_eq_mul, show 4*C = (C+C)+(C+C) by ring]
  refine (norm_add_le _ _).trans (add_le_add (hlast a ha) ?_)
  rw [norm_mul, Complex.norm_I, one_mul]
  exact hlast b hb

private theorem triple_log {H T : ℕ} (hH : 1 ≤ (H : ℝ)) (hlog : 1 ≤ Real.log H)
    (hTU : T ≤ 2*H) :
    4 + 2 * Real.log (productCutoffModulus T 3 (2*H)) ≤ 100 * Real.log H := by
  have hH₀ : 0 < (H : ℝ) := zero_lt_one.trans_le hH
  have hm : (0 : ℝ) < (productCutoffModulus T 3 (2*H) : ℕ) := by
    unfold productCutoffModulus
    positivity
  have hb : ((productCutoffModulus T 3 (2*H) : ℕ) : ℝ) ≤ 34 * (3*(H:ℝ))^2 := by
    have h := productCutoffModulus_le (k := 3) hTU
    have h' : ((productCutoffModulus T 3 (2*H) : ℕ) : ℝ) ≤ 34 * (2*(H:ℝ) + 1)^2 := by
      exact_mod_cast h
    exact h'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hH]) _) (by norm_num))
  have h := Real.log_le_log hm hb
  rw [Real.log_mul (by norm_num) (by positivity : (3*(H:ℝ))^2 ≠ 0), Real.log_pow,
    Real.log_mul (by norm_num) hH₀.ne'] at h
  have h34 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 34)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,h34,h3,hlog]

theorem triple_cut {H T : ℕ} (hH : 1 ≤ (H:ℝ)) (hlog : 1 ≤ Real.log H)
    (hT : 1 ≤ T) (hTU : T ≤ 2*H) (F : Test →ₗ[ℂ] ℂ)
    (hloc : ∀ f g : Test, (∀ b m n : ℕ, 0 < b → b ≤ 2*H → 0 < m → m ≤ 2*H →
      0 < n → n ≤ 2*H → f b m n = g b m n) → F f = F g)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (u : ℕ → ℂ) (v w : ℕ → ℝ),
      (∀ b, ‖u b‖ ≤ 1) → (∀ m, |v m| ≤ 1) → (∀ n, |w n| ≤ 1) →
        ‖F (tensor u (liftR v) (liftR w))‖ ≤ C) :
    ‖F (fun b m n => if T < b*(m*n) then 1 else 0)‖ ≤ 400 * Real.log H * C := by
  let U := 2*H
  let A := productCutoffModulus T 3 U
  have hA : 0 < A := by unfold A productCutoffModulus; positivity
  let : NeZero A := ⟨hA.ne'⟩
  have hi : productCutoffIndex T (Fintype.card (Fin 3)) + 1 < A := by
    simpa only [Fintype.card_fin] using productCutoffIndex_lt_modulus (k := 3) hT hTU
  obtain ⟨a, ha, hrep⟩ := productCutoff_fourier (ι := Fin 3) hT hi
  let φ (j : ZMod A) (u : ℕ) := Dyadic2k.RI.boxPhase j (productCutoffCoordinate T 3 u)
  have hφ (j : ZMod A) (u : ℕ) : ‖φ j u‖ ≤ 1 := by
    simp [φ, Dyadic2k.RI.boxPhase, ZMod.stdAddChar_apply]
  let low : Test := fun b m n => if b*(m*n) ≤ T then 1 else 0
  have heq : F low = F (∑ j, a j • tensor (φ j) (φ j) (φ j)) := by
    apply hloc
    intro b m n hb hb' hm hm' hn hn'
    let x : Fin 3 → ℕ := ![b,m,n]
    have hx₀ (e : Fin 3) : 0 < x e := by fin_cases e <;> simp [x, hb, hm, hn]
    have hxU (e : Fin 3) : x e ≤ U := by fin_cases e <;> simp [x, U, hb', hm', hn']
    have hh := hrep x hx₀ (sum_productCutoffCoordinate_lt_modulus T U x hxU)
    simpa [x, low, tensor, φ, Fin.prod_univ_three, mul_assoc, sum_apply] using hh
  have hlow : ‖F low‖ ≤ (3 + 2 * Real.log A) * (4*C) := by
    rw [heq, map_sum]
    calc
      _ ≤ ∑ j, ‖a j‖ * (4*C) := (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
        rw [map_smul, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (complex_right F C h (φ j) (hφ j)) (norm_nonneg _))
      _ = (∑ j, ‖a j‖) * (4*C) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)
  have hhigh : (fun b m n => if T < b*(m*n) then (1:ℂ) else 0) = (1 : Test) - low := by
    funext b m n
    by_cases e : b*(m*n) ≤ T
    · simp [low, e, not_lt_of_ge e]
    · simp [low, e, lt_of_not_ge e]
  have hplain : ‖F 1‖ ≤ 4*C := by
    have hone : (1 : Test) = tensor 1 1 1 := by funext b m n; simp [tensor]
    rw [hone]
    exact complex_right F C h _ (by simp)
  rw [hhigh, map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add hplain hlow).trans ?_)
  calc
    4*C + (3 + 2 * Real.log A) * (4*C) = (4 + 2 * Real.log A) * (4*C) := by ring
    _ ≤ (100 * Real.log H) * (4*C) :=
      mul_le_mul_of_nonneg_right (triple_log hH hlog hTU) (by positivity)
    _ = _ := by ring

end MR.Peel
end
