import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMLatticePlan
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMCharIdeal
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArchDensity
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMUnits

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

lemma GoodMode.enlarge {ψ : Arch K → ℂ} {L L' : ℝ} (hψ : GoodMode ψ L)
    (h : L ≤ L') : GoodMode ψ L' where
  one_le := hψ.one_le.trans h
  norm := hψ.norm
  mul := hψ.mul
  scale := hψ.scale
  lip x y r hr hx hy := (hψ.lip x y r hr hx hy).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) hr.le)

lemma GoodMode.square {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L) :
    GoodMode (fun x => ψ x ^ 2) (2*L) where
  one_le := by linarith [hψ.one_le]
  norm x hx := by rw [norm_pow,hψ.norm x hx,one_pow]
  mul hx hy := by rw [hψ.mul hx hy,mul_pow]
  scale x hx r hr := by rw [hψ.scale x hx r hr]
  lip x y r hr hx hy := by
    have hx' : ∀ v, x v ≠ 0 := fun v => norm_pos_iff.mp (hr.trans_le (hx v))
    have hy' : ∀ v, y v ≠ 0 := fun v => norm_pos_iff.mp (hr.trans_le (hy v))
    rw [sq_sub_sq,norm_mul]
    calc
      _ ≤ (‖ψ x‖ + ‖ψ y‖) * ‖ψ x - ψ y‖ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = 2 * ‖ψ x - ψ y‖ := by rw [hψ.norm x hx',hψ.norm y hy',one_add_one_eq_two]
      _ ≤ 2 * (L * ‖x-y‖ / r) := mul_le_mul_of_nonneg_left (hψ.lip x y r hr hx hy) (by norm_num)
      _ = _ := by ring

lemma GoodMode.square_nontrivial {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (h : ¬ TrivialMode ψ) : ¬ TrivialMode (fun x => ψ x ^ 2) :=
  fun hsq => h (arch_sq_eq_one_implies_one (fun _ hx => hψ.mul hx hx) hsq)

lemma charIdeal_gen [IsPrincipalIdealRing (𝓞 K)] {d : 𝓞 K} {χ : QChar d}
    {ψ : Arch K → ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}
    (heval : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x))
    {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    ξ I = qCharEval χ (gen I) * ψ (emb (gen I)) := by
  have h := heval _ (gen_ne_zero hI)
  rw [spanI_gen] at h
  exact h

private lemma transfer_mode_square {δ C : ℝ} {k : ℕ}
    (hl : LatticeBound K δ C k) {d : 𝓞 K} (hd : d ≠ 0)
    {χ : QChar d} {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (hnt : χ ≠ 1 ∨ ¬ TrivialMode ψ)
    (hD : (nrm d : ℝ) ≤ C * (2*L) * (nrm d : ℝ)^k)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (heval : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) :
    ModeSquare ξ δ (C * (2*L) * (nrm d : ℝ)^k) := by
  by_cases hsq : χ ^ 2 ≠ 1 ∨ ¬ TrivialMode ψ
  · let ξ₂ : Ideal (𝓞 K) →*₀ ℂ :=
      { toFun := fun I => ξ I ^ 2
        map_zero' := by rw [map_zero]; norm_num
        map_one' := by rw [map_one,one_pow]
        map_mul' := fun I J => by rw [map_mul,mul_pow] }
    have hξ₂ (I) : ‖ξ₂ I‖ ≤ 1 := by
      change ‖ξ I ^ 2‖ ≤ 1
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hξ I)
    have hnt₂ : χ ^ 2 ≠ 1 ∨ ¬ TrivialMode (fun x => ψ x ^ 2) :=
      hsq.imp_right hψ.square_nontrivial
    refine Or.inl ⟨ξ₂,hξ₂,fun _ => rfl,hl.2 hd hψ.square hnt₂ ξ₂ hξ₂ ?_⟩
    intro x hx
    change ξ (spanI x) ^ 2 = qCharEval (χ^2) x * ψ (emb x) ^ 2
    rw [heval x hx,mul_pow,qCharEval,qCharEval,MulChar.pow_apply' χ (by decide : 2 ≠ 0)]
  · push Not at hsq
    obtain ⟨hsqχ,htriv⟩ := hsq
    refine Or.inr ⟨d,hd,hD,χ,hnt.resolve_right (not_not.mpr htriv),hsqχ,?_⟩
    intro x hx
    rw [heval x hx,htriv (emb x) (emb_ne_zero hx),mul_one]

theorem mode_transfer (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hl : LatticeBound K δ C k) (hsw : SWEstimate K δ)
    (B : ℝ) (hB : 0 < B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {d : 𝓞 K}, d ≠ 0 → ∀ (χ : QChar d)
      {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      (∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1) →
      χ ≠ 1 ∨ ¬ TrivialMode ψ →
      ∀ N : ℕ, 2 ≤ N →
        ‖∑ I ∈ idealBall K N, (vm I : ℂ) * qCharEval χ (gen I) * ψ (emb (gen I))‖ ≤
          D * L * (nrm d : ℝ)^k * N / (Real.log N)^B := by
  obtain ⟨A,hA,hprime⟩ := hsw B hB
  have hC' : 0 < C := zero_lt_one.trans_le hC
  let D := 1 + δ + A * (2*C)
  have hD : 1 ≤ D := by unfold D; linarith [mul_pos hA (show 0 < 2*C by positivity)]
  refine ⟨D,hD,?_⟩
  intro d hd χ ψ L hψ hu hnt N hN
  have hnorm : (1 : ℝ) ≤ nrm d := by
    exact_mod_cast (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd))
  have hL : 1 ≤ L := hψ.one_le
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hcap : (nrm d : ℝ) ≤ C * (2*L) * (nrm d : ℝ)^k := by
    apply (le_self_pow₀ hnorm (show k ≠ 0 by omega)).trans
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hC (by linarith))
  obtain ⟨ξ,hξ,heval⟩ := exists_charIdeal hd χ ψ hψ.norm hψ.mul hu
  have hb := hl.2 hd (hψ.enlarge (show L ≤ 2*L by linarith)) hnt ξ hξ heval
  have hsq := transfer_mode_square hl hd hψ hnt hcap ξ hξ heval
  have hsum : (∑ I ∈ idealBall K N, (vm I : ℂ) * qCharEval χ (gen I) * ψ (emb (gen I))) =
      ∑ I ∈ idealBall K N, (vm I : ℂ) * ξ I := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [charIdeal_gen heval (mem_idealBall.mp hI).1,mul_assoc]
  rw [hsum]
  apply (hprime N hN _ (hnorm.trans hcap) ξ hξ hb hsq).trans
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hmain : A * (2*C) ≤ D := le_add_of_nonneg_left (by positivity)
  rw [show A * (C * (2*L) * (nrm d : ℝ)^k) = A * (2*C) * L * (nrm d : ℝ)^k by ring]
  gcongr

end CMGold
end
