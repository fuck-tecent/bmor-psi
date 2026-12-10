import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.BadStatement
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorFiber
import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorInterface
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.BadL69
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.BadTrans

/- Adapted from the corresponding KcTargetThm26BilinearV2 module at
ab23f51302aa74b43b4d5486768e6b49b2c6d06f. The first good-state cutoff is
the strengthened one in Karalis and Cleveland §17.1. -/

/-! B-Min-5: removal of the bad states (Lemma 5.4 / Section 7.4), `minBad_of_fiber`.

Forked from Conjectures.Goldbach.ChowlaHadicBadStateRemoval (origin/main 4e849daa5, verified),
via the abstract-mark version `KcThm26.SharpBadB.bad_core`; here the admissible family is
translated to the abstract marks (`LamExt`, `MH_of_family`) and the statement is matched. -/

namespace KcThm26

open KcThm26.SharpBadB KcThm26.MinRed

theorem sharpBad_of_fiber (hFib : FiberEquiStmt) : SharpMinBadStmt := by
  classical
  unfold SharpMinBadStmt
  intro θ₂ ζ ι ϱ hθ₂ hθ₂h hθζ hζ1 hι hsum hϱ A₀ hA₀ k hk C E hC hE η ψ hη hψ
  intro B₀ hB₀2 hB₀ δ hδ0 hδ1
  have hϱ1 : ϱ < 1 := by linarith
  obtain ⟨H₀, hH₀, hcore⟩ := bad_core (ι := ι) (ζ := ζ) (δ := δ) (η := η) (ψ := ψ) hFib hθ₂ hι
    hsum hϱ1 hA₀ hk hC hE hη.2.2 hψ.2.2.1 hψ.2.2.2.1 hψ.2.2.2.2 hB₀ hδ0 hδ1
  refine ⟨1, one_pos, H₀, hH₀, ?_⟩
  intro N hN lam hF
  have hN3 : 3 ≤ N := by omega
  have hB0 : 0 < B₀ := by linarith
  obtain ⟨h20, hθL, hc⟩ := hcore N hN
  obtain ⟨hMH, hK⟩ := MH_of_family hF hB₀2 hθ₂h hN3 hk h20 hθL
  have key := hc (LamExt k lam) (Finset.range k) (lam 1) _ hMH hF.1 hK
  have hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ↔ p ∈ markSet N k lam ⟨j, hj⟩ := by
    intro j hj p
    apply inInt_iff_mark hj _ (by omega)
    have h1 := hMH.le_K (Finset.mem_range.2 hj)
    rw [LamExt_lt hj] at h1
    exact h1.trans hMH.KL
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => markSet_disjoint hF hB0 hN3 hij
  have hA' := fun a => (inA_iff_old hdisj hP a).symm
  have hV := (Vmass_eq hP).symm
  have hPC := fun m c => (prodCard_iff (N := N) (k := k) (lam := lam)
    (fun j => (Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)))
    (fun j hj => by
      ext p
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, hp⟩; exact (hP j hj p).1 hp
      · intro hp; exact ⟨(mem_markSet.1 hp).1, (hP j hj p).2 hp⟩) m c).symm
  have hG := fun A Y D c r => (good_iff hP A Y D c r).symm
  dsimp only at hG
  intro L z J P V_i V isProdCard M₁ M₂ x₁ x₂ y₁ y₂ Y D hM₁ hM₂ hx₁ hx₁₂ hx₂ hy₁ hy₁₂ hy₂ hxy
    hY1 hNY hAY hD1 _hDlo hDhi α β hα hβ
  have hAY' : ((Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N ∧ Real.exp (LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ∧ a = ∏ j ∈ Finset.range k, f j)).Nonempty := by
    obtain ⟨a, ha⟩ := hAY
    refine ⟨a, ?_⟩
    unfold AY at ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, (hA' a).2 ha.2⟩
  have key2 := key M₁ M₂ x₁ x₂ y₁ y₂ Y D hM₁ hM₂ hx₁ hx₁₂ hx₂ hy₁ hy₁₂ hy₂ hxy hY1 hNY hAY' hD1
    hDhi α β hα hβ
  dsimp only at key2
  simp only [hA', hV, hPC] at key2
  intro A_Y I_M I_N m_arc H_min κ_J B_D inFiber S_fiber r_fib distInt isProdOn goodState K_T K_A
    f_D pairT pairA
  simp only [pairT, pairA, K_T, K_A, f_D, S_fiber, r_fib, inFiber, B_D, κ_J, H_min, m_arc, I_M,
    I_N, A_Y, goodState, isProdOn, distInt, isProdCard, V, V_i, P, J, z, L]
  have hAYeq : AY N k lam Y = (Finset.Icc Y (4 * Y)).filter (fun x => InA N k lam x) := by
    unfold AY; exact Finset.filter_congr (fun _ _ => Iff.rfl)
  convert key2 using 30
  all_goals first
    | exact Iff.rfl
    | exact hAYeq
    | (rw [hAYeq]; exact Iff.symm (hG _ Y D _ _))
    | (simp only [hAYeq]; exact Iff.symm (hG _ Y D _ _))

end KcThm26

theorem KcThm26.sharpBad : KcThm26.SharpMinBadStmt :=
  KcThm26.sharpBad_of_fiber KcThm26.fiberEqui
