import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Stmts

/-! Block (d), KTd: the frozen first assertion of Theorem 1.14 from the strong form
`SupStrongStmt` (take `B = B₁`), and the identification of the frozen set `A♭_N` with
`Aset N k (stdLam N B)`. -/

namespace KcThm114

open Finset

/-- `exp (stdLam N B (i+1)) = L ^ (7^i * B)` for `L = log N > 0`. -/
lemma exp_stdLam_succ (N : ℕ) (B : ℝ) (hN : 0 < Real.log (N : ℝ)) (i : ℕ) (c : ℝ) :
    Real.exp (c * stdLam N B (i + 1)) =
      Real.log (N : ℝ) ^ (c * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B) := by
  rw [Real.rpow_def_of_pos hN, stdLam]
  congr 1
  have : (((i + 1 : ℕ) : ℝ) - 1) = (i : ℝ) := by push_cast; ring
  rw [this]
  ring

/-- The mark sets of the frozen statements are the `markSet`s of `stdLam`. -/
lemma mem_markSet_stdLam (N k : ℕ) (B : ℝ) (hN : 0 < Real.log (N : ℝ)) (i : Fin k)
    (ℓ : ℕ) :
    ℓ ∈ KcThm26.markSet N k (stdLam N B) i ↔
      (ℓ ∈ Finset.Icc 1 N ∧ ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
        Real.log (N : ℝ) ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.log (N : ℝ) ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)) := by
  have h1 := exp_stdLam_succ N B hN (i : ℕ) 1
  have h2 := exp_stdLam_succ N B hN (i : ℕ) 2
  rw [one_mul, one_mul] at h1
  simp only [KcThm26.markSet, Finset.mem_filter]
  rw [h1, h2]

/-- The frozen `A♭_N` (any decidability instance) is `Aset N k (stdLam N B)`. -/
lemma filter_eq_Aset (N k : ℕ) (B : ℝ) (hN : 0 < Real.log (N : ℝ))
    (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ a, p a ↔ (Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ (Finset.Icc 1 N).filter
        (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
          Real.log (N : ℝ) ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧
          (ℓ : ℝ) ≤ Real.log (N : ℝ) ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)))).card = 1))) :
    (Finset.Icc 1 N).filter p = Aset N k (stdLam N B) := by
  classical
  have hiff := mem_markSet_stdLam N k B hN
  ext a
  simp only [Aset, Finset.mem_filter, hp, KcThm26.InA]
  constructor
  · rintro ⟨ha, h1, h2, h3⟩
    refine ⟨ha, h1, h2, fun i => ?_⟩
    exact (congrArg Finset.card (Finset.filter_congr (fun ℓ _ => hiff i ℓ))).trans (h3 i)
  · rintro ⟨ha, h1, h2, h3⟩
    refine ⟨ha, h1, h2, fun i => ?_⟩
    exact (congrArg Finset.card (Finset.filter_congr (fun ℓ _ => (hiff i ℓ).symm))).trans (h3 i)

lemma log_pos_of_two_le (N : ℕ) (hN : 2 ≤ N) : 0 < Real.log (N : ℝ) :=
  Real.log_pos (by exact_mod_cast hN)

/-- The frozen statement of thm114-sup-short-intervals from the strong form. -/
theorem sup_of_strong (h : SupStrongStmt) : SupStmt := by
  intro hyp γ hγ k hk
  obtain ⟨B₁, hB₁, hB⟩ := h (hyp11w_of_hyp11 hyp) γ hγ k hk
  obtain ⟨C₀, hC₀, N₀, hN₀⟩ := hB B₁ le_rfl
  refine ⟨B₁, hB₁, C₀, hC₀, max N₀ 2, ?_⟩
  intro N hN hEven
  intro L P inA S R Sa Pm Pp l hPm hPmp hPp hl hlP J hJ
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hL : 0 < Real.log (N : ℝ) := log_pos_of_two_le N hN2
  have hset : (Finset.Icc 1 N).filter inA = Aset N k (stdLam N B₁) :=
    filter_eq_Aset N k B₁ hL inA (fun a => Iff.rfl)
  have hJ' : CellChoice (Aset N k (stdLam N B₁)) Pm Pp l J := by
    rw [← hset]; exact hJ
  have key := hN₀ N (le_trans (le_max_left _ _) hN) hEven Pm Pp l hPm hPmp hPp hl hlP J hJ'
  rw [hset]
  have e1 : C₀ * L ^ (-γ) * Real.sqrt l * (Pp * ((N : ℝ) - Pm)) ^ ((1 : ℝ) / 4) =
      C₀ * Real.log (N : ℝ) ^ (-γ) * wTl N Pm Pp l := by
    simp only [wTl, L]; ring
  rw [e1]
  exact key

end KcThm114
