import Conjectures.Goldbach.Ogp13DominantTail.OgModel

/-! Separate the maximal-modulus terms of a canonical exponential sum.
The radius choice and finite reindexing adapt the argument in Anon13Eventual.ApMerge. -/

namespace OG
open Polynomial Finset

private theorem block_radius {s : ℕ} (z : Fin s → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ i, ‖z i‖ ≤ ρ) ∧ (Nonempty (Fin s) → ∃ i, ‖z i‖ = ρ) := by
  by_cases hs : Nonempty (Fin s)
  · obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun j => ‖z j‖) univ_nonempty
    exact ⟨‖z i‖, norm_pos_iff.mpr (hz i), fun j => hi j (mem_univ j), fun _ => ⟨i, rfl⟩⟩
  · exact ⟨1, zero_lt_one, fun i => (hs ⟨i⟩).elim, fun h => (hs h).elim⟩

private theorem reindex {s : ℕ} (S : Finset (Fin s)) (f : Fin s → ℂ) :
    ∑ i ∈ S, f i = ∑ i : Fin S.card, f (S.equivFin.symm i) :=
  (sum_coe_sort S f).symm.trans (Equiv.sum_comp S.equivFin.symm (fun i : S => f i)).symm

theorem block_exists {u : ℕ → ℝ} {K r s : ℕ} {z : Fin s → ℂ} {Q : Fin s → Polynomial ℂ}
    (h : Canon u K r z Q) (ht : SimpleTop z Q) :
    ∃ m ≤ K, ∃ d ≤ K, ∃ (ρ : ℝ) (a w : Fin m → ℂ) (b : Fin d → Polynomial ℂ) (y : Fin d → ℂ),
      Block K (seq u K r) ρ a w b y := by
  classical
  obtain ⟨hK, hs, _, hQ, he⟩ := h
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    exact hs.2 i j hne 1 Nat.one_pos (congrArg (fun x : ℂ => x ^ 1) hij)
  obtain ⟨ρ, hp, hle, hmax⟩ := block_radius z hs.1
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let U := univ.filter (fun i => ‖z i‖ = ρ)
  let V := univ.filter (fun i => ¬ ‖z i‖ = ρ)
  let x : Fin U.card → Fin s := fun i => U.equivFin.symm i
  let y : Fin V.card → Fin s := fun i => V.equivFin.symm i
  have hx (i) : ‖z (x i)‖ = ρ := (mem_filter.mp (U.equivFin.symm i).property).2
  have hy (i) : ‖z (y i)‖ ≠ ρ := (mem_filter.mp (V.equivFin.symm i).property).2
  have htop (i) : Q (x i) = C ((Q (x i)).eval 0) := by
    rw [← coeff_zero_eq_eval_zero]
    exact eq_C_of_natDegree_eq_zero (ht _ (fun j => (hle j).trans_eq (hx i).symm))
  have hcard : (univ : Finset (Fin s)).card ≤ K := by simpa using hK
  refine ⟨U.card, (card_filter_le _ _).trans hcard, V.card, (card_filter_le _ _).trans hcard,
    ρ, fun i => (Q (x i)).eval 0, fun i => z (x i) / (ρ : ℂ),
    fun i => Q (y i), fun i => z (y i), hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    by_contra hd
    obtain ⟨i, _⟩ := card_pos.mp (Nat.pos_of_ne_zero hd)
    obtain ⟨j, hj⟩ := hmax ⟨i⟩
    exact (card_pos.mpr (show U.Nonempty from ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)).ne' hm
  · intro i j hij
    exact U.equivFin.symm.injective (Subtype.ext (hinj ((div_left_inj₀ hρ).mp hij)))
  · intro i j hij
    exact V.equivFin.symm.injective (Subtype.ext (hinj hij))
  · intro i
    refine ⟨?_, ?_⟩
    · intro h0
      change (Q (x i)).eval 0 = 0 at h0
      exact (hQ (x i)).1 ((htop i).trans (by rw [h0, map_zero]))
    rw [norm_div, hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_self hp.ne']
  · intro i
    exact ⟨hs.1 _, lt_of_le_of_ne (hle _) (hy i), hQ _⟩
  · intro n _
    rw [he n, ← split_sum]
    unfold expSum
    rw [← sum_filter_add_sum_filter_not univ (fun i => ‖z i‖ = ρ), reindex U, reindex V,
      Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl
    change (Q (x i)).eval (n : ℂ) * z (x i) ^ n =
      (C ((Q (x i)).eval 0)).eval (n : ℂ) * ((ρ : ℂ) * (z (x i) / (ρ : ℂ))) ^ n
    rw [← htop, mul_div_cancel₀ _ hρ]

end OG
