import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArithmetic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField Filter Topology Finset
open scoped Classical
noncomputable section
namespace CMGold

variable (K : Type) [Field K] [NumberField K]

def qRepCount (n : ℕ) : ℕ := (idealLayer K n).card

lemma idealLayer_zero : idealLayer K 0 = ∅ := by
  ext I
  simp only [mem_idealLayer, notMem_empty, iff_false]
  exact fun h => h.1 (Ideal.absNorm_eq_zero_iff.mp h.2)

lemma idealLayer_one : idealLayer K 1 = {1} := by
  ext I
  rw [mem_idealLayer, Ideal.absNorm_eq_one_iff, ← Ideal.one_eq_top, mem_singleton]
  exact ⟨And.right, fun h => ⟨h ▸ one_ne_zero, h⟩⟩

lemma qRepCount_one : qRepCount K 1 = 1 := by simp [qRepCount, idealLayer_one]

lemma qRepCount_eq_natCard {n : ℕ} (hn : n ≠ 0) :
    qRepCount K n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  change (idealLayer K n).card = Nat.card ↥{I : Ideal (𝓞 K) | Ideal.absNorm I = n}
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  congr 1
  ext I
  rw [Finset.mem_coe, mem_idealLayer, Set.mem_ofPred_eq]
  exact ⟨And.right, fun h => ⟨fun h0 => hn (h.symm.trans
    (Ideal.absNorm_eq_zero_iff.mpr h0)), h⟩⟩

lemma LSeries_qRepCount_eq_dedekindZeta (s : ℂ) :
    LSeries (fun n => (qRepCount K n : ℂ)) s = dedekindZeta K s :=
  LSeries_congr (fun {_} hn => congrArg Nat.cast (qRepCount_eq_natCard K hn)) s

lemma card_idealBall_eq_sum_qRepCount (n : ℕ) :
    (idealBall K n).card = ∑ k ∈ Icc 1 n, qRepCount K k := by
  simpa [qRepCount] using sum_idealBall_eq_sum_norm n (fun _ : Ideal (𝓞 K) => (1 : ℕ))

lemma tendsto_card_idealBall_div :
    Tendsto (fun n : ℕ => ((idealBall K n).card : ℝ) / n) atTop (𝓝 (dedekindZeta_residue K)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le]
  congr 2
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one]
  change Nat.card ↥{I : Ideal (𝓞 K) | Ideal.absNorm I ≤ n} = (idealBall K n).card + 1
  have hz : (0 : Ideal (𝓞 K)) ∉ idealBall K n := by simp [mem_idealBall]
  rw [Nat.card_coe_set_eq, ← Finset.card_insert_of_notMem hz, ← Set.ncard_coe_finset]
  congr 1
  ext I
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, mem_idealBall]
  by_cases h : I = 0
  · subst I
    simp
  · exact ⟨fun hl => .inr ⟨h,hl⟩, fun hh => (hh.resolve_left h).2⟩

lemma LSeriesSummable_qRepCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (qRepCount K n : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO ?_ zero_le_one hs
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (a := dedekindZeta_residue K) ?_
  simpa [card_idealBall_eq_sum_qRepCount, Complex.norm_natCast] using tendsto_card_idealBall_div K

end CMGold
end
