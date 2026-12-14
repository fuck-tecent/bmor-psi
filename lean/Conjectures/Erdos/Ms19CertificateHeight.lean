import Mathlib

open Height Height.AdmissibleAbsValues

namespace Certificate19

lemma intMatrix {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I] [Nonempty I]
    (A : I → ℤ) {B : ℕ} (hB : 1 ≤ B) (hA : ∀ j, (A j).natAbs ≤ B) :
    logHeight (fun j => (A j : K)) ≤ (totalWeight K : ℝ) * Real.log B := by
  classical
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
  apply Real.log_le_log (mulHeight_pos _)
  by_cases hz : (fun j => (A j : K)) = 0
  · rw [hz, mulHeight_zero]
    exact one_le_pow₀ hB'
  rw [mulHeight_eq hz]
  have hn : (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (A i : K)) ≤ (1 : ℝ) := by
    rw [finprod_def]
    split
    · refine Finset.prod_le_one₀ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v.val _) ?_
      intro v _
      refine ciSup_le fun i => ?_
      exact (isNonarchimedean _ v.prop).apply_intCast_le_one
        (by simp) v.val.map_one v.val.map_neg
    · exact le_rfl
  refine (mul_le_of_le_one_right (Multiset.prod_map_nonneg fun v _ =>
    Real.iSup_nonneg_of_nonnegHomClass v _) hn).trans ?_
  rw [totalWeight, ← Multiset.prod_replicate, ← Multiset.map_const']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun v _ =>
    Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ => ?_
  refine ciSup_le fun i => ?_
  rw [← v.apply_natAbs_eq]
  exact (v.apply_nat_le_self _).trans (by exact_mod_cast hA i)

end Certificate19

theorem Conjectures.Erdos.Ms19CertificateHeight : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J],
    ∀ (x : I → K) (y : J → K), x ≠ 0 → y ≠ 0 →
    ∀ r B : ℕ, 1 ≤ B →
    let T := J × (Fin r → I)
    ∀ (A : I × T → ℤ) (b : K), b ≠ 0 → (∀ j, (A j).natAbs ≤ B) →
    (∀ i, b * x i ^ (r+1) = ∑ j : T, (A (i,j) : K) * (y j.1 * ∏ k, x (j.2 k))) →
    let e := (Module.finrank ℚ K : ℝ)
    Height.logHeight x / e ≤ Height.logHeight y / e +
      Real.log (Nat.card T : ℝ) + Real.log (B : ℝ)
) := by
  classical
  intro K _ _ I J _ _ _ _ x y hx hy r B hB T A b hb hA he e
  let Z : (Fin r → I) → K := fun w => ∏ k, x (w k)
  have hZ : Z ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨fun _ => i, Finset.prod_ne_zero_iff.mpr fun _ _ => hi⟩
  have hp : logHeight Z = (r : ℝ) * logHeight x := by
    simpa [Z] using logHeight_fun_prod_eq (ι := fun _ : Fin r => I)
      (x := fun _ => x) (fun _ => hx)
  let Y : T → K := fun j => y j.1 * Z j.2
  have hm : logHeight Y = logHeight y + logHeight Z := logHeight_fun_mul_eq hy hZ
  have hi : (fun i => ∑ j : T, (A (i,j) : K) * Y j) = b • (x ^ (r+1)) :=
    funext fun i => (he i).symm
  have h := logHeight_linearMap_apply_le (fun j => (A j : K)) Y
  have ha := Certificate19.intMatrix (K := K) A hB hA
  rw [hi, logHeight_smul_eq_logHeight _ hb, logHeight_pow, hm, hp, Nat.cast_succ] at h
  rw [NumberField.totalWeight_eq_finrank] at h ha
  have ee : 0 < e := by
    dsimp [e]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [div_le_iff₀ ee, add_mul, add_mul, div_mul_cancel₀ _ ee.ne']
  dsimp [e]
  linarith only [h,ha]
