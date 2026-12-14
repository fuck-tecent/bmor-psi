import Conjectures.Goldbach.Ogp00Piltz.Proof461Base
open AllScalesEPSElliott Finset Filter
noncomputable section
namespace CL461
open scoped Classical
-- Sieve input and shifted-pair laws from OurGoldbachProofs/anon-manuscript aeb26a667 (Apache-2.0).
theorem model (l h m : ℕ) (b : ℤ) (hl : 1 ≤ l) (hh : 1 ≤ h) (hm : l*h+2 ≤ m)
    (a : AC l h) (j : ℕ × ℕ) (hj : goodAdmissible m l h j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ((emp N l h m b a j).card:ℝ) / N ≤
        badProfileWeight l h b a.1 a.2 * goodPairModelMass m l h j + ε := by
  intro ε hε
  let M := badProfileMod l h a.1 a.2
  let B := badValidResidues l h b a.1 a.2
  let P := goodPairModelMass m l h j
  have hM : 1 ≤ M := badProfileMod_pos hl a.1 a.2
  have hpr : shiftedPrimes m M h = shiftedPrimes m l h :=
    shiftedPrimes_badProfileMod_eq m hl hh a.1 a.2
  have had : admissibleShiftedPair m M h j := by
    unfold admissibleShiftedPair
    rw [hpr]
    exact ⟨hj.1,hj.2.1,hj.2.2.1,fun _ hp => hj.2.2.2.1 _ hp,
      fun _ hp => hj.2.2.2.2 _ hp⟩
  have hmass : shiftedPairModelMass m M h j = P := by
    unfold shiftedPairModelMass
    rw [hpr]
    rfl
  obtain ⟨K,hK,hs⟩ := shiftedPairSieve_truncated_l1 proved_fundamental_sieve_input
  have hvlim := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((B.card:ℝ)*K)
  rw [mul_zero] at hvlim
  obtain ⟨v,hv,hve⟩ := ((eventually_ge_atTop (16:ℝ)).and
    (hvlim.eventually (gt_mem_nhds hε))).exists
  have hv0 : 0 < v := by linarith
  have hnc : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr (t : ℝ) (ht : 0 < t) (x : ℝ) :
      ∀ᶠ N : ℕ in atTop, x ≤ (N:ℝ)^t :=
    ((tendsto_rpow_atTop ht).comp hnc).eventually (eventually_ge_atTop x)
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hnc).eventually (eventually_ge_atTop (v*8)),
    hr (1/v^2) (by positivity) m, hr (1/8) (by norm_num) M,
    hr (1/v) (by positivity) j.1, hr (1/v) (by positivity) j.2] with N hN hvN hmN hMN hj1 hj2
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hvl : v ≤ Real.log N / 8 := (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr hvN
  have hsingle (r : Fin M) :
      (shiftedPairDyadicCount N m M h (r.val:ℤ) j : ℝ) ≤
        (N:ℝ)/M * P + K*N*Real.exp (-v) := by
    have h := hs (N := N) (z := m) (M := M) (h := h) (b := (r.val:ℤ))
      hv hvl (by omega) hmN hM hMN hh {j} (by
        intro i hi
        rw [mem_singleton.mp hi]
        exact ⟨had,hj1,hj2⟩)
    rw [sum_singleton,hmass] at h
    exact sub_le_iff_le_add'.mp (abs_le.mp h).2
  let S := (Ico N (2*N)).filter (fun n => shiftedSmoothPair m l h n = j)
  have hS (n : ℕ) (hn : n ∈ S) : 1 ≤ n :=
    hN.trans (mem_Ico.mp (mem_filter.mp hn).1).1
  have hpat (n : ℕ) : pat l h n = a ↔ hasBadProfile l h a.1 a.2 n := by
    simp only [pat,Prod.ext_iff,funext_iff,hasBadProfile,forall_and]
  have heq : emp N l h m b a j =
      B.biUnion (fun r => S.filter (fun n : ℕ => Int.ModEq (M:ℤ) n (r.val:ℤ))) := by
    have h := filter_hasBadProfile_eq_biUnion (b := b) hS hl a.1 a.2
    refine Eq.trans ?_ h
    ext n
    simp only [emp,S,mem_filter,ok,hpat]
    tauto
  have hcnt (r : Fin M) :
      (S.filter (fun n : ℕ => Int.ModEq (M:ℤ) n (r.val:ℤ))).card =
        shiftedPairDyadicCount N m M h (r.val:ℤ) j := by
    unfold shiftedPairDyadicCount
    rw [hpr]
    apply congrArg Finset.card
    ext n
    simp only [S,mem_filter,shiftedSmoothPair,Prod.ext_iff]
    tauto
  rw [heq]
  have hle : ((B.biUnion (fun r => S.filter (fun n : ℕ => Int.ModEq (M:ℤ) n (r.val:ℤ)))).card:ℝ) ≤
      ∑ r ∈ B, (shiftedPairDyadicCount N m M h (r.val:ℤ) j : ℝ) := by
    simp_rw [← hcnt]
    exact_mod_cast card_biUnion_le
  refine (div_le_div_of_nonneg_right
    (hle.trans (sum_le_sum fun r _ => hsingle r)) hNp.le).trans ?_
  rw [sum_const,nsmul_eq_mul]
  change (B.card:ℝ) * ((N:ℝ)/M * P + K*N*Real.exp (-v)) / (N:ℝ) ≤
    (B.card:ℝ)/M * P + ε
  calc
    _ = (B.card:ℝ)/M * P + B.card*K*Real.exp (-v) := by
      field_simp
    _ ≤ _ := add_le_add_right hve.le _
end CL461
end
