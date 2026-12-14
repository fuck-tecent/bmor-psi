import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma ms19_vandermonde_sq_eq (e : ℕ) (theta : Fin e → ℂ) :
    ‖Matrix.det (Matrix.vandermonde theta)‖ ^ 2 =
      ∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, ‖theta j - theta i‖ := by
  rw [Matrix.det_vandermonde]
  rw [norm_prod]
  simp_rw [norm_prod]
  have hsymm : ∀ i j : Fin e, ‖theta j - theta i‖ = ‖theta i - theta j‖ := fun i j =>
    norm_sub_rev (theta j) (theta i)
  have hioi : (∏ i : Fin e, ∏ j ∈ Finset.Ioi i, ‖theta j - theta i‖) =
      (∏ i : Fin e, ∏ j ∈ Finset.Iio i, ‖theta j - theta i‖) := by
    have h1 : ∀ i : Fin e, ∏ j ∈ Finset.Ioi i, ‖theta j - theta i‖ =
        ∏ j : Fin e, if i < j then ‖theta j - theta i‖ else 1 := fun i => by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext j; simp [Finset.mem_Ioi]
    have h2 : ∀ i : Fin e, ∏ j ∈ Finset.Iio i, ‖theta j - theta i‖ =
        ∏ j : Fin e, if j < i then ‖theta j - theta i‖ else 1 := fun i => by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext j; simp [Finset.mem_Iio]
    simp_rw [h1, h2]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases h : j < i
    · simp [h, hsymm]
    · simp [h]
  rw [sq]
  conv_lhs => arg 2; rw [hioi]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Ioi] at hj1
    rw [Finset.mem_Iio] at hj2
    exact lt_asymm hj1 hj2
  rw [← Finset.prod_union hdisj]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase, Finset.mem_univ,
    and_true]
  constructor
  · rintro (h | h)
    · exact h.ne'
    · exact h.ne
  · intro h
    rcases lt_or_gt_of_ne h with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2

private lemma ms19_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (n : ℕ) :
    (s.sum f).coeff n = s.sum (fun i => (f i).coeff n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma ms19_poly_of_box_natDegree {D U : ℕ} (c : Fin (D + 1) → Fin (2 * U + 1)) :
    (∑ k : Fin (D + 1), Polynomial.C (((c k).val : ℤ) - (U : ℤ)) * Polynomial.X ^ k.val).natDegree ≤ D := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro k _
  have h1 : (Polynomial.C (((c k).val : ℤ) - (U : ℤ)) * Polynomial.X ^ k.val).natDegree ≤ k.val := by
    calc
      (Polynomial.C (((c k).val : ℤ) - (U : ℤ)) * Polynomial.X ^ k.val).natDegree
          ≤ (Polynomial.C (((c k).val : ℤ) - (U : ℤ))).natDegree + (Polynomial.X ^ k.val : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 0 + k.val := by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ = k.val := zero_add _
  omega

theorem Conjectures.Erdos.Ms19MahlerVandermondeDiscriminantAndNorthcottCount : ((∀ (s D : ℕ) (P : Finset (Fin s → ℚ)),
  1 ≤ s → 1 ≤ D → P.card ≤ D ^ 2 →
  (∀ v ∈ P, ∃ i : Fin s, v i ≠ 0) →
  ∃ c : Fin s → Fin (D ^ 2 + 1),
    ∀ v ∈ P, (Finset.univ : Finset (Fin s)).sum (fun i => v i * ((c i).val : ℚ)) ≠ 0) ∧
(∀ (e a0 : ℕ) (theta : Fin e → ℂ),
  2 ≤ e → 1 ≤ a0 →
  ((a0 : ℝ) ^ (2 * (e - 1))) * (‖Matrix.det (Matrix.vandermonde theta)‖ ^ 2) ≤
    ((2 : ℝ) ^ (e * (e - 1))) *
      (((a0 : ℝ) * (Finset.univ : Finset (Fin e)).prod
        (fun i => max (1 : ℝ) ‖theta i‖)) ^ (2 * (e - 1)))) ∧
(∀ (D U : ℕ) (S : Finset ℂ),
  1 ≤ D →
  (∀ z ∈ S, ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧
    (∀ k : ℕ, (P.coeff k).natAbs ≤ U) ∧ Polynomial.aeval z P = 0) →
  S.card ≤ D * (2 * U + 1) ^ (D + 1)) ∧
(∀ (ι α : Type) (degree : ι → ℕ) (H : ι → ℝ) (h : ι → α → ℝ) (disc : ι → Finset α → ℝ),
  (∀ i : ι, 1 ≤ H i) →
  (∀ D : ℕ, 1 ≤ D → ∀ b : ℝ, 1 ≤ b → ∀ i : ι, degree i ≤ D →
    ∀ T : Finset α, (∀ x ∈ T, h i x ≤ b * H i) → ∃ t : ℝ, 0 ≤ t ∧
      t ≤ (D : ℝ) * (b * H i + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1) ∧
      disc i T ≤ ((D : ℝ) - 1) * (Real.log 2 + 2 * ((D : ℝ) + 1) * t)) →
  (∀ (D : ℕ) (L : ℝ) (U : ℕ), 1 ≤ D → 0 ≤ L →
    ((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * L) < (U : ℝ) → ∀ i : ι, degree i ≤ D →
    ∀ S : Finset α, (∀ x ∈ S, h i x ≤ L) →
      Nonempty (S ↪ Option ((Fin (D + 1) → Fin (2 * U + 1)) × Fin D))) →
  ∀ D : ℕ, 1 ≤ D → ∀ b : ℝ, 1 ≤ b →
    let L : ℝ := (D : ℝ) * (b + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1)
    let C : ℝ := ((D : ℝ) - 1) * (Real.log 2 + 2 * ((D : ℝ) + 1) * L)
    0 ≤ C ∧
    (∀ i : ι, degree i ≤ D → ∀ T : Finset α, (∀ x ∈ T, h i x ≤ b * H i) →
      disc i T ≤ C * H i) ∧
    (∀ H0 : ℝ, 1 ≤ H0 →
      let U : ℕ := ⌈((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * b * H0)⌉₊ + 1
      let N : ℕ := 1 + D * (2 * U + 1) ^ (D + 1)
      ∀ i : ι, degree i ≤ D →
      ∀ S : Finset α, (∀ x ∈ S, h i x ≤ b * H0) → S.card ≤ N))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s D P hs _hD hPcard hPnz
    classical
    let M : ℕ := D ^ 2 + 1
    let bad : (Fin s → ℚ) → Finset (Fin s → Fin M) := fun v =>
      Finset.univ.filter (fun c => (Finset.univ : Finset (Fin s)).sum (fun i => v i * ((c i).val : ℚ)) = 0)
    have hbad_card : ∀ v ∈ P, (bad v).card ≤ M ^ (s - 1) := by
      intro v hv
      obtain ⟨i0, hi0⟩ := hPnz v hv
      let rest := Finset.univ.erase i0
      let proj : (Fin s → Fin M) → ({j : Fin s // j ∈ rest} → Fin M) := fun c j => c j.val
      have hinj : Set.InjOn proj (bad v : Set (Fin s → Fin M)) := by
        intro c1 hc1 c2 hc2 hproj
        simp only [Finset.mem_coe, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        have hrest : ∀ j ∈ rest, c1 j = c2 j := fun j hj => congrFun hproj ⟨j, hj⟩
        have hsum_eq : ∑ j ∈ rest, v j * ((c1 j).val : ℚ) = ∑ j ∈ rest, v j * ((c2 j).val : ℚ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hrest j hj]
        have h1 := Finset.add_sum_erase Finset.univ (fun i => v i * ((c1 i).val : ℚ)) (Finset.mem_univ i0)
        have h2 := Finset.add_sum_erase Finset.univ (fun i => v i * ((c2 i).val : ℚ)) (Finset.mem_univ i0)
        have hv_eq : v i0 * ((c1 i0).val : ℚ) = v i0 * ((c2 i0).val : ℚ) := by
          change v i0 * ((c1 i0).val : ℚ) + ∑ j ∈ rest, v j * ((c1 j).val : ℚ) = _ at h1
          change v i0 * ((c2 i0).val : ℚ) + ∑ j ∈ rest, v j * ((c2 j).val : ℚ) = _ at h2
          rw [hc1] at h1
          rw [hc2] at h2
          linarith
        have hval_q : ((c1 i0).val : ℚ) = ((c2 i0).val : ℚ) := mul_left_cancel₀ hi0 hv_eq
        have hval_n : (c1 i0).val = (c2 i0).val := Nat.cast_injective hval_q
        have hi0_eq : c1 i0 = c2 i0 := Fin.ext hval_n
        funext j
        by_cases hj : j = i0
        · rw [hj, hi0_eq]
        · exact hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      have hle := Finset.card_le_card_of_injOn proj
        (fun c _ => Finset.mem_univ (proj c)) hinj
      have hcard_univ : (Finset.univ : Finset ({j : Fin s // j ∈ rest} → Fin M)).card = M ^ (s - 1) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        have hrc : rest.card = s - 1 := by
          simp [rest, Finset.card_erase_of_mem]
        rw [hrc]
      exact hcard_univ ▸ hle
    have hunion_card : (P.biUnion bad).card < (Finset.univ : Finset (Fin s → Fin M)).card := by
      have h1 : (P.biUnion bad).card ≤ ∑ v ∈ P, (bad v).card := Finset.card_biUnion_le
      have h2 : ∑ v ∈ P, (bad v).card ≤ ∑ _v ∈ P, M ^ (s - 1) := Finset.sum_le_sum hbad_card
      rw [Finset.sum_const, smul_eq_mul] at h2
      have h3 : P.card * M ^ (s - 1) ≤ D ^ 2 * M ^ (s - 1) := Nat.mul_le_mul_right _ hPcard
      have hpos : 0 < M ^ (s - 1) := Nat.pow_pos (by omega)
      have h4 : D ^ 2 * M ^ (s - 1) < M * M ^ (s - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos
      have h5 : M * M ^ (s - 1) = M ^ s := by
        rw [← pow_succ', Nat.sub_add_cancel hs]
      have h6 : (Finset.univ : Finset (Fin s → Fin M)).card = M ^ s := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_card
    refine ⟨c, ?_⟩
    intro v hv hzero
    apply hc
    refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
    simp [bad, hzero]
  · intro e a0 theta _he _ha0
    rw [mul_pow, ← mul_assoc]
    have ha_nn : (0 : ℝ) ≤ (a0 : ℝ) ^ (2 * (e - 1)) := by positivity
    have hmain : ‖Matrix.det (Matrix.vandermonde theta)‖ ^ 2 ≤
        ((2 : ℝ) ^ (e * (e - 1))) *
          ((Finset.univ : Finset (Fin e)).prod (fun i => max (1 : ℝ) ‖theta i‖)) ^ (2 * (e - 1)) := by
      let M : Fin e → ℝ := fun i => max (1 : ℝ) ‖theta i‖
      have hM1 : ∀ i : Fin e, (1 : ℝ) ≤ M i := fun i => le_max_left _ _
      have hM_nn : ∀ i : Fin e, (0 : ℝ) ≤ M i := fun i => le_trans zero_le_one (hM1 i)
      rw [ms19_vandermonde_sq_eq]
      have hstep : ∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, ‖theta j - theta i‖ ≤
          ∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, ((2 : ℝ) * M i * M j) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => norm_nonneg _) ?_
        intro i _
        refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) ?_
        intro j _
        have htri : ‖theta j - theta i‖ ≤ ‖theta j‖ + ‖theta i‖ := norm_sub_le _ _
        have hti : ‖theta i‖ ≤ M i := le_max_right _ _
        have htj : ‖theta j‖ ≤ M j := le_max_right _ _
        have h1i := hM1 i
        have h1j := hM1 j
        nlinarith
      refine le_trans hstep (le_of_eq ?_)
      simp_rw [Finset.prod_mul_distrib]
      have hp2 : (∏ i : Fin e, ∏ _j ∈ Finset.univ.erase i, (2 : ℝ)) = (2 : ℝ) ^ (e * (e - 1)) := by
        have hcard : ∀ i : Fin e, (Finset.univ.erase i).card = e - 1 := fun i => by
          simp [Finset.card_erase_of_mem]
        simp_rw [Finset.prod_const, hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul, mul_comm]
      have hpMi : (∏ i : Fin e, ∏ _j ∈ Finset.univ.erase i, M i) =
          (∏ i : Fin e, M i) ^ (e - 1) := by
        have hcard : ∀ i : Fin e, (Finset.univ.erase i).card = e - 1 := fun i => by
          simp [Finset.card_erase_of_mem]
        simp_rw [Finset.prod_const, hcard, Finset.prod_pow]
      have hpMj : (∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, M j) =
          (∏ i : Fin e, M i) ^ (e - 1) := by
        have heq : (∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, M j) =
            (∏ i : Fin e, ∏ _j ∈ Finset.univ.erase i, M i) := by
          have h1 : ∀ i : Fin e, ∏ j ∈ Finset.univ.erase i, M j =
              ∏ j : Fin e, if j ≠ i then M j else 1 := fun i => by
            rw [← Finset.prod_filter]
            refine Finset.prod_congr ?_ fun _ _ => rfl
            ext j; simp
          have h2 : ∀ i : Fin e, ∏ _j ∈ Finset.univ.erase i, M i =
              ∏ j : Fin e, if j ≠ i then M i else 1 := fun i => by
            rw [← Finset.prod_filter]
            refine Finset.prod_congr ?_ fun _ _ => rfl
            ext j; simp
          simp_rw [h1, h2]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
          by_cases h : j = i
          · simp [h]
          · have h' : i ≠ j := Ne.symm h
            simp [h, h']
        rw [heq, hpMi]
      rw [hp2, hpMi, hpMj, mul_assoc]
      have hpow : (∏ i : Fin e, M i) ^ (e - 1) * (∏ i : Fin e, M i) ^ (e - 1) =
          (∏ i : Fin e, M i) ^ (2 * (e - 1)) := by
        rw [← pow_add, two_mul]
      rw [hpow]
    calc
      ((a0 : ℝ) ^ (2 * (e - 1))) * (‖Matrix.det (Matrix.vandermonde theta)‖ ^ 2)
          ≤ ((a0 : ℝ) ^ (2 * (e - 1))) *
              (((2 : ℝ) ^ (e * (e - 1))) *
                ((Finset.univ : Finset (Fin e)).prod (fun i => max (1 : ℝ) ‖theta i‖)) ^ (2 * (e - 1))) :=
            mul_le_mul_of_nonneg_left hmain ha_nn
      _ = ((2 : ℝ) ^ (e * (e - 1))) * ((a0 : ℝ) ^ (2 * (e - 1))) *
            ((Finset.univ : Finset (Fin e)).prod (fun i => max (1 : ℝ) ‖theta i‖)) ^ (2 * (e - 1)) := by
            ring
  · intro D U S _hD hS
    classical
    let Box := Fin (D + 1) → Fin (2 * U + 1)
    let polyOf : Box → Polynomial ℤ := fun c =>
      ∑ k : Fin (D + 1), Polynomial.C (((c k).val : ℤ) - (U : ℤ)) * Polynomial.X ^ k.val
    let rootsInS : Box → Finset ℂ := fun c =>
      S.filter (fun z => polyOf c ≠ 0 ∧ Polynomial.aeval z (polyOf c) = 0)
    have hcov : S ⊆ Finset.univ.biUnion rootsInS := by
      intro z hz
      obtain ⟨P, hPne, hPdeg, hPcoeff, hPzero⟩ := hS z hz
      have hbound : ∀ k : Fin (D + 1), 0 ≤ P.coeff k.val + (U : ℤ) ∧
          (P.coeff k.val + (U : ℤ)).toNat < 2 * U + 1 := by
        intro k
        have hk := hPcoeff k.val
        have hle : -(U : ℤ) ≤ P.coeff k.val ∧ P.coeff k.val ≤ (U : ℤ) := abs_le.mp (by
          rw [← Int.natCast_natAbs]; exact_mod_cast hk)
        omega
      let c : Box := fun k => ⟨(P.coeff k.val + (U : ℤ)).toNat, (hbound k).2⟩
      have hpoly_eq : polyOf c = P := by
        ext n
        simp only [polyOf]
        rw [ms19_finset_sum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hn : n ≤ D
        · let k0 : Fin (D + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
          rw [Finset.sum_eq_single k0]
          · simp only [↓reduceIte, mul_one, c, k0]
            have h0 : 0 ≤ P.coeff n + (U : ℤ) := (hbound ⟨n, Nat.lt_succ_of_le hn⟩).1
            omega
          · intro k _ hk
            have hne : n ≠ k.val := fun h => hk (Fin.ext h.symm)
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ k0))
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : n ≠ k.val := by omega
          simp [hne]
      refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ?_⟩
      simp only [rootsInS, Finset.mem_filter, hz, true_and, hpoly_eq]
      exact ⟨hPne, hPzero⟩
    have hcard_box : ∀ c : Box, (rootsInS c).card ≤ D := by
      intro c
      by_cases h0 : polyOf c = 0
      · have hemp : rootsInS c = ∅ := by
          ext z; simp [rootsInS, h0]
        rw [hemp]; simp
      · let Q : Polynomial ℂ := (polyOf c).map (Int.castRingHom ℂ)
        have hQne : Q ≠ 0 := by
          intro hQ0
          apply h0
          exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [Q] using hQ0)
        have hQdeg : Q.natDegree ≤ D := le_trans Polynomial.natDegree_map_le (ms19_poly_of_box_natDegree c)
        have hsub : rootsInS c ⊆ Q.roots.toFinset := by
          intro z hz
          simp only [rootsInS, Finset.mem_filter] at hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
          have haeval : Polynomial.aeval z (polyOf c) = Polynomial.eval z Q := by
            rw [Polynomial.aeval_def, ← Polynomial.eval_map]
            rfl
          rw [← haeval]
          exact hz.2.2
        calc
          (rootsInS c).card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ Q.roots.card := Multiset.toFinset_card_le _
          _ ≤ Q.natDegree := Polynomial.card_roots' Q
          _ ≤ D := hQdeg
    calc
      S.card ≤ (Finset.univ.biUnion rootsInS).card := Finset.card_le_card hcov
      _ ≤ ∑ c : Box, (rootsInS c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : Box, D := Finset.sum_le_sum fun c _ => hcard_box c
      _ = Fintype.card Box * D := by simp [Finset.sum_const]
      _ = D * (2 * U + 1) ^ (D + 1) := by
            simp only [Box, Fintype.card_fun, Fintype.card_fin]
            ring
  · intro ι α degree H h disc hH1 hdisc_hyp hnorth D hD b hb
    dsimp only
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hD_sub_nn : (0 : ℝ) ≤ (D : ℝ) - 1 := by linarith
    have hlogD_nn : 0 ≤ Real.log ((D : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hL_nn : 0 ≤ (D : ℝ) * (b + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1) := by
      positivity
    refine ⟨?_, ?_, ?_⟩
    · positivity
    · intro i hdeg T hT
      obtain ⟨t, _ht0, ht_le, hdt⟩ := hdisc_hyp D hD b hb i hdeg T hT
      have hHi := hH1 i
      have ht_scale : t ≤ ((D : ℝ) * (b + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1)) * H i := by
        have h1 : Real.log ((D : ℝ) + 1) ≤ Real.log ((D : ℝ) + 1) * H i := by nlinarith
        nlinarith
      have hlog2_scale : Real.log 2 ≤ Real.log 2 * H i := by nlinarith
      have hinner : Real.log 2 + 2 * ((D : ℝ) + 1) * t ≤
          (Real.log 2 + 2 * ((D : ℝ) + 1) *
            ((D : ℝ) * (b + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1))) * H i := by
        nlinarith
      calc
        disc i T ≤ ((D : ℝ) - 1) * (Real.log 2 + 2 * ((D : ℝ) + 1) * t) := hdt
        _ ≤ ((D : ℝ) - 1) * ((Real.log 2 + 2 * ((D : ℝ) + 1) *
              ((D : ℝ) * (b + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1))) * H i) :=
            mul_le_mul_of_nonneg_left hinner hD_sub_nn
        _ = ((D : ℝ) - 1) * (Real.log 2 + 2 * ((D : ℝ) + 1) *
              ((D : ℝ) * (b + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1))) * H i := by
            ring
    · intro H0 hH0 i hdeg S hS
      let U : ℕ := ⌈((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * b * H0)⌉₊ + 1
      have hL0 : 0 ≤ b * H0 := by positivity
      have hU_gt : ((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * (b * H0)) < (U : ℝ) := by
        have hceil : ((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * b * H0) ≤
            (⌈((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * b * H0)⌉₊ : ℝ) := Nat.le_ceil _
        have hcast : (U : ℝ) = (⌈((2 : ℝ) ^ D) * Real.exp ((D : ℝ) * b * H0)⌉₊ : ℝ) + 1 := by
          simp [U]
        rw [← mul_assoc]
        linarith
      obtain ⟨emb⟩ := hnorth D (b * H0) U hD hL0 hU_gt i hdeg S hS
      have hcard := Fintype.card_le_of_embedding emb
      simp only [Fintype.card_coe, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin] at hcard
      change S.card ≤ 1 + D * (2 * U + 1) ^ (D + 1)
      linarith [mul_comm D ((2 * U + 1) ^ (D + 1))]
