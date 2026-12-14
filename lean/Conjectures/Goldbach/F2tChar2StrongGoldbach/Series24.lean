import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series12
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series15
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series18
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series22

-- Adapted for this bundle from SuperPolyChar2.Part32c3CofactorSumClosure. See entry for licenses and changes.
section Part32c3CofactorSumClosure
namespace SuperPolyChar2.Part32c

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part32a
open SuperPolyChar2.Part32b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

set_option maxHeartbeats 4000000 in
noncomputable def monicizeNonzeroK (p : K[X]) : K[X] :=
  if p = 0 then 1 else Polynomial.C p.leadingCoeff⁻¹ * p

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem monicizeNonzeroK_monic (p : K[X]) : (monicizeNonzeroK p).Monic := by
  unfold monicizeNonzeroK
  split_ifs with h0
  · exact Polynomial.monic_one
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr h0)]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem monicizeNonzeroK_natDegree_le (p : K[X]) : (monicizeNonzeroK p).natDegree ≤ p.natDegree := by
  unfold monicizeNonzeroK
  split_ifs with h0
  · simp
  · rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h0))]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem dvd_monicizeNonzeroK_of_ne_zero {p : K[X]} (hp : p ≠ 0) : p ∣ monicizeNonzeroK p := by
  unfold monicizeNonzeroK; rw [ite_eq_right hp]
  exact ⟨Polynomial.C p.leadingCoeff⁻¹, mul_comm _ _⟩

set_option maxHeartbeats 4000000 in
noncomputable def axisDbad {k d : ℕ} (h : Fin k → K[X]) (π : Fin d → K[X]) : K[X] :=
  (∏ p ∈ (univ : Finset (Fin d × Fin d)).filter (fun p => p.1 ≠ p.2),
    monicizeNonzeroK (axisDet (π p.1) (π p.2))) *
  (∏ t ∈ (univ : Finset ((Fin d × Fin d × Fin d) × (Fin k × Fin k × Fin k))).filter
    (fun t => t.1.1 ≠ t.1.2.1 ∧ t.1.1 ≠ t.1.2.2 ∧ t.1.2.1 ≠ t.1.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2),
    monicizeNonzeroK (axis3x3Det (π t.1.1) (π t.1.2.1) (π t.1.2.2) (h t.2.1) (h t.2.2.1) (h t.2.2.2)))

set_option maxHeartbeats 4000000 in
theorem axisDbad_monic {k d : ℕ} (h : Fin k → K[X]) (π : Fin d → K[X]) :
    (axisDbad h π).Monic := by
  unfold axisDbad
  exact (Polynomial.monic_prod_of_monic _ _ (fun _ _ => monicizeNonzeroK_monic _)).mul
    (Polynomial.monic_prod_of_monic _ _ (fun _ _ => monicizeNonzeroK_monic _))

set_option maxHeartbeats 4000000 in
theorem axisDbad_ne_zero {k d : ℕ} (h : Fin k → K[X]) (π : Fin d → K[X]) :
    axisDbad h π ≠ 0 := (axisDbad_monic h π).ne_zero

set_option maxHeartbeats 4000000 in
theorem not_dvd_axisDet_of_not_dvd_axisDbad {k d : ℕ} {h : Fin k → K[X]} {π : Fin d → K[X]}
    {P : K[X]} (hPnd : ¬ (P ∣ axisDbad h π))
    {a b : Fin d} (hab : a ≠ b) (hdet_ne : axisDet (π a) (π b) ≠ 0) :
    ¬ (P ∣ axisDet (π a) (π b)) := by
  intro hdvd; apply hPnd; unfold axisDbad
  refine dvd_mul_of_dvd_left (dvd_trans (dvd_trans hdvd (dvd_monicizeNonzeroK_of_ne_zero hdet_ne)) ?_) _
  exact Finset.dvd_prod_of_mem (fun p : Fin d × Fin d => monicizeNonzeroK (axisDet (π p.1) (π p.2)))
    (a := (a, b)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)

set_option maxHeartbeats 4000000 in
theorem not_dvd_axis3x3Det_of_not_dvd_axisDbad {k d : ℕ} {h : Fin k → K[X]} {π : Fin d → K[X]}
    {P : K[X]} (hPnd : ¬ (P ∣ axisDbad h π))
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {ia ib ic : Fin k} (h12 : ia ≠ ib) (h13 : ia ≠ ic) (h23 : ib ≠ ic)
    (hdet_ne : axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0) :
    ¬ (P ∣ axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic)) := by
  intro hdvd; apply hPnd; unfold axisDbad
  refine dvd_mul_of_dvd_right (dvd_trans (dvd_trans hdvd (dvd_monicizeNonzeroK_of_ne_zero hdet_ne)) ?_) _
  exact Finset.dvd_prod_of_mem
    (fun t : (Fin d × Fin d × Fin d) × (Fin k × Fin k × Fin k) =>
      monicizeNonzeroK (axis3x3Det (π t.1.1) (π t.1.2.1) (π t.1.2.2) (h t.2.1) (h t.2.2.1) (h t.2.2.2)))
    (a := ((a, b, c), (ia, ib, ic)))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hac, hbc, h12, h13, h23⟩)

set_option maxHeartbeats 4000000 in
private theorem split0K_natDegree_le (p : K[X]) : (split0K p).natDegree ≤ p.natDegree := by
  by_cases h0 : split0K p = 0
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have hsp := frobenius_split_exists_K p
    have hd0 : ((split0K p) ^ 2).natDegree = 2 * (split0K p).natDegree := by
      rw [Polynomial.natDegree_pow]
    by_cases h1 : split1K p = 0
    · have hp : p = (split0K p) ^ 2 := by simpa [h1] using hsp
      have := congrArg Polynomial.natDegree hp; omega
    · have hd1 : (Polynomial.X * (split1K p) ^ 2).natDegree = 2 * (split1K p).natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      rcases lt_or_gt_of_ne (show ((split0K p) ^ 2).natDegree ≠ (Polynomial.X * (split1K p) ^ 2).natDegree by omega) with hlt | hgt
      · have hdeg := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
        rw [← hsp] at hdeg; omega
      · have hdeg := Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt
        rw [← hsp] at hdeg; omega

set_option maxHeartbeats 4000000 in
private theorem split1K_natDegree_le (p : K[X]) : (split1K p).natDegree ≤ p.natDegree := by
  by_cases h1 : split1K p = 0
  · rw [h1, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have hsp := frobenius_split_exists_K p
    have hd1 : (Polynomial.X * (split1K p) ^ 2).natDegree = 2 * (split1K p).natDegree + 1 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1),
        Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
    by_cases h0 : split0K p = 0
    · have hp : p = Polynomial.X * (split1K p) ^ 2 := by simpa [h0] using hsp
      have := congrArg Polynomial.natDegree hp; omega
    · have hd0 : ((split0K p) ^ 2).natDegree = 2 * (split0K p).natDegree := by
        rw [Polynomial.natDegree_pow]
      rcases lt_or_gt_of_ne (show ((split0K p) ^ 2).natDegree ≠ (Polynomial.X * (split1K p) ^ 2).natDegree by omega) with hlt | hgt
      · have hdeg := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
        rw [← hsp] at hdeg; omega
      · have hdeg := Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt
        rw [← hsp] at hdeg; omega

set_option maxHeartbeats 4000000 in
theorem axisDet_natDegree_le {p q : K[X]} {r0 : ℕ} (hp : p.natDegree ≤ r0) (hq : q.natDegree ≤ r0) :
    (axisDet p q).natDegree ≤ 2 * r0 := by
  unfold axisDet
  have h1 : (split0K p * split1K q).natDegree ≤ 2 * r0 :=
    Polynomial.natDegree_mul_le.trans (by have := (split0K_natDegree_le p).trans hp; have := (split1K_natDegree_le q).trans hq; omega)
  have h2 : (split1K p * split0K q).natDegree ≤ 2 * r0 :=
    Polynomial.natDegree_mul_le.trans (by have := (split1K_natDegree_le p).trans hp; have := (split0K_natDegree_le q).trans hq; omega)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

set_option maxHeartbeats 4000000 in
theorem axisD_natDegree_le {π G : K[X]} {r0 Hmax : ℕ} (hπ : π.natDegree ≤ r0) (hG : G.natDegree ≤ Hmax) :
    (axisD π G).natDegree ≤ r0 + Hmax := by
  unfold axisD
  exact (split1K_natDegree_le (π * G)).trans (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hπ hG))

set_option maxHeartbeats 4000000 in
theorem axisDbad_natDegree_le {k d r0 Hmax : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {h : Fin k → K[X]} {π : Fin d → K[X]}
    (hdeg : ∀ i, (h i).natDegree ≤ Hmax) (hπdeg : ∀ j, (π j).natDegree ≤ r0) :
    (axisDbad h π).natDegree ≤ d ^ 3 * k ^ 3 * (5 * r0 + Hmax + 1) := by
  unfold axisDbad
  set S2 := (univ : Finset (Fin d × Fin d)).filter (fun p => p.1 ≠ p.2)
  set S3 := (univ : Finset ((Fin d × Fin d × Fin d) × (Fin k × Fin k × Fin k))).filter
    (fun t => t.1.1 ≠ t.1.2.1 ∧ t.1.1 ≠ t.1.2.2 ∧ t.1.2.1 ≠ t.1.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2)
  have hdeg2 : (∏ p ∈ S2, monicizeNonzeroK (axisDet (π p.1) (π p.2))).natDegree ≤ d ^ 2 * (2 * r0) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monicizeNonzeroK_monic _)]
    calc ∑ p ∈ S2, (monicizeNonzeroK (axisDet (π p.1) (π p.2))).natDegree
        ≤ ∑ _p ∈ S2, (2 * r0) := Finset.sum_le_sum (fun p _ =>
            (monicizeNonzeroK_natDegree_le _).trans (axisDet_natDegree_le (hπdeg p.1) (hπdeg p.2)))
      _ = S2.card * (2 * r0) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d ^ 2 * (2 * r0) := Nat.mul_le_mul_right _ (by
            have hle : S2.card ≤ (univ : Finset (Fin d × Fin d)).card := Finset.card_le_card (Finset.filter_subset _ _)
            simpa [Fintype.card_prod, sq] using hle)
  have hdeg3 : (∏ t ∈ S3, monicizeNonzeroK
      (axis3x3Det (π t.1.1) (π t.1.2.1) (π t.1.2.2) (h t.2.1) (h t.2.2.1) (h t.2.2.2))).natDegree ≤
      d ^ 3 * k ^ 3 * (3 * r0 + Hmax) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monicizeNonzeroK_monic _)]
    have hpt3 : ∀ t : (Fin d × Fin d × Fin d) × (Fin k × Fin k × Fin k),
        (monicizeNonzeroK (axis3x3Det (π t.1.1) (π t.1.2.1) (π t.1.2.2) (h t.2.1) (h t.2.2.1) (h t.2.2.2))).natDegree ≤
        3 * r0 + Hmax := fun t => by
      refine (monicizeNonzeroK_natDegree_le _).trans ?_
      unfold axis3x3Det
      have hh1 : (h t.2.2.2 + h t.2.1).natDegree ≤ Hmax :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (hdeg _) (hdeg _))
      have hh2 : (h t.2.2.1 + h t.2.1).natDegree ≤ Hmax :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (hdeg _) (hdeg _))
      have ha : (axisDet (π t.1.1) (π t.1.2.1) * axisD (π t.1.2.2) (h t.2.2.2 + h t.2.1)).natDegree ≤ 3 * r0 + Hmax :=
        Polynomial.natDegree_mul_le.trans (by
          have := axisDet_natDegree_le (hπdeg t.1.1) (hπdeg t.1.2.1)
          have := axisD_natDegree_le (hπdeg t.1.2.2) hh1; omega)
      have hb : (axisDet (π t.1.1) (π t.1.2.2) * axisD (π t.1.2.1) (h t.2.2.1 + h t.2.1)).natDegree ≤ 3 * r0 + Hmax :=
        Polynomial.natDegree_mul_le.trans (by
          have := axisDet_natDegree_le (hπdeg t.1.1) (hπdeg t.1.2.2)
          have := axisD_natDegree_le (hπdeg t.1.2.1) hh2; omega)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le ha hb)
    calc _ ≤ ∑ _t ∈ S3, (3 * r0 + Hmax) := Finset.sum_le_sum (fun t _ => hpt3 t)
      _ = S3.card * (3 * r0 + Hmax) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d ^ 3 * k ^ 3 * (3 * r0 + Hmax) := Nat.mul_le_mul_right _ (by
            have hle : S3.card ≤ (univ : Finset ((Fin d × Fin d × Fin d) × (Fin k × Fin k × Fin k))).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle
            have heq : d * (d * d) * (k * (k * k)) = d ^ 3 * k ^ 3 := by ring
            omega)
  have hd2_le : d ^ 2 ≤ d ^ 3 * k ^ 3 := by
    have h1 : d ^ 2 ≤ d ^ 3 := Nat.pow_le_pow_right hd (by decide : 2 ≤ 3)
    have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
    exact h1.trans (Nat.le_mul_of_pos_right _ hk3)
  calc _ ≤ (∏ p ∈ S2, monicizeNonzeroK (axisDet (π p.1) (π p.2))).natDegree +
          (∏ t ∈ S3, monicizeNonzeroK
            (axis3x3Det (π t.1.1) (π t.1.2.1) (π t.1.2.2) (h t.2.1) (h t.2.2.1) (h t.2.2.2))).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ d ^ 2 * (2 * r0) + d ^ 3 * k ^ 3 * (3 * r0 + Hmax) := Nat.add_le_add hdeg2 hdeg3
    _ ≤ d ^ 3 * k ^ 3 * (2 * r0) + d ^ 3 * k ^ 3 * (3 * r0 + Hmax) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hd2_le) _
    _ ≤ d ^ 3 * k ^ 3 * (5 * r0 + Hmax + 1) := by
        have : d ^ 3 * k ^ 3 * (2 * r0) + d ^ 3 * k ^ 3 * (3 * r0 + Hmax) =
            d ^ 3 * k ^ 3 * (5 * r0 + Hmax) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (by omega)

set_option maxHeartbeats 4000000 in
noncomputable def detMertensSum (K : Type*) [Field K] [Fintype K] (d jMin : ℕ) (D : K[X]) : ℝ :=
  ∑ P ∈ (irredSuppK D).filter (fun P => jMin ≤ P.natDegree), (d : ℝ) / (qK K : ℝ) ^ P.natDegree

set_option maxHeartbeats 4000000 in
theorem detMertensSum_le {d jMin B : ℕ} (hjMin : 1 ≤ jMin) (hB : 1 ≤ B)
    {D : K[X]} (hD0 : D ≠ 0) (hDdeg : D.natDegree ≤ B) :
    let T := max jMin (Nat.log 2 (B + 1) + 1)
    detMertensSum K d jMin D ≤ (d : ℝ) * (Real.log ((T : ℝ) / (jMin : ℝ)) + 2) := by
  intro T
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  set S := (irredSuppK D).filter (fun P => jMin ≤ P.natDegree)
  unfold detMertensSum
  rw [← Finset.sum_filter_add_sum_filter_not S (fun P => P.natDegree ≤ T)]

  have hlow : (∑ P ∈ S.filter (fun P => P.natDegree ≤ T), (d : ℝ) / (qK K : ℝ) ^ P.natDegree) ≤
      (d : ℝ) * (Real.log ((T : ℝ) / (jMin : ℝ)) + 1) := by
    have hsub : S.filter (fun P => P.natDegree ≤ T) ⊆ (Finset.Icc jMin T).biUnion (monicIrredFinsetK K) := by
      intro P hP
      have h1 := Finset.mem_filter.mp hP
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h2.2, h1.2⟩,
        mem_monicIrredFinsetK.mpr ⟨monic_of_mem_irredSuppK h2.1, rfl, irreducible_of_mem_irredSuppK h2.1⟩⟩
    calc _ ≤ ∑ P ∈ (Finset.Icc jMin T).biUnion (monicIrredFinsetK K), (d : ℝ) / (qK K : ℝ) ^ P.natDegree :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (d : ℝ) * ∑ j ∈ Finset.Icc jMin T, (Iq K j : ℝ) / (qK K : ℝ) ^ j := by
          rw [Finset.sum_biUnion, Finset.mul_sum]
          · refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK.mp hP).2.1]),
              Finset.sum_const, nsmul_eq_mul]; change (Iq K j : ℝ) * _ = _; ring
          · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro P ha hb
            exact hab ((mem_monicIrredFinsetK.mp ha).2.1.symm.trans (mem_monicIrredFinsetK.mp hb).2.1)
      _ ≤ (d : ℝ) * ∑ j ∈ Finset.Icc jMin T, (1 : ℝ) / (j : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj => ?_)) (Nat.cast_nonneg d)
          have hj1 : 1 ≤ j := le_trans hjMin (Finset.mem_Icc.mp hj).1
          have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          rw [div_le_div_iff₀ (by positivity) hjpos, one_mul, mul_comm]
          exact_mod_cast Iq_upper_bound (K := K) hj1
      _ ≤ (d : ℝ) * (Real.log ((T : ℝ) / (jMin : ℝ)) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
          have hinv := sum_inv_Icc_le_log (a := jMin) (b := T) hjMin (le_max_left jMin _)
          have hj1R : (1 : ℝ) ≤ (jMin : ℝ) := by exact_mod_cast hjMin
          have h1le : (1 : ℝ) / (jMin : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hj1R
          linarith

  have hhigh : (∑ P ∈ S.filter (fun P => ¬ P.natDegree ≤ T), (d : ℝ) / (qK K : ℝ) ^ P.natDegree) ≤ (d : ℝ) := by
    have hcard_irred : (irredSuppK D).card ≤ B := by
      have hprod_dvd : (∏ P ∈ irredSuppK D, P) ∣ D := by
        refine Finset.prod_dvd_of_coprime ?_ (fun P hP =>
          ((mem_irredSuppK_iff hD0).mp hP).2.2)
        intro P hP Q hQ hne
        exact (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
          hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
            (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
      have hdeg_le : (∏ P ∈ irredSuppK D, P).natDegree ≤ D.natDegree :=
        Polynomial.natDegree_le_of_dvd hprod_dvd hD0
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK hP)] at hdeg_le
      have hcard_le : (irredSuppK D).card ≤ ∑ P ∈ irredSuppK D, P.natDegree := by
        calc (irredSuppK D).card = ∑ _P ∈ irredSuppK D, 1 := by simp
          _ ≤ ∑ P ∈ irredSuppK D, P.natDegree :=
              Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
      omega
    have hcard_filt : (S.filter (fun P => ¬ P.natDegree ≤ T)).card ≤ B :=
      (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans hcard_irred
    have hB_lt : B + 1 < 2 ^ T := by
      have h1 : B + 1 < 2 ^ (Nat.log 2 (B + 1) + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (B + 1)
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (le_max_right jMin _))
    have hpt : ∀ P ∈ S.filter (fun P => ¬ P.natDegree ≤ T),
        (d : ℝ) / (qK K : ℝ) ^ P.natDegree ≤ (d : ℝ) / (B : ℝ) := by
      intro P hP
      have hTlt : T < P.natDegree := Nat.lt_of_not_ge (Finset.mem_filter.mp hP).2
      have hB_le : (B : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
        have hnat : B ≤ qK K ^ P.natDegree := by
          calc B ≤ 2 ^ T := by omega
            _ ≤ 2 ^ P.natDegree := Nat.pow_le_pow_right (by decide) (le_of_lt hTlt)
            _ ≤ qK K ^ P.natDegree := Nat.pow_le_pow_left (two_le_qK (K := K)) _
        exact_mod_cast hnat
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by exact_mod_cast (by omega : 0 < B)) hB_le
    calc _ ≤ ∑ _P ∈ S.filter (fun P => ¬ P.natDegree ≤ T), (d : ℝ) / (B : ℝ) := Finset.sum_le_sum hpt
      _ = ((S.filter (fun P => ¬ P.natDegree ≤ T)).card : ℝ) * ((d : ℝ) / (B : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B : ℝ) * ((d : ℝ) / (B : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_filt) (by positivity)
      _ = (d : ℝ) := by
          have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
          field_simp [hBpos.ne']
  linarith

set_option maxHeartbeats 4000000 in
noncomputable def cofactorWeight (K : Type*) [Field K] [Fintype K] (d jMin : ℕ) (C : K[X]) : ℝ :=
  ∏ P ∈ (irredSuppK C).filter (fun P => jMin ≤ P.natDegree),
    (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem cofactorWeight_nonneg (d jMin : ℕ) (C : K[X]) : 0 ≤ cofactorWeight K d jMin C :=
  Finset.prod_nonneg (fun _ _ => by positivity)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem cofactorWeight_lcmModK_le {d : ℕ} (jMin : ℕ) (C : Fin d → K[X]) :
    cofactorWeight K d jMin (lcmModK C) ≤ ∏ j : Fin d, cofactorWeight K d jMin (C j) := by
  have hge1 : ∀ P : K[X], (1 : ℝ) ≤ 1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree := fun P => by
    have : (0 : ℝ) ≤ 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree := by positivity
    linarith
  have hsub : (irredSuppK (lcmModK C)).filter (fun P => jMin ≤ P.natDegree) ⊆
      (univ : Finset (Fin d)).biUnion (fun j => (irredSuppK (C j)).filter (fun P => jMin ≤ P.natDegree)) := by
    intro P hP
    obtain ⟨hPlcm, hjP⟩ := Finset.mem_filter.mp hP
    obtain ⟨j, hPj⟩ := mem_irredSuppK_lcmModK_iff.mp hPlcm
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hPj, hjP⟩⟩
  have hprod_ge1 : ∀ s : Finset K[X], (1 : ℝ) ≤ ∏ P ∈ s, (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha]; nlinarith [hge1 a]
  have hbiUnion_le : ∀ (I : Finset (Fin d)),
      (∏ P ∈ I.biUnion (fun j => (irredSuppK (C j)).filter (fun P => jMin ≤ P.natDegree)),
        (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree)) ≤
      ∏ j ∈ I, cofactorWeight K d jMin (C j) := by
    intro I; induction I using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.prod_insert ha]
      have h1 : (∏ P ∈ ((irredSuppK (C a)).filter (fun P => jMin ≤ P.natDegree)) ∪
          s.biUnion (fun j => (irredSuppK (C j)).filter (fun P => jMin ≤ P.natDegree)),
          (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree)) ≤
          cofactorWeight K d jMin (C a) *
          (∏ P ∈ s.biUnion (fun j => (irredSuppK (C j)).filter (fun P => jMin ≤ P.natDegree)),
            (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree)) := by
        unfold cofactorWeight
        rw [← Finset.prod_union_inter]
        have hpos1 := Finset.prod_nonneg (s := ((irredSuppK (C a)).filter (fun P => jMin ≤ P.natDegree)) ∪
            s.biUnion (fun j => (irredSuppK (C j)).filter (fun P => jMin ≤ P.natDegree)))
          (f := fun P => 1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree) (fun _ _ => by positivity)
        nlinarith [hprod_ge1 (((irredSuppK (C a)).filter (fun P => jMin ≤ P.natDegree)) ∩
          s.biUnion (fun j => (irredSuppK (C j)).filter (fun P => jMin ≤ P.natDegree)))]
      exact h1.trans (mul_le_mul_of_nonneg_left ih (cofactorWeight_nonneg d jMin (C a)))
  unfold cofactorWeight
  have h1 : (∏ P ∈ (irredSuppK (lcmModK C)).filter (fun P => jMin ≤ P.natDegree),
      (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree)) ≤
      ∏ P ∈ (univ : Finset (Fin d)).biUnion (fun j => (irredSuppK (C j)).filter (fun P => jMin ≤ P.natDegree)),
        (1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree) := by
    rw [← Finset.prod_sdiff hsub]
    have hpos := Finset.prod_nonneg (s := (irredSuppK (lcmModK C)).filter (fun P => jMin ≤ P.natDegree))
      (f := fun P => 1 + 2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree) (fun _ _ => by positivity)
    nlinarith [hprod_ge1 (((univ : Finset (Fin d)).biUnion
      (fun j => (irredSuppK (C j)).filter (fun P => jMin ≤ P.natDegree))) \
      ((irredSuppK (lcmModK C)).filter (fun P => jMin ≤ P.natDegree)))]
  exact h1.trans (hbiUnion_le univ)

set_option maxHeartbeats 4000000 in
theorem sum_monicDegK_cofactorWeight_le {d jMin : ℕ} (hjMin : 1 ≤ jMin) (hjMin_gt : 2 * d < qK K ^ jMin)
    (a : ℕ) :
    (1 / (qK K : ℝ) ^ a) * ∑ C : MonicDegK K a, cofactorWeight K d jMin C.1 ≤ Real.exp 2 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set U := (smoothPrimesK K a).filter (fun P => jMin ≤ P.natDegree)
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => (mem_smoothPrimesK.mp (Finset.mem_filter.mp hP).1).1
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP =>
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK.mp (Finset.mem_filter.mp hP).1).2.2.2
  have hpt : ∀ C : MonicDegK K a, cofactorWeight K d jMin C.1 ≤
      ∑ S ∈ U.powerset, if (∏ P ∈ S, P) ∣ C.1 then ∏ P ∈ S, (2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree) else 0 := by
    intro C
    set SC := (irredSuppK C.1).filter (fun P => jMin ≤ P.natDegree)
    have hSC_U : SC ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp hP
      have hPr := prime_of_mem_irredSuppK hm.1
      have hPm := monic_of_mem_irredSuppK hm.1
      have hPC := (dvd_iff_multK_pos hPm hPr C.2.1.ne_zero).mpr (multK_pos_of_mem_irredSuppK hm.1)
      have hdeg := Polynomial.natDegree_le_of_dvd hPC C.2.1.ne_zero
      rw [C.2.2] at hdeg
      exact Finset.mem_filter.mpr ⟨mem_smoothPrimesK.mpr ⟨hPm, Irreducible.natDegree_pos hPr.irreducible, hdeg, hPr.irreducible⟩, hm.2⟩
    unfold cofactorWeight; rw [Finset.prod_one_add, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    have hSSC := Finset.mem_powerset.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSSC.trans hSC_U), ?_⟩
    rw [prod_monic_primes_dvd_iff_K (fun P hP => hUmon P (hSC_U (hSSC hP))) (fun P hP => hUpr P (hSC_U (hSSC hP)))]
    intro P hP
    exact (dvd_iff_multK_pos (hUmon P (hSC_U (hSSC hP))) (hUpr P (hSC_U (hSSC hP))) C.2.1.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (Finset.mem_filter.mp (hSSC hP)).1)
  calc (1 / (qK K : ℝ) ^ a) * ∑ C : MonicDegK K a, cofactorWeight K d jMin C.1
      ≤ (1 / (qK K : ℝ) ^ a) * ∑ C : MonicDegK K a,
          ∑ S ∈ U.powerset, if (∏ P ∈ S, P) ∣ C.1 then ∏ P ∈ S, (2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun C _ => hpt C)) (by positivity)
    _ = ∑ S ∈ U.powerset, (1 / (qK K : ℝ) ^ a) * ((dvdFinsetK K a (∏ P ∈ S, P)).card : ℝ) *
          ∏ P ∈ S, (2 * (d : ℝ) / (qK K : ℝ) ^ P.natDegree) := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        unfold dvdFinsetK; ring
    _ ≤ ∑ S ∈ U.powerset, ∏ P ∈ S, (2 * (d : ℝ) / ((qK K : ℝ) ^ P.natDegree) ^ 2) := by
        refine Finset.sum_le_sum (fun S hS => ?_)
        have hSU := Finset.mem_powerset.mp hS
        have hDmon : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
        have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
          Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
        rw [card_monicDegK_dvd a hDmon]
        by_cases hle : (∏ P ∈ S, P).natDegree ≤ a
        · rw [ite_eq_left hle]; push_cast
          have hfac : (1 / (qK K : ℝ) ^ a) * (qK K : ℝ) ^ (a - (∏ P ∈ S, P).natDegree) =
              ∏ P ∈ S, ((qK K : ℝ) ^ P.natDegree)⁻¹ := by
            rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hDdeg,
              show (qK K : ℝ) ^ a = (qK K : ℝ) ^ (a - (∏ P ∈ S, P).natDegree) * (qK K : ℝ) ^ (∏ P ∈ S, P).natDegree by
                rw [← pow_add, Nat.sub_add_cancel hle]]
            field_simp [hqpos.ne']
          rw [hfac, ← Finset.prod_mul_distrib]
          refine le_of_eq (Finset.prod_congr rfl (fun P _ => ?_))
          rw [sq]; field_simp [pow_ne_zero _ hqpos.ne']
        · rw [ite_eq_right hle, Nat.cast_zero, mul_zero, zero_mul]
          exact Finset.prod_nonneg (fun _ _ => by positivity)
    _ = ∏ P ∈ U, (1 + 2 * (d : ℝ) / ((qK K : ℝ) ^ P.natDegree) ^ 2) := (Finset.prod_one_add U).symm
    _ ≤ Real.exp (∑ P ∈ U, 2 * (d : ℝ) / ((qK K : ℝ) ^ P.natDegree) ^ 2) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by
          have := Real.add_one_le_exp (2 * (d : ℝ) / ((qK K : ℝ) ^ P.natDegree) ^ 2); linarith)
    _ ≤ Real.exp 2 := by
        refine Real.exp_le_exp.mpr ?_
        have hUeq : U = (Finset.Icc jMin a).biUnion (monicIrredFinsetK K) := by
          ext P; simp only [U, Finset.mem_filter, mem_smoothPrimesK, Finset.mem_biUnion,
            Finset.mem_Icc, mem_monicIrredFinsetK]
          exact ⟨fun ⟨⟨hm, _, ha, hi⟩, hj⟩ => ⟨P.natDegree, ⟨hj, ha⟩, hm, rfl, hi⟩,
            fun ⟨k, ⟨hj, ha⟩, hm, hk, hi⟩ => ⟨⟨hm, le_trans hjMin (hk ▸ hj), hk ▸ ha, hi⟩, hk ▸ hj⟩⟩
        rw [hUeq, Finset.sum_biUnion]
        · have hrew : (∑ j ∈ Finset.Icc jMin a, ∑ P ∈ monicIrredFinsetK K j,
              2 * (d : ℝ) / ((qK K : ℝ) ^ P.natDegree) ^ 2) =
              2 * (d : ℝ) * ∑ j ∈ Finset.Icc jMin a, (Iq K j : ℝ) / ((qK K : ℝ) ^ j) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK.mp hP).2.1]),
              Finset.sum_const, nsmul_eq_mul]; change (Iq K j : ℝ) * _ = _; ring
          rw [hrew]
          calc 2 * (d : ℝ) * ∑ j ∈ Finset.Icc jMin a, (Iq K j : ℝ) / ((qK K : ℝ) ^ j) ^ 2
              ≤ 2 * (d : ℝ) * (2 / ((jMin : ℝ) * (qK K : ℝ) ^ jMin)) :=
                mul_le_mul_of_nonneg_left (sum_Iq_div_qpow_sq_le hjMin) (by positivity)
            _ ≤ 2 := by
                have h2d : (2 * d : ℝ) ≤ (qK K : ℝ) ^ jMin := by exact_mod_cast le_of_lt hjMin_gt
                have hj1R : (1 : ℝ) ≤ (jMin : ℝ) := by exact_mod_cast hjMin
                have hden : (2 * d : ℝ) ≤ (jMin : ℝ) * (qK K : ℝ) ^ jMin := by
                  nlinarith [show (0 : ℝ) < (qK K : ℝ) ^ jMin by positivity]
                rw [show 2 * (d : ℝ) * (2 / ((jMin : ℝ) * (qK K : ℝ) ^ jMin)) =
                  2 * ((2 * (d : ℝ)) / ((jMin : ℝ) * (qK K : ℝ) ^ jMin)) by ring]
                have hle1 : (2 * (d : ℝ)) / ((jMin : ℝ) * (qK K : ℝ) ^ jMin) ≤ 1 :=
                  (div_le_one (by positivity)).mpr (by simpa using hden)
                linarith
        · intro x _ y _ hxy; rw [Function.onFun, Finset.disjoint_left]; intro P hx hy
          exact hxy ((mem_monicIrredFinsetK.mp hx).2.1.symm.trans (mem_monicIrredFinsetK.mp hy).2.1)

set_option maxHeartbeats 4000000 in
noncomputable def monicDegLEFinset (K : Type*) [Field K] [Fintype K] (Wstar : ℕ) : Finset K[X] :=
  (Finset.range (Wstar + 1)).biUnion (fun a => (univ : Finset (MonicDegK K a)).image Subtype.val)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem mem_monicDegLEFinset {Wstar : ℕ} {C : K[X]} :
    C ∈ monicDegLEFinset K Wstar ↔ C.Monic ∧ C.natDegree ≤ Wstar := by
  unfold monicDegLEFinset
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, Q, ⟨hQm, hQd⟩, rfl⟩; exact ⟨hQm, by omega⟩
  · rintro ⟨hCm, hCd⟩; exact ⟨C.natDegree, by omega, C, ⟨hCm, rfl⟩, rfl⟩

set_option maxHeartbeats 4000000 in
theorem sum_monicDegLE_cofactorWeight_le {d jMin : ℕ} (hjMin : 1 ≤ jMin) (hjMin_gt : 2 * d < qK K ^ jMin)
    (Wstar : ℕ) :
    ∑ C ∈ monicDegLEFinset K Wstar,
      (qK K : ℝ) ^ (-(C.natDegree : ℤ)) * cofactorWeight K d jMin C ≤
      ((Wstar + 1 : ℕ) : ℝ) * Real.exp 2 := by
  unfold monicDegLEFinset
  rw [Finset.sum_biUnion]
  · calc ∑ a ∈ Finset.range (Wstar + 1),
          ∑ C ∈ (univ : Finset (MonicDegK K a)).image Subtype.val,
            (qK K : ℝ) ^ (-(C.natDegree : ℤ)) * cofactorWeight K d jMin C
        ≤ ∑ _a ∈ Finset.range (Wstar + 1), Real.exp 2 := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          have hrew : (∑ C : MonicDegK K a, (qK K : ℝ) ^ (-(C.1.natDegree : ℤ)) * cofactorWeight K d jMin C.1) =
              (1 / (qK K : ℝ) ^ a) * ∑ C : MonicDegK K a, cofactorWeight K d jMin C.1 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun C _ => ?_)
            rw [C.2.2, zpow_neg, zpow_natCast, one_div]
          rw [hrew]; exact sum_monicDegK_cofactorWeight_le hjMin hjMin_gt a
      _ = ((Wstar + 1 : ℕ) : ℝ) * Real.exp 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro C ha hb
    obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨C₂, _, h2⟩ := Finset.mem_image.mp hb
    exact hab (C₁.2.2.symm.trans ((congrArg Polynomial.natDegree h2).symm.trans C₂.2.2))

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
private theorem exists_coprime_part_of_monic {A Dbad : K[X]} (hAm : A.Monic) :
    ∃ C : K[X], C.Monic ∧ C ∣ A ∧ C.natDegree ≤ A.natDegree ∧
      IsCoprime C Dbad ∧ (∀ P : K[X], Irreducible P → P ∣ A → ¬ (P ∣ Dbad) → P ∣ C) := by
  set S := (irredSuppK A).filter (fun P => ¬ (P ∣ Dbad))
  set C := ∏ P ∈ S, P ^ multK A P
  have hCm : C.Monic := Polynomial.monic_prod_of_monic S _ (fun P hP =>
    (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).pow _)
  have hCA : C ∣ A := by
    conv_rhs => rw [monic_eq_prod_irredSuppK hAm]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hCdeg : C.natDegree ≤ A.natDegree := Polynomial.natDegree_le_of_dvd hCA hAm.ne_zero
  have hcop : IsCoprime C Dbad := IsCoprime.prod_left (fun P hP => by
    have hm := Finset.mem_filter.mp hP
    exact ((irreducible_of_mem_irredSuppK hm.1).coprime_iff_not_dvd.mpr hm.2).pow_left)
  refine ⟨C, hCm, hCA, hCdeg, hcop, fun P hPi hPA hPnd => ?_⟩
  set P' := monicizeNonzeroK P
  have hP'm : P'.Monic := monicizeNonzeroK_monic P
  have hP'u : Associated P' P := by
    dsimp only [P']; unfold monicizeNonzeroK; rw [ite_eq_right hPi.ne_zero]
    obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPi.ne_zero))
    exact ⟨u, by
      rw [hu]; change Polynomial.C P.leadingCoeff⁻¹ * P * Polynomial.C P.leadingCoeff = P
      rw [mul_comm _ P, mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hPi.ne_zero), map_one, mul_one]⟩
  have hP'i : Irreducible P' := hP'u.symm.irreducible hPi
  have hP'A : P' ∣ A := dvd_trans hP'u.dvd hPA
  have hP'nd : ¬ (P' ∣ Dbad) := fun h => hPnd (dvd_trans hP'u.symm.dvd h)
  have hP'mem : P' ∈ S := Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hAm.ne_zero).mpr ⟨hP'm, hP'i, hP'A⟩, hP'nd⟩
  have hpos : 1 ≤ multK A P' := multK_pos_of_mem_irredSuppK (Finset.mem_filter.mp hP'mem).1
  exact dvd_trans hP'u.symm.dvd (dvd_trans (dvd_pow_self P' (by omega)) (Finset.dvd_prod_of_mem _ hP'mem))

set_option maxHeartbeats 4000000 in
theorem prob_eventS_and_all_rough_fixed_idx_le {n k d Wstar y_min Dsieve z jMin : ℕ}
    (hd : 1 ≤ d) (hDpos : 1 ≤ Dsieve) (hjMin1 : 1 ≤ jMin) (hjz : jMin ≤ z)
    (hdz : 2 * d * z ≤ Dsieve) (hzy : z < y_min)
    (hbudget : 2 * (d * Wstar + 2 * Dsieve) ≤ n)
    (hjMin_gt : 2 * d < qK K ^ jMin)
    (h : Fin k → K[X]) (π : Fin d → K[X]) (idx : Fin d → Fin k)
    (_hπm : ∀ j, (π j).Monic) (hπi : ∀ j, Irreducible (π j))
    (hdet2_ne : ∀ a b : Fin d, a ≠ b → axisDet (π a) (π b) ≠ 0)
    (hdet3_ne : ∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
      ∀ ia ib ic : Fin k, ia ≠ ib → ia ≠ ic → ib ≠ ic →
        axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0)
    (hDpos_deg : ∀ F : MonicDegK K n, ∀ j : Fin d, axisD (π j) (F.1 + h (idx j)) ≠ 0) :
    probMonicDegK K n (fun F =>
      eventS h F ∧ ∀ j : Fin d, isRoughEventK Wstar y_min (axisD (π j) (F + h (idx j)))) ≤
      2 * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (detMertensSum K d jMin (axisDbad h π)) := by
  set Dbad := axisDbad h π
  have hDbad0 : Dbad ≠ 0 := axisDbad_ne_zero h π
  set L : Fin d → AffineForm2K K := fun j => axisForm2K (π j) (h (idx j))
  set Cset := (monicDegLEFinset K Wstar).filter (fun C => IsCoprime C Dbad)

  let Cbox : Finset (Fin d → K[X]) := Fintype.piFinset (fun _ : Fin d => Cset)
  let PsetOf : (Fin d → K[X]) → Finset K[X] := fun C =>
    (smoothPrimesK K z).filter (fun P => jMin ≤ P.natDegree ∧ ¬ (P ∣ Dbad) ∧ ¬ (P ∣ lcmModK C))

  have hcover : (univ : Finset (MonicDegK K n)).filter (fun F =>
      eventS h F.1 ∧ ∀ j : Fin d, isRoughEventK Wstar y_min (axisD (π j) (F.1 + h (idx j)))) ⊆
      Cbox.biUnion (fun C =>
        (univ : Finset (MonicDegK K n)).filter (fun F =>
          eventXC h (lcmModK C) F.1 ∧
          eventAC (fun j => (L j).evalPoly) C F.1 ∧
          (∀ P ∈ PsetOf C, ∀ j : Fin d, ¬ (P ∣ (L j).evalPoly F.1)))) := by
    intro F hF
    obtain ⟨hS, hrough⟩ := (Finset.mem_filter.mp hF).2
    have hCex : ∀ j : Fin d, ∃ Cj ∈ Cset, Cj ∣ (L j).evalPoly F.1 ∧
        ∀ P : K[X], Irreducible P → P.natDegree ≤ z → ¬ (P ∣ Dbad) → P ∣ (L j).evalPoly F.1 → P ∣ Cj := by
      intro j
      obtain ⟨Aj, hAjm, hAjD, hAjdeg, hAjrough⟩ := hrough j
      obtain ⟨Cj, hCjm, hCjA, hCjdeg, hCjcop, hCjpr⟩ := exists_coprime_part_of_monic (Dbad := Dbad) hAjm
      have hev : (L j).evalPoly F.1 = axisD (π j) (F.1 + h (idx j)) := axisForm2K_evalPoly (π j) (h (idx j)) F.1
      refine ⟨Cj, Finset.mem_filter.mpr ⟨mem_monicDegLEFinset.mpr ⟨hCjm, hCjdeg.trans hAjdeg⟩, hCjcop⟩,
        hev ▸ dvd_trans hCjA hAjD, fun P hPi hPz hPnd hPD => ?_⟩
      rw [hev] at hPD
      set D := axisD (π j) (F.1 + h (idx j))
      have hD0 : D ≠ 0 := hDpos_deg F j
      have hAQ : Aj * (D /ₘ Aj) = D := by
        have h1 := Polynomial.modByMonic_add_div D Aj
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAjm).mpr hAjD, zero_add] at h1; exact h1
      have hQ0 : D /ₘ Aj ≠ 0 := fun h0 => hD0 (by rw [← hAQ, h0, mul_zero])
      have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
      rw [← hAQ] at hPD
      rcases hPr.dvd_or_dvd hPD with hPA | hPQ
      · exact hCjpr P hPi hPA hPnd
      · exfalso
        set P' := monicizeNonzeroK P
        have hP'm : P'.Monic := monicizeNonzeroK_monic P
        have hP'u : Associated P' P := by
          dsimp only [P']; unfold monicizeNonzeroK; rw [ite_eq_right hPi.ne_zero]
          obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr
            (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPi.ne_zero))
          exact ⟨u, by
            rw [hu]; change Polynomial.C P.leadingCoeff⁻¹ * P * Polynomial.C P.leadingCoeff = P
            rw [mul_comm _ P, mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hPi.ne_zero), map_one, mul_one]⟩
        have hP'i : Irreducible P' := hP'u.symm.irreducible hPi
        have hP'mem : P' ∈ irredSuppK (D /ₘ Aj) :=
          (mem_irredSuppK_iff hQ0).mpr ⟨hP'm, hP'i, dvd_trans hP'u.dvd hPQ⟩
        have hy := hAjrough P' hP'mem
        have hdeg_le : P'.natDegree ≤ P.natDegree := monicizeNonzeroK_natDegree_le P
        omega
    choose C hC using hCex
    refine Finset.mem_biUnion.mpr ⟨C, Fintype.mem_piFinset.mpr (fun j => (hC j).1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ F, eventS_imp_eventXC h (lcmModK C) F.1 hS,
        fun j => (hC j).2.1, fun P hP j hPD => ?_⟩⟩
    have hf := Finset.mem_filter.mp hP
    have hs := mem_smoothPrimesK.mp hf.1
    have hPCj : P ∣ C j := (hC j).2.2 P hs.2.2.2 hs.2.2.1 hf.2.2.1 hPD
    have hCjm : (C j).Monic := (mem_monicDegLEFinset.mp (Finset.mem_filter.mp (hC j).1).1).1
    exact hf.2.2.2 (dvd_trans hPCj (dvd_lcmModK hCjm))

  have hprob_sum : probMonicDegK K n (fun F =>
      eventS h F ∧ ∀ j : Fin d, isRoughEventK Wstar y_min (axisD (π j) (F + h (idx j)))) ≤
      ∑ C ∈ Cbox, probMonicDegK K n (fun F =>
        eventXC h (lcmModK C) F ∧ eventAC (fun j => (L j).evalPoly) C F ∧
        (∀ P ∈ PsetOf C, ∀ j : Fin d, ¬ (P ∣ (L j).evalPoly F))) := by
    rw [probMonicDegK_eq_div]
    simp_rw [probMonicDegK_eq_div, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg (qK_cast_pos (K := K)).le n))
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le

  have hprim : ∀ P ∈ smoothPrimesK K z, jMin ≤ P.natDegree → ¬ (P ∣ Dbad) →
      ∀ j : Fin d, ¬ (P ∣ (L j).α₁) ∨ ¬ (P ∣ (L j).α₀) := by
    intro P hP _ _ j
    have hPi := (mem_smoothPrimesK.mp hP).2.2.2
    by_contra hboth; push Not at hboth
    have hsq : P ^ 2 ∣ π j := (irred_sq_dvd_iff_splits hPi).mpr ⟨hboth.2, hboth.1⟩
    exact hPi.not_isUnit ((hπi j).squarefree P (by rwa [← sq]))
  have hdet : ∀ P ∈ smoothPrimesK K z, jMin ≤ P.natDegree → ¬ (P ∣ Dbad) →
      ∀ a b : Fin d, a ≠ b → ¬ (P ∣ (L a).det2 (L b)) := by
    intro P _ _ hPnd a b hab
    dsimp only [L]; rw [axisForm2K_det2]
    exact not_dvd_axisDet_of_not_dvd_axisDbad hPnd hab (hdet2_ne a b hab)
  have hterm : ∀ C ∈ Cbox,
      probMonicDegK K n (fun F =>
        eventXC h (lcmModK C) F ∧ eventAC (fun j => (L j).evalPoly) C F ∧
        (∀ P ∈ PsetOf C, ∀ j : Fin d, ¬ (P ∣ (L j).evalPoly F))) ≤
      (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad)) *
        ∏ j : Fin d, ((qK K : ℝ) ^ (-((C j).natDegree : ℤ)) * cofactorWeight K d jMin (C j)) := by
    intro C hC
    have hCmem : ∀ j : Fin d, C j ∈ Cset := fun j => Fintype.mem_piFinset.mp hC j
    have hCm : ∀ j : Fin d, (C j).Monic := fun j => (mem_monicDegLEFinset.mp (Finset.mem_filter.mp (hCmem j)).1).1
    have hCdeg : ∀ j : Fin d, (C j).natDegree ≤ Wstar := fun j =>
      (mem_monicDegLEFinset.mp (Finset.mem_filter.mp (hCmem j)).1).2
    have hCcop : ∀ j : Fin d, IsCoprime (C j) Dbad := fun j => (Finset.mem_filter.mp (hCmem j)).2
    have hMdeg : (lcmModK C).natDegree ≤ d * Wstar := by
      calc (lcmModK C).natDegree ≤ ∑ j : Fin d, (C j).natDegree := natDegree_lcmModK_le_sum hCm
        _ ≤ ∑ _j : Fin d, Wstar := Finset.sum_le_sum (fun j _ => hCdeg j)
        _ = d * Wstar := by simp
    have hcopM : IsCoprime (lcmModK C) Dbad := lcmModK_isCoprime hCcop
    have hndDbad : ∀ ℓ ∈ irredSuppK (lcmModK C), ¬ (ℓ ∣ Dbad) := by
      intro ℓ hℓ hdvd
      have hℓPr := prime_of_mem_irredSuppK hℓ
      have hℓM := ((mem_irredSuppK_iff (lcmModK_monic C).ne_zero).mp hℓ).2.2
      exact hℓPr.not_isUnit (hcopM.isUnit_of_dvd' hℓM hdvd)
    have hsel := prob_eventXC_and_eventAC_and_sifted_le (n := n) hd hDpos hjMin1 hjz hdz h L C hCm
      hDbad0 (by omega) hjMin_gt hprim hdet
    have h3x3 := prob_eventXC_and_eventAC_le_inv_prod_3x3 (n := n) h π idx C hCm hπi (by omega)
      (fun ℓ hℓ a b hab => not_dvd_axisDet_of_not_dvd_axisDbad (hndDbad ℓ hℓ) hab (hdet2_ne a b hab))
      (fun ℓ hℓ a b c hab hac hbc h12 h13 h23 =>
        not_dvd_axis3x3Det_of_not_dvd_axisDbad (hndDbad ℓ hℓ) hab hac hbc h12 h13 h23
          (hdet3_ne a b c hab hac hbc (idx a) (idx b) (idx c) h12 h13 h23))
    have hcw : cofactorWeight K d jMin (lcmModK C) ≤ ∏ j : Fin d, cofactorWeight K d jMin (C j) :=
      cofactorWeight_lcmModK_le jMin C
    have hnn_sel : 0 ≤ 2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (detMertensSum K d jMin Dbad) := by positivity
    calc _ ≤ (∏ j : Fin d, (qK K : ℝ) ^ (-((C j).natDegree : ℤ))) *
            (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
              Real.exp (detMertensSum K d jMin Dbad) *
              cofactorWeight K d jMin (lcmModK C)) :=
          hsel.trans (mul_le_mul_of_nonneg_right h3x3 (mul_nonneg hnn_sel (cofactorWeight_nonneg d jMin (lcmModK C))))
      _ ≤ (∏ j : Fin d, (qK K : ℝ) ^ (-((C j).natDegree : ℤ))) *
            (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
              Real.exp (detMertensSum K d jMin Dbad) *
              ∏ j : Fin d, cofactorWeight K d jMin (C j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcw hnn_sel)
            (Finset.prod_nonneg (fun _ _ => zpow_nonneg (qK_cast_pos (K := K)).le _))
      _ = (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad)) *
            ∏ j : Fin d, ((qK K : ℝ) ^ (-((C j).natDegree : ℤ)) * cofactorWeight K d jMin (C j)) := by
          rw [Finset.prod_mul_distrib]; ring

  have hsum_Cbox : (∑ C ∈ Cbox,
      ∏ j : Fin d, ((qK K : ℝ) ^ (-((C j).natDegree : ℤ)) * cofactorWeight K d jMin (C j))) ≤
      (((Wstar + 1 : ℕ) : ℝ) * Real.exp 2) ^ d := by
    have hfac : (∑ C ∈ Cbox,
        ∏ j : Fin d, ((qK K : ℝ) ^ (-((C j).natDegree : ℤ)) * cofactorWeight K d jMin (C j))) =
        ∏ _j : Fin d, ∑ C ∈ Cset, (qK K : ℝ) ^ (-(C.natDegree : ℤ)) * cofactorWeight K d jMin C := by
      dsimp only [Cbox]
      exact (Finset.prod_univ_sum (fun _ : Fin d => Cset)
        (fun _ C => (qK K : ℝ) ^ (-(C.natDegree : ℤ)) * cofactorWeight K d jMin C)).symm
    rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine pow_le_pow_left₀ (Finset.sum_nonneg (fun C _ => mul_nonneg (zpow_nonneg (qK_cast_pos (K := K)).le _)
      (cofactorWeight_nonneg d jMin C))) ?_ d
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun C _ _ =>
      mul_nonneg (zpow_nonneg (qK_cast_pos (K := K)).le _) (cofactorWeight_nonneg d jMin C))).trans
      (sum_monicDegLE_cofactorWeight_le hjMin1 hjMin_gt Wstar)
  calc _ ≤ ∑ C ∈ Cbox,
          (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad)) *
            ∏ j : Fin d, ((qK K : ℝ) ^ (-((C j).natDegree : ℤ)) * cofactorWeight K d jMin (C j)) :=
        hprob_sum.trans (Finset.sum_le_sum hterm)
    _ = (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad)) *
          ∑ C ∈ Cbox, ∏ j : Fin d, ((qK K : ℝ) ^ (-((C j).natDegree : ℤ)) * cofactorWeight K d jMin (C j)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad)) *
          (((Wstar + 1 : ℕ) : ℝ) * Real.exp 2) ^ d :=
        mul_le_mul_of_nonneg_left hsum_Cbox (by positivity)
    _ = 2 * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
          Real.exp (detMertensSum K d jMin Dbad) := by
        have hexp7 : Real.exp 5 * Real.exp 2 = Real.exp 7 := by rw [← Real.exp_add]; norm_num
        rw [show (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad)) *
            (((Wstar + 1 : ℕ) : ℝ) * Real.exp 2) ^ d =
            2 * ((Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) * (((Wstar + 1 : ℕ) : ℝ) * Real.exp 2)) ^ d *
            Real.exp (detMertensSum K d jMin Dbad) by rw [mul_pow]; ring]
        congr 2; congr 1
        rw [show Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ) * (((Wstar + 1 : ℕ) : ℝ) * Real.exp 2) =
          (Real.exp 5 * Real.exp 2) * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ) by ring, hexp7]

set_option maxHeartbeats 4000000 in
theorem prob_eventS_and_all_rough_le {n k d Wstar y_min Dsieve z jMin : ℕ}
    (hd : 1 ≤ d) (hDpos : 1 ≤ Dsieve) (hjMin1 : 1 ≤ jMin) (hjz : jMin ≤ z)
    (hdz : 2 * d * z ≤ Dsieve) (hzy : z < y_min)
    (hbudget : 2 * (d * Wstar + 2 * Dsieve) ≤ n)
    (hjMin_gt : 2 * d < qK K ^ jMin)
    (h : Fin k → K[X]) (π : Fin d → K[X])
    (_hπm : ∀ j, (π j).Monic) (hπi : ∀ j, Irreducible (π j))
    (hdet2_ne : ∀ a b : Fin d, a ≠ b → axisDet (π a) (π b) ≠ 0)
    (hdet3_ne : ∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
      ∀ ia ib ic : Fin k, ia ≠ ib → ia ≠ ic → ib ≠ ic →
        axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0)
    (hDpos_deg : ∀ F : MonicDegK K n, ∀ j : Fin d, ∀ i : Fin k, axisD (π j) (F.1 + h i) ≠ 0) :
    probMonicDegK K n (fun F =>
      eventS h F ∧ ∀ j : Fin d, ∃ i : Fin k, isRoughEventK Wstar y_min (axisD (π j) (F + h i))) ≤
      2 * ((k : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (detMertensSum K d jMin (axisDbad h π)) := by
  have hcov : (univ : Finset (MonicDegK K n)).filter (fun F =>
      eventS h F.1 ∧ ∀ j : Fin d, ∃ i : Fin k, isRoughEventK Wstar y_min (axisD (π j) (F.1 + h i))) ⊆
      (univ : Finset (Fin d → Fin k)).biUnion (fun idx =>
        (univ : Finset (MonicDegK K n)).filter (fun F =>
          eventS h F.1 ∧ ∀ j : Fin d, isRoughEventK Wstar y_min (axisD (π j) (F.1 + h (idx j))))) := by
    intro F hF
    obtain ⟨hS, hall⟩ := (Finset.mem_filter.mp hF).2
    choose idx hidx using hall
    exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hS, hidx⟩⟩
  have hsum : probMonicDegK K n (fun F =>
      eventS h F ∧ ∀ j : Fin d, ∃ i : Fin k, isRoughEventK Wstar y_min (axisD (π j) (F + h i))) ≤
      ∑ idx : Fin d → Fin k, probMonicDegK K n (fun F =>
        eventS h F ∧ ∀ j : Fin d, isRoughEventK Wstar y_min (axisD (π j) (F + h (idx j)))) := by
    rw [probMonicDegK_eq_div]
    simp_rw [probMonicDegK_eq_div, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg (qK_cast_pos (K := K)).le n))
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc _ ≤ ∑ _idx : Fin d → Fin k,
          (2 * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
            Real.exp (detMertensSum K d jMin (axisDbad h π))) :=
        hsum.trans (Finset.sum_le_sum (fun idx _ =>
          prob_eventS_and_all_rough_fixed_idx_le hd hDpos hjMin1 hjz hdz hzy hbudget hjMin_gt
            h π idx _hπm hπi hdet2_ne hdet3_ne (fun F j => hDpos_deg F j (idx j))))
    _ = ((Fintype.card (Fin d → Fin k) : ℕ) : ℝ) *
          (2 * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
            Real.exp (detMertensSum K d jMin (axisDbad h π))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 2 * ((k : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
          Real.exp (detMertensSum K d jMin (axisDbad h π)) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
        rw [show (k : ℝ) ^ d * (2 * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
            Real.exp (detMertensSum K d jMin (axisDbad h π))) =
            2 * ((k : ℝ) * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ))) ^ d *
            Real.exp (detMertensSum K d jMin (axisDbad h π)) by rw [mul_pow]; ring]
        congr 2; congr 1; ring

end SuperPolyChar2.Part32c

end Part32c3CofactorSumClosure

-- Adapted for this bundle from SuperPolyChar2.Part46k0FinitePrimeSieve. See entry for licenses and changes.
section Part46k0FinitePrimeSieve
namespace SuperPolyChar2.Part46k

open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part33a Part36b1a Part46e
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
noncomputable def primeMass (K : Type*) [Field K] [Fintype K] (n : ℕ) (p : K[X] → Prop) : ℝ :=
  (((monicIrredFinsetK K n).filter p).card : ℝ) / Iq K n

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem sub_monic_mem {n : ℕ} {a b : K[X]} (ha : a.Monic) (hb : b.Monic)
    (da : a.natDegree=n) (db : b.natDegree=n) : a-b ∈ degreeLT K n := by
  rw [mem_degreeLT]
  calc
    _ < a.degree := Polynomial.degree_sub_lt_left (by rw [degree_eq_natDegree ha.ne_zero,
      degree_eq_natDegree hb.ne_zero,da,db]) ha.ne_zero (by rw [ha.leadingCoeff,hb.leadingCoeff])
    _ = _ := by rw [degree_eq_natDegree ha.ne_zero,da]

set_option maxHeartbeats 4000000 in
theorem prime_square_ap_card {n j : ℕ} (hn : 0< n) {Q : K[X]} (hQ : Q.Monic)
    (hi : Irreducible Q) (hdeg : Q.natDegree=j) (h : K[X]) :
    let N := n-2*j
    (((monicIrredFinsetK K n).filter fun P => Q^2 ∣ P+h).card : ℝ) ≤
      8*(qK K:ℝ)^N/((N/2+1:ℕ):ℝ) := by
  classical
  intro N
  let S := (monicIrredFinsetK K n).filter (fun P => Q^2 ∣ P+h)
  change (S.card:ℝ) ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨p₀,h₀⟩ := hS
    have h₀' := mem_monicIrredFinsetK_iff.mp (mem_filter.mp h₀).1
    let M := Q^2
    have hm : M.Monic := hQ.pow 2
    have dm : M.natDegree=2*j := by dsimp [M];rw [natDegree_pow,hdeg]
    let B := (univ : Finset (degreeLT K N)).filter (fun t =>
      Irreducible (M*t.1+p₀) ∧ N/2 < (M*t.1+p₀).natDegree)
    have sub : S ⊆ B.image (fun t => M*t.1+p₀) := by
      intro p hp
      have hp' := mem_monicIrredFinsetK_iff.mp (mem_filter.mp hp).1
      have mem := sub_monic_mem hp'.1 h₀'.1 hp'.2.2 h₀'.2.2
      let u : degreeLT K N := ⟨(p-p₀)/ₘM, by
        simpa only [N,dm] using divByMonic_mem_degreeLTK_33a hm mem⟩
      have hdvd : M ∣ p-p₀ := by
        have hh := dvd_sub (mem_filter.mp hp).2 (mem_filter.mp h₀).2
        simpa only [add_sub_add_right_eq_sub] using hh
      have he : M*u.1+p₀=p := by
        have hh := Polynomial.modByMonic_add_div (p-p₀) M
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hdvd,zero_add] at hh
        dsimp only [u];rw [hh];abel
      exact Finset.mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,he ▸ ⟨hp'.2.1,by
        rw [hp'.2.2];dsimp [N];omega⟩⟩,he⟩
    apply ((Nat.cast_le.mpr ((card_le_card sub).trans Finset.card_image_le)) :
      (S.card:ℝ) ≤ (B.card:ℝ)).trans
    have hsel := selberg1_ap_irred_card_le_composite (K:=K) (N:=N) (z:=N/2) (by omega) hm p₀
    have hf : fBadModK (K:=K) M ≤ 4 := by
      have hl := fBadModK_le_two_of_irred hQ hi
      dsimp [M];rw [pow_two]
      exact (fBadModK_mul_le hQ.ne_zero hQ.ne_zero).trans (by
        nlinarith [mul_le_mul hl hl (fBadModK_ge_one (K:=K) Q |>.trans' (by norm_num)) (by norm_num : (0:ℝ)≤2)])
    apply hsel.trans
    gcongr
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,card_empty,Nat.cast_zero]; positivity

set_option maxHeartbeats 4000000 in
theorem prime_square_ap_mass {n j : ℕ} (hn : 0< n) (hj : 4*j≤ n) {Q : K[X]}
    (hQ : Q.Monic) (hi : Irreducible Q) (dj : Q.natDegree=j) (h : K[X]) :
    primeMass K n (fun P => Q^2 ∣ P+h) ≤ 64 / (qK K:ℝ)^(2*j) := by
  have hit := prime_square_ap_card hn hQ hi dj h
  let q : ℝ := qK K
  have hq : 0 < q := qK_cast_pos
  have hI : 0 < (Iq K n:ℝ) := by
    have h := Iq_lower_bound (K:=K) hn
    have hp : 0 < qK K^n := pow_pos Fintype.card_pos _
    have hnI : Iq K n ≠ 0 := by
      intro he
      rw [he,mul_zero,mul_zero] at h
      exact hp.not_ge h
    exact_mod_cast Nat.pos_of_ne_zero hnI
  have H : q^n ≤ 2*((n:ℝ)*Iq K n) := by dsimp [q]; exact_mod_cast Iq_lower_bound (K:=K) hn
  rw [primeMass,div_le_iff₀ hI]
  apply hit.trans
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (pow_pos hq _),
    mul_assoc, ←pow_add, show n-2*j+2*j=n by omega]
  have hr : (n:ℝ) ≤ 4*((((n-2*j)/2+1:ℕ)):ℝ) := by
    exact_mod_cast (by omega : n ≤ 4*((n-2*j)/2+1))
  change 8*q^n ≤ 64*(_ : ℝ)*_
  nlinarith [mul_le_mul_of_nonneg_right hr hI.le]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem prime_card_le_pow (j : ℕ) : (monicIrredFinsetK K j).card ≤ qK K^j := by
  classical
  let F (v : MonicDegK K j) := v.1
  have hs : monicIrredFinsetK K j ⊆ univ.image F := by
    intro p hp
    obtain ⟨hm,_,hd⟩ := mem_monicIrredFinsetK_iff.mp hp
    exact mem_image.mpr ⟨⟨p,hm,hd⟩,mem_univ _,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (by rw [card_univ,card_monicDegK]))

set_option maxHeartbeats 4000000 in
theorem short_degree_tail (h : K[X]) {n j : ℕ} (hn : 0< n) (hj : 4*j≤ n) :
    (∑ Q ∈ monicIrredFinsetK K j, primeMass K n (fun P => Q^2 ∣ P+h)) ≤
      64*((qK K:ℝ)⁻¹)^j := by
  calc
    _ ≤ ∑ _Q ∈ monicIrredFinsetK K j, 64/(qK K:ℝ)^(2*j) := by
      apply sum_le_sum
      intro Q hQ
      obtain ⟨hm,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hQ
      exact prime_square_ap_mass hn hj hm hi hd h
    _ ≤ (qK K:ℝ)^j*(64/(qK K:ℝ)^(2*j)) := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast prime_card_le_pow (K:=K) j
    _ = _ := by
      rw [two_mul,pow_add,inv_pow]
      field_simp [pow_ne_zero j (qK_cast_pos (K:=K)).ne']

set_option maxHeartbeats 4000000 in
theorem long_degree_tail (h : K[X]) {n j : ℕ} (hn : 0< n) (hj : 2*j≤ n) :
    (∑ Q ∈ monicIrredFinsetK K j, primeMass K n (fun P => Q^2 ∣ P+h)) ≤
      2*n*((qK K:ℝ)⁻¹)^j := by
  classical
  let q : ℝ := qK K
  have hq : 0 < q := qK_cast_pos
  have lb : q^n ≤ 2*((n:ℝ)*Iq K n) := by dsimp [q]; exact_mod_cast Iq_lower_bound (K:=K) hn
  have hI : 0 < (Iq K n:ℝ) := by
    by_contra! hI
    have := pow_pos hq n
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hI]
  have cap (Q : K[X]) (hQ : Q∈ monicIrredFinsetK K j) :
      ((monicIrredFinsetK K n).filter (fun P => Q^2∣P+h)).card ≤ qK K^(n-2*j) := by
    obtain ⟨hm,_,hd⟩ := mem_monicIrredFinsetK_iff.mp hQ
    let S := (univ : Finset (MonicDegK K n)).filter fun p => Q^2∣p.1+h
    have hs : ((monicIrredFinsetK K n).filter (fun P => Q^2∣P+h)) ⊆ S.image Subtype.val := by
      intro p hp
      obtain ⟨hpI,hpD⟩ := mem_filter.mp hp
      obtain ⟨hm',_,hd'⟩ := mem_monicIrredFinsetK_iff.mp hpI
      exact mem_image.mpr ⟨⟨p,hm',hd'⟩,mem_filter.mpr ⟨mem_univ _,hpD⟩,rfl⟩
    have dQ : (Q^2).natDegree=2*j := by rw [natDegree_pow,hd]
    have he : S.card=qK K^(n-2*j) := by
      simpa only [S,dQ,one_mul] using card_monicDegK_ap_dvd (N:=n) (Q:=1) (C:=h)
        (hm.pow 2) isCoprime_one_left (by rwa [dQ])
    exact (card_le_card hs).trans (card_image_le.trans_eq he)
  unfold primeMass
  rw [←Finset.sum_div,div_le_iff₀ hI]
  calc
    _ ≤ ∑ _Q ∈ monicIrredFinsetK K j, q^(n-2*j) := by
      apply sum_le_sum; intro Q hQ
      dsimp only [q];exact_mod_cast cap Q hQ
    _ ≤ q^j*q^(n-2*j) := by
      rw [sum_const,nsmul_eq_mul];gcongr
      dsimp only [q];exact_mod_cast prime_card_le_pow (K:=K) j
    _ = q^n*(q⁻¹)^j := by
      rw [←pow_add,inv_pow,←div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hq.ne'),←pow_add]
      congr 1;omega
    _ ≤ _ := by
      simpa only [q,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_right lb (pow_nonneg (inv_nonneg.mpr hq.le) j)

set_option maxHeartbeats 4000000 in
noncomputable def localBad (K : Type*) [Field K] [Fintype K] (Q : K[X]) : ℝ :=
  (((qK K : ℝ)^Q.natDegree)*((qK K : ℝ)^Q.natDegree-1))⁻¹

set_option maxHeartbeats 4000000 in
def FixedPrimeAP (K : Type*) [Field K] [Fintype K] (h : K[X]) : Prop :=
  ∀ S : Finset K[X], (∀ Q ∈ S, Q.Monic ∧ Irreducible Q ∧ ¬Q∣h) →
    Tendsto (fun n => primeMass K n (fun P => (∏ Q ∈ S, Q^2) ∣ P+h)) atTop
      (nhds (∏ Q ∈ S, localBad K Q))

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem square_product_dvd {S : Finset K[X]} (hs : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q)
    (f : K[X]) : (∏ Q ∈ S, Q^2) ∣ f ↔ ∀ Q ∈ S, Q^2 ∣ f := by
  constructor
  · intro h Q hQ
    exact dvd_trans (Finset.dvd_prod_of_mem (fun Q : K[X] => Q^2) hQ) h
  · apply Finset.prod_dvd_of_coprime
    intro p hp q hq hpq
    have hprime := (hs p hp).2
    have hcop : IsCoprime p q := hprime.coprime_iff_not_dvd.mpr fun h =>
      hpq (monic_prime_dvd_prime_eq (hs p hp).1 (hs q hq).1 hprime.prime (hs q hq).2.prime h)
    exact hcop.pow_left.pow_right

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem finite_prime_euler (h : K[X]) (hap : FixedPrimeAP K h) (S : Finset K[X])
    (hs : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q ∧ ¬Q ∣ h) :
    Tendsto (fun n => primeMass K n (fun P => ∀ Q∈ S, ¬Q^2 ∣ P+h)) atTop
      (nhds (∏ Q ∈ S, (1-localBad K Q))) := by
  classical
  let (p : Prop) : Decidable p := Classical.propDecidable _
  let term (T : Finset K[X]) (n : ℕ) := (-1:ℝ)^T.card *
    primeMass K n (fun P => ∀ Q ∈ T, Q^2 ∣ P+h)
  have hx (P : K[X]) (T : Finset K[X]) :
      (∏ Q ∈ T, if Q^2 ∣ P+h then (1:ℝ) else 0) =
        if ∀ Q∈ T, Q^2 ∣ P+h then 1 else 0 := by
    by_cases H : ∀ Q∈ T, Q^2 ∣ P+h
    · rw [ite_eq_left H]
      exact Finset.prod_eq_one fun i hi => ite_eq_left (H i hi)
    · rw [ite_eq_right H]
      push Not at H
      obtain ⟨Q,hQ,hn⟩ := H
      exact Finset.prod_eq_zero hQ (ite_eq_right hn)
  have he (P : K[X]) : (if ∀ Q∈ S, ¬Q^2 ∣ P+h then (1:ℝ) else 0) =
      ∑ T∈ S.powerset, (-1:ℝ)^T.card*(if ∀ Q∈ T,Q^2 ∣ P+h then 1 else 0) := by
    let a (Q : K[X]) : ℝ := if Q^2 ∣ P+h then 1 else 0
    have hp : (∏ Q∈ S, (1+(-1)*a Q)) = if ∀ Q∈ S, ¬Q^2 ∣ P+h then (1:ℝ) else 0 := by
      by_cases H : ∀ Q∈ S, ¬Q^2 ∣ P+h
      · rw [ite_eq_left H]
        exact Finset.prod_eq_one fun Q hQ => by simp [a,H Q hQ]
      · rw [ite_eq_right H]
        push Not at H
        obtain ⟨Q,hQ,hd⟩ := H
        exact Finset.prod_eq_zero hQ (by simp [a,hd])
    rw [← hp,Finset.prod_one_add]
    apply sum_congr rfl
    intro T _
    rw [Finset.prod_mul_distrib,prod_const,hx]
  have hmass n : primeMass K n (fun P => ∀ Q∈ S, ¬Q^2 ∣ P+h) =
      ∑ T ∈ S.powerset, term T n := by
    unfold term primeMass
    have co (p : K[X] → Prop) : (((monicIrredFinsetK K n).filter p).card : ℝ) =
        ∑ f ∈ monicIrredFinsetK K n, if p f then (1:ℝ) else 0 := by rw [sum_boole]
    simp_rw [co]
    change (∑ P ∈ monicIrredFinsetK K n, if ∀ Q∈ S, ¬Q^2∣P+h then (1:ℝ) else 0) / _ = _
    conv_lhs => enter [1,2,P]; rw [he P]
    rw [Finset.sum_comm,Finset.sum_div]
    apply sum_congr rfl
    intro T _
    rw [←Finset.mul_sum,mul_div_assoc]
  have hterm T (hT : T ∈ S.powerset) : Tendsto (term T) atTop
      (nhds ((-1:ℝ)^T.card * ∏ Q∈ T, localBad K Q)) := by
    have sub := Finset.mem_powerset.mp hT
    have H := hap T (fun Q hQ => hs Q (sub hQ))
    simp_rw [square_product_dvd (fun Q hQ => ⟨(hs Q (sub hQ)).1,(hs Q (sub hQ)).2.1⟩)] at H
    exact tendsto_const_nhds.mul H
  have hlim := tendsto_finsetSum S.powerset hterm
  simp_rw [hmass]
  convert hlim using 2
  simp_rw [sub_eq_add_neg,←neg_one_mul (localBad K _)]
  rw [Finset.prod_one_add]
  simp_rw [Finset.prod_mul_distrib,prod_const]

set_option maxHeartbeats 4000000 in
theorem geom_tail {u : ℝ} (hu : 0≤ u) (h1 : u<1) (k N : ℕ) :
    ∑ j ∈ Icc k N, u^j ≤ u^k/(1-u) := by
  by_cases h : k≤ N
  · rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simp only [pow_add,←mul_sum]
    rw [geom_sum_eq h1.ne]
    have hfrac : (u^(N+1-k)-1)/(u-1) ≤ 1/(1-u) := by
      rw [←neg_div_neg_eq,neg_sub,neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hu (N+1-k)]) (by linarith)
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hfrac (pow_nonneg hu k)
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty];positivity

set_option maxHeartbeats 4000000 in
theorem prime_tail_total (h : K[X]) (k n : ℕ) (hn : 0< n) :
    let u := (qK K : ℝ)⁻¹
    (∑ j ∈ Icc k (n/2), ∑ Q ∈ monicIrredFinsetK K j,
      primeMass K n (fun P => Q^2 ∣ P+h)) ≤
      64*u^k/(1-u) + 2*n*u^(n/4+1)/(1-u) := by
  classical
  intro u
  have hq := qK_cast_ge_two (K:=K)
  have hu : 0 ≤ u := by dsimp [u];positivity
  have h1 : u<1 := (inv_lt_one₀ (qK_cast_pos (K:=K))).mpr (by linarith)
  let b j := ∑ Q ∈ monicIrredFinsetK K j, primeMass K n (fun P => Q^2∣P+h)
  let U := Icc k (n/2)
  let V := U.filter (fun j => n/4< j)
  have hsub : V ⊆ Icc (n/4+1) (n/2) := by
    intro j hj
    obtain ⟨hx,hy⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨hy,(mem_Icc.mp hx).2⟩
  change ∑ j ∈ U, b j ≤ _
  calc
    _ ≤ ∑ j ∈ U, (64*u^j + (if n/4< j then 2*n*u^j else 0)) := by
      apply sum_le_sum
      intro j hj
      by_cases hh : n/4< j
      · rw [ite_eq_left hh]
        have hj' := (mem_Icc.mp hj).2
        exact (long_degree_tail h hn (by omega : 2*j≤ n)).trans (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right hh,add_zero]
        exact short_degree_tail h hn (by omega)
    _ = 64 * (∑ j ∈ U,u^j) + 2*n*(∑ j ∈ V,u^j) := by
      rw [sum_add_distrib,←Finset.sum_filter,←mul_sum,←mul_sum]
    _ ≤ _ := by
      rw [mul_div_assoc,mul_div_assoc (2*(n:ℝ))]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (geom_tail hu h1 _ _) (by norm_num)
      · exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun j _ _ => pow_nonneg hu j).trans (geom_tail hu h1 _ _)) (by positivity)

set_option maxHeartbeats 4000000 in
noncomputable def cutoffPrimes (K : Type*) [Field K] [Fintype K] (h : K[X]) (k : ℕ) :=
  (smoothPrimesK K k).filter (fun Q => ¬Q∣h)

set_option maxHeartbeats 4000000 in
noncomputable def finiteDensity (K : Type*) [Field K] [Fintype K] (h : K[X]) (k : ℕ) : ℝ :=
  ∏ Q∈ cutoffPrimes K h k, (1-localBad K Q)

set_option maxHeartbeats 4000000 in
noncomputable def squarefreeConstant (K : Type*) [Field K] [Fintype K] (h : K[X]) : ℝ :=
  ⨅ k : ℕ, finiteDensity K h k

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem local_range {Q : K[X]} (hi : Irreducible Q) : 0≤ localBad K Q ∧ localBad K Q≤1 := by
  have hd := Irreducible.natDegree_pos hi
  have hq : 2≤(qK K:ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hp : 2 ≤ (qK K:ℝ)^Q.natDegree := calc
    _ ≤ (qK K:ℝ)^1 := by simpa using hq
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hd
  unfold localBad
  have hu : 1 ≤ (qK K:ℝ)^Q.natDegree*((qK K:ℝ)^Q.natDegree-1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  exact ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ hu⟩

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem finiteDensity_tendsto (h : K[X]) :
    Tendsto (finiteDensity K h) atTop (nhds (squarefreeConstant K h)) := by
  have hb (k : ℕ) (Q : K[X]) (hQ : Q∈ cutoffPrimes K h k) : 0≤1-localBad K Q ∧ 1-localBad K Q≤1 := by
    obtain ⟨hn,hu⟩ := local_range ((mem_smoothPrimesK_iff.mp (mem_filter.mp hQ).1).2.1)
    exact ⟨by linarith,by linarith⟩
  apply tendsto_atTop_ciInf
  · intro k l hkl
    apply Finset.prod_le_prod_of_subset_of_le_one₀
    · intro Q hQ
      obtain ⟨hit,ok⟩ := mem_filter.mp hQ
      obtain ⟨m,i,d⟩ := mem_smoothPrimesK_iff.mp hit
      exact mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨m,i,d.trans hkl⟩,ok⟩
    · exact fun Q hQ => (hb l Q hQ).1
    · exact fun Q hQ _ => (hb l Q hQ).2
  · refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    exact Finset.prod_nonneg (fun Q hQ => (hb k Q hQ).1)

end SuperPolyChar2.Part46k

end Part46k0FinitePrimeSieve

