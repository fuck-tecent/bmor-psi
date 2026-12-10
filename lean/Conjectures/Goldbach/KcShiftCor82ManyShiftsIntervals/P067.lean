import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P050

/- Original component Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsEntireFunctionsHadamardFactorization.
Source SHA256 bd006a479f3556f73386ed0622d6915b010129fde2c3976df68d52a09813a4e9; Git blob 218a6fa8f337eef9bc57ee432eab849c166b31bb.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001
-- Ported from AnalyticNumberTheory.AnalyticTools.EntireFunctions.HadamardFactorization in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section
open Complex Filter Metric Set Topology
open scoped BigOperators
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open AnalyticNumberTheory.AnalyticTools.Gamma
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

private lemma list_prod_primary_differentiable (p : ℕ) (zs : List ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ (zs.map (fun a ↦ weierstrassPrimaryFactor p (z / a))).prod) := by
  induction zs with
  | nil => simp [differentiable_const]
  | cons a zs ih =>
    have hhead : Differentiable ℂ (fun z : ℂ ↦ weierstrassPrimaryFactor p (z / a)) :=
      (differentiable_weierstrassPrimaryFactor p).comp (differentiable_id.div_const a)
    simpa only [List.map_cons, List.prod_cons] using hhead.fun_mul ih

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
end

section
open Complex Filter Metric Set Topology
open scoped BigOperators
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open AnalyticNumberTheory.AnalyticTools.Gamma
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

theorem hadamard_factorization_of_zeros {f : ℂ → ℂ} {ρ : ℝ} {p : ℕ}
    (hf : Differentiable ℂ f) (hf_ne : f ≠ 0) (hρ : 0 ≤ ρ) (hord : EntireOrderLe f ρ)
    (hp : ρ < (p : ℝ) + 1) {a : ℕ → ℂ} (ha_ne : ∀ n, a n ≠ 0)
    (ha_fin : ∀ R : ℝ, ({n : ℕ | ‖a n‖ ≤ R}).Finite)
    (ha_card : ∀ z ≠ 0, ({n : ℕ | a n = z}).ncard = analyticOrderNatAt f z) :
    Summable (fun n : ℕ ↦ ‖a n‖ ^ (-((p + 1 : ℕ) : ℝ))) ∧
      ∃ Q : Polynomial ℂ, Q.natDegree ≤ p ∧ ∀ z : ℂ,
        f z = z ^ analyticOrderNatAt f 0 * Complex.exp (Q.eval z) * canonicalProduct a p z := by
  let m : ℕ := analyticOrderNatAt f 0
  obtain ⟨f₀, hf₀_diff, hf₀_at_0, hf₀_eq, hf₀_ord⟩ :=
    exists_div_pow_entire_of_differentiable hf hf_ne 0
  have hf_mul : ∀ z : ℂ, f z = z ^ m * f₀ z := fun z ↦ by simpa [m] using hf₀_eq z
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hf₀_at_0 (by rw [h0]; rfl)
  have hf₀_ord_bound : EntireOrderLe f₀ ρ := entireOrderLe_of_eq_pow_mul hf₀_diff hord hf_mul
  have ha_card₀ : ∀ z ≠ 0, ({n : ℕ | a n = z}).ncard = analyticOrderNatAt f₀ z := fun z hz ↦
    (ha_card z hz).trans (hf₀_ord z hz).symm
  have hsum_p1 : Summable (fun n : ℕ ↦ ‖a n‖ ^ (-((p + 1 : ℕ) : ℝ))) := by
    have hlt : ρ < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hp
    exact summable_norm_rpow_neg_of_enumeration hf₀_diff hρ hf₀_ord_bound hf₀_at_0 hlt
      ha_ne ha_fin ha_card₀
  have hP_diff := differentiable_canonicalProduct ha_ne hsum_p1
  have hP_ne : canonicalProduct a p ≠ 0 := fun h0 ↦
    (by simp [canonicalProduct, weierstrassPrimaryFactor_at_zero] : canonicalProduct a p 0 ≠ 0)
      (by rw [h0]; rfl)
  have hP_ord := analyticOrderNatAt_canonicalProduct_eq ha_ne hsum_p1
  have hord_eq : ∀ z : ℂ, analyticOrderNatAt f₀ z = analyticOrderNatAt (canonicalProduct a p) z := by
    intro z
    rcases eq_or_ne z 0 with rfl | hzc
    · have : analyticOrderAt f₀ 0 = 0 :=
        ((hf₀_diff.differentiableOn.analyticOnNhd isOpen_univ) 0 (mem_univ 0)).analyticOrderAt_eq_zero.mpr hf₀_at_0
      rw [hP_ord.1]
      simp [analyticOrderNatAt, this]
    · rw [← ha_card₀ z hzc, hP_ord.2 z hzc]
  obtain ⟨h, hh_diff, hh_ne, hh_mul⟩ :=
    quotient_entire_ne_zero_of_eq_analyticOrderNatAt hf₀_diff hf₀_ne hP_diff hP_ne hord_eq
  obtain ⟨g, hg_diff, hg_exp⟩ := exists_cexp_eq_of_differentiable_ne_zero hh_diff hh_ne
  let α : ℝ := (max ρ (p : ℝ) + ((p : ℝ) + 1)) / 2
  have hmax_lt : max ρ (p : ℝ) < (p : ℝ) + 1 := max_lt hp (by linarith)
  have hρ_lt_α : ρ < α := (le_max_left ρ (p : ℝ)).trans_lt (by dsimp only [α]; linarith)
  have hp_lt_α : (p : ℝ) < α := (le_max_right ρ (p : ℝ)).trans_lt (by dsimp only [α]; linarith)
  have hα_lt : α < (p : ℝ) + 1 := by dsimp only [α]; linarith
  have hα_nonneg : 0 ≤ α := hρ.trans hρ_lt_α.le
  obtain ⟨C_low, _, hlow⟩ := exists_circle_canonicalProduct_lower_bound hf₀_diff hf₀_ord_bound hf₀_at_0
    hρ_lt_α hp_lt_α hα_lt ha_ne ha_fin ha_card₀
  obtain ⟨C_f, _, hbound_f⟩ := hf₀_ord_bound.norm_le (sub_pos.mpr hρ_lt_α)
  let C_g : ℝ := max (Real.log (max C_f 1)) 0 + 1 + C_low
  have h_sph : ∀ᶠ R : ℝ in atTop, ∃ r : ℝ, R ≤ r ∧
      ∀ w ∈ Metric.sphere (0 : ℂ) r, (g w).re ≤ C_g * r ^ α := by
    filter_upwards [hlow, Filter.eventually_ge_atTop (1 : ℝ)] with R hr_ex hR_one
    obtain ⟨r, hr_mem, hr_low⟩ := hr_ex
    refine ⟨r, hr_mem.1, fun w hw ↦ ?_⟩
    have hr_one : 1 ≤ r := hR_one.trans hr_mem.1
    have hwn : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hP_pos : 0 < ‖canonicalProduct a p w‖ :=
      lt_of_lt_of_le (Real.exp_pos _) (hr_low w hw)
    have h_f_le : ‖f₀ w‖ ≤ max C_f 1 * Real.exp (r ^ α) := by
      have hb := hbound_f w
      have hexp_eq : ρ + (α - ρ) = α := by ring
      rw [hwn, hexp_eq] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C_f 1) (Real.exp_pos _).le)
    have h_h_le : ‖h w‖ ≤ max C_f 1 * Real.exp ((1 + C_low) * r ^ α) := by
      have heq : ‖h w‖ = ‖f₀ w‖ / ‖canonicalProduct a p w‖ := by
        rw [hh_mul w, norm_mul, mul_div_cancel_left₀ _ hP_pos.ne']
      rw [heq]
      calc
        ‖f₀ w‖ / ‖canonicalProduct a p w‖
          ≤ (max C_f 1 * Real.exp (r ^ α)) / Real.exp (-C_low * r ^ α) :=
              div_le_div₀ (by positivity) h_f_le (Real.exp_pos _) (hr_low w hw)
        _ = max C_f 1 * Real.exp ((1 + C_low) * r ^ α) := by
              rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
              congr 2; ring
    have hre_le : (g w).re ≤ Real.log (max C_f 1) + (1 + C_low) * r ^ α := by
      have hC_pos : 0 < max C_f 1 := zero_lt_one.trans_le (le_max_right C_f 1)
      have h_exp : Real.exp (g w).re ≤ Real.exp (Real.log (max C_f 1) + (1 + C_low) * r ^ α) := by
        rw [← Complex.norm_exp, ← hg_exp w, Real.exp_add, Real.exp_log hC_pos]
        exact h_h_le
      exact Real.exp_le_exp.mp h_exp
    have hr_pow_ge : 1 ≤ r ^ α := Real.one_le_rpow hr_one hα_nonneg
    have hlin : Real.log (max C_f 1) ≤ max (Real.log (max C_f 1)) 0 * r ^ α :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hr_pow_ge)
    dsimp only [C_g]
    nlinarith
  obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_polynomial_of_re_le_rpow hg_diff hα_nonneg hα_lt h_sph
  refine ⟨hsum_p1, Q, hQ_deg, fun z ↦ ?_⟩
  rw [hf_mul z, hh_mul z, hg_exp z, hQ_eq z]
  dsimp only [m]
  ring

private lemma list_count_flatMap_replicate {l : List ℂ} (hl : l.Nodup) (m : ℂ → ℕ) (z : ℂ) :
    (l.flatMap (fun a ↦ List.replicate (m a) a)).count z = if z ∈ l then m z else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, ih hl.2, List.count_replicate]
    by_cases haz : a = z
    · subst haz
      simp [hl.1]
    · simp [haz, Ne.symm haz]

theorem hadamard_factorization {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hf_ne : f ≠ 0) (hρ : 0 ≤ ρ) (hord : EntireOrderLe f ρ) :
    (∃ (zs : List ℂ) (Q : Polynomial ℂ), Q.natDegree ≤ Nat.floor ρ ∧
      (∀ a ∈ zs, a ≠ 0) ∧ (∀ z ≠ 0, zs.count z = analyticOrderNatAt f z) ∧
      (∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (Q.eval z) *
        (zs.map (fun a ↦ weierstrassPrimaryFactor (Nat.floor ρ) (z / a))).prod)) ∨
    (∃ (a : ℕ → ℂ) (Q : Polynomial ℂ), Q.natDegree ≤ Nat.floor ρ ∧
      (∀ n, a n ≠ 0) ∧ (∀ R : ℝ, ({n : ℕ | ‖a n‖ ≤ R}).Finite) ∧
      (∀ z ≠ 0, ({n : ℕ | a n = z}).ncard = analyticOrderNatAt f z) ∧
      Summable (fun n : ℕ ↦ ‖a n‖ ^ (-((Nat.floor ρ + 1 : ℕ) : ℝ))) ∧
      (∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (Q.eval z) *
        canonicalProduct a (Nat.floor ρ) z)) := by
  classical
  let p : ℕ := Nat.floor ρ
  have hp_lt : ρ < (p : ℝ) + 1 := Nat.lt_floor_add_one ρ
  obtain ⟨f₀, hf₀_diff, hf₀_at_0, hf₀_eq, hf₀_ord⟩ :=
    exists_div_pow_entire_of_differentiable hf hf_ne 0
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hf₀_at_0 (by rw [h0]; rfl)
  let Zset : Set ℂ := {z : ℂ | z ≠ 0 ∧ f₀ z = 0}
  have hf₀_zero_iff : ∀ z ≠ 0, f₀ z = 0 ↔ f z = 0 := by
    intro z hzc
    rw [hf₀_eq z, sub_zero]
    exact mul_eq_zero_iff_left (pow_ne_zero _ hzc) |>.symm
  by_cases hfin : Zset.Finite
  · left
    let S : Finset ℂ := hfin.toFinset
    let zs : List ℂ := S.toList.flatMap (fun z ↦ List.replicate (analyticOrderNatAt f z) z)
    have hzs_ne : ∀ a ∈ zs, a ≠ 0 := by
      intro a ha
      rw [List.mem_flatMap] at ha
      obtain ⟨b, hbS, hba⟩ := ha
      rw [List.mem_replicate] at hba
      rw [hba.2]
      have hb_set : b ∈ Zset := hfin.mem_toFinset.mp (Finset.mem_toList.mp hbS)
      exact hb_set.1
    have hzs_count : ∀ z ≠ 0, zs.count z = analyticOrderNatAt f z := by
      intro z hzc
      dsimp only [zs]
      rw [list_count_flatMap_replicate (Finset.nodup_toList S)]
      by_cases hzS : z ∈ S.toList
      · simp [hzS]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hzS h)]
        have hz_not_mem : z ∉ Zset := by
          intro hmem
          exact hzS (Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hmem))
        have hfz_ne : f₀ z ≠ 0 := fun h0 ↦ hz_not_mem ⟨hzc, h0⟩
        have hfz_orig : f z ≠ 0 := (hf₀_zero_iff z hzc).not.mp hfz_ne
        have : analyticOrderAt f z = 0 :=
          ((hf.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)).analyticOrderAt_eq_zero.mpr hfz_orig
        simp [analyticOrderNatAt, this]
    obtain ⟨_, Q, hQ_deg, hQ_form⟩ :=
      hadamard_factorization_of_finite_zeros hf hf_ne hρ hord hp_lt hzs_ne hzs_count
    exact ⟨zs, Q, hQ_deg, hzs_ne, hzs_count, hQ_form⟩
  · right
    have hZset_inf : Zset.Infinite := hfin
    have hZset_countable : Zset.Countable := by
      have hsub : Zset ⊆ ⋃ N : ℕ, zeroSet f₀ 0 (N + 1 : ℝ) := by
        intro z hz
        obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
        refine Set.mem_iUnion.mpr ⟨N, ?_⟩
        rw [mem_zeroSet, Metric.mem_closedBall, dist_zero_right]
        exact ⟨by linarith, hz.2⟩
      refine (Set.countable_iUnion fun N : ℕ ↦ ?_).mono hsub
      have hf₀_an : AnalyticOnNhd ℂ f₀ (Metric.closedBall 0 (N + 1 : ℝ)) :=
        (hf₀_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
      exact (zeroSet_finite (by positivity) hf₀_an hf₀_at_0).countable
    let Zsub := {z : ℂ // z ∈ Zset}
    have : Countable Zsub := hZset_countable.to_subtype
    have : Infinite Zsub := hZset_inf.to_subtype
    let Zmult := Σ z : Zsub, Fin (analyticOrderNatAt f z.1)
    have : Countable Zmult := inferInstance
    have h_pos_ord : ∀ z : Zsub, 0 < analyticOrderNatAt f z.1 := by
      intro z
      have hfz : f z.1 = 0 := (hf₀_zero_iff z.1 z.2.1).mp z.2.2
      have hne0 : analyticOrderAt f z.1 ≠ 0 :=
        ((hf.differentiableOn.analyticOnNhd isOpen_univ) z.1 (mem_univ z.1)).analyticOrderAt_ne_zero.mpr hfz
      have htop : analyticOrderAt f z.1 ≠ ⊤ :=
        analyticOrderAt_ne_top_of_differentiable_ne_zero hf hf_ne z.1
      rw [← Nat.cast_analyticOrderNatAt htop] at hne0
      exact Nat.pos_of_ne_zero (by simpa using hne0)
    have : Infinite Zmult := by
      let inj : Zsub → Zmult := fun z ↦ ⟨z, ⟨0, h_pos_ord z⟩⟩
      refine Infinite.of_injective inj fun z₁ z₂ heq ↦ ?_
      exact congrArg Sigma.fst heq
    let e : ℕ ≃ Zmult := Classical.arbitrary (ℕ ≃ Zmult)
    let a : ℕ → ℂ := fun n ↦ (e n).1.1
    have ha_ne : ∀ n, a n ≠ 0 := fun n ↦ (e n).1.2.1
    have ha_fin : ∀ R : ℝ, ({n : ℕ | ‖a n‖ ≤ R}).Finite := by
      intro R
      have hf_an : AnalyticOnNhd ℂ f₀ (Metric.closedBall 0 (max R 0)) :=
        (hf₀_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
      let Sfin : Finset ℂ := (zeroSet_finite (le_max_right R 0) hf_an hf₀_at_0).toFinset
      let Bfin : Finset (ℂ × ℕ) :=
        Sfin.biUnion fun z ↦ (Finset.range (analyticOrderNatAt f z)).image fun k ↦ (z, k)
      let φ : ℕ → ℂ × ℕ := fun n ↦ ((e n).1.1, (e n).2.1)
      have hZmult_ext : ∀ x y : Zmult, x.1.1 = y.1.1 → x.2.1 = y.2.1 → x = y := by
        rintro ⟨z₁, k₁⟩ ⟨z₂, k₂⟩ h1 h2
        have hz : z₁ = z₂ := Subtype.ext h1
        subst hz
        exact congrArg (Sigma.mk z₁) (Fin.ext h2)
      have hφ_inj : Function.Injective φ := by
        intro n₁ n₂ heq
        simp only [φ, Prod.mk.injEq] at heq
        exact e.injective (hZmult_ext (e n₁) (e n₂) heq.1 heq.2)
      have hsub : {n : ℕ | ‖a n‖ ≤ R} ⊆ φ ⁻¹' (Bfin : Set (ℂ × ℕ)) := by
        intro n hn
        rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_biUnion]
        refine ⟨(e n).1.1, ?_, Finset.mem_image.mpr ⟨(e n).2.1, Finset.mem_range.mpr (e n).2.2, rfl⟩⟩
        rw [Set.Finite.mem_toFinset, mem_zeroSet, Metric.mem_closedBall, dist_zero_right]
        exact ⟨hn.trans (le_max_left R 0), (e n).1.2.2⟩
      exact (Bfin.finite_toSet.preimage hφ_inj.injOn).subset hsub
    have ha_card : ∀ z ≠ 0, ({n : ℕ | a n = z}).ncard = analyticOrderNatAt f z := by
      intro z hzc
      by_cases hz_mem : z ∈ Zset
      · let g_map : Fin (analyticOrderNatAt f z) → ℕ := fun k ↦ e.symm ⟨⟨z, hz_mem⟩, k⟩
        have hg_inj : Function.Injective g_map := by
          intro k₁ k₂ heq
          have he := congrArg e heq
          dsimp only [g_map] at he
          simp only [Equiv.apply_symm_apply] at he
          exact Sigma.ext_iff.mp he |>.2 |> eq_of_heq
        have hrange : {n : ℕ | a n = z} = Set.range g_map := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_range, g_map, a]
          constructor
          · intro hanz
            rcases he : e n with ⟨⟨w, hw⟩, k⟩
            simp only [he] at hanz
            subst hanz
            refine ⟨k, ?_⟩
            apply e.symm_apply_eq.mpr
            exact he.symm
          · rintro ⟨k, rfl⟩
            simp
        rw [hrange, Set.ncard_range_of_injective hg_inj]
        simp
      · have hempty : {n : ℕ | a n = z} = ∅ := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hanz
          exact hz_mem (hanz ▸ (e n).1.2)
        have hfz_ne : f z ≠ 0 := by
          intro h0
          exact hz_mem ⟨hzc, (hf₀_zero_iff z hzc).mpr h0⟩
        have hord0 : analyticOrderAt f z = 0 :=
          ((hf.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)).analyticOrderAt_eq_zero.mpr hfz_ne
        rw [hempty, Set.ncard_empty]
        simp [analyticOrderNatAt, hord0]
    obtain ⟨hsum, Q, hQ_deg, hQ_form⟩ :=
      hadamard_factorization_of_zeros hf hf_ne hρ hord hp_lt ha_ne ha_fin ha_card
    exact ⟨a, Q, hQ_deg, ha_ne, ha_fin, ha_card, hsum, hQ_form⟩

theorem hadamard_factorization_of_zeros_genus_zero {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hf_ne : f ≠ 0) (hρ : 0 ≤ ρ) (hord : EntireOrderLe f ρ)
    (hρ1 : ρ < 1) {a : ℕ → ℂ} (ha_ne : ∀ n, a n ≠ 0)
    (ha_fin : ∀ R : ℝ, ({n : ℕ | ‖a n‖ ≤ R}).Finite)
    (ha_card : ∀ z ≠ 0, ({n : ℕ | a n = z}).ncard = analyticOrderNatAt f z) :
    Summable (fun n : ℕ ↦ ‖a n‖ ^ (-1 : ℝ)) ∧
      ∃ A : ℂ, ∀ z : ℂ,
        f z = z ^ analyticOrderNatAt f 0 * Complex.exp A * canonicalProduct a 0 z := by
  have hp0 : ρ < ((0 : ℕ) : ℝ) + 1 := by simpa using hρ1
  obtain ⟨hsum, Q, hQ_deg, hform⟩ :=
    hadamard_factorization_of_zeros hf hf_ne hρ hord (p := 0) hp0 ha_ne ha_fin ha_card
  have hQ_eval : ∀ z : ℂ, Q.eval z = Q.coeff 0 := fun z ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
    simp
  refine ⟨by simpa using hsum, Q.coeff 0, fun z ↦ ?_⟩
  simpa [hQ_eval z] using hform z

theorem hadamard_factorization_genus_zero {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hf_ne : f ≠ 0) (hρ : 0 ≤ ρ) (hord : EntireOrderLe f ρ)
    (hρ1 : ρ < 1) :
    (∃ (zs : List ℂ) (A : ℂ),
      (∀ a ∈ zs, a ≠ 0) ∧ (∀ z ≠ 0, zs.count z = analyticOrderNatAt f z) ∧
      (∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp A *
        (zs.map (fun a ↦ 1 - z / a)).prod)) ∨
    (∃ (a : ℕ → ℂ) (A : ℂ),
      (∀ n, a n ≠ 0) ∧ (∀ R : ℝ, ({n : ℕ | ‖a n‖ ≤ R}).Finite) ∧
      (∀ z ≠ 0, ({n : ℕ | a n = z}).ncard = analyticOrderNatAt f z) ∧
      Summable (fun n : ℕ ↦ ‖a n‖ ^ (-1 : ℝ)) ∧
      (∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp A * canonicalProduct a 0 z)) := by
  have hfloor : Nat.floor ρ = 0 := Nat.floor_eq_zero.mpr hρ1
  rcases hadamard_factorization hf hf_ne hρ hord with
    ⟨zs, Q, hQ_deg, hzs_ne, hzs_count, hform⟩ |
    ⟨a, Q, hQ_deg, ha_ne, ha_fin, ha_card, hsum, hform⟩
  · left
    rw [hfloor] at hQ_deg hform
    have hQ_eval : ∀ z : ℂ, Q.eval z = Q.coeff 0 := fun z ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
      simp
    refine ⟨zs, Q.coeff 0, hzs_ne, hzs_count, fun z ↦ ?_⟩
    simpa [hQ_eval z] using hform z
  · right
    rw [hfloor] at hQ_deg hsum hform
    have hQ_eval : ∀ z : ℂ, Q.eval z = Q.coeff 0 := fun z ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
      simp
    refine ⟨a, Q.coeff 0, ha_ne, ha_fin, ha_card, by simpa using hsum, fun z ↦ ?_⟩
    simpa [hQ_eval z] using hform z

theorem hadamard_factorization_of_zeros_genus_one {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hf_ne : f ≠ 0) (hρ : 0 ≤ ρ) (hord : EntireOrderLe f ρ)
    (hρ2 : ρ < 2) {a : ℕ → ℂ} (ha_ne : ∀ n, a n ≠ 0)
    (ha_fin : ∀ R : ℝ, ({n : ℕ | ‖a n‖ ≤ R}).Finite)
    (ha_card : ∀ z ≠ 0, ({n : ℕ | a n = z}).ncard = analyticOrderNatAt f z) :
    Summable (fun n : ℕ ↦ ‖a n‖ ^ (-2 : ℝ)) ∧
      ∃ A B : ℂ, ∀ z : ℂ,
        f z = z ^ analyticOrderNatAt f 0 * Complex.exp (A + B * z) * canonicalProduct a 1 z := by
  obtain ⟨hsum, Q, hQ_deg, hform⟩ :=
    hadamard_factorization_of_zeros hf hf_ne hρ hord (p := 1) (by norm_num; linarith)
      ha_ne ha_fin ha_card
  have hQ_eval : ∀ z : ℂ, Q.eval z = Q.coeff 0 + Q.coeff 1 * z := fun z ↦ by
    rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
    simp [Finset.sum_range_succ]
  refine ⟨by simpa using hsum, Q.coeff 0, Q.coeff 1, fun z ↦ ?_⟩
  simpa [hQ_eval z] using hform z

theorem hadamard_factorization_genus_one {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hf_ne : f ≠ 0) (hρ : 0 ≤ ρ) (hord : EntireOrderLe f ρ)
    (hρ2 : ρ < 2) :
    (∃ (zs : List ℂ) (A B : ℂ),
      (∀ a ∈ zs, a ≠ 0) ∧ (∀ z ≠ 0, zs.count z = analyticOrderNatAt f z) ∧
      (∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (A + B * z) *
        (zs.map (fun a ↦ weierstrassPrimaryFactor 1 (z / a))).prod)) ∨
    (∃ (a : ℕ → ℂ) (A B : ℂ),
      (∀ n, a n ≠ 0) ∧ (∀ R : ℝ, ({n : ℕ | ‖a n‖ ≤ R}).Finite) ∧
      (∀ z ≠ 0, ({n : ℕ | a n = z}).ncard = analyticOrderNatAt f z) ∧
      Summable (fun n : ℕ ↦ ‖a n‖ ^ (-2 : ℝ)) ∧
      (∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (A + B * z) *
        canonicalProduct a 1 z)) := by
  classical
  obtain ⟨f₀, hf₀_diff, hf₀_at_0, hf₀_eq, hf₀_ord⟩ :=
    exists_div_pow_entire_of_differentiable hf hf_ne 0
  have hf₀_zero_iff : ∀ z ≠ 0, f₀ z = 0 ↔ f z = 0 := by
    intro z hzc
    rw [hf₀_eq z, sub_zero]
    exact mul_eq_zero_iff_left (pow_ne_zero _ hzc) |>.symm
  let Zset : Set ℂ := {z : ℂ | z ≠ 0 ∧ f₀ z = 0}
  by_cases hfin : Zset.Finite
  · left
    let S : Finset ℂ := hfin.toFinset
    let zs : List ℂ := S.toList.flatMap (fun z ↦ List.replicate (analyticOrderNatAt f z) z)
    have hzs_ne : ∀ a ∈ zs, a ≠ 0 := by
      intro a ha
      rw [List.mem_flatMap] at ha
      obtain ⟨b, hbS, hba⟩ := ha
      rw [List.mem_replicate] at hba
      rw [hba.2]
      exact (hfin.mem_toFinset.mp (Finset.mem_toList.mp hbS)).1
    have hzs_count : ∀ z ≠ 0, zs.count z = analyticOrderNatAt f z := by
      intro z hzc
      dsimp only [zs]
      rw [list_count_flatMap_replicate (Finset.nodup_toList S)]
      by_cases hzS : z ∈ S.toList
      · simp [hzS]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hzS h)]
        have hz_not_mem : z ∉ Zset := fun hmem ↦
          hzS (Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hmem))
        have hfz_orig : f z ≠ 0 := (hf₀_zero_iff z hzc).not.mp (fun h0 ↦ hz_not_mem ⟨hzc, h0⟩)
        have : analyticOrderAt f z = 0 :=
          ((hf.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)).analyticOrderAt_eq_zero.mpr hfz_orig
        simp [analyticOrderNatAt, this]
    obtain ⟨_, Q, hQ_deg, hQ_form⟩ :=
      hadamard_factorization_of_finite_zeros hf hf_ne hρ hord (p := 1) (by norm_num; linarith)
        hzs_ne hzs_count
    have hQ_eval : ∀ z : ℂ, Q.eval z = Q.coeff 0 + Q.coeff 1 * z := fun z ↦ by
      rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
      simp [Finset.sum_range_succ]
    refine ⟨zs, Q.coeff 0, Q.coeff 1, hzs_ne, hzs_count, fun z ↦ ?_⟩
    simpa [hQ_eval z] using hQ_form z
  · right
    rcases hadamard_factorization hf hf_ne hρ hord with
      ⟨zs, _, _, hzs_ne, hzs_count, _⟩ |
      ⟨a, _, _, ha_ne, ha_fin, ha_card, _, _⟩
    · exfalso
      apply hfin
      have hsub : Zset ⊆ zs.toFinset := by
        intro z hz
        have hfz : f z = 0 := (hf₀_zero_iff z hz.1).mp hz.2
        have hne0 : analyticOrderAt f z ≠ 0 :=
          ((hf.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)).analyticOrderAt_ne_zero.mpr hfz
        have htop : analyticOrderAt f z ≠ ⊤ :=
          analyticOrderAt_ne_top_of_differentiable_ne_zero hf hf_ne z
        have hpos : 0 < zs.count z := by
          rw [hzs_count z hz.1]
          rw [← Nat.cast_analyticOrderNatAt htop] at hne0
          exact Nat.pos_of_ne_zero (by simpa using hne0)
        exact List.mem_toFinset.mpr (List.count_pos_iff.mp hpos)
      exact zs.toFinset.finite_toSet.subset hsub
    · obtain ⟨hsum, A, B, hform⟩ :=
        hadamard_factorization_of_zeros_genus_one hf hf_ne hρ hord hρ2 ha_ne ha_fin ha_card
      exact ⟨a, A, B, ha_ne, ha_fin, ha_card, hsum, hform⟩

private lemma logDeriv_fun_mul_aux (f g : ℂ → ℂ) (z : ℂ) (hf_ne : f z ≠ 0) (hg_ne : g z ≠ 0)
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    logDeriv (fun w ↦ f w * g w) z = logDeriv f z + logDeriv g z := by
  rw [logDeriv_apply, logDeriv_apply, logDeriv_apply, (hf.hasDerivAt.fun_mul hg.hasDerivAt).deriv]
  field_simp [hf_ne, hg_ne]

theorem logDeriv_weierstrassPrimaryFactor_div (p : ℕ) {a z : ℂ} (ha : a ≠ 0) (hza : z ≠ a) :
    logDeriv (fun w ↦ weierstrassPrimaryFactor p (w / a)) z =
      1 / (z - a) + ∑ k ∈ Finset.Icc 1 p, z ^ (k - 1) / a ^ k := by
  let S : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.Icc 1 p, (w / a) ^ k / (k : ℂ)
  let dS : ℂ := ∑ k ∈ Finset.Icc 1 p, z ^ (k - 1) / a ^ k
  have hS_deriv : HasDerivAt S dS z := by
    have hterm : ∀ k ∈ Finset.Icc 1 p,
        HasDerivAt (fun w : ℂ ↦ (w / a) ^ k / (k : ℂ)) (z ^ (k - 1) / a ^ k) z := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hdiv : HasDerivAt (fun w : ℂ ↦ w / a) (1 / a) z := by
        simpa using (hasDerivAt_id z).div_const a
      have hpow : HasDerivAt (fun w : ℂ ↦ (w / a) ^ k)
          (((k : ℂ) * (z / a) ^ (k - 1)) * (1 / a)) z := by
        simpa using hdiv.fun_pow k
      have hfin := hpow.div_const (k : ℂ)
      have hval : (((k : ℂ) * (z / a) ^ (k - 1)) * (1 / a)) / (k : ℂ) = z ^ (k - 1) / a ^ k := by
        have ha_pow : a ^ k = a ^ (k - 1) * a := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        rw [div_pow, ha_pow]
        field_simp [ha, hkc]
      rwa [hval] at hfin
    simpa [S, dS] using HasDerivAt.fun_sum hterm
  have hlin_deriv : HasDerivAt (fun w : ℂ ↦ 1 - w / a) (-(1 / a)) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).div_const a)
  have hfull_deriv : HasDerivAt (fun w ↦ weierstrassPrimaryFactor p (w / a))
      ((-(1 / a)) * Complex.exp (S z) + (1 - z / a) * (Complex.exp (S z) * dS)) z :=
    hlin_deriv.fun_mul hS_deriv.cexp
  have h1sub_ne : 1 - z / a ≠ 0 := by
    intro h0
    apply hza
    exact (div_eq_one_iff_eq ha).mp (sub_eq_zero.mp h0).symm
  rw [logDeriv_apply, hfull_deriv.deriv]
  simp only [weierstrassPrimaryFactor]
  change ((-(1 / a)) * Complex.exp (S z) + (1 - z / a) * (Complex.exp (S z) * dS)) /
      ((1 - z / a) * Complex.exp (S z)) = 1 / (z - a) + dS
  have hexp_ne : Complex.exp (S z) ≠ 0 := Complex.exp_ne_zero _
  have hz_sub_ne : z - a ≠ 0 := sub_ne_zero.mpr hza
  field_simp [ha, h1sub_ne, hexp_ne, hz_sub_ne]
  ring

theorem logDeriv_canonicalProduct_eq_tsum {a : ℕ → ℂ} {p : ℕ}
    (ha_ne : ∀ n, a n ≠ 0)
    (hsum : Summable (fun n : ℕ ↦ ‖a n‖ ^ (-((p + 1 : ℕ) : ℝ))))
    {z : ℂ} (hz_ne : ∀ n, z ≠ a n) :
    logDeriv (canonicalProduct a p) z =
      ∑' n : ℕ, (1 / (z - a n) + ∑ k ∈ Finset.Icc 1 p, z ^ (k - 1) / a n ^ k) := by
  let term : ℕ → ℂ → ℂ := fun n w ↦ weierstrassPrimaryFactor p (w / a n) - 1
  have hterm_diff : ∀ n, DifferentiableOn ℂ (term n) univ := fun n ↦
    (((differentiable_weierstrassPrimaryFactor p).comp
      (differentiable_id.div_const (a n))).sub_const 1).differentiableOn
  have htend_norm := tendsto_norm_atTop_of_summable ha_ne (Nat.cast_pos.mpr (Nat.succ_pos p)) hsum
  have hbound : ∀ K ⊆ (univ : Set ℂ), IsCompact K →
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ n in atTop, ∀ w ∈ K, ‖term n w‖ ≤ u n := by
    intro K _ hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
    let R : ℝ := max R₀ 1
    have hR_ge : 1 ≤ R := le_max_right R₀ 1
    have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
    refine ⟨fun n ↦ (2 * R ^ (p + 1)) * ‖a n‖ ^ (-((p + 1 : ℕ) : ℝ)), hsum.mul_left _, ?_⟩
    filter_upwards [htend_norm.eventually_ge_atTop (2 * R)] with n hn w hwK
    have hw_norm : ‖w‖ ≤ R := by
      have hw_cb := hR₀ hwK
      rw [Metric.mem_closedBall, dist_zero_right] at hw_cb
      exact hw_cb.trans (le_max_left R₀ 1)
    have han_pos : 0 < ‖a n‖ := norm_pos_iff.mpr (ha_ne n)
    have hdiv_half : ‖w / a n‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ han_pos]
      linarith
    refine (norm_weierstrassPrimaryFactor_sub_one_le p hdiv_half).trans ?_
    rw [norm_div, div_pow, div_eq_mul_inv]
    have hpow : ‖w‖ ^ (p + 1) ≤ R ^ (p + 1) := pow_le_pow_left₀ (norm_nonneg w) hw_norm (p + 1)
    have hinv_eq : (‖a n‖ ^ (p + 1))⁻¹ = ‖a n‖ ^ (-((p + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast ‖a n‖ (p + 1), Real.rpow_neg (norm_nonneg _)]
    rw [hinv_eq]
    have hinv_nonneg : 0 ≤ ‖a n‖ ^ (-((p + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    calc
      2 * (‖w‖ ^ (p + 1) * ‖a n‖ ^ (-((p + 1 : ℕ) : ℝ)))
        = (2 * ‖w‖ ^ (p + 1)) * ‖a n‖ ^ (-((p + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (2 * R ^ (p + 1)) * ‖a n‖ ^ (-((p + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) hinv_nonneg
  have hne_z : ∀ n, 1 + term n z ≠ 0 := by
    intro n
    simp only [term, add_sub_cancel, ne_eq, weierstrassPrimaryFactor_eq_zero_iff,
      div_eq_one_iff_eq (ha_ne n)]
    exact hz_ne n
  have hdiv_eq := deriv_tprod_nat_one_add_div_eq_tsum isOpen_univ hterm_diff hbound (mem_univ z) hne_z
  have hprod_eq : (fun w : ℂ ↦ ∏' n : ℕ, (1 + term n w)) = canonicalProduct a p := by
    ext w
    simp [term, canonicalProduct]
  have hprod_z : ∏' n : ℕ, (1 + term n z) = canonicalProduct a p z := congrFun hprod_eq z
  rw [hprod_eq, hprod_z, ← logDeriv_apply] at hdiv_eq
  rw [hdiv_eq]
  refine tsum_congr fun n ↦ ?_
  have hdiff_fac : DifferentiableAt ℂ (fun w ↦ weierstrassPrimaryFactor p (w / a n)) z :=
    ((differentiable_weierstrassPrimaryFactor p).comp (differentiable_id.div_const (a n))) z
  have hd_sub : deriv (term n) z = deriv (fun w ↦ weierstrassPrimaryFactor p (w / a n)) z :=
    (hdiff_fac.hasDerivAt.sub_const 1).deriv
  have h1add : 1 + term n z = weierstrassPrimaryFactor p (z / a n) := by simp [term]
  rw [hd_sub, h1add, ← logDeriv_apply]
  exact logDeriv_weierstrassPrimaryFactor_div p (ha_ne n) (hz_ne n)

theorem deriv_canonicalProduct_div_eq_tsum {a : ℕ → ℂ} {p : ℕ}
    (ha_ne : ∀ n, a n ≠ 0)
    (hsum : Summable (fun n : ℕ ↦ ‖a n‖ ^ (-((p + 1 : ℕ) : ℝ))))
    {z : ℂ} (hz_ne : ∀ n, z ≠ a n) :
    deriv (canonicalProduct a p) z / canonicalProduct a p z =
      ∑' n : ℕ, (1 / (z - a n) + ∑ k ∈ Finset.Icc 1 p, z ^ (k - 1) / a n ^ k) := by
  simpa [logDeriv_apply] using logDeriv_canonicalProduct_eq_tsum ha_ne hsum hz_ne

private lemma logDeriv_list_prod_primary (p : ℕ) (zs : List ℂ) {z : ℂ}
    (h : ∀ a ∈ zs, a ≠ 0 ∧ z ≠ a) :
    logDeriv (fun w ↦ (zs.map (fun a ↦ weierstrassPrimaryFactor p (w / a))).prod) z =
      (zs.map (fun a ↦ 1 / (z - a) + ∑ k ∈ Finset.Icc 1 p, z ^ (k - 1) / a ^ k)).sum := by
  induction zs with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    rw [logDeriv_apply, deriv_const, zero_div]
  | cons a zs ih =>
    have ha_ne : a ≠ 0 := (h a (by simp)).1
    have hza : z ≠ a := (h a (by simp)).2
    have ih' := ih fun b hb ↦ h b (by simp [hb])
    have hmul : (fun w ↦ ((a :: zs).map (fun b ↦ weierstrassPrimaryFactor p (w / b))).prod) =
        fun w ↦ weierstrassPrimaryFactor p (w / a) *
          (zs.map (fun b ↦ weierstrassPrimaryFactor p (w / b))).prod := by
      ext w; simp only [List.map_cons, List.prod_cons]
    have hhead_diff : DifferentiableAt ℂ (fun w ↦ weierstrassPrimaryFactor p (w / a)) z :=
      ((differentiable_weierstrassPrimaryFactor p).comp (differentiable_id.div_const a)) z
    have htail_diff : DifferentiableAt ℂ
        (fun w ↦ (zs.map (fun b ↦ weierstrassPrimaryFactor p (w / b))).prod) z :=
      list_prod_primary_differentiable p zs z
    have hhead_ne : weierstrassPrimaryFactor p (z / a) ≠ 0 := by
      rw [ne_eq, weierstrassPrimaryFactor_eq_zero_iff, div_eq_one_iff_eq ha_ne]
      exact hza
    have htail_ne : (zs.map (fun b ↦ weierstrassPrimaryFactor p (z / b))).prod ≠ 0 := by
      intro h0
      rw [List.prod_eq_zero_iff] at h0
      obtain ⟨b, hb_zs, hbu⟩ := List.mem_map.mp h0
      have hb := h b (by simp [hb_zs])
      rw [weierstrassPrimaryFactor_eq_zero_iff, div_eq_one_iff_eq hb.1] at hbu
      exact hb.2 hbu
    rw [hmul,
      logDeriv_fun_mul_aux (fun w ↦ weierstrassPrimaryFactor p (w / a))
        (fun w ↦ (zs.map (fun b ↦ weierstrassPrimaryFactor p (w / b))).prod) z
        hhead_ne htail_ne hhead_diff htail_diff,
      logDeriv_weierstrassPrimaryFactor_div p ha_ne hza, ih']
    simp only [List.map_cons, List.sum_cons]

theorem logDeriv_eq_partial_fractions_of_genus_one_product {f : ℂ → ℂ} {m : ℕ} {A B : ℂ}
    {a : ℕ → ℂ} (ha_ne : ∀ n, a n ≠ 0) (hsum : Summable (fun n : ℕ ↦ ‖a n‖ ^ (-2 : ℝ)))
    (hform : ∀ z : ℂ, f z = z ^ m * Complex.exp (A + B * z) * canonicalProduct a 1 z)
    {z : ℂ} (hz0 : z ≠ 0) (hz_ne : ∀ n, z ≠ a n) :
    logDeriv f z = (m : ℂ) / z + B + ∑' n : ℕ, (1 / (z - a n) + 1 / a n) := by
  have hfun : f = fun w ↦ (w ^ m * Complex.exp (A + B * w)) * canonicalProduct a 1 w := by
    ext w; exact hform w
  have hsum1 : Summable (fun n : ℕ ↦ ‖a n‖ ^ (-((1 + 1 : ℕ) : ℝ))) := by simpa using hsum
  have hP_diff : DifferentiableAt ℂ (canonicalProduct a 1) z :=
    differentiable_canonicalProduct ha_ne hsum1 z
  have hP_ne : canonicalProduct a 1 z ≠ 0 := by
    rw [ne_eq, canonicalProduct_eq_zero_iff ha_ne hsum1]
    rintro ⟨n, rfl⟩
    exact hz_ne n rfl
  have hexp_diff : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (A + B * w)) z :=
    (differentiable_const A |>.add (differentiable_const B |>.mul differentiable_id)).cexp z
  have hpow_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ m) z := (differentiable_id.pow m) z
  have hpow_ne : z ^ m ≠ 0 := pow_ne_zero m hz0
  have hexp_ne : Complex.exp (A + B * z) ≠ 0 := Complex.exp_ne_zero _
  have hm_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ m * Complex.exp (A + B * w)) z :=
    hpow_diff.fun_mul hexp_diff
  have hm_ne : z ^ m * Complex.exp (A + B * z) ≠ 0 := mul_ne_zero hpow_ne hexp_ne
  rw [hfun,
    logDeriv_fun_mul_aux (fun w : ℂ ↦ w ^ m * Complex.exp (A + B * w)) (canonicalProduct a 1) z
      hm_ne hP_ne hm_diff hP_diff,
    logDeriv_fun_mul_aux (fun w : ℂ ↦ w ^ m) (fun w : ℂ ↦ Complex.exp (A + B * w)) z
      hpow_ne hexp_ne hpow_diff hexp_diff]
  have hld_pow : logDeriv (fun w : ℂ ↦ w ^ m) z = (m : ℂ) / z := by
    rw [logDeriv_apply, (hasDerivAt_pow m z).deriv]
    rcases m with _ | m'
    · simp
    · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
      field_simp [hz0]
  have hld_exp : logDeriv (fun w : ℂ ↦ Complex.exp (A + B * w)) z = B := by
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (A + B * w))
        (Complex.exp (A + B * z) * B) z := by
      have hlin : HasDerivAt (fun w : ℂ ↦ A + B * w) B z := by
        simpa using (hasDerivAt_const z A).fun_add ((hasDerivAt_id z).const_mul B)
      exact hlin.cexp
    rw [logDeriv_apply, hd.deriv]
    field_simp [hexp_ne]
  have hld_P : logDeriv (canonicalProduct a 1) z = ∑' n : ℕ, (1 / (z - a n) + 1 / a n) := by
    simpa [Finset.Icc_self] using logDeriv_canonicalProduct_eq_tsum ha_ne hsum1 hz_ne
  rw [hld_pow, hld_exp, hld_P]

theorem logDeriv_eq_partial_fractions_of_finite_genus_one_product {f : ℂ → ℂ} {m : ℕ} {A B : ℂ}
    {zs : List ℂ} (hzs_ne : ∀ a ∈ zs, a ≠ 0)
    (hform : ∀ z : ℂ, f z = z ^ m * Complex.exp (A + B * z) *
      (zs.map (fun a ↦ weierstrassPrimaryFactor 1 (z / a))).prod)
    {z : ℂ} (hz0 : z ≠ 0) (hz_ne : ∀ a ∈ zs, z ≠ a) :
    logDeriv f z = (m : ℂ) / z + B + (zs.map (fun a ↦ 1 / (z - a) + 1 / a)).sum := by
  let P : ℂ → ℂ := fun w ↦ (zs.map (fun a ↦ weierstrassPrimaryFactor 1 (w / a))).prod
  have hfun : f = fun w ↦ (w ^ m * Complex.exp (A + B * w)) * P w := by
    ext w; exact hform w
  have hP_diff : DifferentiableAt ℂ P z := list_prod_primary_differentiable 1 zs z
  have hP_ne : P z ≠ 0 := by
    dsimp only [P]
    intro h0
    rw [List.prod_eq_zero_iff] at h0
    obtain ⟨a, ha_zs, hau⟩ := List.mem_map.mp h0
    rw [weierstrassPrimaryFactor_eq_zero_iff, div_eq_one_iff_eq (hzs_ne a ha_zs)] at hau
    exact hz_ne a ha_zs hau
  have hexp_diff : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (A + B * w)) z :=
    (differentiable_const A |>.add (differentiable_const B |>.mul differentiable_id)).cexp z
  have hpow_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ m) z := (differentiable_id.pow m) z
  have hpow_ne : z ^ m ≠ 0 := pow_ne_zero m hz0
  have hexp_ne : Complex.exp (A + B * z) ≠ 0 := Complex.exp_ne_zero _
  have hm_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ m * Complex.exp (A + B * w)) z :=
    hpow_diff.fun_mul hexp_diff
  have hm_ne : z ^ m * Complex.exp (A + B * z) ≠ 0 := mul_ne_zero hpow_ne hexp_ne
  rw [hfun,
    logDeriv_fun_mul_aux (fun w : ℂ ↦ w ^ m * Complex.exp (A + B * w)) P z
      hm_ne hP_ne hm_diff hP_diff,
    logDeriv_fun_mul_aux (fun w : ℂ ↦ w ^ m) (fun w : ℂ ↦ Complex.exp (A + B * w)) z
      hpow_ne hexp_ne hpow_diff hexp_diff]
  have hld_pow : logDeriv (fun w : ℂ ↦ w ^ m) z = (m : ℂ) / z := by
    rw [logDeriv_apply, (hasDerivAt_pow m z).deriv]
    rcases m with _ | m'
    · simp
    · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
      field_simp [hz0]
  have hld_exp : logDeriv (fun w : ℂ ↦ Complex.exp (A + B * w)) z = B := by
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (A + B * w))
        (Complex.exp (A + B * z) * B) z := by
      have hlin : HasDerivAt (fun w : ℂ ↦ A + B * w) B z := by
        simpa using (hasDerivAt_const z A).fun_add ((hasDerivAt_id z).const_mul B)
      exact hlin.cexp
    rw [logDeriv_apply, hd.deriv]
    field_simp [hexp_ne]
  have hld_P : logDeriv P z = (zs.map (fun a ↦ 1 / (z - a) + 1 / a)).sum := by
    simpa [Finset.Icc_self] using logDeriv_list_prod_primary 1 zs fun a ha ↦ ⟨hzs_ne a ha, hz_ne a ha⟩
  rw [hld_pow, hld_exp, hld_P]

theorem hadamard_logDeriv_genus_one {f : ℂ → ℂ} {ρ : ℝ}
    (hf : Differentiable ℂ f) (hf_ne : f ≠ 0) (hρ : 0 ≤ ρ) (hord : EntireOrderLe f ρ)
    (hρ2 : ρ < 2) :
    (∃ (zs : List ℂ) (A B : ℂ),
      (∀ a ∈ zs, a ≠ 0) ∧ (∀ z ≠ 0, zs.count z = analyticOrderNatAt f z) ∧
      (∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (A + B * z) *
        (zs.map (fun a ↦ weierstrassPrimaryFactor 1 (z / a))).prod) ∧
      (∀ z : ℂ, z ≠ 0 → f z ≠ 0 →
        deriv f z / f z = (analyticOrderNatAt f 0 : ℂ) / z + B +
          (zs.map (fun a ↦ 1 / (z - a) + 1 / a)).sum)) ∨
    (∃ (a : ℕ → ℂ) (A B : ℂ),
      (∀ n, a n ≠ 0) ∧ (∀ R : ℝ, ({n : ℕ | ‖a n‖ ≤ R}).Finite) ∧
      (∀ z ≠ 0, ({n : ℕ | a n = z}).ncard = analyticOrderNatAt f z) ∧
      Summable (fun n : ℕ ↦ ‖a n‖ ^ (-2 : ℝ)) ∧
      (∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (A + B * z) *
        canonicalProduct a 1 z) ∧
      (∀ z : ℂ, z ≠ 0 → f z ≠ 0 →
        deriv f z / f z = (analyticOrderNatAt f 0 : ℂ) / z + B +
          ∑' n : ℕ, (1 / (z - a n) + 1 / a n))) := by
  rcases hadamard_factorization_genus_one hf hf_ne hρ hord hρ2 with
    ⟨zs, A, B, hzs_ne, hzs_count, hform⟩ |
    ⟨a, A, B, ha_ne, ha_fin, ha_card, hsum, hform⟩
  · left
    refine ⟨zs, A, B, hzs_ne, hzs_count, hform, fun z hz0 hfz ↦ ?_⟩
    have hz_not : ∀ a ∈ zs, z ≠ a := by
      intro a ha hza
      subst hza
      have hpos : 0 < zs.count z := List.count_pos_iff.mpr ha
      rw [hzs_count z hz0] at hpos
      exact hfz (apply_eq_zero_of_analyticOrderNatAt_ne_zero hpos.ne')
    simpa [logDeriv_apply] using
      logDeriv_eq_partial_fractions_of_finite_genus_one_product hzs_ne hform hz0 hz_not
  · right
    refine ⟨a, A, B, ha_ne, ha_fin, ha_card, hsum, hform, fun z hz0 hfz ↦ ?_⟩
    have hz_not : ∀ n, z ≠ a n := by
      intro n hza
      have hfin_fiber : ({k : ℕ | a k = z}).Finite :=
        (ha_fin ‖z‖).subset fun k hk ↦ by simp only [Set.mem_ofPred_eq] at hk ⊢; rw [hk]
      have hpos : 0 < ({k : ℕ | a k = z}).ncard := (Set.ncard_pos hfin_fiber).mpr ⟨n, hza.symm⟩
      rw [ha_card z hz0] at hpos
      exact hfz (apply_eq_zero_of_analyticOrderNatAt_ne_zero hpos.ne')
    simpa [logDeriv_apply] using
      logDeriv_eq_partial_fractions_of_genus_one_product ha_ne hsum hform hz0 hz_not

end AnalyticNumberTheory.AnalyticTools.EntireFunctions


end

end SourcePart001

