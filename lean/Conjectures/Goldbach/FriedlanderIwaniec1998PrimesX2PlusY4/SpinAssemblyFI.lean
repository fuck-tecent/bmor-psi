import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.MiddleDispersionFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.SpinArithmeticFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.SpinGeometryFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
noncomputable section

lemma clean_local_product_mass {P : ℕ} {a b : GaussianInt}
    (ha : IsPrimitive a) (hb : IsPrimitive b) (hc : gCross a b ≠ 0) :
    |∏ p ∈ oddPrimesLe P, localF2NonJac P a b p| * ((qClean a b).divisors.card : ℝ) ≤
      ((gCross a b).natAbs.divisors.card : ℝ) := by
  let n := (gCross a b).natAbs
  let S := (qClean a b).primeFactors
  let U := (oddPrimesLe P ∩ n.primeFactors) \ S
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hc
  have hq : qClean a b ∣ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
  have hs : Squarefree (qClean a b) :=
    Squarefree.squarefree_of_dvd hq (Nat.squarefree_prod_primeFactors _)
  have hS : S ⊆ n.primeFactors :=
    Nat.primeFactors_mono (dvd_trans hq (Nat.prod_primeFactors_dvd n)) hn
  have hU : U ⊆ n.primeFactors := fun p hp =>
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).2
  have hclean : ∀ p ∈ S, padicValNat p n = 1 ∧ ¬ (p : ℤ) ∣ a.re := by
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    unfold qClean at hd
    obtain ⟨q, hmem, hdq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hqmem, _, hval, hre⟩ := Finset.mem_filter.mp hmem
    have he := (Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors hqmem)).mp hdq
    subst q
    exact ⟨hval, hre⟩
  have hloc : |∏ p ∈ oddPrimesLe P, localF2NonJac P a b p| ≤
      ∏ p ∈ U, ((padicValNat p n + 1 : ℕ) : ℝ) := by
    rw [Finset.abs_prod]
    have hsub : U ⊆ oddPrimesLe P := fun p hp =>
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1
    have hi : oddPrimesLe P ∩ U = U := Finset.inter_eq_right.mpr hsub
    conv_rhs => rw [← hi, ← Finset.prod_ite_mem]
    apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro p hp
    obtain ⟨hpp, hodd, hle⟩ := mem_oddPrimesLe_iff.mp hp
    have hloc := abs_localF2NonJac_le_padicVal_add_one hpp hodd hle ha hb
    split_ifs with hu
    · exact hloc
    by_cases hps : p ∈ S
    · unfold localF2NonJac
      split
      case isFalse h => exact (h (hclean p hps)).elim
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
      have hb1 := (div_le_one (by positivity : (0 : ℝ) < p)).mpr h1
      rw [abs_of_nonneg (by linarith)]
      exact sub_le_self _ (by positivity)
    · have hnd : ¬ p ∣ n := fun h => hu (Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨hp, Nat.mem_primeFactors.mpr ⟨hpp, h, hn⟩⟩, hps⟩)
      have hv : padicValNat p n = 0 := by rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hnd
      exact hloc.trans (by change ((padicValNat p n + 1 : ℕ) : ℝ) ≤ 1; simp [hv])
  have hcard : ((qClean a b).divisors.card : ℝ) ≤
      ∏ p ∈ S, ((padicValNat p n + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hs.ne_zero, Nat.cast_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro p hp
    have hle := (Nat.factorization_le_iff_dvd hs.ne_zero hn).mpr
      (dvd_trans hq (Nat.prod_primeFactors_dvd n)) p
    rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors (hS hp))] at hle
    rw [Nat.padicValNat_def]
    exact Nat.cast_le.mpr (Nat.add_le_add_right hle _)
  refine (mul_le_mul hloc hcard (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [ ← Finset.prod_union (show Disjoint U S from Finset.sdiff_disjoint)]
  exact prod_padicValNat_add_one_le_divisors hn _ (Finset.union_subset hU hS)

noncomputable def compWeightRawFI (x : ℝ) (a b : GaussianInt) (r : ℕ) : ℝ :=
  (∏ p ∈ oddPrimesLe (P0Clean x) \ (qClean a b / r).primeFactors,
    localF2NonJac (P0Clean x) a b p) * jacWeight (qClean a b / r)

noncomputable def compWeightSumFI (x : ℝ) (a b : GaussianInt) (S : Finset ℕ) : ℝ :=
  ∑ r ∈ S, jacWeightBig (P0Clean x) r * (jacobiSym (a.re * b.re) r : ℝ)

lemma compWeightApproxFI {x δ : ℝ} {D N : ℕ} {a b : GaussianInt}
    (h : (a,b) ∈ superGoodOffPos x δ D N)
    (hL : 2 ≤ Real.log x) (hN : (N : ℝ) ≤ x)
    {S : Finset ℕ} (hs : S ⊆ (qClean a b).divisors) :
    |(∑ r ∈ S, compWeightRawFI x a b r * (jacobiSym (a.re * b.re) r : ℝ)) -
      (∏ p ∈ oddPrimesLe (P0Clean x), localF2NonJac (P0Clean x) a b p) *
        compWeightSumFI x a b S| ≤ 8 / (Real.log x) ^ 59 := by
  obtain ⟨hf, ht, _⟩ := Finset.mem_filter.mp h
  obtain ⟨hb, hg, _⟩ := Finset.mem_filter.mp hf
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hb
  have hc : gCross a b ≠ 0 := abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hg)
  have hmass := clean_local_product_mass (P := P0Clean x) (mem_gBoxAll_iff.mp ha).1
    (mem_gBoxAll_iff.mp hb).1 hc
  have hl : 1 ≤ Real.log x := by linarith
  have h100 := hL.trans (le_self_pow₀ hl (by decide : (100 : ℕ) ≠ 0))
  have hP : 1 ≤ P0Clean x := Nat.le_floor (one_le_pow₀ (one_le_pow₀ hl))
  have hPr : (Real.log x) ^ 100 / 2 ≤ (P0Clean x : ℝ) := by
    rw [P0Clean, ← pow_mul]
    linarith only [h100, Nat.lt_floor_add_one ((Real.log x) ^ 100)]
  have hodd : Odd (qClean a b) := by
    unfold qClean
    exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
      (fun _ hp => (Finset.mem_filter.mp hp).2.1)
  have hj : ∀ d ∈ (qClean a b).divisors, |jacWeightBig (P0Clean x) d - 1| ≤
      4 / (Real.log x) ^ 99 := by
    intro d hd
    have h1 := Nat.pos_of_mem_divisors hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hq := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (qClean_dvd_cross a b)
    have hx : (d : ℝ) ≤ x := (Nat.cast_le.mpr ((Nat.le_of_dvd hodd.pos hdv).trans
      (hq.trans (gCross_natAbs_le ha hb)))).trans hN
    refine (abs_jacWeightBig_sub_one_le hP (hodd.of_dvd_nat hdv)).trans ?_
    have ht' := (primeFactors_card_le_two_mul_log h1).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hx) (by norm_num))
    refine ((div_le_div_of_nonneg_right ht' (Nat.cast_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hPr)).trans_eq ?_
    field_simp
    ring
  let F := ∏ p ∈ oddPrimesLe (P0Clean x), localF2NonJac (P0Clean x) a b p
  unfold compWeightSumFI
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => |F| * (8 / (Real.log x) ^ 99)) ?_).trans ?_
  · intro r hr
    have hr' := hs hr
    have hd : qClean a b / r ∈ (qClean a b).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr'), hodd.pos.ne'⟩
    rw [compWeightRawFI, prod_localF2NonJac_sdiff_mul_jacWeight hc hd]
    have he : |jacWeightBig (P0Clean x) (qClean a b / r) - jacWeightBig (P0Clean x) r| ≤
        8 / (Real.log x) ^ 99 := by
      refine (abs_sub_le _ 1 _).trans ?_
      rw [abs_sub_comm 1]
      exact (add_le_add (hj _ hd) (hj _ hr')).trans_eq (by ring)
    have hjr : |(jacobiSym (a.re * b.re) r : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy (a.re * b.re) r with e | e | e <;> rw [e] <;> norm_num
    rw [mul_assoc, ← mul_sub, ← sub_mul, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul he hjr (abs_nonneg _) (by positivity)).trans_eq (mul_one _)) (abs_nonneg _)
  · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (S.card : ℝ)]
    have hproof : |F| * (S.card : ℝ) ≤ (Real.log x) ^ 40 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hs)) (abs_nonneg F)).trans
        (hmass.trans ((Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))))
    refine (mul_le_mul_of_nonneg_right hproof (by positivity : 0 ≤ 8 / (Real.log x) ^ 99)).trans_eq ?_
    field_simp

def compWeightModelFI (x : ℝ) (a b : GaussianInt) (S : Finset ℕ) : ℝ :=
  ((∏ p ∈ oddPrimesLe (P0Clean x), baseFactor p a b) * midRatioFI x a b) *
    compWeightSumFI x a b S

lemma compWeightSumFI_le {x : ℝ} {a b : GaussianInt} {S : Finset ℕ}
    (hc : gCross a b ≠ 0) (hs : S ⊆ (qClean a b).divisors) :
    |compWeightSumFI x a b S| ≤ ((gCross a b).natAbs.divisors.card : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ S, (1 : ℝ) := Finset.sum_le_sum fun r _ => by
      rw [abs_mul, abs_of_nonneg (jacWeightBig_bounds _ _).1]
      have h : |(jacobiSym (a.re * b.re) r : ℝ)| ≤ 1 := by
        rcases jacobiSym.trichotomy (a.re * b.re) r with e | e | e <;> rw [e] <;> norm_num
      exact (mul_le_mul (jacWeightBig_bounds _ _).2 h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (S.card : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card (hs.trans
      (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr hc) (qClean_dvd_cross _ _))))

lemma compWeightModelErrorFI {x δ : ℝ} {D N : ℕ} {a b : GaussianInt}
    (h : (a,b) ∈ superGoodOffPos x δ D N)
    (hL : 2 ≤ Real.log x) (hN : (N : ℝ) ≤ x)
    {S : Finset ℕ} (hs : S ⊆ (qClean a b).divisors) :
    |(∑ r ∈ S, compWeightRawFI x a b r * (jacobiSym (a.re * b.re) r : ℝ)) -
      compWeightModelFI x a b S| ≤ 12 / (Real.log x) ^ 59 := by
  have h1 : 1 ≤ Real.log x := by linarith
  have hM : 1 ≤ ⌊(Real.log x) ^ 800⌋₊ := Nat.le_floor (one_le_pow₀ h1)
  have hP : 1 ≤ P0Clean x := Nat.le_floor (one_le_pow₀ (one_le_pow₀ h1))
  have hM' : (Real.log x) ^ 800 / 2 ≤ (⌊(Real.log x) ^ 800⌋₊ : ℝ) := by
    have h800 := hL.trans (le_self_pow₀ h1 (by decide : (800 : ℕ) ≠ 0))
    linarith only [h800, Nat.lt_floor_add_one ((Real.log x) ^ 800)]
  have happ := compWeightApproxFI h hL hN hs
  refine (abs_sub_le _ _ _).trans ((add_le_add happ ?_).trans (le_of_eq
    (show 8 / (Real.log x) ^ 59 + 4 / (Real.log x) ^ 59 = 12 / (Real.log x) ^ 59 by ring)))
  obtain ⟨hf, ht, hsq, hr, _⟩ := Finset.mem_filter.mp h
  obtain ⟨hb, hg, _⟩ := Finset.mem_filter.mp hf
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hb
  have hc : gCross a b ≠ 0 := abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hg)
  have hp := (mem_gBoxAll_iff.mp ha).1
  have htr := abs_prod_local_sub_prodTruncRatio_le hM
    (Finset.Subset.refl (oddPrimesLe (P0Clean x))) (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) hp (mem_gBoxAll_iff.mp hb).1 hc
    (bBad_le_pow_four hP hp hc hsq hr)
  simp only [Finset.prod_empty, mul_one, Finset.union_empty] at htr
  have ht' : ((gCross a b).natAbs.divisors.card : ℝ) ≤ (Real.log x) ^ 40 :=
    (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  rw [compWeightModelFI, ← sub_mul, abs_mul]
  refine (mul_le_mul htr (compWeightSumFI_le hc hs) (abs_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div]
  have hnum : 2 * ((gCross a b).natAbs.divisors.card : ℝ) ^ 9 ≤ 2 * ((Real.log x) ^ 40) ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ht' _) (by norm_num)
  refine (div_le_div_of_nonneg_right (le_trans (le_of_eq (by ring)) hnum) (Nat.cast_nonneg _)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hM').trans ?_
  calc _ = 4 / (Real.log x) ^ 440 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ h1 (by decide))

private lemma comp_budget_absorb {x : ℝ} {N : ℕ} (hL : 10 ^ 16 ≤ Real.log x)
    (hn : 1 ≤ N) :
    midScaleFI x N * (N : ℝ) ^ 2 * (10 ^ 8 / (Real.log x) ^ 50) ≤
      1 / 128 * midBudgetFI x N := by
  have h1 : 1 ≤ Real.log x := by linarith
  have h8 := hL.trans (le_self_pow₀ h1 (by decide : (8 : ℕ) ≠ 0))
  have hn' : (0 : ℝ) < N := by positivity
  calc _ = ((N : ℝ) * Real.sqrt x) * (10 ^ 8 / (Real.log x) ^ 50) := by
        unfold midScaleFI
        field_simp
    _ ≤ ((N : ℝ) * Real.sqrt x) * (1 / (128 * 576 * (Real.log x) ^ 42)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right
        (show (10 : ℝ) ^ 8 * (128 * 576) ≤ (Real.log x) ^ 8 by linarith) (show 0 ≤ (Real.log x) ^ 42 by positivity)]
    _ = _ := by unfold midBudgetFI; ring

private lemma comp_arch_le {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) :
    |archMain k (1 / (Real.log x) ^ 44) M₀ M₁ i.1 i.2| ≤
      midScaleFI x N * (200 * Real.log x) := by
  obtain ⟨hz,hy⟩ := Finset.mem_product.mp hi
  obtain ⟨hd', h16,_⟩ := mid_smoothing_params hL
  have hl : 0 < Real.log x := by linarith
  have hs := mid_rad_scale hx (hd.trans hdn) hm
  have hlog : Real.log (2 / (1 / (Real.log x) ^ 44)) ≤ 50 * Real.log x := by
    rw [div_div_eq_mul_div, div_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hl]
  refine (abs_archMain_le_of_mem_gBoxAll hd' (h16.trans (by norm_num)) hd hn hz hy).trans ?_
  calc _ = Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N *
            (2 * Real.log (2 / (1 / (Real.log x) ^ 44))) := by ring
    _ ≤ Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N * (2 * (50 * Real.log x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring)

private lemma comp_alpha_bound {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    (i : GaussianInt × GaussianInt) :
    |α i.1.norm.toNat * α i.2.norm.toNat| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

private lemma comp_coef_bound {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) :
    ‖(midCoefFI x k M₀ M₁ α i : ℂ)‖ ≤ midScaleFI x N * (200 * Real.log x) := by
  rw [Complex.norm_real, Real.norm_eq_abs, midCoefFI, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (comp_alpha_bound ha i)).trans (comp_arch_le hx hL hd hdn hn hm hi)


theorem compWeightBudgetFI {x δ : ℝ} {D N k M₀ M₁ : ℕ}
    {T : Finset (GaussianInt × GaussianInt)} (ht : T ⊆ superGoodOffPos x δ D N)
    (hx : 0 < x) (hL : 10 ^ 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N)
    (hn : N ≤ 2 * D) (hm : N * M₁ ≤ ⌊x⌋₊) (hN : (N : ℝ) ≤ x)
    {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    (S : GaussianInt × GaussianInt → Finset ℕ)
    (hs : ∀ i ∈ T, S i ⊆ (qClean i.1 i.2).divisors)
    (w : GaussianInt × GaussianInt → ℝ) (hw : ∀ i ∈ T, |w i| ≤ 1) :
    |(∑ i ∈ T, midCoefFI x k M₀ M₁ α i * (w i *
      ∑ r ∈ S i, compWeightRawFI x i.1 i.2 r * (jacobiSym (i.1.re * i.2.re) r : ℝ))) -
      ∑ i ∈ T, midCoefFI x k M₀ M₁ α i * (w i * compWeightModelFI x i.1 i.2 (S i))| ≤
      1 / 128 * midBudgetFI x N := by
  have hl : 16 ≤ Real.log x := by linarith
  have h1 : 1 ≤ Real.log x := by linarith
  have hs₀ : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  have hsub : T ⊆ midBoxFI D N := fun _ hi =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (ht hi)).1).1
  have hcard : (T.card : ℝ) ≤ 256 * (N : ℝ) ^ 2 := by
    have h := Finset.card_le_card hsub
    rw [midBoxFI, Finset.card_product] at h
    have hbox := card_gBoxAll_le (D₀ := D) (hd.trans hdn)
    have h' := h.trans (Nat.mul_le_mul hbox hbox)
    exact (Nat.cast_le.mpr h').trans_eq (by push_cast; ring)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
    midScaleFI x N * (200 * Real.log x) * (12 / (Real.log x) ^ 59)) ?_).trans ?_)
  · intro i hi
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul]
    have hco := comp_coef_bound (k := k) (M₀ := M₀) hx hl hd hdn hn hm ha (hsub hi)
    rw [Complex.norm_real, Real.norm_eq_abs] at hco
    exact mul_le_mul hco ((mul_le_of_le_one_left (abs_nonneg _) (hw i hi)).trans
      (compWeightModelErrorFI (ht hi) (by linarith) hN (hs i hi))) (by positivity) (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
      (le_trans ?_ (comp_budget_absorb hL (hd.trans hdn)))
    calc _ = midScaleFI x N * (N : ℝ) ^ 2 * (614400 / (Real.log x) ^ 58) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) (by norm_num)
        (by positivity) (pow_le_pow_right₀ h1 (by decide))) (by positivity)

end
end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

abbrev SpinPairFI := GaussianInt × GaussianInt

noncomputable def spinLargeBaseFI (x : ℝ) (z y : GaussianInt) : ℂ :=
  ((∏ p ∈ oddPrimesLe (P0Clean x), baseFactor p z y) * midRatioFI x z y : ℝ)

noncomputable def spinLargeWindowWeightFI (x : ℝ) (N t : ℕ) (σ : Bool) (z y : GaussianInt) (r : ℕ) : ℂ :=
  (jacWeightBig (P0Clean x) r : ℂ) *
    (spinWindowApproxFI x N (t * spinLargeHeightFI x N) σ z y r : ℂ)

noncomputable def spinLargeWindowSliceFI (x : ℝ) (N K t : ℕ) (σ : Bool) (z y : GaussianInt) : ℂ :=
  jacobiCleanSliceFI (spinLargeBandFI x N K t N)
    (spinLargeWindowWeightFI x N t σ z y) (P0Clean x) z y

noncomputable def spinLargePhaseFI (x : ℝ) (N t : ℕ) (σ : Bool) (z y : GaussianInt) : ℂ :=
  let E := spinCutoffFI x
  let Q := SpinModulusFI t E
  if ht : 0 < t then
    if SpinLowFI E z ∧ SpinLowFI E y then
      (SpinCellWeightFI x N t E ht (σ, SpinPointFI Q z, SpinPointFI Q y) : ℂ) *
        (gSpin z : ℂ) * (gSpin y : ℂ)
    else 0
  else 0

noncomputable def spinLargeLayerFI (x : ℝ) (N K t : ℕ) (z y : GaussianInt) : ℂ :=
  spinLargeBaseFI x z y * ∑ σ : Bool, spinLargePhaseFI x N t σ z y *
    spinLargeWindowSliceFI x N K t σ z y

noncomputable def spinLargeSelectedFI (x : ℝ) (N K : ℕ) (i : SpinPairFI) : ℂ :=
  if gCross i.1 i.2 = 0 then 0
  else ∑ t ∈ Finset.Icc 1 (2 * P0Clean x ^ 4),
    (if spinBadFI i.1 i.2 = t then (1 : ℂ) else 0) * spinLargeLayerFI x N K t i.1 i.2

noncomputable def spinLargeExpandedFI (x : ℝ) (N K : ℕ) (i : SpinPairFI) : ℂ :=
  ∑ t ∈ Finset.Icc 1 (2 * P0Clean x ^ 4),
    (spinLargeMobFI t (spinLargeCutFI x) i.1 i.2 : ℂ) * spinLargeLayerFI x N K t i.1 i.2

private lemma spinNormMulFI {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma spinNormFI (z : GaussianInt) : ‖(gSpin z : ℂ)‖ ≤ 1 := by
  unfold gSpin
  rcases jacobiSym.trichotomy z.im z.re.natAbs with h | h | h <;> rw [h] <;> simp

lemma spinLargePhaseBoundFI (x : ℝ) (N t : ℕ) (σ : Bool) (z y : GaussianInt) :
    ‖spinLargePhaseFI x N t σ z y‖ ≤ 1 := by
  unfold spinLargePhaseFI
  dsimp only
  split
  · split
    · apply spinNormMulFI _ (spinNormFI y)
      apply spinNormMulFI _ (spinNormFI z)
      rw [Complex.norm_intCast]
      exact SpinCellWeightBoundFI _ _ _ _ _ _
    · simp
  · simp

private lemma spinJacWeightFI (x : ℝ) (r : ℕ) : ‖(jacWeightBig (P0Clean x) r : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (jacWeightBig_bounds _ _).1]
  exact (jacWeightBig_bounds _ _).2

private lemma spinBandSpecFI {x : ℝ} {N K t r : ℕ} (hr : r ∈ spinLargeBandFI x N K t N) :
    1 ≤ r ∧ Odd r ∧ Squarefree r := by
  obtain ⟨hm, _, _⟩ := Finset.mem_filter.mp hr
  obtain ⟨hi, _, ho, hs, _⟩ := Finset.mem_filter.mp hm
  exact ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hi).1, ho, hs⟩

lemma spinLargeSliceBoundFI (x : ℝ) (N K t : ℕ) (σ : Bool) {z y : GaussianInt}
    (hc : gCross z y ≠ 0) :
    ‖spinLargeWindowSliceFI x N K t σ z y‖ ≤ ((gCross z y).natAbs.divisors.card : ℝ) := by
  refine norm_jacobiCleanSliceFI_le_card (fun _ hr => spinBandSpecFI hr) ?_ z y
    (fun _ _ _ _ _ hd => Nat.mem_divisors.mpr ⟨hd, Int.natAbs_ne_zero.mpr hc⟩)
  intro r _
  refine spinNormMulFI (spinJacWeightFI x r) ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact spinWindowApproxBoundFI _ _ _ _ _ _ _

lemma spinLargeBaseBoundFI {x : ℝ} {z y : GaussianInt} (ht : MidTauFI x)
    (hz : IsPrimitive z) (hy : IsPrimitive y) (hc : gCross z y ≠ 0) :
    ‖spinLargeBaseFI x z y‖ ≤ Real.log x ^ 2 * ((gCross z y).natAbs.divisors.card : ℝ) := by
  have hb (p : ℕ) (hp : p ∈ oddPrimesLe (P0Clean x)) : |baseFactor p z y| ≤ 1 := by
    obtain ⟨hp', ho, _⟩ := mem_oddPrimesLe_iff.mp hp
    obtain ⟨_, h1, h2⟩ := baseFactor_bounds hp' ho z y
    rwa [abs_of_nonneg (le_trans (by norm_num) h1)]
  rw [spinLargeBaseFI, Complex.norm_real, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hb).trans_eq Finset.prod_const_one)).trans
    (ht _ _ hz hy hc)

lemma spinLargeLayerBoundFI {x : ℝ} {D N : ℕ} (ht : MidTauFI x) (K t : ℕ)
    {i : SpinPairFI} (hi : i ∈ midBoxFI D N) (hc : gCross i.1 i.2 ≠ 0) :
    ‖spinLargeLayerFI x N K t i.1 i.2‖ ≤
      2 * Real.log x ^ 2 * ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 2 := by
  obtain ⟨hz, hy⟩ := Finset.mem_product.mp hi
  rw [spinLargeLayerFI, norm_mul]
  have hb := spinLargeBaseBoundFI ht (mem_gBoxAll_iff.mp hz).1 (mem_gBoxAll_iff.mp hy).1 hc
  refine (mul_le_mul hb ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ =>
      ((gCross i.1 i.2).natAbs.divisors.card : ℝ)) ?_)) (norm_nonneg _) (by positivity)).trans ?_
  · intro σ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (spinLargePhaseBoundFI _ _ _ _ _ _)).trans
      (spinLargeSliceBoundFI _ _ _ _ _ hc)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)

lemma spinLargeSelectedBoundFI {x : ℝ} {D N : ℕ} (ht : MidTauFI x) (K : ℕ)
    {i : SpinPairFI} (hi : i ∈ midBoxFI D N) (hc : gCross i.1 i.2 ≠ 0) :
    ‖spinLargeSelectedFI x N K i‖ ≤
      2 * Real.log x ^ 2 * ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 2 := by
  simp only [spinLargeSelectedFI, hc, ↓reduceIte, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq]
  split
  · exact spinLargeLayerBoundFI ht K _ hi hc
  · rw [norm_zero]; positivity

lemma spinLargeMobCrossZeroFI {z y : GaussianInt} {t : ℕ} (_ht : 1 ≤ t)
    (hc : gCross z y = 0) (P : ℕ) : spinLargeMobFI t P z y = 0 := by
  have hd : t ∣ (gCross z y).natAbs := by simp [hc]
  by_cases h : spinLargeBadShapeFI z t
  · rw [spinLargeMobProdFI P hd h]
    simp [hc, sum_moebius_divisors_real, show 2 * t ≠ 1 by omega]
  · exact spinLargeMobZeroFI P (fun hv => h hv.1)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
open scoped Classical
open Filter
noncomputable section

private lemma mobSumLeFI {N : ℕ} {S : Finset ℕ} (hs : S ⊆ N.divisors) :
    |∑ n ∈ S, (ArithmeticFunction.moebius n : ℝ)| ≤ N.divisors.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, (1 : ℝ) := Finset.sum_le_sum fun n _ => abs_moebius_le_one n
    _ = S.card := by simp
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hs)

lemma spinLargeMobBoundFI {a b : GaussianInt} {t P : ℕ} (hc : gCross a b ≠ 0) (ht : 0 < t) :
    |spinLargeMobFI t P a b| ≤ ((gCross a b).natAbs.divisors.card : ℝ) ^ 2 := by
  by_cases h : spinLargeBadShapeFI a t ∧ t ∣ (gCross a b).natAbs
  · let m := (gCross a b).natAbs / t
    have hmd : m ∣ (gCross a b).natAbs := Nat.div_dvd_of_dvd h.2
    have hn := Int.natAbs_ne_zero.mpr hc
    have h1 : (2 * t).divisors.filter (fun j => j ∣ m) = (Nat.gcd m (2 * t)).divisors := by
      have hn' : 2 * t ≠ 0 := by positivity
      ext j
      rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors, and_iff_left hn',
        and_iff_left (Nat.gcd_pos_of_pos_right m (by positivity : 0 < 2 * t)).ne',
        Nat.dvd_gcd_iff, and_comm]
    have h2 : (Finset.Icc 1 P).filter (fun q => q ∣ m ∧ q ∣ a.re.natAbs) ⊆
        (gCross a b).natAbs.divisors := by
      intro q hq
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2.1.trans hmd, hn⟩
    have h3 : (Finset.Icc 1 P).filter (fun s => s ^ 2 ∣ m) ⊆ (gCross a b).natAbs.divisors := by
      intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      exact Nat.mem_divisors.mpr ⟨(dvd_pow_self s (by decide : 2 ≠ 0)).trans (hs'.trans hmd), hn⟩
    rw [spinLargeMobProdFI P h.2 h.1]
    rw [h1, sum_moebius_divisors_real, abs_mul, abs_mul, sq]
    have hw : |(if Nat.gcd m (2*t) = 1 then 1 else 0 : ℝ)| ≤ 1 := by split <;> norm_num
    exact mul_le_mul ((mul_le_mul hw (mobSumLeFI h2) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)) (mobSumLeFI h3) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [spinLargeMobZeroFI _ h, abs_zero]
    positivity

private def mobWeightFI (P : ℕ) (zz : GaussianInt × GaussianInt) (t : ℕ) : ℝ :=
  |spinLargeMobFI t P zz.1 zz.2 - (if spinBadFI zz.1 zz.2 = t then 1 else 0)| *
    ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2

private lemma mobPointFI {zz : GaussianInt × GaussianInt} (hc : gCross zz.1 zz.2 ≠ 0) (P N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, mobWeightFI P zz t ≤
      2 * ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 5 := by
  let n := (gCross zz.1 zz.2).natAbs
  let d := (n.divisors.card : ℝ)
  have hn : 0 < n := Int.natAbs_pos.mpr hc
  have hd : 1 ≤ d := by
    have hh : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩
    unfold d
    exact_mod_cast (Finset.card_pos.mpr ⟨1, hh⟩ : 1 ≤ n.divisors.card)
  have hb : spinBadFI zz.1 zz.2 ∣ n := ⟨qClean zz.1 zz.2, by rw [mul_comm]; exact (spinCleanFactorFI _ _).symm⟩
  have hsub : (Finset.Icc 1 N).filter (fun t => t ∣ n) ⊆ n.divisors := fun t ht =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ht).2, hn.ne'⟩
  refine le_trans (b := ∑ t ∈ n.divisors, mobWeightFI P zz t) ?_ ?_
  · rw [← Finset.sum_subset (Finset.filter_subset (fun t => t ∣ n) (Finset.Icc 1 N)) ?_]
    · exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold mobWeightFI; positivity
    · intro t ht htn
      have hh : ¬ t ∣ n := fun h => htn (Finset.mem_filter.mpr ⟨ht, h⟩)
      have hne : spinBadFI zz.1 zz.2 ≠ t := fun h => hh (h ▸ hb)
      have hz := spinLargeMobZeroFI (a := zz.1) (b := zz.2) (t := t) P (fun h => hh h.2)
      simp [mobWeightFI, hz, hne]
  · calc
      _ ≤ ∑ _ ∈ n.divisors, 2 * d ^ 4 := by
        refine Finset.sum_le_sum fun t ht => ?_
        have h1 : |(if spinBadFI zz.1 zz.2 = t then 1 else 0 : ℝ)| ≤ d ^ 2 :=
          le_trans (by split <;> norm_num : |(if spinBadFI zz.1 zz.2 = t then 1 else 0 : ℝ)| ≤ 1)
            (one_le_pow₀ hd)
        have h2 := spinLargeMobBoundFI (P := P) hc (Nat.pos_of_mem_divisors ht)
        refine le_trans (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add h2 h1))
          (sq_nonneg d)) ?_
        change (d ^ 2 + d ^ 2) * d ^ 2 ≤ 2 * d ^ 4
        exact le_of_eq (by ring)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change d * (2 * d ^ 4) = 2 * d ^ 5
        ring

private def mobDomainFI (D₀ D : ℕ) :=
  (gBoxAll D₀ D ×ˢ gBoxAll D₀ D).filter (fun zz => gCross zz.1 zz.2 ≠ 0)

private def mobErrorsFI (D₀ D P N : ℕ) :=
  (mobDomainFI D₀ D).filter (fun zz => ∑ t ∈ Finset.Icc 1 N, mobWeightFI P zz t ≠ 0)

private lemma mobCountFI {D₀ D P : ℕ} (h0 : 2 ≤ D₀) (h01 : D₀ ≤ D) (h12 : D ≤ 2 * D₀)
    (hP : 1 ≤ P) (N : ℕ) :
    ((mobErrorsFI D₀ D P N).card : ℝ) ≤ 1088 * (D : ℝ) ^ 2 / P := by
  let B := (gBoxAll D₀ D ×ˢ gBoxAll D₀ D).filter (fun zz =>
    gCross zz.1 zz.2 ≠ 0 ∧ ∃ s : ℕ, P < s ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2)
  let C := (gBoxAll D₀ D ×ˢ gBoxAll D₀ D).filter (fun zz =>
    ∃ m : ℕ, P < m ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re)
  have hsub : mobErrorsFI D₀ D P N ⊆ B ∪ C := by
    intro zz hz
    obtain ⟨hdom, hn⟩ := Finset.mem_filter.mp hz
    obtain ⟨hbox, hc⟩ := Finset.mem_filter.mp hdom
    have ha := (mem_gBoxAll_iff.mp (Finset.mem_product.mp hbox).1).1
    by_contra he
    have hs : ∀ s : ℕ, P < s → ¬ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2 :=
      fun s hsp hsd => he (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hbox, hc, s, hsp, hsd⟩))
    have hr : ∀ m : ℕ, P < m → ¬ ((m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re) :=
      fun m hmp hmd => he (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hbox, m, hmp, hmd⟩))
    apply hn
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [mobWeightFI, spinLargeMobExactFI ha hc (Finset.mem_Icc.mp ht).1 hs hr,
      sub_self, abs_zero, zero_mul]
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le B C)
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (card_badSq_le (by omega : 1 ≤ D₀) h01 h12 hP)
    (card_badRe_le h0 h01 hP)).trans_eq ?_
  ring

private lemma mobCSFI {D₀ D P : ℕ} (h0 : 2 ≤ D₀) (h01 : D₀ ≤ D) (h12 : D ≤ 2 * D₀)
    (hP : 1 ≤ P) (N : ℕ) :
    (∑ zz ∈ mobDomainFI D₀ D, ∑ t ∈ Finset.Icc 1 N, mobWeightFI P zz t) ^ 2 ≤
      (1088 * (D : ℝ) ^ 2 / P) * (4 * (288 * (D : ℝ) ^ 2 * (Real.log D + 1) ^ 1024)) := by
  let B := mobErrorsFI D₀ D P N
  let f (zz : GaussianInt × GaussianInt) := ∑ t ∈ Finset.Icc 1 N, mobWeightFI P zz t
  let d (zz : GaussianInt × GaussianInt) := ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ)
  have hsub : B ⊆ mobDomainFI D₀ D := Finset.filter_subset _ _
  have heq : ∑ zz ∈ B, f zz = ∑ zz ∈ mobDomainFI D₀ D, f zz :=
    Finset.sum_subset hsub fun zz hz hn => by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hz, h⟩)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h2 : ∑ zz ∈ B, f zz ^ 2 ≤ 4 * (288 * (D : ℝ) ^ 2 * (Real.log D + 1) ^ 1024) := by
    calc
      _ ≤ ∑ zz ∈ B, 4 * d zz ^ 10 := by
        refine Finset.sum_le_sum fun zz hz => ?_
        have hc := (Finset.mem_filter.mp (hsub hz)).2
        have hf : 0 ≤ f zz := Finset.sum_nonneg fun t _ => by unfold mobWeightFI; positivity
        refine (pow_le_pow_left₀ hf (mobPointFI hc P N) 2).trans_eq ?_
        change (2 * d zz ^ 5) ^ 2 = 4 * d zz ^ 10
        ring
      _ = 4 * ∑ zz ∈ B, d zz ^ 10 := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun zz _ _ => by positivity)).trans
          (sum_nonzero_gCross_divisors_pow_le 10 (by omega : 1 ≤ D₀) h01 h12)) (by norm_num)
  change (∑ zz ∈ mobDomainFI D₀ D, f zz) ^ 2 ≤ _
  rw [← heq]
  exact hcs.trans (mul_le_mul (mobCountFI h0 h01 h12 hP N) h2
    (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
private def mobConstantFI : ℝ := 2 * 1088 * 4 * 288 * 2 ^ 1024

set_option maxRecDepth 24576 in
set_option maxHeartbeats 800000 in
private lemma mobNumericFI {x : ℝ} {D : ℕ} (hx : 2 ≤ Real.log x)
    (hc : mobConstantFI ≤ Real.log x) (hD : 1 ≤ D) (hDx : (D : ℝ) ≤ x) :
    1 ≤ spinLargeCutFI x ∧
    (1088 * (D : ℝ) ^ 2 / spinLargeCutFI x) *
      (4 * (288 * (D : ℝ) ^ 2 * (Real.log D + 1) ^ 1024)) ≤
      ((D : ℝ) ^ 2 / (Real.log x) ^ 120) ^ 2 := by
  let L := Real.log x
  let P := spinLargeCutFI x
  have hL : 1 ≤ L := by unfold L; linarith
  have hl : 0 < L := zero_lt_one.trans_le hL
  have h1 : 1 ≤ P := Nat.le_floor (by simpa using (one_le_pow₀ hL : (1 : ℝ) ≤ L ^ 1400))
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr h1
  have hfloor : L ^ 1400 ≤ 2 * (P : ℝ) := by
    have h := Nat.lt_floor_add_one (L ^ 1400)
    change L ^ 1400 < (P : ℝ) + 1 at h
    have hP : (1 : ℝ) ≤ P := by exact_mod_cast h1
    linarith
  have hcost : mobConstantFI * L ^ 1264 ≤ 2 * P := by
    refine le_trans (mul_le_mul_of_nonneg_right (hc.trans (le_self_pow₀ hL
      (by decide : (136 : ℕ) ≠ 0))) (pow_nonneg hl.le 1264)) ?_
    rw [← pow_add]
    exact hfloor
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : Real.log D + 1 ≤ 2 * L := by
    have h := Real.log_le_log (zero_lt_one.trans_le hD') hDx
    change Real.log D ≤ L at h
    linarith
  have hpow := pow_le_pow_left₀ (add_nonneg (Real.log_nonneg hD') zero_le_one) hlog 1024
  refine ⟨h1, ?_⟩
  calc
    _ ≤ (1088 * (D : ℝ) ^ 2 / P) * (4 * (288 * (D : ℝ) ^ 2 * (2 * L) ^ 1024)) := by
      gcongr
    _ = ((D : ℝ) ^ 2 / L ^ 120) ^ 2 * (mobConstantFI * L ^ 1264 / (2 * P)) := by
      unfold mobConstantFI
      rw [mul_pow]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (by positivity : 0 < 2 * (P:ℝ))).mpr hcost)

set_option maxRecDepth 8192 in
/-- The Möbius truncation error, summed over all small bad factors.
The extra two divisor weights may be used for the other factors of the dispersion sum. -/
theorem spinLargeMobTailFI :
    ∀ᶠ x : ℝ in atTop, ∀ {D₀ D : ℕ}, 2 ≤ D₀ → D₀ ≤ D → D ≤ 2 * D₀ → (D : ℝ) ≤ x →
    (∑ zz ∈ (gBoxAll D₀ D ×ˢ gBoxAll D₀ D).filter (fun zz => gCross zz.1 zz.2 ≠ 0),
      ∑ t ∈ Finset.Icc 1 (2 * P0Clean x ^ 4),
        |spinLargeMobFI t (spinLargeCutFI x) zz.1 zz.2 -
          (if spinBadFI zz.1 zz.2 = t then 1 else 0)| *
          ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2) ≤
        (D : ℝ) ^ 2 / (Real.log x) ^ 120 := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop mobConstantFI)] with x hx hc
  intro D₀ D h0 h01 h12 hDx
  obtain ⟨hP, hnum⟩ := mobNumericFI hx hc (by omega : 1 ≤ D) hDx
  have hsq := (mobCSFI h0 h01 h12 hP (2 * P0Clean x ^ 4)).trans hnum
  exact le_of_sq_le_sq hsq (by positivity)



end
end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
open scoped Classical
noncomputable section

private def windowBandFI (x : ℝ) (N K t : ℕ) (i : SpinPairFI) :=
  (spinLargeBandFI x N K t N).filter fun r => r ∈ (qClean i.1 i.2).divisors

private def windowSliceFI (x : ℝ) (N K t : ℕ) (σ : Bool) (i : SpinPairFI) : ℂ :=
  ∑ r ∈ windowBandFI x N K t i,
    (jacWeightBig (P0Clean x) r : ℂ) *
      (spinWindowExactFI (t * spinLargeHeightFI x N) σ i.1 i.2 r : ℂ) *
      (jacobiSym (i.1.re * i.2.re) r : ℂ)

private def windowLayerFI (x : ℝ) (N K t : ℕ) (i : SpinPairFI) : ℂ :=
  spinLargeBaseFI x i.1 i.2 * ∑ σ : Bool, spinLargePhaseFI x N t σ i.1 i.2 *
    windowSliceFI x N K t σ i

private def windowOriginalFI (x : ℝ) (N K : ℕ) (i : SpinPairFI) : ℝ :=
  (complementSpinSymbol x N (spinBadFI i.1 i.2) i.1 i.2 : ℝ) *
    compWeightModelFI x i.1 i.2 (spinLargeCleanSetFI x N K i.1 i.2)

private def windowResidualFI (x : ℝ) (N K t : ℕ) (σ : Bool) (i : SpinPairFI) :=
  ∑ r ∈ windowBandFI x N K t i,
    |spinWindowApproxFI x N (t * spinLargeHeightFI x N) σ i.1 i.2 r -
      spinWindowExactFI (t * spinLargeHeightFI x N) σ i.1 i.2 r|

variable {x δ : ℝ} {D N K t : ℕ} {i : SpinPairFI}

private lemma winPropsFI (hi : i ∈ superGoodOffPos x δ D N) :
    i ∈ midBoxFI D N ∧ gCross i.1 i.2 ≠ 0 ∧
    ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ≤ (Real.log x) ^ 40 := by
  obtain ⟨hcut, ht, _⟩ := Finset.mem_filter.mp hi
  obtain ⟨hbox, hΔ, _⟩ := Finset.mem_filter.mp hcut
  exact ⟨hbox, abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hΔ),
    (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))⟩

private lemma winQBoundFI (hi : i ∈ superGoodOffPos x δ D N) :
    qClean i.1 i.2 ≤ N := by
  obtain ⟨hbox, hc, _⟩ := winPropsFI hi
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hbox
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (qClean_dvd_cross _ _)).trans
    (gCross_natAbs_le ha hb)

private lemma winBandSpecFI {r : ℕ} (hr : r ∈ windowBandFI x N K t i) :
    1 ≤ r ∧ r ≤ N ∧ r ∣ (gCross i.1 i.2).natAbs := by
  obtain ⟨hm, hq⟩ := Finset.mem_filter.mp hr
  have hd := Nat.dvd_of_mem_divisors hq
  exact ⟨Nat.pos_of_mem_divisors hq, (Finset.mem_filter.mp hm).2.2,
    hd.trans (qClean_dvd_cross _ _)⟩

private lemma winBandEqFI (hi : i ∈ superGoodOffPos x δ D N)
    (he : spinBadFI i.1 i.2 = t) (K : ℕ) :
    spinLargeCleanSetFI x N K i.1 i.2 =
      (windowBandFI x N K t i).filter (fun r => r ≤ qClean i.1 i.2 / spinLargeHeightFI x N) := by
  rw [spinLargeCleanSetEqFI, he]
  ext r
  simp only [windowBandFI, spinLargeBandFI, Finset.mem_filter]
  have hn : qClean i.1 i.2 / spinLargeHeightFI x N ≤ N :=
    (Nat.div_le_self _ _).trans (winQBoundFI hi)
  exact ⟨fun h => ⟨⟨⟨h.1.1, h.1.2.1, h.1.2.2.trans hn⟩, h.2⟩, h.1.2.2⟩,
    fun h => ⟨⟨h.1.1.1, h.1.1.2.1, h.2⟩, h.1.2⟩⟩

private lemma winSliceEqFI (hi : i ∈ superGoodOffPos x δ D N)
    (ht : 1 ≤ t) (he : spinBadFI i.1 i.2 = t) (K : ℕ) (σ : Bool) :
    windowSliceFI x N K t σ i =
      if decide (0 ≤ gCross i.1 i.2) = σ then
        (compWeightSumFI x i.1 i.2 (spinLargeCleanSetFI x N K i.1 i.2) : ℂ) else 0 := by
  have hq : (gCross i.1 i.2).natAbs = t * qClean i.1 i.2 := by
    rw [← he, mul_comm, spinCleanFactorFI]
  have hH : 1 ≤ spinLargeHeightFI x N := Nat.succ_pos _
  unfold windowSliceFI compWeightSumFI
  rw [winBandEqFI hi he, Finset.sum_filter]
  by_cases hs : decide (0 ≤ gCross i.1 i.2) = σ
  · rw [ite_eq_left hs, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hw := spinWindowCleanIffFI ht hH hq σ r
    by_cases hr : r ≤ qClean i.1 i.2 / spinLargeHeightFI x N
    · simp [hr, hw.mpr ⟨hs, hr⟩]
    · have hz : spinWindowExactFI (t * spinLargeHeightFI x N) σ i.1 i.2 r = 0 := by
        have hne : spinWindowExactFI (t * spinLargeHeightFI x N) σ i.1 i.2 r ≠ 1 :=
          fun h => hr (hw.mp h).2
        unfold spinWindowExactFI at hne ⊢
        split
        · rename_i h
          exact (hne (ite_eq_left h)).elim
        · rfl
      simp [hr, hz]
  · rw [ite_eq_right hs]
    exact Finset.sum_eq_zero fun r _ => by simp [spinWindowExactFI, hs]

private lemma winPhaseEqFI (ht : 1 ≤ t) (hs : SpinSupportFI x N t i.1 i.2)
    (hl : SpinLowFI (spinCutoffFI x) i.1 ∧ SpinLowFI (spinCutoffFI x) i.2) :
    spinLargePhaseFI x N t (decide (0 ≤ gCross i.1 i.2)) i.1 i.2 =
      (complementSpinSymbol x N t i.1 i.2 : ℂ) := by
  have hc : SpinCellFI x N t (spinCutoffFI x)
      (SpinIndexFI (SpinModulusFI t (spinCutoffFI x)) i.1 i.2) i.1 i.2 :=
    ⟨hs, hl.1, hl.2, rfl⟩
  rw [hc.Separate ht]
  simp only [spinLargePhaseFI, dite_eq_left (show 0 < t from ht), ite_eq_left hl, SpinIndexFI,
    Int.cast_mul]

private lemma winLayerEqFI (hi : i ∈ superGoodOffPos x δ D N) (ht : 1 ≤ t)
    (he : spinBadFI i.1 i.2 = t) (K : ℕ)
    (hl : SpinLowFI (spinCutoffFI x) i.1 ∧ SpinLowFI (spinCutoffFI x) i.2) :
    windowLayerFI x N K t i = (windowOriginalFI x N K i : ℂ) := by
  unfold windowLayerFI
  simp only [winSliceEqFI hi ht he K, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  by_cases hn : (spinLargeCleanSetFI x N K i.1 i.2).Nonempty
  · obtain ⟨r, hr⟩ := hn
    have hs := (spinBadSupportFI hi (Finset.mem_filter.mp hr).2.2.2).2.2.1
    rw [he] at hs
    rw [winPhaseEqFI ht hs hl]
    unfold windowOriginalFI compWeightModelFI spinLargeBaseFI
    rw [he]
    push_cast
    ring
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [windowOriginalFI, compWeightModelFI, compWeightSumFI, hz]

private def winSelectFI (x : ℝ) (N K : ℕ) (i : SpinPairFI) : ℂ :=
  ∑ t ∈ Finset.Icc 1 (2 * P0Clean x ^ 4),
    (if spinBadFI i.1 i.2 = t then (1 : ℂ) else 0) * windowLayerFI x N K t i

private lemma winSelectEqFI (hi : i ∈ superGoodOffPos x δ D N) (K : ℕ) :
    winSelectFI x N K i =
      if SpinLowFI (spinCutoffFI x) i.1 ∧ SpinLowFI (spinCutoffFI x) i.2 then
        (windowOriginalFI x N K i : ℂ) else 0 := by
  simp only [winSelectFI, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  by_cases hl : SpinLowFI (spinCutoffFI x) i.1 ∧ SpinLowFI (spinCutoffFI x) i.2
  · rw [ite_eq_left hl]
    split
    · rename_i ht
      exact winLayerEqFI hi (Finset.mem_Icc.mp ht).1 rfl K hl
    · rename_i ht
      have hz : spinLargeCleanSetFI x N K i.1 i.2 = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨r, hr⟩
        obtain ⟨h1, h2, _⟩ := spinBadSupportFI hi (Finset.mem_filter.mp hr).2.2.2
        exact ht (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      simp [windowOriginalFI, compWeightModelFI, compWeightSumFI, hz]
  · simp [hl, windowLayerFI, spinLargePhaseFI]

private lemma winSliceBoundFI (hi : i ∈ superGoodOffPos x δ D N) (K t : ℕ) (σ : Bool) :
    ‖windowSliceFI x N K t σ i - spinLargeWindowSliceFI x N K t σ i.1 i.2‖ ≤
      windowResidualFI x N K t σ i := by
  have hs := (Finset.mem_filter.mp hi).2.2.1
  have hc := (winPropsFI hi).2.1
  have hA : ∀ r ∈ spinLargeBandFI x N K t N, 1 ≤ r ∧ Odd r ∧ Squarefree r := by
    intro r hr
    obtain ⟨hm, _⟩ := Finset.mem_filter.mp hr
    obtain ⟨hg, _, ho, hq, _⟩ := Finset.mem_filter.mp hm
    exact ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hg).1, ho, hq⟩
  unfold windowSliceFI windowBandFI spinLargeWindowSliceFI spinLargeWindowWeightFI
  rw [jacobiCleanSliceFI_eq hA hc hs, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
  have hw := jacWeightBig_bounds (P0Clean x) r
  have hj : ‖(jacobiSym (i.1.re * i.2.re) r : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (i.1.re * i.2.re) r with h | h | h <;> rw [h] <;> simp
  rw [abs_of_nonneg hw.1]
  exact (mul_le_of_le_one_right (mul_nonneg hw.1 (abs_nonneg _)) hj).trans
    (mul_le_of_le_one_left (abs_nonneg _) hw.2)
private lemma winLayerBoundFI (hτ : MidTauFI x) (hi : i ∈ superGoodOffPos x δ D N) (K t : ℕ) :
    ‖windowLayerFI x N K t i - spinLargeLayerFI x N K t i.1 i.2‖ ≤
      (Real.log x) ^ 42 * ∑ σ : Bool, windowResidualFI x N K t σ i := by
  obtain ⟨hbox, hc, hcard⟩ := winPropsFI hi
  obtain ⟨hz, hy⟩ := Finset.mem_product.mp hbox
  have hb := (spinLargeBaseBoundFI hτ (mem_gBoxAll_iff.mp hz).1 (mem_gBoxAll_iff.mp hy).1 hc).trans
    (mul_le_mul_of_nonneg_left hcard (sq_nonneg _))
  rw [← pow_add] at hb
  unfold windowLayerFI spinLargeLayerFI
  rw [← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
  refine mul_le_mul hb ?_ (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (spinLargePhaseBoundFI _ _ _ _ _ _)).trans
    (winSliceBoundFI hi K t σ)

private lemma winSelectedBoundFI (hτ : MidTauFI x) (hi : i ∈ superGoodOffPos x δ D N) (K : ℕ) :
    ‖winSelectFI x N K i - spinLargeSelectedFI x N K i‖ ≤
      (Real.log x) ^ 42 * ∑ t ∈ Finset.Icc 1 (2 * P0Clean x ^ 4),
        ∑ σ : Bool, windowResidualFI x N K t σ i := by
  have hc := (winPropsFI hi).2.1
  unfold winSelectFI spinLargeSelectedFI
  rw [ite_eq_right hc, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [← mul_sub, norm_mul]
  have hw : ‖(if spinBadFI i.1 i.2 = t then (1 : ℂ) else 0)‖ ≤ 1 := by split <;> simp
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (winLayerBoundFI hτ hi K t)

private lemma winTotalFI (hl : 2 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N)
    (hn : N ≤ 2 * D) (hnx : (N : ℝ) ≤ x) (δ : ℝ) (K : ℕ) :
    (∑ i ∈ superGoodOffPos x δ D N, ∑ t ∈ Finset.Icc 1 (2 * P0Clean x ^ 4),
      ∑ σ : Bool, windowResidualFI x N K t σ i) ≤
        (Real.log x) ^ 401 * (2 * ((N : ℝ) ^ 2 / (Real.log x) ^ 850)) := by
  have hs : superGoodOffPos x δ D N ⊆ gBoxAll D N ×ˢ gBoxAll D N :=
    fun _ hi => (winPropsFI hi).1
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _ ∈ Finset.Icc 1 (2 * P0Clean x ^ 4),
      (2 : ℝ) * ((N : ℝ) ^ 2 / (Real.log x) ^ 850)) ?_ ?_
  · apply Finset.sum_le_sum
    intro t ht
    rw [Finset.sum_comm]
    have h1 : 1 ≤ t * spinLargeHeightFI x N :=
      Nat.mul_pos (Finset.mem_Icc.mp ht).1 (Nat.succ_pos _)
    have hσ (σ : Bool) :
        ∑ i ∈ superGoodOffPos x δ D N, windowResidualFI x N K t σ i ≤
          (N : ℝ) ^ 2 / (Real.log x) ^ 850 :=
      spinWindowErrorFI hl hd hdn hn hnx h1 σ hs (windowBandFI x N K t)
        (fun _ _ _ hr => winBandSpecFI hr)
    refine (Finset.sum_le_sum (fun σ _ => hσ σ)).trans_eq ?_
    simp
  · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (spinLargePowerFI hl) (by positivity)

private lemma winBudgetNumericFI (hl : 10 ^ 16 ≤ Real.log x) (hn : 1 ≤ N) :
    midScaleFI x N * (200 * Real.log x) * ((Real.log x) ^ 42 *
      ((Real.log x) ^ 401 * (2 * ((N : ℝ) ^ 2 / (Real.log x) ^ 850)))) ≤
        1 / 128 * midBudgetFI x N := by
  have h1 : 1 ≤ Real.log x := by linarith
  have hL : 0 < Real.log x := zero_lt_one.trans_le h1
  have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have hnum : 400 * (128 * 576) ≤ (Real.log x) ^ 364 :=
    (by linarith : (400 : ℝ) * (128 * 576) ≤ Real.log x).trans (le_self_pow₀ h1 (by decide))
  calc
    _ = ((N : ℝ) * Real.sqrt x) * (400 / (Real.log x) ^ 406) := by
      unfold midScaleFI
      field_simp
      ring
    _ ≤ ((N : ℝ) * Real.sqrt x) * (1 / (128 * 576 * (Real.log x) ^ 42)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hnum
        (show 0 ≤ (Real.log x) ^ 42 by positivity)).trans_eq (pow_add _ 364 42).symm
    _ = _ := by unfold midBudgetFI; ring

/-- Cost of replacing the complementary divisor threshold and the cross-product sign
with separate rectangular weights in the large-complement sum. -/
theorem spinWindowBudgetFI {x δ : ℝ} {D N M₀ M₁ k K : ℕ} {α : ℕ → ℝ}
    (hx : 0 < x) (hl : 10 ^ 16 ≤ Real.log x) (hτ : MidTauFI x)
    (hd : 2 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D) (hnx : (N : ℝ) ≤ x)
    (hm : N * M₁ ≤ ⌊x⌋₊) (_hK : spinLargeKFI x ≤ K) (ha : ∀ n, |α n| ≤ 1) :
    ‖((∑ i ∈ SpinLowPairsFI x δ D N (spinCutoffFI x),
      midCoefFI x k M₀ M₁ α i *
        ((complementSpinSymbol x N (spinBadFI i.1 i.2) i.1 i.2 : ℝ) *
          compWeightModelFI x i.1 i.2 (spinLargeCleanSetFI x N K i.1 i.2)) : ℝ) : ℂ) -
      ∑ i ∈ superGoodOffPos x δ D N, (midCoefFI x k M₀ M₁ α i : ℂ) *
        spinLargeSelectedFI x N K i‖ ≤ 1 / 128 * midBudgetFI x N := by
  have hd' : 1 ≤ D := by omega
  have hL : 0 < Real.log x := by linarith
  have hs : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  let f := midCoefFI x k M₀ M₁ α
  have heq : ((∑ i ∈ SpinLowPairsFI x δ D N (spinCutoffFI x),
        f i * windowOriginalFI x N K i : ℝ) : ℂ) =
      ∑ i ∈ superGoodOffPos x δ D N, (f i : ℂ) * winSelectFI x N K i := by
    rw [SpinLowPairsFI, Finset.sum_filter, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [winSelectEqFI hi K]
    split <;> simp
  change ‖((∑ i ∈ SpinLowPairsFI x δ D N (spinCutoffFI x),
    f i * windowOriginalFI x N K i : ℝ) : ℂ) - _‖ ≤ _
  rw [heq, ← Finset.sum_sub_distrib]
  have hc := winTotalFI (by linarith : 2 ≤ Real.log x) hd' hdn hn hnx δ K
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (show 0 ≤ (Real.log x) ^ 42 by positivity))
    (show 0 ≤ midScaleFI x N * (200 * Real.log x) by positivity)).trans
      (winBudgetNumericFI hl (hd'.trans hdn)))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  change ‖(f i : ℂ) * winSelectFI x N K i - (f i : ℂ) * spinLargeSelectedFI x N K i‖ ≤ _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (spinCoefFI_bound hx (by linarith) hd' hdn hn hm ha (winPropsFI hi).1)
    (winSelectedBoundFI hτ hi K) (norm_nonneg _) (by positivity)



end
end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

private lemma spinLargeSliceLinearFI {ι : Type*} (I : Finset ι) (c : ι → ℂ)
    (w : ι → ℕ → ℂ) (A : Finset ℕ) (z y : GaussianInt) :
    jacobiSliceFI A (fun r => ∑ i ∈ I, c i * w i r) z y =
      ∑ i ∈ I, c i * jacobiSliceFI A (w i) z y := by
  unfold jacobiSliceFI
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := I)]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : (r : ℤ) ∣ gCross z y
  · simp only [hr, ↓reduceIte, Finset.sum_mul, mul_assoc]
  · simp [hr]

private lemma spinLargeCleanLinearFI {ι : Type*} (I : Finset ι) (c : ι → ℂ)
    (w : ι → ℕ → ℂ) (A : Finset ℕ) (P : ℕ) (z y : GaussianInt) :
    jacobiCleanSliceFI A (fun r => ∑ i ∈ I, c i * w i r) P z y =
      ∑ i ∈ I, c i * jacobiCleanSliceFI A (w i) P z y := by
  unfold jacobiCleanSliceFI
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := I)]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hr : (((∏ p ∈ U, p) ^ 2 : ℕ) : ℤ) ∣ gCross z y
  · simp only [hr, ↓reduceIte, spinLargeSliceLinearFI, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [hr, ↓reduceIte, mul_zero, Finset.sum_const_zero]

noncomputable def spinLargeWFI (x : ℝ) (N t : ℕ) (σ : Bool)
    (j : SpinWindowIndexFI) (r : ℕ) : ℂ :=
  (jacWeightBig (P0Clean x) r : ℂ) *
    (spinWindowModFI x N (t * spinLargeHeightFI x N) σ j r : ℂ)

private lemma spinLargeWBoundFI (x : ℝ) (N t : ℕ) (σ : Bool)
    (j : SpinWindowIndexFI) (r : ℕ) : ‖spinLargeWFI x N t σ j r‖ ≤ 1 := by
  rw [spinLargeWFI, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (jacWeightBig_bounds _ _).1]
  exact (mul_le_mul (jacWeightBig_bounds _ _).2 (spinWindowModBoundFI _ _ _ _ _ _)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma spinLargeWindowLinearFI (x : ℝ) (N K t : ℕ) (σ : Bool) (z y : GaussianInt) :
    spinLargeWindowSliceFI x N K t σ z y =
      ∑ j ∈ spinWindowCellsFI x, (spinWindowLeftFI x N j z : ℂ) *
        (spinWindowRightFI x N j y : ℂ) * jacobiCleanSliceFI (spinLargeBandFI x N K t N)
        (spinLargeWFI x N t σ j) (P0Clean x) z y := by
  let c := fun j => (spinWindowLeftFI x N j z : ℂ) * (spinWindowRightFI x N j y : ℂ)
  have h : spinLargeWindowWeightFI x N t σ z y = fun r =>
      ∑ j ∈ spinWindowCellsFI x, c j * spinLargeWFI x N t σ j r := by
    funext r
    unfold spinLargeWindowWeightFI spinLargeWFI spinWindowApproxFI c
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [spinLargeWindowSliceFI, h, spinLargeCleanLinearFI]

noncomputable def spinLargePointFI {Q : ℕ} (E : ℕ) (j : Bool × ZMod Q × ZMod Q)
    (z : GaussianInt) : ℂ :=
  if SpinLowFI E z ∧ SpinPointFI Q z = j then gSpin z else 0

lemma spinLargePointBoundFI {Q : ℕ} (E : ℕ) (j : Bool × ZMod Q × ZMod Q)
    (z : GaussianInt) : ‖spinLargePointFI E j z‖ ≤ 1 := by
  unfold spinLargePointFI
  split
  · unfold gSpin
    rcases jacobiSym.trichotomy z.im z.re.natAbs with he | he | he <;> rw [he] <;> simp
  · simp

private lemma spinLargePhaseLinearFI (x : ℝ) (N t : ℕ) (ht : 1 ≤ t) (z y : GaussianInt)
    (F : Bool → ℂ) :
    ∑ σ : Bool, spinLargePhaseFI x N t σ z y * F σ =
    ∑ j ∈ SpinClassesFI t (spinCutoffFI x) ht,
      (SpinCellWeightFI x N t (spinCutoffFI x) ht j : ℂ) *
      spinLargePointFI (spinCutoffFI x) j.2.1 z *
      spinLargePointFI (spinCutoffFI x) j.2.2 y * F j.1 := by
  let E := spinCutoffFI x
  let Q := SpinModulusFI t E
  have : NeZero Q := ⟨by unfold Q SpinModulusFI; positivity⟩
  let I := fun σ : Bool => (σ, SpinPointFI Q z, SpinPointFI Q y)
  have hi : ∀ σ ∈ (Finset.univ : Finset Bool), I σ ∈ SpinClassesFI t E ht := by
    intro σ _
    unfold SpinClassesFI
    exact Finset.mem_univ _
  rw [← Finset.sum_subset (show Finset.univ.image I ⊆ SpinClassesFI t E ht by
    intro j hj
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hj
    exact hi σ hσ) (by
      rintro ⟨σ, a, b⟩ _ hne
      by_cases ha : SpinPointFI Q z = a
      · have hb : SpinPointFI Q y ≠ b := by
          intro hb
          exact hne (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, by simp [I, ha, hb]⟩)
        simp [spinLargePointFI, show SpinPointFI (SpinModulusFI t (spinCutoffFI x)) y ≠ b from hb]
      · simp [spinLargePointFI, show SpinPointFI (SpinModulusFI t (spinCutoffFI x)) z ≠ a from ha])]
  rw [Finset.sum_image (by intro a _ b _ he; exact congrArg Prod.fst he)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [spinLargePhaseFI, show 0 < t from ht, ↓reduceDIte, spinLargePointFI, I, Q, E, and_true]
  by_cases hz : SpinLowFI (spinCutoffFI x) z <;>
    by_cases hy : SpinLowFI (spinCutoffFI x) y <;> simp [hz, hy]


noncomputable def spinLargeTermFI (x : ℝ) (N k K M₀ M₁ t m : ℕ) (w : ℕ → ℂ)
    (u v : GaussianInt → ℂ) (i : SpinPairFI) : ℂ :=
  if (m : ℤ) ∣ gCross i.1 i.2 then
    u i.1 * v i.2 * ((midArchFI k M₀ M₁ i.1 i.2 *
      polarFejerKernel (1 / Real.log x ^ 44) (midEpsFI x) (midKFI x) i.1 i.2 : ℝ) : ℂ) *
      spinLargeBaseFI x i.1 i.2 *
      jacobiCleanSliceFI (spinLargeBandFI x N K t N) w (P0Clean x) i.1 i.2
  else 0

set_option maxHeartbeats 1200000 in
lemma spinLargeTermBoundFI {x B : ℝ} {D N k K M₀ M₁ t m : ℕ} {w : ℕ → ℂ}
    (hb : ∀ u v : GaussianInt → ℂ, (∀ z, ‖u z‖ ≤ 1) → (∀ z, ‖v z‖ ≤ 1) →
      ‖spinLargeFormFI x D N k K t m (spinLargeBandFI x N K t N) w u v‖ ≤ B)
    {a b : GaussianInt → ℂ} (ha : ∀ z, ‖a z‖ ≤ 1) (hb' : ∀ z, ‖b z‖ ≤ 1) :
    ‖∑ i ∈ midBoxFI D N, spinLargeTermFI x N k K M₀ M₁ t m w a b i‖ ≤
      radIntegral M₀ M₁ / 2 * B := by
  let F (i : SpinPairFI) : ℂ := if (m : ℤ) ∣ gCross i.1 i.2 then
    ((midArchFI k M₀ M₁ i.1 i.2 * polarFejerKernel (1 / Real.log x ^ 44)
      (midEpsFI x) (midKFI x) i.1 i.2 * midRatioFI x i.1 i.2 : ℝ) : ℂ) *
      jacobiCleanSliceFI (spinLargeBandFI x N K t N) w (P0Clean x) i.1 i.2 else 0
  have h (u v : GaussianInt → ℂ) (hu : ∀ z, ‖u z‖ ≤ 1) (hv : ∀ z, ‖v z‖ ≤ 1) :
      ‖∑ i ∈ midBoxFI D N, u i.1 * v i.2 * F i‖ ≤ radIntegral M₀ M₁ / 2 * B := by
    have he : (∑ i ∈ midBoxFI D N, u i.1 * v i.2 * F i) =
        ((radIntegral M₀ M₁ / 2 : ℝ) : ℂ) *
          spinLargeFormFI x D N k K t m (spinLargeBandFI x N K t N) w u v := by
      rw [midBoxFI, Finset.sum_product, spinLargeFormFI, Finset.inter_self, localFormFI, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [F,midArchFI]
      split_ifs
      · push_cast; ring
      · simp
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (radIntegral_nonneg _ _) (by norm_num : (0 : ℝ) ≤ 2))]
    exact mul_le_mul_of_nonneg_left (hb u v hu hv) (div_nonneg (radIntegral_nonneg _ _) (by norm_num))
  have hc := mid_base_contraction_fi (midBoxFI D N) Prod.fst Prod.snd F h
    (oddPrimesLe (P0Clean x)) (fun _ hp => (mem_oddPrimesLe_iff.mp hp).1) a b ha hb'
  refine le_trans (le_of_eq (congrArg (fun t : ℂ => ‖t‖) (Finset.sum_congr rfl ?_))) hc
  intro i _
  unfold spinLargeTermFI F spinLargeBaseFI
  split_ifs
  · push_cast; ring
  · simp

noncomputable def spinLargeLeftFI (x : ℝ) (N t : ℕ) (α : ℕ → ℝ)
    (j : SpinClassFI (SpinModulusFI t (spinCutoffFI x))) (c : SpinWindowIndexFI)
    (i : ℕ × ℕ × ℕ) (z : GaussianInt) : ℂ :=
  (α z.norm.toNat : ℂ) * spinLargePointFI (spinCutoffFI x) j.2.1 z *
    (spinWindowLeftFI x N c z : ℂ) * (spinLargeMobWeightFI t i z : ℂ)

noncomputable def spinLargeRightFI (x : ℝ) (N t : ℕ) (α : ℕ → ℝ)
    (j : SpinClassFI (SpinModulusFI t (spinCutoffFI x))) (c : SpinWindowIndexFI)
    (y : GaussianInt) : ℂ :=
  (α y.norm.toNat : ℂ) * spinLargePointFI (spinCutoffFI x) j.2.2 y *
    (spinWindowRightFI x N c y : ℂ)

private lemma spinLargeFactorsFI {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma spinLargeLeftBoundFI {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    (x : ℝ) (N t : ℕ) (j : SpinClassFI (SpinModulusFI t (spinCutoffFI x)))
    (c : SpinWindowIndexFI) (i : ℕ × ℕ × ℕ) (z : GaussianInt) :
    ‖spinLargeLeftFI x N t α j c i z‖ ≤ 1 := by
  refine spinLargeFactorsFI (spinLargeFactorsFI (spinLargeFactorsFI ?_
    (spinLargePointBoundFI _ _ _)) ?_) ?_
  · simpa using ha z.norm.toNat
  · simpa using spinWindowLeftBoundFI x N c z
  · simpa using spinLargeMobWeightBoundFI t i z

lemma spinLargeRightBoundFI {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    (x : ℝ) (N t : ℕ) (j : SpinClassFI (SpinModulusFI t (spinCutoffFI x)))
    (c : SpinWindowIndexFI) (z : GaussianInt) :
    ‖spinLargeRightFI x N t α j c z‖ ≤ 1 := by
  refine spinLargeFactorsFI (spinLargeFactorsFI ?_ (spinLargePointBoundFI _ _ _)) ?_
  · simpa using ha z.norm.toNat
  · simpa using spinWindowRightBoundFI x N c z

set_option maxHeartbeats 1600000 in
lemma spinLargeLayerLinearFI (x : ℝ) (N k K M₀ M₁ t : ℕ) (ht : 1 ≤ t) (α : ℕ → ℝ)
    (p : SpinPairFI) :
    (midSmoothCoefFI x k M₀ M₁ α p : ℂ) *
      ((spinLargeMobFI t (spinLargeCutFI x) p.1 p.2 : ℂ) * spinLargeLayerFI x N K t p.1 p.2) =
    ∑ j ∈ SpinClassesFI t (spinCutoffFI x) ht, ∑ c ∈ spinWindowCellsFI x,
      ∑ i ∈ spinLargeIndicesFI t (spinLargeCutFI x),
        (SpinCellWeightFI x N t (spinCutoffFI x) ht j : ℂ) *
        spinLargeTermFI x N k K M₀ M₁ t (spinLargeModFI t i) (spinLargeWFI x N t j.1 c)
          (spinLargeLeftFI x N t α j c i) (spinLargeRightFI x N t α j c) p := by
  rw [spinLargeLayerFI, spinLargePhaseLinearFI x N t ht p.1 p.2
    (fun σ => spinLargeWindowSliceFI x N K t σ p.1 p.2)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spinLargeWindowLinearFI]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [spinLargeMobFI, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold spinLargeTermFI spinLargeLeftFI spinLargeRightFI midSmoothCoefFI
  split_ifs
  · push_cast
    ring
  · simp


private lemma spinLargeFamilyBoundFI {ι κ : Type*} {s : Finset ι} {I : Finset κ}
    {a b : ℝ} (hI : (I.card : ℝ) ≤ a) (hb : 0 ≤ b) {f : ι → κ → ℂ}
    (h : ∀ j ∈ I, ‖∑ i ∈ s, f i j‖ ≤ b) :
    ‖∑ i ∈ s, ∑ j ∈ I, f i j‖ ≤ a * b := by
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hI hb

private lemma spinLargeTotalCostFI {x : ℝ} {N M₀ M₁ : ℕ} (hx : 0 < x)
    (hl : 10 ^ 16 ≤ Real.log x) (hm : N * M₁ ≤ ⌊x⌋₊) :
    (Real.log x) ^ 401 * ((Real.log x) ^ 2113 * ((Real.log x) ^ 4000 *
      ((Real.log x) ^ 3202 * (radIntegral M₀ M₁ / 2 *
      ((N : ℝ) * Real.sqrt N / (Real.log x) ^ 10349))))) ≤
    1 / 128 * midBudgetFI x N := by
  have h1 : 1 ≤ Real.log x := by linarith
  have hp : 0 < Real.log x := by linarith
  have hr := radIntegral_nonneg M₀ M₁
  have hs : radIntegral M₀ M₁ / 2 * Real.sqrt N ≤ Real.sqrt x := by
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (radIntegral_le M₀ M₁) (by norm_num : (0 : ℝ) ≤ 2))
      (Real.sqrt_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity), div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have hnm : (N : ℝ) * (M₁ : ℝ) ≤ x := by
      rw [← Nat.cast_mul]
      exact (Nat.cast_le.mpr hm).trans (Nat.floor_le hx.le)
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hx.le]
    nlinarith
  have hl' : (128 : ℝ) * 576 ≤ Real.log x ^ 591 :=
    (by norm_num : (128 : ℝ) * 576 ≤ 10 ^ 16).trans (hl.trans (le_self_pow₀ h1 (by decide)))
  calc
    _ = (N : ℝ) * (radIntegral M₀ M₁ / 2 * Real.sqrt N) / Real.log x ^ 633 := by
      rw [show (Real.log x) ^ 10349 = (Real.log x) ^ 9716 * (Real.log x) ^ 633 by rw [← pow_add]]
      field_simp
    _ ≤ (N : ℝ) * Real.sqrt x / Real.log x ^ 633 := by gcongr
    _ ≤ _ := by
      unfold midBudgetFI
      rw [show Real.log x ^ 633 = Real.log x ^ 591 * Real.log x ^ 42 by rw [← pow_add]]
      refine (div_le_div_of_nonneg_left (by positivity)
        (show 0 < 128 * 576 * Real.log x ^ 42 by positivity)
        (mul_le_mul_of_nonneg_right hl' (by positivity))).trans_eq ?_
      ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem spinLargeExpandedBoundFI :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ {D N k K M₀ M₁ : ℕ} {α : ℕ → ℝ},
      0 < x → 10 ^ 16 ≤ Real.log x → ⌊x ^ ((1 : ℝ) / 4)⌋₊ ≤ D →
      2 ≤ D → D ≤ N → N ≤ 2 * D → (N : ℝ) ≤ x → N * M₁ ≤ ⌊x⌋₊ →
      k ≤ twoAdicCutoffK x → spinLargeKFI x ≤ K → (∀ n, |α n| ≤ 1) →
      ‖∑ i ∈ midBoxFI D N, (midSmoothCoefFI x k M₀ M₁ α i : ℂ) *
        spinLargeExpandedFI x N K i‖ ≤ 1 / 128 * midBudgetFI x N := by
  filter_upwards [spinLargeFormBoundFI] with x hs
  intro D N k K M₀ M₁ α hx hl hd h0 h01 h12 hnx hm hk hK ha
  have hl16 : 16 ≤ Real.log x := by linarith
  have hl2 : 2 ≤ Real.log x := by linarith
  have hr := radIntegral_nonneg M₀ M₁
  have htcard : ((Finset.Icc 1 (2 * P0Clean x ^ 4)).card : ℝ) ≤ (Real.log x) ^ 401 := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact spinLargePowerFI hl2
  refine le_trans ?_ (spinLargeTotalCostFI (M₀ := M₀) hx hl hm)
  simp only [spinLargeExpandedFI, Finset.mul_sum]
  apply spinLargeFamilyBoundFI htcard (by positivity)
  intro t ht
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
  simp only [spinLargeLayerLinearFI x N k K M₀ M₁ t ht1 α]
  apply spinLargeFamilyBoundFI (spinLargeClassesCardFI hl16 ht1 ht2) (by positivity)
  intro j _
  apply spinLargeFamilyBoundFI (spinWindowCardFI hl2) (by positivity)
  intro c _
  apply spinLargeFamilyBoundFI (spinLargeIndicesCardFI hl2 ht2) (by positivity)
  intro i hi
  rw [← Finset.mul_sum, norm_mul]
  have hweight : ‖(SpinCellWeightFI x N t (spinCutoffFI x) ht1 j : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact SpinCellWeightBoundFI _ _ _ _ _ _
  refine (mul_le_of_le_one_left (norm_nonneg _) hweight).trans ?_
  apply spinLargeTermBoundFI _ (spinLargeLeftBoundFI ha _ _ _ _ _ _)
    (spinLargeRightBoundFI ha _ _ _ _ _)
  intro u v hu hv
  exact hs hd h0 h01 h12 hnx hk hK ht1 ht2 hi (spinLargeWBoundFI _ _ _ _ _) hu hv


private lemma spinLargeMobCostFI {x : ℝ} {N : ℕ} (hx : 0 < x)
    (hl : 10 ^ 16 ≤ Real.log x) (hn : 1 ≤ N) :
    midScaleFI x N * (200 * Real.log x) * (2 * Real.log x ^ 2) *
      ((N : ℝ) ^ 2 / Real.log x ^ 120) ≤ 1 / 128 * midBudgetFI x N := by
  have hp : 0 < Real.log x := by linarith
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hh : (400 : ℝ) * 128 * 576 ≤ Real.log x ^ 75 :=
    (by norm_num : (400 : ℝ) * 128 * 576 ≤ 10 ^ 16).trans
      (hl.trans (le_self_pow₀ (by linarith) (by decide)))
  unfold midBudgetFI midScaleFI
  field_simp
  nlinarith only [hh]

lemma spinLargeMobPointFI {x : ℝ} {D N K : ℕ} (hτ : MidTauFI x)
    {i : SpinPairFI} (hi : i ∈ midBoxFI D N) (hc : gCross i.1 i.2 ≠ 0) :
    ‖spinLargeExpandedFI x N K i - spinLargeSelectedFI x N K i‖ ≤
      2 * Real.log x ^ 2 * ∑ t ∈ Finset.Icc 1 (2 * P0Clean x ^ 4),
        |spinLargeMobFI t (spinLargeCutFI x) i.1 i.2 -
          (if spinBadFI i.1 i.2 = t then 1 else 0)| *
            ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 2 := by
  rw [spinLargeSelectedFI, ite_eq_right hc, spinLargeExpandedFI, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [← sub_mul, norm_mul, show (if spinBadFI i.1 i.2 = t then (1 : ℂ) else 0) =
    ((if spinBadFI i.1 i.2 = t then (1 : ℝ) else 0 : ℝ) : ℂ) by split <;> simp,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (spinLargeLayerBoundFI hτ K t hi hc)
    (abs_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem spinLargeMobBudgetFI :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ {D N k K M₀ M₁ : ℕ} {α : ℕ → ℝ},
      0 < x → 10 ^ 16 ≤ Real.log x → MidTauFI x →
      2 ≤ D → D ≤ N → N ≤ 2 * D → (N : ℝ) ≤ x → N * M₁ ≤ ⌊x⌋₊ →
      (∀ n, |α n| ≤ 1) →
      ‖(∑ i ∈ midBoxFI D N, (midSmoothCoefFI x k M₀ M₁ α i : ℂ) *
        spinLargeSelectedFI x N K i) -
        ∑ i ∈ midBoxFI D N, (midSmoothCoefFI x k M₀ M₁ α i : ℂ) *
          spinLargeExpandedFI x N K i‖ ≤ 1 / 128 * midBudgetFI x N := by
  filter_upwards [spinLargeMobTailFI] with x htail
  intro D N k K M₀ M₁ α hx hl hτ h0 h01 h12 hnx hm ha
  have hl16 : 16 ≤ Real.log x := by linarith
  have hlp : 0 < Real.log x := by linarith
  have hs : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  let S := (midBoxFI D N).filter (fun i => gCross i.1 i.2 ≠ 0)
  let C := midScaleFI x N * (200 * Real.log x) * (2 * Real.log x ^ 2)
  have hc : 0 ≤ C := by unfold C; positivity
  rw [norm_sub_rev, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (spinLargeMobCostFI hx hl (by omega : 1 ≤ N))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (htail h0 h01 h12 hnx) hc)
  rw [← Finset.sum_subset (show S ⊆ midBoxFI D N from Finset.filter_subset _ _) (by
    intro i hi hn
    have he : gCross i.1 i.2 = 0 := by
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨hi, hne⟩)
    have hex : spinLargeExpandedFI x N K i = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      rw [spinLargeMobCrossZeroFI (Finset.mem_Icc.mp ht).1 he, Complex.ofReal_zero, zero_mul]
    simp [hex, spinLargeSelectedFI, he])]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  obtain ⟨hi', hne⟩ := Finset.mem_filter.mp hi
  have hb := spinSmoothCoefFI_bound (k := k) (M₀ := M₀) hx hl16 (by omega : 1 ≤ D)
    h01 h12 hm ha hi'
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul hb (spinLargeMobPointFI (K := K) hτ hi' hne) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  exact (mul_assoc _ _ _).symm


set_option maxHeartbeats 1600000 in
theorem spinLargeSelectedBudgetFI (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 40) :
    ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ),
        ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D →
        D ≤ N → N ≤ 2 * D → N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ → N * M₁ ≤ ⌊x⌋₊ →
        x / (2 * (Real.log x) ^ 8) ≤ (D : ℝ) * M₀ →
        k ≤ twoAdicCutoffK x → (∀ n, |α n| ≤ 1) → ∀ K : ℕ, spinLargeKFI x ≤ K →
        ‖∑ i ∈ superGoodOffPos x δ D N, (midCoefFI x k M₀ M₁ α i : ℂ) *
          spinLargeSelectedFI x N K i‖ ≤ 1 / 32 * midBudgetFI x N := by
  obtain ⟨X, hx16, hs⟩ := spinSmoothTransferFI δ hδ hδ'
  have he : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ := by
    filter_upwards [(tendsto_rpow_atTop (by positivity : 0 < (1 : ℝ) / 4 + δ)).eventually
      (Filter.eventually_ge_atTop 2)] with x h
    exact Nat.le_floor (by simpa using h)
  obtain ⟨Y,hy⟩ := Filter.eventually_atTop.mp (spinLargeExpandedBoundFI.and
    (spinLargeMobBudgetFI.and (eventually_midTauFI.and (he.and
      (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (10 ^ 16)))))))
  refine ⟨max X Y, hx16.trans (le_max_left _ _), ?_⟩
  intro x hx D N M₀ M₁ k α hd h01 h12 hn hm0 hm1 hm2 hm hlo hk ha K hK
  obtain ⟨hx',hy'⟩ := max_le_iff.mp hx
  obtain ⟨hb, ht, hτ, hd', hl⟩ := hy x hy'
  have hx0 : 0 < x := by linarith
  have h0 := hd'.trans hd
  have hnx : (N : ℝ) ≤ x := (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_right N (hm0.trans hm1)).trans hm)).trans (Nat.floor_le hx0.le)
  have hd4 := (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
    (show (1 : ℝ) / 4 ≤ 1 / 4 + δ by linarith))).trans hd
  have hsm := hs x hx' D N M₀ M₁ k α hd h01 h12 hn hm0 hm1 hm2 hm hlo hk ha
    (spinLargeSelectedFI x N K) (fun i _ hc => by simp [spinLargeSelectedFI, hc])
    (fun i hi hc => spinLargeSelectedBoundFI hτ K hi hc)
  have hex := hb (k := k) (M₀ := M₀) hx0 hl hd4 h0 h01 h12 hnx hm hk hK ha
  have hmo := ht (k := k) (K := K) (M₀ := M₀) hx0 hl hτ h0 h01 h12 hnx hm ha
  have htri {a b : ℂ} {A B : ℝ} (hab : ‖a - b‖ ≤ A) (hbb : ‖b‖ ≤ B) : ‖a‖ ≤ A + B := by
    simpa using (norm_add_le (a - b) b).trans (add_le_add hab hbb)
  exact (htri hsm (htri hmo hex)).trans_eq (by ring)


set_option maxHeartbeats 1200000 in
theorem spinLargeModelBoundFI (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 40) :
    ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ),
        ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D →
        D ≤ N → N ≤ 2 * D → N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ → N * M₁ ≤ ⌊x⌋₊ →
        x / (2 * (Real.log x) ^ 8) ≤ (D : ℝ) * M₀ →
        k ≤ twoAdicCutoffK x → (∀ n, |α n| ≤ 1) → ∀ K : ℕ, spinLargeKFI x ≤ K →
        |∑ i ∈ SpinLowPairsFI x δ D N (spinCutoffFI x),
          midCoefFI x k M₀ M₁ α i *
            ((complementSpinSymbol x N (spinBadFI i.1 i.2) i.1 i.2 : ℝ) *
              compWeightModelFI x i.1 i.2 (spinLargeCleanSetFI x N K i.1 i.2))| ≤
              1 / 16 * midBudgetFI x N := by
  obtain ⟨X, hx16, hs⟩ := spinLargeSelectedBudgetFI δ hδ hδ'
  have he : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ := by
    filter_upwards [(tendsto_rpow_atTop (by positivity : 0 < (1 : ℝ) / 4 + δ)).eventually
      (Filter.eventually_ge_atTop 2)] with x h
    exact Nat.le_floor (by simpa using h)
  obtain ⟨Y,hy⟩ := Filter.eventually_atTop.mp (eventually_midTauFI.and (he.and
    (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (10 ^ 16)))))
  refine ⟨max X Y, hx16.trans (le_max_left _ _), ?_⟩
  intro x hx D N M₀ M₁ k α hd h01 h12 hn hm0 hm1 hm2 hm hlo hk ha K hK
  obtain ⟨hx',hy'⟩ := max_le_iff.mp hx
  obtain ⟨hτ, hd', hl⟩ := hy x hy'
  have hx0 : 0 < x := by linarith
  have hnx : (N : ℝ) ≤ x := (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_right N (hm0.trans hm1)).trans hm)).trans (Nat.floor_le hx0.le)
  have hsel := hs x hx' D N M₀ M₁ k α hd h01 h12 hn hm0 hm1 hm2 hm hlo hk ha K hK
  have hw := spinWindowBudgetFI (δ := δ) (M₀ := M₀) (k := k) hx0 hl hτ (hd'.trans hd)
    h01 h12 hnx hm hK ha
  have htri {a b : ℂ} {A B : ℝ} (hab : ‖a - b‖ ≤ A) (hbb : ‖b‖ ≤ B) : ‖a‖ ≤ A + B := by
    simpa using (norm_add_le (a - b) b).trans (add_le_add hab hbb)
  have h := htri hw hsel
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have hb : 0 ≤ midBudgetFI x N := by unfold midBudgetFI; positivity
  exact h.trans (by linarith only [hb])

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
noncomputable section

theorem spinBadAbsFI {x δ : ℝ} {D N : ℕ} {i : GaussianInt × GaussianInt}
    (hi : i ∈ superGoodOffPos x δ D N) :
    |(complementSpinSymbol x N (spinBadFI i.1 i.2) i.1 i.2 : ℝ)| ≤ 1 := by
  by_cases hd : (upperDivisorsFI x N i.1 i.2).Nonempty
  · obtain ⟨d, hd⟩ := hd
    rw [(spinBadSupportFI hi hd).2.2.2]
    rcases jacobiSym.trichotomy (i.1.re * i.2.re) (qClean i.1 i.2) with e | e | e <;>
      rw [e] <;> norm_num
  · simp [complementSpinSymbol, Finset.not_nonempty_iff_eq_empty.mp hd]

theorem spinLargeSubFI (x : ℝ) (N K : ℕ) (a b : GaussianInt) :
    spinLargeCleanSetFI x N K a b ⊆ (qClean a b).divisors := by
  intro r hr
  have hq : Odd (qClean a b) := by
    unfold qClean
    exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
      (fun _ hp => (Finset.mem_filter.mp hp).2.1)
  exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hr).2.1, hq.pos.ne'⟩

def spinLargeModelSumFI (x δ : ℝ) (D N M₀ M₁ k E K : ℕ) (α : ℕ → ℝ) :=
  ∑ i ∈ SpinLowPairsFI x δ D N E, midCoefFI x k M₀ M₁ α i *
    ((complementSpinSymbol x N (spinBadFI i.1 i.2) i.1 i.2 : ℝ) *
      compWeightModelFI x i.1 i.2 (spinLargeCleanSetFI x N K i.1 i.2))

lemma spinLargeApproxFI {x δ : ℝ} {D N k M₀ M₁ E : ℕ}
    (hx : 0 < x) (hL : 10 ^ 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N)
    (hn : N ≤ 2 * D) (hm : N * M₁ ≤ ⌊x⌋₊) (hN : (N : ℝ) ≤ x)
    {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1) :
    |(∑ u ∈ Finset.Icc 1 (N / (largeDThreshold N + 1)) \ SpinTailSmallFI x,
      SpinTailOldSumFI x δ D N M₀ M₁ k E α u) -
      spinLargeModelSumFI x δ D N M₀ M₁ k E (spinLargeKFI x) α| ≤
      1 / 128 * midBudgetFI x N := by
  have he : Finset.Icc 1 (N / (largeDThreshold N + 1)) \ SpinTailSmallFI x =
      spinLargeRangeSetFI N (spinLargeKFI x) := by
    ext u
    rw [Finset.mem_sdiff, spinLargeRangeSetFI, Finset.mem_filter, SpinTailSmallFI,
      Finset.mem_Icc, Finset.mem_Icc, spinLargeKFI]
    omega
  rw [he]
  have hz := spinLargeSumFI x δ D N (spinLargeKFI x) E (spinLargeMinLeFI (by linarith))
    (fun a b => midCoefFI x k M₀ M₁ α (a,b))
  unfold SpinTailOldSumFI
  rw [hz]
  have hsub : SpinLowPairsFI x δ D N E ⊆ superGoodOffPos x δ D N := Finset.filter_subset _ _
  exact compWeightBudgetFI (k := k) (M₀ := M₀) hsub hx hL hd hdn hn hm hN ha
    (fun i => spinLargeCleanSetFI x N (spinLargeKFI x) i.1 i.2)
    (fun _ _ => spinLargeSubFI _ _ _ _ _)
    (fun i => (complementSpinSymbol x N (spinBadFI i.1 i.2) i.1 i.2 : ℝ))
    (fun _ hi => spinBadAbsFI (hsub hi))

end
end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
