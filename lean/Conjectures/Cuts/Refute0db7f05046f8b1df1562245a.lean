import Mathlib

private noncomputable def Mset3 (d : ℕ) : Finset (Polynomial (ZMod 3)) :=
  @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _)
    (fun c => Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) Finset.univ

private noncomputable def Vset3 (d : ℕ) : Finset (Polynomial (ZMod 3)) :=
  @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _)
    (fun c => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) Finset.univ

private lemma polyVec_natDegree_lt_rv {K : Type} [Field K] {d : ℕ} (hd : 1 ≤ d) (c : Fin d → K) :
    (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree < d := by
  have hle : (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    calc (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree
        ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ (i : ℕ)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (i : ℕ) := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ d - 1 := by have := i.isLt; omega
  omega

private lemma polyVec_coeff_rv {K : Type} [Field K] (d : ℕ) (c : Fin d → K) (j : ℕ) :
    (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      if h : j < d then c ⟨j, h⟩ else 0 := by
  have hsum : (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin d, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff K j) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < d
  · rw [dif_pos hj, Finset.sum_eq_single (⟨j, hj⟩ : Fin d)]
    · simp
    · intro b _ hb
      have : j ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [this]
    · simp
  · rw [dif_neg hj, Finset.sum_eq_zero]
    intro b _
    have : j ≠ b.1 := by have := b.isLt; omega
    simp [this]

private lemma polyVec_injective_rv {K : Type} [Field K] (d : ℕ) :
    Function.Injective (fun c : Fin d → K => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) := by
  intro c₁ c₂ h
  funext i
  have hc := congr_arg (fun p => p.coeff i.1) h
  rw [polyVec_coeff_rv, polyVec_coeff_rv, dif_pos i.isLt, dif_pos i.isLt] at hc
  exact hc

private lemma monicOf_injective_rv {K : Type} [Field K] (d : ℕ) :
    Function.Injective (fun c : Fin d → K =>
      Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) := by
  intro c₁ c₂ h
  exact polyVec_injective_rv d (add_left_cancel h)

private lemma monicOf_monic_rv {K : Type} [Field K] (d : ℕ) (c : Fin d → K) :
    (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).Monic := by
  by_cases hd : d = 0
  · subst hd; simp
  · exact (Polynomial.monic_X_pow d).add_of_left
      (by
        rw [Polynomial.degree_X_pow]
        have hlt := polyVec_natDegree_lt_rv (by omega) c
        by_cases h0 : (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = 0
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
        · rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hlt)

private lemma monicOf_natDegree_rv {K : Type} [Field K] (d : ℕ) (c : Fin d → K) :
    (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree = d := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hlt : (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree <
        (Polynomial.X ^ d : Polynomial K).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      exact polyVec_natDegree_lt_rv (by omega) c
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma mem_Vset3_of_natDegree_lt {d : ℕ} {p : Polynomial (ZMod 3)}
    (hp : p = 0 ∨ p.natDegree < d) : p ∈ Vset3 d := by
  unfold Vset3
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun i => p.coeff i.1, ?_⟩
  ext j
  rw [polyVec_coeff_rv]
  by_cases hj : j < d
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    rcases hp with rfl | hlt
    · simp
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma mem_Mset3_of_monic_deg {d : ℕ} {p : Polynomial (ZMod 3)}
    (hm : p.Monic) (hd : p.natDegree = d) : p ∈ Mset3 d := by
  unfold Mset3
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun i => p.coeff i.1, ?_⟩
  ext j
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, polyVec_coeff_rv]
  by_cases hj : j < d
  · have hne : j ≠ d := by omega
    simp [hj, hne]
  · simp only [hj, ↓reduceDIte, add_zero]
    by_cases heq : j = d
    · subst heq; simp [← hd, hm.coeff_natDegree]
    · simp only [heq, ↓reduceIte]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma mem_Mset3_spec {d : ℕ} {p : Polynomial (ZMod 3)} (hp : p ∈ Mset3 d) :
    p.Monic ∧ p.natDegree = d := by
  unfold Mset3 at hp
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨c, rfl⟩ := hp
  exact ⟨monicOf_monic_rv d c, monicOf_natDegree_rv d c⟩

private lemma mem_Vset3_natDegree_lt {d : ℕ} (hd : 1 ≤ d) {p : Polynomial (ZMod 3)}
    (hp : p ∈ Vset3 d) : p.natDegree < d := by
  unfold Vset3 at hp
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨c, rfl⟩ := hp
  exact polyVec_natDegree_lt_rv hd c

private lemma card_Mset3 (d : ℕ) : (Mset3 d).card = 3 ^ d := by
  classical
  unfold Mset3
  rw [@Finset.card_image_of_injective _ _ _ (Classical.decEq _) Finset.univ (monicOf_injective_rv d),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma card_Vset3 (d : ℕ) : (Vset3 d).card = 3 ^ d := by
  classical
  unfold Vset3
  rw [@Finset.card_image_of_injective _ _ _ (Classical.decEq _) Finset.univ (polyVec_injective_rv d),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma geom_sum_zmod3 (y : ℕ) (hy : 1 ≤ y) :
    2 * (∑ k ∈ Finset.Ico 1 y, 3 ^ (2 * y - k)) + 3 ^ (y + 1) = 3 ^ (2 * y) := by
  induction y with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hscale : ∑ k ∈ Finset.Ico 1 m, 3 ^ (2 * (m + 1) - k) =
          9 * ∑ k ∈ Finset.Ico 1 m, 3 ^ (2 * m - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        have : 2 * (m + 1) - k = (2 * m - k) + 2 := by omega
        rw [this, pow_add]; ring
      rw [hscale]
      have h1 : 2 * (m + 1) - m = m + 2 := by omega
      rw [h1]
      have hih := ih hm1
      have h9 : 3 ^ (2 * (m + 1)) = 9 * 3 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
      have h3m2 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [pow_succ]; ring
      rw [h9, h3m2]
      linarith

private lemma coprime_pair_card_lb (y : ℕ) (hy : 1 ≤ y) :
    3 ^ (2 * y) ≤ 2 * (@Finset.filter (Polynomial (ZMod 3) × Polynomial (ZMod 3))
      (fun ar => IsCoprime ar.2 ar.1) (Classical.decPred _) (Mset3 y ×ˢ Vset3 y)).card := by
  classical
  let good := @Finset.filter (Polynomial (ZMod 3) × Polynomial (ZMod 3))
    (fun ar => IsCoprime ar.2 ar.1) (Classical.decPred _) (Mset3 y ×ˢ Vset3 y)
  let bad := @Finset.filter (Polynomial (ZMod 3) × Polynomial (ZMod 3))
    (fun ar => ¬IsCoprime ar.2 ar.1) (Classical.decPred _) (Mset3 y ×ˢ Vset3 y)
  let bad0 : Finset (Polynomial (ZMod 3) × Polynomial (ZMod 3)) :=
    (Mset3 y).image (fun a => (a, (0 : Polynomial (ZMod 3))))
  let badK : ℕ → Finset (Polynomial (ZMod 3) × Polynomial (ZMod 3)) := fun k =>
    (Mset3 k ×ˢ (Mset3 (y - k) ×ˢ Vset3 (y - k))).image (fun t => (t.1 * t.2.1, t.1 * t.2.2))
  have hsub : bad ⊆ bad0 ∪ (Finset.Ico 1 y).biUnion badK := by
    intro ⟨a, r⟩ hmem
    simp only [bad, Finset.mem_filter, Finset.mem_product] at hmem
    rcases hmem with ⟨⟨ha, hr⟩, hncop⟩
    by_cases hr0 : r = 0
    · subst hr0
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      have haM := mem_Mset3_spec ha
      have hrDeg := mem_Vset3_natDegree_lt hy hr
      obtain ⟨g0, hg0_def⟩ : ∃ g0 : Polynomial (ZMod 3), g0 = EuclideanDomain.gcd r a := ⟨_, rfl⟩
      have hg0_dvd_r : g0 ∣ r := hg0_def ▸ EuclideanDomain.gcd_dvd_left r a
      have hg0_dvd_a : g0 ∣ a := hg0_def ▸ EuclideanDomain.gcd_dvd_right r a
      have hg0_ne : g0 ≠ 0 := by
        intro h0
        rw [h0] at hg0_dvd_r
        exact hr0 (zero_dvd_iff.mp hg0_dvd_r)
      have hlc_ne : g0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0_ne
      obtain ⟨g, hg_def⟩ : ∃ g : Polynomial (ZMod 3), g = g0 * Polynomial.C g0.leadingCoeff⁻¹ := ⟨_, rfl⟩
      have hgM : g.Monic := hg_def ▸ Polynomial.monic_mul_leadingCoeff_inv hg0_ne
      have hg_mul : g * Polynomial.C g0.leadingCoeff = g0 := by
        rw [hg_def, mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hlc_ne, map_one, mul_one]
      have hg_dvd_r : g ∣ r := dvd_trans ⟨Polynomial.C g0.leadingCoeff, hg_mul.symm⟩ hg0_dvd_r
      have hg_dvd_a : g ∣ a := dvd_trans ⟨Polynomial.C g0.leadingCoeff, hg_mul.symm⟩ hg0_dvd_a
      have hg_not_unit : ¬IsUnit g := by
        intro hu
        have hu0 : IsUnit g0 := by
          rw [← hg_mul]
          exact hu.mul (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc_ne))
        obtain ⟨u, huinv⟩ := isUnit_iff_exists_inv.mp hu0
        have hbez : g0 = r * EuclideanDomain.gcdA r a + a * EuclideanDomain.gcdB r a :=
          hg0_def.trans (EuclideanDomain.gcd_eq_gcd_ab r a)
        exact hncop ⟨u * EuclideanDomain.gcdA r a, u * EuclideanDomain.gcdB r a, by
          linear_combination huinv - u * hbez⟩
      have hgk_pos : 1 ≤ g.natDegree := by
        by_contra h0
        have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hgM (by omega)
        exact hg_not_unit (hg1 ▸ isUnit_one)
      have hgk_lt : g.natDegree < y :=
        lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hg_dvd_r hr0) hrDeg
      refine ⟨g.natDegree, Finset.mem_Ico.mpr ⟨hgk_pos, hgk_lt⟩, Finset.mem_image.mpr ?_⟩
      obtain ⟨a₁, ha₁⟩ := hg_dvd_a
      obtain ⟨r₁, hr₁⟩ := hg_dvd_r
      have ha₁_ne : a₁ ≠ 0 := fun h0 => haM.1.ne_zero (by rw [ha₁, h0, mul_zero])
      have ha₁M : a₁.Monic := Polynomial.Monic.of_mul_monic_left hgM (ha₁ ▸ haM.1)
      have ha₁Deg : a₁.natDegree = y - g.natDegree := by
        have hdeg := haM.2
        rw [ha₁, Polynomial.natDegree_mul hgM.ne_zero ha₁_ne] at hdeg
        omega
      have hr₁Deg : r₁ = 0 ∨ r₁.natDegree < y - g.natDegree := by
        by_cases h0 : r₁ = 0
        · exact Or.inl h0
        · right
          have hdeg := hrDeg
          rw [hr₁, Polynomial.natDegree_mul hgM.ne_zero h0] at hdeg
          omega
      exact ⟨(g, a₁, r₁), Finset.mem_product.mpr ⟨mem_Mset3_of_monic_deg hgM rfl,
        Finset.mem_product.mpr ⟨mem_Mset3_of_monic_deg ha₁M ha₁Deg,
          mem_Vset3_of_natDegree_lt hr₁Deg⟩⟩, Prod.ext ha₁.symm hr₁.symm⟩
  have hbad_le : bad.card ≤ 3 ^ y + ∑ k ∈ Finset.Ico 1 y, 3 ^ (2 * y - k) := by
    calc bad.card
        ≤ (bad0 ∪ (Finset.Ico 1 y).biUnion badK).card := Finset.card_le_card hsub
      _ ≤ bad0.card + ((Finset.Ico 1 y).biUnion badK).card := Finset.card_union_le _ _
      _ ≤ (Mset3 y).card + ∑ k ∈ Finset.Ico 1 y, (badK k).card := by
          gcongr
          · exact Finset.card_image_le
          · exact Finset.card_biUnion_le
      _ ≤ 3 ^ y + ∑ k ∈ Finset.Ico 1 y, 3 ^ (2 * y - k) := by
          rw [card_Mset3]
          gcongr with k hk
          calc (badK k).card
              ≤ (Mset3 k ×ˢ (Mset3 (y - k) ×ˢ Vset3 (y - k))).card := Finset.card_image_le
            _ = 3 ^ k * (3 ^ (y - k) * 3 ^ (y - k)) := by
                simp only [Finset.card_product, card_Mset3, card_Vset3]
            _ = 3 ^ (2 * y - k) := by
                rw [Finset.mem_Ico] at hk
                rw [← pow_add, ← pow_add]
                congr 1; omega
  have htot : good.card + bad.card = (Mset3 y ×ˢ Vset3 y).card := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [good, bad, Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [good, bad, Finset.mem_union, Finset.mem_filter]
    tauto
  have hprod : (Mset3 y ×ˢ Vset3 y).card = 3 ^ (2 * y) := by
    rw [Finset.card_product, card_Mset3, card_Vset3, ← pow_add, two_mul]
  have hgeom := geom_sum_zmod3 y hy
  have h3y : 2 * 3 ^ y ≤ 3 ^ (y + 1) := by rw [pow_succ]; omega
  change 3 ^ (2 * y) ≤ 2 * good.card
  omega

private lemma triple_count_lb (M y : ℕ) (hy : 1 ≤ y) (hym : y < M) :
    3 ^ (2 * M) ≤ 2 *
      ∑ m ∈ Mset3 M, ∑ k ∈ Mset3 M,
        (@Finset.filter (Polynomial (ZMod 3)) (fun a => a ∣ (m * k + 1))
          (Classical.decPred _) (Mset3 y)).card := by
  classical
  let good := @Finset.filter (Polynomial (ZMod 3) × Polynomial (ZMod 3))
    (fun ar => IsCoprime ar.2 ar.1) (Classical.decPred _) (Mset3 y ×ˢ Vset3 y)
  let mkInv : Polynomial (ZMod 3) × Polynomial (ZMod 3) → Polynomial (ZMod 3) := fun ar =>
    if hcop : IsCoprime ar.2 ar.1 then (-(Classical.choose hcop)) % ar.1 else 0
  let target : Finset (Polynomial (ZMod 3) × Polynomial (ZMod 3) × Polynomial (ZMod 3)) :=
    (Mset3 M ×ˢ (Mset3 M ×ˢ Mset3 y)).filter (fun t => t.2.2 ∣ (t.1 * t.2.1 + 1))
  let phi : (Polynomial (ZMod 3) × Polynomial (ZMod 3)) × Polynomial (ZMod 3) × Polynomial (ZMod 3) →
      Polynomial (ZMod 3) × Polynomial (ZMod 3) × Polynomial (ZMod 3) :=
    fun x => (x.1.1 * x.2.1 + x.1.2, x.1.1 * x.2.2 + mkInv x.1, x.1.1)
  have hphi_mem : ∀ x ∈ good ×ˢ (Mset3 (M - y) ×ˢ Mset3 (M - y)), phi x ∈ target := by
    rintro ⟨⟨a, r⟩, q₁, q₂⟩ hx
    simp only [good, Finset.mem_product, Finset.mem_filter] at hx
    rcases hx with ⟨⟨⟨ha, hr⟩, hcop⟩, hq₁, hq₂⟩
    have haM := mem_Mset3_spec ha
    have hrDeg := mem_Vset3_natDegree_lt hy hr
    have hq₁M := mem_Mset3_spec hq₁
    have hq₂M := mem_Mset3_spec hq₂
    have haq₁M : (a * q₁).Monic := haM.1.mul hq₁M.1
    have haq₁D : (a * q₁).natDegree = M := by
      rw [Polynomial.natDegree_mul haM.1.ne_zero hq₁M.1.ne_zero, haM.2, hq₁M.2]; omega
    have hm_M : (a * q₁ + r).Monic := by
      refine haq₁M.add_of_left ?_
      rw [Polynomial.degree_eq_natDegree haq₁M.ne_zero, haq₁D]
      by_cases h0 : r = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe M
      · rw [Polynomial.degree_eq_natDegree h0]; exact Nat.cast_lt.mpr (by omega)
    have hm_D : (a * q₁ + r).natDegree = M := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), haq₁D]
    have hinv_deg : mkInv (a, r) = 0 ∨ (mkInv (a, r)).natDegree < y := by
      simp only [mkInv, dite_eq_left hcop]
      by_cases h0 : (-(Classical.choose hcop)) % a = 0
      · exact Or.inl h0
      · right
        have hlt := Polynomial.degree_mod_lt (-(Classical.choose hcop)) haM.1.ne_zero
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree haM.1.ne_zero, haM.2] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have haq₂M : (a * q₂).Monic := haM.1.mul hq₂M.1
    have haq₂D : (a * q₂).natDegree = M := by
      rw [Polynomial.natDegree_mul haM.1.ne_zero hq₂M.1.ne_zero, haM.2, hq₂M.2]; omega
    have hk_M : (a * q₂ + mkInv (a, r)).Monic := by
      refine haq₂M.add_of_left ?_
      rw [Polynomial.degree_eq_natDegree haq₂M.ne_zero, haq₂D]
      rcases hinv_deg with h0 | hlt
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe M
      · by_cases h0 : mkInv (a, r) = 0
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe M
        · rw [Polynomial.degree_eq_natDegree h0]; exact Nat.cast_lt.mpr (by omega)
    have hk_D : (a * q₂ + mkInv (a, r)).natDegree = M := by
      have hlt : (mkInv (a, r)).natDegree < (a * q₂).natDegree := by
        rcases hinv_deg with h0 | hlt
        · rw [h0, Polynomial.natDegree_zero, haq₂D]; omega
        · omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, haq₂D]
    have hdvd : a ∣ ((a * q₁ + r) * (a * q₂ + mkInv (a, r)) + 1) := by
      obtain ⟨v, huv⟩ := Classical.choose_spec hcop
      set u := Classical.choose hcop
      have hdiv_mod : -u = a * (-u / a) + (-u) % a := (EuclideanDomain.div_add_mod (-u) a).symm
      have hinv_eq : mkInv (a, r) = (-u) % a := dite_eq_left hcop
      have hrem : a ∣ (r * mkInv (a, r) + 1) := by
        rw [hinv_eq]
        refine ⟨v - r * (-u / a), ?_⟩
        linear_combination -huv - r * hdiv_mod
      obtain ⟨w, hw⟩ := hrem
      refine ⟨a * q₁ * q₂ + q₁ * mkInv (a, r) + r * q₂ + w, ?_⟩
      linear_combination hw
    simp only [target, phi, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨mem_Mset3_of_monic_deg hm_M hm_D, mem_Mset3_of_monic_deg hk_M hk_D, ha⟩, hdvd⟩
  have hphi_inj : Set.InjOn phi ↑(good ×ˢ (Mset3 (M - y) ×ˢ Mset3 (M - y))) := by
    rintro ⟨⟨a₁, r₁⟩, q₁, q₂⟩ hx₁ ⟨⟨a₂, r₂⟩, q'₁, q'₂⟩ hx₂ heq
    simp only [good, Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hx₁ hx₂
    have ha : a₁ = a₂ := congr_arg (fun t => t.2.2) heq
    subst ha
    have haM := mem_Mset3_spec hx₁.1.1.1
    have hr₁Deg := mem_Vset3_natDegree_lt hy hx₁.1.1.2
    have hr₂Deg := mem_Vset3_natDegree_lt hy hx₂.1.1.2
    have h1 : a₁ * q₁ + r₁ = a₁ * q'₁ + r₂ := congr_arg (fun t => t.1) heq
    have h2 : a₁ * q₂ + mkInv (a₁, r₁) = a₁ * q'₂ + mkInv (a₁, r₂) := congr_arg (fun t => t.2.1) heq
    have hdiff : r₁ - r₂ = a₁ * (q'₁ - q₁) := by linear_combination h1
    have hr : r₁ = r₂ := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd ⟨q'₁ - q₁, hdiff⟩ (sub_ne_zero.mpr hne)
      have hlt : (r₁ - r₂).natDegree < y :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le r₁ r₂) (max_lt hr₁Deg hr₂Deg)
      rw [haM.2] at hle; omega
    subst hr
    have hq₁_eq : q₁ = q'₁ := mul_left_cancel₀ haM.1.ne_zero (add_right_cancel h1)
    have hq₂_eq : q₂ = q'₂ := mul_left_cancel₀ haM.1.ne_zero (add_right_cancel h2)
    subst hq₁_eq; subst hq₂_eq; rfl
  have hgood_card := coprime_pair_card_lb y hy
  have hle : (good ×ˢ (Mset3 (M - y) ×ˢ Mset3 (M - y))).card ≤ target.card :=
    Finset.card_le_card_of_injOn phi hphi_mem hphi_inj
  have hdom : (good ×ˢ (Mset3 (M - y) ×ˢ Mset3 (M - y))).card =
      good.card * 3 ^ (M - y) * 3 ^ (M - y) := by
    simp only [Finset.card_product, card_Mset3, mul_assoc]
  have hcard_eq : target.card =
      ∑ m ∈ Mset3 M, ∑ k ∈ Mset3 M,
        (@Finset.filter (Polynomial (ZMod 3)) (fun a => a ∣ (m * k + 1))
          (Classical.decPred _) (Mset3 y)).card := by
    simp only [target, Finset.card_filter, Finset.sum_product]
  rw [← hcard_eq]
  calc 3 ^ (2 * M) = 3 ^ (2 * y) * 3 ^ (M - y) * 3 ^ (M - y) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ (2 * good.card) * 3 ^ (M - y) * 3 ^ (M - y) := by gcongr
    _ = 2 * (good.card * 3 ^ (M - y) * 3 ^ (M - y)) := by ring
    _ ≤ 2 * target.card := by rw [← hdom]; omega

theorem Conjectures.Cuts.Refute0db7f05046f8b1df1562245a : ¬ (by
  classical
  exact (
  let monicOf : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let polyVec : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (monicOf K d) Finset.univ;
  let vecFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (polyVec K d) Finset.univ;
  let primeFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.filter (Polynomial K) (fun P => Irreducible P) (Classical.decPred _) (monicFinset K d);
  let isHayesChar : ∀ (K : Type) [Field K], Polynomial K → ℕ → (Polynomial K → ℂ) → Prop :=
    fun K _ D l chi => chi 1 = 1 ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → chi (A * B) = chi A * chi B) ∧
      (∀ A : Polynomial K, A.Monic → ¬IsCoprime A D → chi A = 0) ∧
      (∀ A : Polynomial K, A.Monic → IsCoprime A D → ‖chi A‖ = 1) ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → D ∣ (A - B) →
        (∀ i : ℕ, i ≤ l → A.reverse.coeff i = B.reverse.coeff i) → chi A = chi B);
  let fMu : ∀ (K : Type) [Field K] [DecidableEq K], Polynomial K → ℝ := fun _ _ _ F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let fLam : ∀ (K : Type) [Field K] [DecidableEq K], Polynomial K → ℝ := fun _ _ _ F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (c_bnd delta B₀ Dstar : ℝ) (C₂ : ℕ),
    3 ≤ ringChar K → 0 < c_bnd → c_bnd < (1 : ℝ) / 2 → 0 < delta → delta < (1 : ℝ) / 8 → 3 ≤ C₂ → 1 ≤ B₀ → 0 < Dstar →
    let q : ℕ := Fintype.card K;
    ∃ (K₀ : ℕ) (C_T : ℝ), 1 ≤ K₀ ∧ 0 < C_T ∧ ∃ n₀ : ℕ,
      ∀ (n M N Kseg y : ℕ) (lam₀ : K) (h : Polynomial K) (α β : Polynomial K → ℂ) (γ : Polynomial K → ℂ),
        n₀ ≤ n → c_bnd * (n : ℝ) ≤ (M : ℝ) → M ≤ N → M + N = n → K₀ ≤ Kseg → lam₀ ≠ 0 →
        ((lam₀ = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (lam₀ ≠ 1 ∧ h.natDegree ≤ n ∧ h.coeff n = 1 - lam₀)) →
        (∀ m : Polynomial K, ‖α m‖ ≤ (n : ℝ) ^ B₀) →
        (∀ k : Polynomial K, ‖β k‖ ≤ (n : ℝ) ^ B₀) →
        (∀ L : Polynomial K, ‖γ L‖ ≤ 1) →
        (∀ A : ℝ, 0 < A → ∃ C_A : ℝ, ∀ (D : Polynomial K) (j : ℕ) (chi : Polynomial K → ℂ),
          D.Monic → D.natDegree + j ≤ 3 * n → isHayesChar K D j chi →
          (‖∑ m ∈ monicFinset K M, α m * chi m‖ ≤ C_A * (q : ℝ) ^ M * (n : ℝ) ^ (-A) ∨
           ‖∑ k ∈ monicFinset K N, β k * chi k‖ ≤ C_A * (q : ℝ) ^ N * (n : ℝ) ^ (-A))) →
        ∀ (ASet : Finset (Polynomial K)),
          (∀ a ∈ ASet, a.Monic ∧ a.natDegree = y ∧ IsCoprime a h) →
          ((Nat.ceil ((n : ℝ) ^ delta) : ℕ) ≤ y ∧ (y : ℝ) ≤ (Kseg : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - delta)) →
          ‖∑ m ∈ monicFinset K M, ∑ k ∈ monicFinset K N,
            ∑ a ∈ (@Finset.filter (Polynomial K) (fun a => a ∣ (Polynomial.C lam₀ * (m * k) + h)) (Classical.decPred _) ASet),
              α m * β k * γ ((Polynomial.C lam₀ * (m * k) + h) / a)‖ ≤ C_T * (q : ℝ) ^ n * (n : ℝ) ^ (-Dstar))
)) := by
  classical
  intro h
  dsimp only at h
  have hrc : 3 ≤ ringChar (ZMod 3) := by rw [ZMod.ringChar_zmod_n]
  obtain ⟨K₀, C_T, hK₀, hCT, n₀, hmain⟩ := h (ZMod 3) ((1 : ℝ) / 4) ((1 : ℝ) / 16) 1 1 3
    hrc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * C_T)
  let M : ℕ := max (max n₀ 100) n₁
  let n : ℕ := 2 * M
  have hM100 : 100 ≤ M := le_trans (le_max_right n₀ 100) (le_max_left _ _)
  have hn0 : n₀ ≤ n := by
    have : n₀ ≤ M := le_trans (le_max_left n₀ 100) (le_max_left _ _)
    omega
  have hn1 : 2 * C_T < (n : ℝ) := by
    have hM1 : n₁ ≤ M := le_max_right _ _
    have : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n₁ ≤ n by omega)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let y : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 16))
  have hy_pos : 1 ≤ y := Nat.ceil_pos.mpr (by positivity)
  have hy_lt_M : y < M := by
    have hpow : (n : ℝ) ^ ((1 : ℝ) / 16) < (M : ℝ) - 1 := by
      have hMreal : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM100
      have h1 : (n : ℝ) ≤ ((M : ℝ) - 1) ^ 2 := by
        have : (n : ℝ) = 2 * (M : ℝ) := by push_cast [n]; ring
        rw [this]; nlinarith
      have h2 : (n : ℝ) ^ ((1 : ℝ) / 16) ≤ (((M : ℝ) - 1) ^ 2) ^ ((1 : ℝ) / 16) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : (((M : ℝ) - 1) ^ 2) ^ ((1 : ℝ) / 16) = ((M : ℝ) - 1) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast ((M : ℝ) - 1) 2, ← Real.rpow_mul (by linarith)]
        norm_num
      have h4 : ((M : ℝ) - 1) ^ ((1 : ℝ) / 8) < ((M : ℝ) - 1) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      rw [Real.rpow_one] at h4
      linarith
    have hceil : (y : ℝ) < (M : ℝ) := by
      have hle := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 16) by positivity)
      linarith
    exact_mod_cast hceil
  have hy_ub : (y : ℝ) ≤ (K₀ : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 16) := by
    have h1 : (y : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 16) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 16 ≤ n by omega)
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 16) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := by
      have h16_3 : (16 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hn16 3
      have h28 : (2 : ℝ) ^ (8 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) := by linarith [show (2 : ℝ) ^ (8 : ℕ) ≤ (16 : ℝ) ^ (3 : ℕ) by norm_num]
      have hr1 : ((2 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) ≤ ((n : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) h28 (by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)] at hr1
      norm_num at hr1
      exact hr1
    have hmul : 2 * (n : ℝ) ^ ((1 : ℝ) / 16) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 16) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [← Real.rpow_add hn_pos] at hmul
    have hK : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
    have hstep : (y : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 16) := by
      have hexp : ((3 : ℝ) / 8 + (1 : ℝ) / 16) = (1 : ℝ) / 2 - (1 : ℝ) / 16 := by norm_num
      rw [hexp] at hmul
      linarith
    calc (y : ℝ) ≤ 1 * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 16) := by linarith
      _ ≤ (K₀ : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 16) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
  have hspec := hmain n M M K₀ y (1 : ZMod 3) (1 : Polynomial (ZMod 3))
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
    hn0 (by push_cast [n]; linarith) le_rfl (by omega) le_rfl (by decide)
    (Or.inl ⟨rfl, one_ne_zero, by rw [Polynomial.natDegree_one]; omega⟩)
    (fun _ => by simp; exact_mod_cast (show 1 ≤ n by omega))
    (fun _ => by simp; exact_mod_cast (show 1 ≤ n by omega))
    (fun _ => by simp)
    (fun A hA => ⟨(n : ℝ) ^ A, fun D j chi _ _ hchi => Or.inl (by
      change ‖∑ m ∈ Mset3 M, (1 : ℂ) * chi m‖ ≤ _
      have hcard : (Mset3 M).card = 3 ^ M := card_Mset3 M
      have hbd : ‖∑ m ∈ Mset3 M, (1 : ℂ) * chi m‖ ≤ ((Mset3 M).card : ℝ) := by
        calc ‖∑ m ∈ Mset3 M, (1 : ℂ) * chi m‖
            ≤ ∑ m ∈ Mset3 M, ‖(1 : ℂ) * chi m‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Mset3 M, (1 : ℝ) := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [one_mul]
              have hmM := (mem_Mset3_spec hm).1
              by_cases hcop : IsCoprime m D
              · exact (hchi.2.2.2.1 m hmM hcop).le
              · rw [hchi.2.2.1 m hmM hcop, norm_zero]; norm_num
          _ = ((Mset3 M).card : ℝ) := by simp
      have hcancel : (n : ℝ) ^ A * (n : ℝ) ^ (-A) = 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      have hEq : (n : ℝ) ^ A * ((Fintype.card (ZMod 3) : ℝ) ^ M) * (n : ℝ) ^ (-A) = (3 : ℝ) ^ M := by
        rw [ZMod.card]; push_cast
        calc (n : ℝ) ^ A * (3 : ℝ) ^ M * (n : ℝ) ^ (-A)
            = ((n : ℝ) ^ A * (n : ℝ) ^ (-A)) * (3 : ℝ) ^ M := by ring
          _ = (3 : ℝ) ^ M := by rw [hcancel, one_mul]
      rw [hEq]
      exact hbd.trans (by rw [hcard]; push_cast; exact le_rfl))⟩)
    (Mset3 y)
    (fun a ha => ⟨(mem_Mset3_spec ha).1, (mem_Mset3_spec ha).2, isCoprime_one_right⟩)
    ⟨le_rfl, hy_ub⟩
  change ‖∑ m ∈ Mset3 M, ∑ k ∈ Mset3 M,
    ∑ a ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun a => a ∣ (Polynomial.C (1 : ZMod 3) * (m * k) + 1))
      (Classical.decPred _) (Mset3 y)),
      (1 : ℂ) * 1 * 1‖ ≤ C_T * (Fintype.card (ZMod 3) : ℝ) ^ n * (n : ℝ) ^ (-(1 : ℝ)) at hspec
  have hsum_eq :
      ‖∑ m ∈ Mset3 M, ∑ k ∈ Mset3 M,
        ∑ a ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun a => a ∣ (Polynomial.C (1 : ZMod 3) * (m * k) + 1))
          (Classical.decPred _) (Mset3 y)),
          (1 : ℂ) * 1 * 1‖ =
      ((∑ m ∈ Mset3 M, ∑ k ∈ Mset3 M,
        (@Finset.filter (Polynomial (ZMod 3)) (fun a => a ∣ (m * k + 1))
          (Classical.decPred _) (Mset3 y)).card : ℕ) : ℝ) := by
    simp only [map_one, one_mul, mul_one, Finset.sum_const, nsmul_eq_mul,
      ← Nat.cast_sum, Complex.norm_natCast]
  rw [hsum_eq, ZMod.card, Nat.cast_ofNat] at hspec
  have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hlower_nat := triple_count_lb M y hy_pos hy_lt_M
  have hlower : (3 : ℝ) ^ n ≤ 2 * ((∑ m ∈ Mset3 M, ∑ k ∈ Mset3 M,
      (@Finset.filter (Polynomial (ZMod 3)) (fun a => a ∣ (m * k + 1))
        (Classical.decPred _) (Mset3 y)).card : ℕ) : ℝ) := by
    exact_mod_cast hlower_nat
  have hinv : (n : ℝ) ^ (-(1 : ℝ)) = ((n : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_one]
  rw [hinv] at hspec
  have h1 : (3 : ℝ) ^ n ≤ 2 * (C_T * (3 : ℝ) ^ n * (n : ℝ)⁻¹) := by linarith
  have h2 : (3 : ℝ) ^ n * (n : ℝ) ≤ (2 * C_T) * (3 : ℝ) ^ n := by
    have := mul_le_mul_of_nonneg_right h1 hn_pos.le
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsimp : 2 * (C_T * (3 : ℝ) ^ n * (n : ℝ)⁻¹) * (n : ℝ) = (2 * C_T) * (3 : ℝ) ^ n := by
      field_simp
    linarith
  have h3 : (n : ℝ) ≤ 2 * C_T := le_of_mul_le_mul_left (by linarith) h3n_pos
  linarith
