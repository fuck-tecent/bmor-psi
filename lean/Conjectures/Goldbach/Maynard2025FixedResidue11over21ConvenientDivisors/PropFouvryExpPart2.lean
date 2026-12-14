import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropFouvryExpPart1
open scoped BigOperators Classical
open Real
namespace Conjectures.Goldbach.Maynard11over21
section PropFouvryExp
private lemma card_linear_pairs_sq_le {H₂ : ℕ} {A B : ℤ} (hB : B ≠ 0) :
    ((∑ w ∈ (Finset.Icc 1 H₂ ×ˢ Finset.Icc 1 H₂).image (fun hh : ℕ × ℕ => (hh.1 : ℤ) * A - (hh.2 : ℤ) * B),
      (((Finset.Icc 1 H₂ ×ˢ Finset.Icc 1 H₂).filter (fun hh : ℕ × ℕ => (hh.1 : ℤ) * A - (hh.2 : ℤ) * B = w)).card : ℝ) ^ 2)) ≤
      (H₂ : ℝ) ^ 2 + 2 * (H₂ : ℝ) ^ 3 * ((Nat.gcd A.natAbs B.natAbs : ℝ) / (B.natAbs : ℝ)) := by
  set S := Finset.Icc 1 H₂ ×ˢ Finset.Icc 1 H₂
  set f : ℕ × ℕ → ℤ := fun hh => (hh.1 : ℤ) * A - (hh.2 : ℤ) * B

  have hexp : (∑ w ∈ S.image f, ((S.filter (fun hh => f hh = w)).card : ℝ) ^ 2) =
      (((S ×ˢ S).filter (fun xy => f xy.1 = f xy.2)).card : ℝ) := by
    have hnat : (∑ w ∈ S.image f, (S.filter (fun hh => f hh = w)).card ^ 2) =
        ((S ×ˢ S).filter (fun xy => f xy.1 = f xy.2)).card := by
      have hdisj : (S ×ˢ S).filter (fun xy => f xy.1 = f xy.2) =
          (S.image f).biUnion (fun w => S.filter (fun x => f x = w) ×ˢ S.filter (fun y => f y = w)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨hx, hy⟩, heq⟩; exact ⟨f x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, heq.symm⟩⟩
        · rintro ⟨w, _, ⟨hx, hfx⟩, ⟨hy, hfy⟩⟩; exact ⟨⟨hx, hy⟩, hfx.trans hfy.symm⟩
      rw [hdisj, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun w _ => by rw [Finset.card_product, sq]
      · intro w₁ _ w₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        rw [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    exact_mod_cast hnat
  rw [hexp]
  set All := (S ×ˢ S).filter (fun xy => f xy.1 = f xy.2)
  set Diag := All.filter (fun xy => xy.1.1 = xy.2.1)
  set Off := All.filter (fun xy => xy.1.1 ≠ xy.2.1)
  have hpart : All.card = Diag.card + Off.card := by
    have hdisj_do : Disjoint Diag Off := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj_do]
    congr 1; ext xy; simp only [Diag, Off, Finset.mem_union, Finset.mem_filter]; tauto

  have hDiag : (Diag.card : ℝ) ≤ (H₂ : ℝ) ^ 2 := by
    have hinj : Diag.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun xy => xy.1) (fun xy hxy => (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxy).1).1).1) ?_
      intro xy hxy zw hzw h1
      have hxy_eq := (Finset.mem_filter.mp (Finset.mem_filter.mp hxy).1).2
      have hxy_d := (Finset.mem_filter.mp hxy).2
      have hzw_eq := (Finset.mem_filter.mp (Finset.mem_filter.mp hzw).1).2
      have hzw_d := (Finset.mem_filter.mp hzw).2
      have hxy2 : xy.1.2 = xy.2.2 := by
        dsimp only [f] at hxy_eq; rw [hxy_d] at hxy_eq
        have hsub : ((xy.1.2 : ℤ) - (xy.2.2 : ℤ)) * B = 0 := by linarith only [hxy_eq]
        have := (mul_eq_zero.mp hsub).resolve_right hB
        omega
      have hzw2 : zw.1.2 = zw.2.2 := by
        dsimp only [f] at hzw_eq; rw [hzw_d] at hzw_eq
        have hsub : ((zw.1.2 : ℤ) - (zw.2.2 : ℤ)) * B = 0 := by linarith only [hzw_eq]
        have := (mul_eq_zero.mp hsub).resolve_right hB
        omega
      dsimp only at h1
      exact Prod.ext h1 (Prod.ext (by rw [← hxy_d, ← hzw_d, h1]) (by rw [← hxy2, ← hzw2, h1]))
    have hScard : (S.card : ℝ) = (H₂ : ℝ) ^ 2 := by simp [S, Finset.card_product, sq]
    exact (Nat.cast_le.mpr hinj).trans_eq hScard

  set g := Nat.gcd A.natAbs B.natAbs
  set d := B.natAbs / g
  have hB_pos : 1 ≤ B.natAbs := Int.natAbs_pos.mpr hB
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right A.natAbs hB_pos
  have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hB_pos (Nat.gcd_dvd_right _ _)) hg_pos
  have hd_mul : g * d = B.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hOff : (Off.card : ℝ) ≤ 2 * (H₂ : ℝ) ^ 3 * ((g : ℝ) / (B.natAbs : ℝ)) := by
    set Target := (Finset.Icc 1 H₂ ×ˢ Finset.Icc 1 H₂).biUnion fun hh =>
      ((Finset.Icc 1 H₂).filter (fun h₂ => h₂ ≠ hh.1 ∧ (d : ℤ) ∣ ((h₂ : ℤ) - (hh.1 : ℤ)))).image
        (fun h₂ => (hh.1, hh.2, h₂))
    have hinj : Off.card ≤ Target.card := by
      refine Finset.card_le_card_of_injOn (fun xy => (xy.1.1, xy.1.2, xy.2.1)) ?_ ?_
      · intro xy hxy
        obtain ⟨hxy_All, hne⟩ := Finset.mem_filter.mp hxy
        obtain ⟨hxy_prod, hfeq⟩ := Finset.mem_filter.mp hxy_All
        obtain ⟨hx_S, hy_S⟩ := Finset.mem_product.mp hxy_prod
        have hdvd_d : (d : ℤ) ∣ ((xy.2.1 : ℤ) - (xy.1.1 : ℤ)) := by
          have h1 : ((xy.2.1 : ℤ) - (xy.1.1 : ℤ)) * A = ((xy.2.2 : ℤ) - (xy.1.2 : ℤ)) * B := by
            dsimp only [f] at hfeq; linarith only [hfeq]
          have hB_dvd : (B.natAbs : ℤ) ∣ (((xy.2.1 : ℤ) - (xy.1.1 : ℤ)) * A) := by
            have : B ∣ (((xy.2.1 : ℤ) - (xy.1.1 : ℤ)) * A) := ⟨(xy.2.2 : ℤ) - (xy.1.2 : ℤ), by linarith only [h1]⟩
            exact Int.natAbs_dvd.mpr this
          have hA_g : g ∣ A.natAbs := Nat.gcd_dvd_left _ _
          have hcop_dA : Nat.Coprime d (A.natAbs / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
          have h1n : (g * d) ∣ (((xy.2.1 : ℤ) - (xy.1.1 : ℤ)).natAbs * (g * (A.natAbs / g))) := by
            rw [hd_mul, Nat.mul_div_cancel' hA_g]
            simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hB_dvd
          have h2n : d ∣ (((xy.2.1 : ℤ) - (xy.1.1 : ℤ)).natAbs * (A.natAbs / g)) := by
            have : (g * d) ∣ (g * (((xy.2.1 : ℤ) - (xy.1.1 : ℤ)).natAbs * (A.natAbs / g))) := by
              simpa [mul_left_comm, mul_assoc] using h1n
            exact (Nat.mul_dvd_mul_iff_left hg_pos).mp this
          exact Int.natCast_dvd.mpr (hcop_dA.dvd_of_dvd_mul_right h2n)
        exact Finset.mem_biUnion.mpr ⟨xy.1, hx_S, Finset.mem_image.mpr
          ⟨xy.2.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hy_S).1, hne.symm, hdvd_d⟩, rfl⟩⟩
      · intro xy hxy zw hzw heq
        dsimp only at heq
        have h1 : xy.1.1 = zw.1.1 := congrArg (fun t : ℕ × ℕ × ℕ => t.1) heq
        have h2 : xy.1.2 = zw.1.2 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) heq
        have h3 : xy.2.1 = zw.2.1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) heq
        have hxy_f := (Finset.mem_filter.mp (Finset.mem_filter.mp hxy).1).2
        have hzw_f := (Finset.mem_filter.mp (Finset.mem_filter.mp hzw).1).2
        have h4 : xy.2.2 = zw.2.2 := by
          dsimp only [f] at hxy_f hzw_f
          rw [h1, h2, h3] at hxy_f
          have hsub : ((xy.2.2 : ℤ) - (zw.2.2 : ℤ)) * B = 0 := by linarith only [hxy_f, hzw_f]
          have := (mul_eq_zero.mp hsub).resolve_right hB
          omega
        exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
    have hTarget_le : (Target.card : ℝ) ≤ 2 * (H₂ : ℝ) ^ 3 * ((g : ℝ) / (B.natAbs : ℝ)) := by
      have h1 : Target.card ≤ ∑ hh ∈ S,
          ((Finset.Icc 1 H₂).filter (fun h₂ => h₂ ≠ hh.1 ∧ (d : ℤ) ∣ ((h₂ : ℤ) - (hh.1 : ℤ)))).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      have hper : ∀ hh ∈ S,
          (((Finset.Icc 1 H₂).filter (fun h₂ => h₂ ≠ hh.1 ∧ (d : ℤ) ∣ ((h₂ : ℤ) - (hh.1 : ℤ)))).card : ℝ) ≤
          2 * (H₂ : ℝ) / (d : ℝ) := by
        intro hh _
        set F := (Finset.Icc 1 H₂).filter (fun h₂ => h₂ ≠ hh.1 ∧ (d : ℤ) ∣ ((h₂ : ℤ) - (hh.1 : ℤ)))
        set Fhi := F.filter (fun h₂ => hh.1 < h₂)
        set Flo := F.filter (fun h₂ => h₂ < hh.1)
        have hF_sub : F ⊆ Fhi ∪ Flo := by
          intro h₂ hh₂
          have hne := (Finset.mem_filter.mp hh₂).2.1
          rw [Finset.mem_union]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr (Finset.mem_filter.mpr ⟨hh₂, hlt⟩)
          · exact Or.inl (Finset.mem_filter.mpr ⟨hh₂, hgt⟩)
        have hhi_le : Fhi.card ≤ H₂ / d := by
          have hsub : Fhi ⊆ (Finset.Icc 1 (H₂ / d)).image (fun m => hh.1 + d * m) := by
            intro h₂ hh₂
            obtain ⟨h₂_F, hgt⟩ := Finset.mem_filter.mp hh₂
            obtain ⟨h₂_icc, _, hdvd⟩ := Finset.mem_filter.mp h₂_F
            have hdn : d ∣ (h₂ - hh.1) := by
              have hcast : ((h₂ - hh.1 : ℕ) : ℤ) = (h₂ : ℤ) - (hh.1 : ℤ) := Int.ofNat_sub hgt.le
              exact Int.ofNat_dvd.mp (hcast ▸ hdvd)
            obtain ⟨m, hm⟩ := hdn
            refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by omega⟩
            · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
              · simp at hm; omega
              · exact hm_pos
            · have hdm : m * d ≤ H₂ := by rw [mul_comm]; have := (Finset.mem_Icc.mp h₂_icc).2; omega
              exact (Nat.le_div_iff_mul_le hd_pos).mpr hdm
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hlo_le : Flo.card ≤ H₂ / d := by
          have hsub : Flo ⊆ (Finset.Icc 1 (H₂ / d)).image (fun m => hh.1 - d * m) := by
            intro h₂ hh₂
            obtain ⟨h₂_F, hlt⟩ := Finset.mem_filter.mp hh₂
            obtain ⟨_, _, hdvd⟩ := Finset.mem_filter.mp h₂_F
            have hdvd' : (d : ℤ) ∣ ((hh.1 : ℤ) - (h₂ : ℤ)) := by
              obtain ⟨s, hs⟩ := hdvd; exact ⟨-s, by linarith⟩
            have hdn : d ∣ (hh.1 - h₂) := by
              have hcast : ((hh.1 - h₂ : ℕ) : ℤ) = (hh.1 : ℤ) - (h₂ : ℤ) := Int.ofNat_sub hlt.le
              exact Int.ofNat_dvd.mp (hcast ▸ hdvd')
            obtain ⟨m, hm⟩ := hdn
            have hh1_le : hh.1 ≤ H₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp ‹hh ∈ S›).1).2
            refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by omega⟩
            · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
              · simp at hm; omega
              · exact hm_pos
            · have hdm : m * d ≤ H₂ := by rw [mul_comm]; omega
              exact (Nat.le_div_iff_mul_le hd_pos).mpr hdm
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hc : F.card ≤ 2 * (H₂ / d) := by
          have := (Finset.card_le_card hF_sub).trans (Finset.card_union_le Fhi Flo)
          omega
        have hdiv : ((H₂ / d : ℕ) : ℝ) ≤ (H₂ : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
          exact_mod_cast Nat.div_mul_le_self H₂ d
        have hc_r : (F.card : ℝ) ≤ 2 * ((H₂ / d : ℕ) : ℝ) := by exact_mod_cast hc
        have heq_d : 2 * ((H₂ : ℝ) / (d : ℝ)) = 2 * (H₂ : ℝ) / (d : ℝ) := by ring
        linarith only [hc_r, hdiv, heq_d]
      have hsum : (Target.card : ℝ) ≤ (S.card : ℝ) * (2 * (H₂ : ℝ) / (d : ℝ)) := by
        have h1r : (Target.card : ℝ) ≤ ∑ hh ∈ S,
            (((Finset.Icc 1 H₂).filter (fun h₂ => h₂ ≠ hh.1 ∧ (d : ℤ) ∣ ((h₂ : ℤ) - (hh.1 : ℤ)))).card : ℝ) := by
          exact_mod_cast h1
        exact h1r.trans ((Finset.sum_le_sum hper).trans_eq (by simp [Finset.sum_const]))
      refine hsum.trans_eq ?_
      have hScard : (S.card : ℝ) = (H₂ : ℝ) ^ 2 := by simp [S, Finset.card_product, sq]
      have hgd : (g : ℝ) * (d : ℝ) = (B.natAbs : ℝ) := by exact_mod_cast hd_mul
      rw [hScard, ← hgd]
      field_simp [(by positivity : (g : ℝ) ≠ 0), (by positivity : (d : ℝ) ≠ 0)]
    exact (Nat.cast_le.mpr hinj).trans hTarget_le
  have hpart_r : (All.card : ℝ) = (Diag.card : ℝ) + (Off.card : ℝ) := by exact_mod_cast hpart
  linarith only [hpart_r, hDiag, hOff]

private lemma fouvry_sum_g1_g2_gk_le {Q N : ℝ} {Qset : Finset ℕ} {Pset : Finset (ℕ × ℕ)}
    (hQ : (1 : ℝ) / 2 ≤ Q) (hN : 16 ≤ N) (hQ2N : Q < 2 * N)
    (hQset : ∀ q ∈ Qset, 1 ≤ q ∧ Q / 2 < (q : ℝ) ∧ q ≤ ⌊3 * Q⌋₊ + 1)
    (hP_sub : ∀ p ∈ Pset, p.1 ∈ dyadicIoc N ∧ p.2 ∈ dyadicIoc N) :
    let P_q : ℕ → Finset (ℕ × ℕ) := fun q => Pset.filter (fun p =>
      (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧ p.1 ≠ p.2)
    (∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q,
      (Nat.gcd p.1 p'.1 : ℝ) * (Nat.gcd p.2 p'.2 : ℝ) * (Nat.gcd (h5PropFouvryExp_kQuot q p).natAbs (h5PropFouvryExp_kQuot q p').natAbs : ℝ)) ≤
      10240 * (N ^ 5 / Q) * (1 + Real.log (8 * N)) := by
  intro P_q
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hN_pos : 0 < N := by linarith only [hN]
  set K : ℕ := ⌊4 * N / Q⌋₊
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ 4 * N / Q := by rw [one_le_div hQ_pos]; linarith only [hQ2N, hN_pos]
    exact Nat.le_floor this
  have hK_le : (K : ℝ) ≤ 4 * N / Q := Nat.floor_le (by positivity)
  have hK_8N : (K : ℝ) ≤ 8 * N := by
    have : 4 * N / Q ≤ 8 * N := by rw [div_le_iff₀ hQ_pos]; nlinarith only [hQ, hN_pos]
    exact hK_le.trans this
  set Kset : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0

  have hper_q : ∀ q ∈ Qset,
      (∑ p ∈ P_q q, ∑ p' ∈ P_q q,
        (Nat.gcd p.1 p'.1 : ℝ) * (Nat.gcd p.2 p'.2 : ℝ) * (Nat.gcd (h5PropFouvryExp_kQuot q p).natAbs (h5PropFouvryExp_kQuot q p').natAbs : ℝ)) ≤
      2048 * (N ^ 5 / Q ^ 2) * (1 + Real.log (8 * N)) := by
    intro q hq
    obtain ⟨hq1, hq_lo, _⟩ := hQset q hq
    have hk_in : ∀ p ∈ P_q q, h5PropFouvryExp_kQuot q p ∈ Kset := by
      intro p hp
      obtain ⟨hp_P, hqdvd, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := hP_sub p hp_P
      have hqdvd2 : (q : ℤ) ∣ ((p.2 : ℤ) - (p.1 : ℤ)) := by obtain ⟨s, hs⟩ := hqdvd; exact ⟨-s, by linarith⟩
      have hkeq : (p.2 : ℤ) - (p.1 : ℤ) = (q : ℤ) * h5PropFouvryExp_kQuot q p := (Int.mul_ediv_cancel' hqdvd2).symm
      have hkne : h5PropFouvryExp_kQuot q p ≠ 0 := by intro h0; rw [h0, mul_zero] at hkeq; omega
      have hp1_le : (p.1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp h1).2).trans (Nat.floor_le (by positivity))
      have hp2_le : (p.2 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp h2).2).trans (Nat.floor_le (by positivity))
      have habs : (q : ℝ) * ((h5PropFouvryExp_kQuot q p).natAbs : ℝ) ≤ 2 * N := by
        have h1r : ((q : ℝ) * ((h5PropFouvryExp_kQuot q p).natAbs : ℝ)) = (((p.2 : ℤ) - (p.1 : ℤ)).natAbs : ℝ) := by
          have := congrArg Int.natAbs hkeq; rw [Int.natAbs_mul, Int.natAbs_natCast] at this
          exact_mod_cast this.symm
        rw [h1r, h5PropFouvryExp_natAbs_sub_nat_cast_eq, abs_le]
        constructor <;> linarith only [hp1_le, hp2_le, hN_pos]
      have hk_le_K : (h5PropFouvryExp_kQuot q p).natAbs ≤ K := by
        apply Nat.le_floor
        rw [le_div_iff₀ hQ_pos]
        have : (Q / 2) * ((h5PropFouvryExp_kQuot q p).natAbs : ℝ) ≤ (q : ℝ) * ((h5PropFouvryExp_kQuot q p).natAbs : ℝ) :=
          mul_le_mul_of_nonneg_right hq_lo.le (Nat.cast_nonneg _)
        linarith only [this, habs]
      exact Finset.mem_erase.mpr ⟨hkne, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

    have hgroup : (∑ p ∈ P_q q, ∑ p' ∈ P_q q,
          (Nat.gcd p.1 p'.1 : ℝ) * (Nat.gcd p.2 p'.2 : ℝ) * (Nat.gcd (h5PropFouvryExp_kQuot q p).natAbs (h5PropFouvryExp_kQuot q p').natAbs : ℝ)) =
        ∑ k ∈ Kset, ∑ k' ∈ Kset, (Nat.gcd k.natAbs k'.natAbs : ℝ) *
          (∑ p ∈ (P_q q).filter (fun p => h5PropFouvryExp_kQuot q p = k),
            ∑ p' ∈ (P_q q).filter (fun p' => h5PropFouvryExp_kQuot q p' = k'),
              (Nat.gcd p.1 p'.1 : ℝ) * (Nat.gcd p.2 p'.2 : ℝ)) := by
      have h1 : ∀ p ∈ P_q q, ∀ p' ∈ P_q q,
          (Nat.gcd p.1 p'.1 : ℝ) * (Nat.gcd p.2 p'.2 : ℝ) * (Nat.gcd (h5PropFouvryExp_kQuot q p).natAbs (h5PropFouvryExp_kQuot q p').natAbs : ℝ) =
          ∑ k ∈ Kset, ∑ k' ∈ Kset,
            if h5PropFouvryExp_kQuot q p = k ∧ h5PropFouvryExp_kQuot q p' = k' then
              (Nat.gcd k.natAbs k'.natAbs : ℝ) * ((Nat.gcd p.1 p'.1 : ℝ) * (Nat.gcd p.2 p'.2 : ℝ))
            else 0 := by
        intro p hp p' hp'
        rw [Finset.sum_eq_single (h5PropFouvryExp_kQuot q p) (fun k _ hne => Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hne])
            (fun h => absurd (hk_in p hp) h),
          Finset.sum_eq_single (h5PropFouvryExp_kQuot q p') (fun k' _ hne => by simp [Ne.symm hne])
            (fun h => absurd (hk_in p' hp') h)]
        simp only [and_self, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' => h1 p hp p' hp']
      trans (∑ p ∈ P_q q, ∑ k ∈ Kset, ∑ k' ∈ Kset, ∑ p' ∈ P_q q,
          if h5PropFouvryExp_kQuot q p = k ∧ h5PropFouvryExp_kQuot q p' = k' then
            (Nat.gcd k.natAbs k'.natAbs : ℝ) * ((Nat.gcd p.1 p'.1 : ℝ) * (Nat.gcd p.2 p'.2 : ℝ))
          else 0)
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hkp : h5PropFouvryExp_kQuot q p = k
        · simp only [hkp, true_and, ↓reduceIte]
          refine Finset.sum_congr rfl fun p' _ => by split_ifs <;> ring
        · simp [hkp]
    rw [hgroup]

    have hinner_cs : ∀ k ∈ Kset, ∀ k' ∈ Kset,
        (∑ p ∈ (P_q q).filter (fun p => h5PropFouvryExp_kQuot q p = k),
          ∑ p' ∈ (P_q q).filter (fun p' => h5PropFouvryExp_kQuot q p' = k'),
            (Nat.gcd p.1 p'.1 : ℝ) * (Nat.gcd p.2 p'.2 : ℝ)) ≤ 32 * N ^ 3 := by
      intro k _ k' _
      set A := (P_q q).filter (fun p => h5PropFouvryExp_kQuot q p = k)
      set B := (P_q q).filter (fun p' => h5PropFouvryExp_kQuot q p' = k')
      have hcs := h5PropFouvryExp_sum_mul_le_sqrt_mul_sqrt_f (A ×ˢ B)
        (fun pp => (Nat.gcd pp.1.1 pp.2.1 : ℝ)) (fun pp => (Nat.gcd pp.1.2 pp.2.2 : ℝ))
      rw [Finset.sum_product] at hcs
      have h1_le : (∑ pp ∈ A ×ˢ B, (Nat.gcd pp.1.1 pp.2.1 : ℝ) ^ 2) ≤ 32 * N ^ 3 := by
        have hinj : Set.InjOn (fun pp : (ℕ × ℕ) × (ℕ × ℕ) => (pp.1.1, pp.2.1))
            (↑(A ×ˢ B) : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
          intro x hx y hy hxy
          have hx' := Finset.mem_coe.mp hx
          have hy' := Finset.mem_coe.mp hy
          have hx1 := Finset.mem_filter.mp (Finset.mem_product.mp hx').1
          have hx2 := Finset.mem_filter.mp (Finset.mem_product.mp hx').2
          have hy1 := Finset.mem_filter.mp (Finset.mem_product.mp hy').1
          have hy2 := Finset.mem_filter.mp (Finset.mem_product.mp hy').2
          dsimp only at hxy
          obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
          have hdet : ∀ p p' : ℕ × ℕ, p ∈ P_q q → p' ∈ P_q q → h5PropFouvryExp_kQuot q p = h5PropFouvryExp_kQuot q p' → p.1 = p'.1 → p.2 = p'.2 := by
            intro p p' hp hp' hk h11
            have hd1 : (q : ℤ) ∣ ((p.2 : ℤ) - (p.1 : ℤ)) := by
              obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hp).2.1; exact ⟨-s, by linarith⟩
            have hd2 : (q : ℤ) ∣ ((p'.2 : ℤ) - (p'.1 : ℤ)) := by
              obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hp').2.1; exact ⟨-s, by linarith⟩
            have e1 := (Int.mul_ediv_cancel' hd1).symm
            have e2 := (Int.mul_ediv_cancel' hd2).symm
            dsimp only [h5PropFouvryExp_kQuot] at hk; rw [hk] at e1; omega
          exact Prod.ext
            (Prod.ext h1 (hdet x.1 y.1 hx1.1 hy1.1 (hx1.2.trans hy1.2.symm) h1))
            (Prod.ext h2 (hdet x.2 y.2 hx2.1 hy2.1 (hx2.2.trans hy2.2.symm) h2))
        have hsub : (A ×ˢ B).image (fun pp => (pp.1.1, pp.2.1)) ⊆ dyadicIoc N ×ˢ dyadicIoc N := by
          intro m hm
          obtain ⟨pp, hpp, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_product.mpr
            ⟨(hP_sub pp.1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpp).1).1).1).1,
             (hP_sub pp.2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpp).2).1).1).1⟩
        calc (∑ pp ∈ A ×ˢ B, (Nat.gcd pp.1.1 pp.2.1 : ℝ) ^ 2)
            = ∑ m ∈ (A ×ˢ B).image (fun pp => (pp.1.1, pp.2.1)), (Nat.gcd m.1 m.2 : ℝ) ^ 2 :=
              (Finset.sum_image (f := fun m : ℕ × ℕ => (Nat.gcd m.1 m.2 : ℝ) ^ 2) hinj).symm
          _ ≤ ∑ m ∈ dyadicIoc N ×ˢ dyadicIoc N, (Nat.gcd m.1 m.2 : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          _ = ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, (Nat.gcd n₁ n₂ : ℝ) ^ 2 := Finset.sum_product _ _ _
          _ ≤ 32 * N ^ 3 := h5PropFouvryExp_sum_gcd_sq_pairs_dyadic_le_f (by linarith only [hN])
      have h2_le : (∑ pp ∈ A ×ˢ B, (Nat.gcd pp.1.2 pp.2.2 : ℝ) ^ 2) ≤ 32 * N ^ 3 := by
        have hinj : Set.InjOn (fun pp : (ℕ × ℕ) × (ℕ × ℕ) => (pp.1.2, pp.2.2))
            (↑(A ×ˢ B) : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
          intro x hx y hy hxy
          have hx' := Finset.mem_coe.mp hx
          have hy' := Finset.mem_coe.mp hy
          have hx1 := Finset.mem_filter.mp (Finset.mem_product.mp hx').1
          have hx2 := Finset.mem_filter.mp (Finset.mem_product.mp hx').2
          have hy1 := Finset.mem_filter.mp (Finset.mem_product.mp hy').1
          have hy2 := Finset.mem_filter.mp (Finset.mem_product.mp hy').2
          dsimp only at hxy
          obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
          have hdet : ∀ p p' : ℕ × ℕ, p ∈ P_q q → p' ∈ P_q q → h5PropFouvryExp_kQuot q p = h5PropFouvryExp_kQuot q p' → p.2 = p'.2 → p.1 = p'.1 := by
            intro p p' hp hp' hk h22
            have hd1 : (q : ℤ) ∣ ((p.2 : ℤ) - (p.1 : ℤ)) := by
              obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hp).2.1; exact ⟨-s, by linarith⟩
            have hd2 : (q : ℤ) ∣ ((p'.2 : ℤ) - (p'.1 : ℤ)) := by
              obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hp').2.1; exact ⟨-s, by linarith⟩
            have e1 := (Int.mul_ediv_cancel' hd1).symm
            have e2 := (Int.mul_ediv_cancel' hd2).symm
            dsimp only [h5PropFouvryExp_kQuot] at hk; rw [hk] at e1; omega
          exact Prod.ext
            (Prod.ext (hdet x.1 y.1 hx1.1 hy1.1 (hx1.2.trans hy1.2.symm) h1) h1)
            (Prod.ext (hdet x.2 y.2 hx2.1 hy2.1 (hx2.2.trans hy2.2.symm) h2) h2)
        have hsub : (A ×ˢ B).image (fun pp => (pp.1.2, pp.2.2)) ⊆ dyadicIoc N ×ˢ dyadicIoc N := by
          intro m hm
          obtain ⟨pp, hpp, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_product.mpr
            ⟨(hP_sub pp.1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpp).1).1).1).2,
             (hP_sub pp.2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpp).2).1).1).2⟩
        calc (∑ pp ∈ A ×ˢ B, (Nat.gcd pp.1.2 pp.2.2 : ℝ) ^ 2)
            = ∑ m ∈ (A ×ˢ B).image (fun pp => (pp.1.2, pp.2.2)), (Nat.gcd m.1 m.2 : ℝ) ^ 2 :=
              (Finset.sum_image (f := fun m : ℕ × ℕ => (Nat.gcd m.1 m.2 : ℝ) ^ 2) hinj).symm
          _ ≤ ∑ m ∈ dyadicIoc N ×ˢ dyadicIoc N, (Nat.gcd m.1 m.2 : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          _ = ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, (Nat.gcd n₁ n₂ : ℝ) ^ 2 := Finset.sum_product _ _ _
          _ ≤ 32 * N ^ 3 := h5PropFouvryExp_sum_gcd_sq_pairs_dyadic_le_f (by linarith only [hN])
      refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt h1_le) (Real.sqrt_le_sqrt h2_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
      exact Real.mul_self_sqrt (by positivity)

    have hsum_k : (∑ k ∈ Kset, ∑ k' ∈ Kset, (Nat.gcd k.natAbs k'.natAbs : ℝ)) ≤
        64 * (N / Q) ^ 2 * (1 + Real.log (8 * N)) := by
      have hKset_eq : ∀ f : ℕ → ℝ, (∑ k ∈ Kset, f k.natAbs) = 2 * ∑ a ∈ Finset.Icc 1 K, f a := by
        intro f
        have hdisj : Disjoint ((Finset.Icc 1 K).image (fun a : ℕ => (a : ℤ)))
            ((Finset.Icc 1 K).image (fun a : ℕ => -(a : ℤ))) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
          have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
        have hunion : Kset = (Finset.Icc 1 K).image (fun a : ℕ => (a : ℤ)) ∪
            (Finset.Icc 1 K).image (fun a : ℕ => -(a : ℤ)) := by
          ext z
          simp only [Kset, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hne, hlo, hhi⟩
            by_cases hz : 0 < z
            · left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
            · right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨a, ⟨ha1, ha2⟩, rfl⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
        rw [hunion, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
          Finset.sum_image (fun a _ b _ h => by omega)]
        simp only [Int.natAbs_natCast, Int.natAbs_neg]; ring
      rw [hKset_eq (fun a => ∑ k' ∈ Kset, (Nat.gcd a k'.natAbs : ℝ))]
      have hinner_k : ∀ a : ℕ, (∑ k' ∈ Kset, (Nat.gcd a k'.natAbs : ℝ)) =
          2 * ∑ b ∈ Finset.Icc 1 K, (Nat.gcd a b : ℝ) := fun a => hKset_eq (fun b => (Nat.gcd a b : ℝ))
      simp_rw [hinner_k, ← Finset.mul_sum]
      have h1 := h5PropFouvryExp_sum_gcd_pairs_Icc_le K hK1
      have hK2 : (K : ℝ) ^ 2 ≤ 16 * (N / Q) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
        linarith only [this, show (4 * N / Q) ^ 2 = 16 * (N / Q) ^ 2 by ring]
      have hlog : 1 + Real.log (K : ℝ) ≤ 1 + Real.log (8 * N) := by
        linarith only [Real.log_le_log (by positivity : (0 : ℝ) < (K : ℝ)) hK_8N]
      have hprod := mul_le_mul hK2 hlog (by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK1)]) (by positivity)
      have htot := h1.trans hprod
      have h4 := mul_le_mul_of_nonneg_left htot (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [h4]
    calc (∑ k ∈ Kset, ∑ k' ∈ Kset, (Nat.gcd k.natAbs k'.natAbs : ℝ) *
            (∑ p ∈ (P_q q).filter (fun p => h5PropFouvryExp_kQuot q p = k),
              ∑ p' ∈ (P_q q).filter (fun p' => h5PropFouvryExp_kQuot q p' = k'),
                (Nat.gcd p.1 p'.1 : ℝ) * (Nat.gcd p.2 p'.2 : ℝ)))
        ≤ ∑ k ∈ Kset, ∑ k' ∈ Kset, (Nat.gcd k.natAbs k'.natAbs : ℝ) * (32 * N ^ 3) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun k' hk' =>
            mul_le_mul_of_nonneg_left (hinner_cs k hk k' hk') (Nat.cast_nonneg _)
      _ = (∑ k ∈ Kset, ∑ k' ∈ Kset, (Nat.gcd k.natAbs k'.natAbs : ℝ)) * (32 * N ^ 3) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ (64 * (N / Q) ^ 2 * (1 + Real.log (8 * N))) * (32 * N ^ 3) :=
          mul_le_mul_of_nonneg_right hsum_k (by positivity)
      _ = 2048 * (N ^ 5 / Q ^ 2) * (1 + Real.log (8 * N)) := by field_simp [hQ_pos.ne']; ring
  have hQcard : (Qset.card : ℝ) ≤ 5 * Q := by
    have hsub : Qset ⊆ Finset.Icc 1 (⌊3 * Q⌋₊ + 1) := fun q hq =>
      Finset.mem_Icc.mpr ⟨(hQset q hq).1, (hQset q hq).2.2⟩
    have hc : (Qset.card : ℝ) ≤ (⌊3 * Q⌋₊ : ℝ) + 1 := by
      have := (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card ≤ ⌊3 * Q⌋₊ + 1)
      exact_mod_cast this
    linarith only [hc, Nat.floor_le (show 0 ≤ 3 * Q by positivity), hQ]
  calc (∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q,
        (Nat.gcd p.1 p'.1 : ℝ) * (Nat.gcd p.2 p'.2 : ℝ) * (Nat.gcd (h5PropFouvryExp_kQuot q p).natAbs (h5PropFouvryExp_kQuot q p').natAbs : ℝ))
      ≤ ∑ _q ∈ Qset, 2048 * (N ^ 5 / Q ^ 2) * (1 + Real.log (8 * N)) := Finset.sum_le_sum hper_q
    _ = (Qset.card : ℝ) * (2048 * (N ^ 5 / Q ^ 2) * (1 + Real.log (8 * N))) := by simp
    _ ≤ (5 * Q) * (2048 * (N ^ 5 / Q ^ 2) * (1 + Real.log (8 * N))) :=
        mul_le_mul_of_nonneg_right hQcard (by
          have : 0 ≤ Real.log (8 * N) := Real.log_nonneg (by linarith only [hN])
          positivity)
    _ = 10240 * (N ^ 5 / Q) * (1 + Real.log (8 * N)) := by field_simp [hQ_pos.ne']; ring

lemma h5PropFouvryExp_fouvry_offdiag_energy_le {a σ : ℤ} {Q N Δ T_div : ℝ} {H₂ : ℕ}
    {Qset : Finset ℕ} {Pset : Finset (ℕ × ℕ)} {c_coeff : ℕ × ℕ → ℕ → ℂ}
    (ha : a ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hQ : (1 : ℝ) / 2 ≤ Q) (hN : 16 ≤ N) (hQ2N : Q < 2 * N)
    (hΔ : 1 ≤ Δ) (hH₂ : 1 ≤ H₂) (hT1 : 1 ≤ T_div)
    (hQset : ∀ q ∈ Qset, 1 ≤ q ∧ Q / 2 < (q : ℝ) ∧ q ≤ ⌊3 * Q⌋₊ + 1)
    (hP_sub : ∀ p ∈ Pset, p.1 ∈ dyadicIoc N ∧ p.2 ∈ dyadicIoc N ∧ Nat.Coprime p.1 p.2)
    (hP_cross : ∀ p ∈ Pset, ∀ p' ∈ Pset, Nat.Coprime p.1 p'.2 ∧ Nat.Coprime p'.1 p.2)
    (hc_bd : ∀ p h, ‖c_coeff p h‖ ≤ 1)
    (hτ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 4 * N ^ 2 → (m.divisors.card : ℝ) ≤ T_div)
    {Ubox Vbox : Finset ℕ} {Wbox : Finset ℤ}
    (_hW_nz : ∀ w ∈ Wbox, w ≠ 0) :
    let P_q : ℕ → Finset (ℕ × ℕ) := fun q => Pset.filter (fun p =>
      Nat.Coprime p.1 q ∧ Nat.Coprime p.2 q ∧ (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧ Δ ≤ |(p.1 : ℝ) - (p.2 : ℝ)|)
    let B : ℕ → ℕ → ℤ → ℂ := fun u v w =>
      ∑ q ∈ Qset, ∑ p ∈ P_q q, ∑ p' ∈ P_q q,
        if p.2 * p'.2 = u ∧ Nat.lcm p.1 p'.1 = v then
          ∑ h ∈ Finset.Icc 1 H₂, ∑ h' ∈ Finset.Icc 1 H₂,
            if h5PropFouvryExp_lFreq a σ q p p' h h' = w then c_coeff p h * starRingEnd ℂ (c_coeff p' h') else 0
        else 0
    (∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ w ∈ Wbox, ‖B u v w‖ ^ 2) ≤
      102400 * T_div ^ 4 * (1 + Real.log (8 * N)) *
        ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * (1 + (H₂ : ℝ) * Q / (N * Δ)) := by
  intro P_q B
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hN_pos : 0 < N := by linarith only [hN]
  have hΔ_pos : 0 < Δ := by linarith only [hΔ]
  have hlog_ge1 : 1 ≤ 1 + Real.log (8 * N) := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 8 * N by linarith only [hN])]

  set Tuples := Qset.sigma fun q => (P_q q) ×ˢ (P_q q)
  set N_hh : (Σ _q : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) → ℤ → ℕ := fun t w =>
    ((Finset.Icc 1 H₂ ×ˢ Finset.Icc 1 H₂).filter (fun hh => h5PropFouvryExp_lFreq a σ t.1 t.2.1 t.2.2 hh.1 hh.2 = w)).card
  have hS_card : ∀ u v : ℕ,
      ((Tuples.filter (fun t => t.2.1.2 * t.2.2.2 = u ∧ Nat.lcm t.2.1.1 t.2.2.1 = v)).card : ℝ) ≤ T_div ^ 4 := by
    intro u v
    set Suv := Tuples.filter (fun t => t.2.1.2 * t.2.2.2 = u ∧ Nat.lcm t.2.1.1 t.2.2.1 = v)
    by_cases hne : Suv.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have ht0_m := Finset.mem_filter.mp ht₀
      have hq0 := (Finset.mem_sigma.mp ht0_m.1).1
      have hp0 := (Finset.mem_product.mp (Finset.mem_sigma.mp ht0_m.1).2).1
      have hp0' := (Finset.mem_product.mp (Finset.mem_sigma.mp ht0_m.1).2).2
      obtain ⟨h1_0, h2_0, _⟩ := hP_sub t₀.2.1 (Finset.mem_filter.mp hp0).1
      obtain ⟨h1_0', h2_0', _⟩ := hP_sub t₀.2.2 (Finset.mem_filter.mp hp0').1
      have hu_pos : 1 ≤ u := by
        rw [← ht0_m.2.1]; exact Nat.mul_pos (by have := (Finset.mem_Ioc.mp h2_0).1; omega)
          (by have := (Finset.mem_Ioc.mp h2_0').1; omega)
      have hv_pos : 1 ≤ v := by
        rw [← ht0_m.2.2]
        exact Nat.lcm_pos (by have := (Finset.mem_Ioc.mp h1_0).1; omega)
          (by have := (Finset.mem_Ioc.mp h1_0').1; omega)
      have hle2N : ∀ n ∈ dyadicIoc N, (n : ℝ) ≤ 2 * N := fun n hn =>
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
      have hu_le : (u : ℝ) ≤ 4 * N ^ 2 := by
        rw [← ht0_m.2.1, Nat.cast_mul]
        have := mul_le_mul (hle2N _ h2_0) (hle2N _ h2_0') (Nat.cast_nonneg _) (by positivity)
        linarith only [this, show 2 * N * (2 * N) = 4 * N ^ 2 by ring]
      have hv_le : (v : ℝ) ≤ 4 * N ^ 2 := by
        have h1 : v ≤ t₀.2.1.1 * t₀.2.2.1 := by
          rw [← ht0_m.2.2]
          exact Nat.le_of_dvd (Nat.mul_pos (by have := (Finset.mem_Ioc.mp h1_0).1; omega)
            (by have := (Finset.mem_Ioc.mp h1_0').1; omega)) (Nat.lcm_dvd_mul _ _)
        have h2 := mul_le_mul (hle2N _ h1_0) (hle2N _ h1_0') (Nat.cast_nonneg _) (by positivity)
        exact (Nat.cast_le.mpr h1).trans (by push_cast; linarith only [h2, show 2 * N * (2 * N) = 4 * N ^ 2 by ring])

      set Base := u.divisors ×ˢ (v.divisors ×ˢ v.divisors)
      set Target := Base.biUnion fun b =>
        (((b.2.1 : ℤ) - (b.1 : ℤ)).natAbs).divisors.image fun q => (b.1, b.2.1, b.2.2, q)
      have hinj : Suv.card ≤ Target.card := by
        refine Finset.card_le_card_of_injOn (fun t => (t.2.1.2, t.2.1.1, t.2.2.1, t.1)) ?_ ?_
        · intro t ht
          obtain ⟨ht_T, hu_t, hv_t⟩ := Finset.mem_filter.mp ht
          have hp_t := (Finset.mem_product.mp (Finset.mem_sigma.mp ht_T).2).1
          obtain ⟨_, _, _, hqdvd, hdist⟩ := Finset.mem_filter.mp hp_t
          have hne_d : ((t.2.1.1 : ℤ) - (t.2.1.2 : ℤ)) ≠ 0 := by
            intro h0; have h0r : (t.2.1.1 : ℝ) - (t.2.1.2 : ℝ) = 0 := by exact_mod_cast h0
            rw [h0r, abs_zero] at hdist; linarith only [hdist, hΔ]
          refine Finset.mem_biUnion.mpr ⟨(t.2.1.2, t.2.1.1, t.2.2.1), Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨⟨t.2.2.2, hu_t.symm⟩, by omega⟩,
             Finset.mem_product.mpr
              ⟨Nat.mem_divisors.mpr ⟨hv_t ▸ Nat.dvd_lcm_left _ _, by omega⟩,
               Nat.mem_divisors.mpr ⟨hv_t ▸ Nat.dvd_lcm_right _ _, by omega⟩⟩⟩,
            Finset.mem_image.mpr ⟨t.1, Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hqdvd, (Int.natAbs_pos.mpr hne_d).ne'⟩, rfl⟩⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          have hq : t₁.1 = t₂.1 := congrArg (fun z => z.2.2.2) heq
          have hn2 : t₁.2.1.2 = t₂.2.1.2 := congrArg Prod.fst heq
          have hn1 : t₁.2.1.1 = t₂.2.1.1 := congrArg (fun z => z.2.1) heq
          have hn1' : t₁.2.2.1 = t₂.2.2.1 := congrArg (fun z => z.2.2.1) heq
          have hu1 := (Finset.mem_filter.mp ht₁).2.1
          have hu2 := (Finset.mem_filter.mp ht₂).2.1
          have hn2_pos : 0 < t₁.2.1.2 := by
            have := (hP_sub t₁.2.1 (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp ht₁).1).2).1).1).2.1
            have := (Finset.mem_Ioc.mp this).1; omega
          have hn2' : t₁.2.2.2 = t₂.2.2.2 := Nat.eq_of_mul_eq_mul_left hn2_pos (hu1.trans (hu2.symm ▸ by rw [hn2]))
          exact Sigma.ext hq (heq_of_eq (Prod.ext (Prod.ext hn1 hn2) (Prod.ext hn1' hn2')))
      have hTarget_le : (Target.card : ℝ) ≤ T_div ^ 4 := by
        have h1 : Target.card ≤ ∑ b ∈ Base, ((((b.2.1 : ℤ) - (b.1 : ℤ)).natAbs).divisors).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
        have hper : ∀ b ∈ Base, (((((b.2.1 : ℤ) - (b.1 : ℤ)).natAbs).divisors).card : ℝ) ≤ T_div := by
          intro b hb
          by_cases h0 : ((b.2.1 : ℤ) - (b.1 : ℤ)).natAbs = 0
          · rw [h0]; simp; positivity
          · have hb1 : b.1 ≤ u := Nat.le_of_dvd hu_pos (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hb).1)
            have hb2 : b.2.1 ≤ v := Nat.le_of_dvd hv_pos (Nat.dvd_of_mem_divisors (Finset.mem_product.mp (Finset.mem_product.mp hb).2).1)
            have hle : ((((b.2.1 : ℤ) - (b.1 : ℤ)).natAbs : ℕ) : ℝ) ≤ 4 * N ^ 2 := by
              rw [h5PropFouvryExp_natAbs_sub_nat_cast_eq, abs_le]
              have h1r : (b.1 : ℝ) ≤ 4 * N ^ 2 := (Nat.cast_le.mpr hb1).trans hu_le
              have h2r : (b.2.1 : ℝ) ≤ 4 * N ^ 2 := (Nat.cast_le.mpr hb2).trans hv_le
              constructor <;> linarith only [h1r, h2r, Nat.cast_nonneg (α := ℝ) b.1, Nat.cast_nonneg (α := ℝ) b.2.1]
            exact hτ _ (Nat.pos_of_ne_zero h0) hle
        have h1r : (Target.card : ℝ) ≤ ∑ b ∈ Base, (((((b.2.1 : ℤ) - (b.1 : ℤ)).natAbs).divisors).card : ℝ) := by exact_mod_cast h1
        refine h1r.trans ((Finset.sum_le_sum hper).trans ?_)
        simp only [Finset.sum_const, nsmul_eq_mul, Base, Finset.card_product, Nat.cast_mul]
        have hdu : (u.divisors.card : ℝ) ≤ T_div := hτ u hu_pos hu_le
        have hdv : (v.divisors.card : ℝ) ≤ T_div := hτ v hv_pos hv_le
        have h12 := mul_le_mul hdu (mul_le_mul hdv hdv (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
        have h123 := mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ T_div)
        exact h123.trans_eq (by ring)
      exact (Nat.cast_le.mpr hinj).trans hTarget_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

  have hB_sq : ∀ u v : ℕ, ∀ w : ℤ,
      ‖B u v w‖ ^ 2 ≤ T_div ^ 4 * ∑ t ∈ Tuples.filter (fun t => t.2.1.2 * t.2.2.2 = u ∧ Nat.lcm t.2.1.1 t.2.2.1 = v),
        (N_hh t w : ℝ) ^ 2 := by
    intro u v w
    set Suv := Tuples.filter (fun t => t.2.1.2 * t.2.2.2 = u ∧ Nat.lcm t.2.1.1 t.2.2.1 = v)
    have hnorm : ‖B u v w‖ ≤ ∑ t ∈ Suv, (N_hh t w : ℝ) := by
      have hBeq : B u v w = ∑ t ∈ Suv, ∑ hh ∈ Finset.Icc 1 H₂ ×ˢ Finset.Icc 1 H₂,
          if h5PropFouvryExp_lFreq a σ t.1 t.2.1 t.2.2 hh.1 hh.2 = w then c_coeff t.2.1 hh.1 * starRingEnd ℂ (c_coeff t.2.2 hh.2) else 0 := by
        dsimp only [B, Suv, Tuples]
        rw [Finset.sum_filter, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
        split_ifs
        · dsimp only
          symm
          exact Finset.sum_product (Finset.Icc 1 H₂) (Finset.Icc 1 H₂)
            (fun hh => if h5PropFouvryExp_lFreq a σ q p p' hh.1 hh.2 = w then c_coeff p hh.1 * starRingEnd ℂ (c_coeff p' hh.2) else 0)
        · rfl
      rw [hBeq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ hh ∈ Finset.Icc 1 H₂ ×ˢ Finset.Icc 1 H₂,
          ‖if h5PropFouvryExp_lFreq a σ t.1 t.2.1 t.2.2 hh.1 hh.2 = w then c_coeff t.2.1 hh.1 * starRingEnd ℂ (c_coeff t.2.2 hh.2) else 0‖ ≤
          if h5PropFouvryExp_lFreq a σ t.1 t.2.1 t.2.2 hh.1 hh.2 = w then (1 : ℝ) else 0 := by
        intro hh _
        split_ifs
        · rw [norm_mul, Complex.norm_conj]
          have := mul_le_mul (hc_bd t.2.1 hh.1) (hc_bd t.2.2 hh.2) (norm_nonneg _) zero_le_one
          linarith only [this]
        · simp
      exact (Finset.sum_le_sum hpt).trans_eq (by simp [N_hh, Finset.sum_boole])
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Suv) (f := fun t => (N_hh t w : ℝ))
    exact (hsq1.trans hcs).trans (mul_le_mul_of_nonneg_right (hS_card u v) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

  have hsum_step : (∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ w ∈ Wbox, ‖B u v w‖ ^ 2) ≤
      T_div ^ 4 * ∑ t ∈ Tuples, ∑ w ∈ Wbox, (N_hh t w : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hB_sq u v w).trans ?_
    simp_rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsw : (∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ w ∈ Wbox,
          ∑ t ∈ Tuples.filter (fun t => t.2.1.2 * t.2.2.2 = u ∧ Nat.lcm t.2.1.1 t.2.2.1 = v), (N_hh t w : ℝ) ^ 2) =
        ∑ t ∈ Tuples, (if t.2.1.2 * t.2.2.2 ∈ Ubox ∧ Nat.lcm t.2.1.1 t.2.2.1 ∈ Vbox then (1 : ℝ) else 0) *
          ∑ w ∈ Wbox, (N_hh t w : ℝ) ^ 2 := by
      trans (∑ u ∈ Ubox, ∑ v ∈ Vbox, ∑ t ∈ Tuples,
          if t.2.1.2 * t.2.2.2 = u ∧ Nat.lcm t.2.1.1 t.2.2.1 = v then ∑ w ∈ Wbox, (N_hh t w : ℝ) ^ 2 else 0)
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm, Finset.sum_filter]
      · trans (∑ t ∈ Tuples, ∑ u ∈ Ubox, ∑ v ∈ Vbox,
            if t.2.1.2 * t.2.2.2 = u ∧ Nat.lcm t.2.1.1 t.2.2.1 = v then ∑ w ∈ Wbox, (N_hh t w : ℝ) ^ 2 else 0)
        · rw [Finset.sum_comm]
          trans (∑ u ∈ Ubox, ∑ t ∈ Tuples, ∑ v ∈ Vbox,
              if t.2.1.2 * t.2.2.2 = u ∧ Nat.lcm t.2.1.1 t.2.2.1 = v then ∑ w ∈ Wbox, (N_hh t w : ℝ) ^ 2 else 0)
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hu : t.2.1.2 * t.2.2.2 ∈ Ubox
          · by_cases hv : Nat.lcm t.2.1.1 t.2.2.1 ∈ Vbox
            · simp only [hu, hv, and_self, ↓reduceIte, one_mul]
              rw [Finset.sum_eq_single (t.2.1.2 * t.2.2.2)
                (fun u _ hne => Finset.sum_eq_zero fun v _ => by simp [Ne.symm hne]) (fun h => absurd hu h),
                Finset.sum_eq_single (Nat.lcm t.2.1.1 t.2.2.1)
                (fun v _ hne => by simp [Ne.symm hne]) (fun h => absurd hv h)]
              simp
            · simp only [hu, hv, and_false, ↓reduceIte, zero_mul]
              exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv' => by
                split_ifs with h
                · exact absurd (h.2 ▸ hv') hv
                · rfl
          · simp only [hu, false_and, ↓reduceIte, zero_mul]
            exact Finset.sum_eq_zero fun u hu' => Finset.sum_eq_zero fun v _ => by
              split_ifs with h
              · exact absurd (h.1 ▸ hu') hu
              · rfl
    rw [hsw]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

  have hper_t : ∀ t ∈ Tuples, (∑ w ∈ Wbox, (N_hh t w : ℝ) ^ 2) ≤
      (H₂ : ℝ) ^ 2 +
      2 * (H₂ : ℝ) ^ 3 * (5 * Q / (Δ * N ^ 2)) *
        (Nat.gcd t.2.1.1 t.2.2.1 : ℝ) * (Nat.gcd t.2.1.2 t.2.2.2 : ℝ) *
        (Nat.gcd (h5PropFouvryExp_kQuot t.1 t.2.1).natAbs (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) := by
    intro t ht
    have hq_mem := (Finset.mem_sigma.mp ht).1
    have hp_mem := (Finset.mem_product.mp (Finset.mem_sigma.mp ht).2).1
    have hp'_mem := (Finset.mem_product.mp (Finset.mem_sigma.mp ht).2).2
    obtain ⟨hq1, hq_lo, hq_hi⟩ := hQset t.1 hq_mem
    obtain ⟨hp_P, _, _, hqdvd, hdist⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨hp'_P, _, _, hqdvd', hdist'⟩ := Finset.mem_filter.mp hp'_mem
    obtain ⟨hp1_dy, hp2_dy, h12⟩ := hP_sub t.2.1 hp_P
    obtain ⟨hp1'_dy, hp2'_dy, h1'2'⟩ := hP_sub t.2.2 hp'_P
    obtain ⟨h12', h1'2⟩ := hP_cross t.2.1 hp_P t.2.2 hp'_P
    have hp1_gt : N < (t.2.1.1 : ℝ) := by
      have : (⌊N⌋₊ : ℝ) + 1 ≤ (t.2.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp1_dy).1
      linarith [Nat.lt_floor_add_one N]
    have hp2_gt : N < (t.2.1.2 : ℝ) := by
      have : (⌊N⌋₊ : ℝ) + 1 ≤ (t.2.1.2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp2_dy).1
      linarith [Nat.lt_floor_add_one N]
    have hp1_pos : 1 ≤ t.2.1.1 := by have := (Finset.mem_Ioc.mp hp1_dy).1; omega
    have hp2_pos : 1 ≤ t.2.1.2 := by have := (Finset.mem_Ioc.mp hp2_dy).1; omega
    have hp1'_pos : 1 ≤ t.2.2.1 := by have := (Finset.mem_Ioc.mp hp1'_dy).1; omega
    have hp2'_pos : 1 ≤ t.2.2.2 := by have := (Finset.mem_Ioc.mp hp2'_dy).1; omega
    have hqdvd2' : (t.1 : ℤ) ∣ ((t.2.2.2 : ℤ) - (t.2.2.1 : ℤ)) := by
      obtain ⟨s, hs⟩ := hqdvd'; exact ⟨-s, by linarith⟩
    have hk'_ne : h5PropFouvryExp_kQuot t.1 t.2.2 ≠ 0 := by
      intro h0
      have h1 : (t.2.2.2 : ℤ) - (t.2.2.1 : ℤ) = 0 := by
        have := (Int.mul_ediv_cancel' hqdvd2').symm; dsimp only [h5PropFouvryExp_kQuot] at h0; rw [h0, mul_zero] at this; exact this
      have h1r : (t.2.2.1 : ℝ) - (t.2.2.2 : ℝ) = 0 := by
        have : (t.2.2.2 : ℝ) - (t.2.2.1 : ℝ) = 0 := by exact_mod_cast h1
        linarith only [this]
      rw [h1r, abs_zero] at hdist'; linarith only [hdist', hΔ]
    have hB_ne : h5PropFouvryExp_bCoeff t.1 t.2.1 t.2.2 ≠ 0 := by
      dsimp only [h5PropFouvryExp_bCoeff]
      have hu1 : 1 ≤ t.2.1.1 / Nat.gcd t.2.1.1 t.2.2.1 :=
        Nat.div_pos (Nat.le_of_dvd hp1_pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hp1_pos)
      exact mul_ne_zero (mul_ne_zero hk'_ne (by omega)) (by omega)

    have haσ_ne : (-a * σ) ≠ 0 := by rcases hσ with rfl | rfl <;> omega
    set S_hh := Finset.Icc 1 H₂ ×ˢ Finset.Icc 1 H₂
    set f_lin : ℕ × ℕ → ℤ := fun hh => (hh.1 : ℤ) * h5PropFouvryExp_aCoeff t.1 t.2.1 t.2.2 - (hh.2 : ℤ) * h5PropFouvryExp_bCoeff t.1 t.2.1 t.2.2
    have hW_le : (∑ w ∈ Wbox, (N_hh t w : ℝ) ^ 2) ≤
        ∑ z ∈ S_hh.image f_lin, ((S_hh.filter (fun hh => f_lin hh = z)).card : ℝ) ^ 2 := by
      have hsub_sum : (∑ w ∈ Wbox, (N_hh t w : ℝ) ^ 2) =
          ∑ w ∈ Wbox.filter (fun w => ∃ z ∈ S_hh.image f_lin, (-a * σ) * z = w), (N_hh t w : ℝ) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hex : ∃ z ∈ S_hh.image f_lin, (-a * σ) * z = w
        · simp only [hex, ↓reduceIte]
        · simp only [hex, ↓reduceIte]
          have h0 : N_hh t w = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro hh hhh hlf
            exact hex ⟨f_lin hh, Finset.mem_image.mpr ⟨hh, hhh, rfl⟩, hlf⟩
          simp [h0]
      rw [hsub_sum]
      have hinj : Set.InjOn (fun z : ℤ => (-a * σ) * z) (S_hh.image f_lin : Set ℤ) :=
        fun z₁ _ z₂ _ h => mul_left_cancel₀ haσ_ne h
      have hsub : Wbox.filter (fun w => ∃ z ∈ S_hh.image f_lin, (-a * σ) * z = w) ⊆
          (S_hh.image f_lin).image (fun z => (-a * σ) * z) := by
        intro w hw
        obtain ⟨_, z, hz, rfl⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
      calc (∑ w ∈ Wbox.filter (fun w => ∃ z ∈ S_hh.image f_lin, (-a * σ) * z = w), (N_hh t w : ℝ) ^ 2)
          ≤ ∑ w ∈ (S_hh.image f_lin).image (fun z => (-a * σ) * z), (N_hh t w : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        _ = ∑ z ∈ S_hh.image f_lin, (N_hh t ((-a * σ) * z) : ℝ) ^ 2 := Finset.sum_image hinj
        _ = ∑ z ∈ S_hh.image f_lin, ((S_hh.filter (fun hh => f_lin hh = z)).card : ℝ) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            congr 2
            dsimp only [N_hh]
            congr 1; ext hh
            rw [Finset.mem_filter, Finset.mem_filter]
            dsimp only [h5PropFouvryExp_lFreq, S_hh, f_lin]
            exact and_congr_right fun _ => ⟨fun h => mul_left_cancel₀ haσ_ne h, fun h => by rw [h]⟩
    refine hW_le.trans ((card_linear_pairs_sq_le hB_ne).trans ?_)

    have hgcd := h5PropFouvryExp_fouvry_gcd_AB_le hp1_pos hp2_pos hp1'_pos hp2'_pos h12 h1'2' h12' h1'2 hqdvd hqdvd'
    have hq_le_5Q : (t.1 : ℝ) ≤ 5 * Q := by
      have h1 : (t.1 : ℝ) ≤ (⌊3 * Q⌋₊ : ℝ) + 1 := by exact_mod_cast hq_hi
      linarith only [h1, Nat.floor_le (show 0 ≤ 3 * Q by positivity), hQ]
    have hk'_lb : Δ / (5 * Q) ≤ ((h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) := by
      have hkeq : (t.2.2.2 : ℤ) - (t.2.2.1 : ℤ) = (t.1 : ℤ) * h5PropFouvryExp_kQuot t.1 t.2.2 := (Int.mul_ediv_cancel' hqdvd2').symm
      have habs : (t.1 : ℝ) * ((h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) = |(t.2.2.1 : ℝ) - (t.2.2.2 : ℝ)| := by
        have h1 : ((t.1 * (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℕ) : ℝ) = (((t.2.2.2 : ℤ) - (t.2.2.1 : ℤ)).natAbs : ℝ) := by
          have := congrArg Int.natAbs hkeq; rw [Int.natAbs_mul, Int.natAbs_natCast] at this
          exact_mod_cast this.symm
        rw [Nat.cast_mul] at h1
        rw [h1, h5PropFouvryExp_natAbs_sub_nat_cast_eq, abs_sub_comm]
      rw [div_le_iff₀ (by positivity)]
      have h1 : (t.1 : ℝ) * ((h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) ≤ (5 * Q) * ((h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right hq_le_5Q (Nat.cast_nonneg _)
      linarith only [hdist', habs, h1]
    have hB_lb : Δ * N ^ 2 / (5 * Q * (Nat.gcd t.2.1.1 t.2.2.1 : ℝ)) ≤ ((h5PropFouvryExp_bCoeff t.1 t.2.1 t.2.2).natAbs : ℝ) := by
      have hg1_pos : (0 : ℝ) < (Nat.gcd t.2.1.1 t.2.2.1 : ℝ) := by
        exact_mod_cast Nat.gcd_pos_of_pos_left t.2.2.1 hp1_pos
      have hBeq : ((h5PropFouvryExp_bCoeff t.1 t.2.1 t.2.2).natAbs : ℝ) * (Nat.gcd t.2.1.1 t.2.2.1 : ℝ) =
          ((h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) * (t.2.1.1 : ℝ) * (t.2.1.2 : ℝ) := by
        have hnat : (h5PropFouvryExp_bCoeff t.1 t.2.1 t.2.2).natAbs * Nat.gcd t.2.1.1 t.2.2.1 =
            (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs * t.2.1.1 * t.2.1.2 := by
          dsimp only [h5PropFouvryExp_bCoeff]; simp only [Int.natAbs_mul, Int.natAbs_natCast]
          calc (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs * (t.2.1.1 / Nat.gcd t.2.1.1 t.2.2.1) * t.2.1.2 * Nat.gcd t.2.1.1 t.2.2.1
              = (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs * (Nat.gcd t.2.1.1 t.2.2.1 * (t.2.1.1 / Nat.gcd t.2.1.1 t.2.2.1)) * t.2.1.2 := by ring
            _ = (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs * t.2.1.1 * t.2.1.2 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
        exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul hk'_lb (mul_le_mul hp1_gt.le hp2_gt.le hN_pos.le (by positivity)) (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 5 * Q by positivity)
      have hlhs : 5 * Q * (Δ / (5 * Q) * (N * N)) = Δ * N ^ 2 := by field_simp [hQ_pos.ne']
      have hrhs : 5 * Q * (((h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) * ((t.2.1.1 : ℝ) * (t.2.1.2 : ℝ))) =
          ((h5PropFouvryExp_bCoeff t.1 t.2.1 t.2.2).natAbs : ℝ) * (5 * Q * (Nat.gcd t.2.1.1 t.2.2.1 : ℝ)) := by
        calc 5 * Q * (((h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) * ((t.2.1.1 : ℝ) * (t.2.1.2 : ℝ)))
            = 5 * Q * (((h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) * (t.2.1.1 : ℝ) * (t.2.1.2 : ℝ)) := by ring
          _ = 5 * Q * (((h5PropFouvryExp_bCoeff t.1 t.2.1 t.2.2).natAbs : ℝ) * (Nat.gcd t.2.1.1 t.2.2.1 : ℝ)) := by rw [← hBeq]
          _ = _ := by ring
      linarith only [h2, hlhs, hrhs]
    have hfrac : ((Nat.gcd (h5PropFouvryExp_aCoeff t.1 t.2.1 t.2.2).natAbs (h5PropFouvryExp_bCoeff t.1 t.2.1 t.2.2).natAbs : ℝ) /
          ((h5PropFouvryExp_bCoeff t.1 t.2.1 t.2.2).natAbs : ℝ)) ≤
        (5 * Q / (Δ * N ^ 2)) * (Nat.gcd t.2.1.1 t.2.2.1 : ℝ) * (Nat.gcd t.2.1.2 t.2.2.2 : ℝ) *
          (Nat.gcd (h5PropFouvryExp_kQuot t.1 t.2.1).natAbs (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) := by
      have hg1_pos : (0 : ℝ) < (Nat.gcd t.2.1.1 t.2.2.1 : ℝ) := by
        exact_mod_cast Nat.gcd_pos_of_pos_left t.2.2.1 hp1_pos
      have hden_pos : (0 : ℝ) < Δ * N ^ 2 / (5 * Q * (Nat.gcd t.2.1.1 t.2.2.1 : ℝ)) := by positivity
      have h1 := div_le_div₀ (by positivity) (by exact_mod_cast hgcd : (Nat.gcd (h5PropFouvryExp_aCoeff t.1 t.2.1 t.2.2).natAbs (h5PropFouvryExp_bCoeff t.1 t.2.1 t.2.2).natAbs : ℝ) ≤
          (Nat.gcd (h5PropFouvryExp_kQuot t.1 t.2.1).natAbs (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) * (Nat.gcd t.2.1.2 t.2.2.2 : ℝ)) hden_pos hB_lb
      refine h1.trans_eq ?_
      field_simp [hQ_pos.ne', hN_pos.ne', hΔ_pos.ne', hg1_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 2 * (H₂ : ℝ) ^ 3 by positivity)
    linarith only [hmul]

  have hTuples_card : (Tuples.card : ℝ) ≤ 720 * N ^ 4 / Q := by
    have hQcard : (Qset.card : ℝ) ≤ 5 * Q := by
      have hsub : Qset ⊆ Finset.Icc 1 (⌊3 * Q⌋₊ + 1) := fun q hq =>
        Finset.mem_Icc.mpr ⟨(hQset q hq).1, (hQset q hq).2.2⟩
      have hc : (Qset.card : ℝ) ≤ (⌊3 * Q⌋₊ : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card ≤ ⌊3 * Q⌋₊ + 1)
      linarith only [hc, Nat.floor_le (show 0 ≤ 3 * Q by positivity), hQ]
    have hPq_card : ∀ q ∈ Qset, ((P_q q).card : ℝ) ≤ 12 * N ^ 2 / Q := by
      intro q hq
      obtain ⟨hq1, hq_lo, _⟩ := hQset q hq
      have hsub : P_q q ⊆ (dyadicIoc N).biUnion fun n₁ =>
          ((Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)))).image fun n₂ => (n₁, n₂) := by
        intro p hp
        obtain ⟨hp_P, _, _, hqdvd, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2, _⟩ := hP_sub p hp_P
        have hqdvd2 : (q : ℤ) ∣ ((p.2 : ℤ) - (p.1 : ℤ)) := by obtain ⟨s, hs⟩ := hqdvd; exact ⟨-s, by linarith⟩
        exact Finset.mem_biUnion.mpr ⟨p.1, h1, Finset.mem_image.mpr
          ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp h2).1; omega, (Finset.mem_Ioc.mp h2).2⟩, hqdvd2⟩, rfl⟩⟩
      have h1 : (P_q q).card ≤ ∑ n₁ ∈ dyadicIoc N,
          ((Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)))).card :=
        (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
      have hper : ∀ n₁ ∈ dyadicIoc N,
          (((Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)))).card : ℝ) ≤ 6 * N / Q := by
        intro n₁ _
        have hc := h5PropFouvryExp_card_cong_Icc_le (K := ⌊2 * N⌋₊) hq1 (n₁ : ℤ)
        have hdiv : (⌊2 * N⌋₊ : ℝ) / (q : ℝ) ≤ 4 * N / Q := by
          rw [div_le_div_iff₀ (by positivity) hQ_pos]
          have hfl : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
          nlinarith only [hfl, hq_lo, hQ_pos, hN_pos]
        have h1Q : (1 : ℝ) ≤ 2 * N / Q := by rw [one_le_div hQ_pos]; linarith only [hQ2N]
        have heq_q : 6 * N / Q = 4 * N / Q + 2 * N / Q := by ring
        linarith only [hc, hdiv, h1Q, heq_q]
      have hdy : ((dyadicIoc N).card : ℝ) ≤ 2 * N := by
        have hsub' : dyadicIoc N ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hsub').trans (by simp))).trans (Nat.floor_le (by positivity))
      have h1r : ((P_q q).card : ℝ) ≤ ∑ n₁ ∈ dyadicIoc N,
          (((Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n₂ : ℕ => (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)))).card : ℝ) := by exact_mod_cast h1
      calc ((P_q q).card : ℝ)
          ≤ ((dyadicIoc N).card : ℝ) * (6 * N / Q) := (h1r.trans (Finset.sum_le_sum hper)).trans_eq (by simp)
        _ ≤ (2 * N) * (6 * N / Q) := mul_le_mul_of_nonneg_right hdy (by positivity)
        _ = 12 * N ^ 2 / Q := by ring
    have hcard_eq : (Tuples.card : ℝ) = ∑ q ∈ Qset, ((P_q q).card : ℝ) ^ 2 := by
      dsimp only [Tuples]; rw [Finset.card_sigma]; push_cast
      refine Finset.sum_congr rfl fun q _ => by rw [Finset.card_product]; push_cast; ring
    rw [hcard_eq]
    have h1 := Finset.sum_le_sum fun q hq => pow_le_pow_left₀ (Nat.cast_nonneg _) (hPq_card q hq) 2
    refine h1.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hQcard (sq_nonneg (12 * N ^ 2 / Q))
    exact h2.trans_eq (by field_simp [hQ_pos.ne']; ring)
  have hgcd_sum : (∑ t ∈ Tuples,
        (Nat.gcd t.2.1.1 t.2.2.1 : ℝ) * (Nat.gcd t.2.1.2 t.2.2.2 : ℝ) *
          (Nat.gcd (h5PropFouvryExp_kQuot t.1 t.2.1).natAbs (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ)) ≤
      10240 * (N ^ 5 / Q) * (1 + Real.log (8 * N)) := by
    have hbase := fouvry_sum_g1_g2_gk_le hQ hN hQ2N hQset (fun p hp => ⟨(hP_sub p hp).1, (hP_sub p hp).2.1⟩)
    dsimp only [Tuples]; rw [Finset.sum_sigma]
    refine (Finset.sum_le_sum fun q hq => ?_).trans hbase
    rw [Finset.sum_product]
    have hsub_Pq : P_q q ⊆ Pset.filter (fun p => (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) ∧ p.1 ≠ p.2) := by
      intro p hp
      obtain ⟨hp_P, _, _, hqdvd, hdist⟩ := Finset.mem_filter.mp hp
      have hne : p.1 ≠ p.2 := by
        intro heq; rw [heq, sub_self, abs_zero] at hdist; linarith only [hdist, hΔ]
      exact Finset.mem_filter.mpr ⟨hp_P, hqdvd, hne⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_Pq fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity).trans
      (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub_Pq fun _ _ _ => by positivity)
  have hT4_nn : (0 : ℝ) ≤ T_div ^ 4 := by positivity
  suffices hmain : (∑ t ∈ Tuples, ∑ w ∈ Wbox, (N_hh t w : ℝ) ^ 2) ≤
      102400 * (1 + Real.log (8 * N)) * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * (1 + (H₂ : ℝ) * Q / (N * Δ)) by
    exact hsum_step.trans ((mul_le_mul_of_nonneg_left hmain hT4_nn).trans_eq (by ring))
  have hsum_all := Finset.sum_le_sum hper_t
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_all
  have hpull : (∑ t ∈ Tuples,
        2 * (H₂ : ℝ) ^ 3 * (5 * Q / (Δ * N ^ 2)) *
          (Nat.gcd t.2.1.1 t.2.2.1 : ℝ) * (Nat.gcd t.2.1.2 t.2.2.2 : ℝ) *
          (Nat.gcd (h5PropFouvryExp_kQuot t.1 t.2.1).natAbs (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ)) =
      (2 * (H₂ : ℝ) ^ 3 * (5 * Q / (Δ * N ^ 2))) *
        ∑ t ∈ Tuples, (Nat.gcd t.2.1.1 t.2.2.1 : ℝ) * (Nat.gcd t.2.1.2 t.2.2.2 : ℝ) *
          (Nat.gcd (h5PropFouvryExp_kQuot t.1 t.2.1).natAbs (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  rw [hpull] at hsum_all
  have hterm1 : (Tuples.card : ℝ) * (H₂ : ℝ) ^ 2 ≤
      102400 * (1 + Real.log (8 * N)) * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) := by
    have h1 := mul_le_mul_of_nonneg_right hTuples_card (sq_nonneg (H₂ : ℝ))
    have h2 : 720 * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) ≤ 102400 * (1 + Real.log (8 * N)) * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) := by
      have : 720 ≤ 102400 * (1 + Real.log (8 * N)) := by linarith only [hlog_ge1]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith only [h1, h2, show 720 * N ^ 4 / Q * (H₂ : ℝ) ^ 2 = 720 * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) by ring]
  have hterm2 : (2 * (H₂ : ℝ) ^ 3 * (5 * Q / (Δ * N ^ 2))) *
        (∑ t ∈ Tuples, (Nat.gcd t.2.1.1 t.2.2.1 : ℝ) * (Nat.gcd t.2.1.2 t.2.2.2 : ℝ) *
          (Nat.gcd (h5PropFouvryExp_kQuot t.1 t.2.1).natAbs (h5PropFouvryExp_kQuot t.1 t.2.2).natAbs : ℝ)) ≤
      102400 * (1 + Real.log (8 * N)) * ((H₂ : ℝ) ^ 2 * N ^ 4 / Q) * ((H₂ : ℝ) * Q / (N * Δ)) := by
    have h1 := mul_le_mul_of_nonneg_left hgcd_sum (show 0 ≤ 2 * (H₂ : ℝ) ^ 3 * (5 * Q / (Δ * N ^ 2)) by positivity)
    refine h1.trans_eq ?_
    field_simp [hQ_pos.ne', hN_pos.ne', hΔ_pos.ne']
    ring
  have htot := hsum_all.trans (add_le_add hterm1 hterm2)
  exact htot.trans_eq (by ring)



end PropFouvryExp
end Conjectures.Goldbach.Maynard11over21
