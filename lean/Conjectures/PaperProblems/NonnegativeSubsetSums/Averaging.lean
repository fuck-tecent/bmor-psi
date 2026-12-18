import Conjectures.PaperProblems.NonnegativeSubsetSums.Spectral

namespace MMSProof

open Finset BigOperators

/-- Proposition 2.1 (squared Cauchy-Schwarz form AND linearized form (2.3)):
For `n ≥ 4k`, `k ≥ 2`, `x : Fin n → ℝ` with `∑ x ≥ 0` and `x 0` maximal, let
`b = #{S ∈ S₁ | ssum x S < 0}`, `c = #{S ∉ S₁ | ssum x S ≥ 0}`, `β = b / C(n-1, k-1)`,
`r = k / (n - k)`, `ω = r(1 - r)/2`. If `b > 0`, `c ≤ b`, and every `(n - k)`-weight list
with nonnegative sum has at least `g_lb` nonnegative `k`-sums (`g_lb : ℝ`), then:
1. Squared form: if `g_lb / C(n - k - 1, k - 1) ≥ (1 + ω) * β`, then
   `(g_lb / C(n - k - 1, k - 1) - (1 + ω) * β)^2 ≤ ((1 + r)/2)^2 * r * (1 - β) * (1 - r * β)`.
2. Linear form (2.3):
   `g_lb / C(n - k - 1, k - 1) ≤ ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β)`. -/
lemma prop_2_1 {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k ≤ n)
    (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) (hmax : ∀ i, x i ≤ x ⟨0, by omega⟩)
    (g_lb : ℝ)
    (hg : ∀ y : Fin (n - k) → ℝ, 0 ≤ ∑ i, y i → g_lb ≤ ((nonnegSets y k).card : ℝ)) :
    let i0 : Fin n := ⟨0, by omega⟩
    let b := ((kSets n k).filter (fun S => i0 ∈ S ∧ ssum x S < 0)).card
    let c := ((kSets n k).filter (fun S => i0 ∉ S ∧ 0 ≤ ssum x S)).card
    let β : ℝ := (b : ℝ) / ((n - 1).choose (k - 1) : ℝ)
    let r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
    let ω : ℝ := r * (1 - r) / 2
    let gr : ℝ := g_lb / ((n - k - 1).choose (k - 1) : ℝ)
    0 < b → c ≤ b →
      ((0 ≤ gr - (1 + ω) * β →
        (gr - (1 + ω) * β) ^ 2 ≤ ((1 + r) / 2) ^ 2 * r * (1 - β) * (1 - r * β)) ∧
       gr ≤ ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β)) := by
  classical
  intro i0 b c β r ω gr hb_pos hcb
  set N := n - 1 with hN_def
  set m := n - k with hm_def
  have hkN : k ≤ N := by omega
  have hm_eq : N - k + 1 = m := by omega
  let emb : Fin N ↪ Fin n :=
    ⟨fun j => ⟨j.val + 1, by have := j.isLt; omega⟩,
     fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hemb_ne0 : ∀ j : Fin N, emb j ≠ i0 := by
    intro j h; have hv : j.val + 1 = 0 := congrArg Fin.val h; omega
  let isB (R : KSet N (k - 1)) : Prop := ssum x (insert i0 (R.1.map emb)) < 0
  let isH (T : KSet N k) : Prop := 0 ≤ ssum x (T.1.map emb)
  let uB : EuclideanSpace ℝ (KSet N (k - 1)) := WithLp.toLp 2 (fun R => if isB R then (1 : ℝ) else 0)
  let vh : EuclideanSpace ℝ (KSet N k) := WithLp.toLp 2 (fun T => if isH T then (1 : ℝ) else 0)
  let toN (a : Fin n) (ha : a ≠ i0) : Fin N :=
    ⟨a.val - 1, by
      have hpos : 0 < a.val := by by_contra h0; exact ha (Fin.ext (by dsimp [i0]; omega))
      have := a.isLt; omega⟩
  have htoN_emb : ∀ (a : Fin n) (ha : a ≠ i0), emb (toN a ha) = a := by
    intro a ha
    have hpos : 0 < a.val := by by_contra h0; exact ha (Fin.ext (by dsimp [i0]; omega))
    apply Fin.ext
    change a.val - 1 + 1 = a.val
    omega
  have hcardB : (univ.filter isB).card = b := by
    refine Finset.card_bij (fun R _ => insert i0 (R.1.map emb)) ?_ ?_ ?_
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
      rw [Finset.mem_filter]
      have hi0_not : i0 ∉ R.1.map emb := by
        simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _, hR⟩
      rw [Finset.card_insert_of_notMem hi0_not, Finset.card_map, (Finset.mem_powersetCard.mp R.2).2]
      omega
    · intro R₁ _ R₂ _ heq
      have h1 : i0 ∉ R₁.1.map emb := by simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
      have h2 : i0 ∉ R₂.1.map emb := by simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
      have hmap : R₁.1.map emb = R₂.1.map emb := by
        have := congrArg (fun S => S.erase i0) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      exact Subtype.ext (Finset.map_injective emb hmap)
    · intro S hS
      rw [Finset.mem_filter] at hS
      let R0 : Finset (Fin N) := (S.erase i0).attach.image (fun a => toN a.1 (Finset.mem_erase.mp a.2).1)
      have hR0_map : R0.map emb = S.erase i0 := by
        ext a
        simp only [Finset.mem_map, R0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨j, ⟨a', ha', rfl⟩, rfl⟩
          rwa [htoN_emb a' (Finset.mem_erase.mp ha').1]
        · intro ha
          exact ⟨toN a (Finset.mem_erase.mp ha).1, ⟨a, ha, rfl⟩, htoN_emb a (Finset.mem_erase.mp ha).1⟩
      have hR0_card : R0.card = k - 1 := by
        rw [← Finset.card_map emb, hR0_map, Finset.card_erase_of_mem hS.2.1,
          (Finset.mem_powersetCard.mp hS.1).2]
      refine ⟨⟨R0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR0_card⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isB, hR0_map,
          Finset.insert_erase hS.2.1]
        exact hS.2.2
      · rw [hR0_map, Finset.insert_erase hS.2.1]
  have hcardH : (univ.filter isH).card = c := by
    refine Finset.card_bij (fun T _ => T.1.map emb) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [Finset.mem_filter]
      have hi0_not : i0 ∉ T.1.map emb := by
        simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp T.2).2]⟩, hi0_not, hT⟩
    · intro T₁ _ T₂ _ heq
      exact Subtype.ext (Finset.map_injective emb heq)
    · intro S hS
      rw [Finset.mem_filter] at hS
      let T0 : Finset (Fin N) := S.attach.image (fun a => toN a.1 (fun h => hS.2.1 (h ▸ a.2)))
      have hT0_map : T0.map emb = S := by
        ext a
        simp only [Finset.mem_map, T0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨j, ⟨a', ha', rfl⟩, rfl⟩
          rwa [htoN_emb a' (fun h => hS.2.1 (h ▸ ha'))]
        · intro ha
          exact ⟨toN a (fun h => hS.2.1 (h ▸ ha)), ⟨a, ha, rfl⟩, htoN_emb a (fun h => hS.2.1 (h ▸ ha))⟩
      have hT0_card : T0.card = k := by
        rw [← Finset.card_map emb, hT0_map, (Finset.mem_powersetCard.mp hS.1).2]
      refine ⟨⟨T0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT0_card⟩⟩, ?_, hT0_map⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isH, hT0_map]
      exact hS.2.2
  have hUh_zero : ∀ R : KSet N (k - 1), isB R → (opU N k vh).ofLp R = 0 := by
    intro R hR
    simp only [opU, LinearMap.coe_mk, AddHom.coe_mk, vh]
    rw [div_eq_zero_iff]; left
    refine Finset.sum_eq_zero (fun T _ => ?_)
    split_ifs with hRT hHT
    · exfalso
      have hcard_sdiff : (T.1 \ R.1).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRT,
          (Finset.mem_powersetCard.mp T.2).2, (Finset.mem_powersetCard.mp R.2).2]; omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard_sdiff
      have ha_mem : a ∈ T.1 \ R.1 := ha ▸ Finset.mem_singleton_self a
      have hTeq : T.1 = insert a R.1 := by
        have := Finset.sdiff_union_of_subset hRT; rw [ha, Finset.singleton_union] at this; exact this.symm
      have hi0_not : i0 ∉ R.1.map emb := by simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
      have ha_not : emb a ∉ R.1.map emb := by
        simp only [Finset.mem_map]; rintro ⟨j, hj, hjeq⟩
        exact (Finset.mem_sdiff.mp ha_mem).2 (emb.injective hjeq ▸ hj)
      have hsumT : ssum x (T.1.map emb) = x (emb a) + ssum x (R.1.map emb) := by
        simp only [ssum, hTeq, Finset.map_insert, Finset.sum_insert ha_not]
      have hsumB : ssum x (insert i0 (R.1.map emb)) = x i0 + ssum x (R.1.map emb) := by
        simp only [ssum, Finset.sum_insert hi0_not]
      linarith [hmax (emb a), hR, hHT]
    · rfl
    · rfl
  have hKh_ge : ∀ R : KSet N (k - 1), isB R → g_lb / (m.choose k : ℝ) ≤ (opK N k vh).ofLp R := by
    intro R hR
    simp only [opK, LinearMap.coe_mk, AddHom.coe_mk, vh, hm_eq]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    let SR : Finset (Fin n) := insert i0 (R.1.map emb)
    have hi0_not : i0 ∉ R.1.map emb := by simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hemb_ne0 j hj
    have hSR_card : SR.card = k := by
      rw [Finset.card_insert_of_notMem hi0_not, Finset.card_map, (Finset.mem_powersetCard.mp R.2).2]; omega
    have hcard_eq : Fintype.card (Fin m) = Fintype.card (SRᶜ : Finset (Fin n)) := by
      simp [hSR_card, hm_def]
    obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard_eq
    let y : Fin m → ℝ := fun j => x (e j).1
    have hy_sum : 0 ≤ ∑ j, y j := by
      have h1 : ∑ j : Fin m, x (e j).1 = ∑ a ∈ (SRᶜ : Finset (Fin n)), x a := by
        rw [← Finset.sum_attach (SRᶜ : Finset (Fin n))]
        exact Fintype.sum_equiv e (fun j => x (e j).1) (fun a => x a.1) (fun _ => rfl)
      have h2 := Finset.sum_add_sum_compl SR x
      have hneg : ∑ a ∈ SR, x a < 0 := hR
      linarith
    have hsum_card : ∑ T' : KSet N k, (if Disjoint R.1 T'.1 then if isH T' then (1 : ℝ) else 0 else 0) =
        ((univ.filter (fun T' : KSet N k => Disjoint R.1 T'.1 ∧ isH T')).card : ℝ) := by
      calc ∑ T' : KSet N k, (if Disjoint R.1 T'.1 then if isH T' then (1 : ℝ) else 0 else 0)
          = ∑ T' : KSet N k, if Disjoint R.1 T'.1 ∧ isH T' then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl (fun T' _ => by split_ifs <;> tauto)
        _ = ((univ.filter (fun T' : KSet N k => Disjoint R.1 T'.1 ∧ isH T')).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_card]
    refine (hg y hy_sum).trans ?_
    exact_mod_cast (show (nonnegSets y k).card ≤ (univ.filter (fun T' : KSet N k => Disjoint R.1 T'.1 ∧ isH T')).card by
      let mapIdx (j : Fin m) : Fin N :=
        toN (e j).1 (fun h => Finset.mem_compl.mp (e j).2 (h ▸ Finset.mem_insert_self _ _))
      have hmap_emb : ∀ j : Fin m, emb (mapIdx j) = (e j).1 := fun j =>
        htoN_emb (e j).1 (fun h => Finset.mem_compl.mp (e j).2 (h ▸ Finset.mem_insert_self _ _))
      have hmap_inj : Function.Injective mapIdx := by
        intro j₁ j₂ h; have := congrArg emb h; rw [hmap_emb, hmap_emb] at this
        exact e.injective (Subtype.ext this)
      have hdef_set : ∃ T0 : KSet N k, True := by
        obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (show k ≤ (univ : Finset (Fin N)).card by simp [hkN])
        exact ⟨⟨S, Finset.mem_powersetCard.mpr hS⟩, trivial⟩
      obtain ⟨T_def, _⟩ := hdef_set
      refine Finset.card_le_card_of_injOn
        (fun A => if hA : A.card = k then
          ⟨A.image mapIdx, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_image_of_injective _ hmap_inj, hA]⟩⟩
          else T_def) ?_ ?_
      · intro A hA
        rw [Finset.mem_coe] at hA ⊢
        rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hA
        dsimp only
        rw [dif_pos hA.1.2]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isH]
        constructor
        · rw [Finset.disjoint_right]
          intro j hj hjR
          simp only [Finset.mem_image] at hj
          obtain ⟨l, _, rfl⟩ := hj
          have hmem : (e l).1 ∈ SR := by
            rw [← hmap_emb l]
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨mapIdx l, hjR, rfl⟩)
          exact Finset.mem_compl.mp (e l).2 hmem
        · have hmap : (A.image mapIdx).map emb = A.image (fun j => (e j).1) := by
            ext a; simp only [Finset.mem_map, Finset.mem_image]
            constructor
            · rintro ⟨j, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l, hl, (hmap_emb l).symm⟩
            · rintro ⟨l, hl, rfl⟩; exact ⟨mapIdx l, ⟨l, hl, rfl⟩, hmap_emb l⟩
          rw [hmap]
          simp only [ssum]
          rw [Finset.sum_image (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))]
          exact hA.2
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [Finset.mem_coe] at hA₁ hA₂
        rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hA₁ hA₂
        dsimp only at heq
        rw [dif_pos hA₁.1.2, dif_pos hA₂.1.2] at heq
        exact Finset.image_injective hmap_inj (congrArg Subtype.val heq))
  set γ : ℝ := (c : ℝ) / (N.choose k : ℝ)
  have hCNk1_pos : (0 : ℝ) < (N.choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N)
  have hCNk_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  have hCm_pos : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
  have hCm1_pos : (0 : ℝ) < ((m - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ m - 1)
  have hm_eq_nk : (n : ℝ) - (k : ℝ) = (m : ℝ) := by
    have hnat : m + k = n := by omega
    have hcast : (m : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr_pos : 0 < r := by dsimp only [r]; rw [hm_eq_nk]; positivity
  have hr_le : r ≤ 1 / 3 := by
    dsimp only [r]; rw [hm_eq_nk, div_le_div_iff₀ hm_pos' (by norm_num : (0 : ℝ) < 3)]
    have : 3 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 * k ≤ m)
    linarith
  have hβ_pos : 0 < β := div_pos (by exact_mod_cast hb_pos) hCNk1_pos
  have hβ_le1 : β ≤ 1 := by
    dsimp only [β]; rw [div_le_one hCNk1_pos]
    have hle : b ≤ N.choose (k - 1) := by
      rw [← hcardB]
      calc (univ.filter isB).card ≤ (univ : Finset (KSet N (k - 1))).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N.choose (k - 1) := by rw [Finset.card_univ, Fintype.card_coe, card_kSets]
    exact_mod_cast hle
  have hγ_nonneg : 0 ≤ γ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hCNk_pos)
  have hratio_Nk : (N.choose (k - 1) : ℝ) * (m : ℝ) = (N.choose k : ℝ) * (k : ℝ) := by
    have hnat : N.choose (k - 1) * m = N.choose k * k := by
      have := Nat.choose_succ_right_eq N (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : N - (k - 1) = m := by omega
      rw [h1, h2] at this; linarith
    exact_mod_cast hnat
  have hγ_le_rβ : γ ≤ r * β := by
    dsimp only [γ, r, β]; rw [hm_eq_nk]
    have hcb' : (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast hcb
    have hmul : (c : ℝ) * (m : ℝ) * (N.choose (k - 1) : ℝ) ≤ (b : ℝ) * (k : ℝ) * (N.choose k : ℝ) := by
      calc (c : ℝ) * (m : ℝ) * (N.choose (k - 1) : ℝ)
          = (c : ℝ) * ((N.choose (k - 1) : ℝ) * (m : ℝ)) := by ring
        _ = (c : ℝ) * ((N.choose k : ℝ) * (k : ℝ)) := by rw [hratio_Nk]
        _ ≤ (b : ℝ) * ((N.choose k : ℝ) * (k : ℝ)) := mul_le_mul_of_nonneg_right hcb' (by positivity)
        _ = (b : ℝ) * (k : ℝ) * (N.choose k : ℝ) := by ring
    rw [div_mul_div_comm, div_le_div_iff₀ hCNk_pos (mul_pos hm_pos' hCNk1_pos)]
    linarith
  let oneR : EuclideanSpace ℝ (KSet N (k - 1)) := eInd (k := k - 1) ∅
  let oneT : EuclideanSpace ℝ (KSet N k) := eInd (k := k) ∅
  let uB0 := uB - β • oneR
  let vh0 := vh - γ • oneT
  have hsum_uB : ∑ R : KSet N (k - 1), uB.ofLp R = (b : ℝ) := by
    simp only [uB, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcardB]
  have hsum_vh : ∑ T : KSet N k, vh.ofLp T = (c : ℝ) := by
    simp only [vh, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcardH]
  have hmean_uB0 : ∑ R : KSet N (k - 1), uB0.ofLp R = 0 := by
    simp only [uB0, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      oneR, eInd, Finset.empty_subset, ↓reduceIte, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_kSets, nsmul_eq_mul, hsum_uB]
    have hβ_eq : β = (b : ℝ) / (N.choose (k - 1) : ℝ) := rfl
    rw [hβ_eq]; field_simp [hCNk1_pos.ne']; ring
  have hmean_vh0 : ∑ T : KSet N k, vh0.ofLp T = 0 := by
    simp only [vh0, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      oneT, eInd, Finset.empty_subset, ↓reduceIte, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_kSets, nsmul_eq_mul, hsum_vh]
    dsimp only [γ]; field_simp [hCNk_pos.ne']; ring
  have hnorm_uB0 : inner ℝ uB0 uB0 / (N.choose (k - 1) : ℝ) = β * (1 - β) := by
    have h1 : inner ℝ uB0 uB0 = (b : ℝ) - 2 * β * (b : ℝ) + β ^ 2 * (N.choose (k - 1) : ℝ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, uB0,
        WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, oneR, eInd,
        Finset.empty_subset, ↓reduceIte, mul_one]
      have hsq : ∀ R : KSet N (k - 1), (uB.ofLp R - β) * (uB.ofLp R - β) =
          uB.ofLp R - 2 * β * uB.ofLp R + β ^ 2 := fun R => by dsimp only [uB]; split_ifs <;> ring
      simp_rw [hsq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_uB,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_kSets, nsmul_eq_mul]
      ring
    rw [h1]
    have hβ_eq : β = (b : ℝ) / (N.choose (k - 1) : ℝ) := rfl
    rw [hβ_eq]; field_simp [hCNk1_pos.ne']; ring
  have hnorm_vh0 : inner ℝ vh0 vh0 / (N.choose k : ℝ) = γ * (1 - γ) := by
    have h1 : inner ℝ vh0 vh0 = (c : ℝ) - 2 * γ * (c : ℝ) + γ ^ 2 * (N.choose k : ℝ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, vh0,
        WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, oneT, eInd,
        Finset.empty_subset, ↓reduceIte, mul_one]
      have hsq : ∀ T : KSet N k, (vh.ofLp T - γ) * (vh.ofLp T - γ) =
          vh.ofLp T - 2 * γ * vh.ofLp T + γ ^ 2 := fun T => by dsimp only [vh]; split_ifs <;> ring
      simp_rw [hsq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_vh,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_kSets, nsmul_eq_mul]
      ring
    rw [h1]; dsimp only [γ]; field_simp [hCNk_pos.ne']; ring
  let opM := opK N k + ω • opU N k
  obtain ⟨hM_one, hmean_M⟩ := opM_const_and_mean hk hn ω
  have hinner_decomp : inner ℝ uB (opM vh) / (N.choose (k - 1) : ℝ) =
      (1 + ω) * β * γ + inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ) := by
    have huB_eq : uB = β • oneR + uB0 := by dsimp only [uB0]; abel
    have hvh_eq : vh = γ • oneT + vh0 := by dsimp only [vh0]; abel
    have h11 : inner ℝ oneR oneR = (N.choose (k - 1) : ℝ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, oneR, eInd,
        Finset.empty_subset, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, card_kSets, nsmul_eq_mul]
    have h1_uB0 : inner ℝ uB0 oneR = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, oneR, eInd] using hmean_uB0
    have h1_Mvh0 : inner ℝ oneR (opM vh0) = 0 := by
      have hm := hmean_M vh0 hmean_vh0
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, oneR, eInd, opM] using hm
    calc inner ℝ uB (opM vh) / (N.choose (k - 1) : ℝ)
        = inner ℝ (β • oneR + uB0) (γ • ((1 + ω) • oneR) + opM vh0) / (N.choose (k - 1) : ℝ) := by
            rw [huB_eq, hvh_eq, map_add, map_smul]; rw [show opM oneT = (1 + ω) • oneR from hM_one]
      _ = (β * (γ * (1 + ω)) * inner ℝ oneR oneR + inner ℝ uB0 (opM vh0)) / (N.choose (k - 1) : ℝ) := by
            rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
              inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
              h1_uB0, h1_Mvh0]
            simp only [conj_trivial]; ring
      _ = (1 + ω) * β * γ + inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ) := by
            rw [h11, add_div, mul_div_cancel_right₀ _ hCNk1_pos.ne']; ring
  have hinner_lb : β * (g_lb / (m.choose k : ℝ)) ≤ inner ℝ uB (opM vh) / (N.choose (k - 1) : ℝ) := by
    have hsum_lb : (b : ℝ) * (g_lb / (m.choose k : ℝ)) ≤ inner ℝ uB (opM vh) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, opM,
        LinearMap.add_apply, LinearMap.smul_apply, WithLp.ofLp_add, Pi.add_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      calc (b : ℝ) * (g_lb / (m.choose k : ℝ))
          = ∑ R : KSet N (k - 1), if isB R then g_lb / (m.choose k : ℝ) else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcardB]
        _ ≤ ∑ R : KSet N (k - 1), ((opK N k vh).ofLp R + ω * (opU N k vh).ofLp R) * uB.ofLp R := by
              refine Finset.sum_le_sum (fun R _ => ?_)
              dsimp only [uB]
              by_cases hR : isB R
              · rw [if_pos hR, if_pos hR, hUh_zero R hR, mul_zero, add_zero, mul_one]
                exact hKh_ge R hR
              · simp [hR]
    dsimp only [β]; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsum_lb (le_of_lt hCNk1_pos)
  have hM_norm_sq : inner ℝ (opM vh0) (opM vh0) / (N.choose (k - 1) : ℝ) ≤
      (r * (1 + r) / 2) ^ 2 * (inner ℝ vh0 vh0 / (N.choose k : ℝ)) :=
    opM_norm_sq_le hk hn vh0 hmean_vh0
  have hCS : (inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ)) ^ 2 ≤
      β * (1 - β) * ((r * (1 + r) / 2) ^ 2 * (γ * (1 - γ))) := by
    have h1 : (inner ℝ uB0 (opM vh0)) ^ 2 ≤ inner ℝ uB0 uB0 * inner ℝ (opM vh0) (opM vh0) := by
      have hnorm := abs_real_inner_le_norm uB0 (opM vh0)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hsq
      exact hsq
    have h2 : (inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ)) ^ 2 ≤
        (inner ℝ uB0 uB0 / (N.choose (k - 1) : ℝ)) *
        (inner ℝ (opM vh0) (opM vh0) / (N.choose (k - 1) : ℝ)) := by
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
    rw [hnorm_uB0] at h2
    have hβ_fac : 0 ≤ β * (1 - β) := mul_nonneg (le_of_lt hβ_pos) (by linarith)
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hβ_fac)
    rw [← hnorm_vh0]; exact hM_norm_sq
  have hgr_rel : g_lb / (m.choose k : ℝ) = r * gr := by
    dsimp only [r, gr]; rw [hm_eq_nk, ← hm_def]
    have hid : (m : ℝ) * ((m - 1).choose (k - 1) : ℝ) = (k : ℝ) * (m.choose k : ℝ) := by
      have hnat : m * (m - 1).choose (k - 1) = k * m.choose k := by
        have := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
        have h1 : m - 1 + 1 = m := by omega
        have h2 : k - 1 + 1 = k := by omega
        rw [h1, h2] at this; linarith
      exact_mod_cast hnat
    rw [div_mul_div_comm, div_eq_div_iff hCm_pos.ne' (mul_ne_zero hm_pos'.ne' hCm1_pos.ne')]
    calc g_lb * ((m : ℝ) * ((m - 1).choose (k - 1) : ℝ))
        = g_lb * ((k : ℝ) * (m.choose k : ℝ)) := by rw [hid]
      _ = (k : ℝ) * g_lb * (m.choose k : ℝ) := by ring
  have hlb_ip : β * (r * gr) ≤ (1 + r * (1 - r) / 2) * β * γ +
      inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ) := by
    rw [← hgr_rel, ← hinner_decomp]; exact hinner_lb
  exact prop_2_1_algebra r β γ gr (inner ℝ uB0 (opM vh0) / (N.choose (k - 1) : ℝ))
    hr_pos hr_le hβ_pos hβ_le1 hγ_nonneg hγ_le_rβ hlb_ip hCS

/-- Helper for Lemma 2.2: averaging a block `(SU, SM)` over `Perm (3k-2) × Perm 3` equals `|Gj j| / |Aj j|`. -/
lemma lemma_2_2_avg_block {k : ℕ} (hk : 2 ≤ k) (y : Fin (3 * k + 1) → ℝ)
    (j : ℕ) (_hj3 : j ≤ 3) (hjk : j ≤ k)
    (SU : Finset (Fin (3 * k - 2))) (SM : Finset (Fin 3))
    (hSU : SU.card = k - j) (hSM : SM.card = j) :
    let uEmb : Fin (3 * k - 2) ↪ Fin (3 * k + 1) :=
      ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let mEmb : Fin 3 ↪ Fin (3 * k + 1) :=
      ⟨fun i => ⟨3 * k - 2 + i.val, by have := i.isLt; omega⟩,
       fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let M : Finset (Fin (3 * k + 1)) := univ.filter (fun i => 3 * k - 2 ≤ i.val)
    let Aj := (kSets (3 * k + 1) k).filter (fun S => (S ∩ M).card = j)
    let Gj := (nonnegSets y k).filter (fun S => (S ∩ M).card = j)
    let G := Equiv.Perm (Fin (3 * k - 2)) × Equiv.Perm (Fin 3)
    (∑ g : G, if (SU.map (g.1.toEmbedding.trans uEmb) ∪ SM.map (g.2.toEmbedding.trans mEmb)) ∈ nonnegSets y k
      then (1 : ℝ) else 0) / (Fintype.card G : ℝ) =
    (Gj.card : ℝ) / (Aj.card : ℝ) := by
  classical
  intro uEmb mEmb M Aj Gj G
  let U : Finset (Fin (3 * k + 1)) := univ.filter (fun i => i.val < 3 * k - 2)
  have hUM_disj : Disjoint U M := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [U, M, Finset.mem_filter] at h1 h2; omega
  have hUM_union : U ∪ M = univ := by
    ext i; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hu_lt : ∀ i : Fin (3 * k - 2), (uEmb i).val < 3 * k - 2 := fun i => i.isLt
  have hm_ge : ∀ i : Fin 3, 3 * k - 2 ≤ (mEmb i).val := fun i => by
    change 3 * k - 2 ≤ 3 * k - 2 + i.val; omega
  let f (g : G) : Finset (Fin (3 * k + 1)) :=
    SU.map (g.1.toEmbedding.trans uEmb) ∪ SM.map (g.2.toEmbedding.trans mEmb)
  have hf_mem : ∀ g : G, f g ∈ Aj := by
    intro g
    have hdisj : Disjoint (SU.map (g.1.toEmbedding.trans uEmb)) (SM.map (g.2.toEmbedding.trans mEmb)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h1 h2
      obtain ⟨i1, _, rfl⟩ := h1; obtain ⟨i2, _, h2'⟩ := h2
      have hlt := hu_lt (g.1 i1); have hge := hm_ge (g.2 i2); rw [h2'] at hge; omega
    have hM_inter : f g ∩ M = SM.map (g.2.toEmbedding.trans mEmb) := by
      ext a; simp only [f, Finset.mem_inter, Finset.mem_union, Finset.mem_map,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, M, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i1, _, rfl⟩ | ⟨i2, hi2, rfl⟩, ha⟩
        · have := hu_lt (g.1 i1); omega
        · exact ⟨i2, hi2, rfl⟩
      · rintro ⟨i2, hi2, rfl⟩
        exact ⟨Or.inr ⟨i2, hi2, rfl⟩, hm_ge (g.2 i2)⟩
    simp only [Aj, kSets, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hSU, hSM]; omega
    · rw [hM_inter, Finset.card_map, hSM]
  let fib (T : Finset (Fin (3 * k + 1))) : Finset G := univ.filter (fun g => f g = T)
  have hfib_eq : ∀ T₁ ∈ Aj, ∀ T₂ ∈ Aj, (fib T₁).card = (fib T₂).card := by
    intro T₁ hT₁ T₂ hT₂
    let U1 : Finset (Fin (3 * k - 2)) := univ.filter (fun i => uEmb i ∈ T₁)
    let U2 : Finset (Fin (3 * k - 2)) := univ.filter (fun i => uEmb i ∈ T₂)
    let M1 : Finset (Fin 3) := univ.filter (fun i => mEmb i ∈ T₁)
    let M2 : Finset (Fin 3) := univ.filter (fun i => mEmb i ∈ T₂)
    have hT_split : ∀ T ∈ Aj,
        (univ.filter (fun i : Fin (3 * k - 2) => uEmb i ∈ T)).map uEmb ∪
        (univ.filter (fun i : Fin 3 => mEmb i ∈ T)).map mEmb = T ∧
        (univ.filter (fun i : Fin (3 * k - 2) => uEmb i ∈ T)).card = k - j ∧
        (univ.filter (fun i : Fin 3 => mEmb i ∈ T)).card = j := by
      intro T hT
      simp only [Aj, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hT
      have hMU : (univ.filter (fun i : Fin 3 => mEmb i ∈ T)).map mEmb = T ∩ M := by
        ext a; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, M]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨hi, hm_ge i⟩
        · rintro ⟨haT, haM⟩
          let idx : Fin 3 := ⟨a.val - (3 * k - 2), by have := a.isLt; omega⟩
          have heq : mEmb idx = a := Fin.ext (by change 3 * k - 2 + (a.val - (3 * k - 2)) = a.val; omega)
          exact ⟨idx, by rwa [heq], heq⟩
      have hUU : (univ.filter (fun i : Fin (3 * k - 2) => uEmb i ∈ T)).map uEmb = T ∩ U := by
        ext a; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, U]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨hi, hu_lt i⟩
        · rintro ⟨haT, haU⟩
          exact ⟨⟨a.val, haU⟩, haT, Fin.ext rfl⟩
      have hunion : T ∩ U ∪ T ∩ M = T := by
        rw [← Finset.inter_union_distrib_left, hUM_union, Finset.inter_univ]
      have hdisj : Disjoint (T ∩ U) (T ∩ M) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUM_disj
      have hcM : (univ.filter (fun i : Fin 3 => mEmb i ∈ T)).card = j := by
        rw [← Finset.card_map mEmb, hMU, hT.2]
      have hcU : (univ.filter (fun i : Fin (3 * k - 2) => uEmb i ∈ T)).card = k - j := by
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, hT.1.2, hT.2] at hsum
        rw [← Finset.card_map uEmb, hUU]; omega
      exact ⟨by rw [hUU, hMU, hunion], hcU, hcM⟩
    obtain ⟨hT1_eq, hU1_c, hM1_c⟩ := hT_split T₁ hT₁
    obtain ⟨hT2_eq, hU2_c, hM2_c⟩ := hT_split T₂ hT₂
    obtain ⟨πU, hπU⟩ := exists_perm_map_eq hU1_c hU2_c
    obtain ⟨πM, hπM⟩ := exists_perm_map_eq hM1_c hM2_c
    have hact : ∀ g : G, f g = T₁ ↔ f (πU * g.1, πM * g.2) = T₂ := by
      intro g
      have hmap_comp : ∀ (σ : Equiv.Perm (Fin (3 * k - 2))) (τ : Equiv.Perm (Fin 3)),
          f (σ, τ) = (SU.map σ.toEmbedding).map uEmb ∪ (SM.map τ.toEmbedding).map mEmb := by
        intro σ τ; simp [f, Finset.map_map]
      have hsep : ∀ (A₁ A₂ : Finset (Fin (3 * k - 2))) (B₁ B₂ : Finset (Fin 3)),
          A₁.map uEmb ∪ B₁.map mEmb = A₂.map uEmb ∪ B₂.map mEmb ↔ A₁ = A₂ ∧ B₁ = B₂ := by
        intro A₁ A₂ B₁ B₂
        constructor
        · intro heq
          have hA : A₁ = A₂ := by
            ext i
            have hi : uEmb i ∈ A₁.map uEmb ∪ B₁.map mEmb ↔ uEmb i ∈ A₂.map uEmb ∪ B₂.map mEmb := by rw [heq]
            have hnot : ∀ B : Finset (Fin 3), uEmb i ∉ B.map mEmb := by
              intro B hb; simp only [Finset.mem_map] at hb
              obtain ⟨j', _, hj'⟩ := hb; have := hu_lt i; have hge := hm_ge j'; rw [hj'] at hge; omega
            simpa [Finset.mem_union, hnot] using hi
          have hB : B₁ = B₂ := by
            ext i
            have hi : mEmb i ∈ A₁.map uEmb ∪ B₁.map mEmb ↔ mEmb i ∈ A₂.map uEmb ∪ B₂.map mEmb := by rw [heq]
            have hnot : ∀ A : Finset (Fin (3 * k - 2)), mEmb i ∉ A.map uEmb := by
              intro A ha; simp only [Finset.mem_map] at ha
              obtain ⟨j', _, hj'⟩ := ha; have := hm_ge i; have hlt := hu_lt j'; rw [hj'] at hlt; omega
            simpa [Finset.mem_union, hnot] using hi
          exact ⟨hA, hB⟩
        · rintro ⟨rfl, rfl⟩; rfl
      rw [hmap_comp, hmap_comp, ← hT1_eq, ← hT2_eq, hsep, hsep]
      have h1 : (SU.map (πU * g.1).toEmbedding = U2) ↔ (SU.map g.1.toEmbedding = U1) := by
        have hcomp : SU.map (πU * g.1).toEmbedding = (SU.map g.1.toEmbedding).map πU.toEmbedding := by
          rw [Finset.map_map]; rfl
        rw [hcomp]
        dsimp only [U2, U1]
        rw [← hπU]
        exact ⟨fun h => Finset.map_injective πU.toEmbedding h, fun h => by rw [h]⟩
      have h2 : (SM.map (πM * g.2).toEmbedding = M2) ↔ (SM.map g.2.toEmbedding = M1) := by
        have hcomp : SM.map (πM * g.2).toEmbedding = (SM.map g.2.toEmbedding).map πM.toEmbedding := by
          rw [Finset.map_map]; rfl
        rw [hcomp]
        dsimp only [M2, M1]
        rw [← hπM]
        exact ⟨fun h => Finset.map_injective πM.toEmbedding h, fun h => by rw [h]⟩
      rw [h1, h2]
    refine Finset.card_bij (fun g _ => (πU * g.1, πM * g.2)) ?_ ?_ ?_
    · intro g hg
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact (hact g).mp hg
    · intro g₁ _ g₂ _ heq
      ext1
      · exact mul_left_cancel (congrArg Prod.fst heq)
      · exact mul_left_cancel (congrArg Prod.snd heq)
    · intro g hg
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨(πU⁻¹ * g.1, πM⁻¹ * g.2), ?_, by ext1 <;> simp⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hact]; simpa using hg
  let T0 : Finset (Fin (3 * k + 1)) := f (1, 1)
  have hT0 : T0 ∈ Aj := hf_mem (1, 1)
  have hG_eq : (Fintype.card G : ℝ) = (Aj.card : ℝ) * ((fib T0).card : ℝ) := by
    have hnat : Fintype.card G = Aj.card * (fib T0).card := by
      calc Fintype.card G = (univ : Finset G).card := rfl
        _ = ∑ T ∈ Aj, (fib T).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext g; simp only [Finset.mem_univ, Finset.mem_biUnion, fib,
                Finset.mem_filter, true_and, true_iff]
              exact ⟨f g, hf_mem g, rfl⟩
            · intro T₁ _ T₂ _ hne
              change Disjoint (fib T₁) (fib T₂)
              rw [Finset.disjoint_left]; intro g h1 h2
              simp only [fib, Finset.mem_filter] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
        _ = ∑ _T ∈ Aj, (fib T0).card := Finset.sum_congr rfl (fun T hT => hfib_eq T hT T0 hT0)
        _ = Aj.card * (fib T0).card := by simp
    exact_mod_cast hnat
  have hnum_eq : ∑ g : G, (if f g ∈ nonnegSets y k then (1 : ℝ) else 0) =
      (Gj.card : ℝ) * ((fib T0).card : ℝ) := by
    have hnat : (univ.filter (fun g : G => f g ∈ nonnegSets y k)).card = Gj.card * (fib T0).card := by
      calc (univ.filter (fun g : G => f g ∈ nonnegSets y k)).card
          = ∑ T ∈ Gj, (fib T).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext g
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fib, Gj]
                constructor
                · intro hgood
                  exact ⟨f g, ⟨hgood, (Finset.mem_filter.mp (hf_mem g)).2⟩, rfl⟩
                · rintro ⟨T, ⟨hTgood, _⟩, rfl⟩; exact hTgood
              · intro T₁ _ T₂ _ hne
                change Disjoint (fib T₁) (fib T₂)
                rw [Finset.disjoint_left]; intro g h1 h2
                simp only [fib, Finset.mem_filter] at h1 h2
                exact hne (h1.2.symm.trans h2.2)
        _ = ∑ _T ∈ Gj, (fib T0).card := by
              refine Finset.sum_congr rfl (fun T hT => ?_)
              have hTAj : T ∈ Aj := by
                simp only [Gj, nonnegSets, Aj, Finset.mem_filter] at hT ⊢
                exact ⟨hT.1.1, hT.2⟩
              exact hfib_eq T hTAj T0 hT0
        _ = Gj.card * (fib T0).card := by simp
    calc ∑ g : G, (if f g ∈ nonnegSets y k then (1 : ℝ) else 0)
        = ((univ.filter (fun g : G => f g ∈ nonnegSets y k)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (Gj.card : ℝ) * ((fib T0).card : ℝ) := by exact_mod_cast hnat
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨(1, 1)⟩; exact_mod_cast this
  have hfib_pos : ((fib T0).card : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hG_eq; linarith
  rw [hnum_eq, hG_eq, mul_div_mul_right _ _ hfib_pos]

/-- Generic 3-block partition inequality for Lemma 2.2: given a partition of `Fin (3k-2)` into
`(SU0, SU1, SU2)` and of `{0, 1} ⊆ Fin 3` into `(SM0, SM1, SM2)` such that `|SU_i| + |SM_i| = k`,
if every marked weight is negative and `∑ y ≥ 0`, then `p_{|SM0|} + p_{|SM1|} + p_{|SM2|} ≥ 1`. -/
lemma lemma_2_2_part_ineq {k : ℕ} (hk : 2 ≤ k) (y : Fin (3 * k + 1) → ℝ)
    (hy_sum : 0 ≤ ∑ i, y i)
    (hM_neg : ∀ i : Fin (3 * k + 1), 3 * k - 2 ≤ i.val → y i < 0)
    (j0 j1 j2 : ℕ) (hj0 : j0 ≤ 3) (hj1 : j1 ≤ 3) (hj2 : j2 ≤ 3)
    (hj0k : j0 ≤ k) (hj1k : j1 ≤ k) (hj2k : j2 ≤ k)
    (SU0 SU1 SU2 : Finset (Fin (3 * k - 2)))
    (SM0 SM1 SM2 : Finset (Fin 3))
    (hSU0 : SU0.card = k - j0) (hSU1 : SU1.card = k - j1) (hSU2 : SU2.card = k - j2)
    (hSM0 : SM0.card = j0) (hSM1 : SM1.card = j1) (hSM2 : SM2.card = j2)
    (hdU01 : Disjoint SU0 SU1) (hdU02 : Disjoint SU0 SU2) (hdU12 : Disjoint SU1 SU2)
    (huU : SU0 ∪ SU1 ∪ SU2 = univ)
    (hdM01 : Disjoint SM0 SM1) (hdM02 : Disjoint SM0 SM2) (hdM12 : Disjoint SM1 SM2)
    (huM : SM0 ∪ SM1 ∪ SM2 = (univ : Finset (Fin 3)).erase ⟨2, by decide⟩) :
    let M : Finset (Fin (3 * k + 1)) := univ.filter (fun i => 3 * k - 2 ≤ i.val)
    let p (j : ℕ) : ℝ :=
      (((nonnegSets y k).filter (fun S => (S ∩ M).card = j)).card : ℝ) /
      (((kSets (3 * k + 1) k).filter (fun S => (S ∩ M).card = j)).card : ℝ)
    1 ≤ p j0 + p j1 + p j2 := by
  classical
  intro M p
  let uEmb : Fin (3 * k - 2) ↪ Fin (3 * k + 1) :=
    ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let mEmb : Fin 3 ↪ Fin (3 * k + 1) :=
    ⟨fun i => ⟨3 * k - 2 + i.val, by have := i.isLt; omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hu_lt : ∀ i : Fin (3 * k - 2), (uEmb i).val < 3 * k - 2 := fun i => i.isLt
  have hm_ge : ∀ i : Fin 3, 3 * k - 2 ≤ (mEmb i).val := fun i => by
    change 3 * k - 2 ≤ 3 * k - 2 + i.val; omega
  let G := Equiv.Perm (Fin (3 * k - 2)) × Equiv.Perm (Fin 3)
  let mkB (SU : Finset (Fin (3 * k - 2))) (SM : Finset (Fin 3)) (g : G) : Finset (Fin (3 * k + 1)) :=
    SU.map (g.1.toEmbedding.trans uEmb) ∪ SM.map (g.2.toEmbedding.trans mEmb)
  have hmk_disj : ∀ (SUa SUb : Finset (Fin (3 * k - 2))) (SMa SMb : Finset (Fin 3)) (g : G),
      Disjoint SUa SUb → Disjoint SMa SMb → Disjoint (mkB SUa SMa g) (mkB SUb SMb g) := by
    intro SUa SUb SMa SMb g hdU hdM
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [mkB, Finset.mem_union, Finset.mem_map, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding] at h1 h2
    rcases h1 with ⟨i1, hi1, rfl⟩ | ⟨j1, hj1, rfl⟩
    · rcases h2 with ⟨i2, hi2, heq⟩ | ⟨j2, _, heq⟩
      · exact Finset.disjoint_left.mp hdU hi1 (g.1.injective (uEmb.injective heq) ▸ hi2)
      · have := hu_lt (g.1 i1); have hge := hm_ge (g.2 j2); rw [heq] at hge; omega
    · rcases h2 with ⟨i2, _, heq⟩ | ⟨j2, hj2, heq⟩
      · have := hm_ge (g.2 j1); have hlt := hu_lt (g.1 i2); rw [heq] at hlt; omega
      · exact Finset.disjoint_left.mp hdM hj1 (g.2.injective (mEmb.injective heq) ▸ hj2)
  have hmk_card : ∀ (SU : Finset (Fin (3 * k - 2))) (SM : Finset (Fin 3)) (j : ℕ) (g : G),
      j ≤ k → SU.card = k - j → SM.card = j → (mkB SU SM g).card = k := by
    intro SU SM j g hjk hU hM
    have hd : Disjoint (SU.map (g.1.toEmbedding.trans uEmb)) (SM.map (g.2.toEmbedding.trans mEmb)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h1 h2
      obtain ⟨i, _, rfl⟩ := h1; obtain ⟨l, _, heq⟩ := h2
      have := hu_lt (g.1 i); have hge := hm_ge (g.2 l); rw [heq] at hge; omega
    rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map, hU, hM]; omega
  let B0 := mkB SU0 SM0
  let B1 := mkB SU1 SM1
  let B2 := mkB SU2 SM2
  have hgood_g : ∀ g : G, (1 : ℝ) ≤
      (if B0 g ∈ nonnegSets y k then 1 else 0) +
      (if B1 g ∈ nonnegSets y k then 1 else 0) +
      (if B2 g ∈ nonnegSets y k then 1 else 0) := by
    intro g
    let del := mEmb (g.2 ⟨2, by decide⟩)
    have hdel_neg : y del < 0 := hM_neg del (hm_ge _)
    have hd01 := hmk_disj SU0 SU1 SM0 SM1 g hdU01 hdM01
    have hd02 := hmk_disj SU0 SU2 SM0 SM2 g hdU02 hdM02
    have hd12 := hmk_disj SU1 SU2 SM1 SM2 g hdU12 hdM12
    have hunion : B0 g ∪ B1 g ∪ B2 g = (univ : Finset (Fin (3 * k + 1))).erase del := by
      ext a
      have hU_mem : ∀ x : Fin (3 * k - 2), x ∈ SU0 ∨ x ∈ SU1 ∨ x ∈ SU2 := fun x => by
        have hx : x ∈ SU0 ∪ SU1 ∪ SU2 := huU.symm ▸ Finset.mem_univ x
        simp only [Finset.mem_union] at hx; tauto
      have hM_mem : ∀ x : Fin 3, x ∈ SM0 ∨ x ∈ SM1 ∨ x ∈ SM2 ↔ x ≠ ⟨2, by decide⟩ := fun x => by
        have hx : x ∈ SM0 ∪ SM1 ∪ SM2 ↔ x ∈ (univ : Finset (Fin 3)).erase ⟨2, by decide⟩ := by rw [huM]
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true] at hx; tauto
      simp only [B0, B1, B2, mkB, Finset.mem_union, Finset.mem_map, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h
        have hcases : (∃ i : Fin (3 * k - 2), uEmb (g.1 i) = a) ∨
            (∃ l : Fin 3, (l ∈ SM0 ∨ l ∈ SM1 ∨ l ∈ SM2) ∧ mEmb (g.2 l) = a) := by
          rcases h with ((⟨i, _, rfl⟩ | ⟨l, hl, rfl⟩) | (⟨i, _, rfl⟩ | ⟨l, hl, rfl⟩)) | (⟨i, _, rfl⟩ | ⟨l, hl, rfl⟩)
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨l, Or.inl hl, rfl⟩
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨l, Or.inr (Or.inl hl), rfl⟩
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨l, Or.inr (Or.inr hl), rfl⟩
        rcases hcases with ⟨i, rfl⟩ | ⟨l, hl, rfl⟩
        · intro heq; have h1 := hu_lt (g.1 i); have h2 := hm_ge (g.2 ⟨2, by decide⟩)
          have h3 : (uEmb (g.1 i)).val = (mEmb (g.2 ⟨2, by decide⟩)).val := congrArg Fin.val heq
          omega
        · intro heq; exact (hM_mem l).mp hl (g.2.injective (mEmb.injective heq))
      · intro hne
        by_cases ha : a.val < 3 * k - 2
        · let i := g.1.symm ⟨a.val, ha⟩
          have ha_eq : uEmb (g.1 i) = a := by
            apply Fin.ext; change (g.1 i).val = a.val; simp [i]
          rcases hU_mem i with h0 | h1 | h2
          · exact Or.inl (Or.inl (Or.inl ⟨i, h0, ha_eq⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨i, h1, ha_eq⟩))
          · exact Or.inr (Or.inl ⟨i, h2, ha_eq⟩)
        · let l := g.2.symm ⟨a.val - (3 * k - 2), by have := a.isLt; omega⟩
          have ha_eq : mEmb (g.2 l) = a := by
            apply Fin.ext; change 3 * k - 2 + (g.2 l).val = a.val; simp [l]; omega
          have hl_ne : l ≠ ⟨2, by decide⟩ := fun h => hne (by rw [← ha_eq, h])
          rcases (hM_mem l).mpr hl_ne with h0 | h1 | h2
          · exact Or.inl (Or.inl (Or.inr ⟨l, h0, ha_eq⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨l, h1, ha_eq⟩))
          · exact Or.inr (Or.inr ⟨l, h2, ha_eq⟩)
    have hsum_pos : 0 < ssum y (B0 g) + ssum y (B1 g) + ssum y (B2 g) := by
      have hsum_eq : ssum y (B0 g) + ssum y (B1 g) + ssum y (B2 g) = ∑ i, y i - y del := by
        simp only [ssum]
        rw [← Finset.sum_union hd01,
          ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), hunion]
        linarith [Finset.add_sum_erase univ y (Finset.mem_univ del)]
      linarith
    have hc0 := hmk_card SU0 SM0 j0 g hj0k hSU0 hSM0
    have hc1 := hmk_card SU1 SM1 j1 g hj1k hSU1 hSM1
    have hc2 := hmk_card SU2 SM2 j2 g hj2k hSU2 hSM2
    by_cases h0 : 0 ≤ ssum y (B0 g)
    · have hm : B0 g ∈ nonnegSets y k := by
        rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, hc0⟩, h0⟩
      rw [if_pos hm]; split_ifs <;> linarith
    · by_cases h1 : 0 ≤ ssum y (B1 g)
      · have hm : B1 g ∈ nonnegSets y k := by
          rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, hc1⟩, h1⟩
        rw [if_pos hm]; split_ifs <;> linarith
      · have h2 : 0 ≤ ssum y (B2 g) := by linarith
        have hm : B2 g ∈ nonnegSets y k := by
          rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, hc2⟩, h2⟩
        rw [if_pos hm]; split_ifs <;> linarith
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨(1, 1)⟩; exact_mod_cast this
  have havg_sum : 1 ≤
      (∑ g : G, if B0 g ∈ nonnegSets y k then (1 : ℝ) else 0) / (Fintype.card G : ℝ) +
      (∑ g : G, if B1 g ∈ nonnegSets y k then (1 : ℝ) else 0) / (Fintype.card G : ℝ) +
      (∑ g : G, if B2 g ∈ nonnegSets y k then (1 : ℝ) else 0) / (Fintype.card G : ℝ) := by
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      le_div_iff₀ hG_pos, one_mul]
    calc (Fintype.card G : ℝ) = ∑ _g : G, (1 : ℝ) := by simp
      _ ≤ ∑ g : G, ((if B0 g ∈ nonnegSets y k then 1 else 0) +
          (if B1 g ∈ nonnegSets y k then 1 else 0) +
          (if B2 g ∈ nonnegSets y k then 1 else 0)) := Finset.sum_le_sum (fun g _ => hgood_g g)
  rw [lemma_2_2_avg_block hk y j0 hj0 hj0k SU0 SM0 hSU0 hSM0,
      lemma_2_2_avg_block hk y j1 hj1 hj1k SU1 SM1 hSU1 hSM1,
      lemma_2_2_avg_block hk y j2 hj2 hj2k SU2 SM2 hSU2 hSM2] at havg_sum
  exact havg_sum

/-- Strengthened Lemma 2.2: for all `k ≥ 2`,
`4 * (2k - 1) * |G| ≥ (7k - 2) * C(3k - 2, k)` for any `3k + 1` real weights with nonnegative sum! -/
lemma lemma_2_2_strong {k : ℕ} (hk : 2 ≤ k) (x : Fin (3 * k + 1) → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (7 * k - 2) * (3 * k - 2).choose k ≤ 4 * (2 * k - 1) * (nonnegSets x k).card := by
  classical
  obtain ⟨e, he⟩ := exists_antitone_perm x
  rw [← nonnegSets_card_comp_equiv x e]
  set y := x ∘ e
  have hy_sum : 0 ≤ ∑ i, y i := by
    have : ∑ i, y i = ∑ i, x i := Fintype.sum_equiv e _ _ (fun _ => rfl)
    linarith
  have hy_anti : Antitone y := he
  let U : Finset (Fin (3 * k + 1)) := univ.filter (fun i => i.val < 3 * k - 2)
  let M : Finset (Fin (3 * k + 1)) := univ.filter (fun i => 3 * k - 2 ≤ i.val)
  have hU_card : U.card = 3 * k - 2 := by
    have hbij : (univ : Finset (Fin (3 * k - 2))).card = U.card := by
      refine Finset.card_bij (fun i _ => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_
      · intro i _; simp [U, i.isLt]
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b hb; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨⟨b.val, hb⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hUM_disj : Disjoint U M := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [U, M, Finset.mem_filter] at h1 h2; omega
  have hUM_union : U ∪ M = univ := by
    ext i; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hM_card : M.card = 3 := by
    have := Finset.card_union_of_disjoint hUM_disj
    rw [hUM_union, Finset.card_univ, Fintype.card_fin, hU_card] at this; omega
  by_cases hall : ∀ S ∈ U.powersetCard k, 0 ≤ ssum y S
  · have hsub : U.powersetCard k ⊆ nonnegSets y k := by
      intro S hS
      rw [nonnegSets, kSets, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hS).2⟩, hall S hS⟩
    have h1 : (3 * k - 2).choose k ≤ (nonnegSets y k).card := by
      rw [← hU_card, ← Finset.card_powersetCard]; exact Finset.card_le_card hsub
    exact Nat.mul_le_mul (by omega : 7 * k - 2 ≤ 4 * (2 * k - 1)) h1
  push Not at hall
  obtain ⟨S0, hS0_mem, hS0_neg⟩ := hall
  have hM_neg : ∀ m : Fin (3 * k + 1), 3 * k - 2 ≤ m.val → y m < 0 := by
    intro m hm
    have hle_all : ∀ s ∈ S0, y m ≤ y s := by
      intro s hs
      have hsU := (Finset.mem_powersetCard.mp hS0_mem).1 hs
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hsU
      exact hy_anti (show s ≤ m by change s.val ≤ m.val; omega)
    have hsum_le : (k : ℝ) * y m ≤ ssum y S0 := by
      calc (k : ℝ) * y m = ∑ _s ∈ S0, y m := by
            rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS0_mem).2, nsmul_eq_mul]
        _ ≤ ∑ s ∈ S0, y s := Finset.sum_le_sum hle_all
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    nlinarith
  let Aj (j : ℕ) := (kSets (3 * k + 1) k).filter (fun S => (S ∩ M).card = j)
  let Gj (j : ℕ) := (nonnegSets y k).filter (fun S => (S ∩ M).card = j)
  have hAj_card : ∀ j, j ≤ 3 → j ≤ k → (Aj j).card = (3).choose j * (3 * k - 2).choose (k - j) := by
    intro j _ hjk
    have hbij : (Aj j).card = (M.powersetCard j ×ˢ U.powersetCard (k - j)).card := by
      refine Finset.card_bij (fun S _ => (S ∩ M, S ∩ U)) ?_ ?_ ?_
      · intro S hS
        simp only [Aj, kSets, Finset.mem_filter, Finset.mem_powersetCard] at hS
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        refine ⟨⟨Finset.inter_subset_right, hS.2⟩, ⟨Finset.inter_subset_right, ?_⟩⟩
        have hunion : S ∩ U ∪ S ∩ M = S := by
          rw [← Finset.inter_union_distrib_left, hUM_union, Finset.inter_univ]
        have hdisj : Disjoint (S ∩ U) (S ∩ M) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUM_disj
        have hsum := Finset.card_union_of_disjoint hdisj
        have hSc : S.card = k := hS.1.2
        have hSMc : (S ∩ M).card = j := hS.2
        rw [hunion, hSc, hSMc] at hsum
        dsimp only; omega
      · intro S₁ _ S₂ _ heq
        have h1 : S₁ ∩ M = S₂ ∩ M := congrArg Prod.fst heq
        have h2 : S₁ ∩ U = S₂ ∩ U := congrArg Prod.snd heq
        have hu1 : S₁ ∩ U ∪ S₁ ∩ M = S₁ := by
          rw [← Finset.inter_union_distrib_left, hUM_union, Finset.inter_univ]
        have hu2 : S₂ ∩ U ∪ S₂ ∩ M = S₂ := by
          rw [← Finset.inter_union_distrib_left, hUM_union, Finset.inter_univ]
        rw [← hu1, ← hu2, h1, h2]
      · rintro ⟨B, C⟩ hBC
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hBC
        have hdisj : Disjoint B C := Disjoint.mono hBC.1.1 hBC.2.1 hUM_disj.symm
        have hBM : (B ∪ C) ∩ M = B := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hBC.1.1,
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hBC.2.1 hUM_disj),
            Finset.union_empty]
        have hCU : (B ∪ C) ∩ U = C := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hBC.2.1,
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hBC.1.1 hUM_disj.symm),
            Finset.empty_union]
        refine ⟨B ∪ C, ?_, by exact Prod.ext hBM hCU⟩
        simp only [Aj, kSets, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [hBM, hBC.1.2]⟩
        rw [Finset.card_union_of_disjoint hdisj, hBC.1.2, hBC.2.2]; omega
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hM_card, hU_card]
  have hcard_int : ∀ a b : ℕ, a ≤ b → b ≤ 3 * k - 2 →
      ((univ : Finset (Fin (3 * k - 2))).filter (fun i => a ≤ i.val ∧ i.val < b)).card = b - a := by
    intro a b hab hb
    have hbij : (univ : Finset (Fin (b - a))).card =
        ((univ : Finset (Fin (3 * k - 2))).filter (fun i => a ≤ i.val ∧ i.val < b)).card := by
      refine Finset.card_bij (fun i _ => ⟨a + i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.isLt; omega
      · intro a₁ _ a₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro b' hb'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        exact ⟨⟨b'.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  let p0 : ℝ := ((Gj 0).card : ℝ) / ((Aj 0).card : ℝ)
  let p1 : ℝ := ((Gj 1).card : ℝ) / ((Aj 1).card : ℝ)
  let p2 : ℝ := ((Gj 2).card : ℝ) / ((Aj 2).card : ℝ)
  have hineq1 : 1 ≤ p0 + 2 * p1 := by
    let SU0 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => 0 ≤ i.val ∧ i.val < k)
    let SU1 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => k ≤ i.val ∧ i.val < 2 * k - 1)
    let SU2 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => 2 * k - 1 ≤ i.val ∧ i.val < 3 * k - 2)
    let SM1 : Finset (Fin 3) := {⟨0, by decide⟩}
    let SM2 : Finset (Fin 3) := {⟨1, by decide⟩}
    have h := lemma_2_2_part_ineq hk y hy_sum hM_neg 0 1 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) SU0 SU1 SU2 ∅ SM1 SM2
      (by rw [hcard_int 0 k (by omega) (by omega)])
      (by rw [hcard_int k (2 * k - 1) (by omega) (by omega)]; omega)
      (by rw [hcard_int (2 * k - 1) (3 * k - 2) (by omega) le_rfl]; omega)
      (by simp) (by simp [SM1]) (by simp [SM2])
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU0, SU1, Finset.mem_filter] at h1 h2; omega)
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU0, SU2, Finset.mem_filter] at h1 h2; omega)
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU1, SU2, Finset.mem_filter] at h1 h2; omega)
      (by ext i; simp only [SU0, SU1, SU2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; have := i.isLt; omega)
      (by simp) (by simp) (by decide)
      (by decide)
    linarith
  have hineq2 : 1 ≤ 2 * p0 + p2 := by
    let SU0 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => 0 ≤ i.val ∧ i.val < k)
    let SU1 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => k ≤ i.val ∧ i.val < 2 * k)
    let SU2 := (univ : Finset (Fin (3 * k - 2))).filter (fun i => 2 * k ≤ i.val ∧ i.val < 3 * k - 2)
    let SM2 : Finset (Fin 3) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    have h := lemma_2_2_part_ineq hk y hy_sum hM_neg 0 0 2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) SU0 SU1 SU2 ∅ ∅ SM2
      (by rw [hcard_int 0 k (by omega) (by omega)])
      (by rw [hcard_int k (2 * k) (by omega) (by omega)]; omega)
      (by rw [hcard_int (2 * k) (3 * k - 2) (by omega) le_rfl]; omega)
      (by simp) (by simp) (by decide)
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU0, SU1, Finset.mem_filter] at h1 h2; omega)
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU0, SU2, Finset.mem_filter] at h1 h2; omega)
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [SU1, SU2, Finset.mem_filter] at h1 h2; omega)
      (by ext i; simp only [SU0, SU1, SU2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; have := i.isLt; omega)
      (by simp) (by simp) (by simp)
      (by decide)
    linarith
  have hG_ge : (Gj 0).card + (Gj 1).card + (Gj 2).card ≤ (nonnegSets y k).card := by
    have hd01 : Disjoint (Gj 0) (Gj 1) := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [Gj, Finset.mem_filter] at h1 h2; omega
    have hd02 : Disjoint (Gj 0) (Gj 2) := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [Gj, Finset.mem_filter] at h1 h2; omega
    have hd12 : Disjoint (Gj 1) (Gj 2) := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [Gj, Finset.mem_filter] at h1 h2; omega
    have hsub : Gj 0 ∪ Gj 1 ∪ Gj 2 ⊆ nonnegSets y k :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01] at hcard
    exact hcard
  have hA0 : (Aj 0).card = (3 * k - 2).choose k := by simpa using hAj_card 0 (by omega) (by omega)
  have hA1 : (Aj 1).card = 3 * (3 * k - 2).choose (k - 1) := by simpa using hAj_card 1 (by omega) (by omega)
  have hA2 : (Aj 2).card = 3 * (3 * k - 2).choose (k - 2) := by simpa using hAj_card 2 (by omega) (by omega)
  have hA0_pos : (0 : ℝ) < ((3 * k - 2).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 3 * k - 2)
  have hA1_pos : (0 : ℝ) < ((Aj 1).card : ℝ) := by
    rw [hA1]; exact_mod_cast Nat.mul_pos (by omega) (Nat.choose_pos (by omega : k - 1 ≤ 3 * k - 2))
  have hA2_pos : (0 : ℝ) < ((Aj 2).card : ℝ) := by
    rw [hA2]; exact_mod_cast Nat.mul_pos (by omega) (Nat.choose_pos (by omega : k - 2 ≤ 3 * k - 2))
  have hnat1 : (2 * k - 1) * (3 * k - 2).choose (k - 1) = k * (3 * k - 2).choose k := by
    have := Nat.choose_succ_right_eq (3 * k - 2) (k - 1)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : 3 * k - 2 - (k - 1) = 2 * k - 1 := by omega
    rw [h1, h2] at this; linarith
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith only [hk2_r]
  have hratio1 : ((Aj 1).card : ℝ) / ((Aj 0).card : ℝ) = (3 * (k : ℝ)) / (2 * (k : ℝ) - 1) := by
    rw [hA0, hA1]
    have hc : ((2 * k - 1 : ℕ) : ℝ) * ((3 * k - 2).choose (k - 1) : ℝ) =
        (k : ℝ) * ((3 * k - 2).choose k : ℝ) := by exact_mod_cast hnat1
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hc
    rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_div_iff hA0_pos.ne' h2k1_pos.ne']
    calc (3 : ℝ) * ((3 * k - 2).choose (k - 1) : ℝ) * (2 * (k : ℝ) - 1)
        = 3 * ((2 * (k : ℝ) - 1) * ((3 * k - 2).choose (k - 1) : ℝ)) := by ring
      _ = 3 * ((k : ℝ) * ((3 * k - 2).choose k : ℝ)) := by rw [hc]
      _ = 3 * (k : ℝ) * ((3 * k - 2).choose k : ℝ) := by ring
  have hratio2 : (1 : ℝ) / 2 ≤ ((Aj 2).card : ℝ) / ((Aj 0).card : ℝ) := by
    rw [hA0, hA2]
    have hnat2 : (2 * k) * (3 * k - 2).choose (k - 2) = (k - 1) * (3 * k - 2).choose (k - 1) := by
      have := Nat.choose_succ_right_eq (3 * k - 2) (k - 2)
      have h1 : k - 2 + 1 = k - 1 := by omega
      have h2 : 3 * k - 2 - (k - 2) = 2 * k := by omega
      rw [h1, h2] at this; linarith
    have hnat_fin : (3 * k - 2).choose k ≤ 2 * (3 * (3 * k - 2).choose (k - 2)) := by
      have hmul : (2 * k) * (2 * k - 1) * (3 * k - 2).choose k ≤
          (2 * k) * (2 * k - 1) * (2 * (3 * (3 * k - 2).choose (k - 2))) := by
        have hL : (2 * k) * (2 * k - 1) * (2 * (3 * (3 * k - 2).choose (k - 2))) =
            6 * (k - 1) * k * (3 * k - 2).choose k := by
          calc (2 * k) * (2 * k - 1) * (2 * (3 * (3 * k - 2).choose (k - 2)))
              = 6 * (2 * k - 1) * (2 * k * (3 * k - 2).choose (k - 2)) := by ring
            _ = 6 * (2 * k - 1) * ((k - 1) * (3 * k - 2).choose (k - 1)) := by rw [hnat2]
            _ = 6 * (k - 1) * ((2 * k - 1) * (3 * k - 2).choose (k - 1)) := by ring
            _ = 6 * (k - 1) * (k * (3 * k - 2).choose k) := by rw [hnat1]
            _ = 6 * (k - 1) * k * (3 * k - 2).choose k := by ring
        rw [hL]
        have hk1 : (k - 1) + 1 = k := by omega
        have h2k1 : (2 * k - 1) + 1 = 2 * k := by omega
        exact Nat.mul_le_mul_right _ (by nlinarith only [hk, hk1, h2k1])
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))
    have hr : ((3 * k - 2).choose k : ℝ) ≤ 2 * (3 * ((3 * k - 2).choose (k - 2) : ℝ)) := by
      exact_mod_cast hnat_fin
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hA0_pos]
    linarith only [hr]
  have hp2_nn : 0 ≤ p2 := by dsimp only [p2]; positivity
  have hcomb_real : ((7 * (k : ℝ) - 2) / (4 * (2 * (k : ℝ) - 1))) ≤
      ((nonnegSets y k).card : ℝ) / ((3 * k - 2).choose k : ℝ) := by
    have hsum_G : p0 + ((Aj 1).card : ℝ) / ((Aj 0).card : ℝ) * p1 +
        ((Aj 2).card : ℝ) / ((Aj 0).card : ℝ) * p2 ≤
        ((nonnegSets y k).card : ℝ) / ((3 * k - 2).choose k : ℝ) := by
      have h1 : p0 + ((Aj 1).card : ℝ) / ((Aj 0).card : ℝ) * p1 +
          ((Aj 2).card : ℝ) / ((Aj 0).card : ℝ) * p2 =
          (((Gj 0).card : ℝ) + ((Gj 1).card : ℝ) + ((Gj 2).card : ℝ)) / ((3 * k - 2).choose k : ℝ) := by
        dsimp only [p0, p1, p2]; rw [hA0] at *
        field_simp [hA0_pos.ne', hA1_pos.ne', hA2_pos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hG_ge) (le_of_lt hA0_pos)
    rw [hratio1] at hsum_G
    let a : ℝ := 3 * (k : ℝ) / (2 * (2 * (k : ℝ) - 1))
    let b : ℝ := ((k : ℝ) - 2) / (4 * (2 * (k : ℝ) - 1))
    have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
    have hb_nn : 0 ≤ b := by
      dsimp only [b]; exact div_nonneg (by linarith only [hk2_r]) (by positivity)
    have hab : a + b = (7 * (k : ℝ) - 2) / (4 * (2 * (k : ℝ) - 1)) := by
      dsimp only [a, b]; field_simp [h2k1_pos.ne']; ring
    have hc0 : a + 2 * b = 1 := by
      dsimp only [a, b]
      have hne2 : 2 * (2 * (k : ℝ) - 1) ≠ 0 := by positivity
      have hne4 : 4 * (2 * (k : ℝ) - 1) ≠ 0 := by positivity
      rw [mul_div_assoc', div_add_div _ _ hne2 hne4, div_eq_one_iff_eq (mul_ne_zero hne2 hne4)]
      ring
    have hc1 : 2 * a = 3 * (k : ℝ) / (2 * (k : ℝ) - 1) := by dsimp only [a]; field_simp [h2k1_pos.ne']
    have hc2 : b ≤ 1 / 2 := by
      dsimp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith only [hk2_r]
    have hstep1 : a + b ≤ a * (p0 + 2 * p1) + b * (2 * p0 + p2) := by
      nlinarith only [ha_nn, hb_nn, hineq1, hineq2]
    have hlin : a * (p0 + 2 * p1) + b * (2 * p0 + p2) =
        (a + 2 * b) * p0 + (2 * a) * p1 + b * p2 := by ring
    rw [hlin, hc0, hc1, one_mul] at hstep1
    have hp2_le : b * p2 ≤ ((Aj 2).card : ℝ) / ((Aj 0).card : ℝ) * p2 :=
      mul_le_mul_of_nonneg_right (hc2.trans hratio2) hp2_nn
    linarith only [hab, hstep1, hp2_le, hsum_G]
  have hfin_r : (7 * (k : ℝ) - 2) * ((3 * k - 2).choose k : ℝ) ≤
      4 * (2 * (k : ℝ) - 1) * ((nonnegSets y k).card : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hA0_pos] at hcomb_real; linarith only [hcomb_real]
  have hc7 : ((7 * k - 2 : ℕ) : ℝ) = 7 * (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 7 * k), Nat.cast_mul]; norm_num
  have hc2 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul]; norm_num
  have hfin_cast : (((7 * k - 2) * (3 * k - 2).choose k : ℕ) : ℝ) ≤
      ((4 * (2 * k - 1) * (nonnegSets y k).card : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hc7, hc2, Nat.cast_ofNat]
    exact hfin_r
  exact_mod_cast hfin_cast

end MMSProof
