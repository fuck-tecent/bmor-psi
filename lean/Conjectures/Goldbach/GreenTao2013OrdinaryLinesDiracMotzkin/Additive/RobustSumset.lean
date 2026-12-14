import Mathlib

namespace Conjectures.Goldbach.GreenTao2013.Additive

private lemma robust_sumset_real_of_missing
    {U V : Finset ℝ} {Γ : Finset (ℝ × ℝ)} {M : ℝ}
    (hU : U.Nonempty) (hV : V.Nonempty) (hM0 : 0 ≤ M)
    (hM : ((U ×ˢ V \ Γ).card : ℝ) ≤ M)
    (hM_le : M ≤ 2 * (min (U.card : ℝ) (V.card : ℝ)) ^ 2) :
    (U.card : ℝ) + V.card - 2 - 2 * Real.sqrt (2 * M) ≤
      ((Γ.image (fun x => x.1 + x.2)).card : ℝ) := by
  classical
  let r := U.card; let s := V.card; let k := min r s
  have hk : 0 < k := lt_min (Finset.card_pos.mpr hU) (Finset.card_pos.mpr hV)
  let u := U.orderEmbOfFin rfl; let v := V.orderEmbOfFin rfl
  let u' : ℕ → ℝ := fun i => if h : i < r then u ⟨i, h⟩ else 0
  let v' : ℕ → ℝ := fun j => if h : j < s then v ⟨j, h⟩ else 0
  have hu'_inj : ∀ {a b}, a < r → b < r → u' a = u' b → a = b := fun h1 h2 heq => by
    simp only [u', h1, h2, ↓reduceDIte] at heq; exact congrArg Fin.val (u.injective heq)
  have hv'_inj : ∀ {a b}, a < s → b < s → v' a = v' b → a = b := fun h1 h2 heq => by
    simp only [v', h1, h2, ↓reduceDIte] at heq; exact congrArg Fin.val (v.injective heq)
  let chain : ℕ → Finset (ℕ × ℕ) := fun t =>
    (Finset.range (s - t)).image (fun j => (t, j)) ∪
    (Finset.Ioo t r).image (fun i => (i, s - 1 - t))
  have hcm : ∀ {t p}, t < k → p ∈ chain t → p.1 < r ∧ p.2 < s ∧ min p.1 (s - 1 - p.2) = t := by
    intro t p ht hp
    have htr : t < r := lt_of_lt_of_le ht (min_le_left _ _); have hts : t < s := lt_of_lt_of_le ht (min_le_right _ _)
    simp only [chain, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ioo] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact ⟨by omega, by omega, by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) chain := by
    intro t1 ht1 t2 ht2 hne; simp only [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
    exact hne ((hcm (Finset.mem_range.mp ht1) hp1).2.2.symm.trans (hcm (Finset.mem_range.mp ht2) hp2).2.2)
  have hinj : ∀ t < k, Set.InjOn (fun p : ℕ × ℕ => u' p.1 + v' p.2) (chain t) := by
    intro t ht p1 hp1 p2 hp2 heq; dsimp only at heq
    obtain ⟨h1r, h1s, h1m⟩ := hcm ht hp1; obtain ⟨h2r, h2s, h2m⟩ := hcm ht hp2
    rcases lt_trichotomy p1.1 p2.1 with hlt | hEq | hgt
    · have h1 : u' p1.1 < u' p2.1 := by simp only [u', h1r, h2r, ↓reduceDIte]; exact u.strictMono hlt
      have h2 : v' p1.2 ≤ v' p2.2 := by
        simp only [v', h1s, h2s, ↓reduceDIte]; exact v.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      linarith only [heq, h1, h2]
    · exact Prod.ext hEq (hv'_inj h1s h2s (by rw [hEq] at heq; linarith only [heq]))
    · have h1 : u' p2.1 < u' p1.1 := by simp only [u', h1r, h2r, ↓reduceDIte]; exact u.strictMono hgt
      have h2 : v' p2.2 ≤ v' p1.2 := by
        simp only [v', h1s, h2s, ↓reduceDIte]; exact v.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      linarith only [heq, h1, h2]
  have hcard : ∀ t < k, (chain t).card = r + s - 1 - 2 * t := by
    intro t ht; have htr : t < r := lt_of_lt_of_le ht (min_le_left _ _); have hts : t < s := lt_of_lt_of_le ht (min_le_right _ _)
    have hd : Disjoint ((Finset.range (s - t)).image (fun j => (t, j)))
        ((Finset.Ioo t r).image (fun i => (i, s - 1 - t))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioo] at h1 h2
      rcases h1 with ⟨j, _, rfl⟩; rcases h2 with ⟨i, hi, heq⟩; simp only [Prod.mk.injEq] at heq; omega
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq ..).mp h |>.2),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq ..).mp h |>.1), Finset.card_range, Nat.card_Ioo]; omega
  let x := Real.sqrt (M / 2); let m := if M = 0 then 1 else Nat.ceil x
  have hm_pos : 0 < m := by by_cases h0 : M = 0 <;> simp only [m, h0, ↓reduceIte]; exact zero_lt_one; exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hm_le : m ≤ k := by
    by_cases h0 : M = 0
    · simp only [m, h0, ↓reduceIte]; exact hk
    · simp only [m, h0, ↓reduceIte]; refine Nat.ceil_le.mpr ?_
      rw [Real.sqrt_le_left (Nat.cast_nonneg k), show (k : ℝ) = min (U.card : ℝ) (V.card : ℝ) by simp [k, r, s]]
      linarith only [hM_le]
  let bad : ℕ → Finset (ℕ × ℕ) := fun t => (chain t).filter (fun p => (u' p.1, v' p.2) ∉ Γ)
  have hsum_bad : (∑ t ∈ Finset.range m, ((bad t).card : ℝ)) ≤ M := by
    have hdb : Set.PairwiseDisjoint (Finset.range m : Set ℕ) bad := fun t1 ht1 t2 ht2 hne =>
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hdisj (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht1) hm_le))
          (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht2) hm_le)) hne)
    have hle : ((Finset.range m).biUnion bad).card ≤ (U ×ˢ V \ Γ).card := by
      refine Finset.card_le_card_of_injOn (fun p => (u' p.1, v' p.2)) ?_ ?_
      · intro p hp; obtain ⟨t, ht, hpt⟩ := Finset.mem_biUnion.mp hp
        have hpm := hcm (lt_of_lt_of_le (Finset.mem_range.mp ht) hm_le) (Finset.mem_filter.mp hpt).1
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, (Finset.mem_filter.mp hpt).2⟩
        · simp only [u', hpm.1, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem U rfl ⟨p.1, hpm.1⟩
        · simp only [v', hpm.2.1, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem V rfl ⟨p.2, hpm.2.1⟩
      · intro p1 hp1 p2 hp2 h; simp only [Prod.mk.injEq] at h
        obtain ⟨t1, ht1, hpt1⟩ := Finset.mem_biUnion.mp hp1; obtain ⟨t2, ht2, hpt2⟩ := Finset.mem_biUnion.mp hp2
        have h1 := hcm (lt_of_lt_of_le (Finset.mem_range.mp ht1) hm_le) (Finset.mem_filter.mp hpt1).1
        have h2 := hcm (lt_of_lt_of_le (Finset.mem_range.mp ht2) hm_le) (Finset.mem_filter.mp hpt2).1
        exact Prod.ext (hu'_inj h1.1 h2.1 h.1) (hv'_inj h1.2.1 h2.2.1 h.2)
    rw [Finset.card_biUnion hdb] at hle; exact le_trans (by exact_mod_cast hle) hM
  have hex_t : ∃ t ∈ Finset.range m, ((bad t).card : ℝ) ≤ M / m := by
    by_contra hno; push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (ne_of_gt hm_pos)) hno
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ M (Nat.cast_ne_zero.mpr (ne_of_gt hm_pos))] at hlt; linarith only [hlt, hsum_bad]
  obtain ⟨t, ht_mem, ht_bad⟩ := hex_t
  have ht_lt_m : t < m := Finset.mem_range.mp ht_mem
  have ht_lt_k : t < k := lt_of_lt_of_le ht_lt_m hm_le
  let good := (chain t).filter (fun p => (u' p.1, v' p.2) ∈ Γ)
  have hgood_le_img : (good.card : ℝ) ≤ ((Γ.image (fun p => p.1 + p.2)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun p => u' p.1 + v' p.2)
      (fun p hp => Finset.mem_image.mpr ⟨(u' p.1, v' p.2), (Finset.mem_filter.mp hp).2, rfl⟩)
      ((hinj t ht_lt_k).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))))
  have hgood_eq : (good.card : ℝ) + ((bad t).card : ℝ) = ((chain t).card : ℝ) := by
    have hd : Disjoint good (bad t) := by
      rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : good ∪ bad t = chain t := by ext p; simp only [good, bad, Finset.mem_union, Finset.mem_filter]; tauto
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hd, hu] : good.card + (bad t).card = (chain t).card)
  have hct : ((chain t).card : ℝ) = (r : ℝ) + s - 1 - 2 * t := by
    rw [hcard t ht_lt_k]
    have htr : t < r := lt_of_lt_of_le ht_lt_k (min_le_left _ _); have hts : t < s := lt_of_lt_of_le ht_lt_k (min_le_right _ _)
    have h' : ((r + s - 1 - 2 * t : ℕ) : ℝ) + (1 + 2 * (t : ℝ)) = (r : ℝ) + s := by
      exact_mod_cast (show r + s - 1 - 2 * t + (1 + 2 * t) = r + s by omega)
    linarith only [h']
  have ht_le_m1 : (t : ℝ) + 1 ≤ m := by exact_mod_cast ht_lt_m
  have h2m : 2 * (m : ℝ) + M / m ≤ 2 * Real.sqrt (2 * M) + 2 := by
    by_cases h0 : M = 0
    · simp only [m, h0, ↓reduceIte, Nat.cast_one, zero_div, mul_zero, Real.sqrt_zero]; linarith
    · simp only [m, h0, ↓reduceIte]
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
      have hcg : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
      have hcl : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (le_of_lt hx_pos)
      have hsq1 : x ^ 2 = M / 2 := Real.sq_sqrt (by positivity)
      have hdiv : M / (Nat.ceil x : ℝ) ≤ 2 * x := by
        rw [div_le_iff₀ (lt_of_lt_of_le hx_pos hcg)]; nlinarith only [hsq1, hcg, hx_pos]
      have hsq2 : (Real.sqrt (2 * M)) ^ 2 = 2 * M := Real.sq_sqrt (by positivity)
      have hsq_eq : 4 * x = 2 * Real.sqrt (2 * M) := by
        have hnn : 0 ≤ 2 * Real.sqrt (2 * M) := by positivity
        nlinarith only [hsq1, hsq2, hx_pos, hnn, sq_nonneg (4 * x - 2 * Real.sqrt (2 * M))]
      linarith only [hcl, hdiv, hsq_eq]
  linarith only [hgood_le_img, hgood_eq, hct, ht_bad, ht_le_m1, h2m]

theorem robust_sumset_real
    {U V : Finset ℝ} {Γ : Finset (ℝ × ℝ)} {δ : ℝ}
    (hU : U.Nonempty) (hV : V.Nonempty) (hΓ : Γ ⊆ U ×ˢ V) (hδ0 : 0 ≤ δ)
    (hδ_le : δ * max (U.card : ℝ) (V.card : ℝ) ≤ 2 * min (U.card : ℝ) (V.card : ℝ))
    (hΓcard : (1 - δ) * U.card * V.card ≤ Γ.card) :
    (U.card : ℝ) + V.card - 2 - 2 * Real.sqrt (2 * δ * U.card * V.card) ≤
      ((Γ.image (fun x => x.1 + x.2)).card : ℝ) := by
  have hM : ((U ×ˢ V \ Γ).card : ℝ) ≤ δ * U.card * V.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card hΓ; rw [Finset.card_product] at hadd
    have h' : ((U ×ˢ V \ Γ).card : ℝ) + Γ.card = (U.card : ℝ) * V.card := by exact_mod_cast hadd
    linarith only [h', hΓcard]
  have hM_le : δ * U.card * V.card ≤ 2 * (min (U.card : ℝ) (V.card : ℝ)) ^ 2 := by
    rw [mul_assoc, ← min_mul_max (U.card : ℝ) (V.card : ℝ)]
    nlinarith only [hδ_le, show (0 : ℝ) ≤ min (U.card : ℝ) (V.card : ℝ) by positivity]
  simpa only [mul_assoc] using robust_sumset_real_of_missing hU hV (by positivity) hM hM_le


private lemma robust_prodset_signs_of_missing
    {U V : Finset ℝ} {Γ : Finset (ℝ × ℝ)} {M sU sV : ℝ}
    (hsU : sU = 1 ∨ sU = -1) (hsV : sV = 1 ∨ sV = -1)
    (hU : U.Nonempty) (hV : V.Nonempty)
    (hUpos : ∀ u ∈ U, 0 < sU * u) (hVpos : ∀ v ∈ V, 0 < sV * v)
    (hΓ : Γ ⊆ U ×ˢ V) (hM0 : 0 ≤ M) (hM : ((U ×ˢ V \ Γ).card : ℝ) ≤ M)
    (hM_le : M ≤ 2 * (min (U.card : ℝ) (V.card : ℝ)) ^ 2) :
    (U.card : ℝ) + V.card - 2 - 2 * Real.sqrt (2 * M) ≤
      ((Γ.image (fun x => x.1 * x.2)).card : ℝ) := by
  classical
  have hsU_ne : sU ≠ 0 := by rcases hsU with rfl | rfl <;> norm_num
  have hsV_ne : sV ≠ 0 := by rcases hsV with rfl | rfl <;> norm_num
  let fU := fun x => Real.log (sU * x); let fV := fun y => Real.log (sV * y)
  have hinjU : Set.InjOn fU U := fun a ha b hb h => mul_left_cancel₀ hsU_ne (Real.log_injOn_pos (hUpos a ha) (hUpos b hb) h)
  have hinjV : Set.InjOn fV V := fun a ha b hb h => mul_left_cancel₀ hsV_ne (Real.log_injOn_pos (hVpos a ha) (hVpos b hb) h)
  have hUc : (U.image fU).card = U.card := Finset.card_image_of_injOn hinjU
  have hVc : (V.image fV).card = V.card := Finset.card_image_of_injOn hinjV
  let Γ' := Γ.image (fun p => (fU p.1, fV p.2))
  have hΓ'sub : Γ' ⊆ U.image fU ×ˢ V.image fV := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have hp' := Finset.mem_product.mp (hΓ hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp'.1, Finset.mem_image_of_mem _ hp'.2⟩
  have hΓ'c : Γ'.card = Γ.card := Finset.card_image_of_injOn (fun p1 hp1 p2 hp2 h => by
    simp only [Prod.mk.injEq] at h; have h1 := Finset.mem_product.mp (hΓ hp1); have h2 := Finset.mem_product.mp (hΓ hp2)
    exact Prod.ext (hinjU h1.1 h2.1 h.1) (hinjV h1.2 h2.2 h.2))
  have hM' : ((U.image fU ×ˢ V.image fV \ Γ').card : ℝ) ≤ M := by
    have h1 := Finset.card_sdiff_add_card_eq_card hΓ'sub; have h2 := Finset.card_sdiff_add_card_eq_card hΓ
    rw [Finset.card_product, hUc, hVc, hΓ'c] at h1; rw [Finset.card_product] at h2
    rw [show (U.image fU ×ˢ V.image fV \ Γ').card = (U ×ˢ V \ Γ).card by omega]; exact hM
  have hsum := robust_sumset_real_of_missing (hU.image fU) (hV.image fV) hM0 hM' (by rwa [hUc, hVc])
  rw [hUc, hVc] at hsum
  have hcomp : Γ'.image (fun x => x.1 + x.2) =
      (Γ.image (fun x => x.1 * x.2)).image (fun z => Real.log ((sU * sV) * z)) := by
    simp only [Γ', Finset.image_image]; refine Finset.image_congr (fun p hp => ?_)
    have hp' := Finset.mem_product.mp (hΓ hp); dsimp only [Function.comp_def, fU, fV]
    rw [← Real.log_mul (ne_of_gt (hUpos p.1 hp'.1)) (ne_of_gt (hVpos p.2 hp'.2))]; congr 1; ring
  have himg_eq : (Γ'.image (fun x => x.1 + x.2)).card = (Γ.image (fun x => x.1 * x.2)).card := by
    rw [hcomp]; refine Finset.card_image_of_injOn (fun a ha b hb h => ?_)
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hb
    have h1 := Finset.mem_product.mp (hΓ hp1); have h2 := Finset.mem_product.mp (hΓ hp2)
    exact mul_left_cancel₀ (mul_ne_zero hsU_ne hsV_ne) (Real.log_injOn_pos
      (by rw [show (sU * sV) * (p1.1 * p1.2) = (sU * p1.1) * (sV * p1.2) by ring]; exact mul_pos (hUpos _ h1.1) (hVpos _ h1.2))
      (by rw [show (sU * sV) * (p2.1 * p2.2) = (sU * p2.1) * (sV * p2.2) by ring]; exact mul_pos (hUpos _ h2.1) (hVpos _ h2.2)) h)
  rwa [himg_eq] at hsum

private lemma card_pos_neg_partition {W : Finset ℝ} (hW0 : (0 : ℝ) ∉ W) :
    (W.filter (fun x => 0 < x)).card + (W.filter (fun x => x < 0)).card = W.card := by
  have hd : Disjoint (W.filter (fun x => 0 < x)) (W.filter (fun x => x < 0)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
  have hu : W.filter (fun x => 0 < x) ∪ W.filter (fun x => x < 0) = W := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (·.1) (·.1), fun hx => by
      rcases lt_trichotomy x 0 with h | rfl | h; exacts [Or.inr ⟨hx, h⟩, (hW0 hx).elim, Or.inl ⟨hx, h⟩]⟩
  rw [← Finset.card_union_of_disjoint hd, hu]

private lemma small_of_quad_fail {a b : ℕ} {M Mab : ℝ}
    (hM0 : 0 ≤ M) (hMab : Mab ≤ M) (ha : M ≤ 2 * (a : ℝ) ^ 2)
    (hfail : ¬ (0 < b ∧ Mab ≤ 2 * (min (a : ℝ) (b : ℝ)) ^ 2)) : (b : ℝ) ≤ Real.sqrt (M / 2) := by
  by_cases hb : 0 < b
  · push Not at hfail; have hgt := hfail hb
    have hba : (b : ℝ) ≤ a := by
      by_contra hlt; push Not at hlt; rw [min_eq_left (le_of_lt hlt)] at hgt; linarith only [hgt, hMab, ha]
    rw [min_eq_right hba] at hgt
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]; linarith only [hgt, hMab]
  · rw [show b = 0 by omega, Nat.cast_zero]; exact Real.sqrt_nonneg _

private lemma robust_prodset_wlog
    {U V : Finset ℝ} {Γ : Finset (ℝ × ℝ)} {M : ℝ}
    (hU : U.Nonempty) (hV : V.Nonempty) (hU0 : (0 : ℝ) ∉ U) (hV0 : (0 : ℝ) ∉ V)
    (hUbal : (U.filter (fun x => x < 0)).card ≤ (U.filter (fun x => 0 < x)).card)
    (hVbal : (V.filter (fun x => x < 0)).card ≤ (V.filter (fun x => 0 < x)).card)
    (hM0 : 0 ≤ M) (hM : ((U ×ˢ V \ Γ).card : ℝ) ≤ M)
    (hM_le : M ≤ (min (U.card : ℝ) (V.card : ℝ)) ^ 2 / 2) :
    (U.card : ℝ) + V.card - 4 - 4 * Real.sqrt (2 * M) ≤
      ((Γ.image (fun x => x.1 * x.2)).card : ℝ) := by
  classical
  let Up := U.filter (fun x => 0 < x); let Un := U.filter (fun x => x < 0)
  let Vp := V.filter (fun x => 0 < x); let Vn := V.filter (fun x => x < 0)
  have hUpart : Up.card + Un.card = U.card := card_pos_neg_partition hU0
  have hVpart : Vp.card + Vn.card = V.card := card_pos_neg_partition hV0
  have hUp_ge : (U.card : ℝ) ≤ 2 * Up.card := by exact_mod_cast (show U.card ≤ 2 * Up.card by change Un.card ≤ Up.card at hUbal; omega)
  have hVp_ge : (V.card : ℝ) ≤ 2 * Vp.card := by exact_mod_cast (show V.card ≤ 2 * Vp.card by change Vn.card ≤ Vp.card at hVbal; omega)
  have hUp_ne : Up.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hU; change Un.card ≤ Up.card at hUbal; omega)
  have hVp_ne : Vp.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hV; change Vn.card ≤ Vp.card at hVbal; omega)
  let Γpp := Γ ∩ (Up ×ˢ Vp); let Γpn := Γ ∩ (Up ×ˢ Vn); let Γnp := Γ ∩ (Un ×ˢ Vp)
  have hMsub : ∀ {A B : Finset ℝ}, A ⊆ U → B ⊆ V → ((A ×ˢ B \ (Γ ∩ (A ×ˢ B))).card : ℝ) ≤ M :=
    fun hAU hBV => le_trans (Nat.cast_le.mpr (Finset.card_le_card (fun p hp => by
      simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_inter] at hp ⊢
      exact ⟨⟨hAU hp.1.1, hBV hp.1.2⟩, fun h => hp.2 ⟨h, hp.1⟩⟩))) hM
  have hMpp_le : ((Up ×ˢ Vp \ Γpp).card : ℝ) ≤ M := hMsub (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hMpn_le : ((Up ×ˢ Vn \ Γpn).card : ℝ) ≤ M := hMsub (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hMnp_le : ((Un ×ˢ Vp \ Γnp).card : ℝ) ≤ M := hMsub (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h0 : (0 : ℝ) ≤ min (U.card : ℝ) (V.card : ℝ) := by positivity
  have hM_le_Up : M ≤ 2 * (Up.card : ℝ) ^ 2 := by
    have h1 : min (U.card : ℝ) (V.card : ℝ) ≤ 2 * Up.card := le_trans (min_le_left _ _) hUp_ge
    nlinarith only [hM_le, h1, h0]
  have hM_le_Vp : M ≤ 2 * (Vp.card : ℝ) ^ 2 := by
    have h1 : min (U.card : ℝ) (V.card : ℝ) ≤ 2 * Vp.card := le_trans (min_le_right _ _) hVp_ge
    nlinarith only [hM_le, h1, h0]
  have hMpp_quad : ((Up ×ˢ Vp \ Γpp).card : ℝ) ≤ 2 * (min (Up.card : ℝ) (Vp.card : ℝ)) ^ 2 := by
    have h1 : min (U.card : ℝ) (V.card : ℝ) ≤ 2 * min (Up.card : ℝ) (Vp.card : ℝ) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_min (le_trans (min_le_left _ _) hUp_ge) (le_trans (min_le_right _ _) hVp_ge)
    nlinarith only [hMpp_le, hM_le, h1, h0]
  have hpp := robust_prodset_signs_of_missing (sU := 1) (sV := 1) (Or.inl rfl) (Or.inl rfl)
    hUp_ne hVp_ne (fun u hu => by simpa using (Finset.mem_filter.mp hu).2)
    (fun v hv => by simpa using (Finset.mem_filter.mp hv).2)
    Finset.inter_subset_right (Nat.cast_nonneg _) le_rfl hMpp_quad
  have hdisj_img : ∀ (Γneg : Finset (ℝ × ℝ)), (∀ p ∈ Γneg, p.1 * p.2 < 0) → Γneg ⊆ Γ →
      ((Γpp.image (fun x => x.1 * x.2)).card : ℝ) + ((Γneg.image (fun x => x.1 * x.2)).card : ℝ) ≤
      ((Γ.image (fun x => x.1 * x.2)).card : ℝ) := by
    intro Γneg hneg hsub
    have hd : Disjoint (Γpp.image (fun x => x.1 * x.2)) (Γneg.image (fun x => x.1 * x.2)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨p2, hp2, heq⟩ := Finset.mem_image.mp hz2
      have h1 := (Finset.mem_inter.mp hp1).2; simp only [Finset.mem_product, Up, Vp, Finset.mem_filter] at h1
      linarith only [heq, mul_pos h1.1.2 h1.2.2, hneg p2 hp2]
    have hc : (Γpp.image (fun x => x.1 * x.2) ∪ Γneg.image (fun x => x.1 * x.2)).card ≤
        (Γ.image (fun x => x.1 * x.2)).card := Finset.card_le_card (Finset.union_subset
      (Finset.image_subset_image Finset.inter_subset_left) (Finset.image_subset_image hsub))
    rw [Finset.card_union_of_disjoint hd] at hc; exact_mod_cast hc
  have hs_pp : Real.sqrt (2 * ((Up ×ˢ Vp \ Γpp).card : ℝ)) ≤ Real.sqrt (2 * M) := Real.sqrt_le_sqrt (by linarith only [hMpp_le])
  by_cases hc1 : 0 < Vn.card ∧ ((Up ×ˢ Vn \ Γpn).card : ℝ) ≤ 2 * (min (Up.card : ℝ) (Vn.card : ℝ)) ^ 2
  · have hpn := robust_prodset_signs_of_missing (sU := 1) (sV := -1) (Or.inl rfl) (Or.inr rfl)
      hUp_ne (Finset.card_pos.mp hc1.1) (fun u hu => by simpa using (Finset.mem_filter.mp hu).2)
      (fun v hv => by have := (Finset.mem_filter.mp hv).2; linarith)
      Finset.inter_subset_right (Nat.cast_nonneg _) le_rfl hc1.2
    have htot := hdisj_img Γpn (fun p hp => by
      have h := (Finset.mem_inter.mp hp).2; simp only [Finset.mem_product, Up, Vn, Finset.mem_filter] at h
      exact mul_neg_of_pos_of_neg h.1.2 h.2.2) Finset.inter_subset_left
    have hVc : (Vp.card : ℝ) + Vn.card = V.card := by exact_mod_cast hVpart
    have hs_pn : Real.sqrt (2 * ((Up ×ˢ Vn \ Γpn).card : ℝ)) ≤ Real.sqrt (2 * M) := Real.sqrt_le_sqrt (by linarith only [hMpn_le])
    linarith only [hpp, hpn, htot, hUp_ge, hVc, hs_pp, hs_pn]
  · have hVn_small := small_of_quad_fail hM0 hMpn_le hM_le_Up hc1
    by_cases hc2 : 0 < Un.card ∧ ((Un ×ˢ Vp \ Γnp).card : ℝ) ≤ 2 * (min (Vp.card : ℝ) (Un.card : ℝ)) ^ 2
    · have hnp := robust_prodset_signs_of_missing (sU := -1) (sV := 1) (Or.inr rfl) (Or.inl rfl)
        (Finset.card_pos.mp hc2.1) hVp_ne (fun u hu => by have := (Finset.mem_filter.mp hu).2; linarith)
        (fun v hv => by simpa using (Finset.mem_filter.mp hv).2)
        Finset.inter_subset_right (Nat.cast_nonneg _) le_rfl (by simpa only [min_comm] using hc2.2)
      have htot := hdisj_img Γnp (fun p hp => by
        have h := (Finset.mem_inter.mp hp).2; simp only [Finset.mem_product, Un, Vp, Finset.mem_filter] at h
        exact mul_neg_of_neg_of_pos h.1.2 h.2.2) Finset.inter_subset_left
      have hUc : (Up.card : ℝ) + Un.card = U.card := by exact_mod_cast hUpart
      have hs_np : Real.sqrt (2 * ((Un ×ˢ Vp \ Γnp).card : ℝ)) ≤ Real.sqrt (2 * M) := Real.sqrt_le_sqrt (by linarith only [hMnp_le])
      linarith only [hpp, hnp, htot, hVp_ge, hUc, hs_pp, hs_np]
    · have hUn_small := small_of_quad_fail hM0 hMnp_le hM_le_Vp hc2
      have hUc : (Up.card : ℝ) + Un.card = U.card := by exact_mod_cast hUpart
      have hVc : (Vp.card : ℝ) + Vn.card = V.card := by exact_mod_cast hVpart
      have hsub_pp : ((Γpp.image (fun x => x.1 * x.2)).card : ℝ) ≤ ((Γ.image (fun x => x.1 * x.2)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_left))
      have hs_half : Real.sqrt (M / 2) ≤ Real.sqrt (2 * M) := Real.sqrt_le_sqrt (by linarith only [hM0])
      linarith only [hpp, hsub_pp, hUc, hVc, hVn_small, hUn_small, hs_pp, hs_half]

theorem robust_prodset_real
    {U V : Finset ℝ} {Γ : Finset (ℝ × ℝ)} {δ : ℝ}
    (hU : U.Nonempty) (hV : V.Nonempty) (hU0 : (0 : ℝ) ∉ U) (hV0 : (0 : ℝ) ∉ V)
    (hΓ : Γ ⊆ U ×ˢ V) (hδ0 : 0 ≤ δ)
    (hδ_le : δ * max (U.card : ℝ) (V.card : ℝ) ≤ min (U.card : ℝ) (V.card : ℝ) / 2)
    (hΓcard : (1 - δ) * U.card * V.card ≤ Γ.card) :
    (U.card : ℝ) + V.card - 4 - 4 * Real.sqrt (2 * δ * U.card * V.card) ≤
      ((Γ.image (fun x => x.1 * x.2)).card : ℝ) := by
  classical
  let sgn : Finset ℝ → ℝ := fun W => if (W.filter (fun x => x < 0)).card ≤ (W.filter (fun x => 0 < x)).card then 1 else -1
  let sU := sgn U; let sV := sgn V
  have hsne : ∀ W, sgn W ≠ 0 := fun W => by dsimp [sgn]; split_ifs <;> norm_num
  let U1 := U.image (sU * ·); let V1 := V.image (sV * ·); let Γ1 := Γ.image (fun p => (sU * p.1, sV * p.2))
  have hU1c : U1.card = U.card := Finset.card_image_of_injective _ (mul_right_injective₀ (hsne U))
  have hV1c : V1.card = V.card := Finset.card_image_of_injective _ (mul_right_injective₀ (hsne V))
  have hzero : ∀ {W : Finset ℝ}, (0 : ℝ) ∉ W → (0 : ℝ) ∉ W.image (sgn W * ·) := fun hW0 h => by
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp h; exact hW0 ((mul_eq_zero.mp heq).resolve_left (hsne _) ▸ hw)
  have hbal : ∀ W : Finset ℝ, ((W.image (sgn W * ·)).filter (fun x => x < 0)).card ≤
      ((W.image (sgn W * ·)).filter (fun x => 0 < x)).card := by
    intro W; dsimp only [sgn]
    by_cases hle : (W.filter (fun x => x < 0)).card ≤ (W.filter (fun x => 0 < x)).card
    · simp only [hle, ↓reduceIte, one_mul, Finset.image_id']
    · simp only [hle, ↓reduceIte]; have hne1 : (-1 : ℝ) ≠ 0 := by norm_num
      have h1 : (W.image ((-1 : ℝ) * ·)).filter (fun x => x < 0) = (W.filter (fun x => 0 < x)).image ((-1 : ℝ) * ·) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨⟨x, hx, heq⟩, hlt⟩ => ⟨x, ⟨hx, by linarith⟩, heq⟩, fun ⟨x, ⟨hx, hgt⟩, heq⟩ => ⟨⟨x, hx, heq⟩, by linarith⟩⟩
      have h2 : (W.image ((-1 : ℝ) * ·)).filter (fun x => 0 < x) = (W.filter (fun x => x < 0)).image ((-1 : ℝ) * ·) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨⟨x, hx, heq⟩, hgt⟩ => ⟨x, ⟨hx, by linarith⟩, heq⟩, fun ⟨x, ⟨hx, hlt⟩, heq⟩ => ⟨⟨x, hx, heq⟩, by linarith⟩⟩
      rw [h1, h2, Finset.card_image_of_injective _ (mul_right_injective₀ hne1),
          Finset.card_image_of_injective _ (mul_right_injective₀ hne1)]; omega
  have hΓ1sub : Γ1 ⊆ U1 ×ˢ V1 := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have hp' := Finset.mem_product.mp (hΓ hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp'.1, Finset.mem_image_of_mem _ hp'.2⟩
  have hΓ1c : Γ1.card = Γ.card := Finset.card_image_of_injective _ (fun p1 p2 h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (mul_left_cancel₀ (hsne U) h.1) (mul_left_cancel₀ (hsne V) h.2))
  have hM : ((U1 ×ˢ V1 \ Γ1).card : ℝ) ≤ δ * U.card * V.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card hΓ1sub; rw [Finset.card_product, hU1c, hV1c, hΓ1c] at hadd
    have h' : ((U1 ×ˢ V1 \ Γ1).card : ℝ) + Γ.card = (U.card : ℝ) * V.card := by exact_mod_cast hadd
    linarith only [h', hΓcard]
  have hM_le : δ * U.card * V.card ≤ (min (U1.card : ℝ) (V1.card : ℝ)) ^ 2 / 2 := by
    rw [hU1c, hV1c, mul_assoc, ← min_mul_max (U.card : ℝ) (V.card : ℝ)]
    nlinarith only [hδ_le, show (0 : ℝ) ≤ min (U.card : ℝ) (V.card : ℝ) by positivity]
  have hres := robust_prodset_wlog (hU.image _) (hV.image _) (hzero hU0) (hzero hV0) (hbal U) (hbal V) (by positivity) hM hM_le
  rw [hU1c, hV1c] at hres
  have himg : (Γ1.image (fun x => x.1 * x.2)).card = (Γ.image (fun x => x.1 * x.2)).card := by
    have hcomp : Γ1.image (fun x => x.1 * x.2) = (Γ.image (fun x => x.1 * x.2)).image ((sU * sV) * ·) := by
      simp only [Γ1, Finset.image_image]; refine Finset.image_congr (fun p _ => ?_); dsimp only [Function.comp_def]; ring
    rw [hcomp]; exact Finset.card_image_of_injective _ (mul_right_injective₀ (mul_ne_zero (hsne U) (hsne V)))
  rw [himg] at hres; simpa only [mul_assoc] using hres

end Conjectures.Goldbach.GreenTao2013.Additive
