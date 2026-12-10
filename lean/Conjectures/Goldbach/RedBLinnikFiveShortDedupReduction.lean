import Mathlib

open Finset

namespace LinnikFiveDedup

-- Restricted form of RedBLinnikEhTripleExponentOverlapLoss (goldbach-proofs,
-- commit c9b9f13f). The cap below is only required on the contributing tuples.
private theorem repeated_tuples (R : ℕ → ℝ) (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let L := Nat.log 2 N / 20
      let A := Fintype.piFinset (fun i : Fin 5 => Finset.Icc 1 (if i.val < 2 then L else Nat.log 2 N))
      let shift := fun a : Fin 5 → ℕ => ∑ i, (2 : ℕ)^(a i)
      let pairs := A.filter (fun a => a 0 < a 1 ∧ shift a < N)
      (∀ a ∈ pairs, R (N-shift a) ≤ K*(N : ℝ)*Real.log (Real.log ((N : ℝ)+16))) →
      (∑ a ∈ pairs.filter (fun a => ¬ Function.Injective a), R (N-shift a)) ≤
        ε*(N : ℝ)*(L : ℝ)^5 := by
  classical
  let C : ℝ := 25 * (21 : ℝ) ^ 4 * K / ε
  have hC_pos : 0 < C := by positivity
  let Lmin : ℕ := max 20 (Nat.ceil ((10 * C) ^ 2))
  refine ⟨2 ^ (20 * Lmin), ?_⟩
  intro N hN L A shift pairs hR
  set M : ℕ := Nat.log 2 N
  have hLmin20 : 20 ≤ Lmin := le_max_left _ _
  have hM_ge : 20 * Lmin ≤ M := Nat.le_log_of_pow_le (by norm_num) hN
  have hL_ge_Lmin : Lmin ≤ L := by
    dsimp only [L]
    omega
  have hL20 : 20 ≤ L := le_trans hLmin20 hL_ge_Lmin
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hM_le_21L : M ≤ 21 * L := by
    dsimp only [L]
    omega
  have hL_le_M : L ≤ M := by
    dsimp only [L]
    omega
  have hN_ge16 : 16 ≤ N := by
    have hpow : 2 ^ 4 ≤ 2 ^ (20 * Lmin) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans hpow hN
  set S := (A.filter (fun a => a 0 < a 1 ∧ shift a < N)).filter (fun a => ¬ Function.Injective a)
  have hcard_S : S.card ≤ 25 * M ^ 4 := by
    set pairs : Finset (Fin 5 × Fin 5) := univ.filter (fun p => p.1 < p.2)
    have hsub : S ⊆ pairs.biUnion (fun p => A.filter (fun a => a p.1 = a p.2)) := by
      intro a ha
      simp only [S, mem_filter] at ha
      rcases ha with ⟨⟨haA, _, _⟩, hninj⟩
      have hex : ∃ i j : Fin 5, a i = a j ∧ i ≠ j := by
        by_contra hno
        apply hninj
        intro i j hij
        by_contra hne
        exact hno ⟨i, j, hij, hne⟩
      rcases hex with ⟨i, j, hij, hne⟩
      rw [mem_biUnion]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hlt⟩, mem_filter.mpr ⟨haA, hij⟩⟩
      · exact ⟨(j, i), mem_filter.mpr ⟨mem_univ _, hgt⟩, mem_filter.mpr ⟨haA, hij.symm⟩⟩
    have hpair_card : ∀ p ∈ pairs, (A.filter (fun a => a p.1 = a p.2)).card ≤ M ^ 4 := by
      intro p hp
      have hp_lt : p.1 < p.2 := (mem_filter.mp hp).2
      have hp_ne : p.1 ≠ p.2 := ne_of_lt hp_lt
      let target : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Icc 1 M)
      let f : (Fin 5 → ℕ) → (Fin 4 → ℕ) := fun a k => a (p.1.succAbove k)
      have hmaps : ∀ a ∈ A.filter (fun a => a p.1 = a p.2), f a ∈ target := by
        intro a ha
        have haA : a ∈ A := (mem_filter.mp ha).1
        rw [Fintype.mem_piFinset] at haA ⊢
        intro k
        have hk := haA (p.1.succAbove k)
        simp only [mem_Icc] at hk ⊢
        refine ⟨hk.1, ?_⟩
        split_ifs at hk with hlt2
        · exact le_trans hk.2 hL_le_M
        · exact hk.2
      have hinj : Set.InjOn f (A.filter (fun a => a p.1 = a p.2)) := by
        intro a ha b hb hab
        have ha_eq : a p.1 = a p.2 := (mem_filter.mp ha).2
        have hb_eq : b p.1 = b p.2 := (mem_filter.mp hb).2
        funext x
        by_cases hx : x = p.1
        · subst hx
          obtain ⟨k2, hk2⟩ := Fin.exists_succAbove_eq hp_ne.symm
          have h2 : a p.2 = b p.2 := by
            have := congr_fun hab k2
            dsimp only [f] at this
            rwa [hk2] at this
          rw [ha_eq, hb_eq, h2]
        · obtain ⟨kx, hkx⟩ := Fin.exists_succAbove_eq hx
          have := congr_fun hab kx
          dsimp only [f] at this
          rwa [hkx] at this
      have hle_t : (A.filter (fun a => a p.1 = a p.2)).card ≤ target.card :=
        card_le_card_of_injOn f hmaps hinj
      have ht_card : target.card = M ^ 4 := by
        dsimp only [target]
        rw [Fintype.card_piFinset]
        simp [Nat.card_Icc]
      omega
    calc
      S.card ≤ (pairs.biUnion (fun p => A.filter (fun a => a p.1 = a p.2))).card :=
        card_le_card hsub
      _ ≤ ∑ p ∈ pairs, (A.filter (fun a => a p.1 = a p.2)).card := card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, M ^ 4 := sum_le_sum hpair_card
      _ = pairs.card * M ^ 4 := by rw [sum_const, smul_eq_mul]
      _ ≤ 25 * M ^ 4 := by
        have hp25 : pairs.card ≤ 25 := by
          calc
            pairs.card ≤ (univ : Finset (Fin 5 × Fin 5)).card := card_le_card (subset_univ _)
            _ = 25 := by decide
        exact Nat.mul_le_mul_right _ hp25
  set t : ℝ := Real.log ((N : ℝ) + 16)
  have hN16_gt : (16 : ℝ) ≤ (N : ℝ) + 16 := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have ht_le : t ≤ 22 * (L : ℝ) := by
    have hlt_pow : N < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hN16_le : N + 16 ≤ 2 ^ (M + 2) := by
      have h1 : N + 16 ≤ 2 * N := by omega
      have h2 : 2 * N ≤ 2 * 2 ^ (M + 1) := Nat.mul_le_mul_left 2 (le_of_lt hlt_pow)
      have h3 : 2 * 2 ^ (M + 1) = 2 ^ (M + 2) := by ring
      omega
    have hcast : (N : ℝ) + 16 ≤ (2 : ℝ) ^ (M + 2) := by exact_mod_cast hN16_le
    have hlog_le : t ≤ ((M + 2 : ℕ) : ℝ) * Real.log 2 := by
      dsimp only [t]
      have h := Real.log_le_log (by linarith) hcast
      rwa [Real.log_pow] at h
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 := Real.log_le_log (by norm_num) h1
      rwa [Real.log_exp] at h2
    have hM2_le : ((M + 2 : ℕ) : ℝ) ≤ 22 * (L : ℝ) := by
      have hnat : M + 2 ≤ 22 * L := by omega
      exact_mod_cast hnat
    have hmul : ((M + 2 : ℕ) : ℝ) * Real.log 2 ≤ ((M + 2 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_lt1 (Nat.cast_nonneg _)
    linarith
  have hlogt_le : Real.log t ≤ 10 * Real.sqrt (L : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_sqrt ht_pos.le] at h1
    have h2 : Real.log t ≤ 2 * Real.sqrt t := by linarith
    have h3 : Real.sqrt t ≤ Real.sqrt (22 * (L : ℝ)) := Real.sqrt_le_sqrt ht_le
    have h4 : 2 * Real.sqrt (22 * (L : ℝ)) ≤ 10 * Real.sqrt (L : ℝ) := by
      have hsq : (2 * Real.sqrt (22 * (L : ℝ))) ^ 2 ≤ (10 * Real.sqrt (L : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hL_pos.le]
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    linarith
  have hCL_bound : C * Real.log t ≤ (L : ℝ) := by
    have h10C_sq : (10 * C) ^ 2 ≤ (L : ℝ) := by
      have h1 : (10 * C) ^ 2 ≤ (Nat.ceil ((10 * C) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((10 * C) ^ 2) : ℝ) ≤ (Lmin : ℝ) :=
        Nat.cast_le.mpr (le_max_right 20 (Nat.ceil ((10 * C) ^ 2)))
      have h3 : (Lmin : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_Lmin
      linarith
    have h10C_le : 10 * C ≤ Real.sqrt (L : ℝ) := by
      have hsq : (10 * C) ^ 2 ≤ (Real.sqrt (L : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hL_pos.le]
        exact h10C_sq
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    calc
      C * Real.log t ≤ C * (10 * Real.sqrt (L : ℝ)) := mul_le_mul_of_nonneg_left hlogt_le hC_pos.le
      _ = (10 * C) * Real.sqrt (L : ℝ) := by ring
      _ ≤ Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) :=
        mul_le_mul_of_nonneg_right h10C_le (Real.sqrt_nonneg _)
      _ = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
  have hlogt_nn : 0 ≤ Real.log t := by
    apply Real.log_nonneg
    have h3 : Real.exp 1 ≤ (N : ℝ) + 16 := by linarith [Real.exp_one_lt_d9]
    have h4 := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at h4
  have hcard_real : (S.card : ℝ) ≤ 25 * (21 : ℝ) ^ 4 * (L : ℝ) ^ 4 := by
    have hnat : S.card ≤ 25 * (21 * L) ^ 4 :=
      le_trans hcard_S (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hM_le_21L 4))
    have hcast : (S.card : ℝ) ≤ 25 * ((21 : ℝ) * (L : ℝ)) ^ 4 := by exact_mod_cast hnat
    linarith [show 25 * ((21 : ℝ) * (L : ℝ)) ^ 4 = 25 * (21 : ℝ) ^ 4 * (L : ℝ) ^ 4 by ring]
  calc
    ∑ a ∈ S, R (N - shift a)
      ≤ ∑ _a ∈ S, K * (N : ℝ) * Real.log t :=
        sum_le_sum fun a ha => hR a (mem_filter.mp ha).1
    _ = (S.card : ℝ) * (K * (N : ℝ) * Real.log t) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (25 * (21 : ℝ) ^ 4 * (L : ℝ) ^ 4) * (K * (N : ℝ) * Real.log t) :=
        mul_le_mul_of_nonneg_right hcard_real (by positivity)
    _ = (ε * (N : ℝ) * (L : ℝ) ^ 4) * (C * Real.log t) := by
        dsimp only [C]
        field_simp [ne_of_gt hε]
    _ ≤ (ε * (N : ℝ) * (L : ℝ) ^ 4) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hCL_bound (by positivity)
    _ = ε * (N : ℝ) * (L : ℝ) ^ 5 := by ring


private theorem distinct_tuples (L n : ℕ) (B : Finset (Fin 5 → ℕ)) (R : ℕ → ℝ)
    (hR : ∀ m, 0 ≤ R m)
    (hi : ∀ a ∈ B, Function.Injective a)
    (hs : ∀ a ∈ B, ∀ i, a i ∈ Icc 1 L)
    (hn : ∀ a ∈ B, (∑ i, (2 : ℕ) ^ a i) < n) :
    let shift := fun a : Fin 5 → ℕ => ∑ i, (2 : ℕ) ^ a i
    let D := ((Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
    (∑ a ∈ B, R (n - shift a)) ≤ 120 * ∑ d ∈ D.filter (fun d => d < n), R (n-d) := by
  classical
  intro shift D
  let J := fun a : Fin 5 → ℕ => univ.image a
  let g := fun s : Finset ℕ => ∑ j ∈ s, (2 : ℕ)^j
  have hJ (a) (ha : a ∈ B) : J a ∈ (Icc 1 L).powersetCard 5 := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hs a ha i
    · simp [J, card_image_of_injective _ (hi a ha)]
  have hsum (a) (ha : a ∈ B) : g (J a) = shift a := by
    exact sum_image (hi a ha).injOn
  have hmaps (a) (ha : a ∈ B) : shift a ∈ D.filter (fun d => d < n) := by
    exact mem_filter.mpr ⟨mem_image.mpr ⟨J a, hJ a ha, hsum a ha⟩, hn a ha⟩
  have hcard (d) (hd : d ∈ D.filter (fun d => d < n)) :
      (B.filter (fun a => shift a = d)).card ≤ 120 := by
    obtain ⟨s, hsL, hsd⟩ := mem_image.mp (mem_filter.mp hd).1
    have hscard := (mem_powersetCard.mp hsL).2
    let F := B.filter (fun a => shift a = d)
    have hFa (a : ↥F) := (mem_filter.mp a.property).1
    have haJ (a : ↥F) : J a.val = s := by
      apply geomSum_injective (n := 2) (by decide)
      exact (hsum a.val (hFa a)).trans ((mem_filter.mp a.property).2.trans hsd.symm)
    let f : ↥F → (Fin 5 ↪ ↥s) := fun a =>
      ⟨fun i => ⟨a.val i, (haJ a) ▸ (mem_image_of_mem _ (mem_univ i))⟩,
       fun i j hij => hi a.val (hFa a) (congrArg Subtype.val hij)⟩
    have hfi : Function.Injective f := by
      intro a b heq
      apply Subtype.ext
      funext i
      exact congrArg (fun e : Fin 5 ↪ ↥s => (e i).val) heq
    have bound := Fintype.card_le_of_injective f hfi
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_fin, hscard] at bound
    exact bound
  calc
    (∑ a ∈ B, R (n-shift a)) =
        ∑ d ∈ D.filter (fun d => d < n), ∑ a ∈ B.filter (fun a => shift a = d), R (n-d) :=
          (sum_fiberwise_of_maps_to' hmaps (fun d => R (n-d))).symm
    _ ≤ ∑ d ∈ D.filter (fun d => d < n), 120 * R (n-d) := by
      apply sum_le_sum
      intro d hd
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d hd) (hR _)
    _ = 120 * ∑ d ∈ D.filter (fun d => d < n), R (n-d) := by rw [mul_sum]
end LinnikFiveDedup

theorem Conjectures.Goldbach.RedBLinnikFiveShortDedupReduction : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p:ℝ) else 0
    let R := fun m : ℕ => ∑ p ∈ Finset.range (m+1), w p * w (m-p)
    ∀ c K : ℝ, 0<c → 0<K →
      ∃ N₀ : ℕ, 4≤N₀ ∧ ∀ n≥N₀, Even n →
        let L := Nat.log 2 n / 20
        let A := Fintype.piFinset (fun i : Fin 5 => Finset.Icc 1 (if i.val<2 then L else Nat.log 2 n))
        let shift := fun a : Fin 5 → ℕ => ∑ i, (2 : ℕ)^(a i)
        let pairs := A.filter (fun a => a 0 < a 1 ∧ shift a<n)
        (∀ a ∈ pairs, R (n-shift a) ≤ K*(n : ℝ)*Real.log (Real.log ((n : ℝ)+16))) →
        c*(n : ℝ)*(L : ℝ)^5 ≤ (∑ a ∈ pairs, R (n-shift a)) →
        (∑ a ∈ pairs.filter (fun a => ∃ i, L<a i), R (n-shift a)) ≤
          c/4*(n : ℝ)*(L : ℝ)^5 →
        let D := ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
        c/240*(n : ℝ)*(L : ℝ)^5 ≤ ∑ d ∈ D.filter (fun d => d < n), R (n-d)) := by
  classical
  intro w R c K hc hK
  obtain ⟨threshold, hrepeated⟩ := LinnikFiveDedup.repeated_tuples R K (c/4) hK (by positivity)
  refine ⟨max 4 threshold, le_max_left _ _, ?_⟩
  intro n hn _ L A shift pairs hcap htotal hlong D
  have hw (p : ℕ) : 0 ≤ w p := by
    dsimp only [w]
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hR (m : ℕ) : 0 ≤ R m := sum_nonneg fun p _ => mul_nonneg (hw p) (hw (m-p))
  let small := pairs.filter (fun a => ¬ ∃ i, L < a i)
  let good := small.filter Function.Injective
  have hshort (a) (ha : a ∈ small) (i : Fin 5) : a i ∈ Icc 1 L := by
    have hpairs := (mem_filter.mp ha).1
    have hA := (mem_filter.mp hpairs).1
    have hall := (Fintype.mem_piFinset.mp hA) i
    refine mem_Icc.mpr ⟨(mem_Icc.mp hall).1, ?_⟩
    exact le_of_not_gt fun h => (mem_filter.mp ha).2 ⟨i,h⟩
  have hgood := LinnikFiveDedup.distinct_tuples L n good R hR
    (fun _ ha => (mem_filter.mp ha).2)
    (fun a ha i => hshort a (mem_filter.mp ha).1 i)
    (fun _ ha => (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2.2)
  change (∑ a ∈ good, R (n-shift a)) ≤
    120 * ∑ d ∈ D.filter (fun d => d < n), R (n-d) at hgood
  have hrep := hrepeated n (le_trans (le_max_right _ _) hn) hcap
  have hrep' : (∑ a ∈ small.filter (fun a => ¬ Function.Injective a), R (n-shift a)) ≤
      c / 4 * (n:ℝ) * (L:ℝ)^5 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := pairs.filter (fun a => ¬ Function.Injective a)) ?_
      (fun _ _ _ => hR _)) hrep
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
  have hpart1 := sum_filter_add_sum_filter_not pairs (fun a => ∃ i, L<a i)
    (fun a => R (n-shift a))
  have hpart2 := sum_filter_add_sum_filter_not small Function.Injective (fun a => R (n-shift a))
  change _ + (∑ a ∈ small, R (n-shift a)) = _ at hpart1
  change (∑ a ∈ good, R (n-shift a)) + _ = _ at hpart2
  linarith only [htotal, hlong, hrep', hgood, hpart1, hpart2]
