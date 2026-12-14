import Mathlib

open Finset

private lemma rowOne {h t : ℕ} (ht : 1 ≤ t) (i : Fin h) :
    (((univ : Finset (Fin h)).powersetCard t).filter (fun r => i ∈ r)).card =
      (h - 1).choose (t - 1) := by
  simpa using card_filter_powersetCard_subset {i} univ t (subset_univ _) (by simpa using ht)

private lemma rowTwo {h t : ℕ} (ht : 1 ≤ t) (i k : Fin h) (hik : i ≠ k) :
    h * (((univ : Finset (Fin h)).powersetCard t).filter
      (fun r => i ∈ r ∧ k ∈ r)).card ≤ t * (h - 1).choose (t - 1) := by
  let S := (univ : Finset (Fin h)).powersetCard t
  let P := S.filter (fun r => i ∈ r ∧ k ∈ r)
  have hc : ({i, k} : Finset (Fin h)).card = 2 := card_pair_eq_two_iff.mpr hik
  change h * P.card ≤ _
  by_cases ht2 : 2 ≤ t
  · have hp : P.card = (h - 2).choose (t - 2) := by
      have e := card_filter_powersetCard_subset {i, k} univ t (subset_univ _) (hc.le.trans ht2)
      rw [hc] at e
      simpa [P, S, insert_subset_iff] using e
    have hl : P.card ≤ (h - 1).choose (t - 1) := by
      rw [← rowOne ht i]
      exact card_le_card fun r hr => mem_filter.mpr
        ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩
    have he := Nat.choose_mul (n := h - 1) (k := t - 1) (s := 1) (by omega)
    rw [Nat.choose_one_right, Nat.choose_one_right, Nat.sub_sub, Nat.sub_sub] at he
    change (h - 1).choose (t - 1) * (t - 1) = (h - 1) * (h - 2).choose (t - 2) at he
    rw [← hp] at he
    have hh : 1 ≤ h := by
      have hi := i.isLt
      omega
    calc
      _ = (h - 1) * P.card + P.card := by
        rw [← Nat.succ_mul, show (h - 1).succ = h from Nat.sub_add_cancel hh]
      _ ≤ (h - 1).choose (t - 1) * (t - 1) + (h - 1).choose (t - 1) :=
        Nat.add_le_add he.symm.le hl
      _ = _ := by
        rw [← Nat.mul_succ, show (t - 1).succ = t from Nat.sub_add_cancel ht, Nat.mul_comm]
  · have hp : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr, hi, hk⟩ := mem_filter.mp hr
      have hs : ({i, k} : Finset (Fin h)) ⊆ r :=
        insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hk⟩
      exact ht2 (hc ▸ (card_le_card hs).trans (mem_powersetCard.mp hr).2.le)
    simp [hp]

private lemma rowBad {h t : ℕ} (hh : 0 < h) (ht : 1 ≤ t) (i : Fin h)
    (D : Finset (Fin h)) (hi : i ∉ D) (hd : 4 * D.card * t ≤ h)
    (K : Finset (Fin h) → Prop) [DecidablePred K]
    (hk : ∀ r, ¬ K r → ∃ k ∈ D, k ∈ r) :
    let S := (univ : Finset (Fin h)).powersetCard t
    4 * (S.filter (fun r => i ∈ r ∧ ¬ K r)).card ≤ (S.filter (fun r => i ∈ r)).card := by
  classical
  intro S
  let P := fun k : Fin h => S.filter (fun r => i ∈ r ∧ k ∈ r)
  have hu : S.filter (fun r => i ∈ r ∧ ¬ K r) ⊆ D.biUnion P := by
    intro r hr
    obtain ⟨hr, hir, hn⟩ := mem_filter.mp hr
    obtain ⟨k, hkd, hkr⟩ := hk r hn
    exact mem_biUnion.mpr ⟨k, hkd, mem_filter.mpr ⟨hr, hir, hkr⟩⟩
  rw [rowOne ht i]
  apply Nat.le_of_mul_le_mul_left _ hh
  rw [mul_left_comm]
  calc
    _ ≤ 4 * (h * ∑ k ∈ D, (P k).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((card_le_card hu).trans card_biUnion_le))
    _ ≤ 4 * ∑ _k ∈ D, t * (h - 1).choose (t - 1) := by
      rw [Finset.mul_sum _ _ h]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun k hk' =>
        rowTwo ht i k (fun e => hi (e.symm ▸ hk')))
    _ = 4 * D.card * t * (h - 1).choose (t - 1) := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hd

private lemma rowTotal {h m : ℕ} (S : Finset (Finset (Fin h)))
    (K : Finset (Fin h) → Fin m → Prop) [∀ r j, Decidable (K r j)]
    (Z : Matrix (Fin h) (Fin m) ℝ) :
    (∑ r ∈ S, ∑ i ∈ r, ∑ j, if K r j then (Z i j)^2 else 0) =
    ∑ j, ∑ i, ((S.filter (fun r => i ∈ r ∧ K r j)).card : ℝ) * (Z i j)^2 := by
  classical
  symm
  simp only [natCast_card_filter, sum_mul]
  rw [sum_comm]
  simp_rw [show ∀ i : Fin h, (∑ j, ∑ r ∈ S,
      (if i ∈ r ∧ K r j then (1 : ℝ) else 0) * (Z i j)^2) =
      ∑ r ∈ S, ∑ j, (if i ∈ r ∧ K r j then (1 : ℝ) else 0) * (Z i j)^2
      from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  symm
  calc
    _ = ∑ i ∈ r, ∑ j, (if i ∈ r ∧ K r j then (1 : ℝ) else 0) * (Z i j)^2 := by
      refine sum_congr rfl fun i hi => ?_
      simp [hi, ite_mul]
    _ = _ := sum_subset (subset_univ r) fun i _ hi => by simp [hi]

private lemma rowSquare (x : ℝ) (hx : x = 0 ∨ (1 / 2 ≤ x ∧ x ≤ 1)) :
    x ^ 2 ≤ if x ≠ 0 then (1 : ℝ) else 0 := by
  split
  · rename_i hn
    obtain ⟨hl, hu⟩ := hx.resolve_left hn
    nlinarith
  · rename_i hz
    rw [not_ne_iff.mp hz]
    norm_num

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.FixedEvenSparseEditsRandomRows : (by
  classical
  exact ∀ (h m t : ℕ) (X : Matrix (Fin h) (Fin m) ℝ) (B F : Matrix (Fin h) (Fin m) ℝ)
    (δ s : ℝ), 2 ≤ h → 1 ≤ t → t ≤ h → 0 < δ → δ ≤ 1 →
    (∀ i j, X i j = 0 ∨ (1 / 2 ≤ X i j ∧ X i j ≤ 1)) →
    let energy := fun Z : Matrix (Fin h) (Fin m) ℝ => ∑ i, ∑ j, (Z i j)^2
    let d := fun j => ((Finset.univ.filter (fun i => X i j ≠ 0)).card : ℝ)
    let f := fun j => ((Finset.univ.filter (fun i => F i j ≠ 0)).card : ℝ)
    let H := ∑ j, d j
    0 < H → (∑ j, f j) ≤ s → s ≤ (1 - δ) * H →
    energy (X - B - F) ≤ δ / 32 * energy X →
    Real.sqrt ((4 * (t : ℝ) * s / h) * ∑ j, (d j)^2) ≤ δ * H / 2 →
    let Ω := (Finset.univ : Finset (Fin h)).powersetCard t
    let avg := fun f : Finset (Fin h) → ℝ => (∑ s ∈ Ω, f s) / (Ω.card : ℝ)
    let keep := fun (r : Finset (Fin h)) (j : Fin m) => ∀ i ∈ r, F i j = 0
    let z := fun (r : Finset (Fin h)) (Z : Matrix (Fin h) (Fin m) ℝ) =>
      ∑ i ∈ r, ∑ j, if keep r j then (Z i j)^2 else 0
    let light := fun j => f j ≤ (h : ℝ) / (4 * t)
    ((Finset.univ.filter (fun j => ¬ light j)).card : ℝ) ≤ 4 * (t : ℝ) * s / h ∧
    δ * H / 2 ≤ (∑ j, if light j then
      ((Finset.univ.filter (fun i => X i j ≠ 0 ∧ F i j = 0)).card : ℝ) else 0) ∧
    (∀ i j, F i j = 0 → light j →
      4 * (Ω.filter (fun r => i ∈ r ∧ ¬ keep r j)).card ≤ (Ω.filter (fun r => i ∈ r)).card) ∧
    δ * t * H / (16 * h) ≤ avg (fun r => z r X) ∧
    avg (fun r => z r (X - B)) ≤ δ * t * H / (32 * h)) := by
  classical
  intro h m t X B F δ s hh ht hth _hδ _hδ' hx energy d f H _hH hfs hs herr hsqrt Ω avg keep z light
  have hhp : 0 < h := by omega
  have hR : (0 : ℝ) < h := by exact_mod_cast hhp
  have tR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hf (j : Fin m) : 0 ≤ f j := by dsimp [f]; positivity
  let A := univ.filter (fun j => ¬ light j)
  have ha : (A.card : ℝ) ≤ 4 * (t : ℝ) * s / h := by
    have hb : (A.card : ℝ) * ((h : ℝ) / (4 * t)) ≤ s := by
      calc
        _ = ∑ _j ∈ A, (h : ℝ) / (4 * t) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ A, f j := sum_le_sum fun j hj =>
          (lt_of_not_ge (mem_filter.mp hj).2).le
        _ ≤ ∑ j, f j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hf j
        _ ≤ s := hfs
    rw [le_div_iff₀ hR]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * t)] at hb
    exact hb.trans_eq (mul_comm _ _)
  let g := fun j => ((univ.filter (fun i => X i j ≠ 0 ∧ F i j = 0)).card : ℝ)
  have hg : δ * H / 2 ≤ ∑ j, if light j then g j else 0 := by
    have hcs : (∑ j ∈ A, d j)^2 ≤ (A.card : ℝ) * ∑ j ∈ A, (d j)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) d
    have hm : (∑ j ∈ A, d j) ≤ δ * H / 2 := by
      apply le_trans _ hsqrt
      apply Real.le_sqrt_of_sq_le
      exact hcs.trans (mul_le_mul ha (sum_le_sum_of_subset_of_nonneg
        (subset_univ A) fun j _ _ => sq_nonneg (d j))
        (sum_nonneg fun j _ => sq_nonneg (d j)) ((Nat.cast_nonneg _).trans ha))
    have hb : H ≤ (∑ j, if light j then g j else 0) + (∑ j, f j) + ∑ j ∈ A, d j := by
      dsimp only [A, H]
      rw [sum_filter, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      by_cases hj : light j
      · simp [hj]
        dsimp only [d, g, f]
        rw [natCast_card_filter, natCast_card_filter, natCast_card_filter, ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        by_cases he : F i j = 0 <;> by_cases hn : X i j = 0 <;> simp [he, hn]
      · simp [hj, hf j]
    linarith only [hb, hm, hfs, hs]
  have hbad : ∀ i j, F i j = 0 → light j →
      4 * (Ω.filter (fun r => i ∈ r ∧ ¬ keep r j)).card ≤ (Ω.filter (fun r => i ∈ r)).card := by
    intro i j hij hj
    let D := univ.filter (fun k => F k j ≠ 0)
    have hd : (D.card : ℝ) * (4 * t) ≤ h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * t)).mp hj
    have hd' : 4 * D.card * t ≤ h := by
      rw [mul_comm 4, mul_assoc]
      exact_mod_cast hd
    refine rowBad hhp ht i D (by simp [D, hij]) hd' (fun r => keep r j) ?_
    intro r hn
    by_contra he
    apply hn
    intro k hk
    by_contra hne
    exact he ⟨k, mem_filter.mpr ⟨mem_univ _, hne⟩, hk⟩
  refine ⟨ha, hg, hbad, ?_⟩
  let C : ℝ := (h - 1).choose (t - 1)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have ho : 0 < (Ω.card : ℝ) := by
    dsimp only [Ω]
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hth
  have heq : (Ω.card : ℝ) * t = (h : ℝ) * C := by
    dsimp only [Ω, C]
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact_mod_cast (show h.choose t * t = h * (h - 1).choose (t - 1) by
      simpa using (Nat.choose_mul (n := h) ht))
  have scale (a : ℝ) : a * t / h * (Ω.card : ℝ) = C * a := by
    rw [div_mul_eq_mul_div, div_eq_iff hR.ne']
    linear_combination a * heq
  let N := fun (i : Fin h) (j : Fin m) =>
    ((Ω.filter (fun r => i ∈ r ∧ keep r j)).card : ℝ)
  have hn (i : Fin h) (j : Fin m) : 0 ≤ N i j := by dsimp [N]; positivity
  have total (Z : Matrix (Fin h) (Fin m) ℝ) :
      avg (fun r => z r Z) = (∑ j, ∑ i, N i j * (Z i j)^2) / (Ω.card : ℝ) := by
    dsimp only [avg, z, N]
    rw [rowTotal Ω keep Z]
  constructor
  · rw [total, le_div_iff₀ ho]
    calc
      _ = C / 8 * (δ * H / 2) := by
        calc
          _ = δ * H / 16 * t / h * (Ω.card : ℝ) := by ring
          _ = _ := by rw [scale]; ring
      _ ≤ C / 8 * ∑ j, if light j then g j else 0 :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        by_cases hj : light j
        · simp only [hj, ↓reduceIte]
          dsimp only [g]
          rw [natCast_card_filter, mul_sum]
          refine sum_le_sum fun i _ => ?_
          by_cases hi : X i j ≠ 0 ∧ F i j = 0
          · have hb := hbad i j hi.2 hj
            have hp := card_filter_add_card_filter_not (s := Ω.filter (fun r => i ∈ r))
              (fun r => keep r j)
            rw [filter_filter, filter_filter, rowOne ht i] at hp
            rw [rowOne ht i] at hb
            have hn' : C ≤ 2 * N i j := by
              dsimp only [C, N]
              exact_mod_cast (show (h - 1).choose (t - 1) ≤
                2 * (Ω.filter (fun r => i ∈ r ∧ keep r j)).card by omega)
            have hx' := ((hx i j).resolve_left hi.1).1
            have hx2 : (1 : ℝ) / 4 ≤ (X i j)^2 := by nlinarith
            simp [hi.1, hi.2]
            linarith only [hn', mul_le_mul_of_nonneg_left hx2 (hn i j)]
          · simp only [hi, ↓reduceIte, mul_zero]
            exact mul_nonneg (hn i j) (sq_nonneg _)
        · simp only [hj, ↓reduceIte, mul_zero]
          exact sum_nonneg fun i _ => mul_nonneg (hn i j) (sq_nonneg _)
  · have hex : energy X ≤ H := by
      dsimp only [energy, H, d]
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [natCast_card_filter]
      refine sum_le_sum fun i _ => ?_
      exact rowSquare (X i j) (hx i j)
    rw [total, div_le_iff₀ ho]
    calc
      _ ≤ C * energy (X - B - F) := by
        dsimp only [energy]
        rw [sum_comm (s := (univ : Finset (Fin h))) (t := (univ : Finset (Fin m))), mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        by_cases hi : F i j = 0
        · have hv : N i j ≤ C := by
            dsimp only [N, C]
            rw [← rowOne ht i]
            exact Nat.cast_le.mpr (card_le_card fun r hr =>
              mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩)
          simp only [Matrix.sub_apply, hi, sub_zero]
          exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)
        · have hv : N i j = 0 := by
            have he : Ω.filter (fun r => i ∈ r ∧ keep r j) = ∅ := by
              refine eq_empty_iff_forall_notMem.mpr fun r hr => ?_
              exact hi ((mem_filter.mp hr).2.2 i (mem_filter.mp hr).2.1)
            simp [N, he]
          rw [hv, zero_mul]
          exact mul_nonneg hc (sq_nonneg _)
      _ ≤ C * (δ / 32 * H) := mul_le_mul_of_nonneg_left
        (herr.trans (mul_le_mul_of_nonneg_left hex (by positivity))) hc
      _ = _ := by
        calc
          _ = δ * H / 32 * t / h * (Ω.card : ℝ) := by rw [scale]; ring
          _ = _ := by ring
