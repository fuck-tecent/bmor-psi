import Mathlib
import Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation.KloostermanBounds

namespace Fkm2014Kl

open Finset KcSqrtLogInterval KcSqrtLogCutoff

lemma abs_prod_moebius_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    |∏ i ∈ s, (ArithmeticFunction.moebius (f i) : ℝ)| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 : |(ArithmeticFunction.moebius (f a) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := f a)
    calc |(ArithmeticFunction.moebius (f a) : ℝ)| * |∏ i ∈ s, (ArithmeticFunction.moebius (f i) : ℝ)|
        ≤ 1 * 1 := mul_le_mul h1 ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-! ## Section 5: Combinatorics and Heath-Brown dyadic box decomposition -/

lemma greedy_subset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (L R : ℝ)
    (hL : 0 < L) (hnn : ∀ i ∈ s, 0 ≤ f i) (hstep : ∀ i ∈ s, f i ≤ R - L) (hsum : L ≤ ∑ i ∈ s, f i) :
    ∃ t ⊆ s, L ≤ ∑ i ∈ t, f i ∧ ∑ i ∈ t, f i ≤ R := by
  induction s using Finset.induction_on with
  | empty => simp at hsum; linarith
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    by_cases hs : L ≤ ∑ i ∈ s, f i
    · obtain ⟨t, hts, h1, h2⟩ := ih
        (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
        (fun i hi => hstep i (Finset.mem_insert_of_mem hi)) hs
      exact ⟨t, Finset.Subset.trans hts (Finset.subset_insert a s), h1, h2⟩
    · refine ⟨insert a s, Finset.Subset.refl _, ?_, ?_⟩
      · rw [Finset.sum_insert ha]; exact hsum
      · rw [Finset.sum_insert ha]
        have ha_le := hstep a (Finset.mem_insert_self a s)
        linarith

lemma hb_combinatorics {k : ℕ} (hk : k ≤ 3) (u v : Fin k → ℝ) (L R : ℝ)
    (hL : 0 < L) (hLR : L ≤ R - L)
    (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ i, 0 ≤ v i)
    (hu_le : ∀ i, u i ≤ R - L)
    (hΦ_ge : L ≤ (∑ i, u i) + (∑ i, v i))
    (h3R : (∑ i, u i) + (∑ i, v i) < 3 * R) :
    (∃ Su Sv : Finset (Fin k),
      L ≤ (∑ i ∈ Su, u i) + (∑ i ∈ Sv, v i) ∧ (∑ i ∈ Su, u i) + (∑ i ∈ Sv, v i) ≤ R) ∨
    (∃ r : Fin k, (∑ i, u i) + (∑ i, v i) - v r < L) ∨
    (∃ r₁ r₂ : Fin k, r₁ ≠ r₂ ∧ R < v r₁ ∧ R < v r₂ ∧
      (∑ i, u i) + (∑ i, v i) - v r₁ - v r₂ < L) := by
  by_cases hmid : ∃ i : Fin k, L ≤ v i ∧ v i ≤ R
  · obtain ⟨i, h1, h2⟩ := hmid
    left
    exact ⟨∅, {i}, by simpa using h1, by simpa using h2⟩
  · push Not at hmid
    let Vsmall : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i => v i < L)
    let Vbig : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i => R < v i)
    have hdisj : Disjoint Vsmall Vbig := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      linarith
    have hunion : Vsmall ∪ Vbig = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Vsmall, Vbig]
      by_cases h1 : v i < L
      · exact Or.inl h1
      · exact Or.inr (hmid i (le_of_not_gt h1))
    have hv_split : ∑ i : Fin k, v i = (∑ i ∈ Vsmall, v i) + (∑ i ∈ Vbig, v i) := by
      rw [← hunion, Finset.sum_union hdisj]
    by_cases hsmall_ge : L ≤ (∑ i, u i) + (∑ i ∈ Vsmall, v i)
    · left
      let S : Finset (Fin k ⊕ Fin k) :=
        (Finset.univ : Finset (Fin k)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          Vsmall.map ⟨Sum.inr, Sum.inr_injective⟩
      let f : Fin k ⊕ Fin k → ℝ := Sum.elim u v
      have hdisjS : Disjoint ((Finset.univ : Finset (Fin k)).map ⟨Sum.inl, Sum.inl_injective⟩)
          (Vsmall.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨j, _, h⟩
        simp at h
      have hsumS : ∑ x ∈ S, f x = (∑ i, u i) + (∑ i ∈ Vsmall, v i) := by
        dsimp only [S, f]
        rw [Finset.sum_union hdisjS, Finset.sum_map, Finset.sum_map]
        simp
      obtain ⟨t, htS, ht1, ht2⟩ := greedy_subset_sum S f L R hL
        (fun x _ => by cases x with | inl i => exact hu_nn i | inr i => exact hv_nn i)
        (fun x hx => by
          cases x with
          | inl i => exact hu_le i
          | inr i =>
            dsimp only [S] at hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨_, _, h⟩; simp at h
            · rcases Finset.mem_map.mp h2 with ⟨j, hj, h⟩
              simp at h; subst h
              have := (Finset.mem_filter.mp hj).2
              dsimp only [f, Sum.elim]
              linarith)
        (hsumS.symm ▸ hsmall_ge)
      let Su : Finset (Fin k) := Finset.univ.filter (fun i => Sum.inl i ∈ t)
      let Sv : Finset (Fin k) := Finset.univ.filter (fun i => Sum.inr i ∈ t)
      have ht_eq : ∑ x ∈ t, f x = (∑ i ∈ Su, u i) + (∑ i ∈ Sv, v i) := by
        have hpart : t = Su.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Sv.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext x
          cases x with
          | inl i => simp [Su, Sv]
          | inr i => simp [Su, Sv]
        have hdisj_t : Disjoint (Su.map ⟨Sum.inl, Sum.inl_injective⟩)
            (Sv.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
          simp at h
        conv_lhs => rw [hpart, Finset.sum_union hdisj_t, Finset.sum_map, Finset.sum_map]
        simp [f]
      exact ⟨Su, Sv, ht_eq ▸ ht1, ht_eq ▸ ht2⟩
    · right
      have hsmall_lt : (∑ i, u i) + (∑ i ∈ Vsmall, v i) < L := lt_of_not_ge hsmall_ge
      have hcard_lt3 : Vbig.card < 3 := by
        by_contra hge3
        have h3 : 3 ≤ Vbig.card := by omega
        have hsum_big : (Vbig.card : ℝ) * R < ∑ i ∈ Vbig, v i := by
          have hne : Vbig.Nonempty := Finset.card_pos.mp (by omega)
          calc (Vbig.card : ℝ) * R = ∑ _i ∈ Vbig, R := by rw [Finset.sum_const, nsmul_eq_mul]
            _ < ∑ i ∈ Vbig, v i := Finset.sum_lt_sum_of_nonempty hne (fun i hi => (Finset.mem_filter.mp hi).2)
        have h3R' : 3 * R ≤ (Vbig.card : ℝ) * R :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by linarith)
        have hnn_rest : 0 ≤ (∑ i, u i) + (∑ i ∈ Vsmall, v i) :=
          (add_nonneg (Finset.sum_nonneg (fun i _ => hu_nn i)) (Finset.sum_nonneg (fun i _ => hv_nn i)))
        linarith
      have hcard_ne0 : Vbig.card ≠ 0 := by
        intro h0
        have hemp : Vbig = ∅ := Finset.card_eq_zero.mp h0
        rw [hemp, Finset.sum_empty, add_zero] at hv_split
        linarith
      have hcases : Vbig.card = 1 ∨ Vbig.card = 2 := by omega
      rcases hcases with h1 | h2
      · left
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
        refine ⟨r, ?_⟩
        rw [hr, Finset.sum_singleton] at hv_split
        linarith
      · right
        obtain ⟨r₁, r₂, hne, hr⟩ := Finset.card_eq_two.mp h2
        have hr₁ : R < v r₁ := (Finset.mem_filter.mp (show r₁ ∈ Vbig by rw [hr]; exact Finset.mem_insert_self r₁ {r₂})).2
        have hr₂ : R < v r₂ := (Finset.mem_filter.mp (show r₂ ∈ Vbig by rw [hr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))).2
        refine ⟨r₁, r₂, hne, hr₁, hr₂, ?_⟩
        rw [hr, Finset.sum_pair hne] at hv_split
        linarith

def dyad (U e : ℕ) : Finset ℕ := Finset.Ico (2 ^ e) (min (2 ^ (e + 1)) (U + 1))

lemma dyad_card_le (U e : ℕ) : (dyad U e).card ≤ 2 ^ e := by
  dsimp only [dyad]
  rw [Nat.card_Ico]
  have h1 : min (2 ^ (e + 1)) (U + 1) ≤ 2 ^ (e + 1) := min_le_left _ _
  have h2 : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ, mul_two]
  calc min (2 ^ (e + 1)) (U + 1) - 2 ^ e
      ≤ 2 ^ (e + 1) - 2 ^ e := Nat.sub_le_sub_right h1 (2 ^ e)
    _ = 2 ^ e := by rw [h2, Nat.add_sub_cancel_left]

lemma dyad_mem_bounds {U e x : ℕ} (hx : x ∈ dyad U e) :
    2 ^ e ≤ x ∧ x < 2 ^ (e + 1) ∧ x ≤ U := by
  have h := Finset.mem_Ico.mp hx
  have h2 := Nat.lt_min.mp h.2
  exact ⟨h.1, h2.1, by omega⟩

lemma dyad_disjoint (U : ℕ) :
    Set.PairwiseDisjoint (Finset.range (Nat.log 2 U + 1) : Set ℕ) (dyad U) := by
  intro e₁ _ e₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x h1 h2
  have hb1 := dyad_mem_bounds h1
  have hb2 := dyad_mem_bounds h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (e₁ + 1) ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · have hpow : 2 ^ (e₂ + 1) ≤ 2 ^ e₁ := Nat.pow_le_pow_right (by norm_num) hgt
    omega

lemma dyad_biUnion_eq (U E : ℕ) (hUE : U < 2 ^ E) :
    (Finset.range E).biUnion (dyad U) = Finset.Icc 1 U := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨e, _, hx⟩
    have hb := dyad_mem_bounds hx
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
    exact ⟨by omega, hb.2.2⟩
  · rintro ⟨hx1, hxU⟩
    refine ⟨Nat.log 2 x, ?_, ?_⟩
    · have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 ^ Nat.log 2 x < 2 ^ E := lt_of_le_of_lt (le_trans h1 hxU) hUE
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    · refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
        Nat.lt_min.mpr ⟨Nat.lt_pow_succ_log_self (by norm_num) x, by omega⟩⟩

lemma sum_piFinset_biUnion {j : ℕ} {α : Type*} [AddCommMonoid α]
    (E : ℕ) (U : Fin j → ℕ) (hUE : ∀ i, U i < 2 ^ E)
    (f : (Fin j → ℕ) → α) :
    ∑ x ∈ Fintype.piFinset (fun i : Fin j => Finset.Icc 1 (U i)), f x =
      ∑ e ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E),
        ∑ x ∈ Fintype.piFinset (fun i : Fin j => dyad (U i) (e i)), f x := by
  have hmaps : ∀ x ∈ Fintype.piFinset (fun i : Fin j => Finset.Icc 1 (U i)),
      (fun i : Fin j => Nat.log 2 (x i)) ∈ Fintype.piFinset (fun _ : Fin j => Finset.range E) := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    intro i
    have hi := Finset.mem_Icc.mp (hx i)
    rw [Finset.mem_range]
    have h1 : 2 ^ Nat.log 2 (x i) ≤ x i := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ Nat.log 2 (x i) < 2 ^ E := lt_of_le_of_lt (le_trans h1 hi.2) (hUE i)
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun e he => Finset.sum_congr ?_ (fun _ _ => rfl))
  ext x
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hx, hlog⟩ i
    have hi := hx i
    have hli : Nat.log 2 (x i) = e i := congrFun hlog i
    refine Finset.mem_Ico.mpr ⟨hli ▸ Nat.pow_log_le_self 2 (by omega),
      Nat.lt_min.mpr ⟨hli ▸ Nat.lt_pow_succ_log_self (by norm_num) (x i), by omega⟩⟩
  · intro hx
    refine ⟨fun i => ?_, funext (fun i => ?_)⟩
    · have hb := dyad_mem_bounds (hx i)
      have h1 : 1 ≤ 2 ^ (e i) := Nat.one_le_pow _ 2 (by norm_num)
      exact ⟨by omega, hb.2.2⟩
    · have hb := dyad_mem_bounds (hx i)
      have h1 : e i ≤ Nat.log 2 (x i) := Nat.le_log_of_pow_le (by norm_num) hb.1
      have h2 : Nat.log 2 (x i) < e i + 1 := Nat.log_lt_of_lt_pow (by omega) hb.2.1
      omega

lemma box_type_I_bound {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (Z X' : ℕ) (hZ : Z ≤ X') (hX'p : X' < p)
    (eu ev : Fin j → ℕ) (r r₀ : Fin j) :
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      (((∏ i : Fin j, 2 ^ (eu i)) * (∏ i ∈ (Finset.univ : Finset (Fin j)).erase r₀, 2 ^ (ev i)) : ℕ) : ℝ) *
        (1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  let BvRest := Fintype.piFinset (fun i : {i : Fin j // i ≠ r₀} => dyad X' (ev i.1))
  let combine : (Fin j → ℕ) → ({i : Fin j // i ≠ r₀} → ℕ) → ℕ → (Fin j → ℕ) :=
    fun _ v' y i => if h : i = r₀ then y else v' ⟨i, h⟩
  have hsplit_v : ∀ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        (if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0) =
      ∑ v' ∈ BvRest, ∑ y ∈ dyad X' (ev r₀),
        (if (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) : ℕ) : ZMod p))
        else 0) := by
    intro u _
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun v _ => (fun i : {i : Fin j // i ≠ r₀} => v i.1, v r₀)) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Fintype.mem_piFinset] at hv
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hv i.1), hv r₀⟩
    · intro v₁ _ v₂ _ heq
      funext i
      by_cases h : i = r₀
      · subst h; exact congrArg Prod.snd heq
      · exact congrFun (congrArg Prod.fst heq) ⟨i, h⟩
    · intro p0 hp0
      have ⟨hp1, hp2⟩ := Finset.mem_product.mp hp0
      rw [Fintype.mem_piFinset] at hp1
      refine ⟨fun i => if h : i = r₀ then p0.2 else p0.1 ⟨i, h⟩, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i; split_ifs with h
        · subst h; exact hp2
        · exact hp1 ⟨i, h⟩
      · ext i
        · simp [i.2]
        · simp
    · intro v _
      have hprod : ∏ i : Fin j, v i = (∏ i : {i : Fin j // i ≠ r₀}, v i.1) * v r₀ := by
        rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ r₀), mul_comm]
        congr 1
        symm
        refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩
        · intro i₁ _ i₂ _ h; exact Subtype.ext h
        · intro i hi; exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hvr : (if h : r = r₀ then v r₀ else v r) = v r := by
        by_cases h : r = r₀
        · subst h; simp
        · simp [h]
      rw [hprod, hvr]
  rw [Finset.sum_congr rfl hsplit_v]
  refine le_trans (norm_sum_le _ _) ?_
  have houter_le : ∀ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ‖∑ v' ∈ BvRest, ∑ y ∈ dyad X' (ev r₀),
        if (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) : ℕ) : ZMod p))
        else 0‖ ≤
      (BvRest.card : ℝ) * (1 + 2 * Real.log (p : ℝ)) ^ 2 *
        Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
    intro u hu
    rw [Fintype.mem_piFinset] at hu
    refine le_trans (norm_sum_le _ _) ?_
    have hper_v' : ∀ v' ∈ BvRest,
        ‖∑ y ∈ dyad X' (ev r₀),
          if (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) : ℕ) : ZMod p))
          else 0‖ ≤
        (1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
      intro v' hv'
      rw [Fintype.mem_piFinset] at hv'
      let d := (∏ i : Fin j, u i) * (∏ i : {i : Fin j // i ≠ r₀}, v' i)
      have hd_pos : 1 ≤ d := by
        dsimp only [d]
        have h1 : 1 ≤ ∏ i : Fin j, u i := Finset.one_le_prod' (fun i _ => by
          have hb := dyad_mem_bounds (hu i); have := Nat.one_le_pow (eu i) 2 (by norm_num); omega)
        have h2 : 1 ≤ ∏ i : {i : Fin j // i ≠ r₀}, v' i := Finset.one_le_prod' (fun i _ => by
          have hb := dyad_mem_bounds (hv' i); have := Nat.one_le_pow (ev i.1) 2 (by norm_num); omega)
        exact Nat.mul_pos h1 h2
      by_cases hdX : X' < d
      · have hz : ∑ y ∈ dyad X' (ev r₀),
            (if (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                  Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
                normKl p (c * (((∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) : ℕ) : ZMod p))
            else 0) = 0 := by
          refine Finset.sum_eq_zero (fun y hy => ?_)
          have hy1 : 1 ≤ y := by
            have hb := dyad_mem_bounds hy; have := Nat.one_le_pow (ev r₀) 2 (by norm_num); omega
          have hgt : ¬ (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X' := by
            have h1 : d ≤ d * y := Nat.le_mul_of_pos_right d hy1
            dsimp only [d] at h1; rw [mul_assoc] at h1; omega
          rw [if_neg hgt]
        rw [hz, norm_zero]; positivity
      · have hd_lt_p : d < p := by omega
        have hd_ne : (d : ZMod p) ≠ 0 := by
          intro hz; have hv := ZMod.val_natCast_of_lt hd_lt_p; rw [hz, ZMod.val_zero] at hv; omega
        have hcd : c * (d : ZMod p) ≠ 0 := mul_ne_zero hc hd_ne
        let A := 2 ^ (ev r₀)
        let B := min (min (2 ^ (ev r₀ + 1)) (X' + 1)) (X' / d + 1)
        have hA1 : 1 ≤ A := Nat.one_le_pow _ 2 (by norm_num)
        have hBp : B ≤ p := by dsimp only [B]; omega
        have hmu_le : |∏ i : Fin j, (ArithmeticFunction.moebius (u i) : ℝ)| ≤ 1 :=
          abs_prod_moebius_le_one Finset.univ u
        have hfilt_eq : (dyad X' (ev r₀)).filter
            (fun y => (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X') = Finset.Ico A B := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_Ico, dyad, A, B]
          constructor
          · rintro ⟨⟨h1, h2⟩, hmul⟩
            have hdy : d * y ≤ X' := by dsimp only [d]; rwa [mul_assoc]
            have hle : y ≤ X' / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hdy)
            exact ⟨h1, Nat.lt_min.mpr ⟨h2, by omega⟩⟩
          · rintro ⟨h1, h2⟩
            have ⟨h2a, h2b⟩ := Nat.lt_min.mp h2
            refine ⟨⟨h1, h2a⟩, ?_⟩
            have hle : y ≤ X' / d := by omega
            have hdy : d * y ≤ X' := le_trans (Nat.mul_le_mul_left d hle) (Nat.mul_div_le X' d)
            dsimp only [d] at hdy; rwa [← mul_assoc]
        rw [← Finset.sum_filter, hfilt_eq]
        have hmuC : ∀ y, (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) : ℕ) : ZMod p)) =
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) : ℝ) : ℂ) *
              (((Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
                normKl p ((c * (d : ZMod p)) * (y : ZMod p))) := by
          intro y
          push_cast
          have harg : c * ((∏ i : Fin j, (u i : ZMod p)) * ((∏ i : {i : Fin j // i ≠ r₀}, (v' i : ZMod p)) * (y : ZMod p))) =
              c * (d : ZMod p) * (y : ZMod p) := by dsimp only [d]; push_cast; ring
          rw [harg]; ring
        simp_rw [hmuC]
        rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hmu_le) ?_
        by_cases hrr₀ : r = r₀
        · simp only [hrr₀, ↓reduceDIte]
          have hab := abel_log_bound A B (p : ℝ)
            (fun y => normKl p ((c * (d : ZMod p)) * (y : ZMod p)))
            (Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)))
            hA1 hp_ge1
            (fun y hy => by have := (Finset.mem_Ico.mp hy).2; exact_mod_cast (show y ≤ p by omega))
            (by positivity)
            (fun t ht => type_I_interval_bound hcd A t (le_trans (Finset.mem_Icc.mp ht).2 hBp))
          refine le_trans hab ?_
          have h1 : 2 * Real.log (p : ℝ) ≤ (1 + 2 * Real.log (p : ℝ)) ^ 2 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right h1
            (show 0 ≤ Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) by positivity)
          linarith
        · simp only [hrr₀, ↓reduceDIte]
          rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hvr_b := dyad_mem_bounds (hv' ⟨r, hrr₀⟩)
          have hvr_ge1 : (1 : ℝ) ≤ (v' ⟨r, hrr₀⟩ : ℝ) := by
            have := Nat.one_le_pow (ev r) 2 (by norm_num); exact_mod_cast (show 1 ≤ v' ⟨r, hrr₀⟩ by omega)
          have hvr_le : Real.log (v' ⟨r, hrr₀⟩ : ℝ) ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by linarith) (by exact_mod_cast (show v' ⟨r, hrr₀⟩ ≤ p by omega))
          rw [abs_of_nonneg (Real.log_nonneg hvr_ge1)]
          have hti := type_I_interval_bound hcd A B hBp
          have h1 : Real.log (p : ℝ) ≤ (1 + 2 * Real.log (p : ℝ)) ^ 2 := by nlinarith
          calc Real.log (v' ⟨r, hrr₀⟩ : ℝ) * ‖∑ y ∈ Finset.Ico A B, normKl p (c * (d : ZMod p) * (y : ZMod p))‖
              ≤ (1 + 2 * Real.log (p : ℝ)) ^ 2 * (Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) :=
                mul_le_mul (le_trans hvr_le h1) hti (norm_nonneg _) (by positivity)
            _ = _ := by ring
    refine le_trans (Finset.sum_le_sum hper_v') ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl
  refine le_trans (Finset.sum_le_sum houter_le) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_u : ((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) ≤
      ((∏ i : Fin j, 2 ^ (eu i) : ℕ) : ℝ) := by
    rw [Fintype.card_piFinset]
    exact_mod_cast Finset.prod_le_prod' (fun i _ => dyad_card_le Z (eu i))
  have hcard_v : (BvRest.card : ℝ) ≤
      ((∏ i ∈ (Finset.univ : Finset (Fin j)).erase r₀, 2 ^ (ev i) : ℕ) : ℝ) := by
    dsimp only [BvRest]
    rw [Fintype.card_piFinset]
    have hprod_eq : ∏ i : {i : Fin j // i ≠ r₀}, (dyad X' (ev i.1)).card =
        ∏ i ∈ (Finset.univ : Finset (Fin j)).erase r₀, (dyad X' (ev i)).card := by
      refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩
      · intro i₁ _ i₂ _ h; exact Subtype.ext h
      · intro i hi; exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hprod_eq]
    exact_mod_cast Finset.prod_le_prod' (fun i _ => dyad_card_le X' (ev i))
  have hmul_card := mul_le_mul hcard_u hcard_v (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  push_cast
  have hnn : 0 ≤ (1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
    positivity
  calc ((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) *
        ((BvRest.card : ℝ) * (1 + 2 * Real.log (p : ℝ)) ^ 2 *
          Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)))
      = (((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) * (BvRest.card : ℝ)) *
          ((1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) := by ring
    _ ≤ ((∏ i : Fin j, ((2 : ℝ) ^ (eu i))) *
          (∏ i ∈ (Finset.univ : Finset (Fin j)).erase r₀, ((2 : ℝ) ^ (ev i)))) *
          ((1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) := by
        exact mul_le_mul_of_nonneg_right (by simpa using hmul_card) hnn
    _ = _ := by ring


lemma box_type_I2_bound {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (Z X' T : ℕ) (hZ : Z ≤ X') (hX'p : X' < p) (hT : 1 ≤ T)
    (eu ev : Fin j → ℕ) (r r₁ r₂ : Fin j) (hr12 : r₁ ≠ r₂) (hrr2 : r ≠ r₂)
    {C_d ε : ℝ} (hCd : 0 < C_d) (hε : 0 < ε)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε) :
    let D : ℕ := (∏ i : Fin j, 2 ^ (eu i)) *
      (∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, 2 ^ (ev i))
    let N₁ : ℕ := 2 ^ (ev r₁)
    let N₂ : ℕ := 2 ^ (ev r₂)
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      (1 + 2 * Real.log (p : ℝ)) ^ 2 *
        (4 * C_d * (p : ℝ) ^ (2 * ε) *
          ((((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ)) +
            (D : ℝ) * (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * ((X' : ℝ) / (T : ℝ) + (X' : ℝ) / (N₁ : ℝ) + 2 * (D : ℝ) * (N₁ : ℝ))) := by
  intro D N₁ N₂
  have hp : p.Prime := Fact.out
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  have hN₁_pos : 1 ≤ N₁ := Nat.one_le_pow _ 2 (by norm_num)
  have hN₂_pos : 1 ≤ N₂ := Nat.one_le_pow _ 2 (by norm_num)
  have hD_pos : 1 ≤ D := by
    dsimp only [D]
    exact Nat.mul_pos (Finset.one_le_prod' (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
      (Finset.one_le_prod' (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
  let Srest := {i : Fin j // i ≠ r₁ ∧ i ≠ r₂}
  let BvRest := Fintype.piFinset (fun i : Srest => dyad X' (ev i.1))
  have hsplit_v : ∀ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        (if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0) =
      ∑ v' ∈ BvRest, ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
        (if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
        else 0) := by
    intro u _
    have hprod_sum : ∑ v' ∈ BvRest, ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
          (if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
          else 0) =
        ∑ q ∈ BvRest ×ˢ (dyad X' (ev r₁) ×ˢ dyad X' (ev r₂)),
          (if (∏ i, u i) * ((∏ i : Srest, q.1 i) * (q.2.1 * q.2.2)) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                Real.log ((if h : r = r₁ then q.2.1 else q.1 ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * ((∏ i : Srest, q.1 i) * (q.2.1 * q.2.2)) : ℕ) : ZMod p))
          else 0) := by
      symm
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_product _ _ _)
    rw [hprod_sum]
    refine Finset.sum_bij (fun v _ => (fun i : Srest => v i.1, (v r₁, v r₂))) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Fintype.mem_piFinset] at hv
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hv i.1),
        Finset.mem_product.mpr ⟨hv r₁, hv r₂⟩⟩
    · intro v₁ _ v₂ _ heq
      funext i
      by_cases h1 : i = r₁
      · subst h1; exact congrArg (fun p => p.2.1) heq
      · by_cases h2 : i = r₂
        · subst h2; exact congrArg (fun p => p.2.2) heq
        · exact congrFun (congrArg Prod.fst heq) ⟨i, h1, h2⟩
    · intro q hq
      have ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have ⟨hq21, hq22⟩ := Finset.mem_product.mp hq2
      rw [Fintype.mem_piFinset] at hq1
      refine ⟨fun i => if h1 : i = r₁ then q.2.1 else if h2 : i = r₂ then q.2.2 else q.1 ⟨i, h1, h2⟩, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        split_ifs with h1 h2
        · subst h1; exact hq21
        · subst h2; exact hq22
        · exact hq1 ⟨i, h1, h2⟩
      · refine Prod.ext (funext (fun i => ?_)) (Prod.ext ?_ ?_)
        · simp [i.2.1, i.2.2]
        · simp
        · simp [hr12.symm]
    · intro v _
      have hprod : ∏ i : Fin j, v i = (∏ i : Srest, v i.1) * (v r₁ * v r₂) := by
        have hmem2 : r₂ ∈ (Finset.univ : Finset (Fin j)).erase r₁ :=
          Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ r₁),
            ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin j)).erase r₁) v hmem2]
        have hbij : ∏ i : Srest, v i.1 =
            ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, v i := by
          refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩
          · intro i₁ _ i₂ _ h; exact Subtype.ext h
          · intro i hi
            have h1 := Finset.mem_erase.mp hi
            have h2 := Finset.mem_erase.mp h1.2
            exact ⟨⟨i, h2.1, h1.1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hbij]; ring
      have hvr : (if h : r = r₁ then v r₁ else v r) = v r := by
        by_cases h : r = r₁
        · subst h; simp
        · simp [h]
      rw [hprod, hvr]
  rw [Finset.sum_congr rfl hsplit_v]
  refine le_trans (norm_sum_le _ _) ?_
  have hper_uv : ∀ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∀ v' ∈ BvRest,
      ‖∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
        if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
        else 0‖ ≤
      (1 + 2 * Real.log (p : ℝ)) ^ 2 *
        (4 * C_d * (p : ℝ) ^ (2 * ε) *
          (((N₁ : ℝ) * (N₂ : ℝ)) / Real.sqrt (p : ℝ) +
            (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * ((X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ))) := by
    intro u hu v' hv'
    rw [Fintype.mem_piFinset] at hu hv'
    let d := (∏ i : Fin j, u i) * (∏ i : Srest, v' i)
    have hd_ge_D : D ≤ d := by
      dsimp only [D, d]
      have h1 : ∏ i : Fin j, 2 ^ (eu i) ≤ ∏ i : Fin j, u i :=
        Finset.prod_le_prod' (fun i _ => (dyad_mem_bounds (hu i)).1)
      have h2 : ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, 2 ^ (ev i) ≤
          ∏ i : Srest, v' i := by
        have hbij : ∏ i : Srest, 2 ^ (ev i.1) =
            ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, 2 ^ (ev i) := by
          refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩
          · intro i₁ _ i₂ _ h; exact Subtype.ext h
          · intro i hi
            have h1 := Finset.mem_erase.mp hi
            have h2 := Finset.mem_erase.mp h1.2
            exact ⟨⟨i, h2.1, h1.1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [← hbij]
        exact Finset.prod_le_prod' (fun i _ => (dyad_mem_bounds (hv' i)).1)
      exact Nat.mul_le_mul h1 h2
    have hd_pos : 1 ≤ d := le_trans hD_pos hd_ge_D
    by_cases hdX : X' < d
    · have hz : ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
          (if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
          else 0) = 0 := by
        refine Finset.sum_eq_zero (fun y₁ hy₁ => Finset.sum_eq_zero (fun y₂ hy₂ => ?_))
        have h1 : 1 ≤ y₁ * y₂ := Nat.mul_pos
          (lt_of_lt_of_le (Nat.one_le_pow _ 2 (by norm_num)) (dyad_mem_bounds hy₁).1)
          (lt_of_lt_of_le (Nat.one_le_pow _ 2 (by norm_num)) (dyad_mem_bounds hy₂).1)
        have hgt : ¬ (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' := by
          have h2 : d ≤ d * (y₁ * y₂) := Nat.le_mul_of_pos_right d h1
          dsimp only [d] at h2; rw [mul_assoc] at h2; omega
        rw [if_neg hgt]
      rw [hz, norm_zero]; positivity
    · have hd_lt_p : d < p := by omega
      have hd_ne : (d : ZMod p) ≠ 0 := by
        intro hz; have hv := ZMod.val_natCast_of_lt hd_lt_p; rw [hz, ZMod.val_zero] at hv; omega
      have hcd : c * (d : ZMod p) ≠ 0 := mul_ne_zero hc hd_ne
      have hmu_le : |∏ i : Fin j, (ArithmeticFunction.moebius (u i) : ℝ)| ≤ 1 :=
        abs_prod_moebius_le_one Finset.univ u
      have hiff : ∀ y₁ y₂, ((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' ↔ y₁ * y₂ ≤ X' / d) := by
        intro y₁ y₂
        rw [Nat.le_div_iff_mul_le hd_pos, mul_comm (y₁ * y₂) d]
        dsimp only [d]; rw [mul_assoc]
      let useLog : Bool := decide (r = r₁)
      have hrew : ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
            (if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                  Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
                normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
            else 0) =
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) : ℝ) : ℂ) *
            ((if h : r = r₁ then (1 : ℂ) else ((Real.log (v' ⟨r, h, hrr2⟩ : ℝ) : ℝ) : ℂ)) *
              ∑ y₁ ∈ dyad X' (ev r₁),
                (if useLog then ((Real.log (y₁ : ℝ) : ℝ) : ℂ) else 1) *
                  ∑ y₂ ∈ (dyad X' (ev r₂)).filter (fun y₂ => y₁ * y₂ ≤ X' / d),
                    normKl p ((c * (d : ZMod p)) * (y₁ : ZMod p) * (y₂ : ZMod p))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y₁ _ => ?_)
        rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y₂ _ => ?_)
        by_cases hle : (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X'
        · have hle' : y₁ * y₂ ≤ X' / d := (hiff y₁ y₂).mp hle
          simp only [hle, hle', ↓reduceIte]
          have harg : c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p) =
              c * (d : ZMod p) * (y₁ : ZMod p) * (y₂ : ZMod p) := by
            dsimp only [d]; push_cast; ring
          rw [harg]
          by_cases hr1 : r = r₁
          · simp only [useLog, hr1, decide_true, ↓reduceDIte, ↓reduceIte]; push_cast; ring
          · simp only [useLog, hr1, decide_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; push_cast; ring
        · have hle' : ¬ y₁ * y₂ ≤ X' / d := fun h => hle ((hiff y₁ y₂).mpr h)
          simp only [hle, hle', ↓reduceIte, mul_zero]
      rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans (mul_le_of_le_one_left (by positivity) hmu_le) ?_
      have hlog_pref : ‖(if h : r = r₁ then (1 : ℂ) else ((Real.log (v' ⟨r, h, hrr2⟩ : ℝ) : ℝ) : ℂ))‖ ≤
          1 + 2 * Real.log (p : ℝ) := by
        split_ifs with hr1
        · rw [norm_one]; linarith
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have hvb := dyad_mem_bounds (hv' ⟨r, hr1, hrr2⟩)
          have hv1 : (1 : ℝ) ≤ (v' ⟨r, hr1, hrr2⟩ : ℝ) := by
            have := Nat.one_le_pow (ev r) 2 (by norm_num); exact_mod_cast (show 1 ≤ v' ⟨r, hr1, hrr2⟩ by omega)
          have hvle : Real.log (v' ⟨r, hr1, hrr2⟩ : ℝ) ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by linarith) (by exact_mod_cast (show v' ⟨r, hr1, hrr2⟩ ≤ p by omega))
          rw [abs_of_nonneg (Real.log_nonneg hv1)]; linarith
      let N₁' := min (2 ^ (ev r₁ + 1)) (X' + 1)
      let N₂' := min (2 ^ (ev r₂ + 1)) (X' + 1)
      have hhyp := type_I2_hyperbola_bound hcd (X' / d) N₁ N₁' N₂ N₂' T
        hN₁_pos (by dsimp only [N₁']; omega)
        (by dsimp only [N₁', N₁]; rw [pow_succ]; omega)
        hN₂_pos (by dsimp only [N₂']; omega)
        hT (lt_of_le_of_lt (Nat.div_le_self X' d) hX'p) useLog hCd hε hDiv
      have hL1_le : ((N₁' - N₁ : ℕ) : ℝ) ≤ (N₁ : ℝ) := by
        dsimp only [N₁', N₁]; exact_mod_cast (show min (2 ^ (ev r₁ + 1)) (X' + 1) - 2 ^ (ev r₁) ≤ 2 ^ (ev r₁) by rw [pow_succ]; omega)
      have hL2_le : ((N₂' - N₂ : ℕ) : ℝ) ≤ (N₂ : ℝ) := by
        dsimp only [N₂', N₂]; exact_mod_cast (show min (2 ^ (ev r₂ + 1)) (X' + 1) - 2 ^ (ev r₂) ≤ 2 ^ (ev r₂) by rw [pow_succ]; omega)
      have hXd_le : ((X' / d : ℕ) : ℝ) ≤ (X' : ℝ) / (D : ℝ) := by
        have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
        have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        calc ((X' / d : ℕ) : ℝ) ≤ (X' : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self X' d
          _ ≤ (X' : ℝ) / (D : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg X') hD_posR (by exact_mod_cast hd_ge_D)
      have hbdry_le : ((N₁' - N₁ : ℕ) : ℝ) * (((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
            ((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2) ≤
          (X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ) := by
        have hN₁R : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_pos
        have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
        have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
        have h1 : ((N₁' - N₁ : ℕ) : ℝ) * (((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
              ((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2) ≤
            (N₁ : ℝ) * (((X' : ℝ) / (D : ℝ)) / ((N₁ : ℝ) * (T : ℝ)) +
              ((X' : ℝ) / (D : ℝ)) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2) := by
          gcongr
        refine le_trans h1 (le_of_eq ?_)
        field_simp [hN₁R.ne', hTR.ne', hDR.ne']
      have hmain_le : 4 * C_d * (p : ℝ) ^ (2 * ε) *
            ((((N₁' - N₁ : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
              (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * (((N₁' - N₁ : ℕ) : ℝ) * (((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
            ((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2)) ≤
          4 * C_d * (p : ℝ) ^ (2 * ε) *
            (((N₁ : ℝ) * (N₂ : ℝ)) / Real.sqrt (p : ℝ) +
              (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * ((X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ)) := by
        gcongr
      calc ‖(if h : r = r₁ then (1 : ℂ) else ((Real.log (v' ⟨r, h, hrr2⟩ : ℝ) : ℝ) : ℂ))‖ *
            ‖∑ y₁ ∈ dyad X' (ev r₁),
              (if useLog then ((Real.log (y₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ y₂ ∈ (dyad X' (ev r₂)).filter (fun y₂ => y₁ * y₂ ≤ X' / d),
                  normKl p ((c * (d : ZMod p)) * (y₁ : ZMod p) * (y₂ : ZMod p))‖
          ≤ (1 + 2 * Real.log (p : ℝ)) * ((1 + 2 * Real.log (p : ℝ)) *
              (4 * C_d * (p : ℝ) ^ (2 * ε) *
                (((N₁ : ℝ) * (N₂ : ℝ)) / Real.sqrt (p : ℝ) +
                  (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
                2 * ((X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ)))) :=
            mul_le_mul hlog_pref (le_trans hhyp (mul_le_mul_of_nonneg_left hmain_le (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hsum_bd : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
        ‖∑ v' ∈ BvRest, ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
          if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
          else 0‖ ≤
      (D : ℝ) * ((1 + 2 * Real.log (p : ℝ)) ^ 2 *
        (4 * C_d * (p : ℝ) ^ (2 * ε) *
          (((N₁ : ℝ) * (N₂ : ℝ)) / Real.sqrt (p : ℝ) +
            (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * ((X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ)))) := by
    have hstep1 : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
          ‖∑ v' ∈ BvRest, ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
            if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                  Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
                normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
            else 0‖ ≤
        ((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) * ((BvRest.card : ℝ) *
          ((1 + 2 * Real.log (p : ℝ)) ^ 2 *
            (4 * C_d * (p : ℝ) ^ (2 * ε) *
              (((N₁ : ℝ) * (N₂ : ℝ)) / Real.sqrt (p : ℝ) +
                (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
              2 * ((X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ))))) := by
      refine le_trans (Finset.sum_le_sum (fun u hu => le_trans (norm_sum_le _ _)
        (le_trans (Finset.sum_le_sum (fun v' hv' => hper_uv u hu v' hv'))
          (by rw [Finset.sum_const, nsmul_eq_mul])))) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_D : ((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) * (BvRest.card : ℝ) ≤ (D : ℝ) := by
      have hcu : (Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card ≤ ∏ i : Fin j, 2 ^ (eu i) := by
        rw [Fintype.card_piFinset]; exact Finset.prod_le_prod' (fun i _ => dyad_card_le Z (eu i))
      have hcv : BvRest.card ≤ ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, 2 ^ (ev i) := by
        dsimp only [BvRest]; rw [Fintype.card_piFinset]
        have hbij : ∏ i : Srest, (dyad X' (ev i.1)).card =
            ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, (dyad X' (ev i)).card := by
          refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩
          · intro i₁ _ i₂ _ h; exact Subtype.ext h
          · intro i hi
            have h1 := Finset.mem_erase.mp hi
            have h2 := Finset.mem_erase.mp h1.2
            exact ⟨⟨i, h2.1, h1.1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hbij]
        exact Finset.prod_le_prod' (fun i _ => dyad_card_le X' (ev i))
      exact_mod_cast Nat.mul_le_mul hcu hcv
    refine le_trans hstep1 ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard_D (by positivity)
  refine le_trans hsum_bd (le_of_eq ?_)
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  push_cast
  field_simp [hDR]

lemma box_type_II_bound {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (hj : j ≤ 3) (Z X' : ℕ) (hZ : Z ≤ X') (hX'p : X' < p)
    (eu ev : Fin j → ℕ) (r : Fin j) (Su Sv : Finset (Fin j))
    {C_d ε : ℝ} (hCd : 1 ≤ C_d) (hε : 0 < ε)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε) :
    let M : ℕ := (∏ i ∈ Su, 2 ^ (eu i)) * (∏ i ∈ Sv, 2 ^ (ev i))
    let N : ℕ := (∏ i ∈ Suᶜ, 2 ^ (eu i)) * (∏ i ∈ Svᶜ, 2 ^ (ev i))
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (1 + Real.log (p : ℝ)) ^ 2 *
        (4096 * Real.sqrt (M : ℝ) * (N : ℝ) +
          4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt (3 + 2 * Real.log (p : ℝ))) := by
  intro M N
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  have hM_pos : 1 ≤ M := Nat.mul_pos
    (Finset.one_le_prod' (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
    (Finset.one_le_prod' (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
  have hN_pos : 1 ≤ N := Nat.mul_pos
    (Finset.one_le_prod' (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
    (Finset.one_le_prod' (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
  let BA := Fintype.piFinset (fun i : {i : Fin j // i ∈ Su} => dyad Z (eu i.1)) ×ˢ
            Fintype.piFinset (fun i : {i : Fin j // i ∈ Sv} => dyad X' (ev i.1))
  let BB := Fintype.piFinset (fun i : {i : Fin j // i ∈ Suᶜ} => dyad Z (eu i.1)) ×ˢ
            Fintype.piFinset (fun i : {i : Fin j // i ∈ Svᶜ} => dyad X' (ev i.1))
  let prodA : (({i : Fin j // i ∈ Su} → ℕ) × ({i : Fin j // i ∈ Sv} → ℕ)) → ℕ :=
    fun q => (∏ i : {i : Fin j // i ∈ Su}, q.1 i) * (∏ i : {i : Fin j // i ∈ Sv}, q.2 i)
  let prodB : (({i : Fin j // i ∈ Suᶜ} → ℕ) × ({i : Fin j // i ∈ Svᶜ} → ℕ)) → ℕ :=
    fun q => (∏ i : {i : Fin j // i ∈ Suᶜ}, q.1 i) * (∏ i : {i : Fin j // i ∈ Svᶜ}, q.2 i)
  let wA : (({i : Fin j // i ∈ Su} → ℕ) × ({i : Fin j // i ∈ Sv} → ℕ)) → ℂ :=
    fun q => (((∏ i : {i : Fin j // i ∈ Su}, (ArithmeticFunction.moebius (q.1 i) : ℝ)) *
      (if h : r ∈ Sv then Real.log (q.2 ⟨r, h⟩ : ℝ) else 1) : ℝ) : ℂ)
  let wB : (({i : Fin j // i ∈ Suᶜ} → ℕ) × ({i : Fin j // i ∈ Svᶜ} → ℕ)) → ℂ :=
    fun q => (((∏ i : {i : Fin j // i ∈ Suᶜ}, (ArithmeticFunction.moebius (q.1 i) : ℝ)) *
      (if h : r ∈ Svᶜ then Real.log (q.2 ⟨r, h⟩ : ℝ) else 1) : ℝ) : ℂ)
  let I := Finset.Ico M (min p (128 * M))
  let J := Finset.Ico N (min p (128 * N))
  let α : ℕ → ℂ := fun m => ∑ q ∈ BA.filter (fun q => prodA q = m), wA q
  let β : ℕ → ℂ := fun n => ∑ q ∈ BB.filter (fun q => prodB q = n), wB q
  have hsum_eq : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
        ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
          (if (∏ i, u i) * (∏ i, v i) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
          else 0) =
      ∑ m ∈ I, ∑ n ∈ J,
        if m * n ≤ X' then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0 := by
    have hsplit : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
          ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
            (if (∏ i, u i) * (∏ i, v i) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
                normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
            else 0) =
        ∑ qA ∈ BA, ∑ qB ∈ BB,
          if prodA qA * prodB qB ≤ X' then
            wA qA * wB qB * normKl p (c * (prodA qA : ZMod p) * (prodB qB : ZMod p))
          else 0 := by
      rw [← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_bij (fun uv _ =>
          ((fun i : {i : Fin j // i ∈ Su} => uv.1 i.1, fun i : {i : Fin j // i ∈ Sv} => uv.2 i.1),
           (fun i : {i : Fin j // i ∈ Suᶜ} => uv.1 i.1, fun i : {i : Fin j // i ∈ Svᶜ} => uv.2 i.1)))
        ?_ ?_ ?_ ?_
      · intro uv huv
        have ⟨hu, hv⟩ := Finset.mem_product.mp huv
        rw [Fintype.mem_piFinset] at hu hv
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hu i.1), Fintype.mem_piFinset.mpr (fun i => hv i.1)⟩,
           Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hu i.1), Fintype.mem_piFinset.mpr (fun i => hv i.1)⟩⟩
      · intro uv₁ _ uv₂ _ heq
        refine Prod.ext (funext (fun i => ?_)) (funext (fun i => ?_))
        · by_cases hi : i ∈ Su
          · exact congrFun (congrArg (fun x => x.1.1) heq) ⟨i, hi⟩
          · exact congrFun (congrArg (fun x => x.2.1) heq) ⟨i, Finset.mem_compl.mpr hi⟩
        · by_cases hi : i ∈ Sv
          · exact congrFun (congrArg (fun x => x.1.2) heq) ⟨i, hi⟩
          · exact congrFun (congrArg (fun x => x.2.2) heq) ⟨i, Finset.mem_compl.mpr hi⟩
      · intro q hq
        have ⟨hqA, hqB⟩ := Finset.mem_product.mp hq
        have ⟨hAu, hAv⟩ := Finset.mem_product.mp hqA
        have ⟨hBu, hBv⟩ := Finset.mem_product.mp hqB
        rw [Fintype.mem_piFinset] at hAu hAv hBu hBv
        refine ⟨(fun i => if hi : i ∈ Su then q.1.1 ⟨i, hi⟩ else q.2.1 ⟨i, Finset.mem_compl.mpr hi⟩,
                 fun i => if hi : i ∈ Sv then q.1.2 ⟨i, hi⟩ else q.2.2 ⟨i, Finset.mem_compl.mpr hi⟩), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),
            Fintype.mem_piFinset.mpr (fun i => ?_)⟩
          · dsimp only
            by_cases hi : i ∈ Su
            · simp only [hi, ↓reduceDIte]; exact hAu ⟨i, hi⟩
            · simp only [hi, ↓reduceDIte]; exact hBu ⟨i, Finset.mem_compl.mpr hi⟩
          · dsimp only
            by_cases hi : i ∈ Sv
            · simp only [hi, ↓reduceDIte]; exact hAv ⟨i, hi⟩
            · simp only [hi, ↓reduceDIte]; exact hBv ⟨i, Finset.mem_compl.mpr hi⟩
        · refine Prod.ext (Prod.ext (funext (fun i => by simp [i.2])) (funext (fun i => by simp [i.2])))
            (Prod.ext (funext (fun i => by simp [Finset.mem_compl.mp i.2]))
              (funext (fun i => by simp [Finset.mem_compl.mp i.2])))
      · intro uv _
        have hpu : ∏ i : Fin j, uv.1 i =
            (∏ i : {i : Fin j // i ∈ Su}, uv.1 i.1) * (∏ i : {i : Fin j // i ∈ Suᶜ}, uv.1 i.1) := by
          rw [← Finset.prod_mul_prod_compl Su uv.1]
          congr 1
          · exact (Finset.prod_coe_sort Su uv.1).symm
          · exact (Finset.prod_coe_sort Suᶜ uv.1).symm
        have hpv : ∏ i : Fin j, uv.2 i =
            (∏ i : {i : Fin j // i ∈ Sv}, uv.2 i.1) * (∏ i : {i : Fin j // i ∈ Svᶜ}, uv.2 i.1) := by
          rw [← Finset.prod_mul_prod_compl Sv uv.2]
          congr 1
          · exact (Finset.prod_coe_sort Sv uv.2).symm
          · exact (Finset.prod_coe_sort Svᶜ uv.2).symm
        have hprod_eq : (∏ i, uv.1 i) * (∏ i, uv.2 i) =
            prodA (fun i : {i : Fin j // i ∈ Su} => uv.1 i.1, fun i : {i : Fin j // i ∈ Sv} => uv.2 i.1) *
            prodB (fun i : {i : Fin j // i ∈ Suᶜ} => uv.1 i.1, fun i : {i : Fin j // i ∈ Svᶜ} => uv.2 i.1) := by
          dsimp only [prodA, prodB]; rw [hpu, hpv]; ring
        have hmu_eq : ∏ i : Fin j, (ArithmeticFunction.moebius (uv.1 i) : ℝ) =
            (∏ i : {i : Fin j // i ∈ Su}, (ArithmeticFunction.moebius (uv.1 i.1) : ℝ)) *
            (∏ i : {i : Fin j // i ∈ Suᶜ}, (ArithmeticFunction.moebius (uv.1 i.1) : ℝ)) := by
          rw [← Finset.prod_mul_prod_compl Su (fun i => (ArithmeticFunction.moebius (uv.1 i) : ℝ))]
          congr 1
          · exact (Finset.prod_coe_sort Su (fun i => (ArithmeticFunction.moebius (uv.1 i) : ℝ))).symm
          · exact (Finset.prod_coe_sort Suᶜ (fun i => (ArithmeticFunction.moebius (uv.1 i) : ℝ))).symm
        have hlog_eq : Real.log (uv.2 r : ℝ) =
            (if h : r ∈ Sv then Real.log (uv.2 r : ℝ) else 1) *
            (if h : r ∈ Svᶜ then Real.log (uv.2 r : ℝ) else 1) := by
          by_cases hr : r ∈ Sv
          · have hrc : r ∉ Svᶜ := by simp [hr]
            simp [hr, hrc]
          · have hrc : r ∈ Svᶜ := Finset.mem_compl.mpr hr
            simp [hr, hrc]
        rw [hprod_eq]
        split_ifs with hle
        · dsimp only [wA, wB]
          rw [hmu_eq, hlog_eq]
          by_cases hr : r ∈ Sv
          · have hrc : r ∉ Svᶜ := by simp [hr]
            simp only [hr, hrc, ↓reduceDIte]
            apply congrArg₂ (· * ·)
            · rw [← Complex.ofReal_mul]; congr 1; ring
            · congr 1; rw [Nat.cast_mul, mul_assoc]
          · have hrc : r ∈ Svᶜ := Finset.mem_compl.mpr hr
            simp only [hr, hrc, ↓reduceDIte]
            apply congrArg₂ (· * ·)
            · rw [← Complex.ofReal_mul]; congr 1; ring
            · congr 1; rw [Nat.cast_mul, mul_assoc]
        · rfl
    rw [hsplit]
    have hboundsA : ∀ qA ∈ BA, M ≤ prodA qA ∧ prodA qA < 128 * M := by
      intro qA hqA
      have ⟨hAu, hAv⟩ := Finset.mem_product.mp hqA
      rw [Fintype.mem_piFinset] at hAu hAv
      have h1 : ∏ i ∈ Su, 2 ^ (eu i) ≤ ∏ i : {i : Fin j // i ∈ Su}, qA.1 i := by
        rw [← Finset.prod_coe_sort Su (fun i => 2 ^ (eu i))]
        exact Finset.prod_le_prod' (fun i _ => (dyad_mem_bounds (hAu i)).1)
      have h2 : ∏ i ∈ Sv, 2 ^ (ev i) ≤ ∏ i : {i : Fin j // i ∈ Sv}, qA.2 i := by
        rw [← Finset.prod_coe_sort Sv (fun i => 2 ^ (ev i))]
        exact Finset.prod_le_prod' (fun i _ => (dyad_mem_bounds (hAv i)).1)
      have h3 : ∏ i : {i : Fin j // i ∈ Su}, qA.1 i ≤ 2 ^ Su.card * ∏ i ∈ Su, 2 ^ (eu i) := by
        have hle := Finset.prod_le_prod' (s := Finset.univ)
          (f := fun i : {i : Fin j // i ∈ Su} => qA.1 i)
          (g := fun i : {i : Fin j // i ∈ Su} => 2 * 2 ^ (eu i.1))
          (fun i _ => by have := (dyad_mem_bounds (hAu i)).2.1; rw [pow_succ'] at this; omega)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_coe_sort Su (fun i => 2 ^ (eu i))] at hle
        exact hle
      have h4 : ∏ i : {i : Fin j // i ∈ Sv}, qA.2 i ≤ 2 ^ Sv.card * ∏ i ∈ Sv, 2 ^ (ev i) := by
        have hle := Finset.prod_le_prod' (s := Finset.univ)
          (f := fun i : {i : Fin j // i ∈ Sv} => qA.2 i)
          (g := fun i : {i : Fin j // i ∈ Sv} => 2 * 2 ^ (ev i.1))
          (fun i _ => by have := (dyad_mem_bounds (hAv i)).2.1; rw [pow_succ'] at this; omega)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_coe_sort Sv (fun i => 2 ^ (ev i))] at hle
        exact hle
      have hcard6 : Su.card + Sv.card ≤ 6 := by
        have hsu : Su.card ≤ j := by simpa using Finset.card_le_univ Su
        have hsv : Sv.card ≤ j := by simpa using Finset.card_le_univ Sv
        omega
      have hpow6 : 2 ^ Su.card * 2 ^ Sv.card ≤ 64 := by
        rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) hcard6) (by norm_num)
      refine ⟨Nat.mul_le_mul h1 h2, ?_⟩
      have hmul : prodA qA ≤ (2 ^ Su.card * 2 ^ Sv.card) * M := by
        dsimp only [prodA, M]
        have := Nat.mul_le_mul h3 h4
        linarith [show (2 ^ Su.card * ∏ i ∈ Su, 2 ^ eu i) * (2 ^ Sv.card * ∏ i ∈ Sv, 2 ^ ev i) =
          (2 ^ Su.card * 2 ^ Sv.card) * ((∏ i ∈ Su, 2 ^ eu i) * (∏ i ∈ Sv, 2 ^ ev i)) by ring]
      have hle64 : prodA qA ≤ 64 * M := le_trans hmul (Nat.mul_le_mul_right M hpow6)
      omega
    have hboundsB : ∀ qB ∈ BB, N ≤ prodB qB ∧ prodB qB < 128 * N := by
      intro qB hqB
      have ⟨hBu, hBv⟩ := Finset.mem_product.mp hqB
      rw [Fintype.mem_piFinset] at hBu hBv
      have h1 : ∏ i ∈ Suᶜ, 2 ^ (eu i) ≤ ∏ i : {i : Fin j // i ∈ Suᶜ}, qB.1 i := by
        rw [← Finset.prod_coe_sort Suᶜ (fun i => 2 ^ (eu i))]
        exact Finset.prod_le_prod' (fun i _ => (dyad_mem_bounds (hBu i)).1)
      have h2 : ∏ i ∈ Svᶜ, 2 ^ (ev i) ≤ ∏ i : {i : Fin j // i ∈ Svᶜ}, qB.2 i := by
        rw [← Finset.prod_coe_sort Svᶜ (fun i => 2 ^ (ev i))]
        exact Finset.prod_le_prod' (fun i _ => (dyad_mem_bounds (hBv i)).1)
      have h3 : ∏ i : {i : Fin j // i ∈ Suᶜ}, qB.1 i ≤ 2 ^ Suᶜ.card * ∏ i ∈ Suᶜ, 2 ^ (eu i) := by
        have hle := Finset.prod_le_prod' (s := Finset.univ)
          (f := fun i : {i : Fin j // i ∈ Suᶜ} => qB.1 i)
          (g := fun i : {i : Fin j // i ∈ Suᶜ} => 2 * 2 ^ (eu i.1))
          (fun i _ => by have := (dyad_mem_bounds (hBu i)).2.1; rw [pow_succ'] at this; omega)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_coe_sort Suᶜ (fun i => 2 ^ (eu i))] at hle
        exact hle
      have h4 : ∏ i : {i : Fin j // i ∈ Svᶜ}, qB.2 i ≤ 2 ^ Svᶜ.card * ∏ i ∈ Svᶜ, 2 ^ (ev i) := by
        have hle := Finset.prod_le_prod' (s := Finset.univ)
          (f := fun i : {i : Fin j // i ∈ Svᶜ} => qB.2 i)
          (g := fun i : {i : Fin j // i ∈ Svᶜ} => 2 * 2 ^ (ev i.1))
          (fun i _ => by have := (dyad_mem_bounds (hBv i)).2.1; rw [pow_succ'] at this; omega)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_coe_sort Svᶜ (fun i => 2 ^ (ev i))] at hle
        exact hle
      have hcard6 : Suᶜ.card + Svᶜ.card ≤ 6 := by
        have hsu : Suᶜ.card ≤ j := by simpa using Finset.card_le_univ Suᶜ
        have hsv : Svᶜ.card ≤ j := by simpa using Finset.card_le_univ Svᶜ
        omega
      have hpow6 : 2 ^ Suᶜ.card * 2 ^ Svᶜ.card ≤ 64 := by
        rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) hcard6) (by norm_num)
      refine ⟨Nat.mul_le_mul h1 h2, ?_⟩
      have hmul : prodB qB ≤ (2 ^ Suᶜ.card * 2 ^ Svᶜ.card) * N := by
        dsimp only [prodB, N]
        have := Nat.mul_le_mul h3 h4
        linarith [show (2 ^ Suᶜ.card * ∏ i ∈ Suᶜ, 2 ^ eu i) * (2 ^ Svᶜ.card * ∏ i ∈ Svᶜ, 2 ^ ev i) =
          (2 ^ Suᶜ.card * 2 ^ Svᶜ.card) * ((∏ i ∈ Suᶜ, 2 ^ eu i) * (∏ i ∈ Svᶜ, 2 ^ ev i)) by ring]
      have hle64 : prodB qB ≤ 64 * N := le_trans hmul (Nat.mul_le_mul_right N hpow6)
      omega
    have hfilt_eq : ∑ qA ∈ BA, ∑ qB ∈ BB,
          (if prodA qA * prodB qB ≤ X' then
            wA qA * wB qB * normKl p (c * (prodA qA : ZMod p) * (prodB qB : ZMod p))
          else 0) =
        ∑ qA ∈ BA.filter (fun qA => prodA qA ∈ I), ∑ qB ∈ BB.filter (fun qB => prodB qB ∈ J),
          if prodA qA * prodB qB ≤ X' then
            wA qA * wB qB * normKl p (c * (prodA qA : ZMod p) * (prodB qB : ZMod p))
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun qA hqA => ?_)
      rw [Finset.sum_filter]
      by_cases hA_in : prodA qA ∈ I
      · simp only [hA_in, ↓reduceIte]
        refine Finset.sum_congr rfl (fun qB hqB => ?_)
        by_cases hle : prodA qA * prodB qB ≤ X'
        · have hB_in : prodB qB ∈ J := by
            have hbB := hboundsB qB hqB
            have hbA := hboundsA qA hqA
            have hB_lt_p : prodB qB < p := by
              have h1 : prodB qB ≤ prodA qA * prodB qB := Nat.le_mul_of_pos_left _ (by omega)
              omega
            exact Finset.mem_Ico.mpr ⟨hbB.1, Nat.lt_min.mpr ⟨hB_lt_p, hbB.2⟩⟩
          simp only [hle, hB_in, ↓reduceIte]
        · simp only [hle, ↓reduceIte, ite_self]
      · simp only [hA_in, ↓reduceIte]
        refine Finset.sum_eq_zero (fun qB hqB => ?_)
        by_cases hle : prodA qA * prodB qB ≤ X'
        · exfalso
          apply hA_in
          have hbA := hboundsA qA hqA
          have hbB := hboundsB qB hqB
          have hA_lt_p : prodA qA < p := by
            have h1 : prodA qA ≤ prodA qA * prodB qB := Nat.le_mul_of_pos_right _ (by omega)
            omega
          exact Finset.mem_Ico.mpr ⟨hbA.1, Nat.lt_min.mpr ⟨hA_lt_p, hbA.2⟩⟩
        · simp only [hle, ↓reduceIte]
    rw [hfilt_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := prodA) (t := I) (fun _ h => (Finset.mem_filter.mp h).2)]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hinner : ∑ qA ∈ (BA.filter (fun qA => prodA qA ∈ I)).filter (fun qA => prodA qA = m),
          ∑ qB ∈ BB.filter (fun qB => prodB qB ∈ J),
            (if prodA qA * prodB qB ≤ X' then
              wA qA * wB qB * normKl p (c * (prodA qA : ZMod p) * (prodB qB : ZMod p))
            else 0) =
        ∑ n ∈ J,
          if m * n ≤ X' then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0 := by
      have hfib_A : (BA.filter (fun qA => prodA qA ∈ I)).filter (fun qA => prodA qA = m) =
          BA.filter (fun qA => prodA qA = m) := by
        ext qA; simp only [Finset.mem_filter]
        constructor; · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hm⟩, h2⟩
      rw [hfib_A]
      trans ∑ qA ∈ BA.filter (fun qA => prodA qA = m), ∑ n ∈ J,
          ∑ qB ∈ BB.filter (fun qB => prodB qB = n),
            (if m * n ≤ X' then
              wA qA * wB qB * normKl p (c * (m : ZMod p) * (n : ZMod p))
            else 0)
      · refine Finset.sum_congr rfl (fun qA hqA => ?_)
        have hpm : prodA qA = m := (Finset.mem_filter.mp hqA).2
        rw [← Finset.sum_fiberwise_of_maps_to (g := prodB) (t := J) (fun _ h => (Finset.mem_filter.mp h).2)]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hfib_B : (BB.filter (fun qB => prodB qB ∈ J)).filter (fun qB => prodB qB = n) =
            BB.filter (fun qB => prodB qB = n) := by
          ext qB; simp only [Finset.mem_filter]
          constructor; · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hn⟩, h2⟩
        rw [hfib_B]
        refine Finset.sum_congr rfl (fun qB hqB => ?_)
        rw [hpm, (Finset.mem_filter.mp hqB).2]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        split_ifs with hle
        · dsimp only [α, β]
          symm
          simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        · simp
    exact hinner
  rw [hsum_eq]
  have hI_bd : ∀ m ∈ I, 1 ≤ m ∧ m < p := by
    intro m hm; have h := Finset.mem_Ico.mp hm
    exact ⟨by omega, (Nat.lt_min.mp h.2).1⟩
  have hα_bd : ∀ m ∈ I, ‖α m‖ ≤ C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ)) := by
    intro m hm
    have hmI := hI_bd m hm
    have hm_pos : 0 < m := hmI.1
    dsimp only [α]
    refine le_trans (norm_sum_le _ _) ?_
    have hw_le : ∀ qA ∈ BA.filter (fun qA => prodA qA = m), ‖wA qA‖ ≤ 1 + Real.log (p : ℝ) := by
      intro qA hqA
      have ⟨hAu, hAv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqA).1
      rw [Fintype.mem_piFinset] at hAv
      dsimp only [wA]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hmu : |∏ i : {i : Fin j // i ∈ Su}, (ArithmeticFunction.moebius (qA.1 i) : ℝ)| ≤ 1 :=
        abs_prod_moebius_le_one Finset.univ qA.1
      have hlog : |(if h : r ∈ Sv then Real.log (qA.2 ⟨r, h⟩ : ℝ) else 1)| ≤ 1 + Real.log (p : ℝ) := by
        split_ifs with hr
        · have hvb := dyad_mem_bounds (hAv ⟨r, hr⟩)
          have h1 : (1 : ℝ) ≤ (qA.2 ⟨r, hr⟩ : ℝ) := by
            have := Nat.one_le_pow (ev r) 2 (by norm_num); exact_mod_cast (show 1 ≤ qA.2 ⟨r, hr⟩ by omega)
          have h2 : Real.log (qA.2 ⟨r, hr⟩ : ℝ) ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by linarith) (by exact_mod_cast (show qA.2 ⟨r, hr⟩ ≤ p by omega))
          rw [abs_of_nonneg (Real.log_nonneg h1)]; linarith
        · rw [abs_one]; linarith
      calc |∏ i : {i : Fin j // i ∈ Su}, (ArithmeticFunction.moebius (qA.1 i) : ℝ)| *
            |(if h : r ∈ Sv then Real.log (qA.2 ⟨r, h⟩ : ℝ) else 1)|
          ≤ 1 * (1 + Real.log (p : ℝ)) := mul_le_mul hmu hlog (abs_nonneg _) zero_le_one
        _ = 1 + Real.log (p : ℝ) := one_mul _
    refine le_trans (Finset.sum_le_sum hw_le) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((BA.filter (fun qA => prodA qA = m)).card : ℝ) ≤ C_d ^ 6 * (p : ℝ) ^ (6 * ε) := by
      have hsub : BA.filter (fun qA => prodA qA = m) ⊆
          Fintype.piFinset (fun _ : {i : Fin j // i ∈ Su} => m.divisors) ×ˢ
          Fintype.piFinset (fun _ : {i : Fin j // i ∈ Sv} => m.divisors) := by
        intro qA hqA
        have hpm : prodA qA = m := (Finset.mem_filter.mp hqA).2
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),
          Fintype.mem_piFinset.mpr (fun i => ?_)⟩
        · refine Nat.mem_divisors.mpr ⟨?_, hm_pos.ne'⟩
          rw [← hpm]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
        · refine Nat.mem_divisors.mpr ⟨?_, hm_pos.ne'⟩
          rw [← hpm]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      have hc_nat : (BA.filter (fun qA => prodA qA = m)).card ≤
          (m.divisors.card) ^ (Su.card + Sv.card) := by
        refine le_trans (Finset.card_le_card hsub) ?_
        rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
            Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_coe, Fintype.card_coe, ← pow_add]
      have hdiv1 : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩⟩
      have hcard6 : Su.card + Sv.card ≤ 6 := by
        have h1 : Su.card ≤ j := by simpa using Finset.card_le_univ Su
        have h2 : Sv.card ≤ j := by simpa using Finset.card_le_univ Sv
        omega
      have hc6 : ((BA.filter (fun qA => prodA qA = m)).card : ℝ) ≤ ((m.divisors.card : ℝ)) ^ 6 := by
        exact_mod_cast le_trans hc_nat (Nat.pow_le_pow_right hdiv1 hcard6)
      have hdm : (m.divisors.card : ℝ) ≤ C_d * (p : ℝ) ^ ε :=
        le_trans (hDiv m hm_pos) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmI.2.le) hε.le) (by linarith))
      calc ((BA.filter (fun qA => prodA qA = m)).card : ℝ)
          ≤ (m.divisors.card : ℝ) ^ 6 := hc6
        _ ≤ (C_d * (p : ℝ) ^ ε) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdm 6
        _ = C_d ^ 6 * ((p : ℝ) ^ ε) ^ 6 := mul_pow _ _ 6
        _ = C_d ^ 6 * (p : ℝ) ^ (6 * ε) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ ε), ← Real.rpow_mul hp_pos.le]; congr 2; ring
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hβ_bd : ∀ n ∈ J, ‖β n‖ ≤ C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ)) := by
    intro n hn
    have hnI := Finset.mem_Ico.mp hn
    have hn_pos : 0 < n := by omega
    have hn_lt_p : n < p := (Nat.lt_min.mp hnI.2).1
    dsimp only [β]
    refine le_trans (norm_sum_le _ _) ?_
    have hw_le : ∀ qB ∈ BB.filter (fun qB => prodB qB = n), ‖wB qB‖ ≤ 1 + Real.log (p : ℝ) := by
      intro qB hqB
      have ⟨_, hBv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqB).1
      rw [Fintype.mem_piFinset] at hBv
      dsimp only [wB]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hmu : |∏ i : {i : Fin j // i ∈ Suᶜ}, (ArithmeticFunction.moebius (qB.1 i) : ℝ)| ≤ 1 :=
        abs_prod_moebius_le_one Finset.univ qB.1
      have hlog : |(if h : r ∈ Svᶜ then Real.log (qB.2 ⟨r, h⟩ : ℝ) else 1)| ≤ 1 + Real.log (p : ℝ) := by
        split_ifs with hr
        · have hvb := dyad_mem_bounds (hBv ⟨r, hr⟩)
          have h1 : (1 : ℝ) ≤ (qB.2 ⟨r, hr⟩ : ℝ) := by
            have := Nat.one_le_pow (ev r) 2 (by norm_num); exact_mod_cast (show 1 ≤ qB.2 ⟨r, hr⟩ by omega)
          have h2 : Real.log (qB.2 ⟨r, hr⟩ : ℝ) ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by linarith) (by exact_mod_cast (show qB.2 ⟨r, hr⟩ ≤ p by omega))
          rw [abs_of_nonneg (Real.log_nonneg h1)]; linarith
        · rw [abs_one]; linarith
      calc |∏ i : {i : Fin j // i ∈ Suᶜ}, (ArithmeticFunction.moebius (qB.1 i) : ℝ)| *
            |(if h : r ∈ Svᶜ then Real.log (qB.2 ⟨r, h⟩ : ℝ) else 1)|
          ≤ 1 * (1 + Real.log (p : ℝ)) := mul_le_mul hmu hlog (abs_nonneg _) zero_le_one
        _ = 1 + Real.log (p : ℝ) := one_mul _
    refine le_trans (Finset.sum_le_sum hw_le) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((BB.filter (fun qB => prodB qB = n)).card : ℝ) ≤ C_d ^ 6 * (p : ℝ) ^ (6 * ε) := by
      have hsub : BB.filter (fun qB => prodB qB = n) ⊆
          Fintype.piFinset (fun _ : {i : Fin j // i ∈ Suᶜ} => n.divisors) ×ˢ
          Fintype.piFinset (fun _ : {i : Fin j // i ∈ Svᶜ} => n.divisors) := by
        intro qB hqB
        have hpn : prodB qB = n := (Finset.mem_filter.mp hqB).2
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),
          Fintype.mem_piFinset.mpr (fun i => ?_)⟩
        · refine Nat.mem_divisors.mpr ⟨?_, hn_pos.ne'⟩
          rw [← hpn]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
        · refine Nat.mem_divisors.mpr ⟨?_, hn_pos.ne'⟩
          rw [← hpn]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      have hc_nat : (BB.filter (fun qB => prodB qB = n)).card ≤
          (n.divisors.card) ^ (Suᶜ.card + Svᶜ.card) := by
        refine le_trans (Finset.card_le_card hsub) ?_
        rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
            Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_coe, Fintype.card_coe, ← pow_add]
      have hdiv1 : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn_pos.ne'⟩⟩
      have hcard6 : Suᶜ.card + Svᶜ.card ≤ 6 := by
        have h1 : Suᶜ.card ≤ j := by simpa using Finset.card_le_univ Suᶜ
        have h2 : Svᶜ.card ≤ j := by simpa using Finset.card_le_univ Svᶜ
        omega
      have hc6 : ((BB.filter (fun qB => prodB qB = n)).card : ℝ) ≤ ((n.divisors.card : ℝ)) ^ 6 := by
        exact_mod_cast le_trans hc_nat (Nat.pow_le_pow_right hdiv1 hcard6)
      have hdn : (n.divisors.card : ℝ) ≤ C_d * (p : ℝ) ^ ε :=
        le_trans (hDiv n hn_pos) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_lt_p.le) hε.le) (by linarith))
      calc ((BB.filter (fun qB => prodB qB = n)).card : ℝ)
          ≤ (n.divisors.card : ℝ) ^ 6 := hc6
        _ ≤ (C_d * (p : ℝ) ^ ε) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdn 6
        _ = C_d ^ 6 * ((p : ℝ) ^ ε) ^ 6 := mul_pow _ _ 6
        _ = C_d ^ 6 * (p : ℝ) ^ (6 * ε) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ ε), ← Real.rpow_mul hp_pos.le]; congr 2; ring
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hhyp := type_II_hyperbola_bound hc X' hX'p I hI_bd N (min p (128 * N)) (Nat.min_le_left _ _)
    α β (C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ)))
    (C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ)))
    (by positivity) (by positivity) hα_bd hβ_bd
  have hI_card : (I.card : ℝ) ≤ 128 * (M : ℝ) := by
    dsimp only [I]; rw [Nat.card_Ico]; exact_mod_cast (show min p (128 * M) - M ≤ 128 * M by omega)
  have hJ_card : (J.card : ℝ) ≤ 128 * (N : ℝ) := by
    dsimp only [J]; rw [Nat.card_Ico]; exact_mod_cast (show min p (128 * N) - N ≤ 128 * N by omega)
  have hsqI : Real.sqrt (I.card : ℝ) ≤ 16 * Real.sqrt (M : ℝ) := by
    calc Real.sqrt (I.card : ℝ) ≤ Real.sqrt (128 * (M : ℝ)) := Real.sqrt_le_sqrt hI_card
      _ ≤ Real.sqrt (256 * (M : ℝ)) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) M])
      _ = Real.sqrt (16 ^ 2 * (M : ℝ)) := by norm_num
      _ = 16 * Real.sqrt (M : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqJ : Real.sqrt (J.card : ℝ) ≤ 16 * Real.sqrt (N : ℝ) := by
    calc Real.sqrt (J.card : ℝ) ≤ Real.sqrt (128 * (N : ℝ)) := Real.sqrt_le_sqrt hJ_card
      _ ≤ Real.sqrt (256 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
      _ = Real.sqrt (16 ^ 2 * (N : ℝ)) := by norm_num
      _ = 16 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h12 : (p : ℝ) ^ (6 * ε) * (p : ℝ) ^ (6 * ε) = (p : ℝ) ^ (12 * ε) := by
    rw [← Real.rpow_add hp_pos]; congr 1; ring
  have hpref : (3 + 2 * Real.log (p : ℝ)) *
        (C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ))) *
        (C_d ^ 6 * (p : ℝ) ^ (6 * ε) * (1 + Real.log (p : ℝ))) =
      (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * (p : ℝ) ^ (12 * ε) * (1 + Real.log (p : ℝ)) ^ 2 := by
    calc _ = (3 + 2 * Real.log (p : ℝ)) * C_d ^ 12 * ((p : ℝ) ^ (6 * ε) * (p : ℝ) ^ (6 * ε)) *
          (1 + Real.log (p : ℝ)) ^ 2 := by ring
      _ = _ := by rw [h12]
  have hinner_bd : 2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ) +
        2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
          (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤
      4096 * Real.sqrt (M : ℝ) * (N : ℝ) +
        4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (3 + 2 * Real.log (p : ℝ)) := by
    have ht1 : 2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ) ≤ 4096 * Real.sqrt (M : ℝ) * (N : ℝ) := by
      have hm1 := mul_le_mul hsqI hJ_card (Nat.cast_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have ht2 : 2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
          (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ)) ≤
        4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (3 + 2 * Real.log (p : ℝ)) := by
      have hm1 := mul_le_mul hI_card hsqJ (Real.sqrt_nonneg _) (by positivity)
      have hm2 : 2 * ((I.card : ℝ) * Real.sqrt (J.card : ℝ)) ≤ 4096 * ((M : ℝ) * Real.sqrt (N : ℝ)) := by
        linarith
      have hm3 := mul_le_mul_of_nonneg_right hm2
        (show 0 ≤ (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ)) by positivity)
      calc 2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
            (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))
          = (2 * ((I.card : ℝ) * Real.sqrt (J.card : ℝ))) *
              ((p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) := by ring
        _ ≤ (4096 * ((M : ℝ) * Real.sqrt (N : ℝ))) *
              ((p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) := hm3
        _ = 4096 * (M : ℝ) * Real.sqrt (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) *
              Real.sqrt (3 + 2 * Real.log (p : ℝ)) := by ring
    linarith
  refine le_trans hhyp ?_
  rw [hpref]
  exact mul_le_mul_of_nonneg_left hinner_bd (by positivity)



end Fkm2014Kl
