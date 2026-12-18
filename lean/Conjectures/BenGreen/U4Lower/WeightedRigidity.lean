import Mathlib
import Conjectures.BenGreen.U4Lower.PolyDeg
import Conjectures.BenGreen.U4Lower.RegularFactor

open Finset

namespace Conjectures.BenGreen.U4Lower

open Classical

noncomputable section

/-- Key algebraic step of Weighted-Degree Rigidity: if `P_F` has individual variable degrees `< p`
and its `(d + 1)`-fold alternating sum over all valid derivative tuples `z` vanishes, then every
monomial `α ∈ P_F.support` satisfies `∑ k, α k * deg k ≤ d`. -/
lemma weighted_deg_le_of_vanish {p d r : ℕ} [Fact p.Prime]
    (deg : Fin r → ℕ) (hdeg1 : ∀ k : Fin r, 1 ≤ deg k)
    (P_F : MvPolynomial (Fin r) (ZMod p)) (hPF_deg : ∀ k : Fin r, P_F.degreeOf k < p)
    (hvanish : ∀ z : {p_kI : Fin r × Finset (Fin (d + 1)) // p_kI.2.card ≤ deg p_kI.1} → ZMod p,
      ∑ S : Finset (Fin (d + 1)), (-1 : ZMod p) ^ (d + 1 - S.card) *
        MvPolynomial.eval (fun k => ∑ I ∈ S.powerset.filter (fun I => I.card ≤ deg k),
          if hI : I.card ≤ deg k then z ⟨(k, I), hI⟩ else 0) P_F = 0) :
    ∀ α ∈ P_F.support, ∑ k : Fin r, α k * deg k ≤ d := by
  let Idx := {p_kI : Fin r × Finset (Fin (d + 1)) // p_kI.2.card ≤ deg p_kI.1}
  intro α hα
  by_contra hgt; push Not at hgt
  obtain ⟨m, B, var, hB_prop, hB_disj, hB_union, hB_cnt⟩ :=
    exists_greedy_block_partition deg hdeg1 (fun k => α k) hgt
  let Qpoly : Fin r → Finset (Fin (d + 1)) → MvPolynomial (Fin (r + m)) (ZMod p) := fun k S =>
    MvPolynomial.X ⟨k.1, by omega⟩ +
      ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k ∧ B u ⊆ S),
        MvPolynomial.X ⟨r + u.1, by omega⟩
  let G : MvPolynomial (Fin (r + m)) (ZMod p) :=
    ∑ S : Finset (Fin (d + 1)),
      MvPolynomial.C ((-1 : ZMod p) ^ (d + 1 - S.card)) *
        MvPolynomial.aeval (fun k => Qpoly k S) P_F
  -- (a) `G` vanishes at every `t : Fin (r + m) → ZMod p` by `hvanish`.
  have hG_eval : ∀ t : Fin (r + m) → ZMod p, MvPolynomial.eval t G = 0 := by
    intro t
    let z : Idx → ZMod p := fun idx =>
      if idx.1.2 = ∅ then t ⟨idx.1.1.1, by omega⟩
      else if h : ∃ u : Fin m, var u = idx.1.1 ∧ B u = idx.1.2 then
        t ⟨r + (Classical.choose h).1, by omega⟩
      else 0
    have hz_sum : ∀ (S : Finset (Fin (d + 1))) (k : Fin r),
        MvPolynomial.eval t (Qpoly k S) =
        ∑ I ∈ S.powerset.filter (fun I => I.card ≤ deg k),
          if hI : I.card ≤ deg k then z ⟨(k, I), hI⟩ else 0 := by
      intro S k
      have hB_inj : ∀ u1 u2 : Fin m, B u1 = B u2 → u1 = u2 := by
        intro u1 u2 heq
        by_contra hne
        have hd := hB_disj u1 u2 hne
        rw [heq] at hd
        obtain ⟨a, ha⟩ := (hB_prop u2).1
        exact Finset.disjoint_left.mp hd ha ha
      have hfilt : S.powerset.filter (fun I => I.card ≤ deg k) =
          insert ∅ ((S.powerset.filter (fun I => I.card ≤ deg k)).erase ∅) := by
        refine (Finset.insert_erase ?_).symm
        exact Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, Nat.zero_le _⟩
      rw [hfilt, Finset.sum_insert (Finset.notMem_erase _ _)]
      simp only [Qpoly, map_add, MvPolynomial.eval_X, map_sum, Finset.card_empty, Nat.zero_le,
        ↓reduceDIte, z, ↓reduceIte]
      congr 1
      let U_kS := Finset.univ.filter fun u : Fin m => var u = k ∧ B u ⊆ S
      let rest := (S.powerset.filter (fun I => I.card ≤ deg k)).erase ∅
      rw [← Finset.sum_subset (s₁ := U_kS.image B) (s₂ := rest)]
      · rw [Finset.sum_image (fun u1 _ u2 _ h => hB_inj u1 u2 h)]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := (Finset.mem_filter.mp hu).2
        have hcard : (B u).card ≤ deg k := hu'.1 ▸ (hB_prop u).2
        have hne : B u ≠ ∅ := (hB_prop u).1.ne_empty
        have hex : ∃ u' : Fin m, var u' = k ∧ B u' = B u := ⟨u, hu'.1, rfl⟩
        simp only [hcard, ↓reduceDIte, hne, ↓reduceIte, hex]
        have hch := hB_inj (Classical.choose hex) u (Classical.choose_spec hex).2
        congr 1; apply Fin.ext; dsimp only; rw [hch]
      · intro I hI
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hI
        have hu' := (Finset.mem_filter.mp hu).2
        exact Finset.mem_erase.mpr ⟨(hB_prop u).1.ne_empty,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu'.2, hu'.1 ▸ (hB_prop u).2⟩⟩
      · intro I hI hnot
        have hI_ne : I ≠ ∅ := Finset.ne_of_mem_erase hI
        have hI_mem := Finset.mem_filter.mp (Finset.mem_of_mem_erase hI)
        have hI_card : I.card ≤ deg k := hI_mem.2
        have hI_sub : I ⊆ S := Finset.mem_powerset.mp hI_mem.1
        have hnoex : ¬ ∃ u : Fin m, var u = k ∧ B u = I := by
          rintro ⟨u, hvu, rfl⟩
          exact hnot (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, hI_sub⟩, rfl⟩)
        simp [hI_card, hI_ne, hnoex]
    simp only [G, map_sum, map_mul, MvPolynomial.eval_C]
    simp_rw [eval_aeval_mvPoly, hz_sum]
    exact hvanish z
  -- (b) Every variable `i : Fin (r + m)` has `G.degreeOf i < p`.
  have hG_deg : ∀ i : Fin (r + m), G.degreeOf i < p := by
    intro i
    have hterm : ∀ S : Finset (Fin (d + 1)), (MvPolynomial.aeval (fun k => Qpoly k S) P_F).degreeOf i < p := by
      intro S
      have hQ_deg : ∀ k : Fin r, (Qpoly k S).degreeOf i ≤
          if (∃ hk : i.1 < r, k.1 = i.1) ∨ (∃ hm : r ≤ i.1, var ⟨i.1 - r, by omega⟩ = k) then 1 else 0 := by
        intro k
        have h1 := MvPolynomial.degreeOf_add_le i (MvPolynomial.X ⟨k.1, by omega⟩ : MvPolynomial (Fin (r + m)) (ZMod p))
          (∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k ∧ B u ⊆ S),
            (MvPolynomial.X ⟨r + u.1, by omega⟩ : MvPolynomial (Fin (r + m)) (ZMod p)))
        have h2 : (∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k ∧ B u ⊆ S),
            (MvPolynomial.X ⟨r + u.1, by omega⟩ : MvPolynomial (Fin (r + m)) (ZMod p))).degreeOf i ≤
            if ∃ hm : r ≤ i.1, var ⟨i.1 - r, by omega⟩ = k then 1 else 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          refine Finset.sup_le fun s hs => ?_
          obtain ⟨u, hu, hsu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
          have hle := MvPolynomial.le_degreeOf_of_mem_support i hsu
          by_cases heq : (⟨r + u.1, by omega⟩ : Fin (r + m)) = i
          · have hval : r + u.1 = i.1 := congrArg Fin.val heq
            have hm : r ≤ i.1 := by omega
            have hu_eq : (⟨i.1 - r, by omega⟩ : Fin m) = u := Fin.ext (by dsimp only; omega)
            have hvk : var ⟨i.1 - r, by omega⟩ = k := by
              rw [hu_eq]; exact (Finset.mem_filter.mp hu).2.1
            have hex : ∃ hm' : r ≤ i.1, var ⟨i.1 - r, by omega⟩ = k := ⟨hm, hvk⟩
            simp only [hex, ↓reduceIte]
            exact le_trans hle (by rw [heq, MvPolynomial.degreeOf_X]; simp)
          · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm heq)] at hle
            exact le_trans hle (Nat.zero_le _)
        have hX : (MvPolynomial.X ⟨k.1, by omega⟩ : MvPolynomial (Fin (r + m)) (ZMod p)).degreeOf i ≤
            if ∃ hk : i.1 < r, k.1 = i.1 then 1 else 0 := by
          by_cases heq : (⟨k.1, by omega⟩ : Fin (r + m)) = i
          · have hval : k.1 = i.1 := congrArg Fin.val heq
            have hk : i.1 < r := by omega
            have hex : ∃ hk' : i.1 < r, k.1 = i.1 := ⟨hk, hval⟩
            simp only [hex, ↓reduceIte, heq, MvPolynomial.degreeOf_X, le_refl]
          · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm heq)]; exact Nat.zero_le _
        by_cases hc : (∃ hk : i.1 < r, k.1 = i.1) ∨ (∃ hm : r ≤ i.1, var ⟨i.1 - r, by omega⟩ = k)
        · simp only [hc, ↓reduceIte]
          refine le_trans h1 (max_le ?_ ?_)
          · exact le_trans hX (by split_ifs <;> omega)
          · exact le_trans h2 (by split_ifs <;> omega)
        · simp only [hc, ↓reduceIte]
          push Not at hc
          have hX0 : (MvPolynomial.X ⟨k.1, by omega⟩ : MvPolynomial (Fin (r + m)) (ZMod p)).degreeOf i = 0 := by
            have hnot1 : ¬ ∃ hk : i.1 < r, k.1 = i.1 := fun ⟨hk, hkeq⟩ => hc.1 hk hkeq
            simp only [hnot1, ↓reduceIte] at hX; omega
          have h20 : (∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k ∧ B u ⊆ S),
              (MvPolynomial.X ⟨r + u.1, by omega⟩ : MvPolynomial (Fin (r + m)) (ZMod p))).degreeOf i = 0 := by
            have hnot2 : ¬ ∃ hm : r ≤ i.1, var ⟨i.1 - r, by omega⟩ = k := fun ⟨hm, hvk⟩ => hc.2 hm hvk
            simp only [hnot2, ↓reduceIte] at h2; omega
          rw [hX0, h20, max_self] at h1; exact h1
      let k_i : Fin r := if hi : i.1 < r then ⟨i.1, hi⟩ else var ⟨i.1 - r, by omega⟩
      have hQ_other : ∀ k : Fin r, k ≠ k_i → (Qpoly k S).degreeOf i = 0 := by
        intro k hk
        have h := hQ_deg k
        have hnot : ¬ ((∃ h1 : i.1 < r, k.1 = i.1) ∨ (∃ h2 : r ≤ i.1, var ⟨i.1 - r, by omega⟩ = k)) := by
          rintro (⟨h1, hkeq⟩ | ⟨h2, hvk⟩)
          · exact hk (Fin.ext (by simp [k_i, h1, hkeq]))
          · have hn : ¬ i.1 < r := by omega
            exact hk (by simp [k_i, hn, hvk])
        simp only [hnot, ↓reduceIte] at h; omega
      have hQ_ki : (Qpoly k_i S).degreeOf i ≤ 1 :=
        le_trans (hQ_deg k_i) (by split_ifs <;> omega)
      have haeval_eq : MvPolynomial.aeval (fun k => Qpoly k S) P_F =
          ∑ β ∈ P_F.support, MvPolynomial.C (P_F.coeff β) * ∏ k : Fin r, (Qpoly k S) ^ (β k) := by
        conv_lhs => rw [P_F.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        congr 1
        exact Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
      rw [haeval_eq, MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (Fact.out : p.Prime).pos]
      intro s hs
      obtain ⟨β, hβ, hsβ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
      have hle1 : s i ≤ (MvPolynomial.C (P_F.coeff β) * ∏ k : Fin r, (Qpoly k S) ^ (β k)).degreeOf i :=
        MvPolynomial.le_degreeOf_of_mem_support i hsβ
      have hle2 : (MvPolynomial.C (P_F.coeff β) * ∏ k : Fin r, (Qpoly k S) ^ (β k)).degreeOf i ≤
          ∑ k : Fin r, β k * (Qpoly k S).degreeOf i := by
        calc _ ≤ (MvPolynomial.C (P_F.coeff β)).degreeOf i +
                (∏ k : Fin r, (Qpoly k S) ^ (β k)).degreeOf i := MvPolynomial.degreeOf_mul_le _ _ _
          _ ≤ ∑ k : Fin r, ((Qpoly k S) ^ (β k)).degreeOf i := by
                rw [MvPolynomial.degreeOf_C, zero_add]
                exact MvPolynomial.degreeOf_prod_le i Finset.univ (fun k => (Qpoly k S) ^ (β k))
          _ ≤ ∑ k : Fin r, β k * (Qpoly k S).degreeOf i :=
                Finset.sum_le_sum fun k _ => MvPolynomial.degreeOf_pow_le _ _ _
      have hsum_eq : ∑ k : Fin r, β k * (Qpoly k S).degreeOf i =
          β k_i * (Qpoly k_i S).degreeOf i := by
        rw [Finset.sum_eq_single k_i]
        · intro k _ hk; rw [hQ_other k hk, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k_i) h
      have hβ_lt : β k_i < p := lt_of_le_of_lt (MvPolynomial.le_degreeOf_of_mem_support k_i hβ) (hPF_deg k_i)
      have hprod_le : β k_i * (Qpoly k_i S).degreeOf i ≤ β k_i := by nlinarith
      omega
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (Fact.out : p.Prime).pos]
    intro s hs
    obtain ⟨S, _, hsS⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    have h1 : s i ≤ (MvPolynomial.C ((-1 : ZMod p) ^ (d + 1 - S.card)) *
        MvPolynomial.aeval (fun k => Qpoly k S) P_F).degreeOf i :=
      MvPolynomial.le_degreeOf_of_mem_support i hsS
    have h2 : (MvPolynomial.C ((-1 : ZMod p) ^ (d + 1 - S.card)) *
        MvPolynomial.aeval (fun k => Qpoly k S) P_F).degreeOf i ≤
        (MvPolynomial.aeval (fun k => Qpoly k S) P_F).degreeOf i := by
      calc _ ≤ (MvPolynomial.C ((-1 : ZMod p) ^ (d + 1 - S.card))).degreeOf i +
              (MvPolynomial.aeval (fun k => Qpoly k S) P_F).degreeOf i := MvPolynomial.degreeOf_mul_le _ _ _
        _ = (MvPolynomial.aeval (fun k => Qpoly k S) P_F).degreeOf i := by rw [MvPolynomial.degreeOf_C, zero_add]
    exact lt_of_le_of_lt (le_trans h1 h2) (hterm S)
  -- (c) Hence `G = 0`, contradicting `G.coeff μ ≠ 0`!
  have hG_zero : G = 0 := mvPoly_eq_zero_of_eval_eq_zero (r + m) G hG_deg hG_eval
  let ek : Fin r → ℕ := fun k => (Finset.univ.filter fun u : Fin m => var u = k).card
  let μ : Fin (r + m) →₀ ℕ := Finsupp.onFinset Finset.univ
    (fun i => if hi : i.1 < r then α ⟨i.1, hi⟩ - ek ⟨i.1, hi⟩ else 1) (fun _ _ => Finset.mem_univ _)
  have hμ_base : ∀ k : Fin r, μ ⟨k.1, by omega⟩ = α k - ek k := fun k => by
    simp [μ, k.2]
  have hμ_blk : ∀ u : Fin m, μ ⟨r + u.1, by omega⟩ = 1 := fun u => by
    have hnot : ¬ r + u.1 < r := by omega
    simp [μ, hnot]
  let blkWt : Fin r → (Fin (r + m) →₀ ℕ) → ℕ := fun k s =>
    s ⟨k.1, by omega⟩ + ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k), s ⟨r + u.1, by omega⟩
  have hQ_homog : ∀ (S : Finset (Fin (d + 1))) (k : Fin r) (n : ℕ) (s : Fin (r + m) →₀ ℕ),
      s ∈ ((Qpoly k S) ^ n).support →
      (blkWt k s = n ∧ ∀ k' : Fin r, k' ≠ k → blkWt k' s = 0) := by
    intro S k n
    have hQ1 : ∀ s ∈ (Qpoly k S).support,
        blkWt k s = 1 ∧ ∀ k' : Fin r, k' ≠ k → blkWt k' s = 0 := by
      intro s hs
      have hmem := Finset.mem_union.mp (MvPolynomial.support_add hs)
      rcases hmem with hbase | hsum
      · rw [MvPolynomial.support_X, Finset.mem_singleton] at hbase
        subst hbase
        refine ⟨?_, fun k' hk' => ?_⟩
        · simp only [blkWt, Finsupp.single_eq_same]
          have h0 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k),
              (Finsupp.single (⟨k.1, by omega⟩ : Fin (r + m)) 1) ⟨r + u.1, by omega⟩ = 0 :=
            Finset.sum_eq_zero fun u _ => Finsupp.single_eq_of_ne (by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          rw [h0, add_zero]
        · simp only [blkWt]
          have h1 : (Finsupp.single (⟨k.1, by omega⟩ : Fin (r + m)) 1) ⟨k'.1, by omega⟩ = 0 :=
            Finsupp.single_eq_of_ne (by
              intro h; exact hk' (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
          have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k'),
              (Finsupp.single (⟨k.1, by omega⟩ : Fin (r + m)) 1) ⟨r + u.1, by omega⟩ = 0 :=
            Finset.sum_eq_zero fun u _ => Finsupp.single_eq_of_ne (by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          rw [h1, h2, add_zero]
      · obtain ⟨u0, hu0, hsu0⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hsum)
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hsu0
        subst hsu0
        have hvu0 : var u0 = k := (Finset.mem_filter.mp hu0).2.1
        refine ⟨?_, fun k' hk' => ?_⟩
        · simp only [blkWt]
          have h1 : (Finsupp.single (⟨r + u0.1, by omega⟩ : Fin (r + m)) 1) ⟨k.1, by omega⟩ = 0 :=
            Finsupp.single_eq_of_ne (by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k),
              (Finsupp.single (⟨r + u0.1, by omega⟩ : Fin (r + m)) 1) ⟨r + u.1, by omega⟩ = 1 := by
            rw [Finset.sum_eq_single u0]
            · simp
            · intro u _ hne
              exact Finsupp.single_eq_of_ne (by
                intro h; apply hne; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hvu0⟩) hnot
          rw [h1, h2, zero_add]
        · simp only [blkWt]
          have h1 : (Finsupp.single (⟨r + u0.1, by omega⟩ : Fin (r + m)) 1) ⟨k'.1, by omega⟩ = 0 :=
            Finsupp.single_eq_of_ne (by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k'),
              (Finsupp.single (⟨r + u0.1, by omega⟩ : Fin (r + m)) 1) ⟨r + u.1, by omega⟩ = 0 :=
            Finset.sum_eq_zero fun u hu => Finsupp.single_eq_of_ne (by
              intro h
              have hueq : u = u0 := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
              have hvk' : var u0 = k' := hueq ▸ (Finset.mem_filter.mp hu).2
              exact hk' (hvk'.symm.trans hvu0))
          rw [h1, h2, add_zero]
    induction n with
    | zero => intro s hs; simp at hs; subst hs; simp [blkWt]
    | succ n ihn =>
      intro s hs
      rw [pow_succ, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hs
      have ⟨⟨s1, s2⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      have hs1 := ihn s1 (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by simp [h0]))
      have hs2 := hQ1 s2 (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by simp [h0]))
      have hadd : ∀ k', blkWt k' (s1 + s2) = blkWt k' s1 + blkWt k' s2 := fun k' => by
        simp only [blkWt, Finsupp.add_apply, Finset.sum_add_distrib]; ring
      rw [← hmem]
      exact ⟨by rw [hadd, hs1.1, hs2.1], fun k' hk' => by rw [hadd, hs1.2 k' hk', hs2.2 k' hk']⟩
  let μk : Fin r → (Fin (r + m) →₀ ℕ) := fun k =>
    Finsupp.single ⟨k.1, by omega⟩ (α k - ek k) +
      ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k), Finsupp.single ⟨r + u.1, by omega⟩ 1
  have hμ_sum : ∑ k : Fin r, μk k = μ := by
    ext i
    rw [finsupp_finset_sum_apply]
    by_cases hi : i.1 < r
    · let k0 : Fin r := ⟨i.1, hi⟩
      have hieq : i = ⟨k0.1, by omega⟩ := Fin.ext rfl
      rw [hieq, hμ_base k0, Finset.sum_eq_single k0]
      · simp only [μk, Finsupp.add_apply, Finsupp.single_eq_same, finsupp_finset_sum_apply]
        have h0 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k0),
            (Finsupp.single (⟨r + u.1, by omega⟩ : Fin (r + m)) 1) ⟨k0.1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun u _ => Finsupp.single_eq_of_ne (by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        rw [h0, add_zero]
      · intro k _ hk
        simp only [μk, Finsupp.add_apply, finsupp_finset_sum_apply]
        have h1 : (Finsupp.single (⟨k.1, by omega⟩ : Fin (r + m)) (α k - ek k)) ⟨k0.1, by omega⟩ = 0 :=
          Finsupp.single_eq_of_ne (by
            intro h; exact hk (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
        have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k),
            (Finsupp.single (⟨r + u.1, by omega⟩ : Fin (r + m)) 1) ⟨k0.1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun u _ => Finsupp.single_eq_of_ne (by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        rw [h1, h2, add_zero]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · let u0 : Fin m := ⟨i.1 - r, by omega⟩
      have hieq : i = ⟨r + u0.1, by omega⟩ := Fin.ext (by simp [u0]; omega)
      rw [hieq, hμ_blk u0, Finset.sum_eq_single (var u0)]
      · simp only [μk, Finsupp.add_apply, finsupp_finset_sum_apply]
        have h1 : (Finsupp.single (⟨(var u0).1, by omega⟩ : Fin (r + m)) (α (var u0) - ek (var u0)))
            ⟨r + u0.1, by omega⟩ = 0 :=
          Finsupp.single_eq_of_ne (by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = var u0),
            (Finsupp.single (⟨r + u.1, by omega⟩ : Fin (r + m)) 1) ⟨r + u0.1, by omega⟩ = 1 := by
          rw [Finset.sum_eq_single u0]
          · simp
          · intro u _ hne
            exact Finsupp.single_eq_of_ne (by
              intro h; apply hne; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          · intro h
            have hmem : u0 ∈ Finset.univ.filter (fun u : Fin m => var u = var u0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ u0, rfl⟩
            exact absurd hmem h
        rw [h1, h2, zero_add]
      · intro k _ hk
        simp only [μk, Finsupp.add_apply, finsupp_finset_sum_apply]
        have h1 : (Finsupp.single (⟨k.1, by omega⟩ : Fin (r + m)) (α k - ek k)) ⟨r + u0.1, by omega⟩ = 0 :=
          Finsupp.single_eq_of_ne (by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k),
            (Finsupp.single (⟨r + u.1, by omega⟩ : Fin (r + m)) 1) ⟨r + u0.1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun u hu => Finsupp.single_eq_of_ne (by
            intro h; have hueq : u = u0 := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
            have hvk : var u0 = k := hueq ▸ (Finset.mem_filter.mp hu).2
            exact hk hvk.symm)
        rw [h1, h2, add_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hprod_coeff : ∀ (S : Finset (Fin (d + 1))) (β : Fin r →₀ ℕ) (K : Finset (Fin r)),
      (∏ k ∈ K, (Qpoly k S) ^ (β k)).coeff (∑ k ∈ K, μk k) =
        if ∀ k ∈ K, β k = α k then ∏ k ∈ K, ((Qpoly k S) ^ (α k)).coeff (μk k) else 0 := by
    intro S β K
    have hsupp_prod : ∀ (L : Finset (Fin r)) (s : Fin (r + m) →₀ ℕ),
        s ∈ (∏ k ∈ L, (Qpoly k S) ^ (β k)).support →
        ∀ k : Fin r, blkWt k s = if k ∈ L then β k else 0 := by
      intro L
      induction L using Finset.induction_on with
      | empty => intro s hs k; simp at hs; subst hs; simp [blkWt]
      | insert k0 L hk0 ihL =>
        intro s hs k
        rw [Finset.prod_insert hk0, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hs
        have ⟨⟨s1, s2⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
        have h1 := hQ_homog S k0 (β k0) s1 (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by simp [h0]))
        have h2 := ihL s2 (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by simp [h0]))
        have hadd : blkWt k (s1 + s2) = blkWt k s1 + blkWt k s2 := by
          simp only [blkWt, Finsupp.add_apply, Finset.sum_add_distrib]; ring
        rw [← hmem, hadd]
        by_cases hkk0 : k = k0
        · subst hkk0; simp [h1.1, h2 k, hk0]
        · simp [h1.2 k hkk0, h2 k, hkk0]
    induction K using Finset.induction_on with
    | empty => simp
    | insert k0 K hk0 ihK =>
      rw [Finset.prod_insert hk0, Finset.sum_insert hk0, MvPolynomial.coeff_mul]
      have honly : ∀ p_s ∈ Finset.HasAntidiagonal.antidiagonal (μk k0 + ∑ k ∈ K, μk k),
          ((Qpoly k0 S) ^ (β k0)).coeff p_s.1 * (∏ k ∈ K, (Qpoly k S) ^ (β k)).coeff p_s.2 =
          if p_s = (μk k0, ∑ k ∈ K, μk k) then
            ((Qpoly k0 S) ^ (β k0)).coeff (μk k0) * (∏ k ∈ K, (Qpoly k S) ^ (β k)).coeff (∑ k ∈ K, μk k)
          else 0 := by
        rintro ⟨s1, s2⟩ hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases heq : (s1, s2) = (μk k0, ∑ k ∈ K, μk k)
        · simp only [heq, ↓reduceIte]; cases heq; rfl
        · simp only [heq, ↓reduceIte]
          by_contra hne
          have hs1_supp : s1 ∈ ((Qpoly k0 S) ^ (β k0)).support :=
            MvPolynomial.mem_support_iff.mpr fun h0 => hne (by simp [h0])
          have hs2_supp : s2 ∈ (∏ k ∈ K, (Qpoly k S) ^ (β k)).support :=
            MvPolynomial.mem_support_iff.mpr fun h0 => hne (by simp [h0])
          have h1 := hQ_homog S k0 (β k0) s1 hs1_supp
          have h2 := hsupp_prod K s2 hs2_supp
          have hs1_eq : s1 = μk k0 := by
            ext i
            have hi_sum : s1 i + s2 i = (μk k0) i + (∑ k ∈ K, μk k) i := by
              have := Finsupp.ext_iff.mp hp i; simpa using this
            by_cases hi : i.1 < r
            · let k : Fin r := ⟨i.1, hi⟩
              have hieq : i = ⟨k.1, by omega⟩ := Fin.ext rfl
              rw [hieq] at hi_sum ⊢
              by_cases hkk0 : k = k0
              · subst hkk0
                have hs2_0 : s2 ⟨k.1, by omega⟩ = 0 := by
                  have := h2 k; simp only [hk0, ↓reduceIte] at this; simp only [blkWt] at this; omega
                have hK_0 : (∑ k' ∈ K, μk k') ⟨k.1, by omega⟩ = 0 := by
                  rw [finsupp_finset_sum_apply]
                  exact Finset.sum_eq_zero fun k' hk' => by
                    have hne' : k' ≠ k := fun h => hk0 (h ▸ hk')
                    simp only [μk, Finsupp.add_apply, finsupp_finset_sum_apply]
                    rw [Finsupp.single_eq_of_ne (by
                      intro h; exact hne' (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))]
                    simp only [zero_add]
                    exact Finset.sum_eq_zero fun u _ => Finsupp.single_eq_of_ne (by
                      intro h; have := congrArg Fin.val h; dsimp only at this; omega)
                omega
              · have hs1_0 : s1 ⟨k.1, by omega⟩ = 0 := by
                  have := h1.2 k hkk0; simp only [blkWt] at this; omega
                have hμ_0 : (μk k0) ⟨k.1, by omega⟩ = 0 := by
                  simp only [μk, Finsupp.add_apply, finsupp_finset_sum_apply]
                  rw [Finsupp.single_eq_of_ne (by
                    intro h; exact hkk0 (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)).symm)]
                  simp only [zero_add]
                  exact Finset.sum_eq_zero fun u _ => Finsupp.single_eq_of_ne (by
                    intro h; have := congrArg Fin.val h; dsimp only at this; omega)
                rw [hs1_0, hμ_0]
            · let u0 : Fin m := ⟨i.1 - r, by omega⟩
              have hieq : i = ⟨r + u0.1, by omega⟩ := Fin.ext (by simp [u0]; omega)
              rw [hieq] at hi_sum ⊢
              by_cases hv : var u0 = k0
              · have hs2_0 : s2 ⟨r + u0.1, by omega⟩ = 0 := by
                  have hsum0 := h2 k0; simp only [hk0, ↓reduceIte] at hsum0; simp only [blkWt] at hsum0
                  have hle : s2 ⟨r + u0.1, by omega⟩ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k0),
                      s2 ⟨r + u.1, by omega⟩ :=
                    Finset.single_le_sum (f := fun u : Fin m => s2 ⟨r + u.1, by omega⟩) (fun _ _ => Nat.zero_le _)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
                  omega
                have hK_0 : (∑ k' ∈ K, μk k') ⟨r + u0.1, by omega⟩ = 0 := by
                  rw [finsupp_finset_sum_apply]
                  exact Finset.sum_eq_zero fun k' hk' => by
                    have hne' : k' ≠ k0 := fun h => hk0 (h ▸ hk')
                    simp only [μk, Finsupp.add_apply, finsupp_finset_sum_apply]
                    rw [Finsupp.single_eq_of_ne (by
                      intro h; have := congrArg Fin.val h; dsimp only at this; omega), zero_add]
                    exact Finset.sum_eq_zero fun u hu => Finsupp.single_eq_of_ne (by
                      intro h; have hueq : u = u0 := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
                      have hvk' : var u0 = k' := hueq ▸ (Finset.mem_filter.mp hu).2
                      exact hne' (hvk'.symm.trans hv))
                omega
              · have hs1_0 : s1 ⟨r + u0.1, by omega⟩ = 0 := by
                  have hsum0 := h1.2 (var u0) hv; simp only [blkWt] at hsum0
                  have hle : s1 ⟨r + u0.1, by omega⟩ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = var u0),
                      s1 ⟨r + u.1, by omega⟩ :=
                    Finset.single_le_sum (f := fun u : Fin m => s1 ⟨r + u.1, by omega⟩) (fun _ _ => Nat.zero_le _)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
                  omega
                have hμ_0 : (μk k0) ⟨r + u0.1, by omega⟩ = 0 := by
                  simp only [μk, Finsupp.add_apply, finsupp_finset_sum_apply]
                  rw [Finsupp.single_eq_of_ne (by
                    intro h; have := congrArg Fin.val h; dsimp only at this; omega), zero_add]
                  exact Finset.sum_eq_zero fun u hu => Finsupp.single_eq_of_ne (by
                    intro h; have hueq : u = u0 := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
                    have hvk0 : var u0 = k0 := hueq ▸ (Finset.mem_filter.mp hu).2
                    exact hv hvk0)
                rw [hs1_0, hμ_0]
          have hs2_eq : s2 = ∑ k ∈ K, μk k := by rw [hs1_eq] at hp; exact add_left_cancel hp
          exact heq (Prod.ext hs1_eq hs2_eq)
      rw [Finset.sum_congr rfl honly, Finset.sum_ite_eq']
      have hmem_pair : (μk k0, ∑ k ∈ K, μk k) ∈ Finset.HasAntidiagonal.antidiagonal (μk k0 + ∑ k ∈ K, μk k) := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
      simp only [hmem_pair, ↓reduceIte]
      rw [ihK]
      by_cases hβk0 : β k0 = α k0
      · rw [hβk0]
        by_cases hK : ∀ k ∈ K, β k = α k
        · have hall : ∀ k ∈ insert k0 K, β k = α k := fun k hk => by
            rcases Finset.mem_insert.mp hk with rfl | hk'
            · exact hβk0
            · exact hK k hk'
          simp only [iff_true_intro hK, iff_true_intro hall, ↓reduceIte, Finset.prod_insert hk0]
        · have hnot : ¬ ∀ k ∈ insert k0 K, β k = α k := fun hall =>
            hK (fun k hk => hall k (Finset.mem_insert_of_mem hk))
          simp only [iff_false_intro hK, iff_false_intro hnot, ↓reduceIte, mul_zero]
      · have hnot : ¬ ∀ k ∈ insert k0 K, β k = α k := fun hall =>
          hβk0 (hall k0 (Finset.mem_insert_self k0 K))
        simp only [iff_false_intro hnot, ↓reduceIte]
        have h0 : ((Qpoly k0 S) ^ (β k0)).coeff (μk k0) = 0 := by
          by_contra hne
          have hwt := (hQ_homog S k0 (β k0) (μk k0) (MvPolynomial.mem_support_iff.mpr hne)).1
          have hμwt : blkWt k0 (μk k0) = α k0 := by
            have hek_le : ek k0 ≤ α k0 := hB_cnt k0
            simp only [blkWt, μk, Finsupp.add_apply, Finsupp.single_eq_same, finsupp_finset_sum_apply]
            have h1 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k0),
                (Finsupp.single (⟨r + u.1, by omega⟩ : Fin (r + m)) 1) ⟨k0.1, by omega⟩ = 0 :=
              Finset.sum_eq_zero fun u _ => Finsupp.single_eq_of_ne (by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega)
            have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k0),
                ((Finsupp.single (⟨k0.1, by omega⟩ : Fin (r + m)) (α k0 - ek k0)) ⟨r + u.1, by omega⟩ +
                 ∑ u' ∈ Finset.univ.filter (fun u' : Fin m => var u' = k0),
                   (Finsupp.single (⟨r + u'.1, by omega⟩ : Fin (r + m)) 1) ⟨r + u.1, by omega⟩) = ek k0 := by
              have hpt : ∀ u ∈ Finset.univ.filter (fun u : Fin m => var u = k0),
                  (Finsupp.single (⟨k0.1, by omega⟩ : Fin (r + m)) (α k0 - ek k0)) ⟨r + u.1, by omega⟩ +
                  ∑ u' ∈ Finset.univ.filter (fun u' : Fin m => var u' = k0),
                    (Finsupp.single (⟨r + u'.1, by omega⟩ : Fin (r + m)) 1) ⟨r + u.1, by omega⟩ = 1 := by
                intro u hu
                rw [Finsupp.single_eq_of_ne (by
                  intro h; have := congrArg Fin.val h; dsimp only at this; omega), zero_add,
                  Finset.sum_eq_single u]
                · simp
                · intro u' _ hne'
                  exact Finsupp.single_eq_of_ne (by
                    intro h; apply hne'; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
                · intro h; exact absurd hu h
              rw [Finset.sum_congr rfl hpt]; simp [ek]
            rw [h1, add_zero, h2]; omega
          exact hβk0 (hwt.symm.trans hμwt)
        rw [h0, zero_mul]
  have hG_coeff : G.coeff μ = P_F.coeff α * ∏ k : Fin r, ((α k).descFactorial (ek k) : ZMod p) := by
    have haeval_coeff : ∀ S : Finset (Fin (d + 1)),
        (MvPolynomial.aeval (fun k => Qpoly k S) P_F).coeff μ =
        P_F.coeff α * ∏ k : Fin r, ((Qpoly k S) ^ (α k)).coeff (μk k) := by
      intro S
      have haeval_eq : MvPolynomial.aeval (fun k => Qpoly k S) P_F =
          ∑ β ∈ P_F.support, MvPolynomial.C (P_F.coeff β) * ∏ k : Fin r, (Qpoly k S) ^ (β k) := by
        conv_lhs => rw [P_F.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        congr 1
        exact Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
      rw [haeval_eq, MvPolynomial.coeff_sum]
      have hterm : ∀ β ∈ P_F.support,
          (MvPolynomial.C (P_F.coeff β) * ∏ k : Fin r, (Qpoly k S) ^ (β k)).coeff μ =
          if β = α then P_F.coeff α * ∏ k : Fin r, ((Qpoly k S) ^ (α k)).coeff (μk k) else 0 := by
        intro β _
        rw [MvPolynomial.coeff_C_mul, ← hμ_sum, hprod_coeff S β Finset.univ]
        by_cases hβα : β = α
        · subst hβα; simp
        · have hnot : ¬ ∀ k ∈ (Finset.univ : Finset (Fin r)), β k = α k := by
            intro hall; exact hβα (Finsupp.ext fun k => hall k (Finset.mem_univ k))
          simp only [hnot, hβα, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hα, ↓reduceIte]
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp_rw [haeval_coeff]
    have hS_term : ∀ S : Finset (Fin (d + 1)),
        (-1 : ZMod p) ^ (d + 1 - S.card) *
          (P_F.coeff α * ∏ k : Fin r, ((Qpoly k S) ^ (α k)).coeff (μk k)) =
        if S = Finset.univ then
          P_F.coeff α * ∏ k : Fin r, ((α k).descFactorial (ek k) : ZMod p)
        else 0 := by
      intro S
      by_cases hSu : S = Finset.univ
      · subst hSu
        simp only [↓reduceIte, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        let U_k : Finset (Fin (r + m)) :=
          (Finset.univ.filter fun u : Fin m => var u = k).image (fun u => ⟨r + u.1, by omega⟩)
        have hinj_u : Function.Injective (fun u : Fin m => (⟨r + u.1, by omega⟩ : Fin (r + m))) :=
          fun u1 u2 h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        have hU_card : U_k.card = ek k := Finset.card_image_of_injective _ hinj_u
        have hi0_not : (⟨k.1, by omega⟩ : Fin (r + m)) ∉ U_k := by
          simp only [U_k, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨u, _, h⟩; have := congrArg Fin.val h; dsimp only at this; omega
        have hQ_eq : Qpoly k Finset.univ =
            MvPolynomial.X ⟨k.1, by omega⟩ + ∑ j ∈ U_k, MvPolynomial.X j := by
          simp only [Qpoly, U_k, Finset.subset_univ, and_true]
          rw [Finset.sum_image (fun _ _ _ _ h => hinj_u h)]
        have hμk_eq : μk k =
            Finsupp.single ⟨k.1, by omega⟩ (α k - U_k.card) + ∑ j ∈ U_k, Finsupp.single j 1 := by
          simp only [μk, hU_card, U_k]
          rw [Finset.sum_image (fun _ _ _ _ h => hinj_u h)]
        rw [hQ_eq, hμk_eq]
        have hmc := multinomial_descFactorial_coeff (p := p) (⟨k.1, by omega⟩ : Fin (r + m)) U_k hi0_not (α k)
          (hU_card ▸ hB_cnt k)
        dsimp only at hmc
        rw [← hU_card]
        exact hmc
      · simp only [hSu, ↓reduceIte]
        obtain ⟨x, hx⟩ : ∃ x : Fin (d + 1), x ∉ S := by
          by_contra hall; push Not at hall; exact hSu (Finset.eq_univ_iff_forall.mpr hall)
        have hxU : x ∈ Finset.univ.biUnion B := by rw [hB_union]; exact Finset.mem_univ x
        obtain ⟨u0, _, hxu0⟩ := Finset.mem_biUnion.mp hxU
        have hnot_sub : ¬ B u0 ⊆ S := fun hsub => hx (hsub hxu0)
        let k0 := var u0
        let i0 : Fin (r + m) := ⟨r + u0.1, by omega⟩
        have hdeg0 : (Qpoly k0 S).degreeOf i0 = 0 := by
          have h1 := MvPolynomial.degreeOf_add_le i0 (MvPolynomial.X ⟨k0.1, by omega⟩)
            (∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k0 ∧ B u ⊆ S),
              (MvPolynomial.X ⟨r + u.1, by omega⟩ : MvPolynomial (Fin (r + m)) (ZMod p)))
          have hX : (MvPolynomial.X ⟨k0.1, by omega⟩ : MvPolynomial (Fin (r + m)) (ZMod p)).degreeOf i0 = 0 :=
            MvPolynomial.degreeOf_X_of_ne (by intro h; have := congrArg Fin.val h; simp [i0] at this; omega)
          have hSsum : (∑ u ∈ Finset.univ.filter (fun u : Fin m => var u = k0 ∧ B u ⊆ S),
              (MvPolynomial.X ⟨r + u.1, by omega⟩ : MvPolynomial (Fin (r + m)) (ZMod p))).degreeOf i0 = 0 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.sup_eq_zero.mpr fun s hs => by
              obtain ⟨u, hu, hsu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
              have hne : (⟨r + u.1, by omega⟩ : Fin (r + m)) ≠ i0 := by
                intro h
                have hueq : u = u0 := Fin.ext (by have := congrArg Fin.val h; simp [i0] at this; omega)
                rw [hueq] at hu
                exact hnot_sub (Finset.mem_filter.mp hu).2.2
              have hle := MvPolynomial.le_degreeOf_of_mem_support i0 hsu
              rw [MvPolynomial.degreeOf_X_of_ne hne.symm] at hle; omega
          rw [hX, hSsum, max_self] at h1; exact Nat.eq_zero_of_le_zero h1
        have hpow0 : ((Qpoly k0 S) ^ (α k0)).coeff (μk k0) = 0 := by
          by_contra hne
          have hle1 : (μk k0) i0 ≤ ((Qpoly k0 S) ^ (α k0)).degreeOf i0 :=
            MvPolynomial.le_degreeOf_of_mem_support i0 (MvPolynomial.mem_support_iff.mpr hne)
          have hle2 := MvPolynomial.degreeOf_pow_le i0 (Qpoly k0 S) (α k0)
          rw [hdeg0, mul_zero] at hle2
          have hμi0 : (μk k0) i0 = 1 := by
            simp only [μk, i0, Finsupp.add_apply, finsupp_finset_sum_apply]
            rw [Finsupp.single_eq_of_ne (by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega), zero_add,
              Finset.sum_eq_single u0]
            · simp
            · intro u _ hne'
              exact Finsupp.single_eq_of_ne (by
                intro h; apply hne'; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
            · intro h
              have hmem : u0 ∈ Finset.univ.filter (fun u : Fin m => var u = k0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ u0, rfl⟩
              exact absurd hmem h
          omega
        have hprod0 : ∏ k : Fin r, ((Qpoly k S) ^ (α k)).coeff (μk k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k0) hpow0
        rw [hprod0, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun S _ => hS_term S]
    simp
  have hcoeff_ne0 : G.coeff μ ≠ 0 := by
    rw [hG_coeff]
    refine mul_ne_zero (MvPolynomial.mem_support_iff.mp hα) ?_
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    have hα_lt : α k < p := lt_of_le_of_lt (MvPolynomial.le_degreeOf_of_mem_support k hα) (hPF_deg k)
    have hek_le : ek k ≤ α k := hB_cnt k
    have hnot_dvd : ¬ p ∣ (α k).descFactorial (ek k) := by
      have hgen : ∀ (n t : ℕ), t ≤ n → n < p → ¬ p ∣ n.descFactorial t := by
        intro n t
        induction t with
        | zero => intro _ _; simp [(Fact.out : p.Prime).not_dvd_one]
        | succ t iht =>
          intro htn hnp hdvd
          rw [Nat.descFactorial_succ] at hdvd
          rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h1 | h2
          · have hpos : 0 < n - t := by omega
            have hlt : n - t < p := by omega
            exact Nat.not_lt_of_ge (Nat.le_of_dvd hpos h1) hlt
          · exact iht (by omega) hnp h2
      exact hgen (α k) (ek k) hek_le hα_lt
    intro h0
    exact hnot_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  rw [hG_zero, AddMonoidAlgebra.coeff_zero] at hcoeff_ne0
  exact hcoeff_ne0 rfl

/-- **Weighted-Degree Rigidity Theorem**:
If `R_1, ..., R_r` is a sufficiently regular factor of degrees `1 ≤ deg k < d` and
`P(x) = F(R_1(x), ..., R_r(x))` satisfies `IsPolyDeg d P`, then `P` has `HasSchmidtRank d ((d + 1)^r) P`! -/
theorem weighted_deg_rigidity {p d r : ℕ} [Fact p.Prime] (hd : 2 ≤ d) (_hdp : d < p)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (R : Fin r → V → ZMod p) (deg : Fin r → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hε_small : ε ≤ (1 / ((p : ℝ) ^ (r * 2 ^ (d + 1)) + 1)) ^ (2 ^ d))
    (hreg : IsRegularFactor d R deg ε)
    (P : V → ZMod p) (hP : IsPolyDeg d P)
    (F : (Fin r → ZMod p) → ZMod p) (hPF : ∀ x : V, P x = F (fun k => R k x)) :
    HasSchmidtRank d ((d + 1) ^ r) P := by
  let Idx := {p_kI : Fin r × Finset (Fin (d + 1)) // p_kI.2.card ≤ deg p_kI.1}
  obtain ⟨P_F, hPF_deg, hPF_eval⟩ := mvPoly_lagrange_repr F
  have hvanish : ∀ (z : Idx → ZMod p),
      ∑ S : Finset (Fin (d + 1)), (-1 : ZMod p) ^ (d + 1 - S.card) *
        MvPolynomial.eval (fun k => ∑ I ∈ S.powerset.filter (fun I => I.card ≤ deg k),
          if hI : I.card ≤ deg k then z ⟨(k, I), hI⟩ else 0) P_F = 0 := by
    intro z
    obtain ⟨⟨y, h⟩, hyh⟩ := regular_factor_deriv_surj R deg ε hε hε_small hreg z
    have hP0 : diffFin (d + 1) h P y = 0 := hP h y
    rw [diffFin_eq_sum_subsets] at hP0
    rw [← hP0]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    rw [hPF_eval, hPF]
    congr 1; ext k
    rw [← sum_subsetDiff_eq S h (R k) y, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hI : I.card ≤ deg k
    · simp only [hI, ↓reduceIte, ↓reduceDIte]
      exact (hyh ⟨(k, I), hI⟩).symm
    · simp only [hI, ↓reduceIte]
      exact (subsetDiff_eq_zero_of_lt I h (hreg.1 k).2.2 (lt_of_not_ge hI) y).symm
  have hweighted : ∀ α ∈ P_F.support, ∑ k : Fin r, α k * deg k ≤ d :=
    weighted_deg_le_of_vanish deg (fun k => (hreg.1 k).1) P_F hPF_deg hvanish
  let S_top := P_F.support.filter fun α => ∑ k : Fin r, α k * deg k = d
  let S_low := P_F.support.filter fun α => ∑ k : Fin r, α k * deg k ≠ d
  have hP_expand : ∀ x : V, P x =
      (∑ α ∈ S_top, P_F.coeff α * ∏ k : Fin r, (R k x) ^ (α k)) +
      (∑ α ∈ S_low, P_F.coeff α * ∏ k : Fin r, (R k x) ^ (α k)) := by
    intro x
    rw [hPF x, ← hPF_eval, MvPolynomial.eval_eq]
    have h1 : ∀ α ∈ P_F.support,
        P_F.coeff α * ∏ k ∈ α.support, (R k x) ^ (α k) =
        P_F.coeff α * ∏ k : Fin r, (R k x) ^ (α k) := by
      intro α _; congr 1
      exact Finset.prod_subset (Finset.subset_univ α.support) fun k _ hk => by
        rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
    rw [Finset.sum_congr rfl h1]
    exact (Finset.sum_filter_add_sum_filter_not P_F.support (fun α => ∑ k : Fin r, α k * deg k = d) _).symm
  have hprod_deg : ∀ (s : Finset (Fin r)) (α : Fin r → ℕ),
      IsPolyDeg (∑ k ∈ s, α k * deg k) (fun x => ∏ k ∈ s, (R k x) ^ (α k)) := by
    intro s α
    induction s using Finset.induction_on with
    | empty => simpa using isPolyDeg_const 0 (1 : ZMod p)
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      have hpow : ∀ m : ℕ, IsPolyDeg (m * deg k) (fun x => (R k x) ^ m) := by
        intro m
        induction m with
        | zero => simpa using isPolyDeg_const 0 (1 : ZMod p)
        | succ m ihm =>
          have h1 := isPolyDeg_mul (m * deg k + deg k) rfl ihm (hreg.1 k).2.2
          simpa [Nat.succ_mul, pow_succ] using h1
      have hmul := isPolyDeg_mul (α k * deg k + ∑ j ∈ s, α j * deg j) rfl (hpow (α k)) ih
      simpa [Finset.prod_insert hk] using hmul
  let Plow : V → ZMod p := fun x => ∑ α ∈ S_low, P_F.coeff α * ∏ k : Fin r, (R k x) ^ (α k)
  have hPlow_deg : IsPolyDeg (d - 1) Plow := by
    refine isPolyDeg_sum S_low _ fun α hα => ?_
    have hmem := (Finset.mem_filter.mp hα).1
    have hne := (Finset.mem_filter.mp hα).2
    have hle := hweighted α hmem
    refine isPolyDeg_smul _ (isPolyDeg_mono (by omega) (hprod_deg Finset.univ (fun k => α k)))
  have hsplit_top : ∀ α : S_top,
      ∃ (A B : V → ZMod p) (a b : ℕ),
        1 ≤ a ∧ 1 ≤ b ∧ a + b = d ∧ IsPolyDeg a A ∧ IsPolyDeg b B ∧
        ∀ x : V, P_F.coeff α.1 * ∏ k : Fin r, (R k x) ^ (α.1 k) = A x * B x := by
    rintro ⟨α, hα⟩
    have hsum_eq : ∑ k : Fin r, α k * deg k = d := (Finset.mem_filter.mp hα).2
    obtain ⟨k0, hk0⟩ : ∃ k0 : Fin r, 1 ≤ α k0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ k : Fin r, α k * deg k = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have := hall k
          have hk : α k = 0 := by omega
          rw [hk, zero_mul]
      omega
    let α' : Fin r → ℕ := Function.update (fun k => α k) k0 (α k0 - 1)
    have hsum_α' : ∑ k : Fin r, α' k * deg k = d - deg k0 := by
      have h1 : ∑ k : Fin r, α k * deg k = deg k0 + ∑ k : Fin r, α' k * deg k := by
        rw [← Finset.add_sum_erase Finset.univ (fun k => α k * deg k) (Finset.mem_univ k0),
            ← Finset.add_sum_erase Finset.univ (fun k => α' k * deg k) (Finset.mem_univ k0)]
        have hrest : ∑ k ∈ Finset.univ.erase k0, α k * deg k =
            ∑ k ∈ Finset.univ.erase k0, α' k * deg k :=
          Finset.sum_congr rfl fun k hk => by simp [α', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest]
        have hself : α' k0 = α k0 - 1 := Function.update_self k0 _ (fun k => α k)
        rw [hself]
        have hmul : α k0 * deg k0 = (α k0 - 1) * deg k0 + deg k0 := by
          have : α k0 = (α k0 - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        rw [hmul]; ring
      omega
    have hdk0_bounds : 1 ≤ deg k0 ∧ deg k0 < d := ⟨(hreg.1 k0).1, (hreg.1 k0).2.1⟩
    refine ⟨fun x => P_F.coeff α * R k0 x,
      fun x => ∏ k : Fin r, (R k x) ^ (α' k),
      deg k0, d - deg k0, hdk0_bounds.1, by omega, by omega,
      isPolyDeg_smul _ (hreg.1 k0).2.2,
      hsum_α' ▸ hprod_deg Finset.univ α', fun x => ?_⟩
    dsimp only
    rw [mul_assoc]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (R k x) ^ (α k)) (Finset.mem_univ k0),
        ← Finset.mul_prod_erase Finset.univ (fun k => (R k x) ^ (α' k)) (Finset.mem_univ k0)]
    have hrest : ∏ k ∈ Finset.univ.erase k0, (R k x) ^ (α k) =
        ∏ k ∈ Finset.univ.erase k0, (R k x) ^ (α' k) :=
      Finset.prod_congr rfl fun k hk => by simp [α', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hrest, ← mul_assoc]; congr 1
    have hself : α' k0 = α k0 - 1 := Function.update_self k0 _ (fun k => α k)
    rw [hself]
    have : α k0 = (α k0 - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  choose A_t B_t a_t b_t ha_t hb_t hab_t hA_t hB_t heq_t using hsplit_top
  let eT : Fin S_top.card ≃ S_top := (Fintype.equivFinOfCardEq (Fintype.card_coe S_top)).symm
  have hrank_top : HasSchmidtRank d S_top.card P := by
    refine ⟨fun j => A_t (eT j), fun j => B_t (eT j), fun j => a_t (eT j), fun j => b_t (eT j),
      Plow, hPlow_deg, fun j => ⟨ha_t _, hb_t _, hab_t _, hA_t _, hB_t _⟩, fun x => ?_⟩
    rw [hP_expand x]; congr 1
    rw [← Finset.sum_coe_sort S_top (fun α => P_F.coeff α * ∏ k : Fin r, (R k x) ^ (α k)),
      ← Equiv.sum_comp eT]
    exact Finset.sum_congr rfl fun j _ => heq_t (eT j) x
  have hcard_le : S_top.card ≤ (d + 1) ^ r := by
    let emb : (Fin r →₀ ℕ) → (Fin r → Fin (d + 1)) := fun α k =>
      if h : α k ≤ d then ⟨α k, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.succ_pos d⟩
    have hinj : Set.InjOn emb (S_top : Set (Fin r →₀ ℕ)) := by
      intro α1 h1 α2 h2 heq
      have hle1 : ∀ k : Fin r, α1 k ≤ d := fun k => by
        have hw := hweighted α1 (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
        have h1' : α1 k * deg k ≤ ∑ j : Fin r, α1 j * deg j :=
          Finset.single_le_sum (f := fun j : Fin r => α1 j * deg j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        have hd1 := (hreg.1 k).1
        nlinarith
      have hle2 : ∀ k : Fin r, α2 k ≤ d := fun k => by
        have hw := hweighted α2 (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
        have h2' : α2 k * deg k ≤ ∑ j : Fin r, α2 j * deg j :=
          Finset.single_le_sum (f := fun j : Fin r => α2 j * deg j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        have hd1 := (hreg.1 k).1
        nlinarith
      ext k
      have hk := congrArg Fin.val (congrFun heq k)
      simpa [emb, hle1 k, hle2 k] using hk
    have hle := Finset.card_le_card_of_injOn emb (fun _ _ => Finset.mem_univ _) hinj
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  exact hasSchmidtRank_mono hd hcard_le hrank_top

end
end Conjectures.BenGreen.U4Lower
