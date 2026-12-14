import Mathlib
import Conjectures.Erdos.P1083.Part046
import Conjectures.Erdos.P1083.Part047
import Conjectures.Erdos.P1083.Part048

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.PoolingSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open OAI.QuarticPowerFree
theorem pooling_locus_ideal {n : ℕ} (F : AffineFamily.Family n) :
    (AffineFamily.locus F).ideal = ⨅ V ∈ F, V.ideal := by
  exact (Ideal.isRadical_iInf _ (fun V =>
    Ideal.isRadical_iInf _ (fun _ => V.isRadical))).radical
theorem pooling_locus_mem {n : ℕ} (F : AffineFamily.Family n) (f : Poly n) :
    f ∈ (AffineFamily.locus F).ideal ↔ ∀ V ∈ F, f ∈ V.ideal := by
  rw [pooling_locus_ideal]
  simp only [Submodule.mem_iInf]
theorem pooling_dimension_le_ambient {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) : V.dimension ≤ n := by
  letI : V.ideal.IsPrime := hV
  have ht := trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ V.ideal)
    (Ideal.Quotient.mk_surjective (I := V.ideal))
  have he := hilbert_natDegree_eq_trdeg V.ideal (coordinateHilbert V.ideal)
    (coordinateHilbert_eventually V.ideal)
  have hd : (V.dimension : Cardinal) ≤ (n : Cardinal) := by
    change ((coordinateHilbert V.ideal).natDegree : Cardinal) ≤ _
    rw [he]
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin,
      Cardinal.lift_natCast] using ht
  exact_mod_cast hd
theorem pooling_zero_dimensional_cut {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hdim : V.dimension = 0) (f : Poly n) (hf : f ∉ V.ideal)
    (x : Point n) (hx : x ∈ V.points) : MvPolynomial.eval x f ≠ 0 := by
  letI : V.ideal.IsPrime := hV
  let A := Poly n ⧸ V.ideal
  have ht : Algebra.trdeg ℂ A = 0 := by
    have he := hilbert_natDegree_eq_trdeg V.ideal (coordinateHilbert V.ideal)
      (coordinateHilbert_eventually V.ideal)
    change (coordinateHilbert V.ideal).natDegree = 0 at hdim
    rw [hdim] at he
    exact he.symm
  letI : Algebra.IsAlgebraic ℂ A := trdeg_eq_zero_iff.mp ht
  obtain ⟨a, ha⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A) |>.2
    (Ideal.Quotient.mk V.ideal f)
  have hfa : f - MvPolynomial.C a ∈ V.ideal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mk V.ideal (f - MvPolynomial.C a) = 0
    rw [map_sub]
    change Ideal.Quotient.mk V.ideal f - algebraMap ℂ A a = 0
    rw [ha, sub_self]
  have hev : MvPolynomial.eval x f = a := by
    have h := hx (f - MvPolynomial.C a) hfa
    simpa only [map_sub, MvPolynomial.aeval_eq_eval, MvPolynomial.eval_C,
      sub_eq_zero] using h
  rw [hev]
  intro hz
  apply hf
  rw [hz, MvPolynomial.C_0, sub_zero] at hfa
  exact hfa
theorem pooling_lists_subfamily {n : ℕ} (F G : AffineFamily.Family n) (L : ℕ)
    (hGF : G ⊆ F) (hF : FromAffineLists F L) : FromAffineLists G L := by
  obtain ⟨r, lists, bounds, hbounds, hcover, hsum⟩ := hF
  refine ⟨r, fun i => (lists i).filter (fun V => V ∈ G), bounds, ?_, ?_, hsum⟩
  · intro i
    obtain ⟨E, hE, hcomponents⟩ := (hbounds i).2
    refine ⟨(hbounds i).1, E, hE, ?_⟩
    intro V hV
    exact hcomponents V (Finset.mem_filter.mp hV).1
  · intro V
    constructor
    · intro hV
      obtain ⟨i, hi⟩ := (hcover V).mp (hGF hV)
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hV⟩⟩
    · rintro ⟨i, hi⟩
      exact (Finset.mem_filter.mp hi).2
theorem pooling_family_nonneg {n : ℕ} (F : AffineFamily.Family n) (k : ℕ)
    (hF : AffineFamily.IsPure F k) : 0 ≤ AffineFamily.degree F := by
  apply Finset.sum_nonneg
  intro V hV
  exact (by norm_num : (0 : ℚ) ≤ 1).trans
    (AffineVariety.one_le_degree V (hF V hV).1.ne_top)
theorem pooling_family_positive {n : ℕ} (F : AffineFamily.Family n) (k : ℕ)
    (hF : AffineFamily.IsPure F k) (hne : F.Nonempty) : 0 < AffineFamily.degree F := by
  obtain ⟨V, hV⟩ := hne
  apply Finset.sum_pos'
  · intro W hW
    exact (by norm_num : (0 : ℚ) ≤ 1).trans
      (AffineVariety.one_le_degree W (hF W hW).1.ne_top)
  · exact ⟨V, hV, (by norm_num : (0 : ℚ) < 1).trans_le
      (AffineVariety.one_le_degree V (hF V hV).1.ne_top)⟩
theorem pooling_degree_biUnion {n : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → AffineFamily.Family n) (k : ℕ)
    (hpure : ∀ i ∈ S, AffineFamily.IsPure (F i) k) :
    AffineFamily.degree (S.biUnion F) ≤ ∑ i ∈ S, AffineFamily.degree (F i) := by
  induction S using Finset.induction_on with
  | empty => simp [AffineFamily.degree]
  | @insert i S hi ih =>
    have hiPure := hpure i (Finset.mem_insert_self i S)
    have hrest := ih (fun j hj => hpure j (Finset.mem_insert_of_mem hj))
    have hnonneg : 0 ≤ ∑ V ∈ F i ∩ S.biUnion F, V.degree := by
      apply Finset.sum_nonneg
      intro V hV
      exact (by norm_num : (0 : ℚ) ≤ 1).trans
        (AffineVariety.one_le_degree V (hiPure V (Finset.mem_inter.mp hV).1).1.ne_top)
    have hu := Finset.sum_union_inter (s₁ := F i) (s₂ := S.biUnion F) (f := fun V => V.degree)
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    change (∑ V ∈ F i ∪ S.biUnion F, V.degree) ≤
      AffineFamily.degree (F i) + ∑ j ∈ S, AffineFamily.degree (F j)
    change (∑ V ∈ S.biUnion F, V.degree) ≤ _ at hrest
    change _ = AffineFamily.degree (F i) + (∑ V ∈ S.biUnion F, V.degree) at hu
    linarith
theorem pooling_rank_of_kernel_inclusion {n : ℕ} (V W : AffineVariety n) (D : ℕ)
    (hker : ∀ f : Poly n, f.totalDegree ≤ D → f ∈ V.ideal → f ∈ W.ideal) :
    W.hilbert D ≤ V.hilbert D := by
  let T := totalSpace (σ := Fin n) (K := ℂ) D
  letI := totalSpace_finite (n := n) (K := ℂ) D
  let evV := (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap.domRestrict T
  let evW := (Ideal.Quotient.mkₐ ℂ W.ideal).toLinearMap.domRestrict T
  have hk : LinearMap.ker evV ≤ LinearMap.ker evW := by
    intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact hker f.val (mem_totalSpace.mp f.property)
      (Ideal.Quotient.eq_zero_iff_mem.mp hf)
  have hdV := evV.finrank_range_add_finrank_ker
  have hdW := evW.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono hk
  have hrV : LinearMap.range evV = V.restrictionSpace D := by
    ext z
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f.val, f.property, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, hf⟩, rfl⟩
  have hrW : LinearMap.range evW = W.restrictionSpace D := by
    ext z
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f.val, f.property, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, hf⟩, rfl⟩
  rw [hrV] at hdV
  rw [hrW] at hdW
  change Module.finrank ℂ (W.restrictionSpace D) ≤
    Module.finrank ℂ (V.restrictionSpace D)
  omega
theorem pooling_choose_ratio (n D q k : ℕ) (hk : k ≤ n) (hkpos : 0 < k)
    (h2q : 2*q ≤ D) :
    D * (D+k-1).choose (k-1) ≤ (n * 2^n) * (D-q+k).choose k := by
  have hident : (D+k) * (D+k-1).choose (k-1) = k * (D+k).choose k := by
    have h := Nat.add_one_mul_choose_eq (D+k-1) (k-1)
    rw [show D+k-1+1 = D+k by omega, show k-1+1 = k by omega] at h
    rw [h]
    ring
  calc
    _ ≤ (D+k) * (D+k-1).choose (k-1) := Nat.mul_le_mul_right _ (by omega)
    _ = k * (D+k).choose k := hident
    _ ≤ k * (2^k * (D-q+k).choose k) :=
      Nat.mul_le_mul_left k (choose_le_pow_two_mul_choose D q h2q k)
    _ = (k * 2^k) * (D-q+k).choose k := by ring
    _ ≤ (n * 2^n) * (D-q+k).choose k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hk (Nat.pow_le_pow_right (by decide) hk))
theorem pooling_choose_polynomial {n : ℕ} (C : AffineVariety n)
    (G : AffineFamily.Family n) (D : ℕ) (hne : G.Nonempty)
    (hwitness : ∀ V ∈ G, ∃ f : Poly n,
      f.totalDegree ≤ D ∧ f ∈ C.ideal ∧ f ∉ V.ideal) :
    ∃ g : Poly n, g.totalDegree ≤ D ∧ g ∈ C.ideal ∧ g ≠ 0 ∧
      ∀ V ∈ G, g ∉ V.ideal := by
  let U := (totalSpace (σ := Fin n) (K := ℂ) D) ⊓ C.ideal.restrictScalars ℂ
  let P : G → Submodule ℂ U := fun V =>
    (V.val.ideal.restrictScalars ℂ).comap U.subtype
  have hP (V : G) : P V ≠ ⊤ := by
    obtain ⟨f, hdeg, hC, hV⟩ := hwitness V.val V.property
    let fU : U := ⟨f, ⟨mem_totalSpace.mpr hdeg, hC⟩⟩
    intro he
    have hf : fU ∈ P V := he.symm ▸ Submodule.mem_top
    exact hV hf
  obtain ⟨g, hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hP
  refine ⟨g.val, mem_totalSpace.mp g.property.1, g.property.2, ?_, ?_⟩
  · obtain ⟨V, hV⟩ := hne
    intro hz
    exact hg ⟨V, hV⟩ (show g.val ∈ V.ideal by rw [hz]; exact V.ideal.zero_mem)
  · intro V hV
    exact hg ⟨V, hV⟩
set_option maxHeartbeats 1000000 in
theorem pooling_core (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : AffineFamily.Family n) (k L L' D : ℕ),
      AffineFamily.IsPure F k → 1 ≤ L → FromAffineLists F L → 1 ≤ L' →
      C * max L L' ≤ D → ∀ h : AffineVariety n → Poly n,
      (∀ V ∈ F, (h V).totalDegree ≤ L' ∧ h V ∉ V.ideal) →
      ∃ (bad : AffineFamily.Family n) (g : Poly n), bad ⊆ F ∧
        AffineFamily.degree bad ≤ (C : ℚ) * AffineFamily.degree F * (L' : ℚ) / (D : ℚ) ∧
        g.totalDegree ≤ D ∧ g ≠ 0 ∧
        (∀ V ∈ F, ∀ x ∈ V.points, MvPolynomial.eval x (h V) = 0 → MvPolynomial.eval x g = 0) ∧
        ∀ V ∈ F, V ∉ bad → g ∉ V.ideal := by
  obtain ⟨C₀, hC₀, hlower⟩ := poly_hilbert_union_lower n
  let M := n * 2^n
  let C := max (2*C₀) (2*M+1)
  have hC : 0 < C := by dsimp [C]; omega
  refine ⟨C, hC, ?_⟩
  intro F k L L' D hF hL hlists hL' hD h hh
  have hDpos : 0 < D := by
    have hmax : 1 ≤ max L L' := le_trans hL (le_max_left L L')
    have hCle : C ≤ C * max L L' := by simpa using Nat.mul_le_mul_left C hmax
    omega
  have hDq : (0 : ℚ) < D := by exact_mod_cast hDpos
  have ha : 0 ≤ AffineFamily.degree F := pooling_family_nonneg F k hF
  by_cases hFempty : F = ∅
  · refine ⟨∅, 1, by simp, ?_, by simp, one_ne_zero, ?_, ?_⟩
    · rw [show AffineFamily.degree (∅ : AffineFamily.Family n) = 0 by simp [AffineFamily.degree]]
      exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg C) ha) (Nat.cast_nonneg L')) hDq.le
    · simp [hFempty]
    · simp [hFempty]
  have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
  by_cases hkzero : k = 0
  · refine ⟨∅, 1, by simp, ?_, by simp, one_ne_zero, ?_, ?_⟩
    · rw [show AffineFamily.degree (∅ : AffineFamily.Family n) = 0 by simp [AffineFamily.degree]]
      exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg C) ha) (Nat.cast_nonneg L')) hDq.le
    · intro V hV x hx hzero
      exact (pooling_zero_dimensional_cut V (hF V hV).1
        ((hF V hV).2.trans hkzero) (h V) (hh V hV).2 x hx hzero).elim
    · intro V hV _ hz
      exact (hF V hV).1.ne_top ((Ideal.eq_top_iff_one V.ideal).mpr hz)
  have hkpos : 0 < k := Nat.pos_of_ne_zero hkzero
  obtain ⟨V₀, hV₀⟩ := hFne
  have hk : k ≤ n := by
    rw [← (hF V₀ hV₀).2]
    exact pooling_dimension_le_ambient V₀ (hF V₀ hV₀).1
  let cuts := fun V : AffineVariety n => pooling_cut_components V (h V)
  let CF := F.biUnion cuts
  let Z := AffineFamily.locus CF
  have hcutPure (V : AffineVariety n) (hV : V ∈ F) : AffineFamily.IsPure (cuts V) (k-1) := by
    exact pooling_cut_components_pure V (hF V hV).1 (h V) (hh V hV).2 (k-1)
      (by rw [(hF V hV).2]; omega)
  have hCF : AffineFamily.IsPure CF (k-1) := by
    intro W hW
    obtain ⟨V, hV, hWV⟩ := Finset.mem_biUnion.mp hW
    exact hcutPure V hV W hWV
  have hCFdeg : AffineFamily.degree CF ≤ AffineFamily.degree F * (L' : ℚ) := by
    calc
      _ ≤ ∑ V ∈ F, AffineFamily.degree (cuts V) := pooling_degree_biUnion F cuts (k-1) hcutPure
      _ ≤ ∑ V ∈ F, (L' : ℚ) * V.degree := by
        apply Finset.sum_le_sum
        intro V hV
        have hd : V.dimension = k-1+1 := by rw [(hF V hV).2]; omega
        calc
          _ ≤ ((h V).totalDegree : ℚ) * V.degree :=
            pooling_cut_components_degree V (hF V hV).1 (h V) (hh V hV).2 (k-1) hd
          _ ≤ (L' : ℚ) * V.degree := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (hh V hV).1)
            ((by norm_num : (0 : ℚ) ≤ 1).trans (AffineVariety.one_le_degree V (hF V hV).1.ne_top))
      _ = AffineFamily.degree F * (L' : ℚ) := by
        rw [← Finset.mul_sum]
        change (L' : ℚ) * AffineFamily.degree F = _
        ring
  have hcutPoints : ∀ V ∈ F, ∀ x ∈ V.points, MvPolynomial.eval x (h V) = 0 → x ∈ Z.points := by
    intro V hV x hx hzero
    obtain ⟨W, hW, hxW⟩ := pooling_cut_point V (h V) x hx hzero
    intro g hg
    exact hxW g ((pooling_locus_mem CF g).mp hg W (Finset.mem_biUnion.mpr ⟨V, hV, hW⟩))
  let bad := F.filter (fun V => ∀ f : Poly n, f ∈ Z.ideal → f.totalDegree ≤ D → f ∈ V.ideal)
  have hbad_sub : bad ⊆ F := Finset.filter_subset _ _
  have hbadPure : AffineFamily.IsPure bad k := fun V hV => hF V (hbad_sub hV)
  have hbadLists : FromAffineLists bad L := pooling_lists_subfamily F bad L hbad_sub hlists
  obtain ⟨q, hq, hshift⟩ := hlower bad k L hbadPure hL hbadLists
  have h2q : 2*q ≤ D := by
    have hC₀C : 2*C₀ ≤ C := le_max_left _ _
    have hCL : C*L ≤ D := (Nat.mul_le_mul_left C (le_max_left L L')).trans hD
    have hmult := Nat.mul_le_mul_right L hC₀C
    nlinarith
  have hqD : q ≤ D := by omega
  have hbadRank : AffineFamily.hilbert bad D ≤ AffineFamily.hilbert CF D := by
    apply pooling_rank_of_kernel_inclusion Z (AffineFamily.locus bad) D
    intro f hf hZ
    apply (pooling_locus_mem bad f).mpr
    intro V hV
    exact (Finset.mem_filter.mp hV).2 f hZ hf
  have hupper : (AffineFamily.hilbert CF D : ℚ) ≤
      (AffineFamily.degree F * (L' : ℚ)) * ((D+k-1).choose (k-1) : ℚ) := by
    calc
      _ ≤ AffineFamily.degree CF * ((D+(k-1)).choose (k-1) : ℚ) :=
        poly_hilbert_upper CF (k-1) hCF D
      _ ≤ (AffineFamily.degree F * (L' : ℚ)) * ((D+k-1).choose (k-1) : ℚ) := by
        rw [show D+(k-1) = D+k-1 by omega]
        exact mul_le_mul_of_nonneg_right hCFdeg (by positivity)
  have hlowerBad : AffineFamily.degree bad * ((D-q+k).choose k : ℚ) ≤
      (AffineFamily.degree F * (L' : ℚ)) * ((D+k-1).choose (k-1) : ℚ) := by
    have hbadRankQ : (AffineFamily.hilbert bad D : ℚ) ≤ (AffineFamily.hilbert CF D : ℚ) := by
      exact_mod_cast hbadRank
    exact (hshift D hqD).trans (hbadRankQ.trans hupper)
  have hratio : (D : ℚ) * ((D+k-1).choose (k-1) : ℚ) ≤
      (M : ℚ) * ((D-q+k).choose k : ℚ) := by
    exact_mod_cast pooling_choose_ratio n D q k hk hkpos h2q
  have hchoosepos : (0 : ℚ) < ((D-q+k).choose k : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ D-q+k)
  have hcancel : AffineFamily.degree bad * (D : ℚ) ≤
      (M : ℚ) * AffineFamily.degree F * (L' : ℚ) := by
    apply (mul_le_mul_iff_left₀ hchoosepos).mp
    calc
      _ = (D : ℚ) * (AffineFamily.degree bad * ((D-q+k).choose k : ℚ)) := by ring
      _ ≤ (D : ℚ) * ((AffineFamily.degree F * (L' : ℚ)) * ((D+k-1).choose (k-1) : ℚ)) :=
        mul_le_mul_of_nonneg_left hlowerBad (le_of_lt hDq)
      _ = (AffineFamily.degree F * (L' : ℚ)) * ((D : ℚ) * ((D+k-1).choose (k-1) : ℚ)) := by ring
      _ ≤ (AffineFamily.degree F * (L' : ℚ)) * ((M : ℚ) * ((D-q+k).choose k : ℚ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  have hMsmall : M * L' < D := by
    have hMC : 2*M+1 ≤ C := le_max_right _ _
    have hCL' : C*L' ≤ D := (Nat.mul_le_mul_left C (le_max_right L L')).trans hD
    have hmul := Nat.mul_le_mul_right L' hMC
    nlinarith
  have hbad_lt : AffineFamily.degree bad < AffineFamily.degree F := by
    have hapos := pooling_family_positive F k hF ⟨V₀, hV₀⟩
    have hsmall : (M : ℚ) * (L' : ℚ) < (D : ℚ) := by exact_mod_cast hMsmall
    have hstrict : (M : ℚ) * AffineFamily.degree F * (L' : ℚ) <
        AffineFamily.degree F * (D : ℚ) := by nlinarith
    exact (mul_lt_mul_iff_left₀ hDq).mp (hcancel.trans_lt hstrict)
  have hgood : (F \ bad).Nonempty := by
    by_contra hn
    have hsub : F ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp hn)
    have he : bad = F := Finset.Subset.antisymm hbad_sub hsub
    rw [he] at hbad_lt
    exact lt_irrefl _ hbad_lt
  have hwitness : ∀ V ∈ F \ bad, ∃ f : Poly n,
      f.totalDegree ≤ D ∧ f ∈ Z.ideal ∧ f ∉ V.ideal := by
    intro V hV
    have hnot := (Finset.mem_sdiff.mp hV).2
    have hVF := (Finset.mem_sdiff.mp hV).1
    have hn : ¬ ∀ f : Poly n, f ∈ Z.ideal → f.totalDegree ≤ D → f ∈ V.ideal := by
      intro hforced
      exact hnot (Finset.mem_filter.mpr ⟨hVF, hforced⟩)
    push_neg at hn
    obtain ⟨f, hfZ, hfD, hfV⟩ := hn
    exact ⟨f, hfD, hfZ, hfV⟩
  obtain ⟨g, hgD, hgZ, hgne, hgV⟩ := pooling_choose_polynomial Z (F \ bad) D hgood hwitness
  refine ⟨bad, g, hbad_sub, ?_, hgD, hgne, ?_, ?_⟩
  · apply (le_div_iff₀ hDq).mpr
    calc
      _ ≤ (M : ℚ) * AffineFamily.degree F * (L' : ℚ) := hcancel
      _ ≤ (C : ℚ) * AffineFamily.degree F * (L' : ℚ) := by
        have hMC : (M : ℚ) ≤ (C : ℚ) := by
          exact_mod_cast (show M ≤ C by dsimp [C]; omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC ha) (by positivity)
  · intro V hV x hx hzero
    have h := hcutPoints V hV x hx hzero g hgZ
    rwa [MvPolynomial.aeval_eq_eval] at h
  · intro V hV hnot
    exact hgV V (Finset.mem_sdiff.mpr ⟨hV, hnot⟩)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.Regularity
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical Topology
theorem poly_regularity_exceptional_degree (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : AffineFamily.Family n) (k L D : ℕ),
      k ≤ n → AffineFamily.IsPure F k → 1 ≤ L → FromAffineLists F L → C*L ≤ D →
      ∃ bad : AffineFamily.Family n, bad ⊆ F ∧
        AffineFamily.degree bad ≤ (C : ℚ) * AffineFamily.degree F * (L : ℚ) / (D : ℚ) ∧
        ∀ V ∈ F, V ∉ bad → GenericJacobianRank F V D k := by
  exact regularity_exceptional_degree_proof n
theorem poly_regularity_minor_certificate {n : ℕ} (F good : AffineFamily.Family n)
    (k D : ℕ) (hk : k ≤ n) (hgood : good ⊆ F) (hF : AffineFamily.IsPure F k)
    (hrank : ∀ V ∈ good, GenericJacobianRank F V D k) :
    ∃ (E : List (Poly n)) (g : Poly n),
      (∀ f ∈ E, f ∈ (AffineFamily.locus F).ideal ∧ f.totalDegree ≤ D) ∧
      g.totalDegree ≤ n*D ∧ g ∈ Submodule.span ℂ (jacobianMinors E (n-k)) ∧
      (∀ V ∈ good, g ∉ V.ideal) ∧
      ∀ x ∈ (AffineFamily.locus F).points, MvPolynomial.eval x g ≠ 0 →
        SameGermAt (equationLocus E) (AffineFamily.locus F) x ∧
        (equationLocus E).IsSmoothAt x ∧ (equationLocus E).localDimension x = k ∧
        ∀ V ∈ F, ∀ W ∈ F, x ∈ V → x ∈ W → V = W := by
  obtain ⟨E, hE, hspan⟩ := bounded_equation_list F D
  have hwitness : ∀ V ∈ good, ∃ m ∈ jacobianMinors E (n-k), m ∉ V.ideal := by
    intro V hV
    exact generic_rank_detected_by_minor F V k D hk E hE hspan (hrank V hV)
  obtain ⟨g, hgdeg, hgspan, hgoodg⟩ := choose_jacobian_certificate good E k D hk
    (fun f hf => (hE f hf).2) hwitness
  refine ⟨E, g, hE, hgdeg, hgspan, hgoodg, ?_⟩
  intro x hx hxg
  exact request_pure_family_jacobian_germ F k hk hF E (fun f hf => (hE f hf).1) x hx
    (nonzero_certificate_detects_minor E (n-k) g hgspan x hxg)
theorem poly_regularity (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : AffineFamily.Family n) (k L D : ℕ),
      k ≤ n → AffineFamily.IsPure F k → 1 ≤ L → FromAffineLists F L → C*L ≤ D →
      ∃ (bad : AffineFamily.Family n) (E : List (Poly n)) (g : Poly n),
        bad ⊆ F ∧
        AffineFamily.degree bad ≤ (C : ℚ) * AffineFamily.degree F * (L : ℚ) / (D : ℚ) ∧
        (∀ f ∈ E, f ∈ (AffineFamily.locus F).ideal ∧ f.totalDegree ≤ D) ∧
        g.totalDegree ≤ C*D ∧ g ∈ Submodule.span ℂ (jacobianMinors E (n-k)) ∧
        (∀ V ∈ F, V ∉ bad → g ∉ V.ideal) ∧
        ∀ x ∈ (AffineFamily.locus F).points, MvPolynomial.eval x g ≠ 0 →
          SameGermAt (equationLocus E) (AffineFamily.locus F) x ∧
          (equationLocus E).IsSmoothAt x ∧ (equationLocus E).localDimension x = k ∧
          ∀ V ∈ F, ∀ W ∈ F, x ∈ V → x ∈ W → V = W := by
  obtain ⟨C1, hC1pos, h1⟩ := poly_regularity_exceptional_degree n
  refine ⟨max C1 n, by omega, ?_⟩
  intro F k L D hk hpure hL hlists hCLD
  have hC1LD : C1 * L ≤ D := by
    have : C1 * L ≤ (max C1 n) * L := Nat.mul_le_mul_right L (le_max_left C1 n)
    omega
  obtain ⟨bad, hbad_sub, hbad_deg, hbad_rank⟩ := h1 F k L D hk hpure hL hlists hC1LD
  let good : AffineFamily.Family n := F \ bad
  have hgood_sub : good ⊆ F := Finset.sdiff_subset
  have hrank : ∀ V ∈ good, GenericJacobianRank F V D k := by
    intro V hV
    rw [Finset.mem_sdiff] at hV
    exact hbad_rank V hV.1 hV.2
  obtain ⟨E, g, hE, hgdeg, hgspan, hgideal, hgerm⟩ :=
    poly_regularity_minor_certificate F good k D hk hgood_sub hpure hrank
  refine ⟨bad, E, g, hbad_sub, ?_, hE, ?_, hgspan, ?_, hgerm⟩
  · have hdeg_nonneg : 0 ≤ AffineFamily.degree F := by
      dsimp [AffineFamily.degree]
      apply Finset.sum_nonneg
      intro V hV
      have hprime : V.ideal.IsPrime := (hpure V hV).1
      have htop : V.ideal ≠ ⊤ := hprime.ne_top
      exact le_trans (by decide : (0 : ℚ) ≤ 1) (AffineVariety.one_le_degree V htop)
    have hdeg_le : (C1 : ℚ) * AffineFamily.degree F * (L : ℚ) / (D : ℚ) ≤
        ((max C1 n : ℕ) : ℚ) * AffineFamily.degree F * (L : ℚ) / (D : ℚ) := by
      have hC1le : (C1 : ℚ) ≤ ((max C1 n : ℕ) : ℚ) := by exact_mod_cast (le_max_left C1 n)
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hC1le hdeg_nonneg
    exact hbad_deg.trans hdeg_le
  · have : n * D ≤ (max C1 n) * D := Nat.mul_le_mul_right D (le_max_right C1 n)
    omega
  · intro V hV hnotbad
    have hVgood : V ∈ good := by
      rw [Finset.mem_sdiff]
      exact ⟨hV, hnotbad⟩
    exact hgideal V hVgood
theorem poly_pooling (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : AffineFamily.Family n) (k L L' D : ℕ),
      AffineFamily.IsPure F k → 1 ≤ L → FromAffineLists F L → 1 ≤ L' →
      C * max L L' ≤ D → ∀ h : AffineVariety n → Poly n,
      (∀ V ∈ F, (h V).totalDegree ≤ L' ∧ h V ∉ V.ideal) →
      ∃ (bad : AffineFamily.Family n) (g : Poly n), bad ⊆ F ∧
        AffineFamily.degree bad ≤ (C : ℚ) * AffineFamily.degree F * (L' : ℚ) / (D : ℚ) ∧
        g.totalDegree ≤ D ∧ g ≠ 0 ∧
        (∀ V ∈ F, ∀ x ∈ V.points, MvPolynomial.eval x (h V) = 0 → MvPolynomial.eval x g = 0) ∧
        ∀ V ∈ F, V ∉ bad → g ∉ V.ideal := by
  exact pooling_core n
theorem poly_regularity_projective (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : ProjectiveFamily.Family (n+1)) (k L D : ℕ),
      k ≤ n → ProjectiveFamily.IsPure F k → 1 ≤ L → FromProjectiveLists F L → C*L ≤ D →
      ∃ (bad : ProjectiveFamily.Family (n+1)) (E : List (Poly (n+1))) (g : Poly (n+1)),
        bad ⊆ F ∧
        ProjectiveFamily.degree bad ≤ (C : ℚ) * ProjectiveFamily.degree F * (L : ℚ) / (D : ℚ) ∧
        (∀ f ∈ E, f ∈ (ProjectiveFamily.locus F).ideal ∧ f.IsHomogeneous D) ∧
        g.totalDegree ≤ C*D ∧ g.IsHomogeneous ((n-k)*(D-1)) ∧
        g ∈ Submodule.span ℂ (jacobianMinors E (n-k)) ∧
        (∀ V ∈ F, V ∉ bad → g ∉ V.ideal) ∧
        ∀ p ∈ (ProjectiveFamily.locus F).points, MvPolynomial.eval p.rep g ≠ 0 →
          SameGermAt (equationLocus E) (ProjectiveFamily.locus F).affineCone p.rep ∧
          (equationLocus E).IsSmoothAt p.rep ∧ (equationLocus E).localDimension p.rep = k+1 ∧
          ∀ V ∈ F, ∀ W ∈ F, p ∈ V → p ∈ W → V = W := by
  obtain ⟨C1, hC1, h1⟩ := poly_regularity_exceptional_degree (n+1)
  refine ⟨max C1 (n+1), by omega, ?_⟩
  intro F k L D hk hF hL hlists hCLD
  let G := coneFamily F
  have hk1 : k+1 ≤ n+1 := by omega
  have hG : AffineFamily.IsPure G (k+1) := coneFamily_pure F k hF
  have hC1LD : C1*L ≤ D :=
    (Nat.mul_le_mul_right L (le_max_left C1 (n+1))).trans hCLD
  obtain ⟨badA, hbadA, hdegA, hrank⟩ := h1 G (k+1) L D hk1 hG hL
    (coneFamily_lists F L hlists) hC1LD
  let bad := projectiveBadFamily F badA
  have hbad : bad ⊆ F := Finset.filter_subset _ _
  have hbad_degree : ProjectiveFamily.degree bad = AffineFamily.degree badA := by
    rw [← coneFamily_degree bad, coneFamily_bad F badA hbadA]
  have hdegree : 0 ≤ ProjectiveFamily.degree F := by
    rw [← coneFamily_degree F]
    apply Finset.sum_nonneg
    intro V hV
    exact (by decide : (0 : ℚ) ≤ 1).trans
      (AffineVariety.one_le_degree V (hG V hV).1.ne_top)
  have hbad_bound : ProjectiveFamily.degree bad ≤
      ((max C1 (n+1) : ℕ) : ℚ) * ProjectiveFamily.degree F * (L : ℚ) / (D : ℚ) := by
    rw [hbad_degree]
    have hdegA' : AffineFamily.degree badA ≤
        (C1 : ℚ) * ProjectiveFamily.degree F * (L : ℚ) / (D : ℚ) := by
      simpa only [G, coneFamily_degree] using hdegA
    apply hdegA'.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hdegree
    exact_mod_cast le_max_left C1 (n+1)
  obtain ⟨E, hE, hspan⟩ := homogeneous_equation_list F D
  obtain ⟨ℓ, hℓ, hℓF⟩ := exists_common_linear_chart F (fun V hV => (hF V hV).1)
  let goodA := G \ badA
  have hq : (n+1)-(k+1) = n-k := by omega
  have hwitness : ∀ A ∈ goodA,
      ∃ m ∈ jacobianMinors E ((n+1)-(k+1)), m ∉ A.ideal := by
    intro A hA
    obtain ⟨hAG, hnotbad⟩ := Finset.mem_sdiff.mp hA
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hAG
    exact homogeneous_generic_rank_detected_by_minor F V hV (hF V hV).1
      (k+1) D hk1 E hE hspan ℓ hℓ (hℓF V hV)
      (hrank V.affineCone (Finset.mem_image.mpr ⟨V, hV, rfl⟩) hnotbad)
  obtain ⟨g, hgdeg, hghom, hgspan, hgideal⟩ := choose_homogeneous_jacobian_certificate
    goodA E (k+1) D hk1 (fun f hf => (hE f hf).2) hwitness
  rw [hq] at hghom hgspan
  refine ⟨bad, E, g, hbad, hbad_bound, hE, ?_, hghom, hgspan, ?_, ?_⟩
  · exact hgdeg.trans (Nat.mul_le_mul_right D (le_max_right C1 (n+1)))
  · intro V hV hnotbad
    apply hgideal V.affineCone
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_image.mpr ⟨V, hV, rfl⟩, ?_⟩
    intro h
    exact hnotbad (Finset.mem_filter.mpr ⟨hV, h⟩)
  · intro p hp hpg
    have hrep : p.rep ∈ (ProjectiveFamily.locus F).affineCone.points := by
      apply (ProjectiveVariety.mem_points_mk_iff _ _ p.rep_nonzero).1
      simpa using hp
    have hrepG : p.rep ∈ (AffineFamily.locus G).points := by
      simpa only [G, coneFamily_locus] using hrep
    have hEcone : ∀ f ∈ E, f ∈ (AffineFamily.locus G).ideal := by
      intro f hf
      simpa only [G, coneFamily_locus, ProjectiveVariety.affineCone] using (hE f hf).1
    have hminor : ∃ m ∈ jacobianMinors E ((n+1)-(k+1)),
        MvPolynomial.eval p.rep m ≠ 0 := by
      rw [hq]
      exact nonzero_certificate_detects_minor E (n-k) g hgspan p.rep hpg
    obtain ⟨hgerm, hsmooth, hdim, hunique⟩ := request_pure_family_jacobian_germ
      G (k+1) hk1 hG E hEcone p.rep hrepG hminor
    refine ⟨?_, hsmooth, hdim, ?_⟩
    · simpa only [G, coneFamily_locus] using hgerm
    · intro V hV W hW hpV hpW
      apply affineCone_injective
      apply hunique V.affineCone (Finset.mem_image.mpr ⟨V, hV, rfl⟩)
        W.affineCone (Finset.mem_image.mpr ⟨W, hW, rfl⟩)
      · apply (ProjectiveVariety.mem_points_mk_iff V p.rep p.rep_nonzero).1
        simpa using (show p ∈ V.points from hpV)
      · apply (ProjectiveVariety.mem_points_mk_iff W p.rep p.rep_nonzero).1
        simpa using (show p ∈ W.points from hpW)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackD.GenericTangent
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
@[simp] theorem locus_singleton (X : AffineVariety d) :
    AffineFamily.locus ({X} : AffineFamily.Family d) = X := by
  apply AffineVariety.ext
  simp [AffineFamily.locus, AffineVariety.ofIdeal, X.isRadical.radical]
@[simp] theorem degree_singleton (X : AffineVariety d) :
    AffineFamily.degree ({X} : AffineFamily.Family d) = X.degree := by
  simp [AffineFamily.degree]
theorem dimension_le_ambient (X : AffineVariety d) (hX : X.IsIrreducible) : X.dimension ≤ d := by
  obtain ⟨P, j, hj, _, _, N, hN⟩ :=
    OAI.QuarticPowerFree.coordinate_hilbert_degree_independent X.ideal hX.ne_top
  have hP : P = OAI.QuarticPowerFree.coordinateHilbert X.ideal := by
    apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
    filter_upwards [Filter.eventually_atTop.mpr ⟨N, hN⟩,
      OAI.QuarticPowerFree.coordinateHilbert_eventually X.ideal] with T hp hq
    exact hp.symm.trans hq
  have hc := Fintype.card_le_of_injective j hj
  simp only [Fintype.card_fin] at hc
  change (OAI.QuarticPowerFree.coordinateHilbert X.ideal).natDegree ≤ d
  rwa [← hP]
theorem mk_derivation_sum (K : Type*) [CommRing K] [Algebra ℂ K]
    [Algebra (Poly d) K] [IsScalarTower ℂ (Poly d) K] (v : Fin d → K) (f : Poly d) :
    MvPolynomial.mkDerivation ℂ v f = ∑ i : Fin d, MvPolynomial.pderiv i f • v i := by
  let δ := MvPolynomial.mkDerivation ℂ v
  have hs := (KaehlerDifferential.mvPolynomialBasis ℂ (Fin d)).sum_repr
    (KaehlerDifferential.D ℂ (Poly d) f)
  have he := congrArg δ.liftKaehlerDifferential hs
  simp only [map_sum, map_smul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,
    Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.mkDerivation_X] at he
  simpa only [δ, MvPolynomial.mkDerivation_X] using he.symm
theorem bounded_kernel_eq_tangent (X : AffineVariety d) (E : Finset (Poly d))
    (hE : Ideal.span (E : Set (Poly d)) = X.ideal) (D : ℕ)
    (hdeg : ∀ f ∈ E, f.totalDegree ≤ D) (x : Point d) (hx : x ∈ X) :
    TrackA.boundedJacobianKernel ({X} : AffineFamily.Family d) D x = X.tangentSpace x := by
  have hloc : (AffineFamily.locus ({X} : AffineFamily.Family d)).ideal = X.ideal :=
    congrArg AffineVariety.ideal (locus_singleton X)
  apply le_antisymm
  · intro v hv
    let φ : Poly d →ₐ[ℂ] ℂ := MvPolynomial.aeval x
    letI : Algebra (Poly d) ℂ := φ.toRingHom.toAlgebra
    letI : IsScalarTower ℂ (Poly d) ℂ := IsScalarTower.of_algHom φ
    let δ := MvPolynomial.mkDerivation ℂ v
    have hδ : ∀ f : Poly d, δ f = differential f x v := by
      intro f
      have hs := mk_derivation_sum ℂ v f
      simp only [Algebra.smul_def] at hs
      change δ f = ∑ i : Fin d, MvPolynomial.eval x (MvPolynomial.pderiv i f) * v i at hs
      simpa [differential, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul] using hs
    have hzero : ∀ f ∈ Ideal.span (E : Set (Poly d)), φ f = 0 ∧ δ f = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        have hfI : f ∈ X.ideal := hE ▸ Ideal.subset_span hf
        have hf0 : φ f = 0 := (mem_ideal_iff_eval_zero X f).mp hfI x hx
        have hfb : f ∈ (AffineFamily.locus ({X} : AffineFamily.Family d)).ideal := by
          rwa [hloc]
        have hvf := (Submodule.mem_iInf _).mp hv ⟨f, hfb, hdeg f hf⟩
        exact ⟨hf0, by simpa only [hδ, LinearMap.mem_ker] using hvf⟩
      | zero => simp
      | add f g hf hg ihf ihg => simp [map_add, ihf, ihg]
      | smul r f hf ih =>
        change φ (r * f) = 0 ∧ δ (r * f) = 0
        have hφf : algebraMap (Poly d) ℂ f = 0 := by
          change φ f = 0
          exact ih.1
        simp [map_mul, δ.leibniz, Algebra.smul_def, ih, hφf]
    simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
    intro f
    have hf : f.val ∈ Ideal.span (E : Set (Poly d)) := by
      rw [hE]
      exact f.property
    simpa only [hδ] using (hzero f.val hf).2
  · intro v hv
    simp only [TrackA.boundedJacobianKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    intro f
    have hf : f.val ∈ X.ideal := by simpa only [hloc] using f.property.1
    exact (Submodule.mem_iInf _).mp hv ⟨f.val, hf⟩
theorem singleton_from_generators (X : AffineVariety d) (hX : X.IsIrreducible)
    (E : Finset (Poly d)) (hE : Ideal.span (E : Set (Poly d)) = X.ideal)
    (L : ℕ) (hL : 1 ≤ L) (hdeg : ∀ f ∈ E, f.totalDegree ≤ L) :
    TrackA.FromAffineLists ({X} : AffineFamily.Family d) L := by
  letI : X.ideal.IsPrime := hX
  refine ⟨1, fun _ => {X}, fun _ => L, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hL, (⟨(E : Set (Poly d)), hdeg, ?_⟩ :
      AffineFamily.ComponentsDefinedInDegree {X} L)⟩
    intro V hV
    have hVX := Finset.mem_singleton.mp hV
    subst V
    change X.ideal ∈ (Ideal.span (E : Set (Poly d))).minimalPrimes
    rw [hE, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  · intro V
    constructor
    · intro hV
      exact ⟨0, hV⟩
    · rintro ⟨i, hV⟩
      exact hV
  · simp
theorem general_tangent_finrank (X : AffineVariety d) (hX : X.IsIrreducible) :
    ForGeneralPoint X (fun x => Module.finrank ℂ (X.tangentSpace x) = X.dimension) := by
  obtain ⟨E, hE⟩ := X.ideal.fg_of_isNoetherianRing
  let L := 1 + E.sup MvPolynomial.totalDegree
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hdeg : ∀ f ∈ E, f.totalDegree ≤ L := by
    intro f hf
    have hsup := Finset.le_sup (f := MvPolynomial.totalDegree) hf
    dsimp [L]
    omega
  have hF : AffineFamily.IsPure ({X} : AffineFamily.Family d) X.dimension := by
    intro V hV
    have hVX := Finset.mem_singleton.mp hV
    subst V
    exact ⟨hX, rfl⟩
  obtain ⟨C, hC, hreg⟩ := TrackA.poly_regularity_exceptional_degree d
  let D := (C + 1) * L
  have hCD : C * L ≤ D := by dsimp [D]; nlinarith
  have hLD : L ≤ D := by dsimp [D]; nlinarith
  have hD : 0 < (D : ℚ) := by
    have : 0 < D := by dsimp [D]; nlinarith
    exact_mod_cast this
  have hXpos : (0 : ℚ) < X.degree :=
    lt_of_lt_of_le zero_lt_one (X.one_le_degree hX.ne_top)
  have hlpos : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsmall : (C : ℚ) * X.degree * (L : ℚ) / (D : ℚ) < X.degree := by
    apply (div_lt_iff₀ hD).mpr
    simp only [D, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_pos hXpos hlpos]
  obtain ⟨bad, hsub, hbad, hrank⟩ := hreg {X} X.dimension L D
    (dimension_le_ambient X hX) hF hL (singleton_from_generators X hX E hE L hL hdeg) hCD
  have hgood : X ∉ bad := by
    intro hmem
    have heq : bad = {X} := le_antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
    simp only [heq, degree_singleton] at hbad
    exact (not_lt_of_ge hbad) hsmall
  obtain ⟨g, hg, hgRank⟩ := hrank X (Finset.mem_singleton_self X) hgood
  have hgnz : ∃ x ∈ X, MvPolynomial.eval x g ≠ 0 := by
    by_contra h
    push Not at h
    exact hg ((mem_ideal_iff_eval_zero X g).mpr h)
  refine ⟨g, hgnz, ?_⟩
  intro x hx hn
  have hker := bounded_kernel_eq_tangent X E hE D
    (fun f hf => (hdeg f hf).trans hLD) x hx
  calc
    Module.finrank ℂ (X.tangentSpace x) =
        Module.finrank ℂ (TrackA.boundedJacobianKernel ({X} : AffineFamily.Family d) D x) :=
      (congrArg (fun W : Submodule ℂ (Point d) => Module.finrank ℂ W) hker).symm
    _ = X.dimension := hgRank x hx hn
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.RationalImages
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
def rationalPoint {n m : ℕ} (f : Fin m → Poly n) (g : Poly n) (x : Point n) : Point m :=
  fun i => MvPolynomial.eval x (f i) / MvPolynomial.eval x g
def rationalDifferential {n m : ℕ} (f : Fin m → Poly n) (g : Poly n) (x : Point n) :
    Point n →ₗ[ℂ] Point m :=
  LinearMap.pi (fun i =>
    (MvPolynomial.eval x g)⁻¹ • differential (f i) x -
      (MvPolynomial.eval x (f i) / (MvPolynomial.eval x g)^2) • differential g x)
def rationalImage {n m : ℕ} (X : AffineVariety n) (f : Fin m → Poly n) (g : Poly n) :
    AffineVariety m :=
  AffineVariety.closure {y | ∃ x ∈ X, MvPolynomial.eval x g ≠ 0 ∧ rationalPoint f g x = y}
theorem rationalPoint_mem_image {n m : ℕ} (X : AffineVariety n)
    (f : Fin m → Poly n) (g : Poly n) (x : Point n)
    (hx : x ∈ X) (hg : MvPolynomial.eval x g ≠ 0) :
    rationalPoint f g x ∈ rationalImage X f g :=
  AffineVariety.subset_closure _ ⟨x, hx, hg, rfl⟩
theorem irreducible_dimension_mono {n : ℕ} (V W : AffineVariety n)
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) (hVW : V.Subvariety W) :
    V.dimension ≤ W.dimension := by
  letI : V.ideal.IsPrime := hV
  letI : W.ideal.IsPrime := hW
  exact OAI.QuarticPowerFree.affineDimension_antitone W.ideal V.ideal hVW
theorem irreducible_subvariety_eq_of_pos_dimension_eq {n : ℕ}
    (V W : AffineVariety n) (hV : V.IsIrreducible) (hW : W.IsIrreducible)
    (hVW : V.Subvariety W) (hpos : 0 < W.dimension)
    (hdim : V.dimension = W.dimension) : V = W := by
  letI : V.ideal.IsPrime := hV
  by_contra hne
  have hstrict : W.ideal < V.ideal := lt_of_le_of_ne hVW (by
    intro heq
    exact hne (AffineVariety.ext heq.symm))
  obtain ⟨f, hfV, hfW⟩ := SetLike.exists_of_lt hstrict
  have hcut : W.ideal ⊔ Ideal.span {f} ≤ V.ideal := by
    apply sup_le hVW
    apply Ideal.span_le.mpr
    intro a ha
    have heq : a = f := Set.mem_singleton_iff.mp ha
    change a ∈ V.ideal
    rw [heq]
    exact hfV
  obtain ⟨J, hJ, hJV⟩ := Ideal.exists_minimalPrimes_le hcut
  let Z : AffineVariety n := ⟨J, hJ.isPrime.isRadical⟩
  have hcomp : Z.IsComponentOf (W.ideal ⊔ Ideal.span {f}) := hJ
  have hZd : Z.dimension = W.dimension - 1 :=
    TrackA.fa_bezout_proper_dimension W Z hW f hfW hcomp (W.dimension - 1) (by omega)
  have hle : V.dimension ≤ Z.dimension :=
    irreducible_dimension_mono V Z hV hJ.isPrime hJV
  omega
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.RationalContainment
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem homogeneous_eval_scaled {σ : Type*} (q : MvPolynomial σ ℂ) (D : ℕ)
    (hq : q.IsHomogeneous D) (c : ℂ) (y : σ → ℂ) :
    MvPolynomial.eval (fun i => c * y i) q = c^D * MvPolynomial.eval y q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg : D = ∑ i ∈ e.support, e i := hq.degree_eq_sum_deg_support he
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hdeg]
  ring
def rationalNumerator {n m : ℕ} (f : Fin m → Poly n) (g : Poly n) (q : Poly m) : Poly n :=
  MvPolynomial.aeval (fun o : Option (Fin m) => o.elim g f) (OAI.PiExponentJets.W22.homogenize q)
theorem eval_polynomial_substitution {n : ℕ} {σ : Type*}
    (f : σ → Poly n) (x : Point n) (q : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval f q) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) q := by
  change (MvPolynomial.aeval x) (MvPolynomial.aeval f q) = _
  rw [MvPolynomial.comp_aeval_apply]
  rfl
theorem homogenize_eval_one {m : ℕ} (q : Poly m) (y : Point m) :
    MvPolynomial.eval (fun o : Option (Fin m) => o.elim 1 y)
      (OAI.PiExponentJets.W22.homogenize q) = MvPolynomial.eval y q := by
  have h := congrArg (MvPolynomial.eval y) (OAI.PiExponentJets.W22.dehomogenize_homogenize q)
  have heval : ∀ Q : MvPolynomial (Option (Fin m)) ℂ,
      MvPolynomial.eval y (OAI.PiExponentJets.W22.dehomogenize Q) =
        MvPolynomial.eval (fun o : Option (Fin m) => o.elim 1 y) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [OAI.PiExponentJets.W22.dehomogenize]
    | add p q hp hq => simp_all [OAI.PiExponentJets.W22.dehomogenize]
    | mul_X p i hp =>
      cases i <;> simp_all [OAI.PiExponentJets.W22.dehomogenize]
  rwa [heval] at h
theorem rationalNumerator_eval {n m : ℕ} (f : Fin m → Poly n) (g : Poly n)
    (q : Poly m) (x : Point n) (hg : MvPolynomial.eval x g ≠ 0) :
    MvPolynomial.eval x (rationalNumerator f g q) =
      (MvPolynomial.eval x g)^q.totalDegree * MvPolynomial.eval (rationalPoint f g x) q := by
  rw [rationalNumerator, eval_polynomial_substitution]
  have hcoords : (fun o : Option (Fin m) => MvPolynomial.eval x (o.elim g f)) =
      (fun o : Option (Fin m) => MvPolynomial.eval x g * o.elim 1 (rationalPoint f g x)) := by
    funext o
    cases o with
    | none => simp
    | some i =>
      change MvPolynomial.eval x (f i) = MvPolynomial.eval x g *
        (MvPolynomial.eval x (f i) / MvPolynomial.eval x g)
      field_simp [hg]
  rw [hcoords, homogeneous_eval_scaled _ _ (OAI.PiExponentJets.W22.homogenize_isHomogeneous q),
    homogenize_eval_one]
theorem rational_image_generic_subset {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible)
    (f : Fin m → Poly n) (g : Poly n) (W : AffineVariety m)
    (h : ForGeneralPoint X (fun x => MvPolynomial.eval x g ≠ 0 ∧ rationalPoint f g x ∈ W)) :
    (rationalImage X f g).Subvariety W := by
  intro q hq
  have hgeneric : ForGeneralPoint X (fun x => MvPolynomial.eval x (rationalNumerator f g q) = 0) := by
    apply h.mono
    intro x hx hh
    rw [rationalNumerator_eval f g q x hh.1]
    have hz : MvPolynomial.eval (rationalPoint f g x) q = 0 := hh.2 q hq
    rw [hz, mul_zero]
  have hall := ForGeneralPoint.eval_zero hX (rationalNumerator f g q) hgeneric
  intro y hy
  obtain ⟨x, hx, hg, rfl⟩ := hy
  have hz := hall x hx
  rw [rationalNumerator_eval f g q x hg] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hg)
theorem rational_image_nonzero_open {n m : ℕ}
    (X : AffineVariety n) (f : Fin m → Poly n) (g : Poly n) (q : Poly m)
    (hq : q ∉ (rationalImage X f g).ideal) :
    ForGeneralPoint X (fun x => MvPolynomial.eval x g ≠ 0 ∧
      MvPolynomial.eval (rationalPoint f g x) q ≠ 0) := by
  have hex : ∃ x ∈ X, MvPolynomial.eval x g ≠ 0 ∧
      MvPolynomial.eval (rationalPoint f g x) q ≠ 0 := by
    by_contra h
    apply hq
    intro y hy
    obtain ⟨x, hx, hg, rfl⟩ := hy
    by_contra hqx
    exact h ⟨x, hx, hg, hqx⟩
  obtain ⟨x, hx, hg, hqx⟩ := hex
  refine ⟨g * rationalNumerator f g q, ⟨x, hx, ?_⟩, ?_⟩
  · rw [map_mul, rationalNumerator_eval f g q x hg]
    exact mul_ne_zero hg (mul_ne_zero (pow_ne_zero _ hg) hqx)
  · intro z hz hprod
    rw [map_mul, mul_ne_zero_iff] at hprod
    have hnum := hprod.2
    rw [rationalNumerator_eval f g q z hprod.1, mul_ne_zero_iff] at hnum
    exact ⟨hprod.1, hnum.2⟩
theorem rational_image_irreducible {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible)
    (f : Fin m → Poly n) (g : Poly n) (hg : g ∉ X.ideal) :
    (rationalImage X f g).IsIrreducible := by
  apply Ideal.isPrime_iff.mpr
  constructor
  · have hex : ∃ x ∈ X, MvPolynomial.eval x g ≠ 0 := by
      by_contra h
      push Not at h
      exact hg ((mem_ideal_iff_eval_zero X g).mpr h)
    obtain ⟨x, hx, hgx⟩ := hex
    intro htop
    have hone : (1 : Poly m) ∈ (rationalImage X f g).ideal := by rw [htop]; trivial
    have hz := hone (rationalPoint f g x) ⟨x, hx, hgx, rfl⟩
    simpa using hz
  · intro p q hpq
    by_contra h
    push Not at h
    have hp := rational_image_nonzero_open X f g p h.1
    have hq := rational_image_nonzero_open X f g q h.2
    obtain ⟨x, hx, ⟨hgx, hpx⟩, ⟨_, hqx⟩⟩ := (hp.and hX hq).exists
    have hz := hpq (rationalPoint f g x) ⟨x, hx, hgx, rfl⟩
    rw [map_mul] at hz
    exact (mul_ne_zero hpx hqx) hz
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.RationalFunctionField
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
def rationalFieldPullback {n m : ℕ} (K : Type*) [Field K] [Algebra ℂ K]
    (φ : Poly n →ₐ[ℂ] K) (f : Fin m → Poly n) (g : Poly n) : Poly m →ₐ[ℂ] K :=
  MvPolynomial.aeval (fun i => φ (f i) / φ g)
private theorem aeval_homogeneous_scaled {σ : Type*} (K : Type*) [CommRing K]
    [Algebra ℂ K] (q : MvPolynomial σ ℂ) (D : ℕ) (hq : q.IsHomogeneous D)
    (c : K) (y : σ → K) :
    MvPolynomial.aeval (fun i => c * y i) q =
      c ^ D * MvPolynomial.aeval y q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hdegree : D = ∑ i ∈ e.support, e i := hq.degree_eq_sum_deg_support he
  have hprod :
      (∏ i ∈ e.support, (c * y i) ^ e i) =
        c ^ D * ∏ i ∈ e.support, (y i) ^ e i := by
    calc
      (∏ i ∈ e.support, (c * y i) ^ e i) =
          ∏ i ∈ e.support, c ^ e i * (y i) ^ e i := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [mul_pow]
      _ = (∏ i ∈ e.support, c ^ e i) *
          ∏ i ∈ e.support, (y i) ^ e i := by rw [Finset.prod_mul_distrib]
      _ = c ^ D * ∏ i ∈ e.support, (y i) ^ e i := by
        rw [Finset.prod_pow_eq_pow_sum, hdegree]
  simp only [hprod]
  ring
private theorem aeval_homogenize_one {m : ℕ} (K : Type*) [CommRing K]
    [Algebra ℂ K] (q : Poly m) (y : Fin m → K) :
  MvPolynomial.aeval (fun o : Option (Fin m) => o.elim 1 y)
        (OAI.PiExponentJets.W22.homogenize q) = MvPolynomial.aeval y q := by
  let ρ : MvPolynomial (Option (Fin m)) ℂ →ₐ[ℂ] K :=
    MvPolynomial.aeval (fun o : Option (Fin m) => o.elim 1 y)
  let δ : MvPolynomial (Option (Fin m)) ℂ →ₐ[ℂ] Poly m :=
    { OAI.PiExponentJets.W22.dehomogenize with
      commutes' := by intro a; simp [OAI.PiExponentJets.W22.dehomogenize] }
  have hρ : ρ = (MvPolynomial.aeval y).comp δ := by
    ext i
    cases i <;> simp [ρ, δ, OAI.PiExponentJets.W22.dehomogenize]
  calc
    _ = ρ (OAI.PiExponentJets.W22.homogenize q) := rfl
    _ = ((MvPolynomial.aeval y).comp δ)
        (OAI.PiExponentJets.W22.homogenize q) := by rw [hρ]
    _ = MvPolynomial.aeval y
        (OAI.PiExponentJets.W22.dehomogenize
          (OAI.PiExponentJets.W22.homogenize q)) := rfl
    _ = MvPolynomial.aeval y q := by
      rw [OAI.PiExponentJets.W22.dehomogenize_homogenize]
private theorem rationalNumerator_field_eval {n m : ℕ}
    (X : AffineVariety n) (K : Type*) [Field K] [Algebra ℂ K]
    [Algebra (Poly n ⧸ X.ideal) K] [IsScalarTower ℂ (Poly n ⧸ X.ideal) K]
    [IsFractionRing (Poly n ⧸ X.ideal) K]
    (f : Fin m → Poly n) (g : Poly n) (hg : g ∉ X.ideal) (q : Poly m) :
    coordinateFieldMap X.ideal K (rationalNumerator f g q) =
      coordinateFieldMap X.ideal K g ^ q.totalDegree *
        rationalFieldPullback K (coordinateFieldMap X.ideal K) f g q := by
  let φ := coordinateFieldMap X.ideal K
  let y : Fin m → K := fun i => φ (f i) / φ g
  have hφg : φ g ≠ 0 := by
    intro hzero
    apply hg
    rw [← coordinateFieldMap_kernel X.ideal K]
    exact RingHom.mem_ker.mpr hzero
  have hcoords :
      (fun o : Option (Fin m) => φ (o.elim g f)) =
        (fun o : Option (Fin m) => φ g * o.elim 1 y) := by
    funext o
    cases o with
    | none => simp
    | some i =>
      change φ (f i) = φ g * (φ (f i) / φ g)
      calc
        φ (f i) = φ (f i) / φ g * φ g := (div_mul_cancel₀ _ hφg).symm
        _ = φ g * (φ (f i) / φ g) := by ring
  change φ (MvPolynomial.aeval (fun o : Option (Fin m) => o.elim g f)
    (OAI.PiExponentJets.W22.homogenize q)) = _
  rw [MvPolynomial.comp_aeval_apply, hcoords]
  have hscale := aeval_homogeneous_scaled K
    (OAI.PiExponentJets.W22.homogenize q) q.totalDegree
    (OAI.PiExponentJets.W22.homogenize_isHomogeneous q) (φ g)
    (fun o : Option (Fin m) => o.elim 1 y)
  rw [aeval_homogenize_one K q y] at hscale
  calc
    _ = φ g ^ q.totalDegree * MvPolynomial.aeval y q := hscale
    _ = φ g ^ q.totalDegree *
        rationalFieldPullback K φ f g q := by
      congr 1
theorem rationalFieldPullback_kernel {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible)
    (K : Type*) [Field K] [Algebra ℂ K] [Algebra (Poly n ⧸ X.ideal) K]
    [IsScalarTower ℂ (Poly n ⧸ X.ideal) K] [IsFractionRing (Poly n ⧸ X.ideal) K]
    (f : Fin m → Poly n) (g : Poly n) (hg : g ∉ X.ideal) :
    RingHom.ker (rationalFieldPullback K (coordinateFieldMap X.ideal K) f g) =
      (rationalImage X f g).ideal := by
  let φ := coordinateFieldMap X.ideal K
  have hkerφ : RingHom.ker φ = X.ideal := coordinateFieldMap_kernel X.ideal K
  have hφg : φ g ≠ 0 := by
    intro h
    apply hg
    rw [← hkerφ]
    exact RingHom.mem_ker.mpr h
  ext q
  change rationalFieldPullback K φ f g q = 0 ↔ q ∈ (rationalImage X f g).ideal
  constructor
  · intro hq
    have hnumK : φ (rationalNumerator f g q) = 0 := by
      rw [rationalNumerator_field_eval X K f g hg q, hq, mul_zero]
    have hnumI : rationalNumerator f g q ∈ X.ideal := by
      rw [← hkerφ]
      exact RingHom.mem_ker.mpr hnumK
    have hnumEval := (mem_ideal_iff_eval_zero X (rationalNumerator f g q)).mp hnumI
    change q ∈ MvPolynomial.vanishingIdeal ℂ
      {y | ∃ x ∈ X, MvPolynomial.eval x g ≠ 0 ∧ rationalPoint f g x = y}
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro y ⟨x, hx, hgx, rfl⟩
    have h := hnumEval x hx
    rw [rationalNumerator_eval f g q x hgx] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hgx)
  · intro hq
    have hopen : ForGeneralPoint X (fun x => MvPolynomial.eval x g ≠ 0 ∧
        MvPolynomial.eval x (rationalNumerator f g q) = 0) := by
      have hgopen : ForGeneralPoint X (fun x => MvPolynomial.eval x g ≠ 0) := by
        obtain ⟨x, hx, hxg⟩ : ∃ x ∈ X, MvPolynomial.eval x g ≠ 0 := by
          by_contra h
          apply hg
          apply (mem_ideal_iff_eval_zero X g).mpr
          intro x hx
          by_contra hxg
          exact h ⟨x, hx, hxg⟩
        exact ⟨g, ⟨x, hx, hxg⟩, fun _ _ h => h⟩
      refine hgopen.mono ?_
      intro x hx hxg
      refine ⟨hxg, ?_⟩
      have hqEval : MvPolynomial.eval (rationalPoint f g x) q = 0 := by
        change q ∈ MvPolynomial.vanishingIdeal ℂ
          {y | ∃ x ∈ X, MvPolynomial.eval x g ≠ 0 ∧ rationalPoint f g x = y} at hq
        exact (MvPolynomial.mem_vanishingIdeal_iff.mp hq)
          (rationalPoint f g x) ⟨x, hx, hxg, rfl⟩
      rw [rationalNumerator_eval f g q x hxg, hqEval, mul_zero]
    have hnumAll : ∀ x ∈ X, MvPolynomial.eval x (rationalNumerator f g q) = 0 :=
      ForGeneralPoint.eval_zero hX _ (hopen.mono fun _ _ h => h.2)
    have hnumI : rationalNumerator f g q ∈ X.ideal :=
      (mem_ideal_iff_eval_zero X _).mpr hnumAll
    have hnumK : φ (rationalNumerator f g q) = 0 := by
      exact RingHom.mem_ker.mp (hkerφ ▸ hnumI)
    rw [rationalNumerator_field_eval X K f g hg q] at hnumK
    exact (mul_eq_zero.mp hnumK).resolve_left (pow_ne_zero _ hφg)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.DerivationExtensions
noncomputable section
namespace DistinctDistances.TrackD
open scoped TensorProduct BigOperators Classical
noncomputable section
set_option maxHeartbeats 600000 in
theorem derivation_descends (R A B M : Type*)
    [CommRing R] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra R A] [Algebra R B] [Module R M] [Module A M] [Module B M]
    [IsScalarTower R A M] [IsScalarTower R B M]
    (q : A →ₐ[R] B) (hq : Function.Surjective q)
    (hsmul : ∀ a : A, ∀ m : M, a • m = q a • m)
    (δ : Derivation R A M) (hδ : ∀ a : A, q a = 0 → δ a = 0) :
    ∃ ε : Derivation R B M, ∀ a : A, ε (q a) = δ a := by
  let f := q.toLinearMap
  have hker : LinearMap.ker f ≤ LinearMap.ker (δ : A →ₗ[R] M) := by
    intro a ha
    exact hδ a ha
  let e := f.quotKerEquivOfSurjective hq
  let L : B →ₗ[R] M :=
    ((LinearMap.ker f).liftQ (δ : A →ₗ[R] M) hker).comp e.symm.toLinearMap
  have hL : ∀ a : A, L (q a) = δ a := by
    intro a
    change (LinearMap.ker f).liftQ (δ : A →ₗ[R] M) hker (e.symm (f a)) = δ a
    have he : e.symm (f a) = Submodule.Quotient.mk a :=
      f.quotKerEquivOfSurjective_symm_apply hq a
    rw [he]
    rfl
  refine ⟨{ toLinearMap := L, map_one_eq_zero' := ?_, leibniz' := ?_ }, hL⟩
  · rw [← map_one q, hL, δ.map_one_eq_zero]
  · intro b c
    obtain ⟨a, rfl⟩ := hq b
    obtain ⟨a', rfl⟩ := hq c
    rw [← map_mul q, hL, hL, hL, δ.leibniz, hsmul, hsmul]
theorem derivation_extends_localization (R A E M : Type*)
    [CommRing R] [CommRing A] [CommRing E] [AddCommGroup M]
    [Algebra R A] [Algebra R E] [Algebra A E] [IsScalarTower R A E]
    [Module R M] [Module A M] [Module E M]
    [IsScalarTower R A M] [IsScalarTower R E M] [IsScalarTower A E M]
    [Algebra.FormallyEtale A E] (δ : Derivation R A M) :
    ∃ ε : Derivation R E M, ∀ a : A, ε (algebraMap A E a) = δ a := by
  let L := (δ.liftKaehlerDifferential.liftBaseChange E).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A E).symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D R E), ?_⟩
  intro a
  simp [L, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul]
set_option maxHeartbeats 600000 in
theorem derivation_extends_smooth_field (R E K : Type*)
    [CommRing R] [Field E] [Field K]
    [Algebra R E] [Algebra R K] [Algebra E K] [IsScalarTower R E K]
    [Algebra.FormallySmooth E K] (δ : Derivation R E K) :
    ∃ ε : Derivation R K K, ∀ a : E, ε (algebraMap E K a) = δ a := by
  let f := KaehlerDifferential.mapBaseChange R E K
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr
    (mapBaseChange_injective_of_smooth R E K)
  let L := (δ.liftKaehlerDifferential.liftBaseChange K).comp f.leftInverse
  refine ⟨L.compDer (KaehlerDifferential.D R K), ?_⟩
  intro a
  have heq : KaehlerDifferential.D R K (algebraMap E K a) =
      f (1 ⊗ₜ[E] KaehlerDifferential.D R E a) := by
    simp [f]
  change (δ.liftKaehlerDifferential.liftBaseChange K)
    (f.leftInverse (KaehlerDifferential.D R K (algebraMap E K a))) = δ a
  rw [heq, LinearMap.leftInverse_apply_of_inj hf,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.FieldTangent
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
def fieldTangent {n : ℕ} (I : Ideal (Poly n)) (K : Type*) [Field K] [Algebra ℂ K]
    (φ : Poly n →ₐ[ℂ] K) : Submodule K (Fin n → K) :=
  ⨅ p : I, LinearMap.ker
    (∑ i : Fin n, φ (MvPolynomial.pderiv i p.val) • LinearMap.proj i)
theorem mem_fieldTangent {n : ℕ} (I : Ideal (Poly n)) (K : Type*)
    [Field K] [Algebra ℂ K] (φ : Poly n →ₐ[ℂ] K) (v : Fin n → K) :
    v ∈ fieldTangent I K φ ↔
      ∀ p ∈ I, ∑ i : Fin n, φ (MvPolynomial.pderiv i p) * v i = 0 := by
  simp only [fieldTangent, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  exact ⟨fun h p hp => h ⟨p, hp⟩, fun h p => h p.val p.property⟩
def fieldRationalDifferential {n m : ℕ} (K : Type*) [Field K] [Algebra ℂ K]
    (φ : Poly n →ₐ[ℂ] K) (f : Fin m → Poly n) (g : Poly n) :
    (Fin n → K) →ₗ[K] (Fin m → K) :=
  LinearMap.pi fun j =>
    (φ g)⁻¹ • (∑ i : Fin n, φ (MvPolynomial.pderiv i (f j)) • LinearMap.proj i) -
      (φ (f j) / (φ g)^2) •
        (∑ i : Fin n, φ (MvPolynomial.pderiv i g) • LinearMap.proj i)
set_option maxHeartbeats 600000 in
theorem coordinate_tangent_derivation_into {n : ℕ} (I : Ideal (Poly n))
    (E K : Type*) [Field E] [Field K]
    [Algebra ℂ E] [Algebra ℂ K] [Algebra E K] [IsScalarTower ℂ E K]
    [Algebra (Poly n ⧸ I) E] [Algebra (Poly n ⧸ I) K]
    [IsScalarTower ℂ (Poly n ⧸ I) E] [IsScalarTower ℂ (Poly n ⧸ I) K]
    [IsScalarTower (Poly n ⧸ I) E K] [IsFractionRing (Poly n ⧸ I) E]
    (v : Fin n → K)
    (hv : v ∈ fieldTangent I K
      ((IsScalarTower.toAlgHom ℂ E K).comp (coordinateFieldMap I E))) :
    ∃ δ : Derivation ℂ E K, ∀ i : Fin n,
      δ (coordinateFieldMap I E (MvPolynomial.X i)) = v i := by
  let φ := (IsScalarTower.toAlgHom ℂ E K).comp (coordinateFieldMap I E)
  letI : Algebra (Poly n) K := φ.toRingHom.toAlgebra
  letI : Module (Poly n) K := (φ.toRingHom.toAlgebra).toModule
  letI : IsScalarTower ℂ (Poly n) K := IsScalarTower.of_algHom φ
  let δ := MvPolynomial.mkDerivation ℂ v
  have hδ : ∀ p : Poly n, δ p = ∑ i : Fin n, φ (MvPolynomial.pderiv i p) * v i := by
    intro p
    simpa [δ, φ, coordinateFieldMap, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using
      mk_derivation_sum K v p
  obtain ⟨ε, hε⟩ := derivation_descends ℂ (Poly n) (Poly n ⧸ I) K
    (Ideal.Quotient.mkₐ ℂ I) Ideal.Quotient.mk_surjective
    (by
      intro p z
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      rw [IsScalarTower.algebraMap_apply (Poly n ⧸ I) E K]
      rfl) δ (by
      intro p hp
      rw [hδ]
      exact (mem_fieldTangent I K φ v).mp hv p (Ideal.Quotient.eq_zero_iff_mem.mp hp))
  letI : Algebra.FormallyEtale (Poly n ⧸ I) E :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Poly n ⧸ I))
  obtain ⟨ζ, hζ⟩ := derivation_extends_localization ℂ (Poly n ⧸ I) E K ε
  refine ⟨ζ, ?_⟩
  intro i
  change ζ (algebraMap (Poly n ⧸ I) E (Ideal.Quotient.mk I (MvPolynomial.X i))) = v i
  exact (hζ (Ideal.Quotient.mk I (MvPolynomial.X i))).trans
    ((hε (MvPolynomial.X i)).trans (MvPolynomial.mkDerivation_X _ _ i))
set_option maxHeartbeats 600000 in
theorem field_rational_tangent_surjective {n m : ℕ}
    (I : Ideal (Poly n)) (J : Ideal (Poly m)) (E K : Type*) [Field E] [Field K]
    [Algebra ℂ E] [Algebra ℂ K] [Algebra E K] [IsScalarTower ℂ E K]
    [Algebra (Poly n ⧸ I) K] [IsScalarTower ℂ (Poly n ⧸ I) K]
    [IsFractionRing (Poly n ⧸ I) K]
    [Algebra (Poly m ⧸ J) E] [Algebra (Poly m ⧸ J) K]
    [IsScalarTower ℂ (Poly m ⧸ J) E] [IsScalarTower ℂ (Poly m ⧸ J) K]
    [IsScalarTower (Poly m ⧸ J) E K] [IsFractionRing (Poly m ⧸ J) E]
    [Algebra.FormallySmooth E K]
    (f : Fin m → Poly n) (g : Poly n) (hg : coordinateFieldMap I K g ≠ 0)
    (hcoords : ∀ i : Fin m,
      algebraMap E K (coordinateFieldMap J E (MvPolynomial.X i)) =
        coordinateFieldMap I K (f i) / coordinateFieldMap I K g) :
    fieldTangent J K ((IsScalarTower.toAlgHom ℂ E K).comp (coordinateFieldMap J E)) ≤
      (fieldTangent I K (coordinateFieldMap I K)).map
        (fieldRationalDifferential K (coordinateFieldMap I K) f g) := by
  intro v hv
  obtain ⟨δ, hδ⟩ := coordinate_tangent_derivation_into J E K v hv
  obtain ⟨ζ, hζ⟩ := derivation_extends_smooth_field ℂ E K δ
  let φ := coordinateFieldMap I K
  let u : Fin n → K := fun i => ζ (φ (MvPolynomial.X i))
  refine Submodule.mem_map.mpr ⟨u, ?_, ?_⟩
  · apply (mem_fieldTangent I K φ u).mpr
    intro p hp
    rw [← derivation_poly_eval K φ ζ]
    have hpzero : φ p = 0 := RingHom.mem_ker.mp
      ((coordinateFieldMap_kernel I K).symm ▸ hp)
    rw [hpzero, map_zero]
  · funext i
    have hval : ζ (φ (f i) / φ g) = v i := by
      rw [← hcoords i, hζ, hδ]
    rw [Derivation.leibniz_div, derivation_poly_eval K φ ζ (f i),
      derivation_poly_eval K φ ζ g] at hval
    simp only [fieldRationalDifferential, LinearMap.pi_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
    change (φ g)⁻¹ * (∑ j : Fin n, φ (MvPolynomial.pderiv j (f i)) * u j) -
      (φ (f i) / (φ g)^2) * (∑ j : Fin n, φ (MvPolynomial.pderiv j g) * u j) = v i
    change (φ g)⁻¹ ^ 2 * ((φ g) *
      (∑ j : Fin n, φ (MvPolynomial.pderiv j (f i)) * u j) -
      (φ (f i)) * (∑ j : Fin n, φ (MvPolynomial.pderiv j g) * u j)) = v i at hval
    field_simp [hg] at hval ⊢
    linear_combination hval
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.RationalFieldEmbedding
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 800000 in
theorem rational_function_field_embedding {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible)
    (f : Fin m → Poly n) (g : Poly n) (hg : g ∉ X.ideal)
    (E K : Type*) [Field E] [Field K]
    [Algebra ℂ E] [Algebra ℂ K]
    [Algebra (Poly n ⧸ X.ideal) K] [IsScalarTower ℂ (Poly n ⧸ X.ideal) K]
    [IsFractionRing (Poly n ⧸ X.ideal) K]
    [Algebra (Poly m ⧸ (rationalImage X f g).ideal) E]
    [IsScalarTower ℂ (Poly m ⧸ (rationalImage X f g).ideal) E]
    [IsFractionRing (Poly m ⧸ (rationalImage X f g).ideal) E] :
    ∃ η : E →ₐ[ℂ] K, ∀ p : Poly m,
      η (coordinateFieldMap (rationalImage X f g).ideal E p) =
        rationalFieldPullback K (coordinateFieldMap X.ideal K) f g p := by
  let Y := rationalImage X f g
  let ψ := rationalFieldPullback K (coordinateFieldMap X.ideal K) f g
  have hker : RingHom.ker ψ = Y.ideal := rationalFieldPullback_kernel X hX K f g hg
  have hz : ∀ p ∈ Y.ideal, ψ p = 0 := by
    intro p hp
    exact RingHom.mem_ker.mp (hker.symm ▸ hp)
  let q : (Poly m ⧸ Y.ideal) →ₐ[ℂ] K := Ideal.Quotient.liftₐ Y.ideal ψ hz
  have hqp (p : Poly m) : q (Ideal.Quotient.mk Y.ideal p) = ψ p := by
    change Ideal.Quotient.lift Y.ideal ψ.toRingHom hz
      (Ideal.Quotient.mk Y.ideal p) = ψ p
    exact Ideal.Quotient.lift_mk Y.ideal ψ.toRingHom hz
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hp : ψ p = 0 := (hqp p).symm.trans ha
    exact hker ▸ RingHom.mem_ker.mpr hp
  let η : E →ₐ[ℂ] K := IsFractionRing.liftAlgHom hq
  refine ⟨η, ?_⟩
  intro p
  change η (algebraMap (Poly m ⧸ Y.ideal) E (Ideal.Quotient.mk Y.ideal p)) = ψ p
  have hlift : η (algebraMap (Poly m ⧸ Y.ideal) E (Ideal.Quotient.mk Y.ideal p)) =
      q (Ideal.Quotient.mk Y.ideal p) := by
    exact IsFractionRing.lift_algebraMap hq _
  exact hlift.trans (hqp p)
set_option maxHeartbeats 800000 in
theorem rational_function_field_tangent_surjective {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible)
    (f : Fin m → Poly n) (g : Poly n) (hg : g ∉ X.ideal)
    (K : Type*) [Field K] [Algebra ℂ K]
    [Algebra (Poly n ⧸ X.ideal) K] [IsScalarTower ℂ (Poly n ⧸ X.ideal) K]
    [IsFractionRing (Poly n ⧸ X.ideal) K] :
    fieldTangent (rationalImage X f g).ideal K
        (rationalFieldPullback K (coordinateFieldMap X.ideal K) f g) ≤
      (fieldTangent X.ideal K (coordinateFieldMap X.ideal K)).map
        (fieldRationalDifferential K (coordinateFieldMap X.ideal K) f g) := by
  let Y := rationalImage X f g
  letI : Y.ideal.IsPrime := rational_image_irreducible X hX f g hg
  let E := FractionRing (Poly m ⧸ Y.ideal)
  obtain ⟨η, hη⟩ := rational_function_field_embedding X hX f g hg E K
  letI : Algebra E K := η.toRingHom.toAlgebra
  letI : IsScalarTower ℂ E K := IsScalarTower.of_algHom η
  letI : Algebra (Poly m ⧸ Y.ideal) K :=
    ((η.toRingHom).comp (algebraMap (Poly m ⧸ Y.ideal) E)).toAlgebra
  letI : IsScalarTower (Poly m ⧸ Y.ideal) E K :=
    IsScalarTower.of_algebraMap_eq' (R := Poly m ⧸ Y.ideal) (S := E) (A := K) rfl
  letI : IsScalarTower ℂ (Poly m ⧸ Y.ideal) K :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := Poly m ⧸ Y.ideal) (A := K) (by
      intro z
      change algebraMap ℂ K z = η (algebraMap (Poly m ⧸ Y.ideal) E
        (algebraMap ℂ (Poly m ⧸ Y.ideal) z))
      rw [← IsScalarTower.algebraMap_apply ℂ (Poly m ⧸ Y.ideal) E]
      exact (η.commutes z).symm)
  letI : Algebra.EssFiniteType (Poly n ⧸ X.ideal) K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors (Poly n ⧸ X.ideal))
  letI : Algebra.EssFiniteType ℂ K := Algebra.EssFiniteType.comp ℂ (Poly n ⧸ X.ideal) K
  letI : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp ℂ E K
  letI : CharZero E := charZero_of_inj_zero (by
    intro a ha
    have hc : (a : ℂ) = 0 := (algebraMap ℂ E).injective (by simpa using ha)
    exact_mod_cast hc)
  have hψ : (IsScalarTower.toAlgHom ℂ E K).comp (coordinateFieldMap Y.ideal E) =
      rationalFieldPullback K (coordinateFieldMap X.ideal K) f g := by
    apply AlgHom.ext
    intro p
    change η (coordinateFieldMap Y.ideal E p) = _
    exact hη p
  have hgne : coordinateFieldMap X.ideal K g ≠ 0 := by
    intro hzero
    apply hg
    exact coordinateFieldMap_kernel X.ideal K ▸ RingHom.mem_ker.mpr hzero
  have hcoords : ∀ i : Fin m,
      algebraMap E K (coordinateFieldMap Y.ideal E (MvPolynomial.X i)) =
        coordinateFieldMap X.ideal K (f i) / coordinateFieldMap X.ideal K g := by
    intro i
    change η (coordinateFieldMap Y.ideal E (MvPolynomial.X i)) = _
    simpa [rationalFieldPullback] using hη (MvPolynomial.X i)
  have h := field_rational_tangent_surjective X.ideal Y.ideal E K f g hgne hcoords
  simpa only [hψ] using h
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.GenericMatrixRank
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
private def rankPadding {R : Type*} [Zero R] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) R) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) R :=
  Matrix.fromBlocks 0 M 0 0
private theorem map_rankPadding {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    {r c : ℕ} (f : R →+* S) (M : Matrix (Fin r) (Fin c) R) :
    (rankPadding M).map f = rankPadding (M.map f) := by
  ext i j
  cases i <;> cases j <;> simp [rankPadding, Matrix.fromBlocks]
private def rankPaddingColumnMap {K : Type*} [Semiring K] {r c : ℕ} :
    (Fin r → K) →ₗ[K] (Fin r ⊕ Fin c → K) where
  toFun v := Sum.elim v (fun _ => 0)
  map_add' v w := by funext i; cases i <;> simp
  map_smul' a v := by funext i; cases i <;> simp
private theorem rank_rankPadding {K : Type*} [Field K] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) K) : (rankPadding M).rank = M.rank := by
  let e := rankPaddingColumnMap (K := K) (r := r) (c := c)
  have he : Function.Injective e := by
    intro v w h
    funext i
    have hi := congrFun h (Sum.inl i)
    exact hi
  have hcols (j : Fin c) : (rankPadding M).col (Sum.inr j) = e (M.col j) := by
    funext i
    cases i <;> simp [e, rankPadding, rankPaddingColumnMap, Matrix.fromBlocks]
  have hzero (j : Fin r) : (rankPadding M).col (Sum.inl j) = 0 := by
    funext i
    cases i <;> simp [rankPadding, Matrix.fromBlocks]
  have hspan :
      Submodule.span K (Set.range (rankPadding M).col) =
        (Submodule.span K (Set.range M.col)).map e := by
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro v ⟨i, rfl⟩
      cases i with
      | inl i =>
        rw [hzero]
        exact Submodule.zero_mem _
      | inr i =>
        rw [hcols]
        exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.map_span]
      apply Submodule.span_le.2
      rintro v ⟨w, hw, rfl⟩
      rcases hw with ⟨j, rfl⟩
      rw [← hcols j]
      exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
  calc
    (rankPadding M).rank = Module.finrank K (Submodule.span K (Set.range (rankPadding M).col)) :=
      Matrix.rank_eq_finrank_span_cols _
    _ = Module.finrank K ((Submodule.span K (Set.range M.col)).map e) := by rw [hspan]
    _ = Module.finrank K (Submodule.span K (Set.range M.col)) :=
      (Submodule.equivMapOfInjective e he _).finrank_eq.symm
    _ = M.rank := (Matrix.rank_eq_finrank_span_cols M).symm
private theorem rank_normalBlock {K : Type*} [Field K] (k l : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K)
      0 0 (0 : Matrix (Fin l) (Fin l) K)).rank = k := by
  let B : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K :=
    Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) 0 0 0
  have hlower : k ≤ B.rank := by
    have hsub : B.submatrix Sum.inl Sum.inl = 1 := by
      ext i j
      simp [B]
    calc
      k = (1 : Matrix (Fin k) (Fin k) K).rank := by simp
      _ = (B.submatrix Sum.inl Sum.inl).rank := by rw [hsub]
      _ ≤ B.rank := Matrix.rank_submatrix_le B Sum.inl Sum.inl
  have hrows : Function.support B.row ⊆
      ((Finset.univ.image Sum.inl : Finset (Fin k ⊕ Fin l)) : Set (Fin k ⊕ Fin l)) := by
    intro i hi
    simp only [Function.mem_support] at hi
    cases i with
    | inl i => exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    | inr i =>
      exfalso
      apply hi
      funext j
      cases j <;> simp [B, Matrix.fromBlocks]
  have hupper : B.rank ≤ k := by
    calc
      B.rank ≤ (Finset.univ.image Sum.inl).card :=
        Matrix.rank_le_card_of_support_subset B _ hrows
      _ = k := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective]
        simp
  exact Nat.le_antisymm hupper hlower
theorem polynomial_matrix_generic_rank {n r c : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible)
    (K : Type*) [Field K] [Algebra ℂ K] [Algebra (Poly n ⧸ X.ideal) K]
    [IsScalarTower ℂ (Poly n ⧸ X.ideal) K] [IsFractionRing (Poly n ⧸ X.ideal) K]
    (M : Matrix (Fin r) (Fin c) (Poly n)) :
    ForGeneralPoint X (fun x =>
      (M.map (MvPolynomial.eval x)).rank =
        (M.map (coordinateFieldMap X.ideal K)).rank) := by
  let ι := Fin r ⊕ Fin c
  let φ : Poly n →+* K := (coordinateFieldMap X.ideal K).toRingHom
  let P : Matrix ι ι (Poly n) := rankPadding M
  let PK : Matrix ι ι K := P.map φ
  have hPKpad : P.map φ = rankPadding (M.map φ) := by
    ext i j
    cases i <;> cases j <;> simp [P, rankPadding, Matrix.fromBlocks]
  have hPKrank : PK.rank = (M.map φ).rank := by
    dsimp only [PK]
    change (P.map φ).rank = (M.map φ).rank
    rw [hPKpad]
    exact rank_rankPadding _
  obtain ⟨V, U, e, hV, hU, hnormal⟩ := Matrix.exists_rank_normal_form PK
  obtain ⟨qV, av, hqV, hav⟩ := polynomial_common_denominator X.ideal K
    (Finset.univ : Finset (ι × ι)) (fun ij => V ij.1 ij.2)
  obtain ⟨qU, au, hqU, hau⟩ := polynomial_common_denominator X.ideal K
    (Finset.univ : Finset (ι × ι)) (fun ij => U ij.1 ij.2)
  let VP : Matrix ι ι (Poly n) := Matrix.of fun i j => av (i, j)
  let UP : Matrix ι ι (Poly n) := Matrix.of fun i j => au (i, j)
  have hvmap : VP.map φ = φ qV • V := by
    ext i j
    change φ (av (i, j)) = φ qV * V i j
    exact hav (i, j) (Finset.mem_univ _)
  have humap : UP.map φ = φ qU • U := by
    ext i j
    change φ (au (i, j)) = φ qU * U i j
    exact hau (i, j) (Finset.mem_univ _)
  let Dpoly : Matrix ι ι (Poly n) :=
    (Matrix.fromBlocks (1 : Matrix (Fin PK.rank) (Fin PK.rank) (Poly n))
      0 0 0).submatrix e e
  let Dfield : Matrix ι ι K :=
    (Matrix.fromBlocks (1 : Matrix (Fin PK.rank) (Fin PK.rank) K)
      0 0 0).submatrix e e
  have hDmap : Dpoly.map φ = Dfield := by
    ext i j
    cases hi : e i <;> cases hj : e j <;>
      simp [Dpoly, Dfield, hi, hj, Matrix.fromBlocks, Matrix.one_apply]
  have hclear : (VP.map φ) * PK * (UP.map φ) = (φ qV * φ qU) • Dfield := by
    calc
      (VP.map φ) * PK * (UP.map φ) =
          (φ qV * φ qU) • (V * PK * U) := by
        rw [hvmap, humap]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        ring
      _ = (φ qV * φ qU) • Dfield := by rw [hnormal]
  let H : Matrix ι ι (Poly n) := VP * P * UP - (qV * qU) • Dpoly
  have hleft : (VP * P * UP).map φ = (VP.map φ) * PK * (UP.map φ) := by
    rw [Matrix.map_mul, Matrix.map_mul]
  have hright : ((qV * qU) • Dpoly).map φ = (φ qV * φ qU) • Dfield := by
    calc
      ((qV * qU) • Dpoly).map φ = φ (qV * qU) • Dpoly.map φ := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      _ = (φ qV * φ qU) • Dfield := by rw [map_mul, hDmap]
  have hHentry (i j : ι) : φ (H i j) = 0 := by
    change φ ((VP * P * UP) i j - ((qV * qU) • Dpoly) i j) = 0
    rw [map_sub]
    have hleftij : φ ((VP * P * UP) i j) =
        ((VP.map φ) * PK * (UP.map φ)) i j := by
      have h := congrArg (fun A : Matrix ι ι K => A i j) hleft
      simpa using h
    have hrightij : φ (((qV * qU) • Dpoly) i j) =
        ((φ qV * φ qU) • Dfield) i j := by
      have h := congrArg (fun A : Matrix ι ι K => A i j) hright
      simpa using h
    rw [hleftij, hrightij]
    exact sub_eq_zero.mpr (congrArg (fun A : Matrix ι ι K => A i j) hclear)
  have hker : RingHom.ker φ = X.ideal := coordinateFieldMap_kernel X.ideal K
  let G : Poly n := qV * qU * VP.det * UP.det
  have hvdet : φ VP.det ≠ 0 := by
    have hdet : φ VP.det = (VP.map φ).det := RingHom.map_det φ VP
    rw [hdet, hvmap, Matrix.det_smul]
    have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    exact mul_ne_zero (pow_ne_zero _ hqV) hVdet.ne_zero
  have hudet : φ UP.det ≠ 0 := by
    have hdet : φ UP.det = (UP.map φ).det := RingHom.map_det φ UP
    rw [hdet, humap, Matrix.det_smul]
    have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
    exact mul_ne_zero (pow_ne_zero _ hqU) hUdet.ne_zero
  have hGφ : φ G ≠ 0 := by
    dsimp [G]
    simp only [map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hqV hqU) hvdet) hudet
  have hGnot : G ∉ X.ideal := by
    intro hG
    have hGker : G ∈ RingHom.ker φ := by rw [hker]; exact hG
    exact hGφ (RingHom.mem_ker.mp hGker)
  have hGexists : ∃ x ∈ X, MvPolynomial.eval x G ≠ 0 := by
    by_contra hn
    apply hGnot
    apply (mem_ideal_iff_eval_zero X G).mpr
    intro x hx
    by_contra hne
    exact hn ⟨x, hx, hne⟩
  refine ⟨G, hGexists, ?_⟩
  intro x hx hGx
  have hGx' : MvPolynomial.eval x qV * MvPolynomial.eval x qU *
      MvPolynomial.eval x VP.det * MvPolynomial.eval x UP.det ≠ 0 := by
    simpa [G, map_mul] using hGx
  rcases mul_ne_zero_iff.mp hGx' with ⟨hGx'', hUPxdet⟩
  rcases mul_ne_zero_iff.mp hGx'' with ⟨hGx''', hVPxdet⟩
  rcases mul_ne_zero_iff.mp hGx''' with ⟨hqVx, hqUx⟩
  have hVPdetx : (VP.map (MvPolynomial.eval x)).det ≠ 0 := by
    have hdet : MvPolynomial.eval x VP.det = (VP.map (MvPolynomial.eval x)).det :=
      RingHom.map_det (MvPolynomial.eval x) VP
    rw [← hdet]
    exact hVPxdet
  have hUPdetx : (UP.map (MvPolynomial.eval x)).det ≠ 0 := by
    have hdet : MvPolynomial.eval x UP.det = (UP.map (MvPolynomial.eval x)).det :=
      RingHom.map_det (MvPolynomial.eval x) UP
    rw [← hdet]
    exact hUPxdet
  have hHpoint : H.map (MvPolynomial.eval x) = 0 := by
    ext i j
    have hHij : H i j ∈ X.ideal := by
      rw [← hker]
      exact RingHom.mem_ker.mpr (hHentry i j)
    exact (mem_ideal_iff_eval_zero X (H i j)).mp hHij x hx
  have hEvalLeft : (VP * P * UP).map (MvPolynomial.eval x) =
      (VP.map (MvPolynomial.eval x)) * (P.map (MvPolynomial.eval x)) *
        (UP.map (MvPolynomial.eval x)) := by
    rw [Matrix.map_mul, Matrix.map_mul]
  have hsmul : ((qV * qU) • Dpoly).map (MvPolynomial.eval x) =
      (MvPolynomial.eval x qV * MvPolynomial.eval x qU) •
        (Dpoly.map (MvPolynomial.eval x)) := by
    ext i j
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  have hpoint : (VP.map (MvPolynomial.eval x)) * (P.map (MvPolynomial.eval x)) *
      (UP.map (MvPolynomial.eval x)) =
        (MvPolynomial.eval x qV * MvPolynomial.eval x qU) •
          (Dpoly.map (MvPolynomial.eval x)) := by
    ext i j
    have hzero : MvPolynomial.eval x (H i j) = 0 := by
      have h := congrArg (fun A : Matrix ι ι ℂ => A i j) hHpoint
      simpa using h
    dsimp only [H] at hzero
    rw [Matrix.sub_apply, map_sub] at hzero
    have hleftij : MvPolynomial.eval x ((VP * P * UP) i j) =
        ((VP.map (MvPolynomial.eval x)) * (P.map (MvPolynomial.eval x)) *
          (UP.map (MvPolynomial.eval x))) i j := by
      have h := congrArg (fun A : Matrix ι ι ℂ => A i j) hEvalLeft
      simpa using h
    have hrightij : MvPolynomial.eval x (((qV * qU) • Dpoly) i j) =
        ((MvPolynomial.eval x qV * MvPolynomial.eval x qU) •
          (Dpoly.map (MvPolynomial.eval x))) i j := by
      have h := congrArg (fun A : Matrix ι ι ℂ => A i j) hsmul
      simpa using h
    rw [hleftij, hrightij] at hzero
    exact sub_eq_zero.mp hzero
  have hDmapxrank : (Dpoly.map (MvPolynomial.eval x)).rank = PK.rank := by
    have hDmapx : Dpoly.map (MvPolynomial.eval x) =
        (Matrix.fromBlocks (1 : Matrix (Fin PK.rank) (Fin PK.rank) ℂ)
          0 0 0).submatrix e e := by
      ext i j
      cases hi : e i <;> cases hj : e j <;>
        simp [Dpoly, hi, hj, Matrix.fromBlocks, Matrix.one_apply]
    calc
      (Dpoly.map (MvPolynomial.eval x)).rank =
          (Matrix.fromBlocks (1 : Matrix (Fin PK.rank) (Fin PK.rank) ℂ)
            0 0 0).rank := by rw [hDmapx, Matrix.rank_submatrix]
      _ = PK.rank := rank_normalBlock _ _
  have hsmulrank :
      (((MvPolynomial.eval x qV * MvPolynomial.eval x qU) •
        (Dpoly.map (MvPolynomial.eval x))).rank) = PK.rank := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors]
    · exact hDmapxrank
    · exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hqVx hqUx)
  have hmulrank :
      ((VP.map (MvPolynomial.eval x)) * (P.map (MvPolynomial.eval x)) *
        (UP.map (MvPolynomial.eval x))).rank = (P.map (MvPolynomial.eval x)).rank := by
    rw [Matrix.mul_assoc,
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hVPdetx,
      Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hUPdetx]
  calc
    (M.map (MvPolynomial.eval x)).rank = (P.map (MvPolynomial.eval x)).rank := by
      rw [map_rankPadding]
      exact (rank_rankPadding _).symm
    _ = PK.rank := by rw [← hmulrank, hpoint, hsmulrank]
    _ = (M.map φ).rank := hPKrank
end
end DistinctDistances.TrackD
end

-- DistinctDistances.Bridges.CurveInvariants
noncomputable section
namespace DistinctDistances.Bridges
noncomputable section
theorem linearPolynomial_slope_nat (P : Polynomial ℚ) (hdeg : P.natDegree ≤ 1)
    (hpos : 0 ≤ P.coeff 1) (N : ℕ)
    (hN : ∀ t ≥ N, ∃ a : ℕ, P.eval (t : ℚ) = (a : ℚ)) :
    ∃ a : ℕ, P.coeff 1 = (a : ℚ) := by
  obtain ⟨a, ha⟩ := hN N le_rfl
  obtain ⟨b, hb⟩ := hN (N+1) (Nat.le_succ N)
  have he : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  have hs : P.coeff 1 = (b : ℚ) - (a : ℚ) := by
    rw [he] at ha hb
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Nat.cast_add, Nat.cast_one] at ha hb
    linarith
  have hab : a ≤ b := by exact_mod_cast (by linarith [hpos] : (a : ℚ) ≤ (b : ℚ))
  exact ⟨b-a, by rw [Nat.cast_sub hab]; exact hs⟩
theorem curve_degree_nat {n : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) (hdim : Y.dimension = 1) :
    ∃ a : ℕ, Y.degree = (a : ℚ) := by
  have hdegree : Y.degree = Y.hilbertPolynomial.coeff 1 := by
    change ((Y.dimension).factorial : ℚ) * Y.hilbertPolynomial.coeff Y.dimension = _
    simp [hdim]
  rw [hdegree]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp Y.hilbert_eventually
  apply linearPolynomial_slope_nat Y.hilbertPolynomial hdim.le
    (by rw [← hdegree]; exact (Y.one_le_degree hY.ne_top).trans' (by norm_num)) N
  intro t ht
  exact ⟨Y.hilbert t, (hN t ht).symm⟩
theorem curve_multiplicity_nat {n : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) (hdim : Y.dimension = 1) (p : Point n) :
    ∃ m : ℕ, Y.multiplicity p = (m : ℚ) := by
  by_cases hp : p ∈ Y
  · have hlocal : Y.localDimension p = 1 :=
      (Y.localDimension_eq_dimension p hY hp).trans hdim
    have hm : Y.multiplicity p = (Y.localHilbertPolynomial p).coeff 1 := by
      simp [AffineVariety.multiplicity, hlocal]
    rw [hm]
    obtain ⟨N, hN⟩ := (Y.localHilbert_eventually_polynomial p).choose_spec.2
    apply linearPolynomial_slope_nat (Y.localHilbertPolynomial p) hlocal.le
      (by rw [← hm]; exact (Y.multiplicity_pos p hp).le) N
    intro t ht
    obtain ⟨a, _, ha⟩ := hN t ht
    exact ⟨a, ha⟩
  · exact ⟨0, by simpa using Y.multiplicity_eq_zero_off p hp⟩
end
end DistinctDistances.Bridges
end

-- DistinctDistances.Bridges.CurvePoints
noncomputable section
namespace DistinctDistances.Bridges
noncomputable section
 theorem restrictionRank_points_eq_hilbert {n : ℕ} (Y : AffineVariety n) (D : ℕ) :
    restrictionRank Y.points D = Y.hilbert D := by
  let H := MvPolynomial.restrictTotalDegree (Fin n) ℂ D
  let q : H →ₗ[ℂ] (Poly n ⧸ Y.ideal) :=
    (Ideal.Quotient.mkₐ ℂ Y.ideal).toLinearMap.comp H.subtype
  have hrange : LinearMap.range q = Y.restrictionSpace D := by
    ext y
    change (∃ f : H, q f = y) ↔ ∃ f,
      f ∈ OAI.QuarticPowerFree.totalSpace D ∧
        (Ideal.Quotient.mkₐ ℂ Y.ideal).toLinearMap f = y
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨f.val, OAI.QuarticPowerFree.mem_totalSpace.mpr
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property), hf⟩
    · rintro ⟨f,hf,he⟩
      exact ⟨⟨f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (OAI.QuarticPowerFree.mem_totalSpace.mp hf)⟩, he⟩
  have hker : LinearMap.ker (restrictionMap Y.points D) = LinearMap.ker q := by
    ext f
    change (restrictionMap Y.points D f = 0) ↔ Ideal.Quotient.mk Y.ideal f.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Y.vanishingIdeal_points]
    constructor
    · intro h x hx
      exact congrFun h ⟨x,hx⟩
    · intro h
      funext x
      exact h x.val x.property
  have he := (restrictionMap Y.points D).finrank_range_add_finrank_ker
  have hq := q.finrank_range_add_finrank_ker
  rw [← hker] at hq
  change Module.finrank ℂ (LinearMap.range (restrictionMap Y.points D)) =
    Module.finrank ℂ (Y.restrictionSpace D)
  rw [← hrange]
  exact Nat.add_right_cancel (he.trans hq.symm)
 theorem hilbert_le_ncard_of_finite {n : ℕ} (Y : AffineVariety n)
    (hfin : Y.points.Finite) (D : ℕ) : Y.hilbert D ≤ Y.points.ncard := by
  letI := hfin.fintype
  rw [← restrictionRank_points_eq_hilbert]
  change Module.finrank ℂ (LinearMap.range (restrictionMap Y.points D)) ≤ _
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Set.fintypeCard_eq_ncard] using
    (Submodule.finrank_le (LinearMap.range (restrictionMap Y.points D)))
 theorem curve_points_infinite {n : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) (hdim : Y.dimension = 1) : Y.points.Infinite := by
  intro hfin
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp Y.hilbert_eventually
  obtain ⟨t,ht⟩ := exists_nat_gt ((Y.points.ncard : ℚ) - Y.hilbertPolynomial.coeff 0)
  let D := N+t
  have hb : (Y.hilbert D : ℚ) ≤ Y.points.ncard := by
    exact_mod_cast hilbert_le_ncard_of_finite Y hfin D
  have he : Y.hilbertPolynomial = Polynomial.C (Y.hilbertPolynomial.coeff 1) *
      Polynomial.X + Polynomial.C (Y.hilbertPolynomial.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hdim.le
  have hdeg : 1 ≤ Y.hilbertPolynomial.coeff 1 := by
    have h := Y.one_le_degree hY.ne_top
    change 1 ≤ ((Y.dimension).factorial : ℚ) *
      Y.hilbertPolynomial.coeff Y.dimension at h
    simpa [hdim] using h
  rw [hN D (by omega), he] at hb
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hb
  have htD : (t : ℚ) ≤ (D : ℚ) := by dsimp [D]; exact_mod_cast Nat.le_add_left t N
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  nlinarith
end
end DistinctDistances.Bridges
end

-- DistinctDistances.Bridges.DegreeOneCurve
noncomputable section
namespace DistinctDistances.Bridges
open scoped BigOperators Classical
noncomputable section
 theorem curve_hilbert_one_le_two {n : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) (hdim : Y.dimension = 1) (hdeg : Y.degree = 1) :
    Y.hilbert 1 ≤ 2 := by
  have hpure : AffineFamily.IsPure {Y} 1 := by
    intro V hV
    simpa only [Finset.mem_singleton.mp hV] using And.intro hY hdim
  have hlocus : AffineFamily.locus {Y} = Y := by
    apply AffineVariety.ext
    simp [AffineFamily.locus, AffineVariety.ofIdeal, Y.isRadical.radical]
  have h := TrackA.poly_hilbert_upper {Y} 1 hpure 1
  have hb : (Y.hilbert 1 : ℚ) ≤ 2 := by
    simpa [AffineFamily.hilbert, hlocus, AffineFamily.degree, hdeg] using h
  exact_mod_cast hb
 theorem degree_one_curve_line {n : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) (hdim : Y.dimension = 1) (hdeg : Y.degree = 1) :
    ∃ a v : Point n, v ≠ 0 ∧ Y.points = {z | ∃ t : ℂ, z = a + t • v} := by
  obtain ⟨a,ha⟩ := (curve_points_infinite Y hY hdim).nonempty
  obtain ⟨b,hb,hba⟩ := (curve_points_infinite Y hY hdim).exists_notMem_finset {a}
  have hne : b ≠ a := by simpa using hba
  let v := b-a
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨j,hj⟩ : ∃ j : Fin n, v j ≠ 0 := by
    by_contra h
    apply hv
    funext i
    exact not_not.mp (fun hi => h ⟨i,hi⟩)
  let H := MvPolynomial.restrictTotalDegree (Fin n) ℂ 1
  let R := restrictionMap Y.points 1
  let E : H →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi fun i =>
    (MvPolynomial.aeval (if i = 0 then a else b)).toLinearMap.comp H.subtype
  have hsurj : Function.Surjective E := by
    intro y
    let c := (y 1 - y 0) / v j
    let f : Poly n := MvPolynomial.C (y 0) +
      MvPolynomial.C c * (MvPolynomial.X j - MvPolynomial.C (a j))
    have hf : f.totalDegree ≤ 1 := by
      dsimp only [f]
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le (by simp)
      apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    refine ⟨⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩, ?_⟩
    funext i
    fin_cases i
    · simp [E,f]
    · have hj' : b j - a j ≠ 0 := hj
      simp [E,f,c,v, div_mul_cancel₀ _ hj']
  have hkerle : LinearMap.ker R ≤ LinearMap.ker E := by
    intro f hf
    change R f = 0 at hf
    change E f = 0
    funext i
    fin_cases i
    · exact congrFun hf ⟨a,ha⟩
    · exact congrFun hf ⟨b,hb⟩
  have hErank : Module.finrank ℂ (LinearMap.range E) = 2 := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    simp
  have hRrank : Module.finrank ℂ (LinearMap.range R) ≤ 2 := by
    change restrictionRank Y.points 1 ≤ 2
    rw [restrictionRank_points_eq_hilbert]
    exact curve_hilbert_one_le_two Y hY hdim hdeg
  have hker : LinearMap.ker R = LinearMap.ker E := by
    apply Submodule.eq_of_le_of_finrank_le hkerle
    have he := E.finrank_range_add_finrank_ker
    have hr := R.finrank_range_add_finrank_ker
    change Module.finrank ℂ (LinearMap.range E) + Module.finrank ℂ (LinearMap.ker E) =
      Module.finrank ℂ H at he
    change Module.finrank ℂ (LinearMap.range R) + Module.finrank ℂ (LinearMap.ker R) =
      Module.finrank ℂ H at hr
    rw [hErank] at he
    exact Nat.le_of_add_le_add_left (he.trans_le
      (hr.symm.trans_le (Nat.add_le_add_right hRrank _)))
  have hsubset : Y.points ⊆ (complexLine a v).points := by
    intro z hz
    rw [complexLine_points a v j hj]
    refine ⟨(z j-a j)/v j, ?_⟩
    funext i
    let f : Poly n := MvPolynomial.X i - MvPolynomial.C (a i) -
      MvPolynomial.C (v i / v j) * (MvPolynomial.X j - MvPolynomial.C (a j))
    have hf : f.totalDegree ≤ 1 := by
      dsimp only [f]
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    let F : H := ⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩
    have hF : F ∈ LinearMap.ker E := by
      change E F = 0
      funext k
      fin_cases k
      · simp [E,F,f]
      · have hj' : b j-a j ≠ 0 := hj
        simp [E,F,f,v, div_mul_cancel₀ _ hj']
    rw [← hker] at hF
    have he := congrFun (show R F = 0 from hF) ⟨z,hz⟩
    change MvPolynomial.aeval z f = 0 at he
    have hi : z i-a i-(v i/v j)*(z j-a j) = 0 := by simpa [f] using he
    change z i = a i + ((z j-a j)/v j)*v i
    field_simp at hi ⊢
    linear_combination hi
  have heq : complexLine a v = Y := curve_eq_of_infinite_subvariety
    (complexLine a v) Y (complexLine_irreducible a v) (complexLine_dimension a v j hj)
    hY ((Y.subvariety_iff_points_subset (complexLine a v)).mpr hsubset)
    (curve_points_infinite Y hY hdim)
  exact ⟨a,v,hv,heq ▸ complexLine_points a v j hj⟩
end
end DistinctDistances.Bridges
end

-- DistinctDistances.TrackD.GeoRadial
noncomputable section
namespace DistinctDistances.TrackD.GeoRadial
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem projective_ideal_le (V W : ProjectiveVariety d)
    (hVW : V.points ⊆ W.points) : W.ideal ≤ V.ideal := by
  intro f hf
  rw [← V.vanishingIdeal_points]
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  rintro v ⟨hv, hp⟩
  exact (hVW hp) v hv rfl f hf
theorem contained_member (V : ProjectiveVariety d) (hV : V.IsIrreducible)
    (C : ProjectiveFamily.Family d) (hVC : V.points ⊆ familyPoints C) :
    ∃ W ∈ C, V.points ⊆ W.points := by
  have hI : C.inf (fun W => W.ideal) ≤ V.ideal := by
    intro f hf
    rw [← V.vanishingIdeal_points]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro v ⟨hv, hp⟩
    obtain ⟨W, hWC, hpW⟩ : ∃ W ∈ C, Projectivization.mk ℂ v hv ∈ W.points := by
      simpa only [familyPoints, Set.mem_iUnion, exists_prop] using hVC hp
    have hle : C.inf (fun W => W.ideal) ≤ W.ideal := Finset.inf_le hWC
    exact hpW v hv rfl f (hle hf)
  obtain ⟨W, hW, hWV⟩ := hV.inf_le'.mp hI
  refine ⟨W, hW, ?_⟩
  intro z hz v hv he f hf
  exact hz v hv he f (hWV hf)
theorem curve_eq_of_subset (V W : AffineVariety d) (hW : W.IsIrreducible)
    (hVdim : V.dimension = 1) (hWdim : W.dimension = 1)
    (hVW : V.points ⊆ W.points) : V = W := by
  letI : W.ideal.IsPrime := hW
  have hI := (AffineVariety.subvariety_iff_points_subset V W).mpr hVW
  have he := OAI.QuarticPowerFree.prime_same_dimension_eq W.ideal V.ideal hI hWdim hVdim
  exact AffineVariety.ext he.symm
theorem projective_curve_eq_of_subset (V W : ProjectiveVariety d)
    (hW : W.IsIrreducible) (hVne : V.points.Nonempty)
    (hVdim : V.dimension = 1) (hWdim : W.dimension = 1)
    (hVW : V.points ⊆ W.points) : V = W := by
  letI : W.ideal.IsPrime := hW
  have hI := projective_ideal_le V W hVW
  have hdW : OAI.QuarticPowerFree.affineDimension W.ideal = 1 + 1 := by
    change W.affineCone.dimension = 1 + 1
    simpa only [hWdim] using W.dimension_cone (hVne.mono hVW)
  have hdV : OAI.QuarticPowerFree.affineDimension V.ideal = 1 + 1 := by
    change V.affineCone.dimension = 1 + 1
    simpa only [hVdim] using V.dimension_cone hVne
  exact ProjectiveVariety.ext
    (OAI.QuarticPowerFree.prime_same_dimension_eq W.ideal V.ideal hI hdW hdV).symm
theorem exists_coord (v : Point d) (hv : v ≠ 0) : ∃ j : Fin d, v j ≠ 0 := by
  by_contra h
  push Not at h
  apply hv
  funext j
  exact h j
theorem zero_mem_cone (V : ProjectiveVariety d) (hVne : V.points.Nonempty) :
    (0 : Point d) ∈ V.affineCone.points := by
  obtain ⟨z, hz⟩ := hVne
  intro f hf
  have hc := MvPolynomial.homogeneousComponent_mem_of_mem V.isHomogeneous hf 0
  have he := hz z.rep z.rep_nonzero z.mk_rep _ hc
  simpa [MvPolynomial.homogeneousComponent_zero, MvPolynomial.aeval_zero,
    MvPolynomial.constantCoeff_eq] using he
theorem cone_contains_line (V : ProjectiveVariety d) (z : ProjectivePoint d)
    (hz : z ∈ V.points) :
    (Bridges.complexLine 0 z.rep).points ⊆ V.affineCone.points := by
  obtain ⟨j, hj⟩ := exists_coord z.rep z.rep_nonzero
  intro x hx
  rw [Bridges.complexLine_points 0 z.rep j hj] at hx
  obtain ⟨t, rfl⟩ := hx
  simp only [zero_add]
  by_cases ht : t = 0
  · simpa [ht] using zero_mem_cone V ⟨z, hz⟩
  · have htv : t • z.rep ≠ 0 := smul_ne_zero ht z.rep_nonzero
    apply (ProjectiveVariety.mem_points_mk_iff V (t • z.rep) htv).mp
    have he : Projectivization.mk ℂ (t • z.rep) htv = z := by
      calc
        _ = Projectivization.mk ℂ z.rep z.rep_nonzero :=
          (Projectivization.mk_eq_mk_iff' ℂ _ _ htv z.rep_nonzero).mpr ⟨t, rfl⟩
        _ = z := z.mk_rep
    rwa [he]
theorem radial_mem (p : Point d) (Y : AffineVariety d) (x : Point d)
    (hx : x ∈ Y.points) (hne : x ≠ p) :
    radialProjection p x hne ∈ (radialImage p Y).points :=
  ProjectiveVariety.subset_closure _ ⟨x, hx, hne, rfl⟩
theorem radial_nonempty (p : Point d) (Y : AffineVariety d) (hY : IsCurve Y) :
    (radialImage p Y).points.Nonempty := by
  obtain ⟨x, hx, hxp⟩ := (Bridges.curve_points_infinite Y hY.1 hY.2).exists_notMem_finset {p}
  have hne : x ≠ p := by simpa using hxp
  exact ⟨radialProjection p x hne, radial_mem p Y x hx hne⟩
theorem radial_subset_flat (p : Point d) (Y : AffineVariety d)
    (W : Submodule ℂ (Point d))
    (hW : ∀ z ∈ (radialImage p Y).points, z.submodule ≤ W) :
    Y.points ⊆ (AffineSubspace.mk' p W : Set (Point d)) := by
  intro x hx
  apply AffineSubspace.mem_mk'.mpr
  rw [vsub_eq_sub]
  by_cases hne : x = p
  · subst x
    simp
  · have hp := hW (radialProjection p x hne) (radial_mem p Y x hx hne)
    rw [radialProjection, Projectivization.submodule_mk] at hp
    exact hp (Submodule.mem_span_singleton_self _)
theorem curve_point_off (p : Point d) (Y : AffineVariety d) (hY : IsCurve Y) :
    ∃ x ∈ Y.points, x ≠ p := by
  obtain ⟨x, hx, hxp⟩ := (Bridges.curve_points_infinite Y hY.1 hY.2).exists_notMem_finset {p}
  exact ⟨x, hx, by simpa using hxp⟩
theorem radial_dimension_ne_zero (p : Point d) (Y : AffineVariety d)
    (hY : IsCurve Y) (hnl : ¬ IsLine Y) : (radialImage p Y).dimension ≠ 0 := by
  intro hd0
  let R := radialImage p Y
  change R.dimension = 0 at hd0
  have hR : R.IsIrreducible := radialImage_irreducible p Y hY.1 (curve_point_off p Y hY)
  have hRne := radial_nonempty p Y hY
  obtain ⟨z, hz⟩ := hRne
  obtain ⟨j, hj⟩ := exists_coord z.rep z.rep_nonzero
  have hdimR : R.affineCone.dimension = 1 := by
    simpa only [hd0, zero_add] using R.dimension_cone ⟨z, hz⟩
  have hline0 : (Bridges.complexLine 0 z.rep).dimension = 1 :=
    Bridges.complexLine_dimension 0 z.rep j hj
  have hLC : Bridges.complexLine 0 z.rep = R.affineCone :=
    curve_eq_of_subset _ _ hR hline0 hdimR (cone_contains_line R z hz)
  have hsub : Y.points ⊆ (Bridges.complexLine p z.rep).points := by
    intro x hx
    rw [Bridges.complexLine_points p z.rep j hj]
    by_cases hxp : x = p
    · exact ⟨0, by simp [hxp]⟩
    · have hxR : x-p ∈ R.affineCone.points :=
        (ProjectiveVariety.mem_points_mk_iff R (x-p) (sub_ne_zero.mpr hxp)).mp
          (radial_mem p Y x hx hxp)
      rw [← hLC, Bridges.complexLine_points 0 z.rep j hj] at hxR
      obtain ⟨t, ht⟩ := hxR
      simp only [zero_add] at ht
      refine ⟨t, ?_⟩
      calc
        x = (x-p)+p := by abel
        _ = p + t • z.rep := by rw [ht]; abel
  have he := curve_eq_of_subset Y (Bridges.complexLine p z.rep)
    (Bridges.complexLine_irreducible _ _) hY.2
    (Bridges.complexLine_dimension p z.rep j hj) hsub
  apply hnl
  refine ⟨p, z.rep, z.rep_nonzero, ?_⟩
  rw [he, Bridges.complexLine_points p z.rep j hj]
theorem projective_dimension_mono (V W : ProjectiveVariety d)
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) (hVne : V.points.Nonempty)
    (hVW : V.points ⊆ W.points) : V.dimension ≤ W.dimension := by
  letI : V.ideal.IsPrime := hV
  letI : W.ideal.IsPrime := hW
  have h := OAI.QuarticPowerFree.affineDimension_antitone W.ideal V.ideal
    (projective_ideal_le V W hVW)
  change V.affineCone.dimension ≤ W.affineCone.dimension at h
  rw [V.dimension_cone hVne, W.dimension_cone (hVne.mono hVW)] at h
  omega
theorem radial_member (p : Pt d) (Y : AffineVariety d) (hY : IsCurve Y)
    (hnl : ¬ IsLine Y) (C : ProjectiveFamily.Family d) (hC : IsDirectionalFamily C)
    (hproj : ProjectsInto C p Y) :
    radialImage (toC p) Y ∈ C ∧ (radialImage (toC p) Y).dimension = 1 := by
  let R := radialImage (toC p) Y
  change R ∈ C ∧ R.dimension = 1
  have hR : R.IsIrreducible :=
    radialImage_irreducible _ _ hY.1 (curve_point_off _ Y hY)
  have hRne := radial_nonempty (toC p) Y hY
  obtain ⟨W, hWC, hRW⟩ := contained_member R hR C hproj
  have hW := hC W hWC
  have hle := projective_dimension_mono R W hR hW.1 hRne hRW
  have hne := radial_dimension_ne_zero (toC p) Y hY hnl
  change R.dimension ≠ 0 at hne
  have hdimR : R.dimension = 1 := by rw [hW.2.1] at hle; omega
  have he := projective_curve_eq_of_subset R W hW.1 hRne hdimR hW.2.1 hRW
  exact ⟨by rwa [he], hdimR⟩
end
end DistinctDistances.TrackD.GeoRadial
end

-- DistinctDistances.TrackD.GeoSpan
noncomputable section
namespace DistinctDistances.TrackD.GeoRadial
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem nonlinear_span_ge_two (Y : AffineVariety d) (hY : IsCurve Y) (hnl : ¬ IsLine Y) :
    2 ≤ Module.finrank ℂ (complexSpan Y).direction := by
  let S : AffineSubspace ℂ (Point d) := complexSpan Y
  change 2 ≤ Module.finrank ℂ S.direction
  obtain ⟨a, ha⟩ := (Bridges.curve_points_infinite Y hY.1 hY.2).nonempty
  have haS : a ∈ S := subset_affineSpan ℂ _ ha
  have hYS : Y.points ⊆ (AffineSubspace.mk' a S.direction : Set (Point d)) := by
    rw [AffineSubspace.mk'_eq haS]
    exact subset_affineSpan ℂ _
  have hle : 1 ≤ Module.finrank ℂ S.direction :=
    GeoCommon.dim_le_of_mem_flat Y 1 hY.1 hY.2 a S.direction hYS _ rfl
  by_contra htwo
  have hr : Module.finrank ℂ S.direction = 1 := by omega
  have hpts := GeoCommon.span_eq_of_dim_eq Y 1 hY.1 hY.2 ⟨a, ha⟩
    a S.direction hYS _ rfl hr.symm
  obtain ⟨v, hv⟩ : ∃ v : S.direction, v ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hr]; norm_num)
  have hv0 : (v : Point d) ≠ 0 := fun h => hv (Subtype.ext h)
  have hspan : (ℂ ∙ (v : Point d)) ≤ S.direction :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property)
  have hspan_eq : (ℂ ∙ (v : Point d)) = S.direction :=
    Submodule.eq_of_le_of_finrank_eq hspan (by rw [finrank_span_singleton hv0, hr])
  rw [← hspan_eq] at hpts
  apply hnl
  refine ⟨a, (v : Point d), hv0, ?_⟩
  rw [hpts]
  ext x
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    calc
      x = (x-a)+a := by abel
      _ = a + t • (v : Point d) := by rw [← ht]; abel
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩
theorem projects_span (p : Pt d) (Y : AffineVariety d) (hY : IsCurve Y)
    (hnl : ¬ IsLine Y) (C : ProjectiveFamily.Family d) (hC : IsDirectionalFamily C)
    (hproj : ProjectsInto C p Y) :
    Module.finrank ℂ (complexSpan Y).direction ≤ 3 ∧
      (Module.finrank ℂ (complexSpan Y).direction = 3 → toC p ∈ complexSpan Y) := by
  obtain ⟨hmem, _⟩ := radial_member p Y hY hnl C hC hproj
  obtain ⟨W, hW, hrep⟩ := (hC _ hmem).2.2
  let S : AffineSubspace ℂ (Point d) := complexSpan Y
  let G : AffineSubspace ℂ (Point d) := AffineSubspace.mk' (toC p) W
  change Module.finrank ℂ S.direction ≤ 3 ∧
    (Module.finrank ℂ S.direction = 3 → toC p ∈ S)
  have hYG : Y.points ⊆ G := radial_subset_flat (toC p) Y W hrep
  have hSG : S ≤ G := affineSpan_le.mpr hYG
  have hdir : S.direction ≤ G.direction := AffineSubspace.direction_le hSG
  have hfin : Module.finrank ℂ S.direction ≤ Module.finrank ℂ G.direction :=
    Submodule.finrank_mono hdir
  have hG3 : Module.finrank ℂ G.direction ≤ 3 := by
    dsimp only [G]
    rw [AffineSubspace.direction_mk']
    exact hW
  refine ⟨hfin.trans hG3, ?_⟩
  intro hS3
  change Module.finrank ℂ S.direction = 3 at hS3
  have hdim : Module.finrank ℂ S.direction = Module.finrank ℂ G.direction := by omega
  have hdirs := Submodule.eq_of_le_of_finrank_eq hdir hdim
  have hSne : (S : Set (Point d)).Nonempty :=
    (Bridges.curve_points_infinite Y hY.1 hY.2).nonempty.mono (subset_affineSpan ℂ _)
  have hEq : S = G :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirs hSne hSG
  have hpG : toC p ∈ G := AffineSubspace.self_mem_mk' _ _
  rwa [← hEq] at hpG
theorem proper_span (d : ℕ) (hd : 4 ≤ d) (Y : AffineVariety d)
    (hspan : Module.finrank ℂ (complexSpan Y).direction ≤ 3) : complexSpan Y ≠ ⊤ := by
  intro htop
  rw [htop, AffineSubspace.direction_top, finrank_top, GeoCommon.finrank_point] at hspan
  omega
theorem exterior_planar (p : Pt d) (Y : AffineVariety d) (hY : IsCurve Y)
    (hnl : ¬ IsLine Y) (C : ProjectiveFamily.Family d) (hC : IsDirectionalFamily C)
    (hproj : ProjectsInto C p Y) (hp : toC p ∉ complexSpan Y) :
    Module.finrank ℂ (complexSpan Y).direction = 2 := by
  have hge := nonlinear_span_ge_two Y hY hnl
  obtain ⟨hle, hcenter⟩ := projects_span p Y hY hnl C hC hproj
  have hne : Module.finrank ℂ (complexSpan Y).direction ≠ 3 := fun h => hp (hcenter h)
  omega
end
end DistinctDistances.TrackD.GeoRadial
end

-- DistinctDistances.TrackD.TripleTransversality
noncomputable section
namespace DistinctDistances.TrackD
open scoped Classical
noncomputable section
variable {d : ℕ}
theorem curve_generic_nontangency (X Y : AffineVariety d)
    (hX : IsCurve X) (hY : IsCurve Y)
    (hproperX : ∀ L : AffineSubspace ℂ (Point d), Module.finrank ℂ L.direction = 1 →
      ¬ X.points ⊆ L)
    (hproperY : ∀ L : AffineSubspace ℂ (Point d), Module.finrank ℂ L.direction = 1 →
      ¬ Y.points ⊆ L) :
    ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y) := by
  obtain ⟨x, hx, hdimX⟩ := (general_tangent_finrank X hX.1).exists
  obtain ⟨y, hy, hdimY⟩ := (general_tangent_finrank Y hY.1).exists
  have hsource : ForGeneralPair X Y (fun x y => y - x ∉ X.tangentSpace x) := by
    rcases GeoTangent.perW_source X x hx Y with h | h
    · exact h
    · exfalso
      apply hproperY (AffineSubspace.mk' x (X.tangentSpace x)) ?_ h
      rw [AffineSubspace.direction_mk', hdimX, hX.2]
  have htarget : ForGeneralPair X Y (fun x y => y - x ∉ Y.tangentSpace y) := by
    rcases GeoTangent.perW Y y hy X with h | h
    · exact h
    · exfalso
      apply hproperX (AffineSubspace.mk' y (Y.tangentSpace y)) ?_ h
      rw [AffineSubspace.direction_mk', hdimY, hY.2]
  exact hsource.and hX.1 hY.1 htarget
end
end DistinctDistances.TrackD
end

-- DistinctDistances.Bridges.AmbientHilbert
noncomputable section
namespace DistinctDistances.Bridges
open scoped Classical
noncomputable section
 theorem affine_dimension_le {n : ℕ} (Y : AffineVariety n) : Y.dimension ≤ n :=
  (OAI.QuarticPowerFree.coordinate_hilbert_eventually_polynomial Y.ideal).choose_spec.1
 theorem hilbert_le_totalSpace {n : ℕ} (Y : AffineVariety n) (D : ℕ) :
    Y.hilbert D ≤ (D+n).choose n := by
  let H := OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℂ) D
  letI := OAI.QuarticPowerFree.totalSpace_finite (n := n) (K := ℂ) D
  change Module.finrank ℂ (H.map (Ideal.Quotient.mkₐ ℂ Y.ideal).toLinearMap) ≤ _
  exact (Submodule.finrank_map_le _ _).trans_eq (OAI.QuarticPowerFree.totalSpace_finrank D)
 theorem affine_whole_dimension (n : ℕ) : (AffineVariety.whole : AffineVariety n).dimension = n := by
  have hp : (AffineVariety.whole : AffineVariety n).hilbertPolynomial =
      Polynomial.preHilbertPoly ℚ n 0 := by
    apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
    filter_upwards [(AffineVariety.whole : AffineVariety n).hilbert_eventually] with D hD
    rw [← hD, Polynomial.preHilbertPoly_eq_choose_add_sub ℚ n (Nat.zero_le (D+n))]
    simp only [Nat.sub_zero]
    congr 1
    let H := OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℂ) D
    letI := OAI.QuarticPowerFree.totalSpace_finite (n := n) (K := ℂ) D
    let q : H →ₗ[ℂ] (Poly n ⧸ (⊥ : Ideal (Poly n))) :=
      (Ideal.Quotient.mkₐ ℂ ⊥).toLinearMap.comp H.subtype
    have hker : LinearMap.ker q = ⊥ := by
      ext f
      change Ideal.Quotient.mk ⊥ f.val = 0 ↔ f = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      simp
    have hrange : LinearMap.range q = H.map (Ideal.Quotient.mkₐ ℂ ⊥).toLinearMap := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have h := q.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero, hrange] at h
    have hi : (AffineVariety.whole : AffineVariety n).ideal = ⊥ :=
      Ideal.radical_bot_of_isReduced
    change Module.finrank ℂ ((OAI.QuarticPowerFree.totalSpace D).map
      (Ideal.Quotient.mkₐ ℂ (AffineVariety.whole : AffineVariety n).ideal).toLinearMap) = _
    rw [hi]
    exact h.trans (OAI.QuarticPowerFree.totalSpace_finrank D)
  change (AffineVariety.whole : AffineVariety n).hilbertPolynomial.natDegree = n
  rw [hp, Polynomial.natDegree_preHilbertPoly]
 theorem curve_ideal_ne_bot {n : ℕ} (Y : AffineVariety n)
    (hdim : Y.dimension = 1) (hn : 2 ≤ n) : Y.ideal ≠ ⊥ := by
  intro hi
  have he : Y = AffineVariety.whole := by
    apply AffineVariety.ext
    simpa [AffineVariety.whole, AffineVariety.ofIdeal, Ideal.radical_bot_of_isReduced] using hi
  rw [he, affine_whole_dimension] at hdim
  omega
 theorem curve_line_of_ambient_le_one {n : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) (hdim : Y.dimension = 1) (hn : n ≤ 1) : TrackD.IsLine Y := by
  have hn1 : n = 1 := by have h := affine_dimension_le Y; omega
  have hle : Y.degree ≤ 1 := by
    have heval : ∀ᶠ D : ℕ in Filter.atTop,
        Y.hilbertPolynomial.eval (D : ℚ) ≤ (Polynomial.X+1 : Polynomial ℚ).eval (D : ℚ) := by
      filter_upwards [Y.hilbert_eventually] with D hD
      rw [← hD]
      have h := hilbert_le_totalSpace Y D
      simp only [hn1, Nat.choose_one_right] at h
      simpa using (show (Y.hilbert D : ℚ) ≤ (D+1 : ℕ) by exact_mod_cast h)
    have h := OAI.QuarticPowerFree.coeff_le_of_eventually_nat_eval_le
      Y.hilbertPolynomial (Polynomial.X+1) 1 hdim.le (by simp) heval
    change ((Y.dimension).factorial : ℚ) * Y.hilbertPolynomial.coeff Y.dimension ≤ 1
    simpa [hdim, Polynomial.coeff_one] using h
  exact degree_one_curve_line Y hY hdim (le_antisymm hle (Y.one_le_degree hY.ne_top))
end
end DistinctDistances.Bridges
end

-- DistinctDistances.TrackB.EquationPrefixes
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
def equationPrefixIdeal {n c : ℕ} (f : Fin c → Poly n) (p : ℕ) : Ideal (Poly n) :=
  Ideal.span (Set.range (fun i : Fin c => if i.val < p then f i else 0))
theorem equationPrefixIdeal_zero {n c : ℕ} (f : Fin c → Poly n) :
    equationPrefixIdeal f 0 = ⊥ := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro g ⟨i, rfl⟩
    simp
  · exact bot_le
theorem equationPrefixIdeal_full {n c : ℕ} (f : Fin c → Poly n) :
    equationPrefixIdeal f c = Ideal.span (Set.range f) := by
  unfold equationPrefixIdeal
  have hfun : (fun i : Fin c => if i.val < c then f i else 0) = f := by
    funext i
    simp [i.isLt]
  rw [hfun]
theorem equationPrefixIdeal_congr {n c : ℕ} (f g : Fin c → Poly n) (p : ℕ)
    (hfg : ∀ i : Fin c, i.val < p → f i = g i) :
    equationPrefixIdeal f p = equationPrefixIdeal g p := by
  unfold equationPrefixIdeal
  have hfun : (fun i : Fin c => if i.val < p then f i else 0) =
      (fun i : Fin c => if i.val < p then g i else 0) := by
    funext i
    split
    · exact hfg i ‹i.val < p›
    · rfl
  rw [hfun]
theorem affine_dimension_mono {n : ℕ} (V W : AffineVariety n) (hsub : W.Subvariety V) :
    W.dimension ≤ V.dimension := by
  apply OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds
  · filter_upwards [W.hilbert_eventually] with T hT
    rw [← hT]
    positivity
  · filter_upwards [W.hilbert_eventually, V.hilbert_eventually] with T hW hV
    rw [← hW, ← hV]
    exact_mod_cast OAI.QuarticPowerFree.quotient_hilbert_le V.ideal W.ideal hsub T
theorem equationPrefixIdeal_le_span {n c : ℕ} (f : Fin c → Poly n) (p : ℕ) :
    equationPrefixIdeal f p ≤ Ideal.span (Set.range f) := by
  apply Ideal.span_le.mpr
  rintro g ⟨i, rfl⟩
  change (if i.val < p then f i else 0) ∈ _
  split
  · exact Ideal.subset_span ⟨i, rfl⟩
  · exact Ideal.zero_mem _
theorem equationPrefixIdeal_succ {n c : ℕ} (f : Fin c → Poly n)
    (p : ℕ) (hp : p < c) :
    equationPrefixIdeal f (p + 1) = equationPrefixIdeal f p ⊔ Ideal.span {f ⟨p, hp⟩} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro g ⟨i, rfl⟩
    change (if i.val < p + 1 then f i else 0) ∈ _
    by_cases hi : i.val < p
    · rw [if_pos (show i.val < p + 1 by omega)]
      apply (show equationPrefixIdeal f p ≤ equationPrefixIdeal f p ⊔
        Ideal.span {f ⟨p, hp⟩} from le_sup_left)
      exact Ideal.subset_span ⟨i, by simp [hi]⟩
    · by_cases his : i.val < p + 1
      · have hieq : i = ⟨p, hp⟩ := by apply Fin.ext; change i.val = p; omega
        subst i
        simpa using (le_sup_right : Ideal.span {f ⟨p, hp⟩} ≤
          equationPrefixIdeal f p ⊔ Ideal.span {f ⟨p, hp⟩})
          (Ideal.subset_span (Set.mem_singleton _))
      · simp [his]
  · apply sup_le
    · apply Ideal.span_le.mpr
      rintro g ⟨i, rfl⟩
      by_cases hi : i.val < p
      · exact Ideal.subset_span ⟨i, by simp [hi, show i.val < p + 1 by omega]⟩
      · simp [hi]
    · apply Ideal.span_le.mpr
      rintro g rfl
      exact Ideal.subset_span ⟨⟨p, hp⟩, by simp⟩
theorem principal_component_dimension_bound {n : ℕ} (V W : AffineVariety n)
    (hV : V.IsIrreducible) (f : Poly n)
    (hW : W.IsComponentOf (V.ideal ⊔ Ideal.span {f})) :
    V.dimension ≤ W.dimension + 1 := by
  letI : V.ideal.IsPrime := hV
  letI : W.ideal.IsPrime := hW.isPrime
  exact OAI.QuarticPowerFree.cut_minimal_hilbert_codim_le_one V.ideal W.ideal f hW
    (OAI.QuarticPowerFree.coordinateHilbert V.ideal)
    (OAI.QuarticPowerFree.coordinateHilbert W.ideal)
    (OAI.QuarticPowerFree.coordinateHilbert_eventually V.ideal)
    (OAI.QuarticPowerFree.coordinateHilbert_eventually W.ideal)
theorem prefix_tail_dimension_bound {n c : ℕ} (f : Fin c → Poly n)
    (V : AffineVariety n) (hV : V.IsIrreducible)
    (hcomp : V.IsComponentOf (Ideal.span (Set.range f)))
    (p : ℕ) (hp : p ≤ c) (W : AffineVariety n) (hW : W.IsIrreducible)
    (hpre : equationPrefixIdeal f p ≤ W.ideal) (hWV : W.ideal ≤ V.ideal) :
    W.dimension ≤ V.dimension + (c - p) := by
  classical
  have hall : Ideal.span (Set.range f) ≤ V.ideal := hcomp.le
  generalize hrem : c - p = t
  induction t generalizing p W with
  | zero =>
      have hpfull : p = c := by omega
      have hfull : Ideal.span (Set.range f) ≤ W.ideal := by
        simpa [hpfull, equationPrefixIdeal_full] using hpre
      have hVW : V.ideal ≤ W.ideal := hcomp.2 ⟨hW, hfull⟩ hWV
      have heq : W = V := AffineVariety.ext (le_antisymm hWV hVW)
      simp [heq]
  | succ t ih =>
      have hpc : p < c := by omega
      let g := f ⟨p, hpc⟩
      have hgV : g ∈ V.ideal := hall (Ideal.subset_span ⟨⟨p, hpc⟩, rfl⟩)
      letI : V.ideal.IsPrime := hV
      obtain ⟨Q, hQ, hQV⟩ := Ideal.exists_minimalPrimes_le
        (sup_le hWV (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgV)))
      let U : AffineVariety n := ⟨Q, hQ.isPrime.isRadical⟩
      have hnew : equationPrefixIdeal f (p + 1) ≤ U.ideal := by
        rw [equationPrefixIdeal_succ f p hpc]
        exact (sup_le_sup hpre le_rfl).trans hQ.le
      have hcut : W.dimension ≤ U.dimension + 1 :=
        principal_component_dimension_bound W U hW g hQ
      have hnext := ih (p + 1) (by omega) U hQ.isPrime hnew hQV (by omega)
      omega
theorem prefix_component_dimension_lower {n c : ℕ} (f : Fin c → Poly n)
    (p : ℕ) (hp : p ≤ c) (W : AffineVariety n)
    (hW : W.IsComponentOf (equationPrefixIdeal f p)) :
    n ≤ W.dimension + p := by
  classical
  induction p generalizing W with
  | zero =>
      have hWI : W.ideal = ⊥ := by
        have hW' : W.ideal ∈ (⊥ : Ideal (Poly n)).minimalPrimes := by
          simpa [AffineVariety.IsComponentOf, equationPrefixIdeal_zero] using hW
        simpa [Ideal.minimalPrimes_eq_subsingleton_self] using hW'
      have heq : W = AffineVariety.whole := by
        apply AffineVariety.ext
        simpa [AffineVariety.whole, AffineVariety.ofIdeal, Ideal.radical_bot_of_isReduced] using hWI
      rw [heq, Bridges.affine_whole_dimension]
      omega
  | succ p ih =>
      have hpc : p < c := by omega
      let g := f ⟨p, hpc⟩
      letI : W.ideal.IsPrime := hW.isPrime
      have hprev : equationPrefixIdeal f p ≤ W.ideal := by
        rw [equationPrefixIdeal_succ f p hpc] at hW
        exact le_sup_left.trans hW.le
      obtain ⟨Q, hQ, hQW⟩ := Ideal.exists_minimalPrimes_le hprev
      let U : AffineVariety n := ⟨Q, hQ.isPrime.isRadical⟩
      have hnew : equationPrefixIdeal f (p + 1) ≤ Q ⊔ Ideal.span {g} := by
        rw [equationPrefixIdeal_succ f p hpc]
        exact sup_le_sup hQ.le le_rfl
      have hsup : Q ⊔ Ideal.span {g} ≤ W.ideal := by
        apply sup_le hQW
        apply Ideal.span_le.mpr
        rintro z rfl
        apply hW.le
        rw [equationPrefixIdeal_succ f p hpc]
        exact (show Ideal.span {g} ≤ equationPrefixIdeal f p ⊔ Ideal.span {g}
          from le_sup_right) (Ideal.subset_span (Set.mem_singleton _))
      have hWcut : W.IsComponentOf (Q ⊔ Ideal.span {g}) := by
        refine ⟨⟨hW.isPrime, hsup⟩, ?_⟩
        intro J hJ hJW
        exact hW.2 ⟨hJ.1, hnew.trans hJ.2⟩ hJW
      have hlower := ih (by omega) U hQ
      have hcut := principal_component_dimension_bound U W hQ.isPrime g hWcut
      omega
theorem regular_prefix_dimensions {n c : ℕ} (f : Fin c → Poly n)
    (V : AffineVariety n) (hV : V.IsIrreducible)
    (hcomp : V.IsComponentOf (Ideal.span (Set.range f))) (hd : V.dimension + c = n) :
    ∀ p ≤ c, ∀ W : AffineVariety n,
      W.IsComponentOf (equationPrefixIdeal f p) → V.Subvariety W → W.dimension + p = n := by
  intro p hp W hW hWV
  have hlower := prefix_component_dimension_lower f p hp W hW
  have htail := prefix_tail_dimension_bound f V hV hcomp p hp W hW.isPrime hW.le hWV
  omega
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.RefinementCore
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
theorem nonzero_equation_positive {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (q : Poly n) (hq : q ≠ 0) (hqV : q ∈ V.ideal) : 0 < q.totalDegree := by
  by_contra hpos
  have hdeg : q.totalDegree = 0 := by omega
  have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have ha : q.coeff 0 ≠ 0 := by
    intro hz
    apply hq
    rw [heq, hz, MvPolynomial.C_0]
  have hunit : IsUnit (MvPolynomial.C (q.coeff 0) : Poly n) :=
    (isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C
  exact hV.ne_top (V.ideal.eq_top_of_isUnit_mem (heq ▸ hqV) hunit)
theorem equationPrefixIdeal_le_variety {n c : ℕ} (g : Fin c → Poly n)
    (V : AffineVariety n) (hvanish : ∀ i, g i ∈ V.ideal) (p : ℕ) :
    equationPrefixIdeal g p ≤ V.ideal := by
  apply (equationPrefixIdeal_le_span g p).trans
  apply Ideal.span_le.mpr
  rintro q ⟨i, rfl⟩
  exact hvanish i
theorem regular_prefix_extension {n c : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (hc : c ≤ n) (g : Fin c → Poly n) (p : ℕ) (hp : p < c)
    (hreg : ∀ r ≤ p, ∀ W : AffineVariety n,
      W.IsComponentOf (equationPrefixIdeal g r) → V.Subvariety W → W.dimension + r = n)
    (q : Poly n)
    (havoid : ∀ Q : Ideal (Poly n), Q ∈ (equationPrefixIdeal g p).minimalPrimes →
      Q ≤ V.ideal → q ∉ Q) :
    ∀ r ≤ p + 1, ∀ W : AffineVariety n,
      W.IsComponentOf (equationPrefixIdeal (Function.update g ⟨p, hp⟩ q) r) →
      V.Subvariety W → W.dimension + r = n := by
  classical
  let g' := Function.update g ⟨p, hp⟩ q
  have hsame : ∀ r ≤ p, equationPrefixIdeal g' r = equationPrefixIdeal g r := by
    intro r hr
    apply equationPrefixIdeal_congr
    intro i hi
    have hne : i ≠ ⟨p, hp⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp [g', Function.update_of_ne hne]
  intro r hr W hW hVW
  by_cases hrp : r ≤ p
  · apply hreg r hrp W
    · simpa only [← hsame r hrp] using hW
    · exact hVW
  · have hre : r = p + 1 := by omega
    subst r
    have hnew : equationPrefixIdeal g' (p + 1) = equationPrefixIdeal g p ⊔ Ideal.span {q} := by
      rw [equationPrefixIdeal_succ g' p hp, hsame p le_rfl]
      simp [g']
    have hW' : W.IsComponentOf (equationPrefixIdeal g p ⊔ Ideal.span {q}) := by
      change W.IsComponentOf (equationPrefixIdeal g' (p + 1)) at hW
      rw [hnew] at hW
      exact hW
    letI : W.ideal.IsPrime := hW.isPrime
    obtain ⟨Q, hQ, hQW⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hW'.le)
    let U : AffineVariety n := ⟨Q, hQ.isPrime.isRadical⟩
    have hVU : V.Subvariety U := hQW.trans hVW
    have hUdim : U.dimension + p = n := hreg p le_rfl U hQ hVU
    have hqnot : q ∉ Q := havoid Q hQ hVU
    have hsup : Q ⊔ Ideal.span {q} ≤ W.ideal :=
      sup_le hQW (le_sup_right.trans hW'.le)
    have hpre : equationPrefixIdeal g p ⊔ Ideal.span {q} ≤ Q ⊔ Ideal.span {q} :=
      sup_le_sup hQ.le le_rfl
    have hWcut : W.IsComponentOf (U.ideal ⊔ Ideal.span {q}) := by
      refine ⟨⟨hW.isPrime, hsup⟩, ?_⟩
      intro J hJ hJW
      exact hW'.2 ⟨hJ.1, hpre.trans hJ.2⟩ hJW
    letI : Q.IsPrime := hQ.isPrime
    have hdim : U.dimension = (n - p - 1) + 1 := by omega
    have hcut := OAI.QuarticPowerFree.proper_cut_component_dimension U.ideal W.ideal
      q hqnot hWcut hdim
    change W.dimension = n - p - 1 at hcut
    omega
theorem bounded_prefix_extension {n c : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (hdim : V.dimension + c = n) (f g : Fin c → Poly n) (d : Fin c → ℕ)
    (hd : Monotone d) (hdegree : ∀ j, (f j).totalDegree ≤ d j)
    (hfV : ∀ j, f j ∈ V.ideal) (hgV : ∀ j, g j ∈ V.ideal)
    (hcomp : V.IsComponentOf (Ideal.span (Set.range f)))
    (p : ℕ) (hp : p < c)
    (hreg : ∀ r ≤ p, ∀ W : AffineVariety n,
      W.IsComponentOf (equationPrefixIdeal g r) → V.Subvariety W → W.dimension + r = n) :
    ∃ q : Poly n, 0 < q.totalDegree ∧ q ∈ V.ideal ∧ q.totalDegree ≤ d ⟨p, hp⟩ ∧
      ∀ Q : Ideal (Poly n), Q ∈ (equationPrefixIdeal g p).minimalPrimes →
        Q ≤ V.ideal → q ∉ Q := by
  classical
  let T := (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly n)
    (equationPrefixIdeal g p)).toFinset
  let S := T.filter (fun Q => Q ≤ V.ideal)
  have hmem : ∀ Q : Ideal (Poly n), Q ∈ S ↔
      Q ∈ (equationPrefixIdeal g p).minimalPrimes ∧ Q ≤ V.ideal := by
    intro Q
    simp [S, T]
  have horig := regular_prefix_dimensions f V hV hcomp hdim
  have hproper : ∀ Q ∈ S, ∃ j : Fin c, j.val ≤ p ∧ f j ∉ Q := by
    intro Q hQS
    obtain ⟨hQ, hQV⟩ := (hmem Q).mp hQS
    let UQ : AffineVariety n := ⟨Q, hQ.isPrime.isRadical⟩
    have hQdim : UQ.dimension + p = n := hreg p le_rfl UQ hQ hQV
    by_contra hno
    push_neg at hno
    have hfle : equationPrefixIdeal f (p + 1) ≤ Q := by
      apply Ideal.span_le.mpr
      rintro z ⟨i, rfl⟩
      change (if i.val < p + 1 then f i else 0) ∈ _
      split
      · exact hno i (by omega)
      · exact Ideal.zero_mem _
    letI : Q.IsPrime := hQ.isPrime
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hfle
    let U : AffineVariety n := ⟨P, hP.isPrime.isRadical⟩
    have hUdim : U.dimension + (p + 1) = n :=
      horig (p + 1) (by omega) U hP (hPQ.trans hQV)
    have hmono : UQ.dimension ≤ U.dimension := affine_dimension_mono U UQ hPQ
    omega
  obtain ⟨a, ha⟩ := constantPrefixCombination_avoid f ⟨p, hp⟩ S hproper
  let q := constantPrefixCombination f ⟨p, hp⟩ a
  have hbounds := constantPrefixCombination_bounds V f d hd hdegree hfV ⟨p, hp⟩ a
  have hqavoid : ∀ Q, Q ∈ (equationPrefixIdeal g p).minimalPrimes → Q ≤ V.ideal → q ∉ Q := by
    intro Q hQ hQV
    exact ha Q ((hmem Q).mpr ⟨hQ, hQV⟩)
  letI : V.ideal.IsPrime := hV
  obtain ⟨Q, hQ, hQV⟩ := Ideal.exists_minimalPrimes_le (equationPrefixIdeal_le_variety g V hgV p)
  have hqne : q ≠ 0 := by
    intro hz
    exact hqavoid Q hQ hQV (hz ▸ Ideal.zero_mem Q)
  refine ⟨q, nonzero_equation_positive V hV q hqne hbounds.2, hbounds.2, hbounds.1, hqavoid⟩
theorem replacement_equations_exists {n c : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (hc : 0 < c) (hdim : V.dimension + c = n) (f : Fin c → Poly n) (d : Fin c → ℕ)
    (hd : Monotone d) (hdegree : ∀ j, (f j).totalDegree ≤ d j)
    (hfpos : ∀ j, 0 < (f j).totalDegree) (hfV : ∀ j, f j ∈ V.ideal)
    (hcomp : V.IsComponentOf (Ideal.span (Set.range f))) :
    ∃ g : Fin c → Poly n,
      (∀ j, 0 < (g j).totalDegree ∧ g j ∈ V.ideal ∧ (g j).totalDegree ≤ d j) ∧
      (∀ q : Poly n, q ≠ 0 → q ∈ V.ideal → (g ⟨0, hc⟩).totalDegree ≤ q.totalDegree) ∧
      ∀ p ≤ c, ∀ W : AffineVariety n,
        W.IsComponentOf (equationPrefixIdeal g p) → V.Subvariety W → W.dimension + p = n := by
  classical
  have hseed : f ⟨0, hc⟩ ≠ 0 := by
    intro hz
    have := hfpos ⟨0, hc⟩
    rw [hz, MvPolynomial.totalDegree_zero] at this
    omega
  obtain ⟨q, hqne, hqV, hqpos, hqmin⟩ := least_degree_equation V hV _ hseed (hfV ⟨0, hc⟩)
  have hqdegree : ∀ j : Fin c, q.totalDegree ≤ d j := by
    intro j
    exact (hqmin (f ⟨0, hc⟩) hseed (hfV ⟨0, hc⟩)).trans
      ((hdegree ⟨0, hc⟩).trans (hd (by change 0 ≤ j.val; exact Nat.zero_le _)))
  have hex : ∀ p, 0 < p → p ≤ c → ∃ g : Fin c → Poly n,
      g ⟨0, hc⟩ = q ∧
      (∀ j, 0 < (g j).totalDegree ∧ g j ∈ V.ideal ∧ (g j).totalDegree ≤ d j) ∧
      ∀ r ≤ p, ∀ W : AffineVariety n,
        W.IsComponentOf (equationPrefixIdeal g r) → V.Subvariety W → W.dimension + r = n := by
    intro p
    induction p with
    | zero => intro hp; omega
    | succ p ih =>
      intro hppos hpc
      by_cases hp0 : p = 0
      · subst p
        let g : Fin c → Poly n := fun _ => q
        refine ⟨g, rfl, (fun j => ⟨hqpos, hqV, hqdegree j⟩), ?_⟩
        intro r hr W hW hVW
        by_cases hr0 : r = 0
        · subst r
          have hlower := prefix_component_dimension_lower g 0 (by omega) W hW
          have hupper := Bridges.affine_dimension_le W
          omega
        · have hr1 : r = 1 := by omega
          subst r
          have hideal : equationPrefixIdeal g 1 = Ideal.span {q} := by
            rw [show 1 = 0 + 1 by rfl, equationPrefixIdeal_succ g 0 hc, equationPrefixIdeal_zero]
            simp [g]
          have hwhole : (AffineVariety.whole : AffineVariety n).ideal = ⊥ :=
            Ideal.radical_bot_of_isReduced
          have hcut : W.IsComponentOf ((AffineVariety.whole : AffineVariety n).ideal ⊔ Ideal.span {q}) := by
            simpa [hwhole, hideal] using hW
          have hqnot : q ∉ (AffineVariety.whole : AffineVariety n).ideal := by
            simpa [hwhole] using hqne
          haveI : (AffineVariety.whole : AffineVariety n).ideal.IsPrime := by
            rw [hwhole]
            infer_instance
          haveI : W.ideal.IsPrime := hW.isPrime
          have hdimwhole : (AffineVariety.whole : AffineVariety n).dimension = (n - 1) + 1 := by
            rw [Bridges.affine_whole_dimension]
            omega
          have hcutdim := OAI.QuarticPowerFree.proper_cut_component_dimension
            (AffineVariety.whole : AffineVariety n).ideal W.ideal q hqnot hcut hdimwhole
          change W.dimension = n - 1 at hcutdim
          omega
      · obtain ⟨g, hgfirst, hgbounds, hgreg⟩ := ih (by omega) (by omega)
        have hp : p < c := by omega
        obtain ⟨q', hq'pos, hq'V, hq'deg, hq'avoid⟩ := bounded_prefix_extension V hV hdim
          f g d hd hdegree hfV (fun j => (hgbounds j).2.1) hcomp p hp hgreg
        let g' := Function.update g ⟨p, hp⟩ q'
        refine ⟨g', ?_, ?_, regular_prefix_extension V hV (by omega) g p hp hgreg q' hq'avoid⟩
        · have hne : (⟨0, hc⟩ : Fin c) ≠ ⟨p, hp⟩ := by
            intro h
            have := congrArg Fin.val h
            simp at this
            omega
          simpa [g', Function.update_of_ne hne] using hgfirst
        · intro j
          by_cases hje : j = ⟨p, hp⟩
          · subst j
            simpa [g'] using And.intro hq'pos (And.intro hq'V hq'deg)
          · simpa [g', Function.update_of_ne hje] using hgbounds j
  obtain ⟨g, hgfirst, hgbounds, hgreg⟩ := hex c hc le_rfl
  refine ⟨g, hgbounds, ?_, hgreg⟩
  rw [hgfirst]
  exact hqmin
end
end DistinctDistances.TrackB
end
