import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.CubicField229
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.LatticeCountK
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.AnalyticContinuationL

namespace AlpogeCubic229

open scoped BigOperators Classical

noncomputable section

/-! ### Abstract Euler product over `ι →₀ ℕ` with uniform upper & lower bounds -/

private def finsupp_support_subset_insert_equiv {ι : Type*} {a : ι} {S : Finset ι} (ha : a ∉ S) :
    {e : ι →₀ ℕ // e.support ⊆ insert a S} ≃ ℕ × {e : ι →₀ ℕ // e.support ⊆ S} :=
  { toFun := fun e => (e.1 a, ⟨e.1.erase a, by
      intro i hi
      have hmem := Finsupp.mem_support_iff.mp hi
      have hne : i ≠ a := by intro h; subst h; simp at hmem
      have hi' : i ∈ e.1.support := by
        rw [Finsupp.mem_support_iff]
        rwa [Finsupp.erase_ne hne] at hmem
      exact (Finset.mem_insert.mp (e.2 hi')).resolve_left hne⟩)
    invFun := fun p => ⟨Finsupp.update p.2.1 a p.1, by
      intro i hi
      by_cases hia : i = a
      · subst hia; exact Finset.mem_insert_self _ _
      · rw [Finsupp.mem_support_iff, Finsupp.update_apply, if_neg hia] at hi
        exact Finset.mem_insert_of_mem (p.2.2 (Finsupp.mem_support_iff.mpr hi))⟩
    left_inv := fun e => by
      apply Subtype.ext; ext i
      by_cases hia : i = a
      · subst hia; simp
      · simp [Finsupp.update_apply, hia, Finsupp.erase_ne]
    right_inv := fun p => by
      refine Prod.ext (by simp) ?_
      apply Subtype.ext; ext i
      by_cases hia : i = a
      · subst hia
        have hp0 : p.2.1 i = 0 := by
          by_contra h
          exact ha (p.2.2 (Finsupp.mem_support_iff.mpr h))
        simp [hp0]
      · simp [Finsupp.erase_ne hia] }

private theorem finsupp_prod_insert_split {ι α : Type*} [CommMonoid α] (f : ι → ℕ → α)
    (hf0 : ∀ i, f i 0 = 1) (e : ι →₀ ℕ) (a : ι) :
    e.prod f = f a (e a) * (e.erase a).prod f := by
  by_cases ha : e a = 0
  · rw [ha, hf0, one_mul]
    have her : e.erase a = e := by
      ext i; by_cases h : i = a
      · subst h; simp [ha]
      · simp [Finsupp.erase_ne h]
    rw [her]
  · have hmem : a ∈ e.support := Finsupp.mem_support_iff.mpr ha
    have hsupp : (e.erase a).support = e.support.erase a := Finsupp.support_erase
    unfold Finsupp.prod
    rw [hsupp, ← Finset.mul_prod_erase e.support (fun i => f i (e i)) hmem]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ a := (Finset.mem_erase.mp hi).1
    rw [Finsupp.erase_ne hne]

private theorem finset_prod_le_prod {ι : Type*} (S : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfS : 0 ≤ ∏ i ∈ S, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self _ _))
    exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfS hga

set_option maxHeartbeats 800000 in
private theorem finset_euler_prod_eq_tsum {ι : Type*} (w : ι → ℂ)
    (hnorm : ∀ i, ‖w i‖ < 1) (S : Finset ι) :
    Summable (fun e : {e : ι →₀ ℕ // e.support ⊆ S} => ‖e.1.prod (fun i k => (w i) ^ k)‖) ∧
    (∑' e : {e : ι →₀ ℕ // e.support ⊆ S}, ‖e.1.prod (fun i k => (w i) ^ k)‖) = ∏ i ∈ S, (1 - ‖w i‖)⁻¹ ∧
    (∑' e : {e : ι →₀ ℕ // e.support ⊆ S}, e.1.prod (fun i k => (w i) ^ k)) = ∏ i ∈ S, (1 - w i)⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    let huniq : Unique {e : ι →₀ ℕ // e.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun e => by
          apply Subtype.ext; ext i
          by_contra h
          exact Finset.notMem_empty i (e.2 (Finsupp.mem_support_iff.mpr h)) }
    letI : Unique {e : ι →₀ ℕ // e.support ⊆ ∅} := huniq
    refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩
    · rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      change ‖(0 : ι →₀ ℕ).prod (fun i k => (w i) ^ k)‖ = 1; simp
    · rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      change (0 : ι →₀ ℕ).prod (fun i k => (w i) ^ k) = 1; simp
  | insert a S ha ih =>
    obtain ⟨hsumS, hnormS, hvalS⟩ := ih
    let eqv := finsupp_support_subset_insert_equiv ha
    have hsplit : ∀ e : {e : ι →₀ ℕ // e.support ⊆ insert a S},
        e.1.prod (fun i k => (w i) ^ k) =
          (w a) ^ (eqv e).1 * (eqv e).2.1.prod (fun i k => (w i) ^ k) := fun e => by
      simpa [eqv, finsupp_support_subset_insert_equiv] using
        finsupp_prod_insert_split (fun i k => (w i) ^ k) (fun _ => pow_zero _) e.1 a
    have hsplit_norm : ∀ e : {e : ι →₀ ℕ // e.support ⊆ insert a S},
        ‖e.1.prod (fun i k => (w i) ^ k)‖ =
          ‖w a‖ ^ (eqv e).1 * ‖(eqv e).2.1.prod (fun i k => (w i) ^ k)‖ := fun e => by
      rw [hsplit e, norm_mul, norm_pow]
    have hgeomR : Summable (fun k : ℕ => ‖w a‖ ^ k) :=
      summable_geometric_of_lt_one (norm_nonneg _) (hnorm a)
    have hgeomC : Summable (fun k : ℕ => (w a) ^ k) :=
      summable_geometric_of_norm_lt_one (hnorm a)
    have hprodR : Summable (fun p : ℕ × {e : ι →₀ ℕ // e.support ⊆ S} =>
        ‖w a‖ ^ p.1 * ‖p.2.1.prod (fun i k => (w i) ^ k)‖) :=
      Summable.mul_of_nonneg hgeomR hsumS (fun _ => pow_nonneg (norm_nonneg _) _) (fun _ => norm_nonneg _)
    have hsum_ins : Summable (fun e : {e : ι →₀ ℕ // e.support ⊆ insert a S} =>
        ‖e.1.prod (fun i k => (w i) ^ k)‖) := by
      have h := hprodR.comp_injective eqv.injective
      exact h.congr fun e => (hsplit_norm e).symm
    refine ⟨hsum_ins, ?_, ?_⟩
    · calc ∑' e : {e : ι →₀ ℕ // e.support ⊆ insert a S}, ‖e.1.prod (fun i k => (w i) ^ k)‖
          = ∑' e : {e : ι →₀ ℕ // e.support ⊆ insert a S},
              ‖w a‖ ^ (eqv e).1 * ‖(eqv e).2.1.prod (fun i k => (w i) ^ k)‖ := tsum_congr hsplit_norm
        _ = ∑' p : ℕ × {e : ι →₀ ℕ // e.support ⊆ S},
              ‖w a‖ ^ p.1 * ‖p.2.1.prod (fun i k => (w i) ^ k)‖ :=
            Equiv.tsum_eq eqv (fun p : ℕ × {e : ι →₀ ℕ // e.support ⊆ S} =>
              ‖w a‖ ^ p.1 * ‖p.2.1.prod (fun i k => (w i) ^ k)‖)
        _ = (∑' k : ℕ, ‖w a‖ ^ k) * (∑' e : {e : ι →₀ ℕ // e.support ⊆ S},
              ‖e.1.prod (fun i k => (w i) ^ k)‖) := (hgeomR.tsum_mul_tsum hsumS hprodR).symm
        _ = (1 - ‖w a‖)⁻¹ * ∏ i ∈ S, (1 - ‖w i‖)⁻¹ := by
            rw [tsum_geometric_of_lt_one (norm_nonneg _) (hnorm a), hnormS]
        _ = ∏ i ∈ insert a S, (1 - ‖w i‖)⁻¹ := (Finset.prod_insert ha).symm
    · have hprodC : Summable (fun p : ℕ × {e : ι →₀ ℕ // e.support ⊆ S} =>
          (w a) ^ p.1 * p.2.1.prod (fun i k => (w i) ^ k)) := by
        refine Summable.of_norm ?_
        exact hprodR.congr fun p => by rw [norm_mul, norm_pow]
      calc ∑' e : {e : ι →₀ ℕ // e.support ⊆ insert a S}, e.1.prod (fun i k => (w i) ^ k)
          = ∑' e : {e : ι →₀ ℕ // e.support ⊆ insert a S},
              (w a) ^ (eqv e).1 * (eqv e).2.1.prod (fun i k => (w i) ^ k) := tsum_congr hsplit
        _ = ∑' p : ℕ × {e : ι →₀ ℕ // e.support ⊆ S},
              (w a) ^ p.1 * p.2.1.prod (fun i k => (w i) ^ k) :=
            Equiv.tsum_eq eqv (fun p : ℕ × {e : ι →₀ ℕ // e.support ⊆ S} =>
              (w a) ^ p.1 * p.2.1.prod (fun i k => (w i) ^ k))
        _ = (∑' k : ℕ, (w a) ^ k) * (∑' e : {e : ι →₀ ℕ // e.support ⊆ S},
              e.1.prod (fun i k => (w i) ^ k)) := (hgeomC.tsum_mul_tsum hsumS.of_norm hprodC).symm
        _ = (1 - w a)⁻¹ * ∏ i ∈ S, (1 - w i)⁻¹ := by
            rw [tsum_geometric_of_norm_lt_one (hnorm a), hvalS]
        _ = ∏ i ∈ insert a S, (1 - w i)⁻¹ := (Finset.prod_insert ha).symm

/-- **Abstract Euler product theorem**: for any family `w : ι → ℂ` with `‖w i‖ ≤ 1/2` and
`∑ ‖w i‖ < ∞`, the Euler product `∏ (1 - w i)⁻¹` converges to `∑' e : ι →₀ ℕ, e.prod (w · ^ ·)`
with explicit uniform upper & lower norm bounds `exp(-∑ ‖w i‖) ≤ ‖∏‖ ≤ exp(2 ∑ ‖w i‖)`. -/
theorem hasProd_inv_one_sub_eq_tsum_finsupp {ι : Type*} (w : ι → ℂ)
    (hnorm : ∀ i, ‖w i‖ ≤ 1 / 2) (hsum : Summable (fun i => ‖w i‖)) :
    Summable (fun e : ι →₀ ℕ => ‖e.prod (fun i k => (w i) ^ k)‖) ∧
    HasProd (fun i => (1 - w i)⁻¹) (∑' e : ι →₀ ℕ, e.prod (fun i k => (w i) ^ k)) ∧
    Real.exp (-(∑' i, ‖w i‖)) ≤ ‖∑' e : ι →₀ ℕ, e.prod (fun i k => (w i) ^ k)‖ ∧
    ‖∑' e : ι →₀ ℕ, e.prod (fun i k => (w i) ^ k)‖ ≤ Real.exp (2 * ∑' i, ‖w i‖) := by
  have hlt1 : ∀ i, ‖w i‖ < 1 := fun i => lt_of_le_of_lt (hnorm i) (by norm_num)
  have hprod_le : ∀ S : Finset ι, ∏ i ∈ S, (1 - ‖w i‖)⁻¹ ≤ Real.exp (2 * ∑' i, ‖w i‖) := by
    intro S
    have h1 : ∀ i, (1 - ‖w i‖)⁻¹ ≤ Real.exp (2 * ‖w i‖) := fun i => by
      have hi1 : (1 - ‖w i‖)⁻¹ ≤ 1 + 2 * ‖w i‖ := by
        rw [inv_le_comm₀ (by linarith [hnorm i]) (by positivity)]
        have hpos : 0 < 1 + 2 * ‖w i‖ := by positivity
        rw [inv_le_iff_one_le_mul₀ hpos]
        have : 0 ≤ ‖w i‖ * (1 - 2 * ‖w i‖) := mul_nonneg (norm_nonneg _) (by linarith [hnorm i])
        linarith
      exact hi1.trans (by linarith [Real.add_one_le_exp (2 * ‖w i‖)])
    calc ∏ i ∈ S, (1 - ‖w i‖)⁻¹ ≤ ∏ i ∈ S, Real.exp (2 * ‖w i‖) :=
          finset_prod_le_prod S (fun i _ => inv_nonneg.mpr (by linarith [hnorm i])) (fun i _ => h1 i)
      _ = Real.exp (∑ i ∈ S, 2 * ‖w i‖) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * ∑ i ∈ S, ‖w i‖) := by rw [Finset.mul_sum]
      _ ≤ Real.exp (2 * ∑' i, ‖w i‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum S (fun _ _ => norm_nonneg _)) (by norm_num))
  -- 1. Summability of ‖e.prod (w i ^ k)‖ over all e : ι →₀ ℕ
  have hsum_all : Summable (fun e : ι →₀ ℕ => ‖e.prod (fun i k => (w i) ^ k)‖) := by
    refine summable_of_sum_le (c := Real.exp (2 * ∑' i, ‖w i‖)) (fun _ => norm_nonneg _) ?_
    intro F
    let S : Finset ι := F.biUnion Finsupp.support
    have hsub : ∀ e ∈ F, e.support ⊆ S := fun e he => Finset.subset_biUnion_of_mem Finsupp.support he
    obtain ⟨hsumS, hnormS, _⟩ := finset_euler_prod_eq_tsum w hlt1 S
    let emb : {e // e ∈ F} ↪ {e : ι →₀ ℕ // e.support ⊆ S} :=
      ⟨fun x => ⟨x.1, hsub x.1 x.2⟩, by
        intro x y h
        exact Subtype.ext (congrArg (fun z : {e : ι →₀ ℕ // e.support ⊆ S} => z.1) h)⟩
    let F' : Finset {e : ι →₀ ℕ // e.support ⊆ S} := F.attach.map emb
    have hFeq : ∑ e ∈ F, ‖e.prod (fun i k => (w i) ^ k)‖ =
        ∑ e ∈ F', ‖e.1.prod (fun i k => (w i) ^ k)‖ := by
      dsimp [F']
      rw [Finset.sum_map]
      exact (Finset.sum_attach F (fun e => ‖e.prod (fun i k => (w i) ^ k)‖)).symm
    rw [hFeq]
    exact (hsumS.sum_le_tsum F' (fun _ _ => norm_nonneg _)).trans (hnormS.le.trans (hprod_le S))
  -- 2. Convergence of finite products to tsum
  have hprod : HasProd (fun i => (1 - w i)⁻¹) (∑' e : ι →₀ ℕ, e.prod (fun i k => (w i) ^ k)) := by
    change Filter.Tendsto (fun S : Finset ι => ∏ i ∈ S, (1 - w i)⁻¹) Filter.atTop
      (nhds (∑' e : ι →₀ ℕ, e.prod (fun i k => (w i) ^ k)))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F0, hF0⟩ := Metric.tendsto_atTop.mp hsum_all.hasSum (ε / 2) (half_pos hε)
    refine ⟨F0.biUnion Finsupp.support, fun S hS => ?_⟩
    obtain ⟨_, _, hvalS⟩ := finset_euler_prod_eq_tsum w hlt1 S
    rw [← hvalS, dist_eq_norm]
    let g : (ι →₀ ℕ) → ℂ := fun e => e.prod (fun i k => (w i) ^ k)
    have hg_sum : Summable g := hsum_all.of_norm
    have hsplit_g : ∑' e : ι →₀ ℕ, g e =
        (∑' e : {e : ι →₀ ℕ // e.support ⊆ S}, g e.1) +
          (∑' e : {e : ι →₀ ℕ // ¬ e.support ⊆ S}, g e.1) := by
      have heq := Equiv.tsum_eq (Equiv.sumCompl (fun e : ι →₀ ℕ => e.support ⊆ S)) g
      rw [← heq]
      exact Summable.tsum_sum (hg_sum.subtype _) (hg_sum.subtype _)
    have hdiff : (∑' e : {e : ι →₀ ℕ // e.support ⊆ S}, g e.1) - ∑' e : ι →₀ ℕ, g e =
        -(∑' e : {e : ι →₀ ℕ // ¬ e.support ⊆ S}, g e.1) := by linear_combination -hsplit_g
    rw [hdiff, norm_neg]
    have htail_le : ‖∑' e : {e : ι →₀ ℕ // ¬ e.support ⊆ S}, g e.1‖ ≤
        ∑' e : {e : ι →₀ ℕ // ¬ e.support ⊆ S}, ‖g e.1‖ :=
      norm_tsum_le_tsum_norm (hsum_all.subtype _)
    have hsub_compl : ∀ e : ι →₀ ℕ, ¬ e.support ⊆ S → e ∉ F0 := by
      intro e hnot heF0
      exact hnot ((Finset.subset_biUnion_of_mem Finsupp.support heF0).trans hS)
    have htail_F0 : ∑' e : {e : ι →₀ ℕ // ¬ e.support ⊆ S}, ‖g e.1‖ ≤
        (∑' e : ι →₀ ℕ, ‖g e‖) - ∑ e ∈ F0, ‖g e‖ := by
      have hsplit_n : (∑ e ∈ F0, ‖g e‖) + (∑' e : {e : ι →₀ ℕ // e ∉ F0}, ‖g e.1‖) =
          ∑' e : ι →₀ ℕ, ‖g e‖ :=
        hsum_all.sum_add_tsum_subtype_compl F0
      have hle_ind : ∑' e : {e : ι →₀ ℕ // ¬ e.support ⊆ S}, ‖g e.1‖ ≤
          ∑' e : {e : ι →₀ ℕ // e ∉ F0}, ‖g e.1‖ := by
        let incl : {e : ι →₀ ℕ // ¬ e.support ⊆ S} → {e : ι →₀ ℕ // e ∉ F0} :=
          fun e => ⟨e.1, hsub_compl e.1 e.2⟩
        have hinj : Function.Injective incl := fun x y h =>
          Subtype.ext (congrArg (fun z : {e : ι →₀ ℕ // e ∉ F0} => z.1) h)
        exact (hsum_all.subtype _).tsum_le_tsum_of_inj incl hinj (fun _ _ => norm_nonneg _)
          (fun _ => le_rfl) (hsum_all.subtype _)
      linarith
    have hdist0 := hF0 F0 le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (hsum_all.sum_le_tsum F0 (fun _ _ => norm_nonneg _)))] at hdist0
    linarith
  -- 3. Uniform upper & lower bounds by taking limit of finite products
  have hnorm_tend : Filter.Tendsto (fun S : Finset ι => ‖∏ i ∈ S, (1 - w i)⁻¹‖)
      Filter.atTop (nhds ‖∑' e : ι →₀ ℕ, e.prod (fun i k => (w i) ^ k)‖) :=
    Filter.Tendsto.norm hprod
  have hlow : ∀ S : Finset ι, Real.exp (-(∑' i, ‖w i‖)) ≤ ‖∏ i ∈ S, (1 - w i)⁻¹‖ := by
    intro S
    rw [norm_prod]
    have hfac : ∀ i, Real.exp (-‖w i‖) ≤ ‖(1 - w i)⁻¹‖ := fun i => by
      rw [norm_inv]
      have h1 : ‖1 - w i‖ ≤ 1 + ‖w i‖ := by
        calc ‖1 - w i‖ ≤ ‖(1 : ℂ)‖ + ‖w i‖ := norm_sub_le _ _
          _ = 1 + ‖w i‖ := by simp
      have h2 : 1 + ‖w i‖ ≤ Real.exp ‖w i‖ := by linarith [Real.add_one_le_exp ‖w i‖]
      have hpos : 0 < ‖1 - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => by
        have := hnorm i; rw [← h, norm_one] at this; norm_num at this))
      rw [Real.exp_neg]
      exact inv_anti₀ hpos (h1.trans h2)
    calc Real.exp (-(∑' i, ‖w i‖))
        ≤ Real.exp (-(∑ i ∈ S, ‖w i‖)) :=
          Real.exp_le_exp.mpr (neg_le_neg (hsum.sum_le_tsum S (fun _ _ => norm_nonneg _)))
      _ = Real.exp (∑ i ∈ S, (-‖w i‖)) := by rw [Finset.sum_neg_distrib]
      _ = ∏ i ∈ S, Real.exp (-‖w i‖) := Real.exp_sum _ _
      _ ≤ ∏ i ∈ S, ‖(1 - w i)⁻¹‖ :=
          finset_prod_le_prod S (fun _ _ => (Real.exp_pos _).le) (fun i _ => hfac i)
  have hhigh : ∀ S : Finset ι, ‖∏ i ∈ S, (1 - w i)⁻¹‖ ≤ Real.exp (2 * ∑' i, ‖w i‖) := by
    intro S
    rw [norm_prod]
    have hfac : ∀ i, ‖(1 - w i)⁻¹‖ ≤ (1 - ‖w i‖)⁻¹ := fun i => by
      rw [norm_inv]
      have hpos : 0 < 1 - ‖w i‖ := by linarith [hnorm i]
      have hge : 1 - ‖w i‖ ≤ ‖1 - w i‖ := by
        have := norm_sub_norm_le (1 : ℂ) (w i)
        simpa using this
      exact inv_anti₀ hpos hge
    calc ∏ i ∈ S, ‖(1 - w i)⁻¹‖
        ≤ ∏ i ∈ S, (1 - ‖w i‖)⁻¹ :=
          finset_prod_le_prod S (fun _ _ => norm_nonneg _) (fun i _ => hfac i)
      _ ≤ Real.exp (2 * ∑' i, ‖w i‖) := hprod_le S
  exact ⟨hsum_all, hprod, ge_of_tendsto hnorm_tend (Filter.Eventually.of_forall hlow),
    le_of_tendsto hnorm_tend (Filter.Eventually.of_forall hhigh)⟩

/-! ### Prime ideal factorization equivalence and Euler product for ANY `NumberField F` -/

/-- Unique prime ideal factorization equivalence for any number field `F`. -/
def idealEquivFinsupp (F : Type*) [Field F] [NumberField F] :
    {I : Ideal (NumberField.RingOfIntegers F) // I ≠ ⊥} ≃
      (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) →₀ ℕ) where
  toFun I :=
    let M := UniqueFactorizationMonoid.normalizedFactors I.1
    Finsupp.onFinset (M.toFinset.preimage IsDedekindDomain.HeightOneSpectrum.asIdeal
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn)
      (fun v => M.count v.asIdeal)
      (fun v hv => by
        rw [Finset.mem_preimage, Multiset.mem_toFinset]
        exact Multiset.count_pos.mp (Nat.pos_of_ne_zero hv))
  invFun e :=
    ⟨e.prod (fun v k => v.asIdeal ^ k), by
      unfold Finsupp.prod
      rw [← Ideal.zero_eq_bot]
      exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.ne_bot⟩
  left_inv I := by
    apply Subtype.ext
    dsimp only
    let M := UniqueFactorizationMonoid.normalizedFactors I.1
    have hM_prod : M.prod = I.1 := Ideal.prod_normalizedFactors_eq_self I.2
    have hM_eq : ∀ hf, (Finsupp.onFinset (M.toFinset.preimage IsDedekindDomain.HeightOneSpectrum.asIdeal
        IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn)
        (fun v => M.count v.asIdeal) hf).prod (fun v k => v.asIdeal ^ k) =
        ∏ P ∈ M.toFinset, P ^ (M.count P) := by
      intro hf
      unfold Finsupp.prod
      refine Finset.prod_bij (fun v _ => v.asIdeal) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hv
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hv))
      · intro v1 _ v2 _ h; exact IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h
      · intro P hP
        have hP_mem : P ∈ M := Multiset.mem_toFinset.mp hP
        have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
        let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) :=
          ⟨P, Ideal.isPrime_of_prime hP_prime, hP_prime.ne_zero⟩
        refine ⟨v, ?_, rfl⟩
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply]
        exact (Multiset.count_pos.mpr hP_mem).ne'
      · intro v _
        simp [Finsupp.onFinset_apply]
    rw [hM_eq _, ← Finset.prod_multiset_count, hM_prod]
  right_inv e := by
    ext v
    dsimp only
    rw [Finsupp.onFinset_apply]
    have hnorm_prod : ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
        (UniqueFactorizationMonoid.normalizedFactors (∏ w ∈ S, w.asIdeal ^ e w)).count v.asIdeal =
          if v ∈ S then e v else 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha]
        have ha_ne : a.asIdeal ^ e a ≠ 0 := pow_ne_zero _ a.ne_bot
        have hS_ne : (∏ w ∈ S, w.asIdeal ^ e w) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.ne_bot
        rw [UniqueFactorizationMonoid.normalizedFactors_mul ha_ne hS_ne, Multiset.count_add, ih]
        have ha_prime : Prime a.asIdeal := Ideal.prime_of_isPrime a.ne_bot a.isPrime
        have hpow_nf : UniqueFactorizationMonoid.normalizedFactors (a.asIdeal ^ e a) =
            Multiset.replicate (e a) (normalize a.asIdeal) := by
          rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible ha_prime.irreducible,
            Multiset.nsmul_singleton]
        have hnorm_a : normalize a.asIdeal = a.asIdeal := associated_iff_eq.mp (normalize_associated _)
        rw [hpow_nf, hnorm_a, Multiset.count_replicate]
        by_cases hva : v = a
        · subst hva
          simp [ha]
        · have hvne : a.asIdeal ≠ v.asIdeal := fun h =>
            hva (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h).symm
          simp [hvne, hva]
    have h := hnorm_prod e.support
    by_cases hv : v ∈ e.support
    · simpa [Finsupp.prod, hv] using h
    · have hv0 : e v = 0 := Finsupp.notMem_support_iff.mp hv
      simpa [Finsupp.prod, hv, hv0] using h

theorem idealEquivFinsupp_symm_val (F : Type*) [Field F] [NumberField F]
    (e : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) →₀ ℕ) :
    ((idealEquivFinsupp F).symm e).1 = e.prod (fun v k => v.asIdeal ^ k) := rfl

theorem idealEquivFinsupp_symm_single (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (m : ℕ) :
    ((idealEquivFinsupp F).symm (Finsupp.single v m)).1 = v.asIdeal ^ m := by
  rw [idealEquivFinsupp_symm_val]
  exact Finsupp.prod_single_index (pow_zero v.asIdeal)

theorem absNorm_idealEquivFinsupp_symm (F : Type*) [Field F] [NumberField F]
    (e : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) →₀ ℕ) :
    Ideal.absNorm ((idealEquivFinsupp F).symm e).1 = e.prod (fun v k => (Ideal.absNorm v.asIdeal) ^ k) := by
  rw [idealEquivFinsupp_symm_val]
  unfold Finsupp.prod
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ => map_pow _ _ _

theorem two_le_absNorm_heightOne (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  have hne0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

/-- `LSeriesSummable` of the Dedekind zeta coefficients for ANY `NumberField F` on `1 < s.re`. -/
theorem LSeriesSummable_dedekindZeta (F : Type*) [Field F] [NumberField F]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (Nat.card {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = n} : ℂ)) s := by
  have htend := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ F).comp tendsto_natCast_atTop_atTop
  have hsum_eq : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc 1 n, ‖(Nat.card {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = k} : ℂ)‖) =
        ((Nat.card {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers F)) // Ideal.absNorm I.1 ≤ n} : ℕ) : ℝ) := by
    intro n
    have hnorm : ∑ k ∈ Finset.Icc 1 n,
        ‖(Nat.card {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = k} : ℂ)‖ =
        ((∑ k ∈ Finset.Icc 1 n, Nat.card {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = k} : ℕ) : ℝ) := by
      simp only [Complex.norm_natCast, Nat.cast_sum]
    rw [hnorm]
    congr 1
    have hfin : ∀ k : ℕ, Finite {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = k} :=
      fun k => Ring.HasFiniteQuotients.finite_absNorm_eq k
    have hsub : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers F)) // Ideal.absNorm I.1 ≤ n} ≃
        Σ k : Finset.Icc 1 n, {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = k.1} :=
      { toFun := fun I => ⟨⟨Ideal.absNorm I.1.1, Finset.mem_Icc.mpr ⟨by
            have hne : I.1.1 ≠ ⊥ := by
              intro h0
              have := I.1.2
              rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot] at this
              exact this h0
            have hne0 : Ideal.absNorm I.1.1 ≠ 0 := by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hne
            omega, I.2⟩⟩, ⟨I.1.1, rfl⟩⟩
        invFun := fun p => ⟨⟨p.2.1, by
            rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]
            intro h0
            have := p.2.2
            rw [h0, Ideal.absNorm_bot] at this
            have := (Finset.mem_Icc.mp p.1.2).1
            omega⟩, p.2.2 ▸ (Finset.mem_Icc.mp p.1.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl }
    have : ∀ k : Finset.Icc 1 n, Finite {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = k.1} :=
      fun k => hfin k.1
    rw [Nat.card_congr hsub, Nat.card_sigma,
      Finset.sum_coe_sort (Finset.Icc 1 n) (fun k => Nat.card {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = k})]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      ‖(Nat.card {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = k} : ℂ)‖) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have hbd_tend : Filter.Tendsto (fun n : ℕ =>
        ((Nat.card {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers F)) // Ideal.absNorm I.1 ≤ n} : ℕ) : ℝ) / (n : ℝ))
        Filter.atTop (nhds (NumberField.dedekindZeta_residue F)) := by
      rw [NumberField.dedekindZeta_residue_def]
      simpa [Function.comp_def, Nat.cast_le] using htend
    have hO_div := hbd_tend.isBigO_one ℝ
    rw [Asymptotics.isBigO_iff] at hO_div ⊢
    obtain ⟨C, hC⟩ := hO_div
    refine ⟨|C| + 1, ?_⟩
    filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hsum_eq n, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn_pos,
      abs_of_nonneg (Nat.cast_nonneg _)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_div, abs_of_pos hn_pos,
      div_le_iff₀ hn_pos, abs_of_nonneg (Nat.cast_nonneg _)] at hn
    have : C * (n : ℝ) ≤ |C| * (n : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) hn_pos.le
    linarith
  exact LSeriesSummable_of_sum_norm_bigO hO zero_le_one hs

set_option maxHeartbeats 800000 in
/-- General twisted Dedekind Euler product for ANY `NumberField F` and ANY completely multiplicative
`f : ℕ → ℂ` with `f 1 = 1` and `∀ n, ‖f n‖ ≤ 1` on `1 < s.re`. -/
theorem hasProd_twisted_dedekind_LSeries (F : Type*) [Field F] [NumberField F]
    (f : ℕ → ℂ) (hf1 : f 1 = 1) (hfmul : ∀ m n, f (m * n) = f m * f n) (hfbnd : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    let H := IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)
    let w : H → ℂ := fun v => f (Ideal.absNorm v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
    Summable (fun v : H => ‖w v‖) ∧
    HasProd (fun v : H => (1 - w v)⁻¹)
      (LSeries (fun n => (Nat.card {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = n} : ℂ) * f n) s) ∧
    Real.exp (-(∑' v : H, ‖w v‖)) ≤
      ‖LSeries (fun n => (Nat.card {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = n} : ℂ) * f n) s‖ ∧
    ‖LSeries (fun n => (Nat.card {I : Ideal (NumberField.RingOfIntegers F) // Ideal.absNorm I = n} : ℂ) * f n) s‖ ≤
      Real.exp (2 * ∑' v : H, ‖w v‖) := by
  intro H w
  let OF := NumberField.RingOfIntegers F
  let aF : ℕ → ℂ := fun n => (Nat.card {I : Ideal OF // Ideal.absNorm I = n} : ℂ)
  have hsum_aF : LSeriesSummable aF s := LSeriesSummable_dedekindZeta F hs
  -- 1. Norm of w v ≤ 1/2 and Summable (‖w v‖)
  have hw_le : ∀ v : H, ‖w v‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := fun v => by
    dsimp [w]
    rw [norm_mul]
    have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne F v))
    have hcp : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
      simpa using norm_ofReal_cpow_of_pos hpos (-s)
    rw [hcp]
    calc ‖f (Ideal.absNorm v.asIdeal)‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
        ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hfbnd _) (Real.rpow_nonneg hpos.le _)
      _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := one_mul _
  have hw_half : ∀ v : H, ‖w v‖ ≤ 1 / 2 := fun v => by
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast two_le_absNorm_heightOne F v
    have h1 : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
    have h2' : (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h2'
    exact (hw_le v).trans (h1.trans (by norm_num at h2' ⊢; exact h2'))
  -- Summable over all nonzero ideals I of (absNorm I)^{-s.re}
  have hsum_ideals_norm : Summable (fun I : {I : Ideal OF // I ≠ ⊥} => (Ideal.absNorm I.1 : ℝ) ^ (-s.re)) := by
    have hsum_nat : Summable (fun n : ℕ => ‖LSeries.term aF s n‖) := hsum_aF.norm
    have hterm_eq : ∀ n : ℕ, 1 ≤ n →
        ‖LSeries.term aF s n‖ =
          (Nat.card {I : Ideal OF // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s.re) := by
      intro n hn
      have hn0 : n ≠ 0 := by omega
      simp only [LSeries.term, hn0, ↓reduceIte, aF, norm_div, Complex.norm_natCast]
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcp : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by simpa using norm_ofReal_cpow_of_pos hpos s
      rw [hcp, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
    refine summable_of_sum_le (c := ∑' n : ℕ, ‖LSeries.term aF s n‖)
      (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
    intro S
    let N : Finset ℕ := S.image (fun I => Ideal.absNorm I.1)
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := N)
      (g := fun I => Ideal.absNorm I.1) (fun I hI => Finset.mem_image_of_mem _ hI)
      (f := fun I => (Ideal.absNorm I.1 : ℝ) ^ (-s.re))
    rw [← hfib]
    have hle_N : ∑ n ∈ N, ∑ I ∈ S.filter (fun I => Ideal.absNorm I.1 = n), (Ideal.absNorm I.1 : ℝ) ^ (-s.re) ≤
        ∑ n ∈ N, ‖LSeries.term aF s n‖ := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨I0, _, rfl⟩ := Finset.mem_image.mp hn
      have hne0 : Ideal.absNorm I0.1 ≠ 0 := by
        rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact I0.2
      rw [hterm_eq _ (Nat.pos_of_ne_zero hne0)]
      have hc : ∑ I ∈ S.filter (fun I => Ideal.absNorm I.1 = Ideal.absNorm I0.1),
          (Ideal.absNorm I.1 : ℝ) ^ (-s.re) =
          ((S.filter (fun I => Ideal.absNorm I.1 = Ideal.absNorm I0.1)).card : ℝ) *
            (Ideal.absNorm I0.1 : ℝ) ^ (-s.re) := by
        have h1 : ∑ I ∈ S.filter (fun I => Ideal.absNorm I.1 = Ideal.absNorm I0.1),
            (Ideal.absNorm I.1 : ℝ) ^ (-s.re) =
            ∑ _I ∈ S.filter (fun I => Ideal.absNorm I.1 = Ideal.absNorm I0.1),
              (Ideal.absNorm I0.1 : ℝ) ^ (-s.re) :=
          Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hcard_le : (S.filter (fun I => Ideal.absNorm I.1 = Ideal.absNorm I0.1)).card ≤
          Nat.card {I : Ideal OF // Ideal.absNorm I = Ideal.absNorm I0.1} := by
        have hfin : Finite {I : Ideal OF // Ideal.absNorm I = Ideal.absNorm I0.1} :=
          Ring.HasFiniteQuotients.finite_absNorm_eq _
        letI : Fintype {I : Ideal OF // Ideal.absNorm I = Ideal.absNorm I0.1} := Fintype.ofFinite _
        let incl : {I // I ∈ S.filter (fun I => Ideal.absNorm I.1 = Ideal.absNorm I0.1)} →
            {I : Ideal OF // Ideal.absNorm I = Ideal.absNorm I0.1} :=
          fun I => ⟨I.1.1, (Finset.mem_filter.mp I.2).2⟩
        have hinj : Function.Injective incl := fun x y h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : {I : Ideal OF // Ideal.absNorm I = Ideal.absNorm I0.1} => z.1) h))
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        exact Fintype.card_le_of_injective incl hinj
      exact_mod_cast hcard_le
    exact hle_N.trans (hsum_nat.sum_le_tsum N (fun _ _ => norm_nonneg _))
  have hw_sum : Summable (fun v : H => ‖w v‖) := by
    let incl : H ↪ {I : Ideal OF // I ≠ ⊥} :=
      ⟨fun v => ⟨v.asIdeal, v.ne_bot⟩, fun u v h =>
        IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
          (congrArg (fun z : {I : Ideal OF // I ≠ ⊥} => z.1) h)⟩
    have hcomp : Summable (fun v : H => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)) := by
      refine summable_of_sum_le (c := ∑' I : {I : Ideal OF // I ≠ ⊥}, (Ideal.absNorm I.1 : ℝ) ^ (-s.re))
        (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun S => ?_)
      have hmap : ∑ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) =
          ∑ I ∈ S.map incl, (Ideal.absNorm I.1 : ℝ) ^ (-s.re) := by
        rw [Finset.sum_map]; rfl
      rw [hmap]
      exact hsum_ideals_norm.sum_le_tsum (S.map incl) (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hw_le hcomp
  -- 2. Apply abstract Euler product and identify the tsum over H →₀ ℕ with the L-series!
  obtain ⟨hsum_e, hprod_e, hlow_e, hhigh_e⟩ := hasProd_inv_one_sub_eq_tsum_finsupp w hw_half hw_sum
  have htsum_eq : (∑' e : H →₀ ℕ, e.prod (fun v k => (w v) ^ k)) =
      LSeries (fun n => aF n * f n) s := by
    -- Match each e : H →₀ ℕ with I = (idealEquivFinsupp F).symm e
    have hf_prod : ∀ e : H →₀ ℕ,
        e.prod (fun v k => (w v) ^ k) =
          f (Ideal.absNorm ((idealEquivFinsupp F).symm e).1) *
            ((Ideal.absNorm ((idealEquivFinsupp F).symm e).1 : ℕ) : ℂ) ^ (-s) := by
      intro e
      rw [absNorm_idealEquivFinsupp_symm F e]
      have hpow_f : ∀ (m k : ℕ), f (m ^ k) = (f m) ^ k := fun m k => by
        induction k with
        | zero => simp [hf1]
        | succ k ih => rw [pow_succ, pow_succ, hfmul, ih]
      have hprod_f : ∀ S : Finset H, ∀ g : H → ℕ, f (∏ v ∈ S, g v) = ∏ v ∈ S, f (g v) := fun S g => by
        induction S using Finset.induction_on with
        | empty => simp [hf1]
        | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hfmul, ih]
      have hprod_cpow : ∀ S : Finset H, ∀ g : H → ℕ, (∀ v ∈ S, 0 < g v) →
          ((∏ v ∈ S, g v : ℕ) : ℂ) ^ (-s) = ∏ v ∈ S, ((g v : ℕ) : ℂ) ^ (-s) := fun S g hg => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul]
          have ha_pos : (0 : ℝ) < (g a : ℝ) := Nat.cast_pos.mpr (hg a (Finset.mem_insert_self _ _))
          have hS_pos : (0 : ℝ) < ((∏ v ∈ S, g v : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Finset.prod_pos fun v hv => hg v (Finset.mem_insert_of_mem hv))
          have hmul_cp : (((g a : ℕ) : ℂ) * ((∏ v ∈ S, g v : ℕ) : ℂ)) ^ (-s) =
              ((g a : ℕ) : ℂ) ^ (-s) * ((∏ v ∈ S, g v : ℕ) : ℂ) ^ (-s) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              Complex.mul_cpow_ofReal_nonneg ha_pos.le hS_pos.le]
          rw [hmul_cp, ih (fun v hv => hg v (Finset.mem_insert_of_mem hv))]
      have hpow_cpow : ∀ (m k : ℕ), 0 < m → ((m ^ k : ℕ) : ℂ) ^ (-s) = (((m : ℕ) : ℂ) ^ (-s)) ^ k := by
        intro m k hm
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            Complex.ofReal_natCast, Complex.ofReal_natCast, ih]
      unfold Finsupp.prod
      rw [hprod_f, hprod_cpow _ _ (fun v _ => pow_pos (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne F v)) _),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [w]
      rw [hpow_f, mul_pow, hpow_cpow _ _ (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne F v))]
    -- Rewrite tsum over H →₀ ℕ to tsum over {I // I ≠ ⊥} and fiber over n = absNorm I
    have htsum_I : (∑' e : H →₀ ℕ, e.prod (fun v k => (w v) ^ k)) =
        ∑' I : {I : Ideal OF // I ≠ ⊥}, f (Ideal.absNorm I.1) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
      rw [tsum_congr hf_prod]
      exact Equiv.tsum_eq (idealEquivFinsupp F).symm
        (fun I : {I : Ideal OF // I ≠ ⊥} => f (Ideal.absNorm I.1) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))
    rw [htsum_I]
    have hsum_I : Summable (fun I : {I : Ideal OF // I ≠ ⊥} =>
        f (Ideal.absNorm I.1) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) := by
      have h := hsum_e.of_norm.comp_injective (idealEquivFinsupp F).injective
      refine h.congr fun I => ?_
      simpa using hf_prod (idealEquivFinsupp F I)
    -- Group by n = Ideal.absNorm I.1 using Equiv.sigmaFiberEquiv + Summable.tsum_sigma'!
    let eqv := Equiv.sigmaFiberEquiv (fun I : {I : Ideal OF // I ≠ ⊥} => Ideal.absNorm I.1)
    have hsum_sig : Summable (fun p : Σ n : ℕ, {I : {I : Ideal OF // I ≠ ⊥} // Ideal.absNorm I.1 = n} =>
        f (Ideal.absNorm p.2.1.1) * ((Ideal.absNorm p.2.1.1 : ℕ) : ℂ) ^ (-s)) :=
      hsum_I.comp_injective eqv.injective
    have hfib : (∑' I : {I : Ideal OF // I ≠ ⊥}, f (Ideal.absNorm I.1) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) =
        ∑' n : ℕ, ∑' I : {I : {I : Ideal OF // I ≠ ⊥} // Ideal.absNorm I.1 = n},
          f (Ideal.absNorm I.1.1) * ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s) := by
      rw [← Equiv.tsum_eq eqv]
      exact hsum_sig.tsum_sigma' fun n => hsum_sig.comp_injective sigma_mk_injective
    rw [hfib]
    unfold LSeries
    refine tsum_congr fun n => ?_
    cases n with
    | zero =>
      simp only [LSeries.term_zero]
      have hemp : IsEmpty {I : {I : Ideal OF // I ≠ ⊥} // Ideal.absNorm I.1 = 0} :=
        ⟨fun I => I.1.2 (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
      exact tsum_empty
    | succ k =>
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have : Finite {I : {I : Ideal OF // I ≠ ⊥} // Ideal.absNorm I.1 = k + 1} := by
        have : Finite {I : Ideal OF // Ideal.absNorm I = k + 1} :=
          Ring.HasFiniteQuotients.finite_absNorm_eq (k + 1)
        exact Finite.of_injective
          (fun I : {I : {I : Ideal OF // I ≠ ⊥} // Ideal.absNorm I.1 = k + 1} =>
            (⟨I.1.1, I.2⟩ : {I : Ideal OF // Ideal.absNorm I = k + 1}))
          (fun x y h => Subtype.ext (Subtype.ext
            (congrArg (fun z : {I : Ideal OF // Ideal.absNorm I = k + 1} => z.1) h)))
      have heqv_n : {I : {I : Ideal OF // I ≠ ⊥} // Ideal.absNorm I.1 = k + 1} ≃
          {I : Ideal OF // Ideal.absNorm I = k + 1} :=
        { toFun := fun I => ⟨I.1.1, I.2⟩
          invFun := fun I => ⟨⟨I.1, fun h0 => hk (I.2.symm.trans (by rw [h0]; exact Ideal.absNorm_bot))⟩, I.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hconst : (∑' I : {I : {I : Ideal OF // I ≠ ⊥} // Ideal.absNorm I.1 = k + 1},
          f (Ideal.absNorm I.1.1) * ((Ideal.absNorm I.1.1 : ℕ) : ℂ) ^ (-s)) =
          ∑' _I : {I : {I : Ideal OF // I ≠ ⊥} // Ideal.absNorm I.1 = k + 1},
            f (k + 1) * ((k + 1 : ℕ) : ℂ) ^ (-s) :=
        tsum_congr fun I => by rw [I.2]
      haveI : Fintype {I : {I : Ideal OF // I ≠ ⊥} // Ideal.absNorm I.1 = k + 1} := Fintype.ofFinite _
      rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, Nat.card_congr heqv_n]
      simp [LSeries.term, hk, aF, Complex.cpow_neg, div_eq_mul_inv, mul_assoc]
  rw [← htsum_eq]
  exact ⟨hw_sum, hprod_e, hlow_e, hhigh_e⟩

/-! ### Corollaries: Dedekind zeta Euler product, `K229` & `ℚ` Euler products, and `Re s = 2` bounds -/

/-- Euler product of `NumberField.dedekindZeta F s` for ANY `NumberField F` on `1 < s.re`. -/
theorem hasProd_dedekindZeta (F : Type*) [Field F] [NumberField F]
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) =>
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta F s) := by
  have h := hasProd_twisted_dedekind_LSeries F (fun _ => 1) rfl (fun _ _ => by ring)
    (fun _ => by simp) hs
  simpa [NumberField.dedekindZeta] using h.2.1

/-- Euler product of `LSeries (aK_chi q chi) s` on `1 < s.re`. -/
theorem hasProd_LSeries_aK_chi {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun v : IsDedekindDomain.HeightOneSpectrum OK229 =>
        (1 - chi (Ideal.absNorm v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (LSeries (aK_chi q chi) s) := by
  have h := hasProd_twisted_dedekind_LSeries K229 (fun n => chi (n : ZMod q))
    (by simp) (fun m n => by push_cast; exact map_mul chi _ _)
    (fun n => norm_dirichletChar_le_one chi _) hs
  exact h.2.1

/-- Nonvanishing of `LSeries (aK_chi q chi) s` on `1 < s.re`. -/
theorem LSeries_aK_chi_ne_zero {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (aK_chi q chi) s ≠ 0 := by
  have h := hasProd_twisted_dedekind_LSeries K229 (fun n => chi (n : ZMod q))
    (by simp) (fun m n => by push_cast; exact map_mul chi _ _)
    (fun n => norm_dirichletChar_le_one chi _) hs
  have hpos : 0 < ‖LSeries (aK_chi q chi) s‖ :=
    lt_of_lt_of_le (Real.exp_pos _) h.2.2.1
  exact norm_pos_iff.mp hpos

/-- Uniform positive lower & finite upper bounds on `‖LSeries (aK_chi q chi) (2 + i t)‖`
independent of `q`, `chi`, and `t`. -/
theorem norm_LSeries_aK_chi_re_two_bounds :
    ∃ (cLow cHigh : ℝ), 0 < cLow ∧ cLow ≤ cHigh ∧
      ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (t : ℝ),
        cLow ≤ ‖LSeries (aK_chi q chi) (2 + (t : ℂ) * Complex.I)‖ ∧
        ‖LSeries (aK_chi q chi) (2 + (t : ℂ) * Complex.I)‖ ≤ cHigh := by
  have hbase := hasProd_twisted_dedekind_LSeries K229 (fun _ => 1) rfl (fun _ _ => by ring)
    (fun _ => by simp) (s := (2 : ℂ)) (by norm_num)
  have hsum2 : Summable (fun v : IsDedekindDomain.HeightOneSpectrum OK229 =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) := by
    refine hbase.1.congr fun v => ?_
    have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne K229 v))
    have hcp := norm_ofReal_cpow_of_pos hpos (-(2 : ℂ))
    simpa using hcp
  let S2 : ℝ := ∑' v : IsDedekindDomain.HeightOneSpectrum OK229,
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨Real.exp (-S2), Real.exp (2 * S2), Real.exp_pos _,
    Real.exp_le_exp.mpr (by linarith), ?_⟩
  intro q hq chi t
  have hre : (2 + (t : ℂ) * Complex.I).re = 2 := by simp
  have h := hasProd_twisted_dedekind_LSeries K229 (fun n => chi (n : ZMod q))
    (by simp) (fun m n => by push_cast; exact map_mul chi _ _)
    (fun n => norm_dirichletChar_le_one chi _) (s := 2 + (t : ℂ) * Complex.I) (by rw [hre]; norm_num)
  have hsum_le : (∑' v : IsDedekindDomain.HeightOneSpectrum OK229,
      ‖chi (Ideal.absNorm v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 + (t : ℂ) * Complex.I))‖) ≤ S2 := by
    refine Summable.tsum_le_tsum (fun v => ?_) h.1 hsum2
    rw [norm_mul]
    have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne K229 v))
    have hcp : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 + (t : ℂ) * Complex.I))‖ =
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
      have := norm_ofReal_cpow_of_pos hpos (-(2 + (t : ℂ) * Complex.I))
      simpa [hre] using this
    rw [hcp]
    calc ‖chi (Ideal.absNorm v.asIdeal)‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))
        ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (norm_dirichletChar_le_one chi _) (Real.rpow_nonneg hpos.le _)
      _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := one_mul _
  have hlow : Real.exp (-S2) ≤ ‖LSeries (aK_chi q chi) (2 + (t : ℂ) * Complex.I)‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg hsum_le)).trans h.2.2.1
  have hhigh : ‖LSeries (aK_chi q chi) (2 + (t : ℂ) * Complex.I)‖ ≤ Real.exp (2 * S2) :=
    h.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))
  exact ⟨hlow, hhigh⟩

/-- For `ℚ`, every `n ≥ 1` has `Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1`. -/
theorem card_ideals_rat_eq_one (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {I : Ideal (NumberField.RingOfIntegers ℚ) // Ideal.absNorm I = n} = 1 := by
  letI : Unique {I : Ideal (NumberField.RingOfIntegers ℚ) // Ideal.absNorm I = n} :=
    { default := ⟨Ideal.span {(n : NumberField.RingOfIntegers ℚ)}, by
        rw [Ideal.absNorm_span_singleton]
        have hnorm : Algebra.norm ℤ (n : NumberField.RingOfIntegers ℚ) = (n : ℤ) := by
          have h1 : ((Algebra.norm ℤ (n : NumberField.RingOfIntegers ℚ) : ℤ) : ℚ) =
              Algebra.norm ℚ ((n : ℕ) : ℚ) := Algebra.coe_norm_int (K := ℚ) (n : NumberField.RingOfIntegers ℚ)
          rw [Algebra.norm_self, MonoidHom.id_apply] at h1
          exact_mod_cast h1
        rw [hnorm, Int.natAbs_natCast]⟩
      uniq := fun I => by
        apply Subtype.ext
        let eZ : NumberField.RingOfIntegers ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
        let IZ : Ideal ℤ := I.1.map eZ.toRingHom
        obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal IZ
        let m : ℕ := Int.natAbs a
        have hm_span : IZ = Ideal.span {(m : ℤ)} := by
          rw [ha]
          change Ideal.span {a} = Ideal.span {(Int.natAbs a : ℤ)}
          rcases Int.natAbs_eq a with h | h
          · rw [← h]
          · conv_lhs => rw [← Ideal.span_singleton_neg, h, neg_neg]
        have hI_eq : I.1 = Ideal.span {(m : NumberField.RingOfIntegers ℚ)} := by
          have hback : IZ.map eZ.symm.toRingHom = I.1 := by
            dsimp [IZ]
            rw [Ideal.map_map]
            have hid : (eZ.symm.toRingHom).comp eZ.toRingHom = RingHom.id _ :=
              RingHom.ext fun x => eZ.symm_apply_apply x
            change Ideal.map ((eZ.symm.toRingHom).comp eZ.toRingHom) I.1 = I.1
            rw [hid, Ideal.map_id]
          rw [← hback, hm_span, Ideal.map_span, Set.image_singleton, map_natCast]
        have hm_eq : m = n := by
          have hnI := I.2
          rw [hI_eq, Ideal.absNorm_span_singleton] at hnI
          have hnorm : Algebra.norm ℤ (m : NumberField.RingOfIntegers ℚ) = (m : ℤ) := by
            have h1 : ((Algebra.norm ℤ (m : NumberField.RingOfIntegers ℚ) : ℤ) : ℚ) =
                Algebra.norm ℚ ((m : ℕ) : ℚ) := Algebra.coe_norm_int (K := ℚ) (m : NumberField.RingOfIntegers ℚ)
            rw [Algebra.norm_self, MonoidHom.id_apply] at h1
            exact_mod_cast h1
          rw [hnorm, Int.natAbs_natCast] at hnI
          exact hnI
        rw [hI_eq, hm_eq] }
  exact Nat.card_unique

/-- Euler product of `LSeries (aRat_chi q chi) s` over `HeightOneSpectrum (𝓞 ℚ)` on `1 < s.re`. -/
theorem hasProd_LSeries_aRat_chi {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
        (1 - chi (Ideal.absNorm v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (LSeries (aRat_chi q chi) s) := by
  have h := hasProd_twisted_dedekind_LSeries ℚ (fun n => chi (n : ZMod q))
    (by simp) (fun m n => by push_cast; exact map_mul chi _ _)
    (fun n => norm_dirichletChar_le_one chi _) hs
  have heq : LSeries (fun n => (Nat.card {I : Ideal (NumberField.RingOfIntegers ℚ) // Ideal.absNorm I = n} : ℂ) *
      chi (n : ZMod q)) s = LSeries (aRat_chi q chi) s := by
    unfold LSeries
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, aRat_chi]
      rw [card_ideals_rat_eq_one (k + 1) (by omega), Nat.cast_one, one_mul]
  rw [← heq]
  exact h.2.1

/-- Nonvanishing of `LSeries (aRat_chi q chi) s` on `1 < s.re`. -/
theorem LSeries_aRat_chi_ne_zero {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (aRat_chi q chi) s ≠ 0 := by
  have h := hasProd_twisted_dedekind_LSeries ℚ (fun n => chi (n : ZMod q))
    (by simp) (fun m n => by push_cast; exact map_mul chi _ _)
    (fun n => norm_dirichletChar_le_one chi _) hs
  have heq : LSeries (fun n => (Nat.card {I : Ideal (NumberField.RingOfIntegers ℚ) // Ideal.absNorm I = n} : ℂ) *
      chi (n : ZMod q)) s = LSeries (aRat_chi q chi) s := by
    unfold LSeries
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, aRat_chi]
      rw [card_ideals_rat_eq_one (k + 1) (by omega), Nat.cast_one, one_mul]
  rw [← heq]
  exact norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) h.2.2.1)

/-- Uniform positive lower & finite upper bounds on `‖LSeries (aRat_chi q chi) (2 + i t)‖`. -/
theorem norm_LSeries_aRat_chi_re_two_bounds :
    ∃ (cLow cHigh : ℝ), 0 < cLow ∧ cLow ≤ cHigh ∧
      ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (t : ℝ),
        cLow ≤ ‖LSeries (aRat_chi q chi) (2 + (t : ℂ) * Complex.I)‖ ∧
        ‖LSeries (aRat_chi q chi) (2 + (t : ℂ) * Complex.I)‖ ≤ cHigh := by
  have hbase := hasProd_twisted_dedekind_LSeries ℚ (fun _ => 1) rfl (fun _ _ => by ring)
    (fun _ => by simp) (s := (2 : ℂ)) (by norm_num)
  have hsum2 : Summable (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) := by
    refine hbase.1.congr fun v => ?_
    have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne ℚ v))
    simpa using norm_ofReal_cpow_of_pos hpos (-(2 : ℂ))
  let S2 : ℝ := ∑' v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨Real.exp (-S2), Real.exp (2 * S2), Real.exp_pos _, Real.exp_le_exp.mpr (by linarith), ?_⟩
  intro q hq chi t
  have hre : (2 + (t : ℂ) * Complex.I).re = 2 := by simp
  have h := hasProd_twisted_dedekind_LSeries ℚ (fun n => chi (n : ZMod q))
    (by simp) (fun m n => by push_cast; exact map_mul chi _ _)
    (fun n => norm_dirichletChar_le_one chi _) (s := 2 + (t : ℂ) * Complex.I) (by rw [hre]; norm_num)
  have heq : LSeries (fun n => (Nat.card {I : Ideal (NumberField.RingOfIntegers ℚ) // Ideal.absNorm I = n} : ℂ) *
      chi (n : ZMod q)) (2 + (t : ℂ) * Complex.I) = LSeries (aRat_chi q chi) (2 + (t : ℂ) * Complex.I) := by
    unfold LSeries
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, aRat_chi]
      rw [card_ideals_rat_eq_one (k + 1) (by omega), Nat.cast_one, one_mul]
  have hsum_le : (∑' v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      ‖chi (Ideal.absNorm v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 + (t : ℂ) * Complex.I))‖) ≤ S2 := by
    refine Summable.tsum_le_tsum (fun v => ?_) h.1 hsum2
    rw [norm_mul]
    have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne ℚ v))
    have hcp : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 + (t : ℂ) * Complex.I))‖ =
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
      simpa [hre] using norm_ofReal_cpow_of_pos hpos (-(2 + (t : ℂ) * Complex.I))
    rw [hcp]
    calc ‖chi (Ideal.absNorm v.asIdeal)‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))
        ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (norm_dirichletChar_le_one chi _) (Real.rpow_nonneg hpos.le _)
      _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := one_mul _
  rw [← heq]
  exact ⟨(Real.exp_le_exp.mpr (neg_le_neg hsum_le)).trans h.2.2.1,
    h.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩

/-! ### Prime-power von Mangoldt function `cK` for `K229` and logarithmic derivative series -/

/-- The finite set of ideals of `OK229` of absolute norm `n`. -/
def idealsOfNorm (n : ℕ) : Finset (Ideal OK229) :=
  letI : Finite {I : Ideal OK229 // Ideal.absNorm I = n} := Ring.HasFiniteQuotients.finite_absNorm_eq n
  letI : Fintype {I : Ideal OK229 // Ideal.absNorm I = n} := Fintype.ofFinite _
  (Finset.univ : Finset {I : Ideal OK229 // Ideal.absNorm I = n}).map
    ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_idealsOfNorm {n : ℕ} {I : Ideal OK229} :
    I ∈ idealsOfNorm n ↔ Ideal.absNorm I = n := by
  unfold idealsOfNorm
  simp

theorem card_idealsOfNorm (n : ℕ) : (idealsOfNorm n).card = aK n := by
  letI : Finite {I : Ideal OK229 // Ideal.absNorm I = n} := Ring.HasFiniteQuotients.finite_absNorm_eq n
  letI : Fintype {I : Ideal OK229 // Ideal.absNorm I = n} := Fintype.ofFinite _
  unfold idealsOfNorm aK
  rw [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Ideal von Mangoldt function on `OK229`: `log(absNorm v)` if `I = v^m` (`m ≥ 1`), else `0`. -/
def vonMangoldtK_ideal (I : Ideal OK229) : ℝ :=
  if h : ∃ v : IsDedekindDomain.HeightOneSpectrum OK229, ∃ m : ℕ, 1 ≤ m ∧ I = v.asIdeal ^ m
  then Real.log (Ideal.absNorm h.choose.asIdeal)
  else 0

theorem vonMangoldtK_ideal_pow (v : IsDedekindDomain.HeightOneSpectrum OK229) {m : ℕ} (hm : 1 ≤ m) :
    vonMangoldtK_ideal (v.asIdeal ^ m) = Real.log (Ideal.absNorm v.asIdeal) := by
  have hex : ∃ w : IsDedekindDomain.HeightOneSpectrum OK229, ∃ k : ℕ, 1 ≤ k ∧ v.asIdeal ^ m = w.asIdeal ^ k :=
    ⟨v, m, hm, rfl⟩
  unfold vonMangoldtK_ideal
  simp only [hex, ↓reduceDIte]
  obtain ⟨k, hk, heq⟩ := hex.choose_spec
  have hvw : hex.choose = v := by
    have hv_ne : v.asIdeal ^ m ≠ ⊥ := pow_ne_zero m v.ne_bot
    have h1 := congrArg (fun I : {I : Ideal OK229 // I ≠ ⊥} => idealEquivFinsupp K229 I v)
      (Subtype.ext heq : (⟨v.asIdeal ^ m, hv_ne⟩ : {I : Ideal OK229 // I ≠ ⊥}) =
        ⟨hex.choose.asIdeal ^ k, heq ▸ hv_ne⟩)
    have hsingle : ∀ (w : IsDedekindDomain.HeightOneSpectrum OK229) (r : ℕ),
        idealEquivFinsupp K229 ⟨w.asIdeal ^ r, pow_ne_zero r w.ne_bot⟩ = Finsupp.single w r := fun w r => by
      have hsymm : (idealEquivFinsupp K229).symm (Finsupp.single w r) = ⟨w.asIdeal ^ r, pow_ne_zero r w.ne_bot⟩ := by
        apply Subtype.ext
        exact idealEquivFinsupp_symm_single K229 w r
      rw [← hsymm, Equiv.apply_symm_apply]
    rw [hsingle, hsingle] at h1
    by_contra hne
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)] at h1
    omega
  rw [hvw]

/-- Arithmetic function `cK n = ∑_{absNorm I = n} Λ_K(I)`. -/
def cK (n : ℕ) : ℝ :=
  ∑ I ∈ idealsOfNorm n, vonMangoldtK_ideal I

theorem cK_nonneg (n : ℕ) : 0 ≤ cK n := by
  refine Finset.sum_nonneg fun I _ => ?_
  unfold vonMangoldtK_ideal
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) (two_le_absNorm_heightOne K229 h.choose))
  · exact le_rfl

theorem cK_zero : cK 0 = 0 := by
  unfold cK
  refine Finset.sum_eq_zero fun I hI => ?_
  have h0 : Ideal.absNorm I = 0 := mem_idealsOfNorm.mp hI
  unfold vonMangoldtK_ideal
  rw [dif_neg]
  rintro ⟨v, m, _, rfl⟩
  rw [map_pow] at h0
  have := two_le_absNorm_heightOne K229 v
  have : 0 < (Ideal.absNorm v.asIdeal) ^ m := pow_pos (by omega) m
  omega

theorem cK_one : cK 1 = 0 := by
  unfold cK
  refine Finset.sum_eq_zero fun I hI => ?_
  have h1 : Ideal.absNorm I = 1 := mem_idealsOfNorm.mp hI
  unfold vonMangoldtK_ideal
  rw [dif_neg]
  rintro ⟨v, m, hm, rfl⟩
  rw [map_pow] at h1
  have hv := two_le_absNorm_heightOne K229 v
  have : 2 ≤ (Ideal.absNorm v.asIdeal) ^ m := by
    calc 2 ≤ Ideal.absNorm v.asIdeal := hv
      _ = (Ideal.absNorm v.asIdeal) ^ 1 := (pow_one _).symm
      _ ≤ (Ideal.absNorm v.asIdeal) ^ m := Nat.pow_le_pow_right (by omega) hm
  omega

theorem ideal_isPrime_of_absNorm_prime {I : Ideal OK229} {p : ℕ} (hp : p.Prime)
    (habs : Ideal.absNorm I = p) : I.IsPrime := by
  have hI_ne : I ≠ ⊥ := by intro h0; rw [h0, Ideal.absNorm_bot] at habs; exact hp.ne_zero habs.symm
  let e := idealEquivFinsupp K229 ⟨I, hI_ne⟩
  have he_prod : e.prod (fun v k => (Ideal.absNorm v.asIdeal) ^ k) = p := by
    rw [← absNorm_idealEquivFinsupp_symm K229 e]
    have h1 : ((idealEquivFinsupp K229).symm e).1 = I :=
      congrArg Subtype.val ((idealEquivFinsupp K229).symm_apply_apply ⟨I, hI_ne⟩)
    rw [h1, habs]
  have hne_empty : e.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : e.prod (fun v k => (Ideal.absNorm v.asIdeal) ^ k) = 1 := by
      unfold Finsupp.prod; rw [hemp]; simp
    rw [this] at he_prod; exact hp.ne_one he_prod.symm
  obtain ⟨v, hv⟩ := hne_empty
  have hev_pos : 1 ≤ e v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hdvd : (Ideal.absNorm v.asIdeal) ^ e v ∣ p := by
    rw [← he_prod]
    exact Finset.dvd_prod_of_mem _ hv
  have hv2 := two_le_absNorm_heightOne K229 v
  have hv_pow2 : 2 ≤ (Ideal.absNorm v.asIdeal) ^ e v := by
    calc 2 ≤ Ideal.absNorm v.asIdeal := hv2
      _ = (Ideal.absNorm v.asIdeal) ^ 1 := (pow_one _).symm
      _ ≤ (Ideal.absNorm v.asIdeal) ^ e v := Nat.pow_le_pow_right (by omega) hev_pos
  have hv_eq_p : (Ideal.absNorm v.asIdeal) ^ e v = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
  have hrest : (e.erase v).prod (fun w k => (Ideal.absNorm w.asIdeal) ^ k) = 1 := by
    have hsp := finsupp_prod_insert_split (fun w k => (Ideal.absNorm w.asIdeal) ^ k) (fun _ => pow_zero _) e v
    rw [he_prod, hv_eq_p] at hsp
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
  have he_eq : e = Finsupp.single v 1 := by
    have hev1 : e v = 1 := by
      by_contra hne1
      have h2 : 2 ≤ e v := by omega
      have hsq : (Ideal.absNorm v.asIdeal) ^ 2 ∣ p := by
        rw [← hv_eq_p]; exact pow_dvd_pow _ h2
      rcases hp.eq_one_or_self_of_dvd _ (dvd_trans (dvd_pow_self _ (by omega : 2 ≠ 0)) hsq) with h | h
      · omega
      · rw [h] at hsq
        have := Nat.le_of_dvd hp.pos hsq
        have hp2 := hp.two_le
        nlinarith
    ext w
    by_cases hwv : w = v
    · subst hwv; rw [Finsupp.single_eq_same, hev1]
    · rw [Finsupp.single_eq_of_ne hwv]
      by_contra hw0
      have hmem : w ∈ (e.erase v).support := by
        rw [Finsupp.mem_support_iff, Finsupp.erase_ne hwv]; exact hw0
      have hdvd1 : (Ideal.absNorm w.asIdeal) ^ (e.erase v) w ∣ 1 := by
        rw [← hrest]; exact Finset.dvd_prod_of_mem _ hmem
      have hw2 := two_le_absNorm_heightOne K229 w
      have hge2 : 2 ≤ (Ideal.absNorm w.asIdeal) ^ (e.erase v) w := by
        have hpos : 1 ≤ (e.erase v) w := Nat.pos_of_ne_zero (by rwa [Finsupp.erase_ne hwv])
        calc 2 ≤ Ideal.absNorm w.asIdeal := hw2
          _ = (Ideal.absNorm w.asIdeal) ^ 1 := (pow_one _).symm
          _ ≤ (Ideal.absNorm w.asIdeal) ^ (e.erase v) w := Nat.pow_le_pow_right (by omega) hpos
      have := Nat.le_of_dvd one_pos hdvd1
      omega
  have hIv : I = v.asIdeal := by
    have h1 := congrArg Subtype.val ((idealEquivFinsupp K229).symm_apply_apply ⟨I, hI_ne⟩)
    change ((idealEquivFinsupp K229).symm e).1 = I at h1
    rw [← h1, he_eq, idealEquivFinsupp_symm_single, pow_one]
  rw [hIv]; exact v.isPrime

theorem cK_prime {p : ℕ} (hp : p.Prime) : cK p = (rootCount229 p : ℝ) * Real.log p := by
  unfold cK
  have hterm : ∀ I ∈ idealsOfNorm p, vonMangoldtK_ideal I = Real.log p := by
    intro I hI
    have habs : Ideal.absNorm I = p := mem_idealsOfNorm.mp hI
    have hI_ne : I ≠ ⊥ := by intro h0; rw [h0, Ideal.absNorm_bot] at habs; exact hp.ne_zero habs.symm
    let v : IsDedekindDomain.HeightOneSpectrum OK229 := ⟨I, ideal_isPrime_of_absNorm_prime hp habs, hI_ne⟩
    have hpow : I = v.asIdeal ^ 1 := by simp [v]
    rw [hpow, vonMangoldtK_ideal_pow v le_rfl]
    change Real.log (Ideal.absNorm I) = Real.log p
    rw [habs]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_idealsOfNorm]
  have haK_eq : aK p = rootCount229 p := by
    rw [← card_primes_absNorm_eq_rootCount p hp]
    unfold aK
    let e : {I : Ideal OK229 // Ideal.absNorm I = p} ≃
        {v : IsDedekindDomain.HeightOneSpectrum OK229 // Ideal.absNorm v.asIdeal = p} :=
      { toFun := fun I => ⟨⟨I.1, ideal_isPrime_of_absNorm_prime hp I.2,
          fun h0 => hp.ne_zero (I.2.symm.trans (by rw [h0]; exact Ideal.absNorm_bot))⟩, I.2⟩
        invFun := fun v => ⟨v.1.asIdeal, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  rw [haK_eq]

/-- Every prime ideal `v` of `OK229` has `Ideal.absNorm v.asIdeal = p ^ f` for a prime `p`
with `v.asIdeal ∣ Ideal.span {(p : OK229)}`. -/
theorem exists_prime_dvd_of_heightOne (v : IsDedekindDomain.HeightOneSpectrum OK229) :
    ∃ p : ℕ, p.Prime ∧ v.asIdeal ∣ Ideal.span {(p : OK229)} ∧
      Ideal.absNorm v.asIdeal ∣ p ^ 3 := by
  have hv2 := two_le_absNorm_heightOne K229 v
  have hcard : Nat.card (OK229 ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  have hmem_abs : ((Ideal.absNorm v.asIdeal : ℕ) : OK229) ∈ v.asIdeal := by
    have : Finite (OK229 ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
    letI : Fintype (OK229 ⧸ v.asIdeal) := Fintype.ofFinite _
    have h0 : (Ideal.absNorm v.asIdeal) • (1 : OK229 ⧸ v.asIdeal) = 0 := by
      have hfc : Fintype.card (OK229 ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
        rw [← Nat.card_eq_fintype_card, hcard]
      rw [← hfc]
      obtain ⟨c, hc⟩ := addOrderOf_dvd_card (x := (1 : OK229 ⧸ v.asIdeal))
      rw [hc, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    rw [nsmul_eq_mul, mul_one] at h0
    have hq : Ideal.Quotient.mk v.asIdeal ((Ideal.absNorm v.asIdeal : ℕ) : OK229) = 0 := by
      simpa using h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  have hex : ∀ m : ℕ, 1 ≤ m → ((m : ℕ) : OK229) ∈ v.asIdeal →
      ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ((p : ℕ) : OK229) ∈ v.asIdeal := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 hm
      by_cases hp : m.Prime
      · exact ⟨m, hp, dvd_rfl, hm⟩
      · have hm2 : 2 ≤ m := by
          by_contra hlt
          have hm_eq : m = 1 := by omega
          rw [hm_eq, Nat.cast_one] at hm
          exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)
        let d := m.minFac
        have hd_prime : d.Prime := Nat.minFac_prime (by omega)
        have hd_dvd : d ∣ m := Nat.minFac_dvd m
        have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) (fun h => hp (h ▸ hd_prime))
        obtain ⟨k, hk⟩ := hd_dvd
        have hk_lt : k < m := by
          have := hd_prime.two_le
          nlinarith
        have hk_ge1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk; omega
        rw [hk, Nat.cast_mul] at hm
        rcases v.isPrime.mem_or_mem hm with h1 | h2
        · exact ⟨d, hd_prime, hk ▸ dvd_mul_right d k, h1⟩
        · obtain ⟨p, hp', hpk, hpv⟩ := ih k hk_lt hk_ge1 h2
          exact ⟨p, hp', dvd_trans hpk (hk ▸ dvd_mul_left k d), hpv⟩
  obtain ⟨p, hp, _, hpv⟩ := hex (Ideal.absNorm v.asIdeal) (by omega) hmem_abs
  have hdvd_ideal : v.asIdeal ∣ Ideal.span {(p : OK229)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hpv
  have hdvd_norm : Ideal.absNorm v.asIdeal ∣ p ^ 3 := by
    rw [← absNorm_span_nat_prime p]
    obtain ⟨J, hJ⟩ := hdvd_ideal
    rw [hJ, map_mul]
    exact dvd_mul_right _ _
  exact ⟨p, hp, hdvd_ideal, hdvd_norm⟩

/-- Upper bound `cK n ≤ 3 * Λ(n)` for every `n : ℕ`. -/
theorem cK_le_three_vonMangoldt (n : ℕ) : cK n ≤ 3 * ArithmeticFunction.vonMangoldt n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp_nat, hk, rfl⟩ := hn
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hΛ]
    let S := (idealsOfNorm (p ^ k)).filter (fun I =>
      ∃ v : IsDedekindDomain.HeightOneSpectrum OK229, ∃ m : ℕ, 1 ≤ m ∧ I = v.asIdeal ^ m)
    have hcK_eq : cK (p ^ k) = ∑ I ∈ S, vonMangoldtK_ideal I := by
      unfold cK
      rw [← Finset.sum_filter_add_sum_filter_not (idealsOfNorm (p ^ k))
        (fun I => ∃ v : IsDedekindDomain.HeightOneSpectrum OK229, ∃ m : ℕ, 1 ≤ m ∧ I = v.asIdeal ^ m)]
      have hzero : ∑ I ∈ (idealsOfNorm (p ^ k)).filter (fun I =>
          ¬ ∃ v : IsDedekindDomain.HeightOneSpectrum OK229, ∃ m : ℕ, 1 ≤ m ∧ I = v.asIdeal ^ m),
          vonMangoldtK_ideal I = 0 := by
        refine Finset.sum_eq_zero fun I hI => ?_
        unfold vonMangoldtK_ideal
        simp [(Finset.mem_filter.mp hI).2]
      rw [hzero, add_zero]
    rw [hcK_eq]
    let V : Finset (IsDedekindDomain.HeightOneSpectrum OK229) :=
      S.attach.image fun I => (Finset.mem_filter.mp I.2).2.choose
    have hV_dvd : ∀ v ∈ V, v.asIdeal ∣ Ideal.span {(p : OK229)} := by
      intro v hv
      obtain ⟨⟨I, hIS⟩, _, rfl⟩ := Finset.mem_image.mp hv
      have hI_norm : Ideal.absNorm I = p ^ k := mem_idealsOfNorm.mp (Finset.mem_filter.mp hIS).1
      let v0 := (Finset.mem_filter.mp hIS).2.choose
      obtain ⟨m, hm, hIm⟩ := (Finset.mem_filter.mp hIS).2.choose_spec
      obtain ⟨q, hq, hqdvd, hqnorm⟩ := exists_prime_dvd_of_heightOne v0
      have hv_dvd_pk : Ideal.absNorm v0.asIdeal ∣ p ^ k := by
        have h1 : (Ideal.absNorm v0.asIdeal) ^ m = p ^ k := by
          rw [← map_pow, ← hIm, hI_norm]
        rw [← h1]; exact dvd_pow_self _ (by omega)
      have hv2 := two_le_absNorm_heightOne K229 v0
      have hq_eq_p : q = p := by
        let r := (Ideal.absNorm v0.asIdeal).minFac
        have hr_prime : r.Prime := Nat.minFac_prime (by omega)
        have hr_dvd_q : r ∣ q := hr_prime.dvd_of_dvd_pow (dvd_trans (Nat.minFac_dvd _) hqnorm)
        have hr_dvd_p : r ∣ p := hr_prime.dvd_of_dvd_pow (dvd_trans (Nat.minFac_dvd _) hv_dvd_pk)
        have h1 := (hq.eq_one_or_self_of_dvd r hr_dvd_q).resolve_left hr_prime.ne_one
        have h2 := (hp.eq_one_or_self_of_dvd r hr_dvd_p).resolve_left hr_prime.ne_one
        omega
      rwa [hq_eq_p] at hqdvd
    have hsum_eq : ∑ I ∈ S, vonMangoldtK_ideal I = ∑ v ∈ V, Real.log (Ideal.absNorm v.asIdeal) := by
      rw [← Finset.sum_attach S (fun I => vonMangoldtK_ideal I)]
      have hcongr : ∑ I ∈ S.attach, vonMangoldtK_ideal I.1 =
          ∑ I ∈ S.attach, Real.log (Ideal.absNorm ((Finset.mem_filter.mp I.2).2.choose).asIdeal) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        obtain ⟨m, hm, hIm⟩ := (Finset.mem_filter.mp I.2).2.choose_spec
        have h1 := congrArg vonMangoldtK_ideal hIm
        rw [h1, vonMangoldtK_ideal_pow _ hm]
      rw [hcongr]
      refine (Finset.sum_image (f := fun v => Real.log (Ideal.absNorm v.asIdeal))
        (g := fun I : {x // x ∈ S} => (Finset.mem_filter.mp I.2).2.choose) ?_).symm
      intro I1 _ I2 _ hveq
      apply Subtype.ext
      have h1_norm : Ideal.absNorm I1.1 = p ^ k := mem_idealsOfNorm.mp (Finset.mem_filter.mp I1.2).1
      have h2_norm : Ideal.absNorm I2.1 = p ^ k := mem_idealsOfNorm.mp (Finset.mem_filter.mp I2.2).1
      set v1 := (Finset.mem_filter.mp I1.2).2.choose
      set v2 := (Finset.mem_filter.mp I2.2).2.choose
      obtain ⟨m1, _, hI1⟩ := (Finset.mem_filter.mp I1.2).2.choose_spec
      obtain ⟨m2, _, hI2⟩ := (Finset.mem_filter.mp I2.2).2.choose_spec
      have hI1' : I1.1 = v1.asIdeal ^ m1 := hI1
      have hI2' : I2.1 = v2.asIdeal ^ m2 := hI2
      have hv12 : v1 = v2 := hveq
      have hm_eq : m1 = m2 := by
        have ha1 : (Ideal.absNorm v2.asIdeal) ^ m1 = (Ideal.absNorm v2.asIdeal) ^ m2 := by
          rw [← map_pow, ← hv12, ← hI1', h1_norm, ← h2_norm, hI2', map_pow, hv12]
        exact Nat.pow_right_injective (two_le_absNorm_heightOne K229 v2) ha1
      rw [hI1', hI2', hv12, hm_eq]
    rw [hsum_eq]
    have hprod_dvd : (∏ v ∈ V, v.asIdeal) ∣ Ideal.span {(p : OK229)} := by
      have hp_ne : Ideal.span {(p : OK229)} ≠ ⊥ := by
        intro h0
        have := absNorm_span_nat_prime p
        rw [h0, Ideal.absNorm_bot] at this
        exact pow_ne_zero 3 hp.ne_zero this.symm
      let e := idealEquivFinsupp K229 ⟨Ideal.span {(p : OK229)}, hp_ne⟩
      have he_eq : e.prod (fun v r => v.asIdeal ^ r) = Ideal.span {(p : OK229)} := by
        rw [← idealEquivFinsupp_symm_val K229 e]
        exact congrArg Subtype.val ((idealEquivFinsupp K229).symm_apply_apply ⟨Ideal.span {(p : OK229)}, hp_ne⟩)
      have hV_supp : ∀ v ∈ V, 1 ≤ e v := by
        intro v hv
        have hdvd := hV_dvd v hv
        obtain ⟨J, hJ⟩ := hdvd
        have hJ_ne : J ≠ ⊥ := by intro h0; apply hp_ne; rw [hJ, h0, Ideal.mul_bot]
        -- Since v.asIdeal * J = span {p}, count of v in span {p} is ≥ 1!
        have hnf : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : OK229)}) =
            UniqueFactorizationMonoid.normalizedFactors v.asIdeal +
              UniqueFactorizationMonoid.normalizedFactors J := by
          rw [hJ]; exact UniqueFactorizationMonoid.normalizedFactors_mul v.ne_bot hJ_ne
        have hv_prime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
        have hvnf : UniqueFactorizationMonoid.normalizedFactors v.asIdeal = {v.asIdeal} := by
          rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hv_prime.irreducible,
            associated_iff_eq.mp (normalize_associated _)]
        have hcnt : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : OK229)})).count v.asIdeal ≥ 1 := by
          rw [hnf, hvnf, Multiset.count_add, Multiset.count_singleton_self]; omega
        simpa [e, idealEquivFinsupp] using hcnt
      rw [← he_eq]
      have hV_sub : V ⊆ e.support := fun v hv => Finsupp.mem_support_iff.mpr (by have := hV_supp v hv; omega)
      unfold Finsupp.prod
      rw [← Finset.prod_sdiff hV_sub]
      refine dvd_mul_of_dvd_right ?_ _
      exact Finset.prod_dvd_prod_of_dvd _ _ fun v hv => dvd_pow_self _ (by have := hV_supp v hv; omega)
    have hprod_le : (∏ v ∈ V, Ideal.absNorm v.asIdeal) ≤ p ^ 3 := by
      have hdvd : (∏ v ∈ V, Ideal.absNorm v.asIdeal) ∣ p ^ 3 := by
        rw [← absNorm_span_nat_prime p, ← map_prod]
        obtain ⟨J, hJ⟩ := hprod_dvd
        rw [hJ, map_mul]; exact dvd_mul_right _ _
      exact Nat.le_of_dvd (pow_pos hp.pos 3) hdvd
    have hlog_sum : ∑ v ∈ V, Real.log (Ideal.absNorm v.asIdeal) =
        Real.log ((∏ v ∈ V, Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (by have := two_le_absNorm_heightOne K229 v; omega)]
    rw [hlog_sum]
    calc Real.log ((∏ v ∈ V, Ideal.absNorm v.asIdeal : ℕ) : ℝ)
        ≤ Real.log ((p ^ 3 : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos fun v _ => by have := two_le_absNorm_heightOne K229 v; omega))
            (by exact_mod_cast hprod_le)
      _ = 3 * Real.log p := by rw [Nat.cast_pow, Real.log_pow]; norm_num
  · -- Not a prime power: cK n = 0!
    have hzero : cK n = 0 := by
      unfold cK
      refine Finset.sum_eq_zero fun I hI => ?_
      have hIn := mem_idealsOfNorm.mp hI
      unfold vonMangoldtK_ideal
      rw [dif_neg]
      rintro ⟨v, m, hm, rfl⟩
      obtain ⟨p, hp, _, hnorm_dvd⟩ := exists_prime_dvd_of_heightOne v
      have hv2 := two_le_absNorm_heightOne K229 v
      obtain ⟨f, _, hf⟩ := (Nat.dvd_prime_pow hp).mp hnorm_dvd
      have hf1 : 1 ≤ f := by
        by_contra h0
        have hf0 : f = 0 := by omega
        rw [hf0, pow_zero] at hf; omega
      have hn_eq : n = p ^ (f * m) := by
        rw [← hIn, map_pow, hf, ← pow_mul]
      apply hn
      rw [hn_eq]
      exact hp.isPrimePow.pow (by nlinarith)
    rw [hzero]
    exact mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg

/-- Dirichlet convolution identity `(cK ⍟ aK) n = aK n * log n` for every `n : ℕ`. -/
theorem sum_divisors_cK_mul_aK (n : ℕ) :
    ∑ d ∈ n.divisors, cK d * (aK (n / d) : ℝ) = (aK n : ℝ) * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  -- Step 1: For every nonzero ideal I, ∑_{J ∣ I} Λ_K(J) = log(absNorm I)
  have hideal_log : ∀ I : Ideal OK229, I ≠ ⊥ →
      ∑ p ∈ (idealsOfNorm (Ideal.absNorm I)).attach, (0 : ℝ) = 0 := fun _ _ => by simp
  -- Direct bijection between {(J, K) | absNorm J * absNorm K = n} and {(I, J) | absNorm I = n, J ∣ I}
  -- Actually even cleaner: for each I ∈ idealsOfNorm n, let fac(I) = {J | ∃ K, J * K = I} = image of pairs!
  let pairs : Finset (Ideal OK229 × Ideal OK229) :=
    n.divisors.biUnion fun d => (idealsOfNorm d) ×ˢ (idealsOfNorm (n / d))
  have hdisj : Set.PairwiseDisjoint (n.divisors : Set ℕ) (fun d => (idealsOfNorm d) ×ˢ (idealsOfNorm (n / d))) := by
    intro d1 _ d2 _ hne
    change Disjoint ((idealsOfNorm d1) ×ˢ (idealsOfNorm (n / d1))) ((idealsOfNorm d2) ×ˢ (idealsOfNorm (n / d2)))
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : Ideal.absNorm p.1 = d1 := mem_idealsOfNorm.mp (Finset.mem_product.mp hp1).1
    have h2 : Ideal.absNorm p.1 = d2 := mem_idealsOfNorm.mp (Finset.mem_product.mp hp2).1
    exact hne (h1.symm.trans h2)
  have hLHS : ∑ d ∈ n.divisors, cK d * (aK (n / d) : ℝ) =
      ∑ p ∈ pairs, vonMangoldtK_ideal p.1 := by
    dsimp [pairs]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_product, ← card_idealsOfNorm (n / d)]
    unfold cK
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hLHS]
  -- Fiber pairs by mul (p.1 * p.2) ∈ idealsOfNorm n!
  have hmaps : ∀ p ∈ pairs, p.1 * p.2 ∈ idealsOfNorm n := by
    intro p hp
    obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpd
    rw [mem_idealsOfNorm, map_mul, mem_idealsOfNorm.mp h1, mem_idealsOfNorm.mp h2]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := pairs) (t := idealsOfNorm n)
    (g := fun p => p.1 * p.2) hmaps (f := fun p => vonMangoldtK_ideal p.1)
  rw [← hfib]
  have hI_sum : ∀ I ∈ idealsOfNorm n,
      ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = I), vonMangoldtK_ideal p.1 = Real.log n := by
    intro I hI
    have hIn : Ideal.absNorm I = n := mem_idealsOfNorm.mp hI
    have hI_ne : I ≠ ⊥ := by intro h0; rw [h0, Ideal.absNorm_bot] at hIn; omega
    let e := idealEquivFinsupp K229 ⟨I, hI_ne⟩
    have he_eq : e.prod (fun v k => v.asIdeal ^ k) = I := by
      rw [← idealEquivFinsupp_symm_val K229 e]
      exact congrArg Subtype.val ((idealEquivFinsupp K229).symm_apply_apply ⟨I, hI_ne⟩)
    let goodP : Finset (Ideal OK229 × Ideal OK229) :=
      (pairs.filter (fun p => p.1 * p.2 = I)).filter (fun p =>
        ∃ v : IsDedekindDomain.HeightOneSpectrum OK229, ∃ m : ℕ, 1 ≤ m ∧ p.1 = v.asIdeal ^ m)
    have hfilt_eq : ∑ p ∈ pairs.filter (fun p => p.1 * p.2 = I), vonMangoldtK_ideal p.1 =
        ∑ p ∈ goodP, vonMangoldtK_ideal p.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not (pairs.filter (fun p => p.1 * p.2 = I))
        (fun p => ∃ v : IsDedekindDomain.HeightOneSpectrum OK229, ∃ m : ℕ, 1 ≤ m ∧ p.1 = v.asIdeal ^ m)]
      have hz : ∑ p ∈ (pairs.filter (fun p => p.1 * p.2 = I)).filter (fun p =>
          ¬ ∃ v : IsDedekindDomain.HeightOneSpectrum OK229, ∃ m : ℕ, 1 ≤ m ∧ p.1 = v.asIdeal ^ m),
          vonMangoldtK_ideal p.1 = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        unfold vonMangoldtK_ideal; simp [(Finset.mem_filter.mp hp).2]
      rw [hz, add_zero]
    rw [hfilt_eq]
    let idxSet : Finset (Σ _v : IsDedekindDomain.HeightOneSpectrum OK229, ℕ) :=
      e.support.sigma fun v => Finset.Icc 1 (e v)
    let toPair : (Σ _v : IsDedekindDomain.HeightOneSpectrum OK229, ℕ) → Ideal OK229 × Ideal OK229 :=
      fun s => (s.1.asIdeal ^ s.2, ((idealEquivFinsupp K229).symm (e - Finsupp.single s.1 s.2)).1)
    have hbij : ∑ p ∈ goodP, vonMangoldtK_ideal p.1 = ∑ s ∈ idxSet, Real.log (Ideal.absNorm s.1.asIdeal) := by
      refine (Finset.sum_bij (fun s _ => toPair s) ?_ ?_ ?_ ?_).symm
      · intro s hs
        obtain ⟨hv, hm⟩ := Finset.mem_sigma.mp hs
        obtain ⟨hm1, hme⟩ := Finset.mem_Icc.mp hm
        have hadd : Finsupp.single s.1 s.2 + (e - Finsupp.single s.1 s.2) = e := by
          ext w
          by_cases hw : w = s.1
          · subst hw; simp; omega
          · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
            rw [Finsupp.single_eq_of_ne hw]; simp
        have hmul_I : (toPair s).1 * (toPair s).2 = I := by
          dsimp [toPair]
          have hsymm_mul : ∀ e1 e2 : IsDedekindDomain.HeightOneSpectrum OK229 →₀ ℕ,
              ((idealEquivFinsupp K229).symm e1).1 * ((idealEquivFinsupp K229).symm e2).1 =
                ((idealEquivFinsupp K229).symm (e1 + e2)).1 := fun e1 e2 => by
            rw [idealEquivFinsupp_symm_val, idealEquivFinsupp_symm_val, idealEquivFinsupp_symm_val]
            exact (Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)).symm
          have h1 : (s.1.asIdeal ^ s.2) = ((idealEquivFinsupp K229).symm (Finsupp.single s.1 s.2)).1 :=
            (idealEquivFinsupp_symm_single K229 s.1 s.2).symm
          rw [h1, hsymm_mul, hadd, idealEquivFinsupp_symm_val, he_eq]
        have hmem_pairs : toPair s ∈ pairs := by
          refine Finset.mem_biUnion.mpr ⟨Ideal.absNorm (toPair s).1, ?_, ?_⟩
          · have hdvd : Ideal.absNorm (toPair s).1 ∣ n := by
              rw [← hIn, ← hmul_I, map_mul]; exact dvd_mul_right _ _
            exact Nat.mem_divisors.mpr ⟨hdvd, hn_pos.ne'⟩
          · refine Finset.mem_product.mpr ⟨mem_idealsOfNorm.mpr rfl, mem_idealsOfNorm.mpr ?_⟩
            have hprod_n : Ideal.absNorm (toPair s).1 * Ideal.absNorm (toPair s).2 = n := by
              rw [← map_mul, hmul_I, hIn]
            have hd_pos : 0 < Ideal.absNorm (toPair s).1 := by
              dsimp [toPair]; rw [map_pow]
              exact pow_pos (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne K229 s.1)) _
            exact Nat.eq_div_of_mul_eq_right hd_pos.ne' hprod_n
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem_pairs, hmul_I⟩, ⟨s.1, s.2, hm1, rfl⟩⟩
      · intro s1 hs1 s2 hs2 heq
        have h1 : s1.1.asIdeal ^ s1.2 = s2.1.asIdeal ^ s2.2 := congrArg Prod.fst heq
        have hne1 : s1.1.asIdeal ^ s1.2 ≠ ⊥ := pow_ne_zero _ s1.1.ne_bot
        have hsing : ∀ (v : IsDedekindDomain.HeightOneSpectrum OK229) (m : ℕ),
            idealEquivFinsupp K229 ⟨v.asIdeal ^ m, pow_ne_zero m v.ne_bot⟩ = Finsupp.single v m := fun v m => by
          have hs : (idealEquivFinsupp K229).symm (Finsupp.single v m) = ⟨v.asIdeal ^ m, pow_ne_zero m v.ne_bot⟩ := by
            apply Subtype.ext
            exact idealEquivFinsupp_symm_single K229 v m
          rw [← hs, Equiv.apply_symm_apply]
        have hf_eq : Finsupp.single s1.1 s1.2 = Finsupp.single s2.1 s2.2 := by
          rw [← hsing s1.1 s1.2, ← hsing s2.1 s2.2]
          exact congrArg (idealEquivFinsupp K229) (Subtype.ext h1)
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hs1).2).1
        have hv_eq : s1.1 = s2.1 := by
          by_contra hne
          have := congrArg (fun f => f s1.1) hf_eq
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
          omega
        rcases s1 with ⟨v1, m1⟩; rcases s2 with ⟨v2, m2⟩
        dsimp at hv_eq hf_eq
        subst hv_eq
        have hm_eq : m1 = m2 := by
          have := congrArg (fun f => f v1) hf_eq
          simpa using this
        subst hm_eq; rfl
      · intro p hp
        obtain ⟨hp_fib, ⟨v, m, hm1, hp1⟩⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_pairs, hpmul⟩ := Finset.mem_filter.mp hp_fib
        have hp1_ne : p.1 ≠ ⊥ := by rw [hp1]; exact pow_ne_zero m v.ne_bot
        have hp2_ne : p.2 ≠ ⊥ := by intro h0; apply hI_ne; rw [← hpmul, h0, Ideal.mul_bot]
        let e2 := idealEquivFinsupp K229 ⟨p.2, hp2_ne⟩
        have hadd : Finsupp.single v m + e2 = e := by
          apply (idealEquivFinsupp K229).symm.injective
          apply Subtype.ext
          rw [idealEquivFinsupp_symm_val, idealEquivFinsupp_symm_val,
            Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
            ← idealEquivFinsupp_symm_val, idealEquivFinsupp_symm_single, ← hp1, he_eq, ← hpmul]
          congr 1
          rw [← idealEquivFinsupp_symm_val]
          exact congrArg Subtype.val ((idealEquivFinsupp K229).symm_apply_apply ⟨p.2, hp2_ne⟩)
        have hme : m ≤ e v := by
          have := congrArg (fun f => f v) hadd
          simp at this; omega
        have he2 : e2 = e - Finsupp.single v m := by
          ext w
          have := congrArg (fun f => f w) hadd
          simp at this ⊢; omega
        have hv_ne0 : e v ≠ 0 := by omega
        refine ⟨⟨v, m⟩, Finset.mem_sigma.mpr ⟨Finsupp.mem_support_iff.mpr hv_ne0, Finset.mem_Icc.mpr ⟨hm1, hme⟩⟩, ?_⟩
        refine Prod.ext hp1.symm ?_
        dsimp [toPair]
        rw [← he2]
        exact congrArg Subtype.val ((idealEquivFinsupp K229).symm_apply_apply ⟨p.2, hp2_ne⟩)
      · intro s hs
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hs).2).1
        dsimp [toPair]
        exact (vonMangoldtK_ideal_pow s.1 hm1).symm
    rw [hbij, Finset.sum_sigma]
    have hlog_n : Real.log (n : ℝ) = ∑ v ∈ e.support, (e v : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
      have hn_prod : n = ∏ v ∈ e.support, (Ideal.absNorm v.asIdeal) ^ e v := by
        rw [← hIn, ← he_eq]
        unfold Finsupp.prod
        rw [map_prod]
        refine Finset.prod_congr rfl fun v _ => map_pow _ _ _
      rw [hn_prod, Nat.cast_prod,
        Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (by have := two_le_absNorm_heightOne K229 v; omega))]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    rw [hlog_n]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : e v + 1 - 1 = e v := by omega
    rw [this]
  rw [Finset.sum_congr rfl hI_sum, Finset.sum_const, nsmul_eq_mul, card_idealsOfNorm]

/-! ### Logarithmic derivative Dirichlet series on `Re s > 1` -/

theorem LSeriesSummable_cK_chi (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (cK n : ℂ) * chi n) s := by
  have hΛ : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  refine Summable.of_norm_bounded (hΛ.norm.mul_left 3) fun n => ?_
  cases n with
  | zero => simp [LSeries.term]
  | succ k =>
    simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, norm_div, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (cK_nonneg _), abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := cK_le_three_vonMangoldt (k + 1)
    have h2 := norm_dirichletChar_le_one chi (k + 1 : ZMod q)
    have hnum : cK (k + 1) * ‖chi ((k + 1 : ℕ) : ZMod q)‖ ≤ 3 * ArithmeticFunction.vonMangoldt (k + 1) := by
      calc cK (k + 1) * ‖chi ((k + 1 : ℕ) : ZMod q)‖ ≤ cK (k + 1) * 1 :=
            mul_le_mul_of_nonneg_left (by simpa using h2) (cK_nonneg _)
        _ = cK (k + 1) := mul_one _
        _ ≤ 3 * ArithmeticFunction.vonMangoldt (k + 1) := h1
    calc cK (k + 1) * ‖chi ((k + 1 : ℕ) : ZMod q)‖ / ‖((k + 1 : ℕ) : ℂ) ^ s‖
        ≤ (3 * ArithmeticFunction.vonMangoldt (k + 1)) / ‖((k + 1 : ℕ) : ℂ) ^ s‖ :=
          div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ = 3 * (ArithmeticFunction.vonMangoldt (k + 1) / ‖((k + 1 : ℕ) : ℂ) ^ s‖) := by ring

/-- Logarithmic derivative of `LSeries (aK_chi q chi)` on `Re s > 1`. -/
theorem neg_deriv_LSeries_aK_chi_div {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    -deriv (LSeries (aK_chi q chi)) s / LSeries (aK_chi q chi) s =
      LSeries (fun n => (cK n : ℂ) * chi n) s := by
  have h1 := LSeriesSummable_cK_chi q chi hs
  have h2 := LSeriesSummable_aK_chi q chi hs
  have hconv : LSeries.convolution (fun n => (cK n : ℂ) * chi n) (aK_chi q chi) =
      fun n => (aK_chi q chi n) * (Complex.log n) := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [LSeries.convolution_def]
    · rw [LSeries.convolution_def]
      change ∑ p ∈ n.divisorsAntidiagonal, ((cK p.1 : ℂ) * chi p.1) * ((aK p.2 : ℂ) * chi p.2) = _
      have hchi_mul : ∀ p ∈ n.divisorsAntidiagonal,
          ((cK p.1 : ℂ) * chi p.1) * ((aK p.2 : ℂ) * chi p.2) =
            (((cK p.1 * (aK p.2 : ℝ) : ℝ) : ℂ)) * chi n := by
        intro p hp
        have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hc : chi (p.1 : ZMod q) * chi (p.2 : ZMod q) = chi (n : ZMod q) := by
          rw [← map_mul, ← Nat.cast_mul, hmul]
        push_cast
        linear_combination ((cK p.1 : ℂ) * (aK p.2 : ℂ)) * hc
      rw [Finset.sum_congr rfl hchi_mul, ← Finset.sum_mul]
      have hdiv_sum : ∑ p ∈ n.divisorsAntidiagonal, (cK p.1 * (aK p.2 : ℝ)) =
          ∑ d ∈ n.divisors, cK d * (aK (n / d) : ℝ) := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp; exact Nat.fst_mem_divisors_of_mem_antidiagonal hp
        · intro p1 hp1 p2 hp2 h1
          have hm1 := (Nat.mem_divisorsAntidiagonal.mp hp1).1
          have hm2 := (Nat.mem_divisorsAntidiagonal.mp hp2).1
          have hp1_pos : 0 < p1.1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hm1; omega)
          exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hp1_pos (hm1.trans (h1 ▸ hm2.symm)))
        · intro d hd
          refine ⟨(d, n / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hn_pos.ne'⟩, rfl⟩
        · intro p hp
          have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hm; omega)
          congr 2; exact congrArg aK (Nat.eq_div_of_mul_eq_right hp1_pos.ne' hm)
      rw [← Complex.ofReal_sum, hdiv_sum, sum_divisors_cK_mul_aK n]
      have hlogC : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
      dsimp [aK_chi]
      rw [hlogC]; push_cast; ring
  have hmul := LSeries_convolution' h1 h2
  rw [hconv] at hmul
  have habsc : LSeries.abscissaOfAbsConv (aK_chi q chi) < (s.re : EReal) := by
    have hle : LSeries.abscissaOfAbsConv (aK_chi q chi) ≤ (1 : ℝ) :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
        LSeriesSummable_aK_chi q chi (by simpa using hy)
    exact lt_of_le_of_lt hle (by exact_mod_cast hs)
  have hder : deriv (LSeries (aK_chi q chi)) s = -LSeries (fun n => aK_chi q chi n * Complex.log n) s := by
    have h := LSeries_deriv habsc
    rw [h]
    congr 1
    unfold LSeries
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, LSeries.logMul]
      ring
  have hne := LSeries_aK_chi_ne_zero chi hs
  rw [hder, neg_neg, hmul, mul_div_cancel_right₀ _ hne]

/-- Logarithmic derivative of `LSeries (aRat_chi q chi)` on `Re s > 1`. -/
theorem neg_deriv_LSeries_aRat_chi_div {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    -deriv (LSeries (aRat_chi q chi)) s / LSeries (aRat_chi q chi) s =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * chi n) s := by
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq chi hs
  have hL : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * chi n) s =
      LSeries (fun n => chi n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    unfold LSeries
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte]
      ring
  have hA : LSeries (aRat_chi q chi) = LSeries (fun n => chi n) := rfl
  rw [hL, hA]
  exact h.symm

end

end AlpogeCubic229

