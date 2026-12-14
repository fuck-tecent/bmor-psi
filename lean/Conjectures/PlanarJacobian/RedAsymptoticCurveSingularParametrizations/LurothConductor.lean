import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Conjectures.PlanarJacobian.RedAsymptoticCurveSingularParametrizations.DicriticalChau

/-!
# Polynomial Luroth Theorem and Euler-Dedekind Conductor for Smooth Parametric Curves

This module proves that if an irreducible complex plane curve `H(u, v) = 0` is smooth and
admits a polynomial parametrization `(f, g)` with `deg f > 0, deg g > 0`, then after factoring
out a common polynomial `h` via Luroth theorem we obtain a birational polynomial
parametrization `(f₀, g₀)` which is actually an epimorphism `ℂ[f₀, g₀] = ℂ[t]`, i.e., there
exists `R : A` with `eval₂Hom Polynomial.C ![f₀, g₀] R = Polynomial.X`.
-/

noncomputable section

namespace AsymCurve

open MvPolynomial

/-! ### Part 1: Polynomial Luroth Theorem -/

private lemma ratFunc_algebraMap_C (c : ℂ) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) = algebraMap ℂ (RatFunc ℂ) c :=
  (IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ) c).symm

private lemma poly_surj_of_pos_deg {h : Polynomial ℂ} (hh : 0 < h.natDegree) (r : ℂ) :
    ∃ z : ℂ, h.eval z = r := by
  have hd : (h - Polynomial.C r).natDegree = h.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hh)
  have hne : h - Polynomial.C r ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (h - Polynomial.C r) (by
    rw [Polynomial.degree_eq_natDegree hne, hd]; exact_mod_cast (show h.natDegree ≠ 0 by omega))
  exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩

private lemma poly_comp_injective {h : Polynomial ℂ} (hh : 0 < h.natDegree) :
    Function.Injective (fun p : Polynomial ℂ => p.comp h) := by
  intro p₁ p₂ heq
  apply Polynomial.funext
  intro r
  obtain ⟨z, rfl⟩ := poly_surj_of_pos_deg hh r
  have := congrArg (Polynomial.eval z) heq
  simpa [Polynomial.eval_comp] using this

private lemma poly_comp_ne_zero {p h : Polynomial ℂ} (hp : p ≠ 0) (hh : 0 < h.natDegree) :
    p.comp h ≠ 0 := fun h0 =>
  hp (poly_comp_injective hh (by change p.comp h = (0 : Polynomial ℂ).comp h; rw [h0, Polynomial.zero_comp]))

private noncomputable def homogPoly (p a b : Polynomial ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (p.coeff i) * a ^ i * b ^ (N - i)

private lemma homogPoly_algebraMap (p a b : Polynomial ℂ) (N : ℕ) (hb : b ≠ 0) (hpN : p.natDegree ≤ N) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (homogPoly p a b N) =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) b) ^ N *
        Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) a /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) b) p := by
  set ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hιb : ι b ≠ 0 := RatFunc.algebraMap_ne_zero hb
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hpN), Finset.mul_sum]
  unfold homogPoly
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, ι, ratFunc_algebraMap_C, div_pow, Algebra.smul_def]
  have hpow : algebraMap (Polynomial ℂ) (RatFunc ℂ) b ^ N =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) b ^ i * algebraMap (Polynomial ℂ) (RatFunc ℂ) b ^ (N - i) := by
    rw [← pow_add, Nat.add_sub_of_le hiN]
  rw [hpow]
  have hbi : algebraMap (Polynomial ℂ) (RatFunc ℂ) b ^ i ≠ 0 := pow_ne_zero i hιb
  field_simp [hbi]

private lemma eval_homogPoly (p a b : Polynomial ℂ) (N : ℕ) (z : ℂ) :
    (homogPoly p a b N).eval z =
      ∑ i ∈ Finset.range (N + 1), p.coeff i * (a.eval z) ^ i * (b.eval z) ^ (N - i) := by
  unfold homogPoly
  have hsum : ∀ s : Finset ℕ,
      (∑ i ∈ s, Polynomial.C (p.coeff i) * a ^ i * b ^ (N - i)).eval z =
        ∑ i ∈ s, p.coeff i * (a.eval z) ^ i * (b.eval z) ^ (N - i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, Polynomial.eval_add, ih,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_pow]
  exact hsum _

private lemma homogPoly_eval_ratio (p a b : Polynomial ℂ) (N : ℕ) (hpN : p.natDegree ≤ N)
    {z α : ℂ} (hz : a.eval z = α * b.eval z) :
    (homogPoly p a b N).eval z = (b.eval z) ^ N * p.eval α := by
  rw [eval_homogPoly, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hpN), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hz, mul_pow]
  have hpow : b.eval z ^ N = b.eval z ^ i * b.eval z ^ (N - i) := by
    rw [← pow_add, Nat.add_sub_of_le hiN]
  rw [hpow]; ring

private lemma not_common_root_of_isCoprime {a b : Polynomial ℂ} (hcop : IsCoprime a b) (z : ℂ) :
    a.eval z ≠ 0 ∨ b.eval z ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨s, t, hst⟩ := hcop
  have := congrArg (Polynomial.eval z) hst
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, h.1, h.2,
    mul_zero, add_zero] at this
  exact zero_ne_one this

private lemma exists_poly_generator_of_adjoin {f g : Polynomial ℂ} (hf : 0 < f.natDegree) :
    let ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
    let E : IntermediateField ℂ (RatFunc ℂ) := IntermediateField.adjoin ℂ {ι f, ι g}
    ∃ h : Polynomial ℂ, 0 < h.natDegree ∧ E = IntermediateField.adjoin ℂ {ι h} := by
  intro ι E
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    have hmem : ι f ∈ (⊥ : IntermediateField ℂ (RatFunc ℂ)) := by
      rw [← hbot]
      exact IntermediateField.subset_adjoin ℂ _ (by simp)
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    have hCf : Polynomial.C c = f := RatFunc.algebraMap_injective ℂ (by
      rw [ratFunc_algebraMap_C]; exact hc)
    rw [← hCf, Polynomial.natDegree_C] at hf
    omega
  set u : RatFunc ℂ := RatFunc.Luroth.generator E
  have hu_spec : u ∉ (algebraMap ℂ (RatFunc ℂ)).range := RatFunc.Luroth.generator_spec hE_ne
  have hu_tr : Transcendental ℂ u := RatFunc.Luroth.transcendental_generator hE_ne
  have hE_eq : E = IntermediateField.adjoin ℂ {u} := RatFunc.Luroth.eq_adjoin_generator
  have hf_mem : ι f ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  set r : RatFunc ℂ := (RatFunc.Luroth.algEquiv hE_ne).symm ⟨ι f, hf_mem⟩
  have hrf : Polynomial.aeval u r.num / Polynomial.aeval u r.denom = ι f := by
    have h1 : (RatFunc.Luroth.algEquiv hE_ne r : RatFunc ℂ) = ι f := by
      have := (RatFunc.Luroth.algEquiv hE_ne).apply_symm_apply ⟨ι f, hf_mem⟩
      exact congrArg Subtype.val this
    rw [← h1, RatFunc.Luroth.algEquiv_apply hE_ne r]
  set p : Polynomial ℂ := r.num
  set q : Polynomial ℂ := r.denom
  have hcop_pq : IsCoprime p q := r.isCoprime_num_denom
  have hq_ne : q ≠ 0 := r.denom_ne_zero
  have haeval_q_ne : Polynomial.aeval u q ≠ 0 := fun h0 => hu_tr ⟨q, hq_ne, h0⟩
  have hrf_mul : ι f * Polynomial.aeval u q = Polynomial.aeval u p := by
    rw [← hrf, div_mul_cancel₀ _ haeval_q_ne]
  set a : Polynomial ℂ := u.num
  set b : Polynomial ℂ := u.denom
  have hcop_ab : IsCoprime a b := u.isCoprime_num_denom
  have hb_ne : b ≠ 0 := u.denom_ne_zero
  have hu_eq : ι a / ι b = u := u.num_div_denom
  set N : ℕ := max p.natDegree q.natDegree
  have hN_pos : 0 < N := by
    by_contra h0
    have hp0 : p.natDegree = 0 := by omega
    have hq0 : q.natDegree = 0 := by omega
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
    have hqc : q.coeff 0 ≠ 0 := fun hc => hq_ne (by rw [hqC, hc, map_zero])
    have hfc : ι f = algebraMap ℂ (RatFunc ℂ) (p.coeff 0 / q.coeff 0) := by
      rw [← hrf]
      conv_lhs => rw [hpC, hqC]
      rw [Polynomial.aeval_C, Polynomial.aeval_C, map_div₀]
    have hCf : f = Polynomial.C (p.coeff 0 / q.coeff 0) := RatFunc.algebraMap_injective ℂ (by
      rw [ratFunc_algebraMap_C]; exact hfc)
    rw [hCf, Polynomial.natDegree_C] at hf; omega
  have hhom_eq : f * homogPoly q a b N = homogPoly p a b N := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul, homogPoly_algebraMap q a b N hb_ne (le_max_right _ _),
      homogPoly_algebraMap p a b N hb_ne (le_max_left _ _), hu_eq]
    calc ι f * (ι b ^ N * Polynomial.aeval u q)
        = ι b ^ N * (ι f * Polynomial.aeval u q) := by ring
      _ = ι b ^ N * Polynomial.aeval u p := by rw [hrf_mul]
  by_cases hqdeg : q.natDegree = 0
  · have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
    have hqc : q.coeff 0 ≠ 0 := fun hc => hq_ne (by rw [hqC, hc, map_zero])
    have hb_deg0 : b.natDegree = 0 := by
      by_contra hbpos
      obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root b (by
        rw [Polynomial.degree_eq_natDegree hb_ne]; exact_mod_cast hbpos)
      have hQ0 : (homogPoly q a b N).eval z₀ = 0 := by
        rw [eval_homogPoly]
        apply Finset.sum_eq_zero
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0; rw [Nat.sub_zero, hz₀, zero_pow (by omega : N ≠ 0), mul_zero]
        · have hqi : q.coeff i = 0 := by rw [hqC, Polynomial.coeff_C, if_neg hi0]
          rw [hqi, zero_mul, zero_mul]
      have hP0 : (homogPoly p a b N).eval z₀ = 0 := by
        rw [← hhom_eq, Polynomial.eval_mul, hQ0, mul_zero]
      have hPN : (homogPoly p a b N).eval z₀ = p.coeff N * (a.eval z₀) ^ N := by
        rw [eval_homogPoly, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hsum0 : ∑ i ∈ Finset.range N,
            p.coeff i * (a.eval z₀) ^ i * (b.eval z₀) ^ (N - i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hiN : i < N := Finset.mem_range.mp hi
          rw [hz₀, zero_pow (by omega : N - i ≠ 0), mul_zero]
        rw [hsum0, zero_add]
      have hpN : p.natDegree = N := by omega
      have hpcN : p.coeff N ≠ 0 := by
        rw [← hpN]; exact Polynomial.leadingCoeff_ne_zero.mpr (fun hp0 => by
          rw [hp0, Polynomial.natDegree_zero] at hpN; omega)
      rw [hPN] at hP0
      have ha0 : a.eval z₀ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hP0).resolve_left hpcN)
      rcases not_common_root_of_isCoprime hcop_ab z₀ with h1 | h2
      · exact h1 ha0
      · exact h2 hz₀
    have hbC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb_deg0
    have hbc : b.coeff 0 ≠ 0 := fun hc => hb_ne (by rw [hbC, hc, map_zero])
    have ha_pos : 0 < a.natDegree := by
      by_contra h0
      have ha0 : a.natDegree = 0 := by omega
      have haC : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0
      apply hu_spec
      refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
      rw [← hu_eq, map_div₀]
      conv_rhs => rw [haC, hbC]
      dsimp only [ι]; rw [ratFunc_algebraMap_C, ratFunc_algebraMap_C]
    have hιb : ι b = algebraMap ℂ (RatFunc ℂ) (b.coeff 0) := by
      dsimp only [ι]; conv_lhs => rw [hbC]
      exact ratFunc_algebraMap_C (b.coeff 0)
    refine ⟨a, ha_pos, ?_⟩
    rw [hE_eq]
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff, ← hu_eq, hιb]
      exact div_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _))
        (IntermediateField.algebraMap_mem _ _)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have ha_eq : ι a = u * algebraMap ℂ (RatFunc ℂ) (b.coeff 0) := by
        rw [← hu_eq, hιb, div_mul_cancel₀ _ (by simpa using hbc)]
      rw [ha_eq]
      exact mul_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _))
        (IntermediateField.algebraMap_mem _ _)
  · obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q (by
      rw [Polynomial.degree_eq_natDegree hq_ne]; exact_mod_cast hqdeg)
    set w : Polynomial ℂ := a - Polynomial.C α * b
    have hw_deg0 : w.natDegree = 0 := by
      by_contra hwpos
      have hw_ne : w ≠ 0 := fun h0 => hwpos (by rw [h0, Polynomial.natDegree_zero])
      obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root w (by
        rw [Polynomial.degree_eq_natDegree hw_ne]; exact_mod_cast hwpos)
      have hab_z₀ : a.eval z₀ = α * b.eval z₀ := by
        have h1 : (a - Polynomial.C α * b).eval z₀ = 0 := hz₀
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero] at h1
        exact h1
      have hb_z₀ : b.eval z₀ ≠ 0 := fun hb0 => by
        have ha0 : a.eval z₀ = 0 := by rw [hab_z₀, hb0, mul_zero]
        rcases not_common_root_of_isCoprime hcop_ab z₀ with h1 | h2
        · exact h1 ha0
        · exact h2 hb0
      have hQ0 : (homogPoly q a b N).eval z₀ = 0 := by
        rw [homogPoly_eval_ratio q a b N (le_max_right _ _) hab_z₀, hα, mul_zero]
      have hP0 : (homogPoly p a b N).eval z₀ = 0 := by
        rw [← hhom_eq, Polynomial.eval_mul, hQ0, mul_zero]
      rw [homogPoly_eval_ratio p a b N (le_max_left _ _) hab_z₀] at hP0
      have hpα : p.eval α = 0 := (mul_eq_zero.mp hP0).resolve_left (pow_ne_zero N hb_z₀)
      rcases not_common_root_of_isCoprime hcop_pq α with h1 | h2
      · exact h1 hpα
      · exact h2 hα
    set c : ℂ := w.coeff 0
    have hwC : a - Polynomial.C α * b = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hw_deg0
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hab : a = Polynomial.C α * b := sub_eq_zero.mp (by rw [hwC, hc0, map_zero])
      apply hu_spec
      refine ⟨α, ?_⟩
      rw [← hu_eq, hab, map_mul, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hb_ne)]
      exact (ratFunc_algebraMap_C α).symm
    have hb_pos : 0 < b.natDegree := by
      by_contra h0
      have hb0 : b.natDegree = 0 := by omega
      set b0 : ℂ := b.coeff 0
      have hbC : b = Polynomial.C b0 := Polynomial.eq_C_of_natDegree_eq_zero hb0
      have hbc : b0 ≠ 0 := fun hc => hb_ne (by rw [hbC, hc, map_zero])
      have haC : a = Polynomial.C (α * b0 + c) := by
        have h1 : a = Polynomial.C α * b + Polynomial.C c := by linear_combination hwC
        rw [h1, hbC, ← map_mul, ← map_add]
      apply hu_spec
      refine ⟨(α * b0 + c) / b0, ?_⟩
      rw [← hu_eq, map_div₀]
      conv_rhs => rw [haC, hbC]
      dsimp only [ι]; rw [ratFunc_algebraMap_C, ratFunc_algebraMap_C]
    have hu_mob : u = algebraMap ℂ (RatFunc ℂ) α + algebraMap ℂ (RatFunc ℂ) c / ι b := by
      have ha_eq : a = Polynomial.C α * b + Polynomial.C c := by linear_combination hwC
      have hιb_ne : ι b ≠ 0 := RatFunc.algebraMap_ne_zero hb_ne
      rw [← hu_eq]
      conv_lhs => rw [ha_eq]
      rw [map_add, map_mul, add_div, mul_div_cancel_right₀ _ hιb_ne]
      dsimp only [ι]; rw [ratFunc_algebraMap_C, ratFunc_algebraMap_C]
    refine ⟨b, hb_pos, ?_⟩
    rw [hE_eq]
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff, hu_mob]
      exact add_mem (IntermediateField.algebraMap_mem _ _)
        (div_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)))
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hsub_ne : u - algebraMap ℂ (RatFunc ℂ) α ≠ 0 := fun h0 =>
        hu_spec ⟨α, (sub_eq_zero.mp h0).symm⟩
      have hb_eq : ι b = algebraMap ℂ (RatFunc ℂ) c / (u - algebraMap ℂ (RatFunc ℂ) α) := by
        have h1 : u - algebraMap ℂ (RatFunc ℂ) α = algebraMap ℂ (RatFunc ℂ) c / ι b := by
          rw [hu_mob, add_sub_cancel_left]
        rw [h1, div_div_cancel₀ (by simpa using hc_ne)]
      rw [hb_eq]
      exact div_mem (IntermediateField.algebraMap_mem _ _)
        (sub_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _))
          (IntermediateField.algebraMap_mem _ _))

private lemma mem_adjoin_eq_ratio_comp {F h : Polynomial ℂ} (hh : 0 < h.natDegree)
    (hmem : algebraMap (Polynomial ℂ) (RatFunc ℂ) F ∈
      IntermediateField.adjoin ℂ {algebraMap (Polynomial ℂ) (RatFunc ℂ) h}) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      algebraMap (Polynomial ℂ) (RatFunc ℂ) F =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.comp h) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.comp h) := by
  set ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  let K_h : IntermediateField ℂ (RatFunc ℂ) :=
    { carrier := {z | ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ z = ι (P.comp h) / ι (Q.comp h)}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp [ι]⟩
      , add_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        have h1 : ι (Q₁.comp h) ≠ 0 := RatFunc.algebraMap_ne_zero (poly_comp_ne_zero hQ₁ hh)
        have h2 : ι (Q₂.comp h) ≠ 0 := RatFunc.algebraMap_ne_zero (poly_comp_ne_zero hQ₂ hh)
        simp only [Polynomial.add_comp, Polynomial.mul_comp, map_add, map_mul]
        rw [div_add_div _ _ h1 h2]; ring
      mul_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        exact ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, by
          simp only [Polynomial.mul_comp, map_mul, div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        by_cases hP : P = 0
        · subst hP; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨Q, P, hP, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin ℂ {ι h} ≤ K_h := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  exact hle hmem

private lemma poly_comp_of_mul_eq {F P Q h : Polynomial ℂ} (hh : 0 < h.natDegree)
    (hQ : Q ≠ 0) (hFQ : F * Q.comp h = P.comp h) :
    ∃ F₀ : Polynomial ℂ, F = F₀.comp h := by
  obtain ⟨d, hd_eq⟩ := IsPrincipalIdealRing.principal (Ideal.span ({P, Q} : Set (Polynomial ℂ)))
  rw [Ideal.submodule_span_eq] at hd_eq
  have hd_dvd_P : d ∣ P := Ideal.mem_span_singleton.mp (by
    rw [← hd_eq]; exact Ideal.subset_span (Set.mem_insert P {Q}))
  have hd_dvd_Q : d ∣ Q := Ideal.mem_span_singleton.mp (by
    rw [← hd_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem P (Set.mem_singleton Q)))
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (by
    rw [hd_eq]; exact Ideal.subset_span (Set.mem_singleton d))
  have hd_ne : d ≠ 0 := fun h0 => hQ (zero_dvd_iff.mp (h0 ▸ hd_dvd_Q))
  obtain ⟨P', hP'⟩ := hd_dvd_P
  obtain ⟨Q', hQ'⟩ := hd_dvd_Q
  have hQ'_ne : Q' ≠ 0 := fun h0 => hQ (by rw [hQ', h0, mul_zero])
  have hcop : IsCoprime P' Q' := by
    refine ⟨a, b, ?_⟩
    apply mul_left_cancel₀ hd_ne
    rw [mul_add, mul_left_comm d a P', ← hP', mul_left_comm d b Q', ← hQ', hab, mul_one]
  have hFQ' : F * Q'.comp h = P'.comp h := by
    rw [hP', hQ', Polynomial.mul_comp, Polynomial.mul_comp] at hFQ
    have hd_comp_ne : d.comp h ≠ 0 := poly_comp_ne_zero hd_ne hh
    apply mul_left_cancel₀ hd_comp_ne
    rw [mul_left_comm, hFQ]
  have hQ'_deg0 : Q'.natDegree = 0 := by
    by_contra hpos
    have hdeg_ne : Q'.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hQ'_ne]
      intro h0
      exact hpos (by exact_mod_cast h0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q' hdeg_ne
    obtain ⟨z₀, hz₀⟩ := poly_surj_of_pos_deg hh r
    have hQr0 : Q'.eval r = 0 := Polynomial.IsRoot.def.mp hr
    have hev := congrArg (Polynomial.eval z₀) hFQ'
    rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_comp, hz₀, hQr0, mul_zero] at hev
    rcases not_common_root_of_isCoprime hcop r with h1 | h2
    · exact h1 hev.symm
    · exact h2 hQr0
  set q0 : ℂ := Q'.coeff 0
  have hQ'C : Q' = Polynomial.C q0 := Polynomial.eq_C_of_natDegree_eq_zero hQ'_deg0
  have hq0 : q0 ≠ 0 := fun hc => hQ'_ne (by rw [hQ'C, hc, map_zero])
  refine ⟨Polynomial.C q0⁻¹ * P', ?_⟩
  rw [Polynomial.mul_comp, Polynomial.C_comp, ← hFQ', hQ'C, Polynomial.C_comp,
    ← mul_assoc, mul_comm (Polynomial.C q0⁻¹) F, mul_assoc, ← map_mul,
    inv_mul_cancel₀ hq0, map_one, mul_one]

private lemma poly_comp_of_mem_adjoin {F h : Polynomial ℂ} (hh : 0 < h.natDegree)
    (hmem : algebraMap (Polynomial ℂ) (RatFunc ℂ) F ∈
      IntermediateField.adjoin ℂ {algebraMap (Polynomial ℂ) (RatFunc ℂ) h}) :
    ∃ F₀ : Polynomial ℂ, F = F₀.comp h := by
  obtain ⟨P, Q, hQ, hPQ⟩ := mem_adjoin_eq_ratio_comp hh hmem
  have hFQ : F * Q.comp h = P.comp h := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul, hPQ, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (poly_comp_ne_zero hQ hh))]
  exact poly_comp_of_mul_eq hh hQ hFQ

theorem poly_luroth {f g : Polynomial ℂ} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) :
    ∃ (f₀ g₀ h : Polynomial ℂ) (P_num P_den : A),
      0 < h.natDegree ∧
      f = f₀.comp h ∧ g = g₀.comp h ∧
      0 < f₀.natDegree ∧ 0 < g₀.natDegree ∧
      eval₂Hom Polynomial.C ![f₀, g₀] P_den ≠ 0 ∧
      eval₂Hom Polynomial.C ![f₀, g₀] P_num =
        Polynomial.X * eval₂Hom Polynomial.C ![f₀, g₀] P_den := by
  set ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  set E : IntermediateField ℂ (RatFunc ℂ) := IntermediateField.adjoin ℂ {ι f, ι g}
  obtain ⟨h, hh, hE_eq⟩ := exists_poly_generator_of_adjoin (f := f) (g := g) hf
  change E = IntermediateField.adjoin ℂ {ι h} at hE_eq
  have hf_mem : ι f ∈ IntermediateField.adjoin ℂ {ι h} := by
    rw [← hE_eq]; exact IntermediateField.subset_adjoin ℂ _ (by simp)
  have hg_mem : ι g ∈ IntermediateField.adjoin ℂ {ι h} := by
    rw [← hE_eq]; exact IntermediateField.subset_adjoin ℂ _ (by simp)
  obtain ⟨f₀, hf₀⟩ := poly_comp_of_mem_adjoin hh hf_mem
  obtain ⟨g₀, hg₀⟩ := poly_comp_of_mem_adjoin hh hg_mem
  have hf₀_pos : 0 < f₀.natDegree := by
    rw [hf₀, Polynomial.natDegree_comp] at hf; exact Nat.pos_of_mul_pos_right hf
  have hg₀_pos : 0 < g₀.natDegree := by
    rw [hg₀, Polynomial.natDegree_comp] at hg; exact Nat.pos_of_mul_pos_right hg
  let φ : A →+* Polynomial ℂ := eval₂Hom Polynomial.C ![f, g]
  let φ₀ : A →+* Polynomial ℂ := eval₂Hom Polynomial.C ![f₀, g₀]
  have hφ_comp : ∀ P : A, φ P = (φ₀ P).comp h := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [φ, φ₀]
    | add p q hp hq => simp [map_add, hp, hq, Polynomial.add_comp]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Polynomial.mul_comp, hp]
      congr 1
      fin_cases i
      · simp [φ, φ₀, hf₀]
      · simp [φ, φ₀, hg₀]
  let K_fg : IntermediateField ℂ (RatFunc ℂ) :=
    { carrier := {z | ∃ A₁ A₂ : A, φ A₂ ≠ 0 ∧ z = ι (φ A₁) / ι (φ A₂)}
      zero_mem' := ⟨0, 1, by simp [φ], by simp⟩
      one_mem' := ⟨1, 1, by simp [φ], by simp⟩
      algebraMap_mem' := fun c => ⟨C c, 1, by simp [φ], by
        simp [φ, ι]⟩
      , add_mem' := by
        rintro _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
        refine ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, by rw [map_mul]; exact mul_ne_zero hB₁ hB₂, ?_⟩
        simp only [map_add, map_mul]
        rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hB₁) (RatFunc.algebraMap_ne_zero hB₂)]; ring
      mul_mem' := by
        rintro _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
        exact ⟨A₁ * A₂, B₁ * B₂, by rw [map_mul]; exact mul_ne_zero hB₁ hB₂, by
          simp only [map_mul, div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨A₁, B₁, hB₁, rfl⟩
        by_cases hA₁ : φ A₁ = 0
        · exact ⟨0, 1, by simp [φ], by simp [hA₁]⟩
        · exact ⟨B₁, A₁, hA₁, by rw [inv_div]⟩ }
  have hE_le : E ≤ K_fg := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact ⟨X 0, 1, by simp [φ], by simp [φ]⟩
    · exact ⟨X 1, 1, by simp [φ], by simp [φ]⟩
  have hh_mem : ι h ∈ E := by
    rw [hE_eq]; exact IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  obtain ⟨P_num, P_den, hden_ne, hnum_eq⟩ := hE_le hh_mem
  have hφ_eq : φ P_num = h * φ P_den := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul, hnum_eq, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hden_ne)]
  have hφ₀_den_ne : φ₀ P_den ≠ 0 := fun h0 => hden_ne (by rw [hφ_comp, h0, Polynomial.zero_comp])
  have hφ₀_eq : φ₀ P_num = Polynomial.X * φ₀ P_den := by
    apply poly_comp_injective hh
    change (φ₀ P_num).comp h = (Polynomial.X * φ₀ P_den).comp h
    rw [← hφ_comp, Polynomial.mul_comp, Polynomial.X_comp, ← hφ_comp, hφ_eq]
  exact ⟨f₀, g₀, h, P_num, P_den, hh, hf₀, hg₀, hf₀_pos, hg₀_pos, hφ₀_den_ne, hφ₀_eq⟩

/-! ### Part 2: Monic Resultant `H₀` Associate to `H` -/

private lemma evalX_pderiv_one (u₀ : ℂ) (P : A) :
    evalX u₀ (pderiv 1 P) = (evalX u₀ P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalX]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    fin_cases i
    · simp [evalX, pderiv_X]; ring
    · simp [evalX, pderiv_X]; ring

private lemma toPolyY_pderiv_one (P : A) :
    toPolyY (pderiv 1 P) = (toPolyY P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [toPolyY]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    fin_cases i
    · simp [toPolyY, pderiv_X]; ring
    · simp [toPolyY, pderiv_X]; ring

private lemma pderiv_one_rename_swap (P : A) :
    pderiv 1 (rename (Equiv.swap (0 : Fin 2) 1) P) =
      rename (Equiv.swap (0 : Fin 2) 1) (pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    fin_cases i
    · simp [pderiv_X]
    · simp [pderiv_X]

noncomputable def curveResultant (f₀ g₀ : Polynomial ℂ) : A :=
  let d := f₀.natDegree
  let e := g₀.natDegree
  let fA : Polynomial A := f₀.map MvPolynomial.C - Polynomial.C (X 0)
  let gA : Polynomial A := g₀.map MvPolynomial.C - Polynomial.C (X 1)
  C ((-1 : ℂ) ^ d * (f₀.leadingCoeff ^ e)⁻¹) * fA.resultant gA d e

lemma evalX_curveResultant {f₀ g₀ : Polynomial ℂ} (hf : 0 < f₀.natDegree) (hg : 0 < g₀.natDegree)
    (u₀ : ℂ) :
    evalX u₀ (curveResultant f₀ g₀) =
      ((f₀ - Polynomial.C u₀).roots.map fun r => Polynomial.X - Polynomial.C (g₀.eval r)).prod := by
  set d := f₀.natDegree
  set e := g₀.natDegree
  set cf := f₀.leadingCoeff
  have hf_ne : f₀ ≠ 0 := fun h0 => by
    dsimp only [d] at hf; rw [h0, Polynomial.natDegree_zero] at hf; omega
  have hcf_ne : cf ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  set fu : Polynomial ℂ := f₀ - Polynomial.C u₀
  have hfu_deg : fu.natDegree = d :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf)
  have hfu_lc : fu.leadingCoeff = cf := by
    rw [Polynomial.leadingCoeff, hfu_deg, Polynomial.coeff_sub, Polynomial.coeff_C,
      if_neg (by omega : d ≠ 0), sub_zero, ← Polynomial.leadingCoeff]
  have hfu_sp : fu.Splits := IsAlgClosed.splits fu
  have hfu_card : fu.roots.card = d := by rw [← hfu_sp.natDegree_eq_card_roots, hfu_deg]
  have hcomp : (evalX u₀).comp (MvPolynomial.C : ℂ →+* A) = Polynomial.C := by
    ext c; simp [evalX]
  have hX0 : evalX u₀ (X 0) = Polynomial.C u₀ := by simp [evalX]
  have hX1 : evalX u₀ (X 1) = Polynomial.X := by simp [evalX]
  have hmap_f : (f₀.map (MvPolynomial.C : ℂ →+* A) - Polynomial.C (X 0)).map (evalX u₀) =
      fu.map Polynomial.C := by
    rw [Polynomial.map_sub, Polynomial.map_map, hcomp, Polynomial.map_C, hX0]
    dsimp only [fu]; rw [Polynomial.map_sub, Polynomial.map_C]
  have hmap_g : (g₀.map (MvPolynomial.C : ℂ →+* A) - Polynomial.C (X 1)).map (evalX u₀) =
      g₀.map Polynomial.C - Polynomial.C Polynomial.X := by
    rw [Polynomial.map_sub, Polynomial.map_map, hcomp, Polynomial.map_C, hX1]
  unfold curveResultant
  dsimp only
  have hC_ev : evalX u₀ (C ((-1 : ℂ) ^ d * (cf ^ e)⁻¹)) = Polynomial.C ((-1 : ℂ) ^ d * (cf ^ e)⁻¹) := by
    simp [evalX]
  rw [map_mul, hC_ev, ← Polynomial.resultant_map_map, hmap_f, hmap_g]
  set F := fu.map (Polynomial.C : ℂ →+* Polynomial ℂ)
  set G := g₀.map (Polynomial.C : ℂ →+* Polynomial ℂ) - Polynomial.C Polynomial.X
  have hF_deg : F.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hfu_deg]
  have hF_lc : F.leadingCoeff = Polynomial.C cf := by
    rw [Polynomial.leadingCoeff_map_of_injective Polynomial.C_injective, hfu_lc]
  have hG_le : G.natDegree ≤ e := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_map_le
  have hF_sp : F.Splits := hfu_sp.map Polynomial.C
  have hF_roots : F.roots = fu.roots.map Polynomial.C :=
    (Polynomial.roots_map_of_injective_of_card_eq_natDegree Polynomial.C_injective
      (by rw [hfu_card, hfu_deg])).symm
  change Polynomial.C ((-1 : ℂ) ^ d * (cf ^ e)⁻¹) * F.resultant G d e = _
  conv_lhs => arg 2; rw [← hF_deg]
  rw [Polynomial.resultant_eq_prod_eval F G e hG_le hF_sp, hF_lc, hF_roots,
    Multiset.map_map, ← map_pow]
  have hprod_neg : (fu.roots.map (G.eval ∘ Polynomial.C)).prod =
      Polynomial.C ((-1 : ℂ) ^ d) *
        (fu.roots.map fun r => Polynomial.X - Polynomial.C (g₀.eval r)).prod := by
    have hmap_eq : fu.roots.map (G.eval ∘ Polynomial.C) =
        fu.roots.map fun r => -(Polynomial.X - Polynomial.C (g₀.eval r)) := by
      apply Multiset.map_congr rfl
      intro r _
      simp only [Function.comp_def, G, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_map_apply, Polynomial.eval₂_C_X]
      ring
    rw [hmap_eq]
    have hneg_prod : ∀ s : Multiset (Polynomial ℂ),
        (s.map Neg.neg).prod = Polynomial.C ((-1 : ℂ) ^ s.card) * s.prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons,
          ih, pow_succ, map_mul, map_neg, map_one]
        ring
    have h1 := hneg_prod (fu.roots.map fun r => Polynomial.X - Polynomial.C (g₀.eval r))
    rw [Multiset.map_map, Multiset.card_map, hfu_card] at h1
    exact h1
  rw [hprod_neg, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  have hc1 : (-1 : ℂ) ^ d * (cf ^ e)⁻¹ * cf ^ e * (-1 : ℂ) ^ d = 1 := by
    have hpow : cf ^ e ≠ 0 := pow_ne_zero e hcf_ne
    have hneg1 : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℂ) ^ d * (cf ^ e)⁻¹ * cf ^ e * (-1 : ℂ) ^ d
        = ((-1 : ℂ) ^ d * (-1 : ℂ) ^ d) * ((cf ^ e)⁻¹ * cf ^ e) := by ring
      _ = 1 * 1 := by rw [hneg1, inv_mul_cancel₀ hpow]
      _ = 1 := mul_one 1
  rw [hc1, map_one, one_mul]

lemma toPolyY_curveResultant_monic {f₀ g₀ : Polynomial ℂ} (hf : 0 < f₀.natDegree)
    (hg : 0 < g₀.natDegree) :
    (toPolyY (curveResultant f₀ g₀)).natDegree = f₀.natDegree ∧
    (toPolyY (curveResultant f₀ g₀)).Monic := by
  set H₀ := curveResultant f₀ g₀
  set d := f₀.natDegree
  have heval : ∀ u₀ : ℂ, (evalX u₀ H₀).natDegree = d ∧ (evalX u₀ H₀).Monic := by
    intro u₀
    rw [evalX_curveResultant hf hg u₀]
    set s := (f₀ - Polynomial.C u₀).roots
    have hs_card : s.card = d := by
      have hfu_deg : (f₀ - Polynomial.C u₀).natDegree = d :=
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf)
      rw [← (IsAlgClosed.splits (f₀ - Polynomial.C u₀)).natDegree_eq_card_roots, hfu_deg]
    have hmon : (s.map fun r => Polynomial.X - Polynomial.C (g₀.eval r)).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)
    have hdeg : (s.map fun r => Polynomial.X - Polynomial.C (g₀.eval r)).prod.natDegree = s.card := by
      clear hs_card hmon
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        have h1 := Polynomial.monic_X_sub_C (g₀.eval r)
        have h2 : (s.map fun r => Polynomial.X - Polynomial.C (g₀.eval r)).prod.Monic :=
          Polynomial.monic_multiset_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C _)
        rw [h1.natDegree_mul h2, Polynomial.natDegree_X_sub_C, ih]; omega
    exact ⟨hdeg.trans hs_card, hmon⟩
  have hcoeff_gt : ∀ j > d, (toPolyY H₀).coeff j = 0 := by
    intro j hj
    apply Polynomial.funext
    intro u₀
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff j) (map_toPolyY_evalX u₀ H₀)
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h1
    rw [h1, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(heval u₀).1]; exact hj),
      Polynomial.eval_zero]
  have hcoeff_d : (toPolyY H₀).coeff d = 1 := by
    apply Polynomial.funext
    intro u₀
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff d) (map_toPolyY_evalX u₀ H₀)
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h1
    rw [h1, ← (heval u₀).1, ← Polynomial.leadingCoeff, (heval u₀).2.leadingCoeff, Polynomial.eval_one]
  have hdeg : (toPolyY H₀).natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj; exact hcoeff_gt j hj
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
  exact ⟨hdeg, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d]⟩

private lemma exists_generic_u0 {f₀ g₀ : Polynomial ℂ} (hf : 0 < f₀.natDegree)
    {P_num P_den : A} (hden : eval₂Hom Polynomial.C ![f₀, g₀] P_den ≠ 0)
    (hnum : eval₂Hom Polynomial.C ![f₀, g₀] P_num =
      Polynomial.X * eval₂Hom Polynomial.C ![f₀, g₀] P_den) :
    ∃ u₀ : ℂ, ((f₀ - Polynomial.C u₀).roots.map g₀.eval).Nodup := by
  classical
  set d_poly := Polynomial.derivative f₀
  set φ₀ : A →+* Polynomial ℂ := eval₂Hom Polynomial.C ![f₀, g₀]
  have hd_ne : d_poly ≠ 0 := by
    intro h0
    have hlc : d_poly.coeff (f₀.natDegree - 1) = (f₀.natDegree : ℂ) * f₀.coeff f₀.natDegree := by
      have := Polynomial.coeff_derivative f₀ (f₀.natDegree - 1)
      rw [Nat.sub_add_cancel hf, Nat.cast_sub hf, Nat.cast_one, sub_add_cancel, mul_comm] at this
      exact this
    rw [h0, Polynomial.coeff_zero] at hlc
    have hdeg_ne : (f₀.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf_ne : f₀ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hf; omega
    have hcf : f₀.coeff f₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    exact mul_ne_zero hdeg_ne hcf hlc.symm
  set bad : Finset ℂ := (d_poly.roots.toFinset ∪ (φ₀ P_den).roots.toFinset).image f₀.eval
  obtain ⟨u₀, hu₀⟩ := (Set.Infinite.sdiff Set.infinite_univ (Finset.finite_toSet bad)).nonempty
  have hu₀_not : u₀ ∉ bad := fun hm => hu₀.2 (Finset.mem_coe.mpr hm)
  refine ⟨u₀, ?_⟩
  set fu := f₀ - Polynomial.C u₀
  have hfu_ne : fu ≠ 0 := fun h0 => by
    have hdeg : fu.natDegree = f₀.natDegree :=
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf)
    rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hnodup_roots : fu.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    by_contra hgt
    have hge2 : 2 ≤ fu.rootMultiplicity t := by
      rw [← Polynomial.count_roots]; omega
    have hd_root : d_poly.eval t = 0 := by
      have hderiv_fu : Polynomial.derivative fu = d_poly := by
        simp [fu, d_poly]
      rw [← hderiv_fu]
      have hmul : (Polynomial.X - Polynomial.C t) ^ 2 ∣ fu :=
        (pow_dvd_pow _ hge2).trans (Polynomial.pow_rootMultiplicity_dvd fu t)
      obtain ⟨q, hq⟩ := hmul
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp [pow_two]
    have hfu_root : f₀.eval t = u₀ := by
      have ht_mem : t ∈ fu.roots := Multiset.count_pos.mp (by omega)
      have h0 : fu.eval t = 0 := (Polynomial.mem_roots hfu_ne).mp ht_mem
      simpa [fu, sub_eq_zero] using h0
    apply hu₀_not
    rw [← hfu_root]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd_ne).mpr hd_root)), rfl⟩
  have hφ_ev : ∀ (P : A) (t : ℂ), (φ₀ P).eval t = eval ![f₀.eval t, g₀.eval t] P := by
    intro P t
    induction P using MvPolynomial.induction_on with
    | C a => simp [φ₀]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hp]
      fin_cases i <;> simp [φ₀]
  rw [Multiset.nodup_map_iff_inj_on hnodup_roots]
  intro t₁ ht₁ t₂ ht₂ hg_eq
  have hf₁ : f₀.eval t₁ = u₀ := sub_eq_zero.mp (by simpa [fu] using (Polynomial.mem_roots hfu_ne).mp ht₁)
  have hf₂ : f₀.eval t₂ = u₀ := sub_eq_zero.mp (by simpa [fu] using (Polynomial.mem_roots hfu_ne).mp ht₂)
  have hden₁ : (φ₀ P_den).eval t₁ ≠ 0 := fun h0 => hu₀_not (by
    rw [← hf₁]
    exact Finset.mem_image.mpr ⟨t₁, Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hden).mpr h0)), rfl⟩)
  have hden_eq : (φ₀ P_den).eval t₁ = (φ₀ P_den).eval t₂ := by
    rw [hφ_ev, hφ_ev, hf₁, hf₂, hg_eq]
  have hnum_eq : (φ₀ P_num).eval t₁ = (φ₀ P_num).eval t₂ := by
    rw [hφ_ev, hφ_ev, hf₁, hf₂, hg_eq]
  have hev₁ := congrArg (Polynomial.eval t₁) hnum
  have hev₂ := congrArg (Polynomial.eval t₂) hnum
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hev₁ hev₂
  have hmul_eq : t₁ * (φ₀ P_den).eval t₁ = t₂ * (φ₀ P_den).eval t₁ := by
    rw [← hev₁, hnum_eq, hev₂, hden_eq]
  exact mul_right_cancel₀ hden₁ hmul_eq

private lemma associated_curveResultant {H : A} (hH : Irreducible H)
    {f₀ g₀ : Polynomial ℂ} (hf : 0 < f₀.natDegree) (hg : 0 < g₀.natDegree)
    (hsurj : ∀ w : Plane, eval w H = 0 ↔ ∃ t : ℂ, f₀.eval t = w 0 ∧ g₀.eval t = w 1)
    {P_num P_den : A} (hden : eval₂Hom Polynomial.C ![f₀, g₀] P_den ≠ 0)
    (hnum : eval₂Hom Polynomial.C ![f₀, g₀] P_num =
      Polynomial.X * eval₂Hom Polynomial.C ![f₀, g₀] P_den) :
    Associated (curveResultant f₀ g₀) H := by
  classical
  set H₀ := curveResultant f₀ g₀
  have hH₀_ev : ∀ w : Plane, eval w H₀ = 0 ↔ eval w H = 0 := by
    intro w
    have hw_eq : ![w 0, w 1] = w := by funext i; fin_cases i <;> rfl
    rw [← hw_eq, ← evalX_eval, evalX_curveResultant hf hg (w 0), Polynomial.eval_multiset_prod,
      Multiset.prod_eq_zero_iff, hw_eq, hsurj w]
    have hfu_ne : f₀ - Polynomial.C (w 0) ≠ 0 := fun h0 => by
      have hd : (f₀ - Polynomial.C (w 0)).natDegree = f₀.natDegree :=
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf)
      rw [h0, Polynomial.natDegree_zero] at hd; omega
    constructor
    · intro hmem
      obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp hmem
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
      have hfr : f₀.eval r = w 0 := sub_eq_zero.mp (by simpa using (Polynomial.mem_roots hfu_ne).mp hr)
      have hgr : g₀.eval r = w 1 := (sub_eq_zero.mp (by simpa using hp0)).symm
      exact ⟨r, hfr, hgr⟩
    · rintro ⟨t, hft, hgt⟩
      have ht : t ∈ (f₀ - Polynomial.C (w 0)).roots :=
        (Polynomial.mem_roots hfu_ne).mpr (by simpa [sub_eq_zero] using hft)
      exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (g₀.eval t),
        Multiset.mem_map.mpr ⟨t, ht, rfl⟩, by simp [hgt]⟩
  have hH₀_ne : H₀ ≠ 0 := by
    intro h0
    have hmon := (toPolyY_curveResultant_monic hf hg).2
    change (toPolyY H₀).Monic at hmon
    rw [h0, map_zero] at hmon
    exact (Polynomial.Monic.ne_zero hmon) rfl
  set facs := UniqueFactorizationMonoid.factors H₀
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hH₀_ne
  change facs.prod * (u : A) = H₀ at hu
  have hfacs_ass : ∀ K ∈ facs, Associated K H := by
    intro K hK
    have hKirr : Irreducible K := UniqueFactorizationMonoid.irreducible_of_factor K hK
    have hKdvd : K ∣ H₀ := by rw [← hu]; exact (Multiset.dvd_prod hK).trans (dvd_mul_right _ _)
    have hsub : ∀ w : Plane, eval w K = 0 → eval w H = 0 := fun w hwK =>
      (hH₀_ev w).mp (by obtain ⟨q, hq⟩ := hKdvd; rw [hq, map_mul, hwK, zero_mul])
    obtain ⟨r, hr⟩ := dvd_of_zero_subset hKirr hsub
    rcases hH.isUnit_or_isUnit hr with hKu | hru
    · exact absurd hKu hKirr.not_isUnit
    · exact ⟨hru.unit, hr.symm⟩
  have hfacs_card_pos : 0 < facs.card := by
    by_contra h0
    have hemp : facs = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hemp, Multiset.prod_zero, one_mul] at hu
    have hw : eval ![f₀.eval 0, g₀.eval 0] H₀ = 0 :=
      (hH₀_ev _).mpr ((hsurj _).mpr ⟨0, rfl, rfl⟩)
    rw [← hu] at hw
    exact (u.isUnit.map (eval ![f₀.eval 0, g₀.eval 0])).ne_zero hw
  -- Every factor is associate to H, so H₀ = C c * H ^ m with m = facs.card ≥ 1
  have hpow : ∃ v : Aˣ, H₀ = (v : A) * H ^ facs.card := by
    have hind : ∀ s : Multiset A, (∀ K ∈ s, Associated K H) →
        ∃ v : Aˣ, s.prod = (v : A) * H ^ s.card := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; exact ⟨1, by simp⟩
      | cons K s ih =>
        intro hs
        obtain ⟨v₁, hv₁⟩ := hs K (Multiset.mem_cons_self K s)
        obtain ⟨v₂, hv₂⟩ := ih (fun J hJ => hs J (Multiset.mem_cons_of_mem hJ))
        refine ⟨v₁⁻¹ * v₂, ?_⟩
        rw [Multiset.prod_cons, Multiset.card_cons, pow_succ, hv₂]
        have hK_eq : K = (v₁⁻¹ : Aˣ) * H := by
          have h2 : K = H * (v₁⁻¹ : Aˣ) := by
            rw [← hv₁, mul_assoc, Units.mul_inv, mul_one]
          rw [h2, mul_comm]
        rw [hK_eq, Units.val_mul]; ring
    obtain ⟨v₀, hv₀⟩ := hind facs hfacs_ass
    refine ⟨v₀ * u, ?_⟩
    rw [← hu, hv₀, Units.val_mul]; ring
  obtain ⟨v, hv⟩ := hpow
  obtain ⟨u₀, hnodup⟩ := exists_generic_u0 hf hden hnum
  have hcard1 : facs.card = 1 := by
    have hev_eq := congrArg (evalX u₀) hv
    rw [map_mul, map_pow, evalX_curveResultant hf hg u₀] at hev_eq
    have hvu : IsUnit (evalX u₀ (v : A)) := v.isUnit.map (evalX u₀)
    obtain ⟨c, hc_ne, hvc⟩ := Polynomial.isUnit_iff.mp hvu
    have hfu_deg : (f₀ - Polynomial.C u₀).natDegree = f₀.natDegree :=
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf)
    have hfu_ne : f₀ - Polynomial.C u₀ ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hfu_deg; omega
    have hcard_pos : 0 < (f₀ - Polynomial.C u₀).roots.card := by
      rw [← (IsAlgClosed.splits (f₀ - Polynomial.C u₀)).natDegree_eq_card_roots, hfu_deg]; exact hf
    obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero (s := (f₀ - Polynomial.C u₀).roots)
      (fun h0 => by rw [h0, Multiset.card_zero] at hcard_pos; omega)
    set v₀ := g₀.eval r₀
    set P_prod := ((f₀ - Polynomial.C u₀).roots.map fun r => Polynomial.X - Polynomial.C (g₀.eval r)).prod
    have hP_ne : P_prod ≠ 0 :=
      (Polynomial.monic_multiset_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero
    have hmult_lhs : P_prod.rootMultiplicity v₀ = 1 := by
      have hcount : Multiset.count v₀ ((f₀ - Polynomial.C u₀).roots.map g₀.eval) = 1 := by
        have hmem : v₀ ∈ (f₀ - Polynomial.C u₀).roots.map g₀.eval :=
          Multiset.mem_map.mpr ⟨r₀, hr₀, rfl⟩
        have hle := Multiset.nodup_iff_count_le_one.mp hnodup v₀
        have hpos := Multiset.count_pos.mpr hmem
        omega
      have hgen : ∀ s : Multiset ℂ,
          (s.map fun x => Polynomial.X - Polynomial.C x).prod.rootMultiplicity v₀ = Multiset.count v₀ s := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons]
          have h1 : (Polynomial.X - Polynomial.C x) * (s.map fun y => Polynomial.X - Polynomial.C y).prod ≠ 0 :=
            mul_ne_zero (Polynomial.X_sub_C_ne_zero x)
              (Polynomial.monic_multiset_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero
          rw [Polynomial.rootMultiplicity_mul h1, Polynomial.rootMultiplicity_X_sub_C, ih,
            Multiset.count_cons]
          by_cases hxv : x = v₀
          · subst hxv; simp; omega
          · rw [if_neg (Ne.symm hxv), zero_add, add_zero]
      have hP_eq : P_prod = (((f₀ - Polynomial.C u₀).roots.map g₀.eval).map
          fun x => Polynomial.X - Polynomial.C x).prod := by
        dsimp only [P_prod]; rw [Multiset.map_map]; rfl
      rw [hP_eq, hgen, hcount]
    have hH_ev_ne : evalX u₀ H ≠ 0 := fun h0 => hP_ne (by
      rw [hev_eq, h0, zero_pow (by omega : facs.card ≠ 0), mul_zero])
    have hmult_pow : ∀ (p : Polynomial ℂ) (m : ℕ), p ≠ 0 →
        (p ^ m).rootMultiplicity v₀ = m * p.rootMultiplicity v₀ := by
      intro p m hp
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hp) hp), ihm]
        ring
    have hmult_rhs : (evalX u₀ (v : A) * (evalX u₀ H) ^ facs.card).rootMultiplicity v₀ =
        facs.card * (evalX u₀ H).rootMultiplicity v₀ := by
      have hne : evalX u₀ (v : A) * (evalX u₀ H) ^ facs.card ≠ 0 := by
        rw [← hev_eq]; exact hP_ne
      rw [Polynomial.rootMultiplicity_mul hne, ← hvc, Polynomial.rootMultiplicity_C, zero_add,
        hmult_pow _ _ hH_ev_ne]
    rw [hev_eq, hmult_rhs] at hmult_lhs
    exact Nat.eq_one_of_mul_eq_one_right hmult_lhs
  rw [hcard1, pow_one] at hv
  exact ⟨v⁻¹, by rw [hv, mul_comm (v : A), mul_assoc, Units.mul_inv, mul_one]⟩

/-! ### Part 3: Euler-Dedekind Conductor via Fundamental Theorem of Symmetric Polynomials -/

private noncomputable def eulerSym (g₀ : Polynomial ℂ) (d : ℕ) :
    MvPolynomial (Fin d) (Polynomial ℂ) :=
  ∑ j : Fin d, MvPolynomial.X j *
    ∏ i ∈ Finset.univ.erase j,
      (MvPolynomial.C Polynomial.X -
        Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) (Polynomial ℂ)) (g₀.map Polynomial.C))

private lemma eulerSym_isSymmetric (g₀ : Polynomial ℂ) (d : ℕ) :
    (eulerSym g₀ d).IsSymmetric := by
  intro σ
  unfold eulerSym
  rw [map_sum]
  have hterm : ∀ j : Fin d,
      rename σ (MvPolynomial.X j *
        ∏ i ∈ Finset.univ.erase j,
          (MvPolynomial.C Polynomial.X -
            Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) (Polynomial ℂ))
              (g₀.map Polynomial.C))) =
      MvPolynomial.X (σ j) *
        ∏ i ∈ Finset.univ.erase (σ j),
          (MvPolynomial.C Polynomial.X -
            Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) (Polynomial ℂ))
              (g₀.map Polynomial.C)) := by
    intro j
    rw [map_mul, rename_X, map_prod]
    congr 1
    refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_erase] at hi ⊢
      exact ⟨fun h => hi.1 (σ.injective h), Finset.mem_univ _⟩
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro i hi
      rw [Finset.mem_erase] at hi
      refine ⟨σ.symm i, Finset.mem_erase.mpr ⟨fun h => hi.1 (by rw [← h, Equiv.apply_symm_apply]),
        Finset.mem_univ _⟩, Equiv.apply_symm_apply σ i⟩
    · intro i _
      rw [map_sub, rename_C]
      congr 1
      have haev : ∀ p : Polynomial (Polynomial ℂ),
          rename σ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) (Polynomial ℂ)) p) =
          Polynomial.aeval (MvPolynomial.X (σ i) : MvPolynomial (Fin d) (Polynomial ℂ)) p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial n c =>
          simp only [Polynomial.aeval_monomial, map_mul, map_pow, rename_X]
          congr 1
          exact rename_C σ c
      exact haev (g₀.map Polynomial.C)
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  exact Equiv.sum_comp σ (fun j => MvPolynomial.X j *
    ∏ i ∈ Finset.univ.erase j,
      (MvPolynomial.C Polynomial.X -
        Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) (Polynomial ℂ))
          (g₀.map Polynomial.C)))

private lemma exists_euler_conductor_pderiv_one {f₀ g₀ : Polynomial ℂ} (hf : 0 < f₀.natDegree)
    (hg : 0 < g₀.natDegree) :
    ∃ P₁ : A, eval₂Hom Polynomial.C ![f₀, g₀] P₁ =
      Polynomial.X * eval₂Hom Polynomial.C ![f₀, g₀] (pderiv 1 (curveResultant f₀ g₀)) := by
  classical
  set d := f₀.natDegree
  set cf := f₀.leadingCoeff
  have hf_ne : f₀ ≠ 0 := fun h0 => by
    dsimp only [d] at hf; rw [h0, Polynomial.natDegree_zero] at hf; omega
  have hcf_ne : cf ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  obtain ⟨W, hW⟩ := MvPolynomial.esymmAlgHom_fin_surjective (Polynomial ℂ) (le_refl d)
    ⟨eulerSym g₀ d, eulerSym_isSymmetric g₀ d⟩
  have hW_val : MvPolynomial.aeval (fun k : Fin d => MvPolynomial.esymm (Fin d) (Polynomial ℂ) (k.1 + 1)) W =
      eulerSym g₀ d := by
    have := congrArg Subtype.val hW
    rwa [MvPolynomial.esymmAlgHom_apply] at this
  let liftV : Polynomial ℂ →+* A := Polynomial.eval₂RingHom MvPolynomial.C (X 1)
  let vietaA : Fin d → A := fun k =>
    C ((-1 : ℂ) ^ (k.1 + 1) * cf⁻¹) *
      if k.1 + 1 = d then C (f₀.coeff 0) - X 0 else C (f₀.coeff (d - (k.1 + 1)))
  let P₁ : A := MvPolynomial.eval₂Hom liftV vietaA W
  refine ⟨P₁, ?_⟩
  apply Polynomial.funext
  intro t
  set u₀ := f₀.eval t
  set v₀ := g₀.eval t
  set φ₀ : A →+* Polynomial ℂ := eval₂Hom Polynomial.C ![f₀, g₀]
  have hφ_ev : ∀ P : A, (φ₀ P).eval t = eval ![u₀, v₀] P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [φ₀]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hp]
      fin_cases i <;> simp [φ₀, u₀, v₀]
  rw [hφ_ev, Polynomial.eval_mul, Polynomial.eval_X, hφ_ev]
  set fu : Polynomial ℂ := f₀ - Polynomial.C u₀
  have hfu_deg : fu.natDegree = d :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf)
  have hfu_ne : fu ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hfu_deg; omega
  have hfu_lc : fu.leadingCoeff = cf := by
    rw [Polynomial.leadingCoeff, hfu_deg, Polynomial.coeff_sub, Polynomial.coeff_C,
      if_neg (by omega : d ≠ 0), sub_zero, ← Polynomial.leadingCoeff]
  have hfu_sp : fu.Splits := IsAlgClosed.splits fu
  have hfu_card : fu.roots.card = d := by rw [← hfu_sp.natDegree_eq_card_roots, hfu_deg]
  -- Enumerate roots of fu as r : Fin d → ℂ
  obtain ⟨l, hl⟩ := Quotient.exists_rep fu.roots
  have hl_len : l.length = d := by
    have : (Multiset.ofList l).card = d := by rwa [← hl] at hfu_card
    simpa using this
  let r : Fin d → ℂ := fun i => l.get ⟨i.1, hl_len.symm ▸ i.2⟩
  have hr_map : Finset.univ.val.map r = fu.roots := by
    rw [← hl]
    change Multiset.ofList ((List.finRange d).map r) = Multiset.ofList l
    congr 1
    apply List.ext_getElem
    · simp [hl_len]
    · intro i hi1 hi2
      simp [r, List.getElem_finRange]
  -- Check eval ![u₀, v₀] (vietaA k) = fu.roots.esymm (k.1 + 1)
  have hvieta_ev : ∀ k : Fin d, eval ![u₀, v₀] (vietaA k) =
      MvPolynomial.eval₂Hom (Polynomial.evalRingHom v₀) r
        (MvPolynomial.esymm (Fin d) (Polynomial ℂ) (k.1 + 1)) := by
    intro k
    have hcoeff_eq : eval ![u₀, v₀] (if k.1 + 1 = d then C (f₀.coeff 0) - X 0
        else C (f₀.coeff (d - (k.1 + 1)))) = fu.coeff (d - (k.1 + 1)) := by
      by_cases hkd : k.1 + 1 = d
      · rw [if_pos hkd, hkd, Nat.sub_self]
        simp [fu]
      · rw [if_neg hkd]
        have hpos : d - (k.1 + 1) ≠ 0 := by omega
        simp [fu, Polynomial.coeff_sub, Polynomial.coeff_C, if_neg hpos]
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hfu_sp
      (show d - (k.1 + 1) ≤ fu.natDegree by rw [hfu_deg]; omega)
    rw [hfu_deg, hfu_lc, Nat.sub_sub_self (show k.1 + 1 ≤ d by omega)] at hvieta
    have hesymm_eq : fu.roots.esymm (k.1 + 1) =
        (-1 : ℂ) ^ (k.1 + 1) * cf⁻¹ * fu.coeff (d - (k.1 + 1)) := by
      rw [hvieta]
      have hneg1 : (-1 : ℂ) ^ (k.1 + 1) * (-1 : ℂ) ^ (k.1 + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc fu.roots.esymm (k.1 + 1)
          = 1 * 1 * fu.roots.esymm (k.1 + 1) := by ring
        _ = ((-1 : ℂ) ^ (k.1 + 1) * (-1 : ℂ) ^ (k.1 + 1)) * (cf⁻¹ * cf) *
              fu.roots.esymm (k.1 + 1) := by rw [hneg1, inv_mul_cancel₀ hcf_ne]
        _ = (-1 : ℂ) ^ (k.1 + 1) * cf⁻¹ * (cf * (-1 : ℂ) ^ (k.1 + 1) *
              fu.roots.esymm (k.1 + 1)) := by ring
    have hlhs : eval ![u₀, v₀] (vietaA k) = fu.roots.esymm (k.1 + 1) := by
      dsimp only [vietaA]
      rw [map_mul, eval_C, hcoeff_eq, ← hesymm_eq]
    rw [hlhs, ← hr_map, Finset.esymm_map_val]
    rw [MvPolynomial.esymm, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _; simp
  have hP₁_ev : eval ![u₀, v₀] P₁ =
      MvPolynomial.eval₂Hom (Polynomial.evalRingHom v₀) r (eulerSym g₀ d) := by
    rw [← hW_val]
    have hgen : ∀ U : MvPolynomial (Fin d) (Polynomial ℂ),
        eval ![u₀, v₀] (MvPolynomial.eval₂Hom liftV vietaA U) =
          MvPolynomial.eval₂Hom (Polynomial.evalRingHom v₀) r
            (MvPolynomial.aeval (fun k : Fin d => MvPolynomial.esymm (Fin d) (Polynomial ℂ) (k.1 + 1)) U) := by
      intro U
      induction U using MvPolynomial.induction_on with
      | C q =>
        rw [eval₂Hom_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, eval₂Hom_C]
        induction q using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | monomial n c =>
          simp [liftV, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      | mul_X p k hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp, eval₂Hom_X', MvPolynomial.aeval_X, hvieta_ev k]
    exact hgen W
  -- Evaluate eulerSym g₀ d at (v₀, r)
  have ht_mem : t ∈ fu.roots := (Polynomial.mem_roots hfu_ne).mpr (by simp [fu, u₀])
  rw [← hr_map] at ht_mem
  obtain ⟨j₀, _, hj₀⟩ := Multiset.mem_map.mp ht_mem
  have heuler_ev : MvPolynomial.eval₂Hom (Polynomial.evalRingHom v₀) r (eulerSym g₀ d) =
      t * ∏ i ∈ Finset.univ.erase j₀, (v₀ - g₀.eval (r i)) := by
    unfold eulerSym
    rw [map_sum]
    rw [Finset.sum_eq_single j₀]
    · rw [map_mul, eval₂Hom_X', hj₀, map_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [map_sub, eval₂Hom_C, Polynomial.coe_evalRingHom, Polynomial.eval_X]
      congr 1
      have haev : ∀ p : Polynomial ℂ,
          MvPolynomial.eval₂Hom (Polynomial.evalRingHom v₀) r
            (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) (Polynomial ℂ))
              (p.map Polynomial.C)) = p.eval (r i) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add a b ha hb => simp [Polynomial.map_add, map_add, ha, hb]
        | monomial n c =>
          simp [Polynomial.map_monomial, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      exact haev g₀
    · intro j _ hne
      rw [map_mul, map_prod]
      have hj₀_in : j₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have hfac0 : MvPolynomial.eval₂Hom (Polynomial.evalRingHom v₀) r
          (MvPolynomial.C Polynomial.X -
            Polynomial.aeval (MvPolynomial.X j₀ : MvPolynomial (Fin d) (Polynomial ℂ))
              (g₀.map Polynomial.C)) = 0 := by
        rw [map_sub, eval₂Hom_C, Polynomial.coe_evalRingHom, Polynomial.eval_X]
        have haev : ∀ p : Polynomial ℂ,
            MvPolynomial.eval₂Hom (Polynomial.evalRingHom v₀) r
              (Polynomial.aeval (MvPolynomial.X j₀ : MvPolynomial (Fin d) (Polynomial ℂ))
                (p.map Polynomial.C)) = p.eval (r j₀) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add a b ha hb => simp [Polynomial.map_add, map_add, ha, hb]
          | monomial n c =>
            simp [Polynomial.map_monomial, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        rw [haev g₀, hj₀, sub_self]
      rw [Finset.prod_eq_zero hj₀_in hfac0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  -- Compute eval ![u₀, v₀] (pderiv 1 (curveResultant f₀ g₀))
  have hpderiv_ev : eval ![u₀, v₀] (pderiv 1 (curveResultant f₀ g₀)) =
      ∏ i ∈ Finset.univ.erase j₀, (v₀ - g₀.eval (r i)) := by
    rw [← evalX_eval, evalX_pderiv_one, evalX_curveResultant hf hg u₀, ← hr_map]
    have huniv : (Finset.univ : Finset (Fin d)).val = j₀ ::ₘ (Finset.univ.erase j₀).val := by
      have h1 := Finset.insert_erase (Finset.mem_univ j₀)
      conv_lhs => rw [← h1]
      rw [Finset.insert_val, Multiset.ndinsert_of_notMem (Finset.notMem_erase j₀ Finset.univ)]
    rw [huniv, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, hj₀]
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map, Finset.prod_eq_multiset_prod]
    congr 1
    apply Multiset.map_congr rfl
    intro i _
    simp [Function.comp_def]
  rw [hP₁_ev, heuler_ev, hpderiv_ev]

private lemma exists_euler_conductor_pderiv_zero {H : A} (hH : Irreducible H)
    {f₀ g₀ : Polynomial ℂ} (hf : 0 < f₀.natDegree) (hg : 0 < g₀.natDegree)
    (hsurj : ∀ w : Plane, eval w H = 0 ↔ ∃ t : ℂ, f₀.eval t = w 0 ∧ g₀.eval t = w 1)
    {P_num P_den : A} (hden : eval₂Hom Polynomial.C ![f₀, g₀] P_den ≠ 0)
    (hnum : eval₂Hom Polynomial.C ![f₀, g₀] P_num =
      Polynomial.X * eval₂Hom Polynomial.C ![f₀, g₀] P_den) :
    ∃ P₀ : A, eval₂Hom Polynomial.C ![f₀, g₀] P₀ =
      Polynomial.X * eval₂Hom Polynomial.C ![f₀, g₀] (pderiv 0 (curveResultant f₀ g₀)) := by
  set sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  set H_sw : A := rename sw H
  have hH_sw_irr : Irreducible H_sw :=
    (MulEquiv.irreducible_iff (f := (renameEquiv ℂ sw).toMulEquiv)).mpr hH
  have hrename_ev : ∀ (P : A) (u v : ℂ), eval ![v, u] (rename sw P) = eval ![u, v] P := by
    intro P u v
    rw [eval_rename]
    have hfun : (![v, u] ∘ sw) = ![u, v] := by funext i; fin_cases i <;> simp [sw]
    rw [hfun]
  have hsurj_sw : ∀ w : Plane, eval w H_sw = 0 ↔ ∃ t : ℂ, g₀.eval t = w 0 ∧ f₀.eval t = w 1 := by
    intro w
    have hw : ![w 0, w 1] = w := by funext i; fin_cases i <;> rfl
    rw [← hw, hrename_ev, hsurj ![w 1, w 0]]
    simp [and_comm]
  have hφ_sw : ∀ P : A, eval₂Hom Polynomial.C ![g₀, f₀] (rename sw P) =
      eval₂Hom Polynomial.C ![f₀, g₀] P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      fin_cases i <;> simp [sw]
  have hden_sw : eval₂Hom Polynomial.C ![g₀, f₀] (rename sw P_den) ≠ 0 := by
    rwa [hφ_sw]
  have hnum_sw : eval₂Hom Polynomial.C ![g₀, f₀] (rename sw P_num) =
      Polynomial.X * eval₂Hom Polynomial.C ![g₀, f₀] (rename sw P_den) := by
    rwa [hφ_sw, hφ_sw]
  obtain ⟨P₀', hP₀'⟩ := exists_euler_conductor_pderiv_one hg hf
  have hass₁ : Associated (curveResultant f₀ g₀) H :=
    associated_curveResultant hH hf hg hsurj hden hnum
  have hass₂ : Associated (curveResultant g₀ f₀) H_sw :=
    associated_curveResultant hH_sw_irr hg hf hsurj_sw hden_sw hnum_sw
  have hass₁_sw : Associated (rename sw (curveResultant f₀ g₀)) H_sw :=
    hass₁.map (rename sw).toMonoidHom
  have hass_both : Associated (rename sw (curveResultant f₀ g₀)) (curveResultant g₀ f₀) :=
    hass₁_sw.trans hass₂.symm
  obtain ⟨u, hu⟩ := hass_both
  obtain ⟨c, hc_ne, huc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hsw_inv : ∀ P : A, rename sw (rename sw P) = P := fun P => by
    have hcomp : (sw ∘ sw) = id := by funext i; fin_cases i <;> rfl
    rw [rename_rename, hcomp, rename_id]; rfl
  have hφ_sw_back : ∀ P : A, eval₂Hom Polynomial.C ![f₀, g₀] (rename sw P) =
      eval₂Hom Polynomial.C ![g₀, f₀] P := fun P => by
    rw [← hφ_sw, hsw_inv]
  refine ⟨C c⁻¹ * rename sw P₀', ?_⟩
  rw [map_mul, eval₂Hom_C, hφ_sw_back, hP₀', ← hu, huc]
  have h1 : eval₂Hom Polynomial.C ![g₀, f₀] (rename sw (pderiv 0 (curveResultant f₀ g₀)) * C c) =
      eval₂Hom Polynomial.C ![f₀, g₀] (pderiv 0 (curveResultant f₀ g₀)) * Polynomial.C c := by
    rw [map_mul, hφ_sw, eval₂Hom_C]
  rw [show pderiv 1 (rename sw (curveResultant f₀ g₀) * C c) =
      rename sw (pderiv 0 (curveResultant f₀ g₀)) * C c by
        rw [Derivation.leibniz, pderiv_C, smul_zero, zero_add, smul_eq_mul, mul_comm,
          pderiv_one_rename_swap],
    h1]
  calc Polynomial.C c⁻¹ * (Polynomial.X * (eval₂Hom Polynomial.C ![f₀, g₀]
        (pderiv 0 (curveResultant f₀ g₀)) * Polynomial.C c))
      = Polynomial.X * eval₂Hom Polynomial.C ![f₀, g₀] (pderiv 0 (curveResultant f₀ g₀)) *
          (Polynomial.C c⁻¹ * Polynomial.C c) := by ring
    _ = Polynomial.X * eval₂Hom Polynomial.C ![f₀, g₀] (pderiv 0 (curveResultant f₀ g₀)) := by
          rw [← map_mul, inv_mul_cancel₀ hc_ne.ne_zero, map_one, mul_one]

/-! ### Part 4: Smoothness Implies Conductor Contains 1 (`ℂ[f₀, g₀] = ℂ[t]`) -/

private noncomputable def liftX : Polynomial ℂ →+* A :=
  Polynomial.eval₂RingHom MvPolynomial.C (X 0)

private lemma fromPolyY_C (p : Polynomial ℂ) : fromPolyY (Polynomial.C p) = liftX p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [liftX, map_add, ha, hb]
  | monomial n c =>
    simp [fromPolyY, liftX, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]

private lemma evalX_surjective (u₀ : ℂ) : Function.Surjective (evalX u₀) := by
  intro q
  refine ⟨Polynomial.eval₂RingHom MvPolynomial.C (X 1) q, ?_⟩
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | monomial n c =>
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow]
    simp [evalX, Polynomial.C_mul_X_pow_eq_monomial]

private lemma dvd_X0_sub_C_of_evalX_eq_zero (u₀ : ℂ) {P : A} (hP : evalX u₀ P = 0) :
    (X 0 - C u₀) ∣ P := by
  have hcoeff : ∀ j : ℕ, (Polynomial.X - Polynomial.C u₀) ∣ (toPolyY P).coeff j := by
    intro j
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have h1 := congrArg (fun q : Polynomial ℂ => q.coeff j) (map_toPolyY_evalX u₀ P)
    rw [hP, Polynomial.coeff_zero, Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h1
    exact h1
  have hdvd_poly : Polynomial.C (Polynomial.X - Polynomial.C u₀) ∣ toPolyY P := by
    choose q hq using hcoeff
    refine ⟨∑ j ∈ (toPolyY P).support, Polynomial.monomial j (q j), ?_⟩
    apply Polynomial.ext
    intro j
    have hsum_coeff : ∀ s : Finset ℕ,
        (∑ k ∈ s, Polynomial.monomial k (q k)).coeff j =
          ∑ k ∈ s, (Polynomial.monomial k (q k)).coeff j := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    rw [Polynomial.coeff_C_mul, hsum_coeff]
    by_cases hj : j ∈ (toPolyY P).support
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, ← hq j]
      · intro k _ hkj; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hkj.symm]
      · intro hnot; exact absurd hj hnot
    · rw [Finset.sum_eq_zero (fun k hk => by
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by rintro rfl; exact hj hk)]),
        mul_zero, Polynomial.notMem_support_iff.mp hj]
  obtain ⟨Q, hQ⟩ := hdvd_poly
  refine ⟨fromPolyY Q, ?_⟩
  have h1 := congrArg fromPolyY hQ
  rw [fromPolyY_toPolyY, map_mul, fromPolyY_C] at h1
  have h2 : liftX (Polynomial.X - Polynomial.C u₀) = X 0 - C u₀ := by
    simp [liftX, Polynomial.coe_eval₂RingHom]
  rwa [h2] at h1

theorem smooth_implies_epimorphism {H : A} (hH : Irreducible H)
    {f g : Polynomial ℂ} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (hsurj : ∀ w : Plane, eval w H = 0 ↔ ∃ t : ℂ, f.eval t = w 0 ∧ g.eval t = w 1)
    (hsmooth : ∀ w : Plane, eval w H = 0 → eval w (pderiv 0 H) = 0 → eval w (pderiv 1 H) = 0 → False) :
    ∃ (f₀ g₀ : Polynomial ℂ) (R : A),
      0 < f₀.natDegree ∧ 0 < g₀.natDegree ∧
      (∀ w : Plane, eval w H = 0 ↔ ∃ t : ℂ, f₀.eval t = w 0 ∧ g₀.eval t = w 1) ∧
      eval₂Hom Polynomial.C ![f₀, g₀] R = Polynomial.X := by
  classical
  obtain ⟨f₀, g₀, h, P_num, P_den, hh, hf_comp, hg_comp, hf₀, hg₀, hden, hnum⟩ := poly_luroth hf hg
  have hsurj₀ : ∀ w : Plane, eval w H = 0 ↔ ∃ t : ℂ, f₀.eval t = w 0 ∧ g₀.eval t = w 1 := by
    intro w
    rw [hsurj w, hf_comp, hg_comp]
    constructor
    · rintro ⟨ξ, h1, h2⟩
      exact ⟨h.eval ξ, by simpa [Polynomial.eval_comp] using h1, by simpa [Polynomial.eval_comp] using h2⟩
    · rintro ⟨t, h1, h2⟩
      obtain ⟨ξ, rfl⟩ := poly_surj_of_pos_deg hh t
      exact ⟨ξ, by simpa [Polynomial.eval_comp] using h1, by simpa [Polynomial.eval_comp] using h2⟩
  set H₀ := curveResultant f₀ g₀
  have hass : Associated H₀ H := associated_curveResultant hH hf₀ hg₀ hsurj₀ hden hnum
  obtain ⟨u, hu⟩ := hass
  obtain ⟨c, hc_ne, huc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hsmooth₀ : ∀ w : Plane, eval w H₀ = 0 → eval w (pderiv 0 H₀) = 0 →
      eval w (pderiv 1 H₀) = 0 → False := by
    intro w h0 hdx hdy
    have hH_eq : H = H₀ * C c := by rw [← hu, huc]
    apply hsmooth w
    · rw [hH_eq, map_mul, h0, zero_mul]
    · rw [hH_eq, Derivation.leibniz, pderiv_C, smul_zero, zero_add, smul_eq_mul, map_mul, hdx, mul_zero]
    · rw [hH_eq, Derivation.leibniz, pderiv_C, smul_zero, zero_add, smul_eq_mul, map_mul, hdy, mul_zero]
  set φ₀ : A →+* Polynomial ℂ := eval₂Hom Polynomial.C ![f₀, g₀]
  let I : Ideal A :=
    { carrier := {p | ∃ q : A, φ₀ q = Polynomial.X * φ₀ p}
      zero_mem' := ⟨0, by simp⟩
      , add_mem' := by
        rintro p₁ p₂ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
        exact ⟨q₁ + q₂, by rw [map_add, map_add, hq₁, hq₂, mul_add]⟩
      smul_mem' := by
        rintro r p ⟨q, hq⟩
        exact ⟨r * q, by rw [smul_eq_mul, map_mul, map_mul, hq]; ring⟩ }
  have hH₀_mem : H₀ ∈ I := by
    refine ⟨0, ?_⟩
    have hφH₀ : φ₀ H₀ = 0 := by
      apply Polynomial.funext; intro t
      have hφ_ev : ∀ P : A, (φ₀ P).eval t = eval ![f₀.eval t, g₀.eval t] P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp [φ₀]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, map_mul, hp]; fin_cases i <;> simp [φ₀]
      rw [hφ_ev, Polynomial.eval_zero]
      have h1 : eval ![f₀.eval t, g₀.eval t] H = 0 := (hsurj₀ _).mpr ⟨t, rfl, rfl⟩
      rw [← hu, huc, map_mul, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_right hc_ne.ne_zero
    rw [map_zero, hφH₀, mul_zero]
  have hpderiv1_mem : pderiv 1 H₀ ∈ I := exists_euler_conductor_pderiv_one hf₀ hg₀
  have hpderiv0_mem : pderiv 0 H₀ ∈ I :=
    exists_euler_conductor_pderiv_zero hH hf₀ hg₀ hsurj₀ hden hnum
  -- Compute nonzero resultant r_x ∈ I ∩ ℂ[X 0]
  set d := f₀.natDegree
  have hmon := toPolyY_curveResultant_monic hf₀ hg₀
  have hdeg_dy : (toPolyY (pderiv 1 H₀)).natDegree ≤ d - 1 := by
    rw [toPolyY_pderiv_one]
    exact (Polynomial.natDegree_derivative_le (p := toPolyY H₀)).trans (by rw [hmon.1])
  set r_x : Polynomial ℂ := (toPolyY H₀).resultant (toPolyY (pderiv 1 H₀)) d (d - 1)
  have hrx_mem : liftX r_x ∈ I := by
    obtain ⟨p, q, _, _, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      (toPolyY H₀) (toPolyY (pderiv 1 H₀)) (le_of_eq hmon.1) hdeg_dy (Or.inl (by omega))
    have hfrom := congrArg fromPolyY hpq
    rw [map_add, map_mul, map_mul, fromPolyY_toPolyY, fromPolyY_toPolyY, fromPolyY_C] at hfrom
    rw [← hfrom]
    exact I.add_mem (I.mul_mem_right _ hH₀_mem) (I.mul_mem_right _ hpderiv1_mem)
  have hrx_ne : r_x ≠ 0 := by
    obtain ⟨u₀, hnodup⟩ := exists_generic_u0 hf₀ hden hnum
    intro h0
    have hev0 : Polynomial.evalRingHom u₀ r_x = 0 := by rw [h0, map_zero]
    unfold r_x at hev0
    rw [← Polynomial.resultant_map_map, map_toPolyY_evalX, map_toPolyY_evalX, evalX_pderiv_one] at hev0
    set F := evalX u₀ H₀
    have hF_eq : F = ((f₀ - Polynomial.C u₀).roots.map fun r => Polynomial.X - Polynomial.C (g₀.eval r)).prod :=
      evalX_curveResultant hf₀ hg₀ u₀
    have hF_mon : F.Monic := by
      rw [hF_eq]
      exact Polynomial.monic_multiset_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
    have hF_deg : F.natDegree = d := by
      have hfu_deg : (f₀ - Polynomial.C u₀).natDegree = d :=
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf₀)
      have hcard : (f₀ - Polynomial.C u₀).roots.card = d := by
        rw [← (IsAlgClosed.splits (f₀ - Polynomial.C u₀)).natDegree_eq_card_roots, hfu_deg]
      rw [hF_eq]
      have hdeg_s : ∀ s : Multiset ℂ, (s.map fun x => Polynomial.X - Polynomial.C x).prod.natDegree = s.card := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          have h2 : (s.map fun y => Polynomial.X - Polynomial.C y).prod.Monic :=
            Polynomial.monic_multiset_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
          rw [(Polynomial.monic_X_sub_C x).natDegree_mul h2, Polynomial.natDegree_X_sub_C, ih]; omega
      have : ((f₀ - Polynomial.C u₀).roots.map fun r => Polynomial.X - Polynomial.C (g₀.eval r)).prod =
          (((f₀ - Polynomial.C u₀).roots.map g₀.eval).map fun x => Polynomial.X - Polynomial.C x).prod := by
        rw [Multiset.map_map]; rfl
      rw [this, hdeg_s, Multiset.card_map, hcard]
    have hFd_deg : F.derivative.natDegree = d - 1 := by
      have hcoeff : F.derivative.coeff (d - 1) = (d : ℂ) := by
        have := Polynomial.coeff_derivative F (d - 1)
        rw [Nat.sub_add_cancel hf₀, ← hF_deg, ← Polynomial.leadingCoeff, hF_mon.leadingCoeff, one_mul,
          hF_deg, Nat.cast_sub hf₀, Nat.cast_one, sub_add_cancel] at this
        exact this
      apply le_antisymm
      · exact (Polynomial.natDegree_derivative_le (p := F)).trans (by rw [hF_deg])
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact Nat.cast_ne_zero.mpr (by omega))
    rw [← hF_deg, show F.natDegree - 1 = F.derivative.natDegree by omega, Polynomial.resultant_eq_zero_iff] at hev0
    -- F and F.derivative are NOT coprime, so they share a root v₀ ∈ ℂ
    set g_gcd := EuclideanDomain.gcd F F.derivative
    have hg_ne : g_gcd ≠ 0 := fun h => hF_mon.ne_zero (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hg_pos : g_gcd.natDegree ≠ 0 := by
      intro hd0
      apply hev0.2
      have hgC : g_gcd = Polynomial.C (g_gcd.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : g_gcd.coeff 0 ≠ 0 := fun h => hg_ne (by rw [hgC, h, map_zero])
      have hab := EuclideanDomain.gcd_eq_gcd_ab F F.derivative
      refine ⟨Polynomial.C (g_gcd.coeff 0)⁻¹ * EuclideanDomain.gcdA F F.derivative,
              Polynomial.C (g_gcd.coeff 0)⁻¹ * EuclideanDomain.gcdB F F.derivative, ?_⟩
      have h1 : Polynomial.C (g_gcd.coeff 0)⁻¹ * g_gcd = 1 := by
        conv_lhs => arg 2; rw [hgC]
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      calc Polynomial.C (g_gcd.coeff 0)⁻¹ * EuclideanDomain.gcdA F F.derivative * F +
            Polynomial.C (g_gcd.coeff 0)⁻¹ * EuclideanDomain.gcdB F F.derivative * F.derivative
          = Polynomial.C (g_gcd.coeff 0)⁻¹ * (F * EuclideanDomain.gcdA F F.derivative +
              F.derivative * EuclideanDomain.gcdB F F.derivative) := by ring
        _ = Polynomial.C (g_gcd.coeff 0)⁻¹ * g_gcd := by rw [← hab]
        _ = 1 := h1
    obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_root g_gcd (by
      rw [Polynomial.degree_eq_natDegree hg_ne]; exact_mod_cast hg_pos)
    have hF_v₀ : F.eval v₀ = 0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hv₀
    have hFd_v₀ : F.derivative.eval v₀ = 0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hv₀
    -- But F has Nodup roots, so rootMultiplicity ≤ 1!
    have hmult_le1 : F.rootMultiplicity v₀ ≤ 1 := by
      have hgen : ∀ s : Multiset ℂ,
          (s.map fun x => Polynomial.X - Polynomial.C x).prod.rootMultiplicity v₀ = Multiset.count v₀ s := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons]
          have h1 : (Polynomial.X - Polynomial.C x) * (s.map fun y => Polynomial.X - Polynomial.C y).prod ≠ 0 :=
            mul_ne_zero (Polynomial.X_sub_C_ne_zero x)
              (Polynomial.monic_multiset_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero
          rw [Polynomial.rootMultiplicity_mul h1, Polynomial.rootMultiplicity_X_sub_C, ih,
            Multiset.count_cons]
          by_cases hxv : x = v₀
          · subst hxv; simp; omega
          · rw [if_neg (Ne.symm hxv), zero_add, add_zero]
      have hF_eq2 : F = (((f₀ - Polynomial.C u₀).roots.map g₀.eval).map
          fun x => Polynomial.X - Polynomial.C x).prod := by
        rw [hF_eq, Multiset.map_map]; rfl
      rw [hF_eq2, hgen]
      exact Multiset.nodup_iff_count_le_one.mp hnodup v₀
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hF_v₀
    have hq_ev : q.eval v₀ = 0 := by
      have := congrArg (fun p => (Polynomial.derivative p).eval v₀) hq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at this
      rw [hFd_v₀] at this; exact this.symm
    obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq_ev
    have hdvd2 : (Polynomial.X - Polynomial.C v₀) ^ 2 ∣ F :=
      ⟨q₂, by rw [hq, hq₂, pow_two]; ring⟩
    have hge2 : 2 ≤ F.rootMultiplicity v₀ :=
      (Polynomial.le_rootMultiplicity_iff hF_mon.ne_zero).mpr hdvd2
    omega
  -- Strong induction on r.natDegree: r ≠ 0 ∧ liftX r ∈ I → 1 ∈ I
  have hone_of_liftX : ∀ n : ℕ, ∀ r : Polynomial ℂ, r.natDegree = n → r ≠ 0 → liftX r ∈ I → (1 : A) ∈ I := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr_deg hr_ne hr_mem
      by_cases hn0 : n = 0
      · have hrC : r = Polynomial.C (r.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (hr_deg.trans hn0)
        have hrc : r.coeff 0 ≠ 0 := fun hc => hr_ne (by rw [hrC, hc, map_zero])
        have hC_mem : C (r.coeff 0) ∈ I := by
          have : liftX r = C (r.coeff 0) := by rw [hrC]; simp [liftX, Polynomial.coe_eval₂RingHom]
          rwa [← this]
        have h1 : C (r.coeff 0)⁻¹ * C (r.coeff 0) = (1 : A) := by
          rw [← map_mul, inv_mul_cancel₀ hrc, map_one]
        rw [← h1]
        exact I.mul_mem_left _ hC_mem
      · obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root r (by
          rw [Polynomial.degree_eq_natDegree hr_ne]; exact_mod_cast (by omega : r.natDegree ≠ 0))
        obtain ⟨r', hr'⟩ := Polynomial.dvd_iff_isRoot.mpr hu₀
        have hr'_ne : r' ≠ 0 := fun h0 => hr_ne (by rw [hr', h0, mul_zero])
        have hr'_deg : r'.natDegree < n := by
          have hmul_deg := congrArg Polynomial.natDegree hr'
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u₀) hr'_ne,
            Polynomial.natDegree_X_sub_C] at hmul_deg
          omega
        -- Show ∃ p ∈ I, evalX u₀ p = 1 via PID ideal Ideal.map (evalX u₀) I
        set J_id : Ideal (Polynomial ℂ) := Ideal.map (evalX u₀) I
        obtain ⟨g_gen, hg_gen⟩ := IsPrincipalIdealRing.principal J_id
        rw [Ideal.submodule_span_eq] at hg_gen
        have hH₀_in_J : evalX u₀ H₀ ∈ J_id := Ideal.mem_map_of_mem (evalX u₀) hH₀_mem
        have hH₀_u₀_ne : evalX u₀ H₀ ≠ 0 := by
          rw [evalX_curveResultant hf₀ hg₀ u₀]
          exact (Polynomial.monic_multiset_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero
        have hg_ne : g_gen ≠ 0 := by
          intro h0
          rw [hg_gen, h0, Ideal.span_singleton_zero] at hH₀_in_J
          exact hH₀_u₀_ne hH₀_in_J
        have hg_deg0 : g_gen.natDegree = 0 := by
          by_contra hpos
          obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_root g_gen (by
            rw [Polynomial.degree_eq_natDegree hg_ne]; exact_mod_cast hpos)
          have hall_van : ∀ P ∈ I, eval ![u₀, v₀] P = 0 := by
            intro P hP
            have hmemJ : evalX u₀ P ∈ Ideal.span {g_gen} := by
              rw [← hg_gen]; exact Ideal.mem_map_of_mem (evalX u₀) hP
            obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmemJ
            rw [← evalX_eval, hq, Polynomial.eval_mul, hv₀, zero_mul]
          exact hsmooth₀ ![u₀, v₀] (hall_van H₀ hH₀_mem)
            (hall_van (pderiv 0 H₀) hpderiv0_mem) (hall_van (pderiv 1 H₀) hpderiv1_mem)
        have hgC : g_gen = Polynomial.C (g_gen.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
        have hgc : g_gen.coeff 0 ≠ 0 := fun hc => hg_ne (by rw [hgC, hc, map_zero])
        have hone_in_J : (1 : Polynomial ℂ) ∈ J_id := by
          rw [hg_gen, Ideal.mem_span_singleton]
          exact ⟨Polynomial.C (g_gen.coeff 0)⁻¹, by
            conv_rhs => arg 1; rw [hgC]
            rw [← map_mul, mul_inv_cancel₀ hgc, map_one]⟩
        obtain ⟨p, hp_mem, hp_ev⟩ :=
          (Ideal.mem_map_iff_of_surjective (evalX u₀) (evalX_surjective u₀)).mp hone_in_J
        have h1sub : evalX u₀ (1 - p) = 0 := by rw [map_sub, map_one, hp_ev, sub_self]
        obtain ⟨q, hq⟩ := dvd_X0_sub_C_of_evalX_eq_zero u₀ h1sub
        have hlift_r' : liftX r' ∈ I := by
          have heq : liftX r' = liftX r' * p + liftX r * q := by
            have hlin : liftX (Polynomial.X - Polynomial.C u₀) = X 0 - C u₀ := by
              simp [liftX, Polynomial.coe_eval₂RingHom]
            calc liftX r'
                = liftX r' * p + liftX r' * (1 - p) := by ring
              _ = liftX r' * p + liftX r' * ((X 0 - C u₀) * q) := by rw [hq]
              _ = liftX r' * p + (liftX (Polynomial.X - Polynomial.C u₀) * liftX r') * q := by
                    rw [hlin]; ring
              _ = liftX r' * p + liftX r * q := by rw [← map_mul, ← hr']
          rw [heq]
          exact I.add_mem (I.mul_mem_left _ hp_mem) (I.mul_mem_right _ hr_mem)
        exact ih r'.natDegree hr'_deg r' rfl hr'_ne hlift_r'
  have hone : (1 : A) ∈ I := hone_of_liftX r_x.natDegree r_x rfl hrx_ne hrx_mem
  obtain ⟨R, hR⟩ := hone
  rw [map_one, mul_one] at hR
  exact ⟨f₀, g₀, R, hf₀, hg₀, hsurj₀, hR⟩

end AsymCurve
