import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Chain
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.PR.Residue

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/Main.lean
-/

open Polynomial

namespace RationalFibre.ThreeP
open RationalFibre.Path RationalFibre.Chart

universe u

variable {k : Type u} [Field k]


 
theorem chart_hyps [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G)
    {V : ValuationSubring (FunField k)} (hV : V ∈ poleSet F G) (D : ChartData V) :
    (∀ P : Poly2 k, P ≠ 0 → evPath (chartPsi D.m D.c D.K) P ≠ 0) ∧
    (∀ e : ℚ, 0 < e → (evPath (chartPsi D.m D.c D.K) F).coeff e = 0) ∧
    (∀ a : k, (evPath (chartPsi D.m D.c D.K) F).coeff 0 ≠ Polynomial.C a) ∧
    0 < degX (evPath (chartPsi D.m D.c D.K) G) := by
  have hFc : ∀ a : k, F ≠ MvPolynomial.C a := by
    intro a h0
    apply jac_ne_zero_of_isKeller hK
    rw [h0, jac_C_left]
  have hFin : (algebraMap (Poly2 k) (FunField k)) F ∈ baseField F := IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  have hFmem : (algebraMap (Poly2 k) (FunField k)) F ∈ V := hV.1 _ hFin
  refine ⟨fun P hP => (D.corC_ord P hP).1, (D.corC_mem F).1 hFmem, ?_, ?_⟩
  · intro a ha
    have h := D.corC_residue_zero F hFmem
    rw [ha, aeval_C, IsScalarTower.algebraMap_apply k (FunField k) D.L', ← map_sub] at h
    have h2 := PR.val_lt_one_of_map D h
    have hz := hz_of_baseField V hFc hV.1 (X - C a) (X_sub_C_ne_zero a)
    rw [map_sub, aeval_X, aeval_C] at hz
    rw [hz] at h2
    exact lt_irrefl _ h2
  · have h := mt (D.corC_mem G).2 hV.2
    push Not at h
    obtain ⟨e, he, hne⟩ := h
    exact lt_of_lt_of_le he (Path.le_degX (Finsupp.mem_support_iff.mpr hne))

section End

variable {V : ValuationSubring (FunField k)} (D : ChartData V)
  (hnz0 : ∀ P : Poly2 k, P ≠ 0 → evPath (chartPsi D.m D.c D.K) P ≠ 0)

 
lemma end_val {z : FunField k} (hz : z ≠ 0) :
    pathVal D.one_le_m D.c D.K hnz0 ((D.K : ℚ) / D.m) z = (D.unifV.ord z : ℚ) / D.m := by
  obtain ⟨P, Q, hQ, hPQ⟩ := ff_gen z
  have hP := num_ne_zero hz hQ hPQ
  rw [pathVal_frac D.one_le_m D.c D.K hnz0 _ hz hQ hPQ, ordPath, ordPath,
    pathPsi_end D.one_le_m]
  have hz' : z = (algebraMap (Poly2 k) (FunField k)) P * ((algebraMap (Poly2 k) (FunField k)) Q)⁻¹ := by
    rw [← hPQ, mul_inv_cancel_right₀ (iota_ne_zero hQ)]
  rw [hz', D.unifV.ord_mul (iota_ne_zero hP) (inv_ne_zero (iota_ne_zero hQ)),
    D.unifV.ord_inv (iota_ne_zero hQ)]
  push_cast
  rw [(D.corC_ord P hP).2, (D.corC_ord Q hQ).2]
  have hm : (D.m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D.one_le_m; omega)
  field_simp

lemma end_class_none {s : FunField k} (hs : s ∉ V) :
    inClass s (pathV D.one_le_m D.c D.K hnz0 ((D.K : ℚ) / D.m)) (none : Option k) := by
  have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ V.zero_mem)
  show pathV D.one_le_m D.c D.K hnz0 ((D.K : ℚ) / D.m) s < 0
  rw [pathV_eq D.one_le_m D.c D.K hnz0 _ hs0, end_val D hnz0 hs0, ← WithTop.coe_zero,
    WithTop.coe_lt_coe]
  have hord : D.unifV.ord s < 0 := by
    by_contra hc
    push Not at hc
    exact hs ((D.unifV.mem_iff hs0).2 hc)
  have h1 : (D.unifV.ord s : ℚ) < 0 := by exact_mod_cast hord
  have hm : (0 : ℚ) < D.m := by exact_mod_cast D.one_le_m
  exact div_neg_of_neg_of_pos h1 hm

lemma end_class_some {s : FunField k} (e : k) (hse : s - algebraMap k (FunField k) e ∈ V.nonunits)
    (hse0 : s - algebraMap k (FunField k) e ≠ 0) :
    inClass s (pathV D.one_le_m D.c D.K hnz0 ((D.K : ℚ) / D.m)) (some e) := by
  show 0 < pathV D.one_le_m D.c D.K hnz0 ((D.K : ℚ) / D.m) (s - algebraMap k (FunField k) e)
  rw [pathV_eq D.one_le_m D.c D.K hnz0 _ hse0, end_val D hnz0 hse0, ← WithTop.coe_zero,
    WithTop.coe_lt_coe]
  have hord : 0 < D.unifV.ord (s - algebraMap k (FunField k) e) :=
    (D.unifV.val_lt_one_iff hse0).1 (V.mem_nonunits_iff.1 hse)
  have h1 : (0 : ℚ) < D.unifV.ord (s - algebraMap k (FunField k) e) := by exact_mod_cast hord
  have hm : (0 : ℚ) < D.m := by exact_mod_cast D.one_le_m
  exact div_pos h1 hm

end End

section Meet

variable [IsAlgClosed k] [CharZero k]


 
theorem meet_case {F G : Poly2 k} (hK : IsKeller F G) {s : FunField k} (h : IsPureTwo k ((algebraMap (Poly2 k) (FunField k)) F) s)
    {m : ℕ} (hm : 0 < m) (c : ℕ → k) (K : ℕ)
    (hnz0 : ∀ P : Poly2 k, P ≠ 0 → evPath (chartPsi m c K) P ≠ 0)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) F).coeff e = 0)
    (hp : ∀ a : k, (evPath (chartPsi m c K) F).coeff 0 ≠ Polynomial.C a)
    (hQ : 0 < degX (evPath (chartPsi m c K) G)) (hF0 : F ≠ 0)
    (hup : ∀ α : ℚ, 0 ≤ α → α < (K : ℚ) / m → 0 < ordPath m c K α F)
    {a : Option k} (hM : Meets h (chartVPath hm c K hnz0 F hF0 hup) a) :
    F.totalDegree ∣ G.totalDegree ∨
      ∃ α₁ : ℚ, ppXStar m c K F G < α₁ ∧ α₁ < (K : ℚ) / m ∧
        (∀ z : FunField k, z ≠ 0 →
          zeta h z = ((pathVal hm c K hnz0 α₁ z / ordPath m c K α₁ F : ℚ) : WithTop ℚ)) ∧
        ∃ ε : ℚ, 0 < ε ∧ ∀ α, α₁ < α → α ≤ α₁ + ε → inClass s (pathV hm c K hnz0 α) a := by
  obtain ⟨α₁, h0, h1, hz, ε, hε, hcl⟩ := hM
  have hζ : ∀ z : FunField k, z ≠ 0 →
      zeta h z = ((pathVal hm c K hnz0 α₁ z / ordPath m c K α₁ F : ℚ) : WithTop ℚ) := by
    intro z hz0
    have := hz z hz0
    rw [chartVPath_val, pathVal_poly hm c K hnz0 α₁ hF0, neg_neg] at this
    exact this
  rw [chartVPath_αE] at h1
  rcases le_or_gt α₁ (ppXStar m c K F G) with hle | hlt
  · left
    have hG0 : G ≠ 0 := by
      intro h0
      have := (nonconst_of_keller hK).2
      rw [h0, MvPolynomial.totalDegree_zero] at this
      exact lt_irrefl 0 this
    obtain ⟨n, hn⟩ := zeta_int h (iota_ne_zero hG0)
    have e1 := hζ _ (iota_ne_zero hG0)
    rw [hn, pathVal_poly hm c K hnz0 α₁ hG0, WithTop.coe_eq_coe] at e1
    obtain ⟨-, -, h3, -, -⟩ := lemmaPP_keller hK hm K c hP hp hQ
    have hr := h3 α₁ h0 hle
    have hoF := upos_of_PP hm c K hK hP hp hQ α₁ h0 h1
    have hoG : ordPath m c K α₁ G = -(n : ℚ) * ordPath m c K α₁ F := by
      rw [e1, neg_div, neg_neg, div_mul_cancel₀ _ hoF.ne']
    rw [hoG] at hr
    have key : (G.totalDegree : ℚ) = F.totalDegree * (-(n : ℚ)) :=
      mul_left_cancel₀ hoF.ne' (by linear_combination -hr)
    have key' : (G.totalDegree : ℤ) = F.totalDegree * (-n) := by exact_mod_cast key
    exact Int.natCast_dvd_natCast.mp ⟨-n, key'⟩
  · right
    exact ⟨α₁, hlt, h1, hζ, ε, hε, fun α ha hb => hcl α ha hb⟩

 
theorem pair_false {F G : Poly2 k} (hK : IsKeller F G) {s : FunField k} (h : IsPureTwo k ((algebraMap (Poly2 k) (FunField k)) F) s)
    {m₁ : ℕ} (hm₁ : 0 < m₁) (c₁ : ℕ → k) (K₁ : ℕ)
    (hnz₁ : ∀ P : Poly2 k, P ≠ 0 → evPath (chartPsi m₁ c₁ K₁) P ≠ 0)
    (hP₁ : ∀ e : ℚ, 0 < e → (evPath (chartPsi m₁ c₁ K₁) F).coeff e = 0)
    (hp₁ : ∀ a : k, (evPath (chartPsi m₁ c₁ K₁) F).coeff 0 ≠ Polynomial.C a)
    (hQ₁ : 0 < degX (evPath (chartPsi m₁ c₁ K₁) G))
    {m₂ : ℕ} (hm₂ : 0 < m₂) (c₂ : ℕ → k) (K₂ : ℕ)
    (hnz₂ : ∀ P : Poly2 k, P ≠ 0 → evPath (chartPsi m₂ c₂ K₂) P ≠ 0)
    (hP₂ : ∀ e : ℚ, 0 < e → (evPath (chartPsi m₂ c₂ K₂) F).coeff e = 0)
    (hp₂ : ∀ a : k, (evPath (chartPsi m₂ c₂ K₂) F).coeff 0 ≠ Polynomial.C a)
    (hQ₂ : 0 < degX (evPath (chartPsi m₂ c₂ K₂) G))
    {a b : Option k} (hab : a ≠ b)
    (ha : ∃ α₁ : ℚ, ppXStar m₁ c₁ K₁ F G < α₁ ∧ α₁ < (K₁ : ℚ) / m₁ ∧
        (∀ z : FunField k, z ≠ 0 →
          zeta h z = ((pathVal hm₁ c₁ K₁ hnz₁ α₁ z / ordPath m₁ c₁ K₁ α₁ F : ℚ) : WithTop ℚ)) ∧
        ∃ ε : ℚ, 0 < ε ∧ ∀ α, α₁ < α → α ≤ α₁ + ε → inClass s (pathV hm₁ c₁ K₁ hnz₁ α) a)
    (hb : ∃ α₁ : ℚ, ppXStar m₂ c₂ K₂ F G < α₁ ∧ α₁ < (K₂ : ℚ) / m₂ ∧
        (∀ z : FunField k, z ≠ 0 →
          zeta h z = ((pathVal hm₂ c₂ K₂ hnz₂ α₁ z / ordPath m₂ c₂ K₂ α₁ F : ℚ) : WithTop ℚ)) ∧
        ∃ ε : ℚ, 0 < ε ∧ ∀ α, α₁ < α → α ≤ α₁ + ε → inClass s (pathV hm₂ c₂ K₂ hnz₂ α) b) :
    False := by
  obtain ⟨α₁, hx1, hE1, hζ1, ε1, hε1, hcl1⟩ := ha
  obtain ⟨α₂, hx2, hE2, hζ2, ε2, hε2, hcl2⟩ := hb
  have hx0 : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.X 0 : Poly2 k) ≠ 0 := iota_ne_zero (MvPolynomial.X_ne_zero 0)
  obtain ⟨n, hn⟩ := zeta_int h hx0
  have hα0 : 0 ≤ α₁ := (lemmaPP_keller hK hm₁ K₁ c₁ hP₁ hp₁ hQ₁).1.1.trans hx1.le
  have hoF := upos_of_PP hm₁ c₁ K₁ hK hP₁ hp₁ hQ₁ α₁ hα0 hE1
  have hn' : (n : ℚ) = -1 / ordPath m₁ c₁ K₁ α₁ F := by
    have := hζ1 _ hx0
    rw [hn, pathVal_poly hm₁ c₁ K₁ hnz₁ α₁ (MvPolynomial.X_ne_zero 0), ordPath_X0,
      WithTop.coe_eq_coe] at this
    exact this
  have hnneg : n < 0 := by
    have : (n : ℚ) < 0 := by
      rw [hn']
      exact div_neg_of_neg_of_pos (by norm_num) hoF
    exact_mod_cast this
  obtain ⟨d, hdn⟩ : ∃ d : ℕ, (d : ℤ) = -n := ⟨(-n).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hd1 : 1 ≤ d := by omega
  have hzx : zeta h ((algebraMap (Poly2 k) (FunField k)) (MvPolynomial.X 0)) = ((-(d : ℚ) : ℚ) : WithTop ℚ) := by
    rw [hn]
    congr 1
    have : (d : ℚ) = -(n : ℚ) := by exact_mod_cast hdn
    linarith
  obtain ⟨A, B, hA0, -, hAB, hlt⟩ := residue_rep h hx0 hzx
  obtain ⟨Na, Da, la, ca, hla, hNDa, hnca, heqa, hpa⟩ :=
    chain hm₁ c₁ K₁ hnz₁ hK h hP₁ hp₁ hQ₁ hx1 hE1 hζ1 hε1 hcl1 hzx hlt
  obtain ⟨Nb, Db, lb, cb, hlb, hNDb, hncb, heqb, hpb⟩ :=
    chain hm₂ c₂ K₂ hnz₂ hK h hP₂ hp₂ hQ₂ hx2 hE2 hζ2 hε2 hcl2 hzx hlt
  exact comp_two hd1 hA0 hAB hab hla hlb hNDa hNDb hnca hncb heqa heqb hpa hpb

 
theorem threeP_norm {F G : Poly2 k} (hK : IsKeller F G) {s : FunField k} (h : IsPureTwo k ((algebraMap (Poly2 k) (FunField k)) F) s)
    {V₀ V₁ V₂ : ValuationSubring (FunField k)}
    (hV₀ : V₀ ∈ poleSet F G) (hV₁ : V₁ ∈ poleSet F G) (hV₂ : V₂ ∈ poleSet F G)
    (hx₀ : xF k ∉ V₀) (hyx₀ : yF k / xF k ∈ V₀) (hx₁ : xF k ∉ V₁) (hyx₁ : yF k / xF k ∈ V₁)
    (hx₂ : xF k ∉ V₂) (hyx₂ : yF k / xF k ∈ V₂)
    (hs₀ : s ∈ V₀.nonunits) (hs₁ : s - 1 ∈ V₁.nonunits) (hs₂ : s ∉ V₂) :
    F.totalDegree ∣ G.totalDegree := by
  have hFc : ∀ a : k, F ≠ MvPolynomial.C a := by
    intro a h0
    apply jac_ne_zero_of_isKeller hK
    rw [h0, jac_C_left]
  have hF0 : F ≠ 0 := by
    have := hFc 0
    rwa [MvPolynomial.C_0] at this
  obtain ⟨D₀⟩ := lemmaC_of_baseField V₀ hFc hV₀.1 hx₀ hyx₀
  obtain ⟨D₁⟩ := lemmaC_of_baseField V₁ hFc hV₁.1 hx₁ hyx₁
  obtain ⟨D₂⟩ := lemmaC_of_baseField V₂ hFc hV₂.1 hx₂ hyx₂
  obtain ⟨hnz₀, hP₀, hp₀, hQ₀⟩ := chart_hyps hK hV₀ D₀
  obtain ⟨hnz₁, hP₁, hp₁, hQ₁⟩ := chart_hyps hK hV₁ D₁
  obtain ⟨hnz₂, hP₂, hp₂, hQ₂⟩ := chart_hyps hK hV₂ D₂
  have hm₀ : 0 < D₀.m := D₀.one_le_m
  have hm₁ : 0 < D₁.m := D₁.one_le_m
  have hm₂ : 0 < D₂.m := D₂.one_le_m
  have hup₀ := upos_of_PP hm₀ D₀.c D₀.K hK hP₀ hp₀ hQ₀
  have hup₁ := upos_of_PP hm₁ D₁.c D₁.K hK hP₁ hp₁ hQ₁
  have hup₂ := upos_of_PP hm₂ D₂.c D₂.K hK hP₂ hp₂ hQ₂
  have hsub : ∀ e : k, s - algebraMap k (FunField k) e ≠ 0 := fun e =>
    (AddValuation.ne_top_iff (zeta h)).mp (by rw [zeta_t_sub h]; exact WithTop.zero_ne_top)
  have hE₀ : inClass s ((chartVPath hm₀ D₀.c D₀.K hnz₀ F hF0 hup₀).v
      (chartVPath hm₀ D₀.c D₀.K hnz₀ F hF0 hup₀).αE) (some (0 : k)) := by
    rw [chartVPath_v, chartVPath_αE]
    exact end_class_some D₀ hnz₀ 0 (by rw [map_zero, sub_zero]; exact hs₀) (hsub 0)
  have hE₁ : inClass s ((chartVPath hm₁ D₁.c D₁.K hnz₁ F hF0 hup₁).v
      (chartVPath hm₁ D₁.c D₁.K hnz₁ F hF0 hup₁).αE) (some (1 : k)) := by
    rw [chartVPath_v, chartVPath_αE]
    exact end_class_some D₁ hnz₁ 1 (by rw [map_one]; exact hs₁) (hsub 1)
  have hE₂ : inClass s ((chartVPath hm₂ D₂.c D₂.K hnz₂ F hF0 hup₂).v
      (chartVPath hm₂ D₂.c D₂.K hnz₂ F hF0 hup₂).αE) (none : Option k) := by
    rw [chartVPath_v, chartVPath_αE]
    exact end_class_none D₂ hnz₂ hs₂
  have h01 : (some (0 : k)) ≠ some 1 := by simp
  have h02 : (some (0 : k)) ≠ none := by simp
  have h12 : (some (1 : k)) ≠ none := by simp
  have hb0 : (chartVPath hm₁ D₁.c D₁.K hnz₁ F hF0 hup₁).v 0 =
      (chartVPath hm₀ D₀.c D₀.K hnz₀ F hF0 hup₀).v 0 := by
    rw [chartVPath_v, chartVPath_v]
    exact pathV_zero_eq hm₁ D₁.c D₁.K hnz₁ hm₀ D₀.c D₀.K hnz₀
  have hc0 : (chartVPath hm₂ D₂.c D₂.K hnz₂ F hF0 hup₂).v 0 =
      (chartVPath hm₀ D₀.c D₀.K hnz₀ F hF0 hup₀).v 0 := by
    rw [chartVPath_v, chartVPath_v]
    exact pathV_zero_eq hm₂ D₂.c D₂.K hnz₂ hm₀ D₀.c D₀.K hnz₀
  rcases twoMeet h h01 h02 h12 (chartVPath hm₀ D₀.c D₀.K hnz₀ F hF0 hup₀)
      (chartVPath hm₁ D₁.c D₁.K hnz₁ F hF0 hup₁) (chartVPath hm₂ D₂.c D₂.K hnz₂ F hF0 hup₂)
      _ ((chartVPath hm₀ D₀.c D₀.K hnz₀ F hF0 hup₀).triv 0) rfl hb0 hc0 hE₀ hE₁ hE₂ with
    ⟨Ma, Mb⟩ | ⟨Ma, Mb⟩ | ⟨Ma, Mb⟩
  · rcases meet_case hK h hm₀ D₀.c D₀.K hnz₀ hP₀ hp₀ hQ₀ hF0 hup₀ Ma with hd | ha
    · exact hd
    rcases meet_case hK h hm₁ D₁.c D₁.K hnz₁ hP₁ hp₁ hQ₁ hF0 hup₁ Mb with hd | hb
    · exact hd
    exact (pair_false hK h hm₀ D₀.c D₀.K hnz₀ hP₀ hp₀ hQ₀ hm₁ D₁.c D₁.K hnz₁ hP₁ hp₁ hQ₁
      h01 ha hb).elim
  · rcases meet_case hK h hm₀ D₀.c D₀.K hnz₀ hP₀ hp₀ hQ₀ hF0 hup₀ Ma with hd | ha
    · exact hd
    rcases meet_case hK h hm₂ D₂.c D₂.K hnz₂ hP₂ hp₂ hQ₂ hF0 hup₂ Mb with hd | hb
    · exact hd
    exact (pair_false hK h hm₀ D₀.c D₀.K hnz₀ hP₀ hp₀ hQ₀ hm₂ D₂.c D₂.K hnz₂ hP₂ hp₂ hQ₂
      h02 ha hb).elim
  · rcases meet_case hK h hm₁ D₁.c D₁.K hnz₁ hP₁ hp₁ hQ₁ hF0 hup₁ Ma with hd | ha
    · exact hd
    rcases meet_case hK h hm₂ D₂.c D₂.K hnz₂ hP₂ hp₂ hQ₂ hF0 hup₂ Mb with hd | hb
    · exact hd
    exact (pair_false hK h hm₁ D₁.c D₁.K hnz₁ hP₁ hp₁ hQ₁ hm₂ D₂.c D₂.K hnz₂ hP₂ hp₂ hQ₂
      h12 ha hb).elim

end Meet

end RationalFibre.ThreeP
