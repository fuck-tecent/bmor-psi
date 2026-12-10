import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleGramAssemble
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFinalInputs

namespace LiouvilleGenuineGram
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b2C Char2Chowla.Part29a Char2Chowla.Part29b
open Char2Chowla.Part29c1 Char2Chowla.Part29d LiouvilleFinalInputs LiouvilleGramAssemble LiouvilleGramBoxes
open LiouvilleUniformDual LiouvilleUniformDualBox
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (m : ℕ) : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance (m : ℕ) : Fintype (MonicDegK K m) := fintypeMonicDegK K m

private theorem box_cases {L k j : ℕ} (h d : Fin L → K[X]) (hd : ∀ i, (d i).Monic)
    {F G : K[X]} {c : K} (S : TDualAdmissibleSplitK h c F G k j) (base : K[X])
    (H : (∀ b : Bool, ∀ i, d i ∣ condPolyK F G b (split0K (h i))) →
      |(box h d F G base k : ℝ)| ≤ tdualSplitVdCRhsK S*(qK K:ℝ)^k) :
    |(box h d F G base k : ℝ)| ≤ tdualSplitVdCRhsK S*(qK K:ℝ)^k := by
  by_cases hh : ∀ b : Bool, ∀ i, d i ∣ condPolyK F G b (split0K (h i))
  · exact H hh
  obtain ⟨b,hb⟩ := not_forall.mp hh
  have hz : box h d F G base k = 0 := by
    apply sum_eq_zero
    intro x _
    unfold gramTerm
    cases b
    · change ¬ ∀ i, d i ∣ F+split0K (h i) at hb
      rw [masked_column h d hd F,ite_eq_right hb,zero_mul]
    · change ¬ ∀ i, d i ∣ G+split0K (h i) at hb
      rw [masked_column h d hd G,ite_eq_right hb,mul_zero]
  rw [hz, Int.cast_zero,abs_zero]
  exact mul_nonneg (tdualSplitVdCRhsK_nonneg S) (by positivity)

private theorem low {k : ℕ} (x : K[X] × K[X])
    (hx : x ∈ subBoxK ((k+1)/2) (k/2) 0) : (X * frobNormMapK x).natDegree ≤ k := by
  have hb : (k+1)/2=k/2 ∨ (k+1)/2=k/2+1 := by omega
  have h := (mem_subBoxK_zero_iff_frobNormMapK_mem hb x).mp hx
  rw [show (k+1)/2+k/2=k by omega] at h
  by_cases hz : frobNormMapK x = 0
  · simp [hz]
  rw [natDegree_mul X_ne_zero hz,natDegree_X]
  have := natDegree_lt_of_mem_degreeLTK h hz
  omega

private theorem mem_u {L : ℕ} (h : Fin L → K[X]) (i : Fin L) : split0K (h i) ∈ uShiftsK h :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

private theorem col_props {L : ℕ} (h : Fin L → K[X]) {F G : K[X]} {c : K}
    (hF : F.leadingCoeff=c) (hG : G.leadingCoeff=c)
    (hf : shiftMaxDegK h < F.natDegree) (hg : shiftMaxDegK h < G.natDegree)
    (b : Bool) (u : K[X]) (hu : u ∈ uShiftsK h) :
    (condPolyK F G b u).leadingCoeff=c ∧
      (condPolyK F G b u).natDegree=(if b then G.natDegree else F.natDegree) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  have hd := (splitK_deg_le_shiftMaxDegK h i).1
  cases b
  · have H := add_leadingCoeff_and_natDegree_eq (F₀ := F) (hd.trans_lt hf)
    exact ⟨H.1.trans hF,H.2⟩
  · have H := add_leadingCoeff_and_natDegree_eq (F₀ := G) (hd.trans_lt hg)
    exact ⟨H.1.trans hG,H.2⟩

omit [Fintype K] [CharP K 2] in
private theorem base_monic {m κ : ℕ} (hk : 1≤κ) (hm : 2*κ < m) (top : MonicDegK K (2*κ-1)) (a : K) :
    (top.1*X^(m-2*κ+1)+C a).Monic ∧ (top.1*X^(m-2*κ+1)+C a).natDegree=m := by
  have ht := top.2.1.mul (monic_X_pow (m-2*κ+1))
  have htd : (top.1*X^(m-2*κ+1)).natDegree=m := by
    rw [natDegree_mul top.2.1.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_X_pow,top.2.2]
    omega
  have hlt : (C a).degree < (top.1*X^(m-2*κ+1)).degree := by
    rw [degree_eq_natDegree ht.ne_zero,htd]
    have hmpos : 0 < m := by omega
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hmpos)
  exact ⟨ht.add_of_left hlt,by rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,htd]; omega),htd]⟩

set_option maxHeartbeats 1800000 in
/-- Genuine masked Gram correlations for each even and odd Frobenius fibre. -/
theorem gram_bounds {L : ℕ} (h : Fin L → K[X]) (hi : Function.Injective h) (hL : 1≤L) :
    GramBounds h hL := by
  constructor
  · intro N m hN p d hd F G _ _ _ hD S S₀ hR _ _ _
    obtain ⟨hDm,_,ht⟩ := modulus_data hd
    have hdmon (i : Fin L) := (ht i).1
    have hdX (i : Fin L) := (ht i).2.2.2
    have hκ := p.hκ1
    have hh := p.hmH
    have hpad := padded_shift h hL hN
    have hκj := p.hK2_le
    have hm : 1 ≤ m := by omega
    have hmax : shiftMaxDegK h < m := by omega
    have props := col_props h F.2.1 G.2.1 (by rwa [F.2.2]) (by rwa [G.2.2])
    have lc (b : Bool) (u : K[X]) (hu : u ∈ uShiftsK h) := (props b u hu).1
    have deg (b : Bool) (i : Fin L) : (condPolyK F.1 G.1 b (split0K (h i))).natDegree = m := by
      simpa [F.2.2,G.2.2] using (props b _ (mem_u h i)).2
    have B := even_bound h d F G hm (tdualSplitVdCRhsK S) (fun a => by
      apply box_cases h d hdmon S (C a)
      intro hdiv
      apply box_of_signs (⟨0,by omega⟩ : Fin L) h d hi hdmon one_ne_zero _ _ hdX lc S S₀ hR hdiv
        (fun b i => oddInfSignK K (LiouvilleGramSingle.modulus (d i) (condPolyK F.1 G.1 b (split0K (h i))) 1).natDegree)
      · intro _ _; rw [abs_oddInfSignK]
      · intro x hx b i
        let T := condPolyK F.1 G.1 b (split0K (h i))
        have hT : (C (1:K)⁻¹*T).Monic := monic_C_inv_mul_of_leadingCoeff one_ne_zero (lc b _ (mem_u h i))
        have he := natDegree_le_of_dvd ((effective_dvd (G := T) (dvd_refl (d i))).trans (hdX i)) hDm.ne_zero
        apply LiouvilleGramSingle.even_sign one_ne_zero (hdmon i) (hdiv b i) hT _ x
        · unfold shiftInput
          rw [deg]
          have hdv := (splitK_deg_le_shiftMaxDegK h i).2
          have hx' := low x hx
          have ha : (C a : K[X]).natDegree ≤ m-1 := by rw [natDegree_C]; omega
          have hz : (C a+X*frobNormMapK x).natDegree ≤ m-1 := (natDegree_add_le _ _).trans (max_le ha hx')
          exact ((natDegree_add_le _ _).trans (max_le hz (by omega))).trans_lt (by omega)
        · change (effective (d i) T).natDegree < T.natDegree
          have hdeg : T.natDegree=m := deg b i
          have hDj := hD.trans (min_le_right _ _)
          omega)
    simpa only [Int.cast_sum,gramTerm,Int.cast_mul] using (le_abs_self _).trans B
  · intro N m hN p d hd c F G hcF hcG hF hG _ hD S S₀ hR _ _ _
    obtain ⟨hDm,_,ht⟩ := modulus_data hd
    have hdmon (i : Fin L) := (ht i).1
    have hdX (i : Fin L) := (ht i).2.2.2
    have hκ := p.hκ1
    have hh := p.hmH
    have hpad := padded_shift h hL hN
    have hκj := p.hK2_le
    have hm : 2*p.κ₀ < m := by omega
    have hF0 : F.1 ≠ 0 := fun e => hF (Or.inl (Or.inl e))
    have hG0 : G.1 ≠ 0 := fun e => hG (Or.inl (Or.inl e))
    have hFge : m+1-p.κ₀ ≤ F.1.natDegree := le_of_not_gt (fun e => hF (Or.inl (Or.inr e)))
    have hGge : m+1-p.κ₀ ≤ G.1.natDegree := le_of_not_gt (fun e => hG (Or.inl (Or.inr e)))
    have hFlt := natDegree_lt_of_mem_degreeLTK F.2 hF0
    have hGlt := natDegree_lt_of_mem_degreeLTK G.2 hG0
    have props := col_props h hcF hcG (by omega) (by omega)
    have lc (b : Bool) (u : K[X]) (hu : u ∈ uShiftsK h) := (props b u hu).1
    have B := odd_bound h d F G hκ hm (tdualSplitVdCRhsK S) (fun top a => by
      let base := top.1*X^(m-2*p.κ₀+1)+C a
      have hbase := base_monic hκ hm top a
      apply box_cases h d hdmon S base
      intro hdiv
      apply box_of_signs (⟨0,by omega⟩ : Fin L) h d hi hdmon c.ne_zero _ _ hdX lc S S₀ hR hdiv
        (fun b i => let T := condPolyK F.1 G.1 b (split0K (h i));
          evenInfSignK ((X*base) /ₘ effective (d i) T) (C (c:K)*LiouvilleGramSingle.modulus (d i) T c))
      · intro _ _; exact (abs_evenInfSignK _ _).le
      · intro x hx b i
        let T := condPolyK F.1 G.1 b (split0K (h i))
        have hT : (C (c:K)⁻¹*T).Monic := monic_C_inv_mul_of_leadingCoeff c.ne_zero (lc b _ (mem_u h i))
        have he := natDegree_le_of_dvd ((effective_dvd (G := T) (dvd_refl (d i))).trans (hdX i)) hDm.ne_zero
        have hdeg : T.natDegree = (if b then G.1.natDegree else F.1.natDegree) := (props b _ (mem_u h i)).2
        have hgl : m+1-p.κ₀ ≤ T.natDegree := by rw [hdeg]; split <;> omega
        have hgu : T.natDegree ≤ m := by rw [hdeg]; split <;> omega
        have hDj := hD.trans (min_le_right _ _)
        apply LiouvilleGramSingle.odd_sign c.ne_zero (hdmon i) hT hbase.1 hbase.2 hgl hgu (by omega) x
        exact (natDegree_add_le _ _).trans (max_le (low x hx) (by have := (splitK_deg_le_shiftMaxDegK h i).2; omega)))
    simpa only [Int.cast_sum,gramTerm,Int.cast_mul] using (le_abs_self _).trans B

end LiouvilleGenuineGram
