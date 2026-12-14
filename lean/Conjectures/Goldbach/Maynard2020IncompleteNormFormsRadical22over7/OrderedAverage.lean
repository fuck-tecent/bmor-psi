import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.OrderedDispersion
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ActiveRate

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.OrderedAverage (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open Finset NumberField MaynardTruncated MaynardCrossing
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {H z : ℕ} {l B : ℝ}
  {r : Ideal (𝓞 K) → ℕ} {V : Finset (Ideal (𝓞 K))} {P : Ideal (𝓞 K)}

def extending (U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (B : ℝ)
    (V : Finset (Ideal (𝓞 K))) :=
  U.filter fun P => (∀ Q ∈ V, r P < r Q) ∧ B < (P.absNorm:ℝ) * (modulus V).absNorm

def extensions (K : Type) [Field K] [NumberField K] (H z : ℕ)
    (l B : ℝ) (r : Ideal (𝓞 K) → ℕ) :=
  (smallSets K H z l B).sigma (extending (pool K H z l) r B)

theorem mem_extensions :
    (⟨V,P⟩ : Σ _ : Finset (Ideal (𝓞 K)), Ideal (𝓞 K)) ∈ extensions K H z l B r ↔
    (V ⊆ pool K H z l ∧ ((modulus V).absNorm:ℝ) ≤ B) ∧
      P ∈ pool K H z l ∧ (∀ Q ∈ V, r P < r Q) ∧ B < (P.absNorm:ℝ)*(modulus V).absNorm := by
  simp only [extensions,mem_sigma,smallSets,extending,mem_filter,mem_powerset]

theorem extend_mem (hV : V ∈ smallSets K H z l B) (hP : P ∈ extending (pool K H z l) r B V) :
    insert P V ∈ crossingSets (pool K H z l) r B ∧
      P ∉ V ∧ modulus (insert P V) = P * modulus V ∧
      first (pool K H z l) r (P * modulus V) = (r P:WithTop ℕ) := by
  obtain ⟨⟨hs,hm⟩,hp,hmin,hhi⟩ := mem_extensions.mp (mem_sigma.mpr ⟨hV,hP⟩)
  have hn : P ∉ V := fun h => (lt_irrefl _) (hmin _ h)
  have ht : insert P V ⊆ pool K H z l := insert_subset hp hs
  have he : modulus (insert P V) = P * modulus V := prod_insert hn
  have hr (Q) (hq : Q ∈ insert P V) : r P ≤ r Q := by
    rcases mem_insert.mp hq with rfl | h
    · exact le_rfl
    · exact (hmin _ h).le
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr ht,P,mem_insert_self ..,hr,?_,?_⟩,hn,he,?_⟩
  · rw [erase_insert hn]
    simpa only [modulus,map_prod,Nat.cast_prod] using hm
  · rw [prod_insert hn]
    simpa only [modulus,map_prod,Nat.cast_prod] using hhi
  · rw [←he,first,active_modulus ht]
    apply le_antisymm (min_le (mem_image_of_mem r (mem_insert_self ..)))
    apply Finset.le_min
    intro a ha
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp ha
    exact WithTop.coe_le_coe.mpr (hr Q hq)

theorem extension_of_crossing (hr : Set.InjOn r ↑(pool K H z l))
    (hV : V ∈ crossingSets (pool K H z l) r B) :
    ∃ P ∈ V, V.erase P ∈ smallSets K H z l B ∧ P ∈ extending (pool K H z l) r B (V.erase P) := by
  obtain ⟨hs,P,hp,hmin,hlo,hhi⟩ := mem_filter.mp hV
  have hu := mem_powerset.mp hs
  refine ⟨P,hp,mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset P V).trans hu),?_⟩,
    mem_filter.mpr ⟨hu hp,?_,?_⟩⟩
  · simpa only [modulus,map_prod,Nat.cast_prod] using hlo
  · intro Q hq
    obtain ⟨hne,hQ⟩ := mem_erase.mp hq
    exact lt_of_le_of_ne (hmin Q hQ) (fun h => hne (hr (hu hQ) (hu hp) h.symm))
  · rw [← mul_prod_erase _ _ hp] at hhi
    simpa only [modulus,map_prod,Nat.cast_prod] using hhi

theorem sum_crossing_primes (hr : Set.InjOn r ↑(pool K H z l))
    (f : Ideal (𝓞 K) → WithTop ℕ → ℝ) :
    let U := pool K H z l
    (∑ D ∈ crossed U r B, parity U D * f D (first U r D)) =
      ∑ V ∈ smallSets K H z l B, (-1:ℝ)^(V.card+1) *
        ∑ P ∈ extending U r B V, f (P*modulus V) (r P) := by
  intro U
  have hm : Set.InjOn modulus (↑(crossingSets U r B) : Set (Finset (Ideal (𝓞 K)))) :=
    (modulus_injective K H z l).mono (fun _ h => (mem_filter.mp h).1)
  rw [crossed,sum_image hm]
  simp_rw [Finset.mul_sum]
  symm
  rw [Finset.sum_sigma']
  apply sum_bij (fun e _ => insert e.2 e.1)
  · intro e he
    obtain ⟨hv,hp⟩ := mem_sigma.mp he
    exact (extend_mem hv hp).1
  · rintro ⟨V,P⟩ he ⟨W,Q⟩ he' heq
    obtain ⟨hv,hp⟩ := mem_sigma.mp he
    obtain ⟨hw,hq⟩ := mem_sigma.mp he'
    obtain ⟨_,hn,hf,hf'⟩ := extend_mem hv hp
    obtain ⟨_,hn',hg,hg'⟩ := extend_mem hw hq
    have hh : P = Q := by
      apply hr (mem_filter.mp hp).1 (mem_filter.mp hq).1
      have heM := hf.symm.trans ((congrArg modulus heq).trans hg)
      exact WithTop.coe_injective (hf'.symm.trans ((congrArg (first U r) heM).trans hg'))
    subst Q
    change insert P V = insert P W at heq
    have hvw := congrArg (fun S : Finset (Ideal (𝓞 K)) => S.erase P) heq
    simp only [erase_insert hn,erase_insert hn'] at hvw
    rw [hvw]
  · intro V hV
    obtain ⟨P,hp,hv,hp'⟩ := extension_of_crossing hr hV
    exact ⟨⟨V.erase P,P⟩,mem_sigma.mpr ⟨hv,hp'⟩,insert_erase hp⟩
  · rintro ⟨V,P⟩ he
    obtain ⟨hv,hp⟩ := mem_sigma.mp he
    obtain ⟨ht,hn,hf,hf'⟩ := extend_mem hv hp
    have hs := mem_powerset.mp (mem_filter.mp ht).1
    dsimp only [parity,U]
    rw [active_modulus hs,card_insert_of_notMem hn,hf,hf']

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField CMGold MaynardOrderPartition MaynardTruncated MaynardCell
open MaynardMaximal MaynardComparison
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {β : Type*} {n k θ M H : ℕ} {a c : ℝ}

def prefixWeight (T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ)
    (J D : Ideal (𝓞 K)) : ℝ :=
  if D ∈ T ∧ first U r D ≤ first U r J then g D else 0

omit [NumberField K] in
theorem prefix_partition (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) {J : Ideal (𝓞 K)} (hJ : J ∈ S) :
    prefixWeight T U r g J =
      ∑ i ∈ range (depth S T+1), ∑ j ∈ blocks (depth S T) i,
        if J ∈ rowSet S T U r i j then windowWeight (columnSet S T U r i j) g else 0 := by
  funext D
  by_cases hd : D ∈ T
  · have he := order_indicator (position_lt S T U r D) (position_lt S T U r J) (g D)
    simp only [position_le_iff S T U r D hJ] at he
    simp only [prefixWeight,hd,true_and,he]
    simp only [Finset.sum_apply,ite_apply,Pi.zero_apply,rowSet,columnSet,windowWeight,mem_filter,
      hJ,hd,true_and]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hj : firstPosition S T U r J ∈ right i j <;> simp [hj]
  · simp [prefixWeight,Finset.sum_apply,ite_apply,windowWeight,columnSet,hd]

def averaging (B : Finset (Ideal (𝓞 K))) (p : Ideal (𝓞 K) → β) (z : ℕ) :
    (Ideal (𝓞 K) → ℝ) →ₗ[ℝ] (Ideal (𝓞 K) → ℝ) where
  toFun q := columnMean B p z q
  map_add' q u := by
    funext D
    simp only [columnMean,roughWeight,fiberMean,Pi.add_apply,sum_add_distrib,add_div]
    split <;> simp
  map_smul' c q := by
    funext D
    simp only [columnMean,roughWeight,fiberMean,Pi.smul_apply,smul_eq_mul,←mul_sum,
      RingHom.id_apply]
    split <;> simp [mul_div_assoc]

omit [NumberField K] in
theorem linear_partition (S T U B : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g w : Ideal (𝓞 K) → ℝ) (L : (Ideal (𝓞 K) → ℝ) →ₗ[ℝ] (Ideal (𝓞 K) → ℝ)) :
    (∑ J ∈ S, ∑ D ∈ B, L (prefixWeight T U r g J) D * w (D * J)) =
      ∑ i ∈ range (depth S T+1), ∑ j ∈ blocks (depth S T) i,
        bilinear (rowSet S T U r i j) B (fun _ => 1)
          (L (windowWeight (columnSet S T U r i j) g)) w := by
  let A := fun i j => rowSet S T U r i j
  let q := fun i j => L (windowWeight (columnSet S T U r i j) g)
  have he (J) (hJ : J ∈ S) :
      (∑ D ∈ B, L (prefixWeight T U r g J) D * w (D*J)) =
        ∑ i ∈ range (depth S T+1), ∑ j ∈ blocks (depth S T) i,
          if J ∈ A i j then (∑ D ∈ B, q i j D * w (D*J)) else 0 := by
    rw [prefix_partition S T U r g hJ]
    simp only [map_sum,Finset.sum_apply,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases h : J ∈ rowSet S T U r i j
    · simp only [h,ite_true,A,q]
    · simp only [h,ite_false,A,map_zero,Pi.zero_apply,zero_mul,sum_const_zero]
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter,show S.filter (fun J => J ∈ A i j) = A i j by
    ext J; simp [A,rowSet]]
  simp only [bilinear,one_mul,A,q]

theorem ordered_prefix {W : Finset (Ideal (𝓞 K))} {Y : ℕ} (hw : W ⊆ idealBall K Y)
    (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (g w : Ideal (𝓞 K) → ℝ) :
    orderedSum W S T U r g w =
      ∑ J ∈ S, ∑ D ∈ idealBall K Y, prefixWeight T U r g J D * windowWeight W w (D*J) := by
  rw [ordered_partition]
  symm
  refine (linear_partition S T U _ r g (windowWeight W w) LinearMap.id).trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (enlarge_columns hw ..).symm

def modelDifference (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (b : Fin (n-k) → Fin M)
    (H : ℕ) (a c : ℝ) (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (p : Ideal (𝓞 K) → β) (z : ℕ) : ℝ :=
  let B := idealBall K ⌊c*(H:ℝ)^n⌋₊
  let q := prefixWeight T U r g
  ∑ J ∈ S, ((∑ D ∈ B, columnMean B p z (q J) D * multiplicity hn E b H (D*J)) -
    rowModel K n k θ a c H (q J) J)

theorem linear_centered (S T U B : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g w : Ideal (𝓞 K) → ℝ) (p : Ideal (𝓞 K) → β) (z : ℕ) :
    (∑ J ∈ S, ∑ D ∈ B,
      (prefixWeight T U r g J D - columnMean B p z (prefixWeight T U r g J) D) * w (D*J)) =
      ∑ i ∈ range (depth S T+1), ∑ j ∈ blocks (depth S T) i,
        let q := windowWeight (columnSet S T U r i j) g
        bilinear (rowSet S T U r i j) B (fun _ => 1) (q - columnMean B p z q) w := by
  let L : Module.End ℝ (Ideal (𝓞 K) → ℝ) := LinearMap.id - averaging B p z
  have he (q : Ideal (𝓞 K) → ℝ) :
      L q = q - columnMean B p z q := rfl
  simpa only [he,Pi.sub_apply] using
    linear_partition S T U B r g w L

private theorem double_sub {α ι : Type*} (S : Finset α) (B : Finset ι)
    (u v q h : α → ι → ℝ) :
    (∑ J ∈ S, ∑ D ∈ B, q J D * (u J D - v J D)) -
      (∑ J ∈ S, ((∑ D ∈ B, h J D * u J D) - (∑ D ∈ B, q J D * v J D))) =
      ∑ J ∈ S, ∑ D ∈ B, (q J D - h J D) * u J D := by
  simp only [←sum_sub_distrib]
  apply sum_congr rfl
  exact fun J _ => sum_congr rfl fun _ _ => by ring

theorem centered_partition (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (p : Ideal (𝓞 K) → β) (z : ℕ) :
    let B := idealBall K ⌊c*(H:ℝ)^n⌋₊
    let q := fun i j => windowWeight (columnSet S T U r i j) g
    orderedSum (window K n a c H) S T U r g (discrepancy hn E b a c H) -
      modelDifference hn E b H a c S T U r g p z =
      ∑ i ∈ range (depth S T+1), ∑ j ∈ blocks (depth S T) i,
        bilinear (rowSet S T U r i j) B (fun _ => 1)
          (q i j - columnMean B p z (q i j)) (multiplicity hn E b H) := by
  intro B q
  have hw : window K n a c H ⊆ B := sdiff_subset
  rw [ordered_prefix hw,localized_discrepancy hn E ha hac hb hH]
  dsimp only [q,modelDifference,rowModel,Pi.sub_apply]
  exact (double_sub S B (fun J D => multiplicity hn E b H (D*J))
    (fun J D => modelWeight K n k θ a c H (D*J))
    (prefixWeight T U r g) (fun J => columnMean B p z (prefixWeight T U r g J))).trans
    (linear_centered S T U B r g (multiplicity hn E b H) p z)

end
end MaynardBilinear
