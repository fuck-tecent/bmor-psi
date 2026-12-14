import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GroupTransfer

namespace RadicalSieve
open Finset Filter NumberField MaynardTruncated MaynardBilinear MaynardComparison CMGold
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n H z : ℕ} {δ τ v a c : ℝ}
variable {I D J : Ideal (𝓞 K)} {b s : Multiset ℕ} {A T : Finset (Ideal (𝓞 K))}

def splits (S T : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) :=
  T.filter fun D => ∃ J ∈ S, D*J = I

theorem pairTotal_eq (W S T : Finset (Ideal (𝓞 K))) (w : Ideal (𝓞 K) → ℝ)
    (ht : ∀ D ∈ T, D ≠ 0) :
    pairTotal W S T w = ∑ I ∈ W, ((splits S T I).card:ℝ) * w I := by
  unfold pairTotal PrimeSlices.rect
  simp only [splits,natCast_card_filter,sum_mul]
  rw [sum_comm (s:=W)]
  apply sum_congr rfl
  intro D hD
  have he : ((S.filter fun J => D*J ∈ W).image fun J => D*J) =
      W.filter (fun I => ∃ J ∈ S, D*J = I) := by
    ext I
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨J,⟨hj,hi⟩,rfl⟩
      exact ⟨hi,J,hj,rfl⟩
    rintro ⟨hi,J,hj,rfl⟩
    exact ⟨J,⟨hj,hi⟩,rfl⟩
  simp only [ite_mul,one_mul,zero_mul]
  rw [←sum_filter,← he,sum_image]
  exact fun _ _ _ _ h => mul_left_cancel₀ (ht D hD) h

theorem supp_group_sub (hd : D ∈ group K n H z v δ b) (hdI : D ∣ I) :
    supp H z v D ⊆ supp H z v I := by
  intro P hp
  have h := mem_supp.mp hp
  exact mem_supp.mpr ⟨h.1,h.2.trans hdI⟩

theorem sub_splits {S : Finset (Ideal (𝓞 K))}
    (hd : D ∈ splits S (group K n H z v δ b) I) :
    ∃ T ⊆ supp H z v I, shape (idx n H δ) T = b ∧ modulus T = D := by
  obtain ⟨hd,J,_,he⟩ := mem_filter.mp hd
  exact ⟨_,supp_group_sub hd ⟨J,he.symm⟩,group_shape hd,group_prod hd⟩

theorem splits_bound (S : Finset (Ideal (𝓞 K))) (n H z : ℕ)
    (v δ : ℝ) (b : Multiset ℕ) (I : Ideal (𝓞 K)) :
    (splits S (group K n H z v δ b) I).card ≤ 2^(supp H z v I).card := by
  rw [←card_powerset]
  apply le_trans _ (card_image_le (f:=modulus))
  apply card_le_card
  intro D hD
  obtain ⟨T,ht,_,he⟩ := sub_splits hD
  exact mem_image.mpr ⟨T,mem_powerset.mpr ht,he⟩

theorem comp_prod (ht : T ⊆ A) :
    modulus T * modulus (A \ T) = modulus A := by
  rw [mul_comm]
  exact prod_sdiff ht

theorem shape_of_split (hgood : modulus (supp H (cutoff H τ) (span n) I) = I)
    (hD : D ∈ splits (rowGroup K n H c τ δ s) (allGroup K n H τ δ b) I) :
    shape (idx n H δ) (supp H (cutoff H τ) (span n) I) = b + s := by
  obtain ⟨T,ht,he,hd⟩ := sub_splits hD
  obtain ⟨hD,J,hJ,h⟩ := mem_filter.mp hD
  have hq : modulus (supp H (cutoff H τ) (span n) I \ T) = J := by
    apply mul_left_cancel₀ (show D ≠ 0 from group_ne hD)
    conv_lhs => rw [←hd,comp_prod ht,hgood]
    exact h.symm
  have hs := shape_mono (idx n H δ) ht
  have he' := group_shape (mem_inter.mp hJ).2
  rw [←hq,supp_modulus (sdiff_subset.trans (supp_sub ..))] at he'
  rw [← shape_add _ ht,he,he']

theorem exact_splits (hi : I ∈ window K n a c H)
    (hgood : modulus (supp H (cutoff H τ) (span n) I) = I)
    (hshape : shape (idx n H δ) (supp H (cutoff H τ) (span n) I) = b + s) :
    (splits (rowGroup K n H c τ δ s) (allGroup K n H τ δ b) I).card =
      (b+s).powerset.count b := by
  let A := supp H (cutoff H τ) (span n) I
  let f : Ideal (𝓞 K) → ℕ := idx n H δ
  have hsub : A ⊆ pool K H (cutoff H τ) (span n) := supp_sub ..
  have he : splits (rowGroup K n H c τ δ s) (allGroup K n H τ δ b) I =
      (A.powerset.filter (fun T => shape f T = b)).image modulus := by
    ext D
    constructor
    · intro hd
      obtain ⟨T,ht,he,hd⟩ := sub_splits hd
      exact mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht,he⟩,hd⟩
    intro h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    have hs := mem_powerset.mp ht
    have hm := (comp_prod hs).trans hgood
    have hj : shape f (A \ T) = s := by
      have hc := (shape_add f hs).trans hshape
      rw [he] at hc
      exact add_left_cancel hc
    have hv : modulus (A \ T) ∈ group K n H (cutoff H τ) (span n) δ s :=
      mem_group.mpr ⟨_,sdiff_subset.trans hsub,hj,rfl⟩
    refine mem_filter.mpr ⟨mem_group.mpr ⟨_,hs.trans hsub,he,rfl⟩,_,
      mem_inter.mpr ⟨?_,hv⟩,hm⟩
    obtain ⟨h₀,h₁⟩ := mem_idealBall.mp (mem_sdiff.mp hi).1
    exact mem_idealBall.mpr ⟨group_ne hv,(Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h₀))
        (map_dvd Ideal.absNorm (show modulus (A \ T) ∣ I by rw [←hm];exact dvd_mul_left ..))).trans h₁⟩
  rw [he,card_image_of_injOn]
  · exact (split_count f A b).trans (by rw [show shape f A = b+s from hshape])
  exact (modulus_injective K H (cutoff H τ) (span n)).mono
    (fun _ h => mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp h).1).trans hsub))

def clean (z : ℕ) (I : Ideal (𝓞 K)) :=
  (primorial z).Coprime I.absNorm ∧ Squarefree I.absNorm

def bad (z : ℕ) (I : Ideal (𝓞 K)) :=
  (primorial z).Coprime I.absNorm ∧ ¬Squarefree I.absNorm

def pattern (n H : ℕ) (τ δ : ℝ) (I : Ideal (𝓞 K)) :=
  shape (idx n H δ) (supp H (cutoff H τ) (span n) I)

def classSum (n H : ℕ) (a c τ δ : ℝ) (s : Multiset ℕ) (w : Ideal (𝓞 K) → ℝ) : ℝ :=
  ∑ I ∈ window K n a c H with clean (cutoff H τ) I ∧ pattern n H τ δ I = s, w I

def badMass (W : Finset (Ideal (𝓞 K))) (z : ℕ) (w : Ideal (𝓞 K) → ℝ) :=
  ∑ I ∈ W with bad z I, |w I|

theorem clean_sq (h : clean z I) : Squarefree I := by
  intro P hp
  have hd := map_dvd Ideal.absNorm hp
  rw [map_mul] at hd
  have he := Ideal.absNorm_eq_one_iff.mp (Nat.isUnit_iff.mp (h.2 _ hd))
  rw [←Ideal.one_eq_top] at he
  rw [he]
  exact isUnit_one

theorem split_rough
    (hD : D ∈ splits (rowGroup K n H c τ δ s) (allGroup K n H τ δ b) I) :
    (primorial (cutoff H τ)).Coprime I.absNorm := by
  obtain ⟨hd,J,hj,rfl⟩ := mem_filter.mp hD
  rw [map_mul,Nat.coprime_mul_iff_right]
  exact ⟨group_coprime hd,group_coprime (mem_inter.mp hj).2⟩

theorem class_compare (hn : 0 < n) (hH : 1 < (H:ℝ)) (hτ : 0 < τ)
    (ha : 0 < a) (hac : a < c) (hc : c ≤ H)
    (δ : ℝ) (b s : Multiset ℕ) (w : Ideal (𝓞 K) → ℝ) :
    |pairTotal (window K n a c H) (rowGroup K n H c τ δ s) (allGroup K n H τ δ b) w -
      ((b+s).powerset.count b:ℝ) * classSum n H a c τ δ (b+s) w| ≤
      (2:ℝ)^(factorLimit n τ) * badMass (window K n a c H) (cutoff H τ) w := by
  rw [pairTotal_eq _ _ (allGroup K n H τ δ b) _ (fun _ h => group_ne h),classSum,badMass,sum_filter,sum_filter,
    mul_sum,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro I hi
  let C := splits (rowGroup K n H c τ δ s) (allGroup K n H τ δ b) I
  by_cases hcop : (primorial (cutoff H τ)).Coprime I.absNorm
  · by_cases hsq : Squarefree I.absNorm
    · have hclean : clean (cutoff H τ) I := ⟨hcop,hsq⟩
      have hneq : ¬ bad (cutoff H τ) I := fun h => h.2 hsq
      have hI : I ≠ ⊥ := (mem_idealBall.mp (mem_sdiff.mp hi).1).1
      have he := exact_product hI hcop (window_span hn hH ha hac hc hi) (clean_sq hclean)
      by_cases hh : pattern n H τ δ I = b+s
      · rw [if_neg hneq,if_pos ⟨hclean,hh⟩,exact_splits hi he hh]
        simp
      have hzero : splits (rowGroup K n H c τ δ s) (allGroup K n H τ δ b) I = ∅ :=
        eq_empty_of_forall_notMem fun _ hd => hh (shape_of_split he hd)
      rw [if_neg hneq,if_neg (fun h => hh h.2),hzero]
      simp
    have h' : bad (cutoff H τ) I := ⟨hcop,hsq⟩
    rw [if_pos h',if_neg (fun h => hsq h.1.2),mul_zero,sub_zero,abs_mul,Nat.abs_cast]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hb : C.card ≤ 2^(factorLimit n τ) := (splits_bound ..).trans
      (Nat.pow_le_pow_right (by decide) (supp_card hH hτ ha hac hc hi hcop (span n)))
    exact_mod_cast hb
  have hzero : splits (rowGroup K n H c τ δ s) (allGroup K n H τ δ b) I = ∅ :=
    eq_empty_of_forall_notMem fun _ hd => hcop (split_rough hd)
  rw [if_neg (fun h => hcop h.1.1),if_neg (fun h => hcop h.1),hzero]
  simp


end
end RadicalSieve
