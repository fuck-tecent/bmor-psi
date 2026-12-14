import Conjectures.Legendre.RichertWeightFloor.PrimeEndpoint
import Mathlib

section PartBadSignatures

open Finset
open scoped BigOperators

namespace LegendreFloor.RedA

noncomputable section

variable {α : Type*} [DecidableEq α]

def signatureMass (w : α → ℝ) (A : Finset α) : ℝ := ∏ a ∈ A, w a

def familyMass (w : α → ℝ) (B : Finset (Finset α)) : ℝ :=
  ∑ A ∈ B, signatureMass w A

def extensionMass (w : α → ℝ) (B : Finset (Finset α)) (A : Finset α) : ℝ :=
  ∑ C ∈ B.filter (A ⊂ ·), signatureMass w (C \ A)

omit [DecidableEq α] in
private theorem signatureMass_nonneg {w : α → ℝ} (hw : ∀ p, 0 ≤ w p) (A : Finset α) :
    0 ≤ signatureMass w A := prod_nonneg fun p _ => hw p

theorem signatureMass_split (w : α → ℝ) {A C : Finset α} (h : A ⊆ C) :
    signatureMass w A * signatureMass w (C \ A) = signatureMass w C := by
  unfold signatureMass
  rw [mul_comm, ← prod_union disjoint_sdiff_self_left, sdiff_union_of_subset h]

def addBad (w : α → ℝ) (S B : Finset (Finset α)) (δ : ℝ) : Finset (Finset α) :=
  B ∪ S.filter fun A => δ < extensionMass w B A

def badStages (w : α → ℝ) (S B : Finset (Finset α)) (δ : ℝ) : ℕ → Finset (Finset α)
  | 0 => B
  | n + 1 => addBad w S (badStages w S B δ n) δ

theorem badStages_subset (w : α → ℝ) (S B : Finset (Finset α)) (δ : ℝ) (n : ℕ) :
    badStages w S B δ n ⊆ badStages w S B δ (n+1) := by
  exact subset_union_left

theorem badStages_within {w : α → ℝ} {S B : Finset (Finset α)} {δ : ℝ}
    (hB : B ⊆ S) (n : ℕ) : badStages w S B δ n ⊆ S := by
  induction n with
  | zero => exact hB
  | succ n ih => exact union_subset ih (filter_subset _ _)

private theorem filter_ssubset_witness {A : Finset α} {B C : Finset (Finset α)}
    (hBC : B ⊆ C) (h : B.filter (A ⊂ ·) ≠ C.filter (A ⊂ ·)) :
    ∃ J, J ∈ C ∧ J ∉ B ∧ A ⊂ J := by
  have hf : B.filter (A ⊂ ·) ⊆ C.filter (A ⊂ ·) := filter_subset_filter _ hBC
  obtain ⟨J, hJ, hnJ⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hf,h⟩)
  refine ⟨J, (mem_filter.mp hJ).1, ?_, (mem_filter.mp hJ).2⟩
  exact fun hJB => hnJ (mem_filter.mpr ⟨hJB,(mem_filter.mp hJ).2⟩)

private theorem new_bad_height {w : α → ℝ} {S B : Finset (Finset α)} {δ : ℝ} {D : ℕ}
    (hδ : 0 ≤ δ) (hB : B ⊆ S) (hD : ∀ A ∈ S, A.card ≤ D) (n : ℕ) (A : Finset α)
    (hnew : A ∈ badStages w S B δ (n+1)) (hold : A ∉ badStages w S B δ n) :
    A.card + n < D := by
  induction n generalizing A with
  | zero =>
    have hpos : δ < extensionMass w B A :=
      (mem_filter.mp ((mem_union.mp hnew).resolve_left hold)).2
    have hne : (B.filter (A ⊂ ·)).Nonempty := by
      by_contra hh
      have ht : B.filter (A ⊂ ·) = ∅ := not_nonempty_iff_eq_empty.mp hh
      rw [extensionMass,ht,sum_empty] at hpos
      linarith
    obtain ⟨J,hJ⟩ := hne
    have hlt := card_lt_card (mem_filter.mp hJ).2
    have hle := hD J (hB (mem_filter.mp hJ).1)
    omega
  | succ n ih =>
    obtain ⟨hAS,hnew'⟩ := mem_filter.mp ((mem_union.mp hnew).resolve_left hold)
    have hold' : extensionMass w (badStages w S B δ n) A ≤ δ := by
      by_contra hh
      exact hold (mem_union_right _ (mem_filter.mpr ⟨hAS,lt_of_not_ge hh⟩))
    have hne : (badStages w S B δ n).filter (A ⊂ ·) ≠
        (badStages w S B δ (n+1)).filter (A ⊂ ·) := by
      intro h
      unfold extensionMass at hnew' hold'
      rw [h] at hold'
      linarith
    obtain ⟨J,hJ,hnJ,hAJ⟩ := filter_ssubset_witness (badStages_subset w S B δ n) hne
    have hh := ih J hJ hnJ
    have hs := card_lt_card hAJ
    omega

theorem extensionMass_le_at_stable {w : α → ℝ} {S B : Finset (Finset α)} {δ : ℝ} {D : ℕ}
    (hδ : 0 ≤ δ) (hB : B ⊆ S) (hD : ∀ A ∈ S, A.card ≤ D) {A : Finset α}
    (hA : A ∈ S) (ha : A ∉ badStages w S B δ D) :
    extensionMass w (badStages w S B δ D) A ≤ δ := by
  by_contra hh
  have hn : A ∈ badStages w S B δ (D+1) :=
    mem_union_right _ (mem_filter.mpr ⟨hA,lt_of_not_ge hh⟩)
  have hc := new_bad_height hδ hB hD D A hn ha
  omega

private theorem extensionMass_sum_le {w : α → ℝ} {S B : Finset (Finset α)} {D : ℕ}
    (hw : ∀ p, 0 ≤ w p) (hD : ∀ A ∈ B, A.card ≤ D) :
    ∑ A ∈ S, signatureMass w A * extensionMass w B A ≤ 2^D * familyMass w B := by
  unfold extensionMass familyMass
  simp only [mul_sum, sum_filter, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_le_sum
  intro C hC
  rw [← sum_filter]
  calc
    ∑ A ∈ S.filter (· ⊂ C), signatureMass w A * signatureMass w (C \ A) =
        ((S.filter (· ⊂ C)).card : ℝ) * signatureMass w C := by
      calc
        ∑ A ∈ S.filter (· ⊂ C), signatureMass w A * signatureMass w (C \ A) =
            ∑ _A ∈ S.filter (· ⊂ C), signatureMass w C := by
          apply sum_congr rfl
          intro A hA
          exact signatureMass_split _ (mem_filter.mp hA).2.le
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (signatureMass_nonneg hw C)
      have hsub : S.filter (· ⊂ C) ⊆ C.powerset :=
        fun A hA => mem_powerset.mpr (mem_filter.mp hA).2.le
      have hb : (S.filter (· ⊂ C)).card ≤ 2^D := by
        apply (card_le_card hsub).trans
        rw [card_powerset]
        exact pow_le_pow_right₀ (by decide) (hD C hC)
      exact_mod_cast hb

private theorem familyMass_addBad_le {w : α → ℝ} {S B : Finset (Finset α)}
    {δ : ℝ} {D : ℕ} (hw : ∀ p, 0 ≤ w p) (hδ : 0 < δ)
    (hD : ∀ A ∈ B, A.card ≤ D) :
    familyMass w (addBad w S B δ) ≤ (1+2^D/δ) * familyMass w B := by
  let T := S.filter fun A => δ < extensionMass w B A
  have hcharge : δ * familyMass w T ≤ 2^D * familyMass w B := by
    apply le_trans _ (extensionMass_sum_le (S := S) hw hD)
    unfold familyMass
    rw [mul_sum]
    calc
      ∑ A ∈ T, δ * signatureMass w A ≤ ∑ A ∈ T, signatureMass w A * extensionMass w B A := by
        apply sum_le_sum
        intro A hA
        rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_left (mem_filter.mp hA).2.le (signatureMass_nonneg hw A)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => by
        apply mul_nonneg (signatureMass_nonneg hw A)
        exact sum_nonneg fun C _ => signatureMass_nonneg hw (C \ A)
  have hcost : familyMass w T ≤ 2^D / δ * familyMass w B := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
    exact hcharge
  have hunion : familyMass w (B ∪ T) ≤ familyMass w B + familyMass w T := by
    unfold familyMass
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun A _ => signatureMass_nonneg hw A)
  unfold addBad
  calc
    familyMass w (B ∪ T) ≤ familyMass w B + familyMass w T := hunion
    _ ≤ familyMass w B + (2^D/δ)*familyMass w B := add_le_add_right hcost _
    _ = _ := by ring

theorem badStages_mass_le {w : α → ℝ} {S B : Finset (Finset α)} {δ : ℝ} {D : ℕ}
    (hw : ∀ p, 0 ≤ w p) (hδ : 0 < δ) (hB : B ⊆ S) (hD : ∀ A ∈ S, A.card ≤ D)
    (n : ℕ) : familyMass w (badStages w S B δ n) ≤ (1+2^D/δ)^n * familyMass w B := by
  induction n with
  | zero => simp [badStages]
  | succ n ih =>
    have hstep := familyMass_addBad_le (S := S) (B := badStages w S B δ n) hw hδ
      (fun A hA => hD A (badStages_within hB n hA))
    have hc : 0 ≤ 1+(2:ℝ)^D/δ := by positivity
    calc
      familyMass w (badStages w S B δ (n+1)) ≤
          (1+2^D/δ)*familyMass w (badStages w S B δ n) := hstep
      _ ≤ (1+2^D/δ)*((1+2^D/δ)^n*familyMass w B) := mul_le_mul_of_nonneg_left ih hc
      _ = _ := by rw [pow_succ]; ring

theorem badStages_contains {w : α → ℝ} {S B : Finset (Finset α)} {δ : ℝ} (n : ℕ) :
    B ⊆ badStages w S B δ n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact ih.trans (badStages_subset w S B δ n)

omit [DecidableEq α] in
theorem familyMass_nonneg {w : α → ℝ} (hw : ∀ p, 0 ≤ w p) (S : Finset (Finset α)) :
    0 ≤ familyMass w S := sum_nonneg fun A _ => signatureMass_nonneg hw A

omit [DecidableEq α] in
theorem familyMass_mono {w : α → ℝ} (hw : ∀ p, 0 ≤ w p) {S B : Finset (Finset α)}
    (h : S ⊆ B) : familyMass w S ≤ familyMass w B :=
  sum_le_sum_of_subset_of_nonneg h fun A _ _ => signatureMass_nonneg hw A

theorem familyMass_union_le {w : α → ℝ} (hw : ∀ p, 0 ≤ w p) (S T : Finset (Finset α)) :
    familyMass w (S ∪ T) ≤ familyMass w S+familyMass w T := by
  unfold familyMass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun A _ => signatureMass_nonneg hw A)

theorem familyMass_biUnion_le {κ : Type*} {w : α → ℝ} (hw : ∀ p, 0 ≤ w p)
    (J : Finset κ) (F : κ → Finset (Finset α)) :
    familyMass w (J.biUnion F) ≤ ∑ j ∈ J, familyMass w (F j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [familyMass]
  | @insert j J hj ih =>
    rw [biUnion_insert, sum_insert hj]
    exact (familyMass_union_le hw _ _).trans (add_le_add_right ih _)

theorem rowForbidden_downward_eventually {w : ℕ → α → ℝ}
    {S B : ℕ → Finset (Finset α)} {D : ℕ} {δ ε : ℝ}
    (hw : ∀ n p, 0 ≤ w n p) (hδ : 0 < δ) (hε : 0 < ε)
    (hB : ∀ᶠ n : ℕ in Filter.atTop, B n ⊆ S n)
    (hD : ∀ᶠ n : ℕ in Filter.atTop, ∀ A ∈ S n, A.card ≤ D)
    (h : ∀ t > 0, ∀ᶠ n : ℕ in Filter.atTop, familyMass (w n) (B n) < t) :
    ∀ᶠ n : ℕ in Filter.atTop, familyMass (w n) (badStages (w n) (S n) (B n) δ D) < ε := by
  let K : ℝ := (1+(2:ℝ)^D/δ)^D
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [h (ε/K) (div_pos hε hK), hB, hD] with n hn hBn hDn
  have hc := badStages_mass_le (hw n) hδ hBn hDn D
  have hl : K * familyMass (w n) (B n) < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp hn
  exact hc.trans_lt hl

theorem badUnionMass_le_of_subset {w : α → ℝ} {S B : Finset (Finset α)} {δ : ℝ} {D : ℕ}
    (hw : ∀ p, 0 ≤ w p) (hδ : 0 ≤ δ) (hB : B ⊆ S) (hD : ∀ A ∈ S, A.card ≤ D)
    (A : Finset α) (hsub : ∀ W ⊆ A, W ∈ S) (hgood : ∀ W ⊆ A, W ∉ badStages w S B δ D)
    {F : Finset (Finset α)} (hF' : F ⊆ badStages w S B δ D) :
    ∑ C ∈ F, signatureMass w (A ∪ C) ≤
        (2^A.card : ℝ) * δ * signatureMass w A := by
  have hnon (W : Finset α) (hW : W ∈ A.powerset) :
      ∑ C ∈ F.filter (fun C => A ∩ C = W), signatureMass w (A ∪ C) ≤
        δ * signatureMass w A := by
    have hWA : W ⊆ A := mem_powerset.mp hW
    have hF : F.filter (fun C => A ∩ C = W) ⊆ (badStages w S B δ D).filter (W ⊂ ·) := by
      intro C hC
      obtain ⟨hCF,hCW⟩ := mem_filter.mp hC
      refine mem_filter.mpr ⟨hF' hCF,Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩⟩
      · rw [← hCW]
        exact inter_subset_right
      · rintro rfl
        exact hgood W hWA (hF' hCF)
    have heq : ∑ C ∈ F.filter (fun C => A ∩ C = W), signatureMass w (A ∪ C) =
        signatureMass w A * ∑ C ∈ F.filter (fun C => A ∩ C = W), signatureMass w (C \ W) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro C hC
      have hd : (A ∪ C) \ A = C \ W := by
        rw [← (mem_filter.mp hC).2]
        ext p
        simp [and_comm]
      rw [← hd]
      exact (signatureMass_split w (subset_union_left : A ⊆ A ∪ C)).symm
    rw [heq,mul_comm δ]
    apply mul_le_mul_of_nonneg_left _ (signatureMass_nonneg hw A)
    calc
      ∑ C ∈ F.filter (fun C => A ∩ C = W), signatureMass w (C \ W) ≤
          ∑ C ∈ (badStages w S B δ D).filter (W ⊂ ·), signatureMass w (C \ W) :=
        sum_le_sum_of_subset_of_nonneg hF fun C _ _ => signatureMass_nonneg hw (C \ W)
      _ ≤ δ := extensionMass_le_at_stable hδ hB hD (hsub W hWA) (hgood W hWA)
  calc
    ∑ C ∈ F, signatureMass w (A ∪ C) =
        ∑ W ∈ A.powerset, ∑ C ∈ F.filter (fun C => A ∩ C = W), signatureMass w (A ∪ C) := by
      symm
      apply sum_fiberwise_of_maps_to
      exact fun C _ => mem_powerset.mpr inter_subset_left
    _ ≤ ∑ _W ∈ A.powerset, δ * signatureMass w A := sum_le_sum hnon
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

theorem badUnionMass_le {w : α → ℝ} {S B : Finset (Finset α)} {δ : ℝ} {D : ℕ}
    (hw : ∀ p, 0 ≤ w p) (hδ : 0 ≤ δ) (hB : B ⊆ S) (hD : ∀ A ∈ S, A.card ≤ D)
    (A : Finset α) (hsub : ∀ W ⊆ A, W ∈ S) (hgood : ∀ W ⊆ A, W ∉ badStages w S B δ D) :
    ∑ C ∈ badStages w S B δ D, signatureMass w (A ∪ C) ≤
        (2^A.card : ℝ) * δ * signatureMass w A :=
  badUnionMass_le_of_subset hw hδ hB hD A hsub hgood Subset.rfl

variable {ι : Type*} [DecidableEq ι]

def keptRows (R : Finset ι) (label : ι → Finset α) (E : Finset (Finset α)) : Finset ι :=
  R.filter fun m => ∀ C ∈ E, ¬ C ⊆ label m

def matchingRows (R : Finset ι) (label : ι → Finset α) (A : Finset α) : Finset ι :=
  R.filter fun m => A ⊆ label m

variable {w : α → ℝ} {S B : Finset (Finset α)} {δ V : ℝ} {D : ℕ}
  {R : Finset ι} {label : ι → Finset α}

theorem filteredRowLoss_le_of_subset
    (hw : ∀ p, 0 ≤ w p) (hδ : 0 ≤ δ) (hB : B ⊆ S) (hD : ∀ A ∈ S, A.card ≤ D)
    (hV : 0 ≤ V) (A : Finset α) (hsub : ∀ W ⊆ A, W ∈ S)
    (hgood : ∀ W ⊆ A, W ∉ badStages w S B δ D)
    {F : Finset (Finset α)} (hF : F ⊆ badStages w S B δ D)
    (hcount : ∀ C ∈ F,
      ((matchingRows R label (A ∪ C)).card : ℝ) ≤ V * signatureMass w (A ∪ C)) :
    (((matchingRows R label A).filter fun m =>
        m ∉ keptRows R label F).card : ℝ) ≤
      V * (2^A.card : ℝ) * δ * signatureMass w A := by
  have hset : (matchingRows R label A).filter (fun m => m ∉ keptRows R label F) ⊆
      F.biUnion fun C => matchingRows R label (A ∪ C) := by
    intro m hm
    obtain ⟨⟨hmR,hAm⟩,hmBad⟩ :=
      (mem_filter.mp hm).imp (fun hm' => mem_filter.mp hm') id
    have he : ∃ C ∈ F, C ⊆ label m := by
      by_contra hc
      apply hmBad
      exact mem_filter.mpr ⟨hmR,fun C hC hsub => hc ⟨C,hC,hsub⟩⟩
    obtain ⟨C,hCF,hCm⟩ := he
    exact mem_biUnion.mpr ⟨C,hCF,mem_filter.mpr ⟨hmR,union_subset hAm hCm⟩⟩
  have hcards : ((matchingRows R label A).filter (fun m => m ∉ keptRows R label F)).card ≤
          ∑ C ∈ F, (matchingRows R label (A ∪ C)).card :=
    (card_le_card hset).trans (card_biUnion_le (t := fun C => matchingRows R label (A ∪ C)))
  calc
    (((matchingRows R label A).filter fun m => m ∉ keptRows R label F).card : ℝ) ≤
        ∑ C ∈ F, ((matchingRows R label (A ∪ C)).card : ℝ) := by exact_mod_cast hcards
    _ ≤ ∑ C ∈ F, V * signatureMass w (A ∪ C) := sum_le_sum hcount
    _ = V * ∑ C ∈ F, signatureMass w (A ∪ C) := (mul_sum ..).symm
    _ ≤ V * ((2^A.card : ℝ) * δ * signatureMass w A) :=
      mul_le_mul_of_nonneg_left (badUnionMass_le_of_subset hw hδ hB hD A hsub hgood hF) hV
    _ = _ := by ring

theorem filteredRowLoss_le
    (hw : ∀ p, 0 ≤ w p) (hδ : 0 ≤ δ) (hB : B ⊆ S) (hD : ∀ A ∈ S, A.card ≤ D)
    (hV : 0 ≤ V) (A : Finset α) (hsub : ∀ W ⊆ A, W ∈ S)
    (hgood : ∀ W ⊆ A, W ∉ badStages w S B δ D)
    (hcount : ∀ C ∈ badStages w S B δ D,
      ((matchingRows R label (A ∪ C)).card : ℝ) ≤ V * signatureMass w (A ∪ C)) :
    (((matchingRows R label A).filter fun m =>
        m ∉ keptRows R label (badStages w S B δ D)).card : ℝ) ≤
      V * (2^A.card : ℝ) * δ * signatureMass w A :=
  filteredRowLoss_le_of_subset hw hδ hB hD hV A hsub hgood Subset.rfl hcount

theorem omitted_signatureRows_le_of_subset
    (hw : ∀ p, 0 ≤ w p) (hδ : 0 ≤ δ) (hB : B ⊆ S) (hD : ∀ A ∈ S, A.card ≤ D)
    (hV : 0 ≤ V) (A : Finset α) (hsub : ∀ W ⊆ A, W ∈ S)
    (hgood : ∀ W ⊆ A, W ∉ badStages w S B δ D)
    (J : Finset ι) (hJ : J ⊆ matchingRows R label A)
    {F : Finset (Finset α)} (hF : F ⊆ badStages w S B δ D)
    (hcount : ∀ C ∈ F,
      ((matchingRows R label (A ∪ C)).card : ℝ) ≤ V * signatureMass w (A ∪ C)) :
    ((J.card : ℝ) - (J ∩ keptRows R label F).card) ≤
      V * (2^A.card : ℝ) * δ * signatureMass w A := by
  have hl : (J \ keptRows R label F).card + (J ∩ keptRows R label F).card = J.card :=
    card_sdiff_add_card_inter _ _
  have hi : J \ keptRows R label F ⊆
      (matchingRows R label A).filter (fun m => m ∉ keptRows R label F) := by
    intro m hm
    exact let h := mem_sdiff.mp hm; mem_filter.mpr ⟨hJ h.1,h.2⟩
  have hc : ((J \ keptRows R label F).card : ℝ) ≤
      (((matchingRows R label A).filter (fun m => m ∉ keptRows R label F)).card : ℝ) := by
    exact_mod_cast card_le_card hi
  have hreal : ((J \ keptRows R label F).card : ℝ) + (J ∩ keptRows R label F).card = J.card := by
    exact_mod_cast hl
  have h := hc.trans (filteredRowLoss_le_of_subset hw hδ hB hD hV A hsub hgood hF hcount)
  linarith

theorem omitted_signatureRows_le
    (hw : ∀ p, 0 ≤ w p) (hδ : 0 ≤ δ) (hB : B ⊆ S) (hD : ∀ A ∈ S, A.card ≤ D)
    (hV : 0 ≤ V) (A : Finset α) (hsub : ∀ W ⊆ A, W ∈ S)
    (hgood : ∀ W ⊆ A, W ∉ badStages w S B δ D)
    (J : Finset ι) (hJ : J ⊆ matchingRows R label A)
    (hcount : ∀ C ∈ badStages w S B δ D,
      ((matchingRows R label (A ∪ C)).card : ℝ) ≤ V * signatureMass w (A ∪ C)) :
    ((J.card : ℝ) - (J ∩ keptRows R label (badStages w S B δ D)).card) ≤
      V * (2^A.card : ℝ) * δ * signatureMass w A :=
  omitted_signatureRows_le_of_subset hw hδ hB hD hV A hsub hgood J hJ Subset.rfl hcount

theorem badUnionExtensionMass_le {E : Finset (Finset α)} {A : Finset α}
    (hw : ∀ p, 0 ≤ w p) (hδ : 0 ≤ δ) (hB : B ⊆ S) (hD : ∀ A ∈ S, A.card ≤ D)
    (hA : A ∈ S) (ha : A ∉ badStages w S B δ D)
    (hExt : ∀ C ∈ E, A ⊆ C) :
    familyMass w (E ∩ badStages w S B δ D) ≤ δ * signatureMass w A := by
  let F := badStages w S B δ D
  have hss : E ∩ F ⊆ F.filter (A ⊂ ·) := by
    intro C hC
    obtain ⟨he,hf⟩ := mem_inter.mp hC
    exact mem_filter.mpr ⟨hf,Finset.ssubset_iff_subset_ne.mpr ⟨hExt C he,fun h => ha (h ▸ hf)⟩⟩
  calc
    familyMass w (E ∩ F) ≤ familyMass w (F.filter (A ⊂ ·)) :=
      sum_le_sum_of_subset_of_nonneg hss fun C _ _ => signatureMass_nonneg hw C
    _ = signatureMass w A * extensionMass w F A := by
      rw [familyMass,extensionMass,mul_sum]
      apply sum_congr rfl
      intro C hC
      exact (signatureMass_split w (mem_filter.mp hC).2.le).symm
    _ ≤ signatureMass w A * δ :=
      mul_le_mul_of_nonneg_left (extensionMass_le_at_stable hδ hB hD hA ha) (signatureMass_nonneg hw A)
    _ = _ := mul_comm _ _

end

end LegendreFloor.RedA

end PartBadSignatures

section PartHarmonicBase

open Finset

namespace LegendreFloor.RedA

noncomputable section

def harmonicCoeff (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, s => if s = 0 then 1 else 0
  | j + 1, s => (∑ i ∈ range (s+1), w i * harmonicCoeff w j (s-i)) / ((j : ℝ) + 1)

def gradeFamily (P : Finset ℕ) (cost : ℕ → ℕ) (j s : ℕ) : Finset (Finset ℕ) :=
  (P.powersetCard j).filter fun B => (∑ p ∈ B, cost p) = s

def gradedHarmonic (P : Finset ℕ) (cost : ℕ → ℕ) (j s : ℕ) : ℝ :=
  familyMass (fun p : ℕ => (p : ℝ)⁻¹) (gradeFamily P cost j s)

theorem mem_gradeFamily {P B : Finset ℕ} {cost : ℕ → ℕ} {j s : ℕ} :
    B ∈ gradeFamily P cost j s ↔ B ⊆ P ∧ B.card = j ∧ (∑ p ∈ B, cost p) = s := by
  rw [gradeFamily, mem_filter, mem_powersetCard, and_assoc]

theorem gradedHarmonic_zero (P : Finset ℕ) (cost : ℕ → ℕ) (s : ℕ) :
    gradedHarmonic P cost 0 s = if s = 0 then 1 else 0 := by
  by_cases h : s = 0 <;> simp [gradedHarmonic, gradeFamily, familyMass, signatureMass,
    sum_filter, h, eq_comm]

private theorem sum_gradeFamily_mem (P : Finset ℕ) (cost : ℕ → ℕ) (j s p : ℕ)
    (hp : p ∈ P) :
    familyMass (fun q : ℕ => (q : ℝ)⁻¹) ((gradeFamily P cost (j+1) s).filter (p ∈ ·)) =
      if cost p ≤ s then (p : ℝ)⁻¹ * gradedHarmonic (P.erase p) cost j (s-cost p) else 0 := by
  let r : ℕ → ℝ := fun q => (q : ℝ)⁻¹
  by_cases h : cost p ≤ s
  · simp only [ite_eq_left h, gradedHarmonic, familyMass, mul_sum]
    apply sum_nbij' (·.erase p) (insert p)
    · intro B hB
      obtain ⟨hB, hpB⟩ := mem_filter.mp hB
      obtain ⟨hsub, hcard, hgrade⟩ := mem_gradeFamily.mp hB
      refine mem_gradeFamily.mpr ⟨erase_subset_erase _ hsub, by rw [card_erase_of_mem hpB, hcard]; omega, ?_⟩
      have he := sum_erase_add B cost hpB
      omega
    · intro B hB
      obtain ⟨hsub, hcard, hgrade⟩ := mem_gradeFamily.mp hB
      have hnp : p ∉ B := fun hpB => notMem_erase p P (hsub hpB)
      refine mem_filter.mpr ⟨mem_gradeFamily.mpr ⟨insert_subset hp (hsub.trans (erase_subset _ _)), ?_, ?_⟩,
        mem_insert_self _ _⟩
      · rw [card_insert_of_notMem hnp, hcard]
      · rw [sum_insert hnp, hgrade]
        omega
    · intro B hB
      exact insert_erase (mem_filter.mp hB).2
    · intro B hB
      exact erase_insert (fun hpB => notMem_erase p P ((mem_gradeFamily.mp hB).1 hpB))
    · intro B hB
      change signatureMass r B = r p * signatureMass r (B.erase p)
      unfold signatureMass
      exact (prod_erase_mul B r (mem_filter.mp hB).2).symm.trans (mul_comm _ _)
  · rw [ite_eq_right h, familyMass]
    apply sum_eq_zero
    intro B hB
    obtain ⟨hB, hpB⟩ := mem_filter.mp hB
    have he := sum_erase_add B cost hpB
    have hg := (mem_gradeFamily.mp hB).2.2
    omega

theorem gradedHarmonic_succ (P : Finset ℕ) (cost : ℕ → ℕ) (j s : ℕ) :
    ((j : ℝ) + 1) * gradedHarmonic P cost (j+1) s =
      ∑ p ∈ P.filter (fun p => cost p ≤ s), (p : ℝ)⁻¹ * gradedHarmonic (P.erase p) cost j (s-cost p) := by
  let F := gradeFamily P cost (j+1) s
  let r : ℕ → ℝ := fun p => (p : ℝ)⁻¹
  change ((j : ℝ) + 1) * familyMass r F = _
  calc
    _ = ∑ B ∈ F, ∑ _p ∈ B, signatureMass r B := by
      rw [familyMass, mul_sum]
      apply sum_congr rfl
      intro B hB
      rw [sum_const, nsmul_eq_mul, (mem_gradeFamily.mp hB).2.1, Nat.cast_add, Nat.cast_one]
    _ = ∑ B ∈ F, ∑ p ∈ P, if p ∈ B then signatureMass r B else 0 := by
      apply sum_congr rfl
      intro B hB
      rw [← sum_filter]
      congr 1
      ext p
      exact ⟨fun h => mem_filter.mpr ⟨(mem_gradeFamily.mp hB).1 h,h⟩, fun h => (mem_filter.mp h).2⟩
    _ = ∑ p ∈ P, familyMass r (F.filter (p ∈ ·)) := by
      rw [sum_comm]
      simp only [familyMass, sum_filter]
    _ = _ := by
      rw [sum_filter]
      exact sum_congr rfl (fun p hp => sum_gradeFamily_mem P cost j s p hp)

end
end LegendreFloor.RedA

end PartHarmonicBase

section PartHarmonic

open Finset Filter
open scoped Topology

namespace LegendreFloor.RedA

noncomputable section

def boundedAvoidance (D : ℕ) : Filter (ℕ × Finset ℕ) :=
  atTop ×ˢ 𝓟 {V | V.card ≤ D}

theorem eventual_avoidance {D : ℕ} {f : ℕ × Finset ℕ → Prop} :
    (∀ᶠ x in boundedAvoidance D, f x) ↔ ∀ᶠ n in (atTop : Filter ℕ),
      ∀ V : Finset ℕ, V.card ≤ D → f (n,V) :=
  eventually_prod_principal_iff

private theorem tendsto_weighted_sum {α ι : Type*} {l : Filter α} {S : α → Finset ι}
    {r g : α → ι → ℝ} {m a : ℝ} (hr : ∀ x p, 0 ≤ r x p)
    (hm : Tendsto (fun x => ∑ p ∈ S x, r x p) l (𝓝 m))
    (hg : ∀ ε > (0 : ℝ), ∀ᶠ x in l, ∀ p ∈ S x, |g x p - a| < ε) :
    Tendsto (fun x => ∑ p ∈ S x, r x p * g x p) l (𝓝 (m*a)) := by
  have ht := hm.mul_const a
  apply ht.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := |m| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : ∀ᶠ x in l, (∑ p ∈ S x, r x p) ≤ C := by
    filter_upwards [Metric.tendsto_nhds.mp hm 1 zero_lt_one] with x hx
    rw [Real.dist_eq, abs_lt] at hx
    dsimp [C]
    linarith [le_abs_self m]
  filter_upwards [hbound, hg (ε/(2*C)) (by positivity)] with x hx hgx
  rw [dist_zero_right, Real.norm_eq_abs, Real.dist_eq, abs_abs, Finset.sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs (fun p => r x p * a - r x p * g x p) (S x)).trans_lt ?_
  calc
    _ ≤ ∑ p ∈ S x, r x p * (ε/(2*C)) := by
      apply sum_le_sum
      intro p hp
      rw [← mul_sub, abs_mul, abs_of_nonneg (hr x p), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hgx p hp).le (hr x p)
    _ ≤ C * (ε/(2*C)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
    _ = ε/2 := by field_simp
    _ < ε := by linarith

private theorem avoid_cell_tendsto {P : ℕ → Finset ℕ} {cost : ℕ → ℕ → ℕ} {w : ℕ → ℝ}
    (hcell : ∀ i, Tendsto (fun n => ∑ p ∈ (P n).filter (fun p => cost n p = i), (p : ℝ)⁻¹)
      atTop (𝓝 (w i)))
    (hmin : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ P n, L ≤ p) (D i : ℕ) :
    Tendsto (fun x : ℕ × Finset ℕ =>
      ∑ p ∈ (P x.1 \ x.2).filter (fun p => cost x.1 p = i), (p : ℝ)⁻¹)
      (boundedAvoidance D) (𝓝 (w i)) := by
  have ht := (hcell i).comp (tendsto_fst (f := (atTop : Filter ℕ)) (g := 𝓟 {V : Finset ℕ | V.card ≤ D}))
  apply ht.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / ((D : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (δ⁻¹)
  have hL0 : 0 < (L : ℝ) := (inv_pos.mpr hδ).trans hL
  rw [eventually_prod_principal_iff]
  filter_upwards [hmin L] with n hn V hV
  let A := (P n).filter (fun p => cost n p = i)
  have he : (P n \ V).filter (fun p => cost n p = i) = A \ V := by
    ext p
    simp only [A, mem_filter, Finset.mem_sdiff]
    tauto
  simp only [Function.comp_apply]
  change dist (dist (∑ p ∈ A, (p : ℝ)⁻¹)
    (∑ p ∈ (P n \ V).filter (fun p => cost n p = i), (p : ℝ)⁻¹)) 0 < ε
  rw [he, dist_zero_right, Real.norm_eq_abs, Real.dist_eq, abs_abs]
  have hs : (A \ V) ∪ (A ∩ V) = A := sdiff_union_inter A V
  have hd : Disjoint (A \ V) (A ∩ V) := disjoint_sdiff_inter A V
  have hsum : (∑ p ∈ A, (p : ℝ)⁻¹) - ∑ p ∈ A \ V, (p : ℝ)⁻¹ =
      ∑ p ∈ A ∩ V, (p : ℝ)⁻¹ := by
    rw (occs := .pos [1]) [← hs, sum_union hd, add_sub_cancel_left]
  rw [hsum, abs_of_nonneg (sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))]
  calc
    _ ≤ ∑ _p ∈ A ∩ V, δ := by
      apply sum_le_sum
      intro p hp
      have hLp : (L : ℝ) ≤ p := by
        exact_mod_cast hn p (mem_filter.mp (mem_inter.mp hp).1).1
      exact ((inv_le_inv₀ (hL0.trans_le hLp) hL0).mpr hLp).trans
        ((inv_lt_comm₀ hL0 hδ).mpr hL).le
    _ ≤ (D : ℝ) * δ := by
      rw [sum_const, nsmul_eq_mul]
      have hc : (A ∩ V).card ≤ D := (card_le_card inter_subset_right).trans hV
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ.le
    _ < ε := by
      have hden : 0 < (D : ℝ) + 1 := by positivity
      dsimp [δ]
      rw [← mul_div_assoc, div_lt_iff₀ hden]
      nlinarith

private theorem gradedHarmonic_succ_cells (P : Finset ℕ) (cost : ℕ → ℕ) (j s : ℕ) :
    ((j : ℝ) + 1) * gradedHarmonic P cost (j+1) s =
      ∑ i ∈ range (s+1), ∑ p ∈ P.filter (fun p => cost p = i),
        (p : ℝ)⁻¹ * gradedHarmonic (P.erase p) cost j (s-i) := by
  rw [gradedHarmonic_succ]
  let A := P.filter (fun p => cost p ≤ s)
  let f : ℕ → ℝ := fun p => (p : ℝ)⁻¹ * gradedHarmonic (P.erase p) cost j (s-cost p)
  have hmap : ∀ p ∈ A, cost p ∈ range (s+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  change ∑ p ∈ A, f p = _
  rw [← sum_fiberwise_of_maps_to hmap f]
  apply sum_congr rfl
  intro i hi
  have hA : A.filter (fun p => cost p = i) = P.filter (fun p => cost p = i) := by
    ext p
    simp only [A, mem_filter]
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    exact ⟨fun hp => ⟨hp.1.1,hp.2⟩, fun hp => ⟨⟨hp.1,hp.2 ▸ hle⟩,hp.2⟩⟩
  rw [hA]
  apply sum_congr rfl
  intro p hp
  simp only [f, (mem_filter.mp hp).2]

theorem gradedHarmonic_tendsto {P : ℕ → Finset ℕ} {cost : ℕ → ℕ → ℕ} {w : ℕ → ℝ}
    (hcell : ∀ i, Tendsto (fun n => ∑ p ∈ (P n).filter (fun p => cost n p = i), (p : ℝ)⁻¹)
      atTop (𝓝 (w i)))
    (hmin : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ P n, L ≤ p) (j s D : ℕ) :
    Tendsto (fun x : ℕ × Finset ℕ => gradedHarmonic (P x.1 \ x.2) (cost x.1) j s)
      (boundedAvoidance D) (𝓝 (harmonicCoeff w j s)) := by
  induction j generalizing s D with
  | zero => simpa only [gradedHarmonic_zero, harmonicCoeff] using tendsto_const_nhds
  | succ j ih =>
    simp only [harmonicCoeff]
    have hfinite := tendsto_finsetSum (range (s+1)) (fun i _ =>
      tendsto_weighted_sum (S := fun x : ℕ × Finset ℕ =>
        (P x.1 \ x.2).filter (fun p => cost x.1 p = i))
        (g := fun x p => gradedHarmonic ((P x.1 \ x.2).erase p) (cost x.1) j (s-i))
        (fun _ p => inv_nonneg.mpr (Nat.cast_nonneg p))
        (avoid_cell_tendsto hcell hmin D i) (a := harmonicCoeff w j (s-i)) (by
          intro ε hε
          have h := Metric.tendsto_nhds.mp (ih (s-i) (D+1)) ε hε
          rw [eventual_avoidance] at h ⊢
          filter_upwards [h] with n hn V hV p hp
          have hc : (insert p V).card ≤ D+1 := (card_insert_le _ _).trans (Nat.add_le_add_right hV 1)
          have he : (P n \ V).erase p = P n \ insert p V := by
            ext q
            simp only [mem_erase, Finset.mem_sdiff, Finset.mem_insert]
            tauto
          rw [he]
          exact (Real.dist_eq _ _).symm ▸ hn (insert p V) hc))
    have ht := hfinite.div_const ((j : ℝ) + 1)
    apply ht.congr
    intro x
    rw [← gradedHarmonic_succ_cells]
    field_simp

theorem gradedHarmonic_eventually {P : ℕ → Finset ℕ} {cost : ℕ → ℕ → ℕ} {w : ℕ → ℝ}
    (hcell : ∀ i, Tendsto (fun n => ∑ p ∈ (P n).filter (fun p => cost n p = i), (p : ℝ)⁻¹)
      atTop (𝓝 (w i)))
    (hmin : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ P n, L ≤ p) (j s D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ V : Finset ℕ, V.card ≤ D →
      |gradedHarmonic (P n \ V) (cost n) j s - harmonicCoeff w j s| < ε := by
  have h := Metric.tendsto_nhds.mp (gradedHarmonic_tendsto hcell hmin j s D) ε hε
  simpa only [Real.dist_eq] using eventual_avoidance.mp h

def gradedHarmonicPair (P Q : Finset ℕ) (cost : ℕ → ℕ) (j s j' s' : ℕ) : ℝ :=
  ∑ B ∈ gradeFamily P cost j s, signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B *
    gradedHarmonic (Q \ B) cost j' s'

/-- A fixed-degree graded selection can be prepended to any expression with a uniform limit
after removal of a bounded number of elements. -/
theorem gradedHarmonic_bind_tendsto {P : ℕ → Finset ℕ} {cost : ℕ → ℕ → ℕ} {w : ℕ → ℝ}
    (hcell : ∀ i, Tendsto (fun n => ∑ p ∈ (P n).filter (fun p => cost n p = i), (p : ℝ)⁻¹)
      atTop (𝓝 (w i)))
    (hmin : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ P n, L ≤ p) (j s D : ℕ)
    {f : ℕ → Finset ℕ → ℝ} {a : ℝ}
    (hf : Tendsto (fun x : ℕ × Finset ℕ => f x.1 x.2) (boundedAvoidance (D+j)) (𝓝 a)) :
    Tendsto (fun x : ℕ × Finset ℕ => ∑ B ∈ gradeFamily (P x.1 \ x.2) (cost x.1) j s,
      signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B * f x.1 (x.2 ∪ B))
      (boundedAvoidance D) (𝓝 (harmonicCoeff w j s * a)) := by
  refine tendsto_weighted_sum
    (fun _ B => prod_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
    (gradedHarmonic_tendsto hcell hmin j s D) ?_
  intro ε hε
  have he := eventual_avoidance.mp (Metric.tendsto_nhds.mp hf ε hε)
  apply eventual_avoidance.mpr
  filter_upwards [he] with n hn V hV B hB
  have hcard := (mem_gradeFamily.mp hB).2.1
  have hVB : (V ∪ B).card ≤ D+j := (card_union_le V B).trans (Nat.add_le_add hV hcard.le)
  simpa only [Real.dist_eq] using hn (V ∪ B) hVB

theorem gradedHarmonicPair_tendsto {P Q : ℕ → Finset ℕ} {cost : ℕ → ℕ → ℕ} {w v : ℕ → ℝ}
    (hcell : ∀ i, Tendsto (fun n => ∑ p ∈ (P n).filter (fun p => cost n p = i), (p : ℝ)⁻¹)
      atTop (𝓝 (w i)))
    (hmin : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ P n, L ≤ p)
    (hcell' : ∀ i, Tendsto (fun n => ∑ p ∈ (Q n).filter (fun p => cost n p = i), (p : ℝ)⁻¹)
      atTop (𝓝 (v i)))
    (hmin' : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ p ∈ Q n, L ≤ p) (j s j' s' D : ℕ) :
    Tendsto (fun x : ℕ × Finset ℕ => gradedHarmonicPair (P x.1 \ x.2) (Q x.1 \ x.2)
      (cost x.1) j s j' s') (boundedAvoidance D)
      (𝓝 (harmonicCoeff w j s * harmonicCoeff v j' s')) := by
  have ht := gradedHarmonic_bind_tendsto hcell hmin j s D
    (f := fun n V => gradedHarmonic (Q n \ V) (cost n) j' s')
    (gradedHarmonic_tendsto hcell' hmin' j' s' (D+j))
  apply ht.congr
  intro x
  simp only [gradedHarmonicPair, sdiff_sdiff_left]

end
end LegendreFloor.RedA

end PartHarmonic

section PartHarmonicBands

open Finset Filter
open scoped Topology

namespace LegendreFloor.RedA

noncomputable section

def gradeLower (K i : ℕ) : ℝ := (i : ℝ) / (5 * K)

def gradeUpper (K i : ℕ) : ℝ := if i+1 = K then 0.2001 else gradeLower K (i+1)

def gradeBand (K n i : ℕ) : Finset ℕ := Sieve.band n (gradeLower K i) (gradeUpper K i)

def gradePool (K n : ℕ) (J : Finset ℕ) : Finset ℕ := J.biUnion (gradeBand K n)

def gradeCost (K n p : ℕ) : ℕ := ∑ i ∈ (Ico 1 K).filter (fun i => p ∈ gradeBand K n i), i

def gradeLimit (K : ℕ) (J : Finset ℕ) (i : ℕ) : ℝ :=
  if i ∈ J then Real.log (gradeUpper K i) - Real.log (gradeLower K i) else 0

theorem gradeLower_mono (K : ℕ) : Monotone (gradeLower K) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

private theorem gradeLower_pos {K i : ℕ} (hi : i ∈ Ico 1 K) : 0 < gradeLower K i := by
  obtain ⟨hi, hiK⟩ := mem_Ico.mp hi
  have hi' : 0 < i := by omega
  have hK : 0 < K := by omega
  unfold gradeLower
  positivity

private theorem gradeLower_le_upper {K i : ℕ} (hi : i ∈ Ico 1 K) :
    gradeLower K i ≤ gradeUpper K i := by
  by_cases he : i + 1 = K
  · rw [gradeUpper, ite_eq_left he]
    have hK : 0 < K := by have := (mem_Ico.mp hi).2; omega
    have hiK : (i : ℝ) ≤ K := by exact_mod_cast (mem_Ico.mp hi).2.le
    unfold gradeLower
    apply (div_le_iff₀ (show 0 < 5 * (K : ℝ) by positivity)).mpr
    nlinarith
  · rw [gradeUpper, ite_eq_right he]
    exact gradeLower_mono K (Nat.le_succ i)

theorem gradeUpper_le_lower {K i j : ℕ} (hij : i < j) (hj : j ∈ Ico 1 K) :
    gradeUpper K i ≤ gradeLower K j := by
  have hn : i + 1 ≠ K := by have := (mem_Ico.mp hj).2; omega
  rw [gradeUpper, ite_eq_right hn]
  exact gradeLower_mono K (Nat.succ_le_of_lt hij)

theorem mem_gradeBand_iff {K n i p : ℕ} (hn : 2 ≤ n) :
    p ∈ gradeBand K n i ↔ p.Prime ∧ gradeLower K i ≤ Sieve.size n p ∧
      Sieve.size n p < gradeUpper K i := Sieve.mem_band_iff hn

private theorem gradeBand_unique {K n i j p : ℕ} (hn : 2 ≤ n)
    (hi : i ∈ Ico 1 K) (hj : j ∈ Ico 1 K)
    (hpi : p ∈ gradeBand K n i) (hpj : p ∈ gradeBand K n j) : i = j := by
  obtain ⟨_,hli,hui⟩ := (mem_gradeBand_iff hn).mp hpi
  obtain ⟨_,hlj,huj⟩ := (mem_gradeBand_iff hn).mp hpj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hui.trans_le ((gradeUpper_le_lower h hj).trans hlj)).false)
  · exact h
  · exact False.elim ((huj.trans_le ((gradeUpper_le_lower h hi).trans hli)).false)

theorem gradeCost_eq {K n i p : ℕ} (hn : 2 ≤ n) (hi : i ∈ Ico 1 K)
    (hp : p ∈ gradeBand K n i) : gradeCost K n p = i := by
  have he : (Ico 1 K).filter (fun j => p ∈ gradeBand K n j) = {i} := by
    ext j
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => gradeBand_unique hn h.1 hi h.2 hp, fun h => h.symm ▸ ⟨hi,hp⟩⟩
  rw [gradeCost, he, sum_singleton]

theorem mem_gradePool_iff {K n p : ℕ} {J : Finset ℕ} (hJ : J ⊆ Ico 1 K) (hn : 2 ≤ n) :
    p ∈ gradePool K n J ↔ gradeCost K n p ∈ J ∧ p ∈ gradeBand K n (gradeCost K n p) := by
  constructor
  · intro hp
    obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
    rw [gradeCost_eq hn (hJ hi) hp]
    exact ⟨hi,hp⟩
  · intro hp
    exact mem_biUnion.mpr ⟨_,hp.1,hp.2⟩

theorem gradePool_disjoint {K n : ℕ} {J H : Finset ℕ} (hJ : J ⊆ Ico 1 K) (hH : H ⊆ Ico 1 K)
    (hn : 2 ≤ n) (hd : Disjoint J H) : Disjoint (gradePool K n J) (gradePool K n H) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact disjoint_left.mp hd ((mem_gradePool_iff hJ hn).mp hp).1 ((mem_gradePool_iff hH hn).mp hq).1

theorem gradePool_cell {K n i : ℕ} {J : Finset ℕ} (hJ : J ⊆ Ico 1 K) (hn : 2 ≤ n) :
    (gradePool K n J).filter (fun p => gradeCost K n p = i) =
      if i ∈ J then gradeBand K n i else ∅ := by
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi]
    ext p
    rw [mem_filter, mem_gradePool_iff hJ hn]
    exact ⟨fun ⟨hp, he⟩ => he ▸ hp.2, fun hp =>
      ⟨by rw [gradeCost_eq hn (hJ hi) hp]; exact ⟨hi,hp⟩, gradeCost_eq hn (hJ hi) hp⟩⟩
  · rw [ite_eq_right hi]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact hi (he ▸ ((mem_gradePool_iff hJ hn).mp hp).1)

theorem gradePool_cell_tendsto {K : ℕ} {J : Finset ℕ} (hJ : J ⊆ Ico 1 K) (i : ℕ) :
    Tendsto (fun n => ∑ p ∈ (gradePool K n J).filter (fun p => gradeCost K n p = i), (p : ℝ)⁻¹)
      atTop (𝓝 (gradeLimit K J i)) := by
  by_cases hi : i ∈ J
  · rw [gradeLimit, ite_eq_left hi]
    have ht := Sieve.tendsto_band (gradeLower_pos (hJ hi)) (gradeLower_le_upper (hJ hi))
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [gradePool_cell hJ hn, ite_eq_left hi]
    simp only [gradeBand, one_div]
  · rw [gradeLimit, ite_eq_right hi]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [gradePool_cell hJ hn, ite_eq_right hi, sum_empty]

theorem gradePool_min_tendsto {K : ℕ} {J : Finset ℕ} (hJ : J ⊆ Ico 1 K) (L : ℕ) :
    ∀ᶠ n in atTop, ∀ p ∈ gradePool K n J, L ≤ p := by
  by_cases hK : 1 < K
  · have hpos := gradeLower_pos (show 1 ∈ Ico 1 K from mem_Ico.mpr ⟨le_rfl,hK⟩)
    filter_upwards [((tendsto_rpow_atTop hpos).comp baseX_atTop).eventually_ge_atTop (L : ℝ),
      baseX_atTop.eventually_ge_atTop 1] with n hn hx p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    have hi' := gradeLower_mono K (mem_Ico.mp (hJ hi)).1
    have hu := Real.rpow_le_rpow_of_exponent_le hx hi'
    have hb := (mem_Ico.mp (mem_filter.mp hp).1).1
    have hp' := Nat.ceil_le.mp hb
    exact_mod_cast (hn.trans (hu.trans hp'))
  · have hJ0 : J = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := mem_Ico.mp (hJ hi)
      omega
    simp [gradePool,hJ0]

theorem gradePool_harmonic_eventually {K : ℕ} {J : Finset ℕ} (hJ : J ⊆ Ico 1 K)
    (j s D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ V : Finset ℕ, V.card ≤ D →
      |gradedHarmonic (gradePool K n J \ V) (gradeCost K n) j s -
        harmonicCoeff (gradeLimit K J) j s| < ε :=
  gradedHarmonic_eventually (gradePool_cell_tendsto hJ) (gradePool_min_tendsto hJ) j s D hε

theorem gradePool_pair_eventually {K : ℕ} {J : Finset ℕ} (hJ : J ⊆ Ico 1 K)
    (j s j' s' D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ V : Finset ℕ, V.card ≤ D →
      |gradedHarmonicPair (gradePool K n J \ V) (gradePool K n J \ V) (gradeCost K n) j s j' s' -
        harmonicCoeff (gradeLimit K J) j s * harmonicCoeff (gradeLimit K J) j' s'| < ε := by
  have ht := gradedHarmonicPair_tendsto (gradePool_cell_tendsto hJ) (gradePool_min_tendsto hJ)
    (gradePool_cell_tendsto hJ) (gradePool_min_tendsto hJ) j s j' s' D
  simpa only [Real.dist_eq] using eventual_avoidance.mp (Metric.tendsto_nhds.mp ht ε hε)

end
end LegendreFloor.RedA

end PartHarmonicBands

section PartToggle

open Finset

namespace LegendreFloor.RedA

noncomputable section

variable {α : Type*}

def gradeSum (grade : α → ℕ) (B : Finset α) : ℕ := ∑ p ∈ B, grade p

@[simp] theorem gradeSum_empty (grade : α → ℕ) : gradeSum grade ∅ = 0 := by
  simp [gradeSum]

def toggleKernel (grade : α → ℕ) (B : Finset α) (L : ℕ) : ℝ :=
  ∑ E ∈ B.powerset, if gradeSum grade E ≤ L then (-1 : ℝ) ^ E.card else 0

@[simp] theorem toggleKernel_empty (grade : α → ℕ) (L : ℕ) :
    toggleKernel grade ∅ L = 1 := by
  simp [toggleKernel]

variable [DecidableEq α]

def toggleSets (grade : α → ℕ) (B : Finset α) (p : α) (L : ℕ) : Finset (Finset α) :=
  (B.erase p).powerset.filter fun E => gradeSum grade E ≤ L ∧ L < gradeSum grade E + grade p

theorem toggleKernel_eq_sum {grade : α → ℕ} {B : Finset α} {p : α}
    (hp : p ∈ B) (L : ℕ) :
    toggleKernel grade B L = ∑ E ∈ toggleSets grade B p L, (-1 : ℝ) ^ E.card := by
  have hnot : p ∉ B.erase p := Finset.notMem_erase _ _
  have hB : B = insert p (B.erase p) := (Finset.insert_erase hp).symm
  conv_lhs => rw [hB]
  rw [toggleKernel, Finset.sum_powerset_insert hnot, ← Finset.sum_add_distrib, toggleSets, Finset.sum_filter]
  refine Finset.sum_congr rfl fun E hE => ?_
  have hpE : p ∉ E := fun h => hnot (Finset.mem_powerset.mp hE h)
  have hgrade : gradeSum grade (insert p E) = grade p + gradeSum grade E := by
    exact Finset.sum_insert hpE
  rw [Finset.card_insert_of_notMem hpE, hgrade, pow_succ]
  by_cases h₁ : gradeSum grade E ≤ L
  · by_cases h₂ : L < gradeSum grade E + grade p
    · have hn : ¬ grade p + gradeSum grade E ≤ L := by omega
      simp [h₁, h₂, hn]
    · have hn : grade p + gradeSum grade E ≤ L := by omega
      simp [h₁, h₂, hn]
  · have hn : ¬ grade p + gradeSum grade E ≤ L := by omega
    simp [h₁, hn]

theorem abs_toggleKernel_le_card {grade : α → ℕ} {B : Finset α} {p : α}
    (hp : p ∈ B) (L : ℕ) :
    |toggleKernel grade B L| ≤ ((toggleSets grade B p L).card : ℝ) := by
  rw [toggleKernel_eq_sum hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp [abs_pow]

def leastGradeMarker (grade : α → ℕ) (B : Finset α) (hB : B.Nonempty) : α :=
  (B.exists_min_image grade hB).choose

omit [DecidableEq α] in
theorem leastGradeMarker_mem (grade : α → ℕ) (B : Finset α) (hB : B.Nonempty) :
    leastGradeMarker grade B hB ∈ B :=
  (B.exists_min_image grade hB).choose_spec.1

omit [DecidableEq α] in
theorem leastGradeMarker_le (grade : α → ℕ) (B : Finset α) (hB : B.Nonempty) {q : α}
    (hq : q ∈ B) : grade (leastGradeMarker grade B hB) ≤ grade q :=
  (B.exists_min_image grade hB).choose_spec.2 q hq

def toggleBound (grade : α → ℕ) (B : Finset α) (L : ℕ) : ℝ :=
  if hB : B.Nonempty then ((toggleSets grade B (leastGradeMarker grade B hB) L).card : ℝ) else 1

@[simp] theorem toggleBound_empty (grade : α → ℕ) (L : ℕ) :
    toggleBound grade ∅ L = 1 := by
  simp [toggleBound]

theorem abs_toggleKernel_le (grade : α → ℕ) (B : Finset α) (L : ℕ) :
    |toggleKernel grade B L| ≤ toggleBound grade B L := by
  by_cases hB : B.Nonempty
  · rw [toggleBound, dite_eq_left hB]
    exact abs_toggleKernel_le_card (leastGradeMarker_mem grade B hB) L
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
    simp

end

end LegendreFloor.RedA

end PartToggle

section PartToggleSplit

open Finset

namespace LegendreFloor.RedA

variable {α : Type*} [DecidableEq α]

theorem gradeSum_union (grade : α → ℕ) {B C : Finset α} (h : Disjoint B C) :
    gradeSum grade (B ∪ C) = gradeSum grade B + gradeSum grade C :=
  Finset.sum_union h

omit [DecidableEq α] in
theorem gradeSum_const {grade : α → ℕ} {B : Finset α} {i : ℕ}
    (hi : ∀ p ∈ B, grade p = i) : gradeSum grade B = B.card * i := by
  unfold gradeSum
  rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- Each subset of a disjoint union splits uniquely into two subsets. -/
theorem sum_powerset_union {R : Type*} [AddCommMonoid R] {C D : Finset α}
    (hCD : Disjoint C D) (f : Finset α → R) :
    ∑ E ∈ (C ∪ D).powerset, f E =
      ∑ A ∈ C.powerset, ∑ B ∈ D.powerset, f (A ∪ B) := by
  rw [← Finset.sum_product (f := fun p : Finset α × Finset α => f (p.1 ∪ p.2))]
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp h₁) (Finset.mem_powerset.mp h₂))
  · intro p hp q hq he
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    refine Prod.ext ?_ ?_
    · have hone (A B : Finset α) (ha : A ⊆ C) (hb : B ⊆ D) :
          (A ∪ B) ∩ C = A := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr ha,
          Finset.disjoint_iff_inter_eq_empty.mp (hCD.symm.mono_left hb), Finset.union_empty]
      simpa only [hone _ _ (Finset.mem_powerset.mp hp₁) (Finset.mem_powerset.mp hp₂),
        hone _ _ (Finset.mem_powerset.mp hq₁) (Finset.mem_powerset.mp hq₂)] using
          congrArg (fun E => E ∩ C) he
    · have hone (A B : Finset α) (ha : A ⊆ C) (hb : B ⊆ D) :
          (A ∪ B) ∩ D = B := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hCD.mono_left ha), Finset.empty_union,
          Finset.inter_eq_left.mpr hb]
      simpa only [hone _ _ (Finset.mem_powerset.mp hp₁) (Finset.mem_powerset.mp hp₂),
        hone _ _ (Finset.mem_powerset.mp hq₁) (Finset.mem_powerset.mp hq₂)] using
          congrArg (fun E => E ∩ D) he
  · intro E hE
    refine ⟨(E ∩ C, E ∩ D), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hE)]

/-- Toggling one mark of grade (i) leaves a binomial choice among
the other marks of that grade. -/
theorem toggleBound_split {grade : α → ℕ} {C D : Finset α} {i : ℕ}
    (hC : C.Nonempty) (hi : ∀ p ∈ C, grade p = i) (hD : ∀ p ∈ D, i < grade p)
    (L : ℕ) :
    toggleBound grade (C ∪ D) L =
      ∑ z ∈ range C.card, ((C.card - 1).choose z : ℝ) *
        ∑ E ∈ D.powerset,
          if gradeSum grade E + z * i ≤ L ∧ L < gradeSum grade E + z * i + i then 1 else 0 := by
  let B := C ∪ D
  have hB : B.Nonempty := hC.mono Finset.subset_union_left
  let p := leastGradeMarker grade B hB
  have hp : p ∈ B := leastGradeMarker_mem grade B hB
  have hpi : grade p ≤ i := by
    obtain ⟨q, hq⟩ := hC
    exact (leastGradeMarker_le grade B hB (Finset.mem_union_left D hq)).trans_eq (hi q hq)
  have hpC : p ∈ C := by
    rcases Finset.mem_union.mp hp with h | h
    · exact h
    · exact (not_lt_of_ge hpi (hD p h)).elim
  have hpD : p ∉ D := fun h => (hi _ hpC ▸ hD _ h).false
  have hpgrade := hi p hpC
  have hCD : Disjoint C D := Finset.disjoint_left.mpr (fun q hqC hqD => (hi q hqC ▸ hD q hqD).false)
  have hCD' : Disjoint (C.erase p) D := hCD.mono_left (Finset.erase_subset _ _)
  have herase : B.erase p = C.erase p ∪ D := by
    ext x
    simp only [B, Finset.mem_erase, Finset.mem_union]
    by_cases hx : x = p
    · subst x
      simp [hpD]
    · simp [hx]
  change toggleBound grade B L = _
  rw [toggleBound, dite_eq_left hB, toggleSets, herase, hpgrade, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter, sum_powerset_union hCD', Finset.sum_powerset]
  have hcard : (C.erase p).card + 1 = C.card := by
    rw [Finset.card_erase_of_mem hpC]
    have := Finset.card_pos.mpr hC
    omega
  rw [hcard]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he (A : Finset α) (hA : A ∈ (C.erase p).powersetCard z) (E : Finset α) (hE : E ∈ D.powerset) :
      gradeSum grade (A ∪ E) = gradeSum grade E + z * i := by
    obtain ⟨hAC, hAz⟩ := Finset.mem_powersetCard.mp hA
    rw [gradeSum_union grade (hCD'.mono hAC (Finset.mem_powerset.mp hE)),
      gradeSum_const (fun q hq => hi q (Finset.mem_of_mem_erase (hAC hq))), hAz, add_comm]
  calc
    _ = ∑ _A ∈ (C.erase p).powersetCard z, ∑ E ∈ D.powerset,
        if gradeSum grade E + z * i ≤ L ∧ L < gradeSum grade E + z * i + i then (1 : ℝ) else 0 := by
      exact Finset.sum_congr rfl fun A hA =>
        Finset.sum_congr rfl fun E hE => by rw [he A hA E hE]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_erase_of_mem hpC]

end LegendreFloor.RedA

end PartToggleSplit

section PartTogglePairs

open Finset

namespace LegendreFloor.RedA

variable {α R : Type*} [DecidableEq α] [AddCommMonoid R]

/-- Reindex a label with a selected subset by its two disjoint parts. -/
theorem sum_label_parts (P : Finset α) (f : Finset α → Finset α → R) :
    ∑ B ∈ P.powerset, ∑ E ∈ B.powerset, f E (B \ E) =
      ∑ E ∈ P.powerset, ∑ R' ∈ (P \ E).powerset, f E R' := by
  classical
  have hsets (B : Finset α) (hB : B ∈ P.powerset) :
      B.powerset = P.powerset.filter (· ⊆ B) := by
    ext E
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hB), h⟩, And.right⟩
  calc
    _ = ∑ B ∈ P.powerset, ∑ E ∈ P.powerset,
        if E ⊆ B then f E (B \ E) else 0 := by
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [hsets B hB, Finset.sum_filter]
    _ = ∑ E ∈ P.powerset, ∑ B ∈ P.powerset.filter (E ⊆ ·), f E (B \ E) := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun E hE => ?_
      refine Finset.sum_bij (fun B _ => B \ E) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro B hB
        obtain ⟨hBP, hEB⟩ := Finset.mem_filter.mp hB
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hBP) le_rfl)
      · intro B hB C hC heq
        calc
          B = (B \ E) ∪ E := (Finset.sdiff_union_of_subset (Finset.mem_filter.mp hB).2).symm
          _ = (C \ E) ∪ E := by rw [heq]
          _ = C := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hC).2
      · intro R' hR
        have hRP := Finset.mem_powerset.mp hR
        refine ⟨R' ∪ E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset (hRP.trans Finset.sdiff_subset) (Finset.mem_powerset.mp hE)),
          Finset.subset_union_right⟩, ?_⟩
        rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.union_empty,
          Finset.sdiff_eq_self_iff_disjoint]
        exact (disjoint_sdiff_self_left).mono_left hRP

private theorem gradeFamily_filter (P : Finset ℕ) (grade : ℕ → ℕ) (j s : ℕ) :
    gradeFamily P grade j s = P.powerset.filter (fun B => B.card = j ∧ gradeSum grade B = s) := by
  classical
  ext B
  rw [mem_gradeFamily, Finset.mem_filter, Finset.mem_powerset]
  rfl

set_option maxHeartbeats 800000 in
/-- Group a sum over two disjoint parts by the degree and grade of the
first part. -/
theorem sum_label_parts_graded (P : Finset ℕ) (grade : ℕ → ℕ) (j s : ℕ)
    (f : Finset ℕ → Finset ℕ → R) :
    (∑ B ∈ gradeFamily P grade j s, ∑ E ∈ B.powerset, f E (B \ E)) =
      ∑ g ∈ range (j + 1), ∑ x ∈ range (s + 1), ∑ E ∈ gradeFamily P grade g x,
        ∑ R' ∈ gradeFamily (P \ E) grade (j - g) (s - x), f E R' := by
  classical
  calc
    _ = ∑ B ∈ P.powerset, ∑ E ∈ B.powerset,
        if B.card = j ∧ gradeSum grade B = s then f E (B \ E) else 0 := by
      rw [gradeFamily_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      split_ifs <;> simp
    _ = ∑ B ∈ P.powerset, ∑ E ∈ B.powerset,
        if E.card + (B \ E).card = j ∧ gradeSum grade E + gradeSum grade (B \ E) = s
          then f E (B \ E) else 0 := by
      refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun E hE => ?_
      have he : E ∪ (B \ E) = B := by
        rw [Finset.union_comm, Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hE)]
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        ← gradeSum_union grade disjoint_sdiff_self_right, he]
    _ = ∑ E ∈ P.powerset, ∑ R' ∈ (P \ E).powerset,
        if E.card + R'.card = j ∧ gradeSum grade E + gradeSum grade R' = s then f E R' else 0 :=
      sum_label_parts P (fun E R' =>
        if E.card + R'.card = j ∧ gradeSum grade E + gradeSum grade R' = s then f E R' else 0)
    _ = ∑ E ∈ P.powerset, ∑ g ∈ range (j + 1), ∑ x ∈ range (s + 1),
        if E.card = g ∧ gradeSum grade E = x then
          (∑ R' ∈ gradeFamily (P \ E) grade (j - g) (s - x), f E R') else 0 := by
      refine Finset.sum_congr rfl fun E _ => ?_
      by_cases h : E.card ≤ j ∧ gradeSum grade E ≤ s
      · have hE : E.card ∈ range (j + 1) := Finset.mem_range.mpr (by omega)
        have hgrade : gradeSum grade E ∈ range (s + 1) := Finset.mem_range.mpr (by omega)
        conv_rhs => simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq, hE, hgrade, ite_true]
        rw [gradeFamily_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun R' _ => ?_
        have he : (E.card + R'.card = j ∧ gradeSum grade E + gradeSum grade R' = s) ↔
            (R'.card = j - E.card ∧ gradeSum grade R' = s - gradeSum grade E) := by
          obtain ⟨_, _⟩ := h
          omega
        simp only [he]
      · have hL (R' : Finset ℕ) : ¬(E.card + R'.card = j ∧
            gradeSum grade E + gradeSum grade R' = s) := by
          exact fun h' => h (by omega)
        have hR (g : ℕ) (hg : g ∈ range (j + 1)) (x : ℕ) (hx : x ∈ range (s + 1)) :
            ¬ (E.card = g ∧ gradeSum grade E = x) := by
          exact fun h' => h (by
            have hg' := Finset.mem_range.mp hg
            have hx' := Finset.mem_range.mp hx
            omega)
        simp only [hL, ite_false, Finset.sum_const_zero]
        symm
        apply Finset.sum_eq_zero
        intro g hg
        apply Finset.sum_eq_zero
        intro x hx
        rw [ite_eq_right (hR g hg x hx)]
    _ = _ := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [gradeFamily_filter, Finset.sum_filter]

end LegendreFloor.RedA

end PartTogglePairs

section PartToggleMinBin

open Finset

namespace LegendreFloor.RedA

/-- Decompose a nonempty label into the markers in its lowest bin and
the markers in higher bins, retaining the degree and total grade. -/
theorem sum_label_minBin {R : Type*} [AddCommMonoid R] (P I : Finset ℕ)
    (grade : ℕ → ℕ) {j s : ℕ} (hj : 0 < j) (hI : ∀ p ∈ P, grade p ∈ I)
    (f : Finset ℕ → R) :
    (∑ B ∈ gradeFamily P grade j s, f B) =
      ∑ i ∈ I, ∑ r ∈ Icc 1 j, if r * i ≤ s then
        ∑ C ∈ gradeFamily (P.filter fun p => grade p = i) grade r (r * i),
          ∑ D ∈ gradeFamily (P.filter fun p => i < grade p) grade (j - r) (s - r * i),
            f (C ∪ D) else 0 := by
  classical
  let C (i r : ℕ) := gradeFamily (P.filter fun p => grade p = i) grade r (r * i)
  let D (i r : ℕ) := gradeFamily (P.filter fun p => i < grade p) grade (j - r) (s - r * i)
  let F (i r : ℕ) := if r * i ≤ s then C i r ×ˢ D i r else ∅
  let J := I.sigma (fun i => (Icc 1 j).sigma (F i))
  let G (p : Σ (_ : ℕ), Σ (_ : ℕ), Finset ℕ × Finset ℕ) := p.2.2.1 ∪ p.2.2.2
  have hsum : ∑ p ∈ J, f (G p) =
      ∑ i ∈ I, ∑ r ∈ Icc 1 j, if r * i ≤ s then
        ∑ A ∈ C i r, ∑ B ∈ D i r, f (A ∪ B) else 0 := by
    simp only [J, Finset.sum_sigma, G]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r * i ≤ s
    · simp only [F, hr, ite_true, Finset.sum_product]
    · simp only [F, hr, ite_false, Finset.sum_empty]
  rw [← hsum]
  symm
  have hdata {i r : ℕ} {p : Finset ℕ × Finset ℕ} (hp : p ∈ F i r) :
      r * i ≤ s ∧ p.1 ∈ C i r ∧ p.2 ∈ D i r := by
    by_cases h : r * i ≤ s
    · exact ⟨h, Finset.mem_product.mp (by simpa only [F, h, ite_true] using hp)⟩
    · simp [F, h] at hp
  have hC {i r : ℕ} {A : Finset ℕ} (hA : A ∈ C i r) {p : ℕ} (hp : p ∈ A) :
      p ∈ P ∧ grade p = i :=
    Finset.mem_filter.mp ((mem_gradeFamily.mp hA).1 hp)
  have hD {i r : ℕ} {B : Finset ℕ} (hB : B ∈ D i r) {p : ℕ} (hp : p ∈ B) :
      p ∈ P ∧ i < grade p :=
    Finset.mem_filter.mp ((mem_gradeFamily.mp hB).1 hp)
  have hsplit {i r : ℕ} {A B : Finset ℕ} (hA : A ∈ C i r) (hB : B ∈ D i r) :
      Disjoint A B :=
    Finset.disjoint_left.mpr fun p hp hq => (ne_of_gt (hD hB hq).2 (hC hA hp).2).elim
  have hCfilter {i r : ℕ} {A B : Finset ℕ} (hA : A ∈ C i r) (hB : B ∈ D i r) :
      (A ∪ B).filter (fun p => grade p = i) = A := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, he⟩
      · exact hp
      · exact (ne_of_gt (hD hB hp).2 he).elim
    · intro hp
      exact ⟨Or.inl hp, (hC hA hp).2⟩
  refine Finset.sum_bij (fun p _ => G p) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, r, A, B⟩ hp
    obtain ⟨_, hr, hf⟩ := Finset.mem_sigma.mp hp |>.imp_right Finset.mem_sigma.mp
    obtain ⟨hri, hA, hB⟩ := hdata (by exact hf : (A, B) ∈ F i r)
    have hdisc := hsplit hA hB
    have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
    refine mem_gradeFamily.mpr ⟨Finset.union_subset (fun p hp => (hC hA hp).1)
      (fun p hp => (hD hB hp).1), ?_, ?_⟩
    · dsimp only [G]
      rw [Finset.card_union_of_disjoint hdisc, (mem_gradeFamily.mp hA).2.1, (mem_gradeFamily.mp hB).2.1]
      omega
    · change gradeSum grade (A ∪ B) = s
      have hga : gradeSum grade A = r * i := (mem_gradeFamily.mp hA).2.2
      have hgb : gradeSum grade B = s - r * i := (mem_gradeFamily.mp hB).2.2
      rw [gradeSum_union grade hdisc, hga, hgb]
      omega
  · rintro ⟨i, r, A, B⟩ hp ⟨i', r', A', B'⟩ hp' he
    obtain ⟨_, hr, hf⟩ := Finset.mem_sigma.mp hp |>.imp_right Finset.mem_sigma.mp
    obtain ⟨_, hr', hf'⟩ := Finset.mem_sigma.mp hp' |>.imp_right Finset.mem_sigma.mp
    obtain ⟨_, hA, hB⟩ := hdata (by exact hf : (A, B) ∈ F i r)
    obtain ⟨_, hA', hB'⟩ := hdata (by exact hf' : (A', B') ∈ F i' r')
    change A ∪ B = A' ∪ B' at he
    have hmin (i r i' r' : ℕ) (A B A' B' : Finset ℕ) (hr : r ∈ Icc 1 j)
        (hA : A ∈ C i r) (hA' : A' ∈ C i' r') (hB' : B' ∈ D i' r')
        (he : A ∪ B = A' ∪ B') : i' ≤ i := by
      have hcard := (mem_gradeFamily.mp hA).2.1
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by have := (Finset.mem_Icc.mp hr).1; omega : 0 < A.card)
      have hp' : p ∈ A' ∪ B' := he ▸ Finset.mem_union_left B hp
      rcases Finset.mem_union.mp hp' with h | h
      · rw [← (hC hA' h).2, (hC hA hp).2]
      · rw [← (hC hA hp).2]
        exact (hD hB' h).2.le
    have hii : i' = i := le_antisymm (hmin i r i' r' A B A' B' hr hA hA' hB' he)
      (hmin i' r' i r A' B' A B hr' hA' hA hB he.symm)
    subst i'
    have hEqA : A = A' := by
      have ha : (A ∪ B).filter (fun p => grade p = i) = A := hCfilter hA hB
      have ha' : (A' ∪ B').filter (fun p => grade p = i) = A' := hCfilter hA' hB'
      rw [← ha, ← ha', he]
    subst A'
    have hrEq : r' = r := ((mem_gradeFamily.mp hA').2.1).symm.trans (mem_gradeFamily.mp hA).2.1
    subst r'
    have hEqB : B = B' := by
      have e (Z : Finset ℕ) (hZ : Disjoint A Z) : (A ∪ Z) \ A = Z := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.empty_union,
          Finset.sdiff_eq_self_iff_disjoint]
        exact hZ.symm
      rw [← e B (hsplit hA hB), ← e B' (hsplit hA hB'), he]
    subst B'
    rfl
  · intro B hB
    obtain ⟨hBP, hcard, hgrade⟩ := mem_gradeFamily.mp hB
    have hB' : B.Nonempty := Finset.card_pos.mp (hcard ▸ hj)
    let p := leastGradeMarker grade B hB'
    let i := grade p
    let A := B.filter fun x => grade x = i
    let H := B.filter fun x => i < grade x
    have hp : p ∈ B := leastGradeMarker_mem grade B hB'
    have hA : A.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hi : i ∈ I := hI p (hBP hp)
    have hi' (q : ℕ) (hq : q ∈ B) : i ≤ grade q := leastGradeMarker_le grade B hB' hq
    have he : A ∪ H = B := by
      ext q
      simp only [A, H, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h => (hi' q h).eq_or_lt.elim
        (fun h' => Or.inl ⟨h, h'.symm⟩) (fun h' => Or.inr ⟨h, h'⟩)⟩
    have hrj : A.card ≤ j := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hcard
    have hAH : Disjoint A H :=
      Finset.disjoint_left.mpr (fun q hq hq' =>
        (ne_of_gt (Finset.mem_filter.mp hq').2 (Finset.mem_filter.mp hq).2).elim)
    have hsA : gradeSum grade A = A.card * i := gradeSum_const fun q hq => (Finset.mem_filter.mp hq).2
    change gradeSum grade B = s at hgrade
    have hs : A.card * i + gradeSum grade H = s := by
      rw [← hsA, ← gradeSum_union grade hAH, he, hgrade]
    have hcs : A.card + H.card = j := by
      rw [← Finset.card_union_of_disjoint hAH, he, hcard]
    have hAS : A.card * i ≤ s := by omega
    refine ⟨⟨i, A.card, A, H⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hA, hrj⟩, ?_⟩⟩, he⟩
    rw [show F i A.card = C i A.card ×ˢ D i A.card by simp [F, hAS]]
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · apply mem_gradeFamily.mpr
      exact ⟨fun q hq => Finset.mem_filter.mpr ⟨hBP (Finset.mem_filter.mp hq).1,
        (Finset.mem_filter.mp hq).2⟩, rfl, hsA⟩
    · apply mem_gradeFamily.mpr
      exact ⟨fun q hq => Finset.mem_filter.mpr ⟨hBP (Finset.mem_filter.mp hq).1,
        (Finset.mem_filter.mp hq).2⟩, by change H.card = j - A.card; omega,
        by change gradeSum grade H = s - A.card * i; omega⟩

end LegendreFloor.RedA

end PartToggleMinBin

section PartToggleSigned

open Finset Filter
open scoped Topology

namespace LegendreFloor.RedA

noncomputable section

def signedKernel (w : ℕ → ℝ) (j s L : ℕ) : ℝ :=
  ∑ g ∈ range (j + 1), ∑ x ∈ range (s + 1),
    (if x ≤ L then (-1 : ℝ) ^ g else 0) *
      (harmonicCoeff w g x * harmonicCoeff w (j - g) (s - x))

theorem signatureMass_union {A B : Finset ℕ} (h : Disjoint A B) :
    signatureMass (fun p : ℕ => (p : ℝ)⁻¹) (A ∪ B) =
      signatureMass (fun p : ℕ => (p : ℝ)⁻¹) A * signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B :=
  Finset.prod_union h

/-- Regroup the weighted sum over selected subsets by their two coordinates. -/
theorem sum_toggleSlices (P : Finset ℕ) (grade : ℕ → ℕ) (j s : ℕ) (c : ℕ → ℕ → ℝ) :
    (∑ B ∈ gradeFamily P grade j s, signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B *
      ∑ E ∈ B.powerset, c E.card (gradeSum grade E)) =
      ∑ g ∈ range (j + 1), ∑ x ∈ range (s + 1),
        c g x * gradedHarmonicPair P P grade g x (j - g) (s - x) := by
  let m : Finset ℕ → ℝ := signatureMass (fun p : ℕ => (p : ℝ)⁻¹)
  let f (E R : Finset ℕ) := c E.card (gradeSum grade E) * (m E * m R)
  calc
    _ = ∑ B ∈ gradeFamily P grade j s, ∑ E ∈ B.powerset, f E (B \ E) := by
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E hE => ?_
      have hsplit : m E * m (B \ E) = m B := by
        dsimp only [m]
        rw [← signatureMass_union disjoint_sdiff_self_right, Finset.union_comm,
          Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hE)]
      dsimp only [f]
      rw [hsplit, mul_comm]
    _ = ∑ g ∈ range (j + 1), ∑ x ∈ range (s + 1), ∑ E ∈ gradeFamily P grade g x,
        ∑ R ∈ gradeFamily (P \ E) grade (j - g) (s - x), f E R :=
      sum_label_parts_graded P grade j s f
    _ = _ := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => ?_
      rw [gradedHarmonicPair, Finset.mul_sum]
      refine Finset.sum_congr rfl fun E hE => ?_
      obtain ⟨_, hcard, hgrade⟩ := mem_gradeFamily.mp hE
      change gradeSum grade E = x at hgrade
      simp only [f, hcard, hgrade]
      rw [gradedHarmonic, familyMass, Finset.mul_sum, Finset.mul_sum]

/-- The finite signed sum is exactly the signed disjoint convolution. -/
theorem sum_toggleKernel_eq (P : Finset ℕ) (grade : ℕ → ℕ) (j s L : ℕ) :
    (∑ B ∈ gradeFamily P grade j s, signatureMass (fun p : ℕ => (p : ℝ)⁻¹) B * toggleKernel grade B L) =
      ∑ g ∈ range (j + 1), ∑ x ∈ range (s + 1),
        (if x ≤ L then (-1 : ℝ) ^ g else 0) * gradedHarmonicPair P P grade g x (j - g) (s - x) :=
  sum_toggleSlices P grade j s (fun g x => if x ≤ L then (-1 : ℝ) ^ g else 0)

end

end LegendreFloor.RedA

end PartToggleSigned

section PartHarmonicGeometry

open Finset

namespace LegendreFloor.RedA

noncomputable section

private def gradeEdge (K i : ℕ) : ℝ := if i = K then 0.2001 else gradeLower K i

/-- A consecutive run of cells is a single half-open prime band. -/
theorem gradePool_Ico_eq_band {K n b e : ℕ} (hn : 2 ≤ n) (hb : b < K)
    (hbe : b ≤ e) (heK : e ≤ K) : gradePool K n (Ico b e) =
      Sieve.band n (gradeLower K b) (if e = K then 0.2001 else gradeLower K e) := by
  change gradePool K n (Ico b e) = Sieve.band n (gradeLower K b) (gradeEdge K e)
  induction e with
  | zero =>
    have he : b = 0 := by omega
    subst b
    simp [gradePool,gradeEdge,show 0 ≠ K by omega,Sieve.band]
  | succ e ih =>
    by_cases he : b = e+1
    · subst b
      simp [gradePool,gradeEdge,show e+1 ≠ K by omega,Sieve.band]
    have hbe' : b ≤ e := by omega
    have heK' : e < K := by omega
    rw [Nat.Ico_succ_right_eq_insert_Ico hbe', gradePool, biUnion_insert,
      ← gradePool, ih hbe' heK'.le]
    ext p
    rw [mem_union, mem_gradeBand_iff hn, Sieve.mem_band_iff hn, Sieve.mem_band_iff hn]
    have h1 : gradeEdge K e = gradeLower K e := by simp [gradeEdge,heK'.ne]
    have h2 : gradeEdge K (e+1) = gradeUpper K e := rfl
    rw [h1,h2]
    have hl := gradeLower_mono K hbe'
    constructor
    · rintro (⟨hp, hpe, hpu⟩ | ⟨hp, hpl, hpe⟩)
      · exact ⟨hp,hl.trans hpe,hpu⟩
      · refine ⟨hp,hpl,hpe.trans_le ?_⟩
        by_cases heq : e+1 = K
        · rw [gradeUpper, ite_eq_left heq]
          have hK : 0 < K := by omega
          have h : (e : ℝ) ≤ K := by exact_mod_cast heK'.le
          unfold gradeLower
          apply (div_le_iff₀ (show 0 < 5 * (K : ℝ) by positivity)).mpr
          linarith
        · rw [gradeUpper, ite_eq_right heq]
          exact gradeLower_mono K (Nat.le_succ e)
    · rintro ⟨hp,hpl,hpu⟩
      by_cases h : gradeLower K e ≤ Sieve.size n p
      · exact Or.inl ⟨hp,h,hpu⟩
      · exact Or.inr ⟨hp,hpl,lt_of_not_ge h⟩

theorem gradePool_cost_bounds {K n b e : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (he : e ≤ K)
    {D : Finset ℕ} (hD : D ⊆ gradePool K n (Ico b e)) :
    D.card * b ≤ gradeSum (gradeCost K n) D ∧ gradeSum (gradeCost K n) D ≤ D.card * (e-1) := by
  have hf : Ico b e ⊆ Ico 1 K := Ico_subset_Ico hb he
  have hc : ∀ p ∈ D, b ≤ gradeCost K n p ∧ gradeCost K n p ≤ e-1 := by
    intro p hp
    have hp' := mem_Ico.mp ((mem_gradePool_iff hf hn).mp (hD hp)).1
    omega
  unfold gradeSum
  constructor
  · have hs := sum_le_sum (fun p hp => (hc p hp).1)
    simpa only [sum_const, smul_eq_mul] using hs
  · have hs := sum_le_sum (fun p hp => (hc p hp).2)
    simpa only [sum_const, smul_eq_mul] using hs

private theorem size_prod_eq (n : ℕ) (D : Finset ℕ) (hD : ∀ p ∈ D, p ≠ 0) :
    Sieve.size n (∏ p ∈ D, p) = ∑ p ∈ D, Sieve.size n p := by
  induction D using Finset.induction_on with
  | empty => simp [Sieve.size]
  | insert p D hp ih =>
    have hDh : ∀ q ∈ D, q ≠ 0 := fun q hq => hD q (mem_insert_of_mem hq)
    rw [prod_insert hp, Sieve.size_mul (hD p (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hDh),
      sum_insert hp, ih hDh]

theorem gradePool_prod_bounds {K n : ℕ} {J D : Finset ℕ} (hn : 2 ≤ n)
    (hJ : J ⊆ Ico 1 K) (hD : D ⊆ gradePool K n J) :
    gradeLower K (gradeSum (gradeCost K n) D) ≤ Sieve.size n (∏ p ∈ D, p) ∧
    Sieve.size n (∏ p ∈ D, p) ≤ gradeLower K (gradeSum (gradeCost K n) D + D.card) +
      0.0001 * ((D.filter (fun p => gradeCost K n p + 1 = K)).card : ℝ) := by
  have hp (p : ℕ) (h : p ∈ D) :=
    (mem_gradeBand_iff hn).mp ((mem_gradePool_iff hJ hn).mp (hD h)).2
  rw [size_prod_eq n D (fun p h => (hp p h).1.ne_zero)]
  have hlowsum : gradeLower K (gradeSum (gradeCost K n) D) =
      ∑ p ∈ D, gradeLower K (gradeCost K n p) := by
    simp only [gradeLower,gradeSum,Nat.cast_sum,Finset.sum_div]
  constructor
  · rw [hlowsum]
    exact sum_le_sum fun p h => (hp p h).2.1
  · have hKedge (hk : K ≠ 0) : gradeLower K K = 0.2 := by
      unfold gradeLower
      have hk' : (K : ℝ) ≠ 0 := by exact_mod_cast hk
      field_simp
      ring
    calc
      _ ≤ ∑ p ∈ D, (gradeLower K (gradeCost K n p+1) +
          if gradeCost K n p+1 = K then 0.0001 else 0) := by
        apply sum_le_sum
        intro p h
        have hu := (hp p h).2.2.le
        by_cases he : gradeCost K n p+1 = K
        · rw [ite_eq_left he, he, hKedge (by omega)]
          rw [gradeUpper, ite_eq_left he] at hu
          linarith
        · rw [ite_eq_right he, add_zero]
          simpa only [gradeUpper, ite_eq_right he] using hu
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm 0.0001]
        congr 1
        simp only [gradeLower, gradeSum, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
        rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]

end
end LegendreFloor.RedA

end PartHarmonicGeometry

section PartLabelGeometry

open Finset

namespace LegendreFloor.RedA

noncomputable section

open Sieve

def labelProd (D : Finset ℕ) : ℕ := ∏ q ∈ D,q

theorem labelProd_primeFactors {D : Finset ℕ} (hD : ∀ q ∈ D, q.Prime) :
    (labelProd D).primeFactors = D := Nat.primeFactors_prod hD

theorem labelProd_injOn {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Set.InjOn labelProd {D | D ⊆ S} := by
  intro A ha B hb he
  change A ⊆ S at ha
  change B ⊆ S at hb
  rw [← labelProd_primeFactors (fun q h => hS q (ha h)),
    ← labelProd_primeFactors (fun q h => hS q (hb h)), he]

theorem signatureMass_eq_inv_labelProd (D : Finset ℕ) :
    signatureMass (fun q : ℕ => (q:ℝ)⁻¹) D = (labelProd D : ℝ)⁻¹ := by
  rw [signatureMass,labelProd,Nat.cast_prod,Finset.prod_inv_distrib]

theorem labelProd_pos {D : Finset ℕ} (hD : ∀ q ∈ D, q.Prime) : 0 < labelProd D :=
  prod_pos fun q hq => (hD q hq).pos

theorem labelProd_dvd_iff {D : Finset ℕ} {m : ℕ} (hD : ∀ q ∈ D, q.Prime) (hm : m ≠ 0) :
    labelProd D ∣ m ↔ D ⊆ m.primeFactors := by
  constructor
  · intro h
    rw [← labelProd_primeFactors hD]
    exact Nat.primeFactors_mono h hm
  · intro h
    exact (Finset.prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd m)

theorem labelCard_le_of_window {n m : ℕ} {D : Finset ℕ} (hn : 2 ≤ n)
    (hm : m ∈ window n) {α : ℝ} (hα : 0 < α)
    (hD : ∀ q ∈ D, X n ^ α ≤ (q:ℝ)) (hd : labelProd D ∣ m)
    {T : ℕ} (hT : 2 ≤ (T:ℝ)*α) : D.card ≤ T := by
  have hX := x_gt hn
  have hp : X n ^ (α*(D.card:ℝ)) ≤ (labelProd D:ℝ) := by
    rw [labelProd,Nat.cast_prod,Real.rpow_mul (by positivity),Real.rpow_natCast,← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) hD
  have hm0 := window_ne_zero hm
  have hum : (m:ℝ) < X n ^ (2:ℝ) := by
    rw [Real.rpow_two]
    have hh := (mem_Ioc.mp hm).2
    have hh' : (m:ℝ) ≤ (n:ℝ)^2+2*n := by exact_mod_cast hh
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hq : (n:ℝ)^2+2*n < ((n:ℝ)^2)^2 := by nlinarith [sq_nonneg ((n:ℝ)^2-3)]
    exact hh'.trans_lt hq
  have hp' : (labelProd D:ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
  have hprec : α*(D.card:ℝ) < 2 :=
    (Real.rpow_lt_rpow_left_iff hX).mp (hp.trans_lt (hp'.trans_lt hum))
  have hlt : (D.card:ℝ) < T := by
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_left hh hα.le
    linarith
  exact_mod_cast hlt.le

theorem product_size_eq {n : ℕ} (D : Finset ℕ) (hD : ∀ d ∈ D, d ≠ 0) :
    size n (∏ d ∈ D,d) = ∑ d ∈ D,size n d := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [size]
  | @insert d S hd ih =>
    have hsub : ∀ d ∈ S, d ≠ 0 := fun d hm => hD d (mem_insert_of_mem hm)
    rw [prod_insert hd, sum_insert hd,
      size_mul (hD d (mem_insert_self ..)) (prod_ne_zero_iff.mpr hsub), ih hsub]

theorem grade_product_interval {K n : ℕ} {J D : Finset ℕ} (hn : 2 ≤ n) (hK : 1 < K)
    (hJ : J ⊆ Ico 1 K) (hD : D ⊆ gradePool K n J) :
    let s := gradeSum (gradeCost K n) D
    gradeLower K s ≤ size n (∏ q ∈ D,q) ∧
      (D.Nonempty → size n (∏ q ∈ D,q) < gradeLower K (s+D.card) +
        (1/10000:ℝ) * ((min D.card (s/(K-1)):ℕ):ℝ)) := by
  classical
  intro s
  let k (q : ℕ) := gradeCost K n q
  let F := D.filter (fun q => k q = K-1)
  have hmark (q : ℕ) (hq : q ∈ D) : q.Prime ∧ k q ∈ Ico 1 K ∧
      gradeLower K (k q) ≤ size n q ∧ size n q < gradeUpper K (k q) := by
    have hb := (mem_gradePool_iff hJ hn).mp (hD hq)
    have hkc : k q ∈ Ico 1 K := hJ hb.1
    have hs := (mem_gradeBand_iff hn).mp hb.2
    exact ⟨hs.1,hkc,hs.2.1,hs.2.2⟩
  have hpos : ∀ q ∈ D,q ≠ 0 := fun q hq => (hmark q hq).1.ne_zero
  have hF : F.card * (K-1) ≤ s := by
    have he : F.card*(K-1) = ∑ q ∈ F,k q := by
      rw [← Nat.nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro q hq
      exact (mem_filter.mp hq).2.symm
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.zero_le _
  have hdiv : F.card ≤ min D.card (s/(K-1)) := le_min (card_le_card (filter_subset _ _))
    ((Nat.le_div_iff_mul_le (by omega)).mpr hF)
  have hlar (q : ℕ) (hq : q ∈ D) : size n q <
      gradeLower K (k q+1) + if q ∈ F then (1/10000:ℝ) else 0 := by
    obtain ⟨_,hI,_,hup⟩ := hmark q hq
    by_cases he : k q = K-1
    · have hk : k q+1 = K := by omega
      have hk' : gradeLower K (k q+1) = 1/5 := by
        rw [hk,gradeLower]
        have hkr : (K:ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
        field_simp
      simp [gradeUpper,hk] at hup
      have hmem : q ∈ F := mem_filter.mpr ⟨hq,he⟩
      rw [ite_eq_left hmem,hk']
      linarith
    · have hk : k q+1 ≠ K := by omega
      have hmem : q ∉ F := fun h => he (mem_filter.mp h).2
      simpa [gradeUpper,hk,hmem] using hup
  rw [product_size_eq D hpos]
  constructor
  · unfold gradeLower
    change ((∑ q ∈ D,k q : ℕ):ℝ) / (5*(K:ℝ)) ≤ _
    rw [Nat.cast_sum,Finset.sum_div]
    exact sum_le_sum fun q hq => (hmark q hq).2.2.1
  · intro hne
    have hp := sum_lt_sum_of_nonempty hne hlar
    have he : ∑ q ∈ D,(gradeLower K (k q+1) + if q ∈ F then (1/10000:ℝ) else 0) =
        gradeLower K (s+D.card) + (1/10000:ℝ)*F.card := by
      rw [sum_add_distrib]
      congr 1
      · unfold gradeLower
        change ∑ q ∈ D, ((k q+1:ℕ):ℝ)/(5*(K:ℝ)) =
          (((∑ q ∈ D,k q:ℕ)+D.card:ℕ):ℝ)/(5*(K:ℝ))
        simp only [Nat.cast_add,Nat.cast_one,add_div,Finset.sum_add_distrib,← Finset.sum_div]
        rw [Nat.cast_sum]
        rw [sum_const,nsmul_eq_mul]
        ring
      · rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset ..),sum_const,nsmul_eq_mul,mul_comm]
    rw [he] at hp
    apply hp.trans_le
    have hf : (F.card:ℝ) ≤ ((min D.card (s/(K-1)):ℕ):ℝ) := by exact_mod_cast hdiv
    linarith

end

end LegendreFloor.RedA

end PartLabelGeometry

section PartBadDensity

open Filter Finset
open scoped Topology BigOperators

namespace LegendreFloor.RedA

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- Family-independent local relative estimate on all subsequences with positive mass. -/
def SubfamilyBound (P : ℝ) (count : ℕ → Finset α → ℝ)
    (w : ℕ → α → ℝ) (place : ℕ → α → ℝ) (sg : ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ E : ℕ → Finset α,
    (∀ᶠ n : ℕ in atTop, ∀ a ∈ E n, |place n a - P| ≤ δ) →
    ∀ c > 0, ∀ᶠ n : ℕ in atTop,
      c ≤ ∑ a ∈ E n, w n a →
      sg * count n (E n) ≤ (L+ε) * ∑ a ∈ E n, w n a

omit [DecidableEq α] in
theorem smallDeficientMass {count : ℕ → α → ℝ} {w place : ℕ → α → ℝ}
    {P sg L ρ : ℝ} (hρ : 0 < ρ)
    (h : SubfamilyBound P (fun n E => ∑ a ∈ E, count n a) w place sg L) :
    ∃ δ > 0, ∀ E : ℕ → Finset α,
      (∀ᶠ n : ℕ in atTop, ∀ a ∈ E n, |place n a - P| ≤ δ) →
      ∀ c > 0, ∀ᶠ n : ℕ in atTop,
        ∑ a ∈ (E n).filter (fun a => (L+ρ)*w n a < sg*count n a), w n a < c := by
  obtain ⟨δ,hδ,hE⟩ := h (ρ/2) (by positivity)
  refine ⟨δ,hδ,fun E hbox c hc => ?_⟩
  let bad (n : ℕ) := (E n).filter (fun a => (L+ρ)*w n a < sg*count n a)
  have hb : ∀ᶠ n : ℕ in atTop, ∀ a ∈ bad n, |place n a - P| ≤ δ :=
    hbox.mono fun n hn a ha => hn a (mem_filter.mp ha).1
  filter_upwards [hE bad hb c hc] with n hn
  by_contra! hmass
  specialize hn hmass
  have hb := sum_le_sum (s := bad n) (fun a ha => (mem_filter.mp ha).2.le)
  rw [← mul_sum, ← mul_sum] at hb
  have hmul : 0 < ρ * ∑ a ∈ bad n, w n a := mul_pos hρ (hc.trans_le hmass)
  linarith

open Sieve

def productIndicator (E : Finset ℕ) : AF := ⟨fun d => if d ∈ E ∧ d ≠ 0 then 1 else 0, by simp⟩

theorem productIndicator_apply (E : Finset ℕ) (d : ℕ) :
    productIndicator E d = if d ∈ E ∧ d ≠ 0 then 1 else 0 := rfl

def singleExponent (P : ℝ) : Unit → ℝ := fun _ => P

def productFamily (E : ℕ → Finset ℕ) : Family Unit := fun n _ => productIndicator (E n)

theorem productIndicator_pos (E : Finset ℕ) : Positive (productIndicator E) := by
  intro d
  rw [productIndicator_apply]
  split <;> norm_num

theorem productIndicator_unit (E : Finset ℕ) : UnitCoeff (productIndicator E) := by
  intro d
  rw [productIndicator_apply]
  split <;> norm_num

theorem productIndicator_located {n : ℕ} {P δ : ℝ} {E : Finset ℕ}
    (h : ∀ d ∈ E, |size n d - P| ≤ δ) : Located n (P-δ,P+δ) (productIndicator E) := by
  intro d hf
  have hd : d ∈ E := by
    by_contra hn
    exact hf (by simp [productIndicator_apply,hn])
  have hδ := abs_le.mp (h d hd)
  unfold Between
  constructor <;> linarith [hδ.1,hδ.2]

theorem productIndicator_mass {n : ℕ} {E : Finset ℕ} (h : E ⊆ Ioc 0 (edge n)) :
    mass n (productIndicator E) = ∑ d ∈ E, (1 : ℝ) / d := by
  unfold mass IwaniecLaborde.natDivMass
  calc
    _ = ∑ d ∈ E, productIndicator E d / (d : ℝ) := by
      symm
      apply sum_subset h
      intro d _ hn
      simp [productIndicator_apply, hn]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hz : d ≠ 0 := (mem_Ioc.mp (h hd)).1.ne'
      simp [productIndicator_apply,hd,hz]

theorem regular_productFamily {P δ c : ℝ} {E : ℕ → Finset ℕ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, E n ⊆ Ioc 0 (edge n) ∧
      (∀ d ∈ E n, |size n d-P| ≤ δ) ∧ c ≤ ∑ d ∈ E n, (1:ℝ)/d) :
    Regular (singleExponent P) δ (productFamily E) := by
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  refine ⟨fun i => ⟨productIndicator_pos _, productIndicator_unit _,
      productIndicator_located hn.2.1⟩, ?_⟩
  simpa [productFamily, productIndicator_mass hn.1] using hn.2.2

def normalizedQuotientCount (n : ℕ) (a : ℝ) (d : ℕ) : ℝ :=
  L n * ((window n).filter (fun m => d ∣ m ∧ (m/d).Coprime (IwaniecLaborde.primorial ⌈X n^a⌉₊))).card /
    (2*n)

theorem sift_productIndicator_eq (n z : ℕ) (E : Finset ℕ) :
    sift n z (productIndicator E) =
      ∑ d ∈ E, (((window n).filter (fun m => d ∣ m ∧ (m/d).Coprime (IwaniecLaborde.primorial z))).card : ℝ) := by
  unfold sift
  simp_rw [Dyadic2k.RI.convolution_apply]
  have he (m d : ℕ) (hd : d ∈ m.divisors) :
      productIndicator E d * sieveCond z (m/d) =
        if d ∈ E then if (m/d).Coprime (IwaniecLaborde.primorial z) then 1 else 0 else 0 := by
    rw [productIndicator_apply, sieveCond_apply (div_nonzero hd)]
    have hz : d ≠ 0 := fun he => by rw [he] at hd; simp at hd
    by_cases he : d ∈ E
    · rw [ite_eq_left (And.intro he hz), ite_eq_left he, one_mul]
    · rw [ite_eq_right (fun h => he h.1), ite_eq_right he, zero_mul]
  calc
    _ = ∑ m ∈ window n, ∑ d ∈ m.divisors, if d ∈ E then
        if (m/d).Coprime (IwaniecLaborde.primorial z) then 1 else 0 else 0 := by
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      exact he m
    _ = ∑ m ∈ window n, ∑ d ∈ E, if d ∣ m ∧ (m/d).Coprime (IwaniecLaborde.primorial z)
        then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro m hm
      have hz := window_ne_zero hm
      rw [← sum_filter, ← sum_filter]
      have hset : m.divisors.filter (· ∈ E) = E.filter (· ∣ m) := by
        ext d
        simp [Nat.mem_divisors, hz, and_comm]
      rw [hset]
      simp only [sum_filter]
      apply sum_congr rfl
      intro d _
      split_ifs <;> simp_all
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem normalizedQuotientCount_score (n : ℕ) (a : ℝ) (E : ℕ → Finset ℕ)
    (he : E n ⊆ Ioc 0 (edge n)) :
    score n (productFamily E n) a = (∑ d ∈ E n, normalizedQuotientCount n a d) /
        ∑ d ∈ E n, (1:ℝ)/d := by
  unfold score
  simp only [Fintype.prod_unique, productFamily, productIndicator_mass he,
    sift_productIndicator_eq, normalizedQuotientCount]
  rw [← sum_div, ← mul_sum, div_div]

theorem subfamilyBound_of_bound {P z sg L : ℝ}
    (hfill : ∀ δ > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c ≤ ∑ d ∈ (Ioc 0 (edge n)).filter (fun d => |size n d-P| ≤ δ), (1:ℝ)/d)
    (h : Bound (singleExponent P) z sg L) :
    SubfamilyBound P (fun n E => ∑ d ∈ E.filter (fun d => d ∈ Ioc 0 (edge n)),
      normalizedQuotientCount n z d)
      (fun n d => if d ∈ Ioc 0 (edge n) then (1:ℝ)/d else 0) size sg L := by
  classical
  intro ε hε
  obtain ⟨δ,hδ,hreg⟩ := h ε hε
  refine ⟨δ,hδ,fun E hbox c hc => ?_⟩
  let F (n : ℕ) : Finset ℕ := (E n).filter fun d => d ∈ Ioc 0 (edge n)
  have hF (n : ℕ) : F n ⊆ Ioc 0 (edge n) := fun d hd => (mem_filter.mp hd).2
  have htotal (n : ℕ) : ∑ d ∈ E n, (if d ∈ Ioc 0 (edge n) then (1:ℝ)/d else 0) =
      ∑ d ∈ F n, (1:ℝ)/d := (sum_filter ..).symm
  have hnear : ∀ᶠ n : ℕ in atTop, ∀ d ∈ F n, |size n d-P| ≤ δ :=
    hbox.mono fun n hn d hd => hn d (mem_filter.mp hd).1
  let fill (n : ℕ) : Finset ℕ := (Ioc 0 (edge n)).filter fun d => |size n d-P| ≤ δ
  let G (n : ℕ) : Finset ℕ := if c ≤ ∑ d ∈ F n, (1:ℝ)/d then F n else fill n
  have fill_subset (n : ℕ) : fill n ⊆ Ioc 0 (edge n) := filter_subset _ _
  have Gsub (n : ℕ) : G n ⊆ Ioc 0 (edge n) := by
    unfold G
    split <;> first | exact hF n | exact fill_subset n
  obtain ⟨c',hc',hG⟩ := hfill δ hδ
  have hRegular : Regular (singleExponent P) δ (productFamily G) := by
    apply regular_productFamily (lt_min hc hc')
    filter_upwards [hnear,hG] with n hn hf
    refine ⟨Gsub n, ?_, ?_⟩
    · intro d hd
      unfold G at hd
      split at hd
      · exact hn d hd
      · exact (mem_filter.mp hd).2
    · unfold G
      split
      · exact (min_le_left _ _).trans (by assumption)
      · exact (min_le_right _ _).trans hf
  filter_upwards [hreg _ hRegular z (by simpa using hδ)] with n hn hm
  rw [htotal] at hm ⊢
  have hg : G n = F n := ite_eq_left hm
  rw [normalizedQuotientCount_score n z G (Gsub n),hg,← mul_div_assoc] at hn
  exact (div_le_iff₀ (hc.trans_le hm)).mp hn

theorem harmonic_filler {P : ℝ} (hP : 0 < P) (hP' : P < 1) :
    ∀ δ > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c ≤ ∑ d ∈ (Ioc 0 (edge n)).filter (fun d => |size n d-P| ≤ δ), (1:ℝ)/d := by
  intro δ hδ
  let b := P + min (δ/2) ((1-P)/2)
  have hp : P < b := by
    dsimp [b]
    have := lt_min (by linarith : 0 < δ/2) (by linarith : 0 < (1-P)/2)
    linarith
  have hb : b < 1 := by
    dsimp [b]
    linarith [min_le_right (δ/2) ((1-P)/2)]
  have hlog : 0 < Real.log b - Real.log P := sub_pos.mpr (Real.log_lt_log hP hp)
  refine ⟨(Real.log b - Real.log P)/2, by positivity, ?_⟩
  have hc := (tendsto_band hP hp.le).eventually (eventually_gt_nhds (half_lt_self hlog))
  filter_upwards [hc,eventually_ge_atTop (2:ℕ)] with n hn hn2
  apply hn.le.trans
  apply sum_le_sum_of_subset_of_nonneg _ fun d _ _ => by positivity
  intro d hd
  obtain ⟨hprime,hlo,hhi⟩ := (mem_band_iff hn2).mp hd
  have hlarge : (d : ℝ) ≤ X n := by
    calc
      _ = X n ^ size n d := x_size hn2 hprime.ne_zero
      _ ≤ X n ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (x_gt hn2).le (hhi.trans hb).le
      _ = X n := Real.rpow_one _
  have hN : d ≤ n^2 := by
    unfold X at hlarge
    exact_mod_cast hlarge
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, hN.trans (Nat.le_add_right _ _)⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith
  · dsimp [b] at hhi
    linarith [min_le_left (δ/2) ((1-P)/2)]

end

end LegendreFloor.RedA

end PartBadDensity

section PartToggleFactorial

open Finset

namespace LegendreFloor.RedA

noncomputable section

/-- The graded convolution of a single occupied bin is its power divided by
the factorial, at the grade given by degree times bin index. -/
theorem harmonicCoeff_single (w : ℕ → ℝ) (i r : ℕ) :
    harmonicCoeff (fun k => if k = i then w k else 0) r (r * i) =
      w i ^ r / (r.factorial : ℝ) := by
  induction r with
  | zero => simp [harmonicCoeff]
  | succ r ih =>
    rw [harmonicCoeff]
    have hi : i ∈ range ((r + 1) * i + 1) := by
      apply Finset.mem_range.mpr
      have h : i ≤ (r + 1) * i := by
        simpa only [one_mul] using Nat.mul_le_mul_right i (show 1 ≤ r + 1 by omega)
      omega
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', hi, ite_true]
    have he : (r + 1) * i - i = r * i := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    rw [he, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    field_simp

theorem harmonicCoeff_single_eq (w : ℕ → ℝ) (i r s : ℕ) :
    harmonicCoeff (fun k => if k = i then w k else 0) r s =
      if s = r * i then w i ^ r / (r.factorial : ℝ) else 0 := by
  by_cases hs : s = r * i
  · simpa only [hs, ite_true] using harmonicCoeff_single w i r
  rw [ite_eq_right hs]
  induction r generalizing s with
  | zero =>
    have h : s ≠ 0 := by simpa only [Nat.zero_mul] using hs
    simp only [harmonicCoeff, h, ite_false]
  | succ r ih =>
    rw [harmonicCoeff]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq']
    by_cases hi : i ∈ range (s + 1)
    · have hi' : i ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hne : s - i ≠ r * i := by
        intro he
        apply hs
        rw [Nat.add_mul, Nat.one_mul, ← he]
        omega
      rw [ite_eq_left hi, ih _ hne, mul_zero, zero_div]
    · simp only [hi, ite_false, zero_div]

theorem harmonicCoeff_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (r s : ℕ) :
    0 ≤ harmonicCoeff w r s := by
  induction r generalizing s with
  | zero => unfold harmonicCoeff; split_ifs <;> norm_num
  | succ r ih =>
    unfold harmonicCoeff
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ih _)) (by positivity)

theorem distinguished_weight {w : ℝ} {r z : ℕ} (hr : 0 < r) (hz : z < r) :
    (r : ℝ) * (w ^ r / (r.factorial : ℝ) * ((r - 1).choose z : ℝ)) =
      w * (w ^ z / (z.factorial : ℝ)) *
        (w ^ (r - 1 - z) / ((r - 1 - z).factorial : ℝ)) := by
  have hm : z ≤ r - 1 := by omega
  have he : (((r - 1).choose z : ℕ) : ℝ) * (z.factorial : ℝ) *
      ((r - 1 - z).factorial : ℝ) = ((r - 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hrf : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    have hr' : r - 1 + 1 = r := by omega
    exact_mod_cast (by simpa only [hr'] using Nat.factorial_succ (r - 1))
  have hE : r = 1 + z + (r - 1 - z) := by omega
  have hP : w ^ r = w * w ^ z * w ^ (r - 1 - z) := by
    calc w ^ r = w ^ (1 + z + (r - 1 - z)) := congrArg (w ^ ·) hE
         _ = _ := by rw [pow_add, pow_add, pow_one]
  have hr₀ : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h₁ : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
  have h₂ : (z.factorial : ℝ) ≠ 0 := by positivity
  have h₃ : ((r - 1 - z).factorial : ℝ) ≠ 0 := by positivity
  rw [hrf, hP]
  field_simp
  linear_combination w * w ^ z * w ^ (r - 1 - z) * he

end

end LegendreFloor.RedA

end PartToggleFactorial

section PartHarmonicOperators

open Finset

namespace LegendreFloor.RedA

noncomputable section

abbrev GradeField := ℕ → ℕ → ℝ

def GradeSupported (N T : ℕ) (F : GradeField) : Prop :=
  ∀ i s, N < i ∨ T < s → F i s = 0

def gradeConvolve (N T : ℕ) (w : ℕ → ℝ) (F : GradeField) (i s : ℕ) : ℝ :=
  ∑ r ∈ range (N+1), ∑ v ∈ range (T+1), harmonicCoeff w r v * F (i+r) (s+v)

def expShift (N a : ℕ) (u : ℝ) (F : GradeField) (i s : ℕ) : ℝ :=
  ∑ r ∈ range (N+1), u^r / (r.factorial : ℝ) * F (i+r) (s+r*a)

def maskVisible (K y : ℕ) (F : GradeField) (i s : ℕ) : ℝ := if s+y < K then F i s else 0

def expShifts (N : ℕ) (w : ℕ → ℝ) (b : ℕ) : ℕ → GradeField → GradeField
  | 0, F => F
  | l+1, F => expShift N b (w b) (expShifts N w (b+1) l F)

theorem gradeConvolve_supported {N T : ℕ} (w : ℕ → ℝ) {F : GradeField}
    (hF : GradeSupported N T F) : GradeSupported N T (gradeConvolve N T w F) := by
  intro i s h
  unfold gradeConvolve
  apply sum_eq_zero
  intro r _
  apply sum_eq_zero
  intro v _
  rw [hF _ _ (by omega), mul_zero]

theorem expShift_supported {N T a : ℕ} (u : ℝ) {F : GradeField}
    (hF : GradeSupported N T F) : GradeSupported N T (expShift N a u F) := by
  intro i s h
  unfold expShift
  apply sum_eq_zero
  intro r _
  rw [hF _ _ (by omega), mul_zero]

theorem maskVisible_supported {N T K y : ℕ} {F : GradeField}
    (hF : GradeSupported N T F) : GradeSupported N T (maskVisible K y F) := by
  intro i s h
  simp [maskVisible,hF i s h]

end
end LegendreFloor.RedA

end PartHarmonicOperators

section PartToggleRedistribute

open Finset

namespace LegendreFloor.RedA

/-- Redistribute the markers in the lowest cell between the two sides of
a distinguished marker, keeping the total degree and grade fixed. -/
theorem sum_redistribute_minimum (i j s : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ r ∈ Icc 1 j, if r * i ≤ s then ∑ z ∈ range r,
      ∑ g ∈ range (j - r + 1), ∑ x ∈ range (s - r * i + 1), f r z g x else 0) =
    ∑ a ∈ range j, ∑ b ∈ range (s - i + 1), ∑ z ∈ range (a + 1),
      ∑ u ∈ range (j - 1 - a + 1),
        if z * i ≤ b ∧ u * i ≤ s - i - b ∧ i ≤ s then
          f (z + u + 1) z (a - z) (b - z * i) else 0 := by
  let T := (Icc 1 j).sigma (fun r => if r * i ≤ s then
    (range r).sigma (fun _ => (range (j - r + 1)).sigma (fun _ => range (s - r * i + 1))) else ∅)
  let U := (range j).sigma (fun a => (range (s - i + 1)).sigma (fun b =>
    (range (a + 1)).sigma (fun z =>
      (range (j - 1 - a + 1)).filter (fun u => z * i ≤ b ∧ u * i ≤ s - i - b ∧ i ≤ s))))
  let F : (Σ r : ℕ, Σ z : ℕ, Σ g : ℕ, ℕ) → ℝ := fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2
  let G : (Σ a : ℕ, Σ b : ℕ, Σ z : ℕ, ℕ) → ℝ :=
    fun p => f (p.2.2.1 + p.2.2.2 + 1) p.2.2.1 (p.1 - p.2.2.1) (p.2.1 - p.2.2.1 * i)
  let forward : (Σ r : ℕ, Σ z : ℕ, Σ g : ℕ, ℕ) → (Σ a : ℕ, Σ b : ℕ, Σ z : ℕ, ℕ) :=
    fun ⟨r,z,g,x⟩ => ⟨z+g,z*i+x,z,r-1-z⟩
  let reverse : (Σ a : ℕ, Σ b : ℕ, Σ z : ℕ, ℕ) → (Σ r : ℕ, Σ z : ℕ, Σ g : ℕ, ℕ) :=
    fun ⟨a,b,z,u⟩ => ⟨z+u+1,z,a-z,b-z*i⟩
  have hT (r z g x : ℕ) : (⟨r,z,g,x⟩ : Σ r : ℕ, Σ z : ℕ, Σ g : ℕ, ℕ) ∈ T ↔
      (1 ≤ r ∧ r ≤ j) ∧ (r*i ≤ s ∧ z < r ∧ g ≤ j-r ∧ x ≤ s-r*i) := by
    by_cases h : r*i ≤ s <;> simp [T, h, Finset.mem_sigma]
  have hU (a b z u : ℕ) : (⟨a,b,z,u⟩ : Σ a : ℕ, Σ b : ℕ, Σ z : ℕ, ℕ) ∈ U ↔
      a < j ∧ b ≤ s-i ∧ z ≤ a ∧ u ≤ j-1-a ∧ z*i ≤ b ∧ u*i ≤ s-i-b ∧ i ≤ s := by
    simp [U, Finset.mem_sigma]
  have hsT : ∑ p ∈ T, F p =
      ∑ r ∈ Icc 1 j, if r * i ≤ s then ∑ z ∈ range r,
        ∑ g ∈ range (j - r + 1), ∑ x ∈ range (s - r * i + 1), f r z g x else 0 := by
    dsimp only [T, F]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r * i ≤ s <;> simp [hr, Finset.sum_sigma]
  have hsU : ∑ p ∈ U, G p =
      ∑ a ∈ range j, ∑ b ∈ range (s - i + 1), ∑ z ∈ range (a + 1),
        ∑ u ∈ range (j - 1 - a + 1),
          if z * i ≤ b ∧ u * i ≤ s - i - b ∧ i ≤ s then
            f (z + u + 1) z (a - z) (b - z * i) else 0 := by
    simp only [U, G, Finset.sum_sigma, Finset.sum_filter]
  rw [← hsT, ← hsU]
  refine Finset.sum_nbij' forward reverse ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,z,g,x⟩ hp
    rw [hT] at hp
    change (⟨z+g,z*i+x,z,r-1-z⟩ : Σ a : ℕ, Σ b : ℕ, Σ z : ℕ, ℕ) ∈ U
    rw [hU]
    have he : r * i = z*i + (r-1-z)*i+i := by
      calc _ = (z + (r - 1 - z) + 1) * i := congrArg (· * i) (by omega)
           _ = _ := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  · rintro ⟨a,b,z,u⟩ hp
    rw [hU] at hp
    change (⟨z+u+1,z,a-z,b-z*i⟩ : Σ r : ℕ, Σ z : ℕ, Σ g : ℕ, ℕ) ∈ T
    rw [hT]
    have he : (z+u+1)*i = z*i+u*i+i := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  · rintro ⟨r,z,g,x⟩ hp
    rw [hT] at hp
    change (⟨z+(r-1-z)+1,z,z+g-z,z*i+x-z*i⟩ : Σ r : ℕ, Σ z : ℕ, Σ g : ℕ, ℕ) = ⟨r,z,g,x⟩
    have he : z + (r - 1 - z) + 1 = r := by omega
    simp [he]
  · rintro ⟨a,b,z,u⟩ hp
    rw [hU] at hp
    change (⟨z+(a-z),z*i+(b-z*i),z,z+u+1-1-z⟩ : Σ a : ℕ, Σ b : ℕ, Σ z : ℕ, ℕ) = ⟨a,b,z,u⟩
    have h₁ : z + (a-z) = a := by omega
    have h₂ : z*i+(b-z*i) = b := by omega
    simp [h₁,h₂]
  · rintro ⟨r,z,g,x⟩ hp
    rw [hT] at hp
    change f r z g x = f (z+(r-1-z)+1) z (z+g-z) (z*i+x-z*i)
    have he : z + (r-1-z) + 1 = r := by omega
    simp [he]

end LegendreFloor.RedA

end PartToggleRedistribute

section PartHarmonicHorner

open Finset

namespace LegendreFloor.RedA

noncomputable section

def hornerShift (N a : ℕ) (x : ℝ) (F : GradeField) : ℕ → GradeField
  | 0 => F
  | k+1 => fun i s => F i s + x / ((N-k : ℕ) : ℝ) * hornerShift N a x F k (i+1) (s+a)

theorem hornerShift_supported {N T a : ℕ} (x : ℝ) {F : GradeField}
    (hF : GradeSupported N T F) (k : ℕ) : GradeSupported N T (hornerShift N a x F k) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    intro i s h
    simp only [hornerShift]
    rw [hF i s h,ih (i+1) (s+a) (by omega),mul_zero,add_zero]

private theorem hornerShift_series (N a : ℕ) (x : ℝ) (F : GradeField) (k : ℕ) (hk : k ≤ N)
    (i s : ℕ) : hornerShift N a x F k i s = ∑ r ∈ range (k+1),
      x^r * ((N-k).factorial : ℝ) / (((N-k+r).factorial : ℕ) : ℝ) * F (i+r) (s+r*a) := by
  induction k generalizing i s with
  | zero => simp [hornerShift, Nat.factorial_ne_zero]
  | succ k ih =>
    have hN : N-k = (N-(k+1))+1 := by omega
    have hNk : (0:ℝ) < ((N-k : ℕ) : ℝ) := by exact_mod_cast (show 0 < N-k by omega)
    simp only [hornerShift]
    rw [ih (by omega), sum_range_succ' _ (k+1), mul_sum]
    have hF0 : x^0 * ((N-(k+1)).factorial : ℝ) /
          ((N-(k+1)+0).factorial : ℝ) * F (i+0) (s+0*a) = F i s := by
      simp [Nat.factorial_ne_zero]
    rw [hF0, add_comm (F i s)]
    congr 1
    apply sum_congr rfl
    intro r _
    have hden : N-k+r = N-(k+1)+(r+1) := by omega
    have hdeg : i+1+r = i+(r+1) := by omega
    have hcost : s+a+r*a = s+(r+1)*a := by rw [Nat.succ_mul]; omega
    rw [hdeg,hcost,← mul_assoc]
    congr 1
    have hfac : ((N-k).factorial : ℝ) = ((N-k : ℕ) : ℝ) * ((N-(k+1)).factorial : ℝ) := by
      conv_lhs => rw [hN, Nat.factorial_succ, Nat.cast_mul, ← hN]
    rw [pow_succ, hfac, ← hden]
    field_simp

theorem hornerShift_eq_expShift (N a : ℕ) (x : ℝ) (F : GradeField) :
    hornerShift N a x F N = expShift N a x F := by
  funext i s
  rw [hornerShift_series N a x F N le_rfl]
  simp [expShift]

def alt (F : GradeField) (i s : ℕ) : ℝ := (-1 : ℝ)^i * F i s

private theorem sign_sq (i : ℕ) : (-1 : ℝ)^i * (-1 : ℝ)^i = 1 := by
  rw [← mul_pow]
  norm_num

theorem alt_alt (F : GradeField) : alt (alt F) = F := by
  funext i s
  rw [alt, alt, ← mul_assoc, sign_sq, one_mul]

theorem expShift_neg (N a : ℕ) (x : ℝ) (F : GradeField) :
    expShift N a (-x) F = alt (expShift N a x (alt F)) := by
  funext i s
  unfold expShift alt
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  have hp : (-x)^r = (-1 : ℝ)^r * x^r := by rw [← mul_pow, neg_one_mul]
  rw [hp, pow_add]
  calc
    _ = ((-1:ℝ)^i * (-1:ℝ)^i) * (((-1:ℝ)^r * x^r) / (r.factorial : ℝ) * F (i+r) (s+r*a)) := by
      rw [sign_sq, one_mul]
    _ = _ := by ring

theorem expShifts_neg (N : ℕ) (w : ℕ → ℝ) (b l : ℕ) (F : GradeField) :
    expShifts N (fun a => -w a) b l F = alt (expShifts N w b l (alt F)) := by
  induction l generalizing b with
  | zero => rw [expShifts, expShifts, alt_alt]
  | succ l ih => rw [expShifts, ih, expShift_neg, alt_alt, expShifts]

end
end LegendreFloor.RedA

end PartHarmonicHorner
