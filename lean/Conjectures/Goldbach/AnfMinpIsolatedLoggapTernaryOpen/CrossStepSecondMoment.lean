import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.SecondMomentCore

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators Classical



theorem anchored_progressions_inter {q₁ q₂ J h₁ h₂ : ℕ} (n : ℤ)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (hJ₁ : J < q₁) (_hJ₂ : J < q₂) (hh₁ : h₁ ∈ Icc 1 J) (hh₂ : h₂ ∈ Icc 1 J) :
    progression q₁ (n-(q₁:ℤ)*h₁) J ∩ progression q₂ (n-(q₂:ℤ)*h₂) J = {n} := by
  ext z
  simp only [mem_inter,mem_singleton]
  refine ⟨?_,?_⟩
  · rintro ⟨hz₁,hz₂⟩
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hz₁
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hz₂
    have he : (q₁:ℤ)*((i:ℤ)-h₁) = (q₂:ℤ)*((j:ℤ)-h₂) := by
      linear_combination hi'-hj'
    have hd : (q₁:ℤ) ∣ (q₂:ℤ)*((j:ℤ)-h₂) := ⟨(i:ℤ)-h₁,he.symm⟩
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
    have hjdiv := (hq₁.dvd_mul.mp hd).resolve_left
      (fun h => hne ((Nat.dvd_prime hq₂).mp h |>.resolve_left hq₁.ne_one))
    have hj0 := Nat.eq_zero_of_dvd_of_lt hjdiv ((abs_index_diff_le hh₂ hj).trans_lt hJ₁)
    have hj'': j = h₂ := by omega
    rw [hj''] at hj'
    linarith only [hj']
  · intro h
    subst z
    exact ⟨anchor_mem_progression q₁ n hh₁,anchor_mem_progression q₂ n hh₂⟩




theorem anchored_weight_product_eq (P₁ P₂ : Finset ℕ)
    (a₁ : ResidueChoices P₁) (a₂ : ResidueChoices P₂)
    {q₁ q₂ J h₁ h₂ : ℕ} (n : ℤ) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hne : q₁ ≠ q₂) (hJ₁ : J < q₁) (hJ₂ : J < q₂)
    (hh₁ : h₁ ∈ Icc 1 J) (hh₂ : h₂ ∈ Icc 1 J) (hs : survives P₁ a₁ n)
    (hσ : 0 < sieveDensity P₂) :
    anchoredWeight P₁ P₂ a₁ a₂ q₁ n J h₁ * anchoredWeight P₁ P₂ a₁ a₂ q₂ n J h₂ =
      weight P₂ a₂ (retained P₁ a₁ q₁ (n-(q₁:ℤ)*h₁) J ∪
        retained P₁ a₁ q₂ (n-(q₂:ℤ)*h₂) J) / sieveDensity P₂ := by
  let T := retained P₁ a₁ q₁ (n-(q₁:ℤ)*h₁) J
  let S := retained P₁ a₁ q₂ (n-(q₂:ℤ)*h₂) J
  have hT : n ∈ T := mem_filter.mpr ⟨anchor_mem_progression q₁ n hh₁,hs⟩
  have hS : n ∈ S := mem_filter.mpr ⟨anchor_mem_progression q₂ n hh₂,hs⟩
  have hinter : T ∩ S = {n} := by
    apply subset_antisymm
    · rw [← anchored_progressions_inter n hq₁ hq₂ hne hJ₁ hJ₂ hh₁ hh₂]
      exact Finset.inter_subset_inter (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · exact Finset.singleton_subset_iff.mpr (mem_inter.mpr ⟨hT,hS⟩)
  rw [anchoredWeight_eq _ _ _ _ _ _ _ _ hh₁,anchoredWeight_eq _ _ _ _ _ _ _ _ hh₂,
    ite_eq_left hs,ite_eq_left hs,weight_mul_eq_union_div _ _ _ _ hσ]
  change _ / sieveDensity P₂^(T∩S).card = _
  rw [hinter,card_singleton,pow_one]

private noncomputable def anchoredCross (P : Finset ℕ) (q₁ q₂ J h₁ h₂ : ℕ) : ℝ :=
  ∑ i ∈ (Icc 1 J).erase h₁, ∑ j ∈ (Icc 1 J).erase h₂,
    collisionError P (16*(J:ℝ)^2) ((q₂:ℤ)*((j:ℤ)-h₂)-(q₁:ℤ)*((i:ℤ)-h₁))

private theorem anchoredCross_nonneg (P : Finset ℕ) (q₁ q₂ J h₁ h₂ : ℕ) :
    0 ≤ anchoredCross P q₁ q₂ J h₁ h₂ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    collisionError_nonneg P (by positivity) _

private theorem exclusive_pairs_le_anchoredCross (P : Finset ℕ) {q₁ q₂ J h₁ h₂ : ℕ} (n : ℤ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hh₁ : h₁ ∈ Icc 1 J) (hh₂ : h₂ ∈ Icc 1 J) :
    let V := progression q₁ (n-(q₁:ℤ)*h₁) J
    let W := progression q₂ (n-(q₂:ℤ)*h₂) J
    (∑ u ∈ V\W, ∑ v ∈ W\V, collisionError P (16*(J:ℝ)^2) (v-u)) ≤
      anchoredCross P q₁ q₂ J h₁ h₂ := by
  dsimp only
  let V := progression q₁ (n-(q₁:ℤ)*h₁) J
  let W := progression q₂ (n-(q₂:ℤ)*h₂) J
  let I := (Icc 1 J).erase h₁
  let J' := (Icc 1 J).erase h₂
  let X := I.image (fun i : ℕ => n-(q₁:ℤ)*h₁+(q₁:ℤ)*i)
  let Y := J'.image (fun j : ℕ => n-(q₂:ℤ)*h₂+(q₂:ℤ)*j)
  have hx : V\W ⊆ X := by
    intro x hx
    obtain ⟨hxV,hxW⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,he⟩ := mem_image.mp hxV
    refine mem_image.mpr ⟨i,mem_erase.mpr ⟨?_,hi⟩,he⟩
    intro h
    subst i
    have hxn : x = n := by linarith only [he]
    exact hxW (hxn ▸ anchor_mem_progression q₂ n hh₂)
  have hy : W\V ⊆ Y := by
    intro y hy
    obtain ⟨hyW,hyV⟩ := mem_sdiff.mp hy
    obtain ⟨j,hj,he⟩ := mem_image.mp hyW
    refine mem_image.mpr ⟨j,mem_erase.mpr ⟨?_,hj⟩,he⟩
    intro h
    subst j
    have hyn : y = n := by linarith only [he]
    exact hyV (hyn ▸ anchor_mem_progression q₁ n hh₁)
  calc
    _ ≤ ∑ u ∈ X, ∑ v ∈ Y, collisionError P (16*(J:ℝ)^2) (v-u) := by
      apply (Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg hy
        (fun _ _ _ => collisionError_nonneg P (by positivity) _)).trans
      exact Finset.sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => Finset.sum_nonneg fun _ _ =>
        collisionError_nonneg P (by positivity) _)
    _ = _ := by
      dsimp only [X,Y,anchoredCross,I,J']
      rw [progression_sum_image hq₁]
      apply Finset.sum_congr rfl
      intro i _
      rw [progression_sum_image hq₂]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring

private theorem anchored_pair_error (P₁ P₂ : Finset ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (n : ℤ) {q₁ q₂ J h₁ h₂ B : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hh₁ : h₁ ∈ Icc 1 J) (hh₂ : h₂ ∈ Icc 1 J) (hJ : 2 ≤ J) (hB : 16*J^2 ≤ B)
    (hJ₁ : J < q₁) (hJ₂ : J < q₂) (hP₁ : ∀ p ∈ P₁, p.Prime)
    (hP₂ : ∀ p ∈ P₂, p.Prime ∧ B < p ∧ p < q₁ ∧ p < q₂) :
    |mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      anchoredWeight P₁ P₂ a₁ a₂ q₁ n J h₁ * anchoredWeight P₁ P₂ a₁ a₂ q₂ n J h₂)) -
      sieveDensity P₁/sieveDensity P₂| ≤
      ((8*(J:ℝ)^2/(B:ℝ)+4*anchoredCross P₂ q₁ q₂ J h₁ h₂/(J:ℝ)^2)/sieveDensity P₂ +
        if q₁ = q₂ then 1/sieveDensity P₂^(2*J)+1/sieveDensity P₂ else 0)*sieveDensity P₁ := by
  classical
  let σ := sieveDensity P₂
  have hσ := sieveDensity_pos_le_one P₂ fun p hp => (hP₂ p hp).1
  have hσ0 : 0 < σ := hσ.1
  let f (a₁ : ResidueChoices P₁) := mean (fun a₂ : ResidueChoices P₂ =>
    weight P₂ a₂ (retained P₁ a₁ q₁ (n-(q₁:ℤ)*h₁) J) *
      weight P₂ a₂ (retained P₁ a₁ q₂ (n-(q₂:ℤ)*h₂) J))
  have hg (a₁ : ResidueChoices P₁) :
      mean (fun a₂ : ResidueChoices P₂ =>
        anchoredWeight P₁ P₂ a₁ a₂ q₁ n J h₁ * anchoredWeight P₁ P₂ a₁ a₂ q₂ n J h₂) =
        if survives P₁ a₁ n then f a₁ else 0 := by
    unfold f
    simp_rw [anchoredWeight_eq _ _ a₁ _ _ _ _ _ hh₁,
      anchoredWeight_eq _ _ a₁ _ _ _ _ _ hh₂]
    by_cases hs : survives P₁ a₁ n <;> simp [hs,mean_const]
  simp_rw [hg]
  have hn : 0 ≤ 8*(J:ℝ)^2/(B:ℝ)+4*anchoredCross P₂ q₁ q₂ J h₁ h₂/(J:ℝ)^2 := by
    have := anchoredCross_nonneg P₂ q₁ q₂ J h₁ h₂
    positivity
  rw [← mul_one_div, mul_comm (sieveDensity P₁)]
  apply mean_gated_error P₁ hP₁ n
  intro a₁ hs
  let T := retained P₁ a₁ q₁ (n-(q₁:ℤ)*h₁) J
  let S := retained P₁ a₁ q₂ (n-(q₂:ℤ)*h₂) J
  by_cases he : q₁ = q₂
  · have hw (a : ResidueChoices P₂) (U : Finset ℤ) (hU : U.card ≤ J) :=
      weight_bounds P₂ a U hU hσ.1 hσ.2
    have hT : T.card ≤ J := (card_le_card (Finset.filter_subset _ _)).trans (progression_card_le _ _ _)
    have hS : S.card ≤ J := (card_le_card (Finset.filter_subset _ _)).trans (progression_card_le _ _ _)
    have hprod (a : ResidueChoices P₂) :
        0 ≤ weight P₂ a T * weight P₂ a S ∧ weight P₂ a T * weight P₂ a S ≤ 1/σ^(2*J) := by
      obtain ⟨hT0,hTle⟩ := hw a T hT
      obtain ⟨hS0,hSle⟩ := hw a S hS
      exact ⟨mul_nonneg hT0 hS0,(mul_le_mul hTle hSle hS0 (by positivity : 0 ≤ 1/σ^J)).trans
        (by rw [div_mul_div_comm,one_mul,← pow_add,two_mul])⟩
    have hlow : 0 ≤ f a₁ := by
      unfold f mean
      exact div_nonneg (Finset.sum_nonneg fun a _ => (hprod a).1) (Nat.cast_nonneg _)
    have hhigh : f a₁ ≤ 1/σ^(2*J) := by
      simpa only [f,mean_const] using
        (mean_mono (f := fun a : ResidueChoices P₂ => weight P₂ a T * weight P₂ a S)
          (g := fun _ => 1/σ^(2*J)) (fun a => (hprod a).2))
    rw [ite_eq_left he]
    have hb : |f a₁-1/σ| ≤ 1/σ^(2*J)+1/σ := by
      apply abs_le.mpr
      constructor <;> linarith [show 0 ≤ 1/σ^(2*J) by positivity, show 0 ≤ 1/σ by positivity]
    exact hb.trans (le_add_of_nonneg_left (div_nonneg hn hσ0.le))
  · have hnorm : f a₁ = (mean fun a₂ : ResidueChoices P₂ => weight P₂ a₂ (T∪S))/σ := by
      change (mean fun a₂ : ResidueChoices P₂ => weight P₂ a₂ T * weight P₂ a₂ S) = _
      have ha (a₂ : ResidueChoices P₂) :
          weight P₂ a₂ T * weight P₂ a₂ S = weight P₂ a₂ (T∪S)/σ := by
        simpa only [T,S,anchoredWeight_eq _ _ _ _ _ _ _ _ hh₁,
          anchoredWeight_eq _ _ _ _ _ _ _ _ hh₂,ite_eq_left hs] using
          anchored_weight_product_eq P₁ P₂ a₁ a₂ n hq₁ hq₂ he hJ₁ hJ₂ hh₁ hh₂ hs hσ.1
      simp_rw [ha,div_eq_inv_mul,mean_mul]
    rw [ite_eq_right he,add_zero,hnorm]
    change |(mean fun a₂ : ResidueChoices P₂ => weight P₂ a₂ (T∪S))/σ-1/σ| ≤ _
    rw [← sub_div,abs_div,abs_of_pos hσ.1]
    apply div_le_div_of_nonneg_right _ hσ.1.le
    exact mean_union_progressions_error P₂ (n-(q₁:ℤ)*h₁) (n-(q₂:ℤ)*h₂) hq₁ hq₂ hJ hB hP₂
      (union_subset_union (filter_subset _ _) (filter_subset _ _))
      (exclusive_pairs_le_anchoredCross P₂ n hq₁.pos hq₂.pos hh₁ hh₂)



theorem cross_step_second_moment
    (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (Q : Finset ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (J B h₁ h₂ : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hJ : 2 ≤ J) (hB : 16*J^2 ≤ B)
    (hh₁ : h₁ ∈ Icc 1 J) (hh₂ : h₂ ∈ Icc 1 J)
    (hQ : ∀ q ∈ Q, q.Prime ∧ J < q)
    (hP₁ : ∀ p ∈ P₁, p.Prime)
    (hBP : ∀ p ∈ P₂, p.Prime ∧ B < p)
    (hP : ∀ q ∈ Q, ∀ p ∈ P₂, p < q)
    (havg : ∀ r s : ℤ, 0 < r.natAbs → r.natAbs ≤ J →
      (∑ q ∈ Q, collisionError P₂ (16*(J:ℝ)^2) ((q:ℤ)*r+s)) ≤ η*Q.card) :
    let Z := N ×ˢ (Q ×ˢ Q)
    let μ := sieveDensity P₁/sieveDensity P₂
    |mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      ∑ z ∈ Z, anchoredWeight P₁ P₂ a₁ a₂ z.2.1 z.1 J h₁ *
        anchoredWeight P₁ P₂ a₁ a₂ z.2.2 z.1 J h₂)) - μ*(Z.card:ℝ)| ≤
      (8*(J:ℝ)^2/(B:ℝ)+4*η)*μ*Z.card +
        (1/sieveDensity P₂^(2*J)+1/sieveDensity P₂)*sieveDensity P₁*N.card*Q.card := by
  classical
  dsimp only
  let Z := N ×ˢ (Q ×ˢ Q)
  let D := ((Icc 1 J).erase h₁) ×ˢ ((Icc 1 J).erase h₂)
  let σ := sieveDensity P₂
  let σ₁ := sieveDensity P₁
  let μ := σ₁/σ
  let A := 16*(J:ℝ)^2
  let f (z : ℤ×ℕ×ℕ) :=
    mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      anchoredWeight P₁ P₂ a₁ a₂ z.2.1 z.1 J h₁ *
        anchoredWeight P₁ P₂ a₁ a₂ z.2.2 z.1 J h₂))
  let C (z : ℤ×ℕ×ℕ) := anchoredCross P₂ z.2.1 z.2.2 J h₁ h₂
  have hJ0 : (J:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hσ := (sieveDensity_pos_le_one P₂ fun p hp => (hBP p hp).1).1
  have hσ₁ := (sieveDensity_pos_le_one P₁ hP₁).1
  have hμ : 0 ≤ μ := div_nonneg hσ₁.le hσ.le
  have hC : (∑ z ∈ Z, C z) ≤ (J:ℝ)^2*(η*Z.card) := by
    let F (z : ℤ×ℕ×ℕ) (v : ℕ×ℕ) := collisionError P₂ A
      ((z.2.2:ℤ)*((v.2:ℤ)-h₂)-(z.2.1:ℤ)*((v.1:ℤ)-h₁))
    have hswap : (∑ z ∈ Z, C z) = ∑ v ∈ D, ∑ z ∈ Z, F z v := by
      have hrow (z : ℤ×ℕ×ℕ) : C z = ∑ v ∈ D, F z v := by
        rw [Finset.sum_product]
        rfl
      simp_rw [hrow]
      exact Finset.sum_comm
    rw [hswap]
    have hcolumn (v : ℕ×ℕ) (hv : v ∈ D) :
        (∑ z ∈ Z, F z v) ≤ η*Z.card := by
      have hi := mem_erase.mp (mem_product.mp hv).1
      have hr : 0 < ((h₁:ℤ)-v.1).natAbs := by omega
      have ht (q₂ : ℕ) : (∑ q₁ ∈ Q, F (0,q₁,q₂) v) ≤ η*Q.card := by
        have hh := havg ((h₁:ℤ)-v.1) ((q₂:ℤ)*((v.2:ℤ)-h₂)) hr (abs_index_diff_le hi.2 hh₁)
        have he (q : ℕ) :
            (q₂:ℤ)*((v.2:ℤ)-h₂)-(q:ℤ)*((v.1:ℤ)-h₁) =
              (q:ℤ)*((h₁:ℤ)-v.1)+(q₂:ℤ)*((v.2:ℤ)-h₂) := by ring
        simpa only [F,A,he] using hh
      simp only [Z,Finset.sum_product]
      calc
        _ = ∑ _n ∈ N, ∑ q₂ ∈ Q, ∑ q₁ ∈ Q, F (0,q₁,q₂) v := by
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ ≤ ∑ _n ∈ N, ∑ _q₂ ∈ Q, η*(Q.card:ℝ) := by
          exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun q _ => ht q
        _ = _ := by simp [card_product,Nat.cast_mul,Finset.sum_const,nsmul_eq_mul]; ring
    have hD : D.card ≤ J^2 := by
      dsimp only [D]
      rw [card_product,pow_two]
      have hi (h : ℕ) : ((Icc 1 J).erase h).card ≤ J :=
        (card_le_card (erase_subset _ _)).trans (by simp [Nat.card_Icc])
      exact Nat.mul_le_mul (hi _) (hi _)
    calc
      _ ≤ ∑ _v ∈ D, η*(Z.card:ℝ) := Finset.sum_le_sum hcolumn
      _ = (D.card:ℝ)*(η*Z.card) := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by positivity)
  let bad := 1/σ^(2*J)+1/σ
  have hdiag : (∑ z ∈ Z, if z.2.1=z.2.2 then bad*σ₁ else 0) =
      bad*σ₁*N.card*Q.card := by
    simp_rw [Z,Finset.sum_product]
    have hh (q : ℕ) (hq : q ∈ Q) : (∑ r ∈ Q, if q=r then bad*σ₁ else 0) = bad*σ₁ := by
      simp [hq]
    calc
      _ = ∑ _n ∈ N, ∑ _q ∈ Q, bad*σ₁ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun q hq => hh q hq
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  have hpoint (z : ℤ×ℕ×ℕ) (hz : z ∈ Z) :
      |f z-μ| ≤ (8*(J:ℝ)^2/(B:ℝ))*μ+(4/(J:ℝ)^2)*μ*C z+
        if z.2.1=z.2.2 then bad*σ₁ else 0 := by
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp (mem_product.mp hz).2
    have h := anchored_pair_error P₁ P₂ z.1 (hQ _ hq₁).1 (hQ _ hq₂).1 hh₁ hh₂ hJ hB
      (hQ _ hq₁).2 (hQ _ hq₂).2 hP₁ (fun p hp =>
        ⟨(hBP p hp).1,(hBP p hp).2,hP _ hq₁ p hp,hP _ hq₂ p hp⟩)
    change |f z-μ| ≤ ((8*(J:ℝ)^2/(B:ℝ)+4*C z/(J:ℝ)^2)/σ +
      if z.2.1=z.2.2 then bad else 0)*σ₁ at h
    refine h.trans_eq ?_
    split_ifs <;> dsimp [μ] <;> ring
  simp_rw [mean_sum]
  change |(∑ z ∈ Z, f z)-μ*Z.card| ≤
    (8*(J:ℝ)^2/(B:ℝ)+4*η)*μ*Z.card + bad*σ₁*N.card*Q.card
  have heq : (∑ z ∈ Z, f z)-μ*Z.card = ∑ z ∈ Z, (f z-μ) := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpoint).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hdiag,
    ← Finset.mul_sum (a := (4/(J:ℝ)^2)*μ),Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ _ + (4/(J:ℝ)^2)*μ*((J:ℝ)^2*(η*Z.card)) + bad*σ₁*N.card*Q.card := by gcongr
    _ = _ := by field_simp [hJ0]


theorem summed_cross_step_second_moment
    (P₁ P₂ : Finset ℕ) (N : Finset ℤ) (Q : Finset ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (J B : ℕ) {η : ℝ} (hη : 0 ≤ η) (hJ : 2 ≤ J) (hB : 16*J^2 ≤ B)
    (hQ : ∀ q ∈ Q, q.Prime ∧ J < q) (hP₁ : ∀ p ∈ P₁, p.Prime)
    (hBP : ∀ p ∈ P₂, p.Prime ∧ B < p) (hP : ∀ q ∈ Q, ∀ p ∈ P₂, p < q)
    (havg : ∀ r s : ℤ, 0 < r.natAbs → r.natAbs ≤ J →
      (∑ q ∈ Q, collisionError P₂ (16*(J:ℝ)^2) ((q:ℤ)*r+s)) ≤ η*Q.card) :
    let Z := N ×ˢ (Q ×ˢ Q)
    let I := (Icc 1 J) ×ˢ (Icc 1 J)
    let μ := sieveDensity P₁/sieveDensity P₂
    |mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      ∑ h ∈ I, ∑ z ∈ Z, anchoredWeight P₁ P₂ a₁ a₂ z.2.1 z.1 J h.1 *
        anchoredWeight P₁ P₂ a₁ a₂ z.2.2 z.1 J h.2)) - (J:ℝ)^2*(μ*(Z.card:ℝ))| ≤
      (J:ℝ)^2*((8*(J:ℝ)^2/(B:ℝ)+4*η)*μ*Z.card +
        (1/sieveDensity P₂^(2*J)+1/sieveDensity P₂)*sieveDensity P₁*N.card*Q.card) := by
  dsimp only
  let I := (Icc 1 J) ×ˢ (Icc 1 J)
  let Z := N ×ˢ (Q ×ˢ Q)
  let μ := sieveDensity P₁/sieveDensity P₂
  let f (h : ℕ×ℕ) :=
    mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      ∑ z ∈ Z, anchoredWeight P₁ P₂ a₁ a₂ z.2.1 z.1 J h.1 *
        anchoredWeight P₁ P₂ a₁ a₂ z.2.2 z.1 J h.2))
  let e := (8*(J:ℝ)^2/(B:ℝ)+4*η)*μ*Z.card +
    (1/sieveDensity P₂^(2*J)+1/sieveDensity P₂)*sieveDensity P₁*N.card*Q.card
  simp_rw [mean_sum]
  change |(∑ h ∈ I, ∑ z ∈ Z, mean (fun a₁ : ResidueChoices P₁ => mean
    (fun a₂ : ResidueChoices P₂ => anchoredWeight P₁ P₂ a₁ a₂ z.2.1 z.1 J h.1 *
        anchoredWeight P₁ P₂ a₁ a₂ z.2.2 z.1 J h.2))) - (J:ℝ)^2*(μ*Z.card)| ≤ (J:ℝ)^2*e
  have hf (h : ℕ×ℕ) : (∑ z ∈ Z, mean (fun a₁ : ResidueChoices P₁ => mean
    (fun a₂ : ResidueChoices P₂ => anchoredWeight P₁ P₂ a₁ a₂ z.2.1 z.1 J h.1 *
        anchoredWeight P₁ P₂ a₁ a₂ z.2.2 z.1 J h.2))) = f h := by
    unfold f
    simp_rw [mean_sum]
  simp_rw [hf]
  have hcard : (I.card:ℝ) = (J:ℝ)^2 := by simp [I,card_product,Nat.card_Icc,Nat.cast_mul,pow_two]
  have ht : (∑ h ∈ I, f h)-(J:ℝ)^2*(μ*Z.card) = ∑ h ∈ I, (f h-μ*Z.card) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hcard]
  rw [ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _h ∈ I, e := by
      apply Finset.sum_le_sum
      intro h hh
      obtain ⟨hh₁,hh₂⟩ := mem_product.mp hh
      exact cross_step_second_moment P₁ P₂ N Q J B h.1 h.2 hη hJ hB hh₁ hh₂ hQ hP₁ hBP hP havg
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hcard]

end Goldbach.IsolatedLoggap
