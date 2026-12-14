import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.SecondMomentCore

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators Classical



theorem overlap_step_difference {q J : ℕ} {n₁ n₂ : ℤ}
    (h : ¬ Disjoint (progression q n₁ J) (progression q n₂ J)) :
    ∃ d ∈ Ioo (-(J:ℤ)) (J:ℤ), n₂-n₁ = (q:ℤ)*d := by
  obtain ⟨z,hz₁,hz₂⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨i,hi,hi'⟩ := mem_image.mp hz₁
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hz₂
  obtain ⟨hi1,hiJ⟩ := mem_Icc.mp hi
  obtain ⟨hj1,hjJ⟩ := mem_Icc.mp hj
  refine ⟨(i:ℤ)-j,mem_Ioo.mpr ⟨by omega,by omega⟩,?_⟩
  linear_combination hj'-hi'

theorem overlap_step_iff {q J : ℕ} {n₁ n₂ : ℤ} :
    (¬ Disjoint (progression q n₁ J) (progression q n₂ J)) ↔
      ∃ d ∈ Ioo (-(J:ℤ)) (J:ℤ), n₂-n₁ = (q:ℤ)*d := by
  refine ⟨overlap_step_difference,?_⟩
  rintro ⟨d,hd,he⟩
  obtain ⟨hd₁,hd₂⟩ := mem_Ioo.mp hd
  let i := d.toNat+1
  let j := (-d).toNat+1
  have hi : i ∈ Icc 1 J := by apply mem_Icc.mpr; dsimp [i]; omega
  have hj : j ∈ Icc 1 J := by apply mem_Icc.mpr; dsimp [j]; omega
  have hdiff : (i:ℤ)-j = d := by dsimp [i,j]; omega
  apply Finset.not_disjoint_iff.mpr
  refine ⟨n₁+(q:ℤ)*i,mem_image.mpr ⟨i,hi,rfl⟩,mem_image.mpr ⟨j,hj,?_⟩⟩
  rw [← hdiff] at he
  linear_combination he



theorem overlapping_starts_card_le (N : Finset ℕ) (l : ℤ) (q J t : ℕ) :
    (N.filter (fun u : ℕ => ¬ Disjoint (progression q (l+t) J)
      (progression q (l+u) J))).card ≤ 2*J := by
  let D := Ioo (-(J:ℤ)) (J:ℤ)
  let f (d : ℤ) := ((t:ℤ)+(q:ℤ)*d).toNat
  have hsub : N.filter (fun u : ℕ => ¬ Disjoint (progression q (l+t) J)
      (progression q (l+u) J)) ⊆ D.image f := by
    intro u hu
    obtain ⟨d,hd,he⟩ := overlap_step_difference (mem_filter.mp hu).2
    have hu' : (t:ℤ)+(q:ℤ)*d = u := by linarith only [he]
    exact mem_image.mpr ⟨d,hd,by simp [f,hu']⟩
  refine (card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  dsimp [D]
  rw [Int.card_Ioo]
  omega

private theorem same_step_pair_error (P₁ P₂ : Finset ℕ)
    [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    {q J B : ℕ} (n₁ n₂ : ℤ) (hq : q.Prime) (hJ : 2 ≤ J) (hB : 16*J^2 ≤ B)
    (hP₂ : ∀ p ∈ P₂, p.Prime ∧ B < p ∧ p < q) :
    |mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      weight P₂ a₂ (retained P₁ a₁ q n₁ J) * weight P₂ a₂ (retained P₁ a₁ q n₂ J))) - 1| ≤
      8*(J:ℝ)^2/(B:ℝ) + 4/(J:ℝ)^2 *
        (∑ i ∈ Icc 1 J, ∑ j ∈ Icc 1 J,
          collisionError P₂ (16*(J:ℝ)^2) (n₂-n₁+(q:ℤ)*((j:ℤ)-i))) +
      if Disjoint (progression q n₁ J) (progression q n₂ J) then 0
        else 1+1/sieveDensity P₂^(2*J) := by
  classical
  let V := progression q n₁ J
  let W := progression q n₂ J
  let A := 16*(J:ℝ)^2
  let C := ∑ i ∈ Icc 1 J, ∑ j ∈ Icc 1 J,
    collisionError P₂ A (n₂-n₁+(q:ℤ)*((j:ℤ)-i))
  let σ := sieveDensity P₂
  have hσ := sieveDensity_pos_le_one P₂ fun p hp => (hP₂ p hp).1
  have hσ0 : 0 < σ := hσ.1
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => collisionError_nonneg P₂ (by positivity) _
  let g (a₁ : ResidueChoices P₁) :=
    mean (fun a₂ : ResidueChoices P₂ =>
      weight P₂ a₂ (retained P₁ a₁ q n₁ J) * weight P₂ a₂ (retained P₁ a₁ q n₂ J))
  have hpoint (a₁ : ResidueChoices P₁) :
      |g a₁-1| ≤ 8*(J:ℝ)^2/(B:ℝ)+4*C/(J:ℝ)^2 +
        if Disjoint V W then 0 else 1+1/σ^(2*J) := by
    let T := retained P₁ a₁ q n₁ J
    let S := retained P₁ a₁ q n₂ J
    have hT : T ⊆ V := Finset.filter_subset _ _
    have hS : S ⊆ W := Finset.filter_subset _ _
    by_cases hd : Disjoint V W
    · have hTS : Disjoint T S := hd.mono hT hS
      have hcalc (a₂ : ResidueChoices P₂) :
          weight P₂ a₂ T * weight P₂ a₂ S = weight P₂ a₂ (T∪S) := by
        rw [weight_mul_eq_union_div P₂ _ _ _ hσ.1, Finset.disjoint_iff_inter_eq_empty.mp hTS,
          Finset.card_empty, pow_zero, div_one]
      change |mean (fun a₂ : ResidueChoices P₂ => weight P₂ a₂ T * weight P₂ a₂ S)-1| ≤ _
      simp_rw [hcalc]
      rw [ite_eq_left hd, add_zero]
      have hc :
          (∑ u ∈ V\W, ∑ v ∈ W\V, collisionError P₂ A (v-u)) ≤ C := by
        calc
          _ ≤ ∑ u ∈ V, ∑ v ∈ W, collisionError P₂ A (v-u) := by
            apply (Finset.sum_le_sum fun u hu =>
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ =>
                collisionError_nonneg P₂ (by positivity) _)).trans
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => collisionError_nonneg P₂ (by positivity) _)
          _ = _ := by
            dsimp only [V,W,C,progression]
            rw [progression_sum_image hq.pos]
            apply Finset.sum_congr rfl
            intro i _
            rw [progression_sum_image hq.pos]
            apply Finset.sum_congr rfl
            intro j _
            congr 1
            ring
      simpa only [div_mul_eq_mul_div] using mean_union_progressions_error P₂ n₁ n₂ hq hq hJ hB
        (fun p hp => ⟨(hP₂ p hp).1,(hP₂ p hp).2.1,(hP₂ p hp).2.2,(hP₂ p hp).2.2⟩)
        (Finset.union_subset_union hT hS) hc
    · have hw (a : ResidueChoices P₂) (U : Finset ℤ) (hU : U.card ≤ J) :=
        weight_bounds P₂ a U hU hσ.1 hσ.2
      have hprod (a : ResidueChoices P₂) :
          0 ≤ weight P₂ a T * weight P₂ a S ∧
          weight P₂ a T * weight P₂ a S ≤ 1/σ^(2*J) := by
        have ht := hw a T ((card_le_card hT).trans (progression_card_le _ _ _))
        have hs := hw a S ((card_le_card hS).trans (progression_card_le _ _ _))
        refine ⟨mul_nonneg ht.1 hs.1, ?_⟩
        exact (mul_le_mul ht.2 hs.2 hs.1 (by positivity : 0 ≤ 1/σ^J)).trans
          (by rw [div_mul_div_comm, one_mul, ← pow_add, two_mul])
      have hg0 : 0 ≤ g a₁ := by
        unfold g mean
        exact div_nonneg (Finset.sum_nonneg fun a _ => (hprod a).1) (Nat.cast_nonneg _)
      have hg1 : g a₁ ≤ 1/σ^(2*J) := by
        have hh := mean_mono (f := fun a : ResidueChoices P₂ => weight P₂ a T * weight P₂ a S)
          (g := fun _ => 1/σ^(2*J)) (fun a => (hprod a).2)
        simpa only [g,mean_const] using hh
      rw [ite_eq_right hd]
      have hb : |g a₁-1| ≤ 1+1/σ^(2*J) := by
        apply abs_le.mpr
        constructor <;> linarith [show 0 ≤ 1/σ^(2*J) by positivity]
      exact hb.trans (le_add_of_nonneg_left (by positivity))
  change |mean g-1| ≤ _
  have he : mean g-1 = mean (fun a₁ => g a₁-1) := by rw [mean_sub,mean_const]
  rw [he]
  simpa only [div_mul_eq_mul_div, C, A, σ, V, W, mean_const] using
    (abs_mean_le (fun a₁ => g a₁-1)).trans (mean_mono hpoint)



theorem same_step_second_moment
    (P₁ P₂ N Q : Finset ℕ) [∀ p : P₁, NeZero (p : ℕ)] [∀ p : P₂, NeZero (p : ℕ)]
    (l : ℤ) (J B Y : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hJ : 2 ≤ J) (hB : 32*J^2 ≤ B) (hN : ∀ u ∈ N, u ≤ Y)
    (hQ : ∀ q ∈ Q, q.Prime)
    (hP : ∀ q ∈ Q, ∀ p ∈ P₂, p.Prime ∧ B < p ∧ p < q)
    (hBP : ∀ p ∈ P₂, p.Prime ∧ B < p)
    (havg : ∀ r s : ℤ, 0 < r.natAbs → r.natAbs ≤ J →
      (∑ q ∈ Q, collisionError P₂ (16*(J:ℝ)^2) ((q:ℤ)*r+s)) ≤ η*Q.card) :
    let Z := N ×ˢ (N ×ˢ Q)
    let A := 16*(J:ℝ)^2
    let eN := 2*(Y:ℝ)*A/(B:ℝ) + (Real.exp (A*∑ p ∈ P₂, 1/(p:ℝ))-1)
    |mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      ∑ z ∈ Z, weight P₂ a₂ (retained P₁ a₁ z.2.2 (l+z.1) J) *
        weight P₂ a₂ (retained P₁ a₁ z.2.2 (l+z.2.1) J))) - (Z.card:ℝ)| ≤
      (8*(J:ℝ)^2/(B:ℝ)+4*η)*Z.card + 4*eN*N.card*Q.card +
        (1+1/sieveDensity P₂^(2*J))*((2*J:ℕ):ℝ)*N.card*Q.card := by
  classical
  dsimp only
  let Z := N ×ˢ (N ×ˢ Q)
  let I := Icc 1 J
  let D := I ×ˢ I
  let A := 16*(J:ℝ)^2
  let σ := sieveDensity P₂
  let eN := 2*(Y:ℝ)*A/(B:ℝ) + (Real.exp (A*∑ p ∈ P₂, 1/(p:ℝ))-1)
  let C (z : ℕ×ℕ×ℕ) (v : ℕ×ℕ) := collisionError P₂ A
    ((z.2.1:ℤ)-z.1+(z.2.2:ℤ)*((v.2:ℤ)-v.1))
  let Bad (z : ℕ×ℕ×ℕ) := ¬ Disjoint (progression z.2.2 (l+z.1) J)
    (progression z.2.2 (l+z.2.1) J)
  let f (z : ℕ×ℕ×ℕ) :=
    mean (fun a₁ : ResidueChoices P₁ => mean (fun a₂ : ResidueChoices P₂ =>
      weight P₂ a₂ (retained P₁ a₁ z.2.2 (l+z.1) J) *
        weight P₂ a₂ (retained P₁ a₁ z.2.2 (l+z.2.1) J)))
  have hJr : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (J:ℝ) ≠ 0 := by linarith
  have hB0 : 0 < B := by nlinarith [show 0 ≤ J by omega]
  have hBA : A ≤ (B:ℝ)/2 := by
    dsimp only [A]
    linarith [(show (32:ℝ)*(J:ℝ)^2 ≤ B by exact_mod_cast hB)]
  have hσ := sieveDensity_pos_le_one P₂ fun p hp => (hBP p hp).1
  have hσ0 : 0 < σ := hσ.1
  have heN : 0 ≤ eN := by
    dsimp only [eN]
    have h := Real.one_le_exp (show 0 ≤ A*∑ p ∈ P₂, 1/(p:ℝ) by positivity)
    exact add_nonneg (by positivity) (sub_nonneg.mpr h)
  have hC : (∑ z ∈ Z, ∑ v ∈ D, C z v) ≤ (J:ℝ)^2*(η*Z.card+eN*N.card*Q.card) := by
    rw [Finset.sum_comm]
    have hcolumn (v : ℕ×ℕ) (hv : v ∈ D) :
        ∑ z ∈ Z, C z v ≤ η*Z.card+eN*N.card*Q.card := by
      obtain ⟨hi,hj⟩ := mem_product.mp hv
      by_cases h : v.1 = v.2
      · have hr0 (t u q : ℕ) : C (t,u,q) v = collisionError P₂ A ((u:ℤ)-t) := by
          simp [C,h]
        have ht (t : ℕ) :
            (∑ u ∈ N, collisionError P₂ A ((u:ℤ)-t)) ≤ eN := by
          simpa only [sub_eq_add_neg,eN] using sum_collisionError_translate N P₂ Y B (-(t:ℤ))
            A hN hB0 hBP (by positivity) hBA
        simp_rw [Z,Finset.sum_product,hr0,Finset.sum_const,nsmul_eq_mul]
        calc
          _ ≤ ∑ _t ∈ N, (Q.card:ℝ)*eN := by
            apply Finset.sum_le_sum
            intro t _
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (ht t) (Nat.cast_nonneg Q.card)
          _ = eN*N.card*Q.card := by simp [Finset.sum_const,nsmul_eq_mul]; ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hη (Nat.cast_nonneg _))
      · have hr : 0 < ((v.2:ℤ)-v.1).natAbs := by omega
        have ht (t u : ℕ) : (∑ q ∈ Q, C (t,u,q) v) ≤ η*Q.card := by
          have hh := havg ((v.2:ℤ)-v.1) ((u:ℤ)-t) hr (abs_index_diff_le hi hj)
          simpa only [C,A,add_comm] using hh
        calc
          _ ≤ ∑ _t ∈ N, ∑ _u ∈ N, η*(Q.card:ℝ) := by
            simp only [Z,Finset.sum_product]
            exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => ht t u
          _ = η*Z.card := by simp [Z,card_product,Finset.sum_const,nsmul_eq_mul,Nat.cast_mul]; ring
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ ∑ _v ∈ D, (η*Z.card+eN*N.card*Q.card) := Finset.sum_le_sum hcolumn
      _ = _ := by simp [D,I,Nat.card_Icc,card_product,Finset.sum_const,nsmul_eq_mul,Nat.cast_mul]; ring
  have hbad : ((Z.filter Bad).card:ℝ) ≤ ((2*J:ℕ):ℝ)*N.card*Q.card := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter,Nat.cast_sum]
    simp_rw [Z,Finset.sum_product]
    calc
      _ = ∑ t ∈ N, ∑ q ∈ Q, ∑ u ∈ N, ((if Bad (t,u,q) then 1 else 0 : ℕ):ℝ) := by
        exact Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
      _ ≤ ∑ _t ∈ N, ∑ _q ∈ Q, ((2*J:ℕ):ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        apply Finset.sum_le_sum
        intro q _
        have hb := overlapping_starts_card_le N l q J t
        rw [Finset.card_eq_sum_ones,Finset.sum_filter] at hb
        exact_mod_cast hb
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  have hpoint (z : ℕ×ℕ×ℕ) (hz : z ∈ Z) :
      |f z-1| ≤ 8*(J:ℝ)^2/(B:ℝ)+4/(J:ℝ)^2*(∑ v ∈ D, C z v) +
        (if Bad z then 1+1/σ^(2*J) else 0) := by
    have hq := (mem_product.mp (mem_product.mp hz).2).2
    have hb : 16*J^2 ≤ B := by nlinarith [show 0 ≤ J^2 by positivity]
    simpa only [f,D,I,C,A,Bad,σ,Finset.sum_product,add_sub_add_left_eq_sub,ite_not] using
      (same_step_pair_error P₁ P₂ (l+z.1) (l+z.2.1) (hQ _ hq) hJ hb (hP _ hq))
  simp_rw [mean_sum]
  change |(∑ z ∈ Z, f z)-(Z.card:ℝ)| ≤
    (8*(J:ℝ)^2/(B:ℝ)+4*η)*Z.card + 4*eN*N.card*Q.card +
      (1+1/σ^(2*J))*((2*J:ℕ):ℝ)*N.card*Q.card
  have heq : (∑ z ∈ Z, f z)-(Z.card:ℝ) = ∑ z ∈ Z, (f z-1) := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpoint).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  calc
    _ ≤ _ + (4/(J:ℝ)^2)*((J:ℝ)^2*(η*Z.card+eN*N.card*Q.card)) +
        (((2*J:ℕ):ℝ)*N.card*Q.card)*(1+1/σ^(2*J)) := by
      gcongr
    _ = _ := by field_simp [hJ0]; ring

end Goldbach.IsolatedLoggap
