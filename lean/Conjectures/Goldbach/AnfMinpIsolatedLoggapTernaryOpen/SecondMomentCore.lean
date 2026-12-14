import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.FirstWeightMoments

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators Classical

theorem sieveDensity_pos_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 < sieveDensity P ∧ sieveDensity P ≤ 1 := by
  have h (p : ℕ) (hp : p ∈ P) : 0 < 1-1/(p:ℝ) ∧ 1-1/(p:ℝ) ≤ 1 := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    refine ⟨sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by linarith)), ?_⟩
    exact sub_le_self _ (by positivity)
  exact ⟨Finset.prod_pos fun p hp => (h p hp).1,
    Finset.prod_le_one₀ (fun p hp => (h p hp).1.le) (fun p hp => (h p hp).2)⟩

theorem collisionError_nonneg (P : Finset ℕ) {A : ℝ} (hA : 0 ≤ A) (d : ℤ) :
    0 ≤ collisionError P A d := by
  unfold collisionError
  apply sub_nonneg.mpr
  apply Finset.one_le_prod₀
  intro p _
  exact le_add_of_nonneg_right (by split_ifs <;> positivity)

theorem collisionError_mono (P : Finset ℕ) {A A' : ℝ} (hA : 0 ≤ A) (hAA : A ≤ A') (d : ℤ) :
    collisionError P A d ≤ collisionError P A' d := by
  unfold collisionError
  apply sub_le_sub_right
  apply Finset.prod_le_prod₀
  · intro p _
    split_ifs <;> positivity
  · intro p _
    split_ifs <;> gcongr

theorem collisionError_neg (P : Finset ℕ) (A : ℝ) (d : ℤ) :
    collisionError P A (-d) = collisionError P A d := by
  simp only [collisionError, dvd_neg]

theorem collisionError_zero_of_no_dvd (P : Finset ℕ) (A : ℝ) (d : ℤ)
    (hd : ∀ p ∈ P, ¬ (p : ℤ) ∣ d) : collisionError P A d = 0 := by
  unfold collisionError
  have hh : (∏ p ∈ P, (1 + if (p:ℤ) ∣ d then A/(p:ℝ) else 0)) = 1 := by
    rw [← Finset.prod_const_one (s := P)]
    exact Finset.prod_congr rfl (fun p hp => by simp [hd p hp])
  rw [hh, sub_self]



theorem mean_weight_collision (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    {T V : Finset ℤ} {B : ℕ} (hB : 0 < B) (hT : T ⊆ V)
    (hV : V.offDiag.Nonempty) (hk : 2*T.card ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ B < p) (hlarge : ∀ p ∈ P, 4*V.offDiag.card ≤ p)
    {A : ℝ} (hA : 4*(V.offDiag.card : ℝ) ≤ A) :
    |mean (fun a : ResidueChoices P => weight P a T)-1| ≤
      2*(T.card : ℝ)^2/(B : ℝ) +
        (∑ v ∈ V.offDiag, collisionError P A (v.2-v.1))/(V.offDiag.card : ℝ) := by
  let σ := sieveDensity P
  let b := ∏ p ∈ P, (1-(T.card : ℝ)/(p : ℝ))
  let S := (∑ v ∈ V.offDiag, collisionError P A (v.2-v.1))/(V.offDiag.card : ℝ)
  have hσ : 0 < σ := (sieveDensity_pos_le_one P fun p hp => (hP p hp).1).1
  have hden : 0 < σ^T.card := pow_pos hσ _
  have b0 : 0 ≤ b := by
    apply Finset.prod_nonneg
    intro p hp
    have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (hP p hp).1.pos
    have hkp : (T.card:ℝ) ≤ p := by exact_mod_cast (show T.card ≤ p by have := (hP p hp).2; omega)
    exact sub_nonneg.mpr ((div_le_iff₀ hp0).2 (by linarith))
  have hS : 0 ≤ S := div_nonneg (Finset.sum_nonneg fun _ _ =>
    collisionError_nonneg P ((by positivity : 0 ≤ 4*(V.offDiag.card:ℝ)).trans hA) _) (Nat.cast_nonneg _)
  obtain ⟨hlo,hhi⟩ := sieve_product_collision_bounds P hT hV hlarge
  obtain ⟨hnormL,hnormU⟩ := collision_free_normalization P T.card B hB hk
    (fun p hp => (hP p hp).2)
  rw [mean_weight_eq_product]
  have hlo' : b/σ^T.card ≤
      (∏ p ∈ P, (1 - ((T.image (fun n : ℤ => (n : ZMod p))).card : ℝ)/(p:ℝ)))/σ^T.card :=
    div_le_div_of_nonneg_right hlo hden.le
  have hhi' : (∏ p ∈ P, (1 - ((T.image (fun n : ℤ => (n : ZMod p))).card : ℝ)/(p:ℝ)))/σ^T.card ≤
      b*(1+S)/σ^T.card := by
    apply div_le_div_of_nonneg_right _ hden.le
    refine hhi.trans ?_
    apply mul_le_mul_of_nonneg_left _ b0
    gcongr
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun v _ => collisionError_mono P (by positivity) hA _)) (Nat.cast_nonneg _)
  have hunit : b*(1+S)/σ^T.card ≤ 1+S := by
    rw [mul_comm b, mul_div_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hnormU (by positivity : 0 ≤ 1+S)
  have hu := hhi'.trans hunit
  have hl := hnormL.trans hlo'
  apply abs_le.mpr
  constructor <;> linarith [hS,(show 0 ≤ 2*(T.card:ℝ)^2/(B:ℝ) by positivity)]

theorem progression_card {q : ℕ} (hq : 0 < q) (n : ℤ) (J : ℕ) :
    (progression q n J).card = J := by
  unfold progression
  rw [Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro i _ j _ hij
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    exact_mod_cast mul_left_cancel₀ hq0 (add_left_cancel hij)

theorem progression_sum_image {q : ℕ} (hq : 0 < q) (n : ℤ) (I : Finset ℕ)
    (f : ℤ → ℝ) :
    (∑ u ∈ I.image (fun i : ℕ => n+(q:ℤ)*i), f u) =
      ∑ i ∈ I, f (n+(q:ℤ)*i) := by
  apply Finset.sum_image
  intro i hi j hj h
  have hq0 : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  exact_mod_cast mul_left_cancel₀ hq0 (add_left_cancel h)

theorem anchor_mem_progression (q : ℕ) (n : ℤ) {h J : ℕ} (hh : h ∈ Icc 1 J) :
    n ∈ progression q (n-(q:ℤ)*h) J :=
  mem_image.mpr ⟨h, hh, by ring⟩

theorem abs_index_diff_le {i j J : ℕ} (hi : i ∈ Icc 1 J) (hj : j ∈ Icc 1 J) :
    ((j:ℤ)-i).natAbs ≤ J := by
  have hi' := (mem_Icc.mp hi).2
  have hj' := (mem_Icc.mp hj).2
  omega

theorem intra_progression_collision_zero {P : Finset ℕ} {q J : ℕ} {n u v : ℤ}
    (hq : q.Prime) (hP : ∀ p ∈ P, p.Prime ∧ J < p ∧ p < q)
    (hu : u ∈ progression q n J) (hv : v ∈ progression q n J) (hne : u ≠ v) (A : ℝ) :
    collisionError P A (v-u) = 0 := by
  apply collisionError_zero_of_no_dvd
  intro p hp hdiv
  obtain ⟨hprime,hJp,hpq⟩ := hP p hp
  exact hne (progression_cast_injOn hprime hq hpq hJp hu hv
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdiv))



theorem union_collision_sum_le (P : Finset ℕ) {A : ℝ} (hA : 0 ≤ A) (V W : Finset ℤ)
    (hV : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → collisionError P A (v-u) = 0)
    (hW : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → collisionError P A (v-u) = 0) :
    (∑ z ∈ (V∪W).offDiag, collisionError P A (z.2-z.1)) ≤
      2 * ∑ u ∈ V\W, ∑ v ∈ W\V, collisionError P A (v-u) := by
  classical
  let F (z : ℤ×ℤ) := collisionError P A (z.2-z.1)
  let X := (V\W) ×ˢ (W\V)
  let Y := (W\V) ×ˢ (V\W)
  have hdis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z hx hy
    exact (mem_sdiff.mp (mem_product.mp hx).1).2 (mem_sdiff.mp (mem_product.mp hy).1).1
  have hzero (z : ℤ×ℤ) (hz : z ∈ (V∪W).offDiag) (hxy : z ∉ X∪Y) : F z = 0 := by
    obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp hz
    by_cases h1 : z.1 ∈ V ∧ z.2 ∈ V
    · exact hV _ h1.1 _ h1.2 hne
    by_cases h2 : z.1 ∈ W ∧ z.2 ∈ W
    · exact hW _ h2.1 _ h2.2 hne
    exfalso
    apply hxy
    simp only [X,Y,mem_union,mem_product,mem_sdiff] at hu hv ⊢
    tauto
  have hflip :
      (∑ u ∈ W\V, ∑ v ∈ V\W, collisionError P A (v-u)) =
        ∑ u ∈ V\W, ∑ v ∈ W\V, collisionError P A (v-u) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [← collisionError_neg P A (v-u), neg_sub]
  calc
    _ = ∑ z ∈ (V∪W).offDiag ∩ (X∪Y), F z :=
      (Finset.sum_subset (Finset.inter_subset_left) (fun z hz hn =>
        hzero z hz (fun h => hn (mem_inter.mpr ⟨hz,h⟩)))).symm
    _ ≤ ∑ z ∈ X∪Y, F z :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun z _ _ => collisionError_nonneg P hA _)
    _ = _ := by rw [Finset.sum_union hdis, Finset.sum_product, Finset.sum_product, hflip, two_mul]



theorem weight_mul_eq_union_div (P : Finset ℕ) (a : ResidueChoices P) (T S : Finset ℤ)
    (_hσ : 0 < sieveDensity P) :
    weight P a T * weight P a S = weight P a (T∪S) / sieveDensity P ^ (T∩S).card := by
  have hc := Finset.card_union_add_card_inter T S
  have hpow : sieveDensity P^T.card * sieveDensity P^S.card =
      sieveDensity P^(T∪S).card * sieveDensity P^(T∩S).card := by rw [← pow_add, ← pow_add, hc]
  have hiff : (∀ x ∈ T∪S, survives P a x) ↔
      (∀ x ∈ T, survives P a x) ∧ (∀ x ∈ S, survives P a x) := by
    simp only [Finset.mem_union, or_imp, forall_and]
  unfold weight
  by_cases hT : ∀ x ∈ T, survives P a x <;> by_cases hS : ∀ x ∈ S, survives P a x
  · rw [ite_eq_left hT, ite_eq_left hS, ite_eq_left (hiff.mpr ⟨hT,hS⟩), div_mul_div_comm, div_div, hpow, one_mul]
  · rw [ite_eq_right hS, ite_eq_right (hiff.not.mpr (by tauto))]
    simp
  · rw [ite_eq_right hT, ite_eq_right (hiff.not.mpr (by tauto))]
    simp
  · rw [ite_eq_right hT, ite_eq_right (hiff.not.mpr (by tauto))]
    simp

theorem weight_bounds (P : Finset ℕ) (a : ResidueChoices P) (T : Finset ℤ) {J : ℕ}
    (hT : T.card ≤ J) (hσ : 0 < sieveDensity P) (hσ1 : sieveDensity P ≤ 1) :
    0 ≤ weight P a T ∧ weight P a T ≤ 1/sieveDensity P^J := by
  unfold weight
  constructor
  · positivity
  · calc
      _ ≤ 1/sieveDensity P^T.card := by gcongr; split_ifs <;> norm_num
      _ ≤ _ := by
        exact div_le_div_of_nonneg_left zero_le_one (pow_pos hσ _)
          (pow_le_pow_of_le_one hσ.le hσ1 hT)



theorem mean_union_progressions_error (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    {T : Finset ℤ} {q₁ q₂ J B : ℕ} (n₁ n₂ : ℤ)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hJ : 2 ≤ J) (hB : 16*J^2 ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ B < p ∧ p < q₁ ∧ p < q₂)
    (hT : T ⊆ progression q₁ n₁ J ∪ progression q₂ n₂ J) {C : ℝ}
    (hC : (∑ u ∈ progression q₁ n₁ J \ progression q₂ n₂ J,
      ∑ v ∈ progression q₂ n₂ J \ progression q₁ n₁ J,
        collisionError P (16*(J:ℝ)^2) (v-u)) ≤ C) :
    |mean (fun a : ResidueChoices P => weight P a T)-1| ≤
      8*(J:ℝ)^2/(B:ℝ)+4*C/(J:ℝ)^2 := by
  let V := progression q₁ n₁ J
  let W := progression q₂ n₂ J
  let S := V∪W
  have hV : V.card = J := progression_card hq₁.pos _ _
  have hW : W.card = J := progression_card hq₂.pos _ _
  have hJle : J ≤ S.card := hV ▸ card_le_card Finset.subset_union_left
  have hSle : S.card ≤ 2*J := (card_union_le V W).trans (by rw [hV,hW]; omega)
  have hTle := (card_le_card hT).trans hSle
  have hJr : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have hl : (J:ℝ) ≤ S.card := by exact_mod_cast hJle
  have hu : (S.card:ℝ) ≤ 2*(J:ℝ) := by exact_mod_cast hSle
  have hc : (S.offDiag.card:ℝ)+S.card = (S.card:ℝ)^2 := by
    have h := Nat.le_mul_self S.card
    rw [offDiag_card, Nat.cast_sub h, Nat.cast_mul]
    ring
  have hmlo : (J:ℝ)^2 ≤ 2*(S.offDiag.card:ℝ) := by
    have hmul : (J:ℝ)^2-J ≤ (S.card:ℝ)^2-S.card := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ (S.card:ℝ)+J-1 by linarith)]
    nlinarith only [hc,hmul,mul_nonneg (show 0 ≤ (J:ℝ)-2 by linarith)
      (Nat.cast_nonneg J : 0 ≤ (J:ℝ))]
  have hmhi : 4*(S.offDiag.card:ℝ) ≤ 16*(J:ℝ)^2 := by
    nlinarith only [hc,mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2*(J:ℝ)+S.card by positivity),
      (Nat.cast_nonneg S.card : 0 ≤ (S.card:ℝ))]
  have hB₁ : 4*J ≤ B := by
    have h : 4*(J:ℝ) ≤ (B:ℝ) := by
      nlinarith only [(show (16:ℝ)*(J:ℝ)^2 ≤ B by exact_mod_cast hB),
        mul_nonneg (show 0 ≤ (J:ℝ)-1 by linarith) (Nat.cast_nonneg J : 0 ≤ (J:ℝ))]
    exact_mod_cast h
  have hBp : 0 < B := by omega
  have hlarge (p : ℕ) (hp : p ∈ P) : 4*S.offDiag.card ≤ p := by
    have hp' : 16*(J:ℝ)^2 ≤ (p:ℝ) := by exact_mod_cast hB.trans (hP p hp).2.1.le
    have h : 4*(S.offDiag.card:ℝ) ≤ (p:ℝ) := hmhi.trans hp'
    exact_mod_cast h
  have hmpos : 0 < (S.offDiag.card:ℝ) := by
    nlinarith only [hmlo,hJr,sq_nonneg ((J:ℝ)-2)]
  have hnonempty : S.offDiag.Nonempty := card_pos.mp (Nat.cast_pos.mp hmpos)
  have hbound := mean_weight_collision P hBp hT hnonempty (by omega)
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hlarge hmhi
  have hsum : (∑ z ∈ S.offDiag, collisionError P (16*(J:ℝ)^2) (z.2-z.1)) ≤ 2*C := by
    apply (union_collision_sum_le P (by positivity) V W _ _).trans
      (mul_le_mul_of_nonneg_left hC (by norm_num))
    · intro a ha b hb hab
      exact intra_progression_collision_zero hq₁ (fun p hp =>
        ⟨(hP p hp).1,by have := (hP p hp).2.1; omega,(hP p hp).2.2.1⟩) ha hb hab _
    · intro a ha b hb hab
      exact intra_progression_collision_zero hq₂ (fun p hp =>
        ⟨(hP p hp).1,by have := (hP p hp).2.1; omega,(hP p hp).2.2.2⟩) ha hb hab _
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => collisionError_nonneg P (by positivity) _).trans hC
  refine hbound.trans (add_le_add ?_ ?_)
  · calc
      _ ≤ 2*(2*(J:ℝ))^2/(B:ℝ) := by gcongr; exact_mod_cast hTle
      _ = _ := by ring
  · calc
      _ ≤ (2*C)/(S.offDiag.card:ℝ) := div_le_div_of_nonneg_right hsum hmpos.le
      _ ≤ (2*C)/((J:ℝ)^2/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by ring

theorem mean_gated_error (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, p.Prime) (n : ℤ) (f : ResidueChoices P → ℝ) (c e : ℝ)
    (hf : ∀ a, survives P a n → |f a-c| ≤ e) :
    |mean (fun a => if survives P a n then f a else 0)-c*sieveDensity P| ≤ e*sieveDensity P := by
  let g (a : ResidueChoices P) : ℝ := if survives P a n then f a else 0
  let b (a : ResidueChoices P) : ℝ := if survives P a n then 1 else 0
  have hb : mean b = sieveDensity P := mean_survival P hP n
  have hh (a : ResidueChoices P) : |g a-c*b a| ≤ e*b a := by
    by_cases ha : survives P a n
    · simpa [g,b,ha] using hf a ha
    · simp [g,b,ha]
  change |mean g-c*sieveDensity P| ≤ e*sieveDensity P
  rw [← hb, ← mean_mul, ← mean_sub]
  exact (abs_mean_le _).trans ((mean_mono hh).trans_eq (mean_mul _ _))

end Goldbach.IsolatedLoggap
