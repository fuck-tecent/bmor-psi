import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.ExactConductor

/-!
A truncated expansion of the small-prime restriction in the same
orthogonal basis as the Selberg weights. The individual coefficients
all equal the small-prime density. The truncation leaves a pointwise
error bounded by the square of the Selberg envelope.
Based on the adaptation of @zhengjieji's seventh cyclotomic proof,
Part017 (108bb05fa). Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open NumberField CMGold Filter Finset
open scoped Classical BigOperators

namespace Twenty
noncomputable section
variable {A J : Finset (Ideal O)} {k M D E : ℕ} {S : Finset (Finset (Ideal O))}
  {b : Finset (Ideal O) → ℝ} {C : ℝ}

def brunPack (J : Finset (Ideal O)) (k : ℕ) := J.powerset.filter fun d => d.card ≤ k
def brunSupport (J : Finset (Ideal O)) (k : ℕ) (S : Finset (Finset (Ideal O))) :=
  (brunPack J k ×ˢ S).image (fun p => p.1 ∪ p.2)
def brunCoeff (J A : Finset (Ideal O)) (b : Finset (Ideal O) → ℝ) (d : Finset (Ideal O)) :=
  primeDensity J * b (d ∩ A)

theorem brun_full (hp : ∀ P ∈ J, Prime P) (x : O) :
    (if ∀ P ∈ J, x ∉ P then (1:ℝ) else 0) =
      primeDensity J * ∑ d ∈ J.powerset, selBasis d (J.filter fun P => x ∈ P) := by
  rw [primeDensity,selBasis_full_aux,← prod_mul_distrib]
  split
  · rename_i h
    refine (prod_eq_one fun P hP => ?_).symm
    rw [selAtom,ite_eq_right (by simp [h P hP]),mul_add,selCost_cancel (hp P hP)]
    ring
  · rename_i h
    push Not at h
    obtain ⟨P,hP,hh⟩ := h
    exact (prod_eq_zero hP (by simp [selAtom,hP,hh])).symm
where
  selBasis_full_aux (J B : Finset (Ideal O)) :
      (∑ d ∈ J.powerset, selBasis d B) = ∏ P ∈ J, (selAtom P B + 1) :=
    by unfold selBasis; rw [prod_add_one]

theorem brun_tail (hp : ∀ P ∈ J, Prime P) (k : ℕ) (x : O) :
    |(if ∀ P ∈ J,x ∉ P then (1:ℝ) else 0) -
       primeDensity J * ∑ d ∈ brunPack J k, selBasis d (J.filter fun P => x ∈ P)| ≤
      ((2:ℝ)^k)⁻¹ * selEnvelope J (J.filter fun P => x ∈ P)^2 := by
  let B := J.filter fun P => x ∈ P
  have hsub : brunPack J k ⊆ J.powerset := filter_subset _ _
  have hpos := primeDensity_pos hp
  rw [brun_full hp,← mul_sub,← sum_sdiff_eq_sub hsub,abs_mul,abs_of_pos hpos]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Fourth.density_bound hp)).trans ?_
  rw [le_inv_mul_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  let a (d : Finset (Ideal O)) := ∏ P ∈ d, 2 * |selAtom P B|
  refine le_trans (b:=∑ d ∈ J.powerset, a d) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset
      (s:=J.powerset) (t:=brunPack J k)) (fun d _ _ => prod_nonneg fun _ _ => by positivity))
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd,hnot⟩ := mem_sdiff.mp hd
    have hle : k ≤ d.card := le_of_lt (lt_of_not_ge fun he => hnot (mem_filter.mpr ⟨hd,he⟩))
    unfold a
    rw [selBasis,abs_prod,prod_mul_distrib,prod_const]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle)
      (prod_nonneg fun _ _ => abs_nonneg _)
  · unfold a
    rw [← prod_add_one,selEnvelope,← prod_pow]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun P _ => by
      change 2 * |selAtom P B| + 1 ≤ (1 + |selAtom P B|)^2
      nlinarith [sq_nonneg |selAtom P B|]

private lemma brun_pair_parts (hdis : Disjoint J A) (hs : S ⊆ A.powerset)
    {d e : Finset (Ideal O)} (h : (d,e) ∈ brunPack J k ×ˢ S) :
    d ⊆ J ∧ e ⊆ A ∧ Disjoint d e ∧ (d ∪ e) ∩ A = e ∧ (d ∪ e) ∩ J = d := by
  obtain ⟨hd,he⟩ := mem_product.mp h
  have hd' := mem_powerset.mp (mem_filter.mp hd).1
  have he' := mem_powerset.mp (hs he)
  exact ⟨hd',he',hdis.mono hd' he', by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (hdis.mono_left hd'),
      empty_union,inter_eq_left.mpr he'],by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (hdis.symm.mono_left he'),
      union_empty,inter_eq_left.mpr hd']⟩

private lemma brun_pair_inj (hdis : Disjoint J A) (hs : S ⊆ A.powerset) (k : ℕ) :
    Set.InjOn (fun p : Finset (Ideal O) × Finset (Ideal O) => p.1 ∪ p.2)
      (↑(brunPack J k ×ˢ S)) := by
  rintro ⟨d,e⟩ h ⟨f,g⟩ h' he
  obtain ⟨_,_,_,h₁,h₂⟩ := brun_pair_parts hdis hs h
  obtain ⟨_,_,_,h₃,h₄⟩ := brun_pair_parts hdis hs h'
  change d ∪ e = f ∪ g at he
  rw [he,h₃] at h₁
  rw [he,h₄] at h₂
  exact Prod.ext h₂.symm h₁.symm

theorem brunSupport_subset (hs : S ⊆ A.powerset) (J : Finset (Ideal O)) (k : ℕ) :
    brunSupport J k S ⊆ (J ∪ A).powerset := by
  intro e he
  obtain ⟨⟨d,e⟩,h,rfl⟩ := mem_image.mp he
  obtain ⟨hd,he⟩ := mem_product.mp h
  exact mem_powerset.mpr (union_subset_union (mem_powerset.mp (mem_filter.mp hd).1)
    (mem_powerset.mp (hs he)))

theorem brunSupport_pack (hdis : Disjoint J A) (hs : S ⊆ selPack A D)
    (hm : ∀ P ∈ J, P.absNorm ≤ M) (hM : 1 ≤ M) (k : ℕ) :
    brunSupport J k S ⊆ selPack (J ∪ A) (M^k * D) := by
  have hs' : S ⊆ A.powerset := hs.trans (filter_subset _ _)
  intro e he
  refine mem_filter.mpr ⟨brunSupport_subset hs' J k he,?_⟩
  obtain ⟨⟨d,e⟩,h,rfl⟩ := mem_image.mp he
  obtain ⟨hd,_,hh,_,_⟩ := brun_pair_parts hdis hs' h
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  rw [prod_union hh]
  refine Nat.mul_le_mul ?_ (mem_filter.mp (hs h₂)).2
  refine le_trans ?_ (Nat.pow_le_pow_right hM (mem_filter.mp h₁).2)
  rw [← prod_const]
  exact prod_le_prod fun P hP => hm P (hd hP)

theorem brunCoeff_bound (hp : ∀ P ∈ J, Prime P) (hdis : Disjoint J A)
    (hs : S ⊆ A.powerset) (hb : ∀ d ∈ S, |b d| ≤ C*8^d.card)
    (k : ℕ) (e) (he : e ∈ brunSupport J k S) :
    |brunCoeff J A b e| ≤ C*8^e.card := by
  obtain ⟨⟨d,e⟩,h,rfl⟩ := mem_image.mp he
  obtain ⟨_,_,_,he',_⟩ := brun_pair_parts hdis hs h
  have h₁ := hb e (mem_product.mp h).2
  have hC := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h₁) (by positivity)
  rw [brunCoeff,he',abs_mul,abs_of_pos (primeDensity_pos hp)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Fourth.density_bound hp)).trans (h₁.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (card_le_card subset_union_right)) hC))

private lemma brun_basis_filter {d : Finset (Ideal O)} (hd : d ⊆ A)
    (h : A ⊆ J) (x : O) :
    selBasis d (J.filter fun P => x ∈ P) = selBasis d (A.filter fun P => x ∈ P) := by
  refine prod_congr rfl fun P hP => ?_
  simp [selAtom,h (hd hP),hd hP]

theorem brunPiece_mul (hdis : Disjoint J A) (hs : S ⊆ A.powerset)
    (k : ℕ) (b : Finset (Ideal O) → ℝ) (x : O) :
    selPiece (brunSupport J k S) (brunCoeff J A b) ((J ∪ A).filter fun P => x ∈ P) =
    (primeDensity J * ∑ d ∈ brunPack J k, selBasis d (J.filter fun P => x ∈ P)) *
      selPiece S b (A.filter fun P => x ∈ P) := by
  rw [selPiece,brunSupport,sum_image (brun_pair_inj hdis hs k),selPiece, mul_sum (a:=primeDensity J),sum_mul_sum,
    ← sum_product']
  refine sum_congr rfl ?_
  rintro ⟨d,e⟩ h
  obtain ⟨hd,he,hde,h₁,_⟩ := brun_pair_parts hdis hs h
  dsimp only
  rw [brunCoeff,h₁,show ∀ B, selBasis (d ∪ e) B = selBasis d B * selBasis e B from
    fun _ => prod_union hde, brun_basis_filter hd subset_union_left,
    brun_basis_filter he subset_union_right]
  ring

theorem brunPiece_error (hp : ∀ P ∈ J, Prime P) (hdis : Disjoint J A)
    (hs : S ⊆ A.powerset) (k : ℕ) (b : Finset (Ideal O) → ℝ) (x : O) :
    |(if ∀ P ∈ J,x ∉ P then (1:ℝ) else 0) * selPiece S b (A.filter fun P => x ∈ P) -
      selPiece (brunSupport J k S) (brunCoeff J A b) ((J ∪ A).filter fun P => x ∈ P)| ≤
        ((2:ℝ)^k)⁻¹ * selEnvelope J (J.filter fun P => x ∈ P)^2 *
          |selPiece S b (A.filter fun P => x ∈ P)| := by
  rw [brunPiece_mul hdis hs,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (brun_tail hp k x) (abs_nonneg _)

theorem brun_diagonal (hp : ∀ P ∈ J, Prime P) (ha : ∀ P ∈ A, Prime P)
    (hdis : Disjoint J A) (hs : S ⊆ A.powerset) (k : ℕ) (b : Finset (Ideal O) → ℝ) :
    (∑ d ∈ brunSupport J k S, brunCoeff J A b d ^ 2 * ∏ P ∈ d,selCost P) ≤
      primeDensity J * ∑ d ∈ S, b d ^ 2 * ∏ P ∈ d,selCost P := by
  have h₀ : primeDensity J * (∑ d ∈ brunPack J k, ∏ P ∈ d,selCost P) ≤ 1 := by
    have hsub : brunPack J k ⊆ J.powerset := filter_subset _ _
    refine (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (f:=fun d => ∏ P ∈ d,selCost P)
        (fun d hd _ => prod_nonneg fun P hP =>
          (selCost_pos (hp P (mem_powerset.mp hd hP))).le)) (primeDensity_pos hp).le).trans_eq ?_
    rw [← prod_add_one,primeDensity,← prod_mul_distrib]
    refine prod_eq_one fun P hP => ?_
    rw [mul_add,selCost_cancel (hp P hP)]
    ring
  have h₁ : 0 ≤ primeDensity J * ∑ d ∈ S, b d ^ 2 * ∏ P ∈ d, selCost P :=
    mul_nonneg (primeDensity_pos hp).le (sum_nonneg fun d hd => mul_nonneg (sq_nonneg _)
      (prod_nonneg fun P hP => (selCost_pos (ha P (mem_powerset.mp (hs hd) hP))).le))
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left h₁ h₀)
  rw [brunSupport,sum_image (brun_pair_inj hdis hs k),mul_mul_mul_comm,
    sum_mul_sum,← sum_product',mul_sum]
  refine sum_congr rfl ?_
  rintro ⟨d,e⟩ h
  obtain ⟨_,_,hde,h₁,_⟩ := brun_pair_parts hdis hs h
  dsimp only
  rw [brunCoeff,h₁,prod_union hde]
  ring

end
end Twenty
