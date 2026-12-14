import Mathlib

namespace Bon

variable {n m : ℕ}

def block (b : Fin n → Fin m) (i : Fin m) := Finset.univ.filter fun j => b j = i
noncomputable def domain (b : Fin n → Fin m) (r : Fin m → ℕ) :=
  Finset.univ.filter fun S : Finset (Fin n) => ∀ i, (S ∩ block b i).card ≤ r i
noncomputable def poly (D : Finset (Finset (Fin n))) (a : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :=
  ∑ S ∈ D, if S ⊆ A then a S else 0
noncomputable def coeff (S T : Finset (Fin n)) : ℝ :=
  if S ⊆ T then (-1:ℝ)^(T.card-S.card) else 0
noncomputable def price (D : Finset (Finset (Fin n))) (p : Fin n → ℝ) (S : Finset (Fin n)) :=
  ∑ T ∈ D, coeff S T * ∏ j ∈ T, p j
noncomputable def esp (p : Fin n → ℝ) (I : Finset (Fin n)) (k : ℕ) : ℝ :=
  ∑ T ∈ I.powersetCard k, ∏ j ∈ T, p j
noncomputable def alt (p : Fin n → ℝ) (I : Finset (Fin n)) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (-1:ℝ)^j * esp p I j
noncomputable def cost (p : Fin n → ℝ) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), f A * ∏ j, if j ∈ A then p j else 1-p j
noncomputable def chooseSum (t k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (-1:ℝ)^j * Nat.choose t j

end Bon


namespace Bon

variable {n m : ℕ}

private def smallSets (I : Finset (Fin n)) (k : ℕ) :=
  I.powerset.filter fun T => T.card ≤ k

private theorem memSmall {I T : Finset (Fin n)} {k : ℕ} :
    T ∈ smallSets I k ↔ T ⊆ I ∧ T.card ≤ k := by
  simp [smallSets]

private theorem alt_expand (p : Fin n → ℝ) (I : Finset (Fin n)) (k : ℕ) :
    alt p I k = ∑ T ∈ smallSets I k, ∏ j ∈ T, -p j := by
  have hmap : ∀ T ∈ smallSets I k, T.card ∈ Finset.range (k+1) :=
    fun T h => Finset.mem_range.mpr (Nat.lt_succ_of_le (memSmall.mp h).2)
  rw [alt, ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hf : (smallSets I k).filter (fun T => T.card = i) = I.powersetCard i := by
    ext T
    rw [Finset.mem_filter, memSmall, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ hik⟩,h.2⟩⟩
  rw [hf, esp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hT).2]

private def sliceRem (b : Fin n → Fin m) (S T : Finset (Fin n)) (i : Fin m) :=
  (T \ S).filter fun j => b j = i

private def putBack (b : Fin n → Fin m) (S : Finset (Fin n)) (U : Fin m → Finset (Fin n)) :=
  S ∪ Finset.univ.filter fun j => j ∈ U (b j)

private theorem back_slice (b : Fin n → Fin m) {S T : Finset (Fin n)} (h : S ⊆ T) :
    putBack b S (sliceRem b S T) = T := by
  have e : (Finset.univ.filter fun j => j ∈ sliceRem b S T (b j)) = T \ S := by
    ext j
    simp [sliceRem]
  exact (congrArg (S ∪ ·) e).trans (Finset.union_sdiff_of_subset h)

private theorem slice_back (b : Fin n → Fin m) (S : Finset (Fin n)) (U : Fin m → Finset (Fin n))
    (h : ∀ i, U i ⊆ block b i \ S) :
    sliceRem b S (putBack b S U) = U := by
  funext i
  ext j
  simp only [sliceRem, putBack, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hj,hj'⟩,rfl⟩
    exact hj.resolve_left hj'
  · intro hj
    obtain ⟨hb,hs⟩ := Finset.mem_sdiff.mp (h i hj)
    have hji := (Finset.mem_filter.mp hb).2
    exact ⟨⟨Or.inr (by rw [hji]; exact hj),hs⟩,hji⟩

private theorem slice_card (b : Fin n → Fin m) {S T : Finset (Fin n)} (h : S ⊆ T)
    (i : Fin m) :
    (sliceRem b S T i).card + (S ∩ block b i).card = (T ∩ block b i).card := by
  have e : sliceRem b S T i = (T ∩ block b i) \ (S ∩ block b i) := by
    ext j
    simp only [sliceRem,block,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_inter,
      Finset.mem_univ,true_and]
    tauto
  have hsub : S ∩ block b i ⊆ T ∩ block b i :=
    fun j hj => Finset.mem_inter.mpr ⟨h (Finset.mem_inter.mp hj).1,(Finset.mem_inter.mp hj).2⟩
  rw [e, Finset.card_sdiff_of_subset hsub, Nat.sub_add_cancel (Finset.card_le_card hsub)]

private theorem price_expand (D : Finset (Finset (Fin n))) (p : Fin n → ℝ) (S : Finset (Fin n)) :
    price D p S = (∏ j ∈ S, p j) * ∑ T ∈ D with S ⊆ T, ∏ j ∈ T \ S, -p j := by
  rw [price, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : S ⊆ T
  · rw [coeff, ite_eq_left h, ite_eq_left h, Finset.prod_neg, Finset.card_sdiff_of_subset h,
      ← Finset.prod_sdiff (f := p) h]
    ring
  · simp [coeff,h]

theorem factor (b : Fin n → Fin m) (r : Fin m → ℕ) (p : Fin n → ℝ)
    (S : Finset (Fin n)) (hs : S ∈ domain b r) :
    price (domain b r) p S = (∏ j ∈ S, p j) *
      ∏ i, alt p (block b i \ S) (r i - (S ∩ block b i).card) := by
  let D := fun i => smallSets (block b i \ S) (r i - (S ∩ block b i).card)
  rw [price_expand]
  simp only [alt_expand]
  rw [Finset.prod_univ_sum D (fun _ T => ∏ j ∈ T, -p j)]
  congr 1
  refine Finset.sum_bij' (fun T _ => sliceRem b S T) (fun U _ => putBack b S U) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hd,hst⟩ := Finset.mem_filter.mp hT
    refine Fintype.mem_piFinset.mpr fun i => memSmall.mpr ⟨?_,?_⟩
    · intro j hj
      obtain ⟨hj',hji⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji⟩,
        (Finset.mem_sdiff.mp hj').2⟩
    · have h₁ := (Finset.mem_filter.mp hd).2 i
      have h₂ := slice_card b hst i
      omega
  · intro U hU
    have hall := fun i => memSmall.mp ((Fintype.mem_piFinset.mp hU) i)
    have hsub : S ⊆ putBack b S U := Finset.subset_union_left
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hsub⟩
    intro i
    have h₁ := slice_card b hsub i
    rw [slice_back b S U (fun j => (hall j).1)] at h₁
    have h₂ := (hall i).2
    have h₃ := (Finset.mem_filter.mp hs).2 i
    omega
  · exact fun _ h => back_slice b (Finset.mem_filter.mp h).2
  · exact fun U h => slice_back b S U (fun i => (memSmall.mp (Fintype.mem_piFinset.mp h i)).1)
  · exact fun T _ => (Finset.prod_fiberwise (T \ S) b (fun j => -p j)).symm

end Bon

namespace Bon

private theorem weighted_supersets {n : ℕ} (X T : Finset (Fin n)) (hT : T ⊆ X)
    (f g : Fin n → ℝ) :
    (∑ S ∈ X.powerset, if T ⊆ S then (∏ i ∈ S, f i)*(∏ i ∈ X \ S, g i) else 0) =
      ∏ i ∈ X, (f i + if i ∈ T then 0 else g i) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : T ⊆ S
  · rw [ite_eq_left h]
    congr 1
    exact Finset.prod_congr rfl fun i hi =>
      (ite_eq_right (fun hiT => (Finset.mem_sdiff.mp hi).2 (h hiT))).symm
  · rw [ite_eq_right h]
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hT hi, hn⟩) (by simp [hi]), mul_zero]

private theorem invert_weight {n : ℕ} (D : Finset (Finset (Fin n)))
    (U T : Finset (Fin n)) (hl : U.powerset ⊆ D) :
    (∑ S ∈ D, if T ⊆ S then coeff S U else 0) = if T = U then 1 else 0 := by
  have hs : (∑ S ∈ U.powerset, if T ⊆ S then coeff S U else 0) =
      (∑ S ∈ D, if T ⊆ S then coeff S U else 0) := by
    refine Finset.sum_subset hl fun S _ hn => ?_
    simp [coeff, show ¬ S ⊆ U from fun h => hn (Finset.mem_powerset.mpr h)]
  rw [← hs]
  by_cases h : T ⊆ U
  · have H := weighted_supersets U T h (fun _ => 1) (fun _ => -1)
    refine Eq.trans (b := (∑ S ∈ U.powerset, if T ⊆ S then
      (∏ _i ∈ S, (1:ℝ)) * (∏ _i ∈ U \ S, (-1:ℝ)) else 0)) ?_ (H.trans ?_)
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hs' := Finset.mem_powerset.mp hS
      simp [coeff, hs', Finset.card_sdiff_of_subset hs']
    · by_cases he : T = U
      · rw [ite_eq_left he]
        exact Finset.prod_eq_one fun i hi => by simp [he, hi]
      · rw [ite_eq_right he]
        obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp (fun h' : U ⊆ T => he (Finset.Subset.antisymm h h'))
        exact Finset.prod_eq_zero hi (by simp [hn])
  · rw [ite_eq_right (show T ≠ U by rintro rfl; exact h (Finset.Subset.refl _))]
    refine Finset.sum_eq_zero fun S hS => ?_
    exact ite_eq_right (fun h' => h (h'.trans (Finset.mem_powerset.mp hS)))

private theorem invert_coeff {n : ℕ} (D : Finset (Finset (Fin n)))
    (a : Finset (Fin n) → ℝ) (U : Finset (Fin n)) (hU : U ∈ D) (hl : U.powerset ⊆ D) :
    (∑ S ∈ D, poly D a S * coeff S U) = a U := by
  unfold poly
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Eq.trans (b := (∑ T ∈ D, if T = U then a T else 0)) ?_ (by
    rw [Finset.sum_ite_eq', ite_eq_left hU])
  refine Finset.sum_congr rfl fun T _ => ?_
  simp_rw [ite_mul, zero_mul, ← mul_ite_zero, ← Finset.mul_sum, invert_weight D U T hl]
  simp

theorem expand {n m : ℕ} (b : Fin n → Fin m) (r : Fin m → ℕ)
    (a : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    poly (domain b r) a A = ∑ S ∈ domain b r, poly (domain b r) a S * poly (domain b r) (coeff S) A := by
  let D := domain b r
  have hlow : ∀ U ∈ D, U.powerset ⊆ D := by
    intro U hU T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    exact (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.mem_powerset.mp hT))).trans
      ((Finset.mem_filter.mp hU).2 i)
  change (∑ U ∈ D, if U ⊆ A then a U else 0) =
    ∑ S ∈ D, poly D a S * (∑ U ∈ D, if U ⊆ A then coeff S U else 0)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := D) (t := D)]
  refine Finset.sum_congr rfl fun U hU => ?_
  by_cases h : U ⊆ A
  · simp only [h, ite_true]
    exact (invert_coeff D a U hU (hlow U hU)).symm
  · simp [h]

theorem cost_poly {n : ℕ} (D : Finset (Finset (Fin n))) (a : Finset (Fin n) → ℝ)
    (p : Fin n → ℝ) :
    cost p (poly D a) = ∑ S ∈ D, a S * ∏ i ∈ S,p i := by
  unfold cost poly
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have H := weighted_supersets Finset.univ S (Finset.subset_univ S) p (fun i => 1-p i)
  rw [Finset.powerset_univ] at H
  have hprod : (∏ i, (p i + if i ∈ S then 0 else 1-p i)) = ∏ i ∈ S, p i := by
    rw [← Finset.prod_filter_of_ne (p := fun i => i ∈ S)]
    · simp
      exact Finset.prod_congr rfl fun i hi => by simp [hi]
    · intro i _ hn
      by_contra hh
      simp [hh] at hn
  rw [hprod] at H
  rw [← H, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_ite]
  have hs : Finset.univ.filter (fun i => i ∈ A) = A := by ext; simp
  have ht : Finset.univ.filter (fun i => i ∉ A) = Finset.univ \ A := by ext; simp
  rw [hs, ht]
  by_cases h : S ⊆ A <;> simp [h]

end Bon

namespace Bon

theorem sufficient {n m : ℕ} (b : Fin n → Fin m) (p : Fin n → ℝ) (r : Fin m → ℕ)
    (hw : ∀ S ∈ domain b r, 0 ≤ price (domain b r) p S) (f : Finset (Fin n) → ℝ)
    (ho : (∀ A, (if A=∅ then (1:ℝ) else 0) ≤ f A) ∧
      ∃ a, ∀ A, f A = poly (domain b r) a A) :
    cost p (poly (domain b r) (coeff ∅)) ≤ cost p f ∧
      ((∀ S ∈ domain b r, 0 < price (domain b r) p S) →
        cost p f = cost p (poly (domain b r) (coeff ∅)) → f = poly (domain b r) (coeff ∅)) := by
  let D := domain b r
  let e := fun S : Finset (Fin n) => if S = ∅ then (1:ℝ) else 0
  have hem : ∅ ∈ D := by simp [D, domain]
  obtain ⟨hb, a, ha⟩ := ho
  have hex : ∀ A, f A = ∑ S ∈ D, f S * poly D (coeff S) A := by
    intro A
    simp_rw [ha]
    exact expand b r a A
  have he : ∀ g : Finset (Fin n) → ℝ, (∑ S ∈ D, e S * g S) = g ∅ := by
    intro g
    simp [e, ite_mul, hem]
  have hf : cost p f = ∑ S ∈ D, f S * price D p S := by
    unfold cost
    refine Eq.trans (b := ∑ A : Finset (Fin n), (∑ S ∈ D, f S * poly D (coeff S) A) *
      ∏ j, if j ∈ A then p j else 1 - p j) ?_ ?_
    · exact Finset.sum_congr rfl fun A _ => by rw [hex A]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcost : price D p S = cost p (poly D (coeff S)) := (cost_poly D (coeff S) p).symm
    rw [hcost]
    unfold cost
    simp_rw [Finset.mul_sum, mul_assoc]
  have hzero : cost p (poly D (coeff ∅)) = ∑ S ∈ D, e S * price D p S := by
    rw [he]
    exact cost_poly D (coeff ∅) p
  have hle : ∀ S ∈ D, e S * price D p S ≤ f S * price D p S :=
    fun S hs => mul_le_mul_of_nonneg_right (hb S) (hw S hs)
  change cost p (poly D (coeff ∅)) ≤ cost p f ∧ _
  refine ⟨hzero.trans_le ((Finset.sum_le_sum hle).trans_eq hf.symm), ?_⟩
  intro hp hc
  have hfe : ∀ S ∈ D, f S = e S := by
    intro S hs
    by_contra hn
    have hlt := mul_lt_mul_of_pos_right (lt_of_le_of_ne (hb S) (Ne.symm hn)) (hp S hs)
    have hstrict := Finset.sum_lt_sum hle ⟨S, hs, hlt⟩
    exact (hzero.symm.trans (hc.symm.trans hf)).not_lt hstrict
  funext A
  rw [hex]
  refine Eq.trans ?_ (he (fun S => poly D (coeff S) A))
  exact Finset.sum_congr rfl fun S hs => by rw [hfe S hs]

end Bon

namespace Bon
open Finset

variable {n : ℕ}

private theorem esp_add_point (p : Fin n → ℝ) {a : Fin n} {Z : Finset (Fin n)}
    (ha : a ∉ Z) (k : ℕ) :
    esp p (insert a Z) (k+1) = esp p Z (k+1) + p a * esp p Z k := by
  have notin {S} {j : ℕ} (h : S ∈ Z.powersetCard j) : a ∉ S :=
    fun v => ha ((mem_powersetCard.mp h).1 v)
  have hd : Disjoint (Z.powersetCard (k+1)) ((Z.powersetCard k).image (insert a)) := by
    rw [disjoint_left]
    intro S h h'
    obtain ⟨T, _, rfl⟩ := mem_image.mp h'
    exact notin h (mem_insert_self _ _)
  have hi : Set.InjOn (fun S : Finset (Fin n) => insert a S) (Z.powersetCard k : Set (Finset (Fin n))) := by
    intro S hS T hT he
    simpa only [erase_insert (notin hS), erase_insert (notin hT)] using
      congrArg (fun X : Finset (Fin n) => X.erase a) he
  unfold esp
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image hi, Finset.mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun S hS => prod_insert (notin hS))

private theorem alt_add_point (p : Fin n → ℝ) {a : Fin n} {Z : Finset (Fin n)}
    (ha : a ∉ Z) (k : ℕ) :
    alt p (insert a Z) (k+1) = alt p Z (k+1) - p a * alt p Z k := by
  unfold alt
  rw [sum_range_succ' _ (k+1), sum_range_succ' (fun j => (-1:ℝ)^j * esp p Z j) (k+1),
    Finset.mul_sum, add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [esp_add_point p ha, pow_succ]
    ring
  · simp [esp]

private theorem alt_next_order (p : Fin n → ℝ) (Z : Finset (Fin n)) (k : ℕ) :
    alt p Z (k+1) = alt p Z k + (-1:ℝ)^(k+1) * esp p Z (k+1) := by
  unfold alt
  rw [sum_range_succ]

theorem alt_even (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (I : Finset (Fin n)) (k : ℕ) (hk : Even k) : 0 < alt p I k := by
  induction I using Finset.induction_on with
  | empty =>
    unfold alt
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ k))]
    · simp [esp]
    · intro j _ hj
      have hz : (∅ : Finset (Fin n)).powersetCard j = ∅ := by
        ext T
        simp; rintro rfl; simpa using hj.symm
      simp [esp, hz]
  | @insert a Z ha ih =>
    cases k with
    | zero => simp [alt, esp]
    | succ k =>
      have he : 0 ≤ esp p Z (k+1) :=
        sum_nonneg fun S _ => prod_nonneg fun i _ => (hp i).1.le
      have hx : alt p (insert a Z) (k+1) =
          (1-p a) * alt p Z (k+1) + p a * esp p Z (k+1) := by
        rw [alt_add_point p ha, alt_next_order p Z k, hk.neg_one_pow]
        ring
      rw [hx]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (hp a).2) ih)
        (mul_nonneg (hp a).1.le he)

private theorem esp_extend_le (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (Z : Finset (Fin n)) (k : ℕ) (w : ℝ)
    (h : ∀ T ∈ Z.powersetCard k, (∑ i ∈ Z \ T, p i) ≤ w) :
    esp p Z (k+1) ≤ w * esp p Z k := by
  calc
    _ ≤ ∑ S ∈ Z.powersetCard (k+1), ∑ T ∈ Z.powersetCard k,
        if T ⊆ S then ∏ j ∈ S, p j else 0 := by
      refine sum_le_sum fun S hS => ?_
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
      have he : S.erase a ∈ Z.powersetCard k := mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans hs, by rw [card_erase_of_mem ha, hc]; omega⟩
      have hn : 0 ≤ ∏ j ∈ S, p j := prod_nonneg fun i _ => (hp i).1.le
      have hnn : ∀ T ∈ Z.powersetCard k, 0 ≤ if T ⊆ S then ∏ j ∈ S, p j else (0 : ℝ) :=
        fun T _ => by split <;> first | exact hn | exact le_rfl
      simpa only [ite_eq_left (erase_subset a S)] using single_le_sum hnn he
    _ ≤ _ := by
      rw [sum_comm, esp, Finset.mul_sum]
      refine sum_le_sum fun T hT => ?_
      obtain ⟨ht, hc⟩ := mem_powersetCard.mp hT
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (h T hT)
        (prod_nonneg fun i _ => (hp i).1.le))
      rw [← sum_filter, Finset.sum_mul]
      apply le_of_eq
      symm
      refine sum_bij (fun i _ => insert i T) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨hiz, hit⟩ := mem_sdiff.mp hi
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset hiz ht, by rw [card_insert_of_notMem hit, hc]⟩, subset_insert i T⟩
      · intro i hi j _ he
        exact (mem_insert.mp (he ▸ mem_insert_self i T : i ∈ insert j T)).resolve_right
          (mem_sdiff.mp hi).2
      · intro S hs
        obtain ⟨hs', hts⟩ := mem_filter.mp hs
        obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hs'
        obtain ⟨i, hi, hiS⟩ := exists_eq_insert_iff.mpr ⟨hts, by omega⟩
        exact ⟨i, mem_sdiff.mpr ⟨hsub (hiS ▸ mem_insert_self i T), hi⟩, hiS⟩
      · intro i hi
        exact (prod_insert (mem_sdiff.mp hi).2).symm

private theorem alt_pair (p : Fin n → ℝ) {Z : Finset (Fin n)} {a b : Fin n}
    (ha : a ∉ insert b Z) (hb : b ∉ Z) {k : ℕ} (hk : Odd k) :
    alt p (insert a (insert b Z)) (k+2) =
      (1-p a)*(1-p b)*alt p Z k + ((1-p a-p b)*esp p Z (k+1)-esp p Z (k+2)) := by
  have hko : Odd (k+2) := hk.add_even even_two
  rw [alt_add_point p ha (k+1), alt_add_point p hb (k+1), alt_add_point p hb k,
    alt_next_order p Z (k+1), alt_next_order p Z k, hko.neg_one_pow, hk.add_one.neg_one_pow]
  ring

private theorem peel_element {I : Finset (Fin n)} (h : 0 < I.card) :
    ∃ (a : Fin n) (Z : Finset (Fin n)), a ∉ Z ∧ I = insert a Z := by
  obtain ⟨a, ha⟩ := card_pos.mp h
  exact ⟨a, I.erase a, notMem_erase _ _, (insert_erase ha).symm⟩

theorem alt_odd (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (I : Finset (Fin n)) (k : ℕ) (hk : Odd k) (hle : k ≤ I.card)
    (h : ∀ T ∈ I.powersetCard (I.card-k+1), (∑ i ∈ T,p i) ≤ 1) :
    0 ≤ alt p I k ∧ ((∀ T ∈ I.powersetCard (I.card-k+1), (∑ i ∈ T,p i) < 1) → 0 < alt p I k) := by
  induction k using Nat.twoStepInduction generalizing I with
  | zero => exact (Nat.not_odd_zero hk).elim
  | one =>
    have hI : I ∈ I.powersetCard (I.card-1+1) := mem_powersetCard.mpr ⟨Subset.rfl, by omega⟩
    have val : alt p I 1 = 1 - ∑ i ∈ I, p i := by
      rw [alt_next_order p I 0]
      simp [alt, esp, powersetCard_one, sum_map, sub_eq_add_neg]
    rw [val]
    exact ⟨sub_nonneg.mpr (h I hI), fun H => sub_pos.mpr (H I hI)⟩
  | more k ih _ =>
    have ho : Odd k := by simpa only [Nat.odd_add_one, not_not] using hk
    obtain ⟨a, X, ha, rfl⟩ := peel_element (I := I) (by omega)
    rw [card_insert_of_notMem ha] at hle
    obtain ⟨b, Z, hb, rfl⟩ := peel_element (I := X) (by omega)
    rw [card_insert_of_notMem hb] at hle
    rw [card_insert_of_notMem ha, card_insert_of_notMem hb,
      show Z.card+1+1-(k+2)+1 = Z.card-k+1 by omega] at h ⊢
    have sub {T} (hT : T ∈ Z.powersetCard (Z.card-k+1)) :
        T ∈ (insert a (insert b Z)).powersetCard (Z.card-k+1) :=
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp hT).1.trans
        ((subset_insert _ _).trans (subset_insert _ _)), (mem_powersetCard.mp hT).2⟩
    have ihZ := ih Z ho (by omega) (fun T hT => h T (sub hT))
    have hbound : esp p Z (k+2) ≤ (1-p a-p b)*esp p Z (k+1) := by
      apply esp_extend_le p hp Z (k+1)
      intro T hT
      obtain ⟨ht, hc⟩ := mem_powersetCard.mp hT
      have hkt := card_le_card ht
      have hb' : b ∉ Z \ T := fun h' => hb (sdiff_subset h')
      have ha' : a ∉ insert b (Z \ T) :=
        fun h' => ha (insert_subset_insert b sdiff_subset h')
      have hmem : insert a (insert b (Z \ T)) ∈
          (insert a (insert b Z)).powersetCard (Z.card-k+1) := by
        refine mem_powersetCard.mpr ⟨insert_subset_insert a (insert_subset_insert b sdiff_subset), ?_⟩
        rw [card_insert_of_notMem ha', card_insert_of_notMem hb', card_sdiff_of_subset ht]
        omega
      have hs := h _ hmem
      rw [sum_insert ha', sum_insert hb'] at hs
      linarith only [hs]
    have hpos := mul_pos (sub_pos.mpr (hp a).2) (sub_pos.mpr (hp b).2)
    rw [alt_pair p ha hb ho]
    exact ⟨add_nonneg (mul_nonneg hpos.le ihZ.1) (sub_nonneg.mpr hbound),
      fun H => add_pos_of_pos_of_nonneg (mul_pos hpos (ihZ.2 fun T hT => H T (sub hT)))
        (sub_nonneg.mpr hbound)⟩

end Bon


namespace Bon

theorem prices {n m : ℕ} (b : Fin n → Fin m) (p : Fin n → ℝ) (r : Fin m → ℕ)
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hr : ∀ i, Even (r i) ∧ 2 ≤ r i ∧ r i ≤ (block b i).card)
    (h : ∀ i, ∀ T ∈ (block b i).powersetCard ((block b i).card-r i+1),
      (∑ j ∈ T, p j) ≤ 1)
    (S : Finset (Fin n)) (hs : S ∈ domain b r) :
    0 ≤ price (domain b r) p S ∧
    ((∀ i, ∀ T ∈ (block b i).powersetCard ((block b i).card-r i+1), (∑ j ∈ T, p j) < 1) →
      0 < price (domain b r) p S) := by
  let H := ∀ i, ∀ T ∈ (block b i).powersetCard ((block b i).card-r i+1), (∑ j ∈ T, p j) < 1
  have hterm (i : Fin m) :
      0 ≤ alt p (block b i \ S) (r i - (S ∩ block b i).card) ∧
      (H → 0 < alt p (block b i \ S) (r i - (S ∩ block b i).card)) := by
    let k := r i - (S ∩ block b i).card
    rcases Nat.even_or_odd k with hk | hk
    · have ht := alt_even p hp (block b i \ S) k hk
      exact ⟨ht.le, fun _ => ht⟩
    have hc : (block b i \ S).card = (block b i).card - (S ∩ block b i).card := by
      have he : block b i \ S = block b i \ (S ∩ block b i) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [he, Finset.card_sdiff_of_subset Finset.inter_subset_right]
    have hr' := (hr i).2.2
    have hs' := (Finset.mem_filter.mp hs).2 i
    have hle : k ≤ (block b i \ S).card := by unfold k; omega
    have hsub : (block b i \ S).powersetCard ((block b i \ S).card-k+1) ⊆
        (block b i).powersetCard ((block b i).card-r i+1) := by
      intro T ht
      obtain ⟨ht₁,ht₂⟩ := Finset.mem_powersetCard.mp ht
      apply Finset.mem_powersetCard.mpr
      refine ⟨fun j hj => (Finset.mem_sdiff.mp (ht₁ hj)).1,?_⟩
      unfold k at ht₂
      omega
    have ht := alt_odd p hp (block b i \ S) k hk hle (fun T hT => h i T (hsub hT))
    exact ⟨ht.1, fun H' => ht.2 (fun T hT => H' i T (hsub hT))⟩
  rw [factor b r p S hs]
  have hp' : 0 < ∏ j ∈ S, p j := Finset.prod_pos (fun j _ => (hp j).1)
  exact ⟨mul_nonneg hp'.le (Finset.prod_nonneg fun i _ => (hterm i).1),
    fun H' => mul_pos hp' (Finset.prod_pos fun i _ => (hterm i).2 H')⟩

end Bon

namespace Bon

variable {n m : ℕ}

private theorem flag_prod (A T : Finset (Fin n)) :
    (∏ i ∈ T, if i ∈ A then (1:ℝ) else 0) = if T ⊆ A then 1 else 0 := by
  by_cases h : T ⊆ A
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i hi => ite_eq_left (h hi)
  · rw [ite_eq_right h]
    obtain ⟨i,hi,ha⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (ite_eq_right ha)

private theorem flag_alt (A I : Finset (Fin n)) (k : ℕ) :
    alt (fun i => if i ∈ A then 1 else 0) I k = chooseSum (A ∩ I).card k := by
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  unfold esp
  simp only [flag_prod]
  have h : (I.powersetCard j).filter (· ⊆ A) = (A ∩ I).powersetCard j := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  rw [Finset.sum_boole, h, Finset.card_powersetCard]

private theorem evaluate (b : Fin n → Fin m) (r : Fin m → ℕ) (S A : Finset (Fin n))
    (hs : S ∈ domain b r) :
    poly (domain b r) (coeff S) A =
    (if S ⊆ A then (1:ℝ) else 0) *
      ∏ i, chooseSum (A ∩ (block b i \ S)).card (r i - (S ∩ block b i).card) := by
  let p := fun i => if i ∈ A then (1:ℝ) else 0
  have he : poly (domain b r) (coeff S) A = price (domain b r) p S := by
    unfold price poly p
    simp only [flag_prod, mul_ite, mul_one, mul_zero]
  rw [he,factor b r p S hs]
  simp only [p, flag_prod, flag_alt]

private theorem nohit (k : ℕ) : chooseSum 0 k = 1 := by
  unfold chooseSum
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos k))]
  · simp
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]

private theorem nneg (t k : ℕ) (hk : Even k) : 0 ≤ chooseSum t k ∧
    (k < t → 1 ≤ chooseSum t k) := by
  cases t with
  | zero => simp [nohit]
  | succ t =>
    have he : chooseSum (t+1) k = (-1:ℝ)^k * (t.choose k : ℝ) := by
      unfold chooseSum
      exact_mod_cast Int.alternating_sum_range_choose_eq_choose (n := t) (m := k)
    rw [he,hk.neg_one_pow,one_mul]
    exact ⟨Nat.cast_nonneg _, fun ht => by exact_mod_cast Nat.choose_pos (show k ≤ t by omega)⟩

private theorem level_one (t : ℕ) : chooseSum t 1 = 1-(t:ℝ) := by
  simp [chooseSum, Finset.sum_range_succ,sub_eq_add_neg]

private theorem one_alt (p : Fin n → ℝ) (I : Finset (Fin n)) :
    alt p I 1 = 1 - ∑ j ∈ I, p j := by
  have he : esp p I 1 = ∑ j ∈ I, p j := by
    unfold esp
    symm
    refine Finset.sum_bij (fun i _ => {i}) ?_ ?_ ?_ ?_
    · intro i hi
      simp [Finset.mem_powersetCard,hi]
    · intro i _ j _ h
      simpa using h
    · intro T ht
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨i,hs (Finset.mem_singleton_self _),rfl⟩
    · intro i _
      simp
  have he0 : esp p I 0 = 1 := by simp [esp]
  simp [alt,Finset.sum_range_succ,he,he0,sub_eq_add_neg]

private theorem empty_in (b : Fin n → Fin m) (r : Fin m → ℕ) : ∅ ∈ domain b r := by
  simp [domain]

private theorem univ_poly (b : Fin n → Fin m) (r : Fin m → ℕ) (A : Finset (Fin n)) :
    poly (domain b r) (coeff ∅) A = ∏ i, chooseSum (A ∩ block b i).card (r i) := by
  simpa using evaluate b r ∅ A (empty_in b r)

private theorem at_self (b : Fin n → Fin m) (r : Fin m → ℕ) (S : Finset (Fin n))
    (hs : S ∈ domain b r) : poly (domain b r) (coeff S) S = 1 := by
  unfold poly
  rw [Finset.sum_eq_single_of_mem S hs]
  · simp [coeff]
  · intro T _ h
    by_cases h' : T ⊆ S
    · simp [coeff, show ¬ S ⊆ T from fun h'' => h (Finset.Subset.antisymm h' h'')]
    · simp [h']


private theorem out_block (b : Fin n → Fin m) (i j : Fin m) (S : Finset (Fin n))
    (hs : S ⊆ block b i) (hji : j ≠ i) :
    S ∩ block b j = ∅ ∧ block b j \ S = block b j := by
  have hh (x : Fin n) (hx : x ∈ S) (hx' : x ∈ block b j) : False :=
    hji ((Finset.mem_filter.mp hx').2.symm.trans (Finset.mem_filter.mp (hs hx)).2)
  constructor
  · apply Finset.eq_empty_of_forall_notMem
    exact fun x h => hh x (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h).2
  · ext x
    simp only [Finset.mem_sdiff]
    exact ⟨And.left,fun h => ⟨h,fun hx => hh x hx h⟩⟩

private theorem scalar (n k t : ℕ) (hk : Even k) (ht : t ≤ n) (hl : k-1 ≤ t) (h2 : 2 ≤ k) :
    0 ≤ chooseSum t k + 1/((n:ℝ)+1) * chooseSum (t-(k-1)) 1 := by
  rw [level_one]
  by_cases h : k < t
  · have hpos := (nneg t k hk).2 h
    have hn : (↑(t-(k-1)) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le t (k-1)).trans ht
    rw [one_div, inv_mul_eq_div]
    have h' : (-1:ℝ) ≤ (1-↑(t-(k-1)))/((n:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < n+1)]
      linarith
    linarith
  · have he : (↑(t-(k-1)) : ℝ) ≤ 1 := by exact_mod_cast (show t-(k-1) ≤ 1 by omega)
    exact add_nonneg (nneg t k hk).1 (mul_nonneg (by positivity) (sub_nonneg.mpr he))

private theorem base_ok (b : Fin n → Fin m) (r : Fin m → ℕ)
    (hr : ∀ i, Even (r i) ∧ 2 ≤ r i ∧ r i ≤ (block b i).card) (A : Finset (Fin n)) :
    (if A=∅ then (1:ℝ) else 0) ≤ poly (domain b r) (coeff ∅) A := by
  rw [univ_poly]
  split
  · subst A
    simp [nohit]
  · exact Finset.prod_nonneg fun i _ => (nneg _ _ (hr i).1).1

private theorem perturbed (b : Fin n → Fin m) (r : Fin m → ℕ)
    (hr : ∀ i, Even (r i) ∧ 2 ≤ r i ∧ r i ≤ (block b i).card)
    (i : Fin m) (S : Finset (Fin n)) (hs : S ⊆ block b i)
    (hc : S.card = r i - 1) (hmem : S ∈ domain b r) (A : Finset (Fin n)) :
    (if A=∅ then (1:ℝ) else 0) ≤ poly (domain b r) (coeff ∅) A +
      1/((n:ℝ)+1)*poly (domain b r) (coeff S) A := by
  rw [evaluate b r S A hmem]
  by_cases ha : S ⊆ A
  · obtain ⟨hev,h2,_⟩ := hr i
    have hne : A ≠ ∅ := by
      have := Finset.card_le_card ha
      intro h
      rw [h,Finset.card_empty] at this
      omega
    rw [ite_eq_right hne,ite_eq_left ha,one_mul,univ_poly,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => chooseSum (A ∩ (block b j \ S)).card
        (r j - (S ∩ block b j).card)) (Finset.mem_univ i)]
    have aux : (∏ j ∈ Finset.univ.erase i, chooseSum (A ∩ (block b j \ S)).card
        (r j - (S ∩ block b j).card)) =
        ∏ j ∈ Finset.univ.erase i, chooseSum (A ∩ block b j).card (r j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      obtain ⟨h1,h2'⟩ := out_block b i j S hs (Finset.mem_erase.mp hj).1
      simp [h1,h2']
    have hi : S ⊆ A ∩ block b i := Finset.subset_inter ha hs
    have ht : (A ∩ block b i).card ≤ n := by
      simpa using Finset.card_le_univ (A ∩ block b i)
    rw [aux,← Finset.inter_sdiff_assoc,Finset.card_sdiff_of_subset hi,
      Finset.inter_eq_left.mpr hs,hc,show r i - (r i-1) = 1 by omega,← mul_assoc,← add_mul]
    exact mul_nonneg (scalar n (r i) _ hev ht (hc ▸ Finset.card_le_card hi) h2)
      (Finset.prod_nonneg fun j _ => (nneg _ _ (hr j).1).1)
  · rw [ite_eq_right ha,zero_mul,mul_zero,add_zero]
    exact base_ok b r hr A

private theorem cost_move (D : Finset (Finset (Fin n))) (p : Fin n → ℝ)
    (S : Finset (Fin n)) (e : ℝ) :
    cost p (fun A => poly D (coeff ∅) A + e * poly D (coeff S) A) =
      cost p (poly D (coeff ∅)) + e * price D p S := by
  have hc : price D p S = cost p (poly D (coeff S)) := (cost_poly D _ p).symm
  rw [hc]
  unfold cost
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]


private def allowable (b : Fin n → Fin m) (r : Fin m → ℕ) (f : Finset (Fin n) → ℝ) :=
  (∀ A, (if A=∅ then (1:ℝ) else 0) ≤ f A) ∧ ∃ a, ∀ A, f A = poly (domain b r) a A

set_option maxHeartbeats 600000 in
private theorem required (b : Fin n → Fin m) (p : Fin n → ℝ) (r : Fin m → ℕ)
    (hp : ∀ j, 0 < p j ∧ p j < 1)
    (hr : ∀ i, Even (r i) ∧ 2 ≤ r i ∧ r i ≤ (block b i).card)
    (opt : ∀ f, allowable b r f → cost p (poly (domain b r) (coeff ∅)) ≤ cost p f)
    (i : Fin m) (T : Finset (Fin n)) (ht : T ∈ (block b i).powersetCard ((block b i).card-r i+1)) :
    (∑ j ∈ T, p j) ≤ 1 ∧
    ((∀ f, allowable b r f → cost p f = cost p (poly (domain b r) (coeff ∅)) →
      f = poly (domain b r) (coeff ∅)) → (∑ j ∈ T, p j) < 1) := by
  let D := domain b r
  let U := poly D (coeff ∅)
  let S := block b i \ T
  obtain ⟨ht,hc⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨_,h2,hb⟩ := hr i
  have hs : S ⊆ block b i := Finset.sdiff_subset
  have hcs : S.card = r i - 1 := by
    rw [Finset.card_sdiff_of_subset ht,hc]
    omega
  have hmem : S ∈ domain b r := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => ?_⟩
    by_cases hj : j=i
    · subst j
      rw [Finset.inter_eq_left.mpr hs,hcs]
      omega
    · rw [(out_block b i j S hs hj).1,Finset.card_empty]
      exact Nat.zero_le _
  let e := 1/((n:ℝ)+1)
  have he : 0 < e := by unfold e; positivity
  let f := fun A => U A + e * poly D (coeff S) A
  have hf : allowable b r f := by
    refine ⟨perturbed b r hr i S hs hcs hmem,fun T => coeff ∅ T + e * coeff S T,fun A => ?_⟩
    unfold f U poly
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  let rem := fun j => alt p (block b j \ S) (r j - (S ∩ block b j).card)
  let a := (∏ j ∈ S, p j) * ∏ j ∈ Finset.univ.erase i, rem j
  have ha : 0 < a := by
    apply mul_pos (Finset.prod_pos fun j _ => (hp j).1)
    refine Finset.prod_pos fun j hj => ?_
    obtain ⟨h1,h2'⟩ := out_block b i j S hs (Finset.mem_erase.mp hj).1
    simpa only [rem,h1,h2',Finset.card_empty,Nat.sub_zero] using
      (show 0 < alt p (block b j) (r j) from alt_even p hp _ _ (hr j).1)
  have hm : rem i = 1 - ∑ j ∈ T, p j := by
    unfold rem
    rw [Finset.inter_eq_left.mpr hs,hcs,show r i - (r i-1) = 1 by omega,
      show block b i \ S = T from Finset.sdiff_sdiff_eq_self ht,one_alt]
  have heq : cost p f = cost p U + e*a*(1-∑ j ∈ T,p j) := by
    rw [show cost p f = cost p U + e*price D p S from cost_move D p S e,
      factor b r p S hmem, ← Finset.mul_prod_erase _ rem (Finset.mem_univ i)]
    rw [hm]
    unfold a
    ring
  have hl := opt f hf
  change cost p U ≤ cost p f at hl
  rw [heq] at hl
  have hle : (∑ j ∈ T,p j) ≤ 1 := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg (mul_pos he ha) (sub_neg.mpr h)
    linarith only [hl,hneg]
  refine ⟨hle,fun hu => lt_of_le_of_ne hle fun h => ?_⟩
  have he' : cost p f = cost p U := by rw [heq,h]; ring
  have heval : f S = U S := congrFun (hu f hf he') S
  unfold f at heval
  rw [at_self b r S hmem,mul_one] at heval
  linarith only [heval,he]

end Bon

open Bon

set_option maxHeartbeats 800000 in
theorem Conjectures.TwinPrimes.WhenBlockBonferroniMinimizesEveryMajorantCost : (by
  classical
  exact
    ∀ (n m : ℕ) (b : Fin n → Fin m) (p : Fin n → ℝ) (r : Fin m → ℕ),
    (∀ j, 0 < p j ∧ p j < 1) →
    let I := fun i => Finset.univ.filter (fun j => b j=i)
    (∀ i, Even (r i) ∧ 2 ≤ r i ∧ r i ≤ (I i).card) →
    let U := fun A : Finset (Fin n) => ∏ i, ∑ j ∈ Finset.range (r i+1), (-1:ℝ)^j * Nat.choose (A ∩ I i).card j
    let coeff := Finset.univ.filter (fun S : Finset (Fin n) => ∀ i, (S ∩ I i).card ≤ r i)
    let ok := fun f : Finset (Fin n) → ℝ =>
     (∀ A, (if A=∅ then (1:ℝ) else 0) ≤ f A) ∧ ∃ a : Finset (Fin n) → ℝ, ∀ A, f A = ∑ S ∈ coeff, if S ⊆ A then a S else 0
    let E := fun f : Finset (Fin n) → ℝ => ∑ A : Finset (Fin n), f A * ∏ j, if j ∈ A then p j else 1-p j
    let optimal := ok U ∧ ∀ f, ok f → E U ≤ E f
    let A := fun i => (I i).powersetCard ((I i).card-r i+1)
    (optimal ↔ ∀ i, ∀ S ∈ A i, (∑ j ∈ S, p j) ≤ 1) ∧
    ((optimal ∧ ∀ f, ok f → E f=E U → f=U) ↔ ∀ i, ∀ S ∈ A i, (∑ j ∈ S, p j) < 1)) := by

  classical
  intro n m b p r hp I hr U D ok E optimal A
  have hu : U = Bon.poly (domain b r) (Bon.coeff ∅) := by
    funext x
    exact (Bon.univ_poly b r x).symm
  unfold optimal
  rw [hu]
  have hbase : ok (Bon.poly (domain b r) (Bon.coeff ∅)) :=
    ⟨Bon.base_ok b r hr, Bon.coeff ∅, fun _ => rfl⟩
  have eqv : (ok (Bon.poly (domain b r) (Bon.coeff ∅)) ∧
      ∀ f, ok f → E (Bon.poly (domain b r) (Bon.coeff ∅)) ≤ E f) ↔
      ∀ i, ∀ S ∈ A i, (∑ j ∈ S, p j) ≤ 1 := by
    constructor
    · exact fun h i S hs => (Bon.required b p r hp hr h.2 i S hs).1
    · intro h
      have hw := fun S hs => (Bon.prices b p r hp hr h S hs).1
      exact ⟨hbase, fun f hf => (Bon.sufficient b p r hw f hf).1⟩
  refine ⟨eqv,?_,?_⟩
  · exact fun h i S hs => (Bon.required b p r hp hr h.1.2 i S hs).2 h.2
  · intro h
    have hle := fun i S hs => (h i S hs).le
    have hw := fun S hs => (Bon.prices b p r hp hr hle S hs).1
    have hpos := fun S hs => (Bon.prices b p r hp hr hle S hs).2 h
    exact ⟨eqv.mpr hle,fun f hf => (Bon.sufficient b p r hw f hf).2 hpos⟩
