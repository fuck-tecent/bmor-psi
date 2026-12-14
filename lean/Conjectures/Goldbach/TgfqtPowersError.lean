import Mathlib

open Polynomial Finset
namespace Conjectures.Goldbach.TgfqtPowersError_aux
variable {K : Type} [Field K]

lemma monics (K : Type) [Field K] [Fintype K] (d : ℕ) :
    ∃ s : Finset K[X], (∀ P, P ∈ s ↔ P.Monic ∧ P.natDegree = d) ∧
      s.card ≤ Fintype.card K ^ d := by
  classical
  let A := {P : K[X] | P.Monic ∧ P.natDegree = d}
  let c := fun P : K[X] => fun i : Fin d => P.coeff i
  have hi : Set.InjOn c A := by
    rintro P ⟨hp,hp'⟩ Q ⟨hq,hq'⟩ he
    ext i
    rcases lt_trichotomy i d with h|h|h
    · exact congrFun he ⟨i,h⟩
    · subst i
      exact (hp' ▸ hp.coeff_natDegree : P.coeff d = 1).trans
        (hq' ▸ hq.coeff_natDegree : Q.coeff d = 1).symm
    rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]
  have hf := Set.Finite.of_finite_image (Set.toFinite _) hi
  refine ⟨hf.toFinset, fun P => hf.mem_toFinset, ?_⟩
  have hc := card_le_card_of_injOn (s := hf.toFinset) (t := univ) c
    (fun P _ => mem_univ _) (hi.mono (fun P hP => hf.mem_toFinset.mp hP))
  simpa [Fintype.card_fun] using hc

noncomputable def weight (f : K[X]) : ℝ := by
  classical
  exact ∑ᶠ P : K[X], if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a
    then (P.natDegree : ℝ) else 0

lemma weight_power (P : K[X]) (hp : P.Monic) (hi : Irreducible P) (a : ℕ) (ha : 0 < a) :
    weight (P ^ a) = P.natDegree := by
  classical
  unfold weight
  rw [finsum_eq_single _ P]
  · exact ite_eq_left ⟨hp, hi, a, ha, rfl⟩
  intro Q hQ
  apply ite_eq_right
  rintro ⟨hq, hj, b, hb, he⟩
  have hd : Q ∣ P ^ a := he.symm ▸ dvd_pow_self Q hb.ne'
  exact hQ (eq_of_monic_of_associated hq hp (hj.associated_of_dvd hi
    (hj.prime.dvd_of_dvd_pow hd)))

lemma weight_irred {P : K[X]} (hp : P.Monic) (hi : Irreducible P) :
    weight P = P.natDegree := by
  simpa using weight_power P hp hi 1 (by decide)

lemma bad_set (K : Type) [Field K] [Fintype K] (n : ℕ) (hn : 0 < n) :
    ∃ B : Finset K[X], B.card ≤ n * Fintype.card K ^ (n/2) ∧
      ∀ f : K[X], f.natDegree = n → 0 ≤ weight f ∧ weight f ≤ n ∧
        (weight f ≠ 0 → ¬ Irreducible f → f ∈ B) := by
  classical
  choose s hs hc using monics K
  let D := range (n/2+1)
  let b := fun d : ℕ => (s d).image (fun P => P ^ (n/d))
  refine ⟨D.biUnion b, ?_, ?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _d ∈ D, Fintype.card K ^ (n/2) := by
        apply sum_le_sum
        intro d hd
        have hd' := mem_range.mp hd
        exact card_image_le.trans ((hc d).trans
          (Nat.pow_le_pow_right (Fintype.card_pos) (by omega)))
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul, show D.card = n/2+1 from card_range _]
        exact Nat.mul_le_mul_right _ (by omega)
  intro f hf
  by_cases h : ∃ P : K[X], P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a
  · obtain ⟨P, hp, hi, a, ha, rfl⟩ := h
    rw [natDegree_pow] at hf
    have hd := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
    rw [weight_power P hp hi a ha]
    refine ⟨by positivity, ?_, ?_⟩
    · exact_mod_cast (show P.natDegree ≤ n from hf ▸ Nat.le_mul_of_pos_left _ ha)
    intro _ hni
    have ha' : 2 ≤ a := by
      by_contra! e
      have : a = 1 := by omega
      exact hni (by simpa [this] using hi)
    have h2 := Nat.mul_le_mul_right P.natDegree ha'
    apply mem_biUnion.mpr
    refine ⟨P.natDegree, mem_range.mpr (by omega), mem_image.mpr ⟨P, (hs _ _).mpr ⟨hp,rfl⟩, ?_⟩⟩
    rw [← hf, Nat.mul_div_cancel _ hd]
  · have hw : weight f = 0 := by
      unfold weight
      exact finsum_eq_zero_of_forall_eq_zero (fun P => ite_eq_right (fun hp => h ⟨P,hp⟩))
    simp [hw]

end Conjectures.Goldbach.TgfqtPowersError_aux

open Conjectures.Goldbach.TgfqtPowersError_aux
set_option maxHeartbeats 1000000 in

theorem Conjectures.Goldbach.TgfqtPowersError : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    |(∑ᶠ f : Polynomial K, if M n f then L f * L (f + h) else 0) - (n:ℝ)^2 * (Set.ncard {f : Polynomial K | M n f ∧ Irreducible f ∧ Irreducible (f + h)} : ℝ)| ≤ 2 * (n:ℝ)^3 * q ^ (n/2 : ℕ)) := by
  classical
  intro K _ _ q M L n h _ hh
  have hn : 0 < n := Nat.zero_le _ |>.trans_lt hh
  obtain ⟨s, hs, _⟩ := monics K n
  obtain ⟨B, hc, hb⟩ := bad_set K n hn
  let W := fun f : K[X] => weight f * weight (f+h)
  let G := s.filter (fun f => Irreducible f ∧ Irreducible (f+h))
  have he : {f : K[X] | M n f ∧ Irreducible f ∧ Irreducible (f+h)} = (G : Set K[X]) := by
    ext f
    simp only [Set.mem_setOf_eq, mem_coe, G, mem_filter, hs, M]
  have hshift (f : K[X]) (hf : f ∈ s) : (f+h).Monic ∧ (f+h).natDegree = n := by
    obtain ⟨hm, hd⟩ := (hs f).mp hf
    have ht : h.natDegree < f.natDegree := hd.symm ▸ hh
    exact ⟨hm.add_of_left (degree_lt_degree ht),
      (natDegree_add_eq_left_of_natDegree_lt ht).trans hd⟩
  have hsum : (∑ᶠ f : K[X], if M n f then L f * L (f+h) else 0) = ∑ f ∈ s, W f := by
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    · refine sum_congr rfl (fun f hf => ?_)
      exact ite_eq_left (show M n f from (hs f).mp hf)
    intro f hf
    apply (hs f).mpr
    by_contra hnot
    exact hf (ite_eq_right (show ¬ M n f from hnot))
  have hg : (n : ℝ)^2 * G.card = ∑ f ∈ G, W f := by
    calc
      _ = ∑ _f ∈ G, (n : ℝ)^2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ = _ := by
        refine sum_congr rfl ?_
        intro f hf
        obtain ⟨hf, hi, hj⟩ := mem_filter.mp hf
        obtain ⟨hm, hd⟩ := (hs f).mp hf
        obtain ⟨hm', hd'⟩ := hshift f hf
        dsimp only [W]
        rw [weight_irred hm hi, weight_irred hm' hj, hd, hd', pow_two]
  rw [hsum, he, Set.ncard_coe_finset, hg, ← sum_sdiff_eq_sub (show G ⊆ s from filter_subset _ _)]
  let T := (s \ G).filter (fun f => W f ≠ 0)
  have hsub : T ⊆ B ∪ B.image (fun f => f - h) := by
    intro f hf
    obtain ⟨hf, hw⟩ := mem_filter.mp hf
    obtain ⟨hf, hng⟩ := mem_sdiff.mp hf
    obtain ⟨hw₁, hw₂⟩ := mul_ne_zero_iff.mp hw
    apply mem_union.mpr
    by_cases hi : Irreducible f
    · right
      have hj : ¬ Irreducible (f+h) := fun hj => hng (mem_filter.mpr ⟨hf,hi,hj⟩)
      exact mem_image.mpr ⟨f+h, (hb _ (hshift f hf).2).2.2 hw₂ hj, add_sub_cancel_right _ _⟩
    · exact Or.inl ((hb _ ((hs f).mp hf).2).2.2 hw₁ hi)
  have ht : T.card ≤ 2 * (n * Fintype.card K ^ (n/2)) := by
    rw [two_mul]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add hc (card_image_le.trans hc)))
  have ht' : (T.card : ℝ) ≤ 2 * (n * q ^ (n/2)) := by
    unfold q
    exact_mod_cast ht
  have hw (f : K[X]) (hf : f ∈ T) : 0 ≤ W f ∧ W f ≤ (n : ℝ)^2 := by
    have hf' := (mem_sdiff.mp (mem_filter.mp hf).1).1
    obtain ⟨ha, ha', _⟩ := hb f ((hs f).mp hf').2
    obtain ⟨hb, hb', _⟩ := hb (f+h) (hshift f hf').2
    rw [pow_two]
    exact ⟨mul_nonneg ha hb, mul_le_mul ha' hb' hb (by positivity)⟩
  rw [← sum_filter_ne_zero, abs_of_nonneg (sum_nonneg (fun f hf => (hw f hf).1))]
  refine (sum_le_card_nsmul T W ((n : ℝ)^2) (fun f hf => (hw f hf).2)).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ht' (sq_nonneg (n : ℝ))).trans_eq (by ring)
