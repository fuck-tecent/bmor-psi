import Mathlib

open Polynomial UniqueFactorizationMonoid

namespace Conjectures.Goldbach.TgfqtMobius_aux

theorem cancel {α : Type} [DecidableEq α] (S : Finset α) (w : α → ℝ) :
    (∑ᶠ p, if S = {p} then w p else 0) =
    -(∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∑ p ∈ T, w p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp _ =>
    rw [finsum_eq_single _ p, Finset.sum_powerset_insert hp, ← Finset.sum_add_distrib]
    · have he : insert p s = ({p} : Finset α) ↔ s = ∅ := by
        constructor
        · intro h
          simpa [hp] using congrArg Finset.card h
        · rintro rfl
          rfl
      simp only [he]
      have hs : (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card) = if s = ∅ then 1 else 0 := by
        exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := s))
      calc
        _ = -((∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card) * -w p) := by
          rw [hs]
          split <;> simp
        _ = _ := by
          rw [Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro T hT
          have ht : p ∉ T := fun h => hp (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem ht, Finset.sum_insert ht, pow_succ]
          ring
    · intro x hx
      apply ite_eq_right
      intro h
      have hm : p ∈ ({x} : Finset α) := h ▸ Finset.mem_insert_self p s
      exact hx (Finset.mem_singleton.mp hm).symm

end Conjectures.Goldbach.TgfqtMobius_aux

theorem Conjectures.Goldbach.TgfqtMobius : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    let mu := fun (f : Polynomial K) => if Squarefree f then (-1 : ℝ) ^ Set.ncard {P : Polynomial K | P.Monic ∧ Irreducible P ∧ P ∣ f} else 0
    ∀ f : Polynomial K, f.Monic → L f = -(∑ᶠ C : Polynomial K, if C.Monic ∧ C ∣ f then mu C * C.natDegree else 0)) := by
  classical
  intro K _ _ q L mu f hf
  let S := (normalizedFactors f).toFinset
  have mem (P : Polynomial K) : P ∈ S ↔ Irreducible P ∧ P.Monic ∧ P ∣ f :=
    Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hf.ne_zero)
  have prodF : (normalizedFactors f).prod = f :=
    (prod_normalizedFactors_eq hf.ne_zero).trans hf.normalize_eq_self
  have power (P : Polynomial K) :
      (P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P^a) ↔ S = {P} := by
    constructor
    · rintro ⟨hm, hi, a, ha, he⟩
      unfold S
      rw [he, normalizedFactors_of_irreducible_pow hi, hm.normalize_eq_self,
        Multiset.toFinset_replicate, ite_eq_right ha.ne']
    · intro hs
      have hP := (mem P).mp (by rw [hs]; exact Finset.mem_singleton_self _)
      have hr : normalizedFactors f = Multiset.replicate (normalizedFactors f).card P := by
        apply Multiset.eq_replicate_of_mem
        intro Q hQ
        have ht : Q ∈ S := Multiset.mem_toFinset.mpr hQ
        rwa [hs, Finset.mem_singleton] at ht
      have hn := ((Multiset.toFinset_eq_singleton_iff _ _).mp hs).1
      refine ⟨hP.2.1, hP.1, _, Nat.pos_of_ne_zero hn, prodF.symm.trans ?_⟩
      exact (congrArg Multiset.prod hr).trans (Multiset.prod_replicate _ _)
  have lhs : L f = ∑ᶠ P, if S = {P} then (P.natDegree : ℝ) else 0 := by
    unfold L
    simp only [power]
  rw [lhs, Conjectures.Goldbach.TgfqtMobius_aux.cancel]
  congr 1
  let D := fun T : Finset (Polynomial K) => ∏ P ∈ T, P
  have eqD (T) : D T = T.val.prod := by
    simp only [D, Finset.prod_eq_multiset_prod, Multiset.map_id']
  have fac (T) (hT : T ∈ S.powerset) : normalizedFactors (D T) = T.val := by
    have h (P) (hp : P ∈ T) := (mem P).mp (Finset.mem_powerset.mp hT hp)
    rw [eqD, normalizedFactors_prod_eq _ (fun P hp => (h P hp).1)]
    exact (Multiset.map_congr rfl (fun P hp => (h P hp).2.1.normalize_eq_self)).trans
      (Multiset.map_id' _)
  have inj : Set.InjOn D ↑S.powerset := by
    intro T hT U hU he
    apply Finset.val_inj.mp
    rw [← fac T hT, ← fac U hU, he]
  symm
  rw [finsum_eq_sum_of_support_subset _ (s := S.powerset.image D), Finset.sum_image inj]
  · apply Finset.sum_congr rfl
    intro T hT
    have h (P) (hp : P ∈ T) := (mem P).mp (Finset.mem_powerset.mp hT hp)
    have hm : (D T).Monic := monic_prod_of_monic T _ (fun P hp => (h P hp).2.1)
    have hd : D T ∣ f := by
      rw [dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero hf.ne_zero, fac T hT,
        Multiset.le_iff_subset T.nodup]
      exact fun P hp => Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hT hp)
    have hs : Squarefree (D T) := by
      rw [squarefree_iff_nodup_normalizedFactors hm.ne_zero, fac T hT]
      exact T.nodup
    have he : {P : Polynomial K | P.Monic ∧ Irreducible P ∧ P ∣ D T} = ↑T := by
      ext P
      simp only [Set.mem_setOf_eq, Finset.mem_coe]
      have hi := Polynomial.mem_normalizedFactors_iff (p := P) hm.ne_zero
      rw [fac T hT] at hi
      exact (and_left_comm.trans hi.symm)
    have deg : (D T).natDegree = ∑ P ∈ T, P.natDegree :=
      natDegree_prod_of_monic T _ (fun P hp => (h P hp).2.1)
    rw [ite_eq_left (show (D T).Monic ∧ D T ∣ f from ⟨hm, hd⟩)]
    unfold mu
    rw [ite_eq_left hs, he, Set.ncard_coe_finset, deg, Nat.cast_sum]
  · intro C hC
    have hc : C.Monic ∧ C ∣ f := by
      by_contra ht
      exact hC (ite_eq_right ht)
    have hs : Squarefree C := by
      by_contra ht
      apply hC
      simp [mu, ht]
    have nd := (squarefree_iff_nodup_normalizedFactors hc.1.ne_zero).mp hs
    refine Finset.mem_image.mpr ⟨(normalizedFactors C).toFinset, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro P hp
      exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le
        ((dvd_iff_normalizedFactors_le_normalizedFactors hc.1.ne_zero hf.ne_zero).mp hc.2)
        (Multiset.mem_toFinset.mp hp))
    · rw [eqD, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nd,
        prod_normalizedFactors_eq hc.1.ne_zero, hc.1.normalize_eq_self]
