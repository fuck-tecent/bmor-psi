import Conjectures.Goldbach.Anon03Single.AsSub
import Conjectures.Goldbach.Anon03Single.AsPadScalar

open Finset
noncomputable section
namespace ASingle

variable {k : ℕ}

-- Normalization adapted from ChowlaTypicalLiouvilleCancellation, build_pool_data_of_3k (Apache-2.0).
private lemma realize_pool (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / p)
    (hV : ∀ i, (1 / 4 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (S : Fin k → Finset ℕ) (hs : ∀ i, S i ⊆ P.pool i)
    (hm : ∀ i, (1 / 8 : ℝ) ≤ ∑ p ∈ S i, (1 : ℝ) / p) :
    ∃ Q : GoldbachQuasiRh.PrimePoolData k, SubPool Q P ∧ Q.pool = S := by
  let V (i : Fin k) : ℝ := ∑ p ∈ S i, (1 : ℝ) / p
  have hv (i : Fin k) : 0 < V i := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (hm i)
  have hmass (i : Fin k) : ∑ p ∈ S i, (1 : ℝ) / (V i * ((p : ℝ) + 1)) ≤ 1 := by
    calc ∑ p ∈ S i, (1 : ℝ) / (V i * ((p : ℝ) + 1))
        ≤ ∑ p ∈ S i, (1 : ℝ) / (V i * (p : ℝ)) := by
          refine sum_le_sum fun p hp => ?_
          have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (P.prime_mem i p (hs i hp)).pos
          exact one_div_le_one_div_of_le (mul_pos (hv i) hp')
            (mul_le_mul_of_nonneg_left (by linarith) (hv i).le)
      _ = (1 / V i) * V i := by
          conv_rhs => arg 2; unfold V
          rw [mul_sum]
          exact sum_congr rfl fun p _ => by ring
      _ = 1 := by field_simp [(hv i).ne']
  let Q : GoldbachQuasiRh.PrimePoolData k :=
    { pool := S
      V := V
      prime_mem := fun i p hp => P.prime_mem i p (hs i hp)
      disjoint_pools := fun i j hij => disjoint_left.mpr fun _ hi hj =>
        disjoint_left.mp (P.disjoint_pools i j hij) (hs i hi) (hs j hj)
      V_pos := hv
      V_mass_le_one := hmass }
  refine ⟨Q, ⟨hs, fun _ => rfl, fun i => ⟨hm i, ?_⟩⟩, rfl⟩
  refine le_trans ?_ (hV i).2
  rw [hV_eq]
  exact sum_le_sum_of_subset_of_nonneg (hs i) fun _ _ _ => by positivity

private lemma twist_of_tuple (P : GoldbachQuasiRh.PrimePoolData k)
    (σ : ℕ → ℂ) (f : Fin k → ℕ) (hf : f ∈ Fintype.piFinset P.pool) :
    twist σ (∏ i, f i) = ∏ i, σ (f i) := by
  have hm := Fintype.mem_piFinset.mp hf
  have hinj : Set.InjOn f (↑(univ : Finset (Fin k)) : Set (Fin k)) := by
    intro i _ j _ heq
    by_contra hne
    exact disjoint_left.mp (P.disjoint_pools i j hne) (hm i) (heq.symm ▸ hm j)
  have hp : ∀ p ∈ univ.image f, Nat.Prime p := by
    intro p h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact P.prime_mem i _ (hm i)
  have hprod : ∏ p ∈ univ.image f, p = ∏ i, f i := prod_image hinj
  unfold twist
  rw [← hprod, Nat.primeFactors_prod hp, prod_image hinj]

private lemma pad_aux (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / p)
    (hV : ∀ i, (1 / 4 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (σ R : ℕ → ℂ) (hσ : ∀ p, ‖σ p‖ ≤ 1) (B : ℝ)
    (hB : ∀ Q, SubPool Q P → ‖∑ a ∈ ChowlaMinor.prodSet Q, R a‖ ≤ B)
    (J : Finset (Fin k)) (S : Fin k → Finset ℕ) (hs : ∀ i, S i ⊆ P.pool i)
    (hm : ∀ i, (1 / 8 : ℝ) ≤ ∑ p ∈ S i, (1 : ℝ) / p)
    (hfix : ∀ i ∈ J, S i = P.pool i) :
    ‖∑ f ∈ Fintype.piFinset S, (∏ i ∈ J, σ (f i)) * R (∏ i, f i)‖ ≤ 8 ^ J.card * B := by
  induction J using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨Q, hQ, rfl⟩ := realize_pool P hV_eq hV S hs hm
    have h := hB Q hQ
    unfold ChowlaMinor.prodSet at h
    rw [sum_image (ChowlaMajor.prodSet_injOn Q)] at h
    simpa using h
  | @insert i J hi ih =>
    let F (f : Fin k → ℕ) := (∏ j ∈ J, σ (f j)) * R (∏ j, f j)
    let r (p : ℕ) := ∑ f ∈ Fintype.piFinset S with f i = p, F f
    have hd : (1 / 4 : ℝ) ≤ ∑ p ∈ S i, (1 : ℝ) / p := by
      rw [hfix i (mem_insert_self i J), ← hV_eq]
      exact (hV i).1
    have hstep : ∀ t ⊆ S i, (1 / 8 : ℝ) ≤ ∑ p ∈ t, (1 : ℝ) / p →
        ‖∑ p ∈ t, r p‖ ≤ 8 ^ J.card * B := by
      intro t ht hmass
      unfold r
      rw [sum_fiberwise_eq_sum_filter (Fintype.piFinset S) t (fun f => f i) F,
        ← Fintype.piFinset_update_eq_filter_piFinset_mem S i ht]
      refine ih (Function.update S i t) ?_ ?_ ?_
      · intro j
        by_cases hj : j = i
        · subst j; rw [Function.update_self]; exact ht.trans (hs i)
        rw [Function.update_of_ne hj]; exact hs j
      · intro j
        by_cases hj : j = i
        · subst j; rw [Function.update_self]; exact hmass
        rw [Function.update_of_ne hj]; exact hm j
      · intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact hfix j (mem_insert_of_mem hj)
    have hf : ∀ f ∈ Fintype.piFinset S, f i ∈ S i := fun _ h => Fintype.mem_piFinset.mp h i
    calc
      _ = ‖∑ p ∈ S i, σ p * r p‖ := by
        congr 1
        rw [← sum_fiberwise_of_maps_to (g := fun f => f i) hf]
        refine sum_congr rfl fun p _ => ?_
        unfold r
        rw [mul_sum]
        refine sum_congr rfl fun f h => ?_
        rw [prod_insert hi, (mem_filter.mp h).2, mul_assoc]
      _ ≤ 8 * (8 ^ J.card * B) := pad_scalar (S i) σ r hσ _ hd hstep
      _ = _ := by rw [card_insert_of_notMem hi, pow_succ']; ring

lemma pad {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / p)
    (hV : ∀ i, (1 / 4 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (σ R : ℕ → ℂ) (hσ : ∀ p, ‖σ p‖ ≤ 1) (B : ℝ)
    (hB : ∀ Q, SubPool Q P → ‖∑ a ∈ ChowlaMinor.prodSet Q, R a‖ ≤ B) :
    ‖∑ a ∈ ChowlaMinor.prodSet P, twist σ a * R a‖ ≤ 8^k * B := by
  unfold ChowlaMinor.prodSet
  rw [sum_image (ChowlaMajor.prodSet_injOn P)]
  have hm (i : Fin k) : (1 / 8 : ℝ) ≤ ∑ p ∈ P.pool i, (1 : ℝ) / p := by
    rw [← hV_eq]; linarith [(hV i).1]
  have h := pad_aux P hV_eq hV σ R hσ B hB univ P.pool (fun _ => Subset.rfl) hm (fun _ _ => rfl)
  rw [card_univ, Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact sum_congr rfl fun f hf => by rw [twist_of_tuple P σ f hf]

end ASingle
end
