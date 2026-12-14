import Conjectures.Goldbach.GuthKatz2015ErdosDistinctDistancesPlane.Geometry
import Conjectures.Goldbach.GuthKatz2015ErdosDistinctDistancesPlane.Topology

/- Adapted from Left to Solve / Open Math Agents, Erdős 89, revision
b38eef37cc9a42ab116be45297d124ccd0ab0096, under Apache 2.0.
https://github.com/lefttosolve2/open-math-agents/blob/b38eef37cc9a42ab116be45297d124ccd0ab0096/proofs/Erdos89.erdos_89.variants.n_dvd_log_n.lean
Changes for this version include module boundaries, compatibility with 4.36.0
and a bound on the distances of each individual finite set. -/

theorem OMA.odd_zero (m : ℕ) : OddZero m := by
  intro F hf ho
  obtain ⟨x,hx,hzero⟩ := borsukUlam_pi (Nat.lt_succ_self m) F hf.continuousOn ho
  refine ⟨x,?_,hzero⟩
  rintro rfl
  simp at hx

/- The source commit for the incidence and partitioning proof is by Ali Uyar.
The reduction credits @marcusbuffett. Mario Ullrich provided the topological
proof used here. The uniform coordinate estimate below specializes their work
to nonzero squared distances, including finite cardinalities below the threshold. -/
open Filter Finset
open scoped Classical

namespace OMA

private noncomputable def coord (p : ℝ × ℝ) : Point := !₂[p.1,p.2]

private theorem coord_inj : Function.Injective coord := by
  intro p q hpq
  exact Prod.ext (congrArg (fun x : Point => x 0) hpq) (congrArg (fun x : Point => x 1) hpq)

private noncomputable def sqDistances (P : Finset (ℝ × ℝ)) : Finset ℝ := by
  classical
  exact P.offDiag.image (fun pq => (pq.1.1-pq.2.1)^2 + (pq.1.2-pq.2.2)^2)

private theorem card_distances_le (P : Finset (ℝ × ℝ)) :
    distinctDistances (P.image coord) ≤ (sqDistances P).card := by
  classical
  unfold distinctDistances distanceSet
  apply card_le_card_of_injOn (fun r : ℝ => r^2)
  · intro r hr
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hr
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hab
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,fun h => hn (congrArg coord h)⟩,?_⟩
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    rfl
  · intro r hr s hs he
    obtain ⟨⟨a,b⟩, _, rfl⟩ := mem_image.mp hr
    obtain ⟨⟨u,v⟩, _, rfl⟩ := mem_image.mp hs
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp he

theorem uniform_coordinates (h : PlaneBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
      c * (P.card : ℝ) / Real.log P.card ≤ ((sqDistances P).card : ℝ) := by
  classical
  obtain ⟨K,hK,hlarge⟩ := h
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 hlarge
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let c : ℝ := min K⁻¹ (Real.log 2 / ((M : ℝ) + 1))
  refine ⟨c, lt_min (inv_pos.mpr hK) (div_pos h2 hden), ?_⟩
  intro P hp
  have hp' : (2 : ℝ) ≤ P.card := by exact_mod_cast hp
  have hlog : 0 < Real.log (P.card : ℝ) := Real.log_pos (by linarith)
  by_cases hn : M ≤ P.card
  · have hk := hM P.card hn (P.image coord) (card_image_of_injective _ coord_inj)
    have hcard : (distinctDistances (P.image coord) : ℝ) ≤ ((sqDistances P).card : ℝ) :=
      Nat.cast_le.mpr (card_distances_le P)
    calc
      c * (P.card : ℝ) / Real.log P.card = c * ((P.card : ℝ) / Real.log P.card) := mul_div_assoc ..
      _ ≤ K⁻¹ * ((P.card : ℝ) / Real.log P.card) :=
        mul_le_mul_of_nonneg_right (min_le_left ..) (div_nonneg (Nat.cast_nonneg _) hlog.le)
      _ ≤ K⁻¹ * (K * (distinctDistances (P.image coord) : ℝ)) :=
        mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hK.le)
      _ = (distinctDistances (P.image coord) : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
      _ ≤ _ := hcard
  · obtain ⟨p,ha,q,hb,hne⟩ := one_lt_card.mp hp
    have hpq : (p,q) ∈ P.offDiag := mem_offDiag.mpr ⟨ha,hb,hne⟩
    have hne' : (sqDistances P).Nonempty :=
      ⟨_, mem_image_of_mem _ hpq⟩
    have hcard : (1 : ℝ) ≤ (sqDistances P).card := by exact_mod_cast card_pos.mpr hne'
    have hnm : (P.card : ℝ) ≤ (M : ℝ) + 1 := by
      have : P.card ≤ M := by omega
      have hle : (P.card : ℝ) ≤ M := by exact_mod_cast this
      linarith
    apply le_trans _ hcard
    apply (div_le_iff₀ hlog).mpr
    rw [one_mul]
    calc
      c * (P.card : ℝ) ≤ (Real.log 2 / ((M : ℝ)+1)) * ((M : ℝ)+1) :=
        mul_le_mul (min_le_right ..) hnm (Nat.cast_nonneg _) (div_nonneg h2.le hden.le)
      _ = Real.log 2 := div_mul_cancel₀ _ hden.ne'
      _ ≤ _ := Real.log_le_log (by norm_num) hp'

end OMA

theorem Conjectures.Goldbach.GuthKatz2015ErdosDistinctDistancesPlane : (letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧
  ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
    c * (P.card : ℝ) / Real.log (P.card : ℝ) ≤
      ((P.offDiag.image (fun pq => (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2)).card : ℝ)) := by
  classical
  exact OMA.uniform_coordinates (OMA.solution_of_borsuk_ulam OMA.odd_zero)
