import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.StableCount
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.FiberGrid

/- Adapted from @zhengjieji, Parts 12, 13, 17 and 28 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   A direct sieve for individual residues avoids a finite-index
   hypothesis on the two distinguished units of conductor 20. -/

open NumberField CMGold Finset Filter
open scoped Classical BigOperators Topology
open Seven (oneDegreePrimes mem_oneDegreePrimes oneDegreeBand mem_oneDegreeBand prime_of_prime_norm)

noncomputable section
namespace Twenty
namespace RayBound

lemma shell_log_bound {T : ℕ} (ht : 8 ≤ T) :
    Real.log (shellX T : ℝ) ≤ 16 * Real.log T := by
  have hn : (8:ℝ) ≤ T := by exact_mod_cast ht
  have ht' : 0 < (T:ℝ) := by linarith only [hn]
  rw [shellX,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Real.log_pow,Nat.cast_ofNat,
    Real.log_mul (by norm_num) ht'.ne']
  linarith only [Real.log_le_log (by norm_num) hn]

lemma large_norm {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ C : ℝ, ∀ x : O, ConeBalanced c C (8 * (T:ℝ)) x → T < nrm x := by
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1 / (8*c)^8))] with T ht h
  intro C x hb
  have hT : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hl := nrm_lower_of_le_emb (by positivity : 0 ≤ c * (8 * (T:ℝ))) (fun v => (hb.2 v).1)
  rw [deg_eq, cone_degree, show c * (8 * (T:ℝ)) = (8*c) * T by ring, mul_pow] at hl
  apply (Nat.cast_lt (α:=ℝ)).mp
  calc
    _ = 1 * (T:ℝ) := (one_mul _).symm
    _ < (T * (8*c)^8) * T := mul_lt_mul_of_pos_right
      ((div_lt_iff₀ (by positivity : 0 < (8*c)^8)).mp h) (zero_lt_one.trans_le hT)
    _ = (8*c)^8 * T^2 := by ring
    _ ≤ (8*c)^8 * T^8 := by gcongr; norm_num
    _ ≤ _ := hl

set_option maxHeartbeats 600000 in
lemma single_residue {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℕ in atTop,
    ∀ (d : O), d ≠ 0 → nrm d ≤ T →
    ∀ (y : QMod d) (s : Finset O) (x : O → O), Set.InjOn x (↑s : Set O) →
    (∀ i ∈ s, ConeBalanced c C (8 * (T:ℝ)) (x i)) →
    (∀ i ∈ s, Prime (x i)) → (∀ i ∈ s, qModMk d (x i) = y) →
    (qTotient d : ℝ) * Real.log (shellX T : ℝ) * s.card ≤ A * shellX T := by
  obtain ⟨a,R₀,hb⟩ := Fourth.exists_budget
  obtain ⟨D,hD,hdens⟩ := density R₀
  have ha := hb.pos
  have h₀ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : 1 ≤ 4 * (a:ℝ) := by linarith only [h₀]
  have h₂ : 0 < 4 * (a:ℝ) := by positivity
  let r (T : ℕ) := Real.log T / (4 * a)
  have hr : Tendsto r atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const h₂
  refine ⟨(16*C+19)^8 * 2 * D * (16*(4*a)),by positivity,?_⟩
  filter_upwards [uniform_eventually, large_norm hc, eventually_ge_atTop 8, hr.eventually hdens,
    hr.eventually (eventually_ge_atTop 1), tendsto_natCast_atTop_atTop.eventually
      (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a:ℝ) zero_lt_one)]
    with T hu hlarge ht hq hR hpow
  intro d hd hn y s x hi hbal hp hy
  have hT : 0 < T := by omega
  let R := r T
  have he : 4*a*R = Real.log T := by unfold R r; field_simp
  have hrl : R ≤ Real.log T := by
    rw [← he]; exact le_mul_of_one_le_left (zero_le_one.trans hR) h₁
  rw [Real.rpow_natCast,Real.rpow_one] at hpow
  have hpow' := (pow_le_pow_left₀ (zero_le_one.trans hR) hrl a).trans hpow
  have hexp : Real.exp R ≤ T := by
    exact (Real.exp_le_exp.mpr hrl).trans_eq (Real.exp_log (Nat.cast_pos.mpr hT))
  have hnm (i) (h : i ∈ s) : Real.exp R < nrm (x i) :=
    hexp.trans_lt (Nat.cast_lt.mpr (hlarge C _ (hbal i h)))
  have hcount := count_bound hb hR he.le hpow' hT hu hd hn y s x hi hbal hp hnm hy
  have hlog : Real.log (shellX T : ℝ) ≤ 16 * (4 * a) * R := by
    rw [mul_assoc,he]
    exact shell_log_bound ht
  let A := band R₀ R d
  have hA : 0 < primeDensity A := primeDensity_pos fun _ h => band_prime h
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hnd : (0:ℝ) < nrm d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd))
  apply le_of_mul_le_mul_right _ hnd
  calc
    _ ≤ (qTotient d : ℝ) * (16 * (4*a) * R) * s.card * nrm d := by gcongr
    _ = (qTotient d : ℝ) * (16 * (4*a) * R) * (s.card * (nrm d:ℝ)) := by ring
    _ ≤ (qTotient d : ℝ) * (16 * (4*a) * R) *
        (((centers T C).card:ℝ) * (2 * primeDensity A)) := by
      exact mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ (qTotient d : ℝ) * (16 * (4*a) * R) *
        ((16*C+19)^8 * shellX T * (2 * primeDensity A)) := by
      gcongr
      exact centers_card hC hT
    _ = (16*C+19)^8 * 2 * (qTotient d * primeDensity A * R) * (16*(4*a)) * shellX T := by ring
    _ ≤ (16*C+19)^8 * 2 * (D * nrm d) * (16*(4*a)) * shellX T := by
      gcongr _ * _ * ?_ * _ * _
      exact hq d hd
    _ = _ := by ring

end RayBound

theorem ray_balanced_uniform {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℕ in atTop,
    ∀ (d : O), d ≠ 0 → nrm d ≤ T →
    ∀ [Fintype (QMod d)ˣ] (D : Set (QMod d)), (∀ a ∈ D, IsUnit a) →
    ∀ (s : Finset O) (x : O → O), Set.InjOn x (↑s : Set O) →
    (∀ i ∈ s, ConeBalanced c C (8 * (T:ℝ)) (x i)) →
    (∀ i ∈ s, Prime (x i)) → (∀ i ∈ s, qModMk d (x i) ∈ D) →
    (qTotient d : ℝ) * Real.log (shellX T : ℝ) * s.card ≤
      A * shellX T * (rayVolume D : ℝ) := by
  obtain ⟨A,hA,h⟩ := RayBound.single_residue hc hC
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with T hu
  intro d hd hn _ D hD s x hi hbal hp hy
  let Y := univ.filter (fun y : (QMod d)ˣ => (y:QMod d) ∈ D)
  let u (i : O) : (QMod d)ˣ := if h : IsUnit (qModMk d (x i)) then h.unit else 1
  have he (i) (h : i ∈ s) : (u i:QMod d) = qModMk d (x i) := by
    unfold u
    rw [dite_eq_left (hD _ (hy i h))]
    rfl
  have hmem (i) (h : i ∈ s) : u i ∈ Y := mem_filter.mpr ⟨mem_univ _,(he i h).symm ▸ hy i h⟩
  let b := (qTotient d:ℝ) * Real.log (shellX T : ℝ)
  calc
    _ = ∑ _i ∈ s, b := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ = ∑ y ∈ Y, ∑ i ∈ s with u i = y, b := (sum_fiberwise_of_maps_to hmem _).symm
    _ ≤ ∑ _y ∈ Y, A * shellX T := by
      apply sum_le_sum
      intro y _
      rw [sum_const,nsmul_eq_mul,mul_comm]
      refine hu d hd hn y _ x (hi.mono (filter_subset _ _))
        (fun i h => hbal i (mem_filter.mp h).1) (fun i h => hp i (mem_filter.mp h).1) ?_
      intro i h
      exact (he i (mem_filter.mp h).1).symm.trans (congrArg Units.val (mem_filter.mp h).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]; rfl

namespace ConeSelection

theorem stableBound_eventually {m : ℕ} {z : O} {ε δ c C : ℝ}
    (_hm : 0 < m) (_hz : z ≠ 0) (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ W : ℝ, 0 < W ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (q : ConeSelection m z ε δ c C T (gridSide δ T) (shellSplit m z T))
        (n : ℕ) [Fintype (Γ n)], q.stableBound n W := by
  obtain ⟨A,hA,h⟩ := ray_balanced_uniform hc hC
  have hzeta := dedekindZeta_residue_pos K
  let W := A * (2/δ)^8 * dedekindZeta_residue K
  refine ⟨W, by unfold W; positivity, ?_⟩
  filter_upwards [h, hits_on_ray_eventually (m:=m) (z:=z) (ε:=ε) (δ:=δ) (C:=C) hc,
    gridSide_bounds hd, eventually_gt_atTop 0, shellBudget_small zero_lt_one] with T hu hr hh ht hsml
  intro q n _
  refine ⟨hr _ _ q, ?_⟩
  intro _ _ i D hD _
  let b := shiftedPosition z q.b₀ i
  let s := (q.hits i).filter fun x => qModMk q.modulus (x+b) ∈ D
  have hs : s ⊆ q.hits i := Finset.filter_subset _ _
  have hn : nrm q.modulus ≤ T := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [modulus,coneLevel_norm]
    exact (Nat.cast_le.mpr (splitCost_mono q.hS q.hD)).trans (q.hbudget.trans (by simpa using hsml))
  have hb := hu _ q.hd hn D hD s (fun x => x+b)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun x hx => q.hits_balanced i x (hs hx))
    (fun x hx => q.hits_prime i x (hs hx))
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hshell := q.shell_le_mass he he' hd hh.2.1 n
  rw [q.ray_cost] at hb
  let price := coneCost (frozenLevel m) q.D (shellX T)
  have hp : 0 < price := pos_of_mul_pos_right (q.price_pos ht) hzeta.le
  apply le_of_mul_le_mul_left _ (show 0 < price * (Fintype.card (HalfRing q.D)ˣ : ℝ) by positivity)
  refine hb.trans ?_
  calc
    _ ≤ A * ((2/δ)^8 * q.price * totalMass (q.F n)) * (rayVolume D : ℝ) := by gcongr
    _ = _ := by
      have hcard : (Fintype.card (HalfRing q.D)ˣ : ℝ) ≠ 0 := by positivity
      unfold W price ConeSelection.price
      field_simp


end ConeSelection
end Twenty
end
