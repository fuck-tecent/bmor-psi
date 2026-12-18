import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualMasked

/-!
The masked Selberg increment tested against a shorter Selberg weight.
The unit displacement and sieve conventions follow @zhengjieji, Seven
(108bb05fa). Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Filter Finset CMGold NumberField Real
open scoped Classical BigOperators Topology

namespace Twenty
noncomputable section
open WedgeGrid ConeSelection

namespace ConeSelection

def dualMixed (J A : Finset (Ideal O)) (L E I : ℕ) (y x : O) :=
  (if ∀ P ∈ J, x + y ∉ P then 1 else 0) * selMixed A L E I (A.filter fun P => x+y ∈ P)

lemma dualLift_add {m : ℕ} {z : O} {ε δ c C t : ℝ} (q : FiberShell m z ε δ c C t)
    (n : ℕ) (f g : O → ℝ) :
    q.dualLift n (f+g) = q.dualLift n f + q.dualLift n g := by
  funext x
  simp only [dualLift,liftWeights,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split <;> ring

end ConeSelection

namespace DualBudget

variable {m T : ℕ} {θ d κ u : ℝ} {z : O} {ε δ c C : ℝ}
    {A J : Finset (Ideal O)} {L E I H : ℕ}

lemma mixed_split (hp : ∀ P ∈ A, Prime P) (hL : 1 ≤ L) (hle : L ≤ E)
    (hH : H ≤ E*I) (J : Finset (Ideal O)) (y : O) :
    dualMixed J A L E I y =
      dualMasked J A (selPack A H) (selCoef A (selMixed A L E I)) y +
      dualMasked J A (selPack A (E*I) \ selPack A H) (selCoef A (selMixed A L E I)) y := by
  funext x
  rw [dualMixed,selMixed_split hp hL hle I H hH (filter_subset _ _),mul_add]
  rfl

lemma mixed_lower (hp : ∀ P ∈ A, Prime P) (hI : 1 ≤ I) (hL : 1 ≤ L) (hle : L ≤ E)
    (hmin : (T:ℝ)^(d/16) * I ≤ L) (e : Finset (Ideal O)) (he : e ∈ selPack A H)
    (hne : selCoef A (selMixed A L E I) e ≠ 0) :
    (T:ℝ)^(d/16) ≤ ∏ P ∈ e, (P.absNorm:ℝ) := by
  have hh := (selMixed_support hp hL hle (mem_powerset.mp (mem_filter.mp he).1) hne).1
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr hI)
  refine hmin.trans ?_
  exact_mod_cast hh.le

lemma mixed_upper (e : Finset (Ideal O))
    (he : e ∈ selPack A (E*I) \ selPack A (min T (E*I))) :
    (T:ℝ)^(1:ℝ) ≤ ∏ P ∈ e, (P.absNorm:ℝ) := by
  obtain ⟨hu,hv⟩ := mem_sdiff.mp he
  have ht : T < ∏ P ∈ e, P.absNorm := by
    by_contra! ht
    exact hv (mem_filter.mpr ⟨(mem_filter.mp hu).1,le_min ht (mem_filter.mp hu).2⟩)
  rw [Real.rpow_one]
  exact_mod_cast ht.le

lemma mixed_coefficient :
    ∀ᶠ t : ℝ in atTop, ∀ {A : Finset (Ideal O)} {L E I : ℕ},
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, (P.absNorm:ℝ) ≤ (scaleT t:ℝ)^10) →
      1 ≤ L → L ≤ E → 1 ≤ I →
      ∀ e : Finset (Ideal O), e ⊆ A → |selCoef A (selMixed A L E I) e| ≤
        (10 * log (scaleT t:ℝ))^16 * 8^e.card := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp scaleT_atTop
  filter_upwards [((tendsto_log_atTop.comp ht).const_mul_atTop
    (by norm_num : (0:ℝ) < 10)).eventually selEnvelope_moment,scaleT_log]
    with t hh hs A L E I hp hN hL hle hI e he
  have hx : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr hs.1
  have h₁ (P : Ideal O) (hP : P ∈ A) :
      (P.absNorm:ℝ) ≤ exp (10*log (scaleT t:ℝ)) := by
    refine (hN P hP).trans_eq ?_
    rw [show (10:ℝ)=((10:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hx]
  exact (selMixed_coef_bound hp hL hle hI he).trans
    (mul_le_mul_of_nonneg_right (hh A hp h₁ 2) (by positivity))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- Separate the exact conductors at T. The lower part uses a grid chosen
for the small positive gap between the increment and the test level. The
upper part can use the wider CRT box associated with the fixed budget. -/
theorem mixed (h : DualBudget θ 1 κ u) (hd : 0 < d) (_hd' : d ≤ 1)
    (hm : 0 < m) (hz : z ≠ 0) (hδ : 0 < δ)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 < c) (hC : 0 < C) (R M : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t)
      (g : UnitGridChoice q) [Fintype (Γ g.n)] (j : Fin 4)
      {J A : Finset (Ideal O)} {L E I : ℕ},
      (∀ P ∈ J ∪ A, Prime P) → (∀ P ∈ J ∪ A, (P.absNorm:ℝ) ≤ (scaleT t:ℝ)^10) →
      (∀ P ∈ J, (P.absNorm:ℝ) ≤ t^M) → Disjoint J A → Disjoint (J ∪ A) q.selFixed →
      1 ≤ I → (scaleT t:ℝ)^(d/16) * I ≤ L → L ≤ E → (E:ℝ) ≤ (scaleT t:ℝ)^3 →
      ((E*I:ℕ):ℝ)^2 ≤ (scaleT t:ℝ)^(8+u/2) →
      (𝔼 ξ, globalProjection (gridMap g.n) z m (scaleT t)
        (q.dualLift g.n (dualMixed J A L E I (shiftedPosition z q.b₀ j))) θ ξ) * t^R ≤
        q.density * totalMass (q.F g.n) := by
  obtain ⟨κ',u',h'⟩ := exists_of_pos h.pos h.le_one (by positivity : 0 < d/16)
  filter_upwards [h.masked hm hz hδ he he' hc hC (R+1) M,
    h'.masked hm hz hδ he he' hc hC (R+1) M,mixed_coefficient,scaleT_log,
    eventually_ge_atTop (4:ℝ)]
    with t hhi hlo hcoeff hT ht q g inst j J A L E I hp hN hJ hdis hfix hI hmin hle _ hlevel
  let T := scaleT t
  let H := min T (E*I)
  let y := shiftedPosition z q.b₀ j
  have hT₁ : 1 ≤ (T:ℝ) := Nat.one_le_cast.mpr hT.1
  have hL : 1 ≤ L := Nat.one_le_cast (α:=ℝ) |>.mp
    ((one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hT₁ (by positivity : 0 ≤ d/16))
      (Nat.one_le_cast.mpr hI)).trans hmin)
  have hA (P) (hP : P ∈ A) : Prime P := hp P (mem_union_right _ hP)
  have hb := hcoeff hA (fun P hP => hN P (mem_union_right _ hP)) hL hle hI
  have hsmall : (H:ℝ)^2 ≤ (scaleT t:ℝ)^(8+u'/2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg H)
      (Nat.cast_le (α:=ℝ) |>.mpr (show H ≤ T from min_le_left _ _)) 2).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT₁ (by push_cast; linarith only [h'.width])
  have h₁ := hlo q g j hp hN hJ hdis (Subset.rfl : selPack A H ⊆ selPack A H)
    (fun e he => hb e (mem_powerset.mp (mem_filter.mp he).1))
    (mixed_lower hA hI hL hle hmin) hfix hsmall
  have h₂ := hhi q g j hp hN hJ hdis
    (sdiff_subset : selPack A (E*I) \ selPack A H ⊆ selPack A (E*I))
    (fun e he => hb e (mem_powerset.mp (mem_filter.mp (mem_sdiff.mp he).1).1))
    (fun e he _ => mixed_upper e he) hfix hlevel
  rw [mixed_split hA hL hle (show H ≤ E*I from min_le_right _ _) J y,q.dualLift_add]
  exact projection_merge (gridMap g.n) z m T ht rfl h₁ h₂

end DualBudget
end
end Twenty
