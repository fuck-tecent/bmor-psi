import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualProjection
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.BrunCell

/-!
Small-prime restrictions for the conductor-twenty dual test.
The Selberg weights and Fourier normalization follow @zhengjieji's Seven
(108bb05fa). Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Filter Finset CMGold NumberField Real Seven
open scoped Classical BigOperators Topology

namespace Twenty
noncomputable section
open Twenty.WedgeGrid Twenty.ConeSelection

namespace DualBudget

variable {m T : ℕ} {θ r κ u : ℝ} {z : O} {ε δ c C : ℝ}
    {A J : Finset (Ideal O)} {S : Finset (Finset (Ideal O))} {b : Finset (Ideal O) → ℝ}

lemma brun_support_min (hp : ∀ P ∈ J ∪ A, Prime P) (hdis : Disjoint J A)
    (hS : S ⊆ A.powerset) {L : ℝ} (hmin : ∀ e ∈ S, b e ≠ 0 → L ≤ ∏ P ∈ e, (P.absNorm:ℝ))
    (k : ℕ) (e) (he : e ∈ brunSupport J k S) (hne : brunCoeff J A b e ≠ 0) :
    L ≤ ∏ P ∈ e, (P.absNorm:ℝ) := by
  have hx : e ∩ A ∈ S := by
    obtain ⟨⟨d,f⟩,h,rfl⟩ := mem_image.mp he
    obtain ⟨hd,hf⟩ := mem_product.mp h
    have hd' := mem_powerset.mp (mem_filter.mp hd).1
    have hf' := mem_powerset.mp (hS hf)
    have heq : (d ∪ f) ∩ A = f := by
      ext P
      rw [mem_inter,mem_union]
      exact ⟨fun ⟨hP,hA⟩ => hP.resolve_left (fun h =>
        disjoint_left.mp hdis (hd' h) hA),fun h => ⟨Or.inr h,hf' h⟩⟩
    rwa [heq]
  have hy : b (e ∩ A) ≠ 0 := fun h' => hne (by rw [brunCoeff,h',mul_zero])
  refine (hmin _ hx hy).trans (prod_le_prod_of_subset_of_one_le₀ inter_subset_left
    (fun _ _ => by positivity) ?_)
  intro P hP _
  exact Nat.one_le_cast.mpr (absNorm_pos
    (hp P (mem_powerset.mp (brunSupport_subset hS J k he) hP)).ne_zero)

lemma brun_level (h : DualBudget θ r κ u) (M : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ H : ℕ, (H:ℝ)^2 ≤ (scaleT t:ℝ)^(8+u/2) →
      (((⌊t^M⌋₊ ^ ⌊t⌋₊ * H:ℕ):ℝ)^2) ≤ (scaleT t:ℝ)^(8+u) := by
  let w : Margin := ⟨u/8,by linarith only [h.width],by linarith only [h.width_le]⟩
  filter_upwards [w.powers M,scaleT_log,eventually_gt_atTop (0:ℝ)] with t hp hT ht H hH
  have hx : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr hT.1
  have hb : (⌊t^M⌋₊:ℝ)^⌊t⌋₊ ≤ (scaleT t:ℝ)^(u/4) := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _).trans
      (hp.trans ?_)
    rw [rpow_def_of_pos hx,exp_le_exp]
    change u/8*t^100 ≤ log (scaleT t:ℝ)*(u/4)
    linarith only [mul_le_mul_of_nonneg_right hT.2.1 h.width.le]
  rw [Nat.cast_mul,Nat.cast_pow,mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hb 2) hH (by positivity)
    (by positivity)).trans_eq ?_
  rw [← rpow_mul_natCast hx.le,← rpow_add hx]
  congr 1
  push_cast
  ring

theorem brun_piece (h : DualBudget θ r κ u) (hm : 0 < m) (hz : z ≠ 0)
    (hd : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 < c) (hC : 0 < C) (R M : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t)
      (g : UnitGridChoice q) [Fintype (Γ g.n)] (j : Fin 4)
      {J A : Finset (Ideal O)} {S : Finset (Finset (Ideal O))}
      {b : Finset (Ideal O) → ℝ} {H : ℕ},
      (∀ P ∈ J ∪ A, Prime P) → (∀ P ∈ J ∪ A, (P.absNorm:ℝ) ≤ (scaleT t:ℝ)^10) →
      (∀ P ∈ J, (P.absNorm:ℝ) ≤ t^M) → Disjoint J A →
      S ⊆ selPack A H → (∀ e ∈ S, |b e| ≤ (10 * log (scaleT t:ℝ))^16 * 8^e.card) →
      (∀ e ∈ S, b e ≠ 0 → (scaleT t:ℝ)^r ≤ ∏ P ∈ e, (P.absNorm:ℝ)) →
      Disjoint (J ∪ A) q.selFixed → (H:ℝ)^2 ≤ (scaleT t:ℝ)^(8+u/2) →
      (𝔼 ξ, globalProjection (gridMap g.n) z m (scaleT t)
        (q.dualLift g.n (dualPiece (J ∪ A) (brunSupport J ⌊t⌋₊ S)
          (brunCoeff J A b) (shiftedPosition z q.b₀ j))) θ ξ) * t^R ≤
        q.density * totalMass (q.F g.n) := by
  filter_upwards [h.piece hm hz hd he he' hc hC R,h.brun_level M,eventually_ge_atTop (1:ℝ)]
    with t hpiece hl ht q g inst j J A S b H hp hA hJ hdis hS hb hmin hfix hlev
  have hs' : S ⊆ A.powerset := hS.trans (filter_subset _ _)
  have hj : ∀ P ∈ J, P.absNorm ≤ ⌊t^M⌋₊ := fun P h => Nat.le_floor (hJ P h)
  have hM : 1 ≤ ⌊t^M⌋₊ := Nat.floor_pos.mpr (one_le_pow₀ ht)
  exact hpiece q g j hp hA (brunSupport_pack hdis hS hj hM ⌊t⌋₊)
    (brunCoeff_bound (fun P h => hp P (mem_union_left _ h)) hdis hs' hb ⌊t⌋₊)
    (brun_support_min hp hdis hs' hmin ⌊t⌋₊) hfix (hl H hlev)

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma projection_add (φ : O →+ G) (z : O) (m T : ℕ) (U V : G → ℝ)
    (θ : ℝ) (ξ : AddChar G ℂ) :
    globalProjection φ z m T (U + V) θ ξ ≤
      2*globalProjection φ z m T U θ ξ + 2*globalProjection φ z m T V θ ξ := by
  unfold globalProjection
  split
  · have hx : realTransform (U+V) ξ = realTransform U ξ + realTransform V ξ := by
      simp only [realTransform,fiberFourier,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]
    rw [hx]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖realTransform U ξ‖ - ‖realTransform V ξ‖)]
  simp

lemma projection_total (φ : O →+ G) (z : O) (m T : ℕ) (U : G → ℝ) (θ : ℝ) :
    (𝔼 ξ, globalProjection φ z m T U θ ξ) ≤ ∑ x, ‖U x‖^2 := by
  have hp : (𝔼 ξ, ‖realTransform U ξ‖^2) = ∑ x, ‖U x‖^2 := by
    simp only [realTransform,fiber_fourier_parseval,Complex.norm_real]
  refine le_trans ?_ hp.le
  refine expect_le_expect fun ξ _ => ?_
  unfold globalProjection
  split <;> first | exact le_rfl | positivity

lemma projection_merge (φ : O →+ G) (z : O) (m T : ℕ) {U V W : G → ℝ}
    {θ t X : ℝ} {R : ℕ} (ht : 4 ≤ t) (h : W = U + V)
    (hu : (𝔼 ξ, globalProjection φ z m T U θ ξ)*t^(R+1) ≤ X)
    (hv : (𝔼 ξ, globalProjection φ z m T V θ ξ)*t^(R+1) ≤ X) :
    (𝔼 ξ, globalProjection φ z m T W θ ξ) * t^R ≤ X := by
  have ht₀ : 0 ≤ t := by linarith only [ht]
  have hh := expect_le_expect (s:=univ) fun ξ _ => projection_add φ z m T U V θ ξ
  rw [expect_add_distrib,← mul_expect,← mul_expect] at hh
  have hn : 0 ≤ 𝔼 ξ, globalProjection φ z m T W θ ξ := by
    refine expect_nonneg fun ξ _ => ?_
    unfold globalProjection
    split <;> positivity
  rw [← h] at hh
  rw [pow_succ] at hu hv
  linarith only [hu,hv,mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ t^R*t),mul_le_mul_of_nonneg_right ht
      (mul_nonneg hn (pow_nonneg ht₀ R))]

lemma lift_difference {t : ℝ} (q : FiberShell m z ε δ c C t) (n : ℕ) (f g : O → ℝ) :
    q.dualLift n f = q.dualLift n g + q.dualLift n (fun y => f y - g y) := by
  funext x
  simp only [dualLift,liftWeights,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split <;> ring

/-- Arbitrarily strong logarithmic savings for a conductor piece restricted by
the small-prime mask. Both the projection and the error are on the original grid. -/
theorem masked (h : DualBudget θ r κ u) (hm : 0 < m) (hz : z ≠ 0)
    (hd : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 < c) (hC : 0 < C) (R M : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t)
      (g : UnitGridChoice q) [Fintype (Γ g.n)] (j : Fin 4)
      {J A : Finset (Ideal O)} {S : Finset (Finset (Ideal O))}
      {b : Finset (Ideal O) → ℝ} {H : ℕ},
      (∀ P ∈ J ∪ A, Prime P) → (∀ P ∈ J ∪ A, (P.absNorm:ℝ) ≤ (scaleT t:ℝ)^10) →
      (∀ P ∈ J, (P.absNorm:ℝ) ≤ t^M) → Disjoint J A →
      S ⊆ selPack A H → (∀ e ∈ S, |b e| ≤ (10 * log (scaleT t:ℝ))^16 * 8^e.card) →
      (∀ e ∈ S, b e ≠ 0 → (scaleT t:ℝ)^r ≤ ∏ P ∈ e, (P.absNorm:ℝ)) →
      Disjoint (J ∪ A) q.selFixed → (H:ℝ)^2 ≤ (scaleT t:ℝ)^(8+u/2) →
      (𝔼 ξ, globalProjection (gridMap g.n) z m (scaleT t)
        (q.dualLift g.n (dualMasked J A S b (shiftedPosition z q.b₀ j))) θ ξ) * t^R ≤
        q.density * totalMass (q.F g.n) := by
  filter_upwards [h.brun_piece hm hz hd he he' hc hC (R+1) M,
    brun_cell_tail m hz hd he he' hc hC (R+1),eventually_ge_atTop (4:ℝ)]
    with t hpiece htail ht q g inst j J A S b H hp hA hJ hdis hS hb hmin hfix hlev
  have hs' : S ⊆ A.powerset := hS.trans (filter_subset _ _)
  have h₁ := hpiece q g j hp hA hJ hdis hS hb hmin hfix hlev
  have h₂ := htail q g j hp hA hfix hdis hs' hb
  refine projection_merge (gridMap g.n) z m (scaleT t) ht
    (lift_difference q g.n _ _) h₁ ?_
  exact (mul_le_mul_of_nonneg_right (projection_total _ _ _ _ _ _)
    (pow_nonneg (by linarith : 0 ≤ t) _)).trans h₂

end DualBudget
end
end Twenty
