import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.ChainCount
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Herm

/-!
# Interpolation for one scale `D` (Lemma 5.2 summed over the fibres)

`|pairA| ≤ (κ Σ_g ‖f_g‖²)^(1 - 1/(2R)) (2^23 R D Y s² ‖T_R‖)^(1/(2R))`, from `lem52_finset` in
each fibre, the interaction count `interaction_card_le` and Hölder's inequality over the
fibres (`holder_sum_rpow` of KcThm26.MinRed).  The moment `T_R` of the Defs is
`κ Σ_g Σ_v ‖A^R u_v‖²` with `u_v` the indicator of the states at the position `v`.
-/

namespace KcShiftTII
namespace C2Red

open Finset KcThm26.MinRed Classical

variable {σ : Type} [DecidableEq σ]

/-- The diagonal block of `A^(2R)` at a set of states is a squared norm. -/
lemma block_eq_normSq (S : Finset σ) (K : σ → σ → ℂ)
    (hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u')) (R : ℕ) (P : Finset σ) (hP : P ⊆ S) :
    (∑ u ∈ P, ∑ u' ∈ P, matPow S K (2 * R) u u') =
      ((∑ w ∈ S, ‖∑ u' ∈ P, matPow S K R w u'‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let fv : σ → ℂ := fun u => if u ∈ P then 1 else 0
  have h := hermitian_normSq_applyK_eq S K hK 1 R fv
  simp only [one_mul, Complex.ofReal_one] at h
  have e1 : ∀ w, (∑ u' ∈ S, matPow S K R w u' * fv u') = ∑ u' ∈ P, matPow S K R w u' := by
    intro w
    simp only [fv, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hP]
  simp only [e1] at h
  rw [h]
  have hsub : ∀ (F : σ → ℂ), (∑ u ∈ S, if u ∈ P then F u else 0) = ∑ u ∈ P, F u := by
    intro F
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hP]
  have e2 : ∀ u u', star (fv u) * matPow S K (2 * R) u u' * fv u' =
      if u ∈ P then (if u' ∈ P then matPow S K (2 * R) u u' else 0) else 0 := by
    intro u u'
    by_cases hu : u ∈ P <;> by_cases hu' : u' ∈ P <;> simp [fv, hu, hu']
  simp only [e2]
  rw [← hsub]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  split_ifs
  · rw [hsub]
  · simp

/-- The states of a fibre at a given position. -/
lemma stateSet_filter_pos {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    (v : ℕ × ℕ) (hv : v ∈ (boxD D Y M₁ M₂).filter (inFiber N g)) :
    (stateSet x N k lam J D Y M₁ M₂ g).filter (fun u => u.1 = v) =
      (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c)).image
        (fun c => (v, c)) := by
  classical
  ext u
  simp only [Finset.mem_filter, Finset.mem_image, stateSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨v', hv', c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨v, Finset.mem_filter.mp hv, c, hc, rfl⟩, rfl⟩

lemma Apow_eq_matPow {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y M₁ M₂ g : ℕ} (m : ℕ) :
    Apow x N k lam η ψ A₀ h J D Y M₁ M₂ g m =
      matPow (stateSet x N k lam J D Y M₁ M₂ g) (KA x N k lam η ψ A₀ h J D Y g) m := by
  rw [matPow_eq_natRec]; rfl

/-- `T_R` is real: `T_R = κ Σ_g Σ_v Q_{g,v}` with `Q_{g,v} = Σ_w ‖A^R u_v‖²`. -/
lemma TR_eq_real {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J R D Y M₁ M₂ : ℕ} (hψ_even : ∀ u, ψ (-u) = ψ u) :
    TR x N k lam η ψ A₀ h J R D Y M₁ M₂ =
      ((∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
        kappaJ x N k lam J * ∑ w ∈ stateSet x N k lam J D Y M₁ M₂ g,
          ‖∑ u' ∈ (stateSet x N k lam J D Y M₁ M₂ g).filter (fun u => u.1 = v),
            matPow (stateSet x N k lam J D Y M₁ M₂ g) (KA x N k lam η ψ A₀ h J D Y g) R w u'‖ ^ 2
        : ℝ) : ℂ) := by
  classical
  unfold TR
  push_cast
  refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun v hv => ?_))
  congr 1
  set S := stateSet x N k lam J D Y M₁ M₂ g
  set K := KA x N k lam η ψ A₀ h J D Y g
  have hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u') :=
    fun u _ u' _ => KA_herm hψ_even u u'
  have hP : S.filter (fun u => u.1 = v) ⊆ S := Finset.filter_subset _ _
  have hb := block_eq_normSq S K hK R _ hP
  push_cast at hb
  rw [← hb, stateSet_filter_pos v hv]
  have hinj : Set.InjOn (fun c : ℕ => (v, c))
      (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c)) :=
    fun a _ b _ hab => (Prod.mk.inj hab).2
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun c' _ => ?_)
  rw [Apow_eq_matPow]

/-- Lemma 5.2 for one scale, summed over the fibres. -/
theorem pairA_le (h51 : Lem51Stmt) (h52 : Lem52Stmt) {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ} {J R D Y M₁ M₂ : ℕ}
    (f : (ℕ × ℕ) × ℕ → ℂ) (s : ℝ) (hκ : 0 ≤ kappaJ x N k lam J) (hs0 : 0 ≤ s)
    (hs : ∀ u, ‖f u‖ ≤ s) (hψ : IsCutoff ψ) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M₁)
    (hR : 1 ≤ R) (hN : N ≠ 0)
    (huniq : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
      ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u) :
    ‖∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam J : ℂ) *
        ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
          star (f u) * KA x N k lam η ψ A₀ h J D Y g u u' * f u'‖ ≤
      (kappaJ x N k lam J * ∑ g ∈ Finset.range N.natAbs,
          ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
        (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * s ^ 2 *
          ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
  classical
  have hψ_even : ∀ u, ψ (-u) = ψ u := hψ.2.2.2.1
  set κ := kappaJ x N k lam J
  set θ : ℝ := 1 / (2 * (R : ℝ)) with hθ
  set Kc : ℝ := 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  let S := fun g => stateSet x N k lam J D Y M₁ M₂ g
  let K := fun g => KA x N k lam η ψ A₀ h J D Y g
  let Ss := fun g => (S g).filter (fun u => f u ≠ 0)
  let n := fun g => ∑ u ∈ S g, ‖f u‖ ^ 2
  let T := fun g => ∑ u ∈ Ss g, ∑ w ∈ S g, ‖matPow (S g) (K g) R w u‖ ^ 2
  have hn0 : ∀ g, 0 ≤ n g := fun g => Finset.sum_nonneg (fun _ _ => by positivity)
  have hT0 : ∀ g, 0 ≤ T g := fun g => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by positivity))
  have hfib : ∀ g, ‖∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖ ≤
      n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ := by
    intro g
    have hherm : ∀ u ∈ S g, ∀ u' ∈ S g, K g u' u = star (K g u u') :=
      fun u _ u' _ => KA_herm hψ_even u u'
    have hSS : Ss g ⊆ S g := Finset.filter_subset _ _
    have hinj : ∀ u ∈ Ss g, ∀ u' ∈ Ss g, u.1 = u'.1 → u = u' := by
      intro u hu u' hu' he
      have hu1 := Finset.mem_filter.mp hu
      have hu2 := Finset.mem_filter.mp hu'
      exact (huniq g u hu1.1 hu1.2 u' hu2.1 he.symm).symm
    have hcnt := interaction_card_le (R := R) h51 hψ hD hY hM hR hN hherm (Ss g) hSS hinj
    let fg : (ℕ × ℕ) × ℕ → ℂ := fun u => if u ∈ Ss g then f u else 0
    have hf0 : ∀ u, u ∉ Ss g → fg u = 0 := fun u hu => by simp [fg, hu]
    have hfgs : ∀ u, ‖fg u‖ ≤ s := fun u => by
      by_cases hu : u ∈ Ss g
      · simp only [fg, hu, if_true]; exact hs u
      · simp only [fg, hu, if_false, norm_zero]; exact hs0
    have hfg : ∀ u ∈ S g, fg u = f u := by
      intro u hu
      by_cases hne : f u = 0
      · simp [fg, hne]
      · simp [fg, Ss, hu, hne]
    have key := lem52_finset h52 (S g) (K g) hherm R hR (Ss g) hSS fg hf0 s hs0 hfgs Kc hcnt
    have e1 : (∑ u ∈ S g, ∑ u' ∈ S g, star (fg u) * K g u u' * fg u') =
        ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u' :=
      Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun u' hu' => by
        rw [hfg u hu, hfg u' hu']))
    have e2 : (∑ u ∈ S g, ‖fg u‖ ^ 2) = n g :=
      Finset.sum_congr rfl (fun u hu => by rw [hfg u hu])
    rw [e1, e2] at key
    exact key
  -- the moment
  have hTR : (∑ g ∈ Finset.range N.natAbs, κ * T g) ≤ ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂‖ := by
    rw [TR_eq_real hψ_even, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    refine Finset.sum_le_sum (fun g _ => ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    -- each active state is alone at its position
    set Q := fun v => ∑ w ∈ S g, ‖∑ u' ∈ (S g).filter (fun u => u.1 = v),
      matPow (S g) (K g) R w u'‖ ^ 2
    have hQ0 : ∀ v, 0 ≤ Q v := fun v => Finset.sum_nonneg (fun _ _ => by positivity)
    have hsingle : ∀ u ∈ Ss g, (S g).filter (fun u' => u'.1 = u.1) = {u} := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      ext u'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact huniq g u hu'.1 hu'.2 u' h1 h2
      · rintro rfl; exact ⟨hu'.1, rfl⟩
    have hTQ : T g = ∑ v ∈ (Ss g).image Prod.fst, Q v := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun u hu => ?_)
        simp only [Q, hsingle u hu, Finset.sum_singleton]
      · intro u hu u' hu' he
        have hu1 := Finset.mem_filter.mp hu
        have hu2 := Finset.mem_filter.mp hu'
        exact (huniq g u hu1.1 hu1.2 u' hu2.1 he.symm).symm
    rw [hTQ]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have := mem_stateSet_pos (Finset.mem_filter.mp hu).1
      exact Finset.mem_filter.mpr this
    · intro v _ _; exact hQ0 v
  -- assemble
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hθ0 : 0 < θ := by rw [hθ]; apply div_pos one_pos; linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith
  have hsplit : ∀ g, κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) =
      (κ * n g) ^ (1 - θ) * (Kc * s ^ 2 * (κ * T g)) ^ θ := by
    intro g
    rw [Real.mul_rpow hκ (hn0 g), show Kc * s ^ 2 * (κ * T g) = κ * (Kc * s ^ 2 * T g) by ring,
      Real.mul_rpow hκ (by have := hT0 g; positivity)]
    have : κ = κ ^ (1 - θ) * κ ^ θ := by
      rw [← Real.rpow_add' hκ (by linarith), sub_add_cancel, Real.rpow_one]
    calc κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ)
        = (κ ^ (1 - θ) * κ ^ θ) * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) := by
          rw [← this]
      _ = _ := by ring
  calc ‖∑ g ∈ Finset.range N.natAbs, (κ : ℂ) *
        ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖
      ≤ ∑ g ∈ Finset.range N.natAbs, ‖(κ : ℂ) *
          ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ Finset.range N.natAbs, κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
        exact mul_le_mul_of_nonneg_left (hfib g) hκ
    _ = ∑ g ∈ Finset.range N.natAbs, (κ * n g) ^ (1 - θ) * (Kc * s ^ 2 * (κ * T g)) ^ θ :=
        Finset.sum_congr rfl (fun g _ => hsplit g)
    _ ≤ (∑ g ∈ Finset.range N.natAbs, κ * n g) ^ (1 - θ) *
          (∑ g ∈ Finset.range N.natAbs, Kc * s ^ 2 * (κ * T g)) ^ θ := by
        rw [hθ]
        exact holder_sum_rpow _ _ _ (fun g _ => mul_nonneg hκ (hn0 g))
          (fun g _ => by have := hT0 g; positivity) hR
    _ ≤ (κ * ∑ g ∈ Finset.range N.natAbs, n g) ^ (1 - θ) *
          (Kc * s ^ 2 * ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ θ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by
          apply Real.rpow_nonneg; exact mul_nonneg hκ (Finset.sum_nonneg (fun g _ => hn0 g)))
        apply Real.rpow_le_rpow (by
          have : 0 ≤ ∑ g ∈ Finset.range N.natAbs, κ * T g :=
            Finset.sum_nonneg (fun g _ => mul_nonneg hκ (hT0 g))
          positivity) _ hθ0.le
        exact mul_le_mul_of_nonneg_left hTR (by positivity)

end C2Red
end KcShiftTII
