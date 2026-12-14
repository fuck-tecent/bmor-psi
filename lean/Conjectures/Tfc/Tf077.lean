import Conjectures.Tfc.Tf077.Original

open MeasureTheory Filter
open scoped Topology

set_option maxHeartbeats 1200000 in

theorem Conjectures.Tfc.Tf077 : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3)
    let K : X → ℝ := fun x =>
      if x = 0 then 0 else (2 * Real.pi^2 * ‖x‖^2)⁻¹
    let rho : (X → ℝ) → X → ℝ := fun u x => |u x|^((3 : ℝ)/2)
    let I : (X → ℝ) → X → ℝ := fun f x => ∫ y : X, K (x-y) * f y
    let D : (X → ℝ) → (X → ℝ) → ℝ := fun f g =>
      ∫ x : X, (I g x) * f x
    let C : ℝ → (X → ℝ) → ℝ := fun q u =>
      (∫ x : X, |u x|^2)/2 + (∫ x : X, |u x|^q)/q
    let E : ℝ → (X → ℝ) → ℝ := fun q u => C q u - D (rho u) (rho u)/3
    let P : ℝ → (X → ℝ) → ℝ := fun q u => 3*C q u - 4*D (rho u) (rho u)/3
    let admissible : ℝ → (X → ℝ) → Prop := fun q u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] fun _ => 0) ∧ P q u = 0
    let stationary : ℝ → (X → ℝ) → Prop := fun q u =>
      admissible q u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = I (rho u) x * (u x)^((1 : ℝ)/2))
    let centered : (X → ℝ) → Prop := fun u =>
      ∃ w : NNReal → ℝ, Antitone w ∧ u =ᵐ[MeasureTheory.volume] fun x => w ‖x‖₊
    let ground : ℝ → (X → ℝ) → Prop := fun q u =>
      stationary q u ∧ centered u ∧ ∀ w, admissible q w → E q u ≤ E q w
    let radial : (X → ℝ) → Prop := fun u =>
      ∃ w : NNReal → ℝ, u =ᵐ[MeasureTheory.volume] fun x => w ‖x‖₊
    ∃ (k M : ℕ) (δ : ℝ) (U : Fin k → ℝ → X → ℝ) (g : ℝ → ℝ),
      0 < k ∧ Odd M ∧ 0 < δ ∧ δ < 1 ∧
      let J : Set ℝ := Set.Ioo (4-δ) (4+δ)
      let e : Fin k → ℝ → ℝ := fun i q => E q (U i q)
      let winners : ℝ → Set (Fin k) := fun q => {i | e i q = g q}
      let ℓ : Fin k → ℝ := fun i => (∫ x : X, (U i 4 x)^4 * Real.log (U i 4 x))/4 -
        (∫ x : X, (U i 4 x)^4)/16
      (∀ q ∈ J, (∀ i, stationary q (U i q) ∧ radial (U i q) ∧
          (∀ᵐ x ∂MeasureTheory.volume, 0 < U i q x)) ∧
        IsLeast (E q '' {u | admissible q u}) (g q) ∧
        IsLeast (Set.range fun i => e i q) (g q) ∧
        (∀ u, ground q u ↔ ∃ i ∈ winners q, u =ᵐ[MeasureTheory.volume] U i q)) ∧
      (∀ q₁ ∈ Set.Ioo (4-δ) (4 : ℝ), ∀ q₂ ∈ Set.Ioo (4-δ) (4 : ℝ), winners q₁ = winners q₂) ∧
      (∀ q₁ ∈ Set.Ioo (4 : ℝ) (4+δ), ∀ q₂ ∈ Set.Ioo (4 : ℝ) (4+δ), winners q₁ = winners q₂) ∧
      (∀ i, AnalyticAt ℝ (fun t : ℝ => e i (4+t^M)) 0 ∧
        ContDiffOn ℝ 1 (e i) J ∧ HasDerivAt (e i) (ℓ i) 4) ∧
      (∃ lo hi, IsLeast (Set.range ℓ) lo ∧ IsGreatest (Set.range ℓ) hi ∧
        HasDerivWithinAt g lo (Set.Ici 4) 4 ∧ HasDerivWithinAt g hi (Set.Iic 4) 4)) := by
  classical
  intro X K rho I D C E P admissible stationary centered ground radial
  obtain ⟨U, g, hE, ha, hd, he⟩ := Tf77.single_branch
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (he.and ha.eventually_analyticAt)
  let δ := min r (1/2)
  have hδ : 0 < δ := lt_min hr (by norm_num)
  refine ⟨1, 1, δ, fun _ => U, g, by decide, odd_one, hδ,
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro J e winners ℓ
  have hj (q : ℝ) (hq : q ∈ J) : dist q 4 < r := by
    rw [Real.dist_eq]
    exact lt_of_lt_of_le (abs_lt.mpr ⟨by linarith only [hq.1], by linarith only [hq.2]⟩)
      (min_le_left r (1/2))
  have he' (i : Fin 1) : e i = g := funext fun q => (hE q).symm
  have hwin (q : ℝ) : winners q = Set.univ :=
    Set.eq_univ_of_forall fun i => congrFun (he' i) q
  refine ⟨?_, fun q₁ _ q₂ _ => (hwin q₁).trans (hwin q₂).symm,
    fun q₁ _ q₂ _ => (hwin q₁).trans (hwin q₂).symm, ?_, ?_⟩
  · intro q hq
    obtain ⟨hg, hp, hg'⟩ := (h (hj q hq)).1
    obtain ⟨w, _, hw⟩ := hg.2.1
    refine ⟨fun _ => ⟨hg.1, ⟨w, hw⟩, hp⟩, ?_, ?_, ?_⟩
    · refine ⟨⟨U q, hg.1.1, (hE q).symm⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      rw [hE]
      exact hg.2.2 u hu
    · refine ⟨⟨0, congrFun (he' 0) q⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact (congrFun (he' i) q).ge
    · intro u
      constructor
      · intro hu
        exact ⟨0, congrFun (he' 0) q, (hg' u).mp hu⟩
      · rintro ⟨_, _, hu⟩
        exact (hg' u).mpr hu
  · intro i
    rw [he' i]
    refine ⟨?_, ?_, hd⟩
    · simp only [pow_one]
      exact ha.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (by simp)
    · exact fun q hq => (h (hj q hq)).2.contDiffAt.contDiffWithinAt
  · refine ⟨ℓ 0, ℓ 0, ⟨⟨0, rfl⟩, ?_⟩, ⟨⟨0, rfl⟩, ?_⟩,
      hd.hasDerivWithinAt, hd.hasDerivWithinAt⟩
    · rintro _ ⟨_, rfl⟩
      exact le_rfl
    · rintro _ ⟨_, rfl⟩
      exact le_rfl
