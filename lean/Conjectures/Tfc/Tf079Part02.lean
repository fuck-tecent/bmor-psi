import Conjectures.Tfc.Tf079Part02.Isolation

theorem Conjectures.Tfc.Tf079Part02 : (by
    classical
    exact
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    2 < p → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p-2 →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;

    let B := Metric.closedBall (0:X) 1;
    let Y := ContinuousMap B ℝ;
    let μ := (MeasureTheory.volume : MeasureTheory.Measure X).comap (Subtype.val : B → X);
    let m := 2/p; let n := q/p;
    let Lb := (q*(p-2)/(2*(q-p)))^(1/(q-2));
    let sb := Lb^p; let b := Lb^(2-p)+Lb^(q-p);
    let turn := (2/q)^(p/(q-2));
    let F := fun h : ℝ => ((sb*h)^(m-1)+(sb*h)^(n-1))/b;
    let ell := fun ρ : ℝ => (m-1)*ρ^(m-2)+(n-1)*ρ^(n-2);
    let op := fun (z : Y) (x : B) => ∫ t, K (x.val-t.val)*z t ∂μ;
    let radial := fun z : Y => ∀ a d : B, ‖a.val‖ = ‖d.val‖ → z a = z d;
    let contact := fun (Λ : ℝ) (z : Y) => radial z ∧ 0 < Λ ∧
      (∀ x : B, turn < z x ∧ F (z x) = Λ*op z x) ∧
      (∀ x : B, ‖x.val‖ = 1 → z x = 1);
    ∀ u : X → ℝ, ground u → dec 0 u →
      ∃ (R : ℝ) (h : Y), 0 < R ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 < u x ↔ ‖x‖ < R) ∧
      (∀ᵐ x ∂μ, (u (R • x.val))^p = sb*h x) ∧
      let Λ := R^α*sb/b;
      contact Λ h ∧ (∃ H : Submodule ℝ Y, (∀ z : Y, z ∈ H ↔ radial z) ∧
        ∃ T : H ≃L[ℝ] H, ∀ (z : H) (x : B), (T z).val x =
          (sb/b)*ell (sb*h x)*z.val x - Λ*op z.val x) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ℝ) (z : Y), |c-Λ| < δ → dist z h < δ →
        contact c z → c = Λ ∧ z = h) := by
  classical
  intro N α p q hN hα hα2N hp hql hq X K potential D C E P admissible ground _rad dec
    B Y μ m n Lb sb b turn F ell op radial contact u hground hdec
  let a : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hα2 : α < 2 := hα2N.trans_le (min_le_left _ _)
  have hαN : α < (N : ℝ) := hα2N.trans_le (min_le_right _ _)
  have ha : a.IsAdmissible :=
    ⟨hN, hα, hαN, (show ((N : ℝ) + α) / (N : ℝ) < 2 from
      (div_lt_iff₀ (hα.trans hαN)).mpr (by linarith)).trans hp, hql⟩
  have hu : Spectral079.Compact.Ground a u :=
    (Tf079Part02.ground_equiv_iff ha u).mp ⟨hground, hdec⟩
  have : NeZero a.N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  obtain ⟨e, he⟩ := exists_norm_eq (TfcTf000.Space a.N) zero_le_one
  obtain ⟨Top, hTop⟩ := Spectral079.Chart.exists_T ha he
  obtain ⟨z₀, hz₀, hueq, hocc, hcore, hsys, hw1, hreg⟩ :=
    Tf079Part02.ground_lifted_contact ha hα2 hp hq hu he hTop
  have hfloor : ∀ r : Spectral079.Chart.Segment,
      Tf079Part02.turn a < Real.exp (a.p * z₀.2 r) / Tf079Part02.sb a := fun r => by
    have hL := Tf079Part02.Lb_pos ha hp
    have hsb := Tf079Part02.sb_pos ha hp
    have hge : 1 ≤ Real.exp (a.p * z₀.2 r) / Tf079Part02.sb a := by
      rw [one_le_div hsb, ← Spectral079.Chart.exp_rpow]
      exact Real.rpow_le_rpow hL.le (Spectral079.Chart.wave_floor hp hz₀ r) (by linarith)
    exact (Tf079Part02.turn_lt_one ha hp).trans_le hge
  refine ⟨Real.exp z₀.1, Tf079Part02.profileOfLog a z₀.2, Real.exp_pos z₀.1, hocc,
    Tf079Part02.ae_scaling_profile ha hp hueq,
    Tf079Part02.contact_of_lifted ha hp he hTop hsys hfloor hw1,
    ⟨Tf079Part02.radSubmodule a.N, Tf079Part02.mem_radSubmodule_iff,
      Tf079Part02.continuous_core_equiv ha hp he hTop hz₀ hcore⟩,
    Tf079Part02.contact_isolated ha hα2 hp hq he hTop hz₀ hcore hsys hreg⟩
