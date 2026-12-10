import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.ModelData

namespace PsiFibre.Model
open CategoryTheory AlgebraicGeometry Polynomial PsiFibreCoordinates
noncomputable section
local instance : IsIntegral L := line_integral ℚ

theorem value_eval (A : PolyChart ℚ L) (p : Polynomial ℚ) :
    A.value p = p.eval₂ (PsiFibreParshinGSFS.algE π) A.t := by
  let φ := A.fieldIso.inv.hom.comp (polToField ℚ).hom
  have h : φ = Polynomial.eval₂RingHom (PsiFibreParshinGSFS.algE π) A.t := by
    apply Polynomial.ringHom_ext
    · intro a
      change (φ.comp Polynomial.C) a = _
      rw [RingHom.ext_rat (φ.comp Polynomial.C) (PsiFibreParshinGSFS.algE π)]
      simp
    · simp [φ,PolyChart.t,PolyChart.value]
  exact congrArg (fun f : Polynomial ℚ →+* L.functionField => f p) h

theorem homogenize (p : Polynomial ℚ) {m : ℕ} (h : p.natDegree ≤ m) :
    A₀.value p * v^m = A₁.value (p.reflect m) := by
  let _ := invertibleOfNonzero (a := t) parameter_ne_zero
  have he := Polynomial.eval₂_reflect_mul_pow (PsiFibreParshinGSFS.algE π) t m p h
  rw [value_eval,value_eval,reciprocal_t]
  rw [invOf_eq_inv] at he
  exact (by
    rw [← he, mul_assoc, ← mul_pow, mul_inv_cancel₀ parameter_ne_zero, one_pow, mul_one])

theorem reflect_vanish (p : Polynomial ℚ) {m : ℕ} (h : p.natDegree < m) : X ∣ p.reflect m := by
  rw [X_dvd_iff,coeff_reflect,revAt_zero]
  exact coeff_eq_zero_of_natDegree_lt h

theorem localPolynomial (A : PolyChart ℚ L) (O : L.Opens) (y : L) (hy : y ∈ O) (hc : y ∈ A.U) :
    ∃ p : Polynomial ℚ, UA y (A.value p) ∧ ∀ z ∈ A.U, UA z (A.value p) → z ∈ O := by
  obtain ⟨f,hf,hyf⟩ := A.affineU.exists_basicOpen_le ⟨y,hy⟩ hc
  obtain ⟨p,rfl⟩ := A.sections.commRingCatIsoToRingEquiv.surjective f
  exact ⟨p,(A.unit_iff y hc p).mpr hyf,fun z hz h => hf ((A.unit_iff z hz p).mp h)⟩

theorem regularSection (p : Polynomial ℚ) (m : ℕ) (z : L) :
    A₀.value p / d^m / (c z / f z)^m = A₀.value p * (weight z)^m := by
  have alg (a w D : L.functionField) (hn : D ≠ 0) :
      a / D^m / ((w*D)⁻¹)^m = a*w^m := by
    rw [inv_pow,div_inv_eq_mul,mul_pow,div_eq_mul_inv]
    calc
      _ = a * w^m * ((D^m)⁻¹ * D^m) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hn),mul_one]
  rw [ratio]
  exact alg _ _ _ d_ne_zero

theorem normalized_finite (p : Polynomial ℚ) (m : ℕ) {z : L} (hz : z ∈ A₀.U) :
    A₀.value p / d^m / (c z / f z)^m = A₀.value p := by
  simp [regularSection,weight,hz]

theorem normalized_recip (p q' : Polynomial ℚ) (m : ℕ) (h : A₀.value p * v^m = A₁.value q') {z : L}
    (hz : z ∉ A₀.U) : A₀.value p / d^m / (c z / f z)^m = A₁.value q' := by
  simpa only [regularSection,weight,hz,↓reduceIte] using h

theorem normalized_regular (p q' : Polynomial ℚ) (m : ℕ) (h : A₀.value p * v^m = A₁.value q') (z : L) :
    A₀.value p / d^m / (c z / f z)^m ∈ LR z := by
  by_cases hz : z ∈ A₀.U
  · rw [normalized_finite p m hz]
    exact A₀.regular p z hz
  · rw [normalized_recip p q' m h hz]
    exact A₁.regular q' z (other_chart hz)

theorem no_unit_infinity {q' : Polynomial ℚ} (h : X ∣ q') :
    ¬ UA (centre (infinity ℚ)) (A₁.value q') := by
  intro hu
  have hn := (A₁.unit_at_chart (centre (evalSpec (0 : ℚ))) q').mp hu
  exact hn (Ideal.mem_of_dvd _ h ((X_mem_iff_zero _).2 rfl))

theorem unit_reflected_in_recip (p : Polynomial ℚ) (z : L) (hc : z ∈ A₀.U) (hu : UA z (A₀.value p))
    (h : X ∣ p) : z ∈ A₁.U := by
  obtain ⟨w,rfl⟩ := hc
  have hn := (A₀.unit_at_chart w p).mp hu
  have hX : X ∉ w.asIdeal := fun hX => hn (Ideal.mem_of_dvd _ h hX)
  have ht := (A₀.unit_at_chart w X).mpr hX
  have := Scheme.IsSeparated.psiFibre_of_isSeparated π
  apply A₁.in_range_of_regular π reciprocalChart_over
  rw [reciprocal_t]
  exact ht.2.2

theorem ample (O : L.Opens) (y : L) (hy : y ∈ O) :
    ∃ m > 0, ∃ (V : S.Opens) (s' : L.functionField), π y ∈ V ∧ UA y (s' / (c y / f y)^m) ∧
      ∀ z, π z ∈ V → s' / (c z / f z)^m ∈ LR z ∧ (UA z (s' / (c z / f z)^m) → z ∈ O) := by
  by_cases h : y ∈ A₀.U
  · obtain ⟨p,hp,hsub⟩ := localPolynomial A₀ O y hy h
    let m := p.natDegree+1
    let q' := p.reflect m
    have fac : A₀.value p * v^m = A₁.value q' := homogenize p (Nat.le_succ _)
    refine ⟨m,Nat.succ_pos _,⊤,A₀.value p / d^m,trivial,by rwa [normalized_finite p m h],fun z _ =>
      ⟨normalized_regular p q' m fac z,?_⟩⟩
    intro hu
    by_cases hz : z ∈ A₀.U
    · exact hsub z hz (normalized_finite p m hz ▸ hu)
    · have u : UA z (A₁.value q') := normalized_recip p q' m fac hz ▸ hu
      rw [(outside_finite_chart z).1 hz] at u
      exact False.elim (no_unit_infinity (reflect_vanish p (Nat.lt_succ_self _)) u)
  · obtain ⟨q',hq,hsub⟩ := localPolynomial A₁ O y hy (other_chart h)
    let m := q'.natDegree+1
    let p := q'.reflect m
    have hd : p.natDegree ≤ m := natDegree_reflect_le.trans (max_le le_rfl (Nat.le_succ _))
    have fac : A₀.value p * v^m = A₁.value q' := by
      simpa only [p,reflect_reflect] using homogenize p hd
    refine ⟨m,Nat.succ_pos _,⊤,A₀.value p / d^m,trivial,by rwa [normalized_recip p q' m fac h],fun z _ =>
      ⟨normalized_regular p q' m fac z,?_⟩⟩
    intro hu
    by_cases hz : z ∈ A₀.U
    · have hp : UA z (A₀.value p) := normalized_finite p m hz ▸ hu
      have hr := unit_reflected_in_recip p z hz hp (reflect_vanish q' (Nat.lt_succ_self _))
      exact hsub z hr (fac ▸ ua_mul hp (ua_pow (v_unit hz hr) m))
    · exact hsub z (other_chart hz) (normalized_recip p q' m fac hz ▸ hu)

end
end PsiFibre.Model
