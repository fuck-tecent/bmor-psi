import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomTriple
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDotDef

/-! Integral coordinates for a determinant-one Fricke translate. -/
noncomputable section
namespace Dwork.Tau.Mean.Geom

private def frickeMap {r : ℕ} (t : Triple r) : Γ r :=
  ⟨⟨!![t.val.2.1, t.val.2.2; -(r : ℤ) * t.val.1,
      -(((r : ℤ) * t.val.1 * t.val.2.2 - 1) / t.val.2.1)], by
      rw [Matrix.det_fin_two_of, mul_neg, Int.mul_ediv_cancel' t.property.2]
      ring⟩, mem_Γ.mpr (show (r : ℤ) ∣ -(r : ℤ) * t.val.1 from
        dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)⟩

private theorem fricke_inj {r : ℕ} (hr : 2 ≤ r) : Function.Injective (frickeMap (r := r)) := by
  intro s t h
  have ha : -(r : ℤ) * s.val.1 = -(r : ℤ) * t.val.1 :=
    congrArg (fun g : Γ r => g.val 1 0) h
  have hc : s.val.2.1 = t.val.2.1 := congrArg (fun g : Γ r => g.val 0 0) h
  have hd : s.val.2.2 = t.val.2.2 := congrArg (fun g : Γ r => g.val 0 1) h
  exact Subtype.ext (Prod.ext (mul_left_cancel₀ (by omega : -(r : ℤ) ≠ 0) ha) (Prod.ext hc hd))

private theorem fricke_surj {r : ℕ} (hr : 2 ≤ r) : Function.Surjective (frickeMap (r := r)) := by
  intro g
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 :=
    (Matrix.det_fin_two _).symm.trans g.val.property
  obtain ⟨a, ha⟩ := mem_Γ.mp g.property
  rw [ha] at hdet
  have hc : g.val 0 0 ≠ 0 := by
    intro he
    rw [he, zero_mul] at hdet
    have hd : (r : ℤ) ∣ (1 : ℤ) := by
      refine ⟨-(g.val 0 1 * a), ?_⟩
      linear_combination -hdet
    have h : r ∣ 1 := by exact_mod_cast hd
    have := Nat.le_of_dvd Nat.one_pos h
    omega
  have hcd : (r : ℤ) * (-a) * g.val 0 1 - 1 = g.val 0 0 * (-g.val 1 1) := by
    linear_combination hdet
  refine ⟨⟨(-a, g.val 0 0, g.val 0 1), hc, ⟨_, hcd⟩⟩, ?_⟩
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · change -(r : ℤ) * (-a) = g.val 1 0
    rw [ha, neg_mul_neg]
  · change -(((r : ℤ) * (-a) * g.val 0 1 - 1) / g.val 0 0) = g.val 1 1
    rw [hcd, Int.mul_ediv_cancel_left _ hc, neg_neg]

def frickeTriple {r : ℕ} (hr : 2 ≤ r) : Triple r ≃ ↥(Γ r) :=
  Equiv.ofBijective frickeMap ⟨fricke_inj hr, fricke_surj hr⟩

theorem frickeTriple_a {r : ℕ} (hr : 2 ≤ r) (t : Triple r) :
    (τ r * realSL (frickeTriple hr t).val) 0 0 = Real.sqrt r * (t.val.1 : ℝ) := by
  have h : 0 < r := by omega
  have hs : 0 < Real.sqrt (r : ℝ) := by positivity
  change ((τ r : Matrix (Fin 2) (Fin 2) ℝ) * (realSL (frickeTriple hr t).val : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = _
  rw [coe_τ h, (Matrix.two_mul_expl _ _).1]
  change 0 * _ + -1 / Real.sqrt (r : ℝ) * ((-(r : ℤ) * t.val.1 : ℤ) : ℝ) = _
  rw [zero_mul, zero_add]
  push_cast
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * t.val.1) (Real.sq_sqrt (Nat.cast_nonneg r))]

theorem frickeTriple_c {r : ℕ} (hr : 2 ≤ r) (t : Triple r) :
    (τ r * realSL (frickeTriple hr t).val) 1 0 = Real.sqrt r * (t.val.2.1 : ℝ) := by
  change ((τ r : Matrix (Fin 2) (Fin 2) ℝ) * (realSL (frickeTriple hr t).val : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = _
  rw [coe_τ (by omega), (Matrix.two_mul_expl _ _).2.2.1]
  change Real.sqrt (r : ℝ) * (t.val.2.1 : ℝ) + 0 * _ = _
  rw [zero_mul, add_zero]

theorem frickeTriple_d {r : ℕ} (hr : 2 ≤ r) (t : Triple r) :
    (τ r * realSL (frickeTriple hr t).val) 1 1 = Real.sqrt r * (t.val.2.2 : ℝ) := by
  change ((τ r : Matrix (Fin 2) (Fin 2) ℝ) * (realSL (frickeTriple hr t).val : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 = _
  rw [coe_τ (by omega), (Matrix.two_mul_expl _ _).2.2.2]
  change Real.sqrt (r : ℝ) * (t.val.2.2 : ℝ) + 0 * _ = _
  rw [zero_mul, add_zero]

end Dwork.Tau.Mean.Geom
