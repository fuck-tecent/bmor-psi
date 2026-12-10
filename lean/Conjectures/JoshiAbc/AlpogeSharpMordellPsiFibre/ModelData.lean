import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.BoundaryPoints

namespace PsiFibre.Model
open CategoryTheory AlgebraicGeometry Polynomial PsiFibreCoordinates
noncomputable section

abbrev L := PolyLine ℚ
abbrev S := SpecK ℚ
abbrev π : L ⟶ S := L ↘ S
local instance : IsIntegral L := line_integral ℚ
abbrev A₀ := finiteChart ℚ
abbrev A₁ := reciprocalChart ℚ
abbrev t : L.functionField := A₀.t
abbrev v : L.functionField := t⁻¹
def q : Polynomial ℚ := X * (X - 1)
abbrev d : L.functionField := t * (t - 1)

theorem t_ne_one : t ≠ 1 := by
  have h := parameter_ne_constant (1 : ℚ)
  change (fieldChart ℚ).inv (algebraMap (Polynomial ℚ) (RatFunc ℚ) X) ≠ 1
  rw [RatFunc.algebraMap_X]
  simpa only [parameter,map_one] using h

theorem d_ne_zero : d ≠ 0 := mul_ne_zero parameter_ne_zero (sub_ne_zero.mpr t_ne_one)

theorem value_q (C : PolyChart ℚ L) : C.value q = C.t * (C.t - 1) := by
  change C.fieldIso.inv ((polToField ℚ) (X * (X-1))) = _
  rw [map_mul, map_sub, map_one, map_mul, map_sub, map_one]
  rfl

theorem recip_q : A₁.value q = -v ^ 3 * d := by
  rw [value_q, reciprocal_t]
  dsimp only [v, d, t, A₀]
  field_simp [parameter_ne_zero]
  ring

def UA (z : L) (a : L.functionField) := a ≠ 0 ∧ a ∈ LR z ∧ a⁻¹ ∈ LR z

theorem ua_one (z : L) : UA z 1 := by simp [UA]

theorem ua_mul {z : L} {a b : L.functionField} (ha : UA z a) (hb : UA z b) : UA z (a*b) :=
  ⟨mul_ne_zero ha.1 hb.1,(LR z).mul_mem ha.2.1 hb.2.1, by
    rw [mul_inv_rev]; exact (LR z).mul_mem hb.2.2 ha.2.2⟩

theorem ua_inv {z : L} {a : L.functionField} (ha : UA z a) : UA z a⁻¹ :=
  ⟨inv_ne_zero ha.1,ha.2.2, by simpa only [inv_inv] using ha.2.1⟩

theorem ua_pow {z : L} {a : L.functionField} (ha : UA z a) (n : ℕ) : UA z (a^n) :=
  ⟨pow_ne_zero _ ha.1,(LR z).pow_mem ha.2.1 _, by rw [← inv_pow]; exact (LR z).pow_mem ha.2.2 _⟩

theorem ua_neg {z : L} {a : L.functionField} (ha : UA z a) : UA z (-a) :=
  ⟨neg_ne_zero.mpr ha.1,(LR z).neg_mem ha.2.1,by rw [inv_neg]; exact (LR z).neg_mem ha.2.2⟩

theorem other_chart {z : L} (h : z ∉ A₀.U) : z ∈ A₁.U := by
  have hc : z ∈ A₀.U ⊔ A₁.U := (reciprocal_cover (F := ℚ)) ▸ trivial
  exact Or.resolve_left hc h

theorem v_regular {z : L} (h : z ∈ A₁.U) : v ∈ LR z := by
  rw [show v = A₁.t from (reciprocal_t ℚ).symm]
  exact A₁.regular X z h

theorem v_unit {z : L} (h₀ : z ∈ A₀.U) (h₁ : z ∈ A₁.U) : UA z v :=
  ⟨inv_ne_zero parameter_ne_zero,v_regular h₁,by rw [show v⁻¹ = t from inv_inv _]; exact A₀.regular X z h₀⟩

open Classical in
def weight (z : L) : L.functionField := if z ∈ A₀.U then 1 else v
open Classical in
def c (z : L) : L.functionField := if z ∈ A₀.U then 1 else -v^2
open Classical in
def f (z : L) : L.functionField := if z ∈ A₀.U then d else A₁.value q

theorem weight_ne_zero (z : L) : weight z ≠ 0 := by
  by_cases h : z ∈ A₀.U
  · simp [weight,h]
  · simpa [weight,h] using (parameter_ne_zero (F := ℚ))

theorem ratio (z : L) : c z / f z = (weight z * d)⁻¹ := by
  by_cases h : z ∈ A₀.U
  · simp [c,f,weight,h]
  · simp only [c,f,weight,h,↓reduceIte]
    rw [recip_q]
    field_simp [d_ne_zero, show v ≠ 0 from inv_ne_zero parameter_ne_zero]

theorem c_finite {z : L} (h : z ∈ A₀.U) : UA z (1 / c z) := by
  simpa [c,h] using ua_one z

theorem c_recip {z : L} (h : z ∈ A₁.U) : UA z ((-v^2) / c z) := by
  by_cases h₀ : z ∈ A₀.U
  · simpa [c,h₀] using ua_neg (ua_pow (v_unit h₀ h) 2)
  · simpa [c,h₀, v, parameter_ne_zero] using ua_one z

theorem f_finite {z : L} (h : z ∈ A₀.U) : UA z (A₀.value q / f z) := by
  simpa only [f,h,↓reduceIte,value_q,div_self d_ne_zero] using ua_one z

theorem f_recip {z : L} (h : z ∈ A₁.U) : UA z (A₁.value q / f z) := by
  by_cases h₀ : z ∈ A₀.U
  · simpa only [f,h₀,↓reduceIte,recip_q,mul_div_cancel_right₀ _ d_ne_zero] using ua_neg (ua_pow (v_unit h₀ h) 3)
  · have hn : A₁.value q ≠ 0 := by
      rw [recip_q]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero parameter_ne_zero))) d_ne_zero
    simpa only [f,h₀,↓reduceIte,div_self hn] using ua_one z

def s : Fin 2 → L.functionField := ![1,t]
def r : Fin 1 → L.functionField := fun _ => d

theorem frames (z : L) :
    ∃ u, ((∀ i, u * s i ∈ LR z) ∧ ∃ i, UA z (u * s i)) ∧
      ((∀ i, u * (c z / f z) ^ 1 * r i ∈ LR z) ∧ ∃ i, UA z (u * (c z / f z) ^ 1 * r i)) := by
  have hr (i : Fin 1) : weight z * (c z / f z) ^ 1 * r i = 1 := by
    rw [ratio,pow_one]
    dsimp only [r]
    calc
      _ = (weight z * d)⁻¹ * (weight z * d) := by ac_rfl
      _ = 1 := inv_mul_cancel₀ (mul_ne_zero (weight_ne_zero z) d_ne_zero)
  refine ⟨weight z, ?_, ⟨fun i => hr i ▸ (LR z).one_mem, 0, hr 0 ▸ ua_one z⟩⟩
  by_cases h : z ∈ A₀.U
  · simp only [weight,h,↓reduceIte]
    refine ⟨?_,0,by simpa [s] using ua_one z⟩
    intro i
    fin_cases i
    · simp [s]
    · simpa [s] using A₀.regular X z h
  · simp only [weight,h,↓reduceIte]
    have H : v*t = 1 := inv_mul_cancel₀ parameter_ne_zero
    refine ⟨?_, 1, ?_⟩
    · intro i
      fin_cases i
      · simpa [s] using v_regular (other_chart h)
      · simp [s,H]
    · simpa [s,H] using ua_one z

end
end PsiFibre.Model
