import Mathlib
import Conjectures.Erdos.Ms19OrbitDiscriminant
import Conjectures.Erdos.Ms19HeightProduct
import Conjectures.Erdos.Ms19ReturnResolution

/-!
The parameter bound from the gap is needed only off the exceptional hypersurface.
Multiply its height polynomial by the exceptional polynomial to include all roots.
-/

noncomputable section

namespace Ms19Param

open IntermediateField Polynomial

abbrev Key := ℕ × ℕ × ℕ

def readPoly (l : List ℤ) :=
  l.foldr (fun a p => C (a : ℚ) + X * p) (0 : Polynomial ℚ)

def Long (D m n : ℕ) : Prop :=
  1 ≤ n ∧ (2*D+2 ≤ n ∨ 2*D+3+(if n=2 then 1 else 0) ≤ m+n)

def orbit {K : Type} [Field K] (c z : K) (i : ℕ) := (fun w : K => w^2+c)^[i] z

def ExactAt {K : Type} [Field K] (c z : K) (m n : ℕ) : Prop :=
  orbit c z (m+n) = orbit c z m ∧ Set.InjOn (orbit c z) (Set.Iio (m+n))

def Small (D : ℕ) (c z : ℂ) : Prop :=
  let E := adjoin ℚ ({c,z} : Set ℂ)
  FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ D

def height {K : Type} [Field K] [NumberField K] (c : K) : ℝ :=
  Height.logHeight₁ c / (Module.finrank ℚ K : ℝ)

def disc (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)

def error (D : ℕ) : ℝ :=
  ((D : ℝ)-1) * (2 * Real.log (2 * (1 + (D : ℝ)^2)) + Real.log 2)

def Gap : Prop :=
  ∃ U H : Key → ℕ, ∃ Q : Key → List ℤ,
    Computable U ∧ Computable H ∧ Computable Q ∧
    ∀ D m n : ℕ, 1 ≤ D → Long D m n →
    let b := (D,m,n)
    0 < U b ∧ readPoly (Q b) ≠ 0 ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
    ∀ c z : K, adjoin ℚ ({c,z} : Set K) = ⊤ →
    orbit c z (m+n) = orbit c z m → Set.InjOn (orbit c z) (Set.Iio (m+n)) →
    aeval c (readPoly (Q b)) ≠ 0 →
    ((D : ℝ)-1+1/(U b : ℝ)) * height c ≤ disc K + (H b : ℝ)

def Cover : Prop :=
  ∃ F : Key → List ℤ, Computable F ∧
    ∀ D m n : ℕ, 1 ≤ D → Long D m n →
    readPoly (F (D,m,n)) ≠ 0 ∧ ∀ c z : ℂ,
      Small D c z → ExactAt c z m n → aeval c (readPoly (F (D,m,n))) = 0

section Orbits

variable {K : Type} [Field K] {c z : K} {m n : ℕ}

theorem finite_orbit (h : ExactAt c z m n) (hn : 1 ≤ n) : (Set.range (orbit c z)).Finite := by
  apply ((Set.finite_Iio (m+n)).image (orbit c z)).subset
  rintro _ ⟨i,rfl⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < m+n
    · exact ⟨i,hi,rfl⟩
    have eq : orbit c z i = orbit c z (i-n) := by
      let f (x : K) := x^2+c
      calc
        _ = orbit c z ((i-(m+n))+(m+n)) := by rw [Nat.sub_add_cancel (by omega)]
        _ = f^[i-(m+n)] (orbit c z (m+n)) := Function.iterate_add_apply f _ _ z
        _ = f^[i-(m+n)] (orbit c z m) := by rw [h.1]
        _ = orbit c z ((i-(m+n))+m) := (Function.iterate_add_apply f _ _ z).symm
        _ = orbit c z (i-n) := by rw [show i-(m+n)+m = i-n by omega]
    rw [eq]
    exact ih (i-n) (by omega)

variable [CharZero K] {F : Type} [Field F] [CharZero F]

theorem map_exact (σ : K →ₐ[ℚ] F) :
    ExactAt (σ c) (σ z) m n ↔ ExactAt c z m n := by
  have hs : Function.Semiconj σ (fun w => w^2+c) (fun w => w^2+σ c) := by
    intro w
    simp only [map_add,map_pow]
  have he (i : ℕ) : orbit (σ c) (σ z) i = σ (orbit c z i) :=
    (hs.iterate_right i z).symm
  unfold ExactAt Set.InjOn
  have inj (x y : K) : σ x = σ y ↔ x = y := σ.injective.eq_iff
  simp only [he,inj]

end Orbits

theorem in_generated {D m n : ℕ} {c z : ℂ} (sm : Small D c z) (ex : ExactAt c z m n)
    {p : Prop}
    (use : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ x y : K, adjoin ℚ ({x,y} : Set K) = ⊤ → ExactAt x y m n →
      ∀ σ : K →ₐ[ℚ] ℂ, σ x = c → σ y = z → p) : p := by
  let E := adjoin ℚ ({c,z} : Set ℂ)
  let : FiniteDimensional ℚ E := sm.1
  let : NumberField E := NumberField.of_module_finite ℚ E
  let x : E := ⟨c, subset_adjoin ℚ _ (Set.mem_insert c _)⟩
  let y : E := ⟨z, subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton z))⟩
  have gen : adjoin ℚ ({x,y} : Set E) = ⊤ := by
    apply lift_injective E
    rw [lift_adjoin,lift_top,Set.image_insert_eq,Set.image_singleton]
  exact use E sm.2 x y gen ((map_exact E.val).mp ex) E.val rfl rfl

/-- A coarse integer bound for the additive term in the orbit discriminant estimate. -/
def budget (D : ℕ) : ℕ := D * (2*(2*(1+D*D))+2)

theorem error_le {D : ℕ} (hD : 1 ≤ D) : error D ≤ (budget D : ℝ) := by
  unfold error budget
  push_cast
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ)*(1+(D:ℝ)^2))
  have h₂ := Real.log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ))
  calc
    _ ≤ ((D:ℝ)-1) * (2*(2*(1+(D:ℝ)*D))+2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (sub_nonneg.mpr hd)
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)

open Primrec in
theorem budget_prim : Primrec budget :=
  nat_mul.comp Primrec.id (nat_add.comp (nat_mul.comp (const 2)
    (nat_mul.comp (const 2) (nat_add.comp (const 1) (nat_mul.comp Primrec.id Primrec.id))))
    (const 2))

theorem cancel_slope {D u h : ℕ} {x δ : ℝ} (hD : 1 ≤ D) (hu : 0 < u)
    (lo : ((D:ℝ)-1+1/(u:ℝ))*x ≤ δ + (h:ℝ))
    (hi : δ ≤ ((D:ℝ)-1)*x + error D) :
    x ≤ ((u*(h + budget D) : ℕ) : ℝ) := by
  have hp : (0:ℝ) < u := by exact_mod_cast hu
  have t : x/u ≤ (h:ℝ) + (budget D:ℝ) := by
    rw [add_mul,div_mul_eq_mul_div,one_mul] at lo
    linarith only [lo,hi,error_le hD]
  push_cast
  rw [mul_comm]
  exact (div_le_iff₀ hp).mp t

def timesCode (l s : List ℤ) : List ℤ :=
  (ReturnCode.mul (ReturnCode.input l) (ReturnCode.input s)).map ReturnCode.diff

open Primrec in
theorem timesCode_prim : Primrec₂ timesCode := by
  apply Primrec₂.mk
  exact list_map (g := fun _ => ReturnCode.diff)
    (ReturnCode.mul_prim.comp (ReturnCode.input_prim.comp fst) (ReturnCode.input_prim.comp snd))
    (Primrec₂.mk (ReturnCode.diff_prim.comp snd))

theorem read_times (l s : List ℤ) :
    readPoly (timesCode l s) = readPoly l * readPoly s := by
  change ReturnCode.fromList (timesCode l s) = ReturnCode.fromList l * ReturnCode.fromList s
  rw [timesCode,ReturnCode.fromList_output,ReturnCode.fromList_input l,
    ReturnCode.fromList_input s,ReturnCode.poly,ReturnCode.pol_mul,Polynomial.map_mul]
  rfl

theorem upper_disc {D m n : ℕ} {K : Type} [Field K] [NumberField K] {c z : K}
    (hD : 1 ≤ D) (hK : Module.finrank ℚ K ≤ D) (gen : adjoin ℚ ({c,z} : Set K) = ⊤)
    (ex : ExactAt c z m n) (hn : 1 ≤ n) :
    disc K ≤ ((D:ℝ)-1) * height c + error D :=
  Conjectures.Erdos.Ms19OrbitDiscriminant K D hD hK c z (finite_orbit ex hn) gen

theorem cover_of_gap (gap : Gap) : Cover := by
  obtain ⟨U,H,Q,hU,hH,hQ,hg⟩ := gap
  obtain ⟨P,hP,hp⟩ := Conjectures.Erdos.Ms19HeightProduct
  let N := fun b : Key => U b * (H b + budget b.1)
  have hN : Computable N := Primrec.nat_mul.to_comp.comp hU
    (Primrec.nat_add.to_comp.comp hH (budget_prim.to_comp.comp Computable.fst))
  refine ⟨fun b => timesCode (Q b) (P (b.1,N b)),
    timesCode_prim.to_comp.comp hQ (hP.comp (Computable.fst.pair hN)),?_⟩
  intro D m n hD hl
  let b := (D,m,n)
  obtain ⟨hu,hq,low⟩ := hg D m n hD hl
  obtain ⟨hp0,hroot⟩ := hp D (N b) hD
  rw [read_times]
  refine ⟨mul_ne_zero hq hp0,?_⟩
  intro c z sm ex
  apply in_generated sm ex
  intro K _ _ hK x y gen hxy σ hx _
  rw [← hx,aeval_algHom_apply,map_mul (aeval x)]
  suffices aeval x (readPoly (Q b)) * aeval x (readPoly (P (D,N b))) = 0 by
    exact (congrArg σ this).trans (map_zero σ)
  by_cases hxq : aeval x (readPoly (Q b)) = 0
  · exact mul_eq_zero_of_left hxq _
  have l := low K hK x y gen hxy.1 hxy.2 hxq
  have u := upper_disc hD hK gen hxy hl.1
  exact mul_eq_zero_of_right _ (hroot K hK x (cancel_slope hD hu l u))

end Ms19Param

end
