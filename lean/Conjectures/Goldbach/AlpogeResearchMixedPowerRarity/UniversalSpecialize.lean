import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.IncidenceCountOf
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.ChartDeriv

/- UniversalRing -/
section

/-! A finite set of coordinate functions on all regular incidence data.
The support is fixed, while coefficients and integer weights vary. -/

noncomputable section
namespace MixPow.Family
open MvPolynomial

variable {ι : Type}

structure Sample (U : Finset (Option ι →₀ ℕ)) where
  n : ℕ
  a : Slot → ℕ
  b : Slot → ℕ
  h : Rep n a b
  t : ℂ
  ht : t^6 = (n:ℂ)
  f : Eqns ι ℂ
  hf : ∀ j, (f j).support ⊆ U
  u : Slot → ℤ
  r : ι → ℂ
  reg : Regular f r (Sum.elim (fun i => (a i:ℂ)) (fun i => (b i:ℂ)))
  normal : Normal (fun i => (a i:ℂ)) (fun i => (b i:ℂ)) (fun i => (u i:ℂ))
    (tangent f r (Sum.elim (fun i => (a i:ℂ)) (fun i => (b i:ℂ))))

variable (U : Finset (Option ι →₀ ℕ))

abbrev Param := (Col × ↥U) ⊕ Slot
abbrev Axis := Param U ⊕ Fin 3 ⊕ (Fin 3 × Slot) ⊕ ι ⊕ Col ⊕ (ι × Col)

def params (f : Eqns ι ℂ) (u : Slot → ℤ) : Param U → ℂ :=
  Sum.elim (fun p => (f p.1).coeff p.2.val) (fun i => (u i : ℂ))

def sampleZ (s : Sample U) : Col → ℂ :=
  Sum.elim (fun i => (s.a i:ℂ)) (fun i => (s.b i:ℂ))

def coordinate (k : Axis U) (s : Sample U) : ℂ :=
  match k with
  | .inl p => params U s.f s.u p
  | .inr (.inl i) => ![(s.n:ℂ), s.t, s.t⁻¹] i
  | .inr (.inr (.inl (i,l))) => ![(s.a l:ℂ), (s.b l:ℂ), (s.a l:ℂ)⁻¹] i
  | .inr (.inr (.inr (.inl k))) => s.r k
  | .inr (.inr (.inr (.inr (.inl j)))) =>
    (eval (ins (sampleZ U s j) s.r) (pderiv none (s.f j)))⁻¹
  | .inr (.inr (.inr (.inr (.inr (k,j))))) => tangent s.f s.r (sampleZ U s) k j

def ringOf : Subalgebra ℂ (Sample U → ℂ) :=
  Algebra.adjoin ℂ (Set.range (coordinate U))

abbrev Alg := ↥(ringOf U)

instance [Finite ι] : Algebra.FiniteType ℂ (Alg U) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range (coordinate U))

def gen (k : Axis U) : Alg U :=
  ⟨coordinate U k, Algebra.subset_adjoin ⟨k,rfl⟩⟩

def param (p : Param U) := gen U (.inl p)
def num := gen U (.inr (.inl 0))
def root := gen U (.inr (.inl 1))
def invRoot := gen U (.inr (.inl 2))
def left (i : Slot) := gen U (.inr (.inr (.inl (0,i))))
def right (i : Slot) := gen U (.inr (.inr (.inl (1,i))))
def invLeft (i : Slot) := gen U (.inr (.inr (.inl (2,i))))
def point (k : ι) := gen U (.inr (.inr (.inr (.inl k))))
def invJac (j : Col) := gen U (.inr (.inr (.inr (.inr (.inl j)))))
def jet (k : ι) (j : Col) := gen U (.inr (.inr (.inr (.inr (.inr (k,j))))))

variable {U}

def ev (s : Sample U) : Alg U →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : Sample U => ℂ) s).comp (ringOf U).val

theorem ext {x y : Alg U} (h : ∀ s, ev s x = ev s y) : x = y :=
  Subtype.ext (funext fun s => h s)

theorem inv_root : invRoot U * root U = 1 := by
  apply ext
  intro s
  exact inv_mul_cancel₀ (Ell.root_ne_zero s.h s.ht)

theorem root_pow : num U = (root U)^6 := by
  apply ext
  intro s
  rw [map_pow]
  exact s.ht.symm

theorem equation (i : Slot) : left U i ^ 2 + right U i ^ 3 = num U := by
  apply ext
  intro s
  rw [map_add, map_pow, map_pow]
  change (s.a i:ℂ)^2 + (s.b i:ℂ)^3 = (s.n:ℂ)
  exact_mod_cast s.h.eqn i

theorem inv_left (i : Slot) : invLeft U i * left U i = 1 := by
  apply ext
  intro s
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (s.h.ha i).ne' : (s.a i:ℂ) ≠ 0)

end MixPow.Family

end

end

/- UniversalChart -/
section

/-! Polynomial identities in the incidence algebra. Inverses are recorded as
coordinates so no localization argument is needed when specializing. -/

noncomputable section
namespace MixPow.Family
open MvPolynomial

variable {ι : Type} (U : Finset (Option ι →₀ ℕ))

def polys : Eqns ι (Alg U) := fun j =>
  ∑ m : ↥U, monomial m.val (param U (.inl (j,m)))

def value (j : Col) (p : MvPolynomial (Option ι) (Alg U)) : Alg U :=
  eval (ins (Sum.elim (left U) (right U) j) (point U)) p

variable {U} {K : Type} [Field K] [Algebra ℂ K]

theorem map_polys (φ : Alg U →ₐ[ℂ] K) (f : Eqns ι K) (hf : ∀ j, (f j).support ⊆ U)
    (hc : ∀ (j : Col) (m : ↥U), φ (param U (.inl (j,m))) = (f j).coeff m.val)
    (j : Col) : MvPolynomial.map φ.toRingHom (polys U j) = f j := by
  classical
  unfold polys
  rw [map_sum]
  calc
    _ = ∑ m : ↥U, monomial m.val ((f j).coeff m.val) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_monomial]
      exact congrArg (monomial m.val) (hc j m)
    _ = ∑ m ∈ U, monomial m ((f j).coeff m) :=
      Finset.sum_coe_sort U (fun m => monomial m ((f j).coeff m))
    _ = ∑ m ∈ (f j).support, monomial m ((f j).coeff m) := by
      refine (Finset.sum_subset (hf j) ?_).symm
      intro m _ hn
      rw [notMem_support_iff.mp hn, map_zero]
    _ = f j := (as_sum (f j)).symm

theorem map_value (φ : Alg U →ₐ[ℂ] K) (j : Col) (p : MvPolynomial (Option ι) (Alg U)) :
    φ (value U j p) = eval (ins (Sum.elim (φ ∘ left U) (φ ∘ right U) j) (φ ∘ point U))
      (MvPolynomial.map φ.toRingHom p) := by
  have he : φ.toRingHom ∘ ins (Sum.elim (left U) (right U) j) (point U) =
      ins (Sum.elim (φ ∘ left U) (φ ∘ right U) j) (φ ∘ point U) := by
    funext m
    cases m <;> cases j <;> rfl
  exact (MvPolynomial.map_eval φ.toRingHom _ p).trans (by rw [he])

theorem ev_polys (s : Sample U) (j : Col) :
    MvPolynomial.map (ev s).toRingHom (polys U j) = s.f j :=
  map_polys (ev s) s.f s.hf (fun _ _ => rfl) j

theorem vanishes (j : Col) : value U j (polys U j) = 0 := by
  apply ext
  intro s
  rw [map_value, ev_polys, map_zero]
  exact s.reg.zero j

theorem jac_unit (j : Col) : invJac U j * value U j (pderiv none (polys U j)) = 1 := by
  apply ext
  intro s
  rw [map_mul, map_value, ← pderiv_map, ev_polys, map_one]
  exact inv_mul_cancel₀ (s.reg.nz j)

theorem jet_mul (k : ι) (j : Col) :
    jet U k j * value U j (pderiv none (polys U j)) =
      -value U j (pderiv (some k) (polys U j)) := by
  apply ext
  intro s
  rw [map_mul, map_neg, map_value, map_value, ← pderiv_map, ← pderiv_map, ev_polys]
  exact div_mul_cancel₀ _ (s.reg.nz j)

theorem normal_coord (k : ι) :
    (∑ i, param U (.inr i) *
      (2 * right U i * jet U k (.inl i) - 3 * left U i * jet U k (.inr i))) = 0 := by
  apply ext
  intro s
  simp only [map_sum,map_mul,map_ofNat,map_sub,map_zero]
  exact s.normal k

end MixPow.Family

end

end

/- UniversalSpecialize -/
section

/-! Specialize the universal identities to field points in a single fiber.
The coefficients on that fiber are complex constants, so the defining
equations and the normal relation give the required differential identity. -/

noncomputable section
namespace MixPow.Family
open MvPolynomial

variable {ι : Type} {U : Finset (Option ι →₀ ℕ)} {K : Type} [Field K] [Algebra ℂ K]
  (φ : Alg U →ₐ[ℂ] K)

def charts : Eqns ι K := fun j => MvPolynomial.map φ.toRingHom (polys U j)

theorem regular_map : Regular (charts φ) (φ ∘ point U) (Sum.elim (φ ∘ left U) (φ ∘ right U)) := by
  constructor
  · intro j
    rw [charts, ← map_value, vanishes, map_zero]
  · intro j
    have he := congrArg φ (jac_unit (U := U) j)
    rw [map_mul, map_value, ← pderiv_map, map_one] at he
    exact right_ne_zero_of_mul_eq_one he

theorem jet_map (k : ι) (j : Col) : φ (jet U k j) =
    tangent (charts φ) (φ ∘ point U) (Sum.elim (φ ∘ left U) (φ ∘ right U)) k j := by
  rw [tangent, Matrix.of_apply]
  apply (eq_div_iff ((regular_map φ).nz j)).mpr
  have he := congrArg φ (jet_mul (U := U) k j)
  rw [map_mul, map_neg, map_value, map_value, ← pderiv_map, ← pderiv_map] at he
  exact he

variable {f : Eqns ι ℂ} {u : Slot → ℤ}

theorem normal_map (hp : ∀ i, φ (param U i) = algebraMap ℂ K (params U f u i)) :
    Normal (φ ∘ left U) (φ ∘ right U) (fun i => (u i:K))
      (tangent (charts φ) (φ ∘ point U) (Sum.elim (φ ∘ left U) (φ ∘ right U))) := by
  have hwt (i : Slot) : φ (param U (.inr i)) = (u i:K) := by
    rw [hp]
    exact map_intCast (algebraMap ℂ K) (u i)
  intro k
  have he := congrArg φ (normal_coord (U := U) k)
  simp only [map_sum, map_mul, map_ofNat, map_sub, map_zero, hwt, jet_map] at he
  exact he

theorem equation_map (hf : ∀ j, (f j).support ⊆ U)
    (hp : ∀ i, φ (param U i) = algebraMap ℂ K (params U f u i)) (j : Col) :
    charts φ j = MvPolynomial.map (algebraMap ℂ K) (f j) := by
  refine map_polys φ (fun j => MvPolynomial.map (algebraMap ℂ K) (f j))
    (fun j => (support_map_subset _ _).trans (hf j)) ?_ j
  intro j m
  rw [coeff_map]
  exact hp (.inl (j,m))

theorem specialize [Fintype ι] (hf : ∀ j, (f j).support ⊆ U)
    (hp : ∀ i, φ (param U i) = algebraMap ℂ K (params U f u i)) :
    φ (invRoot U) * φ (root U) = 1 ∧ φ (num U) = (φ (root U))^6 ∧
    (∀ i, φ (left U i)^2 + φ (right U i)^3 = φ (num U)) ∧
    (∀ i, φ (left U i) ≠ 0) ∧ ∀ d : Derivation ℂ K K,
      (∑ i, (u i:K) *
        (2*φ (right U i)*d (φ (left U i)) - 3*φ (left U i)*d (φ (right U i)))) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, inv_root, map_one]
  · rw [root_pow, map_pow]
  · intro i
    rw [← map_pow, ← map_pow, ← map_add, equation]
  · intro i
    apply right_ne_zero_of_mul_eq_one (a := φ (invLeft U i))
    rw [← map_mul, inv_left, map_one]
  · intro d
    refine (normal_map φ hp).deriv (regular_map φ) d ?_
    intro j m
    rw [equation_map φ hf hp, coeff_map, d.map_algebraMap]

end MixPow.Family

end

end
