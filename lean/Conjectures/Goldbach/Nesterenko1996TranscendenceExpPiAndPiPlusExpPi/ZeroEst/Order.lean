import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.Bezout
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.InvariantIdeals
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-!
# Power-Series Order of Chow Forms along `(1, P(q), Q(q), R(q))`

For an admissible prime `𝔭 ⊂ ℂ[z][X₀, X₁, X₂, X₃]` of dimension `m`, we evaluate its Chow form
`F_𝔭(u^{(0)}, ..., u^{(m)})` at generic skew-symmetric hyperplanes `u^{(j)} = S^{(j)} γ` passing
through `γ = (1, P(q), Q(q), R(q)) : Fin 4 → PowerSeries ℂ`.

Part 1 proves:
1. `skewVec` algebra identities (self-orthogonality, skew-symmetry, 6-Plücker expansion).
2. `psPolyOrd`: `q`-adic order on `MvPolynomial σ (PowerSeries ℂ)` with exact additivity
   `psPolyOrd_mul` and specialization monotonicity.
3. `evalPQR4_injective_of_isHomogeneous`: injecting homogeneous `ℂ[z][X]` into `PowerSeries ℂ`.
4. `evalSkew_indep_u0_ord_le`: for any nonzero `H ∈ R1 (Polynomial ℂ) m` independent of `u_{j,0}`,
   `psPolyOrd (evalSkew m H) ≤ polyZDeg H`.
5. `evalSkew_chowForm_ne_zero`: `evalSkew (m + 1) (chowForm h𝔭 hdim) ≠ 0`, so `chowOrd h𝔭 hdim`
   is well-defined and finite.
-/

namespace Nesterenko1996.ZeroEst

open MvPolynomial Nesterenko1996.ChowForm

section SkewMatrix

/-- Action of a generic `4 × 4` skew-symmetric matrix with upper-triangular entries `s : Fin 6 → A`
`(s₀₁, s₀₂, s₀₃, s₁₂, s₁₃, s₂₃)` on a projective 4-vector `v : Fin 4 → A`. -/
def skewVec {A : Type*} [Ring A] (s : Fin 6 → A) (v : Fin 4 → A) : Fin 4 → A
  | 0 => s 0 * v 1 + s 1 * v 2 + s 2 * v 3
  | 1 => -(s 0 * v 0) + s 3 * v 2 + s 4 * v 3
  | 2 => -(s 1 * v 0) - s 3 * v 1 + s 5 * v 3
  | 3 => -(s 2 * v 0) - s 4 * v 1 - s 5 * v 2

lemma skewVec_dot_eq {A : Type*} [CommRing A] (s : Fin 6 → A) (v w : Fin 4 → A) :
    ∑ k : Fin 4, skewVec s v k * w k =
      s 0 * (v 1 * w 0 - v 0 * w 1) +
      s 1 * (v 2 * w 0 - v 0 * w 2) +
      s 2 * (v 3 * w 0 - v 0 * w 3) +
      s 3 * (v 2 * w 1 - v 1 * w 2) +
      s 4 * (v 3 * w 1 - v 1 * w 3) +
      s 5 * (v 3 * w 2 - v 2 * w 3) := by
  rw [Fin.sum_univ_four]
  simp only [skewVec]
  ring

lemma skewVec_dot_self {A : Type*} [CommRing A] (s : Fin 6 → A) (v : Fin 4 → A) :
    ∑ k : Fin 4, skewVec s v k * v k = 0 := by
  rw [skewVec_dot_eq]
  ring

lemma skewVec_dot_skew {A : Type*} [CommRing A] (s : Fin 6 → A) (v w : Fin 4 → A) :
    ∑ k : Fin 4, skewVec s v k * w k = - ∑ k : Fin 4, skewVec s w k * v k := by
  rw [skewVec_dot_eq, skewVec_dot_eq]
  ring

lemma skewVec_map {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (s : Fin 6 → A) (v : Fin 4 → A) (k : Fin 4) :
    f (skewVec s v k) = skewVec (fun r => f (s r)) (fun j => f (v j)) k := by
  fin_cases k <;> simp [skewVec]

end SkewMatrix

section PowerSeriesPolyOrder

/-- The `q`-adic order of a multivariate polynomial over `PowerSeries ℂ` (minimum `PowerSeries.order`
over its nonzero coefficients; `0` for the zero polynomial). -/
noncomputable def psPolyOrd {σ : Type*} (f : MvPolynomial σ (PowerSeries ℂ)) : ℕ :=
  if h : f.support.Nonempty then
    (f.support.inf' h fun e => (f.coeff e).order).toNat
  else 0

lemma psPolyOrd_eq_zero_of_zero {σ : Type*} : psPolyOrd (0 : MvPolynomial σ (PowerSeries ℂ)) = 0 := by
  simp [psPolyOrd]

lemma order_ne_top_of_mem_support {σ : Type*} {f : MvPolynomial σ (PowerSeries ℂ)}
    {e : σ →₀ ℕ} (he : e ∈ f.support) : (f.coeff e).order ≠ ⊤ := by
  intro htop
  exact Finsupp.mem_support_iff.mp he (PowerSeries.order_eq_top.mp htop)

lemma psPolyOrd_le_order {σ : Type*} {f : MvPolynomial σ (PowerSeries ℂ)}
    (hf : f ≠ 0) (e : σ →₀ ℕ) : (psPolyOrd f : ℕ∞) ≤ (f.coeff e).order := by
  by_cases he : e ∈ f.support
  · have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
    rw [psPolyOrd, show (if h : f.support.Nonempty then (f.support.inf' h fun e => (f.coeff e).order).toNat else 0) =
      (f.support.inf' hne fun e => (f.coeff e).order).toNat from by simp [hne]]
    set m := f.support.inf' hne fun u => (f.coeff u).order
    have hm_le : m ≤ (f.coeff e).order := Finset.inf'_le _ he
    have hm_ne : m ≠ ⊤ := ne_top_of_le_ne_top (order_ne_top_of_mem_support he) hm_le
    rw [ENat.natCast_toNat hm_ne]
    exact hm_le
  · rw [Finsupp.notMem_support_iff.mp he, PowerSeries.order_zero]
    exact le_top

lemma exists_mem_support_order_eq {σ : Type*} {f : MvPolynomial σ (PowerSeries ℂ)} (hf : f ≠ 0) :
    ∃ e ∈ f.support, (f.coeff e).order = (psPolyOrd f : ℕ∞) := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun u => (f.coeff u).order)
  refine ⟨e, he, ?_⟩
  rw [psPolyOrd, show (if h : f.support.Nonempty then (f.support.inf' h fun e => (f.coeff e).order).toNat else 0) =
    (f.support.inf' hne fun e => (f.coeff e).order).toNat from by simp [hne], hmin]
  exact (ENat.natCast_toNat (order_ne_top_of_mem_support he)).symm

lemma psPolyOrd_eq_of_le_and_exists {σ : Type*} {f : MvPolynomial σ (PowerSeries ℂ)} (hf : f ≠ 0)
    {n : ℕ} (hle : ∀ e, (n : ℕ∞) ≤ (f.coeff e).order)
    (hex : ∃ e ∈ f.support, (f.coeff e).order = (n : ℕ∞)) : psPolyOrd f = n := by
  obtain ⟨e₀, _, he₀⟩ := hex
  have h1 : (psPolyOrd f : ℕ∞) ≤ (n : ℕ∞) := he₀ ▸ psPolyOrd_le_order hf e₀
  obtain ⟨e₁, _, he₁⟩ := exists_mem_support_order_eq hf
  have h2 : (n : ℕ∞) ≤ (psPolyOrd f : ℕ∞) := he₁ ▸ hle e₁
  exact_mod_cast le_antisymm h1 h2

lemma psPolyOrd_C {σ : Type*} (s : PowerSeries ℂ) :
    psPolyOrd (MvPolynomial.C s : MvPolynomial σ (PowerSeries ℂ)) = s.order.toNat := by
  classical
  by_cases hs : s = 0
  · subst hs; simp [psPolyOrd]
  · have hC : (MvPolynomial.C s : MvPolynomial σ (PowerSeries ℂ)) ≠ 0 :=
      fun h0 => hs (MvPolynomial.C_eq_zero.mp h0)
    refine psPolyOrd_eq_of_le_and_exists hC ?_ ?_
    · intro e
      rw [MvPolynomial.coeff_C]
      split_ifs
      · rw [ENat.natCast_toNat (PowerSeries.order_eq_top.not.mpr hs)]
      · rw [PowerSeries.order_zero]; exact le_top
    · refine ⟨0, MvPolynomial.mem_support_iff.mpr (by simpa using hs), ?_⟩
      rw [MvPolynomial.coeff_C, ite_eq_left_iff.mpr (fun h => (h rfl).elim),
        ENat.natCast_toNat (PowerSeries.order_eq_top.not.mpr hs)]

/-- Exact additivity (Gauss's lemma) for `psPolyOrd` over the domain `PowerSeries ℂ`. -/
lemma psPolyOrd_mul {σ : Type*} {f g : MvPolynomial σ (PowerSeries ℂ)}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    psPolyOrd (f * g) = psPolyOrd f + psPolyOrd g := by
  classical
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  -- Lower bound: every coefficient of `f * g` has order ≥ `psPolyOrd f + psPolyOrd g`
  have hle : ∀ e : σ →₀ ℕ, ((psPolyOrd f + psPolyOrd g : ℕ) : ℕ∞) ≤ ((f * g).coeff e).order := by
    intro e
    rw [MvPolynomial.coeff_mul]
    have hsum : ∀ s : Finset ((σ →₀ ℕ) × (σ →₀ ℕ)),
        ((psPolyOrd f + psPolyOrd g : ℕ) : ℕ∞) ≤
          (∑ ab ∈ s, f.coeff ab.1 * g.coeff ab.2).order := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert ab s hab ih =>
        rw [Finset.sum_insert hab]
        refine le_trans ?_ (PowerSeries.min_order_le_order_add _ _)
        refine le_min ?_ ih
        rw [PowerSeries.order_mul, Nat.cast_add]
        exact add_le_add (psPolyOrd_le_order hf ab.1) (psPolyOrd_le_order hg ab.2)
    exact hsum _
  -- Exact equality at the product of minimal-order `ℂ`-slices (in `MvPolynomial σ ℂ`, which is a domain!)
  let sliceC : MvPolynomial σ (PowerSeries ℂ) → ℕ → MvPolynomial σ ℂ := fun p k =>
    ∑ e ∈ p.support, MvPolynomial.monomial e (PowerSeries.coeff k (p.coeff e))
  have hslice_coeff : ∀ (p : MvPolynomial σ (PowerSeries ℂ)) (k : ℕ) (e : σ →₀ ℕ),
      (sliceC p k).coeff e = PowerSeries.coeff k (p.coeff e) := by
    intro p k e
    change (MvPolynomial.lcoeff ℂ e) (sliceC p k) = _
    dsimp only [sliceC]
    rw [map_sum]
    by_cases he : e ∈ p.support
    · rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr fun h => (h rfl).elim]
      · intro u _ hne
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun h => (hne h).elim]
      · intro hnot; exact (hnot he).elim
    · rw [Finset.sum_eq_zero]
      · rw [Finsupp.notMem_support_iff.mp he, map_zero]
      · intro u hu
        have hne : u ≠ e := fun h => he (h ▸ hu)
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun h => (hne h).elim]
  have hslice_ne : ∀ (p : MvPolynomial σ (PowerSeries ℂ)), p ≠ 0 → sliceC p (psPolyOrd p) ≠ 0 := by
    intro p hp h0
    obtain ⟨e, he, he_ord⟩ := exists_mem_support_order_eq hp
    have hc := congr_arg (fun q : MvPolynomial σ ℂ => q.coeff e) h0
    rw [hslice_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hcoeff_ne : PowerSeries.coeff (psPolyOrd p) (p.coeff e) ≠ 0 := by
      have h1 := PowerSeries.coeff_order (φ := p.coeff e) (Finsupp.mem_support_iff.mp he)
      have h2 : (p.coeff e).order.toNat = psPolyOrd p := by rw [he_ord]; rfl
      rwa [h2] at h1
    exact hcoeff_ne hc
  have hprod_slice_ne : sliceC f (psPolyOrd f) * sliceC g (psPolyOrd g) ≠ 0 :=
    mul_ne_zero (hslice_ne f hf) (hslice_ne g hg)
  obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hprod_slice_ne
  have hcoeff_eq : PowerSeries.coeff (psPolyOrd f + psPolyOrd g) ((f * g).coeff e₀) =
      (sliceC f (psPolyOrd f) * sliceC g (psPolyOrd g)).coeff e₀ := by
    rw [MvPolynomial.coeff_mul, map_sum, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [hslice_coeff, hslice_coeff, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (psPolyOrd f, psPolyOrd g)]
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = psPolyOrd f + psPolyOrd g := by simpa using hij
      by_cases hi : ij.1 < psPolyOrd f
      · have h0 : PowerSeries.coeff ij.1 (f.coeff ab.1) = 0 :=
          PowerSeries.coeff_of_lt_order ij.1 (lt_of_lt_of_le (Nat.cast_lt.mpr hi)
            (psPolyOrd_le_order hf ab.1))
        rw [h0, zero_mul]
      · have hj : ij.2 < psPolyOrd g := by
          have : ij.1 ≠ psPolyOrd f ∨ ij.2 ≠ psPolyOrd g := by
            by_contra hall; push Not at hall
            exact hne (Prod.ext hall.1 hall.2)
          omega
        have h0 : PowerSeries.coeff ij.2 (g.coeff ab.2) = 0 :=
          PowerSeries.coeff_of_lt_order ij.2 (lt_of_lt_of_le (Nat.cast_lt.mpr hj)
            (psPolyOrd_le_order hg ab.2))
        rw [h0, mul_zero]
    · intro hnot; exact (hnot (by simp)).elim
  have hc_ne : PowerSeries.coeff (psPolyOrd f + psPolyOrd g) ((f * g).coeff e₀) ≠ 0 := by
    rw [hcoeff_eq]; exact Finsupp.mem_support_iff.mp he₀
  have hfg_e₀_ne : (f * g).coeff e₀ ≠ 0 := fun h0 => hc_ne (by rw [h0, map_zero])
  have hord_eq : ((f * g).coeff e₀).order = ((psPolyOrd f + psPolyOrd g : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ (hle e₀)
    exact PowerSeries.order_le (psPolyOrd f + psPolyOrd g) hc_ne
  exact psPolyOrd_eq_of_le_and_exists hfg hle ⟨e₀, Finsupp.mem_support_iff.mpr hfg_e₀_ne, hord_eq⟩

lemma psPolyOrd_prod {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ (PowerSeries ℂ))
    (h : ∀ i ∈ s, f i ≠ 0) :
    psPolyOrd (∏ i ∈ s, f i) = ∑ i ∈ s, psPolyOrd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, show (1 : MvPolynomial σ (PowerSeries ℂ)) = MvPolynomial.C 1 from (map_one _).symm,
      psPolyOrd_C, PowerSeries.order_one]
    rfl
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have ha : f a ≠ 0 := h a (Finset.mem_insert_self a s)
    have hs : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [psPolyOrd_mul ha hs, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma psPolyOrd_pow {σ : Type*} {f : MvPolynomial σ (PowerSeries ℂ)} (hf : f ≠ 0) (n : ℕ) :
    psPolyOrd (f ^ n) = n * psPolyOrd f := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, show (1 : MvPolynomial σ (PowerSeries ℂ)) = MvPolynomial.C 1 from (map_one _).symm,
      psPolyOrd_C, PowerSeries.order_one]
    rfl
  | succ n ih =>
    rw [pow_succ, psPolyOrd_mul (pow_ne_zero n hf) hf, ih]
    ring

/-- Monotonicity under specialization: if `g : MvPolynomial σ (PowerSeries ℂ) →ₐ[PowerSeries ℂ] MvPolynomial τ (PowerSeries ℂ)`
sends variables to polynomials in `MvPolynomial τ (PowerSeries ℂ)`, then whenever `g f ≠ 0`,
`psPolyOrd f ≤ psPolyOrd (g f)`. -/
lemma psPolyOrd_le_eval {σ τ : Type*} (v : σ → MvPolynomial τ (PowerSeries ℂ))
    {f : MvPolynomial σ (PowerSeries ℂ)} (hf : f ≠ 0) (hev : MvPolynomial.aeval v f ≠ 0) :
    psPolyOrd f ≤ psPolyOrd (MvPolynomial.aeval v f) := by
  classical
  obtain ⟨u, _, hu_ord⟩ := exists_mem_support_order_eq hev
  -- Write `aeval v f = ∑ e ∈ f.support, C (f.coeff e) * ∏ i, v i ^ e i`
  have hle : (psPolyOrd f : ℕ∞) ≤ ((MvPolynomial.aeval v f).coeff u).order := by
    conv_rhs => rw [f.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum]
    have hsum : ∀ s : Finset (σ →₀ ℕ),
        (psPolyOrd f : ℕ∞) ≤
          (∑ e ∈ s, (MvPolynomial.aeval v (MvPolynomial.monomial e (f.coeff e))).coeff u).order := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert e s hes ih =>
        rw [Finset.sum_insert hes]
        refine le_trans ?_ (PowerSeries.min_order_le_order_add _ _)
        refine le_min ?_ ih
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C_mul, PowerSeries.order_mul]
        exact le_trans (psPolyOrd_le_order hf e) le_self_add
    exact hsum f.support
  rw [hu_ord] at hle
  exact_mod_cast hle

end PowerSeriesPolyOrder

section GammaEvaluation

/-- The projective curve `γ(q) = (1, P(q), Q(q), R(q)) : Fin 4 → PowerSeries ℂ`. -/
noncomputable def gammaPQR : Fin 4 → PowerSeries ℂ
  | 0 => 1
  | 1 => PserC
  | 2 => QserC
  | 3 => RserC

/-- Embedding `ℂ[z] →+* PowerSeries ℂ` sending `z ↦ q = PowerSeries.X`. -/
noncomputable def polyZToPS : Polynomial ℂ →+* PowerSeries ℂ :=
  Polynomial.coeToPowerSeries.ringHom

lemma polyZToPS_injective : Function.Injective polyZToPS := by
  intro p q h
  ext n
  have := congr_arg (PowerSeries.coeff n) h
  simpa [polyZToPS] using this

lemma polyZToPS_order_le_natDegree {p : Polynomial ℂ} (hp : p ≠ 0) :
    (polyZToPS p).order.toNat ≤ p.natDegree := by
  have hcoeff : PowerSeries.coeff p.natDegree (polyZToPS p) = p.coeff p.natDegree := by
    simp [polyZToPS]
  have hne : PowerSeries.coeff p.natDegree (polyZToPS p) ≠ 0 := by
    rw [hcoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hp
  have hle : (polyZToPS p).order ≤ (p.natDegree : ℕ∞) := PowerSeries.order_le p.natDegree hne
  have hne_top : (polyZToPS p).order ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  exact_mod_cast (ENat.natCast_toNat hne_top).symm ▸ hle

/-- Evaluation `ℂ[z][X₀, X₁, X₂, X₃] →+* PowerSeries ℂ` at `(q, 1, P(q), Q(q), R(q))`. -/
noncomputable def evalPQR4 : MvPolynomial (Fin 4) (Polynomial ℂ) →+* PowerSeries ℂ :=
  MvPolynomial.eval₂Hom polyZToPS gammaPQR

/-- Evaluation `ℂ[z][X₁, X₂, X₃] →+* PowerSeries ℂ` at `(q, P(q), Q(q), R(q))`. -/
noncomputable def evalPQR3 : MvPolynomial (Fin 3) (Polynomial ℂ) →+* PowerSeries ℂ :=
  MvPolynomial.eval₂Hom polyZToPS (fun i : Fin 3 => gammaPQR i.succ)

lemma evalPQR3_injective : Function.Injective evalPQR3 := by
  -- Compare with `evalSer4 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] PowerSeries ℂ` (injective by `FuncIndep.lean`!)
  let e := MvPolynomial.optionEquivRight ℂ (Fin 3)
  let toFin4 : MvPolynomial (Option (Fin 3)) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.rename (Option.elim' (0 : Fin 4) Fin.succ)
  have htoFin4_inj : Function.Injective toFin4 :=
    MvPolynomial.rename_injective _ (by
      rintro (none | i) (none | j) h
      · rfl
      · exact (Fin.succ_ne_zero j h.symm).elim
      · exact (Fin.succ_ne_zero i h).elim
      · exact congr_arg some (Fin.succ_injective _ h))
  have hcomp : evalPQR3.comp e.toAlgHom.toRingHom =
      evalSer4.toRingHom.comp toFin4.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      simp [e, toFin4, evalPQR3, polyZToPS, evalSer4]
    · rintro (none | i)
      · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp [e, toFin4, evalPQR3, polyZToPS, evalSer4]
      · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        fin_cases i <;> simp [e, toFin4, evalPQR3, evalSer4, gammaPQR]
  intro f g h
  have h1 : evalPQR3 (e (e.symm f)) = evalPQR3 (e (e.symm g)) := by simpa using h
  have h2 := RingHom.congr_fun hcomp (e.symm f)
  have h3 := RingHom.congr_fun hcomp (e.symm g)
  have h4 : evalSer4 (toFin4 (e.symm f)) = evalSer4 (toFin4 (e.symm g)) := by
    simpa [RingHom.comp_apply] using h2.symm.trans (h1.trans h3)
  exact e.symm.injective (htoFin4_inj (evalSer4_injective h4))

lemma evalPQR4_eq_evalPQR3_dehomog (H : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    evalPQR4 H = evalPQR3 (dehomogR (Polynomial ℂ) H) := by
  have hcomp : evalPQR3.comp (dehomogR (Polynomial ℂ)).toRingHom = evalPQR4 := by
    apply MvPolynomial.ringHom_ext
    · intro p; simp [evalPQR3, evalPQR4, dehomogR]
    · intro r; refine Fin.cases ?_ (fun i => ?_) r <;> simp [evalPQR3, evalPQR4, dehomogR, gammaPQR]
  exact (RingHom.congr_fun hcomp H).symm

/-- `evalPQR4` is nonzero on every nonzero homogeneous polynomial in `ℂ[z][X₀, X₁, X₂, X₃]`. -/
lemma evalPQR4_ne_zero_of_isHomogeneous {d : ℕ} {H : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hHd : H.IsHomogeneous d) (hH0 : H ≠ 0) : evalPQR4 H ≠ 0 := by
  rw [evalPQR4_eq_evalPQR3_dehomog]
  intro h0
  have hdeh : dehomogR (Polynomial ℂ) H = 0 := evalPQR3_injective (h0.trans (map_zero _).symm)
  -- A homogeneous polynomial with `dehomogR H = 0` must be `0`!
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hH0
  have hdeg_eq : ∀ u ∈ H.support, u 0 = d - ∑ i : Fin 3, u i.succ := by
    intro u hu
    have h1 := hHd (Finsupp.mem_support_iff.mp hu)
    have h2 : Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) u = ∑ k : Fin 4, u k := by
      rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _
        (fun _ _ => by simp)]
      simp
    have h3 : ∑ k : Fin 4, u k = d := h2.symm.trans h1
    rw [Fin.sum_univ_succ] at h3
    omega
  let proj : (Fin 4 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun u =>
    Finsupp.onFinset Finset.univ (fun i : Fin 3 => u i.succ) (fun _ _ => Finset.mem_univ _)
  have hc0 := congr_arg (fun g : MvPolynomial (Fin 3) (Polynomial ℂ) => g.coeff (proj e)) hdeh
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
  rw [H.as_sum, map_sum, MvPolynomial.coeff_sum] at hc0
  rw [Finset.sum_eq_single e] at hc0
  · have hmon : dehomogR (Polynomial ℂ) (MvPolynomial.monomial e (H.coeff e)) =
        MvPolynomial.monomial (proj e) (H.coeff e) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, dehomogR,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
        map_prod, Fin.prod_univ_succ]
      simp [proj]
    rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim] at hc0
    exact Finsupp.mem_support_iff.mp he hc0
  · intro u hu hne
    have hmon : dehomogR (Polynomial ℂ) (MvPolynomial.monomial u (H.coeff u)) =
        MvPolynomial.monomial (proj u) (H.coeff u) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, dehomogR,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
        map_prod, Fin.prod_univ_succ]
      simp [proj]
    rw [hmon, MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun hproj => (hne ?_).elim
    ext r
    refine Fin.cases ?_ (fun i => ?_) r
    · rw [hdeg_eq u hu, hdeg_eq e he]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have := DFunLike.congr_fun hproj i
      simpa [proj] using this
    · have := DFunLike.congr_fun hproj i
      simpa [proj] using this
  · intro hnot; exact (hnot he).elim

/-- Skew-matrix evaluation `R1 (Polynomial ℂ) m →+* MvPolynomial (Fin m × Fin 6) (PowerSeries ℂ)`
sending `z ↦ q` and `u^{(j)} ↦ S^{(j)} γ(q)`. -/
noncomputable def evalSkew (m : ℕ) :
    R1 (Polynomial ℂ) m →+* MvPolynomial (Fin m × Fin 6) (PowerSeries ℂ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp polyZToPS)
    (fun p : Fin m × Fin 4 =>
      skewVec (fun r : Fin 6 => MvPolynomial.X (p.1, r))
        (fun k : Fin 4 => MvPolynomial.C (gammaPQR k)) p.2)

private lemma reidx_coeff_abstract {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {m : ℕ} (H : MvPolynomial (Fin m × Fin 4) A)
    (hindep : ∀ j : Fin m, ∀ e ∈ H.support, e (j, 0) = 0)
    (e : (Fin m × Fin 4) →₀ ℕ) (he : e ∈ H.support) :
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
      (fun p : Fin m × Fin 4 => Fin.cases 0 (fun i : Fin 3 => MvPolynomial.X (p.1, i)) p.2) H).coeff
        (Finsupp.onFinset Finset.univ (fun q : Fin m × Fin 3 => e (q.1, q.2.succ))
          (fun _ _ => Finset.mem_univ _)) = φ (H.coeff e) := by
  classical
  let reidx : MvPolynomial (Fin m × Fin 4) A →+* MvPolynomial (Fin m × Fin 3) B :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
      (fun p : Fin m × Fin 4 => Fin.cases 0 (fun i : Fin 3 => MvPolynomial.X (p.1, i)) p.2)
  let projExp : ((Fin m × Fin 4) →₀ ℕ) → ((Fin m × Fin 3) →₀ ℕ) := fun u =>
    Finsupp.onFinset Finset.univ (fun q : Fin m × Fin 3 => u (q.1, q.2.succ))
      (fun _ _ => Finset.mem_univ _)
  have hreidx_C : ∀ p : A, reidx (MvPolynomial.C p) = MvPolynomial.C (φ p) :=
    fun p => MvPolynomial.eval₂Hom_C _ _ p
  have hreidx_X : ∀ (j : Fin m) (r : Fin 4),
      reidx (MvPolynomial.X (j, r)) = Fin.cases 0 (fun i : Fin 3 => MvPolynomial.X (j, i)) r :=
    fun j r => MvPolynomial.eval₂Hom_X' _ _ (j, r)
  have hreidx_mon : ∀ u ∈ H.support,
      reidx (MvPolynomial.monomial u (H.coeff u)) =
        MvPolynomial.monomial (projExp u) (φ (H.coeff u)) := by
    intro u hu
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, hreidx_C,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
      map_prod, Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine congr_arg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    rw [Fin.prod_univ_succ, map_pow, hreidx_X, Fin.cases_zero, hindep j u hu, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, hreidx_X, Fin.cases_succ]
    exact congr_arg (MvPolynomial.X (j, i) ^ ·) (by simp [projExp])
  change (reidx H).coeff (projExp e) = φ (H.coeff e)
  conv_lhs => rw [H.as_sum, map_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single e]
  · rw [hreidx_mon e he, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim]
  · intro u hu hne
    rw [hreidx_mon u hu, MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun hproj => (hne ?_).elim
    ext ⟨j, r⟩
    refine Fin.cases ?_ (fun i => ?_) r
    · rw [hindep j u hu, hindep j e he]
    · have := DFunLike.congr_fun hproj (j, i)
      simpa [projExp] using this
  · intro hnot; exact (hnot he).elim

/-- Key order bound for `u_{j,0}`-independent polynomials (such as `chowLead` and `H_lead`!):
specializing `s_{12} = s_{13} = s_{23} = 0` maps `u_{j, i+1} ↦ -s_{j, i}`, leaving a polynomial
in `q` of degree `≤ polyZDeg H`! -/
theorem evalSkew_indep_u0_ord_le {m : ℕ} {H : R1 (Polynomial ℂ) m} (hH0 : H ≠ 0)
    (hindep : ∀ j : Fin m, ∀ e ∈ H.support, e (j, 0) = 0) :
    evalSkew m H ≠ 0 ∧ psPolyOrd (evalSkew m H) ≤ polyZDeg H := by
  classical
  -- Specialize `s (j, 0..2) ↦ -X (j, 0..2)` and `s (j, 3..5) ↦ 0`
  let spec : MvPolynomial (Fin m × Fin 6) (PowerSeries ℂ) →ₐ[PowerSeries ℂ]
      MvPolynomial (Fin m × Fin 3) (PowerSeries ℂ) :=
    MvPolynomial.aeval fun q : Fin m × Fin 6 =>
      if h : q.2.val < 3 then -MvPolynomial.X (q.1, ⟨q.2.val, h⟩) else 0
  let reidx : R1 (Polynomial ℂ) m →+* MvPolynomial (Fin m × Fin 3) (PowerSeries ℂ) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp polyZToPS)
      (fun p : Fin m × Fin 4 =>
        Fin.cases 0 (fun i : Fin 3 => MvPolynomial.X (p.1, i)) p.2)
  have hspec_eq : spec (evalSkew m H) = reidx H := by
    -- Show agree on every monomial of `H` (since `e (j, 0) = 0` for all `e ∈ H.support`!)
    rw [H.as_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, Finsupp.prod, map_prod, map_prod,
      map_prod]
    refine congr_arg₂ (· * ·) (by simp [evalSkew, reidx, spec])
      (Finset.prod_congr rfl fun p _ => ?_)
    rw [map_pow, map_pow, map_pow]
    rcases p with ⟨j, r⟩
    refine Fin.cases ?_ (fun i => ?_) r
    · have he0 : e (j, 0) = 0 := hindep j e he
      rw [he0, pow_zero, pow_zero]
    · refine congr_arg (· ^ e (j, i.succ)) ?_
      dsimp only [evalSkew, reidx, spec]
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', Fin.cases_succ]
      fin_cases i <;> simp [skewVec, gammaPQR]
  -- Compute coefficients of `reidx H`: `reidx H` is injective on `u_{j,0}`-independent polynomials!
  let projExp : ((Fin m × Fin 4) →₀ ℕ) → ((Fin m × Fin 3) →₀ ℕ) := fun e =>
    Finsupp.onFinset Finset.univ (fun q : Fin m × Fin 3 => e (q.1, q.2.succ))
      (fun _ _ => Finset.mem_univ _)
  have hreidx_coeff : ∀ e ∈ H.support, (reidx H).coeff (projExp e) = polyZToPS (H.coeff e) :=
    fun e he => reidx_coeff_abstract polyZToPS H hindep e he
  obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hH0
  have hreidx_ne : reidx H ≠ 0 := by
    intro h0
    have hc := congr_arg (fun g : MvPolynomial (Fin m × Fin 3) (PowerSeries ℂ) => g.coeff (projExp e₀)) h0
    rw [hreidx_coeff e₀ he₀, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact Finsupp.mem_support_iff.mp he₀ (polyZToPS_injective (hc.trans (map_zero _).symm))
  have hev_ne : evalSkew m H ≠ 0 := fun h0 =>
    hreidx_ne (by rw [← hspec_eq, h0, map_zero])
  refine ⟨hev_ne, ?_⟩
  have hspec_ne : spec (evalSkew m H) ≠ 0 := by rwa [hspec_eq]
  have h1 : psPolyOrd (evalSkew m H) ≤ psPolyOrd (reidx H) := by
    rw [← hspec_eq]
    exact psPolyOrd_le_eval _ hev_ne hspec_ne
  have h2 : psPolyOrd (reidx H) ≤ (polyZToPS (H.coeff e₀)).order.toNat := by
    have hle := psPolyOrd_le_order hreidx_ne (projExp e₀)
    rw [hreidx_coeff e₀ he₀] at hle
    have hne_top : (polyZToPS (H.coeff e₀)).order ≠ ⊤ :=
      PowerSeries.order_eq_top.not.mpr fun h0 =>
        Finsupp.mem_support_iff.mp he₀ (polyZToPS_injective (h0.trans (map_zero _).symm))
    rw [← ENat.natCast_toNat hne_top] at hle
    exact_mod_cast hle
  have h3 : (polyZToPS (H.coeff e₀)).order.toNat ≤ (H.coeff e₀).natDegree :=
    polyZToPS_order_le_natDegree (Finsupp.mem_support_iff.mp he₀)
  have h4 : (H.coeff e₀).natDegree ≤ polyZDeg H := by
    rw [polyZDeg]
    exact Finset.le_sup (f := fun e => (H.coeff e).natDegree) he₀
  omega

end GammaEvaluation

end Nesterenko1996.ZeroEst
