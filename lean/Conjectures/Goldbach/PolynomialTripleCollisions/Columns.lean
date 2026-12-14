import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationFields
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoLocal

-- BLRowDeriv
section
noncomputable section
namespace BLRowDeriv
open OAI.NumberTheory.Transcendence.Fields
open Module KaehlerDifferential

variable {F H E J : Type} [Field F] [Field H] [Field E]
  [Algebra F H] [Algebra ℚ E] [CharZero H] {z : J → H}

def partialD (hz : IsTranscendenceBasis F z) (i : J) : Derivation F H H :=
  ((kaehlerBasis hz).coord i).compDer (D F H)

theorem partial_apply [DecidableEq J] (hz : IsTranscendenceBasis F z) (i j : J) :
    partialD hz i (z j) = if i = j then 1 else 0 := by
  change (kaehlerBasis hz).repr (D F H (z j)) i = _
  rw [← kaehlerBasis_apply hz j, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

theorem compare (hz : IsTranscendenceBasis F z) (φ : H →+* E)
    (D₀ : Derivation ℚ E E) (d : Derivation F H H)
    (hc : ∀ c : F, D₀ (φ (algebraMap F H c)) = 0)
    (ht : ∀ i, D₀ (φ (z i)) = φ (d (z i))) :
    ∀ u, D₀ (φ u) = φ (d u) := by
  let : Algebra H E := φ.toAlgebra
  let : Algebra F E := (φ.comp (algebraMap F H)).toAlgebra
  let : IsScalarTower F H E := IsScalarTower.of_algebraMap_eq' rfl
  let e : Derivation F H E :=
    { toFun := fun u => D₀ (φ u)
      map_add' := fun u w => by rw [map_add,map_add]
      map_smul' := fun c u => by
        change D₀ (φ (c • u)) = c • D₀ (φ u)
        rw [Algebra.smul_def, map_mul, Derivation.leibniz, hc, smul_zero, add_zero,
          smul_eq_mul, Algebra.smul_def]
        rfl
      map_one_eq_zero' := by
        change D₀ (φ 1) = 0
        rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun a b => by
        change D₀ (φ (a*b)) = a • D₀ (φ b) + b • D₀ (φ a)
        rw [map_mul, Derivation.leibniz, Algebra.smul_def a, Algebra.smul_def b]
        rfl }
  let e' : Derivation F H E := (Algebra.linearMap H E).compDer d
  have he : e = e' := deriv_ext hz ht
  intro u
  exact DFunLike.congr_fun he u

theorem annihilate (hz : IsTranscendenceBasis F z) (φ : H →+* E)
    (D₀ : Derivation ℚ E E)
    (hc : ∀ c : F, D₀ (φ (algebraMap F H c)) = 0)
    (ht : ∀ i, D₀ (φ (z i)) = 0) :
    ∀ u, D₀ (φ u) = 0 := by
  have h := compare hz φ D₀ 0 hc (fun i => by simp [ht])
  simpa using h

theorem on_base [Algebra ℚ H] (hs : IsTranscendenceBasis ℚ z) (φ : H →+* E)
    (D₀ : Derivation ℚ E E) (ht : ∀ i, D₀ (φ (z i)) = 0) :
    ∀ u, D₀ (φ u) = 0 := by
  refine annihilate hs φ D₀ ?_ ht
  intro c
  have e : φ.comp (algebraMap ℚ H) = algebraMap ℚ E := Subsingleton.elim _ _
  rw [← RingHom.comp_apply, e, Derivation.map_algebraMap]

end BLRowDeriv
end
end

-- BLDetRows
section
namespace BLDetRows
open Module Finset Matrix

section Product

variable {ρ X : Type} [DecidableEq ρ] [Nonempty X]

theorem force (allow : ρ → X → Prop) (g : ρ → X → ℝ) (f : ρ → ℝ)
    (hg : ∀ i x, 0 ≤ g i x) (hf : ∀ i, 0 ≤ f i)
    (test : ∀ i, ∀ R : ℝ, 0 ≤ R → (∀ x, allow i x → g i x ≤ R) → f i ≤ R)
    (D : ℝ) (hd : 0 ≤ D) (s : Finset ρ) (L : ℝ) (hL : 0 ≤ L)
    (upper : ∀ w : ρ → X, (∀ i ∈ s, allow i (w i)) → (∏ i ∈ s, g i (w i))*L ≤ D) :
    (∏ i ∈ s, f i)*L ≤ D := by
  induction s using Finset.induction_on generalizing L with
  | empty =>
    simpa using upper (fun _ => Classical.ofNonempty) (by simp)
  | @insert i s hi ih =>
    rw [prod_insert hi, mul_comm (f i), mul_assoc]
    apply ih _ (mul_nonneg (hf i) hL)
    intro w hw
    let u := ∏ j ∈ s, g j (w j)
    have hu : 0 ≤ u := prod_nonneg fun j _ => hg j _
    change u * (f i * L) ≤ D
    rw [← mul_assoc, mul_comm u, mul_assoc]
    rcases (mul_nonneg hu hL).eq_or_lt with h|h
    · rw [← h,mul_zero]; exact hd
    apply (le_div_iff₀ h).mp
    apply test i _ (div_nonneg hd h.le)
    intro x hx
    apply (le_div_iff₀ h).mpr
    have hw' : ∀ j ∈ insert i s, allow j (Function.update w i x j) := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hjs
      · simpa using hx
      · have hji : j ≠ i := fun e => hi (e ▸ hjs)
        simpa only [Function.update_of_ne hji] using hw j hjs
    have eq : (∏ j ∈ s, g j (Function.update w i x j)) = u := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
    have hh := upper _ hw'
    rwa [prod_insert hi,eq,Function.update_self,mul_assoc] at hh

end Product

abbrev Index (I J ρ : Type) := I ⊕ (J × ρ)

variable {I J ρ K U : Type} [Fintype I] [Fintype J] [Fintype ρ]
  [DecidableEq I] [DecidableEq J] [DecidableEq ρ] [Field K]
  [AddCommGroup U] [Module K U]

noncomputable def mat (b : Basis (Index I J ρ) K U) (r : ρ) (w : J → U) :
    Matrix J J K := Matrix.of fun i j => b.repr (w j) (.inr (i,r))

def localized (b : Basis (Index I J ρ) K U) (r : ρ) (u : U) : Prop :=
  ∀ i k, k ≠ r → b.repr u (.inr (i,k)) = 0

noncomputable def assemble (b : Basis (Index I J ρ) K U) (c : I → K) (w : ρ → J → U) :
    Index I J ρ → U :=
  Sum.elim (fun i => c i • b (.inl i)) (fun p => w p.2 p.1)

theorem split_det (b : Basis (Index I J ρ) K U) (c : I → K) (w : ρ → J → U)
    (hw : ∀ r j, localized b r (w r j)) :
    b.det (assemble b c w) = (∏ i, c i) * ∏ r, (mat b r (w r)).det := by
  let A := diagonal c
  let B := Matrix.of fun (i : I) (p : J × ρ) => b.repr (w p.2 p.1) (.inl i)
  let D := blockDiagonal fun r => mat b r (w r)
  have h : b.toMatrix (assemble b c w) = Matrix.fromBlocks A B 0 D := by
    ext i j
    rw [Basis.toMatrix_apply]
    rcases i with i|⟨i,k⟩ <;> rcases j with j|⟨j,r⟩
    · by_cases e : i = j
      · subst j; simp [A,assemble]
      · simp [A,assemble,e]
    · rfl
    · simp [assemble]
    · change _ = D (i,k) (j,r)
      by_cases e : k = r
      · subst k; simp [D,assemble,mat]
      · rw [show D (i,k) (j,r) = 0 from blockDiagonal_apply_ne _ i j e]
        exact hw r j i k e
  rw [Basis.det_apply,h,det_fromBlocks_zero₂₁,det_diagonal,det_blockDiagonal]

theorem bound (b : Basis (Index I J ρ) K U) (v : AbsoluteValue K ℝ)
    (lat : Set U) (c : I → K) (hc : ∀ i, c i • b (.inl i) ∈ lat)
    (D : ℝ) (hd : 0 ≤ D)
    (upper : ∀ w : Index I J ρ → U, (∀ i, w i ∈ lat) → v (b.det w) ≤ D)
    (f : ρ → ℝ) (hf : ∀ r, 0 ≤ f r)
    (test : ∀ r, ∀ R : ℝ, 0 ≤ R →
      (∀ w : J → U, (∀ j, w j ∈ lat ∧ localized b r (w j)) →
        v (mat b r w).det ≤ R) → f r ≤ R) :
    (∏ i, v (c i)) * (∏ r, f r) ≤ D := by
  rw [mul_comm]
  refine force (fun r w => ∀ j, w j ∈ lat ∧ localized b r (w j))
    (fun r w => v (mat b r w).det) f (fun _ _ => v.nonneg _) hf test D hd univ _
    (prod_nonneg (fun i _ => v.nonneg (c i))) ?_
  intro w hw
  have hh := upper (assemble b c w) (by
    rintro (i|⟨j,r⟩)
    · exact hc i
    · exact (hw r (mem_univ r) j).1)
  rw [split_det b c w (fun r j => (hw r (mem_univ r) j).2),map_mul,
    map_prod,map_prod,mul_comm] at hh
  exact hh

end BLDetRows
end

-- BLJacAggregate
section
noncomputable section
namespace BLJacAggregate
open OAI.NumberTheory.Vojta.Geometry GloballyValuedField
open MeasureTheory Module KaehlerDifferential BLDetRows

variable {V K : Type} [MeasurableSpace V] [Field K] [Algebra ℚ K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

def price (G : GloballyValuedField K V) (x : K) (v : V) :=
  max (Real.log (G.abs v x)) 0

def scalar (G : GloballyValuedField K V) (x : K) (v : V) : K :=
  if G.abs v x ≤ 1 then 1 else -(x⁻¹ ^ 2)

omit [Algebra ℚ K] in
theorem price_int (G : GloballyValuedField K V) (x : K) :
    Integrable (price G x) G.μ :=
  (G.integrable x).sup (integrable_zero _ _ _)

omit [Algebra ℚ K] in
theorem scalar_abs (G : GloballyValuedField K V) (x : K) (v : V) :
    G.abs v (scalar G x v) = Real.exp ((-2:ℝ) * price G x v) := by
  unfold scalar price
  split
  next h =>
    simp [max_eq_right (Real.log_nonpos (G.abs v |>.nonneg x) h)]
  next h =>
    have hh := lt_of_not_ge h
    rw [(G.abs v).map_neg, map_pow, map_inv₀, max_eq_left (Real.log_pos hh).le,
      neg_mul, Real.exp_neg,two_mul,Real.exp_add,Real.exp_log (one_pos.trans hh),sq,mul_inv]

theorem integral_column {x : K} (hx : G.abs v x ≤ 1) :
    D ℚ K x ∈ G.lat ℚ τ v := by
  have hu (y : K) (hy : G.abs v y = 1) : D ℚ K y ∈ G.lat ℚ τ v := by
    rw [←self_smul_dlog]
    exact (G.lat ℚ τ v).smul_mem (⟨y,hy.le⟩ : G.localO v) (lat_mem (.inr hy))
  rcases hx.eq_or_lt with e|e
  · exact hu x e
  · have h : G.abs v (x + 1) = 1 := by
      rw [add_comm, (G.nonarch v).add_eq_left_of_lt (map_neg_eq_map _) (by rwa [map_one]),
        map_one]
    simpa using hu _ h

theorem scalar_mem (G : GloballyValuedField K V) (x : K) (v : V) (τ : V → ℝ) :
    scalar G x v • D ℚ K x ∈ G.lat ℚ τ v := by
  unfold scalar
  split
  next h => rw [one_smul]; exact integral_column h
  next h =>
    rw [←Derivation.leibniz_inv]
    apply integral_column
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_not_ge h)

variable {I J ρ : Type} [Fintype I] [Fintype J] [Fintype ρ]
  [DecidableEq I] [DecidableEq J] [DecidableEq ρ]

def rent (G : GloballyValuedField K V) (t : Index I J ρ → K) (v : V) :=
  ∑ i : I, (-2:ℝ)*price G (t (.inl i)) v

omit [Algebra ℚ K] [Fintype J] [Fintype ρ] [DecidableEq I] [DecidableEq J] [DecidableEq ρ] in
theorem rent_integrable (G : GloballyValuedField K V) (t : Index I J ρ → K) :
    Integrable (rent G t) G.μ :=
  integrable_finsetSum _ (fun i _ => (price_int G (t (.inl i))).const_mul _)

def Single (G : GloballyValuedField K V) (τ : V → ℝ)
    (b : Basis (Index I J ρ) K Ω[K⁄ℚ]) (v : V) (r : ρ) (z : ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → (∀ w : J → Ω[K⁄ℚ],
    (∀ j, w j ∈ G.lat ℚ τ v ∧ localized b r (w j)) →
      G.abs v (mat b r w).det ≤ R) → Real.exp z ≤ R

theorem local_bound (t : Index I J ρ → K) (b : Basis (Index I J ρ) K Ω[K⁄ℚ])
    (hb : ∀ i, b i = D ℚ K (t i))
    (z : ρ → ℝ) (hz : ∀ r, Single G τ b v r (z r))
    (g : ℝ) (hc : ∀ w : Index I J ρ → Ω[K⁄ℚ], (∀ i, w i ∈ G.lat ℚ τ v) →
      G.abs v (b.det w) ≤ Real.exp g) : rent G t v + (∑ r, z r) ≤ g := by
  have hall := bound b (G.abs v) {u : Ω[K⁄ℚ] | u ∈ G.lat ℚ τ v} (fun i => scalar G (t (.inl i)) v)
    (fun i => by rw [hb]; exact scalar_mem _ _ _ _) (Real.exp g) (Real.exp_pos _).le
    hc (fun r => Real.exp (z r)) (fun _ => (Real.exp_pos _).le) hz
  apply Real.exp_le_exp.mp
  unfold rent
  rw [Real.exp_add,Real.exp_sum,Real.exp_sum]
  simpa only [scalar_abs] using hall

theorem integrate (hd : G.DetBound ℚ τ)
    (t : Index I J ρ → K) (ht : AlgebraicIndependent ℚ t)
    (b : Basis (Index I J ρ) K Ω[K⁄ℚ]) (hb : ∀ i, b i = D ℚ K (t i))
    (z : ρ → V → ℝ) (zi : ∀ r, Integrable (z r) G.μ)
    (hz : ∀ᵐ v ∂G.μ, ∀ r, Single G τ b v r (z r v)) :
    (∫ v, rent G t v ∂G.μ) + (∑ r, ∫ v, z r v ∂G.μ) ≤ 0 := by
  obtain ⟨g,gi,gn,gh⟩ := hd ht b LinearMap.id (fun _ _ h => h) hb
  have hi := rent_integrable G t
  have hs : Integrable (fun v => ∑ r, z r v) G.μ :=
    integrable_finsetSum _ (fun r _ => zi r)
  rw [←integral_finsetSum _ (fun r _ => zi r),←integral_add hi hs]
  apply le_trans _ gn
  apply integral_mono_ae (hi.add hs) gi
  filter_upwards [gh,hz] with v ub lb
  exact local_bound t b hb _ lb _ ub

end BLJacAggregate
end
end

-- BLDiscreteLogs
section
noncomputable section
namespace BLDiscreteLogs
variable {K : Type} [Field K]

def logs (a : AbsoluteValue K ℝ) : AddSubgroup ℝ := {
  carrier := {t | ∃ x : K, x ≠ 0 ∧ Real.log (a x) = t}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩, add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,mul_ne_zero hx hy,by rw [map_mul,Real.log_mul (a.pos hx).ne' (a.pos hy).ne']⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x⁻¹,inv_ne_zero hx,by rw [map_inv₀,Real.log_inv]⟩
}

theorem multiples (a : AbsoluteValue K ℝ) {τ : ℝ} (ht : 0 < τ)
    (hg : ∀ x, Real.log (a x) ≤ 0 ∨ τ ≤ Real.log (a x)) :
    ∃ d : ℝ, ∀ x : K, x ≠ 0 → ∃ n : ℤ, (n : ℝ) * d = Real.log (a x) := by
  have hc : IsAddCyclic (logs a) := by
    rcases (logs a).dense_or_isCyclic with h|h
    · obtain ⟨r,hr,lr,ur⟩ := h.exists_between ht
      obtain ⟨x,_,hx⟩ := hr
      rw [←hx] at lr ur
      exact False.elim ((hg x).elim lr.not_ge ur.not_ge)
    · exact h
  obtain ⟨d,hd⟩ := (logs a).isAddCyclic_iff_exists_zmultiples_eq.mp hc
  refine ⟨d,fun x hx => ?_⟩
  have hh : Real.log (a x) ∈ AddSubgroup.zmultiples d := by
    rw [hd]
    exact ⟨x,hx,rfl⟩
  simpa only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul] using hh

theorem unit (a : AbsoluteValue K ℝ) {τ : ℝ} (ht : 0 < τ)
    (hg : ∀ x, Real.log (a x) ≤ 0 ∨ τ ≤ Real.log (a x))
    {b : K} (hb : b ≠ 0) (hv : a b ≠ 1) (x : K) (hx : x ≠ 0) :
    ∃ m n : ℤ, m ≠ 0 ∧ a (x^m / b^n) = 1 := by
  obtain ⟨d,hd⟩ := multiples a ht hg
  obtain ⟨m,hm⟩ := hd b hb
  obtain ⟨n,hn⟩ := hd x hx
  refine ⟨m,n,?_,?_⟩
  · rintro rfl
    simp only [Int.cast_zero,zero_mul] at hm
    exact hv ((Real.exp_log (a.pos hb)).symm.trans (by rw [←hm,Real.exp_zero]))
  · have eq : Real.log (a (x^m / b^n)) = 0 := by
      rw [map_div₀,Real.log_div (a.pos (zpow_ne_zero _ hx)).ne'
        (a.pos (zpow_ne_zero _ hb)).ne',map_zpow₀,map_zpow₀,Real.log_zpow,Real.log_zpow,←hm,←hn]
      ring
    rw [←Real.exp_log (a.pos (div_ne_zero (zpow_ne_zero m hx) (zpow_ne_zero n hb))),
        eq, Real.exp_zero]

end BLDiscreteLogs
end
end

-- BLJacColumns
section
noncomputable section
namespace BLJacColumns
open OAI.NumberTheory.Vojta.Geometry GloballyValuedField
open MeasureTheory Module KaehlerDifferential BLDetRows BLJacAggregate

variable {V K : Type} [MeasurableSpace V] [Field K] [Algebra ℚ K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

variable {I J ρ : Type}
abbrev Frame (I J ρ K : Type) [Field K] [Algebra ℚ K] :=
  Basis (Index I J ρ) K Ω[K⁄ℚ]

def diff (b : Frame I J ρ K) (i : J) (r : ρ) : Derivation ℚ K K :=
  (b.coord (.inr (i,r))).compDer (D ℚ K)

def common (b : Frame I J ρ K) (x : K) : Prop :=
  ∀ i r, diff b i r x = 0

def row (b : Frame I J ρ K) (r : ρ) (x : K) : Prop :=
  ∀ i k, k ≠ r → diff b i k x = 0

theorem coord_D (b : Frame I J ρ K) (i : J) (r : ρ) (x : K) :
    b.repr (D ℚ K x) (.inr (i,r)) = diff b i r x := rfl

theorem coord_log (b : Frame I J ρ K) (i : J) (r : ρ) (x : K) :
    b.repr (dlog ℚ x) (.inr (i,r)) = diff b i r x / x := by
  change b.coord _ _ = _
  rw [dlog,map_smul,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem deriv_ratio (d : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (m : ℤ) :
    d (x ^ m) / x ^ m = (m:K) * (d x / x) := by
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub₀ hx, zpow_one]
  field_simp

def permits (G : GloballyValuedField K V) (τ : V → ℝ) (v : V)
    (b : Frame I J ρ K) (r : ρ) (y : J → K) : Prop :=
  ∃ w : Ω[K⁄ℚ], w ∈ G.lat ℚ τ v ∧ localized b r w ∧
    ∀ i, b.repr w (.inr (i,r)) = y i

theorem integral {b : Frame I J ρ K} {r : ρ} {x : K}
    (hr : row b r x) (hx : G.abs v x ≤ 1) :
    permits G τ v b r (fun i => diff b i r x) :=
  ⟨D ℚ K x,integral_column hx,hr,fun _ => rfl⟩

theorem logarithm {b : Frame I J ρ K} {r : ρ} {x : K}
    (hr : row b r x) (hx : τ v = 0 ∨ G.abs v x = 1) :
    permits G τ v b r (fun i => diff b i r x / x) := by
  refine ⟨dlog ℚ x,lat_mem hx,?_,fun i => coord_log b i r x⟩
  intro i k hk
  rw [coord_log,hr i k hk,zero_div]

theorem cancel_base [CharZero K] {b : Frame I J ρ K} {r : ρ}
    (hint : ∀ m : ℤ, m ≠ 0 → G.abs v (m:K) = 1)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hr : row b r x) (hc : common b y)
    {m n : ℤ} (hm : m ≠ 0) (he : G.abs v (x^m/y^n) = 1) :
    permits G τ v b r (fun i => diff b i r x / x) := by
  let w := (m:K)⁻¹ • dlog ℚ (x^m/y^n)
  have mem : w ∈ G.lat ℚ τ v := by
    have h : G.abs v (m:K)⁻¹ ≤ 1 := by rw [map_inv₀,hint m hm,inv_one]
    exact (G.lat ℚ τ v).smul_mem (⟨_,h⟩ : G.localO v) (lat_mem (.inr he))
  have hw (i : J) (k : ρ) : b.repr w (.inr (i,k)) = diff b i k x / x := by
    unfold w
    rw [dlog_div _ (zpow_ne_zero m hx) (zpow_ne_zero n hy),map_smul,map_sub,
      Finsupp.smul_apply,Finsupp.sub_apply,coord_log,coord_log,
      deriv_ratio _ hx,deriv_ratio _ hy,hc,zero_div,mul_zero,sub_zero,smul_eq_mul,
      inv_mul_cancel_left₀ (Int.cast_ne_zero.mpr hm)]
  refine ⟨w,mem,?_,fun i => hw i r⟩
  intro i k hk
  rw [hw,hr i k hk,zero_div]

theorem unrestricted [CharZero K] {b : Frame I J ρ K} {r : ρ}
    (hint : ∀ m : ℤ, m ≠ 0 → G.abs v (m:K) = 1)
    (ht : 0 ≤ τ v) (gap : ∀ x, Real.log (G.abs v x) ≤ 0 ∨ τ v ≤ Real.log (G.abs v x))
    (hyp : τ v = 0 ∨ ∃ y : K, y ≠ 0 ∧ common b y ∧ G.abs v y ≠ 1)
    {x : K} (hr : row b r x) :
    permits G τ v b r (fun i => diff b i r x / x) := by
  rcases ht.eq_or_lt with e|e
  · exact logarithm hr (.inl e.symm)
  obtain ⟨y,hy,hc,hv⟩ := hyp.resolve_left e.ne'
  by_cases hx : x = 0
  · subst x
    simpa using (integral (τ:=τ) hr (by simp : G.abs v 0 ≤ 1))
  obtain ⟨m,n,hm,he⟩ := BLDiscreteLogs.unit (G.abs v) e gap hy hv x hx
  exact cancel_base hint hx hy hr hc hm he

variable [Fintype J] [DecidableEq J]

theorem compare_det {b : Frame I J ρ K} {r : ρ} {R : ℝ}
    (ub : ∀ w : J → Ω[K⁄ℚ], (∀ j, w j ∈ G.lat ℚ τ v ∧ localized b r (w j)) →
      G.abs v (mat b r w).det ≤ R) {A : Matrix J J K}
    (h : ∀ j, permits G τ v b r (fun i => A i j)) :
    G.abs v A.det ≤ R := by
  unfold permits at h
  choose w hw hs he using h
  have e : A = mat b r w := Matrix.ext fun i j => (he j i).symm
  rw [e]
  exact ub w (fun j => ⟨hw j,hs j⟩)

end BLJacColumns
end
end

-- BLJacPrime
section
noncomputable section
namespace BLJacPrime
open OAI.NumberTheory.Vojta.Geometry GloballyValuedField
open MeasureTheory Module KaehlerDifferential BLDetRows BLJacAggregate BLJacColumns

variable {V K : Type} [MeasurableSpace V] [Field K] [Algebra ℚ K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}
  {I J ρ : Type} [DecidableEq J] [DecidableEq ρ]
  {t : Index I J ρ → K} {b : Frame I J ρ K}

theorem diff_row (hb : ∀ i, b i = D ℚ K (t i)) (i j : J) (k r : ρ) :
    diff b i k (t (.inr (j,r))) = if i = j ∧ k = r then 1 else 0 := by
  classical
  rw [← coord_D, ← hb, b.repr_self, Finsupp.single_apply]
  simp [eq_comm]

theorem diff_base (hb : ∀ i, b i = D ℚ K (t i)) (j : I) :
    common b (t (.inl j)) := by
  classical
  intro i k
  rw [← coord_D, ← hb, b.repr_self, Finsupp.single_apply]
  simp

theorem row_coord (hb : ∀ i, b i = D ℚ K (t i)) (j : J) (r : ρ) :
    row b r (t (.inr (j,r))) := by
  intro i k hk
  simp only [diff_row hb, hk, and_false, ite_false]

theorem divided (hb : ∀ i, b i = D ℚ K (t i)) {a p : K}
    (ha : common b a) (hp : common b p) (i j : J) (k r : ρ) :
    diff b i k ((t (.inr (j,r)) - a) / p) =
      if i = j ∧ k = r then p⁻¹ else 0 := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hp i k,
    smul_zero, smul_zero, zero_add, map_sub, ha i k, sub_zero, diff_row hb,
    smul_eq_mul]
  split <;> simp

variable [Fintype J]

theorem gain (hb : ∀ i, b i = D ℚ K (t i)) {r : ρ} {a : J → K} {p : K}
    (ha : ∀ j, common b (a j)) (hp : common b p)
    (hint : ∀ j, G.abs v ((t (.inr (j,r)) - a j) / p) ≤ 1)
    {R : ℝ} (ub : ∀ w : J → Ω[K⁄ℚ], (∀ j, w j ∈ G.lat ℚ τ v ∧ localized b r (w j)) →
      G.abs v (mat b r w).det ≤ R) :
    G.abs v p⁻¹ ^ Fintype.card J ≤ R := by
  let A : Matrix J J K := Matrix.diagonal (fun _ => p⁻¹)
  have hc : G.abs v A.det ≤ R := by
    apply compare_det ub
    intro j
    have hr : row b r ((t (.inr (j,r)) - a j) / p) := by
      intro i k hk
      simp only [divided hb (ha j) hp, hk, and_false, ite_false]
    have h : (fun i => A i j) = fun i => diff b i r ((t (.inr (j,r)) - a j)/p) := by
      funext i
      simp only [A, Matrix.diagonal_apply, divided hb (ha j) hp, and_true]
    rw [h]
    exact integral hr (hint j)
  simpa only [A, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, map_pow] using hc

omit [Algebra ℚ K] in
theorem exp_gain {p : K} (h0 : p ≠ 0) (hp : G.abs v p < 1) (m : ℕ) :
    Real.exp ((m:ℝ)*price G p⁻¹ v) = G.abs v p⁻¹ ^ m := by
  have hpos := (G.abs v).pos h0
  have hi : 1 < G.abs v p⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ hpos |>.mpr hp
  rw [price, max_eq_left (Real.log_pos hi).le, Real.exp_nat_mul,
    Real.exp_log (one_pos.trans hi)]

end BLJacPrime
end
end

-- BLJacGain
section
noncomputable section
namespace BLJacGain
open OAI.NumberTheory.Vojta.Geometry GloballyValuedField
open MeasureTheory Module KaehlerDifferential BLDetRows BLJacAggregate BLJacColumns
open BLJacPrime

variable {V K : Type} [MeasurableSpace V] [Field K] [Algebra ℚ K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}
  {I J ρ : Type} [DecidableEq J] [DecidableEq ρ] [Fintype J]
  {t : Index I J ρ → K} {b : Frame I J ρ K}

def restricted (G : GloballyValuedField K V) (τ : V → ℝ) (v : V)
    (b : Frame I J ρ K) : Prop :=
  0 < τ v ∧ ∀ x : K, x ≠ 0 → common b x → G.abs v x = 1

def upper (G : GloballyValuedField K V) (τ : V → ℝ) (v : V)
    (b : Frame I J ρ K) (r : ρ) (R : ℝ) : Prop :=
  ∀ x : J → K, (∀ j, row b r (x j)) →
    (restricted G τ v b → ∀ j, G.abs v (x j) = 1) →
    G.abs v (Matrix.of (fun i j => diff b i r (x j) / x j)).det ≤ R

omit [DecidableEq ρ] in
theorem upper_of_test [CharZero K]
    (hint : ∀ m : ℤ, m ≠ 0 → G.abs v (m:K) = 1)
    (ht : 0 ≤ τ v) (gap : ∀ x, Real.log (G.abs v x) ≤ 0 ∨ τ v ≤ Real.log (G.abs v x))
    {r : ρ} {R : ℝ}
    (ub : ∀ w : J → Ω[K⁄ℚ], (∀ j, w j ∈ G.lat ℚ τ v ∧ localized b r (w j)) →
      G.abs v (mat b r w).det ≤ R) : upper G τ v b r R := by
  intro x hx hu
  apply compare_det ub
  intro j
  by_cases h : restricted G τ v b
  · exact logarithm (hx j) (.inr (hu h j))
  · refine unrestricted hint ht gap ?_ (hx j)
    by_contra! e
    exact h ⟨ht.lt_of_ne e.1.symm, e.2⟩

def credit (G : GloballyValuedField K V) (m q : ℕ) (p f : K)
    (loss : V → ℝ) (v : V) : ℝ :=
  (Real.log (G.abs v f) - loss v) / q + m*price G p⁻¹ v

theorem exp_compare {x R a : ℝ} {q : ℕ} (hx : 0 < x) (hR : 0 ≤ R)
    (hq : 0 < q) (h : x ≤ R^q * Real.exp a) :
    Real.exp ((Real.log x - a) / q) ≤ R := by
  refine le_of_pow_le_pow_left₀ hq.ne' hR ?_
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hq', Real.exp_sub, Real.exp_log hx]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr h

theorem single [CharZero K]
    (hb : ∀ i, b i = D ℚ K (t i)) {r : ρ} {a : J → K} {p f : K} {q : ℕ}
    {loss : V → ℝ} (hn : 0 ≤ loss v)
    (h0 : p ≠ 0) (ha : ∀ j, common b (a j)) (hp : common b p)
    (hf : f ≠ 0) (hq : 0 < q)
    (hprime : G.abs v p < 1 → G.abs v f = 1 ∧
      ∀ j, G.abs v ((t (.inr (j,r)) - a j) / p) ≤ 1)
    (hint : ∀ m : ℤ, m ≠ 0 → G.abs v (m:K) = 1)
    (ht : 0 ≤ τ v) (gap : ∀ x, Real.log (G.abs v x) ≤ 0 ∨ τ v ≤ Real.log (G.abs v x))
    (hcert : ∀ R : ℝ, 0 ≤ R → upper G τ v b r R →
      G.abs v f ≤ R ^ q * Real.exp (loss v)) :
    Single G τ b v r (credit G (Fintype.card J) q p f loss v) := by
  intro R hR ub
  unfold credit
  rcases lt_or_ge (G.abs v p) 1 with h | h
  · obtain ⟨hu,hi⟩ := hprime h
    rw [hu,Real.log_one]
    apply le_trans _ (gain hb ha hp hi ub)
    rw [← exp_gain h0 h]
    apply Real.exp_le_exp.mpr
    exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn)
      (Nat.cast_nonneg q))
  · have e : price G p⁻¹ v = 0 := by
      apply max_eq_right
      exact Real.log_nonpos ((G.abs v).nonneg _) (by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h)
    rw [e, mul_zero, add_zero]
    exact exp_compare ((G.abs v).pos hf) hR hq
      (hcert R hR (upper_of_test hint ht gap ub))

omit [Algebra ℚ K] in
theorem credit_int (G : GloballyValuedField K V) (m q : ℕ) (p f : K)
    {loss : V → ℝ} (hi : Integrable loss G.μ) :
    Integrable (credit G m q p f loss) G.μ :=
  (((G.integrable f).sub hi).div_const _).add ((price_int G p⁻¹).const_mul _)

omit [Algebra ℚ K] in
theorem integral_credit (G : GloballyValuedField K V) (m q : ℕ) (p f : K)
    {loss : V → ℝ} (hi : Integrable loss G.μ) :
    (∫ v, credit G m q p f loss v ∂G.μ) =
    m * (∫ v, price G p⁻¹ v ∂G.μ) - (∫ v, loss v ∂G.μ) / q := by
  unfold credit
  have hh : Integrable (fun v => (Real.log (G.abs v f) - loss v) / (q:ℝ)) G.μ :=
    ((G.integrable f).sub hi).div_const _
  rw [integral_add hh ((price_int G p⁻¹).const_mul (m:ℝ)),
    integral_div,integral_sub (G.integrable f) hi,G.prod_eq,integral_const_mul]
  ring

end BLJacGain
end
end

-- BLJacBudget
section
noncomputable section
namespace BLJacBudget
open OAI.NumberTheory.Vojta.Geometry GloballyValuedField
open MeasureTheory Module KaehlerDifferential BLDetRows BLJacAggregate BLJacColumns
open BLJacGain

variable {V K : Type} [MeasurableSpace V] [Field K] [Algebra ℚ K]
  {G : GloballyValuedField K V} {τ : V → ℝ}
  {I J ρ : Type} [Fintype I] [Fintype J] [Fintype ρ]
  [DecidableEq I] [DecidableEq J] [DecidableEq ρ]
  {t : Index I J ρ → K} {b : Frame I J ρ K}

def H (G : GloballyValuedField K V) (x : K) := ∫ v, price G x v ∂G.μ

def loss {B : Type} [Fintype B] (G : GloballyValuedField K V)
    (c : ℕ) (A : B → K) (v : V) : ℝ := c * ∑ i, price G (A i) v

omit [Algebra ℚ K] in
theorem loss_integral {B : Type} [Fintype B] (G : GloballyValuedField K V)
    (c : ℕ) (A : B → K) : (∀ v, 0 ≤ loss G c A v) ∧
    Integrable (loss G c A) G.μ ∧
    (∫ v, loss G c A v ∂G.μ) = c * ∑ i, H G (A i) := by
  refine ⟨fun v => mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun i _ => le_max_right _ _), ?_, ?_⟩
  · exact (integrable_finsetSum _ (fun i _ => price_int G (A i))).const_mul _
  · unfold loss H
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => price_int G (A i))]

omit [Algebra ℚ K] [Fintype J] [Fintype ρ] [DecidableEq I] [DecidableEq J] [DecidableEq ρ] in
theorem rent_value (G : GloballyValuedField K V) (t : Index I J ρ → K) :
    (∫ v, rent G t v ∂G.μ) = - (2 * ∑ i, H G (t (.inl i))) := by
  unfold rent H
  rw [integral_finsetSum _ (fun i _ => (price_int G (t (.inl i))).const_mul _)]
  simp only [integral_const_mul, ← Finset.mul_sum]
  rw [neg_mul]

theorem budget [CharZero K] {B : Type} [Fintype B]
    (hd : G.DetBound ℚ τ) (hs : G.Steps τ)
    (hrat : ∀ v (a : ℚ), a ≠ 0 → G.abs v (algebraMap ℚ K a) = 1)
    (ht : AlgebraicIndependent ℚ t) (hb : ∀ i, b i = D ℚ K (t i))
    {a : J → K} {p : K} {f : ρ → K} {q c : ℕ} {A : B → K}
    (h0 : p ≠ 0) (ha : ∀ j, common b (a j)) (hp : common b p)
    (hf : ∀ r, f r ≠ 0) (hq : 0 < q)
    (hprime : ∀ v, G.abs v p < 1 → ∀ r, G.abs v (f r) = 1 ∧
      ∀ j, G.abs v ((t (.inr (j,r)) - a j) / p) ≤ 1)
    (hcert : ∀ v r (R : ℝ), 0 ≤ R → upper G τ v b r R →
      G.abs v (f r) ≤ R ^ q * Real.exp (loss G c A v)) :
    (Fintype.card ρ:ℝ) * (Fintype.card J * H G p⁻¹ - c * (∑ i, H G (A i)) / q) ≤
      2 * ∑ i, H G (t (.inl i)) := by
  obtain ⟨hn,hi,he⟩ := loss_integral G c A
  have hu : ∀ᵐ v ∂G.μ, ∀ r, Single G τ b v r
      (credit G (Fintype.card J) q p (f r) (loss G c A) v) := by
    filter_upwards [hs.nonneg, hs.discrete] with v ht' gap r
    have hint (m : ℤ) (hm : m ≠ 0) : G.abs v (m:K) = 1 := by
      simpa only [map_intCast] using hrat v (m:ℚ) (Int.cast_ne_zero.mpr hm)
    exact single hb (hn v) h0 ha hp (hf r) hq (fun h => hprime v h r) hint ht' gap (hcert v r)
  have h := integrate hd t ht b hb _ (fun r => credit_int G _ _ _ (f r) hi) hu
  rw [rent_value] at h
  simp only [integral_credit G _ _ _ _ hi, he, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  unfold H
  unfold H at h
  linarith

theorem many_rows {θ L B : ℝ} (hp : 0 < θ) (hl : L < θ) :
    ∃ k : ℕ, ∀ m : ℕ, 0 < m → B < k * (m * θ - L) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (B / (θ - L))
  refine ⟨k,fun m hm => ((div_lt_iff₀ (sub_pos.mpr hl)).mp hk).trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (le_mul_of_one_le_left hp.le (by exact_mod_cast hm)) le_rfl) (Nat.cast_nonneg _)

end BLJacBudget
end
end

-- BLRowCert
section
noncomputable section
namespace BLRowCert
open BLRowDeriv BLDetRows BLJacColumns BLJacGain BLJacBudget
open OAI.NumberTheory.Vojta.Geometry
open KaehlerDifferential

variable {F H E J σ : Type} [Field F] [Field H] [Field E]
  [Algebra F H] [Algebra ℚ H] [CharZero H] [Algebra ℚ E]
  [Fintype J] [DecidableEq J]

def test (v : AbsoluteValue H ℝ) (d : J → Derivation F H H)
    (u : Prop) (R : ℝ) : Prop :=
  ∀ y : J → H, (u → ∀ j, v (y j) = 1) →
    v (Matrix.of (fun i j => d i (y j) / y j)).det ≤ R

def charge {n : ℕ} (v : AbsoluteValue H ℝ) (c : ℕ) (A : Fin n → F) : ℝ :=
  c * ∑ i, max (Real.log (v (algebraMap F H (A i)))) 0

def Bound {n : ℕ} (x : σ → H) (j : J → σ)
    (hz : IsTranscendenceBasis F (x ∘ j)) (A : Fin n → F)
    (q c : ℕ) (f : H) : Prop :=
  ∀ (v : AbsoluteValue H ℝ), IsNonarchimedean v →
    (∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1) →
    ∀ (u : Prop), (u → ∀ a : F, a ≠ 0 → v (algebraMap F H a) = 1) →
      (u → ∀ i, v (x i) ≤ 1) →
      ∀ R : ℝ, 0 ≤ R → test v (partialD hz) u R →
      v f ≤ R ^ q * Real.exp (charge v c A)

def Available (x : σ → H) (j : J → σ)
    (hz : IsTranscendenceBasis F (x ∘ j)) : Prop :=
  ∃ n : ℕ, ∃ A : Fin n → F, ∀ ε : ℝ, 0 < ε →
    ∃ q c : ℕ, 0 < q ∧ (c:ℝ)/q < ε ∧
      ∃ f : H, f ≠ 0 ∧ Bound x j hz A q c f

def pull (v : AbsoluteValue E ℝ) (φ : H →+* E) : AbsoluteValue H ℝ := {
  toFun h := v (φ h)
  map_mul' x y := by rw [map_mul,map_mul]
  nonneg' x := v.nonneg _
  eq_zero' x := (v.eq_zero).trans (map_eq_zero φ), add_le' x y := by rw [map_add]; exact v.add_le _ _
}

variable {V I ρ : Type} [MeasurableSpace V]
  {G : GloballyValuedField E V} {τ : V → ℝ} {v : V}
  [DecidableEq ρ] {b : Frame I J ρ E}
  {t : Index I J ρ → E}

omit [Algebra ℚ H] in
theorem restrict_test {z : J → H} (hz : IsTranscendenceBasis F z)
    (hb : ∀ i, b i = D ℚ E (t i)) (φ : H →+* E) (r : ρ)
    (hc : ∀ a : F, common b (φ (algebraMap F H a)))
    (hp : ∀ j, φ (z j) = t (.inr (j,r)))
    {R : ℝ} (hu : upper G τ v b r R) :
    test (pull (G.abs v) φ) (partialD hz) (restricted G τ v b) R := by
  have hr (y : H) : row b r (φ y) := by
    intro i k hk
    exact annihilate hz φ (diff b i k) (fun a => hc a i k)
      (fun j => by rw [hp]; exact BLJacPrime.row_coord hb j r i k hk) y
  have he (i : J) (y : H) : diff b i r (φ y) = φ (partialD hz i y) := by
    apply BLRowDeriv.compare hz φ _ _ (fun a => hc a i r) _ y
    intro k
    rw [hp,BLJacPrime.diff_row hb,partial_apply]
    simp only [and_true, apply_ite φ, map_zero, map_one]
  intro y h
  have hall := hu (fun j => φ (y j)) (fun j => hr _) h
  change G.abs v (φ _) ≤ R
  rw [RingHom.map_det]
  have e : (Matrix.of fun i j => partialD hz i (y j) / y j).map φ =
      Matrix.of (fun i j => diff b i r (φ (y j)) / φ (y j)) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.of_apply,he,map_div₀]
  change G.abs v ((Matrix.of fun i j => partialD hz i (y j) / y j).map φ).det ≤ R
  rw [e]
  exact hall

theorem propagate {n q c : ℕ} {x : σ → H} {j : J → σ}
    {hz : IsTranscendenceBasis F (x ∘ j)} {A : Fin n → F} {f : H}
    (cert : Bound x j hz A q c f)
    (hb : ∀ i, b i = D ℚ E (t i)) (φ : H →+* E) (r : ρ)
    (hc : ∀ a : F, common b (φ (algebraMap F H a)))
    (hp : ∀ i, φ (x (j i)) = t (.inr (i,r)))
    (ht : ∀ a : ℚ, a ≠ 0 → G.abs v (algebraMap ℚ E a) = 1)
    (hx : 0 < τ v → ∀ i, G.abs v (φ (x i)) ≤ 1)
    (R : ℝ) (hR : 0 ≤ R) (hu : upper G τ v b r R) :
    G.abs v (φ f) ≤ R ^ q * Real.exp (loss G c (fun i => φ (algebraMap F H (A i))) v) := by
  have hφ : φ.comp (algebraMap ℚ H) = algebraMap ℚ E := Subsingleton.elim _ _
  apply cert (pull (G.abs v) φ) _ _ (restricted G τ v b) _ (fun h => hx h.1) R hR
    (restrict_test hz hb φ r hc hp hu)
  · intro a b
    change G.abs v (φ (a+b)) ≤ _
    rw [map_add]
    exact G.nonarch v _ _
  · intro a ha
    change G.abs v (φ (algebraMap ℚ H a)) = 1
    rw [← RingHom.comp_apply,hφ]
    exact ht _ ha
  · intro h a ha
    exact h.2 _ ((map_ne_zero_iff φ φ.injective).mpr (map_ne_zero_iff _ (algebraMap F H).injective |>.mpr ha)) (hc a)

omit [Fintype J] [Algebra ℚ H] in
theorem common_field {B : Type} [Field B] [CharZero B] [Algebra ℚ B]
    {t₀ : I → B} (h₀ : IsTranscendenceBasis ℚ t₀)
    (hb : ∀ i, b i = D ℚ E (t i)) (φ : B →+* E)
    (hp : ∀ i, φ (t₀ i) = t (.inl i)) :
    ∀ a, common b (φ a) := by
  intro a i r
  exact on_base h₀ φ (diff b i r) (fun k => by rw [hp]; exact BLJacPrime.diff_base hb k i r) a

end BLRowCert
end
end
