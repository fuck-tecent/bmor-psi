import Mathlib

namespace FaltingsAddLawsProof

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped BigOperators TensorProduct

noncomputable section

def evalV {R : Type} [CommRing R] {Y : Scheme}
    (P : Spec (CommRingCat.of R) ⟶ Y) (U : Y.Opens)
    (s : Y.presheaf.obj (Opposite.op U)) : R :=
  @dite R (⊤ ≤ (TopologicalSpace.Opens.map P.base).obj U)
    (Classical.propDecidable _)
    (fun h => (Scheme.ΓSpecIso (CommRingCat.of R)).hom (P.appLE U ⊤ h s))
    (fun _ => 0)

abbrev Sec {Y : Scheme.{0}} (U : Y.Opens) : CommRingCat.{0} :=
  Y.presheaf.obj (Opposite.op U)

def ev {R : CommRingCat.{0}} {Y : Scheme.{0}} (p : Spec R ⟶ Y)
    (U : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ U) : Sec U ⟶ R :=
  p.appLE U ⊤ h ≫ (Scheme.ΓSpecIso R).hom

theorem evalV_eq_ev {R : Type} [CommRing R] {Y : Scheme.{0}}
    (P : Spec (CommRingCat.of R) ⟶ Y) (U : Y.Opens)
    (h : ⊤ ≤ (TopologicalSpace.Opens.map P.base).obj U) (s : Sec U) :
    evalV P U s = ev P U h s := by
  rw [evalV, dif_pos h]; rfl

theorem ev_comp {R : CommRingCat.{0}} {X Y : Scheme.{0}}
    (g : Spec R ⟶ X) (b : X ⟶ Y) (V : X.Opens) (U : Y.Opens)
    (hb : V ≤ b ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ V) (hc : ⊤ ≤ (g ≫ b) ⁻¹ᵁ U) :
    b.appLE U V hb ≫ ev g V hg = ev (g ≫ b) U hc := by
  unfold ev
  rw [← Category.assoc]
  congr 1
  exact Scheme.Hom.appLE_comp_appLE g b U V ⊤ hb hg

theorem ev_congr {R : CommRingCat.{0}} {Y : Scheme.{0}} {p₁ p₂ : Spec R ⟶ Y}
    (he : p₁ = p₂) (U : Y.Opens) (h₁ : ⊤ ≤ p₁ ⁻¹ᵁ U) (h₂ : ⊤ ≤ p₂ ⁻¹ᵁ U) :
    ev p₁ U h₁ = ev p₂ U h₂ := by
  subst he; rfl

theorem ev_spec {R S : CommRingCat.{0}} (u : S ⟶ R) :
    ev (Spec.map u) ⊤ (by simp) = (Scheme.ΓSpecIso S).hom ≫ u := by
  have happ : (Spec.map u).appLE ⊤ ⊤ (by simp) = (Spec.map u).appTop := by
    dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  unfold ev
  rw [happ]
  exact Scheme.ΓSpecIso_naturality u

theorem spec_ev {R S : CommRingCat.{0}} (p : Spec R ⟶ Spec S) :
    Spec.map ((Scheme.ΓSpecIso S).inv ≫ ev p ⊤ (by simp)) = p := by
  let v := (Scheme.Spec.preimage p).unop
  have hv : Spec.map v = p := Scheme.Spec.map_preimage p
  rw [← hv, ev_spec]
  simp

def intoChart {R : CommRingCat.{0}} {Y : Scheme.{0}} {U : Y.Opens}
    (hU : IsAffineOpen U) (v : Sec U ⟶ R) : Spec R ⟶ Y :=
  Spec.map v ≫ hU.fromSpec

theorem landsChart {R : CommRingCat.{0}} {Y : Scheme.{0}} {U : Y.Opens}
    (hU : IsAffineOpen U) (v : Sec U ⟶ R) :
    ⊤ ≤ intoChart hU v ⁻¹ᵁ U := by
  intro x _
  have hmem : hU.fromSpec (Spec.map v x) ∈ Set.range hU.fromSpec := Set.mem_range_self _
  rw [hU.range_fromSpec] at hmem
  exact hmem

theorem lands_fromSpec {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U) :
    ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := by
  intro x _
  have hmem : hU.fromSpec x ∈ Set.range hU.fromSpec := Set.mem_range_self _
  rw [hU.range_fromSpec] at hmem
  exact hmem

theorem appLE_fromSpec_eq {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec.appLE U ⊤ (lands_fromSpec hU) = (Scheme.ΓSpecIso (Sec U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  simp

theorem chart_ev {R : CommRingCat.{0}} {Y : Scheme.{0}} {U : Y.Opens}
    (hU : IsAffineOpen U) (v : Sec U ⟶ R) :
    ev (intoChart hU v) U (landsChart hU v) = v := by
  have h1 := ev_comp (Spec.map v) hU.fromSpec ⊤ U (lands_fromSpec hU) (by simp) (landsChart hU v)
  exact h1.symm.trans (by rw [ev_spec, appLE_fromSpec_eq]; simp)

theorem ev_fromSpec {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U) :
    ev hU.fromSpec U (lands_fromSpec hU) = 𝟙 (Sec U) := by
  unfold ev
  rw [appLE_fromSpec_eq]
  simp

theorem recoverChart {R : CommRingCat.{0}} {Y : Scheme.{0}} {U : Y.Opens}
    (hU : IsAffineOpen U) (p : Spec R ⟶ Y) (hp : ⊤ ≤ p ⁻¹ᵁ U) :
    intoChart hU (ev p U hp) = p := by
  have hh : Set.range p.base ⊆ Set.range hU.fromSpec.base := by
    rw [hU.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact hp (show x ∈ (⊤ : (Spec R).Opens) from trivial)
  let q := IsOpenImmersion.lift hU.fromSpec p hh
  let v := (Scheme.Spec.preimage q).unop
  have he : intoChart hU v = p := by
    change Scheme.Spec.map (Scheme.Spec.preimage q) ≫ hU.fromSpec = p
    rw [Functor.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  have hvalue : ev p U hp = v :=
    (ev_congr he U (landsChart hU v) hp).symm.trans (chart_ev hU v)
  simpa [hvalue] using he

def scalars {F : Type} [Field F] {Y : Scheme.{0}}
    (b : Y ⟶ Spec (CommRingCat.of F)) (U : Y.Opens) :
    CommRingCat.of F ⟶ Sec U :=
  (Scheme.ΓSpecIso _).inv ≫ b.appLE ⊤ U (by simp)

theorem over_iff {F : Type} [Field F] {R : CommRingCat.{0}} {Y : Scheme.{0}}
    (b : Y ⟶ Spec (CommRingCat.of F)) (p : Spec R ⟶ Y) (w : CommRingCat.of F ⟶ R)
    (U : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ U) :
    p ≫ b = Spec.map w ↔ scalars b U ≫ ev p U h = w := by
  unfold scalars
  rw [Category.assoc, ev_comp p b U ⊤ (by intro _ _; trivial) h (by intro _ _; trivial)]
  constructor
  · intro e
    rw [e, ev_spec]
    simp
  · intro e
    rw [← e, spec_ev]

theorem fromSpec_comp_base {F : Type} [Field F] {Y : Scheme.{0}}
    (b : Y ⟶ Spec (CommRingCat.of F)) {U : Y.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ b = Spec.map (scalars b U) := by
  apply (over_iff b hU.fromSpec (scalars b U) U (lands_fromSpec hU)).mpr
  rw [ev_fromSpec, Category.comp_id]

theorem evalV_ne_zero_iff_mem_basicOpen {Ω : Type} [Field Ω] {Y : Scheme.{0}}
    {U : Y.Opens} (hU : IsAffineOpen U)
    (P : Spec (CommRingCat.of Ω) ⟶ Y) (hPU : ⊤ ≤ P ⁻¹ᵁ U)
    (s : Sec U) (V : Y.Opens) (hV : U ⊓ V = Y.basicOpen s) :
    evalV P U s ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ V := by
  let g := ev P U hPU
  have hP : intoChart hU g = P := recoverChart hU P hPU
  rw [evalV_eq_ev P U hPU s]
  have hbasic : hU.fromSpec ⁻¹ᵁ Y.basicOpen s = PrimeSpectrum.basicOpen s :=
    hU.fromSpec_preimage_basicOpen s
  have pointwise (x : PrimeSpectrum Ω) : P x ∈ V ↔ g s ≠ 0 := by
    have hu : P x ∈ U := hPU (show x ∈ (⊤ : (Spec (CommRingCat.of Ω)).Opens) from trivial)
    calc
      P x ∈ V ↔ P x ∈ U ⊓ V := (and_iff_right hu).symm
      _ ↔ P x ∈ Y.basicOpen s := by rw [hV]
      _ ↔ Spec.map g x ∈ PrimeSpectrum.basicOpen s := by
        rw [← hP, intoChart, ← hbasic]; rfl
      _ ↔ g s ≠ 0 := by
        change g s ∉ x.asIdeal ↔ _
        rw [Ideal.eq_bot_of_prime x.asIdeal]
        rfl
  constructor
  · intro hs x _
    exact (pointwise x).2 hs
  · intro h
    let pt : PrimeSpectrum Ω := ⟨⊥, inferInstance⟩
    exact (pointwise pt).1 (h (show pt ∈ (⊤ : (Spec (CommRingCat.of Ω)).Opens) from trivial))

/-! ### Homogenization and equation assembly -/

section Homog

variable {ι k : Type*} [Field k]

private def wt (a : ι →₀ ℕ) : ℕ := a.sum fun _ n => n

def homog (j : ι) (d : ℕ) (p : MvPolynomial ι k) : MvPolynomial ι k :=
  ∑ a ∈ p.support, X j ^ (d - wt a) * monomial a (p.coeff a)

private theorem wt_le {a : ι →₀ ℕ} {p : MvPolynomial ι k} (ha : a ∈ p.support) :
    wt a ≤ p.totalDegree := by
  classical
  exact Finset.le_sup (f := fun b => b.sum fun _ n => n) ha

theorem X_mul_homog_isHomogeneous (j : ι) (d : ℕ) (p : MvPolynomial ι k)
    (hd : p.totalDegree ≤ d) :
    (X j * homog j d p).IsHomogeneous (d + 1) := by
  classical
  have hx : (X j : MvPolynomial ι k).IsHomogeneous 1 := isHomogeneous_X k j
  have term (a : ι →₀ ℕ) (ha : a ∈ p.support) :
      ((X j : MvPolynomial ι k) ^ (d - wt a) *
        monomial a (p.coeff a)).IsHomogeneous d := by
    have hm : (monomial a (p.coeff a)).IsHomogeneous (wt a) := by
      intro d hd
      rw [coeff_monomial] at hd
      split_ifs at hd with h
      · subst h; simp [Finsupp.weight_apply, wt, Finsupp.sum]
      · exact (hd rfl).elim
    have hp : ((X j : MvPolynomial ι k) ^ (d - wt a)).IsHomogeneous (d - wt a) := by
      simpa using hx.pow (d - wt a)
    simpa only [Nat.sub_add_cancel ((wt_le ha).trans hd)] using hp.mul hm
  have sum_hom (s : Finset (ι →₀ ℕ)) (hs : s ⊆ p.support) :
      (∑ a ∈ s, (X j : MvPolynomial ι k) ^ (d - wt a) *
        monomial a (p.coeff a)).IsHomogeneous d := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      intro e he
      simp at he
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (term a (hs (Finset.mem_insert_self _ _))).add
        (ih (fun _ h => hs (Finset.mem_insert_of_mem h)))
  simpa only [Nat.add_comm 1 d, homog] using
    hx.mul (sum_hom p.support (fun _ h => h))

variable {K : Type*} [Field K] [Algebra k K]

theorem eval_X_mul_homog_zero (j : ι) (d : ℕ) (p : MvPolynomial ι k)
    (y : ι → K) (hj : y j = 0) :
    aeval y (X j * homog j d p) = 0 := by
  simp [hj]

private theorem prod_rescale (j : ι) (a : ι →₀ ℕ) (y : ι → K) (hj : y j ≠ 0) :
    a.prod (fun i n => y i ^ n) =
      y j ^ wt a * a.prod (fun i n => (y i / y j) ^ n) := by
  classical
  change (∏ i ∈ a.support, y i ^ a i) =
    y j ^ (∑ i ∈ a.support, a i) * ∏ i ∈ a.support, (y i / y j) ^ a i
  generalize a.support = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, div_pow] at *
    rw [ih]
    field_simp [hj]

theorem eval_X_mul_homog_ne (j : ι) (d : ℕ) (p : MvPolynomial ι k)
    (hd : p.totalDegree ≤ d) (y : ι → K) (hj : y j ≠ 0) :
    aeval y (X j * homog j d p) =
      y j ^ (d + 1) * aeval (fun i => y i / y j) p := by
  classical
  let z := fun i => y i / y j
  have expand_eval :
      aeval z p = ∑ a ∈ p.support, aeval z (monomial a (p.coeff a)) := by
    simpa only [map_sum] using congrArg (aeval z) p.as_sum
  have he : aeval y (homog j d p) = y j ^ d * aeval z p := by
    rw [homog, map_sum, expand_eval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have ht := Nat.sub_add_cancel ((wt_le ha).trans hd)
    have hm : aeval y (monomial a (p.coeff a)) =
        y j ^ wt a * aeval z (monomial a (p.coeff a)) := by
      simp only [aeval_monomial, z]
      rw [prod_rescale j a y hj]
      ring
    calc
      _ = y j ^ (d - wt a) * (y j ^ wt a * aeval z (monomial a (p.coeff a))) := by
        simp only [map_mul, map_pow, aeval_X, hm]
      _ = _ := by rw [← mul_assoc, ← pow_add, ht]
  rw [map_mul, aeval_X, he, pow_succ]
  ring

theorem factor_surjection
    {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T]
    (f : R →ₐ[k] S) (g : R →ₐ[k] T) (hf : Function.Surjective f)
    (hk : ∀ x, f x = 0 → g x = 0) :
    ∃ l : S →ₐ[k] T, ∀ x, l (f x) = g x := by
  classical
  choose s hs using hf
  have compat {x y : R} (h : f x = f y) : g x = g y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hk _ (by simp [h])
  let l : S →ₐ[k] T := {
    toFun := fun b => g (s b)
    map_zero' := by rw [← map_zero g]; apply compat; simp [hs]
    map_one' := by rw [← map_one g]; apply compat; simp [hs]
    map_add' := by intro a b; rw [← map_add]; apply compat; simp [hs]
    map_mul' := by intro a b; rw [← map_mul]; apply compat; simp [hs]
    commutes' := by intro c; rw [← g.commutes c]; apply compat; simp [hs]
  }
  exact ⟨l, fun x => compat (hs (f x))⟩

theorem assemble_equations
    {ι k K : Type*} [Fintype ι] [Field k] [Field K] [Algebra k K]
    (S : ι → Finset (MvPolynomial ι k)) (T : (ι → K) → Prop)
    (necessary : ∀ y, T y → ∀ j, y j ≠ 0 → ∀ p ∈ S j,
      aeval (fun i => y i / y j) p = 0)
    (sufficient : ∀ y j, y j ≠ 0 →
      (∀ p ∈ S j, aeval (fun i => y i / y j) p = 0) → T y) :
    ∃ (m : ℕ) (σ : Fin m → MvPolynomial ι k),
      (∀ i, ∃ e, (σ i).IsHomogeneous e) ∧
      ∀ y : ι → K, y ≠ 0 → ((∀ i, aeval y (σ i) = 0) ↔ T y) := by
  classical
  let B := Σ j, ↥(S j)
  let e := Fintype.equivFin B
  let eqn (b : B) : MvPolynomial ι k :=
    X b.1 * homog b.1 b.2.val.totalDegree b.2.val
  refine ⟨Fintype.card B, fun i => eqn (e.symm i), ?_, ?_⟩
  · intro i
    exact ⟨_, X_mul_homog_isHomogeneous _ _ _ le_rfl⟩
  · intro y hy
    constructor
    · intro hall
      obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
        by_contra! h
        exact hy (funext h)
      apply sufficient y j hj
      intro p hp
      let b : B := ⟨j, ⟨p, hp⟩⟩
      have h := hall (e b)
      dsimp only at h
      rw [e.symm_apply_apply] at h
      change aeval y (X j * homog j p.totalDegree p) = 0 at h
      rw [eval_X_mul_homog_ne j _ p le_rfl y hj] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hj)
    · intro ht i
      let b := e.symm i
      change aeval y (X b.1 * homog b.1 b.2.val.totalDegree b.2.val) = 0
      by_cases h : y b.1 = 0
      · exact eval_X_mul_homog_zero _ _ _ _ h
      · rw [eval_X_mul_homog_ne _ _ _ le_rfl y h,
            necessary y ht b.1 h b.2.val b.2.property, mul_zero]

end Homog

/-! ### Bihomogenization and common numerators -/

section Bihomog

variable {I L F K : Type*} [Field F] [Field K] [Algebra F K]

abbrev evXY (x y : I → K) : MvPolynomial (I ⊕ I) F →ₐ[F] K :=
  MvPolynomial.aeval (Sum.elim x y)

private theorem evL (x y : I → K) (i : I) :
    evXY (F := F) x y (X (Sum.inl i)) = x i := by simp [evXY]

private theorem evR (x y : I → K) (i : I) :
    evXY (F := F) x y (X (Sum.inr i)) = y i := by simp [evXY]

private def Clears (j k : I) (p q : MvPolynomial (I ⊕ I) F) (d e : ℕ) : Prop :=
  ∀ x y : I → K, x j ≠ 0 → y k ≠ 0 →
    evXY x y q =
      x j ^ d * y k ^ e * evXY (fun i => x i / x j) (fun i => y i / y k) p

private def pad (j k : I) (a b : ℕ) (q : MvPolynomial (I ⊕ I) F) :
    MvPolynomial (I ⊕ I) F :=
  X (Sum.inl j) ^ a * X (Sum.inr k) ^ b * q

private theorem clears_pad {j k : I} {p q : MvPolynomial (I ⊕ I) F}
    {d e D E : ℕ} (hd : d ≤ D) (he : e ≤ E)
    (h : Clears (K := K) j k p q d e) :
    Clears (K := K) j k p (pad j k (D - d) (E - e) q) D E := by
  intro x y hx hy
  simp only [pad, map_mul, map_pow, evL, evR, h x y hx hy]
  conv_rhs =>
    rw [← Nat.sub_add_cancel hd, ← Nat.sub_add_cancel he, pow_add, pow_add]
  ring

private theorem exists_clears (j k : I) (p : MvPolynomial (I ⊕ I) F) :
    ∃ (d e : ℕ) (q : MvPolynomial (I ⊕ I) F), Clears (K := K) j k p q d e := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, 0, C a, ?_⟩
    intro x y _ _; simp [evXY]
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨d₁, e₁, q₁, h₁⟩ := ih₁
    obtain ⟨d₂, e₂, q₂, h₂⟩ := ih₂
    let D := max d₁ d₂
    let E := max e₁ e₂
    have H₁ := clears_pad (le_max_left d₁ d₂) (le_max_left e₁ e₂) h₁
    have H₂ := clears_pad (le_max_right d₁ d₂) (le_max_right e₁ e₂) h₂
    refine ⟨D, E, pad j k (D - d₁) (E - e₁) q₁ + pad j k (D - d₂) (E - e₂) q₂, ?_⟩
    intro x y hx hy
    rw [map_add, H₁ x y hx hy, H₂ x y hx hy, map_add]
    ring
  | mul_X p i ih =>
    obtain ⟨d, e, q, h⟩ := ih
    cases i with
    | inl i =>
      refine ⟨d + 1, e, q * X (Sum.inl i), ?_⟩
      intro x y hx hy
      simp only [map_mul, evL, h x y hx hy, pow_succ]
      field_simp [hx]
    | inr i =>
      refine ⟨d, e + 1, q * X (Sum.inr i), ?_⟩
      intro x y hx hy
      simp only [map_mul, evR, h x y hx hy, pow_succ]
      field_simp [hy]

theorem exists_bihomog_family [Fintype L] (j k : I)
    (p : L → MvPolynomial (I ⊕ I) F) :
    ∃ (D E : ℕ) (q : L → MvPolynomial (I ⊕ I) F),
      ∀ (l : L) (x y : I → K),
        ((x j = 0 ∨ y k = 0) → evXY x y (q l) = 0) ∧
        (x j ≠ 0 → y k ≠ 0 →
          evXY x y (q l) =
            x j ^ (D + 1) * y k ^ (E + 1) *
              evXY (fun i => x i / x j) (fun i => y i / y k) (p l)) := by
  classical
  choose d e w hw using fun l => exists_clears (K := K) j k (p l)
  let D := Finset.univ.sup d
  let E := Finset.univ.sup e
  have hd (l : L) : d l ≤ D := Finset.le_sup (Finset.mem_univ l)
  have he (l : L) : e l ≤ E := Finset.le_sup (Finset.mem_univ l)
  refine ⟨D, E, fun l =>
    X (Sum.inl j) * X (Sum.inr k) * pad j k (D - d l) (E - e l) (w l), ?_⟩
  intro l x y
  constructor
  · rintro (h | h) <;> simp [evXY, h]
  · intro hx hy
    have H := clears_pad (hd l) (he l) (hw l)
    simp only [map_mul, evL, evR, H x y hx hy, pow_succ]
    ring

theorem exists_common_numerators {R : Type*} [CommRing R] [Fintype L]
    (f : R) (a : L → R) (d : L → ℕ) (t : L)
    (hat : a t = 1) (hdt : d t = 0) :
    ∃ (N : ℕ) (b : L → R),
      b t = f ^ N ∧
      (∀ (u : R →+* K), u f = 0 → ∀ l, u (b l) = 0) ∧
      (∀ (u : R →+* K) (z : L → K),
        (∀ l, u (a l) = u f ^ d l * z l) →
        ∀ l, u (b l) = u f ^ N * z l) := by
  classical
  let N := Finset.univ.sup d + 1
  have hd (l : L) : d l < N := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ l))
  refine ⟨N, fun l => a l * f ^ (N - d l), ?_, ?_, ?_⟩
  · simp [hat, hdt]
  · intro u hu l
    have hn : N - d l ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (hd l))
    simp [map_mul, map_pow, hu, zero_pow hn]
  · intro u z hz l
    have hsum : d l + (N - d l) = N := by have := hd l; omega
    rw [map_mul, map_pow, hz l]
    calc
      u f ^ d l * z l * u f ^ (N - d l) =
          (u f ^ d l * u f ^ (N - d l)) * z l := by ring
      _ = u f ^ N * z l := by rw [← pow_add, hsum]

end Bihomog

/-! ### Affine product cover and group subtraction bridge -/

section ProductBridge

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

abbrev ChartRing (A : CategoryTheory.Grp (Over (Spec (CommRingCat.of F))))
    (U : A.X.left.Opens) : Type := Sec U

instance chartAlgebra (A : CategoryTheory.Grp (Over (Spec (CommRingCat.of F))))
    (U : A.X.left.Opens) : Algebra F (ChartRing A U) :=
  (scalars A.X.hom U).hom.toAlgebra

abbrev source (F E : Type) [Field F] [CommRing E] [Algebra F E] :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F E)))

def evalVAlgHom {A : CategoryTheory.Grp (Over (Spec (CommRingCat.of F)))}
    {E : Type} [CommRing E] [Algebra F E]
    (P : source F E ⟶ A.X) {U : A.X.left.Opens}
    (h : ⊤ ≤ P.left ⁻¹ᵁ U) : ChartRing A U →ₐ[F] E where
  __ := (ev P.left U h).hom
  commutes' c := DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom
      ((over_iff A.X.hom P.left _ U h).mp (Over.w P))) c

def chartPoint {A : CategoryTheory.Grp (Over (Spec (CommRingCat.of F)))}
    {E : Type} [CommRing E] [Algebra F E]
    {U : A.X.left.Opens} (hU : IsAffineOpen U) (v : ChartRing A U →ₐ[F] E) :
    source F E ⟶ A.X :=
  Over.homMk (intoChart hU (CommRingCat.ofHom v.toRingHom)) (by
    apply (over_iff A.X.hom _ _ U (landsChart hU _)).mpr
    rw [chart_ev]
    ext c
    exact v.commutes c)

def changePoint {E L : Type} [CommRing E] [CommRing L]
    [Algebra F E] [Algebra F L] (u : E →ₐ[F] L) : source F L ⟶ source F E :=
  Over.homMk (Spec.map (CommRingCat.ofHom u.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact u.commutes c)

theorem change_chart {A : CategoryTheory.Grp (Over (Spec (CommRingCat.of F)))}
    {E L : Type} [CommRing E] [CommRing L]
    [Algebra F E] [Algebra F L] {U : A.X.left.Opens} (hU : IsAffineOpen U)
    (u : E →ₐ[F] L) (v : ChartRing A U →ₐ[F] E)
    (P : source F L ⟶ A.X) (hp : ⊤ ≤ P.left ⁻¹ᵁ U)
    (e : u.comp v = evalVAlgHom P hp) :
    changePoint u ≫ chartPoint hU v = P := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ ≫ hU.fromSpec = P.left
  rw [← Category.assoc, ← Spec.map_comp]
  have ee := congrArg (fun w : ChartRing A U →ₐ[F] L => CommRingCat.ofHom w.toRingHom) e
  exact (congrArg (intoChart hU) ee).trans (recoverChart hU P.left hp)

theorem principal_cover {B : Type} [CommRing B] {Y : Scheme.{0}}
    {ι : Type} (g : Spec (CommRingCat.of B) ⟶ Y) (V : ι → Y.Opens)
    (hc : ⨆ i, V i = ⊤) :
    ∃ (n : ℕ) (f : Fin n → B) (t : Fin n → ι),
      (∀ a, PrimeSpectrum.basicOpen (f a) ≤ g ⁻¹ᵁ V (t a)) ∧
      ∀ x : PrimeSpectrum B, ∃ a, x ∈ PrimeSpectrum.basicOpen (f a) := by
  classical
  have allx (x : PrimeSpectrum B) : ∃ i, g x ∈ V i := by
    have hx : g x ∈ ⨆ i, V i := hc.symm ▸ (show g x ∈ (⊤ : Y.Opens) from trivial)
    simpa using hx
  choose i hi using allx
  have refineAt (x : PrimeSpectrum B) :
      ∃ b : B, x ∈ PrimeSpectrum.basicOpen b ∧
        PrimeSpectrum.basicOpen b ≤ g ⁻¹ᵁ V (i x) := by
    let W : TopologicalSpace.Opens (PrimeSpectrum B) := g ⁻¹ᵁ V (i x)
    have hx : x ∈ W := hi x
    obtain ⟨_, ⟨b, rfl⟩, hm, hs⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx W.isOpen
    exact ⟨b, hm, hs⟩
  choose b hm hs using refineAt
  let W (x : PrimeSpectrum B) := (PrimeSpectrum.basicOpen (b x) : Set (PrimeSpectrum B))
  have h : Set.univ ⊆ ⋃ x, W x := fun x _ => Set.mem_iUnion.mpr ⟨x, hm x⟩
  obtain ⟨s, hfin⟩ := isCompact_univ.elim_finite_subcover W
    (fun x => (PrimeSpectrum.basicOpen (b x)).isOpen) h
  let e := (Fintype.equivFin (↥s)).symm
  refine ⟨_, fun a => b (e a), fun a => i (e a), fun a => hs _, fun x => ?_⟩
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hfin (Set.mem_univ x))
  obtain ⟨hy', hxy⟩ := Set.mem_iUnion.mp hy
  exact ⟨e.symm ⟨y, hy'⟩, by simpa [e, W] using hxy⟩

def toOpen {B : CommRingCat.{0}} (D : (Spec B).Opens) : B ⟶ Γ(Spec B, D) :=
  (Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.map (homOfLE le_top).op

theorem clearAway {B : CommRingCat.{0}} (f : B)
    (z : Γ(Spec B, (Spec B).basicOpen ((Scheme.ΓSpecIso B).inv f))) :
    ∃ (a : B) (d : ℕ), toOpen _ a = toOpen _ f ^ d * z := by
  let r : Γ(Spec B, ⊤) := (Scheme.ΓSpecIso B).inv f
  let D : (Spec B).Opens := (Spec B).basicOpen r
  letI : IsLocalization.Away r Γ(Spec B, D) :=
    AlgebraicGeometry.isLocalization_away_of_isAffine r
  obtain ⟨⟨a', ⟨_, ⟨d, rfl⟩⟩⟩, h⟩ :=
    IsLocalization.surj (S := Γ(Spec B, D)) (Submonoid.powers r) z
  refine ⟨(Scheme.ΓSpecIso B).hom a', d, ?_⟩
  have ha' : (Scheme.ΓSpecIso B).inv ((Scheme.ΓSpecIso B).hom a') = a' := by
    have := congrArg (fun m : Γ(Spec B, ⊤) ⟶ Γ(Spec B, ⊤) => m a') (Scheme.ΓSpecIso B).hom_inv_id
    simpa using this
  have hmap (x : Γ(Spec B, ⊤)) :
      algebraMap Γ(Spec B, ⊤) Γ(Spec B, D) x = (Spec B).presheaf.map (homOfLE le_top).op x := rfl
  change (Spec B).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso B).inv ((Scheme.ΓSpecIso B).hom a')) =
    ((Spec B).presheaf.map (homOfLE le_top).op r) ^ d * z
  rw [ha', ← hmap a', ← hmap r]
  simpa [map_pow, mul_comm] using h.symm

theorem ev_scalar {B L : CommRingCat.{0}}
    (w : B ⟶ L) (D : (Spec B).Opens)
    (h : ⊤ ≤ Spec.map w ⁻¹ᵁ D) (b : B) :
    ev (Spec.map w) D h (toOpen D b) = w b := by
  have e' : toOpen D ≫ ev (Spec.map w) D h = w := by
    unfold toOpen
    rw [Category.assoc]
    have hcomp := ev_comp (Spec.map w) (𝟙 (Spec B)) D ⊤ (by intro _ _; trivial) h
      (by intro _ _; trivial)
    rw [Category.comp_id] at hcomp
    have hid : Scheme.Hom.appLE (𝟙 (Spec B)) ⊤ D (by intro _ _; trivial) =
        (Spec B).presheaf.map (homOfLE le_top).op := by
      dsimp only [Scheme.Hom.appLE]
      simp
    rw [← hid, hcomp, ev_spec, Iso.inv_hom_id_assoc]
  exact congrArg (fun v : B ⟶ L => v b) e'

theorem exists_ideal_zeroLocus_of_isClosed
    (A : CategoryTheory.Grp (Over (Spec (CommRingCat.of F))))
    {U : A.X.left.Opens} (hU : IsAffineOpen U) (X : Set A.X.left) (hX : IsClosed X) :
    ∃ I : Ideal (ChartRing A U),
      (∀ P : source F Ω ⟶ A.X,
        ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj U →
        Set.range P.left ⊆ X → ∀ s ∈ I, evalV P.left U s = 0) ∧
      (∀ l : ChartRing A U →ₐ[F] Ω, (∀ s ∈ I, l s = 0) →
        ∃ P : source F Ω ⟶ A.X,
          ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj U ∧
          Set.range P.left ⊆ X ∧ ∀ s : ChartRing A U, evalV P.left U s = l s) := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (hX.preimage hU.fromSpec.continuous)
  have hx (g : Sec U ⟶ CommRingCat.of Ω) (x : PrimeSpectrum Ω) :
      (intoChart hU g) x ∈ X ↔ ∀ s ∈ I, g s = 0 := by
    have hmem : (intoChart hU g) x ∈ X ↔ Spec.map g x ∈ PrimeSpectrum.zeroLocus (I : Set (ChartRing A U)) := by
      rw [← hI]; rfl
    rw [hmem]
    change (∀ ⦃s⦄, s ∈ I → g s ∈ x.asIdeal) ↔ _
    rw [Ideal.eq_bot_of_prime x.asIdeal]
    exact ⟨fun h s hs => h hs, fun h _ hs => h _ hs⟩
  refine ⟨I, ?_, ?_⟩
  · intro P hP hr s hs
    let g := ev P.left U hP
    have hrec : intoChart hU g = P.left := recoverChart hU P.left hP
    rw [evalV_eq_ev P.left U hP s]
    let pt : PrimeSpectrum Ω := ⟨⊥, inferInstance⟩
    have hmem : (intoChart hU g) pt ∈ X := by rw [hrec]; exact hr ⟨pt, rfl⟩
    exact (hx g pt).1 hmem s hs
  · intro l hl
    let P := chartPoint hU l
    refine ⟨P, landsChart hU _, ?_, fun s => ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (hx (CommRingCat.ofHom l.toRingHom) x).2 hl
    · rw [evalV_eq_ev P.left U (landsChart hU _) s]
      change (ev (intoChart hU (CommRingCat.ofHom l.toRingHom)) U _) s = l s
      rw [chart_ev]; rfl

theorem exists_finite_cover_on_product
    (A : CategoryTheory.Grp (Over (Spec (CommRingCat.of F))))
    {r : ℕ} (dom : Fin (r + 1) → A.X.left.Opens)
    (haff : ∀ j, IsAffineOpen (dom j)) (hcov : ⨆ j, dom j = ⊤)
    (rat : ∀ j, Fin (r + 1) → Sec (dom j)) (hrat1 : ∀ j, rat j j = 1)
    (j k : Fin (r + 1)) :
    letI : Group (source F Ω ⟶ A.X) := CategoryTheory.Hom.group
    ∃ (κ : ℕ)
      (f : Fin κ → TensorProduct F (ChartRing A (dom j)) (ChartRing A (dom k)))
      (t : Fin κ → Fin (r + 1))
      (a : Fin κ → Fin (r + 1) → TensorProduct F (ChartRing A (dom j)) (ChartRing A (dom k)))
      (d : Fin κ → Fin (r + 1) → ℕ),
      (∀ α, a α (t α) = 1 ∧ d α (t α) = 0) ∧
      (∀ (u : TensorProduct F (ChartRing A (dom j)) (ChartRing A (dom k)) →ₐ[F] Ω), ∃ α, u (f α) ≠ 0) ∧
      (∀ (P Q : source F Ω ⟶ A.X)
        (hPj : ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j))
        (hQk : ⊤ ≤ (TopologicalSpace.Opens.map Q.left.base).obj (dom k)),
        let uP := evalVAlgHom P hPj
        let uQ := evalVAlgHom Q hQk
        let u := Algebra.TensorProduct.lift uP uQ (fun _ _ => Commute.all _ _)
        ∀ α, u (f α) ≠ 0 →
          ∃ _hPQ : ⊤ ≤ (TopologicalSpace.Opens.map (P * Q⁻¹).left.base).obj (dom (t α)),
            ∀ l : Fin (r + 1), u (a α l) =
              u (f α) ^ d α l * evalV (P * Q⁻¹).left (dom (t α)) (rat (t α) l)) := by
  classical
  letI : Group (source F Ω ⟶ A.X) := CategoryTheory.Hom.group
  let T := TensorProduct F (ChartRing A (dom j)) (ChartRing A (dom k))
  letI : Group (source F T ⟶ A.X) := CategoryTheory.Hom.group
  let p : source F T ⟶ A.X := chartPoint (haff j) Algebra.TensorProduct.includeLeft
  let q : source F T ⟶ A.X := chartPoint (haff k) Algebra.TensorProduct.includeRight
  let δ : source F T ⟶ A.X := p * q⁻¹
  obtain ⟨n, f, t, hf, hall⟩ := principal_cover δ.left dom hcov
  let T' : CommRingCat.{0} := CommRingCat.of T
  let D (i : Fin n) : (Spec T').Opens := (Spec T').basicOpen ((Scheme.ΓSpecIso T').inv (f i))
  have hDeq (i : Fin n) : D i = PrimeSpectrum.basicOpen (f i) :=
    AlgebraicGeometry.basicOpen_eq_of_affine (R := T') (f i)
  have hf' (i : Fin n) : D i ≤ δ.left ⁻¹ᵁ dom (t i) := (hDeq i).symm ▸ hf i
  let z (i : Fin n) (l : Fin (r + 1)) : Γ(Spec T', D i) :=
    δ.left.appLE (dom (t i)) (D i) (hf' i) (rat (t i) l)
  have clear (i : Fin n) (l : Fin (r + 1)) :
      ∃ (a : T') (d : ℕ), (l = t i → a = 1 ∧ d = 0) ∧
        toOpen (D i) a = toOpen (D i) (f i) ^ d * z i l := by
    by_cases hl : l = t i
    · subst l
      exact ⟨1, 0, by simp, by simp [z, hrat1]⟩
    · obtain ⟨a, d, h⟩ := clearAway (B := T') (f i) (z i l)
      exact ⟨a, d, by simp [hl], h⟩
  choose a d had he using clear
  refine ⟨n, f, t, a, d, fun i => had i _ rfl, ?_, ?_⟩
  · intro u
    let x : PrimeSpectrum T := ⟨RingHom.ker u.toRingHom, RingHom.ker_isPrime _⟩
    obtain ⟨i, hi⟩ := hall x
    exact ⟨i, hi⟩
  · intro P Q hp hq uP uQ u i hne
    have ep : changePoint u ≫ p = P := by
      apply change_chart _ _ _ _ hp
      ext x; simp [u, uP]
    have eq' : changePoint u ≫ q = Q := by
      apply change_chart _ _ _ _ hq
      ext x; simp [u, uQ]
    have ec : changePoint u ≫ δ = P * Q⁻¹ := by
      let φ : (source F T ⟶ A.X) →* (source F Ω ⟶ A.X) :=
        ((yonedaGrpObj A.X).map (changePoint u).op).hom
      have hφ : φ (p * q⁻¹) = φ p * (φ q)⁻¹ := by rw [map_mul, map_inv]
      change changePoint u ≫ (p * q⁻¹) = (changePoint u ≫ p) * (changePoint u ≫ q)⁻¹ at hφ
      exact hφ.trans (by rw [ep, eq'])
    let w := CommRingCat.ofHom u.toRingHom
    have ec' : Spec.map w ≫ δ.left = (P * Q⁻¹).left :=
      congrArg (fun m : source F Ω ⟶ A.X => m.left) ec
    have hD : ⊤ ≤ Spec.map w ⁻¹ᵁ D i := by
      intro (x : PrimeSpectrum Ω) _
      change Spec.map w x ∈ D i
      rw [hDeq i]
      change u (f i) ∉ x.asIdeal
      rw [Ideal.eq_bot_of_prime x.asIdeal]
      exact hne
    have hc : ⊤ ≤ (Spec.map w ≫ δ.left) ⁻¹ᵁ dom (t i) :=
      fun _ hx => hf' i (hD hx)
    have hc' : ⊤ ≤ (P * Q⁻¹).left ⁻¹ᵁ dom (t i) := ec' ▸ hc
    refine ⟨hc', fun l => ?_⟩
    have es : ev (Spec.map w) (D i) hD (z i l) = ev (P * Q⁻¹).left (dom (t i)) hc' (rat (t i) l) := by
      have h1 := congrArg (fun m : Sec (dom (t i)) ⟶ CommRingCat.of Ω => m (rat (t i) l))
        (ev_comp (Spec.map w) δ.left (D i) (dom (t i)) (hf' i) hD hc)
      have h2 := congrArg (fun m : Sec (dom (t i)) ⟶ CommRingCat.of Ω => m (rat (t i) l))
        (ev_congr ec' (dom (t i)) hc hc')
      exact h1.trans h2
    rw [evalV_eq_ev (P * Q⁻¹).left (dom (t i)) hc' (rat (t i) l)]
    calc
      u (a i l) = w (a i l) := rfl
      _ = ev (Spec.map w) (D i) hD (toOpen (D i) (a i l)) := (ev_scalar w (D i) hD (a i l)).symm
      _ = ev (Spec.map w) (D i) hD (toOpen (D i) (f i) ^ d i l * z i l) :=
            congrArg (fun v => ev (Spec.map w) (D i) hD v) (he i l)
      _ = ev (Spec.map w) (D i) hD (toOpen (D i) (f i)) ^ d i l *
            ev (Spec.map w) (D i) hD (z i l) := by rw [map_mul, map_pow]
      _ = u (f i) ^ d i l * ev (P * Q⁻¹).left (dom (t i)) hc' (rat (t i) l) := by
            rw [ev_scalar, es]; rfl

theorem build_sigma
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (A : CategoryTheory.Grp (Over (Spec (CommRingCat.of F))))
    {r : ℕ} (dom : Fin (r + 1) → A.X.left.Opens)
    (rat : ∀ j, Fin (r + 1) → Sec (dom j))
    (haff : ∀ j, IsAffineOpen (dom j))
    (hsurj : ∀ j, Function.Surjective (MvPolynomial.aeval (rat j) :
      MvPolynomial (Fin (r + 1)) F →ₐ[F] ChartRing A (dom j)))
    (hpivot : ∀ (P : source F Ω ⟶ A.X) (y : Fin (r + 1) → Ω),
      (∃ j, ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) ∧
        IsUnit (y j) ∧ ∀ i, y i = y j * evalV P.left _ (rat j i)) →
      ∀ j, (y j ≠ 0 ↔ ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j)) ∧
        (y j ≠ 0 → ∀ i, y i = y j * evalV P.left (dom j) (rat j i)))
    (X : Set A.X.left) (hX : IsClosed X) :
    ∃ (m : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F),
      (∀ i, ∃ e, (σ i).IsHomogeneous e) ∧
      (∀ y : Fin (r + 1) → Ω, y ≠ 0 →
        ((∀ i, MvPolynomial.aeval y (σ i) = 0) ↔
          ∃ P : source F Ω ⟶ A.X,
            (∃ j, ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) ∧
              IsUnit (y j) ∧ ∀ i, y i = y j * evalV P.left _ (rat j i)) ∧
            Set.range P.left ⊆ X)) := by
  classical
  choose I hI using fun j => exists_ideal_zeroLocus_of_isClosed (Ω := Ω) A (haff j) X hX
  let φ (j : Fin (r + 1)) : MvPolynomial (Fin (r + 1)) F →ₐ[F] ChartRing A (dom j) :=
    MvPolynomial.aeval (rat j)
  let J (j : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) F) :=
    (I j).comap (φ j).toRingHom
  have hfg (j : Fin (r + 1)) : (J j).FG := IsNoetherian.noetherian (J j)
  choose S hS using hfg
  refine assemble_equations (K := Ω) S
    (fun y => ∃ P : source F Ω ⟶ A.X,
      (∃ j, ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) ∧
        IsUnit (y j) ∧ ∀ i, y i = y j * evalV P.left _ (rat j i)) ∧
      Set.range P.left ⊆ X)
    (by
      rintro y ⟨P, hCo, hPX⟩ j hj p hp
      have hPj : ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) := (hpivot P y hCo j).1.mp hj
      have hratio : ∀ i, y i / y j = evalV P.left (dom j) (rat j i) := by
        intro i; rw [(hpivot P y hCo j).2 hj i, mul_div_cancel_left₀ _ hj]
      have hmem : p ∈ J j := hS j ▸ Ideal.subset_span hp
      have heval : aeval (fun i => y i / y j) p = evalVAlgHom P hPj (φ j p) := by
        have hcomp : (evalVAlgHom P hPj).comp (φ j) = aeval (fun i => y i / y j) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp only [AlgHom.comp_apply, φ, aeval_X, hratio i]
          exact (evalV_eq_ev P.left (dom j) hPj (rat j i)).symm
        exact (AlgHom.congr_fun hcomp p).symm
      rw [heval]
      change evalVAlgHom P hPj (φ j p) = 0
      rw [show (evalVAlgHom P hPj (φ j p) : Ω) = evalV P.left (dom j) (φ j p) from
        (evalV_eq_ev P.left (dom j) hPj (φ j p)).symm]
      exact (hI j).1 P hPj hPX (φ j p) hmem)
    (by
      intro y j hj hall
      have hkillJ : ∀ p ∈ J j, aeval (fun i => y i / y j) p = 0 := by
        intro p hp
        rw [← hS j] at hp
        refine Submodule.span_induction (p := fun q _ => aeval (fun i => y i / y j) q = 0)
          (fun q hq => hall q hq) (by simp)
          (fun a b _ _ ha hb => by simp [ha, hb])
          (fun c a _ ha => by simp [smul_eq_mul, ha]) hp
      obtain ⟨l, hl⟩ := factor_surjection (φ j) (aeval (fun i => y i / y j)) (hsurj j)
        (fun p hp => hkillJ p (by change φ j p ∈ I j; rw [hp]; exact (I j).zero_mem))
      have hlI : ∀ s ∈ I j, l s = 0 := by
        intro s hs
        obtain ⟨p, rfl⟩ := hsurj j s
        rw [hl p]
        exact hkillJ p hs
      obtain ⟨P, hPj, hPX, hPl⟩ := (hI j).2 l hlI
      refine ⟨P, ⟨j, hPj, hj.isUnit, fun i => ?_⟩, hPX⟩
      rw [hPl (rat j i), show l (rat j i) = l (φ j (MvPolynomial.X i)) by simp [φ],
        hl (MvPolynomial.X i), aeval_X]
      field_simp [hj])

theorem build_laws
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (A : CategoryTheory.Grp (Over (Spec (CommRingCat.of F))))
    {r : ℕ} (dom : Fin (r + 1) → A.X.left.Opens)
    (rat : ∀ j, Fin (r + 1) → Sec (dom j))
    (haff : ∀ j, IsAffineOpen (dom j)) (hcov : ⨆ j, dom j = ⊤) (hrat1 : ∀ j, rat j j = 1)
    (hsurj : ∀ j, Function.Surjective (MvPolynomial.aeval (rat j) :
      MvPolynomial (Fin (r + 1)) F →ₐ[F] ChartRing A (dom j)))
    (hpivot : ∀ (P : source F Ω ⟶ A.X) (y : Fin (r + 1) → Ω),
      (∃ j, ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) ∧
        IsUnit (y j) ∧ ∀ i, y i = y j * evalV P.left _ (rat j i)) →
      ∀ j, (y j ≠ 0 ↔ ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j)) ∧
        (y j ≠ 0 → ∀ i, y i = y j * evalV P.left (dom j) (rat j i))) :
    letI : Group (source F Ω ⟶ A.X) := CategoryTheory.Hom.group
    ∃ (n : ℕ) (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F),
      ∀ (P Q : source F Ω ⟶ A.X) (x y : Fin (r + 1) → Ω),
        (∃ j, ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) ∧
          IsUnit (x j) ∧ ∀ i, x i = x j * evalV P.left _ (rat j i)) →
        (∃ j, ⊤ ≤ (TopologicalSpace.Opens.map Q.left.base).obj (dom j) ∧
          IsUnit (y j) ∧ ∀ i, y i = y j * evalV Q.left _ (rat j i)) →
        (∃ j l, MvPolynomial.aeval (Sum.elim x y) (law j l) ≠ 0) ∧
        ∀ j l, MvPolynomial.aeval (Sum.elim x y) (law j l) ≠ 0 →
          ∃ t0, ⊤ ≤ (TopologicalSpace.Opens.map (P * Q⁻¹).left.base).obj (dom t0) ∧
            IsUnit (MvPolynomial.aeval (Sum.elim x y) (law j t0)) ∧
            ∀ l', MvPolynomial.aeval (Sum.elim x y) (law j l') =
              MvPolynomial.aeval (Sum.elim x y) (law j t0) *
                evalV (P * Q⁻¹).left _ (rat t0 l') := by
  classical
  letI : Group (source F Ω ⟶ A.X) := CategoryTheory.Hom.group
  let φ (j : Fin (r + 1)) : MvPolynomial (Fin (r + 1)) F →ₐ[F] ChartRing A (dom j) :=
    MvPolynomial.aeval (rat j)
  choose κ f t a d had hf_cov hcover using fun j k =>
    exists_finite_cover_on_product (Ω := Ω) A dom haff hcov rat hrat1 j k
  let ψ (j k : Fin (r + 1)) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F →ₐ[F]
      TensorProduct F (ChartRing A (dom j)) (ChartRing A (dom k)) :=
    MvPolynomial.aeval (Sum.elim (fun i => rat j i ⊗ₜ[F] (1 : ChartRing A (dom k)))
      (fun i => (1 : ChartRing A (dom j)) ⊗ₜ[F] rat k i))
  have htensor_surj (j k : Fin (r + 1)) : Function.Surjective (ψ j k) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero (ψ j k)⟩
    | tmul x y =>
      obtain ⟨px, rfl⟩ := hsurj j x
      obtain ⟨py, rfl⟩ := hsurj k y
      refine ⟨MvPolynomial.rename Sum.inl px * MvPolynomial.rename Sum.inr py, ?_⟩
      rw [map_mul]
      have hL : ψ j k (MvPolynomial.rename Sum.inl px) = (φ j px) ⊗ₜ[F] 1 := by
        have hcomp : (ψ j k).comp (MvPolynomial.rename Sum.inl) =
            Algebra.TensorProduct.includeLeft.comp (φ j) := by
          apply MvPolynomial.algHom_ext; intro i; simp [ψ, φ]
        exact AlgHom.congr_fun hcomp px
      have hR : ψ j k (MvPolynomial.rename Sum.inr py) = 1 ⊗ₜ[F] (φ k py) := by
        have hcomp : (ψ j k).comp (MvPolynomial.rename Sum.inr) =
            Algebra.TensorProduct.includeRight.comp (φ k) := by
          apply MvPolynomial.algHom_ext; intro i; simp [ψ, φ]
        exact AlgHom.congr_fun hcomp py
      rw [hL, hR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y ihx ihy =>
      obtain ⟨px, rfl⟩ := ihx
      obtain ⟨py, rfl⟩ := ihy
      exact ⟨px + py, map_add (ψ j k) px py⟩
  choose N b hb_spec using fun j k α =>
    exists_common_numerators (K := Ω) (f j k α) (a j k α) (d j k α) (t j k α)
      (had j k α).1 (had j k α).2
  choose p hp using fun j k α l => htensor_surj j k (b j k α l)
  choose D E q hq using fun j k α => exists_bihomog_family (K := Ω) j k (p j k α)
  let Idx := Σ j : Fin (r + 1), Σ k : Fin (r + 1), Fin (κ j k)
  let eqv := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx,
    fun idx l => q (eqv.symm idx).1 (eqv.symm idx).2.1 (eqv.symm idx).2.2 l, ?_⟩
  intro P Q x y hPx hQy
  have hcomp_eval (j k : Fin (r + 1)) (hxj : x j ≠ 0) (hyk : y k ≠ 0) :
      let hPj := (hpivot P x hPx j).1.mp hxj
      let hQk := (hpivot Q y hQy k).1.mp hyk
      let u := Algebra.TensorProduct.lift (evalVAlgHom P hPj) (evalVAlgHom Q hQk)
        (fun _ _ => Commute.all _ _)
      u.comp (ψ j k) = evXY (fun i => x i / x j) (fun i => y i / y k) := by
    intro hPj hQk u
    apply MvPolynomial.algHom_ext
    rintro (i | i)
    · simp only [AlgHom.comp_apply, ψ, evXY, aeval_X, Sum.elim_inl, u,
        Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rw [show (evalVAlgHom P hPj (rat j i) : Ω) = evalV P.left (dom j) (rat j i) from
        (evalV_eq_ev P.left (dom j) hPj (rat j i)).symm]
      rw [(hpivot P x hPx j).2 hxj i, mul_div_cancel_left₀ _ hxj]
    · simp only [AlgHom.comp_apply, ψ, evXY, aeval_X, Sum.elim_inr, u,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rw [show (evalVAlgHom Q hQk (rat k i) : Ω) = evalV Q.left (dom k) (rat k i) from
        (evalV_eq_ev Q.left (dom k) hQk (rat k i)).symm]
      rw [(hpivot Q y hQy k).2 hyk i, mul_div_cancel_left₀ _ hyk]
  constructor
  · have ⟨j, _, hxj, _⟩ := hPx
    have ⟨k, _, hyk, _⟩ := hQy
    have hPj := (hpivot P x hPx j).1.mp hxj.ne_zero
    have hQk := (hpivot Q y hQy k).1.mp hyk.ne_zero
    let u := Algebra.TensorProduct.lift (evalVAlgHom P hPj) (evalVAlgHom Q hQk)
      (fun _ _ => Commute.all _ _)
    obtain ⟨α, hα⟩ := hf_cov j k u
    refine ⟨eqv ⟨j, k, α⟩, t j k α, ?_⟩
    dsimp only
    rw [eqv.symm_apply_apply]
    change evXY x y (q j k α (t j k α)) ≠ 0
    rw [(hq j k α (t j k α) x y).2 hxj.ne_zero hyk.ne_zero]
    rw [← AlgHom.congr_fun (hcomp_eval j k hxj.ne_zero hyk.ne_zero) (p j k α (t j k α)),
      AlgHom.comp_apply, hp j k α (t j k α), (hb_spec j k α).1, map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hxj.ne_zero) (pow_ne_zero _ hyk.ne_zero))
      (pow_ne_zero _ hα)
  · intro idx l hne
    let j := (eqv.symm idx).1
    let k := (eqv.symm idx).2.1
    let α := (eqv.symm idx).2.2
    change evXY x y (q j k α l) ≠ 0 at hne
    have hxj : x j ≠ 0 := fun h0 => hne ((hq j k α l x y).1 (Or.inl h0))
    have hyk : y k ≠ 0 := fun h0 => hne ((hq j k α l x y).1 (Or.inr h0))
    have hPj := (hpivot P x hPx j).1.mp hxj
    have hQk := (hpivot Q y hQy k).1.mp hyk
    let u := Algebra.TensorProduct.lift (evalVAlgHom P hPj) (evalVAlgHom Q hQk)
      (fun _ _ => Commute.all _ _)
    have heval_l (m_ : Fin (r + 1)) :
        evXY x y (q j k α m_) = x j ^ (D j k α + 1) * y k ^ (E j k α + 1) * u (b j k α m_) := by
      rw [(hq j k α m_ x y).2 hxj hyk,
        ← AlgHom.congr_fun (hcomp_eval j k hxj hyk) (p j k α m_),
        AlgHom.comp_apply, hp j k α m_]
    have huf : u (f j k α) ≠ 0 := by
      intro h0
      rw [heval_l l] at hne
      have hb0 : u (b j k α l) = 0 := (hb_spec j k α).2.1 u.toRingHom h0 l
      exact hne (by rw [hb0, mul_zero])
    obtain ⟨hPQ, hfrac⟩ := hcover j k P Q hPj hQk α huf
    refine ⟨t j k α, hPQ, ?_, ?_⟩
    · change IsUnit (evXY x y (q j k α (t j k α)))
      rw [heval_l (t j k α), (hb_spec j k α).1, map_pow]
      exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hxj) (pow_ne_zero _ hyk))
        (pow_ne_zero _ huf)).isUnit
    · intro l'
      change evXY x y (q j k α l') =
        evXY x y (q j k α (t j k α)) * evalV (P * Q⁻¹).left (dom (t j k α)) (rat (t j k α) l')
      rw [heval_l l', heval_l (t j k α), (hb_spec j k α).1, map_pow]
      have hbl' : u (b j k α l') =
          u (f j k α) ^ N j k α * evalV (P * Q⁻¹).left (dom (t j k α)) (rat (t j k α) l') :=
        (hb_spec j k α).2.2 u.toRingHom
          (fun i => evalV (P * Q⁻¹).left (dom (t j k α)) (rat (t j k α) i)) hfrac l'
      rw [hbl']
      ring

end ProductBridge

end

end FaltingsAddLawsProof

open CategoryTheory AlgebraicGeometry MvPolynomial FaltingsAddLawsProof
open scoped BigOperators TensorProduct

theorem Conjectures.JoshiAbc.AlpogeEffectiveFaltingsAdditionLaws : (let V := (fun {R : Type} [CommRing R] {Y : AlgebraicGeometry.Scheme} (P : AlgebraicGeometry.Spec (CommRingCat.of R) ⟶ Y) (U : Y.Opens) (s : Y.presheaf.obj (Opposite.op U)) => @dite R (⊤ ≤ (TopologicalSpace.Opens.map P.base).obj U) (Classical.propDecidable _) (fun h => (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of R)).hom (P.appLE U ⊤ h s)) (fun _ => 0));
∀ (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField F] (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of F)))) (_ : AlgebraicGeometry.IsProper A.X.hom) (_ : AlgebraicGeometry.GeometricallyIntegral A.X.hom) (r : ℕ)
  (dom : Fin (r + 1) → A.X.left.Opens) (rat : ∀ j, Fin (r + 1) → A.X.left.presheaf.obj (Opposite.op (dom j)))
  (_ : ∀ j, AlgebraicGeometry.IsAffineOpen (dom j)) (_ : ⨆ j, dom j = ⊤) (_ : ∀ j, rat j j = 1)
  (_ : ∀ i j, dom j ⊓ dom i = A.X.left.basicOpen (rat j i))
  (_ : ∀ (R : Type) [CommRing R] (P : AlgebraicGeometry.Spec (CommRingCat.of R) ⟶ A.X.left) i j k, ⊤ ≤ (TopologicalSpace.Opens.map P.base).obj (dom i) → ⊤ ≤ (TopologicalSpace.Opens.map P.base).obj (dom j) → V P _ (rat j k) = V P _ (rat j i) * V P _ (rat i k))
  (_ : ∀ j s, ∃ p : MvPolynomial (Fin (r + 1)) F, ∀ (R : Type) [CommRing R] (e : F →+* R) (P : CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map (CommRingCat.ofHom e)) ⟶ A.X), ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) → V P.left (dom j) s = MvPolynomial.eval₂ e (fun i => V P.left _ (rat j i)) p)
  (X : Set A.X.left), IsClosed X →
  ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F),
  let Pt := (CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure ℚ)))) ⟶ A.X);
  letI _ : Group Pt := CategoryTheory.Hom.group;
  let Co := (fun (P : Pt) (y : Fin (r + 1) → AlgebraicClosure ℚ) => ∃ j, ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) ∧ IsUnit (y j) ∧ ∀ i, y i = y j * V P.left _ (rat j i));
(∀ i, ∃ e, (σ i).IsHomogeneous e) ∧
  (∀ y : Fin (r + 1) → AlgebraicClosure ℚ, y ≠ 0 → ((∀ i, MvPolynomial.aeval y (σ i) = 0) ↔ ∃ P, Co P y ∧ Set.range P.left ⊆ X)) ∧
  (∀ (P Q : Pt) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → Co P x → Co Q y → (∃ j l, MvPolynomial.aeval (Sum.elim x y) (law j l) ≠ 0) ∧ ∀ j l, MvPolynomial.aeval (Sum.elim x y) (law j l) ≠ 0 → Co (P * Q⁻¹) (fun l => MvPolynomial.aeval (Sum.elim x y) (law j l)))) := by
  classical
  dsimp only
  intro F _ A _ _ r dom rat haff hcov hrat1 hbasic hcoc hgen X hX
  let Ω := AlgebraicClosure ℚ
  have hsurj (j : Fin (r + 1)) :
      Function.Surjective (MvPolynomial.aeval (rat j) :
        MvPolynomial (Fin (r + 1)) F →ₐ[F] ChartRing A (dom j)) := by
    intro s
    obtain ⟨p, hp⟩ := hgen j s
    let Pj : Over.mk (Spec.map (CommRingCat.ofHom (scalars A.X.hom (dom j)).hom)) ⟶ A.X :=
      Over.homMk (haff j).fromSpec (fromSpec_comp_base A.X.hom (haff j))
    have hlands := lands_fromSpec (haff j)
    have hspec := hp (ChartRing A (dom j)) (scalars A.X.hom (dom j)).hom Pj hlands
    have hid (t : ChartRing A (dom j)) : evalV Pj.left (dom j) t = t := by
      change evalV (haff j).fromSpec (dom j) t = t
      rw [evalV_eq_ev (haff j).fromSpec (dom j) hlands t, ev_fromSpec]
      rfl
    refine ⟨p, ?_⟩
    change eval₂ (scalars A.X.hom (dom j)).hom (rat j) p = s
    have hspec' : evalV Pj.left (dom j) s =
        eval₂ (scalars A.X.hom (dom j)).hom (fun i => evalV Pj.left (dom j) (rat j i)) p := hspec
    simpa only [hid] using hspec'.symm
  have hpivot (P : source F Ω ⟶ A.X) (y : Fin (r + 1) → Ω)
      (hCo : ∃ j, ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) ∧
        IsUnit (y j) ∧ ∀ i, y i = y j * evalV P.left _ (rat j i)) (j : Fin (r + 1)) :
      (y j ≠ 0 ↔ ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j)) ∧
      (y j ≠ 0 → ∀ i, y i = y j * evalV P.left (dom j) (rat j i)) := by
    obtain ⟨b, hb, hyb, hy⟩ := hCo
    have htest : y j ≠ 0 ↔ ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) := by
      calc
        y j ≠ 0 ↔ y b * evalV P.left (dom b) (rat b j) ≠ 0 := by rw [← hy j]
        _ ↔ evalV P.left (dom b) (rat b j) ≠ 0 := by simp [hyb.ne_zero]
        _ ↔ ⊤ ≤ (TopologicalSpace.Opens.map P.left.base).obj (dom j) :=
          evalV_ne_zero_iff_mem_basicOpen (haff b) P.left hb (rat b j) (dom j) (hbasic j b)
    refine ⟨htest, fun hj i => ?_⟩
    calc
      y i = y b * evalV P.left (dom b) (rat b i) := hy i
      _ = y b * (evalV P.left (dom b) (rat b j) * evalV P.left (dom j) (rat j i)) :=
        congrArg (y b * ·) (hcoc Ω P.left j b i (htest.mp hj) hb)
      _ = y j * evalV P.left (dom j) (rat j i) := by rw [← mul_assoc, ← hy j]
  obtain ⟨m, σ, hσ_hom, hσ_iff⟩ := build_sigma (Ω := Ω) A dom rat haff hsurj hpivot X hX
  obtain ⟨n, law, hlaw⟩ := build_laws (Ω := Ω) A dom rat haff hcov hrat1 hsurj hpivot
  exact ⟨m, n, σ, law, hσ_hom, hσ_iff, fun P Q x y _ _ hPx hQy => hlaw P Q x y hPx hQy⟩
