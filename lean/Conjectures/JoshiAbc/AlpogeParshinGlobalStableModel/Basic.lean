import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGlobalStableModel.Quad

namespace GS

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial NumberField

/-! ## 冻结题面里的谓词（逐字照抄，组装时 `exact` 直接对上） -/

def jac {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) : MvPolynomial (Fin (n + 1)) A :=
  (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def IsChart {X T : Scheme.{0}} (f : X ⟶ T) (U : X.Opens) (δ : Γ(X, U) → Γ(X, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧
    letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(X, U) Γ(X, U), (∀ a, d a = δ a) ∧
      (∃ (n : ℕ) (P : Algebra.Presentation Γ(T, V) Γ(X, U) (Fin (n + 1)) (Fin n)),
        ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧
      Algebra.FormallyUnramified Γ(T, V) (Γ(X, U) ⧸ Ideal.span (Set.range d))

/-! ## 多项式 -/

/-- 权重 (1,3,1)。 -/
def wt : Fin 3 → ℕ := ![1, 3, 1]

/-- 齐次方程 Y² + (X³+Z³)Y − X²Z⁴ − XZ⁵（加权次数 6）。 -/
def Fh : MvPolynomial (Fin 3) ℤ :=
  X 1 ^ 2 + (X 0 ^ 3 + X 2 ^ 3) * X 1 - X 0 ^ 2 * X 2 ^ 4 - X 0 * X 2 ^ 5

/-- x 卡方程 F = y² + (x³+1)y − x² − x。 -/
def F : MvPolynomial (Fin 2) ℤ := X 1 ^ 2 + (X 0 ^ 3 + 1) * X 1 - X 0 ^ 2 - X 0

/-- ∞ 卡方程 G = v² + (1+u³)v − u⁴ − u⁵。 -/
def G : MvPolynomial (Fin 2) ℤ := X 1 ^ 2 + (1 + X 0 ^ 3) * X 1 - X 0 ^ 4 - X 0 ^ 5

/-- x 卡坐标环 ℤ[x,y]/(F)。 -/
abbrev BZ : Type := MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {F}
/-- ∞ 卡坐标环 ℤ[u,v]/(G)。 -/
abbrev BX : Type := MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {G}

def xZ : BZ := Ideal.Quotient.mk _ (X 0)
def yZ : BZ := Ideal.Quotient.mk _ (X 1)
def uX : BX := Ideal.Quotient.mk _ (X 0)
def vX : BX := Ideal.Quotient.mk _ (X 1)

/-! ## B3（GS2）：纯代数部分 -/

section B3Alg

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

/-! ### 雅可比导子下降（照搬已核验的 SmoothChart.lean 的论证） -/

def cofactor (r : Fin n → MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :=
  (-1 : MvPolynomial (Fin (n + 1)) A) ^ (j : ℕ) *
    (Matrix.of fun (i k : Fin n) => pderiv (j.succAbove k) (r i)).det

def polyDeriv (r : Fin n → MvPolynomial (Fin (n + 1)) A) :
    Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A) :=
  ∑ j, cofactor r j • pderiv j

theorem polyDeriv_apply (r : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) : polyDeriv r p = jac r p := by
  rw [jac, Matrix.det_succ_row_zero]
  simp [polyDeriv, cofactor, smul_eq_mul, mul_right_comm,
    Matrix.submatrix, Matrix.of_apply]

theorem polyDeriv_rel (r : Fin n → MvPolynomial (Fin (n + 1)) A)
    (i : Fin n) : polyDeriv r (r i) = 0 := by
  rw [polyDeriv_apply]
  apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
  ext; simp

theorem descends (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) :
    ∃ d : Derivation A B B, ∀ p, d (aeval P.val p) = aeval P.val (jac P.relation p) := by
  let e : MvPolynomial (Fin (n + 1)) A →ₐ[A] B := aeval P.val
  let D := polyDeriv P.relation
  have hκ : ∀ x, e x = 0 → e (D x) = 0 := by
    intro x hx
    have hm : x ∈ Ideal.span (Set.range P.relation) := by
      rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
      exact hx
    suffices e x = 0 ∧ e (D x) = 0 from this.2
    refine Submodule.span_induction (p := fun y _ => e y = 0 ∧ e (D y) = 0) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨i, rfl⟩
      exact ⟨P.aeval_val_relation i, by simp [D, polyDeriv_rel]⟩
    · simp
    · rintro u v _ _ ⟨hu, hud⟩ ⟨hv, hvd⟩
      simp [map_add, hu, hud, hv, hvd]
    · rintro u v _ ⟨hv, hvd⟩
      simp [smul_eq_mul, Derivation.leibniz, hv, hvd]
  have he : Function.Surjective e := fun b => ⟨P.σ b, P.aeval_val_σ b⟩
  exact ⟨Derivation.liftOfSurjective he hκ, fun p =>
    (Derivation.liftOfSurjective_apply he hκ p).trans (congrArg e (polyDeriv_apply P.relation p))⟩

/-! ### 底环 ≅ ℤ 时的展示 -/

theorem ringHom_ext_of_bij (hA : Function.Bijective (Int.castRingHom A)) {S : Type*} [Ring S]
    (φ ψ : A →+* S) : φ = ψ := by
  ext a
  obtain ⟨m, rfl⟩ := hA.2 a
  simp

theorem jac_X0 (r : Fin 1 → MvPolynomial (Fin 2) A) : jac r (X 0) = pderiv 1 (r 0) := by
  simp [jac, Matrix.det_fin_two, pderiv_X]

theorem jac_X1 (r : Fin 1 → MvPolynomial (Fin 2) A) : jac r (X 1) = -pderiv 0 (r 0) := by
  simp [jac, Matrix.det_fin_two, pderiv_X]

/-- 主力代数定理：若 ℤ → A 双射，B ≃ ℤ[x,y]/(Fz)，且 (Fz, ∂₀Fz, ∂₁Fz) 在任意交换环中把
坐标钉成整数 (a, b)，则 B 上有 chart 数据（展示、雅可比导子、雅可比商形式非分歧）。 -/
theorem chart_alg (hA : Function.Bijective (Int.castRingHom A))
    (Fz : MvPolynomial (Fin 2) ℤ) (e : B ≃+* MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {Fz})
    (a b : ℤ)
    (hcert : ∀ (R : Type) [CommRing R] (v : Fin 2 → R), aeval v Fz = 0 →
      aeval v (pderiv 0 Fz) = 0 → aeval v (pderiv 1 Fz) = 0 → v 0 = a ∧ v 1 = b) :
    ∃ d : Derivation A B B,
      (∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
        ∀ p, d (aeval P.val p) = aeval P.val (jac P.relation p)) ∧
      Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range d)) ∧
      d (e.symm (Ideal.Quotient.mk _ (X 0))) = e.symm (Ideal.Quotient.mk _ (pderiv 1 Fz)) ∧
      d (e.symm (Ideal.Quotient.mk _ (X 1))) = -e.symm (Ideal.Quotient.mk _ (pderiv 0 Fz)) := by
  let eA : ℤ ≃+* A := RingEquiv.ofBijective (Int.castRingHom A) hA
  let FA : MvPolynomial (Fin 2) A := map (Int.castRingHom A) Fz
  let v : Fin 1 → MvPolynomial (Fin 2) A := ![FA]
  have hspan : Ideal.span (Set.range v) =
      (Ideal.span {Fz}).map ((MvPolynomial.mapEquiv (Fin 2) eA : _ ≃+* _) :
        MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) A) := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 1
    simp [v, FA, eA]
    rfl
  let e1 := Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin 2) eA) hspan
  let eAB : (MvPolynomial (Fin 2) A ⧸ Ideal.span (Set.range v)) ≃+* B := e1.symm.trans e.symm
  let E : (MvPolynomial (Fin 2) A ⧸ Ideal.span (Set.range v)) ≃ₐ[A] B :=
    AlgEquiv.ofRingEquiv (f := eAB) (fun x => by
      have := ringHom_ext_of_bij hA (eAB.toRingHom.comp
        (algebraMap A (MvPolynomial (Fin 2) A ⧸ Ideal.span (Set.range v)))) (algebraMap A B)
      exact congrArg (fun φ : A →+* B => φ x) this)
  let P : Algebra.Presentation A B (Fin 2) (Fin 1) :=
    (Algebra.Presentation.naive (v := v)).ofAlgEquiv E
  obtain ⟨d, hd⟩ := descends P
  have hmap0 : ∀ q : MvPolynomial (Fin 2) ℤ,
      aeval P.val (map (Int.castRingHom A) q) = aeval P.val q := by
    intro q
    have : Int.castRingHom A = algebraMap ℤ A := rfl
    rw [this, aeval_map_algebraMap]
  have hPv : ∀ i, P.val i = e.symm (Ideal.Quotient.mk _ (X i)) := by
    intro i
    show e.symm (e1.symm (Ideal.Quotient.mk _ (X i))) = _
    simp [e1]
  have hev : ∀ q : MvPolynomial (Fin 2) ℤ, aeval P.val q = e.symm (Ideal.Quotient.mk _ q) := by
    intro q
    have hf : P.val = fun i => ((e.symm.toRingHom.comp (Ideal.Quotient.mk _)).toIntAlgHom) (X i) := by
      funext i; rw [hPv]; rfl
    rw [hf]
    exact (congrArg (fun ψ => ψ q) (MvPolynomial.aeval_unique
      ((e.symm.toRingHom.comp (Ideal.Quotient.mk _)).toIntAlgHom))).symm
  have hd0 : d (e.symm (Ideal.Quotient.mk _ (X 0))) = e.symm (Ideal.Quotient.mk _ (pderiv 1 Fz)) := by
    rw [← hPv, ← aeval_X (R := A) P.val 0, hd, jac_X0, ← hev]
    change aeval P.val (pderiv 1 (map (Int.castRingHom A) Fz)) = _
    rw [pderiv_map, hmap0]
  have hd1 : d (e.symm (Ideal.Quotient.mk _ (X 1))) = -e.symm (Ideal.Quotient.mk _ (pderiv 0 Fz)) := by
    rw [← hPv, ← aeval_X (R := A) P.val 1, hd, jac_X1, map_neg, ← hev]
    change -aeval P.val (pderiv 0 (map (Int.castRingHom A) Fz)) = _
    rw [pderiv_map, hmap0]
  refine ⟨d, ⟨1, P, hd⟩, ?_, hd0, hd1⟩
  set J := Ideal.span (Set.range d)
  let π : B →ₐ[A] B ⧸ J := Ideal.Quotient.mkₐ A J
  have hrel : P.relation 0 = FA := rfl
  -- 在 B 上，aeval_A P.val (map Fz') = aeval_ℤ P.val Fz'
  have hmap : ∀ q : MvPolynomial (Fin 2) ℤ,
      aeval P.val (map (Int.castRingHom A) q) = aeval P.val q := by
    intro q
    have : Int.castRingHom A = algebraMap ℤ A := rfl
    rw [this, aeval_map_algebraMap]
  have hπ : ∀ q : MvPolynomial (Fin 2) ℤ, aeval (fun i => π (P.val i)) q = π (aeval P.val q) := by
    intro q
    exact (MvPolynomial.comp_aeval_apply (f := P.val) (π.toRingHom.toIntAlgHom) q).symm
  have h0 : aeval (fun i => π (P.val i)) Fz = 0 := by
    rw [hπ, ← hmap]
    change π (aeval P.val (P.relation 0)) = 0
    rw [P.aeval_val_relation, map_zero]
  have h1 : aeval (fun i => π (P.val i)) (pderiv 1 Fz) = 0 := by
    rw [hπ, ← hmap, ← pderiv_map]
    change π (aeval P.val (pderiv 1 (P.relation 0))) = 0
    rw [← jac_X0]
    have : aeval P.val (jac P.relation (X 0)) ∈ J := by
      rw [← hd]; exact Ideal.subset_span ⟨_, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr this
  have h2 : aeval (fun i => π (P.val i)) (pderiv 0 Fz) = 0 := by
    rw [hπ, ← hmap, ← pderiv_map]
    change π (aeval P.val (pderiv 0 (P.relation 0))) = 0
    have : aeval P.val (jac P.relation (X 1)) ∈ J := by
      rw [← hd]; exact Ideal.subset_span ⟨_, rfl⟩
    rw [jac_X1, map_neg, neg_mem_iff] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mpr this
  obtain ⟨ha, hb⟩ := hcert (B ⧸ J) _ h0 h2 h1
  have hval : (fun i => π (P.val i)) = algebraMap A (B ⧸ J) ∘ ![(a : A), (b : A)] := by
    funext i
    fin_cases i
    · simp [ha]
    · simp [hb]
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId A _) fun r => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨aeval ![(a : A), (b : A)] (P.σ y), ?_⟩
  rw [Algebra.ofId_apply, ← MvPolynomial.aeval_algebraMap_apply, ← hval]
  rw [← MvPolynomial.comp_aeval_apply (f := P.val) π (P.σ y), P.aeval_val_σ]
  rfl

/-- x 卡的雅可比商证书：F = F_x = F_y = 0 推出 249 = 0，x = 142，y = 230。 -/
theorem certZ {R : Type*} [CommRing R] (X Y : R)
    (hF : Y^2 + (X^3 + 1)*Y - X^2 - X = 0) (hFx : 3*X^2*Y - 2*X - 1 = 0)
    (hFy : 2*Y + X^3 + 1 = 0) : (249 : R) = 0 ∧ X = 142 ∧ Y = 230 := by
  have hP : 1 + 4*X + 4*X^2 + 2*X^3 + X^6 = 0 := by
    linear_combination (2*Y + X^3 + 1) * hFy - 4 * hF
  have hP2 : 2 + 4*X + 3*X^2 + 3*X^5 = 0 := by
    linear_combination 3*X^2 * hFy - 2 * hFx
  have h996 : (996 : R) = 0 := by
    linear_combination (-2578 - 1860*X - 345*X^2 + 834*X^3 - 2172*X^4) * hP + (1787 + 2512*X + 1344*X^2 + 115*X^3 - 278*X^4 + 724*X^5) * hP2
  have h249 : (249 : R) = 0 := by
    linear_combination 249 * (-Y + 2*Y^2 - Y^3 + 2*Y^4 - X + 2*X*Y + X*Y^2 + X^2) * hF + 249 * (2 - Y + Y^2 - X + X*Y^2 - X*Y^4 - X^2 + 2*X^2*Y + X^2*Y^2 + X^3) * hFx + 249 * (-1 + Y - Y^3 + Y^4 + Y^5 - X) * hFy + (1 - Y^5 - Y^6 + X + X*Y^2 - X*Y^3 - X^2 - X^2*Y + 2*X^2*Y^2 - X^2*Y^3 + 2*X^3*Y + X^3*Y^2 - X^3*Y^3 + X^4 + X^4*Y - 2*X^4*Y^2 - X^4*Y^3 - X^5*Y) * h996
  have hx : X = 142 := by
    linear_combination (59 + 105*Y + 42*Y^2 - 81*Y^3 + 45*Y^4 + 100*X - 102*X*Y - 87*X*Y^2 + 108*X^2) * hF + (-108 + 52*Y + 109*Y^2 + 93*Y^3 + 109*X + 81*X*Y + 57*X*Y^2 - 45*X*Y^3 + 117*X*Y^4 + 121*X^2 + 117*X^2*Y - 54*X^2*Y^2 + 47*X^3) * hFx + (-1 - 5*Y - 45*Y^2 + 36*Y^3 - 33*Y^4 + 102*Y^5 - 47*X + 35*X*Y) * hFy + (-1 - Y^6 + X*Y + X*Y^2 + X*Y^3 + X*Y^4 + 2*X^2 + 2*X^2*Y - X^2*Y^2 - 2*X^2*Y^3 + 2*X^3 - X^3*Y - 2*X^3*Y^2 - X^3*Y^3 + X^3*Y^4 - 2*X^3*Y^5 + X^4 - 2*X^4*Y - X^4*Y^2 + X^4*Y^3 - X^5*Y) * h249
  have hy : Y = 230 := by
    linear_combination (87 - 72*Y - 90*Y^2 + 15*Y^3 - 69*Y^4 + 62*X - 84*X*Y - 99*X*Y^2 - 108*X^2) * hF + (12 + 59*Y + 41*Y^2 + 123*Y^3 + 102*X - 55*X*Y - 12*X*Y^2 + 54*X*Y^3 - 30*X*Y^4 - 104*X^2 - 55*X^2*Y + 33*X^2*Y^2 + 36*X^3) * hFx + (31 - 89*Y - 45*Y^2 - 123*Y^3 + 72*Y^4 - 90*Y^5 - 36*X + X*Y) * hFy + (-1 + Y^2 + 2*Y^3 + Y^4 + Y^6 + X + 2*X*Y^3 + X^2 - X^2*Y - X^2*Y^2 - 2*X^2*Y^4 - X^3 - 2*X^3*Y + X^3*Y^2 + X^3*Y^3 - X^3*Y^4 + X^3*Y^5 + X^4*Y + X^4*Y^2) * h249

  exact ⟨h249, hx, hy⟩

/-- ∞ 卡的雅可比商证书：G = G_u = G_v = 0 推出 249 = 0，u = 121，v = 161。 -/
theorem certX {R : Type*} [CommRing R] (U V : R)
    (hG : V^2 + (1 + U^3)*V - U^4 - U^5 = 0) (hGu : 3*U^2*V - 4*U^3 - 5*U^4 = 0)
    (hGv : 2*V + 1 + U^3 = 0) : (249 : R) = 0 ∧ U = 121 ∧ V = 161 := by
  have hP : (1 + 2*U^3 + 4*U^4 + 4*U^5 + U^6) = 0 := by
    linear_combination (2*V + 1 + U^3) * hGv - 4 * hG
  have hR : 3*U^2 + 8*U^3 + 10*U^4 + 3*U^5 = 0 := by
    linear_combination 3*U^2 * hGv - 2 * hGu
  have hP2 : 3 + 8*U + 10*U^2 + 3*U^3 = 0 := by
    linear_combination (2*U^2 + 4*U^3 + 4*U^4 + U^5)^2 * hR + (3 + 8*U + 10*U^2 + 3*U^3) * (2 - (1 + 2*U^3 + 4*U^4 + 4*U^5 + U^6)) * hP
  have h996 : (996 : R) = 0 := by
    linear_combination (666 - 679*U - 408*U^2) * hP + (110 - 67*U - 52*U^2 - 192*U^3 + 317*U^4 + 136*U^5) * hP2
  have h249 : (249 : R) = 0 := by
    linear_combination 249 * (1 + 2*U + U^2*V + U^3 + 2*U^3*V) * hG + 249 * (-1 - V + V^2 + U + U^2 + U^2*V - U^3 + U^3*V - U^4 + 2*U^4*V) * hGu + 249 * (1 + V + V^2 + 2*V^3 + 2*U*V + 2*U*V^2 - U^2*V - U^3) * hGv + (-V - V^2 - V^3 - V^4 - U*V - 2*U*V^2 - U*V^3 + U^2*V + U^2*V^2 - U^2*V^3 - U^3 - 2*U^3*V - U^3*V^3 - 3*U^4*V + 3*U^5 + 2*U^5*V - U^5*V^2 + U^6 + 3*U^6*V - 2*U^6*V^2 - 2*U^7 + 4*U^7*V - U^8 + 3*U^8*V) * h996
  have hx : U = 121 := by
    linear_combination (-119 + 105*V - 48*V^2 - 99*V^3 + 24*V^4 - 124*U + 9*U*V + 6*U^2 - 45*U^2*V - 78*U^2*V^2 + 93*U^2*V^3 + 48*U^3 - 48*U^3*V + 15*U^3*V^2) * hG + (26 - 97*V - 42*V^2 + 78*V^3 - 114*V^4 + 122*U - 21*U*V + 93*U*V^2 + 69*U*V^3 - 87*U*V^4 + 95*U^2 + 78*U^2*V - 60*U^2*V^2 + 117*U^2*V^3 - 33*U^3 - 9*U^3*V + 15*U^3*V^2 + 81*U^3*V^3 + 90*U^4 - 90*U^4*V - 3*U^4*V^2) * hGu + (-121 + 112*V + 39*V^2 + 114*V^3 - 81*V^4 - 12*V^5 + U + 122*U*V + 120*U*V^2 - 84*U^2*V - 24*U^3) * hGv + (V - V^2 - V^3 + V^5 - U*V^2 - U*V^3 + 2*U^2*V^2 + U^2*V^3 - U^2*V^4 + U^2*V^5 + U^3 - 3*U^3*V - U^3*V^2 - 2*U^3*V^4 + U^3*V^5 + 2*U^4 - 3*U^4*V - U^4*V^2 + 3*U^4*V^3 - 5*U^4*V^4 + 3*U^5 + 2*U^5*V + U^5*V^2 + 3*U^5*V^3 - 3*U^5*V^4 + U^6 + 4*U^6*V^3 + U^7 - 2*U^7*V + 2*U^7*V^3 + 2*U^8 - 2*U^8*V) * h249
  have hy : V = 161 := by
    linear_combination (11 - 115*V + 38*V^2 - 50*V^3 + 24*V^4 - 58*U - 116*U*V + 39*U^2 - 111*U^2*V + 60*U^2*V^2 + 93*U^2*V^3 - 21*U^3 - 90*U^3*V - 68*U^3*V^2) * hG + (-33 - 99*V + 100*V^2 + 115*V^3 - 114*V^4 - 86*U - 116*U*V + 70*U*V^2 - 36*U*V^3 - 87*U*V^4 + 57*U^2 + 43*U^2*V + 44*U^2*V^2 - 49*U^2*V^3 + 3*U^3 - 24*U^3*V - 79*U^3*V^2 + 81*U^3*V^3 + 54*U^4 + 18*U^4*V - 86*U^4*V^2) * hGu + (88 + 63*V - 22*V^2 + 121*V^3 + 19*V^4 - 12*V^5 + 58*U*V + 58*U*V^2 + 60*U^2*V + 29*U^3) * hGv + (-1 - V - V^4 + U^2*V^2 - U^2*V^3 - 2*U^2*V^4 + U^2*V^5 - U^3 - U^3*V + 4*U^3*V^2 + U^3*V^3 - U^3*V^4 + U^3*V^5 - 2*U^4 - 5*U^4*V + 3*U^4*V^2 + U^4*V^3 - 3*U^4*V^4 - U^5 - 3*U^5*V + 3*U^5*V^2 - U^5*V^3 - 3*U^5*V^4 + U^6 - U^6*V + 2*U^6*V^3 + U^7 - U^7*V - 3*U^7*V^2 + 2*U^7*V^3 + U^8 - 2*U^8*V^2) * h249
  exact ⟨h249, hx, hy⟩


theorem hcertZ : ∀ (R : Type) [CommRing R] (v : Fin 2 → R), aeval v F = 0 →
    aeval v (pderiv 0 F) = 0 → aeval v (pderiv 1 F) = 0 → v 0 = (142 : ℤ) ∧ v 1 = (230 : ℤ) := by
  intro R _ v h0 h1 h2
  simp [F, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X] at h0 h1 h2
  obtain ⟨-, hx, hy⟩ := certZ (v 0) (v 1) (by linear_combination h0) (by linear_combination h1)
    (by linear_combination h2)
  exact ⟨by rw [hx]; norm_num, by rw [hy]; norm_num⟩

theorem hcertX : ∀ (R : Type) [CommRing R] (v : Fin 2 → R), aeval v G = 0 →
    aeval v (pderiv 0 G) = 0 → aeval v (pderiv 1 G) = 0 → v 0 = (121 : ℤ) ∧ v 1 = (161 : ℤ) := by
  intro R _ v h0 h1 h2
  simp [G, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X] at h0 h1 h2
  obtain ⟨-, hx, hy⟩ := certX (v 0) (v 1) (by linear_combination h0) (by linear_combination h1)
    (by linear_combination h2)
  exact ⟨by rw [hx]; norm_num, by rw [hy]; norm_num⟩

theorem base_bij : Function.Bijective (Int.castRingHom Γ(Spec (.of (𝓞 ℚ)), ⊤)) := by
  let φ : Γ(Spec (.of (𝓞 ℚ)), ⊤) ≃+* ℤ :=
    (Scheme.ΓSpecIso (.of (𝓞 ℚ))).commRingCatIsoToRingEquiv.trans Rat.ringOfIntegersEquiv
  have : Int.castRingHom Γ(Spec (.of (𝓞 ℚ)), ⊤) = φ.symm.toRingHom := RingHom.ext_int _ _
  rw [this]
  exact φ.symm.bijective

/-- 一般的 chart 构造：任一 Spec 𝓞ℚ 上的概形，其仿射开集的截面环 ≃ ℤ[x,y]/(Fz) 并满足证书。 -/
theorem chart_of_alg {Y : Scheme.{0}} (g : Y ⟶ Spec (.of (𝓞 ℚ))) (U : Y.Opens)
    (hU : IsAffineOpen U) (Fz : MvPolynomial (Fin 2) ℤ)
    (e : Γ(Y, U) ≃+* MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {Fz}) (a b : ℤ)
    (hcert : ∀ (R : Type) [CommRing R] (v : Fin 2 → R), aeval v Fz = 0 →
      aeval v (pderiv 0 Fz) = 0 → aeval v (pderiv 1 Fz) = 0 → v 0 = a ∧ v 1 = b) :
    ∃ δ, IsChart g U δ := by
  let := (g.appLE ⊤ U le_top).hom.toAlgebra
  obtain ⟨d, hP, hU', -, -⟩ := chart_alg base_bij Fz e a b hcert
  exact ⟨d, ⊤, le_top, hU, isAffineOpen_top _, d, fun _ => rfl, hP, hU'⟩


/-- chart_of_alg 的加强版：同时给出导子的代数性质和在两个坐标上的值。 -/
theorem chart_of_alg' {Y : Scheme.{0}} (g : Y ⟶ Spec (.of (𝓞 ℚ))) (U : Y.Opens)
    (hU : IsAffineOpen U) (Fz : MvPolynomial (Fin 2) ℤ)
    (e : Γ(Y, U) ≃+* MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {Fz}) (a b : ℤ)
    (hcert : ∀ (R : Type) [CommRing R] (v : Fin 2 → R), aeval v Fz = 0 →
      aeval v (pderiv 0 Fz) = 0 → aeval v (pderiv 1 Fz) = 0 → v 0 = a ∧ v 1 = b) :
    ∃ δ, IsChart g U δ ∧ (∀ x y, δ (x + y) = δ x + δ y) ∧ (∀ x y, δ (x * y) = x * δ y + y * δ x) ∧
      (∀ m : ℤ, δ (m : Γ(Y, U)) = 0) ∧
      δ (e.symm (Ideal.Quotient.mk _ (X 0))) = e.symm (Ideal.Quotient.mk _ (pderiv 1 Fz)) ∧
      δ (e.symm (Ideal.Quotient.mk _ (X 1))) = -e.symm (Ideal.Quotient.mk _ (pderiv 0 Fz)) := by
  let := (g.appLE ⊤ U le_top).hom.toAlgebra
  obtain ⟨d, hP, hU', h0, h1⟩ := chart_alg base_bij Fz e a b hcert
  refine ⟨d, ⟨⊤, le_top, hU, isAffineOpen_top _, d, fun _ => rfl, hP, hU'⟩,
    fun x y => map_add d x y, fun x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul],
    fun m => ?_, h0, h1⟩
  rw [← map_intCast (algebraMap Γ(Spec (.of (𝓞 ℚ)), ⊤) Γ(Y, U)) m, Derivation.map_algebraMap]

/-- 环同态在 ℤ[x,y]/(Fz) 上由坐标的像决定。 -/
theorem hom_eval {S Γ' : Type} [CommRing S] [CommRing Γ'] (ρ : Γ' →+* S) (Fz : MvPolynomial (Fin 2) ℤ)
    (e : Γ' ≃+* MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {Fz}) (p : MvPolynomial (Fin 2) ℤ) :
    ρ (e.symm (Ideal.Quotient.mk _ p)) =
      aeval (fun i => ρ (e.symm (Ideal.Quotient.mk _ (X i)))) p :=
  congrArg (fun ψ => ψ p) (MvPolynomial.aeval_unique
    ((ρ.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk _))).toIntAlgHom))

/-- 链式法则。 -/
theorem deriv_aeval {K M : Type} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [Module ℚ M]
    (D : Derivation ℚ K M) (v : Fin 2 → K) (p : MvPolynomial (Fin 2) ℤ) :
    D (aeval v p) = aeval v (pderiv 0 p) • D (v 0) + aeval v (pderiv 1 p) • D (v 1) := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    have : (aeval v) (C n) = algebraMap ℚ K (n : ℚ) := by simp
    rw [this, D.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul]; abel
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    fin_cases i <;> simp [Derivation.leibniz, pderiv_X, add_smul, smul_add, mul_smul] <;> module

/-- 生成元判据：导子 δ 与雅可比导子一致，则 D(ρ a) = ρ(δ a) • ϑ 对所有 a 成立。 -/
theorem gen_generic {Γ' K M : Type} [CommRing Γ'] [Field K] [Algebra ℚ K] [AddCommGroup M]
    [Module K M] [Module ℚ M] (ρ : Γ' →+* K) (D : Derivation ℚ K M) (δ : Γ' → Γ')
    (Fz : MvPolynomial (Fin 2) ℤ) (e : Γ' ≃+* MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {Fz})
    (hadd : ∀ x y, δ (x + y) = δ x + δ y) (hmul : ∀ x y, δ (x * y) = x * δ y + y * δ x)
    (hint : ∀ m : ℤ, δ (m : Γ') = 0)
    (hδ0 : δ (e.symm (Ideal.Quotient.mk _ (X 0))) = e.symm (Ideal.Quotient.mk _ (pderiv 1 Fz)))
    (hδ1 : δ (e.symm (Ideal.Quotient.mk _ (X 1))) = -e.symm (Ideal.Quotient.mk _ (pderiv 0 Fz)))
    (ϑ : M)
    (hA1 : aeval (fun i => ρ (e.symm (Ideal.Quotient.mk _ (X i)))) (pderiv 1 Fz) ≠ 0)
    (h0 : D (ρ (e.symm (Ideal.Quotient.mk _ (X 0)))) =
      aeval (fun i => ρ (e.symm (Ideal.Quotient.mk _ (X i)))) (pderiv 1 Fz) • ϑ) :
    ∀ a, D (ρ a) = ρ (δ a) • ϑ := by
  set v : Fin 2 → K := fun i => ρ (e.symm (Ideal.Quotient.mk _ (X i))) with hv
  set A0 := aeval v (pderiv 0 Fz)
  set A1 := aeval v (pderiv 1 Fz)
  have hrel : A0 • D (v 0) + A1 • D (v 1) = 0 := by
    rw [← deriv_aeval, ← hom_eval]
    simp
  have h1 : D (v 1) = (-A0) • ϑ := by
    apply smul_right_injective M hA1
    simp only
    rw [h0] at hrel
    linear_combination (norm := module) hrel
  have hX : ∀ i, D (ρ (e.symm (Ideal.Quotient.mk _ (X i)))) =
      ρ (δ (e.symm (Ideal.Quotient.mk _ (X i)))) • ϑ := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hδ0, hom_eval ρ Fz e (pderiv 1 Fz)]
      exact h0
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hδ1, map_neg, hom_eval ρ Fz e (pderiv 0 Fz), neg_smul, ← neg_smul]
      exact h1
  have hδ0' : δ 0 = 0 := by simpa using hint 0
  suffices H : ∀ q, D (ρ (e.symm (Ideal.Quotient.mk _ q))) =
      ρ (δ (e.symm (Ideal.Quotient.mk _ q))) • ϑ by
    intro a
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (e a)
    have : a = e.symm (Ideal.Quotient.mk _ q) := by rw [hq]; simp
    rw [this]
    exact H q
  intro q
  induction q using MvPolynomial.induction_on with
  | C n =>
    have hc : e.symm (Ideal.Quotient.mk _ (C n)) = (n : Γ') := by
      rw [← map_intCast e.symm (n : ℤ),
        ← map_intCast (Ideal.Quotient.mk (Ideal.span {Fz})) (n : ℤ)]
      simp
    rw [hc, hint, map_zero, zero_smul, map_intCast]
    have : (n : K) = algebraMap ℚ K (n : ℚ) := by simp
    rw [this, D.map_algebraMap]
  | add p q hp hq =>
    simp only [map_add, hadd]
    rw [hp, hq, add_smul]
  | mul_X p i hp =>
    simp only [map_mul, hmul, Derivation.leibniz, map_add]
    rw [hX i, hp]
    simp only [add_smul, mul_smul]


theorem mk_ne_zero_of_eval (Fz p : MvPolynomial (Fin 2) ℤ) (c : Fin 2 → ℤ) (hF : eval c Fz = 0)
    (hp : eval c p ≠ 0) : (Ideal.Quotient.mk (Ideal.span {Fz}) p) ≠ 0 := by
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨r, rfl⟩ := h
  simp [hF] at hp

end B3Alg

section B2Alg
open MvPolynomial


open MvPolynomial

/-! ## 具体实例：F（x 卡）与 G（∞ 卡），与 Spec.lean 中定义逐字一致 -/


/-- 任意交换环 S 上的 F、G（系数映过去）。 -/
def hF (S : Type) [CommRing S] : Polynomial S := Polynomial.X ^ 3 + 1
def gF (S : Type) [CommRing S] : Polynomial S := Polynomial.X ^ 2 + Polynomial.X
def hG (S : Type) [CommRing S] : Polynomial S := 1 + Polynomial.X ^ 3
def gG (S : Type) [CommRing S] : Polynomial S := Polynomial.X ^ 4 + Polynomial.X ^ 5

theorem map_F (S : Type) [CommRing S] :
    MvPolynomial.map (Int.castRingHom S) F = Quad.Fp (hF S) (gF S) := by
  simp [F, Quad.Fp, hF, gF]; ring

theorem map_G (S : Type) [CommRing S] :
    MvPolynomial.map (Int.castRingHom S) G = Quad.Fp (hG S) (gG S) := by
  simp [G, Quad.Fp, hG, gG]; ring

theorem discF_ne (S : Type) [CommRing S] [Nontrivial S] : hF S ^ 2 + 4 * gF S ≠ 0 := by
  intro h0
  have := congrArg (Polynomial.eval 0) h0
  simp [hF, gF] at this

theorem discG_ne (S : Type) [CommRing S] [Nontrivial S] : hG S ^ 2 + 4 * gG S ≠ 0 := by
  intro h0
  have := congrArg (Polynomial.eval 0) h0
  simp [hG, gG] at this

theorem F_eq : F = Quad.Fp (hF ℤ) (gF ℤ) := by
  have := map_F ℤ
  rwa [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _, MvPolynomial.map_id] at this

theorem G_eq : G = Quad.Fp (hG ℤ) (gG ℤ) := by
  have := map_G ℤ
  rwa [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _, MvPolynomial.map_id] at this


theorem BZ_torsionFree : Module.IsTorsionFree ℤ BZ := by
  show Module.IsTorsionFree ℤ (MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {F})
  rw [F_eq]; exact Quad.isTorsionFree (discF_ne ℤ)

theorem BX_torsionFree : Module.IsTorsionFree ℤ BX := by
  show Module.IsTorsionFree ℤ (MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {G})
  rw [G_eq]; exact Quad.isTorsionFree (discG_ne ℤ)

theorem BZ_flat : Module.Flat ℤ BZ := by
  have := BZ_torsionFree; infer_instance

theorem BX_flat : Module.Flat ℤ BX := by
  have := BX_torsionFree; infer_instance

/-- 几何既约（代数层）：任意域 K 上 K[x,y]/(F̄) 既约。 -/
theorem reduced_F (K : Type) [Field K] :
    IsReduced (MvPolynomial (Fin 2) K ⧸ Ideal.span {MvPolynomial.map (Int.castRingHom K) F}) := by
  rw [map_F]; exact Quad.isReduced (discF_ne K)

theorem reduced_G (K : Type) [Field K] :
    IsReduced (MvPolynomial (Fin 2) K ⧸ Ideal.span {MvPolynomial.map (Int.castRingHom K) G}) := by
  rw [map_G]; exact Quad.isReduced (discG_ne K)

open TensorProduct in
/-- K ⊗[ℤ] ℤ[x,y]/(P) ≃ K[x,y]/(P̄)。 -/
def tensorQuotEquiv (K : Type) [CommRing K] (P : MvPolynomial (Fin 2) ℤ) :
    K ⊗[ℤ] (MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {P}) ≃+*
      MvPolynomial (Fin 2) K ⧸ Ideal.span {MvPolynomial.map (Int.castRingHom K) P} :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := ℤ) K (MvPolynomial (Fin 2) ℤ) K (Ideal.span {P})).toRingEquiv.trans
    (Ideal.quotientEquiv _ _ (MvPolynomial.algebraTensorAlgEquiv ℤ K).toRingEquiv (by
      rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
      congr 2
      simp [Algebra.TensorProduct.includeRight_apply, MvPolynomial.algebraTensorAlgEquiv_tmul]))

open TensorProduct in
theorem tensor_BZ_reduced (K : Type) [Field K] : IsReduced (K ⊗[ℤ] BZ) :=
  have := reduced_F K
  isReduced_of_injective (tensorQuotEquiv K F) (tensorQuotEquiv K F).injective

open TensorProduct in
theorem tensor_BX_reduced (K : Type) [Field K] : IsReduced (K ⊗[ℤ] BX) :=
  have := reduced_G K
  isReduced_of_injective (tensorQuotEquiv K G) (tensorQuotEquiv K G).injective

open TensorProduct

/-- 底环同构于 ℤ 时，B ⊗[A] K 的既约性可从 K ⊗[ℤ] T 得到。 -/
theorem reduced_tensor_of_int {A B K T : Type} [CommRing A] [CommRing B] [CommRing K] [CommRing T]
    [Algebra A B] [Algebra A K] (eA : A ≃+* ℤ) (eB : B ≃+* T) [IsReduced (K ⊗[ℤ] T)] :
    IsReduced (B ⊗[A] K) := by
  have huniq : ∀ {C : Type} [CommRing C] (φ ψ : A →+* C), φ = ψ := by
    intro C _ φ ψ
    have : φ.comp eA.symm.toRingHom = ψ.comp eA.symm.toRingHom := RingHom.ext_int _ _
    ext a
    have h := congrArg (fun χ : ℤ →+* C => χ (eA a)) this
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply] using h
  let fB : B →ₐ[A] K ⊗[ℤ] T :=
    { (Algebra.TensorProduct.includeRight (R := ℤ) (A := K) (B := T)).toRingHom.comp eB.toRingHom with
      commutes' := fun a => congrArg (fun χ : A →+* K ⊗[ℤ] T => χ a)
        (huniq (((Algebra.TensorProduct.includeRight (R := ℤ) (A := K) (B := T)).toRingHom.comp
          eB.toRingHom).comp (algebraMap A B)) (algebraMap A _)) }
  let fK : K →ₐ[A] K ⊗[ℤ] T := Algebra.TensorProduct.includeLeft
  let Φ := Algebra.TensorProduct.lift fB fK (fun _ _ => Commute.all _ _)
  let Ψ : K ⊗[ℤ] T →+ B ⊗[A] K :=
    TensorProduct.liftAddHom
      { toFun := fun k =>
          { toFun := fun t => eB.symm t ⊗ₜ[A] k
            map_zero' := by simp
            map_add' := fun _ _ => by simp [TensorProduct.add_tmul] }
        map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; simp [TensorProduct.tmul_add] }
      (fun r k t => by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zsmul, AddMonoidHom.smul_apply])
  have hΨΦ : ∀ x, Ψ (Φ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b k =>
      simp [Φ, Ψ, fB, fK, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact isReduced_of_injective Φ (Function.LeftInverse.injective hΨΦ)

open TensorProduct in
/-- 几何既约的代数核心：底环 A ≅ ℤ、Γ(UZ) ≅ BZ 时 Γ(UZ) ⊗[A] K 既约。 -/
theorem tensor_chartZ_reduced {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B]
    [Algebra A K] (eA : A ≃+* ℤ) (eB : B ≃+* BZ) : IsReduced (B ⊗[A] K) :=
  have := tensor_BZ_reduced K
  reduced_tensor_of_int eA eB

open TensorProduct in
theorem tensor_chartX_reduced {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B]
    [Algebra A K] (eA : A ≃+* ℤ) (eB : B ≃+* BX) : IsReduced (B ⊗[A] K) :=
  have := tensor_BX_reduced K
  reduced_tensor_of_int eA eB


end B2Alg

/-! ## B1（GS1）：加权分次环与 Proj（GS1 交付） -/

end

end GS
