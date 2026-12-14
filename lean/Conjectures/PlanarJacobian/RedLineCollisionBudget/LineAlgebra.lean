import Mathlib
import Conjectures.PlanarJacobian.LineBezout
import Conjectures.PlanarJacobian.RedLineCollisionBudget.AxisRigidity

noncomputable section

namespace Conjectures.PlanarJacobian.RedLineCollisionBudgetAux

open MvPolynomial

/-! ### 1. Composition, Jacobian Chain Rule, and Affine Domain Normalization -/

lemma bind₁_comp {k : Type*} [CommRing k] (F G : Fin 2 → A k) (P : A k) :
    bind₁ F (bind₁ G P) = bind₁ (fun i => bind₁ F (G i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma pderiv_bind₁ {k : Type*} [CommRing k] (j : Fin 2) (F : Fin 2 → A k) (P : A k) :
    pderiv j (bind₁ F P) =
      bind₁ F (pderiv 0 P) * pderiv j (F 0) + bind₁ F (pderiv 1 P) * pderiv j (F 1) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, bind₁_X_right, pderiv_mul, hp, pderiv_X]
    fin_cases i <;> simp <;> ring

lemma J_bind₁ {k : Type*} [CommRing k] (F : Fin 2 → A k) (P Q : A k) :
    J (bind₁ F P) (bind₁ F Q) = bind₁ F (J P Q) * J (F 0) (F 1) := by
  unfold J
  rw [pderiv_bind₁ 0 F P, pderiv_bind₁ 1 F P, pderiv_bind₁ 0 F Q, pderiv_bind₁ 1 F Q]
  simp only [map_sub, map_mul]
  ring

lemma inv_comp_right {k : Type*} [CommRing k] {F L : Fin 2 → A k}
    (hL : Inv L) (hFL : Inv (fun i => bind₁ L (F i))) : Inv F := by
  rcases hL with ⟨Li, hLi1, hLi2⟩
  rcases hFL with ⟨G, hG1, hG2⟩
  refine ⟨fun i => bind₁ G (L i), ?_, ?_⟩
  · funext i
    rw [bind₁_comp]
    have heq : (fun j => bind₁ F (G j)) = Li := by
      have h1 : ∀ j, bind₁ (fun m => bind₁ L (F m)) (G j) = X j :=
        fun j => congrFun hG1 j
      funext j
      have h2 := congrArg (bind₁ Li) (h1 j)
      rw [bind₁_comp, bind₁_X_right] at h2
      have h3 : (fun m => bind₁ Li (bind₁ L (F m))) = F := by
        funext m; rw [bind₁_comp, hLi2, bind₁_X_left]; rfl
      rw [h3] at h2
      exact h2
    rw [heq]
    exact congrFun hLi2 i
  · funext i
    rw [← bind₁_comp]
    exact congrFun hG2 i

lemma inv_comp_left {k : Type*} [CommRing k] {F Φ : Fin 2 → A k}
    (hΦ : Inv Φ) (hΦF : Inv (fun i => bind₁ F (Φ i))) : Inv F := by
  rcases hΦ with ⟨Ψ, hΨ1, hΨ2⟩
  rcases hΦF with ⟨G, hG1, hG2⟩
  refine ⟨fun i => bind₁ Φ (G i), ?_, ?_⟩
  · funext i
    rw [bind₁_comp]
    exact congrFun hG1 i
  · funext i
    have hF : F i = bind₁ (fun m => bind₁ F (Φ m)) (Ψ i) := by
      rw [← bind₁_comp, congrFun hΨ1 i, bind₁_X_right]
    conv_lhs => rw [hF]
    rw [bind₁_comp]
    have hsub : (fun m => bind₁ (fun j => bind₁ Φ (G j)) (bind₁ F (Φ m))) = Φ := by
      funext m
      rw [← bind₁_comp, show bind₁ G (bind₁ F (Φ m)) = X m from congrFun hG2 m, bind₁_X_right]
    rw [hsub]
    exact congrFun hΨ1 i

lemma exists_transverse_vec {k : Type*} [Field k] (v : Fin 2 → k) (hv : v ≠ 0) :
    ∃ w : Fin 2 → k, v 0 * w 1 - v 1 * w 0 ≠ 0 := by
  by_cases h0 : v 0 ≠ 0
  · exact ⟨![0, 1], by simp [h0]⟩
  · push Not at h0
    have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; funext i; fin_cases i <;> assumption
    exact ⟨![1, 0], by simp [h0, h1]⟩

/-- Affine domain change sending the line `a + t • v` to the x-axis `(t, 0)`. -/
lemma affine_domain_reduction {k : Type*} [Field k]
    (F : Fin 2 → A k) (a v : Fin 2 → k) (hv : v ≠ 0) (hJ : IsUnit (J (F 0) (F 1))) :
    ∃ F' : Fin 2 → A k,
      IsUnit (J (F' 0) (F' 1)) ∧
      (Inv F' → Inv F) ∧
      (∀ i, evalY0 (F' i) = LineBezoutProof.restrictLine a v (F i)) := by
  obtain ⟨w, hdet⟩ := exists_transverse_vec v hv
  let d : k := v 0 * w 1 - v 1 * w 0
  let L : Fin 2 → A k := fun i => C (a i) + C (v i) * X 0 + C (w i) * X 1
  let Li : Fin 2 → A k :=
    ![C (d⁻¹ * w 1) * (X 0 - C (a 0)) - C (d⁻¹ * w 0) * (X 1 - C (a 1)),
      C (d⁻¹ * v 0) * (X 1 - C (a 1)) - C (d⁻¹ * v 1) * (X 0 - C (a 0))]
  have hd_inv : (C d⁻¹ * (C (v 0) * C (w 1) - C (v 1) * C (w 0)) : A k) = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, show v 0 * w 1 - v 1 * w 0 = d from rfl,
      inv_mul_cancel₀ hdet, map_one]
  have hL_inv : Inv L := by
    refine ⟨Li, ?_, ?_⟩
    · funext i; fin_cases i
      · change bind₁ L (Li 0) = X 0
        simp only [Li, L, Matrix.cons_val_zero, map_sub, map_mul, bind₁_C_right, bind₁_X_right]
        linear_combination X 0 * hd_inv
      · change bind₁ L (Li 1) = X 1
        simp only [Li, L, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul,
          bind₁_C_right, bind₁_X_right]
        linear_combination X 1 * hd_inv
    · funext i; fin_cases i
      · change bind₁ Li (L 0) = X 0
        simp only [Li, L, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
          bind₁_C_right, bind₁_X_right]
        linear_combination (X 0 - C (a 0)) * hd_inv
      · change bind₁ Li (L 1) = X 1
        simp only [Li, L, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_mul,
          bind₁_C_right, bind₁_X_right]
        linear_combination (X 1 - C (a 1)) * hd_inv
  refine ⟨fun i => bind₁ L (F i), ?_, inv_comp_right hL_inv, ?_⟩
  · rw [J_bind₁]
    have hJL : J (L 0) (L 1) = C d := by
      unfold J L
      simp only [map_add, pderiv_C, zero_add, pderiv_C_mul, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, add_zero]
      simp only [d, map_sub, map_mul]; ring
    rw [hJL]
    exact (hJ.map (bind₁ L)).mul ((isUnit_iff_ne_zero.mpr hdet).map C)
  · intro i
    unfold evalY0 LineBezoutProof.restrictLine
    change eval₂Hom Polynomial.C ![Polynomial.X, 0] (bind₁ L (F i)) = _
    have hcomp : ∀ P : A k, eval₂Hom Polynomial.C ![Polynomial.X, 0] (bind₁ L P) =
        eval₂ Polynomial.C (fun j => Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [map_add, eval₂_add, hp, hq]
      | mul_X p j hp =>
        simp only [map_mul, bind₁_X_right, eval₂_mul, hp, eval₂_X]
        congr 1
        simp [L]
    exact hcomp (F i)

/-! ### 2. `LineBezout` + Nakayama implies `k[p, q] = k[t]` -/

lemma polynomial_fg_over_adjoin {k : Type*} [Field k] (p : Polynomial k) (hp : 0 < p.natDegree)
    (R : Subalgebra k (Polynomial k)) (hpR : p ∈ R) :
    (⊤ : Submodule R (Polynomial k)).FG := by
  classical
  let n := p.natDegree
  let S : Finset (Polynomial k) := (Finset.range n).image (fun i => Polynomial.X ^ i)
  refine ⟨S, ?_⟩
  have hmem_all : ∀ f : Polynomial k, f ∈ Submodule.span R (S : Set (Polynomial k)) := by
    intro f
    induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
    | _ d ih =>
      by_cases hlt : d < n
      · rw [f.as_sum_range_C_mul_X_pow]
        apply Submodule.sum_mem
        intro i hi
        have hin : i < n := by
          have := Finset.mem_range.mp hi; omega
        have hmem : Polynomial.X ^ i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hin, rfl⟩
        have hsmul : Polynomial.C (f.coeff i) * Polynomial.X ^ i =
            (algebraMap k R (f.coeff i)) • (Polynomial.X ^ i : Polynomial k) := by
          change Polynomial.C (f.coeff i) * Polynomial.X ^ i =
            (algebraMap k (Polynomial k) (f.coeff i)) * Polynomial.X ^ i
          simp [Polynomial.algebraMap_eq]
        rw [hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
      · have hge : n ≤ d := by omega
        have hp0 : p ≠ 0 := fun h => by simp [h] at hp
        have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
        let c : k := f.leadingCoeff * p.leadingCoeff⁻¹
        let g : Polynomial k := f - Polynomial.C c * Polynomial.X ^ (d - n) * p
        have hdeg_lt : g.natDegree < d ∨ g = 0 := by
          by_cases hg0 : g = 0
          · exact Or.inr hg0
          · left
            have hf0 : f ≠ 0 := fun h => by subst h; simp at hd; omega
            have hsub_deg : (Polynomial.C c * Polynomial.X ^ (d - n) * p).natDegree = d := by
              have hc0 : c ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0) (inv_ne_zero hlc)
              rw [mul_assoc, Polynomial.natDegree_C_mul hc0,
                Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hp0,
                Polynomial.natDegree_X_pow]
              omega
            have hsub_lc : (Polynomial.C c * Polynomial.X ^ (d - n) * p).leadingCoeff = f.leadingCoeff := by
              rw [mul_assoc, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
                Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, one_mul]
              dsimp only [c]; field_simp
            have hlt_deg : g.degree < f.degree := by
              apply Polynomial.degree_sub_lt_left
              · rw [Polynomial.degree_eq_natDegree hf0,
                  Polynomial.degree_eq_natDegree (fun h => by rw [h] at hsub_deg; simp at hsub_deg; omega),
                  hd, hsub_deg]
              · exact hf0
              · exact hsub_lc.symm
            rw [Polynomial.degree_eq_natDegree hg0, Polynomial.degree_eq_natDegree hf0, hd] at hlt_deg
            exact WithBot.coe_lt_coe.mp hlt_deg
        have hg_mem : g ∈ Submodule.span R (S : Set (Polynomial k)) := by
          rcases hdeg_lt with hlt' | hg0
          · exact ih g.natDegree hlt' g rfl
          · rw [hg0]; exact Submodule.zero_mem _
        have hrem_mem : Polynomial.C c * Polynomial.X ^ (d - n) ∈ Submodule.span R (S : Set (Polynomial k)) := by
          by_cases h0 : c = 0
          · simp [h0]
          · have hdeg' : (Polynomial.C c * Polynomial.X ^ (d - n)).natDegree = d - n := by
              rw [Polynomial.natDegree_C_mul h0, Polynomial.natDegree_X_pow]
            exact ih (d - n) (by omega) _ hdeg'
        have hterm_mem : Polynomial.C c * Polynomial.X ^ (d - n) * p ∈ Submodule.span R (S : Set (Polynomial k)) := by
          have hsmul : Polynomial.C c * Polynomial.X ^ (d - n) * p =
              (⟨p, hpR⟩ : R) • (Polynomial.C c * Polynomial.X ^ (d - n)) := by
            change _ = p * _; ring
          rw [hsmul]
          exact Submodule.smul_mem _ _ hrem_mem
        have hf_eq : f = g + Polynomial.C c * Polynomial.X ^ (d - n) * p := by dsimp only [g]; ring
        rw [hf_eq]
        exact Submodule.add_mem _ hg_mem hterm_mem
  rw [eq_top_iff]
  intro f _
  exact hmem_all f

lemma eval_diff_mul_sub {k : Type*} [Field k] (p : Polynomial k) (t₀ : k) :
    (Polynomial.C t₀ - Polynomial.X) *
      eval₂ Polynomial.C ![Polynomial.C t₀, Polynomial.X] (LineBezoutProof.diff p) =
      Polynomial.C (p.eval t₀) - p := by
  classical
  change (Polynomial.C t₀ - Polynomial.X) *
    eval₂Hom Polynomial.C ![Polynomial.C t₀, Polynomial.X] (LineBezoutProof.diff p) = _
  unfold LineBezoutProof.diff
  rw [map_sum]
  simp_rw [map_sum, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Polynomial.eval_eq_sum, Polynomial.sum, map_sum]
  conv_rhs => arg 2; rw [p.as_sum_support_C_mul_X_pow]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp_rw [mul_assoc (Polynomial.C (p.coeff n)), ← Finset.mul_sum]
  rw [← mul_left_comm, mul_comm (Polynomial.C t₀ - Polynomial.X), geom_sum₂_mul, ← map_pow,
    mul_sub, ← map_mul]

private lemma ideal_map_sub_smul_top {k : Type*} [Field k]
    (R : Subalgebra k (Polynomial k)) (𝔪 : Ideal R) :
    ∀ y ∈ Ideal.map (algebraMap R (Polynomial k)) 𝔪,
      y ∈ 𝔪 • (⊤ : Submodule R (Polynomial k)) := by
  intro y hy
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a _ _ hy' => ?_) hy
  · rintro _ ⟨r, hr, rfl⟩
    change (r : Polynomial k) ∈ 𝔪 • (⊤ : Submodule R (Polynomial k))
    have : (r : Polynomial k) = r • (1 : Polynomial k) := by simp [Algebra.smul_def]
    rw [this]; exact Submodule.smul_mem_smul hr Submodule.mem_top
  · refine Submodule.smul_induction_on hy' (fun r hr z _ => ?_) (fun u v hu hv => ?_)
    · have : a * (r • z) = r • (a * z) := by
        change a * ((r : Polynomial k) * z) = (r : Polynomial k) * (a * z); ring
      rw [smul_eq_mul, this]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · rw [smul_eq_mul, mul_add]
      exact Submodule.add_mem _ hu hv

private lemma ideal_map_ne_bot_of_nonconst {k : Type*} [Field k]
    (R : Subalgebra k (Polynomial k)) (p q : Polynomial k)
    (hpR : p ∈ R) (hqR : q ∈ R) (hnc : 0 < p.natDegree ∨ 0 < q.natDegree)
    (𝔪 : Ideal R) (h𝔪_max : 𝔪.IsMaximal) :
    Ideal.map (algebraMap R (Polynomial k)) 𝔪 ≠ ⊥ := by
  intro hbot
  have h𝔪_bot : 𝔪 = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    have : (r : Polynomial k) ∈ Ideal.map (algebraMap R (Polynomial k)) 𝔪 :=
      Ideal.mem_map_of_mem _ hr
    rw [hbot, Submodule.mem_bot] at this
    exact Subtype.ext this
  have hfield : ∀ r : R, r ≠ 0 → IsUnit r := by
    intro r hr
    by_contra hnu
    have hne_top : Ideal.span {r} ≠ ⊤ := fun h => hnu (Ideal.span_singleton_eq_top.mp h)
    have heq : 𝔪 = Ideal.span {r} := h𝔪_max.eq_of_le hne_top (by rw [h𝔪_bot]; exact bot_le)
    have hr_mem : r ∈ 𝔪 := heq ▸ Ideal.subset_span (Set.mem_singleton r)
    rw [h𝔪_bot, Submodule.mem_bot] at hr_mem
    exact hr hr_mem
  have hnotunit : ∀ w : Polynomial k, 0 < w.natDegree → w ∈ R → False := by
    intro w hw hwR
    have hw0 : (⟨w, hwR⟩ : R) ≠ 0 := fun h => by
      have : w = 0 := congrArg Subtype.val h
      simp [this] at hw
    obtain ⟨u, hu⟩ := hfield ⟨w, hwR⟩ hw0
    have huw : IsUnit w := (hu ▸ u.isUnit).map (algebraMap R (Polynomial k))
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit huw
    omega
  rcases hnc with hp | hq
  · exact hnotunit p hp hpR
  · exact hnotunit q hq hqR

private lemma nakayama_le_smul_of_line_bezout {k : Type*} [Field k] [IsAlgClosed k]
    (R : Subalgebra k (Polynomial k)) (p q : Polynomial k)
    (hpR : p ∈ R) (hqR : q ∈ R)
    (hbez : ∃ U V : A k, U * LineBezoutProof.diff p + V * LineBezoutProof.diff q = 1)
    (hnc : 0 < p.natDegree ∨ 0 < q.natDegree)
    (𝔪 : Ideal R) (h𝔪_max : 𝔪.IsMaximal) :
    (⊤ : Submodule R ((Polynomial k) ⧸ (1 : Submodule R (Polynomial k)))) ≤
      𝔪 • (⊤ : Submodule R ((Polynomial k) ⧸ (1 : Submodule R (Polynomial k)))) := by
  classical
  let Rsub : Submodule R (Polynomial k) := (1 : Submodule R (Polynomial k))
  let J : Ideal (Polynomial k) := Ideal.map (algebraMap R (Polynomial k)) 𝔪
  have hmem_J : ∀ r ∈ 𝔪, (r : Polynomial k) ∈ J := fun r hr => Ideal.mem_map_of_mem _ hr
  have hJ_sub : ∀ y ∈ J, y ∈ 𝔪 • (⊤ : Submodule R (Polynomial k)) := ideal_map_sub_smul_top R 𝔪
  have hmap_top : Submodule.map Rsub.mkQ (⊤ : Submodule R (Polynomial k)) = ⊤ :=
    Submodule.map_top Rsub.mkQ ▸ LinearMap.range_eq_top.mpr Rsub.mkQ_surjective
  by_cases hJtop : J = ⊤
  · intro x _
    obtain ⟨f, rfl⟩ := Rsub.mkQ_surjective x
    have hfJ : f ∈ 𝔪 • (⊤ : Submodule R (Polynomial k)) := hJ_sub f (hJtop ▸ Submodule.mem_top)
    have hmap : Rsub.mkQ f ∈ Submodule.map Rsub.mkQ (𝔪 • (⊤ : Submodule R (Polynomial k))) :=
      Submodule.mem_map_of_mem hfJ
    rwa [Submodule.map_smul'', hmap_top] at hmap
  · have hJne0 : J ≠ ⊥ := ideal_map_ne_bot_of_nonconst R p q hpR hqR hnc 𝔪 h𝔪_max
    let g : Polynomial k := Submodule.IsPrincipal.generator J
    have hJgen : J = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator J).symm
    have hg_ne0 : g ≠ 0 := fun h => hJne0 (by rw [hJgen, h, Ideal.span_singleton_eq_bot])
    have hg_deg : 0 < g.natDegree := by
      by_contra h0
      have hd0 : g.natDegree = 0 := by omega
      have hgu : IsUnit g := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        have hc0 : g.coeff 0 ≠ 0 := fun h =>
          hg_ne0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])
        exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
      exact hJtop (by rw [hJgen, Ideal.span_singleton_eq_top]; exact hgu)
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root g
      (by rw [Polynomial.degree_eq_natDegree hg_ne0]; exact_mod_cast hg_deg.ne')
    let evR : R →+* k := (Polynomial.evalRingHom t₀).comp (algebraMap R (Polynomial k))
    have h𝔪_le_ker : 𝔪 ≤ RingHom.ker evR := by
      intro r hr
      rw [RingHom.mem_ker]
      have hrJ : (r : Polynomial k) ∈ Ideal.span {g} := hJgen ▸ hmem_J r hr
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hrJ
      change Polynomial.eval t₀ (r : Polynomial k) = 0
      rw [ha, Polynomial.eval_mul, ht₀, zero_mul]
    have hker_ne_top : RingHom.ker evR ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ RingHom.ker evR := htop ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    have h𝔪_eq_ker : 𝔪 = RingHom.ker evR := h𝔪_max.eq_of_le hker_ne_top h𝔪_le_ker
    have hp_mem : (⟨p - Polynomial.C (p.eval t₀), R.sub_mem hpR (R.algebraMap_mem _)⟩ : R) ∈ 𝔪 := by
      rw [h𝔪_eq_ker, RingHom.mem_ker]
      change Polynomial.eval t₀ (p - Polynomial.C (p.eval t₀)) = 0
      simp
    have hq_mem : (⟨q - Polynomial.C (q.eval t₀), R.sub_mem hqR (R.algebraMap_mem _)⟩ : R) ∈ 𝔪 := by
      rw [h𝔪_eq_ker, RingHom.mem_ker]
      change Polynomial.eval t₀ (q - Polynomial.C (q.eval t₀)) = 0
      simp
    rcases hbez with ⟨U, V, hUV⟩
    have hevUV := congrArg (eval₂Hom Polynomial.C ![Polynomial.C t₀, Polynomial.X]) hUV
    rw [map_add, map_mul, map_mul, map_one] at hevUV
    have hXt₀_J : Polynomial.X - Polynomial.C t₀ ∈ J := by
      have h1 := congrArg (fun z => (Polynomial.C t₀ - Polynomial.X) * z) hevUV
      rw [mul_one, mul_add] at h1
      have h1' : eval₂Hom Polynomial.C ![Polynomial.C t₀, Polynomial.X] U *
          (Polynomial.C (p.eval t₀) - p) +
          eval₂Hom Polynomial.C ![Polynomial.C t₀, Polynomial.X] V *
          (Polynomial.C (q.eval t₀) - q) = Polynomial.C t₀ - Polynomial.X := by
        have hp_d := eval_diff_mul_sub p t₀
        have hq_d := eval_diff_mul_sub q t₀
        change (Polynomial.C t₀ - Polynomial.X) *
          (eval₂Hom Polynomial.C ![Polynomial.C t₀, Polynomial.X] U *
            eval₂ Polynomial.C ![Polynomial.C t₀, Polynomial.X] (LineBezoutProof.diff p)) +
          (Polynomial.C t₀ - Polynomial.X) *
          (eval₂Hom Polynomial.C ![Polynomial.C t₀, Polynomial.X] V *
            eval₂ Polynomial.C ![Polynomial.C t₀, Polynomial.X] (LineBezoutProof.diff q)) =
          Polynomial.C t₀ - Polynomial.X at h1
        linear_combination h1 -
          eval₂Hom Polynomial.C ![Polynomial.C t₀, Polynomial.X] U * hp_d -
          eval₂Hom Polynomial.C ![Polynomial.C t₀, Polynomial.X] V * hq_d
      have hneg_p : Polynomial.C (p.eval t₀) - p ∈ J := by
        have := J.neg_mem (hmem_J _ hp_mem)
        simpa [neg_sub] using this
      have hneg_q : Polynomial.C (q.eval t₀) - q ∈ J := by
        have := J.neg_mem (hmem_J _ hq_mem)
        simpa [neg_sub] using this
      have hmem_sub : Polynomial.C t₀ - Polynomial.X ∈ J := by
        rw [← h1']
        exact J.add_mem (J.mul_mem_left _ hneg_p) (J.mul_mem_left _ hneg_q)
      simpa [neg_sub] using J.neg_mem hmem_sub
    intro x _
    obtain ⟨f, rfl⟩ := Rsub.mkQ_surjective x
    have hdvd : (Polynomial.X - Polynomial.C t₀) ∣ (f - Polynomial.C (f.eval t₀)) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_self]
    obtain ⟨u, hu⟩ := hdvd
    have hsub_J : f - Polynomial.C (f.eval t₀) ∈ 𝔪 • (⊤ : Submodule R (Polynomial k)) :=
      hJ_sub _ (hu ▸ J.mul_mem_right u hXt₀_J)
    have hmk_eq : Rsub.mkQ f = Rsub.mkQ (f - Polynomial.C (f.eval t₀)) := by
      rw [map_sub]
      have hC0 : Rsub.mkQ (Polynomial.C (f.eval t₀)) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact (Submodule.mem_one (R := R) (A := Polynomial k)).mpr
          ⟨algebraMap k R (f.eval t₀), rfl⟩
      rw [hC0, sub_zero]
    rw [hmk_eq]
    have hmap : Rsub.mkQ (f - Polynomial.C (f.eval t₀)) ∈
        Submodule.map Rsub.mkQ (𝔪 • (⊤ : Submodule R (Polynomial k))) :=
      Submodule.mem_map_of_mem hsub_J
    rwa [Submodule.map_smul'', hmap_top] at hmap

private lemma mem_subalgebra_X_of_line_bezout {k : Type*} [Field k] [IsAlgClosed k]
    (R : Subalgebra k (Polynomial k)) (p q : Polynomial k)
    (hpR : p ∈ R) (hqR : q ∈ R)
    (hbez : ∃ U V : A k, U * LineBezoutProof.diff p + V * LineBezoutProof.diff q = 1)
    (hnc : 0 < p.natDegree ∨ 0 < q.natDegree) :
    Polynomial.X ∈ R := by
  classical
  have hFG : (⊤ : Submodule R (Polynomial k)).FG := by
    rcases hnc with hp | hq
    · exact polynomial_fg_over_adjoin p hp R hpR
    · exact polynomial_fg_over_adjoin q hq R hqR
  by_contra hX_not
  let Rsub : Submodule R (Polynomial k) := (1 : Submodule R (Polynomial k))
  let M := (Polynomial k) ⧸ Rsub
  have hFG_M : (⊤ : Submodule R M).FG := by
    have hmap : Submodule.map Rsub.mkQ (⊤ : Submodule R (Polynomial k)) = ⊤ :=
      Submodule.map_top Rsub.mkQ ▸ LinearMap.range_eq_top.mpr Rsub.mkQ_surjective
    rw [← hmap]
    exact hFG.map Rsub.mkQ
  have hM_nontriv : (Rsub.mkQ Polynomial.X : M) ≠ 0 := by
    intro h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨r, hr⟩ := (Submodule.mem_one (R := R) (A := Polynomial k)).mp h0
    exact hX_not (hr ▸ r.2)
  let I : Ideal R := Module.annihilator R M
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    have := Module.mem_annihilator.mp h1 (Rsub.mkQ Polynomial.X)
    rw [one_smul] at this
    exact hM_nontriv this
  obtain ⟨𝔪, h𝔪_max, hI_le⟩ := Ideal.exists_le_maximal I hI_ne
  have hle_smul : (⊤ : Submodule R M) ≤ 𝔪 • (⊤ : Submodule R M) :=
    nakayama_le_smul_of_line_bezout R p q hpR hqR hbez hnc 𝔪 h𝔪_max
  obtain ⟨r, hr_sub, hr_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 (⊤ : Submodule R M) hFG_M hle_smul
  have hrI : r ∈ I := Module.mem_annihilator.mpr (fun m => hr_ann m Submodule.mem_top)
  have hr𝔪 : r ∈ 𝔪 := hI_le hrI
  have h1𝔪 : (1 : R) ∈ 𝔪 := by
    have h := 𝔪.sub_mem hr𝔪 hr_sub
    have heq : r - (r - 1) = (1 : R) := sub_sub_cancel r 1
    rwa [heq] at h
  exact h𝔪_max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1𝔪 isUnit_one)

theorem adjoin_eq_top_of_line_bezout {k : Type*} [Field k] [IsAlgClosed k]
    (p q : Polynomial k)
    (hbez : ∃ U V : A k, U * LineBezoutProof.diff p + V * LineBezoutProof.diff q = 1)
    (hnc : 0 < p.natDegree ∨ 0 < q.natDegree) :
    Polynomial.X ∈ Algebra.adjoin k ({p, q} : Set (Polynomial k)) :=
  mem_subalgebra_X_of_line_bezout (Algebra.adjoin k ({p, q} : Set (Polynomial k))) p q
    (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)) hbez hnc

end Conjectures.PlanarJacobian.RedLineCollisionBudgetAux
