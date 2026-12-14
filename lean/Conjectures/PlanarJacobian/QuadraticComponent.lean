import Conjectures.PlanarJacobian.CoordinateComponent

open MvPolynomial PlaneCoordinate
namespace PlanarQuadratic

variable {k : Type*} [Field k] [CharZero k]
private noncomputable abbrev s (i : Fin 2) := Finsupp.single i (1 : ℕ)

private theorem grad_affine (P : A k) (hP : P.totalDegree ≤ 2) (i : Fin 2) :
    let g := pderiv i P
    g = C (g.coeff 0) + C (g.coeff (s 0)) * X 0 + C (g.coeff (s 1)) * X 1 := by
  classical
  intro g
  ext d
  have hs : s 1 ≠ s 0 := by
    intro he
    have ht := congrArg (fun e : Fin 2 →₀ ℕ => e 0) he
    simp [s] at ht
  by_cases h0 : d = 0
  · subst d; simp [coeff_C_mul, coeff_X, s]
  by_cases ha : d = s 0
  · subst d; simp only [s] at *; simp [coeff_C_mul, coeff_X, coeff_C, s, Ne.symm h0, hs, Ne.symm hs]
  by_cases hb : d = s 1
  · subst d; simp only [s] at *; simp [coeff_C_mul, coeff_X, coeff_C, s, Ne.symm h0, hs, Ne.symm hs]
  have hbig : 1 < d 0 + d 1 := by
    by_contra! h
    have alt : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by omega
    rcases alt with h | h | h
    · apply h0; ext t; fin_cases t <;> simp_all
    · apply ha; ext t; fin_cases t <;> simp_all [s, Finsupp.single_apply]
    · apply hb; ext t; fin_cases t <;> simp_all [s, Finsupp.single_apply]
  have hz : P.coeff (d + s i) = 0 := by
    by_contra hn
    have h := (le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans hP
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
    fin_cases i <;> simp [s, Finsupp.single_apply] at h <;> omega
  have hg : g.coeff d = 0 := by
    change (pderiv i P).coeff d = 0
    rw [coeff_pderiv, show P.coeff (d + Finsupp.single i 1) = 0 from hz, zero_mul]
  simp only [s] at ha hb
  simp [hg, coeff_C, coeff_C_mul, coeff_X, Ne.symm h0, Ne.symm ha, Ne.symm hb, ha, hb]

private theorem directional (P Q : A k) (hP : P.totalDegree ≤ 2)
    (hu : IsUnit (detJ ![P,Q])) :
    ∃ a b c : k, c ≠ 0 ∧ C a * pderiv 0 P + C b * pderiv 1 P = C c := by
  classical
  let v : Fin 2 → k := fun i => (pderiv i P).coeff 0
  let M : Matrix (Fin 2) (Fin 2) k := fun i j => (pderiv i P).coeff (s j)
  let L := M.mulVecLin
  have hg (x : Fin 2 → k) (i : Fin 2) :
      eval x (pderiv i P) = v i + L x i := by
    have h := congrArg (eval x) (grad_affine P hP i)
    change _ = v i + ∑ j : Fin 2, M i j * x j
    simpa [v, M, Fin.sum_univ_two, add_assoc] using h
  have hv : v ∉ LinearMap.range L := by
    rintro ⟨x, hx⟩
    have hz (i : Fin 2) : eval (-x) (pderiv i P) = 0 := by simp [hg, hx]
    have h := (hu.map (eval (-x))).ne_zero
    simpa [detJ, hz] using h
  obtain ⟨l, hpos, hker⟩ := Submodule.exists_le_ker_of_notMem hv
  let u : Fin 2 → k := ![1,0]
  let t : Fin 2 → k := ![0,1]
  have expand (z : Fin 2 → k) : l z = l u * z 0 + l t * z 1 := by
    have h : z = z 0 • u + z 1 • t := by funext j; fin_cases j <;> simp [u,t]
    calc
      l z = l (z 0 • u + z 1 • t) := congrArg l h
      _ = _ := by simp [mul_comm]
  refine ⟨l u,l t,l v,hpos,MvPolynomial.funext fun x => ?_⟩
  have h : l (L x) = 0 := hker (LinearMap.mem_range_self L x)
  have e := expand (v + L x)
  simp only [map_add, h, add_zero, Pi.add_apply] at e
  simpa [hg] using e.symm

private theorem swapped (P Q : A k) (h : Inv ![P,Q]) : Inv ![Q,P] := by
  let S : Fin 2 → A k := ![X 1, X 0]
  have hS : Inv S := by
    have eqn : comp S S = X := by funext i; fin_cases i <;> simp [comp,S]
    exact ⟨S,eqn,eqn⟩
  have he : comp ![P,Q] S = ![Q,P] := by funext i; fin_cases i <;> simp [S,comp]
  exact he ▸ inv_comp h hS

private theorem linear_coord (a b : k) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ S : A k, Inv ![C a * X 0 + C b * X 1, S] := by
  rcases hab with ha | hb
  · refine ⟨X 1, ![C a⁻¹ * (X 0 - C b * X 1), X 1], ?_, ?_⟩ <;>
      funext i <;> fin_cases i <;> simp [comp] <;>
      ring_nf <;> simp [← map_mul, ha]
  · refine ⟨X 0, ![X 1, C b⁻¹ * (X 0 - C a * X 1)], ?_, ?_⟩ <;>
      funext i <;> fin_cases i <;> simp [comp] <;>
      ring_nf <;> simp [← map_mul, hb] <;> simp [mul_assoc, ← map_mul, hb]

end PlanarQuadratic
open PlanarQuadratic


theorem Conjectures.PlanarJacobian.QuadraticComponent : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    ∀ P Q : A, P.totalDegree ≤ 2 → IsUnit (J P Q) → Inv ![P, Q]) := by
  intro k _ _
  dsimp only
  intro P Q hP hu
  obtain ⟨a,b,c,hc,h⟩ := directional P Q hP hu
  let T : A k := C (-b) * X 0 + C a * X 1
  have hab : -b ≠ 0 ∨ a ≠ 0 := by
    by_contra! hn
    obtain ⟨hb,ha⟩ := hn
    have hb' : b = 0 := neg_eq_zero.mp hb
    apply hc
    have hz := congrArg (MvPolynomial.constantCoeff (σ := Fin 2)) h
    simpa [ha,hb', eq_comm] using hz
  obtain ⟨S,hS⟩ := linear_coord (-b) a hab
  have hTP : IsUnit (detJ ![T,P]) := by
    have eqn : detJ ![T,P] = -C c := by
      rw [← h]
      simp [detJ,T,pderiv_X,Pi.single_apply]
      ring
    rw [eqn]
    exact ((isUnit_iff_ne_zero.mpr hc).map (C : k →+* A k)).neg
  have hInv : Inv ![T,P] := Conjectures.PlanarJacobian.CoordinateComponent k T P S hS hTP
  exact Conjectures.PlanarJacobian.CoordinateComponent k P Q T (swapped T P hInv) hu
