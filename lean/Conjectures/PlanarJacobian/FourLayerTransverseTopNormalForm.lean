import Conjectures.PlanarJacobian.HomogeneousCommonPower

namespace FourLayerTransverse

open MvPolynomial

private abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k

variable {k : Type*} [Field k]

private noncomputable def J (P Q : A k) : A k :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

private noncomputable def row (r s : k) (B : Fin 2 → A k) : A k :=
  C r * B 0 + C s * B 1

private noncomputable def mixed (B D : Fin 2 → A k) : A k :=
  J (B 0) (D 1) + J (D 0) (B 1)

private theorem row_hom (r s : k) (B : Fin 2 → A k) {n : ℕ}
    (h : ∀ i, (B i).IsHomogeneous n) : (row r s B).IsHomogeneous n :=
  ((h 0).C_mul r).add ((h 1).C_mul s)

private theorem det_row (r s t u : k) (B D : Fin 2 → A k) :
    row r s B * row t u D - row t u B * row r s D =
      C (r*u-s*t) * (B 0 * D 1 - B 1 * D 0) := by
  simp only [row, map_mul, map_sub]
  ring

private theorem jac_row (r s t u : k) (B : Fin 2 → A k) :
    J (row r s B) (row t u B) = C (r*u-s*t) * J (B 0) (B 1) := by
  simp only [row, J, map_add, pderiv_C_mul, map_mul, map_sub]
  ring

private theorem mixed_row (r s t u : k) (B D : Fin 2 → A k) :
    J (row r s B) (row t u D) + J (row r s D) (row t u B) =
      C (r*u-s*t) * mixed B D := by
  simp only [row, mixed, J, map_add, pderiv_C_mul, map_mul, map_sub]
  ring

private theorem J_zero_left (Q : A k) : J 0 Q = 0 := by simp [J]

private theorem J_powers (a b : k) (n m : ℕ) (L : A k) :
    J (C a * L ^ n) (C b * L ^ m) = 0 := by
  simp only [J, pderiv_C_mul, pderiv_pow]
  ring

private theorem coprime_degrees (h : ℕ) : Nat.gcd (1+3*h) (1+4*h) = 1 := by
  let d := Nat.gcd (1+3*h) (1+4*h)
  have hp : d ∣ 1+3*h := Nat.gcd_dvd_left _ _
  have hq : d ∣ 1+4*h := Nat.gcd_dvd_right _ _
  have hd : d ∣ h := by
    simpa only [show 1+4*h-(1+3*h) = h by omega] using Nat.dvd_sub hq hp
  have hd' : d ∣ 3*h := dvd_mul_of_dvd_right hd 3
  exact Nat.dvd_one.mp (by simpa using Nat.dvd_sub hp hd' : d ∣ 1)

private theorem chart [CharZero k] (Z : Fin 2 → A k) {m : ℕ} (hm : 0 < m)
    (hz : ∀ i, (Z i).IsHomogeneous m) (hn : Z 0 ≠ 0 ∨ Z 1 ≠ 0)
    (hj : J (Z 0) (Z 1) = 0) :
    ∃ r s t u : k, r*u-s*t ≠ 0 ∧ row r s Z = 0 ∧ row t u Z ≠ 0 := by
  by_cases h₀ : Z 0 = 0
  · exact ⟨1,0,0,1,by simp,by simp [row,h₀],by simpa [row] using hn.resolve_left (not_not.mpr h₀)⟩
  by_cases h₁ : Z 1 = 0
  · exact ⟨0,1,1,0,by simp,by simp [row,h₁],by simpa [row] using h₀⟩
  obtain ⟨H,a,b,hH,_,ha,hb,e₀,e₁⟩ :=
    Conjectures.PlanarJacobian.HomogeneousCommonPower k (Z 0) (Z 1) m m
      hm hm h₀ h₁ (hz 0) (hz 1) hj
  simp only [Nat.gcd_self, Nat.div_self hm, pow_one] at e₀ e₁
  refine ⟨b,-a,1,0,by simpa using ha,?_,by simpa [row] using h₀⟩
  simp only [row, e₀, e₁, map_neg]
  ring

private theorem primitive [CharZero k] (L E : A k) (n : ℕ)
    (hL : L ≠ 0) (hl : L.IsHomogeneous 1) (hn : 0 < n)
    (he : E.IsHomogeneous n) (hj : J L E = 0) : ∃ z : k, E = C z * L ^ n := by
  by_cases hz : E = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨H,p,q,_,_,hp,_,ep,eq⟩ :=
    Conjectures.PlanarJacobian.HomogeneousCommonPower k L E 1 n (by decide) hn hL hz hl he hj
  simp only [Nat.gcd_one_left, Nat.div_one, pow_one] at ep eq
  refine ⟨q / p ^ n, ?_⟩
  rw [ep,eq,mul_pow,← mul_assoc,← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ hp)]

private noncomputable def residual (h : ℕ) (a b : k) (L Q P : A k) : A k :=
  C (a * ((1+3*h : ℕ) : k)) * Q - C (b * ((1+4*h : ℕ) : k)) * L^h * P

private theorem residual_hom (h : ℕ) (a b : k) (L Q P : A k)
    (hL : L.IsHomogeneous 1) (hQ : Q.IsHomogeneous (1+3*h))
    (hP : P.IsHomogeneous (1+2*h)) :
    (residual h a b L Q P).IsHomogeneous (1+3*h) := by
  unfold residual
  apply (hQ.C_mul _).sub
  convert (((hL.pow h).C_mul _).mul hP) using 1
  omega

private theorem third_identity (h : ℕ) (a b : k) (L Q P : A k) :
    J (C a * L^(1+3*h)) Q + J P (C b * L^(1+4*h)) =
      L^(3*h) * J L (residual h a b L Q P) := by
  unfold residual J
  rw [mul_assoc (C (b * ((1+4*h : ℕ) : k))) (L^h) P]
  simp only [map_sub, pderiv_C_mul]
  simp only [pderiv_mul, pderiv_pow, map_mul, map_natCast,
    show 1+3*h-1 = 3*h by omega, show 1+4*h-1 = 4*h by omega]
  rw [show 4*h = 3*h+h by omega, pow_add]
  ring

private theorem mixed_row_zero (r s t u : k) (B Z : Fin 2 → A k) (hz : row r s Z = 0) :
    J (row r s B) (row t u Z) = C (r*u-s*t) * mixed B Z := by
  simpa only [hz, J_zero_left, add_zero] using mixed_row r s t u B Z

private theorem third_row (r s t u : k) (V W Z : Fin 2 → A k) (hz : row r s Z = 0) :
    J (row r s W) (row t u W) + J (row r s V) (row t u Z) =
      C (r*u-s*t) * (J (W 0) (W 1) + mixed V Z) := by
  rw [mul_add, jac_row, mixed_row_zero r s t u V Z hz]


end FourLayerTransverse

open FourLayerTransverse

theorem Conjectures.PlanarJacobian.FourLayerTransverseTopNormalForm : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let M := fun (B C : Fin 2 → A) => J (B 0) (C 1) + J (C 0) (B 1)
    ∀ (h : ℕ) (V W Z : Fin 2 → A), 0 < h →
    (∀ i, (V i).IsHomogeneous (1+2*h) ∧ (W i).IsHomogeneous (1+3*h) ∧
      (Z i).IsHomogeneous (1+4*h)) →
    W 0 * Z 1 - W 1 * Z 0 ≠ 0 →
    ((J (Z 0) (Z 1) = 0 ∧ M W Z = 0 ∧ J (W 0) (W 1) + M V Z = 0) ↔
      ∃ (r s t u a b z : k) (L : A), r*u - s*t ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
        L ≠ 0 ∧ L.IsHomogeneous 1 ∧
        let first := fun B : Fin 2 → A => MvPolynomial.C r * B 0 + MvPolynomial.C s * B 1
        let second := fun B : Fin 2 → A => MvPolynomial.C t * B 0 + MvPolynomial.C u * B 1
        first Z = 0 ∧ second Z = MvPolynomial.C b * L^(1+4*h) ∧
          first W = MvPolynomial.C a * L^(1+3*h) ∧
          MvPolynomial.C (a * ((1+3*h : ℕ) : k)) * second W -
            MvPolynomial.C (b * ((1+4*h : ℕ) : k)) * L^h * first V =
              MvPolynomial.C z * L^(1+3*h))) := by
  classical
  intro k _ _
  dsimp only
  intro h V W Z _ hom trans
  have hn : 0 < 1+3*h := by omega
  have hm : 0 < 1+4*h := by omega
  constructor
  · rintro ⟨hZ,hWZ,hVWZ⟩
    change J (Z 0) (Z 1) = 0 at hZ
    change mixed W Z = 0 at hWZ
    change J (W 0) (W 1) + mixed V Z = 0 at hVWZ
    have hne : Z 0 ≠ 0 ∨ Z 1 ≠ 0 := by
      by_contra! hz
      exact trans (by simp [hz.1,hz.2])
    obtain ⟨r,s,t,u,hd,eZ,hQ⟩ := chart Z hm (fun i => (hom i).2.2) hne hZ
    have hnW : row r s W ≠ 0 := by
      intro hz
      have e := det_row r s t u W Z
      rw [eZ,hz,zero_mul,mul_zero,sub_zero] at e
      exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hd) trans e.symm
    have hj : J (row r s W) (row t u Z) = 0 := by
      rw [mixed_row_zero r s t u W Z eZ,hWZ,mul_zero]
    obtain ⟨L,a,b,hL,hl,ha,hb,eW,eQ⟩ :=
      Conjectures.PlanarJacobian.HomogeneousCommonPower k (row r s W) (row t u Z)
        (1+3*h) (1+4*h) hn hm hnW hQ
        (row_hom r s W (fun i => (hom i).2.1))
        (row_hom t u Z (fun i => (hom i).2.2)) hj
    simp only [coprime_degrees, Nat.div_one] at hl eW eQ
    have e := third_row r s t u V W Z eZ
    rw [eW,eQ,third_identity,hVWZ,mul_zero] at e
    obtain ⟨z,ez⟩ := primitive L (residual h a b L (row t u W) (row r s V)) (1+3*h)
      hL hl hn (residual_hom h a b L _ _ hl (row_hom t u W (fun i => (hom i).2.1))
        (row_hom r s V (fun i => (hom i).1)))
      ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hL))
    exact ⟨r,s,t,u,a,b,z,L,hd,ha,hb,hL,hl,eZ,eQ,eW,ez⟩
  · rintro ⟨r,s,t,u,a,b,z,L,hd,_,_,_,_,eZ,eQ,eW,ez⟩
    change row r s Z = 0 at eZ
    change row t u Z = MvPolynomial.C b * L^(1+4*h) at eQ
    change row r s W = MvPolynomial.C a * L^(1+3*h) at eW
    change residual h a b L (row t u W) (row r s V) = MvPolynomial.C z * L^(1+3*h) at ez
    have hdet : (MvPolynomial.C (r*u-s*t) : FourLayerTransverse.A k) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr hd
    have hZ := jac_row r s t u Z
    rw [eZ,J_zero_left] at hZ
    have hWZ := mixed_row_zero r s t u W Z eZ
    rw [eW,eQ,J_powers] at hWZ
    have hVWZ := third_row r s t u V W Z eZ
    have hprim : J L (MvPolynomial.C z * L^(1+3*h)) = 0 := by
      simpa only [map_one,one_mul,pow_one] using J_powers (1 : k) z 1 (1+3*h) L
    rw [eW,eQ,third_identity,ez,hprim,mul_zero] at hVWZ
    exact ⟨(mul_eq_zero.mp hZ.symm).resolve_left hdet,
      (mul_eq_zero.mp hWZ.symm).resolve_left hdet,
      (mul_eq_zero.mp hVWZ.symm).resolve_left hdet⟩
