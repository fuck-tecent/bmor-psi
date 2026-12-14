import Conjectures.PlanarJacobian.ThreeLayerEquations
import Conjectures.PlanarJacobian.HomogeneousCommonPower
import Conjectures.PlanarJacobian.RankOneNonlinearity

namespace PlanarResonance
open MvPolynomial JacobianLayers
variable {k : Type*} [Field k] [CharZero k]
noncomputable section

private def D (v : Fin 2 → k) (P : A k) := C (v 0) * pderiv 0 P + C (v 1) * pderiv 1 P
private def L (v : Fin 2 → k) : A k := C (v 1) * X 0 - C (v 0) * X 1
private def cross (v : Fin 2 → k) (U : Fin 2 → A k) := C (v 1)*U 0 - C (v 0)*U 1
private def line (v : Fin 2 → k) (U : Fin 2 → A k) := C (v 0)*U 0 + C (v 1)*U 1

private theorem equations (m n : ℕ) (U V : Fin 2 → A k) (hm : 2 ≤ m) (hn : n=2*m-1)
    (h : ∀ i, (U i).IsHomogeneous m ∧ (V i).IsHomogeneous n)
    (hj : bracket (X 0+U 0+V 0) (X 1+U 1+V 1) = 1) :
    div U = 0 ∧ div V + bracket (U 0) (U 1) = 0 ∧ mixed U V = 0 ∧ bracket (V 0) (V 1) = 0 := by
  let W : Fin 2 → A k := 0
  let d := m-1
  have h₁ : 1+d=m := by dsimp [d]; omega
  have h₂ : 1+2*d=n := by dsimp [d]; omega
  have eqn := Conjectures.PlanarJacobian.ThreeLayerEquations k d U V W
    (by dsimp [d]; omega) (fun i => ⟨h₁ ▸ (h i).1,h₂ ▸ (h i).2,isHomogeneous_zero _ _ _⟩)
  have res := eqn.mp (by simpa [W,bracket] using hj)
  change div U = 0 ∧ div V + bracket (U 0) (U 1) = 0 ∧ div W + mixed U V = 0 ∧
    bracket (V 0) (V 1) + mixed U W = 0 ∧ _ at res
  exact ⟨res.1,res.2.1,by simpa [W,div] using res.2.2.1,
    by simpa [W,mixed,bracket] using res.2.2.2.1⟩

private theorem vector_rank (U : Fin 2 → A k) {d : ℕ} (hd : 0 < d)
    (hu : ∀ i, (U i).IsHomogeneous d) (hj : bracket (U 0) (U 1) = 0) :
    ∃ (v : Fin 2 → k) (B : A k), v ≠ 0 ∧ B.IsHomogeneous d ∧ ∀ i, U i = C (v i)*B := by
  classical
  by_cases h₀ : U 0 = 0
  · refine ⟨![0,1],U 1, fun h => ?_,hu 1,?_⟩
    · simpa using congrFun h 1
    · intro i; fin_cases i <;> simp [h₀]
  by_cases h₁ : U 1 = 0
  · refine ⟨![1,0],U 0,fun h => ?_,hu 0,?_⟩
    · simpa using congrFun h 0
    · intro i; fin_cases i <;> simp [h₁]
  obtain ⟨B,a,b,_,hB,ha,hb,hA,hC⟩ := Conjectures.PlanarJacobian.HomogeneousCommonPower
    k (U 0) (U 1) d d hd hd h₀ h₁ (hu 0) (hu 1) hj
  simp only [Nat.gcd_self,Nat.div_self hd,pow_one] at hB hA hC
  exact ⟨![a,b],B,fun he => ha (congrFun he 0),hB,fun i => by fin_cases i <;> assumption⟩

private theorem primitive (v : Fin 2 → k) (hv : v ≠ 0) (B : A k) {d : ℕ}
    (hd : 0 < d) (hB : B.IsHomogeneous d) (hz : D v B = 0) :
    ∃ a : k, B = C a * (L v)^d := by
  classical
  by_cases hb : B = 0
  · exact ⟨0,by simp [hb]⟩
  have dx : pderiv 0 (L v) = C (v 1) := by simp [L,pderiv_X,Pi.single_apply]
  have dy : pderiv 1 (L v) = -C (v 0) := by simp [L,pderiv_X,Pi.single_apply]
  have hl : L v ≠ 0 := by
    intro h
    rw [h,map_zero] at dx dy
    apply hv
    funext i
    fin_cases i
    · simpa [eq_comm] using congrArg constantCoeff dy
    · simpa [eq_comm] using congrArg constantCoeff dx
  have hhom : (L v).IsHomogeneous 1 :=
    ((isHomogeneous_C (Fin 2) (v 1)).mul (isHomogeneous_X k 0)).sub ((isHomogeneous_C (Fin 2) (v 0)).mul (isHomogeneous_X k 1))
  have hj : bracket (L v) B = 0 := by
    rw [bracket,dx,dy]
    unfold D at hz
    linear_combination hz
  obtain ⟨H,p,q,_,_,hp,hq,hp',hq'⟩ := Conjectures.PlanarJacobian.HomogeneousCommonPower
    k (L v) B 1 d (by decide) hd hl hb hhom hB hj
  simp only [Nat.gcd_one_left,Nat.div_one,pow_one] at hp' hq'
  refine ⟨q/p^d,?_⟩
  rw [hq',hp',mul_pow,← mul_assoc,← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ hp)]

private theorem repr_of_cross (v : Fin 2 → k) (hv : v ≠ 0) (U : Fin 2 → A k) {m : ℕ}
    (hu : ∀ i, (U i).IsHomogeneous m) (hz : cross v U = 0) :
    ∃ B : A k, B.IsHomogeneous m ∧ ∀ i, U i = C (v i)*B := by
  unfold cross at hz
  have eqn := sub_eq_zero.mp hz
  by_cases h : v 0 = 0
  · have h' : v 1 ≠ 0 := fun hh => hv (by funext i; fin_cases i <;> assumption)
    have u₀ : U 0 = 0 := by simpa [h,h'] using eqn
    refine ⟨C (v 1)⁻¹ * U 1, ?_,?_⟩
    · simpa using (isHomogeneous_C (Fin 2) (v 1)⁻¹).mul (hu 1)
    · intro i; fin_cases i <;> simp [u₀,h,h',← mul_assoc,← map_mul]
  · refine ⟨C (v 0)⁻¹ * U 0, ?_,?_⟩
    · simpa using (isHomogeneous_C (Fin 2) (v 0)⁻¹).mul (hu 0)
    · intro i
      fin_cases i
      · simp [← mul_assoc,← map_mul,h]
      · apply mul_left_cancel₀ (show C (v 0) ≠ (0:A k) by simpa)
        calc C (v 0) * U 1 = C (v 1) * U 0 := eqn.symm
             _ = _ := by
               change C (v 1)*U 0 = C (v 0)*(C (v 1)*(C (v 0)⁻¹*U 0))
               rw [show C (v 0) * (C (v 1) * (C (v 0)⁻¹ * U 0)) =
                    (C (v 0)*C (v 0)⁻¹)*(C (v 1)*U 0) by ring]
               simp [← map_mul,h]

private theorem D_Cmul (v : Fin 2 → k) (a : k) (P : A k) :
    D v (C a * P) = C a * D v P := by simp [D,pderiv_C_mul]; ring
private theorem D_diff (v : Fin 2 → k) (i : Fin 2) (P : A k) :
    D v (pderiv i P) = pderiv i (D v P) := by
  simp only [D,map_add,pderiv_C_mul,pderiv_comm i]
private theorem D_pow (v : Fin 2 → k) (P : A k) (r : ℕ) :
    D v (P^r) = r * P^(r-1) * D v P := by simp only [D,pderiv_pow]; ring

private theorem obstruction (U : Fin 2 → A k) (v l : Fin 2 → k)
    (H : A k) (hH : H ≠ 0) (homH : H.IsHomogeneous 1) (der : ∀ i, pderiv i H = C (l i))
    (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) (s : ℕ) (hs : 0 < s)
    (hR : cross v U = C a * H^(s+1)) (hd : div U = 0)
    (hdet : D v (C b * H^(2*s+1)) + bracket (U 0) (U 1) = 0) :
    False := by
  let S := line l U
  let R := cross v U
  let t := v 0*l 0+v 1*l 1
  have dH : D v H = C t := by simp [D,t,der]
  let A₁ : k := a * (s+1 : ℕ)
  let B₁ : k := b * (2*s+1 : ℕ)
  have hA : A₁ ≠ 0 := mul_ne_zero ha (by exact_mod_cast Nat.succ_ne_zero s)
  have hB : B₁ ≠ 0 := mul_ne_zero hb (by exact_mod_cast Nat.succ_ne_zero (2*s))
  have dr (i) : pderiv i R = C A₁ * H^s * C (l i) := by
    change pderiv i (cross v U) = _
    rw [hR,pderiv_C_mul,pderiv_pow,der]
    simp [A₁,Nat.cast_ofNat]
    <;> ring
  have dR (i) : pderiv i R = C (v 1)*pderiv i (U 0) - C (v 0)*pderiv i (U 1) := by
    simp only [R,cross,map_sub,pderiv_C_mul]
  have dS (i) : pderiv i S = C (l 0)*pderiv i (U 0) + C (l 1)*pderiv i (U 1) := by
    simp only [S,line,map_add,pderiv_C_mul]
  have det : bracket (U 0) (U 1) = -(C B₁ * H^(2*s) * C t) := by
    rw [D_Cmul,D_pow,dH] at hdet
    simp only [Nat.add_sub_cancel] at hdet
    simp only [B₁,map_mul,map_natCast]
    linear_combination hdet
  have ds : D v S = 0 := by
    have h₀ := dr 0
    have h₁ := dr 1
    rw [dR] at h₀ h₁
    rw [D,dS,dS]
    unfold div at hd
    linear_combination C (l 0)*h₁ - C (l 1)*h₀ + (C (v 0)*C (l 0)+C (v 1)*C (l 1))*hd
  let K := C (l 0)*pderiv 1 S-C (l 1)*pderiv 0 S
  have dk : D v K = 0 := by
    change D v (_ - _) = 0
    have sub (f g : A k) : D v (f-g) = D v f-D v g := by simp [D]; ring
    rw [sub,D_Cmul,D_Cmul,D_diff,D_diff,ds]
    simp
  have jrs : bracket R S = C t * bracket (U 0) (U 1) := by
    simp only [bracket,dR,dS,t,map_add,map_mul]
    ring
  have eqK : C A₁*K = -C (B₁*t^2)*H^s := by
    apply mul_left_cancel₀ (pow_ne_zero s hH)
    rw [det] at jrs
    unfold bracket at jrs
    rw [dr,dr,show 2*s=s+s by omega,pow_add] at jrs
    simp only [K,map_mul,map_pow]
    linear_combination jrs
  have ht : t = 0 := by
    by_contra hnt
    have hh := congrArg (D v) eqK
    change D v (C A₁*K) = D v (-C (B₁*t^2)*H^s) at hh
    rw [← map_neg,D_Cmul,D_Cmul,dk,D_pow,dH, mul_zero] at hh
    have zn : (s : A k) ≠ 0 := by exact_mod_cast hs.ne'
    exact (mul_ne_zero (show C (-(B₁*t^2)) ≠ (0 : A k) by simp [hB,hnt])
      (mul_ne_zero (mul_ne_zero zn (pow_ne_zero _ hH)) (by simpa using hnt))) hh.symm
  rw [ht,map_zero,mul_zero,neg_zero] at det
  have dvr : D v R = 0 := by
    change D v (cross v U) = 0
    rw [hR,D_Cmul,D_pow,dH,ht,map_zero,mul_zero,mul_zero]
  have dx := dR 0
  have dy := dR 1
  rw [D,dx,dy] at dvr
  unfold div at hd
  unfold bracket at det
  have zero0 : pderiv 0 R = 0 := by
    apply sq_eq_zero_iff.mp
    rw [dx]
    linear_combination -(C (v 1))^2*det - pderiv 0 (U 1)*dvr +
      (C (v 1)^2*pderiv 0 (U 0)-C (v 1)*C (v 0)*pderiv 0 (U 1))*hd
  have zero1 : pderiv 1 R = 0 := by
    apply sq_eq_zero_iff.mp
    rw [dy]
    linear_combination -(C (v 0))^2*det + pderiv 1 (U 0)*dvr +
      (C (v 0)^2*pderiv 1 (U 1)-C (v 1)*C (v 0)*pderiv 1 (U 0))*hd
  have hl (i) : l i = 0 := by
    have he := dr i
    have z : pderiv i R = 0 := by fin_cases i <;> assumption
    rw [z] at he
    by_contra hn
    exact (mul_ne_zero (mul_ne_zero (by simpa using hA) (pow_ne_zero _ hH)) (by simpa using hn)) he.symm
  have hz (i) : pderiv i H = 0 := by rw [der,hl,map_zero]
  -- The homogeneous linear polynomial H cannot have both derivatives zero.
  have hEuler := homH.sum_X_mul_pderiv
  simp [Fin.sum_univ_two,hz,hH,eq_comm] at hEuler

private theorem shared (U V : Fin 2 → A k) (m n : ℕ) (hm : 2 ≤ m) (hn : n = 2*m-1)
    (h : ∀ i, (U i).IsHomogeneous m ∧ (V i).IsHomogeneous n)
    (hd : div U = 0) (he : div V + bracket (U 0) (U 1) = 0)
    (hM : mixed U V = 0) (hV : bracket (V 0) (V 1) = 0) :
    ∃ (v : Fin 2 → k) (B E : A k), v ≠ 0 ∧ B.IsHomogeneous m ∧ E.IsHomogeneous n ∧
      (∀ i, U i = C (v i)*B) ∧ (∀ i, V i = C (v i)*E) := by
  classical
  obtain ⟨v,E,hv,homE,hvE⟩ := vector_rank V (by omega : 0 < n) (fun i => (h i).2) hV
  by_cases hz : E = 0
  · have hzero (i) : V i = 0 := by simp [hvE,hz]
    have hU : bracket (U 0) (U 1) = 0 := by simpa [div,hzero] using he
    obtain ⟨u,B,hu,hB,eu⟩ := vector_rank U (by omega : 0 < m) (fun i => (h i).1) hU
    exact ⟨u,B,0,hu,hB,isHomogeneous_zero _ _ _,eu,fun i => by simp [hzero]⟩
  have hR : cross v U = 0 := by
    by_contra nr
    have homR : (cross v U).IsHomogeneous m := ((h 0).1.C_mul _).sub ((h 1).1.C_mul _)
    have hj : bracket (cross v U) E = 0 := by
      unfold mixed bracket at hM
      rw [hvE 0,hvE 1] at hM
      simp only [pderiv_C_mul] at hM
      simp only [bracket,cross,map_sub,pderiv_C_mul]
      linear_combination hM
    obtain ⟨H,a,b,nonzero,hom,ha,hb,hR,hE⟩ := Conjectures.PlanarJacobian.HomogeneousCommonPower
      k _ E m n (by omega) (by omega) nr hz homR homE hj
    have cop : Nat.Coprime m n := by
      have t : n = (m-1)+m := by omega
      rw [t,Nat.coprime_add_self_right]
      exact (Nat.coprime_self_sub_right (by omega : 1 ≤ m)).mpr (Nat.coprime_one_right _)
    simp only [cop.gcd_eq_one,Nat.div_one] at hom hR hE
    let l : Fin 2 → k := fun i => (pderiv i H).coeff 0
    have der (i) : pderiv i H = C (l i) :=
      totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hom.pderiv)
    have det : D v E + bracket (U 0) (U 1) = 0 := by
      simpa only [D,div,hvE,pderiv_C_mul] using he
    rw [hE] at det
    let s := m-1
    have sm : s+1=m := by dsimp [s]; omega
    have sn : 2*s+1=n := by dsimp [s]; omega
    exact obstruction U v l H nonzero hom der a b ha hb s (by dsimp [s]; omega)
      (sm.symm ▸ hR) hd (sn.symm ▸ det)
  obtain ⟨B,homB,eu⟩ := repr_of_cross v hv U (fun i => (h i).1) hR
  exact ⟨v,B,E,hv,homB,homE,eu,hvE⟩

end
end PlanarResonance

open PlanarResonance MvPolynomial JacobianLayers in
theorem Conjectures.PlanarJacobian.TwoLayersResonant : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (m n : ℕ) (U V : Fin 2 → A), 2 ≤ m → m < n → n = 2 * m - 1 →
    (∀ i, (U i).IsHomogeneous m ∧ (V i).IsHomogeneous n) →
    let F : Fin 2 → A := fun i => X i + U i + V i
    J (F 0) (F 1) = 1 →
    let G : Fin 2 → A := fun i => X i - U i - V i
    (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
    (fun i => MvPolynomial.bind₁ G (F i)) = X ∧
      ∃ (v l : Fin 2 → k) (a b : k),
        v ≠ 0 ∧ l ≠ 0 ∧ l 0 * v 0 + l 1 * v 1 = 0 ∧
        let L := MvPolynomial.C (l 0) * X 0 + MvPolynomial.C (l 1) * X 1
        ∀ i, U i + V i = MvPolynomial.C (v i) *
          (MvPolynomial.C a * L ^ m + MvPolynomial.C b * L ^ n)) := by
  classical
  intro k _ _ A X J m n U V hm hmn hn h F hj G
  obtain ⟨hd,he,hmix,hV⟩ := equations m n U V hm hn h hj
  obtain ⟨v,B,E,hv,homB,homE,eu,ev⟩ := shared U V m n hm hn h hd he hmix hV
  have du : D v B = 0 := by simpa only [div,eu,pderiv_C_mul,D] using hd
  have hU : bracket (U 0) (U 1) = 0 := by
    simp only [bracket,eu,pderiv_C_mul]
    ring
  rw [hU,add_zero] at he
  have dv : D v E = 0 := by simpa only [div,ev,pderiv_C_mul,D] using he
  obtain ⟨a,ha⟩ := primitive v hv B (by omega : 0 < m) homB du
  obtain ⟨b,hb⟩ := primitive v hv E (by omega : 0 < n) homE dv
  let H := B+E
  have eF : F = (fun i => MvPolynomial.X i + C (v i)*H) := by
    funext i
    simp [F,X,eu,ev,H,mul_add,add_assoc]
  have eG : G = (fun i => MvPolynomial.X i - C (v i)*H) := by
    funext i
    simp only [G,X,eu,ev,H,mul_add]
    ring
  rw [eF] at hj
  rw [eF,eG]
  obtain ⟨h₁,h₂⟩ := Conjectures.PlanarJacobian.RankOneNonlinearity k v H hj
  refine ⟨h₁,h₂,v,![v 1,-v 0],a,b,hv,?_,?_,?_⟩
  · intro hz
    apply hv
    funext i
    fin_cases i
    · simpa using congrFun hz 1
    · exact congrFun hz 0
  · simp
    ring
  · intro linear i
    rw [eu,ev,ha,hb]
    have hh : linear = L v := by simp [linear,L,X,sub_eq_add_neg]
    rw [hh,mul_add]

