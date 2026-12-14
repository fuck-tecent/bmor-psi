import Conjectures.PlanarJacobian.TwoLayersDistinctWeights
import Conjectures.PlanarJacobian.TwoLayersResonant
import Conjectures.PlanarJacobian.ThreeLayerEquations
import Conjectures.PlanarJacobian.CoordinateComponent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.PlanarJacobian.HomogeneousCommonPower
import Conjectures.PlanarJacobian.QuadraticComponent


namespace ThreeLayerInverseProof
open MvPolynomial JacobianLayers
variable {k : Type*} [Field k] [CharZero k]

private theorem two (m n : ℕ) (A B : Fin 2 → JacobianLayers.A k)
    (hm : 2 ≤ m) (hn : m < n) (h : ∀ i, (A i).IsHomogeneous m ∧ (B i).IsHomogeneous n)
    (hj : bracket (X 0+A 0+B 0) (X 1+A 1+B 1)=1) :
    PlaneCoordinate.Inv (fun i => X i+A i+B i) := by
  by_cases e : n=2*m-1
  · have hI := Conjectures.PlanarJacobian.TwoLayersResonant k m n A B hm hn e h hj
    exact ⟨_,hI.1,hI.2.1⟩
  · have hI := Conjectures.PlanarJacobian.TwoLayersDistinctWeights k m n A B hm hn e h hj
    exact ⟨_,hI.1,hI.2.1⟩

private theorem missing_layer (r : ℕ) (U V W : Fin 2 → A k) (hr : 0 < r)
    (h : ∀ i, (U i).IsHomogeneous (1+r) ∧ (V i).IsHomogeneous (1+2*r) ∧
      (W i).IsHomogeneous (1+3*r))
    (hj : bracket (X 0+U 0+V 0+W 0) (X 1+U 1+V 1+W 1)=1)
    (hz : U=0 ∨ V=0 ∨ W=0) : PlaneCoordinate.Inv (fun i => X i+U i+V i+W i) := by
  rcases hz with rfl | rfl | rfl
  · simp only [Pi.zero_apply,add_zero] at hj ⊢
    exact two _ _ V W (by omega) (by omega) (fun i => (h i).2) hj
  · simp only [Pi.zero_apply,add_zero] at hj ⊢
    exact two _ _ U W (by omega) (by omega) (fun i => ⟨(h i).1,(h i).2.2⟩) hj
  · simp only [Pi.zero_apply,add_zero] at hj ⊢
    exact two _ _ U V (by omega) (by omega) (fun i => ⟨(h i).1,(h i).2.1⟩) hj

private theorem aligned (v : Fin 2 → k) (P Q R : A k) (U V W : Fin 2 → A k)
    (hu : ∀ i,U i=C (v i)*P) (hv : ∀ i,V i=C (v i)*Q) (hw : ∀ i,W i=C (v i)*R)
    (hj : bracket (X 0+U 0+V 0+W 0) (X 1+U 1+V 1+W 1)=1) :
    PlaneCoordinate.Inv (fun i => X i+U i+V i+W i) := by
  let H := P+Q+R
  have eq : (fun i => X i+U i+V i+W i) = fun i => X i+C (v i)*H := by
    funext i
    simp only [H,hu,hv,hw,mul_add]
    ring
  change PlaneCoordinate.detJ (fun i => X i+U i+V i+W i) = 1 at hj
  rw [eq] at hj ⊢
  have hI := Conjectures.PlanarJacobian.RankOneNonlinearity k v H hj
  exact ⟨_,hI.1,hI.2⟩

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

private theorem leading_reduction (r : ℕ) (hr : 0 < r) (V W : Fin 2 → A k)
    (hV : ∀ i, (V i).IsHomogeneous (1+2*r))
    (hW : ∀ i, (W i).IsHomogeneous (1+3*r))
    (hm : mixed V W=0) (hj : bracket (W 0) (W 1)=0) (nw : W ≠ 0) :
    ∃ (v : Fin 2 → k) (B : A k), v ≠ 0 ∧ B ≠ 0 ∧
      (∀ i, W i=C (v i)*B) ∧
      let T := C (v 1)*V 0-C (v 0)*V 1
      T=0 ∨ ∃ (H : A k) (a b : k), H.IsHomogeneous 1 ∧ H ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
        T=C a*H^(1+2*r) ∧ B=C b*H^(1+3*r) := by
  obtain ⟨v,B,hv,hb,rep⟩ := vector_rank W (by omega) hW hj
  have nz : B ≠ 0 := by
    rintro rfl
    apply nw
    funext i
    simp [rep]
  refine ⟨v,B,hv,nz,rep,?_⟩
  intro T
  by_cases ht : T=0
  · exact Or.inl ht
  right
  have homT : T.IsHomogeneous (1+2*r) := ((hV 0).C_mul _).sub ((hV 1).C_mul _)
  have j : bracket T B = 0 := by
    simp only [mixed,bracket,rep,pderiv_C_mul] at hm
    simp only [bracket,T,map_sub,pderiv_C_mul]
    linear_combination hm
  obtain ⟨H,a,b,nonz,hom,ha,hb',h₁,h₂⟩ := Conjectures.PlanarJacobian.HomogeneousCommonPower
    k T B _ _ (by omega) (by omega) ht nz homT hb j
  have cop : Nat.Coprime (1+2*r) (1+3*r) := by
    rw [show 1+3*r=r+(1+2*r) by omega,Nat.coprime_add_self_right]
    rw [show 1+2*r=(1+r)+r by omega,Nat.coprime_add_self_left,Nat.coprime_add_self_left]
    exact Nat.coprime_one_left _
  simp only [cop.gcd_eq_one,Nat.div_one] at hom h₁ h₂
  exact ⟨H,a,b,hom,nonz,ha,hb',h₁,h₂⟩

end ThreeLayerInverseProof


namespace ThreeAlignedUpper

open MvPolynomial
variable {k : Type*} [Field k] [CharZero k]

private noncomputable def ex (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp] private theorem ex_zero (a b : ℕ) : ex a b 0 = a := by
  simp [ex]

@[simp] private theorem ex_one (a b : ℕ) : ex a b 1 = b := by
  simp [ex]

omit [CharZero k] in
private theorem coeff_euler (P : MvPolynomial (Fin 2) k) (i : Fin 2) (e : Fin 2 →₀ ℕ) :
    (X i * pderiv i P).coeff e = (e i : k) * P.coeff e := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul, coeff_monomial]
    split_ifs with h
    · subst_vars; rfl
    · simp
  | add p q hp hq =>
    simp only [map_add, mul_add, MvPolynomial.coeff_add, hp, hq]

theorem no_product_mate (P : MvPolynomial (Fin 2) k) (d c : k) (m : ℕ)
    (hd : d ≠ 0) (hc : c ≠ 0) (hm : 0 < m) :
    let G : MvPolynomial (Fin 2) k := X 1 + C d * (X 0 * X 1)^m
    pderiv 0 P * pderiv 1 G - pderiv 1 P * pderiv 0 G ≠ C c := by
  classical
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  dsimp only
  intro h
  let D : MvPolynomial (Fin 2) k := X 0 * pderiv 0 P - X 1 * pderiv 1 P
  have form : pderiv 0 P + monomial (ex s s) (d*(s+1)) * D = C c := by
    have hmono : monomial (ex s s) (d*(s+1)) =
        C (d*(s+1)) * ((X 0 * X 1 : MvPolynomial (Fin 2) k)^s) := by
      rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      rw [C_mul_monomial, mul_one]
      rfl
    rw [hmono,map_mul,map_add,map_natCast,map_one]
    simp [pderiv_X] at h
    dsimp [D]
    linear_combination h
  let e (j : ℕ) := ex (j*(s+1)+1) (j*s)
  have nz : ∀ j, P.coeff (e j) ≠ 0 := by
    intro j
    induction j with
    | zero =>
      have h₀ := congrArg (constantCoeff (σ := Fin 2) (R := k)) form
      simp [D] at h₀
      change (pderiv 0 P).coeff 0 = c at h₀
      rw [coeff_pderiv] at h₀
      simpa [e,ex] using h₀.trans_ne hc
    | succ j ih =>
      let t := ex ((j+1)*(s+1)) ((j+1)*s)
      have ht : t = ex s s + e j := by
        ext i
        fin_cases i <;> simp [t,e] <;> ring
      have ht0 : t ≠ 0 := by
        intro hnil
        have := DFunLike.congr_fun hnil (0 : Fin 2)
        simp [t] at this
      have hte : t + Finsupp.single 0 1 = e (j+1) := by
        ext i
        fin_cases i <;> simp [t,e]
      have row := congrArg (fun f : MvPolynomial (Fin 2) k => f.coeff t) form
      change (pderiv 0 P + monomial (ex s s) (d*(s+1)) * D).coeff t = (C c).coeff t at row
      rw [MvPolynomial.coeff_add, coeff_pderiv, hte, coeff_C_of_ne_zero ht0, ht, coeff_monomial_mul] at row
      intro fail
      rw [fail,zero_mul,zero_add] at row
      have dD : D.coeff (e j) = ((j:k)+1)*P.coeff (e j) := by
        simp [D,coeff_euler,e]
        ring
      rw [dD] at row
      exact (mul_ne_zero (mul_ne_zero hd (by exact_mod_cast Nat.succ_ne_zero s))
        (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero j) ih)) row
  have hle := monomial_le_degreeOf (0 : Fin 2) (mem_support_iff.mpr (nz (P.degreeOf 0)))
  simp [e] at hle
  nlinarith

end ThreeAlignedUpper


namespace ThreeAlignedUpper
open MvPolynomial JacobianLayers

theorem upper_common_power {k : Type*} [Field k] [CharZero k]
    (r : ℕ) (hr : 0 < r) (U V W : Fin 2 → A k)
    (h : ∀ i, (U i).IsHomogeneous (1+r) ∧ (V i).IsHomogeneous (1+2*r) ∧
      (W i).IsHomogeneous (1+3*r))
    (hj : bracket (X 0 + U 0 + V 0 + W 0) (X 1 + U 1 + V 1 + W 1) = 1)
    (hv : V 1 = 0) (hw : W 1 = 0) (hnw : W 0 ≠ 0) (hnu : U 1 ≠ 0) :
    ∃ (H : A k) (c : k) (g s : ℕ), H ≠ 0 ∧ c ≠ 0 ∧ H.IsHomogeneous g ∧
      U 1 = C c * H ^ s ∧ ((g = 1 ∧ 2 ≤ s) ∨ (g = 2 ∧ 0 < s)) := by
  have eqs := (Conjectures.PlanarJacobian.ThreeLayerEquations k r U V W hr h).mp hj
  have eq4 : bracket (V 0) (V 1) + mixed U W = 0 := eqs.2.2.2.1
  have J : bracket (U 1) (W 0) = 0 := by
    simp [bracket,mixed,hv,hw] at eq4 ⊢
    linear_combination -eq4
  obtain ⟨H,c,_,hH,hom,hc,_,hq,_⟩ := Conjectures.PlanarJacobian.HomogeneousCommonPower
    k (U 1) (W 0) (1+r) (1+3*r) (by omega) (by omega) hnu hnw (h 1).1 (h 0).2.2 J
  let g := Nat.gcd (1+r) (1+3*r)
  have gd : g ∣ 2 := by
    apply (Nat.dvd_add_iff_right (Nat.gcd_dvd_right (1+r) (1+3*r))).mpr
    rw [show 1+3*r+2 = 3*(1+r) by omega]
    exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gle : g ≤ 2 := Nat.le_of_dvd (by omega) gd
  refine ⟨H,c,g,(1+r)/g,hH,hc,hom,hq,?_⟩
  have pos : 0 < (1+r)/g := Nat.div_gcd_pos_of_pos_left _ (by omega)
  by_cases h₁ : g=1
  · left
    exact ⟨h₁,by rw [h₁,Nat.div_one]; omega⟩
  · right
    exact ⟨by omega,pos⟩

end ThreeAlignedUpper


namespace ThreeLayerLinear
open MvPolynomial JacobianLayers
open PlaneCoordinate (Inv detJ comp)
variable {k : Type*} [Field k]

noncomputable def mix (a b p q : k) (F : Fin 2 → A k) : Fin 2 → A k :=
  ![C b * F 0 - C a * F 1, C p * F 0 + C q * F 1]

theorem frame (v : Fin 2 → k) (hv : v ≠ 0) : ∃ p q : k, v 0*p + v 1*q = 1 := by
  by_cases h : v 0 = 0
  · have hn : v 1 ≠ 0 := by
      intro hz
      apply hv
      funext i
      fin_cases i <;> assumption
    exact ⟨0,(v 1)⁻¹,by simp [hn]⟩
  · exact ⟨(v 0)⁻¹,0,by simp [h]⟩

theorem mix_comp (a b p q : k) (F : Fin 2 → A k) :
    comp F (mix a b p q X) = mix a b p q F := by
  funext i
  fin_cases i <;> simp [comp,mix]

theorem mix_cancel (a b p q : k) (he : a*p+b*q=1) (F : Fin 2 → A k) :
    mix (-a) q (-p) b (mix a b p q F) = F := by
  have e : (C a : A k)*C p+C b*C q=1 := by simpa using congrArg (C : k →+* A k) he
  funext i
  fin_cases i <;> simp [mix] <;> first | linear_combination (F 0)*e | linear_combination (F 1)*e

theorem mix_pair (a b p q : k) (he : a*p+b*q=1) :
    let S := mix a b p q X
    let T := mix (-a) q (-p) b X
    comp S T = X ∧ comp T S = X := by
  dsimp only
  simp only [mix_comp]
  refine ⟨mix_cancel a b p q he X, ?_⟩
  simpa only [neg_neg] using mix_cancel (-a) q (-p) b (by linear_combination he) (X : Fin 2 → A k)

theorem mix_det (a b p q : k) (he : a*p+b*q=1) :
    detJ (mix a b p q X) = 1 := by
  simpa [detJ,mix,mul_comm,add_comm] using congrArg (C : k →+* A k) he

noncomputable def layer (a b p q : k) (U : Fin 2 → A k) : Fin 2 → A k :=
  comp (mix (-a) q (-p) b X) (mix a b p q U)

theorem layer_hom (a b p q : k) (U : Fin 2 → A k) {d : ℕ}
    (h : ∀ i,(U i).IsHomogeneous d) : ∀ i, (layer a b p q U i).IsHomogeneous d := by
  let T := mix (-a) q (-p) b (X : Fin 2 → A k)
  have ht : ∀ i, (T i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact ((isHomogeneous_X k 0).C_mul q).sub ((isHomogeneous_X k 1).C_mul (-a))
    · exact ((isHomogeneous_X k 0).C_mul (-p)).add ((isHomogeneous_X k 1).C_mul b)
  have hs : ∀ i,(mix a b p q U i).IsHomogeneous d := by
    intro i
    fin_cases i
    · exact ((h 0).C_mul b).sub ((h 1).C_mul a)
    · exact ((h 0).C_mul p).add ((h 1).C_mul q)
  intro i
  change (bind₁ T (mix a b p q U i)).IsHomogeneous d
  simpa only [one_mul,aeval_eq_bind₁] using (hs i).aeval T ht

theorem layer_zero (a b p q : k) (U : Fin 2 → A k) (hz : C b*U 0-C a*U 1=0) :
    layer a b p q U 0 = 0 := by
  change (bind₁ _ (C b*U 0-C a*U 1))=0
  simp [hz]

noncomputable def layers (U V W : Fin 2 → A k) : Fin 2 → A k :=
  fun i => X i + U i + V i + W i

theorem conjugate (a b p q : k) (he : a*p+b*q=1) (U V W : Fin 2 → A k) :
    let S := mix a b p q X
    let T := mix (-a) q (-p) b X
    comp (comp T (layers U V W)) S =
      layers (layer a b p q U) (layer a b p q V) (layer a b p q W) := by
  dsimp only
  rw [PlaneCoordinate.comp_assoc,mix_comp]
  let T := mix (-a) q (-p) b (X : Fin 2 → A k)
  have hid := (mix_pair a b p q he).2
  funext i
  have hi := congrFun hid i
  fin_cases i <;> simp [mix,layer,comp,layers] at hi ⊢ <;> linear_combination hi

theorem normalized (a b p q : k) (he : a*p+b*q=1) (U V W : Fin 2 → A k) :
    let F := layers U V W
    let G := layers (layer a b p q U) (layer a b p q V) (layer a b p q W)
    (detJ F=1 → detJ G=1) ∧ (Inv G → Inv F) := by
  dsimp only
  let S := mix a b p q (X : Fin 2 → A k)
  let T := mix (-a) q (-p) b (X : Fin 2 → A k)
  let F := layers U V W
  obtain ⟨hST,hTS⟩ := mix_pair a b p q he
  have hS : Inv S := ⟨T,hST,hTS⟩
  have hT : Inv T := ⟨S,hTS,hST⟩
  have dT := mix_det (-a) q (-p) b (by linear_combination he)
  rw [← conjugate a b p q he]
  constructor
  · intro hj
    rw [PlaneCoordinate.det_comp,PlaneCoordinate.det_comp,mix_det a b p q he,dT,hj]
    simp
  · intro hG
    have h := PlaneCoordinate.inv_comp (PlaneCoordinate.inv_comp hS hG) hT
    change Inv (comp (comp S (comp (comp T F) S)) T) at h
    rwa [PlaneCoordinate.comp_assoc, PlaneCoordinate.comp_assoc (comp T F) S T, hST,
      PlaneCoordinate.comp_id, ← PlaneCoordinate.comp_assoc, hST, PlaneCoordinate.id_comp] at h

theorem quadratic_aligned [CharZero k] (v : Fin 2 → k) (hv : v ≠ 0) (U V W : Fin 2 → A k)
    (hu : ∀ i,(U i).IsHomogeneous 2) (hV : C (v 1)*V 0-C (v 0)*V 1=0)
    (hW : C (v 1)*W 0-C (v 0)*W 1=0) (hj : detJ (layers U V W)=1) :
    Inv (layers U V W) := by
  obtain ⟨p,q,e⟩ := frame v hv
  let L := layer (v 0) (v 1) p q
  let G := layers (L U) (L V) (L W)
  obtain ⟨dt,iv⟩ := normalized _ _ _ _ e U V W
  apply iv
  have d : (G 0).totalDegree ≤ 2 := by
    have v0 : L V 0=0 := layer_zero _ _ _ _ V hV
    have w0 : L W 0=0 := layer_zero _ _ _ _ W hW
    simp only [G,layers,v0,w0,add_zero]
    exact (totalDegree_add _ _).trans (max_le (by simp) ((layer_hom _ _ _ _ U hu 0).totalDegree_le))
  have j : IsUnit (detJ G) := (dt hj) ▸ isUnit_one
  have hg : G = ![G 0,G 1] := by funext i; fin_cases i <;> rfl
  change Inv G
  rw [hg]
  exact Conjectures.PlanarJacobian.QuadraticComponent k (G 0) (G 1) d j

theorem straighten (r : ℕ) (v : Fin 2 → k) (hv : v ≠ 0) (U V W : Fin 2 → A k)
    (h : ∀ i,(U i).IsHomogeneous (1+r) ∧ (V i).IsHomogeneous (1+2*r) ∧
      (W i).IsHomogeneous (1+3*r))
    (hW : C (v 1)*W 0-C (v 0)*W 1=0) (hj : detJ (layers U V W)=1) :
    ∃ U' V' W' : Fin 2 → A k,
      (∀ i,(U' i).IsHomogeneous (1+r) ∧ (V' i).IsHomogeneous (1+2*r) ∧
        (W' i).IsHomogeneous (1+3*r)) ∧
      W' 1=0 ∧ (C (v 1)*V 0-C (v 0)*V 1=0 → V' 1=0) ∧
      detJ (layers U' V' W')=1 ∧ (Inv (layers U' V' W') → Inv (layers U V W)) := by
  obtain ⟨p,q,e⟩ := frame v hv
  let L := layer (-q) p (-(v 1)) (v 0)
  have he : -q * -(v 1)+p*(v 0)=1 := by linear_combination e
  obtain ⟨dt,iv⟩ := normalized _ _ _ _ he U V W
  have zero (R : Fin 2 → A k) (hz : C (v 1)*R 0-C (v 0)*R 1=0) : L R 1=0 := by
    change (bind₁ _ (C (-(v 1))*R 0+C (v 0)*R 1))=0
    have eq : C (-(v 1))*R 0+C (v 0)*R 1=0 := by
      rw [map_neg]
      linear_combination -hz
    rw [eq,map_zero]
  refine ⟨L U,L V,L W,fun i => ⟨?_,?_,?_⟩,zero W hW,zero V,dt hj,iv⟩
  · exact layer_hom _ _ _ _ U (fun j => (h j).1) i
  · exact layer_hom _ _ _ _ V (fun j => (h j).2.1) i
  · exact layer_hom _ _ _ _ W (fun j => (h j).2.2) i

private theorem adapted (v : Fin 2 → k) (hv : v ≠ 0) (H : A k) (hH : H.IsHomogeneous 1)
    (hn : H ≠ 0) : ∃ (p q : k) (j : Fin 2) (c : k),
      v 0*p+v 1*q=1 ∧ c ≠ 0 ∧
      bind₁ (mix (-(v 0)) q (-p) (v 1) X) H=C c*X j := by
  have deriv (i : Fin 2) : pderiv i H = C (constantCoeff (pderiv i H)) := by
    change pderiv i H = C ((pderiv i H).coeff 0)
    apply totalDegree_eq_zero_iff_eq_C.mp
    apply (totalDegree_zero_iff_isHomogeneous _).mpr
    simpa using hH.pderiv (i := i)
  let s := constantCoeff (pderiv 0 H)
  let t := constantCoeff (pderiv 1 H)
  have eH : H=C s*X 0+C t*X 1 := by
    have ee := hH.sum_X_mul_pderiv
    simp only [Fin.sum_univ_two,one_smul] at ee
    rw [deriv 0,deriv 1] at ee
    simpa only [s,t,mul_comm] using ee.symm
  have substL (p q : k) :
      bind₁ (mix (-(v 0)) q (-p) (v 1) X) H=
        C (s*q-t*p)*X 0+C (s*v 0+t*v 1)*X 1 := by
    rw [eH]
    simp [mix]
    ring
  by_cases hd : s*v 0+t*v 1=0
  · obtain ⟨p,q,e⟩ := frame v hv
    refine ⟨p,q,0,s*q-t*p,e,?_,?_⟩
    · intro hz
      have hs : s=0 := by linear_combination -s*e+p*hd+v 1*hz
      have ht : t=0 := by linear_combination -t*e+q*hd-v 0*hz
      exact hn (by rw [eH,hs,ht]; simp)
    · simp [substL,hd]
  · let D := s*v 0+t*v 1
    have hD : D≠0 := hd
    refine ⟨s/D,t/D,1,D,?_,hD,?_⟩
    · field_simp
      dsimp [D]
      ring
    · rw [substL,show s*(t/D)-t*(s/D)=0 by ring]
      simp [D]

theorem straight_powers (r : ℕ) (v : Fin 2 → k) (hv : v ≠ 0) (U V W : Fin 2 → A k)
    (h : ∀ i,(U i).IsHomogeneous (1+r) ∧ (V i).IsHomogeneous (1+2*r) ∧
      (W i).IsHomogeneous (1+3*r))
    (B H : A k) (a b : k) (hh : H.IsHomogeneous 1) (hn : H≠0) (ha : a≠0) (hb : b≠0)
    (hT : C (v 1)*V 0-C (v 0)*V 1=C a*H^(1+2*r))
    (hB : B=C b*H^(1+3*r)) (hw : ∀ i,W i=C (v i)*B)
    (hj : detJ (layers U V W)=1) :
    ∃ (U' V' W' : Fin 2 → A k) (j : Fin 2) (α β : k),
      (∀ i,(U' i).IsHomogeneous (1+r) ∧ (V' i).IsHomogeneous (1+2*r) ∧
        (W' i).IsHomogeneous (1+3*r)) ∧
      α≠0 ∧ β≠0 ∧ W' 0=0 ∧ V' 0=C α*(X j)^(1+2*r) ∧ W' 1=C β*(X j)^(1+3*r) ∧
      detJ (layers U' V' W')=1 := by
  obtain ⟨p,q,j,c,e,hc,ef⟩ := adapted v hv H hh hn
  let L := layer (v 0) (v 1) p q
  let T := mix (-(v 0)) q (-p) (v 1) (X : Fin 2 → A k)
  have w0 : C (v 1)*W 0-C (v 0)*W 1=0 := by rw [hw 0,hw 1]; ring
  have w1 : C p*W 0+C q*W 1=B := by
    have ce : (C (v 0) : A k)*C p + C (v 1)*C q=1 := by
      simpa using congrArg (C : k →+* A k) e
    rw [hw 0,hw 1]
    linear_combination B*ce
  refine ⟨L U,L V,L W,j,a*c^(1+2*r),b*c^(1+3*r),fun i => ⟨?_,?_,?_⟩,
    mul_ne_zero ha (pow_ne_zero _ hc),mul_ne_zero hb (pow_ne_zero _ hc),
    layer_zero _ _ _ _ W w0,?_,?_,(normalized _ _ _ _ e U V W).1 hj⟩
  · exact layer_hom _ _ _ _ U (fun j => (h j).1) i
  · exact layer_hom _ _ _ _ V (fun j => (h j).2.1) i
  · exact layer_hom _ _ _ _ W (fun j => (h j).2.2) i
  · change bind₁ T (C (v 1)*V 0-C (v 0)*V 1)=_
    rw [hT,map_mul,bind₁_C_right,map_pow,show bind₁ T H = _ from ef,mul_pow]
    simp [mul_assoc]
  · change bind₁ T (C p*W 0+C q*W 1)=_
    rw [w1,hB,map_mul,bind₁_C_right,map_pow,show bind₁ T H = _ from ef,mul_pow]
    simp [mul_assoc]

end ThreeLayerLinear


namespace ThreeCoprimeChart
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

private theorem primitive_difference (f g : K[X]) (h : derivative f = derivative g) :
    ∃ c : K, f = g + C c := by
  have he : derivative (f-g) = 0 := by simp [h]
  exact ⟨_,sub_eq_iff_eq_add'.mp (eq_C_of_derivative_eq_zero he)⟩

private theorem higher_derivative_term (p : K[X]) (e : ℕ) (c : K) (z : K[X])
    (hc : c ≠ 0) (hp : p.natDegree ≠ 0)
    (he : p.natDegree < e * p.natDegree + (p.natDegree - 1))
    (hz : z.natDegree ≤ p.natDegree)
    (h : C c * (p^e * derivative p) = z) : False := by
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  have hd := congrArg natDegree h
  rw [natDegree_C_mul hc, natDegree_mul (pow_ne_zero _ hn) (derivative_ne_zero.mpr hp),
    natDegree_pow, natDegree_derivative] at hd
  omega

theorem chart_y (p q w : K[X]) (m k a b : K)
    (hm : m ≠ 0) (hm' : m - 1 ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hr : k - m ≠ 0)
    (one : derivative p + C m*q - X*derivative q = 0)
    (two : C k*w-X*derivative w+C m*(derivative p*q-p*derivative q)=0)
    (three : C b+C k*w*derivative p-C m*p*derivative w-C (a*k)*derivative q=0)
    (four : C (a*k)*derivative w=C b*derivative p) : False := by
  let l := b/(a*k)
  let u := l*(k-m)/(2*(a*k))
  have hak : a*k ≠ 0 := mul_ne_zero ha hk
  have hl : l ≠ 0 := div_ne_zero hb hak
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero hl hr) (mul_ne_zero (by norm_num) hak)
  have hl' : a*k*l=b := by dsimp [l]; field_simp
  have hu' : (a*k)*(2*u)=l*(k-m) := by dsimp [u]; field_simp
  have cnon : C (a*k) ≠ (0 : K[X]) := by simpa using hak
  have dw : derivative w = C l * derivative p := by
    apply mul_left_cancel₀ cnon
    rw [four, ← mul_assoc, ← map_mul, hl']
  obtain ⟨c,hw⟩ := primitive_difference w (C l*p) (by simpa using dw)
  let v := c/a
  have hv' : (a*k)*v=k*c := by dsimp [v]; field_simp
  have dq : derivative q = C l + C (2*u)*p*derivative p + C v*derivative p := by
    apply mul_left_cancel₀ cnon
    rw [dw, hw] at three
    simp only [mul_add, ← mul_assoc, ← map_mul, hl', hu', hv']
    simp only [map_mul,map_sub] at three ⊢
    linear_combination -three
  obtain ⟨d,hq⟩ := primitive_difference q (C l*X+C u*p^2+C v*p) (by
    rw [dq]
    simp [derivative_pow, map_ofNat, map_mul]
    ring)
  have hz : p.natDegree = 0 := by
    by_contra hp
    let z := C (k*l-m*l)*p + C (k*c) + C (m*l-l)*(X*derivative p) + C (m*d)*derivative p
    have hx : (X*derivative p).natDegree ≤ p.natDegree := by
      have h := natDegree_mul_le (p:= (X : K[X])) (q:=derivative p)
      rw [natDegree_X,natDegree_derivative] at h
      omega
    have hder := (natDegree_derivative_le p).trans (Nat.sub_le ..)
    have hzdeg : z.natDegree ≤ p.natDegree := by
      dsimp only [z]
      apply natDegree_add_le_of_degree_le _ ((natDegree_C_mul_le ..).trans hder)
      apply natDegree_add_le_of_degree_le _ ((natDegree_C_mul_le ..).trans hx)
      apply natDegree_add_le_of_degree_le (natDegree_C_mul_le ..)
      rw [natDegree_C]
      exact Nat.zero_le _
    have eq : C (m*u)*(p^2*derivative p) = z := by
      rw [dw,dq,hw,hq] at two
      simp only [z,map_mul,map_sub,map_ofNat] at two ⊢
      linear_combination -two
    exact higher_derivative_term p 2 (m*u) z (mul_ne_zero hm hu) hp (by omega) hzdeg eq
  obtain ⟨e,he⟩ : ∃ e : K, p=C e := ⟨_,eq_C_of_natDegree_eq_zero hz⟩
  rw [he] at hq dq one
  simp only [derivative_C,mul_zero,add_zero] at dq
  rw [dq,hq] at one
  have heq := congrArg (fun f : K[X] => f.coeff 1) one
  simp [mul_add,← map_pow,← map_mul] at heq
  exact (mul_ne_zero hm' hl) (by linear_combination heq)

theorem chart_x (p q w : K[X]) (m k a b : K)
    (hm : m ≠ 0) (hm' : m-1 ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hr : k-m ≠ 0)
    (one : C m*p-X*derivative p+derivative q=0)
    (two : C (a*k)+derivative w+C m*(p*derivative q-derivative p*q)=0)
    (three : C m*p*derivative w-C k*w*derivative p+C (a*k)*derivative q=0)
    (four : C (a*k)*derivative w=C b*derivative p) : False := by
  let l := b/(a*k)
  have hak : a*k ≠ 0 := mul_ne_zero ha hk
  have hl : l ≠ 0 := div_ne_zero hb hak
  have hl' : a*k*l=b := by dsimp [l]; field_simp
  have cnon : C (a*k) ≠ (0 : K[X]) := by simpa using hak
  have dw : derivative w = C l * derivative p := by
    apply mul_left_cancel₀ cnon
    rw [four, ← mul_assoc, ← map_mul, hl']
  obtain ⟨c,hw⟩ := primitive_difference w (C l*p) (by simpa using dw)
  have hp₁ : p.natDegree ≤ 1 := by
    by_contra hlarge
    have hpos : p.natDegree ≠ 0 := by omega
    let z := C (a*k)*(X*derivative p)-C (a*k*m)*p-C (k*c)*derivative p
    have hx : (X*derivative p).natDegree ≤ p.natDegree := by
      have h := natDegree_mul_le (p:= (X : K[X])) (q:=derivative p)
      rw [natDegree_X,natDegree_derivative] at h
      omega
    have hder := (natDegree_derivative_le p).trans (Nat.sub_le ..)
    have hzdeg : z.natDegree ≤ p.natDegree := by
      dsimp only [z]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le ..).trans hder))
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le ..).trans hx) (natDegree_C_mul_le ..))
    have eq : C (l*(k-m))*(p^1*derivative p)=z := by
      rw [dw,hw] at three
      simp only [z,map_mul,map_sub,pow_one] at one three ⊢
      linear_combination -three + C a * C k * one
    exact higher_derivative_term p 1 (l*(k-m)) z (mul_ne_zero hl hr) hpos (by omega) hzdeg eq
  obtain ⟨v,s,hp⟩ := exists_eq_X_add_C_of_natDegree_le_one hp₁
  have pd : derivative p=C v := by rw [hp]; simp
  have qd : derivative q=X*C v-C m*p := by rw [pd] at one; linear_combination one
  have qdd : derivative (derivative q) = C ((1-m)*v) := by
    rw [qd]
    simp [pd,map_sub,map_mul]
    ring
  have htw := congrArg derivative two
  rw [dw,pd] at htw
  simp only [map_zero,map_add,map_sub,derivative_C,derivative_mul,
      mul_zero,zero_mul,add_zero,zero_add,pd,qdd] at htw
  have mul0 : C m * p * C ((1-m)*v) = 0 := by linear_combination htw
  have hv : v = 0 := by
    by_contra hv
    have hn : (1-m)*v ≠ 0 := mul_ne_zero (by intro h; exact hm' (by linear_combination -h)) hv
    have hp' : p ≠ 0 := by
      intro h; rw [h] at pd
      exact hv (C_injective (by simpa using pd.symm : (C v : K[X])=C 0))
    exact (mul_ne_zero (mul_ne_zero (by simpa using hm) hp') (C_ne_zero.mpr hn)) mul0
  rw [hv,map_zero] at pd
  rw [pd,mul_zero] at dw
  rw [pd,dw] at three
  simp only [mul_zero,sub_zero,zero_add] at three
  have dq0 : derivative q = 0 := (mul_eq_zero.mp three).resolve_left cnon
  rw [dq0,dw,pd] at two
  exact cnon (by simpa using two)


private noncomputable def axis (i : Fin 2) : JacobianLayers.A K →+* K[X] :=
  MvPolynomial.eval₂Hom C (fun j => if j = i then X else 1)

private theorem axis_X (i j : Fin 2) : axis (K:=K) i (MvPolynomial.X j) =
    if j=i then X else 1 := MvPolynomial.eval₂Hom_X' .. 

private theorem axis_C (i : Fin 2) (a : K) : axis i (MvPolynomial.C a) = C a :=
  MvPolynomial.eval₂Hom_C .. 

private theorem axis_variable (i : Fin 2) (P : JacobianLayers.A K) :
    axis i (MvPolynomial.pderiv i P) = derivative (axis i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [axis_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp =>
    by_cases he : j=i
    · subst j
      simp [axis_X, hp, MvPolynomial.pderiv_X,derivative_mul]
      <;> ring
    · simp [axis_X, hp, MvPolynomial.pderiv_X, he,Ne.symm he,derivative_mul]

private theorem axis_fixed (i j : Fin 2) (hn : i ≠ j) (P : JacobianLayers.A K) {d : ℕ}
    (hp : P.IsHomogeneous d) :
    axis i (MvPolynomial.pderiv j P) = C (d:K)*axis i P-X*derivative (axis i P) := by
  have e := hp.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, nsmul_eq_mul] at e
  have h := congrArg (axis i) e
  simp only [map_add,map_mul,map_natCast,axis_X] at h
  rw [map_natCast]
  fin_cases i <;> fin_cases j
  · exact (hn rfl).elim
  · change axis 0 (MvPolynomial.pderiv 1 P) = (d:K[X])*axis 0 P-X*derivative (axis 0 P)
    simp [axis_variable] at h
    linear_combination h
  · change axis 1 (MvPolynomial.pderiv 0 P) = (d:K[X])*axis 1 P-X*derivative (axis 1 P)
    simp [axis_variable] at h
    linear_combination h
  · exact (hn rfl).elim

theorem normalized_absurd (r : ℕ) (hr : 0 < r) (j : Fin 2)
    (U V W : Fin 2 → JacobianLayers.A K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (layers : ∀ i, (U i).IsHomogeneous (1+r) ∧ (V i).IsHomogeneous (1+2*r) ∧
      (W i).IsHomogeneous (1+3*r))
    (v0 : V 0 = MvPolynomial.C a*(MvPolynomial.X j)^(1+2*r))
    (w0 : W 0 = 0) (w1 : W 1 = MvPolynomial.C b*(MvPolynomial.X j)^(1+3*r))
    (hj : JacobianLayers.bracket (MvPolynomial.X 0+U 0+V 0+W 0)
      (MvPolynomial.X 1+U 1+V 1+W 1)=1) : False := by
  obtain ⟨one,two,three,four,_,_⟩ :=
    (Conjectures.PlanarJacobian.ThreeLayerEquations K r U V W hr layers).mp hj
  change JacobianLayers.div U = 0 at one
  change JacobianLayers.div V + JacobianLayers.bracket (U 0) (U 1) = 0 at two
  change JacobianLayers.div W + JacobianLayers.mixed U V = 0 at three
  change JacobianLayers.bracket (V 0) (V 1) + JacobianLayers.mixed U W = 0 at four
  let m := 1+r
  let k := 1+2*r
  let n := 1+3*r
  have hm : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [m];omega)
  have hk : (k:K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [k];omega)
  have hn : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [n];omega)
  have hm' : (m:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m≠1 by dsimp [m]; omega))
  have hkm : (k:K)-(m:K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k≠m by dsimp [k,m]; omega))
  have hU (i : Fin 2) : (U i).IsHomogeneous m := (layers i).1
  have hV (i : Fin 2) : (V i).IsHomogeneous k := (layers i).2.1
  have hW (i : Fin 2) : (W i).IsHomogeneous n := (layers i).2.2
  have vals (i : Fin 2) (hij : i ≠ j) :
      axis i (V 0) = C a ∧ axis i (W 0) = 0 ∧ axis i (W 1) = C b := by
    simp [v0,w1,w0,axis_C,axis_X,Ne.symm hij]
  fin_cases j
  · obtain ⟨v,z,w⟩ := vals 1 (by decide)
    have du (t : Fin 2) := axis_fixed 1 0 (by decide) (U t) (hU t)
    have dv (t : Fin 2) := axis_fixed 1 0 (by decide) (V t) (hV t)
    have dw (t : Fin 2) := axis_fixed 1 0 (by decide) (W t) (hW t)
    have e₁ := congrArg (axis 1) one
    have e₂ := congrArg (axis 1) two
    have e₃ := congrArg (axis 1) three
    have e₄ := congrArg (axis 1) four
    simp only [JacobianLayers.div,JacobianLayers.bracket,JacobianLayers.mixed,map_add,map_sub,
      map_mul,map_zero,du,dv,dw,axis_variable,v,z,w,derivative_C,map_natCast] at e₁ e₂ e₃ e₄
    apply chart_x (axis 1 (U 0)) (axis 1 (U 1)) (axis 1 (V 1))
      (m:K) (k:K) a (b*(n:K)) hm hm' hk ha (mul_ne_zero hb hn) hkm
    all_goals simp only [map_mul,map_natCast]
    · linear_combination e₁
    · linear_combination e₂
    · linear_combination e₃
    · linear_combination e₄
  · obtain ⟨v,z,w⟩ := vals 0 (by decide)
    have du (t : Fin 2) := axis_fixed 0 1 (by decide) (U t) (hU t)
    have dv (t : Fin 2) := axis_fixed 0 1 (by decide) (V t) (hV t)
    have dw (t : Fin 2) := axis_fixed 0 1 (by decide) (W t) (hW t)
    have e₁ := congrArg (axis 0) one
    have e₂ := congrArg (axis 0) two
    have e₃ := congrArg (axis 0) three
    have e₄ := congrArg (axis 0) four
    simp only [JacobianLayers.div,JacobianLayers.bracket,JacobianLayers.mixed,map_add,map_sub,
      map_mul,map_zero,du,dv,dw,axis_variable,v,z,w,derivative_C,map_natCast] at e₁ e₂ e₃ e₄
    apply chart_y (axis 0 (U 0)) (axis 0 (U 1)) (axis 0 (V 1))
      (m:K) (k:K) a (b*(n:K)) hm hm' hk ha (mul_ne_zero hb hn) hkm
    all_goals simp only [map_mul,map_natCast]
    · linear_combination e₁
    · linear_combination e₂
    · linear_combination e₃
    · linear_combination -e₄

end ThreeCoprimeChart


namespace ThreePowerCoordinate
open MvPolynomial PlaneCoordinate
variable {k : Type*} [Field k] [CharZero k]

private theorem hom_one (H : A k) (h : H.IsHomogeneous 1) :
    ∃ a b : k, H = C a * X 0 + C b * X 1 := by
  have c (i : Fin 2) : pderiv i H = C (constantCoeff (pderiv i H)) := by
    apply totalDegree_eq_zero_iff_eq_C.mp
    rw [totalDegree_zero_iff_isHomogeneous]
    simpa using h.pderiv (i := i)
  refine ⟨constantCoeff (pderiv 0 H),constantCoeff (pderiv 1 H),?_⟩
  have e := h.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, one_smul] at e
  rw [c 0,c 1] at e
  simpa only [mul_comm] using e.symm

private theorem hom_two (H : A k) (h : H.IsHomogeneous 2) :
    ∃ a b c : k, H = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 := by
  obtain ⟨a,b,e⟩ := hom_one (pderiv 0 H) (by simpa using h.pderiv (i := 0))
  obtain ⟨c,d,f⟩ := hom_one (pderiv 1 H) (by simpa using h.pderiv (i := 1))
  have g := h.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, e,f, nsmul_eq_mul, Nat.cast_ofNat] at g
  refine ⟨a/2,(b+c)/2,d/2,?_⟩
  have htwo : (2 : A k) ≠ 0 := by norm_num
  apply mul_left_cancel₀ htwo
  have dbl (z : k) : (2 : A k)*C (z/2)=C z := by
    rw [show (2 : A k) = C (2:k) from (map_ofNat C 2).symm,←map_mul]
    congr 1
    field_simp
  rw [mul_add,mul_add,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,dbl,dbl,dbl,map_add]
  linear_combination -g

private noncomputable def shift (s : k) : Fin 2 → A k := ![X 0 + C s * X 1, X 1]
private theorem shift_shift (s : k) : comp (shift s) (shift (-s)) = X := by
  funext i
  fin_cases i <;> simp [comp,shift] <;> ring

private theorem via_shift (s : k) (P Q : A k)
    (step : ∀ R : A k, IsUnit (detJ ![R, bind₁ (shift s) Q]) →
      Inv ![R, bind₁ (shift s) Q])
    (hj : IsUnit (detJ ![P,Q])) : Inv ![P,Q] := by
  let F : Fin 2 → A k := ![P,Q]
  have ee : comp (shift s) F = ![bind₁ (shift s) P, bind₁ (shift s) Q] := by
    funext i; fin_cases i <;> rfl
  have u : IsUnit (detJ (comp (shift s) F)) := by
    rw [det_comp, show detJ (shift s) = 1 by simp [detJ,shift,pderiv_X,Pi.single_apply],one_mul]
    exact hj.map _
  have hs : Inv (shift (-s)) :=
    ⟨shift s, by simpa using shift_shift (-s), shift_shift s⟩
  rw [ee] at u
  have hi : Inv (comp (shift s) F) := ee ▸ step _ u
  have hw := inv_comp hs hi
  rwa [←comp_assoc, show comp (shift (-s)) (shift s) = X by simpa using shift_shift (-s),id_comp] at hw

private theorem pure_x (P : A k) (a : k) (m : ℕ)
    (hu : IsUnit (detJ ![P,X 1+C a * X 0^m])) : Inv ![P,X 1+C a * X 0^m] := by
  let Q : A k := X 1+C a * X 0^m
  let S : Fin 2 → A k := ![X 1,X 0]
  have es : comp S S = X := by funext i; fin_cases i <;> simp [S,comp]
  have hs : Inv S := ⟨S,es,es⟩
  have sw (A B : PlaneCoordinate.A k) (hw : Inv ![A,B]) : Inv ![B,A] := by
    have eq : comp ![A,B] S = ![B,A] := by funext i; fin_cases i <;> simp [comp,S]
    exact eq ▸ inv_comp hw hs
  have hq : Inv ![X 0,Q] := by
    refine ⟨![X 0,X 1-C a * X 0^m],?_,?_⟩ <;>
      funext i <;> fin_cases i <;> simp [comp,Q]
  have hneg : detJ ![Q,P] = -detJ ![P,Q] := by simp [detJ]; ring
  exact sw Q P (Conjectures.PlanarJacobian.CoordinateComponent k Q P (X 0)
    (sw _ _ hq) (show IsUnit (detJ ![Q,P]) from hneg ▸ hu.neg))

private noncomputable def axis : A k →ₐ[k] A k := bind₁ ![0,X 1]
private theorem axis_const (P G : A k) (hj : IsUnit (detJ ![P,G]))
    (hz : axis (pderiv 0 G) = 0) :
    eval (![0,0] : Fin 2 → k) (axis (pderiv 1 G)) =
    eval (![0,1] : Fin 2 → k) (axis (pderiv 1 G)) := by
  have hu := hj.map (axis (k := k))
  simp only [detJ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    map_sub,map_mul,hz,mul_zero,sub_zero] at hu
  obtain ⟨c,_,hc⟩ := isUnit_iff_eq_C_of_isReduced.mp (isUnit_of_mul_isUnit_right hu)
  rw [hc]
  simp


private theorem diagonal (P : A k) (a b c : k) (s : ℕ)
    (hj : IsUnit (detJ ![P,X 1+C c*(C a*X 0^2+C b*X 1^2)^(s+1)])) :
    Inv ![P,X 1+C c*(C a*X 0^2+C b*X 1^2)^(s+1)] := by
  by_cases hc : c=0
  · subst c
    simpa using pure_x P 0 1 (by simpa using hj)
  let G : A k := X 1+C c*(C a*X 0^2+C b*X 1^2)^(s+1)
  have hz : axis (pderiv 0 G)=0 := by
    simp [G,axis,pderiv_pow,pderiv_X,Pi.single_apply]
  have ev := axis_const P G hj hz
  simp [G,axis,pderiv_pow,pderiv_X,Pi.single_apply] at ev
  have hb : b=0 := by
    by_contra hb
    have hs : (s : k) + 1 ≠ 0 := by exact_mod_cast s.succ_ne_zero
    have two_eval : eval (![0,1] : Fin 2 → k) ((bind₁ (![0,X 1] : Fin 2 → A k)) 2) = 2 := by
      rw [map_ofNat, map_ofNat]
    simp_all
  subst b
  have e : G = X 1 + C (c*a^(s+1)) * X 0^(2*(s+1)) := by
    simp only [G,map_zero,zero_mul,add_zero,mul_pow,←pow_mul,map_mul,map_pow,mul_assoc]
  change Inv ![P,G]
  rw [e]
  apply pure_x
  rwa [←e]

private theorem y_power (P : A k) (d : k) (s : ℕ) (hd : d ≠ 0)
    (hj : IsUnit (detJ ![P,X 1+C d*X 1^(s+2)])) : False := by
  let G : A k := X 1+C d*X 1^(s+2)
  have hz : axis (pderiv 0 G)=0 := by simp [G,axis,pderiv_pow,pderiv_X,Pi.single_apply]
  have ev := axis_const P G hj hz
  have hs : (s : k)+2 ≠ 0 := by exact_mod_cast (show s+2 ≠ 0 by omega)
  have two_eval : eval (![0,1] : Fin 2 → k) ((bind₁ (![0,X 1] : Fin 2 → A k)) 2) = 2 := by
    rw [map_ofNat,map_ofNat]
  simpa [G,axis,pderiv_pow,pderiv_X,Pi.single_apply,hd,hs,two_eval] using ev

private theorem linear_power (P : A k) (a b c : k) (m : ℕ) (hm : 2 ≤ m)
    (hj : IsUnit (detJ ![P,X 1+C c*(C a*X 0+C b*X 1)^m])) :
    Inv ![P,X 1+C c*(C a*X 0+C b*X 1)^m] := by
  by_cases ha : a=0
  · subst a
    let d := c*b^m
    have e : (C c*((C 0*X 0+C b*X 1) : A k)^m) = C d*X 1^m := by
      simp [d,mul_pow,mul_assoc]
    rw [e] at hj ⊢
    by_cases hd : d=0
    · rw [hd] at hj ⊢
      simpa using pure_x P 0 1 (by simpa using hj)
    obtain ⟨s,rfl⟩ : ∃ s, m=s+2 := ⟨m-2,by omega⟩
    exact (y_power P d s hd hj).elim
  apply via_shift (-b/a) P _ _ hj
  intro R hu
  have e : bind₁ (shift (-b/a)) (X 1+C c*(C a*X 0+C b*X 1)^m) =
      X 1+C (c*a^m)*X 0^m := by
    have eq : C a*(X 0 + C (-b/a)*X 1 : A k)+C b*X 1=C a*X 0 := by
      have h : C a*C (-b/a) = -(C b : A k) := by rw [←map_mul,←map_neg]; congr 1; field_simp
      linear_combination X 1*h
    simp [shift,eq,mul_pow,mul_assoc]
  rw [e] at hu ⊢
  exact pure_x _ _ _ hu


private theorem quadratic_power
    (product_case : ∀ (P : A k) (d : k) (s : ℕ), 0<s → d≠0 →
      IsUnit (detJ ![P, X 1+C d*(X 0*X 1)^s]) → False)
    (P : A k) (a b c d : k) (s : ℕ) (hs : 0<s)
    (hj : IsUnit (detJ ![P,X 1+C d*(C a*X 0^2+C b*X 0*X 1+C c*X 1^2)^s])) :
    Inv ![P,X 1+C d*(C a*X 0^2+C b*X 0*X 1+C c*X 1^2)^s] := by
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      simp only [map_zero,zero_mul,zero_add] at hj ⊢
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      simpa using diagonal P 0 c d n (by simpa using hj)
    apply via_shift (-c/b) P _ _ hj
    intro R hu
    have lc : C b * C (-c/b) = -(C c : A k) := by
      rw [←map_mul,←map_neg]; congr 1; field_simp
    have hq : bind₁ (shift (-c/b)) (C (0:k)*X 0^2+C b*X 0*X 1+C c*X 1^2) =
        C b*(X 0*X 1) := by
      simp [shift]
      linear_combination X 1 ^ 2 * lc
    have e : bind₁ (shift (-c/b)) (X 1+C d*(C (0:k)*X 0^2+C b*X 0*X 1+C c*X 1^2)^s) =
        X 1+C (d*b^s)*(X 0*X 1)^s := by
      simp only [map_add,map_mul,bind₁_X_right,bind₁_C_right,map_pow] at hq ⊢
      change X 1 + C d * _ ^ s = _
      rw [hq]
      simp [mul_pow,mul_assoc]
    rw [e] at hu ⊢
    by_cases hd : d=0
    · subst d
      simpa using pure_x R 0 1 (by simpa using hu)
    exact (product_case R _ s hs (mul_ne_zero hd (pow_ne_zero _ hb)) hu).elim
  let t : k := -b/(2*a)
  apply via_shift t P _ _ hj
  intro R hu
  have lin : 2*a*t+b=0 := by dsimp [t]; field_simp; ring
  have plin := congrArg (C (σ := Fin 2)) lin
  simp only [map_add,map_mul,map_ofNat,map_zero] at plin
  let e : k := a*t^2+b*t+c
  have hq : bind₁ (shift t) (C a*X 0^2+C b*X 0*X 1+C c*X 1^2) =
      C a*X 0^2+C e*X 1^2 := by
    simp [shift,e]
    linear_combination X 0*X 1*plin
  have eq : bind₁ (shift t) (X 1+C d*(C a*X 0^2+C b*X 0*X 1+C c*X 1^2)^s) =
      X 1+C d*(C a*X 0^2+C e*X 1^2)^s := by
    rw [map_add,map_mul,map_pow,bind₁_X_right,bind₁_C_right,hq]
    rfl
  rw [eq] at hu ⊢
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  exact diagonal _ _ _ _ _ hu

end ThreePowerCoordinate


namespace ThreePowerCoordinate
open MvPolynomial PlaneCoordinate
variable {k : Type*} [Field k] [CharZero k]

theorem power_coordinate (P H : A k) (c : k) (g s : ℕ)
    (hh : H.IsHomogeneous g) (hg : (g = 1 ∧ 2 ≤ s) ∨ (g = 2 ∧ 0 < s))
    (hj : IsUnit (detJ ![P,X 1+C c*H^s])) : Inv ![P,X 1+C c*H^s] := by
  rcases hg with ⟨rfl,hs⟩ | ⟨rfl,hs⟩
  · obtain ⟨a,b,rfl⟩ := hom_one H hh
    exact linear_power P a b c s hs hj
  · obtain ⟨a,b,d,rfl⟩ := hom_two H hh
    apply quadratic_power _ P a b d c s hs hj
    intro R u m hm hu hunit
    obtain ⟨z,hz,eq⟩ := isUnit_iff_eq_C_of_isReduced.mp hunit
    exact ThreeAlignedUpper.no_product_mate R u z m hu hz.ne_zero hm eq

end ThreePowerCoordinate

namespace ThreeLayerInverseProof
open MvPolynomial JacobianLayers
open PlaneCoordinate (Inv detJ)
variable {k : Type*} [Field k] [CharZero k]

private theorem normalized_aligned (r : ℕ) (hr : 0<r) (U V W : Fin 2 → A k)
    (h : ∀ i,(U i).IsHomogeneous (1+r) ∧ (V i).IsHomogeneous (1+2*r) ∧
      (W i).IsHomogeneous (1+3*r))
    (hv : V 1=0) (hw : W 1=0) (hj : detJ (ThreeLayerLinear.layers U V W)=1) :
    Inv (ThreeLayerLinear.layers U V W) := by
  by_cases hz : W 0=0
  · apply missing_layer r U V W hr h hj
    exact Or.inr (Or.inr (funext fun i => by fin_cases i <;> assumption))
  let P : A k := X 0+U 0+V 0+W 0
  have eq : ThreeLayerLinear.layers U V W = ![P,X 1+U 1] := by
    funext i; fin_cases i
    · rfl
    · simp [ThreeLayerLinear.layers,hv,hw]
  rw [eq] at hj ⊢
  by_cases hu : U 1=0
  · rw [hu,add_zero] at hj ⊢
    simpa using ThreePowerCoordinate.pure_x P 0 1 (by simpa using (hj ▸ isUnit_one : IsUnit _))
  have orig : detJ (ThreeLayerLinear.layers U V W)=1 := eq ▸ hj
  obtain ⟨H,c,g,s,_,_,hh,ep,either⟩ := ThreeAlignedUpper.upper_common_power r hr U V W h orig hv hw hz hu
  rw [ep] at hj ⊢
  exact ThreePowerCoordinate.power_coordinate P H c g s hh either (hj ▸ isUnit_one)

theorem solve (r : ℕ) (hr : 0<r) (U V W : Fin 2 → A k)
    (h : ∀ i,(U i).IsHomogeneous (1+r) ∧ (V i).IsHomogeneous (1+2*r) ∧
      (W i).IsHomogeneous (1+3*r))
    (hj : detJ (ThreeLayerLinear.layers U V W)=1) : Inv (ThreeLayerLinear.layers U V W) := by
  by_cases nw : W=0
  · exact missing_layer r U V W hr h hj (Or.inr (Or.inr nw))
  have eqs := (Conjectures.PlanarJacobian.ThreeLayerEquations k r U V W hr h).mp hj
  obtain ⟨v,B,hv,_,rep,rest⟩ := leading_reduction r hr V W (fun i => (h i).2.1)
    (fun i => (h i).2.2) eqs.2.2.2.2.1 eqs.2.2.2.2.2 nw
  rcases rest with zero | ⟨H,a,b,hh,hn,ha,hb,eT,eB⟩
  · have hw : C (v 1)*W 0-C (v 0)*W 1=0 := by rw [rep 0,rep 1]; ring
    obtain ⟨U',V',W',prof,hw',hv',hj',liftInv⟩ := ThreeLayerLinear.straighten r v hv U V W h hw hj
    exact liftInv (normalized_aligned r hr U' V' W' prof (hv' zero) hw' hj')
  · obtain ⟨U',V',W',j,α,β,prof,hα,hβ,w0,v0,w1,hj'⟩ :=
      ThreeLayerLinear.straight_powers r v hv U V W h B H a b hh hn ha hb eT eB rep hj
    exact (ThreeCoprimeChart.normalized_absurd r hr j U' V' W' α β hα hβ prof v0 w0 w1 hj').elim

end ThreeLayerInverseProof

theorem Conjectures.PlanarJacobian.ThreeLayerInverse : (by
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
    ∀ (h : ℕ) (U V W : Fin 2 → A), 0 < h →
    (∀ i, (U i).IsHomogeneous (1 + h) ∧ (V i).IsHomogeneous (1 + 2 * h) ∧
      (W i).IsHomogeneous (1 + 3 * h)) →
    let F : Fin 2 → A := fun i => X i + U i + V i + W i
    J (F 0) (F 1) = 1 → Inv F) := by
  intro k _ _
  dsimp only
  intro r U V W hr h hj
  exact ThreeLayerInverseProof.solve r hr U V W h hj
