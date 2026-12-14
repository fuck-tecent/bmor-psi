import Conjectures.PlanarJacobian.OneHomogeneousComponentClassification
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

namespace RedActiveProof

-- Dependence from zero trace and determinant, top-ace, commit bab2e492.
namespace SumFreeProof

open MvPolynomial

private abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k

variable {k : Type*} [Field k]

private noncomputable def jac (P Q : A k) : A k :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

private theorem degree_drop (P : A k) (i : Fin 2) (hn : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  classical
  have bound (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i P).support) : s.degree < P.totalDegree := by
    rw [mem_support_iff, coeff_pderiv] at hs
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hs))
    change (s + Finsupp.single i 1).degree ≤ P.totalDegree at h
    simpa using h
  obtain ⟨s, hs⟩ := support_nonempty.mpr hn
  exact (Finset.sup_lt_iff (Nat.zero_lt_of_lt (bound s hs))).mpr bound

private theorem zero_of_dvd_diff (P : A k) (i : Fin 2) (h : P ∣ pderiv i P) :
    pderiv i P = 0 := by
  by_contra hn
  exact (degree_drop P i hn).not_ge (totalDegree_le_of_dvd_of_isDomain h hn)

-- Coefficient argument adapted from PlanarJacobian.HomogeneousCommonPower, zhupengshao-star.
private theorem constant_of_partials [CharZero k] (P : A k)
    (hz : ∀ i, pderiv i P = 0) : P = C (constantCoeff P) := by
  classical
  ext s
  by_cases hs : s = 0
  · simp [hs, constantCoeff_eq]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
    change s i ≠ 0 at hi
    have h := coeff_pderiv (i := i) P (s - Finsupp.single i 1)
    rw [hz, Finsupp.sub_add_single_one_cancel hi] at h
    change (0 : k) = _ at h
    have aux (t : ℕ) : (t : k) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
    simp [coeff_C, (mul_eq_zero.mp h.symm).resolve_right (aux _), Ne.symm hs]

private theorem index_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private noncomputable def transport (b a P : A k) : A k :=
  b * pderiv 0 P + a * pderiv 1 P

private theorem drift_zero [CharZero k] (b a c P : A k)
    (hx : pderiv 0 b = c) (hy : pderiv 1 a = c)
    (hbx : pderiv 1 b = 0) (hay : pderiv 0 a = 0)
    (hd : transport b a P = 0) (hP : pderiv 1 P ≠ 0) : c = 0 := by
  by_contra hc
  have dc (i : Fin 2) : pderiv i c = 0 := by
    rcases index_cases i with rfl | rfl
    · rw [← hy, pderiv_comm, hay, map_zero]
    · rw [← hx, pderiv_comm, hbx, map_zero]
  have diff (i : Fin 2) (f : A k) :
      pderiv i (transport b a f) = transport b a (pderiv i f) + c * pderiv i f := by
    unfold transport
    simp only [map_add, pderiv_mul]
    rcases index_cases i with rfl | rfl
    · rw [hx, hay, pderiv_comm 0 1]
      ring
    · rw [hy, hbx, pderiv_comm 1 0]
      ring
  have descend (d : ℕ) (f : A k) (deg : f.totalDegree = d) (n : ℕ) (hn : 0 < n)
      (he : transport b a f + C (n : k) * (c * f) = 0) : f = 0 := by
    induction d using Nat.strong_induction_on generalizing f n with
    | ind d ih =>
      have zero (i : Fin 2) : pderiv i f = 0 := by
        by_contra hi
        have de := congrArg (pderiv i (R := k)) he
        simp only [map_add, diff, pderiv_mul, pderiv_C, dc, zero_mul, zero_add,
          map_zero] at de
        apply hi
        apply ih _ (deg ▸ degree_drop f i hi) _ rfl (n+1) (Nat.succ_pos _)
        simp only [Nat.cast_succ, map_add, map_one]
        linear_combination de
      simpa [transport, zero, hn.ne', hc] using he
  have e := congrArg (pderiv 1 (R := k)) hd
  rw [diff, map_zero] at e
  exact hP (descend _ _ rfl 1 (by decide) (by simpa using e))

private theorem constant_direction [CharZero k] (a b g P Q : A k)
    (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime a b)
    (px : pderiv 0 P = -(g*a)) (py : pderiv 1 P = g*b)
    (qy : pderiv 1 Q = g*a) (qx : b * pderiv 0 Q = -(g*a^2)) :
    (∀ i, pderiv i a = 0) ∧ (∀ i, pderiv i b = 0) := by
  have pe := pderiv_comm 0 1 P
  rw [py, px, pderiv_mul, map_neg, pderiv_mul] at pe
  have qe := congrArg (pderiv 1 (R := k)) qx
  rw [pderiv_mul, pderiv_comm 1 0, qy, pderiv_mul, map_neg, pderiv_mul,
    pderiv_pow] at qe
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at qe
  have burgers : b^2 * pderiv 0 a - a*b*pderiv 0 b + a*b*pderiv 1 a -
      a^2*pderiv 1 b = 0 := by
    apply (mul_left_cancel₀ hg)
    linear_combination b * qe - (pderiv 1 b) * qx - a*b*pe
  have da : a ∣ b * (b * pderiv 0 a) := by
    refine ⟨b*pderiv 0 b-b*pderiv 1 a+a*pderiv 1 b, ?_⟩
    linear_combination burgers
  have db : b ∣ a * (a * pderiv 1 b) := by
    refine ⟨b*pderiv 0 a-a*pderiv 0 b+a*pderiv 1 a, ?_⟩
    linear_combination -burgers
  have ax := zero_of_dvd_diff a 0 (cop.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_left da))
  have byz := zero_of_dvd_diff b 1 (cop.symm.dvd_of_dvd_mul_left (cop.symm.dvd_of_dvd_mul_left db))
  have dxy : pderiv 0 b = pderiv 1 a := by
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    rw [ax, byz] at burgers
    linear_combination -burgers
  have hd : transport b a P = 0 := by
    rw [transport, px, py]
    ring
  have bx := drift_zero b a _ P rfl dxy.symm byz ax hd (py ▸ mul_ne_zero hg hb)
  exact ⟨fun i => by rcases index_cases i with rfl | rfl <;> first | exact ax | exact dxy ▸ bx,
    fun i => by rcases index_cases i with rfl | rfl <;> first | exact bx | exact byz⟩

private theorem dependent [CharZero k] (P Q : A k)
    (pzero : constantCoeff P = 0) (qzero : constantCoeff Q = 0)
    (trace : pderiv 0 P + pderiv 1 Q = 0) (det : jac P Q = 0) :
    ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ C a * P + C b * Q = 0 := by
  classical
  have vanish (R : A k) (h : constantCoeff R = 0)
      (hx : pderiv 0 R = 0) (hy : pderiv 1 R = 0) : R = 0 := by
    simpa [h] using constant_of_partials R (fun i => by
      rcases index_cases i with rfl | rfl <;> assumption)
  unfold jac at det
  have dyQ : pderiv 1 Q = -pderiv 0 P := by linear_combination trace
  by_cases h : pderiv 0 P = 0
  · rw [h, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at det
    rcases det with hy | hx
    · exact ⟨1,0,Or.inl one_ne_zero, by simp [vanish P pzero h hy]⟩
    · exact ⟨0,1,Or.inr one_ne_zero, by simp [vanish Q qzero hx (by simp [dyQ,h])]⟩
  have hy : pderiv 1 P ≠ 0 := by
    intro he
    simp [he, dyQ, h] at det
  let _ := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid (A k)))
  obtain ⟨a,b,hxa,hyb,hu⟩ := extract_gcd (-pderiv 0 P) (pderiv 1 P)
  let g := GCDMonoid.gcd (-pderiv 0 P) (pderiv 1 P)
  change -pderiv 0 P = g * a at hxa
  change pderiv 1 P = g * b at hyb
  have hg : g ≠ 0 := fun he => hy (by simp [hyb, he])
  have hb : b ≠ 0 := fun he => hy (by simp [hyb, he])
  have ha : a ≠ 0 := fun he => h (by simpa [he] using hxa)
  have cop : IsRelPrime a b := fun _ ha' hb' => isUnit_of_dvd_unit (dvd_gcd ha' hb') hu
  have px : pderiv 0 P = -(g*a) := by linear_combination -hxa
  have qy := dyQ.trans hxa
  have qx : b * pderiv 0 Q = -(g*a^2) := by
    apply mul_left_cancel₀ hg
    rw [px,hyb,qy] at det
    linear_combination -det
  obtain ⟨da,db⟩ := constant_direction a b g P Q ha hb hg cop px hyb qy qx
  have ca := constant_of_partials a da
  have cb := constant_of_partials b db
  have diff (i : Fin 2) : pderiv i (a * P - b * Q) = 0 := by
    simp only [map_sub,pderiv_mul,da,db,zero_mul,zero_add]
    rcases index_cases i with rfl | rfl
    · rw [px,qx]
      ring
    · rw [hyb,qy]
      ring
  have rel := constant_of_partials (a*P-b*Q) diff
  simp [map_sub,map_mul,pzero,qzero] at rel
  refine ⟨constantCoeff a, -constantCoeff b, Or.inl (fun he => ha (by simpa [he] using ca)), ?_⟩
  rw [map_neg, ← ca, ← cb]
  linear_combination rel

end SumFreeProof


open MvPolynomial PlaneHomogeneousClass.PlaneCoordinate

private abbrev Plane := MvPolynomial (Fin 2) ℂ
private abbrev Exp := Fin 2 →₀ ℕ

private noncomputable abbrev row (a b : ℂ) (F : Fin 2 → Plane) :=
  C a * F 0 + C b * F 1

private noncomputable abbrev lin (a b c d : ℂ) : Fin 2 → Plane :=
  ![row a b X, row c d X]

-- Linear change of coordinates adapted from FourLayerInverseDirectionCriterion,
-- top-ace, commit cb14a3fc.
private theorem lin_cancel (a b c d : ℂ) (he : a*d-b*c=1) :
    comp (lin a b c d) (lin d (-b) (-c) a) = X := by
  have eq := congrArg (C : ℂ →+* Plane) he
  simp only [map_sub,map_mul,map_one] at eq
  funext i
  fin_cases i
  · simp [comp,lin,row]; linear_combination X 0*eq
  · simp [comp,lin,row]; linear_combination X 1*eq

private theorem lin_det (a b c d : ℂ) (he : a*d-b*c=1) :
    detJ (lin a b c d) = 1 := by
  simpa [detJ,lin,row,pderiv_X,Pi.single_apply] using
    congrArg (C : ℂ →+* Plane) he

private theorem row_inverse (F : Fin 2 → Plane) (hj : detJ F = 1)
    (n : ℕ) (hn : 2 ≤ n) (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hh : (row a b (fun i => F i - X i)).IsHomogeneous n) : Inv F := by
  classical
  obtain ⟨c,d,he⟩ : ∃ c d : ℂ, a*d-b*c=1 := by
    rcases hab with ha | hb
    · exact ⟨0,a⁻¹,by simp [ha]⟩
    · exact ⟨-b⁻¹,0,by simp [hb]⟩
  let S := lin a b c d
  let T := lin d (-b) (-c) a
  have he' : d*a-(-b)*(-c)=1 := by linear_combination he
  have st : comp S T = X := lin_cancel _ _ _ _ he
  have ts : comp T S = X := by simpa [T,S] using lin_cancel _ _ _ _ he'
  let H := bind₁ T (row a b (fun i => F i - X i))
  have ht (i : Fin 2) : (T i).IsHomogeneous 1 := by
    fin_cases i
    · exact ((isHomogeneous_X ℂ 0).C_mul d).add ((isHomogeneous_X ℂ 1).C_mul (-b))
    · exact ((isHomogeneous_X ℂ 0).C_mul (-c)).add ((isHomogeneous_X ℂ 1).C_mul a)
  have hom : H.IsHomogeneous n := by
    simpa only [one_mul,aeval_eq_bind₁] using hh.aeval T ht
  let Q := comp T (comp F S) 1
  have form : comp T (comp F S) = ![X 0 + H,Q] := by
    funext i
    fin_cases i
    · have eq : comp F S 0 = S 0 + row a b (fun i => F i - X i) := by
        simp [comp,S,lin,row]; ring
      change bind₁ T (comp F S 0) = X 0 + H
      rw [eq,map_add]
      exact congrArg (· + H) (congrFun ts 0)
    · rfl
  have jac : detJ (comp T (comp F S)) = 1 := by
    rw [det_comp,det_comp,hj,lin_det _ _ _ _ he,lin_det _ _ _ _ he']
    simp
  rw [form] at jac
  have inv : Inv (comp T (comp F S)) := by
    rw [form]
    by_cases hz : H = 0
    · rw [hz,add_zero] at jac ⊢
      apply tri_inv fix_independent
      simpa [detJ] using (jac ▸ isUnit_one : IsUnit (detJ (![X 0,Q] : Fin 2 → Plane)))
    · have u : IsUnit (detJ (![X 0+H,Q] : Fin 2 → Plane)) := jac ▸ isUnit_one
      exact (Conjectures.PlanarJacobian.OneHomogeneousComponentClassification ℂ n H Q hn hz hom u).2
  have fs := inv_comp (show Inv S from ⟨T,st,ts⟩) inv
  rw [←comp_assoc,st,id_comp] at fs
  have back := inv_comp fs (show Inv T from ⟨S,ts,st⟩)
  rwa [comp_assoc,st,comp_id] at back

private theorem degree_two_vars (e : Exp) : e.degree = e 0 + e 1 := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two]

private theorem low_coeff (F : Fin 2 → Plane)
    (hc : ∀ i, constantCoeff (F i) = 0)
    (hl : ∀ i j, constantCoeff (pderiv j (F i)) = if i = j then 1 else 0)
    (i : Fin 2) (e : Exp) (h : e.degree < 2) : (F i - X i).coeff e = 0 := by
  classical
  by_cases he : e.degree = 0
  · have ez := (Finsupp.degree_eq_zero_iff e).mp he
    subst e
    simpa [← constantCoeff_eq] using congrArg (fun z : ℂ => z - constantCoeff (X i : Plane)) (hc i)
  · have hone : e ∈ Set.range (fun j : Fin 2 => Finsupp.single j (1 : ℕ)) := by
      rw [Finsupp.range_single_one]
      change e.degree = 1
      omega
    obtain ⟨j,rfl⟩ := hone
    have cf := hl i j
    simp [constantCoeff_eq,coeff_pderiv] at cf
    rw [coeff_sub,cf,coeff_X]
    fin_cases i <;> fin_cases j <;> simp [Finsupp.single_eq_single_iff]

private theorem high_coeff (F : Fin 2 → Plane) (i : Fin 2) (e : Exp) (h : 2 ≤ e.degree) :
    (F i-X i).coeff e = (F i).coeff e := by
  classical
  have ne : Finsupp.single i 1 ≠ e := by
    rintro rfl
    simp at h
  simp [coeff_X,ne]

private theorem row_homogeneous (F : Fin 2 → Plane) (n : ℕ) (a b : ℂ)
    (low : ∀ i e, e.degree < 2 → (F i - X i).coeff e = 0)
    (van : ∀ e : Exp, 2 ≤ e.degree → e.degree ≠ n → a*(F 0).coeff e+b*(F 1).coeff e = 0) :
    (row a b (fun i => F i - X i)).IsHomogeneous n := by
  have eq : homogeneousComponent n (row a b (fun i => F i - X i)) =
      row a b (fun i => F i - X i) := by
    ext1 e
    rw [coeff_homogeneousComponent]
    split_ifs with he
    · rfl
    · change 0 = (C a * (F 0 - X 0)).coeff e + (C b * (F 1 - X 1)).coeff e
      rw [coeff_C_mul,coeff_C_mul]
      by_cases h : 2 ≤ e.degree
      · rw [high_coeff F 0 e h,high_coeff F 1 e h]
        exact (van e h he).symm
      · rw [low 0 e (by omega),low 1 e (by omega)]
        simp
  exact eq ▸ homogeneousComponent_isHomogeneous n _


private theorem layer_rank (F : Fin 2 → Plane) (hj : detJ F = 1) (bad : ¬ Inv F)
    (low : ∀ i e, e.degree < 2 → (F i - X i).coeff e = 0) (n : ℕ) (hn : 2 ≤ n) :
    ∃ e f : Exp, 2 ≤ e.degree ∧ 2 ≤ f.degree ∧ e.degree ≠ n ∧ f.degree ≠ n ∧
      (F 0).coeff e * (F 1).coeff f - (F 1).coeff e * (F 0).coeff f ≠ 0 := by
  classical
  by_contra none
  apply bad
  by_cases pivot : ∃ e : Exp, 2 ≤ e.degree ∧ e.degree ≠ n ∧ (F 0).coeff e ≠ 0
  · obtain ⟨e,he,hen,hnz⟩ := pivot
    apply row_inverse F hj n hn ((F 1).coeff e) (-(F 0).coeff e) (Or.inr (neg_ne_zero.mpr hnz))
    apply row_homogeneous F n _ _ low
    intro f hf hfn
    have vanish : (F 0).coeff e * (F 1).coeff f - (F 1).coeff e * (F 0).coeff f = 0 := by
      by_contra h
      exact none ⟨e,f,he,hf,hen,hfn,h⟩
    linear_combination -vanish
  · apply row_inverse F hj n hn 1 0 (Or.inl one_ne_zero)
    apply row_homogeneous F n _ _ low
    intro e he hen
    have z : (F 0).coeff e = 0 := by
      by_contra h
      exact pivot ⟨e,he,hen,h⟩
    simp [z]

private noncomputable abbrev layer (F : Fin 2 → Plane) (s : ℕ) (i : Fin 2) :=
  homogeneousComponent (1+s) (F i)

private noncomputable abbrev bracket (P Q : Plane) :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

private theorem sum_layers (F : Fin 2 → Plane)
    (low : ∀ i e, e.degree < 2 → (F i - X i).coeff e = 0)
    (M : ℕ) (bound : ∀ i, (F i).totalDegree ≤ M) (i : Fin 2) :
    ∑ s ∈ Finset.Icc 1 M, layer F s i = F i - X i := by
  classical
  ext1 e
  rw [coeff_sum]
  by_cases h : 2 ≤ e.degree
  · rw [high_coeff F i e h]
    by_cases hM : e.degree ≤ M
    · have mem : e.degree-1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      rw [Finset.sum_eq_single (e.degree-1)]
      · rw [layer,coeff_homogeneousComponent,ite_eq_left (by omega)]
      · intro s hs ne
        simp [layer,coeff_homogeneousComponent,show e.degree ≠ 1+s by omega]
      · exact fun hfalse => (hfalse mem).elim
    · have z : (F i).coeff e = 0 :=
        coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt (bound i) (lt_of_not_ge hM))
      simp [layer,coeff_homogeneousComponent,z]
  · rw [low i e (by omega)]
    apply Finset.sum_eq_zero
    intro s hs
    have pos := (Finset.mem_Icc.mp hs).1
    simp [layer,coeff_homogeneousComponent,show e.degree ≠ 1+s by omega]

private theorem resonance (F : Fin 2 → Plane)
    (hc : ∀ i, constantCoeff (F i) = 0)
    (hj : detJ F = 1) (bad : ¬ Inv F)
    (low : ∀ i e, e.degree < 2 → (F i - X i).coeff e = 0) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      pderiv 0 (layer F (u+v) 0) + pderiv 1 (layer F (u+v) 1) ≠ 0 ∧
      bracket (layer F u 0) (layer F v 1) ≠ 0 := by
  classical
  let M := max (F 0).totalDegree (F 1).totalDegree
  let S := Finset.Icc 1 M
  let N := fun i => F i - X i
  let t := fun s => pderiv 0 (layer F s 0) + pderiv 1 (layer F s 1)
  let b := fun u v => bracket (layer F u 0) (layer F v 1)
  have pos (s) (hs : s ∈ S) : 0 < s := (Finset.mem_Icc.mp hs).1
  have rep (i) : N i = ∑ s ∈ S, layer F s i := by
    apply (sum_layers F low M _ i).symm
    intro j
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hd (s) (i j : Fin 2) : (pderiv j (layer F s i)).IsHomogeneous s := by
    simpa [layer,Nat.add_comm 1 s] using
      (homogeneousComponent_isHomogeneous (1+s) (F i)).pderiv (i := j)
  have ht (s) : (t s).IsHomogeneous s := (hd s 0 0).add (hd s 1 1)
  have hb (u v) : (b u v).IsHomogeneous (u+v) :=
    ((hd u 0 0).mul (hd v 1 1)).sub ((hd u 0 1).mul (hd v 1 0))
  have traceSum : pderiv 0 (N 0) + pderiv 1 (N 1) = ∑ u ∈ S, t u := by
    simp only [rep,map_sum,t,Finset.sum_add_distrib]
  have detSum : bracket (N 0) (N 1) = ∑ u ∈ S, ∑ v ∈ S, b u v := by
    simp only [rep,b,bracket,map_sum,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_sub_distrib]
  have total : pderiv 0 (N 0) + pderiv 1 (N 1) + bracket (N 0) (N 1) = 0 := by
    dsimp [N,bracket]
    simp [map_sub,pderiv_X]
    unfold detJ at hj
    linear_combination hj
  by_contra none
  have each (s) (hs : s ∈ S) : t s = 0 := by
    by_contra nz
    have kill (u) (hu : u ∈ S) (v) (hv : v ∈ S) : homogeneousComponent s (b u v) = 0 := by
      by_cases he : s = u+v
      · have zero : b u v = 0 := by
          by_contra nonzero
          exact none ⟨u,v,pos u hu,pos v hv,he ▸ nz,nonzero⟩
        rw [zero,map_zero]
      · simp [homogeneousComponent_of_mem (hb u v),he]
    have eqn := total
    rw [traceSum,detSum] at eqn
    have compEq := congrArg (homogeneousComponent (σ := Fin 2) (R := ℂ) s) eqn
    simp only [map_add,map_sum,map_zero] at compEq
    have first : ∑ u ∈ S, homogeneousComponent s (t u) = t s := by
      rw [Finset.sum_eq_single s]
      · exact homogeneousComponent_eq_self (ht s)
      · intro u hu hne
        simp [homogeneousComponent_of_mem (ht u),Ne.symm hne]
      · exact fun hfalse => (hfalse hs).elim
    apply nz
    simpa [first,Finset.sum_congr rfl (fun u hu =>
      Finset.sum_eq_zero (fun v hv => kill u hu v hv))] using compEq
  have trace := traceSum.trans (Finset.sum_eq_zero each)
  have det : bracket (N 0) (N 1) = 0 := by simpa [trace] using total
  have hzero (i) : constantCoeff (N i) = 0 := by simp [N,hc]
  obtain ⟨a,c,hn,rel⟩ := SumFreeProof.dependent (N 0) (N 1) (hzero 0) (hzero 1) trace det
  apply bad (row_inverse F hj 2 (by decide) a c hn _)
  change (C a * N 0 + C c * N 1).IsHomogeneous 2
  rw [rel]
  exact isHomogeneous_zero (Fin 2) ℂ 2

end RedActiveProof

open RedActiveProof in

theorem Conjectures.PlanarJacobian.RedActiveResonanceAndLayerRank : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    ∀ F : Fin 2 → A,
    (∀ i, MvPolynomial.constantCoeff (F i) = 0) →
    (∀ i j, MvPolynomial.constantCoeff (MvPolynomial.pderiv j (F i)) =
      if i = j then 1 else 0) → J (F 0) (F 1) = 1 → ¬ Inv F →
    let H := fun (s : ℕ) (i : Fin 2) => MvPolynomial.homogeneousComponent (1+s) (F i)
    (∀ d : ℕ, 2 ≤ d → ∃ α β : Fin 2 →₀ ℕ,
      2 ≤ α 0 + α 1 ∧ 2 ≤ β 0 + β 1 ∧ α 0 + α 1 ≠ d ∧ β 0 + β 1 ≠ d ∧
      (F 0).coeff α * (F 1).coeff β - (F 1).coeff α * (F 0).coeff β ≠ 0) ∧
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      MvPolynomial.pderiv 0 (H (u+v) 0) + MvPolynomial.pderiv 1 (H (u+v) 1) ≠ 0 ∧
      J (H u 0) (H v 1) ≠ 0)) := by
  classical
  dsimp only
  intro F hc hl hj bad
  have low := low_coeff F hc hl
  constructor
  · intro d hd
    simpa only [degree_two_vars] using layer_rank F hj bad low d hd
  · exact resonance F hc hj bad low
