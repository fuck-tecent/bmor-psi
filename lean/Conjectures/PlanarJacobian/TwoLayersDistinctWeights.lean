import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Conjectures.PlanarJacobian.HomogeneousCommonPower
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.MvPolynomial.Monad

namespace W2Distinct
open MvPolynomial

private noncomputable abbrev J {k : Type*} [Field k] (P Q : MvPolynomial (Fin 2) k) :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

private noncomputable abbrev D {k : Type*} [Field k] (U : Fin 2 → MvPolynomial (Fin 2) k) :=
  pderiv 0 (U 0) + pderiv 1 (U 1)

private theorem distinctComponents {k : Type*} [Field k] {m n : ℕ}
    (U V : Fin 2 → MvPolynomial (Fin 2) k) (hm : 2 ≤ m) (hn : m < n)
    (hnr : n ≠ 2 * m - 1)
    (layers : ∀ i, (U i).IsHomogeneous m ∧ (V i).IsHomogeneous n)
    (hF : J (X 0 + U 0 + V 0) (X 1 + U 1 + V 1) = 1) :
    D U = 0 ∧ D V = 0 ∧ J (U 0) (U 1) = 0 ∧ J (V 0) (V 1) = 0 ∧
      J (U 0) (V 1) + J (V 0) (U 1) = 0 := by
  classical
  have hdiv {d : ℕ} {W : Fin 2 → MvPolynomial (Fin 2) k}
      (h : ∀ i, (W i).IsHomogeneous d) : (D W).IsHomogeneous (d - 1) :=
    ((h 0).pderiv (i := 0)).add ((h 1).pderiv (i := 1))
  have hbr {a b : ℕ} {P Q : MvPolynomial (Fin 2) k}
      (hp : P.IsHomogeneous a) (hq : Q.IsHomogeneous b) :
      (J P Q).IsHomogeneous ((a - 1) + (b - 1)) :=
    ((hp.pderiv (i := 0)).mul (hq.pderiv (i := 1))).sub
      ((hp.pderiv (i := 1)).mul (hq.pderiv (i := 0)))
  have hdu := hdiv (fun i => (layers i).1)
  have hdv := hdiv (fun i => (layers i).2)
  have hju := hbr (layers 0).1 (layers 1).1
  have hjv := hbr (layers 0).2 (layers 1).2
  have hmix := (hbr (layers 0).1 (layers 1).2).add
    (show (J (V 0) (U 1)).IsHomogeneous ((m - 1) + (n - 1)) by
      rw [add_comm]; exact hbr (layers 0).2 (layers 1).1)
  have he : D U + D V + J (U 0) (U 1) + J (V 0) (V 1) +
      (J (U 0) (V 1) + J (V 0) (U 1)) = 0 := by
    simp [J, pderiv_X] at hF
    dsimp only [J,D]
    linear_combination hF
  have ht (r : ℕ) := congrArg (homogeneousComponent (σ := Fin 2) (R := k) r) he
  simp only [map_add, map_zero, homogeneousComponent_of_mem hdu, homogeneousComponent_of_mem hdv,
    homogeneousComponent_of_mem hju, homogeneousComponent_of_mem hjv,
    homogeneousComponent_of_mem hmix] at ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa (disch := omega) only [ite_eq_right, ite_true, zero_add, add_zero] using ht (m - 1)
  · simpa (disch := omega) only [ite_eq_right, ite_true, zero_add, add_zero] using ht (n - 1)
  · simpa (disch := omega) only [ite_eq_right, ite_true, zero_add, add_zero] using ht ((m - 1) + (m - 1))
  · simpa (disch := omega) only [ite_eq_right, ite_true, zero_add, add_zero] using ht ((n - 1) + (n - 1))
  · simpa (disch := omega) only [ite_eq_right, ite_true, zero_add, add_zero] using ht ((m - 1) + (n - 1))

end W2Distinct

open MvPolynomial

private theorem w2DistinctClass {k : Type*} [Field k] [CharZero k]
    (U : Fin 2 → MvPolynomial (Fin 2) k) (m : ℕ) (hm : 0 < m)
    (hU : U ≠ 0) (hH : ∀ i, (U i).IsHomogeneous m)
    (hdiv : pderiv 0 (U 0) + pderiv 1 (U 1) = 0)
    (hdet : pderiv 0 (U 0)*pderiv 1 (U 1) - pderiv 1 (U 0)*pderiv 0 (U 1) = 0) :
    ∃ (v : Fin 2 → k) (a : k), v ≠ 0 ∧ a ≠ 0 ∧ ∀ i, U i =
      C (v i)*C a*(C (-(v 1))*X 0+C (v 0)*X 1)^m := by
  classical
  have vec : ∃ (v : Fin 2 → k) (G : MvPolynomial (Fin 2) k),
      v ≠ 0 ∧ G ≠ 0 ∧ G.IsHomogeneous m ∧ ∀ i, U i = C (v i) * G := by
    by_cases h0 : U 0 = 0
    · have hn : U 1 ≠ 0 := fun h1 => hU (by funext i; fin_cases i <;> assumption)
      refine ⟨![0, 1], U 1, ?_, hn, hH 1, ?_⟩
      · intro h
        exact one_ne_zero (congrFun h 1)
      · intro i
        fin_cases i <;> simp [h0]
    by_cases h1 : U 1 = 0
    · refine ⟨![1, 0], U 0, ?_, h0, hH 0, ?_⟩
      · intro h
        exact one_ne_zero (congrFun h 0)
      · intro i
        fin_cases i <;> simp [h1]
    obtain ⟨G, a, b, hG, hGm, ha, hb, e0, e1⟩ :=
      Conjectures.PlanarJacobian.HomogeneousCommonPower k (U 0) (U 1)
        m m hm hm h0 h1 (hH 0) (hH 1) hdet
    simp only [Nat.gcd_self, Nat.div_self hm, pow_one] at e0 e1 hGm
    refine ⟨![a,b], G, fun h => ha (congrFun h 0), hG, hGm, ?_⟩
    intro i
    fin_cases i
    · exact e0
    · exact e1
  obtain ⟨v,G,hv,hG,hGm,hUG⟩ := vec
  let L : MvPolynomial (Fin 2) k := C (-(v 1))*X 0+C (v 0)*X 1
  have d0 : pderiv 0 L = -C (v 1) := by simp [L, pderiv_X]
  have d1 : pderiv 1 L = C (v 0) := by simp [L, pderiv_X]
  have hL : L ≠ 0 := by
    intro hz
    rw [hz, map_zero] at d0 d1
    have z0 : v 0 = 0 := by simpa using d1.symm
    have z1 : v 1 = 0 := by simpa using d0.symm
    exact hv (by funext i; fin_cases i <;> assumption)
  have hLm : L.IsHomogeneous 1 :=
    ((isHomogeneous_X k (0 : Fin 2)).C_mul _).add ((isHomogeneous_X k (1 : Fin 2)).C_mul _)
  have hJ : pderiv 0 G*pderiv 1 L-pderiv 1 G*pderiv 0 L = 0 := by
    rw [hUG 0, hUG 1, pderiv_C_mul, pderiv_C_mul] at hdiv
    rw [d0, d1]
    linear_combination hdiv
  obtain ⟨T,a,b,hT,hTm,ha,hb,eG,eL⟩ :=
    Conjectures.PlanarJacobian.HomogeneousCommonPower k G L m 1 hm (by decide)
      hG hL hGm hLm hJ
  simp only [Nat.gcd_one_right, Nat.div_one, pow_one] at eG eL
  refine ⟨v,a / b^m,hv,div_ne_zero ha (pow_ne_zero _ hb),?_⟩
  intro i
  change U i = C (v i) * C (a / b^m) * L ^ m
  rw [hUG, eG, eL, mul_pow, ← map_pow]
  have hc : a / b^m * b^m = a := div_mul_cancel₀ a (pow_ne_zero _ hb)
  calc
    _ = C (v i) * C ((a / b^m) * b^m) * T^m := by rw [hc]; ring
    _ = _ := by rw [map_mul]; ring

open MvPolynomial

private noncomputable def dm_line {k : Type*} [Field k] (v : Fin 2 → k) :
    MvPolynomial (Fin 2) k := C (-v 1) * X 0 + C (v 0) * X 1

private theorem dm_dx {k : Type*} [Field k] (v : Fin 2 → k) :
    pderiv 0 (dm_line v) = C (-v 1) := by
  simp [dm_line, pderiv_C_mul, pderiv_X, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide]

private theorem dm_dy {k : Type*} [Field k] (v : Fin 2 → k) :
    pderiv 1 (dm_line v) = C (v 0) := by
  simp [dm_line, pderiv_C_mul, pderiv_X, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide]

private theorem dm_line_ne {k : Type*} [Field k] (v : Fin 2 → k) (hv : v ≠ 0) :
    dm_line v ≠ 0 := by
  intro h
  have h₀ := dm_dy v
  have h₁ := dm_dx v
  rw [h, map_zero] at h₀ h₁
  have h₀' := C_eq_zero.mp h₀.symm
  have h₁' := C_eq_zero.mp h₁.symm
  apply hv
  funext i
  fin_cases i
  · exact h₀'
  · simpa using h₁'

private theorem dm_mixed {k : Type*} [Field k] [CharZero k]
    (v w : Fin 2 → k) (a b : k) (m n : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : v ≠ 0) (hw : w ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (h : let U := fun i => C (v i) * (C a * (dm_line v)^m)
         let V := fun i => C (w i) * (C b * (dm_line w)^n)
         pderiv 0 (U 0) * pderiv 1 (V 1) - pderiv 1 (U 0) * pderiv 0 (V 1) +
          (pderiv 0 (V 0) * pderiv 1 (U 1) - pderiv 1 (V 0) * pderiv 0 (U 1)) = 0) :
    v 0 * w 1 = v 1 * w 0 := by
  dsimp only at h
  simp only [pderiv_C_mul, pderiv_pow, dm_dx, dm_dy, map_neg] at h
  have hid : (C (v 0 * w 1 - v 1 * w 0) : MvPolynomial (Fin 2) k) ^ 2 *
       (C a * C b * (m : MvPolynomial (Fin 2) k) * (n : MvPolynomial (Fin 2) k) * (dm_line v)^(m-1) * (dm_line w)^(n-1)) = 0 := by
    rw [map_sub, map_mul, map_mul]
    linear_combination h
  have hnz : (C a * C b * (m : MvPolynomial (Fin 2) k) * (n : MvPolynomial (Fin 2) k) *
       (dm_line v)^(m-1) * (dm_line w)^(n-1)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (C_ne_zero.mpr ha) (C_ne_zero.mpr hb)) (Nat.cast_ne_zero.mpr hm.ne'))
      (Nat.cast_ne_zero.mpr hn.ne')) (pow_ne_zero _ (dm_line_ne v hv)))
      (pow_ne_zero _ (dm_line_ne w hw))
  exact sub_eq_zero.mp (C_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hid).resolve_right hnz)))

open MvPolynomial

private noncomputable def distLine {k : Type*} [Field k] (v : Fin 2 → k) : MvPolynomial (Fin 2) k :=
  C (-v 1) * X 0 + C (v 0) * X 1

private theorem dist_parallel {k : Type*} [Field k] (v w : Fin 2 → k)
    (hv : v ≠ 0) (h : v 0 * w 1 = v 1 * w 0) :
    ∃ t : k, ∀ i, w i = t * v i := by
  by_cases hz : v 0 = 0
  · have hn : v 1 ≠ 0 := by
      intro he
      apply hv
      funext i; fin_cases i <;> simp [hz, he]
    have h0 : w 0 = 0 := by
      rw [hz, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hn
    refine ⟨w 1 / v 1, ?_⟩
    intro i; fin_cases i <;> simp [hz, h0, hn]
  · refine ⟨w 0 / v 0, ?_⟩
    intro i; fin_cases i
    · simp [hz]
    · field_simp
      change w 1 * v 0 = w 0 * v 1
      rw [mul_comm (w 1), h, mul_comm]

private theorem dist_collect {k : Type*} [Field k] (m n : ℕ)
    (U V : Fin 2 → MvPolynomial (Fin 2) k)
    (cu : U ≠ 0 → ∃ (v : Fin 2 → k) (a : k), v ≠ 0 ∧ a ≠ 0 ∧
      ∀ i, U i = C (v i) * C a * distLine v ^ m)
    (cv : V ≠ 0 → ∃ (v : Fin 2 → k) (a : k), v ≠ 0 ∧ a ≠ 0 ∧
      ∀ i, V i = C (v i) * C a * distLine v ^ n)
    (mix : ∀ (v w : Fin 2 → k) (a b : k), v ≠ 0 → w ≠ 0 → a ≠ 0 → b ≠ 0 →
      (∀ i, U i = C (v i) * C a * distLine v ^ m) →
      (∀ i, V i = C (w i) * C b * distLine w ^ n) → v 0 * w 1 = v 1 * w 0) :
    ∃ (v : Fin 2 → k) (a b : k), v ≠ 0 ∧
      ∀ i, U i + V i = C (v i) * (C a * distLine v ^ m + C b * distLine v ^ n) := by
  classical
  by_cases hU : U = 0
  · by_cases hV : V = 0
    · refine ⟨![1,0], 0, 0, ?_, ?_⟩
      · intro h
        simpa using congrFun h 0
      · simp [hU, hV]
    · obtain ⟨v,b,hv,_,hvrep⟩ := cv hV
      refine ⟨v,0,b,hv, fun i => ?_⟩
      simp [hU,hvrep,mul_assoc]
  obtain ⟨v,a,hv,ha,hurep⟩ := cu hU
  by_cases hV : V = 0
  · refine ⟨v,a,0,hv,fun i => ?_⟩
    simp [hV,hurep,mul_assoc]
  obtain ⟨w,b,hw,hb,hwrep⟩ := cv hV
  obtain ⟨t,ht⟩ := dist_parallel v w hv (mix v w a b hv hw ha hb hurep hwrep)
  have hl : distLine w = C t * distLine v := by
    simp only [distLine, ht, map_mul, map_neg]
    ring
  refine ⟨v,a,t*b*t^n,hv,fun i => ?_⟩
  simp only [hurep,hwrep,hl,ht,map_mul,map_pow,mul_pow]
  ring

open MvPolynomial

private theorem dist_inverses {k : Type*} [Field k] (m n : ℕ)
    (U V : Fin 2 → MvPolynomial (Fin 2) k) (v : Fin 2 → k) (a b : k)
    (rep : ∀ i, U i + V i = C (v i) *
      (C a * (C (-v 1)*X 0+C (v 0)*X 1)^m + C b * (C (-v 1)*X 0+C (v 0)*X 1)^n)) :
    let F := fun i => X i + U i + V i
    let G := fun i => X i - U i - V i
    (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X := by
  let L : MvPolynomial (Fin 2) k := C (-v 1)*X 0+C (v 0)*X 1
  let H := C a * L^m + C b * L^n
  have hplus (i) : X i + U i + V i = X i + C (v i)*H := by
    rw [add_assoc, rep]
  have hminus (i) : X i - U i - V i = X i - C (v i)*H := by
    rw [sub_sub, rep]
  have fixed (f : Fin 2 → MvPolynomial (Fin 2) k) (T : MvPolynomial (Fin 2) k)
      (he : ∀ i, f i = X i + C (v i)*T) : bind₁ f H = H := by
    have hl : bind₁ f L = L := by
      simp only [L, map_add, map_mul, bind₁_C_right, bind₁_X_right, he, map_neg]
      ring
    simp only [H, map_add, map_mul, map_pow, bind₁_C_right, hl]
  intro F G
  have hF := fixed F H hplus
  have hG := fixed G (-H) (fun i => by rw [show G i = _ from hminus i]; ring)
  constructor
  · funext i
    change bind₁ F (X i - U i - V i) = X i
    rw [hminus, map_sub, map_mul, bind₁_C_right, bind₁_X_right, hF]
    change X i + U i + V i - _ = _
    rw [hplus, add_sub_cancel_right]
  · funext i
    change bind₁ G (X i + U i + V i) = X i
    rw [hplus, map_add, map_mul, bind₁_C_right, bind₁_X_right, hG]
    change X i - U i - V i + _ = _
    rw [hminus, sub_add_cancel]

theorem Conjectures.PlanarJacobian.TwoLayersDistinctWeights : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (m n : ℕ) (U V : Fin 2 → A), 2 ≤ m → m < n → n ≠ 2 * m - 1 →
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
  intro k _ _
  dsimp only
  intro m n U V hm hn hnr layers hF
  have hm' : 0 < m := by omega
  have hn' : 0 < n := by omega
  obtain ⟨hdu,hdv,hju,hjv,hmix⟩ := W2Distinct.distinctComponents U V hm hn hnr layers hF
  obtain ⟨v,a,b,hv,rep⟩ := dist_collect m n U V
    (fun hu => w2DistinctClass U m hm' hu (fun i => (layers i).1) hdu hju)
    (fun hv => w2DistinctClass V n hn' hv (fun i => (layers i).2) hdv hjv)
    (by
      intro v w a b hv hw ha hb hU hV
      apply dm_mixed v w a b m n ha hb hv hw hm' hn'
      simpa only [W2Distinct.J, hU, hV, distLine, dm_line, mul_assoc] using hmix)
  obtain ⟨h1,h2⟩ := dist_inverses m n U V v a b rep
  refine ⟨h1,h2,v,![-v 1,v 0],a,b,hv,?_,?_,?_⟩
  · intro h
    have h0 : -(v 1) = 0 := congrFun h 0
    have h1 : v 0 = 0 := congrFun h 1
    apply hv
    funext i
    fin_cases i
    · exact h1
    · exact neg_eq_zero.mp h0
  · change -v 1 * v 0 + v 0 * v 1 = 0
    ring
  · exact rep
