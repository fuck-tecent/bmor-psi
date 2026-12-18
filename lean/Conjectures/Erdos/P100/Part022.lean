import Conjectures.Erdos.P100.Part021

open MvPolynomial
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_le_two_of_graph_cubic_condition
    (P : MvPolynomial (Fin 3) ℝ) (hP : Prime P) {j k l : Fin 3}
    (hkj : k ≠ j) (hlj : l ≠ j) (hkl : k ≠ l)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {x : Fin 3 → ℝ} (hx : x ∈ U) (h₀ : eval x P = 0)
    (hpivot : ∀ y ∈ U, eval y (pderiv j P) ≠ 0)
    (hA : ∀ y ∈ U, wallHessian P y (pivotTangent P j l y) (pivotTangent P j l y) ≠ 0)
    (hD : ∀ y ∈ U, 0 < (2*wallHessian P y (pivotTangent P j k y) (pivotTangent P j l y))^2 -
      4*wallHessian P y (pivotTangent P j l y) (pivotTangent P j l y) *
        wallHessian P y (pivotTangent P j k y) (pivotTangent P j k y))
    (hc : ∀ y ∈ U, eval y P = 0 → ∀ w,
      eval y (directionalDerivative w P) = 0 → wallHessian P y w w = 0 →
      eval y (directionalDerivative w (directionalDerivative w (directionalDerivative w P))) = 0) :
    P.totalDegree ≤ 2 := by
  obtain ⟨V,W,hfields,hline⟩ :=
    exists_two_contained_graph_fields_of_cubic P hkj hlj hkl hU hpivot hA hD hc
  apply degree_le_two_of_local_double_ruling P hP k hU hx h₀ V W _ _ hline
  · intro y hy
    obtain ⟨hV,hW,hVk,hWk,hVW⟩ := hfields y hy
    exact ⟨hV.continuousAt,hW.continuousAt,hVk,hWk,hVW⟩
  · intro y hy _ hg
    apply hpivot y hy
    let e : Fin 3 → ℝ := Pi.single j 1
    have he := eval_wall_first_derivative P y e
    rw [hg, zero_apply] at he
    simpa [e, directionalDerivative, Pi.single_apply, ite_mul] using he.symm
end Diameter100.AlgebraicGeometry
open MvPolynomial
namespace Diameter100.AlgebraicGeometry
variable {ι : Type*} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fixedDirectionalMap (v : ι → ℝ) :
    MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  ∑ i : ι, v i • (pderiv i).toLinearMap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixedDirectionalMap_apply (v : ι → ℝ) (P : MvPolynomial ι ℝ) :
    fixedDirectionalMap v P = directionalDerivative v P := by
  simp [fixedDirectionalMap, directionalDerivative, Algebra.smul_def]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def contractedPolynomialDerivative :
    List (ι → MvPolynomial ι ℝ) → (MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ)
  | [] => LinearMap.id
  | v :: vs => ∑ i : ι, (LinearMap.mulLeft ℝ (v i)).comp
      ((contractedPolynomialDerivative vs).comp (pderiv i).toLinearMap)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def directionalComposition (vs : List (ι → MvPolynomial ι ℝ))
    (x : ι → ℝ) : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  vs.foldr (fun u A => A.comp (fixedDirectionalMap (fun i => eval x (u i)))) LinearMap.id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directionalComposition_apply (vs : List (ι → MvPolynomial ι ℝ))
    (x : ι → ℝ) (Q : MvPolynomial ι ℝ) :
    directionalComposition vs x Q =
      vs.foldl (fun Q u => directionalDerivative (fun i => eval x (u i)) Q) Q := by
  induction vs generalizing Q with
  | nil => rfl
  | cons u us ih =>
      simp only [directionalComposition, List.foldr_cons, List.foldl_cons,
        LinearMap.comp_apply, fixedDirectionalMap_apply] at *
      exact ih _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_contractedPolynomialDerivative (vs : List (ι → MvPolynomial ι ℝ))
    (x : ι → ℝ) (P : MvPolynomial ι ℝ) :
    eval x (contractedPolynomialDerivative vs P) =
      eval x (vs.foldl (fun Q v => directionalDerivative (fun i => eval x (v i)) Q) P) := by
  induction vs generalizing P with
  | nil => rfl
  | cons v vs ih =>
      simp only [contractedPolynomialDerivative, List.foldl_cons, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, map_sum, map_mul, ih]
      simp_rw [← directionalComposition_apply]
      rw [← fixedDirectionalMap_apply]
      simp only [fixedDirectionalMap, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
        map_smul]
      simp [Algebra.smul_def]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem third_directional_eval_zero_of_restrictLine_zero
    (P : MvPolynomial ι ℝ) (x v : ι → ℝ) (h : restrictLine x v P = 0) :
    eval x (directionalDerivative v (directionalDerivative v (directionalDerivative v P))) = 0 := by
  have next (Q : MvPolynomial ι ℝ) (hz : restrictLine x v Q = 0) :
      restrictLine x v (directionalDerivative v Q) = 0 := by
    rw [← derivative_restrictLine, hz, Polynomial.derivative_zero]
  have h₃ := next _ (next _ (next _ h))
  simpa only [eval_restrictLine, zero_mul, add_zero, Polynomial.eval_zero] using
    congrArg (Polynomial.eval 0) h₃
end Diameter100.AlgebraicGeometry
open MvPolynomial
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contractedPolynomialDerivative_degree
    (vs : List (Fin 3 → MvPolynomial (Fin 3) ℝ)) (P : MvPolynomial (Fin 3) ℝ)
    {D d : ℕ} (hP : P.totalDegree ≤ D)
    (hv : ∀ v ∈ vs, ∀ i, (v i).totalDegree ≤ d) :
    (contractedPolynomialDerivative vs P).totalDegree ≤ D+vs.length*d := by
  induction vs generalizing P with
  | nil => simpa only [contractedPolynomialDerivative, LinearMap.id_apply, List.length_nil,
      zero_mul, add_zero] using hP
  | cons v vs ih =>
      simp only [contractedPolynomialDerivative, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, List.length_cons]
      refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ => ?_)
      have h₁ : (v i).totalDegree ≤ d := hv v (List.mem_cons_self ..) i
      have h₂ : (pderiv i P).totalDegree ≤ D := by
        by_cases hz : pderiv i P = 0
        · simp [hz]
        · exact (degree_pderiv_strict i hz).le.trans hP
      have h₃ := ih (pderiv i P) h₂ (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
      calc
        _ ≤ (v i).totalDegree + (contractedPolynomialDerivative vs (pderiv i P)).totalDegree :=
          totalDegree_mul ..
        _ ≤ d + (D+vs.length*d) := Nat.add_le_add h₁ h₃
        _ = _ := by rw [Nat.succ_mul]; ac_rfl
end Diameter100.AlgebraicGeometry
open MvPolynomial Filter Set
open scoped Topology
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev WallPolynomial := MvPolynomial (Fin 3) ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def polynomialTangent (P : WallPolynomial) (j i : Fin 3) :
    Fin 3 → WallPolynomial :=
  Pi.single i (pderiv j P) - Pi.single j (pderiv i P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polynomialTangent_eval (P : WallPolynomial) (j i : Fin 3)
    (x : Fin 3 → ℝ) (hj : eval x (pderiv j P) ≠ 0) :
    (fun k => eval x (polynomialTangent P j i k)) =
      eval x (pderiv j P) • pivotTangent P j i x := by
  funext k
  simp only [polynomialTangent, pivotTangent, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, Pi.single_apply]
  split <;> split <;> simp [hj, mul_div_cancel₀, mul_comm]
  rw [mul_sub, mul_one, mul_comm (eval x (pderiv j P)), div_mul_cancel₀ _ hj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polynomialTangent_degree (P : WallPolynomial) (i j k : Fin 3) :
    (polynomialTangent P j i k).totalDegree ≤ P.totalDegree := by
  have hn (l : Fin 3) : (pderiv l P).totalDegree ≤ P.totalDegree := by
    by_cases hz : pderiv l P = 0
    · simp [hz]
    · exact (degree_pderiv_strict l hz).le
  unfold polynomialTangent
  rw [Pi.sub_apply]
  refine (totalDegree_sub ..).trans ?_
  simp only [Pi.single_apply]
  split <;> split <;> simp only [max_le_iff] <;> exact
    ⟨by first | exact hn _ | simp, by first | exact hn _ | simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure WallDirectionalCoefficients where
  a : WallPolynomial
  b : WallPolynomial
  c : WallPolynomial
  r : WallPolynomial
  s : WallPolynomial
  t : WallPolynomial
  u : WallPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def wallDirectionalCoefficients (P : WallPolynomial)
    (v w : Fin 3 → WallPolynomial) : WallDirectionalCoefficients where
  a := contractedPolynomialDerivative [v,v] P
  b := contractedPolynomialDerivative [v,w] P + contractedPolynomialDerivative [w,v] P
  c := contractedPolynomialDerivative [w,w] P
  r := contractedPolynomialDerivative [v,v,v] P
  s := contractedPolynomialDerivative [v,v,w] P + contractedPolynomialDerivative [v,w,v] P +
    contractedPolynomialDerivative [w,v,v] P
  t := contractedPolynomialDerivative [v,w,w] P + contractedPolynomialDerivative [w,v,w] P +
    contractedPolynomialDerivative [w,w,v] P
  u := contractedPolynomialDerivative [w,w,w] P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_wall_quadratic_eq (P : WallPolynomial)
    (v w : Fin 3 → WallPolynomial) (x : Fin 3 → ℝ) (s t : ℝ) :
    let D := wallDirectionalCoefficients P v w
    let z := s • (fun i => eval x (v i)) + t • (fun i => eval x (w i))
    binaryQuadratic (eval x D.a) (eval x D.b) (eval x D.c) s t = wallHessian P x z z := by
  simp only [wallDirectionalCoefficients, binaryQuadratic, eval_contractedPolynomialDerivative,
    List.foldl_cons, List.foldl_nil, map_add, ← eval_wall_second_derivative, map_smul,
    (add_apply), smul_apply, smul_eq_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_wall_cubic_eq (P : WallPolynomial)
    (v w : Fin 3 → WallPolynomial) (x : Fin 3 → ℝ) (s t : ℝ) :
    let D := wallDirectionalCoefficients P v w
    let z := s • (fun i => eval x (v i)) + t • (fun i => eval x (w i))
    binaryCubic (eval x D.r) (eval x D.s) (eval x D.t) (eval x D.u) s t =
      fderiv ℝ (wallHessian P) x z z z := by
  simp only [wallDirectionalCoefficients, binaryCubic, eval_contractedPolynomialDerivative,
    List.foldl_cons, List.foldl_nil, map_add, ← eval_wall_third_derivative, map_smul,
    (add_apply), smul_apply, smul_eq_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wallDirectionalCoefficients_degree (P : WallPolynomial)
    (v w : Fin 3 → WallPolynomial)
    (hv : ∀ i, (v i).totalDegree ≤ P.totalDegree)
    (hw : ∀ i, (w i).totalDegree ≤ P.totalDegree) :
    let D := wallDirectionalCoefficients P v w
    let L := 4*P.totalDegree
    D.a.totalDegree ≤ L ∧ D.b.totalDegree ≤ L ∧ D.c.totalDegree ≤ L ∧ D.r.totalDegree ≤ L ∧
      D.s.totalDegree ≤ L ∧ D.t.totalDegree ≤ L ∧ D.u.totalDegree ≤ L := by
  have hc (f : List (Fin 3 → WallPolynomial)) (hflen : f.length ≤ 3)
      (hfin : ∀ z ∈ f, z = v ∨ z = w) :
      (contractedPolynomialDerivative f P).totalDegree ≤ 4*P.totalDegree := by
    refine (contractedPolynomialDerivative_degree f P (d := P.totalDegree) le_rfl
      (fun z hz i => ?_)).trans ?_
    · rcases hfin z hz with rfl|rfl
      · exact hv i
      · exact hw i
    · calc
        _ ≤ P.totalDegree+3*P.totalDegree := Nat.add_le_add_left (Nat.mul_le_mul_right _ hflen) _
        _ = _ := by omega
  have hadd {A B : WallPolynomial} (hA : A.totalDegree ≤ 4*P.totalDegree)
      (hB : B.totalDegree ≤ 4*P.totalDegree) :
      (A+B).totalDegree ≤ 4*P.totalDegree := (totalDegree_add A B).trans (max_le hA hB)
  dsimp only [wallDirectionalCoefficients]
  refine ⟨hc _ (by simp) (by simp), hadd (hc _ (by simp) (by simp)) (hc _ (by simp) (by simp)),
    hc _ (by simp) (by simp), hc _ (by simp) (by simp),
    hadd (hadd (hc _ (by simp) (by simp)) (hc _ (by simp) (by simp))) (hc _ (by simp) (by simp)),
    hadd (hadd (hc _ (by simp) (by simp)) (hc _ (by simp) (by simp))) (hc _ (by simp) (by simp)),
    hc _ (by simp) (by simp)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def wallCubicTests (P : WallPolynomial) (j k l : Fin 3) :
    WallPolynomial × WallPolynomial :=
  let D := wallDirectionalCoefficients P (polynomialTangent P j l) (polynomialTangent P j k)
  (pderiv j P * (D.a*(D.a*D.a*D.t-D.a*D.c*D.r-D.a*D.b*D.s+D.b*D.b*D.r)),
   pderiv j P * (D.a*(D.a*D.a*D.u-D.c*(D.a*D.s-D.b*D.r))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wallCubicTests_eval (P : WallPolynomial) (x : Fin 3 → ℝ) (j k l : Fin 3) :
    let D := wallDirectionalCoefficients P (polynomialTangent P j l) (polynomialTangent P j k)
    eval x (wallCubicTests P j k l).1 =
      eval x (pderiv j P) *
        (eval x D.a*cubicLinearRemainder (eval x D.a) (eval x D.b) (eval x D.c)
          (eval x D.r) (eval x D.s) (eval x D.t)) ∧
    eval x (wallCubicTests P j k l).2 =
      eval x (pderiv j P) *
        (eval x D.a*cubicConstantRemainder (eval x D.a) (eval x D.b) (eval x D.c)
          (eval x D.r) (eval x D.s) (eval x D.u)) := by
  constructor <;> simp only [wallCubicTests, cubicLinearRemainder, cubicConstantRemainder,
    pow_two, map_mul, map_sub, map_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wallCubicTests_degree (P : WallPolynomial) (j k l : Fin 3) :
    (wallCubicTests P j k l).1.totalDegree ≤ 17*P.totalDegree ∧
      (wallCubicTests P j k l).2.totalDegree ≤ 17*P.totalDegree := by
  let D := wallDirectionalCoefficients P (polynomialTangent P j l) (polynomialTangent P j k)
  let L := 4*P.totalDegree
  obtain ⟨ha,hb,hc,hr,hs,ht,hu⟩ := wallDirectionalCoefficients_degree P
    (polynomialTangent P j l) (polynomialTangent P j k)
    (polynomialTangent_degree P l j) (polynomialTangent_degree P k j)
  have hm {A B : WallPolynomial} {d e : ℕ}
      (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ e) :
      (A*B).totalDegree ≤ d+e := (totalDegree_mul ..).trans (Nat.add_le_add hA hB)
  have hsub {A B : WallPolynomial} {d : ℕ}
      (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) :
      (A-B).totalDegree ≤ d := (totalDegree_sub A B).trans (max_le hA hB)
  have hadd {A B : WallPolynomial} {d : ℕ}
      (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) :
      (A+B).totalDegree ≤ d := (totalDegree_add A B).trans (max_le hA hB)
  have hmain : (pderiv j P).totalDegree ≤ P.totalDegree := by
    by_cases hz : pderiv j P = 0
    · simp [hz]
    · exact (degree_pderiv_strict j hz).le
  have h₁ : (D.a*D.a*D.t-D.a*D.c*D.r-D.a*D.b*D.s+D.b*D.b*D.r).totalDegree ≤ L+L+L :=
    hadd (hsub (hsub (hm (hm ha ha) ht) (hm (hm ha hc) hr)) (hm (hm ha hb) hs)) (hm (hm hb hb) hr)
  have h₂ : (D.a*D.a*D.u-D.c*(D.a*D.s-D.b*D.r)).totalDegree ≤ L+L+L :=
    hsub (hm (hm ha ha) hu) (by
      rw [Nat.add_assoc]
      exact hm hc (hsub (hm ha hs) (hm hb hr)))
  have he : P.totalDegree+(L+(L+L+L)) = 17*P.totalDegree := by dsimp only [L]; omega
  exact ⟨(hm hmain (hm ha h₁)).trans_eq he, (hm hmain (hm ha h₂)).trans_eq he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_graph_directions_eq (P : WallPolynomial) (x z : Fin 3 → ℝ)
    {j k l : Fin 3} (hkj : k ≠ j) (hlj : l ≠ j) (hkl : k ≠ l)
    (hp : eval x (pderiv j P) ≠ 0) (hz : eval x (directionalDerivative z P) = 0) :
    z l • (fun i => eval x (polynomialTangent P j l i)) +
      z k • (fun i => eval x (polynomialTangent P j k i)) =
        eval x (pderiv j P) • z := by
  rw [polynomialTangent_eval P j l x hp, polynomialTangent_eval P j k x hp]
  have hx := (pivotTangent_frame P x z hkj hlj hkl hp).mp hz
  calc
    _ = eval x (pderiv j P) • (z k • pivotTangent P j k x + z l • pivotTangent P j l x) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := congrArg (fun w => eval x (pderiv j P) • w) hx.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wallCubicTests_zero_of_two_lines (P : WallPolynomial) (x v w : Fin 3 → ℝ)
    {j k l : Fin 3} (hkj : k ≠ j) (hlj : l ≠ j) (hkl : k ≠ l)
    (hvk : v k = 1) (hwk : w k = 1) (hne : v ≠ w)
    (hv : restrictLine x v P = 0) (hw : restrictLine x w P = 0) :
    eval x (wallCubicTests P j k l).1 = 0 ∧ eval x (wallCubicTests P j k l).2 = 0 := by
  have htests := wallCubicTests_eval P x j k l
  by_cases hp : eval x (pderiv j P) = 0
  · exact ⟨htests.1.trans (by rw [hp, zero_mul]), htests.2.trans (by rw [hp, zero_mul])⟩
  let V := polynomialTangent P j l
  let W := polynomialTangent P j k
  let D := wallDirectionalCoefficients P V W
  have line_zero (z : Fin 3 → ℝ) (hz : restrictLine x z P = 0) (q : ℝ) :
      eval (fun i => x i+q*z i) P = 0 := by
    rw [← eval_restrictLine, hz, Polynomial.eval_zero]
  have derivatives (z : Fin 3 → ℝ) (hz : restrictLine x z P = 0) :
      eval x (directionalDerivative z P) = 0 ∧
      wallHessian P x z z = 0 ∧ fderiv ℝ (wallHessian P) x z z z = 0 := by
    have h := directional_derivatives_of_contained_line x z P (line_zero z hz)
    exact ⟨h.1, (eval_wall_second_derivative P x z z).trans h.2,
      (eval_wall_third_derivative P x z z z).trans (third_directional_eval_zero_of_restrictLine_zero P x z hz)⟩
  have roots (z : Fin 3 → ℝ) (hz : restrictLine x z P = 0) :
      binaryQuadratic (eval x D.a) (eval x D.b) (eval x D.c) (z l) (z k) = 0 ∧
      binaryCubic (eval x D.r) (eval x D.s) (eval x D.t) (eval x D.u) (z l) (z k) = 0 := by
    obtain ⟨h₁,h₂,h₃⟩ := derivatives z hz
    have he := scaled_graph_directions_eq P x z hkj hlj hkl hp h₁
    constructor
    · rw [binary_wall_quadratic_eq P V W, he]
      simp [h₂]
    · rw [binary_wall_cubic_eq P V W, he]
      simp [h₃]
  have hl : v l ≠ w l := by
    intro he
    apply hne
    have h₁ := (pivotTangent_frame P x v hkj hlj hkl hp).mp (derivatives v hv).1
    have h₂ := (pivotTangent_frame P x w hkj hlj hkl hp).mp (derivatives w hw).1
    rw [hvk, he, ← hwk] at h₁
    exact h₁.trans h₂.symm
  have hdet : v l*w k-w l*v k ≠ 0 := by simpa only [hvk, hwk, mul_one, sub_ne_zero] using hl
  obtain ⟨hA,hB⟩ := binary_remainders_of_two_common_roots
    (eval x D.a) (eval x D.b) (eval x D.c) (eval x D.r) (eval x D.s) (eval x D.t) (eval x D.u)
    (v l) (v k) (w l) (w k) hdet (roots v hv).1 (roots w hw).1 (roots v hv).2 (roots w hw).2
  exact ⟨htests.1.trans (by rw [hA, mul_zero]), htests.2.trans (by rw [hB, mul_zero])⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cubic_zero_of_wallCubicTests_zero (P : WallPolynomial) (x z : Fin 3 → ℝ)
    {j k l : Fin 3} (hkj : k ≠ j) (hlj : l ≠ j) (hkl : k ≠ l)
    (hp : eval x (pderiv j P) ≠ 0)
    (hA : wallHessian P x (pivotTangent P j l x) (pivotTangent P j l x) ≠ 0)
    (ht₁ : eval x (wallCubicTests P j k l).1 = 0)
    (ht₂ : eval x (wallCubicTests P j k l).2 = 0)
    (hz : eval x (directionalDerivative z P) = 0) (hq : wallHessian P x z z = 0) :
    eval x (directionalDerivative z (directionalDerivative z (directionalDerivative z P))) = 0 := by
  let V := polynomialTangent P j l
  let W := polynomialTangent P j k
  let D := wallDirectionalCoefficients P V W
  have hag : eval x D.a ≠ 0 := by
    have he : eval x D.a =
        wallHessian P x (fun i => eval x (V i)) (fun i => eval x (V i)) := by
      simp only [D, wallDirectionalCoefficients, eval_contractedPolynomialDerivative,
        List.foldl_cons, List.foldl_nil, ← eval_wall_second_derivative]
    rw [he, show (fun i => eval x (V i)) = _ from polynomialTangent_eval P j l x hp]
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_ne_zero hp (mul_ne_zero hp hA)
  have hh : binaryQuadratic (eval x D.a) (eval x D.b) (eval x D.c) (z l) (z k) = 0 := by
    rw [binary_wall_quadratic_eq P V W, scaled_graph_directions_eq P x z hkj hlj hkl hp hz]
    simp [hq]
  have htests := wallCubicTests_eval P x j k l
  have hl := (mul_eq_zero.mp (htests.1.symm.trans ht₁)).resolve_left hp
  have hr := (mul_eq_zero.mp (htests.2.symm.trans ht₂)).resolve_left hp
  have hC := binary_cubic_zero_of_remainders
    (eval x D.a) (eval x D.b) (eval x D.c) (eval x D.r) (eval x D.s) (eval x D.t) (eval x D.u)
    (z l) (z k) hag hh hl hr
  rw [binary_wall_cubic_eq P V W, scaled_graph_directions_eq P x z hkj hlj hkl hp hz] at hC
  simp only [map_smul, smul_apply, smul_eq_mul] at hC
  rw [← eval_wall_third_derivative]
  have ha := (mul_eq_zero.mp hC).resolve_left hp
  have hb := (mul_eq_zero.mp ha).resolve_left hp
  exact (mul_eq_zero.mp hb).resolve_left hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_regular_graph_pivot (P : WallPolynomial) (x v : Fin 3 → ℝ)
    (k : Fin 3) (hvk : v k = 1) (hv : eval x (directionalDerivative v P) = 0)
    (hreg : ∃ z : Fin 3 → ℝ, eval x (directionalDerivative z P) ≠ 0) :
    ∃ j : Fin 3, k ≠ j ∧ eval x (pderiv j P) ≠ 0 := by
  by_contra! h
  have he (u : Fin 3 → ℝ) :
      eval x (directionalDerivative u P) = u k*eval x (pderiv k P) := by
    simp only [directionalDerivative, map_sum, map_mul, eval_C]
    apply Finset.sum_eq_single k
    · intro i _ hi
      rw [h i hi.symm, mul_zero]
    · simp
  have hk : eval x (pderiv k P) = 0 := by
    rw [he, hvk, one_mul] at hv
    exact hv
  obtain ⟨z,hz⟩ := hreg
  rw [he, hk, mul_zero] at hz
  exact hz rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem all_tests_divisible_forces_flat_at_two_rich (P : WallPolynomial) (hP : Prime P)
    (hdeg : 2 < P.totalDegree) (k : Fin 3)
    (hdiv : ∀ j l, k ≠ j → l ≠ j → k ≠ l →
      P ∣ (wallCubicTests P j k l).1 ∧ P ∣ (wallCubicTests P j k l).2)
    (x v w : Fin 3 → ℝ) (hx : eval x P = 0) (hvk : v k = 1) (hwk : w k = 1) (hne : v ≠ w)
    (hv : restrictLine x v P = 0) (hw : restrictLine x w P = 0)
    (hreg : ∃ z : Fin 3 → ℝ, eval x (directionalDerivative z P) ≠ 0) :
    ∀ z : Fin 3 → ℝ, eval x (directionalDerivative z P) = 0 → hessianAt P x z z = 0 := by
  have hD (a : Fin 3 → ℝ) (ha : restrictLine x a P = 0) :
      eval x (directionalDerivative a P) = 0 ∧ wallHessian P x a a = 0 := by
    have he := directional_derivatives_of_contained_line x a P (fun t => by
      rw [← eval_restrictLine, ha, Polynomial.eval_zero])
    exact ⟨he.1,(eval_wall_second_derivative P x a a).trans he.2⟩
  obtain ⟨j,hkj,hj⟩ := exists_regular_graph_pivot P x v k hvk (hD v hv).1 hreg
  have hthird : ∀ k j : Fin 3, k ≠ j → ∃ l : Fin 3, l ≠ j ∧ k ≠ l := by decide
  obtain ⟨l,hlj,hkl⟩ := hthird k j hkj
  let U := pivotTangent P j k
  let V := pivotTangent P j l
  let A := fun y => wallHessian P y (V y) (V y)
  let B := fun y => 2*wallHessian P y (U y) (V y)
  let C := fun y => wallHessian P y (U y) (U y)
  let Δ := fun y => (B y)^2-4*A y*C y
  have hq (a : Fin 3 → ℝ) (ha : eval x (directionalDerivative a P) = 0) :
      wallHessian P x a a = A x*(a l)^2+B x*(a l)*(a k)+C x*(a k)^2 := by
    have he := (pivotTangent_frame P x a hkj hlj hkl hj).mp ha
    calc
      _ = wallHessian P x (a k • U x+a l • V x) (a k • U x+a l • V x) :=
        congrArg (fun b => wallHessian P x b b) he
      _ = _ := by
        simp only [A, B, C, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          wallHessian_symmetric P x (V x) (U x)]
        ring
  have nv : A x*(v l)^2+B x*(v l)+C x = 0 := by
    simpa only [hvk, mul_one, one_pow] using (hq v (hD v hv).1).symm.trans (hD v hv).2
  have nw : A x*(w l)^2+B x*(w l)+C x = 0 := by
    simpa only [hwk, mul_one, one_pow] using (hq w (hD w hw).1).symm.trans (hD w hw).2
  have hl : v l ≠ w l := by
    intro he
    apply hne
    have hvf := (pivotTangent_frame P x v hkj hlj hkl hj).mp (hD v hv).1
    rw [hvk, he, ← hwk] at hvf
    exact hvf.trans ((pivotTangent_frame P x w hkj hlj hkl hj).mp (hD w hw).1).symm
  rcases null_quadratic_of_two_slopes hl nv nw with hflat|hhyper
  · intro z hz
    have he := hq z hz
    rw [hflat.1, hflat.2.1, hflat.2.2] at he
    have hzero : wallHessian P x z z = 0 := by simpa only [zero_mul, add_zero] using he
    exact (eval_second_directionalDerivative P x z z).symm.trans
      ((eval_wall_second_derivative P x z z).symm.trans hzero)
  · let Ω := {y | eval y (pderiv j P) ≠ 0 ∧ A y ≠ 0 ∧ 0 < Δ y}
    have hop : IsOpen Ω := isOpen_iff_mem_nhds.2 fun y hy => by
      have hy' : eval y (pderiv j P) ≠ 0 ∧ A y ≠ 0 ∧ 0 < Δ y := hy
      have hu := contDiffAt_pivotTangent P j k y hy'.1
      have hv := contDiffAt_pivotTangent P j l y hy'.1
      have hH := (contDiff_wall_hessian (n := 1) P).contDiffAt (x := y)
      have ha : ContDiffAt ℝ 1 A y := (hH.clm_apply hv).clm_apply hv
      have hb : ContDiffAt ℝ 1 B y := contDiffAt_const.mul ((hH.clm_apply hu).clm_apply hv)
      have hc : ContDiffAt ℝ 1 C y := (hH.clm_apply hu).clm_apply hu
      have hΔ : ContDiffAt ℝ 1 Δ y := (hb.pow 2).sub ((contDiffAt_const.mul ha).mul hc)
      have H₁ : ∀ᶠ z in 𝓝 y, eval z (pderiv j P) ≠ 0 :=
        (contDiff_wall_eval (n := 1) (pderiv j P)).continuous.continuousAt.eventually
          (isClosed_singleton.isOpen_compl.mem_nhds hy'.1)
      have H₂ : ∀ᶠ z in 𝓝 y, A z ≠ 0 :=
        ha.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds hy'.2.1)
      have H₃ : ∀ᶠ z in 𝓝 y, 0 < Δ z :=
        hΔ.continuousAt.eventually (Ioi_mem_nhds hy'.2.2)
      exact H₁.and (H₂.and H₃)
    have hΩ : x ∈ Ω := ⟨hj,hhyper.1,hhyper.2⟩
    have hT : P.totalDegree ≤ 2 := by
      apply degree_le_two_of_graph_cubic_condition P hP hkj hlj hkl hop hΩ hx
        (fun y hy => hy.1) (fun y hy => hy.2.1) (fun y hy => hy.2.2)
      intro y hy hz a ha hqa
      obtain ⟨⟨Q,hQ⟩,⟨R,hR⟩⟩ := hdiv j l hkj hlj hkl
      exact cubic_zero_of_wallCubicTests_zero P y a hkj hlj hkl hy.1 hy.2.1
        (by rw [hQ, map_mul, hz, zero_mul]) (by rw [hR, map_mul, hz, zero_mul]) ha hqa
    omega
end Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_rich_surface_test (P : WallPolynomial) (hP : Prime P) (hd : 2 < P.totalDegree)
    (k : Fin 3) :
    ∃ Q : WallPolynomial, Q.totalDegree ≤ 17*P.totalDegree ∧ ¬ P ∣ Q ∧
      ∀ x v w : Fin 3 → ℝ, eval x P = 0 → v k = 1 → w k = 1 → v ≠ w →
        restrictLine x v P = 0 → restrictLine x w P = 0 → eval x Q = 0 := by
  by_cases htest : ∃ j l : Fin 3, k ≠ j ∧ l ≠ j ∧ k ≠ l ∧
    (¬ P ∣ (wallCubicTests P j k l).1 ∨ ¬ P ∣ (wallCubicTests P j k l).2)
  · obtain ⟨j,l,hkj,hlj,hkl,h⟩ := htest
    rcases h with h₁|h₂
    · exact ⟨(wallCubicTests P j k l).1, (wallCubicTests_degree P j k l).1, h₁,
        fun x v w _ hvk hwk hne hv hw =>
          (wallCubicTests_zero_of_two_lines P x v w hkj hlj hkl hvk hwk hne hv hw).1⟩
    · exact ⟨(wallCubicTests P j k l).2, (wallCubicTests_degree P j k l).2, h₂,
        fun x v w _ hvk hwk hne hv hw =>
          (wallCubicTests_zero_of_two_lines P x v w hkj hlj hkl hvk hwk hne hv hw).2⟩
  have hdiv (j l : Fin 3) (hkj : k ≠ j) (hlj : l ≠ j) (hkl : k ≠ l) :
      P ∣ (wallCubicTests P j k l).1 ∧ P ∣ (wallCubicTests P j k l).2 := by
    constructor
    · by_contra h
      exact htest ⟨j,l,hkj,hlj,hkl,Or.inl h⟩
    · by_contra h
      exact htest ⟨j,l,hkj,hlj,hkl,Or.inr h⟩
  by_cases hreg : ∃ x u : Fin 3 → ℝ, eval x P = 0 ∧ eval x (directionalDerivative u P) ≠ 0
  · obtain ⟨x₀,u₀,hx₀,hu₀⟩ := hreg
    obtain ⟨v₀,hv₀,hU⟩ := exists_noncontained_tangent P hP (by omega) x₀ u₀ hu₀
    refine ⟨directionalFlatTest P v₀ u₀, (directionalFlatTest_totalDegree P v₀ u₀).trans (by omega),
      not_dvd_directionalFlatTest P x₀ v₀ u₀ hU hx₀ hv₀ hu₀,?_⟩
    intro x v w hx hvk hwk hne hv hw
    by_cases hregular : ∃ u : Fin 3 → ℝ, eval x (directionalDerivative u P) ≠ 0
    · exact directionalFlatTest_eval_zero P x v₀ u₀
        (all_tests_divisible_forces_flat_at_two_rich P hP hd k hdiv x v w hx hvk hwk hne hv hw hregular)
    · push Not at hregular
      simp only [directionalFlatTest,map_add,map_sub,map_mul,hregular,zero_mul,sub_zero,add_zero]
  · obtain ⟨j,hj⟩ := exists_pderiv_ne_zero hP
    have hdeg := degree_pderiv_strict j hj
    have hn : ¬ P ∣ pderiv j P := by
      rintro ⟨q,hq⟩
      have hq₀ : q ≠ 0 := fun h => hj (by rw [hq,h,mul_zero])
      rw [hq,totalDegree_mul_of_isDomain hP.ne_zero hq₀] at hdeg
      omega
    refine ⟨pderiv j P,by omega,hn,?_⟩
    intro x _ _ hx _ _ _ _ _
    by_contra h
    apply hreg
    refine ⟨x,Pi.single j 1,hx,?_⟩
    rw [eval_directionalDerivative]
    simpa [Pi.single_apply,ite_mul,Pi.zero_apply] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exceptional_graph_lines_on_two_rich_wall {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ)
    (ha : ∀ i ∈ F, a i k = 0) (hb : ∀ i ∈ F, b i k = 1)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    (P : WallPolynomial) (hP : Prime P) (hd : 2 < P.totalDegree)
    (hzero : ∀ i ∈ F, ∀ t, eval (fun j => a i j+t*b i j) P = 0)
    (S : Finset (Fin 3 → ℝ))
    (hrich : ∀ x ∈ S, 2 ≤ (F.filter fun i => (fun j => a i j+x k*b i j)=x).card) :
    ∃ E ⊆ F, E.card ≤ 17*P.totalDegree^2 ∧
      ∀ i ∈ F \ E, (S.filter fun x => (fun j => a i j+x k*b i j)=x).card ≤ 17*P.totalDegree := by
  classical
  obtain ⟨Q,hQ,hPQ,htest⟩ := two_rich_surface_test P hP hd k
  let p := fun i t j => a i j+t*b i j
  have hz (x : Fin 3 → ℝ) (hx : x ∈ S) : eval x Q = 0 := by
    let T := F.filter fun i => p i (x k) = x
    obtain ⟨i,j,hi,hj,hne⟩ := Finset.one_lt_card_iff.mp (hrich x hx : 1 < T.card)
    obtain ⟨hiF,hiX⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjF,hjX⟩ := Finset.mem_filter.mp hj
    have hbne : b i ≠ b j := by
      intro h
      apply hne
      refine hinj hiF hjF (Prod.ext ?_ h)
      funext r
      have he := congrFun (hiX.trans hjX.symm) r
      change a i r+x k*b i r = a j r+x k*b j r at he
      rw [h] at he
      exact add_right_cancel he
    have hshift (r : ι) (hr : r ∈ F) (hrx : p r (x k) = x) :
        restrictLine x (b r) P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_univ.mono fun t _ => ?_
      change (restrictLine x (b r) P).eval t = 0
      rw [eval_restrictLine]
      have he : (fun j => x j+t*b r j) = p r (x k+t) := by
        funext j
        have hj := congrFun hrx j
        change a r j+x k*b r j = x j at hj
        change x j+t*b r j = a r j+(x k+t)*b r j
        rw [← hj]
        ring
      rw [he]
      exact hzero r hr (x k+t)
    exact htest x (b i) (b j) ((congrArg (fun y => eval y P) hiX).symm.trans (hzero i hiF (x k)))
      (hb i hiF) (hb j hjF) hbne (hshift i hiF hiX) (hshift j hjF hjX)
  let E := F.filter fun i => ∀ t : ℝ, eval (p i t) Q = 0
  have hEF : E ⊆ F := Finset.filter_subset ..
  have hEc := common_graph_line_count k (fun i : E => a i) (fun i : E => b i)
    (fun i => ha i (hEF i.2)) (fun i => hb i (hEF i.2))
    (fun i j h => Subtype.ext (hinj (hEF i.2) (hEF j.2) h)) P Q hP hPQ (fun i t => by
      change eval (p i t) P = 0 ∧ eval (p i t) Q = 0
      exact ⟨hzero i (hEF i.2) t,(Finset.mem_filter.mp i.2).2 t⟩)
  rw [Fintype.card_coe] at hEc
  refine ⟨E,hEF,hEc.trans ((Nat.mul_le_mul_left _ hQ).trans_eq (by ring)),?_⟩
  intro i hi
  obtain ⟨hiF,hiE⟩ := Finset.mem_sdiff.mp hi
  rcases OMA.line_wall_dichotomy Q (a i) (b i) with hall|hbound
  · exact (hiE (Finset.mem_filter.mpr ⟨hiF,hall⟩)).elim
  · let Z := S.filter fun x => p i (x k) = x
    have hin : Set.InjOn (fun x : Fin 3 → ℝ => x k) (Z : Set (Fin 3 → ℝ)) := by
      intro x hx y hy he
      calc
        x = p i (x k) := ((Finset.mem_filter.mp hx).2).symm
        _ = p i (y k) := congrArg (p i) he
        _ = y := (Finset.mem_filter.mp hy).2
    change Z.card ≤ _
    rw [← Finset.card_image_of_injOn hin]
    refine (hbound _ (fun t ht => ?_)).trans hQ
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hxS,hxI⟩ := Finset.mem_filter.mp hx
    exact (congrArg (fun y => eval y Q) hxI).trans (hz x hxS)
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_wall_rich_reduction_of_component_bounds {ι : Type*} (F : Finset ι) (k : Fin 3)
    (a b : ι → Fin 3 → ℝ) (ha : ∀ i ∈ F, a i k = 0) (hb : ∀ i ∈ F, b i k = 1)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P)
    (S : Finset (Fin 3 → ℝ)) (hz : ∀ x ∈ S, eval x P = 0)
    (j qmin cutoff K : ℕ) (hj : 0 < j) (hj' : qmin ≤ j-j/4)
    (hrich : ∀ x ∈ S, j ≤ graphDegree F k a b x)
    (V : MvPolynomial (Fin 3) ℝ → Finset ι)
    (hVsub : ∀ q, V q ⊆ wallLines F a b q)
    (hV : ∀ q ∈ W.components, cutoff < q.totalDegree →
      (V q).card ≤ K*q.totalDegree^2 ∧
      (∑ x ∈ S.filter (fun x => qmin ≤ graphDegree (wallLines F a b q) k a b x),
        graphDegree (wallLines F a b q \ V q) k a b x) ≤ K*q.totalDegree*F.card) :
    ∃ E ⊆ F, E.card ≤ (K+1)*P.totalDegree^2 ∧
      ∃ B ⊆ S, B.card*j ≤ 4*(K+2)*P.totalDegree*F.card ∧ ∀ x ∈ S \ B,
        j-j/4 ≤ graphDegree E k a b x ∨
        ∃ q ∈ W.components, q.totalDegree ≤ cutoff ∧
          j-j/4 ≤ graphDegree (wallLines F a b q \ sharedWallLines F a b W) k a b x := by
  classical
  let L := P.totalDegree
  let G := wallLines F a b P
  let H := sharedWallLines F a b W
  let U := W.components.filter fun q => cutoff < q.totalDegree
  let E := H ∪ U.biUnion V
  have hGF : G ⊆ F := Finset.filter_subset ..
  have hHG : H ⊆ G := by
    intro i hi
    obtain ⟨q,hq,_,_,_,hqi,_⟩ := mem_sharedWallLines_iff.mp hi
    exact wallLines_subset_whole F a b W hq hqi
  have hE : E ⊆ F := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hGF (hHG h)
    · obtain ⟨q,_,hqi⟩ := Finset.mem_biUnion.mp h
      exact Finset.filter_subset _ _ (hVsub q hqi)
  have hU : U ⊆ W.components := Finset.filter_subset ..
  have hdeg : (∑ q ∈ U, q.totalDegree) ≤ L :=
    (Finset.sum_le_sum_of_subset hU).trans W.degree_sum
  have hVcard : (U.biUnion V).card ≤ K*L^2 := by
    calc
      _ ≤ ∑ q ∈ U, (V q).card := Finset.card_biUnion_le
      _ ≤ ∑ q ∈ U, q.totalDegree*(K*L) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hq', hqd⟩ := Finset.mem_filter.mp hq
        have hqL : q.totalDegree ≤ L := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq).trans hdeg
        calc
          _ ≤ K*q.totalDegree^2 := (hV q hq' hqd).1
          _ = q.totalDegree*(K*q.totalDegree) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left K hqL)
      _ = (∑ q ∈ U, q.totalDegree)*(K*L) := (Finset.sum_mul ..).symm
      _ ≤ L*(K*L) := Nat.mul_le_mul_right _ hdeg
      _ = _ := by ring
  have hEcard : E.card ≤ (K+1)*L^2 := by
    have h := sharedWallLines_card F k a b ha hb hinj W
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add h hVcard).trans_eq (by ring))
  let d₁ (x : Fin 3 → ℝ) := graphDegree (F \ G) k a b x
  let d₂ (x : Fin 3 → ℝ) := if onTwoWallFactors W x then graphDegree (G \ H) k a b x else 0
  let d₃ (x : Fin 3 → ℝ) := ∑ q ∈ U,
    if qmin ≤ graphDegree (wallLines F a b q) k a b x then
      graphDegree (wallLines F a b q \ V q) k a b x else 0
  let B := S.filter fun x => j ≤ 4*(d₁ x+d₂ x+d₃ x)
  have h₁ : ∑ x ∈ S, d₁ x ≤ L*F.card := graph_wall_transverse_sum F k a b P S hz
  have h₂ : ∑ x ∈ S, d₂ x ≤ L*F.card := by
    change (∑ x ∈ S, if onTwoWallFactors W x then graphDegree (G \ H) k a b x else 0) ≤ _
    rw [← Finset.sum_filter]
    exact graph_wall_cross_factor_sum F k a b W S
  have h₃ : ∑ x ∈ S, d₃ x ≤ K*L*F.card := by
    unfold d₃
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ q ∈ U, q.totalDegree*(K*F.card) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hq', hqd⟩ := Finset.mem_filter.mp hq
        rw [← Finset.sum_filter]
        exact (hV q hq' hqd).2.trans_eq (by ring)
      _ = (∑ q ∈ U, q.totalDegree)*(K*F.card) := (Finset.sum_mul ..).symm
      _ ≤ L*(K*F.card) := Nat.mul_le_mul_right _ hdeg
      _ = _ := by ring
  have hB : B.card*j ≤ 4*(K+2)*L*F.card := by
    calc
      _ = ∑ _ ∈ B, j := by simp
      _ ≤ ∑ x ∈ B, 4*(d₁ x+d₂ x+d₃ x) :=
        Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ S, 4*(d₁ x+d₂ x+d₃ x) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ = 4*((∑ x ∈ S, d₁ x)+(∑ x ∈ S,d₂ x)+(∑ x ∈ S,d₃ x)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ _ := (Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)).trans_eq (by ring)
  refine ⟨E,hE,hEcard,B,Finset.filter_subset ..,hB,?_⟩
  intro x hx
  obtain ⟨hxS,hxB⟩ := Finset.mem_sdiff.mp hx
  have hbad : 4*(d₁ x+d₂ x+d₃ x) < j :=
    lt_of_not_ge fun hh => hxB (Finset.mem_filter.mpr ⟨hxS,hh⟩)
  have hF := (hrich x hxS).trans_eq (graphDegree_split F G hGF k a b x)
  change j ≤ graphDegree G k a b x + d₁ x at hF
  have hGrich : j-j/4 ≤ graphDegree G k a b x := by omega
  by_cases hcross : onTwoWallFactors W x
  · have hsplit := graphDegree_split G H hHG k a b x
    have he : d₂ x = graphDegree (G \ H) k a b x := by simp [d₂,hcross]
    have hHE : H ⊆ E := Finset.subset_union_left
    exact Or.inl ((show j-j/4 ≤ graphDegree H k a b x by omega).trans
      (graphDegree_le_of_subset hHE k a b x))
  · have hne : (G.filter (graphIncident k a b x)).Nonempty :=
      Finset.card_pos.mp (show 0 < graphDegree G k a b x by omega)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨hiG, hix⟩ := Finset.mem_filter.mp hi
    change i ∈ wallLines F a b P at hiG
    rw [wallLines_biUnion_factors F a b W] at hiG
    obtain ⟨q,hq,hqi⟩ := Finset.mem_biUnion.mp hiG
    have hqx := eval_eq_zero_of_incident_wallLine F k a b hqi hix
    have hdegEq : graphDegree G k a b x = graphDegree (wallLines F a b q) k a b x := by
      unfold graphDegree
      congr 1
      apply Finset.Subset.antisymm
      · intro l hl
        obtain ⟨hlG, hlx⟩ := Finset.mem_filter.mp hl
        change l ∈ wallLines F a b P at hlG
        rw [wallLines_biUnion_factors F a b W] at hlG
        obtain ⟨r,hr,hrl⟩ := Finset.mem_biUnion.mp hlG
        have he : r = q := by
          by_contra hh
          exact hcross ⟨q, hq, r, hr, hh, hqx, eval_eq_zero_of_incident_wallLine F k a b hrl hlx⟩
        exact Finset.mem_filter.mpr ⟨he ▸ hrl,hlx⟩
      · exact Finset.filter_subset_filter _ (wallLines_subset_whole F a b W hq)
    by_cases hqd : q.totalDegree ≤ cutoff
    · have heq : graphDegree (wallLines F a b q) k a b x =
          graphDegree (wallLines F a b q \ H) k a b x := by
        unfold graphDegree
        congr 1
        apply Finset.Subset.antisymm
        · intro l hl
          obtain ⟨hlq, hlx⟩ := Finset.mem_filter.mp hl
          have hn : l ∉ H := by
            intro h
            obtain ⟨p,hp,r,hr,hn,hlp,hlr⟩ := mem_sharedWallLines_iff.mp h
            exact hcross ⟨p,hp,r,hr,hn,eval_eq_zero_of_incident_wallLine F k a b hlp hlx,
              eval_eq_zero_of_incident_wallLine F k a b hlr hlx⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hlq,hn⟩,hlx⟩
        · exact Finset.filter_subset_filter _ (Finset.sdiff_subset ..)
      exact Or.inr ⟨q, hq, hqd, hGrich.trans_eq (hdegEq.trans heq)⟩
    · have hqU : q ∈ U := by
        refine Finset.mem_filter.mpr ⟨hq,?_⟩
        omega
      have hEd : V q ⊆ E :=
        fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hqU,hi⟩)
      have hq3 : qmin ≤ graphDegree (wallLines F a b q) k a b x := by omega
      have hqcost : graphDegree (wallLines F a b q \ V q) k a b x ≤ d₃ x := by
        unfold d₃
        have hsum := Finset.single_le_sum (f := fun r => if qmin ≤ graphDegree (wallLines F a b r) k a b x
          then graphDegree (wallLines F a b r \ V r) k a b x else 0) (fun _ _ => Nat.zero_le _) hqU
        rwa [ite_eq_left hq3] at hsum
      have hsplit := graphDegree_split (wallLines F a b q) (V q) (hVsub q) k a b x
      exact Or.inl ((show j-j/4 ≤ graphDegree (V q) k a b x by omega).trans
        (graphDegree_le_of_subset hEd k a b x))
end Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_wall_low_degree_count {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ) {P : MvPolynomial (Fin 3) ℝ}
    (W : WallFactors P) (S : Finset (Fin 3 → ℝ)) (j cutoff : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hcap : ∀ q ∈ W.components, q.totalDegree ≤ cutoff → ∀ G ⊆ wallLines F a b q,
      ∀ T : Finset (Fin 3 → ℝ), (∀ x ∈ T, j ≤ graphDegree G k a b x) →
        (T.card : ℝ) ≤ M*G.card) :
    ((S.filter fun x => ∃ q ∈ W.components, q.totalDegree ≤ cutoff ∧
      j ≤ graphDegree (wallLines F a b q \ sharedWallLines F a b W) k a b x).card : ℝ) ≤
      M*F.card := by
  classical
  let H := sharedWallLines F a b W
  let Q := W.components.filter fun q => q.totalDegree ≤ cutoff
  let G := fun q => wallLines F a b q \ H
  let T := fun q => S.filter fun x => j ≤ graphDegree (G q) k a b x
  have hG (q : MvPolynomial (Fin 3) ℝ) : G q ⊆ F := Finset.sdiff_subset.trans (Finset.filter_subset ..)
  have hdis : (↑Q : Set (MvPolynomial (Fin 3) ℝ)).PairwiseDisjoint G := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := Finset.mem_sdiff.mp hi
    have hj' := Finset.mem_sdiff.mp hj
    exact hi'.2 (mem_sharedWallLines_iff.mpr
      ⟨q,(Finset.mem_filter.mp hq).1,r,(Finset.mem_filter.mp hr).1,hne.symm,hi'.1,hj'.1⟩)
  have hsum : ∑ q ∈ Q, (G q).card ≤ F.card := by
    rw [← Finset.card_biUnion hdis]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun q _ => hG q)
  have hU :
      S.filter (fun x => ∃ q ∈ W.components, q.totalDegree ≤ cutoff ∧ j ≤ graphDegree (G q) k a b x) =
        Q.biUnion T := by
    ext x
    simp only [Q,T,Finset.mem_filter,Finset.mem_biUnion]
    exact ⟨fun ⟨hx,q,hq,hd,h⟩ => ⟨q,⟨hq,hd⟩,hx,h⟩,
      fun ⟨q,⟨hq,hd⟩,hx,h⟩ => ⟨hx,q,hq,hd,h⟩⟩
  change ((S.filter fun x => ∃ q ∈ W.components, q.totalDegree ≤ cutoff ∧
    j ≤ graphDegree (G q) k a b x).card : ℝ) ≤ _
  rw [hU]
  calc
    _ ≤ ∑ q ∈ Q, ((T q).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Q) (t := T))
    _ ≤ ∑ q ∈ Q, M*((G q).card : ℝ) := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hqm, hqd⟩ := Finset.mem_filter.mp hq
      exact hcap q hqm hqd (G q) (Finset.sdiff_subset ..) (T q)
        (fun x hx => (Finset.mem_filter.mp hx).2)
    _ = M*(∑ q ∈ Q, ((G q).card : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ M*F.card := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hM
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem twoRichWallExceptions {ι : Type*} (F : Finset ι) (k : Fin 3)
    (a b : ι → Fin 3 → ℝ) (ha : ∀ i ∈ F, a i k = 0) (hb : ∀ i ∈ F, b i k = 1)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P) (S : Finset (Fin 3 → ℝ)) :
    ∃ E : MvPolynomial (Fin 3) ℝ → Finset ι,
      (∀ q, E q ⊆ wallLines F a b q) ∧
      ∀ q ∈ W.components, 2 < q.totalDegree →
        (E q).card ≤ 17*q.totalDegree^2 ∧
        (∑ x ∈ S.filter (fun x => 2 ≤ graphDegree (wallLines F a b q) k a b x),
          graphDegree (wallLines F a b q \ E q) k a b x) ≤ 17*q.totalDegree*F.card := by
  classical
  have hex (q : MvPolynomial (Fin 3) ℝ) :
      ∃ E ⊆ wallLines F a b q,
        q ∈ W.components → 2 < q.totalDegree →
          E.card ≤ 17*q.totalDegree^2 ∧
          (∑ x ∈ S.filter (fun x => 2 ≤ graphDegree (wallLines F a b q) k a b x),
            graphDegree (wallLines F a b q \ E) k a b x) ≤ 17*q.totalDegree*F.card := by
    by_cases hq : q ∈ W.components
    · by_cases hd : 2 < q.totalDegree
      · let G := wallLines F a b q
        let T := S.filter fun x => 2 ≤ graphDegree G k a b x
        have hG : G ⊆ F := Finset.filter_subset ..
        obtain ⟨E,hE,hsize,htouch⟩ := exceptional_graph_lines_on_two_rich_wall G k a b
          (fun i hi => ha i (hG hi)) (fun i hi => hb i (hG hi))
          (fun i hi j hj h => hinj (hG hi) (hG hj) h) q (W.isPrime q hq) hd
          (fun _ hi => (mem_wallLines_iff.mp hi).2) T
          (fun _ hx => by
            refine (Finset.mem_filter.mp hx).2.trans (Finset.card_le_card ?_)
            intro i hi
            obtain ⟨hiF,hiX⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨hiF,hiX⟩)
        refine ⟨E, hE, fun _ _ => ⟨hsize,?_⟩⟩
        change (∑ x ∈ T, ((G \ E).filter (graphIncident k a b x)).card) ≤ _
        rw [sum_card_filter_flip]
        calc
          _ ≤ ∑ i ∈ G \ E, 17*q.totalDegree := by
            refine Finset.sum_le_sum fun i hi => (Finset.card_le_card ?_).trans (htouch i hi)
            intro x hx
            obtain ⟨hxT,hxI⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxT,hxI⟩
          _ = 17*q.totalDegree*(G \ E).card := by simp [Nat.mul_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.sdiff_subset.trans hG))
      · exact ⟨∅, Finset.empty_subset _, fun _ h => False.elim (hd h)⟩
    · exact ⟨∅, Finset.empty_subset _, fun h _ => False.elim (hq h)⟩
  choose E hsub hprop using hex
  exact ⟨E,hsub,hprop⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_wall_two_rich_count {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ) (ha : ∀ i ∈ F, a i k = 0) (hb : ∀ i ∈ F, b i k = 1)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P)
    (S : Finset (Fin 3 → ℝ)) (hz : ∀ x ∈ S, eval x P = 0)
    (hrich : ∀ x ∈ S, 2 ≤ graphDegree F k a b x) (M : ℝ) (hM : 0 ≤ M)
    (hcap : ∀ q ∈ W.components, q.totalDegree ≤ 2 → ∀ G ⊆ wallLines F a b q,
      ∀ T : Finset (Fin 3 → ℝ), (∀ x ∈ T, 2 ≤ graphDegree G k a b x) →
        (T.card : ℝ) ≤ M*G.card) :
    ∃ E ⊆ F, E.card ≤ 18*P.totalDegree^2 ∧
      (S.card : ℝ) ≤ ((S.filter fun x => 2 ≤ graphDegree E k a b x).card : ℝ) +
        38*(P.totalDegree : ℝ)*F.card + M*F.card := by
  classical
  obtain ⟨V,hVs,hV⟩ := twoRichWallExceptions F k a b ha hb hinj W S
  obtain ⟨E,hE,hEc,Bad,_,hBc,hcover⟩ := graph_wall_rich_reduction_of_component_bounds
    F k a b ha hb hinj W S hz 2 2 2 17 (by decide) (by decide) hrich V hVs hV
  let S₁ := S.filter fun x => 2 ≤ graphDegree E k a b x
  let S₂ := S.filter fun x => ∃ q ∈ W.components, q.totalDegree ≤ 2 ∧
    2 ≤ graphDegree (wallLines F a b q \ sharedWallLines F a b W) k a b x
  have hsub : S ⊆ (S₁ ∪ Bad) ∪ S₂ := by
    intro x hx
    by_cases hb : x ∈ Bad
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
    · rcases hcover x (Finset.mem_sdiff.mpr ⟨hx,hb⟩) with h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h⟩)
  have hcard : S.card ≤ S₁.card+Bad.card+S₂.card := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have hcost : Bad.card ≤ 38*(P.totalDegree*F.card) := by
    change Bad.card*2 ≤ 4*(17+2)*P.totalDegree*F.card at hBc
    rw [Nat.mul_assoc] at hBc
    omega
  have hcost' : (Bad.card : ℝ) ≤ 38*(P.totalDegree : ℝ)*F.card := by
    have hcost₀ : Bad.card ≤ 38*P.totalDegree*F.card := by
      simpa only [Nat.mul_assoc] using hcost
    exact_mod_cast hcost₀
  obtain hlow := graph_wall_low_degree_count F k a b W S 2 2 M hM hcap
  exact ⟨E,hE,hEc,(by exact_mod_cast hcard : (S.card : ℝ) ≤ _).trans
    (add_le_add (add_le_add le_rfl hcost') hlow)⟩
end Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def twoRichExpression (L M : ℝ) : ℝ :=
  (Real.sqrt L)^3+(M+1)*L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_rich_sparse_terms {L e M : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hs : e ≤ L/8) : twoRichExpression e M ≤ twoRichExpression L M/8 := by
  have hr : Real.sqrt e ≤ Real.sqrt L := Real.sqrt_le_sqrt (hs.trans (by linarith))
  have hc : (Real.sqrt e)^3 ≤ (Real.sqrt L)^3/8 := calc
    _ = e*Real.sqrt e := by rw [pow_succ, Real.sq_sqrt he]
    _ ≤ L/8*Real.sqrt L := mul_le_mul hs hr (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ, Real.sq_sqrt hL]; ring
  have hl := mul_le_mul_of_nonneg_left hs (show 0 ≤ M+1 by linarith)
  unfold twoRichExpression
  linarith only [hc,hl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_two_rich_estimate_of_wall_count {ι : Type*} (F : Finset ι)
    (c : Fin 3) (a b : ι → Fin 3 → ℝ)
    (ha : ∀ i ∈ F, a i c = 0) (hb : ∀ i ∈ F, b i c = 1)
    (C M : ℝ) (hC : 1 ≤ C) (hM : 0 ≤ M)
    (hst : ∀ G ⊆ F, ∀ S : Finset (Fin 3 → ℝ),
      (∀ x ∈ S, 2 ≤ graphDegree G c a b x) →
      (S.card : ℝ) ≤ C/(2 : ℝ)^3*(G.card : ℝ)^2+C/2*G.card)
    (hwall : ∀ G ⊆ F, ∀ P : MvPolynomial (Fin 3) ℝ, P ≠ 0 →
      ∀ S : Finset (Fin 3 → ℝ), (∀ x ∈ S, eval x P = 0) →
      (∀ x ∈ S, 2 ≤ graphDegree G c a b x) →
      ∃ E ⊆ G, E.card ≤ 18*P.totalDegree^2 ∧
        (S.card : ℝ) ≤ ((S.filter fun x => 2 ≤ graphDegree E c a b x).card : ℝ) +
          38*(P.totalDegree : ℝ)*G.card + M*G.card) :
    ∀ G ⊆ F, ∀ S : Finset (Fin 3 → ℝ), (∀ x ∈ S, 2 ≤ graphDegree G c a b x) →
      (S.card : ℝ) ≤ (256*(2^30*C))*twoRichExpression G.card M := by
  classical
  let K : ℝ := 256*(2^30*C)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hKC : C ≤ K := by dsimp only [K]; nlinarith only [hC]
  have hK8 : 8 ≤ K := by dsimp only [K]; nlinarith only [hC]
  have main : ∀ n : ℕ, ∀ G ⊆ F, G.card = n → ∀ S : Finset (Fin 3 → ℝ),
      (∀ x ∈ S, 2 ≤ graphDegree G c a b x) →
      (S.card : ℝ) ≤ K*twoRichExpression G.card M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G hGF hGn S hrich
      by_contra! hlarge
      let L : ℝ := G.card
      let p : ℝ := S.card
      let T := twoRichExpression L M
      change K*T < p at hlarge
      have hT : 0 ≤ T := by dsimp only [T,twoRichExpression]; positivity
      have hp : 0 < p := (mul_nonneg hK hT).trans_lt hlarge
      have hL : 0 < L := by
        obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hp)
        have h := (hrich x hx).trans (Finset.card_filter_le (s := G) _)
        exact Nat.cast_pos.mpr (by omega)
      have hcube : K*(Real.sqrt L)^3 ≤ p*(2 : ℝ)^2 := calc
        _ ≤ K*T := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hK
        _ ≤ p := hlarge.le
        _ ≤ _ := by nlinarith only [hp]
      have hlinear : 2*C*L ≤ p*(2 : ℝ) := by
        have he : L ≤ T := by
          dsimp only [T,twoRichExpression]
          nlinarith only [mul_nonneg hM hL.le, show 0 ≤ (Real.sqrt L)^3 by positivity]
        have hf := (mul_le_mul_of_nonneg_right hKC hL.le).trans
          (mul_le_mul_of_nonneg_left he hK)
        linarith only [hf,hlarge]
      obtain ⟨d,hd,hdlo,hdhi⟩ := choose_three_rich_partition_degree hC hL hp
        (by norm_num : (0 : ℝ) < 2) (hst G hGF S hrich) hlinear
      obtain ⟨hcellerr,hwallerr,hsize⟩ := three_rich_partition_budget hC hL hp
        (by norm_num : (1 : ℝ) ≤ 2) (by exact_mod_cast hd) hcube hdlo hdhi
      obtain ⟨P,hP,hdeg,hcell⟩ := graph_rich_polynomial_partition G c a b
        (fun i hi => ha i (hGF hi)) (fun i hi => hb i (hGF hi))
        S 2 d (by omega) (C/(2 : ℝ)^3) (C/2) (by positivity) (by positivity) hrich
        (fun D hDG U h => hst D (hDG.trans hGF) U h)
      let S₀ := S.filter fun x => eval x P = 0
      have hsplit : p = ((S.filter fun x => eval x P ≠ 0).card : ℝ)+(S₀.card : ℝ) := by
        have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => eval x P = 0)
        change (S.card : ℝ) = _ + _
        have h' : S.card = (S.filter fun x => eval x P ≠ 0).card+S₀.card :=
          h.symm.trans (Nat.add_comm ..)
        exact_mod_cast h'
      obtain ⟨E,hEG,hEc,hS₀⟩ := hwall G hGF P hP S₀
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x hx => hrich x (Finset.mem_filter.mp hx).1)
      let e : ℝ := E.card
      have hdeg' : (P.totalDegree : ℝ) ≤ d := Nat.cast_le.mpr hdeg
      have hE' : (E.card : ℝ) ≤ 18*(P.totalDegree : ℝ)^2 := by exact_mod_cast hEc
      have hEsmall : e ≤ L/8 := by
        have hEd := hE'.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hdeg' 2) (by norm_num : 0 ≤ (18 : ℝ)))
        dsimp only [e]
        nlinarith only [hEd,hsize,hL]
      have hEn : E.card < n := by
        rw [← hGn]
        have he : (E.card : ℝ) < (G.card : ℝ) := hEsmall.trans_lt (by linarith only [hL])
        exact_mod_cast he
      let S₁ := S₀.filter fun x => 2 ≤ graphDegree E c a b x
      have hS₁ : (S₁.card : ℝ) ≤ p/8 := calc
        _ ≤ K*twoRichExpression e M :=
          ih E.card hEn E (hEG.trans hGF) rfl S₁ (fun x hx => (Finset.mem_filter.mp hx).2)
        _ ≤ K*(T/8) :=
          mul_le_mul_of_nonneg_left (two_rich_sparse_terms hL.le (Nat.cast_nonneg _) hM hEsmall) hK
        _ ≤ _ := by linarith only [hlarge]
      have hcharge : 38*(P.totalDegree : ℝ)*L ≤ p/2 := calc
        _ ≤ 38*(d : ℝ)*L := by gcongr
        _ ≤ _ := by nlinarith only [hwallerr,hp]
      have hlow : M*L ≤ p/8 := by
        have he : M*L ≤ T := by
          dsimp only [T,twoRichExpression]
          nlinarith only [hL, show 0 ≤ (Real.sqrt L)^3 by positivity]
        have h := (mul_le_mul_of_nonneg_left he (by norm_num : 0 ≤ (8 : ℝ))).trans
          (mul_le_mul_of_nonneg_right hK8 hT)
        linarith only [h,hlarge]
      have htotal : p ≤ p/8+(S₀.card : ℝ) := calc
        p = ((S.filter fun x => eval x P ≠ 0).card : ℝ)+(S₀.card : ℝ) := hsplit
        _ ≤ _ := add_le_add (hcell.trans hcellerr) le_rfl
      change (S₀.card : ℝ) ≤ (S₁.card : ℝ)+38*(P.totalDegree : ℝ)*L+M*L at hS₀
      linarith only [hS₀,hS₁,hcharge,hlow,htotal,hp]
  intro G hGF S hrich
  exact main G.card G hGF rfl S hrich
end Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
namespace Diameter100.Klein
open Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_quadratic_two_rich_count {S T : Finset Label} {m : ℕ}
    (hS : Regular S m) (hT : T ⊆ S) (hm : 2 ≤ m)
    (P : MvPolynomial (Fin 3) ℝ) (hP : Prime P) (hd : P.totalDegree = 2)
    (hzero : ∀ i ∈ T, ∀ t : ℝ, eval (fun r => esGraphBase i r+t*esGraphDirection i r) P = 0)
    (X : Finset (Fin 3 → ℝ)) (hX : ∀ x ∈ X, 2 ≤ graphDegree T 0 esGraphBase esGraphDirection x) :
    (X.card : ℝ) ≤ (2*m : ℝ)*T.card := by
  classical
  let g := fderiv ℝ (fun y : Fin 3 → ℝ => eval y P)
  by_cases hreg : ∃ x ∈ X, g x ≠ 0
  · obtain ⟨x,hx,hgx⟩ := hreg
    let G := T.filter (graphIncident 0 esGraphBase esGraphDirection x)
    obtain ⟨i,j,hi,hj,hne⟩ := Finset.one_lt_card_iff.mp (hX x hx : 1 < G.card)
    obtain ⟨hiT,hix⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjT,hjx⟩ := Finset.mem_filter.mp hj
    have hbne : esGraphDirection i ≠ esGraphDirection j := by
      intro h
      apply hne
      apply esGraph_injective
      refine Prod.ext ?_ h
      funext r
      have he := congrFun (hix.trans hjx.symm) r
      change esGraphBase i r+x 0*esGraphDirection i r =
        esGraphBase j r+x 0*esGraphDirection j r at he
      rw [h] at he
      exact add_right_cancel he
    have hxP : eval x P = 0 :=
      (congrArg (fun y => eval y P) hix).symm.trans (hzero i hiT (x 0))
    obtain ⟨n,hn⟩ : ∃ n : Fin 3 → ℝ, eval x (directionalDerivative n P) ≠ 0 := by
      by_contra! H
      apply hgx
      ext n
      change fderiv ℝ (fun y : Fin 3 → ℝ => eval y P) x n = 0
      exact (eval_wall_first_derivative P x n).trans (H n)
    have hcap : T.card ≤ 2*m := es_quadric_cap_of_regular_two_lines hS hT hm P hP hd
      x (esGraphDirection i) (esGraphDirection j) n hxP rfl rfl hbne
      (restrictLine_zero_of_graph_incident P 0 esGraphBase esGraphDirection i x (hzero i hiT) hix)
      (restrictLine_zero_of_graph_incident P 0 esGraphBase esGraphDirection j x (hzero j hjT) hjx) hn
      (fun i hi t => by simpa only [esGraph_eq_lineCoords] using hzero i hi t)
    have hpair := graph_two_rich_card_le_pairs T 0 esGraphBase esGraphDirection esGraph_injective.injOn X hX
    have hmul : T.card^2 ≤ 2*m*T.card := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ hcap
    exact_mod_cast hpair.trans hmul
  · have hs : ∀ x ∈ X, g x = 0 := by
      intro x hx
      by_contra h
      exact hreg ⟨x,hx,h⟩
    have hc := singular_two_rich_quadratic_count T 0 esGraphBase esGraphDirection
      (fun _ _ => rfl) esGraph_injective.injOn P hP hd hzero X hX hs
    have hmul : T.card ≤ 2*m*T.card := by
      have hpos : 1 ≤ 2*m := by omega
      simpa only [one_mul] using Nat.mul_le_mul_right T.card hpos
    exact_mod_cast hc.trans hmul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_low_degree_two_rich_count {S T : Finset Label} {m : ℕ}
    (hS : Regular S m) (hT : T ⊆ S) (hm : 2 ≤ m)
    (P : MvPolynomial (Fin 3) ℝ) (hP : Prime P) (hd : P.totalDegree ≤ 2)
    (hzero : ∀ i ∈ T, ∀ t : ℝ, eval (fun r => esGraphBase i r+t*esGraphDirection i r) P = 0)
    (X : Finset (Fin 3 → ℝ)) (hX : ∀ x ∈ X, 2 ≤ graphDegree T 0 esGraphBase esGraphDirection x) :
    (X.card : ℝ) ≤ (2*m : ℝ)*T.card := by
  by_cases h1 : P.totalDegree = 1
  · obtain ⟨a,b,c,d,hn,he⟩ := degree_one_affine_equation h1
    have hTc : T.card ≤ m := es_affine_plane_cap hS hT a b c d hn (fun r hr t => by
      have hz := hzero r hr t
      rw [esGraph_eq_lineCoords, he] at hz
      exact hz)
    have hpair := graph_two_rich_card_le_pairs T 0 esGraphBase esGraphDirection esGraph_injective.injOn X hX
    have hmul : T.card^2 ≤ 2*m*T.card := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (hTc.trans (by omega))
    exact_mod_cast hpair.trans hmul
  · have hpos := prime_wall_degree_pos hP
    exact es_quadratic_two_rich_count hS hT hm P hP (by omega) hzero X hX
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_affine_two_rich_checked : ∃ D : ℕ, ESIntersectionBound D := by
  classical
  obtain ⟨C,hC,hst⟩ := esGraph_planar
  let K : ℝ := 256*(2^30*C)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨⌈4*K⌉₊,?_⟩
  intro m hm S hS hregular X hX
  have hr (x : Fin 3 → ℝ) (hx : x ∈ X) :
      2 ≤ graphDegree S 0 esGraphBase esGraphDirection x := by
    refine (hX x hx).trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hiS,t,ht⟩ := Finset.mem_filter.mp hi
    change x = (fun r => esGraphBase i r+t*esGraphDirection i r) at ht
    have ht₀ : x 0 = t := by
      have e := congrFun ht 0
      change x 0 = 0+t*1 at e
      simpa using e
    rw [← ht₀] at ht
    exact Finset.mem_filter.mpr ⟨hiS,ht.symm⟩
  by_cases h2 : 2 ≤ m
  · have hbound := graph_two_rich_estimate_of_wall_count S 0 esGraphBase esGraphDirection
      (fun _ _ => rfl) (fun _ _ => rfl) C (2*m) hC (by positivity)
      (fun G _ U hU => hst G 2 (by decide) U hU) (by
        intro G hGS P hP U hz hr
        let W := wallFactors P hP
        refine graph_wall_two_rich_count G 0 esGraphBase esGraphDirection
          (fun _ _ => rfl) (fun _ _ => rfl) esGraph_injective.injOn W U hz hr (2*m) (by positivity) ?_
        intro q hq hqd F hF T hT
        refine es_low_degree_two_rich_count hregular ?_ h2 q (W.isPrime q hq) hqd ?_ T hT
        · exact fun i hi => hGS ((mem_wallLines_iff.mp (hF hi)).1)
        · exact fun i hi => (mem_wallLines_iff.mp (hF hi)).2)
        S (Finset.Subset.refl _) X hr
    have hL : (S.card : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast hS
    have hM : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hsqrt : Real.sqrt (S.card : ℝ) ≤ (m : ℝ) :=
      (Real.sqrt_le_sqrt hL).trans_eq (Real.sqrt_sq (Nat.cast_nonneg m))
    have hcub : (Real.sqrt (S.card : ℝ))^3 ≤ (m : ℝ)^3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 3
    have he : twoRichExpression S.card (2*m) ≤ 4*(m : ℝ)^3 := by
      have hA : 2*(m : ℝ)+1 ≤ 3*(m : ℝ) := by linarith
      have hB := mul_le_mul hA hL (Nat.cast_nonneg S.card) (show 0 ≤ 3*(m : ℝ) by positivity)
      unfold twoRichExpression
      nlinarith only [hcub,hB]
    have hp : (X.card : ℝ) ≤ (⌈4*K⌉₊ : ℝ)*(m : ℝ)^3 := calc
      _ ≤ K*twoRichExpression S.card (2*m) := hbound
      _ ≤ K*(4*(m : ℝ)^3) := mul_le_mul_of_nonneg_left he hK
      _ = (4*K)*(m : ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    exact_mod_cast hp
  · have hsmall : S.card ≤ 1 := by
      have he : m = 1 := by omega
      simpa only [he,one_pow] using hS
    have hX' : X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have he := (hr x hx).trans (Finset.card_filter_le (s := S) _)
      omega
    simp [hX']
end Diameter100.Klein
namespace Diameter100.Iteration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_conic_cap (hconic : SublinearConicCap) :
    Erdos100PublicTarget :=
  target_of_two_rich_and_conic Klein.es_affine_two_rich_checked hconic
end Diameter100.Iteration
namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve_incidence_choose_budget {α β : Type*} [DecidableEq α]
    (S : Finset α) (C : Finset β) (I : α → β → Prop) (k K : ℕ)
    (h : ∀ T ⊆ S, T.card = k →
      (C.filter fun c => ∀ x ∈ T, I x c).card ≤ K) :
    (∑ c ∈ C, ((S.filter fun x => I x c).card).choose k) ≤ K * S.card.choose k := by
  classical
  let U := S.powersetCard k
  have he (c : β) :
      (U.filter fun T => ∀ x ∈ T, I x c) = (S.filter fun x => I x c).powersetCard k := by
    ext T
    simp only [U, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hTS, hcard⟩, hI⟩
      exact ⟨fun x hx => Finset.mem_filter.mpr ⟨hTS hx, hI x hx⟩, hcard⟩
    · rintro ⟨hTS, hcard⟩
      exact ⟨⟨fun x hx => (Finset.mem_filter.mp (hTS hx)).1, hcard⟩,
        fun x hx => (Finset.mem_filter.mp (hTS hx)).2⟩
  have hflip : (∑ c ∈ C, (U.filter fun T => ∀ x ∈ T, I x c).card) =
      ∑ T ∈ U, (C.filter fun c => ∀ x ∈ T, I x c).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  calc
    _ = ∑ c ∈ C, (U.filter fun T => ∀ x ∈ T, I x c).card := by
      simp only [he, Finset.card_powersetCard]
    _ = ∑ T ∈ U, (C.filter fun c => ∀ x ∈ T, I x c).card := hflip
    _ ≤ ∑ _ ∈ U, K := by
      refine Finset.sum_le_sum fun T hT => ?_
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
      exact h T hsub hcard
    _ = _ := by simp [U, Nat.mul_comm]
end Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Classical
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PlanePolynomial := MvPolynomial (Fin 2) ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def addPlanarDegreeSlack (d : ℕ) :
    {v : Fin 2 → ℕ // (∑ i, v i) ≤ d} ≃ {v : Fin 3 → ℕ // (∑ i, v i) = d} where
  toFun v := ⟨Fin.cons (d-(∑ i, v.1 i)) v.1, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact Nat.sub_add_cancel v.2⟩
  invFun v := ⟨fun i => v.1 i.succ, by
    have h := v.2
    rw [Fin.sum_univ_succ] at h
    change (∑ i : Fin 2, v.1 i.succ) ≤ d
    omega⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    simp
  right_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := v.2
      rw [Fin.sum_univ_succ] at h
      simp only [Fin.cons_zero]
      omega
    · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finrank_planar_polynomials_degree_le (d : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) = (d+2).choose 2 := by
  let e₁ := (Finsupp.equivFunOnFinite : (Fin 2 →₀ ℕ) ≃ (Fin 2 → ℕ)).subtypeEquiv
    (p := fun u => u.sum (fun _ e => e) ≤ d) (q := fun u => (∑ i, u i) ≤ d)
    (by intro u; simp [Finsupp.sum_fintype])
  let e := e₁.trans ((addPlanarDegreeSlack d).trans (Sym.equivNatSumOfFintype (Fin 3) d).symm)
  change Module.finrank ℝ (restrictSupport ℝ {u : Fin 2 →₀ ℕ | u.sum (fun _ e => e) ≤ d}) = _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  exact (Nat.card_congr e).trans (by rw [Sym.natCard_sym_eq_choose]; simpa [Nat.add_comm] using (Nat.choose_symm_add (a := d) (b := 2)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev BoundedPlanarPolys (d : ℕ) := restrictTotalDegree (Fin 2) ℝ d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def mulPlanarBounded (P : PlanePolynomial) {a d : ℕ} (h : P.totalDegree+a ≤ d) :
    BoundedPlanarPolys a →ₗ[ℝ] BoundedPlanarPolys d where
  toFun f := ⟨P*f.1, (mem_restrictTotalDegree _ _ _).mpr <|
    (totalDegree_mul ..).trans ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp f.2) _).trans h)⟩
  map_add' f g := Subtype.ext (mul_add P f.1 g.1)
  map_smul' c f := Subtype.ext (mul_smul_comm c P f.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mulPlanarBounded_injective {P : PlanePolynomial} (hP : P ≠ 0) {a d : ℕ} (h : P.totalDegree+a ≤ d) :
    Function.Injective (mulPlanarBounded P h) := by
  intro f g hfg
  exact Subtype.ext (mul_left_cancel₀ hP (congrArg Subtype.val hfg))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_interpolation_rank_of_two_polynomials {α : Type*} [Fintype α]
    (P Q : PlanePolynomial) (hP : Prime P) (hPQ : ¬ P ∣ Q) (d : ℕ)
    (hd : P.totalDegree+Q.totalDegree ≤ d)
    (f : BoundedPlanarPolys d →ₗ[ℝ] (α → ℝ)) (hf : Function.Surjective f)
    (hvanish : ∀ p : BoundedPlanarPolys d, (P ∣ p.1 ∨ Q ∣ p.1) → f p = 0) :
    Fintype.card α + (d-P.totalDegree+2).choose 2 + (d-Q.totalDegree+2).choose 2 ≤
      (d+2).choose 2 + (d-(P.totalDegree+Q.totalDegree)+2).choose 2 := by
  have hQ : Q ≠ 0 := fun h => hPQ (h ▸ dvd_zero P)
  let p := P.totalDegree
  let q := Q.totalDegree
  have hdpq : p+q ≤ d := hd
  let u := mulPlanarBounded P (a := d-p) (d := d) (Nat.add_sub_of_le (show p ≤ d by omega)).le
  let v := mulPlanarBounded Q (a := d-q) (d := d) (Nat.add_sub_of_le (show q ≤ d by omega)).le
  let w := mulPlanarBounded (P*Q) (a := d-(p+q)) (d := d)
    (by rw [totalDegree_mul_of_isDomain hP.ne_zero hQ]; omega)
  let U := LinearMap.range u
  let V := LinearMap.range v
  let W := LinearMap.range w
  have hUV : U ⊔ V ≤ LinearMap.ker f := by
    apply sup_le
    · intro g hg
      rcases LinearMap.mem_range.mp hg with ⟨b,rfl⟩
      exact hvanish _ (Or.inl ⟨b.1,rfl⟩)
    · intro g hg
      rcases LinearMap.mem_range.mp hg with ⟨b,rfl⟩
      exact hvanish _ (Or.inr ⟨b.1,rfl⟩)
  have hcap : U ⊓ V ≤ W := by
    intro g hg
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (show g ∈ U ∧ g ∈ V from hg)
    have he : P*a.1 = Q*b.1 := (congrArg Subtype.val ha).trans (congrArg Subtype.val hb).symm
    have hdiv : P ∣ Q*b.1 := ⟨a.1,he.symm⟩
    obtain ⟨c,hc⟩ := (hP.dvd_or_dvd hdiv).resolve_left hPQ
    have hcd : c.totalDegree ≤ d-(p+q) := by
      by_cases h : c = 0
      · simp [h]
      have hg' := (mem_restrictTotalDegree _ _ _).mp g.2
      rw [← hb] at hg'
      change (Q*b.1).totalDegree ≤ d at hg'
      rw [hc,totalDegree_mul_of_isDomain hQ (mul_ne_zero hP.ne_zero h),
        totalDegree_mul_of_isDomain hP.ne_zero h] at hg'
      omega
    apply LinearMap.mem_range.mpr
    refine ⟨⟨c,(mem_restrictTotalDegree _ _ _).mpr hcd⟩,?_⟩
    rw [← hb]
    apply Subtype.ext
    change P*Q*c = Q*b.1
    rw [hc]
    ring
  have hu : Module.finrank ℝ U = (d-p+2).choose 2 :=
    (LinearMap.finrank_range_of_inj (mulPlanarBounded_injective hP.ne_zero _)).trans (finrank_planar_polynomials_degree_le _)
  have hv : Module.finrank ℝ V = (d-q+2).choose 2 :=
    (LinearMap.finrank_range_of_inj (mulPlanarBounded_injective hQ _)).trans (finrank_planar_polynomials_degree_le _)
  have hw : Module.finrank ℝ W = (d-(p+q)+2).choose 2 :=
    (LinearMap.finrank_range_of_inj (mulPlanarBounded_injective (mul_ne_zero hP.ne_zero hQ) _)).trans
      (finrank_planar_polynomials_degree_le _)
  have hlift := Submodule.finrank_mono hUV
  have hcut := Submodule.finrank_mono hcap
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hNull := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_pi_fintype,
    finrank_planar_polynomials_degree_le] at hNull
  simp only [Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at hNull
  change Fintype.card α + (d-p+2).choose 2 + (d-q+2).choose 2 ≤ (d+2).choose 2 + (d-(p+q)+2).choose 2
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def evalPlanarBounded {α : Type*} (x : α → Fin 2 → ℝ) (d : ℕ) :
    BoundedPlanarPolys d →ₗ[ℝ] (α → ℝ) :=
  LinearMap.pi fun i => (aeval (x i)).toLinearMap.comp (BoundedPlanarPolys d).subtype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem evalPlanarBounded_apply {α : Type*} (x : α → Fin 2 → ℝ) (d : ℕ)
    (P : BoundedPlanarPolys d) (i : α) : evalPlanarBounded x d P i = eval (x i) P.1 := by
  change aeval (x i) P.1 = _
  rw [aeval_def]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem evalPlanarBounded_surjective {α : Type*} [Fintype α]
    (x : α → Fin 2 → ℝ) (hx : Function.Injective x) (d : ℕ) (hd : Fintype.card α ≤ d) :
    Function.Surjective (evalPlanarBounded x d) := by
  classical
  have sep (i j : α) : ∃ P : PlanePolynomial, P.totalDegree ≤ 1 ∧ eval (x i) P = 1 ∧
      (i ≠ j → eval (x j) P = 0) := by
    by_cases h : i = j
    · exact ⟨1,by simp,by simp,fun h' => (h' h).elim⟩
    · obtain ⟨k,hk⟩ : ∃ k, x i k ≠ x j k := by
        by_contra! hn
        exact h (hx (funext hn))
      let P := C ((x i k-x j k)⁻¹) * (X k-C (x j k))
      have hdeg : P.totalDegree ≤ 1 := by
        apply (totalDegree_mul ..).trans
        rw [totalDegree_C, zero_add]
        exact (totalDegree_sub ..).trans (by simp)
      exact ⟨P,hdeg,by simp [P,sub_ne_zero.mpr hk],fun _ => by simp [P]⟩
  choose L hLdeg hLone hLzero using sep
  let D (i : α) : PlanePolynomial := ∏ j : α, L i j
  have hdeg (i : α) : (D i).totalDegree ≤ d := by
    refine (totalDegree_finsetProd ..).trans ?_
    exact (Finset.sum_le_sum fun j _ => hLdeg i j).trans (by simpa using hd)
  let B (i : α) : BoundedPlanarPolys d := ⟨D i,(mem_restrictTotalDegree _ _ _).mpr (hdeg i)⟩
  have he (i j : α) : evalPlanarBounded x d (B i) j = if i = j then 1 else 0 := by
    rw [evalPlanarBounded_apply]
    change eval (x j) (D i) = _
    dsimp only [D]
    rw [map_prod]
    by_cases hij : i = j
    · subst j
      simp [hLone]
    · rw [ite_eq_right hij]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hLzero i j hij)
  intro F
  refine ⟨∑ i : α, F i • B i,?_⟩
  funext j
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,he,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_mul_finrank_planar_polynomials_degree_le (d : ℕ) :
    2*((d+2).choose 2 : ℝ) = ((d : ℝ)+1)*((d : ℝ)+2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (d+2) 2
  norm_num [Nat.descFactorial_succ] at h
  have h' : 2*(d+2).choose 2 = (d+1)*(d+2) := by
    simpa only [show d+2-1 = d+1 by omega] using h.symm
  exact_mod_cast h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_planar_zero_count {α : Type*} [Fintype α] (x : α → Fin 2 → ℝ)
    (hx : Function.Injective x) (P Q : PlanePolynomial) (hP : Prime P) (hPQ : ¬ P ∣ Q)
    (hzero : ∀ i, eval (x i) P = 0 ∧ eval (x i) Q = 0) :
    Fintype.card α ≤ P.totalDegree*Q.totalDegree := by
  let p := P.totalDegree
  let q := Q.totalDegree
  let d := Fintype.card α+p+q
  have hd : p+q ≤ d := by dsimp only [d]; omega
  have hn : Fintype.card α ≤ d := by dsimp only [d]; omega
  obtain hr := planar_interpolation_rank_of_two_polynomials P Q hP hPQ d hd
    (evalPlanarBounded x d) (evalPlanarBounded_surjective x hx d hn) (by
      intro f hf
      funext i
      rw [evalPlanarBounded_apply]
      rcases hf with ⟨g,hg⟩|⟨g,hg⟩
      · rw [hg,map_mul,(hzero i).1,zero_mul]
        rfl
      · rw [hg,map_mul,(hzero i).2,zero_mul]
        rfl)
  have hr' : (Fintype.card α : ℝ)+((d-p+2).choose 2 : ℝ)+((d-q+2).choose 2 : ℝ) ≤
      ((d+2).choose 2 : ℝ)+((d-(p+q)+2).choose 2 : ℝ) := by exact_mod_cast hr
  have H₀ := two_mul_finrank_planar_polynomials_degree_le d
  have H₁ := two_mul_finrank_planar_polynomials_degree_le (d-p)
  have H₂ := two_mul_finrank_planar_polynomials_degree_le (d-q)
  have H₃ := two_mul_finrank_planar_polynomials_degree_le (d-(p+q))
  rw [Nat.cast_sub (show p ≤ d by omega)] at H₁
  rw [Nat.cast_sub (show q ≤ d by omega)] at H₂
  rw [Nat.cast_sub hd,Nat.cast_add p q] at H₃
  have h : (Fintype.card α : ℝ) ≤ (p : ℝ)*q := by nlinarith only [hr',H₀,H₁,H₂,H₃]
  exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conic_proportional_of_five_common_zeros {α : Type*} [Fintype α]
    (x : α → Fin 2 → ℝ) (hx : Function.Injective x) (hn : 5 ≤ Fintype.card α)
    (P Q : PlanePolynomial) (hP : Prime P) (hP₂ : P.totalDegree = 2)
    (hQ₂ : Q.totalDegree ≤ 2) (hzero : ∀ i, eval (x i) P = 0 ∧ eval (x i) Q = 0) :
    ∃ c : ℝ, Q = C c * P := by
  by_cases hQ : Q = 0
  · exact ⟨0,by simp [hQ]⟩
  have hdiv : P ∣ Q := by
    by_contra h
    have hcard := common_planar_zero_count x hx P Q hP h hzero
    rw [hP₂] at hcard
    omega
  obtain ⟨R,hR⟩ := hdiv
  have hR₀ : R ≠ 0 := by
    intro h
    exact hQ (by simp [hR,h])
  have hdeg : R.totalDegree = 0 := by
    rw [hR,totalDegree_mul_of_isDomain hP.ne_zero hR₀,hP₂] at hQ₂
    omega
  refine ⟨R.coeff 0,hR.trans ?_⟩
  calc
    P*R = P*C (R.coeff 0) :=
      congrArg (P * ·) (totalDegree_eq_zero_iff_eq_C.mp hdeg)
    _ = _ := mul_comm _ _
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_finset_blocks {α : Type*} [LinearOrder α] (S : Finset α)
    (b : ℕ) (hb : 0 < b) :
    ∃ block : S → Fin (S.card / b + 1), Monotone block ∧
      ∀ i, (Finset.univ.filter fun x => block x = i).card ≤ b := by
  classical
  let rank : S ≃o Fin S.card := (S.orderIsoOfFin rfl).symm
  let block (x : S) : Fin (S.card / b + 1) :=
    ⟨(rank x).val / b, Nat.lt_succ_of_le (Nat.div_le_div_right (rank x).isLt.le)⟩
  refine ⟨block, fun x y hxy => Nat.div_le_div_right (rank.monotone hxy), ?_⟩
  intro i
  calc
    _ ≤ (Finset.range b).card := by
      apply Finset.card_le_card_of_injOn (fun x : S => (rank x).val % b)
      · intro x _
        exact Finset.mem_range.mpr (Nat.mod_lt _ hb)
      · intro x hx y hy hrem
        have hdiv : (rank x).val / b = (rank y).val / b :=
          congrArg Fin.val ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        apply rank.injective
        apply Fin.ext
        change (rank x).val % b = (rank y).val % b at hrem
        calc
          _ = (rank x).val % b + b * ((rank x).val / b) := (Nat.mod_add_div _ _).symm
          _ = (rank y).val % b + b * ((rank y).val / b) := by rw [hrem, hdiv]
          _ = _ := Nat.mod_add_div _ _
    _ = b := Finset.card_range b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_grid_chain_card {r s : ℕ} (C : Finset (Fin r × Fin s))
    (h : ∀ x ∈ C, ∀ y ∈ C, (x.1 ≤ y.1 ∧ x.2 ≤ y.2) ∨ (y.1 ≤ x.1 ∧ y.2 ≤ x.2)) :
    C.card ≤ r + s := by
  classical
  rw [← Finset.card_range (r+s)]
  apply Finset.card_le_card_of_injOn (fun x : Fin r × Fin s => x.1.val + x.2.val)
  · intro x _
    have hr := x.1.isLt
    have hs := x.2.isLt
    exact Finset.mem_range.mpr (show x.1.val + x.2.val < r+s by omega)
  · intro x hx y hy hsum
    have eq_of_le {u v : Fin r × Fin s} (huv : u.1 ≤ v.1 ∧ u.2 ≤ v.2)
        (he : u.1.val + u.2.val = v.1.val + v.2.val) : u = v := by
      obtain ⟨h₁, h₂⟩ := huv
      change u.1.val ≤ v.1.val at h₁
      change u.2.val ≤ v.2.val at h₂
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rcases h x hx y hy with hxy | hyx
    · exact eq_of_le hxy hsum
    · exact (eq_of_le hyx hsum.symm).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equal_value_grid_card {α β γ : Type*} [LinearOrder γ] {r s : ℕ}
    (P : Finset (α × β)) (f : α → γ) (g : β → γ)
    (a : α → Fin r) (b : β → Fin s)
    (he : ∀ p ∈ P, f p.1 = g p.2)
    (ha : ∀ p ∈ P, ∀ q ∈ P, f p.1 ≤ f q.1 → a p.1 ≤ a q.1)
    (hb : ∀ p ∈ P, ∀ q ∈ P, g p.2 ≤ g q.2 → b p.2 ≤ b q.2) :
    (P.image fun p => (a p.1, b p.2)).card ≤ r + s := by
  classical
  apply ordered_grid_chain_card
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  have step {u v : α × β} (hu : u ∈ P) (hv : v ∈ P) (huv : f u.1 ≤ f v.1) :
      a u.1 ≤ a v.1 ∧ b u.2 ≤ b v.2 := by
    exact ⟨ha u hu v hv huv, hb u hu v hv (by simpa only [he u hu, he v hv] using huv)⟩
  exact (le_total (f p.1) (f q.1)).imp (step hp hq) (step hq hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem orient_block_index {α γ : Type*} [LinearOrder α] [LinearOrder γ]
    {r : ℕ} (U : Set α) (f : α → γ) (a : α → Fin r) (ha : Monotone a)
    (hf : StrictMonoOn f U ∨ StrictAntiOn f U) :
    ∃ e : Equiv.Perm (Fin r), ∀ x ∈ U, ∀ y ∈ U, f x ≤ f y → e (a x) ≤ e (a y) := by
  rcases hf with hm | hm
  · refine ⟨Equiv.refl _,?_⟩
    intro x hx y hy hxy
    exact ha (le_of_not_gt fun h => hxy.not_gt (hm hy hx h))
  · refine ⟨Fin.revPerm,?_⟩
    intro x hx y hy hxy
    exact Fin.rev_le_rev.mpr (ha (le_of_not_gt fun h => hxy.not_gt (hm hx hy h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equal_value_grid_card_of_monotone_pieces {α β γ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] {r s : ℕ}
    (P : Finset (α × β)) (U : Set α) (V : Set β) (f : α → γ) (g : β → γ)
    (a : α → Fin r) (b : β → Fin s) (ha : Monotone a) (hb : Monotone b)
    (hf : StrictMonoOn f U ∨ StrictAntiOn f U) (hg : StrictMonoOn g V ∨ StrictAntiOn g V)
    (hP : ∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ V ∧ f p.1 = g p.2) :
    (P.image fun p => (a p.1,b p.2)).card ≤ r+s := by
  classical
  obtain ⟨e,hE⟩ := orient_block_index U f a ha hf
  obtain ⟨v,hV⟩ := orient_block_index V g b hb hg
  let perm := e.prodCongr v
  calc
    _ = ((P.image fun p => (a p.1,b p.2)).image perm).card :=
      (Finset.card_image_of_injective _ perm.injective).symm
    _ = (P.image fun p => (e (a p.1),v (b p.2))).card := by
      rw [Finset.image_image]
      rfl
    _ ≤ _ := equal_value_grid_card P f g (fun x => e (a x)) (fun y => v (b y))
      (fun p hp => (hP p hp).2.2)
      (fun p hp q hq => hE p.1 (hP p hp).1 q.1 (hP q hq).1)
      (fun p hp q hq => hV p.2 (hP p hp).2.1 q.2 (hP q hq).2.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equal_value_grid_card_of_monotone_covers {α β γ ι κ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] [Fintype ι] [Fintype κ]
    {r s : ℕ} (P : Finset (α × β)) (U : ι → Set α) (V : κ → Set β)
    (f : α → γ) (g : β → γ) (a : α → Fin r) (b : β → Fin s)
    (ha : Monotone a) (hb : Monotone b) (he : ∀ p ∈ P, f p.1 = g p.2)
    (hU : ∀ p ∈ P, ∃ i, p.1 ∈ U i) (hV : ∀ p ∈ P, ∃ j, p.2 ∈ V j)
    (hf : ∀ i, StrictMonoOn f (U i) ∨ StrictAntiOn f (U i))
    (hg : ∀ j, StrictMonoOn g (V j) ∨ StrictAntiOn g (V j)) :
    (P.image fun p => (a p.1,b p.2)).card ≤ Fintype.card ι * Fintype.card κ * (r+s) := by
  classical
  let loc (ij : ι × κ) := P.filter fun p => p.1 ∈ U ij.1 ∧ p.2 ∈ V ij.2
  let W (ij : ι × κ) := (loc ij).image fun p => (a p.1,b p.2)
  have hsub : (P.image fun p => (a p.1,b p.2)) ⊆ Finset.univ.biUnion W := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,hj⟩ := hU p hp
    obtain ⟨k,hk⟩ := hV p hp
    exact Finset.mem_biUnion.mpr ⟨(j,k),Finset.mem_univ _,
      Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hj,hk⟩,rfl⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion W).card := Finset.card_le_card hsub
    _ ≤ ∑ ij, (W ij).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : ι × κ, (r+s) := by
      apply Finset.sum_le_sum
      intro ij _
      exact equal_value_grid_card_of_monotone_pieces (loc ij) (U ij.1) (V ij.2)
        f g a b ha hb (hf ij.1) (hg ij.2) (fun p hp => by
          obtain ⟨hp,hmem⟩ := Finset.mem_filter.mp hp
          exact ⟨hmem.1,hmem.2,he p hp⟩)
    _ = _ := by simp
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_pow_le_choose_of_large {k d : ℕ} (hd : 2*k ≤ d) :
    (d : ℝ)^k ≤ 2^k * k.factorial * d.choose k := by
  have hbase : (d : ℝ) ≤ 2 * ((d+1-k : ℕ) : ℝ) := by
    exact_mod_cast (show d ≤ 2*(d+1-k) by omega)
  have hchoose := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
    (Nat.pow_le_choose (α := ℝ) k d)
  calc
    _ ≤ (2 * ((d+1-k : ℕ) : ℝ))^k := pow_le_pow_left₀ (by positivity) hbase _
    _ = 2^k * ((((d+1-k : ℕ) : ℝ)^k)) := mul_pow _ _ _
    _ ≤ 2^k * ((d.choose k : ℝ) * k.factorial) :=
      mul_le_mul_of_nonneg_left hchoose (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_degrees_le_of_choose_budget {β : Type*} (C : Finset β) (d : β → ℕ)
    (k V : ℕ) (hk : 2 ≤ k) {q : ℝ} (hpq : Real.HolderConjugate (k:ℝ) q)
    (hV : (∑ c ∈ C, (d c).choose k) ≤ V) :
    (∑ c ∈ C, (d c : ℝ)) ≤ 2*(k:ℝ)*C.card +
      (2^k * k.factorial * V : ℝ)^(1/(k:ℝ)) * (C.card:ℝ)^(1/q) := by
  classical
  let high (c : β) : ℝ := if 2*k ≤ d c then d c else 0
  have hhigh (c : β) : 0 ≤ high c := by unfold high; split <;> positivity
  have hd (c : β) : (d c : ℝ) ≤ 2*(k:ℝ) + high c := by
    unfold high
    split_ifs with h
    · linarith only [Nat.cast_nonneg (α := ℝ) k]
    · have h' : (d c : ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show d c ≤ 2*k by omega)
      simpa using h'
  have hpow (c : β) : (high c)^k ≤ (2^k * k.factorial : ℝ) * (d c).choose k := by
    unfold high
    split_ifs with h
    · exact degree_pow_le_choose_of_large h
    · rw [zero_pow (by omega : k ≠ 0)]
      positivity
  have hmom : (∑ c ∈ C, (high c)^(k:ℝ)) ≤ (2^k * k.factorial : ℝ) * V := by
    simp_rw [Real.rpow_natCast]
    calc
      _ ≤ ∑ c ∈ C, (2^k * k.factorial : ℝ) * (d c).choose k :=
        Finset.sum_le_sum fun c _ => hpow c
      _ = (2^k * k.factorial : ℝ) * (∑ c ∈ C, ((d c).choose k : ℝ)) :=
        (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hV) (by positivity)
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := C) (f := high) (g := fun _ => 1)
    hpq (fun c _ => hhigh c) (fun _ _ => zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hH
  calc
    _ ≤ ∑ c ∈ C, (2*(k:ℝ) + high c) := Finset.sum_le_sum fun c _ => hd c
    _ = 2*(k:ℝ)*C.card + ∑ c ∈ C, high c := by
      rw [Finset.sum_add_distrib]
      simp [mul_comm, mul_left_comm]
    _ ≤ _ := by
      apply add_le_add_right
      apply hH.trans
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hhigh _) _)
          hmom (by positivity)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_curve_incidence_bound {α β ι : Type*} [DecidableEq α]
    (G : Finset ι) (S : ι → Finset α) (C : ι → Finset β)
    (I : α → β → Prop) (k K m V : ℕ) (hk : 2 ≤ k)
    {q : ℝ} (hpq : Real.HolderConjugate (k:ℝ) q)
    (hS : ∀ i ∈ G, (S i).card ≤ m)
    (hC : (∑ i ∈ G, (C i).card) ≤ V)
    (hI : ∀ i ∈ G, ∀ T ⊆ S i, T.card = k →
      ((C i).filter fun c => ∀ p ∈ T, I p c).card ≤ K) :
    ((∑ i ∈ G, ∑ c ∈ C i, ((S i).filter fun p => I p c).card : ℕ) : ℝ) ≤
      2*(k:ℝ)*V + (2^k * k.factorial * (G.card * K * m^k : ℕ) : ℝ)^(1/(k:ℝ)) *
        (V:ℝ)^(1/q) := by
  classical
  let d (p : Σ _ : ι, β) : ℕ := ((S p.1).filter fun x => I x p.2).card
  let T := G.sigma C
  have hs (f : (Σ _ : ι, β) → ℕ) : (∑ p ∈ T, f p) = ∑ i ∈ G, ∑ c ∈ C i, f ⟨i,c⟩ := by
    simp only [T,Finset.sum_sigma]
  have hT : T.card ≤ V := by
    simpa only [T,Finset.card_sigma] using hC
  have hchoose : (∑ p ∈ T, (d p).choose k) ≤ G.card * K * m^k := by
    rw [hs]
    calc
      _ ≤ ∑ i ∈ G, (K * m^k) := by
        apply Finset.sum_le_sum
        intro i hi
        exact (curve_incidence_choose_budget (S i) (C i) I k K (hI i hi)).trans
          (Nat.mul_le_mul_left K ((Nat.choose_le_pow _ _).trans
            (Nat.pow_le_pow_left (hS i hi) _)))
      _ = _ := by simp [Nat.mul_assoc]
  have h := sum_degrees_le_of_choose_budget T d k (G.card*K*m^k) hk hpq hchoose
  have hq : 0 ≤ 1/q := by
    exact div_nonneg zero_le_one (zero_le_one.trans (Real.holderConjugate_iff.mp hpq.symm).1.le)
  have hr : (T.card:ℝ) ≤ V := by exact_mod_cast hT
  have hsize : (T.card:ℝ)^(1/q) ≤ (V:ℝ)^(1/q) :=
    Real.rpow_le_rpow (by positivity) hr hq
  have result := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*(k:ℝ)))
    (mul_le_mul_of_nonneg_left hsize (by positivity :
      0 ≤ (2^k * k.factorial * (G.card * K * m^k : ℕ) : ℝ)^(1/(k:ℝ)))))
  rw [← Nat.cast_sum, hs] at result
  exact result
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curve_incidence_of_bounded_blocks {α β ι : Type*} [DecidableEq α] [Fintype ι]
    (S : Finset α) (C : Finset β) (block : α → ι) (I : α → β → Prop)
    (k K m B : ℕ) (hk : 2 ≤ k) {q : ℝ} (hpq : Real.HolderConjugate (k:ℝ) q)
    (hS : ∀ i, (S.filter fun x => block x = i).card ≤ m)
    (hB : ∀ c ∈ C,
      (Finset.univ.filter fun i => ∃ x ∈ S, block x = i ∧ I x c).card ≤ B)
    (hI : ∀ T ⊆ S, T.card = k → (C.filter fun c => ∀ p ∈ T, I p c).card ≤ K) :
    ((∑ c ∈ C, (S.filter fun p => I p c).card : ℕ) : ℝ) ≤
      2*(k:ℝ)*(C.card*B : ℕ) +
        (2^k * k.factorial * (Fintype.card ι * K * m^k : ℕ) : ℝ)^(1/(k:ℝ)) *
        ((C.card*B : ℕ) : ℝ)^(1/q) := by
  classical
  let part (i : ι) := S.filter fun x => block x = i
  let hit (i : ι) (c : β) := ∃ x ∈ S, block x = i ∧ I x c
  let curves (i : ι) := C.filter (hit i)
  have hvisit : (∑ i, (curves i).card) ≤ C.card*B := by
    calc
      _ = ∑ c ∈ C, (Finset.univ.filter fun i => hit i c).card := by
        simp_rw [curves,Finset.card_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _ ∈ C, B := Finset.sum_le_sum (fun c hc => hB c hc)
      _ = _ := by simp
  have hlocal : ∀ i : ι, i ∈ Finset.univ → ∀ T ⊆ part i, T.card = k →
      ((curves i).filter fun c => ∀ p ∈ T, I p c).card ≤ K := by
    intro i _ T hT ht
    refine (Finset.card_le_card ?_).trans (hI T (hT.trans (Finset.filter_subset ..)) ht)
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc,h⟩
    exact Finset.mem_filter.mpr ⟨Finset.filter_subset _ _ hc,h⟩
  have hsum (c : β) : (S.filter fun p => I p c).card =
      ∑ i, ((part i).filter fun p => I p c).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := block) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    simp only [part,Finset.filter_filter,and_comm]
  have htotal : (∑ c ∈ C, (S.filter fun p => I p c).card) =
      ∑ i, ∑ c ∈ curves i, ((part i).filter fun p => I p c).card := by
    simp_rw [hsum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [curves,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : hit i c
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hIpc⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
      exact h ⟨p,hp,hi,hIpc⟩
  rw [htotal]
  simpa only [Finset.card_univ] using
    grouped_curve_incidence_bound Finset.univ part curves I k K m (C.card*B) hk hpq
      (fun i _ => hS i) hvisit hlocal
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem square_card_le_image_mul_equal_pairs {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) :
    S.card^2 ≤ (S.image f).card *
      ((S ×ˢ S).filter fun p => f p.1 = f p.2).card := by
  classical
  let U := S.image f
  let B (z : β) := S.filter fun s => f s = z
  let T := (S ×ˢ S).filter fun p => f p.1 = f p.2
  have hT : T.image (fun p => f p.1) = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem f (mem_product.mp (mem_filter.mp hp).1).1
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨(x,x),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,rfl⟩,rfl⟩
  have hB (z : β) : (T.filter fun p => f p.1 = z) = B z ×ˢ B z := by
    ext p
    simp only [T,B,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨hp,hq⟩,he⟩,hz⟩
      exact ⟨⟨hp,hz⟩,⟨hq,he.symm.trans hz⟩⟩
    · rintro ⟨⟨hp,hz⟩,⟨hq,hz'⟩⟩
      exact ⟨⟨⟨hp,hq⟩,hz.trans hz'.symm⟩,hz⟩
  have hS : S.card = ∑ z ∈ U, (B z).card :=
    card_eq_sum_card_image f S
  have hE : T.card = ∑ z ∈ U, (B z).card^2 := by
    rw [card_eq_sum_card_image (fun p => f p.1) T, hT]
    simp only [hB,card_product,pow_two]
  change S.card^2 ≤ U.card * T.card
  rw [hS,hE]
  exact sq_sum_le_card_mul_sum_sq
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rootGap (R : Finset ℝ) (j : ℕ) : Set ℝ :=
  {x | x ∉ R ∧ (R.filter (· < x)).card = j}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rootGap_ordConnected (R : Finset ℝ) (j : ℕ) :
    (rootGap R j).OrdConnected := by
  classical
  refine ⟨?_⟩
  intro x hx y hy z hz
  change x ∉ R ∧ (R.filter (· < x)).card = j at hx
  change y ∉ R ∧ (R.filter (· < y)).card = j at hy
  change z ∉ R ∧ (R.filter (· < z)).card = j
  have inc {u v : ℝ} (h : u ≤ v) : R.filter (· < u) ⊆ R.filter (· < v) := by
    intro q hq
    obtain ⟨hqR,hqu⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqR,hqu.trans_le h⟩
  have heq : R.filter (· < x) = R.filter (· < y) :=
    Finset.eq_of_subset_of_card_le (inc (hz.1.trans hz.2)) (by rw [hx.2,hy.2])
  refine ⟨?_,le_antisymm ?_ ?_⟩
  · intro hzR
    have hzy : z < y := lt_of_le_of_ne hz.2 (fun h => hy.1 (h ▸ hzR))
    have h : z ∈ R.filter (· < y) := Finset.mem_filter.mpr ⟨hzR,hzy⟩
    rw [← heq] at h
    exact (Finset.mem_filter.mp h).2.not_ge hz.1
  · exact (Finset.card_le_card (inc hz.2)).trans_eq hy.2
  · exact hx.2.symm.trans_le (Finset.card_le_card (inc hz.1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem strictMonoOrAnti_of_continuous_nonzero_derivative
    (I : Set ℝ) (hI : I.OrdConnected) (f g : ℝ → ℝ)
    (hg : ContinuousOn g I) (hf : ∀ x ∈ I, HasDerivAt f (g x) x)
    (hne : ∀ x ∈ I, g x ≠ 0) : StrictMonoOn f I ∨ StrictAntiOn f I := by
  have hconv := convex_iff_ordConnected.mpr hI
  have hcont : ContinuousOn f I := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  by_cases hp : ∃ x ∈ I, 0 < g x
  · obtain ⟨a,ha,hga⟩ := hp
    refine Or.inl (strictMonoOn_of_deriv_pos hconv hcont ?_)
    intro x hx
    have hxI := interior_subset hx
    rw [(hf x hxI).deriv]
    by_contra! hnon
    have hconn : (g '' I).OrdConnected := (hI.isPreconnected.image g hg).ordConnected
    have hzero : 0 ∈ g '' I :=
      hconn.out (Set.mem_image_of_mem g hxI) (Set.mem_image_of_mem g ha) ⟨hnon,hga.le⟩
    obtain ⟨z,hz,hgz⟩ := hzero
    exact hne z hz hgz
  · refine Or.inr (strictAntiOn_of_deriv_neg hconv hcont ?_)
    intro x hx
    have hxI := interior_subset hx
    rw [(hf x hxI).deriv]
    exact lt_of_le_of_ne (le_of_not_gt fun h => hp ⟨x,hxI,h⟩) (hne x hxI)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem monotone_cover_of_finite_exceptions (R : Finset ℝ) (f g : ℝ → ℝ)
    (hg : ContinuousOn g (↑R : Set ℝ)ᶜ)
    (hf : ∀ x ∉ R, HasDerivAt f (g x) x) (hne : ∀ x ∉ R, g x ≠ 0) :
    ∃ U : Fin (R.card+1) ⊕ R → Set ℝ,
      (∀ x, ∃ i, x ∈ U i) ∧ (∀ i, StrictMonoOn f (U i) ∨ StrictAntiOn f (U i)) := by
  classical
  let U : Fin (R.card+1) ⊕ R → Set ℝ :=
    Sum.elim (fun j => rootGap R j.val) (fun x : R => {(x:ℝ)})
  refine ⟨U,?_,?_⟩
  · intro x
    by_cases hx : x ∈ R
    · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩
    · let j : Fin (R.card+1) :=
        ⟨(R.filter (· < x)).card,Nat.lt_succ_of_le (Finset.card_filter_le ..)⟩
      exact ⟨Sum.inl j,hx,rfl⟩
  · intro i
    cases i with
    | inl j =>
      exact strictMonoOrAnti_of_continuous_nonzero_derivative (rootGap R j.val)
        (rootGap_ordConnected R j.val) f g (hg.mono fun _ hx => hx.1)
        (fun x hx => hf x hx.1) (fun x hx => hne x hx.1)
    | inr x =>
      left
      intro y hy z hz hyz
      exact False.elim (hyz.ne (hy.trans hz.symm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_distance_monotone_cover (P Q : Polynomial ℝ) (hQ : Q ≠ 0)
    (hH : P.derivative * Q - P * Q.derivative ≠ 0) :
    ∃ R : Finset ℝ, R.card ≤ Q.natDegree + (P.derivative * Q - P * Q.derivative).natDegree ∧
      ∃ U : Fin (R.card+1) ⊕ R → Set ℝ,
        (∀ x, ∃ i, x ∈ U i) ∧
          ∀ i, StrictMonoOn (fun x => P.eval x / Q.eval x) (U i) ∨
            StrictAntiOn (fun x => P.eval x / Q.eval x) (U i) := by
  classical
  let H := P.derivative * Q - P * Q.derivative
  let R := (Q*H).roots.toFinset
  let g := fun x : ℝ => H.eval x / (Q.eval x)^2
  have hroot (x : ℝ) (hx : x ∉ R) : Q.eval x ≠ 0 ∧ H.eval x ≠ 0 := by
    have he : (Q*H).eval x ≠ 0 := by
      intro he
      exact hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hQ hH)).mpr he))
    simpa only [Polynomial.eval_mul,mul_ne_zero_iff] using he
  have hg : ContinuousOn g (↑R : Set ℝ)ᶜ :=
    H.continuous.continuousOn.div (Q.continuous.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (hroot x hx).1)
  have hf (x : ℝ) (hx : x ∉ R) : HasDerivAt (fun t => P.eval t / Q.eval t) (g x) x := by
    simpa only [g,H,Polynomial.eval_sub,Polynomial.eval_mul] using
      (P.hasDerivAt x).fun_div (Q.hasDerivAt x) (hroot x hx).1
  refine ⟨R,?_,monotone_cover_of_finite_exceptions R _ g hg hf
    (fun x hx => div_ne_zero (hroot x hx).2 (pow_ne_zero _ (hroot x hx).1))⟩
  change ((Q*H).roots.dedup).card ≤ Q.natDegree+H.natDegree
  exact (Multiset.card_le_card (Multiset.dedup_le _)).trans
    ((Polynomial.card_roots' _).trans (Polynomial.natDegree_mul_le ..))
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parabola_affine_norm_rigidity
    {p t a b c d : ℝ} (hp : p ≠ 0) (hb : b = 0) (hshape : d = a^2)
    (hnorm₁ : a^2+c^2-1 = t*p) (hnorm₂ : b^2+d^2-1 = 0)
    (hnorm₁₂ : a*b+c*d = 0) : t = 0 := by
  have hd : d^2 = 1 := by
    rw [hb] at hnorm₂
    linarith only [hnorm₂, (zero_pow (by decide : (2:ℕ) ≠ 0) : (0:ℝ)^2 = 0)]
  have hd' : d = 1 := by
    have h : (d-1)*(d+1) = 0 := by linear_combination hd
    have hpos : 0 < d+1 := by rw [hshape]; positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hpos.ne')
  have hc : c = 0 := by simpa [hb,hd'] using hnorm₁₂
  have ha : a^2 = 1 := hshape.symm.trans hd'
  exact (mul_eq_zero.mp (by simpa [hc,ha] using hnorm₁.symm : t*p = 0)).resolve_right hp
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quadratic_coefficients_of_three_zeros
    {x y z A B C : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A*x^2+B*x+C = 0) (hy : A*y^2+B*y+C = 0) (hz : A*z^2+B*z+C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hxy' : (x-y)*(A*(x+y)+B) = 0 := by linear_combination hx-hy
  have hxz' : (x-z)*(A*(x+z)+B) = 0 := by linear_combination hx-hz
  have h₁ := (mul_eq_zero.mp hxy').resolve_left (sub_ne_zero.mpr hxy)
  have h₂ := (mul_eq_zero.mp hxz').resolve_left (sub_ne_zero.mpr hxz)
  have h₃ : A*(y-z) = 0 := by linear_combination h₁-h₂
  have hA := (mul_eq_zero.mp h₃).resolve_right (sub_ne_zero.mpr hyz)
  have hB : B = 0 := by simpa [hA] using h₁
  exact ⟨hA,hB,by simpa [hA,hB] using hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_distance_hyperbolas_eq_of_three_common_points
    {a b c a' b' c' : ℝ} (hc : c ≠ 0) {u v w : ℝ × ℝ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h : ∀ p : ℝ × ℝ, p = u ∨ p = v ∨ p = w →
      (p.1-a)^2-(p.2-b)^2 = c ∧ (p.1-a')^2-(p.2-b')^2 = c') :
    a = a' ∧ b = b' ∧ c = c' := by
  let A := 2*(a-a')
  let B := 2*(b-b')
  let C := a'^2-a^2+b^2-b'^2+c-c'
  have hline (p : ℝ × ℝ) (hp : p = u ∨ p = v ∨ p = w) : B*p.2 = A*p.1+C := by
    obtain ⟨h₁,h₂⟩ := h p hp
    dsimp [A,B,C]
    linear_combination h₁-h₂
  have hu : u = u ∨ u = v ∨ u = w := Or.inl rfl
  have hv : v = u ∨ v = v ∨ v = w := Or.inr (Or.inl rfl)
  have hw : w = u ∨ w = v ∨ w = w := Or.inr (Or.inr rfl)
  by_cases hb : b = b'
  · by_cases ha : a = a'
    · exact ⟨ha,hb,((h u hu).1).symm.trans (by simpa [ha,hb] using (h u hu).2)⟩
    exfalso
    have hA : A ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr ha)
    have hB : B = 0 := by simp [B,hb]
    have hsame {p q : ℝ × ℝ}
        (hp : p = u ∨ p = v ∨ p = w) (hq : q = u ∨ q = v ∨ q = w) :
        p.1 = q.1 := by
      have he : A*(p.1-q.1) = 0 := by
        have h₁ := hline p hp
        have h₂ := hline q hq
        rw [hB] at h₁ h₂
        linear_combination h₂-h₁
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hA)
    have hrev {p q : ℝ × ℝ} (hne : p ≠ q)
        (hp : p = u ∨ p = v ∨ p = w) (hq : q = u ∨ q = v ∨ q = w) : p.2 ≠ q.2 :=
      fun e => hne (Prod.ext (hsame hp hq) e)
    have hquad (p : ℝ × ℝ) (hp : p = u ∨ p = v ∨ p = w) :
        (-1:ℝ)*p.2^2+(2*b)*p.2+((u.1-a)^2-b^2-c) = 0 := by
      have h₁ := (h p hp).1
      rw [hsame hp hu] at h₁
      linear_combination h₁
    have hzero := (quadratic_coefficients_of_three_zeros
      (hrev huv hu hv) (hrev huw hu hw) (hrev hvw hv hw)
      (hquad u hu) (hquad v hv) (hquad w hw)).1
    norm_num at hzero
  · exfalso
    have hB : B ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hb)
    let m := A/B
    let t := C/B
    have hgraph (p : ℝ × ℝ) (hp : p = u ∨ p = v ∨ p = w) : p.2 = m*p.1+t := by
      apply mul_left_cancel₀ hB
      rw [hline p hp]
      dsimp only [m,t]
      field_simp [hB]
    have hrev {p q : ℝ × ℝ} (hne : p ≠ q)
        (hp : p = u ∨ p = v ∨ p = w) (hq : q = u ∨ q = v ∨ q = w) : p.1 ≠ q.1 := by
      intro e
      exact hne (Prod.ext e (by rw [hgraph p hp,hgraph q hq,e]))
    have hquad (p : ℝ × ℝ) (hp : p = u ∨ p = v ∨ p = w) :
        (1-m^2)*p.1^2+(-2*a-2*m*(t-b))*p.1+(a^2-(t-b)^2-c) = 0 := by
      have h₁ := (h p hp).1
      rw [hgraph p hp] at h₁
      linear_combination h₁
    obtain ⟨hm,ha,ht⟩ := quadratic_coefficients_of_three_zeros
      (hrev huv hu hv) (hrev huw hu hw) (hrev hvw hv hw)
      (hquad u hu) (hquad v hv) (hquad w hw)
    have hm' : m^2 = 1 := by linarith only [hm]
    have ha' : a = -m*(t-b) := by linarith only [ha]
    have hs : a^2 = (t-b)^2 := by rw [ha',mul_pow,neg_sq,hm',one_mul]
    exact hc (by linarith only [ht,hs])
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def squareBranch (a : ℝ) : Bool → Set ℝ
  | false => Set.Iic a
  | true => Set.Ici a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_square_monotone_on_branch (a h : ℝ) (b : Bool) :
    StrictMonoOn (fun x => (x-a)^2+h) (squareBranch a b) ∨
      StrictAntiOn (fun x => (x-a)^2+h) (squareBranch a b) := by
  cases b
  · right
    intro x _ y hy hxy
    change y ≤ a at hy
    have hp : 0 < (y-x)*(2*a-x-y) := mul_pos (sub_pos.mpr hxy) (by linarith)
    nlinarith only [hp]
  · left
    intro x hx y _ hxy
    change a ≤ x at hx
    have hp : 0 < (y-x)*(x+y-2*a) := mul_pos (sub_pos.mpr hxy) (by linarith)
    nlinarith only [hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem squareBranch_cover (a x : ℝ) : ∃ b, x ∈ squareBranch a b := by
  rcases le_total x a with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_square_monotone_pullback {δ : Type*} [LinearOrder δ]
    (c d : ℝ) (z : δ → ℝ) (hz : StrictMono z) (w : Bool) :
    StrictMonoOn (fun p => (z p-c)^2+d) (z ⁻¹' squareBranch c w) ∨
      StrictAntiOn (fun p => (z p-c)^2+d) (z ⁻¹' squareBranch c w) :=
  (shifted_square_monotone_on_branch c d w).imp
    (fun h _ hp _ hq hpq => h hp hq (hz hpq))
    (fun h _ hp _ hq hpq => h hp hq (hz hpq))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_equal_distance_grid_card {α β : Type*} [LinearOrder α] [LinearOrder β]
    {r s : ℕ} (P : Finset (α × β)) (x : α → ℝ) (y : β → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (i : α → Fin r) (j : β → Fin s) (hi : Monotone i) (hj : Monotone j)
    (a b h k : ℝ) (he : ∀ p ∈ P, (x p.1-a)^2+h = (y p.2-b)^2+k) :
    (P.image fun p => (i p.1,j p.2)).card ≤ 4*(r+s) := by
  classical
  simpa using equal_value_grid_card_of_monotone_covers P
    (fun u => x ⁻¹' squareBranch a u) (fun v => y ⁻¹' squareBranch b v)
    (fun p => (x p-a)^2+h) (fun q => (y q-b)^2+k) i j hi hj he
    (fun p _ => squareBranch_cover a (x p.1)) (fun p _ => squareBranch_cover b (y p.2))
    (shifted_square_monotone_pullback a h x hx) (shifted_square_monotone_pullback b k y hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_hyperbola_pin_multiplicity (S : Finset (ℝ × ℝ)) (a b c : ℝ) :
    ((S ×ˢ S).filter fun p => p.1.1 = a ∧ p.2.1 = b ∧ p.2.2^2-p.1.2^2 = c).card ≤
      2*(S.filter fun p => p.1 = a).card := by
  classical
  let T := (S ×ˢ S).filter fun p => p.1.1 = a ∧ p.2.1 = b ∧ p.2.2^2-p.1.2^2 = c
  let U := S.filter fun p => p.1 = a
  let code (p : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × Bool := (p.1,decide (0 ≤ p.2.2))
  calc
    T.card ≤ (U ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn code
      · intro p hp
        obtain ⟨hp,ha,_,_⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1,ha⟩,
          Finset.mem_univ _⟩
      · intro p hp q hq he
        obtain ⟨_,_,hb₁,h₁⟩ := Finset.mem_filter.mp hp
        obtain ⟨_,_,hb₂,h₂⟩ := Finset.mem_filter.mp hq
        have hfirst := congrArg (fun v : (ℝ × ℝ) × Bool => v.1) he
        have hsecond := congrArg (fun v : (ℝ × ℝ) × Bool => v.2) he
        have he₁ : p.1 = q.1 := hfirst
        have he₂ : decide (0 ≤ p.2.2) = decide (0 ≤ q.2.2) := hsecond
        have hsq : p.2.2^2 = q.2.2^2 := by rw [he₁] at h₁; linarith only [h₁,h₂]
        have hd : p.2.2 = q.2.2 := by
          have hmul : (p.2.2-q.2.2)*(p.2.2+q.2.2) = 0 := by linear_combination hsq
          by_cases hpos : 0 ≤ p.2.2
          · have hqpos : 0 ≤ q.2.2 := by simpa [hpos] using he₂.symm
            rcases mul_eq_zero.mp hmul with h | h
            · exact sub_eq_zero.mp h
            · linarith only [h,hpos,hqpos]
          · have hqneg : ¬ 0 ≤ q.2.2 := by simpa [hpos] using he₂.symm
            have hsum : p.2.2 + q.2.2 ≠ 0 := ne_of_lt (add_neg (lt_of_not_ge hpos) (lt_of_not_ge hqneg))
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum)
        exact Prod.ext he₁ (Prod.ext (hb₁.trans hb₂.symm) hd)
    _ = 2*U.card := by simp [Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translated_square_grid_card {α β : Type*} [LinearOrder α] [LinearOrder β]
    {r s : ℕ} (P : Finset (α × β)) (x : α → ℝ) (y : β → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (i : α → Fin r) (j : β → Fin s) (hi : Monotone i) (hj : Monotone j)
    (c d : ℝ) (he : ∀ p ∈ P, (x p.1-c)^2+d = y p.2) :
    (P.image fun p => (i p.1,j p.2)).card ≤ 2*(r+s) := by
  classical
  simpa using equal_value_grid_card_of_monotone_covers P
    (fun u => x ⁻¹' squareBranch c u) (fun _ : Unit => Set.univ)
    (fun a => (x a-c)^2+d) y i j hi hj he
    (fun p _ => squareBranch_cover c (x p.1)) (fun _ _ => ⟨(),Set.mem_univ _⟩)
    (shifted_square_monotone_pullback c d x hx) (fun _ => Or.inl (hy.strictMonoOn _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translated_square_parameters_unique {p q : ℝ × ℝ} (hpq : p ≠ q)
    {c d c' d' : ℝ} (hp : p.2 = (p.1-c)^2+d) (hq : q.2 = (q.1-c)^2+d)
    (hp' : p.2 = (p.1-c')^2+d') (hq' : q.2 = (q.1-c')^2+d') :
    c = c' ∧ d = d' := by
  have hne : p.1 ≠ q.1 := by
    intro he
    exact hpq (Prod.ext he (by rw [hp,hq,he]))
  have hprod : (2*(p.1-q.1))*(c-c') = 0 := by
    linear_combination hp-hp'-hq+hq'
  have hc : c = c' := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)))
  rw [hc] at hp
  exact ⟨hc,by linarith only [hp,hp']⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translated_square_parameters_inj (p q : ℝ × ℝ) (hpq : p ≠ q)
    {g h : ℝ × ℝ} (hpg : p.2 = (p.1-g.1)^2+g.2) (hqg : q.2 = (q.1-g.1)^2+g.2)
    (hph : p.2 = (p.1-h.1)^2+h.2) (hqh : q.2 = (q.1-h.1)^2+h.2) : g = h := by
  obtain ⟨hc,hd⟩ := translated_square_parameters_unique hpq hpg hqg hph hqh
  exact Prod.ext hc hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translated_square_grid_incidence_lower (A C D : Finset ℝ) :
    let X := (A ×ˢ C).image fun p => p.1+p.2
    let Y := (A ×ˢ D).image fun p => p.1^2+p.2
    A.card*C.card*D.card ≤
      (((X ×ˢ Y) ×ˢ (C ×ˢ D)).filter fun q =>
        q.1.2 = (q.1.1-q.2.1)^2+q.2.2).card := by
  classical
  intro X Y
  let F (z : ℝ × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
    ((z.1+z.2.1,z.1^2+z.2.2),z.2)
  rw [Nat.mul_assoc,← Finset.card_product C D,← Finset.card_product A _]
  apply Finset.card_le_card_of_injOn F
  · intro z hz
    obtain ⟨ha,hcd⟩ := Finset.mem_product.mp hz
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    have hx : z.1+z.2.1 ∈ X :=
      Finset.mem_image.mpr ⟨(z.1,z.2.1),Finset.mem_product.mpr ⟨ha,hc⟩,rfl⟩
    have hy : z.1^2+z.2.2 ∈ Y :=
      Finset.mem_image.mpr ⟨(z.1,z.2.2),Finset.mem_product.mpr ⟨ha,hd⟩,rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hcd⟩,by simp [F]⟩
  · intro u _ v _ he
    have hfirst := congrArg (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1) he
    have hsecond := congrArg (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2) he
    have hl : u.1+u.2.1 = v.1+v.2.1 := hfirst
    have hr : u.2 = v.2 := hsecond
    rw [hr] at hl
    exact Prod.ext (add_right_cancel hl) hr
end Diameter100.AlgebraicGeometry

