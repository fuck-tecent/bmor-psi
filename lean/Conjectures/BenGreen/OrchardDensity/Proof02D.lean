import Conjectures.BenGreen.OrchardDensity.Proof02C

noncomputable section
section
namespace OMA.P_Erdos101_erdos_101_R1_H2
namespace H3Campaign.T06
open Set Filter MvPolynomial
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p472 {F : Tripoly} {J : FourPoly} {E : PlanePoly}
    {a : ℂ × ℂ} (hforward : p71 F J) (hslice : Slice J a E)
    {U V : Set ℂ} {ρ h : ℂ → ℂ} {g : ℂ × ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hVn : V.Nonempty)
    (hρ : ∀ y ∈ U, ∃ d ≠ 0, HasDerivAt ρ d y)
    (hg : ∀ y ∈ U, ∀ z ∈ V, ContDiffAt ℂ 1 g (y, z) ∧
      p5 F (g (y, z)) y z ∧ p5 F (g (y, z)) (ρ y) (h z)) :
    ∀ y ∈ U, eval2 E (y, ρ y) = 0 := by
  intro y hy
  obtain ⟨z₀, hz₀⟩ := hVn
  have hparam₁ : DifferentiableAt ℂ (fun t : ℂ => (y, t)) z₀ := by fun_prop
  have hdiff₁ : DifferentiableAt ℂ (fun t => g (y, t)) z₀ :=
    ((hg y hy z₀ hz₀).1.differentiableAt one_ne_zero).comp z₀ hparam₁
  have hi : ((fun t => g (y, t)) '' V).Infinite :=
    p465 hdiff₁ (hV.mem_nhds hz₀) (fun z hz => (hg y hy z hz).2.1)
  obtain ⟨d, hd, hdy⟩ := hρ y hy
  have hs (z : ℂ) (hz : z ∈ V) :
      eval3 (pderiv 1 F) (g (y, z)) (ρ y) (h z) / eval3 (pderiv 0 F) (g (y, z)) (ρ y) (h z) * d =
        eval3 (pderiv 1 F) (g (y, z)) y z / eval3 (pderiv 0 F) (g (y, z)) y z := by
    have hparam₂ : DifferentiableAt ℂ (fun t : ℂ => (t, z)) y := by fun_prop
    have hdiff₂ : DifferentiableAt ℂ (fun t => g (t, z)) y :=
      ((hg y hy z hz).1.differentiableAt one_ne_zero).comp y hparam₂
    apply p437 hdiff₂ hdy
    filter_upwards [hU.mem_nhds hy] with t ht
    exact (hg t ht z hz).2
  rw [hslice (y, ρ y)]
  apply p459 hi
  rintro _ ⟨z, hz, rfl⟩ _ ⟨t, ht, rfl⟩
  exact p457 hforward hd
    (hg y hy z hz).2.1 (hg y hy z hz).2.2 (hg y hy t ht).2.1 (hg y hy t ht).2.2
    (hs z hz) (hs t ht)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proof : H3Campaign.p92 := by
  unfold p92 p54
  intro F K w J hF hforward a E hslice γ δ hγ hδ hproduct
  obtain ⟨U, ρ, hU, hUn, hρ⟩ := p215 hγ
  obtain ⟨V, h, hV, hVn, hh⟩ := p215 hδ
  have hcollision (p : ℂ × ℂ) (hp : p ∈ U ×ˢ V) :
      eval4 w.equation (p.1, ρ p.1) (p.2, h p.2) = 0 :=
    hproduct _ _ (hρ p.1 hp.1).1 (hh p.2 hp.2).1
  obtain ⟨S, g, hS, hSn, hSsub, hg⟩ := p356 w hF hU hV hUn hVn
    (fun y hy => (hρ y hy).2) (fun z hz => (hh z hz).2) hcollision
  obtain ⟨U', V', hU', hV', hU'n, hV'n, hsub⟩ := p239 hS hSn
  obtain ⟨z₀, hz₀⟩ := hV'n
  have hy_mem (y : ℂ) (hy : y ∈ U') : y ∈ U :=
    (hSsub (hsub (show (y, z₀) ∈ U' ×ˢ V' from ⟨hy, hz₀⟩))).1
  have hEg := p472 hforward hslice hU' hV' ⟨z₀, hz₀⟩
    (fun y hy => (hρ y (hy_mem y hy)).2)
    (fun y hy z hz => hg (y, z) (hsub (show (y, z) ∈ U' ×ˢ V' from ⟨hy, hz⟩)))
  exact arc_dvd hγ.1 (p156 hU' hU'n)
    (fun y hy => ⟨(hρ y (hy_mem y hy)).1, hEg y hy⟩)
end
end H3Campaign.T06
namespace H3Campaign.T07
open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators Polynomial Polynomial.Bivariate
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p129 : Function.Injective p1 := by
  intro a b h
  exact Prod.ext (Complex.ofReal_injective (congrArg Prod.fst h))
    (Complex.ofReal_injective (congrArg Prod.snd h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def coords (p : ℂ × ℂ) : Fin 2 → ℂ := ![p.1, p.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p187 : Function.Injective coords := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p246 {P Q : PlanePoly} (h : ∀ p, eval2 P p = eval2 Q p) :
    P = Q := by
  apply MvPolynomial.funext
  intro v
  have hv : coords (v 0, v 1) = v := by funext i; fin_cases i <;> rfl
  have he := h (v 0, v 1)
  change eval (coords (v 0, v 1)) P = eval (coords (v 0, v 1)) Q at he
  rwa [hv] at he
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p100 {P Q : PlanePoly} {p : ℂ × ℂ}
    (h : P ∣ Q) (hp : eval2 P p = 0) : eval2 Q p = 0 := by
  obtain ⟨R, rfl⟩ := h
  change eval (coords p) P = 0 at hp
  change eval (coords p) (P * R) = 0
  rw [map_mul, hp, zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p93 {P : PlanePoly} (hP : P ≠ 0)
    (B : Finset ℝ) (S : Finset Pair) (hS : S ⊆ B ×ˢ B)
    (hz : ∀ b ∈ S, eval2 P (p1 b) = 0) :
    S.card ≤ P.totalDegree * (B.card + B.card) := by
  classical
  let D := B.image Complex.ofReal
  have hd : D.card = B.card := card_image_of_injective _ Complex.ofReal_injective
  rw [← hd]
  refine (card_le_card_of_injOn p1 ?_ p129.injOn).trans
    (H3Polynomial.p167 hP D D)
  intro b hb
  have hb' := mem_product.mp (hS hb)
  exact mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_image_of_mem _ hb'.1, mem_image_of_mem _ hb'.2⟩, hz b hb⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p319 {F : Tripoly} {K L n : ℕ} (w : p6 F K)
    (E : PlanePoly) (hE : E ≠ 0) (hEL : E.totalDegree ≤ L)
    {A B C : Finset ℝ} {T : Finset Triple} (hB : B.card ≤ n) (hC : C.card ≤ n)
    (hT : Admissible w T) :
    incidences (B ×ˢ B) (p13 A C T) ≤
      (4 * L * K) * n ^ 2 + incidences (p50 B E) (p13 A C T) := by
  classical
  let row := p13 A C T
  let deleted := (B ×ˢ B).filter fun b => eval2 E (p1 b) = 0
  have hcount : deleted.card ≤ L * (n + n) :=
    (p93 hE B deleted (filter_subset ..)
      (fun _ hb => (mem_filter.mp hb).2)).trans
      (Nat.mul_le_mul hEL (Nat.add_le_add hB hB))
  have hrow (b : Pair) : (row b).card ≤ K * (n + n) := by
    rcases (row b).eq_empty_or_nonempty with he | hn
    · simp [he]
    obtain ⟨P, hP, hPd, hz⟩ := p181 w hT hn
    exact (p93 hP C (row b)
      (fun _ hc => (p66.mp hc).1) hz).trans
      (Nat.mul_le_mul hPd (Nat.add_le_add hC hC))
  have hsplit : incidences deleted row + incidences (p50 B E) row =
      incidences (B ×ˢ B) row := by
    exact sum_filter_add_sum_filter_not (B ×ˢ B)
      (fun b => eval2 E (p1 b) = 0) (fun b => (row b).card)
  rw [← hsplit]
  apply Nat.add_le_add_right
  calc
    incidences deleted row ≤ ∑ _b ∈ deleted, K * (n + n) :=
      sum_le_sum (fun b _ => hrow b)
    _ = deleted.card * (K * (n + n)) := by simp
    _ ≤ (L * (n + n)) * (K * (n + n)) := Nat.mul_le_mul_right _ hcount
    _ = (4 * L * K) * n ^ 2 := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p175 {T : Finset Triple} {d : ℕ}
    (hf : p22 T d) (S : Finset ℝ) (y z zp : ℝ)
    (hS : ∀ yp ∈ S, ∃ x, (x, y, z) ∈ T ∧ (x, yp, zp) ∈ T) :
    S.card ≤ d ^ 2 := by
  classical
  let X := (T.filter fun t => t.2.1 = y ∧ t.2.2 = z).image Prod.fst
  let fibre (x : ℝ) := (T.filter fun t => t.1 = x ∧ t.2.2 = zp).image fun t => t.2.1
  have hX : X.card ≤ d := card_image_le.trans (hf.2.2 y z)
  have hsub : S ⊆ X.biUnion fibre := by
    intro yp hyp
    obtain ⟨x, hx, hxp⟩ := hS yp hyp
    exact mem_biUnion.mpr ⟨x, mem_image_of_mem _ (mem_filter.mpr ⟨hx, rfl, rfl⟩),
      mem_image_of_mem _ (mem_filter.mpr ⟨hxp, rfl, rfl⟩)⟩
  calc
    S.card ≤ (X.biUnion fibre).card := card_le_card hsub
    _ ≤ X.card * d := card_biUnion_le_card_mul _ _ _ (fun x _ =>
      card_image_le.trans (hf.2.1 x zp))
    _ ≤ d ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right d hX
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p279 {A C : Finset ℝ} {T : Finset Triple} {d : ℕ}
    (hf : p22 T d) (S : Finset Pair) (c : Pair)
    (hrow : ∀ b ∈ S, c ∈ p13 A C T b) :
    (∀ y : ℂ, (∀ b ∈ S, (b.1 : ℂ) = y) → S.card ≤ d ^ 2) ∧
      (∀ y : ℂ, (∀ b ∈ S, (b.2 : ℂ) = y) → S.card ≤ d ^ 2) := by
  classical
  rcases S.eq_empty_or_nonempty with he | ⟨b₀, hb₀⟩
  · simp [he]
  constructor
  · intro y hy
    have hfix (b : Pair) (hb : b ∈ S) : b.1 = b₀.1 :=
      Complex.ofReal_injective ((hy b hb).trans (hy b₀ hb₀).symm)
    rw [← card_image_of_injOn (f := Prod.snd) (s := S)
      (fun b hb b' hb' e => Prod.ext ((hfix b hb).trans (hfix b' hb').symm) e)]
    apply p175 hf _ b₀.1 c.1 c.2
    intro yp hyp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hyp
    obtain ⟨_, x, _, h₁, h₂⟩ := p66.mp (hrow b hb)
    exact ⟨x, hfix b hb ▸ h₁, h₂⟩
  · intro y hy
    have hfix (b : Pair) (hb : b ∈ S) : b.2 = b₀.2 :=
      Complex.ofReal_injective ((hy b hb).trans (hy b₀ hb₀).symm)
    rw [← card_image_of_injOn (f := Prod.fst) (s := S)
      (fun b hb b' hb' e => Prod.ext e ((hfix b hb).trans (hfix b' hb').symm))]
    apply p175 hf _ b₀.2 c.2 c.1
    intro yp hyp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hyp
    obtain ⟨_, x, _, h₁, h₂⟩ := p66.mp (hrow b hb)
    exact ⟨x, hfix b hb ▸ h₂, h₁⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p74 {F : Tripoly} {K : ℕ} (w : p6 F K)
    {A C : Finset ℝ} {T : Finset Triple} (hT : Admissible w T) {b c : Pair}
    (hc : c ∈ p13 A C T b) :
    (p1 c).1 ∉ w.badZ ∧ (p1 c).2 ∉ w.badZ ∧
      eval2 (w.dual (p1 c)) (p1 b) = 0 := by
  obtain ⟨_, x, _, h₁, h₂⟩ := p66.mp hc
  have h₁' := hT (x, b.1, c.1) h₁
  have h₂' := hT (x, b.2, c.2) h₂
  refine ⟨h₁'.2.2.1, h₂'.2.2.1, ?_⟩
  rw [w.dual_eval]
  exact (w.exact (p1 b) (p1 c) h₁'.2.2.2 h₂'.2.2.2).mpr
    ⟨(x : ℂ), w.regular x b.1 c.1 h₁'.2.2.2 h₁'.1,
      w.regular x b.2 c.2 h₂'.2.2.2 h₂'.1⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def swapPlane : PlanePoly ≃ₐ[ℂ] PlanePoly :=
  renameEquiv ℂ (Equiv.swap 0 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p103 (P : PlanePoly) (x y : ℂ) :
    eval2 (swapPlane P) (x, y) = eval2 P (y, x) := by
  change eval (coords (x, y)) (rename (Equiv.swap 0 1) P) = eval (coords (y, x)) P
  rw [eval_rename]
  have h : coords (x, y) ∘ Equiv.swap 0 1 = coords (y, x) := by
    funext i
    fin_cases i <;> rfl
  rw [h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p134 (P : PlanePoly) :
    (swapPlane P).degreeOf 0 = P.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
  exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sectionX (P : PlanePoly) (y : ℂ) : ℂ[X] :=
  (bivariate ℂ P).map (Polynomial.evalRingHom y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p78 (P : PlanePoly) (x y : ℂ) :
    (sectionX P y).eval x = eval2 P (x, y) := by
  exact (Polynomial.map_evalRingHom_eval y x (bivariate ℂ P)).trans (p38 P y x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p466 {P : PlanePoly} (hP : Irreducible P)
    (hd : P.degreeOf 0 ≠ 0) (y : ℂ) : sectionX P y ≠ 0 :=
  p253 (hP.map (bivariate ℂ).toMulEquiv)
    ((p67 P).trans_ne hd) y
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p102 {p : ℂ[X]} (hp : p ≠ 0) {x : ℂ}
    (hx : x ∉ p.roots.toFinset) : p.eval x ≠ 0 :=
  fun h => hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p208 {P : PlanePoly} (hP : NonAxis P) (S U : Finset ℂ) :
    ∃ b : ℂ × ℂ, eval2 P b = 0 ∧ b.1 ∉ S ∧ b.2 ∉ U := by
  classical
  let p := bivariate ℂ P
  have hd : p.natDegree ≠ 0 := (p67 P).trans_ne hP.2.1.ne'
  let q := sectionX (swapPlane P)
  have hq (x : ℂ) : q x ≠ 0 :=
    p466 (hP.1.map swapPlane.toMulEquiv)
      ((p134 P).trans_ne hP.2.2.ne') x
  let bad := (U ∪ p.leadingCoeff.roots.toFinset) ∪ S.biUnion fun x => (q x).roots.toFinset
  obtain ⟨y, hy⟩ := bad.finite_toSet.exists_notMem
  have hp : p ≠ 0 := (hP.1.map (bivariate ℂ).toMulEquiv).ne_zero
  have hlead : p.leadingCoeff.eval y ≠ 0 := p102
    (Polynomial.leadingCoeff_ne_zero.mpr hp)
    (fun hy' => hy (mem_union_left _ (mem_union_right _ hy')))
  have hdegree : (sectionX P y).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (Or.inl hlead)
  have hdegree' : (sectionX P y).degree ≠ 0 := by
    intro h
    exact hd (hdegree.symm.trans (by simp [Polynomial.natDegree, h]))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (sectionX P y) hdegree'
  have hz : eval2 P (x, y) = 0 := (p78 P x y).symm.trans hx
  refine ⟨(x, y), hz, ?_, fun hy' => hy (mem_union_left _ (mem_union_left _ hy'))⟩
  intro hxS
  have hx' : (q x).eval y = 0 :=
    (p78 (swapPlane P) y x).trans ((p103 P y x).trans hz)
  exact hy (mem_union_right _
    (mem_biUnion.mpr ⟨x, hxS, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hq x)).mpr hx')⟩))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p171 {P : PlanePoly} (hi : Irreducible P)
    (hd : P.degreeOf 0 = 0) : ∃ y : ℂ, ∀ b : ℂ × ℂ, eval2 P b = 0 ↔ b.2 = y := by
  let p := bivariate ℂ P
  let q := p.coeff 0
  have he : p = Polynomial.C q :=
    Polynomial.eq_C_of_natDegree_eq_zero ((p67 P).trans hd)
  have hp : Irreducible (Polynomial.C q) := he ▸ hi.map (bivariate ℂ).toMulEquiv
  have hq : Irreducible q := by
    refine ⟨fun hu => hp.not_isUnit (hu.map Polynomial.C), ?_⟩
    intro a b hab
    have h : Polynomial.C q = Polynomial.C a * Polynomial.C b := by rw [← map_mul, hab]
    simpa only [Polynomial.isUnit_C] using hp.isUnit_or_isUnit h
  have hs (x y : ℂ) : eval2 P (x, y) = q.eval y := by
    change eval ![x, y] P = q.eval y
    rw [← p38 P y x]
    change p.evalEval y x = _
    rw [he, Polynomial.evalEval_C]
  refine ⟨-(q.coeff 0) / q.leadingCoeff, fun b => ?_⟩
  have hlead := Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero
  have hlin : q.eval b.2 = q.leadingCoeff * b.2 + q.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible ℂ hq)]
    simp
  rw [show b = (b.1, b.2) from rfl, hs, hlin, eq_div_iff hlead]
  constructor <;> intro h <;> linear_combination h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p176 {P : PlanePoly} (hi : Irreducible P) (ha : ¬ NonAxis P) :
    (∃ y : ℂ, ∀ b : ℂ × ℂ, eval2 P b = 0 ↔ b.1 = y) ∨
    (∃ y : ℂ, ∀ b : ℂ × ℂ, eval2 P b = 0 ↔ b.2 = y) := by
  by_cases h : P.degreeOf 0 = 0
  · exact Or.inr (p171 hi h)
  have hd : P.degreeOf 1 = 0 := by
    by_contra hn
    exact ha ⟨hi, Nat.pos_of_ne_zero h, Nat.pos_of_ne_zero hn⟩
  obtain ⟨y, hy⟩ := p171 (P := swapPlane P) (hi.map swapPlane.toMulEquiv)
    ((p134 P).trans hd)
  exact Or.inl ⟨y, fun b => by simpa only [p103] using hy (b.2, b.1)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p111 : Fin 4 → MvPolynomial (Fin 2) PlanePoly :=
  ![C (X 0), C (X 1), X 0, X 1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p47 : FourPoly →+* MvPolynomial (Fin 2) PlanePoly :=
  eval₂Hom (C.comp C) p111
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p439 (P : FourPoly) :
    (p47 P).totalDegree ≤ P.totalDegree := by
  have hv (i : Fin 4) : (p111 i).totalDegree ≤ 1 := by
    fin_cases i <;> simp [p111]
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [p47, eval₂Hom_monomial, RingHom.comp_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum ?_).trans (le_totalDegree hm))
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hv i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p440 (P : FourPoly) (b c : ℂ × ℂ) :
    eval2 (eval (fun i => C (coords c i)) (p47 P)) b = eval4 P b c := by
  let φ : FourPoly →+* ℂ :=
    (eval (coords b)).comp ((eval (fun i => C (coords c i))).comp p47)
  have hφ : φ = eval ![b.1, b.2, c.1, c.2] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ, p47]
    · intro i
      fin_cases i <;> simp [φ, p47, p111, coords]
  exact RingHom.congr_fun hφ P
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p325 {F : Tripoly} {K : ℕ} (w : p6 F K)
    (c : ℂ × ℂ) :
    eval (fun i => C (coords c i)) (p47 w.equation) = w.dual c := by
  apply p246
  intro b
  exact (p440 w.equation b c).trans (w.dual_eval b c).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p323 {F : Tripoly} {K : ℕ} (w : p6 F K)
    (γ : PlanePoly) :
    ∃ Q : Finset PlanePoly, (∀ q ∈ Q, q.totalDegree ≤ K) ∧
      ∀ c : ℂ × ℂ, (γ ∣ w.dual c) ↔ ∀ q ∈ Q, eval2 q c = 0 := by
  obtain ⟨Q, hdeg, hQ⟩ :=
    p380 (K := ℂ) γ (p47 w.equation)
  refine ⟨Q, fun q hq => (hdeg q hq).trans ((p439 w.equation).trans w.degree), ?_⟩
  intro c
  have hc := hQ (coords c)
  change (γ ∣ eval (fun i => C (coords c i)) (p47 w.equation)) ↔
    ∀ q ∈ Q, eval2 q c = 0 at hc
  rwa [p325] at hc
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p371 {F : Tripoly} {K : ℕ} (w : p6 F K)
    {γ : PlanePoly} (hγ : NonAxis γ) (Q : Finset PlanePoly)
    (hQ : ∀ c, (γ ∣ w.dual c) ↔ ∀ q ∈ Q, eval2 q c = 0) :
    ∃ q ∈ Q, q ≠ 0 := by
  by_contra! h
  obtain ⟨b, hb, hy, hyp⟩ := p208 hγ w.badY w.badY
  apply w.primal_ne b hy hyp
  apply p246
  intro c
  have hdvd : γ ∣ w.dual c := (hQ c).mpr (fun q hq => by simp [h q hq, eval2])
  rw [w.primal_eval, ← w.dual_eval, p100 hdvd hb]
  exact (map_zero (eval (coords c))).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p493 {F : Tripoly} {K : ℕ} (w : p6 F K)
    {γ δ : PlanePoly} {Q : Finset PlanePoly}
    (hQ : ∀ c, (γ ∣ w.dual c) ↔ ∀ q ∈ Q, eval2 q c = 0)
    (hδ : ∀ q ∈ Q, δ ∣ q) :
    ∀ b c, eval2 γ b = 0 → eval2 δ c = 0 → eval4 w.equation b c = 0 := by
  intro b c hb hc
  have hd : γ ∣ w.dual c :=
    (hQ c).mpr (fun q hq => p100 (hδ q hq) hc)
  rw [← w.dual_eval]
  exact p100 hd hb
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p104 (F : Tripoly) (p q r : ℂ[X]) (t : ℂ) :
    (MvPolynomial.aeval ![p, q, r] F).eval t = eval3 F (p.eval t) (q.eval t) (r.eval t) := by
  let φ : Tripoly →+* ℂ :=
    (Polynomial.evalRingHom t).comp (MvPolynomial.aeval ![p, q, r]).toRingHom
  have hφ : φ = eval ![p.eval t, q.eval t, r.eval t] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ, Polynomial.algebraMap_eq]
    · intro i
      fin_cases i <;> simp [φ]
  exact RingHom.congr_fun hφ F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p211 {F : Tripoly} {K : ℕ}
    (w : p6 F K) {γ : PlanePoly} (hγ : NonAxis γ) (z : ℂ) (hz : z ∉ w.badZ) :
    ∃ b : ℂ × ℂ, eval2 γ b = 0 ∧ b.2 ∉ w.badY ∧ eval2 w.guard (b.1, z) ≠ 0 ∧
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C b.1, Polynomial.C z] F : ℂ[X]) ≠ 0 := by
  classical
  let g := sectionX w.guard z
  let p : ℂ[X] := MvPolynomial.aeval ![Polynomial.C (0 : ℂ), Polynomial.X, Polynomial.C z] F
  have hg : g ≠ 0 := by
    obtain ⟨y, hy⟩ := (w.goodZ z hz).1
    intro h
    apply hy
    rw [← p78]
    change g.eval y = 0
    simp [h]
  have hp : p ≠ 0 := by
    obtain ⟨y, hy⟩ := (w.goodZ z hz).2 0
    intro h
    have hh : p.eval y = 0 := by simp [h]
    exact hy (by simpa only [p, p104, Polynomial.eval_X, Polynomial.eval_C] using hh)
  obtain ⟨b, hb, hbf, hby⟩ := p208 hγ
    (w.badY ∪ (g.roots.toFinset ∪ p.roots.toFinset)) w.badY
  have hg' : g.eval b.1 ≠ 0 :=
    p102 hg (fun h => hbf (mem_union_right _ (mem_union_left _ h)))
  have hp' : p.eval b.1 ≠ 0 :=
    p102 hp (fun h => hbf (mem_union_right _ (mem_union_right _ h)))
  refine ⟨b, hb, hby, (p78 w.guard b.1 z) ▸ hg', ?_⟩
  intro h
  apply hp'
  have hh := congrArg (Polynomial.eval (0 : ℂ)) h
  simpa only [p, p104, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero]
    using hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p212 {F : Tripoly} {K : ℕ}
    (w : p6 F K) (b : ℂ × ℂ) (hy : b.2 ∉ w.badY) (z : ℂ)
    (hx : (MvPolynomial.aeval ![Polynomial.X, Polynomial.C b.1, Polynomial.C z] F : ℂ[X]) ≠ 0) :
    ∃ zp : ℂ, eval2 w.guard (b.2, zp) ≠ 0 ∧
      ¬ ∃ x, eval3 F x b.1 z = 0 ∧ eval3 F x b.2 zp = 0 := by
  classical
  let p : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C b.1, Polynomial.C z] F
  let q (x : ℂ) : ℂ[X] := MvPolynomial.aeval ![Polynomial.C x, Polynomial.C b.2, Polynomial.X] F
  let g := sectionX (swapPlane w.guard) b.2
  have hg_eval (zp : ℂ) : g.eval zp = eval2 w.guard (b.2, zp) :=
    (p78 _ _ _).trans (p103 _ _ _)
  have hg : g ≠ 0 := by
    obtain ⟨zp, hzp⟩ := (w.goodY b.2 hy).1
    intro h
    apply hzp
    rw [← hg_eval, h, Polynomial.eval_zero]
  have hq_eval (x zp : ℂ) : (q x).eval zp = eval3 F x b.2 zp := by
    simp only [q, p104, Polynomial.eval_X, Polynomial.eval_C]
  have hq (x : ℂ) : q x ≠ 0 := by
    obtain ⟨zp, hzp⟩ := (w.goodY b.2 hy).2 x
    intro h
    apply hzp
    rw [← hq_eval, h, Polynomial.eval_zero]
  let S := g.roots.toFinset ∪ p.roots.toFinset.biUnion (fun x => (q x).roots.toFinset)
  obtain ⟨zp, hzp⟩ := S.finite_toSet.exists_notMem
  refine ⟨(zp : ℂ), hg_eval zp ▸ p102 hg
    (fun h => hzp (mem_union_left _ h)), ?_⟩
  rintro ⟨x, h₁, h₂⟩
  have hr₁ : p.eval x = 0 := by
    simpa only [p, p104, Polynomial.eval_X, Polynomial.eval_C] using h₁
  have hr₂ : (q x).eval zp = 0 := (hq_eval x zp).trans h₂
  exact hzp (mem_union_right _ (mem_biUnion.mpr ⟨x,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hx).mpr hr₁),
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hq x)).mpr hr₂)⟩))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p172 {F : Tripoly} {K : ℕ} (w : p6 F K)
    {γ : PlanePoly} (hγ : NonAxis γ) (z : ℂ) (hz : z ∉ w.badZ) :
    (∃ b zp, eval2 γ b = 0 ∧ eval4 w.equation b (z, zp) ≠ 0) ∧
    (∃ b zp, eval2 γ b = 0 ∧ eval4 w.equation b (zp, z) ≠ 0) := by
  constructor
  · obtain ⟨b, hb, hy, hg, hf⟩ := p211 w hγ z hz
    obtain ⟨zp, hgp, hn⟩ := p212 w b hy z hf
    refine ⟨b, zp, hb, fun he => hn ?_⟩
    obtain ⟨x, hx, hxp⟩ := (w.exact b (z, zp) hg hgp).mp he
    exact ⟨x, hx.1, hxp.1⟩
  · have hswap : NonAxis (swapPlane γ) := by
      refine ⟨hγ.1.map swapPlane.toMulEquiv, (p134 γ).symm ▸ hγ.2.2, ?_⟩
      have e := degreeOf_rename_of_injective (p := γ) (Equiv.swap (0 : Fin 2) 1).injective 0
      change (swapPlane γ).degreeOf 1 = γ.degreeOf 0 at e
      exact e.symm ▸ hγ.2.1
    obtain ⟨b, hb, hy, hg, hf⟩ := p211 w hswap z hz
    obtain ⟨zp, hgp, hn⟩ := p212 w b hy z hf
    refine ⟨(b.2, b.1), zp, ?_, fun he => hn ?_⟩
    · rw [p103] at hb
      exact hb
    obtain ⟨x, hxp, hx⟩ := (w.exact (b.2, b.1) (zp, z) hgp hg).mp he
    exact ⟨x, hx.1, hxp.1⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p273 {F : Tripoly} {K : ℕ} (w : p6 F K)
    {E γ δ : PlanePoly} (hsep : p54 w E) (hγ : NonAxis γ) (hne : ¬ γ ∣ E)
    {Q : Finset PlanePoly} (hQ : ∀ c, (γ ∣ w.dual c) ↔ ∀ q ∈ Q, eval2 q c = 0)
    (hi : Irreducible δ) (hδ : ∀ q ∈ Q, δ ∣ q) (c : ℂ × ℂ)
    (hc₁ : c.1 ∉ w.badZ) (hc₂ : c.2 ∉ w.badZ) :
    eval2 δ c ≠ 0 := by
  intro hc
  have hprod := p493 w hQ hδ
  by_cases hδa : NonAxis δ
  · exact hne (hsep γ δ hγ hδa hprod)
  rcases p176 hi hδa with ⟨z, hz⟩ | ⟨z, hz⟩
  · have hzgood : z ∉ w.badZ := (hz c).mp hc ▸ hc₁
    obtain ⟨b, zp, hb, he⟩ := (p172 w hγ z hzgood).1
    exact he (hprod b (z, zp) hb ((hz (z, zp)).mpr rfl))
  · have hzgood : z ∉ w.badZ := (hz c).mp hc ▸ hc₂
    obtain ⟨b, zp, hb, he⟩ := (p172 w hγ z hzgood).2
    exact he (hprod b (zp, z) hb ((hz (zp, z)).mpr rfl))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p278 {F : Tripoly} {K : ℕ} (w : p6 F K)
    {E γ : PlanePoly} (hsep : p54 w E) (hγ : NonAxis γ) (hne : ¬ γ ∣ E)
    (S : Finset Pair)
    (hS : ∀ c ∈ S, (p1 c).1 ∉ w.badZ ∧ (p1 c).2 ∉ w.badZ ∧
      γ ∣ w.dual (p1 c)) :
    S.card ≤ K * (2 * K ^ 3) := by
  classical
  obtain ⟨Q, hd, hQ⟩ := p323 w γ
  obtain ⟨q, hq, hqn⟩ := p371 w hγ Q hQ
  let f := coords ∘ p1
  let V := S.image f
  have hzero (g : PlanePoly) (hg : g ∈ Q) (v : Fin 2 → ℂ) (hv : v ∈ V) : eval v g = 0 := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    exact ((hQ _).mp (hS c hc).2.2) g hg
  have hbound := p122 q K hqn (hd q hq) Q hd V
    (hzero q hq) hzero (by
      intro δ hi _ hdiv v hv
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
      exact p273 w hsep hγ hne hQ hi hdiv (p1 c)
        (hS c hc).1 (hS c hc).2.1)
  rw [show V.card = S.card from
    card_image_of_injective _ (p187.comp p129)] at hbound
  exact hbound.trans (Nat.mul_le_mul_right _ (hd q hq))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p145 (P : PlanePoly) (hP : P ≠ 0) :
    ∃ fs : Finset PlanePoly, fs.card ≤ P.totalDegree ∧
      (∀ q ∈ fs, Irreducible q ∧ q ∣ P) ∧
      ∀ p : ℂ × ℂ, eval2 P p = 0 → ∃ q ∈ fs, eval2 q p = 0 := by
  classical
  by_cases hu : IsUnit P
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro p hp
    exact ((hu.map (eval (coords p))).ne_zero hp).elim
  obtain ⟨q, hq, R, hPR⟩ := WfDvdMonoid.exists_irreducible_factor hu hP
  have hR : R ≠ 0 := fun h => hP (by simp [hPR, h])
  have hd : P.totalDegree = q.totalDegree + R.totalDegree := by
    rw [hPR, totalDegree_mul_of_isDomain hq.ne_zero hR]
  have hpos : 0 < q.totalDegree := by
    by_contra! hn
    have he := totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
    apply hq.not_isUnit
    rw [he]
    apply IsUnit.map (MvPolynomial.C : ℂ →+* PlanePoly)
    rw [isUnit_iff_ne_zero]
    intro hc
    exact hq.ne_zero (he.trans (by rw [hc, map_zero]))
  obtain ⟨fs, hcard, hfs, hz⟩ := p145 R hR
  refine ⟨insert q fs, (card_insert_le _ _).trans (by omega), ?_, ?_⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf'
    · exact ⟨hq, R, hPR⟩
    exact ⟨(hfs f hf').1, (hfs f hf').2.trans (hPR ▸ dvd_mul_left R q)⟩
  intro p hp
  change eval (coords p) P = 0 at hp
  rw [hPR, map_mul] at hp
  rcases mul_eq_zero.mp hp with hqp | hRp
  · exact ⟨q, mem_insert_self _ _, hqp⟩
  obtain ⟨f, hf, hfp⟩ := hz p hRp
  exact ⟨f, mem_insert_of_mem hf, hfp⟩
termination_by P.totalDegree
decreasing_by omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p290 {P Q : PlanePoly} {K : ℕ} (hP : Irreducible P)
    (hQ : Irreducible Q) (hne : ¬ Associated P Q) (hPd : P.totalDegree ≤ K)
    (hQd : Q.totalDegree ≤ K)
    (S : Finset Pair)
    (hS : ∀ b ∈ S, eval2 P (p1 b) = 0 ∧ eval2 Q (p1 b) = 0) :
    S.card ≤ K * K := by
  classical
  let f := coords ∘ p1
  have h := p284 hP hQ hne (S.image f) (by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    exact hS b hb)
  rw [card_image_of_injective _ (p187.comp p129)] at h
  exact h.trans (Nat.mul_le_mul hPd hQd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p291 {P Q : PlanePoly} {K : ℕ} (hP : Irreducible P)
    (hQ : Q ≠ 0) (hdiv : ¬ P ∣ Q) (hPd : P.totalDegree ≤ K) (hQd : Q.totalDegree ≤ K)
    (S : Finset Pair)
    (hS : ∀ b ∈ S, eval2 P (p1 b) = 0 ∧ eval2 Q (p1 b) = 0) :
    S.card ≤ K ^ 3 := by
  classical
  obtain ⟨fs, hcount, hfs, hcover⟩ := p145 Q hQ
  let hits (q : PlanePoly) := S.filter fun b => eval2 q (p1 b) = 0
  have hsub : S ⊆ fs.biUnion hits := by
    intro b hb
    obtain ⟨q, hq, hqb⟩ := hcover (p1 b) (hS b hb).2
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hb, hqb⟩⟩
  have hhits (q : PlanePoly) (hq : q ∈ fs) : (hits q).card ≤ K * K := by
    obtain ⟨hi, hdvd⟩ := hfs q hq
    have hne : ¬ Associated P q := fun ha => hdiv (ha.dvd.trans hdvd)
    have hqd := (totalDegree_le_of_dvd_of_isDomain hdvd hQ).trans hQd
    apply p290 hP hi hne hPd hqd (hits q)
    intro b hb
    obtain ⟨hbS, hbq⟩ := mem_filter.mp hb
    exact ⟨(hS b hbS).1, hbq⟩
  calc
    S.card ≤ (fs.biUnion hits).card := card_le_card hsub
    _ ≤ fs.card * (K * K) := card_biUnion_le_card_mul _ _ _ hhits
    _ ≤ K ^ 3 := by
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
        Nat.mul_le_mul_right (K * K) (hcount.trans hQd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p324 {F : Tripoly} {K : ℕ} (w : p6 F K) (c : Pair) :
    ∃ fs : Finset PlanePoly, fs.card ≤ K ∧ (∀ γ ∈ fs, Irreducible γ ∧ γ.totalDegree ≤ K) ∧
      (w.dual (p1 c) ≠ 0 → ∀ b, eval2 (w.dual (p1 c)) b = 0 →
        ∃ γ ∈ fs, eval2 γ b = 0) := by
  by_cases h : w.dual (p1 c) = 0
  · exact ⟨∅, by simp, by simp, fun hn => (hn h).elim⟩
  obtain ⟨fs, hc, hfs, hz⟩ := p145 _ h
  refine ⟨fs, hc.trans (w.dual_degree _), ?_, fun _ => hz⟩
  intro γ hγ
  obtain ⟨hi, hd⟩ := hfs γ hγ
  exact ⟨hi, (totalDegree_le_of_dvd_of_isDomain hd h).trans (w.dual_degree _)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p159 {F : Tripoly} {K : ℕ} (w : p6 F K) (E : PlanePoly)
    (I P : Finset Pair) (row : Pair → Finset Pair) (γ : PlanePoly) : Finset Pair :=
  P.filter fun c => NonAxis γ ∧ ¬ γ ∣ E ∧ (∃ b ∈ I, c ∈ row b) ∧ γ ∣ w.dual (p1 c)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p295 {F : Tripoly} {K : ℕ} (w : p6 F K)
    {E : PlanePoly} (hsep : p54 w E) {A C : Finset ℝ} {T : Finset Triple}
    (hT : Admissible w T) (I : Finset Pair) (γ : PlanePoly) :
    (p159 w E I (C ×ˢ C) (p13 A C T) γ).card ≤ K * (2 * K ^ 3) := by
  classical
  let S := p159 w E I (C ×ˢ C) (p13 A C T) γ
  rcases S.eq_empty_or_nonempty with he | ⟨c, hc⟩
  · change S.card ≤ _
    simp [he]
  obtain ⟨_, hγ, hne, _, _⟩ := mem_filter.mp hc
  refine p278 w hsep hγ hne S ?_
  intro c' hc'
  obtain ⟨_, _, _, ⟨b, _, hb⟩, hd⟩ := mem_filter.mp hc'
  obtain ⟨hz₁, hz₂, _⟩ := p74 w hT hb
  exact ⟨hz₁, hz₂, hd⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p285 {F : Tripoly} {K d : ℕ} (w : p6 F K)
    {E γ : PlanePoly} (hγ : Irreducible γ) (hdeg : γ.totalDegree ≤ K)
    {A B C : Finset ℝ} {T : Finset Triple} (hf : p22 T d)
    (hT : Admissible w T) (S : Finset Pair) (c cp : Pair)
    (hS : ∀ b ∈ S, b ∈ p50 B E ∧ c ∈ p13 A C T b ∧
      cp ∈ p13 A C T b ∧ eval2 γ (p1 b) = 0)
    (hshare : NonAxis γ → (¬ γ ∣ E) → ¬ γ ∣ w.dual (p1 cp)) :
    S.card ≤ d ^ 2 + K ^ 3 := by
  classical
  by_cases he : γ ∣ E
  · have hS0 : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      have h := hS b hb
      exact (mem_filter.mp h.1).2 (p100 he h.2.2.2)
    simp [hS0]
  by_cases ha : NonAxis γ
  · rcases S.eq_empty_or_nonempty with hS0 | ⟨b₀, hb₀⟩
    · simp [hS0]
    obtain ⟨hz₁, hz₂, _⟩ := p74 w hT (hS b₀ hb₀).2.2.1
    have hn := w.dual_ne (p1 cp) hz₁ hz₂
    apply le_trans ?_ (Nat.le_add_left _ _)
    apply p291 hγ hn (hshare ha he) hdeg (w.dual_degree _) S
    intro b hb
    have h := hS b hb
    exact ⟨h.2.2.2, (p74 w hT h.2.2.1).2.2⟩
  have haxis := p279 hf S c (fun b hb => (hS b hb).2.1)
  apply le_trans ?_ (Nat.le_add_right _ _)
  rcases p176 hγ ha with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact haxis.1 y (fun b hb => (hy _).mp (hS b hb).2.2.2)
  · exact haxis.2 y (fun b hb => (hy _).mp (hS b hb).2.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p277 {F : Tripoly} {K d : ℕ} (w : p6 F K)
    {E : PlanePoly} (hsep : p54 w E)
    {A B C : Finset ℝ} {T : Finset Triple} (hf : p22 T d) (hT : Admissible w T) :
    p69 (p50 B E) (C ×ˢ C) (p13 A C T)
      (K * (K * (2 * K ^ 3)) + 1) (K * (d ^ 2 + K ^ 3)) := by
  classical
  let I := p50 B E
  let P := C ×ˢ C
  let row := p13 A C T
  choose factors hcount hfactors hcover using p324 w
  let sharing := p159 w E I P row
  let bad (c : Pair) := insert c ((factors c).biUnion sharing)
  refine ⟨bad, ?_, ?_⟩
  · intro c _
    have h := card_biUnion_le_card_mul (factors c) sharing (K * (2 * K ^ 3))
      (fun γ _ => p295 w hsep hT I γ)
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (h.trans (Nat.mul_le_mul_right _ (hcount c))) _)
  intro c _ cp hcp hbad
  let S := I.filter fun b => c ∈ row b ∧ cp ∈ row b
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hS | ⟨b₀, hb₀⟩
  · simp [hS]
  obtain ⟨hb₀I, hc₀, hcp₀⟩ := mem_filter.mp hb₀
  obtain ⟨hz₁, hz₂, _⟩ := p74 w hT hc₀
  have hdual := w.dual_ne (p1 c) hz₁ hz₂
  let hits (γ : PlanePoly) := S.filter fun b => eval2 γ (p1 b) = 0
  have hSsub : S ⊆ (factors c).biUnion hits := by
    intro b hb
    have h := (p74 w hT (mem_filter.mp hb).2.1).2.2
    obtain ⟨γ, hγ, hγb⟩ := hcover c hdual (p1 b) h
    exact mem_biUnion.mpr ⟨γ, hγ, mem_filter.mpr ⟨hb, hγb⟩⟩
  have hhit (γ : PlanePoly) (hγ : γ ∈ factors c) :
      (hits γ).card ≤ d ^ 2 + K ^ 3 := by
    refine p285 (E := E) (A := A) (B := B) (C := C)
      w (hfactors c γ hγ).1 (hfactors c γ hγ).2
      hf hT (hits γ) c cp ?_ ?_
    · intro b hb
      obtain ⟨hbS, hbγ⟩ := mem_filter.mp hb
      obtain ⟨hbI, hbc, hbcp⟩ := mem_filter.mp hbS
      exact ⟨hbI, hbc, hbcp, hbγ⟩
    · intro hna hne hd
      apply hbad
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨γ, hγ,
        mem_filter.mpr ⟨hcp, hna, hne, ⟨b₀, hb₀I, hcp₀⟩, hd⟩⟩)
  exact (card_le_card hSsub).trans ((card_biUnion_le_card_mul _ _ _ hhit).trans
    (Nat.mul_le_mul_right _ (hcount c)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proof : p90 := by
  unfold p90
  intro d K L
  refine ⟨K * (K * (2 * K ^ 3)) + 1, K * (d ^ 2 + K ^ 3), 4 * L * K, ?_⟩
  intro F w E hE hEL hsep n A B C T _ hB hC _ hf hT
  exact ⟨p277 w hsep hf hT, p319 w E hE hEL hB hC hT⟩
end
end H3Campaign.T07
namespace H3Campaign.T08
noncomputable section
open Finset MvPolynomial Erdos101Incidence
open scoped Classical BigOperators
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev RealPoly := MvPolynomial (Fin 2) ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def realEval (F : RealPoly) (p : Pair) : ℝ := eval ![p.1, p.2] F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def coeffPart (f : ℂ →+ ℝ) (P : PlanePoly) : RealPoly :=
  AddMonoidAlgebra.map f P
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p178 (f : ℂ →+ ℝ) (P : PlanePoly) :
    (coeffPart f P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_mono
  intro m hm
  rw [mem_support_iff] at hm ⊢
  intro hz
  exact hm (by simp [coeffPart, hz])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p302 (P : PlanePoly) :
    P = MvPolynomial.map Complex.ofRealHom (coeffPart Complex.reAddGroupHom P) +
      C Complex.I * MvPolynomial.map Complex.ofRealHom (coeffPart Complex.imAddGroupHom P) := by
  ext m
  apply Complex.ext <;>
    simp [coeffPart, coeff_map, Complex.mul_re, Complex.mul_im]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p202 (F : RealPoly) (p : Pair) :
    eval2 (MvPolynomial.map Complex.ofRealHom F) (p1 p) =
      (realEval F p : ℂ) := by
  unfold eval2 realEval
  change _ = Complex.ofRealHom (eval ![p.1, p.2] F)
  rw [map_eval]
  have hv : ![(p1 p).1, (p1 p).2] =
      Complex.ofRealHom ∘ ![p.1, p.2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p374 (P : PlanePoly) (hP : P ≠ 0) :
    ∃ F : RealPoly, F ≠ 0 ∧ F.totalDegree ≤ P.totalDegree ∧
      ∀ p : Pair, eval2 P (p1 p) = 0 → realEval F p = 0 := by
  let R := coeffPart Complex.reAddGroupHom P
  let J := coeffPart Complex.imAddGroupHom P
  have he : P = MvPolynomial.map Complex.ofRealHom R +
      C Complex.I * MvPolynomial.map Complex.ofRealHom J := p302 P
  have hz (p : Pair) (hp : eval2 P (p1 p) = 0) :
      realEval R p = 0 ∧ realEval J p = 0 := by
    rw [he] at hp
    simp only [eval2, map_add, map_mul, eval_C] at hp
    change eval2 (MvPolynomial.map Complex.ofRealHom R) (p1 p) +
      Complex.I * eval2 (MvPolynomial.map Complex.ofRealHom J) (p1 p) = 0 at hp
    rw [p202, p202] at hp
    exact ⟨by simpa using congrArg Complex.re hp, by simpa using congrArg Complex.im hp⟩
  by_cases hR : R = 0
  · have hJ : J ≠ 0 := by
      intro hJ
      exact hP (by rw [he, hR, hJ]; simp)
    exact ⟨J, hJ, p178 _ _, fun p hp => (hz p hp).2⟩
  · exact ⟨R, hR, p178 _ _, fun p hp => (hz p hp).1⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p359 (F : RealPoly) (hF : F ≠ 0) :
    ∃ factors : Finset RealPoly, (∀ G ∈ factors, Irreducible G) ∧
      (∑ G ∈ factors, G.totalDegree) ≤ F.totalDegree ∧
      ∀ p : Pair, realEval F p = 0 → ∃ G ∈ factors, realEval G p = 0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hF rfl).elim
  | unit F hu =>
    refine ⟨∅, by simp, by simp, fun p hp => ?_⟩
    exact ((hu.map (eval ![p.1, p.2])).ne_zero hp).elim
  | mul F G hF' hG ih =>
    obtain ⟨factors, hirr, hdeg, hcover⟩ := ih hF'
    refine ⟨insert G factors, ?_, ?_, ?_⟩
    · intro P hP
      rcases mem_insert.mp hP with rfl | hP
      · exact hG
      · exact hirr _ hP
    · rw [totalDegree_mul_of_isDomain hG.ne_zero hF']
      by_cases hmem : G ∈ factors
      · rw [insert_eq_of_mem hmem]
        omega
      · rw [sum_insert hmem]
        omega
    · intro p hp
      change eval ![p.1, p.2] (G * F) = 0 at hp
      rw [map_mul, mul_eq_zero] at hp
      rcases hp with h | h
      · exact ⟨G, mem_insert_self _ _, h⟩
      · obtain ⟨P, hP, hp⟩ := hcover p h
        exact ⟨P, mem_insert_of_mem hP, hp⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gridBucket {r : ℕ} (C : Finset ℝ) (cut : Fin (r + 1) → ℝ) (i : Fin r) :
  Finset ℝ := C.filter fun x => x ∈ Set.Ioo (cut i.castSucc) (cut i.succ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p373 {k : ℕ} (hk : 0 < k) (x : Fin k ↪o ℝ) (bad : Finset ℝ) (m : ℕ) :
    ∃ z ∉ bad, (∀ j : Fin k, j.val < m → x j < z) ∧
      ∀ j : Fin k, m ≤ j.val → z < x j := by
  by_cases hm : m < k
  · let right : Fin k := ⟨m, hm⟩
    by_cases hp : m = 0
    · obtain ⟨z, hz, hb⟩ := (Set.Ioo_infinite (sub_lt_self (x right) zero_lt_one)).exists_notMem_finset bad
      refine ⟨z, hb, fun j hj => by omega, fun j hj => hz.2.trans_le (x.monotone ?_)⟩
      exact hj
    · let left : Fin k := ⟨m - 1, by omega⟩
      have hlt : left < right := by
        change m - 1 < m
        omega
      obtain ⟨z, hz, hb⟩ := (Set.Ioo_infinite (x.strictMono hlt)).exists_notMem_finset bad
      refine ⟨z, hb, fun j hj => (x.monotone ?_).trans_lt hz.1,
        fun j hj => hz.2.trans_le (x.monotone ?_)⟩
      · change j.val ≤ m - 1
        omega
      · exact hj
  · let left : Fin k := ⟨k - 1, by omega⟩
    obtain ⟨z, hz, hb⟩ := (Set.Ioo_infinite (lt_add_of_pos_right (x left) zero_lt_one)).exists_notMem_finset bad
    refine ⟨z, hb, fun j _ => (x.monotone ?_).trans_lt hz.1, fun j hj => by omega⟩
    change j.val ≤ k - 1
    have := j.isLt
    omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p120 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) {x : ℝ} {i j : Fin r}
    (hi : x ∈ Set.Ioo (cut i.castSucc) (cut i.succ))
    (hj : x ∈ Set.Ioo (cut j.castSucc) (cut j.succ)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact h
    exact (not_lt_of_ge (hcut.monotone hle)) (hj.1.trans hi.2) |>.elim
  · exact h
  · have hle : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact h
    exact (not_lt_of_ge (hcut.monotone hle)) (hi.1.trans hj.2) |>.elim
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p275 {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    ∃ w : ℕ, 0 < w ∧ n ≤ w * s ∧ w * s ≤ 2 * n := by
  let w := (n - 1) / s + 1
  have hn : 0 < n := hs.trans hsn
  have hdiv := Nat.div_add_mod' (n - 1) s
  have hrem := Nat.mod_lt (n - 1) (show 0 < s from hs)
  refine ⟨w, Nat.succ_pos _, ?_, ?_⟩ <;>
    dsimp [w] <;> rw [Nat.add_mul] <;> simp only [Nat.one_mul] <;> omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p354 {s w : ℕ} (hw : 0 < w) (C bad : Finset ℝ)
    (hC : C.Nonempty) (hsize : C.card ≤ s * w) :
    ∃ (r : ℕ) (cut : Fin (r + 1) → ℝ),
      r ≤ s ∧ StrictMono cut ∧ (∀ i, cut i ∉ bad) ∧
      (∀ i, (gridBucket C cut i).card ≤ w) ∧
      (∀ x ∈ C, ∃ i, x ∈ gridBucket C cut i) := by
  have hk := card_pos.mpr hC
  let r := (C.card - 1) / w + 1
  have hr (i : ℕ) : i < r ↔ i * w < C.card := by
    change i < (C.card - 1) / w + 1 ↔ _
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hw]
    omega
  have hrs : r ≤ s := by
    by_contra! h
    exact (not_lt_of_ge hsize) ((hr s).mp h)
  let x := C.orderEmbOfFin rfl
  choose cut hbad hleft hright using
    fun i : Fin (r + 1) => p373 hk x bad (i.val * w)
  have hc : StrictMono cut := by
    intro i j hij
    have hi : i.val < r := by
      have h := j.isLt
      change i.val < j.val at hij
      omega
    let k : Fin C.card := ⟨i.val * w, (hr i.val).mp hi⟩
    have hkj : k.val < j.val * w := Nat.mul_lt_mul_of_pos_right hij hw
    exact (hright i k le_rfl).trans (hleft j k hkj)
  have hmem (i : Fin r) (j : Fin C.card) :
      x j ∈ gridBucket C cut i ↔ i.val * w ≤ j.val ∧ j.val < (i.val + 1) * w := by
    have hj : x j ∈ C := Finset.orderEmbOfFin_mem _ _ _
    change x j ∈ C.filter _ ↔ _
    rw [mem_filter]
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨hj, hright i.castSucc j h.1, hleft i.succ j h.2⟩⟩
    · by_contra! h'
      exact (not_lt_of_ge (hleft i.castSucc j h').le) h.2.1
    · by_contra! h'
      exact (not_lt_of_ge (hright i.succ j h').le) h.2.2
  let rank (z : ℝ) : Fin C.card := if hz : z ∈ C then (C.orderIsoOfFin rfl).symm ⟨z, hz⟩ else ⟨0, hk⟩
  have hrank (z : ℝ) (hz : z ∈ C) : x (rank z) = z := by
    rw [show rank z = (C.orderIsoOfFin rfl).symm ⟨z, hz⟩ from dif_pos hz]
    exact congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨z, hz⟩)
  refine ⟨r, cut, hrs, hc, hbad, fun i => ?_, fun z hz => ?_⟩
  · have hcard : (gridBucket C cut i).card ≤
        (Finset.Ico (i.val * w) ((i.val + 1) * w)).card := by
      apply card_le_card_of_injOn (fun z => (rank z).val)
      · intro z hz
        have h := hrank z (mem_filter.mp hz).1
        exact Finset.mem_Ico.mpr ((hmem i (rank z)).mp (h.symm ▸ hz))
      · intro u hu v hv huv
        rw [← hrank u (mem_filter.mp hu).1, ← hrank v (mem_filter.mp hv).1, Fin.ext huv]
    rwa [Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left] at hcard
  · let j := rank z
    have hi : j.val / w < r := (hr _).mpr
      ((Nat.div_mul_le_self _ _).trans_lt j.isLt)
    let i : Fin r := ⟨j.val / w, hi⟩
    have hm : x j ∈ gridBucket C cut i := (hmem i j).mpr
      ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)⟩
    exact ⟨i, hrank z hz ▸ hm⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Cell (r : ℕ) := Fin r × Fin r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gridLower {r : ℕ} (cut : Fin (r + 1) → ℝ) (i : Cell r) : Pair :=
  (cut i.1.castSucc, cut i.2.castSucc)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gridUpper {r : ℕ} (cut : Fin (r + 1) → ℝ) (i : Cell r) : Pair :=
  (cut i.1.succ, cut i.2.succ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gridCuts {r : ℕ} (cut : Fin (r + 1) → ℝ) : Finset ℝ := univ.image cut
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p226 {r : ℕ} {cut : Fin (r + 1) → ℝ} (hcut : StrictMono cut)
    {p : Pair} {i j : Cell r}
    (hi : p ∈ p28 (gridLower cut i) (gridUpper cut i))
    (hj : p ∈ p28 (gridLower cut j) (gridUpper cut j)) : i = j :=
  Prod.ext (p120 hcut hi.1 hj.1)
    (p120 hcut hi.2 hj.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p177 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (x : ℝ) :
    (univ.filter fun i : Fin r => x ∈ Set.Icc (cut i.castSucc) (cut i.succ)).card ≤ 2 := by
  let S := univ.filter fun i : Fin r => x ∈ Set.Icc (cut i.castSucc) (cut i.succ)
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with he | hS
  · simp [he]
  let first := S.min' hS
  have hfirst := (mem_filter.mp (S.min'_mem hS)).2
  have hj (j : Fin r) (h : j ∈ S) : first.val ≤ j.val ∧ j.val ≤ first.val + 1 := by
    refine ⟨S.min'_le j h, ?_⟩
    by_contra! hn
    have hs : first.succ < j.castSucc := hn
    exact (not_lt_of_ge ((mem_filter.mp h).2.1.trans hfirst.2)) (hcut hs)
  calc
    S.card ≤ (range 2).card := by
      apply card_le_card_of_injOn (fun j => j.val - first.val)
      · intro j h
        have hle := (hj j h).2
        apply mem_range.mpr
        change j.val - first.val < 2
        omega
      · intro i hi j hmem e
        have h₁ := (hj i hi).1
        have h₂ := (hj j hmem).1
        change i.val - first.val = j.val - first.val at e
        apply Fin.ext
        omega
    _ = 2 := card_range _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p405 {r : ℕ} {cut : Fin (r + 1) → ℝ} (hcut : StrictMono cut) (p : Pair) :
    (univ.filter fun i : Cell r => p ∈ p35 (gridLower cut i) (gridUpper cut i)).card ≤ 4 := by
  have he :
      (univ.filter fun i : Cell r => p ∈ p35 (gridLower cut i) (gridUpper cut i)) =
      (univ.filter fun i : Fin r => p.1 ∈ Set.Icc (cut i.castSucc) (cut i.succ)) ×ˢ
      (univ.filter fun i : Fin r => p.2 ∈ Set.Icc (cut i.castSucc) (cut i.succ)) := by
    ext i
    simp only [mem_filter, mem_product, mem_univ, true_and, p35,
      Set.mem_prod, Set.mem_Icc, gridLower, gridUpper]
  rw [he, card_product]
  exact Nat.mul_le_mul (p177 hcut p.1) (p177 hcut p.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p406 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (S : Finset (Cell r)) (p : Pair) :
    (univ.filter fun i : S => p ∈
      p35 (gridLower cut i.val) (gridUpper cut i.val)).card ≤ 4 := by
  refine (card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ e => Subtype.ext e)).trans
    (p405 hcut p)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gridHits {r : ℕ} (cut : Fin (r + 1) → ℝ) (F : RealPoly) : Finset (Cell r) :=
  univ.filter fun i => ∃ p ∈ p28 (gridLower cut i) (gridUpper cut i), realEval F p = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p353 (factors : Finset RealPoly) (hirr : ∀ F ∈ factors, Irreducible F) :
    ∃ bad : Finset ℝ, ∀ F ∈ factors, ∀ x ∉ bad,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0 := by
  have h (F : RealPoly) : ∃ bad : Finset ℝ, F ∉ factors ∨ (∀ x ∉ bad,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) := by
    by_cases hm : F ∈ factors
    · have hb : bivariate F ≠ 0 := fun hzero =>
        (hirr F hm).ne_zero (p23.injective (hzero.trans (map_zero _).symm))
      have hswap : Polynomial.Bivariate.swap (bivariate F) ≠ 0 := fun hzero =>
        hb (Polynomial.Bivariate.swap.injective (hzero.trans (map_zero _).symm))
      obtain ⟨V, hV⟩ := p210 _ hb
      obtain ⟨H, hH⟩ := p210 _ hswap
      exact ⟨V ∪ H, Or.inr (fun x hx => ⟨hV x (fun hv => hx (mem_union_left _ hv)),
        hH x (fun hh => hx (mem_union_right _ hh))⟩)⟩
    · exact ⟨∅, Or.inl hm⟩
  choose B hB using h
  exact ⟨factors.biUnion B, fun F hF x hx => (hB F).resolve_left (fun hn => hn hF) x
    (fun h => hx (mem_biUnion.mpr ⟨F, hF, h⟩))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p409 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (F : RealPoly) (hF : F ≠ 0) (hD : pderiv 1 F = 0) :
    (gridHits cut F).card ≤ F.totalDegree * r := by
  have hderiv : (bivariate F).derivative = 0 := by
    have he := Polynomial.Bivariate.pderiv_one_equivMvPolynomial (bivariate F)
    change pderiv 1 (p23.symm (bivariate F)) =
      p23.symm (bivariate F).derivative at he
    rw [p23.symm_apply_apply, hD] at he
    exact p23.symm.injective (he.symm.trans (map_zero _).symm)
  let f := (bivariate F).coeff 0
  have he : bivariate F = Polynomial.C f := Polynomial.eq_C_of_derivative_eq_zero hderiv
  have hf : f ≠ 0 := by
    intro h
    have hz : bivariate F = 0 := by simpa [h] using he
    exact hF (p23.injective (hz.trans (map_zero _).symm))
  have hhit (i : Cell r) (hi : i ∈ gridHits cut F) :
      ∃ p ∈ p28 (gridLower cut i) (gridUpper cut i), f.IsRoot p.1 := by
    obtain ⟨p, hp, hz⟩ := (mem_filter.mp hi).2
    refine ⟨p, hp, ?_⟩
    change f.eval p.1 = 0
    rw [← Polynomial.evalEval_C _ p.2, ← he, p38]
    exact hz
  choose p hp hz using hhit
  let witness (i : gridHits cut F) : ℝ × Fin r := ((p i.val i.property).1, i.val.2)
  have hw : (gridHits cut F).card ≤ (f.roots.toFinset ×ˢ (univ : Finset (Fin r))).card := by
    rw [← Fintype.card_coe, ← card_univ]
    apply card_le_card_of_injOn witness
    · intro i _
      exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr
        (hz i.val i.property)), mem_univ _⟩
    · intro i _ j _ hij
      have hx := congrArg Prod.fst hij
      have hy := congrArg Prod.snd hij
      apply Subtype.ext
      exact Prod.ext (p120 hcut (hp i.val i.property).1
        (hx.symm ▸ (hp j.val j.property).1)) hy
  rw [card_product, card_fin] at hw
  exact hw.trans (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (p51 F 0))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p408 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (F : RealPoly) (hF : Irreducible F) (hD : pderiv 1 F ≠ 0)
    (hX : ∀ x ∈ gridCuts cut, (bivariate F).map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ x ∈ gridCuts cut,
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) :
    (gridHits cut F).card ≤ 4 * F.totalDegree * (2 * (r + 1)) + 2 * F.totalDegree ^ 2 := by
  have h := p294 (ι := gridHits cut F)
    F hF hD (gridCuts cut) (gridCuts cut)
    (fun i => gridLower cut i.val) (fun i => gridUpper cut i.val) hX hY
    (fun i => ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩)
    (p406 hcut _)
    (fun hi hj => Subtype.ext (p226 hcut hi hj))
    (fun i => by
      obtain ⟨p, hp, hz⟩ := (mem_filter.mp i.property).2
      refine ⟨p, ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩, ?_⟩
      exact (p38 F _ _).trans hz)
  rw [Fintype.card_coe] at h
  have hc : (gridCuts cut).card ≤ r + 1 := card_image_le.trans (by simp)
  exact h.trans (by gcongr; omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p407 {r s K : ℕ} {cut : Fin (r + 1) → ℝ}
    (hs : 1 ≤ s) (hrs : r ≤ s) (hcut : StrictMono cut)
    (factors : Finset RealPoly) (hirr : ∀ F ∈ factors, Irreducible F)
    (hdeg : ∑ F ∈ factors, F.totalDegree ≤ K)
    (hgood : ∀ F ∈ factors, ∀ x ∈ gridCuts cut,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) :
    (factors.biUnion (gridHits cut)).card ≤ (16 + 2 * K) * K * s := by
  have hfactor (F : RealPoly) (hF : F ∈ factors) :
      (gridHits cut F).card ≤ (16 + 2 * K) * F.totalDegree * s := by
    let d := F.totalDegree
    have hd : d ≤ K := (single_le_sum (f := totalDegree) (fun _ _ => Nat.zero_le _) hF).trans hdeg
    by_cases hD : pderiv 1 F = 0
    · calc
        _ ≤ d * r := p409 hcut F (hirr F hF).ne_zero hD
        _ ≤ d * s := Nat.mul_le_mul_left _ hrs
        _ ≤ _ := by
          have h := Nat.mul_le_mul_right (d * s) (show 1 ≤ 16 + 2 * K by omega)
          simpa only [one_mul, Nat.mul_assoc] using h
    · have hhit := p408 hcut F (hirr F hF) hD
        (fun x hx => (hgood F hF x hx).1) (fun x hx => (hgood F hF x hx).2)
      have hcuts : 2 * (r + 1) ≤ 4 * s := by omega
      have hsq : d ^ 2 ≤ K * d := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ hd
      calc
        _ ≤ 4 * d * (2 * (r + 1)) + 2 * d ^ 2 := hhit
        _ ≤ 4 * d * (4 * s) + 2 * (K * d) := by gcongr
        _ ≤ 4 * d * (4 * s) + 2 * (K * d) * s := by
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hs) _
        _ = _ := by ring
  calc
    _ ≤ ∑ F ∈ factors, (gridHits cut F).card := card_biUnion_le
    _ ≤ ∑ F ∈ factors, (16 + 2 * K) * F.totalDegree * s := sum_le_sum hfactor
    _ = (16 + 2 * K) * (∑ F ∈ factors, F.totalDegree) * s := by rw [mul_sum, sum_mul]
    _ ≤ _ := by gcongr
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p379 (I : Finset Pair) (row : Pair → Finset Pair) (K : ℕ)
    (hcover : ∀ b ∈ I, ∃ P : PlanePoly, P ≠ 0 ∧ P.totalDegree ≤ K ∧
      ∀ p ∈ row b, eval2 P (p1 p) = 0) :
    ∃ factors : Pair → Finset RealPoly, ∀ b ∈ I,
      (∀ F ∈ factors b, Irreducible F) ∧
      (∑ F ∈ factors b, F.totalDegree) ≤ K ∧
      ∀ p ∈ row b, ∃ F ∈ factors b, realEval F p = 0 := by
  have h (b : Pair) : ∃ factors : Finset RealPoly, b ∉ I ∨ (
      (∀ F ∈ factors, Irreducible F) ∧
      (∑ F ∈ factors, F.totalDegree) ≤ K ∧
      ∀ p ∈ row b, ∃ F ∈ factors, realEval F p = 0) := by
    by_cases hb : b ∈ I
    · obtain ⟨P, hP, hK, hp⟩ := hcover b hb
      obtain ⟨F, hF, hdeg, hreal⟩ := p374 P hP
      obtain ⟨factors, hirr, hsum, hzero⟩ := p359 F hF
      exact ⟨factors, Or.inr ⟨hirr, hsum.trans (hdeg.trans hK),
        fun p hp' => hzero p (hreal p (hp p hp'))⟩⟩
    · exact ⟨∅, Or.inl hb⟩
  choose factors hf using h
  exact ⟨factors, fun b hb => (hf b).resolve_left (fun hn => hn hb)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gridPoints {r : ℕ} (C : Finset ℝ) (cut : Fin (r + 1) → ℝ) (i : Cell r) :
  Finset Pair := gridBucket C cut i.1 ×ˢ gridBucket C cut i.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p109 {r : ℕ} {C : Finset ℝ} {cut : Fin (r + 1) → ℝ}
    {i : Cell r} {p : Pair} :
    p ∈ gridPoints C cut i ↔
      p ∈ C ×ˢ C ∧ p ∈ p28 (gridLower cut i) (gridUpper cut i) := by
  simp only [gridPoints, gridBucket, mem_product, mem_filter, p28,
    Set.mem_prod, gridLower, gridUpper]
  tauto
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p411 {r : ℕ} {C : Finset ℝ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (hcover : ∀ x ∈ C, ∃ i, x ∈ gridBucket C cut i)
    (p : Pair) (hp : p ∈ C ×ˢ C) : ∃! i, p ∈ gridPoints C cut i := by
  obtain ⟨i, hi⟩ := hcover p.1 (mem_product.mp hp).1
  obtain ⟨j, hj⟩ := hcover p.2 (mem_product.mp hp).2
  have hm : p ∈ gridPoints C cut (i, j) := mem_product.mpr ⟨hi, hj⟩
  exact ⟨(i, j), hm, fun k hk =>
    p226 hcut (p109.mp hk).2 (p109.mp hm).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p41 {ι : Type*} (points : ι → Finset Pair) (row : Pair → Finset Pair)
  (i : ι) (b : Pair) : Finset Pair := (row b).filter (· ∈ points i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def activeRows {ι : Type*} (I : Finset Pair) (points : ι → Finset Pair)
    (row : Pair → Finset Pair) (i : ι) : Finset Pair :=
  I.filter fun b => (p41 points row i b).Nonempty
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p270 {ι : Type*} [Fintype ι] (I : Finset Pair)
    (points : ι → Finset Pair) (row : Pair → Finset Pair) :
    ∑ i, (activeRows I points row i).card =
      ∑ b ∈ I, (univ.filter fun i => (p41 points row i b).Nonempty).card := by
  simp only [activeRows, card_eq_sum_ones, sum_filter]
  exact sum_comm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p479 {ι : Type*} [Fintype ι] (I P : Finset Pair)
    (points : ι → Finset Pair) (row : Pair → Finset Pair)
    (hrow : ∀ b ∈ I, row b ⊆ P) (hpart : ∀ p ∈ P, ∃! i, p ∈ points i) :
    (∑ i, incidences (activeRows I points row i) (p41 points row i)) =
      incidences I row := by
  have hlocal (i : ι) : incidences (activeRows I points row i) (p41 points row i) =
      ∑ b ∈ I, (p41 points row i b).card := by
    unfold incidences activeRows
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rfl
    · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)).symm
  simp only [hlocal]
  rw [sum_comm]
  unfold incidences
  refine sum_congr rfl fun b hb => ?_
  have hunion : univ.biUnion (fun i => p41 points row i b) = row b := by
    ext p
    constructor
    · rintro hp
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hi).1
    · intro hp
      obtain ⟨i, hi, _⟩ := hpart p (hrow b hb hp)
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hp, hi⟩⟩
  have hdisj : ((univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i => p41 points row i b) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun p hp hq => hij ?_
    obtain ⟨_, _, hu⟩ := hpart p (hrow b hb (mem_filter.mp hp).1)
    exact (hu i (mem_filter.mp hp).2).trans (hu j (mem_filter.mp hq).2).symm
  rw [← card_biUnion hdisj, hunion]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p269 {r s K : ℕ} {cut : Fin (r + 1) → ℝ}
    (hs : 1 ≤ s) (hrs : r ≤ s) (hcut : StrictMono cut)
    (I : Finset Pair) (C : Finset ℝ) (row : Pair → Finset Pair)
    (factors : Pair → Finset RealPoly)
    (hirr : ∀ b ∈ I, ∀ F ∈ factors b, Irreducible F)
    (hdeg : ∀ b ∈ I, (∑ F ∈ factors b, F.totalDegree) ≤ K)
    (hcover : ∀ b ∈ I, ∀ p ∈ row b, ∃ F ∈ factors b, realEval F p = 0)
    (hgood : ∀ b ∈ I, ∀ F ∈ factors b, ∀ x ∈ gridCuts cut,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) :
    (∑ i, (activeRows I (gridPoints C cut) row i).card) ≤ (16 + 2 * K) * K * s * I.card := by
  rw [p270]
  calc
    _ ≤ ∑ _b ∈ I, (16 + 2 * K) * K * s := by
      refine sum_le_sum fun b hb => le_trans (card_le_card ?_)
        (p407 hs hrs hcut _ (hirr b hb) (hdeg b hb) (hgood b hb))
      intro i hi
      obtain ⟨p, hp⟩ := (mem_filter.mp hi).2
      obtain ⟨F, hF, hzero⟩ := hcover b hb p (mem_filter.mp hp).1
      exact mem_biUnion.mpr ⟨F, hF, mem_filter.mpr ⟨mem_univ _,
        p, (p109.mp (mem_filter.mp hp).2).2, hzero⟩⟩
    _ = _ := by simp [Nat.mul_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p297 {ι : Type*} (I P : Finset Pair) (points : ι → Finset Pair)
    (row : Pair → Finset Pair) (i : ι) (a μ : ℕ) (hpoints : points i ⊆ P)
    (hcodeg : p69 I P row a μ) :
    (incidences (activeRows I points row i) (p41 points row i) : ℝ) ≤
      (a : ℝ) * (activeRows I points row i).card +
        Real.sqrt μ * (points i).card * Real.sqrt (activeRows I points row i).card := by
  obtain ⟨bad, hbad, hgood⟩ := hcodeg
  let Q := activeRows I points row i
  let R := p41 points row i
  have hrow (b : Pair) (_ : b ∈ Q) : R b ⊆ points i :=
    fun _ hp => (mem_filter.mp hp).2
  have hm := p434 (points i) Q R bad μ a hrow
    (fun p hp => hbad p (hpoints hp)) (by
      intro p hp q hq hne
      refine (card_le_card ?_).trans (hgood p (hpoints hp) q (hpoints hq) hne)
      intro b hb
      rw [Finset.filter_congr_decidable Q (fun c => p ∈ R c ∧ q ∈ R c) _] at hb
      obtain ⟨hbQ, hpR, hqR⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp hbQ).1, (mem_filter.mp hpR).1, (mem_filter.mp hqR).1⟩)
  have hmR : (∑ b ∈ Q, ((R b).card : ℝ) ^ 2) ≤
      (a : ℝ) * (∑ b ∈ Q, ((R b).card : ℝ)) + (μ : ℝ) * ((points i).card : ℝ) ^ 2 := by
    exact_mod_cast hm
  calc
    (incidences Q R : ℝ) ≤
        (a : ℝ) * Q.card + Real.sqrt ((μ : ℝ) * ((points i).card : ℝ) ^ 2 * Q.card) := by
      simpa only [incidences, Nat.cast_sum] using
        (p296 Q (fun b => ((R b).card : ℝ)) a
          ((μ : ℝ) * ((points i).card : ℝ) ^ 2) (by positivity) (by positivity) hmR)
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (μ : ℝ) * ((points i).card : ℝ) ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ (μ : ℝ)), Real.sqrt_sq (by positivity)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p412 (μ L n s : ℝ) (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hn : 0 ≤ n) (hs : 0 < s) :
    Real.sqrt μ * (2 * n / s) ^ 2 * Real.sqrt (s ^ 2 * (L * s * n ^ 2)) =
      4 * Real.sqrt (μ * L) * n ^ 3 / Real.sqrt s := by
  rw [Real.sqrt_mul hμ, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le,
    Real.sqrt_mul (mul_nonneg hL hs.le), Real.sqrt_mul hL, Real.sqrt_sq hn]
  have hsqrt := Real.sqrt_pos.2 hs
  have hratio : Real.sqrt s / s = 1 / Real.sqrt s := by
    apply (div_eq_div_iff hs.ne' hsqrt.ne').mpr
    rw [one_mul, ← pow_two, Real.sq_sqrt hs.le]
  calc
    _ = (4 * (Real.sqrt μ * Real.sqrt L) * n ^ 3) * (Real.sqrt s / s) := by
      field_simp
      ring
    _ = _ := by rw [hratio, div_eq_mul_inv, div_eq_mul_inv, one_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma grid_count {ι : Type*} [Fintype ι] {n s L a μ : ℕ} (hs : 1 ≤ s)
    (I P : Finset Pair) (points : ι → Finset Pair) (row : Pair → Finset Pair)
    (hrow : ∀ b ∈ I, row b ⊆ P) (hpoints : ∀ i, points i ⊆ P)
    (hpart : ∀ p ∈ P, ∃! i, p ∈ points i)
    (hcodeg : p69 I P row a μ)
    (hsize : Fintype.card ι ≤ s ^ 2)
    (hcap : ∀ i, ((points i).card : ℝ) ≤ (2 * (n : ℝ) / s) ^ 2)
    (hactive : ∑ i, (activeRows I points row i).card ≤ L * s * n ^ 2) :
    (incidences I row : ℝ) ≤
      ((a : ℝ) * L) * s * (n : ℝ) ^ 2 + (4 * Real.sqrt ((μ : ℝ) * L)) * (n : ℝ) ^ 3 / Real.sqrt s := by
  let q (i : ι) : ℝ := (activeRows I points row i).card
  let m (i : ι) : ℝ := incidences (activeRows I points row i) (p41 points row i)
  let b := Real.sqrt μ * (2 * (n : ℝ) / s) ^ 2
  have hcell (i : ι) : m i ≤ (a : ℝ) * q i + b * Real.sqrt (q i) := by
    refine (p297 I P points row i a μ (hpoints i) hcodeg).trans ?_
    exact add_le_add (le_refl ((a : ℝ) * q i)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcap i) (Real.sqrt_nonneg (μ : ℝ))) (Real.sqrt_nonneg (q i)))
  have hsum : (∑ i, m i) = (incidences I row : ℝ) := by
    dsimp only [m]
    exact_mod_cast (p479 I P points row hrow hpart)
  have hq : (∑ i, q i) ≤ (L : ℝ) * s * (n : ℝ) ^ 2 := by
    dsimp only [q]
    exact_mod_cast hactive
  have hc : (((univ : Finset ι).card : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by
    exact_mod_cast (show (univ : Finset ι).card ≤ s ^ 2 by simpa using hsize)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s from hs)
  calc
    (incidences I row : ℝ) ≤
        (a : ℝ) * (∑ i, q i) +
          b * Real.sqrt (((univ : Finset ι).card : ℝ) * ∑ i, q i) := by
      rw [← hsum]
      exact p410 univ m q a b (fun _ _ => by dsimp [q]; positivity)
        (by dsimp [b]; positivity) (fun i _ => hcell i)
    _ ≤ (a : ℝ) * ((L : ℝ) * s * (n : ℝ) ^ 2) +
        b * Real.sqrt ((s : ℝ) ^ 2 * ((L : ℝ) * s * (n : ℝ) ^ 2)) := by
      have hb : 0 ≤ b := by dsimp [b]; positivity
      have hqn : 0 ≤ ∑ i, q i := sum_nonneg fun _ _ => Nat.cast_nonneg _
      exact add_le_add (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul hc hq hqn (sq_nonneg _))) hb)
    _ = _ := by
      rw [show (a : ℝ) * ((L : ℝ) * s * (n : ℝ) ^ 2) =
        ((a : ℝ) * L) * s * (n : ℝ) ^ 2 by ring]
      unfold b
      rw [p412 _ _ _ _ (by positivity) (by positivity) (by positivity) hsR]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proof : H3Campaign.p89 := by
  unfold p89
  intro K a μ
  let L := (16 + 2 * K) * K
  refine ⟨(a : ℝ) * L, 4 * Real.sqrt ((μ : ℝ) * L), by positivity, by positivity, ?_⟩
  intro n s B C I row hs hsn hB hC hI hrow hcover hcodeg
  rcases C.eq_empty_or_nonempty with hCempty | hCnonempty
  · have hz : incidences I row = 0 := by
      unfold incidences
      refine sum_eq_zero fun b hb => card_eq_zero.mpr ?_
      exact subset_empty.mp (by simpa [hCempty] using hrow b hb)
    rw [hz, Nat.cast_zero]
    positivity
  obtain ⟨w, hw, hwn, hws⟩ := p275 hs hsn
  obtain ⟨factors, hfactors⟩ := p379 I row K hcover
  obtain ⟨bad, hbad⟩ := p353 (I.biUnion factors) (by
    intro F hF
    obtain ⟨b, hb, hF⟩ := mem_biUnion.mp hF
    exact (hfactors b hb).1 F hF)
  obtain ⟨r, cut, hrs, hcut, hnotbad, hbucket, hbucketCover⟩ :=
    p354 (s := s) hw C bad hCnonempty (by
      rw [Nat.mul_comm s w]
      exact hC.trans hwn)
  have hcuts (b : Pair) (hb : b ∈ I) (F : RealPoly) (hF : F ∈ factors b)
      (x : ℝ) (hx : x ∈ gridCuts cut) :
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hbad F (mem_biUnion.mpr ⟨b, hb, hF⟩) (cut i) (hnotbad i)
  have hactive := p269 hs hrs hcut I C row factors
    (fun b hb => (hfactors b hb).1) (fun b hb => (hfactors b hb).2.1)
    (fun b hb => (hfactors b hb).2.2) hcuts
  have hIcard : I.card ≤ n ^ 2 :=
    (card_le_card hI).trans (by simpa only [card_product, pow_two] using Nat.mul_le_mul hB hB)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s from hs)
  have hwidth : (w : ℝ) ≤ 2 * (n : ℝ) / s := by
    apply (le_div_iff₀ hsR).mpr
    exact_mod_cast hws
  refine grid_count hs I (C ×ˢ C) (gridPoints C cut) row hrow
    (fun _ _ hp => (p109.mp hp).1) (p411 hcut hbucketCover)
    hcodeg (by simpa [Cell, pow_two] using Nat.mul_le_mul hrs hrs) ?_
    (hactive.trans (Nat.mul_le_mul_left (L * s) hIcard))
  intro i
  rw [gridPoints, card_product, Nat.cast_mul]
  calc
    _ ≤ (w : ℝ) * w := mul_le_mul (Nat.cast_le.mpr (hbucket i.1))
      (Nat.cast_le.mpr (hbucket i.2)) (by positivity) (by positivity)
    _ ≤ _ := by rw [← pow_two]; gcongr
end
end H3Campaign.T08
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p267 : H3ElekesSzabo.H3Real :=
  H3Campaign.assembly
    ⟨H3Campaign.T01.proof, H3Campaign.T02.proof, H3Campaign.T03.proof, H3Campaign.T04.proof,
      H3Campaign.T05.proof, H3Campaign.T06.proof, H3Campaign.T07.proof, H3Campaign.T08.proof⟩
namespace A4RealSplit
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
open scoped Classical in
def H1 : Prop :=
  ∀ (T : Finset (EuclideanSpace ℝ (Fin 2))) (F : MvPolynomial (Fin 2) ℝ) (d : ℕ),
    EuclideanGeometry.NonCollinearFor 5 (T : Set (EuclideanSpace ℝ (Fin 2))) → F ≠ 0 → F.totalDegree ≤ d →
    (∀ p ∈ T, MvPolynomial.eval (fun i => p i) F = 0) →
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))) (C : Finset (MvPolynomial (Fin 2) ℂ)),
      E ⊆ T ∧ E.card ≤ 4 * d ∧ C.card ≤ d ∧
      (∀ G ∈ C, Irreducible G ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ d) ∧
      ∀ p ∈ T \ E, ∃ G ∈ C, MvPolynomial.eval (fun i => (p i : ℂ)) G = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def H2 : Prop :=
  ∀ (G : MvPolynomial (Fin 2) ℂ) (p q : Fin 2 → ℂ) (B : Finset (Fin 2 → ℂ)),
    Irreducible G → 2 ≤ G.totalDegree → p ≠ q →
    (∀ r ∈ B, r ∈ line[ℂ, p, q] ∧ MvPolynomial.eval r G = 0) → B.card ≤ G.totalDegree
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
open MvPolynomial in
open scoped Classical in
abbrev p266 : Prop := H3ElekesSzabo.H3Real
open Finset
open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1 (four_points line_through)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p57 :
    Function.Injective (fun p : (EuclideanSpace ℝ (Fin 2)) => fun i : Fin 2 => (p i : ℂ)) := by
  intro p q h
  ext i
  exact Complex.ofReal_injective (congrFun h i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p183 {p q r : (EuclideanSpace ℝ (Fin 2))} (hr : r ∈ line[ℝ, p, q]) :
    (fun i => (r i : ℂ)) ∈ line[ℂ, (fun i => (p i : ℂ)), (fun i => (q i : ℂ))] := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(t : ℂ), ?_⟩
  ext i
  have hi := congrArg (fun a : (EuclideanSpace ℝ (Fin 2)) => a i) ht
  simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    using congrArg Complex.ofReal (show t * (q i - p i) + p i = r i from by
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply] using hi)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma hit_count (T E : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2))))
    (hhit : ∀ L ∈ A, ∃ p ∈ E, p ∈ L) : A.card ≤ E.card * T.card := by
  have hw (L : A) : ∃ p ∈ E, ∃ q ∈ T, p ≠ q ∧ line[ℝ, p, q] = L.val := by
    obtain ⟨p, hpE, hpL⟩ := hhit L L.property
    have hcard := four_points (hA L L.property)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (show 0 < ((T.filter (fun q => q ∈ (L.val : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))).erase p).card
        from (by omega : 0 < (T.filter (fun q => q ∈ L.val)).card - 1) |>.trans_le
          Finset.pred_card_le_card_erase)
    obtain ⟨hqp, hqT, hqL⟩ := (Finset.mem_erase.mp hq).imp_right Finset.mem_filter.mp
    exact ⟨p, hpE, q, hqT, hqp.symm, line_through (hA L L.property) hpL hqL hqp.symm⟩
  choose p hp q hq hne hline using hw
  have hle : (Finset.univ : Finset A).card ≤ (E ×ˢ T).card := by
    apply Finset.card_le_card_of_injOn (fun L : A => (p L, q L))
    · intro L _
      exact Finset.mem_product.mpr ⟨hp L, hq L⟩
    · intro L _ M _ he
      apply Subtype.ext
      exact (hline L).symm.trans ((congrArg (fun t : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) => line[ℝ, t.1, t.2]) he).trans (hline M))
  simpa using hle
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p326 (h₂ : H2)
    {T E : Finset (EuclideanSpace ℝ (Fin 2))} {C : Finset (MvPolynomial (Fin 2) ℂ)}
    (hC : ∀ G ∈ C, Irreducible G ∧ 2 ≤ G.totalDegree)
    (hcover : ∀ p ∈ T \ E, ∃ G ∈ C, eval (fun i => (p i : ℂ)) G = 0)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : L ∈ linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2))))
    (havoid : ¬ ∃ p ∈ E, p ∈ L) :
    ∃ G ∈ C, ∃ H ∈ C, ∃ I ∈ C,
      (¬ Associated G H ∨ 4 ≤ G.totalDegree) ∧
      ∃ p ∈ T \ E, ∃ q ∈ T \ E, ∃ r ∈ T \ E,
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ line[ℝ, p, q] = L ∧ r ∈ L ∧
        eval (fun i => (p i : ℂ)) G = 0 ∧ eval (fun i => (q i : ℂ)) H = 0 ∧
        eval (fun i => (r i : ℂ)) I = 0 := by
  let B := T.filter (fun p => p ∈ L)
  have hB : B.card = 4 := four_points hL
  let e : Fin 4 ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
  let p (i : Fin 4) : (EuclideanSpace ℝ (Fin 2)) := (e i).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  have hm (i : Fin 4) : p i ∈ T \ E ∧ p i ∈ L := by
    obtain ⟨hT, hL⟩ := Finset.mem_filter.mp (e i).property
    exact ⟨Finset.mem_sdiff.mpr ⟨hT, fun hE => havoid ⟨_, hE, hL⟩⟩, hL⟩
  choose G hGC hGz using fun i => hcover (p i) (hm i).1
  have make (j k : Fin 4) (hj : 0 ≠ j) (hk : 0 ≠ k) (hjk : j ≠ k)
      (he : ¬ Associated (G 0) (G j) ∨ 4 ≤ (G 0).totalDegree) :
      ∃ G ∈ C, ∃ H ∈ C, ∃ I ∈ C,
        (¬ Associated G H ∨ 4 ≤ G.totalDegree) ∧
        ∃ p ∈ T \ E, ∃ q ∈ T \ E, ∃ r ∈ T \ E,
          p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ line[ℝ, p, q] = L ∧ r ∈ L ∧
          eval (fun i => (p i : ℂ)) G = 0 ∧ eval (fun i => (q i : ℂ)) H = 0 ∧
          eval (fun i => (r i : ℂ)) I = 0 := by
    exact ⟨G 0, hGC 0, G j, hGC j, G k, hGC k, he,
      p 0, (hm 0).1, p j, (hm j).1, p k, (hm k).1, hp.ne hj, hp.ne hk, hp.ne hjk,
      line_through hL (hm 0).2 (hm j).2 (hp.ne hj), (hm k).2, hGz 0, hGz j, hGz k⟩
  by_cases hsame : ∀ j, Associated (G 0) (G j)
  · let Z := B.image (fun x : (EuclideanSpace ℝ (Fin 2)) => fun i => (x i : ℂ))
    have h01 : p 0 ≠ p 1 := hp.ne (by decide)
    have heq := line_through hL (hm 0).2 (hm 1).2 h01
    have hZ : Z.card = 4 := (Finset.card_image_of_injective _ p57).trans hB
    have hdeg := h₂ (G 0) (fun i => (p 0 i : ℂ)) (fun i => (p 1 i : ℂ)) Z
      (hC _ (hGC 0)).1 (hC _ (hGC 0)).2 (p57.ne h01) (by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
        have hjx : p j = x := congrArg Subtype.val hj
        rw [← hjx]
        exact ⟨p183 (heq ▸ (show p j ∈ L from (hm j).2)),
          ((hsame j).map (eval (fun i => (p j i : ℂ)))).eq_zero_iff.mpr (hGz j)⟩)
    rw [hZ] at hdeg
    exact make 1 2 (by decide) (by decide) (by decide) (Or.inr hdeg)
  · push Not at hsame
    obtain ⟨j, hj⟩ := hsame
    have hj0 : 0 ≠ j := by rintro rfl; exact hj (Associated.refl _)
    let R := ((Finset.univ : Finset (Fin 4)).erase 0).erase j
    have hr : R.Nonempty := Finset.card_pos.mp (by
      dsimp [R]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      decide)
    obtain ⟨k, hk⟩ := hr
    obtain ⟨hkj, hk0, _⟩ := (Finset.mem_erase.mp hk).imp_right Finset.mem_erase.mp
    exact make j k hj0 hk0.symm hkj.symm (Or.inl hj)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma four_lines (strip : H1) (roots : H2) (incidence : p266)
    (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ T : Finset (EuclideanSpace ℝ (Fin 2)), T.card ≤ n → NonCollinearFor 5 (T : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        (∀ p ∈ T, eval (fun i => p i) F = 0) →
      ∀ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2)))) →
        (A.card : ℝ) ≤ c * (n : ℝ)^2 := by
  let ε : ℝ := c / (2 * ((d : ℝ)^3 + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := incidence d ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * (d : ℝ) / c)
  refine ⟨max N (max 1 K), ?_⟩
  intro n hsize T hT h5 F hF hFd hFz A hA
  obtain ⟨E, C, _, hE, hCd, hC, hcover⟩ := strip T F d h5 hF hFd hFz
  let hit := A.filter (fun L => ∃ p ∈ E, p ∈ L)
  let good := A.filter (fun L => ¬ ∃ p ∈ E, p ∈ L)
  have hhit : hit.card ≤ 4 * d * n :=
    (hit_count T E hit (fun L h => hA L (Finset.mem_filter.mp h).1)
      (fun L h => (Finset.mem_filter.mp h).2)).trans
        (Nat.mul_le_mul hE hT)
  let U (G : MvPolynomial (Fin 2) ℂ) :=
    ((T \ E).filter (fun p => eval (fun i => (p i : ℂ)) G = 0)).image
      (fun p i => (p i : ℂ))
  have hreal (G : MvPolynomial (Fin 2) ℂ) : H3ElekesSzabo.RealSample (U G) :=
    H3ElekesSzabo.p454 _ (fun (p : (EuclideanSpace ℝ (Fin 2))) i => p i)
  have hU (G) : (U G).card ≤ n :=
    Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset ..)).trans
      ((Finset.card_le_card Finset.sdiff_subset).trans hT))
  have hz (G) : ∀ z ∈ U G, eval z G = 0 := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hp).2
  let patterns := (C ×ˢ (C ×ˢ C)).filter
    (fun g => ¬ Associated g.1 g.2.1 ∨ 4 ≤ g.1.totalDegree)
  let triples (g : MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ) :=
    (U g.1 ×ˢ (U g.2.1 ×ˢ U g.2.2)).filter (fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℂ, t.1, t.2.1])
  have cert (L : good) : ∃ p q r : (EuclideanSpace ℝ (Fin 2)), line[ℝ, p, q] = L.val ∧
      ((fun i => (p i : ℂ)), (fun i => (q i : ℂ)), (fun i => (r i : ℂ))) ∈
        patterns.biUnion triples := by
    obtain ⟨hLA, hLgood⟩ := Finset.mem_filter.mp L.property
    obtain ⟨G, hG, H, hH, I, hI, he, p, hp, q, hq, r, hr, hpq, hpr, hqr, hL, hrL,
      hpz, hqz, hrz⟩ :=
      p326 roots (fun G hG => ⟨(hC G hG).1, (hC G hG).2.1⟩) hcover (hA L hLA) hLgood
    refine ⟨p, q, r, hL, Finset.mem_biUnion.mpr ⟨(G, H, I), ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hG, Finset.mem_product.mpr ⟨hH, hI⟩⟩, he⟩
    · have memU (G) (p : (EuclideanSpace ℝ (Fin 2))) (hp : p ∈ T \ E) (hpz : eval (fun i => (p i : ℂ)) G = 0) :
          (fun i => (p i : ℂ)) ∈ U G :=
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpz⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨memU G p hp hpz, Finset.mem_product.mpr ⟨memU H q hq hqz, memU I r hr hrz⟩⟩,
        p57.ne hpq, p57.ne hpr,
        p57.ne hqr, p183 (hL ▸ hrL)⟩
  choose p q r hline hm using cert
  have hgood : good.card ≤ (patterns.biUnion triples).card := by
    have hb : (Finset.univ : Finset good).card ≤ (patterns.biUnion triples).card := by
      apply Finset.card_le_card_of_injOn (fun L : good =>
        ((fun i => (p L i : ℂ)), (fun i => (q L i : ℂ)), (fun i => (r L i : ℂ))))
      · intro L _
        exact hm L
      · intro L _ M _ he
        have hp := p57 (congrArg Prod.fst he)
        have hq := p57 (congrArg (fun t => t.2.1) he)
        apply Subtype.ext
        rw [← hline L, ← hline M, hp, hq]
    simpa using hb
  have hn : N ≤ n := by omega
  have hbound (g) (hg : g ∈ patterns) : ((triples g).card : ℝ) ≤ ε * (n : ℝ)^2 := by
    obtain ⟨hg, he⟩ := Finset.mem_filter.mp hg
    obtain ⟨hG, hH, hI⟩ := (Finset.mem_product.mp hg).imp_right Finset.mem_product.mp
    obtain ⟨hG, hGlo, hGhi⟩ := hC _ hG
    obtain ⟨hH, hHlo, hHhi⟩ := hC _ hH
    obtain ⟨hI, hIlo, hIhi⟩ := hC _ hI
    exact hN n hn _ _ _ hG hH hI hGlo hHlo hIlo hGhi hHhi hIhi he
      _ _ _ (hU _) (hU _) (hU _) (hz _) (hz _) (hz _) (hreal _) (hreal _) (hreal _)
  have hpatt : patterns.card ≤ d^3 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simpa [Finset.card_product, pow_succ, Nat.mul_assoc] using Nat.mul_le_mul hCd (Nat.mul_le_mul hCd hCd)
  have hgoodR : (good.card : ℝ) ≤ (d : ℝ)^3 * (ε * (n : ℝ)^2) := by
    calc
      _ ≤ ∑ g ∈ patterns, ((triples g).card : ℝ) := by
        exact_mod_cast hgood.trans Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ patterns, ε * (n : ℝ)^2 := Finset.sum_le_sum hbound
      _ = (patterns.card : ℝ) * (ε * (n : ℝ)^2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpatt) (by positivity)
  have hεd : (d : ℝ)^3 * ε ≤ c / 2 := by
    have heq : 2 * ((d : ℝ)^3 + 1) * ε = c := by
      dsimp [ε]
      field_simp
    nlinarith [hε.le]
  have hgoodR' : (good.card : ℝ) ≤ (c / 2) * (n : ℝ)^2 := by
    rw [← mul_assoc] at hgoodR
    exact hgoodR.trans (mul_le_mul_of_nonneg_right hεd (sq_nonneg _))
  have hK' : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
  have hlinear : 4 * (d : ℝ) < (c / 2) * (n : ℝ) := by
    have h := ((div_lt_iff₀ hc).mp hK).trans_le (mul_le_mul_of_nonneg_right hK' hc.le)
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hhitR : (hit.card : ℝ) < (c / 2) * (n : ℝ)^2 := by
    calc
      _ ≤ 4 * (d : ℝ) * (n : ℝ) := by exact_mod_cast hhit
      _ < ((c / 2) * (n : ℝ)) * (n : ℝ) := mul_lt_mul_of_pos_right hlinear hnpos
      _ = _ := by ring
  have hsplit : hit.card + good.card = A.card := Finset.card_filter_add_card_filter_not _
  have hs : (A.card : ℝ) = (hit.card : ℝ) + (good.card : ℝ) := by exact_mod_cast hsplit.symm
  linarith
end A4RealSplit
namespace A4RealSplit
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p182 (F : MvPolynomial (Fin 2) ℂ) (hF : F ≠ 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℂ), C.card ≤ F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ F.totalDegree) ∧
      ∀ p : Fin 2 → ℂ, eval p F = 0 → ∃ G ∈ C, eval p G = 0 := by
  by_cases hu : IsUnit F
  · refine ⟨∅, by simp, by simp, ?_⟩
    exact fun p hp => False.elim ((hu.map (eval p)).ne_zero hp)
  obtain ⟨Q, hi, R, he⟩ := WfDvdMonoid.exists_irreducible_factor hu hF
  have hR : R ≠ 0 := by rintro rfl; simp [he] at hF
  have hQ : 1 ≤ Q.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree = 0 by omega)
    have hn : Q.coeff 0 ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hc
      exact hi.ne_zero hc
    exact hi.not_isUnit (hc ▸ (isUnit_iff_ne_zero.mpr hn).map C)
  have hdeg : F.totalDegree = Q.totalDegree + R.totalDegree := by
    rw [he, totalDegree_mul_of_isDomain hi.ne_zero hR]
  obtain ⟨cs, hcard, hcs, hzero⟩ := p182 R hR
  refine ⟨insert Q cs, (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
  · intro G hG
    rcases Finset.mem_insert.mp hG with rfl | hG
    · exact ⟨hi, hQ, by omega⟩
    · obtain ⟨hirr, hlow, hhigh⟩ := hcs G hG
      exact ⟨hirr, hlow, by omega⟩
  · intro p hp
    rw [he, map_mul, mul_eq_zero] at hp
    rcases hp with hz | hz
    · exact ⟨Q, Finset.mem_insert_self _ _, hz⟩
    · obtain ⟨G, hG, hz⟩ := hzero p hz
      exact ⟨G, Finset.mem_insert_of_mem hG, hz⟩
termination_by F.totalDegree
decreasing_by omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p308 {F : MvPolynomial (Fin 2) ℂ} (hd : F.totalDegree ≤ 1) :
    ∃ a b c : ℂ, F = C c + C a * X 0 + C b * X 1 := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : u ≠ 0 := by simp [u]
  have hv : v ≠ 0 := by simp [v]
  have huv : u ≠ v := by
    intro he
    have := DFunLike.congr_fun he 0
    simp [u, v] at this
  refine ⟨F.coeff u, F.coeff v, F.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [C_apply, MvPolynomial.coeff_add, coeff_monomial]
  change F.coeff w = (if 0 = w then F.coeff 0 else 0) +
    (if u = w then F.coeff u else 0) + (if v = w then F.coeff v else 0)
  by_cases h0 : w = 0
  · simp [h0, hu, hv]
  by_cases h1 : w = u
  · simp [h1, hu.symm, huv.symm]
  by_cases h2 : w = v
  · simp [h2, hv.symm, huv]
  simp only [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  by_contra hne
  have he := (le_totalDegree (mem_support_iff.mpr hne)).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at he
  have hcases : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
  rcases hcases with h | h | h
  · apply h0
    ext i
    fin_cases i <;> simp [h]
  · apply h1
    ext i
    fin_cases i <;> simp [u, h]
  · apply h2
    ext i
    fin_cases i <;> simp [v, h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p250 (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Collinear ℝ {p : (EuclideanSpace ℝ (Fin 2)) | c + a * p 0 + b * p 1 = 0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by simpa using hne
      exact ⟨0, 0, fun p hp => False.elim (hc (by simpa using hp))⟩
    refine ⟨!₂[0, -c/b], !₂[1, 0], ?_⟩
    intro p hp
    have h : c + b * p 1 = 0 := by simpa using hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      exact (eq_div_iff hb).mpr (by linarith)
  · refine ⟨!₂[-c/a, 0], !₂[-b/a, 1], ?_⟩
    intro p hp
    have h : c + a * p 0 + b * p 1 = 0 := hp
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
      linarith
    · simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p422 {G : MvPolynomial (Fin 2) ℂ} (hG : G ≠ 0)
    (hd : G.totalDegree ≤ 1) :
    Collinear ℝ {p : (EuclideanSpace ℝ (Fin 2)) | eval (fun i => (p i : ℂ)) G = 0} := by
  obtain ⟨a, b, c, rfl⟩ := p308 hd
  have he (p : (EuclideanSpace ℝ (Fin 2))) (hp : eval (fun i => (p i : ℂ)) (C c + C a * X 0 + C b * X 1) = 0) :
      c + a * (p 0 : ℂ) + b * (p 1 : ℂ) = 0 := by simpa using hp
  by_cases hre : a.re ≠ 0 ∨ b.re ≠ 0 ∨ c.re ≠ 0
  · apply (p250 a.re b.re c.re hre).subset
    intro p hp
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re (he p hp)
  · have him : a.im ≠ 0 ∨ b.im ≠ 0 ∨ c.im ≠ 0 := by
      by_contra him
      push Not at hre him
      obtain ⟨ha, hb, hc⟩ := hre
      obtain ⟨ha', hb', hc'⟩ := him
      have hzero (z : ℂ) (h₁ : z.re = 0) (h₂ : z.im = 0) : z = 0 := by
        apply Complex.ext <;> assumption
      exact hG (by simp [hzero a ha ha', hzero b hb hb', hzero c hc hc'])
    apply (p250 a.im b.im c.im him).subset
    intro p hp
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im (he p hp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p421 {G : MvPolynomial (Fin 2) ℂ} (hG : G ≠ 0)
    (hd : G.totalDegree ≤ 1) (T : Finset (EuclideanSpace ℝ (Fin 2))) (hcap : NonCollinearFor 5 (T : Set (EuclideanSpace ℝ (Fin 2)))) :
    (T.filter (fun p => eval (fun i => (p i : ℂ)) G = 0)).card ≤ 4 := by
  by_contra! h
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (B : Set (EuclideanSpace ℝ (Fin 2))) (Finset.coe_subset.mpr (hB.trans (Finset.filter_subset ..)))
    B.finite_toSet (by simpa using hcard)
  exact (p422 hG hd).subset (fun p hp => (Finset.mem_filter.mp (hB hp)).2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prove_H1 :
  ∀ (T : Finset (EuclideanSpace ℝ (Fin 2))) (F : MvPolynomial (Fin 2) ℝ) (d : ℕ),
    NonCollinearFor 5 (T : Set (EuclideanSpace ℝ (Fin 2))) → F ≠ 0 → F.totalDegree ≤ d →
    (∀ p ∈ T, eval (fun i => p i) F = 0) →
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))) (C : Finset (MvPolynomial (Fin 2) ℂ)),
      E ⊆ T ∧ E.card ≤ 4 * d ∧ C.card ≤ d ∧
      (∀ G ∈ C, Irreducible G ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ d) ∧
      ∀ p ∈ T \ E, ∃ G ∈ C, eval (fun i => (p i : ℂ)) G = 0 := by
  intro T F d hT hF hd hzero
  let P := MvPolynomial.map Complex.ofRealHom F
  have hP : P ≠ 0 := by
    intro h
    apply hF
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    simpa using h
  have hPd : P.totalDegree = F.totalDegree := by
    simp only [P, MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (f := Complex.ofRealHom) Complex.ofReal_injective]
  have hPz (p) (hp : p ∈ T) : eval (fun i => (p i : ℂ)) P = 0 := by
    have hcoords : Complex.ofRealHom ∘ (fun i : Fin 2 => p i) = (fun i => (p i : ℂ)) := by
      funext i
      exact Complex.ofRealHom_eq_coe (p i)
    rw [← hcoords]
    simpa only [P, hzero p hp, map_zero] using
      (MvPolynomial.map_eval Complex.ofRealHom (fun i => p i) F).symm
  obtain ⟨cs, hcard, hcs, hfind⟩ := p182 P hP
  let linear := cs.filter (fun G => G.totalDegree ≤ 1)
  let nonlinear := cs.filter (fun G => 2 ≤ G.totalDegree)
  let trace (G : MvPolynomial (Fin 2) ℂ) := T.filter (fun p => eval (fun i => (p i : ℂ)) G = 0)
  let E := linear.biUnion trace
  have hcard' : cs.card ≤ d := hcard.trans (hPd ▸ hd)
  refine ⟨E, nonlinear, ?_, ?_, (Finset.card_filter_le _ _).trans hcard', ?_, ?_⟩
  · intro p hp
    obtain ⟨G, _, hpG⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpG).1
  · calc
      E.card ≤ ∑ G ∈ linear, (trace G).card := Finset.card_biUnion_le
      _ ≤ ∑ _G ∈ linear, 4 := Finset.sum_le_sum fun G hG =>
        p421 (hcs G (Finset.mem_filter.mp hG).1).1.ne_zero
          (Finset.mem_filter.mp hG).2 T hT
      _ = 4 * linear.card := by simp [Nat.mul_comm]
      _ ≤ 4 * d := Nat.mul_le_mul_left 4 ((Finset.card_filter_le _ _).trans hcard')
  · intro G hG
    obtain ⟨hG, hlow⟩ := Finset.mem_filter.mp hG
    exact ⟨(hcs G hG).1, hlow, (hcs G hG).2.2.trans (hPd ▸ hd)⟩
  · intro p hp
    obtain ⟨hpT, hpE⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨G, hG, hz⟩ := hfind (fun i => (p i : ℂ)) (hPz p hpT)
    refine ⟨G, Finset.mem_filter.mpr ⟨hG, ?_⟩, hz⟩
    by_contra! hsmall
    exact hpE (Finset.mem_biUnion.mpr
      ⟨G, Finset.mem_filter.mpr ⟨hG, by omega⟩, Finset.mem_filter.mpr ⟨hpT, hz⟩⟩)
end A4RealSplit
namespace A4RealSplit
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p216 (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p192 {f : Fin 2 → MvPolynomial (Fin 2) ℂ}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Fin 2) ℂ) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have h1 : ((algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) (coeffLegacy d P) * d.prod fun i e => f i ^ e).totalDegree
      ≤ (d.prod fun i e => f i ^ e).totalDegree := by
    have hc : (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) (coeffLegacy d P)).totalDegree = 0 := by
      simp [MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine h1.trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hp0 : (f 0 ^ d 0).totalDegree ≤ d 0 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 0) (hf 0)).trans_eq (Nat.mul_one _))
  have hp1 : (f 1 ^ d 1).totalDegree ≤ d 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 1) (hf 1)).trans_eq (Nat.mul_one _))
  have hmul := (MvPolynomial.totalDegree_mul (f 0 ^ d 0) (f 1 ^ d 1)).trans (add_le_add hp0 hp1)
  refine hmul.trans ?_
  simpa only [p216] using le_totalDegree hd
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p404 {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (hdeg2 : 2 ≤ G.totalDegree) {α β : ℂ} {T : Finset (Fin 2 → ℂ)}
    (hcard : G.totalDegree < T.card)
    (hT_line : ∀ p ∈ T, p 1 = α * p 0 + β)
    (hT_zero : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) G = 0) : False := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0, X 1 + C α * X 0 + C β]
  let g : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0, X 1 - C α * X 0 - C β]
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval f
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval g
  have hgf : ∀ P, ψ (φ P) = P := by
    intro P
    have hcomp : ψ.comp φ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  have hfg : ∀ P, φ (ψ P) = P := by
    intro P
    have hcomp : φ.comp ψ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  let e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hfg) (AlgHom.ext hgf)
  let H : MvPolynomial (Fin 2) ℂ := φ G
  have hH_irr : Irreducible H := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hG
  have hf_deg : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [f]
    · change (X 1 + C α * X 0 + C β : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hg_deg : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [g]
    · change (X 1 - C α * X 0 - C β : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hH_deg : H.totalDegree = G.totalDegree := by
    apply le_antisymm (p192 hf_deg G)
    have h1 := p192 hg_deg H
    rwa [show ψ H = G from hgf G] at h1
  let h : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H
  have hh_deg : h.natDegree ≤ H.totalDegree := by
    change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H).natDegree ≤ H.totalDegree
    conv_lhs => rw [H.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro d hd
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hd1 : d 1 = 0
    · rw [hd1, pow_zero, mul_one, Polynomial.algebraMap_eq]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      have hle : d 0 + d 1 ≤ H.totalDegree := by
        simpa only [p216] using le_totalDegree hd
      omega
    · rw [zero_pow hd1, mul_zero, mul_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hh_eval : ∀ x : ℂ, Polynomial.eval x h = MvPolynomial.eval ![x, α * x + β] G := by
    intro x
    have h1 : Polynomial.eval x h = MvPolynomial.eval ![x, 0] H := by
      have : (Polynomial.evalRingHom x).comp (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]).toRingHom =
          MvPolynomial.eval ![x, 0] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun this H
    rw [h1]
    have h2 : (MvPolynomial.eval ![x, 0]).comp φ.toRingHom = MvPolynomial.eval ![x, α * x + β] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [φ, f]
    exact RingHom.congr_fun h2 G
  have hT_inj : Function.Injective (fun p : T => (p : (Fin 2 → ℂ)) 0) := by
    intro p q hpq
    dsimp only at hpq
    apply Subtype.ext
    ext i; fin_cases i
    · exact hpq
    · change (p : (Fin 2 → ℂ)) 1 = (q : (Fin 2 → ℂ)) 1
      rw [hT_line p.1 p.2, hT_line q.1 q.2, hpq]
  have hh_roots : ∀ p : T, Polynomial.eval ((p : (Fin 2 → ℂ)) 0) h = 0 := by
    intro p
    rw [hh_eval]
    have heq : ![(p : (Fin 2 → ℂ)) 0, α * (p : (Fin 2 → ℂ)) 0 + β] = (fun i => (p : (Fin 2 → ℂ)) i) := by
      ext i; fin_cases i
      · simp
      · change α * (p : (Fin 2 → ℂ)) 0 + β = (p : (Fin 2 → ℂ)) 1
        exact (hT_line p.1 p.2).symm
    rw [heq]
    exact hT_zero p.1 p.2
  have hh_zero : h = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h hT_inj hh_roots
    rw [Fintype.card_coe]
    omega
  have hcoeff_zero : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → H.coeff d = 0 := by
    intro d hd1
    have hcoeff_h : h.coeff (d 0) = H.coeff d := by
      change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H).coeff (d 0) = H.coeff d
      conv_lhs => rw [H.as_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]) (monomial d (coeffLegacy d H))).coeff (d 0) =
          coeffLegacy d H := by
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp [hd1, Polynomial.algebraMap_eq]
      rw [Finset.sum_eq_single d]
      · exact hterm
      · intro e _ hed
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases he1 : e 1 = 0
        · rw [he1, pow_zero, mul_one, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
          split_ifs with he0
          · exfalso; apply hed
            ext i; fin_cases i
            · exact (by omega : e 0 = d 0)
            · exact (by omega : e 1 = d 1)
          · rfl
        · simp [zero_pow he1]
      · intro hd_not
        rw [hterm]
        exact MvPolynomial.notMem_support_iff.mp hd_not
    rw [← hcoeff_h, hh_zero, Polynomial.coeff_zero]
  have hdvd : X (1 : Fin 2) ∣ H := by
    refine ⟨∑ d ∈ H.support, MvPolynomial.monomial (d - Finsupp.single 1 1) (H.coeff d), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [H.as_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1_pos : 1 ≤ d 1 := by
      by_contra h0
      exact MvPolynomial.mem_support_iff.mp hd (hcoeff_zero d (by omega))
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hadd : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) = d := by
      ext i; fin_cases i
      · simp
      · simp; omega
    rw [hadd]
  have hX1_not_unit : ¬ IsUnit (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
    intro hu
    have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    simp at this
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_unit : IsUnit Q := (hH_irr.isUnit_or_isUnit hQ).resolve_left hX1_not_unit
  have h1 : H.totalDegree = 1 := by
    rw [hQ, totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 1) hQ_unit.ne_zero,
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hQ_unit).2, MvPolynomial.totalDegree_X, add_zero]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prove_H2 :
  ∀ (G : MvPolynomial (Fin 2) ℂ) (p q : Fin 2 → ℂ) (B : Finset (Fin 2 → ℂ)),
    Irreducible G → 2 ≤ G.totalDegree → p ≠ q →
    (∀ r ∈ B, r ∈ line[ℂ, p, q] ∧ eval r G = 0) → B.card ≤ G.totalDegree := by
  intro G p q B hG hdeg hpq hB
  by_contra! hcard
  obtain ⟨σ, hdir⟩ : ∃ σ : Fin 2 ≃ Fin 2, q (σ 0) - p (σ 0) ≠ 0 := by
    by_cases h : q 0 = p 0
    · refine ⟨Equiv.swap 0 1, ?_⟩
      rw [Equiv.swap_apply_left, sub_ne_zero]
      intro he
      apply hpq
      ext i
      fin_cases i
      · exact h.symm
      · exact he.symm
    · exact ⟨Equiv.refl _, sub_ne_zero.mpr h⟩
  let flip (r : Fin 2 → ℂ) : Fin 2 → ℂ := fun i => r (σ i)
  have hflip : Function.Injective flip := fun r s h => by
    funext i
    simpa [flip] using congrFun h (σ.symm i)
  let G' := MvPolynomial.renameEquiv ℂ σ.symm G
  have hG' : Irreducible G' := (MulEquiv.irreducible_iff
    (MvPolynomial.renameEquiv ℂ σ.symm).toMulEquiv).mpr hG
  have hdeg' : G'.totalDegree = G.totalDegree := MvPolynomial.totalDegree_renameEquiv _ _
  let α := (q (σ 1) - p (σ 1)) / (q (σ 0) - p (σ 0))
  let β := p (σ 1) - α * p (σ 0)
  apply p404 hG' (hdeg' ▸ hdeg) (α := α) (β := β)
    (T := B.image flip) (by simpa [hdeg', Finset.card_image_of_injective _ hflip])
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hB x hx).1
    have hx' (i) : x i = t * (q i - p i) + p i := by
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using congrFun ht.symm i
    change x (σ 1) = α * x (σ 0) + β
    rw [hx' (σ 1), hx' (σ 0)]
    dsimp only [α, β]
    field_simp
    ring
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    change MvPolynomial.eval (flip x) (MvPolynomial.rename σ.symm G) = 0
    rw [MvPolynomial.eval_rename]
    simpa [flip, Function.comp_def] using (hB x hx).2
end A4RealSplit
namespace A4RealSplit
open EuclideanGeometry MvPolynomial
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p475 (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card ≤ n → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
      ∀ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) →
        (A.card : ℝ) ≤ c * (n : ℝ)^2 :=
  four_lines prove_H1 prove_H2 p267 d c hc
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem all_four (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card ≤ n → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ((linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard : ℝ) ≤ c * (n : ℝ)^2 := by
  obtain ⟨N, hN⟩ := p475 d c hc
  refine ⟨N, fun n hn S hS hcap F hF hd hz => ?_⟩
  have hf : (linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))).Finite := by
    apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact ⟨p, hp, q, hq, he⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact hN n hn S hS hcap F hF hd hz _ (fun L hL => hf.mem_toFinset.mp hL)
end A4RealSplit
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem solve : OMA.R_Erdos101_erdos_101_R1.H2 := by
  intro d ε hε
  obtain ⟨N, hN⟩ := A4RealSplit.all_four d ε hε
  refine ⟨N, ?_⟩
  intro n hn S hS hcap F hF _ hd hz
  exact hN n hn S hS hcap F hF hd hz
end OMA.P_Erdos101_erdos_101_R1_H2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem OMA.AllFourSolution : OMA.R_Erdos101_erdos_101_R1.H2 := OMA.P_Erdos101_erdos_101_R1_H2.solve
end
end
