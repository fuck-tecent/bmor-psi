import Conjectures.Goldbach.AlreadRationalRadical.ProjectivePointFiltrations
import Conjectures.Goldbach.AlreadRationalRadical.ColumnRankLifts
import Conjectures.Goldbach.AlreadRationalRadical.DyadicSamples

/-! 将测地线上的极限量表示成积分，并用相容性比较模型。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M19157 -/
section
open Polynomial Matrix
noncomputable section
namespace APF.ResGeo.RatOnePt
variable {K:Type} [Field K] {k:ℕ} {b:Fin k → K} {l:Fin k → OnePoint K} {n:Fin k → ℕ}
section Entries
variable {A:Type} [CommRing A] (g g':SpecialLinearGroup (Fin 2) A) (t:Aˣ)
/-- 核对(g*g') i j与和相等 -/
theorem mulEqAdd3 (i j:Fin 2):(g*g') i j = g i 0*g' 0 j+g i 1*g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
/-- 验证差满足g -/
theorem specInvExplEq:g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
/-- 由specGroup2推得mul653 -/
theorem mul653 (j:Fin 2) :
    ((specGroup2 t)⁻¹*g) 0 j = t*g 0 j ∧ ((specGroup2 t)⁻¹*g) 1 j = (t⁻¹:Aˣ)*g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := specInvExplEq (specGroup2 t)
  rw [mulEqAdd3, mulEqAdd3, h₀, h₁, h₂, h₃]
  simp [specGroup2]
/-- 由specGroup2推得mul619 -/
theorem mul619 (i:Fin 2) :
    (g*(specGroup2 t)⁻¹) i 0 = t*g i 0 ∧ (g*(specGroup2 t)⁻¹) i 1 = (t⁻¹:Aˣ)*g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := specInvExplEq (specGroup2 t)
  rw [mulEqAdd3, mulEqAdd3, h₀, h₁, h₂, h₃]
  simp [specGroup2, mul_comm]
end Entries
/-- 逐项，将elimSplit化为积 -/
theorem univEqMul2:elimSplit n Finset.univ (fun v => (b v:OnePoint K)) = monicMonic b n*monicMonic b n := by
  rw [elimSplit, monicMonic, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]
/-- 对s归纳证幂整除和 -/
theorem powDvdAdd4 {D:ℕ} {x y:K[X]} (h:NatVAdd n Finset.univ (fun v => (b v:OnePoint K)) l D x y) (v:Fin k) :
    (X-C (b v))^(2*n v) ∣ C ((specGroup4 (l v))⁻¹ 1 0)*x+C ((specGroup4 (l v))⁻¹ 1 1)*y := by
  have hd:(X-C (b v))^(2*n v) ∣ elimVAdd (l v) x y := by
    rcases eq_or_ne (elimVAdd (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(specInvExplEq _).2.2.1, (specInvExplEq _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1)*x+C 0*y
    simpa [elimVAdd] using hd
  | coe c =>
    change _ ∣ C (-c)*x+C 1*y
    convert hd using 1
    simp [elimVAdd, sub_eq_neg_add]
/-- 用presheafRing推出SpecFunc -/
theorem onePt28 (hb:Function.Injective b) (g:SpecialLinearGroup (Fin 2) (RatFunc K)) {D:Fin 2 → ℕ}
    {x y:Fin 2 → K[X]} (h: ∀ j, NatVAdd n Finset.univ (fun v => (b v:OnePoint K)) l (D j) (x j) (y j))
    (h₀: ∀ j, g 0 j = mNePoly (x j)/mNePoly (monicMonic b n)) (h₁: ∀ j, g 1 j = mNePoly (y j)/mNePoly (monicMonic b n)) (v:Fin k) :
    SpecFunc (b v:OnePoint K) ((coeffEqSupp (specGroup4 (l v))*specGroup2 (ratFunc34 (b v) (n v)))⁻¹*g) := by
  obtain ⟨q, hq, e⟩ := evalNePow n hb v
  have hu := pow_ne_zero (n v) (evalNeZero (b v))
  have hq₀:mNePoly q ≠ 0 := iffNotIffNotNotNot (by rintro rfl; simp at hq)
  have row (i j):((coeffEqSupp (specGroup4 (l v)))⁻¹*g) i j =
      mNePoly (C ((specGroup4 (l v))⁻¹ i 0)*x j+C ((specGroup4 (l v))⁻¹ i 1)*y j)/(aevalId (b v)^n v*mNePoly q) := by
    rw [← map_inv, mulEqAdd3, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, subEqEvalE, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  have rev (a b : Matrix.SpecialLinearGroup (Fin 2) (RatFunc K)) : (a*b)⁻¹ = b⁻¹*a⁻¹ := by group
  rw [rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(mul653 _ _ j).1, row, ratFunc34, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact presheafRing _ hq
  · obtain ⟨p, hp⟩ := powDvdAdd4 (h j) v
    rw [(mul653 _ _ j).2, row, hp, ratFunc34, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, subEqEvalE]
    convert presheafRing p hq using 1
    field_simp
    ring
/-- 选取g满足NullH -/
theorem nullCondId (hb:Function.Injective b) {G:ℕ} {x y x' y':K[X]} (hG:G ≤ ∑ v, n v)
    (h:NatVAdd n Finset.univ (fun v => (b v:OnePoint K)) l (∑ v, n v-G) x y)
    (h':NatVAdd n Finset.univ (fun v => (b v:OnePoint K)) l (∑ v, n v+G) x' y')
    (hd:x*y'-y*x' = elimSplit n Finset.univ fun v => (b v:OnePoint K)) :
    ∃ g, NullH b (fun v => specGroup4 (l v)) n G g ∧ g 0 0 = mNePoly x/mNePoly (monicMonic b n) ∧ g 1 0 = mNePoly y/mNePoly (monicMonic b n) := by
  have hQ := iffNotIffNotNotNot (valNeZero62 b n)
  let g:SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![mNePoly x/mNePoly (monicMonic b n), mNePoly x'/mNePoly (monicMonic b n); mNePoly y/mNePoly (monicMonic b n), mNePoly y'/mNePoly (monicMonic b n)], by
      have := congrArg mNePoly hd
      rw [univEqMul2, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, onePt28 (l := l) (n := n) hb g (D := ![∑ v, n v-G, ∑ v, n v+G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g*(specGroup2 (ratFunc23 K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact presheafRing _ (evalNeZero13 n hs)
  · have up {p:K[X]} (hp:p.natDegree ≤ ∑ v, n v-G) := ratOnePt (G:ℤ) (p := p) (valNeZero62 b n)
      (by rw [natEqSum]; omega)
    have down {p:K[X]} (hp:p.natDegree ≤ ∑ v, n v+G) := ratOnePt (-G:ℤ) (p := p) (valNeZero62 b n)
      (by rw [natEqSum]; omega)
    have hX:((ratFunc23 K G)⁻¹:(RatFunc K)ˣ) = (RatFunc.X:RatFunc K)^(-G:ℤ) := by simp [ratFunc23]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (mul619 g _ 0).1 ▸ up h.1
    · rw [(mul619 g _ 0).2, hX]; exact down h'.1
    · exact (mul619 g _ 1).1 ▸ up h.2.1
    · rw [(mul619 g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]
/-- 选取f满足IsCoprime -/
theorem natEqMap {x y:K[X]} (h:x ≠ 0 ∨ y ≠ 0) :
    ∃ f f':K[X], IsCoprime f f' ∧ f*y = f'*x := by
  classical
  have hd:gcd x y ≠ 0 := fun h₀ => by simp [gcd_eq_zero_iff] at h₀; tauto
  obtain ⟨f, hf⟩ := gcd_dvd_left x y
  obtain ⟨f', hf'⟩ := gcd_dvd_right x y
  refine ⟨f, f', ?_, by linear_combination f*hf'-f'*hf⟩
  obtain ⟨u, u', e⟩ := exists_gcd_eq_mul_add_mul x y
  exact ⟨u, u', mul_left_cancel₀ hd (by linear_combination -e-u*hf-u'*hf')⟩
/-- 化简证使g₀ 0 0与f.eval s相等 -/
theorem evalEqEval {g:SpecialLinearGroup (Fin 2) (RatFunc K)} {f f':K[X]} (hf:IsCoprime f f')
    (h:mNePoly f*g 1 0 = mNePoly f'*g 0 0) (s:K) :
    ∃ (t:(RatFunc K)ˣ) (β:RatFunc K) (g₀:SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, ElimDeg (s:OnePoint K) ((g*(specGroup2 t*specGroup β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g*(specGroup2 t*specGroup β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ:SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := gEqMul (g⁻¹*SpecialLinearGroup.map mNePoly κ) <| by
    rw [mulEqAdd3, (specInvExplEq g).2.2.1, (specInvExplEq g).2.2.2]
    change _*mNePoly f+_*mNePoly f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨onePtMem s (κ i j), by simp [RatFunc.eval_algebraMap]⟩
end APF.ResGeo.RatOnePt
end
end

/- P.M35781 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M}
/-- 将card值化为p+1 -/
theorem onePtE:Fintype.card (OnePoint (ZMod p)) = p+1 :=
  Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
/-- 改写得∃t u,s≠t∧s≠u∧t≠u -/
theorem sNe2 (s:OnePoint (ZMod p)): ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨t, ht, u, hu, h⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase s).card by
    have := (Fact.out:p.Prime).two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, onePtE]; omega)
  exact ⟨t, u, (Finset.ne_of_mem_erase ht).symm, (Finset.ne_of_mem_erase hu).symm, h⟩
/-- 将dist值化为dist x y -/
theorem Action.dist132 {G:Type} [Group G] (a:Action G M) (g:G) (x y:M.F) :
    dist (a.smul g x) (a.smul g y) = dist x y := (isoCone2 _ _).dist_eq x y
namespace PHM
variable {X Y:PHM a}
/-- 按定义，将a.smul化为数乘 -/
theorem setoidE6 (X:PHM a) (g:evGL p) (s) :
    a.smul g (X.ptFil s) = (1/2:ℝ≥0) • (APF.RMA.box (X.F (g.1 (ptVec s))) (X.H (toLinOnePt g (ptCovec s)))) := by
  rw [← X.smul_F g _ (valNeZero5 s), ← X.smul_H g _ (linZeroApply s), ptFil, Action.smul, cone2, coneE]
  rfl
/-- 选取g实现a.smul等式 -/
theorem setoid21 (s s':OnePoint (ZMod p)) :
    ∃ g:evGL p, ∀ X:PHM a, a.smul g (X.ptFil s) = X.ptFil s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := sNe2 s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := sNe2 s'
  obtain ⟨g, -, π, hs, -, -, -, -, h⟩ := evGL.finsuppLapply6 h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h s
  exact ⟨g, fun X => by rw [setoidE6, e, e', X.F_smul r _ hr, X.H_smul r' _ hr', hs, ptFil]⟩
/-- 将dist化为距离 -/
theorem dist45 (X Y:PHM a) (s s'):dist (X.ptFil s) (Y.ptFil s) = dist (X.ptFil s') (Y.ptFil s') := by
  obtain ⟨g, h⟩ := setoid21 (a := a) s s'
  rw [← h, ← h, Action.dist132]
/-- 按定义，把幂化为商 -/
theorem setoidEqPow (X:PHM a) (s):radius (X.ptFil s)^2 = radius (X.f 0)^2/2 := by
  classical
  rw [← matEqPow, X.topSmul.mat87, ite_eq_left rfl, pairing, matEqPow]
/-- 核对ptFil对半径的影响 -/
theorem setoidE4 (X:PHM a) (s s'):radius (X.ptFil s) = radius (X.ptFil s') :=
  (sq_eq_sq₀ (valNN _) (valNN _)).1 (by rw [setoidEqPow, setoidEqPow])
/-- 将cPair值化为pairing X Y/2 -/
theorem Compatible.mat115 (h:Compatible X Y) (s):cPair (X.ptFil s) (Y.ptFil s) = pairing X Y/2 := by
  classical
  rw [h.mat87, ite_eq_left rfl]
/-- 化简证cPair为零 -/
theorem Compatible.matEqZero12 (h:Compatible X Y) (h0:pairing X Y = 0) (s t):cPair (X.ptFil s) (Y.ptFil t) = 0 := by
  classical
  rw [h.mat87, h0]
  simp
/-- 推出radius X.V^2=2*radius (X.f 0)^2 -/
theorem pow82 (X:PHM a):radius X.V^2 = 2*radius (X.f 0)^2 := by
  rw [V, powEqMat, X.pairFF0, X.pow12 (valNeZero3 1)]
  ring
/-- 线性组合证cPair为零 -/
theorem matEqZero28 (X:PHM a) (s):cPair (X.ptFil s) ((1/2:ℝ≥0) • X.V) = 0 := by
  have h := powEqMat (X.ptFil s) ((1/2:ℝ≥0) • X.V)
  rw [(X.setoid2 s).1, X.pow12 (valNeZero5 s), setoidEqPow, val3, mul_pow, pow82] at h
  push_cast at h
  linarith
/-- 把距离界分成两段 -/
theorem distBd115 (X Y:PHM a) (s) :
    dist (X.ptFil s) (Y.ptFil s) ≤ (dist (X.f 0) (Y.f 0)+dist (X.h 0) (Y.h 0))/2 := by
  have h₁:dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    have e:(sgZMod5 p 0 1).1 (e p 0) = e p 1 := by simp [sgZMod5]
    rw [f, f, ← e, ← X.smul_F _ _ (valNeZero3 0), ← Y.smul_F _ _ (valNeZero3 0), Action.dist132]
  have h₂ := distBd (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [dist45 X Y s OnePoint.infty, ptFil, ptFil, RMA.distE]
  change _*dist (APF.RMA.box (X.f 1) (X.h 0)) (APF.RMA.box (Y.f 1) (Y.h 0)) ≤ _
  push_cast
  linarith
/-- 选取g实现ptFil等式 -/
theorem rkEqSetoid (ι:ℕ ↪ ℕ): ∃ g:evGL p, ∀ (X:PHM a) s, (X.rkBd ι).ptFil s = a.smul g (X.ptFil s) := by
  obtain ⟨g, hg⟩ := evGL.derE (p := p) (n := 2) (fun i => e p (ι i)) (fun i => coordFn p (ι i))
    (fun i => evMono _) fun i j => by simp [Fin.val_inj]
  have h₀ := hg 0
  have h₁ := hg 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  have hvAux: ∀ s, g.1 (ptVec s) = zMod14 ι (ptVec s) := by
    rintro (_ | s)
    · exact h₁.1.trans (zMod10 ι 1).symm
    · change g.1 (e p 0+s • e p 1) = zMod14 ι (e p 0+s • e p 1)
      rw [map_add, map_add, map_smul, map_smul, h₀.1, h₁.1, zMod10, zMod10]
  have hφ: ∀ s, toLinOnePt g (ptCovec s) = finsuppDom ι (ptCovec s) := by
    rintro (_ | s)
    · exact h₀.2.trans (finsuppLapply ι 0).symm
    · change toLinOnePt g (s • coordFn p 0-coordFn p 1) = finsuppDom ι (s • coordFn p 0-coordFn p 1)
      rw [← finsuppLapply] at h₀ h₁
      rw [toLinOnePt, finsuppDom, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg₂ (s • · - ·) h₀.2 h₁.2
  exact ⟨g, fun X s => by rw [setoidE6, hvAux, hφ]; rfl⟩
end PHM
end APF.ResGeo
end
end

/- P.M56694 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ZeroNeOneOnePt
open RMA CAT0 PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M} {X Y Z:PHM a}
/-- ZMod与OnePoint.infty不等 -/
theorem zNeOnePt:((0:ZMod p):OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
/-- ZMod与1:ZMod p不等 -/
theorem zero_ne_one':((0:ZMod p):OnePoint (ZMod p)) ≠ (1:ZMod p) := OnePoint.coe_injective.ne zero_ne_one
/-- OnePoint.infty与ZMod不等 -/
theorem oneNeMod:OnePoint.infty ≠ ((1:ZMod p):OnePoint (ZMod p)) := OnePoint.infty_ne_coe _
/-- 将ptVec值化为e p 0 -/
theorem zMod16:ptVec ((0:ZMod p):OnePoint (ZMod p)) = e p 0 := by
  change e p 0+(0:ZMod p) • e p 1 = _
  rw [zero_smul, add_zero]
/-- 将ptVec值化为e p 0+e p 1 -/
theorem zEqAdd3:ptVec ((1:ZMod p):OnePoint (ZMod p)) = e p 0+e p 1 := by
  change e p 0+(1:ZMod p) • e p 1 = _
  rw [one_smul]
/-- 将ptCovec化为差 -/
theorem zEqSub:ptCovec ((1:ZMod p):OnePoint (ZMod p)) = coordFn p 0-coordFn p 1 := by
  change (1:ZMod p) • coordFn p 0-coordFn p 1 = _
  rw [one_smul]
/-- 将H值化为X.h 1 -/
theorem zModE59 (X:PHM a):X.H (ptCovec ((0:ZMod p):OnePoint (ZMod p))) = X.h 1 := by
  change X.H ((0:ZMod p) • coordFn p 0-coordFn p 1) = _
  rw [zero_smul, zero_sub, ← neg_one_smul (ZMod p), X.H_smul _ _ (neg_ne_zero.2 one_ne_zero)]
/-- 选取g满足a.smul -/
theorem setoidE10 {s t u s' t' u':OnePoint (ZMod p)} (h₁:s ≠ t) (h₂:s ≠ u) (h₃:t ≠ u)
    (h₁':s' ≠ t') (h₂':s' ≠ u') (h₃':t' ≠ u'): ∃ g:evGL p, ∀ X:PHM a,
      a.smul g (X.ptFil s) = X.ptFil s' ∧ a.smul g (X.ptFil t) = X.ptFil t' ∧ a.smul g (X.ptFil u) = X.ptFil u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, h⟩ := evGL.finsuppLapply6 h₁ h₂ h₃ h₁' h₂' h₃'
  have move: ∀ (X:PHM a) c, a.smul g (X.ptFil c) = X.ptFil (π c) := fun X c => by
    obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h c
    rw [setoidE6, e, e', X.F_smul r _ hr, X.H_smul r' _ hr', ptFil]
  exact ⟨g, fun X => by simp only [move, hs, ht, hu, and_self]⟩
/-- smul与box换序 -/
theorem contContEq (g:evGL p) (x y:M.F):a.smul g (APF.RMA.box x y) = (APF.RMA.box (a.smul g x) (a.smul g y)) := coneE _ _ x y
/-- 将cPair值化为cPair x y -/
theorem mat145 (g:evGL p) (x y:M.F):cPair (a.smul g x) (a.smul g y) = cPair x y := mat20 _ _ x y
/-- 将cPair值化为-pairing X Y/2 -/
theorem mat161 (h:Compatible X Y) {s t} (hst:s ≠ t):cPair (X.ptFil s) (Y.ptFil t) = -pairing X Y/2 := by
  classical
  rw [h.mat87, ite_eq_right hst]
/-- 验证点与超平面的BindD -/
theorem setoid6 (h:Compatible X Y) {s t} (hst:s ≠ t):BindD (Y.ptFil s) (Y.ptFil t) (X.ptFil s) :=
  (Y.setoid4 hst).iffStepComm.1 (h.setoidA9 hst).1
/-- 验证点与超平面的BindD -/
theorem setoid10 (h:Compatible X Y) {s t} (hst:s ≠ t):BindD (Y.ptFil s) (Y.ptFil t) (X.ptFil t) :=
  (Y.setoid4 hst).iffStepComm.1 (h.setoidA9 hst).2
/-- 将box值化为Z.ptFil s -/
theorem setoid22 (h:Compatible Z X) {s t} (hst:s ≠ t):(APF.RMA.box (APF.RMA.box (Z.ptFil s) (X.ptFil t)) (X.ptFil s)) = Z.ptFil s :=
  BindD.equivEqZero (X.setoid4 hst.symm) (setoid6 h hst).symm
/-- 环化简，将cPair化为商 -/
theorem matEqSub6 (h:Compatible Z X) {s t} (hst:s ≠ t) :
    cPair (APF.RMA.box (Z.ptFil s) (X.ptFil t)) (X.ptFil s) = (pairing Z X-pairing X X)/2 := by
  rw [matE, BindD.matBd (X.setoid4 hst.symm) (setoid6 h hst).symm (setoid6 X.topSmul hst).symm,
    mat161 X.topSmul hst, matE, h.mat115]
  ring
/-- 要求核对APF.RMA.box的等式 -/
def Setoid3 (Z X:PHM a):Prop := ∀ s t u, s ≠ t → s ≠ u → (APF.RMA.box (Z.ptFil s) (X.ptFil t)) = (APF.RMA.box (Z.ptFil s) (X.ptFil u))
/-- 替换box第2项X.ptFil t -/
theorem setoidE14 (h:Compatible Z X) {s t u} (hst:s ≠ t) (hsuAux:s ≠ u)
    (hN: -cPair (X.ptFil u) (APF.RMA.box (Z.ptFil s) (X.ptFil t)) ≤ (pairing Z X-pairing X X)/2) :
    (APF.RMA.box (Z.ptFil s) (X.ptFil t)) = (APF.RMA.box (Z.ptFil s) (X.ptFil u)) := by
  have topA := X.setoid4 hsuAux
  refine topA.equivEqZero ((topA.sEqStep _).2 (le_antisymm (topA.matNonpos _) ?_))
    (topA.stepA (h.setoidA9 hsuAux).1 topA.constConst) ?_
  · rw [matEqSub6 h hst, matE]
    linarith
  · rw [setoid22 h hst, setoid22 h hsuAux]
/-- 化简得Setoid3 Z.evalE3 X.evalE3 -/
theorem Setoid3.evalE3 (h:Setoid3 Z X):Setoid3 Z.evalE3 X.evalE3 := by
  obtain ⟨γ, hγ⟩ := evalEqSetoid (K := K) (p := p)
  intro s t u hst hsuAux
  simp only [hγ]
  exact h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne hsuAux)
end APF.ResGeo.ZeroNeOneOnePt
end
end

/- P.M11474 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ZeroNeOneOnePt
open RMA CAT0 PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M} {X Y Z:PHM a}
/-- 验证点与超平面的BindD -/
theorem setoidGe (h:Compatible Z X) (s):BindD ((1/2:ℝ≥0) • X.V) ((1/2:ℝ≥0) • X.V') (Z.ptFil s) :=
  (X.zeroNeOneSub.iffStepComm.1 (h.setoid5 s).1).stepH _
/-- 构造BindD所需见证 -/
theorem zOnePtGe (h:Compatible Z X):BindD ((1/2:ℝ≥0) • X.V) ((1/2:ℝ≥0) • X.V') ((1/2:ℝ≥0) • Z.V) ∧
    BindD ((1/2:ℝ≥0) • X.V) ((1/2:ℝ≥0) • X.V') ((1/2:ℝ≥0) • Z.V') := by
  obtain ⟨-, f₀, h₁⟩ := h.setoid5 (0:ZMod p)
  obtain ⟨-, f₁, h₀⟩ := h.setoid5 OnePoint.infty
  rw [zMod16] at f₀
  rw [zModE59] at h₁
  exact ⟨((X.zeroNeOneSub.iffStepComm.1 (X.zeroNeOneSub.stepA f₀ f₁)).stepH _).smul _,
    ((X.zeroNeOneSub.iffStepComm.1 (X.zeroNeOneSub.stepA h₀ h₁)).stepH _).smul _⟩
/-- 由APF.RMA.box构造hdA3 -/
def hdA3 (Z X:PHM a):M.F := (APF.RMA.box ((1/2:ℝ≥0) • Z.V) ((1/2:ℝ≥0) • X.V'))
/-- 改写证核对setoid26的box变换 -/
theorem setoid26 (h:Compatible Z X) (s t) :
    (APF.RMA.box (Z.F (ptVec s)) (X.H (ptCovec t))) = (APF.RMA.box (APF.RMA.box (Z.ptFil s) (X.ptFil t)) (hdA3 Z X)) := by
  rw [← (Z.setoid2 s).1, ← (X.setoid2 t).2]
  exact BindD.elimBoxEq2 (Z.zeroNeOneSub.smul _) (X.zeroNeOneSub.smul _).symm (setoidGe Z.topSmul s) (setoidGe h.symm t)
    (setoidGe h s).symm (setoidGe X.topSmul t).symm (zOnePtGe h).1.symm
/-- 改写证合并两次box运算 -/
theorem topParEq2 (h:Compatible Z X) {s t} (hst:s ≠ t) :
    (APF.RMA.box (APF.RMA.box (Z.F (ptVec s)) (X.H (ptCovec t))) (APF.RMA.box (Z.F (ptVec t)) (X.H (ptCovec s)))) = (APF.RMA.box (hdA3 Z X) (hdA3 Z X)) := by
  obtain ⟨topA, par⟩ := matHnEq (X.zeroNeOneSub.smul (1/2)).symm (Z.zeroNeOneSub.smul (1/2)) (zOnePtGe h).1.symm
    (zOnePtGe h).2.symm
  have comapBd := fun s t => BindD.box topA (par _ (setoidGe h s).symm (setoidGe Z.topSmul s))
    (par _ (setoidGe X.topSmul t).symm (setoidGe h.symm t))
  have zero := (matHnEq (X.setoid4 hst.symm) (Z.setoid4 hst) (setoid6 h hst).symm (setoid6 h hst.symm)).1
  rw [setoid26 h, setoid26 h, hdA3,
    BindD.elimBoxEq2 topA topA (comapBd s t) (comapBd t s) (comapBd s t) (comapBd t s) (matSmul topA), zero, xIdL]
/-- 改写证调整box第2项的H -/
theorem Setoid3.finsuppEqAdd (hf:Setoid3 Z X) (h:Compatible Z X) {s t u} (hst:s ≠ t) (hsuAux:s ≠ u) :
    (APF.RMA.box (Z.F (ptVec s)) (X.H (ptCovec t))) = (APF.RMA.box (Z.F (ptVec s)) (X.H (ptCovec u))) := by
  rw [setoid26 h, setoid26 h, hf s t u hst hsuAux]
/-- 选取g满足toLinOnePt -/
theorem sub127 {d:FpSpace p} {φ φ':FpDual p} (hφ:NZFS p φ) (hφ':NZFS p φ') (hd:φ d = 1)
    (hd':φ' d = 1) (ne:φ ≠ φ') :
    ∃ g:evGL p, g.1 (e p 0) = d ∧ toLinOnePt g (coordFn p 0) = φ ∧ toLinOnePt g (coordFn p 0-coordFn p 1) = φ' := by
  have hψ:NZFS p (φ-φ') := ⟨sub_ne_zero.2 ne, by
    filter_upwards [hφ.2, hφ'.2] with n h₁ h₂
    simp [h₁, h₂]⟩
  obtain ⟨v, hvAux⟩ := LinearMap.surjective_of_ne_zero hψ.1 1
  obtain ⟨g, hg⟩ := evGL.derE ![d, v-φ v • d] ![φ, φ-φ'] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simpa [Fin.forall_fin_two, hd, hd'] using hvAux)
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  rw [toLinOnePt, LinearMap.sub_comp]
  exact (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).trans (sub_sub_cancel φ φ')
/-- X.H φ换成X.H φ'不改变box -/
theorem Setoid3.natDeg (hf:Setoid3 Z X) (h:Compatible Z X) {d:FpSpace p} {φ φ':FpDual p} (hφ:NZFS p φ)
    (hφ':NZFS p φ') (hd:φ d ≠ 0) (hd':φ' d ≠ 0):(APF.RMA.box (Z.F d) (X.H φ)) = (APF.RMA.box (Z.F d) (X.H φ')) := by
  rw [← X.H_smul _ φ (inv_ne_zero hd), ← X.H_smul _ φ' (inv_ne_zero hd')]
  by_contra ne
  obtain ⟨g, h₀, h₁, h₂⟩ := sub127 (d := d) (hφ.smul (inv_ne_zero hd)) (hφ'.smul (inv_ne_zero hd'))
    (by simp [hd]) (by simp [hd']) fun e => ne (by rw [e])
  have key := congrArg (a.smul g) (hf.finsuppEqAdd h zNeOnePt zero_ne_one')
  rw [contContEq, contContEq, Z.smul_F g _ (valNeZero5 _), X.smul_H g _ (linZeroApply _), X.smul_H g _ (linZeroApply _),
    zMod16, zEqSub, h₀] at key
  exact ne (h₁ ▸ h₂ ▸ key)
/-- 通过epsilon构造epsilonSpec3 -/
def epsilonSpec3 (d:FpSpace p):FpDual p := Classical.epsilon fun φ => NZFS p φ ∧ φ d ≠ 0
/-- 用epsilon_spec推出NZFS -/
theorem valNeZero220 {d:FpSpace p} (hd:d ≠ 0):NZFS p (epsilonSpec3 d) ∧ epsilonSpec3 d d ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := ringEqSm ![d] (by simpa using hd)
  exact Classical.epsilon_spec (p := fun φ => NZFS p φ ∧ φ d ≠ 0)
    ⟨φ 0, hφ 0, by simpa using (h 0 0).trans_ne one_ne_zero⟩
/-- 由APF.RMA.box构造hdA4 -/
def hdA4 (Z X:PHM a) (d:FpSpace p):M.F := (APF.RMA.box (Z.F d) (X.H (epsilonSpec3 d)))
section ThetaNullHeight
variable (hf:Setoid3 Z X) (h:Compatible Z X)
include hf h
/-- 把hdA4 Z X d化为APF.RMA.box -/
theorem Setoid3.hdZeroEq {d:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (hd:φ d ≠ 0) :
    hdA4 Z X d = (APF.RMA.box (Z.F d) (X.H φ)) := by
  have hd' := valNeZero220 (d := d) fun e => hd (by rw [e, map_zero])
  exact hf.natDeg h hd'.1 hφ hd'.2 hd
/-- 把hdA4化为APF.RMA.box -/
theorem Setoid3.setoidModEq (i:ℕ):hdA4 Z X (e p i) = (APF.RMA.box (Z.f i) (X.h i)) :=
  hf.hdZeroEq h (evMono i) (by simp)
/-- 把数乘化为hdA4 -/
theorem Setoid3.zEqNeEq (g:evGL p) (d) (hd:d ≠ 0):a.smul g (hdA4 Z X d) = hdA4 Z X (g.1 d) := by
  obtain ⟨hφ, h₁⟩ := valNeZero220 hd
  rw [hf.hdZeroEq h (d := g.1 d) (hφ.toLinOnePt g) (by simpa using h₁), hdA4, contContEq, Z.smul_F g d hd, X.smul_H g _ hφ]
/-- 化简证c•d换成d不改变hdA4 -/
theorem Setoid3.eqNeRootEq (c:ZMod p) (d) (hc:c ≠ 0):hdA4 Z X (c • d) = hdA4 Z X d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [smul_zero]
  obtain ⟨hφ, h₁⟩ := valNeZero220 hd
  rw [hf.hdZeroEq h hφ (by simp [hc, h₁]), Z.F_smul c d hc, hdA4]
/-- 改写证核对hdA4对box的影响 -/
theorem Setoid3.add584:(APF.RMA.box (hdA4 Z X (e p 0+e p 1)) (hdA4 Z X (e p 1))) =
    (APF.RMA.box (hdA4 Z X (e p 0)) (hdA4 Z X (e p 1))) := by
  have key: ∀ {s t}, s ≠ t → (APF.RMA.box (hdA4 Z X (ptVec s)) (hdA4 Z X (ptVec t))) = (APF.RMA.box (hdA3 Z X) (hdA3 Z X)) := fun hst => by
    rw [hf.hdZeroEq h (linZeroApply _) (mt iffTop.1 hst.symm),
      hf.hdZeroEq h (linZeroApply _) (mt iffTop.1 hst), topParEq2 h hst]
  have := (key oneNeMod.symm).trans (key zNeOnePt).symm
  rwa [zMod16, zEqAdd3] at this
end ThetaNullHeight
/-- 化简得L2F.IsOpp (X.f i) (X.h i) -/
theorem eqNeElim (X:PHM a) (i:ℕ):L2F.IsOpp (X.f i) (X.h i) := X.valEqZero32 (evMono i) (by simp)
/-- 推出BindD (X.f i) (X.h i) (Z.f j) -/
theorem onePt20 (h:Compatible Z X) (i j:ℕ):BindD (X.f i) (X.h i) (Z.f j) :=
  (eqNeElim X i).iffStepComm.1 (h.impTopSmulEq (evMono i) (by simp) (valNeZero3 j)
    ((eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
/-- 推出BindD (X.f i) (X.h i) (Z.h j) -/
theorem eqNeElim4 (h:Compatible Z X) (i j:ℕ):BindD (X.f i) (X.h i) (Z.h j) :=
  (eqNeElim X i).iffStepComm.1 (h.impTopLeftNeZeroSmul (evMono i) (by simp) (evMono j)
    ((eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
/-- 化简得cPair (Z.f i) (X.h j)=0 -/
theorem matEqZero53 (h:Compatible Z X) {i j:ℕ} (ne:j ≠ i):cPair (Z.f i) (X.h j) = 0 := by
  rw [h.matEqInt2 (evMono j) (valNeZero3 i), ite_eq_left (by simp [ne])]
/-- 改写得cPair (Z.f 0) (X.f 1)=0 -/
theorem matEqZero116 (h:Compatible Z X):cPair (Z.f 0) (X.f 1) = 0 := by
  have := onePt20 h 1 0
  rwa [BindD, matEqZero53 h one_ne_zero, add_zero] at this
/-- 改写得cPair (Z.h 0) (X.h 1)=0 -/
theorem matEqZero112 (h:Compatible Z X):cPair (Z.h 0) (X.h 1) = 0 := by
  have := eqNeElim4 h 1 0
  rwa [BindD, matE, matEqZero53 h.symm zero_ne_one, zero_add] at this
/-- 由F和smulEq构造mulReal -/
def Setoid3.mulReal (hf:Setoid3 Z X) (h:Compatible Z X):SubFlag a where
  F := hdA4 Z X
  subgroupZMod_4 := hf.zEqNeEq h
  smulEq := hf.eqNeRootEq h
  mean := by rw [hf.setoidModEq h, L2F.addE, Z.mean, X.valEqZero89 (evMono 0), add_zero]
  hMatEqZero := by
    rw [hf.setoidModEq h, hf.setoidModEq h, BindD.matBd24 (eqNeElim X 0).symm (eqNeElim X 1).symm (onePt20 h 0 0).symm
      (onePt20 h 0 1).symm (eqNeElim4 X.topSmul 0 1).symm (onePt20 h 1 0).symm (onePt20 h 1 1).symm
      (eqNeElim4 X.topSmul 1 0).symm, Z.pairFF0, X.conePairing_H_H_eq_zero, matE, matEqZero53 h zero_ne_one, matEqZero53 h one_ne_zero]
    ring
  add9 := hf.add584 h
/-- 改写证环化简得Le X Z -/
theorem Setoid3.le (hf:Setoid3 Z X) (h:Compatible Z X):Le X Z := by
  have iooCarrier: ∀ i, (hf.mulReal h).F (e p i) = (APF.RMA.box (Z.f i) (X.h i)) := hf.setoidModEq h
  have log5: ∀ i, (hf.evalE3.mulReal h.evalE3).F (e p i) = (APF.RMA.box (Z.h i) (X.f i)) := fun i =>
    (hf.evalE3.setoidModEq h.evalE3 i).trans (by rw [evalId, evalId3L])
  refine (exIteEqLeft (hf.mulReal h) (hf.evalE3.mulReal h.evalE3) ?_ ?_).elim fun Y ⟨hF, hH⟩ => ?_
  rotate_left 2
  · have depGtSubring: ∀ i, Y.f i = (APF.RMA.box (Z.f i) (X.h i)) := fun i => (hF _).trans (iooCarrier i)
    have yh: ∀ i, Y.h i = (APF.RMA.box (Z.h i) (X.f i)) := fun i => by rw [← log5, PHM.h, hH _ (evMono i), injMono]
    have kf: ∀ i, X.IsBalancedAt 0 (Y.f i) := fun i => X.antipodal.iffStepComm.2 <|
      depGtSubring i ▸ BindD.box X.antipodal (onePt20 h 0 i) (eqNeElim4 X.topSmul 0 i)
    have hMap: ∀ i, X.IsBalancedAt 0 (Y.h i) := fun i => X.antipodal.iffStepComm.2 <|
      yh i ▸ BindD.box X.antipodal (eqNeElim4 h 0 i) (onePt20 X.topSmul 0 i)
    refine ⟨Y, Compatible.symm ⟨kf 0, hMap 0, kf 1, hMap 1⟩, ?_, ?_⟩
    · rw [depGtSubring, boxMidEqL, BindD.equivEqZero X.antipodal.symm (onePt20 h 0 0).symm]
    · rw [yh, boxMidEqL, BindD.equivEqZero X.antipodal (eqNeElim4 h 0 0)]
  · rw [iooCarrier, log5]
    exact (matHnEq X.antipodal.symm Z.antipodal (onePt20 h 0 0).symm (eqNeElim4 h 0 0).symm).1
  · rw [iooCarrier, log5, BindD.matBd24 (eqNeElim X 0).symm (eqNeElim X 1) (onePt20 h 0 0).symm (eqNeElim4 h 0 1).symm
      (onePt20 X.topSmul 0 1).symm (onePt20 h 1 0) (eqNeElim4 h 1 1) (eqNeElim4 X.topSmul 1 0), Z.conePairing_F_H_eq_zero,
      matEqZero112 h.symm, matEqZero116 h, matE, matEqZero53 X.topSmul zero_ne_one]
    ring
end APF.ResGeo.ZeroNeOneOnePt
end
end

/- P.M81484 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.DescentRange
open RMA CAT0 PHM ZeroNeOneOnePt
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
/-- 使g.1 (e p 0)与数乘相等 -/
theorem finsuppLapply10 {d:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (hd:φ d ≠ 0) :
    ∃ g:evGL p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ toLinOnePt g (coordFn p 0) = φ := by
  obtain ⟨g, hg⟩ := evGL.derE ![(φ d)⁻¹ • d] ![φ] (by simpa using hφ) (by simp [hd])
  exact ⟨g, hg 0⟩
/-- 化简得Y.f 0∈𝒦∧Y.h 0∈𝒦 -/
theorem limTendstoMem (Y:PHM a) {𝒦:Set M.F} (hc:IsClosed 𝒦) (hs: ∀ (c:ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb: ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (APF.RMA.box x y) ∈ 𝒦) (n:ℕ) (h: ∀ l > n, ∀ s, a.smul (sgZMod5 p 1 l) (Y.ptFil s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  have lim: ∀ s z, Tendsto (distUnder fun l => a.smul (sgZMod5 p 1 (l+n+1)) (Y.ptFil s)) atTop
      (𝓝 ((1/2:ℝ≥0) • z)) → z ∈ 𝒦 := fun s z hz => by
    have mulReal := hc.mem_of_tendsto hz (.of_forall fun k =>
      kMem4 (proj7 hs hb) k fun l _ => h _ (by omega) s)
    simpa [← mul_smul] using hs 2 _ mulReal
  exact ⟨lim _ _ (Y.tendstoGtSetoid n).1, lim _ _ (Y.tendstoGtSetoid n).2⟩
/-- 改写证c•z属于条件集 -/
theorem matMem16 (u:M.F) (c:ℝ≥0): ∀ z ∈ {z | 0 ≤ cPair z u}, c • z ∈ {z | 0 ≤ cPair z u} := fun z hz => by
  rw [Set.mem_ofPred_eq, mat4]
  exact mul_nonneg c.2 hz
/-- APF.RMA.box属于条件集 -/
theorem matMem19 (u:M.F): ∀ z ∈ {z | 0 ≤ cPair z u}, ∀ w ∈ {z | 0 ≤ cPair z u}, (APF.RMA.box z w) ∈ {z | 0 ≤ cPair z u} :=
  fun _ hz _ hw => kMem10 (matBd55 u).2 (matMem16 u) hz hw
/-- 双向比较证cPair为零 -/
theorem matEqZero12 (X:PHM a) (g:evGL p) {u:M.F}
    (h: ∀ s t, s ≠ t → cPair u (X.F (g.1 (ptVec s)))+cPair u (X.H (toLinOnePt g (ptCovec t))) = 0) (s) :
    cPair u (a.smul g (X.ptFil s)) = 0 := by
  have pair: ∀ s t, s ≠ t → cPair u (a.smul g (X.ptFil s))+cPair u (a.smul g (X.ptFil t)) = 0 := fun s t hst => by
    refine le_antisymm (L2F.IsOpp.matNonpos ((cone5 _ _).2 (X.setoid4 hst)) u) ?_
    rw [setoidE6, setoidE6, matE2, matE2, ← mul_add]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    linarith [h s t hst, h t s hst.symm, matBd u (X.F (g.1 (ptVec s))) (X.H (toLinOnePt g (ptCovec s))),
      matBd u (X.F (g.1 (ptVec t))) (X.H (toLinOnePt g (ptCovec t)))]
  obtain ⟨t, v, h₁, h₂, h₃⟩ := sNe2 s
  linarith [pair _ _ h₁, pair _ _ h₂, pair _ _ h₃]
/-- 选取N实现toLinOnePt等式 -/
theorem atTopE (g:evGL p) {n:ℕ} (hn: ∀ i < n, toLinOnePt g (coordFn p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, toLinOnePt (g*sgZMod5 p 1 l) (ptCovec s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (evGL.finsuppLapplyE4 g)
  refine ⟨N+n, fun l hl s i hi => ?_⟩
  have mul: ∀ j, toLinOnePt (g*sgZMod5 p 1 l) (coordFn p j) = toLinOnePt g (coordFn p (Equiv.swap 1 l j)) := fun j => by
    rw [← sgZMod10 _ (equivEqN 1 l)]
    rfl
  have h₀:toLinOnePt (g*sgZMod5 p 1 l) (coordFn p 0) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), hn i hi]
  have h₁:toLinOnePt (g*sgZMod5 p 1 l) (coordFn p 1) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_left, hN l (by omega), finsuppLapplyE2, ite_eq_right (by omega)]
  rcases s with _ | s
  · exact h₀
  · change s • toLinOnePt (g*sgZMod5 p 1 l) (coordFn p 0) (e p i)-toLinOnePt (g*sgZMod5 p 1 l) (coordFn p 1) (e p i) = 0
    rw [h₀, h₁, smul_zero, sub_zero]
section Descent
variable (i:ZApp a b)
/-- 点与超平面中i.lmIff为单射 -/
theorem inj59:Function.Injective i.lmIff := (isoCone2 _ _).injective
/-- 推出b.smul g z∈Set.range i.lmIff -/
theorem rangeMem20 {z:N.F} (h:z ∈ Set.range i.lmIff) (g:evGL p):b.smul g z ∈ Set.range i.lmIff := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, i.zModEq g x⟩
/-- 点与超平面中值域闭 -/
theorem clRange:IsClosed (Set.range i.lmIff) := (isoCone2 _ _).isClosedEmbedding.isClosed_range
/-- 按定义得c•z∈Set.range i.lmIff -/
theorem rangeMem5 (c:ℝ≥0): ∀ z ∈ Set.range i.lmIff, c • z ∈ Set.range i.lmIff := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, cone2 _ _ c x⟩
/-- 按定义证APF.RMA.box属于值域 -/
theorem rangeMem7: ∀ z ∈ Set.range i.lmIff, ∀ w ∈ Set.range i.lmIff, (APF.RMA.box z w) ∈ Set.range i.lmIff := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, coneE _ _ x y⟩
variable {Y:PHM b} (hf:Y.f 0 ∈ Set.range i.lmIff) (hh:Y.h 0 ∈ Set.range i.lmIff)
include hf in
/-- 改写得Y.F v∈Set.range i.lmIff -/
theorem rangeMem25 {v:FpSpace p} (hvAux:v ≠ 0):Y.F v ∈ Set.range i.lmIff := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hvAux
  obtain ⟨g, hg, -⟩ := finsuppLapply10 (d := v) (evMono j) hj
  rw [← Y.F_smul _ v (inv_ne_zero hj), show (v j)⁻¹ • v = g.1 (e p 0) from hg.symm, ← Y.smul_F g _ (valNeZero3 0)]
  exact rangeMem20 i hf g
include hh in
/-- 改写得Y.H φ∈Set.range i.lmIff -/
theorem rangeMem21 {φ:FpDual p} (hφ:NZFS p φ):Y.H φ ∈ Set.range i.lmIff := by
  obtain ⟨v, hvAux⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := finsuppLapply10 (d := v) hφ hvAux
  rw [← hg, ← Y.smul_H g _ (evMono 0)]
  exact rangeMem20 i hh g
include hf hh in
/-- 构造IsPtModel所需见证 -/
theorem invFunGt :
    IsPtModel a (fun v => Function.invFun i.lmIff (Y.F v)) fun φ => Function.invFun i.lmIff (Y.H φ) := by
  have F: ∀ {v}, v ≠ 0 → i.lmIff (Function.invFun i.lmIff (Y.F v)) = Y.F v := fun hvAux =>
    Function.invFun_eq (rangeMem25 i hf hvAux)
  have H: ∀ {φ}, NZFS p φ → i.lmIff (Function.invFun i.lmIff (Y.H φ)) = Y.H φ := fun hφ =>
    Function.invFun_eq (rangeMem21 i hh hφ)
  have lowE: ∀ x y, cPair x y = cPair (i.lmIff x) (i.lmIff y) := fun x y => (mat20 _ _ x y).symm
  have box: ∀ x y, i.lmIff (APF.RMA.box x y) = (APF.RMA.box (i.lmIff x) (i.lmIff y)) := coneE _ _
  have F₀ := F (valNeZero3 0)
  have F₁ := F (valNeZero3 1)
  have H₀ := H (evMono 0)
  have H₁ := H (evMono 1)
  have F₀₁:e p 0+e p 1 ≠ 0 := zEqAdd3 (p := p) ▸ valNeZero5 _
  have hFinsuppEqAdd:NZFS p (coordFn p 0+coordFn p 1) := by simpa [add67] using injectiveMono F₀₁
  refine ⟨fun g d hd => inj59 i ?_, fun g φ hφ => inj59 i ?_, fun c d hc => by rw [Y.F_smul c d hc],
    fun c φ hc => by rw [Y.H_smul c φ hc], ?_, ?_, ?_, ?_, ?_, inj59 i ?_, inj59 i ?_⟩
  · rw [i.zModEq, F hd, F (g.1.map_ne_zero_iff.2 hd), Y.smul_F g d hd]
  · rw [i.zModEq, H hφ, H (hφ.toLinOnePt g), Y.smul_H g φ hφ]
  · exact (coneE5 _ (i.logAbs Unit) _).symm.trans (F₀.symm ▸ Y.mean :)
  · exact (cone5 _ (i.logAbs Unit)).1 (F₀.symm ▸ H₀.symm ▸ Y.antipodal :)
  · rw [lowE, F₀, F₁, Y.pairFF0]
  · rw [lowE, F₀, H₁, Y.conePairing_F_H_eq_zero]
  · rw [lowE, H₀, H₁, Y.conePairing_H_H_eq_zero]
  · rw [box, box, F F₀₁, F₀, F₁, Y.box_F_add_self_left]
  · rw [box, box, H hFinsuppEqAdd, H₀, H₁, Y.box_H_add_self_left]
end Descent
/-- 在点与超平面中选取Z -/
theorem exEqv (i:ZApp a b) {Y:PHM b} (h: ∀ s, Y.ptFil s ∈ Set.range i.lmIff) :
    ∃ Z:PHM a, (Z.topNull i).Eqv Y := by
  obtain ⟨hf, hh⟩ := limTendstoMem Y (clRange i) (rangeMem5 i) (rangeMem7 i) 0
    fun l _ s => rangeMem20 i (h s) _
  exact ⟨(invFunGt i hf hh).toModel, Function.invFun_eq hf, Function.invFun_eq hh⟩
end APF.ResGeo.DescentRange
end
end

/- P.M23618 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
section
namespace PerfectInf
end PerfectInf
open APF.ResGeo.PerfectInf
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M N:FMS.{0} K}
section Action
variable {Γ:Type} [Group Γ] (a:Action Γ M) (g:Γ)
/-- 推出Isometry (a.smul g) -/
theorem PerfectInf.iso6:Isometry (a.smul g) := isoCone2 _ _
/-- 将cPair值化为cPair x y -/
theorem PerfectInf.mat104 (x y:M.F):cPair (a.smul g x) (a.smul g y) = cPair x y := mat20 _ _ x y
/-- 推出radius (a.smul g x)=radius x -/
theorem PerfectInf.coneActEq2 (x:M.F):radius (a.smul g x) = radius x := coneE4 _ _ x
/-- smul与box换序 -/
theorem PerfectInf.coneActEq (x y:M.F):a.smul g (APF.RMA.box x y) = (APF.RMA.box (a.smul g x) (a.smul g y)) := coneE _ _ x y
/-- 证明smul与数乘相容 -/
theorem PerfectInf.actE (t:ℝ≥0) (x:M.F):a.smul g (t • x) = t • a.smul g x := cone2 _ _ t x
/-- 推出(a.smul g x).mom1=x.mom1 -/
theorem PerfectInf.actEq4 (x:M.F):(a.smul g x).mom1 = x.mom1 := coneE5 _ _ x
/-- 验证a.smul满足L2F.stepCan -/
theorem PerfectInf.act3 {x y z:M.F} (h:L2F.stepCan x y z):L2F.stepCan (a.smul g x) (a.smul g y) (a.smul g z) :=
  (cone4 _ _).2 h
end Action
/-- 化简证使g.1 (e p 0)与v相等 -/
theorem PerfectInf.exDer2 {v:FpSpace p} {ψ:FpDual p} (hψ:NZFS p ψ) (h:ψ v = 1) :
    ∃ g:evGL p, g.1 (e p 0) = v ∧ toLinOnePt g (coordFn p 0) = ψ := by
  obtain ⟨g, hg⟩ := evGL.derE ![v] ![ψ] (by simpa using hψ) (by simpa using h)
  exact ⟨g, hg 0⟩
/-- 选取ψ使NZFS p ψ∧ψ v=1 -/
theorem PerfectInf.isHomIffCl {v:FpSpace p} (hvAux:v ≠ 0): ∃ ψ:FpDual p, NZFS p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := ringEqSm ![v] (by simpa using hvAux)
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
/-- 选取g使g.1 (e p 0)=v -/
theorem PerfectInf.zModE3 {v:FpSpace p} (hvAux:v ≠ 0): ∃ g:evGL p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := isHomIffCl hvAux
  exact (exDer2 hψ h).imp fun _ hg => hg.1
/-- 选取g满足g.1 -/
theorem PerfectInf.algEqDep {u v:FpSpace p} {φ ψ:FpDual p} (hφ:NZFS p φ) (hψ:NZFS p ψ) (h₁:φ u = 1)
    (h₂:φ v = 0) (h₃:ψ u = 0) (h₄:ψ v = 1) :
    ∃ g:evGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ toLinOnePt g (coordFn p 1) = ψ := by
  obtain ⟨g, hg⟩ := evGL.derE ![u, v] ![φ, ψ] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
/-- 选取g满足g.1 -/
theorem PerfectInf.exFilterOnePt {j v:FpSpace p} {ψ:FpDual p} (hj:j ≠ 0) (hψ:NZFS p ψ) (h0:ψ j = 0) (h:ψ v = 1) :
    ∃ g:evGL p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ toLinOnePt g (coordFn p 1) = ψ := by
  obtain ⟨φ, hφ, h₁⟩ := isHomIffCl hj
  have h₂:(φ-φ v • ψ) j = 1 := by simp [h₁, h0]
  refine algEqDep (φ := φ-φ v • ψ) ⟨fun h₃ => by simp [h₃] at h₂, ?_⟩ hψ h₂ (by simp [h]) h0 h
  filter_upwards [hφ.2, hψ.2] with n h₄ h₅
  simp [h₄, h₅]
/-- 使g.1 (e p 0)与ptVec s相等 -/
theorem PerfectInf.exSmulInvNeZero {s t:OnePoint (ZMod p)} (h:s ≠ t) :
    ∃ g:evGL p, g.1 (e p 0) = ptVec s ∧ g.1 (e p 1) = ptVec t := by
  have h₁:ptCovec t (ptVec s) ≠ 0 := fun h₀ => h (iffTop.1 h₀).symm
  have h₂:ptCovec s (ptVec t) ≠ 0 := fun h₀ => h (iffTop.1 h₀)
  obtain ⟨g, hg₀, hg₁, -⟩ := algEqDep (u := ptVec s) (v := ptVec t)
    ((linZeroApply t).smul (inv_ne_zero h₁)) ((linZeroApply s).smul (inv_ne_zero h₂))
    (by simp [h₁]) (by simp [iffTop]) (by simp [iffTop]) (by simp [h₂])
  exact ⟨g, hg₀, hg₁⟩
/-- 点与超平面中zMod14 ι v非零 -/
theorem PerfectInf.zNeZero5 (ι:ℕ ↪ ℕ) {v:FpSpace p} (hvAux:v ≠ 0):zMod14 ι v ≠ 0 :=
  fun h => hvAux (inj8 ι (h.trans (map_zero _).symm))
/-- 改写证v非零 -/
theorem PerfectInf.vNeZero2 {v:FpSpace p} {ψ:FpDual p} (h:ψ v ≠ 0):v ≠ 0 := fun h₀ => h (by rw [h₀, map_zero])
/-- 推出0∉Set.range succInj -/
theorem PerfectInf.zeroNotRange:0 ∉ Set.range succInj := by
  rintro ⟨n, hn⟩
  exact Nat.succ_ne_zero n hn
/-- 核对sgZMod5与e相等 -/
@[simp] theorem PerfectInf.equiv5 (i j n:ℕ):(sgZMod5 p i j).1 (e p n) = e p (Equiv.swap i j n) := sgZMod9 _ _ n
/-- 把toLinOnePt化为coordFn -/
@[simp] theorem PerfectInf.equiv15 (i j n:ℕ):toLinOnePt (sgZMod5 p i j) (coordFn p n) = coordFn p (Equiv.swap i j n) :=
  sgZMod10 _ _ n
variable {a:Action (evGL p) M} (G:PHM a)
/-- 把数乘化为G.F -/
theorem PerfectInf.zMod171 (g:evGL p) {v} (hvAux:v ≠ 0):a.smul (valEqOne7 p succInj g) (G.F (zMod14 succInj v)) = G.F (zMod14 succInj (g.1 v)) := by
  rw [G.smul_F _ _ (zNeZero5 succInj hvAux), zMod22]
/-- 把数乘化为G.H -/
theorem PerfectInf.zModEq5 (g:evGL p) {ψ} (hψ:NZFS p ψ) :
    a.smul (valEqOne7 p succInj g) (G.H (finsuppDom succInj ψ)) = G.H (finsuppDom succInj (toLinOnePt g ψ)) := by
  rw [G.smul_H _ _ (hψ.finsuppDom succInj), ← rangeEquivEq]
/-- 把数乘化为G.F -/
theorem PerfectInf.addEqMod2 (g:evGL p) (i:ℕ):a.smul (valEqOne7 p succInj g) (G.f (i+1)) = G.F (zMod14 succInj (g.1 (e p i))) := by
  rw [← zMod171 G g (valNeZero3 i), zMod10, add72]
/-- 把数乘化为G.H -/
theorem PerfectInf.addEqLapply (g:evGL p) (i:ℕ):a.smul (valEqOne7 p succInj g) (G.h (i+1)) = G.H (finsuppDom succInj (toLinOnePt g (coordFn p i))) := by
  rw [← zModEq5 G g (evMono i), finsuppLapply, add72]
/-- 将smul值化为G.f 0 -/
theorem PerfectInf.sgZModEq (g:evGL p):a.smul (valEqOne7 p succInj g) (G.f 0) = G.f 0 := by
  rw [G.smul_F _ _ (valNeZero3 0), sgRangeEq succInj g zeroNotRange]
/-- 将smul值化为G.h 0 -/
theorem PerfectInf.zModEq2 (g:evGL p):a.smul (valEqOne7 p succInj g) (G.h 0) = G.h 0 :=
  (G.smul_H _ _ (evMono 0)).trans (congrArg G.H (finsuppLapply5 succInj g zeroNotRange))
/-- 化简得L2F.IsOpp (G.f i) (G.h i) -/
theorem PerfectInf.eqNeElim (i:ℕ):L2F.IsOpp (G.f i) (G.h i) := G.valEqZero32 (evMono i) (by simp)
/-- 改写验证L2F.IsOpp -/
theorem PerfectInf.zMod_83 {v:FpSpace p} {ψ:FpDual p} (hψ:NZFS p ψ) (h:ψ v ≠ 0) :
    L2F.IsOpp (G.F (zMod14 succInj v)) (G.H (finsuppDom succInj ψ)) := G.valEqZero32 (hψ.finsuppDom succInj) (by rwa [zMod18])
/-- 改写证核对zMod14对F的影响 -/
theorem PerfectInf.zMod72 {v:FpSpace p} {ψ:FpDual p} (h:ψ v ≠ 0):G.F (zMod14 succInj ((ψ v)⁻¹ • v)) = G.F (zMod14 succInj v) := by
  rw [map_smul, G.F_smul _ _ (inv_ne_zero h)]
/-- 化简得G.IsBalancedAt i (G.f j) -/
theorem PerfectInf.inlRoot {i j:ℕ} (h:i ≠ j):G.IsBalancedAt i (G.f j) :=
  G.topSmul.impTopSmulEq (evMono i) (by simp) (valNeZero3 j) (.inl (by simp [h]))
/-- 化简得G.IsBalancedAt i (X.h j) -/
theorem PHM.Compatible.inl21 {X:PHM a} (hc:X.Compatible G) {i j:ℕ} (h:j ≠ i) :
    G.IsBalancedAt i (X.h j) := hc.impTopLeftNeZeroSmul (evMono i) (by simp) (evMono j) (.inl (by simp [h]))
/-- 改写证线性组合得t=0 -/
theorem PerfectInf.tEqZero3 (ι:ℕ ↪ ℕ) {ξ:M.F} {t:ℝ} (hk: ∀ i, G.IsBalancedAt (ι i) ξ)
    (ht: ∀ i, cPair ξ (G.h (ι i)) = t):t = 0 := by
  have h₁:t ≤ 0 := tNonpos (ξ := ξ) (fun n => (G.pow44 ι n).2.le) fun i => by
    rw [matE, ht]
  have h₂: -t ≤ 0 := tNonpos (ξ := ξ) (fun n => (G.pow44 ι n).1.le) fun i => by
    rw [matE, ← ht i, (eqNeElim G (ι i)).mat61 (hk i), neg_neg]
  linarith
end
end APF.ResGeo
end
end

/- P.M59130 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Sums
variable {K:Type} [Field K] {M N P:FMS.{0} K} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用上确界定义sub89 -/
abbrev sub89 (t:Matrix κ ι K) (A:ι → M.Sub Unit):M.Sub κ := ⨆ i, SMS.Sub.colImage (fun k => t k i) (A i)
omit [Fintype ι] in
/-- 比较rank第1参数的影响 -/
theorem monotoneSupLeLe (c:FMS.LaxHom M N) (t:Matrix κ ι K) (A:ι → M.Sub Unit) :
    FMS.rank (sub89 t fun i => c.app Unit (A i)) ≤ FMS.rank (sub89 t A) := by
  rw [← c.rank_app κ]
  exact FMS.strictrank.monotone (iSup_le fun i => (c.map_le _ _).trans ((c.app κ).mono (le_iSup_of_le i le_rfl)))
omit [Fintype ι] in
/-- 逐点证核对sub89对秩的影响 -/
theorem submatId27 {ι' κ':Type} [Fintype ι'] [Fintype κ'] (r:κ' ≃ κ) (s:ι' ≃ ι) (t:Matrix κ ι K)
    (A:ι → M.Sub Unit):FMS.rank (sub89 (t.submatrix r s) (A ∘ s)) = FMS.rank (sub89 t A) := by
  classical
  have ker:SMS.Sub.comap (mat76 K r) (⊥ : M.Sub κ') = ⊥ :=
    SMS.Sub.comapSmEqBot (s := mat76 K r.symm) (by ext i j; simp [matEqSubmat, mat76, Matrix.one_apply, eq_comm])
  rw [FMS.rankMapKer (mat76 K r) (sub89 t A), ker, inf_bot_eq, FMS.rank_bot, add_zero]
  congr 1
  rw [sub89, sub89, ← s.iSup_comp, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup,
    Finset.apply_sup_eq_sup_comp (SMS.Sub.map (mat76 K r)) (SMS.Sub.subSubmodules _) (SMS.Sub.subEqBot2 _)]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, SMS.Sub.scalarIm3]
  congr 1
  funext k
  simp [mat76, Matrix.mulVec, dotProduct]
/-- 对hA归纳得φ.app κ A=c.app κ A -/
theorem appSub5 (c:FMS.LaxHom M N) (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ ι [Fintype ι] (A:M.Sub ι), FMS.rank (M := N) (φ.app ι A) = FMS.rank A) {𝒰:Set (M.Sub Unit)}
    (h: ∀ U ∈ 𝒰, φ.app Unit U = c.app Unit U) {A:M.Sub κ} (hA:SMS.GeneratedBy 𝒰 κ A):φ.app κ A = c.app κ A := by
  have of_le: ∀ {ι} [Fintype ι] {A:M.Sub ι}, φ.app ι A ≤ c.app ι A → φ.app ι A = c.app ι A :=
    fun h => RLat.aEqB3 (L := N.Sub _) h ((c.rank_app _ _).trans (hφ _ _).symm).le
  have leTransZeroLeOne: ∀ {ι} [Fintype ι] {A:M.Sub ι}, c.app ι A ≤ φ.app ι A → φ.app ι A = c.app ι A :=
    fun h => (RLat.aEqB3 (L := N.Sub _) h ((hφ _ _).trans (c.rank_app _ _).symm).le).symm
  induction hA with
  | gen hU => exact h _ hU
  | bot => exact of_le (by rw [φ.appEqBot]; exact bot_le)
  | inf _ _ x y => exact leTransZeroLeOne (by rw [φ.appE, x, y]; exact (c.app _).mono.map_inf_le _ _)
  | sup _ _ x y => exact of_le (by rw [φ.appE3, x, y]; exact (c.app _).mono.le_map_sup _ _)
  | map t _ x => exact of_le (by rw [φ.app_map, x]; exact c.map_le t _)
  | comap t _ x => exact leTransZeroLeOne (by rw [φ.app_comap, x]; exact c.le_comap t _)
/-- 选取φ实现φ.app κ A等式 -/
theorem subE55 (c:FMS.LaxHom M N) {𝒰:Set (M.Sub Unit)} (top: ⊤ ∈ 𝒰)
    (hgen: ∀ κ [Fintype κ], M.genCl 𝒰 κ = Set.univ)
    (h: ∀ (m n:ℕ) (t:Matrix (Fin m) (Fin n) K) (A:Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      FMS.rank (sub89 t fun i => c.app Unit (A i)) = FMS.rank (sub89 t A)) :
    ∃ φ:M.toSMS.Hom N.toSMS, ∀ κ [Fintype κ] (A:M.Sub κ), φ.app κ A = c.app κ A := by
  let U:Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU:Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, logAbs⟩ := FMS.toRingEqMap M N U (fun x => c.app Unit (U x)) rfl (c.app_top Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← submatId27 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← submatId27 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => RLat.leLePosLeAddEq (L := M.Sub κ) (L' := N.Sub κ) (s := {A | SMS.GeneratedBy 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (FMS.appSub φ (logAbs κ) A B).le)
    (RLat.subBd4 (c.app κ).mono (c.rank_app κ)) fun A hA => appSub5 c φ logAbs (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)
/-- 通过Σ构造MatSubCarrier -/
abbrev MatSubCarrier (M:FMS.{0} K):Type := Σ m n:ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
/-- 用秩定义supEqSup -/
def supEqSup (d:FMS.LaxHom M N) (q:MatSubCarrier M):ℝ := FMS.rank (sub89 q.2.2.1 fun i => d.app Unit (q.2.2.2 i))
variable {I:Type} {𝒰:Ultrafilter I} {N':I → FMS.{0} K} {Ω:FMS.{0} K} (U:LieRk 𝒰 N' Ω)
/-- 由同余性证cls与sub89换序 -/
theorem LieRk.cls5 (t:Matrix κ ι K) (A:ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => sub89 t fun k => A k i) = sub89 t fun k => U.cls Unit (A k) := by
  have bot:U.cls κ ⊥ = ⊥ := by
    have := U.idealInc4 (0:Matrix κ κ K) ⊥
    simp only [SMS.Sub.matEqBot] at this
    exact this
  have := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun k i => SMS.Sub.colImage (fun l => t l k) (A k i))
    (U.cls κ) (U.idealInc κ) bot
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at this
  refine (congrArg _ (funext fun i => (iSup_apply ..).symm)).trans (this.trans ?_)
  exact iSup_congr fun k => U.idealInc4 _ _
end Sums
variable {K:Type} [Field K] {G:Type} [Group G]
/-- 选取Ω满足L2F.IsOpp -/
theorem tendstoGt37 (O:FamInter K G) {I:Type} (𝒰:Ultrafilter I) (O':I → FamInter K G)
    (d: ∀ i, ZCom O.a (O' i).a): ∃ (Ω:FamInter K G) (D:ZCom O.a Ω.a),
      (∀ x x', (∀ i, L2F.IsOpp ((d i).lmIff x) ((d i).lmIff x')) → L2F.IsOpp (D.lmIff x) (D.lmIff x')) ∧
      ∀ q, Tendsto (fun i => supEqSup (d i).toLaxHom q) 𝒰 (𝓝 (supEqSup D.toLaxHom q)) := by
  have one := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exSubGtCls 𝒰 (fun i => (O' i).M) one
  obtain ⟨a, ha⟩ := U.subEqApp one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O' i).a.comp (Subgroup.subtype ⊤)
  obtain ⟨D, grA, lmIff⟩ := U.cls2 one Set.univ univ_mem fun i _ => (d i).toLaxHom
  have hClsE: ∀ κ [Fintype κ] S, D.app κ S = U.cls κ fun i => (d i).app κ S := fun κ _ S => grA κ S _ fun _ _ => rfl
  refine ⟨⟨Ω, a, U.eNNRealLeMetric one⟩, ⟨D, fun g κ _ S => ?_⟩, fun x x' topA => ?_, fun q => ?_⟩
  · rw [hClsE, hClsE]
    exact ha g κ _ _ (.of_forall fun i => ⟨trivial, (d i).zMod_5 g κ S⟩)
  · obtain ⟨matrixAddBoundGt, ex⟩ := lmIff x (fun i => (d i).lmIff x) fun _ _ => rfl
    obtain ⟨hEx_3, ex'⟩ := lmIff x' (fun i => (d i).lmIff x') fun _ _ => rfl
    have zero := U.limE2 one 0 matrixAddBoundGt
    simp only [RMA.valEqZero3] at zero
    change (APF.RMA.box (D.mapF x) (D.mapF x')) = 0
    rw [ex, ex', ← U.limE one matrixAddBoundGt hEx_3, ← zero]
    exact congrArg _ (funext topA)
  · have e:supEqSup D q = ultralimit 𝒰 fun i => supEqSup (d i).toLaxHom q := by
      simp only [supEqSup, hClsE]
      rw [← U.cls5, U.idealInc3]
    rw [e]
    refine tendstoTendstoGt 𝒰 (C := FMS.rank (sub89 q.2.2.1 q.2.2.2)) (.of_forall fun i => ?_)
    rw [abs_of_nonneg (show 0 ≤ supEqSup (d i).toLaxHom q from ENNReal.toReal_nonneg)]
    exact monotoneSupLeLe _ _ _
/-- 选取Ω控制supEqSup -/
theorem exPreLift (O:FamInter K G) {I:Type} [Nonempty I] (O':I → FamInter K G) (d: ∀ i, ZCom O.a (O' i).a)
    (dir:Directed (· ≥ ·) fun i => supEqSup (d i).toLaxHom): ∃ (Ω:FamInter K G) (D:ZCom O.a Ω.a),
      (∀ x x', (∀ i, L2F.IsOpp ((d i).lmIff x) ((d i).lmIff x')) → L2F.IsOpp (D.lmIff x) (D.lmIff x')) ∧
      ∀ i, supEqSup D.toLaxHom ≤ supEqSup (d i).toLaxHom := by
  let _:Preorder I := .lift fun i => supEqSup (d i).toLaxHom
  have:IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, topA, lim⟩ := tendstoGt37 O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, topA, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q
/-- 选取m使y≤m→m≤y -/
private theorem degEqZeroL {α:Type*} [Preorder α] (s:Set α) (ne:s.Nonempty)
    (h: ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z): ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩
/-- 选取O₁满足L2F.IsOpp -/
theorem exChainIsChain (O:FamInter K G) {J:Type} (x x':J → O.M.F) (h: ∀ j, L2F.IsOpp (x j) (x' j)) :
    ∃ (O₁:FamInter K G) (d:ZCom O.a O₁.a), (∀ j, L2F.IsOpp (d.lmIff (x j)) (d.lmIff (x' j))) ∧
      ∀ (O₂:FamInter K G) (c:ZCom O₁.a O₂.a), (∀ j, L2F.IsOpp (c.lmIff (d.lmIff (x j))) (c.lmIff (d.lmIff (x' j)))) →
        supEqSup (d.trans c).toLaxHom = supEqSup d.toLaxHom := by
  let s:Set (MatSubCarrier O.M → ℝ) := {r | ∃ (O₁:FamInter K G) (d:ZCom O.a O₁.a),
    (∀ j, L2F.IsOpp (d.lmIff (x j)) (d.lmIff (x' j))) ∧ supEqSup d.toLaxHom = r}
  have chain: ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i:c => hs i.2
    have:Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, topA, le⟩ := exPreLift O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => topA _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ := degEqZeroL s ⟨_, O, (ZApp.reflA O.a).valPolyLe, h, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le:supEqSup (d.trans c).toLaxHom ≤ supEqSup d.toLaxHom := fun q => monotoneSupLeLe c.toLaxHom _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)
end APF.ResGeo
end
end

/- P.M58991 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 ZeroNeTopSupMem
namespace CSys
variable (T:CSys) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 由limUnder构造limTop2 -/
def limTop2 (S:T.toSMS.Sub ι) (n:T.toSMS.Sub Unit):ℝ :=
  limUnder atTop fun φ:ℝ => T.comapNe (n.pow ι ⊓ T.scale (-φ) S) S
/-- 要求算术度数中n的上下界 -/
def BddDegA (n:T.toSMS.Sub Unit) (φ:ℝ):Prop := T.scale φ T.o ≤ n ∧ n ≤ T.scale (-φ) T.o
variable {T} {S S':T.toSMS.Sub ι} {n n':T.toSMS.Sub Unit}
/-- 算术度数中函数单调 -/
theorem monotoneGtComapNe (hS:T.IsPure S) (hn:n ∈ T.L Unit) :
    Monotone fun φ:ℝ => T.comapNe (n.pow ι ⊓ T.scale (-φ) S) S := fun _ _ h =>
  comapNeBd2 (inf_le_inf_left _ (subNonnegLe (neg_le_neg h) hS.1)) (relNe9 hS hn _)
    (relNe8 hS inf_le_right)
/-- 按定义核对Tendsto条件 -/
theorem tendstoGtComapNe (hS:T.IsPure S) (hn:n ∈ T.L Unit) :
    Tendsto (fun φ:ℝ => T.comapNe (n.pow ι ⊓ T.scale (-φ) S) S) atTop (𝓝 (T.limTop2 S n)) := by
  refine tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup (monotoneGtComapNe hS hn)
    ⟨(T.rel (n.pow ι) (T.o.pow ι)).toReal, ?_⟩⟩
  rintro _ ⟨φ, rfl⟩
  exact (monotoneGtComapNe hS hn (le_max_left φ 0)).trans (comapNeLeRel hS hn (le_max_right φ 0))
/-- 由同余性证明tendstoGtRel18 -/
private theorem tendstoGtRel18 (hS:T.IsPure S) (hn:n ∈ T.L Unit) :
    Tendsto (fun φ:ℝ => φ*T.locRank S-(T.rel (T.scale (-φ) S) (n.pow ι)).toReal) atTop (𝓝 (T.limTop2 S n)) :=
  (tendstoGtComapNe hS hn).congr (comapNeEqRel3 hS hn)
/-- 环化简合并并与和的条件 -/
theorem comapNeEqInt2 (hS:T.IsPure S) (hn:n ∈ T.L Unit) (φ:ℝ) :
    n.pow ι ⊔ T.scale (-φ) S ∈ T.L ι ∧ T.comapNe (n.pow ι ⊓ T.scale (-φ) S) S =
      T.toLatSys.logIdx (n.pow ι)-T.toLatSys.logIdx (n.pow ι ⊔ T.scale (-φ) S)+φ*T.locRank S := by
  have hL:n.pow ι ⊔ T.scale (-φ) S ∈ T.L ι :=
    (relIff ((T.C ι).sup_mem (comapLinMap (T.L_le_C _ hn)) (T.scaleC _ _ hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ (subUnivMem hn)).2 (T.relBd _ le_sup_left))
  refine ⟨hL, ?_⟩
  rw [← comapNeEqInt (subUnivMem hn) hL, comapNeEqRel2 le_sup_left, T.rel7, comapNeEqRel3 hS hn]
  ring
/-- 把T.limTop2化为T.comapNe -/
theorem comapNeE (hS:T.IsPure S) (hn:n ∈ T.L Unit) {φ:ℝ} (h:n ≤ T.scale (-φ) T.o) :
    T.limTop2 S n = T.comapNe (n.pow ι ⊓ T.scale (-φ) S) S :=
  tendsto_nhds_unique (tendstoGtComapNe hS hn) <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop φ).mono fun _ hψ => by simp only [iocE hS h hψ]
/-- 推出T.comapNe X S≤T.limTop2 S n -/
theorem comapNeBd (hS:T.IsPure S) (hn:n ∈ T.L Unit) {φ:ℝ} {X:T.toSMS.Sub ι} (h₁:X ≤ n.pow ι)
    (h₂:X ≤ T.scale (-φ) S) (hX:T.rel S X ≠ ∞):T.comapNe X S ≤ T.limTop2 S n :=
  (comapNeBd2 (le_inf h₁ h₂) hX (relNe8 hS inf_le_right)).trans
    ((monotoneGtComapNe hS hn).ge_of_tendsto (tendstoGtComapNe hS hn) φ)
/-- 改写得T.limTop2 S T.o=0 -/
theorem valEqZero163 (hS:T.IsPure S):T.limTop2 S T.o = 0 := by
  rw [comapNeE hS smsSubMem2 (φ := 0) (by rw [neg_zero, sId (T.L_le_C _ smsSubMem2)]), neg_zero, sId hS.1,
    inf_eq_right.2 hS.2.1, comapNeEqZero]
/-- 化简证T.limTop2为零 -/
theorem subEqZero2 (hn:n ∈ T.L Unit):T.limTop2 (⊥ : T.toSMS.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendstoGtComapNe subEqZero3.1 hn) <| by
    simpa only [subEqBot4, inf_bot_eq, comapNeEqZero] using tendsto_const_nhds
/-- 环化简，将T.limTop2化为积 -/
theorem card6 (hn:n ∈ T.L Unit):T.limTop2 (T.o.pow ι) n = Fintype.card ι*T.toLatSys.logIdx n := by
  have hN:n.pow ι ∈ T.L ι := subUnivMem hn
  have hvol:T.toLatSys.logIdx (n.pow ι) = Fintype.card ι*T.toLatSys.logIdx n := by
    simp only [LatSys.logIdx, T.relEqCard, ENNReal.toReal_mul, ENNReal.toReal_natCast, SMS.Sub.nId]
    ring
  have htail:Tendsto (fun φ:ℝ => T.rel (n.pow ι) (T.scale (-φ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN) (fun _ => zero_le)
      fun _ => le_self_add
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail).const_sub (T.toLatSys.logIdx (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero] at hlim
  refine tendsto_nhds_unique (tendstoGtComapNe card5.1 hn) (hvol ▸ hlim.congr fun φ => ?_)
  have hCutEqMin:n.pow ι ⊓ T.scale (-φ) (T.o.pow ι) ∈ T.L ι := (T.L ι).inf_mem hN (hSTendstoMem _ (T.pow_mem ι))
  rw [comapNeEqInt hCutEqMin (T.pow_mem ι), LatSys.intEqZero, Function.comp, ← T.rel_inf, ← comapNeEqRel inf_le_left,
    comapNeEqInt hN hCutEqMin]
  ring
/-- 环化简，将T.limTop2化为和 -/
theorem add30 (hS:T.IsPure S) (hn:n ∈ T.L Unit) (ϑ:ℝ) :
    T.limTop2 S (T.scale (-ϑ) n) = T.limTop2 S n+ϑ*T.locRank S := by
  have h := ((tendstoGtRel18 hS hn).comp (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ*T.locRank S)
  refine tendsto_nhds_unique (tendstoGtRel18 hS (hSTendstoMem _ hn)) (h.congr fun φ => ?_)
  rw [← univSupEq _ (T.L_le_C _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring, CSys.singleEqMul _ _ hS.1,
    relEqReal _ (T.scaleC _ _ hS.1) (comapLinMap (T.L_le_C _ hn))]
  simp only [Function.comp, id]
  ring
/-- 环化简，将T.limTop2化为和 -/
theorem dirEqAdd3 {S':T.toSMS.Sub κ} (hS:T.IsPure S) (hS':T.IsPure S') (hn:n ∈ T.L Unit) :
    T.limTop2 (S.directSum S') n = T.limTop2 S n+T.limTop2 S' n := by
  refine tendsto_nhds_unique (tendstoGtRel18 (hS.dirSubmodules hS').1 hn)
    (((tendstoGtRel18 hS hn).add (tendstoGtRel18 hS' hn)).congr fun φ => ?_)
  rw [(hS.dirSubmodules hS').2, dirSubmodules7 _ hS.1 hS'.1, SMS.Sub.dirSubmodules2, T.rel13,
    ENNReal.toReal_add (relNe14 hS hn _) (relNe14 hS' hn _)]
  ring
/-- 反证时用基数控制差 -/
theorem subLeCard3 (hS:T.IsPure S) (hn:n ∈ T.L Unit) (hn':n' ∈ T.L Unit) :
    T.limTop2 S n-T.limTop2 S n' ≤ Fintype.card ι*(T.rel n n').toReal := by
  refine le_of_tendsto' ((tendstoGtRel18 hS hn).sub (tendstoGtRel18 hS hn')) fun φ => ?_
  have h := ENNReal.toReal_le_add_of_top_imp_top (T.relBd2 (T.scale (-φ) S) (n.pow ι) (n'.pow ι))
    (fun e => absurd e (relNe14 hS hn _))
    (fun e => absurd e (relNe (comapLinMap (T.L_le_C _ hn)) (subUnivMem hn')))
  rw [T.relEqCard, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith
/-- 由单调性估计和的上界 -/
theorem relLeS {S'':T.toSMS.Sub ι} (hS:T.IsPure S) (hS':T.IsPure S') (hS'':T.IsPure S'') (h:S ⊔ S' ≤ S'')
    (hfin:T.rel S'' (S ⊔ S') ≠ ∞) (hn:n ∈ T.L Unit) :
    T.limTop2 S n+T.limTop2 S' n-(T.rel S'' (S ⊔ S')).toReal ≤ T.limTop2 S'' n+T.limTop2 (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendstoGtRel18 hS hn).add (tendstoGtRel18 hS' hn)).sub_const _)
    ((tendstoGtRel18 hS'' hn).add (tendstoGtRel18 (hS.degLeN hS') hn)) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hsup:S ⊔ S' ∈ T.C ι := (T.C ι).sup_mem hS.1 hS'.1
  have hfin' := relNe (T.scaleC (-φ) _ hsup) (subUnivMem (ι := ι) hn)
  have h₁ := T.relBd2 (T.scale (-φ) S'') (T.scale (-φ) (S ⊔ S')) (n.pow ι)
  rw [relEqReal _ hS''.1 hsup] at h₁
  have h₂ := T.relBd19 (T.scale (-φ) S) (T.scale (-φ) S') (n.pow ι)
  rw [← supMemHSEq _ hS.1 hS'.1, ← infMemHSEq _ hS.1 hS'.1] at h₂
  have h₃ := ENNReal.toReal_le_add h₂ (relNe14 hS hn _) (relNe14 hS' hn _)
  rw [ENNReal.toReal_add hfin' (relNe14 (hS.degLeN hS') hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (addLeS hS hS' hS'' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin hfin'
  simp only
  linarith
/-- 用和控制T.limTop2 -/
theorem smsBd2 (t:Matrix κ ι ℤ) {S':T.toSMS.Sub κ} (hS:T.IsPure S) (hK:T.IsPure (S ⊓ SMS.Sub.comap t ⊥))
    (hS':T.IsPure S') (h:S.map t ≤ S') (hfin:T.rel S' (S.map t) ≠ ∞) (hn:n ∈ T.L Unit) :
    T.limTop2 S n ≤ T.limTop2 (S ⊓ SMS.Sub.comap t ⊥) n+T.limTop2 S' n+(T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendstoGtRel18 hS hn)
    (((tendstoGtRel18 hK hn).add (tendstoGtRel18 hS' hn)).add_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hmapAux:S.map t ∈ T.C κ := T.map_mem_C t S hS.1
  have hfin' := relNe (T.scaleC (-φ) _ hmapAux) (subUnivMem (ι := κ) hn)
  have h₁ := T.relBd2 (T.scale (-φ) S') (T.scale (-φ) (S.map t)) (n.pow κ)
  rw [relEqReal _ hS'.1 hmapAux] at h₁
  have h₂ := T.relBd37 t (T.scale (-φ) S) (SMS.Sub.arMemLe t n)
  rw [← mapEqUnits _ _ hS.1, ← subEqBot4 (-φ), ← comapSm8 _ _ hS.1 (T.bot_mem' κ)] at h₂
  have h₃ := ENNReal.toReal_mono (relNe14 hS hn _) h₂
  rw [ENNReal.toReal_add hfin' (relNe14 hK hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (comapSmBd3 t hS hK hS' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin hfin'
  simp only
  linarith
/-- S.map t换成S不改变limTop2 -/
theorem limEqInfCommEq [DecidableEq ι] {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ} (h:s*t = 1) (hS:T.IsPure S)
    (hn:n ∈ T.L Unit):T.limTop2 (S.map t) n = T.limTop2 S n := by
  refine ((tendstoGtComapNe hS hn).congr fun φ => ?_).limUnder_eq
  rw [mapEqUnits _ _ hS.1, inf_comm (n.pow κ), ← SMS.Sub.comapSm2, SMS.Sub.comapSm16 h, comapNe, comapNe,
    T.rel10 h, T.rel10 h, inf_comm]
/-- 选取函数tr满足Tendsto -/
theorem tendsto3 (x:T.toLatSys.X): ∃ tr:ℕ → T.toLatSys.X,
    (∀ φ:ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.scale (-(φ:ℝ)) T.o ⊔ T.scale φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1+T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨trunc x, trunc8 x, tendstoTrunc x, tendstoGtRel6 x⟩
/-- 选取x使x.pt.1=n -/
theorem mvPId10 (hn:n ∈ T.L Unit) {φ:ℝ} (hb:T.BddDegA n φ): ∃ x:T.toLatSys.X, x.pt.1 = n :=
  ⟨val4 hn hb.1 hb.2, rfl⟩
/-- 用dist x x'控制实数值 -/
theorem relLeDist2 (x x':T.toLatSys.X):(T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := ZeroNeTopSupMem.relLeDist2 x x'
end CSys
end APF
end
end

/- P.M24274 -/
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace APF
open RMA CAT0 L2F
namespace CSys
/-- ClCmp含matE7及grpOver -/
structure ClCmp (T:CSys) (𝔏:Type) [CRL 𝔏] where
  matE7:totalRank 𝔏 = 1
  grpOver:𝔏 →o T.toSMS.Sub Unit
  pure: ∀ S, T.IsPure (grpOver S)
  hGrpOver4: ∀ S, T.locRank (grpOver S) = val S
namespace ClCmp
variable {T:CSys}
/-- 算术度数中有T.o∈T.L Unit -/
theorem nMem:T.o ∈ T.L Unit := nId T.o ▸ T.pow_mem Unit
/-- 算术度数中有T.o∈T.C Unit -/
theorem lubMem:T.o ∈ T.C Unit := T.L_le_C Unit nMem
/-- 把pt化为T.o -/
theorem shiftNegNegEq:(L2Pt.o:T.toLatSys.X).pt.1 = T.o := nId T.o
/-- 按定义证明shift7 -/
theorem shift7 (r:ℝ) (A:T.L Unit):(ShiftLat.shift r A).1 = T.scale (-r) A.1 := by
  rw [T.scale_eq_shift_neg, neg_neg]; rfl
/-- 化简得ShiftLat.rank (T.L Unit)=1 -/
theorem rankEqOne2:ShiftLat.rank (T.L Unit) = 1 := by
  change ((Fintype.card Unit:ℕ):ℝ) = 1
  simp
/-- 用外延性得F=G -/
theorem fEqG11 {F G:T.toLatSys.X} (h:F.pt.1 = G.pt.1):F = G := L2Pt.ext (Subtype.ext h)
/-- 比较logIdx在A和B处 -/
theorem intBd3 {ι:Type} [Fintype ι] {A B:T.Sub ι} (hA:A ∈ T.L ι) (hB:B ∈ T.L ι) (h:A ≤ B) :
    T.toLatSys.logIdx A ≤ T.toLatSys.logIdx B :=
  (T.toLatSys.strictGtInt ι).monotone (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) h
/-- 改写得T.scale (-c) (T.scale c A)=A -/
theorem aE33 {ι:Type} [Fintype ι] {A:T.Sub ι} (hA:A ∈ T.C ι) (c:ℝ):T.scale (-c) (T.scale c A) = A := by
  rw [← CSys.singleEqMul _ _ hA, neg_add_cancel, sId hA]
/-- 将L2Pt.shiftedRank化为差 -/
theorem int32 (F G:T.toLatSys.X) (r:ℝ) :
    L2Pt.shiftedRank F G r = T.toLatSys.logIdx F.pt.1-T.toLatSys.logIdx (F.pt.1 ⊓ T.scale (-r) G.pt.1) := by
  rw [← shift7]; rfl
/-- 将L2Pt.shiftedRank化为差 -/
theorem int38 (F G:T.toLatSys.X) (r:ℝ) :
    L2Pt.shiftedRank F G r = T.toLatSys.logIdx (F.pt.1 ⊔ T.scale (-r) G.pt.1)-T.toLatSys.logIdx (T.scale (-r) G.pt.1) := by
  rw [← shift7, L2Pt.shiftedRank, RLat.relEqSub2]; rfl
variable {𝔏:Type} [CRL 𝔏] (P:T.ClCmp 𝔏) {s s':ℝ → 𝔏} {n n':T.Sub Unit}
/-- 推出P.grpOver S∈T.C Unit -/
theorem mvPNeIsHom (S:𝔏):P.grpOver S ∈ T.C Unit := (P.pure S).1
/-- 推出P.grpOver S≤T.o -/
theorem subMonoLe (S:𝔏):P.grpOver S ≤ T.o := nId T.o ▸ (P.pure S).2.1
/-- 化简得P.grpOver⊤=T.o -/
theorem subE2:P.grpOver ⊤ = T.o := by
  rw [← nId T.o]
  refine (P.pure ⊤).sId3 card5.1 (P.pure ⊤).2.1 ?_
  rw [card5.2, P.hGrpOver4, ← totalRank, P.matE7]
  simp
/-- 改写得P.grpOver⊥=⊥ -/
theorem subEqBot:P.grpOver ⊥ = ⊥ :=
  (subEqZero3.1.sId3 (P.pure ⊥) bot_le (by rw [subEqZero3.2, P.hGrpOver4, CRL.val_bot])).symm
/-- 算术度数中range为上确界 -/
def RangeStep3 (s:ℝ → 𝔏) (n:T.Sub Unit):Prop := IsLUB (range fun β:ℝ => T.scale (-β) (P.grpOver (s β))) n
/-- 选取n满足P.RangeStep3 -/
theorem grpEqReal (hs:AntiAnti s): ∃ n ∈ T.L Unit, P.RangeStep3 s n ∧ T.toLatSys.logIdx n = ∫ β, subMemL s β := by
  have e:(fun β => T.locRank (P.grpOver (s β))-if β < 0 then (Fintype.card Unit:ℝ) else 0) = subMemL s := by
    funext β
    simp [subMemL, P.hGrpOver4, P.matE7]
  have anti:Antitone fun β => P.grpOver (s β) := P.grpOver.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, sup, intE⟩ := rangeEqCard (fun β => P.pure (s β)) anti (e ▸ hs.intgSubMem)
  obtain ⟨a, ha⟩ := hs.low
  exact ⟨n, hn, isLUBGt_2 (fun β => P.pure (s β)) anti ⟨a, by rw [ha, P.subE2, nId]⟩ sup hn, e ▸ intE⟩
variable {P}
/-- 用n控制缩放 -/
theorem RangeStep3.le (h:P.RangeStep3 s n) (β:ℝ):T.scale (-β) (P.grpOver (s β)) ≤ n := h.1 (mem_range_self β)
/-- 算术度数中有n≤U -/
theorem RangeStep3.xLeY (h:P.RangeStep3 s n) {U:T.Sub Unit} (hU: ∀ β, T.scale (-β) (P.grpOver (s β)) ≤ U):n ≤ U :=
  h.2 (forall_mem_range.2 hU)
/-- 算术度数中有n∈T.L Unit -/
theorem RangeStep3.appMemL (h:P.RangeStep3 s n) (hs:AntiAnti s):n ∈ T.L Unit :=
  let ⟨_, hm, h', _⟩ := P.grpEqReal hs
  h'.unique h ▸ hm
/-- 算术度数中有n∈T.C Unit -/
theorem RangeStep3.nMem12 (h:P.RangeStep3 s n) (hs:AntiAnti s):n ∈ T.C Unit := T.L_le_C Unit (h.appMemL hs)
/-- 将logIdx展开为积分 -/
theorem RangeStep3.intE (h:P.RangeStep3 s n) (hs:AntiAnti s):T.toLatSys.logIdx n = ∫ β, subMemL s β :=
  let ⟨_, _, h', hvAux⟩ := P.grpEqReal hs
  h'.unique h ▸ hvAux
/-- 算术度数中有n≤n' -/
theorem RangeStep3.mono (h:P.RangeStep3 s n) (h':P.RangeStep3 s' n') (le: ∀ β, s β ≤ s' β):n ≤ n' :=
  h.xLeY fun β => ((monotoneA _ (P.mvPNeIsHom _) (P.mvPNeIsHom _)).2 (P.grpOver.monotone (le β))).trans (h'.le β)
/-- 环化简得n'≤T.scale (-c) n -/
private theorem RangeStep3.bLePow2 {c:ℝ} (h:P.RangeStep3 (fun β => s (β-c)) n') (h':P.RangeStep3 s n)
    (hn:n ∈ T.C Unit):n' ≤ T.scale (-c) n :=
  h.xLeY fun β => by
    rw [show -β = -c + -(β-c) by ring, CSys.singleEqMul _ _ (P.mvPNeIsHom _)]
    exact (monotoneA _ (T.scaleC _ _ (P.mvPNeIsHom _)) hn).2 (h'.le _)
/-- 双向比较传递P.RangeStep3条件 -/
theorem RangeStep3.rkEqSm (h:P.RangeStep3 s n) (hs:AntiAnti s) (c:ℝ):P.RangeStep3 (fun β => s (β-c)) (T.scale (-c) n) := by
  obtain ⟨m, hm, h', -⟩ := P.grpEqReal (hs.midFldGt c)
  have hmC := T.L_le_C Unit hm
  have back:n ≤ T.scale (- -c) m := RangeStep3.bLePow2 (s := fun β => s (β-c)) (by simpa using h) h' hmC
  have := (monotoneA (-c) (h.nMem12 hs) (T.scaleC _ _ hmC)).2 back
  rw [neg_neg, aE33 hmC] at this
  rwa [le_antisymm this (h'.bLePow2 h (h.nMem12 hs))]
/-- 用sup_le推出P.RangeStep3 -/
theorem RangeStep3.smEqTop (h:P.RangeStep3 s n) (h':P.RangeStep3 s' n') (cmp: ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.RangeStep3 (fun β => s β ⊔ s' β) (n ⊔ n') := by
  have e: ∀ β, T.scale (-β) (P.grpOver (s β ⊔ s' β)) = T.scale (-β) (P.grpOver (s β)) ⊔ T.scale (-β) (P.grpOver (s' β)) := fun β => by
    rw [← supMemHSEq _ (P.mvPNeIsHom _) (P.mvPNeIsHom _)]
    rcases cmp β with le | le
    · rw [sup_eq_right.2 le, sup_eq_right.2 (P.grpOver.monotone le)]
    · rw [sup_eq_left.2 le, sup_eq_left.2 (P.grpOver.monotone le)]
  refine ⟨forall_mem_range.2 fun β => (e β).trans_le (sup_le_sup (h.le β) (h'.le β)), fun U hU => ?_⟩
  have hU' := fun β => (e β).ge.trans (hU (mem_range_self β))
  exact sup_le (h.xLeY fun β => le_sup_left.trans (hU' β)) (h'.xLeY fun β => le_sup_right.trans (hU' β))
/-- 选取F使F.pt.1=n -/
theorem RangeStep3.mvPId10 (h:P.RangeStep3 s n) (hs:AntiAnti s): ∃ F:T.toLatSys.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.filterLePow
  refine CSys.mvPId10 (h.appMemL hs) (φ := R) ⟨?_, h.xLeY fun β => ?_⟩
  · simpa only [low _ le_rfl, P.subE2, neg_neg] using h.le (-R)
  · rcases le_total β R with hβ | hβ
    · exact ((monotoneA _ (P.mvPNeIsHom _) lubMem).2 (P.subMonoLe _)).trans (subNonnegLe (neg_le_neg hβ) lubMem)
    · rw [high β hβ, P.subEqBot, subEqBot4]
      exact bot_le
/-- 验证阶梯值满足P.RangeStep3 -/
theorem stepA7:P.RangeStep3 (0:L2F 𝔏).step T.o := by
  refine ⟨forall_mem_range.2 fun β => ?_, fun U hU => ?_⟩
  · rw [stepEqBot]
    split_ifs with h
    · rw [P.subE2]
      exact T.scale_le _ (neg_nonneg.2 h) _ lubMem
    · rw [P.subEqBot, subEqBot4]
      exact bot_le
  · simpa only [stepEqBot, le_refl, ite_true, P.subE2, neg_zero, sId lubMem] using hU (mem_range_self 0)
variable {y y':L2F 𝔏} {F G:T.toLatSys.X}
/-- 用integratedRank控制shiftedRank -/
theorem RangeStep3.iocBd5 (h:P.RangeStep3 y.step F.pt.1) (h':P.RangeStep3 y'.step G.pt.1) (hy:AntiAnti y.step)
    (hy':AntiAnti y'.step) (r:ℝ):L2Pt.shiftedRank F G r ≤ L2F.integratedRank y y' r := by
  obtain ⟨m, hm, hj, intE⟩ := P.grpEqReal (hy.degLeN (hy'.midFldGt r))
  have le:m ≤ F.pt.1 ⊓ T.scale (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.rkEqSm hy' r) fun _ => inf_le_right)
  rw [int32, L2F.integratedRank, hy.relEqSubMem (hy'.midFldGt r), ← intE, h.intE hy]
  exact sub_le_sub_left (intBd3 hm ((T.L Unit).inf_mem F.pt.2 (hSTendstoMem _ G.pt.2)) le) _
/-- 改写求L2Pt.shiftedRank的值 -/
theorem RangeStep3.max2 (h:P.RangeStep3 y.step F.pt.1) (h':P.RangeStep3 y'.step G.pt.1) (hy:AntiAnti y.step)
    (hy':AntiAnti y'.step) (cmp: ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r:ℝ) :
    L2Pt.shiftedRank F G r = L2F.integratedRank y y' r := by
  rw [int38, L2F.integratedRank, hy.relEqSubMem2 (hy'.midFldGt r), (h'.rkEqSm hy' r).intE (hy'.midFldGt r),
    (h.smEqTop (h'.rkEqSm hy' r) fun _ => cmp _ _).intE (hy.smEqTop (hy'.midFldGt r))]
/-- 改写得dist F G≤dist y y' -/
theorem RangeStep3.filterLeDist (h:P.RangeStep3 y.step F.pt.1) (h':P.RangeStep3 y'.step G.pt.1) (hy:AntiAnti y.step)
    (hy':AntiAnti y'.step):dist F G ≤ dist y y' := by
  rw [L2Pt.distEqIoi, L2F.distEqIoi]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
    ((L2Pt.intOnIoi F G).add (L2Pt.intOnIoi G F))
    ((hy.intOnIoi hy').add (hy'.intOnIoi hy)) fun r => ?_) zero_le_two)
  exact add_le_add (h.iocBd5 h' hy hy' r) (h'.iocBd5 h hy' hy r)
/-- 化简得dist F G=dist y y' -/
theorem RangeStep3.dist11 (h:P.RangeStep3 y.step F.pt.1) (h':P.RangeStep3 y'.step G.pt.1) (hy:AntiAnti y.step)
    (hy':AntiAnti y'.step) (cmp: ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a):dist F G = dist y y' := by
  simp only [L2Pt.distEqIoi, L2F.distEqIoi, h.max2 h' hy hy' cmp, h'.max2 h hy' hy fun a b => (cmp b a).symm]
/-- 分类得dist F L2Pt.o=radius y -/
theorem RangeStep3.dist84 (h:P.RangeStep3 y.step F.pt.1) (hy:AntiAnti y.step):dist F L2Pt.o = radius y := by
  refine h.dist11 (shiftNegNegEq (T := T) ▸ stepA7) hy antiA.ofapplyA fun a b => ?_
  rw [stepEqBot]
  split_ifs
  exacts [.inl le_top, .inr bot_le]
variable (P) in
/-- 选取函数hMap_5满足Continuous -/
theorem contGtOver: ∃ hMap_5:L2F 𝔏 → T.toLatSys.X, Continuous hMap_5 ∧
    ∀ y:L2F 𝔏, (range y.step).Finite → P.RangeStep3 y.step (hMap_5 y).pt.1 := by
  have ex: ∀ y:{y:L2F 𝔏 | (range y.step).Finite}, ∃ F:T.toLatSys.X, P.RangeStep3 y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.grpEqReal (stepA2 y.2)
    obtain ⟨F, rfl⟩ := hn.mvPId10 (stepA2 y.2)
    exact ⟨F, hn⟩
  choose f hf using ex
  have evalBd:LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).filterLeDist (hf y') (stepA2 y.2) (stepA2 y'.2)
  refine ⟨dnsRange.extend f,
    (dnsRange.uniformContinuous_extend evalBd.uniformContinuous).continuous, fun y hy => ?_⟩
  rw [dnsRange.extend_eq evalBd.continuous ⟨y, hy⟩]
  exact hf ⟨y, hy⟩
end ClCmp
end CSys
end APF
end
end

/- P.M64209 -/
section
open scoped ENNReal
noncomputable section
namespace APF.EvalNeZero
open SMS SMS.Sub
variable (T:CSys) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用缩放定义subA -/
abbrev subA (φ:ℝ) (ι:Type) [Fintype ι]:T.toSMS.Sub ι := T.scale φ (T.o.pow ι)
/-- 改写得T.shift 0 ι A=A -/
theorem shiftEqA (A:T.L ι):T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
/-- 推出T.o.pow ι∈T.C ι -/
theorem hSSIdMem:T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
/-- 核对subA T φ ι与T.shift相等 -/
theorem shift13 (φ:ℝ):subA T φ ι = (T.shift (-φ) ι ⟨_, T.pow_mem ι⟩).1 := T.scale_eq_shift_neg φ ⟨_, T.pow_mem ι⟩
/-- 把缩放化为subA -/
theorem add516 (ϑ φ:ℝ):T.scale ϑ (subA T φ ι) = subA T (ϑ+φ) ι := by
  rw [shift13, shift13, T.scale_eq_shift_neg, ← T.shift_add, neg_add]
/-- 环化简，比较subA在φ'和φ处 -/
theorem shiftMonotoneLe {φ φ':ℝ} (h:φ ≤ φ'):subA T φ' ι ≤ subA T φ ι := by
  have := (T.shift (-φ') ι).monotone (show (⟨_, T.pow_mem ι⟩:T.L ι) ≤ T.shift (φ'-φ) ι ⟨_, T.pow_mem ι⟩ from
    (T.pow_le_shift_and_rel_eq (φ'-φ) ι (sub_nonneg.2 h)).1)
  rw [← T.shift_add, show -φ'+(φ'-φ) = -φ by ring] at this
  rw [shift13, shift13]
  exact this
/-- 把T.rel化为基数 -/
theorem relEqReal22 {φ:ℝ} (h:0 ≤ φ):T.rel (T.o.pow ι) (subA T φ ι) = ENNReal.ofReal (φ*Fintype.card ι) := by
  have := T.rel_shift_shift φ ι ⟨_, T.pow_mem ι⟩ (T.shift (-φ) ι ⟨_, T.pow_mem ι⟩)
  rw [← T.shift_add, add_neg_cancel, shiftEqA, (T.pow_le_shift_and_rel_eq φ ι h).2] at this
  rw [shift13, this]
variable {T}
/-- 把T.rel X Y化为上确界 -/
theorem rel25 {X Y:T.toSMS.Sub ι} (hX:X ∈ T.C ι) (hY:Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ:ℝ, T.rel (X ⊔ subA T φ ι) (Y ⊔ subA T φ ι) := by
  refine le_antisymm ?_ (iSup_le fun φ => T.relLeReal _ _ _)
  rw [T.rel_eq_iSup_rel_sup_scale X hX Y hY]
  refine iSup_le fun n => le_iSup_of_le (n:ℝ) (le_of_eq ?_)
  rw [← T.relE (X ⊔ _), sup_sup_distrib_right X Y]
/-- 改写得X≤Y -/
theorem sBd {X Y:T.toSMS.Sub ι} (hX:X ∈ T.C ι) (hY:Y ∈ T.C ι)
    (h: ∀ φ:ℝ, 0 ≤ φ → X ≤ Y ⊔ subA T φ ι):X ≤ Y := by
  refine T.strict ?_
  rw [T.rel_eq_iSup_rel_sup_scale X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.rel_eq_zero_of_le (sup_le (sup_le (h n n.cast_nonneg) le_sup_left) le_sup_right)).le)
/-- 双向比较得X=Y -/
theorem sE16 {X Y:T.toSMS.Sub ι} (hX:X ∈ T.C ι) (hY:Y ∈ T.C ι)
    (h: ∀ φ:ℝ, X ⊔ subA T φ ι = Y ⊔ subA T φ ι):X = Y :=
  le_antisymm (sBd hX hY fun φ _ => h φ ▸ le_sup_left) (sBd hY hX fun φ _ => h φ ▸ le_sup_left)
/-- 核对并与T.shift相等 -/
theorem shift16 (ϑ φ:ℝ) {X:T.toSMS.Sub ι} (hX:X ∈ T.C ι) :
    T.scale ϑ X ⊔ subA T φ ι = (T.shift (-ϑ) ι ⟨_, T.sup_scale_mem_L (φ-ϑ) X hX⟩).1 :=
  (T.scale_sup_scale ϑ φ X hX).trans (T.scale_eq_shift_neg ϑ ⟨_, T.sup_scale_mem_L (φ-ϑ) X hX⟩)
/-- 改写证缩放保持T.rel -/
theorem relEqReal (ϑ:ℝ) {X Y:T.toSMS.Sub ι} (hX:X ∈ T.C ι) (hY:Y ∈ T.C ι) :
    T.rel (T.scale ϑ X) (T.scale ϑ Y) = T.rel X Y := by
  rw [rel25 (T.scaleC ϑ X hX) (T.scaleC ϑ Y hY), rel25 hX hY,
    ← (Equiv.subRight ϑ).iSup_comp (g := fun φ => T.rel (X ⊔ subA T φ ι) (Y ⊔ subA T φ ι))]
  refine iSup_congr fun φ => ?_
  rw [shift16 ϑ φ hX, shift16 ϑ φ hY, T.rel_shift_shift]
  rfl
/-- 改写证T.scale的等价判据 -/
theorem iffStrictSub (ϑ:ℝ) {X Y:T.toSMS.Sub ι} (hX:X ∈ T.C ι) (hY:Y ∈ T.C ι) :
    T.scale ϑ X ≤ T.scale ϑ Y ↔ X ≤ Y :=
  ⟨fun h => T.strict (by rw [← relEqReal ϑ hX hY, T.rel_eq_zero_of_le h]),
    fun h => T.strict (by rw [relEqReal ϑ hX hY, T.rel_eq_zero_of_le h])⟩
/-- 改写证缩放为底元 -/
theorem subEqBot4 (ϑ:ℝ):T.scale ϑ (⊥ : T.toSMS.Sub ι) = ⊥ :=
  sE16 (T.scaleC ϑ _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [T.scale_sup_scale ϑ φ _ (T.bot_mem' ι), bot_sup_eq, bot_sup_eq, add516, add_sub_cancel]
/-- 将T.scale化为缩放 -/
theorem equiv7 (ϑ sumSubtypeAddSumSubtype:ℝ) {X:T.toSMS.Sub ι} (hX:X ∈ T.C ι):T.scale ϑ (T.scale sumSubtypeAddSumSubtype X) = T.scale (ϑ+sumSubtypeAddSumSubtype) X :=
  sE16 (T.scaleC _ _ (T.scaleC _ _ hX)) (T.scaleC _ _ hX) fun φ => by
    rw [T.scale_sup_scale ϑ φ _ (T.scaleC _ _ hX), shift16 sumSubtypeAddSumSubtype _ hX, T.scale_eq_shift_neg, ← T.shift_add, shift16 _ _ hX]
    simp only [neg_add, sub_sub]
/-- 用subA T φ κ控制映射 -/
theorem shiftSupEqRightLe2 (t:Matrix κ ι ℤ) (φ:ℝ):(subA T φ ι).map t ≤ subA T φ κ := by
  have := T.shift_map_sup (-φ) t ⟨_, T.pow_mem ι⟩ ⟨_, T.pow_mem κ⟩
  simp only [sup_eq_right.2 (arMemLe t T.o)] at this
  rw [shift13, shift13]
  exact le_sup_left.trans this.ge
/-- 环化简，把缩放化为映射 -/
theorem mapEqUnits (ϑ:ℝ) (t:Matrix κ ι ℤ) {X:T.toSMS.Sub ι} (hX:X ∈ T.C ι) :
    T.scale ϑ (X.map t) = (T.scale ϑ X).map t :=
  sE16 (T.scaleC _ _ (T.map_mem_C t X hX)) (T.map_mem_C t _ (T.scaleC _ _ hX)) fun φ => by
    have e: ∀ (ψ:ℝ) (Z:T.toSMS.Sub ι), (Z ⊔ subA T ψ ι).map t ⊔ subA T ψ κ = Z.map t ⊔ subA T ψ κ := fun ψ Z => by
      rw [Sub.subSubmodules, sup_assoc, sup_eq_right.2 (shiftSupEqRightLe2 t ψ)]
    have := T.shift_map_sup (-ϑ) t ⟨_, T.sup_scale_mem_L (φ-ϑ) X hX⟩ (T.shift (-(φ-ϑ)) κ ⟨_, T.pow_mem κ⟩)
    rw [← shift16 ϑ φ hX, ← T.shift_add, show -ϑ + -(φ-ϑ) = -φ by ring, ← shift13 T φ, e] at this
    rw [shift16 ϑ φ (T.map_mem_C t X hX), ← this]
    simp only [← shift13, e]
/-- 推出T.rel X (subA T φ ι)≠∞ -/
theorem relNe4 {X:T.toSMS.Sub ι} (hX:T.IsPure X) {φ:ℝ} (h:0 ≤ φ):T.rel X (subA T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.relBd3 hX.2.1 _).trans (relEqReal22 T h).le)
/-- 改写证核对scale对rel的影响 -/
theorem rel77 {X:T.toSMS.Sub ι} (hX:T.IsPure X) {φ:ℝ} (h:0 ≤ φ) :
    T.rel X (T.scale φ X) = T.rel X (subA T φ ι) := by rw [← hX.2.2 φ h, T.rel_inf]
/-- 推出T.scale φ X≤X -/
theorem xBd10 {X:T.toSMS.Sub ι} (hX:T.IsPure X) {φ:ℝ} (h:0 ≤ φ):T.scale φ X ≤ X :=
  hX.2.2 φ h ▸ inf_le_left
/-- 对n归纳得l a=a*l 1 -/
theorem mul637 {l:ℝ → ℝ} (haddAux: ∀ a b, 0 ≤ a → 0 ≤ b → l (a+b) = l a+l b)
    (hpos: ∀ a, 0 ≤ a → 0 ≤ l a) {a:ℝ} (ha:0 ≤ a):l a = a*l 1 := by
  have h0:l 0 = 0 := by simpa using haddAux 0 0 le_rfl le_rfl
  have hn: ∀ (n:ℕ) b, 0 ≤ b → l (n*b) = n*l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, haddAux _ _ (by positivity) hb, ih, add_one_mul]
  have mono: ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := haddAux b (c-b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c-b) (sub_nonneg.2 hbc)]
  have key: ∀ n:ℕ, n * |l a-a*l 1| ≤ l 1 := fun n => by
    have hna:0 ≤ n*a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n*a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n*a⌋₊ 1 zero_le_one
    have h₆ := haddAux (⌊n*a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n:(0:ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra hNeA
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a-a*l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 hNeA))).1 hlt)
/-- 把T.rel化为实数嵌入 -/
theorem relEqReal29 {X:T.toSMS.Sub ι} (hX:T.IsPure X) {φ:ℝ} (h:0 ≤ φ) :
    T.rel X (subA T φ ι) = ENNReal.ofReal (φ*T.locRank X) := by
  have := mul637 (l := fun a => (T.rel X (subA T a ι)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) h
  · rw [CSys.locRank, ← this, ENNReal.ofReal_toReal (relNe4 hX h)]
  · have hle:T.scale (a+b) X ≤ T.scale a X := by
      rw [← equiv7 a b hX.1]
      exact (iffStrictSub a (T.scaleC _ _ hX.1) hX.1).2 (xBd10 hX hb)
    rw [← ENNReal.toReal_add (relNe4 hX ha) (relNe4 hX hb), ← rel77 hX ha,
      ← rel77 hX hb, ← rel77 hX (add_nonneg ha hb), T.rel_add hle (xBd10 hX ha),
      ← equiv7 a b hX.1, relEqReal a hX.1 (T.scaleC _ _ hX.1)]
/-- 把T.rel化为实数嵌入 -/
theorem relEqReal6 {X:T.toSMS.Sub ι} (hX:T.IsPure X) {φ:ℝ} (h:0 ≤ φ) :
    T.rel X (T.scale φ X) = ENNReal.ofReal (φ*T.locRank X) := by rw [rel77 hX h, relEqReal29 hX h]
/-- 改写证双向比较得X=Y -/
theorem xEqY6 {X Y:T.toSMS.Sub ι} (hX:T.IsPure X) (hY:T.IsPure Y) (h:X ≤ Y) (hr:T.locRank X = T.locRank Y) :
    X = Y := by
  refine le_antisymm h (sBd hY.1 hX.1 fun φ hφ => T.strict ?_)
  have e := T.rel_add (le_sup_right:subA T φ ι ≤ X ⊔ subA T φ ι) (sup_le_sup_right h (subA T φ ι))
  rw [T.relE, T.relE, relEqReal29 hX hφ, relEqReal29 hY hφ, hr] at e
  have e':T.rel (Y ⊔ subA T φ ι) (X ⊔ subA T φ ι) = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [← e, zero_add])
  exact le_zero_iff.1 ((T.relBd3 le_sup_left _).trans e'.le)
/-- 构造T.IsPure所需见证 -/
theorem subEqZero3:T.IsPure (⊥ : T.toSMS.Sub ι) :=
  ⟨T.bot_mem' ι, bot_le, fun ϑ _ => by rw [bot_inf_eq, subEqBot4]⟩
/-- 改写证局部秩为零 -/
theorem subEqZero10:T.locRank (⊥ : T.toSMS.Sub ι) = 0 := by rw [CSys.locRank, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
/-- 改写得T.IsPure (T.o.pow ι) -/
theorem card5:T.IsPure (T.o.pow ι) :=
  ⟨hSSIdMem T, le_rfl, fun ϑ h => inf_eq_right.2 <| by
    have := shiftMonotoneLe T (ι := ι) h
    rwa [shift13 T 0, neg_zero, shiftEqA] at this⟩
/-- 把局部秩化为基数 -/
theorem card25:T.locRank (T.o.pow ι) = Fintype.card ι := by
  rw [CSys.locRank, relEqReal22 T zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
/-- 将rel的底元值化为ofReal -/
theorem relEqReal11 (t:Matrix κ ι ℤ) {X:T.toSMS.Sub ι} (hX:T.IsPure X) (hK:T.IsPure (X ⊓ comap t ⊥))
    {ϑ:ℝ} (h:0 ≤ ϑ):T.rel (X.map t) (T.scale ϑ (X.map t))+ENNReal.ofReal (ϑ*T.locRank (X ⊓ comap t ⊥)) =
      ENNReal.ofReal (ϑ*T.locRank X) := by
  rw [mapEqUnits ϑ t hX.1, ← relEqReal6 hX h, T.rel8 t (xBd10 hX h),
    ← relEqReal29 hK h, ← hX.2.2 ϑ h]
  congr 1
  exact T.rel3 (by rw [← inf_assoc, inf_right_comm X _ X, inf_idem])
end APF.EvalNeZero
end
end

/- P.M69789 -/
section
open scoped ENNReal
noncomputable section
namespace APF.PadicPure
open SMS SMS.Sub CSys
variable {T:CSys} {ι κ:Type} [Fintype ι] [Fintype κ] {I I' Y Y':T.Sub ι} {q:ℝ}
/-- 用并控制映射 -/
theorem addBd21 {R:Type} [CommRing R] {M:SMS.{0} R} (t t':Matrix κ ι R) (S:M.Sub ι) :
    S.map (t+t') ≤ S.map t ⊔ S.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  exact addIff3.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (arAct5 t t' x).symm⟩
/-- 用并控制Y.map t -/
theorem padicBd {ℓ:ℕ} (hT:T.SMSSub ℓ) {c:ℤ} (hc:c ≠ 0) {t t':Matrix κ ι ℤ}
    (h: ∀ k i, c ∣ t k i-t' k i) (hY:Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.scale (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have e:t = t'+(c • (1:Matrix κ κ ℤ))*Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext k i
    simp [← hs k i]
  rw [← hT _ hSSIdMem c hc, e]
  refine (addBd21 _ _ _).trans (sup_le_sup_left ?_ _)
  rw [← hIdL]
  exact monoE _ ((monoE _ hY).trans (arMemLe _ _))
/-- 把和化为实数嵌入 -/
theorem relEqReal5 (hI:T.IsPure I) (hY:Y ≤ I) (hq:0 ≤ q) :
    T.rel I (Y ⊔ T.scale q I)+T.rel Y (T.scale q (T.o.pow ι)) = ENNReal.ofReal (q*T.locRank I) := by
  have e:T.rel Y (T.scale q (T.o.pow ι)) = T.rel Y (T.scale q I) :=
    T.rel3 (by rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY])
  rw [e, ← T.relE Y, ← T.rel_add le_sup_right (sup_le hY (EvalNeZero.xBd10 hI hq)),
    EvalNeZero.relEqReal6 hI hq]
/-- 改写核对T.rel的等式 -/
theorem rel28 (hI:T.IsPure I) (hI':T.IsPure I') (hr:T.locRank I = T.locRank I') (hY:Y ≤ I) (hY':Y' ≤ I')
    (hq:0 ≤ q) (h:Y ⊔ T.scale q (T.o.pow ι) = Y' ⊔ T.scale q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.scale q I) = T.rel I' (Y' ⊔ T.scale q I') := by
  have e := relEqReal5 hI hY hq
  have e' := relEqReal5 hI' hY' hq
  have fin:T.rel Y' (T.scale q (T.o.pow ι)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e'.le)
  rw [← T.relE Y (T.scale q (T.o.pow ι)), h, T.relE, hr, ← e'] at e
  exact (ENNReal.add_left_inj fin).1 e
/-- 以乘n的积约束T.rel -/
theorem relBd18 (hI:I ∈ T.C ι) (hY:Y ∈ T.C ι) (hq:0 ≤ q) (n:ℕ) :
    T.rel I (Y ⊔ T.scale (n*q) I) ≤ n*T.rel I (Y ⊔ T.scale q I) := by
  induction n with
  | zero => simp [T.rel_eq_zero_of_le, sId hI]
  | succ n ih =>
    have cardBd2:T.rel (Y ⊔ T.scale (n*q) I) (Y ⊔ T.scale ((n+1:ℕ)*q) I) ≤ T.rel I (Y ⊔ T.scale q I) := by
      have hC:Y ⊔ T.scale q I ∈ T.C ι := (T.C ι).sup_mem hY (T.scaleC _ _ hI)
      rw [T.rel9 le_sup_left, ← relEqReal (n*q) hI hC, supMemHSEq _ hY (T.scaleC _ _ hI), ← CSys.singleEqMul _ _ hI,
        Nat.cast_succ, add_one_mul]
      exact T.relBd _ (sup_le_sup_right (T.scale_le _ (by positivity) Y hY) _)
    refine (T.relBd2 _ (Y ⊔ T.scale (n*q) I) _).trans ?_
    rw [Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    exact add_le_add ih cardBd2
/-- 归纳时用实数嵌入控制和 -/
theorem relLeReal4 {H:ℕ → T.Sub ι} (pure: ∀ i, T.IsPure (H i)) (mono: ∀ i, H i ≤ H (i+1))
    {Z:T.Sub ι} (h₀:H 0 ≤ Z) (hq:0 ≤ q) (step: ∀ i, T.scale q (H (i+1)) ≤ H i ⊔ Z) (n:ℕ) :
    T.rel (H n) Z+ENNReal.ofReal (q*T.locRank (H 0)) ≤ ENNReal.ofReal (q*T.locRank (H n)) := by
  induction n with
  | zero => rw [T.rel_eq_zero_of_le h₀, zero_add]
  | succ n ih =>
    have cardBd2 := relEqReal5 (pure (n+1)) (mono n) hq
    rw [EvalNeZero.relEqReal29 (pure n) hq] at cardBd2
    have h₁:T.rel (H (n+1)) (H n ⊔ Z) ≤ T.rel (H (n+1)) (H n ⊔ T.scale q (H (n+1))) :=
      T.relBd _ (sup_le le_sup_left (step n))
    have h₂ := T.relBd2 (H (n+1)) (H n ⊔ Z) Z
    rw [T.relE] at h₂
    calc _ ≤ T.rel (H (n+1)) (H n ⊔ Z)+T.rel (H n) Z+_ := add_le_add h₂ le_rfl
      _ = T.rel (H (n+1)) (H n ⊔ Z)+(T.rel (H n) Z+_) := add_assoc _ _ _
      _ ≤ _ := (add_le_add h₁ ih).trans cardBd2.le
end APF.PadicPure
end
end

/- P.M35738 -/
section
open Filter Topology
noncomputable section
namespace APF
open CAT0
namespace CastSeparable
/-- 要求MetSpaceFix含bdd及mid -/
structure MetSpaceFix {F X:Type} [MetricSpace X] (𝓕:Set F) (π:F → X) (Λ ε:ℝ) (Ψ:F → ℝ):Prop where
  bdd:BddAbove (Ψ '' 𝓕)
  mid: ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y+Ψ z)/2+Λ*dist (π y) (π z)^2/8-ε ≤ Ψ u
/-- 要求MetFix含mem及le -/
structure MetFix {F X:Type} [MetricSpace X] (𝓕:Set F) (π:F → X) (Λ ε:ℝ) (Ψ:F → ℝ) (y:F):Prop where
  mem:y ∈ 𝓕
  le: ∀ z ∈ 𝓕, Ψ z ≤ Ψ y+ε
  elimA3: ∀ z ∈ 𝓕, Ψ z ≤ Ψ y+4*ε-Λ*dist (π y) (π z)^2/4
section Metric
variable {F X:Type} [MetricSpace X] {𝓕:Set F} {π:F → X} {Λ ε a:ℝ} {Ψ toAffinePoint_50:F → ℝ} {y y':F}
/-- 推出∃y,MetFix 𝓕 π Λ ε Ψ y -/
theorem MetSpaceFix.exExLtLtSupIm (h:MetSpaceFix 𝓕 π Λ ε Ψ) (ne:𝓕.Nonempty) (hε:0 < ε) :
    ∃ y, MetFix 𝓕 π Λ ε Ψ y := by
  obtain ⟨_, ⟨y, hy, rfl⟩, opTgt⟩ := exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  have le: ∀ z ∈ 𝓕, Ψ z ≤ Ψ y+ε := fun z hz => by linarith [le_csSup h.bdd ⟨z, hz, rfl⟩]
  refine ⟨y, hy, le, fun z hz => ?_⟩
  obtain ⟨u, hu, mid⟩ := h.mid y hy z hz
  linarith [le u hu]
/-- 以平方根项估计距离 -/
theorem MetFix.distLeMul63 (h:MetFix 𝓕 π Λ ε Ψ y) (hΛ:0 < Λ) {z:F} (hz:z ∈ 𝓕) (e:Ψ z = Ψ y) :
    dist (π y) (π z) ≤ 4 * √(ε/Λ) := by
  have elimA3 := h.elimA3 z hz
  have:(dist (π y) (π z)/4)^2 ≤ ε/Λ := by rw [le_div_iff₀ hΛ]; linarith
  linarith [Real.le_sqrt_of_sq_le this]
/-- 以平方根项估计距离 -/
theorem MetFix.filterLeDist (h:MetFix 𝓕 π Λ ε Ψ y) (h':MetFix 𝓕 π Λ ε toAffinePoint_50 y') (hΛ:0 < Λ) (hε:0 ≤ ε)
    (ha:0 ≤ a) (evalBd:(Ψ y-toAffinePoint_50 y)-(Ψ y'-toAffinePoint_50 y') ≤ a*dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2*a/Λ+4 * √(ε/Λ) := by
  have s₁ := h.elimA3 y' h'.mem
  have s₂ := h'.elimA3 y h.mem
  rw [dist_comm] at s₂
  set t := dist (π y) (π y')
  set e := √(ε/Λ)
  set α := a/Λ
  have he:e^2*Λ = ε := by rw [Real.sq_sqrt (div_nonneg hε hΛ.le), div_mul_cancel₀ _ hΛ.ne']
  have hα:α*Λ = a := div_mul_cancel₀ _ hΛ.ne'
  have distBd4:t^2 ≤ 2*α*t+(4*e)^2 := by
    refine le_of_mul_le_mul_right ?_ hΛ
    rw [show (2*α*t+(4*e)^2)*Λ = 2*(α*Λ)*t+16*(e^2*Λ) by ring, he, hα]
    linarith
  have e0:0 ≤ e := Real.sqrt_nonneg _
  have α0:0 ≤ α := div_nonneg ha hΛ.le
  rw [mul_div_assoc]
  by_contra! facBd
  nlinarith [mul_pos (sub_pos.2 facBd) (show 0 < t+4*e by linarith), mul_nonneg α0 e0]
end Metric
variable {X:Type} [MetricSpace X] [CAT0 X] [MulAction (renamingGroup MAI) X] [IsIsometricSMul (renamingGroup MAI) X]
  (fix:(MulAction.fixedPoints (renamingGroup MAI) X).Nonempty)
include fix
/-- 推出proj (aE16 X Z) p∈aE16 X Z -/
theorem projMemA (Z:SampPart MAI) (p:X):proj (aE16 X Z) p ∈ aE16 X Z :=
  ((tEqPoly _ p).choose_spec (aE37 fix Z)).1
/-- 把距离界分成两段 -/
theorem distBd220 (Z:SampPart MAI) (p q:X) :
    dist p (proj (aE16 X Z) p) ≤ dist p q+dist q (proj (aE16 X Z) q) := by
  have opTgt := ((tEqPoly _ p).choose_spec (aE37 fix Z)).2 _ (projMemA fix Z q)
  refine le_trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_) (dist_triangle p q _)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) opTgt
/-- 逐项相加控制距离 -/
theorem distBd254 {β:Type} (J:β → Finset MAI) (p:X) {s:Finset β} (hs:s.Nonempty) :
    dist p (proj (aE16 X (coordPart (s.inf' hs J))) p)^2 ≤ ∑ i ∈ s, dist p (proj (aE16 X (coordPart (J i))) p)^2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons]
    exact (distBd114 fix _ _ p).trans (add_le_add le_rfl ih)
omit fix in
/-- 化简证Finset.univ.inf'为空 -/
theorem univEqEmpty {β:Type} [Fintype β] [DecidableEq β] [Nonempty β] {I:β → Finset MAI}
    (hI:Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all: ∀ i, ∃ j ≠ i, n ∈ I j := fun i => by
    simpa using Finset.inf'_le (fun i => (Finset.univ.erase i).biUnion I) (Finset.mem_univ i) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, ne, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI ne) hk hj
/-- 选取y控制Ψ .univ z -/
theorem univLeCard6 {β:Type} [Fintype β] [DecidableEq β] [Nonempty β] {I:β → Finset MAI}
    (hI:Pairwise fun i j => Disjoint (I i) (I j)) {𝓕:Set X} (ne:𝓕.Nonempty) {π:X → X}
    (smul_mem: ∀ g:renamingGroup MAI, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (subgroupEquiv_27: ∀ (g:renamingGroup MAI) y, π (g • y) = g • π y)
    {Λ ε a:ℝ} (hΛ:0 < Λ) (hε:0 < ε) (ha:0 ≤ a) {Ψ:Finset β → X → ℝ}
    (mat170: ∀ s, MetSpaceFix 𝓕 π Λ ε (Ψ s))
    (inv: ∀ s, ∀ g ∈ adjLeSm (coordPart (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (evalBd: ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y-Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z-Ψ (Finset.univ.erase i) z) ≤ a*dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y+ε) ∧ ∃ q ∈ MulAction.fixedPoints (renamingGroup MAI) X,
      dist (π y) q^2 ≤ Fintype.card β*(2*a/Λ+8 * √(ε/Λ))^2 := by
  choose y hy using fun s => (mat170 s).exExLtLtSupIm ne hε
  have orbit: ∀ s, dist (π (y s)) (proj (aE16 X (coordPart (s.biUnion I))) (π (y s))) ≤ 4 * √(ε/Λ) := fun s =>
    distLeR5 fix _ _ _ fun g hg => by
      rw [← subgroupEquiv_27, dist_comm]
      exact (hy s).distLeMul63 hΛ (smul_mem g _ (hy s).mem) (inv s g hg _ (hy s).mem)
  refine ⟨y .univ, (hy _).mem, (hy _).le, proj (aE16 X (coordPart ∅)) (π (y .univ)),
    aEqAct (X := X) ▸ projMemA fix _ _, ?_⟩
  rw [← univEqEmpty hI, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (distBd254 fix _ _ _).trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2)
  have opTgt := (hy .univ).filterLeDist (hy (Finset.univ.erase i)) hΛ hε.le ha (evalBd i _ (hy _).mem _ (hy _).mem)
  linarith [distBd220 fix (coordPart ((Finset.univ.erase i).biUnion I)) (π (y .univ))
    (π (y (Finset.univ.erase i))), orbit (Finset.univ.erase i)]
end CastSeparable
end APF
end
end

/- P.M64608 -/
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace APF
open RMA CAT0 L2F
namespace CSys
namespace ClCmp
variable {T:CSys}
/-- 高斯模型中logIdx保持加法 -/
theorem int34 {ι:Type} [Fintype ι] {A B:T.Sub ι} (hA:A ∈ T.L ι) (hB:B ∈ T.L ι) :
    T.toLatSys.logIdx (A ⊔ B)+T.toLatSys.logIdx (A ⊓ B) = T.toLatSys.logIdx A+T.toLatSys.logIdx B :=
  LatSys.add78 (N := T.toLatSys) ⟨A, hA⟩ ⟨B, hB⟩
/-- 用dist F G控制两项之差 -/
theorem intLeDist (F G:T.toLatSys.X): |T.toLatSys.logIdx F.pt.1-T.toLatSys.logIdx G.pt.1| ≤ dist F G := by
  have h := (RLat.subBd F.pt G.pt).trans (L2Pt.rankBdL F G)
  rwa [rankEqOne2, Real.sqrt_one, one_mul] at h
/-- 用dist F G控制两项之差 -/
theorem distUnit {S:T.Sub Unit} (hS:T.IsPure S) (F G:T.toLatSys.X) :
    |T.limTop2 S F.pt.1-T.limTop2 S G.pt.1| ≤ dist F G := by
  have h₁ := subLeCard3 hS F.pt.2 G.pt.2
  have h₂ := subLeCard3 hS G.pt.2 F.pt.2
  have h₃ := relLeDist2 F G
  have h₄ := relLeDist2 G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩
/-- 化简求T.limTop2的值 -/
theorem intE10 {n:T.Sub Unit} (hn:n ∈ T.L Unit):T.limTop2 T.o n = T.toLatSys.logIdx n := by
  simpa [nId] using card6 (ι := Unit) hn
/-- 推出T.BddDegA T.o φ -/
theorem bddDeg80 {φ:ℝ} (hφ:0 ≤ φ):T.BddDegA T.o φ :=
  ⟨T.scale_le φ hφ _ lubMem, (sId lubMem).ge.trans (subNonnegLe (neg_nonpos.2 hφ) lubMem)⟩
/-- 环化简，把交化为缩放 -/
theorem pureNonnegEq {S:T.Sub Unit} (hS:T.IsPure S) {φ M:ℝ} (h:φ ≤ M) :
    T.scale (-M) S ⊓ T.scale (-φ) T.o = T.scale (-φ) S := by
  have pure := hS.2.2 (M-φ) (sub_nonneg.2 h)
  rw [nId] at pure
  rw [show -φ = -M+(M-φ) by ring, CSys.singleEqMul _ _ lubMem, CSys.singleEqMul _ _ hS.1,
    ← infMemHSEq _ hS.1 (T.scaleC _ _ lubMem), pure]
/-- 用交与并展开logIdx -/
private theorem int28 {S G n:T.Sub Unit} {φ M:ℝ} (hS:T.IsPure S) (hG:G ∈ T.L Unit) (hn:n ∈ T.L Unit)
    (hb:T.BddDegA n φ) (hM:φ ≤ M) (low:T.scale (-φ) S ≤ G) (high:G ≤ T.scale (-M) S ⊔ T.scale φ T.o) :
    T.toLatSys.logIdx (n ⊓ G) = T.limTop2 S n+(T.toLatSys.logIdx (G ⊓ T.scale φ T.o)-T.toLatSys.logIdx (T.scale φ T.o) +
      T.toLatSys.logIdx (T.scale (-φ) S ⊔ T.scale φ T.o)-φ*T.locRank S) := by
  have hE:T.scale φ T.o ∈ T.L Unit := hSTendstoMem φ nMem
  have hW:T.scale (-φ) S ⊔ T.scale φ T.o ∈ T.L Unit := by
    simpa only [nId] using T.sup_scale_mem_L φ _ (T.scaleC (-φ) S hS.1)
  have meet:n ⊓ G ⊔ T.scale φ T.o = n ⊓ (T.scale (-φ) S ⊔ T.scale φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.scale φ T.o) ≤ T.scale (-φ) T.o ⊓ (T.scale (-M) S ⊔ T.scale φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.scale (-φ) S ⊔ T.scale φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, pureNonnegEq hS hM]
  have h₁ := int34 ((T.L Unit).inf_mem hn hG) hE
  have h₂ := int34 hn hW
  have h₃ := (comapNeEqInt2 hS hn φ).2
  rw [← comapNeE hS hn hb.2, nId] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith
variable {𝔏:Type} [CRL 𝔏] {P:T.ClCmp 𝔏} {s:ℝ → 𝔏} {G n:T.Sub Unit}
/-- 环化简，将差写作T.limTop2值 -/
theorem RangeStep3.intEqOver (h:P.RangeStep3 s G) (hs:AntiAnti s) (hn:n ∈ T.L Unit) {φ:ℝ} (hφ:0 ≤ φ)
    (hb:T.BddDegA n φ) (e:s (-φ) = s φ) :
    T.toLatSys.logIdx (n ⊓ G)-T.toLatSys.logIdx (T.o ⊓ G) = T.limTop2 (P.grpOver (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.filterLePow
  have high:G ≤ T.scale (-(R+φ)) (P.grpOver (s φ)) ⊔ T.scale φ T.o := h.xLeY fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((monotoneA _ (P.mvPNeIsHom _) lubMem).2 (P.subMonoLe _)).trans
        (subNonnegLe (by linarith) lubMem)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((monotoneA _ (P.mvPNeIsHom _) (P.mvPNeIsHom _)).2 (P.grpOver.monotone (e ▸ hs.anti h₁))).trans
        (subNonnegLe (by linarith) (P.mvPNeIsHom _))).trans le_sup_left
    · rw [top β h₂, P.subEqBot, subEqBot4]
      exact bot_le
  have hM:φ ≤ R+φ := le_add_of_nonneg_left hR
  rw [int28 (P.pure _) (h.appMemL hs) hn hb hM (h.le φ) high,
    int28 (P.pure _) (h.appMemL hs) nMem (bddDeg80 hφ) hM (h.le φ) high, valEqZero163 (P.pure _)]
  ring
variable (P) in
/-- 用差定义grpStep -/
def grpStep (y:L2F 𝔏) (n:T.Sub Unit) (β:ℝ):ℝ :=
  T.limTop2 (P.grpOver (y.step β)) n-if β < 0 then T.toLatSys.logIdx n else 0
/-- 分情形得P.grpStep y n β=0 -/
theorem valEqZero557 {y:L2F 𝔏} (hn:n ∈ T.L Unit) {β:ℝ} (h:β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.grpStep y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [grpStep, h₂, P.subE2, intE10 hn, ite_eq_left h₁, sub_self]
  · rw [grpStep, h₂, P.subEqBot, subEqZero2 hn, ite_eq_right h₁.not_gt, sub_self]
/-- 用差定义step9 -/
private def step9 (F:T.toLatSys.X) (n:T.Sub Unit) (ξ:ℝ≥0) (a:ℝ):ℝ :=
  T.toLatSys.logIdx (n ⊓ T.scale (ξ*a) F.pt.1)-T.toLatSys.logIdx (T.o ⊓ T.scale (ξ*a) F.pt.1) -
    if a < 0 then T.toLatSys.logIdx n else 0
/-- 将商展开为积分 -/
private theorem distEqStep (F H:T.toLatSys.X) {ξ:ℝ≥0} (hξ:0 < ξ) :
    (dist L2Pt.o F^2-dist H F^2)/(2*ξ) = ∫ a, step9 F H.pt.1 ξ a := by
  have hAevalIffEval:(0:ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ ShiftLat.shift β F.pt) -
    val ((L2Pt.o:T.toLatSys.X).pt ⊓ ShiftLat.shift β F.pt) -
      if 0 < β then val H.pt-val (L2Pt.o:T.toLatSys.X).pt else 0) (-ξ)
  rw [← L2Pt.distEqShift, inv_neg, abs_neg, abs_of_pos (inv_pos.2 hAevalIffEval), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign:0 < -(ξ:ℝ)*a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h hAevalIffEval.le, mul_neg_of_pos_of_neg hAevalIffEval⟩
  have base:val (L2Pt.o:T.toLatSys.X).pt = 0 := ShiftLat.val_base
  have shift:T.scale (ξ*a) F.pt.1 = (ShiftLat.shift (-ξ*a) F.pt).1 := by rw [shift7, neg_mul, neg_neg]
  simp only [step9, sign, base, sub_zero, shift, ← shiftNegNegEq]
  rfl
/-- 高斯模型中step9 F n ξ可测 -/
private theorem msGtCons (F:T.toLatSys.X) (hn:n ∈ T.L Unit) (ξ:ℝ≥0) :
    Measurable (step9 F n ξ) := by
  have anti: ∀ m ∈ T.L Unit, Antitone fun a:ℝ => T.toLatSys.logIdx (m ⊓ T.scale (ξ*a) F.pt.1) := fun m hm a b h =>
    intBd3 ((T.L Unit).inf_mem hm (hSTendstoMem _ F.pt.2)) ((T.L Unit).inf_mem hm (hSTendstoMem _ F.pt.2))
      (inf_le_inf_left m (subNonnegLe (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.L_le_C _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ nMem).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
/-- 以乘2的积约束绝对值 -/
private theorem stepEnd (F H:T.toLatSys.X) (ξ:ℝ≥0) (a:ℝ) :
    |step9 F H.pt.1 ξ a| ≤ 2*dist H L2Pt.o := by
  have h₁ := (RLat.subBd _ _).trans ((RLat.relLeAddLe H.pt (L2Pt.o:T.toLatSys.X).pt
    ⟨_, hSTendstoMem (ξ*a) F.pt.2⟩).trans (L2Pt.rankBdL H L2Pt.o))
  have h₂ := intLeDist H L2Pt.o
  rw [rankEqOne2, Real.sqrt_one, one_mul] at h₁
  rw [show T.toLatSys.logIdx (L2Pt.o:T.toLatSys.X).pt.1 = 0 from T.toLatSys.intEqZero Unit, sub_zero] at h₂
  have h₃: |if a < 0 then T.toLatSys.logIdx H.pt.1 else 0| ≤ dist H L2Pt.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [step9, ← shiftNegNegEq, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)
variable {y:L2F 𝔏} {F:T.toLatSys.X} {ξ:ℝ≥0} {φ:ℝ}
/-- 推出step9 F n ξ a=P.grpStep y n a -/
private theorem coneEqSum (hy:(range y.step).Finite) (h:P.RangeStep3 (ξ • y).step F.pt.1) (hξ:0 < ξ)
    (hn:n ∈ T.L Unit) (hφ:0 ≤ φ) (hb:T.BddDegA n φ) {a:ℝ} (e₁:y.step (a-φ/ξ) = y.step a)
    (e₂:y.step (a+φ/ξ) = y.step a):step9 F n ξ a = P.grpStep y n a := by
  have hAevalIffEval:(ξ:ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := stepA2 (rangeStep3 hy ξ)
  have step: ∀ c, (ξ • y).step (c - -(ξ*a)) = y.step (a+c/ξ) := fun c => by
    rw [stepBd hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.rkEqSm hs (-(ξ*a))).intEqOver (hs.midFldGt _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [step9, this, grpStep]
variable {γ:ℝ≥0 → T.toLatSys.X} {c:ℝ}
/-- 将limTop γ H展开为积分 -/
private theorem intId23 (hy:(range y.step).Finite) (h: ∀ ξ, P.RangeStep3 (ξ • y).step (γ ξ).pt.1)
    (h₀:γ 0 = L2Pt.o) (H:T.toLatSys.X) (hφ:0 ≤ φ) (hb:T.BddDegA H.pt.1 φ) :
    limTop γ H = ∫ β, P.grpStep y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (stepA2 hy).filterLePow
  have small:Tendsto (fun ξ:ℝ≥0 => φ/ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine bId6 (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => step9 (γ ξ) H.pt.1 ξ) ((Icc (-(R+φ)) (R+φ)).indicator fun _ => 2*dist H L2Pt.o)
    (.of_forall fun ξ => (msGtCons _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [distA2, h₀, distEqStep _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha:a ∈ Icc (-(R+φ)) (R+φ)
    · rw [indicator_of_mem ha]
      exact stepEnd _ _ _ _
    have h₁:φ/ξ ≤ φ := div_le_self hφ hξ
    have h₂:0 ≤ φ/ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [coneEqSum hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), valEqZero557 H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [coneEqSum hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), valEqZero557 H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [step51 hy] with a ha
    have l₁:Tendsto (fun ξ:ℝ≥0 => a-φ/ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂:Tendsto (fun ξ:ℝ≥0 => a+φ/ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (coneEqSum hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm
/-- 分类证P.grpStep可积 -/
theorem intg10 (hy:(range y.step).Finite) (hn:n ∈ T.L Unit):Integrable (P.grpStep y n) := by
  have int := intgGtStep3 hy (fun S => T.limTop2 (P.grpOver S) n-val S*T.toLatSys.logIdx n)
    (by rw [P.subEqBot, subEqZero2 hn, CRL.val_bot, zero_mul, sub_self])
    (by rw [P.subE2, intE10 hn, ← totalRank, P.matE7, one_mul, sub_self])
  refine (int.add ((stepA2 hy).intgSubMem.mul_const (T.toLatSys.logIdx n))).congr (.of_forall fun β => ?_)
  simp only [Pi.add_apply, subMemL, grpStep, P.matE7]
  split_ifs <;> ring
/-- 分类证函数连续 -/
private theorem contGtInt (hy:(range y.step).Finite) :
    Continuous fun H:T.toLatSys.X => ∫ β, P.grpStep y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (stepA2 hy).filterLePow
  refine (LipschitzWith.of_dist_le' (K := 2*R*2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (intg10 hy H.pt.2) (intg10 hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2*dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ:β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (distUnit (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (intLeDist H H')
      rw [indicator_of_mem hβ, grpStep, grpStep, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off:β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, valEqZero557 H.pt.2 off, valEqZero557 H'.pt.2 off, sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
/-- 将limTop γ H展开为积分 -/
theorem intId14 (hy:(range y.step).Finite) (h: ∀ ξ, P.RangeStep3 (ξ • y).step (γ ξ).pt.1)
    (mvPEqLam:DistUnder γ c) (h₀:γ 0 = L2Pt.o) (H:T.toLatSys.X):limTop γ H = ∫ β, P.grpStep y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := tendsto3 H
  refine tendsto_nhds_unique ((mvPEqLam.contGt3.tendsto H).comp lim)
    ((((contGtInt hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := bddDeg80 (T := T) (Nat.cast_nonneg φ)
  refine (intId23 hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩
end ClCmp
end CSys
end APF
end
end

/- P.M98790 -/
section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace APF.SkelPar
open RMA
universe u
/-- 按定义，把映射化为积 -/
theorem mesEqGsReal (p q r:ℝ):(mes5 p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p*z := by
  have fst := Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  rw [measure_univ, one_smul] at fst
  rw [mes5, Measure.map_map measurable_fst (by fun_prop), ← fst, Measure.map_map (by fun_prop) measurable_fst,
    fst]
  rfl
/-- 环化简，将jd化为和 -/
theorem max56 {K:Type} [Field K] {M:FMS.{u} K} (hm:M.mass = 1) (y:M.F) {y':M.F}
    (h0:y'.mom1 = 0) (ϑ:ℝ) :
    jd (fun (_:Unit) (_:Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1-p.2-ϑ) 0 ∂ L2F.rankMeas y y' := by
  have snd := L2F.intgGtMes2 y y'
  have univSup_9:Integrable (fun p:ℝ × ℝ => p.2+ϑ) (L2F.rankMeas y y') := snd.add (integrable_const ϑ)
  have intCoeff:Integrable (fun p:ℝ × ℝ => max (p.1-p.2-ϑ) 0) (L2F.rankMeas y y') :=
    IntgIsMes.intgGtVolume ((L2F.integrableGt_2 y y').sub snd) ϑ
  have split: ∀ p:ℝ × ℝ, max p.1 (p.2+ϑ) = (p.2+ϑ)+max (p.1-p.2-ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [max9 hm, split]
  rw [integral_add univSup_9 intCoeff, integral_add snd (integrable_const ϑ), ← L2F.mes6, h0, integral_const,
    L2F.mesId5, FMS.matEqRange, hm, one_smul, zero_add]
variable {N:Type} [CoordAlph N] [DecidableEq N] {K:Type} [Field K] {M:FMS.{u} K} {Q:PathP N → Prop}
  {F:PathP N → M.F} (h:HasGsLaw Q F) {I:Finset N} {x x':PathP N}
include h
/-- 改写证使L2F.rankMeas与mes5相等 -/
theorem mes37 (hx:Q x) (hx':Q x') (hc:PathP.OnChain I x x') :
    ∃ q r, L2F.rankMeas (F x) (F x') = mes5 x.norm q r ∧ PathP.entropyDist I x x'^2 = (x.norm-q)^2+r^2 := by
  have cs := PathP.valBdBd3 hc.1 hc.2.1
  rw [← hc.1.normEqBd, ← hc.2.1.normEqBd] at cs
  obtain ⟨-, h₂, h₃⟩ := CongrUnder.pow56 (sq_nonneg _) (sq_nonneg _) cs
  rw [Real.sqrt_sq x.normNonneg] at h₂ h₃
  refine ⟨_, _, L2F.mesE _ _ fun a b => (real2 _ _ _ a b).trans
    (h I x x' hx hx' hc _ _ _ hc.1.normEqBd h₂ (h₃.trans hc.2.1.normEqBd) a b).symm, ?_⟩
  rw [PathP.valBdE2 hc.1 hc.2.1, ← hc.1.normEqBd, ← hc.2.1.normEqBd]
  linear_combination 2*h₂-h₃
/-- 改写求dist的值 -/
theorem dist11 (hx:Q x) (hx':Q x') (hc:PathP.OnChain I x x') :
    dist (F x) (F x') = PathP.entropyDist I x x' := by
  obtain ⟨q, r, law, sq⟩ := mes37 h hx hx' hc
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 ?_
  rw [L2F.distsub, law, intEqPow, ← sq, PathP.entropyDist]
/-- 把rankMes化为积 -/
theorem gsReal7 (hx:Q x) (hI:x.IsFilOn I):(F x).rankMes = (gaussianReal 0 1).map fun z => x.norm*z := by
  have self := hI.evalIff_13 one_pos one_pos
  rw [PathP.evalIffEqX] at self
  obtain ⟨q, r, law, -⟩ := mes37 h hx hx self
  rw [L2F.rankMes, law, mesEqGsReal]
/-- 改写得(F x).mom1=0 -/
theorem addEqRange (hx:Q x) (hI:x.IsFilOn I):(F x).mom1 = 0 := by
  rw [L2F.mom1, gsReal7 h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]
/-- 化简得radius (F x)=x.norm -/
theorem amEqSupp (hx:Q x) (hI:x.IsFilOn I):radius (F x) = x.norm := by
  have second: ∫ t:ℝ, t^2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  refine (sq_eq_sq₀ (valNN _) x.normNonneg).1 ?_
  rw [L2F.powEqInt, gsReal7 h hx hI, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]
/-- 把秩化为gsReal -/
theorem stepEqNorm (hx:Q x) (hI:x.IsFilOn I) (b:ℝ):FMS.rank ((F x).step b) = gsReal x.norm b := by
  rw [← FMS.subCardEq, ← L2F.rankstep, gsReal7 h hx hI, SmMod7.gsReal3]
/-- 高斯模型中有F PathP.zero=0 -/
theorem valEqZero25 (h₀:Q PathP.zero):F PathP.zero = 0 :=
  iffEqZeroDist.1 ((amEqSupp h h₀ (PathP.evalIff6 (I := ∅))).trans PathP.aevalIffEqZero)
/-- 改写证环化简求cPair的值 -/
theorem lowE (hx:Q x) (hx':Q x') (hc:PathP.OnChain I x x'):cPair (F x) (F x') = PathP.entProfilePair I x x' := by
  rw [cPair, amEqSupp h hx hc.1, amEqSupp h hx' hc.2.1, dist11 h hx hx' hc, PathP.valBdE2 hc.1 hc.2.1, hc.1.normEqBd,
    hc.2.1.normEqBd]
  ring
/-- 改写得F (x.dilate ξ)=ξ•F x -/
theorem evalIffEqRoots (hQ:PlusIffMoveAdd Q) (hx:Q x) {ξ:ℝ≥0} (hξ:ξ ≠ 0):F (x.dilate ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos:(0:ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.evalIff_13 pos one_pos
  have mat15 := hI.valEqNorm2 pos one_pos
  rw [PathP.evalIffEqX] at chain mat15
  refine SmMod7.yE17 ?_ ?_
  · rw [amEqSupp h (hQ.scale hx pos) (hI.evalIff pos), amEqSupp h hx hI, (hQ.plus hx).evalIffEqNorm pos]
  · rw [dist11 h (hQ.scale hx pos) hx chain, mat15, amEqSupp h hx hI]
/-- 由twoTest推得valBdE22 -/
theorem valBdE22 (hm:M.mass = 1) (hx:Q x) (hx':Q x') (hc:PathP.OnChain I x x') (ϑ:ℝ) :
    integratedColRank F (FCS.twoTest x x' ϑ) = ϑ+gsPosPart (PathP.entropyDist I x x') ϑ := by
  obtain ⟨q, r, law, sq⟩ := mes37 h hx hx' hc
  rw [← maxE6 sq, ← law, ← max56 hm _ (addEqRange h hx' hc.2.1), diteEqLeftFintypeGt]
  simp only [FCS.twoTest, apply_ite F]
/-- 环化简，把F w化为APF.RMA.box -/
theorem boxBdEq {w y z:PathP N} (hw:Q w) (hy:Q y) (hz:Q z) (wyA:PathP.OnChain I w y)
    (wz:PathP.OnChain I w z) (yz:PathP.OnChain I y z) {ϱ:ℝ≥0}
    (add: ∀ u, u.IsFilOn I → PathP.entProfilePair I w u = ϱ*PathP.entProfilePair I z u+PathP.entProfilePair I y u) :
    F w = (APF.RMA.box (ϱ • F z) (F y)) := by
  have ww := add w wyA.1
  have eyA := add y wyA.2.1
  have ez := add z wz.2.1
  rw [PathP.valBdE4 I z w, PathP.valBdE4 I y w] at ww
  rw [PathP.valBdE4 I y z] at ez
  have box:radius (APF.RMA.box (ϱ • F z) (F y))^2 = PathP.entProfilePair I w w := by
    rw [powEqMat, val3, mul_pow, mat4, amEqSupp h hz yz.2.1, amEqSupp h hy yz.1, lowE h hz hy yz.symm,
      yz.1.normEqBd, yz.2.1.normEqBd, ww, eyA, ez]
    ring
  refine wId (le_of_eq ((sq_eq_sq₀ (valNN _) (valNN _)).1 ?_)) (le_of_eq ?_)
  · rw [box, amEqSupp h hw wyA.1, wyA.1.normEqBd]
  · rw [box, matE2, lowE h hw hz wz, lowE h hw hy wyA, ww]
end APF.SkelPar
end
end

/- P.M24562 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
variable {N:Type} [CoordAlph N] [DecidableEq N]
/-- GsModel含M及质量 -/
structure GsModel (N:Type) [CoordAlph N] [DecidableEq N] where
  M:FMS.{0} ℚ
  mass:M.mass = 1
  F:PathP N → M.F
  move: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (x:κ → PathP N) (a:κ → ℝ)
    (g:Equiv.Perm (SampSpace N)), (∀ i, (x i).IsNonnegativeFil) → IsRenaming g →
    FMS.rank (colSpan v fun i => (F ((x i).move g)).step (a i)) =
      FMS.rank (colSpan v fun i => (F (x i)).step (a i))
  normal:HasGsLaw PathP.IsNonnegativeFil F
  add: ∀ (I I':Finset N) (x x':PathP N), x.IsNonnegativeFil → x'.IsNonnegativeFil → x.IsFilOn I → x'.IsFilOn I' →
    Disjoint I I' → F (x.add x') = (APF.RMA.box (F x) (F x'))
  prod:IndepMultiply PathP.IsNonnegativeFil F
  Δ:ℕ → ColFunct N
  primeDefectAxioms:PrAxioms PathP.IsNonnegativeFil (integratedColRank F) Δ
/-- 以m.M为首项构造toSeedModel -/
def BinGauss.toSeedModel (m:BinGauss):GsModel BinIdx :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.primeDefectAxioms⟩
/-- 要求RepresentsFn含质量及zero -/
structure RepresentsFn (Q:PathP N → Prop) (J:ColFunct N) (M:FMS.{0} ℚ) (F:PathP N → M.F):Prop where
  mass:M.mass = 1
  zero:F PathP.zero = 0
  deg: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ), s.IsAdmissible Q → integratedColRank F s = J s
/-- 用条件集定义sub65 -/
def sub65 {K:Type} [Field K] {M:FMS.{u} K} (Q:PathP N → Prop) (F:PathP N → M.F):Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
/-- 取sub62为(F p.1.1).step p.2 -/
def sub62 {K:Type} [Field K] {M:FMS.{u} K} (Q:PathP N → Prop) (F:PathP N → M.F)
    (p:{x // Q x} × ℝ):M.Sub Unit := (F p.1.1).step p.2
end APF
end
end

/- P.M04108 -/
section
open scoped NNReal
noncomputable section
namespace APF.SkelPar
open RMA FromSupSum
universe u
variable {K:Type} [Field K] {M:FMS.{u} K} {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v:Matrix ρ κ ℤ} {𝒲 matrixSub_16: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)}
/-- 双向比较，将jd化为和 -/
theorem card46 (hm:M.mass = 1) (hvAux:GsReal v) (h:M.Indep 𝒲 matrixSub_16) (c:SMS.ClA 𝒲)
    (c':SMS.ClA matrixSub_16) {y:κ → M.F} {z:M.F} (hy: ∀ i a, (y i).step a ∈ 𝒲 Unit) (hz: ∀ a, z.step a ∈ matrixSub_16 Unit)
    (β:κ → ℝ):jd v (fun i => (APF.RMA.box (y i) z)) β = jd v y β+Fintype.card ρ*z.mom1 := by
  refine le_antisymm (by simpa only [boxMidEqL z] using cardBd27 hm hvAux z y β) ?_
  rw [stepEq2 hm hvAux, stepEq2 hm hvAux, ← VolumeLeInf.card29, ← L2F.addE]
  refine L2F.mesAeLe (L2F.stepBd5 fun a b => ?_)
  rw [step14, step14, FMS.stepE9, sms5, ← h.sms22 c c' _ (fun i => hy i _) (hz b),
    ← sms5]
  refine monotone11 v fun i => ?_
  rw [add_sub_right_comm]
  exact L2F.stepBd3 _ _ _ _
end APF.SkelPar
end
end

/- P.M78255 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
variable {N:Type} [CoordAlph N] [DecidableEq N]
/-- 环化简得w=(APF.RMA.box x y) -/
theorem RMA.wId8 {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {w x y:X}
    (h₁:dist w ((2:ℝ≥0) • x) = dist x y) (h₂:dist w ((2:ℝ≥0) • y) = dist x y):w = (APF.RMA.box x y) := by
  have mulReal:(1/2:ℝ)*dist ((2:ℝ≥0) • x) ((2:ℝ≥0) • y) = dist x y := by
    rw [RMA.distE, NNReal.coe_ofNat]
    ring
  rw [box, mid, RMA.isoClEq _ _ _ (by norm_num)]
  exact pId (by norm_num) (by rw [mulReal, dist_comm, h₁]) (by rw [h₂, ← mulReal]; norm_num)
/-- 验证和满足cPair -/
theorem HasGsLaw.algMapHom {K:Type} [Field K] {M:FMS.{u} K} (hm:M.mass = 1) {Q:PathP N → Prop}
    (hQ:PlusIffMoveAdd Q) {F:PathP N → M.F} (h:HasGsLaw Q F) :
    F PathP.zero = 0 ∧ (∀ x, Q x → (F x).mom1 = 0 ∧ radius (F x) = x.norm ∧
      (∀ b, FMS.rank ((F x).step b) = gsReal x.norm b) ∧
      ∀ ξ:ℝ≥0, ξ ≠ 0 → F (x.dilate ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → PathP.OnChain I x x' →
      cPair (F x) (F x') = PathP.entProfilePair I x x' ∧ dist (F x) (F x') = PathP.entropyDist I x x' ∧
      ∀ ϑ, integratedColRank F (FCS.twoTest x x' ϑ) = ϑ+gsPosPart (PathP.entropyDist I x x') ϑ := by
  refine ⟨SkelPar.valEqZero25 h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨SkelPar.lowE h hx hx' hc, SkelPar.dist11 h hx hx' hc, SkelPar.valBdE22 h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨SkelPar.addEqRange h hx hI, SkelPar.amEqSupp h hx hI, SkelPar.stepEqNorm h hx hI, fun _ => SkelPar.evalIffEqRoots h hQ hx⟩
/-- 推出(x.lift ϱ I).IsNonnegativeFil -/
private theorem lift23 {I:Finset N} {x:PathP N} (hx:x.IsNonnegativeFil) (h:x.IsFilOn I) {ϱ:ℝ} (hLamBd3:0 ≤ ϱ) :
    (x.lift ϱ I).IsNonnegativeFil :=
  ⟨⟨I, h.lift hLamBd3⟩, fun t ht => by
    rw [PathP.lift, ite_eq_left ht, PathP.restrict, hx.2 _ (by linarith), bot_sup_eq, RenamingLeBotIff.valEqBot]⟩
/-- 把m.F化为APF.RMA.box -/
theorem GsModel.liftEqBd (m:GsModel N) {I:Finset N} {x:PathP N} (hx:x.IsNonnegativeFil) (h:x.IsFilOn I) (ϱ:ℝ≥0) :
    m.F (x.lift ϱ I) = (APF.RMA.box (ϱ • m.F (PathP.F (coordPart I))) (m.F x)) := by
  have below := (h.liftValBd ϱ.2 le_rfl).1
  have top := (h.liftValBd le_rfl le_rfl).2.1
  rw [h.valEqZero] at below top
  exact SkelPar.boxBdEq m.normal (lift23 hx h ϱ.2) hx (PathP.iteEqLeftEvalIff (I := I) le_rfl) below
    (h.liftValBd ϱ.2 le_rfl).2.1 top fun u hu => PathP.valBd12 h hu ϱ.2
/-- 构造RepresentsFn所需见证 -/
theorem GsModel.rep (m:GsModel N):RepresentsFn PathP.IsNonnegativeFil (integratedColRank m.F) m.M m.F :=
  ⟨m.mass, (HasGsLaw.algMapHom m.mass leTopMap m.normal).1, fun _ _ => rfl⟩
/-- 由同余性证明move31 -/
private theorem GsModel.move31 (m:GsModel N) {ρ κ:Type} [Fintype ρ] [Fintype κ] (s:FCS N ρ κ)
    (g:Equiv.Perm (SampSpace N)) (hs: ∀ i, (s.x i).IsNonnegativeFil) (hg:IsRenaming g) :
    integratedColRank m.F (s.mapLabels (PathP.move g)) = integratedColRank m.F s := by
  rw [diteEqLeftFintypeGt, diteEqLeftFintypeGt]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact congrArg (· - _) (m.move s.v s.x (fun i => b-s.β i) g hs hg)
/-- 由addEqRange推得boxCardGt -/
private theorem GsModel.boxCardGt (m:GsModel N) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s:FCS N ρ κ) (I I':Finset N) (x':PathP N) (hs:s.IsAdmissible PathP.IsNonnegativeFil) (on:s.IsSuppOn I) (hx':x'.IsNonnegativeFil)
    (hcovA:x'.IsFilOn I') (hd:Disjoint I I'):integratedColRank m.F (s.mapLabels fun x => x.add x') = integratedColRank m.F s := by
  have box := SkelPar.card46 m.mass hs.2 (m.prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _)
    (y := fun i => m.F (s.x i)) (z := m.F x') (fun i a => .gen ⟨_, a, hs.1 i, on i, rfl⟩)
    (fun a => .gen ⟨_, a, hx', hcovA, rfl⟩) s.β
  rw [SkelPar.addEqRange m.normal hx' hcovA, mul_zero, add_zero] at box
  rw [diteEqLeftFintypeGt, diteEqLeftFintypeGt, ← box]
  simp only [FCS.mapLabels, fun i => m.add I I' _ _ (hs.1 i) hx' (on i) hcovA hd]
/-- 由单调性验证ColumnAxioms -/
private theorem GsModel.bGt (m:GsModel N):ColumnAxioms PathP.IsNonnegativeFil (integratedColRank m.F) where
  add := add88 m.mass _ _
  diag x β hx := by
    rw [diteEqLeftFintypeGt]
    refine (matEqSum3 m.mass _ β).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (FCS.idSys x β).x j = x j from rfl, SkelPar.addEqRange m.normal (hx j) (hx j).1.choose_spec, zero_add]
  mono := cardMatLe m.mass _ _
  triangular := addAddLe m.mass _ _
  move s g hs := m.move31 s g hs.1
  context := m.boxCardGt
  raise := addEqCard2 m.mass _ _
/-- 由同余性验证GsAxioms -/
theorem GsModel.unifIffRoot (m:GsModel N):GsAxioms PathP.IsNonnegativeFil (integratedColRank m.F) m.Δ where
  colFun := m.bGt
  primeDefectAxioms := m.primeDefectAxioms
  unit s i q hq _ _ := intForallEq2 m.F s i q hq
  scale s ξ hξ hs := by
    lift ξ to ℝ≥0 using hξ.le
    have smul: ∀ i, m.F ((s.x i).dilate ξ) = ξ • m.F (s.x i) := fun i =>
      SkelPar.evalIffEqRoots m.normal leTopMap (hs.1 i) (NNReal.coe_pos.1 hξ).ne'
    rw [diteEqLeftFintypeGt, diteEqLeftFintypeGt, ← mul317 m.mass hs.2]
    simp only [FCS.evalIff, smul]
  convex s hs := (convexUniv m.mass hs.2 fun i => m.F (s.x i)).congr fun β _ => (diteEqLeftFintypeGt m.F (s.withShifts β)).symm
  pair _ _ _ ϑ hx hx' hc := SkelPar.valBdE22 m.normal m.mass hx hx' hc ϑ
/-- 选sh使和式不超J' β -/
theorem sumBd28 {I:Type*} (l:Filter I) [l.NeBot] {ρ κ:Type} [Fintype ρ] [Fintype κ]
    (v:Matrix ρ κ ℤ) (β₀:κ → ℝ) (J:I → (κ → ℝ) → ℝ) (J':(κ → ℝ) → ℝ) (d:I → ℝ) (d':ℝ)
    (hJA: ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd:Tendsto d l (𝓝 d'))
    (h: ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k*(β k-β₀ k) ≤ J i β) ∧ IsRowAllocation v sh w ∧
      d i ≤ logEntropy v w+ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k*(β k-β₀ k) ≤ J' β) ∧ IsRowAllocation v sh w ∧ d' ≤ logEntropy v w := by
  refine SkelPar.sumBd52 (l := l ×ˢ 𝓝[>] (0:ℝ)) (J := fun p => J p.1) (d := fun p => d p.1)
    (e := Prod.snd) (fun β => (hJA β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually self_mem_nhdsWithin] with p hp hε using hp _ hε
/-- 选取C控制对数熵 -/
theorem matLeLam {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) :
    ∃ C:ℝ, ∀ sh w, IsRowAllocation v sh w → logEntropy v w ≤ C :=
  let ⟨C, hC⟩ := SkelPar.isCptExpId.bddAbove_image (SkelPar.cont14 v).continuousOn
  ⟨C, fun _ w h => hC ⟨w, SkelPar.subIff14 h, rfl⟩⟩
/-- 用Real.log 2控制对数熵 -/
theorem logBd219 {sh:Bool → ℝ} {w:Matrix Unit Bool ℝ} (h:IsRowAllocation (fun _ _ => 1) sh w) :
    logEntropy (fun (_:Unit) (_:Bool) => 1) w ≤ Real.log 2 := by
  have row:w () false = 1-w () true := by linarith [h.row (), Fintype.sum_bool (w ())]
  simpa [logEntropy, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)
omit [DecidableEq N] in
/-- 用外延性得∑j,s.β (c j)≤f s -/
theorem ColumnAxioms.sumBd24 {Q:PathP N → Prop} {f:ColFunct N} (h:ColumnAxioms Q f) {ρ κ:Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ) (c:ρ → κ) (hs:s.IsAdmissible Q)
    (hc: ∀ j j', s.v j' (c j) = if j' = j then 1 else 0): ∑ j, s.β (c j) ≤ f s := by
  classical
  rw [← h.diag (fun j => s.x (c j)) _ fun j => hs.1 _]
  refine h.mono s _ 1 1 (.of fun i j => if i = c j then 1 else 0) hs
    ⟨fun j => hs.1 _, fun j => ⟨j, fun _ => rfl⟩⟩ (one_mul _) (one_mul _) ?_ fun i j hq => ?_
  · ext j' j
    simp [FCS.idSys, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl:i = c j := by simpa using hq
    exact ⟨rfl, le_rfl⟩
end APF
end
end

/- P.M24896 -/
section
open Finset
namespace APF.DCB
noncomputable section
/-- 取mat7为ℕ→₀ ℤ -/
abbrev mat7 := ℕ →₀ ℤ
/-- 定义sm3 -/
abbrev sm3 := AddMonoidAlgebra ℤ mat7
/-- 取单点支撑的代数元 -/
def mono (i:ℕ) (p:SignType × ℤ):sm3 := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1:ℤ)
/-- 取单点支撑的代数元 -/
def normEqCastGt (e:mat7):sm3 := AddMonoidAlgebra.single e 1
/-- 用和定义suppLeUniv -/
def suppLeUniv (e:mat7):ℤ := e.sum fun _ a => a
/-- 用和定义lengthA -/
def lengthA (e:mat7):ℕ := e.sum fun _ a => a.natAbs
/-- 用积定义idealEqLog -/
def idealEqLog (D:ℕ) (w:sm3):ℝ := w.coeff.sum fun e a => |(a:ℝ)| * 2^((lengthA e:ℝ)/D)
/-- 要求lo≤j<hi -/
def CoeffSupp (lo hi:ℕ) (w:sm3):Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi
open Classical in
/-- 用积定义coeffSum -/
def coeffSum (P:mat7 → Prop) (w:sm3):ℚ := w.coeff.sum fun e a => if P e then a*(2:ℚ)^(-suppLeUniv e) else 0
/-- 由coeffSum构造ev -/
def ev (w:sm3):ℚ := coeffSum (fun _ => True) w
/-- 要求0<∑k∈range (j+1),e k≤H j -/
def RangeSm (H:ℕ → ℕ) (i:ℕ) (e:mat7):Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j+1), e k ∧ ∑ k ∈ range (j+1), e k ≤ H j
/-- 由coeffSum构造comapBd -/
def comapBd (H:ℕ → ℕ) (i:ℕ) (w:sm3):ℚ := coeffSum (RangeSm H i) w
/-- 要求存在z控制绝对值 -/
def CoreH (ε a b:ℚ):Prop := ∃ z:ℤ, |a-b-z| ≤ ε
/-- 要求核对coeffSum的等式 -/
def MatFinsupp (i:ℕ) (g' g:sm3):Prop :=
  ∀ P:mat7 → Prop, (∀ e h, P (e+Finsupp.single i h) ↔ P e) → ∀ L, coeffSum P (L*g') = coeffSum P (L*g)
/-- 要求存在z使q=2^k*z -/
def AMAlg2 (k:ℤ) (q:ℚ):Prop := ∃ z:ℤ, q = 2^k*z
/-- AMAlgD含e及b -/
structure AMAlgD where
  e:ℕ
  b:ℕ
  ζ:ℕ
  m:ℕ
/-- 取amAlg为Option Bool -/
abbrev amAlg := Option Bool
open Classical in
/-- 要求组合epA与和等条件 -/
structure ConstSaturation (D i:ℕ) (p:AMAlgD) (I:Prop) (g:amAlg → sm3):Prop where
  epA: ∀ s, CoeffSupp i (i+1) (g s)
  sum: ∑ s, ev (g s) = if I then 1 else 0
  small: |ev (g (some false))| ≤ 1/2^p.e
  pole:AMAlg2 (-p.b) (ev (g (some false)))
  div:AMAlg2 p.ζ (ev (g (some true)))
  norm: ∀ s, idealEqLog D (g s) ≤ 2^p.m
/-- Frame含H及D -/
structure Frame where
  H:ℕ → ℕ
  D:ℕ
  s:ℕ
  Δ:ℕ
  valuePos_26:0 < D
/-- 要求frameA.H j=h -/
def Frame.Flat (frameA:Frame) (i i' h:ℕ):Prop :=
  1 ≤ i ∧ frameA.H (i-1) ≤ h ∧ ∀ j, i ≤ j → j < i' → frameA.H j = h
/-- 整数运算得frameA.Flat j j' h -/
lemma Frame.Flat.midFldGt {frameA:Frame} {i i' h j j':ℕ} (H:frameA.Flat i i' h) (h1:i ≤ j) (h2:j ≤ i') (h3:j' ≤ i') :
    frameA.Flat j j' h := by
  obtain ⟨a, b, c⟩ := H
  refine ⟨by omega, ?_, fun k p q => c k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | l
  exacts [b, (c _ (by omega) (by omega)).le]
/-- 张量赋值中h对和的封闭性 -/
def AMAlgD.SignVec (p:AMAlgD) (h u σ:ℕ):Prop := h+2*u ≤ p.e*σ ∧ h+p.b*u ≤ p.ζ*σ
/-- 要求存在M满足有界条件 -/
def idealPS6 {X Y:Type} (n:ℝ) (T:X → Y → sm3):Prop :=
  ∃ (M:Type) (_:Fintype M) (A:M → X → sm3) (B:M → Y → sm3), (Fintype.card M:ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x*B m y
end
end APF.DCB
end
