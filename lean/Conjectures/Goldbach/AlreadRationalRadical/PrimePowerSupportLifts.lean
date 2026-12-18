import Conjectures.Goldbach.AlreadRationalRadical.TranslationMassBounds
import Conjectures.Goldbach.AlreadRationalRadical.RadicalPolynomialLifts

/-! 从单个坐标的取值出发，研究乘以素数幂次单项式如何改变支撑所对应的子模。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M87571 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.DependsRenaming
open APF APF.Ultralimits RMA
/-- 选取有限集使q i N -/
private theorem exSupMono {ι:Type} (W:Finset ι) (q:ι → Finset MAI → Prop)
    (mono: ∀ i J J', J ⊆ J' → q i J → q i J') (h: ∀ i ∈ W, ∃ J, q i J) :
    ∃ N:Finset MAI, ∀ i ∈ W, q i N := by
  classical
  choose! J hJA using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (hJA i hi)⟩
/-- 推出X≤Real.sqrt 2*r+δ -/
private theorem xLeSqrt7 {X r D δ:ℝ} (hX:0 ≤ X) (hr:0 ≤ r) (hδ:0 ≤ δ)
    (hX2:X^2 = 4*r^2-D^2) (hD:Real.sqrt 2*r-δ ≤ D) :
    X ≤ Real.sqrt 2*r+δ := by
  have hs:Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0:0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1:1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 ?_
  rcases le_total δ (Real.sqrt 2*r) with hc | hc
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hc) hD 2, mul_nonneg (mul_nonneg hs0 hr) hδ]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr, sq_nonneg D]
/-- 线性组合，把幂化为差 -/
private theorem powEqDist2 {A:AGG} (g:sgEquiv) (y:A.M.F) :
    radius (APF.RMA.box y (g • y)).negShift^2 = 4*radius y.negShift^2-dist y (g • y)^2 := by
  have hENNRealGt:APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have sqrtLog_7:radius (g • y).negShift = radius y.negShift := CastSeparable.isoEqEq3 g y
  have spanUniv_33:(g • y).mom1 = y.mom1 := GsGeo.sgMatEq A.toGsGeo g y
  have prodMulDistribHprod := RMA.powEqMat y.negShift (g • y).negShift
  have hdist := RMA.intIoi y.negShift (g • y).negShift
  have hctr:dist y (g • y)^2 = dist y.negShift (g • y).negShift^2 := by
    rw [L2F.distE12 hENNRealGt y (g • y), spanUniv_33]
    ring
  rw [← ExpBd.NegRev.addNegRevEq2]
  rw [sqrtLog_7] at prodMulDistribHprod hdist
  linarith
/-- 选取g满足radius -/
theorem sgEquiv16 (hR:SADifferentiable.DistM):RootCard := by
  classical
  obtain ⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, transfer4, -⟩ := hR
  intro A d n S I y e m finrankLog_3 ⟨B₁, hB₁, valuationAlgebraMap_5⟩ he hAddLeFoldl
  have hSmEqBy5: ∀ g:sgEquiv, S.NumHt3 (g • y) := fun g => by
    obtain ⟨onePtD, hInt, hD⟩ := finrankLog_3
    obtain ⟨h₁, h₂, h₃⟩ := transfer4 d y S.dimCond g onePtD hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have htrAux:0 ≤ S.dim2 := Real.sqrt_nonneg _
  have hred (P:Nat.Primes) (k:sgEquiv):A.reduceFil P (k • y) = k • A.reduceFil P y := A.res5 P k y
  have hcard (B B':Finset Nat.Primes) (h:(B.card:ℝ) ≤ m) (h':(B'.card:ℝ) ≤ S.rootAck2) :
      ((B ∪ B').card:ℝ) ≤ m+S.rootAck2 := by
    have:((B ∪ B').card:ℝ) ≤ B.card+B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := exSupMono S.idealNeZero (fun P J => P ∉ B₁ → ∃ (Γ:Type) (E:MSS → Γ)
      (w:(A.res P).M.F), DependsOn E ((I ∪ J:Finset MAI):Set MAI) ∧
        Indep E (ResGeo.smSz I) ∧ (∀ h:sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e)
    (fun P J J' hJA hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right hJA)), hw⟩)
    (fun P hP => by
      by_cases logHt8:P ∈ B₁
      · exact ⟨∅, fun h => (h logHt8).elim⟩
      obtain ⟨Γ, E, w, overIndep_2, hfix, hdist⟩ := valuationAlgebraMap_5 P hP logHt8
      obtain ⟨J, hJA⟩ := overIndep_2.1
      exact ⟨J, fun _ => ⟨Γ, E, w, hJA.mono (Finset.coe_subset.2 Finset.subset_union_right), overIndep_2,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK:I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint K I
  have hKK':Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have hDisjointEqDisjointUnionRight:Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have hSmDepends {Γ:Type} {E:MSS → Γ} (hE:DependsOn E ((I ∪ N₀:Finset MAI):Set MAI))
      (overIndep_2:Indep E (ResGeo.smSz I)) :=
    disjointRight2 E I K K' g hDisjointEqDisjointUnionRight hKK' (by rwa [hIK]) hEx overIndep_2
  obtain ⟨g', N', hNN', hfarAux, homMove⟩ := subMass2 y finrankLog_3.1 (I ∪ N₀)
  obtain ⟨B₃, hEncardLePow, h₃⟩ := hT S y (g' • y) finrankLog_3 (hSmEqBy5 g')
  obtain ⟨P, hPW, logHt8⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.idealNeZero) <|
      by
    have:((B₁ ∪ B₃).card:ℝ) < S.idealNeZero.card := by
      linarith [hcard B₁ B₃ hB₁ hEncardLePow, (Nat.cast_nonneg _:(0:ℝ) ≤ B₃.card).trans hEncardLePow]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at logHt8
  obtain ⟨Γ, E, w, primes23, overIndep_2, hfix, hdist⟩ := hN₀ P hPW logHt8.1
  obtain ⟨-, -, hHKK_2, -⟩ := h₃ P hPW logHt8.2
  rw [hred P g'] at hHKK_2
  have heq := lawLoc E w g g' hfix (hSmDepends primes23 overIndep_2).1
    (ResGeo.indepA (homMove E primes23) primes23 hNN'.symm)
  have hlip:dist (A.reduceFil P y) (g • A.reduceFil P y) ≤ dist y (g • y) := by
    simpa [hred] using (A.distBd3 P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.reduceFil P y) (g • A.reduceFil P y) (g • w)
  have a₂ := dist_triangle4 (A.reduceFil P y) w (g' • w) (g' • A.reduceFil P y)
  have b₁ := dist_smul g (A.reduceFil P y) w
  have b₂ := dist_smul g' w (A.reduceFil P y)
  have b₃ := dist_comm w (A.reduceFil P y)
  have hAlgMap15:Real.sqrt 2*radius y.negShift ≤ dist y (g' • y) := by
    have h₀:0 ≤ Real.sqrt 2*radius y.negShift := mul_nonneg (Real.sqrt_nonneg _) (RMA.valNN _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [hfarAux, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm:radius (APF.RMA.box y (g • y)).negShift ≤ Real.sqrt 2*radius y.negShift+(4*e+S.dim2) :=
    xLeSqrt7 (RMA.valNN _) (RMA.valNN _) (by linarith)
      (powEqDist2 g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) finrankLog_3 (hSmEqBy5 g)
  refine ⟨g, ⟨K ∪ K', hDisjointEqDisjointUnionRight, (ResGeo.EquivPermH.renaming hEx).1⟩, hnorm, B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂,
    fun Q hQ hQLeB => ?_⟩
  rw [Finset.mem_union, not_or] at hQLeB
  obtain ⟨Γ, E, w, primes23, overIndep_2, hfix, hdist⟩ := hN₀ Q hQ hQLeB.1
  obtain ⟨-, prodMulDistribHprod, -, -⟩ := h₂ Q hQ hQLeB.2
  rw [hred Q g] at prodMulDistribHprod
  refine ⟨Γ × Γ, ResGeo.pairV (moveVar g E) E, (APF.RMA.box w (g • w)), (hSmDepends primes23 overIndep_2).2, fun h hh => ?_, ?_⟩
  · have hgEAux:moveVar h (moveVar g E) = moveVar g E := congrArg (fun F ω => (F ω).1) hh
    have hw:h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have hEvalEqZero:h • g • w = g • w := by
      have hc := hfix (g⁻¹*h*g) <| by
        change moveVar g⁻¹ (moveVar h (moveVar g E)) = E
        rw [hgEAux]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (GsGeo.sgAbsEq2 (A.res Q) h w (g • w)).trans (congrArg₂ APF.RMA.box hw hEvalEqZero)
  · have := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
    have := dist_smul g (A.reduceFil Q y) w
    linarith [dist_triangle (A.reduceFil Q (APF.RMA.box y (g • y))) (APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y)) (APF.RMA.box w (g • w))]
end ExpBd.DependsRenaming
end
end

/- P.M81368 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.DependsRenaming
open APF APF.Ultralimits RMA
/-- 推出SmRes S I y e' m' -/
theorem expBd75:ExpBd28 := by
  intro _ _ _ S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP logHt8 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP logHt8
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩
/-- 构造SumH所需见证 -/
theorem logLtLtLe (hR:SADifferentiable.DistM):SumH := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ hBy2 j
  have c0:0 ≤ S.rootAck := S.rkRkPos2.nonneg
  have matA11:0 ≤ S.rootAck*(S.dimCond:ℝ)^2 := by positivity
  have htrAux:0 ≤ S.dim2 := Real.sqrt_nonneg _
  have hsq: √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1:1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have hLe_89: √2 ≤ 3/2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBd2 _ _ _
    simp only [pow_zero, one_mul] at hρ hMaxBd2
    have h1 := hΦ.le y ⟨xEqZero, ly.mono hρ, by linarith⟩
    have h2:0 ≤ a'*radius y.negShift := mul_nonneg ha' (valNN _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBd2 hsym he hm
    have hD0 := d.valNonneg4 xEqZero
    have hRBd:ρ ≤ S.dimCond := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algMap151:2^j*(2*ρ) ≤ S.dimCond := by rwa [← mul_assoc, ← pow_succ]
    have hpj:(1:ℝ) ≤ 2^j := one_le_pow₀ one_le_two
    rw [pow_succ] at hMaxBd2
    push_cast at hm ⊢
    have hjl:0 ≤ (j:ℝ)*S.rootAck2 := mul_nonneg (Nat.cast_nonneg j) hBy2
    have hDD:D+2*S.rootAck*(S.dimCond:ℝ)^2 ≤ S.ackCondition := by nlinarith
    have low:S.NumHt3 y := ⟨xEqZero, ly.mono hRBd, by linarith⟩
    obtain ⟨g, hoff, hnorm, hIsSymmEqMat⟩ := sgEquiv16 hR S I y e m low hsym he (by linarith)
    have fg:A.IsFinGenerated (g • y) := xEqZero.valStrictBd g
    have logAbs:BinFm.IntStep (g • y) S.dimCond := TransIsLtOne.mapTopBot (ly.mono hRBd) g
    have Dg:d.D (g • y) = d.D y := d.actAbsEq g xEqZero
    have hMono8:S.NumHt3 (g • y) := ⟨fg, logAbs, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hMono8
    have hi := hΦ.inv g y hoff low
    have mvP15:BinFm.IntStep (APF.RMA.box y (g • y)) (2*ρ) := by
      rw [two_mul]; exact ly.box (TransIsLtOne.mapTopBot ly g)
    have prodMulDistribHprod := TransIsLtOne.logBd70 d c0 S.rkRkPos2.box S.hOneLeDim xEqZero fg (ly.mono
        hRBd) logAbs
    have IH := ih (APF.RMA.box y (g • y)) (2*ρ) (2*D+2*S.rootAck*(S.dimCond:ℝ)^2) (2 *
        e+S.dim2)
      (m+S.rootAck2) (xEqZero.box fg) mvP15 (by linarith) algMap151 (by linarith) hIsSymmEqMat (by linarith)
      (by linarith)
    have hT:a / √2^(j+1) * √2 = a / √2^j := by
      rw [pow_succ]; field_simp
    have htle:a / √2^j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have ht0Aux:0 ≤ a / √2^j := by positivity
    set t := a / √2^j
    set T := a / √2^(j+1)
    set s := √2
    set Y := radius y.negShift
    set Z := radius (APF.RMA.box y (g • y)).negShift
    have hY:0 ≤ Y := valNN _
    have hPowEqLeTrans_3:2*T = t*s := by linear_combination s*hT-T*hsq
    have hc:0 ≤ 4*e+S.dim2 := by linarith
    have k2A:(t+2*a')*Z ≤ (t+2*a')*(s*Y+(4*e+S.dim2)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have k3:2*(T*Y) = t*(s*Y) := by linear_combination Y*hPowEqLeTrans_3
    have k4:a'*(s*Y) ≤ a'*(3/2*Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe_89 hY) ha'
    have k5:t*(4*e+S.dim2) ≤ a*(4*e+S.dim2) :=
        mul_le_mul_of_nonneg_right htle hc
    have frame7:0 ≤ (j:ℝ)*(a+2*a')*(e+S.dim2) := by positivity
    nlinarith
end ExpBd.DependsRenaming
end
end

/- P.M72799 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS
open APF.PPM.WittGeo (midCl srA eval3 SASupp SAEndCell MatZeroLocus BindD idealSpan fIff)
open APF.PPM.WittGeo.RestrictRight (emptyEqZero mul224 mulEqZero13
  fEqZero5 hneSuppLe submSubalgEnd commute9 finsuppWtE)
open APF.PPM.WCP (ProjH inrE psIdl wittVec2 finsuppWt affHt valLtOne2 Lift iteratedPreimage sm196 domDeg val)
section AlgebraMapCardCondition
variable {K:Type} [Field K] {N:FMS.{0} K} {B:Type}
/-- 将d β除以p^D -/
private def ar344 (p D:ℕ) (d:B → ℕ):B → ℕ := fun β => d β/p^D
/-- 将ar344值化为ar344 p D d+s -/
private theorem powEqAdd33 {p:ℕ} (hp:0 < p) (D:ℕ) (d s:B → ℕ) :
    ar344 p D (d+p^D • s) = ar344 p D d+s :=
  funext fun β => by
    simp only [ar344, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)
open Classical in
/-- 分类，将和写作G.degMinpoly值 -/
private theorem finsupp126 (p:ℕ) (G:SASupp N (B → ℕ)) (D:ℕ) (H:Set (B → ℕ)) :
    ((Finsupp.mapDomain (ar344 p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      G.degMinpoly (ar344 p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl
open Classical in
/-- 将sum值化为v a -/
private theorem sum554 {α M:Type} [AddCommMonoid M] (v:α →₀ M) (a:α) :
    (v.sum fun i f => if i ∈ ({a}:Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]
/-- 核对mapDomain与degMinpoly相等 -/
private theorem finsupp120 (p:ℕ) (G:SASupp N (B → ℕ)) (D:ℕ) (t:B → ℕ) :
    Finsupp.mapDomain (ar344 p D) G.π t = G.degMinpoly (ar344 p D ⁻¹' {t}) := by
  rw [← finsupp126]
  classical
  convert (sum554 _ t).symm
/-- 由π和t构造finsuppDom5 -/
private def finsuppDom5 (p:ℕ) (G:SASupp N (B → ℕ)) (D:ℕ):SASupp N (B → ℕ) where
  π := Finsupp.mapDomain (ar344 p D) G.π
  idem t := by rw [finsupp120, G.mulEqInter, Set.inter_self]
  suppE t t' h := by
    rw [finsupp120, finsupp120, G.mulEqInter, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      emptyEqZero]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total
/-- 把π化为G.degMinpoly -/
private theorem finsuppEq (p:ℕ) (G:SASupp N (B → ℕ)) (D:ℕ) (t:B → ℕ) :
    (finsuppDom5 p G D).π t = G.degMinpoly (ar344 p D ⁻¹' {t}) :=
  finsupp120 p G D t
/-- 将midFldGt写作G.midFldGt值 -/
private theorem subFinsuppEq (p:ℕ) (G:SASupp N (B → ℕ)) (D:ℕ) (H:Set (B → ℕ)) :
    (finsuppDom5 p G D).midFldGt H = G.midFldGt (ar344 p D ⁻¹' H) := by
  change Sub.sub3 ((finsuppDom5 p G D).degMinpoly H) ⊤ = Sub.sub3 (G.degMinpoly _) ⊤
  rw [← finsupp126]
  rfl
/-- 分类得S.sub3 (G.degMinpoly s)≤S -/
private theorem sBound_13P15 {ι:Type} {G:SASupp N ι} {S:N.Sub Unit} (h:G.IsLocalIdeal S)
    (s:Set ι):S.sub3 (G.degMinpoly s) ≤ S := by
  classical
  unfold SASupp.degMinpoly Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.sub3 f ≤ S)
    (fun f g hf hg => (Sub.addBd11 f g S).trans (sup_le hf hg))
    ((Sub.botE S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (Sub.botE S).trans_le bot_le
/-- 由sBound_13P15推得sBd23 -/
private theorem sBd23 {p D:ℕ} {G:SASupp N (B → ℕ)} {S:N.Sub Unit} (h:G.IsLocalIdeal S) :
    (finsuppDom5 p G D).IsLocalIdeal S :=
  fun t => by rw [finsuppEq]; exact sBound_13P15 h _
/-- 化简证f保持乘法 -/
private theorem mulEqAdd176 {p:ℕ} (hp:0 < p) {G:SASupp N (B → ℕ)} {D:ℕ} {f:N.toSMS.saEnd}
    {s:B → ℕ} (h: ∀ d, f*G.π d = G.π (d+p^D • s)*f) (t:B → ℕ) :
    f*(finsuppDom5 p G D).π t = (finsuppDom5 p G D).π (t+s)*f := by
  rw [finsuppEq, finsuppEq]
  set A := ar344 p D ⁻¹' {t}
  have mem: ∀ d, d+p^D • s ∈ ar344 p D ⁻¹' {t+s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, powEqAdd33 hp]
    exact add_left_inj s
  have split:G.degMinpoly A+G.degMinpoly Aᶜ = 1 := by
    rw [← G.unionEqAdd disjoint_compl_right, Set.union_compl_self, G.univEqOne2]
  calc f*G.degMinpoly A = G.degMinpoly (ar344 p D ⁻¹' {t+s})*f*G.degMinpoly A :=
        (mul224 G h fun d hd => (mem d).2 hd).symm
    _ = G.degMinpoly (ar344 p D ⁻¹' {t+s})*f*(G.degMinpoly A+G.degMinpoly Aᶜ) := by
        rw [mul_add, mulEqZero13 (s := Aᶜ) G h
          fun d (hd:d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end AlgebraMapCardCondition
section Action
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Finite ι] [DecidableEq ι] {dep:ι → ℕ}
omit [Finite ι] [DecidableEq ι] in
/-- 线性组合证comapA的上下界 -/
private theorem comapBd11 (D:ℕ) (d:inrE dep → ℕ) (β:inrE dep) :
    elimInrDep5 p (ar344 p D d) β ≤ PPM.WittGeo.comapA p (fIff dep) D d β ∧
      PPM.WittGeo.comapA p (fIff dep) D d β ≤ elimInrDep5 p (ar344 p D d) β+1 := by
  have hp:0 < p := (Fact.out:p.Prime).pos
  have hq:(0:ℝ) < (p:ℝ)^D := pow_pos (Nat.cast_pos.2 hp) D
  have hk:(1:ℝ) ≤ (p:ℝ)^β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have hk0Aux:(0:ℝ) < (p:ℝ)^β.1.2 := by linarith
  have e:PPM.WittGeo.comapA p (fIff dep) D d β = d β/(p:ℝ)^D/(p:ℝ)^β.1.2 := by
    rw [PPM.WittGeo.comapA, div_div, ← pow_add]
  have lo:((d β/p^D:ℕ):ℝ) ≤ d β/(p:ℝ)^D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p^D)
  have up:d β ≤ (d β/p^D+1)*p^D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi:(d β:ℝ)/(p:ℝ)^D ≤ (d β/p^D:ℕ)+1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one:1/(p:ℝ)^β.1.2 ≤ 1 := (div_le_one hk0Aux).2 hk
  simp only [elimInrDep5, ar344]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo hk0Aux.le, ?_⟩
  calc (d β:ℝ)/(p:ℝ)^D/(p:ℝ)^β.1.2
        ≤ (((d β/p^D:ℕ):ℝ)+1)/(p:ℝ)^β.1.2 :=
        div_le_div_of_nonneg_right hi hk0Aux.le
    _ = ((d β/p^D:ℕ):ℝ)/(p:ℝ)^β.1.2+1/(p:ℝ)^β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith
omit [Finite ι] [DecidableEq ι] in
/-- 用r+1控制两项之差 -/
private theorem comapAbsLe {D:ℕ} {d:inrE dep → ℕ} {β:inrE dep} {y r:ℝ}
    (h: |y-PPM.WittGeo.comapA p (fIff dep) D d β| ≤ r) :
    |y-elimInrDep5 p (ar344 p D d) β| ≤ r+1 := by
  obtain ⟨h₁, h₂⟩ := comapBd11 (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]
omit [Finite ι] [DecidableEq ι] in
/-- 用和控制comapA -/
private theorem comapBd7 {D:ℕ} {d w:inrE dep → ℕ} {β:inrE dep}
    (hw:w β ≤ 2*p^(D+β.1.2)) :
    PPM.WittGeo.comapA p (fIff dep) D (d+w) β ≤
      PPM.WittGeo.comapA p (fIff dep) D d β+2 := by
  have hq:(0:ℝ) < (p:ℝ)^(D+β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) _
  have h:(w β:ℝ)/(p:ℝ)^(D+β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e:PPM.WittGeo.comapA p (fIff dep) D (d+w) β =
      PPM.WittGeo.comapA p (fIff dep) D d β+(w β:ℝ)/(p:ℝ)^(D+β.1.2) := by
    simp only [PPM.WittGeo.comapA, Pi.add_apply, Nat.cast_add, add_div]
  linarith
omit [DecidableEq ι] in
/-- 验证条件集满足MeasurableSet -/
private theorem measurableSetBoundP15 (P:BindD) (a:inrE dep → ℝ) (r:ℝ) :
    MeasurableSet {ω:srA (inrE dep) | ∀ β, |P.y ω β-a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp P.msSr).sub_const _).abs) measurable_const
variable {N:FMS.{0} (midCl p)}
omit [Finite ι] in
/-- iteratedPreimage的上界 -/
private theorem iteratedBd4 {E:Type} [Ring E] [Algebra (midCl p) E] {C:inrE dep → ℕ}
    {t:ProjH C →₀ E} {Q Q':(inrE dep → ℕ) → Prop} (h: ∀ w, Q w → Q' w) :
    iteratedPreimage p (midCl p) t Q ≤ iteratedPreimage p (midCl p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩
omit [Finite ι] in
/-- 归纳证核对f*a.G.π d与积相等 -/
private theorem mulEqPow57 (a:SAEndCell N (fIff dep)) {D:ℕ} {s:ProjH dep} {f:N.toSMS.saEnd}
    (h:f ∈ sm196 p (midCl p) D a.T s) (d:inrE dep → ℕ) :
    f*a.G.π d = a.G.π (d+p^D • ⇑s)*f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show domDeg p I = p^D • (s:inrE dep → ℕ) from funext hI]
    exact a.hMulEqAdd_2 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
omit [Finite ι] in
/-- 用a.G.midFldGt控制sub3 -/
private theorem addBd496 (a:SAEndCell N (fIff dep)) {Q:(inrE dep → ℕ) → Prop}
    {f:N.toSMS.saEnd} (h:f ∈ iteratedPreimage p (midCl p) a.T Q) (H:Set (inrE dep → ℕ)) :
    (a.G.midFldGt H).sub3 f ≤ a.G.midFldGt {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d'+w} := by
  refine (Submodule.span_le (p := submSubalgEnd _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact hneSuppLe _ (a.hMulEqAdd_2 I) fun d hd => ⟨d, hd, _, hI, rfl⟩
omit [Finite ι] in
/-- 改写得f=0 -/
private theorem fEqZero45 (a:SAEndCell N (fIff dep)) {Q:(inrE dep → ℕ) → Prop}
    (hQ: ∀ d w, Q w → a.G.π (d+w) = 0) {f:N.toSMS.saEnd} (h:f ∈ iteratedPreimage p (midCl p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (midCl p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (midCl p)).2
    (fEqZero5 a.G fun d => by rw [a.hMulEqAdd_2, hQ d _ hI, zero_mul])
variable {Ω:FMS.{0} (midCl p)} {κ:ℝ} {X:MatZeroLocus p Ω (fIff dep) κ} {P:BindD} {D:ℕ} {η:ℝ}
/-- 反证得g.a.T I=0 -/
private theorem valEqZero1266 (g:ComapDep X P D η) (hp:P.R+P.Δ+2 < p)
    (I:ProjH (APF.PPM.WittGeo.elimInrDep (fIff dep))) (β:inrE dep)
    (hI:p^(D+β.1.2+1) ≤ domDeg p I β) :
    g.a.T I = 0 := by
  have hp0:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  refine fEqZero5 g.a.G fun d => ?_
  have zero:g.a.G.π (d+domDeg p I) = 0 := by
    by_contra hNeA
    have top := g.L.top _ hNeA β
    have low:(p:ℝ)^(D+β.1.2+1) ≤ ((d+domDeg p I) β:ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [PPM.WittGeo.comapA, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [g.a.hMulEqAdd_2, zero, zero_mul]
/-- 反证得f=0 -/
private theorem fEqZero50 (g:ComapDep X P D η)
    (hp:Fintype.card (inrE dep)*(P.R+P.Δ+2) < p) {f:g.N.toSMS.saEnd}
    (h:f ∈ iteratedPreimage p (midCl p) g.a.T fun w => (p:ℝ) ≤ ∑ β, (w β:ℝ)/(p:ℝ)^(D+β.1.2)) :
    f = 0 := by
  refine fEqZero45 g.a (fun d w hw => ?_) h
  by_contra hNeA
  have up: ∑ β, PPM.WittGeo.comapA p (fIff dep) D (d+w) β ≤
      Fintype.card (inrE dep)*(P.R+P.Δ+2) := by
    calc ∑ β, PPM.WittGeo.comapA p (fIff dep) D (d+w) β ≤ ∑ _β:inrE dep, (P.R+P.Δ+2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ hNeA β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low: ∑ β, (w β:ℝ)/(p:ℝ)^(D+β.1.2) ≤
      ∑ β, PPM.WittGeo.comapA p (fIff dep) D (d+w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith
/-- 用提升定义liftMonoA -/
private def liftMonoA (g:ComapDep X P D η) :
    LiftDep X P η (finsuppDom5 p g.a.G D) (elimInrDep5 p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  hLiftE := g.L.hLiftE
  length := g.L.length
  smE S h := sBd23 (g.L.smE S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(comapBd11 (p := p) D d β).1]
  le_lift t := by
    rw [subFinsuppEq]
    refine g.a.G.coordLeZero fun d hd => (g.L.le_lift d).trans (g.L.mono (X.C.cellBd
      (P.msSetSr2.inter (measurableSetBoundP15 P _ _))
      (P.msSetSr2.inter (measurableSetBoundP15 P _ _)) (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e:ar344 p D d = t := hd
    rw [← e]
    linarith [comapAbsLe (p := p) (hy β)]
  lift_le E hE := by
    rw [subFinsuppEq]
    refine (g.L.lift_le E hE).trans (g.a.G.sSubLe fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [comapAbsLe (p := p) (hy β)]
/-- 用提升控制sub3 -/
private theorem idealLeLift2 (g:ComapDep X P D η) (z:inrE dep → ℤ) (T:Finset (inrE dep))
    {J:g.N.toSMS.saEnd}
    (hJA:J ∈ iteratedPreimage p (midCl p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2*p^(D+β.1.2))
    (t:inrE dep → ℕ) (c:ℝ) (hc:c ≤ ∑ β ∈ T, (P.A+P.Δ-6-elimInrDep5 p t β)) :
    ((finsuppDom5 p g.a.G D).midFldGt {t}).sub3 (idealSpan g.a.T (wittVec2 p (midCl p) z)*J) ≤
      g.L.lift (X.Y z (eval3 T) 0 c) := by
  rw [subFinsuppEq, Sub.mul15]
  refine ((Sub.galConnectionSub _).monotone_l (addBd496 g.a hJA _)).trans
    (g.a.G.sBd3 fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d+w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e:ar344 p D d = t := hd
  have h₁ := comapBd7 (p := p) (d := d) (hw β hβ)
  have h₂ := (comapBd11 (p := p) D d β).2
  rw [← e]
  linarith
/-- 将权重展开为有限和 -/
private theorem finsuppEqInl {C:Type} (w:C → ℝ) (a:C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ:ℝ)*w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
/-- 由weight_apply推得suppEqPow2 -/
private theorem suppEqPow2 {β:inrE dep} {s:ProjH dep}
    (hdegAux: ∀ l, finsuppWt p (valLtOne2 {l}) s = finsuppWt p (valLtOne2 {l}) (Finsupp.single β 1))
    (affineHeightFinsupp:affHt p (Finsupp.single β 1) < affHt p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ finsuppWt p 1 s = 1/(p:ℝ)^β.1.2 := by
  have hp:(1:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).one_lt
  have pos: ∀ k:ℕ, (0:ℝ) < (p:ℝ)^k := fun k => pow_pos (by linarith) k
  have single: ∀ w:inrE dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind: ∀ (l l':ι), 0 ≤ valLtOne2 {l} l' := fun l l' => by
    simp only [valLtOne2]; split_ifs <;> norm_num
  have deg: ∀ l, ∑ γ ∈ s.support, (s γ:ℝ)*(valLtOne2 {l} γ.1.1/(p:ℝ)^γ.1.2) =
      valLtOne2 {l} β.1.1/(p:ℝ)^β.1.2 := fun l => by
    have h := hdegAux l
    rwa [finsuppWt, finsuppWt, single, finsuppEqInl] at h
  have height:(β.1.2:ℝ)/(p:ℝ)^β.1.2 <
      ∑ γ ∈ s.support, (s γ:ℝ)*(γ.1.2/(p:ℝ)^γ.1.2) := by
    rwa [affHt, affHt, single, finsuppEqInl] at affineHeightFinsupp
  have one: ∀ γ ∈ s.support, (1:ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  have towerA: ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra hNeA
    have h := deg γ.1.1
    have zero:valLtOne2 {γ.1.1} β.1.1 = 0 := by simp [valLtOne2, Ne.symm hNeA]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ':ℝ)*(valLtOne2 {γ.1.1} γ'.1.1/(p:ℝ)^γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos:0 < (s γ:ℝ)*(valLtOne2 {γ.1.1} γ.1.1/(p:ℝ)^γ.1.2) := by
      simp only [valLtOne2, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨towerA γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f:inrE dep → ℝ := fun γ' => (s γ':ℝ)/(p:ℝ)^γ'.1.2 with hf
    have nonneg: ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total: ∑ γ' ∈ s.support, f γ' = 1/(p:ℝ)^β.1.2 := by
      have e: ∀ γ' ∈ s.support,
          (s γ':ℝ)*(valLtOne2 {β.1.1} γ'.1.1/(p:ℝ)^γ'.1.2) = f γ' := by
        intro γ' h'
        have one':valLtOne2 {β.1.1} γ'.1.1 = 1 := by simp [valLtOne2, towerA γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ:valLtOne2 {β.1.1} β.1.1 = 1 := by simp [valLtOne2]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have facBd:1/(p:ℝ)^β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero: ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have hAevalNeZero_6:f γ = 1/(p:ℝ)^β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum: ∑ γ' ∈ s.support, (s γ':ℝ)*(γ'.1.2/(p:ℝ)^γ'.1.2) = γ.1.2*f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ':ℝ)*(γ'.1.2/(p:ℝ)^γ'.1.2) = γ'.1.2*f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, hAevalNeZero_6, mul_one_div] at height
    have:(γ.1.2:ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [finsuppWtE hdegAux 1, finsuppWt, single]
    simp
omit [Finite ι] in
/-- 选取函数r满足r -/
private theorem mvPEqSum9 [Fintype ι] {E:Type} [Ring E] [Algebra (midCl p) E]
    {T:ProjH (APF.PPM.WCP.elimInrDep dep) →₀ E} {e:(ι → ℤ) → psIdl (midCl p) dep}
    {ϱ:psIdl (midCl p) dep →ₐ[midCl p] E} {ν:inrE dep → E} (hl:Lift p (midCl p) D T e ϱ ν) (β:inrE dep) :
    ∃ r:ProjH dep →₀ E, ϱ (MvPolynomial.X β) = ν β+(r.sum fun _ f => f) ∧
      ∀ s, r s ∈ sm196 p (midCl p) D T s ∧ (s ∈ r.support →
        (∀ l, finsuppWt p (valLtOne2 {l}) s = finsuppWt p (valLtOne2 {l}) (Finsupp.single β 1)) ∧
          affHt p (Finsupp.single β 1) < affHt p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β'^(Finsupp.single β 1:ProjH dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' hNeA _ => by simp [Ne.symm hNeA],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨IsConcreteLE.le_iff.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra hNeA
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (midCl p)).1 (IsConcreteLE.le_iff.1 (iSup_le fun h => (hNeA h).elim) (hr s)))
omit [Finite ι] in
/-- 将eval3值化为Pi.single β 1 -/
private theorem evalEqSingle (β:inrE dep):eval3 {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h:γ = β <;> simp [eval3, h]
end Action
/-- 选取π满足DepSurjDep -/
theorem depLift:PrDep33 := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := APF.PPM.WCP.liftE5 p dep (midCl p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut: ∀ β:inrE dep, P.R+P.Δ+2 < p := fun β => by
    have:(1:ℝ) ≤ Fintype.card (inrE dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.toSMS.saEnd D g.a.T g.a.rep fun I β hI =>
    valEqZero1266 g (cut β) I β hI
  choose r hr using mvPEqSum9 hlift
  have hp0:0 < p := (Fact.out:p.Prime).pos
  refine ⟨{ N := g.N, G := finsuppDom5 p g.a.G D, ϱ := ϱ, ν := ν, r := r
            generator := fun β => (hr β).1
            atTopAlgebraMap := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact mulEqAdd176 hp0 (mulEqPow57 g.a (hlift.intMem β)) t
            hMulEqAdd := fun β s t => mulEqAdd176 hp0 (mulEqPow57 g.a ((hr β).2 s).1) t
            hSuppMem := fun β s hs => suppEqPow2 (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨commute9 g.a.rep (hlift.intMem β) (hlift.intMem β'),
                commute9 g.a.rep (hlift.intMem β) ((hr β').2 s').1,
                commute9 g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := liftMonoA g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  · obtain ⟨J, hJA, hErrBd⟩ := hlift.point z
    rw [sub_eq_zero.1 (fEqZero50 g hp hErrBd)]
    exact idealLeLift2 g _ T (iteratedBd4 (fun w hw β _ => hw β) hJA) t c hc
  · obtain ⟨J, hJA, f, rEqZero, hf⟩ := hlift.top β
    refine ⟨f, rEqZero, fun t c hc => ?_⟩
    rw [← hf, ← evalEqSingle β]
    refine idealLeLift2 g _ {β} (iteratedBd4 (fun w hw β' hβ' => ?_) hJA) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc
end Arithmetic.AbcPoly
end
end

/- P.M28370 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.FMS APF.SMS
open APF.PPM.WittGeo (midCl srA exCastSubmat SASupp MatZeroLocus BindD fIff morGt)
open APF.PPM.WCP (inrE)
/-- 改写证证val对交次可加 -/
private theorem addBd422 {L:Type*} [CRL L] {V V' Y T E Z:L} (hV:IsCompl V V')
    (hY:Y = Y ⊓ V ⊔ Y ⊓ V') (hE:E ≤ V) (hZImpl:Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y)+val T := by
  have cut:V ⊓ (Y ⊔ V') ≤ Y := by
    have h:Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁:val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := RLat.strictMonotoneLe (inf_le_inf_left E hZImpl)
  have h₂ := RLat.subLeAdd E (le_sup_left:Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := RLat.val_sup_add_val_inf (Y ⊔ V') T
  have h₄ := CRL.padicNonneg ((Y ⊔ V') ⊓ T)
  have h₅:val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    RLat.strictMonotoneLe (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith
/-- MeasurableSet对条件集的封闭性 -/
private theorem msSet22 {B Ω:Type} [Finite B] [MeasurableSpace Ω] {q:B → Ω → Prop}
    (h: ∀ β, MeasurableSet {ω | q β ω}):MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h
section measurabilityA
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 分情形时用B控制A.sub3 -/
private theorem polyLeB {g:M.toSMS.saEnd} (f:Polynomial K) {n:ℕ} {A B:M.Sub Unit}
    (hA:A ≤ Sub.sub18 (g^n) ⊥) (h: ∀ i ≤ n, A.sub3 (g^i) ≤ B) :
    A.sub3 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sumLeB fun i _ => (Sub.smulMemLe _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mul15]
    exact ((Sub.monotoneLLe _ ((Sub.galConnectionSub _).l_le hA)).trans (Sub.subEqBot5 _).le).trans bot_le
/-- 归纳时用A控制A.sub3 -/
private theorem polyLeA3 {g:M.toSMS.saEnd} (f:Polynomial K) {A:M.Sub Unit}
    (hA:A.sub3 g ≤ A):A.sub3 (Polynomial.aeval g f) ≤ A := by
  have pow: ∀ i:ℕ, A.sub3 (g^i) ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, Sub.aId4]
    | succ i ih =>
      rw [pow_succ, Sub.mul15]
      exact (Sub.monotoneLLe _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact Sub.sumLeB fun i _ => (Sub.smulMemLe _ _ _).trans (pow i)
/-- 分类得S.sub3 (G.degMinpoly s)≤S -/
private theorem sBound_13P157 {ι:Type} {G:SASupp M ι} {S:M.Sub Unit} (hS:G.IsLocalIdeal S)
    (s:Set ι):S.sub3 (G.degMinpoly s) ≤ S := by
  classical
  unfold SASupp.degMinpoly Finsupp.sum
  refine Sub.sumLeB fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.botE S).trans_le bot_le
/-- 比较rank第1个输入 -/
private theorem poly96 {ι:Type} {G:SASupp M ι} {H U:Set ι} (hdisj:Disjoint H U)
    {g:M.toSMS.saEnd} (hU:(G.midFldGt U).sub3 g ≤ G.midFldGt U)
    (hHUImpl:(G.midFldGt (H ∪ U)).sub3 g ≤ G.midFldGt (H ∪ U))
    {f:Polynomial K} (hf:f.coeff 0 = 1) {h:ℕ} {A:M.Sub Unit} (hComputableGt_2:A ≤ G.midFldGt H)
    (hA:A ≤ Sub.sub18 (g^h) ⊥) :
    rank A = rank ((A.sub3 (Polynomial.aeval g f)).sub3 (G.degMinpoly H)) := by
  set F := Polynomial.aeval g f with hF
  have mul67: ∀ s, G.degMinpoly s*G.degMinpoly s = G.degMinpoly s := fun s => by rw [G.mulEqInter, Set.inter_self]
  set B := A ⊓ Sub.sub18 (G.degMinpoly H*F) ⊥ with hB
  have hBUImpl:B.sub3 F ≤ G.midFldGt U := by
    rw [Sub.iffSub2]
    intro x hx
    have h₁ := polyLeA3 f hHUImpl
      ⟨x, (inf_le_left.trans (hComputableGt_2.trans (G.sSubLe fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂:(G.degMinpoly H).1 (F.1 (x ())) = 0 := congrFun (Sub.subIff3.1 (Sub.iffIffSub2.1 hx.2)) ()
    change _ ∈ (Sub.sub3 (G.degMinpoly (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (Sub.sub3 (G.degMinpoly U) ⊤).1
    rw [Sub.subIff15 (mul67 _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.unionEqAdd hdisj] at h₃
    change (G.degMinpoly H).1 (F.1 (x ()))+(G.degMinpoly U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have isRelBind:IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := isRelBind.pow_right (n := h)
  have one:Polynomial.aeval g u*F+Polynomial.aeval g w*g^h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have hBle:B ≤ G.midFldGt U := by
    refine (Sub.aId4 B).ge.trans ?_
    rw [← one]
    refine (Sub.addBd11 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mul15]
    · exact (Sub.monotoneLLe _ hBUImpl).trans (polyLeA3 u hU)
    · exact (Sub.monotoneLLe _ ((Sub.galConnectionSub _).l_le (inf_le_left.trans hA))).trans
        ((Sub.subEqBot5 _).trans_le bot_le)
  have hB0:B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans hComputableGt_2) hBle
    rwa [← G.inter3, hdisj.inter_eq, G.emptyEqBot, le_bot_iff] at h₁
  have h₁ := sub6 (G.degMinpoly H*F) A
  rwa [← hB, hB0, FMS.rank_bot, add_zero, Sub.mul15] at h₁
end measurabilityA
section LocSm2
variable {p:ℕ} [Fact p.Prime] {ι:Type} [DecidableEq ι] {dep:ι → ℕ}
/-- 清分母，将elimInrDep5化为和 -/
private theorem singleEqAdd2 (t:inrE dep → ℕ) (β β':inrE dep) (i:ℕ) :
    elimInrDep5 p (t+Pi.single β (p^β.1.2*i)) β' =
      elimInrDep5 p t β'+if β' = β then (i:ℝ) else 0 := by
  unfold elimInrDep5
  rcases eq_or_ne β' β with rfl | h
  · have hp:(p:ℝ)^β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]
/-- 核对Z.ν β^k*Z.G.π t与积相等 -/
private theorem powEqSingle (Z:PrInrDep p dep) (β:inrE dep) (k:ℕ) (t:inrE dep → ℕ) :
    Z.ν β^k*Z.G.π t = Z.G.π (t+Pi.single β k)*Z.ν β^k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.atTopAlgebraMap, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]
/-- 用Z.G.midFldGt控制sub3 -/
private theorem powBd594 (Z:PrInrDep p dep) (β:inrE dep) (i:ℕ)
    {H H':Set (inrE dep → ℕ)} (h: ∀ t ∈ H, ∀ t':inrE dep → ℕ,
      (∀ β', elimInrDep5 p t' β' = elimInrDep5 p t β'+if β' = β then (i:ℝ) else 0) → t' ∈ H') :
    (Z.G.midFldGt H).sub3 ((Z.ν β^p^β.1.2)^i) ≤ Z.G.midFldGt H' := by
  rw [← pow_mul]
  refine (Z.G.sBdSubIdLe (φ := (· + Pi.single β (p^β.1.2*i))) (fun t => ?_) H).trans
    (Z.G.sSubLe ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, powEqSingle]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (singleEqAdd2 t β · i)
end LocSm2
/-- 用inf_le_right推出DepInr2 -/
theorem scaleLen:Lift6 := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (inrE dep)
  set P := distBd6 b n a e σ
  obtain ⟨boundedDegree_143, hArId2, -, hSpectralNorm, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1:(1:ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha:3 ≤ a := S.sizes.tail.1
  have hA:P.A = n*a*σ := rfl
  set h := ⌈P.N⌉₊
  have hhN:(h:ℝ) < P.N+1 := Nat.ceil_lt_add_one (by linarith)
  have listLog:(0:ℝ) ≤ h := Nat.cast_nonneg h
  have hσ:0 < σ := by linarith
  have hn:(β.1.2:ℝ)+1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega:β.1.2+1 ≤ n)
  have hn1:(1:ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p^β.1.2
  obtain ⟨f, rEqZero, hf⟩ := S.Z.last β
  set g := S.Z.ν β^q with hg
  set F := Polynomial.aeval g f
  set H:Set (inrE dep → ℕ) := {t | ∀ β', elimInrDep5 p t β'-(if β' ∈ I then (h:ℝ) else 0) ∈
    Set.Ico (P.Δ+3) (2*P.Δ+3)}
  set U:Set (inrE dep → ℕ) := {t | (∀ β' ≠ β, elimInrDep5 p t β'-(if β' ∈ I then (h:ℝ) else 0) ∈
    Set.Ico (P.Δ+3) (2*P.Δ+3)) ∧ 2*P.Δ+3 ≤ elimInrDep5 p t β}
  have hIco5: ∀ t ∈ H, elimInrDep5 p t β ∈ Set.Ico (P.Δ+3) (2*P.Δ+3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj:Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(hIco5 t ht).2, hu.2]
  set V := S.Z.G.midFldGt H ⊓ Sub.sub18 (S.Z.ν β^(q*h)) ⊥
  have hkerAux:V ≤ Sub.sub18 (g^h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have hInfLeLeft:V ≤ S.Z.G.midFldGt H := inf_le_left
  have hAddGt:(S.Z.G.midFldGt U).sub3 g ≤ S.Z.G.midFldGt U := by
    have := powBd594 S.Z.toPrInrDep β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' hNeA => ?_, ?_⟩
      · simp only [ht' β', hNeA, ↓reduceIte, add_zero]
        exact ht.1 β' hNeA
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have hHUImpl:(S.Z.G.midFldGt (H ∪ U)).sub3 g ≤ S.Z.G.midFldGt (H ∪ U) := by
    have := powBd594 S.Z.toPrInrDep β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other: ∀ β' ≠ β, elimInrDep5 p t' β' = elimInrDep5 p t β' := fun β' hNeA => by
        simp only [ht' β', hNeA, ↓reduceIte, add_zero]
      have top:elimInrDep5 p t' β = elimInrDep5 p t β+1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt:elimInrDep5 p t' β < 2*P.Δ+3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | hNeA
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(hIco5 t ht).1], hlt⟩
          · rw [other β' hNeA]
            exact ht β'
        · exact Or.inr ⟨fun β' hNeA => (other β' hNeA).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' hNeA => (other β' hNeA).symm ▸ ht.1 β' hNeA, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁:rank V = rank ((V.sub3 F).sub3 (S.Z.G.degMinpoly H)) :=
    poly96 hdisj hAddGt hHUImpl rEqZero hInfLeLeft hkerAux
  set a' := P.A-P.Δ-9 with ha'
  set a₀ := P.A-P.Δ-h-6 with ha₀
  set Yb := S.X.Y (Pi.single β (p^β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀+a')
  set E := P.srCl ∩ {ω:srA (inrE dep) | a₀ ≤ (ω β).1}
  set subringElimInr_2 := P.srCl ∩ {ω:srA (inrE dep) | ∀ β', P.y ω β'-(if β' ∈ I then (h:ℝ) else 0) ∈
    Set.Icc P.Δ (2*P.Δ+6)}
  set T := {ω:srA (inrE dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have measurableSetSubring_9:MeasurableSet (P.srCl:Set (srA (inrE dep))) := P.msSetSr2
  have measurableSetSubring_8:MeasurableSet (P.sr28:Set (srA (inrE dep))) := P.msSetSr
  have rangeIff_2:MeasurableSet (P.sr49:Set (srA (inrE dep))) := P.msSetSr4
  have idealMvPolynomial:MeasurableSet {ω:srA (inrE dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have matrixSumApply:MeasurableSet E := measurableSetSubring_9.inter idealMvPolynomial
  have my := P.msSr (B := inrE dep)
  have hMsE: ∀ β', Measurable fun ω:srA (inrE dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have hMsSet4:MeasurableSet subringElimInr_2 :=
    measurableSetSubring_9.inter (msSet22 fun β' => (hMsE β').sub_const _ measurableSet_Icc)
  have hElimInrDep: ∀ τ:inrE dep → ℝ,
      MeasurableSet (P.srCl ∩ {ω:srA (inrE dep) | ∀ β', |P.y ω β'-τ β'| ≤ 3}) :=
    fun τ => measurableSetSubring_9.inter (msSet22 fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((hMsE β').sub_const _)) measurable_const)
  have addMembership:MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have hSr18:P.srCl ⊆ (P.sr28:Set (srA (inrE dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have core94:S.X.C.cell E ≤ S.X.M P :=
    S.X.C.cellBd matrixSumApply measurableSetSubring_8 (LE.le.eventuallySubset (Set.inter_subset_left.trans hSr18))
  set W := V.sub3 F
  set hExpE := S.Z.L.lift Ξ
  have hWY:W ≤ S.Z.L.lift Yb := by
    refine (Sub.monotoneLLe _ hInfLeLeft).trans (S.Z.G.sBd3 fun t ht => hf t a' ?_)
    linarith [(hIco5 t ht).2]
  have withTop5:W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine polyLeB f hkerAux fun i hi => ?_
    refine (Sub.monotoneLLe _ hInfLeLeft).trans ((powBd594 S.Z.toPrInrDep β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        elimInrDep5 p t' β' = elimInrDep5 p t β'+if β' = β then (i:ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.coordLeZero fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.cellBd (hElimInrDep _) matrixSumApply
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, BindD.y] at h₁
    have h₂ := (hIco5 t ht).2
    have h₃:(i:ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have hCellEqBy_2:S.X.smMat5 P ≤ S.X.C.cell P.sr49ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.hCell2 _ _ rangeIff_2.compl addMembership]
    refine S.X.C.cellBd (measurableSetSubring_8.diff measurableSetSubring_9) (rangeIff_2.compl.union addMembership)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra hSc4
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at hSc4
    exact hω.2 ⟨hSc4.1, fun β' => ⟨(hω.1 β').2, hSc4.2 β'⟩⟩
  have keep:Yb = Yb ⊓ S.X.C.cell P.sr49 ⊔ Yb ⊓ S.X.C.cell P.sr49ᶜ :=
    S.X.single26 β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A+P.Δ} (msSet22 fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (Yb ⊓ S.X.M P ⊔ S.X.smMat5 P)
  have hQdisj:Q ≤ S.X.M P := inf_le_left.trans core94
  have hCell8:rank Q ≤ rank (S.X.C.cell E ⊓ Yb)+rank (S.X.C.cell T) :=
    addBd422 (S.X.C.isComplCell rangeIff_2) keep
      (S.X.C.cellBd matrixSumApply rangeIff_2 (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hCellEqBy_2)
  have cone9:rank (S.X.C.cell T) = (exCastSubmat (fIff dep) (σ^2)).real T := by
    rw [← FMS.subCardEq, S.X.C.hCellEqReal T addMembership, S.X.law]
  have hCell5:S.X.C.cell E ⊓ Yb ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans core94))))
      ((inf_le_inf_right _
        (S.X.C.cellBd matrixSumApply idealMvPolynomial (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have symNeZero_2:rank W-rank (W ⊓ hExpE) ≤ (exCastSubmat (fIff dep) (σ^2)).real T+1/(4*σ) := by
    have hWLePow:W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf withTop5 hWY
      rwa [← S.Z.L.hLiftE Yb, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := rankinf W hExpE
    have m₂ := rankinf (S.Z.L.lift Q) hExpE
    have m₃ := powSucc (sup_le_sup_right hWLePow hExpE)
    have m₄ := powSucc (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ hExpE)
    have hMaxEqLeTrans := (len p (inrE dep) (fIff dep) S.Ω S.Z.N (σ^2) (1/(4*σ)) 3 S.X.toMatZeroLocus P S.Z.G
      (elimInrDep5 p) S.Z.L Q (Q ⊓ Ξ) hQdisj).2 inf_le_left
    have hEvalE := powSucc hCell5
    linarith
  have hIccE:rank (hExpE ⊓ S.Z.G.midFldGt H) ≤
      Real.exp (-(a-1)^2/4)*(exCastSubmat (fIff dep) (σ^2)).real subringElimInr_2+1/(4*σ) := by
    have fam3:S.Z.G.midFldGt H ≤ S.Z.L.lift (S.X.C.cell subringElimInr_2) := by
      refine S.Z.G.coordLeZero fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.cellBd
        (hElimInrDep _) hMsSet4 (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have hCell7:S.X.smMat5 P ≤ S.X.C.cell subringElimInr_2ᶜ :=
      S.X.C.cellBd (measurableSetSubring_8.diff measurableSetSubring_9) hMsSet4.compl (LE.le.eventuallySubset fun ω hω hSc4 => hω.2 hSc4.1)
    set S₂ := S.X.C.cell subringElimInr_2 ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.smMat5 P) with hS₂
    have h₁:hExpE ⊓ S.Z.G.midFldGt H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.hLiftE]
      exact le_inf (inf_le_right.trans fam3) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃:rank S₂ ≤ rank (S.X.C.cell subringElimInr_2 ⊓ Ξ)+rank (⊥ : S.Ω.Sub Unit) :=
      addBd422 (S.X.C.isComplCell hMsSet4) (S.X.comapBdL β _ subringElimInr_2 hMsSet4) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (hCell7.trans (le_sup_right.trans le_sup_left)))
    rw [FMS.rank_bot, add_zero] at h₃
    have h₄ := S.X.tail β subringElimInr_2 (a₀+a') ((a-1)*σ) hMsSet4 (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨hRLeG, hy⟩ := hω
      have hInr7 := hy β
      simp only [hβ, ↓reduceIte, sub_zero, BindD.y, Set.mem_Icc] at hInr7
      have hvAux := (hRLeG.1 β).2
      simp only [morGt] at hvAux
      have hJA:(fIff dep β:ℝ) = β.1.2 := rfl
      rw [hJA]
      have hJ0Aux:(0:ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1:(0:ℝ) < β.1.2+1 := by linarith
      suffices (β.1.2*(ω β).1+(ω β).2)/(β.1.2+1) ≤ a₀+a'-(a-1)*σ-(ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ:0 ≤ 2*P.Δ+h+15+(a-1)*σ := by
        linarith [mul_nonneg (by linarith:(0:ℝ) ≤ a-1) hσ.le]
      have p₁:0 ≤ (n-(β.1.2+1))*(2*P.Δ+h+15+(a-1)*σ) :=
        mul_nonneg (by linarith) hQ
      have p₂:0 ≤ (n-1)*(σ-2*P.Δ-h-15) := mul_nonneg (by linarith) (by linarith)
      have p₃:0 ≤ (2*β.1.2+1)*(n*a*σ-(ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin:(ω β).2 ≤ σ-2*P.Δ-h-15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁+p₂+p₃+lin
    rw [S.X.law] at h₄
    have hexpAux: -((a-1)*σ)^2/(4*σ^2) = -(a-1)^2/4 := by
      have := hσ.ne'
      field_simp
    rw [hexpAux] at h₄
    have h₅ := powSucc h₁
    have h₆ := valNonneg5 (S₂ ⊓ S.X.smMat5 P)
    have h₇ := powSucc (inf_le_left:S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := powSucc (inf_comm (S.X.C.cell subringElimInr_2) Ξ ▸ le_rfl:S.X.C.cell subringElimInr_2 ⊓ Ξ ≤ S.X.C.cell subringElimInr_2 ⊓ Ξ)
    linarith
  have hη:1/(4*σ)+1/(4*σ) = 1/(2*σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := sub6 (S.Z.G.degMinpoly H) W
  have e₂ := sub6 (S.Z.G.degMinpoly H) (W ⊓ hExpE)
  have e₃ := powSucc (inf_le_inf_right (Sub.sub18 (S.Z.G.degMinpoly H) ⊥) (inf_le_left:W ⊓ hExpE ≤ W))
  have e₄:(W ⊓ hExpE).sub3 (S.Z.G.degMinpoly H) ≤ hExpE ⊓ S.Z.G.midFldGt H :=
    le_inf ((Sub.monotoneLLe _ inf_le_right).trans
      (sBound_13P157 (S.Z.L.smE _ (S.X.comapBdL β _)) H)) (Sub.monotoneLLe _ le_top)
  have e₅ := powSucc e₄
  have e₆ := valNonneg5 (W ⊓ hExpE ⊓ Sub.sub18 (S.Z.G.degMinpoly H) ⊥)
  rw [step₁]
  linarith
end Arithmetic.AbcPoly
end
end

/- P.M79791 -/
section
open scoped BigOperators NNReal
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.SMS MvPolynomial
open APF.PPM (sm6)
open APF.PPM.WittGeo (midCl MatZeroLocus BindD fIff evalEqZero3)
open APF.PPM.WCP (ProjH inrE psIdl smDep5 DualCarrier natEqPoly finsuppWt smDep10 smDep9 DepSurjDep smDep6 smDep4 valLtOne2 wittVec2)
section Degrees
variable {p:ℕ} {ι:Type} {dep:ι → ℕ}
/-- 将finsuppWt p ω a展开为求和 -/
private theorem elimInrE [Fintype ι] [DecidableEq ι] (ω:ι → ℝ) (a:ProjH dep) :
    finsuppWt p ω a = ∑ l, ω l*finsuppWt p (valLtOne2 {l}) a := by
  simp only [finsuppWt, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [valLtOne2, Ne.symm hl]) (by simp)]
  simp only [valLtOne2, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring
/-- 化简得0≤finsuppWt p 1 a -/
private theorem finsuppNonneg (a:ProjH dep):0 ≤ finsuppWt p 1 a := by
  simp only [finsuppWt, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity
/-- 转换数域得0<finsuppWt p 1 a -/
private theorem finsuppPos2 [Fact p.Prime] {a:ProjH dep} (ha:a ≠ 0):0 < finsuppWt p 1 a := by
  have hp:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  simp only [finsuppWt, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have:0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity
/-- 化简得φ*g∈smDep9 p dep K 1 N -/
private theorem mulDep10 {K:Type} [CommRing K] {N:ℝ} (φ:psIdl K dep) {g:psIdl K dep}
    (hg:g ∈ smDep9 p dep K 1 N):φ*g ∈ smDep9 p dep K 1 N := by
  have hs:IsUpperSet {a:ProjH dep | N ≤ finsuppWt p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ finsuppWt p 1 (a+c)
    simp only [finsuppWt, map_add]
    exact (show N ≤ finsuppWt p 1 a from ha).trans (le_add_of_nonneg_right (finsuppNonneg c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg
/-- 反证得g∈smDep9 p dep K 1 N -/
private theorem gDep [Fact p.Prime] {K:Type} [CommRing K] {N:ℝ} {u g:psIdl K dep}
    (hu:constantCoeff u = 1) (h:u*g ∈ smDep9 p dep K 1 N):g ∈ smDep9 p dep K 1 N := by
  classical
  rw [smDep9, mem_restrictSupport_iff] at h ⊢
  by_contra hNeA
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 hNeA
  obtain ⟨c, hc, hminAux⟩ := (g.support.filter fun a => finsuppWt p 1 a < N).exists_min_image (finsuppWt p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, card126⟩ := Finset.mem_filter.1 hc
  have h0:(u*g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 card126)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx:x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy:g.coeff y = 0
    · rw [hy, mul_zero]
    · have haddAux:finsuppWt p 1 (x+y) = finsuppWt p 1 x+finsuppWt p 1 y := map_add (Finsupp.weight _) x y
      have hlt:finsuppWt p 1 y < finsuppWt p 1 c := by
        rw [← hxy]
        change finsuppWt p 1 y < finsuppWt p 1 (x+y)
        linarith [finsuppPos2 (p := p) hx]
      exact absurd (hminAux y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans card126⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'
variable [Fintype ι] [DecidableEq ι]
/-- 将dep31 p ω t展开为二重和 -/
private theorem dep98 (ω:ι → ℝ) (t:inrE dep → ℕ) :
    dep31 p ω t = ∑ l, ω l * ∑ β ∈ evalEqZero3 dep {l}, elimInrDep5 p t β := by
  simp only [dep31, evalEqZero3, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β:inrE dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]
/-- 推出finsuppWt p ω a=dep31 p ω t -/
private theorem finsuppWt7 {a:ProjH dep} {t:inrE dep → ℕ}
    (h: ∀ l, finsuppWt p (valLtOne2 {l}) a = ∑ β ∈ evalEqZero3 dep {l}, elimInrDep5 p t β) (ω:ι → ℝ) :
    finsuppWt p ω a = dep31 p ω t := by
  rw [elimInrE, dep98]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]
/-- 将dep31展开为有限和 -/
private theorem depIdentity_76P159 (T:Finset ι) (t:inrE dep → ℕ) :
    dep31 p (valLtOne2 T) t = ∑ β ∈ evalEqZero3 dep T, elimInrDep5 p t β := by
  simp [dep31, evalEqZero3, valLtOne2, Finset.sum_filter]
end Degrees
section DepDegDep
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
  {Z:PrInrDep p dep} {h:ℕ}
/-- 给出分次算子条件 -/
private def dualDepPolynomial (ρ:Z.DepDegDep h) (f:Module.Dual (midCl p) Z.N.toSMS.W) (v:Z.N.toSMS.W) :
    psIdl (midCl p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g:Z.N.toSMS.saEnd => f (g.1 v)) (by simp) ρ.π)
/-- 按定义，将系数写作f值 -/
private theorem depE86 (ρ:Z.DepDegDep h) (f:Module.Dual (midCl p) Z.N.toSMS.W)
    (v:Z.N.toSMS.W) (a:ProjH dep):(dualDepPolynomial ρ f v).coeff a = f ((ρ.π a).1 v) := rfl
/-- 由depE86推得dep94 -/
private theorem dep94 (ρ:Z.DepDegDep h) (f:Module.Dual (midCl p) Z.N.toSMS.W)
    (v w:Z.N.toSMS.W) :
    dualDepPolynomial ρ f (v+w) = dualDepPolynomial ρ f v+dualDepPolynomial ρ f w := by
  ext a
  simp [depE86]
/-- 由depE86推得dep95 -/
private theorem dep95 (ρ:Z.DepDegDep h) (f:Module.Dual (midCl p) Z.N.toSMS.W) (c:midCl p)
    (v:Z.N.toSMS.W):dualDepPolynomial ρ f (c • v) = C c*dualDepPolynomial ρ f v := by
  ext a
  simp [depE86, coeff_C_mul]
/-- 反证证差属于smDep9 -/
private theorem depDep25 (ρ:Z.DepDegDep h) (f:Module.Dual (midCl p) Z.N.toSMS.W)
    (v:Z.N.toSMS.W) {N:ℝ} (hN:N ≤ h) (β:inrE dep) :
    dualDepPolynomial ρ f ((Z.ϱ (X β)).1 v)-X β*dualDepPolynomial ρ f v ∈ smDep9 p dep (midCl p) 1 N := by
  classical
  rw [smDep9, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g:Z.N.toSMS.saEnd => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, mul_apply_eq_comp] at hl
  rw [coeff_sub, depE86, hl, coeff_X_mul']
  by_cases hβ:a β = 0
  · simp [hβ]
  · simp [hβ, depE86]
/-- 对φ归纳证差属于smDep9 -/
private theorem depDep28 (ρ:Z.DepDegDep h) (f:Module.Dual (midCl p) Z.N.toSMS.W) {N:ℝ}
    (hN:N ≤ h) (φ:psIdl (midCl p) dep) :
    ∀ v, dualDepPolynomial ρ f ((Z.ϱ φ).1 v)-φ*dualDepPolynomial ρ f v ∈ smDep9 p dep (midCl p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc:Z.ϱ (C c) = algebraMap (midCl p) Z.N.toSMS.saEnd c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.ϱ.commutes c
    rw [hc, show (algebraMap (midCl p) Z.N.toSMS.saEnd c).1 v = c • v from rfl, dep95,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, dep94]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, mul_apply_eq_comp]
    convert add_mem (hφ ((Z.ϱ (X β)).1 v)) (mulDep10 φ (depDep25 ρ f v hN β))
      using 1
    ring
/-- 比较π第2个输入 -/
private theorem dep96 {π: ∀ N:ℝ, psIdl (midCl p) dep →ₗ[midCl p] DualCarrier p dep (midCl p) N}
    {E:(ι → ℤ) → psIdl (midCl p) dep} (hd:DepSurjDep p dep (midCl p) π E) (ρ:Z.DepDegDep h)
    (f:Module.Dual (midCl p) Z.N.toSMS.W) {N:ℝ} (hN:N ≤ h) (hNLeP:N ≤ p) (φ:psIdl (midCl p) dep)
    (v:Z.N.toSMS.W):π N (dualDepPolynomial ρ f ((Z.ϱ φ).1 v)) = π N (φ*dualDepPolynomial ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N hNLeP]
  exact depDep28 ρ f hN φ v
/-- 由sum_eq_zero推得depSupp -/
private theorem depSupp (ρ:Z.DepDegDep h) (f:Module.Dual (midCl p) Z.N.toSMS.W)
    {s:Set (inrE dep → ℕ)} {x:Unit → Z.N.toSMS.W} (hx:x ∈ (Z.G.midFldGt s).1) {Q:Set (ProjH dep)}
    (hQ: ∀ a, ∀ t ∈ s, (∀ ω:ι → ℝ, finsuppWt p ω a = dep31 p ω t) → a ∈ Q) :
    dualDepPolynomial ρ f (x ()) ∈ restrictSupport (midCl p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra fix2
  refine mem_support_iff.1 ha ?_
  have h0:ρ.π a*Z.G.degMinpoly s = 0 := by
    simp only [APF.PPM.WittGeo.SASupp.degMinpoly, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra hNeA
      exact fix2 (hQ a t ht (finsuppWt7 (ρ.degree a t hNeA)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [depE86]
  change f ((ρ.π a).1 ((Z.G.degMinpoly s).1 (y ()))) = 0
  rw [← mul_apply_eq_comp, ← Subalgebra.coe_mul, h0]
  simp
/-- 改写证π为零 -/
private theorem depEqZero15 {π: ∀ N:ℝ, psIdl (midCl p) dep →ₗ[midCl p] DualCarrier p dep (midCl p) N}
    {E:(ι → ℤ) → psIdl (midCl p) dep} (hd:DepSurjDep p dep (midCl p) π E) (ρ:Z.DepDegDep h)
    (f:Module.Dual (midCl p) Z.N.toSMS.W) {N:ℝ} (hNLeP:N ≤ p) {x:Unit → Z.N.toSMS.W}
    (hx:x ∈ (Z.G.midFldGt {t | N ≤ dep31 p 1 t}).1):π N (dualDepPolynomial ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N hNLeP]
  exact depSupp ρ f hx fun a t ht hat => by
    change N ≤ finsuppWt p 1 a
    rw [hat 1]
    exact ht
end DepDegDep
section CMProps
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
  {π: ∀ N:ℝ, psIdl (midCl p) dep →ₗ[midCl p] DualCarrier p dep (midCl p) N} {E:(ι → ℤ) → psIdl (midCl p) dep}
/-- 改写得π N (E z*g) ⟨F,hF⟩=0 -/
private theorem mulEqZero77 (hd:DepSurjDep p dep (midCl p) π E) {N:ℝ} (hNLeP:N ≤ p)
    (z:ι → ℤ) (T:Finset ι) (θ:ℝ) {g:psIdl (midCl p) dep} (hg:g ∈ smDep10 p dep (midCl p) (valLtOne2 T) θ)
    {F:psIdl (midCl p) dep}
    (hF:F ∈ smDep5 p dep (midCl p) N) (hFMemDep:F ∈ smDep4 dep (midCl p) (wittVec2 p (midCl p) z) (valLtOne2 T) θ) :
    π N (E z*g) ⟨F, hF⟩ = 0 := by
  have hmem:π N (E z*g) ∈
      natEqPoly p dep (midCl p) N (smDep4 dep (midCl p) (wittVec2 p (midCl p) z) (valLtOne2 T) θ) := by
    rw [← hd.real21 N hNLeP z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (midCl p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ hFMemDep
/-- 改写得π N g ⟨F,hF⟩=0 -/
private theorem valEqZero940 (hd:DepSurjDep p dep (midCl p) π E) {N:ℝ} (hNLeP:N ≤ p)
    (τ:ι → ℝ) (hτ: ∀ l, 0 ≤ τ l) (γ:ℝ) {g:psIdl (midCl p) dep} (hg:g ∈ smDep9 p dep (midCl p) τ γ)
    {F:psIdl (midCl p) dep}
    (hF:F ∈ smDep5 p dep (midCl p) N) (hFDep:F ∈ smDep6 p dep (midCl p) τ γ):π N g ⟨F, hF⟩ = 0 := by
  have hmem:π N g ∈ natEqPoly p dep (midCl p) N (smDep6 p dep (midCl p) τ γ) := by
    rw [← hd.signE N hNLeP τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ hFDep
omit [Fintype ι] in
/-- 归纳时用smDep6控制smSm4 -/
private theorem submoduleSubmoduleLeSubmoduleDepP159 (N N':ℝ) (K:sm6 (IhCases ι (ι → ℤ))) :
    smSm4 p dep N N' K ≤ smDep6 p dep (midCl p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy
variable {Ω:FMS.{0} (midCl p)} {κ:ℝ} {X:MatZeroLocus p Ω (fIff dep) κ} {P:BindD} {η:ℝ}
  {ZcA:FIffDep X P η E} {h:ℕ}
/-- 对K归纳证π为零 -/
private theorem smEqZero (hd:DepSurjDep p dep (midCl p) π E) (ρ:ZcA.DepDegDep h)
    (f:Module.Dual (midCl p) ZcA.N.toSMS.W) {e:ℝ} (hHDvdMap:(1-e)*P.N ≤ h) (hNLeP:(1-e)*P.N ≤ p)
    (hO:ZcA.L.lift (X.psIdl P) ≤ ZcA.G.midFldGt {t | (1-e)*P.N ≤ dep31 p 1 t})
    (hc: ∀ (ω:ι → ℝ≥0) (γ:ℝ), (∀ l, ω l ≤ 1) → ZcA.L.lift (szZMod X P (.c ω γ)) ≤
      ZcA.G.midFldGt {t | (γ-e)*P.N ≤ dep31 p (fun l => ω l) t ∨
        (1-e)*P.N ≤ dep31 p 1 t})
    (hT: ∀ T:Finset ι, ((evalEqZero3 dep T).card:ℝ)*(P.Δ-6) ≤ e*P.N)
    (K:sm6 (IhCases ι (ι → ℤ))) :
    K.ForAllA NatAbsMin → ∀ x ∈ (K.eval ZcA.cardE).1, ∀ F (hF:F ∈ smDep5 p dep (midCl p) ((1-e)*P.N)),
      F ∈ smSm4 p dep P.N ((1-e)*P.N) (K.map (negLeNegTransLt e)) →
        π _ (dualDepPolynomial ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF tag11
    cases l with
    | t z T θ =>
      have hx':x ∈ ((ZcA.G.midFldGt {t | ∑ β ∈ evalEqZero3 dep T, (elimInrDep5 p t β-P.Δ+6) ≤
        θ*P.N}).sub3 (ZcA.ϱ (E z))).1 ⊔ (ZcA.L.lift (X.psIdl P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have hFDep2:F ∈ smDep4 dep (midCl p) (wittVec2 p (midCl p) z) (valLtOne2 T) ((θ+e)*P.N) ⊓
        smDep6 p dep (midCl p) 1 ((1-e)*P.N) := tag11
      have hFMemDep := (Submodule.mem_inf.1 hFDep2).1
      change π _ (dualDepPolynomial ρ f ((ZcA.ϱ (E z)).1 (w ())+o ())) ⟨F, hF⟩ = 0
      rw [dep94, map_add, LinearMap.add_apply, depEqZero15 hd ρ f hNLeP (hO ho),
        LinearMap.zero_apply, add_zero, dep96 hd ρ f hHDvdMap hNLeP]
      refine mulEqZero77 hd hNLeP z T _ ?_ hF hFMemDep
      refine depSupp ρ f hw fun a t ht hat => ?_
      change finsuppWt p (valLtOne2 T) a ≤ (θ+e)*P.N
      have ht': ∑ β ∈ evalEqZero3 dep T, (elimInrDep5 p t β-P.Δ+6) ≤ θ*P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, depIdentity_76P159]
      have hTe := hT T
      rw [mul_sub] at hTe
      rw [add_mul]
      linarith
    | c ω γ =>
      have hFDep2:F ∈ smDep6 p dep (midCl p) (fun l => (ω l:ℝ)) ((γ-e)*P.N) ⊓
        smDep6 p dep (midCl p) 1 ((1-e)*P.N) := tag11
      have hSm121 := (Submodule.mem_inf.1 hFDep2).1
      have hg := depSupp ρ f (hc ω γ hK hx) (Q := {a | (γ-e)*P.N ≤
        finsuppWt p (fun l => (ω l:ℝ)) a} ∪ {a | (1-e)*P.N ≤ finsuppWt p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ-e)*P.N ≤ finsuppWt p (fun l => (ω l:ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1-e)*P.N ≤ finsuppWt p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have hHgE:π ((1-e)*P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ hNLeP]
        exact hg'
      rw [← hgg, map_add, hHgE, add_zero]
      exact valEqZero940 hd hNLeP _ (fun l => (ω l).2) _ hg hF hSm121
  | sup x y ihx ihy =>
    intro hK v hvAux F hF tag11
    have hv':v ∈ (x.eval ZcA.cardE).1 ⊔ (y.eval ZcA.cardE).1 := hvAux
    have hFDep2:F ∈ smSm4 p dep P.N ((1-e)*P.N) (x.map (negLeNegTransLt e)) ⊓
      smSm4 p dep P.N ((1-e)*P.N) (y.map (negLeNegTransLt e)) := tag11
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (dualDepPolynomial ρ f (v₁ ()+v₂ ())) ⟨F, hF⟩ = 0
    rw [dep94, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 hFDep2).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 hFDep2).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v hvAux F hF tag11
    have hv':v ∈ (x.eval ZcA.cardE).1 ⊓ (y.eval ZcA.cardE).1 := hvAux
    have hFDep2:F ∈ smSm4 p dep P.N ((1-e)*P.N) (x.map (negLeNegTransLt e)) ⊔
      smSm4 p dep P.N ((1-e)*P.N) (y.map (negLeNegTransLt e)) := tag11
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hFDep2
    have h₁ := submoduleSubmoduleLeSubmoduleDepP159 _ _ _ hF₁
    have h₂ := submoduleSubmoduleLeSubmoduleDepP159 _ _ _ hF₂
    rw [show (⟨F₁+F₂, hF⟩:smDep5 p dep (midCl p) ((1-e)*P.N)) = ⟨F₁, h₁⟩+⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
end CMProps
/-- 用ht推出DepSm3 -/
theorem scaleSign:Ar420 := by
  intro scale signE p _ ι _ _ dep n a e σ S ρ z K U hK hLamEqZero hU hUK c hc
  obtain ⟨h80, h8Aux, h2, zModCastHom_3, -, -, hPowEqLeTrans_2, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, hCutEqMin⟩ := signE p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := distBd6 (Fintype.card (inrE dep)) n a e σ
  have hb:(1:ℝ) ≤ Fintype.card (inrE dep) := by exact_mod_cast S.sizes.blocks
  have hn:(1:ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.completionE
  have hbnAux:(1:ℝ) ≤ Fintype.card (inrE dep)*n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ:1 ≤ σ := by linarith
  have inlInr:0 ≤ P.N := by linarith
  have heN:0 ≤ e*P.N := mul_nonneg he.1.le inlInr
  have hN1:(1-e)*P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have hNLeP:(1-e)*P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num:(3:ℕ) ≠ 0)]
  have hHDvdMap:(1-e)*P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT: ∀ T:Finset ι, ((evalEqZero3 dep T).card:ℝ)*(P.Δ-6) ≤ e*P.N := fun T => by
    have hcard:((evalEqZero3 dep T).card:ℝ) ≤ Fintype.card (inrE dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hValueNonneg_26:0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard hValueNonneg_26, (evalEqZero3 dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.xMem4]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.subIff3]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (midCl p)]
  intro f
  have key:dualDepPolynomial ρ f (x ()) ∈ smDep9 p dep (midCl p) 1 ((1-e)*P.N) := by
    refine gDep (hd.aevalIffSumAlgEquiv z) ?_
    rw [← hd.ker _ hNLeP, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF':F ∈ smSm4 p dep P.N ((1-e)*P.N) (K.map (negLeNegTransLt e)) ⊔
      (smDep4 dep (midCl p) (wittVec2 p (midCl p) z) (valLtOne2 Finset.univ) (2*e*P.N) ⊓
        smDep6 p dep (midCl p) 1 ((1-e)*P.N)) := hLamEqZero hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := submoduleSubmoduleLeSubmoduleDepP159 _ _ _ hF₁
    rw [show (⟨F₁+F₂, hF⟩:smDep5 p dep (midCl p) ((1-e)*P.N)) = ⟨F₁, h₁⟩+⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg:dualDepPolynomial ρ f (x ()) ∈ smDep10 p dep (midCl p) (valLtOne2 Finset.univ) (2*e*P.N) :=
      depSupp ρ f (hU hx) fun a t ht hat => by
        change finsuppWt p (valLtOne2 Finset.univ) a ≤ 2*e*P.N
        have h1:valLtOne2 (Finset.univ:Finset ι) = 1 := funext fun l => by simp [valLtOne2]
        rw [hat, h1]
        exact ht
    rw [mulEqZero77 hd hNLeP z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← dep96 hd ρ f hHDvdMap hNLeP]
    exact smEqZero hd ρ f hHDvdMap hNLeP hO hCutEqMin hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra hNeA
  exact not_le.2 hc (((mem_restrictSupport_iff (midCl p)).1 key)
    (mem_support_iff.2 (by rwa [depE86])))
end Arithmetic.AbcPoly
end
end

/- P.M38660 -/
section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace Arithmetic.AbcPoly
open APF.PPM.WittGeo (BindD exCastSubmat fIff)
open APF.PPM.WCP (inrE)
section gaussPDFRealAux
variable {v:ℝ≥0}
/-- 化简估计gaussianPDFReal的上界 -/
private theorem gsBd {u u':ℝ} (hu:0 ≤ u) (h:u ≤ u') :
    gaussianPDFReal 0 v u' ≤ gaussianPDFReal 0 v u := by
  simp only [gaussianPDFReal, sub_zero]
  gcongr
/-- 化简估计gaussianPDFReal的上界 -/
private theorem gsBd2 (u:ℝ):gaussianPDFReal 0 v u ≤ gaussianPDFReal 0 v 0 := by
  simp only [gaussianPDFReal, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
/-- 用gaussianReal控制积 -/
private theorem eNNRealLeGaussReal2 (hvAux:v ≠ 0) {s:Set ℝ} (hs:MeasurableSet s) {c:ℝ}
    (h: ∀ x ∈ s, c ≤ gaussianPDFReal 0 v x) :
    ENNReal.ofReal c*volume s ≤ gaussianReal 0 v s := by
  rw [gaussianReal_apply 0 hvAux, ← setLIntegral_const]
  exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (h x hx)
/-- 用积控制gaussianReal -/
private theorem gsLeReal3 (hvAux:v ≠ 0) {s:Set ℝ} {c:ℝ}
    (h: ∀ x ∈ s, gaussianPDFReal 0 v x ≤ c) :
    gaussianReal 0 v s ≤ ENNReal.ofReal c*volume s := by
  rw [gaussianReal_apply 0 hvAux, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (h x hx)
/-- 用gaussianReal控制实数嵌入 -/
private theorem eNNRealLeGaussReal (hvAux:v ≠ 0) {A Δ R:ℝ} (h6Aux:6 ≤ Δ) (hA:Δ ≤ A) (hR:2*Δ ≤ R) :
    ENNReal.ofReal ((Δ-6)*gaussianPDFReal 0 v A*(Δ*gaussianPDFReal 0 v (2*Δ))) ≤
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) {q:ℝ × ℝ | A ≤ q.1+q.2 ∧
        q.1+q.2 < A+Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ Δ+6 ≤ A+Δ-q.1 ∧ A+Δ-q.1 < 2*Δ} := by
  have hS:MeasurableSet {q:ℝ × ℝ | A ≤ q.1+q.2 ∧
      q.1+q.2 < A+Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ Δ+6 ≤ A+Δ-q.1 ∧ A+Δ-q.1 < 2*Δ} := by
    measurability
  rw [Measure.prod_apply hS]
  have hsecAux: ∀ z ∈ Set.Ioc (A-Δ) (A-6),
      ENNReal.ofReal (Δ*gaussianPDFReal 0 v (2*Δ)) ≤ gaussianReal 0 v (Prod.mk z ⁻¹'
        {q:ℝ × ℝ | A ≤ q.1+q.2 ∧ q.1+q.2 < A+Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧
          Δ+6 ≤ A+Δ-q.1 ∧ A+Δ-q.1 < 2*Δ}) := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hz
    refine le_trans ?_ (measure_mono (s := Set.Ico (A-z) (A+Δ-z)) ?_)
    · have h := eNNRealLeGaussReal2 hvAux measurableSet_Ico (s := Set.Ico (A-z) (A+Δ-z))
        (c := gaussianPDFReal 0 v (2*Δ))
        fun x hx => gsBd (by linarith [hx.1]) (by linarith [hx.2])
      rw [Real.volume_Ico, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)] at h
      convert h using 2
      ring
    · intro x hx
      obtain ⟨hx₁, hx₂⟩ := hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hlowAux:ENNReal.ofReal ((Δ-6)*gaussianPDFReal 0 v A) ≤
      gaussianReal 0 v (Set.Ioc (A-Δ) (A-6)) := by
    have h := eNNRealLeGaussReal2 hvAux measurableSet_Ioc (s := Set.Ioc (A-Δ) (A-6))
      (c := gaussianPDFReal 0 v A) fun x hx => gsBd (by linarith [hx.1]) (by linarith [hx.2])
    rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)] at h
    convert h using 2
    ring
  calc ENNReal.ofReal ((Δ-6)*gaussianPDFReal 0 v A*(Δ*gaussianPDFReal 0 v (2*Δ)))
      = ENNReal.ofReal (Δ*gaussianPDFReal 0 v (2*Δ)) *
          ENNReal.ofReal ((Δ-6)*gaussianPDFReal 0 v A) := by
        rw [← ENNReal.ofReal_mul (by have := gaussianPDFReal_nonneg 0 v (2*Δ); positivity),
          mul_comm]
    _ ≤ ENNReal.ofReal (Δ*gaussianPDFReal 0 v (2*Δ)) *
          gaussianReal 0 v (Set.Ioc (A-Δ) (A-6)) := by gcongr
    _ = ∫⁻ _ in Set.Ioc (A-Δ) (A-6), ENNReal.ofReal (Δ*gaussianPDFReal 0 v (2*Δ))
          ∂gaussianReal 0 v := (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc hsecAux
    _ ≤ _ := setLIntegral_le_lintegral _ _
/-- 用实数嵌入控制gaussianReal -/
private theorem gsLeReal2 (hvAux:v ≠ 0) {A Δ R k:ℝ} (hΔ:0 ≤ Δ) (hc:0 ≤ A-Δ-6-k) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)) {q:ℝ × ℝ | A ≤ q.1+q.2 ∧
        q.1+q.2 < A+Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ A+Δ-q.1-k ∈ Set.Icc Δ (2*Δ+6)} ≤
      ENNReal.ofReal ((Δ+6)*gaussianPDFReal 0 v (A-Δ-6-k) *
        (Δ*gaussianPDFReal 0 v 0)) := by
  have hS:MeasurableSet {q:ℝ × ℝ | A ≤ q.1+q.2 ∧
      q.1+q.2 < A+Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ A+Δ-q.1-k ∈ Set.Icc Δ (2*Δ+6)} := by
    measurability
  rw [Measure.prod_apply hS]
  have hsecAux: ∀ z, gaussianReal 0 v (Prod.mk z ⁻¹' {q:ℝ × ℝ | A ≤ q.1+q.2 ∧
      q.1+q.2 < A+Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ A+Δ-q.1-k ∈ Set.Icc Δ (2*Δ+6)}) ≤
      (Set.Icc (A-Δ-6-k) (A-k)).indicator
        (fun _ => ENNReal.ofReal (Δ*gaussianPDFReal 0 v 0)) z := by
    intro z
    by_cases hz:z ∈ Set.Icc (A-Δ-6-k) (A-k)
    · rw [Set.indicator_of_mem hz]
      refine (measure_mono (t := Set.Icc (A-z) (A-z+Δ)) ?_).trans ?_
      · intro x hx
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
      · refine (gsLeReal3 hvAux (c := gaussianPDFReal 0 v 0)
          fun x _ => gsBd2 x).trans ?_
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        apply le_of_eq
        congr 1
        ring
    · rw [Set.indicator_of_notMem hz]
      refine (measure_mono_null (fun x hx => ?_) measure_empty).le
      exfalso
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc] at hx
      exact hz ⟨by linarith [hx.2.2.2.2.2], by linarith [hx.2.2.2.2.1]⟩
  have hupAux:gaussianReal 0 v (Set.Icc (A-Δ-6-k) (A-k)) ≤
      ENNReal.ofReal ((Δ+6)*gaussianPDFReal 0 v (A-Δ-6-k)) := by
    refine (gsLeReal3 hvAux (s := Set.Icc (A-Δ-6-k) (A-k)) (c := gaussianPDFReal 0 v (A-Δ-6-k))
      fun x hx => gsBd hc hx.1).trans ?_
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    apply le_of_eq
    congr 1
    ring
  calc _ ≤ ∫⁻ z, (Set.Icc (A-Δ-6-k) (A-k)).indicator
          (fun _ => ENNReal.ofReal (Δ*gaussianPDFReal 0 v 0)) z ∂gaussianReal 0 v :=
        lintegral_mono hsecAux
    _ = ENNReal.ofReal (Δ*gaussianPDFReal 0 v 0) *
          gaussianReal 0 v (Set.Icc (A-Δ-6-k) (A-k)) :=
        lintegral_indicator_const measurableSet_Icc _
    _ ≤ ENNReal.ofReal (Δ*gaussianPDFReal 0 v 0) *
          ENNReal.ofReal ((Δ+6)*gaussianPDFReal 0 v (A-Δ-6-k)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by have := gaussianPDFReal_nonneg 0 v 0; positivity), mul_comm]
/-- 用指数控制乘(Δ+6)的积 -/
private theorem gsLeExp {A N Δ b:ℝ} (hb:1 ≤ b) (hvAux:0 < (v:ℝ))
    (h80:80*b ≤ Δ) (hNBd11:Δ ≤ N) (hAN:8*b*(A*N) ≤ v) :
    (Δ+6)*gaussianPDFReal 0 v (A-2*N)*(Δ*gaussianPDFReal 0 v 0) ≤
      Real.exp (1/(2*b)) *
        ((Δ-6)*gaussianPDFReal 0 v A*(Δ*gaussianPDFReal 0 v (2*Δ))) := by
  have hΔ:0 ≤ Δ := by linarith
  have h6Aux:0 ≤ Δ-6 := by linarith
  have h₁:Δ+6 ≤ Real.exp (1/(4*b))*(Δ-6) := by
    have h12:12 ≤ (Δ-6)/(4*b) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/(4*b))) h6Aux
    have:(1/(4*b)+1)*(Δ-6) = (Δ-6)/(4*b)+(Δ-6) := by ring
    linarith
  have h₂:Real.exp (-(A-2*N)^2/(2*v)) ≤ Real.exp (1/(4*b)) *
      (Real.exp (-A^2/(2*v))*Real.exp (-(2*Δ)^2/(2*v))) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hsq:Δ^2 ≤ N^2 := pow_le_pow_left₀ hΔ hNBd11 2
    have key:(4*(A*N)-4*N^2+4*Δ^2)/(2*v) ≤ 1/(4*b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith:(0:ℝ) ≤ b)]
    have e: -(A-2*N)^2/(2*v) = (4*(A*N)-4*N^2+4*Δ^2)/(2*v) +
        (-A^2/(2*v) + -(2*Δ)^2/(2*v)) := by
      field_simp
      ring
    rw [e]
    linarith
  have hexpAux:Real.exp (1/(2*b)) = Real.exp (1/(4*b))*Real.exp (1/(4*b)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hg: ∀ u, gaussianPDFReal 0 v u =
      (√(2*Real.pi*v))⁻¹*Real.exp (-u^2/(2*v)) := fun u => by
    rw [gaussianPDFReal, sub_zero]
  have h0:Real.exp (-(0:ℝ)^2/(2*v)) = 1 := by simp
  rw [hg, hg, hg, hg, h0, hexpAux]
  have hC:0 ≤ (√(2*Real.pi*v))⁻¹ := by positivity
  calc (Δ+6)*((√(2*Real.pi*v))⁻¹*Real.exp (-(A-2*N)^2/(2*v))) *
        (Δ*((√(2*Real.pi*v))⁻¹*1))
      = ((√(2*Real.pi*v))⁻¹*(√(2*Real.pi*v))⁻¹*Δ) *
          ((Δ+6)*Real.exp (-(A-2*N)^2/(2*v))) := by ring
    _ ≤ ((√(2*Real.pi*v))⁻¹*(√(2*Real.pi*v))⁻¹*Δ) *
          ((Real.exp (1/(4*b))*(Δ-6))*(Real.exp (1/(4*b)) *
            (Real.exp (-A^2/(2*v))*Real.exp (-(2*Δ)^2/(2*v))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le h6Aux)) (by positivity)
    _ = _ := by ring
/-- 以乘(Δ-6)的积约束指数 -/
private theorem expLeReal {A Δ σ m d i:ℝ} (hσ:0 < σ) (hi:1 ≤ i)
    (hvAux:(v:ℝ) = i*σ^2) (hA:A = m*σ) (hd:d = Δ/σ) (h80:80 ≤ Δ)
    (hMulBd47:192*Δ ≤ σ) :
    Real.exp (-m^2/(2*i))*d^2/(8*i) ≤
      (Δ-6)*gaussianPDFReal 0 v A*(Δ*gaussianPDFReal 0 v (2*Δ)) := by
  have hg: ∀ u, gaussianPDFReal 0 v u =
      (√(2*Real.pi*v))⁻¹*Real.exp (-u^2/(2*v)) := fun u => by
    rw [gaussianPDFReal, sub_zero]
  have hIntegrableGtMul:(√(2*Real.pi*v))⁻¹*(√(2*Real.pi*v))⁻¹ = (2*Real.pi*(i*σ^2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), hvAux]
  have eA:Real.exp (-A^2/(2*v)) = Real.exp (-m^2/(2*i)) := by
    congr 1
    rw [hvAux, hA]
    field_simp
  have ht := Real.add_one_le_exp (-(2*Δ)^2/(2*v))
  have finsuppSingle_53:(2*Δ)^2/(2*v) ≤ 1/1000 := by
    rw [hvAux, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by linarith:(0:ℝ) ≤ 192*Δ) hMulBd47 2,
      mul_le_mul_of_nonneg_right hi (sq_nonneg σ)]
  have hE2Aux:999/1000 ≤ Real.exp (-(2*Δ)^2/(2*v)) := by
    rw [neg_div] at ht ⊢
    linarith
  have key:2*Real.pi*Δ ≤ 8*(Δ-6)*Real.exp (-(2*Δ)^2/(2*v)) := by
    nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left hE2Aux (by linarith:(0:ℝ) ≤ Δ-6),
      mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by linarith:(0:ℝ) ≤ Δ)]
  rw [hg, hg, eA]
  calc Real.exp (-m^2/(2*i))*d^2/(8*i)
      = Real.exp (-m^2/(2*i))*(Δ^2/(8*i*σ^2)) := by
        rw [hd]
        field_simp
    _ ≤ Real.exp (-m^2/(2*i)) *
          (Δ*(Δ-6)*Real.exp (-(2*Δ)^2/(2*v))/(2*Real.pi*(i*σ^2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left key
          (by positivity:(0:ℝ) ≤ Δ*i*σ^2)]
    _ = _ := by
        rw [div_eq_mul_inv _ (2*Real.pi*(i*σ^2)), ← hIntegrableGtMul]
        ring
end gaussPDFRealAux
/-- 按定义，将real展开为连乘 -/
private theorem realEqReal {B:Type} [Fintype B] (j:B → ℕ) (κ:ℝ) (S:B → Set (ℝ × ℝ)) :
    (exCastSubmat j κ).real (Set.univ.pi S) = ∏ β, ((gaussianReal 0 ((j β+1)*κ).toNNReal).prod
      (gaussianReal 0 ((j β+1)*κ).toNNReal)).real (S β) := by
  rw [measureReal_def, exCastSubmat, Measure.pi_pi, ENNReal.toReal_prod]
  rfl
/-- 将交写作Set.univ.pi值 -/
private theorem srEqUniv (P:BindD) {B:Type} (Q:B → ℝ → Prop) :
    P.srCl ∩ {ω:APF.PPM.WittGeo.srA B | ∀ β, Q β (P.y ω β)} =
      Set.univ.pi fun β => {q:ℝ × ℝ | P.A ≤ q.1+q.2 ∧ q.1+q.2 < P.A+P.Δ ∧ 0 ≤ q.2 ∧
        q.2 < P.R ∧ Q β (P.A+P.Δ-q.1)} := by
  ext ω
  simp only [BindD.srCl, BindD.sr49, APF.PPM.WittGeo.morGt, BindD.y, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_univ_pi]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩ β
    exact ⟨(h₁ β).1, (h₁ β).2, (h₂ β).1, (h₂ β).2, h₃ β⟩
  · intro h
    exact ⟨⟨fun β => ⟨(h β).1, (h β).2.1⟩, fun β => ⟨(h β).2.2.1, (h β).2.2.2.1⟩⟩,
      fun β => (h β).2.2.2.2⟩
set_option maxHeartbeats 800000 in
/-- 用hvar推出DepCard5 -/
theorem scaleDep2:Lift28 := by
  intro scale ι _ _ dep n a e σ P hDepPos_3 htLeRk hP
  obtain ⟨h80, h8Aux, -, zModCastHom_3, h3, hAN, hPowEqLeTrans_2, -⟩ := scale _ _ _ _ _ _ htLeRk hP
  set b := Fintype.card (inrE dep) with hb
  have hb1:(1:ℝ) ≤ b := by exact_mod_cast htLeRk.blocks
  have hn1:(1:ℝ) ≤ n := by exact_mod_cast htLeRk.order
  have ha:3 ≤ a := htLeRk.tail.1
  have he:0 < e := htLeRk.completionE.1
  have hσ:0 < σ := by
    have hb0Aux:(0:ℝ) < b := by linarith
    have hn0Aux:(0:ℝ) < n := by linarith
    have ha0:0 < a := by linarith
    have := htLeRk.largeAux
    have:0 < 320*(b:ℝ)^3*n*a/e^2 := by positivity
    linarith
  have hA:P.A = n*a*σ := by subst hP; rfl
  have hR:P.R = σ^2 := by subst hP; rfl
  have hΔ:P.Δ = (e/(2*b))^2/(n*a)*σ := by
    subst hP
    simp only [distBd6]
    ring
  have hGsReal:80 ≤ P.Δ := by nlinarith
  have inlInr:0 ≤ P.N := by linarith
  have isUnitElim:P.Δ ≤ P.A := by linarith
  have hMul413:2*P.Δ ≤ P.R := by rw [hR]; nlinarith
  have hMul329:0 ≤ P.A-2*P.N := by linarith
  have hvar: ∀ β:inrE dep, 0 < ((fIff dep β:ℝ)+1)*σ^2 := fun β => by positivity
  have hv0Aux: ∀ β:inrE dep, (((fIff dep β:ℝ)+1)*σ^2).toNNReal ≠ 0 := fun β =>
    (Real.toNNReal_pos.2 (hvar β)).ne'
  have hvv: ∀ β:inrE dep,
      ((((fIff dep β:ℝ)+1)*σ^2).toNNReal:ℝ) = ((fIff dep β:ℝ)+1)*σ^2 := fun β =>
    Real.coe_toNNReal _ (hvar β).le
  have hlowAux: ∀ β:inrE dep,
      (P.Δ-6)*gaussianPDFReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal P.A *
        (P.Δ*gaussianPDFReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal (2*P.Δ)) ≤
      ((gaussianReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal).prod
        (gaussianReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal)).real
        {q:ℝ × ℝ | P.A ≤ q.1+q.2 ∧ q.1+q.2 < P.A+P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
          P.Δ+6 ≤ P.A+P.Δ-q.1 ∧ P.A+P.Δ-q.1 < 2*P.Δ} := fun β =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      (eNNRealLeGaussReal (hv0Aux β) (by linarith) isUnitElim hMul413)
  refine ⟨(exCastSubmat (fIff dep) (σ^2)).real
    (P.srCl ∩ {ω | ∀ β, P.Δ+6 ≤ P.y ω β ∧ P.y ω β < 2*P.Δ}), ?_, le_rfl, fun I => ?_, ?_⟩
  · rw [srEqUniv P (fun _ y => P.Δ+6 ≤ y ∧ y < 2*P.Δ), realEqReal]
    have h2:2*elimInrDep9 dep n a e = ∏ β:inrE dep,
        Real.exp (-(n*a)^2/(2*(β.1.2+1))) *
          ((e/(2*b))^2/(n*a))^2/(8*(β.1.2+1)) := by
      unfold elimInrDep9
      ring
    rw [h2]
    refine Finset.prod_le_prod₀ (fun β _ => by positivity) fun β _ => le_trans ?_ (hlowAux β)
    refine expLeReal hσ (by simp) (hvv β) hA ?_ hGsReal (by linarith)
    rw [hΔ]
    field_simp
  · rw [srEqUniv P
      (fun β y => y-(if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2*P.Δ+6)),
      srEqUniv P (fun _ y => P.Δ+6 ≤ y ∧ y < 2*P.Δ), realEqReal, realEqReal]
    have hupAux: ∀ β:inrE dep,
        ((gaussianReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal).prod
          (gaussianReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal)).real
          {q:ℝ × ℝ | P.A ≤ q.1+q.2 ∧ q.1+q.2 < P.A+P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
            P.A+P.Δ-q.1-(if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈
              Set.Icc P.Δ (2*P.Δ+6)} ≤
        Real.exp (1/(2*b)) *
          ((gaussianReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal).prod
            (gaussianReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal)).real
            {q:ℝ × ℝ | P.A ≤ q.1+q.2 ∧ q.1+q.2 < P.A+P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ+6 ≤ P.A+P.Δ-q.1 ∧ P.A+P.Δ-q.1 < 2*P.Δ} := fun β => by
      have hk:(if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ≤ P.N+1 := by
        split_ifs
        · exact (Nat.ceil_lt_add_one inlInr).le
        · linarith
      have hk0Aux:0 ≤ (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) := by split_ifs <;> positivity
      have hc:P.A-2*P.N ≤ P.A-P.Δ-6-(if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) := by
        linarith
      have hg₀ := gaussianPDFReal_nonneg 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal 0
      have hgcAux := gaussianPDFReal_nonneg 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal
        (P.A-P.Δ-6-(if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0))
      have hj:(1:ℝ) ≤ (fIff dep β:ℝ)+1 := by simp
      have hMulBd56:8*b*(P.A*P.N) ≤
          ((((fIff dep β:ℝ)+1)*σ^2).toNNReal:ℝ) := by
        rw [hvv β]
        nlinarith [mul_le_mul_of_nonneg_right hj (sq_nonneg σ)]
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
        (gsLeReal2 (hv0Aux β) (by linarith) (hMul329.trans hc))).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlowAux β) (Real.exp_pos _).le)
      refine le_trans ?_ (gsLeExp (N := P.N) hb1 (by rw [hvv β]; exact hvar β)
        (by linarith) (by linarith) hMulBd56)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (gsBd hMul329 hc) (by linarith)) ?_
      positivity
    calc _ ≤ ∏ β:inrE dep, Real.exp (1/(2*b)) *
          ((gaussianReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal).prod
            (gaussianReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal)).real
            {q:ℝ × ℝ | P.A ≤ q.1+q.2 ∧ q.1+q.2 < P.A+P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ+6 ≤ P.A+P.Δ-q.1 ∧ P.A+P.Δ-q.1 < 2*P.Δ} :=
          Finset.prod_le_prod₀ (fun β _ => measureReal_nonneg) fun β _ => hupAux β
      _ = Real.exp (1/(2*b))^b * ∏ β:inrE dep,
          ((gaussianReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal).prod
            (gaussianReal 0 (((fIff dep β:ℝ)+1)*σ^2).toNNReal)).real
            {q:ℝ × ℝ | P.A ≤ q.1+q.2 ∧ q.1+q.2 < P.A+P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ+6 ≤ P.A+P.Δ-q.1 ∧ P.A+P.Δ-q.1 < 2*P.Δ} := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun β _ => measureReal_nonneg)
          rw [← Real.exp_nat_mul, show (b:ℝ)*(1/(2*b)) = 1/2 by field_simp]
          have := Real.exp_one_lt_d9
          have := Real.exp_le_exp.2 (by norm_num:(1/2:ℝ) ≤ 1)
          linarith
  · refine (APF.PPM.WittGeo.IntgGeLe.realLeSum (fIff dep) (by positivity)
      (by rw [hR]; positivity)).trans ?_
    have hsum: ∑ β:inrE dep, ((fIff dep β:ℝ)+1) ≤ b*n := by
      calc ∑ β:inrE dep, ((fIff dep β:ℝ)+1) ≤ ∑ _β:inrE dep, (n:ℝ) :=
            Finset.sum_le_sum fun β _ => by
              have := β.2
              have := hDepPos_3 β.1.1
              exact_mod_cast (show fIff dep β+1 ≤ n by simp only [fIff]; omega)
        _ = b*n := by simp [hb]
    rw [hR, div_le_div_iff₀ (by positivity) hσ]
    have:(b:ℝ)*n ≤ σ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsum (by positivity:(0:ℝ) ≤ σ^2*σ)]
end Arithmetic.AbcPoly
end
end

/- P.M76710 -/
section
open APF APF.FMS APF.SMS Arithmetic.AbcPoly.IsOrderedOrder
open APF.PPM.WittGeo (midCl SASupp evalEqZero3)
open APF.PPM.WCP (ProjH inrE psIdl finsuppWt valLtOne2)
noncomputable section
namespace Arithmetic.AbcPoly
section DepDegDep
variable {p:ℕ} [Fact p.Prime] {ι:Type} [DecidableEq ι] {dep:ι → ℕ}
  (Z:PrInrDep p dep) (h:ℕ)
variable [Fintype ι]
omit [DecidableEq ι] [Fintype ι] in
/-- 将Finsupp.weight化为相反数 -/
private theorem finsupp38 {V:Type} [AddCommGroup V] (wt:inrE dep → V) (a:ProjH dep) :
    Finsupp.weight (fun β => -wt β) a = -Finsupp.weight wt a := by
  simp [Finsupp.weight_apply, Finsupp.sum]
/-- 将ar118值化为-ar118 wt S t -/
private theorem ar13 {V:Type} [AddCommGroup V] (wt:inrE dep → V)
    (S:Finset (inrE dep)) (t:inrE dep → ℕ) :
    ar118 (fun β => -wt β) S t = -ar118 wt S t := by
  simp [ar118]
omit [Fact p.Prime] [Fintype ι] in
/-- 把权重化为finsuppWt -/
private theorem finsuppEqToLex (a:ProjH dep) (l:ι) :
    Finsupp.weight (lexA p) a l = finsuppWt p (valLtOne2 {l}) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, lexA, finsuppWt, Finset.sum_apply]
omit [Fact p.Prime] in
/-- 逐项，将ar118展开为有限和 -/
private theorem lexEqDep (t:inrE dep → ℕ) (l:ι) :
    ar118 (lexA p) ∅ t l = ∑ β ∈ evalEqZero3 dep {l}, elimInrDep5 p t β := by
  simp only [ar118, Finset.compl_empty, Finset.sum_apply, Pi.smul_apply, lexA, evalEqZero3,
    Finset.sum_filter, elimInrDep5, valLtOne2]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]
omit [Fintype ι] in
/-- 逐项，将weight值化为lexA p β -/
private theorem finsuppEqLex {β:inrE dep} {s:ProjH dep} (hs:s ∈ (Z.r β).support) :
    Finsupp.weight (lexA p) s = lexA p β := by
  funext l
  rw [finsuppEqToLex]
  have hb := (Z.hSuppMem β s hs).2
  simp only [finsuppWt, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] at hb ⊢
  rw [lexA, div_eq_mul_one_div, ← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [((Z.hSuppMem β s hs).1 γ hγ).1, nsmul_eq_mul, nsmul_eq_mul]
  ring
omit [Fact p.Prime] [Fintype ι] in
/-- 分类得0≤lexA p β -/
private theorem lexNonneg2 (β:inrE dep):0 ≤ lexA p β := fun l =>
  div_nonneg (by unfold valLtOne2; split_ifs <;> norm_num) (by positivity)
omit [Fact p.Prime] [Fintype ι] in
/-- 推出0≤Finsupp.weight (lexA p) a -/
private theorem finsuppNonneg5 (a:ProjH dep):0 ≤ Finsupp.weight (lexA p) a :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (lexNonneg2 β) _
omit [Fact p.Prime] in
/-- 推出0≤ar118 (lexA p) S t -/
private theorem lexNonneg (S:Finset (inrE dep)) (t:inrE dep → ℕ) :
    0 ≤ ar118 (lexA p) S t :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (lexNonneg2 β) _
omit [Fact p.Prime] [Fintype ι] in
/-- 比较finsuppWt第2参数的影响 -/
private theorem finsuppWtBd (a:ProjH dep) (l:ι):finsuppWt p (valLtOne2 {l}) a ≤ finsuppWt p 1 a := by
  simp only [finsuppWt, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  gcongr
  unfold valLtOne2; split_ifs <;> simp
/-- 将finsuppWt展开为有限和 -/
private theorem finsuppWtEqDep (a:ProjH dep) (t:inrE dep → ℕ)
    (hNeA:(dep55 Z h).coeff a*Z.G.π t ≠ 0) (l:ι) :
    finsuppWt p (valLtOne2 {l}) a = ∑ β ∈ evalEqZero3 dep {l}, elimInrDep5 p t β := by
  obtain ⟨t', ht'⟩: ∃ t', Z.G.π t'*(dep55 Z h).coeff a*Z.G.π t ≠ 0 := by
    by_contra hallAux
    exact hNeA (mulEqZero39 Z.G fun t' => not_not.1 fun h' => hallAux ⟨t', h'⟩)
  have h₁ := univDep2 Z h (lexA p)
    (fun β s hs => (finsuppEqLex Z hs).ge) a t t' ht'
  have h₂ := univDep2 Z h (fun β => -lexA p β)
    (fun β s hs => by rw [finsupp38, finsuppEqLex Z hs]) a t t' ht'
  rw [univEqZero6, add_zero, add_zero] at h₁ h₂
  rw [ar13, finsupp38, neg_le_neg_iff] at h₂
  rw [← finsuppEqToLex, ← lexEqDep]
  exact congrFun (le_antisymm h₂ h₁) l
/-- 把积化为差 -/
private theorem commuteFactorDifference {R:Type} [Ring R] (a b c d e f:R)
    (h:Commute b a) : a * (b*c - d*e) * f = b * (a*c*f) - a*(d*(e*f)) := by
  rw [mul_sub, sub_mul, ← mul_assoc a b, ← h.eq]
  simp only [mul_assoc]
set_option maxHeartbeats 800000 in
/-- 化简证核对积与分段式相等 -/
private theorem dep89 (β:inrE dep) (a:ProjH dep) (ha:finsuppWt p 1 a ≤ h) :
    (dep55 Z h).coeff a*Z.ϱ (MvPolynomial.X β) =
      if a β = 0 then 0 else (dep55 Z h).coeff (a-Finsupp.single β 1) := by
  classical
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem (depMem25 β)
  have hnd:(l₁ ++ β :: l₂).Nodup := hL ▸ depNodup
  have hSortEqMvP:(l₁ ++ β :: l₂).Pairwise fun a b => a.1.2 ≤ b.1.2 := hL ▸ depGt5
  have hToListEqSublist := (List.perm_middle.nodup_iff).1 hnd
  rw [List.nodup_cons, List.mem_append, not_or] at hToListEqSublist
  have hdisj := List.disjoint_of_nodup_append hToListEqSublist.2
  have hl₂:l₂.Nodup := hToListEqSublist.2.sublist (List.sublist_append_right l₁ l₂)
  rw [List.pairwise_append, List.pairwise_cons] at hSortEqMvP
  have hDep: ∀ j ∈ l₁, j.1.2 ≤ β.1.2 := fun j hj => hSortEqMvP.2.2 j hj β (by simp)
  set T := ar178 p h β
  set F := rangeMvP Z h
  have hcomm:Commute (prodGt6 Z F l₁) (saEnd8 Z (Z.ϱ (MvPolynomial.X β))) :=
    commuteProdGt Z _ _ l₁ fun j hj =>
      commuteEnd Z h (fun e => hToListEqSublist.1.1 (e ▸ hj)) (hDep j hj)
  have hmainA:dep55 Z h*saEnd8 Z (Z.ϱ (MvPolynomial.X β)) =
      mvP350 Z β*dep55 Z h-prodGt6 Z F l₂ *
        ((mvP350 Z β-saEnd8 Z (saEnd5 Z β))^(T+1) *
          (saEnd8 Z (slice Z β T)*prodGt6 Z F l₁)) := by
    have hprodA:dep55 Z h = prodGt6 Z F l₂*F β*prodGt6 Z F l₁ := by
      rw [dep55, hL, prodGtE2]; rfl
    rw [hprodA, mul_assoc, hcomm.eq, ← mul_assoc, mul_assoc (prodGt6 Z F l₂), saEqMvP]
    exact commuteFactorDifference (prodGt6 Z F l₂) (mvP350 Z β) (F β)
      ((mvP350 Z β-saEnd8 Z (saEnd5 Z β))^(T+1)) (saEnd8 Z (slice Z β T))
      (prodGt6 Z F l₁) (commuteMvP2 Z β _)
  have hE:(prodGt6 Z F l₂*((mvP350 Z β-saEnd8 Z (saEnd5 Z β))^(T+1) *
      (saEnd8 Z (slice Z β T)*prodGt6 Z F l₁))).coeff a = 0 := by
    refine xEqZero30 Z.G fun t t' => not_not.1 fun hNeA => ?_
    set S' := insert β l₁.toFinset
    have hToFinset: ∀ γ ∈ l₁.toFinset, γ.1.2 ≤ β.1.2 := fun γ hγ => hDep γ (by simpa using hγ)
    have hd := fun s hs => insertNotMem Z hToFinset (β := β) (s := s) hs
    have hA := (mvP394 Z (lexA p) β S').midFldGt
      (saEnd9 Z (lexA p) hd fun s hs => (finsuppEqLex Z hs).ge)
    have hG := addNonnegGt (G := Z.G) (finsuppNonneg5 (p := p))
      (lexNonneg (p := p) S') (saEnd8 Z (slice Z β T)*prodGt6 Z F l₁)
    have hL₂ := toFinsetBd Z (lexA p) F
      (fun γ _ hγ hS => insert2 Z h _ (fun s hs => (finsuppEqLex Z hs).ge)
        hγ hS) l₂ S' hl₂
      (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hToListEqSublist.1.2 hγ, hdisj (by simpa using hmem) hγ])
      hSortEqMvP.2.1.2 (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [hSortEqMvP.2.1.1 b hb, hSortEqMvP.2.2 γ (by simpa using hγ) b (by simp [hb])])
    have key := (hL₂.mul ((hA.pow (T+1)).mul hG)) a t t' hNeA
    have hU:S' ∪ l₂.toFinset = Finset.univ := by
      ext γ
      have := depMem25 γ
      rw [hL] at this
      simp only [List.mem_append, List.mem_cons] at this
      simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      tauto
    rw [hU, univEqZero6] at key
    simp only [zero_add, add_zero] at key
    have hl := key β.1.1
    rw [Pi.smul_apply, finsuppEqToLex, lexA] at hl
    have hk:(0:ℝ) < (p:ℝ)^β.1.2 :=
      pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) _
    have hvalAux:((T+1) • (valLtOne2 {β.1.1} β.1.1/(p:ℝ)^β.1.2):ℝ) =
        h+1/(p:ℝ)^β.1.2 := by
      simp only [T, ar178, valLtOne2, Finset.mem_singleton, ite_true, nsmul_eq_mul]
      push_cast
      field_simp
    rw [hvalAux] at hl
    have := (finsuppWtBd a β.1.1).trans ha
    have:(0:ℝ) < 1/(p:ℝ)^β.1.2 := by positivity
    linarith
  have hc := congrArg (fun F => AddMonoidAlgebra.coeff F a) hmainA
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hE, sub_zero] at hc
  rw [saEqAlg, AddMonoidAlgebra.coeff_mul_single_zero] at hc
  rw [hc, mvP350]
  split_ifs with hFinsuppDistinct
  · exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ fun d hd => by
      have := congrArg (fun f => f β) hd
      simp [hFinsuppDistinct] at this
  · have hle:Finsupp.single β 1 ≤ a :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hFinsuppDistinct)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (a-Finsupp.single β 1), one_mul]
    intro m' _
    rw [eq_tsub_iff_add_eq_of_le hle, add_comm]
omit [Fintype ι] in
/-- 用权重控制(1:ℝ)+1 -/
private theorem addLeFinsupp {β:inrE dep} {s:ProjH dep} (hs:s ∈ (Z.r β).support) :
    (1:ℝ)+1 ≤ Finsupp.weight (fun _:inrE dep => (1:ℝ)) s := by
  have hp:(2:ℝ) ≤ p := by exact_mod_cast (Fact.out:p.Prime).two_le
  have hk:(0:ℝ) < (p:ℝ)^β.1.2 := pow_pos (by linarith) _
  have hle:finsuppWt p 1 s ≤
      Finsupp.weight (fun _:inrE dep => (1:ℝ)) s/(p:ℝ)^(β.1.2+1) := by
    simp only [finsuppWt, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, Pi.one_apply,
      nsmul_eq_mul, mul_one]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (ordBd Z hs hγ))
  rw [(Z.hSuppMem β s hs).2, pow_succ, div_le_div_iff₀ hk (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hp hk.le]
/-- 将ar118展开为求和 -/
private theorem elimInrEqSum2 (t:inrE dep → ℕ) :
    ar118 (fun _:inrE dep => (1:ℝ)) ∅ t = ∑ β, (t β:ℝ) := by
  simp [ar118]
/-- 化简验证CoeffFinsupp -/
private theorem elimInrGtUniv :
    CoeffFinsupp Z.G (fun _:inrE dep => (1:ℝ)) (ar118 (fun _ => (1:ℝ)) ∅)
      (ar118 (fun _ => (1:ℝ)) Finset.univ)
      (dep55 Z h-prodGt6 Z (rangeMvP2 Z h) (detGtBlocks dep)) 1 := by
  have h₁: ∀ β, ∀ s ∈ (Z.r β).support,
      (1:ℝ) ≤ Finsupp.weight (fun _:inrE dep => (1:ℝ)) s :=
    fun β s hs => le_trans (by norm_num) (addLeFinsupp Z hs)
  have := toFinsetBd2 Z (fun _ => (1:ℝ)) (rangeMvP Z h) (rangeMvP2 Z h)
    (fun β _ hβ hS => insert2 Z h _ (h₁ β) hβ hS)
    (fun β _ hβ _ => insert3 Z h _ β hβ)
    (fun β _ hβ hS => insertA Z h _ zero_le_one
      (fun s hs => addLeFinsupp Z hs) hβ hS)
    (detGtBlocks dep) ∅ depNodup (by simp) depGt5 (by simp)
  rwa [Finset.empty_union, depEqUniv] at this
omit [DecidableEq ι] in
/-- 改写求dep12的值 -/
private theorem depEqFinsupp2 (u:inrE dep → ℕ) :
    dep12 (detGtBlocks dep) u = Finsupp.equivFunOnFinite.symm u := by
  classical
  rw [dep12, ← List.sum_toFinset _ depNodup, depEqUniv,
    Finsupp.equivFunOnFinite_symm_eq_sum]
/-- 分类证核对积与分段式相等 -/
private theorem depEqEnd {a u:inrE dep → ℕ} (hu: ∀ β, u β ≤ ar178 p h β)
    (hau: ∑ β, a β ≤ ∑ β, u β) :
    (dep55 Z h).coeff (Finsupp.equivFunOnFinite.symm a)*Z.G.π u =
      if a = u then saEnd4 Z (detGtBlocks dep) (fun β => ar178 p h β-u β)*Z.G.π u
      else 0 := by
  classical
  have hD:(dep55 Z h-prodGt6 Z (rangeMvP2 Z h) (detGtBlocks dep)).coeff
      (Finsupp.equivFunOnFinite.symm a)*Z.G.π u = 0 := by
    refine mulEqZero39 Z.G fun t' => not_not.1 fun hNeA => ?_
    have key := elimInrGtUniv Z h _ u t' hNeA
    rw [univEqZero6, add_zero, Finsupp.weight_eq_sum, elimInrEqSum2] at key
    simp only [Finsupp.coe_equivFunOnFinite_symm, nsmul_eq_mul, mul_one] at key
    have:(∑ β, (a β:ℝ)) ≤ ∑ β, (u β:ℝ) := by exact_mod_cast hau
    linarith
  rw [← add_sub_cancel (prodGt6 Z (rangeMvP2 Z h) (detGtBlocks dep)) (dep55 Z h),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, hD, add_zero,
    ← AddMonoidAlgebra.coeff_mul_single_zero, ← saEqAlg,
    prodGtEqAlg Z h u _ depNodup, ite_eq_left (fun β _ => hu β),
    saEqAlg, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, depEqFinsupp2]
  by_cases hua:a = u
  · subst hua; simp
  · rw [ite_eq_right (fun e => hua (Finsupp.equivFunOnFinite.symm.injective e).symm),
      ite_eq_right hua]
/-- 把Z.kernel h化为Sub.sub18 -/
private theorem kernelEqSub :
    Z.kernel h = Sub.sub18 (saEnd4 Z (detGtBlocks dep) (ar178 p h)) ⊥ := by
  rw [saEndE Z depPerm]; rfl
/-- 推出Z.G.IsLocalIdeal (Z.kernel h) -/
private theorem kernel2:Z.G.IsLocalIdeal (Z.kernel h) := by
  obtain ⟨δ, hδ⟩ := exSubalgEnd Z (detGtBlocks dep) (ar178 p h)
  rw [kernelEqSub]
  exact Z.G.sub79 (φ := fun i => i+δ) hδ
omit [DecidableEq ι] [Fintype ι] in
/-- 线性组合得t β≤ar178 p h β -/
private theorem powPosPosLe {t:inrE dep → ℕ} (ht: ∀ β, elimInrDep5 p t β ≤ h) (β:inrE dep) :
    t β ≤ ar178 p h β := by
  have hk:(0:ℝ) < (p:ℝ)^β.1.2 := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) _
  have := ht β
  rw [elimInrDep5, div_le_iff₀ hk] at this
  rw [ar178]
  exact_mod_cast (by linarith:(t β:ℝ) ≤ (p:ℝ)^β.1.2*h)
/-- 用和式控制rank S -/
private theorem sLeDep2 (F:Finset (inrE dep → ℕ)) :
    (∀ t ∈ F, ∀ β, t β ≤ ar178 p h β) → ∀ S:Z.N.Sub Unit, S ≤ Z.G.midFldGt ↑F →
    (∀ t ∈ F, S.sub3 ((dep55 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) →
    rank S ≤ ∑ t ∈ F, rank (Z.kernel h ⊓ Z.G.midFldGt {t}) := by
  classical
  refine Finset.induction_on_min_value (fun t => ∑ β, t β) F ?_ ?_
  · intro _ S hS _
    rw [Finset.coe_empty, Z.G.emptyEqBot, le_bot_iff] at hS
    rw [hS, FMS.rank_bot, Finset.sum_empty]
  intro a s ha hminAux ih prodMulDistribHprod S hS hkill
  set x := (dep55 Z h).coeff (Finsupp.equivFunOnFinite.symm a)
  have hinsAux:Z.G.degMinpoly ↑(insert a s) = Z.G.π a+Z.G.degMinpoly ↑s := by
    rw [Finset.coe_insert, Set.insert_eq, Z.G.unionEqAdd (by simpa using ha), Z.G.inlEqSingleEq]
  have hxs:x*Z.G.degMinpoly ↑s = 0 := by
    rw [sum423, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [depEqEnd Z h (prodMulDistribHprod u (Finset.mem_insert_of_mem hu)) (hminAux u hu),
      ite_eq_right fun (e:a = u) => ha (e ▸ hu)]
  have hxa:x*Z.G.π a =
      saEnd4 Z (detGtBlocks dep) (fun β => ar178 p h β-a β)*Z.G.π a := by
    rw [depEqEnd Z h (prodMulDistribHprod a (Finset.mem_insert_self a s)) le_rfl, ite_eq_left rfl]
  have hsplit:saEnd4 Z (detGtBlocks dep) (ar178 p h) = saEnd4 Z (detGtBlocks dep) a *
      saEnd4 Z (detGtBlocks dep) (fun β => ar178 p h β-a β) := by
    rw [← saEnd2]
    congr 1
    funext β
    simp [Nat.add_sub_cancel' (prodMulDistribHprod a (Finset.mem_insert_self a s) β)]
  have hopAux:saEnd4 Z (detGtBlocks dep) (ar178 p h)*Z.G.π a =
      saEnd4 Z (detGtBlocks dep) a*(x*Z.G.degMinpoly ↑(insert a s)) := by
    rw [hinsAux, mul_add, hxs, add_zero, hxa, hsplit, mul_assoc]
  have hfix: ∀ y ∈ S.1, ∀ i, (Z.G.degMinpoly ↑(insert a s)).1 (y i) = y i :=
    fun y hy => (iffInterSelf Z.G).1 (hS hy)
  have hzeroA: ∀ y ∈ S.1, ∀ i, x.1 (y i) = 0 := fun y hy i => by
    have hmem:(fun i => x.1 (y i)) ∈ (S.sub3 x).1 := ⟨y, hy, rfl⟩
    rw [hkill a (Finset.mem_insert_self a s), subIff40] at hmem
    exact congrFun hmem i
  rw [Finset.sum_insert ha, sub6 (Z.G.π a) S]
  refine add_le_add (strictrank.monotone (le_inf ?_ ?_))
    (ih (fun t ht => prodMulDistribHprod t (Finset.mem_insert_of_mem ht)) _ ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [kernelEqSub, Sub.iffIffSub2, subIff40]
    funext i
    change (saEnd4 Z (detGtBlocks dep) (ar178 p h)).1 ((Z.G.π a).1 (y i)) = 0
    rw [← mul604, hopAux, mul604, mul604, hfix y hy i, hzeroA y hy i, map_zero]
  · rw [SASupp.midFldGt, Z.G.inlEqSingleEq]
    exact (Sub.galConnectionSub _).monotone_l le_top
  · rintro y ⟨hyS, hyk⟩
    rw [iffInterSelf]
    intro i
    have h₁ := hfix y hyS i
    have h₂:(Z.G.π a).1 (y i) = 0 := congrFun (subIff40.1 (Sub.iffIffSub2.1 hyk)) i
    rw [hinsAux] at h₁
    change (Z.G.π a).1 (y i)+(Z.G.degMinpoly ↑s).1 (y i) = y i at h₁
    rwa [h₂, zero_add] at h₁
  · intro t ht
    exact le_bot_iff.1 (((Sub.galConnectionSub _).monotone_l inf_le_left).trans
      (hkill t (Finset.mem_insert_of_mem ht)).le)
/-- 比较rank第1参数的影响 -/
private theorem kernelBd (H:Set (inrE dep → ℕ)) (S:Z.N.Sub Unit)
    (hH: ∀ t ∈ H, ∀ β, elimInrDep5 p t β ≤ h) (hS:S ≤ Z.G.midFldGt H)
    (hkill: ∀ t ∈ H, S.sub3 ((dep55 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) :
    rank S ≤ rank (Z.G.midFldGt H ⊓ Z.kernel h) := by
  classical
  set F := (Fintype.piFinset fun β => Finset.range (ar178 p h β+1)).filter (· ∈ H)
  have hF:(↑F:Set (inrE dep → ℕ)) = H := by
    ext t
    simp only [F, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.2, fun ht => ⟨fun β => Nat.lt_succ_of_le (powPosPosLe h (hH t ht) β), ht⟩⟩
  have prodMulDistribHprod: ∀ t ∈ F, ∀ β, t β ≤ ar178 p h β := fun t ht β =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ht).1 β))
  rw [← hF] at hS hkill ⊢
  have hU:(⋃ t ∈ F, ({t}:Set (inrE dep → ℕ))) = ↑F := by ext; simp
  calc rank S ≤ ∑ t ∈ F, rank (Z.kernel h ⊓ Z.G.midFldGt {t}) := sLeDep2 Z h F prodMulDistribHprod S hS hkill
    _ = rank (Z.kernel h ⊓ Z.G.midFldGt ↑F) := by
      rw [← hU, (kernel2 Z h).sum93 F (fun t => {t})
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab)]
    _ = rank (Z.G.midFldGt ↑F ⊓ Z.kernel h) := by rw [inf_comm]
end DepDegDep
/-- 分次算子中Z.DepDegDep非空 -/
theorem depCoeff3:PrDep32 := fun _ _ _ _ _ _ Z h =>
  ⟨{ π := (dep55 Z h).coeff
     degree := finsuppWtEqDep Z h
     linear := dep89 Z h
     short := kernelBd Z h }⟩
end Arithmetic.AbcPoly
end
end

/- P.M77216 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (midCl BindD CardSubMemH fIff evalEqZero3 eval3 saMvP2 atomSupEq)
open APF.PPM.WCP (inrE psIdl smDep5 wittVec2 smDep smDep6 smDep4 valLtOne2 ev depIffSupp depIffSupp4 depIffSupp5)
section Spaces
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ}
/-- 用smDep6控制smDep -/
private theorem smDepBd25 {ω:ι → ℝ} {γ γ':ℝ} (h:γ < γ') :
    smDep p dep (midCl p) ω γ ≤ smDep6 p dep (midCl p) ω γ' :=
  fun _ hQ => depIffSupp4.2 fun a ha => lt_of_le_of_lt (depIffSupp.1 hQ a ha) h
/-- 比较smDep6在γ和γ'处 -/
private theorem smDepBd20 {ω:ι → ℝ} {γ γ':ℝ} (h:γ ≤ γ') :
    smDep6 p dep (midCl p) ω γ ≤ smDep6 p dep (midCl p) ω γ' :=
  fun _ hQ => depIffSupp4.2 fun a ha => lt_of_lt_of_le (depIffSupp4.1 hQ a ha) h
/-- 比较smDep4在θ和θ'处 -/
private theorem smDepBd22 {y:PPM.WCP.Pt p ι (midCl p)} {ω:ι → ℝ} {θ θ':ℝ}
    (h:θ' ≤ θ) :
    smDep4 dep (midCl p) y ω θ ≤ smDep4 dep (midCl p) y ω θ' :=
  fun _ hQ => depIffSupp5.2 fun a ha => lt_of_le_of_lt h (depIffSupp5.1 hQ a ha)
/-- 核对wittVec2对ev的影响 -/
private theorem dep22 {n:ℕ} (hDepPos_3: ∀ l, dep l ≤ n) (z:ι → ℤ) :
    ev (midCl p) dep (wittVec2 p (midCl p) fun l => (((z l:ZMod (p^n))).val:ℤ)) =
      ev (midCl p) dep (wittVec2 p (midCl p) z) :=
  PPM.WCP.evalId5L fun l =>
    PPM.WCP.wittVecE5 (G.AtomsInter.zModZMOD (hDepPos_3 l) _)
/-- 用smDep6控制smSm4 -/
private theorem submoduleSubmoduleLeSubmoduleDepP149 [DecidableEq ι] (N N':ℝ) :
    ∀ x:sm6 (IhCases ι (ι → ℤ)), smSm4 p dep N N' x ≤ smDep6 p dep (midCl p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (submoduleSubmoduleLeSubmoduleDepP149 N N' x)
  | .inf x y => sup_le (submoduleSubmoduleLeSubmoduleDepP149 N N' x) (submoduleSubmoduleLeSubmoduleDepP149 N N' y)
end Spaces
section CMProps
variable {ι:Type}
/-- 归纳，把映射化为zMod41 -/
private theorem ptEqMul {V V':Type} (e:ℝ) (g:V → V') (w:V) (ws:List V)
    (T:Finset ι) (c:ℝ) :
    ((zMod41 w ws T c).map (maxSm e)).map (G.ptA g) =
      zMod41 (g w) (ws.map g) T ((1-e)*c-e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [zMod41, sm6.sm45, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (sm6.sup _) ih
/-- 由accCard推得ptAll -/
private theorem ptAll {V:Type} (e:ℝ) (g:V → ι → ℤ) {k:ℕ} {K:sm6 (IhCases ι V)}
    (hK:K.ForAllA (IhCases.SrLam k)):((K.map (maxSm e)).map (G.ptA g)).ForAllA NatAbsMin := by
  have h:(K.map (maxSm e)).ForAllA fun a => NatAbsMin (G.ptA g a) :=
    sm6.ForAllA.accCard (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact sm6.ForAllA.accCard (fun _ ha => ha) h
end CMProps
section Prime
variable {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {p:ℕ} [Fact p.Prime] [NeZero p]
  {W:ResGeo.ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ:ℝ}
  {X:G.mat2 dep → ResGeo.MSS → ZMod (p^n)}
/-- 逐点，把G.sub4化为求值 -/
private theorem pt12 (d:CardSubMemH ζ κ (fIff dep) X) (Y:SubInfLeDep p W.M (fIff dep) κ)
    (hY:Y.toMatZeroLocus = d.midMem) {s:UFRep} {P:BindD} {σ:ℝ} (hNeA:Nonempty (G.InrD dep))
    (hA:P.A = s.A*σ) (hN:P.N = s.N*σ) (hΔ:P.Δ = s.ε*P.N) {V:Type} (y:V → ι → ℤ)
    (x:sm6 (IhCases ι V)) :
    G.sub4 s ζ X σ y x =
      (x.map (G.ptA fun v l => (((y v l:ZMod (p^n))).val:ℤ))).eval (szZMod Y.toMatZeroLocus P) := by
  unfold G.sub4
  rw [sm6.evalId8, sm6.eval17, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact G.depDepE.depE7 d hNeA hA hN hΔ _ T θ
  | c ω γ => exact G.depDepE.valMap d hNeA hA hN hΔ ω γ
end Prime
/-- 线性组合得DepCard logLog -/
theorem hzeroHcont:Ar53 := by
  intro scale midMem smE cells upper lower unit depTuple bound ι _ _ dep n c E hNeA hDepPos_3 hc hE
  obtain ⟨ha3Aux, hexpAux, hENNRealGt, model49⟩ := bound ι dep n c E (sqrtLog (c*n))
    (Fintype.card (inrE dep)) (logLog c n E) hNeA hDepPos_3 hc hE rfl rfl rfl
  set b:ℝ := (Fintype.card (inrE dep):ℝ) with hb
  set a:ℝ := (sqrtLog (c*n):ℝ) with ha
  set F:ℝ := (logLog c n E:ℝ) with hF
  have hDep17:Nonempty (G.InrD dep) := ⟨⟨(hNeA.some, 0), (hDepPos_3 hNeA.some).1⟩⟩
  have hb1:1 ≤ Fintype.card (inrE dep) := Fintype.card_pos_iff.2 hDep17
  have hIfPos:(1:ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1:(1:ℝ) ≤ n := by exact_mod_cast (hDepPos_3 hNeA.some).1.trans_le (hDepPos_3 hNeA.some).2
  have hMap_7:(4:ℝ) ≤ E := by exact_mod_cast hE
  set e:ℝ := 1/(E:ℝ) with he
  have he0:0 < e := by positivity
  have hBijectiveKerEqSpanEq:e ≤ 1/4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) hMap_7
  have hOneLeMul_5:(E:ℝ) = 1/e := by rw [he, one_div_one_div]
  have hna:0 < (n:ℝ)*a := by positivity
  let s:UFRep := ⟨n*a, e/(2*b), hna, by positivity⟩
  have hsN:s.N = e/(2*b)/(n*a) := rfl
  have coeff53:b ≤ b^3 := le_self_pow₀ hIfPos (by norm_num)
  have hMul273:3 ≤ (n:ℝ)*a := by nlinarith only [hn1, ha3Aux]
  have hE2Aux:(E:ℝ) ≤ (E:ℝ)^2 := le_self_pow₀ (by linarith) (by norm_num)
  have hPow846:0 ≤ b^3*((n:ℝ)*a)*(E:ℝ) := by positivity
  have hmapPow:5*b ≤ F := by
    have exp148:(16:ℝ) ≤ (E:ℝ)^2 := by nlinarith only [hMap_7]
    have h1 := mul_le_mul hMul273 exp148 (by norm_num) hna.le
    have hx := mul_le_mul coeff53 h1 (by norm_num) (by positivity)
    linarith only [hx, model49, hIfPos]
  have hF1Aux:1 ≤ F := by linarith
  have hMulEqBy_181:2*b*(n*a) ≤ F*e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have hEMem :=
      mul_le_mul_of_nonneg_left (mul_le_mul coeff53 hE2Aux (by positivity) (by positivity)) hna.le
    have h0:0 ≤ (n:ℝ)*a*(b*E) := by positivity
    linarith only [hEMem, h0, model49]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · change (n:ℝ)*a ≤ F
    linarith only [hMulEqBy_181, mul_nonneg hna.le (by linarith:0 ≤ 2*b-1),
      mul_nonneg (by linarith:(0:ℝ) ≤ F) (by linarith:0 ≤ 1-e)]
  · change e/(2*b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e/(2*b)/(n*a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hMul273 hIfPos zero_le_one hna.le, hBijectiveKerEqSpanEq]
  · change 1 ≤ F*(e/(2*b)/(n*a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex valE2 hσ hp
  have hσ':((k:ℝ)+1)*F^2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have hk1Aux:(1:ℝ) ≤ k := by exact_mod_cast hk
  have hMidE2:(k:ℝ)*F*F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have logHt9:F ≤ k*F*F := by
    have := mul_le_mul hk1Aux (le_mul_of_one_le_left (by linarith) hF1Aux:F ≤ F*F) (by linarith)
      (by linarith)
    linarith only [this]
  have hHmapPow:5 ≤ σ := by linarith only [logHt9, hMidE2, hmapPow, hIfPos]
  have algMap146:0 < σ := by linarith
  have exp151:320*b^3*n*a/e^2 ≤ σ := by
    have he2Aux:e^2 = 1/(E:ℝ)^2 := by rw [he, div_pow, one_pow]
    rw [he2Aux, div_div_eq_mul_div, div_one]
    linarith only [model49, logHt9, hMidE2]
  have sizes:PairComm (Fintype.card (inrE dep)) n a e σ :=
    ⟨hb1, (hDepPos_3 hNeA.some).1.trans_le (hDepPos_3 hNeA.some).2, ⟨he0, hBijectiveKerEqSpanEq⟩, ⟨ha3Aux, hexpAux⟩, exp151⟩
  set P := distBd6 (Fintype.card (inrE dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, hCutEqMin⟩ := scale _ n a e σ P sizes rfl
  have hBy482:(125:ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 5) hHmapPow 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2:p ≠ 2 := by
    rintro rfl
    norm_num at hBy482
  have hDep14: ∀ l, dep l ≤ n := fun l => (hDepPos_3 l).2
  have lt: ∀ β:inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨fromBlocksE⟩ := ex.blocks (fIff dep) X lt valE2
  let d:CardSubMemH ζ (σ^2) (fIff dep) X := ⟨ex, lt, valE2, fromBlocksE⟩
  obtain ⟨Y, hY⟩ := midMem p W n ζ (σ^2) (inrE dep) (fIff dep) X d
  obtain ⟨padicIntDistinct, algMap149⟩ := d.exAtTop hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (algMap149.and (smE p (inrE dep) (fIff dep) W.M (σ^2) Y.toMatZeroLocus P padicIntDistinct (1/(4*σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, ePA, hdist, hcell⟩ := cells p ι dep
  have hAddEqBy_141:0 ≤ P.R+P.Δ := by
    have hR:P.R = σ^2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, hIfPos]
  obtain ⟨Z⟩ := hcell W.M (σ^2) Y.toMatZeroLocus P D (1/(4*σ)) hAddEqBy_141 (hCutEqMin.trans_le hp) M
  let S:PrDep p dep n a e σ := ⟨hDepPos_3, sizes, hp, W.M, Y, ePA, ⟨π, hdist⟩, Z⟩
  have absVal13:P.A = s.A*σ := rfl
  have hPN:P.N = s.N*σ := rfl
  have hMul93:P.Δ = s.ε*P.N := rfl
  have hMulPos11:0 < P.N := by rw [hPN]; exact mul_pos s.valPos7 algMap146
  have htRank := pt12 d Y hY hDep17 absVal13 hPN hMul93 y
  have hF0:0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (RLat.relNonneg _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (RLat.relBd2 _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (RLat.relBd14 _ _ _) hF0
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [htRank, htRank, ptEqMul]
    have key := upper p ι dep n a e σ S (fun l => (((y z l:ZMod (p^n))).val:ℤ))
      (fun l => (((y w l:ZMod (p^n))).val:ℤ))
      (ws.map fun v l => (((y v l:ZMod (p^n))).val:ℤ))
      T T' ((1-e)*(c'-a')-e) ((1-e)*a'-e) hT hTT' (fun Q hQ hvAux => ?_)
    · rw [show (1-e)*(c'-a')-e+((1-e)*a'-e)+e = (1-e)*c'-e by ring] at key
      calc F*RLat.rel _ _ ≤ F*(5*b/σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1/k := by
          rw [mul_div_assoc', div_le_div_iff₀ algMap146 (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmapPow hF0)
            (by linarith:(0:ℝ) ≤ k)
          linarith only [h5, hMidE2]
    · have hQ':Q ∈ smDep6 p dep (midCl p) 1 ((1+3*e)*((1-e)*(s.N*σ))) := by
        refine smDepBd20 ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le hMulPos11.le) (by linarith:0 ≤ 1-3*e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine smDepBd22 (θ := ((1-e)*(c'-a')-e)*P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le hMulPos11.le) (by linarith:0 ≤ 1-2*e)]
        · rw [G.depDepE.depE15 hDep14]
          refine hvAux _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← dep22 hDep14] at h0
      exact h0
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [htRank, htRank]
    have hx:e ≤ (1-e)*a'-e := by
      linarith only [mul_nonneg (by linarith:0 ≤ 1-e) (by linarith:0 ≤ a'-3*e),
        mul_nonneg he0.le (by linarith:0 ≤ 1-3*e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l:ZMod (p^n))).val:ℤ)) T
      ((1-e)*a'-e)
      ((K.map (maxSm e)).map (G.ptA fun v l => (((y v l:ZMod (p^n))).val:ℤ))) hT hx
      (ptAll e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (maxSm e)).map (G.ptA fun v l => (((y v l:ZMod (p^n))).val:ℤ))
        with hK'
      have hw:(saMvP2 K':ℝ) ≤ k := by
        rw [hK', atomSupEq, atomSupEq]
        exact_mod_cast hwK
      have hErrBd:F*((saMvP2 K'+1)*(5*b/σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one algMap146]
        have h1:((saMvP2 K':ℝ)+1)*(5*b) ≤ ((k:ℝ)+1)*F :=
          mul_le_mul (by linarith) hmapPow (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1:ℝ) ≤ F*elimInrDep9 dep n a e-F*((saMvP2 K'+1)*(5*b/σ)) := by linarith
        _ = F*(elimInrDep9 dep n a e-(saMvP2 K'+1)*(5*b/σ)) := by ring
        _ ≤ F*RLat.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (midCl p) dep (wittVec2 p (midCl p) fun l => (((y z l:ZMod (p^n))).val:ℤ)) Q ≠ 0 := by
        rw [dep22 hDep14]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2*e*P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (smDepBd25 (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 hMulPos11) (show 0 < 1-3*e by linarith)]) hH)
      have hFH := depTuple p ι V dep (s.N*σ) e y
        (fun v l => (((y v l:ZMod (p^n))).val:ℤ)) K
        (fun v l => (G.AtomsInter.zModZMOD (hDepPos_3 l).2 _).symm) ⟨Q*H, h⟩ hmem
      rw [show G' = Q*H+(G'-Q*H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (submoduleSubmoduleLeSubmoduleDepP149 _ _ _ hFH)⟩
end Arithmetic.AbcPoly
end
end

/- P.M48219 -/
section
open MvPolynomial
namespace Arithmetic.AbcPoly
open APF.PPM.WCP
open APF.PPM.WittGeo (midCl)
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ}
/-- 用natBd p v控制1/(p:ℝ)^n -/
private theorem powBd1909 {n:ℕ} (hn: ∀ l, dep l ≤ n) (v:inrE dep) :
    1/(p:ℝ)^n ≤ natBd p v := by
  have hp:(1:ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out:p.Prime).one_le
  have h0:(0:ℝ) < (p:ℝ)^dep v.1.1 := pow_pos (by linarith) _
  rw [natBd]
  calc 1/(p:ℝ)^n ≤ 1/(p:ℝ)^dep v.1.1 :=
        one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp (hn _))
    _ ≤ (p:ℝ)^(v.1.2+1)/(p:ℝ)^dep v.1.1 :=
        div_le_div_of_nonneg_right (one_le_pow₀ hp) h0.le
/-- 用idlEqP p 1 a控制1/(p:ℝ)^n -/
private theorem powBd1002 {n:ℕ} (hn: ∀ l, dep l ≤ n) {a:ProjH dep} (ha:a ≠ 0) :
    1/(p:ℝ)^n ≤ idlEqP p 1 a := by
  obtain ⟨v, hvAux⟩: ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
  have hsum:idlEqP p 1 a = ∑ u ∈ a.support, (a u:ℝ)*natBd p u := by
    simp [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  have h1:(1:ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hvAux)
  rw [hsum]
  calc 1/(p:ℝ)^n ≤ natBd p v := powBd1909 hn v
    _ ≤ (a v:ℝ)*natBd p v := le_mul_of_one_le_left (valPos16 v).le h1
    _ ≤ ∑ u ∈ a.support, (a u:ℝ)*natBd p u :=
        Finset.single_le_sum (f := fun u => (a u:ℝ)*natBd p u)
          (fun u _ => mul_nonneg (Nat.cast_nonneg _) (valPos16 u).le) (Finsupp.mem_support_iff.2 hvAux)
variable {K:Type} [Field K]
/-- algIndepEqZero属于smDep -/
private theorem depDep24 [Finite ι] (y:Pt p ι K) {Q:psIdl K dep} {γ:ℝ}
    (h:Q ∈ smDep p dep K 1 γ):algIndepEqZero dep K y Q ∈ smDep p dep K 1 γ := by
  classical
  have := Fintype.ofFinite ι
  refine depIffSupp.2 fun a ha => le_of_forall_pos_lt_add fun ε hε => ?_
  have hQ:Q ∈ smDep6 p dep K 1 (γ+ε) :=
    depIffSupp4.2 fun b hb => (depIffSupp.1 h b hb).trans_lt (lt_add_of_pos_right γ hε)
  exact depIffSupp4.1 (depMem16 (fun _ => zero_le_one) y hQ) a ha
/-- 改写求algIndepEqZero的值 -/
private theorem depEqQ3 (y:Pt p ι K) (Q:psIdl K dep):algIndepEqZero dep K y (algIndepEqZero dep K (-y) Q) = Q := by
  rw [← trdeg2, add_neg_cancel, depEqHom, AlgHom.id_apply]
omit [Fact (Nat.Prime p)] in
/-- 推出Q∈smDep7 p dep K 1 θ -/
private theorem qDep23 {Q:psIdl K dep} {θ γ:ℝ} (hθ:θ < γ)
    (h:Q ∈ smDep3 p dep K 1 γ):Q ∈ smDep7 p dep K 1 θ :=
  depIffSupp5.2 fun a ha => hθ.trans_le (depIffSupp3.1 h a ha)
/-- 推出Q∈smDep3 p dep K 1 0 -/
private theorem qDep13 (Q:psIdl K dep):Q ∈ smDep3 p dep K 1 0 :=
  depIffSupp3.2 fun a _ => degNonneg (fun _ => zero_le_one) a
/-- 选取H满足归属条件 -/
theorem depUniv5:PrDep35 := by
  intro p _ ι _ _ dep z F G x hF
  classical
  have honeA:valLtOne2 (Finset.univ:Finset ι) = 1 := funext fun l => by simp [valLtOne2]
  rw [honeA]
  generalize wittVec2 p (midCl p) z = y at hF ⊢
  obtain ⟨F', hF'⟩: ∃ F', F' = algIndepEqZero dep (midCl p) y F := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩: ∃ G', G' = algIndepEqZero dep (midCl p) y G := ⟨_, rfl⟩
  have hcF:constantCoeff F' = ev (midCl p) dep y F := by
    rw [hF', constantCoeff_eq, dep14, depEqOne, one_apply_eq_self]
  generalize ev (midCl p) dep y F = c at hF hcF
  obtain ⟨u, hu⟩: ∃ u:psIdl (midCl p) dep, u = 1-C c⁻¹*F' := ⟨_, rfl⟩
  have hu0:constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  obtain ⟨n, hn⟩: ∃ n, ∀ l, dep l ≤ n :=
    ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  obtain ⟨δ, hAdd8⟩: ∃ δ:ℝ, δ = 1/(p:ℝ)^n := ⟨_, rfl⟩
  have hδ:0 < δ := hAdd8 ▸ one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) n)
  have hSmEqBd:u ∈ smDep3 p dep (midCl p) 1 δ := depIffSupp3.2 fun a ha => hAdd8 ▸ powBd1002 hn (by
    rintro rfl
    exact (mem_support_iff.1 ha) (by rw [← constantCoeff_eq, hu0]))
  obtain ⟨k, hk⟩ := exists_nat_gt (x/δ)
  have hxk:x < k*δ := (div_lt_iff₀ hδ).1 hk
  obtain ⟨TrdegGeneralTypeCondition, mvPolynomialEval_43⟩: ∃ TrdegGeneralTypeCondition:psIdl (midCl p) dep, TrdegGeneralTypeCondition = C c⁻¹*(∑ i ∈ Finset.range k, u^i)*G' :=
    ⟨_, rfl⟩
  have hcc:C c*C c⁻¹ = (1:psIdl (midCl p) dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
  have hFu:F' = C c*(1-u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, hcc, one_mul]
  have key:F'*TrdegGeneralTypeCondition = (1-u^k)*G' := by
    linear_combination (C c⁻¹*(∑ i ∈ Finset.range k, u^i)*G')*hFu +
      ((1-u)*(∑ i ∈ Finset.range k, u^i)*G')*hcc+G'*mul_neg_geom_sum u k +
      F'*mvPolynomialEval_43
  obtain ⟨H', hLogHt14⟩: ∃ H':psIdl (midCl p) dep,
      H' = ∑ a ∈ TrdegGeneralTypeCondition.support.filter (fun a => idlEqP p 1 a ≤ x), monomial a (TrdegGeneralTypeCondition.coeff a) := ⟨_, rfl⟩
  obtain ⟨sumSm2, hDep_9⟩: ∃ sumSm2:psIdl (midCl p) dep,
      sumSm2 = ∑ a ∈ TrdegGeneralTypeCondition.support.filter (fun a => ¬idlEqP p 1 a ≤ x), monomial a (TrdegGeneralTypeCondition.coeff a) :=
    ⟨_, rfl⟩
  have hsplit:TrdegGeneralTypeCondition = H'+sumSm2 := by
    rw [hLogHt14, hDep_9, Finset.sum_filter_add_sum_filter_not]
    exact TrdegGeneralTypeCondition.as_sum
  have hHAux:H' ∈ smDep p dep (midCl p) 1 x := hLogHt14 ▸ Submodule.sum_mem _ fun a ha =>
    depIffSupp.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact (Finset.mem_filter.1 ha).2
  have hrestA:sumSm2 ∈ smDep7 p dep (midCl p) 1 x := hDep_9 ▸ Submodule.sum_mem _ fun a ha =>
    depIffSupp5.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact not_le.1 (Finset.mem_filter.1 ha).2
  have e:G'-F'*H' = u^k*G'+sumSm2*F' := by
    linear_combination (-1:psIdl (midCl p) dep)*key+F'*hsplit
  refine ⟨algIndepEqZero dep (midCl p) (-y) H', depDep24 (-y) hHAux, ?_⟩
  refine Submodule.mem_comap.2 ?_
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, depEqQ3, ← hF', ← hG', e]
  refine Submodule.add_mem _ (qDep23 (hxk.trans_eq (add_zero _).symm)
    (mulDep4 (powDep5 hSmEqBd k) (qDep13 G'))) ?_
  simpa using mulDep6 hrestA (qDep13 F')
end Arithmetic.AbcPoly
end
